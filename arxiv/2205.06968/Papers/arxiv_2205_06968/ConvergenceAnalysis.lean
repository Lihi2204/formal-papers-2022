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

public import Papers.arxiv_2205_06968.DriftInequality
public import Papers.arxiv_2205_06968.SequenceRates
public import Papers.arxiv_2205_06968.HarmonicRecurrence
public import Papers.arxiv_2205_06968.EmpiricalStepSize

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Sequences

/-!
# Almost-Sure Nash Convergence and Mean-Squared Rates for OGD-lb (Theorems 2, 3, and 4)

Formalization of Theorems 2, 3, and 4 of `arXiv:2205.06968v1` under standard Lean axioms:
shared Robbins–Siegmund Lyapunov convergence backbone, Theorem 2 (almost-sure Nash convergence
with known loss probabilities), Theorem 3 (mean-squared rates `O(k ^ (-2 * min β (1 / 6)))` for
`β ≠ 1 / 6` and the repaired critical rate `O(k ^ (-1 / 3) * log k)` at `β = 1 / 6`; see
`Papers/arxiv_2205_06968/README.md`), and Theorem 4 (almost-sure Nash convergence with unknown loss
probabilities and empirical update-count step sizes `1 / (Γ_i^k)^q` for `q ∈ (1 / 2, 1]`).
-/

public section
namespace Papers.arxiv_2205_06968
open Filter MeasureTheory GameTheory Optimization
open scoped Topology InnerProductSpace Asymptotics

/-! ### 1. Shared Robbins–Siegmund Convergence Backbone -/
section RobbinsSiegmundBackbone

private lemma isChannelAdaptedStep_of_det {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {N : ℕ} {d : Fin N → ℕ} (a₁ : Ω → ProfileSpace d)
    (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) (I_seq : Fin N → ℕ → Ω → ℝ)
    {γ_seq : Fin N → ℕ → Ω → ℝ} (f : Fin N → ℕ → ℝ)
    (hγ : ∀ i k ω, 1 ≤ k → γ_seq i k ω = f i k) :
    IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq := by
  rw [isChannelAdaptedStep_iff]; intro i k hk
  rw [show γ_seq i k = fun _ ↦ f i k from funext fun ω ↦ hγ i k ω hk]
  exact ⟨stronglyMeasurable_const, integrable_const _, integrable_const _⟩

private lemma continuous_weightedSqDist {N : ℕ} {d : Fin N → ℕ}
    (p : Fin N → ℝ) (w : ℝ) (aStar : ProfileSpace d) :
    Continuous (fun a : ProfileSpace d ↦ weightedSqDist p w a aStar) := by
  simp_rw [weightedSqDist_def, playerSqDist_apply]
  suffices h : ∀ s : Finset (Fin N), Continuous (fun a : ProfileSpace d ↦
      ∑ i ∈ s, (p i) ^ (w - 1) * ((1 / 2 : ℝ) * ‖a i - aStar i‖ ^ 2)) from h Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (continuous_const.mul (continuous_const.mul
      (((PiLp.continuous_apply 2 (ActionSpace d) i).sub continuous_const).norm.pow 2))).add ih

private lemma continuousOn_pseudoGrad {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d}
    {c : ∀ i, ActionSpace d i} {r L : Fin N → ℝ} {u : UtilityFn d}
    (hgame : IsConcaveLipschitzGame A c r L u) : ContinuousOn (pseudoGrad u) (piLpStrategySet A) :=
  pseudoGrad_def u ▸ (PiLp.continuous_toLp 2 (ActionSpace d)).comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ hgame.continuousOn_partialGrad i)

private lemma norm_sub_sq_le_weightedSqDist {N : ℕ} {d : Fin N → ℕ} {p : Fin N → ℝ}
    (hp : ∀ i, 0 < p i) (w : ℝ) (a aStar : ProfileSpace d) :
    ‖a - aStar‖ ^ 2 ≤ (∑ i : Fin N, 2 / (p i) ^ (w - 1)) * weightedSqDist p w a aStar := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpi : 0 < (p i) ^ (w - 1) := Real.rpow_pos_of_pos (hp i) _
  have hterm : (p i) ^ (w - 1) * playerSqDist a aStar i ≤ weightedSqDist p w a aStar :=
    weightedSqDist_apply p w a aStar ▸ Finset.single_le_sum (fun j _ ↦ mul_nonneg
      (Real.rpow_pos_of_pos (hp j) _).le (playerSqDist_nonneg a aStar j)) (Finset.mem_univ i)
  rw [PiLp.sub_apply, show ‖a i - aStar i‖ ^ 2 = (2 / (p i) ^ (w - 1)) *
    ((p i) ^ (w - 1) * playerSqDist a aStar i) by rw [playerSqDist_apply]; field_simp [hpi.ne']]
  exact mul_le_mul_of_nonneg_left hterm (by positivity)

private lemma exists_strictMono_tendsto_zero_of_not_summable_weighted {γ φ : ℕ → ℝ}
    (hγ_pos : ∀ n, 0 < γ n) (hγ_ns : ¬ Summable γ) (hφ_nn : ∀ n, 0 ≤ φ n)
    (hsum : Summable (fun n ↦ γ n * φ n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun r ↦ φ (ψ r)) atTop (𝓝 0) := by
  have hsmall : ∀ ε > 0, ∀ M : ℕ, ∃ n ≥ M, φ n < ε := fun ε hε M ↦ by
    by_contra hno; push Not at hno
    have hεγ := Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hε.le (hγ_pos _).le) (fun m ↦ by
      rw [mul_comm (γ (m + M))]
      exact mul_le_mul_of_nonneg_right (hno _ (Nat.le_add_left M m)) (hγ_pos _).le)
      ((summable_nat_add_iff M).mpr hsum)
    exact hγ_ns ((summable_nat_add_iff M).mp (by
      simpa only [inv_mul_cancel_left₀ hε.ne'] using hεγ.mul_left ε⁻¹))
  let step : ℕ → ℕ := Nat.rec (Classical.choose (hsmall 1 zero_lt_one 0))
    (fun r prev ↦ Classical.choose (hsmall (1 / ((r + 2 : ℕ) : ℝ)) (by positivity) (prev + 1)))
  refine ⟨step, strictMono_nat_of_lt_succ fun r ↦ (Classical.choose_spec
    (hsmall (1 / ((r + 2 : ℕ) : ℝ)) (by positivity) (step r + 1))).1,
    squeeze_zero (fun r ↦ hφ_nn (step r)) (fun r ↦ ?_) (by simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)))⟩
  cases r with
  | zero => simpa [step] using (Classical.choose_spec (hsmall 1 zero_lt_one 0)).2.le
  | succ m => exact (Classical.choose_spec (hsmall (1 / ((m + 2 : ℕ) : ℝ))
      (by positivity) (step m + 1))).2.le.trans_eq (by push_cast; ring)

private lemma ae_tendsto_nash_of_strictlyMonotone_drift
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {N : ℕ} {d : Fin N → ℕ}
    {A : ActionSets d} {c : ∀ i, ActionSpace d i} {r L p : Fin N → ℝ} {u : UtilityFn d}
    {w : ℝ} {γ_base δ_seq : ℕ → ℝ} {γ_seq : Fin N → ℕ → Ω → ℝ} {a₁ : Ω → ProfileSpace d}
    {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}
    (hgame : IsConcaveLipschitzGame A c r L u) (hmono : IsStrictlyMonotoneGame A u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq)
    (hγ_pos : ∀ k, 1 ≤ k → 0 < γ_base k) (hγ_ns : ¬ Summable (fun n : ℕ ↦ γ_base (n + 1)))
    (hδ_pos : ∀ k, 1 ≤ k → 0 < δ_seq k) (hδr : ∀ k, 1 ≤ k → ∀ i, δ_seq k < r i)
    (hδ_tend : Tendsto δ_seq atTop (𝓝 0))
    {aStar : ProfileSpace d} (haStar : IsNashEquilibriumOn A u (WithLp.ofLp aStar))
    {ξ : ℕ → Ω → ℝ}
    (hξ_adp : ∀ n, StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq (n + 1)] (ξ n))
    (hξ_nn : ∀ n, 0 ≤ᵐ[ℙ] ξ n) (hξ_sum : ∀ᵐ ω ∂ℙ, Summable (fun n ↦ ξ n ω))
    (hdrift : ∀ n : ℕ, ℙ[fun ω ↦ weightedSqDist p w
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 2) ω) aStar |
        ogdLbFiltration a₁ lam_seq I_seq (n + 1)] ≤ᵐ[ℙ] fun ω ↦ weightedSqDist p w
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 1) ω) aStar +
        γ_base (n + 1) * ⟪pseudoGrad u
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 1) ω),
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 1) ω - aStar⟫_ℝ + ξ n ω) :
    (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
        atTop (𝓝 aStar)) ∧
      (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
        atTop (𝓝 aStar)) := by
  have := hnoise.isProbabilityMeasure
  let a_seq := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
  let 𝒢 : Filtration ℕ mΩ := ⟨fun n ↦ ogdLbFiltration a₁ lam_seq I_seq (n + 1),
    fun _ _ hij ↦ (ogdLbFiltration a₁ lam_seq I_seq).mono (Nat.add_le_add_right hij 1),
    fun n ↦ (ogdLbFiltration a₁ lam_seq I_seq).le (n + 1)⟩
  have haStar_vi := (isNashEquilibriumOn_iff_variationalInequality hgame).mp haStar
  have hvi_inner : ∀ a ∈ piLpStrategySet A, ⟪pseudoGrad u aStar, a - aStar⟫_ℝ ≤ 0 := fun a ha ↦ by
    rw [inner_pseudoGrad_left]; simpa only [PiLp.sub_apply] using haStar_vi.2 a ha
  have ha_mem (k ω) : a_seq k ω ∈ piLpStrategySet A :=
    ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω
  have ha_sm (k) : StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k] (a_seq k) :=
    stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt (fun s hs _ ↦ hδ_pos s hs)
      (fun s hs _ ↦ hδr s hs)
  let V : ℕ → Ω → ℝ := fun n ω ↦ weightedSqDist p w (a_seq (n + 1) ω) aStar
  let D : ℕ → Ω → ℝ := fun n ω ↦
    γ_base (n + 1) * (-⟪pseudoGrad u (a_seq (n + 1) ω), a_seq (n + 1) ω - aStar⟫_ℝ)
  have hV_adp : StronglyAdapted 𝒢 V := fun n ↦
    (continuous_weightedSqDist p w aStar).comp_stronglyMeasurable (ha_sm (n + 1))
  have hD_adp : StronglyAdapted 𝒢 D := fun n ↦ stronglyMeasurable_const.mul
    ((((((continuousOn_pseudoGrad hgame).comp_continuous continuous_subtype_val
      fun x ↦ x.2).measurable.comp ((ha_sm (n + 1)).measurable.subtype_mk
      (h := ha_mem (n + 1)))).stronglyMeasurable).inner (𝕜 := ℝ)
      ((ha_sm (n + 1)).sub stronglyMeasurable_const)).neg)
  have hV_int (n) : Integrable (V n) ℙ := Integrable.of_bound
    ((hV_adp n).mono (𝒢.le n)).aestronglyMeasurable
    (∑ i : Fin N, (p i) ^ (w - 1) * ((1 / 2 : ℝ) * (actionDiam A i) ^ 2)) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (weightedSqDist_nonneg (fun i ↦ (hnoise.p_pos i).le) w _ _),
        weightedSqDist_apply]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
        (Real.rpow_pos_of_pos (hnoise.p_pos i) _).le
      rw [playerSqDist_apply]; linarith [pow_le_pow_left₀ (norm_nonneg _)
        (hgame.norm_sub_le_actionDiam ((mem_piLpStrategySet_iff.mp (ha_mem (n + 1) ω)) i)
          ((mem_piLpStrategySet_iff.mp haStar_vi.1) i)) 2])
  let M : ℕ → Ω → ℝ := fun n ω ↦ γ_base (n + 1) *
    (-⟪pseudoGrad u (a_seq (n + 1) ω) - pseudoGrad u aStar, a_seq (n + 1) ω - aStar⟫_ℝ)
  have hM_nn (n ω) : 0 ≤ M n ω := mul_nonneg (hγ_pos (n + 1) (by omega)).le
    (neg_nonneg.mpr (hmono.inner_pseudoGrad_sub_le_zero (ha_mem (n + 1) ω) haStar_vi.1))
  have hM_le (n ω) : M n ω ≤ D n ω := by
    dsimp only [M, D]; rw [show -⟪pseudoGrad u (a_seq (n + 1) ω), a_seq (n + 1) ω - aStar⟫_ℝ =
      -⟪pseudoGrad u (a_seq (n + 1) ω) - pseudoGrad u aStar, a_seq (n + 1) ω - aStar⟫_ℝ +
        (-⟪pseudoGrad u aStar, a_seq (n + 1) ω - aStar⟫_ℝ) by rw [inner_sub_left]; ring, mul_add]
    exact le_add_of_nonneg_right (mul_nonneg (hγ_pos (n + 1) (by omega)).le
      (neg_nonneg.mpr (hvi_inner _ (ha_mem (n + 1) ω))))
  have hasm : IsAlmostSupermartingale V 0 D ξ 𝒢 ℙ := isAlmostSupermartingale_iff.mpr
    ⟨hV_adp, stronglyAdapted_zero ℝ 𝒢, hD_adp, hξ_adp, hV_int,
      fun _ ↦ .of_forall fun _ ↦ weightedSqDist_nonneg (fun i ↦ (hnoise.p_pos i).le) w _ _,
      fun _ ↦ EventuallyLE.rfl, fun n ↦ .of_forall fun ω ↦ (hM_nn n ω).trans (hM_le n ω), hξ_nn,
      fun n ↦ (hdrift n).mono fun ω hω ↦ by
        simpa only [Pi.zero_apply, add_zero, one_mul, V, D, a_seq] using hω.trans_eq (by ring)⟩
  obtain ⟨hD_sum, hV_conv⟩ :=
    hasm.ae_summable_and_exists_tendsto (.of_forall fun _ ↦ summable_zero) hξ_sum
  have ha_ae : ∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ a_seq k ω) atTop (𝓝 aStar) := by
    filter_upwards [hD_sum, hV_conv] with ω hDω ⟨v, _, hvω⟩
    obtain ⟨φ, hφ_strict, hφ_lim⟩ := exists_strictMono_tendsto_zero_of_not_summable_weighted
      (fun n ↦ hγ_pos (n + 1) (by omega)) hγ_ns
      (fun n ↦ neg_nonneg.mpr (hmono.inner_pseudoGrad_sub_le_zero (ha_mem (n + 1) ω) haStar_vi.1))
      (Summable.of_nonneg_of_le (fun n ↦ hM_nn n ω) (fun n ↦ hM_le n ω) hDω)
    obtain ⟨a_tilde, ha_tilde, ψ, hψ_strict, ha_sub⟩ :=
      (isCompact_piLpStrategySet hgame.isCompact).tendsto_subseq
        (x := fun r ↦ a_seq (φ r + 1) ω) (fun r ↦ ha_mem (φ r + 1) ω)
    have hpg_sub := (continuousOn_pseudoGrad hgame a_tilde ha_tilde).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ha_sub, .of_forall fun r ↦ ha_mem (φ (ψ r) + 1) ω⟩)
    have hinner_zero : -⟪pseudoGrad u a_tilde - pseudoGrad u aStar, a_tilde - aStar⟫_ℝ = 0 :=
      tendsto_nhds_unique (((hpg_sub.sub tendsto_const_nhds).inner
        (ha_sub.sub tendsto_const_nhds)).neg) (hφ_lim.comp hψ_strict.tendsto_atTop)
    have ha_tilde_eq : a_tilde = aStar := by
      by_contra hne; linarith [(isStrictlyMonotoneGame_iff_inner_lt_zero.mp hmono)
        a_tilde ha_tilde aStar haStar_vi.1 hne]
    have hV_sub : Tendsto (fun r ↦ V (φ (ψ r)) ω) atTop (𝓝 0) :=
      (by simp [weightedSqDist_apply, playerSqDist_apply] : weightedSqDist p w aStar aStar = 0) ▸
        ((continuous_weightedSqDist p w aStar).tendsto aStar).comp (ha_tilde_eq ▸ ha_sub)
    have hV_zero : Tendsto (fun n ↦ V n ω) atTop (𝓝 0) :=
      (tendsto_nhds_unique (hvω.comp (hφ_strict.comp hψ_strict).tendsto_atTop) hV_sub) ▸ hvω
    have hnorm_sq : Tendsto (fun n ↦ ‖a_seq (n + 1) ω - aStar‖ ^ 2) atTop (𝓝 0) := squeeze_zero
      (fun _ ↦ sq_nonneg _) (fun n ↦ norm_sub_sq_le_weightedSqDist hnoise.p_pos w _ aStar)
      (by simpa only [mul_zero] using hV_zero.const_mul (∑ i : Fin N, 2 / (p i) ^ (w - 1)))
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  refine ⟨ha_ae, ha_ae.mono fun ω hω ↦ ?_⟩
  have hdiff : Tendsto (fun k ↦ ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω -
      a_seq k ω) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop 1).mono fun k hk ↦ by
      simpa only [sub_zero, ogdLbApplied_apply] using hgame.norm_appliedAction_sub_le
        (ha_mem k ω) (hδ_pos k hk).le (fun i ↦ lam_seq i k ω))
    (by simpa only [mul_zero] using hδ_tend.const_mul (pivotLipFactor A r)))
  simpa only [zero_add] using (hdiff.add hω).congr fun k ↦ by abel

end RobbinsSiegmundBackbone

/-! ### 2. Theorem 2: Almost-Sure Convergence with Known Loss Probabilities -/
section KnownProbConvergence

/-- **Theorem 2**: under standing concave-Lipschitz
game regularity, strict monotonicity, lossy bandit noise, and a convergent step-size schedule
`γ_{i,k} = γ_k / p_i`, both `ogdLbTrajectory` and `ogdLbApplied` converge almost surely to the
unique Nash equilibrium `aStar`. -/
theorem theorem2_ae_tendsto_nashEquilibrium
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} {N : ℕ} {d : Fin N → ℕ}
    {A : ActionSets d} {c : ∀ i, ActionSpace d i} {r L p : Fin N → ℝ} {u : UtilityFn d}
    {γ_base δ_seq : ℕ → ℝ} {γ_seq : Fin N → ℕ → Ω → ℝ} {a₁ : Ω → ProfileSpace d}
    {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}
    (hgame : IsConcaveLipschitzGame A c r L u) (hmono : IsStrictlyMonotoneGame A u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hsched : IsConvergentStepSchedule r γ_base δ_seq)
    (hγ : ∀ i k ω, 1 ≤ k → γ_seq i k ω = γ_base k * (p i)⁻¹) :
    ∃! aStar : ProfileSpace d, IsNashEquilibriumOn A u (WithLp.ofLp aStar) ∧
      (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
        atTop (𝓝 aStar)) ∧
      (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
        atTop (𝓝 aStar)) := by
  have := hnoise.isProbabilityMeasure
  obtain ⟨aStar, haStar, haStar_uniq⟩ :=
    existsUnique_nashEquilibrium_of_strictlyMonotone hgame hmono
  have haStar_mem := ((isNashEquilibriumOn_iff_variationalInequality hgame).mp haStar).1
  have hadapt := isChannelAdaptedStep_of_det ℙ a₁ lam_seq I_seq (fun i k ↦ γ_base k * (p i)⁻¹) hγ
  let C₁ : ℝ := ∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r
  let C₂ : ℝ := ∑ i : Fin N, (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2)
  let ξ : ℕ → Ω → ℝ := fun n _ ↦ C₁ * (γ_base (n + 1) * δ_seq (n + 1)) +
    C₂ * ((γ_base (n + 1)) ^ 2 / (δ_seq (n + 1)) ^ 2)
  have hξ_nn (n : ℕ) (ω : Ω) : 0 ≤ ξ n ω := by
    have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg
      (actionDiam_nonneg A i) (hgame.lipschitz_nonneg i)) (pivotLipFactor_nonneg A r)
    have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg fun i _ ↦ by positivity
    have hγn := (hsched.γ_pos (show 1 ≤ n + 1 by omega)).le
    have hδn := (hsched.δ_pos (show 1 ≤ n + 1 by omega)).le; dsimp only [ξ]; positivity
  have hdrift : ∀ n : ℕ, ℙ[fun ω ↦ weightedSqDist p 1
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 2) ω) aStar |
        ogdLbFiltration a₁ lam_seq I_seq (n + 1)] ≤ᵐ[ℙ] fun ω ↦ weightedSqDist p 1
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 1) ω) aStar +
        γ_base (n + 1) * ⟪pseudoGrad u
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 1) ω),
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 1) ω - aStar⟫_ℝ + ξ n ω :=
    fun n ↦ (condExp_weightedSqDist_le_pre_monotone_of_exact_step (p := p) hgame hnoise hadapt
      (show 1 ≤ n + 1 by omega) (fun s hs _ ↦ hsched.δ_pos hs)
      (fun s hs _ j ↦ hsched.δ_lt_radius hs j) γ_base (hsched.γ_pos (by omega)).le 1
      (fun i ω ↦ (hγ i (n + 1) ω (by omega)).trans (by rw [Real.rpow_neg_one]))
      haStar_mem).mono fun ω hω ↦ hω.trans_eq <| by
        dsimp only [C₁, C₂, ξ]; rw [add_assoc]; simp_rw [Finset.sum_mul, sub_self, Real.rpow_zero,
          Real.rpow_one]
        exact congrArg (_ + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
          (Finset.sum_congr rfl fun i _ ↦ by ring))
  obtain ⟨htraj, happ⟩ := ae_tendsto_nash_of_strictlyMonotone_drift hgame hmono hnoise hadapt
    (fun k hk ↦ hsched.γ_pos hk) hsched.not_summable_γ (fun k hk ↦ hsched.δ_pos hk)
    (fun k hk i ↦ hsched.δ_lt_radius hk i) hsched.tendsto_δ haStar
    (fun _ ↦ stronglyMeasurable_const) (fun n ↦ .of_forall fun ω ↦ hξ_nn n ω)
    (.of_forall fun _ ↦ (hsched.summable_γ_mul_δ.mul_left C₁).add
      (hsched.summable_γ_sq_div_δ_sq.mul_left C₂)) hdrift
  exact ⟨aStar, ⟨haStar, htraj, happ⟩, fun y hy ↦ haStar_uniq y hy.1⟩

end KnownProbConvergence

/-! ### 3. Theorem 3: Mean-Squared Convergence Rates for Strongly Monotone Games -/
section StronglyMonotoneRate

variable {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} {N : ℕ} {d : Fin N → ℕ}
  {A : ActionSets d} {c : ∀ i, ActionSpace d i} {r L p : Fin N → ℝ} {u : UtilityFn d}
  {β δ₁ : ℝ} {δ_seq : ℕ → ℝ} {γ_seq : Fin N → ℕ → Ω → ℝ} {a₁ : Ω → ProfileSpace d}
  {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}

private lemma stronglyMonotone_recurrence_setup
    (hgame : IsConcaveLipschitzGame A c r L u) (hstrong : IsStronglyMonotoneGame A β u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hγ : ∀ i k ω, 1 ≤ k → γ_seq i k ω = 1 / ((k : ℝ) * p i))
    (hδ : ∀ k, 1 ≤ k → δ_seq k = δ₁ * (k : ℝ) ^ (-(1 / 3 : ℝ)))
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : ∀ i, δ₁ < r i)
    {aStar : ProfileSpace d} (haStar : IsNashEquilibriumOn A u (WithLp.ofLp aStar)) :
    let x : ℕ → ℝ := fun k ↦ ∫ ω, weightedSqDist p 1
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) aStar ∂ℙ
    let H : ℝ := (∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * δ₁) +
      (∑ i : Fin N, (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2))
    (∀ k ≥ 1, 0 ≤ x k) ∧ 0 ≤ H ∧
      (∀ k ≥ 1, x (k + 1) ≤ (1 - 2 * β / (k : ℝ)) * x k + H / (k : ℝ) ^ (4 / 3 : ℝ)) ∧
      (∀ k ≥ 1, 0 ≤ ∫ ω, ‖ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - aStar‖ ^ 2 ∂ℙ ∧
        ∫ ω, ‖ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - aStar‖ ^ 2 ∂ℙ ≤
          2 * (pivotLipFactor A r * δ₁) ^ 2 * (k : ℝ) ^ (-(2 / 3 : ℝ)) + 4 * x k) := by
  have := hnoise.isProbabilityMeasure
  let a_seq := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
  let a_app := ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq
  let x : ℕ → ℝ := fun k ↦ ∫ ω, weightedSqDist p 1 (a_seq k ω) aStar ∂ℙ
  let H : ℝ := (∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * δ₁) +
    (∑ i : Fin N, (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2))
  have haStar_vi := (isNashEquilibriumOn_iff_variationalInequality hgame).mp haStar
  have hvi_inner : ∀ a ∈ piLpStrategySet A, ⟪pseudoGrad u aStar, a - aStar⟫_ℝ ≤ 0 := fun a ha ↦ by
    rw [inner_pseudoGrad_left]; simpa only [PiLp.sub_apply] using haStar_vi.2 a ha
  have hδ_pos (k : ℕ) (hk : 1 ≤ k) : 0 < δ_seq k := by rw [hδ k hk]; positivity
  have hδr (k : ℕ) (hk : 1 ≤ k) (i : Fin N) : δ_seq k < r i := by
    have hr := Real.rpow_le_rpow_of_nonpos zero_lt_one (by exact_mod_cast hk : (1 : ℝ) ≤ k)
      (by norm_num : -(1 / 3 : ℝ) ≤ 0)
    rw [Real.one_rpow] at hr; rw [hδ k hk]
    exact (mul_le_of_le_one_right hδ₁_pos.le hr).trans_lt (hδ₁_lt i)
  have hadapt := isChannelAdaptedStep_of_det ℙ a₁ lam_seq I_seq (fun i k ↦ 1 / ((k : ℝ) * p i)) hγ
  have ha_mem (k ω) : a_seq k ω ∈ piLpStrategySet A :=
    ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω
  have hW_int (k : ℕ) : Integrable (fun ω ↦ weightedSqDist p 1 (a_seq k ω) aStar) ℙ :=
    Integrable.of_bound (((continuous_weightedSqDist p 1 aStar).comp_stronglyMeasurable
      (stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt (fun s hs _ ↦ hδ_pos s hs)
        (fun s hs _ ↦ hδr s hs))).mono ((ogdLbFiltration a₁ lam_seq I_seq).le k)
        ).aestronglyMeasurable (∑ i : Fin N, (1 / 2 : ℝ) * (actionDiam A i) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (weightedSqDist_nonneg (fun i ↦ (hnoise.p_pos i).le) 1 _ _),
          weightedSqDist_one, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_; rw [PiLp.sub_apply]
        linarith [pow_le_pow_left₀ (norm_nonneg _) (hgame.norm_sub_le_actionDiam
          ((mem_piLpStrategySet_iff.mp (ha_mem k ω)) i)
          ((mem_piLpStrategySet_iff.mp haStar_vi.1) i)) 2])
  have hx_nn : ∀ k ≥ 1, 0 ≤ x k := fun k _ ↦
    integral_nonneg fun ω ↦ weightedSqDist_nonneg (fun i ↦ (hnoise.p_pos i).le) 1 _ _
  have hH_nn : 0 ≤ H := add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
    (actionDiam_nonneg A i) (hgame.lipschitz_nonneg i)) (pivotLipFactor_nonneg A r)) hδ₁_pos.le)
    (Finset.sum_nonneg fun i _ ↦ by positivity)
  have hrec : ∀ k ≥ 1, x (k + 1) ≤ (1 - 2 * β / (k : ℝ)) * x k + H / (k : ℝ) ^ (4 / 3 : ℝ) := by
    intro k hk; have hk_pos : 0 < (k : ℝ) := by positivity
    have hae : ℙ[fun ω ↦ weightedSqDist p 1 (a_seq (k + 1) ω) aStar |
          ogdLbFiltration a₁ lam_seq I_seq k] ≤ᵐ[ℙ] fun ω ↦ (1 - 2 * β / (k : ℝ)) *
        weightedSqDist p 1 (a_seq k ω) aStar + H / (k : ℝ) ^ (4 / 3 : ℝ) := by
      filter_upwards [condExp_weightedSqDist_le_pre_monotone_of_exact_step (p := p) hgame hnoise
        hadapt hk (fun s hs _ ↦ hδ_pos s hs) (fun s hs _ j ↦ hδr s hs j) (fun m ↦ 1 / (m : ℝ))
        (by positivity) 1 (fun i ω ↦ by
          rw [hγ i k ω hk, Real.rpow_neg_one, one_div, one_div, mul_inv]) haStar_vi.1] with ω hω
      have hstr : ⟪pseudoGrad u (a_seq k ω), a_seq k ω - aStar⟫_ℝ ≤
          -2 * β * weightedSqDist p 1 (a_seq k ω) aStar := by
        have hm := (isStronglyMonotoneGame_iff_inner_le.mp hstrong) (a_seq k ω) (ha_mem k ω)
          aStar haStar_vi.1
        have hv := hvi_inner (a_seq k ω) (ha_mem k ω)
        rw [← sub_add_cancel (pseudoGrad u (a_seq k ω)) (pseudoGrad u aStar), inner_add_left,
          weightedSqDist_one]; linarith
      have hk13 : (k : ℝ) ^ (-(1 / 3 : ℝ)) * (1 / (k : ℝ)) = 1 / (k : ℝ) ^ (4 / 3 : ℝ) := by
        rw [one_div (k : ℝ), ← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos,
          show -(1 / 3 : ℝ) + -1 = -(4 / 3 : ℝ) by norm_num, Real.rpow_neg hk_pos.le, one_div]
      have hksq : ((k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 * (k : ℝ) ^ 2 = (k : ℝ) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add hk_pos]; congr 1; norm_num
      have hs1 : (∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * (1 / (k : ℝ)) *
          δ_seq k) = (∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * δ₁) /
          (k : ℝ) ^ (4 / 3 : ℝ) := by
        rw [hδ k hk, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [show actionDiam A i * L i * pivotLipFactor A r * (1 / (k : ℝ)) *
            (δ₁ * (k : ℝ) ^ (-(1 / 3 : ℝ))) = (actionDiam A i * L i * pivotLipFactor A r * δ₁) *
            ((k : ℝ) ^ (-(1 / 3 : ℝ)) * (1 / (k : ℝ))) by ring, hk13, mul_one_div]
      have hs2 : (∑ i : Fin N, ((p i) ^ ((1 : ℝ) - 1) * (utilityBound A u i) ^ 2 /
          (2 * (δ_seq k) ^ 2)) * ((1 / (k : ℝ)) / (p i) ^ (1 : ℝ)) ^ 2) = (∑ i : Fin N,
          (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2)) / (k : ℝ) ^ (4 / 3 : ℝ) := by
        rw [hδ k hk, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hk23 : ((k : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Real.rpow_pos_of_pos hk_pos _).ne'
        rw [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, ← hksq]
        field_simp [(hnoise.p_pos i).ne', hk_pos.ne', hk23, hδ₁_pos.ne']
      have hrhs : weightedSqDist p 1 (a_seq k ω) aStar + (1 / (k : ℝ)) *
          (-2 * β * weightedSqDist p 1 (a_seq k ω) aStar) + (∑ i : Fin N, actionDiam A i * L i *
            pivotLipFactor A r * (1 / (k : ℝ)) * δ_seq k) + (∑ i : Fin N, ((p i) ^ ((1 : ℝ) - 1) *
            (utilityBound A u i) ^ 2 / (2 * (δ_seq k) ^ 2)) * ((1 / (k : ℝ)) / (p i) ^ (1 : ℝ)) ^ 2)
          = (1 - 2 * β / (k : ℝ)) * weightedSqDist p 1 (a_seq k ω) aStar +
            H / (k : ℝ) ^ (4 / 3 : ℝ) := by dsimp only [H]; rw [hs1, hs2, add_div]; ring
      linarith [hω, mul_le_mul_of_nonneg_left hstr (by positivity : 0 ≤ (1 / (k : ℝ))), hrhs]
    have hint := integral_mono_ae integrable_condExp
      (((hW_int k).const_mul _).add (integrable_const _)) hae
    simp only [Pi.add_apply] at hint
    rw [integral_condExp ((ogdLbFiltration a₁ lam_seq I_seq).le k)] at hint
    exact hint.trans_eq <| by rw [integral_add ((hW_int k).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have happ : ∀ k ≥ 1, 0 ≤ ∫ ω, ‖a_app k ω - aStar‖ ^ 2 ∂ℙ ∧ ∫ ω, ‖a_app k ω - aStar‖ ^ 2 ∂ℙ ≤
      2 * (pivotLipFactor A r * δ₁) ^ 2 * (k : ℝ) ^ (-(2 / 3 : ℝ)) + 4 * x k := by
    intro k hk; have hδk := hδ_pos k hk; have hδrk := hδr k hk
    have happ_m : Measurable (a_app k) := by
      have hc : Continuous (fun q : ProfileSpace d × (∀ i, UnitSphere d i) ↦
          appliedAction c r (δ_seq k) q.1 q.2) := (PiLp.continuous_toLp 2 (ActionSpace d)).comp
        (continuous_pi fun i ↦ by
          simp only [appliedAction_apply, perturbDir_apply]
          exact ((PiLp.continuous_apply 2 (ActionSpace d) i).comp continuous_fst).add
            (((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
              ((((PiLp.continuous_apply 2 (ActionSpace d) i).comp continuous_fst).sub
                (continuous_const (y := c i))).const_smul (r i)⁻¹)).const_smul (δ_seq k)))
      change Measurable (fun ω ↦ ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
      rw [ogdLbApplied_def]; exact hc.measurable.comp (((stronglyMeasurable_ogdLbTrajectory hgame
        hnoise hadapt (fun s hs _ ↦ hδ_pos s hs) (fun s hs _ ↦ hδr s hs)).measurable.mono
        ((ogdLbFiltration a₁ lam_seq I_seq).le k) le_rfl).prodMk
        (measurable_pi_iff.mpr fun i ↦ hnoise.measurable_lam i hk))
    have happ_int : Integrable (fun ω ↦ ‖a_app k ω - aStar‖ ^ 2) ℙ := Integrable.of_bound
      ((happ_m.sub measurable_const).norm.pow_const 2).stronglyMeasurable.aestronglyMeasurable
      (∑ i : Fin N, (actionDiam A i) ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun i _ ↦ ?_; rw [PiLp.sub_apply]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgame.norm_sub_le_actionDiam
          ((mem_piLpStrategySet_iff.mp (ogdLbApplied_mem_piLpStrategySet hgame γ_seq δ_seq
            hnoise.a₁_mem lam_seq I_seq hδk hδrk ω)) i)
          ((mem_piLpStrategySet_iff.mp haStar_vi.1) i)) 2)
    have hpw (ω) : ‖a_app k ω - aStar‖ ^ 2 ≤ 2 * (pivotLipFactor A r * δ₁) ^ 2 *
        (k : ℝ) ^ (-(2 / 3 : ℝ)) + 4 * weightedSqDist p 1 (a_seq k ω) aStar := by
      have htr := norm_add_le (a_app k ω - a_seq k ω) (a_seq k ω - aStar)
      rw [sub_add_sub_cancel] at htr
      have hnb : ‖a_app k ω - a_seq k ω‖ ≤ pivotLipFactor A r * δ_seq k := by
        simpa only [ogdLbApplied_apply, a_app] using hgame.norm_appliedAction_sub_le (ha_mem k ω)
          hδk.le (fun i ↦ lam_seq i k ω)
      have hbias : ‖a_app k ω - a_seq k ω‖ ^ 2 ≤ (pivotLipFactor A r * δ₁) ^ 2 *
          (k : ℝ) ^ (-(2 / 3 : ℝ)) := (pow_le_pow_left₀ (norm_nonneg _) hnb 2).trans_eq <| by
        rw [hδ k hk, ← mul_assoc, mul_pow, mul_pow, ← Real.rpow_natCast
          ((k : ℝ) ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul (Nat.cast_nonneg k)]; congr 2; norm_num
      rw [weightedSqDist_one]; nlinarith [norm_nonneg (a_app k ω - aStar),
        sq_nonneg (‖a_app k ω - a_seq k ω‖ - ‖a_seq k ω - aStar‖)]
    have him := integral_mono happ_int ((integrable_const _).add ((hW_int k).const_mul 4)) hpw
    simp only [Pi.add_apply] at him
    exact ⟨integral_nonneg fun _ ↦ sq_nonneg _, him.trans_eq <| by
      rw [integral_add (integrable_const _) ((hW_int k).const_mul 4), integral_const,
        probReal_univ, one_smul, integral_const_mul]⟩
  dsimp only; exact ⟨hx_nn, hH_nn, hrec, happ⟩

private lemma stronglyMonotone_applied_rate_of_sqDist_rate {x y g : ℕ → ℝ} {c₀ : ℝ}
    (hx_O : x =O[atTop] g) (h23_O : (fun k : ℕ ↦ (k : ℝ) ^ (-(2 / 3 : ℝ))) =O[atTop] g)
    (hy_bd : ∀ k ≥ 1, 0 ≤ y k ∧ y k ≤ c₀ * (k : ℝ) ^ (-(2 / 3 : ℝ)) + 4 * x k) :
    y =O[atTop] g := (Asymptotics.IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun k hk ↦ by
  obtain ⟨h0, hle⟩ := hy_bd k hk
  rw [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle)]; exact hle)).trans
  ((h23_O.const_mul_left c₀).add (hx_O.const_mul_left 4))

/-- Nash-equilibrium-parameterized form of Theorem 3 (`β ≠ 1 / 6`). -/
theorem theorem3_mean_squared_rate_ne_of_isNashEquilibriumOn
    (hgame : IsConcaveLipschitzGame A c r L u) (hstrong : IsStronglyMonotoneGame A β u)
    (hβ : 0 < β) (hβ_ne : β ≠ 1 / 6) (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hγ : ∀ i k ω, 1 ≤ k → γ_seq i k ω = 1 / ((k : ℝ) * p i))
    (hδ : ∀ k, 1 ≤ k → δ_seq k = δ₁ * (k : ℝ) ^ (-(1 / 3 : ℝ)))
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : ∀ i, δ₁ < r i)
    {aStar : ProfileSpace d} (haStar : IsNashEquilibriumOn A u (WithLp.ofLp aStar)) :
    (fun k : ℕ ↦ ∫ ω,
        ‖ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - aStar‖ ^ 2 ∂ℙ)
      =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-2 * min β (1 / 6))) := by
  let H : ℝ := (∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r * δ₁) +
    (∑ i : Fin N, (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2))
  obtain ⟨hx_nn, hH_nn, hrec, happ⟩ := stronglyMonotone_recurrence_setup
    hgame hstrong hnoise hγ hδ hδ₁_pos hδ₁_lt haStar
  have hx_O : (fun k ↦ ∫ ω, weightedSqDist p 1
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) aStar ∂ℙ)
      =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-2 * min β (1 / 6))) := by
    rcases lt_or_gt_of_ne hβ_ne with hβ_lt | hβ_gt
    · rw [min_eq_left hβ_lt.le]
      exact subcritical_harmonic_recurrence_bound hx_nn hβ hβ_lt hH_nn hrec
    · rw [min_eq_right hβ_gt.le, show (-2 : ℝ) * (1 / 6 : ℝ) = -(1 / 3 : ℝ) by norm_num]
      refine chung_sequence_isBigO (P := 2 * β) (Q := max H 1) hx_nn zero_lt_one le_rfl
        (by norm_num : (0 : ℝ) < 1 / 3) (by linarith)
        (lt_of_lt_of_le zero_lt_one (le_max_right H 1)) (fun _ ↦ by linarith) fun k hk ↦ ?_
      rw [Real.rpow_one, show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num, mul_comm _ (1 - 2 * β / (k : ℝ))]
      have hH_le : H ≤ max H 1 := le_max_left H 1
      exact (hrec k hk).trans (by dsimp only [H] at hH_le ⊢; gcongr)
  have herr_O : (fun k : ℕ ↦ (k : ℝ) ^ (-(2 / 3 : ℝ))) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-2 * min β (1 / 6))) := Asymptotics.IsBigO.of_bound 1
    ((eventually_ge_atTop 1).mono fun k hk ↦ by
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
        (by linarith [min_le_right β (1 / 6 : ℝ)]))
  exact stronglyMonotone_applied_rate_of_sqDist_rate hx_O herr_O happ

/-- **Theorem 3 (non-critical case `β ≠ 1 / 6`)**: for a `β`-strongly monotone
concave Lipschitz game with `β > 0` and `β ≠ 1 / 6`, step sizes `γ_{i,k} = 1 / (k p_i)` and
`δ_k = δ₁ k ^ (-1 / 3)`, the mean-squared error `𝔼[‖â_k - aStar‖²]` decays as
`O(k ^ (-2 * min β (1 / 6)))`. -/
theorem theorem3_mean_squared_rate_ne
    (hgame : IsConcaveLipschitzGame A c r L u) (hstrong : IsStronglyMonotoneGame A β u)
    (hβ : 0 < β) (hβ_ne : β ≠ 1 / 6) (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hγ : ∀ i k ω, 1 ≤ k → γ_seq i k ω = 1 / ((k : ℝ) * p i))
    (hδ : ∀ k, 1 ≤ k → δ_seq k = δ₁ * (k : ℝ) ^ (-(1 / 3 : ℝ)))
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : ∀ i, δ₁ < r i) :
    ∃! aStar : ProfileSpace d, IsNashEquilibriumOn A u (WithLp.ofLp aStar) ∧
      (fun k : ℕ ↦ ∫ ω,
          ‖ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - aStar‖ ^ 2 ∂ℙ)
        =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-2 * min β (1 / 6))) := by
  obtain ⟨aStar, haStar, haStar_uniq⟩ :=
    existsUnique_nashEquilibrium_of_strictlyMonotone hgame (hstrong.isStrictlyMonotoneGame hβ)
  exact ⟨aStar, ⟨haStar, theorem3_mean_squared_rate_ne_of_isNashEquilibriumOn
    hgame hstrong hβ hβ_ne hnoise hγ hδ hδ₁_pos hδ₁_lt haStar⟩, fun y hy ↦ haStar_uniq y hy.1⟩

/-- Nash-equilibrium-parameterized form of Theorem 3 at the critical exponent `β = 1 / 6`. -/
theorem theorem3_mean_squared_rate_critical_of_isNashEquilibriumOn
    (hgame : IsConcaveLipschitzGame A c r L u) (hstrong : IsStronglyMonotoneGame A β u)
    (hβ_eq : β = 1 / 6) (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hγ : ∀ i k ω, 1 ≤ k → γ_seq i k ω = 1 / ((k : ℝ) * p i))
    (hδ : ∀ k, 1 ≤ k → δ_seq k = δ₁ * (k : ℝ) ^ (-(1 / 3 : ℝ)))
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : ∀ i, δ₁ < r i)
    {aStar : ProfileSpace d} (haStar : IsNashEquilibriumOn A u (WithLp.ofLp aStar)) :
    (fun k : ℕ ↦ ∫ ω,
        ‖ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - aStar‖ ^ 2 ∂ℙ)
      =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (k : ℝ)) := by
  subst hβ_eq
  obtain ⟨hx_nn, hH_nn, hrec, happ⟩ := stronglyMonotone_recurrence_setup
    hgame hstrong hnoise hγ hδ hδ₁_pos hδ₁_lt haStar
  have hx_O := critical_harmonic_recurrence_bound hx_nn hH_nn fun k hk ↦ by
    simpa only [show 2 * (1 / 6 : ℝ) = 1 / 3 by norm_num] using hrec k hk
  have herr_O : (fun k : ℕ ↦ (k : ℝ) ^ (-(2 / 3 : ℝ))) =O[atTop]
      (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (k : ℝ)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine Asymptotics.IsBigO.of_bound (Real.log 2)⁻¹ ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
    have hlog_ge : Real.log 2 ≤ Real.log (k : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hk)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _), Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (hlog2.le.trans hlog_ge))]
    calc (k : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega)) (by norm_num)
      _ = (Real.log 2)⁻¹ * ((k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log 2) := by field_simp [hlog2.ne']
      _ ≤ (Real.log 2)⁻¹ * ((k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (k : ℝ)) := by gcongr
  exact stronglyMonotone_applied_rate_of_sqDist_rate hx_O herr_O happ

/-- **Theorem 3 (repaired critical case `β = 1 / 6`)**: at the critical strong
monotonicity modulus `β = 1 / 6` (where `2β - 1 / 3 = 0` invalidates the un-corrected
`O(k ^ (-1/3))` claim in the source paper; see `Papers/arxiv_2205_06968/README.md`), the
mean-squared error `𝔼[‖â_k - aStar‖²]` decays as `O(k ^ (-1 / 3) * log k)`. -/
theorem theorem3_mean_squared_rate_critical
    (hgame : IsConcaveLipschitzGame A c r L u) (hstrong : IsStronglyMonotoneGame A β u)
    (hβ_eq : β = 1 / 6) (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hγ : ∀ i k ω, 1 ≤ k → γ_seq i k ω = 1 / ((k : ℝ) * p i))
    (hδ : ∀ k, 1 ≤ k → δ_seq k = δ₁ * (k : ℝ) ^ (-(1 / 3 : ℝ)))
    (hδ₁_pos : 0 < δ₁) (hδ₁_lt : ∀ i, δ₁ < r i) :
    ∃! aStar : ProfileSpace d, IsNashEquilibriumOn A u (WithLp.ofLp aStar) ∧
      (fun k : ℕ ↦ ∫ ω,
          ‖ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω - aStar‖ ^ 2 ∂ℙ)
        =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (k : ℝ)) := by
  have hβ : 0 < β := hβ_eq ▸ by norm_num
  obtain ⟨aStar, haStar, haStar_uniq⟩ :=
    existsUnique_nashEquilibrium_of_strictlyMonotone hgame (hstrong.isStrictlyMonotoneGame hβ)
  exact ⟨aStar, ⟨haStar, theorem3_mean_squared_rate_critical_of_isNashEquilibriumOn
    hgame hstrong hβ_eq hnoise hγ hδ hδ₁_pos hδ₁_lt haStar⟩, fun y hy ↦ haStar_uniq y hy.1⟩

end StronglyMonotoneRate

/-! ### 4. Theorem 4: Almost-Sure Convergence with Unknown Loss Probabilities -/
section UnknownProbConvergence

private noncomputable def preStepEmpirical {N : ℕ} {Ω : Type*}
    (I_seq : Fin N → ℕ → Ω → ℝ) (q : ℝ) (i : Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  1 / (updateCount I_seq i (k - 1) ω + 1) ^ q

private lemma updateCount_nonneg {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d} {p : Fin N → ℝ} {a₁ : Ω → ProfileSpace d}
    {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) (i : Fin N) (k : ℕ) (ω : Ω) :
    0 ≤ updateCount I_seq i k ω :=
  (updateCount_apply I_seq i k ω).symm ▸ Finset.sum_nonneg fun t ht ↦ by
    rcases hnoise.I_eq_zero_or_one i (Finset.mem_Icc.mp ht).1 ω with h0 | h1 <;> linarith

private lemma condExp_preStep_indicator_eqs
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} {N : ℕ} {d : Fin N → ℕ}
    {A : ActionSets d} {p : Fin N → ℝ} {q : ℝ} {γ_seq : Fin N → ℕ → Ω → ℝ}
    {a₁ : Ω → ProfileSpace d} {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) (hq_nn : 0 ≤ q)
    (hγ : ∀ i k ω, 1 ≤ k → γ_seq i k ω = empiricalStepSize I_seq q i k ω)
    (i : Fin N) {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k] (preStepEmpirical I_seq q i k) ∧
    (ℙ[fun ω' ↦ |γ_seq i k ω' - (k : ℝ) ^ (-q) * (p i) ^ (-q)| * I_seq i k ω' |
        ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ]
      fun ω ↦ |preStepEmpirical I_seq q i k ω - 1 / ((k : ℝ) ^ q * (p i) ^ q)| * p i) ∧
    (ℙ[fun ω' ↦ (γ_seq i k ω') ^ 2 * I_seq i k ω' |
        ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ]
      fun ω ↦ (preStepEmpirical I_seq q i k ω) ^ 2 * p i) := by
  have := hnoise.isProbabilityMeasure
  have huc_m : Measurable[ogdLbFiltration a₁ lam_seq I_seq k]
      (fun ω ↦ updateCount I_seq i (k - 1) ω) := by
    simp_rw [updateCount_def]
    exact Finset.measurable_sum (Finset.Icc 1 (k - 1)) fun t ht ↦ measurable_I_seq_ogdLbFiltration
      a₁ lam_seq (hnoise.measurable_I i (Finset.mem_Icc.mp ht).1) (Finset.mem_Icc.mp ht).1
      (by have := (Finset.mem_Icc.mp ht).2; omega)
  have hpre_sm : StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k]
      (preStepEmpirical I_seq q i k) :=
    (measurable_const.div ((huc_m.add measurable_const).pow_const q)).stronglyMeasurable
  have hpre_bd (ω) : 0 ≤ preStepEmpirical I_seq q i k ω ∧ preStepEmpirical I_seq q i k ω ≤ 1 := by
    have := updateCount_nonneg hnoise i (k - 1) ω; dsimp only [preStepEmpirical]
    refine ⟨by positivity, ?_⟩; rw [one_div]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hq_nn)
  have hI_int : Integrable (I_seq i k) ℙ := Integrable.of_bound
    (hnoise.measurable_I i hk).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rcases hnoise.I_eq_zero_or_one i hk ω with h | h <;> simp [h])
  have pull_I {f : Ω → ℝ} (hf : StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq k] f)
      {B : ℝ} (hbd : ∀ ω, |f ω| ≤ B) : ℙ[fun ω' ↦ f ω' * I_seq i k ω' |
        ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ] fun ω ↦ f ω * p i := by
    have hf_int : Integrable (fun ω' ↦ f ω' * I_seq i k ω') ℙ := Integrable.of_bound
      ((hf.mono ((ogdLbFiltration a₁ lam_seq I_seq).le k)).aestronglyMeasurable.mul
        (hnoise.measurable_I i hk).aestronglyMeasurable) B (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]; rcases hnoise.I_eq_zero_or_one i hk ω with h0 | h1
      · simpa [h0] using (abs_nonneg (f ω)).trans (hbd ω)
      · simpa [h1] using hbd ω)
    rw [show (fun ω' ↦ f ω' * I_seq i k ω') = f * I_seq i k from rfl]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hf_int hI_int,
      condExp_I_seq_ae_eq hnoise i hk] with ω hmul hI; simpa only [Pi.mul_apply, hI] using hmul
  have hγ_eq_pre (ω) (hI1 : I_seq i k ω = 1) : γ_seq i k ω = preStepEmpirical I_seq q i k ω := by
    rw [hγ i k ω hk, empiricalStepSize_apply, preStepEmpirical]; simp_rw [updateCount_apply]
    have hsplit : ∑ t ∈ Finset.Icc 1 k, I_seq i t ω =
        (∑ t ∈ Finset.Icc 1 (k - 1), I_seq i t ω) + I_seq i k ω := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Finset.sum_Icc_succ_top (by omega), show k - 1 + 1 = k by omega]
    rw [hsplit, hI1]
  let c₀ : ℝ := 1 / ((k : ℝ) ^ q * (p i) ^ q)
  refine ⟨hpre_sm, ?_, ?_⟩
  · rw [show (fun ω' ↦ |γ_seq i k ω' - (k : ℝ) ^ (-q) * (p i) ^ (-q)| * I_seq i k ω') =
        fun ω' ↦ |preStepEmpirical I_seq q i k ω' - c₀| * I_seq i k ω' from funext fun ω' ↦ by
      rcases hnoise.I_eq_zero_or_one i hk ω' with h0 | h1 <;>
        [simp [h0]; rw [hγ_eq_pre ω' h1, Real.rpow_neg (Nat.cast_nonneg k),
          Real.rpow_neg (hnoise.p_pos i).le, ← mul_inv, ← one_div]]]
    exact pull_I (continuous_abs.comp_stronglyMeasurable (hpre_sm.sub stronglyMeasurable_const))
      (B := 1 + |c₀|) fun ω ↦ by
        rw [abs_abs]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hpre_bd ω).1]; linarith [(hpre_bd ω).2])
  · rw [show (fun ω' ↦ (γ_seq i k ω') ^ 2 * I_seq i k ω') = fun ω' ↦
        (preStepEmpirical I_seq q i k ω') ^ 2 * I_seq i k ω' from funext fun ω' ↦ by
      rcases hnoise.I_eq_zero_or_one i hk ω' with h0 | h1 <;> [simp [h0]; rw [hγ_eq_pre ω' h1]]]
    exact pull_I (hpre_sm.pow 2) (B := 1) fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; have := (hpre_bd ω).1; have := (hpre_bd ω).2; nlinarith

/-- **Theorem 4**: when loss probabilities `p_i` are
unknown and players use empirical update-count step sizes `γ_{i,k} = 1 / (Γ_i^k)^q` with
`q ∈ (1 / 2, 1]`, both `ogdLbTrajectory` and `ogdLbApplied` converge almost surely to the unique
Nash equilibrium `aStar`. -/
theorem theorem4_unknown_prob_ae_tendsto_nashEquilibrium
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} {N : ℕ} {d : Fin N → ℕ}
    {A : ActionSets d} {c : ∀ i, ActionSpace d i} {r L p : Fin N → ℝ} {u : UtilityFn d}
    {q : ℝ} {δ_seq : ℕ → ℝ} {γ_seq : Fin N → ℕ → Ω → ℝ} {a₁ : Ω → ProfileSpace d}
    {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}
    (hgame : IsConcaveLipschitzGame A c r L u) (hmono : IsStrictlyMonotoneGame A u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) (hq : q ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (hγ : ∀ i k ω, 1 ≤ k → γ_seq i k ω = empiricalStepSize I_seq q i k ω)
    (hδ_pos : ∀ k, 1 ≤ k → 0 < δ_seq k) (hδ_anti : AntitoneOn δ_seq (Set.Ici 1))
    (hδr : ∀ i, δ_seq 1 < r i) (hδ_tend : Tendsto δ_seq atTop (𝓝 0))
    (hδ_sum1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-q) * δ_seq (n + 1)))
    (hδ_sum2 : Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ (-2 * q) * (δ_seq (n + 1)) ^ (-2 : ℝ))) :
    ∃! aStar : ProfileSpace d, IsNashEquilibriumOn A u (WithLp.ofLp aStar) ∧
      (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
        atTop (𝓝 aStar)) ∧
      (∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
        atTop (𝓝 aStar)) := by
  have := hnoise.isProbabilityMeasure
  have hq_pos : 0 < q := by linarith [hq.1]
  obtain ⟨aStar, haStar, haStar_uniq⟩ :=
    existsUnique_nashEquilibrium_of_strictlyMonotone hgame hmono
  have haStar_mem := ((isNashEquilibriumOn_iff_variationalInequality hgame).mp haStar).1
  have hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq :=
    (isChannelAdaptedStep_iff).mpr fun i k hk ↦ by
      rw [show γ_seq i k = empiricalStepSize I_seq q i k from funext fun ω ↦ hγ i k ω hk]
      exact (isChannelAdaptedStep_iff.mp (isChannelAdaptedStep_of_empirical hnoise q)) i k hk
  have hδ_lt_r : ∀ k, 1 ≤ k → ∀ i, δ_seq k < r i := fun k hk i ↦
    lt_of_le_of_lt (hδ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk) (hδr i)
  have hγ_ns : ¬ Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-q)) := fun hsum ↦ by
    have h0 := (summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ) ^ (-q)) 1).mp <| by
      simpa only [Nat.cast_add, Nat.cast_one] using hsum
    rw [Real.summable_nat_rpow] at h0; linarith [hq.2]
  let ξ : ℕ → Ω → ℝ := fun n ω ↦
    (∑ i : Fin N, (gradInnerBound A u i + actionDiam A i * L i * pivotLipFactor A r *
      δ_seq (n + 1)) * (p i) ^ (q - 1) * (|preStepEmpirical I_seq q i (n + 1) ω -
        1 / (((n + 1 : ℕ) : ℝ) ^ q * (p i) ^ q)| * p i)) +
    (∑ i : Fin N, actionDiam A i * L i * pivotLipFactor A r *
      ((n + 1 : ℕ) : ℝ) ^ (-q) * δ_seq (n + 1)) +
    (∑ i : Fin N, ((p i) ^ (q - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq (n + 1)) ^ 2)) *
      ((preStepEmpirical I_seq q i (n + 1) ω) ^ 2 * p i))
  have hpre (n i) := condExp_preStep_indicator_eqs hnoise hq_pos.le hγ i (by omega : 1 ≤ n + 1)
  have hξ_adp : ∀ n, StronglyMeasurable[ogdLbFiltration a₁ lam_seq I_seq (n + 1)] (ξ n) := fun n ↦
    ((Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      ((continuous_abs.measurable.comp ((hpre n i).1.measurable.sub measurable_const)).mul
        measurable_const)).add (Finset.measurable_sum Finset.univ fun _ _ ↦
      measurable_const)).add (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      (((hpre n i).1.measurable.pow_const 2).mul measurable_const)) |>.stronglyMeasurable
  have hp_nn (i : Fin N) : 0 ≤ p i := (hnoise.p_pos i).le
  have hpw_nn (i : Fin N) : 0 ≤ (p i) ^ (q - 1) := (Real.rpow_pos_of_pos (hnoise.p_pos i) _).le
  have hc_nn (i : Fin N) (k : ℕ) (hk : 1 ≤ k) :
      0 ≤ gradInnerBound A u i + actionDiam A i * L i * pivotLipFactor A r * δ_seq k := by
    have := gradInnerBound_nonneg A u i; have := actionDiam_nonneg A i
    have := hgame.lipschitz_nonneg i; have := pivotLipFactor_nonneg A r
    have := (hδ_pos k hk).le; positivity
  have hξ_nn : ∀ n, 0 ≤ᵐ[ℙ] ξ n := fun n ↦ .of_forall fun ω ↦ add_nonneg (add_nonneg
    (Finset.sum_nonneg fun i _ ↦ by
      have := hc_nn i (n + 1) (by omega); have := hpw_nn i; have := hp_nn i; positivity)
    (Finset.sum_nonneg fun i _ ↦ by
      have := actionDiam_nonneg A i; have := hgame.lipschitz_nonneg i
      have := pivotLipFactor_nonneg A r; have := (hδ_pos (n + 1) (by omega)).le; positivity))
    (Finset.sum_nonneg fun i _ ↦ by
      have := hp_nn i; have := hpw_nn i; have := utilityBound_nonneg A u i; positivity)
  have hdrift : ∀ n : ℕ, ℙ[fun ω ↦ weightedSqDist p q
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 2) ω) aStar |
        ogdLbFiltration a₁ lam_seq I_seq (n + 1)] ≤ᵐ[ℙ] fun ω ↦ weightedSqDist p q
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 1) ω) aStar +
        ((n + 1 : ℕ) : ℝ) ^ (-q) * ⟪pseudoGrad u
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 1) ω),
          ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (n + 1) ω - aStar⟫_ℝ + ξ n ω := by
    intro n
    filter_upwards [condExp_weightedSqDist_le_pre_monotone_indicator (p := p) hgame hnoise hadapt
        (show 1 ≤ n + 1 by omega) (fun s hs _ ↦ hδ_pos s hs) (fun s hs _ j ↦ hδ_lt_r s hs j)
        (fun m ↦ (m : ℝ) ^ (-q)) (Real.rpow_nonneg (Nat.cast_nonneg _) _) q haStar_mem
        (gradInnerBound A u) fun i a ha ↦ hgame.abs_inner_partialGrad_le_gradInnerBound ha
          ((mem_piLpStrategySet_iff.mp haStar_mem) i),
      ae_all_iff.mpr fun i ↦ (hpre n i).2.1,
      ae_all_iff.mpr fun i ↦ (hpre n i).2.2] with ω hω he1 he2
    simp only [he1, he2] at hω; exact hω.trans_eq (by dsimp only [ξ]; ring)
  let σ : ℝ := min (1 / 4 : ℝ) ((q - 1 / 2) / 2)
  have hσ_mem : σ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (by linarith [hq.1]), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hpser_tail : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 + q - σ))) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 2 + q - σ))) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith [min_le_right (1 / 4 : ℝ) ((q - 1 / 2) / 2), hq.1]))
  have hξ_sum : ∀ᵐ ω ∂ℙ, Summable (fun n ↦ ξ n ω) := by
    filter_upwards [preStepEmpirical_ae_eventually_bounds ℙ hnoise.p_pos
      (fun i k hk ↦ (hnoise.measurable_I i hk).aemeasurable) hnoise.I_eq_zero_or_one
      hnoise.integral_I hnoise.indep_channel_time hq hσ_mem zero_lt_one] with ω ⟨k₀, _, hbd_ω⟩
    have hT1_i (i : Fin N) : Summable (fun n ↦
        (gradInnerBound A u i + actionDiam A i * L i * pivotLipFactor A r * δ_seq (n + 1)) *
          (p i) ^ (q - 1) * (|preStepEmpirical I_seq q i (n + 1) ω -
            1 / (((n + 1 : ℕ) : ℝ) ^ q * (p i) ^ q)| * p i)) := by
      let K₁ : ℝ := (gradInnerBound A u i + actionDiam A i * L i * pivotLipFactor A r * δ_seq 1) *
        (p i) ^ (q - 1) * (2 * q / (p i) ^ 2 * p i)
      refine (summable_nat_add_iff k₀).mp <| Summable.of_nonneg_of_le (fun m ↦ by
        have := hc_nn i (m + k₀ + 1) (by omega); have := hpw_nn i; have := hp_nn i; positivity)
        (fun m ↦ ?_) ((hpser_tail.comp_injective (add_left_injective k₀)).mul_left K₁)
      have hbd : |preStepEmpirical I_seq q i (m + k₀ + 1) ω - 1 / (((m + k₀ + 1 : ℕ) : ℝ) ^ q *
          (p i) ^ q)| ≤ (2 * q / (p i) ^ 2) * ((m + k₀ + 1 : ℕ) : ℝ) ^ (-(1 / 2 + q - σ)) :=
        (hbd_ω (m + k₀ + 1) (by omega) i).2.trans_eq <| by
          rw [mul_one, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv, mul_inv,
            div_eq_mul_inv]; ring
      have := hδ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by omega))
        (by omega : 1 ≤ m + k₀ + 1)
      have := actionDiam_nonneg A i; have := hgame.lipschitz_nonneg i
      have := pivotLipFactor_nonneg A r
      calc _ ≤ (gradInnerBound A u i + actionDiam A i * L i * pivotLipFactor A r * δ_seq 1) *
            (p i) ^ (q - 1) * ((2 * q / (p i) ^ 2 * p i) *
              ((m + k₀ + 1 : ℕ) : ℝ) ^ (-(1 / 2 + q - σ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by gcongr) (hpw_nn i))
              ((mul_le_mul_of_nonneg_right hbd (hp_nn i)).trans_eq (by ring))
              (mul_nonneg (abs_nonneg _) (hp_nn i))
              (mul_nonneg (hc_nn i 1 le_rfl) (hpw_nn i))
        _ = K₁ * ((m + k₀ + 1 : ℕ) : ℝ) ^ (-(1 / 2 + q - σ)) := by dsimp only [K₁]; ring
    have hT3_i (i : Fin N) : Summable (fun n ↦
        ((p i) ^ (q - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq (n + 1)) ^ 2)) *
          ((preStepEmpirical I_seq q i (n + 1) ω) ^ 2 * p i)) := by
      let K₃ : ℝ := (p i) ^ (q - 1) * (utilityBound A u i) ^ 2 / 2 *
        ((2 : ℝ) ^ (2 * q) / (p i) ^ (2 * q) * p i)
      refine (summable_nat_add_iff k₀).mp <| Summable.of_nonneg_of_le (fun _ ↦ by
        have := hp_nn i; have := hpw_nn i; have := utilityBound_nonneg A u i; positivity)
        (fun m ↦ ?_) ((hδ_sum2.comp_injective (add_left_injective k₀)).mul_left K₃)
      have hk_nn : 0 ≤ ((m + k₀ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hsq_rpow (x : ℝ) (hx : 0 ≤ x) : (x ^ q) ^ 2 = x ^ (2 * q) := by
        rw [← Real.rpow_natCast (x ^ q) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm]
      have hpos_pre : 0 ≤ preStepEmpirical I_seq q i (m + k₀ + 1) ω := by
        have := updateCount_nonneg hnoise i (m + k₀ + 1 - 1) ω
        dsimp only [preStepEmpirical]; positivity
      have hsq_le : (preStepEmpirical I_seq q i (m + k₀ + 1) ω) ^ 2 ≤
          ((2 : ℝ) ^ (2 * q) / (p i) ^ (2 * q)) * ((m + k₀ + 1 : ℕ) : ℝ) ^ (-2 * q) := by
        refine (pow_le_pow_left₀ hpos_pre (hbd_ω (m + k₀ + 1) (by omega) i).1 2).trans_eq ?_
        rw [div_pow, mul_pow, hsq_rpow 2 zero_le_two, hsq_rpow (p i) (hp_nn i), hsq_rpow _ hk_nn,
          show (-2 : ℝ) * q = -(2 * q) by ring, Real.rpow_neg hk_nn, div_eq_mul_inv, mul_inv,
          div_eq_mul_inv]; ring
      calc _ ≤ ((p i) ^ (q - 1) * (utilityBound A u i) ^ 2 / (2 * (δ_seq (m + k₀ + 1)) ^ 2)) *
            (((2 : ℝ) ^ (2 * q) / (p i) ^ (2 * q)) * ((m + k₀ + 1 : ℕ) : ℝ) ^ (-2 * q) * p i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_le (hp_nn i))
              (by have := hpw_nn i; have := utilityBound_nonneg A u i; positivity)
        _ = K₃ * (((m + k₀ + 1 : ℕ) : ℝ) ^ (-2 * q) * (δ_seq (m + k₀ + 1)) ^ (-2 : ℝ)) := by
            dsimp only [K₃]; rw [show (δ_seq (m + k₀ + 1)) ^ (-2 : ℝ) =
              ((δ_seq (m + k₀ + 1)) ^ 2)⁻¹ by rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg (hδ_pos (m + k₀ + 1) (by omega)).le, Real.rpow_natCast]]; ring
    exact ((summable_sum fun i _ ↦ hT1_i i).add (summable_sum fun i _ ↦ by
      simpa only [mul_assoc] using hδ_sum1.mul_left
        (actionDiam A i * L i * pivotLipFactor A r))).add (summable_sum fun i _ ↦ hT3_i i)
  obtain ⟨htraj, happ⟩ := ae_tendsto_nash_of_strictlyMonotone_drift hgame hmono hnoise hadapt
    (fun k hk ↦ Real.rpow_pos_of_pos (by positivity) (-q)) hγ_ns hδ_pos hδ_lt_r hδ_tend
    haStar hξ_adp hξ_nn hξ_sum hdrift
  exact ⟨aStar, ⟨haStar, htraj, happ⟩, fun y hy ↦ haStar_uniq y hy.1⟩

end UnknownProbConvergence

end Papers.arxiv_2205_06968
