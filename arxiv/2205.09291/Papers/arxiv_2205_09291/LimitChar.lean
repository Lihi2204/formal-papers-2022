module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_09291.Disintegration
public import Papers.arxiv_2205_09291.TightnessAndUpper
public import Papers.arxiv_2205_09291.UpperMartingale

import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Characterization of Weak Limit Points: Disintegration and ODE Dynamics (`lemchar` (a)–(b))

This module formalizes Lemma 7(a)–(b) ( (a)–(b), ) of Budhiraja
and Waterbury (`arXiv:2205.09291v1`), together with the weak-convergence test-functional and
discounted ramp-limit helpers shared with Lemma 7(c)–(e) in `LaplaceUpper`:

- **(a)** `(Λ̌^* : Measure (Fin d × ℝ≥0)).snd = lebNNReal` `P_star`-almost surely, so `Λ̌^*`
  disintegrates as `actionDisint Λ̌^*` against Lebesgue measure
  (`actionDisint_apply_singleton_prod`);
- **(b)** `Ľ^*` solves the controlled ODE `SolvesControlEq (Ľ^* 0) (actionDisint Λ̌^*) Ľ^*`
  `P_star`-almost surely.

Instead of invoking Skorohod representation, we prove each identity directly on `LimitSpace d` via
bounded continuous `z ↦ min 1 ((φ z) ^ 2)` test functionals, countable intersections over
`(x : Fin d, q : ℚ≥0, m : ℕ)`, dominated convergence along the ramp family `rampFun q m`, and
rational-interval density.

## Main declarations

- `Papers.arxiv_2205_09291.feedbackTupleLaw`, `discountedControlMeasure_real_singleton_Iic`
- `Papers.arxiv_2205_09291.ae_eq_zero_of_tendsto_integral_min_sq`,
  `Papers.arxiv_2205_09291.integral_feedbackTupleLaw_min_sq`,
  `Papers.arxiv_2205_09291.tendsto_integral_feedback_min_sq_zero_of_bound`,
  `Papers.arxiv_2205_09291.continuous_weightedPathIntegral`,
  `Papers.arxiv_2205_09291.tendsto_integral_rampExpProdCc`
- `Papers.arxiv_2205_09291.limitPoint_snd_eq_lebNNReal`: Lemma 7(a)
- `Papers.arxiv_2205_09291.limitPoint_solvesControlEq`: Lemma 7(b)

## Source correspondence

- Section 2.1 (Lemma 7  (a)–(b), , ,
  , ):
  `limitPoint_snd_eq_lebNNReal`, `limitPoint_solvesControlEq`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction CompactlySupported

namespace Papers.arxiv_2205_09291

section LimitChar

variable {d : ℕ}

local instance instSecondCountableProbProdFinNNReal' {d : ℕ} :
    SecondCountableTopology (ProbabilityMeasure (Fin d × ℝ≥0)) :=
  MeasureTheory.ProbabilityMeasure.instSecondCountableTopology

local instance instBorelSpaceProbProdFinNNReal' {d : ℕ} :
    BorelSpace (ProbabilityMeasure (Fin d × ℝ≥0)) :=
  TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace

local instance instCountableNNRat' : Countable ℚ≥0 :=
  Subtype.countable

/-- Canonical feedback tuple law along horizon `n ≥ 1` and feedback policy `π : FeedbackPolicy d n`.
-/
noncomputable abbrev feedbackTupleLaw (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) {n : ℕ} (hn : 1 ≤ n)
    (π : FeedbackPolicy d n) : ProbabilityMeasure (LimitSpace d) :=
  controlledTupleLaw A hA hn (controlledPathLaw x₀ n π)
    (fun i w ↦ w i) (fun i ↦ measurable_pi_apply i)
    (fun k w ↦ π k (pathPrefix w k.1 k.2.le)) (fun _ ↦ measurable_of_countable _)

/-- If `P_seq → P_star` weakly on `LimitSpace d`, `φ : LimitSpace d → ℝ` is continuous, and
`∫ min 1 ((φ z)^2) dP_seq k → 0`, then `φ z = 0` for `P_star`-almost every `z`. -/
lemma ae_eq_zero_of_tendsto_integral_min_sq {P_seq : ℕ → ProbabilityMeasure (LimitSpace d)}
    {P_star : ProbabilityMeasure (LimitSpace d)} (hlim : Tendsto P_seq atTop (𝓝 P_star))
    {φ : LimitSpace d → ℝ} (hφ : Continuous φ)
    (htend : Tendsto (fun k ↦ ∫ z, min (1 : ℝ) ((φ z) ^ 2) ∂(P_seq k : Measure (LimitSpace d)))
      atTop (𝓝 0)) :
    ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), φ z = 0 := by
  let ψ : BoundedContinuousFunction (LimitSpace d) ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun z ↦ min (1 : ℝ) ((φ z) ^ 2), continuous_const.min (hφ.pow 2)⟩ 1
      fun z₁ z₂ ↦ by
        have h1 (z : LimitSpace d) : 0 ≤ min (1 : ℝ) ((φ z) ^ 2) ∧ min (1 : ℝ) ((φ z) ^ 2) ≤ 1 :=
          ⟨le_min zero_le_one (sq_nonneg _), min_le_left _ _⟩
        change dist (min (1 : ℝ) ((φ z₁) ^ 2)) (min (1 : ℝ) ((φ z₂) ^ 2)) ≤ 1
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [(h1 z₁).1, (h1 z₂).2], by linarith [(h1 z₁).2, (h1 z₂).1]⟩
  have hw := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) ψ
  have hzero : ∫ z, ψ z ∂(P_star : Measure (LimitSpace d)) = 0 := tendsto_nhds_unique hw htend
  have hnn : 0 ≤ᵐ[(P_star : Measure (LimitSpace d))] fun z ↦ ψ z :=
    Eventually.of_forall fun z ↦ le_min zero_le_one (sq_nonneg _)
  have hint_ψ : Integrable ψ (P_star : Measure (LimitSpace d)) :=
    Integrable.of_bound ψ.continuous.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by
        change ‖min (1 : ℝ) ((φ z) ^ 2)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
        exact min_le_left _ _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint_ψ).mp hzero
  filter_upwards [hae] with z hz
  have hmin0 : min (1 : ℝ) ((φ z) ^ 2) = 0 := hz
  rcases min_cases (1 : ℝ) ((φ z) ^ 2) with ⟨h1, _⟩ | ⟨h2, _⟩
  · linarith
  · exact sq_eq_zero_iff.mp (h2.symm.trans hmin0)

/-- Pullback formula for `∫ min 1 ((φ z)^2)` under `feedbackTupleLaw`. -/
lemma integral_feedbackTupleLaw_min_sq (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) {n : ℕ} (hn : 1 ≤ n)
    (π : FeedbackPolicy d n) {φ : LimitSpace d → ℝ} (hφ : Continuous φ) :
    ∫ z, min (1 : ℝ) ((φ z) ^ 2) ∂(feedbackTupleLaw A hA x₀ hn π : Measure (LimitSpace d)) =
      ∫ w, min (1 : ℝ)
        ((φ (controlledTuple A hA n hn (fun i v ↦ v i)
          (fun k v ↦ π k (pathPrefix v k.1 k.2.le)) w)) ^ 2)
        ∂(controlledPathLaw x₀ n π) := by
  have hf : Continuous (fun z : LimitSpace d ↦ min (1 : ℝ) ((φ z) ^ 2)) :=
    continuous_const.min (hφ.pow 2)
  rw [toMeasure_controlledTupleLaw]
  exact integral_map (f := fun z : LimitSpace d ↦ min (1 : ℝ) ((φ z) ^ 2))
    (measurable_controlledTuple A hA hn (fun i ↦ measurable_pi_apply i)
      (fun _ ↦ measurable_of_countable _)).aemeasurable
    hf.measurable.aestronglyMeasurable

/-- Vanishing of `∫ min 1 ((φ z)^2) d(feedbackTupleLaw ...)` under a deterministic pathwise bound
`err k → 0`. -/
lemma tendsto_integral_feedback_min_sq_zero_of_bound (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k) (π : ∀ k, FeedbackPolicy d (N k))
    {φ : LimitSpace d → ℝ} (hφ : Continuous φ)
    {err : ℕ → ℝ} (herr_tend : Tendsto err atTop (𝓝 0))
    (hbd : ∀ᶠ k in atTop, ∀ w : Fin (N k + 1) → Fin d,
      |φ (controlledTuple A hA (N k) (hN_pos k) (fun i v ↦ v i)
          (fun j v ↦ π k j (pathPrefix v j.1 j.2.le)) w)| ≤ err k) :
    Tendsto (fun k ↦ ∫ z, min (1 : ℝ) ((φ z) ^ 2)
        ∂(feedbackTupleLaw A hA x₀ (hN_pos k) (π k) : Measure (LimitSpace d)))
      atTop (𝓝 0) := by
  have hsq_tend : Tendsto (fun k ↦ min (1 : ℝ) ((max (err k) 0) ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min
      ((herr_tend.max (tendsto_const_nhds (x := (0 : ℝ)))).pow 2)
  refine squeeze_zero' (Eventually.of_forall fun k ↦ integral_nonneg fun _ ↦
    le_min zero_le_one (sq_nonneg _)) ?_ hsq_tend
  filter_upwards [hbd] with k hk
  rw [integral_feedbackTupleLaw_min_sq A hA x₀ (hN_pos k) (π k) hφ]
  have hProb : IsProbabilityMeasure (controlledPathLaw x₀ (N k) (π k)) :=
    (isControlledChain_controlledPathLaw x₀ (N k) (π k)).1
  calc
    ∫ w, min (1 : ℝ)
        ((φ (controlledTuple A hA (N k) (hN_pos k) (fun i v ↦ v i)
          (fun j v ↦ π k j (pathPrefix v j.1 j.2.le)) w)) ^ 2)
        ∂(controlledPathLaw x₀ (N k) (π k))
        ≤ ∫ _ : Fin (N k + 1) → Fin d, min (1 : ℝ) ((max (err k) 0) ^ 2)
            ∂(controlledPathLaw x₀ (N k) (π k)) := by
          refine integral_mono Integrable.of_finite Integrable.of_finite fun w ↦ ?_
          refine min_le_min le_rfl ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hk w).trans (le_max_left _ _)) 2
    _ = min (1 : ℝ) ((max (err k) 0) ^ 2) := by simp

/-- Continuity of a weighted finite-horizon integral functional on
`C(ℝ≥0, ProbabilityMeasure (Fin d))` for the compact-open topology. -/
lemma continuous_weightedPathIntegral {w : ℝ → ℝ} (hw : Continuous w) {C : ℝ}
    (hC : 0 ≤ C) (hw_bd : ∀ s : ℝ, 0 ≤ s → |w s| ≤ C)
    {post : C(ProbabilityMeasure (Fin d), ℝ)} (T : ℝ≥0) :
    Continuous (fun M : C(ℝ≥0, ProbabilityMeasure (Fin d)) ↦
      ∫ s in (0 : ℝ)..(T : ℝ), w s * post (M s.toNNReal)) := by
  rw [continuous_iff_continuousAt]
  intro M
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_iff_exists_mem]
  rcases eq_or_lt_of_le (NNReal.coe_nonneg T) with hT0 | hT_pos
  · refine ⟨Set.univ, Filter.univ_mem, fun M' _ ↦ ?_⟩
    rw [Real.dist_eq, ← hT0, intervalIntegral.integral_same, intervalIntegral.integral_same,
      sub_self, abs_zero]
    exact hε
  · let B : ℝ := (C + 1) * (T : ℝ)
    have hB_pos : 0 < B := mul_pos (by linarith) hT_pos
    let K : Set ℝ≥0 := Set.Icc 0 T
    have hK : IsCompact K := isCompact_Icc
    let V : Set ℝ := {r | |r| < ε / (2 * B)}
    have hV : IsOpen V := isOpen_lt continuous_abs continuous_const
    let U : Set C(ℝ≥0, ProbabilityMeasure (Fin d)) :=
      (fun M' ↦ post.comp M' - post.comp M) ⁻¹' {f : C(ℝ≥0, ℝ) | Set.MapsTo (⇑f) K V}
    have hU_open : IsOpen U :=
      (ContinuousMap.isOpen_setOfPred_mapsTo hK hV).preimage
        ((ContinuousMap.continuous_postcomp post).sub continuous_const)
    have hM_mem : M ∈ U := fun s _ ↦ by
      change |post (M s) - post (M s)| < ε / (2 * B)
      rw [sub_self, abs_zero]; positivity
    refine ⟨U, hU_open.mem_nhds hM_mem, fun M' hU' ↦ ?_⟩
    have hint (L : C(ℝ≥0, ProbabilityMeasure (Fin d))) :
        IntervalIntegrable (fun s : ℝ ↦ w s * post (L s.toNNReal)) volume 0 (T : ℝ) :=
      (hw.mul (post.continuous.comp (L.continuous.comp continuous_real_toNNReal)))
        |>.intervalIntegrable 0 (T : ℝ)
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint M') (hint M)]
    have hbd :
        |∫ s in (0 : ℝ)..(T : ℝ), (w s * post (M' s.toNNReal) - w s * post (M s.toNNReal))| ≤
          ∫ _ in (0 : ℝ)..(T : ℝ), (C * (ε / (2 * B))) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hT_pos.le).trans ?_
      refine intervalIntegral.integral_mono_on hT_pos.le
        ((hint M').sub (hint M)).abs intervalIntegrable_const fun s hs ↦ ?_
      rw [← mul_sub, abs_mul]
      have hsK : s.toNNReal ∈ K := ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      exact mul_le_mul (hw_bd s hs.1) (hU' hsK).le (abs_nonneg _) hC
    have hconst : ∫ _ in (0 : ℝ)..(T : ℝ), (C * (ε / (2 * B))) ≤ ε / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have hle : (T : ℝ) * (C * (ε / (2 * B))) = (C * (T : ℝ) / B) * (ε / 2) := by
        rw [div_mul_eq_div_div_swap]; ring
      rw [hle]
      have hCB : C * (T : ℝ) / B ≤ 1 := by
        rw [div_le_one hB_pos]; dsimp only [B]; nlinarith [hT_pos]
      nlinarith
    linarith [hbd, hconst]

private lemma locallyFinite_univ_prod_Iic_ne_top (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    (t : ℝ≥0) : (Λ : Measure (Fin d × ℝ≥0)) (Set.univ ×ˢ Set.Iic t) ≠ ∞ := by
  have hcpt : IsCompact (Set.Iic t) := by
    have heq : Set.Iic t = Set.Icc (0 : ℝ≥0) t := by ext s; simp
    rw [heq]; exact isCompact_Icc
  exact (isCompact_univ.prod hcpt).measure_lt_top.ne

private lemma tendsto_integral_rampSumCc_locallyFinite (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    (q : ℚ≥0) :
    Tendsto (fun m : ℕ ↦ ∫ p, rampSumCc q m p ∂(Λ : Measure (Fin d × ℝ≥0))) atTop
      (𝓝 (((Λ : Measure (Fin d × ℝ≥0)).snd).real (Set.Iic (q : ℝ≥0)))) := by
  let T : ℝ≥0 := (q : ℝ≥0) + 1
  have hlt_top : (Λ : Measure (Fin d × ℝ≥0)) (Set.univ ×ˢ Set.Iic T) < ∞ :=
    lt_top_iff_ne_top.mpr (locallyFinite_univ_prod_Iic_ne_top Λ T)
  let dom : Fin d × ℝ≥0 → ℝ := Set.indicator (Set.univ ×ˢ Set.Iic T) (fun _ ↦ 1)
  have hdom_int : Integrable dom (Λ : Measure (Fin d × ℝ≥0)) :=
    (integrableOn_const hlt_top.ne).integrable_indicator
      (MeasurableSet.univ.prod measurableSet_Iic)
  have hsnd_eq :
      ((Λ : Measure (Fin d × ℝ≥0)).snd).real (Set.Iic (q : ℝ≥0)) =
        ∫ p : Fin d × ℝ≥0, (if p.2 ≤ (q : ℝ≥0) then (1 : ℝ) else 0)
          ∂(Λ : Measure (Fin d × ℝ≥0)) := by
    have hpre : Prod.snd ⁻¹' Set.Iic (q : ℝ≥0) =
        (Set.univ : Set (Fin d)) ×ˢ Set.Iic (q : ℝ≥0) := by ext ⟨x, s⟩; simp
    have hind : (fun p : Fin d × ℝ≥0 ↦ if p.2 ≤ (q : ℝ≥0) then (1 : ℝ) else 0) =
        Set.indicator ((Set.univ : Set (Fin d)) ×ˢ Set.Iic (q : ℝ≥0)) (fun _ ↦ 1) := by
      ext ⟨x, s⟩; simp [Set.indicator_apply]
    rw [Measure.real, Measure.snd, Measure.map_apply measurable_snd measurableSet_Iic, hpre,
      hind, integral_indicator (MeasurableSet.univ.prod measurableSet_Iic), setIntegral_const,
      smul_eq_mul, mul_one, Measure.real]
  rw [hsnd_eq]
  refine tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
  · exact fun m ↦ (rampSumCc q m).continuous_toFun.measurable.aestronglyMeasurable
  · refine fun m ↦ Eventually.of_forall fun ⟨y, s⟩ ↦ ?_
    have hinv_le : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    by_cases hs : s ≤ T
    · rw [Real.norm_eq_abs, abs_le]
      simp only [dom, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ y) (Set.mem_Iic.mpr hs)),
        rampSumCc_apply]
      exact ⟨by linarith [rampFun_nonneg q m s], rampFun_le_one q m s⟩
    · simp only [not_le] at hs
      have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
        change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1; push_cast; rfl
      have hs' : (q : ℝ) + 1 < (s : ℝ) := hT_coe ▸ NNReal.coe_lt_coe.mpr hs
      have hcoe : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s : ℝ) := by linarith
      have hnot : (y, s) ∉ (Set.univ : Set (Fin d)) ×ˢ Set.Iic T := by simp [not_le_of_gt hs]
      rw [Real.norm_eq_abs, rampSumCc_apply, rampFun_eq_zero_of_ge q m hcoe, abs_zero]
      dsimp only [dom]
      rw [Set.indicator_of_notMem hnot]
  · exact Eventually.of_forall fun ⟨_, s⟩ ↦ tendsto_rampFun_atTop q s

/-- Dominated convergence for `rampExpProdCc` against a locally finite measure with Lebesgue
second marginal (`lemchar` (d)). -/
lemma tendsto_integral_rampExpProdCc [NeZero d] (Λ : LocallyFiniteMeasure (Fin d × ℝ≥0))
    (hsnd : (Λ : Measure (Fin d × ℝ≥0)).snd = lebNNReal) (x : Fin d) (q : ℚ≥0) :
    Tendsto (fun m : ℕ ↦ ∫ p, rampExpProdCc x q m p ∂(Λ : Measure (Fin d × ℝ≥0))) atTop
      (𝓝 (∫ s in (0 : ℝ)..(q : ℝ),
        Real.exp (-s) * probVec (actionDisint Λ s) x)) := by
  let T : ℝ≥0 := (q : ℝ≥0) + 1
  have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
    change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1; push_cast; rfl
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hqT : (q : ℝ) ≤ (T : ℝ) := by linarith [hT_coe]
  have hstep (m : ℕ) :
      ∫ p, rampExpProdCc x q m p ∂(Λ : Measure (Fin d × ℝ≥0)) =
        ∫ s in (0 : ℝ)..(T : ℝ),
          probVec (actionDisint Λ s) x * (Real.exp (-s) * rampFun q m s.toNNReal) := by
    have hsupp (y : Fin d) (s : ℝ≥0) (hs : T < s) : rampExpProdCc x q m (y, s) = 0 := by
      have hs' : (q : ℝ) + 1 < (s : ℝ) := hT_coe ▸ NNReal.coe_lt_coe.mpr hs
      have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hge : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s : ℝ) := by linarith
      simp [rampExpProdCc_apply, rampFun_eq_zero_of_ge q m hge]
    have hbd (p : Fin d × ℝ≥0) : |rampExpProdCc x q m p| ≤ 1 := by
      rw [rampExpProdCc_apply]
      have hexp1 : Real.exp (-(p.2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr p.2.2)
      have hprod_nn : 0 ≤ Real.exp (-(p.2 : ℝ)) * rampFun q m p.2 :=
        mul_nonneg (Real.exp_pos _).le (rampFun_nonneg q m p.2)
      have hprod_le : Real.exp (-(p.2 : ℝ)) * rampFun q m p.2 ≤ 1 :=
        (mul_le_mul hexp1 (rampFun_le_one q m p.2) (rampFun_nonneg q m p.2) zero_le_one).trans_eq
          (one_mul 1)
      by_cases hpx : p.1 = x <;> simp [hpx, abs_of_nonneg hprod_nn, hprod_le]
    have hmeas : Measurable (fun p : Fin d × ℝ≥0 ↦ rampExpProdCc x q m p) :=
      (rampExpProdCc x q m).continuous_toFun.measurable
    rw [integral_of_snd_eq_lebNNReal Λ hsnd hmeas hsupp hbd]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [Set.uIoc_of_le (NNReal.coe_nonneg T)] at hs
    rw [Finset.sum_eq_single x]
    · simp [rampExpProdCc_apply, Real.coe_toNNReal s hs.1.le]
    · intro y _ hyx; simp [rampExpProdCc_apply, hyx]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  simp_rw [hstep, intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
  have htarget :
      ∫ s in (0 : ℝ)..(q : ℝ), Real.exp (-s) * probVec (actionDisint Λ s) x =
        ∫ s in Set.Ioc (0 : ℝ) (T : ℝ),
          probVec (actionDisint Λ s) x *
            (Real.exp (-s) * if s.toNNReal ≤ (q : ℝ≥0) then (1 : ℝ) else 0) := by
    have hsub : Set.Ioc (0 : ℝ) (q : ℝ) ⊆ Set.Ioc (0 : ℝ) (T : ℝ) :=
      Set.Ioc_subset_Ioc_right hqT
    rw [intervalIntegral.integral_of_le hq0,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (T : ℝ)
    · by_cases hsq : s ≤ (q : ℝ)
      · have hsnn : s.toNNReal ≤ (q : ℝ≥0) := by
          rw [Real.toNNReal_le_iff_le_coe]; exact_mod_cast hsq
        have hmem : s ∈ Set.Ioc (0 : ℝ) (q : ℝ) := ⟨hs.1, hsq⟩
        simp only [hs, hmem, hsnn, Set.indicator_of_mem, ↓reduceIte]
        ring
      · have hsnn : ¬ s.toNNReal ≤ (q : ℝ≥0) := fun h ↦ hsq (by
          have := Real.toNNReal_le_iff_le_coe.mp h; exact_mod_cast this)
        have hnot : s ∉ Set.Ioc (0 : ℝ) (q : ℝ) := fun h ↦ hsq h.2
        simp [hs, hnot, hsnn]
    · have hnot : s ∉ Set.Ioc (0 : ℝ) (q : ℝ) := fun h ↦ hs (hsub h)
      simp [hs, hnot]
  rw [htarget]
  have _hfin_Ioc : Fact (volume (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞) := ⟨measure_Ioc_lt_top⟩
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
  · intro m
    exact (((measurable_probVec x).comp (measurable_actionDisint Λ)).mul
      ((Real.continuous_exp.comp continuous_neg).measurable.mul
        ((continuous_rampFun q m).comp continuous_real_toNNReal).measurable)).aestronglyMeasurable
  · refine fun m ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (probVec_nonneg _ _)
      (mul_nonneg (Real.exp_pos _).le (rampFun_nonneg q m s.toNNReal)))]
    have hexp1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have hprod_le : Real.exp (-s) * rampFun q m s.toNNReal ≤ 1 :=
      (mul_le_mul hexp1 (rampFun_le_one q m s.toNNReal) (rampFun_nonneg q m s.toNNReal)
        zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul (probVec_le_one _ _) hprod_le
      (mul_nonneg (Real.exp_pos _).le (rampFun_nonneg q m s.toNNReal)) zero_le_one).trans_eq
      (one_mul 1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_rampFun_atTop q s.toNNReal))

/-- Discounted control measure evaluation on `{x} ×ˢ Set.Iic t`. -/
theorem discountedControlMeasure_real_singleton_Iic (η : ℝ → ProbabilityMeasure (Fin d))
    (hη : Measurable η) (x : Fin d) (t : ℝ≥0) :
    (discountedControlMeasure η hη : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
      ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-s) * probVec (η s) x := by
  have hm_f : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal (probVec (η (s : ℝ)) x)) :=
    ENNReal.measurable_ofReal.comp ((measurable_probVec x).comp (hη.comp measurable_subtype_coe))
  have h1 : (discountedControlMeasure η hη : Measure (Fin d × ℝ≥0)) ({x} ×ˢ Set.Iic t) =
      ∫⁻ s in Set.Ioc (0 : ℝ) (t : ℝ),
        ENNReal.ofReal (Real.exp (-s) * probVec (η s) x) ∂volume := by
    rw [discountedControlMeasure_apply_singleton_prod η hη x measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic,
      lintegral_expNegMeasure (hm_f.indicator measurableSet_Iic)]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioi (0 : ℝ)
    · by_cases hst : s ≤ (t : ℝ)
      · have hs_iic : s.toNNReal ∈ Set.Iic t :=
          Set.mem_Iic.mpr (Real.toNNReal_le_iff_le_coe.mpr hst)
        have hs_ioc : s ∈ Set.Ioc (0 : ℝ) (t : ℝ) := ⟨hs, hst⟩
        simp only [hs, hs_iic, hs_ioc, Set.indicator_of_mem, Real.coe_toNNReal s hs.le,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
      · have hnot_iic : s.toNNReal ∉ Set.Iic t :=
          fun h ↦ hst (Real.toNNReal_le_iff_le_coe.mp (Set.mem_Iic.mp h))
        have hnot_ioc : s ∉ Set.Ioc (0 : ℝ) (t : ℝ) := fun h ↦ hst h.2
        simp [hs, hnot_iic, hnot_ioc]
    · have hnot_ioc : s ∉ Set.Ioc (0 : ℝ) (t : ℝ) := fun h ↦ hs h.1
      simp [hs, hnot_ioc]
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * probVec (η s) x)
      (Set.Ioc (0 : ℝ) (t : ℝ)) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      (((Real.continuous_exp.comp continuous_neg).measurable).mul
        ((measurable_probVec x).comp hη)).aestronglyMeasurable 1
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (probVec_nonneg _ _))]
        have hexp1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
        exact (mul_le_mul hexp1 (probVec_le_one _ _) (probVec_nonneg _ _) zero_le_one).trans_eq
          (one_mul 1))
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))]
      (fun s : ℝ ↦ Real.exp (-s) * probVec (η s) x) :=
    Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (probVec_nonneg _ _)
  rw [Measure.real, h1, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal
      (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (probVec_nonneg _ _)),
    intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]

/-- For any weak limit `P_star` of `feedbackTupleLaw` along `N : ℕ → ℕ` with `N k → ∞`,
`(z.2.1 : Measure (Fin d × ℝ≥0)).snd = lebNNReal` for `P_star`-almost every `z`, so `z.2.1`
disintegrates as `actionDisint z.2.1` against Lebesgue measure. -/
theorem limitPoint_snd_eq_lebNNReal (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k) (hN_top : Tendsto N atTop atTop)
    (π : ∀ k, FeedbackPolicy d (N k))
    {P_star : ProbabilityMeasure (LimitSpace d)}
    (hlim : Tendsto (fun k ↦ feedbackTupleLaw A hA x₀ (hN_pos k) (π k)) atTop (𝓝 P_star)) :
    ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      (z.2.1 : Measure (Fin d × ℝ≥0)).snd = lebNNReal := by
  have hqm : ∀ (q : ℚ≥0) (m : ℕ), ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      ∫ p, rampSumCc q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0)) =
        ∫ s in (0 : ℝ)..(((q : ℝ≥0) + 1 : ℝ≥0) : ℝ), rampFun q m s.toNNReal := by
    intro q m
    let T : ℝ≥0 := (q : ℝ≥0) + 1
    let c : ℝ := ∫ s in (0 : ℝ)..(T : ℝ), rampFun q m s.toNNReal
    let φ : LimitSpace d → ℝ :=
      fun z ↦ (∫ p, rampSumCc q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0))) - c
    have hφ : Continuous φ :=
      ((LocallyFiniteMeasure.continuous_integral (rampSumCc q m)).comp
        (continuous_fst.comp continuous_snd)).sub continuous_const
    suffices hae0 : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), φ z = 0 by
      filter_upwards [hae0] with z hz using sub_eq_zero.mp hz
    refine ae_eq_zero_of_tendsto_integral_min_sq hlim hφ ?_
    have htn_ev : ∀ᶠ k in atTop, (T : ℝ) ≤ timeNode (N k) :=
      (tendsto_timeNode_atTop.comp hN_top).eventually_ge_atTop (T : ℝ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htn_ev] with k hk
    rw [integral_feedbackTupleLaw_min_sq A hA x₀ (hN_pos k) (π k) hφ]
    have hzero_w (w : Fin (N k + 1) → Fin d) :
        φ (controlledTuple A hA (N k) (hN_pos k) (fun i v ↦ v i)
          (fun j v ↦ π k j (pathPrefix v j.1 j.2.le)) w) = 0 := by
      rw [controlledTuple_def]
      dsimp only [φ]
      have hmeas : Measurable (fun p : Fin d × ℝ≥0 ↦ rampSumCc q m p) :=
        (rampSumCc q m).continuous_toFun.measurable
      have hbd (p : Fin d × ℝ≥0) : |rampSumCc q m p| ≤ 1 := by
        rw [rampSumCc_apply, abs_of_nonneg (rampFun_nonneg q m p.2)]
        exact rampFun_le_one q m p.2
      rw [sub_eq_zero]
      change ∫ p, rampSumCc q m p ∂(revActionMeasure (N k) w : Measure (Fin d × ℝ≥0)) = c
      rw [integral_revActionMeasure (N k) w hmeas hbd]
      simp only [rampSumCc_apply]
      have hint1 : IntervalIntegrable (fun s : ℝ ↦ rampFun q m s.toNNReal) volume 0 (T : ℝ) :=
        ((continuous_rampFun q m).comp continuous_real_toNNReal).intervalIntegrable 0 (T : ℝ)
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ rampFun q m s.toNNReal)
          volume (T : ℝ) (timeNode (N k)) :=
        ((continuous_rampFun q m).comp continuous_real_toNNReal).intervalIntegrable
          (T : ℝ) (timeNode (N k))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have htail : ∫ s in (T : ℝ)..timeNode (N k), rampFun q m s.toNNReal = 0 := by
        rw [intervalIntegral.integral_of_le hk]
        have h0 : ∀ s ∈ Set.Ioc (T : ℝ) (timeNode (N k)), rampFun q m s.toNNReal = 0 := by
          intro s hs
          have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
            change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1; push_cast; rfl
          have hs0 : 0 ≤ s := (NNReal.coe_nonneg T).trans hs.1.le
          have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have hge : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s.toNNReal : ℝ) := by
            rw [Real.coe_toNNReal s hs0]; linarith [hs.1, hT_coe]
          exact rampFun_eq_zero_of_ge q m hge
        rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
      rw [htail, add_zero]
    simp_rw [hzero_w, zero_pow (by decide : 2 ≠ 0), min_eq_right zero_le_one, integral_zero]
  have hall : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      ∀ (q : ℚ≥0) (m : ℕ),
        ∫ p, rampSumCc q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0)) =
          ∫ s in (0 : ℝ)..(((q : ℝ≥0) + 1 : ℝ≥0) : ℝ), rampFun q m s.toNNReal :=
    ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun m ↦ hqm q m
  filter_upwards [hall] with z hz_all
  refine measure_eq_of_Iic_rat ?_ fun q ↦ ?_
  · intro t
    have hpre : Prod.snd ⁻¹' Set.Iic t = (Set.univ : Set (Fin d)) ×ˢ Set.Iic t := by
      ext ⟨x, s⟩; simp
    rw [Measure.snd, Measure.map_apply measurable_snd measurableSet_Iic, hpre]
    exact locallyFinite_univ_prod_Iic_ne_top z.2.1 t
  · let T : ℝ≥0 := (q : ℝ≥0) + 1
    have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
      change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1; push_cast; rfl
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hqT : (q : ℝ) ≤ (T : ℝ) := by linarith [hT_coe]
    have hlim_lhs := tendsto_integral_rampSumCc_locallyFinite z.2.1 q
    have hlim_rhs : Tendsto
        (fun m : ℕ ↦ ∫ s in (0 : ℝ)..(T : ℝ), rampFun q m s.toNNReal) atTop
        (𝓝 (q : ℝ)) := by
      simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
      have htarget : (q : ℝ) =
          ∫ s in Set.Ioc (0 : ℝ) (T : ℝ),
            if s.toNNReal ≤ (q : ℝ≥0) then (1 : ℝ) else 0 := by
        have hind : Set.EqOn
            (fun s : ℝ ↦ if s.toNNReal ≤ (q : ℝ≥0) then (1 : ℝ) else 0)
            (Set.indicator (Set.Ioc (0 : ℝ) (q : ℝ)) (fun _ ↦ 1))
            (Set.Ioc (0 : ℝ) (T : ℝ)) := by
          intro s hs
          by_cases hsq : s ≤ (q : ℝ)
          · have hsnn : s.toNNReal ≤ (q : ℝ≥0) := by
              rw [Real.toNNReal_le_iff_le_coe]; exact_mod_cast hsq
            have hmem : s ∈ Set.Ioc (0 : ℝ) (q : ℝ) := ⟨hs.1, hsq⟩
            simp [hsnn, hmem]
          · have hsnn : ¬ s.toNNReal ≤ (q : ℝ≥0) := fun h ↦ hsq (by
              have := Real.toNNReal_le_iff_le_coe.mp h; exact_mod_cast this)
            have hnot : s ∉ Set.Ioc (0 : ℝ) (q : ℝ) := fun h ↦ hsq h.2
            simp [hsnn, hnot]
        rw [setIntegral_congr_fun measurableSet_Ioc hind,
          ← integral_indicator measurableSet_Ioc,
          Set.indicator_indicator, Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hqT),
          integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hq0]
      rw [htarget]
      have : Fact (volume (Set.Ioc (0 : ℝ) (T : ℝ)) < ∞) := ⟨measure_Ioc_lt_top⟩
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ ((continuous_rampFun q m).comp continuous_real_toNNReal)
          |>.measurable.aestronglyMeasurable)
        (integrableOn_const measure_Ioc_lt_top.ne)
        (fun m ↦ Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (rampFun_nonneg q m s.toNNReal)]
          exact rampFun_le_one q m s.toNNReal)
        (Eventually.of_forall fun s ↦ tendsto_rampFun_atTop q s.toNNReal)
    have heq_seq : (fun m : ℕ ↦ ∫ p, rampSumCc q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0))) =
        fun m : ℕ ↦ ∫ s in (0 : ℝ)..(T : ℝ), rampFun q m s.toNNReal :=
      funext (hz_all q)
    rw [heq_seq] at hlim_lhs
    have hreal_eq : ((z.2.1 : Measure (Fin d × ℝ≥0)).snd).real (Set.Iic (q : ℝ≥0)) = (q : ℝ) :=
      tendsto_nhds_unique hlim_lhs hlim_rhs
    have hfin_snd : ((z.2.1 : Measure (Fin d × ℝ≥0)).snd) (Set.Iic (q : ℝ≥0)) ≠ ∞ := by
      have hpre : Prod.snd ⁻¹' Set.Iic (q : ℝ≥0) =
          (Set.univ : Set (Fin d)) ×ˢ Set.Iic (q : ℝ≥0) := by ext ⟨x, s⟩; simp
      rw [Measure.snd, Measure.map_apply measurable_snd measurableSet_Iic, hpre]
      exact locallyFinite_univ_prod_Iic_ne_top z.2.1 (q : ℝ≥0)
    have hcoe_q : ((q : ℚ≥0) : ℝ) = ((q : ℝ≥0) : ℝ) := rfl
    rw [← ENNReal.ofReal_toReal hfin_snd, ← Measure.real, hreal_eq, hcoe_q, lebNNReal_Iic,
      ENNReal.ofReal_coe_nnreal]

/-- For any weak limit `P_star` of `feedbackTupleLaw` along `N : ℕ → ℕ` with `N k → ∞`,
`SolvesControlEq (z.1 0) (actionDisint z.2.1) z.1` holds for `P_star`-almost every `z`. -/
theorem limitPoint_solvesControlEq [NeZero d] (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d)
    {N : ℕ → ℕ} (hN_pos : ∀ k, 1 ≤ N k) (hN_top : Tendsto N atTop atTop)
    (π : ∀ k, FeedbackPolicy d (N k))
    {P_star : ProbabilityMeasure (LimitSpace d)}
    (hlim : Tendsto (fun k ↦ feedbackTupleLaw A hA x₀ (hN_pos k) (π k)) atTop (𝓝 P_star)) :
    ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      SolvesControlEq (z.1 0) (actionDisint z.2.1) z.1 := by
  have hsnd_ae := limitPoint_snd_eq_lebNNReal A hA x₀ hN_pos hN_top π hlim
  have hqm : ∀ (x : Fin d) (q : ℚ≥0) (m : ℕ), ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      |probVec (z.1 (q : ℝ≥0)) x -
        (probVec (z.1 0) x -
          (∫ p, rampProdCc x q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0))) +
          ∫ s in (0 : ℝ)..(q : ℝ), probVec (z.1 s.toNNReal) x)| ≤ ((m : ℝ) + 1)⁻¹ := by
    intro x q m
    let T : ℝ≥0 := (q : ℝ≥0) + 1
    have hT_coe : (T : ℝ) = (q : ℝ) + 1 := by
      change (((q : ℝ≥0) + 1 : ℝ≥0) : ℝ) = (q : ℝ) + 1; push_cast; rfl
    let post : C(ProbabilityMeasure (Fin d), ℝ) := ⟨fun ν ↦ probVec ν x, continuous_probVec x⟩
    let raw : LimitSpace d → ℝ := fun z ↦
      probVec (z.1 (q : ℝ≥0)) x -
        (probVec (z.1 0) x -
          (∫ p, rampProdCc x q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0))) +
          ∫ s in (0 : ℝ)..(q : ℝ), (1 : ℝ) * post (z.1 s.toNNReal))
    have hraw : Continuous raw := by
      have h1 : Continuous (fun z : LimitSpace d ↦ probVec (z.1 (q : ℝ≥0)) x) :=
        (continuous_probVec x).comp ((continuous_eval_const (q : ℝ≥0)).comp continuous_fst)
      have h2 : Continuous (fun z : LimitSpace d ↦ probVec (z.1 0) x) :=
        (continuous_probVec x).comp ((continuous_eval_const (0 : ℝ≥0)).comp continuous_fst)
      have h3 : Continuous (fun z : LimitSpace d ↦
          ∫ p, rampProdCc x q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0))) :=
        (LocallyFiniteMeasure.continuous_integral (rampProdCc x q m)).comp
          (continuous_fst.comp continuous_snd)
      have h4 : Continuous (fun z : LimitSpace d ↦
          ∫ s in (0 : ℝ)..((q : ℝ≥0) : ℝ), (1 : ℝ) * post (z.1 s.toNNReal)) :=
        (continuous_weightedPathIntegral (w := fun _ ↦ (1 : ℝ)) continuous_const zero_le_one
          (fun _ _ ↦ by norm_num) (post := post) (q : ℝ≥0)).comp continuous_fst
      exact h1.sub ((h2.sub h3).add h4)
    let φ : LimitSpace d → ℝ := fun z ↦ max 0 (|raw z| - ((m : ℝ) + 1)⁻¹)
    have hφ : Continuous φ :=
      continuous_const.max (hraw.abs.sub continuous_const)
    suffices hae0 : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)), φ z = 0 by
      filter_upwards [hae0] with z hz
      have hle : |raw z| - ((m : ℝ) + 1)⁻¹ ≤ 0 := by
        have h := le_max_right (0 : ℝ) (|raw z| - ((m : ℝ) + 1)⁻¹)
        linarith [hz]
      have hraw_eq : raw z = probVec (z.1 (q : ℝ≥0)) x -
          (probVec (z.1 0) x -
            (∫ p, rampProdCc x q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0))) +
            ∫ s in (0 : ℝ)..(q : ℝ), probVec (z.1 s.toNNReal) x) := by
        dsimp only [raw, post]; simp only [one_mul]; rfl
      rw [hraw_eq] at hle
      linarith
    have herr_tend : Tendsto
        (fun k ↦ 2 * (q : ℝ) * ((warmupIndex (q : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      have h1 := (tendsto_inv_add_two_warmup_zero (show (0 : ℝ) ≤ (q : ℝ) by positivity)).comp
        hN_top
      simpa using h1.const_mul (2 * (q : ℝ))
    refine ae_eq_zero_of_tendsto_integral_min_sq hlim hφ
      (tendsto_integral_feedback_min_sq_zero_of_bound A hA x₀ hN_pos π hφ herr_tend ?_)
    have htn_ev : ∀ᶠ k in atTop, (T : ℝ) ≤ timeNode (N k) :=
      (tendsto_timeNode_atTop.comp hN_top).eventually_ge_atTop (T : ℝ)
    filter_upwards [htn_ev] with k hk w
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hq_tn : (q : ℝ) ≤ timeNode (N k) := by linarith [hk, hT_coe]
    have hq_nn : ((q : ℝ).toNNReal : ℝ≥0) = (q : ℝ≥0) := by
      apply NNReal.coe_injective; rw [Real.coe_toNNReal _ hq0]; rfl
    have hevol := revInterpEmp_eq_integral w hq0 hq_tn x
    rw [hq_nn] at hevol
    let ind : ℝ → ℝ := fun s ↦
      if w ⟨min (timeIndex (timeNode (N k) - s) + 1) (N k),
          Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0
    have hm_ind : Measurable ind :=
      (measurable_from_nat (f := fun j : ℕ ↦
        if w ⟨min (j + 1) (N k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
          (1 : ℝ) else 0)).comp (measurable_timeIndex.comp (measurable_const.sub measurable_id))
    have hramp_eq :
        ∫ p, rampProdCc x q m p ∂(revActionMeasure (N k) w : Measure (Fin d × ℝ≥0)) =
          ∫ s in (0 : ℝ)..(T : ℝ), ind s * rampFun q m s.toNNReal := by
      have hmeas : Measurable (fun p : Fin d × ℝ≥0 ↦ rampProdCc x q m p) :=
        (rampProdCc x q m).continuous_toFun.measurable
      have hbd (p : Fin d × ℝ≥0) : |rampProdCc x q m p| ≤ 1 := by
        rw [rampProdCc_apply]
        by_cases hpx : p.1 = x
        · simp [hpx, abs_of_nonneg (rampFun_nonneg q m p.2), rampFun_le_one q m p.2]
        · simp [hpx]
      rw [integral_revActionMeasure (N k) w hmeas hbd]
      simp only [rampProdCc_apply]
      have hint_all (a b : ℝ) :
          IntervalIntegrable (fun s : ℝ ↦ ind s * rampFun q m s.toNNReal) volume a b := by
        have hfin : Fact (volume (uIoc a b) < ∞) := ⟨measure_Ioc_lt_top⟩
        have hm_prod : Measurable (fun s : ℝ ↦ ind s * rampFun q m s.toNNReal) :=
          hm_ind.mul ((continuous_rampFun q m).comp continuous_real_toNNReal).measurable
        refine intervalIntegrable_iff.mpr (Integrable.of_bound hm_prod.aestronglyMeasurable
          1 (Eventually.of_forall fun s ↦ ?_))
        rw [Real.norm_eq_abs]
        dsimp only [ind]
        split_ifs
        · simp [abs_of_nonneg (rampFun_nonneg q m s.toNNReal), rampFun_le_one q m s.toNNReal]
        · simp
      change ∫ s in (0 : ℝ)..timeNode (N k), ind s * rampFun q m s.toNNReal = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (T : ℝ))
        (hint_all (T : ℝ) (timeNode (N k)))]
      have htail : ∫ s in (T : ℝ)..timeNode (N k), ind s * rampFun q m s.toNNReal = 0 := by
        rw [intervalIntegral.integral_of_le hk]
        have h0 : ∀ s ∈ Set.Ioc (T : ℝ) (timeNode (N k)),
            ind s * rampFun q m s.toNNReal = 0 := by
          intro s hs
          have hs0 : 0 ≤ s := (NNReal.coe_nonneg T).trans hs.1.le
          have hinv : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have hge : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s.toNNReal : ℝ) := by
            rw [Real.coe_toNNReal s hs0]; linarith [hs.1, hT_coe]
          rw [rampFun_eq_zero_of_ge q m hge, mul_zero]
        rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
      rw [htail, add_zero]
    have hramp_diff :
        |(∫ s in (0 : ℝ)..(T : ℝ), ind s * rampFun q m s.toNNReal) -
          ∫ s in (0 : ℝ)..(q : ℝ), ind s| ≤ ((m : ℝ) + 1)⁻¹ := by
      let b : ℝ := (q : ℝ) + ((m : ℝ) + 1)⁻¹
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hinv1 : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hqb : (q : ℝ) ≤ b := by dsimp only [b]; linarith [inv_pos.mpr hm_pos]
      have hbT : b ≤ (T : ℝ) := by dsimp only [b]; linarith [hT_coe]
      have hint_ir (u v : ℝ) :
          IntervalIntegrable (fun s : ℝ ↦ ind s * rampFun q m s.toNNReal) volume u v := by
        have hfin : Fact (volume (uIoc u v) < ∞) := ⟨measure_Ioc_lt_top⟩
        have hm_prod : Measurable (fun s : ℝ ↦ ind s * rampFun q m s.toNNReal) :=
          hm_ind.mul ((continuous_rampFun q m).comp continuous_real_toNNReal).measurable
        exact intervalIntegrable_iff.mpr (Integrable.of_bound hm_prod.aestronglyMeasurable
          1 (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs]; dsimp only [ind]; split_ifs
            · simp [abs_of_nonneg (rampFun_nonneg q m s.toNNReal), rampFun_le_one q m s.toNNReal]
            · simp))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_ir 0 (q : ℝ))
          (hint_ir (q : ℝ) (T : ℝ)),
        ← intervalIntegral.integral_add_adjacent_intervals (hint_ir (q : ℝ) b)
          (hint_ir b (T : ℝ))]
      have hleft : ∫ s in (0 : ℝ)..(q : ℝ), ind s * rampFun q m s.toNNReal =
          ∫ s in (0 : ℝ)..(q : ℝ), ind s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hq0] at hs
        have hsnn : s.toNNReal ≤ (q : ℝ≥0) := by
          rw [Real.toNNReal_le_iff_le_coe]; exact_mod_cast hs.2
        rw [rampFun_eq_one_of_le q m hsnn, mul_one]
      have hright : ∫ s in b..(T : ℝ), ind s * rampFun q m s.toNNReal = 0 := by
        rw [intervalIntegral.integral_of_le hbT]
        have h0 : ∀ s ∈ Set.Ioc b (T : ℝ), ind s * rampFun q m s.toNNReal = 0 := by
          intro s hs
          have hs0 : 0 ≤ s := (hq0.trans hqb).trans hs.1.le
          have hge : (q : ℝ) + ((m : ℝ) + 1)⁻¹ ≤ (s.toNNReal : ℝ) := by
            rw [Real.coe_toNNReal s hs0]; exact hs.1.le
          rw [rampFun_eq_zero_of_ge q m hge, mul_zero]
        rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
      rw [hleft, hright, add_zero, add_sub_cancel_left]
      calc
        |∫ s in (q : ℝ)..b, ind s * rampFun q m s.toNNReal|
            ≤ ∫ s in (q : ℝ)..b, |ind s * rampFun q m s.toNNReal| :=
              intervalIntegral.abs_integral_le_integral_abs hqb
        _ ≤ ∫ _ in (q : ℝ)..b, (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on hqb (hint_ir (q : ℝ) b).abs
                intervalIntegrable_const fun s _ ↦ ?_
              dsimp only [ind]; split_ifs
              · simp [abs_of_nonneg (rampFun_nonneg q m s.toNNReal), rampFun_le_one q m s.toNNReal]
              · simp
        _ = ((m : ℝ) + 1)⁻¹ := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; dsimp only [b]; ring
    have hdrift_diff :
        |(∫ s in (timeNode (N k) - (q : ℝ))..(timeNode (N k)),
            probVec (revInterpEmp w (timeNode (N k) - timeFloor s).toNNReal) x) -
          ∫ s in (0 : ℝ)..(q : ℝ), probVec (revInterpEmp w s.toNNReal) x| ≤
          2 * (q : ℝ) * ((warmupIndex (q : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹ := by
      have hcomp := (intervalIntegral.integral_comp_sub_left
        (fun r : ℝ ↦ probVec (revInterpEmp w (timeNode (N k) - timeFloor r).toNNReal) x)
        (timeNode (N k)) (a := (0 : ℝ)) (b := (q : ℝ))).symm
      simp only [sub_zero] at hcomp
      rw [hcomp]
      have hint1 : IntervalIntegrable
          (fun s : ℝ ↦ probVec (revInterpEmp w
            (timeNode (N k) - timeFloor (timeNode (N k) - s)).toNNReal) x) volume 0 (q : ℝ) := by
        have hfin : Fact (volume (uIoc 0 (q : ℝ)) < ∞) := ⟨measure_Ioc_lt_top⟩
        exact intervalIntegrable_iff.mpr (Integrable.of_bound
          (((continuous_probVec x).comp ((revInterpEmp w).continuous.comp
            continuous_real_toNNReal)).measurable.comp
            (measurable_const.sub (measurable_timeFloor.comp
              (measurable_const.sub measurable_id)))).aestronglyMeasurable 1
          (Eventually.of_forall fun _ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _))
      have hint2 : IntervalIntegrable (fun s : ℝ ↦ probVec (revInterpEmp w s.toNNReal) x)
          volume 0 (q : ℝ) :=
        ((continuous_probVec x).comp ((revInterpEmp w).continuous.comp continuous_real_toNNReal))
          |>.intervalIntegrable 0 (q : ℝ)
      rw [← intervalIntegral.integral_sub hint1 hint2]
      calc
        |∫ s in (0 : ℝ)..(q : ℝ),
            (probVec (revInterpEmp w (timeNode (N k) - timeFloor (timeNode (N k) - s)).toNNReal) x -
              probVec (revInterpEmp w s.toNNReal) x)|
            ≤ ∫ s in (0 : ℝ)..(q : ℝ),
                |probVec (revInterpEmp w
                    (timeNode (N k) - timeFloor (timeNode (N k) - s)).toNNReal) x -
                  probVec (revInterpEmp w s.toNNReal) x| :=
              intervalIntegral.abs_integral_le_integral_abs hq0
        _ ≤ ∫ _ in (0 : ℝ)..(q : ℝ),
              (2 * ((warmupIndex (q : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹) := by
              refine intervalIntegral.integral_mono_on hq0 (hint1.sub hint2).abs
                intervalIntegrable_const fun s hs ↦ ?_
              have hdiff_nn : 0 ≤ timeNode (N k) - s := sub_nonneg.mpr (hs.2.trans hq_tn)
              have hfl_nn : 0 ≤ timeNode (N k) - timeFloor (timeNode (N k) - s) :=
                sub_nonneg.mpr ((timeFloor_le hdiff_nn).trans (by linarith [hs.1]))
              have heq1 : revInterpEmp w
                  (timeNode (N k) - timeFloor (timeNode (N k) - s)).toNNReal =
                  interpEmp w (timeFloor (timeNode (N k) - s)).toNNReal := by
                rw [revInterpEmp_apply, Real.coe_toNNReal _ hfl_nn]
                congr 1; ring_nf
              have heq2 : revInterpEmp w s.toNNReal =
                  interpEmp w (timeNode (N k) - s).toNNReal := by
                rw [revInterpEmp_apply, Real.coe_toNNReal _ hs.1]
              rw [heq1, heq2, abs_sub_comm]
              calc
                |probVec (interpEmp w (timeNode (N k) - s).toNNReal) x -
                    probVec (interpEmp w (timeFloor (timeNode (N k) - s)).toNNReal) x|
                    ≤ l1Dist (interpEmp w (timeNode (N k) - s).toNNReal)
                        (interpEmp w (timeFloor (timeNode (N k) - s)).toNNReal) :=
                      abs_probVec_sub_le_l1Dist _ _ x
                _ ≤ 2 * ((timeIndex (timeNode (N k) - s) + 2 : ℕ) : ℝ)⁻¹ :=
                      l1Dist_interpEmp_timeFloor_le w hdiff_nn
                _ ≤ 2 * ((warmupIndex (q : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹ := by
                      rw [warmupIndex_def]
                      have hidx : timeIndex (timeNode (N k) - (q : ℝ)) ≤
                          timeIndex (timeNode (N k) - s) :=
                        monotone_timeIndex (by linarith [hs.2])
                      gcongr
        _ = 2 * (q : ℝ) * ((warmupIndex (q : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹ := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    have hraw_w :
        |raw (controlledTuple A hA (N k) (hN_pos k) (fun i v ↦ v i)
            (fun j v ↦ π k j (pathPrefix v j.1 j.2.le)) w)| ≤
          ((m : ℝ) + 1)⁻¹ + 2 * (q : ℝ) * ((warmupIndex (q : ℝ) (N k) + 2 : ℕ) : ℝ)⁻¹ := by
      have hid_eq :
          raw (controlledTuple A hA (N k) (hN_pos k) (fun i v ↦ v i)
              (fun j v ↦ π k j (pathPrefix v j.1 j.2.le)) w) =
            ((∫ p, rampProdCc x q m p ∂(revActionMeasure (N k) w : Measure (Fin d × ℝ≥0))) -
              ∫ s in (0 : ℝ)..(q : ℝ), ind s) +
            ((∫ s in (timeNode (N k) - (q : ℝ))..(timeNode (N k)),
                probVec (revInterpEmp w (timeNode (N k) - timeFloor s).toNNReal) x) -
              ∫ s in (0 : ℝ)..(q : ℝ), probVec (revInterpEmp w s.toNNReal) x) := by
        rw [controlledTuple_def]
        dsimp only [raw, post]
        simp only [one_mul, ContinuousMap.coe_mk]
        change probVec (revInterpEmp w (q : ℝ≥0)) x -
            (probVec (revInterpEmp w 0) x -
              (∫ p, rampProdCc x q m p ∂(revActionMeasure (N k) w : Measure (Fin d × ℝ≥0))) +
              ∫ s in (0 : ℝ)..(q : ℝ), probVec (revInterpEmp w s.toNNReal) x) = _
        rw [hevol]
        dsimp only [ind]
        ring
      rw [hid_eq]
      exact (abs_add_le _ _).trans (add_le_add (hramp_eq ▸ hramp_diff) hdrift_diff)
    have hφ_nn : 0 ≤ φ (controlledTuple A hA (N k) (hN_pos k) (fun i v ↦ v i)
        (fun j v ↦ π k j (pathPrefix v j.1 j.2.le)) w) := le_max_left _ _
    rw [abs_of_nonneg hφ_nn]
    exact max_le (by positivity) (by linarith [hraw_w])
  have hall : ∀ᵐ z ∂(P_star : Measure (LimitSpace d)),
      ∀ (x : Fin d) (q : ℚ≥0) (m : ℕ),
        |probVec (z.1 (q : ℝ≥0)) x -
          (probVec (z.1 0) x -
            (∫ p, rampProdCc x q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0))) +
            ∫ s in (0 : ℝ)..(q : ℝ), probVec (z.1 s.toNNReal) x)| ≤ ((m : ℝ) + 1)⁻¹ :=
    ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun m ↦ hqm x q m
  have hcont_int {g : ℝ → ℝ} (hg : Measurable g) (hbd : ∀ s : ℝ, |g s| ≤ 1) :
      Continuous (fun u : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(u : ℝ), g s) := by
    rw [continuous_iff_continuousAt]
    intro u
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, by positivity, fun v huv ↦ ?_⟩
    rw [NNReal.dist_eq] at huv
    have hint (a b : ℝ) : IntervalIntegrable g volume a b := by
      have _hfin : Fact (volume (uIoc a b) < ∞) := ⟨measure_Ioc_lt_top⟩
      exact intervalIntegrable_iff.mpr (Integrable.of_bound hg.aestronglyMeasurable 1
        (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hbd s))
    have hsub : (∫ s in (0 : ℝ)..(v : ℝ), g s) - ∫ s in (0 : ℝ)..(u : ℝ), g s =
        ∫ s in (u : ℝ)..(v : ℝ), g s := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (u : ℝ))
        (hint (u : ℝ) (v : ℝ)), add_sub_cancel_left]
    rw [Real.dist_eq, hsub]
    have hle : |∫ s in (u : ℝ)..(v : ℝ), g s| ≤ |(v : ℝ) - (u : ℝ)| := by
      calc
        |∫ s in (u : ℝ)..(v : ℝ), g s|
            ≤ |∫ s in (u : ℝ)..(v : ℝ), ‖g s‖| := by
              rw [← Real.norm_eq_abs]
              exact intervalIntegral.norm_integral_le_abs_integral_norm
        _ ≤ |(v : ℝ) - (u : ℝ)| := by
              rcases le_total (u : ℝ) (v : ℝ) with huv' | hvu'
              · rw [abs_of_nonneg (intervalIntegral.integral_nonneg huv' fun _ _ ↦ norm_nonneg _),
                  abs_of_nonneg (sub_nonneg.mpr huv')]
                exact (intervalIntegral.integral_mono_on huv' (hint (u : ℝ) (v : ℝ)).norm
                  intervalIntegrable_const fun s _ ↦ by
                    rw [Real.norm_eq_abs]; exact hbd s).trans_eq
                  (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one])
              · rw [intervalIntegral.integral_symm, abs_neg,
                  abs_of_nonneg (intervalIntegral.integral_nonneg hvu' fun _ _ ↦ norm_nonneg _),
                  abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu')]
                exact (intervalIntegral.integral_mono_on hvu' (hint (v : ℝ) (u : ℝ)).norm
                  intervalIntegrable_const fun s _ ↦ by
                    rw [Real.norm_eq_abs]; exact hbd s).trans_eq
                  (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one])
    linarith
  have hdense : DenseRange (fun q : ℚ≥0 ↦ (q : ℝ≥0)) := by
    intro u
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (u : ℝ) < (u : ℝ) + ε by linarith)
    have hqnn : 0 ≤ q := by exact_mod_cast ((NNReal.coe_nonneg u).trans hq1.le)
    let rq : ℚ≥0 := ⟨q, hqnn⟩
    refine ⟨(rq : ℝ≥0), ⟨rq, rfl⟩, ?_⟩
    rw [NNReal.dist_eq, abs_lt]
    have hcoe : ((rq : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    rw [hcoe]
    exact ⟨by linarith, by linarith⟩
  filter_upwards [hsnd_ae, hall] with z hsnd hz_all
  refine ⟨measurable_actionDisint z.2.1, fun t x ↦ ?_⟩
  have hrat_eq (q : ℚ≥0) :
      probVec (z.1 (q : ℝ≥0)) x =
        probVec (z.1 0) x -
          (∫ s in (0 : ℝ)..(q : ℝ), probVec (actionDisint z.2.1 s) x) +
          ∫ s in (0 : ℝ)..(q : ℝ), probVec (z.1 s.toNNReal) x := by
    have hfin : (z.2.1 : Measure (Fin d × ℝ≥0)) (Set.univ ×ˢ Set.Iic ((q : ℝ≥0) + 1)) ≠ ∞ :=
      locallyFinite_univ_prod_Iic_ne_top z.2.1 ((q : ℝ≥0) + 1)
    have hlim_ramp := tendsto_integral_rampProdCc_locallyFinite z.2.1 x q hfin
    rw [actionDisint_real_singleton_Iic z.2.1 hsnd x (q : ℝ≥0)] at hlim_ramp
    have hcoe_q : ((q : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    rw [hcoe_q] at hlim_ramp
    have hlim_err : Tendsto (fun m : ℕ ↦
        |probVec (z.1 (q : ℝ≥0)) x -
          (probVec (z.1 0) x -
            (∫ p, rampProdCc x q m p ∂(z.2.1 : Measure (Fin d × ℝ≥0))) +
            ∫ s in (0 : ℝ)..(q : ℝ), probVec (z.1 s.toNNReal) x)|) atTop
        (𝓝 |probVec (z.1 (q : ℝ≥0)) x -
          (probVec (z.1 0) x -
            (∫ s in (0 : ℝ)..(q : ℝ), probVec (actionDisint z.2.1 s) x) +
            ∫ s in (0 : ℝ)..(q : ℝ), probVec (z.1 s.toNNReal) x)|) :=
      ((tendsto_const_nhds.sub ((tendsto_const_nhds.sub hlim_ramp).add tendsto_const_nhds)).abs)
    have hinv_tend : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h0 := squeeze_zero (fun _ ↦ abs_nonneg _) (hz_all x q) hinv_tend
    exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique hlim_err h0))
  have hlhs_cont : Continuous (fun u : ℝ≥0 ↦ probVec (z.1 u) x) :=
    (continuous_probVec x).comp z.1.continuous
  have hrhs_cont : Continuous (fun u : ℝ≥0 ↦
      probVec (z.1 0) x -
        (∫ s in (0 : ℝ)..(u : ℝ), probVec (actionDisint z.2.1 s) x) +
        ∫ s in (0 : ℝ)..(u : ℝ), probVec (z.1 s.toNNReal) x) :=
    (continuous_const.sub (hcont_int (g := fun s ↦ probVec (actionDisint z.2.1 s) x)
      ((measurable_probVec x).comp (measurable_actionDisint z.2.1))
      fun _ ↦ by rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _)).add
      (hcont_int (g := fun s ↦ probVec (z.1 s.toNNReal) x)
        ((continuous_probVec x).comp
          (z.1.continuous.comp continuous_real_toNNReal)).measurable
        fun _ ↦ by rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _)
  have heq_fn : (fun u : ℝ≥0 ↦ probVec (z.1 u) x) = fun u : ℝ≥0 ↦
      probVec (z.1 0) x -
        (∫ s in (0 : ℝ)..(u : ℝ), probVec (actionDisint z.2.1 s) x) +
        ∫ s in (0 : ℝ)..(u : ℝ), probVec (z.1 s.toNNReal) x :=
    hdense.equalizer hlhs_cont hrhs_cont (funext hrat_eq)
  exact congrFun heq_fn t

end LimitChar

end Papers.arxiv_2205_09291
