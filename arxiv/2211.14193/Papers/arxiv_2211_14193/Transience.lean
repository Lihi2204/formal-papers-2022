module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v1, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.Defs
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2211_14193.Representation

/-!
# The Binomial Catastrophe Model in Random Environment: Transience (Theorem 2)

This module formalizes Section 4.2 ("Proof of Theorem 2", `main.tex:399-488`) and Theorem 2
(`main.tex:96-102`) of Fontes, Machado, and Schinazi (`arXiv:2211.14193v1`) under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal Topology unitInterval

/-! ### Section 4.2.1: Upper-tail Chernoff bound and the event `B_n` (`main.tex:405-421`) -/

/-- The high-survival event `B_n = {W̄_i ≤ μ + ε ∀ i > K ln n}` (`main.tex:405`). -/
def eventB {Ω : Type*} (β : ℕ → Ω → ℝ) (μ ε K : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ i : ℕ, K * Real.log (n : ℝ) < (i : ℝ) → meanLogSurvival β i ω ≤ μ + ε}

/-- Definitional unfolding of `eventB`. -/
theorem eventB_def {Ω : Type*} (β : ℕ → Ω → ℝ) (μ ε K : ℝ) (n : ℕ) :
    eventB β μ ε K n =
      {ω | ∀ i : ℕ, K * Real.log (n : ℝ) < (i : ℝ) → meanLogSurvival β i ω ≤ μ + ε} := by rfl

/-- Membership characterization for `eventB`. -/
@[simp]
theorem mem_eventB_iff {Ω : Type*} (β : ℕ → Ω → ℝ) (μ ε K : ℝ) (n : ℕ) (ω : Ω) :
    ω ∈ eventB β μ ε K n ↔
      ∀ i : ℕ, K * Real.log (n : ℝ) < (i : ℝ) → meanLogSurvival β i ω ≤ μ + ε := by rfl

private lemma floor_add_one_le_iff_lt {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    Nat.floor x + 1 ≤ i ↔ x < (i : ℝ) := by
  refine ⟨fun h ↦ (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast h), fun h ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)).trans (Nat.floor_le hx)) h

private lemma exp_sub_one_div_le_of_convex {θ t y : ℝ} (ht0 : 0 < t) (htθ : t ≤ θ) :
    (Real.exp (t * y) - 1) / t ≤ (Real.exp (θ * y) - 1) / θ := by
  have hθ0 : 0 < θ := ht0.trans_le htθ
  have ha : 0 ≤ 1 - t / θ := sub_nonneg.mpr ((div_le_one hθ0).mpr htθ)
  have hb : 0 ≤ t / θ := div_nonneg ht0.le hθ0.le
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (θ * y)) ha hb
    (sub_add_cancel 1 (t / θ))
  have hcomb : (1 - t / θ) • (0 : ℝ) + (t / θ) • (θ * y) = t * y := by
    simp only [smul_eq_mul, mul_zero, zero_add]; rw [← mul_assoc, div_mul_cancel₀ _ hθ0.ne']
  rw [hcomb, Real.exp_zero] at hconv; simp only [smul_eq_mul, mul_one] at hconv
  rw [div_le_iff₀ ht0]
  calc Real.exp (t * y) - 1 ≤ (t / θ) * (Real.exp (θ * y) - 1) := by linarith
    _ = (Real.exp (θ * y) - 1) / θ * t := by ring

private lemma le_exp_sub_one_div {t y : ℝ} (ht0 : 0 < t) : y ≤ (Real.exp (t * y) - 1) / t := by
  rw [le_div_iff₀ ht0]; linarith [Real.add_one_le_exp (t * y)]

private lemma exp_mul_le_one_add_exp {θ t y : ℝ} (ht0 : 0 ≤ t) (htθ : t ≤ θ) :
    Real.exp (t * y) ≤ 1 + Real.exp (θ * y) := by
  rcases le_total y 0 with hy | hy
  · linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht0 hy),
      (Real.exp_pos (θ * y)).le]
  · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htθ hy)]

private lemma integral_finset_prod_indep {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : ℕ → Ω → α} (hX_indep : iIndepFun X P) (hX_meas : ∀ j, Measurable (X j))
    (s : Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ j, Measurable (f j)) (k : ℕ) :
    ∫ ω, ∏ j ∈ s, f j (X (j + k) ω) ∂P = ∏ j ∈ s, ∫ ω, f j (X (j + k) ω) ∂P := by
  have hinj : Function.Injective (fun j : s ↦ (j : ℕ) + k) := fun a b hab ↦
    Subtype.ext (Nat.add_right_cancel hab)
  have hind : iIndepFun (fun j : s ↦ (f j) ∘ (X ((j : ℕ) + k))) P :=
    (hX_indep.precomp hinj).comp (fun j : s ↦ f j) (fun j ↦ hf j)
  have hprod := hind.integral_fun_prod_eq_prod_integral
    (fun j ↦ ((hf j).comp (hX_meas ((j : ℕ) + k))).aestronglyMeasurable)
  have h1 : (∫ ω, ∏ j ∈ s, f j (X (j + k) ω) ∂P) =
      ∫ ω, ∏ j : s, ((f j) ∘ (X ((j : ℕ) + k))) ω ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (Finset.prod_coe_sort s (fun j ↦ f j (X (j + k) ω))).symm)
  exact h1.trans (hprod.trans (Finset.prod_coe_sort s (fun j ↦ ∫ ω, f j (X (j + k) ω) ∂P)))

private lemma measureReal_iUnion_le_tsum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (A : ℕ → Set Ω) (hsum : Summable (fun k : ℕ ↦ P.real (A k))) :
    P.real (⋃ k : ℕ, A k) ≤ ∑' k : ℕ, P.real (A k) := by
  have h_le : P (⋃ k : ℕ, A k) ≤ ENNReal.ofReal (∑' k : ℕ, P.real (A k)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
    refine (measure_iUnion_le A).trans (tsum_le_tsum fun k ↦ ?_)
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P (A k))]
  have h_toReal : P.real (⋃ k : ℕ, A k) ≤ (ENNReal.ofReal (∑' k : ℕ, P.real (A k))).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)] at h_toReal

/-- Under `HasFiniteLogEnvironmentMoment P (β 1) μ` and `Hypothesis2 P (β 1)`, for every `ε > 0`
there exists `α > 0` such that for all `i ≥ 1`,
`P.real {ω | μ + ε < meanLogSurvival β i ω} ≤ Real.exp (-α * (i : ℝ))` (`main.tex:416-418`). -/
theorem exists_upperTail_meanLogSurvival_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {μ : ℝ}
    (hβ_meas : ∀ j, Measurable (β j)) (hβ_indep : iIndepFun β P)
    (hβ_ident : ∀ j, IdentDistrib (β j) (β 1) P P) (hβ_pos : ∀ᵐ ω ∂P, 0 < β 1 ω)
    (hμ : HasFiniteLogEnvironmentMoment P (β 1) μ) (hH2 : Hypothesis2 P (β 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ ∀ i : ℕ, 1 ≤ i →
      P.real {ω | μ + ε < meanLogSurvival β i ω} ≤ Real.exp (-α * (i : ℝ)) := by
  rw [hasFiniteLogEnvironmentMoment_iff] at hμ; rw [hypothesis2_iff] at hH2
  rcases hμ with ⟨hW_int, hμ_eq, _⟩; rcases hH2 with ⟨θ, hθ, hθ_int⟩
  let Y : Ω → ℝ := fun ω ↦ -Real.log (β 1 ω) - (μ + ε / 2)
  have hY_meas : Measurable Y := by have := hβ_meas 1; fun_prop
  have hY_int : Integrable Y P := hW_int.sub (integrable_const (μ + ε / 2))
  have hexpθW_int : Integrable (fun ω ↦ Real.exp (θ * (-Real.log (β 1 ω)))) P := by
    refine hθ_int.congr ?_; filter_upwards [hβ_pos] with ω hω
    rw [Real.rpow_def_of_pos hω]; ring_nf
  have hexpθY_int : Integrable (fun ω ↦ Real.exp (θ * Y ω)) P := by
    have heq : (fun ω ↦ Real.exp (θ * Y ω)) =
        fun ω ↦ Real.exp (-θ * (μ + ε / 2)) * Real.exp (θ * (-Real.log (β 1 ω))) := by
      ext ω; dsimp [Y]; rw [← Real.exp_add]; ring_nf
    rw [heq]; exact hexpθW_int.const_mul _
  have hdom_int : Integrable (fun ω ↦ |Y ω| + |(Real.exp (θ * Y ω) - 1) / θ|) P :=
    hY_int.norm.add ((hexpθY_int.sub (integrable_const 1)).div_const θ).norm
  have hY_mean : ∫ ω, Y ω ∂P = -(ε / 2) := by
    dsimp [Y]; rw [integral_sub hW_int (integrable_const _), ← hμ_eq, integral_const,
      probReal_univ, one_smul]; ring
  have h_tendsto : Tendsto (fun t : ℝ ↦ ∫ ω, (Real.exp (t * Y ω) - 1) / t ∂P)
      (𝓝[Set.Ioo 0 θ] 0) (𝓝 (∫ ω, Y ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ |Y ω| + |(Real.exp (θ * Y ω) - 1) / θ|) ?_ ?_ hdom_int ?_
    · refine eventually_nhdsWithin_of_forall fun t _ ↦ ?_
      exact (Measurable.div (Measurable.sub (Real.measurable_exp.comp
        (measurable_const.mul hY_meas)) measurable_const) measurable_const).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun t ht ↦ Filter.Eventually.of_forall fun ω ↦ ?_
      have hlow := le_exp_sub_one_div ht.1 (y := Y ω)
      have hhigh := exp_sub_one_div_le_of_convex ht.1 ht.2.le (y := Y ω)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (Y ω), abs_nonneg ((Real.exp (θ * Y ω) - 1) / θ)],
        by linarith [le_abs_self ((Real.exp (θ * Y ω) - 1) / θ), abs_nonneg (Y ω)]⟩
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (t * Y ω)) (Y ω) 0 := by
        simpa using (HasDerivAt.exp (hasDerivAt_id (0 : ℝ) |>.mul_const (Y ω)))
      simpa [slope_def_field, div_eq_inv_mul] using
        hderiv.tendsto_slope_zero_right.mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Ioi_self)
  rw [hY_mean] at h_tendsto
  have h_ev := h_tendsto.eventually (gt_mem_nhds (by linarith : -(ε / 2) < 0))
  have h_freq : (𝓝[Set.Ioo 0 θ] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo hθ.ne]; exact Set.left_mem_Icc.mpr hθ.le)
  obtain ⟨t, ht_lt, ht0, htθ⟩ := (h_ev.and self_mem_nhdsWithin).exists
  have hexptY_int : Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
    refine (integrable_const (1 : ℝ) |>.add hexpθY_int).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_mul_le_one_add_exp ht0.le htθ.le
  have hint_le_one : ∫ ω, Real.exp (t * Y ω) ∂P ≤ 1 := by
    have hdiv : (∫ ω, Real.exp (t * Y ω) ∂P - 1) / t < 0 := by
      have h1 : ∫ ω, (Real.exp (t * Y ω) - 1) / t ∂P = (∫ ω, Real.exp (t * Y ω) ∂P - 1) / t := by
        rw [integral_div, integral_sub hexptY_int (integrable_const 1), integral_const,
          probReal_univ, one_smul]
      linarith
    linarith [(div_lt_iff₀ ht0).mp hdiv]
  let α : ℝ := t * (ε / 2)
  refine ⟨α, mul_pos ht0 (half_pos hε), fun i hi ↦ ?_⟩
  let g : ℝ → ℝ := fun b ↦ Real.exp (t * (-Real.log b - (μ + ε)))
  have hg_meas : Measurable g := by fun_prop
  have hg1_eq : (fun ω ↦ g (β 1 ω)) = fun ω ↦ Real.exp (-α) * Real.exp (t * Y ω) := by
    ext ω; dsimp [g, α, Y]; rw [← Real.exp_add]; ring_nf
  have hg1_int : Integrable (fun ω ↦ g (β 1 ω)) P := by rw [hg1_eq]; exact hexptY_int.const_mul _
  have hg1_le : ∫ ω, g (β 1 ω) ∂P ≤ Real.exp (-α) := by
    rw [hg1_eq, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hint_le_one (Real.exp_pos _).le).trans_eq (mul_one _)
  have hprod_int : Integrable (fun ω ↦ ∏ j ∈ Finset.Icc 1 i, g (β j ω)) P := by
    have h_ind : iIndepFun (fun j : Finset.Icc 1 i ↦ g ∘ (β j)) P :=
      (hβ_indep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)).precomp Subtype.val_injective
    have h_each : ∀ j : Finset.Icc 1 i, Integrable (g ∘ (β j)) P := fun j ↦
      ((hβ_ident j).comp hg_meas).integrable_iff.mpr hg1_int
    have h_fintype : Integrable (∏ j : Finset.Icc 1 i, g ∘ β j) P := by
      clear hg1_le
      induction (Finset.univ : Finset (Finset.Icc 1 i)) using Finset.induction_on with
      | empty => rw [Finset.prod_empty]; exact integrable_const 1
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact ((h_ind.indepFun_finsetProd_of_notMem
          (fun j ↦ hg_meas.comp (hβ_meas j)) ha).symm).integrable_mul (h_each a) ih
    refine h_fintype.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Finset.prod_apply]; exact Finset.prod_coe_sort (Finset.Icc 1 i) (fun j ↦ g (β j ω))
  have hmarkov : P.real {ω | μ + ε < meanLogSurvival β i ω} ≤
      ∫ ω, ∏ j ∈ Finset.Icc 1 i, g (β j ω) ∂P := by
    have hset : MeasurableSet {ω | μ + ε < meanLogSurvival β i ω} := by
      refine (measurableSet_Ioi (a := μ + ε)).preimage ?_
      rw [funext (meanLogSurvival_def β i)]
      refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
      rw [funext (logSurvival_apply β j)]; exact (Real.measurable_log.comp (hβ_meas j)).neg
    rw [← integral_indicator_one hset]
    refine integral_mono ((integrable_indicator_iff hset).mpr integrableOn_const)
      hprod_int fun ω ↦ ?_
    by_cases hω : ω ∈ {ω | μ + ε < meanLogSurvival β i ω}
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : μ + ε < (i : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 i, logSurvival β j ω := by
        change μ + ε < meanLogSurvival β i ω at hω; rwa [meanLogSurvival_def] at hω
      have hsum_gt : (i : ℝ) * (μ + ε) < ∑ j ∈ Finset.Icc 1 i, logSurvival β j ω := by
        linarith [(mul_lt_mul_iff_right₀ hi_pos).mpr h1,
          mul_inv_cancel_left₀ hi_pos.ne' (∑ j ∈ Finset.Icc 1 i, logSurvival β j ω)]
      have hprod_eq : ∏ j ∈ Finset.Icc 1 i, g (β j ω) =
          Real.exp (t * ((∑ j ∈ Finset.Icc 1 i, logSurvival β j ω) - (i : ℝ) * (μ + ε))) := by
        dsimp [g]; rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
        refine congrArg Real.exp (congrArg (t * ·) ?_); simp [logSurvival_apply]; ring
      rw [hprod_eq, Real.one_le_exp_iff]; exact mul_nonneg ht0.le (sub_nonneg.mpr hsum_gt.le)
    · rw [Set.indicator_of_notMem hω]; exact Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le
  calc P.real {ω | μ + ε < meanLogSurvival β i ω}
      ≤ ∫ ω, ∏ j ∈ Finset.Icc 1 i, g (β j ω) ∂P := hmarkov
    _ = ∏ j ∈ Finset.Icc 1 i, ∫ ω, g (β j ω) ∂P := by
        simpa using integral_finset_prod_indep hβ_indep hβ_meas (Finset.Icc 1 i)
          (fun _ ↦ g) (fun _ ↦ hg_meas) 0
    _ = ∏ _j ∈ Finset.Icc 1 i, ∫ ω, g (β 1 ω) ∂P :=
        Finset.prod_congr rfl fun j _ ↦ ((hβ_ident j).comp hg_meas).integral_eq
    _ ≤ ∏ _j ∈ Finset.Icc 1 i, Real.exp (-α) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (fun _ _ ↦ hg1_le)
    _ = Real.exp (-α * (i : ℝ)) := by
        rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← Real.exp_nat_mul]; ring_nf

/-- Under the exponential tail bound `P(W̄_i > μ + ε) ≤ e^{-α i}` (`α > 0`), for `K ≥ 0` and
`n ≥ 1`, `P(B_n^c) ≤ 1 / ((1 - e^{-α}) n^{α K})` (`main.tex:420`). -/
theorem prob_compl_eventB_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {μ ε K α : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K)
    (hbound : ∀ i : ℕ, 1 ≤ i →
      P.real {ω | μ + ε < meanLogSurvival β i ω} ≤ Real.exp (-α * (i : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    P.real (eventB β μ ε K n)ᶜ ≤ 1 / ((1 - Real.exp (-α)) * (n : ℝ) ^ (α * K)) := by
  have hx : 0 ≤ K * Real.log (n : ℝ) :=
    mul_nonneg hK (Real.log_nonneg (Nat.one_le_cast.mpr hn))
  let m : ℕ := Nat.floor (K * Real.log (n : ℝ)) + 1
  have hsub : (eventB β μ ε K n)ᶜ ⊆
      ⋃ k : ℕ, {ω | μ + ε < meanLogSurvival β (m + k) ω} := by
    intro ω hω; rw [Set.mem_compl_iff, mem_eventB_iff] at hω; push Not at hω
    rcases hω with ⟨i, hi_gt, hi_mean⟩
    have hmi : m ≤ i := (floor_add_one_le_iff_lt hx i).mpr hi_gt
    exact Set.mem_iUnion.mpr ⟨i - m, by simpa [Nat.add_sub_of_le hmi] using hi_mean⟩
  have h_exp_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h_exp_nonneg : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have heq : (fun k : ℕ ↦ Real.exp (-α * ((m + k : ℕ) : ℝ))) =
      fun k : ℕ ↦ Real.exp (-α * (m : ℝ)) * (Real.exp (-α)) ^ k := by
    ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  have h_summable : Summable (fun k : ℕ ↦ Real.exp (-α * ((m + k : ℕ) : ℝ))) := by
    rw [heq]; exact (summable_geometric_of_lt_one h_exp_nonneg h_exp_lt).mul_left _
  have h_summable_prob :
      Summable (fun k : ℕ ↦ P.real {ω | μ + ε < meanLogSurvival β (m + k) ω}) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hbound (m + k) (by omega)) h_summable
  have h_union : P.real (eventB β μ ε K n)ᶜ ≤
      Real.exp (-α * (m : ℝ)) / (1 - Real.exp (-α)) := by
    calc P.real (eventB β μ ε K n)ᶜ
        ≤ ∑' k : ℕ, P.real {ω | μ + ε < meanLogSurvival β (m + k) ω} :=
          (measureReal_mono hsub).trans (measureReal_iUnion_le_tsum P _ h_summable_prob)
      _ ≤ ∑' k : ℕ, Real.exp (-α * ((m + k : ℕ) : ℝ)) :=
          Summable.tsum_le_tsum (fun k ↦ hbound (m + k) (by omega)) h_summable_prob h_summable
      _ = Real.exp (-α * (m : ℝ)) / (1 - Real.exp (-α)) := by
          rw [heq, tsum_mul_left, tsum_geometric_of_lt_one h_exp_nonneg h_exp_lt, div_eq_mul_inv]
  have hm_gt : K * Real.log (n : ℝ) < (m : ℝ) := by
    dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_m_le : Real.exp (-α * (m : ℝ)) ≤ 1 / (n : ℝ) ^ (α * K) := by
    calc Real.exp (-α * (m : ℝ))
        ≤ Real.exp (-(α * K) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 / (n : ℝ) ^ (α * K) := by
          rw [mul_comm, ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, one_div]
  calc P.real (eventB β μ ε K n)ᶜ
      ≤ (1 / (n : ℝ) ^ (α * K)) / (1 - Real.exp (-α)) :=
        h_union.trans (div_le_div_of_nonneg_right hexp_m_le (sub_nonneg.mpr h_exp_lt.le))
    _ = 1 / ((1 - Real.exp (-α)) * (n : ℝ) ^ (α * K)) := by rw [div_div, mul_comm]

/-- When `α > 0` and `α * K > 1`, the sequence `n ↦ P(B_n^c)` is summable (`main.tex:421`). -/
theorem summable_prob_compl_eventB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {μ ε K α : ℝ}
    (hα : 0 < α) (hαK : 1 < α * K)
    (hbound : ∀ i : ℕ, 1 ≤ i →
      P.real {ω | μ + ε < meanLogSurvival β i ω} ≤ Real.exp (-α * (i : ℝ))) :
    Summable (fun n : ℕ ↦ P.real (eventB β μ ε K n)ᶜ) := by
  have hK : 0 ≤ K := (pos_iff_pos_of_mul_pos (zero_lt_one.trans hαK)).mp hα |>.le
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (((Real.summable_one_div_nat_rpow.mpr hαK).comp_injective
      (add_left_injective 1)).mul_left (1 / (1 - Real.exp (-α))))
  exact (prob_compl_eventB_le hα hK hbound (n := n + 1) (by omega)).trans_eq
    (one_div_mul_one_div _ _).symm

/-! ### Section 4.2.2: Splitting bound on `I_n` and definitions of `U_n, v_i, V_n` -/

/-- The product `U_n = ∏_{i = ⌊K ln n⌋ + 1}^n E[exp(-e^{-i(μ+ε)} Z_1)]` (`main.tex:424-426`). -/
noncomputable def seqU {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℕ)
    (μ ε K : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc (Nat.floor (K * Real.log (n : ℝ)) + 1) n,
    ∫ ω, Real.exp (-Real.exp (-(i : ℝ) * (μ + ε)) * (Z 1 ω : ℝ)) ∂P

/-- Definitional unfolding of `seqU`. -/
theorem seqU_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℕ)
    (μ ε K : ℝ) (n : ℕ) :
    seqU P Z μ ε K n =
      ∏ i ∈ Finset.Icc (Nat.floor (K * Real.log (n : ℝ)) + 1) n,
        ∫ ω, Real.exp (-Real.exp (-(i : ℝ) * (μ + ε)) * (Z 1 ω : ℝ)) ∂P := by rfl

/-- The term `v_i = -ln E[exp(-λ_i Z_1)]` where `λ_i = e^{-i(μ+ε)}` (`main.tex:428-430`). -/
noncomputable def seqVTerm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℕ)
    (μ ε : ℝ) (i : ℕ) : ℝ :=
  -Real.log (∫ ω, Real.exp (-Real.exp (-(i : ℝ) * (μ + ε)) * (Z 1 ω : ℝ)) ∂P)

/-- Definitional unfolding of `seqVTerm`. -/
theorem seqVTerm_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℕ)
    (μ ε : ℝ) (i : ℕ) :
    seqVTerm P Z μ ε i =
      -Real.log (∫ ω, Real.exp (-Real.exp (-(i : ℝ) * (μ + ε)) * (Z 1 ω : ℝ)) ∂P) := by rfl

/-- The sum `V_n = ∑_{i = ⌊K ln n⌋ + 1}^n v_i` (`main.tex:432`). -/
noncomputable def seqVSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℕ)
    (μ ε K : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (Nat.floor (K * Real.log (n : ℝ)) + 1) n, seqVTerm P Z μ ε i

/-- Definitional unfolding of `seqVSum`. -/
theorem seqVSum_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℕ → Ω → ℕ)
    (μ ε K : ℝ) (n : ℕ) :
    seqVSum P Z μ ε K n =
      ∑ i ∈ Finset.Icc (Nat.floor (K * Real.log (n : ℝ)) + 1) n, seqVTerm P Z μ ε i := by rfl

private lemma integrable_exp_neg_mul_nat {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun ω ↦ Real.exp (-lam * (X ω : ℝ))) P := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (Nat.cast_nonneg _)

/-- The identity `U_n = exp(-V_n)` (`main.tex:433`). -/
theorem seqU_eq_exp_neg_seqVSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ : Measurable (Z 1))
    (μ ε K : ℝ) (n : ℕ) :
    seqU P Z μ ε K n = Real.exp (-seqVSum P Z μ ε K n) := by
  rw [seqU_def, seqVSum_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [seqVTerm_def, neg_neg, Real.exp_log]
  exact integral_exp_pos (integrable_exp_neg_mul_nat P hZ (Real.exp_pos _).le)

/-- For an i.i.d. influx sequence `Z`, `U_n = E[exp(-∑_{i = ⌊K ln n⌋ + 1}^n Z_{i+1} e^{-i(μ+ε)})]`
(`main.tex:424-426`). -/
theorem seqU_eq_integral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℕ} (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_indep : iIndepFun Z P) (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 1) P P)
    (μ ε K : ℝ) (n : ℕ) :
    seqU P Z μ ε K n =
      ∫ ω, Real.exp (-∑ i ∈ Finset.Icc (Nat.floor (K * Real.log (n : ℝ)) + 1) n,
        (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ + ε))) ∂P := by
  let s := Finset.Icc (Nat.floor (K * Real.log (n : ℝ)) + 1) n
  let f : ℕ → ℕ → ℝ := fun i z ↦ Real.exp (-Real.exp (-(i : ℝ) * (μ + ε)) * (z : ℝ))
  have hf_meas : ∀ i, Measurable (f i) := fun _ ↦ by fun_prop
  have hprod_eq : (fun ω ↦ Real.exp (-∑ i ∈ s,
      (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ + ε)))) =
      fun ω ↦ ∏ i ∈ s, f i (Z (i + 1) ω) := by
    ext ω; rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by dsimp [f]; ring_nf
  rw [hprod_eq, integral_finset_prod_indep hZ_indep hZ_meas s f hf_meas 1, seqU_def]
  exact Finset.prod_congr rfl fun i _ ↦ (((hZ_ident (i + 1)).comp (hf_meas i)).integral_eq).symm

private lemma forwardSurvivalProd_pos_and_le_one {Ω : Type*} (β : ℕ → Ω → ℝ) {i : ℕ} {ω : Ω}
    (hω : ∀ j ∈ Finset.Icc 1 i, 0 < β j ω ∧ β j ω < 1) :
    0 < forwardSurvivalProd β i ω ∧ forwardSurvivalProd β i ω ≤ 1 := by
  rw [forwardSurvivalProd_def]
  exact ⟨Finset.prod_pos fun j hj ↦ (hω j hj).1,
    Finset.prod_le_one₀ (fun j hj ↦ (hω j hj).1.le) (fun j hj ↦ (hω j hj).2.le)⟩

private lemma returnExponent_nonpos {Ω : Type*} (β : ℕ → Ω → ℝ) (Z : ℕ → Ω → ℕ) {n : ℕ} {ω : Ω}
    (hω : ∀ j ∈ Finset.Icc 1 n, 0 < β j ω ∧ β j ω < 1) :
    returnExponent β Z n ω ≤ 0 := by
  rw [returnExponent_def]
  refine Finset.sum_nonpos fun i hi ↦ ?_
  have hsub : Finset.Icc 1 i ⊆ Finset.Icc 1 n :=
    Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi).2
  rcases forwardSurvivalProd_pos_and_le_one β (fun j hj ↦ hω j (hsub hj)) with ⟨hp, hl⟩
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (Real.log_nonpos (by linarith) (by linarith))

private lemma measurable_returnExponent {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} (hβ_meas : ∀ j, Measurable (β j))
    (hZ_meas : ∀ i, Measurable (Z i)) (n : ℕ) :
    Measurable (returnExponent β Z n) := by
  rw [funext (returnExponent_def β Z n)]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  rw [funext (forwardSurvivalProd_def β i)]
  refine (measurable_from_top.comp (hZ_meas (i + 1))).mul ?_
  exact Real.measurable_log.comp
    (measurable_const.sub (Finset.measurable_prod _ fun j _ ↦ hβ_meas j))

/-- Splitting bound `I_n ≤ U_n + P(B_n^c)` (`main.tex:407-415`). -/
theorem returnIntegral_le_seqU_add_prob_compl_eventB {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ}
    (hβ_meas : ∀ j, Measurable (β j))
    (hβ_bounds : ∀ j, ∀ᵐ ω ∂P, 0 < β j ω ∧ β j ω < 1)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 1) P P)
    {μ ε K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    returnIntegral P β Z n ≤ seqU P Z μ ε K n + P.real (eventB β μ ε K n)ᶜ := by
  let s := Finset.Icc (Nat.floor (K * Real.log (n : ℝ)) + 1) n
  have hs_sub : s ⊆ Finset.Icc 1 n := fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega
  have hx : 0 ≤ K * Real.log (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Nat.cast_zero, Real.log_zero, mul_zero]
    · exact mul_nonneg hK (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)))
  have hB_meas : MeasurableSet (eventB β μ ε K n) := by
    have h_eq : eventB β μ ε K n =
        ⋂ (i : ℕ) (_ : K * Real.log (n : ℝ) < (i : ℝ)),
          {ω | meanLogSurvival β i ω ≤ μ + ε} := by ext ω; simp [eventB_def]
    rw [h_eq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ ?_
    refine (measurableSet_Iic (a := μ + ε)).preimage ?_
    rw [funext (meanLogSurvival_def β i)]
    refine measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
    rw [funext (logSurvival_apply β j)]; exact (Real.measurable_log.comp (hβ_meas j)).neg
  have hae_β : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 n, 0 < β j ω ∧ β j ω < 1 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ hβ_bounds j
  let g : Ω → ℝ := fun ω ↦ Real.exp (-∑ i ∈ s,
    (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ + ε)))
  have hg_int : Integrable g P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · refine Real.measurable_exp.comp (Measurable.neg (Finset.measurable_sum _ fun i _ ↦ ?_))
        |>.aestronglyMeasurable
      exact (measurable_from_top.comp (hZ_meas (i + 1))).mul measurable_const
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hret_int : Integrable (fun ω ↦ Real.exp (returnExponent β Z n ω)) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.measurable_exp.comp
        (measurable_returnExponent hβ_meas hZ_meas n)).aestronglyMeasurable ?_
    filter_upwards [hae_β] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact returnExponent_nonpos β Z hω
  have hind_int : Integrable ((eventB β μ ε K n)ᶜ.indicator (1 : Ω → ℝ)) P :=
    (integrable_indicator_iff hB_meas.compl).mpr integrableOn_const
  rw [returnIntegral_def, seqU_eq_integral_exp hZ_meas hZ_indep hZ_ident,
    ← integral_indicator_one hB_meas.compl, ← integral_add hg_int hind_int]
  refine integral_mono_ae hret_int (hg_int.add hind_int) ?_
  filter_upwards [hae_β] with ω hω
  change Real.exp (returnExponent β Z n ω) ≤ g ω + (eventB β μ ε K n)ᶜ.indicator (1 : Ω → ℝ) ω
  by_cases hB : ω ∈ eventB β μ ε K n
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hB), add_zero]
    refine Real.exp_le_exp.mpr ?_
    rw [returnExponent_def, ← Finset.sum_neg_distrib]
    calc ∑ i ∈ Finset.Icc 1 n, (Z (i + 1) ω : ℝ) * Real.log (1 - forwardSurvivalProd β i ω)
        ≤ ∑ i ∈ s, (Z (i + 1) ω : ℝ) * Real.log (1 - forwardSurvivalProd β i ω) := by
          refine Finset.sum_le_sum_of_subset_of_nonpos hs_sub fun i hi _ ↦ ?_
          have hsub : Finset.Icc 1 i ⊆ Finset.Icc 1 n :=
            Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi).2
          rcases forwardSurvivalProd_pos_and_le_one β (fun j hj ↦ hω j (hsub hj)) with ⟨hp, hl⟩
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
            (Real.log_nonpos (by linarith) (by linarith))
      _ ≤ ∑ i ∈ s, -((Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ + ε))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_Icc : i ∈ Finset.Icc 1 n := hs_sub hi
          have hsub_Icc : Finset.Icc 1 i ⊆ Finset.Icc 1 n :=
            Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi_Icc).2
          have hmean_le : meanLogSurvival β i ω ≤ μ + ε :=
            hB i ((floor_add_one_le_iff_lt hx i).mp (Finset.mem_Icc.mp hi).1)
          have hprod_eq := forwardSurvivalProd_eq_exp_neg_mul_meanLogSurvival β
            (Finset.mem_Icc.mp hi_Icc).1 (fun j hj ↦ (hω j (hsub_Icc hj)).1)
          have hprod_lt : forwardSurvivalProd β i ω < 1 := by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.mp hi_Icc).1
            rw [add_comm 1 k] at hi_Icc ⊢; rw [forwardSurvivalProd_succ]
            have hle_k := (forwardSurvivalProd_pos_and_le_one β (i := k)
              (fun j hj ↦ hω j (by rw [Finset.mem_Icc] at hi_Icc hj ⊢; omega))).2
            nlinarith [(hω (k + 1) hi_Icc).1, (hω (k + 1) hi_Icc).2]
          have hprod_ge : Real.exp (-(i : ℝ) * (μ + ε)) ≤ forwardSurvivalProd β i ω := by
            rw [hprod_eq]; exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
          have hlog_le : Real.log (1 - forwardSurvivalProd β i ω) ≤
              -Real.exp (-(i : ℝ) * (μ + ε)) := by
            rw [← Real.log_exp (-Real.exp (-(i : ℝ) * (μ + ε)))]
            exact Real.log_le_log (by linarith)
              (by linarith [Real.add_one_le_exp (-Real.exp (-(i : ℝ) * (μ + ε)))])
          nlinarith [Nat.cast_nonneg (α := ℝ) (Z (i + 1) ω)]
  · rw [Set.indicator_of_mem (Set.mem_compl hB), Pi.one_apply]
    linarith [Real.exp_le_one_iff.mpr (returnExponent_nonpos β Z hω), (Real.exp_pos (-∑ i ∈ s,
      (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ + ε)))).le]

/-! ### Section 4.2.3: Asymptotic lower bound on `v_i` and `V_n` (`main.tex:433-486`) -/

private lemma laplace_tail_identity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, Real.exp (-lam * (X ω : ℝ)) ∂P =
      1 - (Real.exp lam - 1) *
        ∑' k : ℕ, Real.exp (-lam * ((k + 1 : ℕ) : ℝ)) * P.real {ω | k + 1 ≤ X ω} := by
  let f : ℕ → Ω → ℝ := fun k ω ↦
    Real.exp (-lam * ((k + 1 : ℕ) : ℝ)) * ({ω | k + 1 ≤ X ω}.indicator (1 : Ω → ℝ) ω)
  have hset_meas : ∀ k : ℕ, MeasurableSet {ω | k + 1 ≤ X ω} := fun k ↦
    measurableSet_Ici.preimage hX
  have hgeom_sum : Summable (fun k : ℕ ↦ Real.exp (-lam * ((k + 1 : ℕ) : ℝ))) := by
    have heq : (fun k : ℕ ↦ Real.exp (-lam * ((k + 1 : ℕ) : ℝ))) =
        fun k : ℕ ↦ Real.exp (-lam) * (Real.exp (-lam)) ^ k := by
      ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
    rw [heq]; exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  have hf_int : ∀ k : ℕ, Integrable (f k) P := fun k ↦
    ((integrable_indicator_iff (hset_meas k)).mpr integrableOn_const).const_mul _
  have hf_int_norm : Summable (fun k : ℕ ↦ ∫ ω, ‖f k ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hgeom_sum
    calc ∫ ω, ‖f k ω‖ ∂P
        ≤ ∫ _ω, Real.exp (-lam * ((k + 1 : ℕ) : ℝ)) ∂P := by
          refine integral_mono (hf_int k).norm (integrable_const _) fun ω ↦ ?_
          have hf_nonneg : 0 ≤ f k ω := mul_nonneg (Real.exp_pos _).le
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
          rw [Real.norm_of_nonneg hf_nonneg]
          exact mul_le_of_le_one_right (Real.exp_pos _).le
            (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
      _ = Real.exp (-lam * ((k + 1 : ℕ) : ℝ)) := by rw [integral_const, probReal_univ, one_smul]
  have h_pointwise : ∀ ω : Ω, (Real.exp lam - 1) * (∑' k : ℕ, f k ω) =
      1 - Real.exp (-lam * (X ω : ℝ)) := by
    intro ω
    have h_tsum : (∑' k : ℕ, f k ω) =
        ∑ k ∈ Finset.range (X ω), Real.exp (-lam * ((k + 1 : ℕ) : ℝ)) := by
      rw [tsum_eq_sum (s := Finset.range (X ω))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmem : ω ∈ {ω' | k + 1 ≤ X ω'} := Finset.mem_range.mp hk
        dsimp [f]; rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      · intro k hk
        have hnot : ω ∉ {ω' | k + 1 ≤ X ω'} := by
          change ¬ (k + 1 ≤ X ω); rw [Finset.mem_range] at hk; omega
        dsimp [f]; rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [h_tsum, Finset.mul_sum]
    have h_tele : ∑ k ∈ Finset.range (X ω),
        (Real.exp lam - 1) * Real.exp (-lam * ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (X ω),
          (Real.exp (-lam * (k : ℝ)) - Real.exp (-lam * ((k + 1 : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [sub_mul, one_mul, ← Real.exp_add]; congr 1; push_cast; ring_nf
    rw [h_tele, Finset.sum_range_sub' (fun k : ℕ ↦ Real.exp (-lam * (k : ℝ)))]; simp
  have h_int_tsum : (∑' k : ℕ, ∫ ω, f k ω ∂P) = ∫ ω, (∑' k : ℕ, f k ω) ∂P :=
    integral_tsum_of_summable_integral_norm hf_int hf_int_norm
  have h_each_int : ∀ k : ℕ, ∫ ω, f k ω ∂P =
      Real.exp (-lam * ((k + 1 : ℕ) : ℝ)) * P.real {ω | k + 1 ≤ X ω} := fun k ↦ by
    dsimp [f]; rw [integral_const_mul, integral_indicator_one (hset_meas k)]
  have h_mul := congrArg (fun x ↦ (Real.exp lam - 1) * x) h_int_tsum.symm
  simp_rw [h_each_int] at h_mul
  rw [← integral_const_mul] at h_mul
  simp_rw [h_pointwise] at h_mul
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_exp_neg_mul_nat P hX hlam.le),
    integral_const, probReal_univ, one_smul] at h_mul
  linarith

/-- Lower bound on `v_i` via the Laplace transform tail identity (`main.tex:435-437`). -/
theorem seqVTerm_ge_laplace_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ : Measurable (Z 1))
    (μ ε : ℝ) (i : ℕ) :
    (Real.exp (Real.exp (-(i : ℝ) * (μ + ε))) - 1) *
      (∑' k : ℕ, Real.exp (-Real.exp (-(i : ℝ) * (μ + ε)) * ((k + 1 : ℕ) : ℝ)) *
        P.real {ω | k + 1 ≤ Z 1 ω}) ≤
      seqVTerm P Z μ ε i := by
  let lam := Real.exp (-(i : ℝ) * (μ + ε))
  have hlam : 0 < lam := Real.exp_pos _
  have hint_pos : 0 < ∫ ω, Real.exp (-lam * (Z 1 ω : ℝ)) ∂P :=
    integral_exp_pos (integrable_exp_neg_mul_nat P hZ hlam.le)
  have hlap := laplace_tail_identity P hZ hlam
  let x := (Real.exp lam - 1) *
    ∑' k : ℕ, Real.exp (-lam * ((k + 1 : ℕ) : ℝ)) * P.real {ω | k + 1 ≤ Z 1 ω}
  have hlog : Real.log (1 - x) ≤ -x := by
    rw [← Real.log_exp (-x)]
    exact Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp (-x)])
  rw [seqVTerm_def]; change x ≤ -Real.log (∫ ω, Real.exp (-lam * (Z 1 ω : ℝ)) ∂P)
  rw [hlap]; linarith

/-- When `liminf_{t → ∞} t P(ln Z_1 > t) > μ` in `EReal` (covering both finite `liminf > μ` and
`liminf = +∞`), there exist `μ' > μ` and `k₃ ≥ 2` such that
`P(Z_1 ≥ k) ≥ μ' / ln k` for all `k ≥ k₃` (`main.tex:439-441`). -/
theorem exists_tail_prob_ge_of_lt_liminf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : ℕ → Ω → ℕ} {μ : ℝ}
    (hlim : (μ : EReal) < liminf (fun t : ℝ ↦ ((t * logTailProb P (Z 1) t : ℝ) : EReal)) atTop) :
    ∃ μ' : ℝ, μ < μ' ∧ ∃ k₃ : ℕ, 2 ≤ k₃ ∧ ∀ k : ℕ, k₃ ≤ k →
      μ' / Real.log (k : ℝ) ≤ P.real {ω | k ≤ Z 1 ω} := by
  have hμ'_exists : ∃ μ' : ℝ, μ < μ' ∧
      ((μ' : ℝ) : EReal) <
        liminf (fun t : ℝ ↦ ((t * logTailProb P (Z 1) t : ℝ) : EReal)) atTop := by
    generalize hL : liminf (fun t : ℝ ↦ ((t * logTailProb P (Z 1) t : ℝ) : EReal)) atTop = L at hlim
    induction L using EReal.rec with
    | bot => exact (not_lt_bot hlim).elim
    | coe r =>
      have hμr : μ < r := EReal.coe_lt_coe_iff.mp hlim
      refine ⟨(r + μ) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top =>
      exact ⟨μ + 1, by linarith, EReal.coe_lt_top (μ + 1)⟩
  rcases hμ'_exists with ⟨μ', hμμ', hμ'_lt⟩
  rcases eventually_atTop.mp (eventually_lt_of_lt_liminf hμ'_lt) with ⟨T₀, hT₀⟩
  let k₃ : ℕ := max 2 (Nat.ceil (Real.exp T₀) + 1)
  refine ⟨μ', hμμ', k₃, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left 2 _).trans hk
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hk_ge_exp : Real.exp T₀ ≤ (k : ℝ) := by
    have : Nat.ceil (Real.exp T₀) + 1 ≤ k := (le_max_right 2 _).trans hk
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have h_gt : μ' < Real.log (k : ℝ) * logTailProb P (Z 1) (Real.log (k : ℝ)) :=
    EReal.coe_lt_coe_iff.mp (hT₀ (Real.log (k : ℝ))
      (by rw [← Real.log_exp T₀]; exact Real.log_le_log (Real.exp_pos _) hk_ge_exp))
  have h_mono : logTailProb P (Z 1) (Real.log (k : ℝ)) ≤ P.real {ω | k ≤ Z 1 ω} := by
    rw [logTailProb_apply]
    refine measureReal_mono fun ω hω ↦ ?_
    change Real.log (k : ℝ) < Real.log (Z 1 ω : ℝ) at hω; change k ≤ Z 1 ω
    by_contra hlt; push Not at hlt
    rcases eq_or_ne (Z 1 ω) 0 with h0 | hne
    · rw [h0, Nat.cast_zero, Real.log_zero] at hω; exact not_lt_of_ge hlog_pos.le hω
    · exact not_lt_of_ge (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
        (Nat.cast_le.mpr hlt.le)) hω
  rw [div_le_iff₀ hlog_pos]
  calc μ' ≤ Real.log (k : ℝ) * logTailProb P (Z 1) (Real.log (k : ℝ)) := h_gt.le
    _ ≤ P.real {ω | k ≤ Z 1 ω} * Real.log (k : ℝ) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h_mono hlog_pos.le

/-- Monotone/dominated convergence limit of the rescaled Laplace integral (`main.tex:455-458`):
`lim_{i → ∞} ∫_δ^∞ (i ln B / (ln x + i ln B)) e^{-x} dx = e^{-δ}` for `B > 1` and `δ > 0`. -/
theorem tendsto_integral_log_ratio_exp {B δ : ℝ} (hB : 1 < B) (hδ : 0 < δ) :
    Tendsto (fun i : ℕ ↦
      ∫ x in Set.Ioi δ,
        ((i : ℝ) * Real.log B / (Real.log x + (i : ℝ) * Real.log B)) * Real.exp (-x))
      atTop (𝓝 (Real.exp (-δ))) := by
  have hlogB : 0 < Real.log B := Real.log_pos hB
  let N₀ : ℕ := Nat.ceil ((-Real.log δ + 1) / Real.log B) + 1
  have hN₀ : ∀ i ≥ N₀, 1 ≤ Real.log δ + (i : ℝ) * Real.log B := fun i hi ↦ by
    have h1 : (-Real.log δ + 1) / Real.log B ≤ (i : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    linarith [(div_le_iff₀ hlogB).mp h1]
  rw [← integral_exp_neg_Ioi δ]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ (|Real.log δ| + 1) * Real.exp (-x)) ?_ ?_
    ((integrableOn_exp_neg_Ioi δ).const_mul (|Real.log δ| + 1)) ?_
  · refine eventually_atTop.mpr ⟨1, fun i _ ↦ ?_⟩
    exact (Measurable.mul (Measurable.div measurable_const
      (Real.measurable_log.add measurable_const))
      (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  · refine eventually_atTop.mpr ⟨N₀, fun i hi ↦ ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change δ < x at hx
    have hden_ge : 1 ≤ Real.log x + (i : ℝ) * Real.log B := by
      linarith [Real.log_le_log hδ hx.le, hN₀ i hi]
    have hi_nonneg : 0 ≤ (i : ℝ) * Real.log B := mul_nonneg (Nat.cast_nonneg i) hlogB.le
    have hratio_le : (i : ℝ) * Real.log B / (Real.log x + (i : ℝ) * Real.log B) ≤
        |Real.log δ| + 1 := by
      rw [div_le_iff₀ (by linarith)]
      have hlog_ge : -|Real.log δ| ≤ Real.log x :=
        (neg_abs_le (Real.log δ)).trans (Real.log_le_log hδ hx.le)
      nlinarith [abs_nonneg (Real.log δ)]
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hi_nonneg (by linarith)) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right hratio_le (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have h_inv : Tendsto (fun i : ℕ ↦
        (1 + Real.log x / ((i : ℝ) * Real.log B))⁻¹ * Real.exp (-x))
        atTop (𝓝 ((1 + 0)⁻¹ * Real.exp (-x))) :=
      Tendsto.mul_const _ (Tendsto.inv₀ (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hlogB)))
        (by norm_num))
    have h_ev_eq : (fun i : ℕ ↦
        (1 + Real.log x / ((i : ℝ) * Real.log B))⁻¹ * Real.exp (-x)) =ᶠ[atTop]
        fun i : ℕ ↦
          ((i : ℝ) * Real.log B / (Real.log x + (i : ℝ) * Real.log B)) * Real.exp (-x) := by
      refine eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩
      have hiB : (i : ℝ) * Real.log B ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hlogB.ne'
      dsimp only; congr 1; rw [one_add_div hiB, inv_div, add_comm]
    simpa using h_inv.congr' h_ev_eq

/-- Asymptotic lower bound `v_i ≥ k_4 / i` for all large `i`, where
`k_4 = (μ' / (μ + ε)) (1 - 2 ε)` (`main.tex:445-473`). -/
theorem eventually_seqVTerm_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ : Measurable (Z 1))
    {μ μ' ε : ℝ} (hμ : 0 < μ) (hμμ' : μ < μ') (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {k₃ : ℕ} (hk₃ : 2 ≤ k₃)
    (htail : ∀ k : ℕ, k₃ ≤ k → μ' / Real.log (k : ℝ) ≤ P.real {ω | k ≤ Z 1 ω}) :
    ∀ᶠ i : ℕ in atTop,
      ((μ' / (μ + ε)) * (1 - 2 * ε)) / (i : ℝ) ≤ seqVTerm P Z μ ε i := by
  let B : ℝ := Real.exp (μ + ε)
  have hμe : 0 < μ + ε := by linarith
  have hB1 : 1 < B := Real.one_lt_exp_iff.mpr hμe
  have hB_pos : 0 < B := Real.exp_pos _
  let lam : ℕ → ℝ := fun i ↦ Real.exp (-(i : ℝ) * (μ + ε))
  have hlam_pos : ∀ i : ℕ, 0 < lam i := fun _ ↦ Real.exp_pos _
  have hlamB : ∀ i : ℕ, lam i * B ^ i = 1 := fun i ↦ by
    dsimp [lam, B]; rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  let M : ℝ := max (ε + 1) (-Real.log (ε / 2) + 1)
  have hM_gt_ε : ε + 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hexpM : Real.exp (-M) ≤ ε / 2 := by
    have : -Real.log (ε / 2) + 1 ≤ M := le_max_right _ _
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (half_pos hε0))
  have h_lim : Tendsto (fun i : ℕ ↦
      ((i : ℝ) * (μ + ε) / (Real.log M + (i : ℝ) * (μ + ε))) *
        (Real.exp (-(ε + lam i)) - Real.exp (-M)))
      atTop (𝓝 (1 * (Real.exp (-ε) - Real.exp (-M)))) := by
    refine Tendsto.mul ?_ ?_
    · have h_inv : Tendsto (fun i : ℕ ↦
          (1 + Real.log M / ((i : ℝ) * (μ + ε)))⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
        Tendsto.inv₀ (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_mul_const hμe))) (by norm_num)
      have h_ev : (fun i : ℕ ↦ (1 + Real.log M / ((i : ℝ) * (μ + ε)))⁻¹) =ᶠ[atTop]
          fun i : ℕ ↦ (i : ℝ) * (μ + ε) / (Real.log M + (i : ℝ) * (μ + ε)) := by
        refine eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩
        have hne : (i : ℝ) * (μ + ε) ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hμe.ne'
        dsimp only; rw [one_add_div hne, inv_div]; ring
      simpa using h_inv.congr' h_ev
    · refine Tendsto.sub ?_ tendsto_const_nhds
      have h_lam0 : Tendsto lam atTop (𝓝 0) := by
        dsimp [lam]; refine Real.tendsto_exp_atBot.comp ?_
        exact (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hμe)).congr fun i ↦ by
            simp [Function.comp_apply, neg_mul]
      have h_exp : Tendsto (fun i : ℕ ↦ Real.exp (-(ε + lam i)))
          atTop (𝓝 (Real.exp (-(ε + 0)))) :=
        (Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.add h_lam0).neg)
      simpa using h_exp
  have hev1 := h_lim.eventually (lt_mem_nhds (by
    linarith [Real.add_one_le_exp (-ε)] : 1 - 2 * ε < 1 * (Real.exp (-ε) - Real.exp (-M))))
  have hBi_atTop : Tendsto (fun i : ℕ ↦ B ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hB1
  have hev4 : ∀ᶠ i : ℕ in atTop, 0 < Real.log M + (i : ℝ) * (μ + ε) :=
    (tendsto_atTop_add_const_left _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const hμe)).eventually_gt_atTop 0
  filter_upwards [hev1, (hBi_atTop.const_mul_atTop hε0).eventually_ge_atTop (k₃ : ℝ),
    hBi_atTop.eventually_ge_atTop 1, hev4, eventually_ge_atTop 1] with i hi1 hi2 hi3 hi4 hi_pos
  let m_i : ℕ := Nat.ceil (ε * B ^ i)
  let M_i : ℕ := Nat.floor (M * B ^ i)
  have hm_ge_k3 : k₃ ≤ m_i := (Nat.ceil_natCast k₃).symm.trans_le (Nat.ceil_mono hi2)
  have hm_ge_2 : 2 ≤ m_i := hk₃.trans hm_ge_k3
  have hm_le_M : m_i ≤ M_i := by
    have h1 : (m_i : ℝ) < ε * B ^ i + 1 := Nat.ceil_lt_add_one (mul_nonneg hε0.le (by positivity))
    exact Nat.le_floor (by nlinarith)
  have hlogM_i : ∀ j ∈ Finset.Ico m_i (M_i + 1),
      0 < Real.log (j : ℝ) ∧ Real.log (j : ℝ) ≤ Real.log M + (i : ℝ) * (μ + ε) := by
    intro j hj; rw [Finset.mem_Ico] at hj
    have hj2 : 2 ≤ j := hm_ge_2.trans hj.1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj_le : (j : ℝ) ≤ M * B ^ i :=
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hj.2)).trans (Nat.floor_le (by positivity))
    refine ⟨Real.log_pos (by exact_mod_cast (show 1 < j by omega)), ?_⟩
    calc Real.log (j : ℝ) ≤ Real.log (M * B ^ i) := Real.log_le_log hj_pos hj_le
      _ = Real.log M + (i : ℝ) * (μ + ε) := by
          rw [Real.log_mul hM_pos.ne' (pow_ne_zero i hB_pos.ne'), Real.log_pow, Real.log_exp]
  have h_tsum_ge :
      (μ' / (Real.log M + (i : ℝ) * (μ + ε))) *
        (∑ j ∈ Finset.Ico m_i (M_i + 1), Real.exp (-lam i * (j : ℝ))) ≤
      ∑' k : ℕ, Real.exp (-lam i * ((k + 1 : ℕ) : ℝ)) * P.real {ω | k + 1 ≤ Z 1 ω} := by
    have h_summable : Summable (fun k : ℕ ↦
        Real.exp (-lam i * ((k + 1 : ℕ) : ℝ)) * P.real {ω | k + 1 ≤ Z 1 ω}) := by
      have heq : (fun k : ℕ ↦ Real.exp (-lam i * ((k + 1 : ℕ) : ℝ))) =
          fun k : ℕ ↦ Real.exp (-lam i) * (Real.exp (-lam i)) ^ k := by
        ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
        (fun k ↦ mul_le_of_le_one_right (Real.exp_pos _).le
          ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)) ?_
      rw [heq]; exact (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [hlam_pos i]))).mul_left _
    calc (μ' / (Real.log M + (i : ℝ) * (μ + ε))) *
          (∑ j ∈ Finset.Ico m_i (M_i + 1), Real.exp (-lam i * (j : ℝ)))
        = ∑ j ∈ Finset.Ico m_i (M_i + 1),
            Real.exp (-lam i * (j : ℝ)) * (μ' / (Real.log M + (i : ℝ) * (μ + ε))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = ∑ k ∈ Finset.Ico (m_i - 1) M_i,
            Real.exp (-lam i * ((k + 1 : ℕ) : ℝ)) *
              (μ' / (Real.log M + (i : ℝ) * (μ + ε))) := by
          have hm1 : m_i - 1 + 1 = m_i := Nat.sub_add_cancel (by omega)
          have h_map := (Finset.sum_Ico_add'
            (fun j : ℕ ↦ Real.exp (-lam i * (j : ℝ)) *
              (μ' / (Real.log M + (i : ℝ) * (μ + ε)))) (m_i - 1) M_i 1).symm
          rwa [hm1] at h_map
      _ ≤ ∑ k ∈ Finset.Ico (m_i - 1) M_i,
            Real.exp (-lam i * ((k + 1 : ℕ) : ℝ)) * P.real {ω | k + 1 ≤ Z 1 ω} := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hk1_mem : k + 1 ∈ Finset.Ico m_i (M_i + 1) := by rw [Finset.mem_Ico]; omega
          rcases hlogM_i (k + 1) hk1_mem with ⟨hlog_pos, hlog_le⟩
          have h1 := div_le_div_of_nonneg_left (hμ.trans hμμ').le hlog_pos hlog_le
          exact mul_le_mul_of_nonneg_left
            (h1.trans (htail (k + 1) (hm_ge_k3.trans (Finset.mem_Ico.mp hk1_mem).1)))
            (Real.exp_pos _).le
      _ ≤ ∑' k : ℕ, Real.exp (-lam i * ((k + 1 : ℕ) : ℝ)) * P.real {ω | k + 1 ≤ Z 1 ω} :=
          h_summable.sum_le_tsum _ (fun k _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
  have h_geom_lower :
      Real.exp (-(ε + lam i)) - Real.exp (-M) ≤
      lam i * ∑ j ∈ Finset.Ico m_i (M_i + 1), Real.exp (-lam i * (j : ℝ)) := by
    have h_tele : (1 - Real.exp (-lam i)) *
        (∑ j ∈ Finset.Ico m_i (M_i + 1), Real.exp (-lam i * (j : ℝ))) =
        Real.exp (-lam i * (m_i : ℝ)) - Real.exp (-lam i * ((M_i + 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      have h_sub : ∑ j ∈ Finset.Ico m_i (M_i + 1),
          (1 - Real.exp (-lam i)) * Real.exp (-lam i * (j : ℝ)) =
          ∑ j ∈ Finset.Ico m_i (M_i + 1),
            ((-Real.exp (-lam i * ((j + 1 : ℕ) : ℝ))) - (-Real.exp (-lam i * (j : ℝ)))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_mul, one_mul, ← Real.exp_add]
        have : -lam i + -lam i * (j : ℝ) = -lam i * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this]; ring
      rw [h_sub, Finset.sum_Ico_sub (fun j : ℕ ↦ -Real.exp (-lam i * (j : ℝ)))
        (Nat.le_succ_of_le hm_le_M)]; ring
    have hm_exp : Real.exp (-(ε + lam i)) ≤ Real.exp (-lam i * (m_i : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hm_lt : (m_i : ℝ) ≤ ε * B ^ i + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h_prod : lam i * (m_i : ℝ) ≤ ε + lam i := by
        calc lam i * (m_i : ℝ) ≤ lam i * (ε * B ^ i + 1) :=
              mul_le_mul_of_nonneg_left hm_lt (hlam_pos i).le
          _ = ε * (lam i * B ^ i) + lam i := by ring
          _ = ε + lam i := by rw [hlamB i, mul_one]
      linarith
    have hM_exp : Real.exp (-lam i * ((M_i + 1 : ℕ) : ℝ)) ≤ Real.exp (-M) := by
      refine Real.exp_le_exp.mpr ?_
      have hM_lt : M * B ^ i ≤ ((M_i + 1 : ℕ) : ℝ) := by
        dsimp [M_i]; push_cast; exact (Nat.lt_floor_add_one _).le
      have h_prod : M ≤ lam i * ((M_i + 1 : ℕ) : ℝ) := by
        calc M = M * (lam i * B ^ i) := by rw [hlamB i, mul_one]
          _ = lam i * (M * B ^ i) := by ring
          _ ≤ lam i * ((M_i + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hM_lt (hlam_pos i).le
      linarith
    calc Real.exp (-(ε + lam i)) - Real.exp (-M)
        ≤ Real.exp (-lam i * (m_i : ℝ)) - Real.exp (-lam i * ((M_i + 1 : ℕ) : ℝ)) := by linarith
      _ = (1 - Real.exp (-lam i)) *
            ∑ j ∈ Finset.Ico m_i (M_i + 1), Real.exp (-lam i * (j : ℝ)) := h_tele.symm
      _ ≤ lam i * ∑ j ∈ Finset.Ico m_i (M_i + 1), Real.exp (-lam i * (j : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-lam i)])
            (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hi_cast_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi_pos
  have hμ'_pos : 0 < μ' := hμ.trans hμμ'
  rw [div_le_iff₀ hi_cast_pos]
  calc (μ' / (μ + ε)) * (1 - 2 * ε)
      ≤ (μ' / (μ + ε)) * (((i : ℝ) * (μ + ε) / (Real.log M + (i : ℝ) * (μ + ε))) *
          (Real.exp (-(ε + lam i)) - Real.exp (-M))) :=
        mul_le_mul_of_nonneg_left hi1.le (div_nonneg hμ'_pos.le hμe.le)
    _ = (i : ℝ) * ((μ' / (Real.log M + (i : ℝ) * (μ + ε))) *
          (Real.exp (-(ε + lam i)) - Real.exp (-M))) := by
        have : μ + ε ≠ 0 := hμe.ne'; field_simp
    _ ≤ (i : ℝ) * (lam i * ((μ' / (Real.log M + (i : ℝ) * (μ + ε))) *
          ∑ j ∈ Finset.Ico m_i (M_i + 1), Real.exp (-lam i * (j : ℝ)))) := by
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h_geom_lower (div_nonneg hμ'_pos.le hi4.le)) hi_cast_pos.le
        linarith
    _ ≤ (i : ℝ) * ((Real.exp (lam i) - 1) *
          ∑' k : ℕ, Real.exp (-lam i * ((k + 1 : ℕ) : ℝ)) * P.real {ω | k + 1 ≤ Z 1 ω}) := by
        refine mul_le_mul_of_nonneg_left ?_ hi_cast_pos.le
        exact mul_le_mul (by linarith [Real.add_one_le_exp (lam i)]) h_tsum_ge
          (mul_nonneg (div_nonneg hμ'_pos.le hi4.le)
            (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
          (by linarith [Real.add_one_le_exp (lam i), hlam_pos i])
    _ ≤ seqVTerm P Z μ ε i * (i : ℝ) := by
        rw [mul_comm (seqVTerm P Z μ ε i)]
        exact mul_le_mul_of_nonneg_left (seqVTerm_ge_laplace_tail hZ μ ε i) hi_cast_pos.le

private lemma log_succ_sub_log_le_inv {i : ℕ} (hi : 1 ≤ i) :
    Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) ≤ 1 / (i : ℝ) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have h1 : ((i + 1 : ℕ) : ℝ) / (i : ℝ) = 1 + 1 / (i : ℝ) := by
    push_cast; rw [add_div, div_self hi_pos.ne']
  rw [← Real.log_div (by positivity) hi_pos.ne', h1]
  exact (Real.log_le_log (by positivity)
    (by linarith [Real.add_one_le_exp (1 / (i : ℝ))])).trans_eq (Real.log_exp _)

private lemma log_le_rpow_div {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x ^ c / c := by
  rw [le_div_iff₀ hc, mul_comm, ← Real.log_rpow hx]
  have h1 : x ^ c ≤ Real.exp (x ^ c) := by linarith [Real.add_one_le_exp (x ^ c)]
  simpa using Real.log_le_log (Real.rpow_pos_of_pos hx c) h1

/-- Asymptotic harmonic lower bound on `V_n` (`main.tex:475-479`):
if `v_i ≥ k_4 / i` for all large `i`, then for all large `n`,
`V_n ≥ k_4 (ln n - ln(K ln n)) - ε`. -/
theorem eventually_seqVSum_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℕ} {μ ε K k_4 : ℝ}
    (hK : 0 < K) (hε : 0 < ε) (hk4 : 0 < k_4)
    (hv : ∀ᶠ i : ℕ in atTop, k_4 / (i : ℝ) ≤ seqVTerm P Z μ ε i) :
    ∀ᶠ n : ℕ in atTop,
      k_4 * (Real.log (n : ℝ) - Real.log (K * Real.log (n : ℝ))) - ε ≤
        seqVSum P Z μ ε K n := by
  rcases eventually_atTop.mp hv with ⟨i₀, hi₀⟩
  have hKlog_atTop : Tendsto (fun n : ℕ ↦ K * Real.log (n : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hK
  have h_log_diff : Tendsto (fun n : ℕ ↦
      k_4 * Real.log (1 + 1 / (K * Real.log (n : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + 1 / (K * Real.log (n : ℝ))) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hKlog_atTop)
    simpa using ((Real.continuousAt_log (by norm_num)).tendsto.comp h1).const_mul k_4
  have hev_le_n : ∀ᶠ n : ℕ in atTop, K * Real.log (n : ℝ) + 1 ≤ (n : ℝ) := by
    have h_rpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [h_rpow.eventually_ge_atTop (2 * K + 1), eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog := log_le_rpow_div hn_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    have h_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
  filter_upwards [h_log_diff.eventually (gt_mem_nhds hε),
    hKlog_atTop.eventually_ge_atTop (i₀ : ℝ), hKlog_atTop.eventually_ge_atTop 1,
    hev_le_n] with n herr hi0 hpos hle_n
  let m : ℕ := Nat.floor (K * Real.log (n : ℝ)) + 1
  have hm_ge_i0 : i₀ ≤ m := Nat.le_succ_of_le (Nat.le_floor hi0)
  have hm_le_n : m ≤ n := by
    have : (Nat.floor (K * Real.log (n : ℝ)) : ℝ) < (n : ℝ) :=
      (Nat.floor_le (by linarith)).trans_lt (by linarith)
    exact Nat.succ_le_of_lt (Nat.cast_lt.mp this)
  have h_sum_ge : k_4 * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤
      seqVSum P Z μ ε K n := by
    rw [seqVSum_def]
    have h_tele := (Finset.sum_Ico_sub (fun i : ℕ ↦ Real.log (i : ℝ))
      (Nat.le_succ_of_le hm_le_n)).symm
    change k_4 * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) ≤
      ∑ i ∈ Finset.Ico m (n + 1), seqVTerm P Z μ ε i
    rw [h_tele, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    calc k_4 * (Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ))
        ≤ k_4 * (1 / (i : ℝ)) :=
          mul_le_mul_of_nonneg_left (log_succ_sub_log_le_inv (by omega)) hk4.le
      _ = k_4 / (i : ℝ) := mul_one_div k_4 (i : ℝ)
      _ ≤ seqVTerm P Z μ ε i := hi₀ i (hm_ge_i0.trans hi.1)
  have hlog_n : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by push_cast; linarith)
  have hlog_m : Real.log (m : ℝ) ≤
      Real.log (K * Real.log (n : ℝ)) + Real.log (1 + 1 / (K * Real.log (n : ℝ))) := by
    have hm_le : (m : ℝ) ≤ K * Real.log (n : ℝ) + 1 := by
      dsimp [m]; push_cast; linarith [Nat.floor_le (show 0 ≤ K * Real.log (n : ℝ) by linarith)]
    have hprod : K * Real.log (n : ℝ) + 1 =
        (K * Real.log (n : ℝ)) * (1 + 1 / (K * Real.log (n : ℝ))) := by
      rw [mul_add, mul_one, mul_one_div_cancel (by linarith)]
    rw [← Real.log_mul (by linarith) (by positivity), ← hprod]
    exact Real.log_le_log (by positivity) hm_le
  change k_4 * Real.log (1 + 1 / (K * Real.log (n : ℝ))) < ε at herr
  nlinarith

/-- Upper bound `U_n ≤ e^ε (n / (K ln n))^{-k_4}` for all large `n` (`main.tex:482-485`). -/
theorem eventually_seqU_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ : Measurable (Z 1))
    {μ ε K k_4 : ℝ} (hK : 0 < K) (hε : 0 < ε) (hk4 : 0 < k_4)
    (hv : ∀ᶠ i : ℕ in atTop, k_4 / (i : ℝ) ≤ seqVTerm P Z μ ε i) :
    ∀ᶠ n : ℕ in atTop,
      seqU P Z μ ε K n ≤ Real.exp ε * ((n : ℝ) / (K * Real.log (n : ℝ))) ^ (-k_4) := by
  have hKlog_atTop : Tendsto (fun n : ℕ ↦ K * Real.log (n : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hK
  filter_upwards [eventually_seqVSum_ge hK hε hk4 hv,
    hKlog_atTop.eventually_gt_atTop 0, eventually_ge_atTop 2] with n hV hKlog_pos hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [seqU_eq_exp_neg_seqVSum hZ]
  calc Real.exp (-seqVSum P Z μ ε K n)
      ≤ Real.exp (-(k_4 * (Real.log (n : ℝ) - Real.log (K * Real.log (n : ℝ))) - ε)) :=
        Real.exp_le_exp.mpr (neg_le_neg hV)
    _ = Real.exp ε * Real.exp (Real.log ((n : ℝ) / (K * Real.log (n : ℝ))) * (-k_4)) := by
        rw [Real.log_div hn_pos.ne' hKlog_pos.ne', ← Real.exp_add]; ring_nf
    _ = Real.exp ε * ((n : ℝ) / (K * Real.log (n : ℝ))) ^ (-k_4) := by
        rw [Real.rpow_def_of_pos (div_pos hn_pos hKlog_pos)]

/-- When `k_4 > 1` and `v_i ≥ k_4 / i` eventually, `seqU P Z μ ε K` is summable
(`main.tex:486`). -/
theorem summable_seqU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ : Measurable (Z 1))
    {μ ε K k_4 : ℝ} (hK : 0 < K) (hε : 0 < ε) (hk4 : 1 < k_4)
    (hv : ∀ᶠ i : ℕ in atTop, k_4 / (i : ℝ) ≤ seqVTerm P Z μ ε i) :
    Summable (seqU P Z μ ε K) := by
  let p : ℝ := (1 + k_4) / 2
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hpk4 : p < k_4 := by dsimp [p]; linarith
  let c : ℝ := (k_4 - p) / (2 * k_4)
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have hev_log := ((tendsto_rpow_atTop hc).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (K / c)
  have hKlog_atTop : Tendsto (fun n : ℕ ↦ K * Real.log (n : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hK
  have hev_bound : ∀ᶠ n : ℕ in atTop,
      ‖seqU P Z μ ε K n‖ ≤ Real.exp ε * (1 / (n : ℝ) ^ p) := by
    filter_upwards [eventually_seqU_le hZ hK hε (zero_lt_one.trans hk4) hv,
      hev_log, hKlog_atTop.eventually_gt_atTop 0, eventually_ge_atTop 2] with
      n hU hlog hKlog_pos hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.norm_of_nonneg (by rw [seqU_eq_exp_neg_seqVSum hZ]; exact (Real.exp_pos _).le)]
    have hKlog_le : K * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((k_4 - p) / k_4) := by
      have h1 := log_le_rpow_div hn_pos hc
      have h2 : K * Real.log (n : ℝ) ≤ (K / c) * (n : ℝ) ^ c := by
        calc K * Real.log (n : ℝ) ≤ K * ((n : ℝ) ^ c / c) :=
              mul_le_mul_of_nonneg_left h1 hK.le
          _ = (K / c) * (n : ℝ) ^ c := by ring
      have h3 : (K / c) * (n : ℝ) ^ c ≤ (n : ℝ) ^ c * (n : ℝ) ^ c :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hn_pos.le c)
      have h4 : (n : ℝ) ^ c * (n : ℝ) ^ c = (n : ℝ) ^ ((k_4 - p) / k_4) := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp [c]; ring
      linarith
    have hratio_ge : (n : ℝ) ^ (p / k_4) ≤ (n : ℝ) / (K * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ hKlog_pos]
      calc (n : ℝ) ^ (p / k_4) * (K * Real.log (n : ℝ))
          ≤ (n : ℝ) ^ (p / k_4) * (n : ℝ) ^ ((k_4 - p) / k_4) :=
            mul_le_mul_of_nonneg_left hKlog_le (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (p / k_4 + (k_4 - p) / k_4) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) := by
            rw [← add_div, add_sub_cancel, div_self (by linarith), Real.rpow_one]
    have hrpow_le : ((n : ℝ) / (K * Real.log (n : ℝ))) ^ (-k_4) ≤ 1 / (n : ℝ) ^ p := by
      rw [Real.rpow_neg (div_nonneg hn_pos.le hKlog_pos.le), ← one_div]
      refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos p) ?_
      calc (n : ℝ) ^ p = ((n : ℝ) ^ (p / k_4)) ^ k_4 := by
            rw [← Real.rpow_mul hn_pos.le, div_mul_cancel₀ _ (by linarith)]
        _ ≤ ((n : ℝ) / (K * Real.log (n : ℝ))) ^ k_4 :=
            Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hratio_ge (by linarith)
    exact hU.trans (mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le)
  exact Summable.of_norm_bounded_eventually_nat
    ((Real.summable_one_div_nat_rpow.mpr hp1).mul_left (Real.exp ε)) hev_bound

/-! ### Section 4.2.4: Theorem 2 (`main.tex:96-102`, `main.tex:399-487`) -/

/-- **Theorem 2 (Return Integral Summability)** (`main.tex:96-102`, `main.tex:399-487`):
under `HasFiniteLogEnvironmentMoment P (β 1) μ` and `Hypothesis2 P (β 1)`, if
`liminf_{t → ∞} t P(ln Z_1 > t) > μ`, then `∑_n I_n < +∞`. -/
theorem thm2_summable_returnIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ} {μ : ℝ}
    (hβ_meas : ∀ j, Measurable (β j)) (hβ_indep : iIndepFun β P)
    (hβ_ident : ∀ j, IdentDistrib (β j) (β 1) P P)
    (hβ_bounds : ∀ j, ∀ᵐ ω ∂P, 0 < β j ω ∧ β j ω < 1)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 1) P P)
    (hμ : HasFiniteLogEnvironmentMoment P (β 1) μ) (hH2 : Hypothesis2 P (β 1))
    (hlim : (μ : EReal) <
      liminf (fun t : ℝ ↦ ((t * logTailProb P (Z 1) t : ℝ) : EReal)) atTop) :
    Summable (fun n : ℕ ↦ returnIntegral P β Z n) := by
  have hμ_pos : 0 < μ := ((hasFiniteLogEnvironmentMoment_iff P (β 1) μ).mp hμ).2.2
  obtain ⟨μ', hμμ', k₃, hk₃, htail⟩ := exists_tail_prob_ge_of_lt_liminf hlim
  have hμ'_pos : 0 < μ' := hμ_pos.trans hμμ'
  let ε : ℝ := min (1 / 4) ((μ' - μ) / (2 * (2 * μ' + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hμμ') (by positivity))
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let k_4 : ℝ := (μ' / (μ + ε)) * (1 - 2 * ε)
  have hk4 : 1 < k_4 := by
    dsimp [k_4]; rw [div_mul_eq_mul_div, one_lt_div (by linarith)]
    have h1 : ε * (2 * (2 * μ' + 1)) ≤ μ' - μ :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨α, hα, hα_bound⟩ := exists_upperTail_meanLogSurvival_bound hβ_meas hβ_indep hβ_ident
    ((hβ_bounds 1).mono fun _ h ↦ h.1) hμ hH2 hε0
  let K : ℝ := 2 / α
  have hK : 0 < K := div_pos zero_lt_two hα
  have hαK : 1 < α * K := by dsimp [K]; rw [mul_div_cancel₀ _ hα.ne']; norm_num
  have hv := eventually_seqVTerm_ge (hZ_meas 1) hμ_pos hμμ' hε0 hε1 hk₃ htail
  refine Summable.of_nonneg_of_le
    (fun n ↦ by rw [returnIntegral_def]; exact integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (fun n ↦ returnIntegral_le_seqU_add_prob_compl_eventB
      hβ_meas hβ_bounds hZ_meas hZ_indep hZ_ident hK.le n)
    ((summable_seqU (hZ_meas 1) hK hε0 hk4 hv).add
      (summable_prob_compl_eventB hα hαK hα_bound))

private def revMap (n k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k ≤ n then n + 1 - k else k

private lemma revMap_injective (n : ℕ) : Function.Injective (revMap n) :=
  Function.Involutive.injective fun k ↦ by dsimp [revMap]; split_ifs <;> omega

private lemma identDistrib_seq_of_iIndepFun {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {ν : Measure α} {X : ℕ → Ω → α}
    (h_indep : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) ν P)
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    IdentDistrib (fun ω i ↦ X i ω) (fun ω i ↦ X (f i) ω) P P := by
  have h1 : HasLaw (fun ω i ↦ X i ω) (Measure.infinitePi fun _ : ℕ ↦ ν) P :=
    h_indep.hasLaw_infinitePi h_law (aemeasurable_pi_iff.mpr fun i ↦ (h_law i).aemeasurable)
  have h2 : HasLaw (fun ω i ↦ X (f i) ω) (Measure.infinitePi fun _ : ℕ ↦ ν) P :=
    (h_indep.precomp hf).hasLaw_infinitePi (fun i ↦ h_law (f i))
      (aemeasurable_pi_iff.mpr fun i ↦ (h_law (f i)).aemeasurable)
  exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩

private lemma survivalProd_revMap {Ω : Type*} (β : ℕ → Ω → ℝ) {i m : ℕ}
    (hi1 : 1 ≤ i) (ω : Ω) :
    survivalProd (fun j ω ↦ β (revMap (m + 1) j) ω) i (m + 1) ω =
      forwardSurvivalProd β (m + 1 - i) ω := by
  rw [survivalProd_def, forwardSurvivalProd_def]
  refine Finset.prod_bij (fun j _ ↦ m + 2 - j)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega)
    (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact ⟨m + 2 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      have hrev : revMap (m + 1) j = m + 2 - j := by
        dsimp [revMap]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, by omega⟩).elim
      rw [hrev])

private lemma prod_one_sub_half_survivalProd_revMap {Ω : Type*} (β : ℕ → Ω → ℝ)
    (Z : ℕ → Ω → ℕ) (m : ℕ) (ω : Ω) :
    (∏ i ∈ Finset.Icc 1 m,
      (1 - (1 / 2 : ℝ) *
        survivalProd (fun j ω ↦ β (revMap (m + 1) j) ω) i (m + 1) ω) ^
        (Z (revMap (m + 1) i) ω)) =
    ∏ ℓ ∈ Finset.Icc 1 m,
      (1 - (1 / 2 : ℝ) * forwardSurvivalProd β ℓ ω) ^ (Z (ℓ + 1) ω) := by
  refine Finset.prod_bij (fun i _ ↦ m + 1 - i)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun ℓ hℓ ↦ by
      rw [Finset.mem_Icc] at hℓ
      exact ⟨m + 1 - ℓ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have hrev : revMap (m + 1) i = (m + 1 - i) + 1 := by
        dsimp [revMap]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hi.1, by omega⟩).elim]; omega
      rw [hrev, survivalProd_revMap β hi.1 ω])

private noncomputable def halfReturnExponent {Ω : Type*} (β : ℕ → Ω → ℝ)
    (Z : ℕ → Ω → ℕ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 m,
    (Z (ℓ + 1) ω : ℝ) * Real.log (1 - (1 / 2 : ℝ) * forwardSurvivalProd β ℓ ω)

private lemma forwardSurvivalProd_nonneg_le_one {Ω : Type*} {β : ℕ → Ω → ℝ}
    (hβ : ∀ j ω, 0 ≤ β j ω ∧ β j ω ≤ 1) (i : ℕ) (ω : Ω) :
    0 ≤ forwardSurvivalProd β i ω ∧ forwardSurvivalProd β i ω ≤ 1 := by
  rw [forwardSurvivalProd_def]
  exact ⟨Finset.prod_nonneg fun j _ ↦ (hβ j ω).1,
    Finset.prod_le_one₀ (fun j _ ↦ (hβ j ω).1) (fun j _ ↦ (hβ j ω).2)⟩

private lemma prod_one_sub_half_forwardSurvivalProd_eq_exp {Ω : Type*} {β : ℕ → Ω → ℝ}
    (hβ : ∀ j ω, 0 ≤ β j ω ∧ β j ω ≤ 1) (Z : ℕ → Ω → ℕ) (m : ℕ) (ω : Ω) :
    (∏ ℓ ∈ Finset.Icc 1 m,
      (1 - (1 / 2 : ℝ) * forwardSurvivalProd β ℓ ω) ^ (Z (ℓ + 1) ω)) =
    Real.exp (halfReturnExponent β Z m ω) := by
  rw [halfReturnExponent, Real.exp_sum]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have hle := (forwardSurvivalProd_nonneg_le_one hβ ℓ ω).2
  rw [Real.exp_nat_mul, Real.exp_log (by linarith)]

private lemma halfReturnExponent_nonpos {Ω : Type*} {β : ℕ → Ω → ℝ}
    (hβ : ∀ j ω, 0 ≤ β j ω ∧ β j ω ≤ 1) (Z : ℕ → Ω → ℕ) (m : ℕ) (ω : Ω) :
    halfReturnExponent β Z m ω ≤ 0 := by
  dsimp only [halfReturnExponent]
  refine Finset.sum_nonpos fun ℓ _ ↦ ?_
  rcases forwardSurvivalProd_nonneg_le_one hβ ℓ ω with ⟨h0, h1⟩
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (Real.log_nonpos (by linarith) (by linarith))

private lemma catastropheKernel_pow_real_singleton_le_halfReturnIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν]
    {q : ℕ → Ω → unitInterval × ℕ}
    (hq_meas : ∀ i, Measurable (q i)) (hq_indep : iIndepFun q P)
    (hq_law : ∀ i, P.map (q i) = ν) (k₀ m : ℕ) :
    (((catastropheKernel ν) ^ (m + 1)) k₀).real {k₀} ≤
      (2 : ℝ) ^ k₀ * ∫ ω, Real.exp (halfReturnExponent
        (fun i ω ↦ ((q i ω).1 : ℝ)) (fun i ω ↦ (q i ω).2) m ω) ∂P := by
  let βu : ℕ → Ω → unitInterval := fun i ω ↦ (q i ω).1
  let β : ℕ → Ω → ℝ := fun i ω ↦ ((q i ω).1 : ℝ)
  let Z : ℕ → Ω → ℕ := fun i ω ↦ (q i ω).2
  have hβ_meas : ∀ j, Measurable (β j) := fun j ↦
    measurable_subtype_coe.comp (measurable_fst.comp (hq_meas j))
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ measurable_snd.comp (hq_meas i)
  have hβ01 : ∀ j ω, 0 ≤ β j ω ∧ β j ω ≤ 1 := fun j ω ↦ (q j ω).1.2
  have hq_hasLaw : ∀ i, HasLaw (fun ω ↦ (βu i ω, Z i ω)) ν P := fun i ↦
    ⟨(hq_meas i).aemeasurable, hq_law i⟩
  have hq_ind : iIndepFun (fun i ω ↦ (βu i ω, Z i ω)) P := hq_indep
  have h_le_pgf : (((catastropheKernel ν) ^ (m + 1)) k₀).real {k₀} ≤
      (2 : ℝ) ^ k₀ * pgf id (((catastropheKernel ν) ^ (m + 1)) k₀) (1 / 2) := by
    have hsum_pgf := hasSum_pgf (((catastropheKernel ν) ^ (m + 1)) k₀)
      (t := (1 / 2 : ℝ)) (by norm_num)
    have hle_sum : (((catastropheKernel ν) ^ (m + 1)) k₀).real {k₀} * (1 / 2 : ℝ) ^ k₀ ≤
        pgf id (((catastropheKernel ν) ^ (m + 1)) k₀) (1 / 2) := by
      have hle := hsum_pgf.summable.sum_le_tsum {k₀}
        (fun n _ ↦ mul_nonneg measureReal_nonneg (by positivity))
      rw [Finset.sum_singleton, hsum_pgf.tsum_eq] at hle
      exact hle
    have hmul := mul_le_mul_of_nonneg_left hle_sum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k₀)
    have hid : (2 : ℝ) ^ k₀ *
        ((((catastropheKernel ν) ^ (m + 1)) k₀).real {k₀} * (1 / 2 : ℝ) ^ k₀) =
        (((catastropheKernel ν) ^ (m + 1)) k₀).real {k₀} := by
      rw [mul_left_comm, ← mul_pow]; norm_num
    linarith
  have hpgf_eq := pgf_catastropheKernel_pow hq_ind hq_hasLaw k₀ (m + 1)
    (s := (1 / 2 : ℝ)) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hpgf_eq
  let f₁ : Ω → ℝ := fun ω ↦ (1 - (1 / 2 : ℝ) * forwardSurvivalProd β (m + 1) ω) ^ k₀ *
    ∏ i ∈ Finset.Icc 1 (m + 1), (1 - (1 / 2 : ℝ) * survivalProd β i (m + 1) ω) ^ (Z i ω)
  let f₂ : Ω → ℝ := fun ω ↦
    ∏ i ∈ Finset.Icc 1 m, (1 - (1 / 2 : ℝ) * survivalProd β i (m + 1) ω) ^ (Z i ω)
  have hpow : Measurable (fun p : ℕ × ℝ ↦ p.2 ^ p.1) :=
    measurable_from_prod_countable_right fun k ↦ measurable_id.pow_const k
  have hfsp_meas : Measurable (forwardSurvivalProd β (m + 1)) := by
    rw [funext (forwardSurvivalProd_def β (m + 1))]
    exact Finset.measurable_prod _ fun j _ ↦ hβ_meas j
  have hsp_meas : ∀ i, Measurable (survivalProd β i (m + 1)) := fun i ↦ by
    rw [funext (survivalProd_def β i (m + 1))]
    exact Finset.measurable_prod _ fun j _ ↦ hβ_meas j
  have hf₁_meas : Measurable f₁ :=
    ((measurable_const.sub (measurable_const.mul hfsp_meas)).pow_const k₀).mul
      (Finset.measurable_prod _ fun i _ ↦
        hpow.comp ((hZ_meas i).prodMk (measurable_const.sub (measurable_const.mul (hsp_meas i)))))
  have hf₂_meas : Measurable f₂ := Finset.measurable_prod _ fun i _ ↦
    hpow.comp ((hZ_meas i).prodMk (measurable_const.sub (measurable_const.mul (hsp_meas i))))
  have hbase_fsp : ∀ ω, 0 ≤ 1 - (1 / 2 : ℝ) * forwardSurvivalProd β (m + 1) ω ∧
      1 - (1 / 2 : ℝ) * forwardSurvivalProd β (m + 1) ω ≤ 1 := fun ω ↦ by
    rcases forwardSurvivalProd_nonneg_le_one hβ01 (m + 1) ω with ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩
  have hbase_sp : ∀ i ω, 0 ≤ 1 - (1 / 2 : ℝ) * survivalProd β i (m + 1) ω ∧
      1 - (1 / 2 : ℝ) * survivalProd β i (m + 1) ω ≤ 1 := fun i ω ↦ by
    rw [survivalProd_def]
    have h0 : 0 ≤ ∏ j ∈ Finset.Ico (i + 1) (m + 2), β j ω :=
      Finset.prod_nonneg fun j _ ↦ (hβ01 j ω).1
    have h1 : ∏ j ∈ Finset.Ico (i + 1) (m + 2), β j ω ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ (hβ01 j ω).1) (fun j _ ↦ (hβ01 j ω).2)
    exact ⟨by linarith, by linarith⟩
  have hf₂_bounds : ∀ ω, 0 ≤ f₂ ω ∧ f₂ ω ≤ 1 := fun ω ↦
    ⟨Finset.prod_nonneg fun i _ ↦ pow_nonneg (hbase_sp i ω).1 _,
      Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hbase_sp i ω).1 _)
        (fun i _ ↦ pow_le_one₀ (hbase_sp i ω).1 (hbase_sp i ω).2)⟩
  have hf₁_int : Integrable f₁ P :=
    Integrable.of_bound hf₁_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      have ha0 := pow_nonneg (hbase_fsp ω).1 k₀
      have ha1 : (1 - (1 / 2 : ℝ) * forwardSurvivalProd β (m + 1) ω) ^ k₀ ≤ 1 :=
        pow_le_one₀ (hbase_fsp ω).1 (hbase_fsp ω).2
      have hb0 : 0 ≤ ∏ i ∈ Finset.Icc 1 (m + 1),
          (1 - (1 / 2 : ℝ) * survivalProd β i (m + 1) ω) ^ (Z i ω) :=
        Finset.prod_nonneg fun i _ ↦ pow_nonneg (hbase_sp i ω).1 _
      have hb1 : ∏ i ∈ Finset.Icc 1 (m + 1),
          (1 - (1 / 2 : ℝ) * survivalProd β i (m + 1) ω) ^ (Z i ω) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (hbase_sp i ω).1 _)
          (fun i _ ↦ pow_le_one₀ (hbase_sp i ω).1 (hbase_sp i ω).2)
      dsimp only [f₁]
      rw [Real.norm_of_nonneg (mul_nonneg ha0 hb0)]
      exact (mul_le_of_le_one_left hb0 ha1).trans hb1)
  have hf₂_int : Integrable f₂ P :=
    Integrable.of_bound hf₂_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hf₂_bounds ω).1]; exact (hf₂_bounds ω).2)
  have hf₁₂ : ∀ ω, f₁ ω ≤ f₂ ω := fun ω ↦ by
    dsimp only [f₁]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hprod_eq : (∏ i ∈ Finset.Icc 1 (m + 1),
          (1 - (1 / 2 : ℝ) * survivalProd β i (m + 1) ω) ^ (Z i ω)) =
        (1 - (1 / 2 : ℝ) * survivalProd β (m + 1) (m + 1) ω) ^ (Z (m + 1) ω) * f₂ ω := by
      rw [hIcc, Finset.prod_insert (by simp)]
    rw [hprod_eq]
    have h1 : (1 - (1 / 2 : ℝ) * forwardSurvivalProd β (m + 1) ω) ^ k₀ ≤ 1 :=
      pow_le_one₀ (hbase_fsp ω).1 (hbase_fsp ω).2
    have hb2 : 0 ≤ (1 - (1 / 2 : ℝ) * survivalProd β (m + 1) (m + 1) ω) ^ (Z (m + 1) ω) :=
      pow_nonneg (hbase_sp (m + 1) ω).1 _
    have h2 : (1 - (1 / 2 : ℝ) * survivalProd β (m + 1) (m + 1) ω) ^ (Z (m + 1) ω) ≤ 1 :=
      pow_le_one₀ (hbase_sp (m + 1) ω).1 (hbase_sp (m + 1) ω).2
    exact (mul_le_of_le_one_left (mul_nonneg hb2 (hf₂_bounds ω).1) h1).trans
      (mul_le_of_le_one_left (hf₂_bounds ω).1 h2)
  have hpgf_le : pgf id (((catastropheKernel ν) ^ (m + 1)) k₀) (1 / 2) ≤ ∫ ω, f₂ ω ∂P := by
    rw [hpgf_eq]; exact integral_mono hf₁_int hf₂_int hf₁₂
  have hid := identDistrib_seq_of_iIndepFun hq_indep hq_hasLaw (revMap_injective (m + 1))
  let Φ : (ℕ → unitInterval × ℕ) → ℝ := fun u ↦ ∏ i ∈ Finset.Icc 1 m,
    (1 - (1 / 2 : ℝ) * ∏ j ∈ Finset.Ico (i + 1) (m + 1 + 1), ((u j).1 : ℝ)) ^ (u i).2
  have hΦ : Measurable Φ := Finset.measurable_prod _ fun i _ ↦
    hpow.comp ((measurable_snd.comp (measurable_pi_apply i)).prodMk (measurable_const.sub
      (measurable_const.mul (Finset.measurable_prod _ fun j _ ↦
        measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply j))))))
  have hcomp := (hid.comp hΦ).integral_eq
  have h1 : f₂ = Φ ∘ (fun ω i ↦ (βu i ω, Z i ω)) := by
    funext ω; simp only [f₂, Φ, Function.comp_apply, survivalProd_def, β, βu]
  have h2 : Φ ∘ (fun ω i ↦ (βu (revMap (m + 1) i) ω, Z (revMap (m + 1) i) ω)) =
      fun ω ↦ Real.exp (halfReturnExponent β Z m ω) := by
    funext ω
    have hprod := prod_one_sub_half_survivalProd_revMap β Z m ω
    simp only [survivalProd_def] at hprod
    rw [← prod_one_sub_half_forwardSurvivalProd_eq_exp hβ01 Z m ω, ← hprod]
    simp only [Φ, Function.comp_apply, β, βu]
  rw [← h1, h2] at hcomp
  exact h_le_pgf.trans (mul_le_mul_of_nonneg_left (hpgf_le.trans_eq hcomp) (by positivity))

private lemma halfReturnIntegral_le_seqU_add_prob_compl_eventB
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ}
    (hβ_meas : ∀ j, Measurable (β j))
    (hβ_bounds : ∀ j, ∀ᵐ ω ∂P, 0 < β j ω ∧ β j ω < 1)
    (hβ01 : ∀ j ω, 0 ≤ β j ω ∧ β j ω ≤ 1)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 1) P P)
    {μ ε₁ K : ℝ} (hε₁ : 0 < ε₁)
    {m : ℕ} (hm : Real.log 2 / ε₁ ≤ K * Real.log (m : ℝ)) :
    ∫ ω, Real.exp (halfReturnExponent β Z m ω) ∂P ≤
      seqU P Z μ (2 * ε₁) K m + P.real (eventB β μ ε₁ K m)ᶜ := by
  have hx : 0 ≤ K * Real.log (m : ℝ) :=
    (div_pos (Real.log_pos (by norm_num)) hε₁).le.trans hm
  let s := Finset.Icc (Nat.floor (K * Real.log (m : ℝ)) + 1) m
  have hs_sub : s ⊆ Finset.Icc 1 m := fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega
  have hB_meas : MeasurableSet (eventB β μ ε₁ K m) := by
    rw [show eventB β μ ε₁ K m = ⋂ (i : ℕ) (_ : K * Real.log (m : ℝ) < (i : ℝ)),
        {ω | meanLogSurvival β i ω ≤ μ + ε₁} by ext ω; simp [eventB_def]]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_Iic (a := μ + ε₁)).preimage ?_
    rw [funext (meanLogSurvival_def β i)]
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ by
      rw [funext (logSurvival_apply β j)]; exact (Real.measurable_log.comp (hβ_meas j)).neg)
  have hae_β : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 m, 0 < β j ω ∧ β j ω < 1 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ hβ_bounds j
  let g : Ω → ℝ := fun ω ↦ Real.exp (-∑ i ∈ s,
    (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ + 2 * ε₁)))
  have hg_int : Integrable g P :=
    (integrable_const (1 : ℝ)).mono'
      (Real.measurable_exp.comp (Measurable.neg (Finset.measurable_sum _ fun i _ ↦
        (measurable_from_top.comp (hZ_meas (i + 1))).mul measurable_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
  have hret_meas : Measurable (halfReturnExponent β Z m) := by
    have heq : halfReturnExponent β Z m = fun ω ↦ ∑ ℓ ∈ Finset.Icc 1 m,
        (Z (ℓ + 1) ω : ℝ) * Real.log (1 - (1 / 2 : ℝ) * forwardSurvivalProd β ℓ ω) := rfl
    rw [heq]
    refine Finset.measurable_sum _ fun ℓ _ ↦ ?_
    simp_rw [forwardSurvivalProd_def]
    exact (measurable_from_top.comp (hZ_meas (ℓ + 1))).mul (Real.measurable_log.comp
      (measurable_const.sub (measurable_const.mul (Finset.measurable_prod _ fun j _ ↦ hβ_meas j))))
  have hret_int : Integrable (fun ω ↦ Real.exp (halfReturnExponent β Z m ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      (Real.measurable_exp.comp hret_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact halfReturnExponent_nonpos hβ01 Z m ω)
  have hind_int : Integrable ((eventB β μ ε₁ K m)ᶜ.indicator (1 : Ω → ℝ)) P :=
    (integrable_indicator_iff hB_meas.compl).mpr integrableOn_const
  rw [seqU_eq_integral_exp hZ_meas hZ_indep hZ_ident μ (2 * ε₁) K m,
    ← integral_indicator_one hB_meas.compl, ← integral_add hg_int hind_int]
  refine integral_mono_ae hret_int (hg_int.add hind_int) ?_
  filter_upwards [hae_β] with ω hω
  change Real.exp (halfReturnExponent β Z m ω) ≤ g ω + (eventB β μ ε₁ K m)ᶜ.indicator (1 : Ω → ℝ) ω
  by_cases hB : ω ∈ eventB β μ ε₁ K m
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hB), add_zero]
    refine Real.exp_le_exp.mpr ?_
    dsimp only [halfReturnExponent]
    rw [← Finset.sum_neg_distrib]
    calc ∑ i ∈ Finset.Icc 1 m,
          (Z (i + 1) ω : ℝ) * Real.log (1 - (1 / 2 : ℝ) * forwardSurvivalProd β i ω)
        ≤ ∑ i ∈ s, (Z (i + 1) ω : ℝ) *
            Real.log (1 - (1 / 2 : ℝ) * forwardSurvivalProd β i ω) := by
          refine Finset.sum_le_sum_of_subset_of_nonpos hs_sub fun i _ _ ↦ ?_
          rcases forwardSurvivalProd_nonneg_le_one hβ01 i ω with ⟨h0, h1⟩
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
            (Real.log_nonpos (by linarith) (by linarith))
      _ ≤ ∑ i ∈ s, -((Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ + 2 * ε₁))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_Icc : i ∈ Finset.Icc 1 m := hs_sub hi
          have hsub_Icc : Finset.Icc 1 i ⊆ Finset.Icc 1 m :=
            Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi_Icc).2
          have hi_gt : K * Real.log (m : ℝ) < (i : ℝ) :=
            (floor_add_one_le_iff_lt hx i).mp (Finset.mem_Icc.mp hi).1
          have hmean_le : meanLogSurvival β i ω ≤ μ + ε₁ := hB i hi_gt
          have hprod_eq := forwardSurvivalProd_eq_exp_neg_mul_meanLogSurvival β
            (Finset.mem_Icc.mp hi_Icc).1 (fun j hj ↦ (hω j (hsub_Icc hj)).1)
          have hprod_ge : Real.exp (-(i : ℝ) * (μ + ε₁)) ≤ forwardSurvivalProd β i ω := by
            rw [hprod_eq]; exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
          have hhalf_ge : Real.exp (-(i : ℝ) * ε₁) ≤ (1 / 2 : ℝ) := by
            have hi_mul : Real.log 2 ≤ (i : ℝ) * ε₁ := (div_le_iff₀ hε₁).mp (hm.trans hi_gt.le)
            calc Real.exp (-(i : ℝ) * ε₁)
                ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
              _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), ← one_div]
          have hcomb_ge :
              Real.exp (-(i : ℝ) * (μ + 2 * ε₁)) ≤ (1 / 2 : ℝ) * forwardSurvivalProd β i ω := by
            rw [show -(i : ℝ) * (μ + 2 * ε₁) = -(i : ℝ) * ε₁ + -(i : ℝ) * (μ + ε₁) by ring,
              Real.exp_add]
            exact mul_le_mul hhalf_ge hprod_ge (Real.exp_pos _).le (by norm_num)
          have hfsp_le1 := (forwardSurvivalProd_nonneg_le_one hβ01 i ω).2
          have hlog_le : Real.log (1 - (1 / 2 : ℝ) * forwardSurvivalProd β i ω) ≤
              -Real.exp (-(i : ℝ) * (μ + 2 * ε₁)) := by
            rw [← Real.log_exp (-Real.exp (-(i : ℝ) * (μ + 2 * ε₁)))]
            exact Real.log_le_log (by linarith)
              (by linarith [Real.add_one_le_exp (-Real.exp (-(i : ℝ) * (μ + 2 * ε₁)))])
          nlinarith [Nat.cast_nonneg (α := ℝ) (Z (i + 1) ω)]
  · rw [Set.indicator_of_mem (Set.mem_compl hB), Pi.one_apply]
    linarith [Real.exp_le_one_iff.mpr (halfReturnExponent_nonpos hβ01 Z m ω),
      (Real.exp_pos (-∑ i ∈ s, (Z (i + 1) ω : ℝ) * Real.exp (-(i : ℝ) * (μ + 2 * ε₁)))).le]

private lemma thm2_exists_eps {μ μ' : ℝ} (hμ : 0 < μ) (hμμ' : μ < μ') :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 1 < (μ' / (μ + ε)) * (1 - 2 * ε) := by
  have hμ'_pos : 0 < μ' := hμ.trans hμμ'
  let ε : ℝ := min (1 / 4) ((μ' - μ) / (2 * (2 * μ' + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hμμ') (by positivity))
  have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨ε, hε0, hε1, ?_⟩
  rw [div_mul_eq_mul_div, one_lt_div (by linarith)]
  have h1 : ε * (2 * (2 * μ' + 1)) ≤ μ' - μ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith

private lemma summable_catastropheKernel_pow_real_singleton_aux
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν]
    {q : ℕ → Ω → unitInterval × ℕ} {β : ℕ → Ω → ℝ} {Z : ℕ → Ω → ℕ}
    (hβ_eq : β = fun i ω ↦ ((q i ω).1 : ℝ)) (hZ_eq : Z = fun i ω ↦ (q i ω).2)
    {μ : ℝ} (k₀ : ℕ)
    (hq_meas : ∀ i, Measurable (q i)) (hq_indep : iIndepFun q P)
    (hq_law : ∀ i, P.map (q i) = ν)
    (hβ_bounds : ∀ i, ∀ᵐ ω ∂P, 0 < β i ω ∧ β i ω < 1)
    (hμ : HasFiniteLogEnvironmentMoment P (β 1) μ)
    (hH2 : Hypothesis2 P (β 1))
    (hlim : (μ : EReal) <
      liminf (fun t : ℝ ↦ ((t * logTailProb P (Z 1) t : ℝ) : EReal)) atTop) :
    Summable (fun n : ℕ ↦ (((catastropheKernel ν) ^ n) k₀).real {k₀}) := by
  have hβ_meas : ∀ j, Measurable (β j) := fun j ↦ by
    rw [hβ_eq]; exact measurable_subtype_coe.comp (measurable_fst.comp (hq_meas j))
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ by
    rw [hZ_eq]; exact measurable_snd.comp (hq_meas i)
  have hβ01 : ∀ j ω, 0 ≤ β j ω ∧ β j ω ≤ 1 := fun j ω ↦ by
    rw [hβ_eq]; exact (q j ω).1.2
  have hβ_indep : iIndepFun β P := by
    rw [hβ_eq]
    exact hq_indep.comp (fun _ r ↦ (r.1 : ℝ)) (fun _ ↦ measurable_subtype_coe.comp measurable_fst)
  have hZ_indep : iIndepFun Z P := by
    rw [hZ_eq]; exact hq_indep.comp (fun _ r ↦ r.2) (fun _ ↦ measurable_snd)
  have hq_ident : ∀ i, IdentDistrib (q i) (q 1) P P := fun i ↦
    ⟨(hq_meas i).aemeasurable, (hq_meas 1).aemeasurable, (hq_law i).trans (hq_law 1).symm⟩
  have hβ_ident : ∀ j, IdentDistrib (β j) (β 1) P P := fun j ↦ by
    rw [hβ_eq]; exact (hq_ident j).comp (measurable_subtype_coe.comp measurable_fst)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 1) P P := fun i ↦ by
    rw [hZ_eq]; exact (hq_ident i).comp measurable_snd
  have hμ_pos : 0 < μ := ((hasFiniteLogEnvironmentMoment_iff P (β 1) μ).mp hμ).2.2
  obtain ⟨μ', hμμ', k₃, hk₃, htail⟩ := exists_tail_prob_ge_of_lt_liminf hlim
  obtain ⟨ε, hε0, hε1, hk4⟩ := thm2_exists_eps hμ_pos hμμ'
  obtain ⟨α, hα, hα_bound⟩ := exists_upperTail_meanLogSurvival_bound hβ_meas hβ_indep hβ_ident
    ((hβ_bounds 1).mono fun _ h ↦ h.1) hμ hH2 (half_pos hε0)
  have hK : 0 < 2 / α := div_pos zero_lt_two hα
  have hαK : 1 < α * (2 / α) := by rw [mul_div_cancel₀ _ hα.ne']; norm_num
  have hv := eventually_seqVTerm_ge (hZ_meas 1) hμ_pos hμμ' hε0 hε1 hk₃ htail
  have hsum_U : Summable (seqU P Z μ ε (2 / α)) :=
    summable_seqU (hZ_meas 1) hK hε0 hk4 hv
  have hsum_B : Summable (fun m : ℕ ↦ P.real (eventB β μ (ε / 2) (2 / α) m)ᶜ) :=
    summable_prob_compl_eventB hα hαK hα_bound
  have hKlog_atTop : Tendsto (fun m : ℕ ↦ (2 / α) * Real.log (m : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hK
  obtain ⟨M₀, hM₀⟩ :=
    eventually_atTop.mp (hKlog_atTop.eventually_ge_atTop (Real.log 2 / (ε / 2)))
  have hsum_tail_rhs : Summable (fun n : ℕ ↦ (2 : ℝ) ^ k₀ *
      (seqU P Z μ ε (2 / α) (n + M₀) + P.real (eventB β μ (ε / 2) (2 / α) (n + M₀))ᶜ)) :=
    ((summable_nat_add_iff M₀).mpr (hsum_U.add hsum_B)).mul_left ((2 : ℝ) ^ k₀)
  have hsum_tail :
      Summable (fun n : ℕ ↦ (((catastropheKernel ν) ^ (n + (M₀ + 1))) k₀).real {k₀}) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_tail_rhs
    rw [show n + (M₀ + 1) = (n + M₀) + 1 by omega]
    have h1 := catastropheKernel_pow_real_singleton_le_halfReturnIntegral
      hq_meas hq_indep hq_law k₀ (n + M₀)
    rw [← hβ_eq, ← hZ_eq] at h1
    have h2 := halfReturnIntegral_le_seqU_add_prob_compl_eventB (μ := μ)
      hβ_meas hβ_bounds hβ01 hZ_meas hZ_indep hZ_ident (half_pos hε0) (hM₀ (n + M₀) (by omega))
    rw [show 2 * (ε / 2) = ε by ring] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact (summable_nat_add_iff (M₀ + 1)).mp hsum_tail

/-- **Theorem 2 (Transience of the Binomial Catastrophe Model)** (`main.tex:96-102`,
`main.tex:399-487`): under `HasFiniteLogEnvironmentMoment` and `Hypothesis2`, if
`liminf_{t → ∞} t P(ln Z_1 > t) > μ` in `EReal`, then every state `x ≥ k₀` is transient for
`catastropheKernel ν`. -/
theorem thm2_isTransient {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure (unitInterval × ℕ)} [IsProbabilityMeasure ν]
    {q : ℕ → Ω → unitInterval × ℕ} {μ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀)
    (hν_pos : 0 < ν {r : unitInterval × ℕ | (r.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ r.2 = k₀})
    (hq_meas : ∀ i, Measurable (q i)) (hq_indep : iIndepFun q P)
    (hq_law : ∀ i, P.map (q i) = ν)
    (hβ_bounds : ∀ i, ∀ᵐ ω ∂P, 0 < ((q i ω).1 : ℝ) ∧ ((q i ω).1 : ℝ) < 1)
    (hμ : HasFiniteLogEnvironmentMoment P (fun ω ↦ ((q 1 ω).1 : ℝ)) μ)
    (hH2 : Hypothesis2 P (fun ω ↦ ((q 1 ω).1 : ℝ)))
    (hlim : (μ : EReal) <
      liminf (fun t : ℝ ↦ ((t * logTailProb P (fun ω ↦ (q 1 ω).2) t : ℝ) : EReal)) atTop)
    {x : ℕ} (hx : k₀ ≤ x) :
    (catastropheKernel ν).IsTransient x := by
  rw [isTransient_catastropheKernel_iff_base hk₀ hν_pos hx,
    Kernel.isTransient_iff, Kernel.isRecurrent_iff_tsum_eq_top]
  have hsum_pow : Summable (fun n : ℕ ↦ (((catastropheKernel ν) ^ n) k₀).real {k₀}) :=
    summable_catastropheKernel_pow_real_singleton_aux rfl rfl k₀
      hq_meas hq_indep hq_law hβ_bounds hμ hH2 hlim
  have h_lt_top : (∑' n : ℕ, ((catastropheKernel ν) ^ n) k₀ {k₀}) ≤
      ENNReal.ofReal (∑' n : ℕ, (((catastropheKernel ν) ^ n) k₀).real {k₀}) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_pow]
    refine tsum_le_tsum fun n ↦ ?_
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_lt_top

end Papers.arxiv_2211_14193
