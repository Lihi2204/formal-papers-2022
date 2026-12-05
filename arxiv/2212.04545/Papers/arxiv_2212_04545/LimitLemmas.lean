module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F Rousse, M Carlsson, M Ogren, B Kalischer
   Wellander, "The role of super-spreaders in modeling of SARS-CoV-2", arXiv:2212.04545 (v1),
   https://arxiv.org/abs/2212.04545, DOI: https://doi.org/10.1016/j.idm.2022.10.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04545.Models
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Variance

/-!
# Convergence-in-Probability Lemmas and Cohort Independence for AB-Model 1

This module formalizes the general convergence-in-probability lemmas (`Lemma l2`, `Lemma l1`,
and `Lemma l3` of `Appendix A.4` in Rousse, Carlsson, Ögren, and Kalischer Wellander,
`arXiv:2212.04545v1`), the uniform approximation of `f_N(x) = min(⌊N x⌋ / N, 1)` by
`f(x) = min(x, 1)`, and the structural invariance (`abmState_apply_indep_own_x`) showing that
agent `k`'s compartment `z_{k,t}` at any day `t` is independent of agent `k`'s own offspring
capacity `X_k`.

All declarations are confined to `namespace Papers.arxiv_2212_04545`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2212_04545

@[expose] public section

/-! ### Convergence in Probability on Varying Probability Spaces -/

/-- Convergence in probability of a sequence of real-valued random variables `X N : Ω N → ℝ` on
potentially varying probability spaces `(Ω N, μ N)` to a deterministic constant `c : ℝ`
(`Appendix A.4`, lines 766–833). -/
def TendstoInProbConst {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) (X : ∀ N, Ω N → ℝ) (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ μ N {ω | δ ≤ |X N ω - c|}) atTop (𝓝 0)

/-- Equivalent formulation of `TendstoInProbConst` in terms of `ℙ(|X_N - c| < δ) → 1`. -/
theorem tendstoInProbConst_iff_lt {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    (X : ∀ N, Ω N → ℝ) (hX : ∀ N, Measurable (X N)) (c : ℝ) :
    TendstoInProbConst μ X c ↔
      ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ μ N {ω | |X N ω - c| < δ}) atTop (𝓝 1) := by
  have hconv : ∀ (f : ℕ → ℝ≥0∞), (∀ N, f N ≤ 1) →
      (Tendsto f atTop (𝓝 0) ↔ Tendsto (fun N ↦ 1 - f N) atTop (𝓝 1)) := by
    intro f hf1
    have hrew : ∀ N, 1 - f N = ENNReal.ofReal (1 - (f N).toReal) := by
      intro N
      have hne : f N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 N)
      rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hne]
    simp_rw [hrew]
    constructor
    · intro hf0
      have hreal : Tendsto (fun N ↦ 1 - (f N).toReal) atTop (𝓝 1) := by
        have h0 : Tendsto (fun N ↦ (f N).toReal) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf0
        simpa using tendsto_const_nhds.sub h0
      simpa using ENNReal.tendsto_ofReal hreal
    · intro hf1_lim
      have hreal : Tendsto (fun N ↦ 1 - (f N).toReal) atTop (𝓝 1) := by
        have h0 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hf1_lim
        refine h0.congr fun N ↦ ?_
        dsimp only [Function.comp_apply]
        have hle : (f N).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hf1 N)
        rw [ENNReal.toReal_ofReal (by linarith)]
      have hto0 : Tendsto (fun N ↦ (f N).toReal) atTop (𝓝 0) := by
        have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hreal
        simpa using hsub
      have hof := ENNReal.tendsto_ofReal hto0
      simp only [ENNReal.ofReal_zero] at hof
      refine hof.congr fun N ↦ ?_
      have hne : f N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 N)
      exact ENNReal.ofReal_toReal hne
  constructor
  · intro h δ hδ
    have hcomp : ∀ N, μ N {ω | |X N ω - c| < δ} = 1 - μ N {ω | δ ≤ |X N ω - c|} := by
      intro N
      have hm : MeasurableSet {ω | δ ≤ |X N ω - c|} :=
        measurableSet_le measurable_const ((hX N).sub measurable_const).norm
      have heq : {ω | |X N ω - c| < δ} = {ω | δ ≤ |X N ω - c|}ᶜ := by
        ext ω; simp [not_le]
      rw [heq, prob_compl_eq_one_sub hm]
    simp_rw [hcomp]
    exact (hconv _ (fun _ ↦ prob_le_one)).mp (h δ hδ)
  · intro h δ hδ
    have hcomp : ∀ N, μ N {ω | δ ≤ |X N ω - c|} = 1 - μ N {ω | |X N ω - c| < δ} := by
      intro N
      have hm : MeasurableSet {ω | |X N ω - c| < δ} :=
        measurableSet_lt ((hX N).sub measurable_const).norm measurable_const
      have heq : {ω | δ ≤ |X N ω - c|} = {ω | |X N ω - c| < δ}ᶜ := by
        ext ω; simp [not_lt]
      rw [heq, prob_compl_eq_one_sub hm]
    simp_rw [hcomp]
    have h1 : Tendsto (fun N ↦ 1 - (1 - μ N {ω | |X N ω - c| < δ})) atTop (𝓝 1) := by
      refine (h δ hδ).congr fun N ↦ ?_
      exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm
    exact (hconv (fun N ↦ 1 - μ N {ω | |X N ω - c| < δ}) (fun _ ↦ tsub_le_self)).mpr h1

/-- On a fixed probability space `(Ω, μ)`, `TendstoInProbConst (fun _ ↦ μ) X c` is equivalent to
Mathlib's `TendstoInMeasure μ X atTop (fun _ ↦ c)`. -/
theorem tendstoInProbConst_constSpace_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (c : ℝ) :
    TendstoInProbConst (fun _ ↦ μ) X c ↔ TendstoInMeasure μ X atTop (fun _ ↦ c) := by
  constructor
  · intro h ε hε
    by_cases htop : ε = ⊤
    · subst htop
      have hempty : ∀ N, {ω | ⊤ ≤ edist (X N ω) c} = ∅ := by
        intro N; ext ω; simp [edist_dist]
      simp_rw [hempty]
      simp
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine (h ε.toReal hpos).congr fun N ↦ ?_
      congr 1; ext ω
      simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq]
      exact ⟨fun hle ↦ (ENNReal.ofReal_toReal htop).symm.trans_le
          ((ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mpr hle),
        fun hle ↦ (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp
          ((ENNReal.ofReal_toReal htop).trans_le hle)⟩
  · intro h ε hε
    refine (h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)).congr fun N ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)

/-- Convergence in probability to a constant is preserved under addition. -/
theorem tendstoInProbConst_add {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) {X Y : ∀ N, Ω N → ℝ} {a b : ℝ}
    (hX : TendstoInProbConst μ X a) (hY : TendstoInProbConst μ Y b) :
    TendstoInProbConst μ (fun N ω ↦ X N ω + Y N ω) (a + b) := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsum : Tendsto
      (fun N ↦ μ N {ω | δ / 2 ≤ |X N ω - a|} + μ N {ω | δ / 2 ≤ |Y N ω - b|})
      atTop (𝓝 0) := by
    simpa using (hX (δ / 2) hδ2).add (hY (δ / 2) hδ2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) (fun N ↦ ?_)
  have hsub : {ω | δ ≤ |X N ω + Y N ω - (a + b)|} ⊆
      {ω | δ / 2 ≤ |X N ω - a|} ∪ {ω | δ / 2 ≤ |Y N ω - b|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have htri : |X N ω + Y N ω - (a + b)| ≤ |X N ω - a| + |Y N ω - b| := by
      have : X N ω + Y N ω - (a + b) = (X N ω - a) + (Y N ω - b) := by ring
      rw [this]; exact abs_add_le _ _
    linarith [hnot.1, hnot.2]
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Convergence in probability to a constant is preserved under subtraction. -/
theorem tendstoInProbConst_sub {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) {X Y : ∀ N, Ω N → ℝ} {a b : ℝ}
    (hX : TendstoInProbConst μ X a) (hY : TendstoInProbConst μ Y b) :
    TendstoInProbConst μ (fun N ω ↦ X N ω - Y N ω) (a - b) := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsum : Tendsto
      (fun N ↦ μ N {ω | δ / 2 ≤ |X N ω - a|} + μ N {ω | δ / 2 ≤ |Y N ω - b|})
      atTop (𝓝 0) := by
    simpa using (hX (δ / 2) hδ2).add (hY (δ / 2) hδ2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) (fun N ↦ ?_)
  have hsub : {ω | δ ≤ |X N ω - Y N ω - (a - b)|} ⊆
      {ω | δ / 2 ≤ |X N ω - a|} ∪ {ω | δ / 2 ≤ |Y N ω - b|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have htri : |X N ω - Y N ω - (a - b)| ≤ |X N ω - a| + |Y N ω - b| := by
      have : X N ω - Y N ω - (a - b) = (X N ω - a) - (Y N ω - b) := by ring
      rw [this]; exact abs_sub _ _
    linarith [hnot.1, hnot.2]
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Convergence in probability to a constant is preserved under scalar multiplication. -/
theorem tendstoInProbConst_const_mul {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) (c : ℝ) {X : ∀ N, Ω N → ℝ} {a : ℝ}
    (hX : TendstoInProbConst μ X a) :
    TendstoInProbConst μ (fun N ω ↦ c * X N ω) (c * a) := by
  by_cases hc : c = 0
  · subst hc
    intro δ hδ
    have hempty : ∀ N, {ω | δ ≤ |(0 : ℝ) * X N ω - 0 * a|} = ∅ := by
      intro N; ext ω; simp [hδ.not_ge]
    simp_rw [hempty]
    simp
  · intro δ hδ
    have hcpos : 0 < |c| := abs_pos.mpr hc
    have hdiv : 0 < δ / |c| := div_pos hδ hcpos
    refine (hX (δ / |c|) hdiv).congr fun N ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, ← mul_sub, abs_mul, div_le_iff₀ hcpos, mul_comm]

/-! ### Lemma l2: Convergence of Expectations and Variances for Bounded Sequences -/

/-- `Lemma l2` (part 1, `Appendix A.4`, line 770): if `A_N, B_N` are uniformly bounded measurable
random variables on probability spaces `(Ω_N, μ_N)` converging in probability to `a` and `b`, and
`f : ℝ → ℝ → ℝ` is continuous, then `lim_{N → ∞} 𝔼[f(A_N, B_N)] = f(a, b)`. -/
theorem lemma_l2_expectation {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {A B : ∀ N, Ω N → ℝ} (hAm : ∀ N, Measurable (A N)) (hBm : ∀ N, Measurable (B N))
    {R : ℝ} (hbound : ∀ N ω, |A N ω| ≤ R ∧ |B N ω| ≤ R)
    {a b : ℝ} (hA : TendstoInProbConst μ A a) (hB : TendstoInProbConst μ B b)
    {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) :
    Tendsto (fun N ↦ ∫ ω, f (A N ω) (B N ω) ∂(μ N)) atTop (𝓝 (f a b)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R' : ℝ := max (max R 0) (max |a| |b|)
  have hR'0 : 0 ≤ R' := le_trans (le_max_right R 0) (le_max_left _ _)
  have hab_box : (a, b) ∈ Set.Icc (-R') R' ×ˢ Set.Icc (-R') R' := by
    refine ⟨abs_le.mp ?_, abs_le.mp ?_⟩
    · exact (le_max_left |a| |b|).trans (le_max_right _ _)
    · exact (le_max_right |a| |b|).trans (le_max_right _ _)
  have hcomp : IsCompact (Set.Icc (-R') R' ×ˢ Set.Icc (-R') R') :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  set M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bound : ∀ p ∈ Set.Icc (-R') R' ×ˢ Set.Icc (-R') R', |f p.1 p.2| ≤ M := by
    intro p hp
    have h0 := hM₀ p hp
    rw [Real.norm_eq_abs] at h0
    exact h0.trans (le_max_left M₀ 1)
  have hcont_ab : ContinuousAt f.uncurry (a, b) := hf.continuousAt
  rw [Metric.continuousAt_iff] at hcont_ab
  obtain ⟨δ, hδ, hδ_prop⟩ := hcont_ab (ε / 2) (half_pos hε)
  have hsmall : Tendsto
      (fun N ↦ 2 * M * ((μ N {ω | δ ≤ |A N ω - a|}).toReal +
        (μ N {ω | δ ≤ |B N ω - b|}).toReal))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N ↦ (μ N {ω | δ ≤ |A N ω - a|}).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hA δ hδ)
    have h2 : Tendsto (fun N ↦ (μ N {ω | δ ≤ |B N ω - b|}).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hB δ hδ)
    simpa using (h1.add h2).const_mul (2 * M)
  rw [Metric.tendsto_atTop] at hsmall
  obtain ⟨N₀, hN₀⟩ := hsmall (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN₀' := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₀'
  have hfab_le : |f a b| ≤ M := hM_bound (a, b) hab_box
  have hbox : ∀ ω, (A N ω, B N ω) ∈ Set.Icc (-R') R' ×ˢ Set.Icc (-R') R' := by
    intro ω
    refine ⟨abs_le.mp ?_, abs_le.mp ?_⟩
    · exact (hbound N ω).1.trans ((le_max_left R 0).trans (le_max_left _ _))
    · exact (hbound N ω).2.trans ((le_max_left R 0).trans (le_max_left _ _))
  have hf_meas : Measurable (fun ω ↦ f (A N ω) (B N ω)) :=
    hf.measurable.comp ((hAm N).prodMk (hBm N))
  have hf_int : Integrable (fun ω ↦ f (A N ω) (B N ω)) (μ N) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable M (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hM_bound _ (hbox ω)
  have hdiff_int : Integrable (fun ω ↦ f (A N ω) (B N ω) - f a b) (μ N) :=
    hf_int.sub (integrable_const _)
  let E_bad : Set (Ω N) := {ω | δ ≤ |A N ω - a|} ∪ {ω | δ ≤ |B N ω - b|}
  have hmA : MeasurableSet {ω | δ ≤ |A N ω - a|} :=
    measurableSet_le measurable_const ((hAm N).sub measurable_const).norm
  have hmB : MeasurableSet {ω | δ ≤ |B N ω - b|} :=
    measurableSet_le measurable_const ((hBm N).sub measurable_const).norm
  have hmBad : MeasurableSet E_bad := hmA.union hmB
  have hdom : ∀ ω, |f (A N ω) (B N ω) - f a b| ≤
      ε / 2 + E_bad.indicator (fun _ ↦ 2 * M) ω := by
    intro ω
    by_cases hω : ω ∈ E_bad
    · rw [Set.indicator_of_mem hω]
      have h1 := abs_sub_le (f (A N ω) (B N ω)) 0 (f a b)
      simp only [sub_zero, zero_sub, abs_neg] at h1
      have h2 := hM_bound _ (hbox ω)
      linarith
    · rw [Set.indicator_of_notMem hω]
      simp only [E_bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hω
      have hdist : dist (A N ω, B N ω) (a, b) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact hω
      have hlt := hδ_prop hdist
      rw [Real.dist_eq] at hlt
      dsimp only [Function.uncurry] at hlt
      linarith
  have hdom_int : Integrable (fun ω ↦ ε / 2 + E_bad.indicator (fun _ ↦ 2 * M) ω) (μ N) :=
    (integrable_const _).add ((integrable_const _).indicator hmBad)
  have habs_le :
      |∫ ω, f (A N ω) (B N ω) ∂(μ N) - f a b| ≤
        ∫ ω, (ε / 2 + E_bad.indicator (fun _ ↦ 2 * M) ω) ∂(μ N) := by
    have hsub_eq : ∫ ω, f (A N ω) (B N ω) ∂(μ N) - f a b =
        ∫ ω, (f (A N ω) (B N ω) - f a b) ∂(μ N) := by
      rw [integral_sub hf_int (integrable_const _), integral_const]
      simp [probReal_univ]
    rw [hsub_eq]
    calc
      |∫ ω, (f (A N ω) (B N ω) - f a b) ∂(μ N)|
        ≤ ∫ ω, |f (A N ω) (B N ω) - f a b| ∂(μ N) := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (ε / 2 + E_bad.indicator (fun _ ↦ 2 * M) ω) ∂(μ N) :=
          integral_mono hdiff_int.abs hdom_int hdom
  have hint_eval :
      ∫ ω, (ε / 2 + E_bad.indicator (fun _ ↦ 2 * M) ω) ∂(μ N) =
        ε / 2 + 2 * M * (μ N E_bad).toReal := by
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hmBad),
      integral_const, integral_indicator hmBad, integral_const]
    simp [Measure.real, mul_comm]
  have hbad_le : (μ N E_bad).toReal ≤
      (μ N {ω | δ ≤ |A N ω - a|}).toReal + (μ N {ω | δ ≤ |B N ω - b|}).toReal := by
    have h1 : μ N E_bad ≤ μ N {ω | δ ≤ |A N ω - a|} + μ N {ω | δ ≤ |B N ω - b|} :=
      measure_union_le _ _
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  rw [Real.dist_eq]
  nlinarith

/-- `Lemma l2` (part 2, `Appendix A.4`, line 772): under the hypotheses of `lemma_l2_expectation`,
`lim_{N → ∞} Var(f(A_N, B_N)) = 0`. -/
theorem lemma_l2_variance {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {A B : ∀ N, Ω N → ℝ} (hAm : ∀ N, Measurable (A N)) (hBm : ∀ N, Measurable (B N))
    {R : ℝ} (hbound : ∀ N ω, |A N ω| ≤ R ∧ |B N ω| ≤ R)
    {a b : ℝ} (hA : TendstoInProbConst μ A a) (hB : TendstoInProbConst μ B b)
    {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) :
    Tendsto (fun N ↦ ProbabilityTheory.variance (fun ω ↦ f (A N ω) (B N ω)) (μ N)) atTop (𝓝 0) := by
  have h1 := lemma_l2_expectation μ hAm hBm hbound hA hB hf
  have hf2 : Continuous (fun x y ↦ (f x y) ^ 2).uncurry :=
    (hf.pow 2)
  have h2 := lemma_l2_expectation μ hAm hBm hbound hA hB hf2
  set R' : ℝ := max (max R 0) (max |a| |b|)
  have hcomp : IsCompact (Set.Icc (-R') R' ×ˢ Set.Icc (-R') R') :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  set M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hvar_eq : ∀ N,
      ProbabilityTheory.variance (fun ω ↦ f (A N ω) (B N ω)) (μ N) =
        (∫ ω, (f (A N ω) (B N ω)) ^ 2 ∂(μ N)) - (∫ ω, f (A N ω) (B N ω) ∂(μ N)) ^ 2 := by
    intro N
    have hmeas : Measurable (fun ω ↦ f (A N ω) (B N ω)) :=
      hf.measurable.comp ((hAm N).prodMk (hBm N))
    have hmem : MemLp (fun ω ↦ f (A N ω) (B N ω)) 2 (μ N) := by
      refine MemLp.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have hbox : (A N ω, B N ω) ∈ Set.Icc (-R') R' ×ˢ Set.Icc (-R') R' := by
        refine ⟨abs_le.mp ?_, abs_le.mp ?_⟩
        · exact (hbound N ω).1.trans ((le_max_left R 0).trans (le_max_left _ _))
        · exact (hbound N ω).2.trans ((le_max_left R 0).trans (le_max_left _ _))
      have h0 := hM₀ _ hbox
      rw [Real.norm_eq_abs] at h0
      exact h0.trans (le_max_left M₀ 1)
    exact variance_eq_sub hmem
  simp_rw [hvar_eq]
  simpa using h2.sub (h1.pow 2)

/-! ### Lemma l1: Characterization of Convergence in Probability via Mean and Variance -/

/-- Sufficient condition in `Lemma l1` (`Appendix A.4`, lines 795–798 and line 818): even without
uniform boundedness, if `A_N ∈ L²(μ_N)` satisfies `𝔼[A_N] → a` and `Var(A_N) → 0`, then `A_N`
converges in probability to `a` by Chebyshev's inequality. -/
theorem tendstoInProbConst_of_tendsto_expectation_variance {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {A : ∀ N, Ω N → ℝ} (hmem : ∀ N, MemLp (A N) 2 (μ N)) {a : ℝ}
    (hmean : Tendsto (fun N ↦ ∫ ω, A N ω ∂(μ N)) atTop (𝓝 a))
    (hvar : Tendsto (fun N ↦ ProbabilityTheory.variance (A N) (μ N)) atTop (𝓝 0)) :
    TendstoInProbConst μ A a := by
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hcheb_lim : Tendsto
      (fun N ↦ ENNReal.ofReal (ProbabilityTheory.variance (A N) (μ N) / (δ / 2) ^ 2))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun N ↦ ProbabilityTheory.variance (A N) (μ N) / (δ / 2) ^ 2)
        atTop (𝓝 0) := by
      simpa using hvar.div_const ((δ / 2) ^ 2)
    simpa using ENNReal.tendsto_ofReal h0
  have hev : ∀ᶠ N in atTop, |∫ ω, A N ω ∂(μ N) - a| < δ / 2 := by
    rw [Metric.tendsto_atTop] at hmean
    obtain ⟨N₀, hN₀⟩ := hmean (δ / 2) hδ2
    exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcheb_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hev] with N hmeanN
  have hsub : {ω | δ ≤ |A N ω - a|} ⊆ {ω | δ / 2 ≤ |A N ω - ∫ ω', A N ω' ∂(μ N)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri : |A N ω - a| ≤ |A N ω - ∫ ω', A N ω' ∂(μ N)| + |∫ ω', A N ω' ∂(μ N) - a| := by
      have : A N ω - a = (A N ω - ∫ ω', A N ω' ∂(μ N)) + (∫ ω', A N ω' ∂(μ N) - a) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  exact (measure_mono hsub).trans (meas_ge_le_variance_div_sq (hmem N) hδ2)

/-- `Lemma l1` (`Appendix A.4`, line 793): for uniformly bounded measurable random variables `A_N`,
convergence in probability to `a` is equivalent to `lim 𝔼[A_N] = a` and `lim Var(A_N) = 0`. -/
theorem lemma_l1_iff {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {A : ∀ N, Ω N → ℝ} (hAm : ∀ N, Measurable (A N))
    {R : ℝ} (hbound : ∀ N ω, |A N ω| ≤ R) (a : ℝ) :
    TendstoInProbConst μ A a ↔
      Tendsto (fun N ↦ ∫ ω, A N ω ∂(μ N)) atTop (𝓝 a) ∧
      Tendsto (fun N ↦ ProbabilityTheory.variance (A N) (μ N)) atTop (𝓝 0) := by
  constructor
  · intro hA
    refine ⟨?_, ?_⟩
    · simpa using lemma_l2_expectation μ hAm hAm
        (fun N ω ↦ ⟨hbound N ω, hbound N ω⟩) hA hA (f := fun x _ ↦ x) continuous_fst
    · simpa using lemma_l2_variance μ hAm hAm
        (fun N ω ↦ ⟨hbound N ω, hbound N ω⟩) hA hA (f := fun x _ ↦ x) continuous_fst
  · rintro ⟨hmean, hvar⟩
    have hmem : ∀ N, MemLp (A N) 2 (μ N) := fun N ↦
      MemLp.of_bound (hAm N).aestronglyMeasurable (max R 0)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact (hbound N ω).trans (le_max_left R 0))
    exact tendstoInProbConst_of_tendsto_expectation_variance μ hmem hmean hvar

/-! ### Lemma l3: Uniformly Convergent Functions Applied to Convergent Random Variables -/

/-- `Lemma l3` (part 1, `Appendix A.4`, line 830): if `A_N` converges in probability to `a`,
`f_N : ℝ → ℝ` are uniformly bounded measurable functions converging uniformly to `f`, and `f`
is continuous at `a`, then `lim_{N → ∞} 𝔼[f_N(A_N)] = f(a)`. -/
theorem lemma_l3_expectation {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {A : ∀ N, Ω N → ℝ} (hAm : ∀ N, Measurable (A N))
    {a : ℝ} (hA : TendstoInProbConst μ A a)
    {fSeq : ℕ → ℝ → ℝ} (hfSeq_meas : ∀ N, Measurable (fSeq N))
    {M : ℝ} (hfSeq_bound : ∀ N x, |fSeq N x| ≤ M)
    {f : ℝ → ℝ} (hf_unif : TendstoUniformly fSeq f atTop) (hf_cont : ContinuousAt f a) :
    Tendsto (fun N ↦ ∫ ω, fSeq N (A N ω) ∂(μ N)) atTop (𝓝 (f a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  rw [Metric.continuousAt_iff] at hf_cont
  obtain ⟨δ, hδ, hδ_prop⟩ := hf_cont (ε / 3) hε3
  have hfa_le : |f a| ≤ M := by
    have hlim : Tendsto (fun N ↦ fSeq N a) atTop (𝓝 (f a)) :=
      TendstoUniformly.tendsto_at hf_unif a
    exact le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hlim) (fun N ↦ hfSeq_bound N a)
  set M' : ℝ := max M 1
  have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hunif_ev : ∀ᶠ N in atTop, ∀ x : ℝ, |fSeq N x - f x| < ε / 3 := by
    rw [Metric.tendstoUniformly_iff] at hf_unif
    filter_upwards [hf_unif (ε / 3) hε3] with N hN x
    simpa [Real.dist_eq, abs_sub_comm] using hN x
  have hprob_ev : ∀ᶠ N in atTop, 2 * M' * (μ N {ω | δ ≤ |A N ω - a|}).toReal < ε / 3 := by
    have hlim : Tendsto (fun N ↦ 2 * M' * (μ N {ω | δ ≤ |A N ω - a|}).toReal) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N ↦ (μ N {ω | δ ≤ |A N ω - a|}).toReal) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hA δ hδ)
      simpa using h0.const_mul (2 * M')
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N₀, hN₀⟩ := hlim (ε / 3) hε3
    exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      have h1 := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif_ev.and hprob_ev)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hunifN, hprobN⟩ := hN₀ N hN
  let E_bad : Set (Ω N) := {ω | δ ≤ |A N ω - a|}
  have hmBad : MeasurableSet E_bad :=
    measurableSet_le measurable_const ((hAm N).sub measurable_const).norm
  have hf_int : Integrable (fun ω ↦ fSeq N (A N ω)) (μ N) := by
    refine Integrable.of_bound ((hfSeq_meas N).comp (hAm N)).aestronglyMeasurable M'
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hfSeq_bound N _).trans (le_max_left M 1)
  have hdiff_int : Integrable (fun ω ↦ fSeq N (A N ω) - f a) (μ N) :=
    hf_int.sub (integrable_const _)
  have hdom : ∀ ω, |fSeq N (A N ω) - f a| ≤
      2 * (ε / 3) + E_bad.indicator (fun _ ↦ 2 * M') ω := by
    intro ω
    by_cases hω : ω ∈ E_bad
    · rw [Set.indicator_of_mem hω]
      have h1 := abs_sub_le (fSeq N (A N ω)) 0 (f a)
      simp only [sub_zero, zero_sub, abs_neg] at h1
      have h2 : |fSeq N (A N ω)| ≤ M' := (hfSeq_bound N _).trans (le_max_left M 1)
      have h3 : |f a| ≤ M' := hfa_le.trans (le_max_left M 1)
      linarith
    · rw [Set.indicator_of_notMem hω]
      simp only [E_bad, Set.mem_ofPred_eq, not_le] at hω
      have h1 := hunifN (A N ω)
      have h2 : |f (A N ω) - f a| < ε / 3 := by
        have hd : dist (A N ω) a < δ := by rwa [Real.dist_eq]
        simpa [Real.dist_eq] using hδ_prop hd
      have htri := abs_sub_le (fSeq N (A N ω)) (f (A N ω)) (f a)
      linarith
  have hdom_int : Integrable (fun ω ↦ 2 * (ε / 3) + E_bad.indicator (fun _ ↦ 2 * M') ω) (μ N) :=
    (integrable_const _).add ((integrable_const _).indicator hmBad)
  have habs_le :
      |∫ ω, fSeq N (A N ω) ∂(μ N) - f a| ≤
        ∫ ω, (2 * (ε / 3) + E_bad.indicator (fun _ ↦ 2 * M') ω) ∂(μ N) := by
    have hsub_eq : ∫ ω, fSeq N (A N ω) ∂(μ N) - f a =
        ∫ ω, (fSeq N (A N ω) - f a) ∂(μ N) := by
      rw [integral_sub hf_int (integrable_const _), integral_const]
      simp [probReal_univ]
    rw [hsub_eq]
    calc
      |∫ ω, (fSeq N (A N ω) - f a) ∂(μ N)|
        ≤ ∫ ω, |fSeq N (A N ω) - f a| ∂(μ N) := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (2 * (ε / 3) + E_bad.indicator (fun _ ↦ 2 * M') ω) ∂(μ N) :=
          integral_mono hdiff_int.abs hdom_int hdom
  have hint_eval :
      ∫ ω, (2 * (ε / 3) + E_bad.indicator (fun _ ↦ 2 * M') ω) ∂(μ N) =
        2 * (ε / 3) + 2 * M' * (μ N E_bad).toReal := by
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hmBad),
      integral_const, integral_indicator hmBad, integral_const]
    simp [Measure.real, mul_comm]
  rw [Real.dist_eq]
  linarith

/-- `Lemma l3` (full statement, `Appendix A.4`, lines 823–832): under the hypotheses of
`lemma_l3_expectation`, `Var(f_N(A_N)) → 0` and `f_N(A_N)` converges in probability to `f(a)`. -/
theorem lemma_l3 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {A : ∀ N, Ω N → ℝ} (hAm : ∀ N, Measurable (A N))
    {a : ℝ} (hA : TendstoInProbConst μ A a)
    {fSeq : ℕ → ℝ → ℝ} (hfSeq_meas : ∀ N, Measurable (fSeq N))
    {M : ℝ} (hfSeq_bound : ∀ N x, |fSeq N x| ≤ M)
    {f : ℝ → ℝ} (hf_unif : TendstoUniformly fSeq f atTop) (hf_cont : ContinuousAt f a) :
    TendstoInProbConst μ (fun N ω ↦ fSeq N (A N ω)) (f a) := by
  have h1 := lemma_l3_expectation μ hAm hA hfSeq_meas hfSeq_bound hf_unif hf_cont
  set M' : ℝ := max M 0
  have hfx_all : ∀ x : ℝ, |f x| ≤ M' := by
    intro x
    have hlim : Tendsto (fun k ↦ fSeq k x) atTop (𝓝 (f x)) :=
      TendstoUniformly.tendsto_at hf_unif x
    exact le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hlim)
      (fun k ↦ (hfSeq_bound k x).trans (le_max_left M 0))
  have hfSeq2_unif : TendstoUniformly (fun N x ↦ (fSeq N x) ^ 2) (fun x ↦ (f x) ^ 2) atTop := by
    rw [Metric.tendstoUniformly_iff] at hf_unif ⊢
    intro ε hε
    have hdenom : 0 < 2 * M' + 1 := by positivity
    filter_upwards [hf_unif (ε / (2 * M' + 1)) (div_pos hε hdenom)] with N hN x
    have hfx : |f x| ≤ M' := hfx_all x
    have hdiff : |fSeq N x - f x| < ε / (2 * M' + 1) := by
      simpa [Real.dist_eq, abs_sub_comm] using hN x
    have hsum : |fSeq N x + f x| ≤ 2 * M' + 1 := by
      have h1 := abs_add_le (fSeq N x) (f x)
      have h2 := (hfSeq_bound N x).trans (le_max_left M 0)
      linarith
    rw [Real.dist_eq, abs_sub_comm]
    have hsq : |(fSeq N x) ^ 2 - (f x) ^ 2| = |fSeq N x - f x| * |fSeq N x + f x| := by
      have : (fSeq N x) ^ 2 - (f x) ^ 2 = (fSeq N x - f x) * (fSeq N x + f x) := by ring
      rw [this, abs_mul]
    rw [hsq]
    calc
      |fSeq N x - f x| * |fSeq N x + f x|
        ≤ |fSeq N x - f x| * (2 * M' + 1) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ < (ε / (2 * M' + 1)) * (2 * M' + 1) :=
          mul_lt_mul_of_pos_right hdiff hdenom
      _ = ε := div_mul_cancel₀ ε hdenom.ne'
  have h2 := lemma_l3_expectation μ hAm hA
    (fSeq := fun N x ↦ (fSeq N x) ^ 2)
    (fun N ↦ (hfSeq_meas N).pow_const 2)
    (fun N x ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hfSeq_bound N x).trans (le_max_left M 0)) 2)
    hfSeq2_unif (hf_cont.pow 2)
  have hvar : Tendsto
      (fun N ↦ ProbabilityTheory.variance (fun ω ↦ fSeq N (A N ω)) (μ N)) atTop (𝓝 0) := by
    have heq : ∀ N,
        ProbabilityTheory.variance (fun ω ↦ fSeq N (A N ω)) (μ N) =
          (∫ ω, (fSeq N (A N ω)) ^ 2 ∂(μ N)) - (∫ ω, fSeq N (A N ω) ∂(μ N)) ^ 2 := by
      intro N
      refine variance_eq_sub ?_
      refine MemLp.of_bound ((hfSeq_meas N).comp (hAm N)).aestronglyMeasurable M'
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (hfSeq_bound N _).trans (le_max_left M 0)
    simp_rw [heq]
    simpa using h2.sub (h1.pow 2)
  exact (lemma_l1_iff μ (fun N ↦ (hfSeq_meas N).comp (hAm N))
    (fun N ω ↦ (hfSeq_bound N _).trans (le_max_left M 0)) (f a)).mpr ⟨h1, hvar⟩

/-! ### Truncation Function `f_N(x) = min(⌊N x⌋ / N, 1)` (Appendix A.4, line 761) -/

/-- Discretized truncation function `f_N(x) = min(⌊N x⌋ / N, 1)` (`Appendix A.4`, line 761). -/
noncomputable def truncFloorFrac (N : ℕ) (x : ℝ) : ℝ :=
  min ((⌊(N : ℝ) * x⌋ : ℝ) / (N : ℝ)) 1

lemma truncFloorFrac_def (N : ℕ) (x : ℝ) :
    truncFloorFrac N x = min ((⌊(N : ℝ) * x⌋ : ℝ) / (N : ℝ)) 1 := rfl

/-- Limiting truncation function `f(x) = min(x, 1)` (`Appendix A.4`, line 761). -/
def truncLimit (x : ℝ) : ℝ :=
  min x 1

lemma truncLimit_def (x : ℝ) : truncLimit x = min x 1 := rfl

/-- Uniform `1 / N` error bound `|f_N(x) - f(x)| ≤ 1 / N` for `N ≥ 1`. -/
theorem truncFloorFrac_dist_le {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |truncFloorFrac N x - truncLimit x| ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hfl_le : (⌊(N : ℝ) * x⌋ : ℝ) / (N : ℝ) ≤ x := by
    rw [div_le_iff₀ hNpos]
    exact (Int.floor_le ((N : ℝ) * x)).trans_eq (mul_comm _ _)
  have hfl_gt : x - 1 / (N : ℝ) ≤ (⌊(N : ℝ) * x⌋ : ℝ) / (N : ℝ) := by
    have h1 : (N : ℝ) * x - 1 < (⌊(N : ℝ) * x⌋ : ℝ) := Int.sub_one_lt_floor _
    rw [le_div_iff₀ hNpos]
    calc
      (x - 1 / (N : ℝ)) * (N : ℝ) = (N : ℝ) * x - 1 := by field_simp [hNpos.ne']
      _ ≤ (⌊(N : ℝ) * x⌋ : ℝ) := h1.le
  unfold truncFloorFrac truncLimit
  rw [abs_le]
  cases le_total ((⌊(N : ℝ) * x⌋ : ℝ) / (N : ℝ)) 1 with
  | inl h1 =>
    rw [min_eq_left h1]
    cases le_total x 1 with
    | inl hx1 =>
      rw [min_eq_left hx1]
      exact ⟨by linarith, by linarith [div_pos zero_lt_one hNpos]⟩
    | inr hx1 =>
      rw [min_eq_right hx1]
      exact ⟨by linarith, by linarith [div_pos zero_lt_one hNpos]⟩
  | inr h1 =>
    rw [min_eq_right h1]
    have hx1 : 1 ≤ x := le_trans h1 hfl_le
    rw [min_eq_right hx1]
    exact ⟨by linarith [div_pos zero_lt_one hNpos], by linarith [div_pos zero_lt_one hNpos]⟩

/-- `f_N(x) = min(⌊N x⌋ / N, 1)` converges uniformly on `ℝ` to `f(x) = min(x, 1)` as `N → ∞`. -/
theorem truncFloorFrac_tendstoUniformly :
    TendstoUniformly truncFloorFrac truncLimit atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN x ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNgt : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast (le_max_left N₀ 1).trans hN)
  have hinv : 1 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hNgt
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  exact (truncFloorFrac_dist_le hN1 x).trans_lt hinv

/-- For `N ≥ 1` and `x ≥ 0`, `0 ≤ truncFloorFrac N x ≤ 1`. -/
theorem truncFloorFrac_nonneg_le_one {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ truncFloorFrac N x ∧ truncFloorFrac N x ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold truncFloorFrac
  refine ⟨le_min ?_ zero_le_one, min_le_right _ _⟩
  apply div_nonneg _ hNpos.le
  have hfl : (0 : ℤ) ≤ ⌊(N : ℝ) * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hNpos.le hx)
  exact_mod_cast hfl

/-! ### Structural Cohort-Entry Invariance of Agent State -/

/-- Compartment `abmState N γ ε x steps t k` of agent `k` at any day `t` does not depend on
agent `k`'s own offspring capacity `x k` (when all other agents' capacities `x m` for `m ≠ k`
are held fixed).

Proof: `x k` enters the Markov update `abmStep` only through `nContactsStep`, and only on days
when `z_{k,r} = I`. Once `z_{k,r} ∈ {I, R}`, `z_{k,t}` for `t ≥ r` evolves solely via the
individual recovery coin flips `(steps ·).2.2 k` and never depends on `nContactsStep`. -/
theorem abmState_apply_indep_own_x {N : ℕ} {γ ε : ℝ} {x x' : Fin N → ℕ} {k : Fin N}
    (hagree : ∀ m : Fin N, m ≠ k → x' m = x m) (steps : ℕ → StepData N) (t : ℕ) :
    abmState N γ ε x' steps t k = abmState N γ ε x steps t k := by
  suffices h :
      abmState N γ ε x' steps t k = abmState N γ ε x steps t k ∧
      (abmState N γ ε x steps t k ≠ .I ∧ abmState N γ ε x steps t k ≠ .R →
        ∀ m : Fin N, abmState N γ ε x' steps t m = abmState N γ ε x steps t m) from h.1
  induction t with
  | zero =>
    refine ⟨rfl, fun _ _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨ih_k, ih_all⟩ := ih
    set z := abmState N γ ε x steps t
    set z' := abmState N γ ε x' steps t
    by_cases hkIR : z k = .I ∨ z k = .R
    · have hk_same : abmStep N γ x' (steps t) z' k = abmStep N γ x (steps t) z k := by
        rw [abmStep_apply, abmStep_apply]
        rcases hkIR with hkI | hkR
        · have hkI' : z' k = .I := ih_k.trans hkI
          simp [hkI, hkI']
        · have hkR' : z' k = .R := ih_k.trans hkR
          simp [hkR, hkR']
      have hk_not_SE :
          ¬ (abmStep N γ x (steps t) z k ≠ .I ∧ abmStep N γ x (steps t) z k ≠ .R) := by
        rw [abmStep_apply]
        rcases hkIR with hkI | hkR
        · simp only [hkI]
          by_cases hcoin : (steps t).2.2 k <;> simp [hcoin]
        · simp [hkR]
      exact ⟨hk_same, fun hnot ↦ absurd hnot hk_not_SE⟩
    · push Not at hkIR
      have hall_t : ∀ m : Fin N, z' m = z m := ih_all hkIR
      have hnt : nContactsStep N γ x' z' = nContactsStep N γ x z := by
        rw [nContactsStep_def, nContactsStep_def]
        congr 4
        apply Finset.sum_congr rfl
        intro m _
        rw [hall_t m]
        by_cases hm : m = k
        · subst hm; simp [hkIR.1]
        · rw [hagree m hm]
      have hall_succ :
          ∀ m : Fin N, abmStep N γ x' (steps t) z' m = abmStep N γ x (steps t) z m := by
        intro m
        rw [abmStep_apply, abmStep_apply, hnt, hall_t m]
      exact ⟨hall_succ k, fun _ m ↦ hall_succ m⟩

end

end Papers.arxiv_2212_04545
