module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Chaining

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Truncated Sub-Gaussian Chaining with Lipschitz Remainder

This module proves the truncated Dudley-type chaining inequality for separable, Lipschitz
sub-Gaussian increment processes on totally bounded pseudometric spaces, together with its
specialization to normalized empirical Rademacher processes and a sharpness witness showing
that centering is necessary for the uncentered supremum form, under standard Lean axioms.

## Main declarations

- `integrableOn_dudleyIntegrand_Ioi_of_totallyBounded`: integrability of
  $u \mapsto \sqrt{\log N(u, \mathcal{F}, d)}$ on $(\varepsilon, \infty)$ for $\varepsilon > 0$
  whenever $\mathcal{F}$ is totally bounded.
- `forall_integrable_and_integral_eq_zero`: integrability and vanishing expectation of every
  coordinate of a sub-Gaussian increment process with one integrable zero-mean coordinate.
- `lemma3_subgaussian_chaining_sub_pos`, `lemma3_subgaussian_chaining_sub`: truncated chaining
  bound for $\mathbb{E}[\sup_{t \in S} (X_t - X_{t_0})]$ for $\varepsilon > 0$ and
  $\varepsilon \ge 0$.
- `lemma3_subgaussian_chaining_pos`, `lemma3_subgaussian_chaining`,
  `lemma3_subgaussian_chaining_of_mgf`: centered truncated chaining bounds for
  $\mathbb{E}[\sup_{t \in S} X_t]$ via `IsSubgaussianIncrementProcess` and via the explicit
  increment MGF condition.
- `lemma3_rademacher_empirical_bound`: application to the normalized empirical Rademacher
  process on `EmpiricalL2`.
- `not_lemma3_without_centering`: counterexample witness on `ℝ` with `Icc 0 1`, `rademacherMeasure`,
  and `X t ω = 5 + t * ω`, demonstrating that centering is indispensable for the uncentered
  supremum inequality.

## Source correspondence

Corresponds to `Med-Mean-arXiv.tex`:
- Appendix A.1: `lemma3_subgaussian_chaining_sub`,
  `lemma3_subgaussian_chaining_sub_pos`, `lemma3_subgaussian_chaining`,
  `lemma3_subgaussian_chaining_pos`, `lemma3_subgaussian_chaining_of_mgf`,
  `not_lemma3_without_centering`.
- Section 3: `lemma3_rademacher_empirical_bound`.

## Formalization Notes

The uncentered inequality $\mathbb{E}[\sup_{t \in S} X_t] \le 2\varepsilon \mathbb{E}[L] +
12 \int_\varepsilon^\infty \sqrt{\log N(u, \mathcal{F}, d)}\,\mathrm{d}u$ requires a centering
assumption (such as $\mathbb{E}[X_{t_0}] = 0$ for some $t_0 \in S$), as witnessed on `ℝ` with
$S = \mathcal{F} =$ `Icc 0 1`, `rademacherMeasure`, and `X t ω = 5 + t * ω` in
`not_lemma3_without_centering`; the difference form $\sup_{t \in S} (X_t - X_{t_0})$ holds
without centering.
-/

public section

namespace Papers.arxiv_2211_17155

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Covering-Number Tail Integrability on Totally Bounded Sets -/

section DudleyIntegrability

variable {T : Type*} [PseudoMetricSpace T]

private lemma coveringNumber_ne_top_of_totallyBounded {ℱ : Set T} (hℱ_tb : TotallyBounded ℱ)
    {r : ℝ≥0} (hr : 0 < r) : Metric.coveringNumber r ℱ ≠ ⊤ := by
  have hr2 : (0 : ℝ≥0) < r / 2 := half_pos hr
  obtain ⟨C, hC_fin, hC_cov⟩ :=
    Metric.totallyBounded_iff.mp hℱ_tb ((r / 2 : ℝ≥0) : ℝ) (NNReal.coe_pos.mpr hr2)
  have hiscov : Metric.IsCover (r / 2) ℱ C := by
    intro x hx
    obtain ⟨c, hc, hball⟩ := Set.mem_iUnion₂.mp (hC_cov hx)
    refine ⟨c, hc, ?_⟩
    simp only [Set.mem_ofPred_eq, edist_dist]
    exact (ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hball).le).trans_eq
      ENNReal.ofReal_coe_nnreal
  have hcov_le : Metric.coveringNumber r ℱ ≤ C.encard := by
    rw [show r = 2 * (r / 2) by ring]
    exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber (r / 2) ℱ).trans
      hiscov.externalCoveringNumber_le_encard
  exact (hcov_le.trans_lt (Set.encard_lt_top_iff.mpr hC_fin)).ne

private lemma exists_nonneg_diam_bound_of_totallyBounded {ℱ : Set T} (hℱ_tb : TotallyBounded ℱ) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ s ∈ ℱ, ∀ t ∈ ℱ, dist s t ≤ D₀ := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hℱ_tb.isBounded
  exact ⟨max C 0, le_max_right C 0, fun s hs t ht ↦ (hC hs ht).trans (le_max_left C 0)⟩

private lemma monotone_sqrt_log_nat : Monotone (fun n : ℕ ↦ √(Real.log (n : ℝ))) := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Real.sqrt_nonneg]
  · exact Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn))

private lemma antitoneOn_dudleyIntegrand_Ici {ℱ : Set T} (hℱ_tb : TotallyBounded ℱ)
    {ε : ℝ} (hε : 0 < ε) :
    AntitoneOn
      (fun u : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)))
      (Set.Ici ε) := by
  intro u hu v hv huv
  refine monotone_sqrt_log_nat (ENat.toNat_le_toNat
    (Metric.coveringNumber_anti (Real.toNNReal_mono huv))
    (coveringNumber_ne_top_of_totallyBounded hℱ_tb ?_))
  exact Real.toNNReal_pos.mpr (lt_of_lt_of_le hε hu)

private lemma dudleyIntegrand_eq_zero_of_diam_le {ℱ : Set T} {D₀ u : ℝ}
    (hdiam : ∀ s ∈ ℱ, ∀ t ∈ ℱ, dist s t ≤ D₀) (hu : D₀ ≤ u) :
    √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)) = 0 := by
  have hediam : Metric.ediam ℱ ≤ (Real.toNNReal u : ℝ≥0∞) := by
    have hof : ENNReal.ofReal u = (Real.toNNReal u : ℝ≥0∞) := rfl
    rw [← hof]
    exact Metric.ediam_le_of_forall_dist_le fun s hs t ht ↦ (hdiam s hs t ht).trans hu
  have hcov_le : Metric.coveringNumber (Real.toNNReal u) ℱ ≤ 1 :=
    Metric.coveringNumber_le_one_of_ediam_le hediam
  have hnat_le : (Metric.coveringNumber (Real.toNNReal u) ℱ).toNat ≤ 1 :=
    ENat.toNat_le_of_le_natCast (by simpa using hcov_le)
  have hcases : (Metric.coveringNumber (Real.toNNReal u) ℱ).toNat = 0 ∨
      (Metric.coveringNumber (Real.toNNReal u) ℱ).toNat = 1 := by omega
  rcases hcases with h | h <;> simp [h]

/-- For a totally bounded set $\mathcal{F}$ and any $\varepsilon > 0$, the Dudley metric entropy
integrand $u \mapsto \sqrt{\log N(u, \mathcal{F}, d)}$ is integrable on
$(\varepsilon, \infty)$. -/
theorem integrableOn_dudleyIntegrand_Ioi_of_totallyBounded
    {ℱ : Set T} (hℱ_tb : TotallyBounded ℱ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn
      (fun u : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)))
      (Set.Ioi ε) := by
  let g : ℝ → ℝ :=
    fun u ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ))
  let g' : ℝ → ℝ := fun u ↦ g (max u ε)
  have hg'_anti : Antitone g' := fun u v huv ↦
    antitoneOn_dudleyIntegrand_Ici hℱ_tb hε (le_max_right u ε) (le_max_right v ε)
      (max_le_max_right ε huv)
  obtain ⟨D₀, _, hdiam⟩ := exists_nonneg_diam_bound_of_totallyBounded hℱ_tb
  let M : ℝ := max ε D₀
  have hIoc : IntegrableOn g' (Set.Ioc ε M) := by
    refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      hg'_anti.measurable.aestronglyMeasurable (M := g' ε) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun u hu ↦
      (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le (hg'_anti hu.1.le)
  have hIoi : IntegrableOn g' (Set.Ioi M) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioi M)).congr_fun (fun u hu ↦ ?_)
      measurableSet_Ioi
    have hD₀_le : D₀ ≤ max u ε := (le_max_right ε D₀).trans (hu.out.le.trans (le_max_left u ε))
    exact (dudleyIntegrand_eq_zero_of_diam_le hdiam hD₀_le).symm
  have hunion : IntegrableOn g' (Set.Ioi ε) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left ε D₀)]
    exact hIoc.union hIoi
  refine hunion.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  simp only [g', g, max_eq_left hu.out.le]

end DudleyIntegrability

/-! ### Truncated Sub-Gaussian Chaining with Lipschitz Remainder -/

section SubgaussianChaining

variable {T Ω : Type*} [PseudoMetricSpace T] [MeasurableSpace Ω] {μ : Measure Ω}

/-- If a sub-Gaussian increment process has an integrable zero-mean coordinate $X_{t_0}$, then
every coordinate $X_t$ is integrable with zero expectation. -/
theorem forall_integrable_and_integral_eq_zero [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} {σ : ℝ≥0} (hX : IsSubgaussianIncrementProcess X σ μ)
    {t₀ : T} (hInt_t₀ : Integrable (X t₀) μ) (hmean_t₀ : ∫ ω, X t₀ ω ∂μ = 0) (t : T) :
    Integrable (X t) μ ∧ ∫ ω, X t ω ∂μ = 0 := by
  have hsub : Integrable (fun ω ↦ X t ω - X t₀ ω) μ := hX.integrable_sub t t₀
  have hXt : Integrable (X t) μ :=
    (hsub.add hInt_t₀).congr (Eventually.of_forall fun ω ↦ sub_add_cancel (X t ω) (X t₀ ω))
  refine ⟨hXt, ?_⟩
  have heq : X t = fun ω ↦ (X t ω - X t₀ ω) + X t₀ ω := funext fun ω ↦ (sub_add_cancel _ _).symm
  rw [heq, integral_add hsub hInt_t₀, hX.integral_sub_eq_zero t t₀, hmean_t₀, add_zero]

private lemma ae_lipschitz_on_of_countable_dense {X : T → Ω → ℝ} {ℱ ℱ' : Set T}
    (hℱ'_sub : ℱ' ⊆ ℱ) (hℱ'_count : ℱ'.Countable) (hℱ'_dense : ℱ ⊆ closure ℱ')
    (h_lim : ∀ᵐ ω ∂μ, ∀ t ∈ ℱ, Tendsto (fun s : T ↦ X s ω) (𝓝[ℱ'] t) (𝓝 (X t ω)))
    {L : Ω → ℝ} (hL_nn : 0 ≤ᵐ[μ] L)
    (h_lip : ∀ s ∈ ℱ, ∀ t ∈ ℱ, ∀ᵐ ω ∂μ, |X s ω - X t ω| ≤ L ω * dist s t) :
    ∀ᵐ ω ∂μ, 0 ≤ L ω ∧ ∀ s ∈ ℱ, ∀ t ∈ ℱ, |X s ω - X t ω| ≤ L ω * dist s t := by
  have : Countable ℱ' := hℱ'_count.to_subtype
  have hpair : ∀ p : ℱ' × ℱ', ∀ᵐ ω ∂μ, |X p.1.1 ω - X p.2.1 ω| ≤ L ω * dist p.1.1 p.2.1 :=
    fun p ↦ h_lip p.1.1 (hℱ'_sub p.1.2) p.2.1 (hℱ'_sub p.2.2)
  have hlip_count : ∀ᵐ ω ∂μ, ∀ s ∈ ℱ', ∀ t ∈ ℱ', |X s ω - X t ω| ≤ L ω * dist s t := by
    filter_upwards [ae_all_iff.mpr hpair] with ω hω s hs t ht
    exact hω (⟨s, hs⟩, ⟨t, ht⟩)
  filter_upwards [hL_nn, h_lim, hlip_count] with ω hLω hlim hlip'
  refine ⟨hLω, fun s hs t ht ↦ ?_⟩
  have hne_s : (𝓝[ℱ'] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hℱ'_dense hs)
  have hne_t : (𝓝[ℱ'] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hℱ'_dense ht)
  have : (𝓝[ℱ'] s ×ˢ 𝓝[ℱ'] t).NeBot := Filter.prod_neBot.mpr ⟨hne_s, hne_t⟩
  have hX1 : Tendsto (fun p : T × T ↦ X p.1 ω) (𝓝[ℱ'] s ×ˢ 𝓝[ℱ'] t) (𝓝 (X s ω)) :=
    (hlim s hs).comp tendsto_fst
  have hX2 : Tendsto (fun p : T × T ↦ X p.2 ω) (𝓝[ℱ'] s ×ˢ 𝓝[ℱ'] t) (𝓝 (X t ω)) :=
    (hlim t ht).comp tendsto_snd
  have hp1 : Tendsto (fun p : T × T ↦ p.1) (𝓝[ℱ'] s ×ˢ 𝓝[ℱ'] t) (𝓝 s) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_fst
  have hp2 : Tendsto (fun p : T × T ↦ p.2) (𝓝[ℱ'] s ×ˢ 𝓝[ℱ'] t) (𝓝 t) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).comp tendsto_snd
  refine le_of_tendsto_of_tendsto (hX1.sub hX2).abs (tendsto_const_nhds.mul (hp1.dist hp2)) ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  exact hlip' p.1 hp.1 p.2 hp.2

private lemma exists_finset_cover_of_totallyBounded {ℱ : Set T} (hℱ_tb : TotallyBounded ℱ)
    (hℱ_ne : ℱ.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ (C : Finset T) (π : T → T), C.Nonempty ∧ (C : Set T) ⊆ ℱ ∧
      C.card = (Metric.coveringNumber (Real.toNNReal r) ℱ).toNat ∧
      ∀ t ∈ ℱ, π t ∈ C ∧ dist t (π t) ≤ r := by
  classical
  let r₀ : ℝ≥0 := Real.toNNReal r
  have hr₀ : 0 < r₀ := Real.toNNReal_pos.mpr hr
  have htop : Metric.coveringNumber r₀ ℱ ≠ ⊤ := coveringNumber_ne_top_of_totallyBounded hℱ_tb hr₀
  let C : Finset T := (Metric.finite_minimalCover (ε := r₀) (A := ℱ)).toFinset
  have hC_coe : (C : Set T) = Metric.minimalCover r₀ ℱ := Set.Finite.coe_toFinset _
  have hcover : Metric.IsCover r₀ ℱ (C : Set T) := hC_coe ▸ Metric.isCover_minimalCover htop
  obtain ⟨c₀, hc₀⟩ := Finset.coe_nonempty.mp (hcover.nonempty hℱ_ne)
  have hex : ∀ t : T, ∃ c : T, t ∈ ℱ → c ∈ C ∧ dist t c ≤ r := fun t ↦
    if ht : t ∈ ℱ then
      let ⟨c, hc_mem, htc⟩ := Set.mem_iUnion₂.mp (hcover.subset_iUnion_closedBall ht)
      ⟨c, fun _ ↦ ⟨Finset.mem_coe.mp hc_mem,
        (Metric.mem_closedBall.mp htc).trans_eq (Real.coe_toNNReal r hr.le)⟩⟩
    else ⟨c₀, fun h ↦ absurd h ht⟩
  choose π hπ using hex
  refine ⟨C, π, ⟨c₀, hc₀⟩, hC_coe.trans_subset Metric.minimalCover_subset, ?_, hπ⟩
  have henc := Metric.encard_minimalCover htop
  rw [← hC_coe, Set.encard_coe_eq_coe_finsetCard] at henc
  exact (ENat.toNat_natCast C.card).symm.trans (congrArg ENat.toNat henc)

omit [PseudoMetricSpace T] [MeasurableSpace Ω] in
private lemma telescope_steps {K : ℕ} (X : T → Ω → ℝ) (π : ℕ → T → T) (t : T) (ω : Ω) :
    X t ω - X (π 0 t) ω =
      (∑ k ∈ Finset.Icc 1 K, (X (π k t) ω - X (π (k - 1) t) ω)) + (X t ω - X (π K t) ω) := by
  have hsum : (∑ k ∈ Finset.Icc 1 K, (X (π k t) ω - X (π (k - 1) t) ω)) =
      ∑ j ∈ Finset.range K, (X (π (j + 1) t) ω - X (π j t) ω) :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
        by omega⟩)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
  rw [hsum, Finset.sum_range_sub (fun j ↦ X (π j t) ω) K]; ring

private lemma hasSubgaussianMGF_sub_of_dist_le {X : T → Ω → ℝ}
    (hX : IsSubgaussianIncrementProcess X 1 μ) {u v : T} {b : ℝ} (hb : 0 ≤ b)
    (hd : dist u v ≤ b) :
    HasSubgaussianMGF (fun ω ↦ X u ω - X v ω) ((Real.toNNReal b) ^ 2) μ := by
  have hnnd : nndist u v ≤ Real.toNNReal b := by
    rw [← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal b hb]; exact hd
  have hsub := hX.hasSubgaussianMGF_sub u v
  rw [one_mul] at hsub
  exact hsub.mono (pow_le_pow_left' hnnd 2)

private lemma finite_subgaussian_chaining_pos [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hX : IsSubgaussianIncrementProcess X 1 μ)
    {ℱ : Set T} (hℱ_tb : TotallyBounded ℱ) {D₀ : ℝ} (hD₀ : 0 ≤ D₀)
    (hdiam : ∀ s ∈ ℱ, ∀ t ∈ ℱ, dist s t ≤ D₀)
    {L : Ω → ℝ} (hL_int : Integrable L μ)
    (hΩ₀ : ∀ᵐ ω ∂μ, 0 ≤ L ω ∧ ∀ s ∈ ℱ, ∀ t ∈ ℱ, |X s ω - X t ω| ≤ L ω * dist s t)
    {S₀ : Finset T} {t₀ : T} (ht₀ : t₀ ∈ S₀) (hS₀_sub : (S₀ : Set T) ⊆ ℱ)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, S₀.sup' ⟨t₀, ht₀⟩ (fun t ↦ X t ω - X t₀ ω) ∂μ ≤
      2 * ε * ∫ ω, L ω ∂μ +
        12 * ∫ u in Set.Ioi ε,
          √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)) := by
  classical
  have hS₀ : S₀.Nonempty := ⟨t₀, ht₀⟩
  have hℱ_ne : ℱ.Nonempty := ⟨t₀, hS₀_sub ht₀⟩
  have h2ε : 0 < 2 * ε := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, D₀ ≤ (2 : ℝ) ^ K * (2 * ε) := by
    have htend := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    obtain ⟨K, hK⟩ := (htend.eventually_ge_atTop (D₀ / (2 * ε))).exists
    exact ⟨K, (div_le_iff₀ h2ε).mp hK⟩
  let r : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (K - k) * (2 * ε)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by positivity
  have hr_step : ∀ k, 1 ≤ k → k ≤ K → r (k - 1) = 2 * r k := fun k hk1 hkK ↦ by
    dsimp only [r]
    rw [show K - (k - 1) = (K - k) + 1 by omega, pow_succ]
    ring
  choose C_pos π_pos hC_pos_ne hC_pos_sub hC_pos_card hπ_pos using
    fun m : ℕ ↦ exists_finset_cover_of_totallyBounded hℱ_tb hℱ_ne (hr_pos (m + 1))
  let C : ℕ → Finset T := fun k ↦ Nat.casesOn k {t₀} C_pos
  let π : ℕ → T → T := fun k ↦ Nat.casesOn k (fun _ ↦ t₀) π_pos
  have hπ_prop :
      ∀ k, k ≤ K → ∀ t ∈ ℱ, π k t ∈ C k ∧ π k t ∈ ℱ ∧ dist t (π k t) ≤ r k := by
    intro k hk t ht
    cases k with
    | zero =>
      refine ⟨Finset.mem_singleton_self t₀, hS₀_sub ht₀, ?_⟩
      simpa [π, r] using (hdiam t ht t₀ (hS₀_sub ht₀)).trans hK
    | succ m =>
      obtain ⟨hm, hd⟩ := hπ_pos m t ht
      exact ⟨hm, hC_pos_sub m (Finset.mem_coe.mpr hm), hd⟩
  let P : ℕ → Finset (T × T) := fun k ↦ S₀.image (fun t ↦ (π k t, π (k - 1) t))
  have hP_ne : ∀ k, (P k).Nonempty := fun k ↦ hS₀.image _
  have hP_dist : ∀ k ∈ Finset.Icc 1 K, ∀ p ∈ P k, dist p.1 p.2 ≤ 3 * r k := by
    intro k hk p hp
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    have h1 := (hπ_prop k hkK t (hS₀_sub ht)).2.2
    have h2 := (hπ_prop (k - 1) (by omega) t (hS₀_sub ht)).2.2
    have hscale := hr_step k hk1 hkK
    linarith [dist_triangle_left (π k t) (π (k - 1) t) t]
  have hP_card : ∀ k ∈ Finset.Icc 1 K,
      (P k).card ≤ ((Metric.coveringNumber (Real.toNNReal (r k)) ℱ).toNat) ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hP_sub : P k ⊆ C k ×ˢ C (k - 1) := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr
        ⟨(hπ_prop k hkK t (hS₀_sub ht)).1, (hπ_prop (k - 1) (by omega) t (hS₀_sub ht)).1⟩
    cases k with
    | zero => omega
    | succ m =>
      have hCk_eq :
          (C (m + 1)).card = (Metric.coveringNumber (Real.toNNReal (r (m + 1))) ℱ).toNat :=
        hC_pos_card m
      have hCprev_le : (C m).card ≤ (C (m + 1)).card := by
        cases m with
        | zero => exact Nat.succ_le_of_lt (hC_pos_ne 0).card_pos
        | succ j =>
          rw [hC_pos_card j, hC_pos_card (j + 1)]
          refine ENat.toNat_le_toNat
            (Metric.coveringNumber_anti (Real.toNNReal_mono ?_))
            (coveringNumber_ne_top_of_totallyBounded hℱ_tb (Real.toNNReal_pos.mpr (hr_pos _)))
          have hscale := hr_step (j + 1 + 1) (by omega) hkK
          simp only [Nat.add_sub_cancel] at hscale
          linarith [hr_pos (j + 1 + 1)]
      calc (P (m + 1)).card
        _ ≤ (C (m + 1) ×ˢ C m).card := Finset.card_le_card hP_sub
        _ = (C (m + 1)).card * (C m).card := Finset.card_product _ _
        _ ≤ (C (m + 1)).card * (C (m + 1)).card := Nat.mul_le_mul_left _ hCprev_le
        _ = ((Metric.coveringNumber (Real.toNNReal (r (m + 1))) ℱ).toNat) ^ 2 := by
            rw [hCk_eq, sq]
  have hP_subg : ∀ k ∈ Finset.Icc 1 K, ∀ p ∈ P k,
      HasSubgaussianMGF (fun ω ↦ X p.1 ω - X p.2 ω) ((Real.toNNReal (3 * r k)) ^ 2) μ :=
    fun k hk p hp ↦ hasSubgaussianMGF_sub_of_dist_le hX (by positivity) (hP_dist k hk p hp)
  have hLHS_int : Integrable (fun ω ↦ S₀.sup' hS₀ (fun t ↦ X t ω - X t₀ ω)) μ :=
    integrable_sup'_of_hasSubgaussianMGF hS₀ fun t ht ↦
      hasSubgaussianMGF_sub_of_dist_le hX hD₀ (hdiam t (hS₀_sub ht) t₀ (hS₀_sub ht₀))
  have hstep_int : ∀ k ∈ Finset.Icc 1 K,
      Integrable (fun ω ↦ (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)) μ :=
    fun k hk ↦ integrable_sup'_of_hasSubgaussianMGF (hP_ne k) (hP_subg k hk)
  have hsum_int : Integrable
      (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)) μ :=
    integrable_finsetSum _ hstep_int
  have hae_le : (fun ω ↦ S₀.sup' hS₀ (fun t ↦ X t ω - X t₀ ω)) ≤ᵐ[μ]
      (fun ω ↦ (∑ k ∈ Finset.Icc 1 K, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω)) +
        2 * ε * L ω) := by
    filter_upwards [hΩ₀] with ω ⟨hLω, hlipω⟩
    refine Finset.sup'_le hS₀ _ fun t ht ↦ ?_
    have htele := telescope_steps (K := K) X π t ω
    have hπ0 : π 0 t = t₀ := rfl
    rw [hπ0] at htele
    rw [htele]
    have hsum_le : (∑ k ∈ Finset.Icc 1 K, (X (π k t) ω - X (π (k - 1) t) ω)) ≤
        ∑ k ∈ Finset.Icc 1 K, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω) :=
      Finset.sum_le_sum fun k _ ↦
        Finset.le_sup' (s := P k) (fun p : T × T ↦ X p.1 ω - X p.2 ω)
          (Finset.mem_image_of_mem _ ht)
    have hπK := hπ_prop K le_rfl t (hS₀_sub ht)
    have hπK_mem : π K t ∈ ℱ := hπK.2.1
    have hrK : r K = 2 * ε := by simp [r]
    have hrem_le : X t ω - X (π K t) ω ≤ 2 * ε * L ω := by
      calc X t ω - X (π K t) ω
        _ ≤ |X t ω - X (π K t) ω| := le_abs_self _
        _ ≤ L ω * dist t (π K t) := hlipω t (hS₀_sub ht) (π K t) hπK_mem
        _ ≤ L ω * r K := mul_le_mul_of_nonneg_left hπK.2.2 hLω
        _ = 2 * ε * L ω := by rw [hrK, mul_comm]
    linarith
  have hint_le : ∫ ω, S₀.sup' hS₀ (fun t ↦ X t ω - X t₀ ω) ∂μ ≤
      (∑ k ∈ Finset.Icc 1 K, ∫ ω, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω) ∂μ) +
        2 * ε * ∫ ω, L ω ∂μ := by
    have hRHS_int := hsum_int.add (hL_int.const_mul (2 * ε))
    refine (integral_mono_ae hLHS_int hRHS_int hae_le).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add hsum_int (hL_int.const_mul (2 * ε)),
      integral_finsetSum _ hstep_int, integral_const_mul]
  let g : ℝ → ℝ :=
    fun u ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ))
  have hstep_le : ∀ k ∈ Finset.Icc 1 K,
      ∫ ω, (P k).sup' (hP_ne k) (fun p ↦ X p.1 ω - X p.2 ω) ∂μ ≤ 6 * r k * g (r k) := by
    intro k hk
    have h1 := integral_sup'_le_sqrt_of_hasSubgaussianMGF (hP_ne k) (hP_subg k hk)
    have hlog_le : Real.log ((P k).card : ℝ) ≤
        2 * Real.log ((Metric.coveringNumber (Real.toNNReal (r k)) ℱ).toNat : ℝ) := by
      calc Real.log ((P k).card : ℝ)
        _ ≤ Real.log ((((Metric.coveringNumber (Real.toNNReal (r k)) ℱ).toNat : ℝ)) ^ 2) :=
            Real.log_le_log (Nat.cast_pos.mpr (hP_ne k).card_pos)
              (by exact_mod_cast hP_card k hk)
        _ = 2 * Real.log ((Metric.coveringNumber (Real.toNNReal (r k)) ℱ).toNat : ℝ) := by
            rw [Real.log_pow]; norm_num
    have h2 : √(2 * (((Real.toNNReal (3 * r k)) ^ 2 : ℝ≥0) : ℝ) * Real.log ((P k).card : ℝ)) ≤
        √(2 * (((Real.toNNReal (3 * r k)) ^ 2 : ℝ≥0) : ℝ) *
          (2 * Real.log ((Metric.coveringNumber (Real.toNNReal (r k)) ℱ).toNat : ℝ))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have h3 : √(2 * (((Real.toNNReal (3 * r k)) ^ 2 : ℝ≥0) : ℝ) *
          (2 * Real.log ((Metric.coveringNumber (Real.toNNReal (r k)) ℱ).toNat : ℝ))) =
        6 * r k * g (r k) := by
      have hpos_rk : 0 ≤ 3 * r k := by positivity
      rw [show 2 * (((Real.toNNReal (3 * r k)) ^ 2 : ℝ≥0) : ℝ) *
            (2 * Real.log ((Metric.coveringNumber (Real.toNNReal (r k)) ℱ).toNat : ℝ)) =
          (6 * r k) ^ 2 *
            Real.log ((Metric.coveringNumber (Real.toNNReal (r k)) ℱ).toNat : ℝ) by
        push_cast; rw [Real.coe_toNNReal _ hpos_rk]; ring]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact (h1.trans h2).trans_eq h3
  have hg_int : IntegrableOn g (Set.Ioi ε) :=
    integrableOn_dudleyIntegrand_Ioi_of_totallyBounded hℱ_tb hε
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (r k / 2) (r k)
  have hI_sub : ∀ k ∈ Finset.Icc 1 K, I k ⊆ Set.Ioi ε := by
    intro k hk u hu
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (K - k) := one_le_pow₀ (by norm_num)
    have hhalf : ε ≤ r k / 2 := by dsimp only [r]; nlinarith
    exact lt_of_le_of_lt hhalf hu.1
  have hI_disj : ((Finset.Icc 1 K : Set ℕ)).Pairwise (Function.onFun Disjoint I) := by
    intro k₁ hk₁ k₂ hk₂ hne
    have haux : ∀ m n : ℕ, m ∈ Finset.Icc 1 K → n ∈ Finset.Icc 1 K → m < n →
        Disjoint (I m) (I n) := fun m n hm hn hmn ↦
      Set.disjoint_left.mpr fun u hum hun ↦ by
        have hmK : m ≤ K := (Finset.mem_Icc.mp hm).2
        have hnK : n ≤ K := (Finset.mem_Icc.mp hn).2
        have hle_exp : K - n ≤ K - m - 1 := by omega
        have hpow_le : (2 : ℝ) ^ (K - n) ≤ (2 : ℝ) ^ (K - m - 1) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle_exp
        have hrm_half : r m / 2 = (2 : ℝ) ^ (K - m - 1) * (2 * ε) := by
          dsimp only [r]
          conv_lhs => rw [show K - m = (K - m - 1) + 1 by omega, pow_succ]
          ring
        have hrn_le : r n ≤ r m / 2 := by
          rw [hrm_half]
          exact mul_le_mul_of_nonneg_right hpow_le h2ε.le
        linarith [hum.1, hun.2]
    exact (lt_or_gt_of_ne hne).elim (haux k₁ k₂ hk₁ hk₂) fun hgt ↦
      (haux k₂ k₁ hk₂ hk₁ hgt).symm
  have hterm_le : ∀ k ∈ Finset.Icc 1 K, 6 * r k * g (r k) ≤ 12 * ∫ u in I k, g u := by
    intro k hk
    have hconst : ∫ _ in I k, g (r k) ≤ ∫ u in I k, g u :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hg_int.mono_set (hI_sub k hk)) measurableSet_Ioc fun u hu ↦
        antitoneOn_dudleyIntegrand_Ici hℱ_tb hε
          (le_of_lt (hI_sub k hk hu)) ((le_of_lt (hI_sub k hk hu)).trans hu.2) hu.2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [hr_pos k]), smul_eq_mul]
      at hconst
    have hscale : 6 * r k * g (r k) = 12 * ((r k - r k / 2) * g (r k)) := by ring
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hconst (by norm_num)
  have hsum_int_le : (∑ k ∈ Finset.Icc 1 K, 6 * r k * g (r k)) ≤ 12 * ∫ u in Set.Ioi ε, g u := by
    calc (∑ k ∈ Finset.Icc 1 K, 6 * r k * g (r k))
      _ ≤ 12 * ∑ k ∈ Finset.Icc 1 K, ∫ u in I k, g u :=
          (Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm
      _ = 12 * ∫ u in ⋃ k ∈ Finset.Icc 1 K, I k, g u := by
          rw [integral_biUnion_finset (Finset.Icc 1 K) (fun _ _ ↦ measurableSet_Ioc) hI_disj
            (fun k hk ↦ hg_int.mono_set (hI_sub k hk))]
      _ ≤ 12 * ∫ u in Set.Ioi ε, g u := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
            (Set.iUnion₂_subset hI_sub).eventuallySubset) (by norm_num)
  linarith [Finset.sum_le_sum hstep_le]

/-- Truncated sub-Gaussian chaining bound for increments $X_t - X_{t_0}$ at positive truncation
scale $\varepsilon > 0$, deriving integrability of both the supremum and the Dudley tail integral
automatically. -/
theorem lemma3_subgaussian_chaining_sub_pos [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hX : IsSubgaussianIncrementProcess X 1 μ)
    {ℱ ℱ' S : Set T} (hℱ_tb : TotallyBounded ℱ) (hℱ'_sub : ℱ' ⊆ ℱ) (hℱ'_count : ℱ'.Countable)
    (hℱ'_dense : ℱ ⊆ closure ℱ')
    (h_lim : ∀ᵐ ω ∂μ, ∀ t ∈ ℱ, Tendsto (fun s : T ↦ X s ω) (𝓝[ℱ'] t) (𝓝 (X t ω)))
    {L : Ω → ℝ} (hL_nn : 0 ≤ᵐ[μ] L) (hL_int : Integrable L μ)
    (h_lip : ∀ s ∈ ℱ, ∀ t ∈ ℱ, ∀ᵐ ω ∂μ, |X s ω - X t ω| ≤ L ω * dist s t)
    (hS_sub : S ⊆ ℱ) {t₀ : T} (ht₀ : t₀ ∈ S) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ω ↦ sSup ((fun t ↦ X t ω - X t₀ ω) '' S)) μ ∧
      ∫ ω, sSup ((fun t ↦ X t ω - X t₀ ω) '' S) ∂μ ≤
        2 * ε * ∫ ω, L ω ∂μ +
          12 * ∫ u in Set.Ioi ε,
            √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)) := by
  classical
  obtain ⟨D₀, hD₀, hdiam⟩ := exists_nonneg_diam_bound_of_totallyBounded hℱ_tb
  have hΩ₀ := ae_lipschitz_on_of_countable_dense hℱ'_sub hℱ'_count hℱ'_dense h_lim hL_nn h_lip
  obtain ⟨S', hS'_sub, hS'_count, hS'_dense⟩ :=
    (hℱ_tb.subset hS_sub).isSeparable.exists_countable_dense_subset
  let S'' : Set T := insert t₀ S'
  have hS''_count : S''.Countable := hS'_count.insert t₀
  have hS''_sub : S'' ⊆ S := Set.insert_subset ht₀ hS'_sub
  have hS''_dense : S ⊆ closure S'' :=
    hS'_dense.trans (closure_mono (Set.subset_insert t₀ S'))
  obtain ⟨g, hg⟩ := hS''_count.exists_eq_range ⟨t₀, Set.mem_insert t₀ S'⟩
  let S_fin : ℕ → Finset T := fun m ↦ insert t₀ ((Finset.range m).image g)
  have hS_fin_t₀ : ∀ m, t₀ ∈ S_fin m := fun m ↦ Finset.mem_insert_self t₀ _
  have hS_fin_sub : ∀ m, (S_fin m : Set T) ⊆ S := fun m t ht ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with rfl | ht_img
    · exact ht₀
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht_img
      exact hS''_sub (hg ▸ Set.mem_range_self k)
  let Y : ℕ → Ω → ℝ := fun m ω ↦ (S_fin m).sup' ⟨t₀, hS_fin_t₀ m⟩ (fun t ↦ X t ω - X t₀ ω)
  let Z : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ X t ω - X t₀ ω) '' S)
  have hY_meas : ∀ m, AEStronglyMeasurable (Y m) μ := fun m ↦ by
    have hm : Measurable ((S_fin m).sup' ⟨t₀, hS_fin_t₀ m⟩ fun t ↦ X t - X t₀) :=
      Finset.measurable_sup' ⟨t₀, hS_fin_t₀ m⟩ fun t _ ↦
        (hX.measurable t).sub (hX.measurable t₀)
    have heq : Y m = (S_fin m).sup' ⟨t₀, hS_fin_t₀ m⟩ (fun t ↦ X t - X t₀) := by
      funext ω
      refine le_antisymm (Finset.sup'_le _ _ fun t ht ↦ ?_) ?_
      · exact Finset.le_sup' (f := fun t ↦ X t - X t₀) ht ω
      · have hpt : ((S_fin m).sup' ⟨t₀, hS_fin_t₀ m⟩ fun t ↦ X t - X t₀) ≤
            fun ω' ↦ Y m ω' :=
          Finset.sup'_le _ _ fun t ht ω' ↦
            Finset.le_sup' (s := S_fin m) (fun s ↦ X s ω' - X t₀ ω') ht
        exact hpt ω
    exact heq ▸ hm.aestronglyMeasurable
  have hY_bound : ∀ m, ∀ᵐ ω ∂μ, ‖Y m ω‖ ≤ L ω * D₀ := fun m ↦ by
    filter_upwards [hΩ₀] with ω ⟨hLω, hlipω⟩
    have hnn : 0 ≤ Y m ω := by
      have := Finset.le_sup' (s := S_fin m) (fun t ↦ X t ω - X t₀ ω) (hS_fin_t₀ m)
      simpa only [sub_self] using this
    rw [Real.norm_of_nonneg hnn]
    refine Finset.sup'_le ⟨t₀, hS_fin_t₀ m⟩ _ fun t ht ↦ ?_
    calc X t ω - X t₀ ω
      _ ≤ |X t ω - X t₀ ω| := le_abs_self _
      _ ≤ L ω * dist t t₀ := hlipω t (hS_sub (hS_fin_sub m ht)) t₀ (hS_sub ht₀)
      _ ≤ L ω * D₀ := mul_le_mul_of_nonneg_left
          (hdiam t (hS_sub (hS_fin_sub m ht)) t₀ (hS_sub ht₀)) hLω
  have hZ_tend : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ Y m ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [hΩ₀] with ω ⟨hLω, hlipω⟩
    have hbdd : BddAbove ((fun t ↦ X t ω - X t₀ ω) '' S) :=
      ⟨L ω * D₀, by
        rintro _ ⟨t, ht, rfl⟩
        exact (le_abs_self _).trans ((hlipω t (hS_sub ht) t₀ (hS_sub ht₀)).trans
          (mul_le_mul_of_nonneg_left (hdiam t (hS_sub ht) t₀ (hS_sub ht₀)) hLω))⟩
    refine tendsto_atTop_isLUB (fun m₁ m₂ hm ↦
      Finset.sup'_le ⟨t₀, hS_fin_t₀ m₁⟩ _ fun t ht ↦ Finset.le_sup' (fun s ↦ X s ω - X t₀ ω) (by
        rcases Finset.mem_insert.mp ht with rfl | ht_img
        · exact hS_fin_t₀ m₂
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht_img
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem g
            (Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hm))))) ⟨?_, ?_⟩
    · rintro _ ⟨m, rfl⟩
      exact Finset.sup'_le ⟨t₀, hS_fin_t₀ m⟩ _ fun t ht ↦
        le_csSup hbdd (Set.mem_image_of_mem _ (hS_fin_sub m ht))
    · intro b hb
      refine csSup_le (Set.Nonempty.image _ ⟨t₀, ht₀⟩) ?_
      rintro _ ⟨t, ht, rfl⟩
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hpos : 0 < L ω + 1 := by linarith
      obtain ⟨s, hs, hdist⟩ := Metric.mem_closure_iff.mp (hS''_dense ht) (δ / (L ω + 1))
        (div_pos hδ hpos)
      have hs_eq : s ∈ Set.range g := hg ▸ hs
      obtain ⟨k, rfl⟩ := hs_eq
      have hmem : g k ∈ S_fin (k + 1) := Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem g (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      have hle_b : X (g k) ω - X t₀ ω ≤ b :=
        (Finset.le_sup' (s := S_fin (k + 1)) (fun u ↦ X u ω - X t₀ ω) hmem).trans
          (hb ⟨k + 1, rfl⟩)
      have hdiff : X t ω - X (g k) ω ≤ δ := by
        calc X t ω - X (g k) ω
          _ ≤ |X t ω - X (g k) ω| := le_abs_self _
          _ ≤ L ω * dist t (g k) := hlipω t (hS_sub ht) (g k) (hS_sub (hS''_sub hs))
          _ ≤ L ω * (δ / (L ω + 1)) := mul_le_mul_of_nonneg_left hdist.le hLω
          _ ≤ (L ω + 1) * (δ / (L ω + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_pos hδ hpos).le
          _ = δ := mul_div_cancel₀ δ hpos.ne'
      linarith
  have hZ_aesm : AEStronglyMeasurable Z μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hY_meas hZ_tend
  have hZ_norm : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ L ω * D₀ := by
    filter_upwards [hΩ₀] with ω ⟨hLω, hlipω⟩
    have hbdd : BddAbove ((fun t ↦ X t ω - X t₀ ω) '' S) :=
      ⟨L ω * D₀, by
        rintro _ ⟨t, ht, rfl⟩
        exact (le_abs_self _).trans ((hlipω t (hS_sub ht) t₀ (hS_sub ht₀)).trans
          (mul_le_mul_of_nonneg_left (hdiam t (hS_sub ht) t₀ (hS_sub ht₀)) hLω))⟩
    have hnn : 0 ≤ Z ω := by
      simpa only [sub_self] using
        le_csSup hbdd (Set.mem_image_of_mem (fun t ↦ X t ω - X t₀ ω) ht₀)
    rw [Real.norm_of_nonneg hnn]
    exact csSup_le (Set.Nonempty.image _ ⟨t₀, ht₀⟩) (by
      rintro _ ⟨t, ht, rfl⟩
      exact (le_abs_self _).trans ((hlipω t (hS_sub ht) t₀ (hS_sub ht₀)).trans
        (mul_le_mul_of_nonneg_left (hdiam t (hS_sub ht) t₀ (hS_sub ht₀)) hLω)))
  have hZ_int : Integrable Z μ := (hL_int.mul_const D₀).mono' hZ_aesm hZ_norm
  have hInt_tend : Tendsto (fun m ↦ ∫ ω, Y m ω ∂μ) atTop (𝓝 (∫ ω, Z ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ L ω * D₀) hY_meas (hL_int.mul_const D₀)
      hY_bound hZ_tend
  refine ⟨hZ_int, le_of_tendsto hInt_tend (Eventually.of_forall fun m ↦ ?_)⟩
  exact finite_subgaussian_chaining_pos hX hℱ_tb hD₀ hdiam hL_int hΩ₀ (hS_fin_t₀ m)
    ((hS_fin_sub m).trans hS_sub) hε

/-- Truncated sub-Gaussian chaining bound for increments $X_t - X_{t_0}$ at any truncation scale
$\varepsilon \ge 0$ with integrable Dudley entropy tail on $(\varepsilon, \infty)$. -/
theorem lemma3_subgaussian_chaining_sub [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hX : IsSubgaussianIncrementProcess X 1 μ)
    {ℱ ℱ' S : Set T} (hℱ_tb : TotallyBounded ℱ) (hℱ'_sub : ℱ' ⊆ ℱ) (hℱ'_count : ℱ'.Countable)
    (hℱ'_dense : ℱ ⊆ closure ℱ')
    (h_lim : ∀ᵐ ω ∂μ, ∀ t ∈ ℱ, Tendsto (fun s : T ↦ X s ω) (𝓝[ℱ'] t) (𝓝 (X t ω)))
    {L : Ω → ℝ} (hL_nn : 0 ≤ᵐ[μ] L) (hL_int : Integrable L μ)
    (h_lip : ∀ s ∈ ℱ, ∀ t ∈ ℱ, ∀ᵐ ω ∂μ, |X s ω - X t ω| ≤ L ω * dist s t)
    (hS_sub : S ⊆ ℱ) {t₀ : T} (ht₀ : t₀ ∈ S) {ε : ℝ} (hε : 0 ≤ ε)
    (h_int : IntegrableOn
      (fun u : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)))
      (Set.Ioi ε)) :
    Integrable (fun ω ↦ sSup ((fun t ↦ X t ω - X t₀ ω) '' S)) μ ∧
      ∫ ω, sSup ((fun t ↦ X t ω - X t₀ ω) '' S) ∂μ ≤
        2 * ε * ∫ ω, L ω ∂μ +
          12 * ∫ u in Set.Ioi ε,
            √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · let g : ℝ → ℝ :=
      fun u ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ))
    have h1 := lemma3_subgaussian_chaining_sub_pos hX hℱ_tb hℱ'_sub hℱ'_count hℱ'_dense
      h_lim hL_nn hL_int h_lip hS_sub ht₀ zero_lt_one
    refine ⟨h1.1, ?_⟩
    have hstep : ∀ n : ℕ,
        ∫ ω, sSup ((fun t ↦ X t ω - X t₀ ω) '' S) ∂μ ≤
          2 * ((1 : ℝ) / ((n : ℝ) + 1)) * ∫ ω, L ω ∂μ + 12 * ∫ u in Set.Ioi (0 : ℝ), g u := by
      intro n
      have hεn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hn := (lemma3_subgaussian_chaining_sub_pos hX hℱ_tb hℱ'_sub hℱ'_count hℱ'_dense
        h_lim hL_nn hL_int h_lip hS_sub ht₀ hεn).2
      have hmono : ∫ u in Set.Ioi ((1 : ℝ) / ((n : ℝ) + 1)), g u ≤
          ∫ u in Set.Ioi (0 : ℝ), g u :=
        setIntegral_mono_set h_int (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
          (Set.Ioi_subset_Ioi hεn.le).eventuallySubset
      linarith
    have htend_rhs : Tendsto
        (fun n : ℕ ↦ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) * ∫ ω, L ω ∂μ +
          12 * ∫ u in Set.Ioi (0 : ℝ), g u)
        atTop (𝓝 (2 * 0 * ∫ ω, L ω ∂μ + 12 * ∫ u in Set.Ioi (0 : ℝ), g u)) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [mul_zero, zero_mul] using
        ((hinv.const_mul 2).mul_const (∫ ω, L ω ∂μ)).add tendsto_const_nhds
    exact ge_of_tendsto htend_rhs (Eventually.of_forall hstep)
  · exact lemma3_subgaussian_chaining_sub_pos hX hℱ_tb hℱ'_sub hℱ'_count hℱ'_dense
      h_lim hL_nn hL_int h_lip hS_sub ht₀ hε_pos

private lemma ae_sSup_eq_sSup_sub_add {X : T → Ω → ℝ} {ℱ ℱ' S : Set T}
    (hℱ_tb : TotallyBounded ℱ) (hℱ'_sub : ℱ' ⊆ ℱ) (hℱ'_count : ℱ'.Countable)
    (hℱ'_dense : ℱ ⊆ closure ℱ')
    (h_lim : ∀ᵐ ω ∂μ, ∀ t ∈ ℱ, Tendsto (fun s : T ↦ X s ω) (𝓝[ℱ'] t) (𝓝 (X t ω)))
    {L : Ω → ℝ} (hL_nn : 0 ≤ᵐ[μ] L)
    (h_lip : ∀ s ∈ ℱ, ∀ t ∈ ℱ, ∀ᵐ ω ∂μ, |X s ω - X t ω| ≤ L ω * dist s t)
    (hS_sub : S ⊆ ℱ) {t₀ : T} (ht₀ : t₀ ∈ S) :
    (fun ω ↦ sSup ((fun t ↦ X t ω) '' S)) =ᵐ[μ]
      fun ω ↦ sSup ((fun t ↦ X t ω - X t₀ ω) '' S) + X t₀ ω := by
  obtain ⟨D₀, _, hdiam⟩ := exists_nonneg_diam_bound_of_totallyBounded hℱ_tb
  have hΩ₀ := ae_lipschitz_on_of_countable_dense hℱ'_sub hℱ'_count hℱ'_dense h_lim hL_nn h_lip
  filter_upwards [hΩ₀] with ω ⟨hLω, hlipω⟩
  have hbdd_sub : BddAbove ((fun t ↦ X t ω - X t₀ ω) '' S) :=
    ⟨L ω * D₀, by
      rintro _ ⟨t, ht, rfl⟩
      exact (le_abs_self _).trans ((hlipω t (hS_sub ht) t₀ (hS_sub ht₀)).trans
        (mul_le_mul_of_nonneg_left (hdiam t (hS_sub ht) t₀ (hS_sub ht₀)) hLω))⟩
  have hbdd : BddAbove ((fun t ↦ X t ω) '' S) :=
    ⟨L ω * D₀ + X t₀ ω, by
      rintro _ ⟨t, ht, rfl⟩
      have h1 : X t ω - X t₀ ω ≤ L ω * D₀ :=
        (le_abs_self _).trans ((hlipω t (hS_sub ht) t₀ (hS_sub ht₀)).trans
          (mul_le_mul_of_nonneg_left (hdiam t (hS_sub ht) t₀ (hS_sub ht₀)) hLω))
      linarith⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.Nonempty.image _ ⟨t₀, ht₀⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := le_csSup hbdd_sub (Set.mem_image_of_mem (fun s ↦ X s ω - X t₀ ω) ht)
    linarith
  · have hle : sSup ((fun t ↦ X t ω - X t₀ ω) '' S) ≤ sSup ((fun t ↦ X t ω) '' S) - X t₀ ω := by
      refine csSup_le (Set.Nonempty.image _ ⟨t₀, ht₀⟩) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := le_csSup hbdd (Set.mem_image_of_mem (fun s ↦ X s ω) ht)
      linarith
    linarith

/-- Centered truncated sub-Gaussian chaining bound for $\mathbb{E}[\sup_{t \in S} X_t]$ at any
truncation scale $\varepsilon \ge 0$ with integrable Dudley entropy tail on
$(\varepsilon, \infty)$. -/
theorem lemma3_subgaussian_chaining [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hX : IsSubgaussianIncrementProcess X 1 μ)
    {ℱ ℱ' S : Set T} (hℱ_tb : TotallyBounded ℱ) (hℱ'_sub : ℱ' ⊆ ℱ) (hℱ'_count : ℱ'.Countable)
    (hℱ'_dense : ℱ ⊆ closure ℱ')
    (h_lim : ∀ᵐ ω ∂μ, ∀ t ∈ ℱ, Tendsto (fun s : T ↦ X s ω) (𝓝[ℱ'] t) (𝓝 (X t ω)))
    {L : Ω → ℝ} (hL_nn : 0 ≤ᵐ[μ] L) (hL_int : Integrable L μ)
    (h_lip : ∀ s ∈ ℱ, ∀ t ∈ ℱ, ∀ᵐ ω ∂μ, |X s ω - X t ω| ≤ L ω * dist s t)
    (hS_sub : S ⊆ ℱ) {t₀ : T} (ht₀ : t₀ ∈ S)
    (hInt_t₀ : Integrable (X t₀) μ) (hmean_t₀ : ∫ ω, X t₀ ω ∂μ = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h_int : IntegrableOn
      (fun u : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)))
      (Set.Ioi ε)) :
    Integrable (fun ω ↦ sSup ((fun t ↦ X t ω) '' S)) μ ∧
      ∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂μ ≤
        2 * ε * ∫ ω, L ω ∂μ +
          12 * ∫ u in Set.Ioi ε,
            √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)) := by
  obtain ⟨hsub_int, hsub_le⟩ := lemma3_subgaussian_chaining_sub hX hℱ_tb hℱ'_sub hℱ'_count
    hℱ'_dense h_lim hL_nn hL_int h_lip hS_sub ht₀ hε h_int
  have hae := ae_sSup_eq_sSup_sub_add hℱ_tb hℱ'_sub hℱ'_count hℱ'_dense h_lim hL_nn h_lip
    hS_sub ht₀
  refine ⟨(hsub_int.add hInt_t₀).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add hsub_int hInt_t₀, hmean_t₀, add_zero]
  exact hsub_le

/-- Centered truncated sub-Gaussian chaining bound for $\mathbb{E}[\sup_{t \in S} X_t]$ at
positive truncation scale $\varepsilon > 0$, deriving integrability of the Dudley entropy tail
automatically. -/
theorem lemma3_subgaussian_chaining_pos [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hX : IsSubgaussianIncrementProcess X 1 μ)
    {ℱ ℱ' S : Set T} (hℱ_tb : TotallyBounded ℱ) (hℱ'_sub : ℱ' ⊆ ℱ) (hℱ'_count : ℱ'.Countable)
    (hℱ'_dense : ℱ ⊆ closure ℱ')
    (h_lim : ∀ᵐ ω ∂μ, ∀ t ∈ ℱ, Tendsto (fun s : T ↦ X s ω) (𝓝[ℱ'] t) (𝓝 (X t ω)))
    {L : Ω → ℝ} (hL_nn : 0 ≤ᵐ[μ] L) (hL_int : Integrable L μ)
    (h_lip : ∀ s ∈ ℱ, ∀ t ∈ ℱ, ∀ᵐ ω ∂μ, |X s ω - X t ω| ≤ L ω * dist s t)
    (hS_sub : S ⊆ ℱ) {t₀ : T} (ht₀ : t₀ ∈ S)
    (hInt_t₀ : Integrable (X t₀) μ) (hmean_t₀ : ∫ ω, X t₀ ω ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ω ↦ sSup ((fun t ↦ X t ω) '' S)) μ ∧
      ∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂μ ≤
        2 * ε * ∫ ω, L ω ∂μ +
          12 * ∫ u in Set.Ioi ε,
            √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)) :=
  lemma3_subgaussian_chaining hX hℱ_tb hℱ'_sub hℱ'_count hℱ'_dense h_lim hL_nn hL_int h_lip
    hS_sub ht₀ hInt_t₀ hmean_t₀ hε.le
    (integrableOn_dudleyIntegrand_Ioi_of_totallyBounded hℱ_tb hε)

/-- Centered truncated sub-Gaussian chaining bound stated directly in terms of the explicit
increment moment-generating function condition
$\mathbb{E}[e^{\theta (X_s - X_t)}] \le e^{\theta^2 d(s, t)^2 / 2}$. -/
theorem lemma3_subgaussian_chaining_of_mgf [IsProbabilityMeasure μ]
    {X : T → Ω → ℝ} (hX_meas : ∀ t : T, Measurable (X t))
    (hmgf : ∀ s t : T, ∀ θ : ℝ,
      Integrable (fun ω ↦ Real.exp (θ * (X s ω - X t ω))) μ ∧
        ∫ ω, Real.exp (θ * (X s ω - X t ω)) ∂μ ≤ Real.exp (θ ^ 2 * dist s t ^ 2 / 2))
    {ℱ ℱ' S : Set T} (hℱ_tb : TotallyBounded ℱ) (hℱ'_sub : ℱ' ⊆ ℱ) (hℱ'_count : ℱ'.Countable)
    (hℱ'_dense : ℱ ⊆ closure ℱ')
    (h_lim : ∀ᵐ ω ∂μ, ∀ t ∈ ℱ, Tendsto (fun s : T ↦ X s ω) (𝓝[ℱ'] t) (𝓝 (X t ω)))
    {L : Ω → ℝ} (hL_nn : 0 ≤ᵐ[μ] L) (hL_int : Integrable L μ)
    (h_lip : ∀ s ∈ ℱ, ∀ t ∈ ℱ, ∀ᵐ ω ∂μ, |X s ω - X t ω| ≤ L ω * dist s t)
    (hS_sub : S ⊆ ℱ) {t₀ : T} (ht₀ : t₀ ∈ S)
    (hInt_t₀ : Integrable (X t₀) μ) (hmean_t₀ : ∫ ω, X t₀ ω ∂μ = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h_int : IntegrableOn
      (fun u : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)))
      (Set.Ioi ε)) :
    Integrable (fun ω ↦ sSup ((fun t ↦ X t ω) '' S)) μ ∧
      ∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂μ ≤
        2 * ε * ∫ ω, L ω ∂μ +
          12 * ∫ u in Set.Ioi ε,
            √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)) := by
  have hX : IsSubgaussianIncrementProcess X 1 μ :=
    isSubgaussianIncrementProcess_iff_mgf.mpr ⟨hX_meas, fun s t θ ↦ by
      simpa only [NNReal.coe_one, one_pow, mul_one] using hmgf s t θ⟩
  exact lemma3_subgaussian_chaining hX hℱ_tb hℱ'_sub hℱ'_count hℱ'_dense h_lim hL_nn hL_int
    h_lip hS_sub ht₀ hInt_t₀ hmean_t₀ hε h_int

end SubgaussianChaining

/-! ### Empirical Rademacher Application and Necessity of Centering -/

section ApplicationsAndSharpness

private lemma abs_normalizedRademacherProcess_sub_le {α κ : Type*} [Fintype κ] (x : κ → α)
    (u v : EmpiricalL2 x) {ω : κ → ℝ} (hω : ∀ i : κ, |ω i| = 1) :
    |normalizedRademacherProcess x ((toEmpiricalL2 x).symm u) ω -
        normalizedRademacherProcess x ((toEmpiricalL2 x).symm v) ω| ≤
      √(Fintype.card κ : ℝ) * dist u v := by
  by_cases hκ : Nonempty κ
  · have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    let f : α → ℝ := (toEmpiricalL2 x).symm u
    let g : α → ℝ := (toEmpiricalL2 x).symm v
    have hsub : normalizedRademacherProcess x f ω - normalizedRademacherProcess x g ω =
        (√(Fintype.card κ : ℝ))⁻¹ * ∑ i : κ, ω i * (f (x i) - g (x i)) := by
      rw [← normalizedRademacherProcess_sub, normalizedRademacherProcess_def]
      rfl
    have hcs : (∑ i : κ, ω i * (f (x i) - g (x i))) ^ 2 ≤
        (∑ i : κ, ω i ^ 2) * ∑ i : κ, (f (x i) - g (x i)) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ω (fun i ↦ f (x i) - g (x i))
    have hω_sq : ∑ i : κ, ω i ^ 2 = (Fintype.card κ : ℝ) := by
      have : ∀ i : κ, ω i ^ 2 = 1 := fun i ↦ by rw [← sq_abs, hω i, one_pow]
      simp [this]
    have hdist_sq : ∑ i : κ, (f (x i) - g (x i)) ^ 2 =
        (Fintype.card κ : ℝ) * empiricalL2Dist x f g ^ 2 := by
      rw [empiricalL2Dist_sq, empiricalExpectation_def]
      field_simp [hn_pos.ne']
    rw [hω_sq, hdist_sq] at hcs
    have hsum_abs : |∑ i : κ, ω i * (f (x i) - g (x i))| ≤
        (Fintype.card κ : ℝ) * empiricalL2Dist x f g := by
      have hsq : |∑ i : κ, ω i * (f (x i) - g (x i))| ^ 2 ≤
          ((Fintype.card κ : ℝ) * empiricalL2Dist x f g) ^ 2 := by
        rw [sq_abs, mul_pow]; linarith
      exact le_of_sq_le_sq hsq (mul_nonneg hn_pos.le (empiricalL2Dist_nonneg x f g))
    have hdist_eq : dist u v = empiricalL2Dist x f g := rfl
    rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hdist_eq]
    calc (√(Fintype.card κ : ℝ))⁻¹ * |∑ i : κ, ω i * (f (x i) - g (x i))|
      _ ≤ (√(Fintype.card κ : ℝ))⁻¹ * ((Fintype.card κ : ℝ) * empiricalL2Dist x f g) :=
          mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = √(Fintype.card κ : ℝ) * empiricalL2Dist x f g := by
          rw [← mul_assoc]
          congr 1
          rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne',
            Real.mul_self_sqrt hn_pos.le]
  · have : IsEmpty κ := not_nonempty_iff.mp hκ
    simp

/-- Application of truncated sub-Gaussian chaining to the normalized empirical Rademacher process
$Y_f(\varepsilon) = |\kappa|^{-1/2} \sum_{i \in \kappa} \varepsilon_i f(x_i)$ on
`EmpiricalL2 x`. -/
theorem lemma3_rademacher_empirical_bound {α κ : Type*} [Fintype κ] (x : κ → α)
    {ℱ S : Set (EmpiricalL2 x)} (hℱ_tb : TotallyBounded ℱ) (hS_sub : S ⊆ ℱ)
    (hS_ne : S.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (h_int : IntegrableOn
      (fun u : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)))
      (Set.Ioi ε)) :
    Integrable
      (fun ω ↦ sSup ((fun u ↦ normalizedRademacherProcess x ((toEmpiricalL2 x).symm u) ω) '' S))
      (Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) ∧
      ∫ ω, sSup ((fun u ↦ normalizedRademacherProcess x ((toEmpiricalL2 x).symm u) ω) '' S)
          ∂(Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) ≤
        2 * ε * √(Fintype.card κ : ℝ) +
          12 * ∫ u in Set.Ioi ε,
            √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)) := by
  let μ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ TauCeti.Probability.rademacherMeasure
  let Y : EmpiricalL2 x → (κ → ℝ) → ℝ :=
    fun u ↦ normalizedRademacherProcess x ((toEmpiricalL2 x).symm u)
  have hY : IsSubgaussianIncrementProcess Y 1 μ :=
    isSubgaussianIncrementProcess_normalizedRademacherProcess x
  obtain ⟨u₀, hu₀⟩ := hS_ne
  obtain ⟨ℱ', hℱ'_sub, hℱ'_count, hℱ'_dense⟩ := hℱ_tb.isSeparable.exists_countable_dense_subset
  have hae_coord : ∀ i : κ, ∀ᵐ ω ∂μ, |ω i| = 1 := fun i ↦ by
    have hmap : Measure.map (fun ω : κ → ℝ ↦ ω i) μ = TauCeti.Probability.rademacherMeasure :=
      (measurePreserving_eval (fun _ : κ ↦ TauCeti.Probability.rademacherMeasure) i).map_eq
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap]
      with ω hω
    rcases hω with h | h <;> simp [h]
  have hae_sign : ∀ᵐ ω ∂μ, ∀ i : κ, |ω i| = 1 := ae_all_iff.mpr hae_coord
  have h_lim : ∀ᵐ ω ∂μ, ∀ t ∈ ℱ,
      Tendsto (fun s : EmpiricalL2 x ↦ Y s ω) (𝓝[ℱ'] t) (𝓝 (Y t ω)) := by
    filter_upwards [hae_sign] with ω hω t _
    have hcont : Continuous (fun s : EmpiricalL2 x ↦ Y s ω) := by
      refine Metric.continuous_iff.mpr fun s δ hδ ↦
        ⟨δ / (√(Fintype.card κ : ℝ) + 1), div_pos hδ (by positivity), fun s' hs' ↦ ?_⟩
      rw [Real.dist_eq]
      have hpos : 0 < √(Fintype.card κ : ℝ) + 1 := by positivity
      calc |Y s' ω - Y s ω|
        _ ≤ √(Fintype.card κ : ℝ) * dist s' s := abs_normalizedRademacherProcess_sub_le x s' s hω
        _ ≤ (√(Fintype.card κ : ℝ) + 1) * dist s' s :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (√(Fintype.card κ : ℝ) + 1) * (δ / (√(Fintype.card κ : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hs' hpos
        _ = δ := mul_div_cancel₀ δ hpos.ne'
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_lip : ∀ s ∈ ℱ, ∀ t ∈ ℱ, ∀ᵐ ω ∂μ, |Y s ω - Y t ω| ≤ √(Fintype.card κ : ℝ) * dist s t :=
    fun s _ t _ ↦ by
      filter_upwards [hae_sign] with ω hω
      exact abs_normalizedRademacherProcess_sub_le x s t hω
  have hInt_u₀ : Integrable (Y u₀) μ := by
    simpa only [Y, toEmpiricalL2_symm_zero, normalizedRademacherProcess_zero, sub_zero] using
      hY.integrable_sub u₀ 0
  have hmean_u₀ : ∫ ω, Y u₀ ω ∂μ = 0 := by
    simpa only [Y, toEmpiricalL2_symm_zero, normalizedRademacherProcess_zero, sub_zero] using
      hY.integral_sub_eq_zero u₀ 0
  have hres := lemma3_subgaussian_chaining hY hℱ_tb hℱ'_sub hℱ'_count hℱ'_dense h_lim
    (L := fun _ ↦ √(Fintype.card κ : ℝ)) (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (integrable_const _) h_lip hS_sub hu₀ hInt_u₀ hmean_u₀ hε h_int
  simpa only [integral_const, probReal_univ, one_smul] using hres

/-- Centering is necessary for the uncentered supremum form of the truncated chaining bound: on
$\mathcal{F} = S = [0, 1] \subseteq \mathbb{R}$ under `TauCeti.Probability.rademacherMeasure`, the
process $X_t(\omega) = 5 + t\omega$ satisfies $1$-sub-Gaussian increments, separability, total
boundedness, and $1$-Lipschitzness at $\varepsilon = 1$ with vanishing entropy integral, yet has
$\mathbb{E}[\sup_{t \in S} X_t] = 11 / 2 > 2$. -/
theorem not_lemma3_without_centering :
    ∃ (X : ℝ → ℝ → ℝ) (ℱ ℱ' S : Set ℝ) (L : ℝ → ℝ) (ε : ℝ),
      IsSubgaussianIncrementProcess X 1 TauCeti.Probability.rademacherMeasure ∧
      TotallyBounded ℱ ∧ ℱ' ⊆ ℱ ∧ ℱ'.Countable ∧ ℱ ⊆ closure ℱ' ∧
      (∀ᵐ ω ∂TauCeti.Probability.rademacherMeasure, ∀ t ∈ ℱ,
        Tendsto (fun s : ℝ ↦ X s ω) (𝓝[ℱ'] t) (𝓝 (X t ω))) ∧
      0 ≤ᵐ[TauCeti.Probability.rademacherMeasure] L ∧
      Integrable L TauCeti.Probability.rademacherMeasure ∧
      (∀ s ∈ ℱ, ∀ t ∈ ℱ, ∀ᵐ ω ∂TauCeti.Probability.rademacherMeasure,
        |X s ω - X t ω| ≤ L ω * dist s t) ∧
      S ⊆ ℱ ∧ S.Nonempty ∧ S.Nontrivial ∧ 0 ≤ ε ∧
      IntegrableOn
        (fun u : ℝ ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ)))
        (Set.Ioi ε) ∧
      ¬ (∫ ω, sSup ((fun t ↦ X t ω) '' S) ∂TauCeti.Probability.rademacherMeasure ≤
          2 * ε * ∫ ω, L ω ∂TauCeti.Probability.rademacherMeasure +
            12 * ∫ u in Set.Ioi ε,
              √(Real.log ((Metric.coveringNumber (Real.toNNReal u) ℱ).toNat : ℝ))) := by
  have hℱ_tb : TotallyBounded (Set.Icc (0 : ℝ) 1) := isCompact_Icc.totallyBounded
  obtain ⟨ℱ', hℱ'_sub, hℱ'_count, hℱ'_dense⟩ := hℱ_tb.isSeparable.exists_countable_dense_subset
  have hae_sign : ∀ᵐ ω ∂TauCeti.Probability.rademacherMeasure, |ω| = 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with ω hω
    rcases hω with rfl | rfl <;> norm_num
  have hdiam : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist s t ≤ (1 : ℝ) := by
    intro s hs t ht
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  refine ⟨fun t ω ↦ 5 + t * ω, Set.Icc 0 1, ℱ', Set.Icc 0 1, fun _ ↦ 1, 1, ?_, hℱ_tb,
    hℱ'_sub, hℱ'_count, hℱ'_dense, ?_, Eventually.of_forall fun _ ↦ zero_le_one,
    integrable_const 1, ?_, subset_rfl, ⟨0, left_mem_Icc.mpr zero_le_one⟩,
    ⟨0, left_mem_Icc.mpr zero_le_one, 1, right_mem_Icc.mpr zero_le_one, zero_ne_one⟩,
    zero_le_one, integrableOn_dudleyIntegrand_Ioi_of_totallyBounded hℱ_tb zero_lt_one, ?_⟩
  · refine ⟨fun t ↦ measurable_const.add (measurable_const.mul measurable_id), fun t s ↦ ?_⟩
    have hpar : NNReal.mk ((t - s) ^ 2) (sq_nonneg (t - s)) * 1 = (1 * nndist t s) ^ 2 :=
      NNReal.coe_injective <| by
        push_cast
        rw [mul_one, one_mul, Real.dist_eq, sq_abs]
    exact (hpar ▸ hasSubgaussianMGF_id_rademacherMeasure.const_mul (t - s)).congr
      (Eventually.of_forall fun ω ↦ by
        change (t - s) * ω = (5 + t * ω) - (5 + s * ω)
        ring)
  · exact Eventually.of_forall fun ω t _ ↦
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  · intro s _ t _
    filter_upwards [hae_sign] with ω hω
    rw [show (5 + s * ω) - (5 + t * ω) = (s - t) * ω by ring, abs_mul, hω, mul_one,
      one_mul, Real.dist_eq]
  · have hneg : sSup ((fun t : ℝ ↦ 5 + t * (-1 : ℝ)) '' Set.Icc (0 : ℝ) 1) = 5 := by
      refine IsGreatest.csSup_eq ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by norm_num⟩, ?_⟩
      rintro y ⟨t, ht, rfl⟩
      linarith [ht.1]
    have hpos : sSup ((fun t : ℝ ↦ 5 + t * (1 : ℝ)) '' Set.Icc (0 : ℝ) 1) = 6 := by
      refine IsGreatest.csSup_eq ⟨⟨1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩, ?_⟩
      rintro y ⟨t, ht, rfl⟩
      linarith [ht.2]
    have hlhs : ∫ ω, sSup ((fun t ↦ 5 + t * ω) '' Set.Icc (0 : ℝ) 1)
        ∂TauCeti.Probability.rademacherMeasure = 11 / 2 := by
      rw [TauCeti.Probability.integral_rademacherMeasure]
      simp only [smul_eq_mul]
      rw [hneg, hpos]
      norm_num
    have hrhs1 : ∫ _ : ℝ, (1 : ℝ) ∂TauCeti.Probability.rademacherMeasure = 1 := by
      rw [integral_const, probReal_univ, one_smul]
    have hint0 : ∫ u in Set.Ioi (1 : ℝ),
        √(Real.log ((Metric.coveringNumber (Real.toNNReal u) (Set.Icc (0 : ℝ) 1)).toNat : ℝ)) =
        0 := by
      refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      exact dudleyIntegrand_eq_zero_of_diam_le hdiam (Set.mem_Ioi.mp hu).le
    dsimp only
    rw [hlhs, hrhs1, hint0]
    norm_num

end ApplicationsAndSharpness

end Papers.arxiv_2211_17155
