module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v3),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00081.MarkovPrelims

import Mathlib.Probability.BorelCantelli
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Almost-Sure and Distributional Convergence of Markov-Modulated Discounted Series

Building on `Papers.«arxiv-2202.00081».MarkovPrelims`, this module establishes the three-way
convergence equivalence for Markov-modulated discounted reward series
$\sum_{t=0}^{n-1} \gamma^t X_{K_t, t}$ with $\gamma \in (0, 1)$ under standard Lean axioms:
1. Weak convergence of the partial-sum laws, almost-sure convergence of `modulatedPartialSum`, and
   finiteness of $\mathbb{E}[\log^+ |X_{l,t}|]$ for all accessible essential states `l`
   (`tfae_modulatedPartialSum` and `tfae_modulatedPartialSum_canonical`).
2. Equivalence between almost-sure convergence and almost-sure absolute convergence
   (`ae_summable_norm_modulatedPartialSum_iff`).

## Main declarations

* `Papers.«arxiv-2202.00081».tfae_modulatedPartialSum`,
  `Papers.«arxiv-2202.00081».tfae_modulatedPartialSum_canonical`,
  `Papers.«arxiv-2202.00081».ae_summable_norm_modulatedPartialSum_iff`.

## Source correspondence

* `on_solutions_to_distributional_bellmann_equations_arxiv.tex`,
  Section 3.1: `\label{prop:distribution_almost_sure}`.

## Formalization notes

* In `arXiv:2202.00081v3` (Section 3.1), the proof of the convergence equivalence states that one
  may reduce without loss of generality to $(K_t)_t$ being irreducible and asserts that if an
  accessible essential state $l$ has $\mathbb{E}[\log^+|X_{lt}|] = \infty$, then
  $\mathbb{P}[\limsup_t \{|\gamma^t X_{K_t, t}|^{1/t} > \tilde{C}\}] = 1$ and $S_n$ diverges
  almost surely. For reducible chains whose initial law $\nu_0$ also charges another closed class,
  $0 < \mathbb{P}[\exists t, K_t = l] < 1$ and $S_n$ can converge on the complementary event with
  positive probability (`not_ae_exists_lt_mul_abs_reducible_witness`). The main equivalence remains
  valid because conditioning on $\{\exists t, K_t = l\}$ yields almost-sure divergence there
  (`ae_exists_eq_imp_forall_pos_exists_lt_mul_abs`) and prevents weak convergence.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_00081

/-! ### Main convergence equivalence (`TFAE`) -/

section MainEquivalence

variable {κ : Type*} [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

private abbrev canonPartialSum (γ : ℝ) (n : ℕ) : MarkovModulatedSpace κ → ℝ :=
  modulatedPartialSum γ (fun t z ↦ z.1 t) (fun l t z ↦ z.2 (l, t)) n

private lemma measurable_canonPartialSum (γ : ℝ) (n : ℕ) :
    Measurable (canonPartialSum (κ := κ) γ n) :=
  measurable_modulatedPartialSum (fun t ↦ (measurable_pi_apply t).comp measurable_fst)
    (fun l t ↦ (measurable_pi_apply (l, t)).comp measurable_snd) n

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
private lemma measurableSet_exists_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ) (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {ω : Ω | ∃ s : ℝ, Tendsto (fun n ↦ f n ω) atTop (𝓝 s)} := by
  have heq : {ω : Ω | ∃ s : ℝ, Tendsto (fun n ↦ f n ω) atTop (𝓝 s)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
        {ω : Ω | dist (f m ω) (f n ω) < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    have hcauchy : (∃ s : ℝ, Tendsto (fun n ↦ f n ω) atTop (𝓝 s)) ↔
        CauchySeq (fun n ↦ f n ω) :=
      ⟨fun ⟨s, hs⟩ ↦ hs.cauchySeq, fun hc ↦ cauchySeq_tendsto_of_complete hc⟩
    rw [hcauchy, Metric.cauchySeq_iff]
    refine ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans hk⟩
  rw [heq]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (continuous_dist.measurable.comp ((hf m).prodMk (hf n))) measurable_const

private lemma ae_summable_norm_of_forall_accessible_essential
    {ν₀ : ProbabilityMeasure κ} {Q : κ → ProbabilityMeasure κ} {μ : κ → ProbabilityMeasure ℝ}
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hiii : ∀ l : κ, IsAccessible ν₀ Q l → IsEssential Q l →
      Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ)) :
    ∀ᵐ ω ∂markovModulatedMeasure ν₀ Q μ,
      Summable (fun t : ℕ ↦ γ ^ t * |ω.2 (ω.1 t, t)|) := by
  classical
  have := Fintype.ofFinite κ
  set P := markovModulatedMeasure ν₀ Q μ
  have hlog_inv : 0 < Real.log (1 / γ) := by
    rw [one_div]; exact Real.log_pos ((one_lt_inv₀ hγ₀).mpr hγ₁)
  let c : ℝ := (1 / 2) * Real.log (1 / γ)
  have hc_pos : 0 < c := by positivity
  let c_tilde : ℝ := Real.log (1 / γ) - c
  have hct_pos : 0 < c_tilde := by simp only [c_tilde, c]; linarith
  let B : ℕ → Set (MarkovModulatedSpace κ) :=
    fun t ↦ {ω | IsAccessible ν₀ Q (ω.1 (t + 1)) ∧ IsEssential Q (ω.1 (t + 1)) ∧
      Real.exp (-c * ((t + 1 : ℕ) : ℝ)) ≤ γ ^ (t + 1) * |ω.2 (ω.1 (t + 1), t + 1)|}
  have hterm_law : ∀ (l : κ) (t : ℕ),
      HasLaw (fun ω : MarkovModulatedSpace κ ↦ ω.2 (l, t)) (μ l : Measure ℝ) P := fun l t ↦ by
    refine ⟨(measurable_pi_apply (l, t)).comp measurable_snd |>.aemeasurable, ?_⟩
    rw [show (fun ω : MarkovModulatedSpace κ ↦ ω.2 (l, t)) =
        (fun x : (κ × ℕ) → ℝ ↦ x (l, t)) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply (l, t)) measurable_snd]
    simp [P, markovModulatedMeasure_def, Measure.map_snd_prod, Measure.infinitePi_map_eval]
  have hB_le : ∀ (l : κ) (t : ℕ),
      P {ω | Real.exp (-c * ((t + 1 : ℕ) : ℝ)) ≤ γ ^ (t + 1) * |ω.2 (l, t + 1)|} ≤
        (μ l : Measure ℝ) {r : ℝ | c_tilde * ((t + 1 : ℕ) : ℝ) ≤ max (Real.log |r|) 0} := by
    intro l t
    have hmeas_set : MeasurableSet
        {r : ℝ | Real.exp (-c * ((t + 1 : ℕ) : ℝ)) ≤ γ ^ (t + 1) * |r|} :=
      measurableSet_le measurable_const (measurable_const.mul continuous_abs.measurable)
    have hmap_lhs : P {ω : MarkovModulatedSpace κ |
          Real.exp (-c * ((t + 1 : ℕ) : ℝ)) ≤ γ ^ (t + 1) * |ω.2 (l, t + 1)|} =
        (μ l : Measure ℝ) {r : ℝ | Real.exp (-c * ((t + 1 : ℕ) : ℝ)) ≤ γ ^ (t + 1) * |r|} := by
      have hm : Measurable (fun ω : MarkovModulatedSpace κ ↦ ω.2 (l, t + 1)) :=
        (measurable_pi_apply (l, t + 1)).comp measurable_snd
      rw [← (hterm_law l (t + 1)).map_eq, Measure.map_apply hm hmeas_set]
      rfl
    rw [hmap_lhs]
    refine measure_mono fun r hr ↦ ?_
    simp only [Set.mem_ofPred_eq] at hr ⊢
    have hγpow := pow_pos hγ₀ (t + 1)
    have hdiv : Real.exp (-c * ((t + 1 : ℕ) : ℝ)) / γ ^ (t + 1) ≤ |r| :=
      (div_le_iff₀ hγpow).mpr (by simpa [mul_comm] using hr)
    have hexp_eq : Real.exp (-c * ((t + 1 : ℕ) : ℝ)) / γ ^ (t + 1) =
        Real.exp (c_tilde * ((t + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_log hγpow, Real.log_pow, ← Real.exp_sub]
      congr 1
      have hlog_γ : - Real.log γ = Real.log (1 / γ) := by rw [one_div, Real.log_inv]
      simp only [c_tilde]
      calc -c * ((t + 1 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ) * Real.log γ
          = (-c + (- Real.log γ)) * ((t + 1 : ℕ) : ℝ) := by ring
        _ = (Real.log (1 / γ) - c) * ((t + 1 : ℕ) : ℝ) := by rw [hlog_γ]; ring
    rw [hexp_eq] at hdiv
    exact (by simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos _) hdiv : c_tilde * ((t + 1 : ℕ) : ℝ) ≤ Real.log |r|).trans
      (le_max_left _ _)
  let S_ae : Finset κ := Finset.univ.filter (fun l ↦ IsAccessible ν₀ Q l ∧ IsEssential Q l)
  have hsum_ne_top : (∑' t : ℕ, P (B t)) ≠ ⊤ := by
    have htsum_le : (∑' t : ℕ, P (B t)) ≤
        ∑ l ∈ S_ae, ∑' t : ℕ, (μ l : Measure ℝ)
          {r : ℝ | c_tilde * ((t + 1 : ℕ) : ℝ) ≤ max (Real.log |r|) 0} := by
      calc (∑' t : ℕ, P (B t))
          ≤ ∑' t : ℕ, ∑ l ∈ S_ae, (μ l : Measure ℝ)
              {r : ℝ | c_tilde * ((t + 1 : ℕ) : ℝ) ≤ max (Real.log |r|) 0} := by
            refine tsum_le_tsum fun t ↦ ?_
            have hsub : B t ⊆ ⋃ l ∈ S_ae,
                {ω : MarkovModulatedSpace κ |
                  Real.exp (-c * ((t + 1 : ℕ) : ℝ)) ≤ γ ^ (t + 1) * |ω.2 (l, t + 1)|} :=
              fun ω ⟨hacc, hess, hle⟩ ↦ Set.mem_biUnion
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc, hess⟩)
                (by simpa only [Set.mem_ofPred_eq] using hle)
            calc P (B t)
                ≤ P (⋃ l ∈ S_ae, {ω : MarkovModulatedSpace κ |
                    Real.exp (-c * ((t + 1 : ℕ) : ℝ)) ≤ γ ^ (t + 1) * |ω.2 (l, t + 1)|}) :=
                  measure_mono hsub
              _ ≤ ∑ l ∈ S_ae, P {ω : MarkovModulatedSpace κ |
                    Real.exp (-c * ((t + 1 : ℕ) : ℝ)) ≤ γ ^ (t + 1) * |ω.2 (l, t + 1)|} :=
                  measure_biUnion_finset_le _ _
              _ ≤ ∑ l ∈ S_ae, (μ l : Measure ℝ) {r : ℝ | c_tilde * ((t + 1 : ℕ) : ℝ) ≤
                    max (Real.log |r|) 0} :=
                  Finset.sum_le_sum fun l _ ↦ hB_le l t
        _ = ∑ l ∈ S_ae, ∑' t : ℕ, (μ l : Measure ℝ)
              {r : ℝ | c_tilde * ((t + 1 : ℕ) : ℝ) ≤ max (Real.log |r|) 0} :=
            Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)
    refine ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun l hl ↦ ?_).ne htsum_le
    obtain ⟨_, hacc, hess⟩ := Finset.mem_filter.mp hl
    have hlint : ∫⁻ r, ENNReal.ofReal (max (Real.log |r|) 0 / c_tilde) ∂(μ l : Measure ℝ) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r ↦
        div_nonneg (le_max_right _ _) hct_pos.le)).1 ((hiii l hacc hess).div_const c_tilde).2
    exact (tsum_measure_mul_succ_bounds (μ l : Measure ℝ) hct_pos).1.trans_lt hlint
  have hae_not_B : ∀ᵐ ω ∂P, ∀ᶠ t in atTop, ω ∉ B t := by
    have hae : ∀ᵐ ω ∂P, ω ∉ limsup B atTop := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_limsup_atTop_eq_zero hsum_ne_top
    filter_upwards [hae] with ω hω
    rw [limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      not_forall, not_exists] at hω
    exact eventually_atTop.2 hω
  filter_upwards [hae_not_B, Measure.quasiMeasurePreserving_fst.ae
    (ae_eventually_isAccessible_and_isEssential ν₀ Q)] with ω hnotB ⟨N₁, hN₁⟩
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hnotB
  set N := N₁ + N₂ + 1
  have hgeo : Summable (fun t : ℕ ↦ (Real.exp (-c)) ^ t) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ₀.le _) (abs_nonneg _))
    (fun t ↦ ?_) ((summable_nat_add_iff N).2 hgeo)
  have hge1 : N₁ ≤ t + N := by omega
  have hnot := hN₂ (t + N₁ + N₂) (by omega)
  have hlt : γ ^ (t + N) * |ω.2 (ω.1 (t + N), t + N)| <
      Real.exp (-c * ((t + N : ℕ) : ℝ)) := by
    by_contra! hle
    have hidx : t + N₁ + N₂ + 1 = t + N := by omega
    exact hnot ⟨hidx ▸ (hN₁ (t + N) hge1).1, hidx ▸ (hN₁ (t + N) hge1).2, hidx ▸ hle⟩
  exact hlt.le.trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
private lemma ae_tendsto_of_ae_summable_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {K : ℕ → Ω → κ} {X : κ → ℕ → Ω → ℝ}
    (hsumm : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ γ ^ t * |X (K t ω) t ω|)) :
    ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ modulatedPartialSum γ K X n ω) atTop (𝓝 s) := by
  filter_upwards [hsumm] with ω hω
  exact ⟨∑' t : ℕ, γ ^ t * X (K t ω) t ω, (hω.congr fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hγ₀ t)]).of_norm.hasSum.tendsto_sum_nat⟩

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
private lemma tendsto_weakly_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : ℝ} {K : ℕ → Ω → κ} {X : κ → ℕ → Ω → ℝ}
    (hS : ∀ n : ℕ, AEMeasurable (modulatedPartialSum γ K X n) P)
    (hconv : ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ modulatedPartialSum γ K X n ω) atTop (𝓝 s)) :
    ∃ η : ProbabilityMeasure ℝ,
      Tendsto (fun n ↦ (P.map (modulatedPartialSum γ K X n)).toProbabilityMeasure)
        atTop (𝓝 η) := by
  classical
  let Sm : ℕ → Ω → ℝ := fun n ↦ (hS n).mk (modulatedPartialSum γ K X n)
  have hSm_meas : ∀ n : ℕ, Measurable (Sm n) := fun n ↦ (hS n).measurable_mk
  have hae_eq : ∀ᵐ ω ∂P, ∀ n : ℕ, modulatedPartialSum γ K X n ω = Sm n ω :=
    ae_all_iff.2 fun n ↦ (hS n).ae_eq_mk
  let E : Set Ω := {ω | ∃ s : ℝ, Tendsto (fun n ↦ Sm n ω) atTop (𝓝 s)}
  have hE_meas := measurableSet_exists_tendsto Sm hSm_meas
  let Sinf : Ω → ℝ := fun ω ↦ if h : ω ∈ E then Classical.choose h else 0
  have hSinf_meas : Measurable Sinf :=
    measurable_of_tendsto_metrizable (fun n ↦ (hSm_meas n).indicator hE_meas)
      (tendsto_pi_nhds.2 fun ω ↦ by
        by_cases hω : ω ∈ E
        · rw [show (fun i ↦ E.indicator (Sm i) ω) = fun i ↦ Sm i ω from
            funext fun i ↦ Set.indicator_of_mem hω (Sm i)]
          simpa only [Sinf, dite_eq_left hω] using Classical.choose_spec hω
        · rw [show (fun i ↦ E.indicator (Sm i) ω) = fun _ ↦ 0 from
            funext fun i ↦ Set.indicator_of_notMem hω (Sm i)]
          simp only [Sinf, dite_eq_right hω]
          exact tendsto_const_nhds)
  have hae_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ modulatedPartialSum γ K X n ω) atTop (𝓝 (Sinf ω)) := by
    filter_upwards [hconv, hae_eq] with ω ⟨s, hs⟩ heq
    have hωE : ω ∈ E := ⟨s, hs.congr heq⟩
    have hspec : Tendsto (fun n ↦ Sm n ω) atTop (𝓝 (Sinf ω)) := by
      simpa [Sinf, dite_eq_left hωE] using Classical.choose_spec hωE
    exact hspec.congr fun n ↦ (heq n).symm
  refine ⟨(P.map Sinf).toProbabilityMeasure,
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_⟩
  have hint_tendsto : Tendsto (fun n ↦ ∫ ω, f (modulatedPartialSum γ K X n ω) ∂P)
      atTop (𝓝 (∫ ω, f (Sinf ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (f.continuous.measurable.comp_aemeasurable (hS n)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _) ?_
    filter_upwards [hae_lim] with ω hω
    exact (f.continuous.tendsto (Sinf ω)).comp hω
  refine hint_tendsto.congr' (Eventually.of_forall fun n ↦ ?_) |>.trans_eq ?_
  · simp only [Measure.coe_toProbabilityMeasure]
    rw [integral_map (hS n) f.continuous.aestronglyMeasurable]
  · simp only [Measure.coe_toProbabilityMeasure]
    rw [integral_map hSinf_meas.aemeasurable f.continuous.aestronglyMeasurable]

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
private lemma not_integrable_posLog_symm {μ : ProbabilityMeasure ℝ}
    (hlog : ¬ Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ : Measure ℝ)) :
    ¬ Integrable (fun x : ℝ ↦ max (Real.log |x|) 0)
      (((μ : Measure ℝ).prod (μ : Measure ℝ)).map (fun q : ℝ × ℝ ↦ q.1 - q.2)) := by
  intro hint
  let f : ℝ → ℝ := fun x ↦ max (Real.log |x|) 0
  have hf_meas : Measurable f :=
    (Real.measurable_log.comp continuous_abs.measurable).max measurable_const
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := fun x ↦ le_max_right _ _
  have hfin := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nonneg)).1 hint.2
  have hsub_meas : Measurable (fun q : ℝ × ℝ ↦ q.1 - q.2) := measurable_fst.sub measurable_snd
  have hmap_lint := lintegral_map (ENNReal.continuous_ofReal.measurable.comp hf_meas)
    hsub_meas (μ := (μ : Measure ℝ).prod (μ : Measure ℝ))
  change ∫⁻ a : ℝ, (ENNReal.ofReal ∘ f) a
      ∂((μ : Measure ℝ).prod (μ : Measure ℝ)).map (fun q : ℝ × ℝ ↦ q.1 - q.2) < ⊤ at hfin
  rw [hmap_lint] at hfin
  let g : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (f (x - y))
  have hg_meas : Measurable (Function.uncurry g) :=
    ENNReal.continuous_ofReal.measurable.comp (hf_meas.comp (measurable_fst.sub measurable_snd))
  change ∫⁻ z : ℝ × ℝ, Function.uncurry g z
      ∂((μ : Measure ℝ).prod (μ : Measure ℝ)) < ⊤ at hfin
  rw [lintegral_prod_symm (Function.uncurry g) hg_meas.aemeasurable] at hfin
  obtain ⟨y₀, hy₀⟩ := (ae_lt_top (Measurable.lintegral_prod_left hg_meas) hfin.ne).exists
  let M₀ : ℝ := max (Real.log (2 * |y₀| + 1)) 0 + Real.log 2
  have hM₀_nonneg : 0 ≤ M₀ := add_nonneg (le_max_right _ _) (Real.log_nonneg (by norm_num))
  have hpt : ∀ x : ℝ, f x ≤ M₀ + f (x - y₀) := fun x ↦ by
    by_cases hx : |x| ≤ 2 * |y₀| + 1
    · have h1 : f x ≤ max (Real.log (2 * |y₀| + 1)) 0 := by
        by_cases hx1 : |x| ≤ 1
        · simp only [f, max_eq_right (Real.log_nonpos (abs_nonneg x) hx1), le_max_right]
        · push Not at hx1
          exact max_le_max (Real.log_le_log (zero_lt_one.trans hx1) hx) le_rfl
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), hf_nonneg (x - y₀)]
    · push Not at hx
      have hx_gt1 : 1 < |x| := lt_of_le_of_lt (by linarith [abs_nonneg y₀]) hx
      have htri : |x| ≤ |x - y₀| + |y₀| := by simpa [sub_add_cancel] using abs_add_le (x - y₀) y₀
      have hsub_pos : 0 < |x - y₀| := by linarith [abs_nonneg y₀]
      have hlog_le : Real.log |x| ≤ Real.log 2 + Real.log |x - y₀| := by
        have h := Real.log_le_log (zero_lt_one.trans hx_gt1) (by linarith : |x| ≤ 2 * |x - y₀|)
        rwa [Real.log_mul two_ne_zero hsub_pos.ne'] at h
      rw [show f x = Real.log |x| from max_eq_left (Real.log_nonneg hx_gt1.le)]
      linarith [le_max_left (Real.log |x - y₀|) 0, le_max_right (Real.log (2 * |y₀| + 1)) 0]
  have hlint_x : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure ℝ) < ⊤ := by
    have hmono : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure ℝ) ≤
        ∫⁻ x, (ENNReal.ofReal M₀ + ENNReal.ofReal (f (x - y₀))) ∂(μ : Measure ℝ) :=
      lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal (hpt x)).trans_eq
        (ENNReal.ofReal_add hM₀_nonneg (hf_nonneg _))
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at hmono
    exact lt_of_le_of_lt hmono (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hy₀⟩)
  exact hlog ⟨hf_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nonneg)).2 hlint_x⟩

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
private lemma map_prod_infinitePi_eq_infinitePi_prod {ι : Type*}
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi ν).prod (Measure.infinitePi ν)).map
        (fun q : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ (q.1 i, q.2 i)) =
      Measure.infinitePi (fun i ↦ (ν i).prod (ν i)) := by
  classical
  have hm : Measurable (fun q : (ι → ℝ) × (ι → ℝ) ↦ fun i ↦ (q.1 i, q.2 i)) :=
    measurable_pi_iff.2 fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine Measure.eq_infinitePi (fun i ↦ (ν i).prod (ν i)) fun s C hC ↦ ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ ↦ hC i)]
  let res : (ι → ℝ) → (s → ℝ) := s.restrict
  let e := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ s).symm
  have hpre : (fun (q : (ι → ℝ) × (ι → ℝ)) i ↦ (q.1 i, q.2 i)) ⁻¹' Set.pi s C =
      (e ∘ Prod.map res res) ⁻¹' (Set.univ.pi fun i : s ↦ C i) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, forall_true_left,
      Function.comp_apply, Prod.map_apply]
    exact ⟨fun h ⟨a, ha⟩ ↦ h a ha, fun h a ha ↦ h ⟨a, ha⟩⟩
  have hm_res_single : Measurable res :=
    measurable_pi_iff.2 fun i : s ↦ measurable_pi_apply i.1
  have hm_res : Measurable (Prod.map res res) := hm_res_single.prodMap hm_res_single
  rw [hpre, ← Measure.map_apply (e.measurable.comp hm_res) (.univ_pi fun i : s ↦ hC i.1),
    ← Measure.map_map e.measurable hm_res,
    ← Measure.map_prod_map (Measure.infinitePi ν) (Measure.infinitePi ν)
      hm_res_single hm_res_single]
  dsimp only [res]
  rw [Measure.infinitePi_map_restrict ν (I := s),
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ s
      (fun i : s ↦ ν i.1) (fun i : s ↦ ν i.1)).symm).map_eq, Measure.pi_pi]
  exact Finset.prod_coe_sort s (fun i ↦ ((ν i).prod (ν i)) (C i))

private lemma symm_root_test_liminf {ν₀ : ProbabilityMeasure κ} {Q : κ → ProbabilityMeasure κ}
    {μ : κ → ProbabilityMeasure ℝ} {l : κ} {γ : ℝ} (hess : IsEssential Q l)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hlog : ¬ Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ))
    {C : ℝ} (hC : 0 < C) :
    (1 / 2 : ℝ≥0∞) * markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)
        {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} ≤
      liminf (fun n : ℕ ↦
        ((markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)).prod
          ((Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ))).prod
           (Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ)))))
          {u | 2 * C < |∑ t ∈ Finset.range n, γ ^ t * (u.2.1 (u.1 t, t) - u.2.2 (u.1 t, t))|})
        atTop := by
  let μ_sym : κ → ProbabilityMeasure ℝ := fun j ↦
    ⟨((μ j : Measure ℝ).prod (μ j : Measure ℝ)).map (fun q : ℝ × ℝ ↦ q.1 - q.2),
      ⟨by rw [Measure.map_apply_of_aemeasurable (f := fun q : ℝ × ℝ ↦ q.1 - q.2)
        (measurable_fst.sub measurable_snd).aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
  set P_K := markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)
  set P_X := Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ))
  set P_sym := P_K.prod (P_X.prod P_X)
  let Φ_sym : (ℕ → κ) × (((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) → MarkovModulatedSpace κ :=
    Prod.map id (fun q : ((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ) ↦ fun p ↦ q.1 p - q.2 p)
  have hΦ_sym_meas : Measurable Φ_sym := measurable_id.prodMap (measurable_pi_iff.2 fun p ↦
    ((measurable_pi_apply p).comp measurable_fst).sub ((measurable_pi_apply p).comp measurable_snd))
  have hmap_pair := map_prod_infinitePi_eq_infinitePi_prod (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ))
  have hmap_sym : P_sym.map Φ_sym = markovModulatedMeasure ν₀ Q μ_sym := by
    let g_sub : ((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ) → ((κ × ℕ) → ℝ) := fun q p ↦ q.1 p - q.2 p
    have hm_sub : Measurable g_sub := measurable_pi_iff.2 fun p ↦
      ((measurable_pi_apply p).comp measurable_fst).sub
        ((measurable_pi_apply p).comp measurable_snd)
    have hmap_p := Measure.map_prod_map P_K (P_X.prod P_X) measurable_id hm_sub
    change (P_K.prod (P_X.prod P_X)).map (Prod.map id g_sub) = markovModulatedMeasure ν₀ Q μ_sym
    rw [← hmap_p, Measure.map_id, markovModulatedMeasure_def]
    congr 1
    have hm_pair : Measurable (fun (q : ((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) (p : κ × ℕ) ↦
        (q.1 p, q.2 p)) :=
      measurable_pi_iff.2 fun p ↦
        ((measurable_pi_apply p).comp measurable_fst).prodMk
          ((measurable_pi_apply p).comp measurable_snd)
    have hm_sub_pair : Measurable (fun q : ℝ × ℝ ↦ q.1 - q.2) :=
      measurable_fst.sub measurable_snd
    have hm_diff : Measurable (fun (z : (κ × ℕ) → ℝ × ℝ) (p : κ × ℕ) ↦ (z p).1 - (z p).2) :=
      measurable_pi_iff.2 fun p ↦ hm_sub_pair.comp (measurable_pi_apply p)
    rw [show g_sub = (fun (z : (κ × ℕ) → ℝ × ℝ) p ↦ (z p).1 - (z p).2) ∘
        (fun q p ↦ (q.1 p, q.2 p)) from rfl,
      ← Measure.map_map hm_diff hm_pair, hmap_pair,
      Measure.infinitePi_map_pi _ fun _ ↦ hm_sub_pair]
    rfl
  have hm_root := measurableSet_rootTestEvent l γ
  let U : Set ((ℕ → κ) × (((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ))) :=
    Φ_sym ⁻¹' {ω : MarkovModulatedSpace κ |
      (∃ t₀ : ℕ, ω.1 t₀ = l) → ∀ M > 0, ∃ t : ℕ, M < γ ^ t * |ω.2 (ω.1 t, t)|}
  have hae_sym_prod : ∀ᵐ u ∂P_sym, u ∈ U := by
    have hae := ae_exists_eq_imp_forall_pos_exists_lt_mul_abs
      (ν₀ := ν₀) (Q := Q) (μ := μ_sym) hess hγ₀ hγ₁ (not_integrable_posLog_symm hlog)
    rw [← hmap_sym] at hae
    exact ae_of_ae_map hΦ_sym_meas.aemeasurable hae
  have hae_k : ∀ᵐ k ∂P_K, (∃ t₀ : ℕ, k t₀ = l) →
      ∀ᵐ q ∂(P_X.prod P_X), ∀ M > 0, ∃ t : ℕ, M < γ ^ t * |q.1 (k t, t) - q.2 (k t, t)| := by
    have hm_u : MeasurableSet U := hm_root.preimage hΦ_sym_meas
    have hnull_u : (P_K.prod (P_X.prod P_X)) Uᶜ = 0 := ae_iff.mp hae_sym_prod
    rw [Measure.prod_apply hm_u.compl,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hm_u.compl)] at hnull_u
    filter_upwards [hnull_u] with k hk
    have hk' : ∀ᵐ q ∂(P_X.prod P_X), q ∈ Prod.mk k ⁻¹' U := ae_iff.mpr hk
    intro hhit
    filter_upwards [hk'] with q hq
    exact hq hhit
  have hfibre : ∀ k : ℕ → κ,
      (∀ᵐ q ∂(P_X.prod P_X), ∀ M > 0, ∃ t : ℕ, M < γ ^ t * |q.1 (k t, t) - q.2 (k t, t)|) →
      (1 / 2 : ℝ≥0∞) ≤ liminf (fun n : ℕ ↦ (P_X.prod P_X)
        {q | 2 * C < |∑ t ∈ Finset.range n, γ ^ t * (q.1 (k t, t) - q.2 (k t, t))|}) atTop := by
    intro k hk_ae
    let Z : ℕ → (((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) → ℝ :=
      fun t q ↦ γ ^ t * (q.1 (k t, t) - q.2 (k t, t))
    have hZ_meas : ∀ t : ℕ, Measurable (Z t) := fun t ↦ measurable_const.mul
      (((measurable_pi_apply (k t, t)).comp measurable_fst).sub
        ((measurable_pi_apply (k t, t)).comp measurable_snd))
    have hZ_symm : ∀ t : ℕ,
        IdentDistrib (Z t) (fun q ↦ -Z t q) (P_X.prod P_X) (P_X.prod P_X) := fun t ↦ by
      refine ⟨(hZ_meas t).aemeasurable, (hZ_meas t).neg.aemeasurable, ?_⟩
      rw [show (fun q ↦ -Z t q) = Z t ∘ Prod.swap from by ext q; simp [Z]; ring,
        ← Measure.map_map (hZ_meas t) measurable_swap, Measure.measurePreserving_swap.map_eq]
    have hZ_indep : iIndepFun Z (P_X.prod P_X) := by
      have hm_pair : Measurable (fun (q : ((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) (p : κ × ℕ) ↦
          (q.1 p, q.2 p)) :=
        measurable_pi_iff.2 fun p ↦
          ((measurable_pi_apply p).comp measurable_fst).prodMk
            ((measurable_pi_apply p).comp measurable_snd)
      have hpairs : iIndepFun (fun (p : κ × ℕ) (q : ((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) ↦
          (q.1 p, q.2 p)) (P_X.prod P_X) := by
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro S sets hsets
        have heq : (⋂ p ∈ S, (fun (q : ((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) ↦ (q.1 p, q.2 p)) ⁻¹'
            sets p) =
            (fun (q : ((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) (p : κ × ℕ) ↦ (q.1 p, q.2 p)) ⁻¹'
              (Set.pi S sets) := by
          ext q; simp
        rw [heq, ← Measure.map_apply hm_pair (.pi S.countable_toSet hsets), hmap_pair,
          Measure.infinitePi_pi _ hsets]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [← Measure.infinitePi_map_eval (fun p' : κ × ℕ ↦ (μ p'.1 : Measure ℝ).prod
          (μ p'.1 : Measure ℝ)) p, ← hmap_pair, Measure.map_map (measurable_pi_apply p) hm_pair,
          Measure.map_apply ((measurable_pi_apply p).comp hm_pair) (hsets p hp)]
        rfl
      exact (hpairs.precomp (fun t₁ t₂ h ↦ (Prod.ext_iff.mp h).2)).comp
        (fun t r ↦ γ ^ t * (r.1 - r.2))
        (fun t ↦ measurable_const.mul (measurable_fst.sub measurable_snd))
    let E : ℕ → Set (((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) :=
      fun n ↦ {q | ∃ m ≤ n, 2 * C < ‖∑ t ∈ Finset.range m, Z t q‖}
    have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ by
      have heqE : E n = ⋃ m ∈ Finset.range (n + 1),
          {q | 2 * C < ‖∑ t ∈ Finset.range m, Z t q‖} := by
        ext q; simp only [E, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
        exact ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, by omega, h⟩, fun ⟨m, hm, h⟩ ↦ ⟨m, by omega, h⟩⟩
      rw [heqE]
      exact Finset.measurableSet_biUnion (Finset.range (n + 1)) fun m _ ↦
        measurableSet_lt measurable_const
          (continuous_norm.measurable.comp (Finset.measurable_sum (Finset.range m)
            fun t _ ↦ hZ_meas t))
    have hE_union : (P_X.prod P_X) (⋃ n : ℕ, E n) = 1 := by
      have hae_u : ∀ᵐ q ∂(P_X.prod P_X), q ∈ ⋃ n : ℕ, E n := by
        filter_upwards [hk_ae] with q hq
        obtain ⟨t, ht⟩ := hq (4 * C) (by positivity)
        have hnorm := norm_sub_le (∑ s ∈ Finset.range (t + 1), Z s q)
          (∑ s ∈ Finset.range t, Z s q)
        rw [Finset.sum_range_succ_sub_sum] at hnorm
        have hZ_norm : ‖Z t q‖ = γ ^ t * |q.1 (k t, t) - q.2 (k t, t)| := by
          simp only [Z, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hγ₀ t)]
        simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
        by_cases h1 : 2 * C < ‖∑ s ∈ Finset.range (t + 1), Z s q‖
        · exact ⟨t + 1, t + 1, le_rfl, h1⟩
        · exact ⟨t, t, le_rfl, by linarith⟩
      exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion hE_meas)).1 (ae_iff.mp hae_u)
    have hE_lim : Tendsto (fun n : ℕ ↦ (P_X.prod P_X) (E n)) atTop (𝓝 1) := by
      have hE_mono : Monotone E := fun _ _ hn q ⟨m, hm, hlt⟩ ↦ ⟨m, hm.trans hn, hlt⟩
      rw [← hE_union]
      exact tendsto_measure_iUnion_atTop hE_mono
    have hlevy : ∀ n : ℕ, (1 / 2 : ℝ≥0∞) * (P_X.prod P_X) (E n) ≤
        (P_X.prod P_X) {q | 2 * C < |∑ t ∈ Finset.range n, Z t q|} := fun n ↦ by
      have hENN := ENNReal.ofReal_le_ofReal (by
        simpa [E, Real.norm_eq_abs] using levy_symmetrization_nat hZ_symm hZ_indep n (2 * C))
      rw [ENNReal.ofReal_mul (by norm_num)] at hENN
      simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hENN
      rwa [show ENNReal.ofReal 2⁻¹ = (1 / 2 : ℝ≥0∞) by
        rw [ENNReal.ofReal_inv_of_pos zero_lt_two]; norm_num] at hENN
    have hhalf_lim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) * (P_X.prod P_X) (E n))
        atTop (𝓝 (1 / 2 : ℝ≥0∞)) := by
      simpa only [mul_one] using
        ENNReal.Tendsto.const_mul hE_lim (a := (1 / 2 : ℝ≥0∞)) (Or.inl (by norm_num))
    exact hhalf_lim.liminf_eq ▸ liminf_le_liminf (Eventually.of_forall hlevy)
  have hS_sym_meas : ∀ n : ℕ, MeasurableSet
      {u : (ℕ → κ) × (((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) |
        2 * C < |∑ t ∈ Finset.range n, γ ^ t * (u.2.1 (u.1 t, t) - u.2.2 (u.1 t, t))|} := fun n ↦ by
    rw [show {u : (ℕ → κ) × (((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) |
        2 * C < |∑ t ∈ Finset.range n, γ ^ t * (u.2.1 (u.1 t, t) - u.2.2 (u.1 t, t))|} =
        Φ_sym ⁻¹' {ω : MarkovModulatedSpace κ | 2 * C < |canonPartialSum γ n ω|} from by
      ext u; simp [Φ_sym, canonPartialSum, modulatedPartialSum_def]]
    exact hΦ_sym_meas (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_canonPartialSum γ n)))
  let f : ℕ → (ℕ → κ) → ℝ≥0∞ := fun n k ↦ (P_X.prod P_X)
    {q | 2 * C < |∑ t ∈ Finset.range n, γ ^ t * (q.1 (k t, t) - q.2 (k t, t))|}
  have hprod_eq : ∀ n : ℕ, P_sym {u | 2 * C <
      |∑ t ∈ Finset.range n, γ ^ t * (u.2.1 (u.1 t, t) - u.2.2 (u.1 t, t))|} =
      ∫⁻ k, f n k ∂P_K := fun n ↦ Measure.prod_apply (hS_sym_meas n)
  simp_rw [hprod_eq]
  have hH_meas : MeasurableSet {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun t₀ ↦
      (measurableSet_singleton l).preimage (measurable_pi_apply t₀)
  have hind_le : ∀ᵐ k ∂P_K,
      {k' : ℕ → κ | ∃ t₀ : ℕ, k' t₀ = l}.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) k ≤
        liminf (fun n ↦ f n k) atTop := by
    filter_upwards [hae_k] with k hk
    by_cases hhit : ∃ t₀ : ℕ, k t₀ = l
    · rw [Set.indicator_of_mem hhit]; exact hfibre k (hk hhit)
    · rw [Set.indicator_of_notMem hhit]; exact bot_le
  calc (1 / 2 : ℝ≥0∞) * P_K {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l}
      = ∫⁻ k, {k' : ℕ → κ | ∃ t₀ : ℕ, k' t₀ = l}.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) k ∂P_K := by
        rw [lintegral_indicator_const hH_meas, mul_comm]
    _ ≤ ∫⁻ k, liminf (fun n ↦ f n k) atTop ∂P_K := lintegral_mono_ae hind_le
    _ ≤ liminf (fun n ↦ ∫⁻ k, f n k ∂P_K) atTop :=
        lintegral_liminf_le fun n ↦ measurable_measure_prodMk_left (hS_sym_meas n)

private lemma forall_accessible_essential_of_tendsto_weakly_canonical
    {ν₀ : ProbabilityMeasure κ} {Q : κ → ProbabilityMeasure κ} {μ : κ → ProbabilityMeasure ℝ}
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (htend : ∃ η : ProbabilityMeasure ℝ,
      Tendsto (fun n ↦ ((markovModulatedMeasure ν₀ Q μ).map
        (canonPartialSum γ n)).toProbabilityMeasure) atTop (𝓝 η)) :
    ∀ l : κ, IsAccessible ν₀ Q l → IsEssential Q l →
      Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ) := by
  have := Fintype.ofFinite κ
  obtain ⟨η, hη⟩ := htend
  by_contra! hnot
  obtain ⟨l, hacc, hess, hlog⟩ := hnot
  set P_K := markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)
  set P_X := Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ))
  set P_sym := P_K.prod (P_X.prod P_X)
  have hhit_pos : 0 < P_K {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} := by
    have h := hittingAfter_ne_top_pos_of_isAccessible hacc
      ((isEssential_iff_isRecurrent Q l).mp hess)
    rwa [show {w : ℕ → κ | hittingAfter (fun n x ↦ x n) {l} 0 w ≠ ⊤} =
      {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} from by ext k; simp [hittingAfter_eq_top_iff]] at h
  have hε_pos : 0 < (1 / 8 : ℝ≥0∞) * P_K {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} :=
    ENNReal.mul_pos (by norm_num) hhit_pos.ne'
  obtain ⟨R, hR⟩ := ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto hη (0 : ℝ) hε_pos
  let C : ℝ := max (R : ℝ) 1
  have hC_pos : 0 < C := by positivity
  have htwo_copy : ∀ n : ℕ,
      P_sym {u | 2 * C < |∑ t ∈ Finset.range n, γ ^ t * (u.2.1 (u.1 t, t) - u.2.2 (u.1 t, t))|} ≤
        2 * (markovModulatedMeasure ν₀ Q μ) {ω | C < |canonPartialSum γ n ω|} := by
    intro n
    let π₁ : (ℕ → κ) × (((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) → MarkovModulatedSpace κ :=
      fun u ↦ (u.1, u.2.1)
    let π₂ : (ℕ → κ) × (((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) → MarkovModulatedSpace κ :=
      fun u ↦ (u.1, u.2.2)
    have hmp₁ : MeasurePreserving π₁ P_sym (markovModulatedMeasure ν₀ Q μ) :=
      ⟨measurable_fst.prodMk (measurable_fst.comp measurable_snd), by
        change (P_K.prod (P_X.prod P_X)).map (Prod.map id Prod.fst) = markovModulatedMeasure ν₀ Q μ
        rw [← Measure.map_prod_map P_K (P_X.prod P_X) measurable_id measurable_fst,
          Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul, markovModulatedMeasure_def]⟩
    have hmp₂ : MeasurePreserving π₂ P_sym (markovModulatedMeasure ν₀ Q μ) :=
      ⟨measurable_fst.prodMk (measurable_snd.comp measurable_snd), by
        change (P_K.prod (P_X.prod P_X)).map (Prod.map id Prod.snd) = markovModulatedMeasure ν₀ Q μ
        rw [← Measure.map_prod_map P_K (P_X.prod P_X) measurable_id measurable_snd,
          Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul, markovModulatedMeasure_def]⟩
    let B_can : Set (MarkovModulatedSpace κ) := {ω | C < |canonPartialSum γ n ω|}
    have hB_meas : MeasurableSet B_can :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_canonPartialSum γ n))
    have hsub : {u : (ℕ → κ) × (((κ × ℕ) → ℝ) × ((κ × ℕ) → ℝ)) |
        2 * C < |∑ t ∈ Finset.range n, γ ^ t * (u.2.1 (u.1 t, t) - u.2.2 (u.1 t, t))|} ⊆
        (π₁ ⁻¹' B_can) ∪ (π₂ ⁻¹' B_can) := by
      intro u hu
      simp only [Set.mem_ofPred_eq] at hu
      rw [show (∑ t ∈ Finset.range n, γ ^ t * (u.2.1 (u.1 t, t) - u.2.2 (u.1 t, t))) =
          canonPartialSum γ n (π₁ u) - canonPartialSum γ n (π₂ u) from by
        simp only [canonPartialSum, modulatedPartialSum_def, π₁, π₂, mul_sub,
          Finset.sum_sub_distrib]] at hu
      have htri := abs_sub (canonPartialSum γ n (π₁ u)) (canonPartialSum γ n (π₂ u))
      by_cases h1 : C < |canonPartialSum γ n (π₁ u)|
      · exact Or.inl h1
      · exact Or.inr (by simp only [Set.mem_preimage, B_can, Set.mem_ofPred_eq]; linarith)
    calc P_sym {u | 2 * C < |∑ t ∈ Finset.range n, γ ^ t * (u.2.1 (u.1 t, t) - u.2.2 (u.1 t, t))|}
        ≤ P_sym ((π₁ ⁻¹' B_can) ∪ (π₂ ⁻¹' B_can)) := measure_mono hsub
      _ ≤ P_sym (π₁ ⁻¹' B_can) + P_sym (π₂ ⁻¹' B_can) := measure_union_le _ _
      _ = 2 * (markovModulatedMeasure ν₀ Q μ) B_can := by
          rw [hmp₁.measure_preimage hB_meas.nullMeasurableSet,
            hmp₂.measure_preimage hB_meas.nullMeasurableSet, two_mul]
  let L_can := liminf (fun n : ℕ ↦ (markovModulatedMeasure ν₀ Q μ)
    {ω | C < |canonPartialSum γ n ω|}) atTop
  have hliminf_can : (1 / 4 : ℝ≥0∞) * P_K {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} ≤ L_can := by
    have h1 := symm_root_test_liminf (ν₀ := ν₀) (Q := Q) (μ := μ) hess hγ₀ hγ₁ hlog hC_pos
    have h2 : liminf (fun n : ℕ ↦ P_sym
        {u | 2 * C < |∑ t ∈ Finset.range n, γ ^ t * (u.2.1 (u.1 t, t) - u.2.2 (u.1 t, t))|})
        atTop ≤
        liminf (fun n : ℕ ↦ 2 * (markovModulatedMeasure ν₀ Q μ)
          {ω | C < |canonPartialSum γ n ω|}) atTop :=
      liminf_le_liminf (Eventually.of_forall htwo_copy)
    have h3 : liminf (fun n : ℕ ↦ 2 * (markovModulatedMeasure ν₀ Q μ)
        {ω | C < |canonPartialSum γ n ω|}) atTop ≤ 2 * L_can := by
      by_contra! hlt
      obtain ⟨b, _, hb2⟩ := exists_between hlt
      have hdiv : L_can < b / 2 := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        rwa [mul_comm]
      have hfreq : ∃ᶠ n in atTop, 2 * (markovModulatedMeasure ν₀ Q μ)
          {ω | C < |canonPartialSum γ n ω|} ≤ b := by
        refine (frequently_lt_of_liminf_lt (by isBoundedDefault) hdiv).mono fun n hn ↦ ?_
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm] at hn
        exact hn.le
      exact hb2.not_ge (liminf_le_of_frequently_le hfreq)
    have hmul := mul_le_mul_right (h1.trans (h2.trans h3)) (1 / 2 : ℝ≥0∞)
    have hleft : (1 / 2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * P_K {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l}) =
        (1 / 4 : ℝ≥0∞) * P_K {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} := by
      rw [← mul_assoc]
      congr 1
      rw [one_div, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have hright : (1 / 2 : ℝ≥0∞) * (2 * L_can) = L_can := by
      rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rwa [hleft, hright] at hmul
  have hev_le : ∀ᶠ n : ℕ in atTop, (markovModulatedMeasure ν₀ Q μ)
      {ω | C < |canonPartialSum γ n ω|} ≤
      (1 / 8 : ℝ≥0∞) * P_K {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} := by
    filter_upwards [hR] with n hn
    have hsub : {ω : MarkovModulatedSpace κ | C < |canonPartialSum γ n ω|} ⊆
        canonPartialSum γ n ⁻¹' {y : ℝ | R ≤ nndist 0 y} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
      change (R : ℝ) ≤ nndist (0 : ℝ) _
      rw [coe_nndist, Real.dist_eq, zero_sub, abs_neg]
      exact (le_max_left (R : ℝ) 1).trans hω.le
    calc (markovModulatedMeasure ν₀ Q μ) {ω | C < |canonPartialSum γ n ω|}
        ≤ (markovModulatedMeasure ν₀ Q μ)
            (canonPartialSum γ n ⁻¹' {y : ℝ | R ≤ nndist 0 y}) := measure_mono hsub
      _ = ((markovModulatedMeasure ν₀ Q μ).map (canonPartialSum γ n))
            {y : ℝ | R ≤ nndist 0 y} :=
          (Measure.map_apply (measurable_canonPartialSum γ n)
            (isClosed_le continuous_const
              (continuous_const.nndist continuous_id)).measurableSet).symm
      _ ≤ (1 / 8 : ℝ≥0∞) * P_K {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} := hn
  have hlt_strict : (1 / 8 : ℝ≥0∞) * P_K {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} <
      (1 / 4 : ℝ≥0∞) * P_K {k : ℕ → κ | ∃ t₀ : ℕ, k t₀ = l} := by
    simpa only [mul_comm] using
      ENNReal.mul_lt_mul_right hhit_pos.ne' (measure_ne_top _ _)
        (by norm_num : (1 / 8 : ℝ≥0∞) < 1 / 4)
  exact (hliminf_can.trans (liminf_le_of_frequently_le hev_le.frequently)).not_gt hlt_strict

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
/-- Pushforward of a probability measure along an a.e.-measurable sequence of real functions is
a probability measure. -/
lemma isProbabilityMeasure_map_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, AEMeasurable (f n) P) (n : ℕ) :
    IsProbabilityMeasure (P.map (f n)) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable (hf n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private abbrev ModulatedPartialSumTFAE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν₀ : ProbabilityMeasure κ) (Q : κ → ProbabilityMeasure κ) (μ : κ → ProbabilityMeasure ℝ)
    (γ : ℝ) (K : ℕ → Ω → κ) (X : κ → ℕ → Ω → ℝ)
    [∀ n, IsProbabilityMeasure (P.map (modulatedPartialSum γ K X n))] : Prop :=
  [ ∃ η : ProbabilityMeasure ℝ, Tendsto
      (fun n ↦ (P.map (modulatedPartialSum γ K X n)).toProbabilityMeasure)
      atTop (𝓝 η),
    ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ modulatedPartialSum γ K X n ω) atTop (𝓝 s),
    ∀ l : κ, IsAccessible ν₀ Q l → IsEssential Q l →
      Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ) ].TFAE

private lemma tfae_modulatedPartialSum_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν₀ : ProbabilityMeasure κ} {Q : κ → ProbabilityMeasure κ}
    {μ : κ → ProbabilityMeasure ℝ} {γ : ℝ} {K : ℕ → Ω → κ} {X : κ → ℕ → Ω → ℝ}
    (hK : HasLaw (fun ω t ↦ K t ω) (markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)) P)
    (hX_indep : iIndepFun (fun p : κ × ℕ ↦ X p.1 p.2) P)
    (hKX : IndepFun (fun ω t ↦ K t ω) (fun ω (p : κ × ℕ) ↦ X p.1 p.2 ω) P)
    (hX_law : ∀ l t, HasLaw (X l t) (μ l) P) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hS : ∀ n, AEMeasurable (modulatedPartialSum γ K X n) P)
    [∀ n, IsProbabilityMeasure (P.map (modulatedPartialSum γ K X n))] :
    ModulatedPartialSumTFAE P ν₀ Q μ γ K X := by
  have hΦ := hasLaw_prodMk_markovModulatedMeasure hK hX_indep hKX hX_law
  tfae_have 3 → 2 := fun hiii ↦ by
    have hcan_conv : ∀ᵐ ω ∂markovModulatedMeasure ν₀ Q μ,
        ∃ s : ℝ, Tendsto (fun n ↦ canonPartialSum γ n ω) atTop (𝓝 s) :=
      ae_tendsto_of_ae_summable_norm hγ₀.le
        (ae_summable_norm_of_forall_accessible_essential (ν₀ := ν₀) (Q := Q) (μ := μ)
          hγ₀ hγ₁ hiii)
    have hm : Measurable (fun z : MarkovModulatedSpace κ ↦
        ∃ s : ℝ, Tendsto (fun n ↦ canonPartialSum γ n z) atTop (𝓝 s)) := by
      have hm_set : MeasurableSet {z : MarkovModulatedSpace κ |
          ∃ s : ℝ, Tendsto (fun n ↦ canonPartialSum γ n z) atTop (𝓝 s)} :=
        measurableSet_exists_tendsto (canonPartialSum (κ := κ) γ)
          (measurable_canonPartialSum (κ := κ) γ)
      exact measurable_to_countable' fun P_val ↦ by
        by_cases hP : P_val
        · simp only [hP, Set.preimage_singleton_true]; exact hm_set
        · simp only [hP, Set.preimage_singleton_false]; exact hm_set.compl
    exact (hΦ.ae_iff hm).2 hcan_conv
  tfae_have 2 → 1 := fun hii ↦ tendsto_weakly_of_ae_tendsto hS hii
  tfae_have 1 → 3 := fun ⟨η, hη⟩ ↦ by
    refine forall_accessible_essential_of_tendsto_weakly_canonical (ν₀ := ν₀) (Q := Q) (μ := μ)
      hγ₀ hγ₁ ⟨η, hη.congr fun n ↦ ?_⟩
    ext1
    simp only [Measure.coe_toProbabilityMeasure]
    rw [show modulatedPartialSum γ K X n =
        (canonPartialSum γ n) ∘
          (fun ω ↦ ((fun t ↦ K t ω), (fun p : κ × ℕ ↦ X p.1 p.2 ω))) from rfl,
      ← hΦ.map_eq, ← AEMeasurable.map_map_of_aemeasurable
        (measurable_canonPartialSum γ n).aemeasurable hΦ.aemeasurable]
  tfae_finish

/-- **Convergence equivalence for Markov-modulated discounted series (general probability space).**
For $\gamma \in (0, 1)$, the following three conditions are equivalent:
1. the laws of the discounted partial sums `modulatedPartialSum γ K X n` converge weakly;
2. `modulatedPartialSum γ K X n` converges almost surely as `n → ∞`;
3. $\mathbb{E}[\log^+ |X_{l,t}|] < \infty$ for every accessible essential state `l`. -/
theorem tfae_modulatedPartialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : ProbabilityMeasure κ} {Q : κ → ProbabilityMeasure κ} {μ : κ → ProbabilityMeasure ℝ}
    {γ : ℝ} {K : ℕ → Ω → κ} {X : κ → ℕ → Ω → ℝ}
    (hK : HasLaw (fun ω t ↦ K t ω) (markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)) P)
    (hX_indep : iIndepFun (fun p : κ × ℕ ↦ X p.1 p.2) P)
    (hKX : IndepFun (fun ω t ↦ K t ω) (fun ω (p : κ × ℕ) ↦ X p.1 p.2 ω) P)
    (hX_law : ∀ l t, HasLaw (X l t) (μ l) P) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    let _ : IsProbabilityMeasure P := hK.isProbabilityMeasure
    have _ : ∀ n, IsProbabilityMeasure (P.map (modulatedPartialSum γ K X n)) :=
      isProbabilityMeasure_map_of_aemeasurable fun n ↦
        aemeasurable_modulatedPartialSum
          (fun t ↦ (measurable_pi_apply t).comp_aemeasurable hK.aemeasurable)
          (fun l t ↦ (hX_law l t).aemeasurable) n
    [ ∃ η : ProbabilityMeasure ℝ, Tendsto
        (fun n ↦ (P.map (modulatedPartialSum γ K X n)).toProbabilityMeasure)
        atTop (𝓝 η),
      ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ modulatedPartialSum γ K X n ω) atTop (𝓝 s),
      ∀ l : κ, IsAccessible ν₀ Q l → IsEssential Q l →
        Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ) ].TFAE := by
  have : IsProbabilityMeasure P := hK.isProbabilityMeasure
  have hS : ∀ n, AEMeasurable (modulatedPartialSum γ K X n) P := fun n ↦
    aemeasurable_modulatedPartialSum
      (fun t ↦ (measurable_pi_apply t).comp_aemeasurable hK.aemeasurable)
      (fun l t ↦ (hX_law l t).aemeasurable) n
  have hprob : ∀ n, IsProbabilityMeasure (P.map (modulatedPartialSum γ K X n)) :=
    isProbabilityMeasure_map_of_aemeasurable hS
  exact tfae_modulatedPartialSum_aux hK hX_indep hKX hX_law hγ₀ hγ₁ hS

/-- **Convergence equivalence specialized to the canonical product space
`markovModulatedMeasure`.** -/
theorem tfae_modulatedPartialSum_canonical (ν₀ : ProbabilityMeasure κ)
    (Q : κ → ProbabilityMeasure κ) (μ : κ → ProbabilityMeasure ℝ) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    let P := markovModulatedMeasure ν₀ Q μ
    let K : ℕ → MarkovModulatedSpace κ → κ := fun t ω ↦ ω.1 t
    let X : κ → ℕ → MarkovModulatedSpace κ → ℝ := fun l t ω ↦ ω.2 (l, t)
    have _ : ∀ n, IsProbabilityMeasure (P.map (modulatedPartialSum γ K X n)) :=
      isProbabilityMeasure_map_of_aemeasurable fun n ↦
        (measurable_modulatedPartialSum
          (fun t ↦ (measurable_pi_apply t).comp measurable_fst)
          (fun l t ↦ (measurable_pi_apply (l, t)).comp measurable_snd) n).aemeasurable
    [ ∃ η : ProbabilityMeasure ℝ, Tendsto
        (fun n ↦ (P.map (modulatedPartialSum γ K X n)).toProbabilityMeasure)
        atTop (𝓝 η),
      ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ modulatedPartialSum γ K X n ω) atTop (𝓝 s),
      ∀ l : κ, IsAccessible ν₀ Q l → IsEssential Q l →
        Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ) ].TFAE := by
  extract_lets P K X
  have hK : HasLaw (fun (ω : MarkovModulatedSpace κ) t ↦ ω.1 t)
      (markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)) P :=
    ⟨measurable_fst.aemeasurable, by simp [P, markovModulatedMeasure_def, Measure.map_fst_prod]⟩
  have hX_indep : iIndepFun (fun (p : κ × ℕ) (ω : MarkovModulatedSpace κ) ↦ ω.2 p) P := by
    have hi := iIndepFun_infinitePi
      (P := fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ)) (X := fun _ r ↦ r) (fun _ ↦ measurable_id)
    have hmp := measurePreserving_snd
      (μ := markovChainLaw (ν₀ : Measure κ) (transitionKernel Q))
      (ν := Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ)))
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S sets hsets
    have heq : (⋂ p ∈ S, (fun ω : MarkovModulatedSpace κ ↦ ω.2 p) ⁻¹' sets p) =
        Prod.snd ⁻¹' (⋂ p ∈ S, (fun x : (κ × ℕ) → ℝ ↦ x p) ⁻¹' sets p) := by
      ext ω; simp
    change ((markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)).prod
      (Measure.infinitePi fun p ↦ (μ p.1 : Measure ℝ)))
      (⋂ p ∈ S, (fun ω ↦ ω.2 p) ⁻¹' sets p) =
      ∏ x ∈ S, ((markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)).prod
        (Measure.infinitePi fun p ↦ (μ p.1 : Measure ℝ))) ((fun ω ↦ ω.2 x) ⁻¹' sets x)
    rw [heq, hmp.measure_preimage (by measurability), hi (sets := sets) S hsets]
    exact Finset.prod_congr rfl fun p _ ↦ (hmp.measure_preimage (by measurability)).symm
  have hKX : IndepFun (fun (ω : MarkovModulatedSpace κ) t ↦ ω.1 t)
      (fun (ω : MarkovModulatedSpace κ) (p : κ × ℕ) ↦ ω.2 p) P :=
    indepFun_prod measurable_id measurable_id
  have hX_law : ∀ l t, HasLaw (fun (ω : MarkovModulatedSpace κ) ↦ ω.2 (l, t))
      (μ l : Measure ℝ) P := fun l t ↦ by
    refine ⟨((measurable_pi_apply (l, t)).comp measurable_snd).aemeasurable, ?_⟩
    rw [show (fun (ω : MarkovModulatedSpace κ) ↦ ω.2 (l, t)) =
        (fun x : (κ × ℕ) → ℝ ↦ x (l, t)) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply (l, t)) measurable_snd]
    simp [P, markovModulatedMeasure_def, Measure.map_snd_prod, Measure.infinitePi_map_eval]
  have hS : ∀ n, AEMeasurable (modulatedPartialSum γ K X n) P := fun n ↦
    (measurable_canonPartialSum γ n).aemeasurable
  have hprob : ∀ n, IsProbabilityMeasure (P.map (modulatedPartialSum γ K X n)) :=
    isProbabilityMeasure_map_of_aemeasurable hS
  exact tfae_modulatedPartialSum_aux hK hX_indep hKX hX_law hγ₀ hγ₁ hS

/-- Equivalence between almost-sure convergence and almost-sure absolute convergence of
`modulatedPartialSum γ K X n` for $\gamma \in (0, 1)$. -/
theorem ae_summable_norm_modulatedPartialSum_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : ProbabilityMeasure κ} {Q : κ → ProbabilityMeasure κ} {μ : κ → ProbabilityMeasure ℝ}
    {γ : ℝ} {K : ℕ → Ω → κ} {X : κ → ℕ → Ω → ℝ}
    (hK : HasLaw (fun ω t ↦ K t ω) (markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)) P)
    (hX_indep : iIndepFun (fun p : κ × ℕ ↦ X p.1 p.2) P)
    (hKX : IndepFun (fun ω t ↦ K t ω) (fun ω (p : κ × ℕ) ↦ X p.1 p.2 ω) P)
    (hX_law : ∀ l t, HasLaw (X l t) (μ l) P) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    (∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ γ ^ t * |X (K t ω) t ω|)) ↔
      (∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ modulatedPartialSum γ K X n ω) atTop (𝓝 s)) := by
  have : IsProbabilityMeasure P := hK.isProbabilityMeasure
  have hΦ := hasLaw_prodMk_markovModulatedMeasure hK hX_indep hKX hX_law
  have hS : ∀ n, AEMeasurable (modulatedPartialSum γ K X n) P := fun n ↦
    aemeasurable_modulatedPartialSum
      (fun t ↦ (measurable_pi_apply t).comp_aemeasurable hK.aemeasurable)
      (fun l t ↦ (hX_law l t).aemeasurable) n
  have hprob : ∀ n, IsProbabilityMeasure (P.map (modulatedPartialSum γ K X n)) :=
    isProbabilityMeasure_map_of_aemeasurable hS
  have htfae := tfae_modulatedPartialSum_aux hK hX_indep hKX hX_law hγ₀ hγ₁ hS
  refine ⟨ae_tendsto_of_ae_summable_norm hγ₀.le, fun hconv ↦ ?_⟩
  have hiii : ∀ l : κ, IsAccessible ν₀ Q l → IsEssential Q l →
      Integrable (fun x : ℝ ↦ max (Real.log |x|) 0) (μ l : Measure ℝ) :=
    (htfae.out 2 3).mp hconv
  have hcan := ae_summable_norm_of_forall_accessible_essential (ν₀ := ν₀) (Q := Q) (μ := μ)
    hγ₀ hγ₁ hiii
  let f : ℕ → MarkovModulatedSpace κ → ℝ := fun t z ↦ γ ^ t * |z.2 (z.1 t, t)|
  have hf_meas : ∀ t, Measurable (f t) := fun t ↦
    measurable_const.mul (continuous_abs.measurable.comp
      (measurable_modulatedTerm (X := fun j (z : MarkovModulatedSpace κ) ↦ z.2 (j, t))
        ((measurable_pi_apply t).comp measurable_fst)
        fun j ↦ (measurable_pi_apply (j, t)).comp measurable_snd))
  let S_f : ℕ → MarkovModulatedSpace κ → ℝ := fun n z ↦ ∑ t ∈ Finset.range n, f t z
  have hm : Measurable (fun z : MarkovModulatedSpace κ ↦ Summable (fun t ↦ f t z)) := by
    have heq : {z : MarkovModulatedSpace κ | Summable (fun t ↦ f t z)} =
        {z : MarkovModulatedSpace κ | ∃ s : ℝ, Tendsto (fun n ↦ S_f n z) atTop (𝓝 s)} := by
      ext z; simp only [Set.mem_ofPred_eq, S_f]
      refine ⟨fun hz ↦ ⟨_, hz.hasSum.tendsto_sum_nat⟩, fun ⟨s, hs⟩ ↦ ?_⟩
      have hbound_n : ∀ n : ℕ, ∑ t ∈ Finset.range n, f t z ≤ s := fun n ↦
        ge_of_tendsto hs (eventually_ge_atTop n |>.mono fun m hm ↦
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
            fun t _ _ ↦ mul_nonneg (pow_nonneg hγ₀.le t) (abs_nonneg _))
      exact summable_of_sum_range_le (fun t ↦ mul_nonneg (pow_nonneg hγ₀.le t) (abs_nonneg _))
        hbound_n
    have hm_set : MeasurableSet {z : MarkovModulatedSpace κ | Summable (fun t ↦ f t z)} :=
      heq ▸ measurableSet_exists_tendsto S_f fun n ↦
        Finset.measurable_sum (Finset.range n) fun t _ ↦ hf_meas t
    exact measurable_to_countable' fun P_val ↦ by
      by_cases hP : P_val
      · simp only [hP, Set.preimage_singleton_true]; exact hm_set
      · simp only [hP, Set.preimage_singleton_false]; exact hm_set.compl
  exact (hΦ.ae_iff hm).2 hcan

end MainEquivalence

end Papers.arxiv_2202_00081
