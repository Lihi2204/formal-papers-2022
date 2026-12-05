module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v1), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2204_09105.BiasConvergence

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure

/-!
# Fast Compact-Support Bias Rate and Improved Central Limit Theorem (**Section 3.2**)

Formalization of **Remark 3.5** ( & `\eqref{improvedRate}`), variance
invariance, `\eqref{CLTold}`, and **Theorem 3.6** (,
`sinkhornFINAL.tex:435–468`) of `arXiv:2204.09105v1`.

## Main declarations

- `Papers.arxiv_2204_09105.compact_entropicCost_fast_bias_rate` (**Remark 3.5**)
- `Papers.arxiv_2204_09105.memLp_two_optimalPotential`
- `Papers.arxiv_2204_09105.variance_optimalPotential_eq`
- `Papers.arxiv_2204_09105.entropicCost_natural_clt` (**Theorem 3.6**, one- and two-sample)
- `Papers.arxiv_2204_09105.entropicCost_meanCentered_clt` (`\eqref{CLTold}`)
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Function NNReal RealInnerProductSpace Topology

private lemma integrable_abs_le_const_mul_sqrt_mul_sqrt {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} {R A B : Ω₀ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hm_R : AEStronglyMeasurable R μ)
    (hA2 : Integrable (fun ω ↦ (A ω) ^ 2) μ) (hB2 : Integrable (fun ω ↦ (B ω) ^ 2) μ)
    (hbd : ∀ ω, |R ω| ≤ c * (|A ω| * |B ω|)) :
    Integrable (fun ω ↦ |R ω|) μ ∧
    ∫ ω, |R ω| ∂μ ≤ c * Real.sqrt (∫ ω, (A ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂μ) := by
  have hm_abs : AEStronglyMeasurable (fun ω ↦ |R ω|) μ :=
    hm_R.norm.congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  let Ia := ∫ ω, (A ω) ^ 2 ∂μ
  let Ib := ∫ ω, (B ω) ^ 2 ∂μ
  have hIa_nn : 0 ≤ Ia := integral_nonneg fun _ ↦ sq_nonneg _
  have hIb_nn : 0 ≤ Ib := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hIa_nn with hIa0 | hIa_pos
  · have hae0 : (fun ω ↦ (A ω) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hA2).1 hIa0.symm
    have hR0 : (fun ω ↦ |R ω|) =ᵐ[μ] 0 := hae0.mono fun ω hω ↦ by
      have hA0 : A ω = 0 := sq_eq_zero_iff.1 hω
      have hle0 : |R ω| ≤ 0 := by simpa [hA0] using hbd ω
      exact le_antisymm hle0 (abs_nonneg _)
    refine ⟨(integrable_zero _ _ μ).congr hR0.symm, ?_⟩
    rw [integral_congr_ae hR0, Pi.zero_def, integral_zero]
    change (0 : ℝ) ≤ c * Real.sqrt Ia * Real.sqrt Ib
    rw [← hIa0, Real.sqrt_zero, mul_zero, zero_mul]
  · rcases eq_or_lt_of_le hIb_nn with hIb0 | hIb_pos
    · have hbe0 : (fun ω ↦ (B ω) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hB2).1 hIb0.symm
      have hR0 : (fun ω ↦ |R ω|) =ᵐ[μ] 0 := hbe0.mono fun ω hω ↦ by
        have hB0 : B ω = 0 := sq_eq_zero_iff.1 hω
        have hle0 : |R ω| ≤ 0 := by simpa [hB0] using hbd ω
        exact le_antisymm hle0 (abs_nonneg _)
      refine ⟨(integrable_zero _ _ μ).congr hR0.symm, ?_⟩
      rw [integral_congr_ae hR0, Pi.zero_def, integral_zero]
      change (0 : ℝ) ≤ c * Real.sqrt Ia * Real.sqrt Ib
      rw [← hIb0, Real.sqrt_zero, mul_zero]
    · let sa := Real.sqrt Ia
      let sb := Real.sqrt Ib
      have hsa_pos : 0 < sa := Real.sqrt_pos.2 hIa_pos
      have hsb_pos : 0 < sb := Real.sqrt_pos.2 hIb_pos
      have hpt : ∀ ω, |R ω| ≤
          c * ((sa * sb / 2) * ((A ω) ^ 2 / Ia + (B ω) ^ 2 / Ib)) := fun ω ↦ by
        refine (hbd ω).trans (mul_le_mul_of_nonneg_left ?_ hc)
        have hsq : 0 ≤ (|A ω| / sa - |B ω| / sb) ^ 2 := sq_nonneg _
        have hexp : (|A ω| / sa - |B ω| / sb) ^ 2 =
            (A ω) ^ 2 / Ia + (B ω) ^ 2 / Ib - 2 * ((|A ω| * |B ω|) / (sa * sb)) := by
          rw [sub_sq, div_pow, div_pow, sq_abs, sq_abs, Real.sq_sqrt hIa_nn,
            Real.sq_sqrt hIb_nn]
          ring
        have h1 : 2 * ((|A ω| * |B ω|) / (sa * sb)) ≤ (A ω) ^ 2 / Ia + (B ω) ^ 2 / Ib := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ sa * sb / 2 by positivity)
        have hlhs : (sa * sb / 2) * (2 * ((|A ω| * |B ω|) / (sa * sb))) = |A ω| * |B ω| := by
          field_simp [hsa_pos.ne', hsb_pos.ne']
        rwa [hlhs] at hmul
      have hdom_i : Integrable
          (fun ω ↦ c * ((sa * sb / 2) * ((A ω) ^ 2 / Ia + (B ω) ^ 2 / Ib))) μ :=
        (((hA2.div_const Ia).add (hB2.div_const Ib)).const_mul (sa * sb / 2)).const_mul c
      have hint_R : Integrable (fun ω ↦ |R ω|) μ :=
        hdom_i.mono' hm_abs (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt ω)
      refine ⟨hint_R, ?_⟩
      calc ∫ ω, |R ω| ∂μ
        _ ≤ ∫ ω, c * ((sa * sb / 2) * ((A ω) ^ 2 / Ia + (B ω) ^ 2 / Ib)) ∂μ :=
            integral_mono hint_R hdom_i hpt
        _ = c * ((sa * sb / 2) * (Ia / Ia + Ib / Ib)) := by
            rw [integral_const_mul, integral_const_mul,
              integral_add (hA2.div_const Ia) (hB2.div_const Ib), integral_div, integral_div]
        _ = c * sa * sb := by field_simp [hIa_pos.ne', hIb_pos.ne']; ring

private lemma tendstoInMeasure_zero_of_tendsto_L1 {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {R : ℕ → Ω₀ → ℝ}
    (hR_int : ∀ n, Integrable (fun ω ↦ |R n ω|) μ)
    (hR_lim : Tendsto (fun n ↦ ∫ ω, |R n ω| ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ R atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro δ hδ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    ((hR_lim.div_const δ).trans_eq (by simp))
  rw [le_div_iff₀ hδ]
  have hset : {ω | δ ≤ ‖R n ω - (0 : Ω₀ → ℝ) ω‖} = {ω | δ ≤ |R n ω|} := by
    ext ω; simp [Real.norm_eq_abs]
  rw [hset]
  have hmeas : NullMeasurableSet {ω | δ ≤ |R n ω|} μ :=
    nullMeasurableSet_le aemeasurable_const (hR_int n).aemeasurable
  calc μ.real {ω | δ ≤ |R n ω|} * δ
    _ = ∫ _ in {ω | δ ≤ |R n ω|}, δ ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in {ω | δ ≤ |R n ω|}, |R n ω| ∂μ :=
        setIntegral_mono_on₀ integrableOn_const (hR_int n).integrableOn hmeas fun _ hω ↦ hω
    _ ≤ ∫ ω, |R n ω| ∂μ :=
        setIntegral_le_integral (hR_int n) (ae_of_all _ fun _ ↦ abs_nonneg _)


/-- **Remark 3.5** ( & `\eqref{improvedRate}`, `sinkhornFINAL.tex:435–445`): for
compactly supported probability measures $P, Q \in \mathcal{P}(\Omega)$ and any $\varepsilon > 0$,
the bias achieves the fast $O(n^{-1})$ rate in both the one-sample and two-sample regimes. -/
theorem compact_entropicCost_fast_bias_rate {d : ℕ} [NeZero d] :
    ∃ C_fast : ℝ, 0 < C_fast ∧
      ∀ {ε : ℝ≥0}, ε ≠ 0 →
        ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → iIndepFun X μ → (∀ i, HasLaw (X i) P μ) →
      (∀ j, Measurable (Y j)) → iIndepFun Y μ → (∀ j, HasLaw (Y j) Q μ) →
      let Pn : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun ω n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin d)));
      let Qm : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
        fun ω m ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
          Measure (EuclideanSpace ℝ (Fin d)));
      let D_ε := (Real.sqrt (ε : ℝ))⁻¹ * Metric.diam Ω;
      (∀ n : ℕ,
        |∫ ω, entropicCost ε (Pn ω n) Q ∂μ - entropicCost ε P Q| ≤
          (ε : ℝ) * C_fast * (1 + D_ε) ^ (3 * (d + 1)) *
            Real.exp ((15 / 2 : ℝ) * D_ε ^ 2) / ((n + 1 : ℕ) : ℝ)) ∧
      (∀ n m : ℕ,
        |∫ ω, entropicCost ε (Pn ω n) (Qm ω m) ∂μ - entropicCost ε P Q| ≤
          (ε : ℝ) * C_fast * (1 + D_ε) ^ (3 * (d + 1)) *
            Real.exp ((15 / 2 : ℝ) * D_ε ^ 2) /
              ((min (n + 1) (m + 1) : ℕ) : ℝ)) := by
  let s := (d + 1) / 2 + 1
  have hds : d < 2 * s := by dsimp only [s]; omega
  obtain ⟨C_emp, hCemp_pos, hemp_bd⟩ := integral_holderDualNorm_empirical_convex_sq_le (d := d) hds
  obtain ⟨C_pot, hCpot_pos, hpot_bd⟩ := empirical_potential_smoothNorm_rate (d := d)
  let K_fast : ℝ := 6 * Real.sqrt (C_emp * C_pot) + 1
  refine ⟨K_fast, by dsimp only [K_fast]; positivity,
    fun {ε} hε {Ω₀} _ {μ} _ {Ω} hΩ {P Q} _ _ hPΩ hQΩ {X Y}
      hX_m hX_ind hX_law hY_m hY_ind hY_law ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  have ha_pos : 0 < a := inv_pos.2 (Real.sqrt_pos.2 hε_pos)
  have hΩ_ne : Ω.Nonempty := by
    rcases Ω.eq_empty_or_nonempty with rfl | hne
    · exfalso; have h1 : P univ = 1 := measure_univ
      rw [compl_empty] at hPΩ; exact one_ne_zero (h1.symm.trans hPΩ)
    · exact hne
  -- Rescaled compact convex hull `K' = (a • ·) '' closure (convexHull ℝ Ω)`
  let K : Set E := closure (convexHull ℝ Ω)
  have hsub_K : Ω ⊆ K := (subset_convexHull ℝ Ω).trans subset_closure
  have hch_bdd : Bornology.IsBounded (convexHull ℝ Ω) := by
    rcases hΩ_ne with ⟨u₀, hu₀⟩
    exact (Metric.isBounded_closedBall (x := u₀) (r := Metric.diam Ω)).subset
      (convexHull_min (fun q hq ↦ Metric.mem_closedBall.2
        (Metric.dist_le_diam_of_mem hΩ.isBounded hq hu₀)) (convex_closedBall u₀ (Metric.diam Ω)))
  have hK_comp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hch_bdd.closure
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ Ω).closure
  have hdiam_K : Metric.diam K = Metric.diam Ω := by
    rw [Metric.diam_closure]
    refine le_antisymm (Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun u hu v hv ↦ ?_)
      (Metric.diam_mono (subset_convexHull ℝ Ω) hch_bdd)
    have h1 : ∀ w ∈ convexHull ℝ Ω, ∀ z ∈ Ω, ‖w - z‖ ≤ Metric.diam Ω := fun w hw z hz ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        convexHull_min (fun q hq ↦ Metric.mem_closedBall.2
          (Metric.dist_le_diam_of_mem hΩ.isBounded hq hz))
          (convex_closedBall z (Metric.diam Ω)) hw
    have hv_b := convexHull_min (fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1 u hu z hz)
      (convex_closedBall u (Metric.diam Ω)) hv
    rw [Metric.mem_closedBall, dist_comm] at hv_b; exact hv_b
  let K' : Set E := (fun x : E ↦ a • x) '' K
  have hK'_comp : IsCompact K' := hK_comp.image (continuous_const_smul a)
  have hK'_conv : Convex ℝ K' := hK_conv.is_linear_image (LinearMap.lsmul ℝ E a).isLinear
  have hK'_ne : K'.Nonempty := (hΩ_ne.mono hsub_K).image _
  have hdiam_K' : Metric.diam K' = a * Metric.diam Ω := by
    have hl : LipschitzWith a.toNNReal (fun x : E ↦ a • x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.coe_toNNReal a ha_pos.le, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_eq_abs, abs_of_pos ha_pos]
    have hle1 : Metric.diam K' ≤ a * Metric.diam K := by
      have := hl.diam_image_le K hK_comp.isBounded; rwa [Real.coe_toNNReal a ha_pos.le] at this
    have hl_inv : LipschitzWith a⁻¹.toNNReal (fun x : E ↦ a⁻¹ • x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.coe_toNNReal a⁻¹ (inv_pos.2 ha_pos).le, dist_eq_norm, dist_eq_norm, ← smul_sub,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha_pos)]
    have himg_inv : (fun x : E ↦ a⁻¹ • x) '' K' = K := by
      ext x; simp only [K', mem_image]
      exact ⟨by
        rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul],
        fun hx ↦ ⟨a • x, ⟨x, hx, rfl⟩, by rw [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]⟩⟩
    have hle2 : Metric.diam K ≤ a⁻¹ * Metric.diam K' := by
      have := hl_inv.diam_image_le K' hK'_comp.isBounded
      rwa [himg_inv, Real.coe_toNNReal a⁻¹ (inv_pos.2 ha_pos).le] at this
    rw [← hdiam_K]
    exact le_antisymm hle1 ((le_inv_mul_iff₀ ha_pos).1 hle2)
  let P' := rescaledMeasure ε P
  let Q' := rescaledMeasure ε Q
  have hPKc : P Kᶜ = 0 := measure_mono_null (compl_subset_compl.2 hsub_K) hPΩ
  have hQKc : Q Kᶜ = 0 := measure_mono_null (compl_subset_compl.2 hsub_K) hQΩ
  have hpre_K' : (fun x : E ↦ a • x) ⁻¹' K'ᶜ ⊆ Kᶜ :=
    fun x hx hxK ↦ hx ⟨x, hxK, rfl⟩
  have hP'K' : P' K'ᶜ = 0 := by
    rw [show P' = P.map (fun x ↦ a • x) from rescaledMeasure_def ε P,
      Measure.map_apply (continuous_const_smul a).measurable hK'_comp.isClosed.measurableSet.compl]
    exact measure_mono_null hpre_K' hPKc
  have hQ'K' : Q' K'ᶜ = 0 := by
    rw [show Q' = Q.map (fun x ↦ a • x) from rescaledMeasure_def ε Q,
      Measure.map_apply (continuous_const_smul a).measurable hK'_comp.isClosed.measurableSet.compl]
    exact measure_mono_null hpre_K' hQKc
  let X' : ℕ → Ω₀ → E := fun i ω ↦ a • X i ω
  let Y' : ℕ → Ω₀ → E := fun j ω ↦ a • Y j ω
  have hX'_m : ∀ i, Measurable (X' i) := fun i ↦ (continuous_const_smul a).measurable.comp (hX_m i)
  have hY'_m : ∀ j, Measurable (Y' j) := fun j ↦ (continuous_const_smul a).measurable.comp (hY_m j)
  have hX'_ind : iIndepFun X' μ :=
    hX_ind.comp (fun _ z ↦ a • z) (fun _ ↦ (continuous_const_smul a).measurable)
  have hY'_ind : iIndepFun Y' μ :=
    hY_ind.comp (fun _ z ↦ a • z) (fun _ ↦ (continuous_const_smul a).measurable)
  have hX'_law : ∀ i, HasLaw (X' i) P' μ := fun i ↦
    ⟨(hX'_m i).aemeasurable, by
      dsimp only [P']; rw [rescaledMeasure_def]
      change μ.map ((fun z ↦ a • z) ∘ X i) = _
      rw [← Measure.map_map (continuous_const_smul a).measurable (hX_m i), (hX_law i).map_eq]⟩
  have hY'_law : ∀ j, HasLaw (Y' j) Q' μ := fun j ↦
    ⟨(hY'_m j).aemeasurable, by
      dsimp only [Q']; rw [rescaledMeasure_def]
      change μ.map ((fun z ↦ a • z) ∘ Y j) = _
      rw [← Measure.map_map (continuous_const_smul a).measurable (hY_m j), (hY_law j).map_eq]⟩
  obtain ⟨σP, hP_sub0⟩ := isEuclideanSubgaussian_of_compact_support hΩ hPΩ
  obtain ⟨σQ, hQ_sub0⟩ := isEuclideanSubgaussian_of_compact_support hΩ hQΩ
  let σ₀ := max σP σQ
  have hP_sub : IsEuclideanSubgaussian σ₀ P := hP_sub0.mono (le_max_left σP σQ)
  have hQ_sub : IsEuclideanSubgaussian σ₀ Q := hQ_sub0.mono (le_max_right σP σQ)
  have hP'_sub := isEuclideanSubgaussian_rescaledMeasure hε hP_sub
  have hQ'_sub := isEuclideanSubgaussian_rescaledMeasure hε hQ_sub
  obtain ⟨_, _, hzm_PQ, _, _⟩ := zeroMeanPotentialPair_spec hP'_sub hQ'_sub
  obtain ⟨_, _, hzm_QP, _, _⟩ := zeroMeanPotentialPair_spec hQ'_sub hP'_sub
  obtain ⟨hpot1_PQ, hpot2_PQ⟩ := hpot_bd hK'_comp hP'K' hQ'K'
    hX'_m hX'_ind hX'_law hY'_m hY'_ind hY'_law hzm_PQ
  obtain ⟨hpot1_QP, _⟩ := hpot_bd hK'_comp hQ'K' hP'K'
    hY'_m hY'_ind hY'_law hX'_m hX'_ind hX'_law hzm_QP
  obtain ⟨_, _, hemp_reg'⟩ := empirical_compact_potential_regularity (d := d) 0
  have hae_supp' := hemp_reg' hK'_comp hP'K' hQ'K' hX'_m hX'_law hY'_m hY'_law
  obtain ⟨hint_cost1, hint_cost2⟩ := integrable_entropicCost_empirical ε hP_sub hQ_sub
    hX_m hX_law hY_m hY_law hε
  obtain ⟨hint_cost1', hint_cost2'⟩ := integrable_entropicCost_empirical 1 hP'_sub hQ'_sub
    hX'_m hX'_law hY'_m hY'_law one_ne_zero
  have hresc_Pn : ∀ (ω : Ω₀) (n : ℕ),
      rescaledMeasure ε (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) =
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) := fun ω n ↦ by
    rw [empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
    exact rescaledMeasure_empiricalMeasureOfFintype ε (fun i : Fin (n + 1) ↦ X i ω)
  have hresc_Qm : ∀ (ω : Ω₀) (m : ℕ),
      rescaledMeasure ε (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) =
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) := fun ω m ↦ by
    rw [empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
    exact rescaledMeasure_empiricalMeasureOfFintype ε (fun j : Fin (m + 1) ↦ Y j ω)
  let D_ε := a * Metric.diam Ω
  have hDε_nn : 0 ≤ D_ε := mul_nonneg ha_pos.le Metric.diam_nonneg
  have hsqrt_prod : Real.sqrt ((1 + D_ε ^ d) *
      ((1 + D_ε) ^ (5 * (d + 1)) * Real.exp (15 * D_ε ^ 2))) ≤
      Real.sqrt 2 * (1 + D_ε) ^ (3 * (d + 1)) * Real.exp ((15 / 2 : ℝ) * D_ε ^ 2) := by
    have hd1 : 1 ≤ d := NeZero.one_le
    have hp1 : 1 + D_ε ^ d ≤ 2 * (1 + D_ε) ^ (d + 1) := by
      have h1 : 1 ≤ (1 + D_ε) ^ (d + 1) := one_le_pow₀ (by linarith)
      have h2 : D_ε ^ d ≤ (1 + D_ε) ^ (d + 1) :=
        (pow_le_pow_left₀ hDε_nn (by linarith) d).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      linarith
    have hexp : 2 * (1 + D_ε) ^ (d + 1) * ((1 + D_ε) ^ (5 * (d + 1)) * Real.exp (15 * D_ε ^ 2)) =
        (Real.sqrt 2 * (1 + D_ε) ^ (3 * (d + 1)) * Real.exp ((15 / 2 : ℝ) * D_ε ^ 2)) ^ 2 := by
      simp only [mul_pow]
      rw [Real.sq_sqrt zero_le_two, ← pow_mul, sq (Real.exp _), ← Real.exp_add,
        show 3 * (d + 1) * 2 = (d + 1) + 5 * (d + 1) by omega, pow_add,
        show (15 / 2 : ℝ) * D_ε ^ 2 + (15 / 2 : ℝ) * D_ε ^ 2 = 15 * D_ε ^ 2 by ring]
      ring
    have hle := (mul_le_mul_of_nonneg_right hp1 (by positivity)).trans_eq hexp
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨fun n ↦ ?_, fun n m ↦ ?_⟩
  · -- One-sample fast bias rate
    obtain ⟨hdual_i, hdual_b⟩ := hemp_bd hK'_comp hK'_conv hK'_ne hP'K' hX'_m hX'_ind hX'_law n
    have hae_opt1 : ∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q'
        (zeroMeanPotentialLeft
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q')
        (zeroMeanPotentialRight
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q') :=
      ae_of_all _ fun ω ↦ by
        obtain ⟨_, hPn'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) := by
          rw [empiricalMeasure_eq_fintype]
          exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X' i ω)⟩
        exact (zeroMeanPotentialPair_spec hPn'_sub hQ'_sub).2.2.1
    obtain ⟨hpot_i, _, hpot_b, _⟩ := hpot1_PQ n hae_opt1
    rw [hdiam_K'] at hdual_b hpot_b
    obtain ⟨hlin_i, hlin_0⟩ := integrable_and_integral_empirical_potential hzm_PQ.1
      hX'_m hX'_law n
    let W₁ := fun ω ↦ unitEntropicCost
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q' -
      unitEntropicCost P' Q' -
      (∫ u, zeroMeanPotentialLeft P' Q' u
          ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) -
        ∫ u, zeroMeanPotentialLeft P' Q' u ∂P')
    have hW₁_int : Integrable W₁ μ := by
      have hc : Integrable (fun ω ↦ unitEntropicCost
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q') μ := by
        simpa only [unitEntropicCost_def] using hint_cost1' n
      exact (hc.sub (integrable_const _)).sub hlin_i
    have hae_W₁ : ∀ᵐ ω ∂μ, |W₁ ω| ≤
        |holderDualNorm s K' P'
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)| *
        |holderSmoothNorm s K' (zeroMeanPotentialLeft
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q' -
          zeroMeanPotentialLeft P' Q')| := by
      filter_upwards [hae_supp'] with ω hsupp
      obtain ⟨hPn'K', -, -⟩ := hsupp n 0
      obtain ⟨_, hPn'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) := by
        rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X' i ω)⟩
      obtain ⟨hfn_c, _, hzm_n, _, _⟩ := zeroMeanPotentialPair_spec hPn'_sub hQ'_sub
      obtain ⟨hf0_c, _, _, _, _⟩ := zeroMeanPotentialPair_spec hP'_sub hQ'_sub
      obtain ⟨_, _, hlo, hhi⟩ := unitEntropicCost_sub_linear_bounds hP'_sub hQ'_sub hPn'_sub
        hzm_PQ.1 hzm_n.1
      have hprop := holderDualNorm_properties s hK'_comp hK'_ne hP'K' hPn'K' hQ'K'
      rw [abs_of_nonneg hlo]
      exact hhi.trans ((le_abs_self _).trans
        ((hprop.2.2.2 ((hfn_c.sub hf0_c).of_le (WithTop.coe_le_coe.2 le_top))).trans
          (mul_le_mul (le_abs_self _) (le_abs_self _)
            (by obtain ⟨_, _, hr⟩ := compact_potential_regularity (d := d) 0
                have hne := (hr hK'_comp hP'K' hQ'K' hzm_PQ.1).1
                rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
                refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
                rcases hne with ⟨z₀, hz₀⟩
                exact (abs_nonneg _).trans (le_csSup (hK'_comp.image
                  (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
                    ((hfn_c.sub hf0_c).of_le (WithTop.coe_le_coe.2
                      le_top))).continuous.abs).bddAbove
                  ⟨z₀, hz₀, rfl⟩))
            (abs_nonneg _))))
    -- Modify `W₁` on the null set where `hae_W₁` fails to apply pointwise CS helper
    let W₁' := fun ω ↦ if |W₁ ω| ≤
        |holderDualNorm s K' P'
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)| *
        |holderSmoothNorm s K' (zeroMeanPotentialLeft
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q' -
          zeroMeanPotentialLeft P' Q')| then W₁ ω else 0
    have hW₁_ae : W₁' =ᵐ[μ] W₁ := hae_W₁.mono fun ω hω ↦ by simp only [W₁', hω, ↓reduceIte]
    obtain ⟨_, hcs_b⟩ := integrable_abs_le_const_mul_sqrt_mul_sqrt zero_le_one
      (hW₁_int.aestronglyMeasurable.congr hW₁_ae.symm) hdual_i hpot_i
      (fun ω ↦ by
        rw [one_mul]; dsimp only [W₁']
        split_ifs with h
        · exact h
        · rw [abs_zero]; positivity)
    have hbias_resc : ∫ ω, entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q ∂μ -
        entropicCost ε P Q = (ε : ℝ) * ∫ ω, W₁ ω ∂μ := by
      have hc_eq : (fun ω ↦ entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q) =
          fun ω ↦ (ε : ℝ) * unitEntropicCost
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q' :=
        funext fun ω ↦ by
          rw [entropicCost_eq_mul_unitEntropicCost_rescaled hε, hresc_Pn]
      have hc' : Integrable (fun ω ↦ unitEntropicCost
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q') μ := by
        simpa only [unitEntropicCost_def] using hint_cost1' n
      have hc_sub1 : Integrable (fun ω ↦ unitEntropicCost
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q' -
          unitEntropicCost P' Q') μ := hc'.sub (integrable_const _)
      rw [hc_eq, integral_const_mul, entropicCost_eq_mul_unitEntropicCost_rescaled hε P Q]
      dsimp only [W₁]
      rw [integral_sub hc_sub1 hlin_i, hlin_0, sub_zero,
        integral_sub hc' (integrable_const _), integral_const]
      have hu : μ.real univ = 1 := by simp
      rw [smul_eq_mul, hu, one_mul]; ring
    rw [hbias_resc, abs_mul, abs_of_nonneg hε_pos.le]
    have hint_abs_le : |∫ ω, W₁ ω ∂μ| ≤ ∫ ω, |W₁' ω| ∂μ := by
      rw [← integral_congr_ae hW₁_ae, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
    have hprod_b : Real.sqrt (∫ ω, (holderDualNorm s K' P'
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)) ^ 2 ∂μ) *
        Real.sqrt (∫ ω, (holderSmoothNorm s K' (zeroMeanPotentialLeft
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q' -
          zeroMeanPotentialLeft P' Q')) ^ 2 ∂μ) ≤
        K_fast * (1 + D_ε) ^ (3 * (d + 1)) * Real.exp ((15 / 2 : ℝ) * D_ε ^ 2) /
          ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hm : Real.sqrt
          ((∫ ω, (holderDualNorm s K' P'
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)) ^ 2 ∂μ) *
           (∫ ω, (holderSmoothNorm s K' (zeroMeanPotentialLeft
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) Q' -
              zeroMeanPotentialLeft P' Q')) ^ 2 ∂μ)) ≤
          Real.sqrt (C_emp * C_pot) / ((n + 1 : ℕ) : ℝ) *
            Real.sqrt ((1 + D_ε ^ d) *
              ((1 + D_ε) ^ (5 * (d + 1)) * Real.exp (15 * D_ε ^ 2))) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have hmul := mul_le_mul hdual_b hpot_b
          (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        refine hmul.trans_eq ?_
        dsimp only [D_ε]
        simp only [mul_pow, div_pow]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      have hrt2 : Real.sqrt 2 ≤ 6 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      refine hm.trans ?_
      calc Real.sqrt (C_emp * C_pot) / ((n + 1 : ℕ) : ℝ) * _
        _ ≤ Real.sqrt (C_emp * C_pot) / ((n + 1 : ℕ) : ℝ) *
              (6 * (1 + D_ε) ^ (3 * (d + 1)) * Real.exp ((15 / 2 : ℝ) * D_ε ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (hsqrt_prod.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hrt2 (by positivity)) (Real.exp_nonneg _)))
              (by positivity)
        _ = (6 * Real.sqrt (C_emp * C_pot)) *
              ((1 + D_ε) ^ (3 * (d + 1)) * Real.exp ((15 / 2 : ℝ) * D_ε ^ 2)) /
              ((n + 1 : ℕ) : ℝ) := by ring
        _ ≤ K_fast * (1 + D_ε) ^ (3 * (d + 1)) * Real.exp ((15 / 2 : ℝ) * D_ε ^ 2) /
              ((n + 1 : ℕ) : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            dsimp only [K_fast]
            have : 0 ≤ (1 + D_ε) ^ (3 * (d + 1)) * Real.exp ((15 / 2 : ℝ) * D_ε ^ 2) := by
              positivity
            linarith
    rw [one_mul] at hcs_b
    exact (mul_le_mul_of_nonneg_left (hint_abs_le.trans (hcs_b.trans hprod_b))
      hε_pos.le).trans_eq (by ring)
  · -- Two-sample fast bias rate
    obtain ⟨hdualP_i, hdualP_b⟩ := hemp_bd hK'_comp hK'_conv hK'_ne hP'K' hX'_m hX'_ind hX'_law n
    obtain ⟨hdualQ_i, hdualQ_b⟩ := hemp_bd hK'_comp hK'_conv hK'_ne hQ'K' hY'_m hY'_ind hY'_law m
    have hae_opt_nm : ∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
        (zeroMeanPotentialLeft
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E))
        (zeroMeanPotentialRight
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)) :=
      ae_of_all _ fun ω ↦ by
        obtain ⟨_, hPn'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) := by
          rw [empiricalMeasure_eq_fintype]
          exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X' i ω)⟩
        obtain ⟨_, hQm'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) := by
          rw [empiricalMeasure_eq_fintype]
          exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j : Fin (m + 1) ↦ Y' j ω)⟩
        exact (zeroMeanPotentialPair_spec hPn'_sub hQm'_sub).2.2.1
    have hae_opt_m : ∀ᵐ ω ∂μ, IsZeroMeanOptimalPotentialPair
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) P'
        (zeroMeanPotentialLeft
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) P')
        (zeroMeanPotentialRight
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) P') :=
      ae_of_all _ fun ω ↦ by
        obtain ⟨_, hQm'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) := by
          rw [empiricalMeasure_eq_fintype]
          exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j : Fin (m + 1) ↦ Y' j ω)⟩
        exact (zeroMeanPotentialPair_spec hQm'_sub hP'_sub).2.2.1
    obtain ⟨hpot_nm_i, _, hpot_nm_b, _⟩ := hpot2_PQ n m hae_opt_nm
    obtain ⟨hpot_vm_i, hpot_um_i, hpot_vm_b, hpot_um_b⟩ := hpot1_QP m hae_opt_m
    rw [hdiam_K'] at hdualP_b hdualQ_b hpot_nm_b hpot_vm_b hpot_um_b
    obtain ⟨hlin_f_i, hlin_f_0⟩ := integrable_and_integral_empirical_potential hzm_PQ.1
      hX'_m hX'_law n
    obtain ⟨hlin_g_i, hlin_g_0⟩ := integrable_and_integral_empirical_potential
      (isOptimalPotentialPair_symm hzm_PQ.1) hY'_m hY'_law m
    let W₂ := fun ω ↦ unitEntropicCost
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) -
      unitEntropicCost P' Q' -
      ((∫ u, zeroMeanPotentialLeft P' Q' u
          ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) -
        ∫ u, zeroMeanPotentialLeft P' Q' u ∂P') +
       (∫ v, zeroMeanPotentialRight P' Q' v
          ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) -
        ∫ v, zeroMeanPotentialRight P' Q' v ∂Q'))
    have hW₂_int : Integrable W₂ μ := by
      have hc : Integrable (fun ω ↦ unitEntropicCost
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)) μ := by
        simpa only [unitEntropicCost_def] using hint_cost2' n m
      exact (hc.sub (integrable_const _)).sub (hlin_f_i.add hlin_g_i)
    obtain ⟨c_zm_QP, hu₀_zm, hv₀_zm⟩ := eq_add_const_of_isOptimalPotentialPair one_ne_zero
      hzm_PQ.1 (isOptimalPotentialPair_symm hzm_QP.1)
    let U₁ := fun ω ↦ holderSmoothNorm s K' (zeroMeanPotentialRight
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) P' -
      zeroMeanPotentialRight Q' P')
    let U₂ := fun ω ↦ holderSmoothNorm s K' (zeroMeanPotentialLeft
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) -
      zeroMeanPotentialLeft P' Q')
    let U₃ := fun ω ↦ holderSmoothNorm s K' (zeroMeanPotentialLeft
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) P' -
      zeroMeanPotentialLeft Q' P')
    let d_P := fun ω ↦ holderDualNorm s K' P'
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
    let d_Q := fun ω ↦ holderDualNorm s K' Q'
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
    have hae_W₂ : ∀ᵐ ω ∂μ,
        |W₂ ω| ≤ |d_P ω| * |U₁ ω| + |d_P ω| * |U₂ ω| + |d_Q ω| * |U₃ ω| := by
      filter_upwards [hae_supp'] with ω hsupp
      let Pn'_ω := (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
      let Qm'_ω := (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
      obtain ⟨hPn'K', hQm'K', -⟩ := hsupp n m
      obtain ⟨_, hPn'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ Pn'_ω := by
        dsimp only [Pn'_ω]; rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X' i ω)⟩
      obtain ⟨_, hQm'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ Qm'_ω := by
        dsimp only [Qm'_ω]; rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j : Fin (m + 1) ↦ Y' j ω)⟩
      obtain ⟨hfnm_c, _, hzm_nm, _, _⟩ := zeroMeanPotentialPair_spec hPn'_sub hQm'_sub
      obtain ⟨hvm_c, hum_c, hzm_m, _, _⟩ := zeroMeanPotentialPair_spec hQm'_sub hP'_sub
      obtain ⟨hf0_c, hg0_c, _, _, _⟩ := zeroMeanPotentialPair_spec hP'_sub hQ'_sub
      obtain ⟨hv0_c, hu0_c, _, _, _⟩ := zeroMeanPotentialPair_spec hQ'_sub hP'_sub
      have huv_m := isOptimalPotentialPair_symm hzm_m.1
      obtain ⟨hu_m_Pn, hfnm_P, hlo1, hhi1⟩ := unitEntropicCost_sub_linear_bounds
        hP'_sub hQm'_sub hPn'_sub huv_m hzm_nm.1
      obtain ⟨hg0_Qm, hv_m_Q, hlo3, hhi3⟩ := unitEntropicCost_sub_linear_bounds_right
        hP'_sub hQ'_sub hQm'_sub hzm_PQ.1 huv_m
      obtain ⟨hf0_Pn, _, _, _⟩ := unitEntropicCost_sub_linear_bounds hP'_sub hQ'_sub hPn'_sub
        hzm_PQ.1 (zeroMeanPotentialPair_spec hPn'_sub hQ'_sub).2.2.1.1
      have hf0_P := ((isOptimalPotentialPair_iff 1 _ _ _ _).1 hzm_PQ.1).2.2.1
      have hu0_P := ((isOptimalPotentialPair_iff 1 _ _ _ _).1 hzm_QP.1).2.2.2.1
      have hv0_Q := ((isOptimalPotentialPair_iff 1 _ _ _ _).1 hzm_QP.1).2.2.1
      have hum_P := ((isOptimalPotentialPair_iff 1 _ _ _ _).1 huv_m).2.2.1
      have hvm_Qm := ((isOptimalPotentialPair_iff 1 _ _ _ _).1 huv_m).2.2.2.1
      have hfnm_Pn := ((isOptimalPotentialPair_iff 1 _ _ _ _).1 hzm_nm.1).2.2.1
      have hu0_Pn : Integrable (zeroMeanPotentialRight Q' P') Pn'_ω := by
        have hfn : zeroMeanPotentialRight Q' P' = fun x ↦ zeroMeanPotentialLeft P' Q' x + c_zm_QP :=
          funext hu₀_zm
        rw [hfn]; exact hf0_Pn.add (integrable_const _)
      have hv0_Qm : Integrable (zeroMeanPotentialLeft Q' P') Qm'_ω := by
        have hfn : zeroMeanPotentialLeft Q' P' = fun y ↦ zeroMeanPotentialRight P' Q' y - c_zm_QP :=
          funext hv₀_zm
        rw [hfn]; exact hg0_Qm.sub (integrable_const _)
      have hsh_u : ∫ x, zeroMeanPotentialRight Q' P' x ∂Pn'_ω -
          ∫ x, zeroMeanPotentialRight Q' P' x ∂P' =
          ∫ x, zeroMeanPotentialLeft P' Q' x ∂Pn'_ω - ∫ x, zeroMeanPotentialLeft P' Q' x ∂P' := by
        have hfn : zeroMeanPotentialRight Q' P' = fun x ↦ zeroMeanPotentialLeft P' Q' x + c_zm_QP :=
          funext hu₀_zm
        rw [hfn, integral_add hf0_Pn (integrable_const _),
          integral_add hf0_P (integrable_const _), integral_const, integral_const,
          probReal_univ, probReal_univ, one_smul]
        ring
      have hsh_v : ∫ y, (zeroMeanPotentialLeft Qm'_ω P' y - zeroMeanPotentialRight P' Q' y) ∂Qm'_ω -
          ∫ y, (zeroMeanPotentialLeft Qm'_ω P' y - zeroMeanPotentialRight P' Q' y) ∂Q' =
          ∫ y, (zeroMeanPotentialLeft Qm'_ω P' y - zeroMeanPotentialLeft Q' P' y) ∂Qm'_ω -
          ∫ y, (zeroMeanPotentialLeft Qm'_ω P' y - zeroMeanPotentialLeft Q' P' y) ∂Q' := by
        have hfn : (fun y ↦ zeroMeanPotentialLeft Qm'_ω P' y - zeroMeanPotentialRight P' Q' y) =
            fun y ↦ (zeroMeanPotentialLeft Qm'_ω P' y - zeroMeanPotentialLeft Q' P' y) - c_zm_QP :=
          funext fun y ↦ by have := hv₀_zm y; linarith
        have hsub_Qm : Integrable (fun y ↦
            zeroMeanPotentialLeft Qm'_ω P' y - zeroMeanPotentialLeft Q' P' y) Qm'_ω :=
          hvm_Qm.sub hv0_Qm
        have hsub_Q : Integrable (fun y ↦
            zeroMeanPotentialLeft Qm'_ω P' y - zeroMeanPotentialLeft Q' P' y) Q' :=
          hv_m_Q.sub hv0_Q
        rw [hfn, integral_sub hsub_Qm (integrable_const _),
          integral_sub hsub_Q (integrable_const _), integral_const, integral_const,
          probReal_univ, probReal_univ, one_smul]
        ring
      let Δ₁ := (unitEntropicCost Pn'_ω Qm'_ω - unitEntropicCost P' Qm'_ω) -
        (∫ x, zeroMeanPotentialLeft P' Q' x ∂Pn'_ω - ∫ x, zeroMeanPotentialLeft P' Q' x ∂P')
      let I_u := ∫ x, (zeroMeanPotentialRight Qm'_ω P' x - zeroMeanPotentialRight Q' P' x) ∂Pn'_ω -
        ∫ x, (zeroMeanPotentialRight Qm'_ω P' x - zeroMeanPotentialRight Q' P' x) ∂P'
      let I_f := ∫ x, (zeroMeanPotentialLeft Pn'_ω Qm'_ω x - zeroMeanPotentialLeft P' Q' x) ∂Pn'_ω -
        ∫ x, (zeroMeanPotentialLeft Pn'_ω Qm'_ω x - zeroMeanPotentialLeft P' Q' x) ∂P'
      have hΔ₁_lo : I_u ≤ Δ₁ := by
        dsimp only [Δ₁, I_u]
        rw [integral_sub hu_m_Pn hu0_Pn, integral_sub hum_P hu0_P]
        linarith [hlo1, hsh_u]
      have hΔ₁_hi : Δ₁ ≤ I_f := by
        dsimp only [Δ₁, I_f]
        rw [integral_sub hfnm_Pn hu_m_Pn, integral_sub hfnm_P hum_P] at hhi1
        rw [integral_sub hfnm_Pn hf0_Pn, integral_sub hfnm_P hf0_P]
        linarith
      have hΔ₁_abs : |Δ₁| ≤ |I_u| + |I_f| :=
        abs_le.2 ⟨by linarith [neg_abs_le I_u, abs_nonneg I_f],
                  by linarith [le_abs_self I_f, abs_nonneg I_u]⟩
      let Δ₃ := (unitEntropicCost P' Qm'_ω - unitEntropicCost P' Q') -
        (∫ y, zeroMeanPotentialRight P' Q' y ∂Qm'_ω - ∫ y, zeroMeanPotentialRight P' Q' y ∂Q')
      let I_v := ∫ y, (zeroMeanPotentialLeft Qm'_ω P' y - zeroMeanPotentialLeft Q' P' y) ∂Qm'_ω -
        ∫ y, (zeroMeanPotentialLeft Qm'_ω P' y - zeroMeanPotentialLeft Q' P' y) ∂Q'
      have hΔ₃_abs : |Δ₃| ≤ |I_v| := by
        rw [abs_of_nonneg hlo3]
        exact (hhi3.trans_eq hsh_v).trans (le_abs_self _)
      have hW₂_eq : W₂ ω = Δ₁ + Δ₃ := by dsimp only [W₂, Pn'_ω, Qm'_ω, Δ₁, Δ₃]; ring
      have hpropP := holderDualNorm_properties s hK'_comp hK'_ne hP'K' hPn'K' hQ'K'
      have hpropQ := holderDualNorm_properties s hK'_comp hK'_ne hQ'K' hQm'K' hP'K'
      have hb1 := (hpropP.2.2.2 ((hum_c.sub hu0_c).of_le (WithTop.coe_le_coe.2 le_top))).trans
        (mul_le_mul (le_abs_self _) (le_abs_self _)
          (by rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
              refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
              rcases hK'_ne with ⟨z₀, hz₀⟩
              exact (abs_nonneg _).trans (le_csSup (hK'_comp.image
                (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
                  ((hum_c.sub hu0_c).of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
                ⟨z₀, hz₀, rfl⟩))
          (abs_nonneg _))
      have hb2 := (hpropP.2.2.2 ((hfnm_c.sub hf0_c).of_le (WithTop.coe_le_coe.2 le_top))).trans
        (mul_le_mul (le_abs_self _) (le_abs_self _)
          (by rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
              refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
              rcases hK'_ne with ⟨z₀, hz₀⟩
              exact (abs_nonneg _).trans (le_csSup (hK'_comp.image
                (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
                  ((hfnm_c.sub hf0_c).of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
                ⟨z₀, hz₀, rfl⟩))
          (abs_nonneg _))
      have hb3 := (hpropQ.2.2.2 ((hvm_c.sub hv0_c).of_le (WithTop.coe_le_coe.2 le_top))).trans
        (mul_le_mul (le_abs_self _) (le_abs_self _)
          (by rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
              refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
              rcases hK'_ne with ⟨z₀, hz₀⟩
              exact (abs_nonneg _).trans (le_csSup (hK'_comp.image
                (Analysis.contDiff_euclideanPartialDeriv (s := 0) α
                  ((hvm_c.sub hv0_c).of_le (WithTop.coe_le_coe.2 le_top))).continuous.abs).bddAbove
                ⟨z₀, hz₀, rfl⟩))
          (abs_nonneg _))
      rw [hW₂_eq]
      exact (abs_add_le Δ₁ Δ₃).trans ((add_le_add hΔ₁_abs hΔ₃_abs).trans
        (add_le_add (add_le_add hb1 hb2) hb3))
    let W₂' := fun ω ↦ if |W₂ ω| ≤ |d_P ω| * |U₁ ω| + |d_P ω| * |U₂ ω| + |d_Q ω| * |U₃ ω|
      then W₂ ω else 0
    have hW₂_ae : W₂' =ᵐ[μ] W₂ := hae_W₂.mono fun ω hω ↦ by simp only [W₂', hω, ↓reduceIte]
    have hcs1 := integrable_abs_le_const_mul_sqrt_mul_sqrt
      (R := fun ω ↦ Real.sqrt ((d_P ω) ^ 2) * Real.sqrt ((U₁ ω) ^ 2)) zero_le_one
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hdualP_i.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hpot_um_i.aestronglyMeasurable))
      hdualP_i hpot_um_i (fun ω ↦ by
        rw [one_mul, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul, abs_abs, abs_abs])
    have hcs2 := integrable_abs_le_const_mul_sqrt_mul_sqrt
      (R := fun ω ↦ Real.sqrt ((d_P ω) ^ 2) * Real.sqrt ((U₂ ω) ^ 2)) zero_le_one
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hdualP_i.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hpot_nm_i.aestronglyMeasurable))
      hdualP_i hpot_nm_i (fun ω ↦ by
        rw [one_mul, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul, abs_abs, abs_abs])
    have hcs3 := integrable_abs_le_const_mul_sqrt_mul_sqrt
      (R := fun ω ↦ Real.sqrt ((d_Q ω) ^ 2) * Real.sqrt ((U₃ ω) ^ 2)) zero_le_one
      ((Real.continuous_sqrt.comp_aestronglyMeasurable hdualQ_i.aestronglyMeasurable).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hpot_vm_i.aestronglyMeasurable))
      hdualQ_i hpot_vm_i (fun ω ↦ by
        rw [one_mul, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_mul, abs_abs, abs_abs])
    have hcs12 : Integrable (fun ω ↦
        |Real.sqrt ((d_P ω) ^ 2) * Real.sqrt ((U₁ ω) ^ 2)| +
        |Real.sqrt ((d_P ω) ^ 2) * Real.sqrt ((U₂ ω) ^ 2)|) μ := hcs1.1.add hcs2.1
    have hdom_W₂ : Integrable (fun ω ↦
        |Real.sqrt ((d_P ω) ^ 2) * Real.sqrt ((U₁ ω) ^ 2)| +
        |Real.sqrt ((d_P ω) ^ 2) * Real.sqrt ((U₂ ω) ^ 2)| +
        |Real.sqrt ((d_Q ω) ^ 2) * Real.sqrt ((U₃ ω) ^ 2)|) μ := hcs12.add hcs3.1
    have hpt_W₂' : ∀ ω, |W₂' ω| ≤
        |Real.sqrt ((d_P ω) ^ 2) * Real.sqrt ((U₁ ω) ^ 2)| +
        |Real.sqrt ((d_P ω) ^ 2) * Real.sqrt ((U₂ ω) ^ 2)| +
        |Real.sqrt ((d_Q ω) ^ 2) * Real.sqrt ((U₃ ω) ^ 2)| := fun ω ↦ by
      simp only [Real.sqrt_sq_eq_abs, abs_mul, abs_abs]
      dsimp only [W₂']
      split_ifs with h
      · exact h
      · rw [abs_zero]; positivity
    have hW₂'_i : Integrable (fun ω ↦ |W₂' ω|) μ :=
      hdom_W₂.mono' ((hW₂_int.aestronglyMeasurable.congr hW₂_ae.symm).norm.congr
        (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt_W₂' ω)
    have hbias_resc2 : ∫ ω, entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) ∂μ -
        entropicCost ε P Q = (ε : ℝ) * ∫ ω, W₂ ω ∂μ := by
      have hc_eq : (fun ω ↦ entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) =
          fun ω ↦ (ε : ℝ) * unitEntropicCost
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) :=
        funext fun ω ↦ by
          rw [entropicCost_eq_mul_unitEntropicCost_rescaled hε, hresc_Pn, hresc_Qm]
      have hc' : Integrable (fun ω ↦ unitEntropicCost
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)) μ := by
        simpa only [unitEntropicCost_def] using hint_cost2' n m
      have hc_sub2 : Integrable (fun ω ↦ unitEntropicCost
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) -
          unitEntropicCost P' Q') μ := hc'.sub (integrable_const _)
      have hlin_fg : Integrable (fun ω ↦
          (∫ u, zeroMeanPotentialLeft P' Q' u
              ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) -
            ∫ u, zeroMeanPotentialLeft P' Q' u ∂P') +
          (∫ v, zeroMeanPotentialRight P' Q' v
              ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) -
            ∫ v, zeroMeanPotentialRight P' Q' v ∂Q')) μ := hlin_f_i.add hlin_g_i
      rw [hc_eq, integral_const_mul, entropicCost_eq_mul_unitEntropicCost_rescaled hε P Q]
      dsimp only [W₂]
      rw [integral_sub hc_sub2 hlin_fg,
        integral_add hlin_f_i hlin_g_i, hlin_f_0, hlin_g_0, add_zero, sub_zero,
        integral_sub hc' (integrable_const _), integral_const]
      have hu : μ.real univ = 1 := by simp
      rw [smul_eq_mul, hu, one_mul]; ring
    rw [hbias_resc2, abs_mul, abs_of_nonneg hε_pos.le]
    have hint_abs_le : |∫ ω, W₂ ω ∂μ| ≤ ∫ ω, |W₂' ω| ∂μ := by
      rw [← integral_congr_ae hW₂_ae, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
    have hmin_pos : (0 : ℝ) < ((min (n + 1) (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast lt_min (Nat.succ_pos n) (Nat.succ_pos m)
    have hterm_le : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
        A ≤ C_emp * (1 + D_ε ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) →
        B ≤ C_pot * (1 + D_ε) ^ (5 * (d + 1)) * Real.exp (15 * D_ε ^ 2) /
          ((min (n + 1) (m + 1) : ℕ) : ℝ) →
        Real.sqrt A * Real.sqrt B ≤
          (2 * Real.sqrt (C_emp * C_pot)) * (1 + D_ε) ^ (3 * (d + 1)) *
            Real.exp ((15 / 2 : ℝ) * D_ε ^ 2) / ((min (n + 1) (m + 1) : ℕ) : ℝ) :=
      fun {A B} hA hB hAb hBb ↦ by
        rw [← Real.sqrt_mul hA]
        have hm : Real.sqrt (A * B) ≤
            Real.sqrt (C_emp * C_pot) / ((min (n + 1) (m + 1) : ℕ) : ℝ) *
              Real.sqrt ((1 + D_ε ^ d) *
                ((1 + D_ε) ^ (5 * (d + 1)) * Real.exp (15 * D_ε ^ 2))) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          refine (mul_le_mul hAb hBb hB (by positivity)).trans_eq ?_
          simp only [mul_pow, div_pow]
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
        have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
        exact hm.trans ((mul_le_mul_of_nonneg_left
          (hsqrt_prod.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrt2 (by positivity)) (Real.exp_nonneg _)))
          (by positivity)).trans_eq (by ring))
    have hdP_min : ∫ ω, (d_P ω) ^ 2 ∂μ ≤
        C_emp * (1 + D_ε ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) :=
      hdualP_b.trans (div_le_div_of_nonneg_left (by positivity) hmin_pos
        (by exact_mod_cast min_le_left (n + 1) (m + 1)))
    have hdQ_min : ∫ ω, (d_Q ω) ^ 2 ∂μ ≤
        C_emp * (1 + D_ε ^ d) / ((min (n + 1) (m + 1) : ℕ) : ℝ) :=
      hdualQ_b.trans (div_le_div_of_nonneg_left (by positivity) hmin_pos
        (by exact_mod_cast min_le_right (n + 1) (m + 1)))
    have hp_um_min : ∫ ω, (U₁ ω) ^ 2 ∂μ ≤ C_pot * (1 + D_ε) ^ (5 * (d + 1)) *
        Real.exp (15 * D_ε ^ 2) / ((min (n + 1) (m + 1) : ℕ) : ℝ) :=
      hpot_um_b.trans (div_le_div_of_nonneg_left (by positivity) hmin_pos
        (by exact_mod_cast min_le_right (n + 1) (m + 1)))
    have hp_vm_min : ∫ ω, (U₃ ω) ^ 2 ∂μ ≤ C_pot * (1 + D_ε) ^ (5 * (d + 1)) *
        Real.exp (15 * D_ε ^ 2) / ((min (n + 1) (m + 1) : ℕ) : ℝ) :=
      hpot_vm_b.trans (div_le_div_of_nonneg_left (by positivity) hmin_pos
        (by exact_mod_cast min_le_right (n + 1) (m + 1)))
    have hsum_3 : ∫ ω, |W₂' ω| ∂μ ≤
        K_fast * (1 + D_ε) ^ (3 * (d + 1)) * Real.exp ((15 / 2 : ℝ) * D_ε ^ 2) /
          ((min (n + 1) (m + 1) : ℕ) : ℝ) := by
      have hle_i := integral_mono hW₂'_i hdom_W₂ hpt_W₂'
      rw [integral_add hcs12 hcs3.1, integral_add hcs1.1 hcs2.1] at hle_i
      have hb1 := hcs1.2; rw [one_mul] at hb1
      have hb2 := hcs2.2; rw [one_mul] at hb2
      have hb3 := hcs3.2; rw [one_mul] at hb3
      have ht1 := hb1.trans (hterm_le (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _) hdP_min hp_um_min)
      have ht2 := hb2.trans (hterm_le (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _) hdP_min hpot_nm_b)
      have ht3 := hb3.trans (hterm_le (integral_nonneg fun _ ↦ sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _) hdQ_min hp_vm_min)
      refine hle_i.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans ?_)
      have h3_eq : ∀ u : ℝ, u / ((min (n + 1) (m + 1) : ℕ) : ℝ) +
          u / ((min (n + 1) (m + 1) : ℕ) : ℝ) + u / ((min (n + 1) (m + 1) : ℕ) : ℝ) =
          (3 * u) / ((min (n + 1) (m + 1) : ℕ) : ℝ) := fun _ ↦ by ring
      rw [h3_eq]
      refine div_le_div_of_nonneg_right ?_ hmin_pos.le
      dsimp only [K_fast]
      have : 0 ≤ (1 + D_ε) ^ (3 * (d + 1)) * Real.exp ((15 / 2 : ℝ) * D_ε ^ 2) := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left (hint_abs_le.trans hsum_3) hε_pos.le).trans_eq (by ring)

/-! ### 2. Variance Invariance, `\eqref{CLTold}`, and **Theorem 3.6** -/

/-- Every optimal potential pair for $\sigma^2$-subgaussian marginals $P, Q$ at $\varepsilon > 0$
lies in $L^2(P) \times L^2(Q)$. -/
theorem memLp_two_optimalPotential {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0) {σ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : IsOptimalPotentialPair ε P Q f_star g_star) :
    MemLp f_star 2 P ∧ MemLp g_star 2 Q := by
  let E := EuclideanSpace ℝ (Fin d)
  have hleft : ∀ {M₁ M₂ : Measure E} [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂],
      IsEuclideanSubgaussian σ M₁ → IsEuclideanSubgaussian σ M₂ →
      ∀ {u v : E → ℝ}, IsOptimalPotentialPair ε M₁ M₂ u v → MemLp u 2 M₁ := by
    intro M₁ M₂ _ _ hM₁ hM₂ u v huv
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
    let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹
    have hM₁' := isEuclideanSubgaussian_rescaledMeasure hε hM₁
    have hM₂' := isEuclideanSubgaussian_rescaledMeasure hε hM₂
    obtain ⟨_, _, hnorm_ε⟩ := normalizedPotentialPair_spec hε hM₁ hM₂
    obtain ⟨c_sh, hu_sh, _⟩ := eq_add_const_of_isOptimalPotentialPair hε
      (hnorm_ε.isOptimalPotentialPair hε) huv
    obtain ⟨hu_resc, _⟩ := normalizedPotential_rescaled_eq hε hM₁ hM₂
    obtain ⟨C₀, _, hC₀_pos, _, hgl⟩ := global_potential_bounds_subgaussian (d := d) 0
    obtain ⟨_, _, hbd0, -⟩ := hgl hM₁' hM₂'
      (normalizedPotentialPair_spec one_ne_zero hM₁' hM₂').2.2
    let B₁ : ℝ := (ε : ℝ) * (C₀ * (1 + (a * σ) ^ 4)) * (1 + a ^ 2) + |c_sh|
    have hpt : ∀ x : E, |u x| ≤ B₁ * (1 + ‖x‖ ^ 2) := fun x ↦ by
      have hueq : u x = (ε : ℝ) *
          normalizedPotentialLeft 1 (rescaledMeasure ε M₁) (rescaledMeasure ε M₂) (a • x) +
          c_sh := (hu_sh x).trans (by rw [hu_resc])
      have hb := (hbd0 (a • x)).1
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hb
      have h1 : 1 + a ^ 2 * ‖x‖ ^ 2 ≤ (1 + a ^ 2) * (1 + ‖x‖ ^ 2) := by
        nlinarith [sq_nonneg a, sq_nonneg ‖x‖]
      rw [hueq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hε_pos.le]
      have h3 := mul_le_mul_of_nonneg_left
        (hb.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) hε_pos.le
      dsimp only [B₁, a] at h3 ⊢
      rw [mul_pow]
      have : 0 ≤ |c_sh| * ‖x‖ ^ 2 := by positivity
      linarith
    have hopt := (isOptimalPotentialPair_iff ε M₁ M₂ u v).1 huv
    rw [memLp_two_iff_integrable_sq hopt.1.aestronglyMeasurable]
    have hdom : Integrable (fun x : E ↦ 2 * B₁ ^ 2 * (1 + ‖x‖ ^ 4)) M₁ :=
      ((integrable_const 1).add (hM₁.integrable_norm_pow 4)).const_mul _
    refine hdom.mono' (hopt.1.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
    rw [sq_abs, mul_pow] at hsq
    have h14 : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 4) := by
      nlinarith [sq_nonneg (1 - ‖x‖ ^ 2), show (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 by ring]
    exact hsq.trans ((mul_le_mul_of_nonneg_left h14 (sq_nonneg B₁)).trans_eq (by ring))
  exact ⟨hleft hP hQ hfg, hleft hQ hP (isOptimalPotentialPair_symm hfg)⟩

/-- Invariance of asymptotic potential variances $\mathrm{Var}_P(f^*_\varepsilon)$ and
$\mathrm{Var}_Q(g^*_\varepsilon)$ under choice of optimal potential pair
(`sinkhornFINAL.tex:453–454`). -/
theorem variance_optimalPotential_eq {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f₁ g₁ f₂ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsOptimalPotentialPair ε P Q f₁ g₁) (h₂ : IsOptimalPotentialPair ε P Q f₂ g₂) :
    Var[f₁; P] = Var[f₂; P] ∧ Var[g₁; Q] = Var[g₂; Q] := by
  obtain ⟨K, hfK, hgK⟩ := eq_add_const_of_isOptimalPotentialPair hε h₁ h₂
  have hopt₁ := (isOptimalPotentialPair_iff ε P Q f₁ g₁).1 h₁
  have hf_eq : f₂ = fun x ↦ f₁ x + K := funext hfK
  have hg_eq : g₂ = fun y ↦ g₁ y - K := funext hgK
  rw [hf_eq, hg_eq, variance_add_const hopt₁.1.aestronglyMeasurable K,
    variance_sub_const hopt₁.2.1.aestronglyMeasurable K]
  exact ⟨rfl, rfl⟩

private lemma oneSample_linear_clt {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (∫ x, f_star x ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d))) -
          ∫ x, f_star x ∂P))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 (Var[f_star; P]).toNNReal) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hopt := (isOptimalPotentialPair_iff ε P Q f_star g_star).1 hfg_star
  have hf_lp := (memLp_two_optimalPotential hε hP hQ hfg_star).1
  let Z : ℕ → Ω₀ → ℝ := fun k ω ↦ f_star (X k ω)
  have hZ_ind : iIndepFun Z μ := hX_ind.comp (fun _ ↦ f_star) (fun _ ↦ hopt.1)
  have hZ_id : ∀ i, IdentDistrib (Z i) (Z 0) μ μ :=
    fun i ↦ ((hX_law i).identDistrib (hX_law 0)).comp hopt.1
  have hZ_lp : MemLp (Z 0) 2 μ := by
    have hpres : MeasurePreserving (X 0) μ P := ⟨hX_m 0, (hX_law 0).map_eq⟩
    exact hf_lp.comp_measurePreserving hpres
  have hZ_mean : μ[Z 0] = ∫ x, f_star x ∂P :=
    (integral_map (hX_m 0).aemeasurable hopt.1.aestronglyMeasurable).symm.trans
      (by rw [(hX_law 0).map_eq])
  have hZ_var : Var[Z 0; μ] = Var[f_star; P] := by
    have hpres : MeasurePreserving (X 0) μ P := ⟨hX_m 0, (hX_law 0).map_eq⟩
    exact hpres.variance_fun_comp hopt.1.aemeasurable
  have hclt0 := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    (Y := (id : ℝ → ℝ)) (P' := gaussianReal 0 (Var[Z 0; μ]).toNNReal)
    ⟨aemeasurable_id, Measure.map_id⟩ hZ_lp hZ_ind hZ_id
  rw [hZ_var] at hclt0
  have hshift : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
        (∑ k ∈ Finset.range (n + 1), Z k ω - ((n + 1 : ℕ) : ℝ) * μ[Z 0]))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 (Var[f_star; P]).toNNReal) :=
    ⟨fun n ↦ hclt0.forall_aemeasurable (n + 1), aemeasurable_id,
      hclt0.tendsto.comp (tendsto_add_atTop_nat 1)⟩
  refine hshift.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (EventuallyEq.rfl)
  dsimp only [Z]
  rw [hZ_mean, integral_empiricalMeasure_eq_empiricalExpectation,
    ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun k ↦ f_star (X k ω)) (n + 1)]
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  have hrt_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN_pos).ne'
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
  change (Real.sqrt N)⁻¹ * (∑ k ∈ Finset.range (n + 1), f_star (X k ω) - N * ∫ x, f_star x ∂P) =
    Real.sqrt N * (N⁻¹ * ∑ k ∈ Finset.range (n + 1), f_star (X k ω) - ∫ x, f_star x ∂P)
  apply mul_left_cancel₀ hrt_ne
  calc Real.sqrt N * ((Real.sqrt N)⁻¹ *
        (∑ k ∈ Finset.range (n + 1), f_star (X k ω) - N * ∫ x, f_star x ∂P))
    _ = ∑ k ∈ Finset.range (n + 1), f_star (X k ω) - N * ∫ x, f_star x ∂P := by
        field_simp [hrt_ne]
    _ = (Real.sqrt N * Real.sqrt N) *
        (N⁻¹ * ∑ k ∈ Finset.range (n + 1), f_star (X k ω) - ∫ x, f_star x ∂P) := by
        rw [hsq]; field_simp [hN_pos.ne']
    _ = Real.sqrt N * (Real.sqrt N *
        (N⁻¹ * ∑ k ∈ Finset.range (n + 1), f_star (X k ω) - ∫ x, f_star x ∂P)) := by ring

/-- **Theorem 3.6** (, `sinkhornFINAL.tex:458–467`): central limit theorem for
empirical entropic transportation costs centered at the true population cost $S_\varepsilon(P, Q)$,
in both the one-sample and two-sample regimes. -/
theorem entropicCost_natural_clt {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_m : ∀ j, Measurable (Y j)) (hY_ind : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star) :
    let Pn : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d)));
    let Qm : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω m ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
        Measure (EuclideanSpace ℝ (Fin d)));
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε (Pn ω n) Q - entropicCost ε P Q))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 (Var[f_star; P]).toNNReal) ∧
    (IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) μ →
      ∀ {m : ℕ → ℕ} {lam : ℝ}, 0 < lam → lam < 1 →
      Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ)))
        atTop (𝓝 lam) →
      TendstoInDistribution
        (fun (n : ℕ) ω ↦
          Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
              (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
            (entropicCost ε (Pn ω n) (Qm ω (m n)) - entropicCost ε P Q))
        atTop (id : ℝ → ℝ) (fun _ ↦ μ)
        (gaussianReal 0 ((1 - lam) * Var[f_star; P] + lam * Var[g_star; Q]).toNNReal)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨h1_lin, h2_lin, h1_L1, h2_L1⟩ := entropicCost_linearization_L1_tendsto_zero hε hP hQ
    hX_m hX_ind hX_law hY_m hY_ind hY_law hfg_star
  refine ⟨?_, fun hXY_ind {m lam} hlam_pos hlam_lt1 hlam_lim ↦ ?_⟩
  · -- (i) One-sample natural CLT
    have hclt_lin := oneSample_linear_clt hε hP hQ hX_m hX_ind hX_law hfg_star
    have hrem_prob := tendstoInMeasure_zero_of_tendsto_L1
      (fun n ↦ (h1_lin n).2.2) h1_L1
    exact tendstoInDistribution_of_tendstoInMeasure_sub
      (fun n ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
          entropicCost ε P Q))
      (id : ℝ → ℝ) hclt_lin hrem_prob
      (fun n ↦ (((h1_lin n).1.sub (integrable_const _)).const_mul _).aemeasurable)
  · -- (ii) Two-sample natural CLT
    -- Step 1: `m n → ∞` from `(n + 1) / (n + m n + 2) → lam < 1`
    have hm_top : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      let mid := (1 + lam) / 2
      have hlam_lt_mid : lam < mid := by dsimp only [mid]; linarith
      have hmid_lt1 : mid < 1 := by dsimp only [mid]; linarith
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hlam_lim).2 mid hlam_lt_mid)
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((mid / (1 - mid)) * ((M + 1 : ℕ) : ℝ))
      refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
      have hr : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ)) < mid :=
        hN₀ n ((le_max_left N₀ N₁).trans hn)
      have hn_gt : (mid / (1 - mid)) * ((M + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) :=
        hN₁.trans_le (by exact_mod_cast ((le_max_right N₀ N₁).trans hn).trans (Nat.le_succ n))
      rw [div_lt_iff₀ (by positivity)] at hr
      have h1m : 0 < 1 - mid := by linarith
      have hmul1 : (1 - mid) * ((n + 1 : ℕ) : ℝ) < mid * ((m n + 1 : ℕ) : ℝ) := by linarith
      have hmul0 := mul_lt_mul_of_pos_left hn_gt h1m
      rw [show (1 - mid) * ((mid / (1 - mid)) * ((M + 1 : ℕ) : ℝ)) =
        mid * ((M + 1 : ℕ) : ℝ) by field_simp [h1m.ne']] at hmul0
      have hmid_pos : 0 < mid := by dsimp only [mid]; linarith
      have hlt_real : ((M + 1 : ℕ) : ℝ) < ((m n + 1 : ℕ) : ℝ) :=
        lt_of_mul_lt_mul_left (hmul0.trans hmul1) hmid_pos.le
      have hlt_nat : M + 1 < m n + 1 := by exact_mod_cast hlt_real
      omega
    -- Step 2: Individual 1-sample CLTs for `A_n` and `B_{m n}` + scalar weights `a_n, b_n`
    let A : ℕ → Ω₀ → ℝ := fun n ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
      (∫ x, f_star x ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
        ∫ x, f_star x ∂P)
    let B : ℕ → Ω₀ → ℝ := fun k ω ↦ Real.sqrt ((k + 1 : ℕ) : ℝ) *
      (∫ y, g_star y ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) k : Measure E) -
        ∫ y, g_star y ∂Q)
    have hA_clt := oneSample_linear_clt hε hP hQ hX_m hX_ind hX_law hfg_star
    have hB_clt0 := oneSample_linear_clt hε hQ hP hY_m hY_ind hY_law
      (isOptimalPotentialPair_symm hfg_star)
    have hB_clt : TendstoInDistribution (fun n ω ↦ B (m n) ω) atTop (id : ℝ → ℝ)
        (fun _ ↦ μ) (gaussianReal 0 (Var[g_star; Q]).toNNReal) :=
      ⟨fun n ↦ hB_clt0.forall_aemeasurable (m n), aemeasurable_id,
        hB_clt0.tendsto.comp hm_top⟩
    let a_seq : ℕ → ℝ := fun n ↦
      Real.sqrt (((m n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ)))
    let b_seq : ℕ → ℝ := fun n ↦
      Real.sqrt (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ)))
    have ha_lim : Tendsto a_seq atTop (𝓝 (Real.sqrt (1 - lam))) := by
      have hsub : Tendsto (fun n ↦
          ((m n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) atTop
          (𝓝 (1 - lam)) := by
        refine (tendsto_const_nhds.sub hlam_lim).congr fun n ↦ ?_
        have hpos : (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [hpos]; ring
      exact (Real.continuous_sqrt.tendsto _).comp hsub
    have hb_lim : Tendsto b_seq atTop (𝓝 (Real.sqrt lam)) :=
      (Real.continuous_sqrt.tendsto _).comp hlam_lim
    have hconst_in_meas : ∀ {u : ℕ → ℝ} {c : ℝ}, Tendsto u atTop (𝓝 c) →
        TendstoInMeasure μ (fun n (_ : Ω₀) ↦ u n) atTop (fun _ ↦ c) := by
      intro u c hu
      rw [tendstoInMeasure_iff_measureReal_norm]
      intro δ hδ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Metric.tendsto_nhds.1 hu δ hδ] with n hn
      rw [Real.dist_eq] at hn
      have hemp : {ω : Ω₀ | δ ≤ ‖u n - c‖} = ∅ :=
        eq_empty_of_forall_notMem fun _ hω ↦ absurd (by rwa [Real.norm_eq_abs] at hω) (not_le.2 hn)
      rw [hemp, measureReal_empty]
    have haA_clt := hA_clt.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (continuous_snd.mul continuous_fst)
      (hconst_in_meas ha_lim) (fun _ ↦ aemeasurable_const)
    have hbB_clt := hB_clt.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (continuous_snd.mul continuous_fst)
      (hconst_in_meas hb_lim) (fun _ ↦ aemeasurable_const)
    -- Step 3: Independence of `a_seq n * A n` and `b_seq n * B (m n)` + Lévy continuity
    have hopt := (isOptimalPotentialPair_iff ε P Q f_star g_star).1 hfg_star
    have hind_n : ∀ n : ℕ,
        (fun ω ↦ a_seq n * A n ω) ⟂ᵢ[μ] (fun ω ↦ b_seq n * B (m n) ω) := fun n ↦ by
      let Φ : (ℕ → E) → ℝ := fun seq ↦ a_seq n * (Real.sqrt ((n + 1 : ℕ) : ℝ) *
        ((((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), f_star (seq i)) - ∫ x, f_star x ∂P))
      let Ψ : (ℕ → E) → ℝ := fun seq ↦ b_seq n * (Real.sqrt ((m n + 1 : ℕ) : ℝ) *
        ((((m n + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m n + 1), g_star (seq j)) - ∫ y, g_star y ∂Q))
      have hΦ_m : Measurable Φ :=
        measurable_const.mul (measurable_const.mul
          ((measurable_const.mul (Finset.univ.measurable_fun_sum fun (i : Fin (n + 1)) _ ↦
            hopt.1.comp (measurable_pi_apply (i : ℕ)))).sub measurable_const))
      have hΨ_m : Measurable Ψ :=
        measurable_const.mul (measurable_const.mul
          ((measurable_const.mul (Finset.univ.measurable_fun_sum fun (j : Fin (m n + 1)) _ ↦
            hopt.2.1.comp (measurable_pi_apply (j : ℕ)))).sub measurable_const))
      have hA_eq : (fun ω ↦ a_seq n * A n ω) = Φ ∘ (fun ω i ↦ X i ω) := funext fun ω ↦ by
        dsimp only [A, Φ, Function.comp_apply]
        rw [integral_empiricalMeasure_eq_empiricalExpectation,
          ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
      have hB_eq : (fun ω ↦ b_seq n * B (m n) ω) = Ψ ∘ (fun ω j ↦ Y j ω) := funext fun ω ↦ by
        dsimp only [B, Ψ, Function.comp_apply]
        rw [integral_empiricalMeasure_eq_empiricalExpectation,
          ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
      rw [hA_eq, hB_eq]
      exact hXY_ind.comp hΦ_m hΨ_m
    let v_tot : ℝ≥0 := ((1 - lam) * Var[f_star; P] + lam * Var[g_star; Q]).toNNReal
    have hsum_clt : TendstoInDistribution
        (fun n ω ↦ a_seq n * A n ω + b_seq n * B (m n) ω) atTop (id : ℝ → ℝ)
        (fun _ ↦ μ) (gaussianReal 0 v_tot) := by
      have hm_sum : ∀ n, AEMeasurable (fun ω ↦ a_seq n * A n ω + b_seq n * B (m n) ω) μ :=
        fun n ↦ (haA_clt.forall_aemeasurable n).add (hbB_clt.forall_aemeasurable n)
      refine ⟨hm_sum, aemeasurable_id, ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_⟩
      have hcf_A := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 haA_clt.tendsto t
      have hcf_B := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hbB_clt.tendsto t
      have hprod_cf := hcf_A.mul hcf_B
      have hfn_cf : (fun n ↦ charFun (μ.map (fun ω ↦ a_seq n * A n ω + b_seq n * B (m n) ω)) t) =
          fun n ↦ charFun (μ.map (fun ω ↦ a_seq n * A n ω)) t *
            charFun (μ.map (fun ω ↦ b_seq n * B (m n) ω)) t :=
        funext fun n ↦ by
          have h := (hind_n n).charFun_map_fun_add_eq_mul
            (haA_clt.forall_aemeasurable n) (hbB_clt.forall_aemeasurable n)
          exact congr_fun h t
      have hlim_cf : charFun ((gaussianReal 0 (Var[f_star; P]).toNNReal).map
            (fun x ↦ Real.sqrt (1 - lam) * x)) t *
          charFun ((gaussianReal 0 (Var[g_star; Q]).toNNReal).map
            (fun y ↦ Real.sqrt lam * y)) t =
          charFun ((gaussianReal 0 v_tot).map (id : ℝ → ℝ)) t := by
        rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, Measure.map_id,
          charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal,
          ← Complex.exp_add]
        congr 1
        have hvP : ((Var[f_star; P]).toNNReal : ℝ) = Var[f_star; P] :=
          Real.coe_toNNReal _ (variance_nonneg _ _)
        have hvQ : ((Var[g_star; Q]).toNNReal : ℝ) = Var[g_star; Q] :=
          Real.coe_toNNReal _ (variance_nonneg _ _)
        have hvt : (v_tot : ℝ) = (1 - lam) * Var[f_star; P] + lam * Var[g_star; Q] :=
          Real.coe_toNNReal _ (add_nonneg
            (mul_nonneg (by linarith) (variance_nonneg _ _))
            (mul_nonneg hlam_pos.le (variance_nonneg _ _)))
        have hsq1 : (Real.sqrt (1 - lam)) ^ 2 = 1 - lam := Real.sq_sqrt (by linarith)
        have hsq2 : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam_pos.le
        simp only [mul_zero, NNReal.coe_mul, NNReal.coe_mk, hvP, hvQ, hvt, hsq1, hsq2]
        push_cast
        ring
      change Tendsto (fun n ↦ charFun (μ.map (fun ω ↦ a_seq n * A n ω + b_seq n * B (m n) ω)) t)
        atTop (𝓝 (charFun ((gaussianReal 0 v_tot).map (id : ℝ → ℝ)) t))
      rw [hfn_cf, ← hlim_cf]
      exact hprod_cf
    -- Step 4: Match `a_seq n * A n + b_seq n * B (m n)` with scaled linear term & add `R₂`
    have hlin_eq : ∀ (n : ℕ) (ω : Ω₀),
        a_seq n * A n ω + b_seq n * B (m n) ω =
        Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
          ((∫ x, f_star x ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
              ∫ x, f_star x ∂P) +
           (∫ y, g_star y ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) :
              Measure E) - ∫ y, g_star y ∂Q)) := fun n ω ↦ by
      dsimp only [a_seq, b_seq, A, B]
      have ha_prod : Real.sqrt (((m n + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
          Real.sqrt ((n + 1 : ℕ) : ℝ) =
          Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
      have hb_prod : Real.sqrt (((n + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
          Real.sqrt ((m n + 1 : ℕ) : ℝ) =
          Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
      rw [← mul_assoc, ← mul_assoc, ha_prod, hb_prod, ← mul_add]
    have hsum_clt' := hsum_clt.congr (fun n ↦ ae_of_all _ (hlin_eq n)) EventuallyEq.rfl
    have hrem2_L1 : Tendsto (fun n ↦ ∫ ω,
        |Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
          (entropicCost ε
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
              (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) -
            entropicCost ε P Q) -
         Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
          ((∫ x, f_star x ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
              ∫ x, f_star x ∂P) +
           (∫ y, g_star y ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) :
              Measure E) - ∫ y, g_star y ∂Q))| ∂μ) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N₀, hN₀⟩ := h2_L1 δ hδ
      obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.1 hm_top) N₀
      refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact hN₀ n (m n) (le_min ((le_max_left N₀ N₁).trans hn)
        (hN₁ n ((le_max_right N₀ N₁).trans hn)))
    have hrem2_prob := tendstoInMeasure_zero_of_tendsto_L1
      (fun n ↦ (h2_lin n (m n)).2) hrem2_L1
    exact tendstoInDistribution_of_tendstoInMeasure_sub
      (fun n ω ↦ Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m n + 1 : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) + ((m n + 1 : ℕ) : ℝ))) *
        (entropicCost ε
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) (m n) : Measure E) -
          entropicCost ε P Q))
      (id : ℝ → ℝ) hsum_clt' hrem2_prob
      (fun n ↦ (((h2_lin n (m n)).1.sub (integrable_const _)).const_mul _).aemeasurable)

/-- Mean-centered central limit theorem `\eqref{CLTold}` (`sinkhornFINAL.tex:450–452`):
$\sqrt{n + 1}(S_\varepsilon(P_n, Q) - \mathbb{E}[S_\varepsilon(P_n, Q)]) \xrightarrow{w}
\mathcal{N}(0, \mathrm{Var}_P(f^*_\varepsilon))$. -/
theorem entropicCost_meanCentered_clt {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star) :
    let Pn : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d)));
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε (Pn ω n) Q - ∫ ω', entropicCost ε (Pn ω' n) Q ∂μ))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 (Var[f_star; P]).toNNReal) := by
  let E := EuclideanSpace ℝ (Fin d)
  -- Dummy independent copy for the unused `Y` parameter of `entropicCost_natural_clt`
  -- Wait: `X` itself has i.i.d. law; for 1-sample we only need any i.i.d. `Q` sequence OR note:
  -- even simpler, prove directly from `oneSample_linear_clt` + `entropicCost_linearization`!
  let Pn : Ω₀ → ℕ → Measure E :=
    fun ω n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
  -- Construct deterministic bias + 1-sample linearization without needing a `Y` sequence on `Ω₀`:
  -- Pass `Ω₀ × (ℕ → E)` with `μ.prod (Measure.infinitePi fun _ ↦ Q)`, then project to `Ω₀`!
  let Ω₁ := Ω₀ × (ℕ → E)
  let νQ : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ Q
  let μ₁ : Measure Ω₁ := μ.prod νQ
  let X₁ : ℕ → Ω₁ → E := fun i p ↦ X i p.1
  let Y₁ : ℕ → Ω₁ → E := fun j p ↦ p.2 j
  have hX₁_m : ∀ i, Measurable (X₁ i) := fun i ↦ (hX_m i).comp measurable_fst
  have hY₁_m : ∀ j, Measurable (Y₁ j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hX₁_law : ∀ i, HasLaw (X₁ i) P μ₁ := fun i ↦
    ⟨(hX₁_m i).aemeasurable, by
      change (μ.prod νQ).map (X i ∘ Prod.fst) = P
      rw [← Measure.map_map (hX_m i) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
        (hX_law i).map_eq]⟩
  have hY₁_law : ∀ j, HasLaw (Y₁ j) Q μ₁ := fun j ↦
    ⟨(hY₁_m j).aemeasurable, by
      change (μ.prod νQ).map ((fun w : ℕ → E ↦ w j) ∘ Prod.snd) = Q
      rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul, Measure.infinitePi_map_eval (fun _ : ℕ ↦ Q) j]⟩
  have hX₁_ind : iIndepFun X₁ μ₁ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hX₁_m]
    have hcomp : (fun (p : Ω₁) (i : ℕ) ↦ X₁ i p) = (fun ω i ↦ X i ω) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_iff.2 hX_m) measurable_fst,
      show μ₁ = μ.prod νQ from rfl, Measure.map_fst_prod, measure_univ, one_smul,
      (iIndepFun_iff_map_fun_eq_infinitePi_map hX_m).1 hX_ind]
    congr 1; funext i
    exact (hX_law i).map_eq.trans (hX₁_law i).map_eq.symm
  have hY₁_ind : iIndepFun Y₁ μ₁ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hY₁_m]
    have hcomp : (fun (p : Ω₁) (j : ℕ) ↦ Y₁ j p) = Prod.snd := rfl
    rw [hcomp, show μ₁ = μ.prod νQ from rfl, Measure.map_snd_prod, measure_univ, one_smul]
    dsimp only [νQ]
    congr 1; funext j
    exact (hY₁_law j).map_eq.symm
  have hnat1 := (entropicCost_natural_clt hε hP hQ hX₁_m hX₁_ind hX₁_law
    hY₁_m hY₁_ind hY₁_law hfg_star).1
  have hbias1 := (entropicCost_bias_tendsto_zero hε hP hQ hX₁_m hX₁_ind hX₁_law
    hY₁_m hY₁_ind hY₁_law).2.1
  -- Project `hnat1` and `hbias1` from `μ₁ = μ.prod νQ` back to `μ`
  have hexp_eq : ∀ n, ∫ p, entropicCost ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X₁ i p) n : Measure E) Q ∂μ₁ =
      ∫ ω, entropicCost ε (Pn ω n) Q ∂μ := fun n ↦ by
    have hi := (integrable_entropicCost_empirical ε hP hQ hX₁_m hX₁_law hY₁_m hY₁_law hε).1 n
    rw [show μ₁ = μ.prod νQ from rfl, integral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change ∫ _, entropicCost ε (Pn ω n) Q ∂νQ = entropicCost ε (Pn ω n) Q
    rw [integral_const, probReal_univ, one_smul]
  have hnat_μ : TendstoInDistribution
      (fun (n : ℕ) ω ↦
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (entropicCost ε (Pn ω n) Q - entropicCost ε P Q))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (gaussianReal 0 (Var[f_star; P]).toNNReal) := by
    have hm_n : ∀ n, Measurable (fun ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε (Pn ω n) Q - entropicCost ε P Q)) := fun n ↦ by
      have heq : (fun ω ↦ entropicCost ε (Pn ω n) Q) =
          (fun w : Fin (n + 1) → E ↦ entropicCost ε
            (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) Q) ∘
          (fun ω (i : Fin (n + 1)) ↦ X i ω) :=
        funext fun _ ↦ by
          rw [Function.comp_apply]; dsimp only [Pn]; rw [empiricalMeasure_eq_fintype]
      have hm_c : Measurable (fun ω ↦ entropicCost ε (Pn ω n) Q) := by
        rw [heq]
        exact (continuous_entropicCost_empirical_oneSample (κ := Fin (n + 1)) hε hQ).measurable.comp
          (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i)
      exact measurable_const.mul (hm_c.sub measurable_const)
    refine ⟨fun n ↦ (hm_n n).aemeasurable, aemeasurable_id, hnat1.tendsto.congr fun n ↦ ?_⟩
    apply Subtype.ext
    change μ₁.map ((fun ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
      (entropicCost ε (Pn ω n) Q - entropicCost ε P Q)) ∘ Prod.fst) = _
    rw [← Measure.map_map (hm_n n) measurable_fst, show μ₁ = μ.prod νQ from rfl,
      Measure.map_fst_prod, measure_univ, one_smul]
  let b_n : ℕ → ℝ := fun n ↦ -(Real.sqrt ((n + 1 : ℕ) : ℝ) *
    (∫ ω', entropicCost ε (Pn ω' n) Q ∂μ - entropicCost ε P Q))
  have hb_zero : Tendsto b_n atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hbias1.congr fun n ↦ ?_
    dsimp only [b_n]
    rw [hexp_eq n, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hb_meas : TendstoInMeasure μ (fun n (_ : Ω₀) ↦ b_n n) atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro δ hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.1 hb_zero δ hδ] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    have hemp : {ω : Ω₀ | δ ≤ ‖b_n n - 0‖} = ∅ :=
      eq_empty_of_forall_notMem fun _ hω ↦
        absurd (by rwa [sub_zero, Real.norm_eq_abs] at hω) (not_le.2 hn)
    rw [hemp, measureReal_empty]
  have hadd := hnat_μ.add_of_tendstoInMeasure_const hb_meas (fun _ ↦ aemeasurable_const)
  refine (hadd.congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun x ↦ add_zero x))
  dsimp only [Pi.add_apply, b_n]; ring

end Papers.arxiv_2204_09105
