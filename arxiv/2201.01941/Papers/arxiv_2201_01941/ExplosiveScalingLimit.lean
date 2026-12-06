module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azam Imomov, "On conditioned limit
   structure of the Markov branching process without finite second moment", arXiv:2201.01941v1,
   https://arxiv.org/abs/2201.01941. Original paper copyright (c) 2021 Imomov A.A, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2201_01941.CriticalConditionedExtinction
public import «Papers».arxiv_2201_01941.ExplosiveLimitLaw
public import «Papers».arxiv_2201_01941.QProcessMoments
public import «Papers».arxiv_2201_01941.QProcessRatioLimits
public import «Papers».arxiv_2201_01941.QProcessStationary

import PaperLib.Analysis.Asymptotics.Karamata
import PaperLib.Analysis.Asymptotics.KaramataInverse

/-!
# Explosive Scaling Limit Theorem (Theorem 21), Counterexample, and Joint Benchmarks

This module completes the formalization of Azam A. Imomov's paper
*"On conditioned limit structure of the Markov Branching Process without finite second moment"*
(`arXiv:2201.01941v1`) under standard Lean axioms, proving:

- Moving-argument remainder and generating-function Laplace transform limits at
  $s_t = \exp(-\theta \mathcal{N}(t) / (\nu t)^{1 / \nu})$;
- **Theorem 21** (`main.tex` lines 1525–1600, Eqs. (4.28)–(4.31)): convergence of the scaled
  explosive MQP $\frac{\mathcal{N}(t)}{(\nu t)^{1/\nu}} W(t)$ in distribution to the continuous
  limiting law $G(x)$ with Laplace transform $(1 + \theta^\nu)^{-(1 + 1 / \nu)}$ (reducing at
  $\nu = 1$ to the first-order Erlang law $1 - e^{-x} - x e^{-x}$);
- A concrete counterexample on `powerLawCriticalMBPRates` refuting the non-uniform step
  $R(t; \theta(t)) / q(t) \to 1$ asserted in `main.tex` lines 1388–1389 and 1574–1575;
- Joint non-vacuity benchmarks witnessing that all standing hypotheses of both the critical
  heavy-tailed theory (`powerLawCriticalMBPRates`) and the non-critical restrictive theory
  (`binaryMBPRates 2 1`, `binaryMBPRates 1 2`) hold simultaneously.

## Main declarations

- `Papers.arxiv_2201_01941.tendsto_mbpRemainder_div_norming_exp`: moving-argument remainder ratio
  $R(t; e^{-\theta \mathcal{N}(t)/(\nu t)^{1/\nu}}) / (\mathcal{N}(t)/(\nu t)^{1/\nu}) \to
  \theta / (1 + \theta^\nu)^{1/\nu}$.
- `Papers.arxiv_2201_01941.tendsto_mqpPGF_exp_neg_norming`: Laplace limit
  $G_i(t; e^{-\theta \mathcal{N}(t)/(\nu t)^{1/\nu}}) \to (1 + \theta^\nu)^{-(1 + 1/\nu)}$.
- `Papers.arxiv_2201_01941.theorem21`: Theorem 21 scaling limit in both measure and series forms,
  Laplace–Stieltjes representation of $G(x)$, continuity, and $\nu = 1$ Erlang specialization.
- `Papers.arxiv_2201_01941.theorem21_proof_remainder_ratio_counterexample`: refutation of
  $R(t; \theta(t)) / q(t) \to 1$ and uniform convergence of $R(t; s) / q(t)$ on $[0, 1)$.
- `Papers.arxiv_2201_01941.powerLawCriticalMBPRates_joint_benchmark`,
  `Papers.arxiv_2201_01941.subcritical_supercritical_joint_benchmark`: joint domain benchmarks.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 4.2:
  - Theorem 21 (`lines 1525–1600`, Eqs. (4.28)–(4.31)):
    `tendsto_mbpRemainder_div_norming_exp`, `tendsto_mqpPGF_exp_neg_norming`, `theorem21`.
  - Lines 1388–1389 & 1574–1575 (`R(t; \theta(t)) / q(t) \to 1` and uniformity on `[0, 1)`):
    `theorem21_proof_remainder_ratio_counterexample`.

## Formalization notes

- In `main.tex` lines 1529 and 1574–1575 (together with lines 1388–1389 in the proof of
  Theorem 17), line 1529 prints $(\nu n)^{1/\nu}$ instead of $(\nu t)^{1/\nu}$, and the proofs
  claim $R(t; s) / R(t; 0) \to 1$ uniformly for $0 \le s < 1$ and $R(t; \theta(t)) / q(t) \to 1$.
  In fact, for $\theta > 0$ and $\theta(t) = \exp(-\theta \mathcal{N}(t) / (\nu t)^{1/\nu})$,
  $R(t; \theta(t)) / (\mathcal{N}(t)/(\nu t)^{1/\nu}) \to \theta / (1 + \theta^\nu)^{1/\nu}
  \ne 1$ (`tendsto_mbpRemainder_div_norming_exp`,
  `theorem21_proof_remainder_ratio_counterexample`), while $R(t; \theta(t)) / (1 - \theta(t))
  \to (1 + \theta^\nu)^{-1/\nu}$ still yields the true Theorem 21 limit via Karamata's uniform
  convergence theorem and Lemma 2(ii).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Measure-theoretic Laplace bridge for scaled MQP transition rows -/

section LaplaceMeasureBridge

private lemma mqpTransitionMeasure_real_apply {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) (P : ℕ → Prop) [DecidablePred P] :
    (mqpTransitionMeasure a i t).real {j : ℕ | P j} =
      ∑' j : ℕ, if P j then mqpTransitionProb a i j t else 0 := by
  have hs : Summable (fun j : ℕ ↦ if P j then mqpTransitionProb a i j t else 0) :=
    Summable.of_nonneg_of_le
      (fun j ↦ by split_ifs <;> [exact mqpTransitionProb_nonneg ha i j t; exact le_rfl])
      (fun j ↦ by split_ifs <;> [exact le_rfl; exact mqpTransitionProb_nonneg ha i j t])
      (summable_mqpTransitionProb ha hi ht)
  have hnn : ∀ j : ℕ, 0 ≤ if P j then mqpTransitionProb a i j t else 0 := fun j ↦ by
    split_ifs <;> [exact mqpTransitionProb_nonneg ha i j t; exact le_rfl]
  rw [measureReal_def, mqpTransitionMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
  have heq : (fun j : ℕ ↦ (ENNReal.ofReal (mqpTransitionProb a i j t) • Measure.dirac j)
        {j : ℕ | P j}) =
      fun j : ℕ ↦ ENNReal.ofReal (if P j then mqpTransitionProb a i j t else 0) := by
    ext j
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hPj : P j <;> simp [hPj]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hnn hs, ENNReal.toReal_ofReal (tsum_nonneg hnn)]

private lemma laplaceTransform_map_mqpTransitionMeasure {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i) {t scale θ : ℝ}
    (ht : 0 ≤ t) (hscale : 0 ≤ scale) (hθ : 0 < θ) :
    TauCeti.laplaceTransform
      ((mqpTransitionMeasure a i t).map (fun j : ℕ ↦ Real.toNNReal (scale * (j : ℝ)))) θ =
      mqpPGF a i t (Real.exp (-θ * scale)) := by
  let φ : ℕ → ℝ≥0 := fun j ↦ Real.toNNReal (scale * (j : ℝ))
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hint_c : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-(θ * (x : ℝ))))
      ((mqpTransitionMeasure a i t).map φ) :=
    (Real.continuous_exp.comp
      (continuous_neg.comp (continuous_const.mul continuous_subtype_val))).aestronglyMeasurable
  rw [TauCeti.laplaceTransform_apply, integral_map hφ_meas.aemeasurable hint_c]
  let s : ℝ := Real.exp (-θ * scale)
  have hs_pos : 0 < s := Real.exp_pos _
  have hs_le1 : s ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hθ.le) hscale)
  have hcongr : (fun j : ℕ ↦ Real.exp (-(θ * ((φ j : ℝ≥0) : ℝ)))) = fun j : ℕ ↦ s ^ j := by
    ext j
    dsimp only [φ, s]
    rw [Real.coe_toNNReal _ (mul_nonneg hscale (Nat.cast_nonneg j)), ← Real.exp_nat_mul]
    congr 1; ring
  rw [hcongr, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun j ↦ pow_nonneg
    hs_pos.le j) Measurable.of_discrete.aestronglyMeasurable]
  rw [mqpTransitionMeasure_def, MeasureTheory.lintegral_sum_measure]
  have hterm : ∀ j : ℕ, ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k)
      ∂(ENNReal.ofReal (mqpTransitionProb a i j t) • Measure.dirac j) =
      ENNReal.ofReal (mqpTransitionProb a i j t * s ^ j) := fun j ↦ by
    rw [MeasureTheory.lintegral_smul_measure, smul_eq_mul,
      MeasureTheory.lintegral_dirac' _ Measurable.of_discrete,
      ← ENNReal.ofReal_mul (mqpTransitionProb_nonneg ha i j t)]
  simp_rw [hterm]
  have hs_pgf : Summable (fun j : ℕ ↦ mqpTransitionProb a i j t * s ^ j) :=
    summable_mqpPGF ha hi ht (abs_le.mpr ⟨by linarith, hs_le1⟩)
  have hnn_pgf : ∀ j : ℕ, 0 ≤ mqpTransitionProb a i j t * s ^ j := fun j ↦
    mul_nonneg (mqpTransitionProb_nonneg ha i j t) (pow_nonneg hs_pos.le j)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn_pgf hs_pgf, ENNReal.toReal_ofReal (tsum_nonneg hnn_pgf),
    mqpPGF_def]

end LaplaceMeasureBridge

/-! ### 2. Moving-argument Karamata asymptotics and Theorem 21 -/

section TheoremTwentyOne

private lemma isEquivalent_integral_rpow_slowlyVarying_inv {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L) :
    (fun x : ℝ ↦ ∫ u in (1 : ℝ)..x, (u ^ (1 - ν) * L u)⁻¹) ~[atTop]
      (fun x : ℝ ↦ x ^ ν * (L x)⁻¹ / ν) := by
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, hL_sv, hL_meas, _hf_rep⟩
  have h_rpow_inv : ∀ {u : ℝ}, 0 < u → (u ^ (1 - ν) * L u)⁻¹ = u ^ (ν - 1) * (L u)⁻¹ :=
    fun {u} hu ↦ by rw [mul_inv, ← Real.rpow_neg hu.le]; congr 2; ring
  have hloc : LocallyIntegrableOn (fun u : ℝ ↦ u ^ (ν - 1) * (L u)⁻¹) (Ici 1) volume := by
    rw [MeasureTheory.locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]; intro K hK hKc
    obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall (0 : ℝ)
    have hK_sub : K ⊆ Icc 1 (max 1 B) := fun x hx ↦ ⟨hK hx,
      ((le_abs_self x).trans (by simpa [Real.dist_eq] using hB hx)).trans (le_max_right _ _)⟩
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left 1 B)).mp
      (intervalIntegrable_rpow_mul_slowlyVarying_inv ha hrv le_rfl (le_max_left 1 B))
    exact (hint.mono_set hK_sub).congr_fun
      (fun u hu ↦ h_rpow_inv (zero_lt_one.trans_le (hK hu))) hKc.measurableSet
  have h_kar := hL_sv.inv.isEquivalent_integral_rpow_mul hL_meas.inv (by linarith : -1 < ν - 1)
    zero_lt_one hloc
  have heq1 : (fun x : ℝ ↦ ∫ u in (1 : ℝ)..x, (u ^ (1 - ν) * L u)⁻¹) =ᶠ[atTop]
      fun x : ℝ ↦ ∫ u in (1 : ℝ)..x, u ^ (ν - 1) * (L u)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hx] at hu; exact h_rpow_inv (zero_lt_one.trans_le hu.1)
  exact heq1.isEquivalent.trans (h_kar.trans (EventuallyEq.isEquivalent
    (Filter.Eventually.of_forall fun _ ↦ by ring_nf)))

private lemma tendsto_one_sub_exp_div_of_tendsto_zero {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu_pos : ∀ᶠ x in l, 0 < u x) (hu_lim : Tendsto u l (𝓝 0)) :
    Tendsto (fun x ↦ (1 - Real.exp (-u x)) / u x) l (𝓝 1) := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_exp 0)
  rw [Real.exp_zero] at hsl
  have hneg : Tendsto (fun x ↦ -u x) l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using hu_lim.neg)
      (hu_pos.mono fun x hx ↦ neg_ne_zero.mpr hx.ne')
  refine (hsl.comp hneg).congr' (hu_pos.mono fun x hx ↦ ?_)
  change slope Real.exp 0 (-u x) = (1 - Real.exp (-u x)) / u x
  rw [slope_def_field, Real.exp_zero, sub_zero]
  field_simp [hx.ne']; ring

private lemma rpow_neg_one_add_rpow_neg_div {θ ν : ℝ} (hθ : 0 < θ) (hν0 : 0 < ν) :
    (1 + θ ^ (-ν)) ^ (-(1 / ν)) / θ = (1 + θ ^ ν) ^ (-(1 / ν)) := by
  have hfac : 1 + θ ^ (-ν) = (1 + θ ^ ν) * θ ^ (-ν) := by
    rw [add_mul, one_mul, ← Real.rpow_add hθ, add_neg_cancel, Real.rpow_zero]; ring
  have h1 : 0 ≤ 1 + θ ^ ν := by positivity
  have h2 : 0 ≤ θ ^ (-ν) := Real.rpow_nonneg hθ.le _
  rw [hfac, Real.mul_rpow h1 h2, ← Real.rpow_mul hθ.le, neg_mul_neg,
    mul_one_div_cancel hν0.ne', Real.rpow_one, mul_div_cancel_right₀ _ hθ.ne']

/-- Moving-argument remainder limit in the critical regularly varying regime: for any $\theta > 0$
and critical norming function $\mathcal{N}(t)$ satisfying (2.3), putting
$\theta(t) = \exp(-\theta \mathcal{N}(t) / (\nu t)^{1 / \nu})$ gives
$$
\frac{R(t; \theta(t))}{\mathcal{N}(t) / (\nu t)^{1 / \nu}}
  \longrightarrow \frac{\theta}{(1 + \theta^\nu)^{1 / \nu}} \quad \text{as } t \to +\infty.
$$
In particular, the claim $R(t; \theta(t)) / q(t) \to 1$ in `main.tex` lines 1574–1575 fails for
every $\theta > 0$. -/
theorem tendsto_mbpRemainder_div_norming_exp {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ} {N : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    (hN : IsCriticalNormingSeq L ν N) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto
      (fun t : ℝ ↦ mbpRemainder a t (Real.exp (-θ * (N t / (ν * t) ^ (1 / ν)))) /
        (N t / (ν * t) ^ (1 / ν)))
      atTop (𝓝 (θ / (1 + θ ^ ν) ^ (1 / ν))) := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, hL_sv, hL_meas, _hf_rep⟩
  rw [isCriticalNormingSeq_iff] at hN; rcases hN with ⟨hN_pos, hy_top, hN_lim⟩
  let scale : ℝ → ℝ := fun t ↦ N t / (ν * t) ^ (1 / ν)
  let y : ℝ → ℝ := fun t ↦ (ν * t) ^ (1 / ν) / N t
  let s : ℝ → ℝ := fun t ↦ Real.exp (-θ * scale t)
  have hscale_pos : ∀ᶠ t : ℝ in atTop, 0 < scale t :=
    (hN_pos.and (eventually_gt_atTop (0 : ℝ))).mono fun t ⟨hNt, ht⟩ ↦
      div_pos hNt (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 / ν))
  have hscale_lim : Tendsto scale atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hy_top).congr' ?_
    filter_upwards with t
    dsimp only [Function.comp_apply, y, scale]; rw [inv_div]
  have hs_mem : ∀ᶠ t : ℝ in atTop, s t ∈ Ioo (0 : ℝ) 1 :=
    hscale_pos.mono fun t hst ↦
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) hst)⟩
  have h1s_pos : ∀ᶠ t : ℝ in atTop, 0 < 1 - s t := hs_mem.mono fun _ hs ↦ sub_pos.mpr hs.2
  have h1s_rat : Tendsto (fun t : ℝ ↦ (1 - s t) / (θ * scale t)) atTop (𝓝 1) := by
    have hu := tendsto_one_sub_exp_div_of_tendsto_zero (u := fun t ↦ θ * scale t)
      (hscale_pos.mono fun _ ht ↦ mul_pos hθ ht)
      (by simpa using hscale_lim.const_mul θ)
    refine hu.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only [s]; rw [neg_mul]
  have h1s_lim : Tendsto (fun t : ℝ ↦ 1 - s t) atTop (𝓝 0) := by
    have h := (hscale_lim.const_mul θ).mul h1s_rat
    rw [mul_zero, zero_mul] at h
    refine h.congr' (hscale_pos.mono fun t hst ↦ ?_)
    field_simp [(mul_pos hθ hst).ne']
  have hu_top : Tendsto (fun t : ℝ ↦ 1 / (1 - s t)) atTop atTop := by
    simpa [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1s_lim h1s_pos)
  have hN_rpow : Tendsto (fun t : ℝ ↦ scale t ^ ν * L (y t) * (ν * t)) atTop (𝓝 1) := by
    have hpow := (Real.continuousAt_rpow_const (1 : ℝ) ν (Or.inl one_ne_zero)).tendsto.comp hN_lim
    rw [Real.one_rpow] at hpow
    refine hpow.congr' ?_
    filter_upwards [hN_pos, hy_top.eventually hL_sv.eventually_pos, eventually_gt_atTop (0 : ℝ)]
      with t hNt hLy ht
    have hνt : 0 < ν * t := mul_pos hν0 ht
    change (N t * (L (y t)) ^ (1 / ν)) ^ ν = scale t ^ ν * L (y t) * (ν * t)
    rw [Real.mul_rpow hNt.le (Real.rpow_nonneg hLy.le _), ← Real.rpow_mul hLy.le,
      one_div_mul_cancel hν0.ne', Real.rpow_one]
    dsimp only [scale]
    rw [Real.div_rpow hNt.le (Real.rpow_pos_of_pos hνt _).le, ← Real.rpow_mul hνt.le,
      one_div_mul_cancel hν0.ne', Real.rpow_one, div_mul_eq_mul_div,
      div_mul_cancel₀ _ hνt.ne']
  have hL_rat1 : Tendsto (fun t : ℝ ↦ L (1 / (1 - s t)) / L (y t)) atTop (𝓝 1) := by
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (hL_sv.tendstoUniformlyOn_div hL_meas (a := 1 / (2 * θ)) (b := 2 / θ) (by positivity))
    have hc_lim : Tendsto (fun t : ℝ ↦ scale t / (1 - s t)) atTop (𝓝 (1 / θ)) := by
      have h := (h1s_rat.inv₀ one_ne_zero).div_const θ
      rw [inv_one] at h
      refine h.congr' (hscale_pos.and h1s_pos |>.mono fun t ⟨hst, h1s⟩ ↦ ?_)
      field_simp [hθ.ne', hst.ne', h1s.ne']
    have hc_mem : ∀ᶠ t : ℝ in atTop, scale t / (1 - s t) ∈ Icc (1 / (2 * θ)) (2 / θ) :=
      hc_lim.eventually (Icc_mem_nhds (by
          rw [div_lt_div_iff₀ (by positivity) hθ]; linarith)
        (by
          rw [div_lt_div_iff₀ hθ hθ]; linarith))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((eventually_gt_atTop (0 : ℝ)).and
        (hscale_pos.and (h1s_pos.and (hc_mem.and (hy_top.eventually (hunif ε hε))))))
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨ht0, hst, h1s, hc_m, hy_u⟩ := hT t ht
    have hstep := hy_u (scale t / (1 - s t)) hc_m
    have heq_mul : scale t / (1 - s t) * y t = 1 / (1 - s t) := by
      have hNt_ne : N t ≠ 0 := fun h0 ↦ by simp [scale, h0] at hst
      dsimp only [scale, y]
      field_simp [hNt_ne, (Real.rpow_pos_of_pos (mul_pos hν0 ht0) _).ne', h1s.ne']
    rw [dist_comm, ← heq_mul]
    exact hstep
  have hM_div : Tendsto (fun t : ℝ ↦ mbpIntegralTransform a (s t) / t) atTop (𝓝 (θ ^ (-ν))) := by
    have h_int := isEquivalent_integral_rpow_slowlyVarying_inv ha hrv
    have hM_eq : (fun t : ℝ ↦ mbpIntegralTransform a (s t)) =ᶠ[atTop]
        fun t : ℝ ↦ ∫ x in (1 : ℝ)..(1 / (1 - s t)), (x ^ (1 - ν) * L x)⁻¹ :=
      hs_mem.mono fun t hst ↦ mbpIntegralTransform_eq_integral_rpow hrv hst.1.le hst.2
    have hM_asymp := hM_eq.isEquivalent.trans (h_int.comp_tendsto hu_top)
    have hne : ∀ᶠ t : ℝ in atTop, (1 / (1 - s t)) ^ ν * (L (1 / (1 - s t)))⁻¹ / ν ≠ 0 :=
      (h1s_pos.and (hu_top.eventually hL_sv.eventually_ne_zero)).mono fun t ⟨h1s, hLu⟩ ↦
        div_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (one_div_pos.mpr h1s) ν).ne'
          (inv_ne_zero hLu)) hν0.ne'
    have h_rat_M := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hM_asymp
    have h_rhs_div : Tendsto
        (fun t : ℝ ↦ ((1 / (1 - s t)) ^ ν * (L (1 / (1 - s t)))⁻¹ / ν) / t)
        atTop (𝓝 (θ ^ (-ν))) := by
      have h1s_pow := (Real.continuousAt_rpow_const 1 ν (Or.inl one_ne_zero)).tendsto.comp h1s_rat
      rw [Real.one_rpow] at h1s_pow
      have hprod := (h1s_pow.mul hL_rat1).mul hN_rpow
      rw [mul_one, mul_one] at hprod
      have hinv := (hprod.inv₀ one_ne_zero).const_mul (θ ^ (-ν))
      rw [inv_one, mul_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hscale_pos, h1s_pos,
        hy_top.eventually hL_sv.eventually_ne_zero,
        hu_top.eventually hL_sv.eventually_ne_zero] with t ht hst h1s hLy hLu
      have h1s_rpow : ((1 - s t) / (θ * scale t)) ^ ν =
          (1 - s t) ^ ν / (θ ^ ν * scale t ^ ν) := by
        rw [Real.div_rpow h1s.le (mul_pos hθ hst).le, Real.mul_rpow hθ.le hst.le]
      dsimp only [Function.comp_apply, y]
      rw [h1s_rpow, Real.rpow_neg hθ.le, one_div (1 - s t), Real.inv_rpow h1s.le]
      field_simp [ht.ne', hν0.ne', (Real.rpow_pos_of_pos hθ ν).ne',
        (Real.rpow_pos_of_pos hst ν).ne', (Real.rpow_pos_of_pos h1s ν).ne', hLy, hLu]
    have hres := h_rat_M.mul h_rhs_div
    rw [one_mul] at hres
    refine hres.congr' (hne.mono fun t hnet ↦ ?_)
    simp only [Pi.div_apply]
    rw [div_mul_div_cancel₀ hnet]
  have hR_pos : ∀ᶠ t : ℝ in atTop, 0 < mbpRemainder a t (s t) :=
    ((eventually_ge_atTop (0 : ℝ)).and hs_mem).mono fun t ⟨ht, hst⟩ ↦ by
      rw [mbpRemainder_def, hq1]; exact sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht hst.1.le hst.2)
  have hR_le0 : ∀ᶠ t : ℝ in atTop, mbpRemainder a t (s t) ≤ mbpRemainder a t 0 :=
    ((eventually_ge_atTop (0 : ℝ)).and hs_mem).mono fun t ⟨ht, hst⟩ ↦ by
      rw [mbpRemainder_def, mbpRemainder_def]
      exact sub_le_sub_left (monotoneOn_mbpPGF har t ⟨le_rfl, zero_le_one⟩
        ⟨hst.1.le, hst.2.le⟩ hst.1.le) _
  have hR_lim : Tendsto (fun t : ℝ ↦ mbpRemainder a t (s t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mbpRemainder_atTop ha le_rfl zero_lt_one)
      (hR_pos.mono fun _ h ↦ h.le) hR_le0
  have hz_top : Tendsto (fun t : ℝ ↦ 1 / mbpRemainder a t (s t)) atTop atTop := by
    simpa [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hR_lim hR_pos)
  let c : ℝ := (1 + θ ^ (-ν)) ^ (1 / ν)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let w : ℝ → ℝ := fun t ↦ c * y t
  have hw_top : Tendsto w atTop atTop := hy_top.const_mul_atTop hc_pos
  let g : ℝ → ℝ := fun x ↦ x ^ ν * (L x)⁻¹
  have hg_rv : Asymptotics.IsRegularlyVarying g ν := hL_sv.inv.rpow_mul ν
  have hg_meas : Measurable g := (measurable_id.pow_const ν).mul hL_meas.inv
  have h_gz : (fun t : ℝ ↦ g (1 / mbpRemainder a t (s t))) ~[atTop]
      (fun t : ℝ ↦ ν * (1 + θ ^ (-ν)) * t) := by
    have h_int := isEquivalent_integral_rpow_slowlyVarying_inv ha hrv
    have h_eq_lhs : (fun t : ℝ ↦ ∫ x in (1 : ℝ)..(1 / mbpRemainder a t (s t)),
          (x ^ (1 - ν) * L x)⁻¹) =ᶠ[atTop]
        fun t : ℝ ↦ t + mbpIntegralTransform a (s t) :=
      ((eventually_ge_atTop (0 : ℝ)).and hs_mem).mono fun t ⟨ht, hst⟩ ↦
        integral_rpow_mbpRemainder_eq ha hrv ht hst.1.le hst.2
    have h_gz_div := (h_eq_lhs.symm.isEquivalent.trans (h_int.comp_tendsto hz_top)).symm
    have h_sum_asymp : (fun t : ℝ ↦ t + mbpIntegralTransform a (s t)) ~[atTop]
        (fun t : ℝ ↦ (1 + θ ^ (-ν)) * t) := by
      refine Asymptotics.isEquivalent_of_tendsto_one ?_
      have h1 : Tendsto (fun t : ℝ ↦ (1 + mbpIntegralTransform a (s t) / t) / (1 + θ ^ (-ν)))
          atTop (𝓝 1) := by
        simpa [div_self (by positivity : (1 + θ ^ (-ν)) ≠ 0)] using
          ((tendsto_const_nhds (x := (1 : ℝ))).add hM_div).div_const (1 + θ ^ (-ν))
      refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
      simp only [Pi.div_apply]; field_simp [ht.ne']
    have htot := h_gz_div.trans h_sum_asymp
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hlim1 := (Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦
        mul_ne_zero (by positivity : 1 + θ ^ (-ν) ≠ 0) ht.ne')).mp htot
    refine hlim1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ ?_)
    simp only [Pi.div_apply, Function.comp_apply, g]
    field_simp [hν0.ne']
  have h_gw : (fun t : ℝ ↦ g (w t)) ~[atTop] (fun t : ℝ ↦ ν * (1 + θ ^ (-ν)) * t) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hL_wy := (hL_sv.tendsto_div hc_pos).comp hy_top
    have hlim := (hL_wy.mul hN_rpow).inv₀ (by norm_num : (1 : ℝ) * 1 ≠ 0)
    rw [mul_one, inv_one] at hlim
    refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).and
      (hscale_pos.and (hy_top.eventually hL_sv.eventually_ne_zero |>.and
        (hw_top.eventually hL_sv.eventually_ne_zero))) |>.mono fun t ⟨ht, hst, hLy, hLw⟩ ↦ ?_)
    have hy_pos : 0 < y t := by
      dsimp only [y, scale] at hst ⊢
      rw [← inv_div]
      exact inv_pos.mpr hst
    have hcν : c ^ ν = 1 + θ ^ (-ν) := by
      dsimp only [c]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν0.ne', Real.rpow_one]
    have hyν : y t ^ ν = (scale t ^ ν)⁻¹ := by
      dsimp only [y, scale]; rw [← Real.inv_rpow hst.le, inv_div]
    have hLy' : L (y t) ≠ 0 := hLy
    have hLw' : L (c * y t) ≠ 0 := hLw
    change (L (c * y t) / L (y t) * (scale t ^ ν * L (y t) * (ν * t)))⁻¹ =
      (c * y t) ^ ν * (L (c * y t))⁻¹ / (ν * (1 + θ ^ (-ν)) * t)
    rw [Real.mul_rpow hc_pos.le hy_pos.le, hcν, hyν]
    field_simp [ht.ne', hν0.ne', (Real.rpow_pos_of_pos hst ν).ne', hLy', hLw',
      (by positivity : 1 + θ ^ (-ν) ≠ 0)]
  have hz_eq_w := hg_rv.isEquivalent_of_comp_isEquivalent hg_meas hν0.ne' hz_top hw_top
    (h_gz.trans h_gw.symm)
  have hR_eq := hz_eq_w.inv
  have hy_eq : ∀ t : ℝ, y t = (scale t)⁻¹ := fun t ↦ by dsimp only [y, scale]; rw [inv_div]
  have h_inv_lim := (Asymptotics.isEquivalent_iff_tendsto_one
    (hscale_pos.mono fun t hst ↦ by
      change (w t)⁻¹ ≠ 0
      dsimp only [w]
      rw [hy_eq]
      exact inv_ne_zero (mul_pos hc_pos (inv_pos.mpr hst)).ne')).mp hR_eq
  have h_final : Tendsto (fun t : ℝ ↦ mbpRemainder a t (s t) / scale t) atTop (𝓝 (c⁻¹ * 1)) := by
    refine (h_inv_lim.const_mul (c⁻¹)).congr' (hscale_pos.mono fun t hst ↦ ?_)
    dsimp only [Pi.div_apply, Pi.inv_apply, w]
    rw [one_div (mbpRemainder a t (s t)), inv_inv, hy_eq]
    field_simp [hc_pos.ne', hst.ne']
  rw [mul_one] at h_final
  have h_lim_eq : c⁻¹ = θ / (1 + θ ^ ν) ^ (1 / ν) := by
    dsimp only [c]
    have h1 := rpow_neg_one_add_rpow_neg_div hθ hν0
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + θ ^ (-ν)),
      Real.rpow_neg (by positivity : 0 ≤ 1 + θ ^ ν)] at h1
    have h2 := congrArg (· * θ) h1
    rw [div_mul_cancel₀ _ hθ.ne', mul_comm, ← div_eq_mul_inv] at h2
    exact h2
  rwa [← h_lim_eq]

/-- Moving-argument generating function limit in Theorem 21 (`main.tex` Eq. (4.28)): under
explosive regular variation (1.7) and norming property (2.3), for all $i \ge 1$ and $\theta > 0$,
$$
G_i\left(t; \exp\left(-\theta \frac{\mathcal{N}(t)}{(\nu t)^{1 / \nu}}\right)\right)
  \longrightarrow \frac{1}{(1 + \theta^\nu)^{1 + 1 / \nu}} \quad \text{as } t \to +\infty.
$$ -/
theorem tendsto_mqpPGF_exp_neg_norming {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ} {N : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hexp : IsExplosiveMQP a)
    (hrv : HasCriticalRegularVariation a ν L) (hN : IsCriticalNormingSeq L ν N)
    {i : ℕ} (hi : 1 ≤ i) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun t : ℝ ↦ mqpPGF a i t (Real.exp (-θ * (N t / (ν * t) ^ (1 / ν)))))
      atTop (𝓝 (1 / (1 + θ ^ ν) ^ (1 + 1 / ν))) := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hβ1 : mbpDecayBase a = 1 := (isExplosiveMQP_iff a).mp hexp
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, hL_sv, hL_meas, hf_rep⟩
  have hN_pos : ∀ᶠ t : ℝ in atTop, 0 < N t := (isCriticalNormingSeq_iff L ν N |>.mp hN).1
  have hy_top : Tendsto (fun t : ℝ ↦ (ν * t) ^ (1 / ν) / N t) atTop atTop :=
    (isCriticalNormingSeq_iff L ν N |>.mp hN).2.1
  let scale : ℝ → ℝ := fun t ↦ N t / (ν * t) ^ (1 / ν)
  let s : ℝ → ℝ := fun t ↦ Real.exp (-θ * scale t)
  have hscale_pos : ∀ᶠ t : ℝ in atTop, 0 < scale t :=
    (hN_pos.and (eventually_gt_atTop (0 : ℝ))).mono fun t ⟨hNt, ht⟩ ↦
      div_pos hNt (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 / ν))
  have hscale_lim : Tendsto scale atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hy_top).congr' ?_
    filter_upwards with t; dsimp only [Function.comp_apply, scale]; rw [inv_div]
  have hs_lim : Tendsto s atTop (𝓝 1) := by
    have hneg : Tendsto (fun t : ℝ ↦ -θ * scale t) atTop (𝓝 0) := by
      simpa using hscale_lim.const_mul (-θ)
    have hexp := (Real.continuous_exp.tendsto 0).comp hneg
    rw [Real.exp_zero] at hexp
    exact hexp
  have hs_mem : ∀ᶠ t : ℝ in atTop, s t ∈ Ioo (0 : ℝ) 1 :=
    hscale_pos.mono fun t hst ↦
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) hst)⟩
  have h1s_pos : ∀ᶠ t : ℝ in atTop, 0 < 1 - s t := hs_mem.mono fun _ hs ↦ sub_pos.mpr hs.2
  have h1s_rat : Tendsto (fun t : ℝ ↦ (1 - s t) / (θ * scale t)) atTop (𝓝 1) := by
    refine (tendsto_one_sub_exp_div_of_tendsto_zero (hscale_pos.mono fun _ h ↦ mul_pos hθ h)
      (by simpa using hscale_lim.const_mul θ)).congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp only [s]; rw [neg_mul]
  have h1s_lim : Tendsto (fun t : ℝ ↦ 1 - s t) atTop (𝓝 0) := by
    have h := (hscale_lim.const_mul θ).mul h1s_rat
    rw [mul_zero, zero_mul] at h
    refine h.congr' (hscale_pos.mono fun t hst ↦ ?_)
    field_simp [(mul_pos hθ hst).ne']
  have hu_top : Tendsto (fun t : ℝ ↦ 1 / (1 - s t)) atTop atTop := by
    simpa [Function.comp_def, one_div] using tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1s_lim h1s_pos)
  have hR_lim : Tendsto (fun t : ℝ ↦ mbpRemainder a t (s t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mbpRemainder_atTop ha le_rfl zero_lt_one)
      (((eventually_ge_atTop (0 : ℝ)).and hs_mem).mono fun t ⟨ht, hst⟩ ↦ by
        rw [mbpRemainder_def, hq1]
        exact (sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht hst.1.le hst.2)).le)
      (((eventually_ge_atTop (0 : ℝ)).and hs_mem).mono fun t ⟨ht, hst⟩ ↦ by
        rw [mbpRemainder_def, mbpRemainder_def]
        exact sub_le_sub_left (monotoneOn_mbpPGF har t ⟨le_rfl, zero_le_one⟩
          ⟨hst.1.le, hst.2.le⟩ hst.1.le) _)
  have hF_lim : Tendsto (fun t : ℝ ↦ mbpScaledPGF a t (s t) ^ (i - 1)) atTop (𝓝 1) := by
    have hsc : Tendsto (fun t : ℝ ↦ mbpScaledPGF a t (s t)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hR_lim
      rw [sub_zero] at h
      refine h.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only; rw [mbpScaledPGF_apply, mbpRemainder_def, hq1, div_one]; ring
    simpa using hsc.pow (i - 1)
  have hR_div_1s : Tendsto (fun t : ℝ ↦ mbpRemainder a t (s t) / (1 - s t)) atTop
      (𝓝 ((1 + θ ^ ν) ^ (-(1 / ν)))) := by
    have h1s_mul : Tendsto (fun t : ℝ ↦ θ * ((1 - s t) / (θ * scale t))) atTop (𝓝 θ) := by
      simpa only [mul_one] using h1s_rat.const_mul θ
    have h1 := (tendsto_mbpRemainder_div_norming_exp ha hrv hN hθ).div h1s_mul hθ.ne'
    have hlim_eq : θ / (1 + θ ^ ν) ^ (1 / ν) / θ = (1 + θ ^ ν) ^ (-(1 / ν)) := by
      rw [div_right_comm, div_self hθ.ne', Real.rpow_neg (by positivity), one_div]
    rw [hlim_eq] at h1
    refine h1.congr' (hscale_pos.and h1s_pos |>.mono fun t ⟨hst, h1s⟩ ↦ ?_)
    change (mbpRemainder a t (s t) / scale t) / (θ * ((1 - s t) / (θ * scale t))) =
      mbpRemainder a t (s t) / (1 - s t)
    field_simp [hst.ne', hθ.ne', h1s.ne']
  have hL_rat : Tendsto (fun t : ℝ ↦ L (1 / mbpRemainder a t (s t)) / L (1 / (1 - s t)))
      atTop (𝓝 1) := by
    let c₀ : ℝ := (1 + θ ^ ν) ^ (1 / ν)
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
    have hc_lim : Tendsto (fun t : ℝ ↦ (1 - s t) / mbpRemainder a t (s t)) atTop (𝓝 c₀) := by
      have h := hR_div_1s.inv₀ (Real.rpow_pos_of_pos (by positivity) _).ne'
      rw [← Real.rpow_neg (by positivity), neg_neg] at h
      exact h.congr fun t ↦ inv_div _ _
    have hc_mem : ∀ᶠ t : ℝ in atTop, (1 - s t) / mbpRemainder a t (s t) ∈ Icc (c₀ / 2) (2 * c₀) :=
      hc_lim.eventually (Icc_mem_nhds (half_lt_self hc₀_pos) (by linarith))
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (hL_sv.tendstoUniformlyOn_div hL_meas (a := c₀ / 2) (b := 2 * c₀) (half_pos hc₀_pos))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (((eventually_ge_atTop (0 : ℝ)).and hs_mem).and
        (hc_mem.and (hu_top.eventually (hunif ε hε))))
    refine ⟨T, fun t ht ↦ ?_⟩
    obtain ⟨⟨ht0, hst⟩, hcm, hunif_t⟩ := hT t ht
    have hR_ne : mbpRemainder a t (s t) ≠ 0 := by
      rw [mbpRemainder_def, hq1]
      exact (sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht0 hst.1.le hst.2)).ne'
    have h1s_ne : 1 - s t ≠ 0 := (sub_pos.mpr hst.2).ne'
    have heq_mul : (1 - s t) / mbpRemainder a t (s t) * (1 / (1 - s t)) =
        1 / mbpRemainder a t (s t) := by
      field_simp [hR_ne, h1s_ne]
    simpa only [heq_mul, dist_comm] using hunif_t _ hcm
  have hpow_lim : Tendsto (fun t : ℝ ↦ (mbpRemainder a t (s t) / (1 - s t)) ^ (1 + ν)) atTop
      (𝓝 (1 / (1 + θ ^ ν) ^ (1 + 1 / ν))) := by
    have hp := (Real.continuousAt_rpow_const ((1 + θ ^ ν) ^ (-(1 / ν))) (1 + ν)
      (Or.inl (Real.rpow_pos_of_pos (by positivity) _).ne')).tendsto.comp hR_div_1s
    have hbase : ((1 + θ ^ ν) ^ (-(1 / ν))) ^ (1 + ν) = 1 / (1 + θ ^ ν) ^ (1 + 1 / ν) := by
      rw [← Real.rpow_mul (by positivity),
        show -(1 / ν) * (1 + ν) = -(1 + 1 / ν) by field_simp [hν0.ne']; ring,
        Real.rpow_neg (by positivity), ← one_div]
    rwa [hbase] at hp
  have htot := ((hF_lim.mul hs_lim).mul hpow_lim).mul hL_rat
  rw [one_mul, one_mul, mul_one] at htot
  refine htot.congr' (((eventually_ge_atTop (0 : ℝ)).and hs_mem).mono fun t ⟨ht, hst⟩ ↦ ?_)
  have hR_nn : 0 ≤ mbpRemainder a t (s t) := by
    rw [mbpRemainder_def, hq1]
    exact (sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht hst.1.le hst.2)).le
  have h1s_pos_t : 0 < 1 - s t := sub_pos.mpr hst.2
  have hF_mem : mbpPGF a t (s t) ∈ Ico (0 : ℝ) 1 :=
    ⟨mbpPGF_nonneg har t ⟨hst.1.le, hst.2.le⟩, mbpPGF_lt_one_of_lt_one ha ht hst.1.le hst.2⟩
  have hfs_pos : 0 < mbpInfinitesimalPGF a (s t) :=
    mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hst.1.le (hq1 ▸ hst.2)
  have hd := (hasDerivAt_mbpPGF_right ha ht hst.1.le hst.2 (hq1 ▸ hst.2.ne)).deriv
  dsimp only
  change _ = mqpPGF a i t (s t)
  rw [mqpPGF_eq ha hi ht ⟨hst.1.le, hst.2.le⟩, mqpSinglePGF_eq ha ht ⟨hst.1.le, hst.2⟩, hq1,
    one_mul, hβ1, Real.one_rpow, div_one, hd, hf_rep _ hF_mem, hf_rep (s t) ⟨hst.1.le, hst.2⟩,
    ← show mbpRemainder a t (s t) = 1 - mbpPGF a t (s t) by rw [mbpRemainder_def, hq1],
    Real.div_rpow hR_nn h1s_pos_t.le]
  have hL_ne : L (1 / (1 - s t)) ≠ 0 := by
    intro hL0
    rw [hf_rep (s t) ⟨hst.1.le, hst.2⟩, hL0, mul_zero] at hfs_pos
    exact lt_irrefl 0 hfs_pos
  have h1s_pow_ne : (1 - s t) ^ (1 + ν) ≠ 0 := (Real.rpow_pos_of_pos h1s_pos_t _).ne'
  field_simp [hL_ne, h1s_pow_ne]

/-- **Theorem 21** (`main.tex` lines 1525–1600, Eqs. (4.28)–(4.31)): if the MQP is explosive
($\beta = 1$) with critical regular variation (1.7) and norming function $\mathcal{N}(t)$ satisfying
(2.3), then for every $i \ge 1$:
1. For every $\theta > 0$,
   $G_i(t; \exp(-\theta \frac{\mathcal{N}(t)}{(\nu t)^{1 / \nu}})) \to
   (1 + \theta^\nu)^{-(1 + 1 / \nu)}$ as $t \to +\infty$;
2. For every $x \in \mathbb{R}$ (and in particular $x > 0$),
   $\mathbb{P}_i\{\frac{\mathcal{N}(t)}{(\nu t)^{1 / \nu}} W(t) < x\} =
   \sum_{j : \frac{\mathcal{N}(t)}{(\nu t)^{1 / \nu}} j < x} \mathcal{Q}_{ij}(t) \to G(x)$,
   where $G(x) = \mathrm{mqpExplosiveLimitCDF}\,\nu\,x$ is continuous on $\mathbb{R}$, vanishes for
   $x \le 0$, satisfies $\int_{[0, \infty)} e^{-\theta x}\,dG(x) = (1 + \theta^\nu)^{-(1 + 1/\nu)}$
   for all $\theta \ge 0$, and equals the first-order Erlang CDF $1 - e^{-x} - x e^{-x}$ for
   $x \ge 0$ when $\nu = 1$. -/
theorem theorem21 {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ} {N : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hexp : IsExplosiveMQP a)
    (hrv : HasCriticalRegularVariation a ν L) (hN : IsCriticalNormingSeq L ν N)
    {i : ℕ} (hi : 1 ≤ i) :
    (∀ θ > 0,
      Tendsto (fun t : ℝ ↦ mqpPGF a i t (Real.exp (-θ * (N t / (ν * t) ^ (1 / ν)))))
        atTop (𝓝 (1 / (1 + θ ^ ν) ^ (1 + 1 / ν)))) ∧
    (∀ x : ℝ,
      Tendsto (fun t : ℝ ↦ (mqpTransitionMeasure a i t).real
        {j : ℕ | N t / (ν * t) ^ (1 / ν) * (j : ℝ) < x})
        atTop (𝓝 (mqpExplosiveLimitCDF ν x))) ∧
    (∀ x : ℝ,
      Tendsto (fun t : ℝ ↦ ∑' j : ℕ,
        if N t / (ν * t) ^ (1 / ν) * (j : ℝ) < x then mqpTransitionProb a i j t else 0)
        atTop (𝓝 (mqpExplosiveLimitCDF ν x))) ∧
    Continuous (mqpExplosiveLimitCDF ν) ∧
    (∀ x ≤ 0, mqpExplosiveLimitCDF ν x = 0) ∧
    (∀ θ ≥ 0, ∫ x in Ici (0 : ℝ), Real.exp (-θ * x) ∂(mqpExplosiveLimitCDF ν).measure =
      1 / (1 + θ ^ ν) ^ (1 + 1 / ν)) ∧
    (ν = 1 → ∀ x ≥ 0, mqpExplosiveLimitCDF 1 x = 1 - Real.exp (-x) - x * Real.exp (-x)) := by
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, hν1, _hL_sv, _hL_meas, _hf_rep⟩
  have hN_pos : ∀ᶠ t : ℝ in atTop, 0 < N t := (isCriticalNormingSeq_iff L ν N |>.mp hN).1
  let scale : ℝ → ℝ := fun t ↦ N t / (ν * t) ^ (1 / ν)
  let μ : ℝ → Measure ℝ≥0 := fun t ↦
    (mqpTransitionMeasure a i t).map (fun j : ℕ ↦ Real.toNNReal (scale t * (j : ℝ)))
  have hscale_pos : ∀ᶠ t : ℝ in atTop, 0 < scale t :=
    (hN_pos.and (eventually_gt_atTop (0 : ℝ))).mono fun t ⟨hNt, ht⟩ ↦
      div_pos hNt (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 / ν))
  have hprob_μ : ∀ᶠ t : ℝ in atTop, IsProbabilityMeasure (μ t) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      have := isProbabilityMeasure_mqpTransitionMeasure ha hi ht
      exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (mqpExplosiveLimitMeasure ν) :=
    isProbabilityMeasure_mqpExplosiveLimitMeasure hν0 hν1
  have : NullSingletonClass ((mqpExplosiveLimitMeasure ν).map (Subtype.val : ℝ≥0 → ℝ)) :=
    nullSingletonClass_map_mqpExplosiveLimitMeasure hν0 hν1
  have hlap : ∀ θ > 0, Tendsto (fun t : ℝ ↦ TauCeti.laplaceTransform (μ t) θ)
      atTop (𝓝 (TauCeti.laplaceTransform (mqpExplosiveLimitMeasure ν) θ)) := by
    intro θ hθ
    have hval := (representsLaplace_mqpExplosiveLimitMeasure hν0 hν1).eq_laplaceTransform hθ.le
    rw [← hval, Real.rpow_neg (by positivity), ← one_div]
    refine (tendsto_mqpPGF_exp_neg_norming ha hexp hrv hN hi hθ).congr'
      (((eventually_ge_atTop (0 : ℝ)).and hscale_pos).mono fun t ⟨ht, hst⟩ ↦ ?_)
    exact (laplaceTransform_map_mqpTransitionMeasure ha hi ht hst.le hθ).symm
  have hmeas_tend : ∀ x : ℝ,
      Tendsto (fun t : ℝ ↦ (μ t).real {y : ℝ≥0 | (y : ℝ) < x}) atTop
        (𝓝 (mqpExplosiveLimitCDF ν x)) := by
    intro x
    simpa only [mqpExplosiveLimitCDF_def] using
      tendsto_measureReal_Iio_of_tendsto_laplaceTransform hprob_μ
        (mqpExplosiveLimitMeasure ν) hlap x
  have hprob_tend : ∀ x : ℝ,
      Tendsto (fun t : ℝ ↦ (mqpTransitionMeasure a i t).real {j : ℕ | scale t * (j : ℝ) < x})
        atTop (𝓝 (mqpExplosiveLimitCDF ν x)) := by
    intro x
    refine (hmeas_tend x).congr' (hscale_pos.mono fun t hst ↦ ?_)
    have hmap := map_measureReal_apply (μ := mqpTransitionMeasure a i t)
      (f := fun j : ℕ ↦ Real.toNNReal (scale t * (j : ℝ))) Measurable.of_discrete
      ((measurableSet_Iio (a := x)).preimage NNReal.continuous_coe.measurable)
    rw [show (μ t).real {y : ℝ≥0 | (y : ℝ) < x} = _ from hmap]
    congr 1; ext j
    change (Real.toNNReal (scale t * (j : ℝ)) : ℝ) < x ↔ scale t * (j : ℝ) < x
    rw [Real.coe_toNNReal _ (mul_nonneg hst.le (Nat.cast_nonneg j))]
  have hsum_tend : ∀ x : ℝ,
      Tendsto (fun t : ℝ ↦ ∑' j : ℕ,
        if scale t * (j : ℝ) < x then mqpTransitionProb a i j t else 0)
        atTop (𝓝 (mqpExplosiveLimitCDF ν x)) := by
    intro x
    refine (hprob_tend x).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    exact mqpTransitionMeasure_real_apply ha hi ht (fun j : ℕ ↦ scale t * (j : ℝ) < x)
  have hcont := (continuous_mqpExplosiveLimitCDF hν0 hν1).1
  have hcdf_props := integral_exp_neg_mul_mqpExplosiveLimitCDF hν0 hν1
  have hzero_le : ∀ x ≤ 0, mqpExplosiveLimitCDF ν x = 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · have h_neg : Tendsto (fun k : ℕ ↦ -(1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      have h0 : Tendsto (fun k : ℕ ↦ mqpExplosiveLimitCDF ν (-(1 / ((k : ℝ) + 1))))
          atTop (𝓝 (mqpExplosiveLimitCDF ν 0)) :=
        (hcont.tendsto 0).comp h_neg
      refine tendsto_nhds_unique h0 (tendsto_const_nhds.congr fun k ↦ ?_)
      exact (hcdf_props.2.1 _ (neg_lt_zero.mpr (one_div_pos.mpr (by positivity)))).symm
    · exact hcdf_props.2.1 x hlt
  refine ⟨fun _ hθ ↦ tendsto_mqpPGF_exp_neg_norming ha hexp hrv hN hi hθ,
    hprob_tend, hsum_tend, hcont, hzero_le, hcdf_props.2.2, ?_⟩
  rintro rfl x hx
  exact mqpExplosiveLimitCDF_one_eq_erlang.2.2 x hx

/-- Concrete counterexample on `powerLawCriticalMBPRates ν` ($\nu \in (0, 1]$, $\theta = 1$,
$N = \mathrm{mbpCriticalNorming}\,a\,\nu$) refuting both the moving-argument claim
$R(t; \theta(t)) / q(t) \to 1$ (`main.tex` lines 1574–1575) and uniform convergence
$R(t; s) / R(t; 0) \to 1$ for $0 \le s < 1$ (`main.tex` lines 1388–1389): along
$\theta(t) = \exp(-q(t)) \in [0, 1)$, $R(t; \theta(t)) / q(t) \to 2^{-1 / \nu} \ne 1$. -/
theorem theorem21_proof_remainder_ratio_counterexample {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) :
    let a := powerLawCriticalMBPRates ν
    let N := mbpCriticalNorming a ν
    HasFiniteBranchingMean a ∧ IsExplosiveMQP a ∧
      HasCriticalRegularVariation a ν (fun _ ↦ 1) ∧ IsCriticalNormingSeq (fun _ ↦ 1) ν N ∧
      Tendsto (fun t : ℝ ↦ mbpRemainder a t (Real.exp (-mbpSurvivalProb a t)) /
          mbpSurvivalProb a t) atTop (𝓝 (1 / (2 : ℝ) ^ (1 / ν))) ∧
      ¬ Tendsto (fun t : ℝ ↦ mbpRemainder a t (Real.exp (-mbpSurvivalProb a t)) /
          mbpSurvivalProb a t) atTop (𝓝 1) ∧
      ¬ TendstoUniformlyOn (fun t s : ℝ ↦ mbpRemainder a t s / mbpSurvivalProb a t)
          (fun _ ↦ 1) atTop (Ico (0 : ℝ) 1) := by
  intro a N
  obtain ⟨hfin, _, hexp, hrv, _⟩ := hasCriticalRegularVariation_powerLawCriticalMBPRates hν
  have hN := isCriticalNormingSeq_mbpCriticalNorming hfin hrv
  have hlim := tendsto_mbpRemainder_div_norming_exp hfin hrv hN zero_lt_one
  have hlim_eq : Tendsto
      (fun t : ℝ ↦ mbpRemainder a t (Real.exp (-mbpSurvivalProb a t)) / mbpSurvivalProb a t)
      atTop (𝓝 (1 / (2 : ℝ) ^ (1 / ν))) := by
    have hnorm_eq : (fun t : ℝ ↦ N t / (ν * t) ^ (1 / ν)) =ᶠ[atTop] mbpSurvivalProb a :=
      (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only [N]; rw [mbpCriticalNorming_def]
        exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (mul_pos hν.1 ht) _).ne'
    have heq : (fun t : ℝ ↦ mbpRemainder a t (Real.exp (-1 * (N t / (ν * t) ^ (1 / ν)))) /
          (N t / (ν * t) ^ (1 / ν))) =ᶠ[atTop]
        fun t : ℝ ↦ mbpRemainder a t (Real.exp (-mbpSurvivalProb a t)) / mbpSurvivalProb a t :=
      hnorm_eq.mono fun t ht ↦ by
        dsimp only at ht ⊢
        rw [show -1 * (N t / (ν * t) ^ (1 / ν)) = -mbpSurvivalProb a t by linarith, ht]
    simpa [one_add_one_eq_two, Real.one_rpow] using hlim.congr' heq
  have hne1 : 1 / (2 : ℝ) ^ (1 / ν) ≠ 1 := by
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / ν) := Real.one_lt_rpow one_lt_two (one_div_pos.mpr hν.1)
    exact ne_of_lt ((div_lt_one (zero_lt_one.trans hgt1)).mpr hgt1)
  have hnot_lim1 : ¬ Tendsto
      (fun t : ℝ ↦ mbpRemainder a t (Real.exp (-mbpSurvivalProb a t)) / mbpSurvivalProb a t)
      atTop (𝓝 1) := fun h ↦ hne1 (tendsto_nhds_unique hlim_eq h)
  refine ⟨hfin, hexp, hrv, hN, hlim_eq, hnot_lim1, fun hunif ↦ hnot_lim1 ?_⟩
  have har := hfin.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation hfin hrv
  have hq_pos : ∀ t ≥ 0, 0 < mbpSurvivalProb a t := fun t ht ↦ by
    rw [mbpSurvivalProb_def, hq1]
    exact sub_pos.mpr (mbpPGF_lt_one_of_lt_one hfin ht le_rfl one_pos)
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and (hunif ε hε))
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨ht0, htu⟩ := hT t ht
  have hexp_mem : Real.exp (-mbpSurvivalProb a t) ∈ Ico (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hq_pos t ht0))⟩
  simpa only [dist_comm] using htu (Real.exp (-mbpSurvivalProb a t)) hexp_mem

end TheoremTwentyOne

/-! ### 3. Intended-domain joint non-vacuity benchmarks -/

section JointBenchmarks

/-- Joint critical infinite-variance benchmark: for any $\nu \in (0, 1)$, the heavy-tailed rates
$a = \mathrm{powerLawCriticalMBPRates}\,\nu$, $L \equiv 1$, and
$N = \mathrm{mbpCriticalNorming}\,a\,\nu$ jointly satisfy all standing hypotheses of the
critical/explosive paper results with genuinely divergent second moment, yielding Theorems 2, 4,
8, 11, 17, 19, 20, and 21 simultaneously. -/
theorem powerLawCriticalMBPRates_joint_benchmark {ν : ℝ} (hν : ν ∈ Ioo (0 : ℝ) 1) :
    let a := powerLawCriticalMBPRates ν
    let N := mbpCriticalNorming a ν
    HasFiniteBranchingMean a ∧ IsCriticalMBP a ∧ IsExplosiveMQP a ∧
      HasCriticalRegularVariation a ν (fun _ ↦ 1) ∧ IsCriticalNormingSeq (fun _ ↦ 1) ν N ∧
      (¬ Summable (fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) - 1) * a j)) ∧
      ((fun t : ℝ ↦ (ν * t) ^ (1 + 1 / ν) * mbpTransitionProb a 1 1 t) ~[atTop]
        (fun t : ℝ ↦ N t / a 0)) ∧
      (∀ i ≥ 1, ∀ θ > 0,
        Tendsto (fun t : ℝ ↦ mqpPGF a i t (Real.exp (-θ * (N t / (ν * t) ^ (1 / ν)))))
          atTop (𝓝 (1 / (1 + θ ^ ν) ^ (1 + 1 / ν)))) ∧
      (∀ i ≥ 1, ∀ x : ℝ,
        Tendsto (fun t : ℝ ↦ (mqpTransitionMeasure a i t).real
          {j : ℕ | N t / (ν * t) ^ (1 / ν) * (j : ℝ) < x})
          atTop (𝓝 (mqpExplosiveLimitCDF ν x))) := by
  intro a N
  have hν_Ioc : ν ∈ Ioc (0 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
  obtain ⟨hfin, hcrit, hexp, hrv, hdiv⟩ :=
    hasCriticalRegularVariation_powerLawCriticalMBPRates hν_Ioc
  have hN := isCriticalNormingSeq_mbpCriticalNorming hfin hrv
  exact ⟨hfin, hcrit, hexp, hrv, hN, hdiv hν.2, theorem2 hfin hrv hN,
    fun i hi θ hθ ↦ (theorem21 hfin hexp hrv hN hi).1 θ hθ,
    fun i hi x ↦ (theorem21 hfin hexp hrv hN hi).2.1 x⟩

/-- Joint non-critical restrictive benchmark on subcritical (`binaryMBPRates 2 1`) and
supercritical (`binaryMBPRates 1 2`) branching processes: both jointly satisfy all standing
hypotheses of the non-critical and restrictive MQP theories (`HasFiniteBranchingMean`,
`IsRestrictiveMQP`, `HasXLogXCondition`, `HasMQPLogCondition`, `HasFiniteMQPMean`), yielding
Theorems 10, 16, 18, and Eq. (4.15) simultaneously. -/
theorem subcritical_supercritical_joint_benchmark :
    let a_sub := binaryMBPRates 2 1
    let a_sup := binaryMBPRates 1 2
    (IsSubcriticalMBP a_sub ∧ mbpExtinctionProb a_sub = 1 ∧ IsRestrictiveMQP a_sub ∧
      HasXLogXCondition a_sub ∧ HasMQPLogCondition a_sub ∧ HasFiniteMQPMean a_sub ∧
      HasSum (mqpStationaryDist a_sub) 1 ∧
      ∀ i ≥ 1, Tendsto (fun t : ℝ ↦ mqpTransitionProb a_sub i 1 t) atTop
        (𝓝 (|Real.log (mbpDecayBase a_sub)| / a_sub 0 * mbpAsymptoticFactor a_sub 0))) ∧
    (IsSupercriticalMBP a_sup ∧ mbpExtinctionProb a_sup = 1 / 2 ∧ IsRestrictiveMQP a_sup ∧
      HasXLogXCondition a_sup ∧ HasMQPLogCondition a_sup ∧ HasFiniteMQPMean a_sup ∧
      HasSum (mqpStationaryDist a_sup) 1 ∧
      ∀ i ≥ 1, Tendsto (fun t : ℝ ↦ mqpTransitionProb a_sup i 1 t) atTop
        (𝓝 (|Real.log (mbpDecayBase a_sup)| / a_sup 0 * mbpAsymptoticFactor a_sup 0))) := by
  intro a_sub a_sup
  have hsub := isSubcriticalMBP_binaryMBPRates two_pos zero_lt_one one_lt_two
  have hsup := isSupercriticalMBP_binaryMBPRates zero_lt_one two_pos one_lt_two
  have hfin_sub := hsub.hasFiniteBranchingMean
  have hfin_sup := hsup.hasFiniteBranchingMean
  have hq_sub : mbpExtinctionProb a_sub = 1 := by
    rw [mbpExtinctionProb_binaryMBPRates two_pos zero_lt_one]; norm_num
  have hq_sup : mbpExtinctionProb a_sup = 1 / 2 := by
    rw [mbpExtinctionProb_binaryMBPRates zero_lt_one two_pos]; norm_num
  have hres_sub : IsRestrictiveMQP a_sub :=
    (isRestrictiveMQP_iff_not_isCriticalMBP hfin_sub).mpr
      fun hc ↦ hsub.branchingMean_lt_zero.ne hc.branchingMean_eq_zero
  have hres_sup : IsRestrictiveMQP a_sup :=
    (isRestrictiveMQP_iff_not_isCriticalMBP hfin_sup).mpr
      fun hc ↦ hsup.branchingMean_pos.ne' hc.branchingMean_eq_zero
  have hx_sub : HasXLogXCondition a_sub := by
    rw [hasXLogXCondition_iff]
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [a_sub, binaryMBPRates_of_ge_three 2 1 (by omega : 3 ≤ j)]
  have hx_sup : HasXLogXCondition a_sup := by
    rw [hasXLogXCondition_iff]
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [a_sup, binaryMBPRates_of_ge_three 1 2 (by omega : 3 ≤ j)]
  have hlog_sub : HasMQPLogCondition a_sub :=
    hasMQPLogCondition_of_hasXLogXCondition hfin_sub.isMarkovBranchingRates hx_sub
  have hlog_sup : HasMQPLogCondition a_sup :=
    hasMQPLogCondition_of_hasXLogXCondition hfin_sup.isMarkovBranchingRates hx_sup
  have hmean_sub : HasFiniteMQPMean a_sub := by
    rw [hasFiniteMQPMean_iff]
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [mqpIntensity_of_ge_two a_sub (by omega : 2 ≤ j)]
    simp [a_sub, binaryMBPRates_of_ge_three 2 1 (by omega : 3 ≤ j)]
  have hmean_sup : HasFiniteMQPMean a_sup := by
    rw [hasFiniteMQPMean_iff]
    refine summable_of_ne_finset_zero (s := {0, 1, 2}) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [mqpIntensity_of_ge_two a_sup (by omega : 2 ≤ j)]
    simp [a_sup, binaryMBPRates_of_ge_three 1 2 (by omega : 3 ≤ j)]
  exact ⟨⟨hsub, hq_sub, hres_sub, hx_sub, hlog_sub, hmean_sub,
      ((isMQPInvariantDist_iff _ _).mp (theorem16 hfin_sub hres_sub hlog_sub).2.2.2).2,
      fun i hi ↦ theorem18 hfin_sub hres_sub hlog_sub hi⟩,
    ⟨hsup, hq_sup, hres_sup, hx_sup, hlog_sup, hmean_sup,
      ((isMQPInvariantDist_iff _ _).mp (theorem16 hfin_sup hres_sup hlog_sup).2.2.2).2,
      fun i hi ↦ theorem18 hfin_sup hres_sup hlog_sup hi⟩⟩

end JointBenchmarks

end Papers.arxiv_2201_01941
