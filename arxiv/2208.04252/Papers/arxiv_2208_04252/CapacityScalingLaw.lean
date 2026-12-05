module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Hao Xu, Xujie Zang,
   Hongwen Yang, "Capacity Scaling Law in Massive MIMO with Antenna Selection", arXiv:2208.04252
   (v1), https://arxiv.org/abs/2208.04252. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2208_04252.AsymptoticMoments
public import Papers.arxiv_2208_04252.SystemModel
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
/-!
# Sum-Rate Capacity Scaling Law and Channel Hardening

This module formalizes Section IV and the Appendix of Chongjun Ouyang, Hao Xu, Xujie Zang, and
Hongwen Yang, *Capacity Scaling Law in Massive MIMO with Antenna Selection*
(`arXiv:2208.04252v1`), proving the large-array mean and squared coefficient of variation (SCV)
limits for the exact order-statistic sum-rate capacity upper bound $\mathcal{R}_{\mathrm{u}}$,
its almost-sure deterministic equivalent, and the $\mathcal{O}(\log\log N)$ capacity scaling law
for $\mathcal{R}_{\mathrm{o}}^{(K)}$. The concrete complex Nakagami-$m$ fading and AWGN uplink
probability-space witnesses (`mimo_capacity_scaling_witness`, `mimo_benchmark_K4_L8`) live in
`Papers.arxiv_2208_04252.ChannelWitness`.

## Main declarations
- `measureReal_le_of_hasLaw_gammaMeasure`, `measureReal_gt_of_hasLaw_gammaMeasure`,
  `integral_sub_posPart_le_of_hasLaw_gammaMeasure`, `integral_max_topLSum_sub_le`,
  `measureReal_topLSum_le_block_bound`, `ae_tendsto_topLSum_div_log`,
  `ae_tendsto_capacityUpperBound_sub_zero`: tail bounds and Equation (23).
- `tendsto_integral_userCapacityBound_div`, `tendsto_variance_userCapacityBound_div_sq`,
  `tendsto_expectation_capacityUpperBound_div`, `tendsto_scv_capacityUpperBound_zero`,
  `tendsto_normalizedRatio_mean_and_variance`: Theorem 1 and Equation (22).
- `ae_eventually_optimalSelectionCapacity_sandwich_logb_log`,
  `ae_optimalSelectionCapacity_isBigO_log_log`,
  `eventually_expectation_optimalSelectionCapacity_sandwich_logb_log`,
  `expectation_optimalSelectionCapacity_isBigO_log_log`,
  `ae_suboptimalSelectionCapacity_isBigO_log_log`: Corollary 1 and Remarks 1 and 3.
- `tendsto_log_natCast_atTop`, `logb_one_add_mul_log_pos`, `le_integral_userCapacityBound`,
  `integral_userCapacityBound_le_and_sq_le`, `sum_deterministicEquivalent_pos`: shared log-growth
  and order-statistic moment sandwich helpers reused by `ChannelWitness`.
## Source correspondence & errata
Section IV, Theorem 1, Equations (22)–(23), Corollary 1, Remarks 1 & 3,
and Appendix Equations (24)–(28). Zero errata in Section IV: all results hold unconditionally
for $\mathcal{R}_{\mathrm{u}}$ and $\mathcal{R}_{\mathrm{o}}^{(K)}$ without relying on Lemma 1.
-/
public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set TauCeti Asymptotics Matrix
open scoped Topology ENNReal Matrix
namespace Papers.arxiv_2208_04252
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
/-! ### Section 1: Gamma Tail Bounds and Block-Partition Order-Statistic Concentration -/
@[simp]
private lemma userChannelGainSq_of {N K : ℕ} (f : Fin N → Fin K → ℂ) (k : Fin K) :
    userChannelGainSq (of f) k = fun i : Fin N ↦ Complex.normSq (f i k) := by
  ext i; simp
/-- For `X : Ω → ℝ` with law `gammaMeasure m m` (`0 < m`), `P.real {ω | X ω ≤ t} = P(m, m * t)`. -/
theorem measureReal_le_of_hasLaw_gammaMeasure {X : Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hX : HasLaw X (gammaMeasure m m) P) (t : ℝ) :
    P.real {ω | X ω ≤ t} = regularizedGamma m (m * t) :=
  TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure hm hm hX t
/-- For `X : Ω → ℝ` with law `gammaMeasure m m` (`0 < m`), `P.real {ω | t < X ω} = Q(m, m * t)`. -/
theorem measureReal_gt_of_hasLaw_gammaMeasure {X : Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hX : HasLaw X (gammaMeasure m m) P) (t : ℝ) :
    P.real {ω | t < X ω} = regularizedUpperGamma m (m * t) := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ t < y) measurableSet_Ioi, Set.Ioi_def,
    TauCeti.Probability.measureReal_Ioi_gammaMeasure hm hm t, ← regularizedUpperGamma_eq_one_sub hm]
private lemma integrable_rpow_indicator_Ioi_gammaMeasure (q : ℝ) {m : ℝ} (t : ℝ) (hm : 0 < m)
    (hq : 0 ≤ q) : Integrable ((Ioi t).indicator fun x : ℝ ↦ x ^ q) (gammaMeasure m m) :=
  (integrable_indicator_iff measurableSet_Ioi).2
    ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff hm hm q).2 (by linarith)).integrableOn
private lemma integral_rpow_indicator_Ioi_gammaMeasure (q : ℝ) {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    ∫ x, (Ioi t).indicator (fun y : ℝ ↦ y ^ q) x ∂(gammaMeasure m m) =
      upperIncompleteGamma (m + q) (m * t) / (m ^ q * Gamma m) := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq hm hm,
    ← integral_Ioi_rpow_mul_gammaPDFReal q hm ht, ← integral_indicator measurableSet_Ioi]
  congr 1; ext x; by_cases hx : x ∈ Ioi t <;> simp [hx, smul_eq_mul, mul_comm]
/-- If `X : Ω → ℝ` has law `gammaMeasure m m` (`0 < m`), then `(X - t)⁺` belongs to `L²(P)`. -/
theorem memLp_sub_posPart_of_hasLaw_gammaMeasure [IsFiniteMeasure P] {X : Ω → ℝ} {m : ℝ}
    (hm : 0 < m) (hX : HasLaw X (gammaMeasure m m) P) (t : ℝ) :
    MemLp (fun ω ↦ max (X ω - t) 0) 2 P := by
  have hmem_X : MemLp X 2 P := hX.memLp (TauCeti.Probability.memLp_id_gammaMeasure hm hm)
  refine ((hmem_X.sub (memLp_const t)).norm).mono'
    ((measurable_id.sub_const t).max measurable_const |>.comp_aemeasurable
      hX.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)
/-- If `X : Ω → ℝ` has law `gammaMeasure m m` (`0 < m`), then `(X - t)⁺` is integrable. -/
theorem integrable_sub_posPart_of_hasLaw_gammaMeasure [IsFiniteMeasure P] {X : Ω → ℝ} {m : ℝ}
    (hm : 0 < m) (hX : HasLaw X (gammaMeasure m m) P) (t : ℝ) :
    Integrable (fun ω ↦ max (X ω - t) 0) P :=
  (memLp_sub_posPart_of_hasLaw_gammaMeasure hm hX t).integrable one_le_two
/-- If `X : Ω → ℝ` has law `gammaMeasure m m` (`0 < m`), then `((X - t)⁺) ^ 2` is integrable. -/
theorem integrable_sq_sub_posPart_of_hasLaw_gammaMeasure [IsFiniteMeasure P] {X : Ω → ℝ} {m : ℝ}
    (hm : 0 < m) (hX : HasLaw X (gammaMeasure m m) P) (t : ℝ) :
    Integrable (fun ω ↦ (max (X ω - t) 0) ^ 2) P :=
  (memLp_sub_posPart_of_hasLaw_gammaMeasure hm hX t).integrable_sq
/-- First and second truncated tail-moment bounds for `X ~ gammaMeasure m m` (`0 < m`, `0 ≤ t`). -/
theorem integral_sub_posPart_le_of_hasLaw_gammaMeasure [IsFiniteMeasure P] {X : Ω → ℝ} {m t : ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (hX : HasLaw X (gammaMeasure m m) P) : (∫ ω, max (X ω - t) 0 ∂P ≤
      upperIncompleteGamma (m + 1) (m * t) / (m * Gamma m)) ∧ (∫ ω, (max (X ω - t) 0) ^ 2 ∂P ≤
      upperIncompleteGamma (m + 2) (m * t) / (m ^ 2 * Gamma m)) := by
  have h1_ind := integrable_rpow_indicator_Ioi_gammaMeasure 1 t hm zero_le_one
  have h2_ind := integrable_rpow_indicator_Ioi_gammaMeasure 2 t hm zero_le_two
  have h1_eval := integral_rpow_indicator_Ioi_gammaMeasure 1 hm ht
  have h2_eval := integral_rpow_indicator_Ioi_gammaMeasure 2 hm ht
  rw [rpow_one] at h1_eval; rw [rpow_two] at h2_eval; refine ⟨?_, ?_⟩
  · rw [← h1_eval, ← hX.integral_comp h1_ind.aestronglyMeasurable]
    refine integral_mono (integrable_sub_posPart_of_hasLaw_gammaMeasure hm hX t)
      (hX.integrable_comp h1_ind) fun ω ↦ ?_
    dsimp [Function.comp_def]; by_cases h : t < X ω
    · rw [indicator_of_mem (mem_Ioi.2 h), rpow_one, max_eq_left (by linarith)]; linarith
    · rw [indicator_of_notMem (show X ω ∉ Ioi t from h), max_eq_right (by linarith [not_lt.1 h])]
  · rw [← h2_eval, ← hX.integral_comp h2_ind.aestronglyMeasurable]
    refine integral_mono (integrable_sq_sub_posPart_of_hasLaw_gammaMeasure hm hX t)
      (hX.integrable_comp h2_ind) fun ω ↦ ?_
    dsimp [Function.comp_def]; by_cases h : t < X ω
    · rw [indicator_of_mem (mem_Ioi.2 h), rpow_two, max_eq_left (by linarith)]; nlinarith
    · rw [indicator_of_notMem (show X ω ∉ Ioi t from h), max_eq_right (by linarith [not_lt.1 h]),
        zero_pow two_ne_zero]
/-- Pointwise upper deviation inequality for `topLSum`. -/
theorem max_topLSum_sub_le_sum_max_sub {N : ℕ} (x : Fin N → ℝ) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    max (topLSum x L - (L : ℝ) * t) 0 ≤ ∑ i : Fin N, max (x i - t) 0 := by
  let I_L : Finset (Fin N) := Finset.filter (fun l : Fin N ↦ (l : ℕ) < L) Finset.univ
  refine max_le ?_ (Finset.sum_nonneg fun i _ ↦ le_max_right _ _)
  have hcard_le : (I_L.card : ℝ) ≤ (L : ℝ) := by
    have hsub : I_L.map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range L := by
      intro k hk; rcases Finset.mem_map.1 hk with ⟨l, hl, rfl⟩
      exact Finset.mem_range.2 (Finset.mem_filter.1 hl).2
    exact_mod_cast (Finset.card_map ⟨Fin.val, Fin.val_injective⟩).symm.trans_le
      ((Finset.card_le_card hsub).trans_eq (Finset.card_range L))
  have hstep1 : topLSum x L ≤ (I_L.card : ℝ) * t + ∑ l ∈ I_L, max (descOrderStat x l - t) 0 := by
    rw [topLSum_def]; change ∑ l ∈ I_L, descOrderStat x l ≤ _
    calc ∑ l ∈ I_L, descOrderStat x l ≤ ∑ l ∈ I_L, (t + max (descOrderStat x l - t) 0) :=
        Finset.sum_le_sum fun l _ ↦ by linarith [le_max_left (descOrderStat x l - t) 0]
      _ = (I_L.card : ℝ) * t + ∑ l ∈ I_L, max (descOrderStat x l - t) 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hstep2 := Finset.sum_le_univ_sum_of_nonneg (s := I_L)
    (fun l : Fin N ↦ le_max_right (descOrderStat x l - t) 0)
  let σ : Equiv.Perm (Fin N) := Fin.revPerm.trans (Tuple.sort x)
  have hstep3 : ∑ l : Fin N, max (descOrderStat x l - t) 0 = ∑ i : Fin N, max (x i - t) 0 := by
    have hcomp : (fun l : Fin N ↦ max (descOrderStat x l - t) 0) =
        fun l : Fin N ↦ max (x (σ l) - t) 0 := by ext l; simp [σ, descOrderStat_eq_apply_sort_rev]
    rw [hcomp]; exact Equiv.Perm.sum_comp σ Finset.univ (fun i ↦ max (x i - t) 0) (by simp)
  linarith [mul_le_mul_of_nonneg_right hcard_le ht]
/-- Pointwise quadratic upper deviation inequality for `topLSum`. -/
theorem sq_max_topLSum_sub_le_mul_sum_sq {N : ℕ} (x : Fin N → ℝ) (L : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (max (topLSum x L - (L : ℝ) * t) 0) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, (max (x i - t) 0) ^ 2 := by
  have hsq := pow_le_pow_left₀ (le_max_right _ _) (max_topLSum_sub_le_sum_max_sub x L ht) 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ : Fin N ↦ (1 : ℝ)) (fun i : Fin N ↦ max (x i - t) 0)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans hcs
/-- Measurability of `topLSum` as a function `(Fin N → ℝ) → ℝ`. -/
@[fun_prop]
theorem measurable_topLSum {N : ℕ} (L : ℕ) : Measurable (fun x : Fin N → ℝ ↦ topLSum x L) := by
  rw [funext fun x ↦ topLSum_def x L]
  exact Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply l).comp measurable_descOrderStat
private lemma integrable_max_topLSum_sub_and_sq [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {m t : ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P) (N L : ℕ) :
    Integrable (fun ω ↦ max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t) 0) P ∧
    Integrable (fun ω ↦ (max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t) 0) ^ 2) P := by
  have hmeas_tuple : AEMeasurable (fun ω (i : Fin N) ↦ X i ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable
  have hmeas_max : AEStronglyMeasurable
      (fun ω ↦ max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t) 0) P :=
    ((((measurable_topLSum L).sub_const _).max measurable_const).comp_aemeasurable
      hmeas_tuple).aestronglyMeasurable
  have hint1 := (integrable_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
    integrable_sub_posPart_of_hasLaw_gammaMeasure hm (hX i.1) t).mono' hmeas_max
    (ae_of_all _ fun ω ↦ by
      rw [norm_of_nonneg (le_max_right _ _)]
      exact max_topLSum_sub_le_sum_max_sub (fun i : Fin N ↦ X i ω) L ht)
  have hint2 := ((integrable_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
    integrable_sq_sub_posPart_of_hasLaw_gammaMeasure hm (hX i.1) t).const_mul (N : ℝ)).mono'
    (hmeas_max.pow 2) (ae_of_all _ fun ω ↦ by
      dsimp only [Pi.pow_apply]; rw [norm_of_nonneg (sq_nonneg _)]
      exact sq_max_topLSum_sub_le_mul_sum_sq (fun i : Fin N ↦ X i ω) L ht)
  exact ⟨hint1, hint2⟩
/-- First and second upper tail-moment bounds for `topLSum (fun i : Fin N ↦ X i ω) L`. -/
theorem integral_max_topLSum_sub_le [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {m t : ℝ} (hm : 0 < m)
    (ht : 0 ≤ t) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P) (N L : ℕ) :
    (∫ ω, max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t) 0 ∂P ≤
      (N : ℝ) * (upperIncompleteGamma (m + 1) (m * t) / (m * Gamma m))) ∧
    (∫ ω, (max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t) 0) ^ 2 ∂P ≤
      (N : ℝ) ^ 2 * (upperIncompleteGamma (m + 2) (m * t) / (m ^ 2 * Gamma m))) := by
  rcases integrable_max_topLSum_sub_and_sq hm ht hX N L with ⟨hint_max1, hint_max2⟩
  have hint_sum1 := integrable_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
      integrable_sub_posPart_of_hasLaw_gammaMeasure hm (hX i.1) t
  have hint_sum2 := integrable_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
      integrable_sq_sub_posPart_of_hasLaw_gammaMeasure hm (hX i.1) t
  refine ⟨?_, ?_⟩
  · calc
      ∫ ω, max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t) 0 ∂P ≤
          ∫ ω, (∑ i : Fin N, max (X i ω - t) 0) ∂P := integral_mono hint_max1 hint_sum1 fun ω ↦
          max_topLSum_sub_le_sum_max_sub (fun i : Fin N ↦ X i ω) L ht
      _ = ∑ i : Fin N, ∫ ω, max (X i ω - t) 0 ∂P :=
        integral_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
          integrable_sub_posPart_of_hasLaw_gammaMeasure hm (hX i.1) t
      _ ≤ (N : ℝ) * (upperIncompleteGamma (m + 1) (m * t) / (m * Gamma m)) := by
        refine (Finset.sum_le_sum fun i _ ↦
          (integral_sub_posPart_le_of_hasLaw_gammaMeasure hm ht (hX i.1)).1).trans_eq ?_
        simp [nsmul_eq_mul]
  · calc
      ∫ ω, (max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t) 0) ^ 2 ∂P ≤
          ∫ ω, ((N : ℝ) * ∑ i : Fin N, (max (X i ω - t) 0) ^ 2) ∂P :=
        integral_mono hint_max2 (hint_sum2.const_mul (N : ℝ)) fun ω ↦
          sq_max_topLSum_sub_le_mul_sum_sq (fun i : Fin N ↦ X i ω) L ht
      _ = (N : ℝ) * ∑ i : Fin N, ∫ ω, (max (X i ω - t) 0) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦
          integrable_sq_sub_posPart_of_hasLaw_gammaMeasure hm (hX i.1) t]
      _ ≤ (N : ℝ) ^ 2 * (upperIncompleteGamma (m + 2) (m * t) / (m ^ 2 * Gamma m)) := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          (integral_sub_posPart_le_of_hasLaw_gammaMeasure hm ht (hX i.1)).2)
          (Nat.cast_nonneg N)).trans_eq ?_
        simp [nsmul_eq_mul, sq, mul_assoc]
/-- Block-partition lower tail bound for `topLSum`. -/
theorem measureReal_topLSum_le_block_bound [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℝ}
    (hm : 0 < m) (hindep : iIndepFun X P) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P)
    {L : ℕ} (hL : 0 < L) (N : ℕ) (t : ℝ) :
    P.real {ω | topLSum (fun i : Fin N ↦ X i ω) L ≤ (L : ℝ) * t} ≤
      (L : ℝ) * (regularizedGamma m (m * t)) ^ (N / L) ∧
    (L : ℝ) * (regularizedGamma m (m * t)) ^ (N / L) ≤
      (L : ℝ) * exp (-((N / L : ℕ) : ℝ) * regularizedUpperGamma m (m * t)) := by
  let M : ℕ := N / L
  let B : Fin L → Finset ℕ := fun r ↦ Finset.Ico (r.1 * M) ((r.1 + 1) * M)
  have hB_card : ∀ r : Fin L, (B r).card = M := fun r ↦ by
    dsimp [B]; rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]
  have hsub : {ω | topLSum (fun i : Fin N ↦ X i ω) L ≤ (L : ℝ) * t} ⊆
      ⋃ r ∈ (Finset.univ : Finset (Fin L)), ⋂ n ∈ B r, {ω | X n ω ≤ t} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω; by_contra hnot
    have hnot' : ∀ r : Fin L, ∃ n ∈ B r, t < X n ω := fun r ↦ by
      by_contra hr; apply hnot
      refine mem_iUnion₂.2 ⟨r, Finset.mem_univ r, mem_iInter₂.2 fun n hn ↦ ?_⟩
      exact not_lt.1 fun hlt ↦ hr ⟨n, hn, hlt⟩
    choose idx hidx_mem hidx_gt using hnot'
    have hidx_lt : ∀ r : Fin L, idx r < N := fun r ↦ ((Finset.mem_Ico.1 (hidx_mem r)).2).trans_le
        ((Nat.mul_le_mul_right M r.2).trans (Nat.mul_div_le N L))
    let finIdx : Fin L → Fin N := fun r ↦ ⟨idx r, hidx_lt r⟩
    have hinj : Function.Injective finIdx := fun r₁ r₂ hEq ↦ by
      have hval : idx r₁ = idx r₂ := congrArg Fin.val hEq
      have h1 := Finset.mem_Ico.1 (hidx_mem r₁); have h2 := Finset.mem_Ico.1 (hidx_mem r₂)
      ext; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (r₁.1 + 1) * M ≤ r₂.1 * M := Nat.mul_le_mul_right M hlt; omega
      · have hle : (r₂.1 + 1) * M ≤ r₁.1 * M := Nat.mul_le_mul_right M hgt; omega
    let S : Finset (Fin N) := (Finset.univ : Finset (Fin L)).map ⟨finIdx, hinj⟩
    have hS : S ∈ candidateSubsets N L := by
      rw [mem_candidateSubsets_iff, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have htop := sum_le_topLSum_of_mem_candidateSubsets (fun i : Fin N ↦ X i ω) hS
    rw [Finset.sum_map] at htop
    have h0 : (Finset.univ : Finset (Fin L)).Nonempty :=
      Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hL)
    have hstrict : (L : ℝ) * t < ∑ r : Fin L, X (idx r) ω := by
      calc (L : ℝ) * t = ∑ _r : Fin L, t := by simp [nsmul_eq_mul]
        _ < ∑ r : Fin L, X (idx r) ω := Finset.sum_lt_sum_of_nonempty h0 fun r _ ↦ hidx_gt r
    exact (not_lt_of_ge (htop.trans hω)) hstrict
  have hblock_prob : ∀ r : Fin L,
      P.real (⋂ n ∈ B r, {ω | X n ω ≤ t}) = (regularizedGamma m (m * t)) ^ M := fun r ↦ by
    have hind := hindep.meas_biInter (S := B r) (s := fun n ↦ {ω | X n ω ≤ t})
      (fun n _ ↦ ⟨Iic t, measurableSet_Iic, rfl⟩)
    rw [measureReal_def, hind, ENNReal.toReal_prod]
    have hterm : ∀ n ∈ B r, (P {ω | X n ω ≤ t}).toReal = regularizedGamma m (m * t) := fun n _ ↦
      measureReal_le_of_hasLaw_gammaMeasure hm (hX n) t
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hB_card r]
  refine ⟨?_, ?_⟩
  · calc
      P.real {ω | topLSum (fun i : Fin N ↦ X i ω) L ≤ (L : ℝ) * t} ≤
          P.real (⋃ r ∈ (Finset.univ : Finset (Fin L)), ⋂ n ∈ B r, {ω | X n ω ≤ t}) :=
        measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ r : Fin L, P.real (⋂ n ∈ B r, {ω | X n ω ≤ t}) := measureReal_biUnion_finset_le _ _
      _ = (L : ℝ) * (regularizedGamma m (m * t)) ^ M := by
        rw [Finset.sum_congr rfl fun r _ ↦ hblock_prob r]; simp [nsmul_eq_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L)
    have hP_le : regularizedGamma m (m * t) ≤ exp (-regularizedUpperGamma m (m * t)) := by
      linarith [Real.add_one_le_exp (-regularizedUpperGamma m (m * t)),
        Real.regularizedGamma_add_regularizedUpperGamma hm (m * t)]
    calc
      (regularizedGamma m (m * t)) ^ M ≤ (exp (-regularizedUpperGamma m (m * t))) ^ M :=
        pow_le_pow_left₀ (regularizedGamma_nonneg m (m * t)) hP_le M
      _ = exp (-((M : ℕ) : ℝ) * regularizedUpperGamma m (m * t)) := by
        rw [← exp_nat_mul]; congr 1; ring
/-- Pointwise concave-tangent upper bound for `logb 2 (1 + c * u)`. -/
theorem logb_one_add_mul_le_add_max_sub_div {c u u₀ : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hu₀ : 0 < u₀) :
    logb 2 (1 + c * u) ≤ logb 2 (1 + c * u₀) + max (u - u₀) 0 / (u₀ * log 2) := by
  let z : ℝ := max (u - u₀) 0 / u₀
  have hz : 0 ≤ z := div_nonneg (le_max_right _ _) hu₀.le
  have h1cu : 0 < 1 + c * u := by positivity
  have h1cu0 : 0 < 1 + c * u₀ := by positivity
  have h1z : 0 < 1 + z := by linarith
  have hprod : 1 + c * u ≤ (1 + c * u₀) * (1 + z) := by
    have hzu0 : u₀ * z = max (u - u₀) 0 := mul_div_cancel₀ _ hu₀.ne'
    have hu_le : u ≤ u₀ + max (u - u₀) 0 := by linarith [le_max_left (u - u₀) 0]
    have hcu_le : c * u ≤ c * u₀ + c * (u₀ * z) := by rw [hzu0]; nlinarith
    nlinarith
  have hexp : 1 + z ≤ exp z := by linarith [Real.add_one_le_exp z]
  have hlogz : log (1 + z) ≤ z := by simpa only [log_exp] using log_le_log h1z hexp
  have hlog : log (1 + c * u) ≤ log (1 + c * u₀) + z := by
    calc log (1 + c * u) ≤ log ((1 + c * u₀) * (1 + z)) := log_le_log h1cu hprod
      _ = log (1 + c * u₀) + log (1 + z) := log_mul h1cu0.ne' h1z.ne'
      _ ≤ log (1 + c * u₀) + z := by linarith
  rw [logb, logb]
  calc
    log (1 + c * u) / log 2 ≤ (log (1 + c * u₀) + z) / log 2 :=
      div_le_div_of_nonneg_right hlog (log_pos one_lt_two).le
    _ = log (1 + c * u₀) / log 2 + max (u - u₀) 0 / (u₀ * log 2) := by
      dsimp [z]; rw [add_div, div_div]
/-! ### Section 2: Almost-Sure Convergence of `topLSum` and Equation (23) -/
private lemma summable_of_eventually_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hle : ∀ᶠ n in atTop, f n ≤ g n) (hg : Summable g) : Summable f := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hle
  rw [← summable_nat_add_iff N₀]; exact Summable.of_nonneg_of_le (fun k ↦ hf (k + N₀))
    (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)) ((summable_nat_add_iff N₀).2 hg)
private lemma ae_eventually_notMem_of_summable_measureReal [IsFiniteMeasure P] {s : ℕ → Set Ω}
    (hsum : Summable fun n : ℕ ↦ P.real (s n)) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
  refine ae_eventually_notMem ?_
  have heq : (fun n : ℕ ↦ P (s n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (s n)) :=
    funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (s n))).symm
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
  exact ENNReal.ofReal_ne_top
/-- `Real.log (n : ℝ)` diverges to `+∞` as `n → ∞`. -/
theorem tendsto_log_natCast_atTop : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
/-- Asymptotic polynomial-tail upper bound for `upperIncompleteGamma s (c * log n)`. -/
theorem eventually_upperIncompleteGamma_mul_log_le (s : ℝ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, upperIncompleteGamma s (c * log (n : ℝ)) ≤ (n : ℝ) ^ (-(c - δ)) := by
  let y (n : ℕ) := c * log (n : ℝ)
  have hy : Tendsto y atTop atTop := tendsto_log_natCast_atTop.const_mul_atTop hc
  have h1 := ((tendsto_upperIncompleteGamma_div_rpow_mul_exp_neg_atTop s).comp hy).eventually
    (eventually_lt_nhds one_lt_two)
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s - 1) (δ / c)
    (div_pos hδ hc)).comp hy).eventually (eventually_lt_nhds one_half_pos)
  filter_upwards [eventually_gt_atTop 1, h1, h2] with n hn h1n h2n
  dsimp [Function.comp_def] at h1n h2n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans hn)
  have hy_pos : 0 < y n := mul_pos hc (log_pos (by exact_mod_cast hn))
  have hden_pos : 0 < (y n) ^ (s - 1) * exp (-y n) := mul_pos (rpow_pos_of_pos hy_pos _) (exp_pos _)
  have hub1 : upperIncompleteGamma s (y n) ≤ 2 * (y n) ^ (s - 1) * exp (-y n) := by
    linarith [(div_lt_iff₀ hden_pos).1 h1n]
  rw [show -(δ / c) * y n = -(δ * log (n : ℝ)) by dsimp [y]; field_simp [hc.ne']] at h2n
  have hexp_split : exp (-y n) = exp (-(δ * log (n : ℝ))) * exp (-(c - δ) * log (n : ℝ)) := by
    dsimp [y]; rw [← exp_add]; congr 1; ring
  rw [rpow_def_of_pos hn_pos, show log (n : ℝ) * -(c - δ) = -(c - δ) * log (n : ℝ) by ring]
  calc
    upperIncompleteGamma s (y n) ≤ (2 * ((y n) ^ (s - 1) * exp (-(δ * log (n : ℝ))))) *
          exp (-(c - δ) * log (n : ℝ)) := by
      have : 2 * (y n) ^ (s - 1) * exp (-y n) = (2 * ((y n) ^ (s - 1) * exp (-(δ * log (n : ℝ))))) *
            exp (-(c - δ) * log (n : ℝ)) := by rw [hexp_split]; ring
      linarith
    _ ≤ 1 * exp (-(c - δ) * log (n : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _)
    _ = exp (-(c - δ) * log (n : ℝ)) := one_mul _
/-- Asymptotic polynomial-tail lower bound for `regularizedUpperGamma m (c * log n)`. -/
theorem eventually_le_regularizedUpperGamma_mul_log {m c δ : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(c + δ)) ≤
      regularizedUpperGamma m (c * log (n : ℝ)) := by
  let y (n : ℕ) := c * log (n : ℝ)
  have hy : Tendsto y atTop atTop := tendsto_log_natCast_atTop.const_mul_atTop hc
  have hG : 0 < Gamma m := Gamma_pos_of_pos hm
  have h1 := ((tendsto_regularizedUpperGamma_div_atTop hm).comp hy).eventually
    (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-(m - 1)) (δ / c)
    (div_pos hδ hc)).comp hy).eventually
    (eventually_lt_nhds (show 0 < 1 / (2 * Gamma m) by positivity))
  filter_upwards [eventually_gt_atTop 1, h1, h2] with n hn h1n h2n
  dsimp [Function.comp_def] at h1n h2n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans hn)
  have hy_pos : 0 < y n := mul_pos hc (log_pos (by exact_mod_cast hn))
  have hden_pos : 0 < (y n) ^ (m - 1) * exp (-y n) / Gamma m :=
    div_pos (mul_pos (rpow_pos_of_pos hy_pos _) (exp_pos _)) hG
  have hlb1 := ((lt_div_iff₀ hden_pos).1 h1n).le
  rw [show -(δ / c) * y n = -(δ * log (n : ℝ)) by dsimp [y]; field_simp [hc.ne']] at h2n
  have hrpow_inv : (y n) ^ (-(m - 1)) * (y n) ^ (m - 1) = 1 := by
    rw [← rpow_add hy_pos, neg_add_cancel, rpow_zero]
  have hstep2 : exp (-(δ * log (n : ℝ))) ≤ (1 / 2) * ((y n) ^ (m - 1) / Gamma m) := by
    have hmul := mul_lt_mul_of_pos_right h2n (rpow_pos_of_pos hy_pos (m - 1))
    have hrew : (y n) ^ (-(m - 1)) * exp (-(δ * log (n : ℝ))) * (y n) ^ (m - 1) =
        exp (-(δ * log (n : ℝ))) := by
      calc (y n) ^ (-(m - 1)) * exp (-(δ * log (n : ℝ))) * (y n) ^ (m - 1) =
          ((y n) ^ (-(m - 1)) * (y n) ^ (m - 1)) * exp (-(δ * log (n : ℝ))) := by ring
        _ = exp (-(δ * log (n : ℝ))) := by rw [hrpow_inv, one_mul]
    rw [hrew] at hmul; linarith [show 1 / (2 * Gamma m) * (y n) ^ (m - 1) =
      (1 / 2) * ((y n) ^ (m - 1) / Gamma m) by ring]
  have hrpow : (n : ℝ) ^ (-(c + δ)) = exp (-(δ * log (n : ℝ))) * exp (-y n) := by
    dsimp [y]; rw [rpow_def_of_pos hn_pos, ← exp_add]; congr 1; ring
  rw [hrpow]
  calc
    exp (-(δ * log (n : ℝ))) * exp (-y n) ≤ ((1 / 2) * ((y n) ^ (m - 1) / Gamma m)) * exp (-y n) :=
      mul_le_mul_of_nonneg_right hstep2 (exp_nonneg _)
    _ = (1 / 2) * ((y n) ^ (m - 1) * exp (-y n) / Gamma m) := by ring
    _ ≤ regularizedUpperGamma m (y n) := hlb1
private lemma ae_eventually_topLSum_div_log_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℝ}
    (hm : 0 < m) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P) {L : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      topLSum (fun i : Fin N ↦ X i ω) L / (((L : ℝ) / m) * log (N : ℝ)) ≤ 1 + 2 * ε := by
  let s : ℕ → Set Ω := fun n ↦ {ω | ((1 + ε) / m) * log (n : ℝ) < X n ω}
  have hsum : Summable fun n : ℕ ↦ P.real (s n) := by
    have hle : ∀ᶠ n : ℕ in atTop, P.real (s n) ≤ (1 / Gamma m) * (n : ℝ) ^ (-(1 + ε / 2)) := by
      filter_upwards [eventually_upperIncompleteGamma_mul_log_le m (c := 1 + ε) (δ := ε / 2)
        (by linarith) (by linarith)] with n hn
      dsimp [s]; rw [measureReal_gt_of_hasLaw_gammaMeasure hm (hX n)]
      rw [show m * (((1 + ε) / m) * log (n : ℝ)) = (1 + ε) * log (n : ℝ) by field_simp [hm.ne'],
        regularizedUpperGamma_of_pos_left hm]
      rw [show 1 + ε - ε / 2 = 1 + ε / 2 by ring] at hn
      calc
        upperIncompleteGamma m ((1 + ε) * log (n : ℝ)) / Gamma m ≤
            (n : ℝ) ^ (-(1 + ε / 2)) / Gamma m :=
          div_le_div_of_nonneg_right hn (Gamma_pos_of_pos hm).le
        _ = (1 / Gamma m) * (n : ℝ) ^ (-(1 + ε / 2)) := by ring
    exact summable_of_eventually_le (fun _ ↦ measureReal_nonneg) hle
      ((Real.summable_nat_rpow.2 (by linarith)).mul_left _)
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum] with ω hω
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hω
  let N₁ : ℕ := max N₀ 1
  let M₀ : ℝ := ∑ k ∈ Finset.range N₁, |X k ω|
  have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hdiv_tend := (tendsto_const_nhds (x := (L : ℝ) * M₀)).div_atTop
      (tendsto_log_natCast_atTop.const_mul_atTop (div_pos hL_pos hm))
  filter_upwards [eventually_ge_atTop (max N₁ 2),
    hdiv_tend.eventually (eventually_lt_nhds hε)] with N hN hdivN
  have hN2 : 2 ≤ N := (le_max_right N₁ 2).trans hN
  have hlogN_pos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hN2))
  have hbound_i : ∀ i : Fin N, X i ω ≤ M₀ + ((1 + ε) / m) * log (N : ℝ) := fun i ↦ by
    by_cases hi : (i : ℕ) < N₁
    · have hle_M : X i ω ≤ M₀ :=
        (le_abs_self _).trans (Finset.single_le_sum (fun k _ ↦ abs_nonneg (X k ω))
          (Finset.mem_range.2 hi))
      linarith [show 0 ≤ ((1 + ε) / m) * log (N : ℝ) by positivity]
    · have hi_ge1 : N₁ ≤ (i : ℕ) := not_lt.1 hi
      have hipos : 0 < (i : ℕ) := lt_of_lt_of_le zero_lt_one ((le_max_right N₀ 1).trans hi_ge1)
      have hnot_mem := hN₀ i ((le_max_left N₀ 1).trans hi_ge1)
      simp only [s, mem_ofPred_eq, not_lt] at hnot_mem
      have hlog_le : log ((i : ℕ) : ℝ) ≤ log (N : ℝ) :=
        log_le_log (Nat.cast_pos.2 hipos) (by exact_mod_cast i.isLt.le)
      linarith [mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ (1 + ε) / m by positivity)]
  have htop_le : topLSum (fun i : Fin N ↦ X i ω) L ≤
      (L : ℝ) * M₀ + (1 + ε) * (((L : ℝ) / m) * log (N : ℝ)) := by
    have hmax := max_topLSum_sub_le_sum_max_sub (fun i : Fin N ↦ X i ω) L
      (show 0 ≤ M₀ + ((1 + ε) / m) * log (N : ℝ) by positivity)
    rw [Finset.sum_eq_zero fun i _ ↦ max_eq_right (sub_nonpos.2 (hbound_i i))] at hmax
    have h1 : topLSum (fun i : Fin N ↦ X i ω) L ≤ (L : ℝ) * (M₀ + ((1 + ε) / m) * log (N : ℝ)) := by
      linarith [(le_max_left _ _).trans hmax]
    exact h1.trans_eq (by ring)
  have hden_pos : 0 < ((L : ℝ) / m) * log (N : ℝ) := mul_pos (div_pos hL_pos hm) hlogN_pos
  have hdiv_le : topLSum (fun i : Fin N ↦ X i ω) L / (((L : ℝ) / m) * log (N : ℝ)) ≤
      ((L : ℝ) * M₀) / (((L : ℝ) / m) * log (N : ℝ)) + (1 + ε) := by
    calc
      topLSum (fun i : Fin N ↦ X i ω) L / (((L : ℝ) / m) * log (N : ℝ)) ≤
          ((L : ℝ) * M₀ + (1 + ε) * (((L : ℝ) / m) * log (N : ℝ))) /
            (((L : ℝ) / m) * log (N : ℝ)) := div_le_div_of_nonneg_right htop_le hden_pos.le
      _ = ((L : ℝ) * M₀) / (((L : ℝ) / m) * log (N : ℝ)) + (1 + ε) := by
        rw [add_div, mul_div_cancel_right₀ _ hden_pos.ne']
  linarith
private lemma eventually_block_prob_le_inv_sq {m : ℝ} (hm : 0 < m) {L : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : ∀ᶠ N : ℕ in atTop,
      exp (-((N / L : ℕ) : ℝ) * regularizedUpperGamma m ((1 - ε) * log (N : ℝ))) ≤
        (N : ℝ) ^ (-2 : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have h1 : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(1 - ε / 2)) ≤ regularizedUpperGamma m ((1 - ε) * log (N : ℝ)) := by
    simpa [show 1 - ε + ε / 2 = 1 - ε / 2 by ring] using
      eventually_le_regularizedUpperGamma_mul_log hm (c := 1 - ε) (δ := ε / 2)
        (by linarith) (by linarith)
  have h3 : ∀ᶠ N : ℕ in atTop,
      log (N : ℝ) * exp (-((ε / 2) * log (N : ℝ))) < 1 / (4 * (L : ℝ)) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (ε / 2)
      (by linarith)).comp tendsto_log_natCast_atTop
    filter_upwards [eventually_gt_atTop 1,
      hlim.eventually (eventually_lt_nhds (by positivity : 0 < 1 / (4 * (L : ℝ))))] with N _ hlimN
    dsimp [Function.comp_def] at hlimN; rwa [rpow_one, neg_mul] at hlimN
  filter_upwards [eventually_ge_atTop (max (2 * L) 2), h1, h3] with N hN h1N h3N
  have hN_2L : 2 * L ≤ N := (le_max_left (2 * L) 2).trans hN
  have hN2 : 2 ≤ N := (le_max_right (2 * L) 2).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_two hN2)
  have hdiv_ge : (N : ℝ) / (2 * (L : ℝ)) ≤ ((N / L : ℕ) : ℝ) := by
    have hML : 1 ≤ N / L := Nat.div_pos (by omega : L ≤ N) hL
    have hlt : N < (N / L + 1) * L := by nlinarith [Nat.div_add_mod N L, Nat.mod_lt N hL]
    have hle_real : (N : ℝ) ≤ 2 * ((N / L : ℕ) : ℝ) * (L : ℝ) := by
      exact_mod_cast (show N ≤ 2 * (N / L) * L by nlinarith)
    rw [div_le_iff₀ (by positivity)]; linarith
  have hprod_ge : 2 * log (N : ℝ) ≤
      ((N / L : ℕ) : ℝ) * regularizedUpperGamma m ((1 - ε) * log (N : ℝ)) := by
    have hstep1 := mul_le_mul hdiv_ge h1N (rpow_nonneg hN_pos.le _) (Nat.cast_nonneg _)
    have hrpow_id : ((N : ℝ) / (2 * (L : ℝ))) * (N : ℝ) ^ (-(1 - ε / 2)) =
        (1 / (2 * (L : ℝ))) * exp ((ε / 2) * log (N : ℝ)) := by
      rw [rpow_def_of_pos hN_pos]
      have hN_exp : (N : ℝ) = exp (log (N : ℝ)) := (exp_log hN_pos).symm
      nth_rw 1 [hN_exp]; rw [div_mul_eq_mul_div, ← exp_add]
      rw [show log (N : ℝ) + log (N : ℝ) * -(1 - ε / 2) = (ε / 2) * log (N : ℝ) by ring]; ring
    rw [hrpow_id] at hstep1
    have hmul := mul_lt_mul_of_pos_right h3N (exp_pos ((ε / 2) * log (N : ℝ)))
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at hmul
    have hmul2 := mul_lt_mul_of_pos_left hmul (by positivity : (0 : ℝ) < 2)
    linarith [show 2 * (1 / (4 * (L : ℝ)) * exp ((ε / 2) * log (N : ℝ))) =
      (1 / (2 * (L : ℝ))) * exp ((ε / 2) * log (N : ℝ)) by ring]
  rw [rpow_def_of_pos hN_pos]; exact exp_le_exp.2 (by linarith)
private lemma ae_eventually_le_topLSum_div_log [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℝ}
    (hm : 0 < m) (hindep : iIndepFun X P) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P)
    {L : ℕ} (hL : 0 < L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      1 - ε ≤ topLSum (fun i : Fin N ↦ X i ω) L / (((L : ℝ) / m) * log (N : ℝ)) := by
  let F : ℕ → Set Ω := fun N ↦
    {ω | topLSum (fun i : Fin N ↦ X i ω) L ≤ (1 - ε) * (((L : ℝ) / m) * log (N : ℝ))}
  have hsum : Summable fun N : ℕ ↦ P.real (F N) := by
    have hle : ∀ᶠ N : ℕ in atTop, P.real (F N) ≤ (L : ℝ) * (N : ℝ) ^ (-2 : ℝ) := by
      filter_upwards [eventually_block_prob_le_inv_sq hm hL hε0 hε1] with N hN
      dsimp [F]; rw [show (1 - ε) * (((L : ℝ) / m) * log (N : ℝ)) =
        (L : ℝ) * (((1 - ε) / m) * log (N : ℝ)) by ring]
      have hmb := measureReal_topLSum_le_block_bound hm hindep hX hL N (((1 - ε) / m) * log (N : ℝ))
      have hprob := hmb.1.trans hmb.2
      rw [show m * (((1 - ε) / m) * log (N : ℝ)) =
        (1 - ε) * log (N : ℝ) by field_simp [hm.ne']] at hprob
      exact hprob.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg L))
    exact summable_of_eventually_le (fun _ ↦ measureReal_nonneg) hle
      ((Real.summable_nat_rpow.2 (by norm_num)).mul_left _)
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum] with ω hω
  filter_upwards [eventually_gt_atTop 1, hω] with N hN hωN
  simp only [F, mem_ofPred_eq, not_le] at hωN
  have hden_pos : 0 < ((L : ℝ) / m) * log (N : ℝ) :=
    mul_pos (div_pos (Nat.cast_pos.2 hL) hm) (log_pos (by exact_mod_cast hN))
  exact ((lt_div_iff₀ hden_pos).2 hωN).le
/-- **Almost-sure logarithmic scaling of `topLSum`**. -/
theorem ae_tendsto_topLSum_div_log [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hindep : iIndepFun X P) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P)
    {L : ℕ} (hL : 0 < L) : ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ topLSum (fun i : Fin N ↦ X i ω) L / (((L : ℝ) / m) * log (N : ℝ)))
      atTop (𝓝 1) := by
  have hub : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
      topLSum (fun i : Fin N ↦ X i ω) L / (((L : ℝ) / m) * log (N : ℝ)) ≤
        1 + 2 * (1 / ((k : ℝ) + 2)) :=
    ae_all_iff.2 fun k ↦ ae_eventually_topLSum_div_log_le hm hX hL (by positivity)
  have hlb : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, 1 - 1 / ((k : ℝ) + 2) ≤
        topLSum (fun i : Fin N ↦ X i ω) L / (((L : ℝ) / m) * log (N : ℝ)) :=
    ae_all_iff.2 fun k ↦ ae_eventually_le_topLSum_div_log hm hindep hX hL (by positivity)
      (div_lt_one (by positivity) |>.2 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  filter_upwards [hub, hlb] with ω hubω hlbω
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h2k_lt : 2 * (1 / ((k : ℝ) + 2)) < δ := by
    rw [mul_one_div, div_lt_iff₀ hk_pos]
    nlinarith [(div_lt_iff₀ hδ).1 hk, Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((hubω k).and (hlbω k))
  refine ⟨N₁, fun N hN ↦ ?_⟩
  rcases hN₁ N hN with ⟨h1, h2⟩
  rw [Real.dist_eq, abs_lt]
  have : 0 < 1 / ((k : ℝ) + 2) := by positivity
  exact ⟨by linarith, by linarith⟩
/-- If `u N / (c * log N) → 1` with `0 < c`, then `logb 2 (1 + u N) - logb 2 (1 + c * log N) → 0` as
`N → ∞`. -/
theorem tendsto_logb_one_add_sub_of_tendsto_div {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : Tendsto (fun N : ℕ ↦ u N / (c * log (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ logb 2 (1 + u N) - logb 2 (1 + c * log (N : ℝ))) atTop (𝓝 0) := by
  have hden := tendsto_atTop_add_const_left atTop 1 (tendsto_log_natCast_atTop.const_mul_atTop hc)
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  have hrat : Tendsto (fun N : ℕ ↦ (1 + u N) / (1 + c * log (N : ℝ))) atTop (𝓝 1) := by
    have hcomb : Tendsto (fun N : ℕ ↦ 1 / (1 + c * log (N : ℝ)) +
        (u N / (c * log (N : ℝ))) * (1 - 1 / (1 + c * log (N : ℝ)))) atTop (𝓝 1) := by
      simpa using hinv.add (hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv))
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hlog_pos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
    have hcN : c * log (N : ℝ) ≠ 0 := (mul_pos hc hlog_pos).ne'
    have h1cN : 1 + c * log (N : ℝ) ≠ 0 := by positivity
    field_simp [hcN, h1cN]; ring
  have hcont : ContinuousAt (logb 2) 1 := (Real.continuousAt_log one_ne_zero).div_const _
  have hlogb : Tendsto (fun N : ℕ ↦ logb 2 ((1 + u N) / (1 + c * log (N : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, logb_one] using hcont.tendsto.comp hrat
  refine hlogb.congr' ?_
  filter_upwards [eventually_gt_atTop 1,
    hrat.eventually (eventually_gt_nhds zero_lt_one)] with N hN hratN
  have hlog_pos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have h1cN : 0 < 1 + c * log (N : ℝ) := by positivity
  have h1uN : 0 < 1 + u N := (div_pos_iff_of_pos_right h1cN).1 hratN
  rw [logb_div h1uN.ne' h1cN.ne']
/-- Almost-sure deterministic equivalent for the sum-rate capacity upper bound. -/
theorem ae_tendsto_capacityUpperBound_sub_zero [IsProbabilityMeasure P] {K : ℕ}
    {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) : ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L -
          ∑ k : Fin K, logb 2 (1 + ρ_u * β k * ((L : ℝ) / m k) * log (N : ℝ))) atTop (𝓝 0) := by
  have hall : ∀ᵐ ω ∂P, ∀ k : Fin K, Tendsto
      (fun N : ℕ ↦ topLSum (fun i : Fin N ↦ Complex.normSq (H i k ω)) L /
        (((L : ℝ) / m k) * log (N : ℝ))) atTop (𝓝 1) :=
    ae_all_iff.2 fun k ↦ ae_tendsto_topLSum_div_log (hm k) (hindep k) (hH k) hL
  filter_upwards [hall] with ω hω
  have hterm : ∀ k : Fin K, Tendsto
      (fun N : ℕ ↦ userCapacityBound ρ_u (β k) (fun i : Fin N ↦ Complex.normSq (H i k ω)) L -
        logb 2 (1 + ρ_u * β k * ((L : ℝ) / m k) * log (N : ℝ))) atTop (𝓝 0) := fun k ↦ by
    have hc : 0 < ρ_u * β k * ((L : ℝ) / m k) :=
      mul_pos (mul_pos hρ (hβ k)) (div_pos (Nat.cast_pos.2 hL) (hm k))
    have hu : Tendsto
        (fun N : ℕ ↦ (ρ_u * β k * topLSum (fun i : Fin N ↦ Complex.normSq (H i k ω)) L) /
          ((ρ_u * β k * ((L : ℝ) / m k)) * log (N : ℝ))) atTop (𝓝 1) := (hω k).congr fun N ↦ by
      rw [mul_assoc (ρ_u * β k), mul_div_mul_left _ _ (mul_pos hρ (hβ k)).ne']
    simpa only [userCapacityBound_def] using tendsto_logb_one_add_sub_of_tendsto_div hc hu
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ hterm k
  simp only [Finset.sum_const, smul_zero, Finset.sum_sub_distrib] at hsum
  exact hsum.congr fun N ↦ by simp [capacityUpperBound_def]
/-! ### Section 3: Theorem 1 and Equation (22) -/
private theorem tendsto_logb_one_add_mul_div_logb {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ logb 2 (1 + c * x) / logb 2 x) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ c + 1 / x) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  have hlogc : Tendsto (fun x : ℝ ↦ log (c + 1 / x)) atTop (𝓝 (log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hinv
  have hdiv : Tendsto (fun x : ℝ ↦ 1 + log (c + 1 / x) / log x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hlogc.div_atTop Real.tendsto_log_atTop)
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : log x ≠ 0 := (log_pos hx).ne'
  have hlog2 : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have hc1x : 0 < c + 1 / x := by positivity
  have hprod : 1 + c * x = x * (c + 1 / x) := by field_simp [hx0.ne']; ring
  rw [logb, logb, div_div_div_cancel_right₀ hlog2, hprod,
    log_mul hx0.ne' hc1x.ne', add_div, div_self hlogx]
private theorem tendsto_logb_one_add_mul_div_logb_one_add_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ logb 2 (1 + a * x) / logb 2 (1 + b * x)) atTop (𝓝 1) := by
  have hquot := (tendsto_logb_one_add_mul_div_logb ha).div
    (tendsto_logb_one_add_mul_div_logb hb) one_ne_zero
  rw [div_self one_ne_zero] at hquot; refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlogbx : logb 2 x ≠ 0 := (div_pos (log_pos hx) (log_pos one_lt_two)).ne'
  dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hlogbx]
/-- For `0 < c` and `1 < N`, `logb 2 (1 + c * log N)` is strictly positive. -/
theorem logb_one_add_mul_log_pos {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 < N) :
    0 < logb 2 (1 + c * log (N : ℝ)) :=
  div_pos (log_pos (by linarith [mul_pos hc (log_pos (Nat.one_lt_cast.2 hN))])) (log_pos one_lt_two)
private lemma ae_nonneg_topLSum_of_hasLaw_gammaMeasure {X : ℕ → Ω → ℝ} {m : ℝ}
    (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P) (N L : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ topLSum (fun i : Fin N ↦ X i ω) L := by
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin N, 0 < X i ω :=
    ae_all_iff.2 fun i ↦ ((hX i).ae_iff (measurable_const.lt measurable_id)).2
      (TauCeti.Probability.ae_pos_gammaMeasure m m)
  filter_upwards [hall] with ω hω
  exact topLSum_nonneg (fun i ↦ (hω i).le) L
/-- For `0 < m`, `0 ≤ ρ_u`, `0 ≤ β_k`, and `X n ~ gammaMeasure m m`, `userCapacityBound ∈ L²`. -/
theorem memLp_userCapacityBound [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {m ρ_u β_k : ℝ} (hm : 0 < m)
    (hρ : 0 ≤ ρ_u) (hβ : 0 ≤ β_k) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P) (N L : ℕ) :
    MemLp (fun ω ↦ userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L) 2 P := by
  have hmeas_tuple : AEMeasurable (fun ω (i : Fin N) ↦ X i ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable
  have hmeas_R : AEStronglyMeasurable
      (fun ω ↦ userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L) P := by
    have hmeas_u : Measurable (fun x : Fin N → ℝ ↦ userCapacityBound ρ_u β_k x L) := by
      rw [funext fun x ↦ userCapacityBound_def ρ_u β_k x L]; unfold logb
      exact ((measurable_const.add ((measurable_topLSum L).const_mul _)).log).div_const _
    exact (hmeas_u.comp_aemeasurable hmeas_tuple).aestronglyMeasurable
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine (memLp_const (0 : ℝ)).mono' hmeas_R (ae_of_all _ fun ω ↦ ?_)
    have h0 : topLSum (fun i : Fin N ↦ X i ω) 0 = 0 := by simp [topLSum_def]
    simp [userCapacityBound_def, h0]
  · let U := logb 2 (1 + ρ_u * β_k * (L : ℝ))
    let C := (L : ℝ) * log 2
    have hC : 0 < C := mul_pos (Nat.cast_pos.2 hL) (log_pos one_lt_two)
    have hint_max2 := (integrable_max_topLSum_sub_and_sq hm zero_le_one hX N L).2
    have hint_dom : Integrable (fun ω ↦ 2 * U ^ 2 + (2 / C ^ 2) *
          (max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * 1) 0) ^ 2) P :=
      (integrable_const _).add (hint_max2.const_mul _)
    refine (memLp_two_iff_integrable_sq hmeas_R).2 (hint_dom.mono' (hmeas_R.pow 2) ?_)
    filter_upwards [ae_nonneg_topLSum_of_hasLaw_gammaMeasure hX N L] with ω htop
    rw [norm_of_nonneg (sq_nonneg _)]
    have hR_nonneg : 0 ≤ userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L := by
      rw [userCapacityBound_def]
      exact logb_nonneg one_lt_two (by linarith [mul_nonneg (mul_nonneg hρ hβ) htop])
    have hub : userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L ≤
        U + max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * 1) 0 / C := by
      rw [userCapacityBound_def]; simpa only [U, C, mul_one] using
        logb_one_add_mul_le_add_max_sub_div (mul_nonneg hρ hβ) htop (Nat.cast_pos.2 hL)
    have h1 := pow_le_pow_left₀ hR_nonneg hub 2
    have h2 : 0 ≤ (U - max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * 1) 0 / C) ^ 2 :=
      sq_nonneg _
    have h3 : 2 * (max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * 1) 0 / C) ^ 2 =
        (2 / C ^ 2) * (max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * 1) 0) ^ 2 := by
      rw [div_pow]; ring
    linarith
/-- Lower truncation bound on the expected single-user capacity bound via `topLSum`. -/
theorem le_integral_userCapacityBound [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m ρ_u β_k s : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ_u) (hβ : 0 ≤ β_k) (hs : 0 ≤ s)
    (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P) (N L : ℕ) :
    logb 2 (1 + ρ_u * β_k * ((L : ℝ) * s)) *
      (1 - P.real {ω | topLSum (fun i : Fin N ↦ X i ω) L ≤ (L : ℝ) * s}) ≤
      ∫ ω, userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L ∂P := by
  let L_low : ℝ := logb 2 (1 + ρ_u * β_k * ((L : ℝ) * s))
  let Y : Ω → ℝ := fun ω ↦ topLSum (fun i : Fin N ↦ X i ω) L
  let g : ℝ → ℝ := (Ioi ((L : ℝ) * s)).indicator fun _ ↦ L_low
  have hY : AEMeasurable Y P :=
    (measurable_topLSum L).comp_aemeasurable (aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable)
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Ioi
  let _ : IsProbabilityMeasure (P.map Y) :=
    ((hasLaw_map hY).isProbabilityMeasure_iff).1 inferInstance
  have hint_g_map : Integrable g (P.map Y) :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_const (measure_ne_top _ _))
  have hint_gY : Integrable (fun ω ↦ g (Y ω)) P := hint_g_map.comp_aemeasurable hY
  have hint_R := (memLp_userCapacityBound hm hρ hβ hX N L).integrable one_le_two
  have hmono : ∫ ω, g (Y ω) ∂P ≤ ∫ ω, userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L ∂P := by
    refine integral_mono_ae hint_gY hint_R ?_
    filter_upwards [ae_nonneg_topLSum_of_hasLaw_gammaMeasure hX N L] with ω htop
    dsimp [g, Y]
    by_cases hgt : (L : ℝ) * s < topLSum (fun i : Fin N ↦ X i ω) L
    · rw [indicator_of_mem (mem_Ioi.2 hgt), userCapacityBound_def]
      have h1 : 0 < 1 + ρ_u * β_k * ((L : ℝ) * s) :=
        by linarith [mul_nonneg (mul_nonneg hρ hβ) (mul_nonneg (Nat.cast_nonneg L) hs)]
      have hle : 1 + ρ_u * β_k * ((L : ℝ) * s) ≤
          1 + ρ_u * β_k * topLSum (fun i : Fin N ↦ X i ω) L := by nlinarith [mul_nonneg hρ hβ]
      exact (Real.strictMonoOn_logb one_lt_two).monotoneOn h1 (h1.trans_le hle) hle
    · rw [indicator_of_notMem (show topLSum (fun i : Fin N ↦ X i ω) L ∉ Ioi ((L : ℝ) * s) from hgt),
        userCapacityBound_def]
      exact logb_nonneg one_lt_two (by linarith [mul_nonneg (mul_nonneg hρ hβ) htop])
  have heval : ∫ ω, g (Y ω) ∂P = L_low * (1 - P.real {ω | Y ω ≤ (L : ℝ) * s}) := by
    rw [← integral_map hY hg_meas.aestronglyMeasurable,
      integral_indicator_const L_low measurableSet_Ioi, smul_eq_mul, mul_comm]
    congr 1; rw [show Ioi ((L : ℝ) * s) = (Iic ((L : ℝ) * s))ᶜ from compl_Iic.symm,
      probReal_compl_eq_one_sub measurableSet_Iic,
      map_measureReal_apply_of_aemeasurable hY measurableSet_Iic]
    rfl
  rwa [heval] at hmono
/-- Upper moment bounds on `userCapacityBound` and its square via excess `topLSum`. -/
theorem integral_userCapacityBound_le_and_sq_le [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m ρ_u β_k t : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ_u) (hβ : 0 ≤ β_k) (ht : 0 < t)
    (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P) (N : ℕ) {L : ℕ} (hL : 0 < L) :
    let U := logb 2 (1 + ρ_u * β_k * ((L : ℝ) * t))
    let Z : Ω → ℝ := fun ω ↦
      max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t) 0 / ((L : ℝ) * t * log 2)
    (∫ ω, userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L ∂P ≤ U + ∫ ω, Z ω ∂P) ∧
    (∫ ω, (userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L) ^ 2 ∂P ≤
      U ^ 2 + 2 * U * (∫ ω, Z ω ∂P) + ∫ ω, (Z ω) ^ 2 ∂P) := by
  intro U Z
  have hu₀ : 0 < (L : ℝ) * t := mul_pos (Nat.cast_pos.2 hL) ht
  rcases integrable_max_topLSum_sub_and_sq hm ht.le hX N L with ⟨hint_max1, hint_max2⟩
  have hint_Z : Integrable Z P := hint_max1.div_const _
  have hint_Z2 : Integrable (fun ω ↦ (Z ω) ^ 2) P :=
    (hint_max2.div_const (((L : ℝ) * t * log 2) ^ 2)).congr
      (ae_of_all _ fun ω ↦ (div_pow _ _ 2).symm)
  have hmem_R := memLp_userCapacityBound hm hρ hβ hX N L
  have hae_le : ∀ᵐ ω ∂P, 0 ≤ userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L ∧
        userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L ≤ U + Z ω := by
    filter_upwards [ae_nonneg_topLSum_of_hasLaw_gammaMeasure hX N L] with ω htop
    refine ⟨?_, ?_⟩
    · rw [userCapacityBound_def]
      exact logb_nonneg one_lt_two (by linarith [mul_nonneg (mul_nonneg hρ hβ) htop])
    · rw [userCapacityBound_def]
      exact logb_one_add_mul_le_add_max_sub_div (mul_nonneg hρ hβ) htop hu₀
  refine ⟨?_, ?_⟩
  · calc
      ∫ ω, userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L ∂P ≤ ∫ ω, (U + Z ω) ∂P :=
        integral_mono_ae (hmem_R.integrable one_le_two) ((integrable_const U).add hint_Z)
          (hae_le.mono fun _ h ↦ h.2)
      _ = U + ∫ ω, Z ω ∂P := by
        rw [integral_add (integrable_const U) hint_Z, integral_const, probReal_univ, one_smul]
  · have h1 : Integrable (fun ω ↦ U ^ 2 + (2 * U) * Z ω) P :=
      (integrable_const (U ^ 2)).add (hint_Z.const_mul (2 * U))
    calc
      ∫ ω, (userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L) ^ 2 ∂P ≤
          ∫ ω, ((U ^ 2 + (2 * U) * Z ω) + (Z ω) ^ 2) ∂P := by
        refine integral_mono_ae hmem_R.integrable_sq (h1.add hint_Z2) (hae_le.mono fun ω h ↦ ?_)
        linarith [pow_le_pow_left₀ h.1 h.2 2, add_sq U (Z ω)]
      _ = U ^ 2 + 2 * U * (∫ ω, Z ω ∂P) + ∫ ω, (Z ω) ^ 2 ∂P := by
        rw [integral_add h1 hint_Z2,
          integral_add (integrable_const (U ^ 2)) (hint_Z.const_mul (2 * U)),
          integral_const, probReal_univ, one_smul, integral_const_mul]
private lemma tendsto_tail_moments_three_log_zero [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m : ℝ} (hm : 0 < m) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P) {L : ℕ} (hL : 0 < L) :
    let t : ℕ → ℝ := fun N ↦ (3 / m) * log (N : ℝ)
    let Z : ℕ → Ω → ℝ := fun N ω ↦
      max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t N) 0 / ((L : ℝ) * t N * log 2)
    Tendsto (fun N : ℕ ↦ ∫ ω, Z N ω ∂P) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ ∫ ω, (Z N ω) ^ 2 ∂P) atTop (𝓝 0) := by
  intro t Z
  have ht_atTop : Tendsto (fun N : ℕ ↦ (L : ℝ) * t N * log 2) atTop atTop :=
    ((tendsto_log_natCast_atTop.const_mul_atTop (div_pos (by norm_num) hm)).const_mul_atTop
      (Nat.cast_pos.2 hL)).atTop_mul_const (log_pos one_lt_two)
  have hnum1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-1 : ℝ) / (m * Gamma m)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop).div_const _
  have hnum2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ)) / (m ^ 2 * Gamma m)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop one_half_pos).comp tendsto_natCast_atTop_atTop).div_const _
  have hub1_tend := hnum1.div_atTop ht_atTop
  have hub2_tend := hnum2.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht_atTop)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub1_tend ?_ ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub2_tend ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with N hN
    have htN : 0 < t N := mul_pos (div_pos (by norm_num) hm) (log_pos (Nat.one_lt_cast.2 hN))
    exact integral_nonneg fun ω ↦ div_nonneg (le_max_right _ _) (by positivity)
  · filter_upwards [eventually_gt_atTop 1, eventually_upperIncompleteGamma_mul_log_le (m + 1)
      (c := 3) (δ := 1) (by norm_num) zero_lt_one] with N hN hgamma
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans hN)
    have htN : 0 < t N := mul_pos (div_pos (by norm_num) hm) (log_pos (Nat.one_lt_cast.2 hN))
    have h1 := (integral_max_topLSum_sub_le hm htN.le hX N L).1
    rw [show m * t N = 3 * log (N : ℝ) by dsimp [t]; field_simp [hm.ne']] at h1
    rw [show (3 : ℝ) - 1 = 2 by norm_num] at hgamma
    have hN_mul : (N : ℝ) * (N : ℝ) ^ (-2 : ℝ) = (N : ℝ) ^ (-1 : ℝ) := by
      nth_rw 1 [← rpow_one (N : ℝ)]; rw [← rpow_add hN_pos]; norm_num
    dsimp [Z]; rw [integral_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hG : 0 ≤ m * Gamma m := mul_nonneg hm.le (Gamma_pos_of_pos hm).le
    exact (h1.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hgamma hG) hN_pos.le)).trans_eq (by rw [← mul_div_assoc, hN_mul])
  · filter_upwards [eventually_gt_atTop 1] with N _
    exact integral_nonneg fun ω ↦ sq_nonneg (Z N ω)
  · filter_upwards [eventually_gt_atTop 1, eventually_upperIncompleteGamma_mul_log_le (m + 2)
      (c := 3) (δ := 1 / 2) (by norm_num) one_half_pos] with N hN hgamma
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans hN)
    have htN : 0 < t N := mul_pos (div_pos (by norm_num) hm) (log_pos (Nat.one_lt_cast.2 hN))
    have h2 := (integral_max_topLSum_sub_le hm htN.le hX N L).2
    rw [show m * t N = 3 * log (N : ℝ) by dsimp [t]; field_simp [hm.ne']] at h2
    rw [show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num] at hgamma
    have hN_mul : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(5 / 2 : ℝ)) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← rpow_two, ← rpow_add hN_pos]; norm_num
    have hZ2_eq : (fun ω ↦ (Z N ω) ^ 2) = fun ω ↦
        (max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t N) 0) ^ 2 /
          ((L : ℝ) * t N * log 2) ^ 2 := by ext ω; dsimp [Z]; rw [div_pow]
    rw [hZ2_eq, integral_div]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hG : 0 ≤ m ^ 2 * Gamma m := mul_nonneg (sq_nonneg m) (Gamma_pos_of_pos hm).le
    exact (h2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgamma hG)
      (sq_nonneg _))).trans_eq (by rw [← mul_div_assoc, hN_mul])
private lemma tendsto_integral_and_variance_userCapacityBound_aux [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m ρ_u β_k : ℝ} (hm : 0 < m) (hρ : 0 < ρ_u) (hβ : 0 < β_k)
    (hindep : iIndepFun X P) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P)
    {L : ℕ} (hL : 0 < L) :
    let D : ℕ → ℝ := fun N ↦ logb 2 (1 + (L : ℝ) * (ρ_u * β_k / m) * log (N : ℝ))
    let R : ℕ → Ω → ℝ := fun N ω ↦ userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L
    Tendsto (fun N : ℕ ↦ (∫ ω, R N ω ∂P) / D N) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ ↦ variance (R N) P / (D N) ^ 2) atTop (𝓝 0) := by
  intro D R
  let c : ℝ := (L : ℝ) * (ρ_u * β_k / m)
  have hc : 0 < c := mul_pos (Nat.cast_pos.2 hL) (div_pos (mul_pos hρ hβ) hm)
  let t (N : ℕ) := (3 / m) * log (N : ℝ)
  let s (N : ℕ) := ((1 - 1 / 2) / m) * log (N : ℝ)
  let U (N : ℕ) := logb 2 (1 + ρ_u * β_k * ((L : ℝ) * t N))
  let L_low (N : ℕ) := logb 2 (1 + ρ_u * β_k * ((L : ℝ) * s N))
  let Z (N : ℕ) (ω : Ω) :=
    max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t N) 0 / ((L : ℝ) * t N * log 2)
  let p_bad (N : ℕ) := P.real {ω | topLSum (fun i : Fin N ↦ X i ω) L ≤ (L : ℝ) * s N}
  have hD_atTop : Tendsto D atTop atTop := ((Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hc))).atTop_div_const
      (log_pos one_lt_two)).comp tendsto_log_natCast_atTop
  have hU_div : Tendsto (fun N : ℕ ↦ U N / D N) atTop (𝓝 1) :=
    ((tendsto_logb_one_add_mul_div_logb_one_add_mul (a := 3 * c) (b := c)
      (by positivity) hc).comp tendsto_log_natCast_atTop).congr fun N ↦ by
      dsimp [U, D, t, c]; congr 3; ring
  have hL_div : Tendsto (fun N : ℕ ↦ L_low N / D N) atTop (𝓝 1) :=
    ((tendsto_logb_one_add_mul_div_logb_one_add_mul (a := (1 / 2) * c) (b := c)
      (by positivity) hc).comp tendsto_log_natCast_atTop).congr fun N ↦ by
      dsimp [L_low, D, s, c]; congr 3; ring
  rcases tendsto_tail_moments_three_log_zero hm hX hL with ⟨hZ1, hZ2⟩
  have hp_bad : Tendsto p_bad atTop (𝓝 0) := by
    have hub : Tendsto (fun N : ℕ ↦ (L : ℝ) * (N : ℝ) ^ (-2 : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop two_pos).comp tendsto_natCast_atTop_atTop).const_mul _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_block_prob_le_inv_sq hm hL one_half_pos (by norm_num)] with N hN
    dsimp [p_bad, s]
    have hmb := measureReal_topLSum_le_block_bound hm hindep hX hL N
      (((1 - 1 / 2) / m) * log (N : ℝ))
    have hprob := hmb.1.trans hmb.2
    rw [show m * (((1 - 1 / 2) / m) * log (N : ℝ)) =
      (1 - 1 / 2) * log (N : ℝ) by field_simp [hm.ne']] at hprob
    exact hprob.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg L))
  have hlow_tend : Tendsto (fun N : ℕ ↦ (L_low N / D N) * (1 - p_bad N)) atTop (𝓝 1) := by
    simpa using hL_div.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_bad)
  have hhigh_tend : Tendsto (fun N : ℕ ↦ U N / D N + (∫ ω, Z N ω ∂P) / D N) atTop (𝓝 1) := by
    simpa using hU_div.add (hZ1.div_atTop hD_atTop)
  have hmean : Tendsto (fun N : ℕ ↦ (∫ ω, R N ω ∂P) / D N) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hhigh_tend ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with N hN
      have hsN : 0 ≤ s N := mul_nonneg (by positivity) (log_pos (Nat.one_lt_cast.2 hN)).le
      have hle := le_integral_userCapacityBound hm hρ.le hβ.le hsN hX N L
      calc (L_low N / D N) * (1 - p_bad N) = (L_low N * (1 - p_bad N)) / D N := by ring
        _ ≤ (∫ ω, R N ω ∂P) / D N :=
          div_le_div_of_nonneg_right hle (logb_one_add_mul_log_pos hc hN).le
    · filter_upwards [eventually_gt_atTop 1] with N hN
      have htN : 0 < t N := mul_pos (div_pos (by norm_num) hm) (log_pos (Nat.one_lt_cast.2 hN))
      have hle := (integral_userCapacityBound_le_and_sq_le hm hρ.le hβ.le htN hX N hL).1
      rw [← add_div]; exact div_le_div_of_nonneg_right hle (logb_one_add_mul_log_pos hc hN).le
  refine ⟨hmean, ?_⟩
  have hub_var : Tendsto (fun N : ℕ ↦ ((U N / D N) ^ 2 + 2 * (U N / D N) * ((∫ ω, Z N ω ∂P) / D N) +
        (∫ ω, (Z N ω) ^ 2 ∂P) / (D N) ^ 2) - ((∫ ω, R N ω ∂P) / D N) ^ 2) atTop (𝓝 0) := by
    have hD2 := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hD_atTop
    have h1 : Tendsto (fun N : ℕ ↦ (U N / D N) ^ 2 + 2 * (U N / D N) * ((∫ ω, Z N ω ∂P) / D N) +
          (∫ ω, (Z N ω) ^ 2 ∂P) / (D N) ^ 2) atTop (𝓝 1) := by
      simpa using ((hU_div.pow 2).add
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hU_div).mul (hZ1.div_atTop hD_atTop))).add
        (hZ2.div_atTop hD2)
    simpa using h1.sub (hmean.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_var
    (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have htN : 0 < t N := mul_pos (div_pos (by norm_num) hm) (log_pos (Nat.one_lt_cast.2 hN))
  have hDN : 0 < D N := logb_one_add_mul_log_pos hc hN
  have hsq_le := (integral_userCapacityBound_le_and_sq_le hm hρ.le hβ.le htN hX N hL).2
  rw [variance_eq_sub (memLp_userCapacityBound hm hρ.le hβ.le hX N L)]
  change ((∫ ω, (R N ω) ^ 2 ∂P) - (∫ ω, R N ω ∂P) ^ 2) / (D N) ^ 2 ≤ _
  have halg : (U N ^ 2 + 2 * U N * (∫ ω, Z N ω ∂P) + ∫ ω, (Z N ω) ^ 2 ∂P -
      (∫ ω, R N ω ∂P) ^ 2) / (D N) ^ 2 =
      ((U N / D N) ^ 2 + 2 * (U N / D N) * ((∫ ω, Z N ω ∂P) / D N) +
        (∫ ω, (Z N ω) ^ 2 ∂P) / (D N) ^ 2) - ((∫ ω, R N ω ∂P) / D N) ^ 2 := by
    field_simp [hDN.ne']
  rw [← halg]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
/-- Single-user capacity upper-bound expectation scaling as $N \to \infty$. -/
theorem tendsto_integral_userCapacityBound_div [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m ρ_u β_k : ℝ} (hm : 0 < m) (hρ : 0 < ρ_u) (hβ : 0 < β_k)
    (hindep : iIndepFun X P) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P)
    {L : ℕ} (hL : 0 < L) : Tendsto
      (fun N : ℕ ↦ (∫ ω, userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L ∂P) /
        logb 2 (1 + (L : ℝ) * (ρ_u * β_k / m) * log (N : ℝ))) atTop (𝓝 1) :=
  (tendsto_integral_and_variance_userCapacityBound_aux hm hρ hβ hindep hX hL).1
/-- Single-user capacity upper-bound squared coefficient of variation vanishes as $N \to \infty$. -/
theorem tendsto_variance_userCapacityBound_div_sq [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {m ρ_u β_k : ℝ} (hm : 0 < m) (hρ : 0 < ρ_u) (hβ : 0 < β_k)
    (hindep : iIndepFun X P) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m m) P)
    {L : ℕ} (hL : 0 < L) : Tendsto (fun N : ℕ ↦ variance
          (fun ω ↦ userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L) P /
        (∫ ω, userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L ∂P) ^ 2) atTop (𝓝 0) := by
  rcases tendsto_integral_and_variance_userCapacityBound_aux hm hρ hβ hindep hX hL with
    ⟨hmean, hvar_div_D2⟩
  have hc : 0 < (L : ℝ) * (ρ_u * β_k / m) :=
    mul_pos (Nat.cast_pos.2 hL) (div_pos (mul_pos hρ hβ) hm)
  have hquot := hvar_div_D2.div (hmean.pow 2) (by norm_num)
  rw [zero_div] at hquot; refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hDN := (logb_one_add_mul_log_pos hc hN).ne'
  dsimp only [Pi.div_apply]; rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hDN)]
/-- Cauchy–Schwarz variance bound for a finite sum of `L²(P)` random variables. -/
theorem variance_sum_le_card_mul_sum_variance {ι : Type*} [IsProbabilityMeasure P] (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) : variance (fun ω ↦ ∑ i ∈ s, f i ω) P ≤
      (s.card : ℝ) * ∑ i ∈ s, variance (f i) P := by
  have hmeas_sum : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
    Finset.aestronglyMeasurable_fun_sum s fun i hi ↦ (hf i hi).aestronglyMeasurable
  have hint_sq_sum : Integrable (fun ω ↦ (∑ i ∈ s, f i ω) ^ 2) P := by
    refine ((integrable_finsetSum s fun i hi ↦ (hf i hi).integrable_sq).const_mul
      (s.card : ℝ)).mono' (hmeas_sum.pow 2) (ae_of_all _ fun ω ↦ ?_)
    rw [norm_of_nonneg (sq_nonneg _)]
    simpa [nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ f i ω)
  have hmem_sum : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
    (memLp_two_iff_integrable_sq hmeas_sum).2 hint_sq_sum
  rw [variance_eq_integral hmem_sum.aemeasurable]
  have hint_f : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ (hf i hi).integrable one_le_two
  have hint_cent : ∀ i ∈ s, Integrable (fun ω ↦ (f i ω - ∫ ω', f i ω' ∂P) ^ 2) P :=
    fun i hi ↦ ((hf i hi).sub (memLp_const _)).integrable_sq
  have hpoint : ∀ ω : Ω, ((∑ i ∈ s, f i ω) - ∫ ω', (∑ i ∈ s, f i ω') ∂P) ^ 2 ≤
      (s.card : ℝ) * ∑ i ∈ s, (f i ω - ∫ ω', f i ω' ∂P) ^ 2 := fun ω ↦ by
    rw [integral_finsetSum s hint_f, ← Finset.sum_sub_distrib]
    simpa [nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ f i ω - ∫ ω', f i ω' ∂P)
  calc
    ∫ ω, ((∑ i ∈ s, f i ω) - ∫ ω', (∑ i ∈ s, f i ω') ∂P) ^ 2 ∂P ≤
        ∫ ω, ((s.card : ℝ) * ∑ i ∈ s, (f i ω - ∫ ω', f i ω' ∂P) ^ 2) ∂P :=
      integral_mono ((hmem_sum.sub (memLp_const _)).integrable_sq)
        ((integrable_finsetSum s hint_cent).const_mul _) hpoint
    _ = (s.card : ℝ) * ∑ i ∈ s, variance (f i) P := by
      rw [integral_const_mul, integral_finsetSum s hint_cent]; congr 1
      exact Finset.sum_congr rfl fun _ h ↦ (variance_eq_integral (hf _ h).aemeasurable).symm
/-- For `K > 0`, `L > 0`, `N > 1`, and positive channel parameters, the multiuser deterministic
equivalent is strictly positive. -/
theorem sum_deterministicEquivalent_pos {K : ℕ} [NeZero K] {m β : Fin K → ℝ} {ρ_u : ℝ}
    {L N : ℕ} (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L) (hN : 1 < N) :
    0 < ∑ k : Fin K, logb 2 (1 + (L : ℝ) * (ρ_u * β k / m k) * log (N : ℝ)) :=
  Finset.sum_pos (fun k _ ↦ logb_one_add_mul_log_pos
    (mul_pos (Nat.cast_pos.2 hL) (div_pos (mul_pos hρ (hβ k)) (hm k))) hN) Finset.univ_nonempty
private lemma integrable_capacityUpperBound [IsFiniteMeasure P] {K : ℕ}
    {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} (N L : ℕ)
    (hρ : 0 ≤ ρ_u) (hβ : ∀ k, 0 ≤ β k) (hm : ∀ k, 0 < m k) (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) :
    Integrable (fun ω ↦ capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L) P := by
  have heq : (fun ω ↦ capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L) =
      fun ω ↦ ∑ k : Fin K, userCapacityBound ρ_u (β k)
        (fun i : Fin N ↦ Complex.normSq (H i k ω)) L := by
    ext ω; simp [capacityUpperBound_def]
  rw [heq]; exact integrable_finsetSum Finset.univ fun k _ ↦
    (memLp_userCapacityBound (hm k) hρ (hβ k) (hH k) N L).integrable one_le_two
private lemma tendsto_single_div_sum_deterministicEquivalent {K : ℕ} {m β : Fin K → ℝ}
    {ρ_u : ℝ} {L : ℕ} (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k)
    (hL : 0 < L) (k : Fin K) : Tendsto (fun N : ℕ ↦
        logb 2 (1 + (L : ℝ) * (ρ_u * β k / m k) * log (N : ℝ)) /
          (∑ j : Fin K, logb 2 (1 + (L : ℝ) * (ρ_u * β j / m j) * log (N : ℝ))))
      atTop (𝓝 (1 / (K : ℝ))) := by
  have hK_pos : 0 < K := Fin.pos k
  have hc : ∀ j : Fin K, 0 < (L : ℝ) * (ρ_u * β j / m j) := fun j ↦
    mul_pos (Nat.cast_pos.2 hL) (div_pos (mul_pos hρ (hβ j)) (hm j))
  have hrat : ∀ j : Fin K, Tendsto
      (fun N : ℕ ↦ logb 2 (1 + (L : ℝ) * (ρ_u * β j / m j) * log (N : ℝ)) /
        logb 2 (1 + (L : ℝ) * (ρ_u * β k / m k) * log (N : ℝ))) atTop (𝓝 1) := fun j ↦
    (tendsto_logb_one_add_mul_div_logb_one_add_mul (hc j) (hc k)).comp tendsto_log_natCast_atTop
  have hsum : Tendsto (fun N : ℕ ↦ ∑ j : Fin K,
        logb 2 (1 + (L : ℝ) * (ρ_u * β j / m j) * log (N : ℝ)) /
          logb 2 (1 + (L : ℝ) * (ρ_u * β k / m k) * log (N : ℝ))) atTop (𝓝 (K : ℝ)) := by
    simpa [nsmul_eq_mul] using tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun j _ ↦ hrat j
  have hinv := (tendsto_const_nhds (x := (1 : ℝ))).div hsum (Nat.cast_ne_zero.2 hK_pos.ne')
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N _
  dsimp only [Pi.div_apply]; rw [← Finset.sum_div, one_div_div]
/-- Asymptotic ratio limit for the expected sum-rate capacity upper bound. -/
theorem tendsto_expectation_capacityUpperBound_div [IsProbabilityMeasure P] {K : ℕ} [NeZero K]
    {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) : Tendsto (fun N : ℕ ↦
        (∫ ω, capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L ∂P) /
          (∑ k : Fin K, logb 2 (1 + (L : ℝ) * (ρ_u * β k / m k) * log (N : ℝ)))) atTop (𝓝 1) := by
  let D (k : Fin K) (N : ℕ) := logb 2 (1 + (L : ℝ) * (ρ_u * β k / m k) * log (N : ℝ))
  let D_sum (N : ℕ) := ∑ k : Fin K, D k N
  let R (k : Fin K) (N : ℕ) (ω : Ω) :=
    userCapacityBound ρ_u (β k) (fun i : Fin N ↦ Complex.normSq (H i k ω)) L
  have hterm : ∀ k : Fin K, Tendsto (fun N : ℕ ↦ ((∫ ω, R k N ω ∂P) / D k N) * (D k N / D_sum N))
      atTop (𝓝 (1 / (K : ℝ))) := fun k ↦ by
    simpa only [one_mul] using
      (tendsto_integral_userCapacityBound_div (hm k) hρ (hβ k) (hindep k) (hH k) hL).mul
        (tendsto_single_div_sum_deterministicEquivalent hρ hβ hm hL k)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ hterm k
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hsum_const : ∑ _k : Fin K, (1 / (K : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hK_ne]
  rw [hsum_const] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hint_R : ∀ k : Fin K, Integrable (R k N) P := fun k ↦
    (memLp_userCapacityBound (hm k) hρ.le (hβ k).le (hH k) N L).integrable one_le_two
  have hcap_eq : (fun ω ↦ capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L) =
      fun ω ↦ ∑ k : Fin K, R k N ω := by ext ω; simp [capacityUpperBound_def, R]
  rw [hcap_eq, integral_finsetSum Finset.univ fun k _ ↦ hint_R k, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc_k : 0 < (L : ℝ) * (ρ_u * β k / m k) :=
    mul_pos (Nat.cast_pos.2 hL) (div_pos (mul_pos hρ (hβ k)) (hm k))
  rw [div_mul_div_cancel₀ (logb_one_add_mul_log_pos hc_k hN).ne']
/-- Squared coefficient of variation of $\mathcal{R}_{\mathrm{u}}$ vanishes as $N \to \infty$. -/
theorem tendsto_scv_capacityUpperBound_zero [IsProbabilityMeasure P] {K : ℕ} [NeZero K]
    {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) : Tendsto (fun N : ℕ ↦
        variance (fun ω ↦ capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L) P /
        (∫ ω, capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L ∂P) ^ 2) atTop (𝓝 0) := by
  let D (k : Fin K) (N : ℕ) := logb 2 (1 + (L : ℝ) * (ρ_u * β k / m k) * log (N : ℝ))
  let D_sum (N : ℕ) := ∑ k : Fin K, D k N
  let R (k : Fin K) (N : ℕ) (ω : Ω) :=
    userCapacityBound ρ_u (β k) (fun i : Fin N ↦ Complex.normSq (H i k ω)) L
  let R_u (N : ℕ) (ω : Ω) := capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L
  have hterm : ∀ k : Fin K, Tendsto (fun N : ℕ ↦ (variance (R k N) P / (∫ ω, R k N ω ∂P) ^ 2) *
        ((∫ ω, R k N ω ∂P) / D k N) ^ 2 * (D k N / D_sum N) ^ 2) atTop (𝓝 0) := fun k ↦ by
    have h1 := tendsto_variance_userCapacityBound_div_sq (hm k) hρ (hβ k) (hindep k) (hH k) hL
    have h2 := (tendsto_integral_userCapacityBound_div (hm k) hρ (hβ k) (hindep k) (hH k) hL).pow 2
    have h3 := (tendsto_single_div_sum_deterministicEquivalent hρ hβ hm hL k).pow 2
    simpa using (h1.mul h2).mul h3
  have hub_tend : Tendsto (fun N : ℕ ↦ (K : ℝ) * ∑ k : Fin K,
        (variance (R k N) P / (∫ ω, R k N ω ∂P) ^ 2) *
          ((∫ ω, R k N ω ∂P) / D k N) ^ 2 * (D k N / D_sum N) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (K : ℝ))).mul
      (tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ hterm k)
  have hvar_div_Dsum2 : Tendsto (fun N : ℕ ↦ variance (R_u N) P / (D_sum N) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tend
      (Eventually.of_forall fun _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) ?_
    filter_upwards [eventually_gt_atTop 1, Filter.eventually_all.2 fun k : Fin K ↦
        (tendsto_integral_userCapacityBound_div (hm k) hρ (hβ k) (hindep k) (hH k) hL).eventually
          (eventually_gt_nhds zero_lt_one)] with N hN hmeanN
    have hcs := variance_sum_le_card_mul_sum_variance (Finset.univ : Finset (Fin K))
      (f := fun k ↦ R k N) (fun k _ ↦ memLp_userCapacityBound (hm k) hρ.le (hβ k).le (hH k) N L)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hRu_eq : R_u N = fun ω ↦ ∑ k : Fin K, R k N ω := by
      ext ω; simp [R_u, capacityUpperBound_def, R]
    rw [← hRu_eq] at hcs
    calc
      variance (R_u N) P / (D_sum N) ^ 2 ≤
          ((K : ℝ) * ∑ k : Fin K, variance (R k N) P) / (D_sum N) ^ 2 :=
        div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = (K : ℝ) * ∑ k : Fin K, (variance (R k N) P / (∫ ω, R k N ω ∂P) ^ 2) *
              ((∫ ω, R k N ω ∂P) / D k N) ^ 2 * (D k N / D_sum N) ^ 2 := by
        rw [mul_div_assoc, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hc_k : 0 < (L : ℝ) * (ρ_u * β k / m k) :=
          mul_pos (Nat.cast_pos.2 hL) (div_pos (mul_pos hρ (hβ k)) (hm k))
        have hDk_pos : 0 < D k N := logb_one_add_mul_log_pos hc_k hN
        have hRk_pos : 0 < ∫ ω, R k N ω ∂P := (div_pos_iff_of_pos_right hDk_pos).1 (hmeanN k)
        field_simp [hDk_pos.ne', hRk_pos.ne']
  have hmean_sum := tendsto_expectation_capacityUpperBound_div hρ hβ hm hL hindep hH
  have hquot := hvar_div_Dsum2.div (hmean_sum.pow 2) (by norm_num)
  rw [zero_div] at hquot; refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hDsum_pos : 0 < D_sum N := sum_deterministicEquivalent_pos hρ hβ hm hL hN
  change (variance (R_u N) P / (D_sum N) ^ 2) / ((∫ ω, R_u N ω ∂P) / D_sum N) ^ 2 = _
  rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hDsum_pos.ne')]
/-- The normalized random ratio $\mathcal{X}_N$ has asymptotic mean $1$ and variance $0$. -/
theorem tendsto_normalizedRatio_mean_and_variance [IsProbabilityMeasure P] {K : ℕ} [NeZero K]
    {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) :
    let 𝒳 : ℕ → Ω → ℝ := fun N ω ↦ capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L /
        (∑ k : Fin K, logb 2 (1 + ρ_u * β k * ((L : ℝ) / m k) * log (N : ℝ)))
    Tendsto (fun N : ℕ ↦ ∫ ω, 𝒳 N ω ∂P) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ ↦ variance (𝒳 N) P) atTop (𝓝 0) := by
  intro 𝒳
  let D_sum (N : ℕ) := ∑ k : Fin K, logb 2 (1 + (L : ℝ) * (ρ_u * β k / m k) * log (N : ℝ))
  have halg : ∀ N : ℕ, (∑ k : Fin K, logb 2 (1 + ρ_u * β k * ((L : ℝ) / m k) * log (N : ℝ))) =
        D_sum N := fun N ↦ Finset.sum_congr rfl fun k _ ↦ by congr 3; ring
  have hmean := tendsto_expectation_capacityUpperBound_div hρ hβ hm hL hindep hH
  have hscv := tendsto_scv_capacityUpperBound_zero hρ hβ hm hL hindep hH
  refine ⟨hmean.congr fun N ↦ by dsimp [𝒳]; rw [integral_div, halg N], ?_⟩
  have hmul := hscv.mul (hmean.pow 2)
  rw [zero_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 1,
    hmean.eventually (eventually_gt_nhds zero_lt_one)] with N hN hmeanN
  have hDsum_pos : 0 < D_sum N := sum_deterministicEquivalent_pos hρ hβ hm hL hN
  let E_N := ∫ ω, capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L ∂P
  have hE_pos : 0 < E_N := (div_pos_iff_of_pos_right hDsum_pos).1 hmeanN
  have hdiv_eq : 𝒳 N = fun ω ↦
      capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L * (D_sum N)⁻¹ := by
    ext ω; dsimp [𝒳]; rw [halg N, div_eq_mul_inv]
  change (variance
    (fun ω ↦ capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L) P / E_N ^ 2) *
    (E_N / D_sum N) ^ 2 = variance (𝒳 N) P
  rw [hdiv_eq, variance_mul_const]
  have hD_ne : D_sum N ≠ 0 := hDsum_pos.ne'
  have hE_ne : E_N ≠ 0 := hE_pos.ne'
  field_simp [hD_ne, hE_ne]
/-! ### Section 4: Corollary 1 and Remark 3 -/
private theorem tendsto_deterministicEquivalent_div_logb_log {K : ℕ} {m β : Fin K → ℝ} {ρ_u : ℝ}
    {L : ℕ} (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L) : Tendsto
      (fun N : ℕ ↦ (∑ k : Fin K, logb 2 (1 + ρ_u * β k * ((L : ℝ) / m k) * log (N : ℝ))) /
          logb 2 (log (N : ℝ))) atTop (𝓝 (K : ℝ)) := by
  have hterm : ∀ k : Fin K, Tendsto
      (fun N : ℕ ↦ logb 2 (1 + ρ_u * β k * ((L : ℝ) / m k) * log (N : ℝ)) / logb 2 (log (N : ℝ)))
      atTop (𝓝 1) := fun k ↦ (tendsto_logb_one_add_mul_div_logb
      (mul_pos (mul_pos hρ (hβ k)) (div_pos (Nat.cast_pos.2 hL) (hm k)))).comp
      tendsto_log_natCast_atTop
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦ hterm k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
  exact hsum.congr fun _ ↦ (Finset.sum_div _ _ _).symm
private lemma ae_tendsto_capacityUpperBound_div_logb_log [IsProbabilityMeasure P] {K : ℕ}
    {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) : ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L /
        logb 2 (log (N : ℝ))) atTop (𝓝 (K : ℝ)) := by
  have hlogb_atTop : Tendsto (fun N : ℕ ↦ logb 2 (log (N : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop).atTop_div_const (log_pos one_lt_two)
  filter_upwards [ae_tendsto_capacityUpperBound_sub_zero hρ hβ hm hL hindep hH] with ω hω_u
  have h1 := (hω_u.div_atTop hlogb_atTop).add
    (tendsto_deterministicEquivalent_div_logb_log hρ hβ hm hL)
  rw [zero_add] at h1; exact h1.congr fun N ↦ by rw [sub_div, sub_add_cancel]
/-- Almost-sure double-logarithmic sandwich for the optimal receive antenna selection capacity. -/
theorem ae_eventually_optimalSelectionCapacity_sandwich_logb_log [IsProbabilityMeasure P]
    {K : ℕ} [NeZero K] {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, (1 - ε) * logb 2 (log (N : ℝ)) ≤ optimalSelectionCapacity ρ_u
          (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L ∧ optimalSelectionCapacity ρ_u
        (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L ≤
          ((K : ℝ) + ε) * logb 2 (log (N : ℝ)) := by
  let k₀ : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  have hlogb_atTop : Tendsto (fun N : ℕ ↦ logb 2 (log (N : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop).atTop_div_const (log_pos one_lt_two)
  filter_upwards [ae_tendsto_capacityUpperBound_div_logb_log hρ hβ hm hL hindep hH,
    ae_tendsto_topLSum_div_log (hm k₀) (hindep k₀) (hH k₀) hL] with ω hRu_div hω_k0
  have hRk0_div : Tendsto (fun N : ℕ ↦
        userCapacityBound ρ_u (β k₀) (fun i : Fin N ↦ Complex.normSq (H i k₀ ω)) L /
          logb 2 (log (N : ℝ))) atTop (𝓝 1) := by
    have hc0 : 0 < ρ_u * β k₀ * ((L : ℝ) / m k₀) :=
      mul_pos (mul_pos hρ (hβ k₀)) (div_pos (Nat.cast_pos.2 hL) (hm k₀))
    have hu0 : Tendsto (fun N ↦ ρ_u * β k₀ * topLSum (fun i : Fin N ↦ Complex.normSq (H i k₀ ω)) L /
          ((ρ_u * β k₀ * ((L : ℝ) / m k₀)) * log (N : ℝ))) atTop (𝓝 1) := hω_k0.congr fun N ↦ by
      rw [mul_assoc (ρ_u * β k₀), mul_div_mul_left _ _ (mul_pos hρ (hβ k₀)).ne']
    have h1 := ((tendsto_logb_one_add_sub_of_tendsto_div hc0 hu0).div_atTop hlogb_atTop).add
      ((tendsto_logb_one_add_mul_div_logb hc0).comp tendsto_log_natCast_atTop)
    rw [zero_add] at h1; refine h1.congr fun N ↦ ?_
    dsimp only [Function.comp_def]; rw [userCapacityBound_def, sub_div, sub_add_cancel]
  filter_upwards [eventually_ge_atTop L,
    tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    hRk0_div.eventually (eventually_gt_nhds (by linarith : 1 - ε < 1)),
    hRu_div.eventually (eventually_lt_nhds (by linarith : (K : ℝ) < (K : ℝ) + ε))]
    with N hLN hlogN_gt1 hlowN hhighN
  have hlogb_pos : 0 < logb 2 (log (N : ℝ)) := div_pos (log_pos hlogN_gt1) (log_pos one_lt_two)
  have hsand_low := singleUserCapacity_le_optimalSelectionCapacity hLN hρ.le
    (of fun (i : Fin N) k ↦ H i k ω) (fun k ↦ (hβ k).le) k₀
  rw [userChannelGainSq_of] at hsand_low
  exact ⟨((lt_div_iff₀ hlogb_pos).1 hlowN).le.trans hsand_low,
    (optimalSelectionCapacity_le_capacityUpperBound hLN hρ.le (of fun (i : Fin N) k ↦ H i k ω)
      (fun k ↦ (hβ k).le)).trans ((div_lt_iff₀ hlogb_pos).1 hhighN).le⟩
/-- Almost-sure scaling law $\mathcal{R}_{\mathrm{o}}^{(K)} = \mathcal{O}(\log\log N)$. -/
theorem ae_optimalSelectionCapacity_isBigO_log_log [IsProbabilityMeasure P] {K : ℕ}
    {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) : ∀ᵐ ω ∂P,
      (fun N ↦ optimalSelectionCapacity ρ_u (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L)
        =O[atTop] (fun N : ℕ ↦ log (log (N : ℝ))) := by
  filter_upwards [ae_tendsto_capacityUpperBound_div_logb_log hρ hβ hm hL hindep hH] with ω hRu_div
  refine IsBigO.of_bound (((K : ℝ) + 1) / log 2) ?_
  filter_upwards [eventually_ge_atTop L,
    tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    hRu_div.eventually (eventually_lt_nhds (by linarith : (K : ℝ) < (K : ℝ) + 1))]
    with N hLN hlogN_gt1 hhighN
  have hloglog_pos : 0 < log (log (N : ℝ)) := log_pos hlogN_gt1
  have hlogb_pos : 0 < logb 2 (log (N : ℝ)) := div_pos hloglog_pos (log_pos one_lt_two)
  have hnonneg := optimalSelectionCapacity_nonneg hρ.le
    (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) (L := L)
  have hsand_high := optimalSelectionCapacity_le_capacityUpperBound hLN hρ.le
    (of fun (i : Fin N) k ↦ H i k ω) (fun k ↦ (hβ k).le)
  rw [norm_of_nonneg hnonneg, norm_of_nonneg hloglog_pos.le]
  have hub := hsand_high.trans ((div_lt_iff₀ hlogb_pos).1 hhighN).le
  rw [logb] at hub; linarith [show ((K : ℝ) + 1) * (log (log (N : ℝ)) / log 2) =
    ((K : ℝ) + 1) / log 2 * log (log (N : ℝ)) by ring]
/-- For any $L$-antenna selection rule `sel N ω ∈ candidateSubsets N L` ($N \ge L$),
$\mathcal{R}_{\mathrm{sel}}(N) = \mathcal{O}(\log(\log N))$ almost surely. -/
theorem ae_suboptimalSelectionCapacity_isBigO_log_log [IsProbabilityMeasure P] {K : ℕ}
    {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P)
    (sel : (N : ℕ) → Ω → Finset (Fin N)) (hsel : ∀ N ≥ L, ∀ ω, sel N ω ∈ candidateSubsets N L) :
    ∀ᵐ ω ∂P, (fun N : ℕ ↦ subsetCapacity ρ_u
          (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) (sel N ω))
        =O[atTop] (fun N : ℕ ↦ log (log (N : ℝ))) := by
  filter_upwards [ae_optimalSelectionCapacity_isBigO_log_log hρ hβ hm hL hindep hH] with ω hω
  refine (IsBigO.of_bound 1 ?_).trans hω
  filter_upwards [eventually_ge_atTop L] with N hLN
  have hnonneg_sub := subsetCapacity_nonneg hρ.le
    (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) (sel N ω)
  have hle_opt := subsetCapacity_le_optimalSelectionCapacity ρ_u
    (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) (hsel N hLN ω)
  rw [norm_of_nonneg hnonneg_sub, norm_of_nonneg (hnonneg_sub.trans hle_opt), one_mul]
  exact hle_opt
private lemma continuous_subsetCapacity_of {N K : ℕ} {ρ_u : ℝ} (hρ : 0 ≤ ρ_u) (β : Fin K → ℝ)
    (S : Finset (Fin N)) : Continuous (fun H : Fin N → Fin K → ℂ ↦
      subsetCapacity ρ_u (channelMatrix (of H) β) S) := by
  have hG : Continuous (fun H : Fin N → Fin K → ℂ ↦
      subchannelMatrix (channelMatrix (of H) β) S) := by
    rw [funext fun H ↦ subchannelMatrix_def (channelMatrix (of H) β) S]
    have h1 : Continuous (fun H : Fin N → Fin K → ℂ ↦ channelMatrix (of H) β) := by
      rw [funext fun H ↦ channelMatrix_def (of H) β]
      exact continuous_id.matrix_mul continuous_const
    exact h1.matrix_submatrix (fun i : S ↦ (i : Fin N)) id
  have hmat : Continuous (fun H : Fin N → Fin K → ℂ ↦ (1 : Matrix S S ℂ) +
        (ρ_u : ℂ) • (subchannelMatrix (channelMatrix (of H) β) S *
          (subchannelMatrix (channelMatrix (of H) β) S)ᴴ)) :=
    (continuous_const (y := (1 : Matrix S S ℂ))).add
      ((continuous_const (y := (ρ_u : ℂ))).smul (hG.matrix_mul hG.matrix_conjTranspose))
  have hM := Complex.continuous_re.comp hmat.matrix_det
  have hpos : ∀ H : Fin N → Fin K → ℂ, ((1 : Matrix S S ℂ) +
        (ρ_u : ℂ) • (subchannelMatrix (channelMatrix (of H) β) S *
          (subchannelMatrix (channelMatrix (of H) β) S)ᴴ)).det.re ≠ 0 := fun H ↦
    (lt_of_lt_of_le zero_lt_one (one_le_re_det_one_add_smul_mul_conjTranspose hρ
        (subchannelMatrix (channelMatrix (of H) β) S))).ne'
  rw [funext fun H ↦ subsetCapacity_def ρ_u (channelMatrix (of H) β) S]
  unfold logb; exact (hM.log hpos).div_const _
private lemma integrable_optimalSelectionCapacity [IsProbabilityMeasure P] {K : ℕ}
    {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} (N L : ℕ)
    (hρ : 0 ≤ ρ_u) (hβ : ∀ k, 0 ≤ β k) (hm : ∀ k, 0 < m k)
    (hH_meas : ∀ (n : ℕ) (k : Fin K), AEMeasurable (H n k) P) (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) : Integrable
      (fun ω ↦ optimalSelectionCapacity ρ_u
        (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L) P := by
  by_cases hLN : L ≤ N
  · have hmeas_mat : AEMeasurable (fun ω (i : Fin N) (k : Fin K) ↦ H i k ω) P :=
      aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun k ↦ hH_meas i k
    have hcont_opt : Continuous (fun M : Fin N → Fin K → ℂ ↦
        optimalSelectionCapacity ρ_u (channelMatrix (of M) β) L) := by
      rw [funext fun M ↦ optimalSelectionCapacity_of_le hLN ρ_u (channelMatrix (of M) β)]
      exact Continuous.finset_sup'_apply (candidateSubsets_nonempty hLN)
        fun S _ ↦ continuous_subsetCapacity_of hρ β S
    have hmeas_opt := (hcont_opt.measurable.comp_aemeasurable hmeas_mat).aestronglyMeasurable
    refine (integrable_capacityUpperBound N L hρ hβ hm hH).mono' hmeas_opt (ae_of_all _ fun ω ↦ ?_)
    rw [norm_of_nonneg (optimalSelectionCapacity_nonneg hρ _)]
    exact optimalSelectionCapacity_le_capacityUpperBound hLN hρ _ hβ
  · have hnot : ¬ (candidateSubsets N L).Nonempty := by
      rw [candidateSubsets_def, Finset.powersetCard_nonempty, Finset.card_fin]; exact hLN
    have hzero : (fun ω ↦ optimalSelectionCapacity ρ_u
        (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L) = fun _ ↦ 0 := by
      ext ω; simp [optimalSelectionCapacity_def, hnot]
    rw [hzero]; exact integrable_const 0
/-- Expected double-logarithmic sandwich for the optimal receive antenna selection capacity. -/
theorem eventually_expectation_optimalSelectionCapacity_sandwich_logb_log [IsProbabilityMeasure P]
    {K : ℕ} [NeZero K] {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) {ε : ℝ} (hε : 0 < ε)
    (hH_meas : ∀ (n : ℕ) (k : Fin K), AEMeasurable (H n k) P := by fun_prop) : ∀ᶠ N : ℕ in atTop,
      (1 - ε) * logb 2 (log (N : ℝ)) ≤ ∫ ω, optimalSelectionCapacity ρ_u
          (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L ∂P ∧
      (∫ ω, optimalSelectionCapacity ρ_u (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L ∂P) ≤
          ((K : ℝ) + ε) * logb 2 (log (N : ℝ)) := by
  let k₀ : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  have hc0 : 0 < (L : ℝ) * (ρ_u * β k₀ / m k₀) :=
    mul_pos (Nat.cast_pos.2 hL) (div_pos (mul_pos hρ (hβ k₀)) (hm k₀))
  have hERk0_div : Tendsto (fun N : ℕ ↦
        (∫ ω, userCapacityBound ρ_u (β k₀) (fun i : Fin N ↦ Complex.normSq (H i k₀ ω)) L ∂P) /
          logb 2 (log (N : ℝ))) atTop (𝓝 1) := by
    have hmul := (tendsto_integral_userCapacityBound_div (hm k₀) hρ (hβ k₀)
      (hindep k₀) (hH k₀) hL).mul
      ((tendsto_logb_one_add_mul_div_logb hc0).comp tendsto_log_natCast_atTop)
    rw [mul_one] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    dsimp [Function.comp_def]; exact div_mul_div_cancel₀ (logb_one_add_mul_log_pos hc0 hN).ne'
  have hERu_div : Tendsto (fun N : ℕ ↦
        (∫ ω, capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L ∂P) /
          logb 2 (log (N : ℝ))) atTop (𝓝 (K : ℝ)) := by
    have hmul := (tendsto_expectation_capacityUpperBound_div hρ hβ hm hL hindep hH).mul
      (tendsto_deterministicEquivalent_div_logb_log hρ hβ hm hL)
    rw [one_mul] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have halg : (∑ k : Fin K, logb 2 (1 + ρ_u * β k * ((L : ℝ) / m k) * log (N : ℝ))) =
        ∑ k : Fin K, logb 2 (1 + (L : ℝ) * (ρ_u * β k / m k) * log (N : ℝ)) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 3; ring
    rw [halg]; exact div_mul_div_cancel₀ (sum_deterministicEquivalent_pos hρ hβ hm hL hN).ne'
  filter_upwards [eventually_ge_atTop L,
    tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    hERk0_div.eventually (eventually_gt_nhds (by linarith : 1 - ε < 1)),
    hERu_div.eventually (eventually_lt_nhds (by linarith : (K : ℝ) < (K : ℝ) + ε))]
    with N hLN hlogN_gt1 hlowN hhighN
  have hlogb_pos : 0 < logb 2 (log (N : ℝ)) := div_pos (log_pos hlogN_gt1) (log_pos one_lt_two)
  have hint_opt := integrable_optimalSelectionCapacity N L hρ.le (fun k ↦ (hβ k).le) hm hH_meas hH
  have hint_k0 := (memLp_userCapacityBound (hm k₀) hρ.le (hβ k₀).le (hH k₀) N L).integrable
    one_le_two
  have hint_u := integrable_capacityUpperBound N L hρ.le (fun k ↦ (hβ k).le) hm hH
  have hmono_low : (∫ ω, userCapacityBound ρ_u (β k₀)
      (fun i : Fin N ↦ Complex.normSq (H i k₀ ω)) L ∂P) ≤ ∫ ω, optimalSelectionCapacity ρ_u
        (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L ∂P := by
    refine integral_mono hint_k0 hint_opt fun ω ↦ ?_
    simpa only [userChannelGainSq_of] using singleUserCapacity_le_optimalSelectionCapacity hLN hρ.le
        (of fun (i : Fin N) k ↦ H i k ω) (fun k ↦ (hβ k).le) k₀
  have hmono_high : (∫ ω, optimalSelectionCapacity ρ_u
      (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L ∂P) ≤
      ∫ ω, capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L ∂P :=
    integral_mono hint_opt hint_u fun ω ↦ optimalSelectionCapacity_le_capacityUpperBound hLN hρ.le
        (of fun (i : Fin N) k ↦ H i k ω) (fun k ↦ (hβ k).le)
  exact ⟨((lt_div_iff₀ hlogb_pos).1 hlowN).le.trans hmono_low,
    hmono_high.trans ((div_lt_iff₀ hlogb_pos).1 hhighN).le⟩
/-- Expected scaling law $\mathbb{E}[\mathcal{R}_{\mathrm{o}}^{(K)}] = \mathcal{O}(\log\log N)$. -/
theorem expectation_optimalSelectionCapacity_isBigO_log_log [IsProbabilityMeasure P]
    {K : ℕ} [NeZero K] {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P)
    (hH_meas : ∀ (n : ℕ) (k : Fin K), AEMeasurable (H n k) P := by fun_prop) : (fun N : ℕ ↦
      ∫ ω, optimalSelectionCapacity ρ_u (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L ∂P)
      =O[atTop] (fun N : ℕ ↦ log (log (N : ℝ))) := by
  refine IsBigO.of_bound (((K : ℝ) + 1) / log 2) ?_
  filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_expectation_optimalSelectionCapacity_sandwich_logb_log hρ hβ hm hL hindep hH
      zero_lt_one hH_meas] with N hlogN_gt1 hsand
  have hloglog_pos : 0 < log (log (N : ℝ)) := log_pos hlogN_gt1
  have hnonneg : 0 ≤ ∫ ω, optimalSelectionCapacity ρ_u
      (channelMatrix (of fun (i : Fin N) k ↦ H i k ω) β) L ∂P :=
    integral_nonneg fun ω ↦ optimalSelectionCapacity_nonneg hρ.le _
  rw [norm_of_nonneg hnonneg, norm_of_nonneg hloglog_pos.le]
  have hub := hsand.2
  rw [logb] at hub; linarith [show ((K : ℝ) + 1) * (log (log (N : ℝ)) / log 2) =
    ((K : ℝ) + 1) / log 2 * log (log (N : ℝ)) by ring]
end Papers.arxiv_2208_04252
end
