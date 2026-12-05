module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Process.Stopping

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Concentration Bounds and Renewal Tail Analysis for Unknown Markovian Sources

Concentration inequalities and renewal-process tail bounds for online Age of Incorrect Information
(MAoII) scheduling with an unknown symmetric `N`-state Markovian source over a `Bernoulli(ρ)`
channel (`age_belief.tex`, `arXiv:2210.09681v1`, Section 5 and
Appendices G–I).

## Main declarations

- Hoeffding & estimator tails: `hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero`,
  `adapted_bounded_sum_hoeffding`, `adapted_bernoulli_hoeffding`,
  `adapted_bernoulli_hoeffding_of_hasCondSubgaussianMGF`, `iIndepFun_bounded_sum_hoeffding`,
  `rHat`, `hoeffding_estimator_tail_of_nonneg`, `hoeffding_estimator_tail`,
  `hoeffding_estimator_tail_iIndepFun`
- Good confidence event & counterexample: `goodEstimatorEvent`, `measurableSet_goodEstimatorEvent`,
  `goodEstimatorEvent_compl_measureReal_le`, `goodEstimatorEvent_measureReal_ge`, `prop4Threshold`,
  `bernoulli_slot_count_mean`, `erratum4_prop4_counterexample`
- Binomial & renewal concentration: `bernoulli_sum_lower_tail_hoeffding`,
  `binomial_renewal_count_bound`, `renewalCount`, `activeCount`, `passiveCount`,
  `passiveWaitSinceLast`, `activeCount_ge_of_renewalCount_lt`, `bounded_threshold_renewal_tail`,
  `bounded_threshold_renewal_tail_cond`, `shiftedFiltration`,
  `shifted_stoppingTime_channel_indep`, `bounded_threshold_renewal_tail_stoppingTime`,
  `quadratic_sqrt_threshold_ge`, `exists_time_threshold_linear_log`,
  `exists_renewal_log_threshold`, `bounded_threshold_renewal_tail_log`

## Formalization Notes

- **Erratum 4 (Section 5, Proposition 4, Appendix H)**: In `arXiv:2210.09681v1`, Proposition 4
  models inter-reception slot duration under threshold `0` as failed slots `c_i`
  (mean `(1 - ρ) / ρ`) instead of `c_i + 1` (mean `1 / ρ`), applies bounded Hoeffding bounds to
  unbounded geometric variables at random index `N(t) + 1` (`erratum4_prop4_counterexample` at
  `ρ = 1 / 2`, `t = 1000`, `T = 1000`), and treats `r ↦ n(r)` as Lipschitz. We replace this with
  Binomial and bounded-threshold causal renewal concentration (`binomial_renewal_count_bound`,
  `bounded_threshold_renewal_tail`, `bounded_threshold_renewal_tail_log`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2210_09681

/-! ### 1. Conditional and Adapted Martingale-Difference Hoeffding Bounds -/

section HoeffdingBounds

/-- Conditional Hoeffding lemma for `a.e.` `[a, b]`-bounded variables with zero conditional mean. -/
theorem hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {hm : m ≤ mΩ} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ}
    (hmX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hc : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X ((‖b - a‖₊ / 2) ^ 2) μ where
  integrable_exp_mul _ := by
    rw [condExpKernel_comp_trim hm]; exact integrable_exp_mul_of_mem_Icc hmX hb
  mgf_le := by
    have hX := hmX.aestronglyMeasurable
    have h_ae_mk : X =ᵐ[μ] hX.mk X := hX.ae_eq_mk
    have h_trim_mk : ∀ᵐ ω' ∂(μ.trim hm), X =ᵐ[condExpKernel μ m ω'] hX.mk X :=
      aestronglyMeasurable_trim_condExpKernel hm hX
    have h_mem_mk : ∀ᵐ y ∂(condExpKernel μ m ∘ₘ μ.trim hm), hX.mk X y ∈ Set.Icc a b := by
      rw [condExpKernel_comp_trim hm]; filter_upwards [hb, h_ae_mk] with y hy hyeq; rwa [← hyeq]
    have h_trim_mem :
        ∀ᵐ ω' ∂(μ.trim hm), ∀ᵐ y ∂(condExpKernel μ m ω'), X y ∈ Set.Icc a b := by
      filter_upwards [Measure.ae_ae_of_ae_comp h_mem_mk, h_trim_mk] with ω' h1 h2
      filter_upwards [h1, h2] with y hy1 hy2; rwa [hy2]
    have h_ce_trim : μ[X | m] =ᵐ[μ.trim hm] fun ω' ↦ ∫ y, X y ∂condExpKernel μ m ω' :=
      condExp_ae_eq_trim_integral_condExpKernel hm (Integrable.of_mem_Icc a b hmX hb)
    have h_zero_trim : μ[X | m] =ᵐ[μ.trim hm] (0 : Ω → ℝ) :=
      StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_condExp
        stronglyMeasurable_const hc
    filter_upwards [h_trim_mk, h_trim_mem, h_ce_trim, h_zero_trim] with ω' hmk hmem hce h0
    have hint_eq : (condExpKernel μ m ω')[X] = 0 := by rw [← hce, h0]; rfl
    exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hX.measurable_mk.aemeasurable.congr hmk.symm) hmem hint_eq).mgf_le

private lemma two_sided_tail_le_of_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {ε b : ℝ}
    (h_up : P.real {ω | ε ≤ f ω} ≤ b) (h_down : P.real {ω | ε ≤ -f ω} ≤ b) :
    P.real {ω | ε ≤ |f ω|} ≤ 2 * b :=
  calc P.real {ω | ε ≤ |f ω|}
      ≤ P.real {ω | ε ≤ f ω} + P.real {ω | ε ≤ -f ω} := TauCeti.measureReal_le_abs_le_add
    _ ≤ b + b := add_le_add h_up h_down
    _ = 2 * b := by ring

private lemma hasCondSubgaussianMGF_sum_upper_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k))
    {c : ℝ≥0} (hZ_sg : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (fun ω ↦ Z k ω) c P)
    (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ k ∈ Finset.range m, Z k ω} ≤ Real.exp (-ε ^ 2 / (2 * (m : ℝ) * c)) := by
  let D : ℕ → Ω → ℝ := fun i ω ↦ match i with | 0 => 0 | k + 1 => Z k ω
  have hD_adapt : StronglyAdapted ℱ D := fun i ↦ match i with
    | 0 => stronglyMeasurable_const | k + 1 => hZ_meas k
  let cD : ℕ → ℝ≥0 := fun i ↦ match i with | 0 => 0 | _ + 1 => c
  have h_up := measure_sum_ge_le_of_hasCondSubgaussianMGF hD_adapt HasSubgaussianMGF.fun_zero
    (cY := cD) (m + 1) (fun i _ ↦ by dsimp [D, cD]; exact hZ_sg i) hε
  have hsum_D : ∀ ω, ∑ i ∈ Finset.range (m + 1), D i ω = ∑ k ∈ Finset.range m, Z k ω :=
    fun ω ↦ by rw [Finset.sum_range_succ']; simp [D]
  have hsum_c : ((∑ i ∈ Finset.range (m + 1), cD i : ℝ≥0) : ℝ) = (m : ℝ) * c := by
    rw [Finset.sum_range_succ']; simp [cD]
  simp_rw [hsum_D] at h_up; rw [hsum_c, ← mul_assoc] at h_up; exact h_up

private lemma interval_subgaussian_exponent {a b : ℝ} (hab : a ≤ b) (m : ℕ) (ε : ℝ) :
    -ε ^ 2 / (2 * (m : ℝ) * (((‖b - a‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) =
      -2 * ε ^ 2 / (m * (b - a) ^ 2) := by
  have hba : (‖b - a‖₊ : ℝ) = b - a := by rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  have hden : 2 * (m : ℝ) * (((‖b - a‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) = m * (b - a) ^ 2 / 2 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hba]; ring
  rw [hden, div_div_eq_mul_div]; ring

private lemma adapted_bounded_sum_upper_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {S : ℕ → Ω → ℝ} (hS_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (S k))
    {a b q : ℝ} (hab : a ≤ b) (hS_mem : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc a b)
    (hS_mean : ∀ k, P[S k | ℱ k] =ᵐ[P] fun _ ↦ q) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ k ∈ Finset.range m, (S k ω - q)} ≤
      Real.exp (-2 * ε ^ 2 / (m * (b - a) ^ 2)) := by
  let c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have h_sg : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (fun ω ↦ S k ω - q) c₀ P := fun k ↦ by
    have hm_sub : AEMeasurable (fun ω ↦ S k ω - q) P :=
      ((hS_meas k).mono (ℱ.le (k + 1))).measurable.sub measurable_const |>.aemeasurable
    have h_mem_sub : ∀ᵐ ω ∂P, S k ω - q ∈ Set.Icc (a - q) (b - q) := by
      filter_upwards [hS_mem k] with ω hω
      exact ⟨sub_le_sub_right hω.1 q, sub_le_sub_right hω.2 q⟩
    have hS_int : Integrable (S k) P := Integrable.of_mem_Icc a b
      ((hS_meas k).mono (ℱ.le (k + 1))).measurable.aemeasurable (hS_mem k)
    have h_ce_sub : P[fun ω ↦ S k ω - q | ℱ k] =ᵐ[P] 0 := by
      change P[S k - fun _ ↦ q | ℱ k] =ᵐ[P] 0
      filter_upwards [condExp_sub hS_int (integrable_const q) (ℱ k), hS_mean k] with ω h1 hS
      have h2ω : P[fun _ : Ω ↦ q | ℱ k] ω = q := congrFun (condExp_const (ℱ.le k) q) ω
      simp only [Pi.zero_apply, Pi.sub_apply] at h1 hS ⊢; linarith
    have hc_eq : (‖(b - q) - (a - q)‖₊ / 2) ^ 2 = c₀ := by simp [c₀]
    rw [← hc_eq]
    exact hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero hm_sub h_mem_sub h_ce_sub
  exact (hasCondSubgaussianMGF_sum_upper_tail ℱ
    (fun k ↦ (hS_meas k).sub stronglyMeasurable_const) h_sg m hε).trans_eq
    (congrArg Real.exp (interval_subgaussian_exponent hab m ε))

/-- Two-sided Azuma–Hoeffding inequality for adapted bounded increments. -/
theorem adapted_bounded_sum_hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {S : ℕ → Ω → ℝ}
    (hS_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (S k)) {a b q : ℝ} (hab : a ≤ b)
    (hS_mem : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc a b)
    (hS_mean : ∀ k, P[S k | ℱ k] =ᵐ[P] fun _ ↦ q) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ k ∈ Finset.range m, (S k ω - q)|} ≤
      2 * Real.exp (-2 * ε ^ 2 / (m * (b - a) ^ 2)) := by
  refine two_sided_tail_le_of_tails
    (adapted_bounded_sum_upper_tail ℱ hS_meas hab hS_mem hS_mean m hε) ?_
  have hS'_mem : ∀ k, ∀ᵐ ω ∂P, -S k ω ∈ Set.Icc (-b) (-a) := fun k ↦ by
    filter_upwards [hS_mem k] with ω hω; exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have hS'_mean : ∀ k, P[fun ω ↦ -S k ω | ℱ k] =ᵐ[P] fun _ ↦ -q := fun k ↦
    (condExp_neg (S k) (ℱ k)).trans ((hS_mean k).mono fun ω hω ↦ by simp [hω])
  have h_up' := adapted_bounded_sum_upper_tail ℱ (fun k ↦ (hS_meas k).neg)
    (neg_le_neg hab) hS'_mem hS'_mean m hε
  have hset : {ω | ε ≤ -∑ k ∈ Finset.range m, (S k ω - q)} =
      {ω | ε ≤ ∑ k ∈ Finset.range m, (-S k ω - -q)} := Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq]
    rw [show ∑ k ∈ Finset.range m, (-S k ω - -q) = -∑ k ∈ Finset.range m, (S k ω - q) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [hset]; convert h_up' using 3; ring

/-- Adapted Bernoulli / `[0, 1]` martingale-difference Hoeffding inequality. -/
theorem adapted_bernoulli_hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {Y : ℕ → Ω → ℝ}
    (hY_adapt : StronglyAdapted ℱ Y) (hY_mem : ∀ k, ∀ᵐ ω ∂P, Y (k + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    {q : ℝ} (hY_mean : ∀ k, P[Y (k + 1) | ℱ k] =ᵐ[P] fun _ ↦ q) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ k ∈ Finset.range m, (Y (k + 1) ω - q)|} ≤
      2 * Real.exp (-2 * ε ^ 2 / m) := by
  simpa using adapted_bounded_sum_hoeffding ℱ (fun k ↦ hY_adapt (k + 1)) zero_le_one
    hY_mem hY_mean m hε

/-- Martingale-difference Hoeffding inequality from conditional sub-Gaussian hypotheses. -/
theorem adapted_bernoulli_hoeffding_of_hasCondSubgaussianMGF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {Y : ℕ → Ω → ℝ} (hY_adapt : StronglyAdapted ℱ Y) {q : ℝ}
    (h_subG : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (fun ω ↦ Y (k + 1) ω - q) (1 / 4) P)
    (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ k ∈ Finset.range m, (Y (k + 1) ω - q)|} ≤
      2 * Real.exp (-2 * ε ^ 2 / m) := by
  have hq : ∀ k, StronglyMeasurable[ℱ (k + 1)] (fun _ : Ω ↦ q) := fun _ ↦ stronglyMeasurable_const
  have h_up := hasCondSubgaussianMGF_sum_upper_tail ℱ
    (fun k ↦ (hY_adapt (k + 1)).sub (hq k)) h_subG m hε
  have h_down := hasCondSubgaussianMGF_sum_upper_tail ℱ
    (Z := fun k ω ↦ -(Y (k + 1) ω - q)) (fun k ↦ ((hY_adapt (k + 1)).sub (hq k)).neg)
    (fun k ↦ Kernel.HasSubgaussianMGF.neg (h_subG k)) m hε
  have hset_down : {ω | ε ≤ ∑ k ∈ Finset.range m, -(Y (k + 1) ω - q)} =
      {ω | ε ≤ -∑ k ∈ Finset.range m, (Y (k + 1) ω - q)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib]
  rw [hset_down] at h_down
  have h_exp : Real.exp (-ε ^ 2 / (2 * (m : ℝ) * ((1 / 4 : ℝ≥0) : ℝ))) =
      Real.exp (-2 * ε ^ 2 / m) := by congr 1; norm_num; ring
  rw [h_exp] at h_up h_down; exact two_sided_tail_le_of_tails h_up h_down

/-- Two-sided Hoeffding inequality for mutually independent bounded random variables. -/
theorem iIndepFun_bounded_sum_hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} (hS_indep : iIndepFun S P)
    (hS_meas : ∀ k, Measurable (S k)) {a b q : ℝ} (hab : a ≤ b)
    (hS_mem : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc a b)
    (hS_mean : ∀ k, P[S k] = q) (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ k ∈ Finset.range m, (S k ω - q)|} ≤
      2 * Real.exp (-2 * ε ^ 2 / (m * (b - a) ^ 2)) := by
  let c₀ : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have h_subG : ∀ k, HasSubgaussianMGF (fun ω ↦ S k ω - q) c₀ P := fun k ↦ by
    have h_int_eq : P[fun ω ↦ S k ω - q] = 0 := by
      rw [integral_sub (Integrable.of_mem_Icc a b (hS_meas k).aemeasurable (hS_mem k))
        (integrable_const q), hS_mean k, integral_const, probReal_univ, smul_eq_mul, one_mul,
        sub_self]
    have h_mem' : ∀ᵐ ω ∂P, S k ω - q ∈ Set.Icc (a - q) (b - q) := by
      filter_upwards [hS_mem k] with ω hω
      exact ⟨sub_le_sub_right hω.1 q, sub_le_sub_right hω.2 q⟩
    have hc_eq : (‖(b - q) - (a - q)‖₊ / 2) ^ 2 = c₀ := by simp [c₀]
    rw [← hc_eq]; exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((hS_meas k).sub measurable_const).aemeasurable h_mem' h_int_eq
  have h_indep_pos : iIndepFun (fun k ω ↦ S k ω - q) P :=
    hS_indep.comp (fun _ x ↦ x - q) (fun _ ↦ measurable_id.sub measurable_const)
  have h_up := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun h_indep_pos (n := m)
    (fun k _ ↦ h_subG k) hε
  have h_down := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    (h_indep_pos.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)) (n := m)
    (fun k _ ↦ (h_subG k).neg) hε
  have hset_down : {ω | ε ≤ ∑ k ∈ Finset.range m, ((fun x ↦ -x) ∘ fun ω ↦ S k ω - q) ω} =
      {ω | ε ≤ -∑ k ∈ Finset.range m, (S k ω - q)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, Finset.sum_neg_distrib]
  rw [hset_down] at h_down
  have h_exp : Real.exp (-ε ^ 2 / (2 * (m : ℝ) * c₀)) =
      Real.exp (-2 * ε ^ 2 / (m * (b - a) ^ 2)) :=
    congrArg Real.exp (interval_subgaussian_exponent hab m ε)
  rw [h_exp] at h_up h_down; exact two_sided_tail_le_of_tails h_up h_down

/-- Empirical estimator `rHat N S m ω = (∑ k ∈ range m, S k ω) / ((N - 1) * m)` for `rStar`. -/
def rHat {Ω : Type*} (N : ℕ) (S : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range m, S k ω) / ((N - 1 : ℝ) * m)

/-- Definitional unfolding of `rHat`. -/
@[simp, grind =]
theorem rHat_def {Ω : Type*} (N : ℕ) (S : ℕ → Ω → ℝ) (m : ℕ) :
    rHat N S m = fun ω ↦ (∑ k ∈ Finset.range m, S k ω) / ((N - 1 : ℝ) * m) := rfl

/-- Pointwise evaluation of `rHat`. -/
@[simp, grind =]
theorem rHat_apply {Ω : Type*} (N : ℕ) (S : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    rHat N S m ω = (∑ k ∈ Finset.range m, S k ω) / ((N - 1 : ℝ) * m) := rfl

private lemma div_sqrt_le_abs_rHat_sub_iff {Ω : Type*} (N : ℕ) (S : ℕ → Ω → ℝ) (m : ℕ)
    (rStar ε : ℝ) (hN : 2 ≤ N) (hm : 1 ≤ m) (ω : Ω) :
    ε / Real.sqrt m ≤ |rHat N S m ω - rStar| ↔
      (N - 1 : ℝ) * ε * Real.sqrt m ≤ |∑ k ∈ Finset.range m, (S k ω - (N - 1 : ℝ) * rStar)| := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden_pos : (0 : ℝ) < ((N - 1 : ℝ) * m) := mul_pos hN1 hm_pos
  have hsub : rHat N S m ω - rStar =
      (∑ k ∈ Finset.range m, (S k ω - (N - 1 : ℝ) * rStar)) / ((N - 1 : ℝ) * m) := by
    rw [rHat_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [hsub, abs_div, abs_of_pos hden_pos, le_div_iff₀ hden_pos]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  rw [show (ε / Real.sqrt m) * ((N - 1 : ℝ) * m) = (N - 1 : ℝ) * ε * Real.sqrt m by
    calc (ε / Real.sqrt m) * ((N - 1 : ℝ) * m)
        = (ε / Real.sqrt m) * ((N - 1 : ℝ) * (Real.sqrt m * Real.sqrt m)) := by
            rw [Real.mul_self_sqrt hm_pos.le]
      _ = (N - 1 : ℝ) * ε * Real.sqrt m := by field_simp]

private lemma rHat_exponent_simplify (N m : ℕ) (ε : ℝ) (hm : 1 ≤ m) :
    -2 * ((N - 1 : ℝ) * ε * Real.sqrt m) ^ 2 / ((m : ℝ) * (1 - 0 : ℝ) ^ 2) =
      -2 * (N - 1 : ℝ) ^ 2 * ε ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc -2 * ((N - 1 : ℝ) * ε * Real.sqrt m) ^ 2 / ((m : ℝ) * (1 - 0 : ℝ) ^ 2)
      = -2 * (N - 1 : ℝ) ^ 2 * ε ^ 2 * ((Real.sqrt m) ^ 2 / m) := by ring
    _ = -2 * (N - 1 : ℝ) ^ 2 * ε ^ 2 := by
        rw [Real.sq_sqrt hm_pos.le, div_self hm_pos.ne', mul_one]

/-- Adapted Hoeffding concentration inequality (weak tail `≤`) for `rHat` with `0 ≤ ε`. -/
theorem hoeffding_estimator_tail_of_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {N : ℕ} (hN : 2 ≤ N) {S : ℕ → Ω → ℝ} (hS_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (S k))
    (hS_mem : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc (0 : ℝ) 1)
    {rStar : ℝ} (hS_mean : ∀ k, P[S k | ℱ k] =ᵐ[P] fun _ ↦ (N - 1 : ℝ) * rStar)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε / Real.sqrt m ≤ |rHat N S m ω - rStar|} ≤
      2 * Real.exp (-2 * (N - 1 : ℝ) ^ 2 * ε ^ 2) := by
  have hδ : 0 ≤ (N - 1 : ℝ) * ε * Real.sqrt m := by
    have : (0 : ℝ) ≤ (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
    positivity
  rw [show {ω | ε / Real.sqrt m ≤ |rHat N S m ω - rStar|} =
      {ω | (N - 1 : ℝ) * ε * Real.sqrt m ≤
        |∑ k ∈ Finset.range m, (S k ω - (N - 1 : ℝ) * rStar)|} from
    Set.ext fun ω ↦ div_sqrt_le_abs_rHat_sub_iff N S m rStar ε hN hm ω]
  exact (adapted_bounded_sum_hoeffding ℱ hS_meas zero_le_one hS_mem hS_mean m hδ).trans_eq
    (by rw [rHat_exponent_simplify N m ε hm])

/-- Adapted Hoeffding concentration inequality (strict tail `<`) for `rHat`. -/
theorem hoeffding_estimator_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {N : ℕ} (hN : 2 ≤ N)
    {S : ℕ → Ω → ℝ} (hS_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (S k))
    (hS_mem : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc (0 : ℝ) 1)
    {rStar : ℝ} (hS_mean : ∀ k, P[S k | ℱ k] =ᵐ[P] fun _ ↦ (N - 1 : ℝ) * rStar)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε / Real.sqrt m < |rHat N S m ω - rStar|} ≤
      2 * Real.exp (-2 * (N - 1 : ℝ) ^ 2 * ε ^ 2) :=
  (measureReal_mono (s₁ := {ω | ε / Real.sqrt m < |rHat N S m ω - rStar|})
    (s₂ := {ω | ε / Real.sqrt m ≤ |rHat N S m ω - rStar|})
    fun x (h : ε / Real.sqrt m < |rHat N S m x - rStar|) ↦ le_of_lt h).trans
    (hoeffding_estimator_tail_of_nonneg ℱ hN hS_meas hS_mem hS_mean hm hε.le)

/-- Independent-sample Hoeffding concentration inequality for `rHat`. -/
theorem hoeffding_estimator_tail_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 2 ≤ N) {S : ℕ → Ω → ℝ} (hS_indep : iIndepFun S P)
    (hS_meas : ∀ k, Measurable (S k)) (hS_mem : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc (0 : ℝ) 1)
    {rStar : ℝ} (hS_mean : ∀ k, P[S k] = (N - 1 : ℝ) * rStar)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε / Real.sqrt m < |rHat N S m ω - rStar|} ≤
      2 * Real.exp (-2 * (N - 1 : ℝ) ^ 2 * ε ^ 2) := by
  have hδ : 0 ≤ (N - 1 : ℝ) * ε * Real.sqrt m := by
    have : (0 : ℝ) ≤ (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; linarith
    positivity
  have hsub : {ω | ε / Real.sqrt m < |rHat N S m ω - rStar|} ⊆
      {ω | (N - 1 : ℝ) * ε * Real.sqrt m ≤
        |∑ k ∈ Finset.range m, (S k ω - (N - 1 : ℝ) * rStar)|} :=
    fun ω hω ↦ (div_sqrt_le_abs_rHat_sub_iff N S m rStar ε hN hm ω).1 (le_of_lt hω)
  exact (measureReal_mono hsub).trans
    ((iIndepFun_bounded_sum_hoeffding hS_indep hS_meas zero_le_one hS_mem hS_mean m hδ).trans_eq
      (by rw [rHat_exponent_simplify N m ε hm]))

end HoeffdingBounds

/-! ### 2. Uniform Good Estimator Event -/

section GoodEvent

/-- Uniform confidence event `∀ m ∈ Icc 1 T, |rHat N S m ω - rStar| ≤ √(log T / m)`. -/
def goodEstimatorEvent {Ω : Type*} (N : ℕ) (S : ℕ → Ω → ℝ) (rStar : ℝ) (T : ℕ) : Set Ω :=
  ⋂ m ∈ Finset.Icc 1 T, {ω | |rHat N S m ω - rStar| ≤ Real.sqrt (Real.log T / m)}

/-- Definitional unfolding of `goodEstimatorEvent`. -/
@[simp, grind =]
theorem goodEstimatorEvent_def {Ω : Type*} (N : ℕ) (S : ℕ → Ω → ℝ) (rStar : ℝ) (T : ℕ) :
    goodEstimatorEvent N S rStar T =
      ⋂ m ∈ Finset.Icc 1 T, {ω | |rHat N S m ω - rStar| ≤ Real.sqrt (Real.log T / m)} := rfl

/-- Membership characterization of `goodEstimatorEvent`. -/
@[grind =]
theorem mem_goodEstimatorEvent_iff {Ω : Type*} (N : ℕ) (S : ℕ → Ω → ℝ) (rStar : ℝ) (T : ℕ)
    (ω : Ω) :
    ω ∈ goodEstimatorEvent N S rStar T ↔
      ∀ m ∈ Finset.Icc 1 T, |rHat N S m ω - rStar| ≤ Real.sqrt (Real.log T / m) := by
  simp [goodEstimatorEvent_def]

/-- Measurability of `goodEstimatorEvent N S rStar T`. -/
theorem measurableSet_goodEstimatorEvent {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {S : ℕ → Ω → ℝ} (hS : ∀ k, Measurable (S k)) (rStar : ℝ) (T : ℕ) :
    MeasurableSet (goodEstimatorEvent N S rStar T) := by
  rw [goodEstimatorEvent_def]
  refine Finset.measurableSet_biInter (Finset.Icc 1 T) fun m _ ↦ ?_
  have hrHat : Measurable (rHat N S m) :=
    (Finset.measurable_fun_sum (Finset.range m) fun k _ ↦ hS k).div_const _
  exact measurableSet_le (continuous_abs.measurable.comp (hrHat.sub measurable_const))
    measurable_const

private lemma exp_neg_two_mul_log {T : ℕ} (hT : 0 < T) :
    Real.exp (-2 * Real.log T) = 1 / (T : ℝ) ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h2 : -2 * Real.log T = -((2 : ℕ) * Real.log T) := by ring
  rw [h2, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hT_pos, one_div]

/-- Upper bound `2 / T` on `P.real (goodEstimatorEvent N S rStar T)ᶜ` for `2 ≤ N` and `1 ≤ T`. -/
theorem goodEstimatorEvent_compl_measureReal_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {N : ℕ} (hN : 2 ≤ N) {S : ℕ → Ω → ℝ} (hS_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (S k))
    (hS_mem : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc (0 : ℝ) 1)
    {rStar : ℝ} (hS_mean : ∀ k, P[S k | ℱ k] =ᵐ[P] fun _ ↦ (N - 1 : ℝ) * rStar)
    {T : ℕ} (hT : 1 ≤ T) :
    P.real (goodEstimatorEvent N S rStar T)ᶜ ≤ 2 / (T : ℝ) := by
  rcases eq_or_lt_of_le hT with rfl | hT_gt
  · exact measureReal_le_one.trans (by norm_num)
  have hlog_pos : 0 < Real.log T := Real.log_pos (Nat.one_lt_cast.mpr hT_gt)
  have h_compl : (goodEstimatorEvent N S rStar T)ᶜ = ⋃ m ∈ Finset.Icc 1 T,
        {ω | Real.sqrt (Real.log T) / Real.sqrt m < |rHat N S m ω - rStar|} := by
    rw [goodEstimatorEvent_def, Set.compl_iInter₂]
    refine Set.iUnion₂_congr fun m _ ↦ Set.ext fun ω ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Real.sqrt_div hlog_pos.le (m : ℝ)]
  rw [h_compl]; refine (measureReal_biUnion_finset_le (μ := P) (Finset.Icc 1 T) _).trans ?_
  have h_term : ∀ m ∈ Finset.Icc 1 T,
      P.real {ω | Real.sqrt (Real.log T) / Real.sqrt m < |rHat N S m ω - rStar|} ≤
        2 / (T : ℝ) ^ 2 := fun m hm ↦ by
    refine (hoeffding_estimator_tail ℱ hN hS_meas hS_mem hS_mean (Finset.mem_Icc.mp hm).1
      (Real.sqrt_pos.mpr hlog_pos)).trans ?_
    rw [Real.sq_sqrt hlog_pos.le]
    have hN1_sq : (1 : ℝ) ≤ (N - 1 : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; nlinarith
    calc 2 * Real.exp (-2 * (N - 1 : ℝ) ^ 2 * Real.log T)
        ≤ 2 * Real.exp (-2 * Real.log T) := by gcongr; nlinarith
      _ = 2 / (T : ℝ) ^ 2 := by rw [exp_neg_two_mul_log hT]; ring
  calc ∑ m ∈ Finset.Icc 1 T,
        P.real {ω | Real.sqrt (Real.log T) / Real.sqrt m < |rHat N S m ω - rStar|}
      ≤ ∑ _m ∈ Finset.Icc 1 T, (2 / (T : ℝ) ^ 2) := Finset.sum_le_sum h_term
    _ = (T : ℝ) * (2 / (T : ℝ) ^ 2) := by
        have hcard : (Finset.Icc 1 T).card = T := by rw [Nat.card_Icc]; omega
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = 2 / (T : ℝ) := by field_simp

/-- Lower bound `1 - 2 / T` on `P.real (goodEstimatorEvent N S rStar T)` for `2 ≤ N` and `1 ≤ T`. -/
theorem goodEstimatorEvent_measureReal_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {N : ℕ} (hN : 2 ≤ N) {S : ℕ → Ω → ℝ} (hS_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (S k))
    (hS_mem : ∀ k, ∀ᵐ ω ∂P, S k ω ∈ Set.Icc (0 : ℝ) 1)
    {rStar : ℝ} (hS_mean : ∀ k, P[S k | ℱ k] =ᵐ[P] fun _ ↦ (N - 1 : ℝ) * rStar)
    {T : ℕ} (hT : 1 ≤ T) :
    1 - 2 / (T : ℝ) ≤ P.real (goodEstimatorEvent N S rStar T) := by
  have hmeas : MeasurableSet (goodEstimatorEvent N S rStar T) :=
    measurableSet_goodEstimatorEvent (fun k ↦ ((hS_meas k).mono (ℱ.le (k + 1))).measurable) rStar T
  have hcompl := goodEstimatorEvent_compl_measureReal_le ℱ hN hS_meas hS_mem hS_mean hT
  rw [measureReal_compl hmeas, probReal_univ] at hcompl; linarith

end GoodEvent

/-! ### 3. Counterexample to the Geometric Slot-Count Lower Tail Bound -/

section Erratum4Counterexample

/-- Threshold formula `(1 / c ^ 2) * (√(t * c) * (√(t * c) - √(log T)) - 1)`. -/
def prop4Threshold (c : ℝ) (t T : ℕ) : ℝ :=
  (1 / c ^ 2) * (Real.sqrt (t * c) * (Real.sqrt (t * c) - Real.sqrt (Real.log T)) - 1)

/-- Definitional unfolding of `prop4Threshold`. -/
@[simp, grind =]
theorem prop4Threshold_def (c : ℝ) (t T : ℕ) :
    prop4Threshold c t T =
      (1 / c ^ 2) * (Real.sqrt (t * c) * (Real.sqrt (t * c) - Real.sqrt (Real.log T)) - 1) := rfl

/-- Under threshold `0`, the expected reception count across `t` `Bernoulli(ρ)` slots is `t * ρ`. -/
theorem bernoulli_slot_count_mean {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) {c : ℕ → Ω → Bool}
    (hc_meas : ∀ s, Measurable (c s))
    (hc_law : ∀ s, HasLaw (c s) (bernoulliMeasure true false ⟨ρ, hρ⟩) P) (t : ℕ) :
    P[fun ω ↦ ∑ s ∈ Finset.range t, (if c s ω then (1 : ℝ) else 0)] = t * ρ := by
  have hint : ∀ s ∈ Finset.range t, Integrable (fun ω ↦ if c s ω then (1 : ℝ) else 0) P :=
    fun s _ ↦ Integrable.of_bound ((Measurable.ite (hc_meas s (measurableSet_singleton true))
      measurable_const measurable_const).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ by split_ifs <;> simp)
  rw [integral_finsetSum _ hint]
  have hterm : ∀ s ∈ Finset.range t, P[fun ω ↦ if c s ω then (1 : ℝ) else 0] = ρ := fun s _ ↦ by
    have hcomp : (fun ω ↦ if c s ω then (1 : ℝ) else 0) =
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ c s := rfl
    rw [hcomp, (hc_law s).integral_comp .of_discrete, integral_bernoulliMeasure]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Explicit counterexample refuting the geometric slot-count lower bound at `ρ = 1 / 2`,
`c = (1 - ρ) / ρ = 1`, `t = 1000`, and `T = 1000` on `Fin 1000 → Bool`. -/
theorem erratum4_prop4_counterexample :
    let ρ : ℝ := 1 / 2
    let c : ℝ := (1 - ρ) / ρ
    let t : ℕ := 1000
    let T : ℕ := 1000
    let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let P : Measure (Fin 1000 → Bool) := Measure.pi (fun _ ↦ μ₀)
    c = 1 ∧ 900 < prop4Threshold c t T ∧
      P[fun ω ↦ ∑ s : Fin 1000, (if ω s then (1 : ℝ) else (0 : ℝ))] = (500 : ℝ) ∧
      P.real {ω | (900 : ℝ) < ∑ s : Fin 1000, (if ω s then (1 : ℝ) else (0 : ℝ))} <
        2 / (T : ℝ) ^ 2 ∧
      P.real {ω | prop4Threshold c t T < ∑ s : Fin 1000, (if ω s then (1 : ℝ) else (0 : ℝ))} <
        1 - 2 / (T : ℝ) ^ 2 := by
  intro ρ c t T μ₀ P
  have hc_eq : c = 1 := by norm_num [c, ρ]
  have hlog_lt : Real.log 1000 < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp7 : Real.exp 1 ^ 7 = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow_exp : (2.7182818283 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    have hpow_gt : (1000 : ℝ) < (2.7182818283 : ℝ) ^ 7 := by norm_num
    linarith only [hexp7, hpow_exp, hpow_gt]
  have hthresh_gt : 900 < prop4Threshold c t T := by
    rw [hc_eq, prop4Threshold_def]
    have hsqrt_sq : Real.sqrt 1000 * Real.sqrt 1000 = 1000 := Real.mul_self_sqrt (by norm_num)
    have hprod_eq : Real.sqrt 1000 * Real.sqrt (Real.log 1000) = Real.sqrt (1000 * Real.log 1000) :=
      (Real.sqrt_mul (by norm_num) _).symm
    have hsqrt_lt : Real.sqrt (1000 * Real.log 1000) < 99 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith only [hlog_lt]
    have hval : (1 / (1 : ℝ) ^ 2) *
        (Real.sqrt ((1000 : ℕ) * (1 : ℝ)) *
          (Real.sqrt ((1000 : ℕ) * (1 : ℝ)) - Real.sqrt (Real.log (1000 : ℕ))) - 1) =
        999 - Real.sqrt (1000 * Real.log 1000) := by
      norm_num; nlinarith only [hsqrt_sq, hprod_eq]
    rw [hval]; linarith only [hsqrt_lt]
  let X : Fin 1000 → (Fin 1000 → Bool) → ℝ := fun s ω ↦ if ω s then (1 : ℝ) else 0
  have hX_meas : ∀ s, Measurable (X s) := fun s ↦
    (.of_discrete : Measurable fun b : Bool ↦ if b then (1 : ℝ) else 0).comp (measurable_pi_apply s)
  have hX_eval_law : ∀ s, HasLaw (X s) (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩) P := by
    intro s
    have heval := measurePreserving_eval (fun _ : Fin 1000 ↦ μ₀) s
    have hmap := map_bernoulliMeasure' (X := Bool) (Y := ℝ) true false
      (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) .of_discrete ⟨1 / 2, by norm_num⟩
    refine ⟨(hX_meas s).aemeasurable, ?_⟩
    have hcomp : X s = (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun ω ↦ ω s) := rfl
    have hev : Measurable (fun ω : Fin 1000 → Bool ↦ ω s) := measurable_pi_apply s
    rw [hcomp, ← Measure.map_map .of_discrete hev, heval.map_eq, hmap]; simp
  have hmean_s : ∀ s, P[X s] = 1 / 2 := fun s ↦ by
    rw [(hX_eval_law s).integral_eq, integral_bernoulliMeasure]; norm_num
  have hint_s : ∀ s, Integrable (X s) P := fun s ↦
    Integrable.of_bound (hX_meas s).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [X]; split_ifs <;> simp)
  have hmean_sum : P[fun ω ↦ ∑ s : Fin 1000, X s ω] = (500 : ℝ) := by
    rw [integral_finsetSum _ (fun s _ ↦ hint_s s)]
    simp_rw [hmean_s]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hX_indep : iIndepFun (fun s ω ↦ X s ω - 1 / 2) P :=
    iIndepFun_pi (X := fun _ (b : Bool) ↦ (if b then (1 : ℝ) else 0) - 1 / 2)
      (fun _ ↦ .of_discrete)
  have h_subG : ∀ s : Fin 1000, HasSubgaussianMGF (fun ω ↦ X s ω - 1 / 2) (1 / 4) P := fun s ↦ by
    have h_mem : ∀ᵐ ω ∂P, X s ω - 1 / 2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      Eventually.of_forall fun ω ↦ by dsimp [X]; split_ifs <;> constructor <;> norm_num
    have h_int0 : P[fun ω ↦ X s ω - 1 / 2] = 0 := by
      rw [integral_sub (hint_s s) (integrable_const _), hmean_s s, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    have hc : (‖(1 / 2 : ℝ) - (-1 / 2)‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by ext; norm_num
    rw [← hc]; exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((hX_meas s).sub measurable_const).aemeasurable h_mem h_int0
  have h_hoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep
    (c := fun _ ↦ (1 / 4 : ℝ≥0)) (s := Finset.univ) (fun s _ ↦ h_subG s)
    (ε := (400 : ℝ)) (by norm_num)
  have hsub900 : {ω | (900 : ℝ) < ∑ s : Fin 1000, X s ω} ⊆
      {ω | (400 : ℝ) ≤ ∑ s : Fin 1000, (X s ω - 1 / 2)} := by
    intro ω (hω : (900 : ℝ) < ∑ s : Fin 1000, X s ω)
    change (400 : ℝ) ≤ ∑ s : Fin 1000, (X s ω - 1 / 2)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linarith only [hω]
  have hexp320 :
      Real.exp (-(400 : ℝ) ^ 2 / (2 * ((∑ _s : Fin 1000, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ))) <
        2 / (T : ℝ) ^ 2 := by
    have harg :
        -(400 : ℝ) ^ 2 / (2 * ((∑ _s : Fin 1000, (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) = -320 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    rw [harg, Real.exp_neg]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have h1 := Real.add_one_le_exp (1 : ℝ); linarith only [h1]
    have hexp320_ge : (2 : ℝ) ^ 320 ≤ Real.exp 320 := by
      have h320 : Real.exp 1 ^ 320 = Real.exp 320 := by rw [← Real.exp_nat_mul]; norm_num
      rw [← h320]; exact pow_le_pow_left₀ (by norm_num) hexp1 320
    have h2_320 : (1000 : ℝ) ^ 2 / 2 < (2 : ℝ) ^ 320 :=
      calc (1000 : ℝ) ^ 2 / 2 < (2 : ℝ) ^ 20 := by norm_num
        _ ≤ (2 : ℝ) ^ 320 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hlt : (1000 : ℝ) ^ 2 / 2 < Real.exp 320 := lt_of_lt_of_le h2_320 hexp320_ge
    rw [inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 320) (by norm_num)]
    change 1 * (T : ℝ) ^ 2 < 2 * Real.exp 320
    have hT_eq : (T : ℝ) ^ 2 = 2 * ((1000 : ℝ) ^ 2 / 2) := by norm_num [T]
    rw [hT_eq]; linarith only [hlt]
  have h_prob900 : P.real {ω | (900 : ℝ) < ∑ s : Fin 1000, X s ω} < 2 / (T : ℝ) ^ 2 :=
    lt_of_le_of_lt ((measureReal_mono hsub900).trans h_hoeff) hexp320
  have h_prob_thresh :
      P.real {ω | prop4Threshold c t T < ∑ s : Fin 1000, X s ω} < 1 - 2 / (T : ℝ) ^ 2 := by
    have hsub_t : {ω | prop4Threshold c t T < ∑ s : Fin 1000, X s ω} ⊆
        {ω | (900 : ℝ) < ∑ s : Fin 1000, X s ω} := fun _ h ↦ lt_trans hthresh_gt h
    have h1 := lt_of_le_of_lt (measureReal_mono hsub_t) h_prob900
    have h2 : 2 / (T : ℝ) ^ 2 < 1 - 2 / (T : ℝ) ^ 2 := by norm_num [T]
    linarith only [h1, h2]
  exact ⟨hc_eq, hthresh_gt, hmean_sum, h_prob900, h_prob_thresh⟩

end Erratum4Counterexample

/-! ### 4. Repaired Binomial and Bounded-Threshold Renewal Concentration -/

section RenewalConcentration

/-- Lower-tail Hoeffding inequality for independent `Bernoulli(ρ)` indicators `B`. -/
theorem bernoulli_sum_lower_tail_hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℝ} (hB_indep : iIndepFun B P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hB_law : ∀ s, HasLaw (B s) (bernoulliMeasure (1 : ℝ) 0 ⟨ρ, ⟨hρ0.le, hρ1⟩⟩) P)
    {t : ℕ} (ht : 1 ≤ t) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | ∑ s ∈ Finset.range t, B s ω ≤ t * ρ - δ} ≤ Real.exp (-2 * δ ^ 2 / t) := by
  let Y : ℕ → Ω → ℝ := fun s ω ↦ ρ - B s ω
  have hY_indep : iIndepFun Y P :=
    hB_indep.comp₀ (fun _ x ↦ ρ - x) (fun s ↦ (hB_law s).aemeasurable)
      (fun _ ↦ (measurable_const.sub measurable_id).aemeasurable)
  have h_subG : ∀ s, HasSubgaussianMGF (Y s) (1 / 4) P := fun s ↦ by
    have h_aem : AEMeasurable (Y s) P :=
      (measurable_const.sub measurable_id).aemeasurable.comp_aemeasurable (hB_law s).aemeasurable
    have h_mem_B : ∀ᵐ ω ∂P, B s ω ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff, show {ω | ¬ (B s ω ∈ Set.Icc (0 : ℝ) 1)} = B s ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
        ← Measure.map_apply_of_aemeasurable (hB_law s).aemeasurable measurableSet_Icc.compl,
        (hB_law s).map_eq, bernoulliMeasure_apply _ measurableSet_Icc.compl]; simp
    have h_mem_Y : ∀ᵐ ω ∂P, Y s ω ∈ Set.Icc (ρ - 1) ρ := by
      filter_upwards [h_mem_B] with ω hω
      exact ⟨sub_le_sub_left hω.2 ρ, (sub_le_sub_left hω.1 ρ).trans_eq (sub_zero ρ)⟩
    have h_int_Y : P[Y s] = 0 := by
      have hB_int : Integrable (B s) P := Integrable.of_mem_Icc 0 1 (hB_law s).aemeasurable h_mem_B
      have h_int_B : P[B s] = ρ := by rw [(hB_law s).integral_eq, integral_bernoulliMeasure]; simp
      rw [integral_sub (integrable_const ρ) hB_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul, h_int_B, sub_self]
    have hc : (‖ρ - (ρ - 1)‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by ext; norm_num
    rw [← hc]; exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero h_aem h_mem_Y h_int_Y
  have h_hoeff := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY_indep (c := 1 / 4)
    (n := t) (fun s _ ↦ h_subG s) hδ
  have hset : {ω | ∑ s ∈ Finset.range t, B s ω ≤ t * ρ - δ} =
      {ω | δ ≤ ∑ s ∈ Finset.range t, Y s ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [hset]; refine h_hoeff.trans_eq ?_
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  congr 1; simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; field_simp; ring

/-- Repaired Binomial lower-tail concentration bound. -/
theorem binomial_renewal_count_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℝ} (hB_indep : iIndepFun B P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hB_law : ∀ s, HasLaw (B s) (bernoulliMeasure (1 : ℝ) 0 ⟨ρ, ⟨hρ0.le, hρ1⟩⟩) P)
    {T : ℕ} (hT : 1 ≤ T) {K : ℝ} (hK : 0 ≤ K)
    {t : ℕ} (ht : (4 / ρ ^ 2) * Real.log T + 2 * K / ρ ≤ t) :
    P.real {ω | ∑ s ∈ Finset.range t, B s ω < K} ≤ 1 / (T : ℝ) ^ 2 := by
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (Nat.one_le_cast.mpr hT)
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · have h2K : 2 * K / ρ = 0 := by
      have h1 : 0 ≤ (4 / ρ ^ 2) * Real.log T := by positivity
      have h2 : 0 ≤ 2 * K / ρ := by positivity
      linarith
    have hK0 : K = 0 := by
      have hmul : 2 * K = 0 := (div_eq_zero_iff.mp h2K).resolve_right hρ0.ne'; linarith
    simp [hK0]
  have ht_real_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  have h_log_le : Real.log T ≤ (t : ℝ) * ρ ^ 2 / 4 := by
    have h1 : (4 / ρ ^ 2) * Real.log T ≤ t := by
      have h2 : 0 ≤ 2 * K / ρ := by positivity
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show ρ ^ 2 * ((4 / ρ ^ 2) * Real.log T) = 4 * Real.log T by field_simp]
  let δ : ℝ := (t : ℝ) * ρ - K
  have hδ_ge : (t : ℝ) * ρ / 2 ≤ δ := by
    have h2 : 2 * K / ρ ≤ t := by
      have h1 : 0 ≤ (4 / ρ ^ 2) * Real.log T := by positivity
      linarith
    have hK_le : K ≤ (t : ℝ) * ρ / 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [show ρ * (2 * K / ρ) = 2 * K by field_simp]
    dsimp [δ]; linarith
  have hδ_nn : 0 ≤ δ := le_trans (by positivity) hδ_ge
  have hsub : {ω | ∑ s ∈ Finset.range t, B s ω < K} ⊆
      {ω | ∑ s ∈ Finset.range t, B s ω ≤ (t : ℝ) * ρ - δ} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, δ] at hω ⊢; linarith
  refine (measureReal_mono hsub).trans
    ((bernoulli_sum_lower_tail_hoeffding hB_indep hρ0 hρ1 hB_law ht_pos hδ_nn).trans ?_)
  have hδ_sq : (t : ℝ) ^ 2 * ρ ^ 2 / 4 ≤ δ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hδ_ge 2; linarith
  have h_rate : Real.log T ≤ δ ^ 2 / t := by
    rw [le_div_iff₀ ht_real_pos]
    calc Real.log T * t ≤ ((t : ℝ) * ρ ^ 2 / 4) * t :=
          mul_le_mul_of_nonneg_right h_log_le ht_real_pos.le
      _ ≤ δ ^ 2 := by linarith
  calc Real.exp (-2 * δ ^ 2 / t) ≤ Real.exp (-2 * Real.log T) :=
        Real.exp_le_exp.mpr (by rw [mul_div_assoc]; linarith)
    _ = 1 / (T : ℝ) ^ 2 := exp_neg_two_mul_log hT

/-- Number of successful packet transmissions in `[0, t)` under `active` and `chan`. -/
def renewalCount (active chan : ℕ → Bool) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, if active s && chan s then 1 else 0

/-- Definitional unfolding of `renewalCount`. -/
@[simp, grind =]
theorem renewalCount_def (active chan : ℕ → Bool) (t : ℕ) :
    renewalCount active chan t = ∑ s ∈ Finset.range t, if active s && chan s then 1 else 0 := rfl

/-- Number of active transmission slots in `[0, t)`. -/
def activeCount (active : ℕ → Bool) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, if active s then 1 else 0

/-- Definitional unfolding of `activeCount`. -/
@[simp, grind =]
theorem activeCount_def (active : ℕ → Bool) (t : ℕ) :
    activeCount active t = ∑ s ∈ Finset.range t, if active s then 1 else 0 := rfl

/-- Number of passive wait slots in `[0, t)`. -/
def passiveCount (active : ℕ → Bool) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, if active s then 0 else 1

/-- Definitional unfolding of `passiveCount`. -/
@[simp, grind =]
theorem passiveCount_def (active : ℕ → Bool) (t : ℕ) :
    passiveCount active t = ∑ s ∈ Finset.range t, if active s then 0 else 1 := rfl

/-- Number of passive wait slots elapsed since the most recent successful transmission. -/
def passiveWaitSinceLast (active chan : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | s + 1 => if active s then if chan s then 0 else passiveWaitSinceLast active chan s
      else passiveWaitSinceLast active chan s + 1

/-- Base case for `passiveWaitSinceLast` at time `0`. -/
@[simp, grind =]
theorem passiveWaitSinceLast_zero (active chan : ℕ → Bool) :
    passiveWaitSinceLast active chan 0 = 0 := rfl

/-- Recursive step for `passiveWaitSinceLast`. -/
@[simp, grind =]
theorem passiveWaitSinceLast_succ (active chan : ℕ → Bool) (s : ℕ) :
    passiveWaitSinceLast active chan (s + 1) = if active s then
        if chan s then 0 else passiveWaitSinceLast active chan s
      else passiveWaitSinceLast active chan s + 1 := rfl

private lemma activeCount_add_passiveCount (active : ℕ → Bool) (t : ℕ) :
    activeCount active t + passiveCount active t = t := by
  rw [activeCount_def, passiveCount_def, ← Finset.sum_add_distrib]
  have h1 : ∀ s ∈ Finset.range t, (if active s then 1 else 0) + (if active s then 0 else 1) = 1 :=
    fun s _ ↦ by cases active s <;> rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma renewalCount_mono (active chan : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    renewalCount active chan s ≤ renewalCount active chan t :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hst)

private lemma activeCount_mono (active : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    activeCount active s ≤ activeCount active t :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hst)

private lemma passiveWait_and_passiveCount_le (active chan : ℕ → Bool) (m K t : ℕ)
    (hwait : ∀ s < t, renewalCount active chan s < K → active s = false →
      passiveWaitSinceLast active chan s < m)
    (hlt : renewalCount active chan t < K) :
    ∀ s ≤ t, passiveWaitSinceLast active chan s ≤ m ∧ passiveCount active s ≤
        renewalCount active chan s * m + passiveWaitSinceLast active chan s := fun s hst ↦ by
  induction s with
  | zero => simp
  | succ s ih =>
    obtain ⟨ih_wait, ih_cnt⟩ := ih (Nat.le_of_succ_le hst)
    have hlt_s : renewalCount active chan s < K :=
      lt_of_le_of_lt (renewalCount_mono active chan (Nat.le_of_succ_le hst)) hlt
    rw [passiveWaitSinceLast_succ]
    have hpc : passiveCount active (s + 1) = passiveCount active s + if active s then 0 else 1 :=
      Finset.sum_range_succ _ s
    have hrc : renewalCount active chan (s + 1) =
        renewalCount active chan s + if active s && chan s then 1 else 0 :=
      Finset.sum_range_succ _ s
    cases ha : active s
    · have hw_lt : passiveWaitSinceLast active chan s < m := hwait s hst hlt_s ha
      simp only [Bool.false_eq_true, ↓reduceIte]; refine ⟨hw_lt, ?_⟩
      rw [hpc, hrc]; simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.false_and, add_zero]; omega
    · cases hc : chan s
      · simp only [↓reduceIte]; refine ⟨ih_wait, ?_⟩
        rw [hpc, hrc]; simp only [ha, hc, ↓reduceIte, Bool.and_false, add_zero]; exact ih_cnt
      · simp only [↓reduceIte]; refine ⟨Nat.zero_le m, ?_⟩
        rw [hpc, hrc]; simp only [ha, hc, ↓reduceIte, Bool.and_true, add_zero]; nlinarith

/-- Deterministic slot-counting bound: if passive waits prior to `K` receptions are `< m` and
fewer than `K` receptions occur in `t' ≥ K * m + M` slots, at least `M` active slots occur. -/
theorem activeCount_ge_of_renewalCount_lt (active chan : ℕ → Bool) (m K M t' : ℕ)
    (hwait : ∀ s < t', renewalCount active chan s < K → active s = false →
      passiveWaitSinceLast active chan s < m)
    (hlt : renewalCount active chan t' < K) (ht' : K * m + M ≤ t') :
    M ≤ activeCount active t' := by
  obtain ⟨hw_le, hpc_le⟩ := passiveWait_and_passiveCount_le active chan m K t' hwait hlt t' le_rfl
  have hpc_km : passiveCount active t' ≤ K * m := by
    calc passiveCount active t'
        ≤ renewalCount active chan t' * m + passiveWaitSinceLast active chan t' := hpc_le
      _ ≤ (renewalCount active chan t' + 1) * m := by nlinarith
      _ ≤ K * m := Nat.mul_le_mul_right m hlt
  have hsum := activeCount_add_passiveCount active t'; omega

private noncomputable def nthActive (active : ℕ → Bool)
    (hinf : ∀ n, ∃ s ≥ n, active s = true) : ℕ → ℕ
  | 0 => Nat.find (hinf 0)
  | j + 1 => Nat.find (hinf (nthActive active hinf j + 1))

private lemma nthActive_spec (active : ℕ → Bool) (hinf : ∀ n, ∃ s ≥ n, active s = true) :
    ∀ j, active (nthActive active hinf j) = true
  | 0 => (Nat.find_spec (hinf 0)).2
  | j + 1 => (Nat.find_spec (hinf (nthActive active hinf j + 1))).2

private lemma nthActive_strictMono (active : ℕ → Bool)
    (hinf : ∀ n, ∃ s ≥ n, active s = true) : StrictMono (nthActive active hinf) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    have hge := (Nat.find_spec (hinf (nthActive active hinf j + 1))).1
    change nthActive active hinf j < Nat.find (hinf (nthActive active hinf j + 1)); omega

private lemma activeCount_eq_of_Ico_false (active : ℕ → Bool) {a b : ℕ} (hab : a ≤ b)
    (hfalse : ∀ u, a ≤ u → u < b → active u = false) :
    activeCount active b = activeCount active a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [activeCount_def, Finset.sum_range_succ, ← activeCount_def,
      ih (fun u hau hub ↦ hfalse u hau (Nat.lt_succ_of_lt hub)),
      hfalse b hab (Nat.lt_succ_self b)]; rfl

private lemma activeCount_nthActive (active : ℕ → Bool)
    (hinf : ∀ n, ∃ s ≥ n, active s = true) :
    ∀ j, activeCount active (nthActive active hinf j) = j
  | 0 => activeCount_eq_of_Ico_false active (Nat.zero_le _) fun u _ hu ↦ by
      by_contra hne
      exact Nat.find_min (hinf 0) hu ⟨Nat.zero_le u, Bool.eq_true_of_not_eq_false hne⟩
  | j + 1 => by
    have hle : nthActive active hinf j + 1 ≤ nthActive active hinf (j + 1) :=
      (Nat.find_spec (hinf (nthActive active hinf j + 1))).1
    rw [activeCount_eq_of_Ico_false active hle]
    · rw [activeCount_def, Finset.sum_range_succ, ← activeCount_def,
        activeCount_nthActive active hinf j, nthActive_spec active hinf j]; rfl
    · intro u hau hub; by_contra hne
      exact Nat.find_min (hinf (nthActive active hinf j + 1)) hub
        ⟨hau, Bool.eq_true_of_not_eq_false hne⟩

private lemma nthActive_eq_iff (active : ℕ → Bool) (hinf : ∀ n, ∃ s ≥ n, active s = true)
    (j s : ℕ) : nthActive active hinf j = s ↔ active s = true ∧ activeCount active s = j := by
  constructor
  · rintro rfl; exact ⟨nthActive_spec active hinf j, activeCount_nthActive active hinf j⟩
  · rintro ⟨ha, hcnt⟩
    let s' := nthActive active hinf j
    rcases lt_trichotomy s' s with hlt | heq | hgt
    · have h1 : activeCount active (s' + 1) ≤ activeCount active s := activeCount_mono active hlt
      have h2 : activeCount active (s' + 1) = j + 1 := by
        rw [activeCount_def, Finset.sum_range_succ, ← activeCount_def,
          activeCount_nthActive active hinf j, nthActive_spec active hinf j]; rfl
      omega
    · exact heq
    · have h1 : activeCount active (s + 1) ≤ activeCount active s' := activeCount_mono active hgt
      have h2 : activeCount active (s + 1) = j + 1 := by
        rw [activeCount_def, Finset.sum_range_succ, ← activeCount_def, hcnt, ha]; rfl
      have h3 : activeCount active s' = j := activeCount_nthActive active hinf j; omega

private lemma sum_chan_nthActive_le_renewalCount (active chan : ℕ → Bool)
    (hinf : ∀ n, ∃ s ≥ n, active s = true) {M t : ℕ} (hM : M ≤ activeCount active t) :
    ∑ j ∈ Finset.range M, (if chan (nthActive active hinf j) then (1 : ℝ) else 0) ≤
      renewalCount active chan t := by
  let f := nthActive active hinf
  have hinj : Set.InjOn f (Finset.range M) :=
    fun a _ b _ hab ↦ (nthActive_strictMono active hinf).injective hab
  have hsub : (Finset.range M).image f ⊆ Finset.range t := by
    intro s hs; rw [Finset.mem_image] at hs; obtain ⟨j, hj, rfl⟩ := hs
    rw [Finset.mem_range] at hj ⊢; by_contra! hle
    have h1 := activeCount_mono active hle; rw [activeCount_nthActive active hinf j] at h1; omega
  have h1 : ∑ j ∈ Finset.range M, (if chan (f j) then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range M, (if active (f j) && chan (f j) then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [nthActive_spec active hinf j, Bool.true_and]
  rw [h1, ← Finset.sum_image (f := fun s ↦ if active s && chan s then (1 : ℝ) else 0) hinj]
  have h2 : ∑ s ∈ (Finset.range M).image f, (if active s && chan s then (1 : ℝ) else 0) ≤
      ∑ s ∈ Finset.range t, (if active s && chan s then (1 : ℝ) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by split_ifs <;> norm_num
  refine h2.trans_eq ?_; rw [renewalCount_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> norm_num

private lemma completed_active_inf_and_equiv
    {Ω : Type*} (active chan : ℕ → Ω → Bool) (m K : ℕ)
    (hwait : ∀ ω s, renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s < K →
      active s ω = false →
      passiveWaitSinceLast (fun u ↦ active u ω) (fun u ↦ chan u ω) s < m) :
    let active' : ℕ → Ω → Bool := fun s ω ↦
      if renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s < K then active s ω else true
    (∀ ω n, ∃ s ≥ n, active' s ω = true) ∧
    (∀ ω s, renewalCount (fun u ↦ active' u ω) (fun u ↦ chan u ω) s < K ↔
      renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s < K) ∧
    (∀ ω s, renewalCount (fun u ↦ active' u ω) (fun u ↦ chan u ω) s < K →
      passiveWaitSinceLast (fun u ↦ active' u ω) (fun u ↦ chan u ω) s =
        passiveWaitSinceLast (fun u ↦ active u ω) (fun u ↦ chan u ω) s) := by
  intro active'
  have h_equiv_aux : ∀ ω s,
      (renewalCount (fun u ↦ active' u ω) (fun u ↦ chan u ω) s < K ↔
        renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s < K) ∧
      (renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s < K →
        renewalCount (fun u ↦ active' u ω) (fun u ↦ chan u ω) s =
          renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s ∧
        passiveWaitSinceLast (fun u ↦ active' u ω) (fun u ↦ chan u ω) s =
          passiveWaitSinceLast (fun u ↦ active u ω) (fun u ↦ chan u ω) s) := fun ω s ↦ by
    induction s with
    | zero => simp [renewalCount_def]
    | succ s ih =>
      obtain ⟨ih_iff, ih_eq⟩ := ih
      by_cases hlt : renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s < K
      · obtain ⟨heq_rc, heq_pw⟩ := ih_eq hlt
        have ha_eq : active' s ω = active s ω := by dsimp only [active']; split_ifs; rfl
        have hrc_succ : renewalCount (fun u ↦ active' u ω) (fun u ↦ chan u ω) (s + 1) =
            renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) (s + 1) := by
          simp only [renewalCount_def, Finset.sum_range_succ] at heq_rc ⊢; rw [heq_rc, ha_eq]
        have hpw_succ : passiveWaitSinceLast (fun u ↦ active' u ω) (fun u ↦ chan u ω) (s + 1) =
            passiveWaitSinceLast (fun u ↦ active u ω) (fun u ↦ chan u ω) (s + 1) := by
          simp only [passiveWaitSinceLast_succ, ha_eq, heq_pw]
        exact ⟨by rw [hrc_succ], fun _ ↦ ⟨hrc_succ, hpw_succ⟩⟩
      · have hge2 : K ≤ renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) (s + 1) := by
          simp only [renewalCount_def, Finset.sum_range_succ] at hlt ⊢; omega
        have hge1 : K ≤ renewalCount (fun u ↦ active' u ω) (fun u ↦ chan u ω) s := by
          by_contra! hlt1; exact hlt (ih_iff.1 hlt1)
        have hge1' : K ≤ renewalCount (fun u ↦ active' u ω) (fun u ↦ chan u ω) (s + 1) := by
          simp only [renewalCount_def, Finset.sum_range_succ] at hge1 ⊢; omega
        exact ⟨by omega, fun h_abs ↦ False.elim (hge2.not_gt h_abs)⟩
  have hinf : ∀ ω n, ∃ s ≥ n, active' s ω = true := fun ω n ↦ by
    by_contra! hno
    have h_step_false : ∀ j ≥ n,
        renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) j < K ∧ active j ω = false := by
      intro j hj; have h_f : active' j ω = false := Bool.eq_false_iff.mpr (hno j hj)
      dsimp only [active'] at h_f; split_ifs at h_f with hltj; exact ⟨hltj, h_f⟩
    have h_ind : ∀ k ≤ m,
        k ≤ passiveWaitSinceLast (fun u ↦ active u ω) (fun u ↦ chan u ω) (n + k) := fun k _ ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ihk =>
        rw [show n + (k + 1) = (n + k) + 1 by ring, passiveWaitSinceLast_succ,
          (h_step_false (n + k) (Nat.le_add_right n k)).2]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
    obtain ⟨hlt_m, ha_m⟩ := h_step_false (n + m) (Nat.le_add_right n m)
    have hlt_wait := hwait ω (n + m) hlt_m ha_m; have hpw_m := h_ind m le_rfl; omega
  exact ⟨hinf, fun ω s ↦ (h_equiv_aux ω s).1,
    fun ω s hlt' ↦ ((h_equiv_aux ω s).2 ((h_equiv_aux ω s).1.1 hlt')).2⟩

private lemma adapted_activeCount_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    {active' : ℕ → Ω → Bool} (hact_meas : ∀ s, Measurable[ℱ s] (active' s)) (s : ℕ) :
    Measurable[ℱ s] (fun ω ↦ activeCount (fun u ↦ active' u ω) s) := by
  simp_rw [activeCount_def]
  refine Finset.measurable_fun_sum (Finset.range s) fun u hu ↦ ?_
  rw [Finset.mem_range] at hu
  exact Measurable.ite (((hact_meas u).mono (ℱ.mono hu.le) le_rfl) (measurableSet_singleton true))
    measurable_const measurable_const

private lemma stoppingTime_nthActive_measurableSet
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    {active' : ℕ → Ω → Bool} (hact_meas : ∀ s, Measurable[ℱ s] (active' s))
    (hinf : ∀ ω n, ∃ s ≥ n, active' s ω = true) (j s : ℕ) :
    MeasurableSet[ℱ s] {ω | nthActive (fun u ↦ active' u ω) (hinf ω) j = s} := by
  have hset : {ω | nthActive (fun u ↦ active' u ω) (hinf ω) j = s} =
      {ω | active' s ω = true} ∩ {ω | activeCount (fun u ↦ active' u ω) s = j} := by
    ext ω; exact nthActive_eq_iff (fun u ↦ active' u ω) (hinf ω) j s
  rw [hset]; exact ((hact_meas s) (measurableSet_singleton true)).inter
    ((adapted_activeCount_measurable ℱ hact_meas s) (measurableSet_singleton j))

private lemma measure_iUnion_nat_slice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τ : Ω → ℕ) (hτ_meas : ∀ s, MeasurableSet {ω | τ ω = s})
    {X : Set Ω} (hX_meas : MeasurableSet X) : P X = ∑' s : ℕ, P (X ∩ {ω | τ ω = s}) := by
  have h_part : X = ⋃ s : ℕ, (X ∩ {ω | τ ω = s}) := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨τ ω, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have h_disj : Pairwise fun s₁ s₂ : ℕ ↦ Disjoint (X ∩ {ω | τ ω = s₁}) (X ∩ {ω | τ ω = s₂}) :=
    fun s₁ s₂ hne ↦ Set.disjoint_left.mpr fun ω ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
  nth_rw 1 [h_part]; exact measure_iUnion h_disj fun s ↦ hX_meas.inter (hτ_meas s)

private lemma optional_skipping_product_formula
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {chan : ℕ → Ω → Bool}
    (hchan_meas : ∀ s, Measurable[ℱ (s + 1)] (chan s))
    (hchan_indep : ∀ s, Indep (MeasurableSpace.comap (chan s) inferInstance) (ℱ s) P)
    {ρ : unitInterval} (hchan_law : ∀ s, HasLaw (chan s) (bernoulliMeasure true false ρ) P)
    {active' : ℕ → Ω → Bool} (hact_meas : ∀ s, Measurable[ℱ s] (active' s))
    (hinf : ∀ ω n, ∃ s ≥ n, active' s ω = true) {E₀ : Set Ω} (hE₀ : MeasurableSet[ℱ 0] E₀) :
    let B : ℕ → Ω → ℝ := fun j ω ↦
      if chan (nthActive (fun u ↦ active' u ω) (hinf ω) j) ω then 1 else 0
    let ν : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ρ
    (∀ j, Measurable (B j)) ∧ (∀ M (E : ℕ → Set ℝ), (∀ j, MeasurableSet (E j)) →
      P (E₀ ∩ ⋂ j ∈ Finset.range M, B j ⁻¹' E j) = P E₀ * ∏ j ∈ Finset.range M, ν (E j)) := by
  intro B ν
  let τ : ℕ → Ω → ℕ := fun j ω ↦ nthActive (fun u ↦ active' u ω) (hinf ω) j
  have hτ_meas : ∀ j s, MeasurableSet {ω | τ j ω = s} :=
    fun j s ↦ ℱ.le s _ (stoppingTime_nthActive_measurableSet ℱ hact_meas hinf j s)
  have hB_meas : ∀ j, Measurable (B j) := fun j ↦ by
    have h_bool : Measurable (fun ω ↦ chan (τ j ω) ω) := by
      refine measurable_to_countable' fun b ↦ ?_
      have hpre : (fun ω ↦ chan (τ j ω) ω) ⁻¹' {b} =
          ⋃ s : ℕ, ({ω | τ j ω = s} ∩ {ω | chan s ω = b}) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h; exact ⟨τ j ω, rfl, h⟩
        · rintro ⟨s, rfl, h⟩; exact h
      rw [hpre]; exact MeasurableSet.iUnion fun s ↦
        (hτ_meas j s).inter (ℱ.le (s + 1) _ ((hchan_meas s) (measurableSet_singleton b)))
    exact Measurable.ite (h_bool (measurableSet_singleton true)) measurable_const measurable_const
  refine ⟨hB_meas, ?_⟩
  intro M; induction M with
  | zero => intro E _; simp
  | succ M ih =>
    intro E hE
    let C : ℕ → Ω → ℝ := fun s ω ↦ if chan s ω then 1 else 0
    let A : Set Ω := E₀ ∩ ⋂ j ∈ Finset.range (M + 1), B j ⁻¹' E j
    let A_prev : Set Ω := E₀ ∩ ⋂ j ∈ Finset.range M, B j ⁻¹' E j
    have h_meas_slice : ∀ s : ℕ, MeasurableSet[ℱ s] (A_prev ∩ {ω | τ M ω = s}) := by
      intro s
      have h_eq : A_prev ∩ {ω | τ M ω = s} = (E₀ ∩ {ω | τ M ω = s}) ∩
            ⋂ j ∈ Finset.range M, (B j ⁻¹' E j ∩ {ω | τ M ω = s}) := by
        ext ω; simp only [A_prev, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨h0, hB⟩, hτ⟩ ↦ ⟨⟨h0, hτ⟩, fun j hj ↦ ⟨hB j hj, hτ⟩⟩,
          fun ⟨⟨h0, hτ⟩, hB⟩ ↦ ⟨⟨h0, fun j hj ↦ (hB j hj).1⟩, hτ⟩⟩
      rw [h_eq]; refine MeasurableSet.inter ((ℱ.mono (Nat.zero_le s) _ hE₀).inter
        (stoppingTime_nthActive_measurableSet ℱ hact_meas hinf M s))
        (Finset.measurableSet_biInter (Finset.range M) fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      have h_union : B j ⁻¹' E j ∩ {ω | τ M ω = s} =
          ⋃ u ∈ Finset.range s, ({ω | τ j ω = u} ∩ (C u ⁻¹' E j) ∩ {ω | τ M ω = s}) := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Finset.mem_range,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hB, hτM⟩
          exact ⟨τ j ω, by rw [← hτM]; exact nthActive_strictMono _ (hinf ω) hj,
            ⟨rfl, by simpa [B, C, τ] using hB⟩, hτM⟩
        · rintro ⟨u, _, ⟨hτj, hCu⟩, hτM⟩
          exact ⟨by simpa [B, C, τ, hτj] using hCu, hτM⟩
      rw [h_union]; refine Finset.measurableSet_biUnion (Finset.range s) fun u hu ↦ ?_
      rw [Finset.mem_range] at hu
      refine MeasurableSet.inter (MeasurableSet.inter
        (ℱ.mono hu.le _ (stoppingTime_nthActive_measurableSet ℱ hact_meas hinf j u)) ?_)
        (stoppingTime_nthActive_measurableSet ℱ hact_meas hinf M s)
      have hCu_meas : Measurable[ℱ (u + 1)] (C u) :=
        Measurable.ite ((hchan_meas u) (measurableSet_singleton true))
          measurable_const measurable_const
      exact ℱ.mono hu _ (hCu_meas (hE j))
    have h_A_split : ∀ s : ℕ,
        A ∩ {ω | τ M ω = s} = (C s ⁻¹' E M) ∩ (A_prev ∩ {ω | τ M ω = s}) := by
      intro s; ext ω; simp only [A, A_prev, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        Finset.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h0, hAll⟩, hτM⟩
        exact ⟨by simpa [B, C, τ, hτM] using hAll M (Nat.lt_succ_self M),
          ⟨h0, fun j hj ↦ hAll j (Nat.lt_succ_of_lt hj)⟩, hτM⟩
      · rintro ⟨hCs, ⟨h0, hPrev⟩, hτM⟩
        refine ⟨⟨h0, fun j hj ↦ ?_⟩, hτM⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hPrev j hj'
        · simpa [B, C, τ, hτM] using hCs
    have h_Cs_law : ∀ s, P (C s ⁻¹' E M) = ν (E M) := fun s ↦
      (HasLaw.comp (Y := fun b : Bool ↦ if b then (1 : ℝ) else 0)
        ⟨.of_discrete, map_bernoulliMeasure' true false .of_discrete ρ⟩
        (hchan_law s)).measure_eq (hE M)
    have h_slice_prob : ∀ s : ℕ,
        P (A ∩ {ω | τ M ω = s}) = P (A_prev ∩ {ω | τ M ω = s}) * ν (E M) := fun s ↦ by
      rw [h_A_split s]
      have hCs_comap : MeasurableSet[MeasurableSpace.comap (chan s) inferInstance] (C s ⁻¹' E M) :=
        ⟨(fun b : Bool ↦ if b then (1 : ℝ) else 0) ⁻¹' E M, .of_discrete, rfl⟩
      rw [((hchan_indep s).indepSet_of_measurableSet hCs_comap
        (h_meas_slice s)).measure_inter_eq_mul, h_Cs_law s, mul_comm]
    have hA_meas : MeasurableSet A := (ℱ.le 0 _ hE₀).inter
      (Finset.measurableSet_biInter (Finset.range (M + 1)) fun j _ ↦ (hB_meas j) (hE j))
    have hAp_meas : MeasurableSet A_prev := (ℱ.le 0 _ hE₀).inter
      (Finset.measurableSet_biInter (Finset.range M) fun j _ ↦ (hB_meas j) (hE j))
    calc P A = ∑' s : ℕ, P (A ∩ {ω | τ M ω = s}) :=
          measure_iUnion_nat_slice P (τ M) (hτ_meas M) hA_meas
      _ = ∑' s : ℕ, P (A_prev ∩ {ω | τ M ω = s}) * ν (E M) := by simp_rw [h_slice_prob]
      _ = (∑' s : ℕ, P (A_prev ∩ {ω | τ M ω = s})) * ν (E M) := ENNReal.tsum_mul_right
      _ = P A_prev * ν (E M) := by rw [← measure_iUnion_nat_slice P (τ M) (hτ_meas M) hAp_meas]
      _ = (P E₀ * ∏ j ∈ Finset.range M, ν (E j)) * ν (E M) := by rw [ih E hE]
      _ = P E₀ * ∏ j ∈ Finset.range (M + 1), ν (E j) := by rw [Finset.prod_range_succ, mul_assoc]

private lemma pi_map_eq_of_prod_formula {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℕ → Ω → ℝ} (hB_meas : ∀ j, Measurable (B j))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (M : ℕ)
    (h_prod : ∀ E : ℕ → Set ℝ, (∀ j, MeasurableSet (E j)) →
      μ (⋂ j ∈ Finset.range M, B j ⁻¹' E j) = ∏ j ∈ Finset.range M, ν (E j)) :
    μ.map (fun ω (j : Fin M) ↦ B j.1 ω) = Measure.pi (fun _ : Fin M ↦ ν) := by
  let φ : Ω → (Fin M → ℝ) := fun ω j ↦ B j.1 ω
  have hφ : Measurable φ := Measurable.of_eval fun j : Fin M ↦ hB_meas j.1
  refine (Measure.pi_eq fun s hs ↦ ?_).symm; rw [Measure.map_apply hφ (.univ_pi hs)]
  let E' : ℕ → Set ℝ := fun j ↦ if hj : j < M then s ⟨j, hj⟩ else Set.univ
  have hE' : ∀ j, MeasurableSet (E' j) := fun j ↦ by
    dsimp [E']; split_ifs with hj
    · exact hs ⟨j, hj⟩
    · exact MeasurableSet.univ
  have h_pre : φ ⁻¹' Set.univ.pi s = ⋂ j ∈ Finset.range M, B j ⁻¹' E' j := by
    ext ω; simp only [φ, Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter, E']
    exact ⟨fun h j hj ↦ by rw [Finset.mem_range] at hj; simp [hj, h ⟨j, hj⟩],
      fun h ⟨j, hj⟩ ↦ by simpa [hj] using h j (Finset.mem_range.mpr hj)⟩
  have h_prod_eq : ∏ j ∈ Finset.range M, ν (E' j) = ∏ j : Fin M, ν (s j) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ ν (E' j)) M]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [E', j.2]
  rw [h_pre, h_prod E' hE', h_prod_eq]

private lemma inter_preimage_piMap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℝ} (hB_meas : ∀ j, Measurable (B j))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (M : ℕ) {E₀ : Set Ω} (hE₀ : MeasurableSet E₀)
    (h_prod_E₀ : ∀ E : ℕ → Set ℝ, (∀ j, MeasurableSet (E j)) →
      P (E₀ ∩ ⋂ j ∈ Finset.range M, B j ⁻¹' E j) = P E₀ * ∏ j ∈ Finset.range M, ν (E j))
    (h_prod_univ : ∀ E : ℕ → Set ℝ, (∀ j, MeasurableSet (E j)) →
      P (⋂ j ∈ Finset.range M, B j ⁻¹' E j) = ∏ j ∈ Finset.range M, ν (E j))
    {U : Set (Fin M → ℝ)} (hU : MeasurableSet U) :
    P (E₀ ∩ (fun ω (j : Fin M) ↦ B j.1 ω) ⁻¹' U) =
      P E₀ * P ((fun ω (j : Fin M) ↦ B j.1 ω) ⁻¹' U) := by
  let φ : Ω → (Fin M → ℝ) := fun ω j ↦ B j.1 ω
  have hφ : Measurable φ := Measurable.of_eval fun j : Fin M ↦ hB_meas j.1
  by_cases hE0_zero : P E₀ = 0
  · rw [le_zero_iff.mp ((measure_mono Set.inter_subset_left).trans hE0_zero.le), hE0_zero, zero_mul]
  have hE0_ne_top : P E₀ ≠ ⊤ := measure_ne_top P E₀
  have h_cond_prob : IsProbabilityMeasure (P[|E₀]) := cond_isProbabilityMeasure hE0_zero
  have h_cond_map : (P[|E₀]).map φ = Measure.pi (fun _ : Fin M ↦ ν) :=
    pi_map_eq_of_prod_formula hB_meas M fun E hE ↦ by
      rw [cond_apply hE₀, h_prod_E₀ E hE, ← mul_assoc,
        ENNReal.inv_mul_cancel hE0_zero hE0_ne_top, one_mul]
  have hU_eq : (P[|E₀]).map φ U = (P.map φ) U := by
    rw [h_cond_map, pi_map_eq_of_prod_formula hB_meas M h_prod_univ]
  rw [Measure.map_apply hφ hU, Measure.map_apply hφ hU, cond_apply hE₀] at hU_eq
  calc P (E₀ ∩ φ ⁻¹' U) = P E₀ * ((P E₀)⁻¹ * P (E₀ ∩ φ ⁻¹' U)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hE0_zero hE0_ne_top, one_mul]
    _ = P E₀ * P (φ ⁻¹' U) := by rw [hU_eq]

private lemma hasLaw_of_prod_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ → Ω → ℝ} (hB_meas : ∀ j, Measurable (B j)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h_prod : ∀ M (E : ℕ → Set ℝ), (∀ j, MeasurableSet (E j)) →
      P (⋂ j ∈ Finset.range M, B j ⁻¹' E j) = ∏ j ∈ Finset.range M, ν (E j))
    (j : ℕ) : HasLaw (B j) ν P := by
  refine ⟨(hB_meas j).aemeasurable, Measure.ext fun U hU ↦ ?_⟩
  rw [Measure.map_apply (hB_meas j) hU]
  let Ej : ℕ → Set ℝ := fun i ↦ if i = j then U else Set.univ
  have hEj : ∀ i, MeasurableSet (Ej i) := fun i ↦ by
    dsimp [Ej]; split_ifs
    · exact hU
    · exact MeasurableSet.univ
  have h_int_eq : (⋂ i ∈ Finset.range (j + 1), B i ⁻¹' Ej i) = B j ⁻¹' U := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Ej]
    refine ⟨fun h ↦ by simpa using h j (Finset.mem_range.mpr (Nat.lt_succ_self j)), fun h i _ ↦ ?_⟩
    split_ifs with hij
    · rwa [hij]
    · trivial
  have h_prod_eq : ∏ i ∈ Finset.range (j + 1), ν (Ej i) = ν U := by
    rw [Finset.prod_eq_single j]
    · simp [Ej]
    · intro i _ hij; simp [Ej, hij]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self j)))
  rw [← h_int_eq, h_prod (j + 1) Ej hEj, h_prod_eq]

private lemma iIndepFun_of_prod_formula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ → Ω → ℝ} (hB_meas : ∀ j, Measurable (B j)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h_prod : ∀ M (E : ℕ → Set ℝ), (∀ j, MeasurableSet (E j)) →
      P (⋂ j ∈ Finset.range M, B j ⁻¹' E j) = ∏ j ∈ Finset.range M, ν (E j)) :
    iIndepFun B P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  obtain ⟨M, hM⟩ := S.exists_nat_subset_range
  let E' : ℕ → Set ℝ := fun j ↦ if j ∈ S then sets j else Set.univ
  have hE' : ∀ j, MeasurableSet (E' j) := fun j ↦ by
    dsimp [E']; split_ifs with hj
    · exact hsets j hj
    · exact MeasurableSet.univ
  have h_lhs : (⋂ j ∈ S, B j ⁻¹' sets j) = ⋂ j ∈ Finset.range M, B j ⁻¹' E' j := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, E']
    refine ⟨fun h j _ ↦ ?_, fun h j hj ↦ by simpa [hj] using h j (hM hj)⟩
    split_ifs with hj
    · exact h j hj
    · trivial
  have h_rhs : ∏ j ∈ Finset.range M, ν (E' j) = ∏ j ∈ S, ν (sets j) := by
    rw [← Finset.union_sdiff_of_subset hM, Finset.prod_union Finset.disjoint_sdiff]
    have h1 : ∏ j ∈ S, ν (E' j) = ∏ j ∈ S, ν (sets j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [E', hj]
    have h2 : ∏ j ∈ Finset.range M \ S, ν (E' j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by rw [Finset.mem_sdiff] at hj; simp [E', hj.2]
    rw [h1, h2, mul_one]
  rw [h_lhs, h_prod M E' hE', h_rhs]
  exact Finset.prod_congr rfl fun j hj ↦
    ((hasLaw_of_prod_formula hB_meas h_prod j).measure_eq (hsets j hj)).symm

/-- Conditional bounded-threshold renewal concentration. -/
theorem bounded_threshold_renewal_tail_cond {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {chan : ℕ → Ω → Bool}
    (hchan_meas : ∀ s, Measurable[ℱ (s + 1)] (chan s))
    (hchan_indep : ∀ s, Indep (MeasurableSpace.comap (chan s) inferInstance) (ℱ s) P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hchan_law : ∀ s, HasLaw (chan s) (bernoulliMeasure true false ⟨ρ, ⟨hρ0.le, hρ1⟩⟩) P)
    {active : ℕ → Ω → Bool} (hact_meas : ∀ s, Measurable[ℱ s] (active s)) (m K : ℕ)
    (hwait : ∀ ω s, renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s < K →
      active s ω = false → passiveWaitSinceLast (fun u ↦ active u ω) (fun u ↦ chan u ω) s < m)
    {T : ℕ} (hT : 2 ≤ T)
    {t' : ℕ} (ht' : (K : ℝ) * (m + 2 / ρ) + (4 / ρ ^ 2) * Real.log T + 1 ≤ t')
    {E₀ : Set Ω} (hE₀ : MeasurableSet[ℱ 0] E₀) :
    P.real (E₀ ∩ {ω | renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) t' < K}) ≤
      P.real E₀ * (2 / (T : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos K with rfl | _
  · simp only [renewalCount_def, not_lt_zero, ofPred_false, empty_subset, inf_of_le_right,
      measureReal_empty]; positivity
  let active' : ℕ → Ω → Bool := fun s ω ↦
    if renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s < K then active s ω else true
  have hrc_meas : ∀ s,
      Measurable[ℱ s] (fun ω ↦ renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s) := by
    intro s; simp_rw [renewalCount_def]
    refine Finset.measurable_fun_sum (Finset.range s) fun u hu ↦ ?_; rw [Finset.mem_range] at hu
    have hpair : Measurable[ℱ s] (fun ω ↦ (active u ω, chan u ω)) :=
      ((hact_meas u).mono (ℱ.mono hu.le) le_rfl).prodMk ((hchan_meas u).mono (ℱ.mono hu) le_rfl)
    exact Measurable.ite (((.of_discrete : Measurable (fun p : Bool × Bool ↦ p.1 && p.2)).comp
      hpair) (measurableSet_singleton true)) measurable_const measurable_const
  have hact'_meas : ∀ s, Measurable[ℱ s] (active' s) := fun s ↦
    Measurable.ite ((hrc_meas s) measurableSet_Iio) (hact_meas s) measurable_const
  obtain ⟨hinf, h_equiv, h_pw_eq⟩ := completed_active_inf_and_equiv active chan m K hwait
  let B : ℕ → Ω → ℝ := fun j ω ↦
    if chan (nthActive (fun u ↦ active' u ω) (hinf ω) j) ω then 1 else 0
  let ν : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 ⟨ρ, ⟨hρ0.le, hρ1⟩⟩
  obtain ⟨hB_meas, h_prod_E₀⟩ := optional_skipping_product_formula ℱ hchan_meas hchan_indep
    (ρ := ⟨ρ, ⟨hρ0.le, hρ1⟩⟩) hchan_law hact'_meas hinf hE₀
  obtain ⟨_, h_prod_univ⟩ := optional_skipping_product_formula ℱ hchan_meas hchan_indep
    (ρ := ⟨ρ, ⟨hρ0.le, hρ1⟩⟩) hchan_law hact'_meas hinf MeasurableSet.univ
  have h_univ_f : ∀ M (E : ℕ → Set ℝ), (∀ j, MeasurableSet (E j)) →
      P (⋂ j ∈ Finset.range M, B j ⁻¹' E j) = ∏ j ∈ Finset.range M, ν (E j) :=
    fun M E hE ↦ by simpa using h_prod_univ M E hE
  let x : ℝ := (4 / ρ ^ 2) * Real.log T + 2 * (K : ℝ) / ρ
  have hx_nn : 0 ≤ x := by
    have : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
    positivity
  let M : ℕ := Nat.ceil x
  have ht'_nat : K * m + M ≤ t' := (Nat.cast_le (α := ℝ)).mp <| by
    push_cast
    have hM_lt : (M : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nn
    have h2 : (K : ℝ) * m + (x + 1) = (K : ℝ) * (m + 2 / ρ) + (4 / ρ ^ 2) * Real.log T + 1 := by
      dsimp [x]; ring
    linarith
  have hsub_ev : {ω | renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) t' < K} ⊆
      {ω | ∑ j ∈ Finset.range M, B j ω < (K : ℝ)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hω' : renewalCount (fun u ↦ active' u ω) (fun u ↦ chan u ω) t' < K := (h_equiv ω t').2 hω
    have hwait' : ∀ s < t', renewalCount (fun u ↦ active' u ω) (fun u ↦ chan u ω) s < K →
        active' s ω = false →
        passiveWaitSinceLast (fun u ↦ active' u ω) (fun u ↦ chan u ω) s < m := by
      intro s _ hlt_s ha'_s
      have ha_orig : active s ω = false := by
        dsimp only [active'] at ha'_s; split_ifs at ha'_s; exact ha'_s
      rw [h_pw_eq ω s hlt_s]; exact hwait ω s ((h_equiv ω s).1 hlt_s) ha_orig
    exact lt_of_le_of_lt (sum_chan_nthActive_le_renewalCount (fun u ↦ active' u ω)
      (fun u ↦ chan u ω) (hinf ω) (activeCount_ge_of_renewalCount_lt _ _ m K M t' hwait' hω'
        ht'_nat)) (Nat.cast_lt.mpr hω')
  have h_binom := binomial_renewal_count_bound (iIndepFun_of_prod_formula hB_meas h_univ_f)
    hρ0 hρ1 (hasLaw_of_prod_formula hB_meas h_univ_f) (by omega : 1 ≤ T) (Nat.cast_nonneg K)
    (Nat.le_ceil x)
  let U : Set (Fin M → ℝ) := {y | ∑ j : Fin M, y j < (K : ℝ)}
  have hU : MeasurableSet U := measurableSet_lt
    (Finset.measurable_fun_sum Finset.univ fun j _ ↦ measurable_pi_apply j) measurable_const
  have hF_eq : {ω | ∑ j ∈ Finset.range M, B j ω < (K : ℝ)} =
      (fun ω (j : Fin M) ↦ B j.1 ω) ⁻¹' U := by
    ext ω; simp only [U, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ B j ω) M]
  have h_real_inter : P.real (E₀ ∩ {ω | ∑ j ∈ Finset.range M, B j ω < (K : ℝ)}) =
      P.real E₀ * P.real {ω | ∑ j ∈ Finset.range M, B j ω < (K : ℝ)} := by
    rw [measureReal_def, measureReal_def, measureReal_def, hF_eq,
      inter_preimage_piMap_eq hB_meas M (ℱ.le 0 _ hE₀) (h_prod_E₀ M) (h_univ_f M) hU,
      ENNReal.toReal_mul]
  calc P.real (E₀ ∩ {ω | renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) t' < K})
      ≤ P.real (E₀ ∩ {ω | ∑ j ∈ Finset.range M, B j ω < (K : ℝ)}) :=
        measureReal_mono (Set.inter_subset_inter_right E₀ hsub_ev)
    _ = P.real E₀ * P.real {ω | ∑ j ∈ Finset.range M, B j ω < (K : ℝ)} := h_real_inter
    _ ≤ P.real E₀ * (1 / (T : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h_binom measureReal_nonneg
    _ ≤ P.real E₀ * (2 / (T : ℝ) ^ 2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by norm_num) (by positivity)) measureReal_nonneg

/-- Unconditional bounded-threshold renewal concentration. -/
theorem bounded_threshold_renewal_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {chan : ℕ → Ω → Bool}
    (hchan_meas : ∀ s, Measurable[ℱ (s + 1)] (chan s))
    (hchan_indep : ∀ s, Indep (MeasurableSpace.comap (chan s) inferInstance) (ℱ s) P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hchan_law : ∀ s, HasLaw (chan s) (bernoulliMeasure true false ⟨ρ, ⟨hρ0.le, hρ1⟩⟩) P)
    {active : ℕ → Ω → Bool} (hact_meas : ∀ s, Measurable[ℱ s] (active s)) (m K : ℕ)
    (hwait : ∀ ω s, renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s < K →
      active s ω = false → passiveWaitSinceLast (fun u ↦ active u ω) (fun u ↦ chan u ω) s < m)
    {T : ℕ} (hT : 2 ≤ T)
    {t' : ℕ} (ht' : (K : ℝ) * (m + 2 / ρ) + (4 / ρ ^ 2) * Real.log T + 1 ≤ t') :
    P.real {ω | renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) t' < K} ≤
      2 / (T : ℝ) ^ 2 := by
  simpa using bounded_threshold_renewal_tail_cond ℱ hchan_meas hchan_indep hρ0 hρ1 hchan_law
    hact_meas m K hwait hT ht' MeasurableSet.univ

/-- Post-stopping-time filtration `s ↦ 𝒢_{T₁ + s}` for a finite `𝒢`-stopping time `T₁`. -/
def shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ)
    {T₁ : Ω → ℕ} (hT₁ : IsStoppingTime 𝒢 (fun ω ↦ (T₁ ω : WithTop ℕ))) : Filtration ℕ mΩ where
  seq s := (hT₁.add_const' s).measurableSpace
  mono' s t hst := IsStoppingTime.measurableSpace_mono (hT₁.add_const' s) (hT₁.add_const' t)
    fun _ ↦ add_le_add le_rfl (WithTop.coe_le_coe.mpr hst)
  le' s := (hT₁.add_const' s).measurableSpace_le

/-- Evaluation of `shiftedFiltration` at offset `s`. -/
@[simp]
theorem shiftedFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ)
    {T₁ : Ω → ℕ} (hT₁ : IsStoppingTime 𝒢 (fun ω ↦ (T₁ ω : WithTop ℕ))) (s : ℕ) :
    (shiftedFiltration 𝒢 hT₁ s : MeasurableSpace Ω) = (hT₁.add_const' s).measurableSpace := rfl

/-- Strong Markov independence and law preservation for post-stopping-time channel realizations. -/
theorem shifted_stoppingTime_channel_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) {cGlobal : ℕ → Ω → Bool}
    (hc_meas : ∀ t, Measurable[𝒢 (t + 1)] (cGlobal t))
    (hc_indep : ∀ t, Indep (MeasurableSpace.comap (cGlobal t) inferInstance) (𝒢 t) P)
    {ρ : unitInterval} (hc_law : ∀ t, HasLaw (cGlobal t) (bernoulliMeasure true false ρ) P)
    {T₁ : Ω → ℕ} (hT₁ : IsStoppingTime 𝒢 (fun ω ↦ (T₁ ω : WithTop ℕ))) :
    let chan : ℕ → Ω → Bool := fun s ω ↦ cGlobal (T₁ ω + s) ω
    (∀ s, Measurable[shiftedFiltration 𝒢 hT₁ (s + 1)] (chan s)) ∧
    (∀ s, Indep (MeasurableSpace.comap (chan s) inferInstance) (shiftedFiltration 𝒢 hT₁ s) P) ∧
    (∀ s, HasLaw (chan s) (bernoulliMeasure true false ρ) P) := by
  intro chan
  let τ : ℕ → Ω → WithTop ℕ := fun s ω ↦ (T₁ ω : WithTop ℕ) + (s : WithTop ℕ)
  have hτ : ∀ s, IsStoppingTime 𝒢 (τ s) := fun s ↦ hT₁.add_const' s
  have h_eq_slice : ∀ s n : ℕ, MeasurableSet[𝒢 n] {ω | T₁ ω + s = n} := fun s n ↦ by
    have h1 : {ω | T₁ ω + s = n} = {ω | τ s ω = (n : WithTop ℕ)} := by
      ext ω; simp [τ, ← Nat.cast_add]
    rw [h1]; exact (hτ s).measurableSet_eq n
  have h_inter_slice : ∀ s : ℕ, ∀ A : Set Ω, MeasurableSet[shiftedFiltration 𝒢 hT₁ s] A →
      ∀ n : ℕ, MeasurableSet[𝒢 n] (A ∩ {ω | T₁ ω + s = n}) := fun s A hA n ↦ by
    change MeasurableSet[(hτ s).measurableSpace] A at hA
    have h_eq : A ∩ {ω | T₁ ω + s = n} = (A ∩ {ω | τ s ω ≤ n}) ∩ {ω | T₁ ω + s = n} := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, τ, ← Nat.cast_add]
      exact ⟨fun ⟨ha, hsn⟩ ↦ ⟨⟨ha, WithTop.coe_le_coe.mpr hsn.le⟩, hsn⟩,
        fun ⟨⟨ha, _⟩, hsn⟩ ↦ ⟨ha, hsn⟩⟩
    rw [h_eq]; exact ((((hτ s).measurableSet A).mp hA).2 n).inter (h_eq_slice s n)
  have hchan_meas : ∀ s, Measurable[shiftedFiltration 𝒢 hT₁ (s + 1)] (chan s) := fun s ↦ by
    have h_meas_b :
        ∀ b : Bool, MeasurableSet[shiftedFiltration 𝒢 hT₁ (s + 1)] (chan s ⁻¹' {b}) := fun b ↦ by
      rw [shiftedFiltration_apply, (hτ (s + 1)).measurableSet]; refine ⟨?_, fun n ↦ ?_⟩
      · have hpre : chan s ⁻¹' {b} = ⋃ k : ℕ, ({ω | T₁ ω + s = k} ∩ {ω | cGlobal k ω = b}) := by
          ext ω; simp only [chan, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
            Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · intro h; exact ⟨T₁ ω + s, rfl, h⟩
          · rintro ⟨k, hk, h⟩; exact hk ▸ h
        rw [hpre]; exact MeasurableSet.iUnion fun k ↦ (le_iSup 𝒢 k _ (h_eq_slice s k)).inter
          (le_iSup 𝒢 (k + 1) _ ((hc_meas k) (measurableSet_singleton b)))
      · have hpre_n : (chan s ⁻¹' {b}) ∩ {ω | τ (s + 1) ω ≤ (n : WithTop ℕ)} =
            ⋃ k ∈ Finset.range n,
              ({ω | T₁ ω + s = k} ∩ {ω | cGlobal k ω = b} ∩
                {ω | τ (s + 1) ω ≤ (n : WithTop ℕ)}) := by
          ext ω; simp only [chan, τ, ← Nat.cast_add, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hb, hle⟩
            have hle' : T₁ ω + (s + 1) ≤ n := WithTop.coe_le_coe.mp hle
            exact ⟨T₁ ω + s, by omega, ⟨rfl, hb⟩, hle⟩
          · rintro ⟨k, _, ⟨hk, hb⟩, hle⟩; exact ⟨hk ▸ hb, hle⟩
        exact hpre_n.symm ▸ Finset.measurableSet_biUnion (Finset.range n) fun k hk ↦ by
          rw [Finset.mem_range] at hk
          exact MeasurableSet.inter (MeasurableSet.inter (𝒢.mono hk.le _ (h_eq_slice s k))
            (𝒢.mono hk _ ((hc_meas k) (measurableSet_singleton b))))
            ((hτ (s + 1)).measurableSet_le n)
    intro U _; rw [← Set.biUnion_of_singleton U, Set.preimage_iUnion₂]
    exact MeasurableSet.biUnion (Set.to_countable U) fun b _ ↦ h_meas_b b
  have h_inter_formula : ∀ s (U : Set Bool) A, MeasurableSet[shiftedFiltration 𝒢 hT₁ s] A →
      P (chan s ⁻¹' U ∩ A) = bernoulliMeasure true false ρ U * P A := fun s U A hA ↦ by
    have hS_meas : MeasurableSet (chan s ⁻¹' U) :=
      (shiftedFiltration 𝒢 hT₁).le (s + 1) _ ((hchan_meas s) .of_discrete)
    have hA_meas : MeasurableSet A := (shiftedFiltration 𝒢 hT₁).le s _ hA
    have hU_meas : MeasurableSet U := .of_discrete
    have h_prod : ∀ n, P ((chan s ⁻¹' U ∩ A) ∩ {ω | T₁ ω + s = n}) =
        bernoulliMeasure true false ρ U * P (A ∩ {ω | T₁ ω + s = n}) := fun n ↦ by
      have heq : (chan s ⁻¹' U ∩ A) ∩ {ω | T₁ ω + s = n} =
          (cGlobal n ⁻¹' U) ∩ (A ∩ {ω | T₁ ω + s = n}) := by
        ext ω; simp only [chan, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨hU, hA⟩, hn⟩ ↦ ⟨hn ▸ hU, hA, hn⟩, fun ⟨hU, hA, hn⟩ ↦ ⟨⟨hn ▸ hU, hA⟩, hn⟩⟩
      have hcn : P (cGlobal n ⁻¹' U) = bernoulliMeasure true false ρ U :=
        (hc_law n).measure_eq hU_meas
      rw [heq, ((hc_indep n).indepSet_of_measurableSet ⟨U, hU_meas, rfl⟩
        (h_inter_slice s A hA n)).measure_inter_eq_mul, hcn]
    calc P (chan s ⁻¹' U ∩ A)
        = ∑' n : ℕ, P ((chan s ⁻¹' U ∩ A) ∩ {ω | T₁ ω + s = n}) :=
            measure_iUnion_nat_slice P (fun ω ↦ T₁ ω + s)
              (fun n ↦ 𝒢.le n _ (h_eq_slice s n)) (hS_meas.inter hA_meas)
      _ = ∑' n : ℕ, bernoulliMeasure true false ρ U * P (A ∩ {ω | T₁ ω + s = n}) := by
          simp_rw [h_prod]
      _ = bernoulliMeasure true false ρ U * ∑' n : ℕ, P (A ∩ {ω | T₁ ω + s = n}) :=
          ENNReal.tsum_mul_left
      _ = bernoulliMeasure true false ρ U * P A := by
          rw [← measure_iUnion_nat_slice P (fun ω ↦ T₁ ω + s)
            (fun n ↦ 𝒢.le n _ (h_eq_slice s n)) hA_meas]
  have hchan_law : ∀ s, HasLaw (chan s) (bernoulliMeasure true false ρ) P := fun s ↦
    ⟨((hchan_meas s).mono ((shiftedFiltration 𝒢 hT₁).le (s + 1)) le_rfl).aemeasurable,
      Measure.ext fun U _ ↦ by
        rw [Measure.map_apply
          ((hchan_meas s).mono ((shiftedFiltration 𝒢 hT₁).le (s + 1)) le_rfl) .of_discrete]
        simpa using h_inter_formula s U Set.univ MeasurableSet.univ⟩
  have hchan_indep :
      ∀ s, Indep (MeasurableSpace.comap (chan s) inferInstance) (shiftedFiltration 𝒢 hT₁ s) P := by
    intro s; rw [indep_iff_forall_indepSet]; rintro S A ⟨U, _, rfl⟩ hA
    have hU_meas : MeasurableSet U := .of_discrete
    have hcn : P (chan s ⁻¹' U) = bernoulliMeasure true false ρ U :=
      (hchan_law s).measure_eq hU_meas
    rw [indepSet_iff_measure_inter_eq_mul ((shiftedFiltration 𝒢 hT₁).le (s + 1) _
        ((hchan_meas s) hU_meas)) ((shiftedFiltration 𝒢 hT₁).le s _ hA) (μ := P),
      h_inter_formula s U A hA, hcn]
  exact ⟨hchan_meas, hchan_indep, hchan_law⟩

/-- Post-stopping-time bounded-threshold renewal concentration. -/
theorem bounded_threshold_renewal_tail_stoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) {cGlobal : ℕ → Ω → Bool}
    (hc_meas : ∀ t, Measurable[𝒢 (t + 1)] (cGlobal t))
    (hc_indep : ∀ t, Indep (MeasurableSpace.comap (cGlobal t) inferInstance) (𝒢 t) P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc_law : ∀ t, HasLaw (cGlobal t) (bernoulliMeasure true false ⟨ρ, ⟨hρ0.le, hρ1⟩⟩) P)
    {T₁ : Ω → ℕ} (hT₁ : IsStoppingTime 𝒢 (fun ω ↦ (T₁ ω : WithTop ℕ))) {active : ℕ → Ω → Bool}
    (hact_meas : ∀ s, Measurable[(hT₁.add_const' s).measurableSpace] (active s)) (m K : ℕ)
    (hwait : ∀ ω s, renewalCount (fun u ↦ active u ω) (fun u ↦ cGlobal (T₁ ω + u) ω) s < K →
      active s ω = false →
      passiveWaitSinceLast (fun u ↦ active u ω) (fun u ↦ cGlobal (T₁ ω + u) ω) s < m)
    {T : ℕ} (hT : 2 ≤ T)
    {t' : ℕ} (ht' : (K : ℝ) * (m + 2 / ρ) + (4 / ρ ^ 2) * Real.log T + 1 ≤ t')
    {E₀ : Set Ω} (hE₀ : MeasurableSet[hT₁.measurableSpace] E₀) :
    P.real (E₀ ∩
        {ω | renewalCount (fun u ↦ active u ω) (fun u ↦ cGlobal (T₁ ω + u) ω) t' < K}) ≤
      P.real E₀ * (2 / (T : ℝ) ^ 2) := by
  obtain ⟨hchan_meas, hchan_indep, hchan_law⟩ :=
    shifted_stoppingTime_channel_indep 𝒢 hc_meas hc_indep hc_law hT₁
  have hact_meas' : ∀ s, Measurable[shiftedFiltration 𝒢 hT₁ s] (active s) := fun s ↦ by
    rw [shiftedFiltration_apply]; exact hact_meas s
  have hE₀' : MeasurableSet[shiftedFiltration 𝒢 hT₁ 0] E₀ := by
    rw [shiftedFiltration_apply]
    have h0 : (fun ω ↦ (T₁ ω : WithTop ℕ) + ((0 : ℕ) : WithTop ℕ)) =
        fun ω ↦ (T₁ ω : WithTop ℕ) := by ext ω; simp
    convert hE₀ using 2
  exact bounded_threshold_renewal_tail_cond (shiftedFiltration 𝒢 hT₁) hchan_meas hchan_indep
    hρ0 hρ1 hchan_law hact_meas' m K hwait hT ht' hE₀'

/-- Quadratic square-root bound: `(a / 2) * t - (b ^ 2 / (2 * a)) * L ≤ a * t - b * √(t * L)`. -/
theorem quadratic_sqrt_threshold_ge {a t L : ℝ} (b : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (hL : 0 ≤ L) :
    (a / 2) * t - (b ^ 2 / (2 * a)) * L ≤ a * t - b * Real.sqrt (t * L) := by
  have hsq : 0 ≤ (Real.sqrt (a * t) - b * Real.sqrt L / Real.sqrt a) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt (a * t) * (b * Real.sqrt L / Real.sqrt a) = b * Real.sqrt (t * L) := by
    rw [Real.sqrt_mul ha.le t, Real.sqrt_mul' t hL]
    have ha_sqrt_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'; field_simp
  have hexp : (Real.sqrt (a * t) - b * Real.sqrt L / Real.sqrt a) ^ 2 =
      a * t - 2 * (b * Real.sqrt (t * L)) + (b ^ 2 / a) * L := by
    calc (Real.sqrt (a * t) - b * Real.sqrt L / Real.sqrt a) ^ 2
        = Real.sqrt (a * t) ^ 2 - 2 * (Real.sqrt (a * t) * (b * Real.sqrt L / Real.sqrt a)) +
            b ^ 2 * Real.sqrt L ^ 2 / (Real.sqrt a * Real.sqrt a) := by ring
      _ = a * t - 2 * (b * Real.sqrt (t * L)) + (b ^ 2 / a) * L := by
          rw [Real.sq_sqrt (mul_nonneg ha.le ht), hprod, Real.sq_sqrt hL,
            Real.mul_self_sqrt ha.le]; ring
  linarith [show a * t - 2 * (b * Real.sqrt (t * L)) + (b ^ 2 / a) * L =
    2 * ((a * t - b * Real.sqrt (t * L)) - ((a / 2) * t - (b ^ 2 / (2 * a)) * L)) by ring]

/-- Algebraic linear-in-`log T` threshold implication. -/
theorem exists_time_threshold_linear_log {a d e : ℝ} (b : ℝ) (ha : 0 < a) (hd : 0 ≤ d)
    (he : 0 ≤ e) : ∃ C ≥ 0, ∀ T : ℕ, 2 ≤ T → ∀ t : ℝ,
      C * Real.log T ≤ t → d * Real.log T + e ≤ a * t - b * Real.sqrt (t * Real.log T) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨b ^ 2 / a ^ 2 + 2 * d / a + 2 * e / (a * Real.log 2), by positivity, fun T hT t ht ↦ ?_⟩
  have hlog2_le : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le hlog2_pos hlog2_le
  have he_term : 2 * e / a ≤ (2 * e / (a * Real.log 2)) * Real.log T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos ha hlog2_pos)]
    calc (2 * e / a) * (a * Real.log 2) = 2 * e * Real.log 2 := by field_simp
      _ ≤ 2 * e * Real.log T := mul_le_mul_of_nonneg_left hlog2_le (by positivity)
  have h1 : (b ^ 2 / a ^ 2 + 2 * d / a) * Real.log T + 2 * e / a ≤ t := by
    calc (b ^ 2 / a ^ 2 + 2 * d / a) * Real.log T + 2 * e / a
        ≤ (b ^ 2 / a ^ 2 + 2 * d / a + 2 * e / (a * Real.log 2)) * Real.log T := by linarith
      _ ≤ t := ht
  have h2 : d * Real.log T + e ≤ (a / 2) * t - (b ^ 2 / (2 * a)) * Real.log T := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a / 2)
    have hid : (a / 2) * ((b ^ 2 / a ^ 2 + 2 * d / a) * Real.log T + 2 * e / a) =
        (b ^ 2 / (2 * a)) * Real.log T + d * Real.log T + e := by field_simp
    linarith
  exact h2.trans (quadratic_sqrt_threshold_ge b ha (le_trans (by positivity) ht) hlogT_pos.le)

/-- Explicit `O(log T)` time threshold dominating the bounded-threshold renewal condition. -/
theorem exists_renewal_log_threshold {ρ : ℝ} (hρ0 : 0 < ρ) (m : ℕ) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) : ∃ C ≥ 0, ∀ T : ℕ, 2 ≤ T → ∀ K : ℕ, (K : ℝ) ≤ α * Real.log T + β →
      (K : ℝ) * (m + 2 / ρ) + (4 / ρ ^ 2) * Real.log T + 1 ≤ C * Real.log T := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let w : ℝ := (m : ℝ) + 2 / ρ
  refine ⟨α * w + 4 / ρ ^ 2 + (β * w + 1) / Real.log 2, by positivity, fun T hT K hK ↦ ?_⟩
  have hlog2_le : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT)
  have h1 : β * w + 1 ≤ ((β * w + 1) / Real.log 2) * Real.log T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left hlog2_le (by positivity)
  calc (K : ℝ) * w + (4 / ρ ^ 2) * Real.log T + 1
      ≤ (α * Real.log T + β) * w + (4 / ρ ^ 2) * Real.log T + 1 := by gcongr
    _ ≤ (α * w + 4 / ρ ^ 2 + (β * w + 1) / Real.log 2) * Real.log T := by linarith

/-- Logarithmic-horizon renewal concentration. -/
theorem bounded_threshold_renewal_tail_log {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {chan : ℕ → Ω → Bool}
    (hchan_meas : ∀ s, Measurable[ℱ (s + 1)] (chan s))
    (hchan_indep : ∀ s, Indep (MeasurableSpace.comap (chan s) inferInstance) (ℱ s) P)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hchan_law : ∀ s, HasLaw (chan s) (bernoulliMeasure true false ⟨ρ, ⟨hρ0.le, hρ1⟩⟩) P)
    {active : ℕ → Ω → Bool} (hact_meas : ∀ s, Measurable[ℱ s] (active s))
    (m : ℕ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∃ C ≥ 0, ∀ T K t' : ℕ, 2 ≤ T → (K : ℝ) ≤ α * Real.log T + β → C * Real.log T ≤ t' →
      (∀ ω s, renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) s < K → active s ω = false →
        passiveWaitSinceLast (fun u ↦ active u ω) (fun u ↦ chan u ω) s < m) →
      P.real {ω | renewalCount (fun u ↦ active u ω) (fun u ↦ chan u ω) t' < K} ≤
        2 / (T : ℝ) ^ 2 := by
  obtain ⟨C, hC_nn, hC⟩ := exists_renewal_log_threshold hρ0 m hα hβ
  exact ⟨C, hC_nn, fun T K t' hT hK ht' hwait ↦
    bounded_threshold_renewal_tail ℱ hchan_meas hchan_indep hρ0 hρ1 hchan_law
      hact_meas m K hwait hT ((hC T hT K hK).trans ht')⟩

end RenewalConcentration

end Papers.arxiv_2210_09681
