module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v2), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Renewal.Count

import PaperLib.Probability.CentralLimitTheorem.AnscombeRenyi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.StrongLaw
import Papers.arxiv_2209_08657.Hoeffding
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.StrongLaw

/-!
# Continuous-Time Regenerative Processes and Limit Theorems

Continuous-time regenerative processes, renewal-reward strong law of large numbers
(Proposition 2.1), and central limit theorem (Proposition 2.2, with Smith's 1955 centered variance
and a counterexample to the uncentered verbatim variance formula) for Owen Shen,
*Online Regenerative Learning* (`arXiv:2209.08657v2`).

## Main declarations

- `Papers.«arxiv-2209.08657».ContinuousRegenerativeProcess`: continuous-time regenerative process
  with initial delay `T₀`, nonnegative cycle lengths `τ_k`, and i.i.d. triples `(τ_k, R_k, A_k)`.
- `Papers.«arxiv-2209.08657».ContinuousRegenerativeProcess.cycleTime`, `cycleIntegral`,
  `cycleAbsIntegral`, `renewalCount`, `cycleMean`, `cycleIntegral_bounds`.
- `Papers.«arxiv-2209.08657».regen_lln_continuous`: strong law of large numbers (Proposition 2.1).
- `Papers.«arxiv-2209.08657».regen_clt_continuous`: central limit theorem (Proposition 2.2,
  Smith 1955 normalization and centered variance `Var[R₀ - α τ₀] / E[τ₀]`).
- `Papers.«arxiv-2209.08657».not_regen_clt_continuous_verbatim`: counterexample to the verbatim
  Proposition 2.2 uncentered variance formula.

## Source correspondence

- `main.tex` (`arXiv:2209.08657v2`):
  Section 2, Proposition 2.1 (L260–268: `regen_lln_continuous`) and Proposition 2.2
  (L270–281: `regen_clt_continuous`, `not_regen_clt_continuous_verbatim`).

## Formalization notes

See `Papers/arxiv-2209.08657/README.md` (`## Formalization Notes`) and
`not_regen_clt_continuous_verbatim`: Proposition 2.2 (`main.tex:270-281`, `arXiv:2209.08657v2`)
states an uncentered variance `Var[R₀] / E[τ₀]` rather than Smith's centered variance
`Var[R₀ - α τ₀] / E[τ₀]`, and inserts an extraneous `t⁻¹` inside the parentheses on the
left-hand side.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability (arrival arrival_def arrival_succ arrival_renewalCountNat_le
  lt_arrival_renewalCountNat_succ measurable_arrival renewalCountNat renewalCountNat_def
  ae_tendsto_renewalCountNat_div ae_tendsto_arrival_atTop iIndepFun_eval_infinitePi)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2209_08657

/-- A continuous-time regenerative process `(X, f)` on `(Ω, μ)` with initial delay `T₀`,
nonnegative cycle lengths `τ_k`, and i.i.d. cycle triples `(τ_k, R_k, A_k)`. -/
@[ext]
structure ContinuousRegenerativeProcess {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℝ → Ω → α) (f : α → ℝ) where
  /-- Initial regeneration delay `T₀`. -/
  initialDelay : Ω → ℝ≥0
  /-- Inter-regeneration cycle lengths `τ_k = T_{k+1} - T_k`. -/
  cycleLen : ℕ → Ω → ℝ≥0
  /-- Measurability of `T₀`. -/
  measurable_initialDelay : Measurable initialDelay
  /-- Measurability of each `τ_k`. -/
  measurable_cycleLen : ∀ k, Measurable (cycleLen k)
  /-- Joint measurability of `(ω, s) ↦ f (X s ω)`. -/
  measurable_eval : Measurable (fun p : Ω × ℝ ↦ f (X p.2 p.1))
  /-- Pathwise interval integrability of `s ↦ f (X s ω)` on `[0, t]` for `t ≥ 0`. -/
  intervalIntegrable_eval : ∀ ω (t : ℝ), 0 ≤ t → IntervalIntegrable (fun s ↦ f (X s ω)) volume 0 t
  /-- Cycle triples `(τ_k, R_k, A_k)` are mutually independent. -/
  iIndepFun_cycle : iIndepFun
    (fun k ω ↦ (cycleLen k ω,
      ∫ s in (initialDelay ω : ℝ) + (arrival cycleLen k ω : ℝ)..
        (initialDelay ω : ℝ) + (arrival cycleLen (k + 1) ω : ℝ), f (X s ω),
      ∫ s in (initialDelay ω : ℝ) + (arrival cycleLen k ω : ℝ)..
        (initialDelay ω : ℝ) + (arrival cycleLen (k + 1) ω : ℝ), |f (X s ω)|)) μ
  /-- Cycle triples `(τ_k, R_k, A_k)` are identically distributed. -/
  identDistrib_cycle : ∀ k, IdentDistrib
    (fun ω ↦ (cycleLen k ω,
      ∫ s in (initialDelay ω : ℝ) + (arrival cycleLen k ω : ℝ)..
        (initialDelay ω : ℝ) + (arrival cycleLen (k + 1) ω : ℝ), f (X s ω),
      ∫ s in (initialDelay ω : ℝ) + (arrival cycleLen k ω : ℝ)..
        (initialDelay ω : ℝ) + (arrival cycleLen (k + 1) ω : ℝ), |f (X s ω)|))
    (fun ω ↦ (cycleLen 0 ω,
      ∫ s in (initialDelay ω : ℝ) + (arrival cycleLen 0 ω : ℝ)..
        (initialDelay ω : ℝ) + (arrival cycleLen 1 ω : ℝ), f (X s ω),
      ∫ s in (initialDelay ω : ℝ) + (arrival cycleLen 0 ω : ℝ)..
        (initialDelay ω : ℝ) + (arrival cycleLen 1 ω : ℝ), |f (X s ω)|)) μ μ

namespace ContinuousRegenerativeProcess

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → α} {f : α → ℝ}
  (P : ContinuousRegenerativeProcess μ X f)

/-- The `k`-th regeneration epoch `T_k = T₀ + ∑ j < k, τ_j`. -/
def cycleTime (k : ℕ) (ω : Ω) : ℝ := (P.initialDelay ω : ℝ) + (arrival P.cycleLen k ω : ℝ)

lemma cycleTime_def (k : ℕ) (ω : Ω) :
    P.cycleTime k ω = (P.initialDelay ω : ℝ) + (arrival P.cycleLen k ω : ℝ) := by rfl

/-- Cycle integral `R_k = ∫_{T_k}^{T_{k+1}} f (X(s)) ds`. -/
def cycleIntegral (k : ℕ) (ω : Ω) : ℝ := ∫ s in P.cycleTime k ω..P.cycleTime (k + 1) ω, f (X s ω)

lemma cycleIntegral_def (k : ℕ) (ω : Ω) :
    P.cycleIntegral k ω = ∫ s in P.cycleTime k ω..P.cycleTime (k + 1) ω, f (X s ω) := by rfl

/-- Cycle absolute integral `A_k = ∫_{T_k}^{T_{k+1}} |f (X(s))| ds`. -/
def cycleAbsIntegral (k : ℕ) (ω : Ω) : ℝ :=
  ∫ s in P.cycleTime k ω..P.cycleTime (k + 1) ω, |f (X s ω)|

lemma cycleAbsIntegral_def (k : ℕ) (ω : Ω) :
    P.cycleAbsIntegral k ω = ∫ s in P.cycleTime k ω..P.cycleTime (k + 1) ω, |f (X s ω)| := by rfl

/-- Natural-valued renewal count `N(t) = renewalCountNat τ (t.toNNReal - T₀)`. -/
def renewalCount (t : ℝ) (ω : Ω) : ℕ :=
  renewalCountNat P.cycleLen (t.toNNReal - P.initialDelay ω) ω

lemma renewalCount_def (t : ℝ) (ω : Ω) :
    P.renewalCount t ω = renewalCountNat P.cycleLen (t.toNNReal - P.initialDelay ω) ω := by rfl

/-- Cycle mean reward rate `α = E[R₀] / E[τ₀]`. -/
def cycleMean : ℝ := (∫ ω, P.cycleIntegral 0 ω ∂μ) / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)

lemma cycleMean_def :
    P.cycleMean = (∫ ω, P.cycleIntegral 0 ω ∂μ) / (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) := by rfl

@[simp] lemma cycleTime_zero (ω : Ω) : P.cycleTime 0 ω = (P.initialDelay ω : ℝ) := by
  simp [cycleTime_def]

lemma cycleTime_succ (k : ℕ) (ω : Ω) :
    P.cycleTime (k + 1) ω = P.cycleTime k ω + (P.cycleLen k ω : ℝ) := by
  simp [cycleTime_def, arrival_succ, add_assoc]

lemma cycleTime_nonneg (k : ℕ) (ω : Ω) : 0 ≤ P.cycleTime k ω := by
  simp only [cycleTime_def]; positivity

lemma cycleTime_le_succ (k : ℕ) (ω : Ω) : P.cycleTime k ω ≤ P.cycleTime (k + 1) ω := by
  rw [cycleTime_succ]; exact le_add_of_nonneg_right (P.cycleLen k ω).coe_nonneg

private lemma measurable_intervalIntegral_fn {g : ℝ → Ω → ℝ}
    (hg : Measurable (fun p : Ω × ℝ ↦ g p.2 p.1)) {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun ω ↦ ∫ s in a ω..b ω, g s ω) := by
  have hIoc (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) :
      Measurable (fun ω ↦ ∫ s in Set.Ioc (u ω) (v ω), g s ω) := by
    classical
    have hsm : StronglyMeasurable (fun p : Ω × ℝ ↦
        if u p.1 < p.2 ∧ p.2 ≤ v p.1 then g p.2 p.1 else 0) :=
      (Measurable.ite ((measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hv.comp measurable_fst))) hg
        measurable_const).stronglyMeasurable
    rw [show (fun ω ↦ ∫ s in Set.Ioc (u ω) (v ω), g s ω) =
        fun ω ↦ ∫ s, (if u ω < s ∧ s ≤ v ω then g s ω else 0) ∂volume from funext fun ω ↦ by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; ext s; simp [Set.indicator, Set.mem_Ioc]]
    exact (hsm.integral_prod_right' (ν := volume)).measurable
  exact (hIoc a b ha hb).sub (hIoc b a hb ha)

@[fun_prop] lemma measurable_cycleTime (k : ℕ) : Measurable (P.cycleTime k) :=
  (measurable_coe_nnreal_real.comp P.measurable_initialDelay).add
    (measurable_coe_nnreal_real.comp (measurable_arrival P.measurable_cycleLen k))

@[fun_prop] lemma measurable_cycleIntegral (k : ℕ) : Measurable (P.cycleIntegral k) :=
  measurable_intervalIntegral_fn P.measurable_eval
    (P.measurable_cycleTime k) (P.measurable_cycleTime (k + 1))

@[fun_prop] lemma measurable_cycleAbsIntegral (k : ℕ) : Measurable (P.cycleAbsIntegral k) :=
  measurable_intervalIntegral_fn (continuous_abs.measurable.comp P.measurable_eval)
    (P.measurable_cycleTime k) (P.measurable_cycleTime (k + 1))

lemma measurable_renewalCount (t : ℝ) : Measurable (P.renewalCount t) := by
  classical
  have hm : Measurable (fun ω ↦
      TauCeti.Probability.renewalCount P.cycleLen (t.toNNReal - P.initialDelay ω) ω) := by
    simp only [funext fun ω ↦
      TauCeti.Probability.renewalCount_def P.cycleLen (t.toNNReal - P.initialDelay ω) ω]
    exact Measurable.tsum fun n ↦ Measurable.ite (measurableSet_le
      (measurable_arrival P.measurable_cycleLen (n + 1))
      (measurable_const.sub P.measurable_initialDelay)) measurable_const measurable_const
  simp only [funext fun ω ↦ P.renewalCount_def t ω, funext fun ω ↦
    renewalCountNat_def P.cycleLen (t.toNNReal - P.initialDelay ω) ω]
  exact Measurable.ite (measurableSet_tendsto atTop (measurable_arrival P.measurable_cycleLen))
    hm.ennreal_toReal.nat_floor measurable_const

include P in
lemma intervalIntegrable_on (ω : Ω) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ f (X s ω)) volume a b :=
  (P.intervalIntegrable_eval ω b (ha.trans hab)).mono_set (Set.uIcc_subset_uIcc
    (by rw [Set.uIcc_of_le (ha.trans hab)]; exact ⟨ha, hab⟩) Set.right_mem_uIcc)

private lemma nnreal_coe_sub_toNNReal {x : ℝ≥0} {t : ℝ} (ht : (x : ℝ) ≤ t) :
    ((t.toNNReal - x : ℝ≥0) : ℝ) = t - (x : ℝ) := by
  have ht0 : 0 ≤ t := x.coe_nonneg.trans ht
  rw [NNReal.coe_sub ((NNReal.coe_le_coe).mp (by rwa [Real.coe_toNNReal t ht0])),
    Real.coe_toNNReal t ht0]

lemma cycleTime_renewalCount_le {ω : Ω} {t : ℝ}
    (hω : Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop) (ht : (P.initialDelay ω : ℝ) ≤ t) :
    P.cycleTime (P.renewalCount t ω) ω ≤ t ∧ t < P.cycleTime (P.renewalCount t ω + 1) ω := by
  have hle := arrival_renewalCountNat_le hω (t.toNNReal - P.initialDelay ω)
  have hlt := lt_arrival_renewalCountNat_succ hω (t.toNNReal - P.initialDelay ω)
  rw [← NNReal.coe_le_coe, nnreal_coe_sub_toNNReal ht] at hle
  rw [← NNReal.coe_lt_coe, nnreal_coe_sub_toNNReal ht] at hlt
  rw [cycleTime_def, cycleTime_def, P.renewalCount_def t ω]; exact ⟨by linarith, by linarith⟩

lemma integral_zero_to_eq_split {ω : Ω} {t : ℝ}
    (hω : Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop) (ht : (P.initialDelay ω : ℝ) ≤ t) :
    ∫ s in (0 : ℝ)..t, f (X s ω) = (∫ s in (0 : ℝ)..(P.initialDelay ω : ℝ), f (X s ω)) +
      (∑ k ∈ Finset.range (P.renewalCount t ω), P.cycleIntegral k ω) +
      ∫ s in P.cycleTime (P.renewalCount t ω) ω..t, f (X s ω) := by
  have hcyc (n : ℕ) : ∫ s in P.cycleTime 0 ω..P.cycleTime n ω, f (X s ω) =
      ∑ k ∈ Finset.range n, P.cycleIntegral k ω := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, P.cycleIntegral_def m ω]
      exact (intervalIntegral.integral_add_adjacent_intervals (P.intervalIntegrable_on ω
        (P.cycleTime_nonneg 0 ω) (monotone_nat_of_le_succ (fun k ↦ P.cycleTime_le_succ k ω)
          (Nat.zero_le m))) (P.intervalIntegrable_on ω (P.cycleTime_nonneg m ω)
          (P.cycleTime_le_succ m ω))).symm
  have hN := (P.cycleTime_renewalCount_le hω ht).1
  have h0N : (P.initialDelay ω : ℝ) ≤ P.cycleTime (P.renewalCount t ω) ω := P.cycleTime_zero ω ▸
    monotone_nat_of_le_succ (fun k ↦ P.cycleTime_le_succ k ω) (Nat.zero_le _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (P.intervalIntegrable_on ω le_rfl
    (P.cycleTime_nonneg _ ω)) (P.intervalIntegrable_on ω (P.cycleTime_nonneg _ ω) hN),
    ← intervalIntegral.integral_add_adjacent_intervals (P.intervalIntegrable_on ω le_rfl
    (P.initialDelay ω).coe_nonneg) (P.intervalIntegrable_on ω (P.initialDelay ω).coe_nonneg h0N),
    ← P.cycleTime_zero ω, hcyc]

lemma integral_sub_const_zero_to_eq_split {ω : Ω} {t c : ℝ}
    (hω : Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop) (ht : (P.initialDelay ω : ℝ) ≤ t) :
    ∫ s in (0 : ℝ)..t, (f (X s ω) - c) =
      (∫ s in (0 : ℝ)..(P.initialDelay ω : ℝ), (f (X s ω) - c)) +
        (∑ k ∈ Finset.range (P.renewalCount t ω),
          (P.cycleIntegral k ω - c * (P.cycleLen k ω : ℝ))) +
        ∫ s in P.cycleTime (P.renewalCount t ω) ω..t, (f (X s ω) - c) := by
  have ht0 : 0 ≤ t := (P.initialDelay ω).coe_nonneg.trans ht
  have hN := (P.cycleTime_renewalCount_le hω ht).1
  rw [intervalIntegral.integral_sub (P.intervalIntegrable_on ω le_rfl ht0) intervalIntegrable_const,
    intervalIntegral.integral_sub (P.intervalIntegrable_on ω le_rfl (P.initialDelay ω).coe_nonneg)
      intervalIntegrable_const, intervalIntegral.integral_sub (P.intervalIntegrable_on ω
      (P.cycleTime_nonneg _ ω) hN) intervalIntegrable_const,
    P.integral_zero_to_eq_split hω ht, Finset.sum_sub_distrib, ← Finset.mul_sum,
    show ∑ k ∈ Finset.range (P.renewalCount t ω), (P.cycleLen k ω : ℝ) =
      P.cycleTime (P.renewalCount t ω) ω - (P.initialDelay ω : ℝ) by
      rw [P.cycleTime_def, arrival_def]; push_cast; ring]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

lemma cycleLen_iIndep : iIndepFun P.cycleLen μ :=
  P.iIndepFun_cycle.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst

lemma cycleLen_identDistrib (k : ℕ) : IdentDistrib (P.cycleLen k) (P.cycleLen 0) μ μ :=
  (P.identDistrib_cycle k).comp measurable_fst

lemma cycle_prob_zero_lt_one [IsProbabilityMeasure μ]
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) : μ {ω | P.cycleLen 0 ω = 0} < 1 := by
  refine lt_of_le_of_ne prob_le_one fun heq ↦ ?_
  have h0 : μ (P.cycleLen 0 ⁻¹' {0})ᶜ = 0 := by
    rw [prob_compl_eq_one_sub₀ ((P.measurable_cycleLen 0).nullMeasurable
      (measurableSet_singleton 0)), show P.cycleLen 0 ⁻¹' {0} = {ω | P.cycleLen 0 ω = 0} from rfl,
      heq, tsub_self]
  exact hτ_pos.ne' (integral_eq_zero_of_ae (ae_iff.mpr (measure_mono_null
    (fun _ hω ↦ by simpa using hω) h0)))

private lemma ae_tendsto_renewalCount_div [IsProbabilityMeasure μ]
    (_hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ ↦ (P.renewalCount t ω : ℝ) / t)
      atTop (𝓝 (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)⁻¹) := by
  have hdiv := ae_tendsto_renewalCountNat_div (fun _ _ hij ↦ P.cycleLen_iIndep.indepFun hij)
    P.cycleLen_identDistrib
  have hint_eq : ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ = (∫⁻ ω, (P.cycleLen 0 ω : ℝ≥0∞) ∂μ).toReal := by
    simpa only [ENNReal.ofReal_coe_nnreal] using integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (P.cycleLen 0 ω).coe_nonneg)
      (measurable_coe_nnreal_real.comp (P.measurable_cycleLen 0)).aestronglyMeasurable
  rw [ENNReal.toReal_inv, ← hint_eq] at hdiv
  filter_upwards [hdiv] with ω hω
  let u : ℝ → ℝ≥0 := fun t ↦ t.toNNReal - P.initialDelay ω
  have hu_top : Tendsto u atTop atTop := NNReal.tendsto_coe_atTop.mp (tendsto_atTop_mono' _
    ((eventually_ge_atTop (P.initialDelay ω : ℝ)).mono fun _ ht ↦ (nnreal_coe_sub_toNNReal ht).ge)
    (tendsto_atTop_add_const_right _ (-(P.initialDelay ω : ℝ)) tendsto_id))
  have hu_ratio : Tendsto (fun t : ℝ ↦ (u t : ℝ) / t) atTop (𝓝 1) := by
    refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds
      (x := (P.initialDelay ω : ℝ))).div_atTop tendsto_id) :
      Tendsto (fun t : ℝ ↦ 1 - (P.initialDelay ω : ℝ) / t) atTop (𝓝 1)).congr'
      ((eventually_ge_atTop (max 1 (P.initialDelay ω : ℝ))).mono fun t ht ↦ ?_)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans ht)
    change 1 - (P.initialDelay ω : ℝ) / t = (u t : ℝ) / t
    rw [nnreal_coe_sub_toNNReal ((le_max_right 1 _).trans ht), sub_div, div_self ht_pos.ne']
  have hmul := (hω.comp hu_top).mul hu_ratio; rw [mul_one] at hmul
  refine hmul.congr' ((eventually_gt_atTop (P.initialDelay ω : ℝ)).mono fun t ht ↦ ?_)
  have hu_pos : (0 : ℝ) < (u t : ℝ) := by rw [nnreal_coe_sub_toNNReal ht.le]; linarith
  simp only [Function.comp_apply, P.renewalCount_def t ω, u]; rw [div_mul_div_cancel₀ hu_pos.ne']

/-- Integrability, mean-range, and per-cycle interval bounds for a bounded continuous-time
regenerative process. -/
theorem cycleIntegral_bounds [IsProbabilityMeasure μ] {a b T : ℝ}
    (hf_mem : ∀ᵐ ω ∂μ, ∀ s ≥ 0, f (X s ω) ∈ Set.Icc a b)
    (hτ_le : ∀ k, ∀ᵐ ω ∂μ, (P.cycleLen k ω : ℝ) ≤ T)
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) :
    Integrable (P.cycleIntegral 0) μ ∧ P.cycleMean ∈ Set.Icc a b ∧
      ∀ k, ∀ᵐ ω ∂μ, P.cycleIntegral k ω ∈
        Set.Icc (a * (P.cycleLen k ω : ℝ)) (b * (P.cycleLen k ω : ℝ)) := by
  have hcyc (k : ℕ) : ∀ᵐ ω ∂μ, P.cycleIntegral k ω ∈
      Set.Icc (a * (P.cycleLen k ω : ℝ)) (b * (P.cycleLen k ω : ℝ)) := by
    filter_upwards [hf_mem] with ω hω
    have hle := P.cycleTime_le_succ k ω
    have hint := P.intervalIntegrable_on ω (P.cycleTime_nonneg k ω) hle
    have hc (c : ℝ) : ∫ _ in P.cycleTime k ω..P.cycleTime (k + 1) ω, c =
        c * (P.cycleLen k ω : ℝ) := by simp [P.cycleTime_succ k ω, mul_comm]
    exact ⟨hc a ▸ intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
        fun s hs ↦ (hω s ((P.cycleTime_nonneg k ω).trans hs.1)).1,
      hc b ▸ intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
        fun s hs ↦ (hω s ((P.cycleTime_nonneg k ω).trans hs.1)).2⟩
  have hR_int : Integrable (P.cycleIntegral 0) μ := Integrable.of_mem_Icc (-max |a| |b| * T)
    (max |a| |b| * T) (P.measurable_cycleIntegral 0).aemeasurable <| by
      filter_upwards [hcyc 0, hτ_le 0] with ω hω hτω
      have haM : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
      have hbM : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
      have hM : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
      exact ⟨by nlinarith [hω.1, (P.cycleLen 0 ω).coe_nonneg],
        by nlinarith [hω.2, (P.cycleLen 0 ω).coe_nonneg]⟩
  have hτ_int : Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ := Integrable.of_mem_Icc 0 T
    (measurable_coe_nnreal_real.comp (P.measurable_cycleLen 0)).aemeasurable
    ((hτ_le 0).mono fun ω hω ↦ ⟨(P.cycleLen 0 ω).coe_nonneg, hω⟩)
  have ha_le : a * ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ ≤ ∫ ω, P.cycleIntegral 0 ω ∂μ := by
    simpa [integral_const_mul] using integral_mono_ae (hτ_int.const_mul a) hR_int
      ((hcyc 0).mono fun _ h ↦ h.1)
  have hb_le : ∫ ω, P.cycleIntegral 0 ω ∂μ ≤ b * ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ := by
    simpa [integral_const_mul] using integral_mono_ae hR_int (hτ_int.const_mul b)
      ((hcyc 0).mono fun _ h ↦ h.2)
  refine ⟨hR_int, ?_, hcyc⟩; rw [P.cycleMean_def]
  exact ⟨(le_div_iff₀ hτ_pos).mpr ha_le, (div_le_iff₀ hτ_pos).mpr hb_le⟩

end ContinuousRegenerativeProcess

private lemma continuous_tail_rem_abs_le {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℝ → Ω → α} {f : α → ℝ} (P : ContinuousRegenerativeProcess μ X f) {ω : Ω} {t c : ℝ}
    (hω : Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop) (ht : (P.initialDelay ω : ℝ) ≤ t) :
    |∫ s in P.cycleTime (P.renewalCount t ω) ω..t, (f (X s ω) - c)| ≤
      P.cycleAbsIntegral (P.renewalCount t ω) ω +
        |c| * (P.cycleLen (P.renewalCount t ω) ω : ℝ) := by
  have hbd := P.cycleTime_renewalCount_le hω ht
  have hi := P.intervalIntegrable_on ω (P.cycleTime_nonneg _ ω) hbd.1
  have hsub := intervalIntegral.integral_mono_on hbd.1
    (hi.sub (intervalIntegrable_const (c := c))).abs
    (hi.abs.add (intervalIntegrable_const (c := |c|))) fun s _ ↦ abs_sub _ _
  have hadd : ∫ s in P.cycleTime (P.renewalCount t ω) ω..t, (|f (X s ω)| + |c|) =
      (∫ s in P.cycleTime (P.renewalCount t ω) ω..t, |f (X s ω)|) +
        |c| * (t - P.cycleTime (P.renewalCount t ω) ω) := by
    rw [intervalIntegral.integral_add hi.abs intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hmono1 : ∫ s in P.cycleTime (P.renewalCount t ω) ω..t, |f (X s ω)| ≤
      P.cycleAbsIntegral (P.renewalCount t ω) ω := by
    rw [intervalIntegral.integral_of_le hbd.1, P.cycleAbsIntegral_def,
      intervalIntegral.integral_of_le (P.cycleTime_le_succ _ ω)]
    exact setIntegral_mono_set
      (P.intervalIntegrable_on ω (P.cycleTime_nonneg _ ω) (P.cycleTime_le_succ _ ω)).abs.1
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ hx ↦ Set.Ioc_subset_Ioc_right hbd.2.le hx)
  have hmono2 : t - P.cycleTime (P.renewalCount t ω) ω ≤
      (P.cycleLen (P.renewalCount t ω) ω : ℝ) := by
    linarith [hbd.2, P.cycleTime_succ (P.renewalCount t ω) ω]
  exact ((intervalIntegral.abs_integral_le_integral_abs hbd.1).trans (hsub.trans_eq hadd)).trans
    (add_le_add hmono1 (mul_le_mul_of_nonneg_left hmono2 (abs_nonneg _)))

/-- **Law of large numbers for continuous-time regenerative processes** (Proposition 2.1):
if `E[∫_{T₀}^{T₁} |f(X(s))| ds] < ∞` and `0 < E[τ₀] < ∞`, then
`(1 / t) ∫₀^t f(X(s)) ds → E[R₀] / E[τ₀]` almost surely as `t → ∞`. -/
theorem regen_lln_continuous {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → α} {f : α → ℝ}
    (P : ContinuousRegenerativeProcess μ X f) (hA_int : Integrable (P.cycleAbsIntegral 0) μ)
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t, f (X s ω))
      atTop (𝓝 P.cycleMean) := by
  have hR_int : Integrable (P.cycleIntegral 0) μ := hA_int.mono'
    (P.measurable_cycleIntegral 0).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs, P.cycleIntegral_def, P.cycleAbsIntegral_def] using
        intervalIntegral.abs_integral_le_integral_abs (P.cycleTime_le_succ 0 ω))
  have hae_arr := ae_tendsto_arrival_atTop P.cycleLen_iIndep P.cycleLen_identDistrib
    (P.cycle_prob_zero_lt_one hτ_pos)
  have hsl_R := ProbabilityTheory.strong_law_ae P.cycleIntegral hR_int (fun _ _ hij ↦
    (P.iIndepFun_cycle.comp (fun _ p ↦ p.2.1) fun _ ↦ measurable_snd.fst).indepFun hij)
    (fun k ↦ (P.identDistrib_cycle k).comp measurable_snd.fst)
  have hsl_A := ProbabilityTheory.strong_law_ae P.cycleAbsIntegral hA_int (fun _ _ hij ↦
    (P.iIndepFun_cycle.comp (fun _ p ↦ p.2.2) fun _ ↦ measurable_snd.snd).indepFun hij)
    (fun k ↦ (P.identDistrib_cycle k).comp measurable_snd.snd)
  filter_upwards [hae_arr, hsl_R, hsl_A, P.ae_tendsto_renewalCount_div hτ_pos]
    with ω hω_arr hω_R hω_A hω_N
  have hN_top : Tendsto (fun t : ℝ ↦ P.renewalCount t ω) atTop atTop := tendsto_natCast_atTop_iff.mp
    ((hω_N.pos_mul_atTop (inv_pos.mpr hτ_pos) tendsto_id).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by simp [div_mul_cancel₀ _ ht.ne']))
  have hmain : Tendsto (fun t : ℝ ↦ (1 / t) * ∑ k ∈ Finset.range (P.renewalCount t ω),
      P.cycleIntegral k ω) atTop (𝓝 P.cycleMean) := by
    rw [P.cycleMean_def, div_eq_inv_mul]
    refine (hω_N.mul (hω_R.comp hN_top)).congr'
      ((hN_top.eventually (eventually_gt_atTop 0)).mono fun t ht ↦ ?_)
    simp only [Function.comp_apply, one_div, smul_eq_mul]; rw [div_eq_mul_inv]
    field_simp [Nat.cast_ne_zero.mpr ht.ne']
  have hA_term : Tendsto (fun n : ℕ ↦ P.cycleAbsIntegral n ω / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds
        (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop) :
        Tendsto (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 1)).congr'
        ((eventually_gt_atTop 0).mono fun n hn ↦ by
          push_cast; field_simp [Nat.cast_ne_zero.mpr hn.ne'])
    have hsub := (h1.mul (hω_A.comp (tendsto_add_atTop_nat 1))).sub hω_A
    rw [one_mul, sub_self] at hsub
    refine hsub.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, smul_eq_mul, Finset.sum_range_succ, mul_add]
    field_simp [hn0, hn1]; ring
  have hrem_A : Tendsto (fun t : ℝ ↦ P.cycleAbsIntegral (P.renewalCount t ω) ω / t) atTop (𝓝 0) :=
    (zero_mul (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)⁻¹ ▸ (hA_term.comp hN_top).mul hω_N).congr'
      ((hN_top.eventually (eventually_gt_atTop 0)).mono fun t ht ↦ by
        simp only [Function.comp_apply]; rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr ht.ne')])
  have hrem_tot : Tendsto (fun t : ℝ ↦ ((∫ s in (0 : ℝ)..(P.initialDelay ω : ℝ), |f (X s ω)|) +
      P.cycleAbsIntegral (P.renewalCount t ω) ω) / t) atTop (𝓝 0) := by
    simpa [add_div] using (tendsto_const_nhds.div_atTop tendsto_id).add hrem_A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hmain.sub hrem_tot)
    (by simpa using hmain.add hrem_tot) ?_ ?_ <;>
  · filter_upwards [eventually_gt_atTop (max 0 (P.initialDelay ω : ℝ))] with t ht
    have ht_pos : 0 < t := lt_of_le_of_lt (le_max_left 0 _) ht
    have hT0_le : (P.initialDelay ω : ℝ) ≤ t := (le_max_right 0 _).trans ht.le
    have hI1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (P.initialDelay ω).coe_nonneg (f := fun s ↦ f (X s ω))
    have hI2 := by simpa using continuous_tail_rem_abs_le P (c := 0) hω_arr hT0_le
    have hdiff : |(1 / t) * (∫ s in (0 : ℝ)..t, f (X s ω)) -
        (1 / t) * ∑ k ∈ Finset.range (P.renewalCount t ω), P.cycleIntegral k ω| ≤
        ((∫ s in (0 : ℝ)..(P.initialDelay ω : ℝ), |f (X s ω)|) +
          P.cycleAbsIntegral (P.renewalCount t ω) ω) / t := by
      rw [P.integral_zero_to_eq_split hω_arr hT0_le, show (1 / t) *
          ((∫ s in (0 : ℝ)..(P.initialDelay ω : ℝ), f (X s ω)) +
            ∑ k ∈ Finset.range (P.renewalCount t ω), P.cycleIntegral k ω +
            ∫ s in P.cycleTime (P.renewalCount t ω) ω..t, f (X s ω)) -
          (1 / t) * ∑ k ∈ Finset.range (P.renewalCount t ω), P.cycleIntegral k ω =
          (1 / t) * ((∫ s in (0 : ℝ)..(P.initialDelay ω : ℝ), f (X s ω)) +
            ∫ s in P.cycleTime (P.renewalCount t ω) ω..t, f (X s ω)) by ring,
        abs_mul, abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hI1 hI2)) ht_pos.le
    simp only [one_div] at hdiff ⊢; rcases abs_le.mp hdiff with ⟨hl, hr⟩; linarith

private lemma tendstoInMeasure_stopped_rem_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} {N : ℝ → Ω → ℕ}
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (hZ_lp : MemLp (Z 0) 2 μ) (hZ_nn : ∀ k ω, 0 ≤ Z k ω)
    {r : ℝ} (hr : 0 < r) (hN : ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ ↦ (N t ω : ℝ) / t) atTop (𝓝 r))
    (hN_meas : ∀ t, Measurable (N t)) :
    TendstoInMeasure μ (fun (t : ℝ) ω ↦ (1 / Real.sqrt t) * Z (N t ω) ω) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  let m : ℝ → ℕ := fun t ↦ ⌈2 * r * t⌉₊ + 1
  have hZ2_int : Integrable (fun ω ↦ Z 0 ω ^ 2) μ := hZ_lp.integrable_sq
  have htop : Tendsto (fun t : ℝ ↦ ε * Real.sqrt t) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr'
      ((eventually_ge_atTop 0).mono fun t _ ↦ by simp [Real.sqrt_eq_rpow])).const_mul_atTop hε
  have htail_lim : Tendsto (fun t : ℝ ↦ ∫ ω in {ω | ε * Real.sqrt t ≤ Z 0 ω}, Z 0 ω ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun t : ℝ ↦
        ∫ ω, Set.indicator {ω | ε * Real.sqrt t ≤ Z 0 ω} (fun ω ↦ Z 0 ω ^ 2) ω ∂μ)
        atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) :=
      tendsto_integral_filter_of_dominated_convergence (fun ω ↦ Z 0 ω ^ 2)
        (Eventually.of_forall fun t ↦ hZ2_int.aestronglyMeasurable.indicator
          (measurableSet_le measurable_const (hZ_meas 0)))
        (Eventually.of_forall fun t ↦ Eventually.of_forall fun ω ↦ by
          by_cases hmem : ε * Real.sqrt t ≤ Z 0 ω
          · simp [Set.indicator_of_mem (show ω ∈ {ω | ε * Real.sqrt t ≤ Z 0 ω} from hmem)]
          · rw [Set.indicator_of_notMem (show ω ∉ {ω | ε * Real.sqrt t ≤ Z 0 ω} from hmem),
              norm_zero]
            positivity)
        hZ2_int (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr'
          ((htop.eventually_gt_atTop (Z 0 ω)).mono fun t ht ↦ by
            dsimp only; rw [Set.indicator_of_notMem (not_le.mpr ht)]))
    simpa [MeasureTheory.integral_indicator (measurableSet_le measurable_const (hZ_meas 0))]
      using hdom
  have hhi : Tendsto (fun t : ℝ ↦ 2 * r + 2 / t) atTop (𝓝 (2 * r)) := by
    simpa using (tendsto_const_nhds (x := 2 * r)).add
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
  have hfl : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 (2 * r)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := 2 * r)) hhi
      ?_ ?_ <;> filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    · rw [le_div_iff₀ ht]; exact (Nat.le_ceil _).trans (by dsimp [m]; exact_mod_cast Nat.le_succ _)
    · rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * r * t by positivity),
        show (m t : ℝ) = (⌈2 * r * t⌉₊ : ℝ) + 1 by simp [m]]
  have hprod_lim : Tendsto (fun t : ℝ ↦ ((m t : ℝ) / (ε ^ 2 * t)) *
      ∫ ω in {ω | ε * Real.sqrt t ≤ Z 0 ω}, Z 0 ω ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa [div_div, mul_comm (ε ^ 2) _] using (hfl.div_const (ε ^ 2)).mul htail_lim
  have hN_prob : Tendsto (fun t : ℝ ↦ μ.real {ω | m t ≤ N t ω}) atTop (𝓝 0) :=
    tendsto_measureReal_gt_zero (fun t ↦ measurableSet_le measurable_const (hN_meas t))
      (hN.mono fun ω hω ↦ ((hω.eventually (gt_mem_nhds (by linarith : r < 2 * r))).and
        (eventually_gt_atTop (0 : ℝ))).mono fun t ⟨ht, ht0⟩ ↦ not_le.mpr (by
          exact_mod_cast (by linarith [(div_lt_iff₀ ht0).mp ht, Nat.le_ceil (2 * r * t)] :
            (N t ω : ℝ) < (⌈2 * r * t⌉₊ : ℝ) + 1)))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hprod_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2)),
    hN_prob.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2))] with t ht_pos hprod_lt hN_lt
  have hsub : {ω | ε ≤ dist ((1 / Real.sqrt t) * Z (N t ω) ω) 0} ⊆
      {ω | m t ≤ N t ω} ∪ ⋃ k ∈ Finset.range (m t), {ω | ε * Real.sqrt t ≤ Z k ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, Set.mem_union, Set.mem_iUnion,
      Finset.mem_range] at hω ⊢
    by_cases hm_le : m t ≤ N t ω; · exact Or.inl hm_le
    refine Or.inr ⟨N t ω, not_le.mp hm_le, ?_⟩
    rwa [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hZ_nn _ _), one_div,
      inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr ht_pos)] at hω
  have hident_real (k : ℕ) :
      μ.real {ω | ε * Real.sqrt t ≤ Z k ω} = μ.real {ω | ε * Real.sqrt t ≤ Z 0 ω} := by
    simp only [Measure.real]
    congr 1
    exact (hZ_ident k).measure_mem_eq (measurableSet_Ici (a := ε * Real.sqrt t))
  have hunion : μ.real (⋃ k ∈ Finset.range (m t), {ω | ε * Real.sqrt t ≤ Z k ω}) ≤
      (m t : ℝ) * μ.real {ω | ε * Real.sqrt t ≤ Z 0 ω} :=
    (measureReal_biUnion_finset_le _ _).trans <| by
      rw [Finset.sum_congr rfl fun k _ ↦ hident_real k, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
  have hmarkov : (ε ^ 2 * t) * μ.real {ω | ε * Real.sqrt t ≤ Z 0 ω} ≤
      ∫ ω in {ω | ε * Real.sqrt t ≤ Z 0 ω}, Z 0 ω ^ 2 ∂μ := by
    simpa [Measure.real, mul_comm] using setIntegral_mono_on (integrable_const _)
      hZ2_int.integrableOn (measurableSet_le measurable_const (hZ_meas 0))
      fun ω (hω : ε * Real.sqrt t ≤ Z 0 ω) ↦ by
        rw [mul_comm, ← Real.sq_sqrt ht_pos.le, ← mul_pow]
        exact sq_le_sq' (by linarith [mul_nonneg hε.le (Real.sqrt_nonneg t), hZ_nn 0 ω]) hω
  have htail_bound : (m t : ℝ) * μ.real {ω | ε * Real.sqrt t ≤ Z 0 ω} ≤
      ((m t : ℝ) / (ε ^ 2 * t)) * ∫ ω in {ω | ε * Real.sqrt t ≤ Z 0 ω}, Z 0 ω ^ 2 ∂μ :=
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity : 0 < ε ^ 2 * t)).mpr hmarkov)
      (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- **Central limit theorem for continuous-time regenerative processes** (Proposition 2.2,
Smith 1955 normalization): under `Y_k = R_k - α * τ_k ∈ L²(μ)`, `A₀ ∈ L²(μ)`, and
`0 < E[τ₀] < ∞`, `(1 / √t) ∫₀^t (f(X(s)) - α) ds ⇒ N(0, Var[Y₀] / E[τ₀])` as `t → ∞`. -/
theorem regen_clt_continuous {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → α} {f : α → ℝ}
    (P : ContinuousRegenerativeProcess μ X f)
    (hY_lp : MemLp (fun ω ↦ P.cycleIntegral 0 ω - P.cycleMean * (P.cycleLen 0 ω : ℝ)) 2 μ)
    (hA_lp : MemLp (P.cycleAbsIntegral 0) 2 μ)
    (hτ_int : Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ)
    (hτ_pos : 0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) :
    TendstoInDistribution
      (fun (t : ℝ) ω ↦ (1 / Real.sqrt t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0
        ((Var[fun ω ↦ P.cycleIntegral 0 ω - P.cycleMean * (P.cycleLen 0 ω : ℝ); μ] /
          ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ).toNNReal)) := by
  let α_mean := P.cycleMean
  let Y : ℕ → Ω → ℝ := fun k ω ↦ P.cycleIntegral k ω - α_mean * (P.cycleLen k ω : ℝ)
  have hY_indep : iIndepFun Y μ := P.iIndepFun_cycle.comp (fun _ p ↦ p.2.1 - α_mean * (p.1 : ℝ))
    fun _ ↦ measurable_snd.fst.sub
      ((measurable_coe_nnreal_real.comp measurable_fst).const_mul α_mean)
  have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) μ μ := (P.identDistrib_cycle k).comp
    (measurable_snd.fst.sub ((measurable_coe_nnreal_real.comp measurable_fst).const_mul α_mean))
  have hR_lp : MemLp (P.cycleIntegral 0) 2 μ := hA_lp.mono'
    (P.measurable_cycleIntegral 0).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs, P.cycleIntegral_def, P.cycleAbsIntegral_def] using
        intervalIntegral.abs_integral_le_integral_abs (P.cycleTime_le_succ 0 ω))
  have hY_mean : ∫ ω, Y 0 ω ∂μ = 0 := by
    rw [integral_sub (hR_lp.integrable one_le_two) (hτ_int.const_mul α_mean), integral_const_mul]
    simp only [α_mean, P.cycleMean_def]; rw [div_mul_cancel₀ _ hτ_pos.ne', sub_self]
  let θ := (∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ)⁻¹; have hθ_pos : 0 < θ := inv_pos.mpr hτ_pos
  have hNa : TendstoInMeasure μ (fun t ω ↦ (P.renewalCount t ω : ℝ) / t) atTop (fun _ ↦ θ) :=
    tendstoInMeasure_of_tendsto_ae_filter (fun t ↦ (((measurable_from_top :
      Measurable (Nat.cast : ℕ → ℝ)).comp (P.measurable_renewalCount t)).div_const t
      ).aestronglyMeasurable) (P.ae_tendsto_renewalCount_div hτ_pos)
  have hvar_eq : NNReal.mk θ hθ_pos.le * Var[Y 0; μ].toNNReal =
      (Var[Y 0; μ] / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ).toNNReal := NNReal.coe_injective <| by
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (variance_nonneg _ _),
      Real.coe_toNNReal _ (div_nonneg (variance_nonneg _ _) hτ_pos.le), div_eq_inv_mul]
  have hclt_sum : TendstoInDistribution
      (fun (t : ℝ) ω ↦ (1 / Real.sqrt t) * ∑ k ∈ Finset.range (P.renewalCount t ω), Y k ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0 ((Var[Y 0; μ] / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ).toNNReal)) := by
    have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_stopped_sum_sub_filter
      (P' := gaussianReal 0 (NNReal.mk θ hθ_pos.le * Var[Y 0; μ].toNNReal))
      hθ_pos (HasLaw.id) hY_lp hY_indep hY_ident tendsto_id
      (fun t ↦ (P.measurable_renewalCount t).aemeasurable) hNa
    simpa only [id_eq, hY_mean, sub_zero, ← one_div, hvar_eq] using hclt
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hclt_sum ?_ fun t ↦
    ((ContinuousRegenerativeProcess.measurable_intervalIntegral_fn
      (P.measurable_eval.sub_const α_mean) measurable_const measurable_const).const_mul
      _).aemeasurable
  let Z : ℕ → Ω → ℝ := fun k ω ↦ P.cycleAbsIntegral k ω + |α_mean| * (P.cycleLen k ω : ℝ)
  have hZ_lp : MemLp (Z 0) 2 μ := by
    by_cases hα : α_mean = 0; · simpa [Z, hα] using hA_lp
    have heq : (fun ω ↦ (P.cycleLen 0 ω : ℝ)) =
        fun ω ↦ α_mean⁻¹ * (P.cycleIntegral 0 ω - Y 0 ω) := by
      ext ω; simp [Y]; field_simp [hα]
    exact hA_lp.add ((heq ▸ (hR_lp.sub hY_lp).const_mul α_mean⁻¹).const_mul |α_mean|)
  have hZ_nn (k : ℕ) (ω : Ω) : 0 ≤ Z k ω := add_nonneg
    (intervalIntegral.integral_nonneg (P.cycleTime_le_succ k ω) fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (abs_nonneg _) (P.cycleLen k ω).coe_nonneg)
  have hZ_tendsto := tendstoInMeasure_stopped_rem_zero
    (fun k ↦ (P.measurable_cycleAbsIntegral k).add
      ((measurable_coe_nnreal_real.comp (P.measurable_cycleLen k)).const_mul |α_mean|))
    (fun k ↦ (P.identDistrib_cycle k).comp (measurable_snd.snd.add
      ((measurable_coe_nnreal_real.comp measurable_fst).const_mul |α_mean|)))
    hZ_lp hZ_nn (inv_pos.mpr hτ_pos)
    (P.ae_tendsto_renewalCount_div hτ_pos) P.measurable_renewalCount
  let C : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..(P.initialDelay ω : ℝ), |f (X s ω) - α_mean|
  have hC_nn (ω : Ω) : 0 ≤ C ω :=
    intervalIntegral.integral_nonneg (P.initialDelay ω).coe_nonneg fun _ _ ↦ abs_nonneg _
  have hC_meas : Measurable C := ContinuousRegenerativeProcess.measurable_intervalIntegral_fn
    (continuous_abs.measurable.comp (P.measurable_eval.sub_const α_mean)) measurable_const
    (measurable_coe_nnreal_real.comp P.measurable_initialDelay)
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr'
      ((eventually_ge_atTop 0).mono fun t _ ↦ (Real.sqrt_eq_rpow t).symm)
  have hC_lim : TendstoInMeasure μ (fun (t : ℝ) ω ↦ (1 / Real.sqrt t) * C ω) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae_filter (fun _ ↦ (hC_meas.const_mul _).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        simpa [one_div, div_eq_inv_mul] using (tendsto_const_nhds (x := C ω)).div_atTop hsqrt_top)
  have hT0_lim : Tendsto (fun t : ℝ ↦ μ.real {ω | t < (P.initialDelay ω : ℝ)}) atTop (𝓝 0) :=
    tendsto_measureReal_gt_zero (fun _ ↦ measurableSet_lt measurable_const
      (measurable_coe_nnreal_real.comp P.measurable_initialDelay))
      (Eventually.of_forall fun ω ↦ (eventually_ge_atTop (P.initialDelay ω : ℝ)).mono
        fun _ ↦ not_lt.mpr)
  have hnull_arr : μ.real {ω | ¬ Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop} = 0 := by
    simp [Measure.real, ae_iff.mp (ae_tendsto_arrival_atTop P.cycleLen_iIndep
      P.cycleLen_identDistrib (P.cycle_prob_zero_lt_one hτ_pos))]
  rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε; rw [Metric.tendsto_nhds]; intro η hη
  have hZ_ev := tendstoInMeasure_iff_measureReal_dist.mp hZ_tendsto (ε / 2) (by positivity)
  have hC_ev := tendstoInMeasure_iff_measureReal_dist.mp hC_lim (ε / 2) (by positivity)
  rw [Metric.tendsto_nhds] at hZ_ev hC_ev hT0_lim
  filter_upwards [eventually_gt_atTop (0 : ℝ), hZ_ev (η / 3) (by positivity),
    hC_ev (η / 3) (by positivity), hT0_lim (η / 3) (by positivity)] with t _ hZt hCt hT0t
  have hsub : {ω | ε ≤ dist ((1 / Real.sqrt t) * (∫ s in (0 : ℝ)..t, (f (X s ω) - α_mean)) -
      (1 / Real.sqrt t) * ∑ k ∈ Finset.range (P.renewalCount t ω), Y k ω) 0} ⊆
      {ω | ¬ Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop} ∪
        {ω | t < (P.initialDelay ω : ℝ)} ∪ {ω | ε / 2 ≤ dist ((1 / Real.sqrt t) * C ω) 0} ∪
        {ω | ε / 2 ≤ dist ((1 / Real.sqrt t) * Z (P.renewalCount t ω) ω) 0} := by
    intro ω hω
    by_cases hω_arr : Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop; swap
    · exact Or.inl (Or.inl (Or.inl hω_arr))
    by_cases hT0 : t < (P.initialDelay ω : ℝ); · exact Or.inl (Or.inl (Or.inr hT0))
    have ht_ge : (P.initialDelay ω : ℝ) ≤ t := le_of_not_gt hT0
    have hI1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (P.initialDelay ω).coe_nonneg (f := fun s ↦ f (X s ω) - α_mean)
    have hI2 := continuous_tail_rem_abs_le P (c := α_mean) hω_arr ht_ge
    have hdist_le : dist ((1 / Real.sqrt t) * (∫ s in (0 : ℝ)..t, (f (X s ω) - α_mean)) -
        (1 / Real.sqrt t) * ∑ k ∈ Finset.range (P.renewalCount t ω), Y k ω) 0 ≤
        dist ((1 / Real.sqrt t) * C ω) 0 +
          dist ((1 / Real.sqrt t) * Z (P.renewalCount t ω) ω) 0 := by
      simp only [Real.dist_eq, sub_zero]
      rw [P.integral_sub_const_zero_to_eq_split (c := α_mean) hω_arr ht_ge,
        show (1 / Real.sqrt t) *
          ((∫ s in (0 : ℝ)..(P.initialDelay ω : ℝ), (f (X s ω) - α_mean)) +
            ∑ k ∈ Finset.range (P.renewalCount t ω), Y k ω +
            ∫ s in P.cycleTime (P.renewalCount t ω) ω..t, (f (X s ω) - α_mean)) -
          (1 / Real.sqrt t) * ∑ k ∈ Finset.range (P.renewalCount t ω), Y k ω =
          (1 / Real.sqrt t) * ((∫ s in (0 : ℝ)..(P.initialDelay ω : ℝ), (f (X s ω) - α_mean)) +
            ∫ s in P.cycleTime (P.renewalCount t ω) ω..t, (f (X s ω) - α_mean)) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hI1 hI2))
        (by positivity)).trans_eq ?_
      rw [mul_add, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt t),
        abs_of_nonneg (hC_nn ω), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt t), abs_of_nonneg (hZ_nn _ _)]
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    simp only [Set.mem_ofPred_eq] at hω
    exact absurd hdist_le (by linarith [hω, hnot.1.2, hnot.2])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hZt hCt hT0t ⊢
  simp only [Pi.sub_apply, Pi.zero_apply, Pi.add_apply, Function.comp_apply] at hZt hCt ⊢
  calc μ.real {x | ε ≤ dist ((1 / Real.sqrt t * (∫ s in (0 : ℝ)..t, f (X s x) - α_mean)) -
          1 / Real.sqrt t * ∑ k ∈ Finset.range (P.renewalCount t x), Y k x) 0}
      ≤ μ.real ({ω | ¬ Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop} ∪
          {ω | t < (P.initialDelay ω : ℝ)} ∪ {ω | ε / 2 ≤ dist ((1 / Real.sqrt t) * C ω) 0} ∪
          {ω | ε / 2 ≤ dist ((1 / Real.sqrt t) * Z (P.renewalCount t ω) ω) 0}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | ¬ Tendsto (fun n ↦ arrival P.cycleLen n ω) atTop atTop} +
          μ.real {ω | t < (P.initialDelay ω : ℝ)} +
          μ.real {ω | ε / 2 ≤ dist ((1 / Real.sqrt t) * C ω) 0} +
          μ.real {ω | ε / 2 ≤ dist ((1 / Real.sqrt t) * Z (P.renewalCount t ω) ω) 0} :=
        (measureReal_union_le _ _).trans <| add_le_add ((measureReal_union_le _ _).trans <|
          add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
    _ < η := by linarith [hnull_arr]

/-- **Source-statement counterexample to the verbatim Proposition 2.2 variance formula**
(`arXiv:2209.08657v2`, L270–281): for constant `f ≡ 1` and i.i.d. cycle lengths
`τ_k ∈ {1, 2}` (fair coin), `P.cycleMean = 1`, the centered CLT fluctuation is identically `0`
with Smith variance `Var[R₀ - α τ₀] / E[τ₀] = 0`, whereas the verbatim uncentered variance
`Var[R₀] / E[τ₀] = 1 / 6 > 0` and `(E[∫_{T₀}^{T₁} f(X(s))² ds]) / E[τ₀] = 1 > 0`, so convergence
in distribution to `N(0, Var[R₀] / E[τ₀])` fails. -/
theorem not_regen_clt_continuous_verbatim :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℝ → Ω → Unit) (f : Unit → ℝ) (P : ContinuousRegenerativeProcess μ X f),
      Integrable (fun ω ↦ ∫ s in P.cycleTime 0 ω..P.cycleTime 1 ω, f (X s ω) ^ 2) μ ∧
      Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ ∧
      0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ ∧
      P.cycleMean = 1 ∧
      (∀ t ≥ 0, ∀ ω,
        (1 / Real.sqrt t) * ((∫ s in (0 : ℝ)..t, f (X s ω)) - t * P.cycleMean) = 0) ∧
      Var[fun ω ↦ P.cycleIntegral 0 ω - P.cycleMean * (P.cycleLen 0 ω : ℝ); μ] = 0 ∧
      Var[P.cycleIntegral 0; μ] / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ = 1 / 6 ∧
      (∫ ω, (∫ s in P.cycleTime 0 ω..P.cycleTime 1 ω, f (X s ω) ^ 2) ∂μ) /
        ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ = 1 ∧
      ¬ TendstoInDistribution
        (fun (t : ℝ) ω ↦ (1 / Real.sqrt t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean))
        atTop (id : ℝ → ℝ) (fun _ ↦ μ)
        (gaussianReal 0
          ((Var[P.cycleIntegral 0; μ] / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ).toNNReal)) := by
  let Q : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ Q
  let len : Bool → ℝ≥0 := fun b ↦ if b then 2 else 1
  have hlen_meas : Measurable len := measurable_of_countable len
  let X : ℝ → (ℕ → Bool) → Unit := fun _ _ ↦ ()
  let f : Unit → ℝ := fun _ ↦ 1
  have hcyc_eq (k : ℕ) : (fun ω : ℕ → Bool ↦ (len (ω k),
      ∫ s in ((0 : ℝ≥0) : ℝ) + (arrival (fun j ω ↦ len (ω j)) k ω : ℝ)..
        ((0 : ℝ≥0) : ℝ) + (arrival (fun j ω ↦ len (ω j)) (k + 1) ω : ℝ), f (X s ω),
      ∫ s in ((0 : ℝ≥0) : ℝ) + (arrival (fun j ω ↦ len (ω j)) k ω : ℝ)..
        ((0 : ℝ≥0) : ℝ) + (arrival (fun j ω ↦ len (ω j)) (k + 1) ω : ℝ), |f (X s ω)|)) =
      (fun b : Bool ↦ (len b, (len b : ℝ), (len b : ℝ))) ∘ fun ω ↦ ω k := funext fun ω ↦ by
    simp [f, arrival_succ]
  have hφ_meas : Measurable (fun b : Bool ↦ (len b, (len b : ℝ), (len b : ℝ))) :=
    hlen_meas.prodMk ((measurable_coe_nnreal_real.comp hlen_meas).prodMk
      (measurable_coe_nnreal_real.comp hlen_meas))
  let P : ContinuousRegenerativeProcess μ X f :=
    { initialDelay := fun _ ↦ 0
      cycleLen := fun k ω ↦ len (ω k)
      measurable_initialDelay := measurable_const
      measurable_cycleLen := fun k ↦ hlen_meas.comp (measurable_pi_apply k)
      measurable_eval := measurable_const
      intervalIntegrable_eval := fun _ _ _ ↦ intervalIntegrable_const
      iIndepFun_cycle := ((iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).comp
        (fun _ b ↦ (len b, (len b : ℝ), (len b : ℝ))) fun _ ↦ hφ_meas).congr fun k ↦
          Eventually.of_forall (congrFun (hcyc_eq k).symm)
      identDistrib_cycle := fun k ↦ by
        simpa only [hcyc_eq k, hcyc_eq 0] using (Q.identDistrib_eval_infinitePi k 0).comp hφ_meas }
  have heval0 : μ.map (fun ω : ℕ → Bool ↦ ω 0) = Q :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0).map_eq
  have hR0_eq : P.cycleIntegral 0 = fun ω ↦ (len (ω 0) : ℝ) := funext fun ω ↦ by
    simp [P.cycleIntegral_def, P.cycleTime_succ, f, P]
  have hτ0_eq : (fun ω ↦ (P.cycleLen 0 ω : ℝ)) = fun ω ↦ (len (ω 0) : ℝ) := rfl
  have hsq_eq : (fun ω ↦ ∫ s in P.cycleTime 0 ω..P.cycleTime 1 ω, f (X s ω) ^ 2) =
      fun ω ↦ (len (ω 0) : ℝ) := funext fun ω ↦ by
    simp [P.cycleTime_succ, f, P]
  have hlen_real_meas : Measurable (fun b : Bool ↦ (len b : ℝ)) :=
    measurable_coe_nnreal_real.comp hlen_meas
  have hτ_int : Integrable (fun ω ↦ (P.cycleLen 0 ω : ℝ)) μ := Integrable.of_mem_Icc 0 2
    (hlen_real_meas.comp (measurable_pi_apply 0)).aemeasurable
    (Eventually.of_forall fun ω ↦ by dsimp [P, len]; split_ifs <;> norm_num)
  have hτ_mean : ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ = 3 / 2 := by
    have hmap := integral_map (μ := μ) (φ := fun ω : ℕ → Bool ↦ ω 0)
      (f := fun b : Bool ↦ (len b : ℝ))
      (measurable_pi_apply 0).aemeasurable hlen_real_meas.aestronglyMeasurable
    rw [heval0] at hmap
    rw [hτ0_eq, ← hmap]
    simp [Q, ProbabilityTheory.integral_bernoulliMeasure, len]; norm_num
  have hmean1 : P.cycleMean = 1 := by
    rw [P.cycleMean_def, hR0_eq, ← hτ0_eq, hτ_mean]; norm_num
  have hY0_zero : (fun ω ↦ P.cycleIntegral 0 ω - P.cycleMean * (P.cycleLen 0 ω : ℝ)) = 0 := by
    ext ω; rw [hR0_eq, hmean1, one_mul]; simp [P]
  have hR0_lp : MemLp (P.cycleIntegral 0) 2 μ := MemLp.of_bound
    (P.measurable_cycleIntegral 0).aestronglyMeasurable 2
    (Eventually.of_forall fun ω ↦ by
      rw [hR0_eq, Real.norm_eq_abs]; dsimp [len]; split_ifs <;> norm_num)
  have hR0_sq : ∫ ω, P.cycleIntegral 0 ω ^ 2 ∂μ = 5 / 2 := by
    have hm2 : Measurable (fun b : Bool ↦ (len b : ℝ) ^ 2) := hlen_real_meas.pow_const 2
    have hmap := integral_map (μ := μ) (φ := fun ω : ℕ → Bool ↦ ω 0)
      (f := fun b : Bool ↦ (len b : ℝ) ^ 2)
      (measurable_pi_apply 0).aemeasurable hm2.aestronglyMeasurable
    rw [heval0] at hmap
    rw [show (fun ω ↦ P.cycleIntegral 0 ω ^ 2) = fun ω ↦ (len (ω 0) : ℝ) ^ 2 from
      funext fun ω ↦ by simp [hR0_eq], ← hmap]
    simp [Q, ProbabilityTheory.integral_bernoulliMeasure, len]; norm_num
  have hvar_R0 : Var[P.cycleIntegral 0; μ] = 1 / 4 := by
    rw [variance_eq_sub hR0_lp]
    simp only [Pi.pow_apply]
    rw [hR0_sq, hR0_eq, ← hτ0_eq, hτ_mean]; norm_num
  have hvar_ratio : Var[P.cycleIntegral 0; μ] / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ = 1 / 6 := by
    rw [hvar_R0, hτ_mean]; norm_num
  have hnot_clt : ¬ TendstoInDistribution
      (fun (t : ℝ) ω ↦ (1 / Real.sqrt t) * ∫ s in (0 : ℝ)..t, (f (X s ω) - P.cycleMean))
      atTop (id : ℝ → ℝ) (fun _ ↦ μ)
      (gaussianReal 0
        ((Var[P.cycleIntegral 0; μ] / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ).toNNReal)) := by
    intro hbad
    have hgood := regen_clt_continuous P (by rw [hY0_zero]; exact MemLp.zero)
      (by
        have hA0 : P.cycleAbsIntegral 0 = P.cycleIntegral 0 := funext fun ω ↦ by
          simp [P.cycleAbsIntegral_def, P.cycleIntegral_def, f]
        rw [hA0]; exact hR0_lp)
      hτ_int (by linarith)
    rw [hY0_zero, variance_zero, zero_div, Real.toNNReal_zero] at hgood
    rw [hvar_ratio] at hbad
    have heq_pm := tendsto_nhds_unique hgood.tendsto hbad.tendsto
    have heq_m : gaussianReal 0 0 = gaussianReal 0 (1 / 6 : ℝ).toNNReal := by
      simpa [Measure.map_id] using congrArg ProbabilityMeasure.toMeasure heq_pm
    have hv := congrArg (fun ν : Measure ℝ ↦ Var[id; ν]) heq_m
    simp only [variance_id_gaussianReal, NNReal.coe_zero] at hv
    have hpos : (0 : ℝ) < ((1 / 6 : ℝ).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (by norm_num)]; norm_num
    linarith
  refine ⟨ℕ → Bool, inferInstance, μ, inferInstance, X, f, P, hsq_eq ▸ hτ_int, hτ_int,
    by linarith, hmean1, fun t _ ω ↦ by simp [f, hmean1],
    by rw [hY0_zero, variance_zero], hvar_ratio, by rw [hsq_eq, ← hτ0_eq, hτ_mean]; norm_num,
    hnot_clt⟩

end Papers.arxiv_2209_08657

end
end
