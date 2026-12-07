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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Papers.arxiv_2202_00081.Existence
public import Papers.arxiv_2202_00081.MarkovPrelims
public import Papers.arxiv_2202_00081.MarkovSeries
public import Papers.arxiv_2202_00081.Operator

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Property Transfer and Tail Bounds for Distributional Bellman Equations

This module formalizes Section 2 (`\label{thm:property_transfer}`, tail asymptotics, and
`\label{first_remark}`) and Section 3.2 (`\label{prop:exponential_moments}` and the proof of
Theorem 3) of Julian Gerstenberg, Ralph Neininger, and Denis Spiegel,
*On solutions of the distributional Bellman equation* (`arXiv:2202.00081v3`), in Lean with
standard axioms:

1. **Moment implication chain**: boundedness implies exponential moments
   (`integrable_exp_abs_of_ae_abs_le`), exponential moments imply $p$-th moments for $p \ge 1$
   (`integrable_rpow_abs_of_integrable_exp_abs`), and $p$-th moments imply
   $\mathbb{E}[\log^+|X|] < \infty$ (`integrable_logPlus_abs_of_integrable_rpow_abs`).
2. **Asymptotic tail bounds**: compact support above $K$ (`measureReal_gt_eq_zero_of_ae_abs_le`),
   exponential Markov decay and $\limsup_{x \to \infty} x^{-1} \log \mathbb{P}[X > x] \le -\beta$
   (`measureReal_gt_le_exp_mul_of_integrable_exp_abs`, `limsup_log_measureReal_gt_div_le`), and
   $O(x^{-p})$ Markov tail decay (`isBigO_measureReal_gt_rpow_neg_of_integrable_rpow_abs`).
3. **Exponential moments of Markov-modulated discounted series**: Proposition 2
   (`integrable_exp_abs_tsum_modulated_of_isAccessible` and `integrable_exp_abs_tsum_of_hasLaw`).
4. **Property transfer for fixed points of the distributional Bellman operator**: Theorem 3 for
   almost-sure boundedness (`bellmanOp_fixedPoint_ae_abs_le_of_reaches`), exponential moments
   (`bellmanOp_fixedPoint_integrable_exp_abs_of_reaches`), and $p$-th moments
   (`bellmanOp_fixedPoint_integrable_rpow_abs_of_reaches`), together with the $p = 1$ corollary
   (`bellmanOp_fixedPoint_integrable_id_of_all_integrable`).

## Source correspondence

- Section 2 (`arXiv:2202.00081v3`): moment hierarchy (lines 408–414), Theorem 3
  (`\label{thm:property_transfer}`), Remark 3 (`\label{first_remark}`), and tail bounds
  (lines 437–444).
- Section 3.2 (`arXiv:2202.00081v3`): Proposition 2 (`\label{prop:exponential_moments}`) and the
  proof of Theorem 3.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Asymptotics BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_00081

/-! ### 1. Moment Implication Chain -/

section MomentHierarchy

/-- Under a finite measure `P`, if `|X| ≤ K` almost surely with `0 ≤ K`, then
`exp (β * |X|)` is `P`-integrable for every `β : ℝ`. -/
theorem integrable_exp_abs_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {K β : ℝ} (hK : 0 ≤ K)
    (hX_meas : AEStronglyMeasurable X P) (hX_le : ∀ᵐ ω ∂P, |X ω| ≤ K) :
    Integrable (fun ω ↦ Real.exp (β * |X ω|)) P := by
  have _ := hK
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (β * |X ω|)) P :=
    (((Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).aemeasurable).comp_aemeasurable
      hX_meas.aemeasurable).aestronglyMeasurable
  refine (integrable_const (Real.exp (|β| * K))).mono' hmeas ?_
  filter_upwards [hX_le] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc β * |X ω| ≤ |β| * |X ω| := mul_le_mul_of_nonneg_right (le_abs_self β) (abs_nonneg _)
    _ ≤ |β| * K := mul_le_mul_of_nonneg_left hω (abs_nonneg β)

private lemma rpow_le_factorial_div_pow_mul_exp {y β p : ℝ} (hy : 0 ≤ y) (hβ : 0 < β)
    (hp : 1 ≤ p) :
    y ^ p ≤ max 1 (((⌈p⌉₊.factorial : ℝ) / β ^ ⌈p⌉₊)) * Real.exp (β * y) := by
  set n : ℕ := ⌈p⌉₊
  have hpn : p ≤ (n : ℝ) := Nat.le_ceil p
  have hexp_ge_one : 1 ≤ Real.exp (β * y) := Real.one_le_exp (mul_nonneg hβ.le hy)
  have hfact_pos : 0 < (n.factorial : ℝ) / β ^ n :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hβ n)
  have hC_nonneg : 0 ≤ max 1 ((n.factorial : ℝ) / β ^ n) := le_trans zero_le_one (le_max_left _ _)
  by_cases hy1 : y ≤ 1
  · calc y ^ p ≤ 1 := Real.rpow_le_one hy hy1 (zero_le_one.trans hp)
      _ ≤ 1 * Real.exp (β * y) := by simpa using hexp_ge_one
      _ ≤ max 1 ((n.factorial : ℝ) / β ^ n) * Real.exp (β * y) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hy1
    have hpow_le : (β * y) ^ n / (n.factorial : ℝ) ≤ Real.exp (β * y) := by
      have hterm : (β * y) ^ n / (n.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (n + 1), (β * y) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg (mul_nonneg hβ.le hy) i)
          (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      exact hterm.trans (Real.sum_le_exp_of_nonneg (mul_nonneg hβ.le hy) (n + 1))
    have hyn_le : y ^ n ≤ ((n.factorial : ℝ) / β ^ n) * Real.exp (β * y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hβ n), mul_comm (y ^ n), ← mul_pow]
      exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp hpow_le).trans_eq
        (mul_comm _ _)
    calc y ^ p ≤ y ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1.le hpn
      _ = y ^ n := Real.rpow_natCast y n
      _ ≤ ((n.factorial : ℝ) / β ^ n) * Real.exp (β * y) := hyn_le
      _ ≤ max 1 ((n.factorial : ℝ) / β ^ n) * Real.exp (β * y) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- If `exp (β * |X|)` is `P`-integrable for some `β > 0`, then `|X| ^ p` is `P`-integrable
for every `p ≥ 1`. -/
theorem integrable_rpow_abs_of_integrable_exp_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {β p : ℝ} (hβ : 0 < β) (hp : 1 ≤ p)
    (hX_meas : AEStronglyMeasurable X P)
    (hexp : Integrable (fun ω ↦ Real.exp (β * |X ω|)) P) :
    Integrable (fun ω ↦ |X ω| ^ p) P := by
  set C : ℝ := max 1 (((⌈p⌉₊.factorial : ℝ) / β ^ ⌈p⌉₊))
  have hmeas : AEStronglyMeasurable (fun ω ↦ |X ω| ^ p) P :=
    (((Real.continuous_rpow_const (zero_le_one.trans hp)).comp
      continuous_abs).aemeasurable.comp_aemeasurable hX_meas.aemeasurable).aestronglyMeasurable
  refine (hexp.const_mul C).mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  exact rpow_le_factorial_div_pow_mul_exp (abs_nonneg (X ω)) hβ hp

/-- If `|X| ^ p` is `P`-integrable for some `p ≥ 1`, then `logPlus |X|` is `P`-integrable. -/
theorem integrable_logPlus_abs_of_integrable_rpow_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hX_meas : AEStronglyMeasurable X P)
    (hrpow : Integrable (fun ω ↦ |X ω| ^ p) P) :
    Integrable (fun ω ↦ logPlus |X ω|) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ logPlus |X ω|) P :=
    ((continuous_logPlus.comp continuous_abs).aemeasurable.comp_aemeasurable
      hX_meas.aemeasurable).aestronglyMeasurable
  refine hrpow.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (logPlus_nonneg _)]
  by_cases h1 : |X ω| ≤ 1
  · rw [logPlus_eq_zero_of_le_one h1]
    exact Real.rpow_nonneg (abs_nonneg _) p
  · push Not at h1
    rw [logPlus_eq_of_one_le h1.le]
    calc Real.log |X ω| ≤ |X ω| - 1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans h1)
      _ ≤ |X ω| := by linarith
      _ = |X ω| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |X ω| ^ p := Real.rpow_le_rpow_of_exponent_le h1.le hp

end MomentHierarchy

/-! ### 2. Tail Bounds from Moment Conditions -/

section TailBounds

/-- If `|X| ≤ K` almost surely, then both tail probabilities `P.real {ω | x < X ω}` and
`P.real {ω | X ω < -x}` vanish for every `x > K`. -/
theorem measureReal_gt_eq_zero_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {K x : ℝ} (hX_le : ∀ᵐ ω ∂P, |X ω| ≤ K) (hx : K < x) :
    P.real {ω | x < X ω} = 0 ∧ P.real {ω | X ω < -x} = 0 := by
  have hnull : P {ω | ¬ (|X ω| ≤ K)} = 0 := ae_iff.mp hX_le
  have hsub1 : {ω | x < X ω} ⊆ {ω | ¬ (|X ω| ≤ K)} := fun ω hω hle ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    have : X ω ≤ K := (le_abs_self (X ω)).trans hle
    linarith
  have hsub2 : {ω | X ω < -x} ⊆ {ω | ¬ (|X ω| ≤ K)} := fun ω hω hle ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    have : -K ≤ X ω := by linarith [neg_abs_le (X ω)]
    linarith
  exact ⟨by simp [Measure.real, measure_mono_null hsub1 hnull],
    by simp [Measure.real, measure_mono_null hsub2 hnull]⟩

private lemma markov_measureReal_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {g : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hX_meas : AEStronglyMeasurable X P) (hg_int : Integrable g P)
    (hg_nonneg : ∀ ω, 0 ≤ g ω) (hdom : ∀ ω, c < X ω → c ≤ g ω) :
    P {ω | c < X ω} ≠ ⊤ ∧ P.real {ω | c < X ω} ≤ (∫ ω, g ω ∂P) / c := by
  let X' := hX_meas.mk X
  have hXX' : X =ᵐ[P] X' := hX_meas.ae_eq_mk
  let E : Set Ω := {ω | c < X' ω}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hX_meas.measurable_mk
  have hmeas_eq : P {ω | c < X ω} = P E := measure_congr (by
    filter_upwards [hXX'] with ω hω
    simp [E, hω])
  have hfin : P E ≠ ⊤ := by
    have hae_dom : ∀ᵐ ω ∂P, ω ∈ E → ENNReal.ofReal c ≤ ENNReal.ofReal (g ω) := by
      filter_upwards [hXX'] with ω hω hE
      simp only [E, Set.mem_ofPred_eq, ← hω] at hE
      exact ENNReal.ofReal_le_ofReal (hdom ω hE)
    have hle_lint : (ENNReal.ofReal c) * P E ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by
      rw [← setLIntegral_const E (ENNReal.ofReal c)]
      exact (setLIntegral_mono_ae' hE_meas hae_dom).trans (setLIntegral_le_lintegral E _)
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hle_lint
    have hfin_g := hg_int.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin_g
    simp only [Real.eNorm_eq_ofReal (hg_nonneg _)] at hfin_g
    exact not_lt_of_ge hle_lint hfin_g
  have hint_le : c * P.real E ≤ ∫ ω, g ω ∂P := by
    have hind_int : Integrable (E.indicator fun _ ↦ c) P :=
      (integrableOn_const (hs := hfin)).integrable_indicator hE_meas
    calc c * P.real E = ∫ ω, E.indicator (fun _ ↦ c) ω ∂P := by
          rw [integral_indicator_const c hE_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, g ω ∂P := by
          refine integral_mono_ae hind_int hg_int ?_
          filter_upwards [hXX'] with ω hω
          by_cases hE : ω ∈ E
          · rw [Set.indicator_of_mem hE]
            have hlt : c < X ω := by simpa [E, hω] using hE
            exact hdom ω hlt
          · rw [Set.indicator_of_notMem hE]
            exact hg_nonneg ω
  refine ⟨hmeas_eq ▸ hfin, ?_⟩
  rw [Measure.real, hmeas_eq, ← Measure.real, le_div_iff₀ hc, mul_comm]
  exact hint_le

/-- Exponential Markov inequality for upper and lower tails when `exp (β * |X|)` is
`P`-integrable with `β > 0`. -/
theorem measureReal_gt_le_exp_mul_of_integrable_exp_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {β : ℝ} (hβ : 0 < β)
    (hX_meas : AEStronglyMeasurable X P)
    (hexp : Integrable (fun ω ↦ Real.exp (β * |X ω|)) P) (x : ℝ) :
    P.real {ω | x < X ω} ≤ (∫ ω, Real.exp (β * |X ω|) ∂P) * Real.exp (-β * x) ∧
      P.real {ω | X ω < -x} ≤ (∫ ω, Real.exp (β * |X ω|) ∂P) * Real.exp (-β * x) := by
  have h1 : P.real {ω | x < X ω} ≤ (∫ ω, Real.exp (β * |X ω|) ∂P) * Real.exp (-β * x) := by
    have h := (markov_measureReal_gt_le (X := fun ω ↦ Real.exp (β * X ω))
      (Real.exp_pos (β * x))
      (((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aemeasurable.comp_aemeasurable
        hX_meas.aemeasurable).aestronglyMeasurable)
      hexp (fun _ ↦ (Real.exp_pos _).le) fun ω hω ↦ Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonneg_left
          (((mul_lt_mul_iff_of_pos_left hβ).mp (Real.exp_lt_exp.mp hω)).le.trans (le_abs_self _))
          hβ.le).2
    have hset : {ω | Real.exp (β * x) < Real.exp (β * X ω)} = {ω | x < X ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.exp_lt_exp, mul_lt_mul_iff_of_pos_left hβ]
    rw [hset, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at h
    exact h
  have h2 : P.real {ω | X ω < -x} ≤ (∫ ω, Real.exp (β * |X ω|) ∂P) * Real.exp (-β * x) := by
    have h := (markov_measureReal_gt_le (X := fun ω ↦ Real.exp (β * -X ω))
      (Real.exp_pos (β * x))
      (((Real.continuous_exp.comp
        (continuous_const.mul continuous_neg)).aemeasurable.comp_aemeasurable
        hX_meas.aemeasurable).aestronglyMeasurable)
      hexp (fun _ ↦ (Real.exp_pos _).le) fun ω hω ↦ Real.exp_le_exp.mpr <|
        mul_le_mul_of_nonneg_left
          (((mul_lt_mul_iff_of_pos_left hβ).mp (Real.exp_lt_exp.mp hω)).le.trans (neg_le_abs _))
          hβ.le).2
    have hset : {ω | Real.exp (β * x) < Real.exp (β * -X ω)} = {ω | X ω < -x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.exp_lt_exp, mul_lt_mul_iff_of_pos_left hβ, lt_neg]
    rw [hset, div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at h
    exact h
  exact ⟨h1, h2⟩

private lemma limsup_log_tail_div_le {T : ℝ → ℝ} {M β : ℝ}
    (hbound : ∀ x : ℝ, T x ≤ M * Real.exp (-β * x)) (hnonneg : ∀ x : ℝ, 0 ≤ T x) :
    Filter.limsup (fun x : ℝ ↦
      if T x = 0 then (⊥ : WithBot ℝ) else ↑(Real.log (T x) / x)) atTop ≤ ↑(-β) := by
  let f : ℝ → WithBot ℝ := fun x ↦
    if T x = 0 then (⊥ : WithBot ℝ) else ↑(Real.log (T x) / x)
  let g : ℝ → WithBot ℝ := fun x ↦ ↑(Real.log M / x - β)
  have hev : ∀ᶠ x : ℝ in atTop, f x ≤ g x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [f, g]
    by_cases hTx : T x = 0
    · simp [hTx]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hTx h)), WithBot.coe_le_coe]
      have hTx_pos : 0 < T x := lt_of_le_of_ne (hnonneg x) (Ne.symm hTx)
      have hM_pos : 0 < M := by
        by_contra! hM0
        have : T x ≤ 0 :=
          (hbound x).trans (mul_nonpos_of_nonpos_of_nonneg hM0 (Real.exp_pos _).le)
        linarith
      have hlog : Real.log (T x) ≤ Real.log M + -β * x := by
        calc Real.log (T x) ≤ Real.log (M * Real.exp (-β * x)) :=
              Real.log_le_log hTx_pos (hbound x)
          _ = Real.log M + Real.log (Real.exp (-β * x)) :=
              Real.log_mul hM_pos.ne' (Real.exp_pos _).ne'
          _ = Real.log M + -β * x := by rw [Real.log_exp]
      calc Real.log (T x) / x ≤ (Real.log M + -β * x) / x := div_le_div_of_nonneg_right hlog hx.le
        _ = Real.log M / x - β := by field_simp; ring
  have hlim_real : Tendsto (fun x : ℝ ↦ Real.log M / x - β) atTop (𝓝 (-β)) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log M / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [zero_sub] using h1.sub (tendsto_const_nhds (x := β))
  have hlim_wb : Tendsto g atTop (𝓝 ↑(-β)) :=
    (WithBot.continuous_coe.tendsto (-β)).comp hlim_real
  exact (Filter.limsup_le_limsup hev (hv := hlim_wb.isBoundedUnder_le)).trans_eq hlim_wb.limsup_eq

/-- Exponential tail decay rate in `WithBot ℝ` (sending zero-probability tails to `⊥`):
when `exp (β * |X|)` is `P`-integrable with `β > 0`, both upper and lower logarithmic tail rates
are bounded above by `-β`. -/
theorem limsup_log_measureReal_gt_div_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {β : ℝ} (hβ : 0 < β)
    (hX_meas : AEStronglyMeasurable X P)
    (hexp : Integrable (fun ω ↦ Real.exp (β * |X ω|)) P) :
    Filter.limsup (fun x : ℝ ↦ if P.real {ω | x < X ω} = 0 then (⊥ : WithBot ℝ)
        else ↑(Real.log (P.real {ω | x < X ω}) / x)) atTop ≤ ↑(-β) ∧
      Filter.limsup (fun x : ℝ ↦ if P.real {ω | X ω < -x} = 0 then (⊥ : WithBot ℝ)
        else ↑(Real.log (P.real {ω | X ω < -x}) / x)) atTop ≤ ↑(-β) := by
  exact ⟨limsup_log_tail_div_le
      (fun x ↦ (measureReal_gt_le_exp_mul_of_integrable_exp_abs hβ hX_meas hexp x).1)
      (fun _ ↦ measureReal_nonneg),
    limsup_log_tail_div_le
      (fun x ↦ (measureReal_gt_le_exp_mul_of_integrable_exp_abs hβ hX_meas hexp x).2)
      (fun _ ↦ measureReal_nonneg)⟩

/-- Polynomial Markov tail decay `O(x ^ (-p))` as `x → ∞` for both upper and lower tails when
`|X| ^ p` is `P`-integrable with `p ≥ 1`. -/
theorem isBigO_measureReal_gt_rpow_neg_of_integrable_rpow_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hX_meas : AEStronglyMeasurable X P)
    (hrpow : Integrable (fun ω ↦ |X ω| ^ p) P) :
    (fun x : ℝ ↦ P.real {ω | x < X ω}) =O[atTop] (fun x : ℝ ↦ x ^ (-p)) ∧
      (fun x : ℝ ↦ P.real {ω | X ω < -x}) =O[atTop] (fun x : ℝ ↦ x ^ (-p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set M : ℝ := ∫ ω, |X ω| ^ p ∂P
  refine ⟨Asymptotics.IsBigO.of_bound M ?_, Asymptotics.IsBigO.of_bound M ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    obtain ⟨hfin, h⟩ := markov_measureReal_gt_le (X := fun ω ↦ |X ω| ^ p)
      (Real.rpow_pos_of_pos hx p)
      (((Real.continuous_rpow_const hp_pos.le).comp continuous_abs).aemeasurable.comp_aemeasurable
        hX_meas.aemeasurable |>.aestronglyMeasurable)
      hrpow (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) fun _ hω ↦ hω.le
    have hset : {ω | x ^ p < |X ω| ^ p} = {ω | x < |X ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.rpow_lt_rpow_iff hx.le (abs_nonneg _) hp_pos]
    rw [hset] at hfin h
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le] at h
    have hsub : {ω | x < X ω} ⊆ {ω | x < |X ω|} :=
      fun ω (hω : x < X ω) ↦ hω.trans_le (le_abs_self _)
    exact (measureReal_mono hsub).trans h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    obtain ⟨hfin, h⟩ := markov_measureReal_gt_le (X := fun ω ↦ |X ω| ^ p)
      (Real.rpow_pos_of_pos hx p)
      (((Real.continuous_rpow_const hp_pos.le).comp continuous_abs).aemeasurable.comp_aemeasurable
        hX_meas.aemeasurable |>.aestronglyMeasurable)
      hrpow (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) fun _ hω ↦ hω.le
    have hset : {ω | x ^ p < |X ω| ^ p} = {ω | x < |X ω|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Real.rpow_lt_rpow_iff hx.le (abs_nonneg _) hp_pos]
    rw [hset] at hfin h
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le] at h
    have hsub : {ω | X ω < -x} ⊆ {ω | x < |X ω|} :=
      fun ω (hω : X ω < -x) ↦ (lt_neg.mp hω).trans_le (neg_le_abs _)
    exact (measureReal_mono hsub).trans h

end TailBounds

/-! ### 3. Exponential Moments of Markov-Modulated Discounted Series -/

section ExponentialMomentsSeries

private lemma lintegral_rpow_le_rpow_lintegral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ≥0∞} (hf : Measurable f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫⁻ x, f x ^ r ∂ν ≤ (∫⁻ x, f x ∂ν) ^ r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'
  · simp [ENNReal.rpow_zero]
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · simp [ENNReal.rpow_one]
  set A : ℝ≥0∞ := ∫⁻ x, f x ∂ν
  by_cases hA0 : A = 0
  · have hae : f =ᵐ[ν] 0 := (lintegral_eq_zero_iff hf).mp hA0
    have hae_r : (fun x ↦ f x ^ r) =ᵐ[ν] 0 := by
      filter_upwards [hae] with x hx
      simp [hx, ENNReal.zero_rpow_of_pos hr0']
    rw [lintegral_congr_ae hae_r]
    simp only [Pi.zero_apply, lintegral_zero, hA0, ENNReal.zero_rpow_of_pos hr0', le_refl]
  by_cases hAtop : A = ⊤
  · rw [hAtop, ENNReal.top_rpow_of_pos hr0']
    exact le_top
  let p : ℝ := 1 / r
  let q : ℝ := 1 / (1 - r)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨by dsimp only [p]; rw [one_div]; exact (one_lt_inv₀ hr0').mpr hr1',
      by simp only [p, q]; field_simp; ring⟩
  let g : α → ℝ≥0∞ := fun x ↦ (f x / A) ^ r
  let h : α → ℝ≥0∞ := fun _ ↦ 1
  have hg_meas : Measurable g := (hf.div_const A).pow_const r
  have hg_norm : ∫⁻ x, g x ^ p ∂ν = 1 := by
    have hgp : ∀ x, g x ^ p = f x / A := fun x ↦ by
      dsimp only [g, p]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0'.ne', ENNReal.rpow_one]
    simp_rw [hgp, div_eq_mul_inv]
    rw [lintegral_mul_const _ hf]
    exact ENNReal.mul_inv_cancel hA0 hAtop
  have hh_norm : ∫⁻ x, h x ^ q ∂ν = 1 := by simp [h, ENNReal.one_rpow]
  have hholder := ENNReal.lintegral_mul_le_one_of_lintegral_rpow_eq_one hpq
    hg_meas.aemeasurable hg_norm hh_norm
  have hgh : (g * h) = fun x ↦ f x ^ r * (A ^ r)⁻¹ := by
    ext x
    simp only [Pi.mul_apply, g, h, mul_one, div_eq_mul_inv,
      ENNReal.mul_rpow_of_nonneg _ _ hr0, ENNReal.inv_rpow]
  rw [hgh, lintegral_mul_const _ (hf.pow_const r)] at hholder
  have hAr_pos : 0 < A ^ r := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAtop
  have hAr_top : A ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr0 hAtop
  rw [← div_eq_mul_inv] at hholder
  simpa only [one_mul] using
    (ENNReal.div_le_iff_le_mul (Or.inl hAr_pos.ne') (Or.inl hAr_top)).mp hholder

private lemma lintegral_infinitePi_fin_prod {ι : Type*}
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {n : ℕ} {idx : Fin n → ι} (hidx : Function.Injective idx)
    {h : Fin n → ℝ → ℝ≥0∞} (hh : ∀ t, Measurable (h t)) :
    ∫⁻ x : ι → ℝ, ∏ t : Fin n, h t (x (idx t)) ∂Measure.infinitePi μ =
      ∏ t : Fin n, ∫⁻ r : ℝ, h t r ∂μ (idx t) := by
  classical
  let proj : (ι → ℝ) → (Fin n → ℝ) := fun x t ↦ x (idx t)
  have hproj_meas : Measurable proj := measurable_pi_iff.2 fun t ↦ measurable_pi_apply (idx t)
  have hmap : (Measure.infinitePi μ).map proj = Measure.pi (fun t : Fin n ↦ μ (idx t)) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
    let S : Finset ι := Finset.univ.image idx
    let T : ι → Set ℝ := fun i ↦ if hi : ∃ t : Fin n, idx t = i then s hi.choose else Set.univ
    have hT_apply : ∀ t : Fin n, T (idx t) = s t := fun t ↦ by
      have hex : ∃ t' : Fin n, idx t' = idx t := ⟨t, rfl⟩
      simp only [T, hex, ↓reduceDIte]
      rw [hidx hex.choose_spec]
    have hpre : proj ⁻¹' (Set.univ.pi s) = Set.pi (S : Set ι) T := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, proj,
        Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, fun hx t ↦ ?_⟩
      · rintro hx _ ⟨t, rfl⟩
        rw [hT_apply t]
        exact hx t
      · have hx' := hx (idx t) ⟨t, rfl⟩
        rwa [hT_apply t] at hx'
    rw [hpre, Measure.infinitePi_pi]
    · rw [Finset.prod_image (fun a _ b _ hab ↦ hidx hab)]
      exact Finset.prod_congr rfl fun t _ ↦ by rw [hT_apply t]
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
      rw [hT_apply t]
      exact hs t
  have hprod_meas : Measurable (fun y : Fin n → ℝ ↦ ∏ t : Fin n, h t (y t)) :=
    Finset.measurable_fun_prod Finset.univ fun t _ ↦ (hh t).comp (measurable_pi_apply t)
  calc ∫⁻ x : ι → ℝ, ∏ t : Fin n, h t (x (idx t)) ∂Measure.infinitePi μ
      = ∫⁻ y : Fin n → ℝ, ∏ t : Fin n, h t (y t) ∂((Measure.infinitePi μ).map proj) :=
        (lintegral_map hprod_meas hproj_meas).symm
    _ = ∫⁻ y : Fin n → ℝ, ∏ t : Fin n, h t (y t) ∂Measure.pi (fun t : Fin n ↦ μ (idx t)) := by
        rw [hmap]
    _ = ∏ t : Fin n, ∫⁻ r : ℝ, h t r ∂μ (idx t) :=
        TauCeti.lintegral_fintype_prod_eq_prod _ hh

private lemma measurable_tsum_nat {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ t, Measurable (f t)) : Measurable (fun ω ↦ ∑' t : ℕ, f t ω) := by
  let F : Finset ℕ → Ω → ℝ := fun I ω ↦ ∑ t ∈ I, f t ω
  let E : Set Ω := {ω | Summable (fun t ↦ f t ω)}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ k : ℕ, ⋃ I₀ : Finset ℕ, ⋂ I ≥ I₀, ⋂ J ≥ I₀,
        {ω : Ω | dist (F I ω) (F J ω) < 1 / ((k : ℝ) + 1)} from by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
      rw [show Summable (fun t ↦ f t ω) ↔ CauchySeq (fun I : Finset ℕ ↦ F I ω) from
        ⟨fun h ↦ h.hasSum.cauchySeq, fun h ↦ cauchySeq_tendsto_of_complete h⟩,
        Metric.cauchySeq_iff]
      refine ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨I₀, hI₀⟩ := h k
      exact ⟨I₀, fun I hI J hJ ↦ (hI₀ I hI J hJ).trans hk⟩]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun I ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun J ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (continuous_dist.measurable.comp
            ((Finset.measurable_sum I fun t _ ↦ hf t).prodMk
              (Finset.measurable_sum J fun t _ ↦ hf t))) measurable_const
  refine measurable_of_tendsto_metrizable
    (fun n ↦ (Finset.measurable_sum (Finset.range n) fun t _ ↦ hf t).indicator hE_meas)
    (tendsto_pi_nhds.2 fun ω ↦ ?_)
  by_cases hω : ω ∈ E
  · simpa [hω] using (Summable.hasSum hω).tendsto_sum_nat
  · simp [hω, tsum_eq_zero_of_not_summable hω]

/-- **Proposition 2 (`\label{prop:exponential_moments}`, canonical space)**: on
`MarkovModulatedSpace κ` with `0 < γ < 1` and `β > 0`, if `exp (β * |X_{l, 0}|)` is integrable
for every accessible state `l`, then the discounted series
$\sum_{t=0}^{\infty} \gamma^t X_{K_t, t}$ converges absolutely almost surely and has a finite
`β`-exponential moment. -/
theorem integrable_exp_abs_tsum_modulated_of_isAccessible {κ : Type*} [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (ν₀ : ProbabilityMeasure κ) (Q : κ → ProbabilityMeasure κ)
    (μ : κ → ProbabilityMeasure ℝ) {γ β : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hβ : 0 < β)
    (hexp : ∀ l : κ, IsAccessible ν₀ Q l →
      Integrable (fun x : ℝ ↦ Real.exp (β * |x|)) (μ l : Measure ℝ)) :
    (∀ᵐ ω ∂markovModulatedMeasure ν₀ Q μ,
        Summable (fun t : ℕ ↦ γ ^ t * |ω.2 (ω.1 t, t)|)) ∧
      Integrable (fun ω : MarkovModulatedSpace κ ↦
        Real.exp (β * |∑' t : ℕ, γ ^ t * ω.2 (ω.1 t, t)|))
        (markovModulatedMeasure ν₀ Q μ) := by
  classical
  have := Fintype.ofFinite κ
  set P := markovModulatedMeasure ν₀ Q μ
  set P_K := markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)
  set P_X := Measure.infinitePi (fun p : κ × ℕ ↦ (μ p.1 : Measure ℝ))
  let M : κ → ℝ≥0∞ := fun l ↦ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (β * |x|)) ∂(μ l : Measure ℝ)
  have hM_ge_one : ∀ l : κ, 1 ≤ M l := fun l ↦ by
    calc (1 : ℝ≥0∞) = ∫⁻ _ : ℝ, 1 ∂(μ l : Measure ℝ) := by simp
      _ ≤ M l := lintegral_mono fun x ↦
          ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg hβ.le (abs_nonneg x)))
  have hM_lt_top : ∀ l : κ, IsAccessible ν₀ Q l → M l < ⊤ := fun l hacc ↦ by
    have hfin := (hexp l hacc).hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    simp only [Real.eNorm_eq_ofReal (Real.exp_pos _).le] at hfin
    exact hfin
  let accSet : Finset κ := Finset.univ.filter fun l : κ ↦ IsAccessible ν₀ Q l
  let C : ℝ≥0∞ := accSet.sup M
  have hC_lt_top : C < ⊤ :=
    (Finset.sup_lt_iff WithTop.top_pos).mpr fun l hl ↦
      hM_lt_top l (Finset.mem_filter.mp hl).2
  have hC_ge_one : 1 ≤ C := by
    have hnonempty : Nonempty (ℕ → κ) :=
      ProbabilityMeasure.nonempty ⟨P_K, inferInstance⟩
    obtain ⟨k, hk⟩ := (ae_isAccessible_markovChainLaw ν₀ Q).exists
    exact (hM_ge_one (k 0)).trans (Finset.le_sup (f := M) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hk 0⟩))
  have hterm_meas : ∀ t : ℕ, Measurable (fun ω : MarkovModulatedSpace κ ↦
      γ ^ t * ω.2 (ω.1 t, t)) := fun t ↦
    measurable_const.mul (measurable_modulatedTerm
      (X := fun (l : κ) (ω : MarkovModulatedSpace κ) ↦ ω.2 (l, t))
      ((measurable_pi_apply t).comp measurable_fst)
      fun l ↦ (measurable_pi_apply (l, t)).comp measurable_snd)
  have habs_term_meas : ∀ t : ℕ, Measurable (fun ω : MarkovModulatedSpace κ ↦
      γ ^ t * |ω.2 (ω.1 t, t)|) := fun t ↦
    measurable_const.mul (continuous_abs.measurable.comp (measurable_modulatedTerm
      (X := fun (l : κ) (ω : MarkovModulatedSpace κ) ↦ ω.2 (l, t))
      ((measurable_pi_apply t).comp measurable_fst)
      fun l ↦ (measurable_pi_apply (l, t)).comp measurable_snd))
  let F : ℕ → MarkovModulatedSpace κ → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (Real.exp (β * ∑ t ∈ Finset.range n, γ ^ t * |ω.2 (ω.1 t, t)|))
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const (a := β)).mul (Finset.measurable_sum (Finset.range n)
        fun t _ ↦ habs_term_meas t)))
  have hF_bound : ∀ n : ℕ, ∫⁻ ω, F n ω ∂P ≤ C ^ (1 / (1 - γ)) := fun n ↦ by
    have hprod_eq : ∀ k : ℕ → κ,
        (∫⁻ x : (κ × ℕ) → ℝ,
          ENNReal.ofReal (Real.exp (β * ∑ t ∈ Finset.range n, γ ^ t * |x (k t, t)|)) ∂P_X) =
        ∏ t : Fin n, ∫⁻ r : ℝ,
          (ENNReal.ofReal (Real.exp (β * |r|))) ^ (γ ^ t.1) ∂(μ (k t.1) : Measure ℝ) := by
      intro k
      have hrewrite : (fun x : (κ × ℕ) → ℝ ↦
          ENNReal.ofReal (Real.exp (β * ∑ t ∈ Finset.range n, γ ^ t * |x (k t, t)|))) =
          fun x : (κ × ℕ) → ℝ ↦ ∏ t : Fin n,
            (ENNReal.ofReal (Real.exp (β * |x (k t.1, t.1)|))) ^ (γ ^ t.1) := by
        ext x
        rw [Finset.mul_sum, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
          ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [show β * (γ ^ t.1 * |x (k t.1, t.1)|) = (β * |x (k t.1, t.1)|) * γ ^ t.1 by ring,
          Real.exp_mul, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
      rw [hrewrite]
      exact lintegral_infinitePi_fin_prod
        (idx := fun t : Fin n ↦ (k t.1, t.1))
        (fun a b hab ↦ Fin.ext (congrArg Prod.snd hab))
        (fun t ↦ (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((measurable_const (a := β)).mul continuous_abs.measurable))).pow_const (γ ^ t.1))
    have hk_bound : ∀ k : ℕ → κ, (∀ t : ℕ, IsAccessible ν₀ Q (k t)) →
        (∫⁻ x : (κ × ℕ) → ℝ,
          ENNReal.ofReal (Real.exp (β * ∑ t ∈ Finset.range n, γ ^ t * |x (k t, t)|)) ∂P_X) ≤
        C ^ (1 / (1 - γ)) := fun k hk ↦ by
      rw [hprod_eq k]
      have hfactor_le : ∀ t : Fin n,
          (∫⁻ r : ℝ,
            (ENNReal.ofReal (Real.exp (β * |r|))) ^ (γ ^ t.1) ∂(μ (k t.1) : Measure ℝ)) ≤
          C ^ (γ ^ t.1) := fun t ↦ by
        have hγt0 : 0 ≤ γ ^ t.1 := pow_nonneg hγ₀.le t.1
        have hγt1 : γ ^ t.1 ≤ 1 := pow_le_one₀ hγ₀.le hγ₁.le
        have hjensen := lintegral_rpow_le_rpow_lintegral
          (ν := (μ (k t.1) : Measure ℝ))
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            ((measurable_const (a := β)).mul continuous_abs.measurable))) hγt0 hγt1
        refine hjensen.trans (ENNReal.rpow_le_rpow ?_ hγt0)
        exact Finset.le_sup (f := M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk t.1⟩)
      calc ∏ t : Fin n, ∫⁻ r : ℝ,
              (ENNReal.ofReal (Real.exp (β * |r|))) ^ (γ ^ t.1) ∂(μ (k t.1) : Measure ℝ)
          ≤ ∏ t : Fin n, C ^ (γ ^ t.1) :=
            Finset.prod_le_prod fun t _ ↦ hfactor_le t
        _ = C ^ (∑ t : Fin n, γ ^ t.1) := by
            have hprod_rpow : ∀ m : ℕ,
                (∏ t ∈ Finset.range m, C ^ (γ ^ t)) = C ^ (∑ t ∈ Finset.range m, γ ^ t) :=
              fun m ↦ by
                induction m with
                | zero => simp
                | succ m ih =>
                  rw [Finset.prod_range_succ, Finset.sum_range_succ, ih,
                    ← ENNReal.rpow_add _ _ (zero_lt_one.trans_le hC_ge_one).ne' hC_lt_top.ne]
            rw [Fin.prod_univ_eq_prod_range (fun t ↦ C ^ (γ ^ t)) n,
              Fin.sum_univ_eq_sum_range (fun t ↦ γ ^ t) n]
            exact hprod_rpow n
        _ ≤ C ^ (1 / (1 - γ)) := by
            refine ENNReal.rpow_le_rpow_of_exponent_le hC_ge_one ?_
            have hgeom_eq : (γ ^ n - 1) / (γ - 1) = (1 - γ ^ n) / (1 - γ) := by
              have h1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁.ne
              have h2 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
              field_simp
              ring
            rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hγ₁.ne n, hgeom_eq]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ₀.le n]) (by linarith)
    rw [show P = P_K.prod P_X from rfl, lintegral_prod _ (hF_meas n).aemeasurable]
    calc ∫⁻ k : ℕ → κ, ∫⁻ x : (κ × ℕ) → ℝ, F n (k, x) ∂P_X ∂P_K
        ≤ ∫⁻ _ : ℕ → κ, C ^ (1 / (1 - γ)) ∂P_K := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_isAccessible_markovChainLaw ν₀ Q] with k hk
          exact hk_bound k hk
      _ = C ^ (1 / (1 - γ)) := by simp
  have hsumm : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ γ ^ t * |ω.2 (ω.1 t, t)|) := by
    let G : ℕ → MarkovModulatedSpace κ → ℝ≥0∞ := fun n ω ↦
      ∑ t ∈ Finset.range n, ENNReal.ofReal (β * (γ ^ t * |ω.2 (ω.1 t, t)|))
    have hG_meas : ∀ n : ℕ, Measurable (G n) := fun n ↦
      Finset.measurable_sum (Finset.range n) fun t _ ↦
        ENNReal.measurable_ofReal.comp ((measurable_const (a := β)).mul (habs_term_meas t))
    have hG_le : ∀ n : ℕ, ∫⁻ ω, G n ω ∂P ≤ C ^ (1 / (1 - γ)) := fun n ↦ by
      refine (lintegral_mono fun ω ↦ ?_).trans (hF_bound n)
      dsimp only [G, F]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun t _ ↦ mul_nonneg hβ.le (mul_nonneg (pow_nonneg hγ₀.le t) (abs_nonneg _))),
        ← Finset.mul_sum]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [Real.add_one_le_exp (β * ∑ t ∈ Finset.range n, γ ^ t * |ω.2 (ω.1 t, t)|)]
    have htsum_lint :
        (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (β * (γ ^ t * |ω.2 (ω.1 t, t)|)) ∂P) ≤
          C ^ (1 / (1 - γ)) := by
      have hG_mono : ∀ ω, Monotone (fun n ↦ G n ω) := fun ω m n hmn ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ ↦ by positivity
      have hG_lim : ∀ ω,
          Tendsto (fun n ↦ G n ω) atTop
            (𝓝 (∑' t : ℕ, ENNReal.ofReal (β * (γ ^ t * |ω.2 (ω.1 t, t)|)))) := fun _ ↦
        ENNReal.tendsto_nat_tsum _
      exact le_of_tendsto
        (lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hG_meas n).aemeasurable)
          (Eventually.of_forall hG_mono) (Eventually.of_forall hG_lim))
        (Eventually.of_forall hG_le)
    have hae_lt_top : ∀ᵐ ω ∂P,
        (∑' t : ℕ, ENNReal.ofReal (β * (γ ^ t * |ω.2 (ω.1 t, t)|))) < ⊤ :=
      ae_lt_top (Measurable.tsum fun t ↦
        ENNReal.measurable_ofReal.comp ((measurable_const (a := β)).mul (habs_term_meas t)))
        (htsum_lint.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC_lt_top.ne)).ne
    filter_upwards [hae_lt_top] with ω hω
    have hsumm_β : Summable (fun t : ℕ ↦ β * (γ ^ t * |ω.2 (ω.1 t, t)|)) := by
      let a : ℕ → ℝ≥0 := fun t ↦ ⟨β * (γ ^ t * |ω.2 (ω.1 t, t)|),
        mul_nonneg hβ.le (mul_nonneg (pow_nonneg hγ₀.le t) (abs_nonneg _))⟩
      have hcoe : (∑' t : ℕ, (a t : ℝ≥0∞)) ≠ ⊤ := by
        have heq : (fun t : ℕ ↦ (a t : ℝ≥0∞)) =
            fun t : ℕ ↦ ENNReal.ofReal (β * (γ ^ t * |ω.2 (ω.1 t, t)|)) := by
          ext t
          exact ENNReal.ofReal_coe_nnreal.symm
        rw [heq]
        exact hω.ne
      exact NNReal.summable_coe.mpr ((ENNReal.tsum_coe_ne_top_iff_summable (f := a)).mp hcoe)
    simpa only [inv_mul_cancel_left₀ hβ.ne'] using hsumm_β.mul_left β⁻¹
  let F_lim : MarkovModulatedSpace κ → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.exp (β * ∑' t : ℕ, γ ^ t * |ω.2 (ω.1 t, t)|))
  have hF_mono : Monotone F := fun m n hmn ω ↦ by
    dsimp only [F]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ hβ.le))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun t _ _ ↦ mul_nonneg (pow_nonneg hγ₀.le t) (abs_nonneg _)
  have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 (F_lim ω)) := by
    filter_upwards [hsumm] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul hω.hasSum.tendsto_sum_nat))
  have hlim_lint : Tendsto (fun n ↦ ∫⁻ ω, F n ω ∂P) atTop (𝓝 (∫⁻ ω, F_lim ω ∂P)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hF_meas n).aemeasurable)
      (Eventually.of_forall fun ω m n hmn ↦ hF_mono hmn ω) hF_tendsto
  have hF_lim_le : ∫⁻ ω, F_lim ω ∂P ≤ C ^ (1 / (1 - γ)) :=
    le_of_tendsto hlim_lint (Eventually.of_forall hF_bound)
  have hF_lim_lt_top : ∫⁻ ω, F_lim ω ∂P < ⊤ :=
    hF_lim_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC_lt_top.ne)
  refine ⟨hsumm, ?_⟩
  have htarget_meas : Measurable (fun ω : MarkovModulatedSpace κ ↦
      Real.exp (β * |∑' t : ℕ, γ ^ t * ω.2 (ω.1 t, t)|)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (continuous_abs.measurable.comp (measurable_tsum_nat hterm_meas)))
  refine ⟨htarget_meas.aestronglyMeasurable, ?_⟩
  have hae_dom : ∀ᵐ ω ∂P,
      ‖Real.exp (β * |∑' t : ℕ, γ ^ t * ω.2 (ω.1 t, t)|)‖ₑ ≤ F_lim ω := by
    filter_upwards [hsumm] with ω hω
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ?_ hβ.le))
    have hnorm_sum : Summable (fun t : ℕ ↦ ‖γ ^ t * ω.2 (ω.1 t, t)‖) :=
      hω.congr fun t ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le t)]
    calc |∑' t : ℕ, γ ^ t * ω.2 (ω.1 t, t)|
        ≤ ∑' t : ℕ, ‖γ ^ t * ω.2 (ω.1 t, t)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ = ∑' t : ℕ, γ ^ t * |ω.2 (ω.1 t, t)| := by
          refine tsum_congr fun t ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le t)]
  exact (lintegral_mono_ae hae_dom).trans_lt hF_lim_lt_top

/-- **Proposition 2 (`\label{prop:exponential_moments}`, general probability space)**: for any
Markov-modulated array `(K, X)` on `(Ω, P)` with `0 < γ < 1` and `β > 0`, finiteness of
$\mathbb{E}[\exp(\beta |X_{l,0}|)]$ for every accessible state `l` implies almost-sure absolute
summability of $\sum_{t=0}^{\infty} \gamma^t X_{K_t, t}$ and integrability of
$\exp(\beta |\sum_{t=0}^{\infty} \gamma^t X_{K_t, t}|)$. -/
theorem integrable_exp_abs_tsum_of_hasLaw {Ω κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace Ω] {P : Measure Ω}
    {ν₀ : ProbabilityMeasure κ} {Q : κ → ProbabilityMeasure κ}
    {μ : κ → ProbabilityMeasure ℝ} {K : ℕ → Ω → κ} {X : κ → ℕ → Ω → ℝ}
    (hK : HasLaw (fun ω t ↦ K t ω)
      (markovChainLaw (ν₀ : Measure κ) (transitionKernel Q)) P)
    (hX_indep : iIndepFun (fun p : κ × ℕ ↦ X p.1 p.2) P)
    (hKX : IndepFun (fun ω t ↦ K t ω) (fun ω (p : κ × ℕ) ↦ X p.1 p.2 ω) P)
    (hX_law : ∀ l t, HasLaw (X l t) (μ l) P)
    {γ β : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hβ : 0 < β)
    (hexp : ∀ l : κ, IsAccessible ν₀ Q l →
      Integrable (fun x : ℝ ↦ Real.exp (β * |x|)) (μ l : Measure ℝ)) :
    (∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ γ ^ t * |X (K t ω) t ω|)) ∧
      Integrable (fun ω : Ω ↦ Real.exp (β * |∑' t : ℕ, γ ^ t * X (K t ω) t ω|)) P := by
  have hj := hasLaw_prodMk_markovModulatedMeasure hK hX_indep hKX hX_law
  obtain ⟨hsumm_c, hint_c⟩ :=
    integrable_exp_abs_tsum_modulated_of_isAccessible ν₀ Q μ hγ₀ hγ₁ hβ hexp
  have hsum_meas : Measurable (fun z : MarkovModulatedSpace κ ↦
      ∑' t : ℕ, γ ^ t * z.2 (z.1 t, t)) :=
    measurable_tsum_nat fun t ↦ measurable_const.mul (measurable_modulatedTerm
      (X := fun (l : κ) (z : MarkovModulatedSpace κ) ↦ z.2 (l, t))
      ((measurable_pi_apply t).comp measurable_fst)
      fun l ↦ (measurable_pi_apply (l, t)).comp measurable_snd)
  refine ⟨?_, ?_⟩
  · have hsumm_set : MeasurableSet {z : MarkovModulatedSpace κ |
        Summable (fun t : ℕ ↦ γ ^ t * |z.2 (z.1 t, t)|)} := by
      rw [show {z : MarkovModulatedSpace κ | Summable (fun t : ℕ ↦ γ ^ t * |z.2 (z.1 t, t)|)} =
          {z : MarkovModulatedSpace κ |
            ∃ s : ℝ, Tendsto (fun n ↦ ∑ t ∈ Finset.range n, γ ^ t * |z.2 (z.1 t, t)|)
              atTop (𝓝 s)} from by
        ext z
        refine ⟨fun hz ↦ ⟨_, hz.hasSum.tendsto_sum_nat⟩, fun ⟨s, hs⟩ ↦ ?_⟩
        exact (hasSum_iff_tendsto_nat_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg hγ₀.le t)
          (abs_nonneg _)) s).mpr hs |>.summable]
      let F : ℕ → MarkovModulatedSpace κ → ℝ := fun n z ↦
        ∑ t ∈ Finset.range n, γ ^ t * |z.2 (z.1 t, t)|
      have hF : ∀ n, Measurable (F n) := fun n ↦
        Finset.measurable_sum (Finset.range n) fun t _ ↦
          measurable_const.mul (continuous_abs.measurable.comp (measurable_modulatedTerm
            (X := fun (l : κ) (z : MarkovModulatedSpace κ) ↦ z.2 (l, t))
            ((measurable_pi_apply t).comp measurable_fst)
            fun l ↦ (measurable_pi_apply (l, t)).comp measurable_snd))
      rw [show {z | ∃ s : ℝ, Tendsto (fun n ↦ F n z) atTop (𝓝 s)} =
          ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
            {z | dist (F m z) (F n z) < 1 / ((k : ℝ) + 1)} from by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
        rw [show (∃ s : ℝ, Tendsto (fun n ↦ F n z) atTop (𝓝 s)) ↔
            CauchySeq (fun n ↦ F n z) from
          ⟨fun ⟨s, hs⟩ ↦ hs.cauchySeq, fun hc ↦ cauchySeq_tendsto_of_complete hc⟩,
          Metric.cauchySeq_iff]
        refine ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans hk⟩]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
          MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
            measurableSet_lt (continuous_dist.measurable.comp ((hF m).prodMk (hF n)))
              measurable_const
    exact (hj.ae_iff (measurableSet_setOfPred.mp hsumm_set)).mpr hsumm_c
  · have hexp_meas : Measurable (fun z : MarkovModulatedSpace κ ↦
        Real.exp (β * |∑' t : ℕ, γ ^ t * z.2 (z.1 t, t)|)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        (continuous_abs.measurable.comp hsum_meas))
    exact (integrable_map_measure hexp_meas.aestronglyMeasurable hj.aemeasurable).mp
      (hj.map_eq.symm ▸ hint_c)

end ExponentialMomentsSeries

/-! ### 4. Property Transfer for Fixed Points of the Distributional Bellman Operator -/

section PropertyTransferTheorem

/-- When `transProb pairLaw j j' ≠ 0`, an almost-sure bound `|p.1| ≤ K` under `pairLaw j`
transfers to `condRewardLaw pairLaw j j'`. -/
theorem ae_abs_le_condRewardLaw_of_transProb_ne_zero {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {j j' : Fin d}
    (hj' : transProb pairLaw j j' ≠ 0) {K : ℝ}
    (hbound : ∀ᵐ p ∂(pairLaw j : Measure (ℝ × Fin d)), |p.1| ≤ K) :
    ∀ᵐ r ∂(condRewardLaw pairLaw j j' : Measure ℝ), |r| ≤ K := by
  have hmeas_set : MeasurableSet {r : ℝ | |r| ≤ K} :=
    measurableSet_Iic.preimage continuous_abs.measurable
  rw [toMeasure_condRewardLaw_of_transProb_ne_zero pairLaw hj',
    ae_map_iff measurable_fst.aemeasurable hmeas_set]
  rw [ProbabilityTheory.cond, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero]
  exact Or.inr (ae_iff.mp (ae_restrict_of_ae hbound))

/-- Disintegration equivalence for integrability of `p ↦ f p.1` under `pairLaw j` in terms of
all conditional reward laws `condRewardLaw pairLaw j j'` with `transProb pairLaw j j' ≠ 0`. -/
theorem integrable_fst_pairLaw_iff {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (j : Fin d) {f : ℝ → ℝ}
    (hf : Measurable f) :
    Integrable (fun p : ℝ × Fin d ↦ f p.1) (pairLaw j : Measure (ℝ × Fin d)) ↔
      ∀ j' : Fin d, transProb pairLaw j j' ≠ 0 →
        Integrable f (condRewardLaw pairLaw j j' : Measure ℝ) := by
  rw [pairLaw_eq_sum_transProb_smul_condRewardLaw_prod_dirac pairLaw j, Measure.sum_fintype,
    integrable_finsetSum_measure]
  refine ⟨fun h j' hj' ↦ ?_, fun h j' _ ↦ ?_⟩
  · have h_prod := (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hj') ENNReal.coe_ne_top).mp
      (h j' (Finset.mem_univ j'))
    have h_fst : Integrable f
        (((condRewardLaw pairLaw j j' : Measure ℝ).prod (Measure.dirac j')).map Prod.fst) :=
      (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mpr h_prod
    simpa only [Measure.map_fst_prod, measure_univ, one_smul] using h_fst
  · by_cases hj' : transProb pairLaw j j' = 0
    · simp [hj']
    · refine (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hj') ENNReal.coe_ne_top).mpr ?_
      have h_fst : Integrable f
          (((condRewardLaw pairLaw j j' : Measure ℝ).prod (Measure.dirac j')).map Prod.fst) := by
        simpa only [Measure.map_fst_prod, measure_univ, one_smul] using h j' hj'
      exact (integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).mp h_fst

private noncomputable def pairStepInit {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    ProbabilityMeasure (Fin d × Fin d) :=
  (bellmanTransition pairLaw i).map (fun j ↦ (i, j))

@[simp]
private lemma toMeasure_pairStepInit_apply_singleton {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i a b : Fin d) :
    (pairStepInit pairLaw i : Measure (Fin d × Fin d)) {(a, b)} =
      if i = a then (transProb pairLaw i b : ℝ≥0∞) else 0 := by
  rw [pairStepInit, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, b))]
  by_cases hia : i = a
  · subst hia
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      show (fun m : Fin d ↦ (i, m)) ⁻¹' {(i, b)} = {b} from by ext m; simp,
      toMeasure_bellmanTransition_apply_singleton]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hia h)),
      show (fun m : Fin d ↦ (i, m)) ⁻¹' {(a, b)} = ∅ from by ext m; simp [hia], measure_empty]

private lemma bellmanProcessMeasure_dirac_cylinder {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) (T : ℕ) (path : ℕ → Fin d) :
    bellmanProcessMeasure (diracStateMeasure i) pairLaw
        {ω : BellmanProcessSpace d | ∀ t ≤ T, ω.1 t = path t} =
      (if path 0 = i then 1 else 0) *
        ∏ t ∈ Finset.range T, (transProb pairLaw (path t) (path (t + 1)) : ℝ≥0∞) := by
  rw [show {ω : BellmanProcessSpace d | ∀ t ≤ T, ω.1 t = path t} =
      {w : ℕ → Fin d | ∀ t ≤ T, w t = path t} ×ˢ Set.univ from by ext ω; simp,
    bellmanProcessMeasure_def, Measure.prod_prod, measure_univ, mul_one]
  let w_fin : Fin (T + 1) → Fin d := fun k ↦ path k.1
  have hpre : {w : ℕ → Fin d | ∀ t ≤ T, w t = path t} =
      (fun (w : ℕ → Fin d) (k : Fin (T + 1)) ↦ w k.1) ⁻¹' {w_fin} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, w_fin]
    exact ⟨fun h k ↦ h k.1 (Nat.lt_succ_iff.mp k.2), fun h t ht ↦ h ⟨t, Nat.lt_succ_of_le ht⟩⟩
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton w_fin),
    markovChainLaw_map_prefix_apply_singleton, toMeasure_diracStateMeasure,
    Measure.dirac_apply' _ (measurableSet_singleton (w_fin 0))]
  congr 1
  · simp [w_fin, Pi.single_apply, eq_comm]
  · simp only [w_fin, Fin.val_castSucc, Fin.val_succ,
      transitionKernel_bellmanTransition_apply_singleton]
    exact Fin.prod_univ_eq_prod_range
      (fun t ↦ (transProb pairLaw (path t) (path (t + 1)) : ℝ≥0∞)) T

private lemma hasLaw_pairChain_dirac {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    HasLaw (fun (ω : BellmanProcessSpace d) t ↦ (ω.1 t, ω.1 (t + 1)))
      (markovChainLaw (pairStepInit pairLaw i : Measure (Fin d × Fin d))
        (transitionKernel (pairStepKernel pairLaw)))
      (bellmanProcessMeasure (diracStateMeasure i) pairLaw) := by
  let K : ℕ → BellmanProcessSpace d → Fin d × Fin d := fun t ω ↦ (ω.1 t, ω.1 (t + 1))
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton
    (pairStepInit pairLaw i : Measure (Fin d × Fin d))
    (transitionKernel (pairStepKernel pairLaw)) fun t ↦
      (((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).comp
        measurable_fst).aemeasurable).mpr fun n w ↦ ?_
  rw [prefixLaw_def, blockLaw_def, Measure.map_apply
    (measurable_pi_iff.2 fun t ↦ ((measurable_pi_apply t.1).prodMk
      (measurable_pi_apply (t.1 + 1))).comp measurable_fst) (measurableSet_singleton w)]
  change (bellmanProcessMeasure (diracStateMeasure i) pairLaw)
      ((fun ω (t : Fin (n + 1)) ↦ K t.1 ω) ⁻¹' {w}) = _
  by_cases hcompat : ∀ t : Fin n, (w t.castSucc).2 = (w t.succ).1
  · let path : ℕ → Fin d := fun s ↦
      if hs0 : s = 0 then (w 0).1
      else if hs : s - 1 < n + 1 then (w ⟨s - 1, hs⟩).2 else (w 0).1
    have hpath0 : path 0 = (w 0).1 := by simp [path]
    have hpath_succ : ∀ t : Fin (n + 1), path (t.1 + 1) = (w t).2 := fun t ↦ by
      simp only [path, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, t.isLt]
    have hpath_cast : ∀ t : Fin (n + 1), path t.1 = (w t).1 := fun t ↦
      Fin.cases hpath0 (fun k ↦ by
        rw [Fin.val_succ, ← hcompat k]; exact hpath_succ k.castSucc) t
    have hpre_eq : (fun (ω : BellmanProcessSpace d) (t : Fin (n + 1)) ↦ K t.1 ω) ⁻¹' {w} =
        {ω : BellmanProcessSpace d | ∀ s ≤ n + 1, ω.1 s = path s} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq, K]
      refine ⟨fun h s hs ↦ ?_, fun h t ↦ Prod.ext
        ((h t.1 (Nat.le_succ_of_le (Nat.lt_succ_iff.mp t.isLt))).trans (hpath_cast t))
        ((h (t.1 + 1) (Nat.add_le_add_right (Nat.lt_succ_iff.mp t.isLt) 1)).trans
          (hpath_succ t))⟩
      rcases s with _ | m
      · exact (congrArg Prod.fst (h 0)).trans hpath0.symm
      · have hm : m < n + 1 := Nat.lt_of_succ_le hs
        exact (congrArg Prod.snd (h ⟨m, hm⟩)).trans (hpath_succ ⟨m, hm⟩).symm
    rw [hpre_eq, bellmanProcessMeasure_dirac_cylinder pairLaw i (n + 1) path,
      ← Fin.prod_univ_eq_prod_range _ (n + 1),
      show (∏ t : Fin (n + 1), (transProb pairLaw (path t.1) (path (t.1 + 1)) : ℝ≥0∞)) =
        ∏ t : Fin (n + 1), (transProb pairLaw (w t).1 (w t).2 : ℝ≥0∞) from
        Finset.prod_congr rfl fun t _ ↦ by rw [hpath_cast t, hpath_succ t],
      Fin.prod_univ_succ, ← mul_assoc, hpath0,
      toMeasure_pairStepInit_apply_singleton pairLaw i (w 0).1 (w 0).2]
    have hinit_eq :
        (if (w 0).1 = i then (1 : ℝ≥0∞) else 0) * (transProb pairLaw (w 0).1 (w 0).2) =
        if i = (w 0).1 then (transProb pairLaw i (w 0).2 : ℝ≥0∞) else 0 := by
      by_cases hwi : (w 0).1 = i
      · subst hwi; simp
      · simp [hwi, Ne.symm hwi]
    rw [hinit_eq]
    congr 1
    exact Finset.prod_congr rfl fun t _ ↦ by
      rw [transitionKernel_pairStepKernel_apply_singleton,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hcompat t))), hcompat t]
  · push Not at hcompat
    obtain ⟨t₀, ht₀⟩ := hcompat
    rw [show (fun (ω : BellmanProcessSpace d) (t : Fin (n + 1)) ↦ K t.1 ω) ⁻¹' {w} = ∅ from by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
          Set.mem_empty_iff_false, iff_false, K]
        intro h
        exact ht₀ ((congrArg Prod.snd (h t₀.castSucc)).symm.trans
          (congrArg Prod.fst (h t₀.succ))),
      measure_empty]
    exact (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t₀) (by
      rw [transitionKernel_pairStepKernel_apply_singleton,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (ht₀ h))]))).symm

private lemma reaches_of_isAccessible_pairStepInit {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i j j' : Fin d}
    (hacc : IsAccessible (pairStepInit pairLaw i) (pairStepKernel pairLaw) (j, j')) :
    Reaches (bellmanTransition pairLaw) i j ∧ transProb pairLaw j j' ≠ 0 := by
  obtain ⟨⟨a, b⟩, hab_pos, hreach⟩ :=
    (isAccessible_iff_exists_reaches (pairStepInit pairLaw i) (pairStepKernel pairLaw) (j, j')).mp
      hacc
  rw [reaches_def, Kernel.reaches_def] at hreach
  obtain ⟨t, ht_pos⟩ := hreach
  rw [toMeasure_pairStepInit_apply_singleton] at hab_pos
  have hia : i = a := by
    by_contra hne
    simp [hne] at hab_pos
  subst hia
  simp only [↓reduceIte, ENNReal.coe_pos] at hab_pos
  have hib_reach : Reaches (bellmanTransition pairLaw) i b :=
    Kernel.reaches_of_pos (by
      rw [transitionKernel_apply, toMeasure_bellmanTransition_apply_singleton]
      exact ENNReal.coe_pos.mpr hab_pos)
  suffices hgen : ∀ (t : ℕ) (x y : Fin d × Fin d),
      0 < ((transitionKernel (pairStepKernel pairLaw) ^ t) x) {y} →
      (x = y ∨ (Reaches (bellmanTransition pairLaw) x.2 y.1 ∧
        transProb pairLaw y.1 y.2 ≠ 0)) by
    rcases hgen t (i, b) (j, j') ht_pos with h_eq | ⟨hbj, hjj'⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h_eq
      exact ⟨Kernel.Reaches.refl i, hab_pos.ne'⟩
    · exact ⟨hib_reach.trans hbj, hjj'⟩
  intro t
  induction t with
  | zero =>
    intro x y h
    rw [pow_zero, show (1 : Kernel (Fin d × Fin d) (Fin d × Fin d)) = Kernel.id from rfl,
      Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)] at h
    by_cases hxy : x = y
    · exact Or.inl hxy
    · simp [hxy] at h
  | succ t ih =>
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ h
    rw [Kernel.pow_add, pow_one,
      Kernel.comp_apply' _ _ _ (measurableSet_singleton (y1, y2)), lintegral_fintype,
      pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff] at h
    push Not at h
    obtain ⟨⟨u, v⟩, _, huv⟩ := h
    rw [mul_ne_zero_iff, transitionKernel_pairStepKernel_apply_singleton] at huv
    by_cases hxu : x2 = u
    · subst hxu
      simp only [↓reduceIte, ENNReal.coe_ne_zero] at huv
      rcases ih (x2, v) (y1, y2) (pos_iff_ne_zero.mpr huv.1) with h_eq | ⟨hvy1, hy12⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h_eq
        exact Or.inr ⟨Kernel.Reaches.refl x2, huv.2⟩
      · have hx2v : Reaches (bellmanTransition pairLaw) x2 v :=
          Kernel.reaches_of_pos (by
            rw [transitionKernel_apply, toMeasure_bellmanTransition_apply_singleton]
            exact ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr huv.2))
        exact Or.inr ⟨hx2v.trans hvy1, hy12⟩
    · simp [hxu] at huv

private lemma ae_bellmanProcessMeasure_dirac_reaches_and_transProb_ne_zero {d : ℕ}
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    ∀ᵐ ω ∂bellmanProcessMeasure (diracStateMeasure i) pairLaw,
      ∀ t : ℕ, Reaches (bellmanTransition pairLaw) i (ω.1 t) ∧
        transProb pairLaw (ω.1 t) (ω.1 (t + 1)) ≠ 0 := by
  have hmc := ae_isAccessible_markovChainLaw (pairStepInit pairLaw i) (pairStepKernel pairLaw)
  have hlaw := hasLaw_pairChain_dirac pairLaw i
  have hset : MeasurableSet {w : ℕ → Fin d × Fin d |
      ∀ t : ℕ, IsAccessible (pairStepInit pairLaw i) (pairStepKernel pairLaw) (w t)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun t ↦
      measurableSet_setOfPred.mpr ((Measurable.of_discrete
        (f := IsAccessible (pairStepInit pairLaw i) (pairStepKernel pairLaw))).comp
        (measurable_pi_apply t))
  have hae_acc : ∀ᵐ ω ∂bellmanProcessMeasure (diracStateMeasure i) pairLaw,
      ∀ t : ℕ, IsAccessible (pairStepInit pairLaw i) (pairStepKernel pairLaw)
        (ω.1 t, ω.1 (t + 1)) :=
    (hlaw.ae_iff (measurableSet_setOfPred.mp hset)).mpr hmc
  filter_upwards [hae_acc] with ω hω t
  exact reaches_of_isAccessible_pairStepInit pairLaw (hω t)

/-- **Theorem 3, Part 1 (`\label{thm:property_transfer}`)**: if `η` is a fixed point of
`bellmanOp γ pairLaw` with `0 < γ < 1` and `|R_j| ≤ K` almost surely for all `j` reachable
from `i`, then `|g| ≤ K / (1 - γ)` almost surely under `η i`. -/
theorem bellmanOp_fixedPoint_ae_abs_le_of_reaches {d : ℕ} {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η)
    (i : Fin d) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ j : Fin d, Reaches (bellmanTransition pairLaw) i j →
      ∀ᵐ p ∂(pairLaw j : Measure (ℝ × Fin d)), |p.1| ≤ K) :
    ∀ᵐ g ∂(η i : Measure ℝ), |g| ≤ K / (1 - γ) := by
  have _ := hK
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  set P_i := bellmanProcessMeasure (diracStateMeasure i) pairLaw
  have hmeas_set : MeasurableSet {g : ℝ | |g| ≤ K / (1 - γ)} :=
    measurableSet_Iic.preimage continuous_abs.measurable
  rw [(hasLaw_bellmanSeriesRV_of_fixedPoint d hγ₀ hγ₁ pairLaw hfix i).1,
    ae_map_iff (measurable_bellmanSeriesRV γ).aemeasurable hmeas_set]
  have hae_coord : ∀ᵐ ω ∂P_i, ∀ (q : Fin d × Fin d) (t : ℕ),
      Reaches (bellmanTransition pairLaw) i q.1 →
      transProb pairLaw q.1 q.2 ≠ 0 →
      |ω.2 (q, t)| ≤ K := by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro t
    by_cases hreach : Reaches (bellmanTransition pairLaw) i q.1
    · by_cases htp : transProb pairLaw q.1 q.2 ≠ 0
      · have hcond := ae_abs_le_condRewardLaw_of_transProb_ne_zero pairLaw htp (hbound q.1 hreach)
        have hlaw_qt := hasLaw_bellmanRewardArray (diracStateMeasure i) pairLaw q.1 q.2 t
        have hmeas_set_r : MeasurableSet {r : ℝ | |r| ≤ K} :=
          (measurableSet_Iic (a := K)).preimage continuous_abs.measurable
        have hae_qt : ∀ᵐ ω ∂P_i, |ω.2 (q, t)| ≤ K :=
          (hlaw_qt.ae_iff (measurableSet_setOfPred.mp hmeas_set_r)).mpr hcond
        filter_upwards [hae_qt] with ω hω _ _
        exact hω
      · exact Eventually.of_forall fun _ _ htp' ↦ False.elim (htp htp')
    · exact Eventually.of_forall fun _ hreach' _ ↦ False.elim (hreach hreach')
  filter_upwards [ae_bellmanProcessMeasure_dirac_reaches_and_transProb_ne_zero pairLaw i,
    hae_coord] with ω hchain hrew
  have hterm_le : ∀ t : ℕ, ‖γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t)‖ ≤ K * γ ^ t := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le t), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hrew (ω.1 t, ω.1 (t + 1)) t (hchain t).1 (hchain t).2) (pow_nonneg hγ₀.le t)
  have hgeom : Summable (fun t : ℕ ↦ K * γ ^ t) :=
    (summable_geometric_of_lt_one hγ₀.le hγ₁).mul_left K
  have hnorm_sum : Summable (fun t : ℕ ↦ ‖γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  calc |bellmanSeriesRV γ ω|
      ≤ ∑' t : ℕ, ‖γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' t : ℕ, K * γ ^ t := hnorm_sum.tsum_le_tsum hterm_le hgeom
    _ = K * (1 - γ)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hγ₀.le hγ₁]
    _ = K / (1 - γ) := (div_eq_mul_inv K (1 - γ)).symm

/-- **Theorem 3, Part 2 (`\label{thm:property_transfer}`)**: if `η` is a fixed point of
`bellmanOp γ pairLaw` with `0 < γ < 1` and `exp (β * |R_j|)` is integrable for some `β > 0`
and all `j` reachable from `i`, then `exp (β * |g|)` is integrable under `η i`. -/
theorem bellmanOp_fixedPoint_integrable_exp_abs_of_reaches {d : ℕ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η)
    (i : Fin d) {β : ℝ} (hβ : 0 < β)
    (hexp : ∀ j : Fin d, Reaches (bellmanTransition pairLaw) i j →
      Integrable (fun p : ℝ × Fin d ↦ Real.exp (β * |p.1|)) (pairLaw j : Measure (ℝ × Fin d))) :
    Integrable (fun g : ℝ ↦ Real.exp (β * |g|)) (η i : Measure ℝ) := by
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  set P_i := bellmanProcessMeasure (diracStateMeasure i) pairLaw
  rw [(hasLaw_bellmanSeriesRV_of_fixedPoint d hγ₀ hγ₁ pairLaw hfix i).1]
  have hmeas : Measurable (fun g : ℝ ↦ Real.exp (β * |g|)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul continuous_abs.measurable)
  refine (integrable_map_measure hmeas.aestronglyMeasurable
    (measurable_bellmanSeriesRV γ).aemeasurable).mpr ?_
  have hcond_exp : ∀ q : Fin d × Fin d,
      IsAccessible (pairStepInit pairLaw i) (pairStepKernel pairLaw) q →
      Integrable (fun r : ℝ ↦ Real.exp (β * |r|))
        (condRewardLaw pairLaw q.1 q.2 : Measure ℝ) := by
    rintro ⟨j, j'⟩ hacc
    obtain ⟨hreach, htp⟩ := reaches_of_isAccessible_pairStepInit pairLaw hacc
    exact (integrable_fst_pairLaw_iff pairLaw j hmeas).mp (hexp j hreach) j' htp
  exact (integrable_exp_abs_tsum_of_hasLaw
    (ν₀ := pairStepInit pairLaw i) (Q := pairStepKernel pairLaw)
    (μ := fun q : Fin d × Fin d ↦ condRewardLaw pairLaw q.1 q.2)
    (K := fun t (ω : BellmanProcessSpace d) ↦ (ω.1 t, ω.1 (t + 1)))
    (X := fun q t (ω : BellmanProcessSpace d) ↦ ω.2 (q, t))
    (hasLaw_pairChain_dirac pairLaw i)
    (iIndepFun_bellmanRewardArray (diracStateMeasure i) pairLaw)
    ((indepFun_chain_bellmanRewardArray (diracStateMeasure i) pairLaw).comp
      (measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
      measurable_id)
    (fun q t ↦ hasLaw_bellmanRewardArray (diracStateMeasure i) pairLaw q.1 q.2 t)
    hγ₀ hγ₁ hβ hcond_exp).2

/-- **Theorem 3, Part 3 (`\label{thm:property_transfer}`)**: if `η` is a fixed point of
`bellmanOp γ pairLaw` with `0 < γ < 1` and `|R_j| ^ p` is integrable for some `p ≥ 1` and all
`j` reachable from `i`, then `|g| ^ p` is integrable under `η i`. -/
theorem bellmanOp_fixedPoint_integrable_rpow_abs_of_reaches {d : ℕ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η)
    (i : Fin d) {p : ℝ} (hp : 1 ≤ p)
    (hrpow : ∀ j : Fin d, Reaches (bellmanTransition pairLaw) i j →
      Integrable (fun z : ℝ × Fin d ↦ |z.1| ^ p) (pairLaw j : Measure (ℝ × Fin d))) :
    Integrable (fun g : ℝ ↦ |g| ^ p) (η i : Measure ℝ) := by
  classical
  have : NeZero d := ⟨(Fin.pos i).ne'⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set P_i := bellmanProcessMeasure (diracStateMeasure i) pairLaw
  set P_chain := markovChainLaw (diracStateMeasure i : Measure (Fin d))
    (transitionKernel (bellmanTransition pairLaw))
  set P_rew := Measure.infinitePi
    (fun q : (Fin d × Fin d) × ℕ ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))
  rw [(hasLaw_bellmanSeriesRV_of_fixedPoint d hγ₀ hγ₁ pairLaw hfix i).1]
  have hrpow_meas : Measurable (fun g : ℝ ↦ |g| ^ p) :=
    (Real.continuous_rpow_const hp_pos.le).measurable.comp continuous_abs.measurable
  refine (integrable_map_measure hrpow_meas.aestronglyMeasurable
    (measurable_bellmanSeriesRV γ).aemeasurable).mpr ?_
  have hcond_rpow : ∀ q : Fin d × Fin d,
      Reaches (bellmanTransition pairLaw) i q.1 →
      transProb pairLaw q.1 q.2 ≠ 0 →
      Integrable (fun r : ℝ ↦ |r| ^ p) (condRewardLaw pairLaw q.1 q.2 : Measure ℝ) := by
    intro q hreach htp
    exact (integrable_fst_pairLaw_iff pairLaw q.1 hrpow_meas).mp (hrpow q.1 hreach) q.2 htp
  let M : Fin d × Fin d → ℝ≥0∞ := fun q ↦
    ∫⁻ r : ℝ, ENNReal.ofReal (|r| ^ p) ∂(condRewardLaw pairLaw q.1 q.2 : Measure ℝ)
  have hM_lt_top : ∀ q : Fin d × Fin d,
      Reaches (bellmanTransition pairLaw) i q.1 →
      transProb pairLaw q.1 q.2 ≠ 0 → M q < ⊤ := fun q hreach htp ↦ by
    have hfin := (hcond_rpow q hreach htp).hasFiniteIntegral
    rw [HasFiniteIntegral] at hfin
    simp only [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p)] at hfin
    exact hfin
  let relSet : Finset (Fin d × Fin d) :=
    Finset.univ.filter fun q : Fin d × Fin d ↦
      Reaches (bellmanTransition pairLaw) i q.1 ∧ transProb pairLaw q.1 q.2 ≠ 0
  let C_p : ℝ≥0∞ := relSet.sup M
  have hC_lt_top : C_p < ⊤ :=
    (Finset.sup_lt_iff WithTop.top_pos).mpr fun q hq ↦
      hM_lt_top q (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2
  let q_exp : ℝ≥0∞ := ENNReal.ofReal p
  have hq_ge_one : 1 ≤ q_exp := ENNReal.one_le_ofReal.mpr hp
  have hq_ne_zero : q_exp ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_ne_top : q_exp ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_toReal : q_exp.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  let Y : ℕ → BellmanProcessSpace d → ℝ := fun t ω ↦ γ ^ t * ω.2 ((ω.1 t, ω.1 (t + 1)), t)
  have hY_meas : ∀ t : ℕ, Measurable (Y t) := fun t ↦
    measurable_const.mul (measurable_modulatedTerm
      (X := fun q (ω : BellmanProcessSpace d) ↦ ω.2 (q, t))
      (((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))).comp measurable_fst)
      fun q ↦ (measurable_pi_apply (q, t)).comp measurable_snd)
  have hY_lint : ∀ t : ℕ,
      ∫⁻ ω : BellmanProcessSpace d, ‖Y t ω‖ₑ ^ p ∂P_i ≤
        (ENNReal.ofReal (γ ^ t)) ^ p * C_p := fun t ↦ by
    have hmeas_int : Measurable (fun ω : BellmanProcessSpace d ↦ ‖Y t ω‖ₑ ^ p) :=
      ((hY_meas t).eNorm).pow_const p
    rw [show P_i = P_chain.prod P_rew from rfl, lintegral_prod _ hmeas_int.aemeasurable]
    have hinner : ∀ w : ℕ → Fin d,
        (∫⁻ x : ((Fin d × Fin d) × ℕ) → ℝ, ‖Y t (w, x)‖ₑ ^ p ∂P_rew) =
        (ENNReal.ofReal (γ ^ t)) ^ p * M (w t, w (t + 1)) := fun w ↦ by
      have hpt : ∀ x : ((Fin d × Fin d) × ℕ) → ℝ,
          ‖Y t (w, x)‖ₑ ^ p =
            (ENNReal.ofReal (γ ^ t)) ^ p * ENNReal.ofReal (|x ((w t, w (t + 1)), t)| ^ p) :=
        fun x ↦ by
          dsimp only [Y]
          rw [Real.eNorm_eq_ofReal_abs, abs_mul,
            abs_of_nonneg (pow_nonneg hγ₀.le t),
            ENNReal.ofReal_mul (pow_nonneg hγ₀.le t),
            ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
      simp_rw [hpt]
      have hmeas_x : Measurable (fun x : ((Fin d × Fin d) × ℕ) → ℝ ↦
          ENNReal.ofReal (|x ((w t, w (t + 1)), t)| ^ p)) :=
        ENNReal.measurable_ofReal.comp
          (hrpow_meas.comp (measurable_pi_apply ((w t, w (t + 1)), t)))
      rw [lintegral_const_mul _ hmeas_x]
      congr 1
      have hcoord_map :
          P_rew.map (fun x : ((Fin d × Fin d) × ℕ) → ℝ ↦ x ((w t, w (t + 1)), t)) =
            (condRewardLaw pairLaw (w t) (w (t + 1)) : Measure ℝ) :=
        Measure.infinitePi_map_eval
          (fun q : (Fin d × Fin d) × ℕ ↦ (condRewardLaw pairLaw q.1.1 q.1.2 : Measure ℝ))
          ((w t, w (t + 1)), t)
      have hmeas_int_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (|r| ^ p)) :=
        ENNReal.measurable_ofReal.comp hrpow_meas
      dsimp only [M]
      rw [← hcoord_map, lintegral_map hmeas_int_r (measurable_pi_apply _)]
    simp_rw [hinner]
    have hmeas_M : Measurable (fun w : ℕ → Fin d ↦ M (w t, w (t + 1))) :=
      (Measurable.of_discrete (f := M)).comp
        ((measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1)))
    rw [lintegral_const_mul _ hmeas_M]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hae_w : ∀ᵐ w ∂P_chain,
        Reaches (bellmanTransition pairLaw) i (w t) ∧
          transProb pairLaw (w t) (w (t + 1)) ≠ 0 := by
      have hchain_ae := ae_bellmanProcessMeasure_dirac_reaches_and_transProb_ne_zero pairLaw i
      have hpair_meas : Measurable (fun w : ℕ → Fin d ↦ (w t, w (t + 1))) :=
        (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
      have hpred_meas : Measurable (fun q : Fin d × Fin d ↦
          Reaches (bellmanTransition pairLaw) i q.1 ∧
            transProb pairLaw q.1 q.2 ≠ 0) :=
        Measurable.of_discrete
      have hmeas_w : Measurable (fun w : ℕ → Fin d ↦
          Reaches (bellmanTransition pairLaw) i (w t) ∧
            transProb pairLaw (w t) (w (t + 1)) ≠ 0) := by
        exact hpred_meas.comp hpair_meas
      have hae_t : ∀ᵐ ω ∂P_i,
          Reaches (bellmanTransition pairLaw) i (ω.1 t) ∧
            transProb pairLaw (ω.1 t) (ω.1 (t + 1)) ≠ 0 := by
        filter_upwards [hchain_ae] with ω hω
        exact hω t
      exact ((hasLaw_bellmanChain (diracStateMeasure i) pairLaw).ae_iff hmeas_w).mp hae_t
    calc ∫⁻ w : ℕ → Fin d, M (w t, w (t + 1)) ∂P_chain
        ≤ ∫⁻ _ : ℕ → Fin d, C_p ∂P_chain := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_w] with w hw
          exact Finset.le_sup (f := M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
      _ = C_p := by simp
  let K_p : ℝ≥0∞ := C_p ^ (1 / p)
  have hK_lt_top : K_p < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hC_lt_top.ne
  have hY_eLp : ∀ t : ℕ, eLpNorm (Y t) q_exp P_i ≤ ENNReal.ofReal (γ ^ t) * K_p := fun t ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne_zero hq_ne_top
      (hY_meas t).aestronglyMeasurable, hq_toReal]
    calc (∫⁻ ω, ‖Y t ω‖ₑ ^ p ∂P_i) ^ (1 / p)
        ≤ ((ENNReal.ofReal (γ ^ t)) ^ p * C_p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (hY_lint t) (by positivity)
      _ = ((ENNReal.ofReal (γ ^ t)) ^ p) ^ (1 / p) * K_p :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (γ ^ t) * K_p := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  have hgeom_partial : ∀ n : ℕ,
      (∑ t ∈ Finset.range n, ENNReal.ofReal (γ ^ t)) ≤ ENNReal.ofReal (1 / (1 - γ)) := fun n ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ pow_nonneg hγ₀.le t)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgeom_eq : (γ ^ n - 1) / (γ - 1) = (1 - γ ^ n) / (1 - γ) := by
      have h1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁.ne
      have h2 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
      field_simp
      ring
    rw [geom_sum_eq hγ₁.ne n, hgeom_eq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ₀.le n]) (by linarith)
  have htri : ∀ m : ℕ,
      eLpNorm (∑ t ∈ Finset.range m, Y t) q_exp P_i ≤
        ∑ t ∈ Finset.range m, eLpNorm (Y t) q_exp P_i := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (eLpNorm_add_le hq_ge_one).trans (add_le_add_left ih _)
  have hpartial_eLp : ∀ n : ℕ,
      eLpNorm (bellmanPartialSum γ n) q_exp P_i ≤ ENNReal.ofReal (1 / (1 - γ)) * K_p := fun n ↦ by
    have hsum_eq : bellmanPartialSum γ n = ∑ t ∈ Finset.range n, Y t := by
      ext ω
      simp [bellmanPartialSum_def, Y]
    rw [hsum_eq]
    calc eLpNorm (∑ t ∈ Finset.range n, Y t) q_exp P_i
        ≤ ∑ t ∈ Finset.range n, eLpNorm (Y t) q_exp P_i := htri n
      _ ≤ ∑ t ∈ Finset.range n, ENNReal.ofReal (γ ^ t) * K_p :=
          Finset.sum_le_sum fun t _ ↦ hY_eLp t
      _ = (∑ t ∈ Finset.range n, ENNReal.ofReal (γ ^ t)) * K_p :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ENNReal.ofReal (1 / (1 - γ)) * K_p :=
          mul_le_mul_of_nonneg_right (hgeom_partial n) (by positivity)
  have hae_conv : ∀ᵐ ω ∂P_i,
      Tendsto (fun n ↦ bellmanPartialSum γ n ω) atTop (𝓝 (bellmanSeriesRV γ ω)) := by
    have hY_one : ∀ t : ℕ, ∫⁻ ω, ‖Y t ω‖ₑ ∂P_i ≤ ENNReal.ofReal (γ ^ t) * K_p := fun t ↦ by
      rw [← eLpNorm_one_eq_lintegral_eNorm (hY_meas t).aestronglyMeasurable]
      exact (eLpNorm_le_eLpNorm_of_exponent_le hq_ge_one).trans (hY_eLp t)
    have htsum_lint :
        (∫⁻ ω, ∑' t : ℕ, ‖Y t ω‖ₑ ∂P_i) ≤ ENNReal.ofReal (1 / (1 - γ)) * K_p := by
      have hY_enorm_meas : ∀ t : ℕ, AEMeasurable (fun ω ↦ ‖Y t ω‖ₑ) P_i :=
        fun t ↦ ((hY_meas t).eNorm : Measurable fun ω ↦ ‖Y t ω‖ₑ).aemeasurable
      rw [lintegral_tsum hY_enorm_meas]
      calc ∑' t : ℕ, ∫⁻ ω, ‖Y t ω‖ₑ ∂P_i
          ≤ ∑' t : ℕ, ENNReal.ofReal (γ ^ t) * K_p := tsum_le_tsum hY_one
        _ = (∑' t : ℕ, ENNReal.ofReal (γ ^ t)) * K_p := ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal (1 / (1 - γ)) * K_p := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [ENNReal.tsum_eq_iSup_nat]
            exact iSup_le hgeom_partial
    have hae_lt_top : ∀ᵐ ω ∂P_i, (∑' t : ℕ, ‖Y t ω‖ₑ) < ⊤ :=
      ae_lt_top (Measurable.tsum fun t ↦ (hY_meas t).eNorm)
        (htsum_lint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_lt_top)).ne
    filter_upwards [hae_lt_top] with ω hω
    have hnorm_sum : Summable (fun t : ℕ ↦ ‖Y t ω‖) := by
      have hcoe : (∑' t : ℕ, (‖Y t ω‖₊ : ℝ≥0∞)) ≠ ⊤ := by
        have heq : (fun t : ℕ ↦ (‖Y t ω‖₊ : ℝ≥0∞)) = fun t : ℕ ↦ ‖Y t ω‖ₑ :=
          funext fun t ↦ (eNorm_eq_nnNorm _).symm
        rw [heq]
        exact hω.ne
      exact NNReal.summable_coe.mpr
        ((ENNReal.tsum_coe_ne_top_iff_summable (f := fun t ↦ ‖Y t ω‖₊)).mp hcoe)
    exact hnorm_sum.of_norm.hasSum.tendsto_sum_nat
  have hlimsup_le :
      Filter.limsup (fun n ↦ eLpNorm (bellmanPartialSum γ n) q_exp P_i) atTop ≤
        ENNReal.ofReal (1 / (1 - γ)) * K_p :=
    (Filter.limsup_le_limsup (Eventually.of_forall hpartial_eLp)
      (hv := isBoundedUnder_const)).trans_eq (limsup_const _)
  have hlim_eLp : eLpNorm (bellmanSeriesRV γ) q_exp P_i ≤ ENNReal.ofReal (1 / (1 - γ)) * K_p :=
    (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n ↦ (measurable_bellmanPartialSum γ n).aestronglyMeasurable)
      (bellmanSeriesRV γ) (measurable_bellmanSeriesRV γ).aestronglyMeasurable hae_conv).trans
      ((Filter.liminf_le_limsup
        (h := isBoundedUnder_of_eventually_le
          (a := ENNReal.ofReal (1 / (1 - γ)) * K_p) (Eventually.of_forall hpartial_eLp))
        (h' := isBoundedUnder_of_eventually_ge (a := 0)
          (Eventually.of_forall fun _ ↦ zero_le))).trans hlimsup_le)
  have hlim_eLp_lt_top : eLpNorm (bellmanSeriesRV γ) q_exp P_i < ⊤ :=
    hlim_eLp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_lt_top)
  have hlint_lt_top := MeasureTheory.lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    hq_ne_zero hq_ne_top hlim_eLp_lt_top
  rw [hq_toReal] at hlint_lt_top
  refine ⟨(hrpow_meas.comp (measurable_bellmanSeriesRV γ)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr :
      (∫⁻ a : BellmanProcessSpace d,
        ‖(fun g : ℝ ↦ |g| ^ p) (bellmanSeriesRV γ a)‖ₑ ∂P_i) =
        ∫⁻ a : BellmanProcessSpace d, ‖bellmanSeriesRV γ a‖ₑ ^ p ∂P_i := by
    refine lintegral_congr fun a ↦ ?_
    dsimp only
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) p),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
      ← Real.eNorm_eq_ofReal_abs]
  change (∫⁻ a : BellmanProcessSpace d,
    ‖(fun g : ℝ ↦ |g| ^ p) (bellmanSeriesRV γ a)‖ₑ ∂P_i) < ⊤
  rw [hcongr]
  exact hlint_lt_top

/-- **Remark 3 (`\label{first_remark}`, global `p ≥ 1` corollary)**: if `0 < γ < 1`, `1 ≤ p`, and
`|R_j| ^ p` is integrable for every `j : Fin d`, then any fixed point `η` of `bellmanOp γ pairLaw`
has finite `p`-th moments in every coordinate `i : Fin d`. -/
theorem bellmanOp_fixedPoint_integrable_rpow_abs_of_all_integrable {d : ℕ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η)
    {p : ℝ} (hp : 1 ≤ p)
    (hrpow : ∀ j : Fin d,
      Integrable (fun z : ℝ × Fin d ↦ |z.1| ^ p) (pairLaw j : Measure (ℝ × Fin d)))
    (i : Fin d) :
    Integrable (fun g : ℝ ↦ |g| ^ p) (η i : Measure ℝ) :=
  bellmanOp_fixedPoint_integrable_rpow_abs_of_reaches hγ₀ hγ₁ pairLaw hfix i hp
    (fun j _ ↦ hrpow j)

/-- **Section 1.1 & Remark 3 (`\label{first_remark}`, global `p = 1` corollary)**: if `0 < γ < 1`
and `|R_j|` is integrable for every `j : Fin d`, then every component `η i` of the fixed point `η`
of `bellmanOp γ pairLaw` has finite first moment (`Integrable id (η i : Measure ℝ)`). -/
theorem bellmanOp_fixedPoint_integrable_id_of_all_integrable {d : ℕ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    {η : Fin d → ProbabilityMeasure ℝ} (hfix : bellmanOp γ pairLaw η = η)
    (hint : ∀ j : Fin d,
      Integrable (fun z : ℝ × Fin d ↦ |z.1|) (pairLaw j : Measure (ℝ × Fin d)))
    (i : Fin d) :
    Integrable id (η i : Measure ℝ) := by
  have habs : Integrable (fun g : ℝ ↦ |g|) (η i : Measure ℝ) := by
    simpa only [Real.rpow_one] using
      bellmanOp_fixedPoint_integrable_rpow_abs_of_all_integrable hγ₀ hγ₁ pairLaw hfix le_rfl
        (fun j ↦ by simpa only [Real.rpow_one] using hint j) i
  exact (integrable_norm_iff aestronglyMeasurable_id).mp (by simpa [Real.norm_eq_abs] using habs)

end PropertyTransferTheorem

end Papers.arxiv_2202_00081
