module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova,
   "Supercentenarian paradox", arXiv:2201.12647, https://arxiv.org/abs/2201.12647. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.HazardAging
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.Distributions.Frechet
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
import PaperLib.Probability.Moments.Central

/-!
# Conditional Survival, Four Tail Regimes, and a Platykurtic Counterexample

Formalization under standard Lean axioms of the conditional survival framework and the four
asymptotic tail regimes from Section 1 (`\label{s1}`) of Vladimir Gurvich and Mariya Naumova,
*Supercentenarian paradox* (`arXiv:2201.12647`), together with the normal tail-decay verification
and a concrete counterexample to the paper's claim regarding platykurtic distributions.

## Main declarations

- `Papers.arxiv_2201_12647.condSurvivalProb`, `Papers.arxiv_2201_12647.betLossProb`:
  conditional survival probability $S_\mu(t + \Delta t) / S_\mu(t)$ and complementary bet-loss
  probability $1 - S_\mu(t + \Delta t) / S_\mu(t)$, with nonnegativity, unit upper bound, and
  identifications with `ProbabilityTheory.cond`.
- `Papers.arxiv_2201_12647.survivalFun_add_eq_zero_of_finite_endpoint`,
  `Papers.arxiv_2201_12647.condSurvivalProb_eq_zero_of_finite_endpoint`,
  `Papers.arxiv_2201_12647.betLossProb_eq_one_of_finite_endpoint`,
  `Papers.arxiv_2201_12647.cond_real_Iic_eq_one_of_finite_endpoint`: finite right-endpoint regime
  where the conditional bet is lost with probability $1$ on $[t_0 - \Delta t, t_0)$.
- `Papers.arxiv_2201_12647.tendsto_div_exp_neg_of_tendsto_condSurvivalProb_zero`,
  `Papers.arxiv_2201_12647.tendsto_condSurvivalProb_zero_of_tendsto_cumHazardFun_sub`,
  `Papers.arxiv_2201_12647.tendsto_condSurvivalProb_zero_of_tendsto_hazardRate`:
  faster-than-exponential tail decay, asymptotic bet loss arbitrarily close to $1$, and sufficient
  cumulative-hazard-increment and hazard-rate divergence criteria.
- `Papers.arxiv_2201_12647.tendsto_condSurvivalProb_of_exponential_tail`,
  `Papers.arxiv_2201_12647.condSurvivalProb_expMeasure`: exponential-tail limit depending only on
  the horizon $\Delta t$, and exact memoryless evaluation on `expMeasure`.
- `Papers.arxiv_2201_12647.tendsto_condSurvivalProb_nhdsGT_zero_of_continuousAt`,
  `Papers.arxiv_2201_12647.tendsto_condSurvivalProb_atTop_frechetScaleMeasure`: small-horizon
  limit $1$ at continuity points of survival, and a heavy-tailed Fréchet example where
  conditional survival even tends to $1$ as $t \to \infty$.
- `Papers.arxiv_2201_12647.survivalFun_gaussianReal`,
  `Papers.arxiv_2201_12647.tendsto_condSurvivalProb_gaussianReal_atTop`: normal survival in terms
  of `gaussianQ` and normal conditional survival decay to $0$ via Mills' ratio.
- `Papers.arxiv_2201_12647.excessKurtosis`,
  `Papers.arxiv_2201_12647.platykurticHeavyTailCounterexample`,
  `Papers.arxiv_2201_12647.excessKurtosis_platykurticHeavyTailCounterexample_lt_zero`,
  `Papers.arxiv_2201_12647.not_tendsto_condSurvivalProb_platykurticHeavyTailCounterexample`:
  atomless nonnegative lifetime distribution with negative excess kurtosis whose conditional
  survival stays constant at $e^{-\Delta t}$ for $t \ge 10$.

## Source correspondence

`main.tex` (`\label{s1}`, lines 107–161):
- Lines 112–123: `condSurvivalProb`, `betLossProb`, and conditional-measure identifications.
- Lines 127–131 (Case 1): `survivalFun_add_eq_zero_of_finite_endpoint`,
  `condSurvivalProb_eq_zero_of_finite_endpoint`, `betLossProb_eq_one_of_finite_endpoint`,
  `cond_real_Iic_eq_one_of_finite_endpoint`.
- Lines 133–136 (Case 2): `tendsto_div_exp_neg_of_tendsto_condSurvivalProb_zero`,
  `tendsto_condSurvivalProb_zero_of_tendsto_cumHazardFun_sub`,
  `tendsto_condSurvivalProb_zero_of_tendsto_hazardRate`.
- Lines 137–140 (Case 3): `tendsto_condSurvivalProb_of_exponential_tail`,
  `condSurvivalProb_expMeasure`.
- Lines 141–145 (Case 4): `tendsto_condSurvivalProb_nhdsGT_zero_of_continuousAt`,
  `tendsto_condSurvivalProb_atTop_frechetScaleMeasure`.
- Lines 149–158: `survivalFun_gaussianReal`, `tendsto_condSurvivalProb_gaussianReal_atTop`.
- Line 160: `excessKurtosis`, `platykurticHeavyTailCounterexample`, and the platykurtic
  counterexample theorems.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12647

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Conditional survival and bet-loss probabilities -/

section ConditionalSurvival

/-- Conditional probability $S_\mu(t + \Delta t) / S_\mu(t)$ of surviving an additional horizon
$\Delta t$ given survival beyond age $t$. -/
def condSurvivalProb (μ : Measure ℝ) (t Δt : ℝ) : ℝ :=
  survivalFun μ (t + Δt) / survivalFun μ t

/-- Definitional expansion of `condSurvivalProb`. -/
theorem condSurvivalProb_def (μ : Measure ℝ) (t Δt : ℝ) :
    condSurvivalProb μ t Δt = survivalFun μ (t + Δt) / survivalFun μ t := by rfl

/-- Conditional survival probability is everywhere nonnegative. -/
theorem condSurvivalProb_nonneg (μ : Measure ℝ) (t Δt : ℝ) :
    0 ≤ condSurvivalProb μ t Δt :=
  div_nonneg (survivalFun_nonneg μ (t + Δt)) (survivalFun_nonneg μ t)

/-- Conditional survival probability is at most $1$ whenever $0 \le \Delta t$. -/
theorem condSurvivalProb_le_one {μ : Measure ℝ} {t Δt : ℝ} (hΔt : 0 ≤ Δt) :
    condSurvivalProb μ t Δt ≤ 1 := by
  rw [condSurvivalProb_def]
  rcases (survivalFun_nonneg μ t).eq_or_lt with ht0 | ht_pos
  · rw [← ht0, div_zero]
    exact zero_le_one
  · exact (div_le_one ht_pos).mpr (antitone_survivalFun μ (le_add_of_nonneg_right hΔt))

/-- For a probability measure `μ`, `condSurvivalProb μ t Δt` equals the conditional probability
`cond μ (Ioi t) (Ioi (t + Δt))` whenever `0 ≤ Δt`. -/
theorem condSurvivalProb_eq_cond_real {μ : Measure ℝ} [IsProbabilityMeasure μ] {t Δt : ℝ}
    (hΔt : 0 ≤ Δt) :
    condSurvivalProb μ t Δt = (ProbabilityTheory.cond μ (Set.Ioi t)).real (Set.Ioi (t + Δt)) := by
  have hinter : Set.Ioi t ∩ Set.Ioi (t + Δt) = Set.Ioi (t + Δt) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, and_iff_right_iff_imp]
    exact fun hx ↦ (le_add_of_nonneg_right hΔt).trans_lt hx
  rw [condSurvivalProb_def, survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi]
  conv_rhs => rw [measureReal_def, ProbabilityTheory.cond_apply measurableSet_Ioi, hinter]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
    div_eq_mul_inv, mul_comm]

/-- Probability `1 - condSurvivalProb μ t Δt` of losing the bet $B(t, \Delta t)$. -/
def betLossProb (μ : Measure ℝ) (t Δt : ℝ) : ℝ :=
  1 - condSurvivalProb μ t Δt

/-- Definitional expansion of `betLossProb`. -/
theorem betLossProb_def (μ : Measure ℝ) (t Δt : ℝ) :
    betLossProb μ t Δt = 1 - condSurvivalProb μ t Δt := by rfl

/-- For a probability measure `μ`, `betLossProb μ t Δt` equals the conditional probability
`cond μ (Ioi t) (Iic (t + Δt))` whenever `0 ≤ Δt` and `0 < survivalFun μ t`. -/
theorem betLossProb_eq_cond_real {μ : Measure ℝ} [IsProbabilityMeasure μ] {t Δt : ℝ}
    (hΔt : 0 ≤ Δt) (ht : 0 < survivalFun μ t) :
    betLossProb μ t Δt = (ProbabilityTheory.cond μ (Set.Ioi t)).real (Set.Iic (t + Δt)) := by
  have hne : μ (Set.Ioi t) ≠ 0 := by
    intro h0
    have hreal : μ.real (Set.Ioi t) = 0 := by simp [measureReal_def, h0]
    rw [← survivalFun_eq_measureReal_Ioi] at hreal
    linarith
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond μ (Set.Ioi t)) :=
    cond_isProbabilityMeasure hne
  rw [betLossProb_def, condSurvivalProb_eq_cond_real hΔt,
    ← Set.compl_Ioi (a := t + Δt), measureReal_compl measurableSet_Ioi, probReal_univ]

end ConditionalSurvival

/-! ### 2. The four tail regimes -/

section TailRegimes

/-! #### Case 1: Finite right endpoint -/

/-- If survival vanishes on `[t₀, ∞)`, then `survivalFun μ (t + Δt) = 0` for all `t₀ - Δt ≤ t`. -/
theorem survivalFun_add_eq_zero_of_finite_endpoint {μ : Measure ℝ} {t₀ t Δt : ℝ}
    (h₀ : ∀ u, t₀ ≤ u → survivalFun μ u = 0) (ht : t₀ - Δt ≤ t) :
    survivalFun μ (t + Δt) = 0 :=
  h₀ (t + Δt) (by linarith)

/-- In the finite right-endpoint regime, conditional survival vanishes for `t₀ - Δt ≤ t`. -/
theorem condSurvivalProb_eq_zero_of_finite_endpoint {μ : Measure ℝ} {t₀ t Δt : ℝ}
    (h₀ : ∀ u, t₀ ≤ u → survivalFun μ u = 0) (ht : t₀ - Δt ≤ t) :
    condSurvivalProb μ t Δt = 0 := by
  rw [condSurvivalProb_def, survivalFun_add_eq_zero_of_finite_endpoint h₀ ht, zero_div]

/-- In the finite right-endpoint regime, `betLossProb μ t Δt = 1` for `t₀ - Δt ≤ t`. -/
theorem betLossProb_eq_one_of_finite_endpoint {μ : Measure ℝ} {t₀ t Δt : ℝ}
    (h₀ : ∀ u, t₀ ≤ u → survivalFun μ u = 0) (ht : t₀ - Δt ≤ t) :
    betLossProb μ t Δt = 1 := by
  rw [betLossProb_def, condSurvivalProb_eq_zero_of_finite_endpoint h₀ ht, sub_zero]

/-- In the finite right-endpoint regime, the conditional measure on `(t, ∞)` assigns probability
`1` to `(t, t + Δt]` whenever `0 ≤ Δt`, `t₀ - Δt ≤ t`, and `0 < survivalFun μ t`. -/
theorem cond_real_Iic_eq_one_of_finite_endpoint {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t₀ t Δt : ℝ} (h₀ : ∀ u, t₀ ≤ u → survivalFun μ u = 0) (hΔt : 0 ≤ Δt)
    (ht : t₀ - Δt ≤ t) (hSt : 0 < survivalFun μ t) :
    (ProbabilityTheory.cond μ (Set.Ioi t)).real (Set.Iic (t + Δt)) = 1 := by
  rw [← betLossProb_eq_cond_real hΔt hSt, betLossProb_eq_one_of_finite_endpoint h₀ ht]

/-! #### Case 2: Faster-than-exponential decay -/

/-- If `survivalFun μ` is positive on `[0, ∞)` and `condSurvivalProb μ t Δt → 0` for every fixed
`Δt > 0`, then `survivalFun μ t / exp (-r * t) → 0` for every `r > 0`, and for every `Δt > 0` and
`ε > 0`, `condSurvivalProb μ t Δt < ε` and `1 - ε < betLossProb μ t Δt` for all sufficiently large
`t`. -/
theorem tendsto_div_exp_neg_of_tendsto_condSurvivalProb_zero {μ : Measure ℝ}
    (hS : ∀ t ≥ (0 : ℝ), 0 < survivalFun μ t)
    (hlim : ∀ Δt > (0 : ℝ), Tendsto (fun t ↦ condSurvivalProb μ t Δt) atTop (𝓝 0)) :
    (∀ r > (0 : ℝ), Tendsto (fun t ↦ survivalFun μ t / Real.exp (-r * t)) atTop (𝓝 0)) ∧
      ∀ Δt > (0 : ℝ), ∀ ε > (0 : ℝ),
        ∃ T : ℝ, ∀ t ≥ T, condSurvivalProb μ t Δt < ε ∧ 1 - ε < betLossProb μ t Δt := by
  refine ⟨fun r hr ↦ ?_, fun Δt hΔt ε hε ↦ ?_⟩
  · obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      ((hlim 1 one_pos).eventually (Iio_mem_nhds (Real.exp_pos (-2 * r))))
    set T : ℝ := max T₀ 0
    have hT_nn : 0 ≤ T := le_max_right T₀ 0
    have hstep : ∀ t ≥ T, survivalFun μ (t + 1) ≤ Real.exp (-2 * r) * survivalFun μ t := by
      intro t ht
      have hSt : 0 < survivalFun μ t := hS t (hT_nn.trans ht)
      have hlt := hT₀ t ((le_max_left T₀ 0).trans ht)
      rw [condSurvivalProb_def, div_lt_iff₀ hSt] at hlt
      exact hlt.le
    have hpow : ∀ n : ℕ,
        survivalFun μ (T + n) ≤ Real.exp (-2 * r * n) * survivalFun μ T := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep_n := hstep (T + n) (le_add_of_nonneg_right (Nat.cast_nonneg n))
        have hadd : T + ((n + 1 : ℕ) : ℝ) = (T + n) + 1 := by push_cast; ring
        have hexp : Real.exp (-2 * r) * Real.exp (-2 * r * n) =
            Real.exp (-2 * r * ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [hadd]
        calc
          survivalFun μ (T + n + 1) ≤ Real.exp (-2 * r) * survivalFun μ (T + n) := hstep_n
          _ ≤ Real.exp (-2 * r) * (Real.exp (-2 * r * n) * survivalFun μ T) :=
              mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = Real.exp (-2 * r * ((n + 1 : ℕ) : ℝ)) * survivalFun μ T := by
              rw [← mul_assoc, hexp]
    have hmaj : Tendsto (fun t : ℝ ↦ survivalFun μ T * Real.exp (2 * r * (T + 1) - r * t))
        atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ 2 * r * (T + 1) - r * t) atTop atBot := by
        have hmul : Tendsto (fun t : ℝ ↦ r * t) atTop atTop :=
          Tendsto.const_mul_atTop hr tendsto_id
        simpa [sub_eq_add_neg] using
          tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hmul)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (2 * r * (T + 1) - r * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp harg
      simpa using hexp.const_mul (survivalFun μ T)
    refine squeeze_zero' (Eventually.of_forall fun t ↦
      div_nonneg (survivalFun_nonneg μ t) (Real.exp_pos _).le) ?_ hmaj
    filter_upwards [eventually_ge_atTop T] with t ht
    set n : ℕ := Nat.floor (t - T)
    have hn_le : (n : ℝ) ≤ t - T := Nat.floor_le (sub_nonneg.mpr ht)
    have ht_lt : t - T < (n : ℝ) + 1 := Nat.lt_floor_add_one (t - T)
    have hS_le : survivalFun μ t ≤ Real.exp (-2 * r * n) * survivalFun μ T :=
      (antitone_survivalFun μ (by linarith)).trans (hpow n)
    have hexp_le : Real.exp (-2 * r * n) / Real.exp (-r * t) ≤
        Real.exp (2 * r * (T + 1) - r * t) := by
      rw [← Real.exp_sub, Real.exp_le_exp]
      nlinarith
    calc
      survivalFun μ t / Real.exp (-r * t)
          ≤ Real.exp (-2 * r * n) * survivalFun μ T / Real.exp (-r * t) :=
            div_le_div_of_nonneg_right hS_le (Real.exp_pos _).le
      _ = survivalFun μ T * (Real.exp (-2 * r * n) / Real.exp (-r * t)) := by ring
      _ ≤ survivalFun μ T * Real.exp (2 * r * (T + 1) - r * t) :=
            mul_le_mul_of_nonneg_left hexp_le (survivalFun_nonneg μ T)
  · obtain ⟨T, hT⟩ := eventually_atTop.mp ((hlim Δt hΔt).eventually (Iio_mem_nhds hε))
    refine ⟨T, fun t ht ↦ ?_⟩
    have hlt := hT t ht
    exact ⟨hlt, by rw [betLossProb_def]; linarith⟩

/-- If `survivalFun μ` is everywhere positive and `cumHazardFun μ (t + Δt) - cumHazardFun μ t`
diverges to `+∞` as `t → +∞`, then `condSurvivalProb μ t Δt → 0`. -/
theorem tendsto_condSurvivalProb_zero_of_tendsto_cumHazardFun_sub {μ : Measure ℝ} {Δt : ℝ}
    (hS : ∀ t : ℝ, 0 < survivalFun μ t)
    (hΛ : Tendsto (fun t ↦ cumHazardFun μ (t + Δt) - cumHazardFun μ t) atTop atTop) :
    Tendsto (fun t ↦ condSurvivalProb μ t Δt) atTop (𝓝 0) := by
  have heq : (fun t ↦ condSurvivalProb μ t Δt) =
      fun t ↦ Real.exp (-(cumHazardFun μ (t + Δt) - cumHazardFun μ t)) := by
    ext t
    rw [condSurvivalProb_def, survivalFun_eq_exp_neg_cumHazardFun (hS (t + Δt)),
      survivalFun_eq_exp_neg_cumHazardFun (hS t), ← Real.exp_sub]
    congr 1
    ring
  rw [heq]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hΛ

/-- If `cdf μ` is absolutely continuous on every `[0, b]`, `survivalFun μ` is everywhere positive,
and `hazardRate μ t → +∞` as `t → +∞`, then `condSurvivalProb μ t Δt → 0` for every `Δt > 0`. -/
theorem tendsto_condSurvivalProb_zero_of_tendsto_hazardRate {μ : Measure ℝ}
    (hac : ∀ b > (0 : ℝ), AbsolutelyContinuousOnInterval (cdf μ) 0 b)
    (hS : ∀ t : ℝ, 0 < survivalFun μ t)
    (hh : Tendsto (hazardRate μ) atTop atTop) {Δt : ℝ} (hΔt : 0 < Δt) :
    Tendsto (fun t ↦ condSurvivalProb μ t Δt) atTop (𝓝 0) := by
  refine tendsto_condSurvivalProb_zero_of_tendsto_cumHazardFun_sub hS ?_
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.mp hh (b / Δt)
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have htT₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ht
  have hsub : Set.uIcc t (t + Δt) ⊆ Set.uIcc 0 (t + Δt) := by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hΔt.le), Set.uIcc_of_le (add_nonneg ht0 hΔt.le)]
    exact fun u hu ↦ ⟨ht0.trans hu.1, hu.2⟩
  have hac_t : AbsolutelyContinuousOnInterval (cdf μ) t (t + Δt) :=
    (hac (t + Δt) (by linarith)).mono hsub
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ b / Δt) volume t (t + Δt) :=
    intervalIntegrable_const
  have hint_h : IntervalIntegrable (hazardRate μ) volume t (t + Δt) :=
    intervalIntegrable_hazardRate hac_t fun u _ ↦ hS u
  have hle : ∫ _ in t..(t + Δt), (b / Δt) ≤ ∫ u in t..(t + Δt), hazardRate μ u := by
    refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right hΔt.le) hint_const hint_h ?_
    intro u hu
    exact hT₀ u (htT₀.trans hu.1)
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
    mul_div_cancel₀ _ hΔt.ne', integral_hazardRate_eq_sub_cumHazardFun hac_t fun u _ ↦ hS u] at hle
  exact hle

/-! #### Case 3: Exponential-rate decay -/

/-- If `survivalFun μ t / exp (-lam * t) → c > 0` as `t → +∞` with `lam > 0`, then
`condSurvivalProb μ t Δt → exp (-lam * Δt)` (depending only on `Δt`). -/
theorem tendsto_condSurvivalProb_of_exponential_tail {μ : Measure ℝ} {c lam : ℝ}
    (hc : 0 < c) (_hlam : 0 < lam)
    (htail : Tendsto (fun t ↦ survivalFun μ t / Real.exp (-lam * t)) atTop (𝓝 c)) (Δt : ℝ) :
    Tendsto (fun t ↦ condSurvivalProb μ t Δt) atTop (𝓝 (Real.exp (-lam * Δt))) := by
  have hshift : Tendsto (fun t ↦ survivalFun μ (t + Δt) / Real.exp (-lam * (t + Δt)))
      atTop (𝓝 c) :=
    htail.comp (tendsto_atTop_add_const_right atTop Δt tendsto_id)
  have hratio : Tendsto (fun t ↦
      (survivalFun μ (t + Δt) / Real.exp (-lam * (t + Δt))) /
        (survivalFun μ t / Real.exp (-lam * t)) * Real.exp (-lam * Δt))
      atTop (𝓝 ((c / c) * Real.exp (-lam * Δt))) :=
    (hshift.div htail hc.ne').mul_const _
  rw [div_self hc.ne', one_mul] at hratio
  refine hratio.congr' ?_
  filter_upwards [htail.eventually (Ioi_mem_nhds (half_lt_self hc))] with t ht
  have hSt_ne : survivalFun μ t ≠ 0 := by
    intro h0
    rw [h0, zero_div] at ht
    linarith [half_lt_self hc]
  have hexp : Real.exp (-lam * (t + Δt)) = Real.exp (-lam * t) * Real.exp (-lam * Δt) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [condSurvivalProb_def, hexp]
  field_simp [hSt_ne, (Real.exp_pos (-lam * t)).ne', (Real.exp_pos (-lam * Δt)).ne']

/-- Exact memoryless conditional survival `Real.exp (-lam * Δt)` for `expMeasure lam` (`lam > 0`)
and `0 ≤ t`, `0 ≤ Δt`. -/
theorem condSurvivalProb_expMeasure {lam t Δt : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    (hΔt : 0 ≤ Δt) :
    condSurvivalProb (expMeasure lam) t Δt = Real.exp (-lam * Δt) := by
  rw [condSurvivalProb_def, survivalFun_expMeasure_add hlam ht hΔt,
    mul_div_cancel_left₀ _ (survivalFun_expMeasure_pos hlam t).ne',
    survivalFun_expMeasure_of_nonneg hlam hΔt]

/-! #### Case 4: Slower-than-exponential / continuous small-horizon limit -/

/-- For fixed `t` with `0 < survivalFun μ t`, if `survivalFun μ` is continuous at `t`, then
`condSurvivalProb μ t Δt → 1` as `Δt → 0⁺`. -/
theorem tendsto_condSurvivalProb_nhdsGT_zero_of_continuousAt {μ : Measure ℝ} {t : ℝ}
    (ht : 0 < survivalFun μ t) (hc : ContinuousAt (survivalFun μ) t) :
    Tendsto (fun Δt ↦ condSurvivalProb μ t Δt) (𝓝[>] 0) (𝓝 1) := by
  have harg : Tendsto (fun Δt : ℝ ↦ t + Δt) (𝓝[>] 0) (𝓝 t) := by
    have hadd : Tendsto (fun Δt : ℝ ↦ t + Δt) (𝓝 0) (𝓝 (t + 0)) :=
      (tendsto_const_nhds (x := t)).add (tendsto_id'.mpr le_rfl)
    rw [add_zero] at hadd
    exact hadd.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun Δt ↦ survivalFun μ (t + Δt) / survivalFun μ t) (𝓝[>] 0)
      (𝓝 (survivalFun μ t / survivalFun μ t)) :=
    (hc.tendsto.comp harg).div_const (survivalFun μ t)
  rw [div_self ht.ne'] at hlim
  exact hlim.congr fun Δt ↦ (condSurvivalProb_def μ t Δt).symm

/-- Small-horizon limit `condSurvivalProb μ t Δt → 1` as `Δt → 0⁺` for any probability measure
assigning zero mass to `{t}` with `0 < survivalFun μ t`. -/
theorem tendsto_condSurvivalProb_nhdsGT_zero_of_measure_singleton_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < survivalFun μ t) (h0 : μ {t} = 0) :
    Tendsto (fun Δt ↦ condSurvivalProb μ t Δt) (𝓝[>] 0) (𝓝 1) :=
  tendsto_condSurvivalProb_nhdsGT_zero_of_continuousAt ht
    ((continuousAt_survivalFun_iff μ t).mpr h0)

/-- Heavy-tailed Fréchet example: for `0 < α`, `0 < s`, and `0 ≤ Δt`, the conditional survival
probability `condSurvivalProb (frechetScaleMeasure α s) t Δt` tends to `1` as `t → +∞`. -/
theorem tendsto_condSurvivalProb_atTop_frechetScaleMeasure {α s Δt : ℝ} (hα : 0 < α)
    (hs : 0 < s) (hΔt : 0 ≤ Δt) :
    Tendsto (fun t ↦ condSurvivalProb (frechetScaleMeasure α s) t Δt) atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u)) / u
  have hg_deriv : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    simpa using (h1.const_sub 1).congr_deriv (by norm_num)
  have hg_lim : Tendsto g (𝓝[≠] 0) (𝓝 1) := by
    simpa [g, slope_def_field, div_eq_inv_mul] using hg_deriv.tendsto_slope_zero
  let u₁ : ℝ → ℝ := fun t ↦ (t / s) ^ (-α)
  let u₂ : ℝ → ℝ := fun t ↦ ((t + Δt) / s) ^ (-α)
  have hu₁_lim : Tendsto u₁ atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (tendsto_rpow_neg_atTop hα).comp (tendsto_id.atTop_div_const hs)
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
      exact (Real.rpow_pos_of_pos (div_pos ht hs) (-α)).ne'
  have hu₂_lim : Tendsto u₂ atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (tendsto_rpow_neg_atTop hα).comp
        ((tendsto_atTop_add_const_right atTop Δt tendsto_id).atTop_div_const hs)
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
      exact (Real.rpow_pos_of_pos (div_pos (by linarith) hs) (-α)).ne'
  have hu_ratio : Tendsto (fun t ↦ u₂ t / u₁ t) atTop (𝓝 1) := by
    have hbase : Tendsto (fun t : ℝ ↦ 1 + Δt / t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := Δt)).div_atTop tendsto_id)
    have hrpow : Tendsto (fun t : ℝ ↦ (1 + Δt / t) ^ (-α)) atTop (𝓝 ((1 : ℝ) ^ (-α))) :=
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero)).tendsto.comp
        hbase
    rw [Real.one_rpow] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
    have htd : 0 < t + Δt := by linarith
    have hs_pow : s ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hs (-α)).ne'
    dsimp only [u₁, u₂]
    rw [Real.div_rpow htd.le hs.le, Real.div_rpow ht.le hs.le, div_div_div_cancel_right₀ hs_pow,
      ← Real.div_rpow htd.le ht.le, add_div, div_self ht.ne']
  have hprod : Tendsto (fun t ↦ (g (u₂ t) / g (u₁ t)) * (u₂ t / u₁ t)) atTop (𝓝 ((1 / 1) * 1)) :=
    ((hg_lim.comp hu₂_lim).div (hg_lim.comp hu₁_lim) one_ne_zero).mul hu_ratio
  rw [div_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
  have htd : 0 < t + Δt := by linarith
  have hu₁_pos : 0 < u₁ t := Real.rpow_pos_of_pos (div_pos ht hs) (-α)
  have hu₂_pos : 0 < u₂ t := Real.rpow_pos_of_pos (div_pos htd hs) (-α)
  have hden_ne : 1 - Real.exp (-u₁ t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  rw [condSurvivalProb_def, survivalFun_def, survivalFun_def,
    cdf_frechetScaleMeasure_of_pos hα hs htd, cdf_frechetScaleMeasure_of_pos hα hs ht]
  change g (u₂ t) / g (u₁ t) * (u₂ t / u₁ t) = (1 - Real.exp (-u₂ t)) / (1 - Real.exp (-u₁ t))
  dsimp only [g]
  field_simp [hu₁_pos.ne', hu₂_pos.ne', hden_ne]

end TailRegimes

/-! ### 3. Normal distribution tail decay -/

section GaussianTailRegime

/-- Survival function of a nondegenerate normal law `gaussianReal m v` (`v ≠ 0`) in terms of the
standard Gaussian upper tail `gaussianQ`. -/
theorem survivalFun_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    survivalFun (gaussianReal m v) t = gaussianQ ((t - m) / √(v : ℝ)) := by
  rw [survivalFun_def, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv t,
    ← gaussianQ_eq_one_sub_cdf]

/-- For every normal distribution `gaussianReal m v` with `v ≠ 0` and every `Δt > 0`,
`condSurvivalProb (gaussianReal m v) t Δt → 0` as `t → +∞`. -/
theorem tendsto_condSurvivalProb_gaussianReal_atTop (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {Δt : ℝ}
    (hΔt : 0 < Δt) :
    Tendsto (fun t ↦ condSurvivalProb (gaussianReal m v) t Δt) atTop (𝓝 0) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set σ : ℝ := √(v : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv_pos
  set δ : ℝ := Δt / σ
  have hδ : 0 < δ := div_pos hΔt hσ
  have hx_top : Tendsto (fun t : ℝ ↦ (t - m) / σ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-m) tendsto_id).atTop_div_const hσ
  have hm_ratio : Tendsto (fun x : ℝ ↦ millsRatio (x + δ) / millsRatio x) atTop (𝓝 1) := by
    have hm1 : Tendsto (fun x : ℝ ↦ (x + δ) * millsRatio (x + δ)) atTop (𝓝 1) :=
      tendsto_mul_millsRatio_atTop.comp (tendsto_atTop_add_const_right atTop δ tendsto_id)
    have hm2 : Tendsto (fun x : ℝ ↦ x * millsRatio x) atTop (𝓝 1) :=
      tendsto_mul_millsRatio_atTop
    have hx_div : Tendsto (fun x : ℝ ↦ x / (x + δ)) atTop (𝓝 1) := by
      have hden : Tendsto (fun x : ℝ ↦ 1 + δ / x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := δ)).div_atTop tendsto_id)
      have hinv : Tendsto (fun x : ℝ ↦ 1 / (1 + δ / x)) atTop (𝓝 (1 / 1)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
      rw [div_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx : 0 < x)
      have hne1 : 1 + δ / x ≠ 0 := by positivity
      field_simp [hx.ne', hne1]
    have hprod : Tendsto (fun x : ℝ ↦
        ((x + δ) * millsRatio (x + δ)) / (x * millsRatio x) * (x / (x + δ)))
        atTop (𝓝 ((1 / 1) * 1)) :=
      ((hm1.div hm2 one_ne_zero).mul hx_div)
    rw [div_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x (hx : 0 < x)
    have hxd : 0 < x + δ := by linarith
    field_simp [hx.ne', hxd.ne', (millsRatio_pos x).ne']
  have hpdf_ratio :
      Tendsto (fun x : ℝ ↦ gaussianPDFReal 0 1 (x + δ) / gaussianPDFReal 0 1 x)
        atTop (𝓝 0) := by
    have harg : Tendsto (fun x : ℝ ↦ -δ * x - δ ^ 2 / 2) atTop atBot := by
      have hmul : Tendsto (fun x : ℝ ↦ δ * x) atTop atTop :=
        Tendsto.const_mul_atTop hδ tendsto_id
      have hneg : Tendsto (fun x : ℝ ↦ -(δ * x)) atTop atBot :=
        Filter.tendsto_neg_atTop_atBot.comp hmul
      have hsum : Tendsto (fun x : ℝ ↦ -(δ ^ 2 / 2) + -(δ * x)) atTop atBot :=
        tendsto_const_nhds.add_atBot hneg
      exact hsum.congr fun x ↦ by ring
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-δ * x - δ ^ 2 / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    refine hexp.congr fun x ↦ ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hs2p : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hs2p, ← Real.exp_sub]
    congr 1
    ring
  have hstd :
      Tendsto (fun x : ℝ ↦
          (millsRatio (x + δ) / millsRatio x) *
            (gaussianPDFReal 0 1 (x + δ) / gaussianPDFReal 0 1 x))
        atTop (𝓝 0) := by
    simpa using hm_ratio.mul hpdf_ratio
  refine (hstd.comp hx_top).congr fun t ↦ ?_
  dsimp only [Function.comp_def]
  have hshift : (t + Δt - m) / σ = (t - m) / σ + δ := by dsimp only [δ]; ring
  rw [condSurvivalProb_def, survivalFun_gaussianReal m hv (t + Δt),
    survivalFun_gaussianReal m hv t, hshift, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  ring

end GaussianTailRegime

/-! ### 4. Excess kurtosis and the platykurtic counterexample -/

section PlatykurticCounterexample

/-- Excess kurtosis $\mu_4 / \mu_2^2 - 3$ of a real measure `μ`. -/
def excessKurtosis (μ : Measure ℝ) : ℝ :=
  centralMoment id 4 μ / (centralMoment id 2 μ) ^ 2 - 3

/-- Definitional expansion of `excessKurtosis`. -/
theorem excessKurtosis_def (μ : Measure ℝ) :
    excessKurtosis μ = centralMoment id 4 μ / (centralMoment id 2 μ) ^ 2 - 3 := by rfl

/-- Mixture `(9 / 10) • uniformMeasure 0 10 + (1 / 10) • expMeasure 1`: an atomless probability
measure on `[0, ∞)` with negative excess kurtosis whose conditional survival tends to `exp (-Δt)`
rather than `0`. -/
def platykurticHeavyTailCounterexample : Measure ℝ :=
  (9 / 10 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 0 10 + (1 / 10 : ℝ≥0∞) • expMeasure 1

/-- Definitional expansion of `platykurticHeavyTailCounterexample`. -/
theorem platykurticHeavyTailCounterexample_def :
    platykurticHeavyTailCounterexample =
      (9 / 10 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 0 10 +
        (1 / 10 : ℝ≥0∞) • expMeasure 1 := by
  rfl

/-- `platykurticHeavyTailCounterexample` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_platykurticHeavyTailCounterexample :
    IsProbabilityMeasure platykurticHeavyTailCounterexample := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 10) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ⟨?_⟩
  rw [platykurticHeavyTailCounterexample_def]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.add_div, show (9 : ℝ≥0∞) + 1 = 10 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- `platykurticHeavyTailCounterexample` is atomless (`NullSingletonClass`). -/
instance nullSingletonClass_platykurticHeavyTailCounterexample :
    NullSingletonClass platykurticHeavyTailCounterexample := by
  have hunif : ∀ x : ℝ, TauCeti.Probability.uniformMeasure 0 10 {x} = 0 := fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    exact measure_singleton x
  refine ⟨fun x ↦ ?_⟩
  rw [platykurticHeavyTailCounterexample_def]
  simp [hunif x, measure_singleton x]

/-- `platykurticHeavyTailCounterexample` is supported on `[0, ∞)` (`μ (Iio 0) = 0`). -/
theorem platykurticHeavyTailCounterexample_Iio_zero :
    platykurticHeavyTailCounterexample (Set.Iio 0) = 0 := by
  have hunif0 : TauCeti.Probability.uniformMeasure 0 10 (Set.Iio 0) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_Iio (by norm_num) (by norm_num)]
    simp
  have hexp0 : expMeasure 1 (Set.Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx hlt ↦ hx.not_gt hlt)
  rw [platykurticHeavyTailCounterexample_def]
  simp [hunif0, hexp0]

/-- Every polynomial power `x ^ n` is integrable against `platykurticHeavyTailCounterexample`. -/
theorem integrable_pow_platykurticHeavyTailCounterexample (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) platykurticHeavyTailCounterexample := by
  have hu_on : IntegrableOn (fun x : ℝ ↦ x ^ n) (Set.Ioc 0 10) :=
    ((continuous_pow n).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hu : Integrable (fun x : ℝ ↦ x ^ n) (TauCeti.Probability.uniformMeasure 0 10) :=
    TauCeti.Probability.integrable_uniformMeasure hu_on
  have he : Integrable (fun x : ℝ ↦ x ^ n) (expMeasure 1) :=
    TauCeti.Probability.integrable_pow_expMeasure one_pos n
  rw [platykurticHeavyTailCounterexample_def]
  exact (hu.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))).add_measure
    (he.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num)))

private lemma moment_platykurticHeavyTailCounterexample_eq (n : ℕ) :
    moment id n platykurticHeavyTailCounterexample =
      (9 / 10 : ℝ) * ((10 : ℝ) ^ n / ((n : ℝ) + 1)) +
        (1 / 10 : ℝ) * (Nat.factorial n : ℝ) := by
  have hu_on : IntegrableOn (fun x : ℝ ↦ x ^ n) (Set.Ioc 0 10) :=
    ((continuous_pow n).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hu : Integrable (fun x : ℝ ↦ x ^ n) (TauCeti.Probability.uniformMeasure 0 10) :=
    TauCeti.Probability.integrable_uniformMeasure hu_on
  have he : Integrable (fun x : ℝ ↦ x ^ n) (expMeasure 1) :=
    TauCeti.Probability.integrable_pow_expMeasure one_pos n
  have hu_s : Integrable (fun x : ℝ ↦ x ^ n)
      ((9 / 10 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 0 10) :=
    hu.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have he_s : Integrable (fun x : ℝ ↦ x ^ n) ((1 / 10 : ℝ≥0∞) • expMeasure 1) :=
    he.smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have h10 : (0 : ℝ) ≤ 10 := by norm_num
  have hint_u : ∫ x, x ^ n ∂TauCeti.Probability.uniformMeasure 0 10 =
      (10 : ℝ) ^ n / ((n : ℝ) + 1) := by
    rw [TauCeti.Probability.integral_uniformMeasure h10, smul_eq_mul, integral_pow]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [zero_pow n.succ_ne_zero, sub_zero, sub_zero, pow_succ']
    field_simp [hn1]
  have hint_e : ∫ x, x ^ n ∂expMeasure 1 = (Nat.factorial n : ℝ) := by
    simp
  rw [moment_def]
  simp only [Pi.pow_apply, id_eq]
  rw [platykurticHeavyTailCounterexample_def, integral_add_measure hu_s he_s,
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    hint_u, hint_e]
  have hc9 : ((9 / 10 : ℝ≥0∞).toReal) = 9 / 10 := by norm_num [ENNReal.toReal_div]
  have hc1 : ((1 / 10 : ℝ≥0∞).toReal) = 1 / 10 := by norm_num [ENNReal.toReal_div]
  rw [hc9, hc1]

private lemma memLp_id_platykurticHeavyTailCounterexample (k : ℕ) (hk : 1 ≤ k) :
    MemLp (id : ℝ → ℝ) (k : ℕ) platykurticHeavyTailCounterexample := by
  have hne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hnn : ∀ᵐ x ∂platykurticHeavyTailCounterexample, 0 ≤ x := by
    rw [ae_iff]
    simpa only [not_le, ← Iio_def] using platykurticHeavyTailCounterexample_Iio_zero
  have hint : Integrable (fun x : ℝ ↦ ‖(id : ℝ → ℝ) x‖ ^ ((k : ℝ≥0∞).toReal))
      platykurticHeavyTailCounterexample := by
    refine (integrable_pow_platykurticHeavyTailCounterexample k).congr ?_
    filter_upwards [hnn] with x hx
    simp [abs_of_nonneg hx]
  exact (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable
    (by simp [hne]) (by simp)).mp hint

/-- Exact variance `904 / 100` (`> 0`) of `platykurticHeavyTailCounterexample`. -/
theorem centralMoment_two_platykurticHeavyTailCounterexample :
    centralMoment id 2 platykurticHeavyTailCounterexample = 904 / 100 := by
  have hm1 : moment id 1 platykurticHeavyTailCounterexample = 23 / 5 := by
    rw [moment_platykurticHeavyTailCounterexample_eq 1]; norm_num
  have hm2 : moment id 2 platykurticHeavyTailCounterexample = 151 / 5 := by
    rw [moment_platykurticHeavyTailCounterexample_eq 2]; norm_num
  have hLp2 : MemLp (id : ℝ → ℝ) 2 platykurticHeavyTailCounterexample := by
    simpa using memLp_id_platykurticHeavyTailCounterexample 2 (by decide)
  rw [centralMoment_two_eq hLp2, hm1, hm2]
  norm_num

/-- `platykurticHeavyTailCounterexample` has strictly negative excess kurtosis (platykurtic). -/
theorem excessKurtosis_platykurticHeavyTailCounterexample_lt_zero :
    excessKurtosis platykurticHeavyTailCounterexample < 0 := by
  have hm1 : moment id 1 platykurticHeavyTailCounterexample = 23 / 5 := by
    rw [moment_platykurticHeavyTailCounterexample_eq 1]; norm_num
  have hm2 : moment id 2 platykurticHeavyTailCounterexample = 151 / 5 := by
    rw [moment_platykurticHeavyTailCounterexample_eq 2]; norm_num
  have hm3 : moment id 3 platykurticHeavyTailCounterexample = 1128 / 5 := by
    rw [moment_platykurticHeavyTailCounterexample_eq 3]; norm_num
  have hm4 : moment id 4 platykurticHeavyTailCounterexample = 9012 / 5 := by
    rw [moment_platykurticHeavyTailCounterexample_eq 4]; norm_num
  have hLp4 : MemLp (id : ℝ → ℝ) 4 platykurticHeavyTailCounterexample := by
    simpa using memLp_id_platykurticHeavyTailCounterexample 4 (by decide)
  have hcm4 : centralMoment id 4 platykurticHeavyTailCounterexample = 88947 / 625 := by
    rw [centralMoment_four_eq hLp4, hm1, hm2, hm3, hm4]
    norm_num
  rw [excessKurtosis_def, hcm4, centralMoment_two_platykurticHeavyTailCounterexample]
  norm_num

private lemma survivalFun_platykurticHeavyTailCounterexample_of_ge {u : ℝ} (hu : 10 ≤ u) :
    survivalFun platykurticHeavyTailCounterexample u = (1 / 10 : ℝ) * Real.exp (-u) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hu0 : 0 ≤ u := (by norm_num : (0 : ℝ) ≤ 10).trans hu
  have hunif : TauCeti.Probability.uniformMeasure 0 10 (Set.Ioi u) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hemp : Set.Ioi u ∩ Set.Ioc 0 10 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨hux, _, hx10⟩
      linarith
    rw [hemp, measure_empty, mul_zero]
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, platykurticHeavyTailCounterexample_def,
    add_apply, smul_apply, smul_apply, hunif, smul_zero, zero_add, smul_eq_mul,
    ENNReal.toReal_mul, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos u, ite_eq_left hu0, one_mul]
  norm_num [ENNReal.toReal_div]

/-- For `10 ≤ t` and `0 ≤ Δt`, `condSurvivalProb` of `platykurticHeavyTailCounterexample` equals
`Real.exp (-Δt)`. -/
theorem condSurvivalProb_platykurticHeavyTailCounterexample_of_ge {t Δt : ℝ} (ht : 10 ≤ t)
    (hΔt : 0 ≤ Δt) :
    condSurvivalProb platykurticHeavyTailCounterexample t Δt = Real.exp (-Δt) := by
  rw [condSurvivalProb_def,
    survivalFun_platykurticHeavyTailCounterexample_of_ge (le_add_of_le_of_nonneg ht hΔt),
    survivalFun_platykurticHeavyTailCounterexample_of_ge ht]
  have h10 : (1 / 10 : ℝ) ≠ 0 := by norm_num
  rw [mul_div_mul_left _ _ h10, ← Real.exp_sub]
  congr 1
  ring

/-- Counterexample to the negative-excess-kurtosis claim on line 160 of the paper:
`condSurvivalProb platykurticHeavyTailCounterexample t 1` does not tend to `0` as `t → +∞`. -/
theorem not_tendsto_condSurvivalProb_platykurticHeavyTailCounterexample :
    ¬ Tendsto (fun t ↦ condSurvivalProb platykurticHeavyTailCounterexample t 1) atTop (𝓝 0) := by
  intro hlim
  have hconst : Tendsto (fun _ : ℝ ↦ Real.exp (-1)) atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (10 : ℝ)] with t ht
    exact condSurvivalProb_platykurticHeavyTailCounterexample_of_ge ht zero_le_one
  exact (Real.exp_pos (-1)).ne' (tendsto_const_nhds_iff.mp hconst)

/-- There exists an atomless Borel probability measure on `[0, ∞)` with positive variance and
strictly negative excess kurtosis whose conditional survival probability fails to converge to `0`
for some horizon `Δt > 0`. -/
theorem exists_platykurtic_not_tendsto_condSurvivalProb_zero :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ (Set.Iio 0) = 0 ∧
      0 < centralMoment id 2 μ ∧ excessKurtosis μ < 0 ∧
        ∃ Δt > (0 : ℝ), ¬ Tendsto (fun t ↦ condSurvivalProb μ t Δt) atTop (𝓝 0) :=
  ⟨platykurticHeavyTailCounterexample, inferInstance, inferInstance,
    platykurticHeavyTailCounterexample_Iio_zero,
    by rw [centralMoment_two_platykurticHeavyTailCounterexample]; norm_num,
    excessKurtosis_platykurticHeavyTailCounterexample_lt_zero,
    1, one_pos, not_tendsto_condSurvivalProb_platykurticHeavyTailCounterexample⟩

end PlatykurticCounterexample

end Papers.arxiv_2201_12647
