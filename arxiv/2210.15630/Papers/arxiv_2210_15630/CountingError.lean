module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remy Scholler, Jean-Francois Couchot,
   Oumaima Alaoui-Ismaili, Denis Renaud, Eric Ballot, "In-stream Probabilistic Cardinality
   Estimation for Bloom Filters", arXiv:2210.15630, https://arxiv.org/abs/2210.15630. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# In-Stream Counting Error Analysis (Cases 1 and 2)

This module formalizes Section 3.2 of Scholler, Couchot, Alaoui-Ismaili, Renaud, and Ballot,
*In-stream Probabilistic Cardinality Estimation for Bloom Filters* (`arXiv:2210.15630`,
`main.tex:241-397`), covering both streaming regimes:

1. **Case 1 — Without True Positives** (Section 3.2.1, `main.tex:260-318`): waiting time
   `T_s` on `ℕ*`, counting error `X_s = T_s - 1`, exact mean `t_s / (1 - t_s)` and variance
   `t_s / (1 - t_s)^2`, first-order small-`t_s` approximations, and total counting error `S_s` and
   corrected counter `N_s = s + S_s` under mutual independence (Equations `\eqref{NoTPTotalError}`
   and `\eqref{CorrectedCounter}`).
2. **Case 2 — With True Positives** (Section 3.2.2, `main.tex:321-397`): genuine joint probability
   measure for `(X_s, T_s)` on `ℕ × ℕ`, marginal geometric waiting-time law of `T_s`, Pascal /
   negative-binomial marginalization via `TauCeti.Probability.negativeBinomialWeightReal` showing
   that the law of `X_s` is completely invariant of the true-positive probability `1 - p_s`, exact
   expectation of the true-positive count `Y_s = T_s - 1 - X_s` proved both by subtraction and by
   direct marginalization (`main.tex:374`), and total counting error / corrected counter formulas
   (Equations `\eqref{ 2}` and `\eqref{CorrectedCounter2}`).

## Main definitions

- `Papers.arxiv_2210_15630.waitingTimeMeasure`: 1-based geometric waiting-time distribution on
  `ℕ*` obtained by shifting `ProbabilityTheory.geometricMeasure`.
- `Papers.arxiv_2210_15630.countingErrorMean`, `Papers.arxiv_2210_15630.countingErrorVar`,
  `Papers.arxiv_2210_15630.totalCountingErrorMean`,
  `Papers.arxiv_2210_15630.totalCountingErrorVar`,
  `Papers.arxiv_2210_15630.correctedCounterMean`.
- `Papers.arxiv_2210_15630.jointErrorWaitingWeight` and
  `Papers.arxiv_2210_15630.jointErrorWaitingMeasure`: joint PMF and probability measure of
  `(X_s, T_s)` in the presence of true positives (`main.tex:341-343`).

## Main results

- `integral_waitingTime_noTP`, `variance_waitingTime_noTP`, `integral_countingError_noTP`,
  `variance_countingError_noTP` (`main.tex:279-294`).
- `integral_totalCountingError`, `variance_totalCountingError`, `integral_correctedCounter`,
  `variance_correctedCounter` (`main.tex:300-317`).
- `isProbabilityMeasure_jointErrorWaitingMeasure`, `jointErrorWaitingMeasure_map_snd`,
  `jointErrorWaitingMeasure_map_fst`, `countingError_pmf_withTP`, `integral_countingError_withTP`,
  `variance_countingError_withTP` (`main.tex:327-372`).
- `integral_truePositives_withTP` and `jointErrorWaitingMeasure_map_truePositives`
  (`main.tex:374`).
- `integral_totalCountingError_withTP`, `variance_totalCountingError_withTP`,
  `integral_correctedCounter_withTP`, `variance_correctedCounter_withTP` (`main.tex:378-395`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace Papers.arxiv_2210_15630

/-! ### Basic Estimators and 1-Based Geometric Waiting-Time Distribution -/

/-- The 1-based geometric waiting-time measure on `ℕ* = {1, 2, ...}` with success probability
`q ∈ [0, 1]`: for `q ≠ 0` and `j ≥ 1`, its singleton mass is `(1 - q) ^ (j - 1) * q`, and its
mass at `0` is `0` (`main.tex:273,328`). -/
noncomputable def waitingTimeMeasure (q : I) : Measure ℕ :=
  (geometricMeasure q).map (· + 1)

/-- Single-step expected counting error `E(X_s) = t_s / (1 - t_s)` (`main.tex:287,364`). -/
noncomputable def countingErrorMean (t : ℝ) : ℝ :=
  t / (1 - t)

/-- Single-step counting error variance `V(X_s) = t_s / (1 - t_s) ^ 2` (`main.tex:292,369`). -/
noncomputable def countingErrorVar (t : ℝ) : ℝ :=
  t / (1 - t) ^ 2

/-- Cumulative expected counting error `E(S_s) = ∑_{r=1}^{s-1} t_r / (1 - t_r)`
(Equations `\eqref{NoTPTotalError}` and `\eqref{ 2}`, `main.tex:302,380`). -/
noncomputable def totalCountingErrorMean (t : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 s, countingErrorMean (t r)

/-- Cumulative counting error variance `V(S_s) = ∑_{r=1}^{s-1} t_r / (1 - t_r) ^ 2`
(Equations `\eqref{NoTPTotalError}` and `\eqref{ 2}`, `main.tex:303,381`). -/
noncomputable def totalCountingErrorVar (t : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico 1 s, countingErrorVar (t r)

/-- Corrected counter expectation `E(N_s) = s + E(S_s)` (Equations `\eqref{CorrectedCounter}` and
`\eqref{CorrectedCounter2}`, `main.tex:313,391`). -/
noncomputable def correctedCounterMean (t : ℕ → ℝ) (s : ℕ) : ℝ :=
  (s : ℝ) + totalCountingErrorMean t s

@[simp]
theorem countingErrorMean_zero : countingErrorMean 0 = 0 := by
  simp [countingErrorMean]

@[simp]
theorem countingErrorVar_zero : countingErrorVar 0 = 0 := by
  simp [countingErrorVar]

/-- Nonnegativity of `countingErrorMean t = t / (1 - t)` on `[0, 1)`. -/
theorem countingErrorMean_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ countingErrorMean t :=
  div_nonneg ht0 (by linarith)

/-- Strict positivity of `countingErrorMean t` on `(0, 1)`. -/
theorem countingErrorMean_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < countingErrorMean t :=
  div_pos ht0 (by linarith)

/-- Monotonicity of `t ↦ t / (1 - t)` on `(-∞, 1)`. -/
theorem countingErrorMean_mono {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) (ht₂ : t₂ < 1) :
    countingErrorMean t₁ ≤ countingErrorMean t₂ := by
  unfold countingErrorMean
  have h1 : 0 < 1 - t₁ := by linarith
  have h2 : 0 < 1 - t₂ := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- Strict monotonicity of `t ↦ t / (1 - t)` on `(-∞, 1)`. -/
theorem countingErrorMean_strictMono {t₁ t₂ : ℝ} (hlt : t₁ < t₂) (ht₂ : t₂ < 1) :
    countingErrorMean t₁ < countingErrorMean t₂ := by
  unfold countingErrorMean
  have h1 : 0 < 1 - t₁ := by linarith
  have h2 : 0 < 1 - t₂ := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- Nonnegativity of `countingErrorVar t = t / (1 - t) ^ 2` on `[0, 1)`. -/
theorem countingErrorVar_nonneg {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t < 1) :
    0 ≤ countingErrorVar t :=
  div_nonneg ht0 (sq_nonneg (1 - t))

/-- Strict positivity of `countingErrorVar t` on `(0, 1)`. -/
theorem countingErrorVar_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < countingErrorVar t :=
  div_pos ht0 (sq_pos_of_pos (by linarith))

/-- At filling state `s = 0`, the cumulative expected counting error is `0`. -/
@[simp]
theorem totalCountingErrorMean_zero (t : ℕ → ℝ) : totalCountingErrorMean t 0 = 0 := by
  simp [totalCountingErrorMean]

/-- At filling state `s = 0`, the cumulative counting error variance is `0`. -/
@[simp]
theorem totalCountingErrorVar_zero (t : ℕ → ℝ) : totalCountingErrorVar t 0 = 0 := by
  simp [totalCountingErrorVar]

/-- Semantic sum representation of `totalCountingErrorMean`. -/
theorem totalCountingErrorMean_eq_sum_Ico (t : ℕ → ℝ) (s : ℕ) :
    totalCountingErrorMean t s = ∑ r ∈ Finset.Ico 1 s, countingErrorMean (t r) := by
  rfl

/-- Semantic sum representation of `totalCountingErrorVar`. -/
theorem totalCountingErrorVar_eq_sum_Ico (t : ℕ → ℝ) (s : ℕ) :
    totalCountingErrorVar t s = ∑ r ∈ Finset.Ico 1 s, countingErrorVar (t r) := by
  rfl

/-- Identity `E(N_s) - s = E(S_s)` (`main.tex:405`). -/
theorem correctedCounterMean_sub_self (t : ℕ → ℝ) (s : ℕ) :
    correctedCounterMean t s - (s : ℝ) = totalCountingErrorMean t s := by
  unfold correctedCounterMean
  ring

/-- When `t 0 = 0`, `totalCountingErrorMean t s` equals the sum over `r ∈ Finset.range s`. -/
theorem totalCountingErrorMean_eq_sum_range {t : ℕ → ℝ} (ht0 : t 0 = 0) (s : ℕ) :
    totalCountingErrorMean t s = ∑ r ∈ Finset.range s, countingErrorMean (t r) := by
  cases s with
  | zero => simp [totalCountingErrorMean]
  | succ s =>
    unfold totalCountingErrorMean
    have hsplit : Finset.range (s + 1) = insert 0 (Finset.Ico 1 (s + 1)) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ht0, countingErrorMean_zero, zero_add]

/-- When `t 0 = 0`, `totalCountingErrorVar t s` equals the sum over `r ∈ Finset.range s`. -/
theorem totalCountingErrorVar_eq_sum_range {t : ℕ → ℝ} (ht0 : t 0 = 0) (s : ℕ) :
    totalCountingErrorVar t s = ∑ r ∈ Finset.range s, countingErrorVar (t r) := by
  cases s with
  | zero => simp [totalCountingErrorVar]
  | succ s =>
    unfold totalCountingErrorVar
    have hsplit : Finset.range (s + 1) = insert 0 (Finset.Ico 1 (s + 1)) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), ht0, countingErrorVar_zero, zero_add]

/-- `waitingTimeMeasure q` is a probability measure for every `q ∈ [0, 1]`. -/
instance isProbabilityMeasure_waitingTimeMeasure (q : I) :
    IsProbabilityMeasure (waitingTimeMeasure q) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- The waiting time `T_s` takes value `0` with probability `0`. -/
@[simp]
theorem waitingTimeMeasure_zero (q : I) : waitingTimeMeasure q {0} = 0 := by
  unfold waitingTimeMeasure
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' {0} = ∅ := by
    ext n
    simp
  rw [hpre, measure_empty]

/-- Real singleton probability at `0` is `0`. -/
@[simp]
theorem waitingTimeMeasure_real_zero (q : I) : (waitingTimeMeasure q).real {0} = 0 := by
  simp [measureReal_def]

/-- For `q ≠ 0` and `j ≥ 1`, `(waitingTimeMeasure q) {j} = ENNReal.ofReal ((1 - q) ^ (j - 1) * q)`.
-/
theorem waitingTimeMeasure_singleton {q : I} (hq : q ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    waitingTimeMeasure q {j} = ENNReal.ofReal ((1 - (q : ℝ)) ^ (j - 1) * (q : ℝ)) := by
  unfold waitingTimeMeasure
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton j)]
  have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' {j} = {j - 1} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [hpre, geometricMeasure_singleton hq]

/-- For `q ≠ 0` and `j ≥ 1`, `(waitingTimeMeasure q).real {j} = (1 - q) ^ (j - 1) * q`
(`main.tex:273,328`). -/
theorem waitingTimeMeasure_real_singleton {q : I} (hq : q ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    (waitingTimeMeasure q).real {j} = (1 - (q : ℝ)) ^ (j - 1) * (q : ℝ) := by
  rw [measureReal_def, waitingTimeMeasure_singleton hq hj,
    ENNReal.toReal_ofReal (geometricMeasure_nonneg q (j - 1))]

/-- Formalization-note witness for the parameter convention in Section 3.2.2 (`main.tex:332`):
`waitingTimeMeasure q ≠ waitingTimeMeasure (1 - q)` whenever `q ≠ 1 / 2` (and `q ≠ 0, 1`),
confirming that the success probability in `main.tex:328` is `q = p_s (1 - t_s)`, whereas
`1 - p_s (1 - t_s)` is the failure probability. -/
theorem waitingTimeMeasure_param_ne_complement {q : I} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hhalf : (q : ℝ) ≠ 1 / 2) :
    waitingTimeMeasure q ≠ waitingTimeMeasure (unitInterval.symm q) := by
  intro heq
  have hsymm_ne : unitInterval.symm q ≠ 0 := by
    intro h0
    apply hq1
    apply Subtype.ext
    have hval : (1 : ℝ) - (q : ℝ) = 0 := congrArg Subtype.val h0
    change (q : ℝ) = 1
    linarith
  have h1 := congrArg (fun μ : Measure ℕ ↦ μ.real {1}) heq
  rw [waitingTimeMeasure_real_singleton hq0 le_rfl,
    waitingTimeMeasure_real_singleton hsymm_ne le_rfl] at h1
  simp only [Nat.sub_self, pow_zero, one_mul, unitInterval.coe_symm_eq] at h1
  apply hhalf
  linarith

/-- Any `ℕ`-valued random variable with law `geometricMeasure q` has cast in `L²(P)`. -/
theorem memLp_cast_of_hasLaw_geometricMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {q : I} (hX : HasLaw X (geometricMeasure q) P) :
    MemLp (fun ω ↦ (X ω : ℝ)) 2 P := by
  have hlawR : HasLaw (fun ω ↦ (X ω : ℝ)) ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (by fun_prop)).fun_comp hX
  have hmem : MemLp (id : ℝ → ℝ) 2 ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) := by
    by_cases hq : q = 0
    · subst hq
      rw [TauCeti.Probability.geometricMeasure_zero, Measure.map_dirac' (by fun_prop),
        Nat.cast_zero]
      refine MemLp.of_bound (f := (id : ℝ → ℝ)) (μ := Measure.dirac (0 : ℝ)) (by fun_prop) 0 ?_
      filter_upwards [(ae_dirac_iff (by simp : MeasurableSet {x : ℝ | ‖x‖ ≤ 0})).mpr (by simp)]
        with x hx
      exact hx
    · rw [TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one q hq]
      exact TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  exact hlawR.memLp hmem

/-- Any `ℕ`-valued random variable with law `waitingTimeMeasure q` satisfies
`T - 1 ~ geometricMeasure q`. -/
theorem hasLaw_sub_one_of_hasLaw_waitingTimeMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → ℕ} {q : I} (hT : HasLaw T (waitingTimeMeasure q) P) :
    HasLaw (fun ω ↦ T ω - 1) (geometricMeasure q) P := by
  have hmap : (waitingTimeMeasure q).map (fun n : ℕ ↦ n - 1) = geometricMeasure q := by
    unfold waitingTimeMeasure
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (fun n : ℕ ↦ n - 1) ∘ (· + 1) = id := by
      funext n
      simp
    rw [hcomp, Measure.map_id]
  have hsub : HasLaw (fun n : ℕ ↦ n - 1) (geometricMeasure q) (waitingTimeMeasure q) :=
    ⟨by fun_prop, hmap⟩
  exact hsub.fun_comp hT

/-- Under `HasLaw T (waitingTimeMeasure q) P`, `1 ≤ T` almost surely. -/
theorem ae_one_le_of_hasLaw_waitingTimeMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℕ} {q : I} (hT : HasLaw T (waitingTimeMeasure q) P) :
    ∀ᵐ ω ∂P, 1 ≤ T ω := by
  have hzero : P {ω | T ω = 0} = 0 := by
    rw [hT.measure_eq (measurableSet_singleton 0), Set.ofPred_eq_eq_singleton,
      waitingTimeMeasure_zero]
  have hcompl : ∀ᵐ ω ∂P, T ω ≠ 0 := by
    rw [ae_iff]
    simpa using hzero
  filter_upwards [hcompl] with ω hω
  omega

/-- Mean of a 1-based geometric waiting time `T ~ waitingTimeMeasure q`: `E(T) = 1 / q`
for `q ≠ 0` (`main.tex:279,374`). -/
theorem integral_of_hasLaw_waitingTimeMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℕ} {q : I} (hq : q ≠ 0) (hT : HasLaw T (waitingTimeMeasure q) P) :
    P[fun ω ↦ (T ω : ℝ)] = 1 / (q : ℝ) := by
  have : IsProbabilityMeasure P := hT.isProbabilityMeasure
  have hX : HasLaw (fun ω ↦ T ω - 1) (geometricMeasure q) P :=
    hasLaw_sub_one_of_hasLaw_waitingTimeMeasure hT
  have hX_real : HasLaw (fun ω ↦ ((T ω - 1 : ℕ) : ℝ))
      ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (by fun_prop)).fun_comp hX
  have hX_int : Integrable (fun ω ↦ ((T ω - 1 : ℕ) : ℝ)) P :=
    (memLp_cast_of_hasLaw_geometricMeasure hX).integrable one_le_two
  have hae : (fun ω ↦ (T ω : ℝ)) =ᵐ[P] fun ω ↦ ((T ω - 1 : ℕ) : ℝ) + 1 := by
    filter_upwards [ae_one_le_of_hasLaw_waitingTimeMeasure hT] with ω hω
    rw [Nat.cast_sub hω, Nat.cast_one]
    ring
  rw [integral_congr_ae hae, integral_add hX_int (integrable_const 1),
    TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure hX_real, integral_const]
  simp only [probReal_univ, one_smul]
  have hqR : (q : ℝ) ≠ 0 := by
    intro h0
    apply hq
    exact Subtype.ext h0
  field_simp [hqR]
  ring

/-- Variance of a 1-based geometric waiting time `T ~ waitingTimeMeasure q`:
`V(T) = (1 - q) / q ^ 2` (`main.tex:280`). -/
theorem variance_of_hasLaw_waitingTimeMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℕ} {q : I} (hT : HasLaw T (waitingTimeMeasure q) P) :
    variance (fun ω ↦ (T ω : ℝ)) P = (1 - (q : ℝ)) / (q : ℝ) ^ 2 := by
  have : IsProbabilityMeasure P := hT.isProbabilityMeasure
  have hX : HasLaw (fun ω ↦ T ω - 1) (geometricMeasure q) P :=
    hasLaw_sub_one_of_hasLaw_waitingTimeMeasure hT
  have hX_real : HasLaw (fun ω ↦ ((T ω - 1 : ℕ) : ℝ))
      ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (by fun_prop)).fun_comp hX
  have hae : (fun ω ↦ (T ω : ℝ)) =ᵐ[P] fun ω ↦ ((T ω - 1 : ℕ) : ℝ) + 1 := by
    filter_upwards [ae_one_le_of_hasLaw_waitingTimeMeasure hT] with ω hω
    rw [Nat.cast_sub hω, Nat.cast_one]
    ring
  rw [variance_congr hae, variance_add_const hX_real.aemeasurable.aestronglyMeasurable 1,
    TauCeti.Probability.variance_of_hasLaw_map_cast_geometricMeasure hX_real]

/-! ### Section 3.2.1: Case 1 — Without True Positives -/

/-- Waiting-time PMF without true positives (`main.tex:273`): for `t ∈ [0, 1)` and `j ≥ 1`,
`P(T_s = j) = t ^ (j - 1) * (1 - t)`. -/
theorem waitingTime_pmf_noTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hT : HasLaw T (waitingTimeMeasure ⟨1 - t, by constructor <;> linarith⟩) P)
    {j : ℕ} (hj : 1 ≤ j) :
    P.real {ω | T ω = j} = t ^ (j - 1) * (1 - t) := by
  have hq_ne : (⟨1 - t, by constructor <;> linarith⟩ : I) ≠ 0 := by
    intro h0
    have : 1 - t = 0 := congrArg Subtype.val h0
    linarith
  rw [hT.measureReal_eq (measurableSet_singleton j), Set.ofPred_eq_eq_singleton,
    waitingTimeMeasure_real_singleton hq_ne hj]
  dsimp only
  ring

/-- Waiting-time expectation without true positives (`main.tex:279`):
`E(T_s) = 1 / (1 - t_s)`. -/
theorem integral_waitingTime_noTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hT : HasLaw T (waitingTimeMeasure ⟨1 - t, by constructor <;> linarith⟩) P) :
    P[fun ω ↦ (T ω : ℝ)] = 1 / (1 - t) := by
  have hq_ne : (⟨1 - t, by constructor <;> linarith⟩ : I) ≠ 0 := by
    intro h0
    have : 1 - t = 0 := congrArg Subtype.val h0
    linarith
  simpa using integral_of_hasLaw_waitingTimeMeasure hq_ne hT

/-- Waiting-time variance without true positives (`main.tex:280`):
`V(T_s) = t_s / (1 - t_s) ^ 2`. -/
theorem variance_waitingTime_noTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hT : HasLaw T (waitingTimeMeasure ⟨1 - t, by constructor <;> linarith⟩) P) :
    variance (fun ω ↦ (T ω : ℝ)) P = countingErrorVar t := by
  rw [variance_of_hasLaw_waitingTimeMeasure hT]
  unfold countingErrorVar
  dsimp only
  ring

/-- Counting-error expectation without true positives (`X_s = T_s - 1`, `main.tex:287`):
`E(X_s) = E(T_s - 1) = t_s / (1 - t_s)`. -/
theorem integral_countingError_noTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hT : HasLaw T (waitingTimeMeasure ⟨1 - t, by constructor <;> linarith⟩) P) :
    P[fun ω ↦ ((T ω - 1 : ℕ) : ℝ)] = countingErrorMean t := by
  have hX := hasLaw_sub_one_of_hasLaw_waitingTimeMeasure hT
  have hX_real : HasLaw (fun ω ↦ ((T ω - 1 : ℕ) : ℝ))
      ((geometricMeasure ⟨1 - t, by constructor <;> linarith⟩).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (by fun_prop)).fun_comp hX
  rw [TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure hX_real]
  unfold countingErrorMean
  dsimp only
  ring

/-- Counting-error variance without true positives (`X_s = T_s - 1`, `main.tex:292`):
`V(X_s) = V(T_s - 1) = t_s / (1 - t_s) ^ 2`. -/
theorem variance_countingError_noTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hT : HasLaw T (waitingTimeMeasure ⟨1 - t, by constructor <;> linarith⟩) P) :
    variance (fun ω ↦ ((T ω - 1 : ℕ) : ℝ)) P = countingErrorVar t := by
  have hX := hasLaw_sub_one_of_hasLaw_waitingTimeMeasure hT
  have hX_real : HasLaw (fun ω ↦ ((T ω - 1 : ℕ) : ℝ))
      ((geometricMeasure ⟨1 - t, by constructor <;> linarith⟩).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (by fun_prop)).fun_comp hX
  rw [TauCeti.Probability.variance_of_hasLaw_map_cast_geometricMeasure hX_real]
  unfold countingErrorVar
  dsimp only
  ring

/-- Exact second-order remainder for the first-order small-`t` approximation `E(X_s) ≈ t_s`
(`main.tex:296`): `t / (1 - t) - t = t ^ 2 / (1 - t)`. -/
theorem countingErrorMean_sub_self {t : ℝ} (ht : t ≠ 1) :
    countingErrorMean t - t = t ^ 2 / (1 - t) := by
  unfold countingErrorMean
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp [h1]
  ring

/-- Exact second-order remainder for the first-order small-`t` approximation `V(X_s) ≈ t_s`
(`main.tex:296`): `t / (1 - t) ^ 2 - t = t ^ 2 * (2 - t) / (1 - t) ^ 2`. -/
theorem countingErrorVar_sub_self {t : ℝ} (ht : t ≠ 1) :
    countingErrorVar t - t = t ^ 2 * (2 - t) / (1 - t) ^ 2 := by
  unfold countingErrorVar
  have h1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp [h1]
  ring

/-- First-order approximation `E(X_s) = t_s + O(t_s ^ 2)` as `t_s → 0` (`main.tex:296`). -/
theorem countingErrorMean_sub_self_isBigO :
    (fun t : ℝ ↦ countingErrorMean t - t) =O[nhds (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  have hnhds : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ∈ nhds (0 : ℝ) :=
    isOpen_Ioo.mem_nhds (by constructor <;> norm_num)
  filter_upwards [hnhds] with t ht
  have h1 : 1 / 2 < 1 - t := by linarith [ht.2]
  have hne : t ≠ 1 := by linarith [ht.2]
  rw [countingErrorMean_sub_self hne, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos (by linarith : 0 < 1 - t)]
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  nlinarith [sq_nonneg t]

/-- First-order approximation `V(X_s) = t_s + O(t_s ^ 2)` as `t_s → 0` (`main.tex:296`). -/
theorem countingErrorVar_sub_self_isBigO :
    (fun t : ℝ ↦ countingErrorVar t - t) =O[nhds (0 : ℝ)] fun t : ℝ ↦ t ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10, ?_⟩
  have hnhds : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ) ∈ nhds (0 : ℝ) :=
    isOpen_Ioo.mem_nhds (by constructor <;> norm_num)
  filter_upwards [hnhds] with t ht
  have h1 : 1 / 2 < 1 - t := by linarith [ht.2]
  have hne : t ≠ 1 := by linarith [ht.2]
  rw [countingErrorVar_sub_self hne, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (by linarith : 0 < 2 - t),
    abs_of_pos (sq_pos_of_pos (by linarith : 0 < 1 - t))]
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - t))]
  have hsq : 1 / 4 < (1 - t) ^ 2 := by nlinarith
  have h2t : 2 - t < 5 / 2 := by linarith [ht.1]
  nlinarith [sq_nonneg t]

/-! ### Total Counting Error `S_s` and Corrected Counter `N_s` (Equations (7)–(8)) -/

/-- Mean of a single geometric counting error `X ~ geometricMeasure (1 - t)`. -/
theorem integral_countingError_of_geometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hX : HasLaw X (geometricMeasure ⟨1 - t, by constructor <;> linarith⟩) P) :
    P[fun ω ↦ (X ω : ℝ)] = countingErrorMean t := by
  have hX_real : HasLaw (fun ω ↦ (X ω : ℝ))
      ((geometricMeasure ⟨1 - t, by constructor <;> linarith⟩).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (by fun_prop)).fun_comp hX
  rw [TauCeti.Probability.integral_of_hasLaw_map_cast_geometricMeasure hX_real]
  unfold countingErrorMean
  dsimp only
  ring

/-- Variance of a single geometric counting error `X ~ geometricMeasure (1 - t)`. -/
theorem variance_countingError_of_geometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hX : HasLaw X (geometricMeasure ⟨1 - t, by constructor <;> linarith⟩) P) :
    variance (fun ω ↦ (X ω : ℝ)) P = countingErrorVar t := by
  have hX_real : HasLaw (fun ω ↦ (X ω : ℝ))
      ((geometricMeasure ⟨1 - t, by constructor <;> linarith⟩).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (by fun_prop)).fun_comp hX
  rw [TauCeti.Probability.variance_of_hasLaw_map_cast_geometricMeasure hX_real]
  unfold countingErrorVar
  dsimp only
  ring

/-- **Expected total counting error** (Equation `\eqref{NoTPTotalError}`, `main.tex:302`):
if `S_s = ∑_{r=0}^{s-1} X_r` where each `X_r` follows `geometricMeasure (1 - t_r)` with
`t_0 = 0` and `0 ≤ t_r < 1`, then `E(S_s) = ∑_{r=1}^{s-1} t_r / (1 - t_r)`. -/
theorem integral_totalCountingError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ → ℝ} {X : ℕ → Ω → ℕ} {s : ℕ}
    (ht_zero : t 0 = 0)
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1)
    (hX : ∀ r (hr : r < s),
      HasLaw (X r) (geometricMeasure ⟨1 - t r, by constructor <;> linarith [ht0 r hr, ht1 r hr]⟩)
        P) :
    P[fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)] = totalCountingErrorMean t s := by
  rw [totalCountingErrorMean_eq_sum_range ht_zero s]
  have hcast :
      (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) =
        fun ω ↦ ∑ r ∈ Finset.range s, (X r ω : ℝ) := by
    funext ω
    rw [Nat.cast_sum]
  rw [hcast, integral_finsetSum]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrs : r < s := Finset.mem_range.mp hr
    exact integral_countingError_of_geometric (ht0 r hrs) (ht1 r hrs) (hX r hrs)
  · intro r hr
    have hrs : r < s := Finset.mem_range.mp hr
    have : IsProbabilityMeasure P := (hX r hrs).isProbabilityMeasure
    exact (memLp_cast_of_hasLaw_geometricMeasure (hX r hrs)).integrable one_le_two

/-- **Total counting error variance** (Equation `\eqref{NoTPTotalError}`, `main.tex:303`):
under mutual independence of `X_0, ..., X_{s-1}` with `X_r ~ geometricMeasure (1 - t_r)` and
`t_0 = 0`, `V(S_s) = ∑_{r=1}^{s-1} t_r / (1 - t_r) ^ 2`. -/
theorem variance_totalCountingError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : ℕ → ℝ} {X : ℕ → Ω → ℕ} {s : ℕ}
    (ht_zero : t 0 = 0)
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1)
    (hX : ∀ r (hr : r < s),
      HasLaw (X r) (geometricMeasure ⟨1 - t r, by constructor <;> linarith [ht0 r hr, ht1 r hr]⟩)
        P)
    (hindep : iIndepFun X P) :
    variance (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) P =
      totalCountingErrorVar t s := by
  rw [totalCountingErrorVar_eq_sum_range ht_zero s]
  have hcast :
      (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) =
        ∑ r ∈ Finset.range s, fun ω ↦ (X r ω : ℝ) := by
    funext ω
    simp [Nat.cast_sum]
  rw [hcast, IndepFun.variance_sum]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrs : r < s := Finset.mem_range.mp hr
    exact variance_countingError_of_geometric (ht0 r hrs) (ht1 r hrs) (hX r hrs)
  · intro r hr
    have hrs : r < s := Finset.mem_range.mp hr
    exact memLp_cast_of_hasLaw_geometricMeasure (hX r hrs)
  · intro r _ r' _ hne
    exact (hindep.indepFun hne).comp (by fun_prop) (by fun_prop)

/-- **Expected corrected counter** (Equation `\eqref{CorrectedCounter}`, `main.tex:313`):
`E(N_s) = E(s + S_s) = s + E(S_s)`. -/
theorem integral_correctedCounter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : ℕ → ℝ} {X : ℕ → Ω → ℕ} {s : ℕ}
    (ht_zero : t 0 = 0)
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1)
    (hX : ∀ r (hr : r < s),
      HasLaw (X r) (geometricMeasure ⟨1 - t r, by constructor <;> linarith [ht0 r hr, ht1 r hr]⟩)
        P) :
    P[fun ω ↦ ((s + ∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)] = correctedCounterMean t s := by
  have hint : Integrable (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) P := by
    have hcast :
        (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) =
          fun ω ↦ ∑ r ∈ Finset.range s, (X r ω : ℝ) := by
      funext ω
      rw [Nat.cast_sum]
    rw [hcast]
    exact integrable_finsetSum _ fun r hr ↦
      (memLp_cast_of_hasLaw_geometricMeasure (hX r (Finset.mem_range.mp hr))).integrable one_le_two
  have hadd :
      (fun ω ↦ ((s + ∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) =
        fun ω ↦ (s : ℝ) + ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ) := by
    funext ω
    rw [Nat.cast_add]
  rw [hadd, integral_add (integrable_const (s : ℝ)) hint, integral_const,
    integral_totalCountingError ht_zero ht0 ht1 hX]
  simp [correctedCounterMean]

/-- **Corrected counter variance** (Equation `\eqref{CorrectedCounter}`, `main.tex:314`):
`V(N_s) = V(s + S_s) = V(S_s)`. -/
theorem variance_correctedCounter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : ℕ → ℝ} {X : ℕ → Ω → ℕ} {s : ℕ}
    (ht_zero : t 0 = 0)
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1)
    (hX : ∀ r (hr : r < s),
      HasLaw (X r) (geometricMeasure ⟨1 - t r, by constructor <;> linarith [ht0 r hr, ht1 r hr]⟩)
        P)
    (hindep : iIndepFun X P) :
    variance (fun ω ↦ ((s + ∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) P =
      totalCountingErrorVar t s := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) P := by
    have hcast :
        (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) =
          fun ω ↦ ∑ r ∈ Finset.range s, (X r ω : ℝ) := by
      funext ω
      rw [Nat.cast_sum]
    rw [hcast]
    exact (integrable_finsetSum _ fun r hr ↦
      (memLp_cast_of_hasLaw_geometricMeasure
        (hX r (Finset.mem_range.mp hr))).integrable one_le_two).aestronglyMeasurable
  have hadd :
      (fun ω ↦ ((s + ∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) =
        fun ω ↦ (s : ℝ) + ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ) := by
    funext ω
    rw [Nat.cast_add]
  rw [hadd, variance_const_add hmeas (s : ℝ),
    variance_totalCountingError ht_zero ht0 ht1 hX hindep]

/-! ### Section 3.2.2: Case 2 — With True Positives -/

/-- Joint probability mass function `P(X_s = r, T_s = j)` in the presence of true positives
(Section 3.2.2, `main.tex:341-343`):
`choose (j - 1) r * (p * t) ^ r * (1 - p) ^ (j - 1 - r) * (p * (1 - t))` for `1 ≤ j` and
`r ≤ j - 1`, and `0` otherwise. -/
noncomputable def jointErrorWaitingWeight (p t : ℝ) (r j : ℕ) : ℝ :=
  if 1 ≤ j ∧ r ≤ j - 1 then
    ((j - 1).choose r : ℝ) * (p * t) ^ r * (1 - p) ^ (j - 1 - r) * (p * (1 - t))
  else 0

/-- Evaluation of `jointErrorWaitingWeight` on its support `1 ≤ j` and `r ≤ j - 1`
(`main.tex:341`). -/
theorem jointErrorWaitingWeight_of_le (p t : ℝ) {r j : ℕ} (hj : 1 ≤ j) (hr : r ≤ j - 1) :
    jointErrorWaitingWeight p t r j =
      ((j - 1).choose r : ℝ) * (p * t) ^ r * (1 - p) ^ (j - 1 - r) * (p * (1 - t)) := by
  simp [jointErrorWaitingWeight, hj, hr]

/-- Outside `1 ≤ j ∧ r ≤ j - 1`, `jointErrorWaitingWeight` vanishes (`main.tex:343`). -/
theorem jointErrorWaitingWeight_of_not_le (p t : ℝ) {r j : ℕ} (h : ¬ (1 ≤ j ∧ r ≤ j - 1)) :
    jointErrorWaitingWeight p t r j = 0 := by
  simp [jointErrorWaitingWeight, h]

/-- Genuine joint probability measure of `(X_s, T_s)` on `ℕ × ℕ` in the presence of true positives
with `p = P(U = 0) ∈ (0, 1]` and false-positive probability `t ∈ [0, 1)` (`main.tex:341-343`). -/
noncomputable def jointErrorWaitingMeasure (p t : ℝ) : Measure (ℕ × ℕ) :=
  Measure.sum fun z : ℕ × ℕ ↦
    ENNReal.ofReal (jointErrorWaitingWeight p t z.1 z.2) • Measure.dirac z

/-- Nonnegativity of `jointErrorWaitingWeight` for `p ∈ [0, 1]` and `t ∈ [0, 1]`. -/
theorem jointErrorWaitingWeight_nonneg {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r j : ℕ) :
    0 ≤ jointErrorWaitingWeight p t r j := by
  unfold jointErrorWaitingWeight
  split_ifs
  · have h1 : 0 ≤ 1 - p := by linarith
    have h2 : 0 ≤ 1 - t := by linarith
    positivity
  · exact le_rfl

/-- Singleton measure of `(r, j)` under `jointErrorWaitingMeasure p t`. -/
theorem jointErrorWaitingMeasure_singleton (p t : ℝ) (r j : ℕ) :
    jointErrorWaitingMeasure p t {(r, j)} =
      ENNReal.ofReal (jointErrorWaitingWeight p t r j) := by
  unfold jointErrorWaitingMeasure
  rw [Measure.sum_apply _ (measurableSet_singleton (r, j))]
  rw [tsum_eq_single (r, j)]
  · simp
  · intro z hz
    simp [Ne.symm hz]

/-- Real singleton probability under `jointErrorWaitingMeasure p t` matches `main.tex:341-343`. -/
theorem jointErrorWaitingMeasure_real_singleton {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (r j : ℕ) :
    (jointErrorWaitingMeasure p t).real {(r, j)} = jointErrorWaitingWeight p t r j := by
  rw [measureReal_def, jointErrorWaitingMeasure_singleton,
    ENNReal.toReal_ofReal (jointErrorWaitingWeight_nonneg hp0 hp1 ht0 ht1 r j)]

/-- Binomial row sum over `r` for fixed `j ≥ 1` (`main.tex:327-328,341`). -/
theorem tsum_jointErrorWaitingWeight_fst (p t : ℝ) (j : ℕ) :
    ∑' r : ℕ, jointErrorWaitingWeight p t r j =
      if 1 ≤ j then p * (1 - t) * (1 - p * (1 - t)) ^ (j - 1) else 0 := by
  split_ifs with hj
  · rw [tsum_eq_sum (s := Finset.range j)]
    · have hterm : ∀ r ∈ Finset.range j,
          jointErrorWaitingWeight p t r j =
            ((p * t) ^ r * (1 - p) ^ (j - 1 - r) * ((j - 1).choose r : ℝ)) * (p * (1 - t)) := by
        intro r hr
        have hle : r ≤ j - 1 := by
          have := Finset.mem_range.mp hr
          omega
        simp only [jointErrorWaitingWeight, hj, hle, and_self, ↓reduceIte]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hbin := add_pow (p * t) (1 - p) (j - 1)
      have hrange : Finset.range j = Finset.range ((j - 1) + 1) := by
        congr 1
        omega
      rw [hrange, ← hbin]
      have hbase : p * t + (1 - p) = 1 - p * (1 - t) := by ring
      rw [hbase]
      ring
    · intro r hr
      simp only [Finset.mem_range, not_lt] at hr
      have hnot : ¬ (1 ≤ j ∧ r ≤ j - 1) := by omega
      simp [jointErrorWaitingWeight, hnot]
  · have hzero : ∀ r : ℕ, jointErrorWaitingWeight p t r j = 0 := fun r ↦ by
      simp [jointErrorWaitingWeight, hj]
    simp [hzero]

private theorem jointErrorWaitingMeasure_apply (p t : ℝ) (s : Set (ℕ × ℕ)) :
    jointErrorWaitingMeasure p t s =
      ∑' z : ℕ × ℕ,
        s.indicator (fun w ↦ ENNReal.ofReal (jointErrorWaitingWeight p t w.1 w.2)) z := by
  unfold jointErrorWaitingMeasure
  rw [Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun z ↦ ?_
  by_cases hz : z ∈ s
  · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hz]
  · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, hz]

/-- `jointErrorWaitingMeasure p t` is a genuine probability measure whenever `0 < p ≤ 1` and
`0 ≤ t < 1`. -/
theorem isProbabilityMeasure_jointErrorWaitingMeasure {p t : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    IsProbabilityMeasure (jointErrorWaitingMeasure p t) := by
  constructor
  rw [jointErrorWaitingMeasure_apply]
  simp only [Set.indicator_univ]
  rw [tsum_prod', tsum_comm]
  have hrow : ∀ j : ℕ,
      ∑' r : ℕ, ENNReal.ofReal (jointErrorWaitingWeight p t r j) =
        ENNReal.ofReal (if 1 ≤ j then p * (1 - t) * (1 - p * (1 - t)) ^ (j - 1) else 0) := by
    intro j
    have hnonneg : ∀ r : ℕ, 0 ≤ jointErrorWaitingWeight p t r j :=
      fun r ↦ jointErrorWaitingWeight_nonneg hp0.le hp1 ht0 ht1.le r j
    have hsupp : Summable (fun r : ℕ ↦ jointErrorWaitingWeight p t r j) := by
      refine summable_of_ne_finset_zero (s := Finset.range j) fun r hr ↦ ?_
      simp only [Finset.mem_range, not_lt] at hr
      have hnot : ¬ (1 ≤ j ∧ r ≤ j - 1) := by omega
      simp [jointErrorWaitingWeight, hnot]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsupp, tsum_jointErrorWaitingWeight_fst]
  simp_rw [hrow]
  have hq0 : 0 < p * (1 - t) := mul_pos hp0 (by linarith)
  have hq1 : p * (1 - t) ≤ 1 := by nlinarith
  let q : I := ⟨p * (1 - t), hq0.le, hq1⟩
  have hq_ne : q ≠ 0 := by
    intro h0
    have : p * (1 - t) = 0 := congrArg Subtype.val h0
    linarith
  have hhas := hasSum_one_geometricMeasure hq_ne
  have hnonneg_j : ∀ j : ℕ,
      0 ≤ if 1 ≤ j then p * (1 - t) * (1 - p * (1 - t)) ^ (j - 1) else 0 := fun j ↦ by
    split_ifs
    · have : 0 ≤ 1 - p * (1 - t) := by linarith
      positivity
    · exact le_rfl
  have hsum_j : HasSum (fun j : ℕ ↦
      if 1 ≤ j then p * (1 - t) * (1 - p * (1 - t)) ^ (j - 1) else 0) 1 := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ¬ (1 ≤ 0) := by omega
    simp only [Finset.sum_range_one, h0, ↓reduceIte, sub_zero,
      Nat.le_add_left, add_tsub_cancel_right]
    refine hhas.congr_fun fun n ↦ ?_
    dsimp only [q]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg_j hsum_j.summable, hsum_j.tsum_eq,
    ENNReal.ofReal_one]

/-- **Waiting-time marginal with true positives** (`main.tex:327-328`): the second marginal of
`jointErrorWaitingMeasure p t` is `waitingTimeMeasure (p * (1 - t))`. -/
theorem jointErrorWaitingMeasure_map_snd {p t : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (jointErrorWaitingMeasure p t).map Prod.snd =
      waitingTimeMeasure ⟨p * (1 - t), mul_nonneg hp0.le (by linarith), by nlinarith⟩ := by
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.map_apply measurable_snd (measurableSet_singleton j),
    jointErrorWaitingMeasure_apply]
  classical
  simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  rw [tsum_prod', tsum_comm]
  rw [tsum_eq_single j]
  · simp only [↓reduceIte]
    have hnonneg : ∀ r : ℕ, 0 ≤ jointErrorWaitingWeight p t r j :=
      fun r ↦ jointErrorWaitingWeight_nonneg hp0.le hp1 ht0 ht1.le r j
    have hsupp : Summable (fun r : ℕ ↦ jointErrorWaitingWeight p t r j) := by
      refine summable_of_ne_finset_zero (s := Finset.range j) fun r hr ↦ ?_
      simp only [Finset.mem_range, not_lt] at hr
      have hnot : ¬ (1 ≤ j ∧ r ≤ j - 1) := by omega
      simp [jointErrorWaitingWeight, hnot]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsupp, tsum_jointErrorWaitingWeight_fst]
    by_cases hj : 1 ≤ j
    · simp only [hj, ↓reduceIte]
      have hq_ne :
          (⟨p * (1 - t), mul_nonneg hp0.le (by linarith), by nlinarith⟩ : I) ≠ 0 := by
        intro h0
        have : p * (1 - t) = 0 := congrArg Subtype.val h0
        have : 0 < p * (1 - t) := mul_pos hp0 (by linarith)
        linarith
      rw [waitingTimeMeasure_singleton hq_ne hj]
      congr 1
      dsimp only
      ring
    · have hj0 : j = 0 := by omega
      subst hj0
      simp
  · intro j' hj'
    simp [hj']

private theorem hasLaw_snd_of_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X T : Ω → ℕ} {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hXT : HasLaw (fun ω ↦ (X ω, T ω)) (jointErrorWaitingMeasure p t) P) :
    HasLaw T
      (waitingTimeMeasure ⟨p * (1 - t), mul_nonneg hp0.le (by linarith), by nlinarith⟩) P := by
  have hsnd : HasLaw Prod.snd
      (waitingTimeMeasure ⟨p * (1 - t), mul_nonneg hp0.le (by linarith), by nlinarith⟩)
      (jointErrorWaitingMeasure p t) :=
    ⟨measurable_snd.aemeasurable, jointErrorWaitingMeasure_map_snd hp0 hp1 ht0 ht1⟩
  exact hsnd.fun_comp hXT

/-- Explicit PMF formula for `T_s` in Case 2 (`main.tex:327-328`): for `j ≥ 1`,
`P(T_s = j) = p_s * (1 - t_s) * (1 - p_s + p_s * t_s) ^ (j - 1)
            = p_s * (1 - t_s) * (1 - p_s * (1 - t_s)) ^ (j - 1)`. -/
theorem waitingTime_pmf_withTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X T : Ω → ℕ} {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hXT : HasLaw (fun ω ↦ (X ω, T ω)) (jointErrorWaitingMeasure p t) P)
    {j : ℕ} (hj : 1 ≤ j) :
    P.real {ω | T ω = j} = p * (1 - t) * (1 - p + p * t) ^ (j - 1) ∧
      p * (1 - t) * (1 - p + p * t) ^ (j - 1) =
        p * (1 - t) * (1 - p * (1 - t)) ^ (j - 1) := by
  have hT := hasLaw_snd_of_joint hp0 hp1 ht0 ht1 hXT
  have hq_ne :
      (⟨p * (1 - t), mul_nonneg hp0.le (by linarith), by nlinarith⟩ : I) ≠ 0 := by
    intro h0
    have : p * (1 - t) = 0 := congrArg Subtype.val h0
    have : 0 < p * (1 - t) := mul_pos hp0 (by linarith)
    linarith
  have h1 : P.real {ω | T ω = j} = (1 - p * (1 - t)) ^ (j - 1) * (p * (1 - t)) := by
    rw [hT.measureReal_eq (measurableSet_singleton j), Set.ofPred_eq_eq_singleton,
      waitingTimeMeasure_real_singleton hq_ne hj]
  have h2 : 1 - p + p * t = 1 - p * (1 - t) := by ring
  constructor
  · rw [h1, h2]
    ring
  · rw [h2]

/-- Identification of the real multichoose coefficient at integer shape `r + 1` with the binomial
coefficient `(m + r).choose r`. -/
theorem multichoose_succ_natCast_eq_choose (r m : ℕ) :
    Ring.multichoose ((r + 1 : ℕ) : ℝ) m = ((m + r).choose r : ℝ) := by
  induction r generalizing m with
  | zero =>
    simp [Ring.multichoose_one]
  | succ r ihr =>
    induction m with
    | zero =>
      simp
    | succ m ihm =>
      have hcast : (((r + 1) + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, Ring.multichoose_succ_succ, ihr (m + 1), ← hcast, ihm]
      have hcho : (m + 1 + (r + 1)).choose (r + 1) =
          (m + 1 + r).choose r + (m + (r + 1)).choose (r + 1) := by
        have h1 : m + 1 + (r + 1) = (m + r + 1) + 1 := by omega
        have h2 : m + 1 + r = m + r + 1 := by omega
        have h3 : m + (r + 1) = m + r + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ]
      rw [hcho, Nat.cast_add]

/-- Each summand of the Pascal distribution in `main.tex:351` equals
`TauCeti.Probability.negativeBinomialWeightReal (r + 1) p m`. -/
theorem pascalWeight_eq_negativeBinomialWeightReal {p : ℝ} (r m : ℕ) :
    ((m + r).choose r : ℝ) * p ^ (r + 1) * (1 - p) ^ m =
      TauCeti.Probability.negativeBinomialWeightReal ((r + 1 : ℕ) : ℝ) p m := by
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by positivity),
    multichoose_succ_natCast_eq_choose]
  have hrpow : Real.rpow p ((r + 1 : ℕ) : ℝ) = p ^ (r + 1) := Real.rpow_natCast p (r + 1)
  rw [hrpow]

/-- **Pascal (negative binomial) distribution normalization** (`main.tex:351-354`): for every
`r : ℕ` and `0 < p ≤ 1`,
`∑' m : ℕ, choose (m + r) r * p ^ (r + 1) * (1 - p) ^ m = 1`. -/
theorem hasSum_pascal_eq_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (r : ℕ) :
    HasSum (fun m : ℕ ↦ ((m + r).choose r : ℝ) * p ^ (r + 1) * (1 - p) ^ m) 1 := by
  have habs : |1 - p| < 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hraw := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ((r + 1 : ℕ) : ℝ))
    (x := 1 - p) habs
  have hmul := hraw.mul_left (p ^ (r + 1))
  have hrhs : p ^ (r + 1) * (1 / (1 - (1 - p)) ^ ((r + 1 : ℕ) : ℝ)) = 1 := by
    rw [sub_sub_cancel, Real.rpow_natCast]
    have hp_ne : p ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hp0.ne'
    field_simp [hp_ne]
  rw [hrhs] at hmul
  refine hmul.congr_fun fun m ↦ ?_
  rw [multichoose_succ_natCast_eq_choose]
  ring

/-- **Law of total probability marginalization** (`main.tex:336,350-358`): summing the joint PMF
`P(X_s = r, T_s = j)` over all `j ≥ 1` gives `(1 - t) * t ^ r`, independent of `p ∈ (0, 1]`. -/
theorem hasSum_jointErrorWaitingWeight_snd {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (r : ℕ) :
    HasSum (fun j : ℕ ↦ jointErrorWaitingWeight p t r j) ((1 - t) * t ^ r) := by
  have hshift :
      HasSum (fun m : ℕ ↦ jointErrorWaitingWeight p t r (m + (r + 1))) ((1 - t) * t ^ r) := by
    have hpas := (hasSum_pascal_eq_one hp0 hp1 r).mul_left ((1 - t) * t ^ r)
    rw [mul_one] at hpas
    refine hpas.congr_fun fun m ↦ ?_
    have hcond : 1 ≤ m + (r + 1) ∧ r ≤ m + (r + 1) - 1 := by omega
    have hsub1 : m + (r + 1) - 1 = m + r := by omega
    rw [jointErrorWaitingWeight, ite_eq_left hcond, hsub1, Nat.add_sub_cancel, mul_pow, pow_succ]
    ring
  rw [← hasSum_nat_add_iff' (r + 1)]
  have hinit : ∑ j ∈ Finset.range (r + 1), jointErrorWaitingWeight p t r j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hlt : j < r + 1 := Finset.mem_range.mp hj
    have hnot : ¬ (1 ≤ j ∧ r ≤ j - 1) := by omega
    simp [jointErrorWaitingWeight, hnot]
  simpa [hinit] using hshift

/-- **Exact marginal invariance of `X_s`** (Section 3.2.2, `main.tex:357`): the first marginal of
`jointErrorWaitingMeasure p t` is `geometricMeasure (1 - t)`, completely independent of
`p ∈ (0, 1]`. -/
theorem jointErrorWaitingMeasure_map_fst {p t : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (jointErrorWaitingMeasure p t).map Prod.fst =
      geometricMeasure ⟨1 - t, by constructor <;> linarith⟩ := by
  apply Measure.ext_of_singleton
  intro r
  rw [Measure.map_apply measurable_fst (measurableSet_singleton r),
    jointErrorWaitingMeasure_apply]
  classical
  simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  rw [tsum_prod']
  rw [tsum_eq_single r]
  · simp only [↓reduceIte]
    have hnonneg : ∀ j : ℕ, 0 ≤ jointErrorWaitingWeight p t r j :=
      jointErrorWaitingWeight_nonneg hp0.le hp1 ht0 ht1.le r
    have hhas := hasSum_jointErrorWaitingWeight_snd (t := t) hp0 hp1 r
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hhas.summable, hhas.tsum_eq]
    have hq_ne : (⟨1 - t, by constructor <;> linarith⟩ : I) ≠ 0 := by
      intro h0
      have : 1 - t = 0 := congrArg Subtype.val h0
      linarith
    rw [geometricMeasure_singleton hq_ne r]
    congr 1
    dsimp only
    ring
  · intro r' hr'
    simp [hr']

private theorem hasLaw_fst_of_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X T : Ω → ℕ} {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hXT : HasLaw (fun ω ↦ (X ω, T ω)) (jointErrorWaitingMeasure p t) P) :
    HasLaw X (geometricMeasure ⟨1 - t, by constructor <;> linarith⟩) P := by
  have hfst : HasLaw Prod.fst (geometricMeasure ⟨1 - t, by constructor <;> linarith⟩)
      (jointErrorWaitingMeasure p t) :=
    ⟨measurable_fst.aemeasurable, jointErrorWaitingMeasure_map_fst hp0 hp1 ht0 ht1⟩
  exact hfst.fun_comp hXT

/-- **Counting-error PMF in Case 2** (`main.tex:357`): for every `r : ℕ`,
`P(X_s = r) = (1 - t_s) * t_s ^ r`, independent of `p_s ∈ (0, 1]`. -/
theorem countingError_pmf_withTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X T : Ω → ℕ} {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hXT : HasLaw (fun ω ↦ (X ω, T ω)) (jointErrorWaitingMeasure p t) P) (r : ℕ) :
    P.real {ω | X ω = r} = (1 - t) * t ^ r := by
  have hX := hasLaw_fst_of_joint hp0 hp1 ht0 ht1 hXT
  have hq_ne : (⟨1 - t, by constructor <;> linarith⟩ : I) ≠ 0 := by
    intro h0
    have : 1 - t = 0 := congrArg Subtype.val h0
    linarith
  rw [hX.measureReal_eq (measurableSet_singleton r), Set.ofPred_eq_eq_singleton,
    geometricMeasure_real_singleton hq_ne r]
  dsimp only
  ring

/-- **Counting-error expectation in Case 2** (`main.tex:364`): `E(X_s) = t_s / (1 - t_s)`. -/
theorem integral_countingError_withTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X T : Ω → ℕ} {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hXT : HasLaw (fun ω ↦ (X ω, T ω)) (jointErrorWaitingMeasure p t) P) :
    P[fun ω ↦ (X ω : ℝ)] = countingErrorMean t :=
  integral_countingError_of_geometric ht0 ht1 (hasLaw_fst_of_joint hp0 hp1 ht0 ht1 hXT)

/-- **Counting-error variance in Case 2** (`main.tex:369`): `V(X_s) = t_s / (1 - t_s) ^ 2`. -/
theorem variance_countingError_withTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X T : Ω → ℕ} {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hXT : HasLaw (fun ω ↦ (X ω, T ω)) (jointErrorWaitingMeasure p t) P) :
    variance (fun ω ↦ (X ω : ℝ)) P = countingErrorVar t :=
  variance_countingError_of_geometric ht0 ht1 (hasLaw_fst_of_joint hp0 hp1 ht0 ht1 hXT)

/-- **Waiting-time expectation in Case 2** (`main.tex:328,374`):
`E(T_s) = 1 / (p_s * (1 - t_s))`. -/
theorem integral_waitingTime_withTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X T : Ω → ℕ} {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hXT : HasLaw (fun ω ↦ (X ω, T ω)) (jointErrorWaitingMeasure p t) P) :
    P[fun ω ↦ (T ω : ℝ)] = 1 / (p * (1 - t)) := by
  have hT := hasLaw_snd_of_joint hp0 hp1 ht0 ht1 hXT
  have hq_ne :
      (⟨p * (1 - t), mul_nonneg hp0.le (by linarith), by nlinarith⟩ : I) ≠ 0 := by
    intro h0
    have : p * (1 - t) = 0 := congrArg Subtype.val h0
    have : 0 < p * (1 - t) := mul_pos hp0 (by linarith)
    linarith
  simpa using integral_of_hasLaw_waitingTimeMeasure hq_ne hT

/-- Almost surely under `jointErrorWaitingMeasure p t`, `1 ≤ T` and `X ≤ T - 1`. -/
theorem ae_bounds_of_hasLaw_jointErrorWaitingMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X T : Ω → ℕ} {p t : ℝ}
    (hXT : HasLaw (fun ω ↦ (X ω, T ω)) (jointErrorWaitingMeasure p t) P) :
    ∀ᵐ ω ∂P, 1 ≤ T ω ∧ X ω ≤ T ω - 1 := by
  have hbad : (jointErrorWaitingMeasure p t) {z : ℕ × ℕ | ¬ (1 ≤ z.2 ∧ z.1 ≤ z.2 - 1)} = 0 := by
    rw [jointErrorWaitingMeasure_apply]
    have hzero : ∀ z : ℕ × ℕ,
        ({z : ℕ × ℕ | ¬ (1 ≤ z.2 ∧ z.1 ≤ z.2 - 1)}).indicator
          (fun w ↦ ENNReal.ofReal (jointErrorWaitingWeight p t w.1 w.2)) z = 0 := by
      intro z
      by_cases hz : 1 ≤ z.2 ∧ z.1 ≤ z.2 - 1
      · simp [hz]
      · simp [Set.indicator_apply, jointErrorWaitingWeight, hz]
    simp only [hzero, tsum_zero]
  have hzero : P {ω | ¬ (1 ≤ T ω ∧ X ω ≤ T ω - 1)} = 0 := by
    rw [hXT.measure_eq (p := fun z : ℕ × ℕ ↦ ¬ (1 ≤ z.2 ∧ z.1 ≤ z.2 - 1))
      MeasurableSet.of_discrete, hbad]
  rwa [ae_iff]

/-- **Expected number of true positives during a state change** (`main.tex:374`, subtraction
derivation): for `Y_s = T_s - 1 - X_s`,
`E(Y_s) = E(T_s) - (E(X_s) + 1) = (1 - p_s) / (p_s * (1 - t_s))`. -/
theorem integral_truePositives_withTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X T : Ω → ℕ} {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hXT : HasLaw (fun ω ↦ (X ω, T ω)) (jointErrorWaitingMeasure p t) P) :
    P[fun ω ↦ ((T ω - 1 - X ω : ℕ) : ℝ)] = (1 - p) / (p * (1 - t)) := by
  have : IsProbabilityMeasure (jointErrorWaitingMeasure p t) :=
    isProbabilityMeasure_jointErrorWaitingMeasure hp0 hp1 ht0 ht1
  have : IsProbabilityMeasure P := hXT.isProbabilityMeasure
  have hX := hasLaw_fst_of_joint hp0 hp1 ht0 ht1 hXT
  have hT := hasLaw_snd_of_joint hp0 hp1 ht0 ht1 hXT
  have hX_int : Integrable (fun ω ↦ (X ω : ℝ)) P :=
    (memLp_cast_of_hasLaw_geometricMeasure hX).integrable one_le_two
  have hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P := by
    have hTsub := (memLp_cast_of_hasLaw_geometricMeasure
      (hasLaw_sub_one_of_hasLaw_waitingTimeMeasure hT)).integrable one_le_two
    have hae : (fun ω ↦ (T ω : ℝ)) =ᵐ[P] fun ω ↦ ((T ω - 1 : ℕ) : ℝ) + 1 := by
      filter_upwards [ae_one_le_of_hasLaw_waitingTimeMeasure hT] with ω hω
      rw [Nat.cast_sub hω, Nat.cast_one]
      ring
    exact (hTsub.add (integrable_const 1)).congr hae.symm
  have hX1_int : Integrable (fun ω ↦ (X ω : ℝ) + 1) P := hX_int.add (integrable_const 1)
  have hae : (fun ω ↦ ((T ω - 1 - X ω : ℕ) : ℝ)) =ᵐ[P] fun ω ↦ (T ω : ℝ) - ((X ω : ℝ) + 1) := by
    filter_upwards [ae_bounds_of_hasLaw_jointErrorWaitingMeasure hXT] with ω hω
    rw [Nat.cast_sub hω.2, Nat.cast_sub hω.1, Nat.cast_one]
    ring
  rw [integral_congr_ae hae, integral_sub hT_int hX1_int,
    integral_add hX_int (integrable_const 1), integral_const,
    integral_waitingTime_withTP hp0 hp1 ht0 ht1 hXT,
    integral_countingError_withTP hp0 hp1 ht0 ht1 hXT]
  simp only [probReal_univ, one_smul]
  unfold countingErrorMean
  have h1t : 1 - t ≠ 0 := by linarith
  field_simp [hp0.ne', h1t]
  ring

/-- **Direct marginal distribution of true positives `Y_s = T_s - 1 - X_s`** (`main.tex:374`,
"doing a similar calculation"): `Y_s` follows `geometricMeasure (p * (1 - t) / (1 - p * t))`. -/
theorem jointErrorWaitingMeasure_map_truePositives {p t : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (jointErrorWaitingMeasure p t).map (fun z : ℕ × ℕ ↦ z.2 - 1 - z.1) =
      geometricMeasure ⟨p * (1 - t) / (1 - p * t),
        div_nonneg (mul_nonneg hp0.le (by linarith)) (by nlinarith),
        (div_le_one (by nlinarith)).mpr (by nlinarith)⟩ := by
  have hden_pos : 0 < 1 - p * t := by nlinarith
  have hq0 : 0 < p * (1 - t) / (1 - p * t) := div_pos (mul_pos hp0 (by linarith)) hden_pos
  have hq1 : p * (1 - t) / (1 - p * t) ≤ 1 := (div_le_one hden_pos).mpr (by nlinarith)
  let q : I := ⟨p * (1 - t) / (1 - p * t), hq0.le, hq1⟩
  have hq_ne : q ≠ 0 := by
    intro h0
    have : p * (1 - t) / (1 - p * t) = 0 := congrArg Subtype.val h0
    linarith
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton y),
    jointErrorWaitingMeasure_apply]
  classical
  simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  rw [tsum_prod']
  have hinner : ∀ r : ℕ,
      ∑' j : ℕ, (if j - 1 - r = y then ENNReal.ofReal (jointErrorWaitingWeight p t r j) else 0) =
        ENNReal.ofReal
          (((r + y).choose y : ℝ) * (p * t) ^ r * (1 - p) ^ y * (p * (1 - t))) := by
    intro r
    rw [tsum_eq_single (r + y + 1)]
    · have hsub : r + y + 1 - 1 - r = y := by omega
      have hcond : 1 ≤ r + y + 1 ∧ r ≤ r + y + 1 - 1 := by omega
      have hsub1 : r + y + 1 - 1 = r + y := by omega
      have hsym : (r + y).choose r = (r + y).choose y := by
        have h := Nat.choose_symm (by omega : r ≤ r + y)
        have h3 : r + y - r = y := by omega
        rw [h3] at h
        exact h.symm
      rw [ite_eq_left hsub, jointErrorWaitingWeight, ite_eq_left hcond, hsub1,
        Nat.add_sub_cancel_left, hsym]
    · intro j hj
      by_cases hcond : j - 1 - r = y
      · simp only [hcond, ↓reduceIte]
        have hnot : ¬ (1 ≤ j ∧ r ≤ j - 1) := by omega
        simp [jointErrorWaitingWeight, hnot]
      · simp [hcond]
  simp_rw [hinner]
  have habs : |p * t| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hp0.le ht0)]
    nlinarith
  have hraw := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ((y + 1 : ℕ) : ℝ))
    (x := p * t) habs
  have hmul := hraw.mul_right ((1 - p) ^ y * (p * (1 - t)))
  have hterm :
      (fun r : ℕ ↦ ((r + y).choose y : ℝ) * (p * t) ^ r * (1 - p) ^ y * (p * (1 - t))) =
        fun r : ℕ ↦ Ring.multichoose ((y + 1 : ℕ) : ℝ) r * (p * t) ^ r *
          ((1 - p) ^ y * (p * (1 - t))) := by
    funext r
    rw [multichoose_succ_natCast_eq_choose]
    ring
  have hhas : HasSum
      (fun r : ℕ ↦ ((r + y).choose y : ℝ) * (p * t) ^ r * (1 - p) ^ y * (p * (1 - t)))
      ((1 - (q : ℝ)) ^ y * (q : ℝ)) := by
    rw [hterm]
    have hval : 1 / (1 - p * t) ^ ((y + 1 : ℕ) : ℝ) * ((1 - p) ^ y * (p * (1 - t))) =
        (1 - (q : ℝ)) ^ y * (q : ℝ) := by
      rw [Real.rpow_natCast]
      have h1q : 1 - (q : ℝ) = (1 - p) / (1 - p * t) := by
        dsimp only [q]
        field_simp [hden_pos.ne']
        ring
      rw [h1q, div_pow, pow_succ]
      dsimp only [q]
      field_simp [hden_pos.ne']
    rwa [← hval]
  have hnonneg : ∀ r : ℕ,
      0 ≤ ((r + y).choose y : ℝ) * (p * t) ^ r * (1 - p) ^ y * (p * (1 - t)) := fun r ↦ by
    have h1 : 0 ≤ 1 - p := by linarith
    have h2 : 0 ≤ 1 - t := by linarith
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hhas.summable, hhas.tsum_eq,
    geometricMeasure_singleton hq_ne y]

/-! ### Total Counting Error and Corrected Counter in Case 2 (Equations (9)–(10)) -/

/-- **Expected total counting error with true positives** (Equation `\eqref{ 2}`, `main.tex:380`):
if `(X_r, T_r) ~ jointErrorWaitingMeasure (p r) (t r)` with `t 0 = 0`, then
`E(S_s) = ∑_{r=1}^{s-1} t_r / (1 - t_r)`, independent of `p_r ∈ (0, 1]`. -/
theorem integral_totalCountingError_withTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p t : ℕ → ℝ} {X T : ℕ → Ω → ℕ} {s : ℕ}
    (ht_zero : t 0 = 0)
    (hp0 : ∀ r < s, 0 < p r) (hp1 : ∀ r < s, p r ≤ 1)
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1)
    (hXT : ∀ r < s, HasLaw (fun ω ↦ (X r ω, T r ω)) (jointErrorWaitingMeasure (p r) (t r)) P) :
    P[fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)] = totalCountingErrorMean t s :=
  integral_totalCountingError ht_zero ht0 ht1 fun r hr ↦
    hasLaw_fst_of_joint (hp0 r hr) (hp1 r hr) (ht0 r hr) (ht1 r hr) (hXT r hr)

/-- **Total counting error variance with true positives** (Equation `\eqref{ 2}`, `main.tex:381`):
under mutual independence of `X_r`, `V(S_s) = ∑_{r=1}^{s-1} t_r / (1 - t_r) ^ 2`. -/
theorem variance_totalCountingError_withTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p t : ℕ → ℝ} {X T : ℕ → Ω → ℕ} {s : ℕ}
    (ht_zero : t 0 = 0)
    (hp0 : ∀ r < s, 0 < p r) (hp1 : ∀ r < s, p r ≤ 1)
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1)
    (hXT : ∀ r < s, HasLaw (fun ω ↦ (X r ω, T r ω)) (jointErrorWaitingMeasure (p r) (t r)) P)
    (hindep : iIndepFun X P) :
    variance (fun ω ↦ ((∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) P =
      totalCountingErrorVar t s :=
  variance_totalCountingError ht_zero ht0 ht1
    (fun r hr ↦ hasLaw_fst_of_joint (hp0 r hr) (hp1 r hr) (ht0 r hr) (ht1 r hr) (hXT r hr))
    hindep

/-- **Expected corrected counter with true positives** (Equation `\eqref{CorrectedCounter2}`,
`main.tex:391`): `E(N_s) = s + E(S_s)`. -/
theorem integral_correctedCounter_withTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p t : ℕ → ℝ} {X T : ℕ → Ω → ℕ} {s : ℕ}
    (ht_zero : t 0 = 0)
    (hp0 : ∀ r < s, 0 < p r) (hp1 : ∀ r < s, p r ≤ 1)
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1)
    (hXT : ∀ r < s, HasLaw (fun ω ↦ (X r ω, T r ω)) (jointErrorWaitingMeasure (p r) (t r)) P) :
    P[fun ω ↦ ((s + ∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)] = correctedCounterMean t s :=
  integral_correctedCounter ht_zero ht0 ht1 fun r hr ↦
    hasLaw_fst_of_joint (hp0 r hr) (hp1 r hr) (ht0 r hr) (ht1 r hr) (hXT r hr)

/-- **Corrected counter variance with true positives** (Equation `\eqref{CorrectedCounter2}`,
`main.tex:392`): `V(N_s) = V(S_s)`. -/
theorem variance_correctedCounter_withTP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p t : ℕ → ℝ} {X T : ℕ → Ω → ℕ} {s : ℕ}
    (ht_zero : t 0 = 0)
    (hp0 : ∀ r < s, 0 < p r) (hp1 : ∀ r < s, p r ≤ 1)
    (ht0 : ∀ r < s, 0 ≤ t r) (ht1 : ∀ r < s, t r < 1)
    (hXT : ∀ r < s, HasLaw (fun ω ↦ (X r ω, T r ω)) (jointErrorWaitingMeasure (p r) (t r)) P)
    (hindep : iIndepFun X P) :
    variance (fun ω ↦ ((s + ∑ r ∈ Finset.range s, X r ω : ℕ) : ℝ)) P =
      totalCountingErrorVar t s :=
  variance_correctedCounter ht_zero ht0 ht1
    (fun r hr ↦ hasLaw_fst_of_joint (hp0 r hr) (hp1 r hr) (ht0 r hr) (ht1 r hr) (hXT r hr))
    hindep

end Papers.arxiv_2210_15630
