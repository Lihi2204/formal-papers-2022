module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.CausalState
public import PaperLib.InformationTheory.Entropy.DiscreteBits
public import PaperLib.InformationTheory.Entropy.Finite.BinaryEntropy
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.Combinatorics.SubsetSumEntropy

/-!
# System Model for State Amplification and Masking While Timely Updating

Formalization of Section II (*System Model*) of Omur Ozel, Aylin Yener, and Sennur Ulukus,
*"State Amplification and Masking While Timely Updating"* (`arXiv:2202.11682v1`):

1. **Base-2 binary entropy (`InformationTheory.realBinaryEntropyBits`) and Bernoulli
   entropy bridges**:
   `Real.negMulLog` expansion (`realBinaryEntropyBits_eq_negMulLog`), evaluation at $2^{-1}$,
   and exact bridges from `InformationTheory.bernoulliPMF r` ($r \in [0, 1]$) to
   `InformationTheory.realBinaryEntropyBits r` (`pmfEntropyBase_two_bernoulliPMF`,
   `entropyRVBits_bernoulliPMF`).
2. **Discrete-time battery dynamics and energy causality (Eq. (1))**: single-slot battery update
   $B_{t+1} = B_t + E_t - X_t$ (`batteryStep`, `batteryTrajectory`), zero-battery causality
   $X_t \le E_t$ (`IsZeroBatteryCausal`), infinite-battery causality $X_t \le B_t + E_t$
   (`IsInfiniteBatteryCausal`), inclusion of zero-battery policies in infinite-battery policies, and
   the cumulative energy conservation identity $B_T + \sum_{t < T} X_t = B_0 + \sum_{t < T} E_t$.
3. **Age of Information (AoI) evolution and inter-update distributions (Eqs. (2)–(4))**:
   instantaneous AoI $A(t) = t - u(t)$ (`instAoI`), per-cycle peak and cumulative AoI
   (`cyclePeakAoI`, `cycleAoISum`), finite-horizon offset identities
   (`finset_avgPeakAoI_offset_eq`, `finset_avgAoI_offset_eq`), the positive integer inter-update
   duration carrier `InterUpdatePMF` with moments, stationary single-letter peak and average AoI
   (`InterUpdatePMF.peakAoI`, `InterUpdatePMF.avgAoI`, and offset forms), Shannon entropy in bits
   (`InterUpdatePMF.entropyBits`), timing channel rate (`InterUpdatePMF.timingRate`), lower bounds
   ($\mathbb{E}[V] \ge 1$, $A_p \ge 1$, $A_a \ge 1/2$), deterministic point-mass distributions
   (`pureInterUpdatePMF`), and convex mixtures (`mixInterUpdatePMF`) with linearity of moments and
   concavity of Shannon entropy.
4. **Energy State Uncertainty (ESU) reduction and causal-state bridges (Eqs. (5)–(7))**:
   multi-letter ESU reduction $\Delta = \frac{1}{n} I(E^n; Y^n) = \frac{1}{n}(H(E^n) -
   H(E^n \mid Y^n))$ (`blockESUReduction`, `blockESUReduction_eq_condEntropySub`,
   `blockESUReduction_eq_mutualInfo`, `blockESUReduction_nonneg`,
   `blockESUReduction_le_stateEntropy`), agreement with
   `InformationTheory.CausalStateBlockCode.blockESUReduction` on binary states and outputs
   (`blockESUReduction_causalStateBlockCode_eq`), the multi-letter state-entropy bound
   $\Delta \le H_b(q)$, and Bernoulli-state specializations of
   `InformationTheory.InCausalAmpRegion` and `InformationTheory.InCausalMaskRegion`.

## Main declarations

- `realBinaryEntropyBits_eq_negMulLog`, `realBinaryEntropyBits_inv_two`,
  `toReal_bernoulliPMF_apply`, `pmfEntropyBase_two_bernoulliPMF`,
  `entropyRVBits_eq_pmfEntropyBase_map`, `entropyRVBits_bernoulliPMF`.
- `batteryStep`, `batteryStep_def`, `batteryTrajectory`, `batteryTrajectory_zero`,
  `batteryTrajectory_succ`, `IsZeroBatteryCausal`, `isZeroBatteryCausal_def`,
  `isZeroBatteryCausal_iff`, `IsInfiniteBatteryCausal`, `isInfiniteBatteryCausal_def`,
  `isInfiniteBatteryCausal_iff`, `IsZeroBatteryCausal.isInfiniteBatteryCausal`,
  `batteryTrajectory_add_sum_input`, `sum_input_le_init_add_sum_energy`.
- `instAoI`, `instAoI_def`, `instAoI_at_update`, `cyclePeakAoI`, `cyclePeakAoI_def`,
  `cycleAoISum`, `cycleAoISum_def`, `cycleAoISum_eq`, `finset_avgPeakAoI_offset_eq`,
  `finset_avgAoI_offset_eq`.
- `InterUpdatePMF`, `summable_toReal_pmf`, `tsum_toReal_pmf`, `InterUpdatePMF.firstMoment`,
  `InterUpdatePMF.secondMoment`, `InterUpdatePMF.peakAoI`, `InterUpdatePMF.peakAoIOffset`,
  `InterUpdatePMF.avgAoI`, `InterUpdatePMF.avgAoIOffset`, `InterUpdatePMF.entropyBits`,
  `InterUpdatePMF.timingRate`, `InterUpdatePMF.one_le_firstMoment`,
  `InterUpdatePMF.firstMoment_pos`, `InterUpdatePMF.one_le_peakAoI`,
  `InterUpdatePMF.firstMoment_le_secondMoment`, `InterUpdatePMF.secondMoment_pos`,
  `InterUpdatePMF.half_le_avgAoI`, `InterUpdatePMF.avgAoI_pos`, `InterUpdatePMF.avgAoI_le_iff`,
  `InterUpdatePMF.entropyBits_nonneg`, `InterUpdatePMF.timingRate_nonneg`.
- `pureInterUpdatePMF`, `pureInterUpdatePMF_pmf`, `firstMoment_pureInterUpdatePMF`,
  `secondMoment_pureInterUpdatePMF`, `peakAoI_pureInterUpdatePMF`, `avgAoI_pureInterUpdatePMF`,
  `entropyBits_pureInterUpdatePMF`, `timingRate_pureInterUpdatePMF`.
- `mixInterUpdatePMF`, `mixInterUpdatePMF_pmf`, `firstMoment_mixInterUpdatePMF`,
  `secondMoment_mixInterUpdatePMF`, `peakAoI_mixInterUpdatePMF`,
  `add_mul_entropyBits_le_mixInterUpdatePMF`.
- `blockESUReduction`, `blockESUReduction_def`, `blockESUReduction_eq_condEntropySub`,
  `blockESUReduction_eq_mutualInfo`, `blockESUReduction_eq_pmfEntropyBase`,
  `blockESUReduction_nonneg`, `blockESUReduction_le_stateEntropy`,
  `blockESUReduction_le_pmfEntropyBase`, `blockESUReduction_causalStateBlockCode_eq`,
  `blockESUReduction_causalStateBlockCode_le_stateEntropy`,
  `blockESUReduction_causalStateBlockCode_le_realBinaryEntropyBits`,
  `causalCondStateMutualInfoBits_bernoulliPMF_le`, `inCausalAmpRegion_bernoulliPMF_iff`,
  `inCausalAmpRegion_of_isDetCausalEncoder_iff`, `inCausalMaskRegion_nonneg_of_mem`.

## Source correspondence

Corresponds to `isit_final.tex`, Section II:
- Battery evolution Eq. (1) (ll. 75–80): `batteryStep`, `batteryTrajectory`,
  `IsZeroBatteryCausal`, `IsInfiniteBatteryCausal`, `batteryTrajectory_add_sum_input`,
  `sum_input_le_init_add_sum_energy`.
- Instantaneous AoI, peak AoI Eq., average AoI Eq., and
  stationary single-letter forms Eq. (4) (ll. 81–95, Fig. ): `instAoI`,
  `cyclePeakAoI`, `cycleAoISum`, `finset_avgPeakAoI_offset_eq`, `finset_avgAoI_offset_eq`,
  `InterUpdatePMF`, `InterUpdatePMF.peakAoI`, `InterUpdatePMF.avgAoI`, `pureInterUpdatePMF`,
  `mixInterUpdatePMF`.
- Energy state uncertainty (ESU) reduction Eq. (5) (ll. 96–102): `blockESUReduction`,
  `blockESUReduction_eq_condEntropySub`, `blockESUReduction_eq_mutualInfo`,
  `blockESUReduction_nonneg`, `blockESUReduction_le_stateEntropy`,
  `blockESUReduction_causalStateBlockCode_eq`,
  `blockESUReduction_causalStateBlockCode_le_realBinaryEntropyBits`.
- State amplification region Eq. and state masking region
  Eq. (ll. 110–125): bridged to
  `InformationTheory.InCausalAmpRegion` and `InformationTheory.InCausalMaskRegion` via
  `inCausalAmpRegion_bernoulliPMF_iff`, `inCausalAmpRegion_of_isDetCausalEncoder_iff`, and
  `inCausalMaskRegion_nonneg_of_mem`.

## Formalization Notes

- In `isit_final.tex`, line 89, the denominator of the finite-horizon
  average AoI expression in Eq. is written with dummy index $j$ summing
  $V_i$ (`2 \sum_{j=1}^{n} V_i`); the intended sum over the $n$ inter-update durations is
  $2 \sum_{i=1}^{n} V_i$, formalized in `finset_avgAoI_offset_eq`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2202_11682

/-! ### 1. Base-2 Binary Entropy (`InformationTheory.realBinaryEntropyBits`) & Bridges -/

section BinaryEntropyHelpers

/-- Decomposition of base-$2$ binary entropy `InformationTheory.realBinaryEntropyBits p` in terms
of `Real.negMulLog`. -/
theorem realBinaryEntropyBits_eq_negMulLog (p : ℝ) :
    InformationTheory.realBinaryEntropyBits p =
      (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
  rw [InformationTheory.realBinaryEntropyBits_def, InformationTheory.realBinaryEntropy_def]

/-- Base-$2$ binary entropy equals $1$ at $p = 2^{-1}$. -/
theorem realBinaryEntropyBits_inv_two :
    InformationTheory.realBinaryEntropyBits 2⁻¹ = 1 := by
  simpa only [one_div] using InformationTheory.realBinaryEntropyBits_half

/-- Real probability mass of `InformationTheory.bernoulliPMF r` at `b : Bool` for
$r \in [0, 1]$. -/
theorem toReal_bernoulliPMF_apply {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (b : Bool) :
    (InformationTheory.bernoulliPMF r b).toReal = if b then r else 1 - r := by
  cases b
  · simp [InformationTheory.bernoulliPMF_apply_false hr0 hr1, sub_nonneg.mpr hr1]
  · simp [InformationTheory.bernoulliPMF_apply_true hr0 hr1, hr0]

/-- Base-$2$ Shannon entropy of `InformationTheory.bernoulliPMF r` for $r \in [0, 1]$ equals
`InformationTheory.realBinaryEntropyBits r`. -/
theorem pmfEntropyBase_two_bernoulliPMF {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    InformationTheory.pmfEntropyBase 2 (InformationTheory.bernoulliPMF r) =
      InformationTheory.realBinaryEntropyBits r := by
  rw [InformationTheory.pmfEntropyBase_def, Fintype.sum_bool,
    InformationTheory.bernoulliPMF_apply_true hr0 hr1,
    InformationTheory.bernoulliPMF_apply_false hr0 hr1,
    ENNReal.toReal_ofReal hr0, ENNReal.toReal_ofReal (sub_nonneg.mpr hr1),
    Nat.cast_ofNat, realBinaryEntropyBits_eq_negMulLog]

/-- Bridge between `InformationTheory.entropyRVBits P U` and
`InformationTheory.pmfEntropyBase 2 (P.map U)`. -/
theorem entropyRVBits_eq_pmfEntropyBase_map {Ω α : Type*} [Fintype α] (P : PMF Ω) (U : Ω → α) :
    InformationTheory.entropyRVBits P U = InformationTheory.pmfEntropyBase 2 (P.map U) := by
  rw [InformationTheory.entropyRVBits_def, InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat]

/-- Base-$2$ random-variable entropy of `id` under `InformationTheory.bernoulliPMF r` for
$r \in [0, 1]$ equals `InformationTheory.realBinaryEntropyBits r`. -/
theorem entropyRVBits_bernoulliPMF {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    InformationTheory.entropyRVBits (InformationTheory.bernoulliPMF r) id =
      InformationTheory.realBinaryEntropyBits r := by
  rw [entropyRVBits_eq_pmfEntropyBase_map, PMF.map_id, pmfEntropyBase_two_bernoulliPMF hr0 hr1]

end BinaryEntropyHelpers

/-! ### 2. Discrete-Time Battery Dynamics and Energy Causality (Eq. (1)) -/

section BatteryDynamics

/-- Single-slot battery state update $B_{t+1} = B_t + E_t - X_t$. -/
def batteryStep (B E X : ℕ) : ℕ :=
  B + E - X

/-- Definitional unfolding of `batteryStep`. -/
lemma batteryStep_def (B E X : ℕ) : batteryStep B E X = B + E - X := by rfl

/-- Discrete-time battery trajectory $B_t$ starting from $B_0$ under energy arrival sequence $E$
and channel input sequence $X$. -/
def batteryTrajectory (B₀ : ℕ) (E X : ℕ → ℕ) : ℕ → ℕ
  | 0 => B₀
  | t + 1 => batteryStep (batteryTrajectory B₀ E X t) (E t) (X t)

/-- Initial battery level at time $t = 0$. -/
@[simp, grind =] lemma batteryTrajectory_zero (B₀ : ℕ) (E X : ℕ → ℕ) :
    batteryTrajectory B₀ E X 0 = B₀ := by rfl

/-- One-step recurrence for `batteryTrajectory`. -/
@[simp, grind =] lemma batteryTrajectory_succ (B₀ : ℕ) (E X : ℕ → ℕ) (t : ℕ) :
    batteryTrajectory B₀ E X (t + 1) =
      batteryStep (batteryTrajectory B₀ E X t) (E t) (X t) := by rfl

/-- Zero-battery ($B_{\max} = 0$) binary energy causality predicate: at every slot $t$,
$X_t \le E_t$ with binary input $X_t \in \{0, 1\}$ and binary energy arrival $E_t \in \{0, 1\}$. -/
def IsZeroBatteryCausal (E X : ℕ → ℕ) : Prop :=
  ∀ t, X t ≤ E t ∧ X t ≤ 1 ∧ E t ≤ 1

/-- Definitional unfolding of `IsZeroBatteryCausal`. -/
lemma isZeroBatteryCausal_def (E X : ℕ → ℕ) :
    IsZeroBatteryCausal E X = ∀ t, X t ≤ E t ∧ X t ≤ 1 ∧ E t ≤ 1 := by rfl

/-- Equivalence characterization of `IsZeroBatteryCausal`. -/
@[simp, grind =] theorem isZeroBatteryCausal_iff {E X : ℕ → ℕ} :
    IsZeroBatteryCausal E X ↔ ∀ t, X t ≤ E t ∧ X t ≤ 1 ∧ E t ≤ 1 := by rfl

/-- Infinite-battery ($B_{\max} = \infty$) binary energy causality predicate starting from initial
battery state $B_0$: at every slot $t$, $X_t \le B_t + E_t$ with $X_t, E_t \in \{0, 1\}$. -/
def IsInfiniteBatteryCausal (B₀ : ℕ) (E X : ℕ → ℕ) : Prop :=
  ∀ t, X t ≤ batteryTrajectory B₀ E X t + E t ∧ X t ≤ 1 ∧ E t ≤ 1

/-- Definitional unfolding of `IsInfiniteBatteryCausal`. -/
lemma isInfiniteBatteryCausal_def (B₀ : ℕ) (E X : ℕ → ℕ) :
    IsInfiniteBatteryCausal B₀ E X =
      ∀ t, X t ≤ batteryTrajectory B₀ E X t + E t ∧ X t ≤ 1 ∧ E t ≤ 1 := by rfl

/-- Equivalence characterization of `IsInfiniteBatteryCausal`. -/
@[simp, grind =] theorem isInfiniteBatteryCausal_iff {B₀ : ℕ} {E X : ℕ → ℕ} :
    IsInfiniteBatteryCausal B₀ E X ↔
      ∀ t, X t ≤ batteryTrajectory B₀ E X t + E t ∧ X t ≤ 1 ∧ E t ≤ 1 := by rfl

/-- Any zero-battery causal sequence pair is infinite-battery causal for every initial battery
level $B_0$. -/
theorem IsZeroBatteryCausal.isInfiniteBatteryCausal {E X : ℕ → ℕ}
    (h : IsZeroBatteryCausal E X) (B₀ : ℕ) :
    IsInfiniteBatteryCausal B₀ E X :=
  fun t ↦ ⟨(h t).1.trans (Nat.le_add_left _ _), (h t).2.1, (h t).2.2⟩

/-- Exact finite-horizon energy conservation law for an infinite-battery causal trajectory:
$B_T + \sum_{t=0}^{T-1} X_t = B_0 + \sum_{t=0}^{T-1} E_t$. -/
theorem batteryTrajectory_add_sum_input {B₀ : ℕ} {E X : ℕ → ℕ}
    (h : IsInfiniteBatteryCausal B₀ E X) (T : ℕ) :
    batteryTrajectory B₀ E X T + ∑ t ∈ Finset.range T, X t =
      B₀ + ∑ t ∈ Finset.range T, E t := by
  induction T with
  | zero => simp
  | succ t ih =>
    have ht := (h t).1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, batteryTrajectory_succ, batteryStep_def]
    omega

/-- Cumulative energy causality bound over any finite horizon $T$:
$\sum_{t=0}^{T-1} X_t \le B_0 + \sum_{t=0}^{T-1} E_t$. -/
theorem sum_input_le_init_add_sum_energy {B₀ : ℕ} {E X : ℕ → ℕ}
    (h : IsInfiniteBatteryCausal B₀ E X) (T : ℕ) :
    ∑ t ∈ Finset.range T, X t ≤ B₀ + ∑ t ∈ Finset.range T, E t := by
  rw [← batteryTrajectory_add_sum_input h T]
  exact Nat.le_add_left _ _

end BatteryDynamics

/-! ### 3. Age of Information (AoI) Evolution and Inter-Update Distributions (Eqs. (2)–(4)) -/

section AgeOfInformation

/-- Instantaneous Age of Information $A(t) = t - u(t)$ at discrete time $t$ given latest update
timestamp $u(t)$. -/
def instAoI (u : ℕ → ℕ) (t : ℕ) : ℕ :=
  t - u t

/-- Definitional unfolding of `instAoI`. -/
lemma instAoI_def (u : ℕ → ℕ) (t : ℕ) : instAoI u t = t - u t := by rfl

/-- At an update slot ($u(t) = t$), the instantaneous AoI resets to $0$. -/
@[simp, grind =] theorem instAoI_at_update {u : ℕ → ℕ} {t : ℕ} (h : u t = t) :
    instAoI u t = 0 := by
  simp [instAoI_def, h]

/-- Peak Age of Information $V - 1$ attained immediately prior to the end of an inter-update cycle
of duration $V$. -/
def cyclePeakAoI (V : ℕ) : ℝ :=
  (V : ℝ) - 1

/-- Definitional unfolding of `cyclePeakAoI`. -/
lemma cyclePeakAoI_def (V : ℕ) : cyclePeakAoI V = (V : ℝ) - 1 := by rfl

/-- Cumulative Age of Information $\sum_{k=0}^{V-1} k$ accumulated over an inter-update cycle of
duration $V$ (starting from $A = 0$ at the update slot). -/
def cycleAoISum (V : ℕ) : ℝ :=
  ∑ k ∈ Finset.range V, (k : ℝ)

/-- Definitional unfolding of `cycleAoISum`. -/
lemma cycleAoISum_def (V : ℕ) : cycleAoISum V = ∑ k ∈ Finset.range V, (k : ℝ) := by rfl

/-- Closed-form quadratic evaluation of the cumulative AoI over a cycle of duration $V$:
$\sum_{k=0}^{V-1} k = \frac{V^2 - V}{2}$. -/
theorem cycleAoISum_eq (V : ℕ) : cycleAoISum V = ((V : ℝ) ^ 2 - (V : ℝ)) / 2 := by
  induction V with
  | zero => simp [cycleAoISum_def]
  | succ v ih =>
    rw [cycleAoISum_def, Finset.sum_range_succ, ← cycleAoISum_def, ih]
    push_cast
    ring

/-- Finite-horizon empirical average peak AoI offset identity across $n > 0$ inter-update cycles:
$\frac{1}{n} \sum_{i=1}^n (V_i - 1) = \frac{1}{n} \sum_{i=1}^n V_i - 1$. -/
theorem finset_avgPeakAoI_offset_eq {n : ℕ} (hn : 0 < n) (V : Fin n → ℕ) :
    (∑ i : Fin n, cyclePeakAoI (V i)) / (n : ℝ) =
      (∑ i : Fin n, (V i : ℝ)) / (n : ℝ) - 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [cyclePeakAoI_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [sub_div, div_self hn']

/-- Finite-horizon empirical time-average AoI offset identity across $n$ inter-update cycles of
nonzero total duration $\sum_{i=1}^n V_i \ne 0$:
$\frac{\sum_{i=1}^n \sum_{k=0}^{V_i - 1} k}{\sum_{i=1}^n V_i} =
\frac{\sum_{i=1}^n V_i^2}{2 \sum_{i=1}^n V_i} - \frac{1}{2}$. -/
theorem finset_avgAoI_offset_eq {n : ℕ} (V : Fin n → ℕ)
    (hsum : (∑ i : Fin n, (V i : ℝ)) ≠ 0) :
    (∑ i : Fin n, cycleAoISum (V i)) / (∑ i : Fin n, (V i : ℝ)) =
      (∑ i : Fin n, (V i : ℝ) ^ 2) / (2 * ∑ i : Fin n, (V i : ℝ)) - 1 / 2 := by
  simp_rw [cycleAoISum_eq, ← Finset.sum_div, Finset.sum_sub_distrib]
  field_simp

/-- Probability distribution of positive integer inter-update durations $V \in \mathbb{N}_{\ge 1}$
with finite first moment $\mathbb{E}[V]$, finite second moment $\mathbb{E}[V^2]$, and finite
Shannon entropy $H(V)$. -/
@[ext]
structure InterUpdatePMF where
  /-- Underlying probability mass function on $\mathbb{N}$. -/
  pmf : PMF ℕ
  /-- Inter-update durations are strictly positive ($p(0) = 0$). -/
  apply_zero : pmf 0 = 0
  /-- Summability of the first moment $\sum_{v} p(v) v$. -/
  summable_firstMoment : Summable (fun v : ℕ ↦ (pmf v).toReal * (v : ℝ))
  /-- Summability of the second moment $\sum_{v} p(v) v^2$. -/
  summable_secondMoment : Summable (fun v : ℕ ↦ (pmf v).toReal * (v : ℝ) ^ 2)
  /-- Summability of the Shannon entropy series $\sum_{v} -p(v) \log p(v)$. -/
  summable_entropy : Summable (fun v : ℕ ↦ Real.negMulLog (pmf v).toReal)

/-- The real-valued probability masses `(p v).toReal` of any `p : PMF ℕ` are summable. -/
theorem summable_toReal_pmf (p : PMF ℕ) : Summable (fun v : ℕ ↦ (p v).toReal) :=
  ENNReal.summable_toReal (by simp [p.tsum_coe])

/-- The real-valued probability masses `(p v).toReal` of any `p : PMF ℕ` sum to $1$. -/
theorem tsum_toReal_pmf (p : PMF ℕ) : (∑' v : ℕ, (p v).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun v ↦ p.apply_ne_top v), p.tsum_coe, ENNReal.toReal_one]

namespace InterUpdatePMF

/-- First moment (expected inter-update duration) $\mathbb{E}[V] = \sum_{v=1}^\infty p(v) v$. -/
def firstMoment (V : InterUpdatePMF) : ℝ :=
  ∑' v : ℕ, (V.pmf v).toReal * (v : ℝ)

/-- Definitional unfolding of `InterUpdatePMF.firstMoment`. -/
lemma firstMoment_def (V : InterUpdatePMF) :
    V.firstMoment = ∑' v : ℕ, (V.pmf v).toReal * (v : ℝ) := by rfl

/-- Second moment $\mathbb{E}[V^2] = \sum_{v=1}^\infty p(v) v^2$. -/
def secondMoment (V : InterUpdatePMF) : ℝ :=
  ∑' v : ℕ, (V.pmf v).toReal * (v : ℝ) ^ 2

/-- Definitional unfolding of `InterUpdatePMF.secondMoment`. -/
lemma secondMoment_def (V : InterUpdatePMF) :
    V.secondMoment = ∑' v : ℕ, (V.pmf v).toReal * (v : ℝ) ^ 2 := by rfl

/-- Stationary single-letter average peak AoI $A_p = \mathbb{E}[V]$ (with the $-1$ offset
omitted). -/
def peakAoI (V : InterUpdatePMF) : ℝ :=
  V.firstMoment

/-- Definitional unfolding of `InterUpdatePMF.peakAoI`. -/
lemma peakAoI_def (V : InterUpdatePMF) : V.peakAoI = V.firstMoment := by rfl

/-- Offset stationary single-letter average peak AoI $A_p - 1 = \mathbb{E}[V] - 1$. -/
def peakAoIOffset (V : InterUpdatePMF) : ℝ :=
  V.firstMoment - 1

/-- Definitional unfolding of `InterUpdatePMF.peakAoIOffset`. -/
lemma peakAoIOffset_def (V : InterUpdatePMF) : V.peakAoIOffset = V.firstMoment - 1 := by rfl

/-- Stationary single-letter average AoI $A_a = \frac{\mathbb{E}[V^2]}{2 \mathbb{E}[V]}$ (with the
$-1/2$ offset omitted). -/
def avgAoI (V : InterUpdatePMF) : ℝ :=
  V.secondMoment / (2 * V.firstMoment)

/-- Definitional unfolding of `InterUpdatePMF.avgAoI`. -/
lemma avgAoI_def (V : InterUpdatePMF) :
    V.avgAoI = V.secondMoment / (2 * V.firstMoment) := by rfl

/-- Offset stationary single-letter average AoI
$A_a - \frac{1}{2} = \frac{\mathbb{E}[V^2]}{2 \mathbb{E}[V]} - \frac{1}{2}$. -/
def avgAoIOffset (V : InterUpdatePMF) : ℝ :=
  V.secondMoment / (2 * V.firstMoment) - 1 / 2

/-- Definitional unfolding of `InterUpdatePMF.avgAoIOffset`. -/
lemma avgAoIOffset_def (V : InterUpdatePMF) :
    V.avgAoIOffset = V.secondMoment / (2 * V.firstMoment) - 1 / 2 := by rfl

/-- Discrete Shannon entropy $H(V) = \frac{1}{\log 2} \sum_{v=1}^\infty -p(v) \log p(v)$ of the
inter-update distribution in bits. -/
def entropyBits (V : InterUpdatePMF) : ℝ :=
  (∑' v : ℕ, Real.negMulLog (V.pmf v).toReal) / Real.log 2

/-- Definitional unfolding of `InterUpdatePMF.entropyBits`. -/
lemma entropyBits_def (V : InterUpdatePMF) :
    V.entropyBits = (∑' v : ℕ, Real.negMulLog (V.pmf v).toReal) / Real.log 2 := by rfl

/-- Timing channel information rate $R = \frac{H(V)}{\mathbb{E}[V]}$ in bits per channel use. -/
def timingRate (V : InterUpdatePMF) : ℝ :=
  V.entropyBits / V.firstMoment

/-- Definitional unfolding of `InterUpdatePMF.timingRate`. -/
lemma timingRate_def (V : InterUpdatePMF) :
    V.timingRate = V.entropyBits / V.firstMoment := by rfl

/-- The real probability mass at $v = 0$ vanishes. -/
@[simp, grind =] theorem toReal_apply_zero (V : InterUpdatePMF) :
    (V.pmf 0).toReal = 0 := by
  simp [V.apply_zero]

/-- Since $p(0) = 0$ and $v \ge 1$ for $v \ne 0$, every term satisfies $p(v) \le p(v) v$. -/
theorem toReal_le_mul_self (V : InterUpdatePMF) (v : ℕ) :
    (V.pmf v).toReal ≤ (V.pmf v).toReal * (v : ℝ) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [V.toReal_apply_zero]
  · have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv
    exact le_mul_of_one_le_right ENNReal.toReal_nonneg hv1

/-- Expected inter-update duration is at least $1$: $1 \le \mathbb{E}[V]$. -/
theorem one_le_firstMoment (V : InterUpdatePMF) : 1 ≤ V.firstMoment := by
  rw [firstMoment_def, ← tsum_toReal_pmf V.pmf]
  exact (summable_toReal_pmf V.pmf).tsum_le_tsum V.toReal_le_mul_self V.summable_firstMoment

/-- Expected inter-update duration is strictly positive: $0 < \mathbb{E}[V]$. -/
theorem firstMoment_pos (V : InterUpdatePMF) : 0 < V.firstMoment :=
  zero_lt_one.trans_le V.one_le_firstMoment

/-- Single-letter peak AoI is at least $1$: $1 \le A_p$. -/
theorem one_le_peakAoI (V : InterUpdatePMF) : 1 ≤ V.peakAoI :=
  V.one_le_firstMoment

/-- For integer durations $V \in \mathbb{N}$, $\mathbb{E}[V] \le \mathbb{E}[V^2]$. -/
theorem firstMoment_le_secondMoment (V : InterUpdatePMF) :
    V.firstMoment ≤ V.secondMoment := by
  refine V.summable_firstMoment.tsum_le_tsum (fun v ↦ ?_) V.summable_secondMoment
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hv : v ≤ v ^ 2 := Nat.le_self_pow two_ne_zero v
  exact_mod_cast hv

/-- The second moment $\mathbb{E}[V^2]$ is strictly positive. -/
theorem secondMoment_pos (V : InterUpdatePMF) : 0 < V.secondMoment :=
  V.firstMoment_pos.trans_le V.firstMoment_le_secondMoment

/-- Single-letter average AoI is at least $1 / 2$: $\frac{1}{2} \le A_a$. -/
theorem half_le_avgAoI (V : InterUpdatePMF) : 1 / 2 ≤ V.avgAoI := by
  rw [avgAoI_def, div_le_div_iff₀ zero_lt_two (mul_pos zero_lt_two V.firstMoment_pos)]
  linarith [V.firstMoment_le_secondMoment]

/-- Single-letter average AoI is strictly positive: $0 < A_a$. -/
theorem avgAoI_pos (V : InterUpdatePMF) : 0 < V.avgAoI :=
  (by positivity : (0 : ℝ) < 1 / 2).trans_le V.half_le_avgAoI

/-- Linearized second-moment characterization of the average AoI constraint $A_a \le c_a$:
$\frac{\mathbb{E}[V^2]}{2 \mathbb{E}[V]} \le c_a \iff \mathbb{E}[V^2] \le 2 c_a \mathbb{E}[V]$. -/
theorem avgAoI_le_iff (V : InterUpdatePMF) (c_a : ℝ) :
    V.avgAoI ≤ c_a ↔ V.secondMoment ≤ 2 * c_a * V.firstMoment := by
  rw [avgAoI_def, div_le_iff₀ (mul_pos zero_lt_two V.firstMoment_pos)]
  constructor <;> intro h <;> linarith

/-- The Shannon entropy $H(V)$ in bits of any inter-update distribution is nonnegative. -/
theorem entropyBits_nonneg (V : InterUpdatePMF) : 0 ≤ V.entropyBits := by
  rw [entropyBits_def]
  refine div_nonneg (tsum_nonneg fun v ↦ ?_) (Real.log_nonneg one_le_two)
  exact Real.negMulLog_nonneg ENNReal.toReal_nonneg
    (ENNReal.toReal_mono ENNReal.one_ne_top (V.pmf.coe_le_one v))

/-- The timing channel information rate $R = H(V) / \mathbb{E}[V]$ is nonnegative. -/
theorem timingRate_nonneg (V : InterUpdatePMF) : 0 ≤ V.timingRate :=
  div_nonneg V.entropyBits_nonneg V.firstMoment_pos.le

end InterUpdatePMF

/-- Deterministic periodic inter-update distribution supported at a constant period $k \ge 1$. -/
def pureInterUpdatePMF (k : ℕ) (hk : 1 ≤ k) : InterUpdatePMF where
  pmf := PMF.pure k
  apply_zero := by simp [PMF.pure_apply, show (0 : ℕ) ≠ k by omega]
  summable_firstMoment := summable_of_ne_finset_zero (s := {k}) fun v hv ↦ by
    simp only [Finset.mem_singleton] at hv
    simp [PMF.pure_apply, hv]
  summable_secondMoment := summable_of_ne_finset_zero (s := {k}) fun v hv ↦ by
    simp only [Finset.mem_singleton] at hv
    simp [PMF.pure_apply, hv]
  summable_entropy := summable_of_ne_finset_zero (s := {k}) fun v hv ↦ by
    simp only [Finset.mem_singleton] at hv
    simp [PMF.pure_apply, hv]

/-- Underlying `PMF ℕ` of `pureInterUpdatePMF`. -/
@[simp, grind =] lemma pureInterUpdatePMF_pmf (k : ℕ) (hk : 1 ≤ k) :
    (pureInterUpdatePMF k hk).pmf = PMF.pure k := by rfl

/-- First moment of a deterministic point-mass inter-update distribution `pureInterUpdatePMF`. -/
@[simp, grind =] theorem firstMoment_pureInterUpdatePMF (k : ℕ) (hk : 1 ≤ k) :
    (pureInterUpdatePMF k hk).firstMoment = (k : ℝ) := by
  rw [InterUpdatePMF.firstMoment_def, pureInterUpdatePMF_pmf,
    tsum_eq_single k (fun v hv ↦ by simp [PMF.pure_apply, hv])]
  simp

/-- Second moment of a deterministic point-mass inter-update distribution `pureInterUpdatePMF`. -/
@[simp, grind =] theorem secondMoment_pureInterUpdatePMF (k : ℕ) (hk : 1 ≤ k) :
    (pureInterUpdatePMF k hk).secondMoment = (k : ℝ) ^ 2 := by
  rw [InterUpdatePMF.secondMoment_def, pureInterUpdatePMF_pmf,
    tsum_eq_single k (fun v hv ↦ by simp [PMF.pure_apply, hv])]
  simp

/-- Stationary peak AoI of `pureInterUpdatePMF k hk` equals $k$. -/
@[simp, grind =] theorem peakAoI_pureInterUpdatePMF (k : ℕ) (hk : 1 ≤ k) :
    (pureInterUpdatePMF k hk).peakAoI = (k : ℝ) := by
  simp [InterUpdatePMF.peakAoI_def]

/-- Stationary average AoI of `pureInterUpdatePMF k hk` equals $k / 2$. -/
@[simp, grind =] theorem avgAoI_pureInterUpdatePMF (k : ℕ) (hk : 1 ≤ k) :
    (pureInterUpdatePMF k hk).avgAoI = (k : ℝ) / 2 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [InterUpdatePMF.avgAoI_def, secondMoment_pureInterUpdatePMF,
    firstMoment_pureInterUpdatePMF, sq, mul_comm 2 (k : ℝ), mul_div_mul_left (k : ℝ) 2 hk0]

/-- Shannon entropy in bits of `pureInterUpdatePMF k hk` vanishes. -/
@[simp, grind =] theorem entropyBits_pureInterUpdatePMF (k : ℕ) (hk : 1 ≤ k) :
    (pureInterUpdatePMF k hk).entropyBits = 0 := by
  rw [InterUpdatePMF.entropyBits_def, pureInterUpdatePMF_pmf,
    tsum_eq_single k (fun v hv ↦ by simp [PMF.pure_apply, hv])]
  simp

/-- Timing channel rate of `pureInterUpdatePMF k hk` vanishes. -/
@[simp, grind =] theorem timingRate_pureInterUpdatePMF (k : ℕ) (hk : 1 ≤ k) :
    (pureInterUpdatePMF k hk).timingRate = 0 := by
  simp [InterUpdatePMF.timingRate_def]

private lemma toReal_mix_apply {X : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF X) (x : X) :
    (p.mix hab q x).toReal = (a : ℝ) * (p x).toReal + (b : ℝ) * (q x).toReal := by
  rw [PMF.mix_apply, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (p.apply_ne_top x))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

private lemma negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x + y) ≤ Real.negMulLog x + Real.negMulLog y := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp
  · rcases hy.eq_or_lt with rfl | hy'
    · simp
    · simp only [Real.negMulLog]
      have hlogx : Real.log x ≤ Real.log (x + y) := Real.log_le_log hx' (by linarith)
      have hlogy : Real.log y ≤ Real.log (x + y) := Real.log_le_log hy' (by linarith)
      nlinarith

/-- Convex mixture $a V_1 + b V_2$ of two inter-update distributions for
$a, b \in \mathbb{R}_{\ge 0}$ with $a + b = 1$. -/
def mixInterUpdatePMF {a b : ℝ≥0} (hab : a + b = 1) (V₁ V₂ : InterUpdatePMF) :
    InterUpdatePMF where
  pmf := V₁.pmf.mix hab V₂.pmf
  apply_zero := by simp [V₁.apply_zero, V₂.apply_zero]
  summable_firstMoment := by
    have hfun : (fun v : ℕ ↦ ((V₁.pmf.mix hab V₂.pmf) v).toReal * (v : ℝ)) =
        fun v : ℕ ↦ (a : ℝ) * ((V₁.pmf v).toReal * (v : ℝ)) +
          (b : ℝ) * ((V₂.pmf v).toReal * (v : ℝ)) := by
      ext v; rw [toReal_mix_apply]; ring
    rw [hfun]
    exact (V₁.summable_firstMoment.mul_left (a : ℝ)).add
      (V₂.summable_firstMoment.mul_left (b : ℝ))
  summable_secondMoment := by
    have hfun : (fun v : ℕ ↦ ((V₁.pmf.mix hab V₂.pmf) v).toReal * (v : ℝ) ^ 2) =
        fun v : ℕ ↦ (a : ℝ) * ((V₁.pmf v).toReal * (v : ℝ) ^ 2) +
          (b : ℝ) * ((V₂.pmf v).toReal * (v : ℝ) ^ 2) := by
      ext v; rw [toReal_mix_apply]; ring
    rw [hfun]
    exact (V₁.summable_secondMoment.mul_left (a : ℝ)).add
      (V₂.summable_secondMoment.mul_left (b : ℝ))
  summable_entropy := by
    have hdom : Summable (fun v : ℕ ↦
        ((V₁.pmf v).toReal * Real.negMulLog (a : ℝ) +
          (a : ℝ) * Real.negMulLog (V₁.pmf v).toReal) +
        ((V₂.pmf v).toReal * Real.negMulLog (b : ℝ) +
          (b : ℝ) * Real.negMulLog (V₂.pmf v).toReal)) :=
      (((summable_toReal_pmf V₁.pmf).mul_right _).add (V₁.summable_entropy.mul_left _)).add
        (((summable_toReal_pmf V₂.pmf).mul_right _).add (V₂.summable_entropy.mul_left _))
    refine Summable.of_nonneg_of_le (fun v ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top ((V₁.pmf.mix hab V₂.pmf).coe_le_one v)))
      (fun v ↦ ?_) hdom
    rw [toReal_mix_apply, ← Real.negMulLog_mul, ← Real.negMulLog_mul]
    exact negMulLog_add_le (mul_nonneg (NNReal.coe_nonneg a) ENNReal.toReal_nonneg)
      (mul_nonneg (NNReal.coe_nonneg b) ENNReal.toReal_nonneg)

/-- Underlying `PMF ℕ` of `mixInterUpdatePMF`. -/
@[simp, grind =] lemma mixInterUpdatePMF_pmf {a b : ℝ≥0} (hab : a + b = 1)
    (V₁ V₂ : InterUpdatePMF) :
    (mixInterUpdatePMF hab V₁ V₂).pmf = V₁.pmf.mix hab V₂.pmf := by rfl

/-- Linearity of the first moment under convex mixtures of inter-update distributions. -/
@[simp, grind =] theorem firstMoment_mixInterUpdatePMF {a b : ℝ≥0} (hab : a + b = 1)
    (V₁ V₂ : InterUpdatePMF) :
    (mixInterUpdatePMF hab V₁ V₂).firstMoment =
      (a : ℝ) * V₁.firstMoment + (b : ℝ) * V₂.firstMoment := by
  rw [InterUpdatePMF.firstMoment_def, mixInterUpdatePMF_pmf]
  have hfun : (fun v : ℕ ↦ ((V₁.pmf.mix hab V₂.pmf) v).toReal * (v : ℝ)) =
      fun v : ℕ ↦ (a : ℝ) * ((V₁.pmf v).toReal * (v : ℝ)) +
        (b : ℝ) * ((V₂.pmf v).toReal * (v : ℝ)) := by
    ext v; rw [toReal_mix_apply]; ring
  rw [hfun, (V₁.summable_firstMoment.mul_left (a : ℝ)).tsum_add
    (V₂.summable_firstMoment.mul_left (b : ℝ)), tsum_mul_left, tsum_mul_left,
    InterUpdatePMF.firstMoment_def, InterUpdatePMF.firstMoment_def]

/-- Linearity of the second moment under convex mixtures of inter-update distributions. -/
@[simp, grind =] theorem secondMoment_mixInterUpdatePMF {a b : ℝ≥0} (hab : a + b = 1)
    (V₁ V₂ : InterUpdatePMF) :
    (mixInterUpdatePMF hab V₁ V₂).secondMoment =
      (a : ℝ) * V₁.secondMoment + (b : ℝ) * V₂.secondMoment := by
  rw [InterUpdatePMF.secondMoment_def, mixInterUpdatePMF_pmf]
  have hfun : (fun v : ℕ ↦ ((V₁.pmf.mix hab V₂.pmf) v).toReal * (v : ℝ) ^ 2) =
      fun v : ℕ ↦ (a : ℝ) * ((V₁.pmf v).toReal * (v : ℝ) ^ 2) +
        (b : ℝ) * ((V₂.pmf v).toReal * (v : ℝ) ^ 2) := by
    ext v; rw [toReal_mix_apply]; ring
  rw [hfun, (V₁.summable_secondMoment.mul_left (a : ℝ)).tsum_add
    (V₂.summable_secondMoment.mul_left (b : ℝ)), tsum_mul_left, tsum_mul_left,
    InterUpdatePMF.secondMoment_def, InterUpdatePMF.secondMoment_def]

/-- Linearity of stationary peak AoI under convex mixtures of inter-update distributions. -/
@[simp, grind =] theorem peakAoI_mixInterUpdatePMF {a b : ℝ≥0} (hab : a + b = 1)
    (V₁ V₂ : InterUpdatePMF) :
    (mixInterUpdatePMF hab V₁ V₂).peakAoI =
      (a : ℝ) * V₁.peakAoI + (b : ℝ) * V₂.peakAoI := by
  simp [InterUpdatePMF.peakAoI_def]

/-- Concavity of Shannon entropy $H(V)$ in bits under convex mixtures of inter-update
distributions. -/
theorem add_mul_entropyBits_le_mixInterUpdatePMF {a b : ℝ≥0} (hab : a + b = 1)
    (V₁ V₂ : InterUpdatePMF) :
    (a : ℝ) * V₁.entropyBits + (b : ℝ) * V₂.entropyBits ≤
      (mixInterUpdatePMF hab V₁ V₂).entropyBits := by
  rw [InterUpdatePMF.entropyBits_def, InterUpdatePMF.entropyBits_def,
    InterUpdatePMF.entropyBits_def, mixInterUpdatePMF_pmf, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (V₁.summable_entropy.mul_left (a : ℝ)).tsum_add (V₂.summable_entropy.mul_left (b : ℝ))]
  refine ((V₁.summable_entropy.mul_left (a : ℝ)).add
    (V₂.summable_entropy.mul_left (b : ℝ))).tsum_le_tsum (fun v ↦ ?_)
    (mixInterUpdatePMF hab V₁ V₂).summable_entropy
  rw [toReal_mix_apply]
  exact Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr ENNReal.toReal_nonneg)
    (Set.mem_Ici.mpr ENNReal.toReal_nonneg) (NNReal.coe_nonneg a) (NNReal.coe_nonneg b)
    (by exact_mod_cast hab)

end AgeOfInformation

/-! ### 4. Energy State Uncertainty (ESU) Reduction and Causal-State Bridges (Eqs. (5)–(7)) -/

section ESUReductionAndCausalState

/-- Multi-letter energy state uncertainty (ESU) reduction
$\Delta = \frac{1}{n} I(E^n; Y^n) = \frac{1}{n}(H(E^n) - H(E^n \mid Y^n))$ in bits per channel use
over block length $n$ for a joint block distribution `pEY : PMF ((Fin n → Bool) × (Fin n → Bool))`.
-/
def blockESUReduction {n : ℕ} (pEY : PMF ((Fin n → Bool) × (Fin n → Bool))) : ℝ :=
  InformationTheory.condMutualInfoRVBits pEY Prod.fst Prod.snd (fun _ ↦ ()) / (n : ℝ)

/-- Definitional unfolding of `blockESUReduction`. -/
lemma blockESUReduction_def {n : ℕ} (pEY : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    blockESUReduction pEY =
      InformationTheory.condMutualInfoRVBits pEY Prod.fst Prod.snd (fun _ ↦ ()) /
        (n : ℝ) := by rfl

/-- Conditional-entropy difference representation of multi-letter ESU reduction (Eq. (5)):
$\Delta = \frac{1}{n}(H(E^n) - H(E^n \mid Y^n))$. -/
theorem blockESUReduction_eq_condEntropySub {n : ℕ}
    (pEY : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    blockESUReduction pEY =
      (InformationTheory.entropyRVBits pEY Prod.fst -
        InformationTheory.condEntropyRVBits pEY Prod.fst Prod.snd) / (n : ℝ) := by
  rw [blockESUReduction_def, InformationTheory.condMutualInfoRVBits_eq_cond_sub,
    InformationTheory.condEntropyRVBits_of_subsingleton_right,
    InformationTheory.condEntropyRVBits_equiv_right pEY (Equiv.prodPUnit (Fin n → Bool))
      Prod.fst (fun z ↦ (z.2, ())) Prod.snd (fun _ ↦ rfl)]

/-- Mutual-information expansion of multi-letter ESU reduction (Eq. (5)):
$\Delta = \frac{1}{n}(H(E^n) + H(Y^n) - H(E^n, Y^n))$. -/
theorem blockESUReduction_eq_mutualInfo {n : ℕ}
    (pEY : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    blockESUReduction pEY =
      (InformationTheory.entropyRVBits pEY Prod.fst +
        InformationTheory.entropyRVBits pEY Prod.snd -
        InformationTheory.entropyRVBits pEY id) / (n : ℝ) := by
  rw [blockESUReduction_def, InformationTheory.condMutualInfoRVBits_of_subsingleton_cond]
  rfl

/-- Equivalent `pmfEntropyBase 2` expansion of multi-letter ESU reduction:
$\Delta = \frac{1}{n}(H_2(E^n) + H_2(Y^n) - H_2(E^n, Y^n))$. -/
theorem blockESUReduction_eq_pmfEntropyBase {n : ℕ}
    (pEY : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    blockESUReduction pEY =
      (InformationTheory.pmfEntropyBase 2 (pEY.map Prod.fst) +
        InformationTheory.pmfEntropyBase 2 (pEY.map Prod.snd) -
        InformationTheory.pmfEntropyBase 2 pEY) / (n : ℝ) := by
  rw [blockESUReduction_eq_mutualInfo, entropyRVBits_eq_pmfEntropyBase_map,
    entropyRVBits_eq_pmfEntropyBase_map, entropyRVBits_eq_pmfEntropyBase_map, PMF.map_id]

/-- Multi-letter ESU reduction is nonnegative: $0 \le \Delta$. -/
theorem blockESUReduction_nonneg {n : ℕ}
    (pEY : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    0 ≤ blockESUReduction pEY := by
  rw [blockESUReduction_def]
  exact div_nonneg (InformationTheory.condMutualInfoRVBits_nonneg _ _ _ _) (Nat.cast_nonneg n)

/-- Multi-letter ESU reduction is bounded above by the normalized state entropy:
$\Delta \le \frac{1}{n} H(E^n)$. -/
theorem blockESUReduction_le_stateEntropy {n : ℕ}
    (pEY : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    blockESUReduction pEY ≤ InformationTheory.entropyRVBits pEY Prod.fst / (n : ℝ) := by
  rw [blockESUReduction_eq_condEntropySub]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  linarith [InformationTheory.condEntropyRVBits_nonneg pEY Prod.fst Prod.snd]

/-- Equivalent `pmfEntropyBase 2` upper bound on multi-letter ESU reduction:
$\Delta \le \frac{1}{n} H_2(p_{E^n})$. -/
theorem blockESUReduction_le_pmfEntropyBase {n : ℕ}
    (pEY : PMF ((Fin n → Bool) × (Fin n → Bool))) :
    blockESUReduction pEY ≤ InformationTheory.pmfEntropyBase 2 (pEY.map Prod.fst) / (n : ℝ) := by
  rw [← entropyRVBits_eq_pmfEntropyBase_map]
  exact blockESUReduction_le_stateEntropy pEY

/-- Identification between `InformationTheory.CausalStateBlockCode.blockESUReduction` on binary
states and outputs (`S = Bool`, `Y = Bool`) and
`blockESUReduction (C.blockStateOutputPMF pS pY hM)`. -/
theorem blockESUReduction_causalStateBlockCode_eq {X : Type*} {n M K : ℕ}
    (pS : PMF Bool) (pY : X → Bool → PMF Bool) (hM : 0 < M)
    (C : InformationTheory.CausalStateBlockCode Bool X Bool n M K) :
    C.blockESUReduction pS pY hM = blockESUReduction (C.blockStateOutputPMF pS pY hM) := by
  rw [InformationTheory.CausalStateBlockCode.blockESUReduction_def, blockESUReduction_def]

/-- For any causal-state block code on finite alphabets `(S, Y)`, the normalized ESU reduction
never exceeds the single-letter state entropy $H_2(p_S)$. -/
theorem blockESUReduction_causalStateBlockCode_le_stateEntropy {S X Y : Type*}
    [Fintype S] [Fintype Y] {n M K : ℕ} (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : InformationTheory.CausalStateBlockCode S X Y n M K) :
    C.blockESUReduction pS pY hM ≤ InformationTheory.pmfEntropyBase 2 pS := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [InformationTheory.CausalStateBlockCode.blockESUReduction_def, CharP.cast_eq_zero,
      div_zero]
    exact InformationTheory.pmfEntropyBase_nonneg 2 pS
  · have hmap : (C.blockStateOutputPMF pS pY hM).map Prod.fst = PMF.pi (fun _ : Fin n ↦ pS) := by
      rw [InformationTheory.CausalStateBlockCode.blockStateOutputPMF_def, PMF.map_comp]
      exact InformationTheory.CausalStateBlockCode.map_state_blockFullPMF pS pY hM C
    have hmi_le :
        InformationTheory.condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM)
          Prod.fst Prod.snd (fun _ ↦ ()) ≤
        InformationTheory.entropyRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst := by
      rw [InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condEntropyRVBits_of_subsingleton_right]
      linarith [InformationTheory.condEntropyRVBits_nonneg (C.blockStateOutputPMF pS pY hM)
        Prod.fst (fun z ↦ (z.2, ()))]
    have hent :
        InformationTheory.entropyRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst =
          (n : ℝ) * InformationTheory.pmfEntropyBase 2 pS := by
      rw [entropyRVBits_eq_pmfEntropyBase_map, hmap, InformationTheory.pmfEntropyBase_pi_const]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [InformationTheory.CausalStateBlockCode.blockESUReduction_def]
    calc
      InformationTheory.condMutualInfoRVBits (C.blockStateOutputPMF pS pY hM)
          Prod.fst Prod.snd (fun _ ↦ ()) / (n : ℝ)
        ≤ InformationTheory.entropyRVBits (C.blockStateOutputPMF pS pY hM) Prod.fst / (n : ℝ) :=
          div_le_div_of_nonneg_right hmi_le hn_pos.le
      _ = ((n : ℝ) * InformationTheory.pmfEntropyBase 2 pS) / (n : ℝ) := by rw [hent]
      _ = InformationTheory.pmfEntropyBase 2 pS := mul_div_cancel_left₀ _ hn_pos.ne'

/-- For i.i.d. $\mathrm{Bernoulli}(q)$ energy arrivals (`InformationTheory.bernoulliPMF q`,
$q \in [0, 1]$), the normalized ESU reduction of any causal-state block code satisfies
$\Delta \le H_b(q) = \mathrm{realBinaryEntropyBits}\; q$. -/
theorem blockESUReduction_causalStateBlockCode_le_realBinaryEntropyBits {X Y : Type*} [Fintype Y]
    {n M K : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (pY : X → Bool → PMF Y) (hM : 0 < M)
    (C : InformationTheory.CausalStateBlockCode Bool X Y n M K) :
    C.blockESUReduction (InformationTheory.bernoulliPMF q) pY hM ≤
      InformationTheory.realBinaryEntropyBits q := by
  calc
    C.blockESUReduction (InformationTheory.bernoulliPMF q) pY hM
      ≤ InformationTheory.pmfEntropyBase 2 (InformationTheory.bernoulliPMF q) :=
        blockESUReduction_causalStateBlockCode_le_stateEntropy _ pY hM C
    _ = InformationTheory.realBinaryEntropyBits q := pmfEntropyBase_two_bernoulliPMF hq0 hq1

/-- Under i.i.d. $\mathrm{Bernoulli}(q)$ state arrivals ($q \in [0, 1]$), conditional state mutual
information satisfies $I_2(S; Y \mid U) \le H_b(q)$. -/
theorem causalCondStateMutualInfoBits_bernoulliPMF_le {U X Y : Type*} [Fintype U] [Fintype Y]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pU : PMF U) (pX : U → Bool → PMF X)
    (pY : X → Bool → PMF Y) :
    InformationTheory.causalCondStateMutualInfoBits (InformationTheory.bernoulliPMF q)
        pU pX pY ≤
      InformationTheory.realBinaryEntropyBits q := by
  rw [← entropyRVBits_bernoulliPMF hq0 hq1]
  exact InformationTheory.causalCondStateMutualInfoBits_le_stateEntropy _ pU pX pY

/-- Specialization of `InformationTheory.InCausalAmpRegion` (Eq. (6)) to i.i.d.
$\mathrm{Bernoulli}(q)$ state arrivals ($q \in [0, 1]$), rewriting $H_2(S)$ as
`InformationTheory.realBinaryEntropyBits q`. -/
theorem inCausalAmpRegion_bernoulliPMF_iff {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pU : PMF U) (pX : U → Bool → PMF X)
    (pY : X → Bool → PMF Y) (R Δ_a : ℝ) :
    InformationTheory.InCausalAmpRegion (InformationTheory.bernoulliPMF q) pU pX pY R Δ_a ↔
      0 ≤ R ∧ 0 ≤ Δ_a ∧
        R ≤ InformationTheory.causalMessageMutualInfoBits
          (InformationTheory.bernoulliPMF q) pU pX pY ∧
        Δ_a ≤ InformationTheory.realBinaryEntropyBits q ∧
        R + Δ_a ≤ InformationTheory.causalJointInputStateMutualInfoBits
          (InformationTheory.bernoulliPMF q) pU pX pY := by
  rw [InformationTheory.inCausalAmpRegion_iff, entropyRVBits_bernoulliPMF hq0 hq1]

/-- For a deterministic causal encoder `IsDetCausalEncoder pX`, `InCausalAmpRegion` expresses the
sum-rate bound directly via $I_2(U; Y) + I_2(S; Y \mid U)$. -/
theorem inCausalAmpRegion_of_isDetCausalEncoder_iff {S U X Y : Type*}
    [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y)
    (hdet : InformationTheory.IsDetCausalEncoder pX) (R Δ_a : ℝ) :
    InformationTheory.InCausalAmpRegion pS pU pX pY R Δ_a ↔
      0 ≤ R ∧ 0 ≤ Δ_a ∧
        R ≤ InformationTheory.causalMessageMutualInfoBits pS pU pX pY ∧
        Δ_a ≤ InformationTheory.entropyRVBits pS id ∧
        R + Δ_a ≤ InformationTheory.causalMessageMutualInfoBits pS pU pX pY +
          InformationTheory.causalCondStateMutualInfoBits pS pU pX pY := by
  rw [InformationTheory.inCausalAmpRegion_iff,
    InformationTheory.causalJointInputStateMutualInfoBits_eq_add_of_isDetCausalEncoder
      pS pU pX pY hdet]

/-- Any pair `(R, Δ_m)` in `InformationTheory.InCausalMaskRegion` (Eq. (7)) has nonnegative
masking leakage `0 ≤ Δ_m`. -/
theorem inCausalMaskRegion_nonneg_of_mem {S U X Y : Type*} [Fintype S] [Fintype U] [Fintype Y]
    {pS : PMF S} {pU : PMF U} {pX : U → S → PMF X} {pY : X → S → PMF Y} {R Δ_m : ℝ}
    (h : InformationTheory.InCausalMaskRegion pS pU pX pY R Δ_m) :
    0 ≤ Δ_m := by
  rw [InformationTheory.inCausalMaskRegion_iff] at h
  exact (InformationTheory.causalCondStateMutualInfoBits_nonneg pS pU pX pY).trans h.2.2

end ESUReductionAndCausalState

end Papers.arxiv_2202_11682

end
