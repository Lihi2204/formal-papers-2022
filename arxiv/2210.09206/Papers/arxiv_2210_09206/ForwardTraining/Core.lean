module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Forward Training Algorithm Core Definitions and ERM Selection

Formalization of the series constant $c$, stage sample sizes $n_t$, policy rollouts, policy class
assumption  (Section 2.1, `main.tex:120–122`), empirical imitation loss,
canonical ERM selection, and the `IsForwardERM` predicate (`\ref{forward}`, ,
, Section 2, `main.tex:98–112`) from `arXiv:2210.09206v1`.

## Main declarations

- `Papers.arxiv_2210_09206.summable_inv_mul_log_sq`, `forwardSeriesConst`,
  `forwardSeriesConst_def`, `forwardSeriesConst_pos`, `sum_inv_mul_log_sq_le_forwardSeriesConst`,
  `forwardSampleSize`, `forwardSampleSize_def`, `forwardSampleSize_zero`, `le_forwardSampleSize`,
  `forwardSampleSize_ge_bound`.
- `Papers.arxiv_2210_09206.policyRollout`, `policyRollout_def`, `policyRollout_zero`,
  `policyRollout_succ`, `policyRollout_congr`, `stageRollout`, `stageRollout_zero`,
  `stageRollout_succ`, `stageRollout_eq_policyRollout`, `extendPolicy`, `extendPolicy_def`,
  `extendPolicy_of_lt`, `forwardTrainMeasure`, `forwardTrainMeasure_def`.
- `Papers.arxiv_2210_09206.IsPolicyClass`, `isPolicyClass_iff`, `norm_le_of_isPolicyClass`,
  `empiricalImitationLoss`, `empiricalImitationLoss_def`, `empiricalImitationLoss_apply`,
  `empiricalImitationLoss_nonneg`, `empiricalImitationLoss_self`,
  `empiricalImitationLoss_eq_zero_iff`, `measurable_empiricalImitationLoss`.
- `Papers.arxiv_2210_09206.ermSelectList`, `ermSelectList_mem`,
  `empiricalImitationLoss_ermSelectList_le`, `ermSelectList_eq_zero_of_mem`,
  `measurable_ermSelectList_eval`, `forwardPolicyPrefix`, `forwardPolicy`, `forwardPolicy_apply`,
  `IsForwardERM`, `isForwardERM_iff`, `isForwardERM_forwardPolicy`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Section 2 (`\ref{forward}`, , , `main.tex:98–112`):
  `forwardSeriesConst`, `forwardSampleSize`, `policyRollout`, `stageRollout`,
  `forwardTrainMeasure`, `empiricalImitationLoss`, `forwardPolicy`, `IsForwardERM`.
- Section 2.1 (, `main.tex:120–122`): `IsPolicyClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Series constant $c = \sum_{t=1}^\infty \frac{1}{t \ln^2(t+1)}$ and stage sample sizes -/

section SeriesAndSampleSizes

private noncomputable def invMulLogSqTerm (t : ℕ) : ℝ :=
  if t = 0 then 0 else 1 / ((t : ℝ) * (Real.log ((t : ℝ) + 1)) ^ 2)

private lemma invMulLogSqTerm_nonneg (t : ℕ) : 0 ≤ invMulLogSqTerm t := by
  dsimp [invMulLogSqTerm]; split_ifs <;> positivity

private lemma invMulLogSqTerm_antitone {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    invMulLogSqTerm n ≤ invMulLogSqTerm m := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hm hmn)
  simp only [invMulLogSqTerm, hm0, hn0, ↓reduceIte]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmnr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hlogm : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
  have hlog_le : Real.log ((m : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- Summability of $\sum_{t=1}^{\infty} \frac{1}{t \ln^2(t+1)}$. -/
theorem summable_inv_mul_log_sq :
    Summable (fun t : ℕ ↦
      if t = 0 then (0 : ℝ) else 1 / ((t : ℝ) * (Real.log ((t : ℝ) + 1)) ^ 2)) := by
  change Summable invMulLogSqTerm
  rw [← summable_condensed_iff_of_nonneg invMulLogSqTerm_nonneg (fun _ _ hm hmn ↦
    invMulLogSqTerm_antitone hm hmn), ← summable_nat_add_iff 1]
  have hbase : Summable (fun k : ℕ ↦ (1 / (Real.log 2) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (invMulLogSqTerm_nonneg _))
    (fun k ↦ ?_) hbase
  have h2k_ne : (2 : ℕ) ^ (k + 1) ≠ 0 := Nat.ne_of_gt (pow_pos (by decide) (k + 1))
  simp only [invMulLogSqTerm, h2k_ne, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos zero_lt_two (k + 1)
  have hterm :
      (2 : ℝ) ^ (k + 1) * (1 / ((2 : ℝ) ^ (k + 1) * (Real.log ((2 : ℝ) ^ (k + 1) + 1)) ^ 2)) =
        1 / (Real.log ((2 : ℝ) ^ (k + 1) + 1)) ^ 2 := by field_simp [hpow_pos.ne']
  rw [hterm]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hlog_ge : ((k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((2 : ℝ) ^ (k + 1) + 1) := by
    calc ((k + 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (k + 1)) :=
          (Real.log_pow 2 (k + 1)).symm
      _ ≤ Real.log ((2 : ℝ) ^ (k + 1) + 1) := Real.log_le_log hpow_pos (by linarith)
  calc 1 / (Real.log ((2 : ℝ) ^ (k + 1) + 1)) ^ 2
      ≤ 1 / (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (sq_le_sq' (by linarith [mul_pos hk_pos hlog2_pos])
          hlog_ge)
    _ = 1 / (Real.log 2) ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by rw [mul_pow]; ring

/-- Series constant $c := \sum_{t=1}^{\infty} \frac{1}{t \ln^2(t+1)}$ governing the stage sample
sizes in the forward training algorithm. -/
noncomputable def forwardSeriesConst : ℝ :=
  ∑' t : ℕ, if t = 0 then (0 : ℝ) else 1 / ((t : ℝ) * (Real.log ((t : ℝ) + 1)) ^ 2)

/-- Definitional unfolding of `forwardSeriesConst`. -/
theorem forwardSeriesConst_def :
    forwardSeriesConst =
      ∑' t : ℕ, if t = 0 then (0 : ℝ) else 1 / ((t : ℝ) * (Real.log ((t : ℝ) + 1)) ^ 2) := rfl

/-- Strict positivity of `forwardSeriesConst`. -/
theorem forwardSeriesConst_pos : 0 < forwardSeriesConst := by
  have h1_pos : 0 < invMulLogSqTerm 1 := by
    simp only [invMulLogSqTerm, one_ne_zero, ↓reduceIte, Nat.cast_one]
    have : 0 < Real.log ((1 : ℝ) + 1) := Real.log_pos (by norm_num)
    positivity
  exact lt_of_lt_of_le h1_pos (summable_inv_mul_log_sq.le_tsum 1 fun t _ ↦ invMulLogSqTerm_nonneg t)

/-- Any finite partial sum $\sum_{t=1}^{T-1} \frac{1}{t \ln^2(t+1)}$ is bounded above by
`forwardSeriesConst`. -/
theorem sum_inv_mul_log_sq_le_forwardSeriesConst (T : ℕ) :
    ∑ t ∈ Finset.Ico 1 T, 1 / ((t : ℝ) * (Real.log ((t : ℝ) + 1)) ^ 2) ≤ forwardSeriesConst := by
  have hsum_eq :
      ∑ t ∈ Finset.Ico 1 T, 1 / ((t : ℝ) * (Real.log ((t : ℝ) + 1)) ^ 2) =
        ∑ t ∈ Finset.Ico 1 T, invMulLogSqTerm t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht0 : t ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (Finset.mem_Ico.mp ht).1)
    simp [invMulLogSqTerm, ht0]
  rw [hsum_eq, forwardSeriesConst_def]
  exact summable_inv_mul_log_sq.sum_le_tsum (Finset.Ico 1 T) fun t _ ↦ invMulLogSqTerm_nonneg t

/-- Stage-$t$ sample size $n_t := \lceil c n t \lceil \ln^2(t+1) \rceil \rceil + n$ in the forward
training algorithm, matching $n_0 = n$ and $n_t \ge c n t \ln^2(t+1) + n$. -/
noncomputable def forwardSampleSize (n t : ℕ) : ℕ :=
  ⌈forwardSeriesConst * (n : ℝ) * (t : ℝ) * (⌈(Real.log ((t : ℝ) + 1)) ^ 2⌉₊ : ℝ)⌉₊ + n

/-- Definitional unfolding of `forwardSampleSize`. -/
theorem forwardSampleSize_def (n t : ℕ) :
    forwardSampleSize n t =
      ⌈forwardSeriesConst * (n : ℝ) * (t : ℝ) * (⌈(Real.log ((t : ℝ) + 1)) ^ 2⌉₊ : ℝ)⌉₊ + n := rfl

/-- At stage `t = 0`, `forwardSampleSize n 0` equals `n`. -/
@[simp, grind =]
lemma forwardSampleSize_zero (n : ℕ) : forwardSampleSize n 0 = n := by
  simp [forwardSampleSize_def]

/-- Every stage uses at least `n` samples: `n ≤ forwardSampleSize n t`. -/
lemma le_forwardSampleSize (n t : ℕ) : n ≤ forwardSampleSize n t :=
  Nat.le_add_left n _

/-- Real lower bound on `forwardSampleSize n t` in terms of `c n t (log (t + 1))^2 + n`. -/
theorem forwardSampleSize_ge_bound (n t : ℕ) :
    forwardSeriesConst * (n : ℝ) * (t : ℝ) * (Real.log ((t : ℝ) + 1)) ^ 2 + (n : ℝ) ≤
      (forwardSampleSize n t : ℝ) := by
  have hc_nn : 0 ≤ forwardSeriesConst := forwardSeriesConst_pos.le
  have hlog_le : (Real.log ((t : ℝ) + 1)) ^ 2 ≤ (⌈(Real.log ((t : ℝ) + 1)) ^ 2⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hprod_le : forwardSeriesConst * (n : ℝ) * (t : ℝ) * (Real.log ((t : ℝ) + 1)) ^ 2 ≤
      forwardSeriesConst * (n : ℝ) * (t : ℝ) * (⌈(Real.log ((t : ℝ) + 1)) ^ 2⌉₊ : ℝ) := by
    gcongr
  have hceil :
      forwardSeriesConst * (n : ℝ) * (t : ℝ) * (⌈(Real.log ((t : ℝ) + 1)) ^ 2⌉₊ : ℝ) ≤
        (⌈forwardSeriesConst * (n : ℝ) * (t : ℝ) * (⌈(Real.log ((t : ℝ) + 1)) ^ 2⌉₊ : ℝ)⌉₊ : ℝ) :=
    Nat.le_ceil _
  rw [forwardSampleSize_def, Nat.cast_add]; linarith

end SeriesAndSampleSizes

/-! ### 2. Discrete-time rollout, policy class, ERM selection, and Forward Training -/

section ForwardAlgorithm

variable {X U : Type*}

/-- General discrete-time feedback rollout `policyRollout F π x₀ t` starting from `x₀ : X` under
transition law `F : X → U → X` and time-varying policy `π : ℕ → X → U`. -/
def policyRollout (F : X → U → X) (π : ℕ → X → U) (x₀ : X) : ℕ → X
  | 0 => x₀
  | t + 1 => F (policyRollout F π x₀ t) (π t (policyRollout F π x₀ t))

/-- Structural `Nat.rec` characterization of `policyRollout`. -/
theorem policyRollout_def (F : X → U → X) (π : ℕ → X → U) (x₀ : X) :
    policyRollout F π x₀ = Nat.rec x₀ (fun t xt ↦ F xt (π t xt)) := by
  funext t; induction t with | zero => rfl | succ t ih => simp only [policyRollout, ih]

/-- At step `0`, `policyRollout F π x₀ 0` equals `x₀`. -/
@[simp, grind =]
lemma policyRollout_zero (F : X → U → X) (π : ℕ → X → U) (x₀ : X) :
    policyRollout F π x₀ 0 = x₀ := rfl

/-- One-step recurrence for `policyRollout`. -/
@[simp, grind =]
lemma policyRollout_succ (F : X → U → X) (π : ℕ → X → U) (x₀ : X) (t : ℕ) :
    policyRollout F π x₀ (t + 1) = F (policyRollout F π x₀ t) (π t (policyRollout F π x₀ t)) :=
  rfl

/-- Strict causality of `policyRollout`: step `t` depends only on `π s` for `s < t`. -/
theorem policyRollout_congr {F : X → U → X} {π₁ π₂ : ℕ → X → U} {x₀ : X} {t : ℕ}
    (hπ : ∀ s < t, π₁ s = π₂ s) : policyRollout F π₁ x₀ t = policyRollout F π₂ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [policyRollout_succ, policyRollout_succ, ih (fun s hs ↦ hπ s (Nat.lt_succ_of_lt hs)),
      hπ t (Nat.lt_succ_self t)]

/-- Prefix-rolled state at stage `t` using only the previously learned policies
`πPrev : Fin t → X → U`. -/
def stageRollout (F : X → U → X) : {t : ℕ} → (Fin t → X → U) → X → X
  | 0, _, x₀ => x₀
  | t + 1, πPrev, x₀ =>
    let xPrev := stageRollout F (fun s : Fin t ↦ πPrev s.castSucc) x₀
    F xPrev (πPrev ⟨t, Nat.lt_succ_self t⟩ xPrev)

/-- At stage `0`, `stageRollout` returns `x₀`. -/
@[simp, grind =]
lemma stageRollout_zero (F : X → U → X) (πPrev : Fin 0 → X → U) (x₀ : X) :
    stageRollout F πPrev x₀ = x₀ := rfl

/-- One-step recurrence for `stageRollout`. -/
@[simp, grind =]
lemma stageRollout_succ (F : X → U → X) {t : ℕ} (πPrev : Fin (t + 1) → X → U) (x₀ : X) :
    stageRollout F πPrev x₀ =
      F (stageRollout F (fun s : Fin t ↦ πPrev s.castSucc) x₀)
        (πPrev ⟨t, Nat.lt_succ_self t⟩ (stageRollout F (fun s : Fin t ↦ πPrev s.castSucc) x₀)) :=
  rfl

/-- `stageRollout` agrees with `policyRollout` for any policy extension matching `πPrev` on
`Fin t`. -/
theorem stageRollout_eq_policyRollout (F : X → U → X) {t : ℕ} (πPrev : Fin t → X → U)
    (πExt : ℕ → X → U) (hExt : ∀ s : Fin t, πExt s.1 = πPrev s) (x₀ : X) :
    stageRollout F πPrev x₀ = policyRollout F πExt x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stageRollout_succ, policyRollout_succ]
    rw [ih (fun s ↦ πPrev s.castSucc) (fun s ↦ hExt s.castSucc), hExt ⟨t, Nat.lt_succ_self t⟩]

/-- Extending a finite-horizon policy `π : Fin T → X → U` to `ℕ → X → U` by a default action
after `T`. -/
def extendPolicy {T : ℕ} (π : Fin T → X → U) (defaultPolicy : X → U) (t : ℕ) : X → U :=
  if h : t < T then π ⟨t, h⟩ else defaultPolicy

/-- Definitional unfolding of `extendPolicy`. -/
theorem extendPolicy_def {T : ℕ} (π : Fin T → X → U) (defaultPolicy : X → U) (t : ℕ) :
    extendPolicy π defaultPolicy t = if h : t < T then π ⟨t, h⟩ else defaultPolicy := rfl

@[simp, grind =]
lemma extendPolicy_of_lt {T : ℕ} (π : Fin T → X → U) (defaultPolicy : X → U) {t : ℕ}
    (ht : t < T) : extendPolicy π defaultPolicy t = π ⟨t, ht⟩ := dite_eq_left ht

/-- Product probability measure of the forward training algorithm across stages `t : Fin T`,
with stage-`t` sample size `forwardSampleSize n t`. -/
noncomputable def forwardTrainMeasure [MeasurableSpace X] (D : Measure X) (n T : ℕ) :
    Measure (∀ t : Fin T, Fin (forwardSampleSize n t) → X) :=
  Measure.pi (fun t : Fin T ↦ Measure.pi (fun _ : Fin (forwardSampleSize n t) ↦ D))

/-- Definitional unfolding of `forwardTrainMeasure`. -/
theorem forwardTrainMeasure_def [MeasurableSpace X] (D : Measure X) (n T : ℕ) :
    forwardTrainMeasure D n T =
      Measure.pi (fun t : Fin T ↦ Measure.pi (fun _ : Fin (forwardSampleSize n t) ↦ D)) := rfl

instance instIsProbabilityMeasure_forwardTrainMeasure [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (n T : ℕ) :
    IsProbabilityMeasure (forwardTrainMeasure D n T) := by
  rw [forwardTrainMeasure_def]; infer_instance

section PolicyAndLoss

variable [NormedAddCommGroup U]

/-- Policy class assumption together with input bound `Bu`:
`PiSet` is a finite policy class containing `πStar`, every `π ∈ PiSet` maps into `𝒰`, `𝒰` is
bounded by `Bu` (`‖u‖ ≤ Bu` for all `u ∈ 𝒰`), and `0 ≤ Bu`. -/
def IsPolicyClass (PiSet : Finset (X → U)) (πStar : X → U) (𝒰 : Set U) (Bu : ℝ) : Prop :=
  πStar ∈ PiSet ∧ (∀ π ∈ PiSet, ∀ x, π x ∈ 𝒰) ∧ (∀ u ∈ 𝒰, ‖u‖ ≤ Bu) ∧ 0 ≤ Bu

/-- Characterization of `IsPolicyClass`. -/
@[simp, grind =]
theorem isPolicyClass_iff (PiSet : Finset (X → U)) (πStar : X → U) (𝒰 : Set U) (Bu : ℝ) :
    IsPolicyClass PiSet πStar 𝒰 Bu ↔
      πStar ∈ PiSet ∧ (∀ π ∈ PiSet, ∀ x, π x ∈ 𝒰) ∧ (∀ u ∈ 𝒰, ‖u‖ ≤ Bu) ∧ 0 ≤ Bu :=
  Iff.rfl

/-- Any policy in a class satisfying `IsPolicyClass PiSet πStar 𝒰 Bu` is bounded pointwise by
`Bu`. -/
theorem norm_le_of_isPolicyClass {PiSet : Finset (X → U)} {πStar : X → U} {𝒰 : Set U} {Bu : ℝ}
    (hPiSet : IsPolicyClass PiSet πStar 𝒰 Bu) {π : X → U} (hπ : π ∈ PiSet) (x : X) :
    ‖π x‖ ≤ Bu :=
  hPiSet.2.2.1 (π x) (hPiSet.2.1 π hπ x)

/-- Empirical imitation loss of policy `π` relative to expert `πStar` on sample states
`xs : Fin m → X`: `(m : ℝ)⁻¹ * ∑ i : Fin m, ‖πStar (xs i) - π (xs i)‖`. -/
noncomputable def empiricalImitationLoss (πStar π : X → U) {m : ℕ} (xs : Fin m → X) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ‖πStar (xs i) - π (xs i)‖

/-- Definitional unfolding of `empiricalImitationLoss`. -/
theorem empiricalImitationLoss_def (πStar π : X → U) {m : ℕ} :
    empiricalImitationLoss πStar π =
      fun xs : Fin m → X ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖πStar (xs i) - π (xs i)‖ := rfl

/-- Pointwise evaluation of `empiricalImitationLoss`. -/
@[simp, grind =]
lemma empiricalImitationLoss_apply (πStar π : X → U) {m : ℕ} (xs : Fin m → X) :
    empiricalImitationLoss πStar π xs = (m : ℝ)⁻¹ * ∑ i : Fin m, ‖πStar (xs i) - π (xs i)‖ :=
  rfl

/-- `empiricalImitationLoss` is always nonnegative. -/
lemma empiricalImitationLoss_nonneg (πStar π : X → U) {m : ℕ} (xs : Fin m → X) :
    0 ≤ empiricalImitationLoss πStar π xs :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- The expert has zero empirical imitation loss on every sample. -/
lemma empiricalImitationLoss_self (πStar : X → U) {m : ℕ} (xs : Fin m → X) :
    empiricalImitationLoss πStar πStar xs = 0 := by
  simp [empiricalImitationLoss_apply]

/-- For `m ≥ 1`, `empiricalImitationLoss πStar π xs = 0` iff `π (xs i) = πStar (xs i)` for all
`i : Fin m`. -/
theorem empiricalImitationLoss_eq_zero_iff {πStar π : X → U} {m : ℕ} (hm : 1 ≤ m)
    (xs : Fin m → X) :
    empiricalImitationLoss πStar π xs = 0 ↔ ∀ i : Fin m, π (xs i) = πStar (xs i) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm)
  rw [empiricalImitationLoss_apply, mul_eq_zero, or_iff_right (inv_ne_zero hm_pos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i); rw [norm_eq_zero, sub_eq_zero] at hi; exact hi.symm
  · rw [h i, sub_self, norm_zero]

/-- Measurability of `xs ↦ empiricalImitationLoss πStar π xs` for measurable `πStar` and `π`. -/
theorem measurable_empiricalImitationLoss [MeasurableSpace X] [MeasurableSpace U]
    [BorelSpace U] [SecondCountableTopology U]
    {πStar π : X → U} (hStar : Measurable πStar) (hπ : Measurable π) (m : ℕ) :
    Measurable (fun xs : Fin m → X ↦ empiricalImitationLoss πStar π xs) := by
  simp_rw [empiricalImitationLoss_apply]
  exact ((Finset.measurable_sum Finset.univ fun i _ ↦
    ((hStar.comp (measurable_pi_apply i)).sub (hπ.comp (measurable_pi_apply i))).norm).const_mul _)

end PolicyAndLoss

section ERMSelection

variable [NormedAddCommGroup U]

/-- Canonical deterministic list ERM tie-breaker: picks the first element of `L` minimizing
`empiricalImitationLoss πStar · xs` (returning `πStar` if `L = []`). -/
noncomputable def ermSelectList (πStar : X → U) : List (X → U) → {m : ℕ} → (Fin m → X) → (X → U)
  | [], _, _ => πStar
  | [π], _, _ => π
  | π :: a :: L, _, xs =>
    let bestTail := ermSelectList πStar (a :: L) xs
    if empiricalImitationLoss πStar π xs ≤ empiricalImitationLoss πStar bestTail xs then π
    else bestTail

/-- `ermSelectList` returns a member of `L` whenever `L` is nonempty. -/
theorem ermSelectList_mem {πStar : X → U} :
    ∀ {L : List (X → U)}, L ≠ [] → ∀ {m : ℕ} (xs : Fin m → X), ermSelectList πStar L xs ∈ L
  | [], h, _, _ => absurd rfl h
  | [_], _, _, _ => by simp [ermSelectList]
  | π :: a :: L, _, m, xs => by
    dsimp only [ermSelectList]; split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ermSelectList_mem (List.cons_ne_nil a L) xs)

/-- `ermSelectList` achieves empirical loss no larger than any member of `L`. -/
theorem empiricalImitationLoss_ermSelectList_le {πStar : X → U} :
    ∀ {L : List (X → U)} {π : X → U}, π ∈ L → ∀ {m : ℕ} (xs : Fin m → X),
      empiricalImitationLoss πStar (ermSelectList πStar L xs) xs ≤
        empiricalImitationLoss πStar π xs
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | [a], π, h, m, xs => by rw [List.mem_singleton] at h; subst h; simp [ermSelectList]
  | a :: b :: L, π, h, m, xs => by
    dsimp only [ermSelectList]
    rcases List.mem_cons.mp h with rfl | htail
    · split_ifs with hle
      · exact le_rfl
      · exact (lt_of_not_ge hle).le
    · have ih := empiricalImitationLoss_ermSelectList_le (πStar := πStar) htail xs
      split_ifs with hle
      · exact hle.trans ih
      · exact ih

/-- Whenever `πStar ∈ L`, the policy chosen by `ermSelectList` has zero empirical imitation loss. -/
theorem ermSelectList_eq_zero_of_mem {πStar : X → U} {L : List (X → U)} (hmem : πStar ∈ L)
    {m : ℕ} (xs : Fin m → X) :
    empiricalImitationLoss πStar (ermSelectList πStar L xs) xs = 0 := by
  apply le_antisymm _ (empiricalImitationLoss_nonneg _ _ _)
  exact (empiricalImitationLoss_ermSelectList_le hmem xs).trans_eq
    (empiricalImitationLoss_self πStar xs)

private lemma measurable_empiricalImitationLoss_ermSelectList {α : Type*} [MeasurableSpace α]
    [MeasurableSpace X] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {πStar : X → U} (hStar : Measurable πStar) :
    ∀ {L : List (X → U)}, (∀ π ∈ L, Measurable π) → ∀ {m : ℕ}
      (s : α → Fin m → X), Measurable s →
      Measurable (fun a ↦ empiricalImitationLoss πStar (ermSelectList πStar L (s a)) (s a))
  | [], _, _, _, _ => by simp [ermSelectList]
  | [π], hL, m, s, hs =>
    (measurable_empiricalImitationLoss hStar (hL π List.mem_cons_self) m).comp hs
  | π :: a :: L, hL, m, s, hs => by
    have h1 := (measurable_empiricalImitationLoss hStar (hL π List.mem_cons_self) m).comp hs
    have h2 := measurable_empiricalImitationLoss_ermSelectList hStar
      (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)) s hs
    have heq : (fun a' ↦ empiricalImitationLoss πStar (ermSelectList πStar (π :: a :: L) (s a'))
        (s a')) = fun a' ↦
          if empiricalImitationLoss πStar π (s a') ≤
              empiricalImitationLoss πStar (ermSelectList πStar (a :: L) (s a')) (s a')
          then empiricalImitationLoss πStar π (s a')
          else empiricalImitationLoss πStar (ermSelectList πStar (a :: L) (s a')) (s a') := by
      funext a'; dsimp only [ermSelectList]; split_ifs <;> rfl
    rw [heq]; exact Measurable.ite (measurableSet_le h1 h2) h1 h2

/-- Finite-range measurability of `a ↦ ermSelectList πStar L (s a) (z a)` for measurable state
samples `s` and evaluation points `z` (provided `πStar` and every `π ∈ L` are measurable). -/
theorem measurable_ermSelectList_eval {α : Type*} [MeasurableSpace α] [MeasurableSpace X]
    [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    {πStar : X → U} (hStar : Measurable πStar) :
    ∀ {L : List (X → U)}, (∀ π ∈ L, Measurable π) → ∀ {m : ℕ}
      (s : α → Fin m → X), Measurable s → ∀ (z : α → X), Measurable z →
      Measurable (fun a ↦ ermSelectList πStar L (s a) (z a))
  | [], _, _, _, _, _, hz => hStar.comp hz
  | [π], hL, _, _, _, _, hz => (hL π List.mem_cons_self).comp hz
  | π :: a :: L, hL, m, s, hs, z, hz => by
    have hπ := hL π List.mem_cons_self
    have hL' : ∀ q ∈ a :: L, Measurable q := fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    have htail := measurable_ermSelectList_eval hStar hL' s hs z hz
    have hloss_pi := (measurable_empiricalImitationLoss hStar hπ m).comp hs
    have hloss_tail := measurable_empiricalImitationLoss_ermSelectList hStar hL' s hs
    have heq : (fun a' ↦ ermSelectList πStar (π :: a :: L) (s a') (z a')) = fun a' ↦
        if empiricalImitationLoss πStar π (s a') ≤
            empiricalImitationLoss πStar (ermSelectList πStar (a :: L) (s a')) (s a')
        then π (z a') else ermSelectList πStar (a :: L) (s a') (z a') := by
      funext a'; dsimp only [ermSelectList]; split_ifs <;> rfl
    rw [heq]; exact Measurable.ite (measurableSet_le hloss_pi hloss_tail) (hπ.comp hz) htail

/-- Auxiliary inductive prefix builder for `forwardPolicy`, constructing the stage policies
`0, ..., t - 1` from the training sample `ω`. -/
noncomputable def forwardPolicyPrefix (F : X → U → X) (πStar : X → U)
    (L : List (X → U)) (n T : ℕ) :
    (t : ℕ) → (ht : t ≤ T) →
      (∀ s : Fin T, Fin (forwardSampleSize n s) → X) → Fin t → (X → U)
  | 0, _, _, i => Fin.elim0 i
  | t + 1, ht, ω, i =>
    let prev := forwardPolicyPrefix F πStar L n T t (Nat.le_of_succ_le ht) ω
    let xs : Fin (forwardSampleSize n (Fin.mk t ht)) → X :=
      fun j ↦ stageRollout F prev (ω (Fin.mk t ht) j)
    if hlt : i.1 < t then prev ⟨i.1, hlt⟩ else ermSelectList πStar L xs

private lemma forwardPolicyPrefix_last (F : X → U → X) (πStar : X → U) (L : List (X → U))
    (n T t : ℕ) (ht : t + 1 ≤ T) (ω : ∀ s : Fin T, Fin (forwardSampleSize n s) → X) :
    forwardPolicyPrefix F πStar L n T (t + 1) ht ω (Fin.last t) =
      ermSelectList πStar L (fun j ↦ stageRollout F
        (forwardPolicyPrefix F πStar L n T t (Nat.le_of_succ_le ht) ω) (ω (Fin.mk t ht) j)) := by
  simp [forwardPolicyPrefix, Fin.last]

private lemma forwardPolicyPrefix_castSucc (F : X → U → X) (πStar : X → U) (L : List (X → U))
    (n T t : ℕ) (ht : t + 1 ≤ T) (ω : ∀ s : Fin T, Fin (forwardSampleSize n s) → X) (j : Fin t) :
    forwardPolicyPrefix F πStar L n T (t + 1) ht ω j.castSucc =
      forwardPolicyPrefix F πStar L n T t (Nat.le_of_succ_le ht) ω j := by
  simp [forwardPolicyPrefix, j.2]

/-- Canonical inductive forward training algorithm (`\ref{forward}`): at stage `t`, rolls out the
previously learned policies `πPrev : Fin t → X → U` on the stage-`t` sample `ω t` and selects an
empirical risk minimizer from `PiSet` via `ermSelectList`. -/
noncomputable def forwardPolicy (F : X → U → X) (πStar : X → U)
    (PiSet : Finset (X → U)) (n T : ℕ) :
    (∀ t : Fin T, Fin (forwardSampleSize n t) → X) → Fin T → (X → U) :=
  fun ω ↦ forwardPolicyPrefix F πStar PiSet.toList n T T le_rfl ω

/-- Definitional unfolding of `forwardPolicy` on a sample `ω` and stage `t`. -/
theorem forwardPolicy_apply (F : X → U → X) (πStar : X → U) (PiSet : Finset (X → U))
    (n T : ℕ) (ω : ∀ t : Fin T, Fin (forwardSampleSize n t) → X) (t : Fin T) :
    forwardPolicy F πStar PiSet n T ω t =
      forwardPolicyPrefix F πStar PiSet.toList n T T le_rfl ω t := rfl

/-- Stage-wise ERM predicate (`IsForwardERM`) for any measurable adaptive forward training policy
`πHat` choosing stage-`t` policies in `PiSet` that depend causally on stages `s ≤ t` and minimize
`empiricalImitationLoss` on the stage-`t` rolled-out samples (–). -/
def IsForwardERM [MeasurableSpace X] [MeasurableSpace U] (F : X → U → X)
    (PiSet : Finset (X → U)) (πStar : X → U) (n T : ℕ)
    (πHat : (∀ t : Fin T, Fin (forwardSampleSize n t) → X) → Fin T → (X → U)) : Prop :=
  (∀ ω t, πHat ω t ∈ PiSet) ∧
  (∀ t : Fin T, ∀ ω₁ ω₂ : (∀ s : Fin T, Fin (forwardSampleSize n s) → X),
    (∀ s : Fin T, s.1 ≤ t.1 → ω₁ s = ω₂ s) → πHat ω₁ t = πHat ω₂ t) ∧
  (∀ t : Fin T, ∀ ω,
    let prev : Fin t.1 → X → U := fun s ↦ πHat ω ⟨s.1, lt_trans s.2 t.2⟩
    let xs : Fin (forwardSampleSize n t) → X := fun i ↦ stageRollout F prev (ω t i)
    ∀ π ∈ PiSet,
      empiricalImitationLoss πStar (πHat ω t) xs ≤ empiricalImitationLoss πStar π xs) ∧
  (∀ t : Fin T, Measurable (fun p : (∀ s : Fin T, Fin (forwardSampleSize n s) → X) × X ↦
    πHat p.1 t p.2))

/-- Characterization of `IsForwardERM`. -/
@[simp, grind =]
theorem isForwardERM_iff [MeasurableSpace X] [MeasurableSpace U] (F : X → U → X)
    (PiSet : Finset (X → U)) (πStar : X → U) (n T : ℕ)
    (πHat : (∀ t : Fin T, Fin (forwardSampleSize n t) → X) → Fin T → (X → U)) :
    IsForwardERM F PiSet πStar n T πHat ↔
      (∀ ω t, πHat ω t ∈ PiSet) ∧
      (∀ t : Fin T, ∀ ω₁ ω₂ : (∀ s : Fin T, Fin (forwardSampleSize n s) → X),
        (∀ s : Fin T, s.1 ≤ t.1 → ω₁ s = ω₂ s) → πHat ω₁ t = πHat ω₂ t) ∧
      (∀ t : Fin T, ∀ ω,
        let prev : Fin t.1 → X → U := fun s ↦ πHat ω ⟨s.1, lt_trans s.2 t.2⟩
        let xs : Fin (forwardSampleSize n t) → X := fun i ↦ stageRollout F prev (ω t i)
        ∀ π ∈ PiSet,
          empiricalImitationLoss πStar (πHat ω t) xs ≤ empiricalImitationLoss πStar π xs) ∧
      (∀ t : Fin T, Measurable (fun p : (∀ s : Fin T, Fin (forwardSampleSize n s) → X) × X ↦
        πHat p.1 t p.2)) :=
  Iff.rfl

omit [NormedAddCommGroup U] in
private lemma measurable_stageRollout_param {α : Type*} [MeasurableSpace α] [MeasurableSpace X]
    [MeasurableSpace U] {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2)) :
    ∀ {m : ℕ} (g : α → Fin m → X → U),
      (∀ s : Fin m, Measurable (fun p : α × X ↦ g p.1 s p.2)) →
      ∀ (x0 : α → X), Measurable x0 → Measurable (fun a ↦ stageRollout F (g a) (x0 a))
  | 0, _, _, _, hx0 => hx0
  | m + 1, g, hg, x0, hx0 => by
    have hprev := measurable_stageRollout_param hF (fun a s ↦ g a s.castSucc)
      (fun s ↦ hg s.castSucc) x0 hx0
    have hlast := (hg ⟨m, Nat.lt_succ_self m⟩).comp (measurable_id.prodMk hprev)
    have hcomp : Measurable (fun a ↦
        F (stageRollout F (fun s : Fin m ↦ g a s.castSucc) (x0 a))
          (g a ⟨m, Nat.lt_succ_self m⟩
            (stageRollout F (fun s : Fin m ↦ g a s.castSucc) (x0 a)))) :=
      hF.comp (hprev.prodMk hlast)
    simpa only [stageRollout_succ] using hcomp

/-- The canonical `forwardPolicy` satisfies `IsForwardERM` whenever `PiSet` is nonempty, `F` is
jointly measurable, and `πStar` and all `π ∈ PiSet` are measurable. -/
theorem isForwardERM_forwardPolicy [MeasurableSpace X] [MeasurableSpace U]
    [BorelSpace U] [SecondCountableTopology U]
    {F : X → U → X} (hF : Measurable (fun p : X × U ↦ F p.1 p.2))
    {PiSet : Finset (X → U)} (hPiSet_ne : PiSet.Nonempty) {πStar : X → U} (hStar : Measurable πStar)
    (hPiSet_meas : ∀ π ∈ PiSet, Measurable π) (n T : ℕ) :
    IsForwardERM F PiSet πStar n T (forwardPolicy F πStar PiSet n T) := by
  have hL_ne : PiSet.toList ≠ [] := by
    obtain ⟨π₀, hπ₀⟩ := hPiSet_ne; exact List.ne_nil_of_mem (Finset.mem_toList.mpr hπ₀)
  have hL_meas : ∀ π ∈ PiSet.toList, Measurable π :=
    fun π hπ ↦ hPiSet_meas π (Finset.mem_toList.mp hπ)
  have hgo :
      ∀ (t : ℕ) (ht : t ≤ T),
        (∀ ω (i : Fin t), forwardPolicyPrefix F πStar PiSet.toList n T t ht ω i ∈ PiSet) ∧
        (∀ (i : Fin t) (ω₁ ω₂ : ∀ s : Fin T, Fin (forwardSampleSize n s) → X),
          (∀ s : Fin T, s.1 ≤ i.1 → ω₁ s = ω₂ s) →
          forwardPolicyPrefix F πStar PiSet.toList n T t ht ω₁ i =
            forwardPolicyPrefix F πStar PiSet.toList n T t ht ω₂ i) ∧
        (∀ (i : Fin t) ω,
          let hi : i.1 < T := lt_of_lt_of_le i.2 ht
          let prev : Fin i.1 → X → U := fun s ↦
            forwardPolicyPrefix F πStar PiSet.toList n T t ht ω ⟨s.1, lt_trans s.2 i.2⟩
          let xs : Fin (forwardSampleSize n (Fin.mk i.1 hi)) → X :=
            fun r ↦ stageRollout F prev (ω (Fin.mk i.1 hi) r)
          ∀ π ∈ PiSet,
            empiricalImitationLoss πStar
              (forwardPolicyPrefix F πStar PiSet.toList n T t ht ω i) xs ≤
              empiricalImitationLoss πStar π xs) ∧
        (∀ (i : Fin t),
          Measurable (fun p : (∀ s : Fin T, Fin (forwardSampleSize n s) → X) × X ↦
            forwardPolicyPrefix F πStar PiSet.toList n T t ht p.1 i p.2)) := by
    intro t
    induction t with
    | zero =>
      intro ht
      exact ⟨fun _ i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ t ih =>
      intro ht
      obtain ⟨ih_mem, ih_causal, ih_erm, ih_meas⟩ := ih (Nat.le_of_succ_le ht)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ω i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · rw [forwardPolicyPrefix_castSucc]; exact ih_mem ω j
        · rw [forwardPolicyPrefix_last]; exact Finset.mem_toList.mp (ermSelectList_mem hL_ne _)
      · intro i ω₁ ω₂ hω
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · rw [forwardPolicyPrefix_castSucc, forwardPolicyPrefix_castSucc]
          exact ih_causal j ω₁ ω₂ fun s hs ↦ hω s (le_trans hs (by simp))
        · rw [forwardPolicyPrefix_last, forwardPolicyPrefix_last]
          have hprev_eq :
              forwardPolicyPrefix F πStar PiSet.toList n T t (Nat.le_of_succ_le ht) ω₁ =
                forwardPolicyPrefix F πStar PiSet.toList n T t (Nat.le_of_succ_le ht) ω₂ := by
            funext s
            exact ih_causal s ω₁ ω₂ fun u hu ↦
              hω u (le_trans hu (le_trans s.2.le (by simp)))
          have hlast_eq : ω₁ (Fin.mk t ht) = ω₂ (Fin.mk t ht) := hω (Fin.mk t ht) (by simp)
          rw [hprev_eq, hlast_eq]
      · intro i ω
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · intro hi prev xs π hπ
          have hprev_eq :
              prev = fun s : Fin j.1 ↦ forwardPolicyPrefix F πStar PiSet.toList n T t
                (Nat.le_of_succ_le ht) ω ⟨s.1, lt_trans s.2 j.2⟩ := by
            funext s
            exact forwardPolicyPrefix_castSucc F πStar PiSet.toList n T t ht ω
              ⟨s.1, lt_trans s.2 j.2⟩
          dsimp only [xs]
          rw [forwardPolicyPrefix_castSucc, hprev_eq]
          exact ih_erm j ω π hπ
        · intro hi prev xs π hπ
          have hprev_eq :
              prev = forwardPolicyPrefix F πStar PiSet.toList n T t (Nat.le_of_succ_le ht) ω := by
            funext s
            exact forwardPolicyPrefix_castSucc F πStar PiSet.toList n T t ht ω s
          dsimp only [xs]
          rw [forwardPolicyPrefix_last, hprev_eq]
          exact empiricalImitationLoss_ermSelectList_le (Finset.mem_toList.mpr hπ) _
      · intro i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · have heq :
              (fun p : (∀ s : Fin T, Fin (forwardSampleSize n s) → X) × X ↦
                forwardPolicyPrefix F πStar PiSet.toList n T (t + 1) ht p.1 j.castSucc p.2) =
              fun p ↦ forwardPolicyPrefix F πStar PiSet.toList n T t
                (Nat.le_of_succ_le ht) p.1 j p.2 := by
            funext p; rw [forwardPolicyPrefix_castSucc]
          rw [heq]; exact ih_meas j
        · have heq :
              (fun p : (∀ s : Fin T, Fin (forwardSampleSize n s) → X) × X ↦
                forwardPolicyPrefix F πStar PiSet.toList n T (t + 1) ht p.1 (Fin.last t) p.2) =
              fun p : (∀ s : Fin T, Fin (forwardSampleSize n s) → X) × X ↦
                ermSelectList πStar PiSet.toList
                  (fun r : Fin (forwardSampleSize n (Fin.mk t ht)) ↦ stageRollout F
                    (forwardPolicyPrefix F πStar PiSet.toList n T t (Nat.le_of_succ_le ht) p.1)
                    (p.1 (Fin.mk t ht) r)) p.2 := by
            funext p; rw [forwardPolicyPrefix_last]
          rw [heq]
          have hxs_meas :
              Measurable (fun p : (∀ s : Fin T, Fin (forwardSampleSize n s) → X) × X ↦
                fun r : Fin (forwardSampleSize n (Fin.mk t ht)) ↦
                  stageRollout F
                    (forwardPolicyPrefix F πStar PiSet.toList n T t (Nat.le_of_succ_le ht) p.1)
                    (p.1 (Fin.mk t ht) r)) :=
            measurable_pi_iff.mpr fun r ↦
              measurable_stageRollout_param hF
                (fun (p : (∀ s : Fin T, Fin (forwardSampleSize n s) → X) × X) ↦
                  forwardPolicyPrefix F πStar PiSet.toList n T t (Nat.le_of_succ_le ht) p.1)
                (fun s ↦ (ih_meas s).comp
                  ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
                (fun (p : (∀ s : Fin T, Fin (forwardSampleSize n s) → X) × X) ↦
                  p.1 (Fin.mk t ht) r)
                ((measurable_pi_apply r).comp
                  ((measurable_pi_apply (Fin.mk t ht)).comp measurable_fst))
          exact measurable_ermSelectList_eval hStar hL_meas _ hxs_meas Prod.snd measurable_snd
  exact ⟨fun ω t ↦ (hgo T le_rfl).1 ω t, fun t ω₁ ω₂ hω ↦ (hgo T le_rfl).2.1 t ω₁ ω₂ hω,
    fun t ω π hπ ↦ (hgo T le_rfl).2.2.1 t ω π hπ, fun t ↦ (hgo T le_rfl).2.2.2 t⟩

end ERMSelection

end ForwardAlgorithm

end Papers.arxiv_2210_09206
