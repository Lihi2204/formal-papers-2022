module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Eugenio Fabrizi,
   Benedetta Morini, "Linesearch Newton-CG methods for convex optimization with noise",
   arXiv:2205.06710, https://arxiv.org/abs/2205.06710. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.Process.Stopping

import Papers.arxiv_2205_06710.Setting
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Suboptimality Hitting Time, Logarithmic Progress, and Step-Size Potentials

Formalizes **Definition 3.2** (`main.tex:481-484`, eqs. (23)–(24)) and the integer step-size
potential counters used in the complexity analyses of Bellavia, Fabrizi, and Morini
(`arXiv:2205.06710`, Sections 3.1 and 4.1):
- `hittingTimeSubopt`: first iteration `k` with `f (X k) - f xstar ≤ ε` (`ℕ∞`), characterizations
  `lt_hittingTimeSubopt_iff` and `hittingTimeSubopt_le_iff`, stopping-time property
  `isStoppingTime_hittingTimeSubopt`, and pre-hitting measurability
  `measurableSet_lt_hittingTimeSubopt`;
- `logProgress` (`Z_k`, eq. (23)) and `logProgressTarget` (`Z_ε`, eq. (24));
- Signed step-size level `stepLevel`, upper/lower counters `upCount`/`downCount`, grid identity
  `upCount_grid_eq_log_div`, and telescoping bounds `telescoping_max_stepLevel`,
  `telescoping_min_stepLevel`, and `telescoping_min_stepLevel_gridfree`;
- Truncated stopping time `truncN N M` (`min (N ω) M`), `ENat.toENNReal` supremum bridge, and
  expectation bounds.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_06710

section Definition32

variable {α : Type*}

/-- Suboptimality hitting time `N_ε` (**Definition 3.2**): the first iteration
index `k` at which `f (X k) - f xstar ≤ ε`, valued in `ℕ∞` (`⊤` if never reached). -/
@[expose] noncomputable def hittingTimeSubopt (f : α → ℝ) (xstar : α) (X : ℕ → α) (ε : ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | f (X k) - f xstar ≤ ε})

theorem hittingTimeSubopt_def (f : α → ℝ) (xstar : α) (X : ℕ → α) (ε : ℝ) :
    hittingTimeSubopt f xstar X ε =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | f (X k) - f xstar ≤ ε}) :=
  rfl

/-- Characterization of `(k : ℕ∞) < hittingTimeSubopt f xstar X ε`: strictly more than `k`
iterations are needed iff `ε < f (X j) - f xstar` for every `j ≤ k`. -/
theorem lt_hittingTimeSubopt_iff {f : α → ℝ} {xstar : α} {X : ℕ → α} {ε : ℝ} {k : ℕ} :
    (k : ℕ∞) < hittingTimeSubopt f xstar X ε ↔ ∀ j ≤ k, ε < f (X j) - f xstar := by
  rw [hittingTimeSubopt_def]
  constructor
  · intro hlt j hjk
    by_contra hle; push Not at hle
    have hmem : (j : ℕ∞) ∈ (Nat.cast : ℕ → ℕ∞) '' {i : ℕ | f (X i) - f xstar ≤ ε} :=
      ⟨j, hle, rfl⟩
    exact not_lt_of_ge ((sInf_le hmem).trans (Nat.cast_le.mpr hjk)) hlt
  · intro hall
    refine lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) (le_sInf ?_)
    rintro n ⟨j, hj, rfl⟩
    by_contra hle; push Not at hle
    exact not_lt_of_ge hj (hall j (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hle)))

/-- Pre-hitting optimality gap lower bound: if `(k : ℕ∞) < hittingTimeSubopt f xstar X ε`, then
`ε < f (X k) - f xstar`. -/
theorem subopt_gt_of_lt_hittingTimeSubopt {f : α → ℝ} {xstar : α} {X : ℕ → α} {ε : ℝ} {k : ℕ}
    (hk : (k : ℕ∞) < hittingTimeSubopt f xstar X ε) :
    ε < f (X k) - f xstar :=
  (lt_hittingTimeSubopt_iff.mp hk) k le_rfl

/-- Characterization of `hittingTimeSubopt f xstar X ε ≤ (k : ℕ∞)`: target accuracy `ε` is
reached at some iteration `j ≤ k`. -/
theorem hittingTimeSubopt_le_iff {f : α → ℝ} {xstar : α} {X : ℕ → α} {ε : ℝ} {k : ℕ} :
    hittingTimeSubopt f xstar X ε ≤ (k : ℕ∞) ↔ ∃ j ≤ k, f (X j) - f xstar ≤ ε := by
  rw [← not_lt, lt_hittingTimeSubopt_iff]
  push Not
  rfl

/-- Stopping-time property of `hittingTimeSubopt` under canonical start-of-iteration filtration
indexing (`ℱ k` = history at start of iteration `k`, so `X j` is `ℱ j`-measurable). -/
theorem isStoppingTime_hittingTimeSubopt
    {Ω : Type*} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (ℱ : Filtration ℕ mΩ) {f : α → ℝ} (hf : Measurable f) (xstar : α)
    {X : ℕ → Ω → α} (hX : ∀ j : ℕ, Measurable[ℱ j] (X j)) (ε : ℝ) :
    MeasureTheory.IsStoppingTime ℱ (fun ω ↦ hittingTimeSubopt f xstar (fun j ↦ X j ω) ε) := by
  intro k
  have heq : ⋃ j ∈ Finset.range (k + 1), {ω | f (X j ω) - f xstar ≤ ε} =
      {ω | hittingTimeSubopt f xstar (fun j ↦ X j ω) ε ≤ (k : ℕ∞)} := by
    ext ω
    simp only [mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, mem_ofPred_eq,
      hittingTimeSubopt_le_iff, exists_prop]
  refine MeasurableSet.congr ?_ heq
  refine Finset.measurableSet_biUnion (Finset.range (k + 1)) fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact ((hf.comp ((hX j).mono (ℱ.mono hjk) le_rfl)).sub measurable_const) measurableSet_Iic

/-- Stopping-time pre-hitting measurability of `hittingTimeSubopt`: if `X j` is `ℱ j`-measurable
for all `j : ℕ` and `f` is measurable, then
`{ω | (k : ℕ∞) < hittingTimeSubopt f xstar (fun j ↦ X j ω) ε} ∈ ℱ k`. -/
theorem measurableSet_lt_hittingTimeSubopt
    {Ω : Type*} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (ℱ : Filtration ℕ mΩ) {f : α → ℝ} (hf : Measurable f) (xstar : α)
    {X : ℕ → Ω → α} (hX : ∀ j : ℕ, Measurable[ℱ j] (X j))
    (ε : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k]
      {ω | (k : ℕ∞) < hittingTimeSubopt f xstar (fun j ↦ X j ω) ε} :=
  (isStoppingTime_hittingTimeSubopt ℱ hf xstar hX ε).measurableSet_gt k

/-- Logarithmic progress measure `Z_k = log ((f (X 0) - f xstar) / (f (X k) - f xstar))`
(eq. (23), `main.tex:491-493`). -/
@[expose] noncomputable def logProgress (f : α → ℝ) (xstar : α) (X : ℕ → α) (k : ℕ) : ℝ :=
  Real.log ((f (X 0) - f xstar) / (f (X k) - f xstar))

theorem logProgress_def (f : α → ℝ) (xstar : α) (X : ℕ → α) (k : ℕ) :
    logProgress f xstar X k = Real.log ((f (X 0) - f xstar) / (f (X k) - f xstar)) :=
  rfl

/-- Target logarithmic progress threshold `Z_ε = log ((f x0 - f xstar) / ε)`
(eq. (24), `main.tex:495-497`). -/
@[expose] noncomputable def logProgressTarget (f : α → ℝ) (xstar x0 : α) (ε : ℝ) : ℝ :=
  Real.log ((f x0 - f xstar) / ε)

theorem logProgressTarget_def (f : α → ℝ) (xstar x0 : α) (ε : ℝ) :
    logProgressTarget f xstar x0 ε = Real.log ((f x0 - f xstar) / ε) :=
  rfl

/-- Nonnegativity of `logProgressTarget` when `0 < ε ≤ f x0 - f xstar`. -/
theorem logProgressTarget_nonneg {f : α → ℝ} {xstar x0 : α} {ε : ℝ}
    (hε : 0 < ε) (hle : ε ≤ f x0 - f xstar) :
    0 ≤ logProgressTarget f xstar x0 ε := by
  rw [logProgressTarget_def]
  exact Real.log_nonneg ((one_le_div hε).mpr hle)

/-- At `k = 0`, `logProgress` vanishes whenever `f (X 0) ≠ f xstar`. -/
theorem logProgress_zero {f : α → ℝ} {xstar : α} {X : ℕ → α} (h0 : f (X 0) - f xstar ≠ 0) :
    logProgress f xstar X 0 = 0 := by
  rw [logProgress_def, div_self h0, Real.log_one]

/-- Pre-hitting bound on `logProgress` (line 498): when `0 < ε` and `ε < f (X 0) - f xstar`, for
every `k` strictly before `hittingTimeSubopt f xstar X ε`, we have
`logProgress f xstar X k < logProgressTarget f xstar (X 0) ε`. -/
theorem logProgress_lt_logProgressTarget {f : α → ℝ} {xstar : α} {X : ℕ → α} {ε : ℝ} {k : ℕ}
    (hε : 0 < ε) (h0 : ε < f (X 0) - f xstar)
    (hk : (k : ℕ∞) < hittingTimeSubopt f xstar X ε) :
    logProgress f xstar X k < logProgressTarget f xstar (X 0) ε := by
  have hsub : ε < f (X k) - f xstar := subopt_gt_of_lt_hittingTimeSubopt hk
  have hnum_pos : 0 < f (X 0) - f xstar := lt_trans hε h0
  have hden_pos : 0 < f (X k) - f xstar := lt_trans hε hsub
  have hdiv_pos : 0 < (f (X 0) - f xstar) / (f (X k) - f xstar) := div_pos hnum_pos hden_pos
  have hdiv_lt : (f (X 0) - f xstar) / (f (X k) - f xstar) < (f (X 0) - f xstar) / ε :=
    div_lt_div_of_pos_left hnum_pos hε hsub
  exact Real.log_lt_log hdiv_pos hdiv_lt

end Definition32

section StepSizePotentials

/-- Signed integer step-size level `⌈log (t / t_bar) / log (τ⁻¹)⌉` relative to threshold `t_bar`.
Positive values count steps above `t_bar`, and nonpositive values count steps at or below
`t_bar`. -/
@[expose] noncomputable def stepLevel (τ t_bar t : ℝ) : ℤ :=
  ⌈Real.log (t / t_bar) / Real.log τ⁻¹⌉

theorem stepLevel_def (τ t_bar t : ℝ) :
    stepLevel τ t_bar t = ⌈Real.log (t / t_bar) / Real.log τ⁻¹⌉ :=
  rfl

/-- Nonnegative upper step-level counter `Int.toNat ⌈max (log (t / t_bar) / log (τ⁻¹)) 0⌉`. -/
@[expose] noncomputable def upCount (τ t_bar t : ℝ) : ℕ :=
  Int.toNat ⌈max (Real.log (t / t_bar) / Real.log τ⁻¹) 0⌉

theorem upCount_def (τ t_bar t : ℝ) :
    upCount τ t_bar t = Int.toNat ⌈max (Real.log (t / t_bar) / Real.log τ⁻¹) 0⌉ :=
  rfl

/-- Nonnegative lower step-level counter `Int.toNat ⌈max (log (t_bar / t) / log (τ⁻¹)) 0⌉`. -/
@[expose] noncomputable def downCount (τ t_bar t : ℝ) : ℕ :=
  Int.toNat ⌈max (Real.log (t_bar / t) / Real.log τ⁻¹) 0⌉

theorem downCount_def (τ t_bar t : ℝ) :
    downCount τ t_bar t = Int.toNat ⌈max (Real.log (t_bar / t) / Real.log τ⁻¹) 0⌉ :=
  rfl

private lemma log_inv_pos {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) : 0 < Real.log τ⁻¹ :=
  Real.log_pos ((one_lt_inv₀ hτ0).mpr hτ1)

/-- Integer cast identity `(upCount τ t_bar t : ℤ) = max 0 (stepLevel τ t_bar t)`. -/
theorem upCount_cast_eq_max_stepLevel (τ t_bar t : ℝ) :
    (upCount τ t_bar t : ℤ) = max 0 (stepLevel τ t_bar t) := by
  rw [upCount_def, stepLevel_def]
  set x : ℝ := Real.log (t / t_bar) / Real.log τ⁻¹
  have hceil : ⌈max x 0⌉ = max 0 ⌈x⌉ := by
    rcases le_total x 0 with hle | hge
    · rw [max_eq_right hle, Int.ceil_zero]
      have hceil_le : ⌈x⌉ ≤ 0 := Int.ceil_le.mpr (by exact_mod_cast hle)
      exact (max_eq_left hceil_le).symm
    · rw [max_eq_left hge]
      exact (max_eq_right (Int.ceil_nonneg hge)).symm
  rw [hceil]
  exact Int.toNat_of_nonneg (le_max_left _ _)

/-- Signed floor step-size level `⌊log (t / t_bar) / log (τ⁻¹)⌋` relative to threshold `t_bar`.
Negative values count steps strictly below `t_bar`, and nonnegative values count steps at or above
`t_bar`. -/
@[expose] noncomputable def floorStepLevel (τ t_bar t : ℝ) : ℤ :=
  ⌊Real.log (t / t_bar) / Real.log τ⁻¹⌋

theorem floorStepLevel_def (τ t_bar t : ℝ) :
    floorStepLevel τ t_bar t = ⌊Real.log (t / t_bar) / Real.log τ⁻¹⌋ :=
  rfl

/-- Upper bound `max 0 (-floorStepLevel τ t_bar t) ≤ (downCount τ t_bar t : ℤ)` for positive
`t_bar, t`. -/
theorem max_neg_stepLevel_le_downCount {t_bar t : ℝ} (τ : ℝ)
    (ht_bar : 0 < t_bar) (ht : 0 < t) :
    max 0 (-floorStepLevel τ t_bar t) ≤ (downCount τ t_bar t : ℤ) := by
  rw [downCount_def, floorStepLevel_def]
  have hnonneg : (0 : ℤ) ≤ ⌈max (Real.log (t_bar / t) / Real.log τ⁻¹) 0⌉ :=
    Int.ceil_nonneg (le_max_right _ _)
  rw [Int.toNat_of_nonneg hnonneg]
  refine max_le hnonneg ?_
  have hlog : Real.log (t_bar / t) = -Real.log (t / t_bar) := by
    rw [Real.log_div ht_bar.ne' ht.ne', Real.log_div ht.ne' ht_bar.ne']
    ring
  set x : ℝ := Real.log (t / t_bar) / Real.log τ⁻¹
  have hneg_eq : -⌊x⌋ = ⌈-x⌉ := Int.ceil_neg.symm
  rw [hneg_eq]
  refine Int.ceil_mono ?_
  dsimp only [x]
  rw [← neg_div, ← hlog]
  exact le_max_left _ _

/-- Vanishing of `max 0 (-floorStepLevel τ t_bar t)` when `t_bar ≤ t`. -/
theorem max_neg_stepLevel_eq_zero_of_ge {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (hge : t_bar ≤ t) :
    max 0 (-floorStepLevel τ t_bar t) = 0 := by
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  have hdiv : 1 ≤ t / t_bar := (one_le_div ht_bar).mpr hge
  have hlog : 0 ≤ Real.log (t / t_bar) := Real.log_nonneg hdiv
  have hnonneg : (0 : ℤ) ≤ floorStepLevel τ t_bar t :=
    Int.floor_nonneg.mpr (div_nonneg hlog hL.le)
  exact max_eq_left (Int.neg_nonpos_of_nonneg hnonneg)

/-- Vanishing of `downCount τ t_bar t` when `t_bar ≤ t`. -/
theorem downCount_eq_zero_of_ge {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (hge : t_bar ≤ t) :
    downCount τ t_bar t = 0 := by
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  have ht : 0 < t := lt_of_lt_of_le ht_bar hge
  have hlog : Real.log (t_bar / t) ≤ 0 :=
    Real.log_nonpos (div_pos ht_bar ht).le ((div_le_one ht).mpr hge)
  have hquot : Real.log (t_bar / t) / Real.log τ⁻¹ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hlog hL.le
  rw [downCount_def, max_eq_right hquot, Int.ceil_zero, Int.toNat_zero]

/-- On the canonical initial grid `t_0 = τ⁻¹ ^ m₀ * t_bar`, `upCount τ t_bar t_0` equals
`log (t_bar / t_0) / log τ` (and equals `m₀`). -/
theorem upCount_grid_eq_log_div {τ t_bar : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (ht_bar : 0 < t_bar) (m₀ : ℕ) :
    let t_0 := τ⁻¹ ^ m₀ * t_bar
    (upCount τ t_bar t_0 : ℝ) = Real.log (t_bar / t_0) / Real.log τ := by
  intro t_0
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  have hdiv : t_0 / t_bar = τ⁻¹ ^ m₀ := mul_div_cancel_right₀ _ ht_bar.ne'
  have hlog1 : Real.log (t_0 / t_bar) / Real.log τ⁻¹ = (m₀ : ℝ) := by
    rw [hdiv, Real.log_pow, mul_div_cancel_right₀ _ hL.ne']
  have hup : (upCount τ t_bar t_0 : ℝ) = (m₀ : ℝ) := by
    have hcast : (upCount τ t_bar t_0 : ℤ) = (m₀ : ℤ) := by
      rw [upCount_cast_eq_max_stepLevel, stepLevel_def, hlog1, Int.ceil_natCast]
      exact max_eq_right (Nat.cast_nonneg m₀)
    exact_mod_cast hcast
  have hdiv2 : t_bar / t_0 = τ ^ m₀ := by
    rw [show t_0 = τ⁻¹ ^ m₀ * t_bar from rfl, div_mul_eq_div_div_swap, div_self ht_bar.ne',
      one_div, inv_pow, inv_inv]
  have hlog2 : Real.log (t_bar / t_0) / Real.log τ = (m₀ : ℝ) := by
    have hτ_ne : Real.log τ ≠ 0 := (Real.log_neg hτ0 hτ1).ne
    rw [hdiv2, Real.log_pow, mul_div_cancel_right₀ _ hτ_ne]
  rw [hup, hlog2]

private lemma floorStepLevel_nonneg_of_ge {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (hge : t_bar ≤ t) :
    0 ≤ floorStepLevel τ t_bar t := by
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  rw [floorStepLevel_def]
  exact Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg ((one_le_div ht_bar).mpr hge)) hL.le)

private lemma floorStepLevel_lt_zero_of_lt {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (ht : 0 < t) (hlt : t < t_bar) :
    floorStepLevel τ t_bar t < 0 := by
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  rw [floorStepLevel_def, Int.floor_lt, Int.cast_zero]
  exact div_neg_of_neg_of_pos (Real.log_neg (div_pos ht ht_bar) ((div_lt_one ht_bar).mpr hlt)) hL

private lemma floorStepLevel_mul_inv {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (ht : 0 < t) :
    floorStepLevel τ t_bar (τ⁻¹ * t) = floorStepLevel τ t_bar t + 1 := by
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  rw [floorStepLevel_def, floorStepLevel_def]
  have hmul : τ⁻¹ * t / t_bar = τ⁻¹ * (t / t_bar) := mul_div_assoc _ _ _
  have hlog : Real.log (τ⁻¹ * t / t_bar) / Real.log τ⁻¹ =
      Real.log (t / t_bar) / Real.log τ⁻¹ + 1 := by
    rw [hmul, Real.log_mul (inv_ne_zero hτ0.ne') (div_pos ht ht_bar).ne',
      add_div, div_self hL.ne', add_comm]
  rw [hlog, Int.floor_add_one]

private lemma floorStepLevel_mul {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (ht : 0 < t) :
    floorStepLevel τ t_bar (τ * t) = floorStepLevel τ t_bar t - 1 := by
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  rw [floorStepLevel_def, floorStepLevel_def]
  have hmul : τ * t / t_bar = τ * (t / t_bar) := mul_div_assoc _ _ _
  have hinv : Real.log τ = -Real.log τ⁻¹ := by rw [Real.log_inv, neg_neg]
  have hlog : Real.log (τ * t / t_bar) / Real.log τ⁻¹ =
      Real.log (t / t_bar) / Real.log τ⁻¹ - 1 := by
    rw [hmul, Real.log_mul hτ0.ne' (div_pos ht ht_bar).ne', hinv,
      add_div, neg_div, div_self hL.ne']
    ring
  rw [hlog, sub_eq_add_neg, ← Int.cast_one, ← Int.cast_neg, Int.floor_add_intCast]
  simp [sub_eq_add_neg]

private lemma stepLevel_le_zero_iff {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (ht : 0 < t) :
    stepLevel τ t_bar t ≤ 0 ↔ t ≤ t_bar := by
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  rw [stepLevel_def, Int.ceil_le, Int.cast_zero]
  constructor
  · intro hdiv
    have hlog : Real.log (t / t_bar) ≤ 0 := by
      by_contra hgt
      push Not at hgt
      exact not_le_of_gt (div_pos hgt hL) hdiv
    exact (div_le_one ht_bar).mp ((Real.log_nonpos_iff (div_pos ht ht_bar).le).mp hlog)
  · intro hle
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (div_nonneg ht.le ht_bar.le) ((div_le_one ht_bar).mpr hle)) hL.le

private lemma one_le_stepLevel_iff {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (ht : 0 < t) :
    1 ≤ stepLevel τ t_bar t ↔ t_bar < t := by
  have hiff := stepLevel_le_zero_iff hτ0 hτ1 ht_bar ht
  have h1 : 1 ≤ stepLevel τ t_bar t ↔ ¬ stepLevel τ t_bar t ≤ 0 := by omega
  rw [h1, hiff, not_le]

private lemma stepLevel_mul_inv {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (ht : 0 < t) :
    stepLevel τ t_bar (τ⁻¹ * t) = stepLevel τ t_bar t + 1 := by
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  rw [stepLevel_def, stepLevel_def]
  have hmul : τ⁻¹ * t / t_bar = τ⁻¹ * (t / t_bar) := mul_div_assoc _ _ _
  have hlog : Real.log (τ⁻¹ * t / t_bar) / Real.log τ⁻¹ =
      Real.log (t / t_bar) / Real.log τ⁻¹ + 1 := by
    rw [hmul, Real.log_mul (inv_ne_zero hτ0.ne') (div_pos ht ht_bar).ne',
      add_div, div_self hL.ne', add_comm]
  rw [hlog, Int.ceil_add_one]

private lemma stepLevel_mul {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (ht : 0 < t) :
    stepLevel τ t_bar (τ * t) = stepLevel τ t_bar t - 1 := by
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  rw [stepLevel_def, stepLevel_def]
  have hmul : τ * t / t_bar = τ * (t / t_bar) := mul_div_assoc _ _ _
  have hinv : Real.log τ = -Real.log τ⁻¹ := by rw [Real.log_inv, neg_neg]
  have hlog : Real.log (τ * t / t_bar) / Real.log τ⁻¹ =
      Real.log (t / t_bar) / Real.log τ⁻¹ - 1 := by
    rw [hmul, Real.log_mul hτ0.ne' (div_pos ht ht_bar).ne', hinv,
      add_div, neg_div, div_self hL.ne']
    ring
  rw [hlog, sub_eq_add_neg, ← Int.cast_one, ← Int.cast_neg, Int.ceil_add_intCast]
  simp [sub_eq_add_neg]

private lemma stepLevel_mono {τ t_bar t₁ t₂ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    stepLevel τ t_bar t₁ ≤ stepLevel τ t_bar t₂ := by
  have hL : 0 < Real.log τ⁻¹ := log_inv_pos hτ0 hτ1
  rw [stepLevel_def, stepLevel_def]
  refine Int.ceil_mono (div_le_div_of_nonneg_right ?_ hL.le)
  exact Real.log_le_log (div_pos ht₁ ht_bar) (div_le_div_of_nonneg_right hle ht_bar.le)

/-- Telescoping upper potential bound over `m` steps:
`#{k < m | ¬ S k ∧ t_bar < T k} ≤ max 0 (stepLevel τ t_bar (T 0)) + #{k < m | S k}`. -/
theorem telescoping_max_stepLevel
    {τ t_bar t_max : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar)
    (ht_bar_le : t_bar ≤ τ * t_max)
    {T : ℕ → ℝ} {S : ℕ → Prop} [DecidablePred S] {m : ℕ}
    (hT_pos : ∀ k < m, 0 < T k)
    (hT_succ : ∀ k < m, T (k + 1) = if S k then min t_max (τ⁻¹ * T k) else τ * T k) :
    (((Finset.range m).filter (fun k ↦ ¬ S k ∧ t_bar < T k)).card : ℤ) ≤
      max 0 (stepLevel τ t_bar (T 0)) +
        (((Finset.range m).filter (fun k ↦ S k)).card : ℤ) := by
  classical
  have ht_max_pos : 0 < t_max :=
    pos_of_mul_pos_right (lt_of_lt_of_le ht_bar ht_bar_le) hτ0.le
  have hstep : ∀ k ∈ Finset.range m,
      max 0 (stepLevel τ t_bar (T (k + 1))) - max 0 (stepLevel τ t_bar (T k)) ≤
        (if S k then (1 : ℤ) else 0) - (if ¬ S k ∧ t_bar < T k then 1 else 0) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hTk : 0 < T k := hT_pos k hkm
    have hsucc := hT_succ k hkm
    by_cases hSk : S k
    · simp only [hSk, ↓reduceIte] at hsucc
      have hT1_pos : 0 < T (k + 1) := by
        rw [hsucc]
        exact lt_min ht_max_pos (mul_pos (inv_pos.mpr hτ0) hTk)
      have hle_inv : T (k + 1) ≤ τ⁻¹ * T k := by rw [hsucc]; exact min_le_right _ _
      have hw_le : stepLevel τ t_bar (T (k + 1)) ≤ stepLevel τ t_bar (T k) + 1 :=
        (stepLevel_mono hτ0 hτ1 ht_bar hT1_pos hle_inv).trans_eq
          (stepLevel_mul_inv hτ0 hτ1 ht_bar hTk)
      simp only [hSk, ↓reduceIte, not_true_eq_false, false_and, sub_zero]
      omega
    · simp only [hSk, ↓reduceIte] at hsucc
      have hw_eq : stepLevel τ t_bar (T (k + 1)) = stepLevel τ t_bar (T k) - 1 := by
        rw [hsucc]; exact stepLevel_mul hτ0 hτ1 ht_bar hTk
      by_cases hgt : t_bar < T k
      · have h1 : 1 ≤ stepLevel τ t_bar (T k) :=
          (one_le_stepLevel_iff hτ0 hτ1 ht_bar hTk).mpr hgt
        have hcond : ¬ S k ∧ t_bar < T k := ⟨hSk, hgt⟩
        simp only [hSk, ↓reduceIte, hcond]
        omega
      · have hle0 : stepLevel τ t_bar (T k) ≤ 0 :=
          (stepLevel_le_zero_iff hτ0 hτ1 ht_bar hTk).mpr (not_lt.mp hgt)
        have hle1 : stepLevel τ t_bar (T (k + 1)) ≤ 0 := by omega
        simp only [hSk, ↓reduceIte, hgt, and_false, max_eq_left hle0, max_eq_left hle1, sub_self,
          le_refl]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun k ↦ max 0 (stepLevel τ t_bar (T k))) m,
    Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_boole] at hsum
  have hnonneg : (0 : ℤ) ≤ max 0 (stepLevel τ t_bar (T m)) := le_max_left _ _
  linarith

/-- Grid-free variant of `telescoping_max_stepLevel` requiring only `0 < t_max`. -/
theorem telescoping_max_stepLevel_of_pos
    {τ t_bar t_max : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar)
    (ht_max : 0 < t_max)
    {T : ℕ → ℝ} {S : ℕ → Prop} [DecidablePred S] {m : ℕ}
    (hT_pos : ∀ k < m, 0 < T k)
    (hT_succ : ∀ k < m, T (k + 1) = if S k then min t_max (τ⁻¹ * T k) else τ * T k) :
    (((Finset.range m).filter (fun k ↦ ¬ S k ∧ t_bar < T k)).card : ℤ) ≤
      max 0 (stepLevel τ t_bar (T 0)) +
        (((Finset.range m).filter (fun k ↦ S k)).card : ℤ) := by
  classical
  have hstep : ∀ k ∈ Finset.range m,
      max 0 (stepLevel τ t_bar (T (k + 1))) - max 0 (stepLevel τ t_bar (T k)) ≤
        (if S k then (1 : ℤ) else 0) - (if ¬ S k ∧ t_bar < T k then 1 else 0) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hTk : 0 < T k := hT_pos k hkm
    have hsucc := hT_succ k hkm
    by_cases hSk : S k
    · simp only [hSk, ↓reduceIte] at hsucc
      have hT1_pos : 0 < T (k + 1) := by
        rw [hsucc]; exact lt_min ht_max (mul_pos (inv_pos.mpr hτ0) hTk)
      have hle_inv : T (k + 1) ≤ τ⁻¹ * T k := by rw [hsucc]; exact min_le_right _ _
      have hw_le : stepLevel τ t_bar (T (k + 1)) ≤ stepLevel τ t_bar (T k) + 1 :=
        (stepLevel_mono hτ0 hτ1 ht_bar hT1_pos hle_inv).trans_eq
          (stepLevel_mul_inv hτ0 hτ1 ht_bar hTk)
      simp only [hSk, ↓reduceIte, not_true_eq_false, false_and, sub_zero]
      omega
    · simp only [hSk, ↓reduceIte] at hsucc
      have hw_eq : stepLevel τ t_bar (T (k + 1)) = stepLevel τ t_bar (T k) - 1 := by
        rw [hsucc]; exact stepLevel_mul hτ0 hτ1 ht_bar hTk
      by_cases hgt : t_bar < T k
      · have h1 : 1 ≤ stepLevel τ t_bar (T k) :=
          (one_le_stepLevel_iff hτ0 hτ1 ht_bar hTk).mpr hgt
        have hcond : ¬ S k ∧ t_bar < T k := ⟨hSk, hgt⟩
        simp only [hSk, ↓reduceIte, hcond]
        omega
      · have hle0 : stepLevel τ t_bar (T k) ≤ 0 :=
          (stepLevel_le_zero_iff hτ0 hτ1 ht_bar hTk).mpr (not_lt.mp hgt)
        have hle1 : stepLevel τ t_bar (T (k + 1)) ≤ 0 := by omega
        simp only [hSk, ↓reduceIte, hgt, and_false, max_eq_left hle0, max_eq_left hle1, sub_self,
          le_refl]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun k ↦ max 0 (stepLevel τ t_bar (T k))) m,
    Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_boole] at hsum
  have hnonneg : (0 : ℤ) ≤ max 0 (stepLevel τ t_bar (T m)) := le_max_left _ _
  linarith

private def OnStepGrid (τ t_bar t : ℝ) : Prop :=
  ∃ j : ℤ, t = τ⁻¹ ^ j * t_bar

private lemma onStepGrid_succ {τ t_bar t_max t : ℝ} (hτ0 : 0 < τ)
    (hmax : OnStepGrid τ t_bar t_max) (hgrid : OnStepGrid τ t_bar t) (S : Prop) [Decidable S] :
    OnStepGrid τ t_bar (if S then min t_max (τ⁻¹ * t) else τ * t) := by
  by_cases hS : S
  · simp only [hS, ↓reduceIte]
    rcases le_total t_max (τ⁻¹ * t) with hle | hge
    · rw [min_eq_left hle]
      exact hmax
    · rw [min_eq_right hge]
      obtain ⟨j, rfl⟩ := hgrid
      refine ⟨j + 1, ?_⟩
      rw [zpow_add₀ (inv_ne_zero hτ0.ne'), zpow_one, mul_comm (τ⁻¹ ^ j) τ⁻¹, mul_assoc]
  · simp only [hS, ↓reduceIte]
    obtain ⟨j, rfl⟩ := hgrid
    refine ⟨j - 1, ?_⟩
    rw [sub_eq_add_neg, zpow_add₀ (inv_ne_zero hτ0.ne'), zpow_neg_one, inv_inv,
      mul_comm (τ⁻¹ ^ j) τ, mul_assoc]

/-- Telescoping lower potential bound over `m` steps on the `τ⁻¹`-grid:
`#{k < m | S k ∧ T k < t_bar} - #{k < m | ¬ S k ∧ T k ≤ t_bar} ≤
max 0 (-floorStepLevel τ t_bar (T 0))`. -/
theorem telescoping_min_stepLevel
    {τ t_bar t_max : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar)
    (ht_bar_le : t_bar ≤ τ * t_max)
    {T : ℕ → ℝ} {S : ℕ → Prop} [DecidablePred S] {m : ℕ}
    (hT0_grid : ∃ m₀ : ℤ, T 0 = τ⁻¹ ^ m₀ * t_bar)
    (ht_max_grid : ∃ m_max : ℤ, t_max = τ⁻¹ ^ m_max * t_bar)
    (hT_pos : ∀ k < m, 0 < T k)
    (hT_succ : ∀ k < m, T (k + 1) = if S k then min t_max (τ⁻¹ * T k) else τ * T k) :
    (((Finset.range m).filter (fun k ↦ S k ∧ T k < t_bar)).card : ℤ) -
      (((Finset.range m).filter (fun k ↦ ¬ S k ∧ T k ≤ t_bar)).card : ℤ) ≤
      max 0 (-floorStepLevel τ t_bar (T 0)) := by
  classical
  have ht_max_pos : 0 < t_max :=
    pos_of_mul_pos_right (lt_of_lt_of_le ht_bar ht_bar_le) hτ0.le
  have hT_grid : ∀ k ≤ m, OnStepGrid τ t_bar (T k) := by
    intro k
    induction k with
    | zero => intro _; exact hT0_grid
    | succ k ih =>
      intro hk
      rw [hT_succ k (Nat.lt_of_succ_le hk)]
      exact onStepGrid_succ hτ0 ht_max_grid (ih (Nat.le_of_succ_le hk)) (S k)
  have hstep : ∀ k ∈ Finset.range m,
      (if S k ∧ T k < t_bar then (1 : ℤ) else 0) -
        (if ¬ S k ∧ T k ≤ t_bar then 1 else 0) ≤
        min 0 (floorStepLevel τ t_bar (T (k + 1))) - min 0 (floorStepLevel τ t_bar (T k)) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hTk : 0 < T k := hT_pos k hkm
    have hsucc := hT_succ k hkm
    by_cases hSk : S k
    · simp only [hSk, ↓reduceIte] at hsucc
      by_cases hlt : T k < t_bar
      · have hmul_le : τ⁻¹ * T k ≤ t_max := by
          have h1 : τ⁻¹ * T k ≤ τ⁻¹ * t_bar :=
            mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hτ0.le)
          have h2 : τ⁻¹ * t_bar ≤ t_max := (inv_mul_le_iff₀ hτ0).mpr ht_bar_le
          exact h1.trans h2
        have hT1_eq : T (k + 1) = τ⁻¹ * T k := by rw [hsucc, min_eq_right hmul_le]
        have hw_eq : floorStepLevel τ t_bar (T (k + 1)) = floorStepLevel τ t_bar (T k) + 1 := by
          rw [hT1_eq]; exact floorStepLevel_mul_inv hτ0 hτ1 ht_bar hTk
        have hlt0 : floorStepLevel τ t_bar (T k) < 0 :=
          floorStepLevel_lt_zero_of_lt hτ0 hτ1 ht_bar hTk hlt
        have hle1 : floorStepLevel τ t_bar (T (k + 1)) ≤ 0 := by omega
        have hcond : S k ∧ T k < t_bar := ⟨hSk, hlt⟩
        simp only [hcond, ↓reduceIte, not_true_eq_false, false_and,
          min_eq_right hlt0.le, min_eq_right hle1]
        omega
      · have hge : t_bar ≤ T k := not_lt.mp hlt
        have hT1_ge : t_bar ≤ T (k + 1) := by
          rw [hsucc]
          refine le_min (le_trans ht_bar_le ?_) ?_
          · exact mul_le_of_le_one_left ht_max_pos.le hτ1.le
          · have hinv1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ0).mpr hτ1.le
            nlinarith
        have hw0 : 0 ≤ floorStepLevel τ t_bar (T k) :=
          floorStepLevel_nonneg_of_ge hτ0 hτ1 ht_bar hge
        have hw1 : 0 ≤ floorStepLevel τ t_bar (T (k + 1)) :=
          floorStepLevel_nonneg_of_ge hτ0 hτ1 ht_bar hT1_ge
        simp only [hSk, hlt, and_false, ↓reduceIte, not_true_eq_false, false_and,
          min_eq_left hw0, min_eq_left hw1, sub_self, le_refl]
    · simp only [hSk, ↓reduceIte] at hsucc
      have hw_eq : floorStepLevel τ t_bar (T (k + 1)) = floorStepLevel τ t_bar (T k) - 1 := by
        rw [hsucc]; exact floorStepLevel_mul hτ0 hτ1 ht_bar hTk
      by_cases hle : T k ≤ t_bar
      · have hle0 : floorStepLevel τ t_bar (T k) ≤ 0 := by
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact (floorStepLevel_lt_zero_of_lt hτ0 hτ1 ht_bar hTk hlt).le
          · simp [floorStepLevel_def]
        have hle1 : floorStepLevel τ t_bar (T (k + 1)) ≤ 0 := by omega
        have hcond2 : ¬ S k ∧ T k ≤ t_bar := ⟨hSk, hle⟩
        rw [min_eq_right hle0, min_eq_right hle1, hw_eq]
        simp [hSk, hcond2]
      · have hgt : t_bar < T k := not_le.mp hle
        obtain ⟨j, hj⟩ := hT_grid k hkm.le
        have h1_lt : 1 < τ⁻¹ ^ j := by
          have hmul : 1 * t_bar < τ⁻¹ ^ j * t_bar := by simpa [hj] using hgt
          exact lt_of_mul_lt_mul_right hmul ht_bar.le
        have hj_pos : 0 < j := by
          by_contra hj_le
          push Not at hj_le
          have hpow_le : τ⁻¹ ^ j ≤ 1 :=
            zpow_le_one_of_nonpos₀ ((one_lt_inv₀ hτ0).mpr hτ1).le hj_le
          linarith
        have hj1_nonneg : 0 ≤ j - 1 := by omega
        have hT1_ge : t_bar ≤ T (k + 1) := by
          have hpow_eq : τ * (τ⁻¹ ^ j * t_bar) = τ⁻¹ ^ (j - 1) * t_bar := by
            rw [sub_eq_add_neg, zpow_add₀ (inv_ne_zero hτ0.ne'), zpow_neg_one, inv_inv]
            ring
          rw [hsucc, hj, hpow_eq]
          have hpow_ge : 1 ≤ τ⁻¹ ^ (j - 1) :=
            one_le_zpow₀ ((one_lt_inv₀ hτ0).mpr hτ1).le hj1_nonneg
          nlinarith
        have hw0 : 0 ≤ floorStepLevel τ t_bar (T k) :=
          floorStepLevel_nonneg_of_ge hτ0 hτ1 ht_bar hgt.le
        have hw1 : 0 ≤ floorStepLevel τ t_bar (T (k + 1)) :=
          floorStepLevel_nonneg_of_ge hτ0 hτ1 ht_bar hT1_ge
        simp only [hSk, false_and, ↓reduceIte, hle, and_false,
          min_eq_left hw0, min_eq_left hw1, sub_self, le_refl]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun k ↦ min 0 (floorStepLevel τ t_bar (T k))) m,
    Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_boole] at hsum
  have hnonpos : min 0 (floorStepLevel τ t_bar (T m)) ≤ 0 := min_le_left _ _
  have hmax : -min 0 (floorStepLevel τ t_bar (T 0)) ≤ max 0 (-floorStepLevel τ t_bar (T 0)) := by
    omega
  linarith

private lemma stepLevel_le_neg_one_iff {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (ht : 0 < t) :
    stepLevel τ t_bar t ≤ -1 ↔ t ≤ τ * t_bar := by
  have hmul := stepLevel_mul_inv hτ0 hτ1 ht_bar ht
  have hle := stepLevel_le_zero_iff hτ0 hτ1 ht_bar (mul_pos (inv_pos.mpr hτ0) ht)
  rw [hmul] at hle
  constructor
  · intro h
    have h1 : τ⁻¹ * t ≤ t_bar := hle.mp (by omega)
    have h2 := mul_le_mul_of_nonneg_left h1 hτ0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hτ0.ne', one_mul] at h2
  · intro h
    have h1 : τ⁻¹ * t ≤ t_bar := by
      have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hτ0.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hτ0.ne', one_mul] at h2
    have h2 := hle.mpr h1
    omega

/-- Vanishing of `max 0 (-stepLevel τ t_bar t)` whenever `τ * t_bar < t` (in particular for
`t_bar ≤ t`). -/
theorem max_neg_stepLevel_eq_zero_of_mul_lt {τ t_bar t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar) (hlt : τ * t_bar < t) :
    max 0 (-stepLevel τ t_bar t) = 0 := by
  have ht : 0 < t := lt_trans (mul_pos hτ0 ht_bar) hlt
  have hnot : ¬ stepLevel τ t_bar t ≤ -1 := by
    rw [stepLevel_le_neg_one_iff hτ0 hτ1 ht_bar ht]
    exact not_le.mpr hlt
  have h0 : 0 ≤ stepLevel τ t_bar t := by omega
  omega

/-- Grid-free telescoping lower potential bound over `m` steps requiring only `t_bar ≤ t_max`:
`#{k < m | S k ∧ T k ≤ τ * t_bar} - #{k < m | ¬ S k ∧ T k ≤ t_bar} ≤
max 0 (-stepLevel τ t_bar (T 0))`. -/
theorem telescoping_min_stepLevel_gridfree
    {τ t_bar t_max : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (ht_bar : 0 < t_bar)
    (ht_bar_le_max : t_bar ≤ t_max)
    {T : ℕ → ℝ} {S : ℕ → Prop} [DecidablePred S] {m : ℕ}
    (hT_pos : ∀ k < m, 0 < T k)
    (hT_succ : ∀ k < m, T (k + 1) = if S k then min t_max (τ⁻¹ * T k) else τ * T k) :
    (((Finset.range m).filter (fun k ↦ S k ∧ T k ≤ τ * t_bar)).card : ℤ) -
      (((Finset.range m).filter (fun k ↦ ¬ S k ∧ T k ≤ t_bar)).card : ℤ) ≤
      max 0 (-stepLevel τ t_bar (T 0)) := by
  classical
  have hstep : ∀ k ∈ Finset.range m,
      (if S k ∧ T k ≤ τ * t_bar then (1 : ℤ) else 0) -
        (if ¬ S k ∧ T k ≤ t_bar then 1 else 0) ≤
        min 0 (stepLevel τ t_bar (T (k + 1))) - min 0 (stepLevel τ t_bar (T k)) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    have hTk : 0 < T k := hT_pos k hkm
    have hsucc := hT_succ k hkm
    by_cases hSk : S k
    · simp only [hSk, ↓reduceIte] at hsucc
      by_cases hle : T k ≤ τ * t_bar
      · have hmul_le : τ⁻¹ * T k ≤ t_max := by
          have h1 : τ⁻¹ * T k ≤ t_bar := by
            have h2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hτ0.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hτ0.ne', one_mul] at h2
          exact h1.trans ht_bar_le_max
        have hT1_eq : T (k + 1) = τ⁻¹ * T k := by rw [hsucc, min_eq_right hmul_le]
        have hw_eq : stepLevel τ t_bar (T (k + 1)) = stepLevel τ t_bar (T k) + 1 := by
          rw [hT1_eq]; exact stepLevel_mul_inv hτ0 hτ1 ht_bar hTk
        have hle1 : stepLevel τ t_bar (T k) ≤ -1 :=
          (stepLevel_le_neg_one_iff hτ0 hτ1 ht_bar hTk).mpr hle
        have hcond : S k ∧ T k ≤ τ * t_bar := ⟨hSk, hle⟩
        simp only [hcond, ↓reduceIte, not_true_eq_false, false_and]
        omega
      · have hgt : τ * t_bar < T k := not_le.mp hle
        have hw0 : 0 ≤ stepLevel τ t_bar (T k) := by
          have hnot : ¬ stepLevel τ t_bar (T k) ≤ -1 := by
            rw [stepLevel_le_neg_one_iff hτ0 hτ1 ht_bar hTk]; exact hle
          omega
        have hT1_gt : τ * t_bar < T (k + 1) := by
          rw [hsucc]
          refine lt_min (lt_of_lt_of_le (by nlinarith) ht_bar_le_max) ?_
          have h1 : T k < τ⁻¹ * T k :=
            lt_mul_left hTk ((one_lt_inv₀ hτ0).mpr hτ1)
          exact hgt.trans h1
        have hw1 : 0 ≤ stepLevel τ t_bar (T (k + 1)) := by
          have hT1_pos : 0 < T (k + 1) := lt_trans (mul_pos hτ0 ht_bar) hT1_gt
          have hnot : ¬ stepLevel τ t_bar (T (k + 1)) ≤ -1 := by
            rw [stepLevel_le_neg_one_iff hτ0 hτ1 ht_bar hT1_pos]; exact not_le.mpr hT1_gt
          omega
        simp only [hSk, hle, and_false, ↓reduceIte, not_true_eq_false, false_and,
          min_eq_left hw0, min_eq_left hw1, sub_self, le_refl]
    · simp only [hSk, ↓reduceIte] at hsucc
      have hw_eq : stepLevel τ t_bar (T (k + 1)) = stepLevel τ t_bar (T k) - 1 := by
        rw [hsucc]; exact stepLevel_mul hτ0 hτ1 ht_bar hTk
      by_cases hle : T k ≤ t_bar
      · have hle0 : stepLevel τ t_bar (T k) ≤ 0 :=
          (stepLevel_le_zero_iff hτ0 hτ1 ht_bar hTk).mpr hle
        have hle1 : stepLevel τ t_bar (T (k + 1)) ≤ 0 := by omega
        have hcond2 : ¬ S k ∧ T k ≤ t_bar := ⟨hSk, hle⟩
        rw [min_eq_right hle0, min_eq_right hle1, hw_eq]
        simp [hSk, hcond2]
      · have hgt : t_bar < T k := not_le.mp hle
        have h1 : 1 ≤ stepLevel τ t_bar (T k) :=
          (one_le_stepLevel_iff hτ0 hτ1 ht_bar hTk).mpr hgt
        have hw1 : 0 ≤ stepLevel τ t_bar (T (k + 1)) := by omega
        simp only [hSk, false_and, ↓reduceIte, hle, and_false,
          min_eq_left (by omega : 0 ≤ stepLevel τ t_bar (T k)), min_eq_left hw1, sub_self, le_refl]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub (fun k ↦ min 0 (stepLevel τ t_bar (T k))) m,
    Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_boole] at hsum
  have hnonpos : min 0 (stepLevel τ t_bar (T m)) ≤ 0 := min_le_left _ _
  have hmax : -min 0 (stepLevel τ t_bar (T 0)) ≤ max 0 (-stepLevel τ t_bar (T 0)) := by omega
  linarith

end StepSizePotentials

section TruncatedStoppingTime

/-- Truncated stopping time `min (N ω) M` as a natural number. -/
@[expose] noncomputable def truncN {Ω : Type*} (N : Ω → ℕ∞) (M : ℕ) (ω : Ω) : ℕ :=
  (min (N ω) (M : ℕ∞)).toNat

theorem truncN_def {Ω : Type*} (N : Ω → ℕ∞) (M : ℕ) (ω : Ω) :
    truncN N M ω = (min (N ω) (M : ℕ∞)).toNat :=
  rfl

/-- Upper bound `truncN N M ω ≤ M`. -/
theorem truncN_le {Ω : Type*} (N : Ω → ℕ∞) (M : ℕ) (ω : Ω) :
    truncN N M ω ≤ M := by
  rw [truncN_def]
  have hne : min (N ω) (M : ℕ∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top M) (min_le_right _ _)
  exact ENat.natCast_le_natCast.mp ((ENat.natCast_toNat hne).symm ▸ min_le_right _ _)

/-- Characterization of `k < truncN N M ω` when `k < M`. -/
theorem lt_truncN_iff {Ω : Type*} {N : Ω → ℕ∞} {M : ℕ} {ω : Ω} {k : ℕ} (hk : k < M) :
    k < truncN N M ω ↔ (k : ℕ∞) < N ω := by
  rw [truncN_def]
  have hne : min (N ω) (M : ℕ∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top M) (min_le_right _ _)
  rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat hne, lt_min_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ENat.natCast_lt_natCast.mpr hk⟩⟩

/-- Monotonicity of `M ↦ (truncN N M ω : ℝ≥0∞)`. -/
theorem truncN_mono {Ω : Type*} (N : Ω → ℕ∞) :
    Monotone (fun M ω ↦ (truncN N M ω : ℝ≥0∞)) := by
  intro M₁ M₂ hM ω
  exact Nat.cast_le.mpr (ENat.toNat_le_toNat (min_le_min_left _ (Nat.cast_le.mpr hM))
    (ne_top_of_le_ne_top (ENat.natCast_ne_top M₂) (min_le_right _ _)))

/-- Supremum domination `((N ω).toNat : ℝ≥0∞) ≤ ⨆ M : ℕ, (truncN N M ω : ℝ≥0∞)`. -/
theorem toNat_le_iSup_truncN {Ω : Type*} (N : Ω → ℕ∞) (ω : Ω) :
    ((N ω).toNat : ℝ≥0∞) ≤ ⨆ M : ℕ, (truncN N M ω : ℝ≥0∞) := by
  cases hN : N ω with
  | top => simp
  | coe n =>
    have htr : truncN N n ω = n := by simp [truncN_def, hN]
    exact htr ▸ le_iSup (fun M ↦ (truncN N M ω : ℝ≥0∞)) n

/-- Exact supremum identity `(⨆ M : ℕ, (truncN N M ω : ℝ≥0∞)) = ENat.toENNReal (N ω)`. -/
theorem iSup_truncN_eq_toENNReal {Ω : Type*} (N : Ω → ℕ∞) (ω : Ω) :
    (⨆ M : ℕ, (truncN N M ω : ℝ≥0∞)) = ENat.toENNReal (N ω) := by
  cases hN : N ω with
  | top =>
    have htr : ∀ M : ℕ, (truncN N M ω : ℝ≥0∞) = (M : ℝ≥0∞) := fun M ↦ by
      simp [truncN_def, hN]
    simp_rw [htr, ENNReal.iSup_natCast, ENat.toENNReal_top]
  | coe n =>
    rw [ENat.toENNReal_coe]
    refine le_antisymm (iSup_le fun M ↦ Nat.cast_le.mpr ?_)
      ((by simp [truncN_def, hN] : truncN N n ω = n) ▸
        le_iSup (fun M ↦ (truncN N M ω : ℝ≥0∞)) n)
    rw [truncN_def, hN]
    simpa using ENat.toNat_le_toNat (min_le_left _ _) (ENat.natCast_ne_top n)

/-- Domination of `ENat.toNat` by `ENat.toENNReal` (strict at `⊤` where `0 < ⊤`). -/
theorem toNat_le_toENNReal (N : ℕ∞) : (N.toNat : ℝ≥0∞) ≤ ENat.toENNReal N := by
  cases N <;> simp

/-- Finite `ENat.toENNReal` Lebesgue integral implies `N ω ≠ ⊤` almost everywhere. -/
theorem ae_ne_top_of_lintegral_toENNReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ∞}
    (hN_meas : Measurable N) {C : ℝ}
    (hle : ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤ ENNReal.ofReal C) :
    ∀ᵐ ω ∂P, N ω ≠ ⊤ := by
  have hmeas : Measurable (fun ω ↦ ENat.toENNReal (N ω)) :=
    (measurable_of_countable ENat.toENNReal).comp hN_meas
  have hlt : ∀ᵐ ω ∂P, ENat.toENNReal (N ω) < ∞ :=
    ae_lt_top hmeas (hle.trans_lt ENNReal.ofReal_lt_top).ne
  exact hlt.mono fun ω hω ↦ (ENat.toENNReal_lt_top.mp hω).ne

/-- Lebesgue integral bound on `(N ω).toNat` from an `ENat.toENNReal` integral bound. -/
theorem lintegral_toNat_le_of_lintegral_toENNReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ∞} {C : ℝ}
    (hle : ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ ω, ((N ω).toNat : ℝ≥0∞) ∂P ≤ ENNReal.ofReal C :=
  (lintegral_mono fun ω ↦ toNat_le_toENNReal (N ω)).trans hle

/-- Integrability and Bochner expectation bound on `(N ω).toNat` when `0 ≤ C`. -/
theorem integral_toNat_le_of_lintegral_toENNReal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → ℕ∞}
    (hN_meas : Measurable N) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∫⁻ ω, ENat.toENNReal (N ω) ∂P ≤ ENNReal.ofReal C) :
    Integrable (fun ω ↦ ((N ω).toNat : ℝ)) P ∧
      ∫ ω, ((N ω).toNat : ℝ) ∂P ≤ C := by
  have hG_meas : Measurable (fun ω ↦ ((N ω).toNat : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ∞ ↦ (n.toNat : ℝ≥0∞))).comp hN_meas
  have hG_le : ∫⁻ ω, ((N ω).toNat : ℝ≥0∞) ∂P ≤ ENNReal.ofReal C :=
    lintegral_toNat_le_of_lintegral_toENNReal_le hle
  have hG_ne_top : ∫⁻ ω, ((N ω).toNat : ℝ≥0∞) ∂P ≠ ∞ :=
    (hG_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hint : Integrable (fun ω ↦ ((N ω).toNat : ℝ)) P := by
    have h0 := integrable_toReal_of_lintegral_ne_top hG_meas.aemeasurable hG_ne_top
    simp only [ENNReal.toReal_natCast] at h0
    exact h0
  have hint_eq : ∫ ω, ((N ω).toNat : ℝ) ∂P =
      (∫⁻ ω, ((N ω).toNat : ℝ≥0∞) ∂P).toReal := by
    have h0 := integral_toReal (μ := P) hG_meas.aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ ENNReal.natCast_lt_top (N ω).toNat)
    simp only [ENNReal.toReal_natCast] at h0
    exact h0
  exact ⟨hint, hint_eq ▸
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_le).trans_eq (ENNReal.toReal_ofReal hC)⟩

/-- A `ℕ∞`-valued random variable `N` is measurable whenever every `{ω | (k : ℕ∞) < N ω}` is
`ℱ k`-measurable. -/
theorem measurable_of_lt_sets {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {N : Ω → ℕ∞}
    (hN_stop : ∀ k : ℕ, MeasurableSet[ℱ k] {ω | (k : ℕ∞) < N ω}) : Measurable N := by
  have hmΩ : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) < N ω} := fun k ↦ ℱ.le k _ (hN_stop k)
  have hsing : ∀ y : ℕ∞, MeasurableSet (N ⁻¹' {y}) := fun y ↦ by
    cases y with
    | top =>
      have heq : N ⁻¹' {⊤} = ⋂ k : ℕ, {ω | (k : ℕ∞) < N ω} := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
        refine ⟨fun h k ↦ h ▸ ENat.natCast_lt_top k, fun h ↦ ?_⟩
        cases hN : N ω with
        | top => rfl
        | coe m => exact absurd (h m) (by rw [hN]; exact lt_irrefl _)
      exact heq ▸ MeasurableSet.iInter hmΩ
    | coe k =>
      cases k with
      | zero =>
        have heq : N ⁻¹' {(0 : ℕ∞)} = {ω | (0 : ℕ∞) < N ω}ᶜ := by
          ext ω; simp [pos_iff_ne_zero]
        exact heq ▸ (hmΩ 0).compl
      | succ k =>
        have heq : N ⁻¹' {((k + 1 : ℕ) : ℕ∞)} =
            {ω | (k : ℕ∞) < N ω} ∩ {ω | ((k + 1 : ℕ) : ℕ∞) < N ω}ᶜ := by
          ext ω
          simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
            not_lt]
          constructor
          · intro h; rw [h]; exact ⟨Nat.cast_lt.mpr (Nat.lt_succ_self k), le_rfl⟩
          · rintro ⟨h1, h2⟩
            cases hN : N ω with
            | top => simp [hN] at h2
            | coe m =>
              rw [hN, Nat.cast_lt] at h1; rw [hN, Nat.cast_le] at h2
              rw [show m = k + 1 by omega]
        exact heq ▸ (hmΩ k).inter (hmΩ (k + 1)).compl
  intro s _
  rw [show N ⁻¹' s = ⋃ y ∈ s, N ⁻¹' {y} by ext ω; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun y _ ↦ hsing y

end TruncatedStoppingTime

end Papers.arxiv_2205_06710
