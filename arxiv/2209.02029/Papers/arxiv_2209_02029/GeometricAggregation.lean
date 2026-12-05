module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo A. Carrasco, Diego Fuentes, Eduardo
   Moreno, "Approximation algorithm for resource-constrained project scheduling problems with
   net present value objective", arXiv:2209.02029, https://arxiv.org/abs/2209.02029. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2209_02029.ProblemFormulation

/-!
# Geometric Time-Aggregation and Proposition 1 Upper-Bound Relaxation

Formalization of the core geometric time-aggregation model and upper-bound relaxation in Section 3
of Carrasco, Fuentes, and Moreno (`main_arXiv.tex`,
`arXiv:2209.02029`, lines 175–274):

1. **Geometric time intervals and $\mathcal{I}(t)$ (Section 3, lines 177–180)**: `tau`,
   `intervalStart`, `intervalFirstPeriod`, `intervalIdx`, `aggHorizon`, Galois correspondence
   `intervalIdx_le_iff_le_tau`, `intervalIdx_eq_of_bounds`, `aggHorizon_eq_of_bounds`, and
   `tau_aggHorizon_lt`.
2. **Aggregated "at" MIP `\eqref{eq:Agg}` (lines 203–227)**: `aggPrecBound`, `IsAggFeasible`,
   `IsAggFeasible.eq_zero_of_tau_lt_longestPathDuration`, `aggNPV`, `IsAggOptimal`, `aggOptValue`,
   `aggNPV_bddAbove`, and `exists_isAggOptimal`.
3. **Proposition 1 (`\label{prop:UB}`, lines 235–274)**: `aggMap`, `aggMap_isAggFeasible`,
   `origNPV_le_aggNPV`, and `origOptValue_le_aggOptValue`.

## Main declarations

- `Papers.arxiv_2209_02029.tau`, `Papers.arxiv_2209_02029.intervalStart`,
  `Papers.arxiv_2209_02029.intervalFirstPeriod`, `Papers.arxiv_2209_02029.intervalIdx`,
  `Papers.arxiv_2209_02029.intervalIdx_eq_zero_iff`,
  `Papers.arxiv_2209_02029.intervalIdx_le_iff_le_tau`,
  `Papers.arxiv_2209_02029.lt_intervalIdx_iff_tau_lt`,
  `Papers.arxiv_2209_02029.le_tau_intervalIdx`,
  `Papers.arxiv_2209_02029.tau_sub_one_lt_of_intervalIdx_eq`,
  `Papers.arxiv_2209_02029.intervalStart_le_of_intervalIdx_eq`,
  `Papers.arxiv_2209_02029.intervalFirstPeriod_le_of_intervalIdx_eq`,
  `Papers.arxiv_2209_02029.intervalIdx_tau`, `Papers.arxiv_2209_02029.intervalIdx_mono`,
  `Papers.arxiv_2209_02029.intervalIdx_eq_of_bounds`, `Papers.arxiv_2209_02029.aggHorizon`,
  `Papers.arxiv_2209_02029.aggHorizon_eq_of_bounds`,
  `Papers.arxiv_2209_02029.tau_aggHorizon_lt`, `Papers.arxiv_2209_02029.tau_aggHorizon_le`.
- `Papers.arxiv_2209_02029.aggPrecBound`, `Papers.arxiv_2209_02029.IsAggFeasible`,
  `Papers.arxiv_2209_02029.IsAggFeasible.eq_zero_of_tau_sub_lt_one`,
  `Papers.arxiv_2209_02029.IsAggFeasible.eq_zero_of_tau_lt_longestPathDuration`,
  `Papers.arxiv_2209_02029.aggNPV`, `Papers.arxiv_2209_02029.IsAggOptimal`,
  `Papers.arxiv_2209_02029.aggOptValue`, `Papers.arxiv_2209_02029.aggNPV_bddAbove`,
  `Papers.arxiv_2209_02029.exists_isAggOptimal`.
- `Papers.arxiv_2209_02029.aggMap`, `Papers.arxiv_2209_02029.sum_Icc_mul_aggMap`,
  `Papers.arxiv_2209_02029.aggMap_isAggFeasible`,
  `Papers.arxiv_2209_02029.origNPV_le_aggNPV`,
  `Papers.arxiv_2209_02029.origOptValue_le_aggOptValue`.

## Source correspondence

- `main_arXiv.tex` (`arXiv:2209.02029`), Section 3
  (`\label{sec:agg}`, `\eqref{eq:Agg}`, `\eqref{eq:Aggelim}`, `\eqref{eq:Aggprec_at}`,
  `\eqref{eq:AggResources}`, line 207, and `\label{prop:UB}`).

## Formalization Notes

- Section 3 (line 179 & `\label{prop:UB}`): indexing geometric intervals over `0 .. aggHorizon`
  (`I_0 = [1]` included) repairs `\label{prop:UB}`; see `AggregationExtensions.lean` for the
  compiling counterexample under the literal positive range `{1, ..., T_I}`.
-/

@[expose] public section

namespace Papers.arxiv_2209_02029

open Finset Relation

/-! ### 1. Geometric Time Intervals and $\mathcal{I}(t)$ (Section 3, lines 177–180) -/

section GeometricIntervals

/-- Right endpoint `\tau_i = (1 + \varepsilon)^i` of the `i`-th geometric time interval `I_i`. -/
def tau (ε : ℝ) (i : ℕ) : ℝ := (1 + ε) ^ i

lemma tau_def (ε : ℝ) (i : ℕ) : tau ε i = (1 + ε) ^ i := rfl

@[simp, grind =] theorem tau_zero (ε : ℝ) : tau ε 0 = 1 := rfl

theorem tau_one (ε : ℝ) : tau ε 1 = 1 + ε := pow_one (1 + ε)

/-- Multiplicative step identity `\tau_{i+1} = \tau_i (1 + \varepsilon)`. -/
theorem tau_succ (ε : ℝ) (i : ℕ) : tau ε (i + 1) = tau ε i * (1 + ε) := pow_succ (1 + ε) i

/-- For `\varepsilon > 0`, every geometric endpoint `\tau_i` is strictly positive. -/
theorem tau_pos {ε : ℝ} (hε : 0 < ε) (i : ℕ) : 0 < tau ε i := pow_pos (by linarith) i

/-- For `\varepsilon \ge 0`, every geometric endpoint satisfies `1 \le \tau_i`. -/
theorem one_le_tau {ε : ℝ} (hε : 0 ≤ ε) (i : ℕ) : 1 ≤ tau ε i := one_le_pow₀ (by linarith)

/-- For `\varepsilon > 0`, `i \mapsto \tau_i` is strictly increasing. -/
theorem tau_strictMono {ε : ℝ} (hε : 0 < ε) : StrictMono (tau ε) :=
  fun _ _ hij ↦ (pow_lt_pow_iff_right₀ (by linarith : 1 < 1 + ε)).mpr hij

/-- Monotonicity `\tau_i \le \tau_j \leftrightarrow i \le j` for `\varepsilon > 0`. -/
@[simp] theorem tau_le_tau_iff {ε : ℝ} (hε : 0 < ε) {i j : ℕ} : tau ε i ≤ tau ε j ↔ i ≤ j :=
  (tau_strictMono hε).le_iff_le

/-- Strict monotonicity `\tau_i < \tau_j \leftrightarrow i < j` for `\varepsilon > 0`. -/
@[simp] theorem tau_lt_tau_iff {ε : ℝ} (hε : 0 < ε) {i j : ℕ} : tau ε i < tau ε j ↔ i < j :=
  (tau_strictMono hε).lt_iff_lt

/-- Start timestamp of interval `I_s`: `1` for `I_0 = [1]` and `\tau_{s-1}` for `s \ge 1`. -/
def intervalStart (ε : ℝ) (s : ℕ) : ℝ := if s = 0 then 1 else tau ε (s - 1)

lemma intervalStart_def (ε : ℝ) (s : ℕ) :
    intervalStart ε s = if s = 0 then 1 else tau ε (s - 1) := rfl

@[simp, grind =] theorem intervalStart_zero (ε : ℝ) : intervalStart ε 0 = 1 := rfl

@[simp, grind =] theorem intervalStart_succ (ε : ℝ) (s : ℕ) :
    intervalStart ε (s + 1) = tau ε s := by simp [intervalStart_def]

theorem one_le_intervalStart {ε : ℝ} (hε : 0 ≤ ε) (s : ℕ) : 1 ≤ intervalStart ε s := by
  rw [intervalStart_def]; split_ifs <;> [exact le_rfl; exact one_le_tau hε (s - 1)]

theorem intervalStart_le_tau {ε : ℝ} (hε : 0 < ε) (s : ℕ) : intervalStart ε s ≤ tau ε s := by
  rcases s with _ | s <;> [simp; exact intervalStart_succ ε s ▸ (tau_le_tau_iff hε).mpr s.le_succ]

/-- Earliest integer period in `I_s`: `1` for `s = 0` and `\lfloor \tau_{s-1} \rfloor + 1` else. -/
noncomputable def intervalFirstPeriod (ε : ℝ) (s : ℕ) : ℕ :=
  if s = 0 then 1 else Nat.floor (tau ε (s - 1)) + 1

lemma intervalFirstPeriod_def (ε : ℝ) (s : ℕ) :
    intervalFirstPeriod ε s = if s = 0 then 1 else Nat.floor (tau ε (s - 1)) + 1 := rfl

@[simp, grind =] theorem intervalFirstPeriod_zero (ε : ℝ) : intervalFirstPeriod ε 0 = 1 := rfl

@[simp, grind =] theorem intervalFirstPeriod_succ (ε : ℝ) (s : ℕ) :
    intervalFirstPeriod ε (s + 1) = Nat.floor (tau ε s) + 1 := by simp [intervalFirstPeriod_def]

theorem one_le_intervalFirstPeriod (ε : ℝ) (s : ℕ) : 1 ≤ intervalFirstPeriod ε s := by
  rw [intervalFirstPeriod_def]; split_ifs <;> omega

theorem intervalStart_le_intervalFirstPeriod (ε : ℝ) (s : ℕ) :
    intervalStart ε s ≤ (intervalFirstPeriod ε s : ℝ) := by
  rcases s with _ | s
  · simp
  · rw [intervalStart_succ, intervalFirstPeriod_succ, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one (tau ε s)).le

/-- Geometric interval index `\mathcal{I}(t) = \lceil \log_{1+\varepsilon}(t) \rceil` (`0` if
`t < 1`). -/
noncomputable def intervalIdx (ε t : ℝ) : ℕ := if t < 1 then 0 else Nat.ceil (Real.logb (1 + ε) t)

lemma intervalIdx_def (ε t : ℝ) :
    intervalIdx ε t = if t < 1 then 0 else Nat.ceil (Real.logb (1 + ε) t) := rfl

/-- Galois correspondence `\mathcal{I}(t) \le s \leftrightarrow t \le \tau_s` for
`\varepsilon > 0`. -/
theorem intervalIdx_le_iff_le_tau {ε : ℝ} (hε : 0 < ε) {t : ℝ} {s : ℕ} :
    intervalIdx ε t ≤ s ↔ t ≤ tau ε s := by
  rw [intervalIdx_def]; split_ifs with ht
  · simp only [Nat.zero_le, true_iff]; exact ht.le.trans (one_le_tau hε.le s)
  · rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by linarith) (zero_lt_one.trans_le (not_lt.mp ht)),
      Real.rpow_natCast, tau_def]

/-- Characterization `\mathcal{I}(t) = 0 \leftrightarrow t \le 1` for `\varepsilon > 0`. -/
@[simp] theorem intervalIdx_eq_zero_iff {ε : ℝ} (hε : 0 < ε) {t : ℝ} :
    intervalIdx ε t = 0 ↔ t ≤ 1 := by rw [← Nat.le_zero, intervalIdx_le_iff_le_tau hε, tau_zero]

/-- Strict lower bound `s < \mathcal{I}(t) \leftrightarrow \tau_s < t` for `\varepsilon > 0`. -/
theorem lt_intervalIdx_iff_tau_lt {ε : ℝ} (hε : 0 < ε) {t : ℝ} {s : ℕ} :
    s < intervalIdx ε t ↔ tau ε s < t := by rw [← not_le, intervalIdx_le_iff_le_tau hε, not_le]

/-- Upper endpoint bound `t \le \tau_{\mathcal{I}(t)}` for `\varepsilon > 0`. -/
theorem le_tau_intervalIdx {ε : ℝ} (hε : 0 < ε) (t : ℝ) : t ≤ tau ε (intervalIdx ε t) :=
  (intervalIdx_le_iff_le_tau hε).mp le_rfl

/-- If `\mathcal{I}(t) = s` with `1 \le s` and `\varepsilon > 0`, then `\tau_{s-1} < t`. -/
theorem tau_sub_one_lt_of_intervalIdx_eq {ε t : ℝ} {s : ℕ} (hε : 0 < ε) (hs : 1 ≤ s)
    (heq : intervalIdx ε t = s) : tau ε (s - 1) < t := (lt_intervalIdx_iff_tau_lt hε).mp (by omega)

/-- If `1 \le t` and `\mathcal{I}(t) = s`, then `intervalStart ε s ≤ t`. -/
theorem intervalStart_le_of_intervalIdx_eq {ε t : ℝ} {s : ℕ} (hε : 0 < ε) (ht : 1 ≤ t)
    (heq : intervalIdx ε t = s) : intervalStart ε s ≤ t := by
  rcases s with _ | s
  · simpa using ht
  · rw [intervalStart_succ]; exact (tau_sub_one_lt_of_intervalIdx_eq hε (Nat.succ_pos s) heq).le

/-- Every period `t \ge 1` with `\mathcal{I}(t) = s` satisfies `intervalFirstPeriod ε s ≤ t`. -/
theorem intervalFirstPeriod_le_of_intervalIdx_eq {ε : ℝ} {t s : ℕ} (hε : 0 < ε) (ht : 1 ≤ t)
    (heq : intervalIdx ε (t : ℝ) = s) : intervalFirstPeriod ε s ≤ t := by
  rcases s with _ | s
  · simpa using ht
  · rw [intervalFirstPeriod_succ]; exact Nat.succ_le_of_lt ((Nat.floor_lt (tau_pos hε s).le).mpr
      (tau_sub_one_lt_of_intervalIdx_eq hε (Nat.succ_pos s) heq))

/-- Exact evaluation `\mathcal{I}(\tau_s) = s` at geometric endpoints for `\varepsilon > 0`. -/
@[simp] theorem intervalIdx_tau {ε : ℝ} (hε : 0 < ε) (s : ℕ) : intervalIdx ε (tau ε s) = s := by
  refine le_antisymm ((intervalIdx_le_iff_le_tau hε).mpr le_rfl) (not_lt.mp fun hlt ↦ ?_)
  exact not_lt_of_ge (le_tau_intervalIdx hε (tau ε s)) ((tau_lt_tau_iff hε).mpr hlt)

/-- Monotonicity of `\mathcal{I}(t)` on `ℝ` for `\varepsilon > 0`. -/
theorem intervalIdx_mono {ε : ℝ} (hε : 0 < ε) : Monotone (intervalIdx ε) :=
  fun _ t₂ ht ↦ (intervalIdx_le_iff_le_tau hε).mpr (ht.trans (le_tau_intervalIdx hε t₂))

/-- Bracketed evaluation: for `0 < ε` and `1 ≤ k`, `tau ε (k - 1) < x ≤ tau ε k` forces
`intervalIdx ε x = k`. -/
theorem intervalIdx_eq_of_bounds {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk : 1 ≤ k) {x : ℝ}
    (hlt : tau ε (k - 1) < x) (hle : x ≤ tau ε k) : intervalIdx ε x = k :=
  le_antisymm ((intervalIdx_le_iff_le_tau hε).mpr hle)
    (by have hlt' := (lt_intervalIdx_iff_tau_lt hε).mpr hlt; omega)

/-- Aggregated horizon `T_I = \mathcal{I}(T)` induced by discrete horizon `T`. -/
noncomputable def aggHorizon (ε : ℝ) (T : ℕ) : ℕ := intervalIdx ε (T : ℝ)

lemma aggHorizon_def (ε : ℝ) (T : ℕ) : aggHorizon ε T = intervalIdx ε (T : ℝ) := rfl

@[simp] theorem aggHorizon_zero (ε : ℝ) : aggHorizon ε 0 = 0 := by
  simp [aggHorizon_def, intervalIdx_def]

@[simp] theorem aggHorizon_one {ε : ℝ} (hε : 0 < ε) : aggHorizon ε 1 = 0 := by
  rw [aggHorizon_def, Nat.cast_one, intervalIdx_eq_zero_iff hε]

/-- Bracketed evaluation for `aggHorizon`: if `1 ≤ k` and `tau ε (k - 1) < T ≤ tau ε k`, then
`aggHorizon ε T = k`. -/
theorem aggHorizon_eq_of_bounds {ε : ℝ} (hε : 0 < ε) {T k : ℕ} (hk : 1 ≤ k)
    (hlt : tau ε (k - 1) < (T : ℝ)) (hle : (T : ℝ) ≤ tau ε k) : aggHorizon ε T = k :=
  aggHorizon_def ε T ▸ intervalIdx_eq_of_bounds hε k hk hlt hle

/-- For `\varepsilon > 0` and `1 \le T`, `\tau_{T_I} < (1 + \varepsilon) T`. -/
theorem tau_aggHorizon_lt {ε : ℝ} {T : ℕ} (hε : 0 < ε) (hT : 1 ≤ T) :
    tau ε (aggHorizon ε T) < (1 + ε) * (T : ℝ) := by
  rcases eq_or_lt_of_le hT with rfl | hT2
  · rw [aggHorizon_one hε, tau_zero, Nat.cast_one, mul_one]; linarith
  · have hs_pos : 0 < aggHorizon ε T := by
      rw [aggHorizon_def, lt_intervalIdx_iff_tau_lt hε, tau_zero]; exact_mod_cast hT2
    have hprev := tau_sub_one_lt_of_intervalIdx_eq hε hs_pos rfl
    have hstep : tau ε (aggHorizon ε T) = tau ε (aggHorizon ε T - 1) * (1 + ε) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs_pos]
      exact tau_succ ε (aggHorizon ε T - 1)
    linarith [mul_lt_mul_of_pos_right hprev (by linarith : 0 < 1 + ε)]

/-- Weak upper bound `\tau_{T_I} \le (1 + \varepsilon) T` for `\varepsilon > 0` and `1 \le T`. -/
theorem tau_aggHorizon_le {ε : ℝ} {T : ℕ} (hε : 0 < ε) (hT : 1 ≤ T) :
    tau ε (aggHorizon ε T) ≤ (1 + ε) * (T : ℝ) := (tau_aggHorizon_lt hε hT).le

end GeometricIntervals

/-! ### 2. Aggregated "At" MIP Formulation `\eqref{eq:Agg}` (Section 3, lines 203–227) -/

section AggMIP

/-- Guarded right-hand side of `\eqref{eq:Aggprec_at}`: `0` if `\tau_t - \Delta < 1`, else
`\sum_{u=0}^{\mathcal{I}(\tau_t - \Delta)} f(u)`. -/
noncomputable def aggPrecBound (ε : ℝ) (t Δ : ℕ) (f : ℕ → ℝ) : ℝ :=
  if tau ε t - (Δ : ℝ) < 1 then 0
  else ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t - (Δ : ℝ))), f u

lemma aggPrecBound_def (ε : ℝ) (t Δ : ℕ) (f : ℕ → ℝ) : aggPrecBound ε t Δ f =
    if tau ε t - (Δ : ℝ) < 1 then 0
    else ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t - (Δ : ℝ))), f u := rfl

@[simp] theorem aggPrecBound_zero_right (ε : ℝ) (t Δ : ℕ) :
    aggPrecBound ε t Δ (fun _ ↦ 0) = 0 := by rw [aggPrecBound_def]; split_ifs <;> simp

theorem aggPrecBound_of_lt_one {ε : ℝ} {t Δ : ℕ} (h : tau ε t - (Δ : ℝ) < 1) (f : ℕ → ℝ) :
    aggPrecBound ε t Δ f = 0 := by rw [aggPrecBound_def, ite_eq_left_iff]; exact absurd h

theorem aggPrecBound_of_one_le {ε : ℝ} {t Δ : ℕ} (h : 1 ≤ tau ε t - (Δ : ℝ)) (f : ℕ → ℝ) :
    aggPrecBound ε t Δ f = ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t - (Δ : ℝ))), f u := by
  rw [aggPrecBound_def, ite_eq_right_iff]; exact fun hlt ↦ absurd hlt (not_lt.mpr h)

theorem aggPrecBound_nonneg {ε : ℝ} {t Δ : ℕ} {f : ℕ → ℝ}
    (hf : ∀ u ≤ intervalIdx ε (tau ε t - (Δ : ℝ)), 0 ≤ f u) : 0 ≤ aggPrecBound ε t Δ f := by
  rw [aggPrecBound_def]; split_ifs <;>
    [exact le_rfl; exact Finset.sum_nonneg fun u hu ↦ hf u (Finset.mem_Icc.mp hu).2]

variable {J K : Type*}

/-- Feasibility of `X : J → ℕ → ℝ` for the aggregated MIP `\eqref{eq:Agg}` on `0 .. T_I`. -/
def IsAggFeasible [Fintype J] (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic)
    (ε : ℝ) (X : J → ℕ → ℝ) : Prop :=
  (∀ j : J, ∀ t : ℕ, Optimization.IsBinary (X j t)) ∧
  (∀ j : J, ∀ t : ℕ, aggHorizon ε inst.horizon < t → X j t = 0) ∧
  (∀ j : J, ∀ t : ℕ, t < intervalIdx ε (inst.procTime j : ℝ) → X j t = 0) ∧
  (∀ j : J, ∑ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), X j t ≤ 1) ∧
  (∀ j k : J, TransGen inst.prec.Adj j k → ∀ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
    ∑ u ∈ Finset.Icc 0 t, X j u ≤
      aggPrecBound ε t (longestPathDuration inst.prec hacyc inst.procTime j k) (X k)) ∧
  (∀ t ∈ Finset.Icc 0 (aggHorizon ε inst.horizon), ∀ k : K,
    ∑ j : J, ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t + inst.procTime j) - 1),
      inst.demand j k * ((inst.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) * X j u ≤
        ∑ s ∈ Finset.Icc 1 (Nat.ceil (tau ε t)), inst.avail s k)

lemma isAggFeasible_def [Fintype J] (i : ProjectInstance J K) (h : i.prec.IsAcyclic)
    (ε : ℝ) (X : J → ℕ → ℝ) : IsAggFeasible i h ε X = ((∀ j t, Optimization.IsBinary (X j t)) ∧
      (∀ j t, aggHorizon ε i.horizon < t → X j t = 0) ∧
      (∀ j t, t < intervalIdx ε (i.procTime j : ℝ) → X j t = 0) ∧
      (∀ j, ∑ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), X j t ≤ 1) ∧
      (∀ j k, TransGen i.prec.Adj j k → ∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon),
        ∑ u ∈ Finset.Icc 0 t, X j u ≤
          aggPrecBound ε t (longestPathDuration i.prec h i.procTime j k) (X k)) ∧
      (∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), ∀ k,
        ∑ j : J, ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t + i.procTime j) - 1),
          i.demand j k * ((i.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) * X j u ≤
            ∑ s ∈ Finset.Icc 1 (Nat.ceil (tau ε t)), i.avail s k)) := rfl

@[simp, grind =] theorem isAggFeasible_iff [Fintype J] (i : ProjectInstance J K)
    (h : i.prec.IsAcyclic) (ε : ℝ) (X : J → ℕ → ℝ) : IsAggFeasible i h ε X ↔
      (∀ j t, Optimization.IsBinary (X j t)) ∧ (∀ j t, aggHorizon ε i.horizon < t → X j t = 0) ∧
      (∀ j t, t < intervalIdx ε (i.procTime j : ℝ) → X j t = 0) ∧
      (∀ j, ∑ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), X j t ≤ 1) ∧
      (∀ j k, TransGen i.prec.Adj j k → ∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon),
        ∑ u ∈ Finset.Icc 0 t, X j u ≤
          aggPrecBound ε t (longestPathDuration i.prec h i.procTime j k) (X k)) ∧
      (∀ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), ∀ k,
        ∑ j : J, ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t + i.procTime j) - 1),
          i.demand j k * ((i.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) * X j u ≤
            ∑ s ∈ Finset.Icc 1 (Nat.ceil (tau ε t)), i.avail s k) := .rfl

theorem IsAggFeasible.binary [Fintype J] {i : ProjectInstance J K} {h : i.prec.IsAcyclic}
    {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible i h ε X) (j : J) (t : ℕ) :
    Optimization.IsBinary (X j t) := hX.1 j t

theorem IsAggFeasible.nonneg [Fintype J] {i : ProjectInstance J K} {h : i.prec.IsAcyclic}
    {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible i h ε X) (j : J) (t : ℕ) :
    0 ≤ X j t := (hX.binary j t).nonneg

theorem IsAggFeasible.le_one [Fintype J] {i : ProjectInstance J K} {h : i.prec.IsAcyclic}
    {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible i h ε X) (j : J) (t : ℕ) :
    X j t ≤ 1 := (hX.binary j t).le_one

theorem IsAggFeasible.eq_zero_of_gt_aggHorizon [Fintype J] {i : ProjectInstance J K}
    {h : i.prec.IsAcyclic} {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible i h ε X) (j : J) {t : ℕ}
    (ht : aggHorizon ε i.horizon < t) : X j t = 0 := hX.2.1 j t ht

theorem IsAggFeasible.eq_zero_of_lt_intervalIdx [Fintype J] {i : ProjectInstance J K}
    {h : i.prec.IsAcyclic} {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible i h ε X) (j : J) {t : ℕ}
    (ht : t < intervalIdx ε (i.procTime j : ℝ)) : X j t = 0 := hX.2.2.1 j t ht

theorem IsAggFeasible.sum_le_one [Fintype J] {i : ProjectInstance J K} {h : i.prec.IsAcyclic}
    {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible i h ε X) (j : J) :
    ∑ t ∈ Finset.Icc 0 (aggHorizon ε i.horizon), X j t ≤ 1 := hX.2.2.2.1 j

theorem IsAggFeasible.prec_le [Fintype J] {i : ProjectInstance J K} {h : i.prec.IsAcyclic}
    {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible i h ε X) {j k : J} (hjk : TransGen i.prec.Adj j k)
    {t : ℕ} (ht : t ∈ Finset.Icc 0 (aggHorizon ε i.horizon)) :
    ∑ u ∈ Finset.Icc 0 t, X j u ≤
      aggPrecBound ε t (longestPathDuration i.prec h i.procTime j k) (X k) :=
  hX.2.2.2.2.1 j k hjk t ht

theorem IsAggFeasible.resources_le [Fintype J] {i : ProjectInstance J K} {h : i.prec.IsAcyclic}
    {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible i h ε X) {t : ℕ}
    (ht : t ∈ Finset.Icc 0 (aggHorizon ε i.horizon)) (k : K) :
    ∑ j : J, ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t + i.procTime j) - 1),
      i.demand j k * ((i.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) * X j u ≤
        ∑ s ∈ Finset.Icc 1 (Nat.ceil (tau ε t)), i.avail s k := hX.2.2.2.2.2 t ht k

/-- Interval elimination from `\eqref{eq:Aggprec_at}` (Section 3, line 207; Section 5.1, line
388): if `j →+ k` in `i.prec`, `s ≤ aggHorizon ε i.horizon`, and `tau ε s - \Delta_{jk} < 1`,
then `X j u = 0` for all `u ≤ s`. -/
theorem IsAggFeasible.eq_zero_of_tau_sub_lt_one [Fintype J] {i : ProjectInstance J K}
    {h : i.prec.IsAcyclic} {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible i h ε X)
    {j k : J} (hjk : TransGen i.prec.Adj j k) {s u : ℕ} (hs : s ≤ aggHorizon ε i.horizon)
    (hlt : tau ε s - (longestPathDuration i.prec h i.procTime j k : ℝ) < 1) (hu : u ≤ s) :
    X j u = 0 := by
  have hprec := hX.prec_le hjk (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hs⟩)
  rw [aggPrecBound_of_lt_one hlt] at hprec
  have hle0 := (Finset.single_le_sum (fun v _ ↦ hX.nonneg j v)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hu⟩)).trans hprec
  exact le_antisymm hle0 (hX.nonneg j u)

/-- Specialization of `eq_zero_of_tau_sub_lt_one` when `\tau_s < \Delta_{jk}` (lines 207, 388).
-/
theorem IsAggFeasible.eq_zero_of_tau_lt_longestPathDuration [Fintype J] {i : ProjectInstance J K}
    {h : i.prec.IsAcyclic} {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible i h ε X)
    {j k : J} (hjk : TransGen i.prec.Adj j k) {s u : ℕ} (hs : s ≤ aggHorizon ε i.horizon)
    (hlt : tau ε s < (longestPathDuration i.prec h i.procTime j k : ℝ)) (hu : u ≤ s) :
    X j u = 0 :=
  hX.eq_zero_of_tau_sub_lt_one hjk hs (by linarith) hu

/-- Aggregated NPV objective `\widehat{\mathrm{NPV}}(X)` of `\eqref{eq:Agg}`. -/
noncomputable def aggNPV [Fintype J] (inst : ProjectInstance J K) (ε : ℝ) (X : J → ℕ → ℝ) : ℝ :=
  ∑ j : J, if 0 < inst.revenue j then
      ∑ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
        (inst.revenue j / (1 + inst.discountRate) ^ intervalStart ε s) * X j s
    else if inst.revenue j < 0 then
      ∑ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
        (inst.revenue j / (1 + inst.discountRate) ^ tau ε s) * X j s
    else 0

lemma aggNPV_def [Fintype J] (inst : ProjectInstance J K) (ε : ℝ) (X : J → ℕ → ℝ) :
    aggNPV inst ε X = ∑ j : J, if 0 < inst.revenue j then
        ∑ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
          (inst.revenue j / (1 + inst.discountRate) ^ intervalStart ε s) * X j s
      else if inst.revenue j < 0 then
        ∑ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
          (inst.revenue j / (1 + inst.discountRate) ^ tau ε s) * X j s
      else 0 := rfl

@[simp] theorem aggNPV_zero [Fintype J] (inst : ProjectInstance J K) (ε : ℝ) :
    aggNPV inst ε (fun _ _ ↦ 0) = 0 := by
  rw [aggNPV_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs <;> simp

/-- Optimality of an interval-indexed solution `X` for `\eqref{eq:Agg}`. -/
def IsAggOptimal [Fintype J] (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic)
    (ε : ℝ) (X : J → ℕ → ℝ) : Prop :=
  IsAggFeasible inst hacyc ε X ∧
    ∀ Y : J → ℕ → ℝ, IsAggFeasible inst hacyc ε Y → aggNPV inst ε Y ≤ aggNPV inst ε X

lemma isAggOptimal_def [Fintype J] (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic)
    (ε : ℝ) (X : J → ℕ → ℝ) : IsAggOptimal inst hacyc ε X = (IsAggFeasible inst hacyc ε X ∧
      ∀ Y : J → ℕ → ℝ, IsAggFeasible inst hacyc ε Y → aggNPV inst ε Y ≤ aggNPV inst ε X) := rfl

@[simp, grind =] theorem isAggOptimal_iff [Fintype J] (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) (ε : ℝ) (X : J → ℕ → ℝ) : IsAggOptimal inst hacyc ε X ↔
      IsAggFeasible inst hacyc ε X ∧
        ∀ Y : J → ℕ → ℝ, IsAggFeasible inst hacyc ε Y → aggNPV inst ε Y ≤ aggNPV inst ε X := .rfl

/-- Optimal objective value of the aggregated MIP `\eqref{eq:Agg}`. -/
noncomputable def aggOptValue [Fintype J] (inst : ProjectInstance J K)
    (hacyc : inst.prec.IsAcyclic) (ε : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ X : J → ℕ → ℝ, IsAggFeasible inst hacyc ε X ∧ aggNPV inst ε X = v }

lemma aggOptValue_def [Fintype J] (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic)
    (ε : ℝ) : aggOptValue inst hacyc ε =
      sSup { v : ℝ | ∃ X : J → ℕ → ℝ, IsAggFeasible inst hacyc ε X ∧ aggNPV inst ε X = v } := rfl

private lemma mul_binary_le_abs {c x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : c * x ≤ |c| :=
  (mul_le_mul_of_nonneg_right (le_abs_self c) hx0).trans
    ((mul_le_mul_of_nonneg_left hx1 (abs_nonneg c)).trans_eq (mul_one |c|))

private lemma aggNPV_le_bound [Fintype J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X) :
    aggNPV inst ε X ≤ ∑ j : J, ∑ s ∈ Finset.Icc 0 (aggHorizon ε inst.horizon),
      (|inst.revenue j / (1 + inst.discountRate) ^ intervalStart ε s| +
        |inst.revenue j / (1 + inst.discountRate) ^ tau ε s|) := by
  rw [aggNPV_def]; refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs
  · exact Finset.sum_le_sum fun s _ ↦ (mul_binary_le_abs (hX.nonneg j s) (hX.le_one j s)).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  · exact Finset.sum_le_sum fun s _ ↦ (mul_binary_le_abs (hX.nonneg j s) (hX.le_one j s)).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  · exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Achievable `aggNPV` values over feasible solutions of `\eqref{eq:Agg}` are bounded above. -/
theorem aggNPV_bddAbove [Fintype J] (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic)
    (ε : ℝ) :
    BddAbove { v : ℝ | ∃ X : J → ℕ → ℝ, IsAggFeasible inst hacyc ε X ∧ aggNPV inst ε X = v } :=
  ⟨_, by rintro v ⟨X, hX, rfl⟩; exact aggNPV_le_bound hX⟩

/-- Every feasible solution of `\eqref{eq:Agg}` has objective value at most `aggOptValue`. -/
theorem aggNPV_le_aggOptValue [Fintype J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggFeasible inst hacyc ε X) :
    aggNPV inst ε X ≤ aggOptValue inst hacyc ε :=
  le_csSup (aggNPV_bddAbove inst hacyc ε) ⟨X, hX, rfl⟩

/-- Any optimal solution of `\eqref{eq:Agg}` attains `aggOptValue`. -/
theorem IsAggOptimal.aggNPV_eq_aggOptValue [Fintype J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ} {X : J → ℕ → ℝ} (hX : IsAggOptimal inst hacyc ε X) :
    aggNPV inst ε X = aggOptValue inst hacyc ε :=
  le_antisymm (aggNPV_le_aggOptValue hX.1)
    (csSup_le ⟨aggNPV inst ε X, X, hX.1, rfl⟩ fun _ ⟨Y, hY, heq⟩ ↦ heq ▸ hX.2 Y hY)

/-- `X = 0` is feasible for `\eqref{eq:Agg}` whenever `HasNonnegAvail inst`. -/
theorem zero_isAggFeasible [Fintype J] (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic)
    (ε : ℝ) (hR : HasNonnegAvail inst) : IsAggFeasible inst hacyc ε (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ Optimization.isBinary_zero, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp,
    fun _ _ _ _ _ ↦ by simp, fun t _ k ↦ by simpa using hR.sum_avail_nonneg (Nat.ceil (tau ε t)) k⟩

/-- Whenever `\eqref{eq:Agg}` has a feasible solution, an optimal solution exists. -/
theorem exists_isAggOptimal_of_nonempty [Fintype J] {inst : ProjectInstance J K}
    {hacyc : inst.prec.IsAcyclic} {ε : ℝ}
    (hne : ∃ X : J → ℕ → ℝ, IsAggFeasible inst hacyc ε X) :
    ∃ X : J → ℕ → ℝ, IsAggOptimal inst hacyc ε X := by
  classical
  let T_I := aggHorizon ε inst.horizon
  let enc : { X : J → ℕ → ℝ // IsAggFeasible inst hacyc ε X } →
      (J × { t : ℕ // t ∈ Finset.Icc 0 T_I }) → Bool := fun X p ↦ decide (X.1 p.1 p.2.1 = 1)
  have henc_inj : Function.Injective enc := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ hXY; apply Subtype.ext; ext j t; dsimp only
    by_cases ht : t ∈ Finset.Icc 0 T_I
    · have hdec : decide (X j t = 1) = decide (Y j t = 1) := congr_fun hXY (j, ⟨t, ht⟩)
      have hiff : X j t = 1 ↔ Y j t = 1 :=
        eq_iff_iff.mp (by simpa only [decide_eq_true_iff] using congrArg (· = true) hdec)
      rcases hX.binary j t with h0 | h1 <;> rcases hY.binary j t with k0 | k1 <;> simp_all
    · have hgt : T_I < t := by rw [Finset.mem_Icc] at ht; omega
      rw [hX.eq_zero_of_gt_aggHorizon j hgt, hY.eq_zero_of_gt_aggHorizon j hgt]
  let _ : Finite { X : J → ℕ → ℝ // IsAggFeasible inst hacyc ε X } :=
    Finite.of_injective enc henc_inj
  have hS_fin : (Set.range (fun X : { X : J → ℕ → ℝ // IsAggFeasible inst hacyc ε X } ↦
      aggNPV inst ε X.1)).Finite := Set.finite_range _
  obtain ⟨X₀, hX₀⟩ := hne
  obtain ⟨v_max, hv_mem, hv_max⟩ := hS_fin.toFinset.exists_max_image id
    ⟨aggNPV inst ε X₀, hS_fin.mem_toFinset.mpr ⟨⟨X₀, hX₀⟩, rfl⟩⟩
  obtain ⟨⟨X_opt, hX_opt⟩, hX_eq⟩ := hS_fin.mem_toFinset.mp hv_mem
  exact ⟨X_opt, hX_opt, fun Y hY ↦
    (hv_max (aggNPV inst ε Y) (hS_fin.mem_toFinset.mpr ⟨⟨Y, hY⟩, rfl⟩)).trans_eq hX_eq.symm⟩

/-- Under `HasNonnegAvail inst`, `\eqref{eq:Agg}` attains its optimal value `aggOptValue`. -/
theorem exists_isAggOptimal [Fintype J] (inst : ProjectInstance J K) (hacyc : inst.prec.IsAcyclic)
    (ε : ℝ) (hR : HasNonnegAvail inst) : ∃ X : J → ℕ → ℝ, IsAggOptimal inst hacyc ε X :=
  exists_isAggOptimal_of_nonempty ⟨fun _ _ ↦ 0, zero_isAggFeasible inst hacyc ε hR⟩

end AggMIP

/-! ### 3. Proposition 1 (`\label{prop:UB}` — Relaxation Bound, lines 235–274) -/

section PropositionUB
variable {J K : Type*}

/-- Aggregation map from Proposition 1: maps a time-indexed solution `x` over
horizon `T` to interval variables `X_{js} = \sum_{t \in [1, T] : I(t) = s} x_{jt}`. -/
noncomputable def aggMap (T : ℕ) (ε : ℝ) (x : J → ℕ → ℝ) (j : J) (s : ℕ) : ℝ :=
  ∑ t ∈ (Finset.Icc 1 T).filter (fun t : ℕ ↦ intervalIdx ε (t : ℝ) = s), x j t

lemma aggMap_def (T : ℕ) (ε : ℝ) (x : J → ℕ → ℝ) (j : J) (s : ℕ) :
    aggMap T ε x j s =
      ∑ t ∈ (Finset.Icc 1 T).filter (fun t : ℕ ↦ intervalIdx ε (t : ℝ) = s), x j t := rfl

@[simp] theorem aggMap_zero_right (T : ℕ) (ε : ℝ) (j : J) (s : ℕ) :
    aggMap T ε (fun _ _ ↦ 0) j s = 0 := by simp [aggMap_def]

/-- Fiberwise summation identity relating `Finset.Icc 0 (aggHorizon ε T)` and `Finset.Icc 1 T`. -/
theorem sum_Icc_mul_aggMap {T : ℕ} {ε : ℝ} (hε : 0 < ε) (w : ℕ → ℝ) (x : J → ℕ → ℝ) (j : J) :
    ∑ s ∈ Finset.Icc 0 (aggHorizon ε T), w s * aggMap T ε x j s =
      ∑ t ∈ Finset.Icc 1 T, w (intervalIdx ε (t : ℝ)) * x j t := by
  have hmaps : ∀ t ∈ Finset.Icc 1 T, intervalIdx ε (t : ℝ) ∈ Finset.Icc 0 (aggHorizon ε T) :=
    fun t ht ↦ Finset.mem_Icc.mpr
      ⟨Nat.zero_le _, intervalIdx_mono hε (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2)⟩
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans (Finset.sum_fiberwise_of_maps_to hmaps _)
  rw [aggMap_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]

private lemma aggMap_eq_zero_of_gt {T : ℕ} {ε : ℝ} (hε : 0 < ε) (x : J → ℕ → ℝ) (j : J) {s : ℕ}
    (hs : aggHorizon ε T < s) : aggMap T ε x j s = 0 := by
  rw [aggMap_def]; refine Finset.sum_eq_zero fun t ht ↦ ?_
  obtain ⟨htI, hidx⟩ := Finset.mem_filter.mp ht
  have hle : intervalIdx ε (t : ℝ) ≤ aggHorizon ε T :=
    intervalIdx_mono hε (Nat.cast_le.mpr (Finset.mem_Icc.mp htI).2)
  omega

private lemma exists_completion_add_walkDuration_le [Fintype J] {inst : ProjectInstance J K}
    {T : ℕ} {C : J → WithBot ℕ} (hC : IsScheduleFeasible inst T C) :
    ∀ {a b : J} (q : TauCeti.ArrowWalk inst.prec.AdjHom a b) {ua : ℕ}, C a = ↑ua →
      ∃ ub : ℕ, C b = ↑ub ∧ ub + walkDuration inst.procTime q ≤ ua := by
  intro a b q; induction q with
  | nil => exact fun hCa ↦ ⟨_, hCa, by rw [walkDuration_nil, Nat.add_zero]⟩
  | @cons m b q' e ih =>
    intro ua hCa; obtain ⟨um, hCm, hum⟩ := ih hCa; obtain ⟨ub, hCb, hub⟩ := hC.prec_le hCm e.down
    exact ⟨ub, hCb, by rw [walkDuration_cons]; omega⟩

private lemma aggResourceCoeff_le_activePeriodsUpTo {ε : ℝ} (hε : 0 < ε) (p t v : ℕ) :
    (if intervalIdx ε (v : ℝ) ∈ Finset.Icc 0 (intervalIdx ε (tau ε t + (p : ℝ)) - 1) then
      (p : ℝ) - max 0 (tau ε (intervalIdx ε (v : ℝ)) - tau ε t) else 0) ≤
      activePeriodsUpTo p v (Nat.ceil (tau ε t)) := by
  split_ifs with hu
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [Nat.cast_zero, activePeriodsUpTo_zero_left]
      linarith [le_max_left (0 : ℝ) (tau ε (intervalIdx ε (v : ℝ)) - tau ε t)]
    · have hpos_idx : 0 < intervalIdx ε (tau ε t + (p : ℝ)) := by
        rw [lt_intervalIdx_iff_tau_lt hε, tau_zero]
        linarith [one_le_tau hε.le t, (Nat.one_le_cast.mpr hp : (1 : ℝ) ≤ (p : ℝ))]
      have htau_u : tau ε (intervalIdx ε (v : ℝ)) < tau ε t + (p : ℝ) :=
        (lt_intervalIdx_iff_tau_lt hε).mp (by have := (Finset.mem_Icc.mp hu).2; omega)
      have hv_tau : (v : ℝ) ≤ tau ε (intervalIdx ε (v : ℝ)) := le_tau_intervalIdx hε (v : ℝ)
      have htau_ceil : tau ε t ≤ (Nat.ceil (tau ε t) : ℝ) := Nat.le_ceil (tau ε t)
      by_cases hut : intervalIdx ε (v : ℝ) ≤ t
      · have htau_le : tau ε (intervalIdx ε (v : ℝ)) ≤ tau ε t := (tau_le_tau_iff hε).mpr hut
        rw [activePeriodsUpTo_eq_p_of_le (Nat.cast_le.mp ((hv_tau.trans htau_le).trans htau_ceil)),
          max_eq_left (sub_nonpos.mpr htau_le), sub_zero]
      · have hlt_u : t < intervalIdx ε (v : ℝ) := not_le.mp hut
        have hceil_le_v : Nat.ceil (tau ε t) ≤ v :=
          Nat.ceil_le.mpr ((lt_intervalIdx_iff_tau_lt hε).mp hlt_u).le
        have hv_lt_add : v < Nat.ceil (tau ε t) + p := by
          have hv_real : (v : ℝ) < ((Nat.ceil (tau ε t) + p : ℕ) : ℝ) := by
            rw [Nat.cast_add]; linarith
          exact Nat.cast_lt.mp hv_real
        rw [max_eq_right (sub_nonneg.mpr ((tau_lt_tau_iff hε).mpr hlt_u).le),
          activePeriodsUpTo_eq_natMin, min_eq_right (by omega : Nat.ceil (tau ε t) + p - v ≤ p),
          Nat.cast_sub hv_lt_add.le, Nat.cast_add]; linarith
  · exact activePeriodsUpTo_nonneg p v (Nat.ceil (tau ε t))

private lemma sum_Icc_aggMap_trunc {T : ℕ} {ε : ℝ} (hε : 0 < ε) (bnd : ℕ) (g : ℕ → ℝ)
    (x : J → ℕ → ℝ) (j : J) : ∑ u ∈ Finset.Icc 0 bnd, g u * aggMap T ε x j u =
      ∑ u ∈ Finset.Icc 0 (aggHorizon ε T),
        (if u ∈ Finset.Icc 0 bnd then g u else 0) * aggMap T ε x j u := by
  let M := max bnd (aggHorizon ε T)
  have hL : ∑ u ∈ Finset.Icc 0 bnd, g u * aggMap T ε x j u =
      ∑ u ∈ Finset.Icc 0 M, (if u ∈ Finset.Icc 0 bnd then g u else 0) * aggMap T ε x j u :=
    (Finset.sum_congr rfl fun u hu ↦ by simp [hu]).trans
      (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun _ _ hn ↦ by simp [hn])
  have hR : ∑ u ∈ Finset.Icc 0 (aggHorizon ε T),
        (if u ∈ Finset.Icc 0 bnd then g u else 0) * aggMap T ε x j u =
      ∑ u ∈ Finset.Icc 0 M, (if u ∈ Finset.Icc 0 bnd then g u else 0) * aggMap T ε x j u :=
    Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun u _ hnot ↦ by
      rw [aggMap_eq_zero_of_gt hε x j (by rw [Finset.mem_Icc] at hnot; omega), mul_zero]
  exact hL.trans hR.symm

/-- **Proposition 1, Part 1 (`\label{prop:UB}` — Feasibility)**: under `HasNonnegDemand inst`,
`HasNonnegAvail inst`, and `0 < \varepsilon`, every feasible solution `x` of `\eqref{eq:Orig}` maps
via `aggMap inst.horizon ε x` to a feasible solution of `\eqref{eq:Agg}`. -/
theorem aggMap_isAggFeasible [Fintype J] {inst : ProjectInstance J K}
    (hq : HasNonnegDemand inst) (hR : HasNonnegAvail inst) {ε : ℝ} (hε : 0 < ε)
    (hacyc : inst.prec.IsAcyclic) {x : J → ℕ → ℝ} (hx : IsOrigFeasible inst x) :
    IsAggFeasible inst hacyc ε (aggMap inst.horizon ε x) := by
  let T := inst.horizon
  have hsum_all : ∀ j : J,
      ∑ s ∈ Finset.Icc 0 (aggHorizon ε T), aggMap T ε x j s = ∑ t ∈ Finset.Icc 1 T, x j t :=
    fun j ↦ by simpa using sum_Icc_mul_aggMap hε (fun _ ↦ (1 : ℝ)) x j
  have hnonneg : ∀ j : J, ∀ s : ℕ, 0 ≤ aggMap T ε x j s :=
    fun j s ↦ Finset.sum_nonneg fun t _ ↦ hx.nonneg j t
  have hbin : ∀ j : J, ∀ s : ℕ, Optimization.IsBinary (aggMap T ε x j s) := by
    intro j s; rw [Optimization.isBinary_iff]
    by_cases hex : ∃ t ∈ (Finset.Icc 1 T).filter (fun t : ℕ ↦ intervalIdx ε (t : ℝ) = s),
        x j t ≠ 0
    · obtain ⟨t₀, ht₀, hne⟩ := hex
      have h1 : x j t₀ = 1 := (hx.binary j t₀).eq_one_of_ne_zero hne
      have hge1 : 1 ≤ aggMap T ε x j s := by
        rw [aggMap_def, ← h1]; exact Finset.single_le_sum (fun u _ ↦ hx.nonneg j u) ht₀
      have hle1 : aggMap T ε x j s ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun u _ _ ↦ hx.nonneg j u).trans (hx.sum_le_one j)
      exact .inr (le_antisymm hle1 hge1)
    · push Not at hex; rw [aggMap_def, Finset.sum_eq_zero hex]; exact .inl rfl
  refine ⟨hbin, fun j _ hs ↦ aggMap_eq_zero_of_gt hε x j hs, ?_,
    fun j ↦ (hsum_all j).trans_le (hx.sum_le_one j), ?_, ?_⟩
  · intro j s hs; rw [aggMap_def]
    refine Finset.sum_eq_zero fun t ht ↦ hx.eq_zero_of_lt_procTime j ?_
    obtain ⟨-, hidx⟩ := Finset.mem_filter.mp ht; by_contra hge
    have := intervalIdx_mono hε (Nat.cast_le.mpr (not_lt.mp hge)); omega
  · intro j k hjk t ht
    by_cases hex : ∃ u₀ ∈ Finset.Icc 0 t, aggMap T ε x j u₀ ≠ 0
    · obtain ⟨u₀, hu₀, hne⟩ := hex; rw [aggMap_def] at hne
      obtain ⟨tj, htj_fil, htj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨htj_Icc, htj_idx⟩ := Finset.mem_filter.mp htj_fil
      have hsum_le1 : ∑ u ∈ Finset.Icc 0 t, aggMap T ε x j u ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp ht).2)
          fun u _ _ ↦ hnonneg j u).trans ((hsum_all j).trans_le (hx.sum_le_one j))
      have hCj : binToSchedule T x j = ↑tj :=
        (binToSchedule_eq_coe_iff_of_sum_le_one (fun u _ ↦ hx.binary j u) (hx.sum_le_one j) tj).mpr
          ⟨htj_Icc, (hx.binary j tj).eq_one_of_ne_zero htj_ne⟩
      obtain ⟨q, hq_dur⟩ := exists_arrowWalk_longestPathDuration hacyc inst.procTime
        hjk.to_reflTransGen
      obtain ⟨tk, hCk, htk_add⟩ := exists_completion_add_walkDuration_le
        (isScheduleFeasible_binToSchedule_of_isOrigFeasibleAt hx) q hCj
      rw [hq_dur] at htk_add
      obtain ⟨htk_Icc, hxtk⟩ := (binToSchedule_eq_coe_iff_of_sum_le_one
        (fun u _ ↦ hx.binary k u) (hx.sum_le_one k) tk).mp hCk
      let Δ := longestPathDuration inst.prec hacyc inst.procTime j k
      have htj_tau : (tj : ℝ) ≤ tau ε t := (le_tau_intervalIdx hε (tj : ℝ)).trans
        (htj_idx ▸ (tau_le_tau_iff hε).mpr (Finset.mem_Icc.mp hu₀).2)
      have htk_ge1 : (1 : ℝ) ≤ (tk : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp htk_Icc).1
      have hadd_real : (tk : ℝ) + (Δ : ℝ) ≤ tau ε t :=
        (by exact_mod_cast htk_add : (tk : ℝ) + (Δ : ℝ) ≤ (tj : ℝ)).trans htj_tau
      rw [aggPrecBound_of_one_le (by linarith)]
      have hge1 : 1 ≤ aggMap T ε x k (intervalIdx ε (tk : ℝ)) := by
        rw [aggMap_def, ← hxtk]
        exact Finset.single_le_sum (fun v _ ↦ hx.nonneg k v) (Finset.mem_filter.mpr ⟨htk_Icc, rfl⟩)
      exact hsum_le1.trans (hge1.trans (Finset.single_le_sum (fun u _ ↦ hnonneg k u)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, intervalIdx_mono hε (by linarith)⟩)))
    · push Not at hex; rw [Finset.sum_eq_zero hex]
      exact aggPrecBound_nonneg fun u _ ↦ hnonneg k u
  · intro t _ k; let t' := Nat.ceil (tau ε t)
    rcases Nat.eq_zero_or_pos T with hT0 | hT_pos
    · have hzero : ∀ j : J, ∀ u : ℕ, aggMap inst.horizon ε x j u = 0 := by
        intro j u; rw [aggMap_def, show inst.horizon = 0 from hT0]; simp
      have hL0 : (∑ j : J, ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t + inst.procTime j) - 1),
          inst.demand j k * ((inst.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) *
            aggMap inst.horizon ε x j u) = 0 := by simp [hzero]
      rw [hL0]; exact hR.sum_avail_nonneg t' k
    · have ht0_mem : min t' T ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr
        ⟨le_min (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (tau_pos hε t))) hT_pos, min_le_right t' T⟩
      have hj_le : ∀ j : J,
          ∑ u ∈ Finset.Icc 0 (intervalIdx ε (tau ε t + (inst.procTime j : ℝ)) - 1),
            inst.demand j k * ((inst.procTime j : ℝ) - max 0 (tau ε u - tau ε t)) *
              aggMap T ε x j u ≤
            ∑ v ∈ Finset.Icc 1 T,
              inst.demand j k * activePeriodsUpTo (inst.procTime j) v (min t' T) * x j v := by
        intro j; let bnd := intervalIdx ε (tau ε t + (inst.procTime j : ℝ)) - 1
        rw [sum_Icc_aggMap_trunc hε bnd _ x j, sum_Icc_mul_aggMap hε _ x j]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hact_eq : activePeriodsUpTo (inst.procTime j) v t' =
            activePeriodsUpTo (inst.procTime j) v (min t' T) := by
          rcases le_or_gt t' T with hle | hgt
          · rw [min_eq_left hle]
          · rw [min_eq_right hgt.le,
              activePeriodsUpTo_eq_p_of_le ((Finset.mem_Icc.mp hv).2.trans hgt.le),
              activePeriodsUpTo_eq_p_of_le (Finset.mem_Icc.mp hv).2]
        rw [← hact_eq]; refine mul_le_mul_of_nonneg_right ?_ (hx.nonneg j v)
        have hite : (if intervalIdx ε (v : ℝ) ∈ Finset.Icc 0 bnd then
            inst.demand j k * ((inst.procTime j : ℝ) -
              max 0 (tau ε (intervalIdx ε (v : ℝ)) - tau ε t)) else 0) =
            inst.demand j k * (if intervalIdx ε (v : ℝ) ∈ Finset.Icc 0 bnd then
              (inst.procTime j : ℝ) - max 0 (tau ε (intervalIdx ε (v : ℝ)) - tau ε t) else 0) := by
          split_ifs <;> ring
        rw [hite]
        exact mul_le_mul_of_nonneg_left (aggResourceCoeff_le_activePeriodsUpTo hε
          (inst.procTime j) t v) (hq.demand_nonneg j k)
      exact (Finset.sum_le_sum fun j _ ↦ hj_le j).trans ((hx.resources_sum_Icc_le ht0_mem k).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_left t' T))
          fun s _ _ ↦ hR.avail_nonneg s k))

/-- **Proposition 1, Part 2 (`\label{prop:UB}` — Objective Upper Bound)**: when
`0 ≤ inst.discountRate` and `0 < \varepsilon`, every feasible solution `x` of `\eqref{eq:Orig}`
satisfies `origNPV inst x ≤ aggNPV inst ε (aggMap inst.horizon ε x)`. -/
theorem origNPV_le_aggNPV [Fintype J] {inst : ProjectInstance J K}
    (hr : 0 ≤ inst.discountRate) {ε : ℝ} (hε : 0 < ε) {x : J → ℕ → ℝ}
    (hx : IsOrigFeasible inst x) : origNPV inst x ≤ aggNPV inst ε (aggMap inst.horizon ε x) := by
  change origNPVAt inst inst.horizon x ≤ aggNPV inst ε (aggMap inst.horizon ε x)
  rw [origNPVAt_def, aggNPV_def]
  have h1r : 1 ≤ 1 + inst.discountRate := by linarith
  have hbase_pos : 0 < 1 + inst.discountRate := by linarith
  refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs with hp hn
  · rw [sum_Icc_mul_aggMap hε _ x j]
    refine Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right ?_ (hx.nonneg j t)
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp ht).1
    refine div_le_div_of_nonneg_left hp.le (Real.rpow_pos_of_pos hbase_pos _) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1r (intervalStart_le_of_intervalIdx_eq hε ht1 rfl)
  · rw [sum_Icc_mul_aggMap hε _ x j]
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right ?_ (hx.nonneg j t)
    have hpow_le : (1 + inst.discountRate) ^ t ≤
        (1 + inst.discountRate) ^ tau ε (intervalIdx ε (t : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1r (le_tau_intervalIdx hε (t : ℝ))
    have hneg_le := div_le_div_of_nonneg_left (neg_nonneg.mpr hn.le) (pow_pos hbase_pos t) hpow_le
    rwa [neg_div, neg_div, neg_le_neg_iff] at hneg_le
  · simp [show inst.revenue j = 0 by linarith]

/-- **Optimal-Value Relaxation Bound**: under `HasNonnegDemand inst`, `HasNonnegAvail inst`,
`0 ≤ inst.discountRate`, and `0 < \varepsilon`, `origOptValue inst ≤ aggOptValue inst hacyc ε`. -/
theorem origOptValue_le_aggOptValue [Fintype J] {inst : ProjectInstance J K}
    (hq : HasNonnegDemand inst) (hR : HasNonnegAvail inst) (hr : 0 ≤ inst.discountRate)
    {ε : ℝ} (hε : 0 < ε) (hacyc : inst.prec.IsAcyclic) :
    origOptValue inst ≤ aggOptValue inst hacyc ε := by
  obtain ⟨x, hx_opt⟩ := exists_isOrigOptimalAt inst inst.horizon hR
  change origOptValueAt inst inst.horizon ≤ aggOptValue inst hacyc ε
  rw [← hx_opt.origNPVAt_eq_origOptValueAt]
  exact (origNPV_le_aggNPV hr hε hx_opt.1).trans
    (aggNPV_le_aggOptValue (aggMap_isAggFeasible hq hR hε hacyc hx_opt.1))

end PropositionUB

end Papers.arxiv_2209_02029
