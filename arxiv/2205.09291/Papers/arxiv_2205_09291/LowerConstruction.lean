module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2205_09291.ControlledPaths
public import Papers.arxiv_2205_09291.LowerEst

import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Construction of Near-Optimal Controls, WLLN, Maximal Bound, and Overlap Estimates

This module formalizes Construction 10, the warm-up WLLN bound, the Doob $L^2$ martingale
maximal bound, and the piecewise-control
discretization overlap estimates of Budhiraja and Waterbury (`arXiv:2205.09291v1`), providing
the building blocks for the shifted Grönwall estimate, Lemma 11, and Lemma 12:

1. **Two-phase feedback control sequence (`const:controlseq1`)**: `warmupIndex`, `badEvent`, and
   `lowerBoundPolicy`, which runs i.i.d. `q`-distributed transitions on `0 ≤ k ≤ a₀(n)` and then
   switches on `A_n^c` to the piecewise-constant control `u₃` (and to zero-cost reinforced
   transitions `kernelMap A hA (discreteEmp w k)` on `A_n`).
2. **Martingale orthogonality, warm-up WLLN (`eq:515`), and Doob $L^2$ maximal bound**:
   `martingaleDiff`, `weightedMartingale`, `maxWeightedMartingale`, `martingaleMaxErr`,
   `prob_badEvent_le`, `tendsto_prob_badEvent_zero`, `integral_martingaleMaxErr_le`, and
   `tendsto_integral_martingaleMaxErr_zero`.
3. **Piecewise discretization overlap estimates**: `overlapSet`, `shifted_timeFloor_u3_eq`, and
   `integral_le_of_support_subset_overlapSet`.

## Main declarations

- `Papers.arxiv_2205_09291.warmupIndex`
- `Papers.arxiv_2205_09291.badEvent`
- `Papers.arxiv_2205_09291.lowerBoundPolicy`
- `Papers.arxiv_2205_09291.martingaleDiff`
- `Papers.arxiv_2205_09291.weightedMartingale`
- `Papers.arxiv_2205_09291.maxWeightedMartingale`
- `Papers.arxiv_2205_09291.prob_badEvent_le`
- `Papers.arxiv_2205_09291.tendsto_prob_badEvent_zero`
- `Papers.arxiv_2205_09291.martingaleMaxErr`
- `Papers.arxiv_2205_09291.integral_martingaleMaxErr_le`
- `Papers.arxiv_2205_09291.tendsto_integral_martingaleMaxErr_zero`
- `Papers.arxiv_2205_09291.overlapSet`
- `Papers.arxiv_2205_09291.shifted_timeFloor_u3_eq`
- `Papers.arxiv_2205_09291.integral_le_of_support_subset_overlapSet`

## Source correspondence

- Section 4.2: `warmupIndex`, `badEvent`,
  `lowerBoundPolicy`, `prob_badEvent_le`, `tendsto_prob_badEvent_zero`, `martingaleMaxErr`,
  `integral_martingaleMaxErr_le`, `tendsto_integral_martingaleMaxErr_zero`, `overlapSet`,
  `shifted_timeFloor_u3_eq`, `integral_le_of_support_subset_overlapSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2205_09291

/-! ### 0. Shared Grid, Integration, and `EReal` Limit Helpers -/

section SharedHelpers

variable {d : ℕ}

/-- Interval integrability on `uIcc a b` for measurable real functions uniformly bounded there. -/
lemma intervalIntegrable_of_bound_on {f : ℝ → ℝ} (hf : Measurable f) {C a b : ℝ}
    (hC : ∀ r ∈ Set.uIcc a b, |f r| ≤ C) : IntervalIntegrable f volume a b := by
  have : Fact (volume (Set.uIoc a b) < ∞) := ⟨measure_Ioc_lt_top⟩
  refine intervalIntegrable_iff.mpr (Integrable.of_bound hf.aestronglyMeasurable C ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Real.norm_eq_abs]; exact hC r (Set.uIoc_subset_uIcc hr)

private lemma discreteEmp_pathPrefix {n m k : ℕ} (w : Fin (n + 1) → Fin d)
    (hmk : m ≤ k) (hkn : k ≤ n) :
    discreteEmp (pathPrefix w k hkn) m = discreteEmp w m := by
  rw [discreteEmp_of_le (pathPrefix w k hkn) hmk, pathPrefix_pathPrefix w hmk hkn,
    discreteEmp_of_le w (hmk.trans hkn)]

private lemma inv_sq_le_inv_sub_inv (k : ℕ) :
    (((k + 2 : ℕ) : ℝ)⁻¹) ^ 2 ≤ ((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹ := by
  have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hsub : ((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹ =
      (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))⁻¹ := by
    field_simp [h1.ne', h2.ne']; push_cast; ring
  rw [hsub, sq, ← mul_inv]
  exact inv_anti₀ (mul_pos h1 h2)
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) h2.le)

private lemma sum_Ico_inv_sq_le (a n : ℕ) (han : a ≤ n) :
    ∑ k ∈ Finset.Ico a n, (((k + 2 : ℕ) : ℝ)⁻¹) ^ 2 ≤ ((a + 1 : ℕ) : ℝ)⁻¹ := by
  calc
    ∑ k ∈ Finset.Ico a n, (((k + 2 : ℕ) : ℝ)⁻¹) ^ 2
        ≤ ∑ k ∈ Finset.Ico a n, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) :=
          Finset.sum_le_sum fun k _ ↦ inv_sq_le_inv_sub_inv k
    _ = ((a + 1 : ℕ) : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
          have h := Finset.sum_Ico_sub (f := fun k : ℕ ↦ -(((k + 1 : ℕ) : ℝ)⁻¹)) han
          have hcongr :
              ∑ k ∈ Finset.Ico a n, (((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹) =
                ∑ k ∈ Finset.Ico a n, (-(((k + 1 + 1 : ℕ) : ℝ)⁻¹) - -(((k + 1 : ℕ) : ℝ)⁻¹)) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hcongr, h]; ring
    _ ≤ ((a + 1 : ℕ) : ℝ)⁻¹ := sub_le_self _ (by positivity)

/-- An `EReal` bounded by `L + ε` for every `ε > 0` is at most `(L : EReal)`. -/
lemma ereal_le_coe_of_forall_pos {x : EReal} {L : ℝ}
    (h : ∀ ε > 0, x ≤ ((L + ε : ℝ) : EReal)) : x ≤ (L : EReal) := by
  cases x with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 zero_lt_one
    exact absurd (le_antisymm h1 le_top) (EReal.coe_ne_top (L + 1)).symm
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦
      EReal.coe_le_coe_iff.mp (h ε hε))

/-- If `f n ≤ L + ε` eventually for every `ε > 0`, then `limsup (f n : EReal) ≤ (L : EReal)`. -/
lemma ereal_limsup_le_of_eventually_le {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, f n ≤ L + ε) :
    limsup (fun n : ℕ ↦ (f n : EReal)) atTop ≤ (L : EReal) := by
  refine ereal_le_coe_of_forall_pos fun ε hε ↦ ?_
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h ε hε] with n hn
  exact EReal.coe_le_coe_iff.mpr hn

/-- Subadditivity of `EReal` `limsup` under an eventual sum bound `c n ≤ a n + b n`. -/
lemma ereal_limsup_add_le {a b c : ℕ → ℝ} {A B : ℝ}
    (hc : ∀ᶠ n : ℕ in atTop, c n ≤ a n + b n)
    (ha : limsup (fun n : ℕ ↦ (a n : EReal)) atTop ≤ (A : EReal))
    (hb : limsup (fun n : ℕ ↦ (b n : EReal)) atTop ≤ (B : EReal)) :
    limsup (fun n : ℕ ↦ (c n : EReal)) atTop ≤ ((A + B : ℝ) : EReal) := by
  refine ereal_limsup_le_of_eventually_le fun ε hε ↦ ?_
  have ha' : limsup (fun n : ℕ ↦ (a n : EReal)) atTop < ((A + ε / 2 : ℝ) : EReal) :=
    ha.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hb' : limsup (fun n : ℕ ↦ (b n : EReal)) atTop < ((B + ε / 2 : ℝ) : EReal) :=
    hb.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  filter_upwards [hc, Filter.eventually_lt_of_limsup_lt ha',
    Filter.eventually_lt_of_limsup_lt hb'] with n hcn han hbn
  have han' : a n < A + ε / 2 := EReal.coe_lt_coe_iff.mp han
  have hbn' : b n < B + ε / 2 := EReal.coe_lt_coe_iff.mp hbn
  linarith

end SharedHelpers

/-! ### 1. Construction 10 (`const:controlseq1`): Two-Phase Feedback Control Sequence -/

section ControlSequence

variable {d : ℕ}

/-- Warm-up cutoff index `a₀(n) = m(t_n - T)`. -/
noncomputable def warmupIndex (T : ℝ) (n : ℕ) : ℕ :=
  timeIndex (timeNode n - T)

/-- Unfolding formula for `warmupIndex`. -/
lemma warmupIndex_def (T : ℝ) (n : ℕ) :
    warmupIndex T n = timeIndex (timeNode n - T) := rfl

/-- When `0 < T ≤ t_n`, the warm-up cutoff satisfies `a₀(n) < n`. -/
lemma warmupIndex_lt_of_le_timeNode {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : T ≤ timeNode n) :
    warmupIndex T n < n := by
  by_contra hle
  push Not at hle
  have h1 : timeNode n ≤ timeNode (warmupIndex T n) := strictMono_timeNode.monotone hle
  have h2 : timeNode (warmupIndex T n) ≤ timeNode n - T :=
    timeNode_timeIndex_le (sub_nonneg.mpr hn)
  linarith

/-- Reciprocal of `warmupIndex T n + 2` tends to `0` as `n → ∞`. -/
lemma tendsto_inv_add_two_warmup_zero {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ ↦ ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
  simp only [warmupIndex_def]
  have hnat : Tendsto (fun n : ℕ ↦ (timeIndex (timeNode n - T) + 2 : ℕ)) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp (tendsto_timeIndex_sub_atTop_nat hT)
  exact tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hnat)

/-- Reciprocal square root of `warmupIndex T n + 2` tends to `0` as `n → ∞`. -/
lemma tendsto_inv_sqrt_add_two_warmup_zero {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt ((warmupIndex T n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_add_two_warmup_zero hT)
  rw [Real.sqrt_zero] at h
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, Real.sqrt_inv]

/-- Bad warm-up event `A_n = {‖L̄^{n, a₀(n) + 2} - q‖ ≥ ε₀}`. -/
def badEvent (T : ℝ) (q : ProbabilityMeasure (Fin d)) (ε₀ : ℝ) (n : ℕ) :
    Set (Fin (n + 1) → Fin d) :=
  {w | ε₀ ≤ l1Dist (discreteEmp w (warmupIndex T n + 1)) q}

/-- Unfolding formula for `badEvent`. -/
lemma badEvent_def (T : ℝ) (q : ProbabilityMeasure (Fin d)) (ε₀ : ℝ) (n : ℕ) :
    badEvent T q ε₀ n = {w | ε₀ ≤ l1Dist (discreteEmp w (warmupIndex T n + 1)) q} := rfl

/-- Membership characterization for `badEvent`. -/
@[simp]
lemma mem_badEvent_iff (T : ℝ) (q : ProbabilityMeasure (Fin d)) (ε₀ : ℝ) (n : ℕ)
    (w : Fin (n + 1) → Fin d) :
    w ∈ badEvent T q ε₀ n ↔ ε₀ ≤ l1Dist (discreteEmp w (warmupIndex T n + 1)) q := Iff.rfl

/-- Explicit two-phase feedback control policy running i.i.d. `q`-transitions during the warm-up
phase and tracking `u₃` on `(badEvent T q ε₀ n)ᶜ`. -/
noncomputable def lowerBoundPolicy (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (T c : ℝ) (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d))
    (ε₀ : ℝ) (n : ℕ) : FeedbackPolicy d n :=
  fun k u ↦
    let a₀ := warmupIndex T n
    if k.1 ≤ a₀ then q
    else if ε₀ ≤ l1Dist (discreteEmp u (a₀ + 1)) q then
      kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u)
    else
      let s := timeNode k.1 - timeNode (a₀ + 1)
      if s < ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * c then u₃ s
      else kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u)

/-- Unfolding formula for `lowerBoundPolicy`. -/
lemma lowerBoundPolicy_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (T c : ℝ) (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d))
    (ε₀ : ℝ) (n : ℕ) (k : Fin n) (u : Fin (k.1 + 1) → Fin d) :
    lowerBoundPolicy A hA T c q u₃ ε₀ n k u =
      let a₀ := warmupIndex T n
      if k.1 ≤ a₀ then q
      else if ε₀ ≤ l1Dist (discreteEmp u (a₀ + 1)) q then
        kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u)
      else
        let s := timeNode k.1 - timeNode (a₀ + 1)
        if s < ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * c then u₃ s
        else kernelMap A hA (TauCeti.Probability.empiricalMeasureOfFintype u) := rfl

/-- On the warm-up window `k ≤ a₀(n)`, `lowerBoundPolicy` returns `q`. -/
lemma lowerBoundPolicy_of_le (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (T c : ℝ) (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d))
    (ε₀ : ℝ) {n : ℕ} {k : Fin n} (hk : k.1 ≤ warmupIndex T n) (u : Fin (k.1 + 1) → Fin d) :
    lowerBoundPolicy A hA T c q u₃ ε₀ n k u = q := by
  rw [lowerBoundPolicy_def]; simp only [hk, ↓reduceIte]

/-- After the warm-up window, on `badEvent`, `lowerBoundPolicy` returns the reinforced kernel. -/
lemma lowerBoundPolicy_of_gt_bad (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (T c : ℝ) (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d))
    (ε₀ : ℝ) {n : ℕ} {k : Fin n} (hk : warmupIndex T n < k.1)
    {w : Fin (n + 1) → Fin d} (hw : w ∈ badEvent T q ε₀ n) :
    lowerBoundPolicy A hA T c q u₃ ε₀ n k (pathPrefix w k.1 k.2.le) =
      kernelMap A hA (discreteEmp w k.1) := by
  rw [lowerBoundPolicy_def]
  have hnot : ¬ k.1 ≤ warmupIndex T n := not_le.mpr hk
  have hbad : ε₀ ≤ l1Dist (discreteEmp (pathPrefix w k.1 k.2.le) (warmupIndex T n + 1)) q := by
    rw [discreteEmp_pathPrefix w (Nat.succ_le_of_lt hk) k.2.le]; exact hw
  simp only [hnot, hbad, ↓reduceIte, ← discreteEmp_of_le w k.2.le]

/-- After the warm-up window, on `(badEvent T q ε₀ n)ᶜ` (for `0 < c` and `T ≤ t_n`),
`lowerBoundPolicy` returns `u₃ (t_k - t_{a₀(n) + 1})`. -/
lemma lowerBoundPolicy_of_gt_good (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    {T c : ℝ} (hc : 0 < c) (q : ProbabilityMeasure (Fin d))
    (u₃ : ℝ → ProbabilityMeasure (Fin d)) (ε₀ : ℝ) {n : ℕ} (hn : T ≤ timeNode n)
    {k : Fin n} (hk : warmupIndex T n < k.1) {w : Fin (n + 1) → Fin d}
    (hw : w ∉ badEvent T q ε₀ n) :
    lowerBoundPolicy A hA T c q u₃ ε₀ n k (pathPrefix w k.1 k.2.le) =
      u₃ (timeNode k.1 - timeNode (warmupIndex T n + 1)) := by
  rw [lowerBoundPolicy_def]
  have hnot : ¬ k.1 ≤ warmupIndex T n := not_le.mpr hk
  have hgood : ¬ ε₀ ≤ l1Dist (discreteEmp (pathPrefix w k.1 k.2.le) (warmupIndex T n + 1)) q := by
    rw [discreteEmp_pathPrefix w (Nat.succ_le_of_lt hk) k.2.le]; exact hw
  have hlt_T : timeNode k.1 - timeNode (warmupIndex T n + 1) < T := by
    have h1 : timeNode k.1 < timeNode n := strictMono_timeNode k.2
    have h2 : timeNode n - T < timeNode (warmupIndex T n + 1) :=
      lt_timeNode_timeIndex_succ (sub_nonneg.mpr hn)
    linarith
  have hT_lt : T < ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * c := by
    have hfl : T / c < ((Nat.floor (T / c) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (T / c)
    calc
      T = (T / c) * c := (div_mul_cancel₀ T hc.ne').symm
      _ < ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * c := mul_lt_mul_of_pos_right hfl hc
  have hlt : timeNode k.1 - timeNode (warmupIndex T n + 1) <
      ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * c := hlt_T.trans hT_lt
  simp only [hnot, hgood, hlt, ↓reduceIte]

end ControlSequence

/-! ### 2. Martingale Orthogonality, Warm-Up WLLN (`eq:515`), and Doob $L^2$ Maximal Bound -/

section MartingaleBounds

variable {d : ℕ}

/-- One-step martingale difference `1_{w_{k+1} = x} - π_k(w_{[0,k]})(x)` for feedback policy
`π` at step `k`. -/
noncomputable def martingaleDiff {n : ℕ} (π : FeedbackPolicy d n) (k : Fin n) (x : Fin d)
    (w : Fin (n + 1) → Fin d) : ℝ :=
  (if w k.succ = x then (1 : ℝ) else 0) - probVec (π k (pathPrefix w k.1 k.2.le)) x

/-- Unfolding formula for `martingaleDiff`. -/
lemma martingaleDiff_def {n : ℕ} (π : FeedbackPolicy d n) (k : Fin n) (x : Fin d)
    (w : Fin (n + 1) → Fin d) :
    martingaleDiff π k x w =
      (if w k.succ = x then (1 : ℝ) else 0) - probVec (π k (pathPrefix w k.1 k.2.le)) x := rfl

private lemma abs_martingaleDiff_le_one {n : ℕ} (π : FeedbackPolicy d n) (k : Fin n) (x : Fin d)
    (w : Fin (n + 1) → Fin d) : |martingaleDiff π k x w| ≤ 1 := by
  dsimp only [martingaleDiff]
  have h0 := probVec_nonneg (π k (pathPrefix w k.1 k.2.le)) x
  have h1 := probVec_le_one (π k (pathPrefix w k.1 k.2.le)) x
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Weighted martingale partial sum `∑_{k < m} coeff(k) Δ_k(x, w)` up to time `m`. -/
noncomputable def weightedMartingale {n : ℕ} (π : FeedbackPolicy d n)
    (coeff : Fin n → ℝ) (x : Fin d) (m : ℕ) (w : Fin (n + 1) → Fin d) : ℝ :=
  ∑ k : Fin n, if k.1 < m then coeff k * martingaleDiff π k x w else 0

/-- Unfolding formula for `weightedMartingale`. -/
lemma weightedMartingale_def {n : ℕ} (π : FeedbackPolicy d n) (coeff : Fin n → ℝ)
    (x : Fin d) (m : ℕ) (w : Fin (n + 1) → Fin d) :
    weightedMartingale π coeff x m w =
      ∑ k : Fin n, if k.1 < m then coeff k * martingaleDiff π k x w else 0 := rfl

private lemma weightedMartingale_zero {n : ℕ} (π : FeedbackPolicy d n)
    (coeff : Fin n → ℝ) (x : Fin d) (w : Fin (n + 1) → Fin d) :
    weightedMartingale π coeff x 0 w = 0 := by simp [weightedMartingale]

private lemma weightedMartingale_succ {n : ℕ} (π : FeedbackPolicy d n)
    (coeff : Fin n → ℝ) (x : Fin d) {m : ℕ} (hm : m < n) (w : Fin (n + 1) → Fin d) :
    weightedMartingale π coeff x (m + 1) w =
      weightedMartingale π coeff x m w + coeff ⟨m, hm⟩ * martingaleDiff π ⟨m, hm⟩ x w := by
  dsimp only [weightedMartingale]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin n)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m, hm⟩ : Fin n))]
  simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
  rw [add_comm]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : k.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
  have hiff : k.1 < m + 1 ↔ k.1 < m := by omega
  simp only [hiff]

private lemma weightedMartingale_eq_of_pathPrefix_eq {n : ℕ} (π : FeedbackPolicy d n)
    (coeff : Fin n → ℝ) (x : Fin d) {m : ℕ} (hm : m ≤ n) {w₁ w₂ : Fin (n + 1) → Fin d}
    (h : pathPrefix w₁ m hm = pathPrefix w₂ m hm) :
    weightedMartingale π coeff x m w₁ = weightedMartingale π coeff x m w₂ := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · congr 1; dsimp only [martingaleDiff]
    have hsucc : w₁ k.succ = w₂ k.succ :=
      congrFun h ⟨k.1 + 1, Nat.succ_lt_succ hk⟩
    have hpref : pathPrefix w₁ k.1 k.2.le = pathPrefix w₂ k.1 k.2.le := by
      rw [← pathPrefix_pathPrefix w₁ hk.le hm, ← pathPrefix_pathPrefix w₂ hk.le hm, h]
    rw [hsucc, hpref]
  · rfl

private lemma integral_mul_martingaleDiff_eq_zero (x₀ : Fin d) {n : ℕ} (π : FeedbackPolicy d n)
    (k : Fin n) (x : Fin d) (f : (Fin (k.1 + 1) → Fin d) → ℝ) :
    ∫ w, f (pathPrefix w k.1 k.2.le) * martingaleDiff π k x w ∂(controlledPathLaw x₀ n π) = 0 := by
  let P := controlledPathLaw x₀ n π
  have hctrl := isControlledChain_controlledPathLaw x₀ n π
  have hProb : IsProbabilityMeasure P := hctrl.isProbabilityMeasure
  rw [integral_fintype Integrable.of_finite]
  change ∑ w : Fin (n + 1) → Fin d,
    P.real {w} * (f (pathPrefix w k.1 k.2.le) * martingaleDiff π k x w) = 0
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (n + 1) → Fin d))
    (fun w ↦ pathPrefix w k.1 k.2.le)]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hpull :
      ∑ w ∈ Finset.univ.filter (fun w ↦ pathPrefix w k.1 k.2.le = u),
          P.real {w} * (f (pathPrefix w k.1 k.2.le) * martingaleDiff π k x w) =
        f u * ∑ w ∈ Finset.univ.filter (fun w ↦ pathPrefix w k.1 k.2.le = u),
          P.real {w} * martingaleDiff π k x w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [(Finset.mem_filter.mp hw).2]; ring
  rw [hpull]
  suffices hzero :
      ∑ w ∈ Finset.univ.filter (fun w ↦ pathPrefix w k.1 k.2.le = u),
          P.real {w} * martingaleDiff π k x w = 0 by rw [hzero, mul_zero]
  have hsplit :
      ∑ w ∈ Finset.univ.filter (fun w ↦ pathPrefix w k.1 k.2.le = u),
          P.real {w} * martingaleDiff π k x w =
        (∑ w ∈ Finset.univ.filter (fun w ↦ pathPrefix w k.1 k.2.le = u ∧ w k.succ = x),
            P.real {w}) -
          probVec (π k u) x *
            ∑ w ∈ Finset.univ.filter (fun w ↦ pathPrefix w k.1 k.2.le = u), P.real {w} := by
    have h1 :
        ∑ w ∈ Finset.univ.filter (fun w ↦ pathPrefix w k.1 k.2.le = u),
            P.real {w} * martingaleDiff π k x w =
          (∑ w ∈ Finset.univ.filter (fun w ↦ pathPrefix w k.1 k.2.le = u),
              if w k.succ = x then P.real {w} else 0) -
            (∑ w ∈ Finset.univ.filter (fun w ↦ pathPrefix w k.1 k.2.le = u),
              P.real {w} * probVec (π k u) x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      dsimp only [martingaleDiff]; rw [(Finset.mem_filter.mp hw).2]; split_ifs <;> ring
    rw [h1, ← Finset.sum_mul, mul_comm (probVec (π k u) x)]
    congr 1; rw [← Finset.sum_filter, Finset.filter_filter]
  rw [hsplit]
  have hmeas_sum (s : Finset (Fin (n + 1) → Fin d)) :
      ∑ w ∈ s, P.real {w} = P.real (s : Set (Fin (n + 1) → Fin d)) := by
    rw [Measure.real, ← MeasureTheory.sum_measure_singleton (μ := P) (s := s),
      ENNReal.toReal_sum fun w _ ↦ measure_ne_top P {w}]; rfl
  rw [hmeas_sum, hmeas_sum]
  have hset1 :
      ((Finset.univ.filter (fun w : Fin (n + 1) → Fin d ↦
          pathPrefix w k.1 k.2.le = u ∧ w k.succ = x) : Finset _) : Set _) =
        {w | pathPrefix w k.1 k.2.le = u ∧ w k.succ = x} := by ext w; simp
  have hset2 :
      ((Finset.univ.filter (fun w : Fin (n + 1) → Fin d ↦
          pathPrefix w k.1 k.2.le = u) : Finset _) : Set _) =
        {w | pathPrefix w k.1 k.2.le = u} := by ext w; simp
  rw [hset1, hset2]
  have hstep := hctrl.measure_prefix_succ k u x
  have hlint :
      ∫⁻ w in {w | pathPrefix w k.1 k.2.le = u},
          ENNReal.ofReal (probVec (π k (pathPrefix w k.1 k.2.le)) x) ∂P =
        ENNReal.ofReal (probVec (π k u) x) * P {w | pathPrefix w k.1 k.2.le = u} := by
    have hcongr :
        ∫⁻ w in {w | pathPrefix w k.1 k.2.le = u},
            ENNReal.ofReal (probVec (π k (pathPrefix w k.1 k.2.le)) x) ∂P =
          ∫⁻ _ in {w | pathPrefix w k.1 k.2.le = u}, ENNReal.ofReal (probVec (π k u) x) ∂P := by
      refine setLIntegral_congr_fun (MeasurableSet.of_discrete) fun w hw ↦ ?_
      rw [Set.mem_ofPred_eq] at hw; rw [hw]
    rw [hcongr, setLIntegral_const]
  rw [hlint] at hstep
  have hreal := congrArg ENNReal.toReal hstep
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (probVec_nonneg _ _)] at hreal
  change P.real {w | pathPrefix w k.1 k.2.le = u ∧ w k.succ = x} -
    probVec (π k u) x * P.real {w | pathPrefix w k.1 k.2.le = u} = 0
  rw [Measure.real, Measure.real, hreal, sub_self]

/-- Orthogonal $L^2$ expectation bound for `weightedMartingale` up to step `m ≤ n`. -/
theorem integral_sq_weightedMartingale_le (x₀ : Fin d) {n : ℕ} (π : FeedbackPolicy d n)
    (coeff : Fin n → ℝ) (x : Fin d) :
    ∀ m ≤ n, ∫ w, (weightedMartingale π coeff x m w) ^ 2 ∂(controlledPathLaw x₀ n π) ≤
      ∑ k : Fin n, if k.1 < m then (coeff k) ^ 2 else 0 := by
  let P := controlledPathLaw x₀ n π
  have hProb : IsProbabilityMeasure P := (isControlledChain_controlledPathLaw x₀ n π).1
  intro m
  induction m with
  | zero => intro _; simp [weightedMartingale_zero]
  | succ m ih =>
    intro hmn
    have hm : m < n := Nat.lt_of_succ_le hmn
    let k₀ : Fin n := ⟨m, hm⟩
    have hexpand :
        (fun w ↦ (weightedMartingale π coeff x (m + 1) w) ^ 2) =
          fun w ↦ (weightedMartingale π coeff x m w) ^ 2 +
            (2 * coeff k₀) * (weightedMartingale π coeff x m w * martingaleDiff π k₀ x w) +
            (coeff k₀) ^ 2 * (martingaleDiff π k₀ x w) ^ 2 := by
      funext w; rw [weightedMartingale_succ π coeff x hm w]; ring
    rw [hexpand,
      integral_add (f := fun w ↦ (weightedMartingale π coeff x m w) ^ 2 +
          (2 * coeff k₀) * (weightedMartingale π coeff x m w * martingaleDiff π k₀ x w))
        Integrable.of_finite Integrable.of_finite,
      integral_add (f := fun w ↦ (weightedMartingale π coeff x m w) ^ 2)
        Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const_mul]
    have hcross : ∫ w, weightedMartingale π coeff x m w * martingaleDiff π k₀ x w ∂P = 0 := by
      let f : (Fin (k₀.1 + 1) → Fin d) → ℝ := fun u ↦
        weightedMartingale π coeff x m
          (fun i : Fin (n + 1) ↦ if hi : i.1 < m + 1 then u ⟨i.1, hi⟩ else x₀)
      have hfeq : ∀ w, weightedMartingale π coeff x m w = f (pathPrefix w k₀.1 k₀.2.le) := fun w ↦
        weightedMartingale_eq_of_pathPrefix_eq π coeff x hm.le
          (by ext i; simp only [pathPrefix_apply, i.2, ↓reduceDIte])
      simpa only [hfeq] using integral_mul_martingaleDiff_eq_zero x₀ π k₀ x f
    have hsq : ∫ w, (martingaleDiff π k₀ x w) ^ 2 ∂P ≤ 1 := by
      calc
        ∫ w, (martingaleDiff π k₀ x w) ^ 2 ∂P ≤ ∫ _ : Fin (n + 1) → Fin d, (1 : ℝ) ∂P := by
          refine integral_mono Integrable.of_finite Integrable.of_finite fun w ↦ ?_
          have h := abs_martingaleDiff_le_one π k₀ x w
          nlinarith [abs_le.mp h]
        _ = 1 := by simp
    have hsum :
        (∑ k : Fin n, if k.1 < m + 1 then (coeff k) ^ 2 else 0) =
          (∑ k : Fin n, if k.1 < m then (coeff k) ^ 2 else 0) + (coeff k₀) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
      simp only [k₀, Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      have hiff : k.1 < m + 1 ↔ k.1 < m := by omega
      simp only [hiff]
    rw [hcross, mul_zero, add_zero, hsum]
    exact add_le_add (ih hm.le) ((mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (mul_one _))

/-- Running maximal magnitude `max_{m ≤ n} |∑_{k < m} coeff(k) Δ_k(x, w)|` of a weighted
martingale. -/
noncomputable def maxWeightedMartingale {n : ℕ} (π : FeedbackPolicy d n)
    (coeff : Fin n → ℝ) (x : Fin d) (w : Fin (n + 1) → Fin d) : ℝ :=
  (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
    (fun m ↦ |weightedMartingale π coeff x m w|)

/-- Unfolding formula for `maxWeightedMartingale`. -/
lemma maxWeightedMartingale_def {n : ℕ} (π : FeedbackPolicy d n) (coeff : Fin n → ℝ)
    (x : Fin d) (w : Fin (n + 1) → Fin d) :
    maxWeightedMartingale π coeff x w =
      (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
        (fun m ↦ |weightedMartingale π coeff x m w|) := rfl

/-- `maxWeightedMartingale` is everywhere nonnegative. -/
lemma maxWeightedMartingale_nonneg {n : ℕ} (π : FeedbackPolicy d n)
    (coeff : Fin n → ℝ) (x : Fin d) (w : Fin (n + 1) → Fin d) :
    0 ≤ maxWeightedMartingale π coeff x w :=
  (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |weightedMartingale π coeff x m w|)
    (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

/-- For any `m ≤ n`, `|weightedMartingale π coeff x m w| ≤ maxWeightedMartingale π coeff x w`. -/
lemma abs_weightedMartingale_le_max {n : ℕ} (π : FeedbackPolicy d n)
    (coeff : Fin n → ℝ) (x : Fin d) {m : ℕ} (hm : m ≤ n) (w : Fin (n + 1) → Fin d) :
    |weightedMartingale π coeff x m w| ≤ maxWeightedMartingale π coeff x w :=
  Finset.le_sup' (fun m ↦ |weightedMartingale π coeff x m w|)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

private lemma integral_sq_maxWeightedMartingale_le (x₀ : Fin d) {n : ℕ} (π : FeedbackPolicy d n)
    (coeff : Fin n → ℝ) (x : Fin d) :
    ∫ w, (maxWeightedMartingale π coeff x w) ^ 2 ∂(controlledPathLaw x₀ n π) ≤
      4 * ∑ k : Fin n, (coeff k) ^ 2 := by
  let P := controlledPathLaw x₀ n π
  have hProb : IsProbabilityMeasure P := (isControlledChain_controlledPathLaw x₀ n π).1
  let U := maxWeightedMartingale π coeff x
  let V := fun w ↦ |weightedMartingale π coeff x n w|
  have hmemU : MemLp U (ENNReal.ofReal (2 : ℝ)) P := by
    let C := (Finset.univ : Finset (Fin (n + 1) → Fin d)).sup'
      ⟨fun _ ↦ x₀, Finset.mem_univ _⟩ (fun w ↦ ‖U w‖)
    exact MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) C
      (Filter.Eventually.of_forall fun w ↦ Finset.le_sup' (fun w ↦ ‖U w‖) (Finset.mem_univ w))
  have hmemV : MemLp V (ENNReal.ofReal (2 : ℝ)) P := by
    let C := (Finset.univ : Finset (Fin (n + 1) → Fin d)).sup'
      ⟨fun _ ↦ x₀, Finset.mem_univ _⟩ (fun w ↦ ‖V w‖)
    exact MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) C
      (Filter.Eventually.of_forall fun w ↦ Finset.le_sup' (fun w ↦ ‖V w‖) (Finset.mem_univ w))
  have htail : ∀ lam > 0, lam * P.real {w | lam ≤ U w} ≤ ∫ w in {w | lam ≤ U w}, V w ∂P := by
    intro lam hlam
    let E : ℕ → Set (Fin (n + 1) → Fin d) := fun m ↦
      {w | lam ≤ |weightedMartingale π coeff x m w| ∧
        ∀ j < m, |weightedMartingale π coeff x j w| < lam}
    have hdisj : Pairwise (Function.onFun Disjoint (fun m : Fin (n + 1) ↦ E m.1)) := by
      intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro w hi hj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact (hj.2 i.1 hlt).not_ge hi.1
      · exact (hi.2 j.1 hgt).not_ge hj.1
    have hunion : {w | lam ≤ U w} = ⋃ m : Fin (n + 1), E m.1 := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, U, maxWeightedMartingale,
        Finset.le_sup'_iff, Finset.mem_range]
      constructor
      · intro hex; classical
        let m := Nat.find hex; have hm := Nat.find_spec hex
        refine ⟨⟨m, hm.1⟩, hm.2, fun j hj ↦ ?_⟩
        by_contra hge; push Not at hge; exact Nat.find_min hex hj ⟨hj.trans hm.1, hge⟩
      · rintro ⟨m, hm⟩; exact ⟨m.1, m.2, hm.1⟩
    rw [hunion, Measure.real, measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
      integral_iUnion (fun _ ↦ MeasurableSet.of_discrete) hdisj
        Integrable.of_finite.integrableOn, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hm_le : m.1 ≤ n := Nat.lt_succ_iff.mp m.2
    let sgn : (Fin (n + 1) → Fin d) → ℝ := fun w ↦
      if 0 ≤ weightedMartingale π coeff x m.1 w then 1 else -1
    have hstep1 : lam * P.real (E m.1) ≤ ∫ w in E m.1, |weightedMartingale π coeff x m.1 w| ∂P := by
      calc
        lam * P.real (E m.1) = ∫ _ in E m.1, lam ∂P := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ w in E m.1, |weightedMartingale π coeff x m.1 w| ∂P :=
          setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
            MeasurableSet.of_discrete fun _ hw ↦ hw.1
    have hstep2 :
        ∫ w in E m.1, |weightedMartingale π coeff x m.1 w| ∂P =
          ∫ w in E m.1, sgn w * weightedMartingale π coeff x n w ∂P := by
      have habs :
          ∫ w in E m.1, |weightedMartingale π coeff x m.1 w| ∂P =
            ∫ w in E m.1, sgn w * weightedMartingale π coeff x m.1 w ∂P := by
        refine setIntegral_congr_fun MeasurableSet.of_discrete fun w _ ↦ ?_
        dsimp only [sgn]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      rw [habs, ← sub_eq_zero, ← integral_sub Integrable.of_finite.integrableOn
        Integrable.of_finite.integrableOn]
      have hdiff : ∀ w,
          sgn w * weightedMartingale π coeff x m.1 w -
            sgn w * weightedMartingale π coeff x n w =
          -(∑ k : Fin n, if m.1 ≤ k.1 then sgn w * coeff k * martingaleDiff π k x w else 0) := by
        intro w
        have hsub :
            weightedMartingale π coeff x n w - weightedMartingale π coeff x m.1 w =
              ∑ k : Fin n, if m.1 ≤ k.1 then coeff k * martingaleDiff π k x w else 0 := by
          dsimp only [weightedMartingale]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [k.2, ↓reduceIte]; split_ifs <;> first | omega | ring
        rw [← mul_sub, ← neg_sub, mul_neg, hsub, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
      simp_rw [hdiff, integral_neg]
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite.integrableOn),
        neg_eq_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hmk
      · rw [← integral_indicator MeasurableSet.of_discrete]
        let extend (u : Fin (k.1 + 1) → Fin d) : Fin (n + 1) → Fin d :=
          fun i ↦ if hi : i.1 < k.1 + 1 then u ⟨i.1, hi⟩ else x₀
        let g : (Fin (k.1 + 1) → Fin d) → ℝ := fun u ↦
          if extend u ∈ E m.1 then sgn (extend u) * coeff k else 0
        have hgeq : ∀ w,
            (E m.1).indicator (fun w ↦ sgn w * coeff k * martingaleDiff π k x w) w =
              g (pathPrefix w k.1 k.2.le) * martingaleDiff π k x w := by
          intro w
          have hpref_k : pathPrefix (extend (pathPrefix w k.1 k.2.le)) k.1 k.2.le =
              pathPrefix w k.1 k.2.le := by
            ext i; simp only [pathPrefix_apply, extend, i.2, ↓reduceDIte]
          have hpref_j : ∀ j ≤ m.1,
              weightedMartingale π coeff x j (extend (pathPrefix w k.1 k.2.le)) =
                weightedMartingale π coeff x j w := fun j hj ↦
            weightedMartingale_eq_of_pathPrefix_eq π coeff x (hj.trans hm_le) <| by
              rw [← pathPrefix_pathPrefix _ (hj.trans hmk) k.2.le,
                ← pathPrefix_pathPrefix w (hj.trans hmk) k.2.le, hpref_k]
          have hmem_iff : extend (pathPrefix w k.1 k.2.le) ∈ E m.1 ↔ w ∈ E m.1 := by
            simp only [E, Set.mem_ofPred_eq, hpref_j m.1 le_rfl]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj ↦ by rw [← hpref_j j hj.le]; exact h2 j hj⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj ↦ by rw [hpref_j j hj.le]; exact h2 j hj⟩
          have hsgn_eq : sgn (extend (pathPrefix w k.1 k.2.le)) = sgn w := by
            simp only [sgn, hpref_j m.1 le_rfl]
          dsimp only [g, Set.indicator]; simp only [hmem_iff, hsgn_eq]; split_ifs <;> ring
        simp_rw [hgeq]
        exact integral_mul_martingaleDiff_eq_zero x₀ π k x g
      · simp
    have hstep3 :
        ∫ w in E m.1, sgn w * weightedMartingale π coeff x n w ∂P ≤ ∫ w in E m.1, V w ∂P := by
      refine setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
        MeasurableSet.of_discrete fun w _ ↦ ?_
      dsimp only [sgn, V]; split_ifs
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    exact hstep1.trans (hstep2.le.trans hstep3)
  have hdoob := integral_rpow_le_of_mul_measureReal_ge_le_setIntegral (μ := P) (p := 2)
    (by norm_num) (Filter.Eventually.of_forall (maxWeightedMartingale_nonneg π coeff x))
    (Filter.Eventually.of_forall fun w ↦ abs_nonneg _) hmemU hmemV htail
  have hconst : ((2 : ℝ) / ((2 : ℝ) - 1)) ^ (2 : ℝ) = 4 := by norm_num
  rw [hconst] at hdoob
  have hU2 : (fun w ↦ U w ^ (2 : ℝ)) = fun w ↦ (U w) ^ 2 := funext fun w ↦ Real.rpow_two (U w)
  have hV2 : (fun w ↦ V w ^ (2 : ℝ)) = fun w ↦ (weightedMartingale π coeff x n w) ^ 2 :=
    funext fun w ↦ by rw [Real.rpow_two]; exact sq_abs _
  rw [hU2, hV2] at hdoob
  have hbd := integral_sq_weightedMartingale_le x₀ π coeff x n le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at hbd
  exact hdoob.trans (mul_le_mul_of_nonneg_left hbd (by norm_num))

private lemma integral_le_sqrt_integral_sq {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P] {f : α → ℝ} :
    ∫ a, f a ∂P ≤ Real.sqrt (∫ a, (f a) ^ 2 ∂P) := by
  have hvar : 0 ≤ ∫ a, (f a - ∫ b, f b ∂P) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp :
      ∫ a, (f a - ∫ b, f b ∂P) ^ 2 ∂P = (∫ a, (f a) ^ 2 ∂P) - (∫ a, f a ∂P) ^ 2 := by
    have hfun : (fun a ↦ (f a - ∫ b, f b ∂P) ^ 2) =
        fun a ↦ (f a) ^ 2 - (2 * ∫ b, f b ∂P) * f a + (∫ b, f b ∂P) ^ 2 :=
      funext fun a ↦ by ring
    rw [hfun,
      integral_add (f := fun a ↦ (f a) ^ 2 - (2 * ∫ b, f b ∂P) * f a)
        Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const]
    simp; ring
  rw [hexp] at hvar
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Chebyshev $L^2$ warm-up WLLN bound (`eq:515`): for `0 < T ≤ t_n` and `0 < ε₀`,
`Q_n(A_n) ≤ 2 d² / (ε₀² (a₀(n) + 2))`. -/
theorem prob_badEvent_le (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (x₀ : Fin d) {T c ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d))
    {n : ℕ} (hn : T ≤ timeNode n) :
    (controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n)).real (badEvent T q ε₀ n) ≤
      2 * (d : ℝ) ^ 2 / (ε₀ ^ 2 * ((warmupIndex T n + 2 : ℕ) : ℝ)) := by
  let π := lowerBoundPolicy A hA T c q u₃ ε₀ n
  let P := controlledPathLaw x₀ n π
  have hProb : IsProbabilityMeasure P := (isControlledChain_controlledPathLaw x₀ n π).1
  set a₀ := warmupIndex T n
  have ha₀_lt : a₀ < n := warmupIndex_lt_of_le_timeNode hT hn
  have ha₀_le : a₀ + 1 ≤ n := Nat.succ_le_of_lt ha₀_lt
  have hcoord : ∀ x : Fin d,
      ∫ w, (probVec (discreteEmp w (a₀ + 1)) x - probVec q x) ^ 2 ∂P ≤
        2 / ((a₀ + 2 : ℕ) : ℝ) := by
    intro x
    let coeff : Fin n → ℝ := fun _ ↦ 1
    have hdiff : ∀ w : Fin (n + 1) → Fin d,
        probVec (discreteEmp w (a₀ + 1)) x - probVec q x =
          ((a₀ + 2 : ℕ) : ℝ)⁻¹ *
            (((if w 0 = x then (1 : ℝ) else 0) - probVec q x) +
              weightedMartingale π coeff x (a₀ + 1) w) := by
      intro w
      rw [probVec_discreteEmp_of_le w ha₀_le x]
      have hsum_q : probVec q x = ((a₀ + 2 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin (a₀ + 2), probVec q x := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]
      nth_rw 1 [hsum_q]
      rw [← mul_sub, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
      congr 1; congr 1
      rw [weightedMartingale_def]
      dsimp only [coeff]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (i : Fin (a₀ + 1)) _ ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 ha₀_le⟩)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ ?_)
      have hi_le : i.1 ≤ a₀ := Nat.lt_succ_iff.mp i.2
      dsimp only [π]
      rw [martingaleDiff_def, lowerBoundPolicy_of_le A hA T c q u₃ ε₀ hi_le, one_mul]
      rfl
    have hpt : ∀ w,
        (probVec (discreteEmp w (a₀ + 1)) x - probVec q x) ^ 2 ≤
          (((a₀ + 2 : ℕ) : ℝ)⁻¹) ^ 2 *
            (2 + 2 * (weightedMartingale π coeff x (a₀ + 1) w) ^ 2) := by
      intro w; rw [hdiff w, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have h0 : |((if w 0 = x then (1 : ℝ) else 0) - probVec q x)| ≤ 1 := by
        have hq0 := probVec_nonneg q x; have hq1 := probVec_le_one q x
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      have h0sq : ((if w 0 = x then (1 : ℝ) else 0) - probVec q x) ^ 2 ≤ 1 := by
        rw [← sq_abs ((if w 0 = x then (1 : ℝ) else 0) - probVec q x)]
        exact pow_le_pow_left₀ (abs_nonneg _) h0 2 |>.trans_eq (one_pow 2)
      nlinarith [sq_nonneg (((if w 0 = x then (1 : ℝ) else 0) - probVec q x) -
        weightedMartingale π coeff x (a₀ + 1) w)]
    have hmart := integral_sq_weightedMartingale_le x₀ π coeff x (a₀ + 1) ha₀_le
    have hcard : (∑ k : Fin n, if k.1 < a₀ + 1 then (coeff k) ^ 2 else 0) = ((a₀ + 1 : ℕ) : ℝ) := by
      dsimp only [coeff]; rw [← Finset.sum_filter]
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
      have hbij : (Finset.univ.filter fun k : Fin n ↦ k.1 < a₀ + 1).card =
          (Finset.univ : Finset (Fin (a₀ + 1))).card :=
        Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i _ ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 ha₀_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    rw [hcard] at hmart
    calc
      ∫ w, (probVec (discreteEmp w (a₀ + 1)) x - probVec q x) ^ 2 ∂P
          ≤ ∫ w, (((a₀ + 2 : ℕ) : ℝ)⁻¹) ^ 2 *
              (2 + 2 * (weightedMartingale π coeff x (a₀ + 1) w) ^ 2) ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = (((a₀ + 2 : ℕ) : ℝ)⁻¹) ^ 2 *
            (2 + 2 * ∫ w, (weightedMartingale π coeff x (a₀ + 1) w) ^ 2 ∂P) := by
          rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
            integral_const, integral_const_mul]; simp
      _ ≤ (((a₀ + 2 : ℕ) : ℝ)⁻¹) ^ 2 * (2 + 2 * ((a₀ + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = 2 / ((a₀ + 2 : ℕ) : ℝ) := by
          have hpos : ((a₀ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hcast : 2 + 2 * ((a₀ + 1 : ℕ) : ℝ) = 2 * ((a₀ + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast]; field_simp [hpos]
  have hl1sq :
      ∫ w, (l1Dist (discreteEmp w (a₀ + 1)) q) ^ 2 ∂P ≤
        2 * (d : ℝ) ^ 2 / ((a₀ + 2 : ℕ) : ℝ) := by
    have hcs : ∀ w : Fin (n + 1) → Fin d, (l1Dist (discreteEmp w (a₀ + 1)) q) ^ 2 ≤
        (d : ℝ) * ∑ x : Fin d, (probVec (discreteEmp w (a₀ + 1)) x - probVec q x) ^ 2 := by
      intro w; rw [l1Dist_def]
      simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
          (f := fun x ↦ |probVec (discreteEmp w (a₀ + 1)) x - probVec q x|)
    calc
      ∫ w, (l1Dist (discreteEmp w (a₀ + 1)) q) ^ 2 ∂P
          ≤ ∫ w, (d : ℝ) * ∑ x : Fin d,
              (probVec (discreteEmp w (a₀ + 1)) x - probVec q x) ^ 2 ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite hcs
      _ = (d : ℝ) * ∑ x : Fin d,
            ∫ w, (probVec (discreteEmp w (a₀ + 1)) x - probVec q x) ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      _ ≤ (d : ℝ) * ∑ _ : Fin d, (2 / ((a₀ + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hcoord x) (Nat.cast_nonneg d)
      _ = 2 * (d : ℝ) ^ 2 / ((a₀ + 2 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hmarkov : ε₀ ^ 2 * P.real (badEvent T q ε₀ n) ≤
      ∫ w, (l1Dist (discreteEmp w (a₀ + 1)) q) ^ 2 ∂P := by
    calc
      ε₀ ^ 2 * P.real (badEvent T q ε₀ n)
          = ∫ _ in badEvent T q ε₀ n, ε₀ ^ 2 ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ w in badEvent T q ε₀ n, (l1Dist (discreteEmp w (a₀ + 1)) q) ^ 2 ∂P :=
          setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
            MeasurableSet.of_discrete fun _ hw ↦ pow_le_pow_left₀ hε₀.le hw 2
      _ ≤ ∫ w, (l1Dist (discreteEmp w (a₀ + 1)) q) ^ 2 ∂P :=
          setIntegral_le_integral Integrable.of_finite
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hcomb := hmarkov.trans hl1sq
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hε₀) (by positivity))]
  have hmul := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ ((a₀ + 2 : ℕ) : ℝ))
  have hcancel : 2 * (d : ℝ) ^ 2 / ((a₀ + 2 : ℕ) : ℝ) * ((a₀ + 2 : ℕ) : ℝ) = 2 * (d : ℝ) ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  linarith

/-- The probability of `badEvent T q ε₀ n` vanishes as `n → ∞` (`eq:515`). -/
theorem tendsto_prob_badEvent_zero (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (x₀ : Fin d) {T c ε₀ : ℝ} (hT : 0 < T) (hε₀ : 0 < ε₀)
    (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d)) :
    Tendsto (fun n : ℕ ↦
        (controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n)).real (badEvent T q ε₀ n))
      atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ ↦
      (2 * (d : ℝ) ^ 2 / ε₀ ^ 2) * ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 2 * (d : ℝ) ^ 2 / ε₀ ^ 2)).mul
        (tendsto_inv_add_two_warmup_zero hT.le)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hup
  filter_upwards [tendsto_timeNode_atTop.eventually_ge_atTop T] with n hn
  exact (prob_badEvent_le A hA x₀ hT hε₀ q u₃ hn).trans_eq (by ring)

/-- Post-warm-up discrete martingale maximal error
`R_n(w) = ∑_x max_{m ≤ n} |∑_{a₀(n) + 1 ≤ k < m} (k + 2)⁻¹ Δ_k(x, w)|`. -/
noncomputable def martingaleMaxErr (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (T c : ℝ) (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d))
    (ε₀ : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin d) : ℝ :=
  ∑ x : Fin d, maxWeightedMartingale (lowerBoundPolicy A hA T c q u₃ ε₀ n)
    (fun k : Fin n ↦ if warmupIndex T n + 1 ≤ k.1 then ((k.1 + 2 : ℕ) : ℝ)⁻¹ else 0) x w

/-- Unfolding formula for `martingaleMaxErr`. -/
lemma martingaleMaxErr_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (T c : ℝ) (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d))
    (ε₀ : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin d) :
    martingaleMaxErr A hA T c q u₃ ε₀ n w =
      ∑ x : Fin d, maxWeightedMartingale (lowerBoundPolicy A hA T c q u₃ ε₀ n)
        (fun k : Fin n ↦ if warmupIndex T n + 1 ≤ k.1 then ((k.1 + 2 : ℕ) : ℝ)⁻¹ else 0)
        x w := rfl

/-- `martingaleMaxErr` is everywhere nonnegative. -/
lemma martingaleMaxErr_nonneg (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (T c : ℝ) (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d))
    (ε₀ : ℝ) (n : ℕ) (w : Fin (n + 1) → Fin d) :
    0 ≤ martingaleMaxErr A hA T c q u₃ ε₀ n w :=
  Finset.sum_nonneg fun _ _ ↦ maxWeightedMartingale_nonneg _ _ _ _

/-- Doob $L^2$ maximal expectation bound: `E[R_n] ≤ 2 d / √(a₀(n) + 2)`. -/
theorem integral_martingaleMaxErr_le (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (x₀ : Fin d) {T c ε₀ : ℝ} (hT : 0 < T) (q : ProbabilityMeasure (Fin d))
    (u₃ : ℝ → ProbabilityMeasure (Fin d)) {n : ℕ} (hn : T ≤ timeNode n) :
    ∫ w, martingaleMaxErr A hA T c q u₃ ε₀ n w
        ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n)) ≤
      2 * (d : ℝ) / Real.sqrt ((warmupIndex T n + 2 : ℕ) : ℝ) := by
  let π := lowerBoundPolicy A hA T c q u₃ ε₀ n
  let P := controlledPathLaw x₀ n π
  have hProb : IsProbabilityMeasure P := (isControlledChain_controlledPathLaw x₀ n π).1
  let coeff : Fin n → ℝ := fun k ↦
    if warmupIndex T n + 1 ≤ k.1 then ((k.1 + 2 : ℕ) : ℝ)⁻¹ else 0
  have ha₀_le : warmupIndex T n + 1 ≤ n := Nat.succ_le_of_lt (warmupIndex_lt_of_le_timeNode hT hn)
  have hsum_coeff : ∑ k : Fin n, (coeff k) ^ 2 ≤ ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹ := by
    have hrew : ∑ k : Fin n, (coeff k) ^ 2 =
        ∑ k ∈ Finset.Ico (warmupIndex T n + 1) n, (((k + 2 : ℕ) : ℝ)⁻¹) ^ 2 := by
      dsimp only [coeff]
      have hzero : ∀ k : Fin n,
          (if warmupIndex T n + 1 ≤ k.1 then ((k.1 + 2 : ℕ) : ℝ)⁻¹ else 0) ^ 2 =
            if warmupIndex T n + 1 ≤ k.1 then (((k.1 + 2 : ℕ) : ℝ)⁻¹) ^ 2 else 0 := by
        intro k; split_ifs <;> simp
      simp_rw [hzero, ← Finset.sum_filter]
      exact Finset.sum_bij (fun (k : Fin n) _ ↦ k.1)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hrew]
    simpa only [Nat.add_assoc] using sum_Ico_inv_sq_le (warmupIndex T n + 1) n ha₀_le
  have hcoord : ∀ x : Fin d,
      ∫ w, maxWeightedMartingale π coeff x w ∂P ≤
        2 / Real.sqrt ((warmupIndex T n + 2 : ℕ) : ℝ) := by
    intro x
    have hsq := (integral_sq_maxWeightedMartingale_le x₀ π coeff x).trans
      (mul_le_mul_of_nonneg_left hsum_coeff (by norm_num))
    calc
      ∫ w, maxWeightedMartingale π coeff x w ∂P
          ≤ Real.sqrt (∫ w, (maxWeightedMartingale π coeff x w) ^ 2 ∂P) :=
            integral_le_sqrt_integral_sq
      _ ≤ Real.sqrt (4 * ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹) := Real.sqrt_le_sqrt hsq
      _ = 2 / Real.sqrt ((warmupIndex T n + 2 : ℕ) : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv,
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              div_eq_mul_inv]
  calc
    ∫ w, martingaleMaxErr A hA T c q u₃ ε₀ n w ∂P
        = ∫ w, ∑ x : Fin d, maxWeightedMartingale π coeff x w ∂P := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          rw [martingaleMaxErr_def]
    _ = ∑ x : Fin d, ∫ w, maxWeightedMartingale π coeff x w ∂P :=
          integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
    _ ≤ ∑ _ : Fin d, (2 / Real.sqrt ((warmupIndex T n + 2 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun x _ ↦ hcoord x
    _ = 2 * (d : ℝ) / Real.sqrt ((warmupIndex T n + 2 : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The expected martingale maximal error vanishes as `n → ∞`. -/
theorem tendsto_integral_martingaleMaxErr_zero (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) {T c ε₀ : ℝ} (hT : 0 < T)
    (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d)) :
    Tendsto (fun n : ℕ ↦
        ∫ w, martingaleMaxErr A hA T c q u₃ ε₀ n w
          ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n)))
      atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ ↦
      (2 * (d : ℝ)) * (Real.sqrt ((warmupIndex T n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 2 * (d : ℝ))).mul (tendsto_inv_sqrt_add_two_warmup_zero hT.le)
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun n ↦
      integral_nonneg (martingaleMaxErr_nonneg A hA T c q u₃ ε₀ n))
    ?_ hup
  filter_upwards [tendsto_timeNode_atTop.eventually_ge_atTop T] with n hn
  exact (integral_martingaleMaxErr_le A hA x₀ hT q u₃ hn).trans_eq (div_eq_mul_inv _ _)

end MartingaleBounds

/-! ### 3. Piecewise-Control Discretization Overlap and Shifted Grönwall Estimate (`eq:516b`) -/

section GronwallBound

variable {d : ℕ}

/-- Union of left-boundary overlap intervals `⋃_{j=0}^{⌊T/c⌋₊} [j c, j c + η]` where shifted
piecewise-constant controls can straddle a jump point. -/
def overlapSet (T c η : ℝ) : Set ℝ :=
  ⋃ j ∈ Finset.range (Nat.floor (T / c) + 1), Set.Icc ((j : ℝ) * c) ((j : ℝ) * c + η)

/-- Unfolding formula for `overlapSet`. -/
lemma overlapSet_def (T c η : ℝ) :
    overlapSet T c η =
      ⋃ j ∈ Finset.range (Nat.floor (T / c) + 1), Set.Icc ((j : ℝ) * c) ((j : ℝ) * c + η) := rfl

/-- Measurability of `overlapSet`. -/
lemma measurableSet_overlapSet (T c η : ℝ) : MeasurableSet (overlapSet T c η) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc

private lemma volume_overlapSet_le (T c η : ℝ) :
    volume (overlapSet T c η) ≤ ENNReal.ofReal (((Nat.floor (T / c) + 1 : ℕ) : ℝ) * η) := by
  calc
    volume (overlapSet T c η)
        ≤ ∑ j ∈ Finset.range (Nat.floor (T / c) + 1),
            volume (Set.Icc ((j : ℝ) * c) ((j : ℝ) * c + η)) :=
          measure_biUnion_finset_le _ _
    _ = ∑ _ ∈ Finset.range (Nat.floor (T / c) + 1), ENNReal.ofReal η := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.volume_Icc, add_sub_cancel_left]
    _ = ENNReal.ofReal (((Nat.floor (T / c) + 1 : ℕ) : ℝ) * η) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private lemma piecewise_eq_of_not_mem_overlapSet {u₃ : ℝ → ProbabilityMeasure (Fin d)}
    {T c η : ℝ} (hc : 0 < c) (hu₃ : ∀ s : ℝ, u₃ s = u₃ ((⌊s / c⌋₊ : ℝ) * c))
    {s s' : ℝ} (hs : s ∈ Set.Icc 0 T) (hs'0 : 0 ≤ s') (hs'le : s' ≤ s)
    (hdiff : s - s' ≤ η) (hnot : s ∉ overlapSet T c η) : u₃ s' = u₃ s := by
  let j := Nat.floor (s / c)
  have hj_le : j ≤ Nat.floor (T / c) :=
    Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hc.le)
  have hj_mem : j ∈ Finset.range (Nat.floor (T / c) + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
  have hj_le_s : (j : ℝ) * c ≤ s := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hs.1 hc.le))
  have hs_lt : s < ((j + 1 : ℕ) : ℝ) * c := by
    have h : s / c < ((j + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (s / c)
    exact (div_lt_iff₀ hc).mp h
  have hgt : (j : ℝ) * c + η < s := by
    by_contra hle; push Not at hle
    exact hnot (Set.mem_biUnion hj_mem ⟨hj_le_s, hle⟩)
  have hs'_ge : (j : ℝ) * c ≤ s' := by linarith
  have hs'_lt : s' < ((j + 1 : ℕ) : ℝ) * c := hs'le.trans_lt hs_lt
  have hfl' : Nat.floor (s' / c) = j := by
    rw [Nat.floor_eq_iff (div_nonneg hs'0 hc.le)]
    exact ⟨(le_div_iff₀ hc).mpr hs'_ge, (div_lt_iff₀ hc).mpr (by simpa [Nat.cast_add] using hs'_lt)⟩
  rw [hu₃ s', hu₃ s, hfl']

/-- Outside `overlapSet T c (2 (a₀(n) + 2)⁻¹)`, the shifted floor control evaluation
`u₃ (a(t_n - T + s) - t_{a₀(n) + 1})` equals `u₃ s`. -/
lemma shifted_timeFloor_u3_eq {u₃ : ℝ → ProbabilityMeasure (Fin d)}
    {T c : ℝ} (hc : 0 < c) (hu₃ : ∀ s : ℝ, u₃ s = u₃ ((⌊s / c⌋₊ : ℝ) * c))
    {n : ℕ} (hn : T ≤ timeNode n) {s : ℝ}
    (hs_ge : timeNode (warmupIndex T n + 1) - (timeNode n - T) ≤ s) (hs_le : s ≤ T)
    (hnot : s ∉ overlapSet T c (2 * ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹)) :
    u₃ (timeFloor (timeNode n - T + s) - timeNode (warmupIndex T n + 1)) = u₃ s := by
  set a₀ := warmupIndex T n
  set σ := timeNode n - T
  set σp := timeNode (a₀ + 1)
  have hσ_nn : 0 ≤ σ := sub_nonneg.mpr hn
  have hσ_lt_σp : σ < σp := lt_timeNode_timeIndex_succ hσ_nn
  have hgap : σp - σ ≤ ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
    have hle : timeNode a₀ ≤ σ := timeNode_timeIndex_le hσ_nn
    rw [show σp = timeNode a₀ + ((a₀ + 2 : ℕ) : ℝ)⁻¹ from timeNode_succ a₀]; linarith
  have hs_nn : 0 ≤ s := by linarith
  have hr_nn : 0 ≤ σ + s := by linarith
  have hk_ge : a₀ + 1 ≤ timeIndex (σ + s) := (le_timeIndex_iff hr_nn).mpr (by linarith)
  have hs'_nn : 0 ≤ timeFloor (σ + s) - σp := by
    rw [timeFloor_def]; exact sub_nonneg.mpr (strictMono_timeNode.monotone hk_ge)
  have hs'_le : timeFloor (σ + s) - σp ≤ s := by
    have h1 : timeFloor (σ + s) ≤ σ + s := timeFloor_le hr_nn
    linarith
  have hdiff_le : s - (timeFloor (σ + s) - σp) ≤ 2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
    have hfl := sub_timeFloor_le hr_nn
    have hinv : ((timeIndex (σ + s) + 2 : ℕ) : ℝ)⁻¹ ≤ ((a₀ + 2 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast (by omega : a₀ + 2 ≤ timeIndex (σ + s) + 2))
    linarith
  exact piecewise_eq_of_not_mem_overlapSet hc hu₃ ⟨hs_nn, hs_le⟩ hs'_nn hs'_le hdiff_le hnot

/-- Integral bound for a bounded nonnegative measurable function supported inside `overlapSet`. -/
lemma integral_le_of_support_subset_overlapSet {f : ℝ → ℝ} {T c η M a b : ℝ}
    (hf_meas : Measurable f) (hη : 0 ≤ η) (hM : 0 ≤ M) (hab : a ≤ b)
    (hf_nn : ∀ s ∈ Set.Icc a b, 0 ≤ f s) (hf_le : ∀ s ∈ Set.Icc a b, f s ≤ M)
    (hf_zero : ∀ s ∈ Set.Ico a b, s ∉ overlapSet T c η → f s = 0) :
    ∫ s in a..b, f s ≤ M * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * η := by
  have hint_f : IntervalIntegrable f volume a b :=
    intervalIntegrable_of_bound_on hf_meas (C := M) fun s hs ↦ by
      rw [Set.uIcc_of_le hab] at hs
      rw [abs_of_nonneg (hf_nn s hs)]; exact hf_le s hs
  let g : ℝ → ℝ := (overlapSet T c η).indicator (fun _ ↦ M)
  have hg_meas : Measurable g := measurable_const.indicator (measurableSet_overlapSet T c η)
  have hint_g : IntervalIntegrable g volume a b :=
    intervalIntegrable_of_bound_on hg_meas (C := M) fun s _ ↦ by
      dsimp only [g, Set.indicator]; split_ifs <;> simp [abs_of_nonneg hM, hM]
  have hae : f ≤ᵐ[volume.restrict (Set.Icc a b)] g := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ s ∂volume, s ≠ b := by
      rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton b
    filter_upwards [hne] with s hsb hs
    have hs_ico : s ∈ Set.Ico a b := ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
    dsimp only [g, Set.indicator]
    split_ifs with hmem
    · exact hf_le s hs
    · rw [hf_zero s hs_ico hmem]
  have h1 : ∫ s in a..b, f s ≤ ∫ s in a..b, g s :=
    intervalIntegral.integral_mono_ae_restrict hab hint_f hint_g hae
  have h2 : ∫ s in a..b, g s ≤ M * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * η := by
    rw [intervalIntegral.integral_of_le hab]
    have hg_int : Integrable g volume := by
      refine (integrable_indicator_iff (measurableSet_overlapSet T c η)).mpr ?_
      rw [IntegrableOn, integrable_const_iff]
      right
      exact ⟨by simpa only [Measure.restrict_apply_univ] using
        (volume_overlapSet_le T c η).trans_lt ENNReal.ofReal_lt_top⟩
    calc
      ∫ s in Set.Ioc a b, g s ∂volume
          ≤ ∫ s, g s ∂volume :=
            setIntegral_le_integral hg_int
              (Filter.Eventually.of_forall (Set.indicator_nonneg fun _ _ ↦ hM))
      _ = M * volume.real (overlapSet T c η) := by
            rw [integral_indicator (measurableSet_overlapSet T c η), setIntegral_const,
              smul_eq_mul, mul_comm]
      _ ≤ M * (((Nat.floor (T / c) + 1 : ℕ) : ℝ) * η) := by
            refine mul_le_mul_of_nonneg_left ?_ hM
            rw [Measure.real, ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hη)]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_overlapSet_le T c η)
      _ = M * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * η := by ring
  exact h1.trans h2

end GronwallBound

end Papers.arxiv_2205_09291
