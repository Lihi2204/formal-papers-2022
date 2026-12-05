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
public import Papers.arxiv_2205_09291.LowerConstruction

import PaperLib.Probability.SPDE.StochasticWave.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Shifted Trajectory Estimates, Entropy Bounds, and Laplace Principle Lower Bound

This module completes the proof of the Laplace principle lower bound for the empirical measure of a
linearly reinforced Markov chain on `Fin d` (Sections 4.2 and 4.3 of Budhiraja and Waterbury,
`arXiv:2205.09291v1`), building on the near-optimal control policy `lowerBoundPolicy`, the warm-up
WLLN (`prob_badEvent_le`), the Doob $L^2$ martingale maximal bound (`integral_martingaleMaxErr_le`),
and the discretization overlap lemmas from `LowerConstruction`:

1. **Pathwise shifted-trajectory Grönwall estimate (`eq:516b`)**:
   `l1Dist_shiftedInterpEmp_le_of_not_mem_badEvent` bounding `M̄^n(t) = L̄^n(t_n - T + t)` against
   `M₃(t)` uniformly on `[0, T]` on `(badEvent T q ε₀ n)ᶜ`.
2. **Lemma 11 (`lem:d1`)**: `limsup_expectation_F_le`, showing
   `limsup_{n → ∞} E[F(Ľ^n(0))] ≤ F(M₃(T)) + (2 ‖F‖ + 1) ε`.
3. **Lemma 12 (`lem:d23`)**: `limsup_expectation_relEnt_le`, showing
   `limsup_{n → ∞} E[R(β^n ‖ θ^n)] ≤ revCost A hA T u₃ M₃ + 2 ε`.
4. **Theorem 9 (`thm:lowbd`, Section 4.3)**: `laplace_lower_bound`.

## Main declarations

- `Papers.arxiv_2205_09291.l1Dist_shiftedInterpEmp_le_of_not_mem_badEvent`
- `Papers.arxiv_2205_09291.limsup_expectation_F_le`
- `Papers.arxiv_2205_09291.limsup_expectation_relEnt_le`
- `Papers.arxiv_2205_09291.laplace_lower_bound`

## Source correspondence

- Section 4.2 (, Lemma 11 , Lemma 12 ):
  `l1Dist_shiftedInterpEmp_le_of_not_mem_badEvent`, `limsup_expectation_F_le`,
  `limsup_expectation_relEnt_le`.
- Section 4.3 (, Theorem 9 ): `laplace_lower_bound`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2205_09291

/-! ### 1. Pathwise Shifted-Trajectory Grönwall Estimate (`eq:516b`) -/

section GronwallBound

variable {d : ℕ}

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun r : ℝ ↦ ∑ i ∈ s, f i r) volume a b := by
  have hsum := IntervalIntegrable.sum s hf
  have hfn : (∑ i ∈ s, f i) = fun r : ℝ ↦ ∑ i ∈ s, f i r := by ext r; simp
  rwa [hfn] at hsum

private noncomputable def policyPiece {n : ℕ} (hn : 1 ≤ n) (π : FeedbackPolicy d n)
    (w : Fin (n + 1) → Fin d) (r : ℝ) : ProbabilityMeasure (Fin d) :=
  π ⟨min (timeIndex r) (n - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩
    (pathPrefix w (min (timeIndex r) (n - 1))
      (Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le n 1)))

private lemma feedbackPolicy_congr {n : ℕ} (π : FeedbackPolicy d n)
    {w : Fin (n + 1) → Fin d} {j₁ j₂ : Fin n} (h : j₁.1 = j₂.1) :
    π j₁ (pathPrefix w j₁.1 j₁.2.le) = π j₂ (pathPrefix w j₂.1 j₂.2.le) := by
  cases Fin.ext h
  rfl

private lemma policyPiece_eq_of_lt {n : ℕ} (hn : 1 ≤ n) (π : FeedbackPolicy d n)
    (w : Fin (n + 1) → Fin d) {r : ℝ} (hk : timeIndex r < n) :
    policyPiece hn π w r =
      π ⟨timeIndex r, hk⟩ (pathPrefix w (timeIndex r) hk.le) :=
  feedbackPolicy_congr π (min_eq_left (Nat.le_pred_of_lt hk))

private lemma measurable_probVec_policyPiece {n : ℕ} (hn : 1 ≤ n) (π : FeedbackPolicy d n)
    (w : Fin (n + 1) → Fin d) (x : Fin d) :
    Measurable (fun r : ℝ ↦ probVec (policyPiece hn π w r) x) :=
  (measurable_from_nat (f := fun k : ℕ ↦
    probVec (π ⟨min k (n - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩
      (pathPrefix w (min k (n - 1))
        (Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le n 1)))) x)).comp measurable_timeIndex

private lemma integral_martingale_piecewise {n l m : ℕ} (hn : 1 ≤ n) (π : FeedbackPolicy d n)
    (w : Fin (n + 1) → Fin d) (x : Fin d) (hlm : l ≤ m) (hmn : m ≤ n) :
    ∫ r in timeNode l..timeNode m,
        ((if w ⟨min (timeIndex r + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
            (1 : ℝ) else 0) - probVec (policyPiece hn π w r) x) =
      weightedMartingale π
        (fun j : Fin n ↦ if l ≤ j.1 then ((j.1 + 2 : ℕ) : ℝ)⁻¹ else 0) x m w := by
  let h : ℕ → ℝ := fun j ↦
    ((j + 2 : ℕ) : ℝ)⁻¹ *
      ((if w ⟨min (j + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
          (1 : ℝ) else 0) -
        probVec (π ⟨min j (n - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩
          (pathPrefix w (min j (n - 1))
            (Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le n 1)))) x)
  have hstep :
      ∫ r in timeNode l..timeNode m,
          ((if w ⟨min (timeIndex r + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
              (1 : ℝ) else 0) - probVec (policyPiece hn π w r) x) =
        ∑ j ∈ Finset.Ico l m, h j := by
    rw [← integral_stepWeight_mul_piecewise h hlm]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [h, policyPiece]
    rw [stepWeight_def, ← mul_assoc]
    have hpos : ((timeIndex r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast : ((timeIndex r : ℝ) + 2) = ((timeIndex r + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, mul_inv_cancel₀ hpos, one_mul]
  rw [hstep]
  rw [weightedMartingale_def]
  have hcond : ∀ j : Fin n,
      (if j.1 < m then (if l ≤ j.1 then ((j.1 + 2 : ℕ) : ℝ)⁻¹ else 0) * martingaleDiff π j x w
        else 0) =
      if l ≤ j.1 ∧ j.1 < m then ((j.1 + 2 : ℕ) : ℝ)⁻¹ * martingaleDiff π j x w else 0 := by
    intro j; split_ifs <;> first | omega | simp
  simp_rw [hcond, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (j : ℕ) hj ↦ ⟨j, (Finset.mem_Ico.mp hj).2.trans_le hmn⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hj⟩)
    (fun _ _ _ _ heq ↦ congrArg Fin.val heq)
    (fun j hj ↦ ⟨j.1, Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2, rfl⟩)
    (fun j hj ↦ ?_)
  have hj_lt : j < n := (Finset.mem_Ico.mp hj).2.trans_le hmn
  have hmin1 : min (j + 1) n = j + 1 := min_eq_left (Nat.succ_le_of_lt hj_lt)
  have hmin2 : min j (n - 1) = j := min_eq_left (by omega)
  dsimp only [h]
  rw [martingaleDiff_def]
  have hπ := feedbackPolicy_congr π (w := w) (j₁ := ⟨min j (n - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩)
    (j₂ := ⟨j, hj_lt⟩) hmin2
  have hw1 :
      w ⟨min (j + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ =
        w ⟨j + 1, Nat.succ_lt_succ hj_lt⟩ :=
    congrArg w (Fin.ext hmin1)
  simp only [Fin.succ_mk]
  rw [hw1, hπ]

private lemma shifted_tail_forcing_le (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {T c ε₀ : ℝ} (hc : 0 < c)
    {q : ProbabilityMeasure (Fin d)} {u₃ : ℝ → ProbabilityMeasure (Fin d)}
    (hu₃_meas : Measurable u₃) (hu₃_pw : ∀ s : ℝ, u₃ s = u₃ ((⌊s / c⌋₊ : ℝ) * c))
    {n : ℕ} (hn : T ≤ timeNode n) (hn1 : 1 ≤ n) {w : Fin (n + 1) → Fin d}
    (hw : w ∉ badEvent T q ε₀ n) {u : ℝ}
    (hu_gt : timeNode (warmupIndex T n + 1) - (timeNode n - T) < u) (hu_le : u ≤ T) :
    (∑ x : Fin d,
        |∫ s in (timeNode (warmupIndex T n + 1) - (timeNode n - T))..u,
          ((if w ⟨min (timeIndex (timeNode n - T + s) + 1) n,
              Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0) -
            probVec (u₃ s) x)|) ≤
      (2 + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) * ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹ +
        martingaleMaxErr A hA T c q u₃ ε₀ n w := by
  set a₀ := warmupIndex T n
  set σ := timeNode n - T
  set σp := timeNode (a₀ + 1)
  have hσ_nn : 0 ≤ σ := sub_nonneg.mpr hn
  have hσ_lt_σp : σ < σp := lt_timeNode_timeIndex_succ hσ_nn
  let π := lowerBoundPolicy A hA T c q u₃ ε₀ n
  let Λ : ℝ → Fin d → ℝ := fun r x ↦
    if w ⟨min (timeIndex r + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then 1 else 0
  have hΛ_meas (x : Fin d) : Measurable (fun r : ℝ ↦ Λ r x) :=
    (measurable_from_nat (f := fun k ↦ if w ⟨min (k + 1) n,
      Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0)).comp measurable_timeIndex
  have hΛ_int (x : Fin d) (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ Λ (σ + s) x) volume a b :=
    intervalIntegrable_of_bound_on ((hΛ_meas x).comp (measurable_const.add measurable_id)) (C := 1)
      fun _ _ ↦ by dsimp only [Λ, Function.comp_apply]; split_ifs <;> norm_num
  have hμ_int (x : Fin d) (a b : ℝ) :
      IntervalIntegrable (fun s : ℝ ↦ probVec (policyPiece hn1 π w (σ + s)) x) volume a b :=
    intervalIntegrable_of_bound_on
      ((measurable_probVec_policyPiece hn1 π w x).comp (measurable_const.add measurable_id))
      (C := 1) fun _ _ ↦ by
        dsimp only [Function.comp_apply]
        rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _
  have hu3_int (x : Fin d) (a b : ℝ) :
      IntervalIntegrable (fun s : ℝ ↦ probVec (u₃ s) x) volume a b :=
    intervalIntegrable_of_bound_on ((measurable_probVec x).comp hu₃_meas) (C := 1)
      fun _ _ ↦ by
        dsimp only [Function.comp_apply]
        rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _
  -- Mismatch part `policyPiece - u₃` via `overlapSet`.
  have hmismatch :
      (∑ x : Fin d, |∫ s in (σp - σ)..u,
          (probVec (policyPiece hn1 π w (σ + s)) x - probVec (u₃ s) x)|) ≤
        4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
    let g : ℝ → ℝ := fun s ↦ l1Dist (policyPiece hn1 π w (σ + s)) (u₃ s)
    have hg_meas : Measurable g := by
      change Measurable fun s ↦
        ∑ x : Fin d, |probVec (policyPiece hn1 π w (σ + s)) x - probVec (u₃ s) x|
      exact Finset.measurable_sum _ fun x _ ↦
        continuous_abs.measurable.comp
          (((measurable_probVec_policyPiece hn1 π w x).comp
              (measurable_const.add measurable_id)).sub
            ((measurable_probVec x).comp hu₃_meas))
    have hg_zero : ∀ s ∈ Set.Ico (σp - σ) u,
        s ∉ overlapSet T c (2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹) → g s = 0 := by
      intro s hs hnot
      have hs_nn : 0 ≤ s := by linarith [hs.1, hσ_lt_σp]
      have hr_nn : 0 ≤ σ + s := by linarith
      have hk_ge : a₀ + 1 ≤ timeIndex (σ + s) := (le_timeIndex_iff hr_nn).mpr (by linarith [hs.1])
      have hk_lt : timeIndex (σ + s) < n := by
        have := (timeIndex_le_iff hr_nn).mpr
          (show σ + s < timeNode ((n - 1) + 1) by
            rw [Nat.sub_add_cancel hn1]; linarith [hs.2, hu_le])
        omega
      have hμ_val : policyPiece hn1 π w (σ + s) = u₃ (timeFloor (σ + s) - σp) := by
        rw [policyPiece_eq_of_lt hn1 π w hk_lt, timeFloor_def]
        exact lowerBoundPolicy_of_gt_good A hA hc q u₃ ε₀ hn (Nat.lt_of_succ_le hk_ge) hw
      dsimp only [g]
      rw [hμ_val, shifted_timeFloor_u3_eq hc hu₃_pw hn hs.1 (hs.2.le.trans hu_le) hnot, l1Dist_self]
    calc
      ∑ x : Fin d, |∫ s in (σp - σ)..u,
          (probVec (policyPiece hn1 π w (σ + s)) x - probVec (u₃ s) x)|
          ≤ ∑ x : Fin d, ∫ s in (σp - σ)..u,
              |probVec (policyPiece hn1 π w (σ + s)) x - probVec (u₃ s) x| :=
            Finset.sum_le_sum fun x _ ↦ intervalIntegral.abs_integral_le_integral_abs hu_gt.le
      _ = ∫ s in (σp - σ)..u, g s :=
            (intervalIntegral.integral_finsetSum fun x _ ↦
              ((hμ_int x _ _).sub (hu3_int x _ _)).abs).symm
      _ ≤ 2 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * (2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹) :=
            integral_le_of_support_subset_overlapSet hg_meas (by positivity) (by norm_num) hu_gt.le
              (fun _ _ ↦ l1Dist_nonneg _ _) (fun _ _ ↦ l1Dist_le_two _ _) hg_zero
      _ = 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by ring
  -- Martingale part `Λ - policyPiece` via `martingaleMaxErr` + fractional tail `≤ 2 (a₀ + 2)⁻¹`.
  have hmart :
      (∑ x : Fin d, |∫ s in (σp - σ)..u, (Λ (σ + s) x - probVec (policyPiece hn1 π w (σ + s)) x)|) ≤
        2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + martingaleMaxErr A hA T c q u₃ ε₀ n w := by
    have hσu_nn : 0 ≤ σ + u := by linarith
    set k := timeIndex (σ + u)
    have hk_ge : a₀ + 1 ≤ k := (le_timeIndex_iff hσu_nn).mpr (by linarith)
    have hk_le : k ≤ n := by
      by_contra hgt; push Not at hgt
      have h1 : timeNode (n + 1) ≤ σ + u := (le_timeIndex_iff hσu_nn).mp hgt
      linarith [strictMono_timeNode (Nat.lt_succ_self n)]
    have htk_le : timeNode k ≤ σ + u := timeNode_timeIndex_le hσu_nn
    have hrem_gap : (σ + u) - timeNode k ≤ ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
      have h1 := sub_timeFloor_le hσu_nn
      rw [timeFloor_def] at h1
      exact h1.trans (inv_anti₀ (by positivity) (by exact_mod_cast (by omega : a₀ + 2 ≤ k + 2)))
    let coeff : Fin n → ℝ := fun j ↦ if a₀ + 1 ≤ j.1 then ((j.1 + 2 : ℕ) : ℝ)⁻¹ else 0
    have hint_r (x : Fin d) (a b : ℝ) :
        IntervalIntegrable (fun r : ℝ ↦ Λ r x - probVec (policyPiece hn1 π w r) x) volume a b :=
      (intervalIntegrable_of_bound_on (hΛ_meas x) (C := 1) fun _ _ ↦ by
          dsimp only [Λ]; split_ifs <;> norm_num).sub
        (intervalIntegrable_of_bound_on (measurable_probVec_policyPiece hn1 π w x) (C := 1)
          fun _ _ ↦ by rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _)
    have hsplit_x (x : Fin d) :
        ∫ s in (σp - σ)..u, (Λ (σ + s) x - probVec (policyPiece hn1 π w (σ + s)) x) =
          weightedMartingale π coeff x k w +
            ∫ r in timeNode k..(σ + u), (Λ r x - probVec (policyPiece hn1 π w r) x) := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun r ↦ Λ r x - probVec (policyPiece hn1 π w r) x) σ (a := σp - σ) (b := u)
      rw [add_sub_cancel] at hcomp
      rw [hcomp, ← intervalIntegral.integral_add_adjacent_intervals
        (hint_r x σp (timeNode k)) (hint_r x (timeNode k) (σ + u))]
      congr 1
      exact integral_martingale_piecewise hn1 π w x hk_ge hk_le
    have hrem_sum :
        (∑ x : Fin d, |∫ r in timeNode k..(σ + u), (Λ r x - probVec (policyPiece hn1 π w r) x)|) ≤
          2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
      calc
        ∑ x : Fin d, |∫ r in timeNode k..(σ + u), (Λ r x - probVec (policyPiece hn1 π w r) x)|
            ≤ ∑ x : Fin d, ∫ r in timeNode k..(σ + u),
                |Λ r x - probVec (policyPiece hn1 π w r) x| :=
              Finset.sum_le_sum fun x _ ↦ intervalIntegral.abs_integral_le_integral_abs htk_le
        _ = ∫ r in timeNode k..(σ + u), ∑ x : Fin d, |Λ r x - probVec (policyPiece hn1 π w r) x| :=
              (intervalIntegral.integral_finsetSum fun x _ ↦ (hint_r x _ _).abs).symm
        _ ≤ ∫ _ in timeNode k..(σ + u), (2 : ℝ) := by
              refine intervalIntegral.integral_mono_on htk_le
                (intervalIntegrable_finset_sum Finset.univ fun x _ ↦ (hint_r x _ _).abs)
                intervalIntegrable_const fun r _ ↦ ?_
              let y := w ⟨min (timeIndex r + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
              let δy : ProbabilityMeasure (Fin d) := ⟨Measure.dirac y, inferInstance⟩
              have h2 := l1Dist_le_two δy (policyPiece hn1 π w r)
              rw [l1Dist_def] at h2
              exact h2.trans_eq' (Finset.sum_congr rfl fun x _ ↦ by
                simp only [Λ, δy, y, probVec_dirac, eq_comm])
        _ = 2 * ((σ + u) - timeNode k) := by simp [mul_comm]
        _ ≤ 2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hrem_gap (by norm_num)
    have hmax_sum :
        (∑ x : Fin d, |weightedMartingale π coeff x k w|) ≤
          martingaleMaxErr A hA T c q u₃ ε₀ n w :=
      Finset.sum_le_sum fun x _ ↦ abs_weightedMartingale_le_max π coeff x hk_le w
    calc
      ∑ x : Fin d, |∫ s in (σp - σ)..u, (Λ (σ + s) x - probVec (policyPiece hn1 π w (σ + s)) x)|
          ≤ (∑ x : Fin d, |weightedMartingale π coeff x k w|) +
            (∑ x : Fin d,
              |∫ r in timeNode k..(σ + u), (Λ r x - probVec (policyPiece hn1 π w r) x)|) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun x _ ↦ by rw [hsplit_x x]; exact abs_add_le _ _
      _ ≤ martingaleMaxErr A hA T c q u₃ ε₀ n w + 2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ :=
          add_le_add hmax_sum hrem_sum
      _ = 2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + martingaleMaxErr A hA T c q u₃ ε₀ n w := add_comm _ _
  -- Combine `hmart` and `hmismatch`.
  calc
    ∑ x : Fin d, |∫ s in (σp - σ)..u, (Λ (σ + s) x - probVec (u₃ s) x)|
        ≤ (∑ x : Fin d,
              |∫ s in (σp - σ)..u, (Λ (σ + s) x - probVec (policyPiece hn1 π w (σ + s)) x)|) +
          (∑ x : Fin d,
            |∫ s in (σp - σ)..u,
              (probVec (policyPiece hn1 π w (σ + s)) x - probVec (u₃ s) x)|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have heq :
              ∫ s in (σp - σ)..u, (Λ (σ + s) x - probVec (u₃ s) x) =
                (∫ s in (σp - σ)..u, (Λ (σ + s) x - probVec (policyPiece hn1 π w (σ + s)) x)) +
                (∫ s in (σp - σ)..u,
                  (probVec (policyPiece hn1 π w (σ + s)) x - probVec (u₃ s) x)) := by
            rw [← intervalIntegral.integral_add
              ((hΛ_int x _ _).sub (hμ_int x _ _)) ((hμ_int x _ _).sub (hu3_int x _ _))]
            refine intervalIntegral.integral_congr fun _ _ ↦ by ring
          rw [heq]; exact abs_add_le _ _
    _ ≤ (2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + martingaleMaxErr A hA T c q u₃ ε₀ n w) +
          4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ :=
        add_le_add hmart hmismatch
    _ = (2 + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ +
          martingaleMaxErr A hA T c q u₃ ε₀ n w := by ring

private lemma l1Dist_shiftedInterpEmp_le_exact_of_not_mem_badEvent (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {T c ε₀ : ℝ} (hT : 0 < T) (hc : 0 < c)
    {q : ProbabilityMeasure (Fin d)} {u₃ : ℝ → ProbabilityMeasure (Fin d)}
    (hu₃_meas : Measurable u₃) (hu₃_pw : ∀ s : ℝ, u₃ s = u₃ ((⌊s / c⌋₊ : ℝ) * c))
    {M₃ : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (hM₃ : ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d,
      probVec (M₃ t.toNNReal) x = probVec q x + (∫ s in (0 : ℝ)..t, probVec (u₃ s) x) -
        ∫ s in (0 : ℝ)..t, probVec (M₃ s.toNNReal) x)
    {n : ℕ} (hn : T ≤ timeNode n) {w : Fin (n + 1) → Fin d} (hw : w ∉ badEvent T q ε₀ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    l1Dist (interpEmp w (timeNode n - T + t).toNNReal) (M₃ t.toNNReal) ≤
      ((6 + 2 * T + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) *
          ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹ +
        l1Dist (discreteEmp w (warmupIndex T n + 1)) q +
        martingaleMaxErr A hA T c q u₃ ε₀ n w) * Real.exp T := by
  set a₀ := warmupIndex T n
  set σ := timeNode n - T
  set σp := timeNode (a₀ + 1)
  have hσ_nn : 0 ≤ σ := sub_nonneg.mpr hn
  have ha₀_lt : a₀ < n := warmupIndex_lt_of_le_timeNode hT hn
  have ha₀_le : a₀ + 1 ≤ n := Nat.succ_le_of_lt ha₀_lt
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le a₀ |>.trans_lt ha₀_lt)
  have hσ_lt_σp : σ < σp := lt_timeNode_timeIndex_succ hσ_nn
  have hgap : σp - σ ≤ ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
    have hle : timeNode a₀ ≤ σ := timeNode_timeIndex_le hσ_nn
    rw [show σp = timeNode a₀ + ((a₀ + 2 : ℕ) : ℝ)⁻¹ from timeNode_succ a₀]; linarith
  have hgap_nn : 0 ≤ σp - σ := sub_nonneg.mpr hσ_lt_σp.le
  let D₀ := l1Dist (discreteEmp w (a₀ + 1)) q
  let R := martingaleMaxErr A hA T c q u₃ ε₀ n w
  let K : ℝ := (6 + 2 * T + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) *
      ((a₀ + 2 : ℕ) : ℝ)⁻¹ + D₀ + R
  let f : ℝ → ℝ := fun s ↦ l1Dist (interpEmp w (σ + s).toNNReal) (M₃ s.toNNReal)
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    (continuous_l1Dist.comp (((interpEmp w).continuous.comp
      (continuous_real_toNNReal.comp (continuous_const.add continuous_id))).prodMk
      (M₃.continuous.comp continuous_real_toNNReal))).continuousOn
  have hterm0 : l1Dist (interpEmp w σ.toNNReal) q ≤ 2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + D₀ := by
    have hstep1 : l1Dist (interpEmp w σ.toNNReal) (discreteEmp w (a₀ + 1)) ≤
        2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
      have heq : discreteEmp w (a₀ + 1) = interpEmp w σp.toNNReal := by
        rw [show σp.toNNReal = ⟨σp, timeNode_nonneg _⟩ from
          NNReal.coe_injective (Real.coe_toNNReal _ (timeNode_nonneg _))]
        exact (interpEmp_timeNode w ha₀_le).symm
      rw [heq]
      calc
        l1Dist (interpEmp w σ.toNNReal) (interpEmp w σp.toNNReal)
            ≤ 2 * |(σ.toNNReal : ℝ) - (σp.toNNReal : ℝ)| := l1Dist_interpEmp_le w _ _
        _ = 2 * (σp - σ) := by
            rw [Real.coe_toNNReal σ hσ_nn, Real.coe_toNNReal σp (timeNode_nonneg _),
              abs_sub_comm, abs_of_nonneg hgap_nn]
        _ ≤ 2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hgap (by norm_num)
    exact (l1Dist_triangle _ _ _).trans (add_le_add hstep1 le_rfl)
  have hgron : ∀ u ∈ Set.Icc 0 T, f u ≤ K + 1 * ∫ s in (0 : ℝ)..u, f s := by
    intro u hu
    rw [one_mul]
    let Λ : ℝ → Fin d → ℝ := fun r x ↦
      if w ⟨min (timeIndex r + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then 1 else 0
    have hΛ_meas (x : Fin d) : Measurable (fun r : ℝ ↦ Λ r x) :=
      (measurable_from_nat (f := fun k ↦ if w ⟨min (k + 1) n,
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0)).comp
        measurable_timeIndex
    have hΛ_int (x : Fin d) (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ Λ (σ + s) x) volume a b :=
      intervalIntegrable_of_bound_on ((hΛ_meas x).comp (measurable_const.add measurable_id))
        (C := 1) fun _ _ ↦ by dsimp only [Λ, Function.comp_apply]; split_ifs <;> norm_num
    have hfl_meas (x : Fin d) :
        Measurable (fun r : ℝ ↦ probVec (interpEmp w (timeFloor r).toNNReal) x) :=
      (measurable_probVec x).comp ((interpEmp w).continuous.measurable.comp
        (continuous_real_toNNReal.measurable.comp measurable_timeFloor))
    have hfl_int (x : Fin d) (a b : ℝ) :
        IntervalIntegrable (fun s : ℝ ↦ probVec (interpEmp w (timeFloor (σ + s)).toNNReal) x)
          volume a b :=
      intervalIntegrable_of_bound_on ((hfl_meas x).comp (measurable_const.add measurable_id))
        (C := 1) fun _ _ ↦ by
          dsimp only [Function.comp_apply]
          rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _
    have hM_int (x : Fin d) (a b : ℝ) :
        IntervalIntegrable (fun s : ℝ ↦ probVec (interpEmp w (σ + s).toNNReal) x) volume a b :=
      ((continuous_probVec x).comp ((interpEmp w).continuous.comp
        (continuous_real_toNNReal.comp (continuous_const.add continuous_id)))).intervalIntegrable
        a b
    have hu3_int (x : Fin d) (a b : ℝ) :
        IntervalIntegrable (fun s : ℝ ↦ probVec (u₃ s) x) volume a b :=
      intervalIntegrable_of_bound_on ((measurable_probVec x).comp hu₃_meas) (C := 1)
        fun _ _ ↦ by
          dsimp only [Function.comp_apply]
          rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _
    have hM3_int (x : Fin d) (a b : ℝ) :
        IntervalIntegrable (fun s : ℝ ↦ probVec (M₃ s.toNNReal) x) volume a b :=
      ((continuous_probVec x).comp (M₃.continuous.comp continuous_real_toNNReal)).intervalIntegrable
        a b
    have hcoord_eq (x : Fin d) :
        probVec (interpEmp w (σ + u).toNNReal) x - probVec (M₃ u.toNNReal) x =
          (probVec (interpEmp w σ.toNNReal) x - probVec q x) +
          (∫ s in (0 : ℝ)..u, (Λ (σ + s) x - probVec (u₃ s) x)) +
          (∫ s in (0 : ℝ)..u, (probVec (interpEmp w (σ + s).toNNReal) x -
            probVec (interpEmp w (timeFloor (σ + s)).toNNReal) x)) -
          (∫ s in (0 : ℝ)..u,
            (probVec (interpEmp w (σ + s).toNNReal) x - probVec (M₃ s.toNNReal) x)) := by
      have heq1 := interpEmp_eq_integral w (t := σ + u) (by linarith [hu.1, hσ_nn])
        (by linarith [hu.2]) x
      have heq0 := interpEmp_eq_integral w (t := σ) hσ_nn (by linarith) x
      have hsub_emp :
          probVec (interpEmp w (σ + u).toNNReal) x - probVec (interpEmp w σ.toNNReal) x =
            ∫ s in (0 : ℝ)..u,
              (Λ (σ + s) x - probVec (interpEmp w (timeFloor (σ + s)).toNNReal) x) := by
        have hint_r (a b : ℝ) :
            IntervalIntegrable
              (fun r : ℝ ↦ Λ r x - probVec (interpEmp w (timeFloor r).toNNReal) x) volume a b :=
          (intervalIntegrable_of_bound_on (hΛ_meas x) (C := 1) fun _ _ ↦ by
              dsimp only [Λ]; split_ifs <;> norm_num).sub
            (intervalIntegrable_of_bound_on (hfl_meas x) (C := 1) fun _ _ ↦ by
              rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _)
        have hseg := intervalIntegral.integral_add_adjacent_intervals
          (hint_r 0 σ) (hint_r σ (σ + u))
        have hcomp := intervalIntegral.integral_comp_add_left
          (fun r ↦ Λ r x - probVec (interpEmp w (timeFloor r).toNNReal) x) σ (a := 0) (b := u)
        rw [add_zero] at hcomp; rw [hcomp]
        change probVec (interpEmp w (σ + u).toNNReal) x - probVec (interpEmp w σ.toNNReal) x = _
        linarith
      have hM3_u := hM₃ u hu x
      have hI1 := intervalIntegral.integral_sub (hΛ_int x 0 u) (hu3_int x 0 u)
      have hI2 := intervalIntegral.integral_sub (hM_int x 0 u) (hfl_int x 0 u)
      have hI3 := intervalIntegral.integral_sub (hM_int x 0 u) (hM3_int x 0 u)
      have hI4 := intervalIntegral.integral_sub (hΛ_int x 0 u) (hfl_int x 0 u)
      linarith
    have hterm2 :
        (∑ x : Fin d, |∫ s in (0 : ℝ)..u, (probVec (interpEmp w (σ + s).toNNReal) x -
            probVec (interpEmp w (timeFloor (σ + s)).toNNReal) x)|) ≤
          2 * T * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
      have hm_shift : Measurable (fun s : ℝ ↦ interpEmp w (σ + s).toNNReal) :=
        (interpEmp w).continuous.measurable.comp
          (continuous_real_toNNReal.measurable.comp (measurable_const.add measurable_id))
      have hm_fl_shift : Measurable (fun s : ℝ ↦ interpEmp w (timeFloor (σ + s)).toNNReal) :=
        (interpEmp w).continuous.measurable.comp
          (continuous_real_toNNReal.measurable.comp
            (measurable_timeFloor.comp (measurable_const.add measurable_id)))
      have hm_dist : Measurable (fun s : ℝ ↦ l1Dist (interpEmp w (σ + s).toNNReal)
          (interpEmp w (timeFloor (σ + s)).toNNReal)) :=
        Finset.measurable_sum Finset.univ fun x _ ↦
          continuous_abs.measurable.comp
            (((measurable_probVec x).comp hm_shift).sub ((measurable_probVec x).comp hm_fl_shift))
      have hint_dist : IntervalIntegrable
          (fun s : ℝ ↦ l1Dist (interpEmp w (σ + s).toNNReal)
            (interpEmp w (timeFloor (σ + s)).toNNReal)) volume 0 u :=
        intervalIntegrable_of_bound_on hm_dist (C := 2) fun _ _ ↦ by
          rw [abs_of_nonneg (l1Dist_nonneg _ _)]; exact l1Dist_le_two _ _
      calc
        ∑ x : Fin d, |∫ s in (0 : ℝ)..u, (probVec (interpEmp w (σ + s).toNNReal) x -
              probVec (interpEmp w (timeFloor (σ + s)).toNNReal) x)|
            ≤ ∑ x : Fin d, ∫ s in (0 : ℝ)..u, |probVec (interpEmp w (σ + s).toNNReal) x -
                probVec (interpEmp w (timeFloor (σ + s)).toNNReal) x| :=
              Finset.sum_le_sum fun x _ ↦ intervalIntegral.abs_integral_le_integral_abs hu.1
        _ = ∫ s in (0 : ℝ)..u, l1Dist (interpEmp w (σ + s).toNNReal)
              (interpEmp w (timeFloor (σ + s)).toNNReal) :=
              (intervalIntegral.integral_finsetSum fun x _ ↦
                ((hM_int x 0 u).sub (hfl_int x 0 u)).abs).symm
        _ ≤ ∫ _ in (0 : ℝ)..u, (2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹) := by
              refine intervalIntegral.integral_mono_on hu.1 hint_dist intervalIntegrable_const
                fun s hs ↦ ?_
              have hidx : a₀ ≤ timeIndex (σ + s) := monotone_timeIndex (by linarith [hs.1])
              refine (l1Dist_interpEmp_timeFloor_le w (s := σ + s) (by linarith [hs.1])).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hidx 2)
        _ = u * (2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹) := by simp [mul_left_comm]
        _ ≤ T * (2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hu.2 (by positivity)
        _ = 2 * T * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by ring
    have hterm1 :
        (∑ x : Fin d, |∫ s in (0 : ℝ)..u, (Λ (σ + s) x - probVec (u₃ s) x)|) ≤
          (4 + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + R := by
      have hsmall (a b : ℝ) (hab : a ≤ b) :
          (∑ x : Fin d, |∫ s in a..b, (Λ (σ + s) x - probVec (u₃ s) x)|) ≤ 2 * (b - a) := by
        calc
          ∑ x : Fin d, |∫ s in a..b, (Λ (σ + s) x - probVec (u₃ s) x)|
              ≤ ∑ x : Fin d, ∫ s in a..b, |Λ (σ + s) x - probVec (u₃ s) x| :=
                Finset.sum_le_sum fun x _ ↦ intervalIntegral.abs_integral_le_integral_abs hab
          _ = ∫ s in a..b, ∑ x : Fin d, |Λ (σ + s) x - probVec (u₃ s) x| :=
                (intervalIntegral.integral_finsetSum fun x _ ↦
                  ((hΛ_int x a b).sub (hu3_int x a b)).abs).symm
          _ ≤ ∫ _ in a..b, (2 : ℝ) := by
                refine intervalIntegral.integral_mono_on hab
                  (intervalIntegrable_finset_sum Finset.univ fun x _ ↦
                    ((hΛ_int x a b).sub (hu3_int x a b)).abs)
                  intervalIntegrable_const fun s _ ↦ ?_
                let y := w ⟨min (timeIndex (σ + s) + 1) n,
                  Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                let δy : ProbabilityMeasure (Fin d) := ⟨Measure.dirac y, inferInstance⟩
                have h2 := l1Dist_le_two δy (u₃ s)
                rw [l1Dist_def] at h2
                exact h2.trans_eq' (Finset.sum_congr rfl fun x _ ↦ by
                  simp only [Λ, δy, y, probVec_dirac, eq_comm])
          _ = 2 * (b - a) := by simp [mul_comm]
      by_cases hu_small : u ≤ σp - σ
      · have hle := hsmall 0 u hu.1
        have hR : 0 ≤ R := martingaleMaxErr_nonneg A hA T c q u₃ ε₀ n w
        have hpos : (0 : ℝ) ≤ ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
          positivity
        nlinarith [hgap]
      · push Not at hu_small
        have hhead := hsmall 0 (σp - σ) hgap_nn
        have htail := shifted_tail_forcing_le A hA hc hu₃_meas hu₃_pw hn hn1 hw hu_small hu.2
        calc
          ∑ x : Fin d, |∫ s in (0 : ℝ)..u, (Λ (σ + s) x - probVec (u₃ s) x)|
              ≤ (∑ x : Fin d, |∫ s in (0 : ℝ)..(σp - σ), (Λ (σ + s) x - probVec (u₃ s) x)|) +
                (∑ x : Fin d, |∫ s in (σp - σ)..u, (Λ (σ + s) x - probVec (u₃ s) x)|) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun x _ ↦ ?_
                rw [← intervalIntegral.integral_add_adjacent_intervals
                  ((hΛ_int x _ _).sub (hu3_int x _ _)) ((hΛ_int x _ _).sub (hu3_int x _ _))]
                exact abs_add_le _ _
          _ ≤ 2 * (σp - σ - 0) +
                ((2 + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + R) :=
              add_le_add hhead htail
          _ ≤ (4 + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + R := by
              nlinarith [hgap]
    have hterm3 :
        (∑ x : Fin d, |∫ s in (0 : ℝ)..u,
            (probVec (interpEmp w (σ + s).toNNReal) x - probVec (M₃ s.toNNReal) x)|) ≤
          ∫ s in (0 : ℝ)..u, f s := by
      calc
        ∑ x : Fin d, |∫ s in (0 : ℝ)..u,
            (probVec (interpEmp w (σ + s).toNNReal) x - probVec (M₃ s.toNNReal) x)|
            ≤ ∑ x : Fin d, ∫ s in (0 : ℝ)..u,
                |probVec (interpEmp w (σ + s).toNNReal) x - probVec (M₃ s.toNNReal) x| :=
              Finset.sum_le_sum fun x _ ↦ intervalIntegral.abs_integral_le_integral_abs hu.1
        _ = ∫ s in (0 : ℝ)..u, f s :=
              (intervalIntegral.integral_finsetSum fun x _ ↦
                ((hM_int x 0 u).sub (hM3_int x 0 u)).abs).symm
    have htri :
        f u ≤ l1Dist (interpEmp w σ.toNNReal) q +
          (∑ x : Fin d, |∫ s in (0 : ℝ)..u, (Λ (σ + s) x - probVec (u₃ s) x)|) +
          (∑ x : Fin d, |∫ s in (0 : ℝ)..u, (probVec (interpEmp w (σ + s).toNNReal) x -
            probVec (interpEmp w (timeFloor (σ + s)).toNNReal) x)|) +
          (∑ x : Fin d, |∫ s in (0 : ℝ)..u,
            (probVec (interpEmp w (σ + s).toNNReal) x - probVec (M₃ s.toNNReal) x)|) := by
      dsimp only [f]; rw [l1Dist_def, l1Dist_def]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [hcoord_eq x]
      have h1 := abs_sub_le (probVec (interpEmp w σ.toNNReal) x - probVec q x +
        (∫ s in (0 : ℝ)..u, (Λ (σ + s) x - probVec (u₃ s) x)) +
        ∫ s in (0 : ℝ)..u, (probVec (interpEmp w (σ + s).toNNReal) x -
          probVec (interpEmp w (timeFloor (σ + s)).toNNReal) x)) 0
        (∫ s in (0 : ℝ)..u,
          (probVec (interpEmp w (σ + s).toNNReal) x - probVec (M₃ s.toNNReal) x))
      have h2 := abs_add_le ((probVec (interpEmp w σ.toNNReal) x - probVec q x) +
        ∫ s in (0 : ℝ)..u, (Λ (σ + s) x - probVec (u₃ s) x))
        (∫ s in (0 : ℝ)..u, (probVec (interpEmp w (σ + s).toNNReal) x -
          probVec (interpEmp w (timeFloor (σ + s)).toNNReal) x))
      have h3 := abs_add_le (probVec (interpEmp w σ.toNNReal) x - probVec q x)
        (∫ s in (0 : ℝ)..u, (Λ (σ + s) x - probVec (u₃ s) x))
      rw [sub_zero, zero_sub, abs_neg] at h1
      linarith
    have hK_eq :
        (2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + D₀) +
          ((4 + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + R) +
          (2 * T * ((a₀ + 2 : ℕ) : ℝ)⁻¹) = K := by
      dsimp only [K]; ring
    linarith
  have hgron_res :=
    PaperLib.ProbabilityTheory.le_mul_exp_of_continuousOn_integral_gronwall
      hf_cont zero_le_one hgron t ht
  rw [one_mul] at hgron_res
  have hK_nn : 0 ≤ K := by
    have hD0_nn : 0 ≤ D₀ := l1Dist_nonneg _ _
    have hR_nn : 0 ≤ R := martingaleMaxErr_nonneg A hA T c q u₃ ε₀ n w
    dsimp only [K]; positivity
  exact hgron_res.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hK_nn)

/-- Pathwise shifted-trajectory Grönwall estimate (`eq:516b`): on the complement of
`badEvent T q ε₀ n`, for `0 < T ≤ t_n`, `0 < c`, and `t ∈ [0, T]`, the shifted interpolated
empirical trajectory `L̄^n(t_n - T + t)` tracks `M₃(t)` up to
`((6 + 2 T + 4 (⌊T / c⌋₊ + 1)) (a₀(n) + 2)⁻¹ + ε₀ + R_n(w)) e^T`. -/
theorem l1Dist_shiftedInterpEmp_le_of_not_mem_badEvent (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {T c ε₀ : ℝ} (hT : 0 < T) (hc : 0 < c)
    {q : ProbabilityMeasure (Fin d)} {u₃ : ℝ → ProbabilityMeasure (Fin d)}
    (hu₃_meas : Measurable u₃) (hu₃_pw : ∀ s : ℝ, u₃ s = u₃ ((⌊s / c⌋₊ : ℝ) * c))
    {M₃ : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (hM₃ : ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d,
      probVec (M₃ t.toNNReal) x = probVec q x + (∫ s in (0 : ℝ)..t, probVec (u₃ s) x) -
        ∫ s in (0 : ℝ)..t, probVec (M₃ s.toNNReal) x)
    {n : ℕ} (hn : T ≤ timeNode n) {w : Fin (n + 1) → Fin d} (hw : w ∉ badEvent T q ε₀ n)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    l1Dist (interpEmp w (timeNode n - T + t).toNNReal) (M₃ t.toNNReal) ≤
      ((6 + 2 * T + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) *
          ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹ +
        ε₀ + martingaleMaxErr A hA T c q u₃ ε₀ n w) * Real.exp T :=
  (l1Dist_shiftedInterpEmp_le_exact_of_not_mem_badEvent A hA hT hc hu₃_meas hu₃_pw hM₃ hn hw
    ht).trans
    (mul_le_mul_of_nonneg_right
      (add_le_add_left (add_le_add_right (not_le.mp hw).le _) _) (Real.exp_pos T).le)

private lemma tendsto_integral_warmup_l1Dist_zero (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) {T c ε₀ : ℝ} (hT : 0 < T)
    (q : ProbabilityMeasure (Fin d)) (u₃ : ℝ → ProbabilityMeasure (Fin d)) :
    Tendsto (fun n : ℕ ↦
        ∫ w, l1Dist (discreteEmp w (warmupIndex T n + 1)) q
          ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n)))
      atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ ↦
      ((d : ℝ) * Real.sqrt 2) * (Real.sqrt ((warmupIndex T n + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (d : ℝ) * Real.sqrt 2)).mul
        (tendsto_inv_sqrt_add_two_warmup_zero hT.le)
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ l1Dist_nonneg _ _)
    ?_ hup
  filter_upwards [tendsto_timeNode_atTop.eventually_ge_atTop T] with n hn
  let π := lowerBoundPolicy A hA T c q u₃ ε₀ n
  let P := controlledPathLaw x₀ n π
  have hProb : IsProbabilityMeasure P := (isControlledChain_controlledPathLaw x₀ n π).1
  set a₀ := warmupIndex T n
  have ha₀_le : a₀ + 1 ≤ n := Nat.succ_le_of_lt (warmupIndex_lt_of_le_timeNode hT hn)
  have hcoord : ∀ x : Fin d,
      ∫ w, |probVec (discreteEmp w (a₀ + 1)) x - probVec q x| ∂P ≤
        Real.sqrt 2 * (Real.sqrt ((a₀ + 2 : ℕ) : ℝ))⁻¹ := by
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
    have hsq_int :
        ∫ w, (probVec (discreteEmp w (a₀ + 1)) x - probVec q x) ^ 2 ∂P ≤
          2 / ((a₀ + 2 : ℕ) : ℝ) := by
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
    let g : (Fin (n + 1) → Fin d) → ℝ :=
      fun w ↦ |probVec (discreteEmp w (a₀ + 1)) x - probVec q x|
    have hvar : 0 ≤ ∫ w, (g w - ∫ v, g v ∂P) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp :
        ∫ w, (g w - ∫ v, g v ∂P) ^ 2 ∂P = (∫ w, (g w) ^ 2 ∂P) - (∫ w, g w ∂P) ^ 2 := by
      have hfun : (fun w ↦ (g w - ∫ v, g v ∂P) ^ 2) =
          fun w ↦ (g w) ^ 2 - (2 * ∫ v, g v ∂P) * g w + (∫ v, g v ∂P) ^ 2 :=
        funext fun _ ↦ by ring
      rw [hfun,
        integral_add (f := fun w ↦ (g w) ^ 2 - (2 * ∫ v, g v ∂P) * g w)
          Integrable.of_finite Integrable.of_finite,
        integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const]
      simp; ring
    have hg_sq : (fun w ↦ (g w) ^ 2) =
        fun w ↦ (probVec (discreteEmp w (a₀ + 1)) x - probVec q x) ^ 2 :=
      funext fun _ ↦ sq_abs _
    rw [hexp, hg_sq] at hvar
    calc
      ∫ w, g w ∂P ≤ Real.sqrt (∫ w, (probVec (discreteEmp w (a₀ + 1)) x - probVec q x) ^ 2 ∂P) :=
        Real.le_sqrt_of_sq_le (by linarith)
      _ ≤ Real.sqrt (2 / ((a₀ + 2 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hsq_int
      _ = Real.sqrt 2 * (Real.sqrt ((a₀ + 2 : ℕ) : ℝ))⁻¹ := by
        rw [div_eq_mul_inv, Real.sqrt_mul (by norm_num), Real.sqrt_inv]
  calc
    ∫ w, l1Dist (discreteEmp w (a₀ + 1)) q ∂P
        = ∫ w, ∑ x : Fin d, |probVec (discreteEmp w (a₀ + 1)) x - probVec q x| ∂P := by
          simp_rw [l1Dist_def]
    _ = ∑ x : Fin d, ∫ w, |probVec (discreteEmp w (a₀ + 1)) x - probVec q x| ∂P :=
          integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
    _ ≤ ∑ _ : Fin d, (Real.sqrt 2 * (Real.sqrt ((a₀ + 2 : ℕ) : ℝ))⁻¹) :=
          Finset.sum_le_sum fun x _ ↦ hcoord x
    _ = ((d : ℝ) * Real.sqrt 2) * (Real.sqrt ((a₀ + 2 : ℕ) : ℝ))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end GronwallBound

/-! ### 4. Lemma 11 (`lem:d1`): Asymptotic Bound for `E[F(Ľ^n(0))]` -/

section LemmaD1

variable {d : ℕ}

private lemma markov_le_of_nonneg {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {P : Measure α} [IsFiniteMeasure P] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 < t) :
    P.real {a | t ≤ f a} ≤ t⁻¹ * ∫ a, f a ∂P := by
  have hstep : t * P.real {a | t ≤ f a} ≤ ∫ a, f a ∂P := by
    calc
      t * P.real {a | t ≤ f a} = ∫ _ in {a | t ≤ f a}, t ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ a in {a | t ≤ f a}, f a ∂P :=
        setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
          MeasurableSet.of_discrete fun _ ha ↦ ha
      _ ≤ ∫ a, f a ∂P :=
        setIntegral_le_integral Integrable.of_finite (Filter.Eventually.of_forall hf)
  have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr ht.le)
  rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul

/-- Under the two-phase feedback policy `lowerBoundPolicy`, for every `ε > 0` and `ε₀ > 0`,
`limsup_{n → ∞} E[F(Ľ^n(0))] ≤ F(M₃(T)) + (2 ‖F‖ + 1) ε`. -/
theorem limsup_expectation_F_le {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d) (F : ProbabilityMeasure (Fin d) →ᵇ ℝ)
    {T c ε ε₀ : ℝ} (hT : 0 < T) (hc : 0 < c) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    {q : ProbabilityMeasure (Fin d)} {u₃ : ℝ → ProbabilityMeasure (Fin d)}
    (hu₃_meas : Measurable u₃) (hu₃_pw : ∀ s : ℝ, u₃ s = u₃ ((⌊s / c⌋₊ : ℝ) * c))
    {M₃ : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (hM₃ : ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d,
      probVec (M₃ t.toNNReal) x = probVec q x + (∫ s in (0 : ℝ)..t, probVec (u₃ s) x) -
        ∫ s in (0 : ℝ)..t, probVec (M₃ s.toNNReal) x) :
    limsup (fun n : ℕ ↦
        ((∫ w, F (revInterpEmp w 0)
          ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n)) : ℝ) : EReal))
        atTop ≤
      ((F (M₃ T.toNNReal) + (2 * ‖F‖ + 1) * ε : ℝ) : EReal) := by
  obtain ⟨ηF, hηF_pos, hF_unif⟩ := exists_pos_forall_l1Dist_lt_abs_sub_lt F.continuous hε
  let τ : ℝ := ηF / (3 * Real.exp T)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  let C : ℝ := 6 + 2 * T + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)
  refine ereal_limsup_le_of_eventually_le fun δ hδ ↦ ?_
  have hC_tend : Tendsto (fun n : ℕ ↦ C * ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_inv_add_two_warmup_zero hT.le)
  have herr_tend :
      Tendsto (fun n : ℕ ↦
          2 * ‖F‖ * ((controlledPathLaw x₀ n
              (lowerBoundPolicy A hA T c q u₃ ε₀ n)).real (badEvent T q ε₀ n) +
            τ⁻¹ * ∫ w, l1Dist (discreteEmp w (warmupIndex T n + 1)) q
              ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n)) +
            τ⁻¹ * ∫ w, martingaleMaxErr A hA T c q u₃ ε₀ n w
              ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n))))
        atTop (𝓝 0) := by
    have h1 := tendsto_prob_badEvent_zero A hA x₀ (c := c) hT hε₀ q u₃
    have h2 : Tendsto (fun n : ℕ ↦
        τ⁻¹ * ∫ w, l1Dist (discreteEmp w (warmupIndex T n + 1)) q
          ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := τ⁻¹)).mul
          (tendsto_integral_warmup_l1Dist_zero A hA x₀ hT q u₃)
    have h3 : Tendsto (fun n : ℕ ↦
        τ⁻¹ * ∫ w, martingaleMaxErr A hA T c q u₃ ε₀ n w
          ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := τ⁻¹)).mul
          (tendsto_integral_martingaleMaxErr_zero A hA x₀ hT q u₃)
    simpa only [add_zero, mul_zero] using
      (tendsto_const_nhds (x := 2 * ‖F‖)).mul ((h1.add h2).add h3)
  filter_upwards [tendsto_timeNode_atTop.eventually_ge_atTop T,
      hC_tend.eventually_lt_const hτ_pos,
      herr_tend.eventually_lt_const hδ] with n hn hC_lt herr_lt
  let π := lowerBoundPolicy A hA T c q u₃ ε₀ n
  let P := controlledPathLaw x₀ n π
  have hProb : IsProbabilityMeasure P := (isControlledChain_controlledPathLaw x₀ n π).1
  let B : Set (Fin (n + 1) → Fin d) :=
    (badEvent T q ε₀ n ∪ {w | τ ≤ l1Dist (discreteEmp w (warmupIndex T n + 1)) q}) ∪
      {w | τ ≤ martingaleMaxErr A hA T c q u₃ ε₀ n w}
  have hpt : ∀ w : Fin (n + 1) → Fin d,
      F (revInterpEmp w 0) ≤
        F (M₃ T.toNNReal) + ε + B.indicator (fun _ ↦ 2 * ‖F‖) w := by
    intro w
    by_cases hw : w ∈ B
    · rw [Set.indicator_of_mem hw]
      have h1 : |F (revInterpEmp w 0)| ≤ ‖F‖ := BoundedContinuousFunction.norm_coe_le_norm F _
      have h2 : |F (M₃ T.toNNReal)| ≤ ‖F‖ := BoundedContinuousFunction.norm_coe_le_norm F _
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    · rw [Set.indicator_of_notMem hw, add_zero]
      have hw_good : w ∉ badEvent T q ε₀ n := fun h ↦ hw (Or.inl (Or.inl h))
      have hw_D : l1Dist (discreteEmp w (warmupIndex T n + 1)) q < τ :=
        not_le.mp fun h ↦ hw (Or.inl (Or.inr h))
      have hw_R : martingaleMaxErr A hA T c q u₃ ε₀ n w < τ :=
        not_le.mp fun h ↦ hw (Or.inr h)
      have hgron := l1Dist_shiftedInterpEmp_le_exact_of_not_mem_badEvent A hA hT hc hu₃_meas
        hu₃_pw hM₃ hn hw_good ⟨hT.le, le_rfl⟩
      have heq_end : interpEmp w (timeNode n - T + T).toNNReal = revInterpEmp w 0 := by
        rw [sub_add_cancel, revInterpEmp_zero,
          show (timeNode n).toNNReal = ⟨timeNode n, timeNode_nonneg n⟩ from
            NNReal.coe_injective (Real.coe_toNNReal _ (timeNode_nonneg n)),
          interpEmp_timeNode w le_rfl]
      rw [heq_end] at hgron
      have hlt : l1Dist (revInterpEmp w 0) (M₃ T.toNNReal) < ηF := by
        calc
          l1Dist (revInterpEmp w 0) (M₃ T.toNNReal)
              ≤ (C * ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹ +
                  l1Dist (discreteEmp w (warmupIndex T n + 1)) q +
                  martingaleMaxErr A hA T c q u₃ ε₀ n w) * Real.exp T := hgron
          _ < (τ + τ + τ) * Real.exp T :=
              mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos T)
          _ = ηF := by dsimp only [τ]; field_simp [(Real.exp_pos T).ne']; ring
      linarith [(abs_lt.mp (hF_unif _ _ hlt)).2]
  have hPB : P.real B ≤
      P.real (badEvent T q ε₀ n) +
        τ⁻¹ * ∫ w, l1Dist (discreteEmp w (warmupIndex T n + 1)) q ∂P +
        τ⁻¹ * ∫ w, martingaleMaxErr A hA T c q u₃ ε₀ n w ∂P := by
    have h1 := measureReal_union_le (μ := P)
      (badEvent T q ε₀ n ∪ {w | τ ≤ l1Dist (discreteEmp w (warmupIndex T n + 1)) q})
      {w | τ ≤ martingaleMaxErr A hA T c q u₃ ε₀ n w}
    have h2 := measureReal_union_le (μ := P)
      (badEvent T q ε₀ n) {w | τ ≤ l1Dist (discreteEmp w (warmupIndex T n + 1)) q}
    have h3 := markov_le_of_nonneg (P := P)
      (f := fun w ↦ l1Dist (discreteEmp w (warmupIndex T n + 1)) q)
      (fun _ ↦ l1Dist_nonneg _ _) hτ_pos
    have h4 := markov_le_of_nonneg (P := P) (martingaleMaxErr_nonneg A hA T c q u₃ ε₀ n) hτ_pos
    linarith
  have hint_le :
      ∫ w, F (revInterpEmp w 0) ∂P ≤ F (M₃ T.toNNReal) + ε + 2 * ‖F‖ * P.real B := by
    calc
      ∫ w, F (revInterpEmp w 0) ∂P
          ≤ ∫ w, (F (M₃ T.toNNReal) + ε + B.indicator (fun _ ↦ 2 * ‖F‖) w) ∂P :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = (∫ _ : Fin (n + 1) → Fin d, (F (M₃ T.toNNReal) + ε) ∂P) +
            ∫ w, B.indicator (fun _ ↦ 2 * ‖F‖) w ∂P :=
            integral_add Integrable.of_finite Integrable.of_finite
      _ = F (M₃ T.toNNReal) + ε + 2 * ‖F‖ * P.real B := by
            rw [integral_const, integral_indicator MeasurableSet.of_discrete, setIntegral_const]
            simp [mul_comm]
  have h2F : 0 ≤ 2 * ‖F‖ := mul_nonneg (by norm_num) (norm_nonneg F)
  have hmul_B := mul_le_mul_of_nonneg_left hPB h2F
  have hextra : 0 ≤ 2 * ‖F‖ * ε := mul_nonneg h2F hε.le
  linarith

end LemmaD1

/-! ### 5. Lemma 12 (`lem:d23`): Asymptotic Bound for `E[R(β^n ‖ θ^n)]` -/

section LemmaD23

variable {d : ℕ}

private lemma phase2_relEnt_le_on_good [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {T c ε₀ ηW : ℝ} (hT : 0 < T) (hc : 0 < c)
    (hηW : 0 < ηW) {q : ProbabilityMeasure (Fin d)} {u₃ : ℝ → ProbabilityMeasure (Fin d)}
    (hu₃_meas : Measurable u₃) (hu₃_pw : ∀ s : ℝ, u₃ s = u₃ ((⌊s / c⌋₊ : ℝ) * c))
    {M₃ : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (hM₃ : ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d,
      probVec (M₃ t.toNNReal) x = probVec q x + (∫ s in (0 : ℝ)..t, probVec (u₃ s) x) -
        ∫ s in (0 : ℝ)..t, probVec (M₃ s.toNNReal) x)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : T ≤ timeNode n)
    (hW_unif : ∀ s ∈ Set.Icc 0 T,
      |(n : ℝ)⁻¹ * stepWeight (timeNode n - T + s) - Real.exp (-(T - s))| < ηW)
    {w : Fin (n + 1) → Fin d} (hw : w ∉ badEvent T q ε₀ n) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ warmupIndex T n < k.1),
        relEnt (lowerBoundPolicy A hA T c q u₃ ε₀ n k (pathPrefix w k.1 k.2.le))
          (kernelMap A hA (discreteEmp w k.1))) ≤
      revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) + ηW * T * |Real.log (posLowerBound A)| +
        (4 * |Real.log (posLowerBound A)| * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) +
          2 * (posLowerBound A)⁻¹ +
          (posLowerBound A)⁻¹ * Real.exp T *
            (6 + 2 * T + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ))) *
          ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹ +
        (posLowerBound A)⁻¹ * Real.exp T *
          (l1Dist (discreteEmp w (warmupIndex T n + 1)) q +
            martingaleMaxErr A hA T c q u₃ ε₀ n w) := by
  set a₀ := warmupIndex T n
  set σ := timeNode n - T
  set σp := timeNode (a₀ + 1)
  set δ₀ := posLowerBound A
  set L₀ := |Real.log δ₀|
  have hδ₀_pos : 0 < δ₀ := hA.posLowerBound_pos
  have hL₀_eq : -Real.log δ₀ = L₀ := by
    dsimp only [L₀]; rw [abs_of_nonpos (Real.log_nonpos hδ₀_pos.le hA.posLowerBound_le_one)]
  have hrel_le (ν m : ProbabilityMeasure (Fin d)) : relEnt ν (kernelMap A hA m) ≤ L₀ := by
    rw [← hL₀_eq]; exact relEnt_le_neg_log_of_pos A hA ν m
  have hσ_nn : 0 ≤ σ := sub_nonneg.mpr hn
  have ha₀_lt : a₀ < n := warmupIndex_lt_of_le_timeNode hT hn
  have ha₀_le : a₀ + 1 ≤ n := Nat.succ_le_of_lt ha₀_lt
  have hσ_lt_σp : σ < σp := lt_timeNode_timeIndex_succ hσ_nn
  have hσp_le_tn : σp ≤ timeNode n := strictMono_timeNode.monotone ha₀_le
  have hgap_nn : 0 ≤ σp - σ := sub_nonneg.mpr hσ_lt_σp.le
  have hgap_le_T : σp - σ ≤ T := by linarith
  let W : ℝ → ℝ := fun s ↦ (n : ℝ)⁻¹ * stepWeight (σ + s)
  let Φ_disc : ℝ → ℝ := fun s ↦
    relEnt (u₃ (timeFloor (σ + s) - σp))
      (kernelMap A hA (interpEmp w (timeFloor (σ + s)).toNNReal))
  have hsum_eq :
      (n : ℝ)⁻¹ * (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a₀ < k.1),
          relEnt (lowerBoundPolicy A hA T c q u₃ ε₀ n k (pathPrefix w k.1 k.2.le))
            (kernelMap A hA (discreteEmp w k.1))) =
        ∫ s in (σp - σ)..T, W s * Φ_disc s := by
    let f : ℕ → ℝ := fun k ↦
      relEnt (u₃ (timeNode k - σp)) (kernelMap A hA (discreteEmp w k))
    have hbij :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a₀ < k.1),
            relEnt (lowerBoundPolicy A hA T c q u₃ ε₀ n k (pathPrefix w k.1 k.2.le))
              (kernelMap A hA (discreteEmp w k.1))) =
          ∑ k ∈ Finset.Ico (a₀ + 1) n, f k := by
      refine Finset.sum_bij (fun (k : Fin n) _ ↦ k.1)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt (Finset.mem_filter.mp hk).2, k.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1⟩,
          rfl⟩)
        (fun k hk ↦ ?_)
      rw [lowerBoundPolicy_of_gt_good A hA hc q u₃ ε₀ hn (Finset.mem_filter.mp hk).2 hw]
    rw [hbij, ← integral_stepWeight_mul_piecewise f ha₀_le, ← intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun r ↦ (n : ℝ)⁻¹ * (stepWeight r * f (timeIndex r))) σ (a := σp - σ) (b := T)
    rw [add_sub_cancel, show σ + T = timeNode n by dsimp only [σ]; ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ T := by
      rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton T
    filter_upwards [hne] with s hsT hs
    rw [Set.uIoc_of_le hgap_le_T] at hs
    have hlt_tn : σ + s < timeNode n := by linarith [lt_of_le_of_ne hs.2 hsT]
    have hk_le : timeIndex (σ + s) ≤ n :=
      (timeIndex_le_iff (by linarith [hs.1, hgap_nn])).mpr
        (hlt_tn.trans (strictMono_timeNode (Nat.lt_succ_self n)))
    have hemp_eq :
        interpEmp w (timeFloor (σ + s)).toNNReal = discreteEmp w (timeIndex (σ + s)) := by
      rw [timeFloor_def,
        show (timeNode (timeIndex (σ + s))).toNNReal =
          ⟨timeNode (timeIndex (σ + s)), timeNode_nonneg _⟩ from
          NNReal.coe_injective (Real.coe_toNNReal _ (timeNode_nonneg _))]
      exact interpEmp_timeNode w hk_le
    dsimp only [W, Φ_disc, f]
    rw [timeFloor_def, ← timeFloor_def, hemp_eq, mul_assoc]
  rw [hsum_eq]
  have hW_int_le : ∫ s in (σp - σ)..T, W s ≤ 1 := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun r ↦ (n : ℝ)⁻¹ * stepWeight r) σ (a := σp - σ) (b := T)
    rw [add_sub_cancel, show σ + T = timeNode n by dsimp only [σ]; ring] at hcomp
    rw [hcomp, intervalIntegral.integral_const_mul]
    have h1 := integral_stepWeight_mul_piecewise (fun _ ↦ (1 : ℝ)) ha₀_le
    simp only [mul_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    rw [h1]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc
      (n : ℝ)⁻¹ * ((n - (a₀ + 1) : ℕ) : ℝ) ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n (a₀ + 1)) (by positivity)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  have hW_meas : Measurable W :=
    measurable_const.mul (measurable_stepWeight.comp (measurable_const.add measurable_id))
  have hW_le_two : ∀ s ∈ Set.Ico (σp - σ) T, W s ≤ 2 := by
    intro s hs
    have hlt_tn : σ + s < timeNode n := by linarith [hs.2]
    have hk_lt : timeIndex (σ + s) < n := by
      have := (timeIndex_le_iff (by linarith [hs.1, hgap_nn])).mpr
        (show σ + s < timeNode ((n - 1) + 1) by rwa [Nat.sub_add_cancel hn1])
      omega
    dsimp only [W]; rw [stepWeight_def]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hstep_le : ((timeIndex (σ + s) : ℝ) + 2) ≤ 2 * (n : ℝ) := by
      have : timeIndex (σ + s) + 2 ≤ 2 * n := by omega
      exact_mod_cast this
    calc
      (n : ℝ)⁻¹ * ((timeIndex (σ + s) : ℝ) + 2) ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep_le (by positivity)
      _ = 2 := by field_simp [hn_pos.ne']
  let Φ_ref : ℝ → ℝ := fun s ↦ relEnt (u₃ s) (kernelMap A hA (M₃ s.toNNReal))
  let A_err : ℝ → ℝ := fun s ↦
    |Φ_disc s - relEnt (u₃ s) (kernelMap A hA (interpEmp w (timeFloor (σ + s)).toNNReal))|
  let D_const : ℝ :=
    2 * δ₀⁻¹ * ((a₀ + 2 : ℕ) : ℝ)⁻¹ +
      δ₀⁻¹ * (((6 + 2 * T + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ +
        l1Dist (discreteEmp w (a₀ + 1)) q + martingaleMaxErr A hA T c q u₃ ε₀ n w) * Real.exp T)
  have hA_le_L0 (s : ℝ) : A_err s ≤ L₀ := by
    dsimp only [A_err]; rw [abs_le]
    have h1 := relEnt_nonneg (u₃ (timeFloor (σ + s) - σp))
      (kernelMap A hA (interpEmp w (timeFloor (σ + s)).toNNReal))
    have h2 := hrel_le (u₃ (timeFloor (σ + s) - σp)) (interpEmp w (timeFloor (σ + s)).toNNReal)
    have h3 := relEnt_nonneg (u₃ s) (kernelMap A hA (interpEmp w (timeFloor (σ + s)).toNNReal))
    have h4 := hrel_le (u₃ s) (interpEmp w (timeFloor (σ + s)).toNNReal)
    constructor <;> linarith
  have hm_u3_fl : Measurable fun s : ℝ ↦ u₃ (timeFloor (σ + s) - σp) :=
    hu₃_meas.comp ((measurable_timeFloor.comp (measurable_const.add measurable_id)).sub
      measurable_const)
  have hm_emp_fl : Measurable fun s : ℝ ↦ interpEmp w (timeFloor (σ + s)).toNNReal :=
    (interpEmp w).continuous.measurable.comp
      (continuous_real_toNNReal.measurable.comp
        (measurable_timeFloor.comp (measurable_const.add measurable_id)))
  have hm_M3 : Measurable fun s : ℝ ↦ M₃ s.toNNReal :=
    M₃.continuous.measurable.comp continuous_real_toNNReal.measurable
  have hm_Φ_disc : Measurable Φ_disc :=
    (continuous_relEnt_kernelMap A hA).measurable.comp (hm_u3_fl.prodMk hm_emp_fl)
  have hm_Φ_mid : Measurable fun s : ℝ ↦
      relEnt (u₃ s) (kernelMap A hA (interpEmp w (timeFloor (σ + s)).toNNReal)) :=
    (continuous_relEnt_kernelMap A hA).measurable.comp (hu₃_meas.prodMk hm_emp_fl)
  have hm_Φ_ref : Measurable Φ_ref :=
    (continuous_relEnt_kernelMap A hA).measurable.comp (hu₃_meas.prodMk hm_M3)
  have hm_A : Measurable A_err := continuous_abs.measurable.comp (hm_Φ_disc.sub hm_Φ_mid)
  have hW_bdd : ∀ s ∈ Set.uIcc (σp - σ) T, |W s| ≤ (n : ℝ)⁻¹ * ((n : ℝ) + 2) := by
    intro s hs
    rw [Set.uIcc_of_le hgap_le_T] at hs
    rw [abs_of_nonneg (mul_nonneg (by positivity) (stepWeight_nonneg _)), stepWeight_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hidx : timeIndex (σ + s) ≤ n := by
      have := monotone_timeIndex (show σ + s ≤ timeNode n by linarith [hs.2])
      rwa [timeIndex_timeNode] at this
    have : (timeIndex (σ + s) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hidx
    linarith
  have hint_W_disc : IntervalIntegrable (fun s ↦ W s * Φ_disc s) volume (σp - σ) T :=
    intervalIntegrable_of_bound_on (hW_meas.mul hm_Φ_disc)
      (C := (n : ℝ)⁻¹ * ((n : ℝ) + 2) * L₀) fun s hs ↦ by
      dsimp only [Pi.mul_apply]; rw [abs_mul, abs_of_nonneg (relEnt_nonneg _ _)]
      exact mul_le_mul (hW_bdd s hs) (hrel_le _ _) (relEnt_nonneg _ _) (by positivity)
  have hint_W_ref : IntervalIntegrable (fun s ↦ W s * Φ_ref s) volume (σp - σ) T :=
    intervalIntegrable_of_bound_on (hW_meas.mul hm_Φ_ref)
      (C := (n : ℝ)⁻¹ * ((n : ℝ) + 2) * L₀) fun s hs ↦ by
      dsimp only [Pi.mul_apply]; rw [abs_mul, abs_of_nonneg (relEnt_nonneg _ _)]
      exact mul_le_mul (hW_bdd s hs) (hrel_le _ _) (relEnt_nonneg _ _) (by positivity)
  have hint_W_A : IntervalIntegrable (fun s ↦ W s * A_err s) volume (σp - σ) T :=
    intervalIntegrable_of_bound_on (hW_meas.mul hm_A)
      (C := (n : ℝ)⁻¹ * ((n : ℝ) + 2) * L₀) fun s hs ↦ by
      dsimp only [Pi.mul_apply]; rw [abs_mul, abs_of_nonneg (abs_nonneg _)]
      exact mul_le_mul (hW_bdd s hs) (hA_le_L0 s) (abs_nonneg _) (by positivity)
  have hint_W : IntervalIntegrable W volume (σp - σ) T :=
    intervalIntegrable_of_bound_on hW_meas (C := (n : ℝ)⁻¹ * ((n : ℝ) + 2)) hW_bdd
  have hpt : ∀ s ∈ Set.Icc (σp - σ) T,
      W s * Φ_disc s ≤ W s * Φ_ref s + W s * A_err s + W s * D_const := by
    intro s hs
    have hW_nn : 0 ≤ W s := mul_nonneg (by positivity) (stepWeight_nonneg _)
    have hs_T : s ∈ Set.Icc 0 T := ⟨by linarith [hs.1, hgap_nn], hs.2⟩
    have hB : |relEnt (u₃ s) (kernelMap A hA (interpEmp w (timeFloor (σ + s)).toNNReal)) -
        relEnt (u₃ s) (kernelMap A hA (interpEmp w (σ + s).toNNReal))| ≤
          2 * δ₀⁻¹ * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
      have h1 := relEnt_sub_relEnt_right_le A hA (u₃ s)
        (interpEmp w (timeFloor (σ + s)).toNNReal) (interpEmp w (σ + s).toNNReal)
      rw [l1Dist_comm] at h1
      have h2 := l1Dist_interpEmp_timeFloor_le w (s := σ + s) (by linarith [hs_T.1, hσ_nn])
      have hidx : a₀ ≤ timeIndex (σ + s) := monotone_timeIndex (by linarith [hs_T.1])
      have hinv : ((timeIndex (σ + s) + 2 : ℕ) : ℝ)⁻¹ ≤ ((a₀ + 2 : ℕ) : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hidx 2)
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hδ₀_pos.le))).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv (by norm_num))
          (inv_nonneg.mpr hδ₀_pos.le)).trans_eq (by ring))
    have hD : |relEnt (u₃ s) (kernelMap A hA (interpEmp w (σ + s).toNNReal)) - Φ_ref s| ≤
        δ₀⁻¹ * (((6 + 2 * T + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ)) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ +
          l1Dist (discreteEmp w (a₀ + 1)) q +
          martingaleMaxErr A hA T c q u₃ ε₀ n w) * Real.exp T) :=
      (relEnt_sub_relEnt_right_le A hA (u₃ s) _ _).trans (mul_le_mul_of_nonneg_left
        (l1Dist_shiftedInterpEmp_le_exact_of_not_mem_badEvent A hA hT hc hu₃_meas hu₃_pw hM₃ hn
          hw hs_T) (inv_nonneg.mpr hδ₀_pos.le))
    have hΦ_le : Φ_disc s ≤ Φ_ref s + A_err s + D_const := by
      have hA_ge : Φ_disc s -
          relEnt (u₃ s) (kernelMap A hA (interpEmp w (timeFloor (σ + s)).toNNReal)) ≤ A_err s :=
        le_abs_self _
      linarith [(abs_le.mp hB).2, (abs_le.mp hD).2]
    exact (mul_le_mul_of_nonneg_left hΦ_le hW_nn).trans_eq (by ring)
  have hI_main : ∫ s in (σp - σ)..T, W s * Φ_ref s ≤
      revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) + ηW * T * L₀ := by
    have hexp_int (a b : ℝ) :
        IntervalIntegrable (fun s : ℝ ↦ Real.exp (-(T - s)) * Φ_ref s) volume a b :=
      intervalIntegrable_of_bound_on
        ((Real.continuous_exp.measurable.comp (measurable_const.sub measurable_id).neg).mul
          hm_Φ_ref) (C := Real.exp (max a b - T) * L₀) fun s hs ↦ by
        dsimp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, Pi.sub_apply, id_eq]
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (relEnt_nonneg _ _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.2])) (hrel_le _ _)
          (relEnt_nonneg _ _) (Real.exp_pos _).le
    have h1 : ∫ s in (σp - σ)..T, W s * Φ_ref s ≤
        ∫ s in (σp - σ)..T, (Real.exp (-(T - s)) * Φ_ref s + ηW * L₀) := by
      refine intervalIntegral.integral_mono_on hgap_le_T hint_W_ref
        ((hexp_int _ _).add intervalIntegrable_const) fun s hs ↦ ?_
      have hWs := (abs_lt.mp (hW_unif s ⟨by linarith [hs.1, hgap_nn], hs.2⟩)).2
      have hΦ_nn := relEnt_nonneg (u₃ s) (kernelMap A hA (M₃ s.toNNReal))
      exact ((mul_le_mul_of_nonneg_right (show W s ≤ Real.exp (-(T - s)) + ηW by linarith)
        hΦ_nn).trans_eq (by ring)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hrel_le (u₃ s) (M₃ s.toNNReal)) hηW.le))
    have h2 : ∫ s in (σp - σ)..T, Real.exp (-(T - s)) * Φ_ref s ≤
        revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) := by
      have hhead_nn : 0 ≤ ∫ s in (0 : ℝ)..(σp - σ), Real.exp (-(T - s)) * Φ_ref s :=
        intervalIntegral.integral_nonneg hgap_nn fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (relEnt_nonneg _ _)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hexp_int 0 (σp - σ)) (hexp_int (σp - σ) T)
      have hrev : ∫ s in (0 : ℝ)..T, Real.exp (-(T - s)) * Φ_ref s =
          revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) := by
        rw [revCost_def, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [show -(T - s) = -T + s by ring, Real.exp_add, mul_assoc]
      linarith
    rw [intervalIntegral.integral_add (hexp_int _ _) intervalIntegrable_const] at h1
    have hconst_int : ∫ _ in (σp - σ)..T, (ηW * L₀) ≤ ηW * T * L₀ := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (show T - (σp - σ) ≤ T by linarith)
        (mul_nonneg hηW.le (abs_nonneg _))).trans_eq (by ring)
    linarith
  have hI_A : ∫ s in (σp - σ)..T, W s * A_err s ≤
      4 * L₀ * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * ((a₀ + 2 : ℕ) : ℝ)⁻¹ := by
    have h1 : ∫ s in (σp - σ)..T, W s * A_err s ≤ ∫ s in (σp - σ)..T, (2 * A_err s) := by
      refine intervalIntegral.integral_mono_ae_restrict hgap_le_T hint_W_A
        (intervalIntegrable_of_bound_on (measurable_const.mul hm_A) (C := 2 * L₀) fun s _ ↦ by
          change |2 * A_err s| ≤ 2 * L₀
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (abs_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hA_le_L0 s) (by norm_num)) ?_
      have hne : ∀ᵐ s ∂volume, s ≠ T := by
        rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton T
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with s hsT hs
      exact mul_le_mul_of_nonneg_right (hW_le_two s ⟨hs.1, lt_of_le_of_ne hs.2 hsT⟩)
        (abs_nonneg _)
    have h2 : ∫ s in (σp - σ)..T, (2 * A_err s) ≤
        (2 * L₀) * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) * (2 * ((a₀ + 2 : ℕ) : ℝ)⁻¹) := by
      refine integral_le_of_support_subset_overlapSet (measurable_const.mul hm_A) (by positivity)
        (mul_nonneg (by norm_num) (abs_nonneg _)) hgap_le_T
        (fun _ _ ↦ mul_nonneg (by norm_num) (abs_nonneg _))
        (fun s _ ↦ mul_le_mul_of_nonneg_left (hA_le_L0 s) (by norm_num)) fun s hs hnot ↦ ?_
      dsimp only [A_err, Φ_disc]
      rw [shifted_timeFloor_u3_eq hc hu₃_pw hn hs.1 hs.2.le hnot, sub_self, abs_zero, mul_zero]
    linarith [h1.trans h2]
  have hD_nn : 0 ≤ D_const := by
    have hD0_nn : 0 ≤ l1Dist (discreteEmp w (a₀ + 1)) q := l1Dist_nonneg _ _
    have hR_nn := martingaleMaxErr_nonneg A hA T c q u₃ ε₀ n w
    dsimp only [D_const]; positivity
  have hI_D : ∫ s in (σp - σ)..T, W s * D_const ≤ D_const := by
    rw [intervalIntegral.integral_mul_const]
    exact (mul_le_mul_of_nonneg_right hW_int_le hD_nn).trans_eq (one_mul D_const)
  have hmono := intervalIntegral.integral_mono_on hgap_le_T hint_W_disc
    ((hint_W_ref.add hint_W_A).add (hint_W.mul_const D_const)) hpt
  rw [intervalIntegral.integral_add (hint_W_ref.add hint_W_A) (hint_W.mul_const D_const),
    intervalIntegral.integral_add hint_W_ref hint_W_A] at hmono
  have hD_expand : D_const =
      (2 * δ₀⁻¹ + δ₀⁻¹ * Real.exp T * (6 + 2 * T + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ))) *
        ((a₀ + 2 : ℕ) : ℝ)⁻¹ +
      δ₀⁻¹ * Real.exp T *
        (l1Dist (discreteEmp w (a₀ + 1)) q + martingaleMaxErr A hA T c q u₃ ε₀ n w) := by
    dsimp only [D_const]; ring
  linarith

/-- Under the two-phase feedback policy `lowerBoundPolicy`, if
`exp (-T + 1) * |log (posLowerBound A)| ≤ ε`, then
`limsup_{n → ∞} E[R(β^n ‖ θ^n)] ≤ revCost A hA T u₃ M₃ + 2 ε`. -/
theorem limsup_expectation_relEnt_le [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) (x₀ : Fin d)
    {T c ε : ℝ} (ε₀ : ℝ) (hT : 0 < T) (hc : 0 < c) (hε : 0 < ε)
    {q : ProbabilityMeasure (Fin d)} {u₃ : ℝ → ProbabilityMeasure (Fin d)}
    (hu₃_meas : Measurable u₃) (hu₃_pw : ∀ s : ℝ, u₃ s = u₃ ((⌊s / c⌋₊ : ℝ) * c))
    {M₃ : C(ℝ≥0, ProbabilityMeasure (Fin d))}
    (hM₃ : ∀ t ∈ Set.Icc 0 T, ∀ x : Fin d,
      probVec (M₃ t.toNNReal) x = probVec q x + (∫ s in (0 : ℝ)..t, probVec (u₃ s) x) -
        ∫ s in (0 : ℝ)..t, probVec (M₃ s.toNNReal) x)
    (hT_ent : Real.exp (-T + 1) * |Real.log (posLowerBound A)| ≤ ε) :
    limsup (fun n : ℕ ↦
        ((if hn : 1 ≤ n then
            ∫ w, (InformationTheory.klDiv
              (betaMeasure n hn (fun k ↦
                lowerBoundPolicy A hA T c q u₃ ε₀ n k (pathPrefix w k.1 k.2.le)) :
                Measure (Fin d × ℝ≥0))
              (thetaMeasure A hA n hn w : Measure (Fin d × ℝ≥0))).toReal
              ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n))
          else 0 : ℝ) : EReal))
        atTop ≤
      ((revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) + 2 * ε : ℝ) : EReal) := by
  set δ₀ := posLowerBound A
  set L₀ := |Real.log δ₀|
  have hδ₀_pos : 0 < δ₀ := hA.posLowerBound_pos
  have hL₀_eq : -Real.log δ₀ = L₀ := by
    dsimp only [L₀]; rw [abs_of_nonpos (Real.log_nonpos hδ₀_pos.le hA.posLowerBound_le_one)]
  have hrev_nn : 0 ≤ revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) := by
    rw [revCost_def]
    exact mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hT.le fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (relEnt_nonneg _ _))
  refine ereal_limsup_le_of_eventually_le fun η hη ↦ ?_
  let ηW : ℝ := η / (3 * T * (L₀ + 1))
  have hηW_pos : 0 < ηW := by dsimp only [ηW]; positivity
  have hηW_bound : ηW * T * L₀ ≤ η / 3 := by
    have hden : 0 < 3 * T * (L₀ + 1) := by positivity
    have hL1 : (L₀ + 1) ≠ 0 := by positivity
    exact (mul_le_mul_of_nonneg_left (by linarith : L₀ ≤ L₀ + 1)
      (mul_nonneg hηW_pos.le hT.le)).trans_eq
      (by dsimp only [ηW]; field_simp [hden.ne', hT.ne', hL1])
  have hp1_tend : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((warmupIndex T n + 1 : ℕ) : ℝ) * L₀)
      atTop (𝓝 (Real.exp (-T) * L₀)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (warmupIndex T n : ℝ))
        atTop (𝓝 (Real.exp (-T))) := tendsto_inv_mul_timeIndex_sub hT.le
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ * (warmupIndex T n : ℝ) + (n : ℝ)⁻¹) * L₀)
        atTop (𝓝 (Real.exp (-T) * L₀)) := by
      simpa only [add_zero] using (h1.add h2).mul (tendsto_const_nhds (x := L₀))
    exact h3.congr fun n ↦ by push_cast; ring
  have hp1_lim_lt : Real.exp (-T) * L₀ < ε + η / 3 := by
    have hle : Real.exp (-T) * L₀ ≤ Real.exp (-T + 1) * L₀ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _)
    linarith
  let C_ent : ℝ := 4 * L₀ * ((Nat.floor (T / c) + 1 : ℕ) : ℝ) + 2 * δ₀⁻¹ +
    δ₀⁻¹ * Real.exp T * (6 + 2 * T + 4 * ((Nat.floor (T / c) + 1 : ℕ) : ℝ))
  have herr_tend : Tendsto (fun n : ℕ ↦ C_ent * ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹ +
      δ₀⁻¹ * Real.exp T *
        ((∫ w, l1Dist (discreteEmp w (warmupIndex T n + 1)) q
            ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n))) +
          ∫ w, martingaleMaxErr A hA T c q u₃ ε₀ n w
            ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ C_ent * ((warmupIndex T n + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := C_ent)).mul (tendsto_inv_add_two_warmup_zero hT.le)
    have h2 : Tendsto (fun n : ℕ ↦ δ₀⁻¹ * Real.exp T *
        ((∫ w, l1Dist (discreteEmp w (warmupIndex T n + 1)) q
            ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n))) +
          ∫ w, martingaleMaxErr A hA T c q u₃ ε₀ n w
            ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n)))) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (tendsto_const_nhds (x := δ₀⁻¹ * Real.exp T)).mul
        ((tendsto_integral_warmup_l1Dist_zero A hA x₀ hT q u₃).add
          (tendsto_integral_martingaleMaxErr_zero A hA x₀ hT q u₃))
    simpa only [add_zero] using h1.add h2
  filter_upwards [Filter.eventually_ge_atTop 1, tendsto_timeNode_atTop.eventually_ge_atTop T,
      hp1_tend.eventually_lt_const hp1_lim_lt,
      eventually_forall_abs_inv_mul_stepWeight_shift_lt hT.le hηW_pos,
      herr_tend.eventually_lt_const (by positivity : (0 : ℝ) < η / 3)]
    with n hn1 hn hp1_lt hW_unif herr_lt
  simp only [hn1, ↓reduceDIte]
  let π := lowerBoundPolicy A hA T c q u₃ ε₀ n
  let P := controlledPathLaw x₀ n π
  have hProb : IsProbabilityMeasure P := (isControlledChain_controlledPathLaw x₀ n π).1
  set a₀ := warmupIndex T n
  have ha₀_le : a₀ + 1 ≤ n := Nat.succ_le_of_lt (warmupIndex_lt_of_le_timeNode hT hn)
  have hpt : ∀ w : Fin (n + 1) → Fin d,
      (InformationTheory.klDiv
        (betaMeasure n hn1 (fun k ↦ π k (pathPrefix w k.1 k.2.le)) : Measure (Fin d × ℝ≥0))
        (thetaMeasure A hA n hn1 w : Measure (Fin d × ℝ≥0))).toReal ≤
      (n : ℝ)⁻¹ * ((a₀ + 1 : ℕ) : ℝ) * L₀ +
        (revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) + ηW * T * L₀ +
          C_ent * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + δ₀⁻¹ * Real.exp T *
            (l1Dist (discreteEmp w (a₀ + 1)) q + martingaleMaxErr A hA T c q u₃ ε₀ n w)) := by
    intro w; rw [toReal_klDiv_betaMeasure_thetaMeasure A hA hn1]
    have hsplit_sum : (∑ k : Fin n, relEnt (π k (pathPrefix w k.1 k.2.le))
        (kernelMap A hA (discreteEmp w k.1))) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a₀),
        relEnt (π k (pathPrefix w k.1 k.2.le)) (kernelMap A hA (discreteEmp w k.1))) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a₀ < k.1),
        relEnt (π k (pathPrefix w k.1 k.2.le)) (kernelMap A hA (discreteEmp w k.1))) := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun k : Fin n ↦ k.1 ≤ a₀)
        (fun k ↦ relEnt (π k (pathPrefix w k.1 k.2.le)) (kernelMap A hA (discreteEmp w k.1)))
      have hnot : (Finset.univ.filter fun k : Fin n ↦ ¬ k.1 ≤ a₀) =
          Finset.univ.filter fun k : Fin n ↦ a₀ < k.1 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      rw [← h, hnot]
    rw [hsplit_sum, mul_add]; refine add_le_add ?_ ?_
    · have hcard : (Finset.univ.filter fun k : Fin n ↦ k.1 ≤ a₀).card = a₀ + 1 := by
        rw [Finset.card_bij (s := Finset.univ.filter fun k : Fin n ↦ k.1 ≤ a₀)
          (t := (Finset.univ : Finset (Fin (a₀ + 1))))
          (fun k hk ↦ ⟨k.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun i _ ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 ha₀_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp i.2⟩, rfl⟩),
          Finset.card_fin]
      exact (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ ↦ hL₀_eq ▸ relEnt_le_neg_log_of_pos A hA _ _)
        (by positivity)).trans_eq (by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc])
    · by_cases hw : w ∈ badEvent T q ε₀ n
      · have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a₀ < k.1),
            relEnt (π k (pathPrefix w k.1 k.2.le)) (kernelMap A hA (discreteEmp w k.1)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [show π = lowerBoundPolicy A hA T c q u₃ ε₀ n from rfl,
              lowerBoundPolicy_of_gt_bad A hA T c q u₃ ε₀ (Finset.mem_filter.mp hk).2 hw,
              relEnt_self]
        rw [hzero, mul_zero]
        have := l1Dist_nonneg (discreteEmp w (a₀ + 1)) q
        have := martingaleMaxErr_nonneg A hA T c q u₃ ε₀ n w
        have : 0 ≤ C_ent := by dsimp only [C_ent]; positivity
        positivity
      · exact phase2_relEnt_le_on_good hA hT hc hηW_pos hu₃_meas hu₃_pw hM₃ hn1 hn hW_unif hw
  have hint := integral_mono (Integrable.of_finite (μ := P)) (Integrable.of_finite (μ := P)) hpt
  have hrhs_int : ∫ w, ((n : ℝ)⁻¹ * ((a₀ + 1 : ℕ) : ℝ) * L₀ +
      (revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) + ηW * T * L₀ +
        C_ent * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + δ₀⁻¹ * Real.exp T *
          (l1Dist (discreteEmp w (a₀ + 1)) q + martingaleMaxErr A hA T c q u₃ ε₀ n w))) ∂P =
    (n : ℝ)⁻¹ * ((a₀ + 1 : ℕ) : ℝ) * L₀ + revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) +
      ηW * T * L₀ + C_ent * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + δ₀⁻¹ * Real.exp T *
        ((∫ w, l1Dist (discreteEmp w (a₀ + 1)) q ∂P) +
          ∫ w, martingaleMaxErr A hA T c q u₃ ε₀ n w ∂P) := by
    have hfun : (fun w ↦ (n : ℝ)⁻¹ * ((a₀ + 1 : ℕ) : ℝ) * L₀ +
        (revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) + ηW * T * L₀ +
          C_ent * ((a₀ + 2 : ℕ) : ℝ)⁻¹ + δ₀⁻¹ * Real.exp T *
            (l1Dist (discreteEmp w (a₀ + 1)) q + martingaleMaxErr A hA T c q u₃ ε₀ n w))) =
      fun w ↦ ((n : ℝ)⁻¹ * ((a₀ + 1 : ℕ) : ℝ) * L₀ +
          revCost A hA T u₃ (fun s ↦ M₃ s.toNNReal) + ηW * T * L₀ +
          C_ent * ((a₀ + 2 : ℕ) : ℝ)⁻¹) +
        (δ₀⁻¹ * Real.exp T) *
          (l1Dist (discreteEmp w (a₀ + 1)) q + martingaleMaxErr A hA T c q u₃ ε₀ n w) :=
      funext fun _ ↦ by ring
    rw [hfun, integral_add Integrable.of_finite Integrable.of_finite, integral_const,
      integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite]
    simp
  rw [hrhs_int] at hint
  linarith [hint]

end LemmaD23

/-! ### 6. Theorem 9 (`thm:lowbd`): Laplace Principle Lower Bound -/

section LaplaceLowerBound

variable {d : ℕ}

/-- Laplace principle lower bound for any reinforced chain `(P, X)` driven by a strictly positive
stochastic matrix `A` and any bounded continuous functional `F : ProbabilityMeasure (Fin d) →ᵇ ℝ`:
`limsup_{n → ∞} -n⁻¹ log E[exp(-n F(L^{n+1}))] ≤ inf_{m} (F(m) + I(m))`. -/
theorem laplace_lower_bound [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsPosStochasticMatrix A) {x₀ : Fin d} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin d} (hX : IsReinforcedChain A hA x₀ P X)
    (F : ProbabilityMeasure (Fin d) →ᵇ ℝ) :
    limsup (fun n : ℕ ↦
        ((-(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P) : ℝ) :
          EReal))
        atTop ≤
      ((sInf (Set.range fun m : ProbabilityMeasure (Fin d) ↦ F m + rateFun A hA m) : ℝ) :
        EReal) := by
  let L : ℝ := sInf (Set.range fun m : ProbabilityMeasure (Fin d) ↦ F m + rateFun A hA m)
  change _ ≤ (L : EReal)
  refine ereal_le_coe_of_forall_pos fun δ hδ ↦ ?_
  let denom : ℝ := 10 + 2 * ‖F‖
  have hdenom_pos : 0 < denom := by dsimp only [denom]; linarith [norm_nonneg F]
  let ε : ℝ := δ / denom
  have hε : 0 < ε := div_pos hδ hdenom_pos
  obtain ⟨T, c, _, q, u₃, M₃, hT, hc, -, hu₃_meas, hu₃_pw, -, hM₃, hT_ent, hopt⟩ :=
    exists_piecewise_near_optimal_trajectory A hA F.continuous hε
  let ε₀ : ℝ := 1
  have hε₀ : 0 < ε₀ := zero_lt_one
  let seqF : ℕ → ℝ := fun n ↦
    ∫ w, F (revInterpEmp w 0) ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n))
  let seqEnt : ℕ → ℝ := fun n ↦ if hn : 1 ≤ n then
    ∫ w, (InformationTheory.klDiv
      (betaMeasure n hn (fun k ↦
        lowerBoundPolicy A hA T c q u₃ ε₀ n k (pathPrefix w k.1 k.2.le)) : Measure (Fin d × ℝ≥0))
      (thetaMeasure A hA n hn w : Measure (Fin d × ℝ≥0))).toReal
      ∂(controlledPathLaw x₀ n (lowerBoundPolicy A hA T c q u₃ ε₀ n)) else 0
  have hvar : ∀ᶠ n : ℕ in atTop,
      -(n : ℝ)⁻¹ * Real.log (∫ ω, Real.exp (-(n : ℝ) * F (empiricalSeq X n ω)) ∂P) ≤
        seqF n + seqEnt n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    let π := lowerBoundPolicy A hA T c q u₃ ε₀ n
    let Q := controlledPathLaw x₀ n π
    have hle := le_controlledCost_of_isControlledChain A hA x₀ hn hX F
      (isControlledChain_controlledPathLaw x₀ n π)
    rw [controlledCost_eq_discreteEmp] at hle
    refine hle.trans_eq ?_
    dsimp only [seqF, seqEnt]; simp only [hn, ↓reduceDIte]
    rw [integral_add Integrable.of_finite Integrable.of_finite]
    congr 1
    · exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
        dsimp only; rw [revInterpEmp_zero])
    · exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
        dsimp only; rw [toReal_klDiv_betaMeasure_thetaMeasure A hA hn])
  have hlimF := limsup_expectation_F_le hA x₀ F hT hc hε hε₀ hu₃_meas hu₃_pw hM₃
  have hlimEnt := limsup_expectation_relEnt_le hA x₀ ε₀ hT hc hε hu₃_meas hu₃_pw hM₃ hT_ent
  refine (ereal_limsup_add_le hvar hlimF hlimEnt).trans (EReal.coe_le_coe_iff.mpr ?_)
  have hL_eq : (⨅ m : ProbabilityMeasure (Fin d), F m + rateFun A hA m) = L := rfl
  rw [hL_eq] at hopt
  have hε_mul : denom * ε = δ := mul_div_cancel₀ δ hdenom_pos.ne'
  dsimp only [denom] at hε_mul; linarith

end LaplaceLowerBound

end Papers.arxiv_2205_09291
