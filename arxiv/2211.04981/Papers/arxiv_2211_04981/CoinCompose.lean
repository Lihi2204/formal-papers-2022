module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talya Eden, Shyam Narayanan, Jakub Tětek,
   "Sampling an Edge in Sublinear Time Exactly and Optimally", arXiv:2211.04981,
   https://arxiv.org/abs/2211.04981. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04981.CoinAlgorithm
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Subroutine Composition and Moment Generating Functions for Coin Algorithms

This module develops recursive moment generating functions (`totalMgf`), exact-flip halting
decompositions (`exactHaltFrom`), and subroutine composition (`CoinAlgorithm.compose`) for
randomized coin-reading algorithms.

## Main definitions

* `Papers.arxiv_2211_04981.CoinAlgorithm.totalMgf`: `ℝ≥0∞`-valued moment generating function
  `E[r ^ T]` of the trial count `T`.
* `Papers.arxiv_2211_04981.CoinAlgorithm.repeatUnit`: sequential execution of `m` independent
  copies of an algorithm.
* `Papers.arxiv_2211_04981.CoinAlgorithm.compose`: substitute a coin algorithm `inner` for every
  coin flip requested by `outer`.

## Main results

* `compose_hasExpTail_constants`: subroutine composition preserves exponential trial-count tails
  with constants depending only on the component tail parameters `(C₁, ρ₁, C₂, ρ₂)`.
* `compose_generates`: subroutine composition preserves exact output distributions.
-/

public section

open scoped ENNReal unitInterval
open Filter Topology

namespace Papers.arxiv_2211_04981

namespace CoinAlgorithm

variable {α β : Type}

/-! ### Moment generating function (recursive, subtraction-free) -/

/-- Total truncated MGF `∑_{k ≤ n} r ^ k * P_x(T = k)` summed over all outputs. -/
noncomputable def totalMgfStep {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool)
    (r : ℝ≥0∞) : ℕ → α ⊕ S → ℝ≥0∞
  | 0, .inl _ => 1
  | 0, .inr _ => 0
  | _ + 1, .inl _ => 1
  | n + 1, .inr s => r * ∑' b : Bool, c b * ∑' y, step s b y * totalMgfStep step c r n y

/-- Total moment generating function `E[r ^ T]` of the trial count `T` of `A` on `c`. -/
noncomputable def totalMgf (A : CoinAlgorithm α) (c : PMF Bool) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∑' x, A.init x * totalMgfStep A.step c r n x

/-- Probability starting from `x` of halting strictly after `k` flips and within `n` flips. -/
noncomputable def haltAfter {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool) :
    ℕ → ℕ → α ⊕ S → ℝ≥0∞
  | _, 0, _ => 0
  | _, _ + 1, .inl _ => 0
  | 0, n + 1, .inr s =>
    ∑' b : Bool, c b * ∑' y, step s b y *
      match y with
      | .inl _ => 1
      | .inr s' => haltAfter step c 0 n (.inr s')
  | k + 1, n + 1, .inr s =>
    ∑' b : Bool, c b * ∑' y, step s b y * haltAfter step c k n y

theorem haltAfter_add_runFrom_none {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool) :
    ∀ (k n : ℕ), k ≤ n → ∀ (x : α ⊕ S),
      haltAfter step c k n x + runFrom step c n x none = runFrom step c k x none
  | 0, 0, _, x => by simp [haltAfter]
  | 0, n + 1, _, .inl _ => by simp [haltAfter]
  | 0, n + 1, _, .inr s => by
    simp only [haltAfter, runFrom_succ_inr, runFrom_zero_inr, PMF.bind_apply, PMF.pure_apply_self]
    rw [← tsum_add]
    have h1 : ∀ b : Bool, c b * (∑' y, step s b y *
        match y with | .inl _ => 1 | .inr s' => haltAfter step c 0 n (.inr s')) +
        c b * (∑' y, step s b y * runFrom step c n y none) = c b := by
      intro b
      rw [← mul_add, ← tsum_add]
      have h2 : ∀ y : α ⊕ S, step s b y *
          (match y with | .inl _ => 1 | .inr s' => haltAfter step c 0 n (.inr s')) +
          step s b y * runFrom step c n y none = step s b y := by
        intro y
        rw [← mul_add]
        cases y with
        | inl _ => simp
        | inr s' =>
          have ih := haltAfter_add_runFrom_none step c 0 n (Nat.zero_le n) (.inr s')
          simp only [runFrom_zero_inr, PMF.pure_apply_self] at ih
          rw [ih, mul_one]
      simp_rw [h2]
      rw [(step s b).tsum_coe, mul_one]
    simp_rw [h1]
    exact c.tsum_coe
  | k + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero k)
  | k + 1, n + 1, _, .inl _ => by simp [haltAfter]
  | k + 1, n + 1, h, .inr s => by
    simp only [haltAfter, runFrom_succ_inr, PMF.bind_apply]
    rw [← tsum_add]
    refine tsum_congr fun b ↦ ?_
    rw [← mul_add, ← tsum_add]
    congr 1; refine tsum_congr fun y ↦ ?_
    rw [← mul_add, haltAfter_add_runFrom_none step c k n (Nat.le_of_succ_le_succ h) y]

theorem pow_mul_haltAfter_le_totalMgfStep {S : Type*} (step : S → Bool → PMF (α ⊕ S))
    (c : PMF Bool) (r : ℝ≥0∞) (hr : 1 ≤ r) :
    ∀ (k n : ℕ) (x : α ⊕ S),
      r ^ (k + 1) * haltAfter step c k n x ≤ totalMgfStep step c r n x
  | _, 0, _ => by simp [haltAfter]
  | _, _ + 1, .inl _ => by simp [haltAfter]
  | 0, n + 1, .inr s => by
    rw [zero_add, pow_one]
    simp only [haltAfter, totalMgfStep]
    refine mul_le_mul_right (tsum_le_tsum fun b ↦ mul_le_mul_right ?_ (c b)) r
    refine tsum_le_tsum fun y ↦ mul_le_mul_right ?_ (step s b y)
    cases y with
    | inl _ => cases n <;> simp [totalMgfStep]
    | inr s' =>
      calc
        haltAfter step c 0 n (.inr s')
            ≤ r ^ 1 * haltAfter step c 0 n (.inr s') := by
              simpa [pow_one] using le_mul_of_one_le_left bot_le hr
        _ ≤ totalMgfStep step c r n (.inr s') :=
          pow_mul_haltAfter_le_totalMgfStep step c r hr 0 n (.inr s')
  | k + 1, n + 1, .inr s => by
    simp only [haltAfter, totalMgfStep]
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_right ?_ r
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun b ↦ ?_
    rw [← mul_assoc, mul_comm (r ^ (k + 1)), mul_assoc, ← ENNReal.tsum_mul_left]
    refine mul_le_mul_right (tsum_le_tsum fun y ↦ ?_) (c b)
    rw [← mul_assoc, mul_comm (r ^ (k + 1)), mul_assoc]
    exact mul_le_mul_right (pow_mul_haltAfter_le_totalMgfStep step c r hr k n y) (step s b y)

/-- Markov inequality for the trial count: `r ^ (k + 1) * P(T > k) ≤ E[r ^ T]`. -/
theorem pow_mul_run_none_le_totalMgf {A : CoinAlgorithm α} {c : PMF Bool} {r : ℝ≥0∞}
    (hr : 1 ≤ r) (hrtop : r ≠ ⊤)
    (hnone : Tendsto (fun n ↦ A.run c n none) atTop (𝓝 0)) (k : ℕ) :
    r ^ (k + 1) * A.run c k none ≤ A.totalMgf c r := by
  have hbound : ∀ n ≥ k,
      r ^ (k + 1) * (∑' x, A.init x * haltAfter A.step c k n x) ≤ A.totalMgf c r := by
    intro n _
    refine le_trans ?_ (le_iSup (fun m ↦ ∑' x, A.init x * totalMgfStep A.step c r m x) n)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x ↦ ?_
    rw [← mul_assoc, mul_comm (r ^ (k + 1)), mul_assoc]
    exact mul_le_mul_right (pow_mul_haltAfter_le_totalMgfStep A.step c r hr k n x) (A.init x)
  have hadd : ∀ n ≥ k,
      (∑' x, A.init x * haltAfter A.step c k n x) + A.run c n none = A.run c k none := by
    intro n hn
    simp only [run_eq_bind, PMF.bind_apply, ← tsum_add]
    refine tsum_congr fun x ↦ ?_
    rw [← mul_add, haltAfter_add_runFrom_none A.step c k n hn x]
  have hlim : Tendsto (fun n ↦ ∑' x, A.init x * haltAfter A.step c k n x) atTop
      (𝓝 (A.run c k none)) := by
    have hsub : ∀ᶠ n in atTop,
        (∑' x, A.init x * haltAfter A.step c k n x) = A.run c k none - A.run c n none := by
      filter_upwards [eventually_ge_atTop k] with n hn
      exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) (hadd n hn)
    refine Tendsto.congr' (EventuallyEq.symm hsub) ?_
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := A.run c k none)) hnone
      (Or.inl (PMF.apply_ne_top _ _))
  have hmul : Tendsto (fun n ↦ r ^ (k + 1) * ∑' x, A.init x * haltAfter A.step c k n x)
      atTop (𝓝 (r ^ (k + 1) * A.run c k none)) :=
    ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.pow_ne_top hrtop))
  exact le_of_tendsto hmul (by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hbound n hn)

/-- Upper bound on `totalMgfStep` in terms of `runFrom _ none`. -/
theorem totalMgfStep_le_one_add_sum {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hrtop : r ≠ ⊤) :
    ∀ (n : ℕ) (x : α ⊕ S),
      totalMgfStep step c r n x ≤
        1 + (r - 1) * ∑ k ∈ Finset.range n, r ^ k * runFrom step c k x none
  | 0, .inl _ => by simp [totalMgfStep]
  | 0, .inr _ => by simp [totalMgfStep]
  | _ + 1, .inl _ => by simp [totalMgfStep]
  | n + 1, .inr s => by
    simp only [totalMgfStep]
    have hstep : ∑' b : Bool, c b * ∑' y, step s b y * totalMgfStep step c r n y ≤
        1 + (r - 1) * ∑ k ∈ Finset.range n, r ^ k * runFrom step c (k + 1) (.inr s) none := by
      calc
        ∑' b : Bool, c b * ∑' y, step s b y * totalMgfStep step c r n y
            ≤ ∑' b : Bool, c b * ∑' y, step s b y *
                (1 + (r - 1) * ∑ k ∈ Finset.range n, r ^ k * runFrom step c k y none) := by
              refine tsum_le_tsum fun b ↦ mul_le_mul_right ?_ (c b)
              exact tsum_le_tsum fun y ↦
                mul_le_mul_right (totalMgfStep_le_one_add_sum step c hr hrtop n y) _
        _ = 1 + (r - 1) * ∑ k ∈ Finset.range n, r ^ k * runFrom step c (k + 1) (.inr s) none := by
              have hinner : ∀ b : Bool,
                  ∑' y, step s b y * (1 + (r - 1) *
                      ∑ k ∈ Finset.range n, r ^ k * runFrom step c k y none) =
                  1 + (r - 1) * ∑ k ∈ Finset.range n, r ^ k *
                      ∑' y, step s b y * runFrom step c k y none := by
                intro b
                simp_rw [mul_add, mul_one, tsum_add, (step s b).tsum_coe]
                congr 1
                simp_rw [Finset.mul_sum, ← tsum_finset_sum_ennreal]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
                refine tsum_congr fun y ↦ ?_; ring
              simp_rw [hinner, mul_add, mul_one, tsum_add, c.tsum_coe]
              congr 1
              simp_rw [Finset.mul_sum, ← tsum_finset_sum_ennreal]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [runFrom_succ_inr, PMF.bind_apply, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun b ↦ tsum_congr fun i ↦ ?_
              ring
    calc
      r * ∑' b : Bool, c b * ∑' y, step s b y * totalMgfStep step c r n y
          ≤ r * (1 + (r - 1) *
              ∑ k ∈ Finset.range n, r ^ k * runFrom step c (k + 1) (.inr s) none) :=
            mul_le_mul_right hstep r
      _ = r + (r - 1) *
            ∑ k ∈ Finset.range n, r ^ (k + 1) * runFrom step c (k + 1) (.inr s) none := by
            rw [mul_add, mul_one, ← mul_assoc, mul_comm r (r - 1), mul_assoc, Finset.mul_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← mul_assoc, pow_succ']
      _ = 1 + (r - 1) *
            ∑ k ∈ Finset.range (n + 1), r ^ k * runFrom step c k (.inr s) none := by
            rw [Finset.sum_range_succ', pow_zero, one_mul, runFrom_zero_inr, PMF.pure_apply_self,
              add_comm (∑ k ∈ Finset.range n, _), mul_add, mul_one, ← add_assoc, add_comm 1 (r - 1),
              tsub_add_cancel_of_le hr]

/-- Exponential tail `C * ρ ^ k` yields a finite explicit MGF bound for any `1 ≤ r < ρ⁻¹`. -/
theorem totalMgf_le_of_hasExpTail {A : CoinAlgorithm α} {c : PMF Bool} {C ρ r : ℝ}
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hr1 : 1 ≤ r) (hrρ : r * ρ < 1)
    (htail : A.HasExpTail c C ρ) :
    A.totalMgf c (ENNReal.ofReal r) ≤ ENNReal.ofReal (1 + (r - 1) * C / (1 - r * ρ)) := by
  have hr_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1
  have hr_pos : 0 ≤ r := le_trans zero_le_one hr1
  have hr_ne_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  refine iSup_le fun n ↦ ?_
  calc
    ∑' x, A.init x * totalMgfStep A.step c (ENNReal.ofReal r) n x
        ≤ ∑' x, A.init x * (1 + (ENNReal.ofReal r - 1) *
            ∑ k ∈ Finset.range n, (ENNReal.ofReal r) ^ k * runFrom A.step c k x none) :=
          tsum_le_tsum fun x ↦
            mul_le_mul_right (totalMgfStep_le_one_add_sum A.step c hr_ge hr_ne_top n x) _
    _ = 1 + (ENNReal.ofReal r - 1) *
          ∑ k ∈ Finset.range n, (ENNReal.ofReal r) ^ k * A.run c k none := by
          simp_rw [mul_add, mul_one, tsum_add, A.init.tsum_coe]
          congr 1
          simp_rw [Finset.mul_sum, ← tsum_finset_sum_ennreal]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [run_eq_bind, PMF.bind_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x ↦ ?_; ring
    _ ≤ 1 + (ENNReal.ofReal r - 1) *
          ∑' k : ℕ, (ENNReal.ofReal r) ^ k * ENNReal.ofReal (C * ρ ^ k) := by
          gcongr
          calc
            ∑ k ∈ Finset.range n, (ENNReal.ofReal r) ^ k * A.run c k none
                ≤ ∑ k ∈ Finset.range n, (ENNReal.ofReal r) ^ k * ENNReal.ofReal (C * ρ ^ k) :=
                  Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (htail k) _
            _ ≤ ∑' k : ℕ, (ENNReal.ofReal r) ^ k * ENNReal.ofReal (C * ρ ^ k) :=
                  sum_le_tsum _
    _ = ENNReal.ofReal (1 + (r - 1) * C / (1 - r * ρ)) := by
          have hgeom : ∑' k : ℕ, (ENNReal.ofReal r) ^ k * ENNReal.ofReal (C * ρ ^ k) =
              ENNReal.ofReal C * (1 - ENNReal.ofReal (r * ρ))⁻¹ := by
            calc
              ∑' k : ℕ, (ENNReal.ofReal r) ^ k * ENNReal.ofReal (C * ρ ^ k)
                  = ∑' k : ℕ, ENNReal.ofReal C * (ENNReal.ofReal (r * ρ)) ^ k := by
                    refine tsum_congr fun k ↦ ?_
                    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow hρ0,
                      ENNReal.ofReal_mul hr_pos, mul_pow]
                    ring
              _ = ENNReal.ofReal C * ∑' k : ℕ, (ENNReal.ofReal (r * ρ)) ^ k :=
                    ENNReal.tsum_mul_left
              _ = ENNReal.ofReal C * (1 - ENNReal.ofReal (r * ρ))⁻¹ := by
                    rw [ENNReal.tsum_geometric]
          rw [hgeom, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub r zero_le_one,
            ← ENNReal.ofReal_sub 1 (mul_nonneg hr_pos hρ0),
            ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hrρ),
            ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (sub_nonneg.mpr hr1),
            ← ENNReal.ofReal_add zero_le_one (by positivity), div_eq_mul_inv, mul_assoc]

/-! ### Exact-flip decomposition, repeated runs, and MGF multiplicativity -/

/-- Probability starting from `x` of halting on exact flip count `j` with output `a`. -/
noncomputable def exactHaltFrom {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool) :
    ℕ → α ⊕ S → α → ℝ≥0∞
  | 0, .inl a', a => by classical exact if a' = a then 1 else 0
  | 0, .inr _, _ => 0
  | _ + 1, .inl _, _ => 0
  | j + 1, .inr s, a => ∑' b : Bool, c b * ∑' y, step s b y * exactHaltFrom step c j y a

theorem sum_exactHaltFrom_eq_runFrom {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool) :
    ∀ (n : ℕ) (x : α ⊕ S) (a : α),
      ∑ j ∈ Finset.range (n + 1), exactHaltFrom step c j x a = runFrom step c n x (some a)
  | 0, .inl a', a => by
    classical simp [exactHaltFrom, PMF.pure_apply, eq_comm]
  | 0, .inr _, _ => by simp [exactHaltFrom]
  | n + 1, .inl a', a => by
    classical
    rw [Finset.sum_range_succ']
    simp [exactHaltFrom, PMF.pure_apply, eq_comm]
  | n + 1, .inr s, a => by
    rw [Finset.sum_range_succ']
    simp only [exactHaltFrom, add_zero, runFrom_succ_inr, PMF.bind_apply]
    simp_rw [← sum_exactHaltFrom_eq_runFrom step c n]
    rw [tsum_finset_sum_ennreal]
    refine tsum_congr fun b ↦ ?_
    rw [← Finset.mul_sum, tsum_finset_sum_ennreal]
    congr 1
    refine tsum_congr fun y ↦ ?_
    rw [← Finset.mul_sum]

private noncomputable def bcInl {A : CoinAlgorithm α} {B : CoinAlgorithm β} (s : A.State) :
    (A.bind fun _ ↦ B).State := Sum.inl s

private noncomputable def bcInr {A : CoinAlgorithm α} {B : CoinAlgorithm β} (a : α) (t : B.State) :
    (A.bind fun _ ↦ B).State := Sum.inr ⟨a, t⟩

private theorem runFrom_bind_inr_aux (A : CoinAlgorithm α) (B : CoinAlgorithm β) (c : PMF Bool)
    (a : α) :
    ∀ (n : ℕ) (x : β ⊕ B.State),
      runFrom (A.bind fun _ ↦ B).step c n (Sum.map id (bcInr a) x) =
        runFrom B.step c n x
  | 0, .inl _ => by simp
  | 0, .inr _ => by simp
  | _ + 1, .inl _ => by simp
  | n + 1, .inr t => by
    rw [Sum.map_inr, runFrom_succ_inr, runFrom_succ_inr]
    have hstep : ∀ b : Bool, (A.bind fun _ ↦ B).step (bcInr a t) b =
        (B.step t b).map (Sum.map id (bcInr a)) := fun _ ↦ rfl
    simp_rw [hstep, PMF.bind_map]
    exact congrArg c.bind (funext fun b ↦ congrArg (B.step t b).bind
      (funext fun y ↦ runFrom_bind_inr_aux A B c a n y))

/-- Multiplicativity of `totalMgf` for constant `bind`. -/
private theorem totalMgfStep_bind_inr (A : CoinAlgorithm α) (B : CoinAlgorithm β) (c : PMF Bool)
    (r : ℝ≥0∞) (a : α) :
    ∀ (n : ℕ) (t : β ⊕ B.State),
      totalMgfStep (A.bind fun _ ↦ B).step c r n (Sum.map id (bcInr a) t) =
        totalMgfStep B.step c r n t
  | 0, .inl _ => rfl
  | 0, .inr _ => rfl
  | _ + 1, .inl _ => rfl
  | n + 1, .inr t => by
    simp only [Sum.map_inr, totalMgfStep]
    have hstep : ∀ b : Bool, (A.bind fun _ ↦ B).step (bcInr a t) b =
        (B.step t b).map (Sum.map id (bcInr a)) := fun _ ↦ rfl
    simp_rw [hstep, tsum_pmf_map_mul]
    congr 1; refine tsum_congr fun b ↦ congrArg (c b * ·) (tsum_congr fun y ↦ ?_)
    rw [totalMgfStep_bind_inr A B c r a n y]

private theorem totalMgfStep_bind_const (A : CoinAlgorithm α) (B : CoinAlgorithm β) (c : PMF Bool)
    (r : ℝ≥0∞) :
    ∀ (n : ℕ) (x : α ⊕ A.State),
      (match x with
        | .inl _ => ∑' y, B.init y * totalMgfStep B.step c r n y
        | .inr s => totalMgfStep (A.bind fun _ ↦ B).step c r n (.inr (bcInl s))) ≤
        totalMgfStep A.step c r n x * B.totalMgf c r
  | 0, .inl _ => by
    simp only [totalMgfStep, one_mul]
    exact le_iSup (fun m ↦ ∑' y, B.init y * totalMgfStep B.step c r m y) 0
  | 0, .inr _ => by simp [totalMgfStep]
  | n + 1, .inl _ => by
    simp only [totalMgfStep, one_mul]
    exact le_iSup (fun m ↦ ∑' y, B.init y * totalMgfStep B.step c r m y) (n + 1)
  | n + 1, .inr s => by
    have hstep_eq : ∀ b : Bool,
        (A.bind fun _ ↦ B).step (bcInl s) b =
          (A.step s b).bind fun y ↦ match y with
            | .inl a => B.init.map (Sum.map id (bcInr a))
            | .inr s' => PMF.pure (.inr (bcInl s')) := fun _ ↦ rfl
    simp only [totalMgfStep]
    simp_rw [hstep_eq, tsum_pmf_bind_mul]
    have hinner : ∀ y : α ⊕ A.State,
        ∑' u, (match y with
            | .inl a => B.init.map (Sum.map id (bcInr a))
            | .inr s' => PMF.pure (.inr (bcInl s'))) u *
            totalMgfStep (A.bind fun _ ↦ B).step c r n u =
        match y with
        | .inl _ => ∑' t, B.init t * totalMgfStep B.step c r n t
        | .inr s' => totalMgfStep (A.bind fun _ ↦ B).step c r n (.inr (bcInl s')) := by
      intro y
      cases y with
      | inl a =>
        rw [tsum_pmf_map_mul]
        exact tsum_congr fun t ↦ by rw [totalMgfStep_bind_inr A B c r a n t]
      | inr s' =>
        classical
        rw [tsum_eq_single (.inr (bcInl s'))]
        · simp
        · intro u hu; simp [hu]
    simp_rw [hinner]
    calc
      r * ∑' b : Bool, c b * ∑' y, A.step s b y *
          (match y with
          | .inl _ => ∑' t, B.init t * totalMgfStep B.step c r n t
          | .inr s' => totalMgfStep (A.bind fun _ ↦ B).step c r n (.inr (bcInl s')))
          ≤ r * ∑' b : Bool, c b * ∑' y, A.step s b y *
              (totalMgfStep A.step c r n y * B.totalMgf c r) := by
            refine mul_le_mul_right (tsum_le_tsum fun b ↦ mul_le_mul_right ?_ (c b)) r
            exact tsum_le_tsum fun y ↦ mul_le_mul_right (totalMgfStep_bind_const A B c r n y) _
      _ = (r * ∑' b : Bool, c b * ∑' y, A.step s b y * totalMgfStep A.step c r n y) *
            B.totalMgf c r := by
            simp_rw [← mul_assoc, ENNReal.tsum_mul_right, ← mul_assoc, ENNReal.tsum_mul_right]
            rw [mul_assoc]

theorem totalMgf_bind_const_le (A : CoinAlgorithm α) (B : CoinAlgorithm β) (c : PMF Bool)
    (r : ℝ≥0∞) :
    (A.bind fun _ ↦ B).totalMgf c r ≤ A.totalMgf c r * B.totalMgf c r := by
  refine iSup_le fun n ↦ ?_
  have hinit_eq : (A.bind fun _ ↦ B).init = A.init.bind fun x ↦ match x with
      | .inl a => B.init.map (Sum.map id (bcInr a))
      | .inr s => PMF.pure (.inr (bcInl s)) := rfl
  have hinit : ∑' u, (A.bind fun _ ↦ B).init u * totalMgfStep (A.bind fun _ ↦ B).step c r n u =
      ∑' x, A.init x * match x with
        | .inl _ => ∑' t, B.init t * totalMgfStep B.step c r n t
        | .inr s => totalMgfStep (A.bind fun _ ↦ B).step c r n (.inr (bcInl s)) := by
    rw [hinit_eq, tsum_pmf_bind_mul]
    refine tsum_congr fun x ↦ congrArg (A.init x * ·) ?_
    cases x with
    | inl a =>
      rw [tsum_pmf_map_mul]
      exact tsum_congr fun t ↦ by rw [totalMgfStep_bind_inr A B c r a n t]
    | inr s =>
      classical
      rw [tsum_eq_single (.inr (bcInl s))]
      · simp
      · intro u hu; simp [hu]
  rw [hinit]
  calc
    ∑' x, A.init x * (match x with
        | .inl _ => ∑' t, B.init t * totalMgfStep B.step c r n t
        | .inr s => totalMgfStep (A.bind fun _ ↦ B).step c r n (.inr (bcInl s)))
        ≤ ∑' x, A.init x * (totalMgfStep A.step c r n x * B.totalMgf c r) :=
          tsum_le_tsum fun x ↦ mul_le_mul_right (totalMgfStep_bind_const A B c r n x) _
    _ = (∑' x, A.init x * totalMgfStep A.step c r n x) * B.totalMgf c r := by
          simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
    _ ≤ A.totalMgf c r * B.totalMgf c r :=
          mul_le_mul_left (le_iSup (fun m ↦ ∑' x, A.init x * totalMgfStep A.step c r m x) n) _

/-- Running `m` independent copies of `A` sequentially (ignoring outputs). -/
noncomputable def repeatUnit (A : CoinAlgorithm α) : ℕ → CoinAlgorithm Unit
  | 0 => ofPMF (PMF.pure ())
  | m + 1 => A.bind fun _ ↦ repeatUnit A m

theorem totalMgf_ofPMF_le (d : PMF α) (c : PMF Bool) (r : ℝ≥0∞) :
    (ofPMF d).totalMgf c r ≤ 1 := by
  refine iSup_le fun n ↦ ?_
  have hinit : (ofPMF d).init = d.map Sum.inl := rfl
  rw [hinit, tsum_pmf_map_mul]
  have h1 : ∀ a, totalMgfStep (ofPMF d).step c r n (.inl a) = 1 := fun a ↦ by
    cases n <;> rfl
  simp [h1, d.tsum_coe]

private noncomputable def mapSt {A : CoinAlgorithm α} {f : α → β} (s : A.State) :
    (A.map f).State := s

private theorem totalMgfStep_map (A : CoinAlgorithm α) (f : α → β) (c : PMF Bool) (r : ℝ≥0∞) :
    ∀ (n : ℕ) (x : α ⊕ A.State),
      totalMgfStep (A.map f).step c r n (Sum.map f mapSt x) = totalMgfStep A.step c r n x
  | 0, .inl _ => rfl
  | 0, .inr _ => rfl
  | _ + 1, .inl _ => rfl
  | n + 1, .inr s => by
    rw [Sum.map_inr]
    simp only [totalMgfStep]
    have hstep : ∀ b : Bool, (A.map f).step (mapSt s) b = (A.step s b).map (Sum.map f mapSt) :=
      fun _ ↦ rfl
    simp_rw [hstep, tsum_pmf_map_mul]
    congr 1; refine tsum_congr fun b ↦ congrArg (c b * ·) (tsum_congr fun y ↦ ?_)
    rw [totalMgfStep_map A f c r n y]

theorem totalMgf_map_eq (A : CoinAlgorithm α) (f : α → β) (c : PMF Bool) (r : ℝ≥0∞) :
    (A.map f).totalMgf c r = A.totalMgf c r := by
  dsimp [totalMgf]
  refine iSup_congr fun n ↦ ?_
  have hinit : (A.map f).init = A.init.map (Sum.map f mapSt) := rfl
  rw [hinit, tsum_pmf_map_mul]
  exact tsum_congr fun x ↦ by rw [totalMgfStep_map A f c r n x]

private noncomputable def bgInl {A : CoinAlgorithm α} {B : α → CoinAlgorithm β} (s : A.State) :
    (A.bind B).State := Sum.inl s

private noncomputable def bgInr {A : CoinAlgorithm α} {B : α → CoinAlgorithm β}
    (a : α) (t : (B a).State) : (A.bind B).State := Sum.inr ⟨a, t⟩

private theorem totalMgfStep_bind_inr_gen (A : CoinAlgorithm α) (B : α → CoinAlgorithm β)
    (c : PMF Bool) (r : ℝ≥0∞) (a : α) :
    ∀ (n : ℕ) (t : β ⊕ (B a).State),
      totalMgfStep (A.bind B).step c r n (Sum.map id (bgInr a) t) =
        totalMgfStep (B a).step c r n t
  | 0, .inl _ => rfl
  | 0, .inr _ => rfl
  | _ + 1, .inl _ => rfl
  | n + 1, .inr t => by
    simp only [Sum.map_inr, totalMgfStep]
    have hstep : ∀ b : Bool, (A.bind B).step (bgInr a t) b =
        ((B a).step t b).map (Sum.map id (bgInr a)) := fun _ ↦ rfl
    simp_rw [hstep, tsum_pmf_map_mul]
    congr 1; refine tsum_congr fun b ↦ congrArg (c b * ·) (tsum_congr fun y ↦ ?_)
    rw [totalMgfStep_bind_inr_gen A B c r a n y]

private theorem totalMgfStep_bind_gen (A : CoinAlgorithm α) (B : α → CoinAlgorithm β)
    (c : PMF Bool) (r M : ℝ≥0∞) (hB : ∀ a, (B a).totalMgf c r ≤ M) :
    ∀ (n : ℕ) (x : α ⊕ A.State),
      (match x with
        | .inl a => ∑' y, (B a).init y * totalMgfStep (B a).step c r n y
        | .inr s => totalMgfStep (A.bind B).step c r n (.inr (bgInl s))) ≤
        totalMgfStep A.step c r n x * M
  | 0, .inl a => by
    simp only [totalMgfStep, one_mul]
    exact le_trans (le_iSup (fun m ↦ ∑' y, (B a).init y * totalMgfStep (B a).step c r m y) 0) (hB a)
  | 0, .inr _ => by simp [totalMgfStep]
  | n + 1, .inl a => by
    simp only [totalMgfStep, one_mul]
    exact le_trans (le_iSup (fun m ↦ ∑' y, (B a).init y * totalMgfStep (B a).step c r m y) (n + 1))
      (hB a)
  | n + 1, .inr s => by
    have hstep_eq : ∀ b : Bool,
        (A.bind B).step (bgInl s) b =
          (A.step s b).bind fun y ↦ match y with
            | .inl a => (B a).init.map (Sum.map id (bgInr a))
            | .inr s' => PMF.pure (.inr (bgInl s')) := fun _ ↦ rfl
    simp only [totalMgfStep]
    simp_rw [hstep_eq, tsum_pmf_bind_mul]
    have hinner : ∀ y : α ⊕ A.State,
        ∑' u, (match y with
            | .inl a => (B a).init.map (Sum.map id (bgInr a))
            | .inr s' => PMF.pure (.inr (bgInl s'))) u *
            totalMgfStep (A.bind B).step c r n u =
        match y with
        | .inl a => ∑' t, (B a).init t * totalMgfStep (B a).step c r n t
        | .inr s' => totalMgfStep (A.bind B).step c r n (.inr (bgInl s')) := by
      intro y
      cases y with
      | inl a =>
        rw [tsum_pmf_map_mul]
        exact tsum_congr fun t ↦ by rw [totalMgfStep_bind_inr_gen A B c r a n t]
      | inr s' =>
        classical
        rw [tsum_eq_single (.inr (bgInl s'))]
        · simp
        · intro u hu; simp [hu]
    simp_rw [hinner]
    calc
      r * ∑' b : Bool, c b * ∑' y, A.step s b y *
          (match y with
          | .inl a => ∑' t, (B a).init t * totalMgfStep (B a).step c r n t
          | .inr s' => totalMgfStep (A.bind B).step c r n (.inr (bgInl s')))
          ≤ r * ∑' b : Bool, c b * ∑' y, A.step s b y * (totalMgfStep A.step c r n y * M) := by
            refine mul_le_mul_right (tsum_le_tsum fun b ↦ mul_le_mul_right ?_ (c b)) r
            exact tsum_le_tsum fun y ↦ mul_le_mul_right (totalMgfStep_bind_gen A B c r M hB n y) _
      _ = (r * ∑' b : Bool, c b * ∑' y, A.step s b y * totalMgfStep A.step c r n y) * M := by
            simp_rw [← mul_assoc, ENNReal.tsum_mul_right, ← mul_assoc, ENNReal.tsum_mul_right]
            rw [mul_assoc]

theorem totalMgf_bind_le (A : CoinAlgorithm α) (B : α → CoinAlgorithm β) (c : PMF Bool)
    (r M : ℝ≥0∞) (hB : ∀ a, (B a).totalMgf c r ≤ M) :
    (A.bind B).totalMgf c r ≤ A.totalMgf c r * M := by
  refine iSup_le fun n ↦ ?_
  have hinit_eq : (A.bind B).init = A.init.bind fun x ↦ match x with
      | .inl a => (B a).init.map (Sum.map id (bgInr a))
      | .inr s => PMF.pure (.inr (bgInl s)) := rfl
  have hinit : ∑' u, (A.bind B).init u * totalMgfStep (A.bind B).step c r n u =
      ∑' x, A.init x * match x with
        | .inl a => ∑' t, (B a).init t * totalMgfStep (B a).step c r n t
        | .inr s => totalMgfStep (A.bind B).step c r n (.inr (bgInl s)) := by
    rw [hinit_eq, tsum_pmf_bind_mul]
    refine tsum_congr fun x ↦ congrArg (A.init x * ·) ?_
    cases x with
    | inl a =>
      rw [tsum_pmf_map_mul]
      exact tsum_congr fun t ↦ by rw [totalMgfStep_bind_inr_gen A B c r a n t]
    | inr s =>
      classical
      rw [tsum_eq_single (.inr (bgInl s))]
      · simp
      · intro u hu; simp [hu]
  rw [hinit]
  calc
    ∑' x, A.init x * (match x with
        | .inl a => ∑' t, (B a).init t * totalMgfStep (B a).step c r n t
        | .inr s => totalMgfStep (A.bind B).step c r n (.inr (bgInl s)))
        ≤ ∑' x, A.init x * (totalMgfStep A.step c r n x * M) :=
          tsum_le_tsum fun x ↦ mul_le_mul_right (totalMgfStep_bind_gen A B c r M hB n x) _
    _ = (∑' x, A.init x * totalMgfStep A.step c r n x) * M := by
          simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
    _ ≤ A.totalMgf c r * M :=
          mul_le_mul_left (le_iSup (fun m ↦ ∑' x, A.init x * totalMgfStep A.step c r m x) n) _

theorem totalMgf_repeatUnit_le (A : CoinAlgorithm α) (c : PMF Bool) (r : ℝ≥0∞) :
    ∀ m : ℕ, (repeatUnit A m).totalMgf c r ≤ (A.totalMgf c r) ^ m
  | 0 => by
    rw [repeatUnit, pow_zero]
    exact totalMgf_ofPMF_le (PMF.pure ()) c r
  | m + 1 => by
    rw [repeatUnit, pow_succ']
    exact le_trans (totalMgf_bind_const_le A (repeatUnit A m) c r)
      (mul_le_mul_right (totalMgf_repeatUnit_le A c r m) _)

theorem repeatUnit_tendsto_none {A : CoinAlgorithm α} {c : PMF Bool}
    (hnone : Tendsto (fun n ↦ A.run c n none) atTop (𝓝 0)) :
    ∀ m : ℕ, Tendsto (fun n ↦ (repeatUnit A m).run c n none) atTop (𝓝 0)
  | 0 => by
    have : ∀ n, (repeatUnit A 0).run c n none = 0 := fun n ↦ by
      simp [repeatUnit, run_ofPMF]
    simp [this]
  | m + 1 => by
    have ih := repeatUnit_tendsto_none hnone m
    have hbound : ∀ n, (repeatUnit A (m + 1)).run c n none ≤
        A.run c (n / 2) none + (repeatUnit A m).run c (n / 2) none := by
      intro n
      have h1 := (repeatUnit A (m + 1)).antitone_run_none c (show n / 2 + n / 2 ≤ n by omega)
      have h2 := run_bind_none_le A (fun _ ↦ repeatUnit A m) c (n / 2) (n / 2)
      refine le_trans (le_trans h1 h2) (add_le_add le_rfl ?_)
      rw [ENNReal.tsum_mul_right]
      calc
        (∑' a, A.run c (n / 2) (some a)) * (repeatUnit A m).run c (n / 2) none
            ≤ 1 * (repeatUnit A m).run c (n / 2) none := by
              gcongr
              exact le_trans le_add_self (A.run_none_add_tsum_some c (n / 2)).le
        _ = (repeatUnit A m).run c (n / 2) none := one_mul _
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
    have hsum : Tendsto (fun n ↦ A.run c (n / 2) none + (repeatUnit A m).run c (n / 2) none)
        atTop (𝓝 0) := by
      simpa using (hnone.comp hdiv).add (ih.comp hdiv)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ bot_le) hbound

/-- Exact convolution identity for `bind` with a constant continuation `B`. -/
private theorem runFrom_bind_const_none_eq (A : CoinAlgorithm Bool) (B : CoinAlgorithm β)
    (c : PMF Bool) :
    ∀ (k : ℕ) (x : Bool ⊕ A.State),
      (match x with
        | .inl _ => B.run c k
        | .inr s => runFrom (A.bind fun _ ↦ B).step c k (.inr (bcInl s))) none =
        runFrom A.step c k x none +
          ∑ j ∈ Finset.range (k + 1),
            (∑ b : Bool, exactHaltFrom A.step c j x b) * B.run c (k - j) none
  | 0, .inl a => by
    cases a <;> simp [exactHaltFrom]
  | 0, .inr s => by
    dsimp only
    rw [runFrom_zero_inr, runFrom_zero_inr]
    simp [exactHaltFrom]
  | k + 1, .inl a => by
    rw [Finset.sum_range_succ']
    cases a <;> simp [exactHaltFrom]
  | k + 1, .inr s => by
    dsimp only
    rw [runFrom_succ_inr, runFrom_succ_inr]
    have hstep_eq : ∀ bit : Bool,
        (A.bind fun _ ↦ B).step (bcInl s) bit =
          (A.step s bit).bind fun y ↦ match y with
            | .inl a => B.init.map (Sum.map id (bcInr a))
            | .inr s' => PMF.pure (.inr (bcInl s')) := by
      intro bit
      change (A.step s bit).bind _ = _
      refine congrArg (A.step s bit).bind (funext fun y ↦ ?_)
      cases y <;> rfl
    simp_rw [hstep_eq]
    have hsw : ∀ bit : Bool,
        ((A.step s bit).bind fun y ↦ match y with
            | .inl a => B.init.map (Sum.map id (bcInr a))
            | .inr s' => PMF.pure (.inr (bcInl s'))).bind
            (runFrom (A.bind fun _ ↦ B).step c k) =
        (A.step s bit).bind fun y ↦ match y with
          | .inl _ => B.run c k
          | .inr s' => runFrom (A.bind fun _ ↦ B).step c k (.inr (bcInl s')) := by
      intro bit
      rw [PMF.bind_bind]
      refine congrArg (A.step s bit).bind (funext fun y ↦ ?_)
      cases y with
      | inl a =>
        simp only [run_eq_bind, PMF.bind_map]
        exact congrArg B.init.bind (funext fun t ↦ runFrom_bind_inr_aux A B c a k t)
      | inr s' => rw [PMF.pure_bind]
    simp_rw [hsw, PMF.bind_apply, runFrom_bind_const_none_eq A B c k]
    simp_rw [mul_add, tsum_add, mul_add, tsum_add]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [exactHaltFrom, Finset.sum_const_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
    simp_rw [Finset.mul_sum, ← tsum_finset_sum_ennreal, Finset.mul_sum, ← tsum_finset_sum_ennreal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← tsum_finset_sum_ennreal,
      Finset.mul_sum, ← tsum_finset_sum_ennreal]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun bit ↦ tsum_congr fun y ↦ ?_; ring

theorem run_bind_const_none_eq (A : CoinAlgorithm Bool) (B : CoinAlgorithm β) (c : PMF Bool)
    (k : ℕ) :
    (A.bind fun _ ↦ B).run c k none =
      A.run c k none +
        ∑ j ∈ Finset.range (k + 1),
          (∑ b : Bool, ∑' x, A.init x * exactHaltFrom A.step c j x b) * B.run c (k - j) none := by
  have hrun : (A.bind fun _ ↦ B).run c k = A.init.bind fun x ↦
      match x with
      | .inl _ => B.run c k
      | .inr s => runFrom (A.bind fun _ ↦ B).step c k (.inr (bcInl s)) := by
    rw [run_eq_bind]
    have hinit_eq : (A.bind fun _ ↦ B).init = A.init.bind fun x ↦ match x with
        | .inl a => B.init.map (Sum.map id (bcInr a))
        | .inr s => PMF.pure (.inr (bcInl s)) := by
      change A.init.bind _ = _
      refine congrArg A.init.bind (funext fun x ↦ ?_)
      cases x <;> rfl
    rw [hinit_eq, PMF.bind_bind]
    refine congrArg A.init.bind (funext fun x ↦ ?_)
    cases x with
    | inl a =>
      simp only [run_eq_bind, PMF.bind_map]
      exact congrArg B.init.bind (funext fun t ↦ runFrom_bind_inr_aux A B c a k t)
    | inr s => rw [PMF.pure_bind]
  rw [hrun]
  rw [run_eq_bind A]
  simp only [PMF.bind_apply]
  simp_rw [runFrom_bind_const_none_eq A B c k, mul_add, tsum_add]
  congr 1
  simp_rw [Finset.mul_sum, ← tsum_finset_sum_ennreal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← tsum_finset_sum_ennreal]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun x ↦ ?_; ring

/-! ### Subroutine composition (`compose`) -/

/-- Substitute `inner` (padded by 1 flip so every subroutine call consumes at least 1 flip) for
every coin flip of `outer`. -/
noncomputable def compose (outer : CoinAlgorithm α) (inner : CoinAlgorithm Bool) :
    CoinAlgorithm α where
  State := outer.State × inner.padOneFlip.State
  init := outer.init.map (Sum.map id fun s ↦ (s, .inl ()))
  step
    | (s, t), b => (inner.padOneFlip.step t b).bind fun
        | .inl out => (outer.step s out).map (Sum.map id fun s' ↦ (s', .inl ()))
        | .inr t' => PMF.pure (.inr (s, t'))

private noncomputable def padStart (inner : CoinAlgorithm Bool) : inner.padOneFlip.State :=
  Sum.inl ()

private noncomputable def compSt {outer : CoinAlgorithm α} {inner : CoinAlgorithm Bool}
    (s : outer.State) (t : inner.padOneFlip.State) : (compose outer inner).State :=
  (s, t)

private theorem run_padOneFlip_eq_runFrom (inner : CoinAlgorithm Bool) (c : PMF Bool) (k : ℕ) :
    inner.padOneFlip.run c k = runFrom inner.padOneFlip.step c k (.inr (padStart inner)) := by
  rw [run_eq_bind]
  have hinit : inner.padOneFlip.init = PMF.pure (.inr (padStart inner)) := rfl
  rw [hinit, PMF.pure_bind]

/-- Master exact decomposition of `compose` after `k` flips of `c`. -/
private theorem runFrom_compose_eq (outer : CoinAlgorithm α) (inner : CoinAlgorithm Bool)
    (c : PMF Bool) :
    ∀ (k : ℕ) (s : outer.State) (t : inner.padOneFlip.State) (o : Option α),
      runFrom (compose outer inner).step c k (.inr (compSt s t)) o =
        (if o = none then runFrom inner.padOneFlip.step c k (.inr t) none else 0) +
        ∑ j ∈ Finset.range (k + 1), ∑ b : Bool,
          exactHaltFrom inner.padOneFlip.step c j (.inr t) b *
            ((outer.step s b).bind fun
              | .inl a => PMF.pure (some a)
              | .inr s' => runFrom (compose outer inner).step c (k - j)
                  (.inr (compSt s' (padStart inner)))) o
  | 0, _, _, o => by
    rw [runFrom_zero_inr, runFrom_zero_inr]
    cases o <;> simp [exactHaltFrom]
  | k + 1, s, t, o => by
    rw [runFrom_succ_inr]
    have hstep_eq : ∀ bit : Bool,
        (compose outer inner).step (compSt s t) bit =
          (inner.padOneFlip.step t bit).bind fun u ↦ match u with
            | .inl out => (outer.step s out).map
                (Sum.map id fun s' ↦ compSt s' (padStart inner))
            | .inr t' => PMF.pure (.inr (compSt s t')) := fun _ ↦ rfl
    simp_rw [hstep_eq]
    have hsw : ∀ bit : Bool,
        ((inner.padOneFlip.step t bit).bind fun u ↦ match u with
            | .inl out => (outer.step s out).map
                (Sum.map id fun s' ↦ compSt s' (padStart inner))
            | .inr t' => PMF.pure (.inr (compSt s t'))).bind
            (runFrom (compose outer inner).step c k) =
        (inner.padOneFlip.step t bit).bind fun u ↦ match u with
          | .inl out => (outer.step s out).bind fun
              | .inl a => PMF.pure (some a)
              | .inr s' => runFrom (compose outer inner).step c k
                  (.inr (compSt s' (padStart inner)))
          | .inr t' => runFrom (compose outer inner).step c k (.inr (compSt s t')) := by
      intro bit
      rw [PMF.bind_bind]
      refine congrArg (inner.padOneFlip.step t bit).bind (funext fun u ↦ ?_)
      cases u with
      | inl out =>
        rw [PMF.bind_map]
        refine congrArg (outer.step s out).bind (funext fun y ↦ ?_)
        cases y with
        | inl a => exact runFrom_inl _ _ _ _
        | inr s' => rfl
      | inr t' => rw [PMF.pure_bind]
    simp_rw [hsw, PMF.bind_apply]
    have hmatch : ∀ u : Bool ⊕ inner.padOneFlip.State,
        (match u with
          | .inl out => (outer.step s out).bind fun
              | .inl a => PMF.pure (some a)
              | .inr s' => runFrom (compose outer inner).step c k
                  (.inr (compSt s' (padStart inner)))
          | .inr t' => runFrom (compose outer inner).step c k (.inr (compSt s t'))) o =
        (if o = none then runFrom inner.padOneFlip.step c k u none else 0) +
        ∑ j ∈ Finset.range (k + 1), ∑ b : Bool,
          exactHaltFrom inner.padOneFlip.step c j u b *
            ((outer.step s b).bind fun
              | .inl a => PMF.pure (some a)
              | .inr s' => runFrom (compose outer inner).step c (k - j)
                  (.inr (compSt s' (padStart inner)))) o := by
      intro u
      cases u with
      | inl out =>
        rw [Finset.sum_range_succ']
        have hrest : ∑ x ∈ Finset.range k, ∑ b : Bool,
            exactHaltFrom inner.padOneFlip.step c (x + 1) (.inl out) b *
              ((outer.step s b).bind fun
                | .inl a => PMF.pure (some a)
                | .inr s' => runFrom (compose outer inner).step c (k - (x + 1))
                    (.inr (compSt s' (padStart inner)))) o = 0 := by
          simp [exactHaltFrom]
        rw [hrest, zero_add, Nat.sub_zero]
        have hnone0 : (if o = none then runFrom inner.padOneFlip.step c k (.inl out) none else 0) =
            0 := by
          split_ifs <;> simp
        rw [hnone0, zero_add]
        cases out <;> simp [exactHaltFrom]
      | inr t' =>
        exact runFrom_compose_eq outer inner c k s t' o
    simp_rw [hmatch, mul_add, tsum_add, mul_add, tsum_add]
    congr 1
    · split_ifs with ho
      · simp only [runFrom_succ_inr, PMF.bind_apply]
      · simp
    · rw [Finset.sum_range_succ']
      simp only [exactHaltFrom, Finset.sum_const_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
      simp_rw [Finset.mul_sum, ← tsum_finset_sum_ennreal, Finset.mul_sum, ← tsum_finset_sum_ennreal]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun bit ↦ ?_
      rw [mul_assoc, ← ENNReal.tsum_mul_right]
      exact congrArg (c bit * ·) (tsum_congr fun u ↦ (mul_assoc _ _ _).symm)

private theorem runFrom_compose_some_le (outer : CoinAlgorithm α) (inner : CoinAlgorithm Bool)
    (c c' : PMF Bool) (hinner : inner.Generates c c') :
    ∀ (k : ℕ) (s : outer.State) (a : α),
      runFrom (compose outer inner).step c k (.inr (compSt s (padStart inner))) (some a) ≤
        runFrom outer.step c' k (.inr s) (some a)
  | 0, _, _ => by rw [runFrom_zero_inr]; simp
  | k + 1, s, a => by
    rw [runFrom_compose_eq outer inner c (k + 1) s (padStart inner) (some a)]
    simp only [Option.some_ne_none, ↓reduceIte, zero_add, runFrom_succ_inr, PMF.bind_apply]
    have hstep_le : ∀ j ∈ Finset.range (k + 2), ∀ b : Bool,
        exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b *
          ((outer.step s b).bind fun
            | .inl a' => PMF.pure (some a')
            | .inr s' => runFrom (compose outer inner).step c (k + 1 - j)
                (.inr (compSt s' (padStart inner)))) (some a) ≤
        exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b *
          ((outer.step s b).bind (runFrom outer.step c' k)) (some a) := by
      intro j _ b
      cases j with
      | zero => simp [exactHaltFrom]
      | succ j' =>
        refine mul_le_mul_right ?_ _
        simp only [PMF.bind_apply]
        refine tsum_le_tsum fun y ↦ mul_le_mul_right ?_ (outer.step s b y)
        cases y with
        | inl _ => simp
        | inr s' =>
          have hkj : k + 1 - (j' + 1) ≤ k := by omega
          exact le_trans
            (runFrom_compose_some_le outer inner c c' hinner (k + 1 - (j' + 1)) s' a)
            (monotone_runFrom_some outer.step c' (.inr s') a hkj)
    calc
      ∑ j ∈ Finset.range (k + 2), ∑ b : Bool,
          exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b *
            ((outer.step s b).bind fun
              | .inl a' => PMF.pure (some a')
              | .inr s' => runFrom (compose outer inner).step c (k + 1 - j)
                  (.inr (compSt s' (padStart inner)))) (some a)
          ≤ ∑ j ∈ Finset.range (k + 2), ∑ b : Bool,
              exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b *
                ((outer.step s b).bind (runFrom outer.step c' k)) (some a) :=
            Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun b _ ↦ hstep_le j hj b
      _ = ∑ b : Bool, (∑ j ∈ Finset.range (k + 2),
              exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b) *
            ((outer.step s b).bind (runFrom outer.step c' k)) (some a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_mul]
      _ ≤ ∑' b : Bool, c' b * ((outer.step s b).bind (runFrom outer.step c' k)) (some a) := by
            rw [tsum_fintype (L := SummationFilter.unconditional _)]
            refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_left ?_ _
            rw [sum_exactHaltFrom_eq_runFrom, ← run_padOneFlip_eq_runFrom]
            exact le_trans (inner.padOneFlip.run_le_outputProb c (k + 1) b)
              (padOneFlip_generates hinner b).le

private theorem runFrom_compose_none_le (outer : CoinAlgorithm α) (inner : CoinAlgorithm Bool)
    (c c' : PMF Bool) (hinner : inner.Generates c c') :
    ∀ (m k : ℕ) (s : outer.State),
      runFrom (compose outer inner).step c k (.inr (compSt s (padStart inner))) none ≤
        runFrom outer.step c' m (.inr s) none + (repeatUnit inner.padOneFlip m).run c k none
  | 0, _, _ => by
    rw [runFrom_zero_inr, PMF.pure_apply_self]
    exact le_trans (PMF.coe_le_one _ _) le_self_add
  | m + 1, k, s => by
    rw [runFrom_compose_eq outer inner c k s (padStart inner) none]
    simp only [↓reduceIte, ← run_padOneFlip_eq_runFrom]
    have hbound : ∑ j ∈ Finset.range (k + 1), ∑ b : Bool,
        exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b *
          ((outer.step s b).bind fun
            | .inl a => PMF.pure (some a)
            | .inr s' => runFrom (compose outer inner).step c (k - j)
                (.inr (compSt s' (padStart inner)))) none ≤
        runFrom outer.step c' (m + 1) (.inr s) none +
          ∑ j ∈ Finset.range (k + 1),
            (∑ b : Bool, exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b) *
              (repeatUnit inner.padOneFlip m).run c (k - j) none := by
      have hterm : ∀ j ∈ Finset.range (k + 1), ∀ b : Bool,
          ((outer.step s b).bind fun
            | .inl a => PMF.pure (some a)
            | .inr s' => runFrom (compose outer inner).step c (k - j)
                (.inr (compSt s' (padStart inner)))) none ≤
          ((outer.step s b).bind (runFrom outer.step c' m)) none +
            (repeatUnit inner.padOneFlip m).run c (k - j) none := by
        intro j _ b
        simp only [PMF.bind_apply]
        calc
          ∑' y, outer.step s b y * (match y with
              | .inl a => PMF.pure (some a)
              | .inr s' => runFrom (compose outer inner).step c (k - j)
                  (.inr (compSt s' (padStart inner)))) none
              ≤ ∑' y, outer.step s b y *
                  (runFrom outer.step c' m y none +
                    (repeatUnit inner.padOneFlip m).run c (k - j) none) := by
                refine tsum_le_tsum fun y ↦ mul_le_mul_right ?_ (outer.step s b y)
                cases y with
                | inl _ => simp
                | inr s' => exact runFrom_compose_none_le outer inner c c' hinner m (k - j) s'
          _ = (∑' y, outer.step s b y * runFrom outer.step c' m y none) +
                (repeatUnit inner.padOneFlip m).run c (k - j) none := by
                simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right,
                  (outer.step s b).tsum_coe, one_mul]
      calc
        ∑ j ∈ Finset.range (k + 1), ∑ b : Bool,
            exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b *
              ((outer.step s b).bind fun
                | .inl a => PMF.pure (some a)
                | .inr s' => runFrom (compose outer inner).step c (k - j)
                    (.inr (compSt s' (padStart inner)))) none
            ≤ ∑ j ∈ Finset.range (k + 1), ∑ b : Bool,
                exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b *
                  (((outer.step s b).bind (runFrom outer.step c' m)) none +
                    (repeatUnit inner.padOneFlip m).run c (k - j) none) :=
              Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun b _ ↦
                mul_le_mul_right (hterm j hj b) _
        _ = (∑ b : Bool, (∑ j ∈ Finset.range (k + 1),
                exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b) *
              ((outer.step s b).bind (runFrom outer.step c' m)) none) +
            ∑ j ∈ Finset.range (k + 1),
              (∑ b : Bool, exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b) *
                (repeatUnit inner.padOneFlip m).run c (k - j) none := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_mul]
              · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
        _ ≤ runFrom outer.step c' (m + 1) (.inr s) none +
            ∑ j ∈ Finset.range (k + 1),
              (∑ b : Bool, exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b) *
                (repeatUnit inner.padOneFlip m).run c (k - j) none := by
              gcongr
              simp only [runFrom_succ_inr, PMF.bind_apply,
                tsum_fintype (L := SummationFilter.unconditional _)]
              refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_left ?_ _
              rw [sum_exactHaltFrom_eq_runFrom, ← run_padOneFlip_eq_runFrom]
              exact le_trans (inner.padOneFlip.run_le_outputProb c k b)
                (padOneFlip_generates hinner b).le
    calc
      inner.padOneFlip.run c k none + _
          ≤ inner.padOneFlip.run c k none +
              (runFrom outer.step c' (m + 1) (.inr s) none +
                ∑ j ∈ Finset.range (k + 1),
                  (∑ b : Bool, exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b) *
                    (repeatUnit inner.padOneFlip m).run c (k - j) none) :=
            add_le_add le_rfl hbound
      _ = runFrom outer.step c' (m + 1) (.inr s) none +
            (repeatUnit inner.padOneFlip (m + 1)).run c k none := by
            rw [repeatUnit, run_bind_const_none_eq]
            have hinit : ∀ j b, ∑' x, inner.padOneFlip.init x *
                exactHaltFrom inner.padOneFlip.step c j x b =
                exactHaltFrom inner.padOneFlip.step c j (.inr (padStart inner)) b := by
              intro j b
              have hi : inner.padOneFlip.init = PMF.pure (.inr (padStart inner)) := rfl
              rw [hi]
              classical
              rw [tsum_eq_single (.inr (padStart inner))]
              · simp
              · intro x hx; simp [hx]
            simp_rw [hinit]
            ac_rfl

theorem run_compose_none_le (outer : CoinAlgorithm α) (inner : CoinAlgorithm Bool)
    {c c' : PMF Bool} (hinner : inner.Generates c c') (m k : ℕ) :
    (compose outer inner).run c k none ≤
      outer.run c' m none + (repeatUnit inner.padOneFlip m).run c k none := by
  rw [run_eq_bind (compose outer inner), run_eq_bind outer]
  have hinit : (compose outer inner).init =
      outer.init.map (Sum.map id fun s ↦ compSt s (padStart inner)) := rfl
  rw [hinit, PMF.bind_map]
  simp only [PMF.bind_apply]
  calc
    ∑' x, outer.init x * runFrom (compose outer inner).step c k
        (Sum.map id (fun s ↦ compSt s (padStart inner)) x) none
        ≤ ∑' x, outer.init x *
            (runFrom outer.step c' m x none + (repeatUnit inner.padOneFlip m).run c k none) := by
          refine tsum_le_tsum fun x ↦ mul_le_mul_right ?_ (outer.init x)
          cases x with
          | inl a => rw [Sum.map_inl, id_eq, runFrom_inl, runFrom_inl]; simp
          | inr s => exact runFrom_compose_none_le outer inner c c' hinner m k s
    _ = (∑' x, outer.init x * runFrom outer.step c' m x none) +
          (repeatUnit inner.padOneFlip m).run c k none := by
          simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, outer.init.tsum_coe, one_mul]

/-- Subroutine composition preserves exponential trial-count tails (uniformly in parameters
whenever `C₁, ρ₁, C₂, ρ₂` are uniform). -/
theorem compose_hasExpTail_constants {C₁ ρ₁ C₂ ρ₂ : ℝ}
    (hC₁ : 1 ≤ C₁) (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1)
    (hC₂ : 1 ≤ C₂) (hρ₂0 : 0 < ρ₂) (hρ₂1 : ρ₂ < 1) :
    ∃ C ≥ (1 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (outer : CoinAlgorithm α) (inner : CoinAlgorithm Bool) (c c' : PMF Bool),
        inner.Generates c c' → outer.HasExpTail c' C₁ ρ₁ → inner.HasExpTail c C₂ ρ₂ →
          (compose outer inner).HasExpTail c C ρ := by
  set r : ℝ := (1 + ρ₂⁻¹) / 2
  have hρ₂_inv_gt : 1 < ρ₂⁻¹ := (one_lt_inv₀ hρ₂0).mpr hρ₂1
  have hr_gt : 1 < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt
  have hrρ₂ : r * ρ₂ < 1 := by
    have : r * ρ₂ = (ρ₂ + 1) / 2 := by dsimp [r]; field_simp [hρ₂0.ne']
    rw [this]; linarith
  set M : ℝ := 1 + (r - 1) * (C₂ / ρ₂) / (1 - r * ρ₂)
  have hM_ge : 1 ≤ M := by
    dsimp [M]
    have h1 : 0 ≤ r - 1 := sub_nonneg.mpr hr_gt.le
    have h2 : 0 ≤ C₂ / ρ₂ := div_nonneg (by linarith) hρ₂0.le
    have h3 : 0 < 1 - r * ρ₂ := sub_pos.mpr hrρ₂
    have : 0 ≤ (r - 1) * (C₂ / ρ₂) / (1 - r * ρ₂) := by positivity
    linarith
  have htend : Tendsto (fun n : ℕ ↦ r ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr_gt
  obtain ⟨L0, hL0⟩ := (tendsto_atTop.mp htend (M + 1)).exists
  set L : ℕ := L0 + 1
  have hL_pos : 0 < L := Nat.succ_pos L0
  have hML : M ≤ r ^ L :=
    le_trans (by linarith : M ≤ r ^ L0) (pow_le_pow_right₀ hr_gt.le (Nat.le_succ L0))
  have hmax_lt : max ρ₁ r⁻¹ < 1 := max_lt hρ₁1 (inv_lt_one_of_one_lt₀ hr_gt)
  have hmax_pos : 0 < max ρ₁ r⁻¹ := lt_max_of_lt_left hρ₁0
  set a : ℝ := max ρ₁ r⁻¹
  set d : ℕ := 2 * L
  have hd_pos : (0 : ℝ) < d := by positivity
  set ρ : ℝ := 1 - (1 - a) / d
  have hρ_lt : ρ < 1 := by
    dsimp [ρ]
    have : 0 < (1 - a) / d := div_pos (sub_pos.mpr hmax_lt) hd_pos
    linarith
  have hρ_gt_a : a ≤ ρ := by
    dsimp [ρ]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ 2 * L by omega)
    have h1 : (1 - a) / d ≤ 1 - a := div_le_self (sub_nonneg.mpr hmax_lt.le) hd1
    linarith
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hmax_pos hρ_gt_a
  have ha_le_ρd : a ≤ ρ ^ d := by
    have hneg : -1 ≤ -((1 - a) / d) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ 2 * L by omega)
      have h1 : (1 - a) / d ≤ 1 := by
        calc (1 - a) / d ≤ 1 - a := div_le_self (sub_nonneg.mpr hmax_lt.le) hd1
          _ ≤ 1 := by linarith
      linarith
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -((1 - a) / d)) d
    have hsimp : 1 + (d : ℝ) * -((1 - a) / d) = a := by field_simp [hd_pos.ne']; ring
    rw [hsimp] at hbern
    simpa [ρ, sub_eq_add_neg] using hbern
  have hρ₁_le : ρ₁ ≤ ρ ^ d := le_trans (le_max_left _ _) ha_le_ρd
  have hrinv_le : r⁻¹ ≤ ρ ^ d := le_trans (le_max_right _ _) ha_le_ρd
  set C : ℝ := (C₁ + 1) / ρ ^ d
  have hC_ge : 1 ≤ C := by
    dsimp [C]
    have hρd_pos : 0 < ρ ^ d := pow_pos hρ_pos d
    have hρd_le : ρ ^ d ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt.le
    rw [one_le_div hρd_pos]
    linarith
  refine ⟨C, hC_ge, ρ, hρ_pos, hρ_lt, fun outer inner c c' hinner_gen houter hinner k ↦ ?_⟩
  have hP_tail : inner.padOneFlip.HasExpTail c (C₂ / ρ₂) ρ₂ :=
    padOneFlip_hasExpTail hC₂ hρ₂0 hρ₂1 hinner
  have hP_none : Tendsto (fun n ↦ inner.padOneFlip.run c n none) atTop (𝓝 0) :=
    tendsto_run_none_of_hasExpTail hρ₂0.le hρ₂1 hP_tail
  have hP_mgf : inner.padOneFlip.totalMgf c (ENNReal.ofReal r) ≤ ENNReal.ofReal M :=
    totalMgf_le_of_hasExpTail (div_nonneg (by linarith) hρ₂0.le) hρ₂0.le hr_gt.le hrρ₂ hP_tail
  set m : ℕ := k / d
  have hcomp := run_compose_none_le outer inner hinner_gen m k
  have hkd : k ≤ d * m + d := by
    have hdiv := Nat.div_add_mod k d
    have hmod : k % d < d := Nat.mod_lt k (by dsimp [d]; omega)
    dsimp only [m]
    omega
  have ht1 : outer.run c' m none ≤ ENNReal.ofReal ((C₁ / ρ ^ d) * ρ ^ k) := by
    refine le_trans (houter m) (ENNReal.ofReal_le_ofReal ?_)
    have h1 : ρ₁ ^ m ≤ ρ ^ (d * m) := by
      rw [pow_mul]; exact pow_le_pow_left₀ hρ₁0.le hρ₁_le m
    have h2 : ρ ^ (d * m) ≤ ρ ^ k / ρ ^ d := by
      have hpow := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hkd
      rw [pow_add] at hpow
      exact (le_div_iff₀ (pow_pos hρ_pos d)).mpr hpow
    calc C₁ * ρ₁ ^ m ≤ C₁ * (ρ ^ k / ρ ^ d) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h2) (by linarith)
      _ = (C₁ / ρ ^ d) * ρ ^ k := by ring
  have ht2 : (repeatUnit inner.padOneFlip m).run c k none ≤
      ENNReal.ofReal ((1 / ρ ^ d) * ρ ^ k) := by
    have hr_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr_gt.le
    have hmarkov := pow_mul_run_none_le_totalMgf hr_ge ENNReal.ofReal_ne_top
      (repeatUnit_tendsto_none hP_none m) k
    have hmgf_m : (repeatUnit inner.padOneFlip m).totalMgf c (ENNReal.ofReal r) ≤
        ENNReal.ofReal (M ^ m) := by
      calc (repeatUnit inner.padOneFlip m).totalMgf c (ENNReal.ofReal r)
          ≤ (inner.padOneFlip.totalMgf c (ENNReal.ofReal r)) ^ m :=
            totalMgf_repeatUnit_le inner.padOneFlip c (ENNReal.ofReal r) m
        _ ≤ (ENNReal.ofReal M) ^ m := pow_le_pow_left' hP_mgf m
        _ = ENNReal.ofReal (M ^ m) := (ENNReal.ofReal_pow (by linarith) m).symm
    have hprod := le_trans hmarkov hmgf_m
    have hrpow_pos : 0 < r ^ (k + 1) := pow_pos hr_pos (k + 1)
    have hdiv_enn : (repeatUnit inner.padOneFlip m).run c k none ≤
        ENNReal.ofReal (M ^ m / r ^ (k + 1)) := by
      have hne0 : (ENNReal.ofReal r) ^ (k + 1) ≠ 0 := by
        rw [← ENNReal.ofReal_pow hr_pos.le]; exact (ENNReal.ofReal_pos.mpr hrpow_pos).ne'
      have hnetop : (ENNReal.ofReal r) ^ (k + 1) ≠ ⊤ :=
        ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)] at hprod
      refine le_trans hprod ?_
      rw [← ENNReal.ofReal_pow hr_pos.le, ENNReal.ofReal_div_of_pos hrpow_pos]
    refine le_trans hdiv_enn (ENNReal.ofReal_le_ofReal ?_)
    have hMm : M ^ m ≤ r ^ (L * m) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hML m
    have hLm_le : L * m + m ≤ k + 1 := by
      have h1 : d * m ≤ k := Nat.mul_div_le k d
      have h2 : m ≤ L * m := Nat.le_mul_of_pos_left m hL_pos
      have h3 : d * m = L * m + L * m := by dsimp [d]; ring
      omega
    have hdiv_le : r ^ (L * m) / r ^ (k + 1) ≤ (r⁻¹) ^ m := by
      rw [div_le_iff₀ hrpow_pos, inv_pow, mul_comm (r ^ m)⁻¹, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos hr_pos m), ← pow_add]
      exact pow_le_pow_right₀ hr_gt.le hLm_le
    have hrinv_m : (r⁻¹) ^ m ≤ ρ ^ (d * m) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hrinv_le m
    have hρdm_le : ρ ^ (d * m) ≤ ρ ^ k / ρ ^ d := by
      have hpow := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hkd
      rw [pow_add] at hpow
      exact (le_div_iff₀ (pow_pos hρ_pos d)).mpr hpow
    calc M ^ m / r ^ (k + 1) ≤ r ^ (L * m) / r ^ (k + 1) :=
          div_le_div_of_nonneg_right hMm hrpow_pos.le
      _ ≤ (r⁻¹) ^ m := hdiv_le
      _ ≤ ρ ^ (d * m) := hrinv_m
      _ ≤ ρ ^ k / ρ ^ d := hρdm_le
      _ = (1 / ρ ^ d) * ρ ^ k := by ring
  calc
    (compose outer inner).run c k none
        ≤ outer.run c' m none + (repeatUnit inner.padOneFlip m).run c k none := hcomp
    _ ≤ ENNReal.ofReal ((C₁ / ρ ^ d) * ρ ^ k) + ENNReal.ofReal ((1 / ρ ^ d) * ρ ^ k) :=
          add_le_add ht1 ht2
    _ = ENNReal.ofReal (C * ρ ^ k) := by
          have h1 : 0 ≤ (C₁ / ρ ^ d) * ρ ^ k := by positivity
          have h2 : 0 ≤ (1 / ρ ^ d) * ρ ^ k := by positivity
          rw [← ENNReal.ofReal_add h1 h2]
          congr 1; dsimp [C]; ring

/-- Subroutine composition preserves exact output distributions. -/
theorem compose_generates {outer : CoinAlgorithm α} {inner : CoinAlgorithm Bool}
    {c c' : PMF Bool} {q : PMF α}
    (hnone : Tendsto (fun n ↦ (compose outer inner).run c n none) atTop (𝓝 0))
    (hinner : inner.Generates c c') (houter : outer.Generates c' q) :
    (compose outer inner).Generates c q := by
  refine generates_of_le_of_tendsto_none hnone fun a ↦ ?_
  rw [outputProb_eq_iSup, ← houter a]
  refine iSup_le fun k ↦ ?_
  have hle : (compose outer inner).run c k (some a) ≤ outer.run c' k (some a) := by
    rw [run_eq_bind (compose outer inner), run_eq_bind outer]
    have hinit : (compose outer inner).init =
        outer.init.map (Sum.map id fun s ↦ compSt s (padStart inner)) := rfl
    rw [hinit, PMF.bind_map]
    simp only [PMF.bind_apply]
    refine tsum_le_tsum fun x ↦ mul_le_mul_right ?_ (outer.init x)
    cases x with
    | inl _ => simp only [Function.comp_apply, Sum.map_inl, id_eq, runFrom_inl]; exact le_rfl
    | inr s => exact runFrom_compose_some_le outer inner c c' hinner k s a
  exact le_trans hle (outer.run_le_outputProb c' k a)

end CoinAlgorithm

end Papers.arxiv_2211_04981
