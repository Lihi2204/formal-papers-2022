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

public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Randomized Coin-Reading Algorithms (Bernoulli Factories)

This module defines an operational model `CoinAlgorithm` of randomized algorithms that adaptively
query independent flips of an unknown Bernoulli coin `c : PMF Bool` while freely using their own
independent discrete randomness. Every non-halting transition consumes exactly one flip of `c`,
so the `n`-step execution `CoinAlgorithm.run A c n : PMF (Option α)` yields the exact distribution
of outcomes within `n` coin flips (`none` signifying that strictly more than `n` trials are needed).

## Main definitions

* `Papers.arxiv_2211_04981.CoinAlgorithm`: state-machine model of a Bernoulli factory.
* `Papers.arxiv_2211_04981.CoinAlgorithm.run`, `.outputProb`, `.Generates`, `.expectedTrials`,
  `.HasExpTail`: exact semantics, expected trial count, and exponential tail bounds.
* Combinators: `ofPMF`, `constBool`, `singleFlip`, `map`, `not`, `padOneFlip`, `mix`, `bind`,
  `and`.

## Main results

* `expectedTrials_le_of_hasExpTail`: exponential tail `C * ρ ^ k` implies finite `O(1)` expected
  trials bounded by `C / (1 - ρ)`.
* `bind_generates` and `bind_hasExpTail`: sequential composition preserves distributions and
  exponential trial-count tails.
* `run_coin_abs_sub_le`: total-variation coupling bound showing that `k` flips of `Bern(p₁)` vs.
  `Bern(p₂)` separate any output probability by at most `k * |p₁ - p₂|`.
-/

public section

open scoped ENNReal unitInterval
open Filter Topology

namespace Papers.arxiv_2211_04981

/-- A randomized adaptive algorithm that queries independent flips of an unknown Boolean coin
while using its own independent discrete randomness.

Execution starts by sampling `init`: `.inl a` halts immediately with output `a` after `0` coin
flips, while `.inr s` commits to performing one coin flip from state `s` and transitioning via
`step s b`. Thus every `.inr` transition consumes exactly one coin trial. -/
structure CoinAlgorithm (α : Type) where
  /-- Internal state type of the algorithm. -/
  State : Type
  /-- Initial randomized step: either halt with `α` (0 coin flips) or enter a state. -/
  init : PMF (α ⊕ State)
  /-- Randomized transition after observing one coin flip `b : Bool` from state `s`. -/
  step : State → Bool → PMF (α ⊕ State)

namespace CoinAlgorithm

variable {α β γ : Type}

/-- Commuting a finite sum with an `ℝ≥0∞`-valued `tsum`. -/
theorem tsum_finset_sum_ennreal {ι κ : Type*} (s : Finset ι) (f : ι → κ → ℝ≥0∞) :
    ∑ i ∈ s, ∑' x : κ, f i x = ∑' x : κ, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← tsum_add]
    refine tsum_congr fun x ↦ ?_
    rw [Finset.sum_insert ha]

/-- Integrating a `ℝ≥0∞`-valued function against `p.bind f`. -/
theorem tsum_pmf_bind_mul {X Y : Type*} (p : PMF X) (f : X → PMF Y) (g : Y → ℝ≥0∞) :
    ∑' y, (p.bind f) y * g y = ∑' x, p x * ∑' y, f x y * g y := by
  simp only [PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun y ↦ mul_assoc _ _ _

/-- Integrating a `ℝ≥0∞`-valued function against `p.map f`. -/
theorem tsum_pmf_map_mul {X Y : Type*} (p : PMF X) (f : X → Y) (g : Y → ℝ≥0∞) :
    ∑' y, (p.map f) y * g y = ∑' x, p x * g (f x) := by
  classical
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x ↦ ?_
  rw [tsum_eq_single (f x)]
  · simp
  · intro y hy; simp [hy]

/-- Distribution of outcomes starting from configuration `x : α ⊕ S` with a budget of at most `n`
coin flips from `c : PMF Bool`. Returns `none` iff strictly more than `n` coin flips are needed. -/
noncomputable def runFrom {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool) :
    ℕ → α ⊕ S → PMF (Option α)
  | 0, .inl a => PMF.pure (some a)
  | 0, .inr _ => PMF.pure none
  | _ + 1, .inl a => PMF.pure (some a)
  | n + 1, .inr s => c.bind fun b ↦ (step s b).bind (runFrom step c n)

@[simp]
theorem runFrom_inl {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool)
    (n : ℕ) (a : α) :
    runFrom step c n (.inl a) = PMF.pure (some a) := by
  cases n <;> simp [runFrom]

@[simp]
theorem runFrom_zero_inr {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool) (s : S) :
    runFrom step c 0 (.inr s) = PMF.pure none := by
  rw [runFrom]

theorem runFrom_succ_inr {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool)
    (n : ℕ) (s : S) :
    runFrom step c (n + 1) (.inr s) = c.bind fun b ↦ (step s b).bind (runFrom step c n) := by
  rw [runFrom]

/-- Outcome distribution of `A` after at most `n` independent trials of `c : PMF Bool`. -/
noncomputable def run (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) : PMF (Option α) :=
  A.init.bind (runFrom A.step c n)

/-- Unfolding equation expressing `A.run c n` as `A.init.bind (runFrom A.step c n)`. -/
theorem run_eq_bind (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) :
    A.run c n = A.init.bind (runFrom A.step c n) := by
  rw [run]

/-- Probability that `A`, given independent trials of `c`, eventually halts and returns `a`. -/
noncomputable def outputProb (A : CoinAlgorithm α) (c : PMF Bool) (a : α) : ℝ≥0∞ :=
  ⨆ n : ℕ, A.run c n (some a)

/-- Characterization of `outputProb` as the monotone supremum of `n`-step output probabilities. -/
theorem outputProb_eq_iSup (A : CoinAlgorithm α) (c : PMF Bool) (a : α) :
    A.outputProb c a = ⨆ n : ℕ, A.run c n (some a) := by
  rw [outputProb]

/-- `A` generates the target distribution `q : PMF α` from independent trials of `c`. -/
@[expose] def Generates (A : CoinAlgorithm α) (c : PMF Bool) (q : PMF α) : Prop :=
  ∀ a, A.outputProb c a = q a

/-- Expected number of trials `∑' k, P(T > k)` of `c` performed by `A` before halting. -/
noncomputable def expectedTrials (A : CoinAlgorithm α) (c : PMF Bool) : ℝ≥0∞ :=
  ∑' k : ℕ, A.run c k none

/-- Exponential tail bound: the probability of performing more than `k` trials of `c` is at most
`C * ρ ^ k`. -/
@[expose] def HasExpTail (A : CoinAlgorithm α) (c : PMF Bool) (C ρ : ℝ) : Prop :=
  ∀ k : ℕ, A.run c k none ≤ ENNReal.ofReal (C * ρ ^ k)

/-! ### Basic monotonicity and convergence of `run` -/

theorem runFrom_le_runFrom_succ {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool) :
    ∀ (n : ℕ) (x : α ⊕ S) (a : α),
      runFrom step c n x (some a) ≤ runFrom step c (n + 1) x (some a)
  | 0, .inl _, _ => le_rfl
  | 0, .inr _, _ => by simp
  | _ + 1, .inl _, _ => le_rfl
  | n + 1, .inr s, a => by
    simp only [runFrom_succ_inr, PMF.bind_apply]
    refine tsum_le_tsum fun b ↦ mul_le_mul_right ?_ (c b)
    exact tsum_le_tsum fun y ↦ mul_le_mul_right (runFrom_le_runFrom_succ step c n y a) _

theorem runFrom_succ_none_le {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool) :
    ∀ (n : ℕ) (x : α ⊕ S),
      runFrom step c (n + 1) x none ≤ runFrom step c n x none
  | 0, .inl _ => le_rfl
  | 0, .inr _ => by simp [PMF.coe_le_one]
  | _ + 1, .inl _ => le_rfl
  | n + 1, .inr s => by
    simp only [runFrom_succ_inr, PMF.bind_apply]
    refine tsum_le_tsum fun b ↦ mul_le_mul_right ?_ (c b)
    exact tsum_le_tsum fun y ↦ mul_le_mul_right (runFrom_succ_none_le step c n y) _

theorem monotone_runFrom_some {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool)
    (x : α ⊕ S) (a : α) :
    Monotone fun n ↦ runFrom step c n x (some a) :=
  monotone_nat_of_le_succ (runFrom_le_runFrom_succ step c · x a)

theorem antitone_runFrom_none {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool)
    (x : α ⊕ S) :
    Antitone fun n ↦ runFrom step c n x none :=
  antitone_nat_of_succ_le (runFrom_succ_none_le step c · x)

theorem run_le_run_succ (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) (a : α) :
    A.run c n (some a) ≤ A.run c (n + 1) (some a) := by
  simp only [run, PMF.bind_apply]
  exact tsum_le_tsum fun x ↦ mul_le_mul_right (runFrom_le_runFrom_succ A.step c n x a) _

theorem monotone_run_some (A : CoinAlgorithm α) (c : PMF Bool) (a : α) :
    Monotone fun n ↦ A.run c n (some a) :=
  monotone_nat_of_le_succ (A.run_le_run_succ c · a)

theorem run_succ_none_le (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) :
    A.run c (n + 1) none ≤ A.run c n none := by
  simp only [run, PMF.bind_apply]
  exact tsum_le_tsum fun x ↦ mul_le_mul_right (runFrom_succ_none_le A.step c n x) _

theorem antitone_run_none (A : CoinAlgorithm α) (c : PMF Bool) :
    Antitone fun n ↦ A.run c n none :=
  antitone_nat_of_succ_le (A.run_succ_none_le c)

theorem run_le_outputProb (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) (a : α) :
    A.run c n (some a) ≤ A.outputProb c a :=
  le_iSup (fun k ↦ A.run c k (some a)) n

theorem tendsto_run_outputProb (A : CoinAlgorithm α) (c : PMF Bool) (a : α) :
    Tendsto (fun n ↦ A.run c n (some a)) atTop (𝓝 (A.outputProb c a)) :=
  tendsto_atTop_iSup (A.monotone_run_some c a)

theorem run_none_add_tsum_some (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) :
    A.run c n none + ∑' a : α, A.run c n (some a) = 1 := by
  have h := (A.run c n).tsum_coe
  rwa [Cslib.Probability.tsum_option_eq] at h

theorem tsum_outputProb_le_one (A : CoinAlgorithm α) (c : PMF Bool) :
    ∑' a : α, A.outputProb c a ≤ 1 := by
  change ∑' a : α, ⨆ n, A.run c n (some a) ≤ 1
  rw [ENNReal.tsum_iSup_of_monotone (fun a ↦ A.monotone_run_some c a)]
  refine iSup_le fun n ↦ ?_
  have h := A.run_none_add_tsum_some c n
  exact le_trans le_add_self h.le

theorem tsum_outputProb_eq_one_of_tendsto_none {A : CoinAlgorithm α} {c : PMF Bool}
    (hnone : Tendsto (fun n ↦ A.run c n none) atTop (𝓝 0)) :
    ∑' a : α, A.outputProb c a = 1 := by
  have hsum : Tendsto (fun n ↦ ∑' a : α, A.run c n (some a)) atTop
      (𝓝 (∑' a : α, A.outputProb c a)) := by
    change Tendsto (fun n ↦ ∑' a : α, A.run c n (some a)) atTop
      (𝓝 (∑' a : α, ⨆ n, A.run c n (some a)))
    rw [ENNReal.tsum_iSup_of_monotone (fun a ↦ A.monotone_run_some c a)]
    exact tendsto_atTop_iSup fun m n hmn ↦ tsum_le_tsum fun a ↦ A.monotone_run_some c a hmn
  have htot : Tendsto (fun n ↦ A.run c n none + ∑' a : α, A.run c n (some a)) atTop
      (𝓝 (0 + ∑' a : α, A.outputProb c a)) :=
    hnone.add hsum
  simp only [run_none_add_tsum_some, zero_add] at htot
  exact (tendsto_nhds_unique tendsto_const_nhds htot).symm

/-- If `A` halts a.s. and `A.outputProb c a ≤ q a` for every `a`, then `A` generates `q`. -/
theorem generates_of_le_of_tendsto_none {A : CoinAlgorithm α} {c : PMF Bool} {q : PMF α}
    (hnone : Tendsto (fun n ↦ A.run c n none) atTop (𝓝 0))
    (hle : ∀ a, A.outputProb c a ≤ q a) :
    A.Generates c q := by
  intro a
  by_contra hne
  have hlt : A.outputProb c a < q a := lt_of_le_of_ne (hle a) hne
  have hsum_lt : ∑' x : α, A.outputProb c x < ∑' x : α, q x := by
    classical
    have hsplit : ∀ f : α → ℝ≥0∞,
        ∑' x : α, f x = f a + ∑' x : ({a}ᶜ : Set α), f x.1 := by
      intro f
      have h1 := Summable.tsum_add_tsum_compl (s := ({a} : Set α)) (f := f)
        CompleteLattice.summable CompleteLattice.summable
      simpa using h1.symm
    rw [hsplit (A.outputProb c), hsplit q]
    have hrest_le : ∑' x : ({a}ᶜ : Set α), A.outputProb c x.1 ≤
        ∑' x : ({a}ᶜ : Set α), q x.1 :=
      tsum_le_tsum fun x ↦ hle x.1
    have hq_ne_top : (∑' x : α, q x) ≠ ⊤ := by rw [q.tsum_coe]; exact ENNReal.one_ne_top
    have hq_rest_ne_top : ∑' x : ({a}ᶜ : Set α), q x.1 ≠ ⊤ := by
      refine ne_top_of_le_ne_top hq_ne_top ?_
      rw [hsplit q]
      exact le_add_self
    have hA_rest_ne_top : ∑' x : ({a}ᶜ : Set α), A.outputProb c x.1 ≠ ⊤ :=
      ne_top_of_le_ne_top hq_rest_ne_top hrest_le
    exact ENNReal.add_lt_add_of_lt_of_le hA_rest_ne_top hlt hrest_le
  rw [tsum_outputProb_eq_one_of_tendsto_none hnone, q.tsum_coe] at hsum_lt
  exact lt_irrefl 1 hsum_lt

/-- Exponential tail implies `run c k none → 0`. -/
theorem tendsto_run_none_of_hasExpTail {A : CoinAlgorithm α} {c : PMF Bool} {C ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (htail : A.HasExpTail c C ρ) :
    Tendsto (fun n ↦ A.run c n none) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C
  have hof : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C * ρ ^ k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hof (fun _ ↦ bot_le) htail

/-- Exponential tail implies `expectedTrials ≤ C / (1 - ρ)`. -/
theorem expectedTrials_le_of_hasExpTail {A : CoinAlgorithm α} {c : PMF Bool} {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (htail : A.HasExpTail c C ρ) :
    A.expectedTrials c ≤ ENNReal.ofReal (C / (1 - ρ)) := by
  calc
    A.expectedTrials c = ∑' k : ℕ, A.run c k none := rfl
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * ρ ^ k) := tsum_le_tsum htail
    _ = ∑' k : ℕ, ENNReal.ofReal C * (ENNReal.ofReal ρ) ^ k := by
          refine tsum_congr fun k ↦ ?_
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow hρ0]
    _ = ENNReal.ofReal C * ∑' k : ℕ, (ENNReal.ofReal ρ) ^ k := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal C * (1 - ENNReal.ofReal ρ)⁻¹ := by rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (C / (1 - ρ)) := by
          have hsub : 0 < 1 - ρ := sub_pos.mpr hρ1
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hρ0,
            ← ENNReal.ofReal_inv_of_pos hsub, ← ENNReal.ofReal_mul hC, div_eq_mul_inv]

/-- Exponential tail for `Bool`-valued algorithms determines `outputProb` via `coin`. -/
theorem generates_coin_of_tendsto_true {A : CoinAlgorithm Bool} {c : PMF Bool} {q : I}
    (hnone : Tendsto (fun n ↦ A.run c n none) atTop (𝓝 0))
    (htrue : A.outputProb c true = ENNReal.ofReal q) :
    A.Generates c (Cslib.Probability.PMF.coin q) := by
  intro b
  have hsum := tsum_outputProb_eq_one_of_tendsto_none hnone
  rw [tsum_bool] at hsum
  cases b with
  | true =>
    rw [Cslib.Probability.PMF.coin_apply, ite_eq_left rfl, htrue]
  | false =>
    rw [Cslib.Probability.PMF.coin_apply, ite_eq_right Bool.false_ne_true]
    rw [htrue] at hsum
    have hq_ne_top : ENNReal.ofReal (q : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsub := ENNReal.eq_sub_of_add_eq hq_ne_top hsum
    rw [hsub, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 q.2.1]

/-- Monotonicity of `HasExpTail` in the constants `C` and `ρ`. -/
theorem hasExpTail_mono {A : CoinAlgorithm α} {c : PMF Bool} {C₁ C₂ ρ₁ ρ₂ : ℝ}
    (hC : C₁ ≤ C₂) (hρ0 : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hC₂ : 0 ≤ C₂)
    (htail : A.HasExpTail c C₁ ρ₁) :
    A.HasExpTail c C₂ ρ₂ := fun k ↦
  le_trans (htail k) (ENNReal.ofReal_le_ofReal (
    le_trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hρ0 k))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρ k) hC₂)))

/-! ### Basic combinators -/

/-- Zero-flip algorithm sampling directly from an own-randomness distribution `d : PMF α`. -/
@[expose] noncomputable def ofPMF (d : PMF α) : CoinAlgorithm α where
  State := Empty
  init := d.map Sum.inl
  step s := Empty.elim s

theorem run_ofPMF (d : PMF α) (c : PMF Bool) (n : ℕ) :
    (ofPMF d).run c n = d.map some := by
  ext o
  simp only [run, ofPMF, PMF.bind_map, PMF.map_apply]
  simp [PMF.bind_apply, runFrom_inl]

theorem ofPMF_generates (d : PMF α) (c : PMF Bool) : (ofPMF d).Generates c d := by
  classical
  intro a
  simp only [outputProb, run_ofPMF, PMF.map_apply, Option.some.injEq, ciSup_const]
  rw [tsum_eq_single a]
  · simp
  · intro a' ha'; simp [Ne.symm ha']

theorem ofPMF_hasExpTail (d : PMF α) (c : PMF Bool) {C ρ : ℝ} :
    (ofPMF d).HasExpTail c C ρ := by
  intro k
  simp [run_ofPMF, PMF.map_apply]

/-- Zero-flip algorithm returning a constant Bernoulli coin `PMF.coin q`. -/
@[expose] noncomputable def constBool (q : I) : CoinAlgorithm Bool :=
  ofPMF (Cslib.Probability.PMF.coin q)

theorem constBool_generates (q : I) (c : PMF Bool) :
    (constBool q).Generates c (Cslib.Probability.PMF.coin q) :=
  ofPMF_generates (Cslib.Probability.PMF.coin q) c

theorem constBool_hasExpTail (q : I) (c : PMF Bool) {C ρ : ℝ} :
    (constBool q).HasExpTail c C ρ :=
  ofPMF_hasExpTail (Cslib.Probability.PMF.coin q) c

/-- One-flip algorithm returning a single trial of the unknown coin `c`. -/
noncomputable def singleFlip : CoinAlgorithm Bool where
  State := Unit
  init := PMF.pure (.inr ())
  step _ b := PMF.pure (.inl b)

theorem run_singleFlip_zero (c : PMF Bool) :
    singleFlip.run c 0 = PMF.pure none := by
  simp [run, singleFlip]

theorem run_singleFlip_succ (c : PMF Bool) (n : ℕ) :
    singleFlip.run c (n + 1) = c.map some := by
  ext o
  simp only [run, singleFlip, PMF.pure_bind, runFrom_succ_inr, PMF.bind_apply, PMF.map_apply,
    tsum_bool]
  cases o <;> simp

theorem singleFlip_generates (c : PMF Bool) : singleFlip.Generates c c := by
  intro b
  rw [outputProb]
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    cases n with
    | zero => simp [run_singleFlip_zero]
    | succ n =>
      rw [run_singleFlip_succ, PMF.map_apply]
      rw [tsum_eq_single b]
      · simp
      · intro b' hb'; simp [Ne.symm hb']
  · refine le_trans ?_ (le_iSup (fun n ↦ singleFlip.run c n (some b)) 1)
    rw [run_singleFlip_succ, PMF.map_apply]
    rw [tsum_eq_single b]
    · simp
    · intro b' hb'; simp [Ne.symm hb']

theorem singleFlip_hasExpTail (c : PMF Bool) (ρ : ℝ) :
    singleFlip.HasExpTail c 1 ρ := by
  intro k
  cases k with
  | zero => simp [run_singleFlip_zero]
  | succ k => simp [run_singleFlip_succ, PMF.map_apply]

/-- Post-compose the output of `A` with a deterministic function `f : α → β`. -/
@[expose] noncomputable def map (f : α → β) (A : CoinAlgorithm α) : CoinAlgorithm β where
  State := A.State
  init := A.init.map (Sum.map f id)
  step s b := (A.step s b).map (Sum.map f id)

theorem runFrom_map (f : α → β) {S : Type*} (step : S → Bool → PMF (α ⊕ S)) (c : PMF Bool) :
    ∀ (n : ℕ) (x : α ⊕ S),
      runFrom (fun s b ↦ (step s b).map (Sum.map f id)) c n (Sum.map f id x) =
        (runFrom step c n x).map (Option.map f)
  | 0, .inl _ => by simp
  | 0, .inr _ => by simp
  | _ + 1, .inl _ => by simp
  | n + 1, .inr s => by
    simp only [Sum.map_inr, id_eq, runFrom_succ_inr, PMF.bind_map, PMF.map_bind]
    refine congrArg c.bind (funext fun b ↦ congrArg (step s b).bind (funext fun y ↦ ?_))
    exact runFrom_map f step c n y

theorem run_map (f : α → β) (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) :
    (A.map f).run c n = (A.run c n).map (Option.map f) := by
  simp only [run, map, PMF.bind_map, PMF.map_bind]
  exact congrArg A.init.bind (funext fun x ↦ runFrom_map f A.step c n x)

theorem run_map_none (f : α → β) (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) :
    (A.map f).run c n none = A.run c n none := by
  rw [run_map, PMF.map_apply]
  refine (tsum_eq_single (none : Option α) ?_).trans (by simp)
  intro o ho
  cases o with
  | none => exact absurd rfl ho
  | some _ => simp

theorem map_hasExpTail (f : α → β) {A : CoinAlgorithm α} {c : PMF Bool} {C ρ : ℝ}
    (htail : A.HasExpTail c C ρ) :
    (A.map f).HasExpTail c C ρ := fun k ↦ by
  rw [run_map_none]; exact htail k

theorem map_generates (f : α → β) {A : CoinAlgorithm α} {c : PMF Bool} {q : PMF α}
    (hgen : A.Generates c q) :
    (A.map f).Generates c (q.map f) := by
  classical
  intro b
  rw [outputProb, PMF.map_apply]
  have h1 : ∀ n, (A.map f).run c n (some b) =
      ∑' a : α, if b = f a then A.run c n (some a) else 0 := by
    intro n
    rw [run_map, PMF.map_apply, Cslib.Probability.tsum_option_eq]
    simp
  simp_rw [h1]
  rw [← ENNReal.tsum_iSup_of_monotone]
  · refine tsum_congr fun a ↦ ?_
    by_cases hbf : b = f a
    · simp only [hbf, ↓reduceIte]; exact hgen a
    · simp [hbf]
  · intro a m n hmn
    by_cases hbf : b = f a
    · simp only [hbf, ↓reduceIte]; exact A.monotone_run_some c a hmn
    · simp [hbf]

/-- Negate the Boolean output of `A`. -/
noncomputable def not (A : CoinAlgorithm Bool) : CoinAlgorithm Bool :=
  A.map Bool.not

theorem not_hasExpTail {A : CoinAlgorithm Bool} {c : PMF Bool} {C ρ : ℝ}
    (htail : A.HasExpTail c C ρ) :
    A.not.HasExpTail c C ρ :=
  map_hasExpTail Bool.not htail

theorem not_generates {A : CoinAlgorithm Bool} {c : PMF Bool} {q : I}
    (hgen : A.Generates c (Cslib.Probability.PMF.coin q)) :
    A.not.Generates c (Cslib.Probability.PMF.coin (unitInterval.symm q)) := by
  have hmap := map_generates Bool.not hgen
  have hcoin : (Cslib.Probability.PMF.coin q).map Bool.not =
      Cslib.Probability.PMF.coin (unitInterval.symm q) := by
    ext b
    cases b <;> simp [PMF.map_apply, Cslib.Probability.PMF.coin_apply, unitInterval.symm]
  rwa [hcoin] at hmap

/-- Pad `A` with one unused coin flip so every execution consumes at least one flip. -/
@[expose] noncomputable def padOneFlip (A : CoinAlgorithm α) : CoinAlgorithm α where
  State := Unit ⊕ A.State
  init := PMF.pure (.inr (.inl ()))
  step
    | .inl (), _ => A.init.map (Sum.map id Sum.inr)
    | .inr s, b => (A.step s b).map (Sum.map id Sum.inr)

private theorem runFrom_padOneFlip_inr (A : CoinAlgorithm α) (c : PMF Bool) :
    ∀ (n : ℕ) (x : α ⊕ A.State),
      runFrom A.padOneFlip.step c n (Sum.map id Sum.inr x) = runFrom A.step c n x
  | 0, .inl _ => rfl
  | 0, .inr _ => rfl
  | _ + 1, .inl _ => rfl
  | n + 1, .inr s => by
    simp only [Sum.map_inr, runFrom_succ_inr, padOneFlip, PMF.bind_map]
    exact congrArg c.bind (funext fun b ↦ congrArg (A.step s b).bind
      (funext fun y ↦ runFrom_padOneFlip_inr A c n y))

theorem run_padOneFlip_zero (A : CoinAlgorithm α) (c : PMF Bool) :
    A.padOneFlip.run c 0 = PMF.pure none := by
  simp [run, padOneFlip]

theorem run_padOneFlip_succ (A : CoinAlgorithm α) (c : PMF Bool) (n : ℕ) :
    A.padOneFlip.run c (n + 1) = A.run c n := by
  simp only [run, padOneFlip, PMF.pure_bind, runFrom_succ_inr, PMF.bind_map]
  rw [PMF.bind_const]
  exact congrArg A.init.bind (funext fun x ↦ runFrom_padOneFlip_inr A c n x)

theorem padOneFlip_generates {A : CoinAlgorithm α} {c : PMF Bool} {q : PMF α}
    (hgen : A.Generates c q) :
    A.padOneFlip.Generates c q := by
  intro a
  rw [outputProb, ← hgen a, outputProb]
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    cases n with
    | zero => simp [run_padOneFlip_zero]
    | succ n => rw [run_padOneFlip_succ]; exact le_iSup (fun k ↦ A.run c k (some a)) n
  · refine iSup_le fun n ↦ ?_
    refine le_trans ?_ (le_iSup (fun k ↦ A.padOneFlip.run c k (some a)) (n + 1))
    rw [run_padOneFlip_succ]

theorem padOneFlip_hasExpTail {A : CoinAlgorithm α} {c : PMF Bool} {C ρ : ℝ}
    (hC : 1 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (htail : A.HasExpTail c C ρ) :
    A.padOneFlip.HasExpTail c (C / ρ) ρ := by
  intro k
  cases k with
  | zero =>
    rw [run_padOneFlip_zero, PMF.pure_apply_self, pow_zero, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hρ0).mpr (le_trans hρ1.le hC))
  | succ k =>
    rw [run_padOneFlip_succ, show C / ρ * ρ ^ (k + 1) = C * ρ ^ k by
      rw [pow_succ']; field_simp [hρ0.ne']]
    exact htail k

/-- Discrete mixture: choose index `i : ι` with distribution `w : PMF ι` (using own randomness,
0 coin flips) and run `A i`. -/
noncomputable def mix {ι : Type} (w : PMF ι) (A : ι → CoinAlgorithm α) : CoinAlgorithm α where
  State := Σ i : ι, (A i).State
  init := w.bind fun i ↦ (A i).init.map (Sum.map id fun s ↦ ⟨i, s⟩)
  step
    | ⟨i, s⟩, b => ((A i).step s b).map (Sum.map id fun s' ↦ ⟨i, s'⟩)

private theorem runFrom_mix {ι : Type} (w : PMF ι) (A : ι → CoinAlgorithm α) (c : PMF Bool)
    (i : ι) :
    ∀ (n : ℕ) (x : α ⊕ (A i).State),
      runFrom (mix w A).step c n (Sum.map id (fun s ↦ (⟨i, s⟩ : Σ j, (A j).State)) x) =
        runFrom (A i).step c n x
  | 0, .inl _ => rfl
  | 0, .inr _ => rfl
  | _ + 1, .inl _ => rfl
  | n + 1, .inr s => by
    simp only [Sum.map_inr, runFrom_succ_inr, mix, PMF.bind_map]
    exact congrArg c.bind (funext fun b ↦ congrArg ((A i).step s b).bind
      (funext fun y ↦ runFrom_mix w A c i n y))

theorem run_mix {ι : Type} (w : PMF ι) (A : ι → CoinAlgorithm α) (c : PMF Bool) (n : ℕ) :
    (mix w A).run c n = w.bind fun i ↦ (A i).run c n := by
  simp only [run, mix, PMF.bind_bind]
  refine congrArg w.bind (funext fun i ↦ ?_)
  rw [PMF.bind_map]
  exact congrArg (A i).init.bind (funext fun x ↦ runFrom_mix w A c i n x)

theorem outputProb_mix {ι : Type} (w : PMF ι) (A : ι → CoinAlgorithm α) (c : PMF Bool) (a : α) :
    (mix w A).outputProb c a = ∑' i : ι, w i * (A i).outputProb c a := by
  simp only [outputProb, run_mix, PMF.bind_apply]
  rw [← ENNReal.tsum_iSup_of_monotone]
  · refine tsum_congr fun i ↦ ?_
    rw [ENNReal.mul_iSup]
  · intro i m n hmn
    exact mul_le_mul_right ((A i).monotone_run_some c a hmn) (w i)

/-! ### Sequential composition (`bind`) and conjunction (`and`) -/

/-- Run `A` until it halts with some `a : α`, then run `B a` on fresh coin flips. -/
@[expose] noncomputable def bind (A : CoinAlgorithm α) (B : α → CoinAlgorithm β) :
    CoinAlgorithm β where
  State := A.State ⊕ (Σ a : α, (B a).State)
  init := A.init.bind fun
    | .inl a => (B a).init.map (Sum.map id fun t ↦ .inr ⟨a, t⟩)
    | .inr s => PMF.pure (.inr (.inl s))
  step
    | .inl s, b => (A.step s b).bind fun
        | .inl a => (B a).init.map (Sum.map id fun t ↦ .inr ⟨a, t⟩)
        | .inr s' => PMF.pure (.inr (.inl s'))
    | .inr ⟨a, t⟩, b => ((B a).step t b).map (Sum.map id fun t' ↦ .inr ⟨a, t'⟩)

private noncomputable def bindInl {A : CoinAlgorithm α} {B : α → CoinAlgorithm β} (s : A.State) :
    (A.bind B).State := Sum.inl s

private noncomputable def bindInr {A : CoinAlgorithm α} {B : α → CoinAlgorithm β}
    (a : α) (t : (B a).State) : (A.bind B).State := Sum.inr ⟨a, t⟩

private theorem runFrom_bind_inr (A : CoinAlgorithm α) (B : α → CoinAlgorithm β) (c : PMF Bool)
    (a : α) :
    ∀ (n : ℕ) (x : β ⊕ (B a).State),
      runFrom (A.bind B).step c n (Sum.map id (bindInr a) x) =
        runFrom (B a).step c n x
  | 0, .inl _ => rfl
  | 0, .inr _ => rfl
  | _ + 1, .inl _ => rfl
  | n + 1, .inr t => by
    rw [Sum.map_inr, runFrom_succ_inr, runFrom_succ_inr]
    have hstep : ∀ b : Bool, (A.bind B).step (bindInr a t) b =
        ((B a).step t b).map (Sum.map id (bindInr a)) := fun _ ↦ rfl
    simp_rw [hstep, PMF.bind_map]
    exact congrArg c.bind (funext fun b ↦ congrArg ((B a).step t b).bind
      (funext fun y ↦ runFrom_bind_inr A B c a n y))

private theorem runFrom_bind_le (A : CoinAlgorithm α) (B : α → CoinAlgorithm β) (c : PMF Bool) :
    ∀ (n : ℕ) (x : α ⊕ A.State) (z : β),
      (match x with
        | .inl a => (B a).run c n
        | .inr s => runFrom (A.bind B).step c n (.inr (bindInl s))) (some z) ≤
        ∑' a : α, runFrom A.step c n x (some a) * (B a).outputProb c z
  | 0, .inl a, z => by
    classical
    simp only [runFrom_inl, PMF.pure_apply, Option.some.injEq]
    rw [tsum_eq_single a]
    · simp [(B a).run_le_outputProb c 0 z]
    · intro a' ha'; simp [ha']
  | 0, .inr s, z => by
    dsimp only
    rw [runFrom_zero_inr]
    simp
  | n + 1, .inl a, z => by
    classical
    simp only [runFrom_inl, PMF.pure_apply, Option.some.injEq]
    rw [tsum_eq_single a]
    · simp [(B a).run_le_outputProb c (n + 1) z]
    · intro a' ha'; simp [ha']
  | n + 1, .inr s, z => by
    dsimp only
    rw [runFrom_succ_inr, runFrom_succ_inr]
    have hstep_eq : ∀ b : Bool,
        (A.bind B).step (bindInl s) b =
          (A.step s b).bind fun y ↦ match y with
            | .inl a => (B a).init.map (Sum.map id (bindInr a))
            | .inr s' => PMF.pure (.inr (bindInl s')) := fun _ ↦ rfl
    simp_rw [hstep_eq]
    have hsw : ∀ b : Bool,
        ((A.step s b).bind fun y ↦ match y with
            | .inl a => (B a).init.map (Sum.map id (bindInr a))
            | .inr s' => PMF.pure (.inr (bindInl s'))).bind
            (runFrom (A.bind B).step c n) =
        (A.step s b).bind fun y ↦ match y with
          | .inl a => (B a).run c n
          | .inr s' => runFrom (A.bind B).step c n (.inr (bindInl s')) := by
      intro b
      rw [PMF.bind_bind]
      refine congrArg (A.step s b).bind (funext fun y ↦ ?_)
      cases y with
      | inl a =>
        simp only [run, PMF.bind_map]
        exact congrArg (B a).init.bind (funext fun t ↦ runFrom_bind_inr A B c a n t)
      | inr s' => rw [PMF.pure_bind]
    simp_rw [hsw, PMF.bind_apply]
    calc
      ∑' b : Bool, c b * ∑' y, A.step s b y *
          (match y with
          | .inl a => (B a).run c n
          | .inr s' => runFrom (A.bind B).step c n (.inr (bindInl s'))) (some z)
          ≤ ∑' b : Bool, c b * ∑' y, A.step s b y *
              ∑' a : α, runFrom A.step c n y (some a) * (B a).outputProb c z := by
            refine tsum_le_tsum fun b ↦ mul_le_mul_right ?_ (c b)
            exact tsum_le_tsum fun y ↦ mul_le_mul_right (runFrom_bind_le A B c n y z) _
      _ = ∑' a : α, (∑' b : Bool, c b * ∑' y, A.step s b y *
            runFrom A.step c n y (some a)) * (B a).outputProb c z := by
            simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
            trans (∑' b : Bool, ∑' a : α, ∑' y, c b * (A.step s b y *
              (runFrom A.step c n y (some a) * (B a).outputProb c z)))
            · refine tsum_congr fun b ↦ ?_
              rw [tsum_comm]
            · rw [tsum_comm]
              refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun y ↦ ?_
              ring

private theorem runFrom_bind_none_le (A : CoinAlgorithm α) (B : α → CoinAlgorithm β)
    (c : PMF Bool) :
    ∀ (m k : ℕ) (x : α ⊕ A.State),
      (match x with
        | .inl a => (B a).run c (m + k)
        | .inr s => runFrom (A.bind B).step c (m + k) (.inr (bindInl s))) none ≤
        runFrom A.step c m x none +
          ∑' a : α, runFrom A.step c m x (some a) * (B a).run c k none
  | 0, k, .inl a => by
    classical
    simp only [zero_add, runFrom_inl, PMF.pure_apply, Option.some.injEq]
    rw [tsum_eq_single a]
    · simp
    · intro a' ha'; simp [ha']
  | 0, _, .inr _ => by simp [PMF.coe_le_one]
  | m + 1, k, .inl a => by
    classical
    simp only [runFrom_inl, PMF.pure_apply, Option.some.injEq]
    rw [tsum_eq_single a]
    · simp [(B a).antitone_run_none c (Nat.le_add_left k (m + 1))]
    · intro a' ha'; simp [ha']
  | m + 1, k, .inr s => by
    dsimp only
    have hmk : m + 1 + k = (m + k) + 1 := by omega
    rw [hmk, runFrom_succ_inr, runFrom_succ_inr]
    have hstep_eq : ∀ b : Bool,
        (A.bind B).step (bindInl s) b =
          (A.step s b).bind fun y ↦ match y with
            | .inl a => (B a).init.map (Sum.map id (bindInr a))
            | .inr s' => PMF.pure (.inr (bindInl s')) := fun _ ↦ rfl
    simp_rw [hstep_eq]
    have hsw : ∀ b : Bool,
        ((A.step s b).bind fun y ↦ match y with
            | .inl a => (B a).init.map (Sum.map id (bindInr a))
            | .inr s' => PMF.pure (.inr (bindInl s'))).bind
            (runFrom (A.bind B).step c (m + k)) =
        (A.step s b).bind fun y ↦ match y with
          | .inl a => (B a).run c (m + k)
          | .inr s' => runFrom (A.bind B).step c (m + k) (.inr (bindInl s')) := by
      intro b
      rw [PMF.bind_bind]
      refine congrArg (A.step s b).bind (funext fun y ↦ ?_)
      cases y with
      | inl a =>
        simp only [run, PMF.bind_map]
        exact congrArg (B a).init.bind (funext fun t ↦ runFrom_bind_inr A B c a (m + k) t)
      | inr s' => rw [PMF.pure_bind]
    simp_rw [hsw, PMF.bind_apply]
    calc
      ∑' b : Bool, c b * ∑' y, A.step s b y *
          (match y with
          | .inl a => (B a).run c (m + k)
          | .inr s' => runFrom (A.bind B).step c (m + k) (.inr (bindInl s'))) none
          ≤ ∑' b : Bool, c b * ∑' y, A.step s b y *
              (runFrom A.step c m y none +
                ∑' a : α, runFrom A.step c m y (some a) * (B a).run c k none) := by
            refine tsum_le_tsum fun b ↦ mul_le_mul_right ?_ (c b)
            exact tsum_le_tsum fun y ↦ mul_le_mul_right (runFrom_bind_none_le A B c m k y) _
      _ = (∑' b : Bool, c b * ∑' y, A.step s b y * runFrom A.step c m y none) +
            ∑' a : α, (∑' b : Bool, c b * ∑' y, A.step s b y *
              runFrom A.step c m y (some a)) * (B a).run c k none := by
            simp_rw [mul_add, tsum_add, mul_add, tsum_add]
            congr 1
            simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
            trans (∑' b : Bool, ∑' a : α, ∑' y, c b * (A.step s b y *
              (runFrom A.step c m y (some a) * (B a).run c k none)))
            · refine tsum_congr fun b ↦ ?_
              rw [tsum_comm]
            · rw [tsum_comm]
              refine tsum_congr fun a ↦ tsum_congr fun b ↦ tsum_congr fun y ↦ ?_
              ring

theorem run_bind_none_le (A : CoinAlgorithm α) (B : α → CoinAlgorithm β) (c : PMF Bool)
    (m k : ℕ) :
    (A.bind B).run c (m + k) none ≤
      A.run c m none + ∑' a : α, A.run c m (some a) * (B a).run c k none := by
  have hrun : (A.bind B).run c (m + k) = A.init.bind fun x ↦
      match x with
      | .inl a => (B a).run c (m + k)
      | .inr s => runFrom (A.bind B).step c (m + k) (.inr (bindInl s)) := by
    change (A.init.bind fun x ↦ match x with
        | .inl a => (B a).init.map (Sum.map id (bindInr a))
        | .inr s => PMF.pure (.inr (bindInl s))).bind
        (runFrom (A.bind B).step c (m + k)) = _
    rw [PMF.bind_bind]
    refine congrArg A.init.bind (funext fun x ↦ ?_)
    cases x with
    | inl a =>
      simp only [run, PMF.bind_map]
      exact congrArg (B a).init.bind (funext fun t ↦ runFrom_bind_inr A B c a (m + k) t)
    | inr s => rw [PMF.pure_bind]
  rw [hrun]
  simp only [run, PMF.bind_apply]
  calc
    ∑' x, A.init x * (match x with
        | .inl a => (B a).run c (m + k)
        | .inr s => runFrom (A.bind B).step c (m + k) (.inr (bindInl s))) none
        ≤ ∑' x, A.init x * (runFrom A.step c m x none +
            ∑' a : α, runFrom A.step c m x (some a) * (B a).run c k none) :=
          tsum_le_tsum fun x ↦ mul_le_mul_right (runFrom_bind_none_le A B c m k x) _
    _ = (∑' x, A.init x * runFrom A.step c m x none) +
          ∑' a : α, (∑' x, A.init x * runFrom A.step c m x (some a)) * (B a).run c k none := by
          simp_rw [mul_add, tsum_add]
          congr 1
          simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          refine tsum_congr fun a ↦ tsum_congr fun x ↦ ?_; ring

theorem run_bind_some_le (A : CoinAlgorithm α) (B : α → CoinAlgorithm β) (c : PMF Bool)
    (n : ℕ) (z : β) :
    (A.bind B).run c n (some z) ≤ ∑' a : α, A.outputProb c a * (B a).outputProb c z := by
  have hrun : (A.bind B).run c n = A.init.bind fun x ↦
      match x with
      | .inl a => (B a).run c n
      | .inr s => runFrom (A.bind B).step c n (.inr (bindInl s)) := by
    change (A.init.bind fun x ↦ match x with
        | .inl a => (B a).init.map (Sum.map id (bindInr a))
        | .inr s => PMF.pure (.inr (bindInl s))).bind
        (runFrom (A.bind B).step c n) = _
    rw [PMF.bind_bind]
    refine congrArg A.init.bind (funext fun x ↦ ?_)
    cases x with
    | inl a =>
      simp only [run, PMF.bind_map]
      exact congrArg (B a).init.bind (funext fun t ↦ runFrom_bind_inr A B c a n t)
    | inr s => rw [PMF.pure_bind]
  rw [hrun]
  simp only [PMF.bind_apply]
  calc
    ∑' x, A.init x * (match x with
        | .inl a => (B a).run c n
        | .inr s => runFrom (A.bind B).step c n (.inr (bindInl s))) (some z)
        ≤ ∑' x, A.init x * ∑' a : α, runFrom A.step c n x (some a) * (B a).outputProb c z :=
          tsum_le_tsum fun x ↦ mul_le_mul_right (runFrom_bind_le A B c n x z) _
    _ = ∑' a : α, A.run c n (some a) * (B a).outputProb c z := by
          simp_rw [← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun a ↦ ?_
          simp only [run, PMF.bind_apply, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun x ↦ ?_; ring
    _ ≤ ∑' a : α, A.outputProb c a * (B a).outputProb c z :=
          tsum_le_tsum fun a ↦ mul_le_mul_left (A.run_le_outputProb c n a) _

theorem bind_hasExpTail {A : CoinAlgorithm α} {B : α → CoinAlgorithm β} {c : PMF Bool}
    {C₁ C₂ ρ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hA : A.HasExpTail c C₁ ρ) (hB : ∀ a, (B a).HasExpTail c C₂ ρ) :
    (A.bind B).HasExpTail c ((C₁ + C₂) / Real.sqrt ρ) (Real.sqrt ρ) := by
  intro k
  have hsq_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have hle : k / 2 + k / 2 ≤ k := by omega
  have h1 := (A.bind B).antitone_run_none c hle
  have h2 := run_bind_none_le A B c (k / 2) (k / 2)
  have hsum_le : ∑' a : α, A.run c (k / 2) (some a) * (B a).run c (k / 2) none ≤
      ENNReal.ofReal (C₂ * ρ ^ (k / 2)) := by
    calc
      ∑' a : α, A.run c (k / 2) (some a) * (B a).run c (k / 2) none
          ≤ ∑' a : α, A.run c (k / 2) (some a) * ENNReal.ofReal (C₂ * ρ ^ (k / 2)) :=
            tsum_le_tsum fun a ↦ mul_le_mul_right (hB a (k / 2)) _
      _ = (∑' a : α, A.run c (k / 2) (some a)) * ENNReal.ofReal (C₂ * ρ ^ (k / 2)) :=
            ENNReal.tsum_mul_right
      _ ≤ 1 * ENNReal.ofReal (C₂ * ρ ^ (k / 2)) := by
            gcongr
            exact le_trans le_add_self (A.run_none_add_tsum_some c (k / 2)).le
      _ = ENNReal.ofReal (C₂ * ρ ^ (k / 2)) := one_mul _
  calc
    (A.bind B).run c k none ≤ A.run c (k / 2) none +
        ∑' a : α, A.run c (k / 2) (some a) * (B a).run c (k / 2) none := le_trans h1 h2
    _ ≤ ENNReal.ofReal (C₁ * ρ ^ (k / 2)) + ENNReal.ofReal (C₂ * ρ ^ (k / 2)) :=
          add_le_add (hA (k / 2)) hsum_le
    _ = ENNReal.ofReal ((C₁ + C₂) * ρ ^ (k / 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
    _ ≤ ENNReal.ofReal ((C₁ + C₂) / Real.sqrt ρ * (Real.sqrt ρ) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : ρ ^ (k / 2) = (Real.sqrt ρ) ^ (2 * (k / 2)) := by
            rw [pow_mul, Real.sq_sqrt hρ0.le]
          have hpow_le : (Real.sqrt ρ) ^ (2 * (k / 2)) ≤
              (Real.sqrt ρ) ^ k / Real.sqrt ρ := by
            have hle' : k ≤ 2 * (k / 2) + 1 := by omega
            have hsq_le : Real.sqrt ρ ≤ 1 := by rw [Real.sqrt_le_one]; exact hρ1.le
            have h1' : (Real.sqrt ρ) ^ (2 * (k / 2) + 1) ≤ (Real.sqrt ρ) ^ k :=
              pow_le_pow_of_le_one hsq_pos.le hsq_le hle'
            rw [pow_succ] at h1'
            exact (le_div_iff₀ hsq_pos).mpr h1'
          rw [hpow, div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hpow_le (add_nonneg hC₁ hC₂)

theorem bind_generates {A : CoinAlgorithm α} {B : α → CoinAlgorithm β} {c : PMF Bool}
    {qA : PMF α} {qB : α → PMF β}
    (hnone : Tendsto (fun n ↦ (A.bind B).run c n none) atTop (𝓝 0))
    (hA : A.Generates c qA) (hB : ∀ a, (B a).Generates c (qB a)) :
    (A.bind B).Generates c (qA.bind qB) := by
  refine generates_of_le_of_tendsto_none hnone fun z ↦ ?_
  rw [outputProb, PMF.bind_apply]
  refine iSup_le fun n ↦ ?_
  calc
    (A.bind B).run c n (some z)
        ≤ ∑' a : α, A.outputProb c a * (B a).outputProb c z := run_bind_some_le A B c n z
    _ = ∑' a : α, qA a * qB a z := tsum_congr fun a ↦ by rw [hA a, hB a z]

/-- Conjunction of two Boolean coin algorithms (independent sequential runs). -/
noncomputable def and (A B : CoinAlgorithm Bool) : CoinAlgorithm Bool :=
  A.bind fun b₁ ↦ if b₁ then B else ofPMF (PMF.pure false)

theorem and_hasExpTail {A B : CoinAlgorithm Bool} {c : PMF Bool} {C₁ C₂ ρ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hA : A.HasExpTail c C₁ ρ) (hB : B.HasExpTail c C₂ ρ) :
    (A.and B).HasExpTail c ((C₁ + C₂) / Real.sqrt ρ) (Real.sqrt ρ) :=
  bind_hasExpTail hC₁ hC₂ hρ0 hρ1 hA fun b ↦ by
    cases b
    · exact ofPMF_hasExpTail (PMF.pure false) c
    · exact hB

theorem and_generates {A B : CoinAlgorithm Bool} {c : PMF Bool} {q₁ q₂ : I}
    (hnone : Tendsto (fun n ↦ (A.and B).run c n none) atTop (𝓝 0))
    (hA : A.Generates c (Cslib.Probability.PMF.coin q₁))
    (hB : B.Generates c (Cslib.Probability.PMF.coin q₂)) :
    (A.and B).Generates c (Cslib.Probability.PMF.coin
      ⟨(q₁ : ℝ) * q₂, mul_nonneg q₁.2.1 q₂.2.1,
        le_trans (mul_le_of_le_one_left q₂.2.1 q₁.2.2) q₂.2.2⟩) := by
  have h1 := bind_generates hnone hA (qB := fun b₁ ↦ if b₁ then
      Cslib.Probability.PMF.coin q₂ else PMF.pure false) (fun b₁ ↦ by
    cases b₁
    · exact ofPMF_generates (PMF.pure false) c
    · exact hB)
  have heq : (Cslib.Probability.PMF.coin q₁).bind
      (fun b₁ ↦ if b₁ then Cslib.Probability.PMF.coin q₂ else PMF.pure false) =
      Cslib.Probability.PMF.coin
        ⟨(q₁ : ℝ) * q₂, mul_nonneg q₁.2.1 q₂.2.1,
          le_trans (mul_le_of_le_one_left q₂.2.1 q₁.2.2) q₂.2.2⟩ := by
    ext b
    cases b with
    | true =>
      simp only [PMF.bind_apply, tsum_bool, ↓reduceIte, Bool.false_eq_true,
        Cslib.Probability.PMF.coin_apply, PMF.pure_apply, ENNReal.ofReal_mul q₁.2.1]
      simp
    | false =>
      simp only [PMF.bind_apply, tsum_bool, ↓reduceIte, Bool.false_eq_true,
        Cslib.Probability.PMF.coin_apply, PMF.pure_apply, mul_one]
      rw [← ENNReal.ofReal_mul q₁.2.1,
        ← ENNReal.ofReal_add (sub_nonneg.mpr q₁.2.2) (mul_nonneg q₁.2.1 (sub_nonneg.mpr q₂.2.2))]
      congr 1; ring
  rwa [heq] at h1

/-! ### Total-variation coupling bound for `k` coin flips -/

private theorem runFrom_coin_abs_sub_le {S : Type*} (step : S → Bool → PMF (α ⊕ S))
    (p₁ p₂ : I) :
    ∀ (k : ℕ) (x : α ⊕ S) (o : Option α),
      |((runFrom step (Cslib.Probability.PMF.coin p₁) k x o).toReal) -
       ((runFrom step (Cslib.Probability.PMF.coin p₂) k x o).toReal)| ≤
        (k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|
  | 0, .inl _, _ => by simp
  | 0, .inr _, _ => by simp
  | _ + 1, .inl _, _ => by
    simp only [runFrom_inl, sub_self, abs_zero]
    positivity
  | k + 1, .inr s, o => by
    have htoReal : ∀ (p : I),
        (runFrom step (Cslib.Probability.PMF.coin p) (k + 1) (.inr s) o).toReal =
          (p : ℝ) * ((step s true).bind (runFrom step (Cslib.Probability.PMF.coin p) k) o).toReal +
          (1 - (p : ℝ)) *
            ((step s false).bind (runFrom step (Cslib.Probability.PMF.coin p) k) o).toReal := by
      intro p
      rw [runFrom_succ_inr, PMF.bind_apply, tsum_bool,
        ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        Cslib.Probability.PMF.coin_apply_toReal, Cslib.Probability.PMF.coin_apply_toReal]
      simp [add_comm]
    rw [htoReal p₁, htoReal p₂]
    set a₁ := ((step s true).bind (runFrom step (Cslib.Probability.PMF.coin p₁) k) o).toReal
    set a₂ := ((step s true).bind (runFrom step (Cslib.Probability.PMF.coin p₂) k) o).toReal
    set b₁ := ((step s false).bind (runFrom step (Cslib.Probability.PMF.coin p₁) k) o).toReal
    set b₂ := ((step s false).bind (runFrom step (Cslib.Probability.PMF.coin p₂) k) o).toReal
    have ha₁_0 : 0 ≤ a₁ := ENNReal.toReal_nonneg
    have ha₁_1 : a₁ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [ENNReal.ofReal_one] using
        PMF.coe_le_one ((step s true).bind (runFrom step (Cslib.Probability.PMF.coin p₁) k)) o)
    have hb₁_0 : 0 ≤ b₁ := ENNReal.toReal_nonneg
    have hb₁_1 : b₁ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [ENNReal.ofReal_one] using
        PMF.coe_le_one ((step s false).bind (runFrom step (Cslib.Probability.PMF.coin p₁) k)) o)
    have hdiff_step : ∀ bit : Bool,
        |(((step s bit).bind (runFrom step (Cslib.Probability.PMF.coin p₁) k) o).toReal) -
         (((step s bit).bind (runFrom step (Cslib.Probability.PMF.coin p₂) k) o).toReal)| ≤
          (k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)| := by
      intro bit
      have hsumm : ∀ p : I, Summable fun y ↦
          (step s bit y * runFrom step (Cslib.Probability.PMF.coin p) k y o).toReal := by
        intro p
        refine ENNReal.summable_toReal ?_
        have := ((step s bit).bind (runFrom step (Cslib.Probability.PMF.coin p) k)).apply_ne_top o
        simpa [PMF.bind_apply] using this
      have hbind_eq : ∀ p : I,
          (((step s bit).bind (runFrom step (Cslib.Probability.PMF.coin p) k) o).toReal) =
            ∑' y, (step s bit y).toReal *
              (runFrom step (Cslib.Probability.PMF.coin p) k y o).toReal := by
        intro p
        rw [PMF.bind_apply, ENNReal.tsum_toReal_eq (fun y ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        exact tsum_congr fun y ↦ ENNReal.toReal_mul
      rw [hbind_eq p₁, hbind_eq p₂]
      have hs1 : Summable fun y ↦ (step s bit y).toReal *
          (runFrom step (Cslib.Probability.PMF.coin p₁) k y o).toReal := by
        simpa only [← ENNReal.toReal_mul] using hsumm p₁
      have hs2 : Summable fun y ↦ (step s bit y).toReal *
          (runFrom step (Cslib.Probability.PMF.coin p₂) k y o).toReal := by
        simpa only [← ENNReal.toReal_mul] using hsumm p₂
      rw [← hs1.tsum_sub hs2]
      have hstep_summ : Summable fun y ↦ (step s bit y).toReal := by
        refine ENNReal.summable_toReal ?_
        rw [(step s bit).tsum_coe]; exact ENNReal.one_ne_top
      have hstep_sum_one : ∑' y, (step s bit y).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq (fun y ↦ PMF.apply_ne_top _ _), (step s bit).tsum_coe,
          ENNReal.toReal_one]
      have hdom : Summable fun y ↦ (step s bit y).toReal * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) :=
        hstep_summ.mul_right _
      have habs_le : ∀ y, |(step s bit y).toReal *
            (runFrom step (Cslib.Probability.PMF.coin p₁) k y o).toReal -
            (step s bit y).toReal *
            (runFrom step (Cslib.Probability.PMF.coin p₂) k y o).toReal| ≤
          (step s bit y).toReal * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) := by
        intro y
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (runFrom_coin_abs_sub_le step p₁ p₂ k y o)
          ENNReal.toReal_nonneg
      have hnorm_summ : Summable fun y ↦ ‖(step s bit y).toReal *
          (runFrom step (Cslib.Probability.PMF.coin p₁) k y o).toReal -
          (step s bit y).toReal *
          (runFrom step (Cslib.Probability.PMF.coin p₂) k y o).toReal‖ := by
        simp_rw [Real.norm_eq_abs]
        exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) habs_le hdom
      calc
        |∑' y, ((step s bit y).toReal *
            (runFrom step (Cslib.Probability.PMF.coin p₁) k y o).toReal -
            (step s bit y).toReal *
            (runFrom step (Cslib.Probability.PMF.coin p₂) k y o).toReal)|
            ≤ ∑' y, |(step s bit y).toReal *
                (runFrom step (Cslib.Probability.PMF.coin p₁) k y o).toReal -
                (step s bit y).toReal *
                (runFrom step (Cslib.Probability.PMF.coin p₂) k y o).toReal| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_summ
        _ ≤ ∑' y, (step s bit y).toReal * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) :=
              (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) habs_le hdom).tsum_le_tsum
                habs_le hdom
        _ = (∑' y, (step s bit y).toReal) * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) := tsum_mul_right
        _ = (k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)| := by rw [hstep_sum_one, one_mul]
    have hsplit : ((p₁ : ℝ) * a₁ + (1 - (p₁ : ℝ)) * b₁) -
        ((p₂ : ℝ) * a₂ + (1 - (p₂ : ℝ)) * b₂) =
        ((p₁ : ℝ) - (p₂ : ℝ)) * (a₁ - b₁) +
          (p₂ : ℝ) * (a₁ - a₂) + (1 - (p₂ : ℝ)) * (b₁ - b₂) := by ring
    rw [hsplit]
    have hab1 : |a₁ - b₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri : |((p₁ : ℝ) - (p₂ : ℝ)) * (a₁ - b₁) + (p₂ : ℝ) * (a₁ - a₂) +
        (1 - (p₂ : ℝ)) * (b₁ - b₂)| ≤
        |((p₁ : ℝ) - (p₂ : ℝ)) * (a₁ - b₁)| + |(p₂ : ℝ) * (a₁ - a₂)| +
        |(1 - (p₂ : ℝ)) * (b₁ - b₂)| :=
      le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have h1 : |(p₁ : ℝ) - (p₂ : ℝ)| * |a₁ - b₁| ≤ |(p₁ : ℝ) - (p₂ : ℝ)| * 1 :=
      mul_le_mul_of_nonneg_left hab1 (abs_nonneg _)
    have h2 : (p₂ : ℝ) * |a₁ - a₂| ≤ (p₂ : ℝ) * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) :=
      mul_le_mul_of_nonneg_left (hdiff_step true) p₂.2.1
    have h3 : (1 - (p₂ : ℝ)) * |b₁ - b₂| ≤ (1 - (p₂ : ℝ)) * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) :=
      mul_le_mul_of_nonneg_left (hdiff_step false) (sub_nonneg.mpr p₂.2.2)
    calc
      |((p₁ : ℝ) - (p₂ : ℝ)) * (a₁ - b₁) + (p₂ : ℝ) * (a₁ - a₂) + (1 - (p₂ : ℝ)) * (b₁ - b₂)|
          ≤ |(p₁ : ℝ) - (p₂ : ℝ)| * |a₁ - b₁| + (p₂ : ℝ) * |a₁ - a₂| +
              (1 - (p₂ : ℝ)) * |b₁ - b₂| := by
            simpa only [abs_mul, abs_of_nonneg p₂.2.1, abs_of_nonneg (sub_nonneg.mpr p₂.2.2)]
              using htri
      _ ≤ |(p₁ : ℝ) - (p₂ : ℝ)| * 1 + (p₂ : ℝ) * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) +
            (1 - (p₂ : ℝ)) * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) :=
            add_le_add (add_le_add h1 h2) h3
      _ = ((k + 1 : ℕ) : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)| := by push_cast; ring

/-- Total-variation coupling bound: after at most `k` flips, any `CoinAlgorithm` separates
`coin p₁` and `coin p₂` by at most `k * |p₁ - p₂|` on any output `o`. -/
theorem run_coin_abs_sub_le (A : CoinAlgorithm α) (p₁ p₂ : I) (k : ℕ) (o : Option α) :
    |(A.run (Cslib.Probability.PMF.coin p₁) k o).toReal -
     (A.run (Cslib.Probability.PMF.coin p₂) k o).toReal| ≤
      (k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)| := by
  have hbind_eq : ∀ p : I,
      (A.run (Cslib.Probability.PMF.coin p) k o).toReal =
        ∑' x, (A.init x).toReal * (runFrom A.step (Cslib.Probability.PMF.coin p) k x o).toReal := by
    intro p
    rw [run, PMF.bind_apply, ENNReal.tsum_toReal_eq (fun x ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact tsum_congr fun x ↦ ENNReal.toReal_mul
  have hsumm : ∀ p : I, Summable fun x ↦
      (A.init x).toReal * (runFrom A.step (Cslib.Probability.PMF.coin p) k x o).toReal := by
    intro p
    simp_rw [← ENNReal.toReal_mul]
    refine ENNReal.summable_toReal ?_
    have := (A.run (Cslib.Probability.PMF.coin p) k).apply_ne_top o
    simpa [run, PMF.bind_apply] using this
  have hinit_summ : Summable fun x ↦ (A.init x).toReal := by
    refine ENNReal.summable_toReal ?_
    rw [A.init.tsum_coe]; exact ENNReal.one_ne_top
  have hinit_one : ∑' x, (A.init x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x ↦ PMF.apply_ne_top _ _), A.init.tsum_coe,
      ENNReal.toReal_one]
  rw [hbind_eq p₁, hbind_eq p₂, ← (hsumm p₁).tsum_sub (hsumm p₂)]
  have hdom : Summable fun x ↦ (A.init x).toReal * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) :=
    hinit_summ.mul_right _
  have habs_le : ∀ x, |(A.init x).toReal *
        (runFrom A.step (Cslib.Probability.PMF.coin p₁) k x o).toReal -
        (A.init x).toReal *
        (runFrom A.step (Cslib.Probability.PMF.coin p₂) k x o).toReal| ≤
      (A.init x).toReal * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) := by
    intro x
    rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (runFrom_coin_abs_sub_le A.step p₁ p₂ k x o)
      ENNReal.toReal_nonneg
  have hnorm_summ : Summable fun x ↦ ‖(A.init x).toReal *
      (runFrom A.step (Cslib.Probability.PMF.coin p₁) k x o).toReal -
      (A.init x).toReal *
      (runFrom A.step (Cslib.Probability.PMF.coin p₂) k x o).toReal‖ := by
    simp_rw [Real.norm_eq_abs]
    exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) habs_le hdom
  calc
    |∑' x, ((A.init x).toReal * (runFrom A.step (Cslib.Probability.PMF.coin p₁) k x o).toReal -
        (A.init x).toReal * (runFrom A.step (Cslib.Probability.PMF.coin p₂) k x o).toReal)|
        ≤ ∑' x, |(A.init x).toReal * (runFrom A.step (Cslib.Probability.PMF.coin p₁) k x o).toReal -
            (A.init x).toReal * (runFrom A.step (Cslib.Probability.PMF.coin p₂) k x o).toReal| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' x, (A.init x).toReal * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) :=
          (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) habs_le hdom).tsum_le_tsum habs_le hdom
    _ = (∑' x, (A.init x).toReal) * ((k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)|) := tsum_mul_right
    _ = (k : ℝ) * |(p₁ : ℝ) - (p₂ : ℝ)| := by rw [hinit_one, one_mul]

end CoinAlgorithm

end Papers.arxiv_2211_04981
