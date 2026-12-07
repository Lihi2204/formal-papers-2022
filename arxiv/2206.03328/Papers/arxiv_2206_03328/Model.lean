module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v2),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.TwoTimescaleIter
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coupled Two-Timescale Markov Stochastic Approximation Model

Formalizes the coupled two-timescale stochastic approximation system with Markovian noise and
martingale difference perturbations from Section 3 of `arXiv:2206.03328v2`, together with the
step-size clocks, polynomial kernel `β_k(n)`, all-ones norm constant `κ(d)`, and timescale ratio
`ε̄(n)`.

## Main declarations

* `Papers.«arxiv-2206.03328».CoupledMarkovSA`: bundled two-timescale Markovian stochastic
  approximation system over a finite-dimensional weighted supremum Banach space
  `ProbabilityTheory.WeightedSupFun ι v` and finite Markov state space `S`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.threshold`: threshold index
  `N = max n* (max n† (max n₁ n₂)) ≥ 1`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.fastIter`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.slowIter`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.detIter`: fast-timescale iterate `x_n`,
  slow-timescale iterate `λ_n`, and averaged deterministic comparison sequence `z_n`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.fastClockSum`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.slowClockSum`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.polyScale`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.kappa`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.stepRatio`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.supStepRatio`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.normXThreshold`: step-size sums `b_k(n)`, `b'_k(n)`,
  polynomial scale kernel `β_k(n)`, all-ones norm constant `κ(d)`, timescale ratio `ε̄(n)`, and
  essential supremum threshold norm `‖x_N‖_{L^∞(μ)}`.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v2`):
  * Section 3 (lines 155–222): `Papers.«arxiv-2206.03328».CoupledMarkovSA` and associated
    step-size/clock quantities.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Papers.arxiv_2206_03328

/-- Coupled two-timescale stochastic approximation system with controlled Markovian noise and
bounded martingale difference noise over a finite-dimensional weighted supremum Banach space. -/
structure CoupledMarkovSA (Ω ι S : Type*) [mΩ : MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (v : ι → ℝ) [MeasureTheory.IsPosWeight v]
    [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] where
  /-- Underlying probability measure. -/
  μ : Measure Ω
  /-- Probability measure instance. -/
  [instProb : IsProbabilityMeasure μ]
  /-- Ambient filtration `ℱ_n`. -/
  ℱ : Filtration ℕ mΩ
  /-- State-dependent Markov transition matrix `P_w(i, j)`. -/
  P : WeightedSupFun ι v → Matrix S S ℝ
  /-- Fast-timescale drift `F(x, i, λ)`. -/
  F : WeightedSupFun ι v → S → ℝ → WeightedSupFun ι v
  /-- Martingale difference perturbation `M_n(x)`. -/
  M : ℕ → Ω → WeightedSupFun ι v → WeightedSupFun ι v
  /-- Slow-timescale drift function `f(x)`. -/
  f : WeightedSupFun ι v → ℝ
  /-- Slow-timescale projection operator `Γ` onto `[-g, g]`. -/
  Γ : ℝ → ℝ
  /-- Fast-timescale step-size sequence `a(n)`. -/
  a : ℕ → ℝ
  /-- Slow-timescale step-size sequence `a'(n)`. -/
  a' : ℕ → ℝ
  /-- Controlled Markov noise chain `Y_n`. -/
  Y : ℕ → Ω → S
  /-- Initial fast-timescale iterate `x₀`. -/
  x₀ : Ω → WeightedSupFun ι v
  /-- Initial slow-timescale iterate `λ₀`. -/
  lam₀ : Ω → ℝ
  /-- Parametric fixed-point curve `x^*(λ)`. -/
  xStar : ℝ → WeightedSupFun ι v
  /-- Target root `β` of `λ ↦ f(x^*(λ))`. -/
  β : ℝ
  /-- Lipschitz constant `L₁` of `w ↦ P_w`. -/
  L₁ : ℝ
  /-- Componentwise growth constant `K₀` of `M_n(x)`. -/
  K₀ : ℝ
  /-- Contraction factor `α ∈ [0, 1)` of the averaged operator. -/
  α : ℝ
  /-- Coordinatewise Lipschitz constant `L₃` of `x ↦ F(x, i, λ)`. -/
  L₃ : ℝ
  /-- Lipschitz constant `L_λ` of `λ ↦ F(x, i, λ)`. -/
  L_lam : ℝ
  /-- Envelope constant `K` in `‖F(x, Y_n, λ) + M_{n+1}(x)‖ ≤ K + α ‖x‖`. -/
  K : ℝ
  /-- Projection radius `g > 0`. -/
  g : ℝ
  /-- Lipschitz constant `L₄` of `f`. -/
  L₄ : ℝ
  /-- Lower slope `L₅ > 0` of `-f(x^*(λ))` around `β`. -/
  L₅ : ℝ
  /-- Upper slope `L₆ ≥ L₅` of `-f(x^*(λ))` around `β`. -/
  L₆ : ℝ
  /-- Lower polynomial step-size coefficient `d₁ > 0`. -/
  d₁ : ℝ
  /-- Upper polynomial step-size exponent `d₂ ∈ (0, 1]`. -/
  d₂ : ℝ
  /-- Upper polynomial step-size coefficient `d₃ > 0`. -/
  d₃ : ℝ
  /-- Monotonicity onset index `n* ≥ 1`. -/
  nStar : ℕ
  /-- Sub-unit step-size threshold index `n†`. -/
  nDagger : ℕ
  /-- Lower polynomial bound threshold index `n₁`. -/
  n₁ : ℕ
  /-- Upper polynomial bound threshold index `n₂`. -/
  n₂ : ℕ
  /-- Unichain property of `P_w` for every `w`. -/
  hP_uni : ∀ w, (P w).IsUnichain
  /-- Nonnegativity of `L₁`. -/
  hL₁ : 0 ≤ L₁
  /-- Row-sum Lipschitz continuity of `w ↦ P_w`. -/
  hP_lip : ∀ w u i, ∑ j : S, |P w i j - P u i j| ≤ L₁ * ‖w - u‖
  /-- Adaptedness of `Y_n` to `ℱ_n`. -/
  hY_meas : ∀ n, Measurable[ℱ n] (Y n)
  /-- `ℱ₀`-measurability of `x₀`. -/
  hx₀_meas : Measurable[ℱ 0] x₀
  /-- `ℱ₀`-measurability of `λ₀`. -/
  hlam₀_meas : Measurable[ℱ 0] lam₀
  /-- `ℱ_n`-measurability of `M_n(·, x)`. -/
  hM_meas : ∀ n x, Measurable[ℱ n] (fun ω ↦ M n ω x)
  /-- Continuity of `x ↦ M_n(ω, x)`. -/
  hM_cont : ∀ n ω, Continuous (M n ω)
  /-- Controlled Markov transition property for `Y_{n+1}` given `ℱ_n`. -/
  hY_markov : ∀ n j,
    μ[Set.indicator {ω | Y (n + 1) ω = j} (1 : Ω → ℝ) | ℱ n] =ᵐ[μ]
      fun ω ↦ P (saFastIter F M f Γ a a' Y x₀ lam₀ n ω) (Y n ω) j
  /-- Martingale difference property of `M_{n+1}(x)` with respect to `ℱ_n` for each fixed `x`. -/
  hM_mds : ∀ x, IsMartingaleDifference (fun n ω ↦ M (n + 1) ω x) ℱ μ
  /-- Nonnegativity of `K₀`. -/
  hK₀ : 0 ≤ K₀
  /-- Almost-sure componentwise linear-growth bound on `M_n(x)`. -/
  hM_bd : ∀ n x ℓ, ∀ᵐ ω ∂μ, |M n ω x ℓ| ≤ K₀ * (1 + ‖x‖)
  /-- Nonnegativity of `α`. -/
  hα_nn : 0 ≤ α
  /-- Contraction condition `α < 1`. -/
  hα_lt : α < 1
  /-- Uniform weighted-norm contraction of the stationary-averaged operator. -/
  hF_contr : ∀ x z w lam,
    ‖∑ i : S, (hP_uni w).stationary i • (F x i lam - F z i lam)‖ ≤ α * ‖x - z‖
  /-- Common stationary fixed-point equation `∑_i π_w(i) F(x^*(λ), i, λ) = x^*(λ)`. -/
  hF_fp : ∀ w lam, ∑ i : S, (hP_uni w).stationary i • F (xStar lam) i lam = xStar lam
  /-- Nonnegativity of `L₃`. -/
  hL₃ : 0 ≤ L₃
  /-- Coordinatewise Lipschitz continuity of `x ↦ F(x, i, λ)`. -/
  hF_lip_x : ∀ x z i lam ℓ, |F x i lam ℓ - F z i lam ℓ| ≤ L₃ * ‖x - z‖
  /-- Nonnegativity of `L_λ`. -/
  hL_lam : 0 ≤ L_lam
  /-- Lipschitz continuity of `λ ↦ F(x, i, λ)`. -/
  hF_lip_lam : ∀ x i lam₁ lam₂, ‖F x i lam₁ - F x i lam₂‖ ≤ L_lam * |lam₁ - lam₂|
  /-- Nonnegativity of `K`. -/
  hK : 0 ≤ K
  /-- Positivity of projection radius `g`. -/
  hg : 0 < g
  /-- Range containment `Γ(u) ∈ [-g, g]`. -/
  hΓ_mem : ∀ u, Γ u ∈ Set.Icc (-g) g
  /-- Fixed-point property of `Γ` on `[-g, g]`. -/
  hΓ_fix : ∀ u ∈ Set.Icc (-g) g, Γ u = u
  /-- Nonexpansiveness (1-Lipschitz continuity) of `Γ`. -/
  hΓ_lip : ∀ u v, |Γ u - Γ v| ≤ |u - v|
  /-- Linear-growth envelope bound on `F(x, Y_n, λ) + M_{n+1}(x)` for `λ ∈ [-g, g]`. -/
  hF_tilde : ∀ n x lam, lam ∈ Set.Icc (-g) g →
    ∀ᵐ ω ∂μ, ‖F x (Y n ω) lam + M (n + 1) ω x‖ ≤ K + α * ‖x‖
  /-- Nonnegativity of `L₄`. -/
  hL₄ : 0 ≤ L₄
  /-- Lipschitz continuity of `f`. -/
  hf_lip : ∀ x y, |f x - f y| ≤ L₄ * ‖x - y‖
  /-- Containment `β ∈ [-g, g]`. -/
  hβ_mem : β ∈ Set.Icc (-g) g
  /-- Root equation `f(x^*(β)) = 0`. -/
  hf_root : f (xStar β) = 0
  /-- Strict positivity of lower slope `L₅`. -/
  hL₅ : 0 < L₅
  /-- Ordering `L₅ ≤ L₆`. -/
  hL₅₆ : L₅ ≤ L₆
  /-- Two-sided slope bound above `β`. -/
  hf_slope_ge : ∀ lam, β ≤ lam →
    -L₆ * (lam - β) ≤ f (xStar lam) ∧ f (xStar lam) ≤ -L₅ * (lam - β)
  /-- Two-sided slope bound below `β`. -/
  hf_slope_le : ∀ lam, lam ≤ β →
    -L₅ * (lam - β) ≤ f (xStar lam) ∧ f (xStar lam) ≤ -L₆ * (lam - β)
  /-- Nonnegativity of fast step sizes `a(n)`. -/
  ha_nn : ∀ n, 0 ≤ a n
  /-- Vanishing of fast step sizes `a(n) → 0`. -/
  ha_tendsto : Tendsto a atTop (𝓝 0)
  /-- Non-summability `∑_n a(n) = ∞`. -/
  ha_not_summable : ¬ Summable a
  /-- Positivity `n* ≥ 1`. -/
  hnStar : 1 ≤ nStar
  /-- Eventual monotonicity `a(n + 1) ≤ a(n)` for `n ≥ n*`. -/
  ha_antitone : ∀ n ≥ nStar, a (n + 1) ≤ a n
  /-- Sub-unit bound `a(n) < 1` for `n > n†`. -/
  ha_lt_one : ∀ n > nDagger, a n < 1
  /-- Positivity `d₁ > 0`. -/
  hd₁ : 0 < d₁
  /-- Lower polynomial rate `d₁ / n ≤ a(n)` for `n ≥ n₁`. -/
  ha_lower : ∀ n ≥ n₁, d₁ / (n : ℝ) ≤ a n
  /-- Positivity `d₂ > 0`. -/
  hd₂_pos : 0 < d₂
  /-- Upper exponent bound `d₂ ≤ 1`. -/
  hd₂_le : d₂ ≤ 1
  /-- Positivity `d₃ > 0`. -/
  hd₃ : 0 < d₃
  /-- Upper polynomial rate `a(n) ≤ d₃ (1 / n)^{d₂}` for `n ≥ n₂`. -/
  ha_upper : ∀ n ≥ n₂, a n ≤ d₃ * (1 / (n : ℝ)) ^ d₂
  /-- Nonnegativity of slow step sizes `a'(n)`. -/
  ha'_nn : ∀ n, 0 ≤ a' n
  /-- Timescale separation `a'(n) / a(n) → 0`. -/
  ha'_ratio : Tendsto (fun n ↦ a' n / a n) atTop (𝓝 0)

namespace CoupledMarkovSA

section BasicDefs

variable {Ω ι S : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (sys : CoupledMarkovSA Ω ι S v)

/-- Stationary distribution `π_w` of the unichain transition matrix `P_w`. -/
noncomputable def stationary (w : WeightedSupFun ι v) : S → ℝ :=
  (sys.hP_uni w).stationary

lemma stationary_def (w : WeightedSupFun ι v) :
    sys.stationary w = (sys.hP_uni w).stationary :=
  rfl

lemma stationary_nonneg (w : WeightedSupFun ι v) (i : S) : 0 ≤ sys.stationary w i :=
  (sys.hP_uni w).isProbDist_stationary.nonneg i

lemma sum_stationary (w : WeightedSupFun ι v) : ∑ i : S, sys.stationary w i = 1 :=
  (sys.hP_uni w).isProbDist_stationary.sum_eq_one

/-- Threshold index `N = max n* (max (n† + 1) (max n₁ n₂))`. -/
def threshold : ℕ :=
  max sys.nStar (max (sys.nDagger + 1) (max sys.n₁ sys.n₂))

lemma threshold_def :
    sys.threshold = max sys.nStar (max (sys.nDagger + 1) (max sys.n₁ sys.n₂)) :=
  rfl

/-- Since `n* ≥ 1`, the threshold index `N` satisfies `1 ≤ N`. -/
lemma one_le_threshold : 1 ≤ sys.threshold :=
  sys.hnStar.trans (le_max_left _ _)

lemma nStar_le_threshold : sys.nStar ≤ sys.threshold :=
  le_max_left _ _

lemma nDagger_succ_le_threshold : sys.nDagger + 1 ≤ sys.threshold :=
  (le_max_left _ _).trans (le_max_right _ _)

lemma n₁_le_threshold : sys.n₁ ≤ sys.threshold :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

lemma n₂_le_threshold : sys.n₂ ≤ sys.threshold :=
  ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

lemma step_lt_one_of_threshold_le {n : ℕ} (hn : sys.threshold ≤ n) : sys.a n < 1 := by
  have hnd := sys.nDagger_succ_le_threshold
  exact sys.ha_lt_one n (by omega)

lemma step_le_one_of_threshold_le {n : ℕ} (hn : sys.threshold ≤ n) : sys.a n ≤ 1 :=
  (sys.step_lt_one_of_threshold_le hn).le

lemma step_antitone_of_threshold_le {m n : ℕ} (hm : sys.threshold ≤ m) (hmn : m ≤ n) :
    sys.a n ≤ sys.a m := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    exact (sys.ha_antitone k (sys.nStar_le_threshold.trans (hm.trans hmk))).trans ih

lemma step_lower_of_threshold_le {n : ℕ} (hn : sys.threshold ≤ n) :
    sys.d₁ / (n : ℝ) ≤ sys.a n :=
  sys.ha_lower n (sys.n₁_le_threshold.trans hn)

lemma step_pos_of_threshold_le {n : ℕ} (hn : sys.threshold ≤ n) : 0 < sys.a n := by
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (sys.one_le_threshold.trans hn))
  exact lt_of_lt_of_le (div_pos sys.hd₁ hn_pos) (sys.step_lower_of_threshold_le hn)

lemma step_upper_of_threshold_le {n : ℕ} (hn : sys.threshold ≤ n) :
    sys.a n ≤ sys.d₃ * (1 / (n : ℝ)) ^ sys.d₂ :=
  sys.ha_upper n (sys.n₂_le_threshold.trans hn)

/-- Fast-timescale iterate `x_n(ω)`. -/
def fastIter (n : ℕ) (ω : Ω) : WeightedSupFun ι v :=
  saFastIter sys.F sys.M sys.f sys.Γ sys.a sys.a' sys.Y sys.x₀ sys.lam₀ n ω

/-- Slow-timescale iterate `λ_n(ω)`. -/
def slowIter (n : ℕ) (ω : Ω) : ℝ :=
  saSlowIter sys.F sys.M sys.f sys.Γ sys.a sys.a' sys.Y sys.x₀ sys.lam₀ n ω

/-- Averaged deterministic comparison trajectory `z_n(ω)` anchored at `z_{n₀} = x_{n₀}`. -/
noncomputable def detIter (n₀ n : ℕ) (ω : Ω) : WeightedSupFun ι v :=
  saDetIter sys.F sys.stationary sys.a (fun k ↦ sys.fastIter k ω) (fun k ↦ sys.slowIter k ω) n₀ n

@[simp, grind =]
lemma fastIter_zero (ω : Ω) : sys.fastIter 0 ω = sys.x₀ ω :=
  rfl

@[simp, grind =]
lemma slowIter_zero (ω : Ω) : sys.slowIter 0 ω = sys.lam₀ ω :=
  rfl

@[simp, grind =]
lemma fastIter_succ (n : ℕ) (ω : Ω) :
    sys.fastIter (n + 1) ω =
      sys.fastIter n ω +
        sys.a n • (sys.F (sys.fastIter n ω) (sys.Y n ω) (sys.slowIter n ω) -
          sys.fastIter n ω + sys.M (n + 1) ω (sys.fastIter n ω)) :=
  rfl

lemma fastIter_succ_eq_one_sub (n : ℕ) (ω : Ω) :
    sys.fastIter (n + 1) ω =
      (1 - sys.a n) • sys.fastIter n ω +
        sys.a n • (sys.F (sys.fastIter n ω) (sys.Y n ω) (sys.slowIter n ω) +
          sys.M (n + 1) ω (sys.fastIter n ω)) :=
  saFastIter_succ_eq_one_sub sys.F sys.M sys.f sys.Γ sys.a sys.a' sys.Y sys.x₀ sys.lam₀ n ω

@[simp, grind =]
lemma slowIter_succ (n : ℕ) (ω : Ω) :
    sys.slowIter (n + 1) ω =
      sys.Γ (sys.slowIter n ω + sys.a' n * sys.f (sys.fastIter n ω)) :=
  rfl

lemma slowIter_mem_Icc {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    sys.slowIter n ω ∈ Set.Icc (-sys.g) sys.g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact sys.hΓ_mem _

lemma abs_slowIter_le_of_pos {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    |sys.slowIter n ω| ≤ sys.g :=
  abs_le.mpr (sys.slowIter_mem_Icc hn ω)

@[simp, grind =]
lemma detIter_self (n₀ : ℕ) (ω : Ω) : sys.detIter n₀ n₀ ω = sys.fastIter n₀ ω :=
  saDetIter_self _ _ _ _ _ n₀

lemma detIter_of_le {n₀ n : ℕ} (hn : n ≤ n₀) (ω : Ω) :
    sys.detIter n₀ n ω = sys.fastIter n₀ ω :=
  saDetIter_of_le _ _ _ _ _ hn

lemma detIter_succ_of_le {n₀ n : ℕ} (hn : n₀ ≤ n) (ω : Ω) :
    sys.detIter n₀ (n + 1) ω =
      sys.detIter n₀ n ω +
        sys.a n • ((∑ i : S, sys.stationary (sys.fastIter n ω) i •
          sys.F (sys.detIter n₀ n ω) i (sys.slowIter n ω)) - sys.detIter n₀ n ω) :=
  saDetIter_succ_of_le _ _ _ _ _ hn

lemma detIter_succ_eq_one_sub {n₀ n : ℕ} (hn : n₀ ≤ n) (ω : Ω) :
    sys.detIter n₀ (n + 1) ω =
      (1 - sys.a n) • sys.detIter n₀ n ω +
        sys.a n • ∑ i : S, sys.stationary (sys.fastIter n ω) i •
          sys.F (sys.detIter n₀ n ω) i (sys.slowIter n ω) :=
  saDetIter_succ_eq_one_sub _ _ _ _ _ hn

/-- Cumulative fast-timescale step sum `b_k(n) = ∑_{m=k}^n a(m)`. -/
def fastClockSum (k n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc k n, sys.a m

/-- Cumulative slow-timescale step sum `b'_k(n) = ∑_{m=k}^n a'(m)`. -/
def slowClockSum (k n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc k n, sys.a' m

lemma fastClockSum_eq_stepClock_sub {k n : ℕ} (hkn : k ≤ n) :
    sys.fastClockSum k n = stepClock sys.a (n + 1) - stepClock sys.a k := by
  rw [fastClockSum, stepClock_sub_of_le (by omega : k ≤ n + 1)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

lemma slowClockSum_eq_stepClock_sub {k n : ℕ} (hkn : k ≤ n) :
    sys.slowClockSum k n = stepClock sys.a' (n + 1) - stepClock sys.a' k := by
  rw [slowClockSum, stepClock_sub_of_le (by omega : k ≤ n + 1)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- Polynomial step-size scale `β_k(n)` from `ProbabilityTheory.saPolyScale`. -/
noncomputable def polyScale (k n : ℕ) : ℝ :=
  saPolyScale sys.d₁ sys.d₂ k n

lemma polyScale_def (k n : ℕ) :
    sys.polyScale k n = saPolyScale sys.d₁ sys.d₂ k n :=
  rfl

lemma polyScale_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) : 0 < sys.polyScale k n :=
  saPolyScale_pos sys.d₁ sys.d₂ hk hn

end BasicDefs

/-- Weighted supremum all-ones norm constant `κ(d) = ‖1‖_v`. -/
noncomputable def kappa {Ω ι S : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
    [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (_sys : CoupledMarkovSA Ω ι S v) : ℝ :=
  saKappa ι v

lemma kappa_def {Ω ι S : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
    [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (sys : CoupledMarkovSA Ω ι S v) : sys.kappa = saKappa ι v :=
  rfl

lemma kappa_pos {Ω ι S : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
    [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (sys : CoupledMarkovSA Ω ι S v) : 0 < sys.kappa :=
  saKappa_pos ι v

section StepRatioDefs

variable {Ω ι S : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (sys : CoupledMarkovSA Ω ι S v)

/-- Step-size timescale ratio `ε(n) = a'(n) / a(n)`. -/
noncomputable def stepRatio (n : ℕ) : ℝ :=
  sys.a' n / sys.a n

lemma stepRatio_def (n : ℕ) : sys.stepRatio n = sys.a' n / sys.a n :=
  rfl

lemma stepRatio_nonneg (n : ℕ) : 0 ≤ sys.stepRatio n :=
  div_nonneg (sys.ha'_nn n) (sys.ha_nn n)

/-- Tail supremum `ε̄(n) = sup_{m ≥ n} ε(m)` over `{m : ℕ // n ≤ m}`. -/
noncomputable def supStepRatio (n : ℕ) : ℝ :=
  ⨆ m : {m : ℕ // n ≤ m}, sys.stepRatio m.1

lemma supStepRatio_def (n : ℕ) :
    sys.supStepRatio n = ⨆ m : {m : ℕ // n ≤ m}, sys.stepRatio m.1 :=
  rfl

lemma bddAbove_range_stepRatio (n : ℕ) :
    BddAbove (Set.range fun m : {m : ℕ // n ≤ m} ↦ sys.stepRatio m.1) := by
  obtain ⟨M, hM⟩ := sys.ha'_ratio.bddAbove_range
  refine ⟨M, ?_⟩
  rintro _ ⟨⟨m, _⟩, rfl⟩
  exact hM ⟨m, rfl⟩

lemma stepRatio_le_supStepRatio {n m : ℕ} (hnm : n ≤ m) :
    sys.stepRatio m ≤ sys.supStepRatio n :=
  le_ciSup (sys.bddAbove_range_stepRatio n) ⟨m, hnm⟩

lemma supStepRatio_nonneg (n : ℕ) : 0 ≤ sys.supStepRatio n :=
  (sys.stepRatio_nonneg n).trans (sys.stepRatio_le_supStepRatio le_rfl)

lemma slow_step_le_supStepRatio_mul {n m : ℕ} (hnm : n ≤ m) (hmN : sys.threshold ≤ m) :
    sys.a' m ≤ sys.supStepRatio n * sys.a m := by
  have ha_pos : 0 < sys.a m := sys.step_pos_of_threshold_le hmN
  have h1 : sys.a' m / sys.a m ≤ sys.supStepRatio n := sys.stepRatio_le_supStepRatio hnm
  exact (div_le_iff₀ ha_pos).mp h1

/-- Essential-supremum (`L^∞(μ)`) norm of the threshold fast iterate `x_N`. Coincides with `‖x_N‖`
whenever `x_N` is deterministic, and bounds `‖x_N(ω)‖` almost surely when `MemLp (fastIter N) ∞ μ`
holds. -/
noncomputable def normXThreshold : ℝ :=
  lpNorm (sys.fastIter sys.threshold) ∞ sys.μ

lemma normXThreshold_def :
    sys.normXThreshold = lpNorm (sys.fastIter sys.threshold) ∞ sys.μ :=
  rfl

lemma normXThreshold_nonneg : 0 ≤ sys.normXThreshold :=
  ENNReal.toReal_nonneg

lemma ae_norm_fastIter_threshold_le_normXThreshold
    (hxN : MemLp (sys.fastIter sys.threshold) ∞ sys.μ) :
    ∀ᵐ ω ∂sys.μ, ‖sys.fastIter sys.threshold ω‖ ≤ sys.normXThreshold := by
  have hlt : eLpNormEssSup (sys.fastIter sys.threshold) sys.μ < ∞ := by
    simpa [MemLp, eLpNorm_exponent_top hxN.aestronglyMeasurable] using hxN
  filter_upwards [ae_le_eLpNormEssSup (f := sys.fastIter sys.threshold) (μ := sys.μ)] with ω hω
  rw [normXThreshold_def, lpNorm, eLpNorm_exponent_top hxN.aestronglyMeasurable]
  have h1 : (‖sys.fastIter sys.threshold ω‖ₑ).toReal ≤
      (eLpNormEssSup (sys.fastIter sys.threshold) sys.μ).toReal :=
    ENNReal.toReal_mono hlt.ne hω
  simpa [toReal_eNorm] using h1

end StepRatioDefs

end CoupledMarkovSA

/-- Scoped probability-measure instance for `sys.μ`. -/
scoped instance instIsProbabilityMeasure_mu {Ω ι S : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
    [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (sys : CoupledMarkovSA Ω ι S v) : IsProbabilityMeasure sys.μ :=
  sys.instProb

end Papers.arxiv_2206_03328
