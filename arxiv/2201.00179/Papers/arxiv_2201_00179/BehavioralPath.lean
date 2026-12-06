module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, K. G. Bakshi, "On Zero-Sum Two
   Person Perfect Information Semi-Markov Games", arXiv:2201.00179 (v1),
   https://arxiv.org/abs/2201.00179. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2201_00179.SemiMarkovGame

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Ionescu–Tulcea Behavioral Path Measures and General Limiting Ratio Payoffs

This module formalizes the measure-theoretic behavioral-strategy foundation of Section 2.2
(`main.tex`, lines 178–223) from Sagnik Sinha and Kushal Guha
Bakshi, *On Zero-Sum Two Person Perfect Information Semi-Markov Games* (`arXiv:2201.00179v1`):

1. **Sojourn-distribution bridge and Ionescu–Tulcea path measure
   (`FiniteSojournMeasureGame`, `FiniteSemiMarkovGame.ofSojournMeasures`,
   `FiniteSemiMarkovGame.behavioralPathMeasure`, lines 165–183)**:
   * Models transition-time probability measures `sojournDist s i j s' : Measure ℝ≥0` with
     integrable first moments via `FiniteSojournMeasureGame` and constructs the induced
     `FiniteSemiMarkovGame` via `ofSojournMeasures`, setting
     `condSojournMean s i j s' := ∫ t : ℝ≥0, (t : ℝ) ∂(sojournDist s i j s')` (verified equal
     to the finite extended Lebesgue integral and realized by Dirac distributions via
     `toSojournMeasureGame`).
   * Endows `AdmissibleTriplet S A B` (equivalent to $\Sigma_{s \in S} A(s) \times B(s)$) with
     the discrete σ-algebra `⊤` (scoped inside `BehavioralModel`) and builds the unique
     Ionescu–Tulcea probability measure $P_{\pi_1, \pi_2}(\cdot \mid X_1 = s)$ on infinite
     trajectories $\mathbb{N} \to K$ via `ProbabilityTheory.Kernel.trajMeasure`, starting from the
     step-0 action distribution $(\pi_1)_1(\cdot \mid (s)) \otimes (\pi_2)_1(\cdot \mid (s))$ at
     initial state $s$ and iterating the one-step transition-plus-action kernel
     $q(s_{n+1} \mid s_n, a_n, b_n)\, (\pi_1)_{n+1}(a_{n+1} \mid hist_{n+1})\,
     (\pi_2)_{n+1}(b_{n+1} \mid hist_{n+1})$.
2. **Coordinate distributions, prefix telescoping, pure support, and semi-stationary collapse
   (`FiniteSemiMarkovGame.integral_coord_eq_sum`, `FiniteSemiMarkovGame.integral_init_state`,
   `FiniteSemiMarkovGame.integral_coord_eq_sum_prefix`,
   `FiniteSemiMarkovGame.integral_pair_step_eq`, `FiniteSemiMarkovGame.integral_next_state_eq`,
   `FiniteSemiMarkovGame.behavioralPathMeasure_real_eval_stationary`, lines 192–204)**:
   * Computes single-epoch, prefix-conditional, and consecutive-step pair integrals via
     `Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure` for Dinkelbach behavioral
     telescoping (`integral_coord_eq_sum`, `integral_init_state`, `integral_coord_eq_sum_prefix`,
     `integral_pair_step_eq`, `integral_next_state_eq`).
   * Proves pure-strategy support nullification
     (`behavioralPathMeasure_real_eval_eq_zero_of_pure_left`,
     `behavioralPathMeasure_real_eval_eq_zero_of_pure_right`) and semi-stationary measure and
     payoff collapse to the stationary strategy selected at $s_0$
     (`behavioralPathMeasure_semiStationary_left`, `behavioralPathMeasure_semiStationary_right`,
     `behavioralPayoff_semiStationary_left`, `behavioralPayoff_semiStationary_right`).
   * Computes the exact marginal triplet distribution
     $\mathbb{P}_{f, g}(X_{m+1} = s', A_{m+1} = i, B_{m+1} = j \mid X_1 = s_0) =
     Q^m(f, g)_{s_0, s'}\,f(s', i)\,g(s', j)$ for $(f, g) \in F_1 \times F_2$, proving
     $\mathbb{E}_{f, g}[r(X_m, A_m, B_m) \mid X_1 = s] = \mathrm{epochReward}\,\Gamma\,f\,g\,m\,s$
     and $\mathbb{E}_{f, g}[\bar{\tau}(X_m, A_m, B_m) \mid X_1 = s] =
     \mathrm{epochSojourn}\,\Gamma\,f\,g\,m\,s$.
3. **Behavioral limiting ratio payoff and Definition 3 over $\Pi_1 \times \Pi_2$
   (`FiniteSemiMarkovGame.behavioralPayoff`, `FiniteSemiMarkovGame.IsBehavioralValueVector`,
   `FiniteSemiMarkovGame.IsBehavioralOptimalPair`, lines 181, 222–223)**:
   * Defines $\phi(s, \pi_1, \pi_2) = \liminf_{n \to \infty}
     \frac{\mathbb{E}_{\pi_1, \pi_2}[\sum_{m=1}^n r(X_m, A_m, B_m) \mid X_1 = s]}
     {\mathbb{E}_{\pi_1, \pi_2}[\sum_{m=1}^n \bar{\tau}(X_m, A_m, B_m) \mid X_1 = s]}$,
     proves $\phi(s, f, g) = \mathrm{limitingRatioPayoff}\,\Gamma\,f\,g\,s =
     \mathrm{cesaroRatioPayoff}\,\Gamma\,f\,g\,s$ for stationary strategies, and establishes
     uniform boundedness $|\phi(s, \pi_1, \pi_2)| \le R_{\max} / \tau_{\min}$ together with
     `sSup`/`sInf` minimax = maximin equivalence for behavioral optimal pairs.

## Main declarations

In `Papers.arxiv_2201_00179`:

* Lifts & bridge: `Papers.arxiv_2201_00179.StationaryStrategyI.toBehavioral`,
  `Papers.arxiv_2201_00179.StationaryStrategyII.toBehavioral`,
  `Papers.arxiv_2201_00179.FiniteSojournMeasureGame`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.ofSojournMeasures`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.toSojournMeasureGame`.
* Histories & path measure: `FiniteSemiMarkovGame.initHistory`,
  `FiniteSemiMarkovGame.prefixToHistory`, `FiniteSemiMarkovGame.behavioralInitPMF`,
  `FiniteSemiMarkovGame.behavioralStepPMF`, `FiniteSemiMarkovGame.behavioralStepKernel`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.behavioralPathMeasure`,
  `FiniteSemiMarkovGame.instIsProbabilityMeasure_behavioralPathMeasure`.
* Integrals, telescoping, pure support & collapse: `FiniteSemiMarkovGame.integral_coord_eq_sum`,
  `FiniteSemiMarkovGame.integral_init_state`, `FiniteSemiMarkovGame.integral_coord_eq_sum_prefix`,
  `FiniteSemiMarkovGame.integral_pair_step_eq`, `FiniteSemiMarkovGame.integral_next_state_eq`,
  `FiniteSemiMarkovGame.behavioralPathMeasure_real_eval_eq_zero_of_pure_left`,
  `FiniteSemiMarkovGame.behavioralPathMeasure_real_eval_eq_zero_of_pure_right`,
  `FiniteSemiMarkovGame.behavioralPathMeasure_semiStationary_left`,
  `FiniteSemiMarkovGame.behavioralPathMeasure_semiStationary_right`.
* Stationary marginals, payoffs & Def. 3:
  `FiniteSemiMarkovGame.behavioralPathMeasure_real_eval_stationary`,
  `FiniteSemiMarkovGame.integral_reward_stationary`,
  `FiniteSemiMarkovGame.integral_sojourn_stationary`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.behavioralPayoff`,
  `FiniteSemiMarkovGame.behavioralPayoff_semiStationary_left`,
  `FiniteSemiMarkovGame.behavioralPayoff_semiStationary_right`,
  `FiniteSemiMarkovGame.behavioralPayoff_eq_limitingRatioPayoff`,
  `FiniteSemiMarkovGame.behavioralPayoff_eq_cesaroRatioPayoff`,
  `FiniteSemiMarkovGame.abs_behavioralPayoff_le`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.IsBehavioralValueVector`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.IsBehavioralOptimalPair`,
  `FiniteSemiMarkovGame.isBehavioralValueVector_of_isBehavioralOptimalPair`.

## Source correspondence (`main.tex`)

* Section 2.1, sojourn measures $P_{ij}^{s s'}$ on $[0, \infty)$ (lines 165–166, 183):
  `FiniteSojournMeasureGame`, `FiniteSemiMarkovGame.ofSojournMeasures`,
  `FiniteSemiMarkovGame.toSojournMeasureGame`.
* Section 2.2, Ionescu–Tulcea measure $P_{\pi_1 \pi_2}(\cdot \mid X_1 = s)$ and payoff
  $\phi(s, \pi_1, \pi_2)$ (lines 178–183): `FiniteSemiMarkovGame.behavioralPathMeasure`,
  `FiniteSemiMarkovGame.behavioralPayoff`.
* Section 2.2, stationary specialization and semi-stationary collapse (lines 184–221):
  `behavioralPathMeasure_real_eval_stationary`, `behavioralPathMeasure_semiStationary_left`,
  `behavioralPathMeasure_semiStationary_right`, `behavioralPayoff_semiStationary_{left,right}`,
  `integral_{reward,sojourn}_stationary`, `behavioralPayoff_eq_{limitingRatio,cesaroRatio}Payoff`.
* Definition 3, behavioral value vector and optimal pair (lines 222–223):
  `IsBehavioralValueVector`, `IsBehavioralOptimalPair`,
  `isBehavioralValueVector_of_isBehavioralOptimalPair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_00179

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal BigOperators NNReal Topology

namespace BehavioralModel

section DiscreteTriplet

variable {S : Type*} {A B : S → Type*}

/-- Discrete σ-algebra on admissible state-action triplets `AdmissibleTriplet S A B`. -/
scoped instance instMeasurableSpaceAdmissibleTriplet :
    MeasurableSpace (AdmissibleTriplet S A B) :=
  ⊤

/-- Singleton sets are measurable in `AdmissibleTriplet S A B`. -/
scoped instance instMeasurableSingletonClassAdmissibleTriplet :
    MeasurableSingletonClass (AdmissibleTriplet S A B) :=
  ⟨fun _ ↦ trivial⟩

end DiscreteTriplet

end BehavioralModel

open scoped BehavioralModel

section BehavioralLifts

variable {S : Type*} {A B : S → Type*}

/-- Lift stationary strategy `f : StationaryStrategyI S A` to a behavioral strategy in `Π₁`. -/
def StationaryStrategyI.toBehavioral [∀ s, Fintype (A s)]
    (B : S → Type*) (f : StationaryStrategyI S A) : BehavioralStrategyI S A B where
  prob _ h i := f.prob h.currState i
  prob_nonneg _ h i := f.prob_nonneg h.currState i
  sum_prob _ h := f.sum_prob h.currState

@[simp, grind =]
theorem StationaryStrategyI.toBehavioral_prob [∀ s, Fintype (A s)]
    (B : S → Type*) (f : StationaryStrategyI S A) (n : ℕ) (h : History S A B n)
    (i : A h.currState) :
    (f.toBehavioral B).prob n h i = f.prob h.currState i := by rfl

/-- Lift stationary strategy `g : StationaryStrategyII S B` to a behavioral strategy in `Π₂`. -/
def StationaryStrategyII.toBehavioral [∀ s, Fintype (B s)]
    (A : S → Type*) (g : StationaryStrategyII S B) : BehavioralStrategyII S A B where
  prob _ h j := g.prob h.currState j
  prob_nonneg _ h j := g.prob_nonneg h.currState j
  sum_prob _ h := g.sum_prob h.currState

@[simp, grind =]
theorem StationaryStrategyII.toBehavioral_prob [∀ s, Fintype (B s)]
    (A : S → Type*) (g : StationaryStrategyII S B) (n : ℕ) (h : History S A B n)
    (j : B h.currState) :
    (g.toBehavioral A).prob n h j = g.prob h.currState j := by rfl

end BehavioralLifts

/-- A finite zero-sum two-person semi-Markov game equipped with conditional transition-time
probability measures `sojournDist s i j s' : Measure ℝ≥0` having integrable first moments
(`main.tex`, lines 165 and 183). -/
structure FiniteSojournMeasureGame (S : Type*) [Fintype S] (A B : S → Type*) where
  /-- One-step transition probabilities `q(s' | s, i, j)`. -/
  transitionProb : ∀ s : S, A s → B s → S → ℝ
  /-- Transition probabilities are nonnegative. -/
  transitionProb_nonneg : ∀ s i j s', 0 ≤ transitionProb s i j s'
  /-- Transition probabilities sum to `1` over next states. -/
  sum_transitionProb : ∀ s i j, ∑ s' : S, transitionProb s i j s' = 1
  /-- Conditional transition-time distribution `P_{ij}^{s s'}` on `[0, ∞)`. -/
  sojournDist : ∀ s : S, A s → B s → S → Measure ℝ≥0
  /-- Each conditional transition-time distribution is a probability measure. -/
  sojournDist_prob : ∀ s i j s', IsProbabilityMeasure (sojournDist s i j s')
  /-- Each conditional transition-time distribution has finite first moment. -/
  sojournDist_integrable : ∀ s i j s',
    Integrable (fun t : ℝ≥0 ↦ (t : ℝ)) (sojournDist s i j s')
  /-- Expected sojourn time `∑ s', q(s' | s, i, j) * ∫ t dP_{ij}^{s s'}(t)` is positive. -/
  sojourn_pos : ∀ s i j,
    0 < ∑ s' : S, transitionProb s i j s' * ∫ t : ℝ≥0, (t : ℝ) ∂(sojournDist s i j s')
  /-- Immediate expected reward `r(s, i, j)` for Player I. -/
  reward : ∀ s : S, A s → B s → ℝ

namespace FiniteSemiMarkovGame

section SojournMeasureBridge

variable {S : Type*} [Fintype S] {A B : S → Type*}

/-- Construct a `FiniteSemiMarkovGame` from a `FiniteSojournMeasureGame` whose conditional
transition-time probability measures have integrable first moments, setting
`condSojournMean s i j s' := ∫ t : ℝ≥0, (t : ℝ) ∂(M.sojournDist s i j s')`. -/
noncomputable def ofSojournMeasures (M : FiniteSojournMeasureGame S A B) :
    FiniteSemiMarkovGame S A B where
  transitionProb := M.transitionProb
  transitionProb_nonneg := M.transitionProb_nonneg
  sum_transitionProb := M.sum_transitionProb
  condSojournMean s i j s' := ∫ t : ℝ≥0, (t : ℝ) ∂(M.sojournDist s i j s')
  condSojournMean_nonneg _ _ _ _ := integral_nonneg fun t ↦ NNReal.coe_nonneg t
  sum_transitionProb_mul_condSojournMean_pos := M.sojourn_pos
  reward := M.reward

/-- Transition probability projection of `FiniteSemiMarkovGame.ofSojournMeasures`. -/
@[simp, grind =]
theorem ofSojournMeasures_transitionProb (M : FiniteSojournMeasureGame S A B)
    (s : S) (i : A s) (j : B s) (s' : S) :
    (ofSojournMeasures M).transitionProb s i j s' = M.transitionProb s i j s' := by rfl

/-- Conditional sojourn-mean projection of `FiniteSemiMarkovGame.ofSojournMeasures`. -/
@[simp, grind =]
theorem ofSojournMeasures_condSojournMean (M : FiniteSojournMeasureGame S A B)
    (s : S) (i : A s) (j : B s) (s' : S) :
    (ofSojournMeasures M).condSojournMean s i j s' =
      ∫ t : ℝ≥0, (t : ℝ) ∂(M.sojournDist s i j s') := by rfl

/-- Expected sojourn time of `FiniteSemiMarkovGame.ofSojournMeasures`. -/
@[simp, grind =]
theorem ofSojournMeasures_expectedSojourn (M : FiniteSojournMeasureGame S A B)
    (s : S) (i : A s) (j : B s) :
    (ofSojournMeasures M).expectedSojourn s i j =
      ∑ s' : S, M.transitionProb s i j s' * ∫ t : ℝ≥0, (t : ℝ) ∂(M.sojournDist s i j s') := by
  rw [FiniteSemiMarkovGame.expectedSojourn_def]; rfl

/-- Reward projection of `FiniteSemiMarkovGame.ofSojournMeasures`. -/
@[simp, grind =]
theorem ofSojournMeasures_reward (M : FiniteSojournMeasureGame S A B)
    (s : S) (i : A s) (j : B s) :
    (ofSojournMeasures M).reward s i j = M.reward s i j := by rfl

/-- Each conditional transition-time distribution in a `FiniteSojournMeasureGame` has finite
extended nonnegative first moment `∫⁻ t, t dP_{ij}^{s s'}(t) < ∞`. -/
theorem ofSojournMeasures_lintegral_lt_top (M : FiniteSojournMeasureGame S A B)
    (s : S) (i : A s) (j : B s) (s' : S) :
    ∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂(M.sojournDist s i j s') < ∞ := by
  have h := (M.sojournDist_integrable s i j s').2
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal] using h

/-- Because each conditional sojourn measure has integrable first moment, the Bochner integral
in `ofSojournMeasures` agrees with the extended Lebesgue integral `∫⁻ t, t dP_{ij}^{s s'}(t)`. -/
theorem ofSojournMeasures_condSojournMean_eq_lintegral (M : FiniteSojournMeasureGame S A B)
    (s : S) (i : A s) (j : B s) (s' : S) :
    (ofSojournMeasures M).condSojournMean s i j s' =
      (∫⁻ t : ℝ≥0, (t : ℝ≥0∞) ∂(M.sojournDist s i j s')).toReal := by
  rw [ofSojournMeasures_condSojournMean,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t ↦ NNReal.coe_nonneg t)
      (M.sojournDist_integrable s i j s').1]
  simp [ENNReal.ofReal_coe_nnreal]

/-- Realize any `FiniteSemiMarkovGame` as a `FiniteSojournMeasureGame` via deterministic Dirac
sojourn distributions `δ_{condSojournMean s i j s'}`. -/
noncomputable def toSojournMeasureGame (Γ : FiniteSemiMarkovGame S A B) :
    FiniteSojournMeasureGame S A B where
  transitionProb := Γ.transitionProb
  transitionProb_nonneg := Γ.transitionProb_nonneg
  sum_transitionProb := Γ.sum_transitionProb
  sojournDist s i j s' := Measure.dirac (Real.toNNReal (Γ.condSojournMean s i j s'))
  sojournDist_prob _ _ _ _ := Measure.dirac.isProbabilityMeasure
  sojournDist_integrable _ _ _ _ := integrable_dirac (by simp)
  sojourn_pos s i j := by
    have hdirac : ∀ s' : S,
        ∫ t : ℝ≥0, (t : ℝ) ∂Measure.dirac (Real.toNNReal (Γ.condSojournMean s i j s')) =
          Γ.condSojournMean s i j s' := fun s' ↦ by
      rw [integral_dirac' (fun t : ℝ≥0 ↦ (t : ℝ)) _ NNReal.continuous_coe.stronglyMeasurable,
        Real.coe_toNNReal _ (Γ.condSojournMean_nonneg s i j s')]
    simpa [hdirac] using Γ.sum_transitionProb_mul_condSojournMean_pos s i j
  reward := Γ.reward

/-- `ofSojournMeasures` is a left inverse to `toSojournMeasureGame`. -/
@[simp]
theorem ofSojournMeasures_toSojournMeasureGame (Γ : FiniteSemiMarkovGame S A B) :
    ofSojournMeasures (toSojournMeasureGame Γ) = Γ := by
  cases Γ with
  | mk transitionProb transitionProb_nonneg sum_transitionProb condSojournMean
      condSojournMean_nonneg sum_transitionProb_mul_condSojournMean_pos reward =>
    simp only [ofSojournMeasures, toSojournMeasureGame]
    congr 1
    funext s i j s'
    rw [integral_dirac' (fun t : ℝ≥0 ↦ (t : ℝ)) _ NNReal.continuous_coe.stronglyMeasurable,
      Real.coe_toNNReal _ (condSojournMean_nonneg s i j s')]

end SojournMeasureBridge

section HistoryConstructors

variable {S : Type*} {A B : S → Type*}

/-- Initial history `hist₁ = (s₀)` at decision epoch `0`. -/
@[expose] def initHistory (s₀ : S) : History S A B 0 :=
  ⟨s₀, Fin.elim0, s₀⟩

@[simp, grind =]
theorem initHistory_initState (s₀ : S) :
    (initHistory (A := A) (B := B) s₀).initState = s₀ := by rfl

@[simp, grind =]
theorem initHistory_currState (s₀ : S) :
    (initHistory (A := A) (B := B) s₀).currState = s₀ := by rfl

/-- Construct the length-`(n + 1)` history ending in state `s'` from a trajectory prefix
`u : Π _ : Iic n, AdmissibleTriplet S A B`. -/
@[expose] def prefixToHistory (s₀ : S) (n : ℕ)
    (u : Π _ : Finset.Iic n, AdmissibleTriplet S A B) (s' : S) :
    History S A B (n + 1) :=
  ⟨s₀, fun k ↦ u ⟨k.1, Finset.mem_Iic.2 (Nat.le_of_lt_succ k.2)⟩, s'⟩

@[simp, grind =]
theorem prefixToHistory_initState (s₀ : S) (n : ℕ)
    (u : Π _ : Finset.Iic n, AdmissibleTriplet S A B) (s' : S) :
    (prefixToHistory s₀ n u s').initState = s₀ := by rfl

@[simp, grind =]
theorem prefixToHistory_currState (s₀ : S) (n : ℕ)
    (u : Π _ : Finset.Iic n, AdmissibleTriplet S A B) (s' : S) :
    (prefixToHistory s₀ n u s').currState = s' := by rfl

end HistoryConstructors

section PathMeasure

variable {S : Type*} [Fintype S]
variable {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

private lemma sigma_sum_eq_one [DecidableEq S] (s₀ : S) (pA : A s₀ → ℝ) (pB : B s₀ → ℝ)
    (hpA : ∑ i : A s₀, pA i = 1) (hpB : ∑ j : B s₀, pB j = 1) :
    ∑ t : AdmissibleTriplet S A B,
      (if h : t.state = s₀ then pA (h ▸ t.actI) * pB (h ▸ t.actII) else 0) = 1 := by
  rw [sum_admissibleTriplet, Finset.sum_eq_single s₀]
  · have hcongr : (∑ i : A s₀, ∑ j : B s₀,
        (if h : s₀ = s₀ then pA (h ▸ i) * pB (h ▸ j) else 0)) =
        ∑ i : A s₀, ∑ j : B s₀, pA i * pB j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rfl
      · exact absurd rfl h
    rw [hcongr]
    simp_rw [← Finset.mul_sum, hpB, mul_one, hpA]
  · intro s _ hs
    simp [hs]
  · intro h
    exact absurd (Finset.mem_univ s₀) h

/-- Initial step-0 PMF on `AdmissibleTriplet S A B` starting at state `s₀` under behavioral
strategies `(π₁, π₂)`. -/
noncomputable def behavioralInitPMF [DecidableEq S] (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B) :
    PMF (AdmissibleTriplet S A B) :=
  PMF.ofFintype
    (fun t ↦ ENNReal.ofReal
      (if h : t.state = s₀ then
        π₁.prob 0 (initHistory (A := A) (B := B) s₀)
            ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actI)) *
          π₂.prob 0 (initHistory (A := A) (B := B) s₀)
            ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actII))
      else 0))
    (by
      have hnn : ∀ t : AdmissibleTriplet S A B, 0 ≤
          (if h : t.state = s₀ then
            π₁.prob 0 (initHistory (A := A) (B := B) s₀)
                ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actI)) *
              π₂.prob 0 (initHistory (A := A) (B := B) s₀)
                ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actII))
          else 0) := fun t ↦ by
        split_ifs with h
        · exact mul_nonneg (π₁.prob_nonneg 0 _ _) (π₂.prob_nonneg 0 _ _)
        · exact le_rfl
      have hsum :
          (∑ t : AdmissibleTriplet S A B,
            (if h : t.state = s₀ then
              π₁.prob 0 (initHistory (A := A) (B := B) s₀)
                  ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actI)) *
                π₂.prob 0 (initHistory (A := A) (B := B) s₀)
                  ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actII))
            else 0)) = 1 :=
        sigma_sum_eq_one s₀ (fun i ↦ π₁.prob 0 (initHistory s₀) i)
          (fun j ↦ π₂.prob 0 (initHistory s₀) j)
          (π₁.sum_prob 0 (initHistory s₀)) (π₂.sum_prob 0 (initHistory s₀))
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hnn t), hsum, ENNReal.ofReal_one])

theorem behavioralInitPMF_apply [DecidableEq S] (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (t : AdmissibleTriplet S A B) :
    behavioralInitPMF s₀ π₁ π₂ t =
      ENNReal.ofReal
        (if h : t.state = s₀ then
          π₁.prob 0 (initHistory (A := A) (B := B) s₀)
              ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actI)) *
            π₂.prob 0 (initHistory (A := A) (B := B) s₀)
              ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actII))
        else 0) := by rfl

@[simp]
theorem behavioralInitPMF_apply_mk [DecidableEq S] (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (i : A s₀) (j : B s₀) :
    behavioralInitPMF s₀ π₁ π₂ ⟨s₀, i, j⟩ =
      ENNReal.ofReal (π₁.prob 0 (initHistory s₀) i * π₂.prob 0 (initHistory s₀) j) := by
  simp [behavioralInitPMF_apply]

@[simp]
theorem behavioralInitPMF_apply_of_ne [DecidableEq S] (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    {t : AdmissibleTriplet S A B} (ht : t.state ≠ s₀) :
    behavioralInitPMF s₀ π₁ π₂ t = 0 := by
  simp [behavioralInitPMF_apply, ht]

/-- One-step PMF at decision epoch `n + 1` given prior trajectory prefix
`u : Π _ : Iic n, AdmissibleTriplet S A B`. -/
noncomputable def behavioralStepPMF (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (n : ℕ) (u : Π _ : Finset.Iic n, AdmissibleTriplet S A B) :
    PMF (AdmissibleTriplet S A B) :=
  let prev := u ⟨n, Finset.mem_Iic.2 le_rfl⟩
  PMF.ofFintype
    (fun t ↦ ENNReal.ofReal
      (Γ.transitionProb prev.state prev.actI prev.actII t.state *
        π₁.prob (n + 1) (prefixToHistory s₀ n u t.state)
          ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actI) *
        π₂.prob (n + 1) (prefixToHistory s₀ n u t.state)
          ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actII)))
    (by
      have hnn : ∀ t : AdmissibleTriplet S A B, 0 ≤
          Γ.transitionProb prev.state prev.actI prev.actII t.state *
            π₁.prob (n + 1) (prefixToHistory s₀ n u t.state)
              ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actI) *
            π₂.prob (n + 1) (prefixToHistory s₀ n u t.state)
              ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actII) := fun t ↦
        mul_nonneg (mul_nonneg (Γ.transitionProb_nonneg _ _ _ _)
          (π₁.prob_nonneg (n + 1) (prefixToHistory s₀ n u t.state) _))
          (π₂.prob_nonneg (n + 1) (prefixToHistory s₀ n u t.state) _)
      have hsum :
          (∑ t : AdmissibleTriplet S A B,
            Γ.transitionProb prev.state prev.actI prev.actII t.state *
              π₁.prob (n + 1) (prefixToHistory s₀ n u t.state)
                ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actI) *
              π₂.prob (n + 1) (prefixToHistory s₀ n u t.state)
                ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actII)) = 1 := by
        rw [sum_admissibleTriplet]
        have hinner : ∀ s' : S,
            (∑ i : A s', ∑ j : B s',
              Γ.transitionProb prev.state prev.actI prev.actII s' *
                π₁.prob (n + 1) (prefixToHistory s₀ n u s') i *
                π₂.prob (n + 1) (prefixToHistory s₀ n u s') j) =
              Γ.transitionProb prev.state prev.actI prev.actII s' := by
          intro s'
          let q : ℝ := Γ.transitionProb prev.state prev.actI prev.actII s'
          let pA : A s' → ℝ := fun i ↦ π₁.prob (n + 1) (prefixToHistory s₀ n u s') i
          let pB : B s' → ℝ := fun j ↦ π₂.prob (n + 1) (prefixToHistory s₀ n u s') j
          have hpA : ∑ i : A s', pA i = 1 := π₁.sum_prob (n + 1) (prefixToHistory s₀ n u s')
          have hpB : ∑ j : B s', pB j = 1 := π₂.sum_prob (n + 1) (prefixToHistory s₀ n u s')
          calc
            ∑ i : A s', ∑ j : B s', q * pA i * pB j
                = ∑ i : A s', (q * pA i) * ∑ j : B s', pB j :=
                  Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
            _ = q * ∑ i : A s', pA i := by simp_rw [hpB, mul_one, ← Finset.mul_sum]
            _ = q := by rw [hpA, mul_one]
        simpa only [prefixToHistory_currState] using
          (Finset.sum_congr rfl fun s' _ ↦ hinner s').trans (Γ.sum_transitionProb _ _ _)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hnn t), hsum, ENNReal.ofReal_one])

@[simp]
theorem behavioralStepPMF_apply (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (n : ℕ) (u : Π _ : Finset.Iic n, AdmissibleTriplet S A B)
    (t : AdmissibleTriplet S A B) :
    behavioralStepPMF Γ s₀ π₁ π₂ n u t =
      ENNReal.ofReal
        (Γ.transitionProb (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).state
            (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).actI
            (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).actII t.state *
          π₁.prob (n + 1) (prefixToHistory s₀ n u t.state)
            ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actI) *
          π₂.prob (n + 1) (prefixToHistory s₀ n u t.state)
            ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actII)) := by rfl

/-- Markov transition kernel at decision epoch `n` generating `(X_{n+2}, A_{n+2}, B_{n+2})` given
the trajectory up to `n`. -/
noncomputable def behavioralStepKernel (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, AdmissibleTriplet S A B) (AdmissibleTriplet S A B) :=
  Kernel.ofFunOfCountable fun u ↦ (behavioralStepPMF Γ s₀ π₁ π₂ n u).toMeasure

instance instIsMarkovKernel_behavioralStepKernel (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B) (n : ℕ) :
    IsMarkovKernel (behavioralStepKernel Γ s₀ π₁ π₂ n) :=
  ⟨fun u ↦ by
    change IsProbabilityMeasure (behavioralStepPMF Γ s₀ π₁ π₂ n u).toMeasure
    infer_instance⟩

@[simp]
theorem behavioralStepKernel_apply_singleton (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B) (n : ℕ)
    (u : Π _ : Finset.Iic n, AdmissibleTriplet S A B) (t : AdmissibleTriplet S A B) :
    behavioralStepKernel Γ s₀ π₁ π₂ n u {t} = behavioralStepPMF Γ s₀ π₁ π₂ n u t := by
  change (behavioralStepPMF Γ s₀ π₁ π₂ n u).toMeasure {t} = behavioralStepPMF Γ s₀ π₁ π₂ n u t
  exact PMF.toMeasure_apply_singleton _ t (measurableSet_singleton t)

/-- **Unique Ionescu–Tulcea path probability measure** $P_{\pi_1 \pi_2}(\cdot \mid X_1 = s_0)$ on
the infinite trajectory space $\mathbb{N} \to K$ (`main.tex`,
Section 2.2, lines 179–180). -/
noncomputable def behavioralPathMeasure [DecidableEq S] (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B) :
    Measure (ℕ → AdmissibleTriplet S A B) :=
  Kernel.trajMeasure (behavioralInitPMF s₀ π₁ π₂).toMeasure
    (behavioralStepKernel Γ s₀ π₁ π₂)

theorem behavioralPathMeasure_def [DecidableEq S] (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B) :
    Γ.behavioralPathMeasure s₀ π₁ π₂ =
      Kernel.trajMeasure (behavioralInitPMF s₀ π₁ π₂).toMeasure
        (behavioralStepKernel Γ s₀ π₁ π₂) := by rfl

instance instIsProbabilityMeasure_behavioralPathMeasure [DecidableEq S]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B) :
    IsProbabilityMeasure (Γ.behavioralPathMeasure s₀ π₁ π₂) := by
  rw [behavioralPathMeasure_def]
  infer_instance

end PathMeasure

section CoordinateIntegrability

private lemma measurable_admissibleTriplet_fun {S : Type*} {A B : S → Type*}
    {E : Type*} [MeasurableSpace E] (h : AdmissibleTriplet S A B → E) :
    Measurable h :=
  fun _ _ ↦ trivial

private lemma trajMeasure_map_eval_zero {β : Type*} [MeasurableSpace β] (μ₀ : Measure β)
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, β) β) [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ ↦ β) μ₀ κ).map (fun ω ↦ ω 0) = μ₀ := by
  have h0 : (Kernel.trajMeasure (X := fun _ ↦ β) μ₀ κ).map (Preorder.frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ β).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hcomp : (fun ω : ℕ → β ↦ ω 0) =
      (fun u : Π _ : Finset.Iic (0 : ℕ), β ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        Preorder.frestrictLe 0 := rfl
  have hm1 : Measurable (fun u : Π _ : Finset.Iic (0 : ℕ), β ↦
      u ⟨0, Finset.mem_Iic.2 le_rfl⟩) := measurable_pi_apply _
  have hid : (fun u : Π _ : Finset.Iic (0 : ℕ), β ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ β).symm = id := by
    funext b
    simp [MeasurableEquiv.piUnique, Equiv.piUnique]
  rw [hcomp, ← Measure.map_map hm1 (Preorder.measurable_frestrictLe 0), h0,
    Measure.map_map hm1 (MeasurableEquiv.measurable _), hid, Measure.map_id]

private lemma trajMeasure_congr {β : Type*} [MeasurableSpace β]
    {μ₁ μ₂ : Measure β} (hμ : μ₁ = μ₂)
    {κ₁ κ₂ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, β) β}
    [∀ n, IsMarkovKernel (κ₁ n)] [∀ n, IsMarkovKernel (κ₂ n)] (hκ : κ₁ = κ₂) :
    Kernel.trajMeasure (X := fun _ ↦ β) μ₁ κ₁ =
      Kernel.trajMeasure (X := fun _ ↦ β) μ₂ κ₂ := by subst hμ hκ; rfl

private lemma behavioralPathMeasure_eval_zero_eq {S : Type*} [Fintype S] [DecidableEq S]
    {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (t : AdmissibleTriplet S A B) :
    (Γ.behavioralPathMeasure s₀ π₁ π₂) {ω | ω 0 = t} = behavioralInitPMF s₀ π₁ π₂ t := by
  have hpre : {ω : ℕ → AdmissibleTriplet S A B | ω 0 = t} =
      (fun ω : ℕ → AdmissibleTriplet S A B ↦ ω 0) ⁻¹' {t} := rfl
  have hmap0 : (Γ.behavioralPathMeasure s₀ π₁ π₂).map (fun ω ↦ ω 0) =
      (behavioralInitPMF s₀ π₁ π₂).toMeasure := by
    rw [behavioralPathMeasure_def, trajMeasure_map_eval_zero]
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton t),
    hmap0, PMF.toMeasure_apply_singleton _ t (measurableSet_singleton t)]

private lemma behavioralPathMeasure_map_stepPair {S : Type*} [Fintype S] [DecidableEq S]
    {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (k : ℕ) (u : Π _ : Finset.Iic k, AdmissibleTriplet S A B) (t : AdmissibleTriplet S A B) :
    (Γ.behavioralPathMeasure s₀ π₁ π₂)
        ((fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))) ⁻¹' ({u} ×ˢ {t})) =
      (Γ.behavioralPathMeasure s₀ π₁ π₂) (Preorder.frestrictLe k ⁻¹' {u}) *
        behavioralStepPMF Γ s₀ π₁ π₂ k u t := by
  have hpair_meas : Measurable
      (fun ω : ℕ → AdmissibleTriplet S A B ↦ (Preorder.frestrictLe k ω, ω (k + 1))) :=
    (Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
  rw [← Measure.map_apply hpair_meas
      ((measurableSet_singleton u).prod (measurableSet_singleton t)),
    behavioralPathMeasure_def,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := k),
    Measure.compProd_apply_prod (measurableSet_singleton u) (measurableSet_singleton t),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    Measure.map_apply (Preorder.measurable_frestrictLe k) (measurableSet_singleton u),
    behavioralStepKernel_apply_singleton]
  rfl

private lemma measure_eval_eq_sum_prefix {S : Type*} [Fintype S]
    {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (μ : Measure (ℕ → AdmissibleTriplet S A B)) (k : ℕ) (t : AdmissibleTriplet S A B)
    [DecidablePred fun u : Π _ : Finset.Iic k, AdmissibleTriplet S A B ↦
      u ⟨k, Finset.mem_Iic.2 le_rfl⟩ = t] :
    μ {ω | ω k = t} =
      ∑ u ∈ Finset.univ.filter (fun u : Π _ : Finset.Iic k, AdmissibleTriplet S A B ↦
        u ⟨k, Finset.mem_Iic.2 le_rfl⟩ = t),
        μ (Preorder.frestrictLe k ⁻¹' {u}) := by
  have hpart : {ω : ℕ → AdmissibleTriplet S A B | ω k = t} =
      ⋃ u ∈ Finset.univ.filter (fun u : Π _ : Finset.Iic k, AdmissibleTriplet S A B ↦
        u ⟨k, Finset.mem_Iic.2 le_rfl⟩ = t), Preorder.frestrictLe k ⁻¹' ({u} : Set _) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hω ↦ ⟨Preorder.frestrictLe k ω, by simp [hω], rfl⟩,
      fun ⟨u, hu, hpre⟩ ↦ by rw [Finset.mem_filter] at hu; rw [← hu.2, ← hpre]; rfl⟩
  rw [hpart, measure_biUnion_finset]
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)
  · intro u _; exact (measurableSet_singleton u).preimage (Preorder.measurable_frestrictLe k)

private lemma measureReal_eval_eq_sum_prefix {S : Type*} [Fintype S]
    {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (μ : Measure (ℕ → AdmissibleTriplet S A B)) [IsProbabilityMeasure μ]
    (k : ℕ) (t : AdmissibleTriplet S A B)
    [DecidablePred fun u : Π _ : Finset.Iic k, AdmissibleTriplet S A B ↦
      u ⟨k, Finset.mem_Iic.2 le_rfl⟩ = t] :
    μ.real {ω | ω k = t} =
      ∑ u ∈ Finset.univ.filter (fun u : Π _ : Finset.Iic k, AdmissibleTriplet S A B ↦
        u ⟨k, Finset.mem_Iic.2 le_rfl⟩ = t),
        μ.real (Preorder.frestrictLe k ⁻¹' {u}) := by
  simp only [Measure.real, measure_eval_eq_sum_prefix μ k t]
  exact ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _

/-- Express the single-coordinate expectation `∫ ω, h (ω m) ∂μ` under any probability measure `μ`
on trajectories `ℕ → AdmissibleTriplet S A B` as a finite weighted sum over triplets. -/
theorem integral_coord_eq_sum {S : Type*} [Fintype S]
    {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (μ : Measure (ℕ → AdmissibleTriplet S A B)) [IsProbabilityMeasure μ]
    (m : ℕ) (h : AdmissibleTriplet S A B → ℝ) :
    ∫ ω, h (ω m) ∂μ = ∑ t : AdmissibleTriplet S A B, μ.real {ω | ω m = t} * h t := by
  have hmap : (∫ ω, h (ω m) ∂μ) = ∫ t, h t ∂(μ.map fun ω ↦ ω m) := by
    rw [integral_map (measurable_pi_apply m).aemeasurable
      (measurable_admissibleTriplet_fun h).aestronglyMeasurable]
  rw [hmap, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Measure.real, Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton t),
    smul_eq_mul]
  rfl

/-- Express the coordinate expectation `∫ ω, h (ω k) ∂μ` by disaggregating over all trajectory
prefixes `u : Π _ : Finset.Iic k, AdmissibleTriplet S A B`. -/
theorem integral_coord_eq_sum_prefix {S : Type*} [Fintype S]
    {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (μ : Measure (ℕ → AdmissibleTriplet S A B)) [IsProbabilityMeasure μ]
    (k : ℕ) (h : AdmissibleTriplet S A B → ℝ) :
    ∫ ω, h (ω k) ∂μ =
      ∑ u : Π _ : Finset.Iic k, AdmissibleTriplet S A B,
        μ.real (Preorder.frestrictLe k ⁻¹' {u}) * h (u ⟨k, Finset.mem_Iic.2 le_rfl⟩) := by
  let g : (Π _ : Finset.Iic k, AdmissibleTriplet S A B) → ℝ :=
    fun u ↦ h (u ⟨k, Finset.mem_Iic.2 le_rfl⟩)
  have hg_meas : Measurable g :=
    (measurable_admissibleTriplet_fun h).comp (measurable_pi_apply _)
  have hmap : (∫ ω, h (ω k) ∂μ) = ∫ u, g u ∂(μ.map (Preorder.frestrictLe k)) := by
    rw [integral_map (Preorder.measurable_frestrictLe k).aemeasurable
      hg_meas.aestronglyMeasurable]
    rfl
  rw [hmap, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Measure.real,
    Measure.map_apply (Preorder.measurable_frestrictLe k) (measurableSet_singleton u),
    smul_eq_mul]
  rfl

/-- Expectation of any consecutive-epoch pair function `H (ω k) (ω (k + 1))` under
`Γ.behavioralPathMeasure s₀ π₁ π₂`, disaggregated by the step-`k` prefix and one-step kernel
`behavioralStepPMF`. -/
theorem integral_pair_step_eq {S : Type*} [Fintype S] [DecidableEq S]
    {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (k : ℕ) (H : AdmissibleTriplet S A B → AdmissibleTriplet S A B → ℝ) :
    ∫ ω, H (ω k) (ω (k + 1)) ∂(Γ.behavioralPathMeasure s₀ π₁ π₂) =
      ∑ u : Π _ : Finset.Iic k, AdmissibleTriplet S A B,
        ∑ t : AdmissibleTriplet S A B,
          (Γ.behavioralPathMeasure s₀ π₁ π₂).real (Preorder.frestrictLe k ⁻¹' {u}) *
            (behavioralStepPMF Γ s₀ π₁ π₂ k u t).toReal *
            H (u ⟨k, Finset.mem_Iic.2 le_rfl⟩) t := by
  let μ := Γ.behavioralPathMeasure s₀ π₁ π₂
  let stepPair : (ℕ → AdmissibleTriplet S A B) →
      (Π _ : Finset.Iic k, AdmissibleTriplet S A B) × AdmissibleTriplet S A B :=
    fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))
  let G : (Π _ : Finset.Iic k, AdmissibleTriplet S A B) × AdmissibleTriplet S A B → ℝ :=
    fun p ↦ H (p.1 ⟨k, Finset.mem_Iic.2 le_rfl⟩) p.2
  have hpair_meas : Measurable stepPair :=
    (Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
  have hG_meas : Measurable G := fun s _ ↦ (Set.toFinite (G ⁻¹' s)).measurableSet
  have hmap : (∫ ω, H (ω k) (ω (k + 1)) ∂μ) = ∫ p, G p ∂(μ.map stepPair) := by
    rw [integral_map hpair_meas.aemeasurable hG_meas.aestronglyMeasurable]
    rfl
  rw [hmap, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  have hprod : ({(u, t)} : Set
      ((Π _ : Finset.Iic k, AdmissibleTriplet S A B) × AdmissibleTriplet S A B)) =
      ({u} : Set _) ×ˢ ({t} : Set _) := by ext ⟨u', t'⟩; simp
  have hmeas_ut : (μ.map stepPair) {(u, t)} =
      μ (Preorder.frestrictLe k ⁻¹' {u}) * behavioralStepPMF Γ s₀ π₁ π₂ k u t := by
    rw [Measure.map_apply hpair_meas (measurableSet_singleton (u, t)), hprod]
    exact behavioralPathMeasure_map_stepPair Γ s₀ π₁ π₂ k u t
  rw [smul_eq_mul, Measure.real, hmeas_ut, ENNReal.toReal_mul]
  rfl

/-- At decision epoch `0`, the expectation of any state function `F : S → ℝ` under
`Γ.behavioralPathMeasure s₀ π₁ π₂` equals `F s₀`. -/
theorem integral_init_state {S : Type*} [Fintype S] [DecidableEq S]
    {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (F : S → ℝ) :
    ∫ ω, F (ω 0).state ∂(Γ.behavioralPathMeasure s₀ π₁ π₂) = F s₀ := by
  let μ := Γ.behavioralPathMeasure s₀ π₁ π₂
  rw [integral_coord_eq_sum μ 0 (fun t ↦ F t.state)]
  have hterm : ∀ t : AdmissibleTriplet S A B,
      μ.real {ω | ω 0 = t} * F t.state = μ.real {ω | ω 0 = t} * F s₀ := by
    intro t
    by_cases ht : t.state = s₀
    · rw [ht]
    · have hzero : μ {ω | ω 0 = t} = 0 := by
        rw [behavioralPathMeasure_eval_zero_eq, behavioralInitPMF_apply_of_ne s₀ π₁ π₂ ht]
      simp [Measure.real, hzero]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum_one : ∑ t : AdmissibleTriplet S A B, μ.real {ω | ω 0 = t} = 1 := by
    simpa only [mul_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul] using (integral_coord_eq_sum μ 0 (fun _ ↦ 1)).symm
  rw [hsum_one, one_mul]

/-- One-step transition expectation identity for any state observable `F : S → ℝ`:
`E[F (ω (k + 1)).state] = ∑ t, P(ω k = t) * ∑ s', q(s' | t.state, t.actI, t.actII) * F s'`. -/
theorem integral_next_state_eq {S : Type*} [Fintype S] [DecidableEq S]
    {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (k : ℕ) (F : S → ℝ) :
    ∫ ω, F (ω (k + 1)).state ∂(Γ.behavioralPathMeasure s₀ π₁ π₂) =
      ∑ t : AdmissibleTriplet S A B,
        (Γ.behavioralPathMeasure s₀ π₁ π₂).real {ω | ω k = t} *
          ∑ s' : S, Γ.transitionProb t.state t.actI t.actII s' * F s' := by
  classical
  let μ := Γ.behavioralPathMeasure s₀ π₁ π₂
  rw [Γ.integral_pair_step_eq s₀ π₁ π₂ k (fun _ t' ↦ F t'.state)]
  have hinner_u : ∀ u : Π _ : Finset.Iic k, AdmissibleTriplet S A B,
      (∑ t' : AdmissibleTriplet S A B,
        μ.real (Preorder.frestrictLe k ⁻¹' {u}) *
          (behavioralStepPMF Γ s₀ π₁ π₂ k u t').toReal * F t'.state) =
      μ.real (Preorder.frestrictLe k ⁻¹' {u}) *
        ∑ s' : S,
          Γ.transitionProb (u ⟨k, Finset.mem_Iic.2 le_rfl⟩).state
            (u ⟨k, Finset.mem_Iic.2 le_rfl⟩).actI
            (u ⟨k, Finset.mem_Iic.2 le_rfl⟩).actII s' * F s' := by
    intro u
    let prev := u ⟨k, Finset.mem_Iic.2 le_rfl⟩
    rw [sum_admissibleTriplet]
    have hinner_s : ∀ s' : S,
        (∑ i : A s', ∑ j : B s',
          μ.real (Preorder.frestrictLe k ⁻¹' {u}) *
            (behavioralStepPMF Γ s₀ π₁ π₂ k u ⟨s', i, j⟩).toReal * F s') =
        μ.real (Preorder.frestrictLe k ⁻¹' {u}) *
          (Γ.transitionProb prev.state prev.actI prev.actII s' * F s') := by
      intro s'
      let pA : A s' → ℝ := fun i ↦ π₁.prob (k + 1) (prefixToHistory s₀ k u s') i
      let pB : B s' → ℝ := fun j ↦ π₂.prob (k + 1) (prefixToHistory s₀ k u s') j
      have hpA : ∑ i : A s', pA i = 1 := π₁.sum_prob (k + 1) (prefixToHistory s₀ k u s')
      have hpB : ∑ j : B s', pB j = 1 := π₂.sum_prob (k + 1) (prefixToHistory s₀ k u s')
      have hterm_ij : ∀ (i : A s') (j : B s'),
          (behavioralStepPMF Γ s₀ π₁ π₂ k u ⟨s', i, j⟩).toReal =
            Γ.transitionProb prev.state prev.actI prev.actII s' * pA i * pB j := fun i j ↦ by
        rw [behavioralStepPMF_apply]
        exact ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Γ.transitionProb_nonneg _ _ _ _)
          (π₁.prob_nonneg _ _ _)) (π₂.prob_nonneg _ _ _))
      simp_rw [hterm_ij]
      let c : ℝ := μ.real (Preorder.frestrictLe k ⁻¹' {u}) *
        (Γ.transitionProb prev.state prev.actI prev.actII s' * F s')
      calc
        ∑ i : A s', ∑ j : B s',
            μ.real (Preorder.frestrictLe k ⁻¹' {u}) *
              (Γ.transitionProb prev.state prev.actI prev.actII s' * pA i * pB j) * F s'
            = ∑ i : A s', ∑ j : B s', (c * pA i) * pB j :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                dsimp only [c]; ring
        _ = ∑ i : A s', (c * pA i) * ∑ j : B s', pB j :=
              Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
        _ = c * ∑ i : A s', pA i := by simp_rw [hpB, mul_one, ← Finset.mul_sum]
        _ = c := by rw [hpA, mul_one]
    simp_rw [hinner_s, ← Finset.mul_sum]; rfl
  change (∑ u, ∑ t', μ.real (Preorder.frestrictLe k ⁻¹' {u}) *
      (behavioralStepPMF Γ s₀ π₁ π₂ k u t').toReal * F t'.state) = _
  simp_rw [hinner_u]
  let evalK : (Π _ : Finset.Iic k, AdmissibleTriplet S A B) → AdmissibleTriplet S A B :=
    fun u ↦ u ⟨k, Finset.mem_Iic.2 le_rfl⟩
  rw [← Finset.sum_fiberwise Finset.univ evalK]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hconst : ∀ u ∈ Finset.univ.filter (fun u ↦ evalK u = t),
      μ.real (Preorder.frestrictLe k ⁻¹' {u}) *
        (∑ s' : S, Γ.transitionProb (evalK u).state (evalK u).actI (evalK u).actII s' * F s') =
      μ.real (Preorder.frestrictLe k ⁻¹' {u}) *
        (∑ s' : S, Γ.transitionProb t.state t.actI t.actII s' * F s') := fun u hu ↦ by
    rw [(Finset.mem_filter.mp hu).2]
  have hfilt : Finset.univ.filter (fun u ↦ evalK u = t) =
      Finset.univ.filter (fun u : Π _ : Finset.Iic k, AdmissibleTriplet S A B ↦
        u ⟨k, Finset.mem_Iic.2 le_rfl⟩ = t) := by ext u; simp [evalK]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, hfilt,
    ← measureReal_eval_eq_sum_prefix μ k t]

end CoordinateIntegrability

section ExpectationsAndStationary

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

private lemma behavioralPathMeasure_real_eval_succ_eq_zero
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (k : ℕ) (t : AdmissibleTriplet S A B)
    (hstep : ∀ u : Π _ : Finset.Iic k, AdmissibleTriplet S A B,
      behavioralStepPMF Γ s₀ π₁ π₂ k u t = 0) :
    (Γ.behavioralPathMeasure s₀ π₁ π₂).real {ω | ω (k + 1) = t} = 0 := by
  classical
  let μ := Γ.behavioralPathMeasure s₀ π₁ π₂
  let ind : AdmissibleTriplet S A B → ℝ := fun t' ↦ if t' = t then 1 else 0
  have hind : μ.real {ω | ω (k + 1) = t} = ∫ ω, ind (ω (k + 1)) ∂μ := by
    rw [integral_coord_eq_sum μ (k + 1) ind]; simp [ind]
  rw [hind, Γ.integral_pair_step_eq s₀ π₁ π₂ k (fun _ t' ↦ ind t')]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [Finset.sum_eq_single t]
  · simp [ind, hstep u]
  · intro t' _ ht'; simp [ind, ht']
  · intro hmem; exact absurd (Finset.mem_univ t) hmem

/-- Coordinate integrability of any single-epoch observable `h (ω m)` under
`behavioralPathMeasure`. -/
theorem integrable_coordinate (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (h : AdmissibleTriplet S A B → ℝ) (m : ℕ) :
    Integrable (fun ω : ℕ → AdmissibleTriplet S A B ↦ h (ω m))
      (Γ.behavioralPathMeasure s₀ π₁ π₂) := by
  let μ := Γ.behavioralPathMeasure s₀ π₁ π₂
  have hmeas : Measurable (fun ω : ℕ → AdmissibleTriplet S A B ↦ h (ω m)) :=
    (measurable_admissibleTriplet_fun h).comp (measurable_pi_apply m)
  have hne : (Finset.univ : Finset (AdmissibleTriplet S A B)).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hE
    have h0 : μ Set.univ = 0 := by
      have : (Set.univ : Set (ℕ → AdmissibleTriplet S A B)) = ∅ := by
        ext ω; exact (IsEmpty.false (ω 0)).elim
      rw [this, measure_empty]
    exact zero_ne_one (h0.symm.trans (measure_univ : μ Set.univ = 1))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Finset.univ.sup' hne (fun t : AdmissibleTriplet S A B ↦ ‖h t‖))
    (Eventually.of_forall fun ω ↦
      Finset.le_sup' (fun t : AdmissibleTriplet S A B ↦ ‖h t‖) (Finset.mem_univ (ω m)))

/-- Finite-horizon sum integrability under `behavioralPathMeasure`. -/
theorem integrable_sum_range_coordinate (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (h : AdmissibleTriplet S A B → ℝ) (n : ℕ) :
    Integrable (fun ω : ℕ → AdmissibleTriplet S A B ↦ ∑ m ∈ Finset.range n, h (ω m))
      (Γ.behavioralPathMeasure s₀ π₁ π₂) :=
  integrable_finsetSum _ fun m _ ↦ Γ.integrable_coordinate s₀ π₁ π₂ h m

/-- Marginal law of coordinate `m` under `behavioralPathMeasure` for stationary strategies
`(f, g) ∈ F₁ × F₂`:
`P_{f, g}(X_{m+1} = s', A_{m+1} = i, B_{m+1} = j | X₁ = s₀) =
Q^m(f, g)_{s₀, s'} * f(s', i) * g(s', j)`. -/
theorem behavioralPathMeasure_real_eval_stationary (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B)
    (m : ℕ) (t : AdmissibleTriplet S A B) :
    (Γ.behavioralPathMeasure s₀ (f.toBehavioral B) (g.toBehavioral A)).real
        {ω | ω m = t} =
      ((Γ.transitionMatrix f g) ^ m) s₀ t.state * f.prob t.state t.actI *
        g.prob t.state t.actII := by
  classical
  let μ := Γ.behavioralPathMeasure s₀ (f.toBehavioral B) (g.toBehavioral A)
  have hprob : ∀ m : ℕ, ∀ t : AdmissibleTriplet S A B,
      μ {ω | ω m = t} =
        ENNReal.ofReal (((Γ.transitionMatrix f g) ^ m) s₀ t.state *
          f.prob t.state t.actI * g.prob t.state t.actII) := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [show μ {ω | ω 0 = x} = behavioralInitPMF s₀ (f.toBehavioral B) (g.toBehavioral A) x from
        behavioralPathMeasure_eval_zero_eq Γ s₀ (f.toBehavioral B) (g.toBehavioral A) x, pow_zero]
      rcases x with ⟨s', i, j⟩
      by_cases hs : s' = s₀
      · subst hs; rw [Matrix.one_apply_eq, one_mul, behavioralInitPMF_apply_mk]; rfl
      · simp [hs, Ne.symm hs]
    | succ k ih =>
      intro x
      let stepPair : (ℕ → AdmissibleTriplet S A B) →
          (Π _ : Finset.Iic k, AdmissibleTriplet S A B) × AdmissibleTriplet S A B :=
        fun ω ↦ (Preorder.frestrictLe k ω, ω (k + 1))
      have hdisj :
          {ω : ℕ → AdmissibleTriplet S A B | ω (k + 1) = x} =
            ⋃ u : Π _ : Finset.Iic k, AdmissibleTriplet S A B,
              stepPair ⁻¹' (({u} : Set _) ×ˢ ({x} : Set _)) := by
        ext ω
        simp only [stepPair, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_prod,
          Set.mem_singleton_iff]
        exact ⟨fun hω ↦ ⟨Preorder.frestrictLe k ω, rfl, hω⟩, fun ⟨_, _, hω⟩ ↦ hω⟩
      have hpair_meas : Measurable stepPair :=
        (Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
      have hpw : Pairwise (fun u₁ u₂ : Π _ : Finset.Iic k, AdmissibleTriplet S A B ↦
          Disjoint (stepPair ⁻¹' (({u₁} : Set _) ×ˢ ({x} : Set _)))
            (stepPair ⁻¹' (({u₂} : Set _) ×ˢ ({x} : Set _)))) := by
        intro u₁ u₂ hu; rw [Set.disjoint_left]; rintro ω ⟨h1, _⟩ ⟨h2, _⟩
        exact hu (h1.symm.trans h2)
      rw [hdisj, measure_iUnion hpw (fun u ↦
        ((measurableSet_singleton u).prod (measurableSet_singleton x)).preimage hpair_meas)]
      have hterm : ∀ u : Π _ : Finset.Iic k, AdmissibleTriplet S A B,
          μ (stepPair ⁻¹' (({u} : Set _) ×ˢ ({x} : Set _))) =
            μ (Preorder.frestrictLe k ⁻¹' {u}) *
              behavioralStepPMF Γ s₀ (f.toBehavioral B) (g.toBehavioral A) k u x :=
        fun u ↦ behavioralPathMeasure_map_stepPair Γ s₀
          (f.toBehavioral B) (g.toBehavioral A) k u x
      simp_rw [hterm]
      let evalK : (Π _ : Finset.Iic k, AdmissibleTriplet S A B) → AdmissibleTriplet S A B :=
        fun u ↦ u ⟨k, Finset.mem_Iic.2 le_rfl⟩
      rw [tsum_fintype, ← Finset.sum_fiberwise Finset.univ evalK]
      have hfib : ∀ prev : AdmissibleTriplet S A B,
          (∑ u ∈ Finset.univ.filter (fun u ↦ evalK u = prev),
            μ (Preorder.frestrictLe k ⁻¹' {u}) *
              behavioralStepPMF Γ s₀ (f.toBehavioral B) (g.toBehavioral A) k u x) =
            μ {ω | ω k = prev} *
              ENNReal.ofReal (Γ.transitionProb prev.state prev.actI prev.actII x.state *
                f.prob x.state x.actI * g.prob x.state x.actII) := by
        intro prev
        have hconst : ∀ u ∈ Finset.univ.filter (fun u ↦ evalK u = prev),
            behavioralStepPMF Γ s₀ (f.toBehavioral B) (g.toBehavioral A) k u x =
              ENNReal.ofReal (Γ.transitionProb prev.state prev.actI prev.actII x.state *
                f.prob x.state x.actI * g.prob x.state x.actII) := by
          intro u hu
          have hprev : u ⟨k, Finset.mem_Iic.2 le_rfl⟩ = prev := (Finset.mem_filter.mp hu).2
          rw [behavioralStepPMF_apply, hprev,
            StationaryStrategyI.toBehavioral_prob, StationaryStrategyII.toBehavioral_prob]
          rfl
        have hfilt : Finset.univ.filter (fun u ↦ evalK u = prev) =
            Finset.univ.filter (fun u : Π _ : Finset.Iic k, AdmissibleTriplet S A B ↦
              u ⟨k, Finset.mem_Iic.2 le_rfl⟩ = prev) := by ext u; simp [evalK]
        rw [Finset.sum_congr rfl fun u hu ↦ by rw [hconst u hu], ← Finset.sum_mul, hfilt,
          ← measure_eval_eq_sum_prefix μ k prev]
      simp_rw [hfib, ih]
      have hnn_ih : ∀ prev : AdmissibleTriplet S A B,
          0 ≤ ((Γ.transitionMatrix f g) ^ k) s₀ prev.state *
            f.prob prev.state prev.actI * g.prob prev.state prev.actII := fun prev ↦
        mul_nonneg (mul_nonneg
          (((Γ.isStochasticMatrix_transitionMatrix f g).pow k).nonneg s₀ prev.state)
          (f.prob_nonneg _ _)) (g.prob_nonneg _ _)
      have hnn_step : ∀ prev : AdmissibleTriplet S A B,
          0 ≤ Γ.transitionProb prev.state prev.actI prev.actII x.state *
            f.prob x.state x.actI * g.prob x.state x.actII := fun prev ↦
        mul_nonneg (mul_nonneg (Γ.transitionProb_nonneg _ _ _ _)
          (f.prob_nonneg _ _)) (g.prob_nonneg _ _)
      rw [Finset.sum_congr rfl fun prev _ ↦ (ENNReal.ofReal_mul (hnn_ih prev)).symm,
        ← ENNReal.ofReal_sum_of_nonneg (fun prev _ ↦ mul_nonneg (hnn_ih prev) (hnn_step prev))]
      congr 1
      rw [sum_admissibleTriplet]
      have hinner : ∀ s' : S,
          (∑ i : A s', ∑ j : B s',
            (((Γ.transitionMatrix f g) ^ k) s₀ s' * f.prob s' i * g.prob s' j) *
              (Γ.transitionProb s' i j x.state *
                f.prob x.state x.actI * g.prob x.state x.actII)) =
            (((Γ.transitionMatrix f g) ^ k) s₀ s' * Γ.transitionMatrix f g s' x.state) *
              (f.prob x.state x.actI * g.prob x.state x.actII) := by
        intro s'
        rw [FiniteSemiMarkovGame.transitionMatrix_apply]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [Finset.sum_congr rfl fun s' _ ↦ hinner s', ← Finset.sum_mul,
        ← _root_.Matrix.mul_apply, ← pow_succ, mul_assoc]
  rw [Measure.real, hprob m t, ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg
    (((Γ.isStochasticMatrix_transitionMatrix f g).pow m).nonneg s₀ t.state)
    (f.prob_nonneg _ _)) (g.prob_nonneg _ _)

/-- Pure left-strategy support nullification: if Player I plays pure stationary strategy `f₀`,
any triplet `t` with `t.actI ≠ f₀ t.state` has probability `0` at every epoch `m`. -/
theorem behavioralPathMeasure_real_eval_eq_zero_of_pure_left
    [∀ s, DecidableEq (A s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (f₀ : PureStationaryStrategyI S A) (π₂ : BehavioralStrategyII S A B)
    (m : ℕ) {t : AdmissibleTriplet S A B} (ht : t.actI ≠ f₀ t.state) :
    (Γ.behavioralPathMeasure s₀
      ((PureStationaryStrategyI.toStationary f₀).toBehavioral B) π₂).real
        {ω | ω m = t} = 0 := by
  cases m with
  | zero =>
    have hzero : (Γ.behavioralPathMeasure s₀
        ((PureStationaryStrategyI.toStationary f₀).toBehavioral B) π₂) {ω | ω 0 = t} = 0 := by
      rw [behavioralPathMeasure_eval_zero_eq]
      rcases t with ⟨s', i, j⟩
      by_cases hs : s' = s₀
      · subst hs
        rw [behavioralInitPMF_apply_mk, ENNReal.ofReal_eq_zero]
        have hp : ((PureStationaryStrategyI.toStationary f₀).toBehavioral B).prob 0
            (initHistory (A := A) (B := B) s')
            ((initHistory_currState (A := A) (B := B) s').symm ▸ i) = 0 := by
          rw [StationaryStrategyI.toBehavioral_prob, PureStationaryStrategyI.toStationary_prob,
            ite_eq_right_iff]
          intro heq; exact absurd (by change i = f₀ s' at heq; exact heq) ht
        exact (mul_eq_zero_of_left hp _).le
      · exact behavioralInitPMF_apply_of_ne s₀ _ π₂ hs
    rw [Measure.real, hzero, ENNReal.toReal_zero]
  | succ k =>
    refine behavioralPathMeasure_real_eval_succ_eq_zero Γ s₀ _ π₂ k t fun u ↦ ?_
    rw [behavioralStepPMF_apply]
    have hp : ((PureStationaryStrategyI.toStationary f₀).toBehavioral B).prob (k + 1)
        (prefixToHistory s₀ k u t.state)
        ((prefixToHistory_currState s₀ k u t.state).symm ▸ t.actI) = 0 := by
      rw [StationaryStrategyI.toBehavioral_prob, PureStationaryStrategyI.toStationary_prob,
        ite_eq_right_iff]
      intro heq; exact absurd (by change t.actI = f₀ t.state at heq; exact heq) ht
    rw [hp, mul_zero, zero_mul, ENNReal.ofReal_zero]

/-- Pure right-strategy support nullification: if Player II plays pure stationary strategy `g₀`,
any triplet `t` with `t.actII ≠ g₀ t.state` has probability `0` at every epoch `m`. -/
theorem behavioralPathMeasure_real_eval_eq_zero_of_pure_right
    [∀ s, DecidableEq (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (g₀ : PureStationaryStrategyII S B)
    (m : ℕ) {t : AdmissibleTriplet S A B} (ht : t.actII ≠ g₀ t.state) :
    (Γ.behavioralPathMeasure s₀ π₁
      ((PureStationaryStrategyII.toStationary g₀).toBehavioral A)).real
        {ω | ω m = t} = 0 := by
  cases m with
  | zero =>
    have hzero : (Γ.behavioralPathMeasure s₀ π₁
        ((PureStationaryStrategyII.toStationary g₀).toBehavioral A)) {ω | ω 0 = t} = 0 := by
      rw [behavioralPathMeasure_eval_zero_eq]
      rcases t with ⟨s', i, j⟩
      by_cases hs : s' = s₀
      · subst hs
        rw [behavioralInitPMF_apply_mk, ENNReal.ofReal_eq_zero]
        have hp : ((PureStationaryStrategyII.toStationary g₀).toBehavioral A).prob 0
            (initHistory (A := A) (B := B) s')
            ((initHistory_currState (A := A) (B := B) s').symm ▸ j) = 0 := by
          rw [StationaryStrategyII.toBehavioral_prob, PureStationaryStrategyII.toStationary_prob,
            ite_eq_right_iff]
          intro heq; exact absurd (by change j = g₀ s' at heq; exact heq) ht
        exact (mul_eq_zero_of_right _ hp).le
      · exact behavioralInitPMF_apply_of_ne s₀ π₁ _ hs
    rw [Measure.real, hzero, ENNReal.toReal_zero]
  | succ k =>
    refine behavioralPathMeasure_real_eval_succ_eq_zero Γ s₀ π₁ _ k t fun u ↦ ?_
    rw [behavioralStepPMF_apply]
    have hp : ((PureStationaryStrategyII.toStationary g₀).toBehavioral A).prob (k + 1)
        (prefixToHistory s₀ k u t.state)
        ((prefixToHistory_currState s₀ k u t.state).symm ▸ t.actII) = 0 := by
      rw [StationaryStrategyII.toBehavioral_prob, PureStationaryStrategyII.toStationary_prob,
        ite_eq_right_iff]
      intro heq; exact absurd (by change t.actII = g₀ t.state at heq; exact heq) ht
    rw [hp, mul_zero, ENNReal.ofReal_zero]

/-- Semi-stationary path measure collapse for Player I: starting from initial state `s₀`,
the path measure under `fstar.toSemiMarkov.toBehavioral B` equals that under the stationary
strategy `(fstar s₀).toBehavioral B`. -/
theorem behavioralPathMeasure_semiStationary_left (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (fstar : SemiStationaryStrategyI S A) (π₂ : BehavioralStrategyII S A B) :
    Γ.behavioralPathMeasure s₀ (fstar.toSemiMarkov.toBehavioral B) π₂ =
      Γ.behavioralPathMeasure s₀ ((fstar s₀).toBehavioral B) π₂ := by
  have hinit : behavioralInitPMF s₀ (fstar.toSemiMarkov.toBehavioral B) π₂ =
      behavioralInitPMF s₀ ((fstar s₀).toBehavioral B) π₂ := by
    ext t; simp only [behavioralInitPMF_apply]
    split_ifs with h
    · rw [show (fstar.toSemiMarkov.toBehavioral B).prob 0 (initHistory (A := A) (B := B) s₀)
          ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actI)) =
          ((fstar s₀).toBehavioral B).prob 0 (initHistory (A := A) (B := B) s₀)
            ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actI)) by
        rw [SemiMarkovStrategyI.toBehavioral_prob, SemiStationaryStrategyI.toSemiMarkov_prob,
          StationaryStrategyI.toBehavioral_prob, initHistory_initState]]
    · rfl
  have hstep : behavioralStepKernel Γ s₀ (fstar.toSemiMarkov.toBehavioral B) π₂ =
      behavioralStepKernel Γ s₀ ((fstar s₀).toBehavioral B) π₂ := by
    funext n
    refine congrArg
      (fun F : (Π _ : Finset.Iic n, AdmissibleTriplet S A B) → PMF (AdmissibleTriplet S A B) ↦
        Kernel.ofFunOfCountable fun u ↦ (F u).toMeasure) (funext fun u ↦ ?_)
    ext t
    rw [behavioralStepPMF_apply, behavioralStepPMF_apply,
      show (fstar.toSemiMarkov.toBehavioral B).prob (n + 1) (prefixToHistory s₀ n u t.state)
          ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actI) =
          ((fstar s₀).toBehavioral B).prob (n + 1) (prefixToHistory s₀ n u t.state)
            ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actI) by
        rw [SemiMarkovStrategyI.toBehavioral_prob, SemiStationaryStrategyI.toSemiMarkov_prob,
          StationaryStrategyI.toBehavioral_prob, prefixToHistory_initState]]
  rw [behavioralPathMeasure_def, behavioralPathMeasure_def]
  exact trajMeasure_congr (congrArg PMF.toMeasure hinit) hstep

/-- Semi-stationary path measure collapse for Player II: starting from initial state `s₀`,
the path measure under `gstar.toSemiMarkov.toBehavioral A` equals that under the stationary
strategy `(gstar s₀).toBehavioral A`. -/
theorem behavioralPathMeasure_semiStationary_right (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (gstar : SemiStationaryStrategyII S B) :
    Γ.behavioralPathMeasure s₀ π₁ (gstar.toSemiMarkov.toBehavioral A) =
      Γ.behavioralPathMeasure s₀ π₁ ((gstar s₀).toBehavioral A) := by
  have hinit : behavioralInitPMF s₀ π₁ (gstar.toSemiMarkov.toBehavioral A) =
      behavioralInitPMF s₀ π₁ ((gstar s₀).toBehavioral A) := by
    ext t; simp only [behavioralInitPMF_apply]
    split_ifs with h
    · rw [show (gstar.toSemiMarkov.toBehavioral A).prob 0 (initHistory (A := A) (B := B) s₀)
          ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actII)) =
          ((gstar s₀).toBehavioral A).prob 0 (initHistory (A := A) (B := B) s₀)
            ((initHistory_currState (A := A) (B := B) s₀).symm ▸ (h ▸ t.actII)) by
        rw [SemiMarkovStrategyII.toBehavioral_prob, SemiStationaryStrategyII.toSemiMarkov_prob,
          StationaryStrategyII.toBehavioral_prob, initHistory_initState]]
    · rfl
  have hstep : behavioralStepKernel Γ s₀ π₁ (gstar.toSemiMarkov.toBehavioral A) =
      behavioralStepKernel Γ s₀ π₁ ((gstar s₀).toBehavioral A) := by
    funext n
    refine congrArg
      (fun F : (Π _ : Finset.Iic n, AdmissibleTriplet S A B) → PMF (AdmissibleTriplet S A B) ↦
        Kernel.ofFunOfCountable fun u ↦ (F u).toMeasure) (funext fun u ↦ ?_)
    ext t
    rw [behavioralStepPMF_apply, behavioralStepPMF_apply,
      show (gstar.toSemiMarkov.toBehavioral A).prob (n + 1) (prefixToHistory s₀ n u t.state)
          ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actII) =
          ((gstar s₀).toBehavioral A).prob (n + 1) (prefixToHistory s₀ n u t.state)
            ((prefixToHistory_currState s₀ n u t.state).symm ▸ t.actII) by
        rw [SemiMarkovStrategyII.toBehavioral_prob, SemiStationaryStrategyII.toSemiMarkov_prob,
          StationaryStrategyII.toBehavioral_prob, prefixToHistory_initState]]
  rw [behavioralPathMeasure_def, behavioralPathMeasure_def]
  exact trajMeasure_congr (congrArg PMF.toMeasure hinit) hstep

/-- Coordinate expected reward at decision epoch `m` under stationary strategies equals
`Γ.epochReward f g m s₀` (`main.tex`, lines 194–198). -/
theorem integral_reward_stationary (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (m : ℕ) :
    ∫ ω, Γ.reward (ω m).state (ω m).actI (ω m).actII
        ∂(Γ.behavioralPathMeasure s₀ (f.toBehavioral B) (g.toBehavioral A)) =
      Γ.epochReward f g m s₀ := by
  rw [integral_coord_eq_sum _ m (fun t ↦ Γ.reward t.state t.actI t.actII)]
  simp_rw [behavioralPathMeasure_real_eval_stationary]
  rw [sum_admissibleTriplet]
  have hinner : ∀ s' : S,
      (∑ i : A s', ∑ j : B s',
        (((Γ.transitionMatrix f g) ^ m) s₀ s' * f.prob s' i * g.prob s' j) *
          Γ.reward s' i j) =
        ((Γ.transitionMatrix f g) ^ m) s₀ s' * Γ.stationaryReward f g s' := fun s' ↦ by
    rw [FiniteSemiMarkovGame.stationaryReward_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner]; rw [FiniteSemiMarkovGame.epochReward_apply]; rfl

/-- Coordinate expected sojourn time at decision epoch `m` under stationary strategies equals
`Γ.epochSojourn f g m s₀` (`main.tex`, lines 200–204). -/
theorem integral_sojourn_stationary (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) (m : ℕ) :
    ∫ ω, Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII
        ∂(Γ.behavioralPathMeasure s₀ (f.toBehavioral B) (g.toBehavioral A)) =
      Γ.epochSojourn f g m s₀ := by
  rw [integral_coord_eq_sum _ m (fun t ↦ Γ.expectedSojourn t.state t.actI t.actII)]
  simp_rw [behavioralPathMeasure_real_eval_stationary]
  rw [sum_admissibleTriplet]
  have hinner : ∀ s' : S,
      (∑ i : A s', ∑ j : B s',
        (((Γ.transitionMatrix f g) ^ m) s₀ s' * f.prob s' i * g.prob s' j) *
          Γ.expectedSojourn s' i j) =
        ((Γ.transitionMatrix f g) ^ m) s₀ s' * Γ.stationarySojourn f g s' := fun s' ↦ by
    rw [FiniteSemiMarkovGame.stationarySojourn_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hinner]; rw [FiniteSemiMarkovGame.epochSojourn_apply]; rfl

/-- **Behavioral limiting ratio average (undiscounted) payoff** (`main.tex`, line 181):
$$\phi(s_0, \pi_1, \pi_2) = \liminf_{n \to \infty}
  \frac{\mathbb{E}_{\pi_1 \pi_2}[\sum_{m=1}^n r(X_m, A_m, B_m) \mid X_1 = s_0]}
  {\mathbb{E}_{\pi_1 \pi_2}[\sum_{m=1}^n \bar{\tau}(X_m, A_m, B_m) \mid X_1 = s_0]}.$$ -/
noncomputable def behavioralPayoff (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B) : ℝ :=
  liminf
    (fun n : ℕ ↦
      (∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII)
          ∂(Γ.behavioralPathMeasure s₀ π₁ π₂)) /
        (∫ ω, (∑ m ∈ Finset.range n, Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII)
          ∂(Γ.behavioralPathMeasure s₀ π₁ π₂)))
    atTop

theorem behavioralPayoff_def (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B) :
    Γ.behavioralPayoff s₀ π₁ π₂ =
      liminf
        (fun n : ℕ ↦
          (∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII)
              ∂(Γ.behavioralPathMeasure s₀ π₁ π₂)) /
            (∫ ω, (∑ m ∈ Finset.range n,
                Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII)
              ∂(Γ.behavioralPathMeasure s₀ π₁ π₂)))
        atTop := by rfl

/-- Semi-stationary payoff collapse for Player I: starting from initial state `s₀`, the
behavioral payoff under `fstar.toSemiMarkov.toBehavioral B` equals that under
`(fstar s₀).toBehavioral B`. -/
theorem behavioralPayoff_semiStationary_left (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (fstar : SemiStationaryStrategyI S A) (π₂ : BehavioralStrategyII S A B) :
    Γ.behavioralPayoff s₀ (fstar.toSemiMarkov.toBehavioral B) π₂ =
      Γ.behavioralPayoff s₀ ((fstar s₀).toBehavioral B) π₂ := by
  rw [behavioralPayoff_def, behavioralPayoff_def, behavioralPathMeasure_semiStationary_left]

/-- Semi-stationary payoff collapse for Player II: starting from initial state `s₀`, the
behavioral payoff under `gstar.toSemiMarkov.toBehavioral A` equals that under
`(gstar s₀).toBehavioral A`. -/
theorem behavioralPayoff_semiStationary_right (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (gstar : SemiStationaryStrategyII S B) :
    Γ.behavioralPayoff s₀ π₁ (gstar.toSemiMarkov.toBehavioral A) =
      Γ.behavioralPayoff s₀ π₁ ((gstar s₀).toBehavioral A) := by
  rw [behavioralPayoff_def, behavioralPayoff_def, behavioralPathMeasure_semiStationary_right]

/-- On any stationary strategy pair `(f, g) ∈ F₁ × F₂`, the Ionescu–Tulcea behavioral payoff
`Γ.behavioralPayoff s₀ (f.toBehavioral B) (g.toBehavioral A)` coincides identically with
`Γ.limitingRatioPayoff f g s₀`. -/
theorem behavioralPayoff_eq_limitingRatioPayoff (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) :
    Γ.behavioralPayoff s₀ (f.toBehavioral B) (g.toBehavioral A) =
      Γ.limitingRatioPayoff f g s₀ := by
  rw [behavioralPayoff_def, FiniteSemiMarkovGame.limitingRatioPayoff_def]
  have hr_sum : ∀ n : ℕ,
      (∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII)
          ∂(Γ.behavioralPathMeasure s₀ (f.toBehavioral B) (g.toBehavioral A))) =
        ∑ m ∈ Finset.range n, Γ.epochReward f g m s₀ := fun n ↦ by
    rw [integral_finsetSum _ fun m _ ↦
      Γ.integrable_coordinate s₀ (f.toBehavioral B) (g.toBehavioral A)
        (fun t ↦ Γ.reward t.state t.actI t.actII) m]
    exact Finset.sum_congr rfl fun m _ ↦ Γ.integral_reward_stationary s₀ f g m
  have ht_sum : ∀ n : ℕ,
      (∫ ω, (∑ m ∈ Finset.range n, Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII)
          ∂(Γ.behavioralPathMeasure s₀ (f.toBehavioral B) (g.toBehavioral A))) =
        ∑ m ∈ Finset.range n, Γ.epochSojourn f g m s₀ := fun n ↦ by
    rw [integral_finsetSum _ fun m _ ↦
      Γ.integrable_coordinate s₀ (f.toBehavioral B) (g.toBehavioral A)
        (fun t ↦ Γ.expectedSojourn t.state t.actI t.actII) m]
    exact Finset.sum_congr rfl fun m _ ↦ Γ.integral_sojourn_stationary s₀ f g m
  simp_rw [hr_sum, ht_sum]

/-- On any stationary strategy pair `(f, g) ∈ F₁ × F₂`, the Ionescu–Tulcea behavioral payoff
equals the Cesàro ratio formula `Γ.cesaroRatioPayoff f g s₀`. -/
theorem behavioralPayoff_eq_cesaroRatioPayoff (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (f : StationaryStrategyI S A) (g : StationaryStrategyII S B) :
    Γ.behavioralPayoff s₀ (f.toBehavioral B) (g.toBehavioral A) =
      Γ.cesaroRatioPayoff f g s₀ :=
  (Γ.behavioralPayoff_eq_limitingRatioPayoff s₀ f g).trans
    (Γ.limitingRatioPayoff_eq_cesaroRatioPayoff f g s₀)

/-- Uniform upper and lower bounds on `Γ.behavioralPayoff s₀ π₁ π₂` over all behavioral
strategies `Π₁ × Π₂`. -/
theorem abs_behavioralPayoff_le [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B),
        |Γ.behavioralPayoff s₀ π₁ π₂| ≤ C := by
  have hneK : (Finset.univ : Finset (AdmissibleTriplet S A B)).Nonempty :=
    ⟨⟨s₀, Classical.arbitrary (A s₀), Classical.arbitrary (B s₀)⟩, Finset.mem_univ _⟩
  let Rmax : ℝ := Finset.univ.sup' hneK fun t ↦ |Γ.reward t.state t.actI t.actII|
  let τmin : ℝ := Finset.univ.inf' hneK fun t ↦ Γ.expectedSojourn t.state t.actI t.actII
  have hτmin_pos : 0 < τmin := by
    obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_inf' hneK
      (fun t : AdmissibleTriplet S A B ↦ Γ.expectedSojourn t.state t.actI t.actII)
    dsimp only [τmin]
    rw [ht₀]
    exact Γ.expectedSojourn_pos t₀.state t₀.actI t₀.actII
  have hRmax_nn : 0 ≤ Rmax :=
    (abs_nonneg _).trans (Finset.le_sup' (fun t : AdmissibleTriplet S A B ↦
      |Γ.reward t.state t.actI t.actII|) (Finset.mem_univ hneK.choose))
  refine ⟨Rmax / τmin, div_nonneg hRmax_nn hτmin_pos.le, fun π₁ π₂ ↦ ?_⟩
  let μ := Γ.behavioralPathMeasure s₀ π₁ π₂
  let ratio : ℕ → ℝ := fun n ↦
    (∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ) /
      (∫ ω, (∑ m ∈ Finset.range n, Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ)
  have hbound_n : ∀ n : ℕ, 1 ≤ n → |ratio n| ≤ Rmax / τmin := by
    intro n hn
    have hr_le :
        |∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ| ≤
          (n : ℝ) * Rmax := by
      calc
        |∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ|
            ≤ ∫ ω, |∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII| ∂μ :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _ω : ℕ → AdmissibleTriplet S A B, ((n : ℝ) * Rmax) ∂μ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                (integrable_const _) (Eventually.of_forall fun ω ↦ ?_)
              calc
                |∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII|
                    ≤ ∑ m ∈ Finset.range n, |Γ.reward (ω m).state (ω m).actI (ω m).actII| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _m ∈ Finset.range n, Rmax := Finset.sum_le_sum fun m _ ↦
                    Finset.le_sup' (fun t : AdmissibleTriplet S A B ↦
                      |Γ.reward t.state t.actI t.actII|) (Finset.mem_univ (ω m))
                _ = (n : ℝ) * Rmax := by simp [nsmul_eq_mul]
        _ = (n : ℝ) * Rmax := by simp
    have ht_ge :
        (n : ℝ) * τmin ≤
          ∫ ω, (∑ m ∈ Finset.range n,
            Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ := by
      have hconst : (n : ℝ) * τmin =
          ∫ _ω : ℕ → AdmissibleTriplet S A B, ((n : ℝ) * τmin) ∂μ := by simp
      rw [hconst]
      refine integral_mono (integrable_const _)
        (Γ.integrable_sum_range_coordinate s₀ π₁ π₂
          (fun t ↦ Γ.expectedSojourn t.state t.actI t.actII) n) fun ω ↦ ?_
      calc
        (n : ℝ) * τmin = ∑ _m ∈ Finset.range n, τmin := by simp [nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range n, Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII :=
              Finset.sum_le_sum fun m _ ↦ Finset.inf'_le (fun t : AdmissibleTriplet S A B ↦
                Γ.expectedSojourn t.state t.actI t.actII) (Finset.mem_univ (ω m))
    have hden_pos :
        0 < ∫ ω, (∑ m ∈ Finset.range n,
            Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) hτmin_pos) ht_ge
    dsimp only [ratio]
    rw [abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hτmin_pos]
    calc
      |∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ| * τmin
          ≤ ((n : ℝ) * Rmax) * τmin := mul_le_mul_of_nonneg_right hr_le hτmin_pos.le
      _ = Rmax * ((n : ℝ) * τmin) := by ring
      _ ≤ Rmax * ∫ ω, (∑ m ∈ Finset.range n,
            Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ :=
            mul_le_mul_of_nonneg_left ht_ge hRmax_nn
  have hev_le : ∀ᶠ n in atTop, ratio n ≤ Rmax / τmin := by
    filter_upwards [eventually_ge_atTop 1] with n hn; exact (le_abs_self _).trans (hbound_n n hn)
  have hev_ge : ∀ᶠ n in atTop, -(Rmax / τmin) ≤ ratio n := by
    filter_upwards [eventually_ge_atTop 1] with n hn; exact (abs_le.mp (hbound_n n hn)).1
  rw [behavioralPayoff_def, abs_le]
  exact ⟨le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hev_le) hev_ge,
    liminf_le_of_frequently_le hev_le.frequently ⟨-(Rmax / τmin), hev_ge⟩⟩

/-- **Definition 3 — Value vector over all behavioral strategies $\Pi_1 \times \Pi_2$**
(`main.tex`, lines 222–223):
$\sup_{\pi_1 \in \Pi_1} \inf_{\pi_2 \in \Pi_2} \phi(s, \pi_1, \pi_2) = v(s) =
\inf_{\pi_2 \in \Pi_2} \sup_{\pi_1 \in \Pi_1} \phi(s, \pi_1, \pi_2)$ for all $s \in S$. -/
def IsBehavioralValueVector (Γ : FiniteSemiMarkovGame S A B) (v : S → ℝ) : Prop :=
  ∀ s : S,
    (sSup (Set.range fun π₁ : BehavioralStrategyI S A B ↦
      sInf (Set.range fun π₂ : BehavioralStrategyII S A B ↦ Γ.behavioralPayoff s π₁ π₂)) = v s) ∧
    (v s = sInf (Set.range fun π₂ : BehavioralStrategyII S A B ↦
      sSup (Set.range fun π₁ : BehavioralStrategyI S A B ↦ Γ.behavioralPayoff s π₁ π₂)))

theorem isBehavioralValueVector_def (Γ : FiniteSemiMarkovGame S A B) (v : S → ℝ) :
    Γ.IsBehavioralValueVector v =
      (∀ s : S,
        (sSup (Set.range fun π₁ : BehavioralStrategyI S A B ↦
          sInf (Set.range fun π₂ : BehavioralStrategyII S A B ↦
            Γ.behavioralPayoff s π₁ π₂)) = v s) ∧
        (v s = sInf (Set.range fun π₂ : BehavioralStrategyII S A B ↦
          sSup (Set.range fun π₁ : BehavioralStrategyI S A B ↦
            Γ.behavioralPayoff s π₁ π₂)))) := by rfl

/-- **Definition 3 — Optimal strategy pair over all behavioral strategies $\Pi_1 \times \Pi_2$**
(`main.tex`, line 223):
$\phi(s, \pi_1^*, \pi_2) \ge v(s) \ge \phi(s, \pi_1, \pi_2^*)$ for all $s \in S$ and all
$(\pi_1, \pi_2) \in \Pi_1 \times \Pi_2$. -/
def IsBehavioralOptimalPair (Γ : FiniteSemiMarkovGame S A B)
    (π₁star : BehavioralStrategyI S A B) (π₂star : BehavioralStrategyII S A B)
    (v : S → ℝ) : Prop :=
  ∀ s : S,
    (∀ π₂ : BehavioralStrategyII S A B, v s ≤ Γ.behavioralPayoff s π₁star π₂) ∧
    (∀ π₁ : BehavioralStrategyI S A B, Γ.behavioralPayoff s π₁ π₂star ≤ v s)

theorem isBehavioralOptimalPair_def (Γ : FiniteSemiMarkovGame S A B)
    (π₁star : BehavioralStrategyI S A B) (π₂star : BehavioralStrategyII S A B)
    (v : S → ℝ) :
    Γ.IsBehavioralOptimalPair π₁star π₂star v =
      (∀ s : S,
        (∀ π₂ : BehavioralStrategyII S A B, v s ≤ Γ.behavioralPayoff s π₁star π₂) ∧
        (∀ π₁ : BehavioralStrategyI S A B, Γ.behavioralPayoff s π₁ π₂star ≤ v s)) := by rfl

/-- Any behavioral optimal pair `(π₁*, π₂*)` with value vector `v` certifies that `v` is the
minimax = maximin game value over all behavioral strategies `Π₁ × Π₂`. -/
theorem isBehavioralValueVector_of_isBehavioralOptimalPair
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    {Γ : FiniteSemiMarkovGame S A B}
    {π₁star : BehavioralStrategyI S A B} {π₂star : BehavioralStrategyII S A B}
    {v : S → ℝ} (hopt : Γ.IsBehavioralOptimalPair π₁star π₂star v) :
    Γ.IsBehavioralValueVector v := by
  intro s
  obtain ⟨C, _, hC⟩ := Γ.abs_behavioralPayoff_le s
  have hbdd_inf : ∀ π₁, BddBelow (Set.range fun π₂ ↦ Γ.behavioralPayoff s π₁ π₂) := fun π₁ ↦
    ⟨-C, by rintro _ ⟨π₂, rfl⟩; exact (abs_le.mp (hC π₁ π₂)).1⟩
  have hbdd_sup : ∀ π₂, BddAbove (Set.range fun π₁ ↦ Γ.behavioralPayoff s π₁ π₂) := fun π₂ ↦
    ⟨C, by rintro _ ⟨π₁, rfl⟩; exact (abs_le.mp (hC π₁ π₂)).2⟩
  have hlow_le : sSup (Set.range fun π₁ ↦ sInf (Set.range fun π₂ ↦ Γ.behavioralPayoff s π₁ π₂)) ≤
      sInf (Set.range fun π₂ ↦ sSup (Set.range fun π₁ ↦ Γ.behavioralPayoff s π₁ π₂)) := by
    refine csSup_le ⟨_, ⟨π₁star, rfl⟩⟩ ?_; rintro _ ⟨π₁, rfl⟩
    refine le_csInf ⟨_, ⟨π₂star, rfl⟩⟩ ?_; rintro _ ⟨π₂, rfl⟩
    exact (csInf_le (hbdd_inf π₁) ⟨π₂, rfl⟩).trans (le_csSup (hbdd_sup π₂) ⟨π₁, rfl⟩)
  have hv_le_sup : v s ≤
      sSup (Set.range fun π₁ ↦ sInf (Set.range fun π₂ ↦ Γ.behavioralPayoff s π₁ π₂)) := by
    calc v s
        ≤ sInf (Set.range fun π₂ ↦ Γ.behavioralPayoff s π₁star π₂) := by
          refine le_csInf ⟨_, ⟨π₂star, rfl⟩⟩ ?_
          rintro _ ⟨π₂, rfl⟩; exact (hopt s).1 π₂
      _ ≤ sSup (Set.range fun π₁ ↦ sInf (Set.range fun π₂ ↦ Γ.behavioralPayoff s π₁ π₂)) := by
          refine le_csSup ⟨C, ?_⟩ ⟨π₁star, rfl⟩
          rintro _ ⟨π₁, rfl⟩
          exact (csInf_le (hbdd_inf π₁) ⟨π₂star, rfl⟩).trans (abs_le.mp (hC π₁ π₂star)).2
  have hinf_le_v :
      sInf (Set.range fun π₂ ↦ sSup (Set.range fun π₁ ↦ Γ.behavioralPayoff s π₁ π₂)) ≤ v s := by
    calc sInf (Set.range fun π₂ ↦ sSup (Set.range fun π₁ ↦ Γ.behavioralPayoff s π₁ π₂))
        ≤ sSup (Set.range fun π₁ ↦ Γ.behavioralPayoff s π₁ π₂star) := by
          refine csInf_le ⟨-C, ?_⟩ ⟨π₂star, rfl⟩
          rintro _ ⟨π₂, rfl⟩
          exact (abs_le.mp (hC π₁star π₂)).1.trans (le_csSup (hbdd_sup π₂) ⟨π₁star, rfl⟩)
      _ ≤ v s := by
          refine csSup_le ⟨_, ⟨π₁star, rfl⟩⟩ ?_
          rintro _ ⟨π₁, rfl⟩; exact (hopt s).2 π₁
  exact ⟨le_antisymm (hlow_le.trans hinf_le_v) hv_le_sup,
    le_antisymm (hv_le_sup.trans hlow_le) hinf_le_v⟩

end ExpectationsAndStationary

end FiniteSemiMarkovGame

end Papers.arxiv_2201_00179
