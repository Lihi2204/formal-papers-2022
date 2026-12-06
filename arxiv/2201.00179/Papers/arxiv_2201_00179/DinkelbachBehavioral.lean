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

public import Papers.arxiv_2201_00179.BehavioralPath
public import Papers.arxiv_2201_00179.Example
public import Papers.arxiv_2201_00179.LaurentGainBias
public import Papers.arxiv_2201_00179.ThreeStateCounterexample

import Mathlib.Topology.Order.IntermediateValue

/-!
# Dinkelbach Root Selection, Behavioral Trajectory Telescoping, and Unconditional Theorem 1

This module completes the unconditional proof of Theorem 1
(`main.tex`, , lines 225–388) and Definition 3
behavioral optimality over $\Pi_1 \times \Pi_2$ (lines 178–183, 222–223) from Sagnik Sinha and
Kushal Guha Bakshi, *On Zero-Sum Two Person Perfect Information Semi-Markov Games*
(`arXiv:2201.00179v1`):

1. **Dinkelbach parameterized game and root gain (`dinkelbachGame`)**:
   replaces immediate rewards by $r_{\lambda}(s, i, j) = r(s, i, j) - \lambda \bar{\tau}(s, i, j)$,
   establishes Lipschitz continuity of the Blackwell limit gain $g_{\lambda}(s_0)$ in $\lambda$,
   and applies the intermediate value theorem on $[-R_{\max}/\tau_{\min}, R_{\max}/\tau_{\min}]$
   to obtain a root $\lambda_0$ with $g_{\lambda_0}(s_0) = 0$.
2. **Behavioral trajectory telescoping (`behavioralPayoff_ge_of_gain_bias`,
   `behavioralPayoff_le_of_gain_bias`)**:
   using `BehavioralPath` coordinate expectations, closed-subset invariance, and pure-strategy
   support nullification, any multichain gain–bias certificate $(g, \Phi, \Psi)$ for
   $\Gamma_{\lambda_0}$ certifies $\phi(s_0, f_0, \pi_2) \ge \lambda_0 \ge \phi(s_0, \pi_1, g_0)$
   over all behavioral strategies $(\pi_1, \pi_2) \in \Pi_1 \times \Pi_2$.
3. **Unconditional Theorem 1 (`exists_isBehavioralOptimalPair_of_isPerfectInformation`,
   `isBehavioralValueVector_of_isPerfectInformation`,
   `exists_isOptimalPureSemiStationaryPair_of_isPerfectInformation`)**:
   proves that every finite PISMG admits a behavioral value vector and a pure semi-stationary
   strategy pair $(f^*, g^*) \in \xi_1^{sp} \times \xi_2^{sp}$ optimal over all behavioral
   strategies $\Pi_1 \times \Pi_2$ (and in particular a saddle point of `purePayoffMatrix s`),
   without assuming equation (256), and verifies full behavioral optimality for both the 3-state
   counterexample and the 4-state Section 5 example.

## Main declarations

* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.dinkelbachGame`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.dinkelbachGame_reward`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.behavioralPayoff_ge_of_gain_bias`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.behavioralPayoff_le_of_gain_bias`.
* `FiniteSemiMarkovGame.exists_isBehavioralOptimalPair_of_isPerfectInformation`,
  `FiniteSemiMarkovGame.isBehavioralValueVector_of_isPerfectInformation`,
  `FiniteSemiMarkovGame.exists_isOptimalPureSemiStationaryPair_of_isPerfectInformation`.
* `Papers.arxiv_2201_00179.isBehavioralOptimalPair_threeStateCounterexamplePISMG`,
  `Papers.arxiv_2201_00179.isBehavioralOptimalPair_sectionFivePISMG`.

## Source correspondence

* `main.tex`:
  * Section 2.2, Definition 3 behavioral optimality over $\Pi_1 \times \Pi_2$ (lines 178–183,
    222–223) and Section 3, Theorem 1 (, lines 225–388):
    `FiniteSemiMarkovGame.exists_isBehavioralOptimalPair_of_isPerfectInformation`,
    `FiniteSemiMarkovGame.isBehavioralValueVector_of_isPerfectInformation`,
    `FiniteSemiMarkovGame.exists_isOptimalPureSemiStationaryPair_of_isPerfectInformation`.
  * Section 5 example behavioral optimality (lines 403–506):
    `Papers.arxiv_2201_00179.isBehavioralOptimalPair_sectionFivePISMG`.

## Formalization notes

Because the proof of Theorem 1 in `main.tex` (lines 256, 308, 368,
and 386, `arXiv:2201.00179v1`) relies on an invalid separable Cesàro formula and $2 \times 2$
submatrix deduction (disproved in `Papers/arxiv_2201_00179/ThreeStateCounterexample.lean`), this
module proves Theorem 1 unconditionally via Dinkelbach reduction, Blackwell optimality, Laurent
gain–bias inequalities, and behavioral trajectory telescoping. See
`Papers/arxiv_2201_00179/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_00179

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology BehavioralModel

namespace FiniteSemiMarkovGame

section DinkelbachRoot

variable {S : Type*} [Fintype S] {A B : S → Type*}

/-- **Dinkelbach parameterized semi-Markov game** $\Gamma_{\lambda}$ with immediate reward table
$r_{\lambda}(s, i, j) = r(s, i, j) - \lambda \bar{\tau}(s, i, j)$. -/
def dinkelbachGame (Γ : FiniteSemiMarkovGame S A B) (lam : ℝ) :
    FiniteSemiMarkovGame S A B :=
  Γ.withReward fun s i j ↦ Γ.reward s i j - lam * Γ.expectedSojourn s i j

theorem dinkelbachGame_def (Γ : FiniteSemiMarkovGame S A B) (lam : ℝ) :
    Γ.dinkelbachGame lam =
      Γ.withReward fun s i j ↦ Γ.reward s i j - lam * Γ.expectedSojourn s i j := by
  rfl

@[simp, grind =]
theorem dinkelbachGame_reward (Γ : FiniteSemiMarkovGame S A B) (lam : ℝ)
    (s : S) (i : A s) (j : B s) :
    (Γ.dinkelbachGame lam).reward s i j = Γ.reward s i j - lam * Γ.expectedSojourn s i j := by
  rw [dinkelbachGame_def, withReward_reward]

@[simp, grind =]
theorem dinkelbachGame_transitionProb (Γ : FiniteSemiMarkovGame S A B) (lam : ℝ)
    (s : S) (i : A s) (j : B s) (s' : S) :
    (Γ.dinkelbachGame lam).transitionProb s i j s' = Γ.transitionProb s i j s' := by
  rw [dinkelbachGame_def, withReward_transitionProb]

@[simp, grind =]
theorem dinkelbachGame_expectedSojourn (Γ : FiniteSemiMarkovGame S A B) (lam : ℝ)
    (s : S) (i : A s) (j : B s) :
    (Γ.dinkelbachGame lam).expectedSojourn s i j = Γ.expectedSojourn s i j := by
  rw [dinkelbachGame_def, withReward_expectedSojourn]

theorem dinkelbachGame_isPerfectInformation [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    {Γ : FiniteSemiMarkovGame S A B} {S₁ S₂ : Finset S} (lam : ℝ) :
    (Γ.dinkelbachGame lam).IsPerfectInformation S₁ S₂ ↔ Γ.IsPerfectInformation S₁ S₂ := by
  rw [dinkelbachGame_def, withReward_isPerfectInformation]

private lemma dinkelbachGame_bellmanOp_sub_le
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (lam₁ lam₂ β : ℝ) (V : S → ℝ) (s : S)
    (τmax : ℝ) (hτ : ∀ s i j, Γ.expectedSojourn s i j ≤ τmax) :
    |(Γ.dinkelbachGame lam₁).bellmanOp β V s - (Γ.dinkelbachGame lam₂).bellmanOp β V s| ≤
      |lam₁ - lam₂| * τmax := by
  have hQdiff : ∀ i : A s, ∀ j : B s,
      |(Γ.dinkelbachGame lam₁).bellmanQValue β V s i j -
        (Γ.dinkelbachGame lam₂).bellmanQValue β V s i j| ≤ |lam₁ - lam₂| * τmax := by
    intro i j
    rw [bellmanQValue_def, bellmanQValue_def, dinkelbachGame_reward, dinkelbachGame_reward]
    have hdiff :
        (Γ.reward s i j - lam₁ * Γ.expectedSojourn s i j +
            β * ∑ s' : S, (Γ.dinkelbachGame lam₁).transitionProb s i j s' * V s') -
          (Γ.reward s i j - lam₂ * Γ.expectedSojourn s i j +
            β * ∑ s' : S, (Γ.dinkelbachGame lam₂).transitionProb s i j s' * V s') =
        (lam₂ - lam₁) * Γ.expectedSojourn s i j := by
      simp only [dinkelbachGame_transitionProb]
      ring
    rw [hdiff, abs_mul, abs_sub_comm lam₂ lam₁, abs_of_pos (Γ.expectedSojourn_pos s i j)]
    exact mul_le_mul_of_nonneg_left (hτ s i j) (abs_nonneg _)
  have h1 : (Γ.dinkelbachGame lam₁).bellmanOp β V s -
      (Γ.dinkelbachGame lam₂).bellmanOp β V s ≤ |lam₁ - lam₂| * τmax := by
    rw [bellmanOp_def, bellmanOp_def, sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i _
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : B s ↦ (Γ.dinkelbachGame lam₂).bellmanQValue β V s i j)
    have hinf_le := Finset.inf'_le
      (fun j : B s ↦ (Γ.dinkelbachGame lam₁).bellmanQValue β V s i j) (Finset.mem_univ j₀)
    have hq := (abs_le.mp (hQdiff i j₀)).2
    have hsup := Finset.le_sup' (fun i' : A s ↦ Finset.univ.inf' Finset.univ_nonempty
      fun j : B s ↦ (Γ.dinkelbachGame lam₂).bellmanQValue β V s i' j) (Finset.mem_univ i)
    linarith
  have h2 : (Γ.dinkelbachGame lam₂).bellmanOp β V s -
      (Γ.dinkelbachGame lam₁).bellmanOp β V s ≤ |lam₁ - lam₂| * τmax := by
    rw [bellmanOp_def, bellmanOp_def, sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i _
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : B s ↦ (Γ.dinkelbachGame lam₁).bellmanQValue β V s i j)
    have hinf_le := Finset.inf'_le
      (fun j : B s ↦ (Γ.dinkelbachGame lam₂).bellmanQValue β V s i j) (Finset.mem_univ j₀)
    have hq := (abs_le.mp (hQdiff i j₀)).1
    have hsup := Finset.le_sup' (fun i' : A s ↦ Finset.univ.inf' Finset.univ_nonempty
      fun j : B s ↦ (Γ.dinkelbachGame lam₁).bellmanQValue β V s i' j) (Finset.mem_univ i)
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

private noncomputable def dinkelbachGain [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) (lam : ℝ) (s : S) : ℝ :=
  ((Γ.dinkelbachGame lam).exists_multichain_pure_pair
    ((dinkelbachGame_isPerfectInformation lam).mpr hPI)).choose_spec.choose_spec.choose s

private lemma tendsto_dinkelbachGain [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) (lam : ℝ) (s₀ : S) :
    Tendsto (fun β : ℝ ↦
      if h : 0 ≤ β ∧ β < 1 then
        (1 - β) * (Γ.dinkelbachGame lam).discountedValue h.1 h.2 s₀
      else 0)
      (𝓝[<] 1) (𝓝 (dinkelbachGain Γ hPI lam s₀)) :=
  let hEx := (Γ.dinkelbachGame lam).exists_multichain_pure_pair
    ((dinkelbachGame_isPerfectInformation lam).mpr hPI)
  hEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 s₀

private lemma exists_dinkelbach_root_certificate [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) (s₀ : S) :
    ∃ (lam₀ : ℝ) (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B)
      (g Φ Ψ : S → ℝ),
      g s₀ = 0 ∧
      (∀ (s : S) (i : A s),
        (∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s' ≤ g s) ∧
        (Γ.reward s i (g₀ s) - lam₀ * Γ.expectedSojourn s i (g₀ s) +
          ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * Φ s' ≤ g s + Φ s)) ∧
      (∀ (s : S) (j : B s),
        (g s ≤ ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s') ∧
        (g s + Ψ s ≤ Γ.reward s (f₀ s) j - lam₀ * Γ.expectedSojourn s (f₀ s) j +
          ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * Ψ s')) := by
  have hneK : (Finset.univ : Finset (AdmissibleTriplet S A B)).Nonempty :=
    ⟨⟨s₀, Classical.arbitrary (A s₀), Classical.arbitrary (B s₀)⟩, Finset.mem_univ _⟩
  let τmin : ℝ := Finset.univ.inf' hneK fun t ↦ Γ.expectedSojourn t.state t.actI t.actII
  let τmax : ℝ := Finset.univ.sup' hneK fun t ↦ Γ.expectedSojourn t.state t.actI t.actII
  let Rmax : ℝ := Finset.univ.sup' hneK fun t ↦ |Γ.reward t.state t.actI t.actII|
  have hτmin_pos : 0 < τmin := by
    obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_inf' hneK
      (fun t : AdmissibleTriplet S A B ↦ Γ.expectedSojourn t.state t.actI t.actII)
    dsimp only [τmin]
    rw [ht₀]
    exact Γ.expectedSojourn_pos t₀.state t₀.actI t₀.actII
  have hτmin_le : ∀ s i j, τmin ≤ Γ.expectedSojourn s i j := fun s i j ↦
    Finset.inf'_le (fun t : AdmissibleTriplet S A B ↦ Γ.expectedSojourn t.state t.actI t.actII)
      (Finset.mem_univ ⟨s, i, j⟩)
  have hτmax_ge : ∀ s i j, Γ.expectedSojourn s i j ≤ τmax := fun s i j ↦
    Finset.le_sup' (fun t : AdmissibleTriplet S A B ↦ Γ.expectedSojourn t.state t.actI t.actII)
      (Finset.mem_univ ⟨s, i, j⟩)
  have hRmax_ge : ∀ s i j, |Γ.reward s i j| ≤ Rmax := fun s i j ↦
    Finset.le_sup' (fun t : AdmissibleTriplet S A B ↦ |Γ.reward t.state t.actI t.actII|)
      (Finset.mem_univ ⟨s, i, j⟩)
  have hRmax_nn : 0 ≤ Rmax := (abs_nonneg _).trans (hRmax_ge s₀ (Classical.arbitrary _)
    (Classical.arbitrary _))
  have hτmax_nn : 0 ≤ τmax :=
    hτmin_pos.le.trans ((hτmin_le s₀ (Classical.arbitrary _) (Classical.arbitrary _)).trans
      (hτmax_ge s₀ (Classical.arbitrary _) (Classical.arbitrary _)))
  have hLip : ∀ lam₁ lam₂ : ℝ,
      |dinkelbachGain Γ hPI lam₁ s₀ - dinkelbachGain Γ hPI lam₂ s₀| ≤ |lam₁ - lam₂| * τmax := by
    intro lam₁ lam₂
    let W : ℝ → ℝ → ℝ := fun lam β ↦
      if h : 0 ≤ β ∧ β < 1 then
        (1 - β) * (Γ.dinkelbachGame lam).discountedValue h.1 h.2 s₀
      else 0
    have hlim : Tendsto (fun β : ℝ ↦ |W lam₁ β - W lam₂ β|) (𝓝[<] 1)
        (𝓝 |dinkelbachGain Γ hPI lam₁ s₀ - dinkelbachGain Γ hPI lam₂ s₀|) :=
      ((tendsto_dinkelbachGain Γ hPI lam₁ s₀).sub (tendsto_dinkelbachGain Γ hPI lam₂ s₀)).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with β hβ
    have hβ' : 0 ≤ β ∧ β < 1 := hβ
    dsimp only [W]
    simp only [hβ']
    refine abs_one_sub_mul_discountedValue_sub_le (Γ.dinkelbachGame lam₁)
      (Γ.dinkelbachGame lam₂) hβ.1 hβ.2 (mul_nonneg (abs_nonneg _) hτmax_nn) (fun s ↦ ?_) s₀
    exact dinkelbachGame_bellmanOp_sub_le Γ lam₁ lam₂ β _ s τmax hτmax_ge
  have hcont : Continuous (fun lam : ℝ ↦ -dinkelbachGain Γ hPI lam s₀) := by
    refine Continuous.neg (Metric.continuous_iff.mpr fun lam ε hε ↦ ?_)
    by_cases hτz : τmax = 0
    · refine ⟨1, zero_lt_one, fun lam' _ ↦ ?_⟩
      have hle := hLip lam' lam
      rw [hτz, mul_zero] at hle
      simpa [Real.dist_eq] using hle.trans_lt hε
    · have hτp : 0 < τmax := lt_of_le_of_ne hτmax_nn (Ne.symm hτz)
      refine ⟨ε / τmax, div_pos hε hτp, fun lam' hdist ↦ ?_⟩
      have hle := (hLip lam' lam).trans_lt ((mul_lt_mul_iff_left₀ hτp).mpr hdist)
      rwa [div_mul_cancel₀ _ hτp.ne', ← Real.dist_eq] at hle
  let lamLow : ℝ := -(Rmax / τmin)
  let lamHigh : ℝ := Rmax / τmin
  have hgain_nonneg_of_reward : ∀ (lam : ℝ),
      (∀ s i j, 0 ≤ (Γ.dinkelbachGame lam).reward s i j) →
      0 ≤ dinkelbachGain Γ hPI lam s₀ := by
    intro lam hr
    classical
    let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
    let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
    let hEx := (Γ.dinkelbachGame lam).exists_multichain_pure_pair
      ((dinkelbachGame_isPerfectInformation lam).mpr hPI)
    let f₀ := hEx.choose
    let g₀ := hEx.choose_spec.choose
    let g := hEx.choose_spec.choose_spec.choose
    have hg_eq : g =
        cesaroLimitMatrix ((Γ.dinkelbachGame lam).transitionMatrix
          (PureStationaryStrategyI.toStationary f₀)
          (PureStationaryStrategyII.toStationary g₀)) *ᵥ
          (Γ.dinkelbachGame lam).stationaryReward
            (PureStationaryStrategyI.toStationary f₀)
            (PureStationaryStrategyII.toStationary g₀) :=
      hEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hQ := ((Γ.dinkelbachGame lam).isStochasticMatrix_transitionMatrix
      (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀))
    have hM := isStochasticMatrix_cesaroLimitMatrix hQ
    change 0 ≤ g s₀
    rw [hg_eq, Matrix.mulVec, dotProduct]
    refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (hM.nonneg s₀ s) ?_
    rw [FiniteSemiMarkovGame.stationaryReward_pure]
    exact hr s (f₀ s) (g₀ s)
  have hgain_nonpos_of_reward : ∀ (lam : ℝ),
      (∀ s i j, (Γ.dinkelbachGame lam).reward s i j ≤ 0) →
      dinkelbachGain Γ hPI lam s₀ ≤ 0 := by
    intro lam hr
    classical
    let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
    let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
    let hEx := (Γ.dinkelbachGame lam).exists_multichain_pure_pair
      ((dinkelbachGame_isPerfectInformation lam).mpr hPI)
    let f₀ := hEx.choose
    let g₀ := hEx.choose_spec.choose
    let g := hEx.choose_spec.choose_spec.choose
    have hg_eq : g =
        cesaroLimitMatrix ((Γ.dinkelbachGame lam).transitionMatrix
          (PureStationaryStrategyI.toStationary f₀)
          (PureStationaryStrategyII.toStationary g₀)) *ᵥ
          (Γ.dinkelbachGame lam).stationaryReward
            (PureStationaryStrategyI.toStationary f₀)
            (PureStationaryStrategyII.toStationary g₀) :=
      hEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hQ := ((Γ.dinkelbachGame lam).isStochasticMatrix_transitionMatrix
      (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀))
    have hM := isStochasticMatrix_cesaroLimitMatrix hQ
    change g s₀ ≤ 0
    rw [hg_eq, Matrix.mulVec, dotProduct]
    refine Finset.sum_nonpos fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos (hM.nonneg s₀ s) ?_
    rw [FiniteSemiMarkovGame.stationaryReward_pure]
    exact hr s (f₀ s) (g₀ s)
  have hlow_nonneg : 0 ≤ dinkelbachGain Γ hPI lamLow s₀ := by
    refine hgain_nonneg_of_reward lamLow fun s i j ↦ ?_
    rw [dinkelbachGame_reward]
    have hR := (abs_le.mp (hRmax_ge s i j)).1
    have hT := mul_le_mul_of_nonneg_left (hτmin_le s i j) (div_nonneg hRmax_nn hτmin_pos.le)
    rw [div_mul_cancel₀ _ hτmin_pos.ne'] at hT
    dsimp only [lamLow]
    linarith
  have hhigh_nonpos : dinkelbachGain Γ hPI lamHigh s₀ ≤ 0 := by
    refine hgain_nonpos_of_reward lamHigh fun s i j ↦ ?_
    rw [dinkelbachGame_reward]
    have hR := (abs_le.mp (hRmax_ge s i j)).2
    have hT := mul_le_mul_of_nonneg_left (hτmin_le s i j) (div_nonneg hRmax_nn hτmin_pos.le)
    rw [div_mul_cancel₀ _ hτmin_pos.ne'] at hT
    dsimp only [lamHigh]
    linarith
  have hle_ends : lamLow ≤ lamHigh := by
    have hnn : 0 ≤ Rmax / τmin := div_nonneg hRmax_nn hτmin_pos.le
    dsimp only [lamLow, lamHigh]
    linarith
  obtain ⟨lam₀, _, hlam₀⟩ := intermediate_value_Icc hle_ends hcont.continuousOn
    ⟨neg_nonpos.mpr hlow_nonneg, neg_nonneg.mpr hhigh_nonpos⟩
  have hzero : dinkelbachGain Γ hPI lam₀ s₀ = 0 := by linarith
  let hEx := (Γ.dinkelbachGame lam₀).exists_multichain_pure_pair
    ((dinkelbachGame_isPerfectInformation lam₀).mpr hPI)
  let f₀ := hEx.choose
  let g₀ := hEx.choose_spec.choose
  let g := hEx.choose_spec.choose_spec.choose
  let Φ := hEx.choose_spec.choose_spec.choose_spec.choose
  let Ψ := hEx.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := hEx.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨lam₀, f₀, g₀, g, Φ, Ψ, hzero, ?_, ?_⟩
  · intro s i
    have hr := hspec.2.2.1 s i
    simpa only [dinkelbachGame_transitionProb, dinkelbachGame_reward] using hr
  · intro s j
    have hc := hspec.2.2.2 s j
    simpa only [dinkelbachGame_transitionProb, dinkelbachGame_reward] using hc

end DinkelbachRoot

section BehavioralTelescoping

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

private lemma closed_reachability_zero
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B)
    (S_reach : Finset S) (hs₀ : s₀ ∈ S_reach)
    (hclosed : ∀ s ∈ S_reach, ∀ (i : A s) (j : B s) (s' : S),
      s' ∉ S_reach → Γ.transitionProb s i j s' = 0) :
    ∀ (m : ℕ) (t : AdmissibleTriplet S A B), t.state ∉ S_reach →
      (Γ.behavioralPathMeasure s₀ π₁ π₂).real {ω | ω m = t} = 0 := by
  let μ := Γ.behavioralPathMeasure s₀ π₁ π₂
  let indOut : S → ℝ := fun s ↦ if s ∈ S_reach then 0 else 1
  have hzero_int : ∀ m : ℕ, ∫ ω, indOut (ω m).state ∂μ = 0 := by
    intro m
    induction m with
    | zero =>
      rw [Γ.integral_init_state s₀ π₁ π₂ indOut]
      simp [indOut, hs₀]
    | succ k ih =>
      rw [integral_coord_eq_sum μ k (fun t ↦ indOut t.state)] at ih
      have hterm_zero : ∀ t : AdmissibleTriplet S A B,
          t.state ∉ S_reach → μ.real {ω | ω k = t} = 0 := by
        intro t ht
        have hpos_sum : ∀ t' ∈ Finset.univ, 0 ≤ μ.real {ω | ω k = t'} * indOut t'.state :=
          fun t' _ ↦ mul_nonneg measureReal_nonneg (by dsimp only [indOut]; split_ifs <;> norm_num)
        have htz := (Finset.sum_eq_zero_iff_of_nonneg hpos_sum).mp ih t (Finset.mem_univ t)
        simpa [indOut, ht] using htz
      rw [Γ.integral_next_state_eq s₀ π₁ π₂ k indOut]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : t.state ∈ S_reach
      · have hinner : ∑ s' : S, Γ.transitionProb t.state t.actI t.actII s' * indOut s' = 0 := by
          refine Finset.sum_eq_zero fun s' _ ↦ ?_
          by_cases hs' : s' ∈ S_reach
          · simp [indOut, hs']
          · rw [hclosed t.state ht t.actI t.actII s' hs', zero_mul]
        rw [hinner, mul_zero]
      · rw [hterm_zero t ht, zero_mul]
  intro m t ht
  have ih := hzero_int m
  rw [integral_coord_eq_sum μ m (fun t' ↦ indOut t'.state)] at ih
  have hpos_sum : ∀ t' ∈ Finset.univ, 0 ≤ μ.real {ω | ω m = t'} * indOut t'.state :=
    fun t' _ ↦ mul_nonneg measureReal_nonneg (by dsimp only [indOut]; split_ifs <;> norm_num)
  have htz := (Finset.sum_eq_zero_iff_of_nonneg hpos_sum).mp ih t (Finset.mem_univ t)
  simpa [indOut, ht] using htz

private lemma behavioral_ratio_bounds [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S)
    (π₁ : BehavioralStrategyI S A B) (π₂ : BehavioralStrategyII S A B) :
    ∃ (τmin Rmax : ℝ), 0 < τmin ∧ 0 ≤ Rmax ∧
      ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) * τmin ≤ ∫ ω, (∑ m ∈ Finset.range n,
          Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII)
            ∂(Γ.behavioralPathMeasure s₀ π₁ π₂) ∧
        |(∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII)
            ∂(Γ.behavioralPathMeasure s₀ π₁ π₂)) /
          (∫ ω, (∑ m ∈ Finset.range n,
            Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII)
              ∂(Γ.behavioralPathMeasure s₀ π₁ π₂))| ≤ Rmax / τmin := by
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
  refine ⟨τmin, Rmax, hτmin_pos, hRmax_nn, fun n hn ↦ ?_⟩
  let μ := Γ.behavioralPathMeasure s₀ π₁ π₂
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
  refine ⟨ht_ge, ?_⟩
  rw [abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hτmin_pos]
  calc
    |∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ| * τmin
        ≤ ((n : ℝ) * Rmax) * τmin := mul_le_mul_of_nonneg_right hr_le hτmin_pos.le
    _ = Rmax * ((n : ℝ) * τmin) := by ring
    _ ≤ Rmax * ∫ ω, (∑ m ∈ Finset.range n,
          Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ :=
          mul_le_mul_of_nonneg_left ht_ge hRmax_nn

/-- **Behavioral payoff lower bound from gain–bias inequalities**:
if `S_reach` is a closed set containing `s₀`, `g s₀ = 0`, and `(f₀, g, Ψ)` satisfies the
superharmonic gain and differential bias inequalities on `S_reach` for `lam₀`, then for every
behavioral strategy `π₂ ∈ Π₂` of Player II, `lam₀ ≤ Γ.behavioralPayoff s₀ (f₀.toBehavioral) π₂`. -/
theorem behavioralPayoff_ge_of_gain_bias
    [∀ s, DecidableEq (A s)] [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S) (S_reach : Finset S) (hs₀ : s₀ ∈ S_reach)
    (hclosed : ∀ s ∈ S_reach, ∀ (i : A s) (j : B s) (s' : S),
      s' ∉ S_reach → Γ.transitionProb s i j s' = 0)
    (lam₀ : ℝ) (f₀ : PureStationaryStrategyI S A) (g Ψ : S → ℝ) (hg0 : g s₀ = 0)
    (hcol_gain : ∀ s ∈ S_reach, ∀ j : B s,
      g s ≤ ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * g s')
    (hcol_bias : ∀ s ∈ S_reach, ∀ j : B s,
      g s + Ψ s ≤ (Γ.reward s (f₀ s) j - lam₀ * Γ.expectedSojourn s (f₀ s) j) +
        ∑ s' : S, Γ.transitionProb s (f₀ s) j s' * Ψ s')
    (π₂ : BehavioralStrategyII S A B) :
    lam₀ ≤ Γ.behavioralPayoff s₀ ((PureStationaryStrategyI.toStationary f₀).toBehavioral B) π₂ := by
  let π₁ := (PureStationaryStrategyI.toStationary f₀).toBehavioral B
  let μ := Γ.behavioralPathMeasure s₀ π₁ π₂
  have hreach_zero := closed_reachability_zero Γ s₀ π₁ π₂ S_reach hs₀ hclosed
  have hpure_zero : ∀ (m : ℕ) (t : AdmissibleTriplet S A B),
      t.actI ≠ f₀ t.state → μ.real {ω | ω m = t} = 0 :=
    fun m t ht ↦ Γ.behavioralPathMeasure_real_eval_eq_zero_of_pure_left s₀ f₀ π₂ m ht
  have hg_nonneg : ∀ m : ℕ, 0 ≤ ∫ ω, g (ω m).state ∂μ := by
    intro m
    induction m with
    | zero => rw [Γ.integral_init_state s₀ π₁ π₂ g, hg0]
    | succ k ih =>
      refine ih.trans ?_
      rw [integral_coord_eq_sum μ k (fun t ↦ g t.state), Γ.integral_next_state_eq s₀ π₁ π₂ k g]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hs : t.state ∈ S_reach
      · by_cases ha : t.actI = f₀ t.state
        · rw [ha]
          exact mul_le_mul_of_nonneg_left (hcol_gain t.state hs t.actII) measureReal_nonneg
        · rw [hpure_zero k t ha, zero_mul, zero_mul]
      · rw [hreach_zero k t hs, zero_mul, zero_mul]
  have hbias_step : ∀ m : ℕ,
      ∫ ω, Ψ (ω m).state ∂μ - ∫ ω, Ψ (ω (m + 1)).state ∂μ ≤
        ∫ ω, (Γ.reward (ω m).state (ω m).actI (ω m).actII -
          lam₀ * Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ := by
    intro m
    have h4 :
        ∫ ω, g (ω m).state ∂μ + ∫ ω, Ψ (ω m).state ∂μ ≤
          ∫ ω, (Γ.reward (ω m).state (ω m).actI (ω m).actII -
            lam₀ * Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ +
          ∫ ω, Ψ (ω (m + 1)).state ∂μ := by
      rw [integral_coord_eq_sum μ m (fun t ↦ g t.state),
        integral_coord_eq_sum μ m (fun t ↦ Ψ t.state),
        integral_coord_eq_sum μ m (fun t ↦
          Γ.reward t.state t.actI t.actII - lam₀ * Γ.expectedSojourn t.state t.actI t.actII),
        Γ.integral_next_state_eq s₀ π₁ π₂ m Ψ,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hs : t.state ∈ S_reach
      · by_cases ha : t.actI = f₀ t.state
        · rw [← mul_add, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          rw [ha]
          exact hcol_bias t.state hs t.actII
        · dsimp only [μ]
          rw [show (Γ.behavioralPathMeasure s₀ π₁ π₂).real {ω | ω m = t} = 0 from
            hpure_zero m t ha]
          simp only [zero_mul, add_zero, le_rfl]
      · dsimp only [μ]
        rw [show (Γ.behavioralPathMeasure s₀ π₁ π₂).real {ω | ω m = t} = 0 from
          hreach_zero m t hs]
        simp only [zero_mul, add_zero, le_rfl]
    linarith [hg_nonneg m]
  let MΨ : ℝ := Finset.univ.sup' ⟨s₀, Finset.mem_univ s₀⟩ Ψ
  let c₁ : ℝ := Ψ s₀ - MΨ
  have htele : ∀ n : ℕ,
      c₁ ≤ (∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ) -
        lam₀ * (∫ ω, (∑ m ∈ Finset.range n,
          Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ) := by
    intro n
    have hsum_le := Finset.sum_le_sum fun m (_ : m ∈ Finset.range n) ↦ hbias_step m
    have hlhs :
        (∑ m ∈ Finset.range n, (∫ ω, Ψ (ω m).state ∂μ - ∫ ω, Ψ (ω (m + 1)).state ∂μ)) =
          Ψ s₀ - ∫ ω, Ψ (ω n).state ∂μ := by
      rw [Finset.sum_range_sub' (fun m ↦ ∫ ω, Ψ (ω m).state ∂μ) n,
        Γ.integral_init_state s₀ π₁ π₂ Ψ]
    have hrhs :
        (∑ m ∈ Finset.range n,
          ∫ ω, (Γ.reward (ω m).state (ω m).actI (ω m).actII -
            lam₀ * Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ) =
          (∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ) -
          lam₀ * (∫ ω, (∑ m ∈ Finset.range n,
            Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ) := by
      have hint : ∀ m ∈ Finset.range n,
          (∫ ω, (Γ.reward (ω m).state (ω m).actI (ω m).actII -
            lam₀ * Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ) =
          (∫ ω, Γ.reward (ω m).state (ω m).actI (ω m).actII ∂μ) -
            lam₀ * (∫ ω, Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII ∂μ) := by
        intro m _
        rw [integral_sub
          (Γ.integrable_coordinate s₀ π₁ π₂ (fun t ↦ Γ.reward t.state t.actI t.actII) m)
          ((Γ.integrable_coordinate s₀ π₁ π₂
            (fun t ↦ Γ.expectedSojourn t.state t.actI t.actII) m).const_mul lam₀),
          integral_const_mul]
      rw [Finset.sum_congr rfl hint, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← integral_finsetSum _ (fun m _ ↦
          Γ.integrable_coordinate s₀ π₁ π₂ (fun t ↦ Γ.reward t.state t.actI t.actII) m),
        ← integral_finsetSum _ (fun m _ ↦ Γ.integrable_coordinate s₀ π₁ π₂
          (fun t ↦ Γ.expectedSojourn t.state t.actI t.actII) m)]
    have hΨ_le : ∫ ω, Ψ (ω n).state ∂μ ≤ MΨ := by
      calc
        ∫ ω, Ψ (ω n).state ∂μ
            ≤ ∫ _ω : ℕ → AdmissibleTriplet S A B, MΨ ∂μ :=
              integral_mono (Γ.integrable_coordinate s₀ π₁ π₂ (fun t ↦ Ψ t.state) n)
                (integrable_const _) fun ω ↦ Finset.le_sup' Ψ (Finset.mem_univ (ω n).state)
        _ = MΨ := by simp
    rw [hlhs, hrhs] at hsum_le
    dsimp only [c₁]
    linarith
  obtain ⟨τmin, Rmax, hτmin_pos, _, hratio⟩ := Γ.behavioral_ratio_bounds s₀ π₁ π₂
  let ratio : ℕ → ℝ := fun n ↦
    (∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ) /
      (∫ ω, (∑ m ∈ Finset.range n, Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ)
  have hev_le : ∀ᶠ n in atTop, ratio n ≤ Rmax / τmin := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (le_abs_self _).trans (hratio n hn).2
  refine le_of_forall_lt fun a ha ↦ ?_
  let a' : ℝ := (a + lam₀) / 2
  have ha'_lt : a' < lam₀ := by dsimp only [a']; linarith
  have ha_lt_a' : a < a' := by dsimp only [a']; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (|c₁| / ((lam₀ - a') * τmin))
  have hev_ge : ∀ᶠ n in atTop, a' ≤ ratio n := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N 1).trans hn)
    have ht_ge := (hratio n hn1).1
    have ht_pos : 0 < ∫ ω, (∑ m ∈ Finset.range n,
        Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) hτmin_pos) ht_ge
    have hc₁_bd : -c₁ ≤ (lam₀ - a') * ∫ ω, (∑ m ∈ Finset.range n,
        Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ := by
      have h1 : |c₁| ≤ (N : ℝ) * ((lam₀ - a') * τmin) :=
        (div_le_iff₀ (mul_pos (sub_pos.mpr ha'_lt) hτmin_pos)).mp hN
      have h2 : (N : ℝ) * ((lam₀ - a') * τmin) ≤ (n : ℝ) * ((lam₀ - a') * τmin) :=
        mul_le_mul_of_nonneg_right hNn (mul_pos (sub_pos.mpr ha'_lt) hτmin_pos).le
      have h3 : (lam₀ - a') * ((n : ℝ) * τmin) ≤
          (lam₀ - a') * ∫ ω, (∑ m ∈ Finset.range n,
            Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ :=
        mul_le_mul_of_nonneg_left ht_ge (sub_pos.mpr ha'_lt).le
      calc
        -c₁ ≤ |c₁| := neg_le_abs c₁
        _ ≤ (n : ℝ) * ((lam₀ - a') * τmin) := h1.trans h2
        _ = (lam₀ - a') * ((n : ℝ) * τmin) := by ring
        _ ≤ _ := h3
    rw [le_div_iff₀ ht_pos]
    linarith [htele n]
  rw [behavioralPayoff_def]
  exact lt_of_lt_of_le ha_lt_a'
    (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hev_le) hev_ge)

/-- **Behavioral payoff upper bound from gain–bias inequalities**:
if `S_reach` is a closed set containing `s₀`, `g s₀ = 0`, and `(g₀, g, Φ)` satisfies the
subharmonic gain and differential bias inequalities on `S_reach` for `lam₀`, then for every
behavioral strategy `π₁ ∈ Π₁` of Player I, `Γ.behavioralPayoff s₀ π₁ (g₀.toBehavioral) ≤ lam₀`. -/
theorem behavioralPayoff_le_of_gain_bias
    [∀ s, DecidableEq (B s)] [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (s₀ : S) (S_reach : Finset S) (hs₀ : s₀ ∈ S_reach)
    (hclosed : ∀ s ∈ S_reach, ∀ (i : A s) (j : B s) (s' : S),
      s' ∉ S_reach → Γ.transitionProb s i j s' = 0)
    (lam₀ : ℝ) (g₀ : PureStationaryStrategyII S B) (g Φ : S → ℝ) (hg0 : g s₀ = 0)
    (hrow_gain : ∀ s ∈ S_reach, ∀ i : A s,
      ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * g s' ≤ g s)
    (hrow_bias : ∀ s ∈ S_reach, ∀ i : A s,
      (Γ.reward s i (g₀ s) - lam₀ * Γ.expectedSojourn s i (g₀ s)) +
        ∑ s' : S, Γ.transitionProb s i (g₀ s) s' * Φ s' ≤ g s + Φ s)
    (π₁ : BehavioralStrategyI S A B) :
    Γ.behavioralPayoff s₀ π₁ ((PureStationaryStrategyII.toStationary g₀).toBehavioral A) ≤
      lam₀ := by
  let π₂ := (PureStationaryStrategyII.toStationary g₀).toBehavioral A
  let μ := Γ.behavioralPathMeasure s₀ π₁ π₂
  have hreach_zero := closed_reachability_zero Γ s₀ π₁ π₂ S_reach hs₀ hclosed
  have hpure_zero : ∀ (m : ℕ) (t : AdmissibleTriplet S A B),
      t.actII ≠ g₀ t.state → μ.real {ω | ω m = t} = 0 :=
    fun m t ht ↦ Γ.behavioralPathMeasure_real_eval_eq_zero_of_pure_right s₀ π₁ g₀ m ht
  have hg_nonpos : ∀ m : ℕ, ∫ ω, g (ω m).state ∂μ ≤ 0 := by
    intro m
    induction m with
    | zero => rw [Γ.integral_init_state s₀ π₁ π₂ g, hg0]
    | succ k ih =>
      refine le_trans ?_ ih
      rw [integral_coord_eq_sum μ k (fun t ↦ g t.state), Γ.integral_next_state_eq s₀ π₁ π₂ k g]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hs : t.state ∈ S_reach
      · by_cases hb : t.actII = g₀ t.state
        · rw [hb]
          exact mul_le_mul_of_nonneg_left (hrow_gain t.state hs t.actI) measureReal_nonneg
        · rw [hpure_zero k t hb, zero_mul, zero_mul]
      · rw [hreach_zero k t hs, zero_mul, zero_mul]
  have hbias_step : ∀ m : ℕ,
      ∫ ω, (Γ.reward (ω m).state (ω m).actI (ω m).actII -
        lam₀ * Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ ≤
        ∫ ω, Φ (ω m).state ∂μ - ∫ ω, Φ (ω (m + 1)).state ∂μ := by
    intro m
    have h4 :
        ∫ ω, (Γ.reward (ω m).state (ω m).actI (ω m).actII -
          lam₀ * Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ +
          ∫ ω, Φ (ω (m + 1)).state ∂μ ≤
          ∫ ω, g (ω m).state ∂μ + ∫ ω, Φ (ω m).state ∂μ := by
      rw [integral_coord_eq_sum μ m (fun t ↦
          Γ.reward t.state t.actI t.actII - lam₀ * Γ.expectedSojourn t.state t.actI t.actII),
        Γ.integral_next_state_eq s₀ π₁ π₂ m Φ,
        integral_coord_eq_sum μ m (fun t ↦ g t.state),
        integral_coord_eq_sum μ m (fun t ↦ Φ t.state),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      by_cases hs : t.state ∈ S_reach
      · by_cases hb : t.actII = g₀ t.state
        · rw [← mul_add, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          rw [hb]
          exact hrow_bias t.state hs t.actI
        · dsimp only [μ]
          rw [show (Γ.behavioralPathMeasure s₀ π₁ π₂).real {ω | ω m = t} = 0 from
            hpure_zero m t hb]
          simp only [zero_mul, add_zero, le_rfl]
      · dsimp only [μ]
        rw [show (Γ.behavioralPathMeasure s₀ π₁ π₂).real {ω | ω m = t} = 0 from
          hreach_zero m t hs]
        simp only [zero_mul, add_zero, le_rfl]
    linarith [hg_nonpos m]
  let mΦ : ℝ := Finset.univ.inf' ⟨s₀, Finset.mem_univ s₀⟩ Φ
  let c₂ : ℝ := Φ s₀ - mΦ
  have htele : ∀ n : ℕ,
      (∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ) -
        lam₀ * (∫ ω, (∑ m ∈ Finset.range n,
          Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ) ≤ c₂ := by
    intro n
    have hsum_le := Finset.sum_le_sum fun m (_ : m ∈ Finset.range n) ↦ hbias_step m
    have hrhs :
        (∑ m ∈ Finset.range n, (∫ ω, Φ (ω m).state ∂μ - ∫ ω, Φ (ω (m + 1)).state ∂μ)) =
          Φ s₀ - ∫ ω, Φ (ω n).state ∂μ := by
      rw [Finset.sum_range_sub' (fun m ↦ ∫ ω, Φ (ω m).state ∂μ) n,
        Γ.integral_init_state s₀ π₁ π₂ Φ]
    have hlhs :
        (∑ m ∈ Finset.range n,
          ∫ ω, (Γ.reward (ω m).state (ω m).actI (ω m).actII -
            lam₀ * Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ) =
          (∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ) -
          lam₀ * (∫ ω, (∑ m ∈ Finset.range n,
            Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ) := by
      have hint : ∀ m ∈ Finset.range n,
          (∫ ω, (Γ.reward (ω m).state (ω m).actI (ω m).actII -
            lam₀ * Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ) =
          (∫ ω, Γ.reward (ω m).state (ω m).actI (ω m).actII ∂μ) -
            lam₀ * (∫ ω, Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII ∂μ) := by
        intro m _
        rw [integral_sub
          (Γ.integrable_coordinate s₀ π₁ π₂ (fun t ↦ Γ.reward t.state t.actI t.actII) m)
          ((Γ.integrable_coordinate s₀ π₁ π₂
            (fun t ↦ Γ.expectedSojourn t.state t.actI t.actII) m).const_mul lam₀),
          integral_const_mul]
      rw [Finset.sum_congr rfl hint, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← integral_finsetSum _ (fun m _ ↦
          Γ.integrable_coordinate s₀ π₁ π₂ (fun t ↦ Γ.reward t.state t.actI t.actII) m),
        ← integral_finsetSum _ (fun m _ ↦ Γ.integrable_coordinate s₀ π₁ π₂
          (fun t ↦ Γ.expectedSojourn t.state t.actI t.actII) m)]
    have hΦ_ge : mΦ ≤ ∫ ω, Φ (ω n).state ∂μ := by
      calc
        mΦ = ∫ _ω : ℕ → AdmissibleTriplet S A B, mΦ ∂μ := by simp
        _ ≤ ∫ ω, Φ (ω n).state ∂μ :=
              integral_mono (integrable_const _)
                (Γ.integrable_coordinate s₀ π₁ π₂ (fun t ↦ Φ t.state) n)
                fun ω ↦ Finset.inf'_le Φ (Finset.mem_univ (ω n).state)
    rw [hlhs, hrhs] at hsum_le
    dsimp only [c₂]
    linarith
  obtain ⟨τmin, Rmax, hτmin_pos, _, hratio⟩ := Γ.behavioral_ratio_bounds s₀ π₁ π₂
  let ratio : ℕ → ℝ := fun n ↦
    (∫ ω, (∑ m ∈ Finset.range n, Γ.reward (ω m).state (ω m).actI (ω m).actII) ∂μ) /
      (∫ ω, (∑ m ∈ Finset.range n, Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ)
  have hev_ge : ∀ᶠ n in atTop, -(Rmax / τmin) ≤ ratio n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (abs_le.mp (hratio n hn).2).1
  refine le_of_forall_gt fun b hb ↦ ?_
  let b' : ℝ := (lam₀ + b) / 2
  have hb'_gt : lam₀ < b' := by dsimp only [b']; linarith
  have hb'_lt : b' < b := by dsimp only [b']; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (|c₂| / ((b' - lam₀) * τmin))
  have hev_le : ∀ᶠ n in atTop, ratio n ≤ b' := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N 1).trans hn)
    have ht_ge := (hratio n hn1).1
    have ht_pos : 0 < ∫ ω, (∑ m ∈ Finset.range n,
        Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) hτmin_pos) ht_ge
    have hc₂_bd : c₂ ≤ (b' - lam₀) * ∫ ω, (∑ m ∈ Finset.range n,
        Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ := by
      have h1 : |c₂| ≤ (N : ℝ) * ((b' - lam₀) * τmin) :=
        (div_le_iff₀ (mul_pos (sub_pos.mpr hb'_gt) hτmin_pos)).mp hN
      have h2 : (N : ℝ) * ((b' - lam₀) * τmin) ≤ (n : ℝ) * ((b' - lam₀) * τmin) :=
        mul_le_mul_of_nonneg_right hNn (mul_pos (sub_pos.mpr hb'_gt) hτmin_pos).le
      have h3 : (b' - lam₀) * ((n : ℝ) * τmin) ≤
          (b' - lam₀) * ∫ ω, (∑ m ∈ Finset.range n,
            Γ.expectedSojourn (ω m).state (ω m).actI (ω m).actII) ∂μ :=
        mul_le_mul_of_nonneg_left ht_ge (sub_pos.mpr hb'_gt).le
      calc
        c₂ ≤ |c₂| := le_abs_self c₂
        _ ≤ (n : ℝ) * ((b' - lam₀) * τmin) := h1.trans h2
        _ = (b' - lam₀) * ((n : ℝ) * τmin) := by ring
        _ ≤ _ := h3
    rw [div_le_iff₀ ht_pos]
    linarith [htele n]
  rw [behavioralPayoff_def]
  exact lt_of_le_of_lt
    (liminf_le_of_frequently_le hev_le.frequently ⟨-(Rmax / τmin), hev_ge⟩) hb'_lt

end BehavioralTelescoping

section MainTheorems

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B : S → Type*} [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
  [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]

/-- **Unconditional Theorem 1 over all behavioral strategies $\Pi_1 \times \Pi_2$**
(`main.tex`, Definition 3 lines 222–223 and Theorem 1 ,
lines 225–388): every finite zero-sum two-person perfect information semi-Markov game has a value
vector `v : S → ℝ` and an optimal pure semi-stationary strategy pair
`(fstar, gstar) ∈ ξ₁^{sp} × ξ₂^{sp}` over the full behavioral strategy space `Π₁ × Π₂`. -/
theorem exists_isBehavioralOptimalPair_of_isPerfectInformation
    [∀ s, DecidableEq (A s)] [∀ s, DecidableEq (B s)]
    {Γ : FiniteSemiMarkovGame S A B} {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) :
    ∃ (fstar : PureSemiStationaryStrategyI S A)
      (gstar : PureSemiStationaryStrategyII S B)
      (v : S → ℝ),
      Γ.IsBehavioralOptimalPair
        ((PureSemiStationaryStrategyI.toSemiStationary fstar).toSemiMarkov.toBehavioral B)
        ((PureSemiStationaryStrategyII.toSemiStationary gstar).toSemiMarkov.toBehavioral A) v := by
  have hstate : ∀ s₀ : S,
      ∃ (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) (lam₀ : ℝ),
        (∀ π₂ : BehavioralStrategyII S A B,
          lam₀ ≤ Γ.behavioralPayoff s₀
            ((PureStationaryStrategyI.toStationary f₀).toBehavioral B) π₂) ∧
        (∀ π₁ : BehavioralStrategyI S A B,
          Γ.behavioralPayoff s₀ π₁
            ((PureStationaryStrategyII.toStationary g₀).toBehavioral A) ≤ lam₀) := by
    intro s₀
    obtain ⟨lam₀, f₀, g₀, g, Φ, Ψ, hg0, hrow, hcol⟩ :=
      exists_dinkelbach_root_certificate Γ hPI s₀
    have hclosed : ∀ s ∈ (Finset.univ : Finset S), ∀ (i : A s) (j : B s) (s' : S),
        s' ∉ (Finset.univ : Finset S) → Γ.transitionProb s i j s' = 0 :=
      fun _ _ _ _ _ hs' ↦ (hs' (Finset.mem_univ _)).elim
    refine ⟨f₀, g₀, lam₀, ?_, ?_⟩
    · exact Γ.behavioralPayoff_ge_of_gain_bias s₀ Finset.univ (Finset.mem_univ s₀) hclosed lam₀
        f₀ g Ψ hg0 (fun s _ j ↦ (hcol s j).1) (fun s _ j ↦ (hcol s j).2)
    · exact Γ.behavioralPayoff_le_of_gain_bias s₀ Finset.univ (Finset.mem_univ s₀) hclosed
        lam₀ g₀ g Φ hg0 (fun s _ i ↦ (hrow s i).1) (fun s _ i ↦ (hrow s i).2)
  choose fstar gstar v hopt using hstate
  refine ⟨fstar, gstar, v, ?_⟩
  rw [FiniteSemiMarkovGame.isBehavioralOptimalPair_def]
  intro s₀
  refine ⟨fun π₂ ↦ ?_, fun π₁ ↦ ?_⟩
  · rw [Γ.behavioralPayoff_semiStationary_left s₀
      (PureSemiStationaryStrategyI.toSemiStationary fstar) π₂,
      PureSemiStationaryStrategyI.toSemiStationary_apply]
    exact (hopt s₀).1 π₂
  · rw [Γ.behavioralPayoff_semiStationary_right s₀ π₁
      (PureSemiStationaryStrategyII.toSemiStationary gstar),
      PureSemiStationaryStrategyII.toSemiStationary_apply]
    exact (hopt s₀).2 π₁

/-- **Existence of the behavioral value vector** (`main.tex`,
Definition 3, lines 222–223): every finite PISMG has a unique minimax = maximin value vector
`v : S → ℝ` over all behavioral strategies `Π₁ × Π₂`. -/
theorem isBehavioralValueVector_of_isPerfectInformation
    {Γ : FiniteSemiMarkovGame S A B} {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) :
    ∃ v : S → ℝ, Γ.IsBehavioralValueVector v := by
  classical
  let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
  let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
  obtain ⟨fstar, gstar, v, hopt⟩ :=
    Γ.exists_isBehavioralOptimalPair_of_isPerfectInformation hPI
  exact ⟨v, Γ.isBehavioralValueVector_of_isBehavioralOptimalPair hopt⟩

/-- **Unconditional Theorem 1 (`main.tex`, ,
lines 225–388)**: every finite zero-sum two-person perfect information semi-Markov game has a
value vector `v : S → ℝ` and an optimal pure semi-stationary strategy pair
`(fstar, gstar) ∈ ξ₁^{sp} × ξ₂^{sp}` under limiting ratio average payoffs, without assuming
equation (256). -/
theorem exists_isOptimalPureSemiStationaryPair_of_isPerfectInformation
    [∀ s, DecidableEq (A s)] [∀ s, DecidableEq (B s)]
    {Γ : FiniteSemiMarkovGame S A B} {S₁ S₂ : Finset S}
    (hPI : Γ.IsPerfectInformation S₁ S₂) :
    ∃ (fstar : PureSemiStationaryStrategyI S A)
      (gstar : PureSemiStationaryStrategyII S B)
      (v : S → ℝ),
      Γ.IsOptimalPureSemiStationaryPair fstar gstar v := by
  obtain ⟨fstar, gstar, v, hopt⟩ :=
    Γ.exists_isBehavioralOptimalPair_of_isPerfectInformation hPI
  rw [FiniteSemiMarkovGame.isBehavioralOptimalPair_def] at hopt
  refine ⟨fstar, gstar, v, ?_⟩
  rw [FiniteSemiMarkovGame.isOptimalPureSemiStationaryPair_def]
  intro s₀
  have hle_col : ∀ g' : PureStationaryStrategyII S B,
      v s₀ ≤ Γ.purePayoffMatrix s₀ (fstar s₀) g' := by
    intro g'
    have h := (hopt s₀).1 ((PureStationaryStrategyII.toStationary g').toBehavioral A)
    rw [Γ.behavioralPayoff_semiStationary_left s₀
        (PureSemiStationaryStrategyI.toSemiStationary fstar),
      PureSemiStationaryStrategyI.toSemiStationary_apply,
      Γ.behavioralPayoff_eq_cesaroRatioPayoff s₀,
      ← Γ.purePayoffMatrix_def] at h
    exact h
  have hrow_le : ∀ f' : PureStationaryStrategyI S A,
      Γ.purePayoffMatrix s₀ f' (gstar s₀) ≤ v s₀ := by
    intro f'
    have h := (hopt s₀).2 ((PureStationaryStrategyI.toStationary f').toBehavioral B)
    rw [Γ.behavioralPayoff_semiStationary_right s₀ _
        (PureSemiStationaryStrategyII.toSemiStationary gstar),
      PureSemiStationaryStrategyII.toSemiStationary_apply,
      Γ.behavioralPayoff_eq_cesaroRatioPayoff s₀,
      ← Γ.purePayoffMatrix_def] at h
    exact h
  have hv_eq : v s₀ = Γ.purePayoffMatrix s₀ (fstar s₀) (gstar s₀) :=
    le_antisymm (hle_col (gstar s₀)) (hrow_le (fstar s₀))
  exact ⟨isPureMatrixSaddlePoint_iff.mpr
    ⟨fun f' ↦ (hrow_le f').trans_eq hv_eq, fun g' ↦ hv_eq.symm.trans_le (hle_col g')⟩,
    hv_eq⟩

end MainTheorems

end FiniteSemiMarkovGame

section ConcreteBehavioralOptimality

/-- Full behavioral optimality over `Π₁ × Π₂` for the 3-state counterexample
`threeStateCounterexamplePISMG`: `(fun _ ↦ threeStatePureI 1 0, fun _ ↦ threeStatePureII 0)`
is optimal with value `1` at every initial state against all behavioral strategies. -/
theorem isBehavioralOptimalPair_threeStateCounterexamplePISMG :
    threeStateCounterexamplePISMG.IsBehavioralOptimalPair
      ((PureSemiStationaryStrategyI.toSemiStationary
        (fun _ : Fin 3 ↦ threeStatePureI 1 0)).toSemiMarkov.toBehavioral ThreeStateActionII)
      ((PureSemiStationaryStrategyII.toSemiStationary
        (fun _ : Fin 3 ↦ threeStatePureII 0)).toSemiMarkov.toBehavioral ThreeStateActionI)
      (fun _ ↦ 1) := by
  rw [FiniteSemiMarkovGame.isBehavioralOptimalPair_def]
  intro s₀
  have hclosed : ∀ s ∈ (Finset.univ : Finset (Fin 3)),
      ∀ (i : ThreeStateActionI s) (j : ThreeStateActionII s) (s' : Fin 3),
        s' ∉ (Finset.univ : Finset (Fin 3)) →
        threeStateCounterexamplePISMG.transitionProb s i j s' = 0 :=
    fun _ _ _ _ _ hs' ↦ (hs' (Finset.mem_univ _)).elim
  let g : Fin 3 → ℝ := fun _ ↦ 0
  let pot : Fin 3 → ℝ := ![1, 1, 0]
  refine ⟨fun π₂ ↦ ?_, fun π₁ ↦ ?_⟩
  · rw [threeStateCounterexamplePISMG.behavioralPayoff_semiStationary_left s₀
        (PureSemiStationaryStrategyI.toSemiStationary
          (fun _ : Fin 3 ↦ threeStatePureI 1 0)) π₂,
      PureSemiStationaryStrategyI.toSemiStationary_apply]
    refine threeStateCounterexamplePISMG.behavioralPayoff_ge_of_gain_bias s₀ Finset.univ
      (Finset.mem_univ s₀) hclosed 1 (threeStatePureI 1 0) g pot rfl
      (fun s _ j ↦ by simp [g]) (fun s _ j ↦ ?_) π₂
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
    rcases hs with rfl | rfl | rfl <;> fin_cases j <;>
      simp [g, pot] <;> norm_num
  · rw [threeStateCounterexamplePISMG.behavioralPayoff_semiStationary_right s₀ π₁
        (PureSemiStationaryStrategyII.toSemiStationary (fun _ : Fin 3 ↦ threeStatePureII 0)),
      PureSemiStationaryStrategyII.toSemiStationary_apply]
    refine threeStateCounterexamplePISMG.behavioralPayoff_le_of_gain_bias s₀ Finset.univ
      (Finset.mem_univ s₀) hclosed 1 (threeStatePureII 0) g pot rfl
      (fun s _ i ↦ by simp [g]) (fun s _ i ↦ ?_) π₁
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
    rcases hs with rfl | rfl | rfl <;> fin_cases i <;>
      simp [g, pot] <;> norm_num

/-- Full behavioral optimality over `Π₁ × Π₂` for the Section 5 example `sectionFivePISMG`:
`(sectionFiveOptimalI, sectionFiveOptimalII)` is optimal with value `sectionFiveValueVector`
(`![154/67, 154/67, 29/10, 364/137]`) against all behavioral strategies `Π₁ × Π₂`. -/
theorem isBehavioralOptimalPair_sectionFivePISMG :
    sectionFivePISMG.IsBehavioralOptimalPair
      ((PureSemiStationaryStrategyI.toSemiStationary
        sectionFiveOptimalI).toSemiMarkov.toBehavioral SectionFiveActionII)
      ((PureSemiStationaryStrategyII.toSemiStationary
        sectionFiveOptimalII).toSemiMarkov.toBehavioral SectionFiveActionI)
      sectionFiveValueVector := by
  have hclosed01 : ∀ s ∈ ({0, 1} : Finset (Fin 4)),
      ∀ (i : SectionFiveActionI s) (j : SectionFiveActionII s) (s' : Fin 4),
        s' ∉ ({0, 1} : Finset (Fin 4)) →
        sectionFivePISMG.transitionProb s i j s' = 0 := by
    intro s hs i j s' hs'
    rw [sectionFivePISMG_transitionProb]
    have hs_cases : s = 0 ∨ s = 1 := by fin_cases s <;> simp at hs ⊢
    have hs'_cases : s' = 2 ∨ s' = 3 := by fin_cases s' <;> simp at hs' ⊢
    rcases hs_cases with rfl | rfl <;> rcases hs'_cases with rfl | rfl <;> simp
  have hclosed2 : ∀ s ∈ ({2} : Finset (Fin 4)),
      ∀ (i : SectionFiveActionI s) (j : SectionFiveActionII s) (s' : Fin 4),
        s' ∉ ({2} : Finset (Fin 4)) →
        sectionFivePISMG.transitionProb s i j s' = 0 := by
    intro s hs i j s' hs'
    rw [sectionFivePISMG_transitionProb]
    have hs_eq : s = 2 := Finset.mem_singleton.mp hs
    subst hs_eq
    have hs'_cases : s' = 0 ∨ s' = 1 ∨ s' = 3 := by fin_cases s' <;> simp at hs' ⊢
    rcases hs'_cases with rfl | rfl | rfl <;> simp
  have hclosedAll : ∀ s ∈ (Finset.univ : Finset (Fin 4)),
      ∀ (i : SectionFiveActionI s) (j : SectionFiveActionII s) (s' : Fin 4),
        s' ∉ (Finset.univ : Finset (Fin 4)) →
        sectionFivePISMG.transitionProb s i j s' = 0 :=
    fun _ _ _ _ _ hs' ↦ (hs' (Finset.mem_univ _)).elim
  rw [FiniteSemiMarkovGame.isBehavioralOptimalPair_def]
  intro s₀
  have hs₀_cases : s₀ = 0 ∨ s₀ = 1 ∨ s₀ = 2 ∨ s₀ = 3 := by fin_cases s₀ <;> simp
  rcases hs₀_cases with rfl | rfl | rfl | rfl
  · let g0 : Fin 4 → ℝ := fun _ ↦ 0
    let p0 : Fin 4 → ℝ := ![-537 / 335, 0, 0, 0]
    refine ⟨fun π₂ ↦ ?_, fun π₁ ↦ ?_⟩
    · rw [show sectionFiveValueVector 0 = 154 / 67 by simp,
        sectionFivePISMG.behavioralPayoff_semiStationary_left 0
          (PureSemiStationaryStrategyI.toSemiStationary sectionFiveOptimalI) π₂,
        PureSemiStationaryStrategyI.toSemiStationary_apply]
      refine sectionFivePISMG.behavioralPayoff_ge_of_gain_bias 0 {0, 1} (by simp) hclosed01
        (154 / 67) (sectionFiveOptimalI 0) g0 p0 rfl
        (fun s _ j ↦ by simp [g0]) (fun s hs j ↦ ?_) π₂
      have hs_cases : s = 0 ∨ s = 1 := by fin_cases s <;> simp at hs ⊢
      rcases hs_cases with rfl | rfl <;> fin_cases j <;>
        simp [g0, p0, Fin.sum_univ_four] <;> norm_num
    · rw [show sectionFiveValueVector 0 = 154 / 67 by simp,
        sectionFivePISMG.behavioralPayoff_semiStationary_right 0 π₁
          (PureSemiStationaryStrategyII.toSemiStationary sectionFiveOptimalII),
        PureSemiStationaryStrategyII.toSemiStationary_apply]
      refine sectionFivePISMG.behavioralPayoff_le_of_gain_bias 0 {0, 1} (by simp) hclosed01
        (154 / 67) (sectionFiveOptimalII 0) g0 p0 rfl
        (fun s _ i ↦ by simp [g0]) (fun s hs i ↦ ?_) π₁
      have hs_cases : s = 0 ∨ s = 1 := by fin_cases s <;> simp at hs ⊢
      rcases hs_cases with rfl | rfl <;> fin_cases i <;>
        simp [g0, p0, Fin.sum_univ_four] <;> norm_num
  · let g1 : Fin 4 → ℝ := fun _ ↦ 0
    let p1 : Fin 4 → ℝ := ![-537 / 335, 0, 0, 0]
    refine ⟨fun π₂ ↦ ?_, fun π₁ ↦ ?_⟩
    · rw [show sectionFiveValueVector 1 = 154 / 67 by simp,
        sectionFivePISMG.behavioralPayoff_semiStationary_left 1
          (PureSemiStationaryStrategyI.toSemiStationary sectionFiveOptimalI) π₂,
        PureSemiStationaryStrategyI.toSemiStationary_apply]
      refine sectionFivePISMG.behavioralPayoff_ge_of_gain_bias 1 {0, 1} (by simp) hclosed01
        (154 / 67) (sectionFiveOptimalI 1) g1 p1 rfl
        (fun s _ j ↦ by simp [g1]) (fun s hs j ↦ ?_) π₂
      have hs_cases : s = 0 ∨ s = 1 := by fin_cases s <;> simp at hs ⊢
      rcases hs_cases with rfl | rfl <;> fin_cases j <;>
        simp [g1, p1, Fin.sum_univ_four] <;> norm_num
    · rw [show sectionFiveValueVector 1 = 154 / 67 by simp,
        sectionFivePISMG.behavioralPayoff_semiStationary_right 1 π₁
          (PureSemiStationaryStrategyII.toSemiStationary sectionFiveOptimalII),
        PureSemiStationaryStrategyII.toSemiStationary_apply]
      refine sectionFivePISMG.behavioralPayoff_le_of_gain_bias 1 {0, 1} (by simp) hclosed01
        (154 / 67) (sectionFiveOptimalII 1) g1 p1 rfl
        (fun s _ i ↦ by simp [g1]) (fun s hs i ↦ ?_) π₁
      have hs_cases : s = 0 ∨ s = 1 := by fin_cases s <;> simp at hs ⊢
      rcases hs_cases with rfl | rfl <;> fin_cases i <;>
        simp [g1, p1, Fin.sum_univ_four] <;> norm_num
  · let z2 : Fin 4 → ℝ := fun _ ↦ 0
    refine ⟨fun π₂ ↦ ?_, fun π₁ ↦ ?_⟩
    · rw [show sectionFiveValueVector 2 = 29 / 10 by simp,
        sectionFivePISMG.behavioralPayoff_semiStationary_left 2
          (PureSemiStationaryStrategyI.toSemiStationary sectionFiveOptimalI) π₂,
        PureSemiStationaryStrategyI.toSemiStationary_apply]
      refine sectionFivePISMG.behavioralPayoff_ge_of_gain_bias 2 {2} (by simp) hclosed2
        (29 / 10) (sectionFiveOptimalI 2) z2 z2 rfl
        (fun s _ j ↦ by simp [z2]) (fun s hs j ↦ ?_) π₂
      have hs_eq : s = 2 := Finset.mem_singleton.mp hs
      subst hs_eq
      fin_cases j <;> simp [z2] <;> norm_num
    · rw [show sectionFiveValueVector 2 = 29 / 10 by simp,
        sectionFivePISMG.behavioralPayoff_semiStationary_right 2 π₁
          (PureSemiStationaryStrategyII.toSemiStationary sectionFiveOptimalII),
        PureSemiStationaryStrategyII.toSemiStationary_apply]
      refine sectionFivePISMG.behavioralPayoff_le_of_gain_bias 2 {2} (by simp) hclosed2
        (29 / 10) (sectionFiveOptimalII 2) z2 z2 rfl
        (fun s _ i ↦ by simp [z2]) (fun s hs i ↦ ?_) π₁
      have hs_eq : s = 2 := Finset.mem_singleton.mp hs
      subst hs_eq
      fin_cases i; simp [z2]; norm_num
  · let g3 : Fin 4 → ℝ := ![-47 / 137, -47 / 137, 47 / 137, 0]
    let phi3 : Fin 4 → ℝ := ![-1077 / 685, 0, 0, -2341 / 1370]
    let psi3 : Fin 4 → ℝ := ![-1077 / 685, 0, 0, -2877 / 1370]
    refine ⟨fun π₂ ↦ ?_, fun π₁ ↦ ?_⟩
    · rw [show sectionFiveValueVector 3 = 364 / 137 by simp,
        sectionFivePISMG.behavioralPayoff_semiStationary_left 3
          (PureSemiStationaryStrategyI.toSemiStationary sectionFiveOptimalI) π₂,
        PureSemiStationaryStrategyI.toSemiStationary_apply]
      refine sectionFivePISMG.behavioralPayoff_ge_of_gain_bias 3 Finset.univ (Finset.mem_univ 3)
        hclosedAll (364 / 137) (sectionFiveOptimalI 3) g3 psi3 rfl
        (fun s _ j ↦ by
          have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
          rcases hs_cases with rfl | rfl | rfl | rfl <;> fin_cases j <;>
            simp [g3, Fin.sum_univ_four] <;> norm_num)
        (fun s _ j ↦ ?_) π₂
      have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
      rcases hs_cases with rfl | rfl | rfl | rfl <;> fin_cases j <;>
        simp [g3, psi3, Fin.sum_univ_four] <;> norm_num
    · rw [show sectionFiveValueVector 3 = 364 / 137 by simp,
        sectionFivePISMG.behavioralPayoff_semiStationary_right 3 π₁
          (PureSemiStationaryStrategyII.toSemiStationary sectionFiveOptimalII),
        PureSemiStationaryStrategyII.toSemiStationary_apply]
      refine sectionFivePISMG.behavioralPayoff_le_of_gain_bias 3 Finset.univ (Finset.mem_univ 3)
        hclosedAll (364 / 137) (sectionFiveOptimalII 3) g3 phi3 rfl
        (fun s _ i ↦ by
          have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
          rcases hs_cases with rfl | rfl | rfl | rfl <;> fin_cases i <;>
            simp [g3, Fin.sum_univ_four] <;> norm_num)
        (fun s _ i ↦ ?_) π₁
      have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by fin_cases s <;> simp
      rcases hs_cases with rfl | rfl | rfl | rfl <;> fin_cases i <;>
        simp [g3, phi3, Fin.sum_univ_four] <;> norm_num

end ConcreteBehavioralOptimality

end Papers.arxiv_2201_00179
