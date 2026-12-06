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

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2201_00179.SemiMarkovGame

/-!
# Discounted Bellman Operator and Resolvent Saddle Points for Finite PISMGs

This module formalizes the discounted Bellman contraction and resolvent saddle-point machinery
used in our unconditional proof of Theorem 1 (`main.tex`,
, lines 225–388) and Definition 3 behavioral optimality (lines 178–183 and 222–223)
from Sagnik Sinha and Kushal Guha Bakshi, *On Zero-Sum Two Person Perfect Information Semi-Markov
Games* (`arXiv:2201.00179v1`):

1. **Reward rewiring and one-step state-action return
   (`Papers.arxiv_2201_00179.FiniteSemiMarkovGame.withReward`,
   `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.bellmanQValue`)**:
   replaces the immediate reward table $r$ (for Dinkelbach perturbations $r - \lambda \bar{\tau}$)
   while preserving transition probabilities, conditional sojourn times, and perfect information.
2. **Discounted Bellman operator, Banach fixed point, and perturbation bounds
   (`Papers.arxiv_2201_00179.FiniteSemiMarkovGame.bellmanOp`,
   `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.contractingWith_bellmanOp`,
   `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.discountedValue`)**:
   for $0 \le \beta < 1$, the minimax/maximin operator $T_{\beta}$ is a $\beta$-contraction on
   $S \to \mathbb{R}$, yielding a unique discounted value vector $V_{\beta}$ satisfying Lipschitz
   perturbation bounds (`dist_discountedValue_le_of_bellmanOp_sub_le`,
   `abs_one_sub_mul_discountedValue_sub_le`).
3. **Pure resolvent calculus and discounted saddle points
   (`Papers.arxiv_2201_00179.FiniteSemiMarkovGame.pureBellmanOp`,
   `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.pureDiscountedValue`,
   `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.exists_discounted_saddle_pair`)**:
   proves invertibility and monotonicity of $(I - \beta Q(f_0, g_0))^{-1}$ and constructs pure
   stationary $\beta$-discounted saddle points $(f_{\beta}, g_{\beta}) \in F_1^s \times F_2^s$ for
   every finite PISMG.

## Main declarations

* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.bellmanQValue`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.bellmanQValue_def`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.withReward`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.withReward_transitionProb`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.withReward_expectedSojourn`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.withReward_reward`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.withReward_transitionMatrix`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.withReward_isPerfectInformation`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.bellmanOp`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.bellmanOp_def`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.contractingWith_bellmanOp`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.discountedValue`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.discountedValue_isFixedPt`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.dist_discountedValue_le_of_bellmanOp_sub_le`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.abs_one_sub_mul_discountedValue_sub_le`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.pureBellmanOp`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.pureBellmanOp_def`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.pureBellmanOp_apply`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.pureDiscountedValue`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.pureDiscountedValue_def`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.pureDiscountedValue_eq_mulVec`.
* `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.isUnit_one_sub_smul_stochastic`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.resolvent_sub_le_of_pureBellmanOp_le`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.pureDiscountedValue_le_of_le_pureBellmanOp`,
  `Papers.arxiv_2201_00179.FiniteSemiMarkovGame.exists_discounted_saddle_pair`.

## Source correspondence

* `main.tex`:
  * Section 3, Theorem 1 (, lines 225–388) and Definition 3 behavioral optimality
    (lines 178–183, 222–223): discounted contraction and pure saddle-point foundation leading to
    unconditional Blackwell and multichain optimal pairs.

## Formalization notes

None in this auxiliary discounted-Bellman module; see
`Papers/arxiv_2201_00179/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2201_00179

open Filter Finset Function Matrix Preorder ProbabilityTheory
open scoped BigOperators Matrix NNReal Topology

namespace FiniteSemiMarkovGame

section GameRewiring

variable {S : Type*} [Fintype S] {A B : S → Type*}

/-- State-action one-step discounted return
$r(s, i, j) + \beta \sum_{s'} q(s' \mid s, i, j) V(s')$ for a discounted Markov game. -/
noncomputable def bellmanQValue (Γ : FiniteSemiMarkovGame S A B) (β : ℝ) (V : S → ℝ)
    (s : S) (i : A s) (j : B s) : ℝ :=
  Γ.reward s i j + β * ∑ s' : S, Γ.transitionProb s i j s' * V s'

theorem bellmanQValue_def (Γ : FiniteSemiMarkovGame S A B) (β : ℝ) (V : S → ℝ)
    (s : S) (i : A s) (j : B s) :
    Γ.bellmanQValue β V s i j =
      Γ.reward s i j + β * ∑ s' : S, Γ.transitionProb s i j s' * V s' := by
  rfl

/-- Replace the reward vector of `Γ` while keeping states, action spaces, transition
probabilities, and conditional sojourn times unchanged (for Dinkelbach rewards
$r - \lambda \bar{\tau}$). -/
def withReward (Γ : FiniteSemiMarkovGame S A B) (rNew : ∀ s : S, A s → B s → ℝ) :
    FiniteSemiMarkovGame S A B where
  transitionProb := Γ.transitionProb
  transitionProb_nonneg := Γ.transitionProb_nonneg
  sum_transitionProb := Γ.sum_transitionProb
  condSojournMean := Γ.condSojournMean
  condSojournMean_nonneg := Γ.condSojournMean_nonneg
  sum_transitionProb_mul_condSojournMean_pos := Γ.sum_transitionProb_mul_condSojournMean_pos
  reward := rNew

@[simp, grind =]
theorem withReward_transitionProb (Γ : FiniteSemiMarkovGame S A B)
    (rNew : ∀ s : S, A s → B s → ℝ) (s : S) (i : A s) (j : B s) (s' : S) :
    (Γ.withReward rNew).transitionProb s i j s' = Γ.transitionProb s i j s' := by
  rfl

@[simp, grind =]
theorem withReward_expectedSojourn (Γ : FiniteSemiMarkovGame S A B)
    (rNew : ∀ s : S, A s → B s → ℝ) (s : S) (i : A s) (j : B s) :
    (Γ.withReward rNew).expectedSojourn s i j = Γ.expectedSojourn s i j := by
  rw [expectedSojourn_def, expectedSojourn_def]
  rfl

@[simp, grind =]
theorem withReward_reward (Γ : FiniteSemiMarkovGame S A B)
    (rNew : ∀ s : S, A s → B s → ℝ) (s : S) (i : A s) (j : B s) :
    (Γ.withReward rNew).reward s i j = rNew s i j := by
  rfl

section ActionFinite

variable [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

@[simp, grind =]
theorem withReward_transitionMatrix (Γ : FiniteSemiMarkovGame S A B)
    (rNew : ∀ s : S, A s → B s → ℝ) (f : StationaryStrategyI S A)
    (g : StationaryStrategyII S B) :
    (Γ.withReward rNew).transitionMatrix f g = Γ.transitionMatrix f g := by
  ext s s'
  simp only [transitionMatrix_apply, withReward_transitionProb]

theorem withReward_isPerfectInformation [DecidableEq S] {Γ : FiniteSemiMarkovGame S A B}
    {S₁ S₂ : Finset S} (rNew : ∀ s : S, A s → B s → ℝ) :
    (Γ.withReward rNew).IsPerfectInformation S₁ S₂ ↔ Γ.IsPerfectInformation S₁ S₂ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

end ActionFinite

end GameRewiring

section OperatorAndResolvent

variable {S : Type*} [Fintype S]
variable {A B : S → Type*}

private lemma abs_bellmanQValue_sub_le (Γ : FiniteSemiMarkovGame S A B) {β : ℝ} (hβ : 0 ≤ β)
    (V W : S → ℝ) (s : S) (i : A s) (j : B s) :
    |Γ.bellmanQValue β V s i j - Γ.bellmanQValue β W s i j| ≤ β * dist V W := by
  rw [bellmanQValue_def, bellmanQValue_def]
  have hdiff :
      (Γ.reward s i j + β * ∑ s' : S, Γ.transitionProb s i j s' * V s') -
        (Γ.reward s i j + β * ∑ s' : S, Γ.transitionProb s i j s' * W s') =
      β * ∑ s' : S, Γ.transitionProb s i j s' * (V s' - W s') := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  calc
    |∑ s' : S, Γ.transitionProb s i j s' * (V s' - W s')|
        ≤ ∑ s' : S, |Γ.transitionProb s i j s' * (V s' - W s')| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s' : S, Γ.transitionProb s i j s' * |V s' - W s'| :=
          Finset.sum_congr rfl fun s' _ ↦ by
            rw [abs_mul, abs_of_nonneg (Γ.transitionProb_nonneg s i j s')]
    _ ≤ ∑ s' : S, Γ.transitionProb s i j s' * dist V W :=
          Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left
              (Real.dist_eq (V s') (W s') ▸ dist_le_pi_dist V W s')
              (Γ.transitionProb_nonneg s i j s')
    _ = dist V W := by rw [← Finset.sum_mul, Γ.sum_transitionProb s i j, one_mul]

section ActionFintype

variable [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]

section BellmanContraction

variable [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]

/-- **Perfect-information discounted Bellman operator** $T_{\beta} V(s)$ on $S \to \mathbb{R}$:
for each state $s \in S$,
$$T_{\beta} V(s) = \max_{i \in A(s)} \min_{j \in B(s)} \bigl(r(s, i, j) +
  \beta \sum_{s'} q(s' \mid s, i, j) V(s')\bigr).$$ -/
noncomputable def bellmanOp (Γ : FiniteSemiMarkovGame S A B) (β : ℝ) (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : A s ↦
    Finset.univ.inf' Finset.univ_nonempty fun j : B s ↦
      Γ.bellmanQValue β V s i j

theorem bellmanOp_def (Γ : FiniteSemiMarkovGame S A B) (β : ℝ) (V : S → ℝ) (s : S) :
    Γ.bellmanOp β V s =
      Finset.univ.sup' Finset.univ_nonempty fun i : A s ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : B s ↦
          Γ.bellmanQValue β V s i j := by
  rfl

private lemma bellmanOp_eq_sup'_of_mem_S1 [DecidableEq S] {Γ : FiniteSemiMarkovGame S A B}
    {S₁ S₂ : Finset S} (hPI : Γ.IsPerfectInformation S₁ S₂) (β : ℝ) (V : S → ℝ)
    {s : S} (hs : s ∈ S₁) :
    Γ.bellmanOp β V s =
      Finset.univ.sup' Finset.univ_nonempty fun i : A s ↦
        Γ.bellmanQValue β V s i (Classical.arbitrary (B s)) := by
  have := hPI.subsingleton_B hs
  rw [bellmanOp_def]
  refine congr_arg (Finset.univ.sup' Finset.univ_nonempty) ?_
  funext i
  refine le_antisymm ?_ ?_
  · exact Finset.inf'_le (fun j : B s ↦ Γ.bellmanQValue β V s i j) (Finset.mem_univ _)
  · rw [Finset.le_inf'_iff]
    intro j _
    rw [Subsingleton.elim j (Classical.arbitrary (B s))]

private lemma bellmanOp_eq_inf'_of_mem_S2 [DecidableEq S] {Γ : FiniteSemiMarkovGame S A B}
    {S₁ S₂ : Finset S} (hPI : Γ.IsPerfectInformation S₁ S₂) (β : ℝ) (V : S → ℝ)
    {s : S} (hs : s ∈ S₂) :
    Γ.bellmanOp β V s =
      Finset.univ.inf' Finset.univ_nonempty fun j : B s ↦
        Γ.bellmanQValue β V s (Classical.arbitrary (A s)) j := by
  have := hPI.subsingleton_A hs
  rw [bellmanOp_def]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]
    intro i _
    rw [Subsingleton.elim i (Classical.arbitrary (A s))]
  · exact Finset.le_sup'
      (fun i : A s ↦ Finset.univ.inf' Finset.univ_nonempty
        fun j : B s ↦ Γ.bellmanQValue β V s i j)
      (Finset.mem_univ (Classical.arbitrary (A s)))

private lemma bellmanOp_sub_le (Γ : FiniteSemiMarkovGame S A B) {β : ℝ} (hβ : 0 ≤ β)
    (V W : S → ℝ) (s : S) :
    Γ.bellmanOp β V s - Γ.bellmanOp β W s ≤ β * dist V W := by
  rw [bellmanOp_def, bellmanOp_def, sub_le_iff_le_add, Finset.sup'_le_iff]
  intro i _
  have hi :
      (Finset.univ.inf' Finset.univ_nonempty fun j : B s ↦ Γ.bellmanQValue β V s i j) ≤
        (Finset.univ.inf' Finset.univ_nonempty fun j : B s ↦ Γ.bellmanQValue β W s i j) +
          β * dist V W := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : B s ↦ Γ.bellmanQValue β W s i j)
    have hinf_le := Finset.inf'_le (fun j : B s ↦ Γ.bellmanQValue β V s i j) (Finset.mem_univ j₀)
    have hq_le := (abs_le.mp (Γ.abs_bellmanQValue_sub_le hβ V W s i j₀)).2
    linarith
  have hsup :
      (Finset.univ.inf' Finset.univ_nonempty fun j : B s ↦ Γ.bellmanQValue β W s i j) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun i' : A s ↦ Finset.univ.inf' Finset.univ_nonempty fun j : B s ↦
            Γ.bellmanQValue β W s i' j) :=
    Finset.le_sup'
      (fun i' : A s ↦ Finset.univ.inf' Finset.univ_nonempty fun j : B s ↦
        Γ.bellmanQValue β W s i' j)
      (Finset.mem_univ i)
  linarith

/-- For $0 \le \beta < 1$, the Bellman operator `Γ.bellmanOp β` is a `ContractingWith` map on
$S \to \mathbb{R}$ with contraction factor $\beta$ (in the sup metric). -/
theorem contractingWith_bellmanOp (Γ : FiniteSemiMarkovGame S A B)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith (⟨β, hβ₀⟩ : ℝ≥0) (Γ.bellmanOp β) := by
  let K : ℝ≥0 := ⟨β, hβ₀⟩
  change ContractingWith K (Γ.bellmanOp β)
  refine ⟨by exact_mod_cast hβ₁, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro V W
  change dist (Γ.bellmanOp β V) (Γ.bellmanOp β W) ≤ β * dist V W
  rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]
  intro s
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, Γ.bellmanOp_sub_le hβ₀ V W s⟩
  have hrev := Γ.bellmanOp_sub_le hβ₀ W V s
  rw [dist_comm] at hrev
  linarith

/-- Unique fixed point $V_{\beta} \in S \to \mathbb{R}$ of the $\beta$-discounted Bellman operator
`Γ.bellmanOp β` via Banach's fixed-point theorem (`ContractingWith.fixedPoint`). -/
noncomputable def discountedValue (Γ : FiniteSemiMarkovGame S A B)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : S → ℝ :=
  (Γ.contractingWith_bellmanOp hβ₀ hβ₁).fixedPoint

theorem discountedValue_isFixedPt (Γ : FiniteSemiMarkovGame S A B)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Γ.bellmanOp β (Γ.discountedValue hβ₀ hβ₁) = Γ.discountedValue hβ₀ hβ₁ :=
  (Γ.contractingWith_bellmanOp hβ₀ hβ₁).fixedPoint_isFixedPt

/-- Banach perturbation estimate for discounted value vectors: if two games differ by at most `C`
under `bellmanOp β` at `Γ₂.discountedValue hβ₀ hβ₁`, then
`(1 - β) * dist (Γ₁.discountedValue hβ₀ hβ₁) (Γ₂.discountedValue hβ₀ hβ₁) ≤ C`. -/
theorem dist_discountedValue_le_of_bellmanOp_sub_le (Γ₁ Γ₂ : FiniteSemiMarkovGame S A B)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {C : ℝ} (hC : 0 ≤ C)
    (hdiff : ∀ s : S,
      |Γ₁.bellmanOp β (Γ₂.discountedValue hβ₀ hβ₁) s -
        Γ₂.bellmanOp β (Γ₂.discountedValue hβ₀ hβ₁) s| ≤ C) :
    (1 - β) * dist (Γ₁.discountedValue hβ₀ hβ₁) (Γ₂.discountedValue hβ₀ hβ₁) ≤ C := by
  let V₁ := Γ₁.discountedValue hβ₀ hβ₁
  let V₂ := Γ₂.discountedValue hβ₀ hβ₁
  have hfix₁ : Γ₁.bellmanOp β V₁ = V₁ := Γ₁.discountedValue_isFixedPt hβ₀ hβ₁
  have hfix₂ : Γ₂.bellmanOp β V₂ = V₂ := Γ₂.discountedValue_isFixedPt hβ₀ hβ₁
  have hcon :=
    lipschitzWith_iff_dist_le_mul.mp (Γ₁.contractingWith_bellmanOp hβ₀ hβ₁).2 V₁ V₂
  have hhop : dist (Γ₁.bellmanOp β V₂) (Γ₂.bellmanOp β V₂) ≤ C := by
    rw [dist_pi_le_iff hC]
    intro s
    simpa only [Real.dist_eq] using hdiff s
  have htri : dist V₁ V₂ ≤ β * dist V₁ V₂ + C := by
    calc
      dist V₁ V₂ = dist (Γ₁.bellmanOp β V₁) (Γ₂.bellmanOp β V₂) := by rw [hfix₁, hfix₂]
      _ ≤ dist (Γ₁.bellmanOp β V₁) (Γ₁.bellmanOp β V₂) +
            dist (Γ₁.bellmanOp β V₂) (Γ₂.bellmanOp β V₂) := dist_triangle _ _ _
      _ ≤ β * dist V₁ V₂ + C := add_le_add hcon hhop
  change (1 - β) * dist V₁ V₂ ≤ C
  linarith

/-- Coordinatewise normalized Banach perturbation bound
`|(1 - β) * V₁(s) - (1 - β) * V₂(s)| ≤ C`. -/
theorem abs_one_sub_mul_discountedValue_sub_le (Γ₁ Γ₂ : FiniteSemiMarkovGame S A B)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {C : ℝ} (hC : 0 ≤ C)
    (hdiff : ∀ s : S,
      |Γ₁.bellmanOp β (Γ₂.discountedValue hβ₀ hβ₁) s -
        Γ₂.bellmanOp β (Γ₂.discountedValue hβ₀ hβ₁) s| ≤ C) (s : S) :
    |(1 - β) * Γ₁.discountedValue hβ₀ hβ₁ s -
      (1 - β) * Γ₂.discountedValue hβ₀ hβ₁ s| ≤ C := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁.le
  have hdist := dist_discountedValue_le_of_bellmanOp_sub_le Γ₁ Γ₂ hβ₀ hβ₁ hC hdiff
  have hcoord :
      |Γ₁.discountedValue hβ₀ hβ₁ s - Γ₂.discountedValue hβ₀ hβ₁ s| ≤
        dist (Γ₁.discountedValue hβ₀ hβ₁) (Γ₂.discountedValue hβ₀ hβ₁) :=
    Real.dist_eq (Γ₁.discountedValue hβ₀ hβ₁ s) (Γ₂.discountedValue hβ₀ hβ₁ s) ▸
      dist_le_pi_dist (Γ₁.discountedValue hβ₀ hβ₁) (Γ₂.discountedValue hβ₀ hβ₁) s
  calc
    |(1 - β) * Γ₁.discountedValue hβ₀ hβ₁ s - (1 - β) * Γ₂.discountedValue hβ₀ hβ₁ s|
        = (1 - β) * |Γ₁.discountedValue hβ₀ hβ₁ s - Γ₂.discountedValue hβ₀ hβ₁ s| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg h1β]
    _ ≤ (1 - β) * dist (Γ₁.discountedValue hβ₀ hβ₁) (Γ₂.discountedValue hβ₀ hβ₁) :=
          mul_le_mul_of_nonneg_left hcoord h1β
    _ ≤ C := hdist

end BellmanContraction

end ActionFintype

/-- Pure-strategy Bellman operator
$T_{\beta}^{f_0, g_0} V = r(f_0, g_0) + \beta Q(f_0, g_0) V$. -/
noncomputable def pureBellmanOp (Γ : FiniteSemiMarkovGame S A B) (β : ℝ)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B)
    (V : S → ℝ) (s : S) : ℝ :=
  Γ.bellmanQValue β V s (f₀ s) (g₀ s)

theorem pureBellmanOp_def (Γ : FiniteSemiMarkovGame S A B) (β : ℝ)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) (V : S → ℝ) :
    Γ.pureBellmanOp β f₀ g₀ V = fun s ↦ Γ.bellmanQValue β V s (f₀ s) (g₀ s) := by
  rfl

@[simp, grind =]
theorem pureBellmanOp_apply (Γ : FiniteSemiMarkovGame S A B) (β : ℝ)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B)
    (V : S → ℝ) (s : S) :
    Γ.pureBellmanOp β f₀ g₀ V s = Γ.bellmanQValue β V s (f₀ s) (g₀ s) := by
  rfl

/-- The discounted value vector of a fixed pure stationary strategy pair $(f_0, g_0)$ is
$(I - \beta Q(f_0, g_0))^{-1} r(f_0, g_0)$. -/
noncomputable def pureDiscountedValue [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (β : ℝ)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) : S → ℝ :=
  let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
  let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
  ((1 : Matrix S S ℝ) -
    β • Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀))⁻¹ *ᵥ
    Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀)

/-- Express `pureDiscountedValue` via `transitionMatrix` and `stationaryReward` for any
`DecidableEq` instances on the action spaces. -/
theorem pureDiscountedValue_eq_mulVec [DecidableEq S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, DecidableEq (A s)] [∀ s, DecidableEq (B s)] (Γ : FiniteSemiMarkovGame S A B) (β : ℝ)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) :
    Γ.pureDiscountedValue β f₀ g₀ =
      ((1 : Matrix S S ℝ) -
        β • Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
          (PureStationaryStrategyII.toStationary g₀))⁻¹ *ᵥ
        Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
          (PureStationaryStrategyII.toStationary g₀) := by
  dsimp only [pureDiscountedValue]
  have hdecA : (fun s ↦ Classical.decEq (A s)) = (inferInstance : ∀ s, DecidableEq (A s)) :=
    funext fun s ↦ Subsingleton.elim _ _
  have hdecB : (fun s ↦ Classical.decEq (B s)) = (inferInstance : ∀ s, DecidableEq (B s)) :=
    funext fun s ↦ Subsingleton.elim _ _
  rw [hdecA, hdecB]

/-- Explicit coordinate formula for `pureDiscountedValue` directly in terms of `transitionProb`
and `reward`. -/
theorem pureDiscountedValue_def [DecidableEq S] [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B) (β : ℝ)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B) :
    Γ.pureDiscountedValue β f₀ g₀ =
      ((1 : Matrix S S ℝ) - β • Matrix.of fun s s' ↦ Γ.transitionProb s (f₀ s) (g₀ s) s')⁻¹ *ᵥ
        fun s ↦ Γ.reward s (f₀ s) (g₀ s) := by
  let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
  let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
  rw [pureDiscountedValue_eq_mulVec]
  have hQ : Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀) =
      Matrix.of fun s s' ↦ Γ.transitionProb s (f₀ s) (g₀ s) s' := by
    ext s s'
    exact Γ.transitionMatrix_pure f₀ g₀ s s'
  have hr : Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
      (PureStationaryStrategyII.toStationary g₀) = fun s ↦ Γ.reward s (f₀ s) (g₀ s) := by
    ext s
    exact Γ.stationaryReward_pure f₀ g₀ s
  rw [hQ, hr]

/-- For any row-stochastic matrix $Q$ and $0 \le \beta < 1$, $(I - \beta Q)$ is nonsingular. -/
theorem isUnit_one_sub_smul_stochastic [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    IsUnit ((1 : Matrix S S ℝ) - β • Q).det := by
  rw [← isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  rw [← sub_eq_zero]
  set v := v₁ - v₂
  have hv0 : ((1 : Matrix S S ℝ) - β • Q) *ᵥ v = 0 := by
    simp only [v, Matrix.mulVec_sub, hv, sub_self]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hv0
  by_contra hne
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hne
  have hle : ‖v‖ ≤ β * ‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hβ₀ (norm_nonneg v))]
    intro s
    have hs := congr_fun hv0 s
    rw [hs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ₀]
    refine mul_le_mul_of_nonneg_left ?_ hβ₀
    calc
      |(Q *ᵥ v) s| = |∑ s' : S, Q s s' * v s'| := rfl
      _ ≤ ∑ s' : S, |Q s s' * v s'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, Q s s' * |v s'| :=
            Finset.sum_congr rfl fun s' _ ↦ by
              rw [abs_mul, abs_of_nonneg (hQ.nonneg s s')]
      _ ≤ ∑ s' : S, Q s s' * ‖v‖ :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (Real.norm_eq_abs (v s') ▸ norm_le_pi_norm v s')
                (hQ.nonneg s s')
      _ = ‖v‖ := by rw [← Finset.sum_mul, hQ.row_sum s, one_mul]
  nlinarith

private lemma resolvent_nonneg_mulVec [DecidableEq S] {Q : Matrix S S ℝ}
    (hQ : IsStochasticMatrix Q) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) :
    ∀ s, 0 ≤ (((1 : Matrix S S ℝ) - β • Q)⁻¹ *ᵥ w) s := by
  let T : (S → ℝ) → (S → ℝ) := fun V s ↦ w s + β * ∑ s' : S, Q s s' * V s'
  let K : ℝ≥0 := ⟨β, hβ₀⟩
  have hT : ContractingWith K T := by
    refine ⟨by exact_mod_cast hβ₁, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro V₁ V₂
    change dist (T V₁) (T V₂) ≤ β * dist V₁ V₂
    rw [dist_pi_le_iff (mul_nonneg hβ₀ dist_nonneg)]
    intro s
    rw [Real.dist_eq]
    have hdiff : T V₁ s - T V₂ s = β * ∑ s' : S, Q s s' * (V₁ s' - V₂ s') := by
      simp only [T, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hβ₀]
    refine mul_le_mul_of_nonneg_left ?_ hβ₀
    calc
      |∑ s' : S, Q s s' * (V₁ s' - V₂ s')|
          ≤ ∑ s' : S, |Q s s' * (V₁ s' - V₂ s')| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s' : S, Q s s' * |V₁ s' - V₂ s'| :=
            Finset.sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg (hQ.nonneg s s')]
      _ ≤ ∑ s' : S, Q s s' * dist V₁ V₂ :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left
                (Real.dist_eq (V₁ s') (V₂ s') ▸ dist_le_pi_dist V₁ V₂ s') (hQ.nonneg s s')
      _ = dist V₁ V₂ := by rw [← Finset.sum_mul, hQ.row_sum s, one_mul]
  let V : S → ℝ := ((1 : Matrix S S ℝ) - β • Q)⁻¹ *ᵥ w
  have hunit := isUnit_one_sub_smul_stochastic hQ hβ₀ hβ₁
  have hlin : ((1 : Matrix S S ℝ) - β • Q) *ᵥ V = w := by
    dsimp only [V]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hfix : Function.IsFixedPt T V := by
    ext s
    have hs := congr_fun hlin s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sub_eq_iff_eq_add] at hs
    exact hs.symm
  have hV_eq : V = hT.fixedPoint := hT.fixedPoint_unique hfix
  have hlim := hT.tendsto_iterate_fixedPoint (0 : S → ℝ)
  rw [← hV_eq] at hlim
  have hnonneg : ∀ n : ℕ, ∀ s : S, 0 ≤ (T^[n] 0) s := by
    intro n
    induction n with
    | zero => intro s; exact le_rfl
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply']
      exact add_nonneg (hw s) (mul_nonneg hβ₀ (Finset.sum_nonneg fun s' _ ↦
        mul_nonneg (hQ.nonneg s s') (ih s')))
  intro s
  exact ge_of_tendsto ((continuous_apply s).continuousAt.tendsto.comp hlim)
    (Filter.Eventually.of_forall fun n ↦ hnonneg n s)

/-- Monotonicity of the pure discounted resolvent from below: if $V \le T_{\beta}^{f_0, g_0} V$
coordinatewise, then $V \le V_{\beta}(f_0, g_0)$. -/
theorem resolvent_sub_le_of_pureBellmanOp_le [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B)
    {V : S → ℝ} (hV : ∀ s, V s ≤ Γ.pureBellmanOp β f₀ g₀ V s) :
    ∀ s, V s ≤ Γ.pureDiscountedValue β f₀ g₀ s := by
  classical
  let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
  let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
  let Q := Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  let r := Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  have hQ := Γ.isStochasticMatrix_transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  have hunit := isUnit_one_sub_smul_stochastic hQ hβ₀ hβ₁
  let w : S → ℝ := fun s ↦ r s - ((1 - β • Q) *ᵥ V) s
  have hw : ∀ s, 0 ≤ w s := by
    intro s
    have hs := hV s
    rw [pureBellmanOp_apply, bellmanQValue_def] at hs
    have hrow : ∑ s' : S, Γ.transitionProb s (f₀ s) (g₀ s) s' * V s' = (Q *ᵥ V) s := by
      simp only [Q, mulVec, dotProduct, transitionMatrix_pure]
    have hr : Γ.reward s (f₀ s) (g₀ s) = r s := (Γ.stationaryReward_pure f₀ g₀ s).symm
    rw [hrow, hr] at hs
    dsimp only [w]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  have hdiff : ((1 : Matrix S S ℝ) - β • Q)⁻¹ *ᵥ w = Γ.pureDiscountedValue β f₀ g₀ - V := by
    have hw_eq : w = r - (1 - β • Q) *ᵥ V := rfl
    rw [hw_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      ← Γ.pureDiscountedValue_eq_mulVec β f₀ g₀]
  intro s
  have hpos := resolvent_nonneg_mulVec hQ hβ₀ hβ₁ hw s
  rw [hdiff, Pi.sub_apply] at hpos
  linarith

/-- Monotonicity of the pure discounted resolvent from above: if $T_{\beta}^{f_0, g_0} V \le V$
coordinatewise, then $V_{\beta}(f_0, g_0) \le V$. -/
theorem pureDiscountedValue_le_of_le_pureBellmanOp [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    (Γ : FiniteSemiMarkovGame S A B) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (f₀ : PureStationaryStrategyI S A) (g₀ : PureStationaryStrategyII S B)
    {V : S → ℝ} (hV : ∀ s, Γ.pureBellmanOp β f₀ g₀ V s ≤ V s) :
    ∀ s, Γ.pureDiscountedValue β f₀ g₀ s ≤ V s := by
  classical
  let _ : ∀ s, DecidableEq (A s) := fun s ↦ Classical.decEq (A s)
  let _ : ∀ s, DecidableEq (B s) := fun s ↦ Classical.decEq (B s)
  let Q := Γ.transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  let r := Γ.stationaryReward (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  have hQ := Γ.isStochasticMatrix_transitionMatrix (PureStationaryStrategyI.toStationary f₀)
    (PureStationaryStrategyII.toStationary g₀)
  have hunit := isUnit_one_sub_smul_stochastic hQ hβ₀ hβ₁
  let w : S → ℝ := fun s ↦ ((1 - β • Q) *ᵥ V) s - r s
  have hw : ∀ s, 0 ≤ w s := by
    intro s
    have hs := hV s
    rw [pureBellmanOp_apply, bellmanQValue_def] at hs
    have hrow : ∑ s' : S, Γ.transitionProb s (f₀ s) (g₀ s) s' * V s' = (Q *ᵥ V) s := by
      simp only [Q, mulVec, dotProduct, transitionMatrix_pure]
    have hr : Γ.reward s (f₀ s) (g₀ s) = r s := (Γ.stationaryReward_pure f₀ g₀ s).symm
    rw [hrow, hr] at hs
    dsimp only [w]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  have hdiff : ((1 : Matrix S S ℝ) - β • Q)⁻¹ *ᵥ w = V - Γ.pureDiscountedValue β f₀ g₀ := by
    have hw_eq : w = (1 - β • Q) *ᵥ V - r := rfl
    rw [hw_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      ← Γ.pureDiscountedValue_eq_mulVec β f₀ g₀]
  intro s
  have hpos := resolvent_nonneg_mulVec hQ hβ₀ hβ₁ hw s
  rw [hdiff, Pi.sub_apply] at hpos
  linarith

/-- For any PISMG and discount factor $0 \le \beta < 1$, there exists a pure stationary pair
$(f_{\beta}, g_{\beta}) \in F_1^s \times F_2^s$ whose discounted value equals `Γ.discountedValue
hβ₀ hβ₁` and forms a $\beta$-discounted saddle point over $F_1^s \times F_2^s$:
$V_{\beta}(f_0, g_{\beta}) \le V_{\beta} = V_{\beta}(f_{\beta}, g_{\beta}) \le
V_{\beta}(f_{\beta}, g_0)$ for all $f_0 \in F_1^s$ and $g_0 \in F_2^s$. -/
theorem exists_discounted_saddle_pair [DecidableEq S]
    [∀ s, Fintype (A s)] [∀ s, Fintype (B s)]
    [∀ s, Nonempty (A s)] [∀ s, Nonempty (B s)]
    (Γ : FiniteSemiMarkovGame S A B) {S₁ S₂ : Finset S} (hPI : Γ.IsPerfectInformation S₁ S₂)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ (fβ : PureStationaryStrategyI S A) (gβ : PureStationaryStrategyII S B),
      Γ.pureDiscountedValue β fβ gβ = Γ.discountedValue hβ₀ hβ₁ ∧
      (∀ (f₀ : PureStationaryStrategyI S A) (s : S),
        Γ.pureDiscountedValue β f₀ gβ s ≤ Γ.discountedValue hβ₀ hβ₁ s) ∧
      (∀ (g₀ : PureStationaryStrategyII S B) (s : S),
        Γ.discountedValue hβ₀ hβ₁ s ≤ Γ.pureDiscountedValue β fβ g₀ s) := by
  let V := Γ.discountedValue hβ₀ hβ₁
  have hVfix : ∀ s : S, Γ.bellmanOp β V s = V s :=
    fun s ↦ congr_fun (Γ.discountedValue_isFixedPt hβ₀ hβ₁) s
  have hf_ex : ∀ s : S, ∃ i : A s,
      (Finset.univ.inf' Finset.univ_nonempty fun j : B s ↦ Γ.bellmanQValue β V s i j) =
        Γ.bellmanOp β V s := by
    intro s
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : A s ↦ Finset.univ.inf' Finset.univ_nonempty fun j : B s ↦
        Γ.bellmanQValue β V s i j)
    exact ⟨i₀, hi₀.symm⟩
  have hg_ex : ∀ s : S, ∃ j : B s,
      (Finset.univ.sup' Finset.univ_nonempty fun i : A s ↦ Γ.bellmanQValue β V s i j) =
        Γ.bellmanOp β V s := by
    intro s
    rcases hPI.mem_or_mem s with hs1 | hs2
    · refine ⟨Classical.arbitrary (B s), ?_⟩
      rw [bellmanOp_eq_sup'_of_mem_S1 hPI β V hs1]
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j : B s ↦ Γ.bellmanQValue β V s (Classical.arbitrary (A s)) j)
      have := hPI.subsingleton_A hs2
      rw [← bellmanOp_eq_inf'_of_mem_S2 hPI β V hs2] at hj₀
      refine ⟨j₀, ?_⟩
      have hsup_eq :
          (Finset.univ.sup' Finset.univ_nonempty fun i : A s ↦ Γ.bellmanQValue β V s i j₀) =
            Γ.bellmanQValue β V s (Classical.arbitrary (A s)) j₀ := by
        refine le_antisymm ?_ ?_
        · rw [Finset.sup'_le_iff]
          intro i _
          rw [Subsingleton.elim i (Classical.arbitrary (A s))]
        · exact Finset.le_sup' (fun i : A s ↦ Γ.bellmanQValue β V s i j₀)
            (Finset.mem_univ (Classical.arbitrary (A s)))
      exact hsup_eq.trans hj₀.symm
  choose fβ hfβ using hf_ex
  choose gβ hgβ using hg_ex
  have hupper : ∀ (f₀ : PureStationaryStrategyI S A) (s : S),
      Γ.pureBellmanOp β f₀ gβ V s ≤ V s := by
    intro f₀ s
    calc
      Γ.pureBellmanOp β f₀ gβ V s = Γ.bellmanQValue β V s (f₀ s) (gβ s) := rfl
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun i : A s ↦ Γ.bellmanQValue β V s i (gβ s)) :=
          Finset.le_sup' (fun i : A s ↦ Γ.bellmanQValue β V s i (gβ s)) (Finset.mem_univ (f₀ s))
      _ = Γ.bellmanOp β V s := hgβ s
      _ = V s := hVfix s
  have hlower : ∀ (g₀ : PureStationaryStrategyII S B) (s : S),
      V s ≤ Γ.pureBellmanOp β fβ g₀ V s := by
    intro g₀ s
    calc
      V s = Γ.bellmanOp β V s := (hVfix s).symm
      _ = Finset.univ.inf' Finset.univ_nonempty
            (fun j : B s ↦ Γ.bellmanQValue β V s (fβ s) j) := (hfβ s).symm
      _ ≤ Γ.bellmanQValue β V s (fβ s) (g₀ s) :=
          Finset.inf'_le (fun j : B s ↦ Γ.bellmanQValue β V s (fβ s) j) (Finset.mem_univ (g₀ s))
      _ = Γ.pureBellmanOp β fβ g₀ V s := rfl
  refine ⟨fβ, gβ, ?_, ?_, ?_⟩
  · ext s
    exact le_antisymm
      (Γ.pureDiscountedValue_le_of_le_pureBellmanOp hβ₀ hβ₁ fβ gβ (hupper fβ) s)
      (Γ.resolvent_sub_le_of_pureBellmanOp_le hβ₀ hβ₁ fβ gβ (hlower gβ) s)
  · exact fun f₀ s ↦ Γ.pureDiscountedValue_le_of_le_pureBellmanOp hβ₀ hβ₁ f₀ gβ (hupper f₀) s
  · exact fun g₀ s ↦ Γ.resolvent_sub_le_of_pureBellmanOp_le hβ₀ hβ₁ fβ g₀ (hlower g₀) s

end OperatorAndResolvent

end FiniteSemiMarkovGame

end Papers.arxiv_2201_00179
