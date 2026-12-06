module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Kaucic, Filippo Piccotto,
   Gabriele Sbaiz, Giorgio Valentinuz, "A hybrid level-based learning swarm algorithm with
   mutation operator for solving large-scale cardinality-constrained portfolio optimization
   problems", arXiv:2206.14760 (v1), https://arxiv.org/abs/2206.14760. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GlobalOptimization.ParticleSwarm
public import Papers.arxiv_2206_14760.BoxProjection
public import Papers.arxiv_2206_14760.Defs
public import Papers.arxiv_2206_14760.SelfAdaptivePenalty

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Adaptive Level-Based Learning Swarm Algorithm (ALLSO-MUT-H)

Formalization of Sections 3.1, 3.2, and 3.4 of Kaucic, Piccotto, Sbaiz, and Valentinuz
(`arXiv:2206.14760v1`):

1. **Adaptive LLSO dynamics (Section 3.1, Eqs. (3.1)–(3.8), `ArXiv_KPS.tex:345-397`)**:
   - Level partitioning `levelSize` ($LP_g = \lfloor NP / NL_g \rfloor$) and last-level size
     `lastLevelSize` ($LP_g + NP \% NL_g$) summing to $NP$ (`sum_levelSizes`).
   - Two-exemplar velocity and position rules `allsoVelUpdate`, `allsoPosUpdate`, coordinatewise
     velocity clamping `clampVel` (Eq. (3.8)), and canonical bridge `toSwarmState` /
     `allsoVelUpdate_eq_particleSwarm_nextVel` to `ParticleSwarm.SwarmState` and
     `ParticleSwarm.nextVel`.
   - Adaptive swarm aggregation indicator `aggregationIndicator` ($s(g)$, Eq. (3.3)), relative
     improvement `relativeImprovement` ($t(g)$, Eq. (3.4)), level-count adaptation `updateNumLevels`
     and `boundNumLevels` (Eqs. (3.5)–(3.6)), and learning influence `allsoPhi`
     ($\phi_g \in (0.35, 0.45]$, Eq. (3.7)).
2. **Generalized swap and refinement mutation operators (Section 3.2, Algorithm 1,
   `ArXiv_KPS.tex:399-464`)**:
   - Maximum swaps `maxSwaps` ($k_{max}^{swap} = \lfloor 0.05 k \rfloor$), coordinate swap mapping
     `swapWeight` (Eq. (3.9)), single-pair swap `applySwapPair`, and multi-swap iteration
     `applyMultiSwap` preserving semi-continuous box membership and active-support cardinality
     (`applySwapPair_card_eq`, `applyMultiSwap_mem_box_and_card_le`, Remark 3.3).
   - Refinement radius `refineDelta` ($\Delta_i(g)$), nonempty interval bounds `refineBounds_le`,
     and vector refinement invariance `refineMutation_mem_box_and_card_le`.
   - Swap probability schedule `pSwap` (Eq. (3.11)), strict monotonicity witness
     `erratum_pSwap_strictMono` demonstrating that Eq. (3.11) increases rather than decreases with
     `g`, and repaired decreasing schedule `pSwapDecreasing`.
3. **Neighborhood rebalancing initialization and ALLSO-MUT-H step invariants (Section 3.4,
   Algorithm 2, `ArXiv_KPS.tex:576-642`)**:
   - Direct rebalancing constructor `rebalanceInit` around `x₀` satisfying budget, cardinality,
     box, and turnover constraints (`rebalanceInit_budget`, `rebalanceInit_turnover`,
     `rebalanceInit_mem_mixedFeasibleSet`) when the number of added positions `Jplus.card` does not
     exceed the number of positions in `Jminus` zeroed out, together with counterexample
     `erratum_rebalanceInit_card_exceeds_k` showing `Jplus.card ≤ Jminus.card` (`k'' ≤ k'`) alone
     is insufficient when reduced weights stay positive.
   - Non-rebalancing specialization `noRebalance_turnover_satisfied` (`x₀ = 0, TR = 1`).
   - Projected ALLSO-MUT-H position update `allsoProjectedPos` and penalty-guided elitist step
     preserving `cardBoxSimplexSet` (`allsoProjectedPos_mem`, `allsoPenaltySelect_mem`).

## Main declarations

- `Papers.arxiv_2206_14760.levelSize`, `Papers.arxiv_2206_14760.lastLevelSize`,
  `Papers.arxiv_2206_14760.sum_levelSizes`
- `Papers.arxiv_2206_14760.allsoVelUpdate`,
  `Papers.arxiv_2206_14760.allsoVelUpdate_eq_particleSwarm_nextVel`,
  `Papers.arxiv_2206_14760.allsoPosUpdate`, `Papers.arxiv_2206_14760.clampVel`
- `Papers.arxiv_2206_14760.aggregationIndicator`,
  `Papers.arxiv_2206_14760.relativeImprovement`, `Papers.arxiv_2206_14760.updateNumLevels`,
  `Papers.arxiv_2206_14760.boundNumLevels`, `Papers.arxiv_2206_14760.allsoPhi`
- `Papers.arxiv_2206_14760.swapWeight`, `Papers.arxiv_2206_14760.applySwapPair`,
  `Papers.arxiv_2206_14760.applyMultiSwap`,
  `Papers.arxiv_2206_14760.applyMultiSwap_mem_box_and_card_le`,
  `Papers.arxiv_2206_14760.refineDelta`,
  `Papers.arxiv_2206_14760.refineMutation_mem_box_and_card_le`
- `Papers.arxiv_2206_14760.pSwap`, `Papers.arxiv_2206_14760.erratum_pSwap_strictMono`,
  `Papers.arxiv_2206_14760.pSwapDecreasing`,
  `Papers.arxiv_2206_14760.pSwapDecreasing_strictAnti`
- `Papers.arxiv_2206_14760.rebalanceInit`,
  `Papers.arxiv_2206_14760.rebalanceInit_mem_mixedFeasibleSet`,
  `Papers.arxiv_2206_14760.erratum_rebalanceInit_card_exceeds_k`,
  `Papers.arxiv_2206_14760.noRebalance_turnover_satisfied`,
  `Papers.arxiv_2206_14760.allsoProjectedPos`, `Papers.arxiv_2206_14760.allsoPenaltySelect`

## Source correspondence

- `ArXiv_KPS.tex` (`arXiv:2206.14760v1`), Sections 3.1, 3.2, 3.4:
  - Sec. 3.1, ll. 345–397 (Eqs. (3.1)–(3.8)):
    `Papers.arxiv_2206_14760.levelSize`, `Papers.arxiv_2206_14760.lastLevelSize`,
    `Papers.arxiv_2206_14760.allsoVelUpdate`, `Papers.arxiv_2206_14760.allsoPosUpdate`,
    `Papers.arxiv_2206_14760.clampVel`, `Papers.arxiv_2206_14760.aggregationIndicator`,
    `Papers.arxiv_2206_14760.relativeImprovement`, `Papers.arxiv_2206_14760.updateNumLevels`,
    `Papers.arxiv_2206_14760.boundNumLevels`, `Papers.arxiv_2206_14760.allsoPhi`
  - Sec. 3.2, ll. 399–464 (Eq. (3.9), Remark 3.3, Eq. (3.11), Algorithm 1):
    `Papers.arxiv_2206_14760.maxSwaps`, `Papers.arxiv_2206_14760.swapWeight`,
    `Papers.arxiv_2206_14760.applySwapPair`, `Papers.arxiv_2206_14760.applyMultiSwap`,
    `Papers.arxiv_2206_14760.refineDelta`, `Papers.arxiv_2206_14760.pSwap`,
    `Papers.arxiv_2206_14760.erratum_pSwap_strictMono`,
    `Papers.arxiv_2206_14760.pSwapDecreasing`
  - Sec. 3.4, ll. 576–642 (Initialization & Algorithm 2):
    `Papers.arxiv_2206_14760.rebalanceInit`,
    `Papers.arxiv_2206_14760.rebalanceInit_mem_mixedFeasibleSet`,
    `Papers.arxiv_2206_14760.erratum_rebalanceInit_card_exceeds_k`,
    `Papers.arxiv_2206_14760.noRebalance_turnover_satisfied`,
    `Papers.arxiv_2206_14760.allsoProjectedPos`, `Papers.arxiv_2206_14760.allsoPenaltySelect`

## Formalization Notes

See `README.md#formalization-notes` (Items 5 and 6) for the exponent-sign discrepancy between
Eq. (3.11) and the decreasing-probability description in Section 3.2 (l. 426), and for the
zeroing condition on `Jminus` needed in Section 3.4 initialization (ll. 584–592).
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2206_14760

section AdaptiveLLSO

variable {n : ℕ}

/-- Standard level population size $LP_g = \lfloor NP / NL_g \rfloor$. -/
@[nolint defsWithUnderscore]
def levelSize (np nl : ℕ) : ℕ := np / nl

lemma levelSize_def (np nl : ℕ) : levelSize np nl = np / nl := by rfl

/-- Last-level population size $\lfloor NP / NL_g \rfloor + NP \% NL_g$ absorbing the remainder. -/
@[nolint defsWithUnderscore]
def lastLevelSize (np nl : ℕ) : ℕ := np / nl + np % nl

lemma lastLevelSize_def (np nl : ℕ) : lastLevelSize np nl = np / nl + np % nl := by rfl

/-- Partitioning `np` individuals into `nl - 1` levels of `levelSize np nl` plus one last level of
`lastLevelSize np nl` accounts for exactly `np` particles whenever `0 < nl`. -/
theorem sum_levelSizes {np nl : ℕ} (hnl : 0 < nl) :
    (nl - 1) * levelSize np nl + lastLevelSize np nl = np := by
  have h1 : nl - 1 + 1 = nl := Nat.sub_add_cancel hnl
  have hmul : (nl - 1) * (np / nl) + (np / nl + np % nl) = nl * (np / nl) + np % nl := by
    calc (nl - 1) * (np / nl) + (np / nl + np % nl)
        = ((nl - 1) + 1) * (np / nl) + np % nl := by ring
      _ = nl * (np / nl) + np % nl := by rw [h1]
  rw [levelSize_def, lastLevelSize_def, hmul, Nat.div_add_mod]

/-- Two-exemplar level-based velocity update $v' = r_1 v + r_2 (x_1 - x) + \phi r_3 (x_2 - x)$ on
`EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
def allsoVelUpdate (r₁ r₂ r₃ phi : ℝ) (v x x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    r₁ * v i + r₂ * (x₁ i - x i) + phi * r₃ * (x₂ i - x i)

lemma allsoVelUpdate_def (r₁ r₂ r₃ phi : ℝ) (v x x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    allsoVelUpdate r₁ r₂ r₃ phi v x x₁ x₂ =
      WithLp.toLp 2 fun i ↦ r₁ * v i + r₂ * (x₁ i - x i) + phi * r₃ * (x₂ i - x i) := by rfl

@[simp, grind =]
lemma allsoVelUpdate_apply (r₁ r₂ r₃ phi : ℝ) (v x x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    allsoVelUpdate r₁ r₂ r₃ phi v x x₁ x₂ i =
      r₁ * v i + r₂ * (x₁ i - x i) + phi * r₃ * (x₂ i - x i) := by rfl

/-- Identification of `allsoVelUpdate` with `ParticleSwarm.nextVel` when the primary exemplar is
stored in `s.pbest i` (`cognitive = 1`) and the secondary exemplar is stored in `s.gbest`
(`social = phi`). -/
theorem allsoVelUpdate_eq_particleSwarm_nextVel {ι : Type*} (r₁ : ℕ → ℝ) (r₂ r₃ : ℕ → ι → ℝ)
    (phi : ℝ) (k : ℕ) (s : ParticleSwarm.SwarmState ι (EuclideanSpace ℝ (Fin n))) (i : ι) :
    let c : ParticleSwarm.SwarmCoeffs ι :=
      { inertia := r₁, cognitive := 1, social := phi, cogRand := r₂, socRand := r₃ }
    allsoVelUpdate (r₁ k) (r₂ k i) (r₃ k i) phi (s.vel i) (s.pos i) (s.pbest i) s.gbest =
      ParticleSwarm.nextVel c k s i := by
  ext j
  simp [allsoVelUpdate_apply, ParticleSwarm.nextVel_apply, mul_comm, mul_assoc]

/-- Canonical initialization of `ParticleSwarm.SwarmState` over `Fin m` from positions `pos`,
velocities `vel`, and fitness function `f`. -/
@[nolint defsWithUnderscore]
noncomputable def toSwarmState {m : ℕ} [NeZero m] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (pos vel : Fin m → EuclideanSpace ℝ (Fin n)) :
    ParticleSwarm.SwarmState (Fin m) (EuclideanSpace ℝ (Fin n)) :=
  ParticleSwarm.swarmInit f pos vel

/-- The global best exemplar of `toSwarmState` minimizes `f` across all particles in `pos`. -/
lemma toSwarmState_gbest_le {m : ℕ} [NeZero m] (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (pos vel : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    f (toSwarmState f pos vel).gbest ≤ f (pos i) := by
  simpa [toSwarmState, ParticleSwarm.swarmInit_gbest] using
    ParticleSwarm.f_bestParticleIdx_le f pos i

/-- Additive swarm position update $x' = x + v$. -/
@[nolint defsWithUnderscore]
def allsoPosUpdate (x v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := x + v

lemma allsoPosUpdate_def (x v : EuclideanSpace ℝ (Fin n)) : allsoPosUpdate x v = x + v := by rfl

@[simp, grind =]
lemma allsoPosUpdate_apply (x v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    allsoPosUpdate x v i = x i + v i := by rfl

/-- Coordinatewise velocity clamping $v_i \mapsto \min\{\max\{v_i, v_i^{min}\}, v_i^{max}\}$. -/
@[nolint defsWithUnderscore]
def clampVel (vMin vMax : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ min (max (v i) (vMin i)) (vMax i)

lemma clampVel_def (vMin vMax : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    clampVel vMin vMax v = WithLp.toLp 2 fun i ↦ min (max (v i) (vMin i)) (vMax i) := by rfl

@[simp, grind =]
lemma clampVel_apply (vMin vMax : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    clampVel vMin vMax v i = min (max (v i) (vMin i)) (vMax i) := by rfl

lemma clampVel_mem {vMin vMax : Fin n → ℝ} (hv : ∀ i, vMin i ≤ vMax i)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vMin i ≤ clampVel vMin vMax v i ∧ clampVel vMin vMax v i ≤ vMax i :=
  ⟨le_min (le_max_right _ _) (hv i), min_le_right _ _⟩

lemma clampVel_abs_le_u {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    |clampVel (fun j ↦ -u j) u v i| ≤ u i :=
  abs_le.mpr (clampVel_mem (fun j ↦ neg_le_self (hu j)) v i)

/-- Swarm aggregation indicator $s = (\overline{f} - f_{best}) / (f_{best} + \xi)$. -/
@[nolint defsWithUnderscore]
noncomputable def aggregationIndicator (fBar fBest xi : ℝ) : ℝ :=
  (fBar - fBest) / (fBest + xi)

lemma aggregationIndicator_def (fBar fBest xi : ℝ) :
    aggregationIndicator fBar fBest xi = (fBar - fBest) / (fBest + xi) := by rfl

/-- Nonnegativity of `aggregationIndicator` when `fBest ≤ fBar` and `0 < fBest + xi`. -/
lemma aggregationIndicator_nonneg_of_le {fBar fBest xi : ℝ} (hle : fBest ≤ fBar)
    (hden : 0 < fBest + xi) :
    0 ≤ aggregationIndicator fBar fBest xi := by
  rw [aggregationIndicator_def]
  exact div_nonneg (sub_nonneg.mpr hle) hden.le

/-- Relative global-best fitness improvement
$t = (f_{best}^{prev} - f_{best}^{curr}) / (f_{best}^{curr} + \xi)$. -/
@[nolint defsWithUnderscore]
noncomputable def relativeImprovement (fBestPrev fBestCurr xi : ℝ) : ℝ :=
  (fBestPrev - fBestCurr) / (fBestCurr + xi)

lemma relativeImprovement_def (fBestPrev fBestCurr xi : ℝ) :
    relativeImprovement fBestPrev fBestCurr xi = (fBestPrev - fBestCurr) / (fBestCurr + xi) := by
  rfl

/-- Adaptive level-count scaling rule doubling `nlPrev` when `s < deltaBar` and halving `nlPrev`
otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def updateNumLevels (nlPrev : ℕ) (s deltaBar : ℝ) : ℕ :=
  if s < deltaBar then 2 * nlPrev else nlPrev / 2

lemma updateNumLevels_def (nlPrev : ℕ) (s deltaBar : ℝ) :
    updateNumLevels nlPrev s deltaBar = if s < deltaBar then 2 * nlPrev else nlPrev / 2 := by rfl

/-- Boundary reset rule clamping or randomly resetting `nlCandidate` into `[nlMin, nlMax]`. -/
@[nolint defsWithUnderscore]
noncomputable def boundNumLevels (nlCandidate nlMin nlMax nlRand : ℕ) (r px : ℝ) : ℕ :=
  if nlMin ≤ nlCandidate ∧ nlCandidate ≤ nlMax then nlCandidate
  else if r < px then nlRand
  else if nlMax < nlCandidate then nlMax
  else nlMin

lemma boundNumLevels_def (nlCandidate nlMin nlMax nlRand : ℕ) (r px : ℝ) :
    boundNumLevels nlCandidate nlMin nlMax nlRand r px =
      if nlMin ≤ nlCandidate ∧ nlCandidate ≤ nlMax then nlCandidate
      else if r < px then nlRand
      else if nlMax < nlCandidate then nlMax
      else nlMin := by rfl

/-- Whenever `nlMin ≤ nlMax` and `nlRand ∈ [nlMin, nlMax]`, `boundNumLevels` lies in
`[nlMin, nlMax]`. -/
theorem boundNumLevels_mem_Icc {nlCandidate nlMin nlMax nlRand : ℕ} (hminmax : nlMin ≤ nlMax)
    (hrand : nlRand ∈ Set.Icc nlMin nlMax) (r px : ℝ) :
    boundNumLevels nlCandidate nlMin nlMax nlRand r px ∈ Set.Icc nlMin nlMax := by
  rw [boundNumLevels_def]
  split_ifs with h1 h2 h3
  · exact h1
  · exact hrand
  · exact ⟨hminmax, le_rfl⟩
  · exact ⟨le_rfl, hminmax⟩

/-- Adaptive exemplar influence coefficient $\phi(s) = 0.35 + 0.1 / (1 + 10 s)$. -/
@[nolint defsWithUnderscore]
noncomputable def allsoPhi (s : ℝ) : ℝ :=
  (7 / 20 : ℝ) + (1 / 10 : ℝ) * (1 / (1 + 10 * s))

lemma allsoPhi_def (s : ℝ) :
    allsoPhi s = (7 / 20 : ℝ) + (1 / 10 : ℝ) * (1 / (1 + 10 * s)) := by rfl

/-- For every nonnegative aggregation indicator `0 ≤ s`, `allsoPhi s` lies in `(0.35, 0.45]`. -/
theorem allsoPhi_mem_Ioc {s : ℝ} (hs : 0 ≤ s) :
    allsoPhi s ∈ Set.Ioc (7 / 20 : ℝ) (9 / 20 : ℝ) := by
  have hden_ge1 : (1 : ℝ) ≤ 1 + 10 * s := by linarith
  have hden_pos : (0 : ℝ) < 1 + 10 * s := by linarith
  have hinv_pos : (0 : ℝ) < 1 / (1 + 10 * s) := div_pos one_pos hden_pos
  have hinv_le1 : 1 / (1 + 10 * s) ≤ 1 := (div_le_one hden_pos).mpr hden_ge1
  rw [allsoPhi_def]
  exact ⟨by linarith, by linarith⟩

end AdaptiveLLSO

section MutationOperator

variable {n : ℕ}

/-- Maximum number of swapped coordinates per mutation $k_{max}^{swap} = \lfloor 0.05 k \rfloor$.
-/
@[nolint defsWithUnderscore]
def maxSwaps (k : ℕ) : ℕ := k / 20

lemma maxSwaps_def (k : ℕ) : maxSwaps k = k / 20 := by rfl

lemma maxSwaps_le (k : ℕ) : maxSwaps k ≤ k := Nat.div_le_self k 20

/-- Affine rescaling $l_a + \frac{x_b - l_b}{u_b - l_b} (u_a - l_a)$ mapping weight `xb ∈ [lb, ub]`
onto `[la, ua]`, guarded to `la` when `ub = lb`. -/
@[nolint defsWithUnderscore]
noncomputable def swapWeight (la ua lb ub xb : ℝ) : ℝ :=
  if ub = lb then la else la + ((xb - lb) / (ub - lb)) * (ua - la)

lemma swapWeight_def (la ua lb ub xb : ℝ) :
    swapWeight la ua lb ub xb =
      if ub = lb then la else la + ((xb - lb) / (ub - lb)) * (ua - la) := by rfl

lemma swapWeight_mem_Icc {la ua lb ub xb : ℝ} (ha : la ≤ ua) (hb : lb ≤ xb ∧ xb ≤ ub) :
    swapWeight la ua lb ub xb ∈ Set.Icc la ua := by
  by_cases heq : ub = lb
  · simp [swapWeight_def, heq, ha]
  · have hden : 0 < ub - lb := lt_of_le_of_ne (sub_nonneg.mpr (hb.1.trans hb.2))
      (Ne.symm (sub_ne_zero.mpr heq))
    set t := (xb - lb) / (ub - lb)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb.1) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hb.2 lb)
    have hd : 0 ≤ ua - la := sub_nonneg.mpr ha
    rw [swapWeight_def]
    simp only [heq, ↓reduceIte]
    exact ⟨by nlinarith, by linarith [mul_le_mul_of_nonneg_right ht1 hd]⟩

/-- Single-pair swap mutation assigning `swapWeight (l a) (u a) (l b) (u b) (x b)` at coordinate `a`
and `0` at coordinate `b` (`a ≠ b`). -/
@[nolint defsWithUnderscore]
noncomputable def applySwapPair (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if i = a then swapWeight (l a) (u a) (l b) (u b) (x b)
    else if i = b then 0
    else x i

lemma applySwapPair_def (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    applySwapPair l u x a b = WithLp.toLp 2 fun i ↦
      if i = a then swapWeight (l a) (u a) (l b) (u b) (x b)
      else if i = b then 0
      else x i := by rfl

@[simp, grind =]
lemma applySwapPair_apply (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (a b i : Fin n) :
    applySwapPair l u x a b i =
      if i = a then swapWeight (l a) (u a) (l b) (u b) (x b)
      else if i = b then 0
      else x i := by rfl

/-- `applySwapPair` preserves semi-continuous box bounds `x_i ∈ {0} ∪ [l_i, u_i]` whenever
`l_i ≤ u_i` and `x_b ∈ [l_b, u_b]`. -/
lemma applySwapPair_mem_box {l u : Fin n → ℝ} (hlu : ∀ i, l i ≤ u i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, x i = 0 ∨ (l i ≤ x i ∧ x i ≤ u i))
    {a b : Fin n} (hxb : l b ≤ x b ∧ x b ≤ u b) (i : Fin n) :
    applySwapPair l u x a b i = 0 ∨
      (l i ≤ applySwapPair l u x a b i ∧ applySwapPair l u x a b i ≤ u i) := by
  rw [applySwapPair_apply]
  split_ifs with ha
  · subst ha
    exact Or.inr (swapWeight_mem_Icc (hlu i) hxb)
  · exact Or.inl rfl
  · exact hx i

/-- Whenever `a ≠ b` and `x b ≠ 0`, `applySwapPair l u x a b` does not increase the number of
nonzero coordinates. -/
lemma applySwapPair_card_le {l u : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (hxb_ne : x b ≠ 0) :
    (Finset.univ.filter fun i ↦ applySwapPair l u x a b i ≠ 0).card ≤
      (Finset.univ.filter fun i ↦ x i ≠ 0).card := by
  classical
  let Sa := Finset.univ.filter fun i ↦ applySwapPair l u x a b i ≠ 0
  let Sx := Finset.univ.filter fun i ↦ x i ≠ 0
  have hb_mem : b ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb_ne⟩
  have hsub : Sa ⊆ insert a (Sx.erase b) := by
    intro i hi
    simp only [Sa, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, applySwapPair_apply] at hi ⊢
    by_cases hia : i = a
    · exact Or.inl hia
    · right
      have hib : i ≠ b := fun h ↦ by
        subst h
        simp [hia] at hi
      refine ⟨hib, ?_⟩
      simpa [hia, hib] using hi
  calc Sa.card
      ≤ (insert a (Sx.erase b)).card := Finset.card_le_card hsub
    _ ≤ (Sx.erase b).card + 1 := Finset.card_insert_le a (Sx.erase b)
    _ = Sx.card := by
        rw [Finset.card_erase_of_mem hb_mem]
        exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨b, hb_mem⟩)

/-- When `0 < l_a`, `x_a = 0`, and `x_b ∈ [l_b, u_b]` with `x_b ≠ 0`, `applySwapPair` preserves
exact nonzero-entry cardinality. -/
theorem applySwapPair_card_eq {l u : Fin n → ℝ} (hl_pos : ∀ i, 0 < l i) (hlu : ∀ i, l i ≤ u i)
    {x : EuclideanSpace ℝ (Fin n)} {a b : Fin n}
    (hxa : x a = 0) (hxb_ne : x b ≠ 0) (hxb : l b ≤ x b ∧ x b ≤ u b) :
    (Finset.univ.filter fun i ↦ applySwapPair l u x a b i ≠ 0).card =
      (Finset.univ.filter fun i ↦ x i ≠ 0).card := by
  classical
  have hab : a ≠ b := fun h ↦ hxb_ne (h ▸ hxa)
  let Sa := Finset.univ.filter fun i ↦ applySwapPair l u x a b i ≠ 0
  let Sx := Finset.univ.filter fun i ↦ x i ≠ 0
  have hswap_a_pos : 0 < swapWeight (l a) (u a) (l b) (u b) (x b) :=
    lt_of_lt_of_le (hl_pos a) (swapWeight_mem_Icc (hlu a) hxb).1
  have hSa_eq : Sa = insert a (Sx.erase b) := by
    ext i
    simp only [Sa, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase, applySwapPair_apply]
    by_cases hia : i = a
    · subst hia
      simp [hswap_a_pos.ne']
    · by_cases hib : i = b
      · subst hib
        simp [hia]
      · simp [hia, hib]
  have hb_mem : b ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb_ne⟩
  have ha_notMem : a ∉ Sx.erase b := by
    simp only [Sx, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    intro ⟨_, ha_ne⟩
    exact ha_ne hxa
  rw [show (Finset.univ.filter fun i ↦ applySwapPair l u x a b i ≠ 0) = Sa from rfl,
    hSa_eq, Finset.card_insert_of_notMem ha_notMem, Finset.card_erase_of_mem hb_mem]
  exact Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨b, hb_mem⟩)

/-- Generalized multi-swap operator executing a finite list of `(a_j, b_j)` swap pairs read from
the parent vector `x` (setting each `a_j` to `swapWeight (l a_j) (u a_j) (l b_j) (u b_j) (x b_j)`
and each `b_j` to `0` sequentially). -/
@[nolint defsWithUnderscore]
noncomputable def applyMultiSwap (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (swaps : List (Fin n × Fin n)) : EuclideanSpace ℝ (Fin n) :=
  swaps.foldl
    (fun cur p ↦
      WithLp.toLp 2 fun i ↦
        if i = p.1 then swapWeight (l p.1) (u p.1) (l p.2) (u p.2) (x p.2)
        else if i = p.2 then 0
        else cur i)
    x

/-- For any multi-swap sequence `(a_j, b_j)` where every `a_j` is initially inactive (`x a_j = 0`),
every `b_j` is initially active (`x b_j ∈ [l_{b_j}, u_{b_j}]`), and `0 < l_i ≤ u_i`, the mutated
vector `applyMultiSwap l u x swaps` satisfies `y_i ∈ {0} ∪ [l_i, u_i]` on all coordinates and has
at most `k` nonzero entries whenever `x` has at most `k` nonzero entries (and `swaps.map Prod.fst`
has length at most `(swaps.map Prod.snd).toFinset.card`, e.g. distinct `b_j`). -/
theorem applyMultiSwap_mem_box_and_card_le {l u : Fin n → ℝ}
    (hl_pos : ∀ i, 0 < l i) (hlu : ∀ i, l i ≤ u i) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx_box : ∀ i, x i = 0 ∨ (l i ≤ x i ∧ x i ≤ u i))
    (hx_card : (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ k)
    (swaps : List (Fin n × Fin n))
    (ha_zero : ∀ p ∈ swaps, x p.1 = 0)
    (hb_act : ∀ p ∈ swaps, l p.2 ≤ x p.2 ∧ x p.2 ≤ u p.2)
    (hb_nodup : (swaps.map Prod.snd).Nodup) :
    (∀ i, applyMultiSwap l u x swaps i = 0 ∨
      (l i ≤ applyMultiSwap l u x swaps i ∧ applyMultiSwap l u x swaps i ≤ u i)) ∧
    (Finset.univ.filter fun i ↦ applyMultiSwap l u x swaps i ≠ 0).card ≤ k := by
  classical
  let step : EuclideanSpace ℝ (Fin n) → Fin n × Fin n → EuclideanSpace ℝ (Fin n) :=
    fun cur p ↦ WithLp.toLp 2 fun i ↦
      if i = p.1 then swapWeight (l p.1) (u p.1) (l p.2) (u p.2) (x p.2)
      else if i = p.2 then 0
      else cur i
  have hbox_fold : ∀ (L : List (Fin n × Fin n)) (cur : EuclideanSpace ℝ (Fin n)),
      (∀ p ∈ L, l p.2 ≤ x p.2 ∧ x p.2 ≤ u p.2) →
      (∀ i, cur i = 0 ∨ (l i ≤ cur i ∧ cur i ≤ u i)) →
      ∀ i, (L.foldl step cur) i = 0 ∨
        (l i ≤ (L.foldl step cur) i ∧ (L.foldl step cur) i ≤ u i) := by
    intro L
    induction L with
    | nil => intro cur _ hcur i; exact hcur i
    | cons p tl ih =>
      intro cur hact hcur i
      refine ih (step cur p) (fun q hq ↦ hact q (List.mem_cons_of_mem p hq)) (fun j ↦ ?_) i
      dsimp only [step]
      split_ifs with h1
      · subst h1
        exact Or.inr (swapWeight_mem_Icc (hlu p.1) (hact p List.mem_cons_self))
      · exact Or.inl rfl
      · exact hcur j
  have hsupp_fold : ∀ (L : List (Fin n × Fin n)) (cur : EuclideanSpace ℝ (Fin n)),
      (∀ p ∈ L, x p.1 = 0) →
      (∀ p ∈ L, l p.2 ≤ x p.2 ∧ x p.2 ≤ u p.2) →
      (Finset.univ.filter fun i ↦ (L.foldl step cur) i ≠ 0) ⊆
        ((Finset.univ.filter fun i ↦ cur i ≠ 0) \ (L.map Prod.snd).toFinset) ∪
          (L.map Prod.fst).toFinset := by
    intro L
    induction L with
    | nil =>
      intro cur _ _
      simp only [List.foldl_nil, List.map_nil, List.toFinset_nil, Finset.sdiff_empty,
        Finset.union_empty]
      exact Finset.Subset.rfl
    | cons p tl ih =>
      intro cur ha0 hb0
      have h_tl := ih (step cur p)
        (fun q hq ↦ ha0 q (List.mem_cons_of_mem p hq))
        (fun q hq ↦ hb0 q (List.mem_cons_of_mem p hq))
      refine h_tl.trans fun i hi ↦ ?_
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        List.map_cons, List.toFinset_cons, Finset.mem_insert] at hi ⊢
      have hp_ne : p.1 ≠ p.2 := by
        intro heq
        have h0 := ha0 p List.mem_cons_self
        have hb := (hb0 p List.mem_cons_self).1
        linarith [hl_pos p.2, heq ▸ h0]
      rcases hi with ⟨hstep_ne, hnot_tl⟩ | hfst_tl
      · dsimp only [step] at hstep_ne
        by_cases hi1 : i = p.1
        · exact Or.inr (Or.inl hi1)
        · have hi2 : i ≠ p.2 := fun h ↦ by
            subst h
            simp [hi1] at hstep_ne
          have hcur_ne : cur i ≠ 0 := by simpa [hi1, hi2] using hstep_ne
          exact Or.inl ⟨hcur_ne, not_or.mpr ⟨hi2, hnot_tl⟩⟩
      · exact Or.inr (Or.inr hfst_tl)
  refine ⟨hbox_fold swaps x hb_act hx_box, ?_⟩
  let Sx := Finset.univ.filter fun i ↦ x i ≠ 0
  let B := (swaps.map Prod.snd).toFinset
  let A := (swaps.map Prod.fst).toFinset
  have hB_sub : B ⊆ Sx := by
    intro b hb
    simp only [B, List.mem_toFinset, List.mem_map] at hb
    obtain ⟨p, hp, rfl⟩ := hb
    have hpos : 0 < x p.2 := lt_of_lt_of_le (hl_pos p.2) (hb_act p hp).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.ne'⟩
  have hB_card : B.card = swaps.length := by
    rw [List.toFinset_card_of_nodup hb_nodup, List.length_map]
  have hA_card : A.card ≤ swaps.length :=
    (List.toFinset_card_le (swaps.map Prod.fst)).trans_eq (List.length_map Prod.fst)
  have hsub := hsupp_fold swaps x ha_zero hb_act
  calc (Finset.univ.filter fun i ↦ applyMultiSwap l u x swaps i ≠ 0).card
      ≤ ((Sx \ B) ∪ A).card := Finset.card_le_card hsub
    _ ≤ (Sx \ B).card + A.card := Finset.card_union_le _ _
    _ = (Sx.card - B.card) + A.card := by rw [Finset.card_sdiff_of_subset hB_sub]
    _ ≤ Sx.card := by
        have hBSx : B.card ≤ Sx.card := Finset.card_le_card hB_sub
        omega
    _ ≤ k := hx_card

/-- Refinement radius $\Delta_i(g) = (1 - g / (g_{max} + 1)) (u_i - l_i)$ narrowing linearly with
generation `g`. -/
@[nolint defsWithUnderscore]
noncomputable def refineDelta (g gMax : ℕ) (li ui : ℝ) : ℝ :=
  (1 - (g : ℝ) / ((gMax : ℝ) + 1)) * (ui - li)

lemma refineDelta_def (g gMax : ℕ) (li ui : ℝ) :
    refineDelta g gMax li ui = (1 - (g : ℝ) / ((gMax : ℝ) + 1)) * (ui - li) := by rfl

lemma refineDelta_nonneg {g gMax : ℕ} (hg : g ≤ gMax) {li ui : ℝ} (hlu : li ≤ ui) :
    0 ≤ refineDelta g gMax li ui := by
  rw [refineDelta_def]
  have hden : (0 : ℝ) < (gMax : ℝ) + 1 := by positivity
  have hfrac : (g : ℝ) / ((gMax : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hden]
    have hg' : (g : ℝ) ≤ gMax := Nat.cast_le.mpr hg
    linarith
  exact mul_nonneg (sub_nonneg.mpr hfrac) (sub_nonneg.mpr hlu)

/-- Nonemptiness of the refinement sampling interval `[max(x_i - Δ_i, l_i), min(x_i + Δ_i, u_i)]`
whenever `0 ≤ Δ_i` and `x_i ∈ [l_i, u_i]`. -/
lemma refineBounds_le {li ui xi delta : ℝ} (hdelta : 0 ≤ delta) (hxi : li ≤ xi ∧ xi ≤ ui) :
    max (xi - delta) li ≤ min (xi + delta) ui := by
  refine le_min ?_ ?_
  · exact max_le (by linarith [hdelta, hxi.2]) (by linarith [hdelta, hxi.1])
  · exact max_le (by linarith [hdelta, hxi.1]) (hxi.1.trans hxi.2)

/-- Inclusion `[max(x_i - Δ_i, l_i), min(x_i + Δ_i, u_i)] ⊆ [l_i, u_i]`. -/
lemma refineBounds_subset_Icc (li ui xi delta : ℝ) :
    Set.Icc (max (xi - delta) li) (min (xi + delta) ui) ⊆ Set.Icc li ui :=
  fun _ hz ↦ ⟨(le_max_right _ _).trans hz.1, hz.2.trans (min_le_right _ _)⟩

/-- Vector refinement perturbation: sampling each active coordinate (`x i ≠ 0`) from
`[max(x_i - Δ_i, l_i), min(x_i + Δ_i, u_i)]` and keeping `0` elsewhere preserves both
`xHat_i ∈ {0} ∪ [l_i, u_i]` and active-support cardinality `≤ k`. -/
theorem refineMutation_mem_box_and_card_le {l u : Fin n → ℝ}
    {k : ℕ} {x xHat : EuclideanSpace ℝ (Fin n)} {delta : Fin n → ℝ}
    (hx_card : (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ k)
    (hxHat : ∀ i, if x i ≠ 0
      then xHat i ∈ Set.Icc (max (x i - delta i) (l i)) (min (x i + delta i) (u i))
      else xHat i = 0) :
    (∀ i, xHat i = 0 ∨ (l i ≤ xHat i ∧ xHat i ≤ u i)) ∧
      (Finset.univ.filter fun i ↦ xHat i ≠ 0).card ≤ k := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hmem := hxHat i
    split_ifs at hmem with hxi
    · exact Or.inr (refineBounds_subset_Icc (l i) (u i) (x i) (delta i) hmem)
    · exact Or.inl hmem
  · refine (Finset.card_le_card fun i hi ↦ ?_).trans hx_card
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hmem := hxHat i
    split_ifs at hmem with hxi
    · exact hxi
    · exact (hi hmem).elim

/-- Logistic swap-probability formula $p_{swap}(g) = 1 / (1 + \exp(-0.005 g))$. -/
@[nolint defsWithUnderscore]
noncomputable def pSwap (g : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(1 / 200 : ℝ) * g))

lemma pSwap_def (g : ℝ) : pSwap g = 1 / (1 + Real.exp (-(1 / 200 : ℝ) * g)) := by rfl

/-- Strict monotonicity of `pSwap` on `ℝ` (`pSwap 0 = 0.5 < pSwap g` for `0 < g`), showing that
a negative exponent `-0.005 * g` yields a strictly increasing rather than decreasing swap schedule.
-/
theorem erratum_pSwap_strictMono : StrictMono pSwap := by
  intro g₁ g₂ hlt
  rw [pSwap_def, pSwap_def]
  have h1 : 0 < 1 + Real.exp (-(1 / 200 : ℝ) * g₂) := by positivity
  have hexp : Real.exp (-(1 / 200 : ℝ) * g₂) < Real.exp (-(1 / 200 : ℝ) * g₁) := by
    rw [Real.exp_lt_exp]
    linarith
  exact one_div_lt_one_div_of_lt h1 (by linarith)

/-- Decreasing logistic swap-probability schedule $p_{swap}^{dec}(g) = 1 / (1 + \exp(0.005 g))$. -/
@[nolint defsWithUnderscore]
noncomputable def pSwapDecreasing (g : ℝ) : ℝ :=
  1 / (1 + Real.exp ((1 / 200 : ℝ) * g))

lemma pSwapDecreasing_def (g : ℝ) :
    pSwapDecreasing g = 1 / (1 + Real.exp ((1 / 200 : ℝ) * g)) := by rfl

/-- Strict antitonicity of `pSwapDecreasing` on `ℝ`. -/
theorem pSwapDecreasing_strictAnti : StrictAnti pSwapDecreasing := by
  intro g₁ g₂ hlt
  rw [pSwapDecreasing_def, pSwapDecreasing_def]
  have h1 : 0 < 1 + Real.exp ((1 / 200 : ℝ) * g₁) := by positivity
  have hexp : Real.exp ((1 / 200 : ℝ) * g₁) < Real.exp ((1 / 200 : ℝ) * g₂) := by
    rw [Real.exp_lt_exp]
    linarith
  exact one_div_lt_one_div_of_lt h1 (by linarith)

/-- For all `0 ≤ g`, `pSwapDecreasing g` lies in `(0, 0.5]`. -/
theorem pSwapDecreasing_mem_Ioc {g : ℝ} (hg : 0 ≤ g) :
    pSwapDecreasing g ∈ Set.Ioc 0 (1 / 2 : ℝ) := by
  rw [pSwapDecreasing_def]
  have hexp : 1 ≤ Real.exp ((1 / 200 : ℝ) * g) := Real.one_le_exp (by positivity)
  have hden : 2 ≤ 1 + Real.exp ((1 / 200 : ℝ) * g) := by linarith
  refine ⟨by positivity, ?_⟩
  exact one_div_le_one_div_of_le (by norm_num) hden

end MutationOperator

section InitializationAndStepInvariants

variable {n : ℕ}

/-- Neighborhood rebalancing candidate around `x₀`: subtracts `d j` on `j ∈ Jminus`, adds `d j` on
`j ∈ Jplus`, and leaves all remaining coordinates equal to `x₀ j`. -/
@[nolint defsWithUnderscore]
def rebalanceInit (x₀ : EuclideanSpace ℝ (Fin n)) (Jminus Jplus : Finset (Fin n))
    (d : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦
    if j ∈ Jminus then x₀ j - d j
    else if j ∈ Jplus then x₀ j + d j
    else x₀ j

lemma rebalanceInit_def (x₀ : EuclideanSpace ℝ (Fin n)) (Jminus Jplus : Finset (Fin n))
    (d : Fin n → ℝ) :
    rebalanceInit x₀ Jminus Jplus d =
      WithLp.toLp 2 fun j ↦
        if j ∈ Jminus then x₀ j - d j
        else if j ∈ Jplus then x₀ j + d j
        else x₀ j := by rfl

@[simp, grind =]
lemma rebalanceInit_apply (x₀ : EuclideanSpace ℝ (Fin n)) (Jminus Jplus : Finset (Fin n))
    (d : Fin n → ℝ) (j : Fin n) :
    rebalanceInit x₀ Jminus Jplus d j =
      if j ∈ Jminus then x₀ j - d j
      else if j ∈ Jplus then x₀ j + d j
      else x₀ j := by rfl

/-- When `Jminus` and `Jplus` are disjoint and have equal total reallocated weight
`∑_{J⁻} d_j = ∑_{J⁺} d_j`, `rebalanceInit` preserves `SatisfiesBudget`. -/
theorem rebalanceInit_budget {x₀ : EuclideanSpace ℝ (Fin n)} {Jminus Jplus : Finset (Fin n)}
    (hdisj : Disjoint Jminus Jplus) {d : Fin n → ℝ}
    (hbudg : SatisfiesBudget x₀)
    (heq_sum : ∑ j ∈ Jminus, d j = ∑ j ∈ Jplus, d j) :
    SatisfiesBudget (rebalanceInit x₀ Jminus Jplus d) := by
  classical
  rw [satisfiesBudget_iff] at hbudg ⊢
  have hsplit : ∀ f : Fin n → ℝ,
      ∑ i : Fin n, f i =
        (∑ i ∈ Jminus, f i + ∑ i ∈ Jplus, f i) +
          ∑ i ∈ Finset.univ \ (Jminus ∪ Jplus), f i := by
    intro f
    rw [← Finset.sum_union hdisj, add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
  rw [hsplit (fun i ↦ rebalanceInit x₀ Jminus Jplus d i)]
  have hs1 : ∑ i ∈ Jminus, rebalanceInit x₀ Jminus Jplus d i =
      ∑ i ∈ Jminus, x₀ i - ∑ i ∈ Jminus, d i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have hs2 : ∑ i ∈ Jplus, rebalanceInit x₀ Jminus Jplus d i =
      ∑ i ∈ Jplus, x₀ i + ∑ i ∈ Jplus, d i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hni : i ∉ Jminus := Finset.disjoint_right.mp hdisj hi
    simp [hni, hi]
  have hs3 : ∑ i ∈ Finset.univ \ (Jminus ∪ Jplus), rebalanceInit x₀ Jminus Jplus d i =
      ∑ i ∈ Finset.univ \ (Jminus ∪ Jplus), x₀ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hni : i ∉ Jminus ∪ Jplus := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_union, not_or] at hni
    simp [hni.1, hni.2]
  have hx₀_split := hsplit (fun i ↦ x₀ i)
  linarith

/-- When `Jminus` and `Jplus` are disjoint, `0 ≤ d_j` on `Jminus ∪ Jplus`, and
`∑_{J⁻} d_j = dp = ∑_{J⁺} d_j` with `2 * dp ≤ tr`, `rebalanceInit` satisfies
`SatisfiesTurnover x₀ tr`. -/
theorem rebalanceInit_turnover {x₀ : EuclideanSpace ℝ (Fin n)} {Jminus Jplus : Finset (Fin n)}
    (hdisj : Disjoint Jminus Jplus) {d : Fin n → ℝ} {dp tr : ℝ}
    (hdM : ∀ j ∈ Jminus, 0 ≤ d j)
    (hdP : ∀ j ∈ Jplus, 0 ≤ d j)
    (hsumM : ∑ j ∈ Jminus, d j = dp)
    (hsumP : ∑ j ∈ Jplus, d j = dp)
    (hdp : 2 * dp ≤ tr) :
    SatisfiesTurnover x₀ tr (rebalanceInit x₀ Jminus Jplus d) := by
  classical
  rw [satisfiesTurnover_iff]
  have hsplit : ∑ i : Fin n, |rebalanceInit x₀ Jminus Jplus d i - x₀ i| =
      (∑ i ∈ Jminus, |rebalanceInit x₀ Jminus Jplus d i - x₀ i| +
        ∑ i ∈ Jplus, |rebalanceInit x₀ Jminus Jplus d i - x₀ i|) +
        ∑ i ∈ Finset.univ \ (Jminus ∪ Jplus), |rebalanceInit x₀ Jminus Jplus d i - x₀ i| := by
    rw [← Finset.sum_union hdisj, add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
  have hs1 : ∑ i ∈ Jminus, |rebalanceInit x₀ Jminus Jplus d i - x₀ i| = dp := by
    rw [← hsumM]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [rebalanceInit_apply, hi, ↓reduceIte, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg (hdM i hi)]
  have hs2 : ∑ i ∈ Jplus, |rebalanceInit x₀ Jminus Jplus d i - x₀ i| = dp := by
    rw [← hsumP]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hni : i ∉ Jminus := Finset.disjoint_right.mp hdisj hi
    simp only [rebalanceInit_apply, hni, ↓reduceIte, hi, add_sub_cancel_left,
      abs_of_nonneg (hdP i hi)]
  have hs3 : ∑ i ∈ Finset.univ \ (Jminus ∪ Jplus),
      |rebalanceInit x₀ Jminus Jplus d i - x₀ i| = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hni : i ∉ Jminus ∪ Jplus := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_union, not_or] at hni
    simp [hni.1, hni.2]
  linarith

/-- Full feasibility of `rebalanceInit x₀ Jminus Jplus d` in `mixedFeasibleSet l u k x₀ tr` when
`x₀ ∈ cardSemiContSimplexSet k l u`, `Jminus ⊆ activeSupport x₀`, `Jplus` is disjoint from
`activeSupport x₀`, the reallocated weights satisfy semi-continuous box bounds and balance to
`dp ≤ tr / 2`, and the number `Jplus.card` of newly activated assets does not exceed the number
of assets in `Jminus` reduced to zero (`(Jminus.filter fun j ↦ x₀ j - d j = 0).card`). -/
theorem rebalanceInit_mem_mixedFeasibleSet {l u : Fin n → ℝ} {k : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ cardSemiContSimplexSet k l u)
    {Jminus Jplus : Finset (Fin n)} (hJminus : Jminus ⊆ activeSupport x₀)
    (hJplus_zero : ∀ j ∈ Jplus, x₀ j = 0)
    {d : Fin n → ℝ} {dp tr : ℝ}
    (hdM : ∀ j ∈ Jminus, 0 ≤ d j ∧
      (x₀ j - d j = 0 ∨ (l j ≤ x₀ j - d j ∧ x₀ j - d j ≤ u j)))
    (hdP : ∀ j ∈ Jplus, l j ≤ d j ∧ d j ≤ u j)
    (hl_nn : ∀ j ∈ Jplus, 0 ≤ l j)
    (hsumM : ∑ j ∈ Jminus, d j = dp)
    (hsumP : ∑ j ∈ Jplus, d j = dp)
    (hdp : 2 * dp ≤ tr)
    (hzero : Jplus.card ≤ (Jminus.filter fun j ↦ x₀ j - d j = 0).card) :
    ∃ delta : Fin n → Bool,
      (delta, rebalanceInit x₀ Jminus Jplus d) ∈ mixedFeasibleSet l u k x₀ tr := by
  classical
  have hdisj : Disjoint Jminus Jplus := by
    rw [Finset.disjoint_left]
    intro j hjM hjP
    have hne : x₀ j ≠ 0 := mem_activeSupport_iff.mp (hJminus hjM)
    exact hne (hJplus_zero j hjP)
  rw [mem_cardSemiContSimplexSet_iff] at hx₀
  let y := rebalanceInit x₀ Jminus Jplus d
  let delta : Fin n → Bool := fun i ↦ decide (y i ≠ 0)
  have hbudg : SatisfiesBudget y :=
    rebalanceInit_budget hdisj (satisfiesBudget_iff.mpr hx₀.2.2) (hsumM.trans hsumP.symm)
  have hturn : SatisfiesTurnover x₀ tr y :=
    rebalanceInit_turnover hdisj (fun j hj ↦ (hdM j hj).1)
      (fun j hj ↦ (hl_nn j hj).trans (hdP j hj).1) hsumM hsumP hdp
  have hy_box : ∀ i, y i = 0 ∨ (l i ≤ y i ∧ y i ≤ u i) := by
    intro i
    simp only [y, rebalanceInit_apply]
    by_cases hiM : i ∈ Jminus
    · simp only [hiM, ↓reduceIte]
      exact (hdM i hiM).2
    · by_cases hiP : i ∈ Jplus
      · simp only [hiM, ↓reduceIte, hiP, hJplus_zero i hiP, zero_add]
        exact Or.inr (hdP i hiP)
      · simp only [hiM, hiP, ↓reduceIte]
        exact hx₀.2.1 i
  have hcard : (activeSupport y).card ≤ k := by
    let Jzero := Jminus.filter fun j ↦ x₀ j - d j = 0
    have hJzero_sub : Jzero ⊆ activeSupport x₀ :=
      (Finset.filter_subset _ Jminus).trans hJminus
    have hsupp_sub : activeSupport y ⊆ (activeSupport x₀ \ Jzero) ∪ Jplus := by
      intro i hi
      rw [mem_activeSupport_iff] at hi
      simp only [y, rebalanceInit_apply] at hi
      by_cases hiM : i ∈ Jminus
      · simp only [hiM, ↓reduceIte] at hi
        refine Finset.mem_union_left Jplus (Finset.mem_sdiff.mpr ⟨hJminus hiM, ?_⟩)
        intro hmem
        exact hi (Finset.mem_filter.mp hmem).2
      · by_cases hiP : i ∈ Jplus
        · exact Finset.mem_union_right _ hiP
        · simp only [hiM, hiP, ↓reduceIte] at hi
          refine Finset.mem_union_left Jplus
            (Finset.mem_sdiff.mpr ⟨mem_activeSupport_iff.mpr hi, ?_⟩)
          intro hmem
          exact hiM (Finset.mem_filter.mp hmem).1
    have hx₀_card : (activeSupport x₀).card ≤ k := by
      have heq : activeSupport x₀ = Finset.univ.filter fun i ↦ x₀ i ≠ 0 := by
        ext i; simp [mem_activeSupport_iff]
      rw [heq]
      exact hx₀.1
    calc (activeSupport y).card
        ≤ ((activeSupport x₀ \ Jzero) ∪ Jplus).card := Finset.card_le_card hsupp_sub
      _ ≤ (activeSupport x₀ \ Jzero).card + Jplus.card := Finset.card_union_le _ _
      _ ≤ (activeSupport x₀ \ Jzero).card + Jzero.card := Nat.add_le_add_left hzero _
      _ = (activeSupport x₀).card := Finset.card_sdiff_add_card_eq_card hJzero_sub
      _ ≤ k := hx₀_card
  refine ⟨delta, mem_mixedFeasibleSet_iff.mpr ⟨hbudg, ?_, ?_, hturn⟩⟩
  · rw [satisfiesCardinality_iff]
    have heq_supp : (Finset.univ.filter fun i ↦ delta i = true) = activeSupport y := by
      ext i
      simp [delta, mem_activeSupport_iff]
    rw [heq_supp]
    exact hcard
  · change SatisfiesBox l u delta y
    rw [satisfiesBox_iff]
    intro i
    by_cases hyi : y i = 0
    · have hd0 : delta i = false := decide_eq_false (not_not.mpr hyi)
      rw [hd0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hyi.ge, hyi.le⟩
    · rcases hy_box i with h0 | hlu'
      · exact (hyi h0).elim
      · have hd1 : delta i = true := decide_eq_true hyi
        rw [hd1]
        simpa only [↓reduceIte] using hlu'

/-- Counterexample on `EuclideanSpace ℝ (Fin 3)` (`k = 2`, `0 < l_i < u_i ≤ 1`, `tr = 1`) showing
that the literal Section 3.4 condition `Jplus.card ≤ Jminus.card` (`k'' ≤ k'`) is insufficient to
preserve cardinality `≤ k` when reduced weights in `Jminus` remain positive. -/
theorem erratum_rebalanceInit_card_exceeds_k :
    ∃ (l u : Fin 3 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
      (Jminus Jplus : Finset (Fin 3)) (d : Fin 3 → ℝ) (dp tr : ℝ),
      (∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1) ∧
      0 ≤ tr ∧ tr ≤ 1 ∧
      x₀ ∈ cardSemiContSimplexSet 2 l u ∧
      Jminus ⊆ activeSupport x₀ ∧
      (∀ j ∈ Jplus, x₀ j = 0) ∧
      Jplus.card ≤ Jminus.card ∧
      (∀ j ∈ Jminus, 0 ≤ d j ∧
        (x₀ j - d j = 0 ∨ (l j ≤ x₀ j - d j ∧ x₀ j - d j ≤ u j))) ∧
      (∀ j ∈ Jplus, l j ≤ d j ∧ d j ≤ u j) ∧
      ∑ j ∈ Jminus, d j = dp ∧
      ∑ j ∈ Jplus, d j = dp ∧
      2 * dp ≤ tr ∧
      2 < (activeSupport (rebalanceInit x₀ Jminus Jplus d)).card := by
  let l : Fin 3 → ℝ := ![0.1, 0.1, 0.1]
  let u : Fin 3 → ℝ := ![1, 1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[0.5, 0.5, 0]
  let Jminus : Finset (Fin 3) := {0}
  let Jplus : Finset (Fin 3) := {2}
  let d : Fin 3 → ℝ := ![0.2, 0, 0.2]
  refine ⟨l, u, x₀, Jminus, Jplus, d, 0.2, 1, ?_, by norm_num, by norm_num, ?_, ?_, ?_,
    by decide, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · intro i; fin_cases i <;> norm_num [l, u]
  · rw [mem_cardSemiContSimplexSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hsupp : (Finset.univ.filter fun i : Fin 3 ↦ x₀ i ≠ 0) = {0, 1} := by
        ext i; fin_cases i <;> simp [x₀] <;> norm_num
      rw [hsupp]; decide
    · intro i; fin_cases i <;> simp [x₀, l, u] <;> norm_num
    · simp [x₀, Fin.sum_univ_three]; norm_num
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    rw [mem_activeSupport_iff]
    simp [x₀]; norm_num
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    simp [x₀]
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    simp [d, x₀, l, u]; norm_num
  · intro j hj
    rw [Finset.mem_singleton] at hj
    subst hj
    simp [d, l, u]; norm_num
  · simp [Jminus, d]
  · simp [Jplus, d]
  · have hsupp : activeSupport (rebalanceInit x₀ Jminus Jplus d) = Finset.univ := by
      ext i
      rw [mem_activeSupport_iff]
      fin_cases i <;> simp [rebalanceInit_apply, Jminus, Jplus, x₀, d] <;> norm_num
    rw [hsupp, Finset.card_fin]
    omega

/-- Non-rebalancing specialization: when `x₀ = 0` and `tr = 1`, every portfolio
`x ∈ cardBoxSimplexSet Kstar l u` with `0 ≤ l_i` automatically satisfies `SatisfiesTurnover 0 1 x`.
-/
theorem noRebalance_turnover_satisfied {Kstar : Finset (Fin n)} {l u : Fin n → ℝ}
    (hl : ∀ i, 0 ≤ l i) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cardBoxSimplexSet Kstar l u) :
    SatisfiesTurnover 0 1 x := by
  rw [mem_cardBoxSimplexSet_iff] at hx
  rw [satisfiesTurnover_iff]
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by
    by_cases hiK : i ∈ Kstar
    · rcases hx.1 i hiK with h0 | hlu
      · exact h0.ge
      · exact (hl i).trans hlu.1
    · exact (hx.2.1 i hiK).ge
  calc ∑ i : Fin n, |x i - (0 : EuclideanSpace ℝ (Fin n)) i|
      = ∑ i : Fin n, x i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [abs_of_nonneg (hx_nn i)]
    _ = 1 := hx.2.2
    _ ≤ 1 := le_rfl

/-- Projected ALLSO-MUT-H position update mapping `allsoPosUpdate x v` onto
`cardBoxSimplexSet Kstar l u` via `projCardBoxSimplex`. -/
@[nolint defsWithUnderscore]
noncomputable def allsoProjectedPos (Kstar : Finset (Fin n)) (l u : Fin n → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  projCardBoxSimplex Kstar l u (allsoPosUpdate x v)

/-- Whenever `cardBoxSimplexSet Kstar l u` is nonempty, `allsoProjectedPos` returns a feasible
portfolio in `cardBoxSimplexSet Kstar l u`. -/
theorem allsoProjectedPos_mem {Kstar : Finset (Fin n)} {l u : Fin n → ℝ}
    (hne : (cardBoxSimplexSet Kstar l u).Nonempty) (x v : EuclideanSpace ℝ (Fin n)) :
    allsoProjectedPos Kstar l u x v ∈ cardBoxSimplexSet Kstar l u :=
  projCardBoxSimplex_mem hne (allsoPosUpdate x v)

/-- Elitist selection between a candidate portfolio `cand` and current particle `curr` using
`selfAdaptivePenalty` via `ParticleSwarm.nextPBest`. -/
@[nolint defsWithUnderscore]
noncomputable def allsoPenaltySelect (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (tr fMin fMax psiMax rfRatio fRef : ℝ)
    (cand curr : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ParticleSwarm.nextPBest
    (fun z ↦ selfAdaptivePenalty fMin fMax psiMax rfRatio fRef (f z) (turnoverExcess x₀ tr z))
    cand curr

/-- `allsoPenaltySelect` preserves membership in `cardBoxSimplexSet Kstar l u` and weakly improves
`selfAdaptivePenalty` relative to `curr`. -/
theorem allsoPenaltySelect_mem_and_le (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (tr fMin fMax psiMax rfRatio fRef : ℝ)
    {Kstar : Finset (Fin n)} {l u : Fin n → ℝ}
    {cand curr : EuclideanSpace ℝ (Fin n)}
    (hcand : cand ∈ cardBoxSimplexSet Kstar l u)
    (hcurr : curr ∈ cardBoxSimplexSet Kstar l u) :
    let sel := allsoPenaltySelect f x₀ tr fMin fMax psiMax rfRatio fRef cand curr
    sel ∈ cardBoxSimplexSet Kstar l u ∧
      selfAdaptivePenalty fMin fMax psiMax rfRatio fRef (f sel) (turnoverExcess x₀ tr sel) ≤
        selfAdaptivePenalty fMin fMax psiMax rfRatio fRef (f curr) (turnoverExcess x₀ tr curr) := by
  let pen : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ selfAdaptivePenalty fMin fMax psiMax rfRatio fRef (f z) (turnoverExcess x₀ tr z)
  exact ⟨ParticleSwarm.nextPBest_mem pen hcand hcurr,
    ParticleSwarm.f_nextPBest_le_curr pen cand curr⟩

end InitializationAndStepInvariants

end Papers.arxiv_2206_14760
