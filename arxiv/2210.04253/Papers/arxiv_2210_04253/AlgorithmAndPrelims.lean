module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Dolhare, Vivek Borkar, "A
   Concentration Bound for Distributed Stochastic Approximation", arXiv:2210.04253 (v1),
   https://arxiv.org/abs/2210.04253. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import Papers.arxiv_2210_04253.GossipContraction

import Mathlib.Analysis.ODE.Gronwall

/-!
# Distributed Stochastic Approximation Scheme, Block Clock, and Averaged ODE Flow

Formalizes the distributed stochastic approximation recursion (`\eqref{single-eq}`,
`\eqref{matrix-eq}`), single-agent row-wise equivalence (`isDistributedSA_iff_agentRow`),
multi-step unrolling (`\eqref{one}`), stationary-averaged ODE drift (`\eqref{diff-eq}`), block
clock `n_k, υ_k, T_k`, noise convolution `δ_{n, m}`, and autonomous averaged ODE flow built on
`ODE.nonautFlowGlobal` (`PaperLib.Analysis.ODE.NonautonomousFlow`) in Harsh Dolhare and Vivek
Borkar, *A Concentration Bound for Distributed Stochastic Approximation* (`arXiv:2210.04253v1`,
`Allerton-paper.tex`, Sections 2–3).

## Main declarations

* `agentRow`, `replicateRow`, `distributedDrift`, `averagedDrift`, `norm_averagedDrift_sub_le`,
  `lipschitzWith_averagedDrift`
* `IsDistributedSA`, `isDistributedSA_iff`, `isDistributedSA_iff_agentRow`,
  `noiseConv`, `noiseConv_def`, `IsDistributedSA.unroll`
* `nextBlockIndex`, `nextBlockIndex_def`, `blockIndex`, `blockSpan`, `blockSpan_def`,
  `blockTime`, `blockTime_def`, `tendsto_blockSpan_atTop`
* `autonomousFlow`, `autonomousFlow_def`, `exists_unique_global_ode_solution`,
  `autonomousFlow_shift`, `norm_autonomousFlow_sub_le`, `autonomousFlow_eq_add_intervalIntegral`

## Source correspondence

* `Allerton-paper.tex` (`arXiv:2210.04253v1`), Sections 2–3 (lines 80–195):
  - Equations `\eqref{single-eq}`–`\eqref{matrix-eq}`: `IsDistributedSA`,
    `isDistributedSA_iff_agentRow`.
  - Equation `\eqref{diff-eq}`: `averagedDrift`, `autonomousFlow`,
    `exists_unique_global_ode_solution`.
  - Section 3 block clock & equation `\eqref{one}`: `blockIndex`, `blockSpan`, `blockTime`,
    `noiseConv`, `IsDistributedSA.unroll`.

## Formalization Notes

* `IsDistributedSA.unroll` and `noiseConv` index the `m`-step convolution over `0 ≤ i < m` (with
  noise step `M (n + i + 1)`), matching the `i = 0` lower index used in lines 380–392 rather than
  the `i = 1` / `M(n_k + 1)` typographical index in `\eqref{one}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_04253

open Filter Finset Function Matrix ODE ProbabilityTheory Set
open scoped BigOperators Matrix NNReal Topology

section DistributedSAScheme

/-- Extract agent `i`'s state row `X_i ∈ EuclideanSpace ℝ κ` from `X : Matrix ι κ ℝ`. -/
def agentRow {ι κ : Type*} (X : Matrix ι κ ℝ) (i : ι) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 (fun j ↦ X i j)

theorem agentRow_def {ι κ : Type*} (X : Matrix ι κ ℝ) (i : ι) :
    agentRow X i = WithLp.toLp 2 (fun j ↦ X i j) := rfl

@[simp] theorem agentRow_apply {ι κ : Type*} (X : Matrix ι κ ℝ) (i : ι) (j : κ) :
    agentRow X i j = X i j := rfl

/-- Replicate a consensus vector `x ∈ EuclideanSpace ℝ κ` across all agent rows `1 * xᵀ`. -/
def replicateRow (ι : Type*) {κ : Type*} (x : EuclideanSpace ℝ κ) : Matrix ι κ ℝ :=
  Matrix.of fun _ j ↦ x j

theorem replicateRow_def (ι : Type*) {κ : Type*} (x : EuclideanSpace ℝ κ) :
    replicateRow ι x = Matrix.of fun _ j ↦ x j := rfl

@[simp] theorem replicateRow_apply {ι κ : Type*} (x : EuclideanSpace ℝ κ) (i : ι) (j : κ) :
    replicateRow ι x i j = x j := rfl

theorem replicateRow_add {ι κ : Type*} (x y : EuclideanSpace ℝ κ) :
    replicateRow ι (x + y) = replicateRow ι x + replicateRow ι y := by ext i j; simp

theorem replicateRow_sub {ι κ : Type*} (x y : EuclideanSpace ℝ κ) :
    replicateRow ι (x - y) = replicateRow ι x - replicateRow ι y := by ext i j; simp

theorem replicateRow_smul {ι κ : Type*} (c : ℝ) (x : EuclideanSpace ℝ κ) :
    replicateRow ι (c • x) = c • replicateRow ι x := by ext i j; simp

/-- Stacked local drift matrix `h(X)` whose `i`-th row is `h i (agentRow X i)`. -/
def distributedDrift {ι κ : Type*} (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (X : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ h i (agentRow X i) j

theorem distributedDrift_def {ι κ : Type*} (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (X : Matrix ι κ ℝ) :
    distributedDrift h X = Matrix.of fun i j ↦ h i (agentRow X i) j := rfl

@[simp] theorem distributedDrift_apply {ι κ : Type*}
    (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (X : Matrix ι κ ℝ) (i : ι) (j : κ) :
    distributedDrift h X i j = h i (agentRow X i) j := rfl

/-- Stationary-weighted averaged drift `∑ i, π i • h i x` on `EuclideanSpace ℝ κ`. -/
def averagedDrift {ι κ : Type*} [Fintype ι] (π : ι → ℝ)
    (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ :=
  ∑ i : ι, π i • h i x

theorem averagedDrift_def {ι κ : Type*} [Fintype ι] (π : ι → ℝ)
    (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ κ) :
    averagedDrift π h x = ∑ i : ι, π i • h i x := rfl

/-- Stationary projection `Π * G` equals `replicateRow ι (toLp 2 (π ᵥ* G))`. -/
theorem stationaryProj_mul_eq_replicateRow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (G : Matrix ι κ ℝ) :
    stationaryProj hStoch hPrim * G =
      replicateRow ι (WithLp.toLp 2 (stationaryDist hStoch hPrim ᵥ* G)) := by
  ext i j; simp [Matrix.mul_apply, vecMul, dotProduct]

/-- For synchronized rows `replicateRow ι x`, `Π * distributedDrift h (replicateRow ι x)`
replicates `averagedDrift π h x`. -/
theorem stationaryProj_mul_distributedDrift_replicateRow {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x : EuclideanSpace ℝ κ) :
    stationaryProj hStoch hPrim * distributedDrift h (replicateRow ι x) =
      replicateRow ι (averagedDrift (stationaryDist hStoch hPrim) h x) := by
  ext i j
  have hrow : ∀ r : ι, agentRow (replicateRow ι x) r = x := fun _ ↦ by ext; rfl
  simp [Matrix.mul_apply, averagedDrift, hrow]

/-- If each `h i` is `L`-Lipschitz on `EuclideanSpace ℝ κ` and `π` is a probability distribution,
then `averagedDrift π h` is `L`-Lipschitz. -/
theorem norm_averagedDrift_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : ι → ℝ} (hπ : IsProbDist π) {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ℝ}
    (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖) (x y : EuclideanSpace ℝ κ) :
    ‖averagedDrift π h x - averagedDrift π h y‖ ≤ L * ‖x - y‖ := by
  rw [averagedDrift_def, averagedDrift_def, ← Finset.sum_sub_distrib]
  calc
    ‖∑ i : ι, (π i • h i x - π i • h i y)‖
        ≤ ∑ i : ι, ‖π i • (h i x - h i y)‖ := by
          simpa only [smul_sub] using norm_sum_le Finset.univ fun i ↦ π i • h i x - π i • h i y
    _ = ∑ i : ι, π i * ‖h i x - h i y‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hπ.nonneg i)]
    _ ≤ ∑ i : ι, π i * (L * ‖x - y‖) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hLip i x y) (hπ.nonneg i)
    _ = L * ‖x - y‖ := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]

/-- Bundled `LipschitzWith ⟨L, hL⟩` corollary of `norm_averagedDrift_sub_le`. -/
theorem lipschitzWith_averagedDrift {ι κ : Type*} [Fintype ι] [Fintype κ]
    {π : ι → ℝ} (hπ : IsProbDist π) {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {L : ℝ}
    (hL : 0 ≤ L) (hLip : ∀ i x y, ‖h i x - h i y‖ ≤ L * ‖x - y‖) :
    LipschitzWith ⟨L, hL⟩ (averagedDrift π h) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_averagedDrift_sub_le hπ hLip x y

/-- Distributed stochastic approximation recursion:
`X(n + 1) = P * X(n) + a(n) • (distributedDrift h (X n) + M(n + 1))`. -/
def IsDistributedSA {ι κ : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (a : ℕ → ℝ)
    (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (X M : ℕ → Matrix ι κ ℝ) : Prop :=
  ∀ n : ℕ, X (n + 1) = P * X n + a n • (distributedDrift h (X n) + M (n + 1))

@[simp, grind =] theorem isDistributedSA_iff {ι κ : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} {a : ℕ → ℝ}
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {X M : ℕ → Matrix ι κ ℝ} :
    IsDistributedSA P a h X M ↔
      ∀ n : ℕ, X (n + 1) = P * X n + a n • (distributedDrift h (X n) + M (n + 1)) := Iff.rfl

/-- Equivalence between the matrix distributed SA recursion and the agent-wise vector recursion
`x^i(n + 1) = ∑_j p_{i,j} x^j(n) + a(n) (h^i(x^i(n)) + M^i(n + 1))`. -/
theorem isDistributedSA_iff_agentRow {ι κ : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} {a : ℕ → ℝ}
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} {X M : ℕ → Matrix ι κ ℝ} :
    IsDistributedSA P a h X M ↔
      ∀ (n : ℕ) (i : ι),
        agentRow (X (n + 1)) i =
          (∑ j : ι, P i j • agentRow (X n) j) +
            a n • (h i (agentRow (X n) i) + agentRow (M (n + 1)) i) := by
  rw [isDistributedSA_iff]
  constructor
  · intro hSA n i
    ext k
    have hent := congrFun (congrFun (hSA n) i) k
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, distributedDrift_apply,
      PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, agentRow_apply,
      smul_eq_mul] using hent
  · intro hrow n
    ext i k
    have hent := congrArg (fun v : EuclideanSpace ℝ κ ↦ v k) (hrow n i)
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, distributedDrift_apply,
      PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, agentRow_apply,
      smul_eq_mul] using hent

/-- Noise convolution `δ_{n, m} = ∑_{i=0}^{m-1} a(n + i) P^{m - 1 - i} M(n + i + 1)`
in the multi-step unrolling of `IsDistributedSA`. -/
def noiseConv {ι κ : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (a : ℕ → ℝ)
    (M : ℕ → Matrix ι κ ℝ) (n m : ℕ) : Matrix ι κ ℝ :=
  ∑ i ∈ Finset.range m, a (n + i) • (P ^ (m - 1 - i) * M (n + i + 1))

theorem noiseConv_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (a : ℕ → ℝ)
    (M : ℕ → Matrix ι κ ℝ) (n m : ℕ) :
    noiseConv P a M n m =
      ∑ i ∈ Finset.range m, a (n + i) • (P ^ (m - 1 - i) * M (n + i + 1)) := rfl

@[simp] theorem noiseConv_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (a : ℕ → ℝ) (M : ℕ → Matrix ι κ ℝ) (n : ℕ) :
    noiseConv P a M n 0 = 0 := by simp [noiseConv]

theorem noiseConv_succ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (a : ℕ → ℝ) (M : ℕ → Matrix ι κ ℝ) (n m : ℕ) :
    noiseConv P a M n (m + 1) = P * noiseConv P a M n m + a (n + m) • M (n + m + 1) := by
  rw [noiseConv, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    Matrix.one_mul, noiseConv, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← pow_succ', show m - i = m - 1 - i + 1 by omega]

/-- Exact `m`-step unrolling of `IsDistributedSA`:
`X(n + m) = P^m X(n) + ∑_{i=0}^{m-1} a(n+i) P^{m-1-i} h(X(n+i)) + δ_{n,m}`. -/
theorem IsDistributedSA.unroll {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {a : ℕ → ℝ} {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {X M : ℕ → Matrix ι κ ℝ} (hSA : IsDistributedSA P a h X M) (n m : ℕ) :
    X (n + m) = P ^ m * X n +
      (∑ i ∈ Finset.range m, a (n + i) • (P ^ (m - 1 - i) * distributedDrift h (X (n + i)))) +
      noiseConv P a M n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, hSA (n + m)]
    nth_rw 1 [ih]
    rw [noiseConv_succ, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.one_mul]
    have hdrift : P * ∑ i ∈ Finset.range m,
          a (n + i) • (P ^ (m - 1 - i) * distributedDrift h (X (n + i))) =
        ∑ i ∈ Finset.range m, a (n + i) • (P ^ (m - i) * distributedDrift h (X (n + i))) := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← pow_succ', show m - 1 - i + 1 = m - i by omega]
    rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← pow_succ', hdrift, smul_add]
    abel

end DistributedSAScheme

section BlockClock

/-- Next block index after `n` at horizon `T > 0`: least `m ≥ n` with
`stepClock a n + T ≤ stepClock a m` when such `m` exists, else `n`. -/
def nextBlockIndex (a : ℕ → ℝ) (T : ℝ) (n : ℕ) : ℕ :=
  @dite _ (∃ m : ℕ, n ≤ m ∧ stepClock a n + T ≤ stepClock a m) (Classical.dec _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.dec _) h) (fun _ ↦ n)

theorem nextBlockIndex_def (a : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    nextBlockIndex a T n =
      @dite _ (∃ m : ℕ, n ≤ m ∧ stepClock a n + T ≤ stepClock a m) (Classical.dec _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.dec _) h) (fun _ ↦ n) := rfl

/-- Iterated block indices `n_0 = n₀`, `n_{k+1} = nextBlockIndex a T n_k`. -/
def blockIndex (a : ℕ → ℝ) (T : ℝ) (n₀ : ℕ) : ℕ → ℕ
  | 0 => n₀
  | k + 1 => nextBlockIndex a T (blockIndex a T n₀ k)

@[simp] theorem blockIndex_zero (a : ℕ → ℝ) (T : ℝ) (n₀ : ℕ) :
    blockIndex a T n₀ 0 = n₀ := rfl

@[simp] theorem blockIndex_succ (a : ℕ → ℝ) (T : ℝ) (n₀ k : ℕ) :
    blockIndex a T n₀ (k + 1) = nextBlockIndex a T (blockIndex a T n₀ k) := rfl

/-- Block step count `υ_k = n_{k+1} - n_k`. -/
def blockSpan (a : ℕ → ℝ) (T : ℝ) (n₀ k : ℕ) : ℕ :=
  blockIndex a T n₀ (k + 1) - blockIndex a T n₀ k

theorem blockSpan_def (a : ℕ → ℝ) (T : ℝ) (n₀ k : ℕ) :
    blockSpan a T n₀ k = blockIndex a T n₀ (k + 1) - blockIndex a T n₀ k := rfl

/-- Block timestamp `T_k = stepClock a (n_k)`. -/
def blockTime (a : ℕ → ℝ) (T : ℝ) (n₀ k : ℕ) : ℝ :=
  stepClock a (blockIndex a T n₀ k)

theorem blockTime_def (a : ℕ → ℝ) (T : ℝ) (n₀ k : ℕ) :
    blockTime a T n₀ k = stepClock a (blockIndex a T n₀ k) := rfl

theorem nextBlockIndex_spec {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a)
    {T : ℝ} (hT : 0 < T) (n : ℕ) :
    n < nextBlockIndex a T n ∧
      stepClock a n + T ≤ stepClock a (nextBlockIndex a T n) ∧
      ∀ m : ℕ, n ≤ m → m < nextBlockIndex a T n → stepClock a m < stepClock a n + T := by
  have hex : ∃ m : ℕ, n ≤ m ∧ stepClock a n + T ≤ stepClock a m := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      (((tendsto_stepClock_atTop_iff_not_summable ha_nn).mpr ha_div).eventually_ge_atTop
        (stepClock a n + T))
    exact ⟨max n M, le_max_left _ _, hM _ (le_max_right _ _)⟩
  let _ : DecidablePred (fun m : ℕ ↦ n ≤ m ∧ stepClock a n + T ≤ stepClock a m) :=
    fun _ ↦ Classical.dec _
  have hdef : nextBlockIndex a T n = @Nat.find _ (fun _ ↦ Classical.dec _) hex :=
    dite_eq_left_of_eq_true (eq_true hex)
  have hspec := @Nat.find_spec _ (fun _ ↦ Classical.dec _) hex
  have hne : nextBlockIndex a T n ≠ n := by
    intro heq
    have hle := hspec.2
    rw [← hdef, heq] at hle; linarith
  refine ⟨lt_of_le_of_ne (hdef ▸ hspec.1) hne.symm, hdef ▸ hspec.2, fun m hnm hlt ↦ ?_⟩
  rw [hdef] at hlt
  exact not_le.mp fun hge ↦ @Nat.find_min _ (fun _ ↦ Classical.dec _) hex _ hlt ⟨hnm, hge⟩

theorem nextBlockIndex_clock_sub_le {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a)
    {T : ℝ} (hT : 0 < T) (n : ℕ) :
    T ≤ stepClock a (nextBlockIndex a T n) - stepClock a n ∧
      stepClock a (nextBlockIndex a T n) - stepClock a n <
        T + a (nextBlockIndex a T n - 1) := by
  obtain ⟨hlt, hge, hmin⟩ := nextBlockIndex_spec ha_nn ha_div hT n
  refine ⟨by linarith, ?_⟩
  have hm_ge : n ≤ nextBlockIndex a T n - 1 := Nat.le_sub_one_of_lt hlt
  have hm_lt : nextBlockIndex a T n - 1 < nextBlockIndex a T n := Nat.sub_lt (by omega) zero_lt_one
  have hprev := hmin (nextBlockIndex a T n - 1) hm_ge hm_lt
  have hsucc : nextBlockIndex a T n - 1 + 1 = nextBlockIndex a T n := Nat.sub_add_cancel (by omega)
  have hstep := stepClock_succ a (nextBlockIndex a T n - 1)
  rw [hsucc] at hstep; linarith

theorem blockIndex_strictMono {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a)
    {T : ℝ} (hT : 0 < T) (n₀ : ℕ) :
    StrictMono (blockIndex a T n₀) :=
  strictMono_nat_of_lt_succ fun _ ↦ (nextBlockIndex_spec ha_nn ha_div hT _).1

theorem blockIndex_ge_add {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a)
    {T : ℝ} (hT : 0 < T) (n₀ k : ℕ) :
    n₀ + k ≤ blockIndex a T n₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt := (nextBlockIndex_spec ha_nn ha_div hT (blockIndex a T n₀ k)).1
    simp only [blockIndex_succ]; omega

theorem blockSpan_pos {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a)
    {T : ℝ} (hT : 0 < T) (n₀ k : ℕ) :
    0 < blockSpan a T n₀ k :=
  Nat.sub_pos_of_lt (nextBlockIndex_spec ha_nn ha_div hT _).1

theorem blockTime_sub_bounds {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_div : ¬ Summable a)
    {T : ℝ} (hT : 0 < T) (n₀ k : ℕ) :
    T ≤ blockTime a T n₀ (k + 1) - blockTime a T n₀ k ∧
      blockTime a T n₀ (k + 1) - blockTime a T n₀ k <
        T + a (blockIndex a T n₀ (k + 1) - 1) :=
  nextBlockIndex_clock_sub_le ha_nn ha_div hT (blockIndex a T n₀ k)

theorem tendsto_blockSpan_atTop {a : ℕ → ℝ} (ha : IsRobbinsMonroStepSize a)
    {T : ℝ} (hT : 0 < T) :
    ∀ M : ℕ, ∃ N : ℕ, ∀ n₀ ≥ N, ∀ k : ℕ, M ≤ blockSpan a T n₀ k := by
  intro M
  by_cases hM : M = 0
  · exact ⟨0, fun _ _ _ ↦ by omega⟩
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha.tendsto_zero (T / M) (div_pos hT hM_pos)
    refine ⟨N, fun n₀ hn₀ k ↦ ?_⟩
    by_contra! hlt
    have hn_ge : N ≤ blockIndex a T n₀ k :=
      hn₀.trans ((Nat.le_add_right n₀ k).trans
        (blockIndex_ge_add ha.nonneg ha.not_summable hT n₀ k))
    have hsum_le : stepClock a (blockIndex a T n₀ (k + 1)) -
        stepClock a (blockIndex a T n₀ k) < T := by
      have hle : blockIndex a T n₀ k ≤ blockIndex a T n₀ (k + 1) :=
        (nextBlockIndex_spec ha.nonneg ha.not_summable hT _).1.le
      rw [stepClock_sub_of_le hle]
      have hcard : (Finset.Ico (blockIndex a T n₀ k) (blockIndex a T n₀ (k + 1))).card =
          blockSpan a T n₀ k := by rw [Nat.card_Ico, blockSpan]
      calc
        ∑ j ∈ Finset.Ico (blockIndex a T n₀ k) (blockIndex a T n₀ (k + 1)), a j
            ≤ ∑ _j ∈ Finset.Ico (blockIndex a T n₀ k) (blockIndex a T n₀ (k + 1)), (T / M) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjN : N ≤ j := hn_ge.trans (Finset.mem_Ico.mp hj).1
              have hd := hN j hjN
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha.nonneg j)] at hd
              exact hd.le
        _ = (blockSpan a T n₀ k : ℝ) * (T / M) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ < (M : ℝ) * (T / M) :=
              mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) (div_pos hT hM_pos)
        _ = T := mul_div_cancel₀ T hM_pos.ne'
    have hge := (blockTime_sub_bounds ha.nonneg ha.not_summable hT n₀ k).1
    rw [blockTime, blockTime] at hge
    linarith

end BlockClock

section GlobalAutonomousFlow

/-- Global autonomous ODE flow solving `x'(t) = f(x(t))` with `x(t₀) = x₀`, defined directly via
`ODE.nonautFlowGlobal (fun _ ↦ f)` (`PaperLib.Analysis.ODE.NonautonomousFlow`). -/
def autonomousFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) (t₀ t : ℝ) : E :=
  ODE.nonautFlowGlobal (fun _ ↦ f) t₀ x₀ t

theorem autonomousFlow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) (t₀ t : ℝ) :
    autonomousFlow f x₀ t₀ t = ODE.nonautFlowGlobal (fun _ ↦ f) t₀ x₀ t := rfl

@[simp] theorem autonomousFlow_init {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (x₀ : E) (t₀ : ℝ) :
    autonomousFlow f x₀ t₀ t₀ = x₀ :=
  ODE.nonautFlowGlobal_init (fun _ ↦ f) t₀ x₀

private lemma uncurry_const_continuous {E : Type*} [NormedAddCommGroup E]
    {f : E → E} {K : ℝ≥0} (hLip : LipschitzWith K f) :
    Continuous (uncurry (fun _ : ℝ ↦ f)) :=
  hLip.continuous.comp continuous_snd

private lemma const_lip_bound {E : Type*} [NormedAddCommGroup E]
    {f : E → E} {K : ℝ≥0} (hLip : LipschitzWith K f) :
    ∀ _τ : ℝ, ∀ x y : E, ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ :=
  fun _ x y ↦ by simpa only [dist_eq_norm] using hLip.dist_le_mul x y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem hasDerivAt_autonomousFlow {f : E → E} {K : ℝ≥0} (hLip : LipschitzWith K f)
    (x₀ : E) (t₀ t : ℝ) :
    HasDerivAt (autonomousFlow f x₀ t₀) (f (autonomousFlow f x₀ t₀ t)) t :=
  ODE.hasDerivAt_nonautFlowGlobal (uncurry_const_continuous hLip) (const_lip_bound hLip) t₀ x₀ t

theorem continuous_autonomousFlow {f : E → E} {K : ℝ≥0} (hLip : LipschitzWith K f)
    (x₀ : E) (t₀ : ℝ) :
    Continuous (autonomousFlow f x₀ t₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_autonomousFlow hLip x₀ t₀ t).continuousAt

theorem autonomousFlow_unique {f : E → E} {K : ℝ≥0} (hLip : LipschitzWith K f)
    {x₀ : E} {t₀ : ℝ} {ψ : ℝ → E} (hψ₀ : ψ t₀ = x₀)
    (hψ : ∀ t : ℝ, HasDerivAt ψ (f (ψ t)) t) (t : ℝ) :
    ψ t = autonomousFlow f x₀ t₀ t :=
  ODE.eq_nonautFlowGlobal_of_hasDerivAt (uncurry_const_continuous hLip) (const_lip_bound hLip)
    hψ₀ hψ t

/-- Global existence and uniqueness on all of `ℝ` for any autonomous globally Lipschitz ODE
`x'(t) = f(x(t))` in a Banach space `E`. -/
theorem exists_unique_global_ode_solution {f : E → E} {K : ℝ≥0} (hLip : LipschitzWith K f)
    (t₀ : ℝ) (x₀ : E) :
    ∃! φ : ℝ → E, φ t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt φ (f (φ t)) t :=
  ⟨autonomousFlow f x₀ t₀,
    ⟨autonomousFlow_init f x₀ t₀, hasDerivAt_autonomousFlow hLip x₀ t₀⟩,
    fun _ hψ ↦ funext (autonomousFlow_unique hLip hψ.1 hψ.2)⟩

theorem autonomousFlow_shift {f : E → E} {K : ℝ≥0} (hLip : LipschitzWith K f)
    (x₀ : E) (t₀ s u : ℝ) :
    autonomousFlow f (autonomousFlow f x₀ t₀ s) s u = autonomousFlow f x₀ t₀ u :=
  (autonomousFlow_unique hLip rfl (fun t ↦ hasDerivAt_autonomousFlow hLip x₀ t₀ t) u).symm

/-- Autonomous time-translation invariance: `autonomousFlow f x₀ t₀ (t₀ + u) =
autonomousFlow f x₀ 0 u`. -/
theorem autonomousFlow_time_shift {f : E → E} {K : ℝ≥0} (hLip : LipschitzWith K f)
    (x₀ : E) (t₀ u : ℝ) :
    autonomousFlow f x₀ t₀ (t₀ + u) = autonomousFlow f x₀ 0 u := by
  refine autonomousFlow_unique hLip (ψ := fun s ↦ autonomousFlow f x₀ t₀ (t₀ + s))
    (t₀ := 0) ?_ (fun s ↦ ?_) u
  · rw [add_zero, autonomousFlow_init]
  · simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_autonomousFlow hLip x₀ t₀ (t₀ + s)).scomp s ((hasDerivAt_id s).const_add t₀)

theorem norm_autonomousFlow_sub_le {f : E → E} {K : ℝ≥0} (hLip : LipschitzWith K f)
    (x₁ x₂ : E) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    ‖autonomousFlow f x₁ t₀ t - autonomousFlow f x₂ t₀ t‖ ≤
      Real.exp ((K : ℝ) * (t - t₀)) * ‖x₁ - x₂‖ := by
  let g : ℝ → E := fun u ↦ autonomousFlow f x₁ t₀ u - autonomousFlow f x₂ t₀ u
  have hg_cont : ContinuousOn g (Icc t₀ t) :=
    ((continuous_autonomousFlow hLip x₁ t₀).sub
      (continuous_autonomousFlow hLip x₂ t₀)).continuousOn
  have hg_deriv : ∀ u ∈ Ico t₀ t, HasDerivWithinAt g
      (f (autonomousFlow f x₁ t₀ u) - f (autonomousFlow f x₂ t₀ u)) (Ici u) u :=
    fun u _ ↦ ((hasDerivAt_autonomousFlow hLip x₁ t₀ u).sub
      (hasDerivAt_autonomousFlow hLip x₂ t₀ u)).hasDerivWithinAt
  have hg_bound : ∀ u ∈ Ico t₀ t,
      ‖f (autonomousFlow f x₁ t₀ u) - f (autonomousFlow f x₂ t₀ u)‖ ≤
        (K : ℝ) * ‖g u‖ + 0 := fun u _ ↦ by
    simpa only [dist_eq_norm, add_zero] using
      hLip.dist_le_mul (autonomousFlow f x₁ t₀ u) (autonomousFlow f x₂ t₀ u)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hg_cont hg_deriv le_rfl hg_bound t
    ⟨ht, le_rfl⟩
  simpa only [g, autonomousFlow_init, gronwallBound_ε0, mul_comm] using hgron

/-- Integral (Duhamel / FTC) representation of `autonomousFlow`:
`autonomousFlow f x₀ t₀ (t₀ + u) = x₀ + ∫ s in 0..u, f (autonomousFlow f x₀ t₀ (t₀ + s))`. -/
theorem autonomousFlow_eq_add_intervalIntegral {f : E → E} {K : ℝ≥0}
    (hLip : LipschitzWith K f) (x₀ : E) (t₀ u : ℝ) :
    autonomousFlow f x₀ t₀ (t₀ + u) =
      x₀ + ∫ s in (0 : ℝ)..u, f (autonomousFlow f x₀ t₀ (t₀ + s)) := by
  let ψ : ℝ → E := fun s ↦ autonomousFlow f x₀ t₀ (t₀ + s)
  have hψ0 : ψ 0 = x₀ := by simp [ψ]
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (f (ψ s)) s := fun s ↦ by
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_autonomousFlow hLip x₀ t₀ (t₀ + s)).scomp s
        ((hasDerivAt_id s).const_add t₀)
  have hf_cont : Continuous (fun s : ℝ ↦ f (ψ s)) :=
    hLip.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦ (hψ_deriv s).continuousAt)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hψ_deriv s)
    (hf_cont.intervalIntegrable 0 u)
  rw [hψ0] at hint
  exact sub_eq_iff_eq_add'.mp hint.symm

end GlobalAutonomousFlow

end Papers.arxiv_2210_04253
end
