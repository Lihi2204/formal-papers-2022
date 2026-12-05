module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadTaghi Hajiaghayi, MohammadReza
   Khani, Debmalya Panigrahi, Max Springer, "Online Algorithms for the Santa Claus Problem",
   arXiv:2210.07333, https://arxiv.org/abs/2210.07333. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2210_07333.Defs
public import Papers.arxiv_2210_07333.SmoothMin
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2210_07333.WithoutReplacement

/-!
# Online Algorithms and Randomized Rounding for the Santa Claus Problem

This module formalizes the algorithmic results of Hajiaghayi, Khani, Panigrahi, and Springer,
*"Online Algorithms for the Santa Claus Problem"* (`arXiv:2210.07333`):

- **Algorithm 1 (`alg:smooth_greedy`, `main.tex:300-315`)**: `smoothGreedyWithRestart`, a causal
  online fractional algorithm maximizing the smoothed minimum `φ_ε` with a midpoint restart at
  `⌊m / 2⌋`.
- **Theorem 2.1 (`thm:ROM`, `main.tex:322-325`)**: `smoothGreedyWithRestart_expectedVal_ge` and
  `thm_random_order_algo`, proving expected value at least `(1 - ε) · optFrac - 16 (ln n) / ε`
  in the random-order input model.
- **Corollary 2.2 & Theorem 1.4 (`thm:main_ROM`, `main.tex:201-203, 327-329`)**:
  `thm_main_random_order`, achieving competitive ratio `(1 - ε)` for
  `optFrac ≥ 64 (ln n) / ε²`.
- **Theorem 2.6 (`thm:rounding`, `main.tex:416-433`)**: `randomizedRounding`, converting any
  `(1 - ε)`-competitive online fractional algorithm (deterministic or random-order) into a
  `(1 - 2 ε)`-competitive online integral algorithm for `optFrac ≥ 2 (ln n) / ε²`, together with
  the end-to-end `(1 - ε)`-competitive online integral algorithm in the random-order model.
- **Theorem A.1 (`thm:ad-algo`, `main.tex:639-645`)**: `uniformRandomAlg`, achieving additive
  regret `((1 - ε) / n) · optFrac - (ln n) / (2 ε)` and competitive ratio `(1 - ε) / n` for
  `optFrac ≥ 2 n (ln n) / ε²` in the adversarial arrival model.

## Main definitions

- `Papers.arxiv_2210_07333.smoothGreedyWithRestart`
- `Papers.arxiv_2210_07333.randomizedRounding`
- `Papers.arxiv_2210_07333.uniformRandomAlg`

## Main results

- `Papers.arxiv_2210_07333.thm_random_order_algo` (Theorem 2.1 / `thm:ROM`)
- `Papers.arxiv_2210_07333.thm_main_random_order` (Theorem 1.4 & Corollary 2.2 / `thm:main_ROM`)
- `Papers.arxiv_2210_07333.thm_rounding_fixed`,
  `Papers.arxiv_2210_07333.thm_rounding_randomOrder` (Theorem 2.6 / `thm:rounding`)
- `Papers.arxiv_2210_07333.thm_adversarial_alg` (Theorem A.1 / `thm:ad-algo`)
-/

public section

namespace Papers.arxiv_2210_07333

open Finset MeasureTheory ProbabilityTheory

/-! ### Algorithm 1: Smooth Greedy With Restart (`alg:smooth_greedy`) -/

/-- The probability simplex `Δⁿ = { x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 }`. -/
private def probSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  { x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1 }

private theorem nonempty_probSimplex {n : ℕ} [NeZero n] : (probSimplex n).Nonempty := by
  refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> norm_num
  · simp

private theorem isCompact_probSimplex (n : ℕ) : IsCompact (probSimplex n) := by
  have hsub : probSimplex n ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ j : Fin n, x j := Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed (probSimplex n) := by
    have heq : probSimplex n =
        (⋂ i : Fin n, { x : Fin n → ℝ | 0 ≤ x i }) ∩
        { x : Fin n → ℝ | ∑ i : Fin n, x i = 1 } := by
      ext x
      simp [probSimplex]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  exact hcomp.of_isClosed_subset hclosed hsub

/-- Existence of a simplex maximizer of `x ↦ φ_ε(u + v ⊙ x)`. -/
private theorem exists_smoothGreedyStep {n : ℕ} [NeZero n] (ε : ℝ) (u v : Fin n → ℝ) :
    ∃ x ∈ probSimplex n, ∀ y ∈ probSimplex n,
      smoothMin ε (fun i ↦ u i + v i * y i) ≤ smoothMin ε (fun i ↦ u i + v i * x i) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ smoothMin ε (fun i ↦ u i + v i * x i)) :=
    (continuous_smoothMin ε).comp (by fun_prop)
  obtain ⟨x, hx, hmax⟩ := (isCompact_probSimplex n).exists_isMaxOn nonempty_probSimplex
    hcont.continuousOn
  exact ⟨x, hx, fun y hy ↦ hmax hy⟩

/-- Single greedy step maximizing `φ_ε(u + v ⊙ x)` over `x ∈ Δⁿ` (`main.tex:307, 311`). -/
noncomputable def smoothGreedyStep {n : ℕ} [NeZero n] (ε : ℝ) (u v : Fin n → ℝ) : Fin n → ℝ :=
  Classical.choose (exists_smoothGreedyStep ε u v)

private theorem smoothGreedyStep_mem {n : ℕ} [NeZero n] (ε : ℝ) (u v : Fin n → ℝ) :
    smoothGreedyStep ε u v ∈ probSimplex n :=
  (Classical.choose_spec (exists_smoothGreedyStep ε u v)).1

theorem smoothGreedyStep_nonneg {n : ℕ} [NeZero n] (ε : ℝ) (u v : Fin n → ℝ) (i : Fin n) :
    0 ≤ smoothGreedyStep ε u v i :=
  (smoothGreedyStep_mem ε u v).1 i

theorem sum_smoothGreedyStep {n : ℕ} [NeZero n] (ε : ℝ) (u v : Fin n → ℝ) :
    ∑ i : Fin n, smoothGreedyStep ε u v i = 1 :=
  (smoothGreedyStep_mem ε u v).2

theorem smoothGreedyStep_le_one {n : ℕ} [NeZero n] (ε : ℝ) (u v : Fin n → ℝ) (i : Fin n) :
    smoothGreedyStep ε u v i ≤ 1 := by
  calc smoothGreedyStep ε u v i
      ≤ ∑ j : Fin n, smoothGreedyStep ε u v j :=
        Finset.single_le_sum (fun j _ ↦ smoothGreedyStep_nonneg ε u v j) (Finset.mem_univ i)
    _ = 1 := sum_smoothGreedyStep ε u v

/-- Optimality of `smoothGreedyStep` against every sub-simplex allocation `y` (`∑ y_i ≤ 1`)
whenever item valuations `v` are nonnegative and `ε > 0`. -/
theorem smoothGreedyStep_isMax {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (u v y : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i ≤ 1) :
    smoothMin ε (fun i ↦ u i + v i * y i) ≤
      smoothMin ε (fun i ↦ u i + v i * smoothGreedyStep ε u v i) := by
  -- Pad `y` to `y' ∈ probSimplex n` by placing residual mass `1 - ∑ y_i` on agent `0`.
  let r : ℝ := 1 - ∑ i : Fin n, y i
  let y' : Fin n → ℝ := fun i ↦ if i = 0 then y i + r else y i
  have hr : 0 ≤ r := sub_nonneg.mpr hy1
  have hy'_mem : y' ∈ probSimplex n := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp [y']
      split_ifs
      · linarith [hy0 i]
      · exact hy0 i
    · have hsum : ∑ i : Fin n, y' i = (∑ i : Fin n, y i) + r := by
        have hsplit : ∀ i : Fin n, y' i = y i + if i = 0 then r else 0 := by
          intro i
          dsimp [y']
          split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp
      rw [hsum]
      dsimp [r]
      ring
  have hmono : smoothMin ε (fun i ↦ u i + v i * y i) ≤ smoothMin ε (fun i ↦ u i + v i * y' i) := by
    refine smoothMin_mono hε fun i ↦ ?_
    have hyi : y i ≤ y' i := by
      dsimp [y']
      split_ifs <;> linarith
    have := mul_le_mul_of_nonneg_left hyi (hv i)
    linarith
  exact hmono.trans ((Classical.choose_spec (exists_smoothGreedyStep ε u v)).2 y' hy'_mem)

/-- Running accumulated value vector produced by un-restarted Smooth Greedy on the first `k`
arrivals `hist : Fin k → Fin n → ℝ`. -/
noncomputable def smoothGreedyAccum {n : ℕ} [NeZero n] (ε : ℝ) :
    (k : ℕ) → (Fin k → Fin n → ℝ) → (Fin n → ℝ)
  | 0, _ => 0
  | k + 1, hist =>
    let prev := smoothGreedyAccum ε k (fun s ↦ hist s.castSucc)
    let x := smoothGreedyStep ε prev (hist (Fin.last k))
    fun i ↦ prev i + hist (Fin.last k) i * x i

/-- Allocation chosen by un-restarted Smooth Greedy at step `k` given prefix `v₀, …, v_k`. -/
noncomputable def smoothGreedyAllocNoRestart {n : ℕ} [NeZero n] (ε : ℝ) (k : ℕ)
    (hist : Fin (k + 1) → Fin n → ℝ) : Fin n → ℝ :=
  smoothGreedyStep ε (smoothGreedyAccum ε k (fun s ↦ hist s.castSucc)) (hist (Fin.last k))

/-- **Algorithm 1 (`Smooth Greedy With Restart`, `alg:smooth_greedy`, `main.tex:300-315`)**:
causal online fractional algorithm maximizing `φ_ε` greedily on `[0, ⌊m/2⌋)` and restarting the
accumulator on `[⌊m/2⌋, m)`. -/
noncomputable def smoothGreedyWithRestart (m n : ℕ) [NeZero n] (ε : ℝ) : OnlineFracAlg m n where
  alloc t hist :=
    if ht : t.val < m / 2 then
      smoothGreedyAllocNoRestart ε t.val hist
    else
      smoothGreedyAllocNoRestart ε (t.val - m / 2)
        (fun s ↦ hist ⟨m / 2 + s.val, by omega⟩)
  alloc_nonneg t hist i := by
    split_ifs
    · exact smoothGreedyStep_nonneg ε _ _ i
    · exact smoothGreedyStep_nonneg ε _ _ i
  sum_alloc_le_one t hist := by
    split_ifs
    · exact (sum_smoothGreedyStep ε _ _).le
    · exact (sum_smoothGreedyStep ε _ _).le

/-! ### Analysis of an Un-Restarted Prefix Block of Length `L` -/

/-- Accumulated value vector after `k` steps of un-restarted Smooth Greedy on a stream `v`. -/
private noncomputable def prefixAccum {m n : ℕ} [NeZero n] (ε : ℝ) (v : Fin m → Fin n → ℝ)
    (k : ℕ) (hk : k ≤ m) : Fin n → ℝ :=
  smoothGreedyAccum ε k (fun s ↦ v ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩)

/-- Allocation chosen by un-restarted Smooth Greedy at step `t` on stream `v`. -/
private noncomputable def prefixAlloc {m n : ℕ} [NeZero n] (ε : ℝ) (v : Fin m → Fin n → ℝ)
    (t : Fin m) : Fin n → ℝ :=
  smoothGreedyStep ε (prefixAccum ε v t.val t.isLt.le) (v t)

private theorem prefixAccum_zero {m n : ℕ} [NeZero n] (ε : ℝ) (v : Fin m → Fin n → ℝ) :
    prefixAccum ε v 0 (Nat.zero_le m) = 0 :=
  rfl

private theorem prefixAccum_succ {m n : ℕ} [NeZero n] (ε : ℝ) (v : Fin m → Fin n → ℝ)
    (k : ℕ) (hk : k + 1 ≤ m) :
    prefixAccum ε v (k + 1) hk =
      prefixAccum ε v k (Nat.le_of_succ_le hk) +
        fun i ↦ v ⟨k, hk⟩ i * prefixAlloc ε v ⟨k, hk⟩ i := by
  funext i
  rfl

private theorem prefixAccum_eq_sum {m n : ℕ} [NeZero n] (ε : ℝ) (v : Fin m → Fin n → ℝ)
    (L : ℕ) (hL : L ≤ m) (i : Fin n) :
    prefixAccum ε v L hL i =
      ∑ t : Fin L, v ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i *
        prefixAlloc ε v ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i := by
  induction L with
  | zero => simp [prefixAccum, smoothGreedyAccum]
  | succ k ih =>
    rw [prefixAccum_succ, Pi.add_apply, ih (Nat.le_of_succ_le hL), Fin.sum_univ_castSucc]
    rfl

private theorem prefixAccum_eq_of_prefix_eq {m n : ℕ} [NeZero n] (ε : ℝ)
    {v v' : Fin m → Fin n → ℝ} (k : ℕ) (hk : k ≤ m)
    (h : ∀ s : Fin m, s.val < k → v s = v' s) :
    prefixAccum ε v k hk = prefixAccum ε v' k hk := by
  unfold prefixAccum
  congr 1
  funext s
  exact h ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩ s.isLt

/-- Deterministic telescoping bound for a block of `L` un-restarted Smooth Greedy steps
(Inequality `lem:olo_ineq`, `main.tex:367`). -/
private theorem prefix_telescope_bound {m n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (inst : SantaClausInstance m n) (L : ℕ) (hL : L ≤ m) :
    Real.exp (-ε) * ∑ t : Fin L,
        ∑ i : Fin n,
          smoothMinGrad ε
              (prefixAccum ε inst.val t.val (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hL))) i *
            (inst.val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i *
              prefixAlloc ε inst.val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i) ≤
      smoothMin ε (prefixAccum ε inst.val L hL) + Real.log n / ε := by
  induction L with
  | zero =>
    rw [prefixAccum_zero, smoothMin_zero]
    simp
  | succ k ih =>
    have hk : k ≤ m := Nat.le_of_succ_le hL
    have hVmem : ∀ i : Fin n,
        inst.val ⟨k, hL⟩ i * prefixAlloc ε inst.val ⟨k, hL⟩ i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      refine ⟨mul_nonneg (inst.val_nonneg ⟨k, hL⟩ i) (smoothGreedyStep_nonneg ε _ _ i), ?_⟩
      calc inst.val ⟨k, hL⟩ i * prefixAlloc ε inst.val ⟨k, hL⟩ i
          ≤ 1 * 1 := mul_le_mul (inst.val_le_one ⟨k, hL⟩ i) (smoothGreedyStep_le_one ε _ _ i)
            (smoothGreedyStep_nonneg ε _ _ i) zero_le_one
        _ = 1 := one_mul 1
    have hinc := (smoothMin_increment_bounds hε (prefixAccum ε inst.val k hk)
      (fun i ↦ inst.val ⟨k, hL⟩ i * prefixAlloc ε inst.val ⟨k, hL⟩ i) hVmem).1
    rw [← prefixAccum_succ ε inst.val k hL] at hinc
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev := ih hk
    linarith

/-- Expected gradient-inner-product lower bound for a block of `L` un-restarted Smooth Greedy steps
under uniform random arrival order (`main.tex:387-406`). -/
private theorem prefix_expected_grad_inner_ge {m n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (inst : SantaClausInstance m n) (L : ℕ) (hL : L ≤ m) (hLhalf : 2 * L ≤ m + 1) :
    Real.exp (-3 * ε) * ((L : ℝ) / (m : ℝ)) * optFrac inst -
        Real.exp (-2 * ε) * (Real.log n / ε) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin m), ∑ t : Fin L,
          ∑ i : Fin n,
            smoothMinGrad ε (prefixAccum ε (inst.permute π).val t.val
              (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hL))) i *
              ((inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i *
                prefixAlloc ε (inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i) := by
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · have hlog : 0 ≤ Real.log n := Real.log_nonneg (by
      have : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
      exact_mod_cast this)
    have hterm : 0 ≤ Real.exp (-(2 * ε)) * (Real.log n / ε) := by positivity
    simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, Finset.univ_eq_empty, Finset.sum_empty,
      Finset.sum_const_zero]
    have hneg : -2 * ε = -(2 * ε) := by ring
    rw [hneg]
    linarith
  have hmpos : 0 < m := lt_of_lt_of_le hLpos hL
  obtain ⟨xbar, hxbar, hopt_eq⟩ := exists_optFrac_attained inst
  let y : Fin m → Fin n → ℝ := fun j i ↦ inst.val j i * xbar j i
  have hy_mem : ∀ j i, y j i ∈ Set.Icc (0 : ℝ) 1 := by
    intro j i
    refine ⟨mul_nonneg (inst.val_nonneg j i) (hxbar.nonneg j i), ?_⟩
    calc inst.val j i * xbar j i ≤ 1 * 1 :=
          mul_le_mul (inst.val_le_one j i) (hxbar.le_one j i) (hxbar.nonneg j i) zero_le_one
      _ = 1 := one_mul 1
  have hmean_ge : optFrac inst / (m : ℝ) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, y j i) := by
    refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
    have hagent : optFrac inst ≤ ∑ j : Fin m, y j i := by
      rw [← hopt_eq, ← agentValue_eq_sum]
      exact minAgentValue_le inst xbar i
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hagent (inv_nonneg.mpr (Nat.cast_nonneg m))
  -- Step-by-step lower bound for each `t : Fin L`.
  have hstep : ∀ t : Fin L,
      Real.exp (-3 * ε) * (optFrac inst / (m : ℝ)) -
        Real.exp (-2 * ε) * (Real.log n / (ε * ((m - t.val : ℕ) : ℝ))) ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin m),
          ∑ i : Fin n,
            smoothMinGrad ε (prefixAccum ε (inst.permute π).val t.val
              (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hL))) i *
              ((inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i *
                prefixAlloc ε (inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i) := by
    intro t
    let k : Fin m := ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩
    let Z : Equiv.Perm (Fin m) → Fin n → ℝ := fun π ↦
      smoothMinGrad ε (prefixAccum ε (inst.permute π).val k.val k.isLt.le)
    have hZ_nonneg : ∀ π i, 0 ≤ Z π i := fun π i ↦ smoothMinGrad_nonneg ε _ i
    have hZ_sum : ∀ π, ∑ i : Fin n, Z π i = 1 := fun π ↦ sum_smoothMinGrad ε _
    have hZ_dep : ∀ π σ : Equiv.Perm (Fin m),
        (∀ s : Fin m, s.val < k.val → π s = σ s) → Z π = Z σ := by
      intro π σ hagree
      dsimp [Z]
      congr 1
      refine prefixAccum_eq_of_prefix_eq ε k.val k.isLt.le fun s hs ↦ ?_
      funext i
      rw [SantaClausInstance.permute_val, SantaClausInstance.permute_val, hagree s hs]
    -- Pointwise greedy comparison via Lemma 2.4 (`lem:grad_bound`, `main.tex:388-390`).
    have hgreedy : ∀ π : Equiv.Perm (Fin m),
        Real.exp (-2 * ε) * (∑ i : Fin n, y (π k) i * Z π i) ≤
          ∑ i : Fin n, Z π i *
            ((inst.permute π).val k i * prefixAlloc ε (inst.permute π).val k i) := by
      intro π
      let u := prefixAccum ε (inst.permute π).val k.val k.isLt.le
      let v : Fin n → ℝ := fun i ↦ (inst.permute π).val k i * prefixAlloc ε (inst.permute π).val k i
      let v' : Fin n → ℝ := fun i ↦ y (π k) i
      have hv_mem : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1 := by
        intro i
        refine ⟨mul_nonneg ((inst.permute π).val_nonneg k i) (smoothGreedyStep_nonneg ε _ _ i), ?_⟩
        calc v i ≤ 1 * 1 := mul_le_mul ((inst.permute π).val_le_one k i)
              (smoothGreedyStep_le_one ε _ _ i) (smoothGreedyStep_nonneg ε _ _ i) zero_le_one
          _ = 1 := one_mul 1
      have hv'_mem : ∀ i, v' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hy_mem (π k) i
      have hmax : smoothMin ε (u + v') ≤ smoothMin ε (u + v) := by
        have hstepMax := smoothGreedyStep_isMax hε u ((inst.permute π).val k) (xbar (π k))
          (fun i ↦ (inst.permute π).val_nonneg k i) (fun i ↦ hxbar.nonneg (π k) i)
          (hxbar.sum_le_one (π k))
        have huv' : u + v' = fun i ↦ u i + (inst.permute π).val k i * xbar (π k) i := by
          funext i
          simp [v', y, SantaClausInstance.permute_val]
        have huv : u + v = fun i ↦
            u i + (inst.permute π).val k i * smoothGreedyStep ε u ((inst.permute π).val k) i := rfl
        rw [huv', huv]
        exact hstepMax
      have hgb := grad_inner_ge_of_smoothMin_ge hε u v v' hv_mem hv'_mem hmax
      convert hgb using 2
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hhoeff := withoutReplacement_inner_ge y hy_mem k Z hZ_nonneg hZ_sum hZ_dep hε
    have hcomb1 : Real.exp (-2 * ε) *
        (Real.exp (-ε) * (optFrac inst / (m : ℝ)) -
          Real.log n / (ε * ((m - k.val : ℕ) : ℝ))) ≤
        Real.exp (-2 * ε) *
          ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π k) i * Z π i) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h1 : Real.exp (-ε) * (optFrac inst / (m : ℝ)) ≤
          Real.exp (-ε) * Finset.univ.inf' Finset.univ_nonempty
            (fun i : Fin n ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, y j i) :=
        mul_le_mul_of_nonneg_left hmean_ge (Real.exp_pos _).le
      linarith
    have hcomb2 : Real.exp (-2 * ε) *
        ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin m), ∑ i : Fin n, y (π k) i * Z π i) ≤
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin m),
            ∑ i : Fin n, Z π i *
              ((inst.permute π).val k i * prefixAlloc ε (inst.permute π).val k i) := by
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      exact Finset.sum_le_sum fun π _ ↦ hgreedy π
    have hlhs_eq : Real.exp (-2 * ε) *
        (Real.exp (-ε) * (optFrac inst / (m : ℝ)) -
          Real.log n / (ε * ((m - k.val : ℕ) : ℝ))) =
        Real.exp (-3 * ε) * (optFrac inst / (m : ℝ)) -
          Real.exp (-2 * ε) * (Real.log n / (ε * ((m - t.val : ℕ) : ℝ))) := by
      rw [mul_sub, ← mul_assoc, ← Real.exp_add]
      congr 2
      congr 1
      ring
    rw [← hlhs_eq]
    exact hcomb1.trans hcomb2
  -- Sum `hstep` over `t : Fin L` and bound the harmonic sum `∑_{t < L} 1 / (m - t) ≤ 1`.
  have hharm : ∑ t : Fin L, (((m - t.val : ℕ) : ℝ))⁻¹ ≤ 1 := by
    have hterm : ∀ t : Fin L, (((m - t.val : ℕ) : ℝ))⁻¹ ≤ ((L : ℝ))⁻¹ := by
      intro t
      have hge : L ≤ m - t.val := by omega
      have hgeR : (L : ℝ) ≤ ((m - t.val : ℕ) : ℝ) := by exact_mod_cast hge
      exact inv_anti₀ (by positivity) hgeR
    calc ∑ t : Fin L, (((m - t.val : ℕ) : ℝ))⁻¹
        ≤ ∑ _t : Fin L, ((L : ℝ))⁻¹ := Finset.sum_le_sum fun t _ ↦ hterm t
      _ = (L : ℝ) * ((L : ℝ))⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin L))) ↦ hstep t
  have hrhs : ∑ t : Fin L,
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin m),
            ∑ i : Fin n,
              smoothMinGrad ε (prefixAccum ε (inst.permute π).val t.val
                (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hL))) i *
                ((inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i *
                  prefixAlloc ε (inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin m), ∑ t : Fin L,
          ∑ i : Fin n,
            smoothMinGrad ε (prefixAccum ε (inst.permute π).val t.val
              (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hL))) i *
              ((inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i *
                prefixAlloc ε (inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hL⟩ i) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hrhs] at hsum
  have hlhs_ge : Real.exp (-3 * ε) * ((L : ℝ) / (m : ℝ)) * optFrac inst -
      Real.exp (-2 * ε) * (Real.log n / ε) ≤
      ∑ t : Fin L, (Real.exp (-3 * ε) * (optFrac inst / (m : ℝ)) -
        Real.exp (-2 * ε) * (Real.log n / (ε * ((m - t.val : ℕ) : ℝ)))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfirst : (L : ℝ) * (Real.exp (-3 * ε) * (optFrac inst / (m : ℝ))) =
        Real.exp (-3 * ε) * ((L : ℝ) / (m : ℝ)) * optFrac inst := by ring
    have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by
      have : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
      exact_mod_cast this)
    have hsecond : ∑ t : Fin L,
          Real.exp (-2 * ε) * (Real.log n / (ε * ((m - t.val : ℕ) : ℝ))) ≤
        Real.exp (-2 * ε) * (Real.log n / ε) := by
      have hfac : ∑ t : Fin L,
            Real.exp (-2 * ε) * (Real.log n / (ε * ((m - t.val : ℕ) : ℝ))) =
          (Real.exp (-2 * ε) * (Real.log n / ε)) * ∑ t : Fin L, (((m - t.val : ℕ) : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [div_mul_eq_div_div, div_eq_mul_inv]
        ring
      rw [hfac]
      calc (Real.exp (-2 * ε) * (Real.log n / ε)) * ∑ t : Fin L, (((m - t.val : ℕ) : ℝ))⁻¹
          ≤ (Real.exp (-2 * ε) * (Real.log n / ε)) * 1 :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
        _ = Real.exp (-2 * ε) * (Real.log n / ε) := mul_one _
    linarith
  exact hlhs_ge.trans hsum

/-! ### Theorem 2.1 (`thm:ROM`), Corollary 2.2, and Theorem 1.4 (`thm:main_ROM`) -/

/-- Cyclic shift permutation `rot h` on `Fin m` placing indices `h, …, m-1` in positions
`0, …, m - h - 1`. -/
private def cyclicShift (m h : ℕ) : Equiv.Perm (Fin m) where
  toFun t := ⟨(t.val + h) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro hm0; subst hm0; exact Fin.elim0 t))⟩
  invFun t := ⟨(t.val + (m - h % m)) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro hm0; subst hm0; exact Fin.elim0 t))⟩
  left_inv t := by
    ext
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) t.isLt
    have hmod : h % m ≤ m := (Nat.mod_lt h hm).le
    have h1 : (t.val + h) % m + (m - h % m) ≡ t.val + h + (m - h % m) [MOD m] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq (t.val + h) m)
    have h2 : t.val + h + (m - h % m) = t.val + (h / m + 1) * m := by
      have hdiv := Nat.div_add_mod h m
      have hmul : (h / m + 1) * m = m * (h / m) + m := by ring
      omega
    calc ((t.val + h) % m + (m - h % m)) % m
        = (t.val + h + (m - h % m)) % m := h1
      _ = (t.val + (h / m + 1) * m) % m := by rw [h2]
      _ = t.val % m := Nat.add_mul_mod_self_right _ _ _
      _ = t.val := Nat.mod_eq_of_lt t.isLt
  right_inv t := by
    ext
    have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) t.isLt
    have hmod : h % m ≤ m := (Nat.mod_lt h hm).le
    have h1 : (t.val + (m - h % m)) % m + h ≡ t.val + (m - h % m) + h [MOD m] :=
      Nat.ModEq.add_right _ (Nat.mod_modEq _ m)
    have h2 : t.val + (m - h % m) + h = t.val + (h / m + 1) * m := by
      have hdiv := Nat.div_add_mod h m
      have hmul : (h / m + 1) * m = m * (h / m) + m := by ring
      omega
    calc ((t.val + (m - h % m)) % m + h) % m
        = (t.val + (m - h % m) + h) % m := h1
      _ = (t.val + (h / m + 1) * m) % m := by rw [h2]
      _ = t.val % m := Nat.add_mul_mod_self_right _ _ _
      _ = t.val := Nat.mod_eq_of_lt t.isLt

/-- Decomposition of `agentValue` under `smoothGreedyWithRestart` into the first half
`[0, ⌊m/2⌋)` and the restarted second half `[⌊m/2⌋, m)` (as a shifted prefix). -/
private theorem smoothGreedyWithRestart_agentValue_eq {m n : ℕ} [NeZero n] (ε : ℝ)
    (inst : SantaClausInstance m n) (i : Fin n) :
    agentValue inst ((smoothGreedyWithRestart m n ε).run inst.val) i =
      prefixAccum ε inst.val (m / 2) (Nat.div_le_self m 2) i +
      prefixAccum ε (inst.permute (cyclicShift m (m / 2))).val
        (m - m / 2) (Nat.sub_le m (m / 2)) i := by
  set h := m / 2
  have hh : h ≤ m := Nat.div_le_self m 2
  have hshift_val : ∀ s : Fin (m - h),
      (inst.permute (cyclicShift m h)).val ⟨s.val, by omega⟩ =
        inst.val ⟨h + s.val, by omega⟩ := by
    intro s
    funext j
    rw [SantaClausInstance.permute_val]
    congr 1
    ext
    dsimp [cyclicShift]
    have hlt : s.val + h < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  -- First half: `t.val < h` agrees with `prefixAlloc ε inst.val t`.
  have hfirst : ∀ t : Fin h,
      (smoothGreedyWithRestart m n ε).run inst.val ⟨t.val, by omega⟩ =
        prefixAlloc ε inst.val ⟨t.val, by omega⟩ := by
    intro t
    have hlt : t.val < h := t.isLt
    rw [OnlineFracAlg.run_eq]
    unfold smoothGreedyWithRestart
    dsimp only
    split_ifs with ht
    · unfold smoothGreedyAllocNoRestart prefixAlloc prefixAccum
      congr 1
      · congr 1
        funext s
        rw [streamPrefix_apply]
        rfl
      · rw [streamPrefix_apply]
        rfl
    · omega
  -- Second half: `t = h + s` agrees with `prefixAlloc ε (inst.permute (cyclicShift m h)).val s`.
  have hsecond : ∀ s : Fin (m - h),
      (smoothGreedyWithRestart m n ε).run inst.val ⟨h + s.val, by omega⟩ =
        prefixAlloc ε (inst.permute (cyclicShift m h)).val ⟨s.val, by omega⟩ := by
    intro s
    rw [OnlineFracAlg.run_eq]
    unfold smoothGreedyWithRestart
    dsimp only
    split_ifs with ht
    · omega
    · have hsub : h + s.val - m / 2 = s.val := by omega
      unfold smoothGreedyAllocNoRestart prefixAlloc prefixAccum
      have haccum_congr : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
          (f₁ : Fin k₁ → Fin n → ℝ) (f₂ : Fin k₂ → Fin n → ℝ),
          (∀ (r : Fin k₁), f₁ r = f₂ ⟨r.val, hk ▸ r.isLt⟩) →
          smoothGreedyAccum ε k₁ f₁ = smoothGreedyAccum ε k₂ f₂ := by
        rintro k₁ _ rfl f₁ f₂ hf
        congr 1
        funext r
        exact hf r
      congr 1
      · refine haccum_congr hsub _ _ fun r ↦ ?_
        dsimp only
        rw [streamPrefix_apply]
        have hrlt : r.val < m - h := by omega
        exact (hshift_val ⟨r.val, hrlt⟩).symm
      · dsimp only
        rw [streamPrefix_apply]
        have hlast : m / 2 + (Fin.last (h + s.val - m / 2)).val = h + s.val := by
          simp only [Fin.val_last]
          omega
        have hidx : (⟨m / 2 + (Fin.last (h + s.val - m / 2)).val, by
            simp only [Fin.val_last]; omega⟩ : Fin m) = ⟨h + s.val, by omega⟩ :=
          Fin.ext hlast
        rw [hidx]
        exact (hshift_val s).symm
  -- Split `∑ t : Fin m` into `Fin h` and `Fin (m - h)`.
  rw [agentValue_eq_sum, prefixAccum_eq_sum, prefixAccum_eq_sum]
  let e : Fin h ⊕ Fin (m - h) ≃ Fin m :=
    (finSumFinEquiv (m := h) (n := m - h)).trans (finCongr (Nat.add_sub_of_le hh))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    have he : e (Sum.inl t) = ⟨t.val, by omega⟩ := by
      ext; simp [e]
    rw [he, hfirst t]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    have he : e (Sum.inr s) = ⟨h + s.val, by omega⟩ := by
      ext; simp [e]
    rw [he, hsecond s, hshift_val s]

/-- **Theorem 2.1, explicit-parameter form** (`thm:ROM`, `main.tex:408`): running Algorithm 1
(`smoothGreedyWithRestart`) with parameter `ε > 0` in the random-order input model guarantees
expected max-min value at least `e^{-4ε} · optFrac - 4 (ln n) / ε`. -/
theorem smoothGreedyWithRestart_expectedVal_ge {m n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (inst : SantaClausInstance m n) :
    Real.exp (-4 * ε) * optFrac inst - 4 * Real.log n / ε ≤
      (smoothGreedyWithRestart m n ε).expectedValRandomOrder inst := by
  set h := m / 2
  have hh : h ≤ m := Nat.div_le_self m 2
  have hmh : m - h ≤ m := Nat.sub_le m h
  -- Pointwise lower bound for every permutation `π` via Lemma 2.3(a),(c) and telescoping.
  have hpt : ∀ π : Equiv.Perm (Fin m),
      Real.exp (-ε) * (
        ∑ t : Fin h, ∑ i : Fin n,
          smoothMinGrad ε (prefixAccum ε (inst.permute π).val t.val
            (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hh))) i *
            ((inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hh⟩ i *
              prefixAlloc ε (inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hh⟩ i) +
        ∑ t : Fin (m - h), ∑ i : Fin n,
          smoothMinGrad ε (prefixAccum ε ((inst.permute π).permute (cyclicShift m h)).val t.val
            (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hmh))) i *
            (((inst.permute π).permute (cyclicShift m h)).val
              ⟨t.val, Nat.lt_of_lt_of_le t.isLt hmh⟩ i *
              prefixAlloc ε ((inst.permute π).permute (cyclicShift m h)).val
                ⟨t.val, Nat.lt_of_lt_of_le t.isLt hmh⟩ i)) -
        2 * Real.log n / ε ≤
      (smoothGreedyWithRestart m n ε).valOn (inst.permute π) := by
    intro π
    have ht1 := prefix_telescope_bound hε (inst.permute π) h hh
    have ht2 := prefix_telescope_bound hε ((inst.permute π).permute (cyclicShift m h)) (m - h) hmh
    have hsup := smoothMin_add_ge hε
      (prefixAccum ε (inst.permute π).val h hh)
      (prefixAccum ε ((inst.permute π).permute (cyclicShift m h)).val (m - h) hmh)
    have hsum_vec :
        prefixAccum ε (inst.permute π).val h hh +
          prefixAccum ε ((inst.permute π).permute (cyclicShift m h)).val (m - h) hmh =
        agentValue (inst.permute π) ((smoothGreedyWithRestart m n ε).run (inst.permute π).val) := by
      funext i
      exact (smoothGreedyWithRestart_agentValue_eq ε (inst.permute π) i).symm
    have hmin_ge := (smoothMin_bounds hε
      (agentValue (inst.permute π) ((smoothGreedyWithRestart m n ε).run (inst.permute π).val))).2
    rw [hsum_vec] at hsup
    rw [OnlineFracAlg.valOn_eq, minAgentValue_eq_inf', mul_add]
    have h2l : 2 * Real.log n / ε = Real.log n / ε + Real.log n / ε := by ring
    linarith
  -- Average `hpt` over all permutations `π : Equiv.Perm (Fin m)`.
  set N := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin m))
  have havg :
      Real.exp (-ε) * (
        N⁻¹ * ∑ π : Equiv.Perm (Fin m), ∑ t : Fin h, ∑ i : Fin n,
          smoothMinGrad ε (prefixAccum ε (inst.permute π).val t.val
            (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hh))) i *
            ((inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hh⟩ i *
              prefixAlloc ε (inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hh⟩ i) +
        N⁻¹ * ∑ π : Equiv.Perm (Fin m), ∑ t : Fin (m - h), ∑ i : Fin n,
          smoothMinGrad ε (prefixAccum ε (inst.permute π).val t.val
            (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hmh))) i *
            ((inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hmh⟩ i *
              prefixAlloc ε (inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hmh⟩ i)) -
        2 * Real.log n / ε ≤
      (smoothGreedyWithRestart m n ε).expectedValRandomOrder inst := by
    rw [OnlineFracAlg.expectedValRandomOrder_eq]
    have hsum := Finset.sum_le_sum fun π (_ : π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m)))) ↦
      hpt π
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
    refine le_trans ?_ hmul
    -- Reindex the second sum via `π ↦ π * cyclicShift m h`.
    have hreindex :
        ∑ π : Equiv.Perm (Fin m), ∑ t : Fin (m - h), ∑ i : Fin n,
          smoothMinGrad ε (prefixAccum ε ((inst.permute π).permute (cyclicShift m h)).val t.val
            (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hmh))) i *
            (((inst.permute π).permute (cyclicShift m h)).val
              ⟨t.val, Nat.lt_of_lt_of_le t.isLt hmh⟩ i *
              prefixAlloc ε ((inst.permute π).permute (cyclicShift m h)).val
                ⟨t.val, Nat.lt_of_lt_of_le t.isLt hmh⟩ i) =
        ∑ π : Equiv.Perm (Fin m), ∑ t : Fin (m - h), ∑ i : Fin n,
          smoothMinGrad ε (prefixAccum ε (inst.permute π).val t.val
            (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hmh))) i *
            ((inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hmh⟩ i *
              prefixAlloc ε (inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hmh⟩ i) := by
      simp_rw [SantaClausInstance.permute_mul]
      exact Equiv.sum_comp (Equiv.mulRight (cyclicShift m h)) (fun π ↦
        ∑ t : Fin (m - h), ∑ i : Fin n,
          smoothMinGrad ε (prefixAccum ε (inst.permute π).val t.val
            (Nat.le_of_lt (Nat.lt_of_lt_of_le t.isLt hmh))) i *
            ((inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hmh⟩ i *
              prefixAlloc ε (inst.permute π).val ⟨t.val, Nat.lt_of_lt_of_le t.isLt hmh⟩ i))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hreindex,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
    have hcancel : N⁻¹ * (N * (2 * Real.log n / ε)) = 2 * Real.log n / ε := by
      field_simp [hNpos.ne']
    rw [hcancel]
    ring_nf
    exact le_rfl
  -- Apply `prefix_expected_grad_inner_ge` to both halves `L = h` and `L = m - h`.
  have hb1 := prefix_expected_grad_inner_ge hε inst h hh (by omega)
  have hb2 := prefix_expected_grad_inner_ge hε inst (m - h) hmh (by omega)
  have hsum_frac : ((h : ℝ) / (m : ℝ) + ((m - h : ℕ) : ℝ) / (m : ℝ)) * optFrac inst =
      optFrac inst := by
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hopt0 : optFrac inst = 0 := by
        apply le_antisymm
        · exact optFrac_le inst fun x hx ↦ by simpa using minAgentValue_le_card inst hx
        · exact optFrac_nonneg inst
      simp [hopt0]
    · have hadd : (h : ℝ) + ((m - h : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le hh
      rw [← add_div, hadd, div_self (by positivity), one_mul]
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by
    have : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
    exact_mod_cast this)
  have hexp3_le : Real.exp (-3 * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcomb : Real.exp (-4 * ε) * optFrac inst - 4 * Real.log n / ε ≤
      Real.exp (-ε) * (
        (Real.exp (-3 * ε) * ((h : ℝ) / (m : ℝ)) * optFrac inst -
          Real.exp (-2 * ε) * (Real.log n / ε)) +
        (Real.exp (-3 * ε) * (((m - h : ℕ) : ℝ) / (m : ℝ)) * optFrac inst -
          Real.exp (-2 * ε) * (Real.log n / ε))) -
        2 * Real.log n / ε := by
    have h1 : Real.exp (-ε) * (
        (Real.exp (-3 * ε) * ((h : ℝ) / (m : ℝ)) * optFrac inst -
          Real.exp (-2 * ε) * (Real.log n / ε)) +
        (Real.exp (-3 * ε) * (((m - h : ℕ) : ℝ) / (m : ℝ)) * optFrac inst -
          Real.exp (-2 * ε) * (Real.log n / ε))) =
        Real.exp (-4 * ε) * optFrac inst -
          2 * Real.exp (-3 * ε) * (Real.log n / ε) := by
      have hexp4 : Real.exp (-ε) * Real.exp (-3 * ε) = Real.exp (-4 * ε) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp3 : Real.exp (-ε) * Real.exp (-2 * ε) = Real.exp (-3 * ε) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ = (Real.exp (-ε) * Real.exp (-3 * ε)) *
              (((h : ℝ) / (m : ℝ) + ((m - h : ℕ) : ℝ) / (m : ℝ)) * optFrac inst) -
              2 * (Real.exp (-ε) * Real.exp (-2 * ε)) * (Real.log n / ε) := by ring
        _ = Real.exp (-4 * ε) * optFrac inst -
              2 * Real.exp (-3 * ε) * (Real.log n / ε) := by rw [hexp4, hexp3, hsum_frac]
    rw [h1]
    have hdiv : 0 ≤ Real.log n / ε := div_nonneg hlog_nonneg hε.le
    have h2div : 2 * Real.log n / ε = 2 * (Real.log n / ε) := by ring
    have h4div : 4 * Real.log n / ε = 4 * (Real.log n / ε) := by ring
    nlinarith [hexp3_le, hdiv, h2div, h4div]
  have hmon := mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (Real.exp_pos (-ε)).le
  linarith [hcomb, hmon, havg]

/-- **Theorem 2.1 (`thm:ROM`, `main.tex:322-325`)**: for any `ε > 0`, Algorithm 1
(`smoothGreedyWithRestart` with parameter `ε / 4`) guarantees in the random-order input model
that the expected max-min objective is at least `(1 - ε) · optFrac - 16 (ln n) / ε`. -/
theorem thm_random_order_algo {m n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (inst : SantaClausInstance m n) :
    (1 - ε) * optFrac inst - 16 * Real.log n / ε ≤
      (smoothGreedyWithRestart m n (ε / 4)).expectedValRandomOrder inst := by
  have h := smoothGreedyWithRestart_expectedVal_ge (by positivity : 0 < ε / 4) inst
  have h1 : Real.exp (-4 * (ε / 4)) = Real.exp (-ε) := by congr 1; ring
  have h2 : 4 * Real.log n / (ε / 4) = 16 * Real.log n / ε := by ring
  have hexp : 1 - ε ≤ Real.exp (-ε) := by
    have := Real.add_one_le_exp (-ε)
    linarith
  have hopt : 0 ≤ optFrac inst := optFrac_nonneg inst
  rw [h1, h2] at h
  nlinarith

/-- **Corollary 2.2 & Theorem 1.4 (`thm:main_ROM`, `main.tex:201-203, 327-329`)**: for any
`ε > 0`, Algorithm 1 (`smoothGreedyWithRestart` with parameter `ε / 8`) achieves competitive ratio
`(1 - ε)` in the random-order input model whenever `optFrac ≥ 64 (ln n) / ε²`. -/
theorem thm_main_random_order {m n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (inst : SantaClausInstance m n) (hopt : 64 * Real.log n / ε ^ 2 ≤ optFrac inst) :
    (1 - ε) * optFrac inst ≤
      (smoothGreedyWithRestart m n (ε / 8)).expectedValRandomOrder inst := by
  have h := thm_random_order_algo (by positivity : 0 < ε / 2) inst
  have hparam : ε / 2 / 4 = ε / 8 := by ring
  have hreg : 16 * Real.log n / (ε / 2) = 32 * Real.log n / ε := by ring
  rw [hparam, hreg] at h
  have hbound : 32 * Real.log n / ε ≤ (ε / 2) * optFrac inst := by
    have hmul := mul_le_mul_of_nonneg_left hopt (by positivity : 0 ≤ ε / 2)
    have heq : (ε / 2) * (64 * Real.log n / ε ^ 2) = 32 * Real.log n / ε := by
      field_simp [hε.ne']
      ring
    linarith
  linarith

/-! ### Shared MGF Lower-Tail Lemma for Independent Online Integral Allocations -/

/-- For any product distribution `pi p` on `Fin m → Option (Fin n)`, Santa Claus instance `inst`,
and parameter `λ > 0`, the expected max-min value satisfies
`𝔼[min_i Z_i] ≥ (1 - λ / 2) · (min_i 𝔼[Z_i]) - (ln n) / λ`. -/
theorem expected_min_pi_ge {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    (p : Fin m → PMF (Option (Fin n))) {lam : ℝ} (hlam : 0 < lam) :
    (1 - lam / 2) *
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin n ↦ ∑ t : Fin m, (p t (some i)).toReal * inst.val t i) -
        Real.log n / lam ≤
      ∑ a : Fin m → Option (Fin n),
        (Cslib.Probability.PMF.pi p a).toReal * minAgentValue inst (intAllocToFrac a) := by
  set P := Cslib.Probability.PMF.pi p
  let μvec : Fin n → ℝ := fun i ↦ ∑ t : Fin m, (p t (some i)).toReal * inst.val t i
  set μ : ℝ := Finset.univ.inf' Finset.univ_nonempty μvec
  have hμ_nonneg : 0 ≤ μ := by
    refine (Finset.le_inf'_iff Finset.univ_nonempty μvec).mpr fun i _ ↦ ?_
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg ENNReal.toReal_nonneg (inst.val_nonneg t i)
  -- Per-agent MGF bound using `Cslib.Probability.PMF.mgf_pi_sum_le`.
  have hagent_mgf : ∀ i : Fin n,
      ∑ a : Fin m → Option (Fin n),
        (P a).toReal * Real.exp (lam * (μ - agentValue inst (intAllocToFrac a) i)) ≤
      Real.exp (lam ^ 2 / 2 * μ) := by
    intro i
    let score : Fin m → Option (Fin n) → ℝ := fun t o ↦ if o = some i then inst.val t i else 0
    have hscore : ∀ t o, o ∈ (p t).support → score t o ∈ Set.Icc (0 : ℝ) 1 := by
      intro t o _
      dsimp [score]
      split_ifs
      · exact inst.val_mem t i
      · exact ⟨le_rfl, zero_le_one⟩
    have hmean_eq : ∑ t : Fin m, ∑ o : Option (Fin n), (p t o).toReal * score t o = μvec i := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [score]
      simp
    have hsum_eq : ∀ a : Fin m → Option (Fin n),
        ∑ t : Fin m, score t (a t) = agentValue inst (intAllocToFrac a) i := by
      intro a
      rw [agentValue_intAllocToFrac]
    -- Equip `Option (Fin n)` with the discrete measurable space to apply `mgf_pi_sum_le`.
    let : MeasurableSpace (Option (Fin n)) := ⊤
    have hmgf := Cslib.Probability.PMF.mgf_pi_sum_le p score hscore (-lam)
    rw [hmean_eq] at hmgf
    have hmgf_sum : mgf (fun a ↦ ∑ t : Fin m, score t (a t)) P.toMeasure (-lam) =
        ∑ a : Fin m → Option (Fin n),
          (P a).toReal * Real.exp ((-lam) * agentValue inst (intAllocToFrac a) i) := by
      unfold mgf
      rw [PMF.integral_eq_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp only
      rw [smul_eq_mul, hsum_eq a]
    rw [hmgf_sum] at hmgf
    have hμle : μ ≤ μvec i := Finset.inf'_le μvec (Finset.mem_univ i)
    have hexp_neg : Real.exp (-lam) - 1 ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hquad : Real.exp (-lam) - 1 ≤ -lam + lam ^ 2 / 2 := by
      linarith [Real.exp_neg_le_one_sub_add_sq_div_two hlam.le]
    have hbound_exp : Real.exp (lam * μ) * Real.exp (μvec i * (Real.exp (-lam) - 1)) ≤
        Real.exp (lam ^ 2 / 2 * μ) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : μvec i * (Real.exp (-lam) - 1) ≤ μ * (Real.exp (-lam) - 1) :=
        mul_le_mul_of_nonpos_right hμle hexp_neg
      have h2 : μ * (Real.exp (-lam) - 1) ≤ μ * (-lam + lam ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hquad hμ_nonneg
      linarith
    have hmul := mul_le_mul_of_nonneg_left hmgf (Real.exp_pos (lam * μ)).le
    have hlhs : Real.exp (lam * μ) *
        ∑ a : Fin m → Option (Fin n),
          (P a).toReal * Real.exp ((-lam) * agentValue inst (intAllocToFrac a) i) =
        ∑ a : Fin m → Option (Fin n),
          (P a).toReal * Real.exp (lam * (μ - agentValue inst (intAllocToFrac a) i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hlhs] at hmul
    exact hmul.trans hbound_exp
  -- Union bound over agents via `exp (lam * (μ - min_i Z_i)) ≤ ∑_i exp (lam * (μ - Z_i))`.
  have hmax_exp :
      ∑ a : Fin m → Option (Fin n),
        (P a).toReal * Real.exp (lam * (μ - minAgentValue inst (intAllocToFrac a))) ≤
      (n : ℝ) * Real.exp (lam ^ 2 / 2 * μ) := by
    calc ∑ a : Fin m → Option (Fin n),
          (P a).toReal * Real.exp (lam * (μ - minAgentValue inst (intAllocToFrac a)))
        ≤ ∑ a : Fin m → Option (Fin n),
          (P a).toReal *
            ∑ i : Fin n, Real.exp (lam * (μ - agentValue inst (intAllocToFrac a) i)) := by
          refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          obtain ⟨i₀, _, hi₀⟩ :=
            Finset.exists_mem_eq_inf' Finset.univ_nonempty (agentValue inst (intAllocToFrac a))
          rw [minAgentValue_eq_inf', hi₀]
          exact Finset.single_le_sum
            (f := fun i ↦ Real.exp (lam * (μ - agentValue inst (intAllocToFrac a) i)))
            (fun i _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
      _ = ∑ i : Fin n, ∑ a : Fin m → Option (Fin n),
            (P a).toReal * Real.exp (lam * (μ - agentValue inst (intAllocToFrac a) i)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ _i : Fin n, Real.exp (lam ^ 2 / 2 * μ) :=
          Finset.sum_le_sum fun i _ ↦ hagent_mgf i
      _ = (n : ℝ) * Real.exp (lam ^ 2 / 2 * μ) := by simp
  -- Apply Jensen's inequality for `Real.exp` and take logarithms.
  have hjens := convexOn_exp.map_sum_le
    (t := (Finset.univ : Finset (Fin m → Option (Fin n))))
    (w := fun a ↦ (P a).toReal)
    (p := fun a ↦ lam * (μ - minAgentValue inst (intAllocToFrac a)))
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    (Cslib.Probability.PMF.sum_toReal P)
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hjens
  have hexp_le : Real.exp (∑ a : Fin m → Option (Fin n),
        (P a).toReal * (lam * (μ - minAgentValue inst (intAllocToFrac a)))) ≤
      (n : ℝ) * Real.exp (lam ^ 2 / 2 * μ) :=
    hjens.trans hmax_exp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    exact_mod_cast this
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hlin : ∑ a : Fin m → Option (Fin n),
        (P a).toReal * (lam * (μ - minAgentValue inst (intAllocToFrac a))) =
      lam * (μ - ∑ a : Fin m → Option (Fin n),
        (P a).toReal * minAgentValue inst (intAllocToFrac a)) := by
    have hsplit : ∀ a : Fin m → Option (Fin n),
        (P a).toReal * (lam * (μ - minAgentValue inst (intAllocToFrac a))) =
          lam * ((P a).toReal * μ) -
          lam * ((P a).toReal * minAgentValue inst (intAllocToFrac a)) := fun a ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal P, one_mul]
    ring
  rw [hlin] at hlog
  have hdiv : μ - ∑ a : Fin m → Option (Fin n),
      (P a).toReal * minAgentValue inst (intAllocToFrac a) ≤
      (Real.log n + lam ^ 2 / 2 * μ) / lam := by
    rw [le_div_iff₀ hlam]
    linarith
  have hrhs_eq : (Real.log n + lam ^ 2 / 2 * μ) / lam = Real.log n / lam + lam / 2 * μ := by
    field_simp [hlam.ne']
  rw [hrhs_eq] at hdiv
  linarith

/-! ### Theorem 2.6: Online Randomized Rounding (`thm:rounding`, `main.tex:416-433`) -/

/-- Independent per-item randomized rounding distribution (`main.tex:420`): assigns the item to
agent `i` with probability `x i` and leaves it unallocated with probability `1 - ∑ i, x i`. -/
noncomputable def roundStepPMF {n : ℕ} (x : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i : Fin n, x i ≤ 1) : PMF (Option (Fin n)) :=
  PMF.ofFintype
    (fun o ↦ match o with
      | some i => ENNReal.ofReal (x i)
      | none => ENNReal.ofReal (1 - ∑ i : Fin n, x i))
    (by
      rw [Fintype.sum_option, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hx0 i),
        ← ENNReal.ofReal_add (sub_nonneg.mpr hx1) (Finset.sum_nonneg fun i _ ↦ hx0 i)]
      simp)

theorem roundStepPMF_some_toReal {n : ℕ} (x : Fin n → ℝ) (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∑ i : Fin n, x i ≤ 1) (i : Fin n) :
    (roundStepPMF x hx0 hx1 (some i)).toReal = x i := by
  unfold roundStepPMF
  simp [ENNReal.toReal_ofReal (hx0 i)]

/-- Online randomized rounding algorithm wrapping any causal online fractional algorithm `alg`
(`main.tex:420`). -/
noncomputable def randomizedRounding {m n : ℕ} (alg : OnlineFracAlg m n) :
    OnlineRandIntAlg m n where
  step t hist _ := roundStepPMF (alg.alloc t hist) (alg.alloc_nonneg t hist)
    (alg.sum_alloc_le_one t hist)

/-- Additive-multiplicative guarantee of online randomized rounding on any fixed arrival stream. -/
theorem randomizedRounding_expectedVal_ge {m n : ℕ} [NeZero n] (alg : OnlineFracAlg m n)
    (inst : SantaClausInstance m n) {ε : ℝ} (hε : 0 < ε) :
    (1 - ε / 2) * alg.valOn inst - Real.log n / ε ≤
      (randomizedRounding alg).expectedVal inst := by
  let p : Fin m → PMF (Option (Fin n)) := fun t ↦
    roundStepPMF (alg.alloc t (streamPrefix inst.val t))
      (alg.alloc_nonneg t (streamPrefix inst.val t))
      (alg.sum_alloc_le_one t (streamPrefix inst.val t))
  have hpi : (randomizedRounding alg).runPMF inst.val = Cslib.Probability.PMF.pi p :=
    (randomizedRounding alg).runPMF_eq_pi
      (fun t hist ↦ roundStepPMF (alg.alloc t hist) (alg.alloc_nonneg t hist)
        (alg.sum_alloc_le_one t hist))
      (fun _ _ _ ↦ rfl) inst.val
  have hmgf := expected_min_pi_ge inst p hε
  rw [OnlineRandIntAlg.expectedVal_eq, hpi]
  convert hmgf using 2
  rw [OnlineFracAlg.valOn_eq, minAgentValue_eq_inf']
  congr 2
  funext i
  rw [agentValue_eq_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp [p]
  rw [roundStepPMF_some_toReal, OnlineFracAlg.run_eq]
  ring

/-- **Theorem 2.6, fixed-order form** (`thm:rounding`, `main.tex:416-433`): given any online
fractional algorithm attaining `(1 - ε) · optFrac` on an instance with `optFrac ≥ 2 (ln n) / ε²`,
online randomized rounding achieves expected integral objective at least `(1 - 2 ε) · optFrac`. -/
theorem thm_rounding_fixed {m n : ℕ} [NeZero n] (alg : OnlineFracAlg m n)
    (inst : SantaClausInstance m n) {ε : ℝ} (hε : 0 < ε)
    (hcomp : (1 - ε) * optFrac inst ≤ alg.valOn inst)
    (hopt : 2 * Real.log n / ε ^ 2 ≤ optFrac inst) :
    (1 - 2 * ε) * optFrac inst ≤ (randomizedRounding alg).expectedVal inst := by
  have hopt0 : 0 ≤ optFrac inst := optFrac_nonneg inst
  rcases le_or_gt (1 / 2 : ℝ) ε with hbig | hsmall
  · have hneg : (1 - 2 * ε) * optFrac inst ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hopt0
    exact hneg.trans ((randomizedRounding alg).expectedVal_nonneg inst)
  · have hround := randomizedRounding_expectedVal_ge alg inst hε
    have h1m : 0 ≤ 1 - ε / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomp h1m
    have hreg : Real.log n / ε ≤ (ε / 2) * optFrac inst := by
      have hm := mul_le_mul_of_nonneg_left hopt (by positivity : 0 ≤ ε / 2)
      have heq : (ε / 2) * (2 * Real.log n / ε ^ 2) = Real.log n / ε := by
        field_simp [hε.ne']
      linarith
    have hquad : (1 - 2 * ε) * optFrac inst ≤ (1 - ε / 2) * ((1 - ε) * optFrac inst) -
        (ε / 2) * optFrac inst := by
      have : 0 ≤ ε ^ 2 / 2 * optFrac inst := by positivity
      linarith
    linarith

/-- **Theorem 2.6, random-order form** (`thm:rounding`, `main.tex:416-433`): given any online
fractional algorithm attaining expected objective `(1 - ε) · optFrac` in the random-order model
with `optFrac ≥ 2 (ln n) / ε²`, online randomized rounding achieves expected integral objective at
least `(1 - 2 ε) · optFrac` in the random-order model. -/
theorem thm_rounding_randomOrder {m n : ℕ} [NeZero n] (alg : OnlineFracAlg m n)
    (inst : SantaClausInstance m n) {ε : ℝ} (hε : 0 < ε)
    (hcomp : (1 - ε) * optFrac inst ≤ alg.expectedValRandomOrder inst)
    (hopt : 2 * Real.log n / ε ^ 2 ≤ optFrac inst) :
    (1 - 2 * ε) * optFrac inst ≤ (randomizedRounding alg).expectedValRandomOrder inst := by
  have hopt0 : 0 ≤ optFrac inst := optFrac_nonneg inst
  rcases le_or_gt (1 / 2 : ℝ) ε with hbig | hsmall
  · have hneg : (1 - 2 * ε) * optFrac inst ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hopt0
    exact hneg.trans ((randomizedRounding alg).expectedValRandomOrder_nonneg inst)
  · have havg : (1 - ε / 2) * alg.expectedValRandomOrder inst - Real.log n / ε ≤
        (randomizedRounding alg).expectedValRandomOrder inst := by
      rw [OnlineFracAlg.expectedValRandomOrder_eq, OnlineRandIntAlg.expectedValRandomOrder_eq]
      set N := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
      have hNpos : 0 < N := by
        dsimp [N]; exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin m))
      have hsum := Finset.sum_le_sum fun π (_ : π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m)))) ↦
        randomizedRounding_expectedVal_ge alg (inst.permute π) hε
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      refine le_trans ?_ hmul
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_sub]
      have hcancel : N⁻¹ * (N * (Real.log n / ε)) = Real.log n / ε := by
        field_simp [hNpos.ne']
      rw [hcancel]
      ring_nf
      exact le_rfl
    have h1m : 0 ≤ 1 - ε / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomp h1m
    have hreg : Real.log n / ε ≤ (ε / 2) * optFrac inst := by
      have hm := mul_le_mul_of_nonneg_left hopt (by positivity : 0 ≤ ε / 2)
      have heq : (ε / 2) * (2 * Real.log n / ε ^ 2) = Real.log n / ε := by
        field_simp [hε.ne']
      linarith
    have hquad : (1 - 2 * ε) * optFrac inst ≤ (1 - ε / 2) * ((1 - ε) * optFrac inst) -
        (ε / 2) * optFrac inst := by
      have : 0 ≤ ε ^ 2 / 2 * optFrac inst := by positivity
      linarith
    linarith

/-- End-to-end online **integral** algorithm in the random-order model (combining Theorem 1.4 and
Theorem 2.6): for any `ε > 0`, `randomizedRounding (smoothGreedyWithRestart m n (ε / 16))`
achieves competitive ratio `(1 - ε)` whenever `optFrac ≥ 256 (ln n) / ε²`. -/
theorem smoothGreedyRounded_competitive {m n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    (inst : SantaClausInstance m n) (hopt : 256 * Real.log n / ε ^ 2 ≤ optFrac inst) :
    (1 - ε) * optFrac inst ≤
      (randomizedRounding (smoothGreedyWithRestart m n (ε / 16))).expectedValRandomOrder inst := by
  have hfrac : (1 - ε / 2) * optFrac inst ≤
      (smoothGreedyWithRestart m n (ε / 16)).expectedValRandomOrder inst := by
    have h := thm_main_random_order (by positivity : 0 < ε / 2) inst (by
      have heq : 64 * Real.log n / (ε / 2) ^ 2 = 256 * Real.log n / ε ^ 2 := by ring
      rw [heq]; exact hopt)
    have hp : ε / 2 / 8 = ε / 16 := by ring
    rw [hp] at h
    exact h
  have hround := thm_rounding_randomOrder (smoothGreedyWithRestart m n (ε / 16)) inst
    (by positivity : 0 < ε / 2) hfrac (by
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by
        have : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
        exact_mod_cast this)
      have hle : 2 * Real.log n / (ε / 2) ^ 2 ≤ 256 * Real.log n / ε ^ 2 := by
        have h1 : 2 * Real.log n / (ε / 2) ^ 2 = 8 * Real.log n / ε ^ 2 := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
      exact hle.trans hopt)
  have h2 : 1 - 2 * (ε / 2) = 1 - ε := by ring
  rw [h2] at hround
  exact hround

/-! ### Theorem A.1: Adversarial Online Algorithm (`thm:ad-algo`, `main.tex:639-645`) -/

/-- The `RANDOM` online integral algorithm (`main.tex:230, 643`): assigns each arriving item
uniformly at random to one of the `n` agents. -/
noncomputable def uniformRandomAlg (m n : ℕ) [NeZero n] : OnlineRandIntAlg m n where
  step _ _ _ := (Cslib.Probability.PMF.uniformOfFintype (Fin n)).map some

/-- Additive-regret bound for `uniformRandomAlg` in the adversarial arrival model
(sharpening Table 1, `main.tex:230`): for any `ε > 0`,
`𝔼[min_i Z_i] ≥ ((1 - ε) / n) · optFrac - (ln n) / (2 ε)`. -/
theorem uniformRandomAlg_additive_regret {m n : ℕ} [NeZero n]
    (inst : SantaClausInstance m n) {ε : ℝ} (hε : 0 < ε) :
    ((1 - ε) / (n : ℝ)) * optFrac inst - Real.log n / (2 * ε) ≤
      (uniformRandomAlg m n).expectedVal inst := by
  rcases le_or_gt 1 ε with hge | hlt
  · have hopt0 : 0 ≤ optFrac inst := optFrac_nonneg inst
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by
      have : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
      exact_mod_cast this)
    have hneg1 : ((1 - ε) / (n : ℝ)) * optFrac inst ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n)) hopt0
    have hneg2 : 0 ≤ Real.log n / (2 * ε) := by positivity
    linarith [(uniformRandomAlg m n).expectedVal_nonneg inst]
  let p : Fin m → PMF (Option (Fin n)) := fun _ ↦
    (Cslib.Probability.PMF.uniformOfFintype (Fin n)).map some
  have hpi : (uniformRandomAlg m n).runPMF inst.val = Cslib.Probability.PMF.pi p :=
    (uniformRandomAlg m n).runPMF_eq_pi
      (fun _ _ ↦ (Cslib.Probability.PMF.uniformOfFintype (Fin n)).map some)
      (fun _ _ _ ↦ rfl) inst.val
  have hmgf := expected_min_pi_ge inst p (by positivity : 0 < 2 * ε)
  have hp_some : ∀ (t : Fin m) (i : Fin n), (p t (some i)).toReal = (n : ℝ)⁻¹ := by
    intro t i
    dsimp [p]
    rw [PMF.map_apply, tsum_eq_single i (fun j hj ↦ by simp [hj.symm])]
    simp [Cslib.Probability.PMF.uniformOfFintype_apply]
  have hmean_ge : optFrac inst / (n : ℝ) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin n ↦ ∑ t : Fin m, (p t (some i)).toReal * inst.val t i) := by
    obtain ⟨xbar, hxbar, hopt_eq⟩ := exists_optFrac_attained inst
    refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
    simp_rw [hp_some, ← Finset.mul_sum]
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hagent : optFrac inst ≤ ∑ t : Fin m, inst.val t i * xbar t i := by
      rw [← hopt_eq, ← agentValue_eq_sum]
      exact minAgentValue_le inst xbar i
    calc optFrac inst
        ≤ ∑ t : Fin m, inst.val t i * xbar t i := hagent
      _ ≤ ∑ t : Fin m, inst.val t i :=
          Finset.sum_le_sum fun t _ ↦ by
            have := mul_le_mul_of_nonneg_left (hxbar.le_one t i) (inst.val_nonneg t i)
            simpa using this
  have hmul : (1 - 2 * ε / 2) * (optFrac inst / (n : ℝ)) ≤
      (1 - 2 * ε / 2) *
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin n ↦ ∑ t : Fin m, (p t (some i)).toReal * inst.val t i) :=
    mul_le_mul_of_nonneg_left hmean_ge (by linarith)
  rw [OnlineRandIntAlg.expectedVal_eq, hpi]
  have heq : (1 - 2 * ε / 2) * (optFrac inst / (n : ℝ)) = ((1 - ε) / (n : ℝ)) * optFrac inst := by
    ring
  linarith

/-- **Theorem A.1 (`thm:ad-algo`, `main.tex:639-641`)**: in the adversarial arrival setting, for
any `ε > 0` (in particular any `ε ∈ (0, 1)`), `uniformRandomAlg` achieves competitive ratio
`(1 - ε) / n` whenever `optFrac ≥ 2 n (ln n) / ε²`. -/
theorem thm_adversarial_alg {m n : ℕ} [NeZero n] (inst : SantaClausInstance m n)
    {ε : ℝ} (hε0 : 0 < ε)
    (hopt : 2 * (n : ℝ) * Real.log n / ε ^ 2 ≤ optFrac inst) :
    (1 - ε) * (1 / (n : ℝ)) * optFrac inst ≤ (uniformRandomAlg m n).expectedVal inst := by
  have h := uniformRandomAlg_additive_regret inst (by positivity : 0 < ε / 2)
  have h1 : (1 - ε / 2) / (n : ℝ) * optFrac inst =
      (1 - ε / 2) * (1 / (n : ℝ)) * optFrac inst := by ring
  have h2 : Real.log n / (2 * (ε / 2)) = Real.log n / ε := by ring
  rw [h1, h2] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    exact_mod_cast this
  have hreg : Real.log n / ε ≤ (ε / 2) * (1 / (n : ℝ)) * optFrac inst := by
    have hmul := mul_le_mul_of_nonneg_left hopt (by positivity : 0 ≤ ε / (2 * (n : ℝ)))
    have heq1 : ε / (2 * (n : ℝ)) * (2 * (n : ℝ) * Real.log n / ε ^ 2) = Real.log n / ε := by
      field_simp [hε0.ne', hn_pos.ne']
    have heq2 : ε / (2 * (n : ℝ)) * optFrac inst = (ε / 2) * (1 / (n : ℝ)) * optFrac inst := by
      ring
    linarith
  linarith

end Papers.arxiv_2210_07333
