module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyrios Deligkas, Michail Fasoulakis,
   Evangelos Markakis, "A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in
   Bimatrix Games", arXiv:2204.11525, https://arxiv.org/abs/2204.11525. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Bimatrix.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Core Definitions for 1/3-Approximate Nash Equilibria

This module formalizes the preliminary game-theoretic definitions of Section 2 and the
optimization/strategy-construction parameters of Sections 3–4 of
*A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in Bimatrix Games*
(`arXiv:2204.11525`, `main.tex`, Sections 2–4), built directly on the canonical upstream
carriers `Cslib.GameTheory.BimatrixGame` and `Cslib.GameTheory.IsMixedStrategy`.

## Main definitions

* `IsNormalized`: payoff normalization `R, C ∈ [0, 1]^{M × N}` (`main.tex:143–144`).
* `maxRowPayoff`, `maxColPayoff`, `rowRegret`, `colRegret`, `maxRegret`: player regrets
  `reg_r`, `reg_c`, and maximum regret `g(x, y)` (`main.tex:151–163`).
* `IsApproxNash`: `ε`-approximate Nash equilibria (`main.tex:156`).
* `mix`: convex combination `p • u + (1 - p) • v` of strategies.
* `PrimalFeasible`, `DualFeasible`, `dualObj`, `IsDeltaStationary`: the Tsaknakis–Spirakis
  primal and dual linear programs (`main.tex:190–243`) and `δ`-stationarity.
* `StationaryDualData`: the dual-derived profile `(w, z, P)` satisfying the stationary
  regret bound of Lemma `lem:stationary-bound` (`main.tex:290–298`) and `ρ`-approximate
  best-response property (`ρ = 0` for exact `δ`-stationary points).
* `lambdaParam`, `muParam`, `yHat`, `tRow`, `vRow`, `muHat`, `pCase41`, `qCase42`, and
  the symmetric Case 5 parameters (`main.tex:256–259, 387–413`).
* `payoff₁_single`, `payoff₂_single`: payoff evaluation on pure strategies `Pi.single`.
-/

public section

open Finset Matrix Cslib.GameTheory

namespace Papers.arxiv_2204_11525

section NormalizedGames

variable {M N : Type*}

/-- A bimatrix game is *normalized* if every payoff entry of both players lies in `[0, 1]`
(`main.tex:143–144`). -/
@[nolint defsWithUnderscore]
def IsNormalized (G : BimatrixGame M N) : Prop :=
  (∀ i j, 0 ≤ G.A i j ∧ G.A i j ≤ 1) ∧ (∀ i j, 0 ≤ G.B i j ∧ G.B i j ≤ 1)

/-- Unfolding characterization of `IsNormalized`. -/
theorem isNormalized_iff {G : BimatrixGame M N} :
    IsNormalized G ↔
      (∀ i j, 0 ≤ G.A i j ∧ G.A i j ≤ 1) ∧ (∀ i j, 0 ≤ G.B i j ∧ G.B i j ≤ 1) :=
  Iff.rfl

/-- Lower bound `0 ≤ G.A i j` in a normalized game. -/
theorem IsNormalized.A_nonneg {G : BimatrixGame M N} (hG : IsNormalized G) (i : M) (j : N) :
    0 ≤ G.A i j :=
  (hG.1 i j).1

/-- Upper bound `G.A i j ≤ 1` in a normalized game. -/
theorem IsNormalized.A_le_one {G : BimatrixGame M N} (hG : IsNormalized G) (i : M) (j : N) :
    G.A i j ≤ 1 :=
  (hG.1 i j).2

/-- Lower bound `0 ≤ G.B i j` in a normalized game. -/
theorem IsNormalized.B_nonneg {G : BimatrixGame M N} (hG : IsNormalized G) (i : M) (j : N) :
    0 ≤ G.B i j :=
  (hG.2 i j).1

/-- Upper bound `G.B i j ≤ 1` in a normalized game. -/
theorem IsNormalized.B_le_one {G : BimatrixGame M N} (hG : IsNormalized G) (i : M) (j : N) :
    G.B i j ≤ 1 :=
  (hG.2 i j).2

/-- Swapping the two players preserves payoff normalization. -/
@[simp]
theorem isNormalized_swap {G : BimatrixGame M N} :
    IsNormalized G.swap ↔ IsNormalized G := by
  simp only [IsNormalized, BimatrixGame.swap_A, BimatrixGame.swap_B, transpose_apply]
  exact ⟨fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩,
    fun h => ⟨fun j i => h.2 i j, fun j i => h.1 i j⟩⟩

/-- Swapping a normalized game produces a normalized game. -/
theorem IsNormalized.swap {G : BimatrixGame M N} (hG : IsNormalized G) :
    IsNormalized G.swap :=
  isNormalized_swap.2 hG

end NormalizedGames

section MixedCombinations

variable {ι : Type*}

/-- Convex combination `p • u + (1 - p) • v` of two strategy vectors. -/
@[nolint defsWithUnderscore]
def mix (p : ℝ) (u v : ι → ℝ) : ι → ℝ :=
  p • u + (1 - p) • v

/-- Coordinate formula for `mix`. -/
@[simp]
theorem mix_apply (p : ℝ) (u v : ι → ℝ) (i : ι) :
    mix p u v i = p * u i + (1 - p) * v i := by
  rw [mix]
  rfl

/-- Mixing with weight `1` returns the first strategy. -/
@[simp]
theorem mix_one (u v : ι → ℝ) : mix 1 u v = u := by
  ext i; simp only [mix_apply, one_mul, sub_self, zero_mul, add_zero]

/-- Mixing with weight `0` returns the second strategy. -/
@[simp]
theorem mix_zero (u v : ι → ℝ) : mix 0 u v = v := by
  ext i; simp only [mix_apply, zero_mul, sub_zero, one_mul, zero_add]

/-- Reversing the arguments of `mix` replaces `p` with `1 - p`. -/
theorem mix_comm (p : ℝ) (u v : ι → ℝ) : mix p u v = mix (1 - p) v u := by
  ext i; simp only [mix_apply]; ring

/-- A convex combination of mixed strategies is a mixed strategy. -/
theorem isMixedStrategy_mix [Fintype ι] {p : ℝ} {u v : ι → ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu : IsMixedStrategy u) (hv : IsMixedStrategy v) :
    IsMixedStrategy (mix p u v) := by
  refine isMixedStrategy_iff.2 ⟨fun i => ?_, ?_⟩
  · have h1 : 0 ≤ 1 - p := sub_nonneg.2 hp1
    rw [mix_apply]
    exact add_nonneg (mul_nonneg hp0 (hu.nonneg i)) (mul_nonneg h1 (hv.nonneg i))
  · simp only [mix_apply, sum_add_distrib, ← mul_sum, hu.sum_eq_one, hv.sum_eq_one]
    ring

/-- Averaging a vector bounded below by `c` under a mixed strategy gives at least `c`. -/
theorem dotProduct_ge_of_forall_ge [Fintype ι] {x w : ι → ℝ} {c : ℝ}
    (hx : IsMixedStrategy x) (h : ∀ i, c ≤ w i) : c ≤ x ⬝ᵥ w := by
  calc c = ∑ i, x i * c := by rw [← sum_mul, hx.sum_eq_one, one_mul]
    _ ≤ ∑ i, x i * w i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hx.nonneg i)
    _ = x ⬝ᵥ w := rfl

end MixedCombinations

section PayoffBounds

variable {M N : Type*}

/-- Pure row payoffs are nonnegative for a normalized game and mixed column strategy. -/
theorem mulVec_A_nonneg [Fintype N] {G : BimatrixGame M N} (hG : IsNormalized G)
    {y : N → ℝ} (hy : IsMixedStrategy y) (i : M) : 0 ≤ (G.A *ᵥ y) i := by
  change 0 ≤ G.A i ⬝ᵥ y
  rw [dotProduct_comm]
  exact dotProduct_ge_of_forall_ge hy fun j => hG.A_nonneg i j

/-- Pure row payoffs are at most `1` for a normalized game and mixed column strategy. -/
theorem mulVec_A_le_one [Fintype N] {G : BimatrixGame M N} (hG : IsNormalized G)
    {y : N → ℝ} (hy : IsMixedStrategy y) (i : M) : (G.A *ᵥ y) i ≤ 1 := by
  change G.A i ⬝ᵥ y ≤ 1
  rw [dotProduct_comm]
  exact hy.dotProduct_le_of_forall_le fun j => hG.A_le_one i j

/-- Pure column payoffs are nonnegative for a normalized game and mixed row strategy. -/
theorem vecMul_B_nonneg [Fintype M] {G : BimatrixGame M N} (hG : IsNormalized G)
    {x : M → ℝ} (hx : IsMixedStrategy x) (j : N) : 0 ≤ (x ᵥ* G.B) j := by
  simpa only [BimatrixGame.swap_A, mulVec_transpose] using mulVec_A_nonneg hG.swap hx j

/-- Pure column payoffs are at most `1` for a normalized game and mixed row strategy. -/
theorem vecMul_B_le_one [Fintype M] {G : BimatrixGame M N} (hG : IsNormalized G)
    {x : M → ℝ} (hx : IsMixedStrategy x) (j : N) : (x ᵥ* G.B) j ≤ 1 := by
  simpa only [BimatrixGame.swap_A, mulVec_transpose] using mulVec_A_le_one hG.swap hx j

variable [Fintype M] [Fintype N]

/-- Expected payoff of a pure row `i` against `y` equals `(G.A *ᵥ y) i`. -/
theorem payoff₁_single [DecidableEq M] (G : BimatrixGame M N) (i : M) (y : N → ℝ) :
    G.payoff₁ (Pi.single i 1) y = (G.A *ᵥ y) i := by
  rw [G.payoff₁_eq_dotProduct, single_dotProduct, one_mul]

/-- Expected payoff of a pure column `j` against `x` equals `(x ᵥ* G.B) j`. -/
theorem payoff₂_single [DecidableEq N] (G : BimatrixGame M N) (x : M → ℝ) (j : N) :
    G.payoff₂ x (Pi.single j 1) = (x ᵥ* G.B) j := by
  rw [G.payoff₂_eq_dotProduct, single_dotProduct, one_mul]

/-- Row payoff is linear in a convex combination of row strategies. -/
theorem payoff₁_mix_left (G : BimatrixGame M N) (p : ℝ) (x₁ x₂ : M → ℝ) (y : N → ℝ) :
    G.payoff₁ (mix p x₁ x₂) y = p * G.payoff₁ x₁ y + (1 - p) * G.payoff₁ x₂ y := by
  simp only [BimatrixGame.payoff₁_eq_dotProduct, mix, add_dotProduct, smul_dotProduct, smul_eq_mul]

/-- Row payoff is linear in a convex combination of column strategies. -/
theorem payoff₁_mix_right (G : BimatrixGame M N) (p : ℝ) (x : M → ℝ) (y₁ y₂ : N → ℝ) :
    G.payoff₁ x (mix p y₁ y₂) = p * G.payoff₁ x y₁ + (1 - p) * G.payoff₁ x y₂ := by
  simp only [BimatrixGame.payoff₁_eq_dotProduct, mix, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Column payoff is linear in a convex combination of row strategies. -/
theorem payoff₂_mix_left (G : BimatrixGame M N) (p : ℝ) (x₁ x₂ : M → ℝ) (y : N → ℝ) :
    G.payoff₂ (mix p x₁ x₂) y = p * G.payoff₂ x₁ y + (1 - p) * G.payoff₂ x₂ y := by
  rw [← G.payoff₁_swap, payoff₁_mix_right G.swap]
  simp only [BimatrixGame.payoff₁_swap]

/-- Column payoff is linear in a convex combination of column strategies. -/
theorem payoff₂_mix_right (G : BimatrixGame M N) (p : ℝ) (x : M → ℝ) (y₁ y₂ : N → ℝ) :
    G.payoff₂ x (mix p y₁ y₂) = p * G.payoff₂ x y₁ + (1 - p) * G.payoff₂ x y₂ := by
  rw [← G.payoff₁_swap, payoff₁_mix_left G.swap]
  simp only [BimatrixGame.payoff₁_swap]

/-- Row expected payoff is nonnegative in a normalized game. -/
theorem payoff₁_nonneg {G : BimatrixGame M N} (hG : IsNormalized G)
    {x : M → ℝ} {y : N → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y) :
    0 ≤ G.payoff₁ x y := by
  rw [G.payoff₁_eq_dotProduct]
  exact dotProduct_ge_of_forall_ge hx fun i => mulVec_A_nonneg hG hy i

/-- Row expected payoff is at most `1` in a normalized game. -/
theorem payoff₁_le_one {G : BimatrixGame M N} (hG : IsNormalized G)
    {x : M → ℝ} {y : N → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y) :
    G.payoff₁ x y ≤ 1 := by
  rw [G.payoff₁_eq_dotProduct]
  exact hx.dotProduct_le_of_forall_le fun i => mulVec_A_le_one hG hy i

/-- Column expected payoff is nonnegative in a normalized game. -/
theorem payoff₂_nonneg {G : BimatrixGame M N} (hG : IsNormalized G)
    {x : M → ℝ} {y : N → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y) :
    0 ≤ G.payoff₂ x y := by
  rw [← G.payoff₁_swap]
  exact payoff₁_nonneg hG.swap hy hx

/-- Column expected payoff is at most `1` in a normalized game. -/
theorem payoff₂_le_one {G : BimatrixGame M N} (hG : IsNormalized G)
    {x : M → ℝ} {y : N → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y) :
    G.payoff₂ x y ≤ 1 := by
  rw [← G.payoff₁_swap]
  exact payoff₁_le_one hG.swap hy hx

end PayoffBounds

section MaxPayoffs

variable {M N : Type*} [Fintype M] [Fintype N]

/-- Maximum expected payoff achievable by the row player against `y`: `max_i R(e_i, y)`. -/
@[nolint defsWithUnderscore]
def maxRowPayoff [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => (G.A *ᵥ y) i

/-- Equation lemma for `maxRowPayoff`. -/
theorem maxRowPayoff_eq [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ) :
    maxRowPayoff G y = univ.sup' univ_nonempty fun i => (G.A *ᵥ y) i := by
  rw [maxRowPayoff]

/-- Maximum expected payoff achievable by the column player against `x`: `max_j C(x, e_j)`. -/
@[nolint defsWithUnderscore]
def maxColPayoff [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun j => (x ᵥ* G.B) j

/-- Equation lemma for `maxColPayoff`. -/
theorem maxColPayoff_eq [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ) :
    maxColPayoff G x = univ.sup' univ_nonempty fun j => (x ᵥ* G.B) j := by
  rw [maxColPayoff]

/-- Every pure row payoff against `y` is at most `maxRowPayoff G y`. -/
theorem mulVec_A_le_maxRowPayoff [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ) (i : M) :
    (G.A *ᵥ y) i ≤ maxRowPayoff G y :=
  le_sup' (f := fun i => (G.A *ᵥ y) i) (mem_univ i)

/-- Every pure column payoff against `x` is at most `maxColPayoff G x`. -/
theorem vecMul_B_le_maxColPayoff [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ) (j : N) :
    (x ᵥ* G.B) j ≤ maxColPayoff G x :=
  le_sup' (f := fun j => (x ᵥ* G.B) j) (mem_univ j)

/-- `maxRowPayoff G y ≤ c` iff every pure row achieves at most `c` against `y`. -/
theorem maxRowPayoff_le_iff [Nonempty M] {G : BimatrixGame M N} {y : N → ℝ} {c : ℝ} :
    maxRowPayoff G y ≤ c ↔ ∀ i, (G.A *ᵥ y) i ≤ c := by
  simp only [maxRowPayoff, sup'_le_iff, mem_univ, forall_const]

/-- `maxColPayoff G x ≤ c` iff every pure column achieves at most `c` against `x`. -/
theorem maxColPayoff_le_iff [Nonempty N] {G : BimatrixGame M N} {x : M → ℝ} {c : ℝ} :
    maxColPayoff G x ≤ c ↔ ∀ j, (x ᵥ* G.B) j ≤ c := by
  simp only [maxColPayoff, sup'_le_iff, mem_univ, forall_const]

/-- There exists a pure best response for the row player achieving `maxRowPayoff G y`. -/
theorem exists_isPureBestResponse₁ [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ) :
    ∃ i : M, G.IsPureBestResponse₁ y i ∧ (G.A *ᵥ y) i = maxRowPayoff G y := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty fun i => (G.A *ᵥ y) i
  refine ⟨i, BimatrixGame.isPureBestResponse₁_iff.2 fun i' => ?_, hi.symm⟩
  rw [← hi]
  exact mulVec_A_le_maxRowPayoff G y i'

/-- There exists a pure best response for the column player achieving `maxColPayoff G x`. -/
theorem exists_isPureBestResponse₂ [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ) :
    ∃ j : N, G.IsPureBestResponse₂ x j ∧ (x ᵥ* G.B) j = maxColPayoff G x := by
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' univ_nonempty fun j => (x ᵥ* G.B) j
  refine ⟨j, BimatrixGame.isPureBestResponse₂_iff.2 fun j' => ?_, hj.symm⟩
  rw [← hj]
  exact vecMul_B_le_maxColPayoff G x j'

/-- Every pure best response of the row player achieves `maxRowPayoff G y`. -/
theorem isPureBestResponse₁_eq_maxRowPayoff [Nonempty M] {G : BimatrixGame M N} {y : N → ℝ} {i : M}
    (hi : G.IsPureBestResponse₁ y i) : (G.A *ᵥ y) i = maxRowPayoff G y :=
  le_antisymm (mulVec_A_le_maxRowPayoff G y i)
    (maxRowPayoff_le_iff.2 (BimatrixGame.isPureBestResponse₁_iff.1 hi))

/-- Every pure best response of the column player achieves `maxColPayoff G x`. -/
theorem isPureBestResponse₂_eq_maxColPayoff [Nonempty N] {G : BimatrixGame M N} {x : M → ℝ} {j : N}
    (hj : G.IsPureBestResponse₂ x j) : (x ᵥ* G.B) j = maxColPayoff G x :=
  le_antisymm (vecMul_B_le_maxColPayoff G x j)
    (maxColPayoff_le_iff.2 (BimatrixGame.isPureBestResponse₂_iff.1 hj))

/-- Characterization of pure best responses via `maxRowPayoff`. -/
theorem isPureBestResponse₁_iff_eq_maxRowPayoff [Nonempty M] {G : BimatrixGame M N} {y : N → ℝ}
    {i : M} : G.IsPureBestResponse₁ y i ↔ (G.A *ᵥ y) i = maxRowPayoff G y :=
  ⟨isPureBestResponse₁_eq_maxRowPayoff, fun h =>
    BimatrixGame.isPureBestResponse₁_iff.2 fun i' => h ▸ mulVec_A_le_maxRowPayoff G y i'⟩

/-- Characterization of pure best responses via `maxColPayoff`. -/
theorem isPureBestResponse₂_iff_eq_maxColPayoff [Nonempty N] {G : BimatrixGame M N} {x : M → ℝ}
    {j : N} : G.IsPureBestResponse₂ x j ↔ (x ᵥ* G.B) j = maxColPayoff G x :=
  ⟨isPureBestResponse₂_eq_maxColPayoff, fun h =>
    BimatrixGame.isPureBestResponse₂_iff.2 fun j' => h ▸ vecMul_B_le_maxColPayoff G x j'⟩

/-- Swapping the players turns `maxRowPayoff` into `maxColPayoff`. -/
@[simp]
theorem maxRowPayoff_swap [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ) :
    maxRowPayoff G.swap x = maxColPayoff G x := by
  simp only [maxRowPayoff, maxColPayoff, BimatrixGame.swap_A, mulVec_transpose]

/-- Swapping the players turns `maxColPayoff` into `maxRowPayoff`. -/
@[simp]
theorem maxColPayoff_swap [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ) :
    maxColPayoff G.swap y = maxRowPayoff G y := by
  rw [← maxRowPayoff_swap, BimatrixGame.swap_swap]

/-- Every mixed row strategy earns at most `maxRowPayoff G y`. -/
theorem payoff₁_le_maxRowPayoff [Nonempty M] (G : BimatrixGame M N) {x : M → ℝ}
    (hx : IsMixedStrategy x) (y : N → ℝ) : G.payoff₁ x y ≤ maxRowPayoff G y := by
  rw [G.payoff₁_eq_dotProduct]
  exact hx.dotProduct_le_of_forall_le (mulVec_A_le_maxRowPayoff G y)

/-- Every mixed column strategy earns at most `maxColPayoff G x`. -/
theorem payoff₂_le_maxColPayoff [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ) {y : N → ℝ}
    (hy : IsMixedStrategy y) : G.payoff₂ x y ≤ maxColPayoff G x := by
  rw [← G.payoff₁_swap, ← maxRowPayoff_swap]
  exact payoff₁_le_maxRowPayoff G.swap hy x

/-- A best response of player 1 achieves `maxRowPayoff G y`. -/
theorem isBestResponse₁_payoff₁_eq_maxRowPayoff [Nonempty M] {G : BimatrixGame M N}
    {x : M → ℝ} {y : N → ℝ} (h : G.IsBestResponse₁ x y) :
    G.payoff₁ x y = maxRowPayoff G y :=
  le_antisymm (payoff₁_le_maxRowPayoff G h.isMixedStrategy y)
    (maxRowPayoff_le_iff.2 h.le_payoff₁)

/-- A best response of player 2 achieves `maxColPayoff G x`. -/
theorem isBestResponse₂_payoff₂_eq_maxColPayoff [Nonempty N] {G : BimatrixGame M N}
    {y : N → ℝ} {x : M → ℝ} (h : G.IsBestResponse₂ y x) :
    G.payoff₂ x y = maxColPayoff G x := by
  rw [← G.payoff₁_swap, ← maxRowPayoff_swap]
  exact isBestResponse₁_payoff₁_eq_maxRowPayoff (BimatrixGame.isBestResponse₁_swap.2 h)

/-- Convexity of `maxRowPayoff` in the column strategy. -/
theorem maxRowPayoff_mix_le [Nonempty M] (G : BimatrixGame M N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (y₁ y₂ : N → ℝ) :
    maxRowPayoff G (mix p y₁ y₂) ≤ p * maxRowPayoff G y₁ + (1 - p) * maxRowPayoff G y₂ := by
  refine maxRowPayoff_le_iff.2 fun i => ?_
  have h1 : (G.A *ᵥ mix p y₁ y₂) i = p * (G.A *ᵥ y₁) i + (1 - p) * (G.A *ᵥ y₂) i := by
    simp only [mix, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mulVec_A_le_maxRowPayoff G y₁ i) hp0)
    (mul_le_mul_of_nonneg_left (mulVec_A_le_maxRowPayoff G y₂ i) (sub_nonneg.2 hp1))

/-- Existence of a mixed best response for player 1. -/
theorem exists_isBestResponse₁ [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ) :
    ∃ x : M → ℝ, G.IsBestResponse₁ x y := by
  classical
  obtain ⟨i, hi, -⟩ := exists_isPureBestResponse₁ G y
  refine ⟨Pi.single i 1, BimatrixGame.isBestResponse₁_iff.2 ⟨isMixedStrategy_single i, ?_⟩⟩
  intro i' hi'
  by_cases h : i' = i
  · subst h; exact hi
  · simp [Pi.single_eq_of_ne h] at hi'

/-- Existence of a mixed best response for player 2. -/
theorem exists_isBestResponse₂ [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ) :
    ∃ y : N → ℝ, G.IsBestResponse₂ y x := by
  obtain ⟨y, hy⟩ := exists_isBestResponse₁ G.swap x
  exact ⟨y, BimatrixGame.isBestResponse₁_swap.1 hy⟩

end MaxPayoffs

section Regrets

variable {M N : Type*} [Fintype M] [Fintype N]

/-- Regret of the row player at `(x, y)`: `reg_r(x, y) = max_i R(e_i, y) - R(x, y)`
(`main.tex:156`). -/
@[nolint defsWithUnderscore]
def rowRegret [Nonempty M] (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ) : ℝ :=
  maxRowPayoff G y - G.payoff₁ x y

/-- Equation lemma for `rowRegret`. -/
theorem rowRegret_eq [Nonempty M] (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ) :
    rowRegret G x y = maxRowPayoff G y - G.payoff₁ x y := by
  rw [rowRegret]

/-- Regret of the column player at `(x, y)`: `reg_c(x, y) = max_j C(x, e_j) - C(x, y)`
(`main.tex:156`). -/
@[nolint defsWithUnderscore]
def colRegret [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ) : ℝ :=
  maxColPayoff G x - G.payoff₂ x y

/-- Equation lemma for `colRegret`. -/
theorem colRegret_eq [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ) :
    colRegret G x y = maxColPayoff G x - G.payoff₂ x y := by
  rw [colRegret]

/-- Swapping the players exchanges `rowRegret` and `colRegret`. -/
@[simp]
theorem rowRegret_swap [Nonempty N] (G : BimatrixGame M N) (y : N → ℝ) (x : M → ℝ) :
    rowRegret G.swap y x = colRegret G x y := by
  simp only [rowRegret, colRegret, maxRowPayoff_swap, BimatrixGame.payoff₁_swap]

/-- Swapping the players exchanges `colRegret` and `rowRegret`. -/
@[simp]
theorem colRegret_swap [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ) (x : M → ℝ) :
    colRegret G.swap y x = rowRegret G x y := by
  rw [← rowRegret_swap, BimatrixGame.swap_swap]

/-- Row regret is nonnegative for any mixed row strategy. -/
theorem rowRegret_nonneg [Nonempty M] (G : BimatrixGame M N) {x : M → ℝ}
    (hx : IsMixedStrategy x) (y : N → ℝ) : 0 ≤ rowRegret G x y :=
  sub_nonneg.2 (payoff₁_le_maxRowPayoff G hx y)

/-- Column regret is nonnegative for any mixed column strategy. -/
theorem colRegret_nonneg [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ) {y : N → ℝ}
    (hy : IsMixedStrategy y) : 0 ≤ colRegret G x y :=
  sub_nonneg.2 (payoff₂_le_maxColPayoff G x hy)

/-- Row regret is at most `1 - G.payoff₁ x y` in a normalized game. -/
theorem rowRegret_le_one_sub_payoff₁ [Nonempty M] {G : BimatrixGame M N} (hG : IsNormalized G)
    (x : M → ℝ) {y : N → ℝ} (hy : IsMixedStrategy y) :
    rowRegret G x y ≤ 1 - G.payoff₁ x y :=
  sub_le_sub_right (maxRowPayoff_le_iff.2 fun i => mulVec_A_le_one hG hy i) _

/-- Column regret is at most `1 - G.payoff₂ x y` in a normalized game. -/
theorem colRegret_le_one_sub_payoff₂ [Nonempty N] {G : BimatrixGame M N} (hG : IsNormalized G)
    {x : M → ℝ} (hx : IsMixedStrategy x) (y : N → ℝ) :
    colRegret G x y ≤ 1 - G.payoff₂ x y := by
  rw [← rowRegret_swap, ← G.payoff₁_swap]
  exact rowRegret_le_one_sub_payoff₁ hG.swap y hx

/-- A best response of player 1 has zero row regret. -/
theorem isBestResponse₁_rowRegret_eq_zero [Nonempty M] {G : BimatrixGame M N}
    {x : M → ℝ} {y : N → ℝ} (h : G.IsBestResponse₁ x y) : rowRegret G x y = 0 := by
  rw [rowRegret, isBestResponse₁_payoff₁_eq_maxRowPayoff h, sub_self]

/-- A best response of player 2 has zero column regret. -/
theorem isBestResponse₂_colRegret_eq_zero [Nonempty N] {G : BimatrixGame M N}
    {y : N → ℝ} {x : M → ℝ} (h : G.IsBestResponse₂ y x) : colRegret G x y = 0 := by
  rw [colRegret, isBestResponse₂_payoff₂_eq_maxColPayoff h, sub_self]

/-- Convexity of `rowRegret` in the column strategy. -/
theorem rowRegret_mix_right_le [Nonempty M] (G : BimatrixGame M N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : M → ℝ) (y₁ y₂ : N → ℝ) :
    rowRegret G x (mix p y₁ y₂) ≤ p * rowRegret G x y₁ + (1 - p) * rowRegret G x y₂ := by
  simp only [rowRegret, payoff₁_mix_right]
  linarith [maxRowPayoff_mix_le G hp0 hp1 y₁ y₂]

/-- Linearity of `colRegret` in the column strategy when the row strategy is fixed. -/
theorem colRegret_mix_right [Nonempty N] (G : BimatrixGame M N) (p : ℝ)
    (x : M → ℝ) (y₁ y₂ : N → ℝ) :
    colRegret G x (mix p y₁ y₂) = p * colRegret G x y₁ + (1 - p) * colRegret G x y₂ := by
  simp only [colRegret, payoff₂_mix_right]
  ring

/-- Convexity of `colRegret` in the row strategy. -/
theorem colRegret_mix_left_le [Nonempty N] (G : BimatrixGame M N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₁ x₂ : M → ℝ) (y : N → ℝ) :
    colRegret G (mix p x₁ x₂) y ≤ p * colRegret G x₁ y + (1 - p) * colRegret G x₂ y := by
  simpa only [rowRegret_swap] using rowRegret_mix_right_le G.swap hp0 hp1 y x₁ x₂

/-- Linearity of `rowRegret` in the row strategy when the column strategy is fixed. -/
theorem rowRegret_mix_left [Nonempty M] (G : BimatrixGame M N) (p : ℝ)
    (x₁ x₂ : M → ℝ) (y : N → ℝ) :
    rowRegret G (mix p x₁ x₂) y = p * rowRegret G x₁ y + (1 - p) * rowRegret G x₂ y := by
  simpa only [colRegret_swap] using colRegret_mix_right G.swap p y x₁ x₂

variable [Nonempty M] [Nonempty N]

/-- Maximum regret across the two players: `g(x, y) = max{reg_r(x, y), reg_c(x, y)}`
(`main.tex:162`). -/
@[nolint defsWithUnderscore]
def maxRegret (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ) : ℝ :=
  max (rowRegret G x y) (colRegret G x y)

/-- Equation lemma for `maxRegret`. -/
theorem maxRegret_eq (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ) :
    maxRegret G x y = max (rowRegret G x y) (colRegret G x y) := by
  rw [maxRegret]

/-- Strategy profile `(x, y)` is an `ε`-approximate Nash equilibrium (`main.tex:156`):
both `x` and `y` are mixed strategies and `maxRegret G x y ≤ ε`. -/
@[nolint defsWithUnderscore]
def IsApproxNash (G : BimatrixGame M N) (ε : ℝ) (x : M → ℝ) (y : N → ℝ) : Prop :=
  IsMixedStrategy x ∧ IsMixedStrategy y ∧ maxRegret G x y ≤ ε

/-- Unfolding characterization of `IsApproxNash`. -/
theorem isApproxNash_iff {G : BimatrixGame M N} {ε : ℝ} {x : M → ℝ} {y : N → ℝ} :
    IsApproxNash G ε x y ↔ IsMixedStrategy x ∧ IsMixedStrategy y ∧ maxRegret G x y ≤ ε :=
  Iff.rfl

/-- Swapping the players preserves `maxRegret`. -/
@[simp]
theorem maxRegret_swap (G : BimatrixGame M N) (y : N → ℝ) (x : M → ℝ) :
    maxRegret G.swap y x = maxRegret G x y := by
  simp only [maxRegret, rowRegret_swap, colRegret_swap, max_comm]

/-- Swapping the players preserves `IsApproxNash`. -/
@[simp]
theorem isApproxNash_swap {G : BimatrixGame M N} {ε : ℝ} {y : N → ℝ} {x : M → ℝ} :
    IsApproxNash G.swap ε y x ↔ IsApproxNash G ε x y := by
  simp only [IsApproxNash, maxRegret_swap]
  tauto

/-- Maximum regret is nonnegative for any mixed strategy profile. -/
theorem maxRegret_nonneg (G : BimatrixGame M N) {x : M → ℝ} {y : N → ℝ}
    (hx : IsMixedStrategy x) (_hy : IsMixedStrategy y) : 0 ≤ maxRegret G x y :=
  le_max_of_le_left (rowRegret_nonneg G hx y)

/-- `rowRegret G x y ≤ maxRegret G x y`. -/
theorem rowRegret_le_maxRegret (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ) :
    rowRegret G x y ≤ maxRegret G x y :=
  le_max_left _ _

/-- `colRegret G x y ≤ maxRegret G x y`. -/
theorem colRegret_le_maxRegret (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ) :
    colRegret G x y ≤ maxRegret G x y :=
  le_max_right _ _

/-- Maximum regret is at most `1` in a normalized game. -/
theorem maxRegret_le_one {G : BimatrixGame M N} (hG : IsNormalized G)
    {x : M → ℝ} {y : N → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y) :
    maxRegret G x y ≤ 1 := by
  refine max_le ?_ ?_
  · linarith [rowRegret_le_one_sub_payoff₁ hG x hy, payoff₁_nonneg hG hx hy]
  · linarith [colRegret_le_one_sub_payoff₂ hG hx y, payoff₂_nonneg hG hx hy]

/-- A `0`-approximate Nash equilibrium is exactly a `Cslib.GameTheory.BimatrixGame.IsNash`. -/
theorem isApproxNash_zero_iff {G : BimatrixGame M N} {x : M → ℝ} {y : N → ℝ} :
    IsApproxNash G 0 x y ↔ G.IsNash x y := by
  rw [isApproxNash_iff, BimatrixGame.isNash_iff, BimatrixGame.isBestResponse₁_iff_le_payoff₁,
    BimatrixGame.isBestResponse₂_iff_le_payoff₂]
  constructor
  · rintro ⟨hx, hy, hreg⟩
    have h1 : rowRegret G x y ≤ 0 := (rowRegret_le_maxRegret G x y).trans hreg
    have h2 : colRegret G x y ≤ 0 := (colRegret_le_maxRegret G x y).trans hreg
    refine ⟨⟨hx, fun i => ?_⟩, ⟨hy, fun j => ?_⟩⟩
    · linarith [mulVec_A_le_maxRowPayoff G y i, show maxRowPayoff G y - G.payoff₁ x y ≤ 0 from h1]
    · linarith [vecMul_B_le_maxColPayoff G x j, show maxColPayoff G x - G.payoff₂ x y ≤ 0 from h2]
  · rintro ⟨⟨hx, h1⟩, ⟨hy, h2⟩⟩
    refine ⟨hx, hy, max_le ?_ ?_⟩
    · exact sub_nonpos.2 (maxRowPayoff_le_iff.2 h1)
    · exact sub_nonpos.2 (maxColPayoff_le_iff.2 h2)

/-- Monotonicity of `IsApproxNash` in the approximation parameter `ε`. -/
theorem IsApproxNash.mono {G : BimatrixGame M N} {ε₁ ε₂ : ℝ} {x : M → ℝ} {y : N → ℝ}
    (h : IsApproxNash G ε₁ x y) (hle : ε₁ ≤ ε₂) : IsApproxNash G ε₂ x y :=
  ⟨h.1, h.2.1, h.2.2.trans hle⟩

end Regrets

section PrimalDualDefs

variable {M N : Type*} [Fintype M] [Fintype N]

/-- Feasibility of `(x', y', γ)` in the Tsaknakis–Spirakis primal LP `Primal(x, y)`
(`main.tex:190–197`), generalized to arbitrary active constraint sets `I ⊆ M` and `J ⊆ N`. -/
@[nolint defsWithUnderscore]
def PrimalFeasibleOn (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ)
    (I : Set M) (J : Set N) (x' : M → ℝ) (y' : N → ℝ) (γ : ℝ) : Prop :=
  IsMixedStrategy x' ∧ IsMixedStrategy y' ∧
    (∀ i ∈ I, (G.A *ᵥ y') i - G.payoff₁ x y' - G.payoff₁ x' y + G.payoff₁ x y ≤ γ) ∧
    (∀ j ∈ J, (x' ᵥ* G.B) j - G.payoff₂ x' y - G.payoff₂ x y' + G.payoff₂ x y ≤ γ)

/-- Unfolding characterization of `PrimalFeasibleOn`. -/
theorem primalFeasibleOn_iff {G : BimatrixGame M N} {x : M → ℝ} {y : N → ℝ}
    {I : Set M} {J : Set N} {x' : M → ℝ} {y' : N → ℝ} {γ : ℝ} :
    PrimalFeasibleOn G x y I J x' y' γ ↔
      IsMixedStrategy x' ∧ IsMixedStrategy y' ∧
        (∀ i ∈ I, (G.A *ᵥ y') i - G.payoff₁ x y' - G.payoff₁ x' y + G.payoff₁ x y ≤ γ) ∧
        (∀ j ∈ J, (x' ᵥ* G.B) j - G.payoff₂ x' y - G.payoff₂ x y' + G.payoff₂ x y ≤ γ) :=
  Iff.rfl

/-- Feasibility in the exact Tsaknakis–Spirakis primal LP `Primal(x, y)` (`main.tex:190–197`). -/
@[nolint defsWithUnderscore]
def PrimalFeasible (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ)
    (x' : M → ℝ) (y' : N → ℝ) (γ : ℝ) : Prop :=
  PrimalFeasibleOn G x y {i | G.IsPureBestResponse₁ y i} {j | G.IsPureBestResponse₂ x j} x' y' γ

/-- Unfolding characterization of `PrimalFeasible`. -/
theorem primalFeasible_iff {G : BimatrixGame M N} {x : M → ℝ} {y : N → ℝ}
    {x' : M → ℝ} {y' : N → ℝ} {γ : ℝ} :
    PrimalFeasible G x y x' y' γ ↔
      PrimalFeasibleOn G x y
        {i | G.IsPureBestResponse₁ y i} {j | G.IsPureBestResponse₂ x j} x' y' γ :=
  Iff.rfl

/-- Objective value of a feasible solution `(p, q, a, b)` of `Dual(x, y)` (`main.tex:231`). -/
@[nolint defsWithUnderscore]
def dualObj (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ)
    (p : M → ℝ) (q : N → ℝ) (a b : ℝ) : ℝ :=
  (∑ i, p i) * G.payoff₁ x y + (∑ j, q j) * G.payoff₂ x y + a + b

/-- Equation lemma for `dualObj`. -/
theorem dualObj_eq (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ)
    (p : M → ℝ) (q : N → ℝ) (a b : ℝ) :
    dualObj G x y p q a b =
      (∑ i, p i) * G.payoff₁ x y + (∑ j, q j) * G.payoff₂ x y + a + b := by
  rw [dualObj]

/-- Feasibility of `(p, q, a, b)` in the dual LP `Dual(x, y)` on active sets `I, J`
(`main.tex:228–243`), extending `p` and `q` by `0` outside `I` and `J`. -/
@[nolint defsWithUnderscore]
def DualFeasibleOn (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ)
    (I : Set M) (J : Set N) (p : M → ℝ) (q : N → ℝ) (a b : ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
    (∀ i, i ∉ I → p i = 0) ∧ (∀ j, j ∉ J → q j = 0) ∧
    (∑ i, p i) + (∑ j, q j) = 1 ∧
    (∀ k : M, a ≤ ∑ i, (-(G.A *ᵥ y) k) * p i + ∑ j, (-(G.B *ᵥ y) k + G.B k j) * q j) ∧
    (∀ l : N, b ≤ ∑ j, (-(x ᵥ* G.B) l) * q j + ∑ i, (-(x ᵥ* G.A) l + G.A i l) * p i)

/-- Unfolding characterization of `DualFeasibleOn`. -/
theorem dualFeasibleOn_iff {G : BimatrixGame M N} {x : M → ℝ} {y : N → ℝ}
    {I : Set M} {J : Set N} {p : M → ℝ} {q : N → ℝ} {a b : ℝ} :
    DualFeasibleOn G x y I J p q a b ↔
      (∀ i, 0 ≤ p i) ∧ (∀ j, 0 ≤ q j) ∧
        (∀ i, i ∉ I → p i = 0) ∧ (∀ j, j ∉ J → q j = 0) ∧
        (∑ i, p i) + (∑ j, q j) = 1 ∧
        (∀ k : M, a ≤ ∑ i, (-(G.A *ᵥ y) k) * p i + ∑ j, (-(G.B *ᵥ y) k + G.B k j) * q j) ∧
        (∀ l : N, b ≤ ∑ j, (-(x ᵥ* G.B) l) * q j + ∑ i, (-(x ᵥ* G.A) l + G.A i l) * p i) :=
  Iff.rfl

/-- Feasibility in the exact Tsaknakis–Spirakis dual LP `Dual(x, y)` (`main.tex:228–243`). -/
@[nolint defsWithUnderscore]
def DualFeasible (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ)
    (p : M → ℝ) (q : N → ℝ) (a b : ℝ) : Prop :=
  DualFeasibleOn G x y {i | G.IsPureBestResponse₁ y i} {j | G.IsPureBestResponse₂ x j} p q a b

/-- Unfolding characterization of `DualFeasible`. -/
theorem dualFeasible_iff {G : BimatrixGame M N} {x : M → ℝ} {y : N → ℝ}
    {p : M → ℝ} {q : N → ℝ} {a b : ℝ} :
    DualFeasible G x y p q a b ↔
      DualFeasibleOn G x y
        {i | G.IsPureBestResponse₁ y i} {j | G.IsPureBestResponse₂ x j} p q a b :=
  Iff.rfl

/-- Optimality of `(x', y', γ)` for `Primal(x, y)`. -/
@[nolint defsWithUnderscore]
def IsPrimalOptimal (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ)
    (x' : M → ℝ) (y' : N → ℝ) (γ : ℝ) : Prop :=
  PrimalFeasible G x y x' y' γ ∧
    ∀ x'' y'' γ'', PrimalFeasible G x y x'' y'' γ'' → γ ≤ γ''

/-- Unfolding characterization of `IsPrimalOptimal`. -/
theorem isPrimalOptimal_iff {G : BimatrixGame M N} {x : M → ℝ} {y : N → ℝ}
    {x' : M → ℝ} {y' : N → ℝ} {γ : ℝ} :
    IsPrimalOptimal G x y x' y' γ ↔
      PrimalFeasible G x y x' y' γ ∧
        ∀ x'' y'' γ'', PrimalFeasible G x y x'' y'' γ'' → γ ≤ γ'' :=
  Iff.rfl

/-- Optimality of `(p, q, a, b)` for `Dual(x, y)`. -/
@[nolint defsWithUnderscore]
def IsDualOptimal (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ)
    (p : M → ℝ) (q : N → ℝ) (a b : ℝ) : Prop :=
  DualFeasible G x y p q a b ∧
    ∀ p' q' a' b', DualFeasible G x y p' q' a' b' →
      dualObj G x y p' q' a' b' ≤ dualObj G x y p q a b

/-- Unfolding characterization of `IsDualOptimal`. -/
theorem isDualOptimal_iff {G : BimatrixGame M N} {x : M → ℝ} {y : N → ℝ}
    {p : M → ℝ} {q : N → ℝ} {a b : ℝ} :
    IsDualOptimal G x y p q a b ↔
      DualFeasible G x y p q a b ∧
        ∀ p' q' a' b', DualFeasible G x y p' q' a' b' →
          dualObj G x y p' q' a' b' ≤ dualObj G x y p q a b :=
  Iff.rfl

variable [Nonempty M] [Nonempty N]

/-- A strategy profile `(x_s, y_s)` is *`δ`-stationary* (`main.tex:201, 219, 301`) if it is a
mixed strategy profile such that every feasible solution `(x', y', γ)` of `Primal(x_s, y_s)`
satisfies `g(x_s, y_s) ≤ γ + δ`. -/
@[nolint defsWithUnderscore]
def IsDeltaStationary (G : BimatrixGame M N) (δ : ℝ) (x_s : M → ℝ) (y_s : N → ℝ) : Prop :=
  IsMixedStrategy x_s ∧ IsMixedStrategy y_s ∧
    ∀ x' y' γ, PrimalFeasible G x_s y_s x' y' γ → maxRegret G x_s y_s ≤ γ + δ

/-- Unfolding characterization of `IsDeltaStationary`. -/
theorem isDeltaStationary_iff {G : BimatrixGame M N} {δ : ℝ} {x_s : M → ℝ} {y_s : N → ℝ} :
    IsDeltaStationary G δ x_s y_s ↔
      IsMixedStrategy x_s ∧ IsMixedStrategy y_s ∧
        ∀ x' y' γ, PrimalFeasible G x_s y_s x' y' γ → maxRegret G x_s y_s ≤ γ + δ :=
  Iff.rfl

/-- Packaged stationary/dual certificate for a normalized bimatrix game `G`: a profile `(x_s, y_s)`,
dual strategies `(w, z)`, and weight `P ∈ [0, 1]` satisfying the fundamental stationary-point
regret bound of Lemma `lem:stationary-bound` (`main.tex:290–298`) and `ρ`-approximate
best-response guarantees `reg_r(w, y_s) ≤ ρ`, `reg_c(x_s, z) ≤ ρ`. Exact `δ`-stationary points
with optimal dual solutions satisfy this with `ρ = 0`. -/
structure StationaryDualData (G : BimatrixGame M N) (δ ρ : ℝ) where
  /-- Primal (stationary) row strategy `x_s`. -/
  x_s : M → ℝ
  /-- Primal (stationary) column strategy `y_s`. -/
  y_s : N → ℝ
  /-- Dual row strategy `w`. -/
  w : M → ℝ
  /-- Dual column strategy `z`. -/
  z : N → ℝ
  /-- Dual row weight `P ∈ [0, 1]`. -/
  P : ℝ
  /-- `x_s` is a mixed strategy. -/
  hx_s : IsMixedStrategy x_s
  /-- `y_s` is a mixed strategy. -/
  hy_s : IsMixedStrategy y_s
  /-- `w` is a mixed strategy. -/
  hw : IsMixedStrategy w
  /-- `z` is a mixed strategy. -/
  hz : IsMixedStrategy z
  /-- `0 ≤ P`. -/
  hP0 : 0 ≤ P
  /-- `P ≤ 1`. -/
  hP1 : P ≤ 1
  /-- `w` is a `ρ`-approximate best response to `y_s`. -/
  hw_br : rowRegret G w y_s ≤ ρ
  /-- `z` is a `ρ`-approximate best response to `x_s`. -/
  hz_br : colRegret G x_s z ≤ ρ
  /-- Lemma `lem:stationary-bound` inequality for all mixed profiles `(x', y')`. -/
  bound : ∀ x' y', IsMixedStrategy x' → IsMixedStrategy y' →
    maxRegret G x_s y_s ≤
      P * (G.payoff₁ w y' - G.payoff₁ x' y_s - G.payoff₁ x_s y' + G.payoff₁ x_s y_s) +
      (1 - P) * (G.payoff₂ x' z - G.payoff₂ x' y_s - G.payoff₂ x_s y' + G.payoff₂ x_s y_s) + δ

attribute [nolint defsWithUnderscore] StationaryDualData.x_s StationaryDualData.y_s
  StationaryDualData.w StationaryDualData.z StationaryDualData.P

/-- Swapping the two players transforms `StationaryDualData G δ ρ` into
`StationaryDualData G.swap δ ρ` with weight `1 - P`. -/
@[nolint defsWithUnderscore]
def StationaryDualData.swap {G : BimatrixGame M N} {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) : StationaryDualData G.swap δ ρ where
  x_s := D.y_s
  y_s := D.x_s
  w := D.z
  z := D.w
  P := 1 - D.P
  hx_s := D.hy_s
  hy_s := D.hx_s
  hw := D.hz
  hz := D.hw
  hP0 := sub_nonneg.2 D.hP1
  hP1 := by linarith [D.hP0]
  hw_br := by simpa only [rowRegret_swap] using D.hz_br
  hz_br := by simpa only [colRegret_swap] using D.hw_br
  bound := fun y' x' hy' hx' => by
    have h := D.bound x' y' hx' hy'
    rw [maxRegret_swap]
    simp only [BimatrixGame.payoff₁_swap, BimatrixGame.payoff₂_swap]
    linarith

/-- `D.swap.x_s = D.y_s`. -/
@[simp]
theorem StationaryDualData.swap_x_s {G : BimatrixGame M N} {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) : D.swap.x_s = D.y_s := by
  rw [StationaryDualData.swap]

/-- `D.swap.y_s = D.x_s`. -/
@[simp]
theorem StationaryDualData.swap_y_s {G : BimatrixGame M N} {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) : D.swap.y_s = D.x_s := by
  rw [StationaryDualData.swap]

/-- `D.swap.w = D.z`. -/
@[simp]
theorem StationaryDualData.swap_w {G : BimatrixGame M N} {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) : D.swap.w = D.z := by
  rw [StationaryDualData.swap]

/-- `D.swap.z = D.w`. -/
@[simp]
theorem StationaryDualData.swap_z {G : BimatrixGame M N} {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) : D.swap.z = D.w := by
  rw [StationaryDualData.swap]

/-- `D.swap.P = 1 - D.P`. -/
@[simp]
theorem StationaryDualData.swap_P {G : BimatrixGame M N} {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) : D.swap.P = 1 - D.P := by
  rw [StationaryDualData.swap]

/-- Monotonicity of `StationaryDualData` in the approximation parameters `(δ, ρ)`. -/
@[nolint defsWithUnderscore]
def StationaryDualData.mono {G : BimatrixGame M N} {δ₁ δ₂ ρ₁ ρ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (hρ : ρ₁ ≤ ρ₂) (D : StationaryDualData G δ₁ ρ₁) :
    StationaryDualData G δ₂ ρ₂ where
  x_s := D.x_s
  y_s := D.y_s
  w := D.w
  z := D.z
  P := D.P
  hx_s := D.hx_s
  hy_s := D.hy_s
  hw := D.hw
  hz := D.hz
  hP0 := D.hP0
  hP1 := D.hP1
  hw_br := D.hw_br.trans hρ
  hz_br := D.hz_br.trans hρ
  bound := fun x' y' hx' hy' => (D.bound x' y' hx' hy').trans (by linarith)

/-- `(D.mono hδ hρ).x_s = D.x_s`. -/
@[simp]
theorem StationaryDualData.mono_x_s {G : BimatrixGame M N} {δ₁ δ₂ ρ₁ ρ₂ : ℝ}
    {hδ : δ₁ ≤ δ₂} {hρ : ρ₁ ≤ ρ₂} (D : StationaryDualData G δ₁ ρ₁) :
    (D.mono hδ hρ).x_s = D.x_s := by
  rw [StationaryDualData.mono]

/-- `(D.mono hδ hρ).y_s = D.y_s`. -/
@[simp]
theorem StationaryDualData.mono_y_s {G : BimatrixGame M N} {δ₁ δ₂ ρ₁ ρ₂ : ℝ}
    {hδ : δ₁ ≤ δ₂} {hρ : ρ₁ ≤ ρ₂} (D : StationaryDualData G δ₁ ρ₁) :
    (D.mono hδ hρ).y_s = D.y_s := by
  rw [StationaryDualData.mono]

/-- `(D.mono hδ hρ).w = D.w`. -/
@[simp]
theorem StationaryDualData.mono_w {G : BimatrixGame M N} {δ₁ δ₂ ρ₁ ρ₂ : ℝ}
    {hδ : δ₁ ≤ δ₂} {hρ : ρ₁ ≤ ρ₂} (D : StationaryDualData G δ₁ ρ₁) :
    (D.mono hδ hρ).w = D.w := by
  rw [StationaryDualData.mono]

/-- `(D.mono hδ hρ).z = D.z`. -/
@[simp]
theorem StationaryDualData.mono_z {G : BimatrixGame M N} {δ₁ δ₂ ρ₁ ρ₂ : ℝ}
    {hδ : δ₁ ≤ δ₂} {hρ : ρ₁ ≤ ρ₂} (D : StationaryDualData G δ₁ ρ₁) :
    (D.mono hδ hρ).z = D.z := by
  rw [StationaryDualData.mono]

end PrimalDualDefs

section Parameters

variable {M N : Type*}

/-- Midpoint column strategy `ŷ = (1/2) y_s + (1/2) z` in Case 4 (`main.tex:389`). -/
@[nolint defsWithUnderscore]
noncomputable def yHat (y_s z : N → ℝ) : N → ℝ :=
  mix (1 / 2) y_s z

/-- Equation lemma for `yHat`. -/
theorem yHat_eq (y_s z : N → ℝ) : yHat y_s z = mix (1 / 2) y_s z := by
  rw [yHat]

/-- `yHat y_s z` is a mixed strategy whenever `y_s` and `z` are. -/
theorem isMixedStrategy_yHat [Fintype N] {y_s z : N → ℝ}
    (hy_s : IsMixedStrategy y_s) (hz : IsMixedStrategy z) :
    IsMixedStrategy (yHat y_s z) :=
  isMixedStrategy_mix (by norm_num) (by norm_num) hy_s hz

/-- Midpoint row strategy `x̂ = (1/2) x_s + (1/2) w` in Case 5 (`main.tex:401`). -/
@[nolint defsWithUnderscore]
noncomputable def xHat (x_s w : M → ℝ) : M → ℝ :=
  mix (1 / 2) x_s w

/-- Equation lemma for `xHat`. -/
theorem xHat_eq (x_s w : M → ℝ) : xHat x_s w = mix (1 / 2) x_s w := by
  rw [xHat]

/-- `xHat x_s w` is a mixed strategy whenever `x_s` and `w` are. -/
theorem isMixedStrategy_xHat [Fintype M] {x_s w : M → ℝ}
    (hx_s : IsMixedStrategy x_s) (hw : IsMixedStrategy w) :
    IsMixedStrategy (xHat x_s w) :=
  isMixedStrategy_mix (by norm_num) (by norm_num) hx_s hw

/-- Mixing weight `p = (2(v_r + t_r) - (μ - λ)) / (2(v_r + t_r))` in Case 4.1 (`main.tex:395`). -/
@[nolint defsWithUnderscore]
noncomputable def pCase41 (lam mu vr tr : ℝ) : ℝ :=
  (2 * (vr + tr) - (mu - lam)) / (2 * (vr + tr))

/-- Equation lemma for `pCase41`. -/
theorem pCase41_eq (lam mu vr tr : ℝ) :
    pCase41 lam mu vr tr = (2 * (vr + tr) - (mu - lam)) / (2 * (vr + tr)) := by
  rw [pCase41]

/-- Mixing weight `q = (1 - μ/2 - t_r) / (1 + μ/2 - λ - t_r)` in Case 4.2 (`main.tex:396`). -/
@[nolint defsWithUnderscore]
noncomputable def qCase42 (lam mu tr : ℝ) : ℝ :=
  (1 - mu / 2 - tr) / (1 + mu / 2 - lam - tr)

/-- Equation lemma for `qCase42`. -/
theorem qCase42_eq (lam mu tr : ℝ) :
    qCase42 lam mu tr = (1 - mu / 2 - tr) / (1 + mu / 2 - lam - tr) := by
  rw [qCase42]

variable [Fintype M] [Fintype N]

/-- Parameter `λ = R(w, z) - R(x_s, z)` (`main.tex:258`). -/
@[nolint defsWithUnderscore]
def lambdaParam (G : BimatrixGame M N) (x_s w : M → ℝ) (z : N → ℝ) : ℝ :=
  G.payoff₁ w z - G.payoff₁ x_s z

/-- Equation lemma for `lambdaParam`. -/
theorem lambdaParam_eq (G : BimatrixGame M N) (x_s w : M → ℝ) (z : N → ℝ) :
    lambdaParam G x_s w z = G.payoff₁ w z - G.payoff₁ x_s z := by
  rw [lambdaParam]

/-- Parameter `μ = C(w, z) - C(w, y_s)` (`main.tex:258`). -/
@[nolint defsWithUnderscore]
def muParam (G : BimatrixGame M N) (w : M → ℝ) (y_s z : N → ℝ) : ℝ :=
  G.payoff₂ w z - G.payoff₂ w y_s

/-- Equation lemma for `muParam`. -/
theorem muParam_eq (G : BimatrixGame M N) (w : M → ℝ) (y_s z : N → ℝ) :
    muParam G w y_s z = G.payoff₂ w z - G.payoff₂ w y_s := by
  rw [muParam]

/-- Swapping the players exchanges `lambdaParam` and `muParam`. -/
@[simp]
theorem lambdaParam_swap (G : BimatrixGame M N) (y_s z : N → ℝ) (w : M → ℝ) :
    lambdaParam G.swap y_s z w = muParam G w y_s z := by
  simp only [lambdaParam, muParam, BimatrixGame.payoff₁_swap]

/-- Swapping the players exchanges `muParam` and `lambdaParam`. -/
@[simp]
theorem muParam_swap (G : BimatrixGame M N) (z : N → ℝ) (x_s w : M → ℝ) :
    muParam G.swap z x_s w = lambdaParam G x_s w z := by
  simp only [lambdaParam, muParam, BimatrixGame.payoff₂_swap]

/-- Parameter `t_r = R(ŵ, ŷ) - R(w, ŷ)` in Case 4 (`main.tex:391`). -/
@[nolint defsWithUnderscore]
noncomputable def tRow (G : BimatrixGame M N) (w wHat : M → ℝ) (y_s z : N → ℝ) : ℝ :=
  G.payoff₁ wHat (yHat y_s z) - G.payoff₁ w (yHat y_s z)

/-- Equation lemma for `tRow`. -/
theorem tRow_eq (G : BimatrixGame M N) (w wHat : M → ℝ) (y_s z : N → ℝ) :
    tRow G w wHat y_s z = G.payoff₁ wHat (yHat y_s z) - G.payoff₁ w (yHat y_s z) := by
  rw [tRow]

/-- Parameter `v_r = R(w, y_s) - R(ŵ, y_s)` in Case 4 (`main.tex:391`). -/
@[nolint defsWithUnderscore]
def vRow (G : BimatrixGame M N) (w wHat : M → ℝ) (y_s : N → ℝ) : ℝ :=
  G.payoff₁ w y_s - G.payoff₁ wHat y_s

/-- Equation lemma for `vRow`. -/
theorem vRow_eq (G : BimatrixGame M N) (w wHat : M → ℝ) (y_s : N → ℝ) :
    vRow G w wHat y_s = G.payoff₁ w y_s - G.payoff₁ wHat y_s := by
  rw [vRow]

/-- Parameter `μ̂ = C(ŵ, z) - C(ŵ, y_s)` in Case 4 (`main.tex:391`). -/
@[nolint defsWithUnderscore]
def muHat (G : BimatrixGame M N) (wHat : M → ℝ) (y_s z : N → ℝ) : ℝ :=
  G.payoff₂ wHat z - G.payoff₂ wHat y_s

/-- Equation lemma for `muHat`. -/
theorem muHat_eq (G : BimatrixGame M N) (wHat : M → ℝ) (y_s z : N → ℝ) :
    muHat G wHat y_s z = G.payoff₂ wHat z - G.payoff₂ wHat y_s := by
  rw [muHat]

/-- Parameter `t_c = C(x̂, ẑ) - C(x̂, z)` in Case 5 (`main.tex:404`). -/
@[nolint defsWithUnderscore]
noncomputable def tCol (G : BimatrixGame M N) (x_s w : M → ℝ) (z zHat : N → ℝ) : ℝ :=
  G.payoff₂ (xHat x_s w) zHat - G.payoff₂ (xHat x_s w) z

/-- Equation lemma for `tCol`. -/
theorem tCol_eq (G : BimatrixGame M N) (x_s w : M → ℝ) (z zHat : N → ℝ) :
    tCol G x_s w z zHat = G.payoff₂ (xHat x_s w) zHat - G.payoff₂ (xHat x_s w) z := by
  rw [tCol]

/-- Parameter `v_c = C(x_s, z) - C(x_s, ẑ)` in Case 5 (`main.tex:405`). -/
@[nolint defsWithUnderscore]
def vCol (G : BimatrixGame M N) (x_s : M → ℝ) (z zHat : N → ℝ) : ℝ :=
  G.payoff₂ x_s z - G.payoff₂ x_s zHat

/-- Equation lemma for `vCol`. -/
theorem vCol_eq (G : BimatrixGame M N) (x_s : M → ℝ) (z zHat : N → ℝ) :
    vCol G x_s z zHat = G.payoff₂ x_s z - G.payoff₂ x_s zHat := by
  rw [vCol]

/-- Parameter `λ̂ = R(w, ẑ) - R(x_s, ẑ)` in Case 5 (`main.tex:406`). -/
@[nolint defsWithUnderscore]
def lambdaHat (G : BimatrixGame M N) (x_s w : M → ℝ) (zHat : N → ℝ) : ℝ :=
  G.payoff₁ w zHat - G.payoff₁ x_s zHat

/-- Equation lemma for `lambdaHat`. -/
theorem lambdaHat_eq (G : BimatrixGame M N) (x_s w : M → ℝ) (zHat : N → ℝ) :
    lambdaHat G x_s w zHat = G.payoff₁ w zHat - G.payoff₁ x_s zHat := by
  rw [lambdaHat]

/-- Swapping converts `tRow` on `G.swap` to `tCol` on `G`. -/
@[simp]
theorem tRow_swap (G : BimatrixGame M N) (z zHat : N → ℝ) (x_s w : M → ℝ) :
    tRow G.swap z zHat x_s w = tCol G x_s w z zHat := by
  simp only [tRow, tCol, yHat, xHat, BimatrixGame.payoff₁_swap]

/-- Swapping converts `vRow` on `G.swap` to `vCol` on `G`. -/
@[simp]
theorem vRow_swap (G : BimatrixGame M N) (z zHat : N → ℝ) (x_s : M → ℝ) :
    vRow G.swap z zHat x_s = vCol G x_s z zHat := by
  simp only [vRow, vCol, BimatrixGame.payoff₁_swap]

/-- Swapping converts `muHat` on `G.swap` to `lambdaHat` on `G`. -/
@[simp]
theorem muHat_swap (G : BimatrixGame M N) (zHat : N → ℝ) (x_s w : M → ℝ) :
    muHat G.swap zHat x_s w = lambdaHat G x_s w zHat := by
  simp only [muHat, lambdaHat, BimatrixGame.payoff₂_swap]

end Parameters

end Papers.arxiv_2204_11525
