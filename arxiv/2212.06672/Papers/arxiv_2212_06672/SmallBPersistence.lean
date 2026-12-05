module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dina A. Grechko, Vladimir N. Belykh, Nikita
   V. Barabash, "Existence of an attractor and Horseshoe in multidimensional H\'{e}non map",
   arXiv:2212.06672, https://arxiv.org/abs/2212.06672. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06672.CharacteristicMultipliers
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Implicit

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-$b$ Periodic-Orbit Persistence and Stability for Multidimensional Hénon Maps

This module formalizes Section 6.2 of Grechko–Belykh–Barabash (`arXiv:2212.06672`) on the
limiting $b = 0$ dynamics and the persistence and spectral stability of structurally stable
$p$-periodic orbits for small coupling $|b|$.

1. **Limiting $b = 0$ dynamics**: nilpotency of the normalized lower shift
   operator `lowerShiftMulVec a` in $n$ steps (`lowerShiftMulVec_iterate_n_eq_zero`), exact
   characteristic polynomial $X^n$ and singleton spectrum $\{0\}$ of `lowerShiftMatrix n a`,
   $\ell^1$ contraction estimate `l1Norm_lowerShiftMulVec_le` and convergence to $0$, and
   reduction of `henonMap n f 0 a` on the invariant $1$-D manifold $\{y = 0\}$ to iterates of $f$.
2. **Period-$p$ cycle shift operator and $b = 0$ iterate spectrum**: the cyclic difference map
   `cycleShift`, injectivity and continuous linear equivalence of its spatial linearization at
   $b = 0$ whenever the $1$-D orbit multiplier $m_x = \prod_{k : \mathrm{Fin}\,p} f'(x_0(k))$
   satisfies $m_x \neq 1$, and exact characteristic polynomial $X^n (X - m_x)$ and spectrum
   $\{0, m_x\}$ of $D(T_0^p)$ at $(x_0(0), 0)$.
3. **Theorem 5**: via the implicit function theorem applied to
   `cycleShift`, whenever $f$ is $C^1$ near the $p$-periodic orbit $\{x_0(k)\}$ and $|m_x| \neq 1$,
   there exists a continuous family of $p$-periodic orbits $b \mapsto O_y(b)$ of
   `henonMap n f b a` near $O_0 = \{(x_0(k), 0)\}$ whose multipliers converge to $\{0, m_x\}$,
   preserving discrete-time hyperbolicity, attraction ($|m_x| < 1$), and saddle structure
   ($1 < |m_x|$) for all sufficiently small $|b|$ (strengthening the prose assumption $m_x \neq 0$
   in `ms.tex` to arbitrary $|m_x| \neq 1$).
4. **Concrete $3$-D ($n = 2$) period-$2$ witnesses**: rational attracting ($m_x = 3/4$) and
   saddle ($m_x = -3$) period-$2$ orbits of the quadratic Hénon map verifying joint hypothesis
   satisfiability.

## Main declarations

- `Papers.arxiv_2212_06672.lowerShiftMulVec_iterate_apply_eq_zero`,
  `Papers.arxiv_2212_06672.lowerShiftMulVec_iterate_n_eq_zero`,
  `Papers.arxiv_2212_06672.henonMap_b_zero_iterate_snd`,
  `Papers.arxiv_2212_06672.l1Norm_lowerShiftMulVec_le`,
  `Papers.arxiv_2212_06672.l1Norm_lowerShiftMulVec_iterate_le`,
  `Papers.arxiv_2212_06672.tendsto_l1Norm_lowerShiftMulVec_iterate`,
  `Papers.arxiv_2212_06672.henonMap_b_zero_invariant_zero`,
  `Papers.arxiv_2212_06672.henonMap_b_zero_iterate_zero`: limiting $b = 0$ dynamics.
- `Papers.arxiv_2212_06672.orbitMultiplier`, `Papers.arxiv_2212_06672.cycleShift`,
  `Papers.arxiv_2212_06672.cycleShiftLinearMap`,
  `Papers.arxiv_2212_06672.cycleShiftContinuousLinearEquiv`,
  `Papers.arxiv_2212_06672.hasStrictFDerivAt_cycleShift_b_zero`,
  `Papers.arxiv_2212_06672.charpoly_orbitProdMatrix_b_zero`,
  `Papers.arxiv_2212_06672.complexifiedSpectrum_fderiv_iterate_henonMap_b_zero`: cycle shift
  invertibility and $b = 0$ iterate spectrum.
- `Papers.arxiv_2212_06672.theorem_5_small_b_persistence_fin`,
  `Papers.arxiv_2212_06672.theorem_5_small_b_persistence`,
  `Papers.arxiv_2212_06672.theorem_5_small_b_persistence_contDiff`: small-$b$ persistence and
  stability of periodic orbits.
- `Papers.arxiv_2212_06672.henon3d_small_b_attracting_period2_witness`,
  `Papers.arxiv_2212_06672.henon3d_small_b_saddle_period2_witness`: 3-D period-2 witnesses.

## Source correspondence

Corresponds to `ms.tex` Section 6.2.

## Formalization Notes

- Section 6.2 of `ms.tex` states that for $L(0, y) = A y$, any initial vector $y$ reaches $0$
  in $(n - 1)$ iterations. In fact, `lowerShiftMulVec a` vanishes identically in $n$ iterations
  (`lowerShiftMulVec_iterate_n_eq_zero`), whereas $(n - 1)$ iterations can still leave coordinate
  $y_{n-1}$ nonzero when $n \ge 2$ and $a_i, y_0 \neq 0$, or leave $y \neq 0$ unchanged at $0$
  iterations when $n = 1$ (`exists_lowerShiftMulVec_iterate_pred_ne_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2212_06672

open Filter Matrix Polynomial Set Topology
open scoped Topology

/-! ### Limiting $b = 0$ dynamics (`sys:H_b=0`) -/

section LimitingBZero

@[simp]
lemma lowerShiftMulVec_zero_vec {n : ℕ} (a : Fin (n - 1) → ℝ) :
    lowerShiftMulVec a 0 = 0 := by
  ext i; rw [lowerShiftMulVec_def]; dsimp only; split_ifs <;> simp

/-- After $k$ applications of `lowerShiftMulVec a`, every coordinate with index `i.val < k`
vanishes. -/
theorem lowerShiftMulVec_iterate_apply_eq_zero {n : ℕ} (a : Fin (n - 1) → ℝ)
    (y : Fin n → ℝ) : ∀ (k : ℕ) (i : Fin n), i.val < k →
    (lowerShiftMulVec a)^[k] y i = 0
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    rw [Function.iterate_succ_apply', lowerShiftMulVec_def]
    dsimp only
    split_ifs with h0
    · rfl
    · have hik : (⟨i.val - 1, by omega⟩ : Fin n).val < k := by dsimp; omega
      have hj := lowerShiftMulVec_iterate_apply_eq_zero a y k ⟨i.val - 1, by omega⟩ hik
      rw [hj, mul_zero]

/-- For $k \ge n$, the $k$-th iterate of `lowerShiftMulVec a` vanishes identically on
`Fin n → ℝ`. -/
theorem lowerShiftMulVec_iterate_eq_zero_of_le {n : ℕ} (a : Fin (n - 1) → ℝ)
    (y : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    (lowerShiftMulVec a)^[k] y = 0 :=
  funext fun i ↦ lowerShiftMulVec_iterate_apply_eq_zero a y k i (i.isLt.trans_le hk)

/-- The $n$-th iterate of `lowerShiftMulVec a` vanishes identically on `Fin n → ℝ`. -/
theorem lowerShiftMulVec_iterate_n_eq_zero {n : ℕ} (a : Fin (n - 1) → ℝ)
    (y : Fin n → ℝ) :
    (lowerShiftMulVec a)^[n] y = 0 :=
  lowerShiftMulVec_iterate_eq_zero_of_le a y le_rfl

/-- Every entry $(i, j)$ of `(lowerShiftMatrix n a) ^ m` with `i.val ≠ j.val + m` is zero. -/
theorem lowerShiftMatrix_pow_apply_eq_zero_of_ne {n : ℕ} (a : Fin (n - 1) → ℝ) :
    ∀ (m : ℕ) (i j : Fin n), i.val ≠ j.val + m →
      ((lowerShiftMatrix n a) ^ m) i j = 0
  | 0, i, j, hij => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs with h
    · exact False.elim (hij (by simp [h]))
    · rfl
  | m + 1, i, j, hij => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : i.val = k.val + m
    · rw [lowerShiftMatrix_def, Matrix.of_apply]
      simp [show k.val ≠ j.val + 1 by omega]
    · rw [lowerShiftMatrix_pow_apply_eq_zero_of_ne a m i k h1, zero_mul]

/-- The $n$-th power of `lowerShiftMatrix n a` is the zero matrix. -/
theorem lowerShiftMatrix_pow_n_eq_zero {n : ℕ} (a : Fin (n - 1) → ℝ) :
    (lowerShiftMatrix n a) ^ n = 0 := by
  ext i j
  exact lowerShiftMatrix_pow_apply_eq_zero_of_ne a n i j (by have := i.isLt; omega)

/-- Every positive power `(lowerShiftMatrix n a) ^ m` ($m \ge 1$) has characteristic polynomial
$X^n$. -/
theorem charpoly_lowerShiftMatrix_pow {n : ℕ} (a : Fin (n - 1) → ℝ) (m : ℕ) [NeZero m] :
    ((lowerShiftMatrix n a) ^ m).charpoly = Polynomial.X ^ n := by
  let Cmat := ((lowerShiftMatrix n a) ^ m).charmatrix
  have hm_pos : 0 < m := NeZero.pos m
  have htri : Cmat.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i.val < j.val := hij
    have hne : i ≠ j := ne_of_lt hij
    have hne_pow : i.val ≠ j.val + m := by omega
    simp [Cmat, Matrix.charmatrix, hne, lowerShiftMatrix_pow_apply_eq_zero_of_ne a m i j hne_pow]
  rw [Matrix.charpoly, Matrix.det_of_isLowerTriangular Cmat htri]
  have hdiag : ∀ i : Fin n, Cmat i i = Polynomial.X := fun i ↦ by
    simp [Cmat, Matrix.charmatrix,
      lowerShiftMatrix_pow_apply_eq_zero_of_ne a m i i (by omega)]
  simp [hdiag]

/-- The normalized lower shift matrix `lowerShiftMatrix n a` has characteristic polynomial
$X^n$. -/
theorem charpoly_lowerShiftMatrix {n : ℕ} (a : Fin (n - 1) → ℝ) :
    (lowerShiftMatrix n a).charpoly = Polynomial.X ^ n := by
  simpa using charpoly_lowerShiftMatrix_pow a 1

/-- For $n \ge 1$, the complexified spectrum of `Matrix.toLin' (lowerShiftMatrix n a)` is
`{0}`. -/
theorem complexifiedSpectrum_toLin'_lowerShiftMatrix {n : ℕ} [NeZero n]
    (a : Fin (n - 1) → ℝ) :
    Dynamics.complexifiedSpectrum (Matrix.toLin' (lowerShiftMatrix n a)) = {(0 : ℂ)} := by
  ext z
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, charpoly_lowerShiftMatrix]
  simp [NeZero.ne n]

/-- For every $n \in \mathbb{N}$, `Matrix.toLin' (lowerShiftMatrix n a)` is discrete-time
attracting. -/
theorem isDiscreteAttracting_toLin'_lowerShiftMatrix {n : ℕ} (a : Fin (n - 1) → ℝ) :
    Dynamics.IsDiscreteAttracting (Matrix.toLin' (lowerShiftMatrix n a)) := by
  by_cases hn : n = 0
  · subst hn
    rw [show Matrix.toLin' (lowerShiftMatrix 0 a) = 0 from by ext v i; exact i.elim0]
    exact Dynamics.isDiscreteAttracting_zero
  · have : NeZero n := ⟨hn⟩
    intro z hz
    rw [complexifiedSpectrum_toLin'_lowerShiftMatrix, Set.mem_singleton_iff] at hz
    simp [hz]

/-- At $b = 0$, the $y$-component of `henonMap n f 0 a p` is `lowerShiftMulVec a p.2`. -/
@[simp]
lemma henonMap_b_zero_snd {n : ℕ} [NeZero n] (f : ℝ → ℝ) (a : Fin (n - 1) → ℝ)
    (p : ℝ × (Fin n → ℝ)) :
    (henonMap n f 0 a p).2 = lowerShiftMulVec a p.2 := by
  rw [henonMap_snd_eq]; simp

/-- At $b = 0$, the $y$-component of `(henonMap n f 0 a)^[k] (x, y)` is
`(lowerShiftMulVec a)^[k] y`. -/
theorem henonMap_b_zero_iterate_snd {n : ℕ} [NeZero n] (f : ℝ → ℝ)
    (a : Fin (n - 1) → ℝ) (x : ℝ) (y : Fin n → ℝ) : ∀ k : ℕ,
    ((henonMap n f 0 a)^[k] (x, y)).2 = (lowerShiftMulVec a)^[k] y
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', henonMap_b_zero_snd,
      henonMap_b_zero_iterate_snd f a x y k]

/-- At $b = 0$, for $k \ge n$, the $y$-component of `(henonMap n f 0 a)^[k] (x, y)` vanishes. -/
theorem henonMap_b_zero_iterate_snd_eq_zero {n : ℕ} [NeZero n] (f : ℝ → ℝ)
    (a : Fin (n - 1) → ℝ) (x : ℝ) (y : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    ((henonMap n f 0 a)^[k] (x, y)).2 = 0 := by
  rw [henonMap_b_zero_iterate_snd, lowerShiftMulVec_iterate_eq_zero_of_le a y hk]

/-- $\ell^1$ contraction bound for `lowerShiftMulVec a`: if `|a i| ≤ aBound` and `0 ≤ aBound`,
then `Dynamics.l1Norm (lowerShiftMulVec a y) ≤ aBound * Dynamics.l1Norm y`. -/
theorem l1Norm_lowerShiftMulVec_le {n : ℕ} {a : Fin (n - 1) → ℝ} {aBound : ℝ}
    (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (y : Fin n → ℝ) :
    Dynamics.l1Norm (lowerShiftMulVec a y) ≤ aBound * Dynamics.l1Norm y := by
  by_cases hn : n = 0
  · subst hn; simp [Dynamics.l1Norm_def]
  · have : NeZero n := ⟨hn⟩
    simpa [henonMap_b_zero_snd] using
      l1Norm_henonMap_snd_le_bound (fun _ ↦ (0 : ℝ)) 0 ha ha_nn (0, y)

/-- Iterated $\ell^1$ contraction bound for `(lowerShiftMulVec a)^[k] y`. -/
theorem l1Norm_lowerShiftMulVec_iterate_le {n : ℕ} {a : Fin (n - 1) → ℝ} {aBound : ℝ}
    (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (y : Fin n → ℝ) : ∀ k : ℕ,
    Dynamics.l1Norm ((lowerShiftMulVec a)^[k] y) ≤ aBound ^ k * Dynamics.l1Norm y
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (l1Norm_lowerShiftMulVec_le ha ha_nn _).trans
      (mul_le_mul_of_nonneg_left (l1Norm_lowerShiftMulVec_iterate_le ha ha_nn y k) ha_nn)

/-- Under `|a i| ≤ aBound < 1` and `0 ≤ aBound`, the $\ell^1$ norm of
`(lowerShiftMulVec a)^[k] y` converges to `0` as `k → ∞`. -/
theorem tendsto_l1Norm_lowerShiftMulVec_iterate {n : ℕ} {a : Fin (n - 1) → ℝ} {aBound : ℝ}
    (ha : ∀ i, |a i| ≤ aBound) (ha_nn : 0 ≤ aBound) (ha1 : aBound < 1) (y : Fin n → ℝ) :
    Tendsto (fun k ↦ Dynamics.l1Norm ((lowerShiftMulVec a)^[k] y)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k ↦ Dynamics.l1Norm_nonneg _) (l1Norm_lowerShiftMulVec_iterate_le ha ha_nn y)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha_nn ha1).mul_const (Dynamics.l1Norm y)

/-- Invariance of the $1$-D line $\{y = 0\}$ at $b = 0$: `henonMap n f 0 a (x, 0) = (f x, 0)`. -/
@[simp]
theorem henonMap_b_zero_invariant_zero {n : ℕ} [NeZero n] (f : ℝ → ℝ)
    (a : Fin (n - 1) → ℝ) (x : ℝ) :
    henonMap n f 0 a (x, 0) = (f x, 0) := by
  ext i <;> simp [henonMap_b_zero_snd]

/-- Iterates on $\{y = 0\}$ at $b = 0$ reduce to the $1$-D map $f$:
`(henonMap n f 0 a)^[k] (x, 0) = (f^[k] x, 0)`. -/
theorem henonMap_b_zero_iterate_zero {n : ℕ} [NeZero n] (f : ℝ → ℝ)
    (a : Fin (n - 1) → ℝ) (x : ℝ) : ∀ k : ℕ,
    (henonMap n f 0 a)^[k] (x, 0) = (f^[k] x, 0)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', henonMap_b_zero_iterate_zero f a x k,
      henonMap_b_zero_invariant_zero, Function.iterate_succ_apply']

/-- Counterexample witnessing that $(n - 1)$ iterations of $L(0, y) = Ay$ need not reach $0$:
for $n = 2$, $a_0 = 1/2$, and $y = (1, 0)$, one iteration leaves $(Ay)_1 = 1/2 \neq 0$. -/
theorem exists_lowerShiftMulVec_iterate_pred_ne_zero :
    let a : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let y : Fin 2 → ℝ := ![1, 0]
    (∀ i, |a i| < (3 / 4 : ℝ)) ∧
      (lowerShiftMulVec a)^[2 - 1] y ≠ 0 := by
  intro a y
  refine ⟨fun i ↦ by norm_num [a], ?_⟩
  intro h0
  have h1 := congrFun h0 1
  simp only [Nat.reduceSub, Function.iterate_one, Pi.zero_apply] at h1
  have h01 : (1 : Fin 2) = ⟨(0 : Fin 1).val + 1, by omega⟩ := rfl
  have hval : lowerShiftMulVec a y 1 = 1 / 2 := by
    rw [h01, lowerShiftMulVec_succ]; simp [a, y]
  linarith

end LimitingBZero

/-! ### Cycle shift operator, linearization, and $b = 0$ iterate spectrum -/

section CycleShiftAndSpectrum

private lemma fin_mod_add_one {p : ℕ} [NeZero p] (m : ℕ) :
    (⟨m % p, Nat.mod_lt m (NeZero.pos p)⟩ : Fin p) + 1 =
      ⟨(m + 1) % p, Nat.mod_lt (m + 1) (NeZero.pos p)⟩ := by
  apply Fin.ext
  change ((m % p) + (1 : Fin p).val) % p = (m + 1) % p
  have h1 : (1 : Fin p).val = 1 % p := rfl
  rw [h1, ← Nat.add_mod]

private lemma fin_mod_zero {p : ℕ} [NeZero p] :
    (⟨p % p, Nat.mod_lt p (NeZero.pos p)⟩ : Fin p) = 0 := by ext; simp

private lemma iterate_eq_orbit_of_forall_succ {α : Type*} {p : ℕ} [NeZero p]
    {T : α → α} {w : Fin p → α} (hw : ∀ k : Fin p, T (w k) = w (k + 1)) :
    ∀ m : ℕ, T^[m] (w 0) = w ⟨m % p, Nat.mod_lt m (NeZero.pos p)⟩
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', iterate_eq_orbit_of_forall_succ hw m, hw, fin_mod_add_one]

private lemma isFixedPt_iterate_of_orbit {α : Type*} {p : ℕ} [NeZero p]
    {T : α → α} {w : Fin p → α} (hw : ∀ k : Fin p, T (w k) = w (k + 1)) :
    Function.IsFixedPt (T^[p]) (w 0) := by
  change T^[p] (w 0) = w 0
  rw [iterate_eq_orbit_of_forall_succ hw p, fin_mod_zero]

/-- The $1$-D periodic orbit multiplier $m_x = \prod_{k : \mathrm{Fin}\,p} f'(x_0(k))$ along a
$p$-periodic orbit `x₀ : Fin p → ℝ`. -/
noncomputable def orbitMultiplier {p : ℕ} (f : ℝ → ℝ) (x₀ : Fin p → ℝ) : ℝ :=
  ∏ k : Fin p, deriv f (x₀ k)

/-- Definitional equality for `orbitMultiplier`. -/
lemma orbitMultiplier_def {p : ℕ} (f : ℝ → ℝ) (x₀ : Fin p → ℝ) :
    orbitMultiplier f x₀ = ∏ k : Fin p, deriv f (x₀ k) := rfl

/-- The $p$-cycle shift residual map sending `(b, u)` to
`k ↦ henonMapFin n f b a (u k) - u (k + 1)`; its zeros are precisely $p$-periodic orbits of
`henonMapFin n f b a`. -/
def cycleShift (n p : ℕ) [NeZero p] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (u : Fin p → (Fin (n + 1) → ℝ)) (k : Fin p) :
    Fin (n + 1) → ℝ :=
  henonMapFin n f b a (u k) - u (k + 1)

/-- Definitional equality for `cycleShift`. -/
lemma cycleShift_def (n p : ℕ) [NeZero p] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (u : Fin p → (Fin (n + 1) → ℝ)) :
    cycleShift n p f b a u = fun k ↦ henonMapFin n f b a (u k) - u (k + 1) := rfl

/-- Evaluation of `cycleShift` at index `k : Fin p`. -/
@[simp]
lemma cycleShift_apply (n p : ℕ) [NeZero p] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (u : Fin p → (Fin (n + 1) → ℝ)) (k : Fin p) :
    cycleShift n p f b a u k = henonMapFin n f b a (u k) - u (k + 1) := rfl

/-- Vanishing of `cycleShift n p f b a u` characterizes `p`-periodic orbits of
`henonMapFin n f b a`. -/
lemma cycleShift_eq_zero_iff (n p : ℕ) [NeZero p] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (u : Fin p → (Fin (n + 1) → ℝ)) :
    cycleShift n p f b a u = 0 ↔ ∀ k : Fin p, henonMapFin n f b a (u k) = u (k + 1) := by
  simp [funext_iff, sub_eq_zero]

/-- At $b = 0$, any periodic orbit `x₀` of `f` yields a zero of `cycleShift n p f 0 a`. -/
lemma cycleShift_b_zero_eq_zero (n p : ℕ) [NeZero n] [NeZero p] {f : ℝ → ℝ}
    (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ} (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1)) :
    cycleShift n p f 0 a (fun k ↦ stateEquiv n (x₀ k, 0)) = 0 := by
  rw [cycleShift_eq_zero_iff]
  intro k; rw [henonMapFin_conj, henonMap_b_zero_invariant_zero, hx₀ k]

/-- The $b = 0$ linearized cycle shift operator
`v ↦ (k ↦ Matrix.toLin' (henonJacobianMatrix n (df k) 0 a) (v k) - v (k + 1))`. -/
def cycleShiftLinearMap (n p : ℕ) [NeZero p] (df : Fin p → ℝ)
    (a : Fin (n - 1) → ℝ) :
    (Fin p → (Fin (n + 1) → ℝ)) →ₗ[ℝ] (Fin p → (Fin (n + 1) → ℝ)) where
  toFun v k := Matrix.toLin' (henonJacobianMatrix n (df k) 0 a) (v k) - v (k + 1)
  map_add' u v := by ext k i; simp only [Pi.add_apply, map_add, Pi.sub_apply]; ring
  map_smul' c v := by
    ext k i; simp only [Pi.smul_apply, map_smul, Pi.sub_apply, RingHom.id_apply, smul_eq_mul]; ring

/-- Definitional equality for `cycleShiftLinearMap`. -/
lemma cycleShiftLinearMap_def (n p : ℕ) [NeZero p] (df : Fin p → ℝ)
    (a : Fin (n - 1) → ℝ) (v : Fin p → (Fin (n + 1) → ℝ)) :
    cycleShiftLinearMap n p df a v =
      fun k ↦ Matrix.toLin' (henonJacobianMatrix n (df k) 0 a) (v k) - v (k + 1) := rfl

/-- Evaluation of `cycleShiftLinearMap` at index `k : Fin p`. -/
@[simp]
lemma cycleShiftLinearMap_apply (n p : ℕ) [NeZero p] (df : Fin p → ℝ)
    (a : Fin (n - 1) → ℝ) (v : Fin p → (Fin (n + 1) → ℝ)) (k : Fin p) :
    cycleShiftLinearMap n p df a v k =
      Matrix.toLin' (henonJacobianMatrix n (df k) 0 a) (v k) - v (k + 1) := rfl

private lemma cycleShiftLinearMap_ker_tail_eq_zero {n p : ℕ} [NeZero n] [NeZero p]
    {df : Fin p → ℝ} {a : Fin (n - 1) → ℝ} {v : Fin p → (Fin (n + 1) → ℝ)}
    (hv : cycleShiftLinearMap n p df a v = 0) :
    ∀ (j : ℕ), 1 ≤ j → ∀ (hj2 : j < n + 1) (k : Fin p), v k ⟨j, hj2⟩ = 0
  | 0, hj1, _, _ => absurd hj1 (by omega)
  | 1, _, hj2, k => by
    have hk := congrFun hv (k - 1)
    simp only [cycleShiftLinearMap_apply, Pi.zero_apply, sub_eq_zero, sub_add_cancel,
      Matrix.toLin'_apply] at hk
    have h1 := congrFun hk 1
    rw [henonJacobianMatrix_mulVec_one, zero_mul] at h1
    have hmk : (⟨1, hj2⟩ : Fin (n + 1)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt hj2])
    rw [hmk, ← h1]
  | j + 2, _, hj2, k => by
    have hk := congrFun hv (k - 1)
    simp only [cycleShiftLinearMap_apply, Pi.zero_apply, sub_eq_zero, sub_add_cancel,
      Matrix.toLin'_apply] at hk
    let i : Fin (n - 1) := ⟨j, by omega⟩
    have hstep := congrFun hk ⟨i.val + 2, by omega⟩
    rw [henonJacobianMatrix_mulVec_add_two] at hstep
    have hij : (⟨j + 2, hj2⟩ : Fin (n + 1)) = ⟨i.val + 2, by omega⟩ := rfl
    have ih := cycleShiftLinearMap_ker_tail_eq_zero hv (j + 1) (by omega) (by omega) (k - 1)
    rw [hij, ← hstep]
    change a i * v (k - 1) ⟨j + 1, by omega⟩ = 0
    rw [ih, mul_zero]

private lemma cycleShiftLinearMap_ker_zero_orbit {n p : ℕ} [NeZero n] [NeZero p]
    {df : Fin p → ℝ} {a : Fin (n - 1) → ℝ} {v : Fin p → (Fin (n + 1) → ℝ)}
    (hv : cycleShiftLinearMap n p df a v = 0) :
    ∀ m : ℕ, v ⟨m % p, Nat.mod_lt m (NeZero.pos p)⟩ 0 =
      (∏ t : Fin m, df ⟨t.val % p, Nat.mod_lt t.val (NeZero.pos p)⟩) * v 0 0
  | 0 => by simp
  | m + 1 => by
    have hp_pos : 0 < p := NeZero.pos p
    let km : Fin p := ⟨m % p, Nat.mod_lt m hp_pos⟩
    have hkm : km + 1 = ⟨(m + 1) % p, Nat.mod_lt (m + 1) hp_pos⟩ := fin_mod_add_one m
    have hk := congrFun hv km
    simp only [cycleShiftLinearMap_apply, Pi.zero_apply, sub_eq_zero, Matrix.toLin'_apply] at hk
    have h0 := congrFun hk 0
    rw [henonJacobianMatrix_mulVec_zero] at h0
    have hsum : (∑ j : Fin n, v km j.succ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j.succ = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
      rw [hj]
      exact cycleShiftLinearMap_ker_tail_eq_zero hv (j.val + 1) (by omega) (by omega) km
    rw [hsum, add_zero] at h0
    rw [← hkm, ← h0, cycleShiftLinearMap_ker_zero_orbit hv m, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    change df km * ((∏ t : Fin m, df ⟨t.val % p, _⟩) * v 0 0) =
      ((∏ t : Fin m, df ⟨t.val % p, _⟩) * df km) * v 0 0
    ring

/-- The $b = 0$ linearized cycle shift operator `cycleShiftLinearMap n p df a` is injective
whenever `∏ k : Fin p, df k ≠ 1`. -/
theorem cycleShiftLinearMap_injective {n p : ℕ} [NeZero n] [NeZero p]
    {df : Fin p → ℝ} (a : Fin (n - 1) → ℝ) (hprod : ∏ k : Fin p, df k ≠ 1) :
    Function.Injective (cycleShiftLinearMap n p df a) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hper := cycleShiftLinearMap_ker_zero_orbit hv p
  rw [fin_mod_zero] at hper
  have hprod_eq :
      (∏ t : Fin p, df ⟨t.val % p, Nat.mod_lt t.val (NeZero.pos p)⟩) =
        ∏ t : Fin p, df t := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    congr 1; ext; exact Nat.mod_eq_of_lt t.isLt
  rw [hprod_eq] at hper
  have hmul : (1 - ∏ t : Fin p, df t) * v 0 0 = 0 := by linarith
  have hv00 : v 0 0 = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hprod.symm)
  ext k r
  refine Fin.cases ?_ (fun i ↦ ?_) r
  · have hkv := cycleShiftLinearMap_ker_zero_orbit hv k.val
    have hmod : (⟨k.val % p, Nat.mod_lt k.val (NeZero.pos p)⟩ : Fin p) = k := by
      ext; exact Nat.mod_eq_of_lt k.isLt
    rw [hmod, hv00, mul_zero] at hkv
    exact hkv
  · have hi : i.succ = ⟨i.val + 1, by omega⟩ := Fin.ext rfl
    rw [hi]
    exact cycleShiftLinearMap_ker_tail_eq_zero hv (i.val + 1) (by omega) (by omega) k

/-- The $b = 0$ linearized cycle shift operator `cycleShiftLinearMap n p df a` is bijective
whenever `∏ k : Fin p, df k ≠ 1`. -/
theorem cycleShiftLinearMap_bijective {n p : ℕ} [NeZero n] [NeZero p]
    {df : Fin p → ℝ} (a : Fin (n - 1) → ℝ) (hprod : ∏ k : Fin p, df k ≠ 1) :
    Function.Bijective (cycleShiftLinearMap n p df a) :=
  have hinj := cycleShiftLinearMap_injective a hprod
  ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Continuous linear equivalence induced by `cycleShiftLinearMap n p df a` whenever
`∏ k : Fin p, df k ≠ 1`. -/
noncomputable def cycleShiftContinuousLinearEquiv {n p : ℕ} [NeZero n] [NeZero p]
    {df : Fin p → ℝ} (a : Fin (n - 1) → ℝ) (hprod : ∏ k : Fin p, df k ≠ 1) :
    (Fin p → (Fin (n + 1) → ℝ)) ≃L[ℝ] (Fin p → (Fin (n + 1) → ℝ)) :=
  (LinearEquiv.ofBijective (cycleShiftLinearMap n p df a)
    (cycleShiftLinearMap_bijective a hprod)).toContinuousLinearEquiv

@[simp]
lemma coe_cycleShiftContinuousLinearEquiv {n p : ℕ} [NeZero n] [NeZero p]
    {df : Fin p → ℝ} (a : Fin (n - 1) → ℝ) (hprod : ∏ k : Fin p, df k ≠ 1) :
    (cycleShiftContinuousLinearEquiv a hprod :
        (Fin p → (Fin (n + 1) → ℝ)) →L[ℝ] (Fin p → (Fin (n + 1) → ℝ))) =
      (cycleShiftLinearMap n p df a).toContinuousLinearMap := by
  ext v k i; rfl

private noncomputable def bShiftVec (n p : ℕ) (x₀ : Fin p → ℝ) :
    Fin p → (Fin (n + 1) → ℝ) :=
  fun k r ↦ if r = 1 then x₀ k else 0

private lemma one_ne_zero_fin {n : ℕ} [NeZero n] : (1 : Fin (n + 1)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; have hn : 0 < n := NeZero.pos n
  simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)] at this

private lemma succ_succ_ne_one_fin {n : ℕ} [NeZero n] (i : Fin (n - 1)) :
    (⟨i.val + 2, by omega⟩ : Fin (n + 1)) ≠ 1 := by
  intro h; have := congrArg Fin.val h; have hn : 0 < n := NeZero.pos n
  simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)] at this

private noncomputable def uncurryCycleShiftDeriv (n p : ℕ) [NeZero p]
    (f : ℝ → ℝ) (a : Fin (n - 1) → ℝ) (x₀ : Fin p → ℝ) :
    (ℝ × (Fin p → (Fin (n + 1) → ℝ))) →L[ℝ] (Fin p → (Fin (n + 1) → ℝ)) :=
  ContinuousLinearMap.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (bShiftVec n p x₀))
    (cycleShiftLinearMap n p (fun k ↦ deriv f (x₀ k)) a).toContinuousLinearMap

private lemma hasStrictFDerivAt_uncurry_cycleShift (n p : ℕ) [NeZero n] [NeZero p]
    {f : ℝ → ℝ} (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hf : ∀ k : Fin p, HasStrictDerivAt f (deriv f (x₀ k)) (x₀ k)) :
    HasStrictFDerivAt
      (fun q : ℝ × (Fin p → (Fin (n + 1) → ℝ)) ↦ cycleShift n p f q.1 a q.2)
      (uncurryCycleShiftDeriv n p f a x₀) (0, fun k ↦ stateEquiv n (x₀ k, 0)) := by
  classical
  let u₀ : Fin p → (Fin (n + 1) → ℝ) := fun k ↦ stateEquiv n (x₀ k, 0)
  let D := uncurryCycleShiftDeriv n p f a x₀
  let proj_b : (ℝ × (Fin p → (Fin (n + 1) → ℝ))) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let proj_u : (ℝ × (Fin p → (Fin (n + 1) → ℝ))) →L[ℝ] (Fin p → (Fin (n + 1) → ℝ)) :=
    ContinuousLinearMap.snd ℝ ℝ _
  let proj_kr (k' : Fin p) (r' : Fin (n + 1)) :
      (ℝ × (Fin p → (Fin (n + 1) → ℝ))) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r').comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin (n + 1) → ℝ) k')).comp proj_u
  refine hasStrictFDerivAt_pi'.mpr fun k ↦ hasStrictFDerivAt_pi'.mpr fun r ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) r
  · have hfn :
        (fun q : ℝ × (Fin p → (Fin (n + 1) → ℝ)) ↦ cycleShift n p f q.1 a q.2 k 0) =
          fun q ↦ f (q.2 k 0) + (∑ j : Fin n, q.2 k j.succ) - q.2 (k + 1) 0 := by
      ext q; simp [cycleShift_apply, henonMapFin_zero]
    rw [hfn]
    have hk0 : u₀ k 0 = x₀ k := by simp [u₀]
    have hcomp : HasStrictFDerivAt (fun q : ℝ × (Fin p → (Fin (n + 1) → ℝ)) ↦ f (q.2 k 0))
        ((deriv f (x₀ k)) • proj_kr k 0) (0, u₀) :=
      (by simpa [proj_kr, proj_u, hk0] using hf k :
        HasStrictDerivAt f (deriv f (proj_kr k 0 (0, u₀)))
          (proj_kr k 0 (0, u₀))).comp_hasStrictFDerivAt (0, u₀) (proj_kr k 0).hasStrictFDerivAt
    have hsum : HasStrictFDerivAt
        (fun q : ℝ × (Fin p → (Fin (n + 1) → ℝ)) ↦ ∑ j : Fin n, q.2 k j.succ)
        (∑ j : Fin n, proj_kr k j.succ) (0, u₀) :=
      HasStrictFDerivAt.fun_sum fun j _ ↦ (proj_kr k j.succ).hasStrictFDerivAt
    have hder : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin (n + 1))).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin (n + 1) → ℝ) k).comp D)) =
        (deriv f (x₀ k)) • proj_kr k 0 + (∑ j : Fin n, proj_kr k j.succ) - proj_kr (k + 1) 0 := by
      apply ContinuousLinearMap.ext; rintro ⟨db, v⟩; change D (db, v) k 0 = _
      simp [D, uncurryCycleShiftDeriv, bShiftVec, one_ne_zero_fin.symm,
        henonJacobianMatrix_mulVec_zero, proj_kr, proj_u]
    rw [hder]
    exact (hcomp.fun_add hsum).fun_sub (proj_kr (k + 1) 0).hasStrictFDerivAt
  · by_cases hi : i = 0
    · subst hi
      have h1 : (0 : Fin n).succ = (1 : Fin (n + 1)) := by
        ext; simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ (NeZero.pos n))]
      have hfn :
          (fun q : ℝ × (Fin p → (Fin (n + 1) → ℝ)) ↦
              cycleShift n p f q.1 a q.2 k (0 : Fin n).succ) =
            fun q ↦ q.1 * q.2 k 0 - q.2 (k + 1) 1 := by
        ext q; rw [h1]; simp [cycleShift_apply, henonMapFin_one]
      rw [hfn]
      have hder :
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin n).succ).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin (n + 1) → ℝ) k).comp D)) =
            proj_b (0, u₀) • proj_kr k 0 + (proj_kr k 0) (0, u₀) • proj_b -
              proj_kr (k + 1) 1 := by
        apply ContinuousLinearMap.ext; rintro ⟨db, v⟩; change D (db, v) k (0 : Fin n).succ = _
        simp [D, uncurryCycleShiftDeriv, bShiftVec, h1, henonJacobianMatrix_mulVec_one,
          proj_b, proj_kr, proj_u, u₀]; ring
      rw [hder]
      exact ((proj_b.hasStrictFDerivAt (x := (0, u₀))).fun_mul
        ((proj_kr k 0).hasStrictFDerivAt (x := (0, u₀)))).fun_sub
        (proj_kr (k + 1) 1).hasStrictFDerivAt
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
      let i' : Fin (n - 1) := ⟨i.val - 1, by omega⟩
      have hik : i.succ = ⟨i'.val + 2, by omega⟩ := by
        apply Fin.ext; change i.val + 1 = (i.val - 1) + 2; omega
      have hfn :
          (fun q : ℝ × (Fin p → (Fin (n + 1) → ℝ)) ↦ cycleShift n p f q.1 a q.2 k i.succ) =
            fun q ↦ a i' * q.2 k ⟨i'.val + 1, by omega⟩ - q.2 (k + 1) i.succ := by
        ext q; rw [hik, cycleShift_apply, Pi.sub_apply, henonMapFin_succ_succ]
      rw [hfn]
      have hder :
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i.succ).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ Fin (n + 1) → ℝ) k).comp D)) =
            a i' • proj_kr k ⟨i'.val + 1, by omega⟩ - proj_kr (k + 1) i.succ := by
        apply ContinuousLinearMap.ext; rintro ⟨db, v⟩; change D (db, v) k i.succ = _
        simp [D, uncurryCycleShiftDeriv, bShiftVec, hik, succ_succ_ne_one_fin i',
          henonJacobianMatrix_mulVec_add_two, proj_kr, proj_u]
      rw [hder]
      exact (((proj_kr k ⟨i'.val + 1, by omega⟩).hasStrictFDerivAt
        (x := (0, u₀))).const_smul (a i')).fun_sub (proj_kr (k + 1) i.succ).hasStrictFDerivAt

/-- At $b = 0$ and `u₀ k := stateEquiv n (x₀ k, 0)`, the map `u ↦ cycleShift n p f 0 a u` has
strict Fréchet derivative
`(cycleShiftLinearMap n p (fun k ↦ deriv f (x₀ k)) a).toContinuousLinearMap`
(which is a continuous linear equivalence whenever `orbitMultiplier f x₀ ≠ 1`). -/
theorem hasStrictFDerivAt_cycleShift_b_zero {n p : ℕ} [NeZero n] [NeZero p] {f : ℝ → ℝ}
    (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hf : ∀ k : Fin p, HasStrictDerivAt f (deriv f (x₀ k)) (x₀ k)) :
    HasStrictFDerivAt (cycleShift n p f 0 a)
      (cycleShiftLinearMap n p (fun k ↦ deriv f (x₀ k)) a).toContinuousLinearMap
      (fun k ↦ stateEquiv n (x₀ k, 0)) := by
  let u₀ : Fin p → (Fin (n + 1) → ℝ) := fun k ↦ stateEquiv n (x₀ k, 0)
  let emb : (Fin p → (Fin (n + 1) → ℝ)) →L[ℝ] (ℝ × (Fin p → (Fin (n + 1) → ℝ))) :=
    ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ (Fin p → (Fin (n + 1) → ℝ)))
  have hcomp := (hasStrictFDerivAt_uncurry_cycleShift n p a hf).comp u₀
    ((hasStrictFDerivAt_const (0 : ℝ) u₀).prodMk (hasStrictFDerivAt_id u₀) :
      HasStrictFDerivAt (fun u ↦ ((0 : ℝ), u)) emb u₀)
  have hder : (uncurryCycleShiftDeriv n p f a x₀).comp emb =
      (cycleShiftLinearMap n p (fun k ↦ deriv f (x₀ k)) a).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro v; ext k r; simp [emb, uncurryCycleShiftDeriv]
  rw [hder] at hcomp; exact hcomp

/-- Product of Jacobi matrices along a finite sequence of points `w : Fin p → (Fin (n + 1) → ℝ)`
for `m` steps of `henonMapFin n f b a`. -/
noncomputable def orbitProdMatrix (n p : ℕ) [NeZero p] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (w : Fin p → (Fin (n + 1) → ℝ)) :
    ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  | 0 => 1
  | m + 1 =>
    henonJacobianMatrix n (deriv f (w ⟨m % p, Nat.mod_lt m (NeZero.pos p)⟩ 0)) b a *
      orbitProdMatrix n p f b a w m

@[simp]
lemma orbitProdMatrix_zero (n p : ℕ) [NeZero p] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (w : Fin p → (Fin (n + 1) → ℝ)) :
    orbitProdMatrix n p f b a w 0 = 1 := rfl

@[simp]
lemma orbitProdMatrix_succ (n p : ℕ) [NeZero p] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (w : Fin p → (Fin (n + 1) → ℝ)) (m : ℕ) :
    orbitProdMatrix n p f b a w (m + 1) =
      henonJacobianMatrix n (deriv f (w ⟨m % p, Nat.mod_lt m (NeZero.pos p)⟩ 0)) b a *
        orbitProdMatrix n p f b a w m := rfl

/-- Chain rule along a `p`-periodic orbit `w` of `henonMapFin n f b a`: the `m`-th iterate has
Fréchet derivative `Matrix.toLin' (orbitProdMatrix n p f b a w m)` at `w 0`. -/
theorem hasFDerivAt_iterate_henonMapFin_of_orbit {n p : ℕ} [NeZero n] [NeZero p] {f : ℝ → ℝ}
    {b : ℝ} {a : Fin (n - 1) → ℝ} {w : Fin p → (Fin (n + 1) → ℝ)}
    (hw : ∀ k : Fin p, henonMapFin n f b a (w k) = w (k + 1))
    (hf : ∀ k : Fin p, HasDerivAt f (deriv f (w k 0)) (w k 0)) :
    ∀ m : ℕ, HasFDerivAt ((henonMapFin n f b a)^[m])
      (Matrix.toLin' (orbitProdMatrix n p f b a w m)).toContinuousLinearMap (w 0)
  | 0 => by
    have hid : (Matrix.toLin' (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ) := by
      apply ContinuousLinearMap.ext; intro v; simp [Matrix.toLin'_one]
    rw [orbitProdMatrix_zero, hid]; exact hasFDerivAt_id (w 0)
  | m + 1 => by
    have hiter : (henonMapFin n f b a)^[m] (w 0) = w ⟨m % p, Nat.mod_lt m (NeZero.pos p)⟩ :=
      iterate_eq_orbit_of_forall_succ hw m
    have hstep := hasFDerivAt_henonMapFin (b := b) (a := a)
      (hf ⟨m % p, Nat.mod_lt m (NeZero.pos p)⟩)
    have hcomp := (hiter ▸ hstep).comp (w 0) (hasFDerivAt_iterate_henonMapFin_of_orbit hw hf m)
    have hder :
        (Matrix.toLin'
            (henonJacobianMatrix n (deriv f ((henonMapFin n f b a)^[m] (w 0) 0)) b a)
          ).toContinuousLinearMap.comp
          (Matrix.toLin' (orbitProdMatrix n p f b a w m)).toContinuousLinearMap =
          (Matrix.toLin' (orbitProdMatrix n p f b a w (m + 1))).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext; intro v
      simp [orbitProdMatrix_succ, Matrix.toLin'_mul, hiter]
    rw [Function.iterate_succ', ← hder]; exact hcomp

/-- Coordinate Jacobian matrix of `(henonMapFin n f b a)^[p]` at `w 0` along a `p`-periodic
orbit `w`. -/
theorem jacobianMatrix_iterate_henonMapFin_of_orbit {n p : ℕ} [NeZero n] [NeZero p] {f : ℝ → ℝ}
    {b : ℝ} {a : Fin (n - 1) → ℝ} {w : Fin p → (Fin (n + 1) → ℝ)}
    (hw : ∀ k : Fin p, henonMapFin n f b a (w k) = w (k + 1))
    (hf : ∀ k : Fin p, HasDerivAt f (deriv f (w k 0)) (w k 0)) :
    Dynamics.jacobianMatrix ((henonMapFin n f b a)^[p]) (w 0) =
      orbitProdMatrix n p f b a w p :=
  Dynamics.jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_iterate_henonMapFin_of_orbit hw hf p)

private lemma orbitProdMatrix_b_zero_block {n p : ℕ} [NeZero n] [NeZero p] (f : ℝ → ℝ)
    (a : Fin (n - 1) → ℝ) (x₀ : Fin p → ℝ) :
    let u₀ : Fin p → (Fin (n + 1) → ℝ) := fun k ↦ stateEquiv n (x₀ k, 0)
    ∀ m : ℕ,
      orbitProdMatrix n p f 0 a u₀ m 0 0 =
        ∏ t : Fin m, deriv f (x₀ ⟨t.val % p, Nat.mod_lt t.val (NeZero.pos p)⟩) ∧
      (∀ i : Fin n, orbitProdMatrix n p f 0 a u₀ m i.succ 0 = 0) ∧
      (∀ i j : Fin n,
        orbitProdMatrix n p f 0 a u₀ m i.succ j.succ = ((lowerShiftMatrix n a) ^ m) i j) := by
  intro u₀ m
  induction m with
  | zero => refine ⟨by simp, fun i ↦ ?_, fun i j ↦ ?_⟩ <;> simp [Matrix.one_apply]
  | succ m ih =>
    rcases ih with ⟨ih00, ihs0, ihss⟩
    let km : Fin p := ⟨m % p, Nat.mod_lt m (NeZero.pos p)⟩
    have hkm0 : u₀ km 0 = x₀ km := by simp [u₀]
    refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · rw [orbitProdMatrix_succ, Matrix.mul_apply, Fin.sum_univ_succ]
      have htail :
          (∑ k : Fin n,
            henonJacobianMatrix n (deriv f (u₀ km 0)) 0 a 0 k.succ *
              orbitProdMatrix n p f 0 a u₀ m k.succ 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [ihs0 k, mul_zero]
      rw [htail, add_zero, henonJacobianMatrix_zero_zero, ih00, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hkm0]
      change deriv f (x₀ km) * (∏ t : Fin m, deriv f (x₀ ⟨t.val % p, _⟩)) =
        (∏ t : Fin m, deriv f (x₀ ⟨t.val % p, _⟩)) * deriv f (x₀ km)
      ring
    · rw [orbitProdMatrix_succ, Matrix.mul_apply, Fin.sum_univ_succ,
        henonJacobianMatrix_succ_zero]
      simp only [ite_self, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [ihs0 k, mul_zero]
    · rw [orbitProdMatrix_succ, Matrix.mul_apply, Fin.sum_univ_succ,
        henonJacobianMatrix_succ_zero]
      simp only [ite_self, zero_mul, zero_add]
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [henonJacobianMatrix_succ_succ, ihss k j]

private noncomputable def unitSumFinEquiv (n : ℕ) : (Unit ⊕ Fin n) ≃ Fin (n + 1) where
  toFun
    | Sum.inl () => 0
    | Sum.inr i => i.succ
  invFun k := Fin.cases (Sum.inl ()) Sum.inr k
  left_inv x := by rcases x with ⟨⟩ | i <;> simp
  right_inv k := Fin.cases (by simp) (fun i ↦ by simp) k

/-- At $b = 0$ and `u₀ k = stateEquiv n (x₀ k, 0)`, the characteristic polynomial of the $p$-step
product matrix `orbitProdMatrix n p f 0 a u₀ p` is `X ^ n * (X - C (orbitMultiplier f x₀))`. -/
theorem charpoly_orbitProdMatrix_b_zero (n p : ℕ) [NeZero n] [NeZero p] (f : ℝ → ℝ)
    (a : Fin (n - 1) → ℝ) (x₀ : Fin p → ℝ) :
    (orbitProdMatrix n p f 0 a (fun k ↦ stateEquiv n (x₀ k, 0)) p).charpoly =
      Polynomial.X ^ n * (Polynomial.X - Polynomial.C (orbitMultiplier f x₀)) := by
  let P := orbitProdMatrix n p f 0 a (fun k ↦ stateEquiv n (x₀ k, 0)) p
  have hblk := orbitProdMatrix_b_zero_block f a x₀ p
  have hm_eq :
      (∏ t : Fin p, deriv f (x₀ ⟨t.val % p, Nat.mod_lt t.val (NeZero.pos p)⟩)) =
        orbitMultiplier f x₀ := by
    rw [orbitMultiplier_def]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    congr 2; ext; exact Nat.mod_eq_of_lt t.isLt
  have hP00 : P 0 0 = orbitMultiplier f x₀ := hblk.1.trans hm_eq
  let e := unitSumFinEquiv n
  let P' := P.submatrix e e
  have hreindex : P.charpoly = P'.charpoly := by
    simpa [P', Matrix.reindex_apply] using (Matrix.charpoly_reindex e.symm P).symm
  let A : Matrix Unit Unit ℝ := fun _ _ ↦ orbitMultiplier f x₀
  let B : Matrix Unit (Fin n) ℝ := fun _ j ↦ P 0 j.succ
  let D : Matrix (Fin n) (Fin n) ℝ := (lowerShiftMatrix n a) ^ p
  have hP' : P' = Matrix.fromBlocks A B 0 D := by
    ext r s
    rcases r with ⟨⟩ | i <;> rcases s with ⟨⟩ | j <;>
      dsimp only [P', Matrix.submatrix_apply, e, unitSumFinEquiv]
    · rw [Matrix.fromBlocks_apply₁₁]; exact hP00
    · rw [Matrix.fromBlocks_apply₁₂]; rfl
    · rw [Matrix.fromBlocks_apply₂₁]; exact hblk.2.1 i
    · rw [Matrix.fromBlocks_apply₂₂]; exact hblk.2.2 i j
  have hcharA : A.charpoly = Polynomial.X - Polynomial.C (orbitMultiplier f x₀) := by
    rw [Matrix.charpoly, Matrix.det_unique]
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      ↓reduceIte, A]
    rfl
  rw [hreindex, hP', Matrix.charpoly_fromBlocks_zero₂₁, hcharA,
    charpoly_lowerShiftMatrix_pow a p, mul_comm]

private lemma orbit_b_zero_fin {n p : ℕ} [NeZero n] [NeZero p] {f : ℝ → ℝ}
    (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ} (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1)) :
    ∀ k : Fin p, henonMapFin n f 0 a (stateEquiv n (x₀ k, 0)) = stateEquiv n (x₀ (k + 1), 0) :=
  fun k ↦ by rw [henonMapFin_conj, henonMap_b_zero_invariant_zero, hx₀ k]

/-- At $b = 0$, the complexified spectrum of `fderiv ℝ ((henonMapFin n f 0 a)^[p]) (u₀ 0)` is
`{0, (orbitMultiplier f x₀ : ℂ)}`. -/
theorem complexifiedSpectrum_fderiv_iterate_henonMapFin_b_zero {n p : ℕ} [NeZero n] [NeZero p]
    {f : ℝ → ℝ} (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1))
    (hf : ∀ k : Fin p, HasDerivAt f (deriv f (x₀ k)) (x₀ k)) :
    let u₀ : Fin p → (Fin (n + 1) → ℝ) := fun k ↦ stateEquiv n (x₀ k, 0)
    Dynamics.complexifiedSpectrum
        (fderiv ℝ ((henonMapFin n f 0 a)^[p]) (u₀ 0)).toLinearMap =
      {(0 : ℂ), (orbitMultiplier f x₀ : ℂ)} := by
  intro u₀
  rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix,
    jacobianMatrix_iterate_henonMapFin_of_orbit (orbit_b_zero_fin a hx₀)
      (fun k ↦ by simpa [u₀] using hf k)]
  ext z
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    charpoly_orbitProdMatrix_b_zero]
  simp [NeZero.ne n, sub_eq_zero]

private lemma henonMap_iterate_conj {n : ℕ} [NeZero n] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) (q : ℝ × (Fin n → ℝ)) : ∀ m : ℕ,
    (henonMap n f b a)^[m] q =
      (stateEquiv n).symm ((henonMapFin n f b a)^[m] (stateEquiv n q))
  | 0 => by simp
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      henonMap_iterate_conj f b a q m, henonMapFin_def, LinearEquiv.symm_apply_apply]

private lemma fderiv_iterate_henonMap_conj {n : ℕ} [NeZero n] (f : ℝ → ℝ) (b : ℝ)
    (a : Fin (n - 1) → ℝ) {q : ℝ × (Fin n → ℝ)} {m : ℕ}
    (hdiff : DifferentiableAt ℝ ((henonMapFin n f b a)^[m]) (stateEquiv n q)) :
    DifferentiableAt ℝ ((henonMap n f b a)^[m]) q ∧
      (fderiv ℝ ((henonMap n f b a)^[m]) q).toLinearMap =
        (stateEquiv n).symm.conj
          (fderiv ℝ ((henonMapFin n f b a)^[m]) (stateEquiv n q)).toLinearMap := by
  have heq : (henonMap n f b a)^[m] =
      fun x ↦ (stateContinuousLinearEquiv n).symm
        ((henonMapFin n f b a)^[m] (stateContinuousLinearEquiv n x)) :=
    funext fun x ↦ henonMap_iterate_conj f b a x m
  have hdiff' : DifferentiableAt ℝ ((henonMapFin n f b a)^[m]) (stateContinuousLinearEquiv n q) :=
    hdiff
  have hcomp := (stateContinuousLinearEquiv n).symm.hasFDerivAt.comp q
    (hdiff'.hasFDerivAt.comp q (stateContinuousLinearEquiv n).hasFDerivAt)
  change HasFDerivAt (fun x ↦ (stateContinuousLinearEquiv n).symm
    ((henonMapFin n f b a)^[m] (stateContinuousLinearEquiv n x))) _ q at hcomp
  rw [← heq] at hcomp
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]; apply LinearMap.ext; intro x; rfl

private lemma complexifiedSpectrum_fderiv_iterate_henonMap_eq {n : ℕ} [NeZero n] (f : ℝ → ℝ)
    (b : ℝ) (a : Fin (n - 1) → ℝ) {q : ℝ × (Fin n → ℝ)} {m : ℕ}
    (hdiff : DifferentiableAt ℝ ((henonMapFin n f b a)^[m]) (stateEquiv n q)) :
    Dynamics.complexifiedSpectrum (fderiv ℝ ((henonMap n f b a)^[m]) q).toLinearMap =
      Dynamics.complexifiedSpectrum
        (fderiv ℝ ((henonMapFin n f b a)^[m]) (stateEquiv n q)).toLinearMap := by
  have hconj := (fderiv_iterate_henonMap_conj f b a hdiff).2
  ext z; simp only [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, hconj,
    LinearEquiv.charpoly_conj]

/-- At $b = 0$, the complexified spectrum of `fderiv ℝ ((henonMap n f 0 a)^[p]) (x₀ 0, 0)` is
`{0, (orbitMultiplier f x₀ : ℂ)}`. -/
theorem complexifiedSpectrum_fderiv_iterate_henonMap_b_zero {n p : ℕ} [NeZero n] [NeZero p]
    {f : ℝ → ℝ} (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1))
    (hf : ∀ k : Fin p, HasDerivAt f (deriv f (x₀ k)) (x₀ k)) :
    Dynamics.complexifiedSpectrum
        (fderiv ℝ ((henonMap n f 0 a)^[p]) (x₀ 0, 0)).toLinearMap =
      {(0 : ℂ), (orbitMultiplier f x₀ : ℂ)} := by
  have hdiff := (hasFDerivAt_iterate_henonMapFin_of_orbit (orbit_b_zero_fin a hx₀)
    (fun k ↦ by simpa using hf k) p).differentiableAt
  rw [complexifiedSpectrum_fderiv_iterate_henonMap_eq f 0 a hdiff]
  exact complexifiedSpectrum_fderiv_iterate_henonMapFin_b_zero a hx₀ hf

private lemma b_zero_henonMap_setup {n p : ℕ} [NeZero n] [NeZero p] {f : ℝ → ℝ}
    (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1))
    (hf : ∀ k : Fin p, HasDerivAt f (deriv f (x₀ k)) (x₀ k)) :
    Function.IsFixedPt ((henonMap n f 0 a)^[p]) (x₀ 0, 0) ∧
      DifferentiableAt ℝ ((henonMap n f 0 a)^[p]) (x₀ 0, 0) ∧
      Dynamics.complexifiedSpectrum
          (fderiv ℝ ((henonMap n f 0 a)^[p]) (x₀ 0, 0)).toLinearMap =
        {(0 : ℂ), (orbitMultiplier f x₀ : ℂ)} := by
  have hdiff_fin := (hasFDerivAt_iterate_henonMapFin_of_orbit (orbit_b_zero_fin a hx₀)
    (fun k ↦ by simpa using hf k) p).differentiableAt
  have hw : ∀ k : Fin p, henonMap n f 0 a (x₀ k, 0) = (x₀ (k + 1), 0) := fun k ↦ by
    rw [henonMap_b_zero_invariant_zero, hx₀ k]
  exact ⟨isFixedPt_iterate_of_orbit hw, (fderiv_iterate_henonMap_conj f 0 a hdiff_fin).1,
    complexifiedSpectrum_fderiv_iterate_henonMap_b_zero a hx₀ hf⟩

/-- At $b = 0$, `(x₀ 0, 0)` is a discrete-time hyperbolic fixed point of
`(henonMap n f 0 a)^[p]` iff `|orbitMultiplier f x₀| ≠ 1`. -/
theorem isDiscreteHyperbolicPt_iterate_henonMap_b_zero_iff {n p : ℕ} [NeZero n] [NeZero p]
    {f : ℝ → ℝ} (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1))
    (hf : ∀ k : Fin p, HasDerivAt f (deriv f (x₀ k)) (x₀ k)) :
    Dynamics.IsDiscreteHyperbolicPt ((henonMap n f 0 a)^[p]) (x₀ 0, 0) ↔
      |orbitMultiplier f x₀| ≠ 1 := by
  obtain ⟨hfp, hdiff, hspec⟩ := b_zero_henonMap_setup a hx₀ hf
  rw [Dynamics.isDiscreteHyperbolicPt_iff, Dynamics.isDiscreteHyperbolic_iff, hspec]
  simp [hfp, hdiff, Complex.norm_real, Real.norm_eq_abs]

/-- At $b = 0$, `(x₀ 0, 0)` is a discrete-time attracting fixed point of
`(henonMap n f 0 a)^[p]` iff `|orbitMultiplier f x₀| < 1`. -/
theorem isDiscreteAttractingPt_iterate_henonMap_b_zero_iff {n p : ℕ} [NeZero n] [NeZero p]
    {f : ℝ → ℝ} (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1))
    (hf : ∀ k : Fin p, HasDerivAt f (deriv f (x₀ k)) (x₀ k)) :
    Dynamics.IsDiscreteAttractingPt ((henonMap n f 0 a)^[p]) (x₀ 0, 0) ↔
      |orbitMultiplier f x₀| < 1 := by
  obtain ⟨hfp, hdiff, hspec⟩ := b_zero_henonMap_setup a hx₀ hf
  rw [Dynamics.isDiscreteAttractingPt_iff, Dynamics.isDiscreteAttracting_iff, hspec]
  simp [hfp, hdiff, Complex.norm_real, Real.norm_eq_abs]

/-- At $b = 0$, `(x₀ 0, 0)` is a discrete-time saddle fixed point of
`(henonMap n f 0 a)^[p]` iff `1 < |orbitMultiplier f x₀|`. -/
theorem isDiscreteSaddlePt_iterate_henonMap_b_zero_iff {n p : ℕ} [NeZero n] [NeZero p]
    {f : ℝ → ℝ} (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1))
    (hf : ∀ k : Fin p, HasDerivAt f (deriv f (x₀ k)) (x₀ k)) :
    Dynamics.IsDiscreteSaddlePt ((henonMap n f 0 a)^[p]) (x₀ 0, 0) ↔
      1 < |orbitMultiplier f x₀| := by
  obtain ⟨hfp, hdiff, hspec⟩ := b_zero_henonMap_setup a hx₀ hf
  rw [Dynamics.isDiscreteSaddlePt_iff, Dynamics.isDiscreteSaddle_iff,
    Dynamics.isDiscreteHyperbolic_iff, hspec]
  simp only [hfp, hdiff, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, w, hw, hgt⟩
    rcases hw with rfl | rfl
    · simp at hgt; linarith
    · rwa [Complex.norm_real, Real.norm_eq_abs] at hgt
  · intro hgt
    refine ⟨fun z hz ↦ ?_, ⟨0, Or.inl rfl, by norm_num⟩,
      ⟨(orbitMultiplier f x₀ : ℂ), Or.inr rfl, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩⟩
    rcases hz with rfl | rfl
    · norm_num
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hgt.ne'

end CycleShiftAndSpectrum

/-! ### Implicit function continuation and Theorem 5 (`theorem_b_small`) -/

section SmallBPersistence

private lemma norm_le_sum_abs_of_mem_complexifiedSpectrum {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) {z : ℂ}
    (hz : z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' A)) :
    ‖z‖ ≤ ∑ i : Fin m, ∑ j : Fin m, |A i j| := by
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly] at hz
  have hroot : Polynomial.IsRoot (Matrix.toLin' (A.map (algebraMap ℝ ℂ))).charpoly z := by
    rw [Matrix.charpoly_toLin', Polynomial.IsRoot.def, Matrix.charpoly_map, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hz
  rw [← Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff,
    Submodule.ne_bot_iff] at hroot
  obtain ⟨v, hv_mem, hv_ne⟩ := hroot
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_mem
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun r : Fin m ↦ ‖v r‖)
    Finset.univ_nonempty
  have hv_pos : 0 < ‖v i‖ := by
    by_contra hle
    apply hv_ne; ext r
    exact norm_le_zero_iff.mp ((himax r (Finset.mem_univ r)).trans_eq
      (le_antisymm (not_lt.mp hle) (norm_nonneg _)))
  have hmul := congrFun hv_mem i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmul
  have hbound : ‖z‖ * ‖v i‖ ≤ (∑ j : Fin m, |A i j|) * ‖v i‖ := by
    calc
      ‖z‖ * ‖v i‖ = ‖z * v i‖ := (norm_mul z (v i)).symm
      _ = ‖∑ j : Fin m, ((A i j : ℝ) : ℂ) * v j‖ := by rw [← hmul]; rfl
      _ ≤ ∑ j : Fin m, ‖((A i j : ℝ) : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, |A i j| * ‖v j‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin m, |A i j| * ‖v i‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : Fin m, |A i j|) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
  exact ((mul_le_mul_iff_left₀ hv_pos).mp hbound).trans
    (Finset.single_le_sum (f := fun r : Fin m ↦ ∑ j : Fin m, |A r j|)
      (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))

private lemma continuous_det_scalar_sub_map {m : ℕ} :
    Continuous fun q : Matrix (Fin m) (Fin m) ℝ × ℂ ↦
      (Matrix.scalar (Fin m) q.2 - q.1.map (algebraMap ℝ ℂ)).det := by
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply,
    Complex.coe_algebraMap]
  have h1 : Continuous fun q : Matrix (Fin m) (Fin m) ℝ × ℂ ↦
      if i = j then q.2 else (0 : ℂ) := by
    by_cases h : i = j <;> simp only [h, ↓reduceIte]
    · exact continuous_snd
    · exact continuous_const
  have h2 : Continuous fun q : (Fin m → Fin m → ℝ) × ℂ ↦ ((q.1 i j : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply j).comp
      ((continuous_apply i).comp continuous_fst))
  exact h1.sub h2

private lemma aeval_charpoly_eq_det_scalar_sub {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (z : ℂ) :
    Polynomial.aeval z A.charpoly =
      (Matrix.scalar (Fin m) z - A.map (algebraMap ℝ ℂ)).det := by
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly]

private lemma eventually_complexifiedSpectrum_subset_union_ball {n : ℕ} [NeZero n]
    {M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : Tendsto M (𝓝 0) (𝓝 M₀))
    {m_x : ℝ} (hchar : M₀.charpoly = Polynomial.X ^ n * (Polynomial.X - Polynomial.C m_x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝 (0 : ℝ),
      ∀ z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (M b)),
        dist z 0 < δ ∨ dist z (m_x : ℂ) < δ := by
  let R : ℝ := 1 + ∑ r : Fin (n + 1), ∑ j : Fin (n + 1), |M₀ r j|
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R \ (Metric.ball 0 δ ∪ Metric.ball (m_x : ℂ) δ)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (Metric.isOpen_ball.union Metric.isOpen_ball)
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × ℂ → ℂ := fun q ↦
    (Matrix.scalar (Fin (n + 1)) q.2 - q.1.map (algebraMap ℝ ℂ)).det
  let U : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × ℂ) := {q | F q ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage continuous_det_scalar_sub_map
  have hsub : ({M₀} : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) ×ˢ K ⊆ U := by
    rintro ⟨A, z⟩ ⟨hA, hzK⟩
    rw [Set.mem_singleton_iff] at hA; subst hA
    change (Matrix.scalar (Fin (n + 1)) z - Matrix.map A (algebraMap ℝ ℂ)).det ≠ 0
    rw [← aeval_charpoly_eq_det_scalar_sub, hchar]
    simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap, ne_eq, mul_eq_zero, pow_eq_zero_iff', NeZero.ne n,
      not_false_eq_true, and_true, sub_eq_zero, not_or]
    exact ⟨fun h0 ↦ hzK.2 (Or.inl (by simpa [h0] using hδ)),
      fun hm ↦ hzK.2 (Or.inr (by simpa [hm] using hδ))⟩
  obtain ⟨V, W, hV_open, _, hM₀V, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK_compact hU_open hsub
  let V₁ : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    {A | ∀ r j : Fin (n + 1), |A r j - M₀ r j| < 1 / ((n + 1 : ℝ) ^ 2)}
  have hV₁_open : IsOpen V₁ := by
    have hV₁_eq : V₁ = ⋂ r : Fin (n + 1), ⋂ j : Fin (n + 1),
        {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ |
          |A r j - M₀ r j| < 1 / ((n + 1 : ℝ) ^ 2)} := by ext A; simp [V₁]
    rw [hV₁_eq]
    refine isOpen_iInter_of_finite fun r ↦ isOpen_iInter_of_finite fun j ↦ ?_
    exact isOpen_lt (by fun_prop : Continuous fun A : Fin (n + 1) → Fin (n + 1) → ℝ ↦
      |A r j - M₀ r j|) continuous_const
  have hV₁_mem : V₁ ∈ 𝓝 M₀ := hV₁_open.mem_nhds fun r j ↦ by
    simp only [sub_self, abs_zero, one_div, inv_pos]; positivity
  filter_upwards [hM.eventually_mem (Filter.inter_mem (hV_open.mem_nhds (hM₀V rfl)) hV₁_mem)]
    with b ⟨hbV, hbV₁⟩ z hz
  have hz_le : ‖z‖ ≤ R := by
    have hz1 := norm_le_sum_abs_of_mem_complexifiedSpectrum (M b) hz
    have hsum_le : (∑ r : Fin (n + 1), ∑ j : Fin (n + 1), |M b r j|) ≤
        ∑ r : Fin (n + 1), ∑ j : Fin (n + 1), (|M₀ r j| + 1 / ((n + 1 : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have htri : |M b r j| ≤ |M₀ r j| + |M b r j - M₀ r j| := by
        simpa [sub_eq_add_neg, add_comm] using abs_add_le (M b r j - M₀ r j) (M₀ r j)
      linarith [(hbV₁ r j).le]
    have hconst : (∑ _r : Fin (n + 1), ∑ _j : Fin (n + 1), (1 / ((n + 1 : ℝ) ^ 2))) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]; field_simp
    have hrhs :
        (∑ r : Fin (n + 1), ∑ j : Fin (n + 1), (|M₀ r j| + 1 / ((n + 1 : ℝ) ^ 2))) = R := by
      simp only [Finset.sum_add_distrib, hconst, R]; ring
    exact hz1.trans (hsum_le.trans_eq hrhs)
  by_contra hnot; push Not at hnot
  have hzK : z ∈ K := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz_le,
    by simpa [Metric.mem_ball] using hnot⟩
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly,
    aeval_charpoly_eq_det_scalar_sub] at hz
  exact hVW (Set.mk_mem_prod hbV (hKW hzK)) hz

private lemma continuous_charpoly_eval_real {m : ℕ} (r : ℝ) :
    Continuous fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.charpoly.eval r := by
  simp_rw [Matrix.eval_charpoly]
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  exact continuous_const.sub ((continuous_apply j).comp (continuous_apply i))

private lemma eventually_exists_real_root_near_of_ne_zero {n : ℕ}
    {M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : Tendsto M (𝓝 0) (𝓝 M₀))
    {m_x : ℝ} (hchar : M₀.charpoly = Polynomial.X ^ n * (Polynomial.X - Polynomial.C m_x))
    (hgt : 1 < |m_x|) :
    ∀ᶠ b in 𝓝 (0 : ℝ), ∃ w : ℝ, 1 < |w| ∧
      (w : ℂ) ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (M b)) := by
  let δ : ℝ := min (1 / 2) ((|m_x| - 1) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le : δ ≤ (|m_x| - 1) / 2 := min_le_right _ _
  have hpos_prod : 0 < (m_x - δ) * (m_x + δ) := by
    rcases le_or_gt 0 m_x with hm | hm
    · rw [abs_of_nonneg hm] at hgt hδ_le; exact mul_pos (by linarith) (by linarith)
    · rw [abs_of_neg hm] at hgt hδ_le; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hM₀_neg : M₀.charpoly.eval (m_x - δ) * M₀.charpoly.eval (m_x + δ) < 0 := by
    rw [hchar]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_C]
    have hexp :
        ((m_x - δ) ^ n * (m_x - δ - m_x)) * ((m_x + δ) ^ n * (m_x + δ - m_x)) =
          -(δ ^ 2 * ((m_x - δ) * (m_x + δ)) ^ n) := by rw [mul_pow]; ring
    rw [hexp, neg_lt_zero]
    exact mul_pos (sq_pos_of_pos hδ_pos) (pow_pos hpos_prod n)
  have htend :
      Tendsto (fun b ↦ (M b).charpoly.eval (m_x - δ) * (M b).charpoly.eval (m_x + δ))
        (𝓝 0) (𝓝 (M₀.charpoly.eval (m_x - δ) * M₀.charpoly.eval (m_x + δ))) :=
    (((continuous_charpoly_eval_real (m_x - δ)).continuousAt.tendsto.comp hM).mul
      ((continuous_charpoly_eval_real (m_x + δ)).continuousAt.tendsto.comp hM))
  filter_upwards [htend.eventually (gt_mem_nhds hM₀_neg)] with b hb
  have hcont_eval :
      ContinuousOn (fun t : ℝ ↦ (M b).charpoly.eval t) (Set.Icc (m_x - δ) (m_x + δ)) :=
    (M b).charpoly.continuous.continuousOn
  obtain ⟨w, hw_mem, hw_root⟩ :
      ∃ w ∈ Set.Icc (m_x - δ) (m_x + δ), (M b).charpoly.eval w = 0 := by
    rcases mul_neg_iff.mp hb with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact intermediate_value_Icc' (by linarith) hcont_eval ⟨hn.le, hp.le⟩
    · exact intermediate_value_Icc (by linarith) hcont_eval ⟨hn.le, hp.le⟩
  refine ⟨w, ?_, ?_⟩
  · have hw_dist : |m_x - w| ≤ δ := abs_le.mpr ⟨by linarith [hw_mem.2], by linarith [hw_mem.1]⟩
    linarith [abs_sub_abs_le_abs_sub m_x w]
  · rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
    have haeval : Polynomial.aeval (w : ℂ) (M b).charpoly =
        (((M b).charpoly.eval w : ℝ) : ℂ) := by
      rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap,
        Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    rw [haeval, hw_root, Complex.ofReal_zero]

private lemma one_le_norm_multiset_prod (s : Multiset ℂ) (hs : ∀ r ∈ s, 1 ≤ ‖r‖) :
    1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (hs a (Multiset.mem_cons_self a s))
      (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr))

private lemma eventually_exists_mem_complexifiedSpectrum_norm_lt_one {n : ℕ} [NeZero n]
    {M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : Tendsto M (𝓝 0) (𝓝 M₀))
    (hchar : ∃ m_x : ℝ, M₀.charpoly = Polynomial.X ^ n * (Polynomial.X - Polynomial.C m_x)) :
    ∀ᶠ b in 𝓝 (0 : ℝ), ∃ z ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (M b)), ‖z‖ < 1 := by
  rcases hchar with ⟨m_x, hm_x⟩
  have hdet0 : M₀.det = 0 := by
    have h0 := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) hm_x
    rw [Matrix.eval_charpoly, Matrix.scalar_apply,
      show Matrix.diagonal (fun _ : Fin (n + 1) ↦ (0 : ℝ)) = 0 from by ext i j; simp,
      zero_sub, Matrix.det_neg, Fintype.card_fin] at h0
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (NeZero.ne n), zero_mul, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero,
      one_ne_zero, ne_eq, false_and, false_or] at h0
    exact h0
  have htend : Tendsto (fun b ↦ |(M b).det|) (𝓝 0) (𝓝 |M₀.det|) :=
    ((Continuous.matrix_det continuous_id).abs).continuousAt.tendsto.comp hM
  rw [hdet0, abs_zero] at htend
  filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with b hb_det
  by_contra hnone; push Not at hnone
  let P : Polynomial ℂ := (M b).charpoly.map (algebraMap ℝ ℂ)
  have hP_monic : P.Monic := (Matrix.charpoly_monic (M b)).map (algebraMap ℝ ℂ)
  have heval0 : P.eval 0 = ((-1 : ℂ) ^ (n + 1)) * (M b).det := by
    dsimp only [P]; rw [← Matrix.charpoly_map, Matrix.eval_charpoly]
    rw [show Matrix.scalar (Fin (n + 1)) (0 : ℂ) = 0 from by ext i j; simp, zero_sub,
      Matrix.det_neg, Fintype.card_fin,
      show (M b).map (algebraMap ℝ ℂ) = (algebraMap ℝ ℂ).mapMatrix (M b) from rfl,
      ← RingHom.map_det]
    simp
  have hnorm_eval0 : ‖P.eval 0‖ < 1 := by
    rw [heval0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs]; exact hb_det
  have hle_prod : 1 ≤ ‖(P.roots.map (fun r ↦ (0 : ℂ) - r)).prod‖ := by
    refine one_le_norm_multiset_prod _ fun x hx ↦ ?_
    rcases Multiset.mem_map.mp hx with ⟨r, hr_mem, rfl⟩
    have hr_spec : r ∈ Dynamics.complexifiedSpectrum (Matrix.toLin' (M b)) := by
      rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly]
      simpa [P, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using
        Polynomial.isRoot_of_mem_roots hr_mem
    simpa [norm_neg] using hnone r hr_spec
  rw [← (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP_monic 0] at hle_prod; linarith

private lemma henonMap_conj_setup {n p : ℕ} [NeZero n] [NeZero p] {f : ℝ → ℝ}
    {b : ℝ} {a : Fin (n - 1) → ℝ} {w : Fin p → (Fin (n + 1) → ℝ)}
    (hw : ∀ k : Fin p, henonMapFin n f b a (w k) = w (k + 1))
    (hdiff : DifferentiableAt ℝ ((henonMapFin n f b a)^[p]) (w 0)) :
    Function.IsFixedPt ((henonMap n f b a)^[p]) ((stateEquiv n).symm (w 0)) ∧
      DifferentiableAt ℝ ((henonMap n f b a)^[p]) ((stateEquiv n).symm (w 0)) ∧
      Dynamics.complexifiedSpectrum
          (fderiv ℝ ((henonMap n f b a)^[p]) ((stateEquiv n).symm (w 0))).toLinearMap =
        Dynamics.complexifiedSpectrum
          (fderiv ℝ ((henonMapFin n f b a)^[p]) (w 0)).toLinearMap := by
  have hconj := fderiv_iterate_henonMap_conj f b a (q := (stateEquiv n).symm (w 0))
    (by simpa using hdiff)
  have hspec := complexifiedSpectrum_fderiv_iterate_henonMap_eq f b a
    (q := (stateEquiv n).symm (w 0)) (by simpa using hdiff)
  have hfp_fin : Function.IsFixedPt ((henonMapFin n f b a)^[p]) (w 0) :=
    isFixedPt_iterate_of_orbit hw
  have hfp : Function.IsFixedPt ((henonMap n f b a)^[p]) ((stateEquiv n).symm (w 0)) := by
    change (henonMap n f b a)^[p] ((stateEquiv n).symm (w 0)) = (stateEquiv n).symm (w 0)
    rw [henonMap_iterate_conj, LinearEquiv.apply_symm_apply, hfp_fin.eq]
  exact ⟨hfp, hconj.1, by simpa using hspec⟩

private lemma tendsto_orbitProdMatrix_of_tendsto {n p : ℕ} [NeZero p] {f : ℝ → ℝ}
    (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hf : ∀ k : Fin p, ContDiffAt ℝ 1 f (x₀ k))
    {u : ℝ → Fin p → (Fin (n + 1) → ℝ)}
    (hu_tend : Tendsto u (𝓝 (0 : ℝ)) (𝓝 (fun k ↦ stateEquiv n (x₀ k, 0)))) :
    Tendsto (fun b ↦ orbitProdMatrix n p f b a (u b) p) (𝓝 (0 : ℝ))
      (𝓝 (orbitProdMatrix n p f 0 a (fun k ↦ stateEquiv n (x₀ k, 0)) p)) := by
  let u₀ : Fin p → (Fin (n + 1) → ℝ) := fun k ↦ stateEquiv n (x₀ k, 0)
  have hcont_df : ∀ k : Fin p, Tendsto (fun b ↦ deriv f (u b k 0)) (𝓝 0) (𝓝 (deriv f (u₀ k 0))) :=
    fun k ↦ by
      have hk0 : u₀ k 0 = x₀ k := by simp [u₀]
      have hcont_deriv : ContinuousAt (deriv f) (x₀ k) := by
        have heq : deriv f = fun y ↦ fderiv ℝ f y 1 := rfl
        rw [heq]
        exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
          ((hf k).continuousAt_fderiv one_ne_zero)
      have hu_k : Tendsto (fun b ↦ u b k) (𝓝 0) (𝓝 (u₀ k)) :=
        (continuous_apply k).continuousAt.tendsto.comp hu_tend
      have hu_k0 : Tendsto (fun b ↦ u b k 0) (𝓝 0) (𝓝 (x₀ k)) := by
        rw [← hk0]; exact (continuous_apply 0).continuousAt.tendsto.comp hu_k
      rw [hk0]; exact hcont_deriv.tendsto.comp hu_k0
  have hstep : ∀ m : ℕ, Tendsto (fun b ↦ orbitProdMatrix n p f b a (u b) m) (𝓝 0)
      (𝓝 (orbitProdMatrix n p f 0 a u₀ m)) := by
    intro m; induction m with
    | zero => simp [orbitProdMatrix_zero]
    | succ m ih =>
      change Tendsto (fun b (i j : Fin (n + 1)) ↦ orbitProdMatrix n p f b a (u b) (m + 1) i j)
        (𝓝 0) (𝓝 (fun i j ↦ orbitProdMatrix n p f 0 a u₀ (m + 1) i j))
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      simp only [orbitProdMatrix_succ, Matrix.mul_apply]
      refine tendsto_finsetSum _ fun r _ ↦ Tendsto.mul ?_ ?_
      · let km : Fin p := ⟨m % p, Nat.mod_lt m (NeZero.pos p)⟩
        simp only [henonJacobianMatrix_apply]
        split_ifs <;> first | exact hcont_df km | exact tendsto_id | exact tendsto_const_nhds
      · change Tendsto (fun b ↦ (orbitProdMatrix n p f b a (u b) m :
            Fin (n + 1) → Fin (n + 1) → ℝ) r j) (𝓝 0) _
        exact ((continuous_apply j).comp (continuous_apply r)).continuousAt.tendsto.comp ih
  exact hstep p

/-- **Small-$b$ persistence and stability in coordinate form**: given a $p$-periodic orbit `x₀` of
`f` around which `f` is $C^1$ and whose multiplier `m_x = orbitMultiplier f x₀` satisfies
`|m_x| ≠ 1`, there is a continuous curve `b ↦ u b` of $p$-periodic orbits of `henonMapFin n f b a`
passing through `u₀ k = stateEquiv n (x₀ k, 0)` at `b = 0` whose complexified multipliers converge
to `{0, m_x}`, preserving hyperbolicity, attraction (`|m_x| < 1`), and saddle structure
(`1 < |m_x|`) for all sufficiently small `|b|`. -/
theorem theorem_5_small_b_persistence_fin {n p : ℕ} [NeZero n] [NeZero p] {f : ℝ → ℝ}
    (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1))
    (hf : ∀ k : Fin p, ContDiffAt ℝ 1 f (x₀ k))
    (hmx : |orbitMultiplier f x₀| ≠ 1) :
    let m_x := orbitMultiplier f x₀
    let u₀ : Fin p → (Fin (n + 1) → ℝ) := fun k ↦ stateEquiv n (x₀ k, 0)
    ∃ u : ℝ → Fin p → (Fin (n + 1) → ℝ),
      u 0 = u₀ ∧
      ContinuousAt u 0 ∧
      (∀ᶠ b in 𝓝 (0 : ℝ), ∀ k : Fin p, henonMapFin n f b a (u b k) = u b (k + 1)) ∧
      (∀ᶠ b in 𝓝 (0 : ℝ), Function.IsFixedPt ((henonMapFin n f b a)^[p]) (u b 0)) ∧
      (∀ δ > 0, ∀ᶠ b in 𝓝 (0 : ℝ),
        ∀ z ∈ Dynamics.complexifiedSpectrum
          (fderiv ℝ ((henonMapFin n f b a)^[p]) (u b 0)).toLinearMap,
          dist z 0 < δ ∨ dist z (m_x : ℂ) < δ) ∧
      (∀ᶠ b in 𝓝 (0 : ℝ),
        Dynamics.IsDiscreteHyperbolicPt ((henonMapFin n f b a)^[p]) (u b 0)) ∧
      (|m_x| < 1 → ∀ᶠ b in 𝓝 (0 : ℝ),
        Dynamics.IsDiscreteAttractingPt ((henonMapFin n f b a)^[p]) (u b 0)) ∧
      (1 < |m_x| → ∀ᶠ b in 𝓝 (0 : ℝ),
        Dynamics.IsDiscreteSaddlePt ((henonMapFin n f b a)^[p]) (u b 0)) := by
  intro m_x u₀
  have hm_ne1 : m_x ≠ 1 := fun h ↦ by
    have h' : orbitMultiplier f x₀ = 1 := h
    exact hmx (by rw [h', abs_one])
  have hf_strict : ∀ k : Fin p, HasStrictDerivAt f (deriv f (x₀ k)) (x₀ k) :=
    fun k ↦ (hf k).hasStrictDerivAt_deriv one_ne_zero
  let F_sp := Fin p → (Fin (n + 1) → ℝ)
  let Φ : ℝ × F_sp → F_sp := fun q ↦ cycleShift n p f q.1 a q.2
  let L_lin : F_sp ≃L[ℝ] F_sp := cycleShiftContinuousLinearEquiv a hm_ne1
  let D : (ℝ × F_sp) →L[ℝ] F_sp := uncurryCycleShiftDeriv n p f a x₀
  have hΦ : HasStrictFDerivAt Φ D (0, u₀) := hasStrictFDerivAt_uncurry_cycleShift n p a hf_strict
  have hinv : (D ∘L ContinuousLinearMap.inr ℝ ℝ F_sp).IsInvertible := ⟨L_lin, by
    apply ContinuousLinearMap.ext; intro v; ext k r; simp [D, uncurryCycleShiftDeriv]; rfl⟩
  let u : ℝ → F_sp := hΦ.implicitFunctionOfProdDomain hinv
  have hu_tend : Tendsto u (𝓝 (0 : ℝ)) (𝓝 u₀) := hΦ.tendsto_implicitFunctionOfProdDomain hinv
  have hu0 : u 0 = u₀ := eq_of_tendsto_nhds hu_tend
  have hu_cont : ContinuousAt u 0 := by rwa [ContinuousAt, hu0]
  have hu_orb : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ k : Fin p, henonMapFin n f b a (u b k) = u b (k + 1) := by
    filter_upwards [hΦ.eventually_apply_implicitFunctionOfProdDomain hinv] with b hb
    dsimp only [Φ, u₀] at hb
    rw [cycleShift_b_zero_eq_zero n p a hx₀] at hb
    exact (cycleShift_eq_zero_iff n p f b a (u b)).mp hb
  have hu_fp : ∀ᶠ b in 𝓝 (0 : ℝ), Function.IsFixedPt ((henonMapFin n f b a)^[p]) (u b 0) :=
    hu_orb.mono fun b hb ↦ isFixedPt_iterate_of_orbit hb
  have hderiv_orb : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ k : Fin p, HasDerivAt f (deriv f (u b k 0)) (u b k 0) := by
    rw [Filter.eventually_all]; intro k
    have hcont_k : Tendsto (fun b ↦ u b k 0) (𝓝 0) (𝓝 (x₀ k)) := by
      have hk0 : u₀ k 0 = x₀ k := by simp [u₀]
      rw [← hk0]
      exact ((continuous_apply 0).comp (continuous_apply k)).continuousAt.tendsto.comp hu_tend
    have hev_diff : ∀ᶠ y in 𝓝 (x₀ k), DifferentiableAt ℝ f y := by
      filter_upwards [(hf k).eventually (by simp)] with y hy
      exact hy.differentiableAt one_ne_zero
    filter_upwards [hcont_k.eventually hev_diff] with b hb; exact hb.hasDerivAt
  have hdiff_fin : ∀ᶠ b in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ ((henonMapFin n f b a)^[p]) (u b 0) ∧
        Dynamics.jacobianMatrix ((henonMapFin n f b a)^[p]) (u b 0) =
          orbitProdMatrix n p f b a (u b) p := by
    filter_upwards [hu_orb, hderiv_orb] with b hb_orb hb_der
    exact ⟨(hasFDerivAt_iterate_henonMapFin_of_orbit hb_orb hb_der p).differentiableAt,
      jacobianMatrix_iterate_henonMapFin_of_orbit hb_orb hb_der⟩
  let M : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun b ↦ orbitProdMatrix n p f b a (u b) p
  let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := orbitProdMatrix n p f 0 a u₀ p
  have hM_tend : Tendsto M (𝓝 0) (𝓝 M₀) := tendsto_orbitProdMatrix_of_tendsto a hf hu_tend
  have hM₀_char : M₀.charpoly = Polynomial.X ^ n * (Polynomial.X - Polynomial.C m_x) :=
    charpoly_orbitProdMatrix_b_zero n p f a x₀
  have hspec_close : ∀ δ > 0, ∀ᶠ b in 𝓝 (0 : ℝ),
      ∀ z ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ ((henonMapFin n f b a)^[p]) (u b 0)).toLinearMap,
        dist z 0 < δ ∨ dist z (m_x : ℂ) < δ := fun δ hδ ↦ by
    have hev := eventually_complexifiedSpectrum_subset_union_ball hM_tend hM₀_char hδ
    filter_upwards [hdiff_fin, hev] with b ⟨_, hjac⟩ hspec z hz
    rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix, hjac] at hz
    exact hspec z hz
  have hhyp : ∀ᶠ b in 𝓝 (0 : ℝ),
      Dynamics.IsDiscreteHyperbolicPt ((henonMapFin n f b a)^[p]) (u b 0) := by
    let δ : ℝ := min (1 / 2) (abs (|m_x| - 1) / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hmx)))
    filter_upwards [hu_fp, hdiff_fin, hspec_close δ hδ] with b hfp ⟨hd, _⟩ hclose
    refine ⟨hfp, hd, fun z hz ↦ ?_⟩
    rcases hclose z hz with h0 | hm
    · rw [dist_zero_right] at h0; linarith [min_le_left (1 / 2) (abs (|m_x| - 1) / 2)]
    · rw [Complex.dist_eq] at hm
      have hdiff_abs : abs (‖z‖ - |m_x|) ≤ ‖z - (m_x : ℂ)‖ := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using abs_norm_sub_norm_le z (m_x : ℂ)
      intro hnorm1; rw [hnorm1, abs_sub_comm] at hdiff_abs
      linarith [min_le_right (1 / 2) (abs (|m_x| - 1) / 2)]
  have hattr : |m_x| < 1 → ∀ᶠ b in 𝓝 (0 : ℝ),
      Dynamics.IsDiscreteAttractingPt ((henonMapFin n f b a)^[p]) (u b 0) := fun hm_lt ↦ by
    let δ : ℝ := min (1 / 2) ((1 - |m_x|) / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    filter_upwards [hu_fp, hdiff_fin, hspec_close δ hδ] with b hfp ⟨hd, _⟩ hclose
    refine ⟨hfp, hd, fun z hz ↦ ?_⟩
    rcases hclose z hz with h0 | hm
    · rw [dist_zero_right] at h0; linarith [min_le_left (1 / 2) ((1 - |m_x|) / 2)]
    · rw [Complex.dist_eq] at hm
      have htri : ‖z‖ ≤ ‖(m_x : ℂ)‖ + ‖z - (m_x : ℂ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (m_x : ℂ) (z - (m_x : ℂ))
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      linarith [min_le_right (1 / 2) ((1 - |m_x|) / 2)]
  have hsad : 1 < |m_x| → ∀ᶠ b in 𝓝 (0 : ℝ),
      Dynamics.IsDiscreteSaddlePt ((henonMapFin n f b a)^[p]) (u b 0) := fun hm_gt ↦ by
    filter_upwards [hu_fp, hdiff_fin, hhyp,
      eventually_exists_real_root_near_of_ne_zero hM_tend hM₀_char hm_gt,
      eventually_exists_mem_complexifiedSpectrum_norm_lt_one hM_tend ⟨m_x, hM₀_char⟩]
      with b hfp ⟨_, hjac⟩ hhyp_b ⟨w, hw_gt, hw_spec⟩ ⟨z0, hz0_spec, hz0_lt⟩
    refine ⟨hfp, hhyp_b.differentiableAt, hhyp_b.isDiscreteHyperbolic, ⟨z0, ?_, hz0_lt⟩,
      ⟨(w : ℂ), ?_, ?_⟩⟩
    · rwa [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix, hjac]
    · rwa [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix, hjac]
    · rwa [Complex.norm_real, Real.norm_eq_abs]
  exact ⟨u, hu0, hu_cont, hu_orb, hu_fp, hspec_close, hhyp, hattr, hsad⟩

/-- Persistence and spectral stability of structurally stable $p$-periodic orbits under small
coupling $|b|$: whenever `x₀ : Fin p → ℝ` is a $p$-periodic orbit of `f : ℝ → ℝ` around which
`f` is $C^1$ and whose multiplier `m_x = orbitMultiplier f x₀` satisfies `|m_x| ≠ 1`, there
exists a continuous curve `b ↦ O_y b` of $p$-periodic orbits of `henonMap n f b a` with
`O_y 0 k = (x₀ k, 0)` whose complexified multipliers converge to `{0, m_x}`. For all
sufficiently small `|b|`, `O_y b 0` is hyperbolic for `(henonMap n f b a)^[p]`, attracting if
`|m_x| < 1`, and a saddle if `1 < |m_x|`. -/
theorem theorem_5_small_b_persistence {n p : ℕ} [NeZero n] [NeZero p] {f : ℝ → ℝ}
    (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1))
    (hf : ∀ k : Fin p, ContDiffAt ℝ 1 f (x₀ k))
    (hmx : |orbitMultiplier f x₀| ≠ 1) :
    let m_x := orbitMultiplier f x₀
    ∃ O_y : ℝ → Fin p → ℝ × (Fin n → ℝ),
      (∀ k : Fin p, O_y 0 k = (x₀ k, 0)) ∧
      ContinuousAt O_y 0 ∧
      (∀ᶠ b in 𝓝 (0 : ℝ), ∀ k : Fin p, henonMap n f b a (O_y b k) = O_y b (k + 1)) ∧
      (∀ᶠ b in 𝓝 (0 : ℝ), Function.IsFixedPt ((henonMap n f b a)^[p]) (O_y b 0)) ∧
      (∀ δ > 0, ∀ᶠ b in 𝓝 (0 : ℝ),
        ∀ z ∈ Dynamics.complexifiedSpectrum
          (fderiv ℝ ((henonMap n f b a)^[p]) (O_y b 0)).toLinearMap,
          dist z 0 < δ ∨ dist z (m_x : ℂ) < δ) ∧
      (∀ᶠ b in 𝓝 (0 : ℝ),
        Dynamics.IsDiscreteHyperbolicPt ((henonMap n f b a)^[p]) (O_y b 0)) ∧
      (|m_x| < 1 → ∀ᶠ b in 𝓝 (0 : ℝ),
        Dynamics.IsDiscreteAttractingPt ((henonMap n f b a)^[p]) (O_y b 0)) ∧
      (1 < |m_x| → ∀ᶠ b in 𝓝 (0 : ℝ),
        Dynamics.IsDiscreteSaddlePt ((henonMap n f b a)^[p]) (O_y b 0)) := by
  obtain ⟨u, hu0, hu_cont, hu_orb, _, hspec, hhyp, hattr, hsad⟩ :=
    theorem_5_small_b_persistence_fin a hx₀ hf hmx
  let O_y : ℝ → Fin p → ℝ × (Fin n → ℝ) := fun b k ↦ (stateEquiv n).symm (u b k)
  have hOy0 : ∀ k : Fin p, O_y 0 k = (x₀ k, 0) := fun k ↦ by simp [O_y, hu0]
  have hOy_cont : ContinuousAt O_y 0 :=
    continuousAt_pi.mpr fun k ↦ (stateContinuousLinearEquiv n).symm.continuous.continuousAt.comp
      ((continuous_apply k).continuousAt.comp hu_cont)
  have hOy_orb : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ k : Fin p, henonMap n f b a (O_y b k) = O_y b (k + 1) := by
    filter_upwards [hu_orb] with b hb k
    change henonMap n f b a ((stateEquiv n).symm (u b k)) = (stateEquiv n).symm (u b (k + 1))
    rw [← hb k, henonMapFin_def, LinearEquiv.symm_apply_apply]
  have hOy_fp : ∀ᶠ b in 𝓝 (0 : ℝ), Function.IsFixedPt ((henonMap n f b a)^[p]) (O_y b 0) :=
    hOy_orb.mono fun b hb ↦ isFixedPt_iterate_of_orbit hb
  have hdiff_fin : ∀ᶠ b in 𝓝 (0 : ℝ), DifferentiableAt ℝ ((henonMapFin n f b a)^[p]) (u b 0) :=
    hhyp.mono fun _ hb ↦ hb.differentiableAt
  have hOy_spec : ∀ δ > 0, ∀ᶠ b in 𝓝 (0 : ℝ),
      ∀ z ∈ Dynamics.complexifiedSpectrum
        (fderiv ℝ ((henonMap n f b a)^[p]) (O_y b 0)).toLinearMap,
        dist z 0 < δ ∨ dist z (orbitMultiplier f x₀ : ℂ) < δ := fun δ hδ ↦ by
    filter_upwards [hdiff_fin, hspec δ hδ] with b hd hs z hz
    have heq := complexifiedSpectrum_fderiv_iterate_henonMap_eq f b a
      (q := O_y b 0) (by simpa [O_y] using hd)
    simp only [O_y, LinearEquiv.apply_symm_apply] at heq
    rw [heq] at hz; exact hs z hz
  have hOy_hyp : ∀ᶠ b in 𝓝 (0 : ℝ),
      Dynamics.IsDiscreteHyperbolicPt ((henonMap n f b a)^[p]) (O_y b 0) := by
    filter_upwards [hu_orb, hdiff_fin, hhyp] with b hb hd hh
    obtain ⟨hfp, hdn, hsp⟩ := henonMap_conj_setup hb hd
    exact ⟨hfp, hdn, by rw [Dynamics.isDiscreteHyperbolic_iff, hsp]; exact hh.isDiscreteHyperbolic⟩
  have hOy_attr : |orbitMultiplier f x₀| < 1 → ∀ᶠ b in 𝓝 (0 : ℝ),
      Dynamics.IsDiscreteAttractingPt ((henonMap n f b a)^[p]) (O_y b 0) := fun hlt ↦ by
    filter_upwards [hu_orb, hdiff_fin, hattr hlt] with b hb hd ha
    obtain ⟨hfp, hdn, hsp⟩ := henonMap_conj_setup hb hd
    exact ⟨hfp, hdn, by rw [Dynamics.isDiscreteAttracting_iff, hsp]; exact ha.isDiscreteAttracting⟩
  have hOy_sad : 1 < |orbitMultiplier f x₀| → ∀ᶠ b in 𝓝 (0 : ℝ),
      Dynamics.IsDiscreteSaddlePt ((henonMap n f b a)^[p]) (O_y b 0) := fun hgt ↦ by
    filter_upwards [hu_orb, hdiff_fin, hsad hgt] with b hb hd hs
    obtain ⟨hfp, hdn, hsp⟩ := henonMap_conj_setup hb hd
    exact ⟨hfp, hdn, by
      rw [Dynamics.isDiscreteSaddle_iff, Dynamics.isDiscreteHyperbolic_iff, hsp]
      exact hs.isDiscreteSaddle⟩
  exact ⟨O_y, hOy0, hOy_cont, hOy_orb, hOy_fp, hOy_spec, hOy_hyp, hOy_attr, hOy_sad⟩

/-- Global $C^1$ specialization of `theorem_5_small_b_persistence`. -/
theorem theorem_5_small_b_persistence_contDiff {n p : ℕ} [NeZero n] [NeZero p] {f : ℝ → ℝ}
    (a : Fin (n - 1) → ℝ) {x₀ : Fin p → ℝ}
    (hx₀ : ∀ k : Fin p, f (x₀ k) = x₀ (k + 1))
    (hf : ContDiff ℝ 1 f)
    (hmx : |orbitMultiplier f x₀| ≠ 1) :
    let m_x := orbitMultiplier f x₀
    ∃ O_y : ℝ → Fin p → ℝ × (Fin n → ℝ),
      (∀ k : Fin p, O_y 0 k = (x₀ k, 0)) ∧ ContinuousAt O_y 0 ∧
      (∀ᶠ b in 𝓝 (0 : ℝ), ∀ k : Fin p, henonMap n f b a (O_y b k) = O_y b (k + 1)) ∧
      (∀ᶠ b in 𝓝 (0 : ℝ), Function.IsFixedPt ((henonMap n f b a)^[p]) (O_y b 0)) ∧
      (∀ δ > 0, ∀ᶠ b in 𝓝 (0 : ℝ),
        ∀ z ∈ Dynamics.complexifiedSpectrum
          (fderiv ℝ ((henonMap n f b a)^[p]) (O_y b 0)).toLinearMap,
          dist z 0 < δ ∨ dist z (m_x : ℂ) < δ) ∧
      (∀ᶠ b in 𝓝 (0 : ℝ), Dynamics.IsDiscreteHyperbolicPt ((henonMap n f b a)^[p]) (O_y b 0)) ∧
      (|m_x| < 1 → ∀ᶠ b in 𝓝 (0 : ℝ),
        Dynamics.IsDiscreteAttractingPt ((henonMap n f b a)^[p]) (O_y b 0)) ∧
      (1 < |m_x| → ∀ᶠ b in 𝓝 (0 : ℝ),
        Dynamics.IsDiscreteSaddlePt ((henonMap n f b a)^[p]) (O_y b 0)) :=
  theorem_5_small_b_persistence a hx₀ (fun _ ↦ hf.contDiffAt) hmx

end SmallBPersistence

/-! ### Concrete 3-D ($n = 2$) period-2 quadratic Hénon witnesses -/

section Witnesses

private lemma contDiff_quad (μ : ℝ) : ContDiff ℝ 1 (fun x : ℝ ↦ μ - x ^ 2) := by fun_prop

private lemma deriv_quad (μ x : ℝ) : deriv (fun t : ℝ ↦ μ - t ^ 2) x = -2 * x := by
  rw [((hasDerivAt_const x μ).fun_sub (hasDerivAt_pow 2 x)).deriv]; ring

/-- Concrete $3$-D ($n = 2$) attracting period-$2$ witness for `theorem_5_small_b_persistence`:
for $f(x) = \frac{13}{16} - x^2$ and $a_0 = \frac{1}{2}$, the period-$2$ orbit
$\{1/4, 3/4\}$ has multiplier $m_x = 3/4$ and persists for small $|b|$ as an attracting
$2$-periodic orbit of `henonMap 2 f b a`. -/
theorem henon3d_small_b_attracting_period2_witness :
    let f : ℝ → ℝ := fun x ↦ 13 / 16 - x ^ 2
    let x₀ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let a : Fin 1 → ℝ := ![1 / 2]
    orbitMultiplier f x₀ = 3 / 4 ∧
      ∃ O_y : ℝ → Fin 2 → ℝ × (Fin 2 → ℝ),
        (∀ k : Fin 2, O_y 0 k = (x₀ k, 0)) ∧ ContinuousAt O_y 0 ∧
        (∀ᶠ b in 𝓝 (0 : ℝ), ∀ k : Fin 2, henonMap 2 f b a (O_y b k) = O_y b (k + 1)) ∧
        (∀ᶠ b in 𝓝 (0 : ℝ),
          Dynamics.IsDiscreteAttractingPt ((henonMap 2 f b a)^[2]) (O_y b 0)) := by
  intro f x₀ a
  have hmx : orbitMultiplier f x₀ = 3 / 4 := by
    rw [orbitMultiplier_def, Fin.prod_univ_two]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, f]
    rw [deriv_quad, deriv_quad]; norm_num
  have hx₀ : ∀ k : Fin 2, f (x₀ k) = x₀ (k + 1) := fun k ↦ by fin_cases k <;> norm_num [f, x₀]
  obtain ⟨O_y, h0, hc, horb, _, _, _, hattr, _⟩ :=
    theorem_5_small_b_persistence_contDiff (n := 2) (p := 2) a hx₀ (contDiff_quad (13 / 16))
      (by rw [hmx]; norm_num)
  exact ⟨hmx, O_y, h0, hc, horb, hattr (by rw [hmx]; norm_num)⟩

/-- Concrete $3$-D ($n = 2$) saddle period-$2$ witness for `theorem_5_small_b_persistence`:
for $f(x) = \frac{7}{4} - x^2$ and $a_0 = \frac{1}{2}$, the period-$2$ orbit
$\{3/2, -1/2\}$ has multiplier $m_x = -3$ and persists for small $|b|$ as a saddle
$2$-periodic orbit of `henonMap 2 f b a`. -/
theorem henon3d_small_b_saddle_period2_witness :
    let f : ℝ → ℝ := fun x ↦ 7 / 4 - x ^ 2
    let x₀ : Fin 2 → ℝ := ![3 / 2, -1 / 2]
    let a : Fin 1 → ℝ := ![1 / 2]
    orbitMultiplier f x₀ = -3 ∧
      ∃ O_y : ℝ → Fin 2 → ℝ × (Fin 2 → ℝ),
        (∀ k : Fin 2, O_y 0 k = (x₀ k, 0)) ∧ ContinuousAt O_y 0 ∧
        (∀ᶠ b in 𝓝 (0 : ℝ), ∀ k : Fin 2, henonMap 2 f b a (O_y b k) = O_y b (k + 1)) ∧
        (∀ᶠ b in 𝓝 (0 : ℝ), Dynamics.IsDiscreteSaddlePt ((henonMap 2 f b a)^[2]) (O_y b 0)) := by
  intro f x₀ a
  have hmx : orbitMultiplier f x₀ = -3 := by
    rw [orbitMultiplier_def, Fin.prod_univ_two]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, f]
    rw [deriv_quad, deriv_quad]; norm_num
  have hx₀ : ∀ k : Fin 2, f (x₀ k) = x₀ (k + 1) := fun k ↦ by fin_cases k <;> norm_num [f, x₀]
  obtain ⟨O_y, h0, hc, horb, _, _, _, _, hsad⟩ :=
    theorem_5_small_b_persistence_contDiff (n := 2) (p := 2) a hx₀ (contDiff_quad (7 / 4))
      (by rw [hmx]; norm_num)
  exact ⟨hmx, O_y, h0, hc, horb, hsad (by rw [hmx]; norm_num)⟩

end Witnesses

end Papers.arxiv_2212_06672
