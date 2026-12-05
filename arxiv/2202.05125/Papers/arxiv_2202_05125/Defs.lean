module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonas Berx, "Hierarchical deposition and scale-free networks: a visibility algorithm approach",
arXiv:2202.05125 (v1), https://arxiv.org/abs/2202.05125, published in Phys. Rev. E 106, 064305
(2022), https://doi.org/10.1103/PhysRevE.106.064305. Original paper copyright (c) 2022 Jonas Berx,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hierarchical Deterministic Deposition and Horizontal Visibility Graphs: Foundational Definitions

This module formalizes the foundational objects and basic properties from Sections I and II and
Appendix A of Jonas Berx, *"Hierarchical deposition and scale-free networks: a visibility algorithm
approach"* (`arXiv:2202.05125v1`):

1. **Hyperbolic particle-size scaling**: `IsHyperbolicParticleDist` and `hyperbolicParticleCount`.
2. **Binary popcount and the Stanley sequence** (OEIS A005836): `binaryOnes` and `stanleySeq`,
   their recurrence relations, strict monotonicity, and upper bounds.
3. **Hierarchical deterministic deposition model (HDDM) height profile**: `ternaryDigit`,
   `hddmHeightIndex`, `hddmScaledHeight`, `hddmHeight`, `hddmAccessibleHeight`, `hddmMaxHeight` at
   `hddmCenter`, and the generation-$n$ height distribution `hddmHeightProb`.
4. **Horizontal and natural visibility graphs**: `HorizVisible`, `horizontalVisibilityGraph`,
   `NatVisible`, `naturalVisibilityGraph`, invariance under strictly monotone and positive affine
   transformations, and `horizontalVisibilityGraph x ≤ naturalVisibilityGraph x`.
5. **HDDM visibility graph and block-matrix primitives**: `hddmGraph`, `hddmAdjMatrix`, the ruler
   function `rulerFunc` (OEIS A001511), `xiShiftTwice` / `xiShift`, `hddmLinkVec`,
   `exchangeMatrix`, `hddmBlockC`, and `hddmBlockB`.

## Main declarations

- `Papers.arxiv_2202_05125.IsHyperbolicParticleDist`: hyperbolic particle-size scaling relation
  $N(s) = \lambda^{-1} N(s / \lambda)$.
- `Papers.arxiv_2202_05125.hyperbolicParticleCount`: inverse-size particle count $N(s) = c / s$.
- `Papers.arxiv_2202_05125.binaryOnes`: number of ones $s(i)$ in the binary expansion of $i$.
- `Papers.arxiv_2202_05125.stanleySeq`: the Stanley sequence $S(0,1)$ (OEIS A005836) of integers
  whose ternary expansion contains only digits $0$ and $1$.
- `Papers.arxiv_2202_05125.ternaryDigit`: the $l$-th base-$3$ digit of $j'$.
- `Papers.arxiv_2202_05125.hddmHeightIndex`: index $i \in \{0, \dots, 2^n - 1\}$ of the site
  $j'$ in the ordered set of accessible heights $H^{(n)}$.
- `Papers.arxiv_2202_05125.hddmScaledHeight`: scaled integer height $3^n h_{j'}^{(n)}$ in
  generation $n$ of the HDDM.
- `Papers.arxiv_2202_05125.hddmCenter`: central site index $(3^n - 1) / 2$ of generation $n$.
- `Papers.arxiv_2202_05125.hddmHeight`: unscaled real interface height $h_{j'}^{(n)}$.
- `Papers.arxiv_2202_05125.hddmAccessibleHeight`: accessible height
  $h_i = 3^{-n} S_i \in H^{(n)}$.
- `Papers.arxiv_2202_05125.hddmMaxHeight`: maximal height
  $h_{\max}^{(n)} = \sum_{i=1}^n 3^{-i}$.
- `Papers.arxiv_2202_05125.hddmHeightProb`: probability $P^{(n)}(y = h_i) = (2/3)^n 2^{-s(i)}$.
- `Papers.arxiv_2202_05125.HorizVisible`: mutual horizontal visibility predicate for a series
  $x$.
- `Papers.arxiv_2202_05125.horizontalVisibilityGraph`: the horizontal visibility graph (HVG) of
  $x$.
- `Papers.arxiv_2202_05125.NatVisible`: mutual natural visibility predicate for a real series
  $x$.
- `Papers.arxiv_2202_05125.naturalVisibilityGraph`: the natural visibility graph (NVG) of $x$.
- `Papers.arxiv_2202_05125.hddmGraph`: the HVG associated with generation $n$ of the HDDM.
- `Papers.arxiv_2202_05125.hddmAdjMatrix`: the $3^n \times 3^n$ adjacency matrix $A^{(n)}$.
- `Papers.arxiv_2202_05125.rulerFunc`: the ruler function $a(m)$ (OEIS A001511).
- `Papers.arxiv_2202_05125.xiShiftTwice`, `Papers.arxiv_2202_05125.xiShift`: the shift
  $\Xi_{k,i} = \frac{1}{2}(3^k + 3i + \sum_{m=1}^i 3^{a(m)})$.
- `Papers.arxiv_2202_05125.hddmLinkVec`: the first-row link vector $\vec{v}^{(n)}$ of
  $C^{(n)}$.
- `Papers.arxiv_2202_05125.exchangeMatrix`: the $N \times N$ anti-diagonal exchange matrix $J$.
- `Papers.arxiv_2202_05125.hddmBlockC`, `Papers.arxiv_2202_05125.hddmBlockB`: off-diagonal
  block matrices $C^{(n)}$ and $B^{(n)} = J^{(n)} (C^{(n)})^{\mathsf{T}} J^{(n)}$ of $A^{(n+1)}$.

## Source correspondence

- : `Papers.arxiv_2202_05125.IsHyperbolicParticleDist`,
  `Papers.arxiv_2202_05125.isHyperbolicParticleDist_hyperbolicParticleCount`,
  `Papers.arxiv_2202_05125.IsHyperbolicParticleDist.apply_pow`.
- : `Papers.arxiv_2202_05125.hddmHeightProb`,
  `Papers.arxiv_2202_05125.empirical_hddmHeight_eq_hddmHeightProb`,
  `Papers.arxiv_2202_05125.sum_hddmHeightProb`.
- : `Papers.arxiv_2202_05125.binaryOnes`,
  `Papers.arxiv_2202_05125.binaryOnes_zero`,
  `Papers.arxiv_2202_05125.binaryOnes_two_mul`,
  `Papers.arxiv_2202_05125.binaryOnes_two_mul_add_one`.
- : `Papers.arxiv_2202_05125.HorizVisible`,
  `Papers.arxiv_2202_05125.horizontalVisibilityGraph`,
  `Papers.arxiv_2202_05125.horizontalVisibilityGraph_le_naturalVisibilityGraph`.
- , , :
  `Papers.arxiv_2202_05125.hddmAdjMatrix`,
  `Papers.arxiv_2202_05125.exchangeMatrix`,
  `Papers.arxiv_2202_05125.hddmBlockC`, `Papers.arxiv_2202_05125.hddmBlockB`.
- : `Papers.arxiv_2202_05125.hddmLinkVec`,
  `Papers.arxiv_2202_05125.sum_hddmLinkVec`.
- : `Papers.arxiv_2202_05125.rulerFunc`,
  `Papers.arxiv_2202_05125.rulerFunc_two_mul_add_one`,
  `Papers.arxiv_2202_05125.rulerFunc_two_mul`.
- : `Papers.arxiv_2202_05125.xiShiftTwice`, `Papers.arxiv_2202_05125.xiShift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05125

/-! ### 1. Hyperbolic Particle Size Distribution -/

/-- A particle-size distribution $N : \mathbb{R} \to \mathbb{R}$ satisfies the hyperbolic scaling
law with integer scaling ratio $\lambda$ if $N(s) = \lambda^{-1} N(s / \lambda)$ for all $s$. -/
def IsHyperbolicParticleDist (lam : ℕ) (N : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, N s = (lam : ℝ)⁻¹ * N (s / (lam : ℝ))

/-- Definitional characterization of `IsHyperbolicParticleDist`. -/
theorem isHyperbolicParticleDist_iff (lam : ℕ) (N : ℝ → ℝ) :
    IsHyperbolicParticleDist lam N ↔ ∀ s : ℝ, N s = (lam : ℝ)⁻¹ * N (s / (lam : ℝ)) := by rfl

/-- The canonical inverse-size particle count $N(s) = c / s$ with constant $c \in \mathbb{R}$. -/
noncomputable def hyperbolicParticleCount (c : ℝ) (s : ℝ) : ℝ := c / s

/-- Definitional unfolding of `hyperbolicParticleCount`. -/
theorem hyperbolicParticleCount_def (c s : ℝ) : hyperbolicParticleCount c s = c / s := by rfl

/-- For any integer scaling factor $\lambda > 1$ and constant $c \in \mathbb{R}$, the inverse-size
distribution $N(s) = c / s$ satisfies `IsHyperbolicParticleDist lam`. -/
theorem isHyperbolicParticleDist_hyperbolicParticleCount {lam : ℕ} (hlam : 1 < lam) (c : ℝ) :
    IsHyperbolicParticleDist lam (hyperbolicParticleCount c) := by
  intro s
  dsimp [hyperbolicParticleCount]
  have h0 : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Iterating the hyperbolic scaling law $n$ times yields
$N(s \lambda^n) = (\lambda^{-1})^n N(s)$. -/
theorem IsHyperbolicParticleDist.apply_pow {lam : ℕ} {N : ℝ → ℝ}
    (h : IsHyperbolicParticleDist lam N) (s : ℝ) (n : ℕ) :
    N (s * (lam : ℝ) ^ n) = ((lam : ℝ)⁻¹) ^ n * N s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne lam 0 with rfl | hlam
    · simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, mul_zero, inv_zero]
      simpa using h 0
    · have hlamR : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlam
      rw [h (s * (lam : ℝ) ^ (n + 1))]
      have hdiv : s * (lam : ℝ) ^ (n + 1) / (lam : ℝ) = s * (lam : ℝ) ^ n := by
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hlamR]
      rw [hdiv, ih, pow_succ', mul_assoc]

/-! ### 2. Binary Popcount and the Stanley Sequence -/

/-- The binary popcount $s(i)$, counting the ones in the binary expansion of $i \in \mathbb{N}$. -/
def binaryOnes (i : ℕ) : ℕ := if i = 0 then 0 else i % 2 + binaryOnes (i / 2)

@[simp] theorem binaryOnes_zero : binaryOnes 0 = 0 := by rw [binaryOnes]; rfl

/-- Single-step unfolding of `binaryOnes` for arbitrary $i \in \mathbb{N}$. -/
theorem binaryOnes_def (i : ℕ) : binaryOnes i = i % 2 + binaryOnes (i / 2) := by
  rw [binaryOnes]; split_ifs with h <;> simp [h]

@[simp] theorem binaryOnes_one : binaryOnes 1 = 1 := by rw [binaryOnes_def, binaryOnes_zero]

/-- Recurrence relation $s(2i) = s(i)$ for the binary popcount. -/
@[simp] theorem binaryOnes_two_mul (i : ℕ) : binaryOnes (2 * i) = binaryOnes i := by
  rw [binaryOnes_def (2 * i)]; simp

/-- Recurrence relation $s(2i + 1) = s(i) + 1$ for the binary popcount. -/
@[simp] theorem binaryOnes_two_mul_add_one (i : ℕ) :
    binaryOnes (2 * i + 1) = binaryOnes i + 1 := by
  rw [binaryOnes_def (2 * i + 1)]
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  rw [hmod, hdiv, add_comm]

/-- Any natural number $i < 2^n$ has at most $n$ ones in its binary expansion. -/
theorem binaryOnes_le_of_lt_two_pow {i n : ℕ} (hi : i < 2 ^ n) : binaryOnes i ≤ n := by
  induction n generalizing i with
  | zero => have hi0 : i = 0 := (by omega); simp [hi0]
  | succ n ih =>
    rw [binaryOnes_def]
    have hle := ih (i := i / 2) (by rw [pow_succ'] at hi; omega)
    omega

/-- The Stanley sequence $S(0,1)$ (OEIS A005836), mapping $i = \sum_l b_l 2^l$ with
$b_l \in \{0, 1\}$ to $\sum_l b_l 3^l$. -/
def stanleySeq (i : ℕ) : ℕ := if i = 0 then 0 else i % 2 + 3 * stanleySeq (i / 2)

@[simp] theorem stanleySeq_zero : stanleySeq 0 = 0 := by rw [stanleySeq]; rfl

/-- Single-step unfolding of `stanleySeq` for arbitrary $i \in \mathbb{N}$. -/
theorem stanleySeq_def (i : ℕ) : stanleySeq i = i % 2 + 3 * stanleySeq (i / 2) := by
  rw [stanleySeq]; split_ifs with h <;> simp [h]

@[simp] theorem stanleySeq_one : stanleySeq 1 = 1 := by rw [stanleySeq_def, stanleySeq_zero]

@[simp] theorem stanleySeq_two_mul (i : ℕ) : stanleySeq (2 * i) = 3 * stanleySeq i := by
  rw [stanleySeq_def (2 * i)]; simp

@[simp] theorem stanleySeq_two_mul_add_one (i : ℕ) :
    stanleySeq (2 * i + 1) = 3 * stanleySeq i + 1 := by
  rw [stanleySeq_def (2 * i + 1)]
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  rw [hmod, hdiv, add_comm]

/-- The first eight values of the Stanley sequence $S(0,1)$ are $[0, 1, 3, 4, 9, 10, 12, 13]$. -/
theorem stanleySeq_initial_values :
    List.map stanleySeq [0, 1, 2, 3, 4, 5, 6, 7] = [0, 1, 3, 4, 9, 10, 12, 13] := by
  simp [stanleySeq]

/-- For every $i < 2^n$, the Stanley sequence satisfies $2 S_i \le 3^n - 1$. -/
theorem stanleySeq_lt_three_pow {i n : ℕ} (hi : i < 2 ^ n) : 2 * stanleySeq i ≤ 3 ^ n - 1 := by
  induction n generalizing i with
  | zero => have hi0 : i = 0 := (by omega); simp [hi0]
  | succ n ih =>
    rw [stanleySeq_def]
    have hle := ih (i := i / 2) (by rw [pow_succ'] at hi; omega)
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    omega

private lemma stanleySeq_lt_succ (i : ℕ) : stanleySeq i < stanleySeq (i + 1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · have hi : i = 2 * (i / 2) := by omega
      rw [hi, stanleySeq_two_mul, stanleySeq_two_mul_add_one]; omega
    · have hi : i = 2 * (i / 2) + 1 := by omega
      have hi1 : 2 * (i / 2) + 1 + 1 = 2 * (i / 2 + 1) := by ring
      have hlt : stanleySeq (i / 2) < stanleySeq (i / 2 + 1) := ih (i / 2) (by omega)
      rw [hi, hi1, stanleySeq_two_mul_add_one, stanleySeq_two_mul]; omega

/-- The Stanley sequence $S(0,1)$ is strictly increasing. -/
theorem stanleySeq_strictMono : StrictMono stanleySeq :=
  strictMono_nat_of_lt_succ stanleySeq_lt_succ

/-- The Stanley sequence $S(0,1)$ is injective. -/
theorem stanleySeq_injective : Function.Injective stanleySeq := stanleySeq_strictMono.injective

/-- The value of the Stanley sequence at $2^n - 1$ is $(3^n - 1) / 2$. -/
theorem stanleySeq_two_pow_sub_one (n : ℕ) : stanleySeq (2 ^ n - 1) = (3 ^ n - 1) / 2 := by
  suffices h : 2 * stanleySeq (2 ^ n - 1) + 1 = 3 ^ n by omega
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hrew : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    rw [hrew, stanleySeq_two_mul_add_one]; omega

/-! ### 3. HDDM Height Profile, Accessible Heights, and Height Distribution -/

/-- The $l$-th ternary (base-$3$) digit of $j' \in \mathbb{N}$, defined as $(j' / 3^l) \bmod 3$. -/
def ternaryDigit (j' l : ℕ) : ℕ := (j' / 3 ^ l) % 3

/-- Definitional unfolding of `ternaryDigit`. -/
theorem ternaryDigit_def (j' l : ℕ) : ternaryDigit j' l = (j' / 3 ^ l) % 3 := by rfl

/-- Every ternary digit is strictly less than $3$. -/
theorem ternaryDigit_lt_three (j' l : ℕ) : ternaryDigit j' l < 3 := Nat.mod_lt _ (by decide)

/-- The index $i \in \{0, \dots, 2^n - 1\}$ of the site $j'$ in the ascending list of accessible
heights $H^{(n)}$ in generation $n$ of the HDDM. -/
def hddmHeightIndex (n j' : ℕ) : ℕ :=
  ∑ l ∈ Finset.range n, (if ternaryDigit j' l = 1 then 1 else 0) * 2 ^ l

/-- Definitional unfolding of `hddmHeightIndex`. -/
theorem hddmHeightIndex_def (n j' : ℕ) :
    hddmHeightIndex n j' =
      ∑ l ∈ Finset.range n, (if ternaryDigit j' l = 1 then 1 else 0) * 2 ^ l := by rfl

/-- The height index of any site in generation $n$ satisfies
$\mathrm{hddmHeightIndex}(n, j') < 2^n$. -/
theorem hddmHeightIndex_lt_two_pow (n j' : ℕ) : hddmHeightIndex n j' < 2 ^ n := by
  induction n with
  | zero => simp [hddmHeightIndex]
  | succ n ih =>
    rw [hddmHeightIndex, Finset.sum_range_succ, ← hddmHeightIndex]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    split_ifs <;> omega

/-- The zeroth base-3 digit of $j'$ is $j' \bmod 3$. -/
theorem ternaryDigit_zero (j' : ℕ) : ternaryDigit j' 0 = j' % 3 := by simp [ternaryDigit]

/-- Shifting the ternary digit index corresponds to dividing $j'$ by $3$. -/
theorem ternaryDigit_succ (j' l : ℕ) :
    ternaryDigit j' (l + 1) = ternaryDigit (j' / 3) l := by
  simp only [ternaryDigit, pow_succ', ← Nat.div_div_eq_div_mul]

/-- Base-$3$ shift recurrence for `hddmHeightIndex (n + 1) j'`. -/
theorem hddmHeightIndex_succ_div (n j' : ℕ) :
    hddmHeightIndex (n + 1) j' =
      (if j' % 3 = 1 then 1 else 0) + 2 * hddmHeightIndex n (j' / 3) := by
  rw [hddmHeightIndex, Finset.sum_range_succ', add_comm, ternaryDigit_zero, pow_zero, mul_one,
    add_right_inj, hddmHeightIndex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ternaryDigit_succ, pow_succ']; ring

/-- The scaled integer height $3^n h_{j'}^{(n)} = \sum_{l=0}^{n-1} \delta_{\alpha_{l+1}, 1} 3^l$ of
site $j'$ in generation $n$ of the HDDM. -/
def hddmScaledHeight (n j' : ℕ) : ℕ :=
  ∑ l ∈ Finset.range n, (if ternaryDigit j' l = 1 then 1 else 0) * 3 ^ l

/-- Definitional unfolding of `hddmScaledHeight`. -/
theorem hddmScaledHeight_def (n j' : ℕ) :
    hddmScaledHeight n j' =
      ∑ l ∈ Finset.range n, (if ternaryDigit j' l = 1 then 1 else 0) * 3 ^ l := by rfl

@[simp] theorem hddmScaledHeight_zero (j' : ℕ) : hddmScaledHeight 0 j' = 0 := by rfl

/-- Recurrence relation adding the top generation-$n$ digit contribution to `hddmScaledHeight`. -/
theorem hddmScaledHeight_succ (n j' : ℕ) :
    hddmScaledHeight (n + 1) j' =
      hddmScaledHeight n j' + (if ternaryDigit j' n = 1 then 1 else 0) * 3 ^ n :=
  Finset.sum_range_succ _ n

/-- Base-$3$ shift recurrence for `hddmScaledHeight (n + 1) j'` in terms of `j' % 3` and
`j' / 3`. -/
theorem hddmScaledHeight_succ_div (n j' : ℕ) :
    hddmScaledHeight (n + 1) j' =
      (if j' % 3 = 1 then 1 else 0) + 3 * hddmScaledHeight n (j' / 3) := by
  rw [hddmScaledHeight, Finset.sum_range_succ', add_comm, ternaryDigit_zero, pow_zero, mul_one,
    add_right_inj, hddmScaledHeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ternaryDigit_succ, pow_succ']; ring

/-- The scaled integer height of site $j'$ in generation $n$ equals the Stanley sequence value at
its height index `hddmHeightIndex n j'`. -/
theorem hddmScaledHeight_eq_stanleySeq (n j' : ℕ) :
    hddmScaledHeight n j' = stanleySeq (hddmHeightIndex n j') := by
  induction n generalizing j' with
  | zero => simp [hddmHeightIndex]
  | succ n ih =>
    rw [hddmScaledHeight_succ_div, hddmHeightIndex_succ_div, ih (j' / 3)]
    split_ifs with h
    · rw [add_comm 1 (2 * _), stanleySeq_two_mul_add_one, add_comm]
    · rw [zero_add, zero_add, stanleySeq_two_mul]

/-- Lower ternary digits $l < n$ are invariant under adding multiples of $3^n$. -/
theorem ternaryDigit_add_mul_three_pow {n l : ℕ} (c j' : ℕ) (hl : l < n) :
    ternaryDigit (c * 3 ^ n + j') l = ternaryDigit j' l := by
  simp only [ternaryDigit_def]
  have hpow : 3 ^ n = 3 * 3 ^ (n - l - 1) * 3 ^ l := by
    calc
      3 ^ n = 3 ^ (1 + (n - l - 1) + l) := by congr 1; omega
      _ = 3 ^ 1 * 3 ^ (n - l - 1) * 3 ^ l := by rw [pow_add, pow_add]
      _ = 3 * 3 ^ (n - l - 1) * 3 ^ l := by ring
  have hrew : c * 3 ^ n + j' = j' + (c * (3 * 3 ^ (n - l - 1))) * 3 ^ l := by rw [hpow]; ring
  rw [hrew, Nat.add_mul_div_right _ _ (by positivity)]
  have hmul : c * (3 * 3 ^ (n - l - 1)) = 3 * (c * 3 ^ (n - l - 1)) := by ring
  rw [hmul, Nat.add_mul_mod_self_left]

/-- Generation-$n$ scaled height is periodic with period $3^n$. -/
theorem hddmScaledHeight_add_mul_three_pow (n c j' : ℕ) :
    hddmScaledHeight n (c * 3 ^ n + j') = hddmScaledHeight n j' := by
  rw [hddmScaledHeight_def, hddmScaledHeight_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [ternaryDigit_add_mul_three_pow c j' (Finset.mem_range.mp hl)]

/-- On the left third $j' < 3^n$, the scaled height in generation $n + 1$ agrees with that in
generation $n$. -/
theorem hddmScaledHeight_left {n j' : ℕ} (hj : j' < 3 ^ n) :
    hddmScaledHeight (n + 1) j' = hddmScaledHeight n j' := by
  rw [hddmScaledHeight_succ]
  have hdig : ternaryDigit j' n = 0 := by simp [ternaryDigit, Nat.div_eq_of_lt hj]
  simp [hdig]

/-- On the middle third $3^n + j'$ ($j' < 3^n$), the scaled height in generation $n + 1$ is
shifted upward by $3^n$. -/
theorem hddmScaledHeight_mid {n j' : ℕ} (hj : j' < 3 ^ n) :
    hddmScaledHeight (n + 1) (3 ^ n + j') = 3 ^ n + hddmScaledHeight n j' := by
  have h1 : 3 ^ n + j' = 1 * 3 ^ n + j' := by ring
  rw [h1, hddmScaledHeight_succ, hddmScaledHeight_add_mul_three_pow]
  have hdig : ternaryDigit (1 * 3 ^ n + j') n = 1 := by
    rw [ternaryDigit_def, add_comm (1 * 3 ^ n) j', Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hj]
  rw [hdig]; simp [add_comm]

/-- On the right third $2 \cdot 3^n + j'$ ($j' < 3^n$), the scaled height in generation $n + 1$
equals the generation-$n$ scaled height at $j'$. -/
theorem hddmScaledHeight_right {n j' : ℕ} (hj : j' < 3 ^ n) :
    hddmScaledHeight (n + 1) (2 * 3 ^ n + j') = hddmScaledHeight n j' := by
  rw [hddmScaledHeight_succ, hddmScaledHeight_add_mul_three_pow]
  have hdig : ternaryDigit (2 * 3 ^ n + j') n = 2 := by
    rw [ternaryDigit_def, add_comm (2 * 3 ^ n) j', Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hj]
  simp [hdig]

/-- The central site index $(3^n - 1) / 2$ of the HDDM in generation $n$. -/
def hddmCenter (n : ℕ) : ℕ := (3 ^ n - 1) / 2

/-- Definitional unfolding of `hddmCenter`. -/
theorem hddmCenter_def (n : ℕ) : hddmCenter n = (3 ^ n - 1) / 2 := by rfl

/-- Identity $2 \cdot \mathrm{hddmCenter}(n) + 1 = 3^n$ expressing that $3^n$ is odd with midpoint
`hddmCenter n`. -/
theorem two_mul_hddmCenter_add_one (n : ℕ) : 2 * hddmCenter n + 1 = 3 ^ n := by
  rw [hddmCenter_def, ← stanleySeq_two_pow_sub_one]
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hrew : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    rw [hrew, stanleySeq_two_mul_add_one]
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    omega

/-- The central site index `hddmCenter n` lies strictly below $3^n$. -/
theorem hddmCenter_lt (n : ℕ) : hddmCenter n < 3 ^ n := by
  have := two_mul_hddmCenter_add_one n; omega

/-- Recurrence $\mathrm{hddmCenter}(n + 1) = 3^n + \mathrm{hddmCenter}(n)$ placing the generation
$n + 1$ center at the center of the middle block. -/
theorem hddmCenter_succ (n : ℕ) : hddmCenter (n + 1) = 3 ^ n + hddmCenter n := by
  have h1 := two_mul_hddmCenter_add_one n
  have h2 := two_mul_hddmCenter_add_one (n + 1)
  have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
  omega

/-- Reflection symmetry of the HDDM scaled height profile about the center of the interval
$\{0, \dots, 3^n - 1\}$. -/
theorem hddmScaledHeight_reflect {n j' : ℕ} (hj : j' < 3 ^ n) :
    hddmScaledHeight n (3 ^ n - 1 - j') = hddmScaledHeight n j' := by
  induction n generalizing j' with
  | zero => simp
  | succ n ih =>
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    by_cases h1 : j' < 3 ^ n
    · have href : 3 ^ (n + 1) - 1 - j' = 2 * 3 ^ n + (3 ^ n - 1 - j') := by omega
      rw [href, hddmScaledHeight_right (by omega), hddmScaledHeight_left h1, ih h1]
    · by_cases h2 : j' < 2 * 3 ^ n
      · obtain ⟨k, hk, rfl⟩ : ∃ k < 3 ^ n, j' = 3 ^ n + k := ⟨j' - 3 ^ n, by omega, by omega⟩
        have href : 3 ^ (n + 1) - 1 - (3 ^ n + k) = 3 ^ n + (3 ^ n - 1 - k) := by omega
        rw [href, hddmScaledHeight_mid (by omega), hddmScaledHeight_mid hk, ih hk]
      · obtain ⟨k, hk, rfl⟩ : ∃ k < 3 ^ n, j' = 2 * 3 ^ n + k :=
          ⟨j' - 2 * 3 ^ n, by omega, by omega⟩
        have href : 3 ^ (n + 1) - 1 - (2 * 3 ^ n + k) = 3 ^ n - 1 - k := by omega
        rw [href, hddmScaledHeight_left (by omega), hddmScaledHeight_right hk, ih hk]

/-- The scaled height at the central site `hddmCenter n` equals `hddmCenter n = (3^n - 1) / 2`. -/
theorem hddmScaledHeight_center (n : ℕ) : hddmScaledHeight n (hddmCenter n) = hddmCenter n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hddmCenter_succ, hddmScaledHeight_mid (hddmCenter_lt n), ih]

/-- Every site in generation $n$ has scaled height at most `hddmCenter n`. -/
theorem hddmScaledHeight_le_center (n j' : ℕ) : hddmScaledHeight n j' ≤ hddmCenter n := by
  induction n with
  | zero => simp [hddmCenter]
  | succ n ih =>
    rw [hddmScaledHeight_succ, hddmCenter_succ]
    have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    by_cases h : ternaryDigit j' n = 1 <;> simp [h] <;> omega

/-- The central site `hddmCenter n` is the unique strict global maximum of `hddmScaledHeight n` on
$\{0, \dots, 3^n - 1\}$. -/
theorem hddmScaledHeight_lt_center_of_ne {n j' : ℕ} (hj : j' < 3 ^ n) (hne : j' ≠ hddmCenter n) :
    hddmScaledHeight n j' < hddmScaledHeight n (hddmCenter n) := by
  rw [hddmScaledHeight_center]
  induction n generalizing j' with
  | zero => have : hddmCenter 0 = 0 := rfl; omega
  | succ n ih =>
    rw [hddmCenter_succ]
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    by_cases h1 : j' < 3 ^ n
    · rw [hddmScaledHeight_left h1]; have := hddmScaledHeight_le_center n j'; omega
    · by_cases h2 : j' < 2 * 3 ^ n
      · obtain ⟨k, hk, rfl⟩ : ∃ k < 3 ^ n, j' = 3 ^ n + k := ⟨j' - 3 ^ n, by omega, by omega⟩
        rw [hddmScaledHeight_mid hk]
        have hlt := ih hk (fun hkeq ↦ hne (by rw [hddmCenter_succ, hkeq]))
        omega
      · obtain ⟨k, hk, rfl⟩ : ∃ k < 3 ^ n, j' = 2 * 3 ^ n + k :=
          ⟨j' - 2 * 3 ^ n, by omega, by omega⟩
        rw [hddmScaledHeight_right hk]; have := hddmScaledHeight_le_center n k; omega

/-- The unscaled real height $h_{j'}^{(n)} = 3^{-n} \cdot \mathrm{hddmScaledHeight}(n, j')$ of site
$j'$ in generation $n$ of the HDDM. -/
noncomputable def hddmHeight (n j' : ℕ) : ℝ := (hddmScaledHeight n j' : ℝ) / (3 : ℝ) ^ n

/-- Definitional unfolding of `hddmHeight`. -/
theorem hddmHeight_def (n j' : ℕ) :
    hddmHeight n j' = (hddmScaledHeight n j' : ℝ) / (3 : ℝ) ^ n := by rfl

/-- The $i$-th accessible height $h_i = 3^{-n} S_i \in H^{(n)}$ in generation $n$ of the HDDM. -/
noncomputable def hddmAccessibleHeight (n i : ℕ) : ℝ := (stanleySeq i : ℝ) / (3 : ℝ) ^ n

/-- Definitional unfolding of `hddmAccessibleHeight`. -/
theorem hddmAccessibleHeight_def (n i : ℕ) :
    hddmAccessibleHeight n i = (stanleySeq i : ℝ) / (3 : ℝ) ^ n := by rfl

/-- The maximal interface height $h_{\max}^{(n)} = \sum_{i=1}^n 3^{-i}$ in generation $n$. -/
noncomputable def hddmMaxHeight (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, (1 / 3 : ℝ) ^ i

/-- Definitional unfolding of `hddmMaxHeight`. -/
theorem hddmMaxHeight_def (n : ℕ) :
    hddmMaxHeight n = ∑ i ∈ Finset.Icc 1 n, (1 / 3 : ℝ) ^ i := by rfl

/-- Closed-form geometric-sum evaluation $h_{\max}^{(n)} = (1 - 3^{-n}) / 2$. -/
theorem hddmMaxHeight_eq (n : ℕ) : hddmMaxHeight n = (1 - (1 / 3 : ℝ) ^ n) / 2 := by
  induction n with
  | zero => simp [hddmMaxHeight]
  | succ n ih =>
    rw [hddmMaxHeight, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← hddmMaxHeight, ih,
      pow_succ]; ring

/-- The height at the central point `hddmCenter n` equals `hddmMaxHeight n`. -/
theorem hddmHeight_center_eq_hddmMaxHeight (n : ℕ) :
    hddmHeight n (hddmCenter n) = hddmMaxHeight n := by
  rw [hddmHeight_def, hddmScaledHeight_center, hddmMaxHeight_eq]
  have h2 : (2 : ℝ) * (hddmCenter n : ℝ) + 1 = (3 : ℝ) ^ n := by
    exact_mod_cast two_mul_hddmCenter_add_one n
  have hcenter : (hddmCenter n : ℝ) = ((3 : ℝ) ^ n - 1) / 2 := by linarith
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  rw [hcenter, one_div, inv_pow]; field_simp

/-- The maximal height $h_{\max}^{(n)}$ in generation $n$ is strictly bounded above by $1 / 2$. -/
theorem hddmMaxHeight_lt_half (n : ℕ) : hddmMaxHeight n < 1 / 2 := by
  rw [hddmMaxHeight_eq]; have : (0 : ℝ) < (1 / 3 : ℝ) ^ n := (by positivity); linarith

/-- The generation-$n$ height distribution $P^{(n)}(y = h_i) = (2 / 3)^n 2^{-s(i)}$. -/
noncomputable def hddmHeightProb (n i : ℕ) : ℝ :=
  (2 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(binaryOnes i : ℤ))

/-- Definitional unfolding of `hddmHeightProb`. -/
theorem hddmHeightProb_def (n i : ℕ) :
    hddmHeightProb n i = (2 / 3 : ℝ) ^ n * (2 : ℝ) ^ (-(binaryOnes i : ℤ)) := by rfl

private lemma card_filter_range_three_mod (b : ℕ) (hb : b < 2) :
    ((Finset.range 3).filter (fun r ↦ (if r = 1 then 1 else 0) = b)).card = 2 ^ (1 - b) := by
  have hb01 : b = 0 ∨ b = 1 := (by omega); rcases hb01 with rfl | rfl <;> decide

/-- In generation $n$, the number of sites $j' \in \{0, \dots, 3^n - 1\}$ with height index
$\mathrm{hddmHeightIndex}(n, j') = i$ equals $2^{n - s(i)}$ for every $i < 2^n$. -/
theorem card_hddmHeightIndex_eq {n i : ℕ} (hi : i < 2 ^ n) :
    ((Finset.range (3 ^ n)).filter (fun j' ↦ hddmHeightIndex n j' = i)).card =
      2 ^ (n - binaryOnes i) := by
  induction n generalizing i with
  | zero => have hi0 : i = 0 := (by omega); subst hi0; simp [hddmHeightIndex_def]
  | succ n ih =>
    have hdiv : i / 2 < 2 ^ n := by rw [pow_succ'] at hi; omega
    let Sq := (Finset.range (3 ^ n)).filter (fun q ↦ hddmHeightIndex n q = i / 2)
    let Sr := (Finset.range 3).filter (fun r ↦ (if r = 1 then 1 else 0) = i % 2)
    have hbij :
        ((Finset.range (3 ^ (n + 1))).filter (fun j' ↦ hddmHeightIndex (n + 1) j' = i)).card =
          (Sq ×ˢ Sr).card := by
      refine Finset.card_bij (fun j' _ ↦ (j' / 3, j' % 3)) ?_ ?_ ?_
      · intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_range, hddmHeightIndex_succ_div] at hj'
        simp only [Sq, Sr, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
        refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩ <;> (split_ifs at hj' ⊢ <;> omega)
      · intro j₁ _ j₂ _ h
        rcases Prod.ext_iff.mp h with ⟨hq, hr⟩; omega
      · rintro ⟨q, r⟩ hqr
        simp only [Sq, Sr, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hqr
        rcases hqr with ⟨⟨hq1, hq2⟩, ⟨hr1, hr2⟩⟩
        refine ⟨3 * q + r, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range, hddmHeightIndex_succ_div]
          have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
          have hmod : (3 * q + r) % 3 = r := by omega
          have hquo : (3 * q + r) / 3 = q := by omega
          rw [hmod, hquo, hq2, hr2]
          exact ⟨by omega, by omega⟩
        · ext <;> dsimp <;> omega
    rw [hbij, Finset.card_product]
    have hSq : Sq.card = 2 ^ (n - binaryOnes (i / 2)) := ih hdiv
    have hSr : Sr.card = 2 ^ (1 - i % 2) := card_filter_range_three_mod (i % 2) (by omega)
    rw [hSq, hSr, ← pow_add, binaryOnes_def i]
    congr 1
    have hle : binaryOnes (i / 2) ≤ n := binaryOnes_le_of_lt_two_pow hdiv
    omega

/-- The empirical fraction of sites in generation $n$ attaining the $i$-th accessible height
$h_i \in H^{(n)}$ equals `hddmHeightProb n i`. -/
theorem empirical_hddmHeight_eq_hddmHeightProb {n i : ℕ} (hi : i < 2 ^ n) :
    (((Finset.range (3 ^ n)).filter
        (fun j' ↦ hddmHeight n j' = hddmAccessibleHeight n i)).card : ℝ) /
      (3 : ℝ) ^ n = hddmHeightProb n i := by
  have hfilter :
      (Finset.range (3 ^ n)).filter (fun j' ↦ hddmHeight n j' = hddmAccessibleHeight n i) =
        (Finset.range (3 ^ n)).filter (fun j' ↦ hddmHeightIndex n j' = i) := by
    ext j'
    simp only [Finset.mem_filter, hddmHeight_def, hddmAccessibleHeight_def,
      hddmScaledHeight_eq_stanleySeq]
    have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
    rw [div_left_inj₀ h3, Nat.cast_inj, stanleySeq_injective.eq_iff]
  rw [hfilter, card_hddmHeightIndex_eq hi, hddmHeightProb_def]
  have hle : binaryOnes i ≤ n := binaryOnes_le_of_lt_two_pow hi
  rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, zpow_neg, zpow_natCast]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - binaryOnes i) * (2 : ℝ) ^ binaryOnes i := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have h2 : (2 : ℝ) ^ binaryOnes i ≠ 0 := by positivity
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  rw [hpow]; field_simp

/-- The height probabilities `hddmHeightProb n i` sum to $1$ over all $2^n$ accessible heights in
generation $n$. -/
theorem sum_hddmHeightProb (n : ℕ) :
    ∑ i ∈ Finset.range (2 ^ n), hddmHeightProb n i = 1 := by
  have hsum_nat :
      ∑ i ∈ Finset.range (2 ^ n),
        ((Finset.range (3 ^ n)).filter (fun j' ↦ hddmHeightIndex n j' = i)).card = 3 ^ n := by
    have hfib :=
      Finset.card_eq_sum_card_fiberwise
        (f := hddmHeightIndex n) (s := Finset.range (3 ^ n)) (t := Finset.range (2 ^ n))
        (fun j' _ ↦ Finset.mem_range.mpr (hddmHeightIndex_lt_two_pow n j'))
    simpa using hfib.symm
  have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
  calc
    ∑ i ∈ Finset.range (2 ^ n), hddmHeightProb n i
      = ∑ i ∈ Finset.range (2 ^ n),
          ((((Finset.range (3 ^ n)).filter
            (fun j' ↦ hddmHeight n j' = hddmAccessibleHeight n i)).card : ℝ) / (3 : ℝ) ^ n) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact (empirical_hddmHeight_eq_hddmHeightProb (Finset.mem_range.mp hi)).symm
    _ = (∑ i ∈ Finset.range (2 ^ n),
          (((Finset.range (3 ^ n)).filter
            (fun j' ↦ hddmHeightIndex n j' = i)).card : ℝ)) / (3 : ℝ) ^ n := by
        rw [← Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2; ext j'
        simp only [Finset.mem_filter, hddmHeight_def, hddmAccessibleHeight_def,
          hddmScaledHeight_eq_stanleySeq, div_left_inj₀ h3, Nat.cast_inj,
          stanleySeq_injective.eq_iff]
    _ = ((3 ^ n : ℕ) : ℝ) / (3 : ℝ) ^ n := by rw [← Nat.cast_sum, hsum_nat]
    _ = 1 := by rw [Nat.cast_pow, Nat.cast_ofNat, div_self h3]

/-! ### 4. Horizontal and Natural Visibility Graphs -/

/-- Two distinct nodes $i, j \in \mathrm{Fin}\,N$ possess mutual horizontal visibility with respect
to a series $x : \mathrm{Fin}\,N \to \alpha$ if every intermediate node $k$ strictly between $i$ and
$j$ satisfies $x_k < x_i$ and $x_k < x_j$. -/
def HorizVisible {N : ℕ} {α : Type*} [Preorder α] (x : Fin N → α) (i j : Fin N) : Prop :=
  i ≠ j ∧ ∀ k : Fin N, min i j < k → k < max i j → x k < x i ∧ x k < x j

/-- Definitional characterization of `HorizVisible`. -/
theorem horizVisible_iff {N : ℕ} {α : Type*} [Preorder α] (x : Fin N → α) (i j : Fin N) :
    HorizVisible x i j ↔
      i ≠ j ∧ ∀ k : Fin N, min i j < k → k < max i j → x k < x i ∧ x k < x j := by rfl

/-- Characterization of horizontal visibility when $i < j$. -/
theorem horizVisible_iff_of_lt {N : ℕ} {α : Type*} [Preorder α] (x : Fin N → α) {i j : Fin N}
    (hij : i < j) :
    HorizVisible x i j ↔ ∀ k : Fin N, i < k → k < j → x k < x i ∧ x k < x j := by
  rw [horizVisible_iff, min_eq_left (le_of_lt hij), max_eq_right (le_of_lt hij)]
  exact and_iff_right (ne_of_lt hij)

/-- The horizontal visibility graph (HVG) associated with a finite data series
$x : \mathrm{Fin}\,N \to \alpha$. -/
def horizontalVisibilityGraph {N : ℕ} {α : Type*} [Preorder α] (x : Fin N → α) :
    SimpleGraph (Fin N) where
  Adj := HorizVisible x
  symm := ⟨fun i j h ↦ by
    refine ⟨h.1.symm, fun k hk1 hk2 ↦ ?_⟩
    rw [min_comm] at hk1; rw [max_comm] at hk2
    exact (h.2 k hk1 hk2).symm⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩

@[simp] theorem horizontalVisibilityGraph_adj {N : ℕ} {α : Type*} [Preorder α] (x : Fin N → α)
    (i j : Fin N) :
    (horizontalVisibilityGraph x).Adj i j ↔ HorizVisible x i j := by rfl

/-- Decidability of adjacency in `horizontalVisibilityGraph x` when the strict order on $\alpha$ is
decidable. -/
instance instDecidableRelHorizontalVisibilityGraphAdj {N : ℕ} {α : Type*} [Preorder α]
    [DecidableLT α] (x : Fin N → α) :
    DecidableRel (horizontalVisibilityGraph x).Adj :=
  fun i j ↦
    decidable_of_iff _ ((horizontalVisibilityGraph_adj x i j).trans (horizVisible_iff x i j)).symm

/-- Nearest neighbors ($i + 1 = j$) in a finite series always have mutual horizontal visibility. -/
theorem horizontalVisibilityGraph_adj_succ {N : ℕ} {α : Type*} [Preorder α] (x : Fin N → α)
    {i j : Fin N} (h : i.val + 1 = j.val) :
    (horizontalVisibilityGraph x).Adj i j := by
  have hij : i < j := Fin.lt_def.mpr (by omega)
  rw [horizontalVisibilityGraph_adj, horizVisible_iff_of_lt x hij]
  intro k hik hkj; rw [Fin.lt_def] at hik hkj; omega

/-- The horizontal visibility graph is invariant under composition with any strictly monotone
map. -/
theorem horizontalVisibilityGraph_comp_strictMono {N : ℕ} {α β : Type*} [LinearOrder α]
    [Preorder β] (x : Fin N → α) {f : α → β} (hf : StrictMono f) :
    horizontalVisibilityGraph (f ∘ x) = horizontalVisibilityGraph x := by
  ext i j
  simp only [horizontalVisibilityGraph_adj, horizVisible_iff, Function.comp_apply, hf.lt_iff_lt]

/-- The horizontal visibility graph of a real series is invariant under positive affine
transformations $x_i \mapsto a x_i + b$ ($a > 0$). -/
theorem horizontalVisibilityGraph_affine {N : ℕ} (x : Fin N → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    horizontalVisibilityGraph (fun i ↦ a * x i + b) = horizontalVisibilityGraph x := by
  have hf : StrictMono (fun t : ℝ ↦ a * t + b) := fun u v huv ↦ by nlinarith
  exact horizontalVisibilityGraph_comp_strictMono x hf

/-- Two distinct nodes $i, j \in \mathrm{Fin}\,N$ possess mutual natural visibility with respect to
a real series $x : \mathrm{Fin}\,N \to \mathbb{R}$ if every intermediate datum $k$ lies strictly
below the line segment connecting $(i, x_i)$ and $(j, x_j)$. -/
def NatVisible {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) : Prop :=
  i ≠ j ∧ ∀ k : Fin N, min i j < k → k < max i j →
    x k < x (min i j) + (x (max i j) - x (min i j)) *
      (((k.val - (min i j).val : ℕ) : ℝ) / (((max i j).val - (min i j).val : ℕ) : ℝ))

/-- Definitional characterization of `NatVisible`. -/
theorem natVisible_iff {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    NatVisible x i j ↔
      i ≠ j ∧ ∀ k : Fin N, min i j < k → k < max i j →
        x k < x (min i j) + (x (max i j) - x (min i j)) *
          (((k.val - (min i j).val : ℕ) : ℝ) / (((max i j).val - (min i j).val : ℕ) : ℝ)) := by
  rfl

/-- The natural visibility graph (NVG) of a real series $x : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def naturalVisibilityGraph {N : ℕ} (x : Fin N → ℝ) : SimpleGraph (Fin N) where
  Adj := NatVisible x
  symm := ⟨fun i j h ↦ by
    refine ⟨h.1.symm, fun k hk1 hk2 ↦ ?_⟩
    rw [min_comm] at hk1 ⊢; rw [max_comm] at hk2 ⊢
    exact h.2 k hk1 hk2⟩
  loopless := ⟨fun i h ↦ h.1 rfl⟩

@[simp] theorem naturalVisibilityGraph_adj {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    (naturalVisibilityGraph x).Adj i j ↔ NatVisible x i j := by rfl

/-- The horizontal visibility graph of any real series is a subgraph of its natural visibility
graph, since horizontal visibility implies natural visibility. -/
theorem horizontalVisibilityGraph_le_naturalVisibilityGraph {N : ℕ} (x : Fin N → ℝ) :
    horizontalVisibilityGraph x ≤ naturalVisibilityGraph x := by
  intro i j h
  refine ⟨h.1, fun k hk1 hk2 ↦ ?_⟩
  obtain ⟨hki, hkj⟩ := h.2 k hk1 hk2
  have hmin : x k < x (min i j) := by rcases min_choice i j with hmin | hmin <;> simpa [hmin]
  have hmax : x k < x (max i j) := by rcases max_choice i j with hmax | hmax <;> simpa [hmax]
  rw [Fin.lt_def] at hk1 hk2
  set num : ℝ := ((k.val - (min i j).val : ℕ) : ℝ)
  set den : ℝ := (((max i j).val - (min i j).val : ℕ) : ℝ)
  have hnum_pos : 0 < num := Nat.cast_pos.mpr (by omega)
  have hnum_lt : num < den := Nat.cast_lt.mpr (by omega)
  have hden_pos : 0 < den := lt_trans hnum_pos hnum_lt
  have ht0 : 0 < num / den := div_pos hnum_pos hden_pos
  have ht1 : num / den < 1 := (div_lt_one hden_pos).mpr hnum_lt
  nlinarith

/-! ### 5. HDDM Visibility Graph, Ruler Function, Link Vector, and Block Matrices -/

/-- The horizontal visibility graph of generation $n$ of the HDDM on $3^n$ vertices. -/
def hddmGraph (n : ℕ) : SimpleGraph (Fin (3 ^ n)) :=
  horizontalVisibilityGraph (fun j : Fin (3 ^ n) ↦ hddmScaledHeight n j.val)

/-- Definitional unfolding of `hddmGraph`. -/
theorem hddmGraph_def (n : ℕ) :
    hddmGraph n = horizontalVisibilityGraph (fun j : Fin (3 ^ n) ↦ hddmScaledHeight n j.val) := by
  rfl

@[simp] theorem hddmGraph_adj (n : ℕ) (i j : Fin (3 ^ n)) :
    (hddmGraph n).Adj i j ↔
      HorizVisible (fun k : Fin (3 ^ n) ↦ hddmScaledHeight n k.val) i j := by rfl

/-- Decidability of adjacency in `hddmGraph n`. -/
instance instDecidableRelHddmGraphAdj (n : ℕ) : DecidableRel (hddmGraph n).Adj :=
  fun i j ↦ decidable_of_iff _ ((hddmGraph_adj n i j).trans (horizVisible_iff _ i j)).symm

/-- The HDDM visibility graph defined via scaled integer heights `hddmScaledHeight` coincides with
the HVG of the unscaled real height profile `hddmHeight`. -/
theorem hddmGraph_eq_real (n : ℕ) :
    hddmGraph n = horizontalVisibilityGraph (fun j : Fin (3 ^ n) ↦ hddmHeight n j.val) := by
  have hf : StrictMono (fun m : ℕ ↦ (m : ℝ) / (3 : ℝ) ^ n) := fun a b hab ↦
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)
  exact (horizontalVisibilityGraph_comp_strictMono
    (fun j : Fin (3 ^ n) ↦ hddmScaledHeight n j.val) hf).symm

/-- The $3^n \times 3^n$ adjacency matrix $A^{(n)}$ of `hddmGraph n`. -/
def hddmAdjMatrix (n : ℕ) : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℕ :=
  Matrix.of (fun i j ↦ if (hddmGraph n).Adj i j then 1 else 0)

/-- Definitional unfolding of `hddmAdjMatrix`. -/
theorem hddmAdjMatrix_def (n : ℕ) :
    hddmAdjMatrix n = Matrix.of (fun i j ↦ if (hddmGraph n).Adj i j then 1 else 0) := by rfl

@[simp] theorem hddmAdjMatrix_apply (n : ℕ) (i j : Fin (3 ^ n)) :
    hddmAdjMatrix n i j = if (hddmGraph n).Adj i j then 1 else 0 := by rfl

/-- The ruler function $a(m)$ (OEIS A001511), giving the exponent of the largest power of $2$
dividing $2m$ for $m \ge 1$ (and $a(0) = 0$). -/
def rulerFunc (m : ℕ) : ℕ :=
  if m = 0 then 0 else if m % 2 = 1 then 1 else 1 + rulerFunc (m / 2)

/-- Single-step unfolding of `rulerFunc`. -/
theorem rulerFunc_def (m : ℕ) :
    rulerFunc m = if m = 0 then 0 else if m % 2 = 1 then 1 else 1 + rulerFunc (m / 2) := by
  rw [rulerFunc]

@[simp] theorem rulerFunc_zero : rulerFunc 0 = 0 := by rw [rulerFunc]; rfl

@[simp] theorem rulerFunc_one : rulerFunc 1 = 1 := by rw [rulerFunc_def]; decide

/-- Recurrence $a(2m + 1) = 1$ for odd inputs to the ruler function. -/
@[simp] theorem rulerFunc_two_mul_add_one (m : ℕ) : rulerFunc (2 * m + 1) = 1 := by
  rw [rulerFunc_def]; have hmod : (2 * m + 1) % 2 = 1 := (by omega); simp [hmod]

/-- Recurrence $a(2m) = 1 + a(m)$ for positive even inputs to the ruler function. -/
@[simp] theorem rulerFunc_two_mul {m : ℕ} (hm : 0 < m) : rulerFunc (2 * m) = 1 + rulerFunc m := by
  rw [rulerFunc_def]
  have hne : 2 * m ≠ 0 := by omega
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [hne, hmod, hdiv]

/-- Twice the shift $\Xi_{k,i}$, given by $2 \Xi_{k,i} = 3^k + 3i + \sum_{m=1}^i 3^{a(m)}$. -/
def xiShiftTwice (k i : ℕ) : ℕ := 3 ^ k + 3 * i + ∑ m ∈ Finset.Icc 1 i, 3 ^ rulerFunc m

/-- Definitional unfolding of `xiShiftTwice`. -/
theorem xiShiftTwice_def (k i : ℕ) :
    xiShiftTwice k i = 3 ^ k + 3 * i + ∑ m ∈ Finset.Icc 1 i, 3 ^ rulerFunc m := by rfl

/-- The rational shift $\Xi_{k,i} = \frac{1}{2}(3^k + 3i + \sum_{m=1}^i 3^{a(m)})$ locating the
$i$-th pair of nonzero entries in the link vector $\vec{v}^{(k)}$. -/
noncomputable def xiShift (k i : ℕ) : ℚ := (xiShiftTwice k i : ℚ) / 2

/-- Explicit formula for `xiShift`. -/
theorem xiShift_def (k i : ℕ) :
    xiShift k i =
      ((3 ^ k : ℚ) + 3 * (i : ℚ) + ∑ m ∈ Finset.Icc 1 i, (3 : ℚ) ^ rulerFunc m) / 2 := by
  unfold xiShift xiShiftTwice; push_cast; rfl

/-- The link vector $\vec{v}^{(n)} : \mathrm{Fin}(3^n) \to \mathbb{N}$ forming the first row of the
inter-block coupling matrix $C^{(n)}$, defined recursively by $\vec{v}^{(0)} = (1)$ and
$\vec{v}^{(n+1)} = (\vec{0}, \vec{v}^{(n)}, \vec{v}^{(n)})$. -/
def hddmLinkVec : ∀ n : ℕ, Fin (3 ^ n) → ℕ
  | 0, _ => 1
  | n + 1, j =>
    if _ : j.val < 3 ^ n then 0
    else if _ : j.val < 2 * 3 ^ n then hddmLinkVec n ⟨j.val - 3 ^ n, by omega⟩
    else hddmLinkVec n ⟨j.val - 2 * 3 ^ n, by omega⟩

/-- Base case $\vec{v}^{(0)}_j = 1$. -/
theorem hddmLinkVec_zero (j : Fin (3 ^ 0)) : hddmLinkVec 0 j = 1 := by rfl

/-- On the left third $j < 3^n$, the link vector $\vec{v}^{(n+1)}$ vanishes. -/
theorem hddmLinkVec_succ_left {n : ℕ} (j : Fin (3 ^ (n + 1))) (hj : j.val < 3 ^ n) :
    hddmLinkVec (n + 1) j = 0 := by simp [hddmLinkVec, hj]

/-- On the middle third $3^n + j$ ($j < 3^n$), $\vec{v}^{(n+1)}$ reproduces $\vec{v}^{(n)}$. -/
theorem hddmLinkVec_succ_mid {n : ℕ} (j : Fin (3 ^ n)) :
    hddmLinkVec (n + 1) ⟨3 ^ n + j.val, by have := j.isLt; ring_nf; omega⟩ = hddmLinkVec n j := by
  have hj1 : ¬ 3 ^ n + j.val < 3 ^ n := by omega
  have hj2 : 3 ^ n + j.val < 2 * 3 ^ n := by omega
  simp [hddmLinkVec, hj1, hj2]

/-- On the right third $2 \cdot 3^n + j$ ($j < 3^n$), $\vec{v}^{(n+1)}$ reproduces
$\vec{v}^{(n)}$. -/
theorem hddmLinkVec_succ_right {n : ℕ} (j : Fin (3 ^ n)) :
    hddmLinkVec (n + 1) ⟨2 * 3 ^ n + j.val, by have := j.isLt; ring_nf; omega⟩ =
      hddmLinkVec n j := by
  have hj1 : ¬ 2 * 3 ^ n + j.val < 3 ^ n := by omega
  have hj2 : ¬ 2 * 3 ^ n + j.val < 2 * 3 ^ n := by omega
  simp [hddmLinkVec, hj1, hj2]

/-- The sum of entries (number of nonzero elements) of the link vector $\vec{v}^{(n)}$ is $2^n$. -/
theorem sum_hddmLinkVec (n : ℕ) : ∑ j : Fin (3 ^ n), hddmLinkVec n j = 2 ^ n := by
  induction n with
  | zero => simp [hddmLinkVec_zero]
  | succ n ih =>
    let f : ℕ → ℕ := fun m ↦ if hm : m < 3 ^ (n + 1) then hddmLinkVec (n + 1) ⟨m, hm⟩ else 0
    have hsum : ∑ j : Fin (3 ^ (n + 1)), hddmLinkVec (n + 1) j =
        ∑ m ∈ Finset.range (3 ^ (n + 1)), f m := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [f, j.isLt]
    have hpow : 3 ^ (n + 1) = (3 ^ n + 3 ^ n) + 3 ^ n := by ring
    rw [hsum, hpow, Finset.sum_range_add, Finset.sum_range_add]
    have hleft : ∑ x ∈ Finset.range (3 ^ n), f x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      have hx' : x < 3 ^ (n + 1) := by omega
      simp [f, hx', hddmLinkVec_succ_left ⟨x, hx'⟩ hx]
    have hmid : ∑ x ∈ Finset.range (3 ^ n), f (3 ^ n + x) = 2 ^ n := by
      rw [← ih, ← Fin.sum_univ_eq_sum_range (fun x ↦ f (3 ^ n + x))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj' : 3 ^ n + j.val < 3 ^ (n + 1) := by have := j.isLt; omega
      simpa [f, hj'] using hddmLinkVec_succ_mid j
    have hright : ∑ x ∈ Finset.range (3 ^ n), f (3 ^ n + 3 ^ n + x) = 2 ^ n := by
      rw [← ih, ← Fin.sum_univ_eq_sum_range (fun x ↦ f (3 ^ n + 3 ^ n + x))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h2 : 3 ^ n + 3 ^ n + j.val = 2 * 3 ^ n + j.val := by ring
      have hj' : 2 * 3 ^ n + j.val < 3 ^ (n + 1) := by have := j.isLt; omega
      rw [h2]; simpa [f, hj'] using hddmLinkVec_succ_right j
    rw [hleft, hmid, hright]; ring

/-- The $N \times N$ anti-diagonal exchange matrix $J$ with $J_{i,j} = \delta_{i+j+1, N}$. -/
def exchangeMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℕ :=
  Matrix.of (fun i j ↦ if i.val + j.val + 1 = N then 1 else 0)

/-- Definitional unfolding of `exchangeMatrix`. -/
theorem exchangeMatrix_def (N : ℕ) :
    exchangeMatrix N = Matrix.of (fun i j ↦ if i.val + j.val + 1 = N then 1 else 0) := by rfl

@[simp] theorem exchangeMatrix_apply (N : ℕ) (i j : Fin N) :
    exchangeMatrix N i j = if i.val + j.val + 1 = N then 1 else 0 := by rfl

/-- The $3^n \times 3^n$ coupling matrix $C^{(n)}$ with first row $\vec{v}^{(n)}$ and zero below. -/
def hddmBlockC (n : ℕ) : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℕ :=
  Matrix.of (fun i j ↦ if i.val = 0 then hddmLinkVec n j else 0)

/-- Definitional unfolding of `hddmBlockC`. -/
theorem hddmBlockC_def (n : ℕ) :
    hddmBlockC n = Matrix.of (fun i j ↦ if i.val = 0 then hddmLinkVec n j else 0) := by rfl

@[simp] theorem hddmBlockC_apply (n : ℕ) (i j : Fin (3 ^ n)) :
    hddmBlockC n i j = if i.val = 0 then hddmLinkVec n j else 0 := by rfl

/-- The off-diagonal coupling block $B^{(n)} = J^{(n)} (C^{(n)})^{\mathsf{T}} J^{(n)}$ of
$A^{(n+1)}$. -/
def hddmBlockB (n : ℕ) : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℕ :=
  exchangeMatrix (3 ^ n) * (hddmBlockC n).transpose * exchangeMatrix (3 ^ n)

/-- Definitional unfolding of `hddmBlockB`. -/
theorem hddmBlockB_def (n : ℕ) :
    hddmBlockB n = exchangeMatrix (3 ^ n) * (hddmBlockC n).transpose * exchangeMatrix (3 ^ n) := by
  rfl

/-- Left multiplication by the exchange matrix reverses row indices. -/
theorem exchangeMatrix_mul_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℕ) (i j : Fin N) :
    (exchangeMatrix N * M) i j = M ⟨N - 1 - i.val, by omega⟩ j := by
  rw [Matrix.mul_apply]
  let i' : Fin N := ⟨N - 1 - i.val, by omega⟩
  rw [Finset.sum_eq_single i']
  · have hi' : i.val + i'.val + 1 = N := by dsimp [i']; omega
    simp [hi', i']
  · intro k _ hk
    have hne : i.val + k.val + 1 ≠ N := fun heq ↦ hk (by ext; dsimp [i']; omega)
    simp [hne]
  · exact fun h ↦ (h (Finset.mem_univ i')).elim

/-- Right multiplication by the exchange matrix reverses column indices. -/
theorem mul_exchangeMatrix_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℕ) (i j : Fin N) :
    (M * exchangeMatrix N) i j = M i ⟨N - 1 - j.val, by omega⟩ := by
  rw [Matrix.mul_apply]
  let j' : Fin N := ⟨N - 1 - j.val, by omega⟩
  rw [Finset.sum_eq_single j']
  · have hj' : j'.val + j.val + 1 = N := by dsimp [j']; omega
    simp [hj', j']
  · intro k _ hk
    have hne : k.val + j.val + 1 ≠ N := fun heq ↦ hk (by ext; dsimp [j']; omega)
    simp [hne]
  · exact fun h ↦ (h (Finset.mem_univ j')).elim

@[simp] theorem hddmBlockB_apply (n : ℕ) (i j : Fin (3 ^ n)) :
    hddmBlockB n i j =
      if j.val + 1 = 3 ^ n then hddmLinkVec n ⟨3 ^ n - 1 - i.val, by omega⟩ else 0 := by
  rw [hddmBlockB_def, mul_exchangeMatrix_apply, exchangeMatrix_mul_apply, Matrix.transpose_apply,
    hddmBlockC_apply]
  have hcond : (3 ^ n - 1 - j.val = 0) ↔ (j.val + 1 = 3 ^ n) := by have := j.isLt; omega
  simp [hcond]

end Papers.arxiv_2202_05125

end
