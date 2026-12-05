module

/- Source paper attribution (adapted work):
Author: Mykhailo Zarichnyi
Title: There is no universal proper metric spaces for asymptotic dimension 1
Source: arXiv:2211.10761 (2022-11-19), https://arxiv.org/abs/2211.10761
Copyright © 2022 Mykhailo Zarichnyi (retained under the license).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed without warranties (see Section 5 of CC BY 4.0).
Modifications: this Lean 4 module is an AI-generated formalization adapted from the source
preprint; no endorsement by the original author is implied. -/

public import Papers.arxiv_2211_10761.Defs

/-!
# Packing Capacity and Dominating Growth Functions on Proper Metric Spaces

This module formalizes the ball-packing capacity function $\Phi(r)$, its affine shifts
$\Phi_n(r) = \Phi(n r + n)$, and a nondecreasing growth function
$\Psi : [0, \infty) \to [0, \infty)$ dominating every $\Phi_n$ at infinity, following Section 3 of
Mykhailo Zarichnyi, *There is no universal proper metric spaces for asymptotic dimension 1*
(`arXiv:2211.10761`, dated 2022-11-19), strictly inside `namespace Papers.arxiv_2211_10761`.

Given a proper metric space $X$ and a base point $x_0 \in X$, every $1$-separated subset of the
open ball $B_r(x_0)$ is finite of uniformly bounded cardinality, so
$$\Phi(r) = \sup\{|A| \mid A \subseteq B_r(x_0)\text{ is }1\text{-separated}\}$$
is attained as a natural-number maximum (`packingPhi`, `packingPhi_mem_packingCardSet`,
`ncard_le_packingPhi`, `encard_le_packingPhi`). From the shifted family
$\Phi_n(r) = \Phi(n r + n)$ (`packingPhiShift`), diagonalization produces a positive monotone
sequence `dominatingGrowthSeq` and step function `dominatingGrowthPsi` satisfying
$\lim_{r \to \infty} \Psi(r) / \Phi_n(r) = \infty$ for every $n \ge 1$
(`tendsto_dominatingGrowthPsi_div_packingPhiShift`, `exists_monotone_dominating_growth`) and
refuting uniform integer domination $\Psi(n) \le \Phi_m(n)$ for every $m \ge 1$
(`not_forall_dominatingGrowthSeq_le_packingPhiShift`).

## Main declarations

- `packingCardSet`, `packingPhi`: cardinalities of finite $1$-separated subsets of
  `Metric.ball x₀ r` and their supremum $\Phi(r)$.
- `bddAbove_packingCardSet`, `nonempty_packingCardSet`, `packingPhi_mem_packingCardSet`,
  `one_le_packingPhi`, `ncard_le_packingPhi`, `encard_le_packingPhi`, `packingPhi_mono`,
  `packingPhi_of_nonpos`: well-definedness, attainment, positivity, upper-bound properties, and
  monotonicity of $\Phi$.
- `packingPhiShift`, `one_le_packingPhiShift`, `packingPhiShift_mono`, `ncard_le_packingPhiShift`:
  shifted packing capacities $\Phi_n(r) = \Phi(n r + n)$.
- `dominatingGrowthSeq`, `dominatingGrowthPsi`: diagonalizing growth sequence on `ℕ` and
  nondecreasing step extension $\Psi(r)$ on `ℝ`.
- `one_le_dominatingGrowthSeq`, `monotone_dominatingGrowthSeq`, `one_le_dominatingGrowthPsi`,
  `nonneg_dominatingGrowthPsi`, `monotone_dominatingGrowthPsi`, `dominatingGrowthPsi_natCast`,
  `unbounded_dominatingGrowthSeq`: positivity, monotonicity, integer-cast compatibility, and
  unboundedness of $\Psi$.
- `mul_packingPhiShift_add_one_le_dominatingGrowthSeq`,
  `tendsto_dominatingGrowthPsi_div_packingPhiShift`, `exists_monotone_dominating_growth`,
  `not_forall_dominatingGrowthSeq_le_packingPhiShift`: super-linear domination
  $\lim_{r \to \infty} \Psi(r) / \Phi_n(r) = \infty$ and its discrete contradiction corollary.
- `three_le_packingPhi_real`, `dominatingGrowthSeq_pos_real`: concrete sanity witnesses on `ℝ`.

## Source correspondence

References to `arXiv:2211.10761` (dated 2022-11-19), Section 3 (`main.tex`, lines 138–140):
- Ball-packing capacity $\Phi(r)$ (`main.tex`, line 138): `packingCardSet`, `packingPhi`,
  `bddAbove_packingCardSet`, `packingPhi_mem_packingCardSet`, `ncard_le_packingPhi`,
  `encard_le_packingPhi`, `packingPhi_mono`.
- Shifted capacities $\Phi_n(r) = \Phi(n r + n)$ and dominating function $\Psi$ (`main.tex`,
  line 140): `packingPhiShift`, `dominatingGrowthSeq`, `dominatingGrowthPsi`,
  `monotone_dominatingGrowthPsi`, `tendsto_dominatingGrowthPsi_div_packingPhiShift`,
  `exists_monotone_dominating_growth`, `not_forall_dominatingGrowthSeq_le_packingPhiShift`.

## Formalization notes

None.
-/

public section

open Filter Set Metric

namespace Papers.arxiv_2211_10761

/-! ### 1. Ball-Packing Capacity $\Phi(r)$ -/

section PackingDefs

variable {X : Type*} [MetricSpace X]

/-- The set of cardinalities of finite `1`-separated subsets contained in the open ball
`Metric.ball x₀ r`. -/
@[expose] def packingCardSet (x₀ : X) (r : ℝ) : Set ℕ :=
  {k : ℕ | ∃ A : Set X, A ⊆ Metric.ball x₀ r ∧ Metric.IsSeparatedBy 1 A ∧ A.Finite ∧ A.ncard = k}

/-- Explicit equational unfolding of `packingCardSet`. -/
lemma packingCardSet_def (x₀ : X) (r : ℝ) :
    packingCardSet x₀ r =
      {k : ℕ | ∃ A : Set X,
        A ⊆ Metric.ball x₀ r ∧ Metric.IsSeparatedBy 1 A ∧ A.Finite ∧ A.ncard = k} :=
  rfl

@[simp, grind =]
lemma mem_packingCardSet_iff {x₀ : X} {r : ℝ} {k : ℕ} :
    k ∈ packingCardSet x₀ r ↔
      ∃ A : Set X, A ⊆ Metric.ball x₀ r ∧ Metric.IsSeparatedBy 1 A ∧ A.Finite ∧ A.ncard = k :=
  Iff.rfl

/-- The empty set witnesses `0 ∈ packingCardSet x₀ r` for every radius `r : ℝ`. -/
lemma zero_mem_packingCardSet (x₀ : X) (r : ℝ) : 0 ∈ packingCardSet x₀ r :=
  ⟨∅, empty_subset _, .empty, finite_empty, ncard_empty X⟩

/-- For `0 < r`, the singleton `{x₀}` witnesses `1 ∈ packingCardSet x₀ r`. -/
lemma one_mem_packingCardSet (x₀ : X) {r : ℝ} (hr : 0 < r) : 1 ∈ packingCardSet x₀ r :=
  ⟨{x₀}, singleton_subset_iff.mpr (mem_ball_self hr), .singleton, finite_singleton x₀,
    ncard_singleton x₀⟩

/-- `packingCardSet x₀ r` is nonempty for every base point `x₀` and radius `r`. -/
theorem nonempty_packingCardSet (x₀ : X) (r : ℝ) : (packingCardSet x₀ r).Nonempty :=
  ⟨0, zero_mem_packingCardSet x₀ r⟩

/-- The `1`-separated ball-packing capacity
$\Phi(r) = \sup\{|A| \mid A \subseteq B_r(x_0)\text{ is finite and }1\text{-separated}\}$. -/
@[expose] noncomputable def packingPhi (x₀ : X) (r : ℝ) : ℕ :=
  sSup (packingCardSet x₀ r)

/-- Explicit equational unfolding of `packingPhi`. -/
lemma packingPhi_def (x₀ : X) (r : ℝ) :
    packingPhi x₀ r = sSup (packingCardSet x₀ r) :=
  rfl

/-- When `r ≤ 0`, the open ball `Metric.ball x₀ r` is empty, so `packingPhi x₀ r = 0`. -/
theorem packingPhi_of_nonpos (x₀ : X) {r : ℝ} (hr : r ≤ 0) : packingPhi x₀ r = 0 := by
  have hset : packingCardSet x₀ r = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (zero_mem_packingCardSet x₀ r))
    rintro k ⟨A, hA, -, -, rfl⟩
    rw [ball_eq_empty.mpr hr, subset_empty_iff] at hA
    simp only [hA, ncard_empty, mem_singleton_iff]
  rw [packingPhi, hset, csSup_singleton]

end PackingDefs

section PackingProper

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- In a proper metric space, the set of `1`-separated packing cardinalities inside
`Metric.ball x₀ r` is bounded above. -/
theorem bddAbove_packingCardSet (x₀ : X) (r : ℝ) : BddAbove (packingCardSet x₀ r) := by
  obtain ⟨N, hN⟩ := ProperSpace.exists_nat_ncard_le_of_isSeparatedBy_ball x₀ r one_pos
  refine ⟨N, ?_⟩
  rintro k ⟨A, hA, hsep, -, rfl⟩
  exact (hN A hA hsep).2

/-- In a proper metric space, the supremum `packingPhi x₀ r` is attained by a finite `1`-separated
subset of `Metric.ball x₀ r`. -/
theorem packingPhi_mem_packingCardSet (x₀ : X) (r : ℝ) :
    packingPhi x₀ r ∈ packingCardSet x₀ r :=
  Nat.sSup_mem (nonempty_packingCardSet x₀ r) (bddAbove_packingCardSet x₀ r)

/-- For every positive radius `0 < r`, `packingPhi x₀ r` is at least `1`. -/
theorem one_le_packingPhi (x₀ : X) {r : ℝ} (hr : 0 < r) : 1 ≤ packingPhi x₀ r :=
  le_csSup (bddAbove_packingCardSet x₀ r) (one_mem_packingCardSet x₀ hr)

/-- Every `1`-separated subset `A ⊆ Metric.ball x₀ r` in a proper metric space is finite and has
cardinality `A.ncard ≤ packingPhi x₀ r`. -/
theorem ncard_le_packingPhi {x₀ : X} {r : ℝ} {A : Set X}
    (hA : A ⊆ Metric.ball x₀ r) (hsep : IsSeparatedBy 1 A) :
    A.Finite ∧ A.ncard ≤ packingPhi x₀ r := by
  obtain ⟨N, hN⟩ := ProperSpace.exists_nat_ncard_le_of_isSeparatedBy_ball x₀ r one_pos
  have hfin : A.Finite := (hN A hA hsep).1
  exact ⟨hfin, le_csSup (bddAbove_packingCardSet x₀ r) ⟨A, hA, hsep, hfin, rfl⟩⟩

/-- Every `1`-separated subset `A ⊆ Metric.ball x₀ r` in a proper metric space has extended
cardinality `A.encard ≤ packingPhi x₀ r`. -/
theorem encard_le_packingPhi {x₀ : X} {r : ℝ} {A : Set X}
    (hA : A ⊆ Metric.ball x₀ r) (hsep : IsSeparatedBy 1 A) :
    A.encard ≤ packingPhi x₀ r := by
  obtain ⟨hfin, hle⟩ := ncard_le_packingPhi hA hsep
  rw [← hfin.cast_ncard_eq]
  exact Nat.cast_le.mpr hle

/-- In a proper metric space, `packingPhi x₀` is monotone in the radius. -/
theorem packingPhi_mono (x₀ : X) : Monotone (packingPhi x₀) := by
  intro r₁ r₂ hr
  refine csSup_le_csSup (bddAbove_packingCardSet x₀ r₂) (nonempty_packingCardSet x₀ r₁) ?_
  rintro k ⟨A, hA, hsep, hfin, rfl⟩
  exact ⟨A, hA.trans (ball_subset_ball hr), hsep, hfin, rfl⟩

end PackingProper

/-! ### 2. Shifted Packing Functions $\Phi_n(r) = \Phi(n r + n)$ -/

section ShiftedPackingDefs

variable {X : Type*} [MetricSpace X]

/-- The affinely rescaled ball-packing capacity $\Phi_n(r) = \Phi(n r + n)$. -/
@[expose] noncomputable def packingPhiShift (x₀ : X) (n : ℕ) (r : ℝ) : ℕ :=
  packingPhi x₀ ((n : ℝ) * r + n)

/-- Explicit equational unfolding of `packingPhiShift`. -/
lemma packingPhiShift_def (x₀ : X) (n : ℕ) (r : ℝ) :
    packingPhiShift x₀ n r = packingPhi x₀ ((n : ℝ) * r + n) :=
  rfl

@[simp, grind =]
lemma packingPhiShift_zero (x₀ : X) (r : ℝ) : packingPhiShift x₀ 0 r = 0 := by
  simp only [packingPhiShift, Nat.cast_zero, zero_mul, add_zero]
  exact packingPhi_of_nonpos x₀ le_rfl

end ShiftedPackingDefs

section ShiftedPackingProper

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- For `1 ≤ n` and `0 < r`, the shifted packing capacity `packingPhiShift x₀ n r` is at least
`1`. -/
theorem one_le_packingPhiShift (x₀ : X) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    1 ≤ packingPhiShift x₀ n r := by
  have hn_cast : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  exact one_le_packingPhi x₀ (by nlinarith)

/-- For each scale `n : ℕ`, `packingPhiShift x₀ n` is monotone on `ℝ`. -/
theorem packingPhiShift_mono (x₀ : X) (n : ℕ) : Monotone (packingPhiShift x₀ n) := by
  intro r₁ r₂ hr
  refine packingPhi_mono x₀ ?_
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- Every `1`-separated subset `A ⊆ Metric.ball x₀ (n * r + n)` in a proper metric space is finite
and satisfies `A.ncard ≤ packingPhiShift x₀ n r`. -/
theorem ncard_le_packingPhiShift {x₀ : X} {n : ℕ} {r : ℝ} {A : Set X}
    (hA : A ⊆ Metric.ball x₀ ((n : ℝ) * r + n)) (hsep : IsSeparatedBy 1 A) :
    A.Finite ∧ A.ncard ≤ packingPhiShift x₀ n r :=
  ncard_le_packingPhi hA hsep

end ShiftedPackingProper

/-! ### 3. Dominating Nondecreasing Growth Function $\Psi$ -/

section DominatingGrowthDefs

variable {X : Type*} [MetricSpace X]

/-- Recursive diagonalizing sequence dominating all shifted packing capacities
`packingPhiShift x₀ n` simultaneously with super-linear margin. -/
@[expose] noncomputable def dominatingGrowthSeq (x₀ : X) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    max (dominatingGrowthSeq x₀ k)
      ((k + 1) * ((Finset.range (k + 2)).sup (fun n ↦ packingPhiShift x₀ n (k + 2)) + 1))

@[simp, grind =]
lemma dominatingGrowthSeq_zero (x₀ : X) : dominatingGrowthSeq x₀ 0 = 1 :=
  rfl

/-- Explicit successor recurrence for `dominatingGrowthSeq`. -/
lemma dominatingGrowthSeq_succ (x₀ : X) (k : ℕ) :
    dominatingGrowthSeq x₀ (k + 1) =
      max (dominatingGrowthSeq x₀ k)
        ((k + 1) * ((Finset.range (k + 2)).sup (fun n ↦ packingPhiShift x₀ n (k + 2)) + 1)) :=
  rfl

/-- Nondecreasing step-function extension $\Psi(r) = \Psi_{\mathbb{N}}(\lfloor r \rfloor_+)$ of
`dominatingGrowthSeq` to `ℝ`. -/
@[expose] noncomputable def dominatingGrowthPsi (x₀ : X) (r : ℝ) : ℝ :=
  (dominatingGrowthSeq x₀ ⌊r⌋₊ : ℝ)

/-- Explicit equational unfolding of `dominatingGrowthPsi`. -/
lemma dominatingGrowthPsi_def (x₀ : X) (r : ℝ) :
    dominatingGrowthPsi x₀ r = (dominatingGrowthSeq x₀ ⌊r⌋₊ : ℝ) :=
  rfl

/-- `dominatingGrowthSeq x₀` is monotone on `ℕ`. -/
theorem monotone_dominatingGrowthSeq (x₀ : X) : Monotone (dominatingGrowthSeq x₀) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

/-- Every value of `dominatingGrowthSeq x₀` is at least `1`. -/
theorem one_le_dominatingGrowthSeq (x₀ : X) (k : ℕ) : 1 ≤ dominatingGrowthSeq x₀ k := by
  simpa only [dominatingGrowthSeq_zero] using monotone_dominatingGrowthSeq x₀ (Nat.zero_le k)

/-- Every value of `dominatingGrowthPsi x₀` is at least `1`. -/
theorem one_le_dominatingGrowthPsi (x₀ : X) (r : ℝ) : 1 ≤ dominatingGrowthPsi x₀ r :=
  Nat.one_le_cast.mpr (one_le_dominatingGrowthSeq x₀ ⌊r⌋₊)

/-- `dominatingGrowthPsi x₀` is everywhere nonnegative on `ℝ`. -/
theorem nonneg_dominatingGrowthPsi (x₀ : X) (r : ℝ) : 0 ≤ dominatingGrowthPsi x₀ r :=
  Nat.cast_nonneg _

/-- `dominatingGrowthPsi x₀` is monotone on `ℝ`. -/
theorem monotone_dominatingGrowthPsi (x₀ : X) : Monotone (dominatingGrowthPsi x₀) :=
  fun _ _ hr ↦ Nat.cast_le.mpr (monotone_dominatingGrowthSeq x₀ (Nat.floor_mono hr))

@[simp, grind =]
theorem dominatingGrowthPsi_natCast (x₀ : X) (n : ℕ) :
    dominatingGrowthPsi x₀ n = (dominatingGrowthSeq x₀ n : ℝ) := by
  simp only [dominatingGrowthPsi, Nat.floor_natCast]

/-- `dominatingGrowthSeq x₀` is unbounded above on positive integers. -/
theorem unbounded_dominatingGrowthSeq (x₀ : X) (C : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ C < dominatingGrowthSeq x₀ n := by
  refine ⟨C + 1, Nat.le_add_left 1 C, ?_⟩
  have hmax :
      (C + 1) * ((Finset.range (C + 2)).sup (fun n ↦ packingPhiShift x₀ n (C + 2)) + 1) ≤
        dominatingGrowthSeq x₀ (C + 1) :=
    le_max_right _ _
  have hpos : 1 ≤ (Finset.range (C + 2)).sup (fun n ↦ packingPhiShift x₀ n (C + 2)) + 1 :=
    Nat.le_add_left 1 _
  have hmul :
      C + 1 ≤ (C + 1) * ((Finset.range (C + 2)).sup (fun n ↦ packingPhiShift x₀ n (C + 2)) + 1) :=
    Nat.le_mul_of_pos_right (C + 1) hpos
  omega

end DominatingGrowthDefs

section DominatingGrowthProper

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- Pointwise diagonal domination bound: whenever `n ≤ k + 1` and `r ≤ (k : ℝ) + 2`,
`dominatingGrowthSeq x₀ (k + 1)` dominates `(k + 1) * (packingPhiShift x₀ n r + 1)`. -/
theorem mul_packingPhiShift_add_one_le_dominatingGrowthSeq (x₀ : X) {n k : ℕ} (hn : n ≤ k + 1)
    {r : ℝ} (hr : r ≤ (k : ℝ) + 2) :
    (k + 1) * (packingPhiShift x₀ n r + 1) ≤ dominatingGrowthSeq x₀ (k + 1) := by
  have hmono : packingPhiShift x₀ n r ≤ packingPhiShift x₀ n (k + 2) :=
    packingPhiShift_mono x₀ n hr
  have hsup :
      packingPhiShift x₀ n (k + 2) ≤
        (Finset.range (k + 2)).sup (fun j ↦ packingPhiShift x₀ j (k + 2)) :=
    Finset.le_sup (f := fun j ↦ packingPhiShift x₀ j (k + 2))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  have hmul :
      (k + 1) * (packingPhiShift x₀ n r + 1) ≤
        (k + 1) * ((Finset.range (k + 2)).sup (fun j ↦ packingPhiShift x₀ j (k + 2)) + 1) :=
    Nat.mul_le_mul_left (k + 1) (Nat.add_le_add_right (hmono.trans hsup) 1)
  exact hmul.trans (le_max_right _ _)

/-- For every `n ≥ 1`, the ratio $\Psi(r) / \Phi_n(r)$ tends to $+\infty$ as $r \to +\infty$. -/
theorem tendsto_dominatingGrowthPsi_div_packingPhiShift (x₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r : ℝ ↦ dominatingGrowthPsi x₀ r / (packingPhiShift x₀ n r : ℝ))
      atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun B ↦
    eventually_atTop.mpr ⟨max ((n : ℝ) + 1) (B + 1), fun r hr ↦ ?_⟩
  have hrn : (n : ℝ) + 1 ≤ r := (le_max_left _ _).trans hr
  have hrB : B + 1 ≤ r := (le_max_right _ _).trans hr
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr_pos : 0 < r := by linarith
  have hn_le_floor : n + 1 ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hrn)
  let k : ℕ := ⌊r⌋₊ - 1
  have hk : k + 1 = ⌊r⌋₊ := Nat.sub_add_cancel (by omega)
  have hnk : n ≤ k + 1 := by omega
  have hr_lt : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
  have hr_le : r ≤ (k : ℝ) + 2 := by
    have hk_cast : (⌊r⌋₊ : ℝ) + 1 = (k : ℝ) + 2 := by
      rw [← hk]
      push_cast
      ring
    exact hr_lt.le.trans_eq hk_cast
  have hdom_nat : ⌊r⌋₊ * packingPhiShift x₀ n r ≤ dominatingGrowthSeq x₀ ⌊r⌋₊ := by
    have hstep := mul_packingPhiShift_add_one_le_dominatingGrowthSeq x₀ hnk hr_le
    rw [hk] at hstep
    exact (Nat.mul_le_mul_left ⌊r⌋₊ (Nat.le_succ _)).trans hstep
  have hdom_real :
      (⌊r⌋₊ : ℝ) * (packingPhiShift x₀ n r : ℝ) ≤ dominatingGrowthPsi x₀ r := by
    rw [dominatingGrowthPsi]
    exact_mod_cast hdom_nat
  have hphi_pos : 0 < (packingPhiShift x₀ n r : ℝ) :=
    Nat.cast_pos.mpr (one_le_packingPhiShift x₀ hn hr_pos)
  have hfloor_le_div :
      (⌊r⌋₊ : ℝ) ≤ dominatingGrowthPsi x₀ r / (packingPhiShift x₀ n r : ℝ) :=
    (le_div_iff₀ hphi_pos).mpr hdom_real
  linarith

/-- Existence of a nondecreasing growth function $\Psi : [0, \infty) \to [0, \infty)$ dominating
every shifted packing function $\Phi_n(r) = \Phi(n r + n)$ at infinity (`main.tex`, line 140). -/
theorem exists_monotone_dominating_growth (x₀ : X) :
    ∃ Ψ : ℝ → ℝ, MonotoneOn Ψ (Set.Ici 0) ∧ Set.MapsTo Ψ (Set.Ici 0) (Set.Ici 0) ∧
      ∀ n : ℕ, 1 ≤ n → Tendsto (fun r : ℝ ↦ Ψ r / (packingPhiShift x₀ n r : ℝ)) atTop atTop :=
  ⟨dominatingGrowthPsi x₀, (monotone_dominatingGrowthPsi x₀).monotoneOn _,
    fun r _ ↦ nonneg_dominatingGrowthPsi x₀ r,
    fun _ hn ↦ tendsto_dominatingGrowthPsi_div_packingPhiShift x₀ hn⟩

/-- Discrete contradiction corollary: for every scale `m ≥ 1`, `dominatingGrowthSeq x₀ n` is not
uniformly bounded above by `packingPhiShift x₀ m n` across all `n ≥ 1`. -/
theorem not_forall_dominatingGrowthSeq_le_packingPhiShift (x₀ : X) {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∀ n : ℕ, 1 ≤ n → dominatingGrowthSeq x₀ n ≤ packingPhiShift x₀ m n := by
  intro h
  have hle : dominatingGrowthSeq x₀ m ≤ packingPhiShift x₀ m m := h m hm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hcast_le : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by
    push_cast
    linarith
  have hdom :=
    mul_packingPhiShift_add_one_le_dominatingGrowthSeq x₀ (le_rfl : k + 1 ≤ k + 1) hcast_le
  have h1 :
      packingPhiShift x₀ (k + 1) ((k + 1 : ℕ) : ℝ) + 1 ≤
        (k + 1) * (packingPhiShift x₀ (k + 1) ((k + 1 : ℕ) : ℝ) + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  omega

end DominatingGrowthProper

/-! ### 4. Concrete Sanity Witnesses on `ℝ` -/

section RealWitnesses

/-- Concrete packing witness on `ℝ`: `{0, 1, 2} ⊆ Metric.ball (0 : ℝ) 3` is `1`-separated, so
`3 ≤ packingPhi (0 : ℝ) 3`. -/
theorem three_le_packingPhi_real : 3 ≤ packingPhi (0 : ℝ) 3 := by
  let A : Set ℝ := {0, 1, 2}
  have hA_sub : A ⊆ Metric.ball (0 : ℝ) 3 := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> norm_num [Metric.mem_ball, Real.dist_eq]
  have hA_sep : IsSeparatedBy 1 A := by
    intro x hx y hy hne
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · norm_num [Real.dist_eq]
    · norm_num [Real.dist_eq]
    · norm_num [Real.dist_eq]
    · exact False.elim (hne rfl)
    · norm_num [Real.dist_eq]
    · norm_num [Real.dist_eq]
    · norm_num [Real.dist_eq]
    · exact False.elim (hne rfl)
  have h12_fin : ({1, 2} : Set ℝ).Finite := (finite_singleton (2 : ℝ)).insert 1
  have h0_notMem : (0 : ℝ) ∉ ({1, 2} : Set ℝ) := by norm_num
  have h1_notMem : (1 : ℝ) ∉ ({2} : Set ℝ) := by norm_num
  have hA_card : A.ncard = 3 := by
    dsimp only [A]
    rw [ncard_insert_of_notMem h0_notMem h12_fin,
      ncard_insert_of_notMem h1_notMem (finite_singleton (2 : ℝ)), ncard_singleton]
  have hle := (ncard_le_packingPhi hA_sub hA_sep).2
  rwa [hA_card] at hle

/-- Concrete positivity witness on `ℝ`: `1 ≤ dominatingGrowthSeq (0 : ℝ) n` for every `n : ℕ`. -/
theorem dominatingGrowthSeq_pos_real (n : ℕ) : 1 ≤ dominatingGrowthSeq (0 : ℝ) n :=
  one_le_dominatingGrowthSeq (0 : ℝ) n

end RealWitnesses

end Papers.arxiv_2211_10761

end
