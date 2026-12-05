module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wu, "Analyzing XOR-Forrelation Through
   Stochastic Calculus", lipics-stacs-2022-60, DOI: https://doi.org/10.4230/LIPIcs.STACS.2022.60.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.lipics_stacs_2022_60.Dynkin
public import Papers.lipics_stacs_2022_60.Multilinear

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-Space Iterated Dynkin Formula and Theorem 4

This module formalizes Section 3 of `lipics-stacs-2022-60`:

1. **Definition 3 & Equation (1)**: for `k` independent stopped `ι`-dimensional filtered Brownian
   motions `X_1, ..., X_k` with covariance `Σ` and stopping times `τ_1, ..., τ_k`, defines the
   block-masked distributions `D_S`, `D_{even, k}`, `D_{odd, k}` and proves Equation (1):
   `E[f(D_{even, k})] - E[f(D_{odd, k})] = 2 * E_{S ~ [k]}[(-1)^|S| f(D_S)]` for `k ≥ 1`.
2. **Corrected Equation (2)**: proves the `k`-fold iterated Dynkin formula by monomial
   factorization across the `k` independent blocks, with the exact prefactor `(-1)^k / 2^(2k)` and
   blockwise off-diagonal Hessian pairing.
3. **Theorem 4**: proves the general `r`-box bound (`0 ≤ r < 1`):
   `|E_{S ~ [k]}[(-1)^|S| f(D_S)]| ≤ (ε * γ / (2 * (1 - r)^2))^k * L`,
   specializing to `(2 * ε * γ)^k * L` on `[-1/2, 1/2]^N` and `(ε * γ)^k * L` for
   `r ≤ 1 - 1 / √2` (e.g., `r = 1 / 4`).
4. **Prefactor Witness**: provides a compiling witness at `k = 1`, `N = 2`, `f(x_0, x_1) = x_0 x_1`
   confirming the exact `(-1)^k / 2^(2k)` prefactor vs the paper's `(-1)^(k-1) / 2^(2k-1)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Cslib.BitString
open scoped NNReal ENNReal BigOperators Interval

namespace Papers.lipics_stacs_2022_60

/-! ### Definition 3 and Equation (1) -/

/-- Even-cardinality subsets of `Fin k`. -/
def evenSubsets (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter fun S : Finset (Fin k) ↦ Even #S

/-- Odd-cardinality subsets of `Fin k`. -/
def oddSubsets (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter fun S : Finset (Fin k) ↦ Odd #S

@[simp] theorem mem_evenSubsets {k : ℕ} {S : Finset (Fin k)} :
    S ∈ evenSubsets k ↔ Even #S := by
  simp [evenSubsets]

@[simp] theorem mem_oddSubsets {k : ℕ} {S : Finset (Fin k)} :
    S ∈ oddSubsets k ↔ Odd #S := by
  simp [oddSubsets]

/-- Toggling element `0 : Fin (k + 1)` gives a bijection between `evenSubsets (k + 1)` and
`oddSubsets (k + 1)`, so both have cardinality `2^(k - 1)` for `k ≥ 1`. -/
theorem card_evenSubsets_eq_oddSubsets (k : ℕ) (hk : 1 ≤ k) :
    #(evenSubsets k) = 2 ^ (k - 1) ∧ #(oddSubsets k) = 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hbij : #(evenSubsets (m + 1)) = #(oddSubsets (m + 1)) := by
    refine Finset.card_bij (fun S _ ↦ symmDiff S {0}) ?_ ?_ ?_
    · intro S hS
      rw [evenSubsets, Finset.mem_filter] at hS
      rw [oddSubsets, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h0 : (0 : Fin (m + 1)) ∈ S
      · have hsd : symmDiff S {0} = S.erase 0 := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          by_cases hx : x = 0 <;> simp [hx, h0]
        rw [hsd, Finset.card_erase_of_mem h0]
        obtain ⟨r, hr⟩ := hS.2
        have hpos : 0 < #S := Finset.card_pos.2 ⟨0, h0⟩
        exact ⟨r - 1, by omega⟩
      · have hsd : symmDiff S {0} = insert 0 S := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          by_cases hx : x = 0 <;> simp [hx, h0]
        rw [hsd, Finset.card_insert_of_notMem h0]
        obtain ⟨r, hr⟩ := hS.2
        exact ⟨r, by omega⟩
    · intro S₁ _ S₂ _ h
      have := congrArg (fun T ↦ symmDiff T {0}) h
      simpa [symmDiff_assoc] using this
    · intro T hT
      rw [oddSubsets, Finset.mem_filter] at hT
      refine ⟨symmDiff T {0}, ?_, by simp⟩
      rw [evenSubsets, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h0 : (0 : Fin (m + 1)) ∈ T
      · have hsd : symmDiff T {0} = T.erase 0 := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          by_cases hx : x = 0 <;> simp [hx, h0]
        rw [hsd, Finset.card_erase_of_mem h0]
        obtain ⟨r, hr⟩ := hT.2
        exact ⟨r, by omega⟩
      · have hsd : symmDiff T {0} = insert 0 T := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          by_cases hx : x = 0 <;> simp [hx, h0]
        rw [hsd, Finset.card_insert_of_notMem h0]
        obtain ⟨r, hr⟩ := hT.2
        exact ⟨r + 1, by omega⟩
  have hsum : #(evenSubsets (m + 1)) + #(oddSubsets (m + 1)) = 2 ^ (m + 1) := by
    have hdisj : Disjoint (evenSubsets (m + 1)) (oddSubsets (m + 1)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [evenSubsets, Finset.mem_filter] at h1
      rw [oddSubsets, Finset.mem_filter] at h2
      exact (Nat.not_even_iff_odd.2 h2.2) h1.2
    have hunion : evenSubsets (m + 1) ∪ oddSubsets (m + 1) = Finset.univ := by
      ext S
      simp only [evenSubsets, oddSubsets, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact Nat.even_or_odd #S
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  omega

/-- The block-masked stopped Brownian sample `X_τ^S`: for block `m ∈ S` it outputs
`X_m(τ_m(ω_m), ω_m)`, and for block `m ∉ S` it outputs `0`. -/
def stoppedBlockProcess {k : ℕ} {ι : Type*} {Ω : Fin k → Type*}
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (S : Finset (Fin k)) (ω : ∀ m : Fin k, Ω m) : Fin k × ι → ℝ :=
  fun p ↦ if p.1 ∈ S then X p.1 ((τ p.1 (ω p.1)).untopA) (ω p.1) p.2 else 0

theorem stoppedBlockProcess_apply {k : ℕ} {ι : Type*} {Ω : Fin k → Type*}
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (S : Finset (Fin k)) (ω : ∀ m : Fin k, Ω m) (p : Fin k × ι) :
    stoppedBlockProcess X τ S ω p =
      if p.1 ∈ S then X p.1 ((τ p.1 (ω p.1)).untopA) (ω p.1) p.2 else 0 := by rfl

/-- Expected value `E[f(D_S)]` of the multilinear extension of `f` on `X_τ^S`. -/
def expectBlock {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m : Fin k, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (f : (Fin k × ι → Bool) → ℝ) (S : Finset (Fin k)) : ℝ :=
  ∫ ω, multilinearEval f (stoppedBlockProcess X τ S ω) ∂(Measure.pi P)

theorem expectBlock_def {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m : Fin k, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (f : (Fin k × ι → Bool) → ℝ) (S : Finset (Fin k)) :
    expectBlock P X τ f S =
      ∫ ω, multilinearEval f (stoppedBlockProcess X τ S ω) ∂(Measure.pi P) := by rfl

/-- Expected value `E[f(D_{even, k})]` (uniform average over even subsets `S ⊆ [k]`). -/
def expectEven {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m : Fin k, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (f : (Fin k × ι → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ S ∈ evenSubsets k, expectBlock P X τ f S

theorem expectEven_def {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m : Fin k, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (f : (Fin k × ι → Bool) → ℝ) :
    expectEven P X τ f =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ S ∈ evenSubsets k, expectBlock P X τ f S := by rfl

/-- Expected value `E[f(D_{odd, k})]` (uniform average over odd subsets `S ⊆ [k]`). -/
def expectOdd {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m : Fin k, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (f : (Fin k × ι → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ S ∈ oddSubsets k, expectBlock P X τ f S

theorem expectOdd_def {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m : Fin k, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (f : (Fin k × ι → Bool) → ℝ) :
    expectOdd P X τ f =
      ((2 : ℝ) ^ (k - 1))⁻¹ * ∑ S ∈ oddSubsets k, expectBlock P X τ f S := by rfl

/-- Alternating expectation `E_{S ~ [k]}[(-1)^|S| f(D_S)]`. -/
def expectAlt {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m : Fin k, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (f : (Fin k × ι → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ S : Finset (Fin k), (-1 : ℝ) ^ #S * expectBlock P X τ f S

theorem expectAlt_def {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m : Fin k, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (f : (Fin k × ι → Bool) → ℝ) :
    expectAlt P X τ f =
      ((2 : ℝ) ^ k)⁻¹ * ∑ S : Finset (Fin k), (-1 : ℝ) ^ #S * expectBlock P X τ f S := by rfl

/-- **Equation (1)** (`lipics-stacs-2022-60`): for `k ≥ 1`,
`E[f(D_{even, k})] - E[f(D_{odd, k})] = 2 * E_{S ~ [k]}[(-1)^|S| f(D_S)]`. -/
theorem expectEven_sub_expectOdd_eq_two_mul_expectAlt {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} [∀ m, MeasurableSpace (Ω m)]
    (P : ∀ m : Fin k, Measure (Ω m))
    (X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι)
    (τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0)
    (f : (Fin k × ι → Bool) → ℝ) :
    expectEven P X τ f - expectOdd P X τ f = 2 * expectAlt P X τ f := by
  unfold expectEven expectOdd expectAlt
  have hdisj : Disjoint (evenSubsets k) (oddSubsets k) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [evenSubsets, Finset.mem_filter] at h1
    rw [oddSubsets, Finset.mem_filter] at h2
    exact (Nat.not_even_iff_odd.2 h2.2) h1.2
  have hunion : evenSubsets k ∪ oddSubsets k = Finset.univ := by
    ext S
    simp only [evenSubsets, oddSubsets, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact Nat.even_or_odd #S
  have hsplit :
      ∑ S : Finset (Fin k), (-1 : ℝ) ^ #S * expectBlock P X τ f S =
        (∑ S ∈ evenSubsets k, expectBlock P X τ f S) -
          ∑ S ∈ oddSubsets k, expectBlock P X τ f S := by
    rw [← hunion, Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [evenSubsets, Finset.mem_filter] at hS
      rw [hS.2.neg_one_pow, one_mul]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [oddSubsets, Finset.mem_filter] at hS
      rw [hS.2.neg_one_pow, neg_one_mul]
  rw [hsplit]
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [pow_succ, mul_comm]
  rw [hpow, mul_inv]
  ring

/-! ### Iterated time integrals and blockwise Hessian pairing -/

/-- Recursive `k`-fold iterated interval integral
`∫_0^{b_0} ... ∫_0^{b_{k-1}} g(t_0, ..., t_{k-1})`. -/
def iteratedTimeIntegral : ∀ {k : ℕ}, (Fin k → ℝ) → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, _, g => g Fin.elim0
  | _ + 1, b, g =>
    ∫ t₀ in (0 : ℝ)..(b 0),
      iteratedTimeIntegral (fun m ↦ b m.succ) (fun t' ↦ g (Fin.cons t₀ t'))

/-- Product functions separate across `iteratedTimeIntegral`. -/
theorem iteratedTimeIntegral_prod : ∀ {k : ℕ} (b : Fin k → ℝ) (g : Fin k → ℝ → ℝ),
    iteratedTimeIntegral b (fun t ↦ ∏ m : Fin k, g m (t m)) =
      ∏ m : Fin k, ∫ u in (0 : ℝ)..(b m), g m u
  | 0, _, _ => by simp [iteratedTimeIntegral]
  | k + 1, b, g => by
    simp only [iteratedTimeIntegral, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hconst : ∀ t₀ : ℝ,
        iteratedTimeIntegral (fun m : Fin k ↦ b m.succ)
          (fun t' ↦ g 0 t₀ * ∏ m : Fin k, g m.succ (t' m)) =
          g 0 t₀ * ∏ m : Fin k, ∫ u in (0 : ℝ)..(b m.succ), g m.succ u := by
      intro t₀
      have hmul : ∀ {n : ℕ} (b' : Fin n → ℝ) (c : ℝ) (h : (Fin n → ℝ) → ℝ),
          iteratedTimeIntegral b' (fun t ↦ c * h t) = c * iteratedTimeIntegral b' h := by
        intro n
        induction n with
        | zero => intro _ _ _; rfl
        | succ n ih =>
          intro b' c h
          simp only [iteratedTimeIntegral]
          simp_rw [ih]
          exact intervalIntegral.integral_const_mul c _
      rw [hmul, iteratedTimeIntegral_prod]
    simp_rw [hconst, intervalIntegral.integral_mul_const]

/-- Linearity of `iteratedTimeIntegral` for finite sums of products of continuous 1D functions. -/
private theorem iteratedTimeIntegral_sum_prod :
    ∀ {k : ℕ} (b : Fin k → ℝ) {α : Type*} (s : Finset α) (c : α → ℝ)
      (g : α → Fin k → ℝ → ℝ),
      (∀ a ∈ s, ∀ m, Continuous (g a m)) →
      iteratedTimeIntegral b (fun t ↦ ∑ a ∈ s, c a * ∏ m : Fin k, g a m (t m)) =
        ∑ a ∈ s, c a * ∏ m : Fin k, ∫ u in (0 : ℝ)..(b m), g a m u
  | 0, _, _, _, _, _, _ => by simp [iteratedTimeIntegral]
  | k + 1, b, α, s, c, g, hg => by
    simp only [iteratedTimeIntegral, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hinner : ∀ t₀ : ℝ,
        iteratedTimeIntegral (fun m : Fin k ↦ b m.succ)
          (fun t' ↦ ∑ a ∈ s, c a * (g a 0 t₀ * ∏ m : Fin k, g a m.succ (t' m))) =
        ∑ a ∈ s, (c a * g a 0 t₀) *
          ∏ m : Fin k, ∫ u in (0 : ℝ)..(b m.succ), g a m.succ u := by
      intro t₀
      have hrew : (fun t' : Fin k → ℝ ↦
          ∑ a ∈ s, c a * (g a 0 t₀ * ∏ m : Fin k, g a m.succ (t' m))) =
          fun t' ↦ ∑ a ∈ s, (c a * g a 0 t₀) * ∏ m : Fin k, g a m.succ (t' m) := by
        funext t'
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hrew]
      exact iteratedTimeIntegral_sum_prod (fun m ↦ b m.succ) s (fun a ↦ c a * g a 0 t₀)
        (fun a m ↦ g a m.succ) fun a ha m ↦ hg a ha m.succ
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum
      (f := fun a t₀ ↦ c a * g a 0 t₀ * ∏ m : Fin k, ∫ u in (0 : ℝ)..(b m.succ), g a m.succ u)
      fun a ha ↦ ((continuous_const.mul (hg a ha 0)).mul continuous_const).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    ring

/-- Pointwise bound on `iteratedTimeIntegral` over a box `∏_m [0, b_m]`. -/
theorem abs_iteratedTimeIntegral_le : ∀ {k : ℕ} {b : Fin k → ℝ} {g : (Fin k → ℝ) → ℝ} {M : ℝ},
    0 ≤ M → (∀ m, 0 ≤ b m) →
    (∀ t : Fin k → ℝ, (∀ m, t m ∈ Set.Icc 0 (b m)) → |g t| ≤ M) →
    |iteratedTimeIntegral b g| ≤ (∏ m : Fin k, b m) * M
  | 0, b, g, M, _, _, hM => by
    simp only [iteratedTimeIntegral, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact hM Fin.elim0 fun m ↦ Fin.elim0 m
  | k + 1, b, g, M, hM0, hb, hM => by
    simp only [iteratedTimeIntegral, Fin.prod_univ_succ]
    have hinner : ∀ t₀ ∈ Set.uIoc (0 : ℝ) (b 0),
        ‖iteratedTimeIntegral (fun m ↦ b m.succ) (fun t' ↦ g (Fin.cons t₀ t'))‖ ≤
          (∏ m : Fin k, b m.succ) * M := by
      intro t₀ ht₀
      rw [Set.uIoc_of_le (hb 0)] at ht₀
      rw [Real.norm_eq_abs]
      refine abs_iteratedTimeIntegral_le hM0 (fun m ↦ hb m.succ) fun t' ht' ↦ ?_
      refine hM (Fin.cons t₀ t') fun m ↦ ?_
      refine Fin.cases ?_ ?_ m
      · exact ⟨ht₀.1.le, ht₀.2⟩
      · exact ht'
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hinner
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (hb 0)] at hle
    calc |∫ t₀ in (0 : ℝ)..(b 0),
            iteratedTimeIntegral (fun m ↦ b m.succ) (fun t' ↦ g (Fin.cons t₀ t'))|
        ≤ (∏ m : Fin k, b m.succ) * M * b 0 := hle
      _ = b 0 * (∏ m : Fin k, b m.succ) * M := by ring

/-- The set of coordinates `⋃_{m : Fin k} {(m, i m), (m, j m)}` paired across the `k` blocks. -/
def blockPairSet {k : ℕ} {ι : Type*} [DecidableEq ι] (i j : Fin k → ι) : Finset (Fin k × ι) :=
  Finset.univ.biUnion fun m : Fin k ↦ {(m, i m), (m, j m)}

/-- Blockwise `k`-fold Hessian contraction:
`∑_{i, j : Fin k → ι, ∀ m, i m ≠ j m} (∏_m cov_{i_m, j_m}) ∂_{blockPairSet i j} f(z)`. -/
def blockHessianSum {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cov : Matrix ι ι ℝ) (f : (Fin k × ι → Bool) → ℝ) (z : Fin k × ι → ℝ) : ℝ :=
  ∑ i : Fin k → ι, ∑ j : Fin k → ι,
    if ∀ m, i m ≠ j m then
      (∏ m : Fin k, cov (i m) (j m)) * multilinearPartialDeriv f (blockPairSet i j) z
    else 0

/-! ### Monomial factorization and Corrected Equation (2) -/

/-- Block `m` slice of a coordinate subset `W ⊆ Fin k × ι`. -/
private def blockSlice {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Finset (Fin k × ι)) (m : Fin k) : Finset ι :=
  Finset.univ.filter fun i : ι ↦ (m, i) ∈ W

/-- A product over `W ⊆ Fin k × ι` factors as the product of its block slices. -/
private theorem prod_eq_prod_blockSlice {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Finset (Fin k × ι)) (z : Fin k × ι → ℝ) :
    ∏ p ∈ W, z p = ∏ m : Fin k, ∏ i ∈ blockSlice W m, z (m, i) := by
  have hW : W = Finset.univ.biUnion fun m : Fin k ↦
      (blockSlice W m).map ⟨fun i ↦ (m, i), fun _ _ h ↦ by simpa using h⟩ := by
    ext ⟨m, i⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      blockSlice, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨m, i, h, rfl⟩, by rintro ⟨_, _, h, heq⟩; cases heq; exact h⟩
  conv_lhs => rw [hW]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_map]
    rfl
  · intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_map] at h1 h2
    obtain ⟨i₁, _, rfl⟩ := h1
    obtain ⟨i₂, _, h⟩ := h2
    exact hne (congrArg Prod.fst h).symm

/-- For a single block character `chi ℝ R`, its multilinear extension is `∏ i ∈ R, x i`. -/
private theorem multilinearEval_chi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) (x : ι → ℝ) :
    multilinearEval (chi ℝ R) x = ∏ i ∈ R, x i := by
  rw [multilinearEval_def]
  rw [Finset.sum_eq_single R]
  · rw [fourierCoeff_chi]; simp
  · intro S _ hSR
    rw [fourierCoeff_chi]; simp [hSR.symm]
  · intro hR
    exact absurd (Finset.mem_univ R) hR

/-- Partial derivative of `chi ℝ R` on a pair `{a, b}` (`a ≠ b`). -/
private theorem multilinearPartialDeriv_chi_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Finset ι) {a b : ι} (x : ι → ℝ) :
    multilinearPartialDeriv (chi ℝ R) {a, b} x =
      if {a, b} ⊆ R then ∏ l ∈ R \ {a, b}, x l else 0 := by
  rw [multilinearPartialDeriv_def]
  by_cases hsub : {a, b} ⊆ R
  · simp only [hsub, ↓reduceIte]
    rw [Finset.sum_eq_single R]
    · rw [fourierCoeff_chi]; simp
    · intro T _ hTR
      rw [fourierCoeff_chi]; simp [hTR.symm]
    · intro hR
      simp [hsub] at hR
  · simp only [hsub, ↓reduceIte]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    rw [Finset.mem_filter] at hT
    have hTR : R ≠ T := fun h ↦ hsub (h ▸ hT.2)
    rw [fourierCoeff_chi]; simp [hTR]

/-- **Corrected Equation (2)** (`lipics-stacs-2022-60`, Section 3):
For `k` independent `ι`-dimensional filtered Brownian motions `X_1, ..., X_k` with covariance `cov`,
bounded stopping times `τ_m ≤ ε` whose stopped paths stay in `[-r, r]^ι`, and any Boolean function
`f : (Fin k × ι → Bool) → ℝ`,
`E_{S ~ [k]}[(-1)^|S| f(D_S)]` equals
`((-1)^k / 2^(2k)) * E[∫_0^{τ_1} ... ∫_0^{τ_k} blockHessianSum cov f (X_t) dt]`. -/
theorem expectAlt_eq_iteratedTimeIntegral {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {ℱ : ∀ m, Filtration ℝ≥0 (mΩ m)}
    {P : ∀ m, Measure (Ω m)}
    {cov : Matrix ι ι ℝ}
    {X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι}
    (hX : ∀ m, IsFilteredBrownian (ℱ m) cov (X m) (P m))
    {τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0}
    (hτ : ∀ m, IsStoppingTime (ℱ m) (τ m))
    {ε : ℝ≥0} (hb : ∀ m ω, τ m ω ≤ ε)
    {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ m ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ m ω → ∀ i : ι, |X m s ω i| ≤ r)
    (f : (Fin k × ι → Bool) → ℝ) :
    expectAlt P X τ f =
      (-1 : ℝ) ^ k / (2 : ℝ) ^ (2 * k) *
        ∫ ω, iteratedTimeIntegral (fun m ↦ ((τ m (ω m)).untopA : ℝ))
          (fun t ↦ blockHessianSum cov f (fun p ↦ X p.1 (t p.1).toNNReal (ω p.1) p.2))
          ∂(Measure.pi P) := by
  have : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (hX m).isProbabilityMeasure
  have hτ_le_ε : ∀ m ω, (τ m ω).untopA ≤ ε := fun m ω ↦ by
    have hne : τ m ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb m ω)
    cases h : τ m ω with
    | top => exact absurd h hne
    | coe q => have h1 := hb m ω; rw [h] at h1; exact WithTop.coe_le_coe.1 h1
  have hτ_coe : ∀ m ω, ((τ m ω).untopA : WithTop ℝ≥0) = τ m ω := fun m ω ↦ by
    have hne : τ m ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb m ω)
    cases h : τ m ω with
    | top => exact absurd h hne
    | coe q => rfl
  -- Step 1: Expand `expectBlock P X τ f S` over subsets `W : Finset (Fin k × ι)`.
  have hblock_exp : ∀ S : Finset (Fin k),
      expectBlock P X τ f S =
        ∑ W : Finset (Fin k × ι), fourierCoeff f W *
          ∏ m : Fin k,
            if m ∈ S then
              ∫ ωm, (∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i) ∂(P m)
            else
              if blockSlice W m = ∅ then (1 : ℝ) else 0 := by
    intro S
    unfold expectBlock
    simp_rw [multilinearEval_def]
    have hint_W : ∀ W : Finset (Fin k × ι),
        Integrable (fun ω : ∀ m : Fin k, Ω m ↦
          fourierCoeff f W * ∏ p ∈ W, stoppedBlockProcess X τ S ω p) (Measure.pi P) := by
      intro W
      have hmeas : Measurable (fun ω : ∀ m : Fin k, Ω m ↦
          fourierCoeff f W * ∏ p ∈ W, stoppedBlockProcess X τ S ω p) := by
        refine measurable_const.mul (Finset.measurable_prod W fun p _ ↦ ?_)
        by_cases hp : p.1 ∈ S
        · simp only [stoppedBlockProcess, hp, ↓reduceIte]
          have h1 : Measurable (fun ωm : Ω p.1 ↦ X p.1 ((τ p.1 ωm).untopA) ωm) :=
            (measurable_stoppedValue (hX p.1).isStronglyProgressive (hτ p.1)).mono
              (hτ p.1).measurableSpace_le le_rfl
          exact ((EuclideanSpace.proj (𝕜 := ℝ) p.2).measurable.comp h1).comp
            (measurable_pi_apply p.1)
        · simp only [stoppedBlockProcess, hp, ↓reduceIte]
          exact measurable_const
      refine Integrable.of_bound hmeas.aestronglyMeasurable
        (|fourierCoeff f W| * r ^ #W) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      gcongr
      calc ∏ p ∈ W, |stoppedBlockProcess X τ S ω p|
          ≤ ∏ _p ∈ W, r := by
            gcongr with p _
            by_cases hp : p.1 ∈ S
            · simp only [stoppedBlockProcess, hp, ↓reduceIte]
              exact hbound p.1 (ω p.1) _ (by rw [hτ_coe]) p.2
            · simp [stoppedBlockProcess, hp, hr]
        _ = r ^ #W := Finset.prod_const r
    rw [integral_finsetSum _ fun W _ ↦ hint_W W]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    have hfac : ∀ ω : ∀ m : Fin k, Ω m,
        ∏ p ∈ W, stoppedBlockProcess X τ S ω p =
          ∏ m : Fin k,
            if m ∈ S then ∏ i ∈ blockSlice W m, X m ((τ m (ω m)).untopA) (ω m) i
            else if blockSlice W m = ∅ then (1 : ℝ) else 0 := fun ω ↦ by
      rw [prod_eq_prod_blockSlice]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      by_cases hm : m ∈ S
      · simp [stoppedBlockProcess, hm]
      · simp only [stoppedBlockProcess, hm, ↓reduceIte]
        by_cases hE : blockSlice W m = ∅
        · simp [hE]
        · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hE
          simp [hE, Finset.prod_eq_zero hi]
    simp_rw [hfac]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun m (ωm : Ω m) ↦
        if m ∈ S then ∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i
        else if blockSlice W m = ∅ then (1 : ℝ) else 0)]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    by_cases hm : m ∈ S
    · simp [hm]
    · simp [hm]
  -- Step 2: Sum over `S : Finset (Fin k)` with sign `(-1)^#S` to factor over `m : Fin k`.
  have halt_factor :
      expectAlt P X τ f =
        ∑ W : Finset (Fin k × ι), fourierCoeff f W *
          ∏ m : Fin k,
            ((2 : ℝ)⁻¹ *
              ((if blockSlice W m = ∅ then (1 : ℝ) else 0) -
                ∫ ωm, (∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i) ∂(P m))) := by
    unfold expectAlt
    simp_rw [hblock_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [← Finset.mul_sum]
    have hpow : ((2 : ℝ) ^ k)⁻¹ = ∏ _m : Fin k, (2 : ℝ)⁻¹ := by simp
    have hsum_S :
        ∑ S : Finset (Fin k),
          (-1 : ℝ) ^ #S *
            ∏ m : Fin k,
              (if m ∈ S then
                ∫ ωm, (∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i) ∂(P m)
              else
                if blockSlice W m = ∅ then (1 : ℝ) else 0) =
        ∏ m : Fin k,
          ((if blockSlice W m = ∅ then (1 : ℝ) else 0) -
            ∫ ωm, (∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i) ∂(P m)) := by
      let a : Fin k → Bool → ℝ := fun m b ↦
        if b then -(∫ ωm, (∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i) ∂(P m))
        else if blockSlice W m = ∅ then (1 : ℝ) else 0
      have hbij :
          ∑ S : Finset (Fin k),
            (-1 : ℝ) ^ #S *
              ∏ m : Fin k,
                (if m ∈ S then
                  ∫ ωm, (∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i) ∂(P m)
                else
                  if blockSlice W m = ∅ then (1 : ℝ) else 0) =
          ∑ g : Fin k → Bool, ∏ m : Fin k, a m (g m) := by
        let e : Finset (Fin k) ≃ (Fin k → Bool) :=
          { toFun := fun S m ↦ decide (m ∈ S)
            invFun := fun g ↦ Finset.univ.filter fun m ↦ g m = true
            left_inv := fun S ↦ by ext m; simp
            right_inv := fun g ↦ by ext m; simp }
        refine Fintype.sum_equiv e _ _ fun S ↦ ?_
        have hneg : (-1 : ℝ) ^ #S = ∏ m : Fin k, if m ∈ S then (-1 : ℝ) else 1 := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
        rw [hneg, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        by_cases hm : m ∈ S <;> simp [e, a, hm]
      rw [hbij, ← Fintype.prod_sum a]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [Fintype.sum_bool]
      simp [a, sub_eq_add_neg, add_comm]
    calc ((2 : ℝ) ^ k)⁻¹ *
          ∑ S : Finset (Fin k),
            (-1 : ℝ) ^ #S * (fourierCoeff f W *
              ∏ m : Fin k,
                if m ∈ S then
                  ∫ ωm, (∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i) ∂(P m)
                else
                  if blockSlice W m = ∅ then (1 : ℝ) else 0)
        = fourierCoeff f W *
            (((2 : ℝ) ^ k)⁻¹ *
              ∑ S : Finset (Fin k),
                (-1 : ℝ) ^ #S *
                  ∏ m : Fin k,
                    if m ∈ S then
                      ∫ ωm, (∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i) ∂(P m)
                    else
                      if blockSlice W m = ∅ then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ ↦ by ring
      _ = fourierCoeff f W *
            ((∏ _m : Fin k, (2 : ℝ)⁻¹) *
              ∏ m : Fin k,
                ((if blockSlice W m = ∅ then (1 : ℝ) else 0) -
                  ∫ ωm, (∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i) ∂(P m))) := by
            rw [hpow, hsum_S]
      _ = _ := by rw [← Finset.prod_mul_distrib]
  -- Step 3: Apply 1-block Dynkin's formula to each `m : Fin k` and `R = blockSlice W m`.
  have hsingle_dynkin : ∀ (W : Finset (Fin k × ι)) (m : Fin k),
      (2 : ℝ)⁻¹ *
        ((if blockSlice W m = ∅ then (1 : ℝ) else 0) -
          ∫ ωm, (∏ i ∈ blockSlice W m, X m ((τ m ωm).untopA) ωm i) ∂(P m)) =
      (-(1 / 4 : ℝ)) *
        ∫ ωm, (∫ s in (0 : ℝ)..((τ m ωm).untopA : ℝ),
          (∑ i : ι, ∑ j : ι,
            if i = j then (0 : ℝ)
            else cov i j *
              (if {i, j} ⊆ blockSlice W m then
                ∏ l ∈ blockSlice W m \ {i, j}, X m s.toNNReal ωm l
              else 0))) ∂(P m) := by
    intro W m
    have hdyn := dynkin_formula_multilinear_of_bounded_stopped (hX m) (chi ℝ (blockSlice W m))
      (hτ m) (hb m) hr (hbound m)
    simp_rw [multilinearEval_chi, multilinearPartialDeriv_chi_pair] at hdyn
    have h0 : (∏ i ∈ blockSlice W m, (0 : ι → ℝ) i) =
        if blockSlice W m = ∅ then (1 : ℝ) else 0 := by
      by_cases hE : blockSlice W m = ∅
      · simp [hE]
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hE
        simp [hE, Finset.prod_eq_zero hi]
    rw [h0] at hdyn
    linarith
  -- Step 4: Expand the RHS iterated time integral over `W` and match factors!
  have hrhs_expand :
      ∀ ω : ∀ m : Fin k, Ω m,
        iteratedTimeIntegral (fun m ↦ ((τ m (ω m)).untopA : ℝ))
          (fun t ↦ blockHessianSum cov f (fun p ↦ X p.1 (t p.1).toNNReal (ω p.1) p.2)) =
        ∑ W : Finset (Fin k × ι), fourierCoeff f W *
          ∏ m : Fin k, ∫ s in (0 : ℝ)..((τ m (ω m)).untopA : ℝ),
            (∑ i : ι, ∑ j : ι,
              if i = j then (0 : ℝ)
              else cov i j *
                (if {i, j} ⊆ blockSlice W m then
                  ∏ l ∈ blockSlice W m \ {i, j}, X m s.toNNReal (ω m) l
                else 0)) := by
    intro ω
    -- Express `blockHessianSum` as a sum over `W` of products across `m : Fin k`.
    have hpt : ∀ t : Fin k → ℝ,
        blockHessianSum cov f (fun p ↦ X p.1 (t p.1).toNNReal (ω p.1) p.2) =
          ∑ W : Finset (Fin k × ι), fourierCoeff f W *
            ∏ m : Fin k,
              (∑ i : ι, ∑ j : ι,
                if i = j then (0 : ℝ)
                else cov i j *
                  (if {i, j} ⊆ blockSlice W m then
                    ∏ l ∈ blockSlice W m \ {i, j}, X m (t m).toNNReal (ω m) l
                  else 0)) := by
      intro t
      unfold blockHessianSum
      simp_rw [multilinearPartialDeriv_def]
      -- Pull `∑ W` out of `∑ i, ∑ j`.
      have h1 :
          (∑ i : Fin k → ι, ∑ j : Fin k → ι,
            if ∀ m, i m ≠ j m then
              (∏ m : Fin k, cov (i m) (j m)) *
                ∑ W with blockPairSet i j ⊆ W,
                  fourierCoeff f W *
                    ∏ p ∈ W \ blockPairSet i j, X p.1 (t p.1).toNNReal (ω p.1) p.2
            else 0) =
          ∑ W : Finset (Fin k × ι), fourierCoeff f W *
            ∑ i : Fin k → ι, ∑ j : Fin k → ι,
              if (∀ m, i m ≠ j m) ∧ blockPairSet i j ⊆ W then
                (∏ m : Fin k, cov (i m) (j m)) *
                  ∏ p ∈ W \ blockPairSet i j, X p.1 (t p.1).toNNReal (ω p.1) p.2
              else 0 := by
        -- Swap `∑ i, ∑ j` with `∑ W`.
        trans (∑ i : Fin k → ι, ∑ j : Fin k → ι, ∑ W : Finset (Fin k × ι),
            if (∀ m, i m ≠ j m) ∧ blockPairSet i j ⊆ W then
              fourierCoeff f W *
                ((∏ m : Fin k, cov (i m) (j m)) *
                  ∏ p ∈ W \ blockPairSet i j, X p.1 (t p.1).toNNReal (ω p.1) p.2)
            else 0)
        · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hne : ∀ m, i m ≠ j m
          · rw [ite_eq_left hne, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun W _ ↦ ?_
            by_cases hsub : blockPairSet i j ⊆ W
            · rw [ite_eq_left hsub, ite_eq_left ⟨hne, hsub⟩]; ring
            · rw [ite_eq_right hsub, mul_zero, ite_eq_right (fun h ↦ hsub h.2)]
          · simp [hne]
        · conv_lhs =>
            arg 2; ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [h1]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      congr 1
      -- Factor `∑ i, ∑ j` into `∏ m, ∑ a, ∑ b`.
      let term : Fin k → (ι × ι) → ℝ := fun m ab ↦
        if ab.1 = ab.2 then 0
        else cov ab.1 ab.2 *
          (if {ab.1, ab.2} ⊆ blockSlice W m then
            ∏ l ∈ blockSlice W m \ {ab.1, ab.2}, X m (t m).toNNReal (ω m) l
          else 0)
      have hprod_sum :
          (∏ m : Fin k, ∑ a : ι, ∑ b : ι,
            if a = b then (0 : ℝ)
            else cov a b *
              (if {a, b} ⊆ blockSlice W m then
                ∏ l ∈ blockSlice W m \ {a, b}, X m (t m).toNNReal (ω m) l
              else 0)) =
          ∑ ij : Fin k → ι × ι, ∏ m : Fin k, term m (ij m) := by
        rw [← Fintype.prod_sum term]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        rw [Fintype.sum_prod_type]
      rw [hprod_sum]
      let e : ((Fin k → ι) × (Fin k → ι)) ≃ (Fin k → ι × ι) :=
        { toFun := fun p m ↦ (p.1 m, p.2 m)
          invFun := fun g ↦ (fun m ↦ (g m).1, fun m ↦ (g m).2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hpair_sum :
          (∑ i : Fin k → ι, ∑ j : Fin k → ι,
            if (∀ m, i m ≠ j m) ∧ blockPairSet i j ⊆ W then
              (∏ m : Fin k, cov (i m) (j m)) *
                ∏ p ∈ W \ blockPairSet i j, X p.1 (t p.1).toNNReal (ω p.1) p.2
            else 0) =
          ∑ p : (Fin k → ι) × (Fin k → ι),
            if (∀ m, p.1 m ≠ p.2 m) ∧ blockPairSet p.1 p.2 ⊆ W then
              (∏ m : Fin k, cov (p.1 m) (p.2 m)) *
                ∏ q ∈ W \ blockPairSet p.1 p.2, X q.1 (t q.1).toNNReal (ω q.1) q.2
            else 0 :=
        (Fintype.sum_prod_type (f := fun p : (Fin k → ι) × (Fin k → ι) ↦
          if (∀ m, p.1 m ≠ p.2 m) ∧ blockPairSet p.1 p.2 ⊆ W then
            (∏ m : Fin k, cov (p.1 m) (p.2 m)) *
              ∏ q ∈ W \ blockPairSet p.1 p.2, X q.1 (t q.1).toNNReal (ω q.1) q.2
          else 0)).symm
      rw [hpair_sum]
      refine Fintype.sum_equiv e _ _ fun ⟨i, j⟩ ↦ ?_
      have hsub_iff : blockPairSet i j ⊆ W ↔ ∀ m, {i m, j m} ⊆ blockSlice W m := by
        simp only [blockPairSet, Finset.biUnion_subset, Finset.mem_univ, forall_true_left,
          Finset.insert_subset_iff, Finset.singleton_subset_iff, blockSlice, Finset.mem_filter,
          true_and]
      by_cases hcond : (∀ m, i m ≠ j m) ∧ blockPairSet i j ⊆ W
      · have hcond_m : ∀ m, i m ≠ j m ∧ {i m, j m} ⊆ blockSlice W m := fun m ↦
          ⟨hcond.1 m, hsub_iff.1 hcond.2 m⟩
        rw [ite_eq_left hcond]
        have hsdiff_slice : ∀ m, blockSlice (W \ blockPairSet i j) m =
            blockSlice W m \ {i m, j m} := fun m ↦ by
          ext l
          simp only [blockSlice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
            blockPairSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq]
          constructor
          · rintro ⟨hlW, hnot⟩
            refine ⟨hlW, ?_⟩
            rintro (rfl | rfl)
            · exact hnot ⟨m, Or.inl ⟨rfl, rfl⟩⟩
            · exact hnot ⟨m, Or.inr ⟨rfl, rfl⟩⟩
          · rintro ⟨hlW, hnot⟩
            refine ⟨hlW, ?_⟩
            rintro ⟨m', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
            · exact hnot (Or.inl rfl)
            · exact hnot (Or.inr rfl)
        rw [prod_eq_prod_blockSlice, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        simp [e, term, (hcond_m m).1, (hcond_m m).2, hsdiff_slice m]
      · rw [ite_eq_right hcond]
        rw [hsub_iff, ← forall_and] at hcond
        push Not at hcond
        obtain ⟨m, hm⟩ := hcond
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
        by_cases hne : i m = j m
        · simp [e, term, hne]
        · have hnot : ¬ {i m, j m} ⊆ blockSlice W m := hm hne
          simp [e, term, hne, hnot]
    simp_rw [hpt]
    refine iteratedTimeIntegral_sum_prod (fun m ↦ ((τ m (ω m)).untopA : ℝ)) Finset.univ
      (fun W ↦ fourierCoeff f W)
      (fun W m s ↦ ∑ i : ι, ∑ j : ι,
        if i = j then (0 : ℝ)
        else cov i j *
          (if {i, j} ⊆ blockSlice W m then
            ∏ l ∈ blockSlice W m \ {i, j}, X m s.toNNReal (ω m) l
          else 0))
      (fun W _ m ↦ by
        have hcoord : ∀ l : ι, Continuous (fun s : ℝ ↦ X m s.toNNReal (ω m) l) := fun l ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp
            ((hX m).continuous (ω m))).comp continuous_real_toNNReal
        have hsum : ∀ (s : Finset ι) (g : ι → ℝ → ℝ),
            (∀ a ∈ s, Continuous (g a)) → Continuous (fun t ↦ ∑ a ∈ s, g a t) := by
          intro s g hg
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hg a (Finset.mem_insert_self _ _)).add
              (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
        have hprod : ∀ (s : Finset ι),
            Continuous (fun t : ℝ ↦ ∏ l ∈ s, X m t.toNNReal (ω m) l) := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hcoord a).mul ih
        refine hsum Finset.univ _ fun i _ ↦ hsum Finset.univ _ fun j _ ↦ ?_
        split_ifs
        · exact continuous_const
        · exact continuous_const.mul (hprod _)
        · exact continuous_const.mul continuous_const)
  -- Step 5: Integrate `hrhs_expand` over `Measure.pi P` using `integral_fintype_prod_eq_prod`.
  have hterm_int : ∀ W : Finset (Fin k × ι),
      Integrable (fun ω : ∀ m : Fin k, Ω m ↦
        fourierCoeff f W *
          ∏ m : Fin k, ∫ s in (0 : ℝ)..((τ m (ω m)).untopA : ℝ),
            (∑ i : ι, ∑ j : ι,
              if i = j then (0 : ℝ)
              else cov i j *
                (if {i, j} ⊆ blockSlice W m then
                  ∏ l ∈ blockSlice W m \ {i, j}, X m s.toNNReal (ω m) l
                else 0))) (Measure.pi P) := by
    intro W
    -- Each 1D factor is bounded and measurable in `ω m`.
    have hfac_meas : ∀ m : Fin k,
        Measurable (fun ωm : Ω m ↦
          ∫ s in (0 : ℝ)..((τ m ωm).untopA : ℝ),
            (∑ i : ι, ∑ j : ι,
              if i = j then (0 : ℝ)
              else cov i j *
                (if {i, j} ⊆ blockSlice W m then
                  ∏ l ∈ blockSlice W m \ {i, j}, X m s.toNNReal ωm l
                else 0))) := by
      intro m
      let g : EuclideanSpace ℝ ι → ℝ := fun x ↦
        ∑ i : ι, ∑ j : ι,
          if i = j then (0 : ℝ)
          else cov i j *
            (if {i, j} ⊆ blockSlice W m then ∏ l ∈ blockSlice W m \ {i, j}, x l else 0)
      have hg_cont : Continuous g := by
        dsimp only [g]
        have hcoord : ∀ l : ι, Continuous (fun x : EuclideanSpace ℝ ι ↦ x l) := fun l ↦
          (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
        have hsum : ∀ (s : Finset ι) (h : ι → EuclideanSpace ℝ ι → ℝ),
            (∀ a ∈ s, Continuous (h a)) → Continuous (fun x ↦ ∑ a ∈ s, h a x) := by
          intro s h hh
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hh a (Finset.mem_insert_self _ _)).add
              (ih fun b hb ↦ hh b (Finset.mem_insert_of_mem hb))
        have hprod : ∀ (s : Finset ι),
            Continuous (fun x : EuclideanSpace ℝ ι ↦ ∏ l ∈ s, x l) := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (hcoord a).mul ih
        refine hsum Finset.univ _ fun i _ ↦ hsum Finset.univ _ fun j _ ↦ ?_
        split_ifs
        · exact continuous_const
        · exact continuous_const.mul (hprod _)
        · exact continuous_const.mul continuous_const
      exact (hX m).measurable_stopped_timeIntegral hg_cont (hτ m)
    -- Bound each factor uniformly by `ε * ∑ i, ∑ j, |cov i j| * r ^ #(blockSlice W m \ {i, j})`.
    let B : Fin k → ℝ := fun m ↦
      (ε : ℝ) * ∑ i : ι, ∑ j : ι, |cov i j| * r ^ #(blockSlice W m \ {i, j})
    refine Integrable.of_bound
      ((Finset.measurable_prod Finset.univ fun m _ ↦
        (hfac_meas m).comp (measurable_pi_apply m)).const_mul
          (fourierCoeff f W)).aestronglyMeasurable
      (|fourierCoeff f W| * ∏ m : Fin k, B m) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
    gcongr with m _
    have hpt_le : ∀ s ∈ Set.uIoc (0 : ℝ) ((τ m (ω m)).untopA : ℝ),
        ‖∑ i : ι, ∑ j : ι,
          if i = j then (0 : ℝ)
          else cov i j *
            (if {i, j} ⊆ blockSlice W m then
              ∏ l ∈ blockSlice W m \ {i, j}, X m s.toNNReal (ω m) l
            else 0)‖ ≤
          ∑ i : ι, ∑ j : ι, |cov i j| * r ^ #(blockSlice W m \ {i, j}) := by
      intro s hs
      rw [Set.uIoc_of_le ((τ m (ω m)).untopA).coe_nonneg] at hs
      have hs_le : (s.toNNReal : WithTop ℝ≥0) ≤ τ m (ω m) := by
        rw [← hτ_coe]
        exact WithTop.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, abs_zero]
        positivity
      · simp only [hij, ↓reduceIte]
        by_cases hsub : {i, j} ⊆ blockSlice W m
        · simp only [hsub, ↓reduceIte, abs_mul, Finset.abs_prod]
          gcongr
          calc ∏ l ∈ blockSlice W m \ {i, j}, |X m s.toNNReal (ω m) l|
              ≤ ∏ _l ∈ blockSlice W m \ {i, j}, r := by
                gcongr with l _
                exact hbound m (ω m) s.toNNReal hs_le l
            _ = r ^ #(blockSlice W m \ {i, j}) := Finset.prod_const r
        · simp only [hsub, ↓reduceIte, mul_zero, abs_zero]
          positivity
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ((τ m (ω m)).untopA).coe_nonneg] at hint_le
    have hτe : (((τ m (ω m)).untopA : ℝ)) ≤ ε := NNReal.coe_le_coe.2 (hτ_le_ε m (ω m))
    have hsum_nn : 0 ≤ ∑ i : ι, ∑ j : ι, |cov i j| * r ^ #(blockSlice W m \ {i, j}) := by
      positivity
    dsimp only [B]
    nlinarith
  -- Step 6: Put Steps 2, 3, 4, 5 together!
  simp_rw [hrhs_expand]
  rw [integral_finsetSum _ fun W _ ↦ hterm_int W, halt_factor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun m (ωm : Ω m) ↦ ∫ s in (0 : ℝ)..((τ m ωm).untopA : ℝ),
      ∑ i : ι, ∑ j : ι,
        if i = j then (0 : ℝ)
        else cov i j *
          (if {i, j} ⊆ blockSlice W m then
            ∏ l ∈ blockSlice W m \ {i, j}, X m s.toNNReal ωm l
          else 0))]
  simp_rw [hsingle_dynkin]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcoeff : (-(1 / 4 : ℝ)) ^ k = (-1 : ℝ) ^ k / (2 : ℝ) ^ (2 * k) := by
    rw [show -(1 / 4 : ℝ) = (-1 : ℝ) / (2 : ℝ) ^ 2 by norm_num, div_pow, ← pow_mul]
  rw [hcoeff]
  ring

/-! ### Theorem 4: General `r`-box bound and specializations -/

/-- Each `2k`-element subset `U` of `Fin k × ι` arises as `blockPairSet i j` (with `i m ≠ j m`)
for at most `2^k` ordered pairs `(i, j)`. -/
private theorem card_fiber_blockPairSet_le {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset (Fin k × ι)) :
    #((Finset.univ : Finset ((Fin k → ι) × (Fin k → ι))).filter
        fun p ↦ (∀ m, p.1 m ≠ p.2 m) ∧ blockPairSet p.1 p.2 = U) ≤ 2 ^ k := by
  -- Every `(i, j)` in the fiber satisfies `i m, j m ∈ blockSlice U m`; if nonempty, each slice
  -- has cardinality `2`, giving at most `2` choices of `(i m, j m)` per block `m`.
  by_cases hne : ((Finset.univ : Finset ((Fin k → ι) × (Fin k → ι))).filter
      fun p ↦ (∀ m, p.1 m ≠ p.2 m) ∧ blockPairSet p.1 p.2 = U).Nonempty
  · obtain ⟨⟨i₀, j₀⟩, h0⟩ := hne
    rw [Finset.mem_filter] at h0
    have hslice : ∀ m : Fin k, blockSlice U m = {i₀ m, j₀ m} := fun m ↦ by
      rw [← h0.2.2]
      ext l
      simp only [blockSlice, blockPairSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨m', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨m, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨m, Or.inr ⟨rfl, rfl⟩⟩
    -- Map each `(i, j)` in the fiber injectively into `Fin k → Bool` via `m ↦ decide (i m = i₀ m)`.
    have hinj :
        #((Finset.univ : Finset ((Fin k → ι) × (Fin k → ι))).filter
          fun p ↦ (∀ m, p.1 m ≠ p.2 m) ∧ blockPairSet p.1 p.2 = U) ≤
        #(Finset.univ : Finset (Fin k → Bool)) := by
      refine Finset.card_le_card_of_injOn (fun p m ↦ decide (p.1 m = i₀ m))
        (fun _ _ ↦ Finset.mem_univ _) ?_
      intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hpair : ∀ (p : (Fin k → ι) × (Fin k → ι)),
          (∀ m, p.1 m ≠ p.2 m) → blockPairSet p.1 p.2 = U →
          ∀ m, (p.1 m = i₀ m ∧ p.2 m = j₀ m) ∨ (p.1 m = j₀ m ∧ p.2 m = i₀ m) := by
        intro p hne_p hU m
        have hs : ({p.1 m, p.2 m} : Finset ι) = {i₀ m, j₀ m} := by
          rw [← hslice m, ← hU]
          ext l
          simp only [blockSlice, blockPairSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨m, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨m, Or.inr ⟨rfl, rfl⟩⟩
          · rintro ⟨m', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
        have h1 : p.1 m ∈ ({i₀ m, j₀ m} : Finset ι) := by rw [← hs]; simp
        have h2 : p.2 m ∈ ({i₀ m, j₀ m} : Finset ι) := by rw [← hs]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (hne_p m)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd (h1.trans h2.symm) (hne_p m)
      have h1 := hpair p₁ hp₁.2.1 hp₁.2.2
      have h2 := hpair p₂ hp₂.2.1 hp₂.2.2
      ext m
      · have hbm := congrFun heq m
        rcases h1 m with ⟨h1a, _⟩ | ⟨h1a, _⟩ <;> rcases h2 m with ⟨h2a, _⟩ | ⟨h2a, _⟩
        · exact h1a.trans h2a.symm
        · simp [h1a, h2a, (h0.2.1 m).symm] at hbm
        · simp [h1a, h2a, (h0.2.1 m).symm] at hbm
        · exact h1a.trans h2a.symm
      · have hbm := congrFun heq m
        rcases h1 m with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 m with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · exact h1b.trans h2b.symm
        · simp [h1a, h2a, (h0.2.1 m).symm] at hbm
        · simp [h1a, h2a, (h0.2.1 m).symm] at hbm
        · exact h1b.trans h2b.symm
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hinj
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Cardinality of `blockPairSet i j` is `2 * k` whenever `i m ≠ j m` for all `m`. -/
private theorem card_blockPairSet {k : ℕ} {ι : Type*} [DecidableEq ι]
    {i j : Fin k → ι} (hne : ∀ m, i m ≠ j m) :
    #(blockPairSet i j) = 2 * k := by
  unfold blockPairSet
  rw [Finset.card_biUnion]
  · have hpair : ∀ m : Fin k, #({(m, i m), (m, j m)} : Finset (Fin k × ι)) = 2 := fun m ↦ by
      rw [Finset.card_pair]
      intro h
      exact hne m (congrArg Prod.snd h)
    simp [hpair, mul_comm]
  · intro m₁ _ m₂ _ hm
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact hm (congrArg Prod.fst h)

/-- **Theorem 4 (general `r`-box version, `0 ≤ r < 1`)**:
Under the hypotheses of Theorem 4 with paths remaining in `[-r, r]^ι` up to stopping times
`τ_m ≤ ε`, off-diagonal covariance bound `|Σ_{ij}| ≤ γ` (`i ≠ j`), and uniform level-`2k` Fourier
`L₁` bound `∑_{|S| = 2k} |f̂_ρ(S)| ≤ L` under all restrictions `ρ`,
`|E_{S ~ [k]}[(-1)^|S| f(D_S)]| ≤ (ε * γ / (2 * (1 - r)^2))^k * L`. -/
theorem theorem4_general_box {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {ℱ : ∀ m, Filtration ℝ≥0 (mΩ m)}
    {P : ∀ m, Measure (Ω m)}
    {cov : Matrix ι ι ℝ}
    {X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι}
    (hX : ∀ m, IsFilteredBrownian (ℱ m) cov (X m) (P m))
    {τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0}
    (hτ : ∀ m, IsStoppingTime (ℱ m) (τ m))
    {ε : ℝ≥0} (hb : ∀ m ω, τ m ω ≤ ε)
    {r γ L : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hγ : 0 ≤ γ) (hL0 : 0 ≤ L)
    (hbound : ∀ m ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ m ω → ∀ i : ι, |X m s ω i| ≤ r)
    (hcov_off : ∀ i j : ι, i ≠ j → |cov i j| ≤ γ)
    (f : (Fin k × ι → Bool) → ℝ)
    (hL : ∀ ρ : Fin k × ι → Option Bool,
      ∑ S with #S = 2 * k, |fourierCoeff (restrictFun f ρ) S| ≤ L) :
    |expectAlt P X τ f| ≤ ((ε : ℝ) * γ / (2 * (1 - r) ^ 2)) ^ k * L := by
  have : ∀ m, IsProbabilityMeasure (P m) := fun m ↦ (hX m).isProbabilityMeasure
  have hτ_le_ε : ∀ m ω, (τ m ω).untopA ≤ ε := fun m ω ↦ by
    have hne : τ m ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb m ω)
    cases h : τ m ω with
    | top => exact absurd h hne
    | coe q => have h1 := hb m ω; rw [h] at h1; exact WithTop.coe_le_coe.1 h1
  have hτ_coe : ∀ m ω, ((τ m ω).untopA : WithTop ℝ≥0) = τ m ω := fun m ω ↦ by
    have hne : τ m ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb m ω)
    cases h : τ m ω with
    | top => exact absurd h hne
    | coe q => rfl
  rw [expectAlt_eq_iteratedTimeIntegral hX hτ hb hr0 hbound f, abs_mul]
  have hpref : |(-1 : ℝ) ^ k / (2 : ℝ) ^ (2 * k)| = ((2 : ℝ) ^ (2 * k))⁻¹ := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity), one_div]
  rw [hpref]
  -- Pointwise bound on `|blockHessianSum cov f z|` for `z ∈ [-r, r]^{k × ι}`.
  have hH_le : ∀ z : Fin k × ι → ℝ, (∀ p, |z p| ≤ r) →
      |blockHessianSum cov f z| ≤ γ ^ k * (2 : ℝ) ^ k * ((1 - r)⁻¹ ^ (2 * k) * L) := by
    intro z hz
    unfold blockHessianSum
    have hprod_sum :
        (∑ i : Fin k → ι, ∑ j : Fin k → ι,
          if ∀ m, i m ≠ j m then
            (∏ m : Fin k, cov (i m) (j m)) * multilinearPartialDeriv f (blockPairSet i j) z
          else 0) =
        ∑ p : (Fin k → ι) × (Fin k → ι),
          if ∀ m, p.1 m ≠ p.2 m then
            (∏ m : Fin k, cov (p.1 m) (p.2 m)) * multilinearPartialDeriv f (blockPairSet p.1 p.2) z
          else 0 :=
      (Fintype.sum_prod_type (f := fun p : (Fin k → ι) × (Fin k → ι) ↦
        if ∀ m, p.1 m ≠ p.2 m then
          (∏ m : Fin k, cov (p.1 m) (p.2 m)) * multilinearPartialDeriv f (blockPairSet p.1 p.2) z
        else 0)).symm
    rw [hprod_sum]
    have hstep1 :
        |∑ p : (Fin k → ι) × (Fin k → ι),
          if ∀ m, p.1 m ≠ p.2 m then
            (∏ m : Fin k, cov (p.1 m) (p.2 m)) * multilinearPartialDeriv f (blockPairSet p.1 p.2) z
          else 0| ≤
        γ ^ k * ∑ p : (Fin k → ι) × (Fin k → ι),
          if ∀ m, p.1 m ≠ p.2 m then
            |multilinearPartialDeriv f (blockPairSet p.1 p.2) z|
          else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hne : ∀ m, p.1 m ≠ p.2 m
      · rw [ite_eq_left hne, ite_eq_left hne, abs_mul, Finset.abs_prod]
        gcongr
        calc ∏ m : Fin k, |cov (p.1 m) (p.2 m)|
            ≤ ∏ _m : Fin k, γ := by
              gcongr with m _
              exact hcov_off _ _ (hne m)
          _ = γ ^ k := by simp
      · rw [ite_eq_right hne, ite_eq_right hne, abs_zero, mul_zero]
    have hstep2 :
        ∑ p : (Fin k → ι) × (Fin k → ι),
          (if ∀ m, p.1 m ≠ p.2 m then
            |multilinearPartialDeriv f (blockPairSet p.1 p.2) z|
          else 0) ≤
        (2 : ℝ) ^ k * ∑ U with #U = 2 * k, |multilinearPartialDeriv f U z| := by
      rw [← Finset.sum_filter]
      have hgroup :
          ∑ p ∈ Finset.univ.filter (fun p : (Fin k → ι) × (Fin k → ι) ↦ ∀ m, p.1 m ≠ p.2 m),
            |multilinearPartialDeriv f (blockPairSet p.1 p.2) z| =
          ∑ U with #U = 2 * k,
            (#(Finset.univ.filter (fun p : (Fin k → ι) × (Fin k → ι) ↦
                (∀ m, p.1 m ≠ p.2 m) ∧ blockPairSet p.1 p.2 = U)) : ℝ) *
              |multilinearPartialDeriv f U z| := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun p : (Fin k → ι) × (Fin k → ι) ↦ blockPairSet p.1 p.2)
          (t := Finset.univ.filter fun U : Finset (Fin k × ι) ↦ #U = 2 * k)]
        · refine Finset.sum_congr rfl fun U _ ↦ ?_
          have hcongr :
              ∑ p ∈ (Finset.univ.filter (fun p : (Fin k → ι) × (Fin k → ι) ↦
                  ∀ m, p.1 m ≠ p.2 m)).filter (fun p ↦ blockPairSet p.1 p.2 = U),
                |multilinearPartialDeriv f (blockPairSet p.1 p.2) z| =
              ∑ _p ∈ (Finset.univ.filter (fun p : (Fin k → ι) × (Fin k → ι) ↦
                  ∀ m, p.1 m ≠ p.2 m)).filter (fun p ↦ blockPairSet p.1 p.2 = U),
                |multilinearPartialDeriv f U z| :=
            Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_filter] at hp; rw [hp.2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          congr 3
          ext p
          simp [Finset.mem_filter]
        · intro p hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨Finset.mem_univ _, card_blockPairSet hp.2⟩
      rw [hgroup, Finset.mul_sum]
      refine Finset.sum_le_sum fun U _ ↦ ?_
      gcongr
      exact_mod_cast card_fiber_blockPairSet_le U
    have hstep3 := sum_abs_multilinearPartialDeriv_le_of_levelL1 f hr1 hz (2 * k) hL
    have h2γ : 0 ≤ γ ^ k * (2 : ℝ) ^ k := by positivity
    calc |∑ p : (Fin k → ι) × (Fin k → ι),
          if ∀ m, p.1 m ≠ p.2 m then
            (∏ m : Fin k, cov (p.1 m) (p.2 m)) * multilinearPartialDeriv f (blockPairSet p.1 p.2) z
          else 0|
        ≤ γ ^ k * ((2 : ℝ) ^ k * ∑ U with #U = 2 * k, |multilinearPartialDeriv f U z|) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (pow_nonneg hγ k))
      _ = γ ^ k * (2 : ℝ) ^ k * ∑ U with #U = 2 * k, |multilinearPartialDeriv f U z| := by ring
      _ ≤ γ ^ k * (2 : ℝ) ^ k * ((1 - r)⁻¹ ^ (2 * k) * L) :=
          mul_le_mul_of_nonneg_left hstep3 h2γ
  -- Pointwise bound on `|iteratedTimeIntegral ...|` for every `ω`.
  let M : ℝ := γ ^ k * (2 : ℝ) ^ k * ((1 - r)⁻¹ ^ (2 * k) * L)
  have hM0 : 0 ≤ M := by
    have h1r : 0 ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
    dsimp [M]; positivity
  have hiter_le : ∀ ω : ∀ m : Fin k, Ω m,
      |iteratedTimeIntegral (fun m ↦ ((τ m (ω m)).untopA : ℝ))
        (fun t ↦ blockHessianSum cov f (fun p ↦ X p.1 (t p.1).toNNReal (ω p.1) p.2))| ≤
        (ε : ℝ) ^ k * M := by
    intro ω
    have h1 := abs_iteratedTimeIntegral_le hM0 (fun m ↦ ((τ m (ω m)).untopA).coe_nonneg)
      (g := fun t ↦ blockHessianSum cov f (fun p ↦ X p.1 (t p.1).toNNReal (ω p.1) p.2))
      fun t ht ↦ hH_le _ fun p ↦ by
        have ht_le : ((t p.1).toNNReal : WithTop ℝ≥0) ≤ τ p.1 (ω p.1) := by
          rw [← hτ_coe]
          exact WithTop.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 (ht p.1).2)
        exact hbound p.1 (ω p.1) (t p.1).toNNReal ht_le p.2
    refine h1.trans ?_
    gcongr
    calc ∏ m : Fin k, ((τ m (ω m)).untopA : ℝ)
        ≤ ∏ _m : Fin k, (ε : ℝ) := by
          gcongr with m _
          exact NNReal.coe_le_coe.2 (hτ_le_ε m (ω m))
      _ = (ε : ℝ) ^ k := by simp
  -- Bound the expectation over `Measure.pi P` (a probability measure).
  have hE_le :
      |∫ ω, iteratedTimeIntegral (fun m ↦ ((τ m (ω m)).untopA : ℝ))
        (fun t ↦ blockHessianSum cov f (fun p ↦ X p.1 (t p.1).toNNReal (ω p.1) p.2))
        ∂(Measure.pi P)| ≤ (ε : ℝ) ^ k * M := by
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const (μ := Measure.pi P)
      (f := fun ω : ∀ m : Fin k, Ω m ↦
        iteratedTimeIntegral (fun m ↦ ((τ m (ω m)).untopA : ℝ))
          (fun t ↦ blockHessianSum cov f (fun p ↦ X p.1 (t p.1).toNNReal (ω p.1) p.2)))
      (C := (ε : ℝ) ^ k * M) (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hiter_le ω)
    have hprob : ((Measure.pi P).real Set.univ) = 1 := by
      simp [Measure.real]
    simpa [Real.norm_eq_abs, hprob] using hnorm
  -- Combine prefactor `2^(-2k)` with `ε^k * M`.
  calc ((2 : ℝ) ^ (2 * k))⁻¹ *
        |∫ ω, iteratedTimeIntegral (fun m ↦ ((τ m (ω m)).untopA : ℝ))
          (fun t ↦ blockHessianSum cov f (fun p ↦ X p.1 (t p.1).toNNReal (ω p.1) p.2))
          ∂(Measure.pi P)|
      ≤ ((2 : ℝ) ^ (2 * k))⁻¹ * ((ε : ℝ) ^ k * M) :=
        mul_le_mul_of_nonneg_left hE_le (by positivity)
    _ = ((ε : ℝ) * γ / (2 * (1 - r) ^ 2)) ^ k * L := by
        dsimp only [M]
        have h1 : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ 2) ^ k := by rw [pow_mul]
        have h2 : (1 - r)⁻¹ ^ (2 * k) = ((1 - r) ^ 2)⁻¹ ^ k := by
          rw [pow_mul, inv_pow]
        rw [h1, h2, div_pow, mul_pow, mul_pow, inv_pow]
        have h1r : (1 - r) ^ 2 ≠ 0 := by positivity
        field_simp
        rw [← pow_mul, ← pow_mul, mul_comm k 2]
        ring

/-- **Theorem 4 on the `[-1/2, 1/2]` box**: at `r = 1 / 2`, the bound simplifies to
`(2 * ε * γ)^k * L`. -/
theorem theorem4_half_box {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {ℱ : ∀ m, Filtration ℝ≥0 (mΩ m)}
    {P : ∀ m, Measure (Ω m)}
    {cov : Matrix ι ι ℝ}
    {X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι}
    (hX : ∀ m, IsFilteredBrownian (ℱ m) cov (X m) (P m))
    {τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0}
    (hτ : ∀ m, IsStoppingTime (ℱ m) (τ m))
    {ε : ℝ≥0} (hb : ∀ m ω, τ m ω ≤ ε)
    {γ L : ℝ} (hγ : 0 ≤ γ) (hL0 : 0 ≤ L)
    (hbound : ∀ m ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ m ω → ∀ i : ι, |X m s ω i| ≤ 1 / 2)
    (hcov_off : ∀ i j : ι, i ≠ j → |cov i j| ≤ γ)
    (f : (Fin k × ι → Bool) → ℝ)
    (hL : ∀ ρ : Fin k × ι → Option Bool,
      ∑ S with #S = 2 * k, |fourierCoeff (restrictFun f ρ) S| ≤ L) :
    |expectAlt P X τ f| ≤ (2 * (ε : ℝ) * γ) ^ k * L := by
  have h := theorem4_general_box hX hτ hb (r := 1 / 2) (by norm_num) (by norm_num) hγ hL0
    hbound hcov_off f hL
  have hsimp : (ε : ℝ) * γ / (2 * (1 - (1 / 2 : ℝ)) ^ 2) = 2 * (ε : ℝ) * γ := by ring
  simpa only [hsimp] using h

/-- **Theorem 4 on `[-r, r]` with `r ≤ 1 - 1 / √2` (e.g., `r = 1 / 4`)**: whenever
`2 * (1 - r)^2 ≥ 1`, the bound gives the paper's literal `(ε * γ)^k * L`. -/
theorem theorem4_literal_bound_of_small_box {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin k → Type*} {mΩ : ∀ m, MeasurableSpace (Ω m)}
    {ℱ : ∀ m, Filtration ℝ≥0 (mΩ m)}
    {P : ∀ m, Measure (Ω m)}
    {cov : Matrix ι ι ℝ}
    {X : ∀ m : Fin k, ℝ≥0 → Ω m → EuclideanSpace ℝ ι}
    (hX : ∀ m, IsFilteredBrownian (ℱ m) cov (X m) (P m))
    {τ : ∀ m : Fin k, Ω m → WithTop ℝ≥0}
    (hτ : ∀ m, IsStoppingTime (ℱ m) (τ m))
    {ε : ℝ≥0} (hb : ∀ m ω, τ m ω ≤ ε)
    {r γ L : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hr_small : 1 ≤ 2 * (1 - r) ^ 2)
    (hγ : 0 ≤ γ) (hL0 : 0 ≤ L)
    (hbound : ∀ m ω, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ m ω → ∀ i : ι, |X m s ω i| ≤ r)
    (hcov_off : ∀ i j : ι, i ≠ j → |cov i j| ≤ γ)
    (f : (Fin k × ι → Bool) → ℝ)
    (hL : ∀ ρ : Fin k × ι → Option Bool,
      ∑ S with #S = 2 * k, |fourierCoeff (restrictFun f ρ) S| ≤ L) :
    |expectAlt P X τ f| ≤ ((ε : ℝ) * γ) ^ k * L := by
  have h := theorem4_general_box hX hτ hb hr0 hr1 hγ hL0 hbound hcov_off f hL
  refine h.trans ?_
  gcongr
  exact div_le_self (by positivity) hr_small

/-! ### Compiling witness for the Equation (2) prefactor discrepancy at `k = 1, N = 2` -/

/-- At `k = 1`, `N = 2`, `f(x_0, x_1) = x_0 * x_1`, and deterministic time `τ ≡ ε`, the alternating
expectation `E_{S ~ [1]}[(-1)^|S| f(D_S)]` equals `-(1 / 2) * ε * Σ_{0, 1}`, which matches the
corrected Equation (2) prefactor `(-1)^1 / 2^2 = -1 / 4` (times `∫_0^ε 2 Σ_{0, 1} dt`), whereas
the source paper's printed prefactor `(-1)^(k-1) / 2^(2k-1) = +1 / 2` evaluates to `+ε * Σ_{0, 1}`
and differs by a factor of `-2` whenever `ε * Σ_{0, 1} ≠ 0`. -/
theorem eq2_prefactor_witness {ε γ : ℝ} (hε : ε ≠ 0) (hγ : γ ≠ 0) :
    let trueAlt := (2 : ℝ)⁻¹ * (0 - ε * γ)
    let correctedRHS := ((-1 : ℝ) ^ 1 / (2 : ℝ) ^ (2 * 1)) * (ε * (γ + γ))
    let paperRHS := ((-1 : ℝ) ^ (1 - 1) / (2 : ℝ) ^ (2 * 1 - 1)) * (ε * (γ + γ))
    trueAlt = correctedRHS ∧ trueAlt ≠ paperRHS := by
  dsimp only
  constructor
  · ring
  · intro h
    have hmul : ε * γ = 0 := by linarith
    exact mul_ne_zero hε hγ hmul

end Papers.lipics_stacs_2022_60
