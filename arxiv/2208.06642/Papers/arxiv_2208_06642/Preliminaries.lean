module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elif Deniz, Adnan Rashid, Osman Hasan,
   Sofiène Tahar, "On the Formalization of the Heat Conduction Problem in HOL",
   arXiv:2208.06642, https://arxiv.org/abs/2208.06642. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Separation.Hausdorff

/-!
# Preliminaries for the 1D Heat Conduction Formalization

Section 3 (`main.tex:94-155`) of Deniz, Rashid, Hasan, and Tahar,
*On the Formalization of the Heat Conduction Problem in HOL* (`arXiv:2208.06642`).

This module recalls Mathlib's canonical real derivative (`deriv`) and iterated real derivative
(`iteratedDeriv`) for Definitions 1–2 (`DEF:real_deriv`, `DEF:higher_real_deriv`), and formalizes
ordered partial-sum convergence over subsets of `ℕ` (`RealSums`, `RealSummable`, `realInfsum`)
matching HOL Light's `real_sums`, `real_summable`, and `real_infsum` (Definitions 3–5,
`DEF:real_sums`, `DEF:real_summability`, `DEF:real_infsum`), together with Theorem 1
(`THM:alternative_infsum`) and abstraction-preserving API lemmas used by downstream sections.
-/

public section

namespace Papers.arxiv_2208_06642

open Filter Topology

/-- Definition 1 (`DEF:real_deriv`, `main.tex:98-102`): real derivative of a real-valued function,
realized via Mathlib's canonical `deriv`. -/
noncomputable abbrev realDerivative : (ℝ → ℝ) → ℝ → ℝ := deriv

/-- Definition 2 (`DEF:higher_real_deriv`, `main.tex:105-111`): `n`-th order real derivative of a
real-valued function, realized via Mathlib's canonical `iteratedDeriv`. -/
noncomputable abbrev higherRealDerivative : ℕ → (ℝ → ℝ) → ℝ → ℝ := iteratedDeriv

/-- Definition 3 (`DEF:real_sums`, `main.tex:116-121`): ordered series convergence over `s : Set ℕ`,
saying that the partial sums `∑ k ∈ Finset.range (n + 1), s.indicator f k` (corresponding to
`sum (s ∩ {0, ..., n}) f`) converge to `l` as `n → ∞`. -/
def RealSums (s : Set ℕ) (f : ℕ → ℝ) (l : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), s.indicator f k) atTop (𝓝 l)

/-- Definition 4 (`DEF:real_summability`, `main.tex:126-130`): existence of a limit for the ordered
series of `f` over `s : Set ℕ`. -/
def RealSummable (s : Set ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ l : ℝ, RealSums s f l

/-- Definition 5 (`DEF:real_infsum`, `main.tex:134-139`): limit value of the ordered infinite sum of
`f` over `s : Set ℕ`, matching HOL Light's `@l. (f real_sums l) s`. -/
noncomputable def realInfsum (s : Set ℕ) (f : ℕ → ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), s.indicator f k)

/-- Theorem 1 (`THM:alternative_infsum`, `main.tex:150-155`): alternate limit representation of an
infinite summation over `s : Set ℕ`. -/
theorem alternative_infsum (f : ℕ → ℝ → ℝ) (x : ℝ) (s : Set ℕ) :
    realInfsum s (fun w ↦ f w x) =
      limUnder atTop (fun k : ℕ ↦ ∑ w ∈ Finset.range (k + 1), s.indicator (fun w ↦ f w x) w) := by
  rw [realInfsum]

/-- Characterization of `RealSums` in terms of partial sums over `Finset.range (n + 1)`. -/
theorem realSums_iff {s : Set ℕ} {f : ℕ → ℝ} {l : ℝ} :
    RealSums s f l ↔
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), s.indicator f k) atTop (𝓝 l) := by
  rfl

/-- Characterization of `RealSummable` as existence of a `RealSums` limit. -/
theorem realSummable_iff {s : Set ℕ} {f : ℕ → ℝ} :
    RealSummable s f ↔ ∃ l : ℝ, RealSums s f l := by
  rfl

/-- Uniqueness of the `RealSums` limit. -/
theorem RealSums.unique {s : Set ℕ} {f : ℕ → ℝ} {l₁ l₂ : ℝ}
    (h₁ : RealSums s f l₁) (h₂ : RealSums s f l₂) : l₁ = l₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A convergent `RealSums` series has `realInfsum` equal to its limit. -/
theorem RealSums.realInfsum_eq {s : Set ℕ} {f : ℕ → ℝ} {l : ℝ} (h : RealSums s f l) :
    realInfsum s f = l :=
  h.limUnder_eq

/-- A convergent `RealSums` series is `RealSummable`. -/
theorem RealSums.realSummable {s : Set ℕ} {f : ℕ → ℝ} {l : ℝ} (h : RealSums s f l) :
    RealSummable s f :=
  ⟨l, h⟩

/-- A `RealSummable` series converges to its `realInfsum`. -/
theorem RealSummable.realSums_realInfsum {s : Set ℕ} {f : ℕ → ℝ} (h : RealSummable s f) :
    RealSums s f (realInfsum s f) :=
  tendsto_nhds_limUnder h

/-- Unconditional Mathlib `HasSum` over `s.indicator f` implies ordered `RealSums`. -/
theorem RealSums.of_hasSum {s : Set ℕ} {f : ℕ → ℝ} {l : ℝ} (h : HasSum (s.indicator f) l) :
    RealSums s f l :=
  h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Unconditional Mathlib `Summable` of `s.indicator f` implies `RealSummable`. -/
theorem RealSummable.of_summable {s : Set ℕ} {f : ℕ → ℝ} (h : Summable (s.indicator f)) :
    RealSummable s f :=
  (RealSums.of_hasSum h.hasSum).realSummable

/-- When `s.indicator f` is unconditionally summable, `realInfsum s f` equals Mathlib's `tsum`. -/
theorem realInfsum_eq_tsum {s : Set ℕ} {f : ℕ → ℝ} (h : Summable (s.indicator f)) :
    realInfsum s f = ∑' k : ℕ, s.indicator f k :=
  (RealSums.of_hasSum h.hasSum).realInfsum_eq

/-- The zero series converges to `0` over any index set `s`. -/
theorem realSums_zero (s : Set ℕ) : RealSums s (fun _ ↦ 0) 0 := by
  simp [RealSums]

/-- The infinite sum of the zero function is `0`. -/
@[simp]
theorem realInfsum_zero (s : Set ℕ) : realInfsum s (fun _ ↦ 0) = 0 :=
  (realSums_zero s).realInfsum_eq

/-- Extensionality for `RealSums` when two functions agree on `s`. -/
theorem RealSums.congr {s : Set ℕ} {f g : ℕ → ℝ} {l : ℝ}
    (hf : RealSums s f l) (hfg : ∀ k ∈ s, f k = g k) : RealSums s g l := by
  have hind : s.indicator f = s.indicator g := Set.indicator_congr hfg
  simpa [RealSums, hind] using hf

/-- Extensionality for `realInfsum` when two functions agree on `s`. -/
theorem realInfsum_congr {s : Set ℕ} {f g : ℕ → ℝ} (hfg : ∀ k ∈ s, f k = g k) :
    realInfsum s f = realInfsum s g := by
  have hind : s.indicator f = s.indicator g := Set.indicator_congr hfg
  simp [realInfsum, hind]

/-- Addition of two `RealSums` series. -/
theorem RealSums.add {s : Set ℕ} {f g : ℕ → ℝ} {l₁ l₂ : ℝ}
    (hf : RealSums s f l₁) (hg : RealSums s g l₂) :
    RealSums s (fun k ↦ f k + g k) (l₁ + l₂) := by
  have hsum : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), s.indicator (fun k ↦ f k + g k) k =
        (∑ k ∈ Finset.range (n + 1), s.indicator f k) +
          ∑ k ∈ Finset.range (n + 1), s.indicator g k := by
    intro n
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ s <;> simp [hk]
  simpa [RealSums, hsum] using Filter.Tendsto.add hf hg

/-- Scalar multiplication of a `RealSums` series on the left. -/
theorem RealSums.const_mul {s : Set ℕ} {f : ℕ → ℝ} {l : ℝ}
    (hf : RealSums s f l) (a : ℝ) :
    RealSums s (fun k ↦ a * f k) (a * l) := by
  have hsum : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), s.indicator (fun k ↦ a * f k) k =
        a * ∑ k ∈ Finset.range (n + 1), s.indicator f k := by
    intro n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ s <;> simp [hk]
  simpa [RealSums, hsum] using Filter.Tendsto.const_mul a hf

/-- Scalar multiplication on the left commutes with `realInfsum` for convergent series. -/
theorem RealSummable.realInfsum_const_mul {s : Set ℕ} {f : ℕ → ℝ}
    (hf : RealSummable s f) (a : ℝ) :
    realInfsum s (fun k ↦ a * f k) = a * realInfsum s f :=
  (hf.realSums_realInfsum.const_mul a).realInfsum_eq

/-- If `f` vanishes for all `k > N`, then `f` sums over `s` to its `N`-th partial sum. -/
theorem realSums_of_eq_zero_of_gt {s : Set ℕ} {f : ℕ → ℝ} {N : ℕ}
    (hzero : ∀ k > N, f k = 0) :
    RealSums s f (∑ k ∈ Finset.range (N + 1), s.indicator f k) := by
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) fun k _ hk ↦ ?_
  have hgt : k > N := by
    simp only [Finset.mem_range, not_lt] at hk
    omega
  by_cases hks : k ∈ s <;> simp [hks, hzero k hgt]

/-- For a series over `Set.Ici 1` converging in the sense of `RealSums`, the individual terms
converge to `0`. -/
theorem RealSums.tendsto_zero_of_Ici_one {f : ℕ → ℝ} {l : ℝ}
    (hf : RealSums (Set.Ici 1) f l) : Tendsto f atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), (Set.Ici 1).indicator f k
  have hS : Tendsto S atTop (𝓝 l) := hf
  have hS_shift : Tendsto (fun n ↦ S (n + 1)) atTop (𝓝 l) :=
    hS.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun n ↦ S (n + 1) - S n) atTop (𝓝 (l - l)) := hS_shift.sub hS
  rw [sub_self] at hdiff
  have heq : ∀ n : ℕ, S (n + 1) - S n = f (n + 1) := by
    intro n
    simp only [S, Finset.sum_range_succ, add_sub_cancel_left]
    rw [Set.indicator_of_mem (by simp : n + 1 ∈ Set.Ici 1)]
  have hshift : Tendsto (fun n ↦ f (n + 1)) atTop (𝓝 0) := by
    simpa [heq] using hdiff
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Partial-sum formulation over `Finset.Icc 1 n` for `RealSums (Set.Ici 1)`. -/
theorem sum_range_succ_indicator_Ici_one (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Set.Ici 1).indicator f k =
      ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Set.indicator_of_mem (by simp : m + 1 ∈ Set.Ici 1)]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]

end Papers.arxiv_2208_06642

end
