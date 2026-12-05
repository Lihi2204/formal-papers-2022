module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymptotic Transfer and Complete Inverse-Power Expansions

This module develops the analytical machinery underlying the moment-pumping arguments for fringe
pattern counts in random ranked tree-child networks under standard Lean axioms:

1. **Paper asymptotic relation (`AsymptoticSim`) and complete asymptotic expansions
   (`HasCompleteAsymptoticExpansion`)**: `f(n) ~ c g(n)` via `(f - c • g) =o[atTop] g` (supporting
   both `c ≠ 0` and `c = 0`), and inverse-power expansions `f(n) ~ ∑_{ℓ ≥ 0} λ_ℓ / n^ℓ` closed
   under linear combinations, Cauchy products, powers, `1 / (n - c)`, and `(n - a) / (n - b)`.
2. **Closed-form solution and asymptotic transfer for first-order recurrences**: exact telescoping
   solution `recurrence_solution_eq` and power-law transfer `asymptoticSim_of_recurrence` for
   `φ(n + 1) = (1 - κ / n)^2 φ(n) + ψ(n)` when `ψ(n) ~ c n^α` with `α > -2κ - 1`, yielding
   `φ(n) ~ (c / (2κ + α + 1)) n^(α + 1)` via binomial normalization and Stolz–Cesàro summation.

## Main declarations

* `Papers.arxiv_2204_07676.AsymptoticSim`, `Papers.arxiv_2204_07676.asymptoticSim_def`,
  `Papers.arxiv_2204_07676.asymptoticSim_zero_iff`,
  `Papers.arxiv_2204_07676.asymptoticSim_iff_tendsto_div`.
* `Papers.arxiv_2204_07676.HasCompleteAsymptoticExpansion`,
  `Papers.arxiv_2204_07676.HasCompleteAsymptoticExpansion.mul`,
  `Papers.arxiv_2204_07676.hasCompleteAsymptoticExpansion_one_div_sub`,
  `Papers.arxiv_2204_07676.exists_hasCompleteAsymptoticExpansion_div_sub`.
* `Papers.arxiv_2204_07676.recurrence_solution_eq`,
  `Papers.arxiv_2204_07676.asymptoticSim_of_recurrence`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`):
* Section 2 Remark 1 and : `AsymptoticSim`, `HasCompleteAsymptoticExpansion`.
* Section 2 Lemma 4: `recurrence_solution_eq`, `asymptoticSim_of_recurrence`.

## Formalization Notes

Formalization note on Section 2 (, line 242 of `pattern-RTCN-sub.tex`): the
displayed closed-form recurrence solution prints `\psi_{\kappa+1}` in place of the initial value
`\phi_{\kappa+1}` introduced on line 228; `recurrence_solution_eq` states the exact identity with
`φ (κ + 1)` (the asymptotic transfer in Lemma 4 is unaffected because any constant initial term is
`O(1)` inside the normalized sum).
-/

public section

open Asymptotics Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2204_07676

/-! ### 1. Paper Asymptotic Relation and Complete Asymptotic Expansions -/

/-- The asymptotic relation `f(n) ~ c g(n)` as `n → ∞`, defined by `(f - c • g) =o[atTop] g` so
that it applies uniformly to nonzero constants `c` and to `c = 0` (`f =o[atTop] g`). -/
def AsymptoticSim (f : ℕ → ℝ) (c : ℝ) (g : ℕ → ℝ) : Prop :=
  (fun n ↦ f n - c * g n) =o[Filter.atTop] g

/-- Unfolding characterization of `AsymptoticSim`. -/
theorem asymptoticSim_def (f : ℕ → ℝ) (c : ℝ) (g : ℕ → ℝ) :
    AsymptoticSim f c g ↔ (fun n ↦ f n - c * g n) =o[Filter.atTop] g := Iff.rfl

@[simp, grind =]
theorem asymptoticSim_zero_iff {f g : ℕ → ℝ} :
    AsymptoticSim f 0 g ↔ f =o[Filter.atTop] g := by simp [asymptoticSim_def]

/-- When `g n` is eventually nonzero, `AsymptoticSim f c g` is equivalent to `f n / g n → c`. -/
theorem asymptoticSim_iff_tendsto_div {f g : ℕ → ℝ} {c : ℝ}
    (hg : ∀ᶠ n in Filter.atTop, g n ≠ 0) :
    AsymptoticSim f c g ↔ Tendsto (fun n ↦ f n / g n) Filter.atTop (𝓝 c) := by
  rw [asymptoticSim_def, isLittleO_iff_tendsto' (hg.mono fun _ hn h0 ↦ absurd h0 hn)]
  conv_rhs => rw [← tendsto_sub_nhds_zero_iff]
  exact tendsto_congr' (hg.mono fun n hn ↦ by dsimp only; rw [sub_div, mul_div_cancel_right₀ _ hn])

/-- Eventual congruence in the left argument of `AsymptoticSim`. -/
theorem AsymptoticSim.congr_eventually {f₁ f₂ g : ℕ → ℝ} {c : ℝ}
    (h : AsymptoticSim f₁ c g) (hf : f₁ =ᶠ[Filter.atTop] f₂) : AsymptoticSim f₂ c g :=
  h.congr' (hf.mono fun _ hn ↦ by dsimp only; rw [hn]) EventuallyEq.rfl

/-- Eventual congruence in the right argument of `AsymptoticSim`. -/
theorem AsymptoticSim.congr_eventually_right {f g₁ g₂ : ℕ → ℝ} {c : ℝ}
    (h : AsymptoticSim f c g₁) (hg : g₁ =ᶠ[Filter.atTop] g₂) : AsymptoticSim f c g₂ :=
  h.congr' (hg.mono fun _ hn ↦ by dsimp only; rw [hn]) hg

/-- Sum of two sequences satisfying `AsymptoticSim` with respect to the same scale `g`. -/
theorem AsymptoticSim.add {f₁ f₂ g : ℕ → ℝ} {c₁ c₂ : ℝ}
    (h₁ : AsymptoticSim f₁ c₁ g) (h₂ : AsymptoticSim f₂ c₂ g) :
    AsymptoticSim (fun n ↦ f₁ n + f₂ n) (c₁ + c₂) g :=
  (IsLittleO.add h₁ h₂).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

/-- Difference of two sequences satisfying `AsymptoticSim` with respect to the same scale `g`. -/
theorem AsymptoticSim.sub {f₁ f₂ g : ℕ → ℝ} {c₁ c₂ : ℝ}
    (h₁ : AsymptoticSim f₁ c₁ g) (h₂ : AsymptoticSim f₂ c₂ g) :
    AsymptoticSim (fun n ↦ f₁ n - f₂ n) (c₁ - c₂) g :=
  (IsLittleO.sub h₁ h₂).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

/-- Scalar multiplication of an `AsymptoticSim` relation. -/
theorem AsymptoticSim.const_mul {f g : ℕ → ℝ} {c : ℝ} (a : ℝ) (h : AsymptoticSim f c g) :
    AsymptoticSim (fun n ↦ a * f n) (a * c) g :=
  (h.const_mul_left a).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

/-- Adding an `=o[atTop] g` perturbation preserves `AsymptoticSim f c g`. -/
theorem AsymptoticSim.add_isLittleO {f h g : ℕ → ℝ} {c : ℝ}
    (hf : AsymptoticSim f c g) (hh : h =o[Filter.atTop] g) : AsymptoticSim (f + h) c g :=
  (IsLittleO.add hf hh).congr' (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)
    EventuallyEq.rfl

/-- Finite sum of `AsymptoticSim` relations sharing a common scale `g`. -/
theorem AsymptoticSim.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {c : ι → ℝ}
    {g : ℕ → ℝ} (h : ∀ i ∈ s, AsymptoticSim (f i) (c i) g) :
    AsymptoticSim (fun n ↦ ∑ i ∈ s, f i n) (∑ i ∈ s, c i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [asymptoticSim_zero_iff]
  | insert a s ha ih =>
    have hsum := (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))
    have hlhs : (fun n ↦ f a n + ∑ i ∈ s, f i n) = fun n ↦ ∑ i ∈ insert a s, f i n :=
      funext fun n ↦ (Finset.sum_insert ha (f := fun i ↦ f i n)).symm
    rwa [hlhs, ← Finset.sum_insert ha] at hsum

/-- Any sequence satisfying `AsymptoticSim f c g` is `=O[atTop] g`. -/
theorem AsymptoticSim.isBigO_right {f g : ℕ → ℝ} {c : ℝ} (h : AsymptoticSim f c g) :
    f =O[Filter.atTop] g := by
  have hlo : (fun n ↦ f n - c * g n) =o[Filter.atTop] g := h
  exact (hlo.isBigO.add ((isBigO_refl g atTop).const_mul_left c)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

/-- Product of two `AsymptoticSim` relations. -/
theorem AsymptoticSim.mul {f₁ f₂ g₁ g₂ : ℕ → ℝ} {c₁ c₂ : ℝ}
    (h₁ : AsymptoticSim f₁ c₁ g₁) (h₂ : AsymptoticSim f₂ c₂ g₂) :
    AsymptoticSim (fun n ↦ f₁ n * f₂ n) (c₁ * c₂) (fun n ↦ g₁ n * g₂ n) := by
  have p1 : (fun n ↦ f₁ n * (f₂ n - c₂ * g₂ n)) =o[atTop] (fun n ↦ g₁ n * g₂ n) :=
    h₁.isBigO_right.mul_isLittleO h₂
  have p2 : (fun n ↦ (f₁ n - c₁ * g₁ n) * (c₂ * g₂ n)) =o[atTop] (fun n ↦ g₁ n * g₂ n) :=
    IsLittleO.mul_isBigO h₁ ((isBigO_refl g₂ atTop).const_mul_left c₂)
  exact (p1.add p2).congr' (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl

/-- If `f(n) ~ c n^α` and `α < β`, then `f(n) = o(n^β)`. -/
theorem AsymptoticSim.isLittleO_rpow_of_lt {f : ℕ → ℝ} {c α β : ℝ}
    (hf : AsymptoticSim f c (fun n ↦ (n : ℝ) ^ α)) (hαβ : α < β) :
    f =o[Filter.atTop] (fun n ↦ (n : ℝ) ^ β) := by
  refine hf.isBigO_right.trans_isLittleO ?_
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ β ≠ 0 :=
    (eventually_ge_atTop 1).mono fun n hn ↦ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) β).ne'
  rw [isLittleO_iff_tendsto' (hne.mono fun _ hn h0 ↦ absurd h0 hn)]
  have hneg : Tendsto (fun x : ℝ ↦ x ^ (α - β)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hαβ)
  exact (hneg.comp tendsto_natCast_atTop_atTop).congr' <|
    (eventually_ge_atTop 1).mono fun n hn ↦ Real.rpow_sub (Nat.cast_pos.mpr hn) α β

/-- Complete asymptotic expansion `f(n) ~ ∑_{ℓ ≥ 0} lam ℓ / n ^ ℓ` as `n → ∞`: for every `K : ℕ`,
`f(n) - ∑_{ℓ < K} lam ℓ / n ^ ℓ = O(1 / n ^ K)`. -/
def HasCompleteAsymptoticExpansion (f : ℕ → ℝ) (lam : ℕ → ℝ) : Prop :=
  ∀ K : ℕ,
    (fun n : ℕ ↦ f n - ∑ ℓ ∈ Finset.range K, lam ℓ / (n : ℝ) ^ ℓ) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ K)

/-- Unfolding characterization of `HasCompleteAsymptoticExpansion`. -/
theorem hasCompleteAsymptoticExpansion_def (f : ℕ → ℝ) (lam : ℕ → ℝ) :
    HasCompleteAsymptoticExpansion f lam ↔
      ∀ K : ℕ, (fun n : ℕ ↦ f n - ∑ ℓ ∈ Finset.range K, lam ℓ / (n : ℝ) ^ ℓ) =O[Filter.atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ K) := Iff.rfl

/-- Any sequence admitting a complete inverse-power asymptotic expansion is `O(1)`. -/
theorem HasCompleteAsymptoticExpansion.isBigO_one {f lam : ℕ → ℝ}
    (h : HasCompleteAsymptoticExpansion f lam) : f =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  simpa using h 0

/-- For `K ≥ 1`, the inverse power `1 / (n : ℝ) ^ K` tends to `0` as `n → ∞`. -/
theorem tendsto_one_div_natCast_pow_atTop_zero {K : ℕ} (hK : 1 ≤ K) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ K) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop (by omega : K ≠ 0)).comp tendsto_natCast_atTop_atTop)).congr
    fun _ ↦ by simp [one_div]

/-- A sequence with complete asymptotic expansion `lam` converges to `lam 0` as `n → ∞`. -/
theorem HasCompleteAsymptoticExpansion.tendsto_atTop {f lam : ℕ → ℝ}
    (h : HasCompleteAsymptoticExpansion f lam) : Tendsto f Filter.atTop (𝓝 (lam 0)) := by
  have h1 := h 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one] at h1
  simpa using (h1.trans_tendsto (tendsto_one_div_natCast_pow_atTop_zero (K := 1) le_rfl)).add_const
    (lam 0)

/-- For `f` with complete asymptotic expansion `lam`, `n * (f n - lam 0) → lam 1` as `n → ∞`. -/
theorem HasCompleteAsymptoticExpansion.tendsto_mul_sub_lam_zero {f lam : ℕ → ℝ}
    (h : HasCompleteAsymptoticExpansion f lam) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (f n - lam 0)) Filter.atTop (𝓝 (lam 1)) := by
  have hsum2 (n : ℕ) : (∑ ℓ ∈ Finset.range 2, lam ℓ / (n : ℝ) ^ ℓ) = lam 0 + lam 1 / (n : ℝ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, pow_zero, div_one, pow_one]
  have h2' : (fun n : ℕ ↦ f n - (lam 0 + lam 1 / (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    (h 2).congr' (Eventually.of_forall fun n ↦ by dsimp only; rw [hsum2 n]) EventuallyEq.rfl
  have hmul := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul h2'
  have hrhs : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / (n : ℝ) ^ 2)) atTop (𝓝 0) :=
    (tendsto_one_div_natCast_pow_atTop_zero (K := 1) le_rfl).congr' <|
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only; rw [pow_one]; field_simp [hn0]
  have hdiff0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (f n - lam 0) - lam 1) atTop (𝓝 0) :=
    (hmul.trans_tendsto hrhs).congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; field_simp [hn0]; ring
  simpa using hdiff0.add_const (lam 1)

/-- Eventual congruence preserves `HasCompleteAsymptoticExpansion`. -/
theorem HasCompleteAsymptoticExpansion.congr_eventually {f g lam : ℕ → ℝ}
    (hf : HasCompleteAsymptoticExpansion f lam) (hfg : f =ᶠ[Filter.atTop] g) :
    HasCompleteAsymptoticExpansion g lam := fun K ↦
  (hf K).congr' (hfg.mono fun _ hn ↦ by dsimp only; rw [hn]) EventuallyEq.rfl

/-- Constant sequence `fun _ ↦ c` has complete asymptotic expansion `lam 0 = c`, `lam ℓ = 0`. -/
theorem hasCompleteAsymptoticExpansion_const (c : ℝ) :
    HasCompleteAsymptoticExpansion (fun _ : ℕ ↦ c) (fun ℓ ↦ if ℓ = 0 then c else 0) := by
  intro K
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one]
    exact isBigO_const_const c one_ne_zero atTop
  | succ m =>
    have hsum (n : ℕ) :
        (∑ ℓ ∈ Finset.range (m + 1), (if ℓ = 0 then c else 0) / (n : ℝ) ^ ℓ) = c := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    exact (isBigO_zero (fun n : ℕ ↦ 1 / (n : ℝ) ^ (m + 1)) atTop).congr'
      (Eventually.of_forall fun n ↦ by dsimp only; rw [hsum n, sub_self]) EventuallyEq.rfl

private lemma inv_pow_isBigO_inv_pow_of_le {K m : ℕ} (hKm : K ≤ m) :
    (fun n : ℕ ↦ 1 / (n : ℝ) ^ m) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ K) := by
  refine IsBigO.of_bound 1 <| (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hposK : (0 : ℝ) < (n : ℝ) ^ K := by positivity
  have hposm : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  rw [one_mul, Real.norm_of_nonneg (one_div_nonneg.mpr hposm.le),
    Real.norm_of_nonneg (one_div_nonneg.mpr hposK.le)]
  exact one_div_le_one_div_of_le hposK (pow_le_pow_right₀ hn1 hKm)

/-- Pure inverse power `1 / n ^ m` has complete asymptotic expansion supported at index `m`. -/
theorem hasCompleteAsymptoticExpansion_inv_pow (m : ℕ) :
    HasCompleteAsymptoticExpansion (fun n : ℕ ↦ 1 / (n : ℝ) ^ m)
      (fun ℓ ↦ if ℓ = m then 1 else 0) := by
  intro K
  by_cases hmK : m < K
  · have hsum (n : ℕ) :
        (∑ ℓ ∈ Finset.range K, (if ℓ = m then (1 : ℝ) else 0) / (n : ℝ) ^ ℓ) =
          1 / (n : ℝ) ^ m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_range.mpr hmK) hnot
    exact (isBigO_zero (fun n : ℕ ↦ 1 / (n : ℝ) ^ K) atTop).congr'
      (Eventually.of_forall fun n ↦ by dsimp only; rw [hsum n, sub_self]) EventuallyEq.rfl
  · have hsum (n : ℕ) :
        (∑ ℓ ∈ Finset.range K, (if ℓ = m then (1 : ℝ) else 0) / (n : ℝ) ^ ℓ) = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        simp [show ℓ ≠ m by have := Finset.mem_range.mp hℓ; omega]
    exact (inv_pow_isBigO_inv_pow_of_le (le_of_not_gt hmK)).congr'
      (Eventually.of_forall fun n ↦ by dsimp only; rw [hsum n, sub_zero]) EventuallyEq.rfl

/-- Sum of two complete asymptotic expansions. -/
theorem HasCompleteAsymptoticExpansion.add {f g lam₁ lam₂ : ℕ → ℝ}
    (hf : HasCompleteAsymptoticExpansion f lam₁) (hg : HasCompleteAsymptoticExpansion g lam₂) :
    HasCompleteAsymptoticExpansion (fun n ↦ f n + g n) (fun ℓ ↦ lam₁ ℓ + lam₂ ℓ) := fun K ↦
  ((hf K).add (hg K)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; simp only [add_div, Finset.sum_add_distrib]; ring)
    EventuallyEq.rfl

/-- Difference of two complete asymptotic expansions. -/
theorem HasCompleteAsymptoticExpansion.sub {f g lam₁ lam₂ : ℕ → ℝ}
    (hf : HasCompleteAsymptoticExpansion f lam₁) (hg : HasCompleteAsymptoticExpansion g lam₂) :
    HasCompleteAsymptoticExpansion (fun n ↦ f n - g n) (fun ℓ ↦ lam₁ ℓ - lam₂ ℓ) := fun K ↦
  ((hf K).sub (hg K)).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; simp only [sub_div, Finset.sum_sub_distrib]; ring)
    EventuallyEq.rfl

/-- Scalar multiple of a complete asymptotic expansion. -/
theorem HasCompleteAsymptoticExpansion.const_mul {f lam : ℕ → ℝ} (c : ℝ)
    (hf : HasCompleteAsymptoticExpansion f lam) :
    HasCompleteAsymptoticExpansion (fun n ↦ c * f n) (fun ℓ ↦ c * lam ℓ) := fun K ↦
  ((hf K).const_mul_left c).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; simp only [mul_div_assoc, ← Finset.mul_sum]; ring)
    EventuallyEq.rfl

/-- Finite sum of complete asymptotic expansions. -/
theorem HasCompleteAsymptoticExpansion.finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {lam : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, HasCompleteAsymptoticExpansion (f i) (lam i)) :
    HasCompleteAsymptoticExpansion (fun n ↦ ∑ i ∈ s, f i n) (fun ℓ ↦ ∑ i ∈ s, lam i ℓ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCompleteAsymptoticExpansion_const 0
  | insert a s ha ih =>
    have hsum := (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))
    have hlhs : (fun n ↦ f a n + ∑ i ∈ s, f i n) = fun n ↦ ∑ i ∈ insert a s, f i n :=
      funext fun n ↦ (Finset.sum_insert ha (f := fun i ↦ f i n)).symm
    have hrhs : (fun ℓ ↦ lam a ℓ + ∑ i ∈ s, lam i ℓ) = fun ℓ ↦ ∑ i ∈ insert a s, lam i ℓ :=
      funext fun ℓ ↦ (Finset.sum_insert ha (f := fun i ↦ lam i ℓ)).symm
    rwa [hlhs, hrhs] at hsum

/-- Product of two complete asymptotic expansions, with Cauchy-product coefficients
`ℓ ↦ ∑ i ∈ Finset.range (ℓ + 1), lam₁ i * lam₂ (ℓ - i)`. -/
theorem HasCompleteAsymptoticExpansion.mul {f g lam₁ lam₂ : ℕ → ℝ}
    (hf : HasCompleteAsymptoticExpansion f lam₁) (hg : HasCompleteAsymptoticExpansion g lam₂) :
    HasCompleteAsymptoticExpansion (fun n ↦ f n * g n)
      (fun ℓ ↦ ∑ i ∈ Finset.range (ℓ + 1), lam₁ i * lam₂ (ℓ - i)) := by
  intro K
  let S₁ (n : ℕ) : ℝ := ∑ i ∈ Finset.range K, lam₁ i / (n : ℝ) ^ i
  let S₂ (n : ℕ) : ℝ := ∑ j ∈ Finset.range K, lam₂ j / (n : ℝ) ^ j
  let R₁ (n : ℕ) : ℝ := f n - S₁ n
  let R₂ (n : ℕ) : ℝ := g n - S₂ n
  have hS₁_bdd : S₁ =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have hinv : (fun n : ℕ ↦ 1 / (n : ℝ) ^ K) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
      simpa using inv_pow_isBigO_inv_pow_of_le (Nat.zero_le K)
    exact (hf.isBigO_one.sub ((hf K).trans hinv)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [R₁, S₁]; ring) EventuallyEq.rfl
  have hterm1 : (fun n ↦ R₁ n * g n) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ K) := by
    simpa only [mul_one] using (hf K).mul hg.isBigO_one
  have hterm2 : (fun n ↦ S₁ n * R₂ n) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ) ^ K) := by
    simpa only [one_mul] using hS₁_bdd.mul (hg K)
  let P : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range K
  let Phi : Finset (ℕ × ℕ) := P.filter fun p ↦ K ≤ p.1 + p.2
  have htail : (fun n : ℕ ↦ ∑ p ∈ Phi, (lam₁ p.1 * lam₂ p.2) / (n : ℝ) ^ (p.1 + p.2)) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ K) :=
    IsBigO.fun_sum fun p hp ↦ by
      have hterm := (inv_pow_isBigO_inv_pow_of_le (Finset.mem_filter.mp hp).2).const_mul_left
        (lam₁ p.1 * lam₂ p.2)
      exact hterm.congr' (Eventually.of_forall fun _ ↦ (div_eq_mul_one_div _ _).symm)
        EventuallyEq.rfl
  have hsplit (n : ℕ) : S₁ n * S₂ n -
      (∑ ℓ ∈ Finset.range K,
        (∑ i ∈ Finset.range (ℓ + 1), lam₁ i * lam₂ (ℓ - i)) / (n : ℝ) ^ ℓ) =
      ∑ p ∈ Phi, (lam₁ p.1 * lam₂ p.2) / (n : ℝ) ^ (p.1 + p.2) := by
    have hprod : S₁ n * S₂ n = ∑ p ∈ P, (lam₁ p.1 * lam₂ p.2) / (n : ℝ) ^ (p.1 + p.2) := by
      dsimp only [S₁, S₂, P]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_mul_div_comm, ← pow_add]
    have hpart : (∑ p ∈ P, (lam₁ p.1 * lam₂ p.2) / (n : ℝ) ^ (p.1 + p.2)) =
        (∑ p ∈ P.filter (fun p ↦ p.1 + p.2 < K),
          (lam₁ p.1 * lam₂ p.2) / (n : ℝ) ^ (p.1 + p.2)) +
        ∑ p ∈ Phi, (lam₁ p.1 * lam₂ p.2) / (n : ℝ) ^ (p.1 + p.2) := by
      dsimp only [Phi]
      rw [← Finset.sum_filter_add_sum_filter_not P (fun p : ℕ × ℕ ↦ p.1 + p.2 < K)]
      congr 2; ext p; simp only [Finset.mem_filter, not_lt]
    have hlow : (∑ p ∈ P.filter (fun p ↦ p.1 + p.2 < K),
          (lam₁ p.1 * lam₂ p.2) / (n : ℝ) ^ (p.1 + p.2)) =
        ∑ ℓ ∈ Finset.range K,
          (∑ i ∈ Finset.range (ℓ + 1), lam₁ i * lam₂ (ℓ - i)) / (n : ℝ) ^ ℓ := by
      have hbi : P.filter (fun p ↦ p.1 + p.2 < K) =
          (Finset.range K).biUnion (fun ℓ ↦ Finset.antidiagonal ℓ) := by
        ext ⟨i, j⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_biUnion, Finset.mem_antidiagonal]
        exact ⟨fun ⟨_, hij⟩ ↦ ⟨i + j, hij, rfl⟩,
          fun ⟨ℓ, hℓ, heq⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ (lam₁ i * lam₂ j) / (n : ℝ) ^ (i + j))]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      · intro ℓ₁ _ ℓ₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        exact fun p hp₁ hp₂ ↦ hne ((Finset.mem_antidiagonal.mp hp₁).symm.trans
          (Finset.mem_antidiagonal.mp hp₂))
    rw [hprod, hpart, hlow, add_sub_cancel_left]
  refine ((htail.add hterm2).add hterm1).congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [← hsplit n]; dsimp only [R₁, R₂]; ring

/-- Nonnegative integer power of a complete asymptotic expansion. -/
theorem HasCompleteAsymptoticExpansion.pow {f lam : ℕ → ℝ}
    (hf : HasCompleteAsymptoticExpansion f lam) (m : ℕ) :
    ∃ lam_m : ℕ → ℝ, HasCompleteAsymptoticExpansion (fun n ↦ f n ^ m) lam_m ∧
      lam_m 0 = lam 0 ^ m := by
  induction m with
  | zero =>
    exact ⟨fun ℓ ↦ if ℓ = 0 then 1 else 0, by simpa using hasCompleteAsymptoticExpansion_const 1,
      by simp⟩
  | succ m ih =>
    obtain ⟨lam_m, hm, h0⟩ := ih
    exact ⟨_, hm.mul hf, by simp [h0, pow_succ]⟩

/-- Geometric complete asymptotic expansion of `1 / (n - c)` with coefficients `lam 0 = 0` and
`lam (ℓ + 1) = c ^ ℓ`. -/
theorem hasCompleteAsymptoticExpansion_one_div_sub (c : ℝ) :
    HasCompleteAsymptoticExpansion (fun n : ℕ ↦ 1 / ((n : ℝ) - c))
      (fun ℓ ↦ match ℓ with | 0 => 0 | ℓ + 1 => c ^ ℓ) := by
  intro K
  let N₀ : ℕ := Nat.ceil (2 * |c| + 2)
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one]
    refine IsBigO.of_bound 1 <| (eventually_ge_atTop N₀).mono fun n hn ↦ ?_
    have hn_ge : 2 * |c| + 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hsub : 1 ≤ (n : ℝ) - c := by linarith [le_abs_self c, abs_nonneg c]
    rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one,
      abs_of_nonneg (one_div_nonneg.mpr (by linarith))]
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hsub
  | succ m =>
    refine IsBigO.of_bound (2 * |c| ^ m) <| (eventually_ge_atTop N₀).mono fun n hn ↦ ?_
    have hn_ge : 2 * |c| + 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [abs_nonneg c]
    have hsub_ge : (n : ℝ) / 2 ≤ (n : ℝ) - c := by linarith [le_abs_self c, abs_nonneg c]
    have hsub_pos : (0 : ℝ) < (n : ℝ) - c := by linarith
    have hgeom_id : 1 / ((n : ℝ) - c) -
        (∑ ℓ ∈ Finset.range (m + 1),
          (match ℓ with | 0 => (0 : ℝ) | ℓ + 1 => c ^ ℓ) / (n : ℝ) ^ ℓ) =
        c ^ m / (((n : ℝ) - c) * (n : ℝ) ^ m) := by
      rw [Finset.sum_range_succ', zero_div, add_zero]
      have hsum_eq : (∑ j ∈ Finset.range m, c ^ j / (n : ℝ) ^ (j + 1)) =
          (1 / (n : ℝ)) * ∑ j ∈ Finset.range m, (c / (n : ℝ)) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ', div_pow]; field_simp [hn_pos.ne']
      rw [hsum_eq]
      have hmul : ((n : ℝ) - c) * ((1 / (n : ℝ)) * ∑ j ∈ Finset.range m, (c / (n : ℝ)) ^ j) =
          1 - (c / (n : ℝ)) ^ m := by
        have hfactor : ((n : ℝ) - c) * (1 / (n : ℝ)) = 1 - c / (n : ℝ) := by field_simp [hn_pos.ne']
        rw [← mul_assoc, hfactor, mul_comm, geom_sum_mul_neg]
      rw [sub_eq_iff_eq_add, div_eq_iff hsub_pos.ne']
      calc (1 : ℝ)
        _ = (c / (n : ℝ)) ^ m + ((n : ℝ) - c) *
              ((1 / (n : ℝ)) * ∑ j ∈ Finset.range m, (c / (n : ℝ)) ^ j) := by linarith
        _ = (c ^ m / (((n : ℝ) - c) * (n : ℝ) ^ m) +
              (1 / (n : ℝ)) * ∑ j ∈ Finset.range m, (c / (n : ℝ)) ^ j) * ((n : ℝ) - c) := by
            rw [div_pow]; field_simp [hn_pos.ne', hsub_pos.ne']
    rw [hgeom_id, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow, abs_mul,
      abs_of_pos hsub_pos, abs_pow, abs_of_pos hn_pos, abs_div, abs_one, abs_pow, abs_of_pos hn_pos]
    have hden_le : (n : ℝ) ^ (m + 1) / 2 ≤ ((n : ℝ) - c) * (n : ℝ) ^ m := by
      calc (n : ℝ) ^ (m + 1) / 2 = ((n : ℝ) / 2) * (n : ℝ) ^ m := by rw [pow_succ']; ring
        _ ≤ ((n : ℝ) - c) * (n : ℝ) ^ m := mul_le_mul_of_nonneg_right hsub_ge (by positivity)
    calc |c| ^ m / (((n : ℝ) - c) * (n : ℝ) ^ m)
      _ ≤ |c| ^ m / ((n : ℝ) ^ (m + 1) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ = 2 * |c| ^ m * (1 / (n : ℝ) ^ (m + 1)) := by field_simp [hn_pos.ne']

/-- Every rational linear factor `(n - a) / (n - b)` admits a complete asymptotic expansion with
leading coefficient `lam 0 = 1`. -/
theorem exists_hasCompleteAsymptoticExpansion_div_sub (a b : ℝ) :
    ∃ lam : ℕ → ℝ,
      HasCompleteAsymptoticExpansion (fun n : ℕ ↦ ((n : ℝ) - a) / ((n : ℝ) - b)) lam ∧
        lam 0 = 1 := by
  have hexp := (hasCompleteAsymptoticExpansion_const 1).add
    ((hasCompleteAsymptoticExpansion_one_div_sub b).const_mul (b - a))
  refine ⟨_, hexp.congr_eventually ?_, by simp⟩
  filter_upwards [eventually_ge_atTop (Nat.ceil (|b| + 1))] with n hn
  have hn_gt : |b| + 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hne : (n : ℝ) - b ≠ 0 := by linarith [le_abs_self b]
  change (1 : ℝ) + (b - a) * (1 / ((n : ℝ) - b)) = ((n : ℝ) - a) / ((n : ℝ) - b)
  rw [mul_one_div, one_add_div hne]
  congr 1; ring

/-! ### 2. Closed-Form Solution and Asymptotic Transfer for First-Order Recurrences -/

private lemma choose_mul_one_sub_div {κ n : ℕ} (hn : κ + 1 ≤ n) :
    (n.choose κ : ℝ) * (1 - (κ : ℝ) / (n : ℝ)) = ((n - 1).choose κ : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : κ ≤ m + 1 := by omega
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  have hidR : (m.choose κ : ℝ) * ((m + 1 : ℕ) : ℝ) =
      ((m + 1).choose κ : ℝ) * (((m + 1 : ℕ) : ℝ) - (κ : ℝ)) := by
    rw [← Nat.cast_sub hm]; exact_mod_cast Nat.choose_mul_succ_eq m κ
  rw [one_sub_div hm1_ne, mul_div_assoc', div_eq_iff hm1_ne]
  exact hidR.symm

/-- Exact closed-form solution of the quadratic-ratio recurrence
`φ (n + 1) = (1 - κ / n) ^ 2 * φ n + ψ n` for `n ≥ κ + 1`. -/
theorem recurrence_solution_eq {κ : ℕ} {φ ψ : ℕ → ℝ}
    (hrec : ∀ n : ℕ, κ + 1 ≤ n → φ (n + 1) = (1 - (κ : ℝ) / (n : ℝ)) ^ 2 * φ n + ψ n)
    {n : ℕ} (hn : κ + 1 ≤ n) :
    φ n = (((n - 1).choose κ : ℝ) ^ 2)⁻¹ *
      (φ (κ + 1) + ∑ ℓ ∈ Finset.Ico (κ + 1) n, (ℓ.choose κ : ℝ) ^ 2 * ψ ℓ) := by
  let w (m : ℕ) : ℝ := ((m - 1).choose κ : ℝ) ^ 2 * φ m
  have hw_step (ℓ : ℕ) (hℓ : κ + 1 ≤ ℓ) : w (ℓ + 1) - w ℓ = (ℓ.choose κ : ℝ) ^ 2 * ψ ℓ := by
    dsimp only [w]
    rw [Nat.add_sub_cancel, hrec ℓ hℓ, mul_add, ← mul_assoc, ← mul_pow, choose_mul_one_sub_div hℓ]
    ring
  have htel : ∑ ℓ ∈ Finset.Ico (κ + 1) n, (w (ℓ + 1) - w ℓ) = w n - w (κ + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simpa only [Nat.add_sub_of_le hn, Nat.add_zero, Nat.add_assoc] using
      Finset.sum_range_sub (fun i ↦ w (κ + 1 + i)) (n - (κ + 1))
  have hsum : ∑ ℓ ∈ Finset.Ico (κ + 1) n, (ℓ.choose κ : ℝ) ^ 2 * ψ ℓ = w n - w (κ + 1) := by
    rw [← htel]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ (hw_step ℓ (Finset.mem_Ico.mp hℓ).1).symm
  have hw_init : w (κ + 1) = φ (κ + 1) := by simp [w]
  have hwn : w n = φ (κ + 1) + ∑ ℓ ∈ Finset.Ico (κ + 1) n, (ℓ.choose κ : ℝ) ^ 2 * ψ ℓ := by
    linarith
  have hch_pos : 0 < (n - 1).choose κ := Nat.choose_pos (by omega)
  have hch_ne : (((n - 1).choose κ : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
  rw [← hwn]
  dsimp only [w]
  exact (inv_mul_cancel_left₀ hch_ne (φ n)).symm

private lemma tendsto_choose_div_pow (κ : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose κ : ℝ) / (n : ℝ) ^ κ) atTop (𝓝 (1 / (κ.factorial : ℝ))) := by
  induction κ with
  | zero => exact tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ by simp)
  | succ j ih =>
    have hj_zero : Tendsto (fun n : ℕ ↦ (j : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h0 := (tendsto_one_div_natCast_pow_atTop_zero (K := 1) le_rfl).const_mul (j : ℝ)
      rw [mul_zero] at h0
      exact h0.congr fun _ ↦ by simp [div_eq_mul_inv]
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (j : ℝ) / (n : ℝ)) / ((j + 1 : ℕ) : ℝ)) atTop
        (𝓝 (1 / ((j + 1 : ℕ) : ℝ))) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hj_zero).div_const ((j + 1 : ℕ) : ℝ)
    have hmul := ih.mul h1
    rw [show (1 / (j.factorial : ℝ)) * (1 / ((j + 1 : ℕ) : ℝ)) = 1 / ((j + 1).factorial : ℝ) by
      rw [Nat.factorial_succ, Nat.cast_mul]; field_simp] at hmul
    refine hmul.congr' <| (eventually_ge_atTop (j + 1)).mono fun n hn ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hch : (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (n.choose j : ℝ) * ((n : ℝ) - (j : ℝ)) := by
      rw [← Nat.cast_sub (by omega : j ≤ n)]; exact_mod_cast Nat.choose_succ_right_eq n j
    dsimp only; rw [pow_succ]; field_simp [hn_ne, hj_ne]; linarith

private lemma tendsto_div_of_tendsto_sub_div_sub {w b : ℕ → ℝ} {L : ℝ}
    (hb_mono : ∀ᶠ n in atTop, b n < b (n + 1)) (hb_top : Tendsto b atTop atTop)
    (hlim : Tendsto (fun n ↦ (w (n + 1) - w n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n ↦ w n / b n) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| hb_mono.and <|
    (hb_top.eventually (eventually_gt_atTop 0)).and <|
      (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)
  have hstep (k : ℕ) (hk : N ≤ k) :
      |(w (k + 1) - w k) - L * (b (k + 1) - b k)| ≤ (ε / 2) * (b (k + 1) - b k) := by
    obtain ⟨hbk_lt, _, hdist⟩ := hN k hk
    have hpos : 0 < b (k + 1) - b k := sub_pos.mpr hbk_lt
    rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos,
      mul_comm _ L] at hdist
    exact hdist.le
  have hsum_bound (n : ℕ) (hn : N ≤ n) : |(w n - w N) - L * (b n - b N)| ≤ (ε / 2) * b n := by
    have htel (f : ℕ → ℝ) : ∑ k ∈ Finset.Ico N n, (f (k + 1) - f k) = f n - f N := by
      rw [Finset.sum_Ico_eq_sum_range]
      simpa only [Nat.add_sub_of_le hn, Nat.add_zero, Nat.add_assoc] using
        Finset.sum_range_sub (fun i ↦ f (N + i)) (n - N)
    have hbN_pos : 0 < b N := (hN N le_rfl).2.1
    calc |(w n - w N) - L * (b n - b N)|
      _ = |∑ k ∈ Finset.Ico N n, ((w (k + 1) - w k) - L * (b (k + 1) - b k))| := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htel w, htel b]
      _ ≤ ∑ k ∈ Finset.Ico N n, |(w (k + 1) - w k) - L * (b (k + 1) - b k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico N n, (ε / 2) * (b (k + 1) - b k) :=
          Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Ico.mp hk).1
      _ = (ε / 2) * (b n - b N) := by rw [← Finset.mul_sum, htel b]
      _ ≤ (ε / 2) * b n := by nlinarith [half_pos hε]
  let C : ℝ := |w N - L * b N|
  filter_upwards [eventually_ge_atTop N,
    (Metric.tendsto_nhds.mp (tendsto_const_nhds (x := C).div_atTop hb_top))
      (ε / 2) (half_pos hε)] with n hn hCn
  have hbn_pos : 0 < b n := (hN n hn).2.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hbn_pos.le)] at hCn
  rw [Real.dist_eq, div_sub' hbn_pos.ne', abs_div, abs_of_pos hbn_pos, div_lt_iff₀ hbn_pos,
    mul_comm _ L]
  have htri : |w n - L * b n| ≤ (ε / 2) * b n + C := by
    rw [show w n - L * b n = ((w n - w N) - L * (b n - b N)) + (w N - L * b N) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hsum_bound n hn) le_rfl)
  linarith [(div_lt_iff₀ hbn_pos).mp hCn]

private lemma tendsto_rpow_succ_sub_div (γ : ℝ) :
    Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ γ - (n : ℝ) ^ γ) / (n : ℝ) ^ (γ - 1))
      atTop (𝓝 γ) := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ γ) γ 0 := by
    have hcomp := (Real.hasDerivAt_rpow_const (x := 1 + (0 : ℝ)) (p := γ)
      (Or.inl (by norm_num))).comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1)
    simpa [Function.comp_def] using hcomp
  have hinv_nhds : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_ge_atTop 1).mono fun _ hn ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))⟩
  refine ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hinv_nhds).congr' <|
    (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp only [Function.comp_def]
  rw [zero_add, add_zero, Real.one_rpow, smul_eq_mul, inv_inv]
  have hratio : 1 + ((n : ℝ))⁻¹ = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    push_cast; rw [add_div, div_self hn_pos.ne', one_div]
  have hn_pow : (n : ℝ) ^ (γ - 1) * (n : ℝ) = (n : ℝ) ^ γ := by
    rw [← Real.rpow_add_one hn_pos.ne', sub_add_cancel]
  rw [hratio, Real.div_rpow (by positivity) hn_pos.le,
    div_sub_one (Real.rpow_pos_of_pos hn_pos γ).ne', mul_comm (n : ℝ), div_mul_eq_mul_div₀]
  have h1 : (n : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hn_pos γ).ne'
  have h2 : (n : ℝ) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos (γ - 1)).ne'
  rw [div_eq_div_iff h1 h2]
  calc (((n + 1 : ℕ) : ℝ) ^ γ - (n : ℝ) ^ γ) * (n : ℝ) * (n : ℝ) ^ (γ - 1)
    _ = (((n + 1 : ℕ) : ℝ) ^ γ - (n : ℝ) ^ γ) * ((n : ℝ) ^ (γ - 1) * (n : ℝ)) := by ring
    _ = (((n + 1 : ℕ) : ℝ) ^ γ - (n : ℝ) ^ γ) * (n : ℝ) ^ γ := by rw [hn_pow]

/-- **Asymptotic transfer for quadratic-ratio first-order recurrences**: if
`φ (n + 1) = (1 - κ / n) ^ 2 * φ n + ψ n` for all `n ≥ κ + 1` and `ψ(n) ~ c n ^ α` with
`α > -2κ - 1`, then `φ(n) ~ (c / (2κ + α + 1)) n ^ (α + 1)`. -/
theorem asymptoticSim_of_recurrence {κ : ℕ} {α c : ℝ} (hα : -(2 * (κ : ℝ)) - 1 < α)
    {φ ψ : ℕ → ℝ}
    (hrec : ∀ n : ℕ, κ + 1 ≤ n → φ (n + 1) = (1 - (κ : ℝ) / (n : ℝ)) ^ 2 * φ n + ψ n)
    (hψ : AsymptoticSim ψ c (fun n ↦ (n : ℝ) ^ α)) :
    AsymptoticSim φ (c / (2 * (κ : ℝ) + α + 1)) (fun n ↦ (n : ℝ) ^ (α + 1)) := by
  let γ : ℝ := 2 * (κ : ℝ) + α + 1
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let w (n : ℕ) : ℝ := ((n - 1).choose κ : ℝ) ^ 2 * φ n
  let b (n : ℕ) : ℝ := (n : ℝ) ^ γ
  have hw_step (n : ℕ) (hn : κ + 1 ≤ n) : w (n + 1) - w n = (n.choose κ : ℝ) ^ 2 * ψ n := by
    dsimp only [w]
    rw [Nat.add_sub_cancel, hrec n hn, mul_add, ← mul_assoc, ← mul_pow, choose_mul_one_sub_div hn]
    ring
  have hb_mono : ∀ᶠ n : ℕ in atTop, b n < b (n + 1) :=
    (eventually_ge_atTop 1).mono fun n _ ↦
      Real.rpow_lt_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.lt_succ_self n) hγ
  have hb_top : Tendsto b atTop atTop := (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hψ_div : Tendsto (fun n : ℕ ↦ ψ n / (n : ℝ) ^ α) atTop (𝓝 c) :=
    (asymptoticSim_iff_tendsto_div <| (eventually_ge_atTop 1).mono fun n hn ↦
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne').mp hψ
  have hch_sq : Tendsto (fun n : ℕ ↦ (n.choose κ : ℝ) ^ 2 / (n : ℝ) ^ (2 * κ)) atTop
      (𝓝 (1 / (κ.factorial : ℝ) ^ 2)) :=
    (((tendsto_choose_div_pow κ).pow 2).congr fun _ ↦ by
      simp [div_pow, ← pow_mul, mul_comm 2 κ]).trans_eq (by congr 1; ring)
  have hw_num : Tendsto (fun n : ℕ ↦ (w (n + 1) - w n) / (n : ℝ) ^ (γ - 1)) atTop
      (𝓝 ((1 / (κ.factorial : ℝ) ^ 2) * c)) :=
    (hch_sq.mul hψ_div).congr' <| (eventually_ge_atTop (κ + 1)).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only
      rw [hw_step n hn, div_mul_div_comm, ← Real.rpow_natCast (n : ℝ) (2 * κ),
        ← Real.rpow_add hn_pos]
      congr 2; dsimp [γ]; push_cast; ring
  have hratio : Tendsto (fun n : ℕ ↦ (w (n + 1) - w n) / (b (n + 1) - b n)) atTop
      (𝓝 (((1 / (κ.factorial : ℝ) ^ 2) * c) / γ)) :=
    (hw_num.div (tendsto_rpow_succ_sub_div γ) hγ.ne').congr' <|
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        dsimp only [b]
        exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
          (w (n + 1) - w n) (((n + 1 : ℕ) : ℝ) ^ γ - (n : ℝ) ^ γ)
  have hw_b := tendsto_div_of_tendsto_sub_div_sub hb_mono hb_top hratio
  have hch_shift : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 * κ) / ((n - 1).choose κ : ℝ) ^ 2) atTop
      (𝓝 ((κ.factorial : ℝ) ^ 2)) := by
    have hshift1 := hch_sq.comp (tendsto_sub_atTop_nat 1)
    have hbase : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_natCast_pow_atTop_zero (K := 1) le_rfl)
    have hratio1 : Tendsto (fun n : ℕ ↦ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (2 * κ)) atTop (𝓝 1) := by
      have hpow := hbase.pow (2 * κ); rw [one_pow] at hpow
      refine hpow.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ ?_
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; congr 1; rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn_ne]
    have hprod := hshift1.mul hratio1; rw [mul_one] at hprod
    have hcomb : Tendsto (fun n : ℕ ↦ ((n - 1).choose κ : ℝ) ^ 2 / (n : ℝ) ^ (2 * κ)) atTop
        (𝓝 (1 / (κ.factorial : ℝ) ^ 2)) :=
      hprod.congr' <| (eventually_ge_atTop 2).mono fun n hn ↦ by
        have hnm1 : ((n - 1 : ℕ) : ℝ) ^ (2 * κ) ≠ 0 := by
          have : 1 ≤ n - 1 := by omega
          positivity
        dsimp only [Function.comp_def]; rw [div_pow]; field_simp [hnm1]
    have hinv := hcomb.inv₀ (by positivity : (1 / (κ.factorial : ℝ) ^ 2) ≠ 0)
    rw [one_div, inv_inv] at hinv
    exact hinv.congr fun _ ↦ by simp [inv_div]
  have hφ_div : Tendsto (fun n : ℕ ↦ φ n / (n : ℝ) ^ (α + 1)) atTop (𝓝 (c / γ)) := by
    have hmul := hw_b.mul hch_shift
    have hfac_ne : ((κ.factorial : ℝ) ^ 2) ≠ 0 := by positivity
    rw [show (((1 / (κ.factorial : ℝ) ^ 2) * c) / γ) * (κ.factorial : ℝ) ^ 2 = c / γ by
      field_simp [hfac_ne, hγ.ne']] at hmul
    refine hmul.congr' <| (eventually_ge_atTop (κ + 1)).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch_pos : 0 < (n - 1).choose κ := Nat.choose_pos (by omega)
    have hch_ne : (((n - 1).choose κ : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
    have hb_eq : b n = (n : ℝ) ^ (2 * κ) * (n : ℝ) ^ (α + 1) := by
      dsimp only [b, γ]; rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
    dsimp only [w]; rw [hb_eq]
    field_simp [hch_ne, (by positivity : (n : ℝ) ^ (2 * κ) ≠ 0),
      (Real.rpow_pos_of_pos hn_pos (α + 1)).ne']
  exact (asymptoticSim_iff_tendsto_div <| (eventually_ge_atTop 1).mono fun n hn ↦
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne').mpr hφ_div

end Papers.arxiv_2204_07676
