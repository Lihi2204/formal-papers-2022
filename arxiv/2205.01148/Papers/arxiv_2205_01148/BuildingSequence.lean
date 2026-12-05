module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Random multi-hooking networks", arXiv:2205.01148 (v1),
   https://arxiv.org/abs/2205.01148v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Building Sequences and Network Order Asymptotics

This module formalizes Sections 2.1, 3.1, 3.2, and 4.2 (order and regularity infrastructure) of
Bhutani, Kalpathy, and Mahmoud, *Random multi-hooking networks* (`arXiv:2205.01148v1`):

* the network order sequence `hookingOrder` satisfying the recurrence
  $\tau_{n+1} = \tau_n + k_n (\tau_0 - 1)$ and closed forms
  $\tau_n = (\tau_0 - 1) \sum_{i=0}^{n-1} k_i + \tau_0$ and
  $\tau_n = (\tau_0 - 1) \sum_{i=1}^n k_{i-1} + \tau_0$,
  together with positivity, strict monotonicity, linear growth, and reciprocal vanishing;
* the regularity predicate `IsBuildingSequence` encoding conditions `(R1)`--`(R3)`,
  parameter uniqueness, sharp positivity bounds on the asymptotic denominators
  $(\tau_0 - 1) + a b \ge 1$ and $(1 - a)(\tau_0 - 1) + a b \ge 1 / 2$, and the unconditional
  limits of $k_n / \tau_{n+1}$, $\tau_n / \tau_{n+1}$, and $k_n / \tau_n$ across $a \in [0, 1]$
  as well as the $\gamma = (\tau_0 - 1) / a + b$ specialization when $a > 0$;
* canonical building sequence families: bounded constant sequences $k_n = k$ ($1 \le k \le \tau_0$),
  the linear sequence $k_n = n + 1$, and the exponential take-all sequence `takeAllSeq`
  ($k_n = \tau_0^{n+1}$).

## Main declarations

* `hookingOrder`, `hookingOrder_eq_sum`, `hookingOrder_eq_sum_Icc`: network order recurrence and
  closed-form partial-sum representations.
* `IsBuildingSequence`: regularity conditions `(R1)`--`(R3)` for a building sequence.
* `IsBuildingSequence.one_le_denom_succ`, `IsBuildingSequence.one_half_le_denom`:
  strict positivity bounds on both asymptotic denominators.
* `IsBuildingSequence.tendsto_seq_div_hookingOrder_succ`,
  `IsBuildingSequence.tendsto_hookingOrder_div_succ`,
  `IsBuildingSequence.tendsto_seq_div_hookingOrder`,
  `IsBuildingSequence.tendsto_hookingOrder_succ_div_seq_of_pos`:
  asymptotic ratio limits for `hookingOrder` and `k`.
* `isBuildingSequence_const`, `isBuildingSequence_const_iff`, `isBuildingSequence_linear`,
  `takeAllSeq`, `isBuildingSequence_takeAllSeq`: canonical building sequence families.

## Source correspondence

* Section 2.1 (Regularity conditions `(R1)`--`(R3)` and examples): `IsBuildingSequence`,
  `isBuildingSequence_const`, `isBuildingSequence_const_iff`, `isBuildingSequence_one`,
  `isBuildingSequence_linear`, `takeAllSeq`, `isBuildingSequence_takeAllSeq`.
* Section 3.1:
  `hookingOrder`, `hookingOrder_succ`, `hookingOrder_eq_sum`, `hookingOrder_eq_sum_Icc`.
* Section 3.2:
  `IsBuildingSequence.tendsto_seq_div_hookingOrder_succ`,
  `IsBuildingSequence.tendsto_hookingOrder_div_succ`,
  `IsBuildingSequence.tendsto_seq_div_hookingOrder`,
  `IsBuildingSequence.tendsto_hookingOrder_succ_div_seq_of_pos`,
  `IsBuildingSequence.tendsto_hookingOrder_div_pred_seq_of_pos`,
  `IsBuildingSequence.one_sub_seed_sub_one_div_gamma`.
* Section 4.2 (Overall average degree limit): `tendsto_avg_degree_limit`,
  `IsBuildingSequence.tendsto_avg_degree_factor`.

## Formalization Notes

* Section 2.1 (line 147): for a constant sequence $k_n = k \ge 1$, condition `(R1)` at $n = 0$
  requires $k_0 \le \tau_0$, i.e., $k \le \tau_0$ (`isBuildingSequence_const_iff` and
  `not_isBuildingSequence_const_of_lt`).
* Section 3.2 (lines 392--399): the intermediate quantity $\gamma = (\tau_0 - 1) / a + b$ requires
  $a > 0$, whereas clearing $a$ yields unconditional limits for $k_n / \tau_{n+1}$,
  $\tau_n / \tau_{n+1}$, and $k_n / \tau_n$ valid for all $a \in [0, 1]$.
-/

public section

open Filter Finset Asymptotics
open scoped Topology

namespace Papers.arxiv_2205_01148

/-! ### Network order sequence -/

/-- The order (vertex count) of a multi-hooking network at step `n`, starting from a seed of order
`τ₀` and attaching `k m` copies of the seed (each contributing `τ₀ - 1` new vertices after hook
fusion) at step `m + 1`. -/
def hookingOrder (τ₀ : ℕ) (k : ℕ → ℕ) : ℕ → ℕ
  | 0 => τ₀
  | n + 1 => hookingOrder τ₀ k n + k n * (τ₀ - 1)

/-- At step `0`, the network order equals the seed order `τ₀`. -/
@[simp, grind =]
theorem hookingOrder_zero (τ₀ : ℕ) (k : ℕ → ℕ) : hookingOrder τ₀ k 0 = τ₀ := by
  rfl

/-- Stepwise order recurrence `τ_{n + 1} = τ_n + k n * (τ₀ - 1)`. -/
@[simp, grind =]
theorem hookingOrder_succ (τ₀ : ℕ) (k : ℕ → ℕ) (n : ℕ) :
    hookingOrder τ₀ k (n + 1) = hookingOrder τ₀ k n + k n * (τ₀ - 1) := by
  rfl

/-- Closed-form expression for `hookingOrder` in terms of the `0`-indexed prefix sum of `k`. -/
theorem hookingOrder_eq_sum (τ₀ : ℕ) (k : ℕ → ℕ) (n : ℕ) :
    hookingOrder τ₀ k n = (τ₀ - 1) * (∑ i ∈ Finset.range n, k i) + τ₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hookingOrder_succ, ih, Finset.sum_range_succ]
    ring

/-- Unfolded partial-sum representation of `hookingOrder` matching the seed-first ordering. -/
theorem hookingOrder_def (τ₀ : ℕ) (k : ℕ → ℕ) (n : ℕ) :
    hookingOrder τ₀ k n = τ₀ + (τ₀ - 1) * ∑ i ∈ Finset.range n, k i := by
  rw [hookingOrder_eq_sum, add_comm]

/-- Re-indexing lemma converting a `1`-based shifted sum `∑ i ∈ Icc 1 n, f (i - 1)` to a `0`-based
prefix sum `∑ i ∈ range n, f i`. -/
theorem sum_Icc_pred_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f (i - 1) = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Finset.sum_range_succ,
      Nat.add_sub_cancel]

/-- Closed-form expression for `hookingOrder` using a `1`-based shifted sum over `Finset.Icc 1 n`.
-/
theorem hookingOrder_eq_sum_Icc (τ₀ : ℕ) (k : ℕ → ℕ) (n : ℕ) :
    hookingOrder τ₀ k n = (τ₀ - 1) * (∑ i ∈ Finset.Icc 1 n, k (i - 1)) + τ₀ := by
  rw [sum_Icc_pred_eq_sum_range, hookingOrder_eq_sum]

/-- Real-cast step recurrence for `hookingOrder` when `1 ≤ τ₀`. -/
theorem hookingOrder_cast_succ {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (k : ℕ → ℕ) (n : ℕ) :
    (hookingOrder τ₀ k (n + 1) : ℝ) =
      (hookingOrder τ₀ k n : ℝ) + (k n : ℝ) * ((τ₀ : ℝ) - 1) := by
  rw [hookingOrder_succ]
  push_cast [Nat.cast_sub hτ₀]
  ring

/-- Real-cast closed form for `hookingOrder` when `1 ≤ τ₀`. -/
theorem hookingOrder_cast_eq_sum {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (k : ℕ → ℕ) (n : ℕ) :
    (hookingOrder τ₀ k n : ℝ) = ((τ₀ : ℝ) - 1) * (∑ i ∈ Finset.range n, (k i : ℝ)) + (τ₀ : ℝ) := by
  rw [hookingOrder_eq_sum]
  push_cast [Nat.cast_sub hτ₀]
  ring

/-- The network order at step `n` is at least the seed order `τ₀`. -/
theorem seed_le_hookingOrder (τ₀ : ℕ) (k : ℕ → ℕ) (n : ℕ) :
    τ₀ ≤ hookingOrder τ₀ k n := by
  rw [hookingOrder_eq_sum]
  exact Nat.le_add_left τ₀ _

/-- The network order sequence `hookingOrder τ₀ k` is monotone in the step index. -/
theorem monotone_hookingOrder (τ₀ : ℕ) (k : ℕ → ℕ) :
    Monotone (hookingOrder τ₀ k) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

/-- Positivity of `hookingOrder` whenever the seed has at least one vertex. -/
theorem hookingOrder_pos {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (k : ℕ → ℕ) (n : ℕ) :
    0 < hookingOrder τ₀ k n :=
  lt_of_lt_of_le hτ₀ (seed_le_hookingOrder τ₀ k n)

/-- Real positivity of `hookingOrder` whenever `1 ≤ τ₀`. -/
theorem hookingOrder_cast_pos {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (k : ℕ → ℕ) (n : ℕ) :
    0 < (hookingOrder τ₀ k n : ℝ) :=
  Nat.cast_pos.mpr (hookingOrder_pos hτ₀ k n)

/-- Non-vanishing of `(hookingOrder τ₀ k n : ℝ)` whenever `1 ≤ τ₀`. -/
theorem hookingOrder_cast_ne_zero {τ₀ : ℕ} (hτ₀ : 1 ≤ τ₀) (k : ℕ → ℕ) (n : ℕ) :
    (hookingOrder τ₀ k n : ℝ) ≠ 0 :=
  (hookingOrder_cast_pos hτ₀ k n).ne'

/-- Strict monotonicity of `hookingOrder` when `2 ≤ τ₀` and `1 ≤ k n` for all `n`. -/
theorem strictMono_hookingOrder {τ₀ : ℕ} {k : ℕ → ℕ} (hτ₀ : 2 ≤ τ₀) (hk : ∀ n, 1 ≤ k n) :
    StrictMono (hookingOrder τ₀ k) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [hookingOrder_succ]
  have hpos : 0 < k n * (τ₀ - 1) := Nat.mul_pos (hk n) (by omega)
  omega

/-- Linear growth lower bound `n + τ₀ ≤ hookingOrder τ₀ k n` when `2 ≤ τ₀` and `∀ n, 1 ≤ k n`. -/
theorem add_seed_le_hookingOrder {τ₀ : ℕ} {k : ℕ → ℕ} (hτ₀ : 2 ≤ τ₀) (hk : ∀ n, 1 ≤ k n) (n : ℕ) :
    n + τ₀ ≤ hookingOrder τ₀ k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hookingOrder_succ]
    have hmul : 1 ≤ k n * (τ₀ - 1) := Nat.mul_pos (hk n) (by omega)
    omega

/-- Divergence of `hookingOrder τ₀ k` to `atTop` in `ℕ` when `2 ≤ τ₀` and `∀ n, 1 ≤ k n`. -/
theorem tendsto_nat_hookingOrder_atTop {τ₀ : ℕ} {k : ℕ → ℕ} (hτ₀ : 2 ≤ τ₀) (hk : ∀ n, 1 ≤ k n) :
    Tendsto (hookingOrder τ₀ k) atTop atTop :=
  (strictMono_hookingOrder hτ₀ hk).tendsto_atTop

/-- Divergence of `(hookingOrder τ₀ k n : ℝ)` to `atTop` when `2 ≤ τ₀` and `∀ n, 1 ≤ k n`. -/
theorem tendsto_hookingOrder_atTop {τ₀ : ℕ} {k : ℕ → ℕ} (hτ₀ : 2 ≤ τ₀) (hk : ∀ n, 1 ≤ k n) :
    Tendsto (fun n ↦ (hookingOrder τ₀ k n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_hookingOrder_atTop hτ₀ hk)

/-- The reciprocal `1 / (hookingOrder τ₀ k n : ℝ)` converges to `0` when `2 ≤ τ₀` and
`∀ n, 1 ≤ k n`. -/
theorem tendsto_one_div_hookingOrder {τ₀ : ℕ} {k : ℕ → ℕ} (hτ₀ : 2 ≤ τ₀) (hk : ∀ n, 1 ≤ k n) :
    Tendsto (fun n ↦ (1 : ℝ) / (hookingOrder τ₀ k n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_hookingOrder_atTop hτ₀ hk)

/-- Exact algebraic identity expressing `1 + ∑_{i < n} k_i` in terms of `hookingOrder`. -/
theorem one_add_sum_eq_hookingOrder_sub_one_div {τ₀ : ℕ} (hτ₀ : 2 ≤ τ₀) (k : ℕ → ℕ) (n : ℕ) :
    1 + ∑ i ∈ Finset.range n, (k i : ℝ) =
      ((hookingOrder τ₀ k n : ℝ) - 1) / ((τ₀ : ℝ) - 1) := by
  have hsub : ((τ₀ : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (τ₀ : ℝ) := by exact_mod_cast hτ₀
    linarith
  rw [hookingOrder_cast_eq_sum (by omega)]
  field_simp
  ring

/-- Limit of `(2 * η / τ_n) * (1 + ∑_{i < n} k_i)` as `n → ∞`, governing the asymptotic overall
average degree of a multi-hooking network with `η` seed edges. -/
theorem tendsto_avg_degree_limit {τ₀ : ℕ} {k : ℕ → ℕ} (hτ₀ : 2 ≤ τ₀) (hk : ∀ n, 1 ≤ k n) (η : ℕ) :
    Tendsto
      (fun n ↦ (2 * (η : ℝ) / (hookingOrder τ₀ k n : ℝ)) * (1 + ∑ i ∈ Finset.range n, (k i : ℝ)))
      atTop (𝓝 (2 * (η : ℝ) / ((τ₀ : ℝ) - 1))) := by
  have hτ1 : ((τ₀ : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (τ₀ : ℝ) := by exact_mod_cast hτ₀
    linarith
  have heq :
      (fun n ↦ (2 * (η : ℝ) / (hookingOrder τ₀ k n : ℝ)) * (1 + ∑ i ∈ Finset.range n, (k i : ℝ))) =
        fun n ↦ (2 * (η : ℝ) / ((τ₀ : ℝ) - 1)) * (1 - (1 : ℝ) / (hookingOrder τ₀ k n : ℝ)) := by
    ext n
    have hpos : (hookingOrder τ₀ k n : ℝ) ≠ 0 := hookingOrder_cast_ne_zero (by omega) k n
    rw [one_add_sum_eq_hookingOrder_sub_one_div hτ₀]
    field_simp
  rw [heq]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_hookingOrder hτ₀ hk)).const_mul (2 * (η : ℝ) / ((τ₀ : ℝ) - 1))

/-! ### Building sequence regularity conditions and ratio limits -/

/-- Regularity conditions for a building sequence `k : ℕ → ℕ` on a seed of order `τ₀` with
asymptotic ratio parameters `a` and `b`:
* `two_le_seed` and `one_le_seq`: `2 ≤ τ₀` and `1 ≤ k n` for every step `n`;
* `nonneg_a`, `le_one_a`, `nonneg_b`: `a ∈ [0, 1]` and `0 ≤ b`;
* `le_order`: feasibility bound `k n ≤ τ₀ + (τ₀ - 1) * ∑ i ∈ Finset.range n, k i` ensuring that at
  most as many distinct latches are sampled as vertices currently exist in the network;
* `tendsto_ratio`: `k n / ∑ i ∈ Finset.range (n + 1), k i → a` as `n → ∞`;
* `tendsto_seed_div`: `τ₀ / k n → b` as `n → ∞`. -/
structure IsBuildingSequence (τ₀ : ℕ) (k : ℕ → ℕ) (a b : ℝ) : Prop where
  /-- The seed graph has at least two vertices. -/
  two_le_seed : 2 ≤ τ₀
  /-- At least one copy of the seed is hooked at each growth step. -/
  one_le_seq : ∀ n, 1 ≤ k n
  /-- Nonnegativity of the asymptotic tail-to-sum ratio `a`. -/
  nonneg_a : 0 ≤ a
  /-- Upper bound `a ≤ 1` on the asymptotic tail-to-sum ratio `a`. -/
  le_one_a : a ≤ 1
  /-- Nonnegativity of the asymptotic seed-to-batch ratio `b`. -/
  nonneg_b : 0 ≤ b
  /-- Stepwise latch-feasibility bound `k n ≤ τ₀ + (τ₀ - 1) * ∑_{i < n} k i`. -/
  le_order : ∀ n, k n ≤ τ₀ + (τ₀ - 1) * ∑ i ∈ Finset.range n, k i
  /-- Convergence of `k n / ∑_{i ≤ n} k i` to `a` as `n → ∞`. -/
  tendsto_ratio : Tendsto (fun n ↦ (k n : ℝ) / ∑ i ∈ Finset.range (n + 1), (k i : ℝ)) atTop (𝓝 a)
  /-- Convergence of `τ₀ / k n` to `b` as `n → ∞`. -/
  tendsto_seed_div : Tendsto (fun n ↦ (τ₀ : ℝ) / (k n : ℝ)) atTop (𝓝 b)

/-- Logical characterization of `IsBuildingSequence` in terms of its defining conditions. -/
@[simp, grind =]
theorem isBuildingSequence_iff {τ₀ : ℕ} {k : ℕ → ℕ} {a b : ℝ} :
    IsBuildingSequence τ₀ k a b ↔
      2 ≤ τ₀ ∧ (∀ n, 1 ≤ k n) ∧ 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧
        (∀ n, k n ≤ τ₀ + (τ₀ - 1) * ∑ i ∈ Finset.range n, k i) ∧
        Tendsto (fun n ↦ (k n : ℝ) / ∑ i ∈ Finset.range (n + 1), (k i : ℝ)) atTop (𝓝 a) ∧
        Tendsto (fun n ↦ (τ₀ : ℝ) / (k n : ℝ)) atTop (𝓝 b) :=
  ⟨fun h ↦ ⟨h.two_le_seed, h.one_le_seq, h.nonneg_a, h.le_one_a, h.nonneg_b, h.le_order,
    h.tendsto_ratio, h.tendsto_seed_div⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

namespace IsBuildingSequence

section Basic

variable {τ₀ : ℕ} {k : ℕ → ℕ} {a b : ℝ}

/-- A building sequence has `1 ≤ τ₀`. -/
theorem one_le_seed (h : IsBuildingSequence τ₀ k a b) : 1 ≤ τ₀ :=
   Nat.one_le_of_lt h.two_le_seed

/-- Lower bound `1 ≤ (τ₀ : ℝ) - 1` for the net vertex gain per hooked copy. -/
theorem one_le_seed_sub_one (h : IsBuildingSequence τ₀ k a b) : 1 ≤ (τ₀ : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ (τ₀ : ℝ) := by exact_mod_cast h.two_le_seed
  linarith

/-- Strict positivity `0 < (τ₀ : ℝ) - 1` for a building sequence. -/
theorem seed_sub_one_pos (h : IsBuildingSequence τ₀ k a b) : 0 < (τ₀ : ℝ) - 1 :=
  lt_of_lt_of_le zero_lt_one h.one_le_seed_sub_one

/-- Positivity of `(k n : ℝ)` at every step `n`. -/
theorem seq_cast_pos (h : IsBuildingSequence τ₀ k a b) (n : ℕ) : 0 < (k n : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (h.one_le_seq n)

/-- Non-vanishing of `(k n : ℝ)` at every step `n`. -/
theorem seq_cast_ne_zero (h : IsBuildingSequence τ₀ k a b) (n : ℕ) : (k n : ℝ) ≠ 0 :=
  (h.seq_cast_pos n).ne'

/-- Positivity of the inclusive prefix sum `∑ i ∈ Finset.range (n + 1), (k i : ℝ)`. -/
theorem sum_seq_cast_pos (h : IsBuildingSequence τ₀ k a b) (n : ℕ) :
    0 < ∑ i ∈ Finset.range (n + 1), (k i : ℝ) := by
  rw [Finset.sum_range_succ]
  have hnn : 0 ≤ ∑ i ∈ Finset.range n, (k i : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith [h.seq_cast_pos n]

/-- Non-vanishing of `∑ i ∈ Finset.range (n + 1), (k i : ℝ)`. -/
theorem sum_seq_cast_ne_zero (h : IsBuildingSequence τ₀ k a b) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (k i : ℝ) ≠ 0 :=
  (h.sum_seq_cast_pos n).ne'

/-- Feasibility bound in terms of `hookingOrder`: at step `n`, `k n ≤ hookingOrder τ₀ k n`. -/
theorem le_hookingOrder (h : IsBuildingSequence τ₀ k a b) (n : ℕ) :
    k n ≤ hookingOrder τ₀ k n := by
  rw [hookingOrder_def]
  exact h.le_order n

/-- Strict monotonicity of `hookingOrder` for a building sequence. -/
theorem strictMono_hookingOrder (h : IsBuildingSequence τ₀ k a b) :
    StrictMono (hookingOrder τ₀ k) :=
  Papers.arxiv_2205_01148.strictMono_hookingOrder h.two_le_seed h.one_le_seq

/-- Linear lower bound `n + τ₀ ≤ hookingOrder τ₀ k n` for a building sequence. -/
theorem add_seed_le_hookingOrder (h : IsBuildingSequence τ₀ k a b) (n : ℕ) :
    n + τ₀ ≤ hookingOrder τ₀ k n :=
  Papers.arxiv_2205_01148.add_seed_le_hookingOrder h.two_le_seed h.one_le_seq n

/-- Divergence of `(hookingOrder τ₀ k n : ℝ)` to `atTop` for a building sequence. -/
theorem tendsto_hookingOrder_atTop (h : IsBuildingSequence τ₀ k a b) :
    Tendsto (fun n ↦ (hookingOrder τ₀ k n : ℝ)) atTop atTop :=
  Papers.arxiv_2205_01148.tendsto_hookingOrder_atTop h.two_le_seed h.one_le_seq

/-- Convergence of `1 / (hookingOrder τ₀ k n : ℝ)` to `0` for a building sequence. -/
theorem tendsto_one_div_hookingOrder (h : IsBuildingSequence τ₀ k a b) :
    Tendsto (fun n ↦ (1 : ℝ) / (hookingOrder τ₀ k n : ℝ)) atTop (𝓝 0) :=
  Papers.arxiv_2205_01148.tendsto_one_div_hookingOrder h.two_le_seed h.one_le_seq

/-- Uniqueness of the ratio limit `a` for a given pair `(τ₀, k)`. -/
theorem unique_a (h : IsBuildingSequence τ₀ k a b) {a' b' : ℝ}
    (h' : IsBuildingSequence τ₀ k a' b') : a = a' :=
  tendsto_nhds_unique h.tendsto_ratio h'.tendsto_ratio

/-- Uniqueness of the seed-to-batch limit `b` for a given pair `(τ₀, k)`. -/
theorem unique_b (h : IsBuildingSequence τ₀ k a b) {a' b' : ℝ}
    (h' : IsBuildingSequence τ₀ k a' b') : b = b' :=
  tendsto_nhds_unique h.tendsto_seed_div h'.tendsto_seed_div

/-- Joint uniqueness of `(a, b)` for a building sequence `(τ₀, k)`. -/
theorem unique (h : IsBuildingSequence τ₀ k a b) {a' b' : ℝ}
    (h' : IsBuildingSequence τ₀ k a' b') : a = a' ∧ b = b' :=
  ⟨h.unique_a h', h.unique_b h'⟩

/-! ### Sharp positivity bounds on asymptotic denominators -/

/-- Lower bound `1 ≤ ((τ₀ : ℝ) - 1) + a * b` on the next-step asymptotic denominator. -/
theorem one_le_denom_succ (h : IsBuildingSequence τ₀ k a b) :
    1 ≤ ((τ₀ : ℝ) - 1) + a * b := by
  have hab : 0 ≤ a * b := mul_nonneg h.nonneg_a h.nonneg_b
  linarith [h.one_le_seed_sub_one]

/-- Strict positivity `0 < ((τ₀ : ℝ) - 1) + a * b`. -/
theorem denom_succ_pos (h : IsBuildingSequence τ₀ k a b) :
    0 < ((τ₀ : ℝ) - 1) + a * b :=
  lt_of_lt_of_le zero_lt_one h.one_le_denom_succ

/-- Non-vanishing of `((τ₀ : ℝ) - 1) + a * b`. -/
theorem denom_succ_ne_zero (h : IsBuildingSequence τ₀ k a b) :
    ((τ₀ : ℝ) - 1) + a * b ≠ 0 :=
  h.denom_succ_pos.ne'

/-- Asymptotic consequence of the latch-feasibility bound: `(τ₀ : ℝ) * a ≤ ((τ₀ : ℝ) - 1) + a * b`.
-/
theorem mul_seed_le_denom_succ (h : IsBuildingSequence τ₀ k a b) :
    (τ₀ : ℝ) * a ≤ ((τ₀ : ℝ) - 1) + a * b := by
  have hstep : ∀ n : ℕ,
      (τ₀ : ℝ) * ((k n : ℝ) / ∑ i ∈ Finset.range (n + 1), (k i : ℝ)) ≤
        ((τ₀ : ℝ) - 1) +
          ((k n : ℝ) / ∑ i ∈ Finset.range (n + 1), (k i : ℝ)) * ((τ₀ : ℝ) / (k n : ℝ)) := by
    intro n
    have hnat : τ₀ * k n ≤ τ₀ + (τ₀ - 1) * ∑ i ∈ Finset.range (n + 1), k i := by
      have hle := h.le_order n
      have hτ : 1 ≤ τ₀ := h.one_le_seed
      rw [Finset.sum_range_succ, mul_add]
      have hmul : k n + (τ₀ - 1) * k n = τ₀ * k n := by
        calc
          k n + (τ₀ - 1) * k n = (1 + (τ₀ - 1)) * k n := by ring
          _ = τ₀ * k n := by rw [Nat.add_sub_of_le hτ]
      omega
    have hreal :
        (τ₀ : ℝ) * (k n : ℝ) ≤
          (τ₀ : ℝ) + ((τ₀ : ℝ) - 1) * ∑ i ∈ Finset.range (n + 1), (k i : ℝ) := by
      have hcast : ((τ₀ * k n : ℕ) : ℝ) ≤
          ((τ₀ + (τ₀ - 1) * ∑ i ∈ Finset.range (n + 1), k i : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_sub h.one_le_seed] using hcast
    set S : ℝ := ∑ i ∈ Finset.range (n + 1), (k i : ℝ)
    have hS : 0 < S := h.sum_seq_cast_pos n
    have hdiv : ((τ₀ : ℝ) * (k n : ℝ)) / S ≤ ((τ₀ : ℝ) + ((τ₀ : ℝ) - 1) * S) / S :=
      div_le_div_of_nonneg_right hreal hS.le
    have hk0 : (k n : ℝ) ≠ 0 := h.seq_cast_ne_zero n
    have hS0 : S ≠ 0 := hS.ne'
    have hlhs : ((τ₀ : ℝ) * (k n : ℝ)) / S = (τ₀ : ℝ) * ((k n : ℝ) / S) :=
      mul_div_assoc _ _ _
    have hrhs : ((τ₀ : ℝ) + ((τ₀ : ℝ) - 1) * S) / S =
        ((τ₀ : ℝ) - 1) + ((k n : ℝ) / S) * ((τ₀ : ℝ) / (k n : ℝ)) := by
      field_simp
      ring
    rwa [hlhs, hrhs] at hdiv
  have hlhs_lim :
      Tendsto (fun n ↦ (τ₀ : ℝ) * ((k n : ℝ) / ∑ i ∈ Finset.range (n + 1), (k i : ℝ)))
        atTop (𝓝 ((τ₀ : ℝ) * a)) :=
    h.tendsto_ratio.const_mul (τ₀ : ℝ)
  have hrhs_lim :
      Tendsto
        (fun n ↦ ((τ₀ : ℝ) - 1) +
          ((k n : ℝ) / ∑ i ∈ Finset.range (n + 1), (k i : ℝ)) * ((τ₀ : ℝ) / (k n : ℝ)))
        atTop (𝓝 (((τ₀ : ℝ) - 1) + a * b)) := by
    simpa using (h.tendsto_ratio.mul h.tendsto_seed_div).const_add ((τ₀ : ℝ) - 1)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hstep)

/-- Sharp lower bound `a ≤ (1 - a) * ((τ₀ : ℝ) - 1) + a * b` (attained by the take-all sequence).
-/
theorem le_denom (h : IsBuildingSequence τ₀ k a b) :
    a ≤ (1 - a) * ((τ₀ : ℝ) - 1) + a * b := by
  linarith [h.mul_seed_le_denom_succ]

/-- Complementary lower bound `1 - a ≤ (1 - a) * ((τ₀ : ℝ) - 1) + a * b`. -/
theorem one_sub_le_denom (h : IsBuildingSequence τ₀ k a b) :
    1 - a ≤ (1 - a) * ((τ₀ : ℝ) - 1) + a * b := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr h.le_one_a
  have hmul : 1 - a ≤ (1 - a) * ((τ₀ : ℝ) - 1) := by
    nlinarith [h.one_le_seed_sub_one]
  have hab : 0 ≤ a * b := mul_nonneg h.nonneg_a h.nonneg_b
  linarith

/-- Uniform lower bound `1 / 2 ≤ (1 - a) * ((τ₀ : ℝ) - 1) + a * b` across all building sequences
(attained when `τ₀ = 2` and `k = takeAllSeq 2`). -/
theorem one_half_le_denom (h : IsBuildingSequence τ₀ k a b) :
    1 / 2 ≤ (1 - a) * ((τ₀ : ℝ) - 1) + a * b := by
  linarith [h.le_denom, h.one_sub_le_denom]

/-- Strict positivity `0 < (1 - a) * ((τ₀ : ℝ) - 1) + a * b`. -/
theorem denom_pos (h : IsBuildingSequence τ₀ k a b) :
    0 < (1 - a) * ((τ₀ : ℝ) - 1) + a * b :=
  lt_of_lt_of_le (by norm_num) h.one_half_le_denom

/-- Non-vanishing of `(1 - a) * ((τ₀ : ℝ) - 1) + a * b`. -/
theorem denom_ne_zero (h : IsBuildingSequence τ₀ k a b) :
    (1 - a) * ((τ₀ : ℝ) - 1) + a * b ≠ 0 :=
  h.denom_pos.ne'

/-! ### Unconditional and positive-`a` ratio limits -/

/-- Unconditional limit `k n / τ_{n + 1} → a / ((τ₀ - 1) + a * b)` valid for all `a ∈ [0, 1]`. -/
theorem tendsto_seq_div_hookingOrder_succ (h : IsBuildingSequence τ₀ k a b) :
    Tendsto (fun n ↦ (k n : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ))
      atTop (𝓝 (a / (((τ₀ : ℝ) - 1) + a * b))) := by
  have heq :
      (fun n ↦ (k n : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ)) =
        fun n ↦
          ((k n : ℝ) / ∑ i ∈ Finset.range (n + 1), (k i : ℝ)) /
            (((τ₀ : ℝ) - 1) +
              ((k n : ℝ) / ∑ i ∈ Finset.range (n + 1), (k i : ℝ)) * ((τ₀ : ℝ) / (k n : ℝ))) := by
    ext n
    set S : ℝ := ∑ i ∈ Finset.range (n + 1), (k i : ℝ)
    have hS0 : S ≠ 0 := h.sum_seq_cast_ne_zero n
    have hk0 : (k n : ℝ) ≠ 0 := h.seq_cast_ne_zero n
    have hτpos : (hookingOrder τ₀ k (n + 1) : ℝ) ≠ 0 :=
      hookingOrder_cast_ne_zero h.one_le_seed k (n + 1)
    have hτeq : (hookingOrder τ₀ k (n + 1) : ℝ) = ((τ₀ : ℝ) - 1) * S + (τ₀ : ℝ) :=
      hookingOrder_cast_eq_sum h.one_le_seed k (n + 1)
    have hden : ((τ₀ : ℝ) - 1) + ((k n : ℝ) / S) * ((τ₀ : ℝ) / (k n : ℝ)) =
        (hookingOrder τ₀ k (n + 1) : ℝ) / S := by
      rw [hτeq]
      field_simp
    rw [hden]
    field_simp
  rw [heq]
  refine h.tendsto_ratio.div ?_ h.denom_succ_ne_zero
  simpa using (h.tendsto_ratio.mul h.tendsto_seed_div).const_add ((τ₀ : ℝ) - 1)

private lemma tendsto_pred_of_tendsto_succ {α : Type*} {l : Filter α} {f : ℕ → ℕ → α}
    (hf : Tendsto (fun n ↦ f n (n + 1)) atTop l) :
    Tendsto (fun n ↦ f (n - 1) n) atTop l := by
  have hsub : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨m + 1, fun n hn ↦ by omega⟩
  refine (hf.comp hsub).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Function.comp_def]
  rw [Nat.sub_add_cancel hn]

/-- Shifted-index limit `k (n - 1) / τ_n → a / ((τ₀ - 1) + a * b)` as `n → ∞`. -/
theorem tendsto_pred_seq_div_hookingOrder (h : IsBuildingSequence τ₀ k a b) :
    Tendsto (fun n ↦ (k (n - 1) : ℝ) / (hookingOrder τ₀ k n : ℝ))
      atTop (𝓝 (a / (((τ₀ : ℝ) - 1) + a * b))) :=
  tendsto_pred_of_tendsto_succ (f := fun m r ↦ (k m : ℝ) / (hookingOrder τ₀ k r : ℝ))
    h.tendsto_seq_div_hookingOrder_succ

/-- Unconditional consecutive order ratio limit
`τ_n / τ_{n + 1} → ((1 - a) * (τ₀ - 1) + a * b) / ((τ₀ - 1) + a * b)` valid for all `a ∈ [0, 1]`.
-/
theorem tendsto_hookingOrder_div_succ (h : IsBuildingSequence τ₀ k a b) :
    Tendsto (fun n ↦ (hookingOrder τ₀ k n : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ))
      atTop (𝓝 (((1 - a) * ((τ₀ : ℝ) - 1) + a * b) / (((τ₀ : ℝ) - 1) + a * b))) := by
  have heq :
      (fun n ↦ (hookingOrder τ₀ k n : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ)) =
        fun n ↦ 1 - ((k n : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ)) * ((τ₀ : ℝ) - 1) := by
    ext n
    have hτpos : (hookingOrder τ₀ k (n + 1) : ℝ) ≠ 0 :=
      hookingOrder_cast_ne_zero h.one_le_seed k (n + 1)
    have hstep := hookingOrder_cast_succ h.one_le_seed k n
    field_simp
    linarith
  have htarget :
      1 - (a / (((τ₀ : ℝ) - 1) + a * b)) * ((τ₀ : ℝ) - 1) =
        ((1 - a) * ((τ₀ : ℝ) - 1) + a * b) / (((τ₀ : ℝ) - 1) + a * b) := by
    have hden : ((τ₀ : ℝ) - 1) + a * b ≠ 0 := h.denom_succ_ne_zero
    field_simp
    ring
  rw [heq, ← htarget]
  exact tendsto_const_nhds.sub (h.tendsto_seq_div_hookingOrder_succ.mul_const ((τ₀ : ℝ) - 1))

/-- Shifted-index consecutive order ratio limit
`τ_{n - 1} / τ_n → ((1 - a) * (τ₀ - 1) + a * b) / ((τ₀ - 1) + a * b)` as `n → ∞`. -/
theorem tendsto_hookingOrder_pred_div_hookingOrder (h : IsBuildingSequence τ₀ k a b) :
    Tendsto (fun n ↦ (hookingOrder τ₀ k (n - 1) : ℝ) / (hookingOrder τ₀ k n : ℝ))
      atTop (𝓝 (((1 - a) * ((τ₀ : ℝ) - 1) + a * b) / (((τ₀ : ℝ) - 1) + a * b))) :=
  tendsto_pred_of_tendsto_succ
    (f := fun m r ↦ (hookingOrder τ₀ k m : ℝ) / (hookingOrder τ₀ k r : ℝ))
    h.tendsto_hookingOrder_div_succ

/-- Unconditional same-step latch-selection probability limit
`k n / τ_n → a / ((1 - a) * (τ₀ - 1) + a * b)` valid for all `a ∈ [0, 1]`. -/
theorem tendsto_seq_div_hookingOrder (h : IsBuildingSequence τ₀ k a b) :
    Tendsto (fun n ↦ (k n : ℝ) / (hookingOrder τ₀ k n : ℝ))
      atTop (𝓝 (a / ((1 - a) * ((τ₀ : ℝ) - 1) + a * b))) := by
  have heq :
      (fun n ↦ (k n : ℝ) / (hookingOrder τ₀ k n : ℝ)) =
        fun n ↦
          ((k n : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ)) /
            ((hookingOrder τ₀ k n : ℝ) / (hookingOrder τ₀ k (n + 1) : ℝ)) := by
    ext n
    have hτn : (hookingOrder τ₀ k n : ℝ) ≠ 0 := hookingOrder_cast_ne_zero h.one_le_seed k n
    have hτn1 : (hookingOrder τ₀ k (n + 1) : ℝ) ≠ 0 :=
      hookingOrder_cast_ne_zero h.one_le_seed k (n + 1)
    field_simp
  have hratio_ne :
      (((1 - a) * ((τ₀ : ℝ) - 1) + a * b) / (((τ₀ : ℝ) - 1) + a * b)) ≠ 0 :=
    div_ne_zero h.denom_ne_zero h.denom_succ_ne_zero
  have htarget :
      (a / (((τ₀ : ℝ) - 1) + a * b)) /
          (((1 - a) * ((τ₀ : ℝ) - 1) + a * b) / (((τ₀ : ℝ) - 1) + a * b)) =
        a / ((1 - a) * ((τ₀ : ℝ) - 1) + a * b) := by
    have h1 : ((τ₀ : ℝ) - 1) + a * b ≠ 0 := h.denom_succ_ne_zero
    have h2 : (1 - a) * ((τ₀ : ℝ) - 1) + a * b ≠ 0 := h.denom_ne_zero
    field_simp
  rw [heq, ← htarget]
  exact h.tendsto_seq_div_hookingOrder_succ.div h.tendsto_hookingOrder_div_succ hratio_ne

/-- Overall average degree limit `(2 * η / τ_n) * (1 + ∑_{i < n} k_i) → 2 * η / (τ₀ - 1)` for any
building sequence. -/
theorem tendsto_avg_degree_factor (h : IsBuildingSequence τ₀ k a b) (η : ℕ) :
    Tendsto
      (fun n ↦ (2 * (η : ℝ) / (hookingOrder τ₀ k n : ℝ)) * (1 + ∑ i ∈ Finset.range n, (k i : ℝ)))
      atTop (𝓝 (2 * (η : ℝ) / ((τ₀ : ℝ) - 1))) :=
  tendsto_avg_degree_limit h.two_le_seed h.one_le_seq η

/-- Strict positivity of `γ := ((τ₀ : ℝ) - 1) / a + b` when `0 < a`. -/
theorem gamma_pos_of_pos (h : IsBuildingSequence τ₀ k a b) (ha : 0 < a) :
    0 < ((τ₀ : ℝ) - 1) / a + b :=
  add_pos_of_pos_of_nonneg (div_pos h.seed_sub_one_pos ha) h.nonneg_b

/-- Reciprocal ratio limit `τ_{n + 1} / k n → (τ₀ - 1) / a + b` when `0 < a`. -/
theorem tendsto_hookingOrder_succ_div_seq_of_pos (h : IsBuildingSequence τ₀ k a b) (ha : 0 < a) :
    Tendsto (fun n ↦ (hookingOrder τ₀ k (n + 1) : ℝ) / (k n : ℝ))
      atTop (𝓝 (((τ₀ : ℝ) - 1) / a + b)) := by
  have heq :
      (fun n ↦ (hookingOrder τ₀ k (n + 1) : ℝ) / (k n : ℝ)) =
        fun n ↦
          ((τ₀ : ℝ) - 1) * ((k n : ℝ) / ∑ i ∈ Finset.range (n + 1), (k i : ℝ))⁻¹ +
            (τ₀ : ℝ) / (k n : ℝ) := by
    ext n
    have hk0 : (k n : ℝ) ≠ 0 := h.seq_cast_ne_zero n
    have hS0 : ∑ i ∈ Finset.range (n + 1), (k i : ℝ) ≠ 0 := h.sum_seq_cast_ne_zero n
    rw [hookingOrder_cast_eq_sum h.one_le_seed k (n + 1)]
    field_simp
  rw [heq]
  have hinv := (h.tendsto_ratio.inv₀ ha.ne').const_mul ((τ₀ : ℝ) - 1)
  simpa [div_eq_mul_inv] using hinv.add h.tendsto_seed_div

/-- Shifted-index reciprocal ratio limit `τ_n / k (n - 1) → (τ₀ - 1) / a + b` when `0 < a`. -/
theorem tendsto_hookingOrder_div_pred_seq_of_pos (h : IsBuildingSequence τ₀ k a b) (ha : 0 < a) :
    Tendsto (fun n ↦ (hookingOrder τ₀ k n : ℝ) / (k (n - 1) : ℝ))
      atTop (𝓝 (((τ₀ : ℝ) - 1) / a + b)) :=
  tendsto_pred_of_tendsto_succ (f := fun m r ↦ (hookingOrder τ₀ k r : ℝ) / (k m : ℝ))
    (h.tendsto_hookingOrder_succ_div_seq_of_pos ha)

/-- Algebraic equivalence between the `γ`-form `1 - (τ₀ - 1) / ((τ₀ - 1) / a + b)` and the
cleared-denominator form `((1 - a) * (τ₀ - 1) + a * b) / ((τ₀ - 1) + a * b)` when `0 < a`. -/
theorem one_sub_seed_sub_one_div_gamma (h : IsBuildingSequence τ₀ k a b) (ha : 0 < a) :
    1 - ((τ₀ : ℝ) - 1) / (((τ₀ : ℝ) - 1) / a + b) =
      ((1 - a) * ((τ₀ : ℝ) - 1) + a * b) / (((τ₀ : ℝ) - 1) + a * b) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hγ0 : ((τ₀ : ℝ) - 1) / a + b ≠ 0 := (h.gamma_pos_of_pos ha).ne'
  have hden0 : ((τ₀ : ℝ) - 1) + a * b ≠ 0 := h.denom_succ_ne_zero
  field_simp
  ring

end Basic

end IsBuildingSequence

/-! ### Canonical building sequence families -/

/-- Closed-form order `(τ₀ - 1) * k * n + τ₀` for a constant building sequence `fun _ ↦ k`. -/
@[simp]
theorem hookingOrder_const (τ₀ k n : ℕ) :
    hookingOrder τ₀ (fun _ ↦ k) n = (τ₀ - 1) * k * n + τ₀ := by
  rw [hookingOrder_eq_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- A constant sequence `fun _ ↦ k` with `2 ≤ τ₀` and `1 ≤ k ≤ τ₀` is a building sequence with
`a = 0` and `b = τ₀ / k`. -/
theorem isBuildingSequence_const {τ₀ k : ℕ} (hτ₀ : 2 ≤ τ₀) (hk : 1 ≤ k) (hkτ₀ : k ≤ τ₀) :
    IsBuildingSequence τ₀ (fun _ ↦ k) 0 ((τ₀ : ℝ) / (k : ℝ)) where
  two_le_seed := hτ₀
  one_le_seq _ := hk
  nonneg_a := le_rfl
  le_one_a := zero_le_one
  nonneg_b := by positivity
  le_order n := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact hkτ₀.trans (Nat.le_add_right _ _)
  tendsto_ratio := by
    have heq :
        (fun n : ℕ ↦ (k : ℝ) / ∑ _i ∈ Finset.range (n + 1), (k : ℝ)) =
          fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      ext n
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    rw [heq]
    have htop : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop htop
  tendsto_seed_div := tendsto_const_nhds

/-- If `τ₀ < k`, the constant sequence `fun _ ↦ k` violates the step-`0` latch-feasibility bound
`k ≤ τ₀` and hence is not a building sequence for any `(a, b)`. -/
theorem not_isBuildingSequence_const_of_lt {τ₀ k : ℕ} (hlt : τ₀ < k) (a b : ℝ) :
    ¬ IsBuildingSequence τ₀ (fun _ ↦ k) a b := by
  intro h
  have h0 := h.le_order 0
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h0
  omega

/-- Necessary and sufficient condition for a positive constant sequence `fun _ ↦ k` (`2 ≤ τ₀`,
`1 ≤ k`) to satisfy `IsBuildingSequence`: `k ≤ τ₀`. -/
theorem isBuildingSequence_const_iff {τ₀ k : ℕ} (hτ₀ : 2 ≤ τ₀) (hk : 1 ≤ k) :
    IsBuildingSequence τ₀ (fun _ ↦ k) 0 ((τ₀ : ℝ) / (k : ℝ)) ↔ k ≤ τ₀ :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ not_isBuildingSequence_const_of_lt hlt _ _ h,
   isBuildingSequence_const hτ₀ hk⟩

/-- The unit constant sequence `fun _ ↦ 1` is a building sequence for every seed order `2 ≤ τ₀`. -/
theorem isBuildingSequence_one {τ₀ : ℕ} (hτ₀ : 2 ≤ τ₀) :
    IsBuildingSequence τ₀ (fun _ ↦ 1) 0 (τ₀ : ℝ) := by
  simpa using isBuildingSequence_const hτ₀ le_rfl (by omega)

private lemma two_mul_sum_range_add_one (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- The linear sequence `fun n ↦ n + 1` is a building sequence with `a = 0` and `b = 0` for every
seed order `2 ≤ τ₀`. -/
theorem isBuildingSequence_linear {τ₀ : ℕ} (hτ₀ : 2 ≤ τ₀) :
    IsBuildingSequence τ₀ (fun n ↦ n + 1) 0 0 where
  two_le_seed := hτ₀
  one_le_seq n := Nat.le_add_left 1 n
  nonneg_a := le_rfl
  le_one_a := zero_le_one
  nonneg_b := le_rfl
  le_order n := by
    cases n with
    | zero => omega
    | succ m =>
      rw [Finset.sum_range_succ, mul_add]
      have hmul : m + 1 ≤ (τ₀ - 1) * (m + 1) :=
        le_mul_of_one_le_left (Nat.zero_le _) (by omega)
      omega
  tendsto_ratio := by
    have heq :
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ)) =
          fun n : ℕ ↦ 2 / (((n + 2 : ℕ) : ℝ)) := by
      ext n
      have hsum_nat := two_mul_sum_range_add_one (n + 1)
      have hsum_real :
          2 * (∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ)) =
            ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsum_ne : ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hsum_real
        exact mul_ne_zero hn1 hn2 hsum_real.symm
      field_simp [hn1, hn2, hsum_ne]
      linarith
    rw [heq]
    have htop : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact tendsto_const_nhds.div_atTop htop
  tendsto_seed_div := by
    have htop : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop htop

/-- The take-all building sequence `k_n = τ₀ ^ (n + 1)`, which selects every existing vertex in the
network as a latch at each growth step. -/
def takeAllSeq (τ₀ : ℕ) (n : ℕ) : ℕ :=
  τ₀ ^ (n + 1)

/-- Unfolded power formula for `takeAllSeq`. -/
theorem takeAllSeq_def (τ₀ n : ℕ) : takeAllSeq τ₀ n = τ₀ ^ (n + 1) := by
  rfl

/-- Initial batch size `takeAllSeq τ₀ 0 = τ₀`. -/
@[simp, grind =]
theorem takeAllSeq_zero (τ₀ : ℕ) : takeAllSeq τ₀ 0 = τ₀ := by
  simp [takeAllSeq]

/-- Stepwise multiplicative growth `takeAllSeq τ₀ (n + 1) = takeAllSeq τ₀ n * τ₀`. -/
@[simp, grind =]
theorem takeAllSeq_succ (τ₀ n : ℕ) : takeAllSeq τ₀ (n + 1) = takeAllSeq τ₀ n * τ₀ := by
  simp [takeAllSeq, pow_succ]

/-- Under `takeAllSeq τ₀`, the network order at step `n` is `τ₀ ^ (n + 1)`. -/
@[simp, grind =]
theorem hookingOrder_takeAllSeq (τ₀ n : ℕ) :
    hookingOrder τ₀ (takeAllSeq τ₀) n = τ₀ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hookingOrder_succ, ih, takeAllSeq_def]
    rcases Nat.eq_zero_or_pos τ₀ with rfl | hτ₀
    · simp
    · calc
        τ₀ ^ (n + 1) + τ₀ ^ (n + 1) * (τ₀ - 1)
            = τ₀ ^ (n + 1) * (1 + (τ₀ - 1)) := by ring
        _ = τ₀ ^ (n + 1) * τ₀ := by rw [Nat.add_sub_of_le hτ₀]
        _ = τ₀ ^ (n + 2) := (pow_succ τ₀ (n + 1)).symm

/-- `takeAllSeq τ₀` equals `hookingOrder τ₀ (takeAllSeq τ₀)` at every step `n`. -/
theorem takeAllSeq_eq_hookingOrder (τ₀ n : ℕ) :
    takeAllSeq τ₀ n = hookingOrder τ₀ (takeAllSeq τ₀) n := by
  rw [hookingOrder_takeAllSeq, takeAllSeq_def]

/-- `takeAllSeq τ₀` attains exact equality in the latch-feasibility bound at every step `n`. -/
theorem takeAllSeq_eq_order_bound (τ₀ n : ℕ) :
    takeAllSeq τ₀ n = τ₀ + (τ₀ - 1) * ∑ i ∈ Finset.range n, takeAllSeq τ₀ i := by
  rw [takeAllSeq_eq_hookingOrder, hookingOrder_def]

/-- For `2 ≤ τ₀`, `takeAllSeq τ₀` is a building sequence with `a = (τ₀ - 1) / τ₀` and `b = 0`.
-/
theorem isBuildingSequence_takeAllSeq {τ₀ : ℕ} (hτ₀ : 2 ≤ τ₀) :
    IsBuildingSequence τ₀ (takeAllSeq τ₀) (((τ₀ : ℝ) - 1) / (τ₀ : ℝ)) 0 where
  two_le_seed := hτ₀
  one_le_seq n := Nat.one_le_pow _ _ (by omega)
  nonneg_a := by
    have : (2 : ℝ) ≤ (τ₀ : ℝ) := by exact_mod_cast hτ₀
    exact div_nonneg (by linarith) (by positivity)
  le_one_a := by
    have : (2 : ℝ) ≤ (τ₀ : ℝ) := by exact_mod_cast hτ₀
    exact (div_le_one (by positivity)).mpr (by linarith)
  nonneg_b := le_rfl
  le_order n := (takeAllSeq_eq_order_bound τ₀ n).le
  tendsto_ratio := by
    have hτ2 : (2 : ℝ) ≤ (τ₀ : ℝ) := by exact_mod_cast hτ₀
    have hτ0 : (0 : ℝ) < (τ₀ : ℝ) := by linarith
    have hτ1 : (0 : ℝ) < (τ₀ : ℝ) - 1 := by linarith
    have hpow_zero : Tendsto (fun n : ℕ ↦ (1 / (τ₀ : ℝ)) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hτ0).mpr (by linarith))).comp (tendsto_add_atTop_nat 1)
    have hden_one : Tendsto (fun n : ℕ ↦ 1 - (1 / (τ₀ : ℝ)) ^ (n + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hpow_zero
    have hquot :
        Tendsto (fun n : ℕ ↦ (((τ₀ : ℝ) - 1) / (τ₀ : ℝ)) / (1 - (1 / (τ₀ : ℝ)) ^ (n + 1)))
          atTop (𝓝 (((τ₀ : ℝ) - 1) / (τ₀ : ℝ))) := by
      have hdiv := tendsto_const_nhds (x := ((τ₀ : ℝ) - 1) / (τ₀ : ℝ)).div hden_one one_ne_zero
      rwa [div_one] at hdiv
    refine hquot.congr fun n ↦ ?_
    have hbound := takeAllSeq_eq_order_bound τ₀ (n + 1)
    have hcast : ((takeAllSeq τ₀ (n + 1) : ℕ) : ℝ) =
        ((τ₀ + (τ₀ - 1) * ∑ i ∈ Finset.range (n + 1), takeAllSeq τ₀ i : ℕ) : ℝ) := by
      exact_mod_cast hbound
    rw [takeAllSeq_def, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (Nat.one_le_of_lt hτ₀), Nat.cast_one, Nat.cast_sum] at hcast
    set S : ℝ := ∑ i ∈ Finset.range (n + 1), (takeAllSeq τ₀ i : ℝ)
    have hS_formula : S = (τ₀ : ℝ) * ((τ₀ : ℝ) ^ (n + 1) - 1) / ((τ₀ : ℝ) - 1) := by
      have hmul : ((τ₀ : ℝ) - 1) * S = (τ₀ : ℝ) * ((τ₀ : ℝ) ^ (n + 1) - 1) := by
        have hp : (τ₀ : ℝ) ^ (n + 2) = (τ₀ : ℝ) ^ (n + 1) * (τ₀ : ℝ) := pow_succ _ _
        linarith
      exact eq_div_of_mul_eq hτ1.ne' (by linarith)
    have hpow_gt : (1 : ℝ) < (τ₀ : ℝ) ^ (n + 1) :=
      one_lt_pow₀ (by linarith) (by omega)
    have hsub_ne : (τ₀ : ℝ) ^ (n + 1) - 1 ≠ 0 := by linarith
    have hpow_ne : (τ₀ : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hτ0.ne'
    have h1sub_ne : 1 - (1 / (τ₀ : ℝ)) ^ (n + 1) ≠ 0 := by
      have hlt1 : (1 / (τ₀ : ℝ)) ^ (n + 1) < 1 :=
        pow_lt_one₀ (by positivity) ((div_lt_one hτ0).mpr (by linarith)) (by omega)
      linarith
    have htake : (takeAllSeq τ₀ n : ℝ) = (τ₀ : ℝ) ^ (n + 1) := by
      rw [takeAllSeq_def, Nat.cast_pow]
    change (((τ₀ : ℝ) - 1) / (τ₀ : ℝ)) / (1 - (1 / (τ₀ : ℝ)) ^ (n + 1)) =
      (takeAllSeq τ₀ n : ℝ) / S
    rw [htake, hS_formula, one_div_pow]
    field_simp [hτ0.ne', hτ1.ne', hsub_ne, hpow_ne, h1sub_ne]
  tendsto_seed_div := by
    have hτ2 : (2 : ℝ) ≤ (τ₀ : ℝ) := by exact_mod_cast hτ₀
    have hτ0 : (0 : ℝ) < (τ₀ : ℝ) := by linarith
    have hpow_zero : Tendsto (fun n : ℕ ↦ (1 / (τ₀ : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hτ0).mpr (by linarith))
    refine hpow_zero.congr fun n ↦ ?_
    rw [takeAllSeq_def, Nat.cast_pow, pow_succ, one_div_pow]
    have hpow_ne : (τ₀ : ℝ) ^ n ≠ 0 := pow_ne_zero _ hτ0.ne'
    field_simp [hτ0.ne', hpow_ne]

end Papers.arxiv_2205_01148
