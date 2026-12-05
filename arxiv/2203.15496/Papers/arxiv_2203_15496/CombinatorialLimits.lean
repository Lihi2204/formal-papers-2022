module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Phase
   transition in count approximation by Count-Min sketch with conservative updates",
   arXiv:2203.15496, https://arxiv.org/abs/2203.15496, DOI:
   https://doi.org/10.1007/978-3-031-30448-4_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Nat

/-!
# Combinatorial Limits and Tree Generating Functions (`arXiv:2203.15496`)

This module supplies the elementary analytic-combinatorial engines used to prove the random-graph
and random-hypergraph asymptotics in Sections 4.2, 4.3, and 4.4 of `arXiv:2203.15496`
unconditionally under standard Lean axioms:

- **Unified hypergraph binomial-ratio limit** (`tendsto_choose_ratio_hypergraph`):
  for `k ≥ 2`, `λ > 0`, and fixed `a, b : ℕ`,
  `(((n - a).choose k).choose (⌊λn⌋ - b) / (n.choose k).choose ⌊λn⌋) * n^((k-1)b)`
  converges to `(k! λ)^b e^{-kλa}`.
- **Abel's binomial identity and tree recurrence** (`abel_tree_recurrence`).
- **Cayley tree generating function identities** (`tsum_tree_rooted` and `tsum_tree_unrooted`):
  for `t ∈ [0, 1)`, `∑_{s≥1} s^{s-1}/s! (t e^{-t})^s = t` and
  `∑_{s≥1} s^{s-2}/s! (t e^{-t})^s = t - t^2 / 2`.
- **Subcritical edge-fraction and supercritical tree-excess corollaries**:
  `subcritical_tree_edge_fraction` (`λ ∈ (0, 1/2)`) and `supercritical_tree_excess_pos`
  (`λ > 1/2`).
-/

public section

namespace Papers.arxiv_2203_15496

open Finset Filter Topology

/-! ### Unified hypergraph binomial-ratio asymptotics -/

section BinomialRatioLimits

/-- `(n.choose k : ℝ) / (n : ℝ)^k → 1 / (k.factorial : ℝ)` as `n → ∞`. -/
theorem tendsto_choose_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.choose k : ℝ) / (n : ℝ) ^ k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := by
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hprod : Tendsto (fun n : ℕ ↦
      ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
    have hterm : ∀ i ∈ Finset.range k,
        Tendsto (fun n : ℕ ↦ ((n : ℝ) - (i : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
      intro i _
      have h0 : Tendsto (fun n : ℕ ↦ (i : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h1 : Tendsto (fun n : ℕ ↦ 1 - (i : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h0
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp [hn0]
    simpa [Finset.prod_const_one] using tendsto_finsetProd (Finset.range k) hterm
  have hdiv : Tendsto (fun n : ℕ ↦
      (∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) / (n : ℝ)) / (k.factorial : ℝ))
      atTop (𝓝 (1 / (k.factorial : ℝ))) := hprod.div_const (k.factorial : ℝ)
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hnk : k ≤ n := by omega
  have hdesc : (n.choose k : ℝ) * (k.factorial : ℝ) =
      ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
    have hnat : n.choose k * k.factorial = n.descFactorial k := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have hprod_nat : (n.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := (Finset.mem_range.mp hi).le.trans hnk
      exact Nat.cast_sub hin
    rw [← hprod_nat]
    exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← hdesc]
  field_simp [hfact_pos.ne', (pow_pos hn_pos k).ne']

/-- `((n - a).choose k : ℝ) / (n : ℝ)^k → 1 / (k.factorial : ℝ)` for fixed `a : ℕ`. -/
theorem tendsto_choose_sub_div_pow (k a : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - a).choose k : ℝ) / (n : ℝ) ^ k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n - a).choose k : ℝ) / ((n - a : ℕ) : ℝ) ^ k) atTop
      (𝓝 (1 / (k.factorial : ℝ))) :=
    (tendsto_choose_div_pow k).comp (tendsto_atTop_atTop.mpr fun m ↦ ⟨m + a, fun n hn ↦ by omega⟩)
  have h2 : Tendsto (fun n : ℕ ↦ (((n - a : ℕ) : ℝ) / (n : ℝ)) ^ k) atTop (𝓝 1) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n - a : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (a : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hs : Tendsto (fun n : ℕ ↦ 1 - (a : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa [sub_zero] using tendsto_const_nhds.sub h0
      refine hs.congr' ?_
      filter_upwards [eventually_ge_atTop (a + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [Nat.cast_sub (by omega : a ≤ n)]
      field_simp [hn0]
    simpa [one_pow] using hbase.pow k
  have hmul : Tendsto (fun n : ℕ ↦
      (((n - a).choose k : ℝ) / ((n - a : ℕ) : ℝ) ^ k) * (((n - a : ℕ) : ℝ) / (n : ℝ)) ^ k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
    simpa [mul_one] using h1.mul h2
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (a + 1)] with n hn
  have hna : ((n - a : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - a ≠ 0)
  rw [div_pow]
  field_simp [hna]

/-- Difference of binomial coefficients telescopes:
`((n.choose k - (n - a).choose k : ℕ) : ℝ) / (n : ℝ)^(k - 1) → a / ((k - 1).factorial : ℝ)`. -/
theorem tendsto_choose_sdiff_div_pow {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    Tendsto (fun n : ℕ ↦
      ((n.choose k - (n - a).choose k : ℕ) : ℝ) / (n : ℝ) ^ (k - 1))
      atTop (𝓝 ((a : ℝ) / ((k - 1).factorial : ℝ))) := by
  have hsum : Tendsto (fun n : ℕ ↦
      ∑ i ∈ Finset.range a, ((n - 1 - i).choose (k - 1) : ℝ) / (n : ℝ) ^ (k - 1))
      atTop (𝓝 ((a : ℝ) / ((k - 1).factorial : ℝ))) := by
    have hterm : ∀ i ∈ Finset.range a,
        Tendsto (fun n : ℕ ↦ ((n - 1 - i).choose (k - 1) : ℝ) / (n : ℝ) ^ (k - 1))
          atTop (𝓝 (1 / ((k - 1).factorial : ℝ))) := fun i _ ↦ by
      have h := tendsto_choose_sub_div_pow (k - 1) (1 + i)
      refine h.congr fun n ↦ ?_
      rw [Nat.sub_sub]
    have hs := tendsto_finsetSum (Finset.range a) hterm
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv] using hs
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (a + k + 1)] with n hn
  rw [← Finset.sum_div]
  congr 1
  have htele : ∀ r : ℕ, r ≤ a →
      (n.choose k - (n - r).choose k : ℕ) = ∑ i ∈ Finset.range r, (n - 1 - i).choose (k - 1) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ, ← ih']
      have hpas : (n - r).choose k = (n - 1 - r).choose (k - 1) + (n - 1 - r).choose k := by
        have h1 : n - r = (n - 1 - r) + 1 := by omega
        have h2 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [h1, h2]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← h2]
      have hle1 : (n - r).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n r)
      have hle2 : (n - (r + 1)).choose k ≤ (n - r).choose k :=
        Nat.choose_le_choose k (by omega)
      have hsub_eq : n - (r + 1) = n - 1 - r := by omega
      rw [hsub_eq] at hle2 ⊢
      omega
  rw [htele a le_rfl, Nat.cast_sum]

/-- Exact product formula for `N.choose (M - b) / N.choose M` when `b ≤ M ≤ N`. -/
private lemma choose_sub_div_choose_eq_prod {N M b : ℕ} (hb : b ≤ M) (hMN : M ≤ N) :
    ((N.choose (M - b) : ℝ) / (N.choose M : ℝ)) =
      ∏ j ∈ Finset.range b, ((M - j : ℕ) : ℝ) / ((N - M + 1 + j : ℕ) : ℝ) := by
  induction b with
  | zero =>
    have hpos : (0 : ℝ) < (N.choose M : ℝ) := by exact_mod_cast Nat.choose_pos hMN
    simp [div_self hpos.ne']
  | succ b ih =>
    have ih' := ih (by omega)
    rw [Finset.prod_range_succ, ← ih']
    have hstep_nat : N.choose (M - b) * (M - b) = N.choose (M - (b + 1)) * (N - M + 1 + b) := by
      have h1 : M - (b + 1) + 1 = M - b := by omega
      have h2 := Nat.choose_succ_right_eq N (M - (b + 1))
      have h3 : N - (M - (b + 1)) = N - M + 1 + b := by omega
      rw [h1, h3] at h2
      linarith
    have hstep : (N.choose (M - b) : ℝ) * ((M - b : ℕ) : ℝ) =
        (N.choose (M - (b + 1)) : ℝ) * ((N - M + 1 + b : ℕ) : ℝ) := by
      exact_mod_cast hstep_nat
    have hpos1 : (0 : ℝ) < (N.choose M : ℝ) := by exact_mod_cast Nat.choose_pos hMN
    have hpos2 : (0 : ℝ) < (N.choose (M - b) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : M - b ≤ N)
    have hpos3 : (0 : ℝ) < ((N - M + 1 + b : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N - M + 1 + b)
    have hrat : (N.choose (M - (b + 1)) : ℝ) / (N.choose (M - b) : ℝ) =
        ((M - b : ℕ) : ℝ) / ((N - M + 1 + b : ℕ) : ℝ) := by
      rw [div_eq_div_iff hpos2.ne' hpos3.ne']
      linarith
    rw [← hrat]
    field_simp [hpos1.ne', hpos2.ne']

/-- Exact product formula for `N'.choose M' / N.choose M'` when `M' ≤ N' ≤ N`. -/
private lemma choose_div_choose_same_right {N' N M' : ℕ} (hMN' : M' ≤ N') (hNN : N' ≤ N) :
    ((N'.choose M' : ℝ) / (N.choose M' : ℝ)) =
      ∏ j ∈ Finset.range M', ((N' - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) := by
  have h1 : (N'.choose M' : ℝ) * (M'.factorial : ℝ) =
      ∏ j ∈ Finset.range M', ((N' - j : ℕ) : ℝ) := by
    have hn : N'.choose M' * M'.factorial = N'.descFactorial M' := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    rw [← Nat.cast_mul, hn, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have h2 : (N.choose M' : ℝ) * (M'.factorial : ℝ) =
      ∏ j ∈ Finset.range M', ((N - j : ℕ) : ℝ) := by
    have hn : N.choose M' * M'.factorial = N.descFactorial M' := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    rw [← Nat.cast_mul, hn, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hf : (M'.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos M').ne'
  have hden : (N.choose M' : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hMN'.trans hNN)).ne'
  rw [Finset.prod_div_distrib, ← h1, ← h2]
  field_simp [hf, hden]

/-- Elementary inequality `exp (-(x / (1 - x))) ≤ 1 - x` for `0 ≤ x < 1`. -/
private lemma exp_neg_div_le_one_sub {x : ℝ} (hx1 : x < 1) :
    Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have hlog : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hrat : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [hpos.ne']; ring
  rw [hrat] at hlog
  have hle : -(x / (1 - x)) ≤ Real.log (1 - x) := by linarith
  calc Real.exp (-(x / (1 - x)))
      ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.mpr hle
    _ = 1 - x := Real.exp_log hpos

/-- **Unified hypergraph binomial-ratio limit** (used for both `k = 2` and `k ≥ 3`):
for `k ≥ 2`, `λ > 0`, and fixed `a, b : ℕ`, with `M n = ⌊λ n⌋`:
`(((n - a).choose k).choose (M n - b) / (n.choose k).choose (M n)) * n^((k - 1) * b)`
converges to `(k! * λ)^b * exp (-k * λ * a)`. -/
theorem tendsto_choose_ratio_hypergraph {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (a b : ℕ) :
    Tendsto (fun n : ℕ ↦
      (((n - a).choose k).choose (Nat.floor (lam * (n : ℝ)) - b) : ℝ) /
        ((n.choose k).choose (Nat.floor (lam * (n : ℝ))) : ℝ) *
        (n : ℝ) ^ ((k - 1) * b))
      atTop (𝓝 (((k.factorial : ℝ) * lam) ^ b * Real.exp (-(k : ℝ) * lam * (a : ℝ)))) := by
  have hk1 : 1 ≤ k := by omega
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk_fact : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    have hnat : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
    exact_mod_cast hnat
  -- Asymptotics of `M n / n → lam`.
  have hM_div : Tendsto (fun n : ℕ ↦ (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ)) atTop (𝓝 lam) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n : ℕ ↦ lam - 1 / (n : ℝ)) (h := fun _ ↦ lam) ?_ tendsto_const_nhds ?_ ?_
    · simpa [sub_zero] using
        tendsto_const_nhds.sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlt := Nat.sub_one_lt_floor (lam * (n : ℝ))
      rw [le_div_iff₀ hn_pos]
      have h1 : (lam - 1 / (n : ℝ)) * (n : ℝ) = lam * (n : ℝ) - 1 := by field_simp [hn_pos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [div_le_iff₀ hn_pos]
      exact Nat.floor_le (by positivity)
  have hM_div_pow : Tendsto (fun n : ℕ ↦ (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (k - 1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact (tendsto_pow_atTop (by omega : k - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ ↦
        ((Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ)) * ((1 : ℝ) / (n : ℝ) ^ (k - 1)))
        atTop (𝓝 0) := by simpa [mul_zero] using hM_div.mul hpow
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpow_eq : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    rw [hpow_eq]; ring
  -- Eventually `b ≤ M n ≤ (n - a).choose k ≤ n.choose k` and `D / (N - M') < 1/2`.
  have hev_dom : ∀ᶠ n : ℕ in atTop,
      a ≤ n ∧ b ≤ Nat.floor (lam * (n : ℝ)) ∧
      Nat.floor (lam * (n : ℝ)) < (n - a).choose k ∧
      (n - a).choose k ≤ n.choose k := by
    have hsub_tend : Tendsto (fun n : ℕ ↦
        (((n - a).choose k : ℝ) - (Nat.floor (lam * (n : ℝ)) : ℝ)) / (n : ℝ) ^ k)
        atTop (𝓝 (1 / (k.factorial : ℝ))) := by
      simpa [sub_div, sub_zero] using (tendsto_choose_sub_div_pow k a).sub hM_div_pow
    have hpos_ev := hsub_tend.eventually
      (Ioi_mem_nhds (by positivity : (0 : ℝ) < 1 / (k.factorial : ℝ)))
    have hM_ev := hM_div.eventually (Ioi_mem_nhds (by linarith : lam / 2 < lam))
    filter_upwards [eventually_ge_atTop (a + k + 1),
      eventually_ge_atTop (Nat.ceil ((2 * (b : ℝ)) / lam) + 1), hpos_ev, hM_ev] with
      n hna hnb hsub_pos hM_half
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (Nat.floor (lam * (n : ℝ)) : ℝ) < ((n - a).choose k : ℝ) := by
      have hnum : 0 < ((n - a).choose k : ℝ) - (Nat.floor (lam * (n : ℝ)) : ℝ) :=
        (div_pos_iff_of_pos_right (pow_pos hn_pos k)).mp hsub_pos
      linarith
    have h2 : (b : ℝ) ≤ (Nat.floor (lam * (n : ℝ)) : ℝ) := by
      have hceil_le : Nat.ceil ((2 * (b : ℝ)) / lam) ≤ n := by omega
      have hn_ge : (2 * (b : ℝ)) / lam ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
      have hM_gt : (lam / 2) * (n : ℝ) < (Nat.floor (lam * (n : ℝ)) : ℝ) :=
        (lt_div_iff₀ hn_pos).mp hM_half
      have hbn : (b : ℝ) ≤ (lam / 2) * (n : ℝ) := by
        have := (div_le_iff₀ hlam).mp hn_ge
        linarith
      linarith
    refine ⟨by omega, by exact_mod_cast h2, by exact_mod_cast h1,
      Nat.choose_le_choose k (Nat.sub_le n a)⟩
  -- Factor 1: `(N.choose (M - b) / N.choose M) * n^((k - 1) * b) → (k! * lam)^b`.
  have hFactor1 : Tendsto (fun n : ℕ ↦
      ((n.choose k).choose (Nat.floor (lam * (n : ℝ)) - b) : ℝ) /
        ((n.choose k).choose (Nat.floor (lam * (n : ℝ))) : ℝ) *
        (n : ℝ) ^ ((k - 1) * b))
      atTop (𝓝 (((k.factorial : ℝ) * lam) ^ b)) := by
    have hprod_tend : Tendsto (fun n : ℕ ↦
        ∏ j ∈ Finset.range b,
          (((Nat.floor (lam * (n : ℝ)) - j : ℕ) : ℝ) / (n : ℝ)) /
          (((n.choose k - Nat.floor (lam * (n : ℝ)) + 1 + j : ℕ) : ℝ) / (n : ℝ) ^ k))
        atTop (𝓝 (((k.factorial : ℝ) * lam) ^ b)) := by
      have hterm : ∀ j ∈ Finset.range b,
          Tendsto (fun n : ℕ ↦
            (((Nat.floor (lam * (n : ℝ)) - j : ℕ) : ℝ) / (n : ℝ)) /
            (((n.choose k - Nat.floor (lam * (n : ℝ)) + 1 + j : ℕ) : ℝ) / (n : ℝ) ^ k))
            atTop (𝓝 ((k.factorial : ℝ) * lam)) := by
        intro j _
        have hnum : Tendsto (fun n : ℕ ↦
            ((Nat.floor (lam * (n : ℝ)) - j : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 lam) := by
          have hsub : Tendsto (fun n : ℕ ↦
              (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ)) atTop (𝓝 lam) := by
            simpa [sub_zero] using
              hM_div.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          refine hsub.congr' ?_
          filter_upwards [hev_dom, eventually_ge_atTop 1] with n hdom _
          have hjM : j ≤ Nat.floor (lam * (n : ℝ)) := by
            have := Finset.mem_range.mp ‹j ∈ Finset.range b›; omega
          rw [Nat.cast_sub hjM, sub_div]
        have hden : Tendsto (fun n : ℕ ↦
            ((n.choose k - Nat.floor (lam * (n : ℝ)) + 1 + j : ℕ) : ℝ) / (n : ℝ) ^ k)
            atTop (𝓝 (1 / (k.factorial : ℝ))) := by
          have h1j : Tendsto (fun n : ℕ ↦ ((1 + j : ℕ) : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_pow_atTop (by omega : k ≠ 0)).comp tendsto_natCast_atTop_atTop)
          have hcomb : Tendsto (fun n : ℕ ↦
              (n.choose k : ℝ) / (n : ℝ) ^ k - (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ k +
                ((1 + j : ℕ) : ℝ) / (n : ℝ) ^ k)
              atTop (𝓝 (1 / (k.factorial : ℝ))) := by
            simpa [sub_zero, add_zero] using ((tendsto_choose_div_pow k).sub hM_div_pow).add h1j
          refine hcomb.congr' ?_
          filter_upwards [hev_dom] with n hdom
          have hMN : Nat.floor (lam * (n : ℝ)) ≤ n.choose k := hdom.2.2.1.le.trans hdom.2.2.2
          symm
          rw [add_assoc (n.choose k - _), Nat.cast_add, Nat.cast_sub hMN, add_div, sub_div]
        have hq := hnum.div hden (by positivity : 1 / (k.factorial : ℝ) ≠ 0)
        have heq : lam / (1 / (k.factorial : ℝ)) = (k.factorial : ℝ) * lam := by
          field_simp [hfact_pos.ne']
        rwa [heq] at hq
      simpa [Finset.prod_const, Finset.card_range] using tendsto_finsetProd (Finset.range b) hterm
    refine hprod_tend.congr' ?_
    filter_upwards [hev_dom, eventually_ge_atTop 1] with n hdom hn1
    have hMN : Nat.floor (lam * (n : ℝ)) ≤ n.choose k := hdom.2.2.1.le.trans hdom.2.2.2
    rw [choose_sub_div_choose_eq_prod hdom.2.1 hMN]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hpow_prod : (n : ℝ) ^ ((k - 1) * b) = ∏ _j ∈ Finset.range b, (n : ℝ) ^ (k - 1) := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul]
    rw [hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hnk : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk1]
    have hden_pos : (0 : ℝ) < ((n.choose k - Nat.floor (lam * (n : ℝ)) + 1 + j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n.choose k - Nat.floor (lam * (n : ℝ)) + 1 + j)
    rw [hnk]
    field_simp [hn_pos.ne', (pow_pos hn_pos (k - 1)).ne', hden_pos.ne']
  -- Factor 2: `(((n - a).choose k).choose (M - b) / (n.choose k).choose (M - b)) → exp (-k λ a)`.
  have hFactor2 : Tendsto (fun n : ℕ ↦
      (((n - a).choose k).choose (Nat.floor (lam * (n : ℝ)) - b) : ℝ) /
        ((n.choose k).choose (Nat.floor (lam * (n : ℝ)) - b) : ℝ))
      atTop (𝓝 (Real.exp (-(k : ℝ) * lam * (a : ℝ)))) := by
    have hM'_div : Tendsto (fun n : ℕ ↦
        ((Nat.floor (lam * (n : ℝ)) - b : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 lam) := by
      have hs : Tendsto (fun n : ℕ ↦
          (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) - (b : ℝ) / (n : ℝ)) atTop (𝓝 lam) := by
        simpa [sub_zero] using hM_div.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine hs.congr' ?_
      filter_upwards [hev_dom] with n hdom
      rw [Nat.cast_sub hdom.2.1, sub_div]
    have hN'_sub_M' : Tendsto (fun n : ℕ ↦
        (((n - a).choose k - (Nat.floor (lam * (n : ℝ)) - b) : ℕ) : ℝ) / (n : ℝ) ^ k)
        atTop (𝓝 (1 / (k.factorial : ℝ))) := by
      have hM'_pow : Tendsto (fun n : ℕ ↦
          ((Nat.floor (lam * (n : ℝ)) - b : ℕ) : ℝ) / (n : ℝ) ^ k) atTop (𝓝 0) := by
        have hle_b : ∀ᶠ n : ℕ in atTop,
            ((Nat.floor (lam * (n : ℝ)) - b : ℕ) : ℝ) / (n : ℝ) ^ k ≤
              (Nat.floor (lam * (n : ℝ)) : ℝ) / (n : ℝ) ^ k := by
          filter_upwards [eventually_ge_atTop 1] with n _
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le _ _
        exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hle_b hM_div_pow
      have hs : Tendsto (fun n : ℕ ↦
          ((n - a).choose k : ℝ) / (n : ℝ) ^ k -
            ((Nat.floor (lam * (n : ℝ)) - b : ℕ) : ℝ) / (n : ℝ) ^ k)
          atTop (𝓝 (1 / (k.factorial : ℝ))) := by
        simpa [sub_zero] using (tendsto_choose_sub_div_pow k a).sub hM'_pow
      refine hs.congr' ?_
      filter_upwards [hev_dom] with n hdom
      have hle : Nat.floor (lam * (n : ℝ)) - b ≤ (n - a).choose k := by omega
      rw [Nat.cast_sub hle, sub_div]
    have hlim_val : (lam * ((a : ℝ) / ((k - 1).factorial : ℝ))) / (1 / (k.factorial : ℝ)) =
        (k : ℝ) * lam * (a : ℝ) := by
      have hkm1_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (k - 1)
      rw [← hk_fact]
      field_simp [hkm1_pos.ne', (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < k).ne']
    have hexp_up : Tendsto (fun n : ℕ ↦
        Real.exp (-((((Nat.floor (lam * (n : ℝ)) - b : ℕ) : ℝ) *
          ((n.choose k - (n - a).choose k : ℕ) : ℝ)) / (n.choose k : ℝ))))
        atTop (𝓝 (Real.exp (-(k : ℝ) * lam * (a : ℝ)))) := by
      have harg : Tendsto (fun n : ℕ ↦
          (((Nat.floor (lam * (n : ℝ)) - b : ℕ) : ℝ) / (n : ℝ) *
            (((n.choose k - (n - a).choose k : ℕ) : ℝ) / (n : ℝ) ^ (k - 1))) /
          ((n.choose k : ℝ) / (n : ℝ) ^ k))
          atTop (𝓝 ((k : ℝ) * lam * (a : ℝ))) := by
        rw [← hlim_val]
        exact (hM'_div.mul (tendsto_choose_sdiff_div_pow hk1 a)).div
          (tendsto_choose_div_pow k) (by positivity)
      have harg_eq : Tendsto (fun n : ℕ ↦
          -((((Nat.floor (lam * (n : ℝ)) - b : ℕ) : ℝ) *
            ((n.choose k - (n - a).choose k : ℕ) : ℝ)) / (n.choose k : ℝ)))
          atTop (𝓝 (-(k : ℝ) * lam * (a : ℝ))) := by
        have hneg := harg.neg
        rw [show -((k : ℝ) * lam * (a : ℝ)) = -(k : ℝ) * lam * (a : ℝ) by ring] at hneg
        refine hneg.congr' ?_
        filter_upwards [hev_dom, eventually_ge_atTop 1] with n hdom hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnk : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk1]
        have hN_pos : (0 : ℝ) < (n.choose k : ℝ) := by
          exact_mod_cast (by omega : 0 < n.choose k)
        rw [hnk]
        field_simp [hn_pos.ne', (pow_pos hn_pos (k - 1)).ne', hN_pos.ne']
      exact Real.continuous_exp.continuousAt.tendsto.comp harg_eq
    have hexp_lo : Tendsto (fun n : ℕ ↦
        Real.exp (-((((Nat.floor (lam * (n : ℝ)) - b : ℕ) : ℝ) *
          ((n.choose k - (n - a).choose k : ℕ) : ℝ)) /
          (((n - a).choose k - (Nat.floor (lam * (n : ℝ)) - b) : ℕ) : ℝ))))
        atTop (𝓝 (Real.exp (-(k : ℝ) * lam * (a : ℝ)))) := by
      have harg : Tendsto (fun n : ℕ ↦
          (((Nat.floor (lam * (n : ℝ)) - b : ℕ) : ℝ) / (n : ℝ) *
            (((n.choose k - (n - a).choose k : ℕ) : ℝ) / (n : ℝ) ^ (k - 1))) /
          ((((n - a).choose k - (Nat.floor (lam * (n : ℝ)) - b) : ℕ) : ℝ) / (n : ℝ) ^ k))
          atTop (𝓝 ((k : ℝ) * lam * (a : ℝ))) := by
        rw [← hlim_val]
        exact (hM'_div.mul (tendsto_choose_sdiff_div_pow hk1 a)).div hN'_sub_M' (by positivity)
      have harg_eq : Tendsto (fun n : ℕ ↦
          -((((Nat.floor (lam * (n : ℝ)) - b : ℕ) : ℝ) *
            ((n.choose k - (n - a).choose k : ℕ) : ℝ)) /
            (((n - a).choose k - (Nat.floor (lam * (n : ℝ)) - b) : ℕ) : ℝ)))
          atTop (𝓝 (-(k : ℝ) * lam * (a : ℝ))) := by
        have hneg := harg.neg
        rw [show -((k : ℝ) * lam * (a : ℝ)) = -(k : ℝ) * lam * (a : ℝ) by ring] at hneg
        refine hneg.congr' ?_
        filter_upwards [hev_dom, eventually_ge_atTop 1] with n hdom hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnk : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk1]
        have hden_pos : (0 : ℝ) <
            (((n - a).choose k - (Nat.floor (lam * (n : ℝ)) - b) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < (n - a).choose k - (Nat.floor (lam * (n : ℝ)) - b))
        rw [hnk]
        field_simp [hn_pos.ne', (pow_pos hn_pos (k - 1)).ne', hden_pos.ne']
      exact Real.continuous_exp.continuousAt.tendsto.comp harg_eq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_lo hexp_up ?_ ?_
    · filter_upwards [hev_dom] with n hdom
      set M' := Nat.floor (lam * (n : ℝ)) - b
      set N := n.choose k
      set N' := (n - a).choose k
      set D := N - N'
      have hMN' : M' < N' := by omega
      have hNN : N' ≤ N := hdom.2.2.2
      rw [choose_div_choose_same_right hMN'.le hNN]
      have hN_sub_pos : (0 : ℝ) < ((N - M' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - M')
      have hN'_sub_pos : (0 : ℝ) < ((N' - M' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N' - M')
      set x : ℝ := (D : ℝ) / ((N - M' : ℕ) : ℝ)
      have hx1 : x < 1 := by
        dsimp only [x]
        rw [div_lt_one hN_sub_pos]
        exact_mod_cast (by omega : D < N - M')
      have h1mx : 1 - x = ((N' - M' : ℕ) : ℝ) / ((N - M' : ℕ) : ℝ) := by
        dsimp only [x]
        have hnat : D + (N' - M') = N - M' := by omega
        have hr : (D : ℝ) + ((N' - M' : ℕ) : ℝ) = ((N - M' : ℕ) : ℝ) := by exact_mod_cast hnat
        field_simp [hN_sub_pos.ne']; linarith
      have hrat_x : x / (1 - x) = (D : ℝ) / ((N' - M' : ℕ) : ℝ) := by
        rw [h1mx]; dsimp only [x]; field_simp [hN_sub_pos.ne', hN'_sub_pos.ne']
      have hstep_le : ∀ j ∈ Finset.range M',
          Real.exp (-(x / (1 - x))) ≤ ((N' - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) := by
        intro j hj
        have hjlt : j < M' := Finset.mem_range.mp hj
        have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - j)
        refine (exp_neg_div_le_one_sub hx1).trans ?_
        have hterm : ((N' - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) = 1 - (D : ℝ) / ((N - j : ℕ) : ℝ) := by
          have hnat : D + (N' - j) = N - j := by omega
          have hr : (D : ℝ) + ((N' - j : ℕ) : ℝ) = ((N - j : ℕ) : ℝ) := by exact_mod_cast hnat
          field_simp [hNj_pos.ne']; linarith
        rw [hterm]
        have hle_den : ((N - M' : ℕ) : ℝ) ≤ ((N - j : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N - M' ≤ N - j)
        have hdiv_le : (D : ℝ) / ((N - j : ℕ) : ℝ) ≤ x :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg D) hN_sub_pos hle_den
        linarith
      calc Real.exp (-(((M' : ℝ) * (D : ℝ)) / ((N' - M' : ℕ) : ℝ)))
          = (Real.exp (-(x / (1 - x)))) ^ M' := by
            rw [← Real.exp_nat_mul, hrat_x]; congr 1; ring
        _ = ∏ _j ∈ Finset.range M', Real.exp (-(x / (1 - x))) := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ j ∈ Finset.range M', ((N' - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hstep_le
    · filter_upwards [hev_dom] with n hdom
      set M' := Nat.floor (lam * (n : ℝ)) - b
      set N := n.choose k
      set N' := (n - a).choose k
      set D := N - N'
      have hMN' : M' < N' := by omega
      have hNN : N' ≤ N := hdom.2.2.2
      rw [choose_div_choose_same_right hMN'.le hNN]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hstep_le : ∀ j ∈ Finset.range M',
          ((N' - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) ≤ Real.exp (-((D : ℝ) / (N : ℝ))) := by
        intro j hj
        have hjlt : j < M' := Finset.mem_range.mp hj
        have hNj_pos : (0 : ℝ) < ((N - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - j)
        have hterm : ((N' - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) = 1 - (D : ℝ) / ((N - j : ℕ) : ℝ) := by
          have hnat : D + (N' - j) = N - j := by omega
          have hr : (D : ℝ) + ((N' - j : ℕ) : ℝ) = ((N - j : ℕ) : ℝ) := by exact_mod_cast hnat
          field_simp [hNj_pos.ne']; linarith
        rw [hterm]
        have hle_den : ((N - j : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N j
        have hdiv_ge : (D : ℝ) / (N : ℝ) ≤ (D : ℝ) / ((N - j : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg D) hNj_pos hle_den
        calc 1 - (D : ℝ) / ((N - j : ℕ) : ℝ)
            ≤ 1 - (D : ℝ) / (N : ℝ) := by linarith
          _ ≤ Real.exp (-((D : ℝ) / (N : ℝ))) := by
              have := Real.add_one_le_exp (-((D : ℝ) / (N : ℝ))); linarith
      calc ∏ j ∈ Finset.range M', ((N' - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)
          ≤ ∏ _j ∈ Finset.range M', Real.exp (-((D : ℝ) / (N : ℝ))) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hstep_le
        _ = (Real.exp (-((D : ℝ) / (N : ℝ)))) ^ M' := by rw [Finset.prod_const, Finset.card_range]
        _ = Real.exp (-(((M' : ℝ) * (D : ℝ)) / (N : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
  have hcomb := hFactor1.mul hFactor2
  refine hcomb.congr' ?_
  filter_upwards [hev_dom] with n hdom
  have hpos : (0 : ℝ) < ((n.choose k).choose (Nat.floor (lam * (n : ℝ)) - b) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : Nat.floor (lam * (n : ℝ)) - b ≤ n.choose k)
  field_simp [hpos.ne']

end BinomialRatioLimits

/-! ### Abel's binomial theorem and Cayley tree generating functions -/

section TreeGeneratingFunctions

/-- The `n`-th alternating binomial difference of `k^j` vanishes whenever `j < n`. -/
private lemma fin_diff_pow_eq_zero : ∀ (n j : ℕ), j < n →
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (k : ℝ) ^ j = 0 := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      have h := add_pow (-1 : ℝ) 1 (n + 1)
      have h0 : (-1 + 1 : ℝ) ^ (n + 1) = 0 := by simp
      rw [h0] at h
      simpa [mul_comm] using h.symm
    | succ j =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero j), mul_zero, add_zero]
      have hterm : ∀ m ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (m + 1) * ((n + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (j + 1) =
            -((n + 1 : ℝ)) * ((-1 : ℝ) ^ m * (n.choose m : ℝ) * ((m : ℝ) + 1) ^ j) := by
        intro m _
        have hch : ((n + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq n m).symm
        rw [pow_succ (-1 : ℝ) m, pow_succ (((m + 1 : ℕ) : ℝ)) j, Nat.cast_add, Nat.cast_one]
        calc (-1 : ℝ) ^ m * (-1) * ((n + 1).choose (m + 1) : ℝ) *
              (((m : ℝ) + 1) ^ j * ((m : ℝ) + 1))
            = -((-1 : ℝ) ^ m * (((n + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
                ((m : ℝ) + 1) ^ j) := by rw [Nat.cast_add, Nat.cast_one]; ring
          _ = -((-1 : ℝ) ^ m * (((n + 1 : ℕ) : ℝ) * (n.choose m : ℝ)) * ((m : ℝ) + 1) ^ j) := by
                rw [hch]
          _ = -((n + 1 : ℝ)) * ((-1 : ℝ) ^ m * (n.choose m : ℝ) * ((m : ℝ) + 1) ^ j) := by
                rw [Nat.cast_add, Nat.cast_one]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hinner : ∑ m ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ m * (n.choose m : ℝ) * ((m : ℝ) + 1) ^ j = 0 := by
        have hexp : ∀ m ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ m * (n.choose m : ℝ) * ((m : ℝ) + 1) ^ j =
            ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
              ((-1 : ℝ) ^ m * (n.choose m : ℝ) * (m : ℝ) ^ i) := fun m _ ↦ by
          rw [add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one]; ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [← Finset.mul_sum, ih i (by have := Finset.mem_range.mp hi; omega), mul_zero]
      rw [hinner, mul_zero]

/-- Alternating binomial difference of `(x + k)^{n - 1}` vanishes for all `n ≥ 1`. -/
private lemma fin_diff_add_pow_eq_zero {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (x + (k : ℝ)) ^ (n - 1) = 0 := by
  have hexp : ∀ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (n.choose k : ℝ) * (x + (k : ℝ)) ^ (n - 1) =
      ∑ j ∈ Finset.range n, ((n - 1).choose j : ℝ) * x ^ (n - 1 - j) *
        ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (k : ℝ) ^ j) := fun k _ ↦ by
    rw [add_comm x (k : ℝ), add_pow, show n - 1 + 1 = n by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [← Finset.mul_sum, fin_diff_pow_eq_zero n j (Finset.mem_range.mp hj), mul_zero]

/-- **Abel's binomial theorem**:
`y^n + ∑_{k=1}^n (n.choose k) * x * (x + k)^(k - 1) * (y - k)^(n - k) = (x + y)^n`. -/
theorem abel_binomial_identity (n : ℕ) (x y : ℝ) :
    y ^ n + ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (y - (k : ℝ)) ^ (n - k) =
      (x + y) ^ n := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    let g : ℝ → ℝ := fun t ↦
      t ^ (n + 1) +
        (∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (n + 1 - k)) -
        (x + t) ^ (n + 1)
    have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
        simpa using hasDerivAt_pow (n + 1) t
      have h2 : HasDerivAt (fun t : ℝ ↦ (x + t) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (x + t) ^ n) t := by
        have ha : HasDerivAt (fun t : ℝ ↦ x + t) 1 t := by
          simpa using (hasDerivAt_const t x).fun_add (hasDerivAt_id t)
        simpa using ha.fun_pow (n + 1)
      have hsum_d : HasDerivAt
          (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 (n + 1),
            ((n + 1).choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (n + 1 - k))
          (∑ k ∈ Finset.Icc 1 (n + 1),
            ((n + 1).choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) *
              (((n + 1 - k : ℕ) : ℝ) * (t - (k : ℝ)) ^ (n - k))) t := by
        refine HasDerivAt.fun_sum fun k hk ↦ ?_
        have hsub : HasDerivAt (fun t : ℝ ↦ t - (k : ℝ)) 1 t := by
          simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t (k : ℝ))
        have hpow_d : HasDerivAt (fun t : ℝ ↦ (t - (k : ℝ)) ^ (n + 1 - k))
            (((n + 1 - k : ℕ) : ℝ) * (t - (k : ℝ)) ^ (n - k)) t := by
          have hk_le : k ≤ n + 1 := (Finset.mem_Icc.mp hk).2
          by_cases hkeq : k = n + 1
          · subst hkeq; simp [hasDerivAt_const]
          · have hsub1 : n + 1 - k - 1 = n - k := by omega
            simpa [hsub1] using hsub.fun_pow (n + 1 - k)
        exact hpow_d.const_mul _
      have hg_d := (h1.fun_add hsum_d).fun_sub h2
      have hzero : ((n + 1 : ℕ) : ℝ) * t ^ n +
          (∑ k ∈ Finset.Icc 1 (n + 1),
            ((n + 1).choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) *
              (((n + 1 - k : ℕ) : ℝ) * (t - (k : ℝ)) ^ (n - k))) -
          ((n + 1 : ℕ) : ℝ) * (x + t) ^ n = 0 := by
        have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
        rw [hsplit, Finset.sum_insert hnot]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, zero_add]
        have hch : ∀ k ∈ Finset.Icc 1 n,
            ((n + 1).choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) *
              (((n + 1 - k : ℕ) : ℝ) * (t - (k : ℝ)) ^ (n - k)) =
            ((n + 1 : ℕ) : ℝ) *
              ((n.choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (n - k)) := by
          intro k hk
          have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
          have hnat : (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
            have hs2 : n - k + 1 = n + 1 - k := by omega
            have hsym1 : (n + 1).choose (n + 1 - k) = (n + 1).choose k :=
              Nat.choose_symm (by omega)
            have hsym2 : n.choose (n - k) = n.choose k := Nat.choose_symm hkn
            have h3 := Nat.add_one_mul_choose_eq n (n - k)
            rw [hs2, hsym1, hsym2] at h3
            linarith
          have hr : ((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ) =
              ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hnat
          calc ((n + 1).choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) *
                (((n + 1 - k : ℕ) : ℝ) * (t - (k : ℝ)) ^ (n - k))
              = (((n + 1).choose k : ℝ) * ((n + 1 - k : ℕ) : ℝ)) *
                  (x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (n - k)) := by ring
            _ = (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) *
                  (x * (x + (k : ℝ)) ^ (k - 1) * (t - (k : ℝ)) ^ (n - k)) := by rw [hr]
            _ = _ := by ring
        rw [Finset.sum_congr rfl hch, ← Finset.mul_sum]
        have := ih t
        nlinarith
      rwa [hzero] at hg_d
    have hconst : g y = g (-x) :=
      is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
        (fun t ↦ (hderiv t).deriv) y (-x)
    have hgx : g (-x) = 0 := by
      dsimp only [g]
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero n), sub_zero]
      have hfd := fin_diff_add_pow_eq_zero (n := n + 1) (Nat.succ_pos n) x
      rw [Finset.sum_range_succ'] at hfd
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, mul_one,
        add_zero, Nat.add_sub_cancel] at hfd
      have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * (-x - (k : ℝ)) ^ (n + 1 - k) =
          (-1 : ℝ) ^ (n + 1) * x *
            ((-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * (x + (k : ℝ)) ^ n) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n + 1 := (Finset.mem_Icc.mp hk).2
        have hneg : (-x - (k : ℝ)) ^ (n + 1 - k) =
            (-1 : ℝ) ^ (n + 1 - k) * (x + (k : ℝ)) ^ (n + 1 - k) := by
          rw [← mul_pow]; congr 1; ring
        have hpow_x : (x + (k : ℝ)) ^ (k - 1) * (x + (k : ℝ)) ^ (n + 1 - k) =
            (x + (k : ℝ)) ^ n := by rw [← pow_add]; congr 1; omega
        have hsign : (-1 : ℝ) ^ (n + 1 - k) = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ k := by
          have h1 : (-1 : ℝ) ^ (n + 1 - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (n + 1) := by
            rw [← pow_add, Nat.sub_add_cancel hkn]
          have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
            rw [← mul_pow]; norm_num
          calc (-1 : ℝ) ^ (n + 1 - k)
              = (-1 : ℝ) ^ (n + 1 - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [hsq, mul_one]
            _ = ((-1 : ℝ) ^ (n + 1 - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
            _ = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ k := by rw [h1]
        rw [hneg, hsign]
        calc ((n + 1).choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) *
              ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ k * (x + (k : ℝ)) ^ (n + 1 - k))
            = (-1 : ℝ) ^ (n + 1) * x *
                ((-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) *
                  ((x + (k : ℝ)) ^ (k - 1) * (x + (k : ℝ)) ^ (n + 1 - k))) := by ring
          _ = _ := by rw [hpow_x]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum_eq : ∑ k ∈ Finset.Icc 1 (n + 1),
            (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * (x + (k : ℝ)) ^ n =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℝ) * (x + ((k + 1 : ℕ) : ℝ)) ^ n := by
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun k₁ h1 k₂ h2 heq ↦ by
            have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun m hm ↦ ⟨m + 1,
            Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega), by omega⟩)
          (fun k hk ↦ by
            have h1 : k - 1 + 1 = k := by have := Finset.mem_Icc.mp hk; omega
            simp only [h1])
      rw [hsum_eq]
      have hneg_x : (-x) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * x * x ^ n := by
        rw [show -x = (-1 : ℝ) * x by ring, mul_pow, pow_succ']; ring
      rw [hneg_x, ← mul_add, add_comm (x ^ n)]
      have hfd' : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℝ) * (x + ((k + 1 : ℕ) : ℝ)) ^ n) +
          x ^ n = 0 := by simpa [one_mul] using hfd
      rw [hfd', mul_zero]
    have hgy : g y = 0 := hconst.trans hgx
    dsimp only [g] at hgy
    linarith

/-- **Abel-Cayley tree recurrence**: for every `n ≥ 1`,
`n^n = n^(n - 1) + ∑_{k=1}^{n-1} (n.choose k) * k^(k - 1) * (n - k)^(n - k)`. -/
theorem abel_tree_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) +
      ∑ k ∈ Finset.Ico 1 n,
        (n.choose k : ℝ) * (k : ℝ) ^ (k - 1) * ((n - k : ℕ) : ℝ) ^ (n - k) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ (x + (n : ℝ)) ^ n)
      ((n : ℝ) * (0 + (n : ℝ)) ^ (n - 1)) 0 := by
    have ha : HasDerivAt (fun x : ℝ ↦ x + (n : ℝ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_add (hasDerivAt_const 0 (n : ℝ))
    simpa using ha.fun_pow n
  have hlimL : Tendsto (fun x : ℝ ↦ ((x + (n : ℝ)) ^ n - (n : ℝ) ^ n) / x)
      (𝓝[≠] 0) (𝓝 ((n : ℝ) ^ n)) := by
    have hs := hderiv.tendsto_slope_zero
    have hval : (n : ℝ) * (0 + (n : ℝ)) ^ (n - 1) = (n : ℝ) ^ n := by
      rw [zero_add, ← pow_succ', Nat.sub_add_cancel hn]
    rw [hval] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [smul_eq_mul, div_eq_inv_mul]
  have hcontR : Continuous (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℝ) * (x + (k : ℝ)) ^ (k - 1) * ((n : ℝ) - (k : ℝ)) ^ (n - k)) := by
    fun_prop
  have hlimR : Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℝ) * (x + (k : ℝ)) ^ (k - 1) * ((n : ℝ) - (k : ℝ)) ^ (n - k))
      (𝓝[≠] 0) (𝓝 (∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℝ) * (0 + (k : ℝ)) ^ (k - 1) * ((n : ℝ) - (k : ℝ)) ^ (n - k))) :=
    hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq_fn : ∀ x : ℝ, x ≠ 0 →
      ((x + (n : ℝ)) ^ n - (n : ℝ) ^ n) / x =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (x + (k : ℝ)) ^ (k - 1) * ((n : ℝ) - (k : ℝ)) ^ (n - k) := by
    intro x hx
    have hab := abel_binomial_identity n x (n : ℝ)
    rw [div_eq_iff hx, Finset.sum_mul]
    have hmul : ∀ k ∈ Finset.Icc 1 n,
        (n.choose k : ℝ) * (x + (k : ℝ)) ^ (k - 1) * ((n : ℝ) - (k : ℝ)) ^ (n - k) * x =
        (n.choose k : ℝ) * x * (x + (k : ℝ)) ^ (k - 1) * ((n : ℝ) - (k : ℝ)) ^ (n - k) :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hmul]
    linarith
  have hlimL' : Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℝ) * (x + (k : ℝ)) ^ (k - 1) * ((n : ℝ) - (k : ℝ)) ^ (n - k))
      (𝓝[≠] 0) (𝓝 ((n : ℝ) ^ n)) :=
    hlimL.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; exact heq_fn x hx)
  have heq : (n : ℝ) ^ n = ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℝ) * (0 + (k : ℝ)) ^ (k - 1) * ((n : ℝ) - (k : ℝ)) ^ (n - k) :=
    tendsto_nhds_unique hlimL' hlimR
  have hsplit : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot : n ∉ Finset.Ico 1 n := by simp
  rw [hsplit, Finset.sum_insert hnot] at heq
  simp only [Nat.choose_self, Nat.cast_one, one_mul, zero_add, Nat.sub_self, pow_zero,
    mul_one] at heq
  rw [heq]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Ico.mp hk).2.le
  rw [Nat.cast_sub hkn]

/-- Summability of the rooted tree series `∑_{s≥1} s^{s-1} / s! * z^s` and its derivative series
`∑_{s≥1} s^s / s! * z^{s-1}` for `|z| < exp (-1)`. -/
private lemma summable_tree_series_aux {z : ℝ} (hz : |z| < Real.exp (-1)) :
    Summable (fun s : ℕ ↦ ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) * z ^ (s + 1)) ∧
    Summable (fun s : ℕ ↦ ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * z ^ (s + 1)) := by
  have hr_lt : Real.exp 1 * |z| < 1 := by
    have h1 : Real.exp 1 * |z| < Real.exp 1 * Real.exp (-1) :=
      mul_lt_mul_of_pos_left hz (Real.exp_pos 1)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  have hst : ∀ s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * |z| ^ (s + 1) ≤
      (Real.exp 1 * |z|) ^ (s + 1) := by
    intro s
    have hfac := Stirling.le_factorial_stirling (s + 1)
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((s + 1 : ℕ) : ℝ)) := by
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi * ((s + 1 : ℕ) : ℝ) := by
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
        nlinarith
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * Real.pi * ((s + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt h2pi
    have hpow_ge : (((s + 1 : ℕ) : ℝ) / Real.exp 1) ^ (s + 1) ≤ ((s + 1).factorial : ℝ) := by
      have hpos : 0 ≤ (((s + 1 : ℕ) : ℝ) / Real.exp 1) ^ (s + 1) := by positivity
      calc (((s + 1 : ℕ) : ℝ) / Real.exp 1) ^ (s + 1)
          = 1 * (((s + 1 : ℕ) : ℝ) / Real.exp 1) ^ (s + 1) := (one_mul _).symm
        _ ≤ Real.sqrt (2 * Real.pi * ((s + 1 : ℕ) : ℝ)) *
              (((s + 1 : ℕ) : ℝ) / Real.exp 1) ^ (s + 1) :=
            mul_le_mul_of_nonneg_right hsqrt hpos
        _ ≤ ((s + 1).factorial : ℝ) := hfac
    have hfac_pos : (0 : ℝ) < ((s + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (s + 1)
    have hratio : ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) ≤ (Real.exp 1) ^ (s + 1) := by
      rw [div_le_iff₀ hfac_pos]
      have h1 : (s + 1 : ℝ) ^ (s + 1) =
          (Real.exp 1) ^ (s + 1) * (((s + 1 : ℕ) : ℝ) / Real.exp 1) ^ (s + 1) := by
        rw [div_pow, Nat.cast_add, Nat.cast_one]
        field_simp [(pow_pos (Real.exp_pos 1) (s + 1)).ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hratio (pow_nonneg (abs_nonneg z) _)
  have hgeom : Summable (fun s : ℕ ↦ (Real.exp 1 * |z|) ^ (s + 1)) := by
    have h := summable_geometric_of_lt_one (by positivity) hr_lt
    simpa [pow_succ'] using h.mul_left (Real.exp 1 * |z|)
  have h2 : Summable
      (fun s : ℕ ↦ ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * z ^ (s + 1)) := by
    refine Summable.of_norm_bounded hgeom fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    exact hst s
  have h1 : Summable (fun s : ℕ ↦ ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) * z ^ (s + 1)) := by
    refine Summable.of_norm_bounded hgeom fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    have hle : ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) ≤
        ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [pow_succ]
      have : (1 : ℝ) ≤ (s + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
      nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ s + 1) s]
    exact (mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg z) _)).trans (hst s)
  exact ⟨h1, h2⟩

/-- Derivative of `u ↦ u * exp (-u)` at `x`. -/
private lemma hasDerivAt_xe (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u)) ((1 - x) * Real.exp (-x)) x := by
  have h1 := (hasDerivAt_id x).fun_mul (((hasDerivAt_id x).fun_neg).exp)
  have hval : 1 * Real.exp (-x) + x * (Real.exp (-x) * -1) = (1 - x) * Real.exp (-x) := by ring
  simpa only [id_eq, hval] using h1

/-- `u ↦ u * exp (-u)` is strictly increasing on `[0, 1]`. -/
private lemma strictMonoOn_xe : StrictMonoOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_xe x).deriv]
  exact mul_pos (by linarith [hx.2]) (Real.exp_pos (-x))

/-- `u ↦ u * exp (-u)` is strictly decreasing on `[1, ∞)`. -/
private lemma strictAntiOn_xe : StrictAntiOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) (by fun_prop) fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [(hasDerivAt_xe x).deriv]
  exact mul_neg_of_neg_of_pos (by linarith [Set.mem_Ioi.mp hx]) (Real.exp_pos (-x))

/-- Rooted tree generating function `T(z) = ∑_{s≥1} s^{s-1} / s! * z^s`. -/
noncomputable def rootedTreeGF (z : ℝ) : ℝ :=
  ∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) * z ^ (s + 1)

/-- Unrooted tree generating function `F(z) = ∑_{s≥1} s^{s-2} / s! * z^s`. -/
noncomputable def unrootedTreeGF (z : ℝ) : ℝ :=
  ∑' s : ℕ, ((s + 1 : ℝ) ^ (s - 1) / ((s + 1).factorial : ℝ)) * z ^ (s + 1)

/-- Termwise derivative of `∑' s, c s * z ^ (s + 1)` on `(-exp(-1), exp(-1))`. -/
private lemma hasDerivAt_powerSeries_succ {c : ℕ → ℝ} (hc_nn : ∀ s, 0 ≤ c s) {z : ℝ}
    (hz : |z| < Real.exp (-1))
    (hsum : ∀ r : ℝ, 0 < r → r < Real.exp (-1) →
      Summable (fun s : ℕ ↦ c s * ((s + 1 : ℕ) : ℝ) * r ^ s)) :
    HasDerivAt (fun x : ℝ ↦ ∑' s : ℕ, c s * x ^ (s + 1))
      (∑' s : ℕ, c s * ((s + 1 : ℕ) : ℝ) * z ^ s) z := by
  set r : ℝ := (|z| + Real.exp (-1)) / 2
  have hzr : |z| < r := by dsimp only [r]; linarith
  have hre : r < Real.exp (-1) := by dsimp only [r]; linarith
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg z) hzr
  exact hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) r)
    (g := fun s x ↦ c s * x ^ (s + 1)) (g' := fun s x ↦ c s * ((s + 1 : ℕ) : ℝ) * x ^ s)
    (u := fun s ↦ c s * ((s + 1 : ℕ) : ℝ) * r ^ s)
    (hsum r hr0 hre) Metric.isOpen_ball (convex_ball 0 r).isPreconnected
    (fun s x _ ↦ by have hp := (hasDerivAt_pow (s + 1) x).const_mul (c s); rwa [← mul_assoc] at hp)
    (fun s x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hc_nn s) (Nat.cast_nonneg _)),
        abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx.le s)
        (mul_nonneg (hc_nn s) (Nat.cast_nonneg _)))
    (y₀ := 0) (Metric.mem_ball_self hr0)
    (by have : (fun s : ℕ ↦ c s * (0 : ℝ) ^ (s + 1)) = 0 := by ext s; simp
        rw [this]; exact summable_zero)
    (y := z) (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hzr)

/-- Termwise derivative of `rootedTreeGF` on `(-exp(-1), exp(-1))`. -/
private lemma hasDerivAt_rootedTreeGF {z : ℝ} (hz : |z| < Real.exp (-1)) :
    HasDerivAt rootedTreeGF
      (∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * z ^ s) z := by
  have h := hasDerivAt_powerSeries_succ (c := fun s ↦ (s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ))
    (fun _ ↦ by positivity) hz fun r hr0 hre ↦ by
      have h2 := ((summable_tree_series_aux (z := r) (by rwa [abs_of_pos hr0])).2).div_const r
      refine h2.congr fun s ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, pow_succ, pow_succ]; field_simp [hr0.ne']
  have hts : (∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) *
      ((s + 1 : ℕ) : ℝ) * z ^ s) =
      ∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * z ^ s :=
    tsum_congr fun s ↦ by rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
  rwa [hts] at h

/-- Functional differential equation `z * T'(z) * (1 - T(z)) = T(z)` on `(-exp(-1), exp(-1))`. -/
private lemma rootedTreeGF_ode {z : ℝ} (hz : |z| < Real.exp (-1)) :
    (∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * z ^ (s + 1)) *
      (1 - rootedTreeGF z) = rootedTreeGF z := by
  have ⟨hsumT, hsumD⟩ := summable_tree_series_aux hz
  -- Rewrite as `D(z) - T(z) = D(z) * T(z)` where `D(z) = z * T'(z)`.
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ((n : ℝ) ^ n / (n.factorial : ℝ)) * z ^ n
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ((n : ℝ) ^ (n - 1) / (n.factorial : ℝ)) * z ^ n
  have ha_sum : Summable a := by
    rw [← summable_nat_add_iff 1]
    refine hsumD.congr fun s ↦ ?_
    simp [a]
  have hb_sum : Summable b := by
    rw [← summable_nat_add_iff 1]
    refine hsumT.congr fun s ↦ ?_
    simp [b]
  have ha_tsum : ∑' n, a n =
      ∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * z ^ (s + 1) := by
    rw [ha_sum.tsum_eq_zero_add]
    simp [a]
  have hb_tsum : ∑' n, b n = rootedTreeGF z := by
    rw [hb_sum.tsum_eq_zero_add]
    simp [b, rootedTreeGF]
  have hprod : (∑' n, a n) * (∑' n, b n) =
      ∑' n, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_sum.norm hb_sum.norm
  have hcoeff : ∀ n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 = a n - b n := by
    intro n
    cases n with
    | zero => simp [a, b]
    | succ m =>
      set N := m + 1
      have hN1 : 1 ≤ N := Nat.succ_pos m
      have hsum_ico : ∑ p ∈ Finset.antidiagonal N, a p.1 * b p.2 =
          ∑ k ∈ Finset.Ico 1 N,
            (((N - k : ℕ) : ℝ) ^ (N - k) / ((N - k).factorial : ℝ)) *
            ((k : ℝ) ^ (k - 1) / (k.factorial : ℝ)) * z ^ N := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ a i * b j) N]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [a, b, ↓reduceIte, zero_mul, mul_zero, add_zero, Nat.sub_self]
        refine Finset.sum_bij (fun j _ ↦ N - (j + 1))
          (fun j hj ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hj; omega))
          (fun j₁ h1 j₂ h2 heq ↦ by
            have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
          (fun k hk ↦ ⟨N - k - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
            by have := Finset.mem_Ico.mp hk; omega⟩)
          (fun j hj ↦ ?_)
        have hjlt : j < m := Finset.mem_range.mp hj
        have hne1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
        have hne2 : N - (j + 1) ≠ 0 := by omega
        have hsub : N - (N - (j + 1)) = j + 1 := by omega
        simp only [hne1, hne2, ↓reduceIte, hsub]
        have hpow : z ^ (j + 1) * z ^ (N - (j + 1)) = z ^ N := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        calc (((j + 1 : ℕ) : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) * z ^ (j + 1)) *
              (((N - (j + 1) : ℕ) : ℝ) ^ (N - (j + 1) - 1) / ((N - (j + 1)).factorial : ℝ) *
                z ^ (N - (j + 1)))
            = (((j + 1 : ℕ) : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
                (((N - (j + 1) : ℕ) : ℝ) ^ (N - (j + 1) - 1) / ((N - (j + 1)).factorial : ℝ)) *
                (z ^ (j + 1) * z ^ (N - (j + 1))) := by ring
          _ = _ := by rw [hpow]
      rw [hsum_ico]
      have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
      have hterm_ch : ∀ k ∈ Finset.Ico 1 N,
          (((N - k : ℕ) : ℝ) ^ (N - k) / ((N - k).factorial : ℝ)) *
            ((k : ℝ) ^ (k - 1) / (k.factorial : ℝ)) * z ^ N =
          ((N.choose k : ℝ) * (k : ℝ) ^ (k - 1) * ((N - k : ℕ) : ℝ) ^ (N - k)) /
            (N.factorial : ℝ) * z ^ N := by
        intro k hk
        have hkn : k ≤ N := (Finset.mem_Ico.mp hk).2.le
        have hch : (N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) =
            (N.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
        have hf1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have hf2 : ((N - k).factorial : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.factorial_pos (N - k)).ne'
        have hch_ne : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
        rw [← hch]; field_simp [hf1, hf2, hch_ne]
      rw [Finset.sum_congr rfl hterm_ch, ← Finset.sum_mul, ← Finset.sum_div]
      have hrec := abel_tree_recurrence hN1
      have hdiff : ∑ k ∈ Finset.Ico 1 N,
          (N.choose k : ℝ) * (k : ℝ) ^ (k - 1) * ((N - k : ℕ) : ℝ) ^ (N - k) =
          (N : ℝ) ^ N - (N : ℝ) ^ (N - 1) := by linarith
      rw [hdiff]
      have hNne : N ≠ 0 := Nat.succ_ne_zero m
      simp only [a, b, hNne, ↓reduceIte]
      ring
  have hsub_tsum : ∑' n, (a n - b n) = (∑' n, a n) - (∑' n, b n) := ha_sum.tsum_sub hb_sum
  simp_rw [hcoeff] at hprod
  rw [hsub_tsum, ha_tsum, hb_tsum] at hprod
  linarith

/-- **Lambert W / Cayley rooted tree identity**: for `t ∈ [0, 1)`,
`∑' s : ℕ, ((s + 1)^s / (s + 1)!) * (t * exp (-t))^(s + 1) = t`. -/
theorem tsum_tree_rooted {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    rootedTreeGF (t * Real.exp (-t)) = t := by
  -- First prove `T(z) * exp (-T(z)) = z` for all `z ∈ [0, exp(-1))`.
  have hlambert : ∀ z : ℝ, 0 ≤ z → z < Real.exp (-1) →
      rootedTreeGF z * Real.exp (-rootedTreeGF z) = z := by
    intro z hz0 hze
    by_cases hz_eq : z = 0
    · subst hz_eq
      have hT0 : rootedTreeGF 0 = 0 := by simp [rootedTreeGF]
      simp [hT0]
    · have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz_eq)
      let g : ℝ → ℝ := fun x ↦ rootedTreeGF x * Real.exp (-rootedTreeGF x) / x
      have hderiv_g : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), HasDerivAt g 0 x := by
        intro x hx
        have hxa : |x| < Real.exp (-1) := by rw [abs_of_pos hx.1]; exact hx.2
        have hT := hasDerivAt_rootedTreeGF hxa
        have hE : HasDerivAt (fun u ↦ Real.exp (-rootedTreeGF u))
            (Real.exp (-rootedTreeGF x) * -(∑' s : ℕ,
              ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * x ^ s)) x :=
          (hT.fun_neg).exp
        have hnum := hT.fun_mul hE
        have hq := hnum.fun_div (hasDerivAt_id x) hx.1.ne'
        have hode := rootedTreeGF_ode hxa
        have hmul_tsum :
            x * (∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * x ^ s) =
            ∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * x ^ (s + 1) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun s ↦ by rw [pow_succ]; ring
        have hzero :
            (((∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * x ^ s) *
                Real.exp (-rootedTreeGF x) +
              rootedTreeGF x * (Real.exp (-rootedTreeGF x) *
                -(∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * x ^ s))) * x -
              rootedTreeGF x * Real.exp (-rootedTreeGF x) * 1) / x ^ 2 = 0 := by
          have htop : ((∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * x ^ s) *
                Real.exp (-rootedTreeGF x) +
              rootedTreeGF x * (Real.exp (-rootedTreeGF x) *
                -(∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * x ^ s))) * x -
              rootedTreeGF x * Real.exp (-rootedTreeGF x) * 1 =
              Real.exp (-rootedTreeGF x) *
                ((x * (∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * x ^ s)) *
                  (1 - rootedTreeGF x) - rootedTreeGF x) := by ring
          rw [htop, hmul_tsum, hode, sub_self, mul_zero, zero_div]
        simpa only [id_eq, hzero] using hq
      -- `g` is constant on `(0, exp(-1))`.
      have hconst : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.exp (-1)), g x = g z := fun x hx ↦
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun u hu ↦ (hderiv_g u hu).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ (hderiv_g u hu).deriv) hx ⟨hz_pos, hze⟩
      -- As `x → 0⁺`, `g x → 1` because `T'(0) = 1` and `T(0) = 0`.
      have hT0_d := hasDerivAt_rootedTreeGF (z := 0) (by simp [Real.exp_pos])
      have hT0_val : rootedTreeGF 0 = 0 := by simp [rootedTreeGF]
      have hT0_dval :
          (∑' s : ℕ, ((s + 1 : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) * (0 : ℝ) ^ s) = 1 := by
        rw [tsum_eq_single 0 (fun s hs ↦ by simp [zero_pow hs])]
        simp
      rw [hT0_dval] at hT0_d
      have hslope : Tendsto (fun x : ℝ ↦ rootedTreeGF x / x) (𝓝[>] 0) (𝓝 1) := by
        have hs := hT0_d.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
        refine hs.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x _
        simp [hT0_val, smul_eq_mul, div_eq_inv_mul]
      have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (-rootedTreeGF x)) (𝓝[>] 0) (𝓝 1) := by
        have hcontT : ContinuousAt rootedTreeGF 0 := hT0_d.continuousAt
        have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-rootedTreeGF x)) (𝓝 0)
            (𝓝 (Real.exp (-rootedTreeGF 0))) :=
          (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hcontT
        rw [hT0_val, neg_zero, Real.exp_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 1) := by
        have hmul := hslope.mul hexp_lim
        rw [mul_one] at hmul
        refine hmul.congr fun x ↦ by dsimp only [g]; ring
      have hg_const_lim : Tendsto g (𝓝[>] 0) (𝓝 (g z)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with x hx
        exact (hconst x hx).symm
      have hgz : g z = 1 := tendsto_nhds_unique hg_const_lim hg_lim
      dsimp only [g] at hgz
      exact (div_eq_one_iff_eq hz_pos.ne').mp hgz
  have hz_lt : t * Real.exp (-t) < Real.exp (-1) := by
    have hlt := strictMonoOn_xe ⟨ht0, ht1.le⟩ ⟨by norm_num, le_rfl⟩ ht1
    simpa using hlt
  have hT_eq := hlambert (t * Real.exp (-t)) (by positivity) hz_lt
  have hT_lt1 : rootedTreeGF (t * Real.exp (-t)) < 1 := by
    by_contra hge
    push Not at hge
    have hcont : ContinuousOn rootedTreeGF (Set.Icc 0 (t * Real.exp (-t))) := fun x hx ↦ by
      have hxa : |x| < Real.exp (-1) := by
        rw [abs_of_nonneg hx.1]; exact hx.2.trans_lt hz_lt
      exact (hasDerivAt_rootedTreeGF hxa).continuousAt.continuousWithinAt
    have hT0 : rootedTreeGF 0 = 0 := by simp [rootedTreeGF]
    have h1_mem : (1 : ℝ) ∈ Set.Icc (rootedTreeGF 0) (rootedTreeGF (t * Real.exp (-t))) := by
      rw [hT0]; exact ⟨by norm_num, hge⟩
    obtain ⟨c, hc, hTc⟩ :=
      intermediate_value_Icc (by positivity : (0 : ℝ) ≤ t * Real.exp (-t)) hcont h1_mem
    have hce : c < Real.exp (-1) := hc.2.trans_lt hz_lt
    have hlam_c := hlambert c hc.1 hce
    rw [hTc, one_mul] at hlam_c
    linarith
  have hT_nn : 0 ≤ rootedTreeGF (t * Real.exp (-t)) := by
    refine tsum_nonneg fun s ↦ by positivity
  exact strictMonoOn_xe.injOn ⟨hT_nn, hT_lt1.le⟩ ⟨ht0, ht1.le⟩ hT_eq

/-- **Cayley unrooted tree identity**: for `t ∈ [0, 1)`,
`∑' s : ℕ, ((s + 1)^(s - 1) / (s + 1)!) * (t * exp (-t))^(s + 1) = t - t^2 / 2`. -/
theorem tsum_tree_unrooted {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    unrootedTreeGF (t * Real.exp (-t)) = t - t ^ 2 / 2 := by
  have hderiv_F : ∀ z : ℝ, |z| < Real.exp (-1) →
      HasDerivAt unrootedTreeGF
        (∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) * z ^ s) z := by
    intro z hz
    have h := hasDerivAt_powerSeries_succ
      (c := fun s ↦ (s + 1 : ℝ) ^ (s - 1) / ((s + 1).factorial : ℝ))
      (fun _ ↦ by positivity) hz fun r hr0 hre ↦ by
        have h1 := ((summable_tree_series_aux (z := r) (by rwa [abs_of_pos hr0])).1).div_const r
        refine h1.congr fun s ↦ ?_
        cases s with
        | zero => simp [hr0.ne']
        | succ s' =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
          field_simp [hr0.ne']
    have hts : (∑' s : ℕ, ((s + 1 : ℝ) ^ (s - 1) / ((s + 1).factorial : ℝ)) *
        ((s + 1 : ℕ) : ℝ) * z ^ s) =
        ∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) * z ^ s :=
      tsum_congr fun s ↦ by
        cases s with
        | zero => simp
        | succ s' => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring
    rwa [hts] at h
  let h : ℝ → ℝ := fun u ↦ unrootedTreeGF (u * Real.exp (-u)) - (u - u ^ 2 / 2)
  have hderiv_h : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt h 0 u := by
    intro u hu
    have hu1 : u < 1 := hu.2.trans_lt ht1
    have hzu : u * Real.exp (-u) < Real.exp (-1) := by
      simpa using strictMonoOn_xe ⟨hu.1, hu1.le⟩ ⟨by norm_num, le_rfl⟩ hu1
    have hza : |u * Real.exp (-u)| < Real.exp (-1) := by
      rw [abs_of_nonneg (mul_nonneg hu.1 (Real.exp_pos _).le)]; exact hzu
    have hF := hderiv_F (u * Real.exp (-u)) hza
    have hcomp := hF.comp u (hasDerivAt_xe u)
    have hpoly : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - u) u := by
      have h1 := (hasDerivAt_id u).fun_sub ((hasDerivAt_pow 2 u).div_const 2)
      have hv : (1 : ℝ) - ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 = 1 - u := by norm_num
      simpa only [id_eq, hv] using h1
    have hsub := hcomp.fun_sub hpoly
    have hval : (∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) *
          (u * Real.exp (-u)) ^ s) * ((1 - u) * Real.exp (-u)) - (1 - u) = 0 := by
      by_cases hu0 : u = 0
      · subst hu0
        have hs0 : (∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) * (0 : ℝ) ^ s) = 1 := by
          rw [tsum_eq_single 0 (fun s hs ↦ by simp [zero_pow hs])]; simp
        simp [hs0]
      · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
        have hmul : (u * Real.exp (-u)) *
            (∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) * (u * Real.exp (-u)) ^ s) =
            rootedTreeGF (u * Real.exp (-u)) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun s ↦ by rw [pow_succ]; ring
        rw [tsum_tree_rooted hu.1 hu1] at hmul
        have hsum_eq : (∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) *
              (u * Real.exp (-u)) ^ s) * Real.exp (-u) = 1 := by
          have h1 : u * ((∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) *
              (u * Real.exp (-u)) ^ s) * Real.exp (-u)) = u := by
            calc _ = (u * Real.exp (-u)) * (∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) *
                    (u * Real.exp (-u)) ^ s) := by ring
              _ = u := hmul
          exact mul_left_cancel₀ hu_pos.ne' (by linarith)
        calc (∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) *
              (u * Real.exp (-u)) ^ s) * ((1 - u) * Real.exp (-u)) - (1 - u)
            = ((∑' s : ℕ, ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) *
                (u * Real.exp (-u)) ^ s) * Real.exp (-u)) * (1 - u) - (1 - u) := by ring
          _ = 1 * (1 - u) - (1 - u) := by rw [hsum_eq]
          _ = 0 := by ring
    rwa [hval] at hsub
  have hconst : h t = h 0 := by
    by_cases ht_eq : t = 0
    · rw [ht_eq]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
      have hmid : t / 2 ∈ Set.Ioo (0 : ℝ) t := ⟨by linarith, by linarith⟩
      have hioo : ∀ x ∈ Set.Ioo (0 : ℝ) t, h x = h (t / 2) := fun x hx ↦
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun u hu ↦ (hderiv_h u ⟨hu.1.le, hu.2.le⟩).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ (hderiv_h u ⟨hu.1.le, hu.2.le⟩).deriv) hx hmid
      have h1 : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) :=
        (hderiv_h 0 ⟨le_rfl, ht0⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h0_eq : h 0 = h (t / 2) := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT ht_pos] with x hx; exact (hioo x hx).symm))
      have h2 : Tendsto h (𝓝[<] t) (𝓝 (h t)) :=
        (hderiv_h t ⟨ht0, le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht_eq' : h t = h (t / 2) := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsLT ht_pos] with x hx; exact (hioo x hx).symm))
      exact ht_eq'.trans h0_eq.symm
  have h0 : h 0 = 0 := by simp [h, unrootedTreeGF]
  rw [h0] at hconst; dsimp only [h] at hconst; linarith

/-- Expected tree-component density `μ_s(λ) = s^(s - 2) / s! * (2λ)^(s - 1) * e^(-2λs)`
for `s ≥ 1`. -/
noncomputable def treeCompDensity (lam : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0
  else ((s : ℝ) ^ (s - 2) / (s.factorial : ℝ)) * (2 * lam) ^ (s - 1) *
    Real.exp (-(2 * lam * (s : ℝ)))

theorem treeCompDensity_of_ne_zero {lam : ℝ} {s : ℕ} (hs : s ≠ 0) :
    treeCompDensity lam s = ((s : ℝ) ^ (s - 2) / (s.factorial : ℝ)) * (2 * lam) ^ (s - 1) *
      Real.exp (-(2 * lam * (s : ℝ))) := by
  dsimp only [treeCompDensity]; simp only [hs, ↓reduceIte]

/-- **Subcritical edge-fraction exhaustion (`λ ∈ (0, 1/2)`)**:
for every `ε > 0`, there exists `K : ℕ` such that the finite sum of `(s - 1) * μ_s(λ) / λ` over
`1 ≤ s ≤ K` exceeds `1 - ε`. -/
theorem subcritical_tree_edge_fraction {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 - ε < (1 / lam) *
      ∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) * treeCompDensity lam s := by
  set t : ℝ := 2 * lam
  have ht0 : 0 < t := by dsimp only [t]; linarith
  have ht1 : t < 1 := by dsimp only [t]; linarith
  have hze : |t * Real.exp (-t)| < Real.exp (-1) := by
    rw [abs_of_pos (by positivity)]
    simpa using strictMonoOn_xe ⟨ht0.le, ht1.le⟩ ⟨by norm_num, le_rfl⟩ ht1
  have hsumT : Summable (fun s : ℕ ↦ ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) *
      (t * Real.exp (-t)) ^ (s + 1)) := (summable_tree_series_aux hze).1
  have hsumF : Summable (fun s : ℕ ↦ ((s + 1 : ℝ) ^ (s - 1) / ((s + 1).factorial : ℝ)) *
      (t * Real.exp (-t)) ^ (s + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_) hsumT
    refine mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) s]) (Nat.sub_le s 1)
  have hdiff_sum : HasSum (fun s : ℕ ↦
      ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) * (t * Real.exp (-t)) ^ (s + 1) -
      ((s + 1 : ℝ) ^ (s - 1) / ((s + 1).factorial : ℝ)) * (t * Real.exp (-t)) ^ (s + 1))
      (t ^ 2 / 2) := by
    have h := hsumT.hasSum.sub hsumF.hasSum
    change HasSum _ (rootedTreeGF (t * Real.exp (-t)) - unrootedTreeGF (t * Real.exp (-t))) at h
    rw [tsum_tree_rooted ht0.le ht1, tsum_tree_unrooted ht0.le ht1] at h
    convert h using 1; ring
  have hterm_eq : ∀ s : ℕ,
      ((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) * (t * Real.exp (-t)) ^ (s + 1) -
      ((s + 1 : ℝ) ^ (s - 1) / ((s + 1).factorial : ℝ)) * (t * Real.exp (-t)) ^ (s + 1) =
      (2 * lam ^ 2) * ((1 / lam) * ((s : ℝ) * treeCompDensity lam (s + 1))) := by
    intro s
    cases s with
    | zero => simp [treeCompDensity]
    | succ s' =>
      simp only [treeCompDensity, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one]
      have hpow_e : (t * Real.exp (-t)) ^ (s' + 2) =
          t ^ (s' + 2) * Real.exp (-(2 * lam * ((s' : ℝ) + 1 + 1))) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; dsimp only [t]; push_cast; ring
      have hpow_s : ((s' : ℝ) + 1 + 1) ^ (s' + 1) - ((s' : ℝ) + 1 + 1) ^ s' =
          ((s' : ℝ) + 1) * ((s' : ℝ) + 1 + 1) ^ s' := by
        rw [pow_succ]; ring
      rw [← sub_mul, ← sub_div, hpow_s, hpow_e]
      have ht_pow : t ^ (s' + 2) = (2 * lam) * (2 * lam) ^ (s' + 1) := by
        dsimp only [t]; rw [pow_succ']
      rw [ht_pow]
      have hpow_nat : (s' + 1 + 1 : ℕ) - 2 = s' := by omega
      simp only [hpow_nat]
      field_simp [hlam0.ne']
  have hlim := hdiff_sum.tendsto_sum_nat
  have hdiv_lim : Tendsto (fun K : ℕ ↦
      (1 / lam) * ∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) * treeCompDensity lam s)
      atTop (𝓝 1) := by
    have h1 := hlim.div_const (2 * lam ^ 2)
    have hval : (t ^ 2 / 2) / (2 * lam ^ 2) = 1 := by dsimp only [t]; field_simp [hlam0.ne']
    rw [hval] at h1
    refine h1.congr fun K ↦ ?_
    have hsum_eq : ∑ s ∈ Finset.range K,
        (((s + 1 : ℝ) ^ s / ((s + 1).factorial : ℝ)) * (t * Real.exp (-t)) ^ (s + 1) -
        ((s + 1 : ℝ) ^ (s - 1) / ((s + 1).factorial : ℝ)) * (t * Real.exp (-t)) ^ (s + 1)) =
        (2 * lam ^ 2) * ((1 / lam) *
          ∑ s ∈ Finset.Icc 1 K, ((s - 1 : ℕ) : ℝ) * treeCompDensity lam s) := by
      simp_rw [hterm_eq, ← Finset.mul_sum]
      congr 2
      refine Finset.sum_bij (fun s _ ↦ s + 1)
        (fun s hs ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hs; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun s hs ↦ ⟨s - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega),
          by have := Finset.mem_Icc.mp hs; omega⟩)
        (fun s _ ↦ by simp)
    rw [hsum_eq]
    field_simp [hlam0.ne']
  exact (hdiv_lim.eventually (Ioi_mem_nhds (by linarith : 1 - ε < 1))).exists

/-- **Supercritical tree-component excess (`λ > 1/2`)**:
for every `λ > 1/2`, there exists `K : ℕ` such that `∑_{s=1}^K μ_s(λ) > 1 - λ`, which yields a
positive linear excess `|E(G_cyc)| - |V(G_cyc)| ≥ δ n` in `G_{n, ⌊λn⌋}`. -/
theorem supercritical_tree_excess_pos {lam : ℝ} (hlam : 1 / 2 < lam) :
    ∃ K : ℕ, 1 - lam < ∑ s ∈ Finset.Icc 1 K, treeCompDensity lam s := by
  set t : ℝ := 2 * lam
  have ht1 : 1 < t := by dsimp only [t]; linarith
  have hxe_t : 0 < t * Real.exp (-t) ∧ t * Real.exp (-t) < Real.exp (-1) := by
    refine ⟨by positivity, ?_⟩
    simpa using strictAntiOn_xe (le_rfl : (1 : ℝ) ∈ Set.Ici 1) ht1.le ht1
  have hcont_xe : ContinuousOn (fun x : ℝ ↦ x * Real.exp (-x)) (Set.Icc 0 1) := by fun_prop
  have hmem_ivt :
      t * Real.exp (-t) ∈ Set.Icc ((0 : ℝ) * Real.exp (-0)) ((1 : ℝ) * Real.exp (-1)) := by
    simp [hxe_t.1.le, hxe_t.2.le]
  obtain ⟨t_star, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont_xe hmem_ivt
  dsimp only at ht_eq
  have ht_star_pos : 0 < t_star := by
    by_contra h0
    have heq0 : t_star = 0 := le_antisymm (not_lt.mp h0) ht_mem.1
    rw [heq0, zero_mul] at ht_eq
    linarith [hxe_t.1]
  have ht_star_lt1 : t_star < 1 := by
    by_contra h1
    have heq1 : t_star = 1 := le_antisymm ht_mem.2 (not_lt.mp h1)
    rw [heq1, one_mul] at ht_eq
    linarith [hxe_t.2]
  have hsum_gt2 : 2 < t + t_star := by
    set x : ℝ := 1 - t_star
    have hx0 : 0 < x := by dsimp only [x]; linarith
    have hx1 : x < 1 := by dsimp only [x]; linarith
    let φ : ℝ → ℝ := fun u ↦ Real.log (1 + u) - Real.log (1 - u) - 2 * u
    have hφ_mono : StrictMonoOn φ (Set.Icc 0 x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) ?_ ?_
      · intro u hu
        have hc1 : ContinuousAt (fun v : ℝ ↦ Real.log (1 + v)) u :=
          (Real.continuousAt_log (by linarith [hu.1] : 1 + u ≠ 0)).comp (by fun_prop)
        have hc2 : ContinuousAt (fun v : ℝ ↦ Real.log (1 - v)) u :=
          (Real.continuousAt_log (by linarith [hu.2, hx1] : 1 - u ≠ 0)).comp (by fun_prop)
        exact (hc1.sub hc2).sub (by fun_prop) |>.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have h1 : HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 / (1 + u)) u := by
          have ha : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := by
            simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id u)
          simpa using ha.log (by linarith [hu.1] : 1 + u ≠ 0)
        have h2 : HasDerivAt (fun v : ℝ ↦ Real.log (1 - v)) (-(1 / (1 - u))) u := by
          have ha : HasDerivAt (fun v : ℝ ↦ 1 - v) (-1) u := by
            simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
          have h := ha.log (by linarith [hu.2, hx1] : 1 - u ≠ 0)
          have hv : -1 / (1 - u) = -(1 / (1 - u)) := by ring
          rwa [hv] at h
        have h3 : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have hφd : HasDerivAt φ (1 / (1 + u) - -(1 / (1 - u)) - 2) u :=
          (h1.fun_sub h2).fun_sub h3
        rw [hφd.deriv]
        have hp1 : 0 < 1 + u := by linarith [hu.1]
        have hp2 : 0 < 1 - u := by linarith [hu.2, hx1]
        have heq : 1 / (1 + u) - -(1 / (1 - u)) - 2 = (2 * u ^ 2) / ((1 + u) * (1 - u)) := by
          field_simp [hp1.ne', hp2.ne']; ring
        rw [heq]
        exact div_pos (by nlinarith [hu.1]) (mul_pos hp1 hp2)
    have hφ_pos : 0 < φ x := by
      have h0 : φ 0 = 0 := by simp [φ]
      rw [← h0]
      exact hφ_mono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
    have hgt : t_star * Real.exp (-t_star) < (2 - t_star) * Real.exp (-(2 - t_star)) := by
      have hlog_eq : Real.log ((2 - t_star) / t_star) > 2 - 2 * t_star := by
        have h1 : 1 + x = 2 - t_star := by dsimp only [x]; ring
        have h2 : 1 - x = t_star := by dsimp only [x]; ring
        rw [Real.log_div (by linarith) ht_star_pos.ne']
        dsimp only [φ] at hφ_pos
        rw [h1, h2] at hφ_pos
        linarith
      have hexp_lt := Real.exp_lt_exp.mpr hlog_eq
      rw [Real.exp_log (div_pos (by linarith) ht_star_pos)] at hexp_lt
      have hmul := (lt_div_iff₀ ht_star_pos).mp hexp_lt
      have hstep := mul_lt_mul_of_pos_right hmul (Real.exp_pos (-(2 - t_star)))
      have he : Real.exp (2 - 2 * t_star) * Real.exp (-(2 - t_star)) = Real.exp (-t_star) := by
        rw [← Real.exp_add]; congr 1; ring
      calc t_star * Real.exp (-t_star)
          = Real.exp (2 - 2 * t_star) * t_star * Real.exp (-(2 - t_star)) := by
            rw [← he]; ring
        _ < (2 - t_star) * Real.exp (-(2 - t_star)) := hstep
    rw [ht_eq] at hgt
    by_contra hle
    push Not at hle
    have h2mt_ge1 : 1 ≤ 2 - t_star := by linarith
    rcases lt_or_eq_of_le (show t ≤ 2 - t_star by linarith) with hlt | heq
    · have := strictAntiOn_xe ht1.le h2mt_ge1 hlt; linarith
    · rw [heq] at hgt; exact lt_irrefl _ hgt
  -- `∑_{s≥1} μ_s(λ) = F(t * e^{-t}) / t = (t_star - t_star^2 / 2) / t > 1 - λ`.
  have hlim_gt : 1 - lam < (t_star - t_star ^ 2 / 2) / t := by
    have hdiff : (t_star - t_star ^ 2 / 2) / t - (1 - lam) =
        (t - t_star) * (t + t_star - 2) / (2 * t) := by
      dsimp only [t]; field_simp [(by linarith : (0 : ℝ) < lam).ne']; ring
    have hpos : 0 < (t - t_star) * (t + t_star - 2) / (2 * t) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hze : |t_star * Real.exp (-t_star)| < Real.exp (-1) := by
    rw [ht_eq, abs_of_pos hxe_t.1]; exact hxe_t.2
  have hsumT := (summable_tree_series_aux hze).1
  have hsumF : Summable (fun s : ℕ ↦ ((s + 1 : ℝ) ^ (s - 1) / ((s + 1).factorial : ℝ)) *
      (t_star * Real.exp (-t_star)) ^ (s + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_) hsumT
    refine mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) s]) (Nat.sub_le s 1)
  have hhas : HasSum (fun s : ℕ ↦ ((s + 1 : ℝ) ^ (s - 1) / ((s + 1).factorial : ℝ)) *
      (t_star * Real.exp (-t_star)) ^ (s + 1)) (t_star - t_star ^ 2 / 2) := by
    have h := hsumF.hasSum
    rwa [show (∑' s : ℕ, ((s + 1 : ℝ) ^ (s - 1) / ((s + 1).factorial : ℝ)) *
        (t_star * Real.exp (-t_star)) ^ (s + 1)) = unrootedTreeGF (t_star * Real.exp (-t_star))
        from rfl, tsum_tree_unrooted ht_star_pos.le ht_star_lt1] at h
  have hlim : Tendsto (fun K : ℕ ↦ ∑ s ∈ Finset.Icc 1 K, treeCompDensity lam s)
      atTop (𝓝 ((t_star - t_star ^ 2 / 2) / t)) := by
    have h1 := hhas.tendsto_sum_nat.div_const t
    refine h1.congr fun K ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun s _ ↦ s + 1)
      (fun s hs ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hs; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun s hs ↦ ⟨s - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega),
        by have := Finset.mem_Icc.mp hs; omega⟩)
      (fun s _ ↦ ?_)
    rw [ht_eq]
    simp only [treeCompDensity, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpow_e : (t * Real.exp (-t)) ^ (s + 1) =
        t * t ^ s * Real.exp (-(2 * lam * ((s + 1 : ℕ) : ℝ))) := by
      rw [mul_pow, ← Real.exp_nat_mul, pow_succ']; congr 2; dsimp only [t]; ring
    have hpow_nat : (s + 1) - 2 = s - 1 := by omega
    rw [hpow_e, hpow_nat]; dsimp only [t]; push_cast
    field_simp [(by linarith : (0 : ℝ) < 2 * lam).ne']
  exact (hlim.eventually (Ioi_mem_nhds hlim_gt)).exists

end TreeGeneratingFunctions

end Papers.arxiv_2203_15496
