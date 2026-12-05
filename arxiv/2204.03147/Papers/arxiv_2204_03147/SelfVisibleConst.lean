module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Cristian Cobeli,
   Alexandru Zaharescu, "Visibility phenomena in hypercubes", arXiv:2204.03147v1,
   https://arxiv.org/abs/2204.03147v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2204_03147.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Self-Visibility Limiting Constants and Periodic CRT Box-Splitting

This module formalizes convergence, monotonicity, and special values of the limiting
self-visibility constant $\Lambda_{d, K}$, together with the periodic box-splitting and CRT
estimates used in Section 7 of *Visibility phenomena in hypercubes* (`arXiv:2204.03147`).

## Main declarations

- `localFactor`, `multipliable_selfVisibleConst`, `selfVisibleConst_pos`,
  `selfVisibleConst_le_one`, `selfVisibleConst_eq_zero_of_gt`: local factors and convergence of
  $\Lambda_{d, K}$.
- `selfVisibleConst_strictMono_dim`, `selfVisibleConst_strictAnti_K`: strict monotonicity of
  $\Lambda_{d, K}$ in $d$ and strict antitonicity in $K$.
- `selfVisibleConst_two`, `selfVisibleConst_two_two`, `selfVisibleConst_two_three`:
  $\Lambda_{d, 2} = \zeta(d)^{-1}$, $\Lambda_{2, 2} = 6 / \pi^2$, and
  $\Lambda_{2, 3} = \frac{6}{\pi^2}(2 C_{\mathrm{FT}} - 1)$.
- `boxFinset`, `cubeFinset`, `card_box_injective_zmod_eq`, `periodic_crt_box_bound`: periodic
  lattice-box counts and CRT error bounds modulo products of primes.

## Source correspondence

- `main.tex` (`arXiv:2204.03147`), Section 1 (`TheoremSelfVisible`,
  lines 431–482) and Section 7 (`SectionProbabilityOK`, lines 1809–2100).
-/

public section

namespace Papers.arxiv_2204_03147

open scoped BigOperators

/-! ### Local factors, convergence, and properties of $\Lambda_{d, K}$ -/

/-- The local Euler factor $\prod_{k=1}^{K-1}(1 - k / p^d)$ appearing in $\Lambda_{d, K}$. -/
noncomputable def localFactor (d K p : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ico 1 K, (1 - (k : ℝ) / (p : ℝ) ^ d)

/-- Definitional unfolding lemma for `localFactor`. -/
theorem localFactor_def (d K p : ℕ) :
    localFactor d K p = ∏ k ∈ Finset.Ico 1 K, (1 - (k : ℝ) / (p : ℝ) ^ d) := by rfl

/-- Elementary Weierstrass lower bound $1 - \sum_{i \in s} f(i) \le \prod_{i \in s}(1 - f(i))$
for $f(i) \in [0, 1]$. -/
theorem prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ (hfs i hi).1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left (ih hfs) (sub_nonneg.mpr hfa.2)
    nlinarith only [hmul, mul_nonneg hfa.1 hsum]

/-- Second-order Bonferroni upper bound
$\prod_{i \in s}(1 - f(i)) \le 1 - \sum_{i \in s} f(i) + (\sum_{i \in s} f(i))^2$ for
$f(i) \in [0, 1]$. -/
theorem prod_one_sub_le_add_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    ∏ i ∈ s, (1 - f i) ≤ 1 - ∑ i ∈ s, f i + (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ (hfs i hi).1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul : (1 - f a) * ∏ i ∈ s, (1 - f i) ≤
        (1 - f a) * (1 - ∑ i ∈ s, f i + (∑ i ∈ s, f i) ^ 2) :=
      mul_le_mul_of_nonneg_left (ih hfs) (sub_nonneg.mpr hfa.2)
    nlinarith only [hmul, sq_nonneg (f a), mul_nonneg hfa.1 hsum,
      mul_nonneg hfa.1 (sq_nonneg (∑ i ∈ s, f i))]

private lemma localFactor_pos {d K p : ℕ} (hp : 1 ≤ p) (hKp : K ≤ p ^ d) :
    0 < localFactor d K p := by
  refine Finset.prod_pos fun k hk ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by exact_mod_cast hp) d
  have hk_lt : (k : ℝ) < (p : ℝ) ^ d := by exact_mod_cast (Finset.mem_Ico.mp hk).2.trans_le hKp
  rw [sub_pos, div_lt_one hp_pos]
  exact hk_lt

/-- Every local Euler factor `localFactor d K p` lies in $[0, 1]$ for $p \ge 2$. -/
theorem localFactor_nonneg_le_one {d K p : ℕ} (hp : 2 ≤ p) :
    0 ≤ localFactor d K p ∧ localFactor d K p ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by exact_mod_cast (by omega : 0 < p)) d
  by_cases hKp : K ≤ p ^ d
  · refine ⟨(localFactor_pos (by omega) hKp).le, Finset.prod_le_one₀ (fun k hk ↦ ?_)
      fun _ _ ↦ by rw [sub_le_self_iff]; positivity⟩
    rw [sub_nonneg, div_le_one hp_pos]
    exact_mod_cast (Finset.mem_Ico.mp hk).2.le.trans hKp
  · have hmem : p ^ d ∈ Finset.Ico 1 K :=
      Finset.mem_Ico.mpr ⟨Nat.one_le_pow d p (by omega), lt_of_not_ge hKp⟩
    have hzero : localFactor d K p = 0 :=
      Finset.prod_eq_zero hmem (by rw [Nat.cast_pow, div_self hp_pos.ne', sub_self])
    rw [hzero]; exact ⟨le_rfl, zero_le_one⟩

/-- Upper bound $1 - \mathrm{localFactor}(d, K, p) \le K^2 / (2 p^d)$ when $K \le p^d$. -/
theorem one_sub_localFactor_le_half {d K p : ℕ} (hp : 2 ≤ p) (hKp : K ≤ p ^ d) :
    1 - localFactor d K p ≤ (K : ℝ) ^ 2 / (2 * (p : ℝ) ^ d) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by exact_mod_cast (by omega : 0 < p)) d
  have hge := prod_one_sub_ge_one_sub_sum (Finset.Ico 1 K) (fun k ↦ (k : ℝ) / (p : ℝ) ^ d)
    fun k hk ↦ ⟨by positivity, by
      rw [div_le_one hp_pos]; exact_mod_cast (Finset.mem_Ico.mp hk).2.le.trans hKp⟩
  have hsum_nat : 2 * ∑ k ∈ Finset.Ico 1 K, k ≤ K * K := by
    have h2 := Finset.sum_range_id_mul_two K
    have hle : ∑ k ∈ Finset.Ico 1 K, k ≤ ∑ k ∈ Finset.range K, k :=
      Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    nlinarith [Nat.sub_le K 1]
  have hsum_real : ∑ k ∈ Finset.Ico 1 K, (k : ℝ) ≤ (K : ℝ) ^ 2 / 2 := by
    have hR : ((2 * ∑ k ∈ Finset.Ico 1 K, k : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsum_nat
    push_cast at hR
    linarith [sq (K : ℝ)]
  have hdiv : ∑ k ∈ Finset.Ico 1 K, (k : ℝ) / (p : ℝ) ^ d ≤ (K : ℝ) ^ 2 / (2 * (p : ℝ) ^ d) := by
    rw [← Finset.sum_div]
    calc (∑ k ∈ Finset.Ico 1 K, (k : ℝ)) / (p : ℝ) ^ d
        ≤ ((K : ℝ) ^ 2 / 2) / (p : ℝ) ^ d := div_le_div_of_nonneg_right hsum_real hp_pos.le
      _ = (K : ℝ) ^ 2 / (2 * (p : ℝ) ^ d) := by ring
  rw [localFactor_def]
  linarith

private lemma one_sub_localFactor_le {d K p : ℕ} (hp : 2 ≤ p) :
    1 - localFactor d K p ≤ (K : ℝ) ^ 2 / (p : ℝ) ^ d := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by exact_mod_cast (by omega : 0 < p)) d
  by_cases hKp : K ≤ p ^ d
  · refine (one_sub_localFactor_le_half hp hKp).trans ?_
    rw [div_le_div_iff₀ (by positivity) hp_pos]
    nlinarith only [sq_nonneg (K : ℝ), hp_pos]
  · have hmem : p ^ d ∈ Finset.Ico 1 K :=
      Finset.mem_Ico.mpr ⟨Nat.one_le_pow d p (by omega), lt_of_not_ge hKp⟩
    have hzero : localFactor d K p = 0 :=
      Finset.prod_eq_zero hmem (by rw [Nat.cast_pow, div_self hp_pos.ne', sub_self])
    rw [hzero, sub_zero, le_div_iff₀ hp_pos, one_mul]
    have h1 : (p : ℝ) ^ d < (K : ℝ) := by exact_mod_cast lt_of_not_ge hKp
    have hK1 : (1 : ℝ) ≤ K := by
      exact_mod_cast (Nat.one_le_pow d p (by omega)).trans (lt_of_not_ge hKp).le
    nlinarith only [h1, hK1, hp_pos]

private lemma summable_inv_prime_pow {d : ℕ} (hd : 2 ≤ d) :
    Summable (fun p : Nat.Primes ↦ (1 : ℝ) / ((p : ℕ) : ℝ) ^ d) :=
  (Real.summable_one_div_nat_pow.mpr (by omega)).comp_injective Subtype.val_injective

private lemma summable_norm_one_sub_localFactor {d K : ℕ} (hd : 2 ≤ d) :
    Summable (fun p : Nat.Primes ↦ ‖1 - localFactor d K p‖) := by
  have hbound : Summable (fun p : Nat.Primes ↦ (K : ℝ) ^ 2 / ((p : ℕ) : ℝ) ^ d) := by
    simpa [div_eq_mul_inv] using (summable_inv_prime_pow hd).mul_left ((K : ℝ) ^ 2)
  refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (localFactor_nonneg_le_one p.prop.two_le).2)]
  exact one_sub_localFactor_le p.prop.two_le

/-- The infinite Euler product defining $\Lambda_{d, K}$ converges for every $d \ge 2$ and
$K \in \mathbb{N}$. -/
theorem multipliable_selfVisibleConst {d K : ℕ} (hd : 2 ≤ d) :
    Multipliable (fun p : Nat.Primes ↦
      ∏ k ∈ Finset.Ico 1 K, (1 - (k : ℝ) / ((p : ℕ) : ℝ) ^ d)) := by
  simpa [localFactor, sub_sub_cancel] using
    multipliable_one_sub_of_summable (summable_norm_one_sub_localFactor (K := K) hd)

/-- $\Lambda_{d, K} > 0$ whenever $d \ge 2$ and $K \le 2^d$. -/
theorem selfVisibleConst_pos {d K : ℕ} (hd : 2 ≤ d) (hK : K ≤ 2 ^ d) :
    0 < selfVisibleConst d K := by
  rw [selfVisibleConst_def]
  have hpos : ∀ p : Nat.Primes, 0 < localFactor d K p := fun p ↦
    localFactor_pos p.prop.one_lt.le (hK.trans (Nat.pow_le_pow_left p.prop.two_le d))
  have hne : ∏' p : Nat.Primes, localFactor d K p ≠ 0 := by
    have hsum : Summable (fun p : Nat.Primes ↦ ‖localFactor d K p - 1‖) := by
      simpa [norm_sub_rev] using summable_norm_one_sub_localFactor (K := K) hd
    have hnz : ∀ p : Nat.Primes, 1 + (localFactor d K p - 1) ≠ 0 := fun p ↦ by
      rw [add_sub_cancel]; exact (hpos p).ne'
    simpa [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hnz hsum
  exact lt_of_le_of_ne (tprod_nonneg fun p ↦ (hpos p).le) hne.symm

/-- $\Lambda_{d, K} \le 1$ for every $d \ge 2$ and $K \in \mathbb{N}$. -/
theorem selfVisibleConst_le_one (d K : ℕ) (hd : 2 ≤ d) :
    selfVisibleConst d K ≤ 1 := by
  rw [selfVisibleConst_def]
  exact (multipliable_selfVisibleConst hd).tprod_le_of_prod_le fun _ ↦
    Finset.prod_le_one₀ (fun p _ ↦ (localFactor_nonneg_le_one p.prop.two_le).1)
      fun p _ ↦ (localFactor_nonneg_le_one p.prop.two_le).2

/-- When $K > 2^d$, the $p = 2$ local factor vanishes and hence $\Lambda_{d, K} = 0$. -/
theorem selfVisibleConst_eq_zero_of_gt {d K : ℕ} (hK : 2 ^ d < K) :
    selfVisibleConst d K = 0 := by
  rw [selfVisibleConst_def]
  exact (hasProd_zero_of_exists_eq_zero ⟨⟨2, Nat.prime_two⟩, Finset.prod_eq_zero (i := 2 ^ d)
    (Finset.mem_Ico.mpr ⟨Nat.one_le_pow d 2 (by omega), hK⟩) (by simp)⟩).tprod_eq

/-! ### Monotonicity and special values of $\Lambda_{d, K}$ -/

private lemma selfVisibleConst_eq_exp_tsum_log {d K : ℕ} (hd : 2 ≤ d) (hK : K ≤ 2 ^ d) :
    Summable (fun p : Nat.Primes ↦ Real.log (localFactor d K p)) ∧
      selfVisibleConst d K =
        Real.exp (∑' p : Nat.Primes, Real.log (localFactor d K p)) := by
  have hsum : Summable (fun p : Nat.Primes ↦ localFactor d K p - 1) :=
    Summable.of_norm (by simpa [norm_sub_rev] using summable_norm_one_sub_localFactor (K := K) hd)
  have hlog : Summable (fun p : Nat.Primes ↦ Real.log (localFactor d K p)) := by
    simpa [add_sub_cancel] using Real.summable_log_one_add_of_summable hsum
  have hpos : ∀ p : Nat.Primes, 0 < localFactor d K p := fun p ↦
    localFactor_pos p.prop.one_lt.le (hK.trans (Nat.pow_le_pow_left p.prop.two_le d))
  rw [selfVisibleConst_def]
  exact ⟨hlog, (Real.rexp_tsum_eq_tprod hpos hlog).symm⟩

/-- For fixed $K \ge 2$, the limiting constant $\Lambda_{d, K}$ strictly increases with the
dimension $d$. -/
theorem selfVisibleConst_strictMono_dim {d₁ d₂ K : ℕ} (hd₁ : 2 ≤ d₁) (hd : d₁ < d₂)
    (hK2 : 2 ≤ K) (hK : K ≤ 2 ^ d₁) :
    selfVisibleConst d₁ K < selfVisibleConst d₂ K := by
  obtain ⟨hlog₁, heq₁⟩ := selfVisibleConst_eq_exp_tsum_log hd₁ hK
  obtain ⟨hlog₂, heq₂⟩ := selfVisibleConst_eq_exp_tsum_log (hd₁.trans hd.le)
    (hK.trans (Nat.pow_le_pow_right (by omega) hd.le))
  rw [heq₁, heq₂, Real.exp_lt_exp]
  have hlt : ∀ p : Nat.Primes,
      Real.log (localFactor d₁ K p) < Real.log (localFactor d₂ K p) := fun p ↦ by
    refine Real.log_lt_log (localFactor_pos p.prop.one_lt.le
      (hK.trans (Nat.pow_le_pow_left p.prop.two_le d₁)))
      (Finset.prod_lt_prod_of_nonempty₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
        ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hK2⟩⟩)
    · have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ d₁ := pow_pos (by exact_mod_cast p.prop.pos) d₁
      rw [sub_pos, div_lt_one hp_pos]
      exact_mod_cast (Finset.mem_Ico.mp hk).2.trans_le
        (hK.trans (Nat.pow_le_pow_left p.prop.two_le d₁))
    · have hpow_lt : ((p : ℕ) : ℝ) ^ d₁ < ((p : ℕ) : ℝ) ^ d₂ :=
        pow_lt_pow_right₀ (by exact_mod_cast p.prop.one_lt) hd
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have hpow_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ d₁ := pow_pos (by exact_mod_cast p.prop.pos) d₁
      linarith [div_lt_div_of_pos_left hk_pos hpow_pos hpow_lt]
  exact hlog₁.tsum_lt_tsum (fun p ↦ (hlt p).le) (hlt ⟨2, Nat.prime_two⟩) hlog₂

/-- For fixed $d \ge 2$, the limiting constant $\Lambda_{d, K}$ strictly decreases with $K$ on
$1 \le K \le 2^d$. -/
theorem selfVisibleConst_strictAnti_K {d K₁ K₂ : ℕ} (hd : 2 ≤ d) (hK : K₁ < K₂)
    (hK1 : 1 ≤ K₁) (hK2 : K₂ ≤ 2 ^ d) :
    selfVisibleConst d K₂ < selfVisibleConst d K₁ := by
  have hK₁ : K₁ ≤ 2 ^ d := hK.le.trans hK2
  obtain ⟨hlog₁, heq₁⟩ := selfVisibleConst_eq_exp_tsum_log hd hK₁
  obtain ⟨hlog₂, heq₂⟩ := selfVisibleConst_eq_exp_tsum_log hd hK2
  rw [heq₁, heq₂, Real.exp_lt_exp]
  have hlt : ∀ p : Nat.Primes,
      Real.log (localFactor d K₂ p) < Real.log (localFactor d K₁ p) := fun p ↦ by
    refine Real.log_lt_log (localFactor_pos p.prop.one_lt.le
      (hK2.trans (Nat.pow_le_pow_left p.prop.two_le d))) ?_
    rw [localFactor, localFactor, (Finset.Ico_union_Ico_eq_Ico hK1 hK.le).symm,
      Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive 1 K₁ K₂)]
    have hpos₁ : 0 < localFactor d K₁ p :=
      localFactor_pos p.prop.one_lt.le (hK₁.trans (Nat.pow_le_pow_left p.prop.two_le d))
    have htail_lt : ∏ k ∈ Finset.Ico K₁ K₂, (1 - (k : ℝ) / ((p : ℕ) : ℝ) ^ d) < 1 := by
      have hne : (Finset.Ico K₁ K₂).Nonempty := ⟨K₁, Finset.mem_Ico.mpr ⟨le_rfl, hK⟩⟩
      refine (Finset.prod_lt_prod_of_nonempty₀
        (f := fun k : ℕ ↦ 1 - (k : ℝ) / ((p : ℕ) : ℝ) ^ d) (g := fun _ : ℕ ↦ (1 : ℝ))
        (fun k hk ↦ ?_) (fun k hk ↦ ?_) hne).trans_eq (by simp)
      · have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ d := pow_pos (by exact_mod_cast p.prop.pos) d
        rw [sub_pos, div_lt_one hp_pos]
        exact_mod_cast (Finset.mem_Ico.mp hk).2.trans_le
          (hK2.trans (Nat.pow_le_pow_left p.prop.two_le d))
      · have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ d := pow_pos (by exact_mod_cast p.prop.pos) d
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hK1.trans (Finset.mem_Ico.mp hk).1
        linarith [div_pos hk_pos hp_pos]
    exact mul_lt_of_lt_one_right hpos₁ htail_lt
  exact hlog₂.tsum_lt_tsum (fun p ↦ (hlt p).le) (hlt ⟨2, Nat.prime_two⟩) hlog₁

/-- For all $d \ge 2$, $\Lambda_{d, 2} = \zeta(d)^{-1}$. -/
theorem selfVisibleConst_two {d : ℕ} (hd : 2 ≤ d) :
    selfVisibleConst d 2 = (realZeta d)⁻¹ := by
  have h2le : 2 ≤ 2 ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hp : HasProd (fun p : Nat.Primes ↦ localFactor d 2 p) (selfVisibleConst d 2) := by
    rw [selfVisibleConst_def]; exact (multipliable_selfVisibleConst hd).hasProd
  have hC : HasProd (fun p : Nat.Primes ↦ (1 - ((p : ℕ) : ℂ) ^ (-(d : ℂ))))
      ((selfVisibleConst d 2 : ℝ) : ℂ) := by
    refine (hp.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun fun p ↦ ?_
    have hIco : Finset.Ico 1 2 = {1} := by decide
    simp [localFactor, hIco, Complex.cpow_neg]
  have hinv := hC.inv₀ (Complex.ofReal_ne_zero.mpr (selfVisibleConst_pos hd h2le).ne')
  have hre : 1 < (d : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast hd
  have heq := HasProd.unique hinv (riemannZeta_eulerProduct_hasProd hre)
  have hreal : (selfVisibleConst d 2)⁻¹ = realZeta d := by rw [realZeta_def, ← heq]; norm_cast
  exact inv_eq_iff_eq_inv.mp hreal

private lemma realZeta_two_eq : realZeta 2 = Real.pi ^ 2 / 6 := by
  rw [realZeta_def, zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 2)]
  have hC : HasSum (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 2) (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
    simpa [Function.comp_def] using hasSum_zeta_two.map Complex.ofRealHom Complex.continuous_ofReal
  rw [hC.tsum_eq, Complex.ofReal_re]

/-- $\Lambda_{2, 2} = 6 / \pi^2$. -/
theorem selfVisibleConst_two_two : selfVisibleConst 2 2 = 6 / Real.pi ^ 2 := by
  rw [selfVisibleConst_two le_rfl, realZeta_two_eq, inv_div]

/-- $\Lambda_{2, 3} = \frac{6}{\pi^2} (2 C_{\mathrm{FT}} - 1)$. -/
theorem selfVisibleConst_two_three :
    selfVisibleConst 2 3 = 6 / Real.pi ^ 2 * (2 * fellerTornierConst - 1) := by
  have hsum_ft : Summable (fun p : Nat.Primes ↦ ‖1 / (((p : ℕ) : ℝ) ^ 2 - 1)‖) := by
    refine ((summable_inv_prime_pow le_rfl).mul_left (4 / 3)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    have hp2_sub : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 2 - 1 := by nlinarith only [hp2]
    rw [Real.norm_of_nonneg (by positivity), one_div, inv_eq_one_div]
    calc 1 / (((p : ℕ) : ℝ) ^ 2 - 1) ≤ 4 / (3 * ((p : ℕ) : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ hp2_sub (by positivity)]; nlinarith only [hp2]
      _ = 4 / 3 * (1 / ((p : ℕ) : ℝ) ^ 2) := by ring
  have hm1 : Multipliable (fun p : Nat.Primes ↦ 1 - 1 / ((p : ℕ) : ℝ) ^ 2) := by
    simpa [localFactor, show Finset.Ico 1 2 = {1} from by decide] using
      multipliable_selfVisibleConst (d := 2) (K := 2) le_rfl
  have hm2 := multipliable_one_sub_of_summable hsum_ft
  have hprod_eq : (fun p : Nat.Primes ↦ localFactor 2 3 p) = fun p : Nat.Primes ↦
      (1 - 1 / ((p : ℕ) : ℝ) ^ 2) *
        ((1 - 1 / ((p : ℕ) : ℝ) ^ 2) * (1 - 1 / (((p : ℕ) : ℝ) ^ 2 - 1))) := by
    funext p
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    have hp_nz : ((p : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
    have hsub_nz : ((p : ℕ) : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith only [hp2]
    simp only [localFactor, show Finset.Ico 1 3 = {1, 2} from by decide,
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2), Nat.cast_one, Nat.cast_ofNat]
    field_simp; ring
  rw [selfVisibleConst_def]
  change ∏' p : Nat.Primes, localFactor 2 3 p = _
  rw [hprod_eq, hm1.tprod_mul (hm1.mul hm2), hm1.tprod_mul hm2]
  have h1 : ∏' p : Nat.Primes, (1 - 1 / ((p : ℕ) : ℝ) ^ 2) = selfVisibleConst 2 2 := by
    rw [selfVisibleConst_def]
    exact tprod_congr fun p ↦ by simp [show Finset.Ico 1 2 = {1} from by decide]
  rw [h1, selfVisibleConst_two_two, fellerTornierConst_def, realZeta_two_eq, inv_div]; ring

/-! ### Periodic box-splitting and CRT factorization -/

/-- The periodic lattice box $\{0, \dots, m - 1\}^{dK}$ of ordered $K$-tuples in $\mathbb{Z}^d$. -/
def boxFinset (d K m : ℕ) : Finset (Fin K → Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin K ↦ Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) m

/-- Definitional unfolding lemma for `boxFinset`. -/
theorem boxFinset_def (d K m : ℕ) :
    boxFinset d K m = Fintype.piFinset fun _ : Fin K ↦
      Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) m := by rfl

/-- The ambient cube $\mathcal{W}^K = ([0, N]^d \cap \mathbb{Z}^d)^K$ of ordered $K$-tuples. -/
def cubeFinset (d N K : ℕ) : Finset (Fin K → Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin K ↦ hypercubeLattice d N

/-- Definitional unfolding lemma for `cubeFinset`. -/
theorem cubeFinset_def (d N K : ℕ) :
    cubeFinset d N K = Fintype.piFinset fun _ : Fin K ↦ hypercubeLattice d N := by rfl

/-- Membership characterization for `boxFinset`. -/
theorem mem_boxFinset {d K m : ℕ} {x : Fin K → Fin d → ℤ} :
    x ∈ boxFinset d K m ↔ ∀ k i, 0 ≤ x k i ∧ x k i < (m : ℤ) := by
  simp [boxFinset, Fintype.mem_piFinset, Finset.mem_Ico]

/-- Membership characterization for `cubeFinset`. -/
theorem mem_cubeFinset {d N K : ℕ} {x : Fin K → Fin d → ℤ} :
    x ∈ cubeFinset d N K ↔ ∀ k : Fin K, x k ∈ hypercubeLattice d N := by
  simp [cubeFinset, Fintype.mem_piFinset]

/-- Cardinality of `boxFinset d K m`. -/
theorem card_boxFinset (d K m : ℕ) : (boxFinset d K m).card = m ^ (d * K) := by
  simp [boxFinset, Fintype.card_piFinset, Int.card_Ico, pow_mul]

/-- Cardinality of `cubeFinset d N K`. -/
theorem card_cubeFinset (d N K : ℕ) :
    (cubeFinset d N K).card = (hypercubeLattice d N).card ^ K := by
  simp [cubeFinset, Fintype.card_piFinset]

/-- The cube $\mathcal{W}^K$ with side $N$ coincides with the periodic box of side $N + 1$. -/
theorem cubeFinset_eq_boxFinset (d N K : ℕ) :
    cubeFinset d N K = boxFinset d K (N + 1) := by
  ext x; simp only [mem_cubeFinset, mem_hypercubeLattice, mem_boxFinset]
  constructor <;> intro h k i <;> have := h k i <;> omega

private lemma boxFinset_mono {d K m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    boxFinset d K m₁ ⊆ boxFinset d K m₂ := fun _ hx ↦
  mem_boxFinset.mpr fun k i ↦ ⟨(mem_boxFinset.mp hx k i).1,
    (mem_boxFinset.mp hx k i).2.trans_le (by exact_mod_cast h)⟩

private lemma card_boxFinset_filter_mul (d K t m : ℕ) (hm : 1 ≤ m)
    (P : (Fin K → Fin d → ℤ) → Prop) [DecidablePred P]
    (hP : ∀ x, P x ↔ P (fun k i ↦ x k i % (m : ℤ))) :
    ((boxFinset d K (t * m)).filter P).card =
      t ^ (d * K) * ((boxFinset d K m).filter P).card := by
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
  have hmul : ((boxFinset d K t) ×ˢ ((boxFinset d K m).filter P)).card =
      t ^ (d * K) * ((boxFinset d K m).filter P).card := by
    rw [Finset.card_product, card_boxFinset]
  rw [← hmul]
  refine Finset.card_bij (fun x _ ↦ (fun k i ↦ x k i / (m : ℤ), fun k i ↦ x k i % (m : ℤ)))
    (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, mem_boxFinset, Finset.mem_product] at hx ⊢
    refine ⟨fun k i ↦ ⟨Int.ediv_nonneg (hx.1 k i).1 hm0.le,
        (Int.ediv_lt_iff_lt_mul hm0).mpr (by simpa [Nat.cast_mul] using (hx.1 k i).2)⟩,
      ⟨fun k i ↦ ⟨Int.emod_nonneg _ hm0.ne', Int.emod_lt_of_pos _ hm0⟩, (hP x).mp hx.2⟩⟩
  · funext k i
    have h1 := congr_fun (congr_fun (Prod.ext_iff.mp hxy).1 k) i
    have h2 := congr_fun (congr_fun (Prod.ext_iff.mp hxy).2 k) i
    dsimp only at h1 h2
    rw [← Int.mul_ediv_add_emod (x k i) m, ← Int.mul_ediv_add_emod (y k i) m, h1, h2]
  · refine ⟨fun k i ↦ (m : ℤ) * p.1 k i + p.2 k i, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, mem_boxFinset] at hp ⊢
      refine ⟨fun k i ↦ ⟨add_nonneg (mul_nonneg hm0.le (hp.1 k i).1) (hp.2.1 k i).1, ?_⟩,
        (hP _).mpr ?_⟩
      · have h1 := hp.1 k i; have h2 := hp.2.1 k i
        have hlt : (m : ℤ) * p.1 k i + p.2 k i < (m : ℤ) * (p.1 k i + 1) := by linarith
        have hle : (m : ℤ) * (p.1 k i + 1) ≤ (t : ℤ) * m := by
          rw [mul_comm (t : ℤ) m]; exact mul_le_mul_of_nonneg_left (by omega) hm0.le
        exact_mod_cast hlt.trans_le hle
      · have hmod : (fun k i ↦ ((m : ℤ) * p.1 k i + p.2 k i) % (m : ℤ)) = p.2 := by
          funext k i; rw [Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (hp.2.1 k i).1 (hp.2.1 k i).2]
        rw [hmod]
        exact hp.2.2
    · have hp2 := mem_boxFinset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
      ext k i <;> simp only [Int.mul_add_ediv_left _ _ hm0.ne', Int.mul_add_emod_self_left,
        Int.ediv_eq_zero_of_lt (hp2 k i).1 (hp2 k i).2,
        Int.emod_eq_of_lt (hp2 k i).1 (hp2 k i).2, add_zero]

private lemma periodic_box_splitting (d N K m : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K) (hm : 1 ≤ m)
    (P : (Fin K → Fin d → ℤ) → Prop) [DecidablePred P]
    (hP : ∀ x, P x ↔ P (fun k i ↦ x k i % (m : ℤ))) :
    |(((cubeFinset d N K).filter P).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K -
        (((boxFinset d K m).filter P).card : ℝ) / (m : ℝ) ^ (d * K)| ≤
      2 * (d : ℝ) * K * m / (N + 1 : ℝ) := by
  let prob : ℝ :=
    (((cubeFinset d N K).filter P).card : ℝ) / ((hypercubeLattice d N).card : ℝ) ^ K
  let rho : ℝ := (((boxFinset d K m).filter P).card : ℝ) / (m : ℝ) ^ (d * K)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hM_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hcube_card : ((hypercubeLattice d N).card : ℝ) ^ K = (N + 1 : ℝ) ^ (d * K) := by
    rw [card_hypercubeLattice]; push_cast; rw [← pow_mul]
  have hprob_bounds : 0 ≤ prob ∧ prob ≤ 1 := ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by
      exact_mod_cast (Finset.card_filter_le (cubeFinset d N K) P).trans_eq (card_cubeFinset d N K))
      (by positivity)⟩
  have hrho_bounds : 0 ≤ rho ∧ rho ≤ 1 := ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by
      exact_mod_cast (Finset.card_filter_le (boxFinset d K m) P).trans_eq (card_boxFinset d K m))
      (by positivity)⟩
  have hdiff_le_one : |prob - rho| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  by_cases hbig : 1 ≤ (d : ℝ) * K * m / (N + 1 : ℝ)
  · refine hdiff_le_one.trans ?_
    rw [show 2 * (d : ℝ) * K * m / (N + 1 : ℝ) = 2 * ((d : ℝ) * K * m / (N + 1 : ℝ)) by ring]
    linarith
  · rw [not_le] at hbig
    let q : ℕ := (N + 1) / m
    have hqm : q * m ≤ N + 1 := Nat.div_mul_le_self (N + 1) m
    have hqm_lt : N + 1 < (q + 1) * m := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    have hcard₁ : (q : ℝ) ^ (d * K) * (((boxFinset d K m).filter P).card : ℝ) ≤
        ((cubeFinset d N K).filter P).card := by
      have hsub1 : boxFinset d K (q * m) ⊆ cubeFinset d N K := by
        rw [cubeFinset_eq_boxFinset]; exact boxFinset_mono hqm
      have h1 := Finset.card_le_card (Finset.filter_subset_filter P hsub1)
      rw [card_boxFinset_filter_mul d K q m hm P hP] at h1
      exact_mod_cast h1
    have hcard₂ : (((cubeFinset d N K).filter P).card : ℝ) ≤
        ((q : ℝ) + 1) ^ (d * K) * (((boxFinset d K m).filter P).card : ℝ) := by
      have hsub2 : cubeFinset d N K ⊆ boxFinset d K ((q + 1) * m) := by
        rw [cubeFinset_eq_boxFinset]; exact boxFinset_mono hqm_lt.le
      have h2 := Finset.card_le_card (Finset.filter_subset_filter P hsub2)
      rw [card_boxFinset_filter_mul d K (q + 1) m hm P hP] at h2
      exact_mod_cast h2
    have hlow : ((q : ℝ) * m / (N + 1 : ℝ)) ^ (d * K) * rho ≤ prob := by
      dsimp only [prob, rho]
      rw [hcube_card, div_pow, mul_pow, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hcard₁, show (0 : ℝ) ≤ (m : ℝ) ^ (d * K) * (N + 1 : ℝ) ^ (d * K) by positivity]
    have hupp : prob ≤ (((q + 1 : ℝ) * m / (N + 1 : ℝ)) ^ (d * K)) * rho := by
      dsimp only [prob, rho]
      rw [hcube_card, div_pow, mul_pow, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hcard₂, show (0 : ℝ) ≤ (N + 1 : ℝ) ^ (d * K) * (m : ℝ) ^ (d * K) by positivity]
    let eps : ℝ := (d : ℝ) * K * m / (N + 1 : ℝ)
    have heps_nonneg : 0 ≤ eps := by positivity
    have hδ_le : (m : ℝ) / (N + 1 : ℝ) ≤ 1 := by
      have hdK : (1 : ℝ) ≤ (d : ℝ) * K := by exact_mod_cast Nat.mul_le_mul hd hK
      calc (m : ℝ) / (N + 1 : ℝ) ≤ ((d : ℝ) * K) * m / (N + 1 : ℝ) := by
            rw [← one_mul ((m : ℝ) / _), ← mul_div_assoc]; gcongr
        _ ≤ 1 := hbig.le
    have hq_ge : 1 - (m : ℝ) / (N + 1 : ℝ) ≤ (q : ℝ) * m / (N + 1 : ℝ) := by
      have : (N + 1 : ℝ) < ((q : ℝ) + 1) * m := by exact_mod_cast hqm_lt
      rw [sub_le_iff_le_add, ← add_div, one_le_div hM_pos]; linarith
    have heps_eq : (d * K : ℕ) * ((m : ℝ) / (N + 1 : ℝ)) = eps := by push_cast [eps]; ring
    have hbern : 1 - eps ≤ ((q : ℝ) * m / (N + 1 : ℝ)) ^ (d * K) := by
      have h1 := one_add_mul_le_pow (a := -((m : ℝ) / (N + 1 : ℝ))) (by linarith) (d * K)
      have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hδ_le) hq_ge (d * K)
      simp only [← sub_eq_add_neg, mul_neg] at h1
      linarith
    have hq_le : (q + 1 : ℝ) * m / (N + 1 : ℝ) ≤ 1 + (m : ℝ) / (N + 1 : ℝ) := by
      have hqmR : (q : ℝ) * m ≤ (N + 1 : ℝ) := by exact_mod_cast hqm
      calc (q + 1 : ℝ) * m / (N + 1 : ℝ) = ((q : ℝ) * m + m) / (N + 1 : ℝ) := by ring
        _ ≤ ((N + 1 : ℝ) + m) / (N + 1 : ℝ) := by gcongr
        _ = 1 + (m : ℝ) / (N + 1 : ℝ) := by rw [add_div, div_self hM_pos.ne']
    have hexp_upp : ((q + 1 : ℝ) * m / (N + 1 : ℝ)) ^ (d * K) ≤ 1 + 2 * eps := by
      have h1 := pow_le_pow_left₀ (by positivity) hq_le (d * K)
      have h2 : (1 + (m : ℝ) / (N + 1 : ℝ)) ^ (d * K) ≤ Real.exp eps := by
        calc (1 + (m : ℝ) / (N + 1 : ℝ)) ^ (d * K)
            ≤ (Real.exp ((m : ℝ) / (N + 1 : ℝ))) ^ (d * K) := by
              gcongr; linarith [Real.add_one_le_exp ((m : ℝ) / (N + 1 : ℝ))]
          _ = Real.exp eps := by rw [← Real.exp_nat_mul, heps_eq]
      have h3 := Real.abs_exp_sub_one_le (x := eps)
        (by rw [abs_of_nonneg heps_nonneg]; exact hbig.le)
      rw [abs_of_nonneg heps_nonneg] at h3
      linarith [(abs_le.mp h3).2]
    have heps_rho : rho * eps ≤ eps := mul_le_of_le_one_left heps_nonneg hrho_bounds.2
    have hlow' : rho - 2 * eps ≤ prob := by
      have h1 := (mul_le_mul_of_nonneg_right hbern hrho_bounds.1).trans hlow
      have h2 : (1 - eps) * rho = rho - rho * eps := by ring
      linarith
    have hupp' : prob ≤ rho + 2 * eps := by
      have h1 := hupp.trans (mul_le_mul_of_nonneg_right hexp_upp hrho_bounds.1)
      have h2 : (1 + 2 * eps) * rho = rho + 2 * (rho * eps) := by ring
      linarith
    have hres : |prob - rho| ≤ 2 * eps := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact hres.trans_eq (by dsimp only [eps]; ring)

private lemma crt_prime_prod_count {d K : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (Q : ∀ p : ℕ, (Fin K → Fin d → ZMod p) → Prop) [∀ p, DecidablePred (Q p)] :
    ((boxFinset d K (∏ p ∈ S, p)).filter
        (fun x ↦ ∀ p ∈ S, Q p (fun k i ↦ (x k i : ZMod p)))).card =
      ∏ p ∈ S, ((boxFinset d K p).filter
        (fun x ↦ Q p (fun k i ↦ (x k i : ZMod p)))).card := by
  classical
  let m : ℕ := ∏ p ∈ S, p
  have hm_pos : 0 < m := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  have : NeZero m := ⟨hm_pos.ne'⟩
  let a : S → ℕ := Subtype.val
  have hcop : Pairwise (Function.onFun Nat.Coprime a) := fun p q hpq ↦
    (Nat.coprime_primes (hS p.1 p.2) (hS q.1 q.2)).mpr fun h ↦ hpq (Subtype.ext h)
  have hm_eq : ∏ p : S, a p = m := Finset.prod_coe_sort S id
  let eZ : ZMod m ≃+* Π p : S, ZMod (a p) :=
    (ZMod.ringEquivCongr hm_eq.symm).trans (ZMod.prodEquivPi a hcop)
  have heZ_apply : ∀ (z : ℤ) (p : S), eZ (z : ZMod m) p = (z : ZMod p.1) := fun z p ↦ by
    have h1 : (ZMod.ringEquivCongr hm_eq.symm) (z : ZMod m) = (z : ZMod (∏ p : S, a p)) :=
      map_intCast (ZMod.ringEquivCongr hm_eq.symm) z
    simp only [eZ, RingEquiv.trans_apply, h1, ZMod.prodEquivPi_apply]
    exact map_intCast (ZMod.castHom _ _) z
  have heq_zmod : ∀ (f : S → ℤ) (p : S),
      (((eZ.symm (fun q ↦ (f q : ZMod q.1))).val : ℤ) : ZMod p.1) = (f p : ZMod p.1) := by
    intro f p
    have hfull := congr_fun (eZ.apply_symm_apply (fun q ↦ (f q : ZMod q.1))) p
    have heq_m : (((eZ.symm (fun q ↦ (f q : ZMod q.1))).val : ℤ) : ZMod m) =
        eZ.symm (fun q ↦ (f q : ZMod q.1)) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    calc (((eZ.symm (fun q ↦ (f q : ZMod q.1))).val : ℤ) : ZMod p.1)
        = eZ (((eZ.symm (fun q ↦ (f q : ZMod q.1))).val : ℤ) : ZMod m) p := (heZ_apply _ p).symm
      _ = (f p : ZMod p.1) := by rw [heq_m]; exact hfull
  let boxQ : ℕ → Finset (Fin K → Fin d → ℤ) := fun p ↦
    (boxFinset d K p).filter (fun x ↦ Q p (fun k i ↦ (x k i : ZMod p)))
  have hprod_eq : ∏ p ∈ S, (boxQ p).card = Fintype.card (Π p : S, boxQ p.1) := by
    rw [Fintype.card_pi, ← Finset.prod_coe_sort S _]
    exact Finset.prod_congr rfl fun p _ ↦ (Fintype.card_coe _).symm
  rw [hprod_eq, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x p ↦ ⟨fun k i ↦ x.1 k i % (p.1 : ℤ), by
        have hp_pos : (0 : ℤ) < p.1 := by exact_mod_cast (hS p.1 p.2).pos
        refine Finset.mem_filter.mpr ⟨mem_boxFinset.mpr fun k i ↦
          ⟨Int.emod_nonneg _ hp_pos.ne', Int.emod_lt_of_pos _ hp_pos⟩, ?_⟩
        simpa only [ZMod.intCast_mod] using (Finset.mem_filter.mp x.2).2 p.1 p.2⟩
      invFun := fun y ↦ ⟨fun k i ↦ ((eZ.symm (fun p ↦ ((y p).1 k i : ZMod p.1))).val : ℤ), by
        rw [Finset.mem_filter, mem_boxFinset]
        refine ⟨fun k i ↦ ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩, fun p hp ↦ ?_⟩
        have hfun : (fun k i ↦
            (((eZ.symm (fun q ↦ ((y q).1 k i : ZMod q.1))).val : ℤ) : ZMod p)) =
            fun k i ↦ ((y ⟨p, hp⟩).1 k i : ZMod p) :=
          funext fun k ↦ funext fun i ↦ heq_zmod (fun q ↦ (y q).1 k i) ⟨p, hp⟩
        rw [hfun]; exact (Finset.mem_filter.mp (y ⟨p, hp⟩).2).2⟩
      left_inv := fun x ↦ by
        refine Subtype.ext (funext fun k ↦ funext fun i ↦ ?_)
        have hx := mem_boxFinset.mp (Finset.mem_filter.mp x.2).1 k i
        have heq : (fun p : S ↦ (((x.1 k i % (p.1 : ℤ)) : ℤ) : ZMod p.1)) =
            eZ (x.1 k i : ZMod m) := funext fun p ↦ by rw [ZMod.intCast_mod, heZ_apply]
        dsimp only; rw [heq, RingEquiv.symm_apply_apply, ZMod.val_intCast,
          Int.emod_eq_of_lt hx.1 hx.2]
      right_inv := fun y ↦ by
        refine funext fun p ↦ Subtype.ext (funext fun k ↦ funext fun i ↦ ?_)
        have : NeZero p.1 := ⟨(hS p.1 p.2).ne_zero⟩
        have hy := mem_boxFinset.mp (Finset.mem_filter.mp (y p).2).1 k i
        have hval := congr_arg (fun z : ZMod p.1 ↦ (z.val : ℤ))
          (heq_zmod (fun q ↦ (y q).1 k i) p)
        rw [ZMod.val_intCast, ZMod.val_intCast, Int.emod_eq_of_lt hy.1 hy.2] at hval
        exact hval }

/-- Exact proportion of $K$-tuples in `boxFinset d K p` whose reductions modulo $p$ are pairwise
distinct equals `localFactor d K p`. -/
theorem card_box_injective_zmod_eq {d K p : ℕ} (hp : 2 ≤ p) (hKp : K ≤ p ^ d) :
    (((boxFinset d K p).filter
        (fun x ↦ Function.Injective (fun k i ↦ (x k i : ZMod p)))).card : ℝ) /
        (p : ℝ) ^ (d * K) =
      localFactor d K p := by
  have : NeZero p := ⟨by omega⟩
  have hinj_iff : ∀ x ∈ boxFinset d K p,
      Function.Injective (fun k i ↦ (x k i : ZMod p)) ↔ Function.Injective x := by
    intro x hx
    have hcast : ∀ k₁ k₂,
        (fun i ↦ (x k₁ i : ZMod p)) = (fun i ↦ (x k₂ i : ZMod p)) ↔ x k₁ = x k₂ := fun k₁ k₂ ↦
      ⟨fun h ↦ funext fun i ↦ by
        have h1 := mem_boxFinset.mp hx k₁ i; have h2 := mem_boxFinset.mp hx k₂ i
        have hv : ((x k₁ i : ZMod p).val : ℤ) = ((x k₂ i : ZMod p).val : ℤ) := by
          rw [congr_fun h i]
        rw [ZMod.val_intCast, ZMod.val_intCast, Int.emod_eq_of_lt h1.1 h1.2,
          Int.emod_eq_of_lt h2.1 h2.2] at hv
        exact_mod_cast hv, fun h ↦ by rw [h]⟩
    exact ⟨fun h k₁ k₂ hk ↦ h ((hcast k₁ k₂).mpr hk), fun h k₁ k₂ hk ↦ h ((hcast k₁ k₂).mp hk)⟩
  have hcard_emb : ((boxFinset d K p).filter
      (fun x ↦ Function.Injective (fun k i ↦ (x k i : ZMod p)))).card =
      (p ^ d).descFactorial K := by
    have heq : ((boxFinset d K p).filter
        (fun x ↦ Function.Injective (fun k i ↦ (x k i : ZMod p)))).card =
        Fintype.card (Fin K ↪ (Fin d → Fin p)) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨fun k i ↦ ⟨(x.1 k i).toNat, by
              have h := mem_boxFinset.mp (Finset.mem_filter.mp x.2).1 k i; omega⟩,
            fun k₁ k₂ hk ↦ (hinj_iff x.1 (Finset.mem_filter.mp x.2).1).mp
              (Finset.mem_filter.mp x.2).2 (funext fun i ↦ by
                have h1 := mem_boxFinset.mp (Finset.mem_filter.mp x.2).1 k₁ i
                have h2 := mem_boxFinset.mp (Finset.mem_filter.mp x.2).1 k₂ i
                have hi := congr_arg (Nat.cast : ℕ → ℤ) (Fin.mk.inj (congr_fun hk i))
                rwa [Int.toNat_of_nonneg h1.1, Int.toNat_of_nonneg h2.1] at hi)⟩
          invFun := fun f ↦ ⟨fun k i ↦ ((f k i).1 : ℤ), Finset.mem_filter.mpr
            ⟨mem_boxFinset.mpr fun k i ↦ ⟨by omega, by exact_mod_cast (f k i).2⟩,
              (hinj_iff _ (mem_boxFinset.mpr fun k i ↦
                ⟨by omega, by exact_mod_cast (f k i).2⟩)).mpr
                fun k₁ k₂ hk ↦ f.injective (funext fun i ↦ Fin.ext
                  (by exact_mod_cast congr_fun hk i))⟩⟩
          left_inv := fun x ↦ by
            refine Subtype.ext (funext fun k ↦ funext fun i ↦ ?_)
            have h := mem_boxFinset.mp (Finset.mem_filter.mp x.2).1 k i
            exact Int.toNat_of_nonneg h.1
          right_inv := fun f ↦ by ext k i; exact Int.toNat_natCast _ }
    simp only [heq, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin]
  rw [hcard_emb, Nat.descFactorial_eq_prod_range]
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (by exact_mod_cast (by omega : 0 < p)) d
  have hden : (p : ℝ) ^ (d * K) = ∏ _k ∈ Finset.range K, (p : ℝ) ^ d := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul]
  rw [hden, Nat.cast_prod, ← Finset.prod_div_distrib]
  have hcast : ∏ k ∈ Finset.range K, ((p ^ d - k : ℕ) : ℝ) / (p : ℝ) ^ d =
      ∏ k ∈ Finset.range K, (1 - (k : ℝ) / (p : ℝ) ^ d) :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [Nat.cast_sub ((Finset.mem_range.mp hk).le.trans hKp), Nat.cast_pow, sub_div,
        div_self hp_pos.ne']
  rw [hcast, localFactor]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [← Nat.Ico_zero_eq_range, ← Finset.insert_Ico_succ_left_eq_Ico hK,
      Finset.prod_insert (by simp)]
    simp

private lemma card_box_not_injective_zmod_eq {d K p : ℕ} (hp : 2 ≤ p) (hKp : K ≤ p ^ d) :
    (((boxFinset d K p).filter
        (fun x ↦ ¬ Function.Injective (fun k i ↦ (x k i : ZMod p)))).card : ℝ) /
        (p : ℝ) ^ (d * K) =
      1 - localFactor d K p := by
  have htot := Finset.card_filter_add_card_filter_not (s := boxFinset d K p)
    (p := fun x ↦ Function.Injective (fun k i ↦ (x k i : ZMod p)))
  rw [card_boxFinset] at htot
  have htotR : (((boxFinset d K p).filter
      (fun x ↦ Function.Injective (fun k i ↦ (x k i : ZMod p)))).card : ℝ) +
      (((boxFinset d K p).filter
        (fun x ↦ ¬ Function.Injective (fun k i ↦ (x k i : ZMod p)))).card : ℝ) =
      (p : ℝ) ^ (d * K) := by exact_mod_cast htot
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (d * K) := pow_pos (by exact_mod_cast (by omega : 0 < p)) _
  rw [← card_box_injective_zmod_eq hp hKp]
  field_simp [hp_pos.ne']
  linarith

private lemma per_dvd_iff_mod {d K : ℕ} (m p : ℕ) (hpm : p ∣ m)
    (x : Fin K → Fin d → ℤ) (i j : Fin K) :
    (∀ l : Fin d, (p : ℤ) ∣ x i l - x j l) ↔
      ∀ l : Fin d, (p : ℤ) ∣ x i l % (m : ℤ) - x j l % (m : ℤ) := by
  have hp_m : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
  refine forall_congr' fun l ↦ ?_
  have hmod : (x i l % (m : ℤ) - x j l % (m : ℤ)) ≡ x i l - x j l [ZMOD p] :=
    ((Int.mod_modEq (x i l) m).of_dvd hp_m).sub ((Int.mod_modEq (x j l) m).of_dvd hp_m)
  exact ⟨fun h ↦ hmod.dvd_iff.mpr h, fun h ↦ hmod.dvd_iff.mp h⟩

private lemma inj_zmod_iff_forall_not_dvd {d K : ℕ} (p : ℕ) (x : Fin K → Fin d → ℤ) :
    (∀ i j : Fin K, i ≠ j → ¬ ∀ l : Fin d, (p : ℤ) ∣ x i l - x j l) ↔
      Function.Injective (fun k l ↦ (x k l : ZMod p)) := by
  constructor
  · intro h i j hij
    by_contra hne
    refine h i j hne fun l ↦ ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact congr_fun hij l
  · intro h i j hij hdvd
    refine hij (h (funext fun l ↦ ?_))
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd l

/-- Quantitative periodic CRT bound for $K$-tuples in `cubeFinset d N K` that are pairwise
distinct modulo every prime $p \in G$ and have a collision modulo every prime $p \in B$. -/
theorem periodic_crt_box_bound {d N K : ℕ} (hd : 1 ≤ d) (hK1 : 1 ≤ K) (hK : K ≤ 2 ^ d)
    (G B : Finset ℕ) (hG : ∀ p ∈ G, p.Prime) (hB : ∀ p ∈ B, p.Prime) (hGB : Disjoint G B) :
    |(((cubeFinset d N K).filter (fun x ↦
        (∀ p ∈ G, ∀ i j : Fin K, i ≠ j → ¬ ∀ l : Fin d, (p : ℤ) ∣ x i l - x j l) ∧
        (∀ p ∈ B, ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (p : ℤ) ∣ x i l - x j l))).card : ℝ) /
          ((hypercubeLattice d N).card : ℝ) ^ K -
        (∏ p ∈ G, localFactor d K p) * (∏ p ∈ B, (1 - localFactor d K p))| ≤
      2 * (d : ℝ) * K * ((∏ p ∈ G ∪ B, p : ℕ) : ℝ) / (N + 1 : ℝ) := by
  classical
  let m : ℕ := ∏ p ∈ G ∪ B, p
  have hS : ∀ p ∈ G ∪ B, p.Prime := fun p hp ↦
    (Finset.mem_union.mp hp).elim (hG p) (hB p)
  have hm_pos : 1 ≤ m := Finset.prod_pos fun p hp ↦ (hS p hp).pos
  let P : (Fin K → Fin d → ℤ) → Prop := fun x ↦
    (∀ p ∈ G, ∀ i j : Fin K, i ≠ j → ¬ ∀ l : Fin d, (p : ℤ) ∣ x i l - x j l) ∧
    (∀ p ∈ B, ∃ i j : Fin K, i ≠ j ∧ ∀ l : Fin d, (p : ℤ) ∣ x i l - x j l)
  have hper : ∀ x, P x ↔ P (fun k l ↦ x k l % (m : ℤ)) := fun x ↦
    and_congr (forall₂_congr fun p hp ↦ forall₃_congr fun i j _ ↦ not_congr
        (per_dvd_iff_mod m p (Finset.dvd_prod_of_mem id (Finset.mem_union_left B hp)) x i j))
      (forall₂_congr fun p hp ↦ exists₂_congr fun i j ↦ and_congr Iff.rfl
        (per_dvd_iff_mod m p (Finset.dvd_prod_of_mem id (Finset.mem_union_right G hp)) x i j))
  let Qmix : ∀ p : ℕ, (Fin K → Fin d → ZMod p) → Prop :=
    fun p y ↦ if p ∈ G then Function.Injective y else ¬ Function.Injective y
  have hfilter_eq : (boxFinset d K m).filter P =
      (boxFinset d K (∏ p ∈ G ∪ B, p)).filter
        (fun x ↦ ∀ p ∈ G ∪ B, Qmix p (fun k l ↦ (x k l : ZMod p))) := by
    ext x
    simp only [Finset.mem_filter]
    refine and_congr Iff.rfl ?_
    simp only [Finset.mem_union, P, Qmix]
    constructor
    · rintro ⟨hGx, hBx⟩ p (hpG | hpB)
      · simp only [hpG, ↓reduceIte]; exact (inj_zmod_iff_forall_not_dvd p x).mp (hGx p hpG)
      · simp only [Finset.disjoint_right.mp hGB hpB, ↓reduceIte]
        intro hinj
        obtain ⟨i, j, hij, hdvd⟩ := hBx p hpB
        exact ((inj_zmod_iff_forall_not_dvd p x).mpr hinj i j hij) hdvd
    · intro hall
      refine ⟨fun p hpG ↦ (inj_zmod_iff_forall_not_dvd p x).mpr (by
          simpa [hpG] using hall p (Or.inl hpG)), fun p hpB ↦ ?_⟩
      have hninj : ¬ Function.Injective (fun k l ↦ (x k l : ZMod p)) := by
        simpa [Finset.disjoint_right.mp hGB hpB] using hall p (Or.inr hpB)
      by_contra hnone; push Not at hnone
      exact hninj ((inj_zmod_iff_forall_not_dvd p x).mp fun i j hij hdvd ↦ by
        obtain ⟨l, hl⟩ := hnone i j hij; exact hl (hdvd l))
  have hcrt : ((boxFinset d K m).filter P).card =
      ∏ p ∈ G ∪ B, ((boxFinset d K p).filter
        (fun x ↦ Qmix p (fun k l ↦ (x k l : ZMod p)))).card := by
    rw [hfilter_eq]
    convert crt_prime_prod_count (G ∪ B) hS Qmix
  have hrho : (((boxFinset d K m).filter P).card : ℝ) / (m : ℝ) ^ (d * K) =
      (∏ p ∈ G, localFactor d K p) * (∏ p ∈ B, (1 - localFactor d K p)) := by
    rw [hcrt]
    have hm_pow : (m : ℝ) ^ (d * K) = ∏ p ∈ G ∪ B, (p : ℝ) ^ (d * K) := by
      simp [m, Nat.cast_prod, Finset.prod_pow]
    rw [hm_pow, Nat.cast_prod, ← Finset.prod_div_distrib, Finset.prod_union hGB]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      simpa [Qmix, hp] using card_box_injective_zmod_eq (hG p hp).two_le
        (hK.trans (Nat.pow_le_pow_left (hG p hp).two_le d))
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      simpa [Qmix, Finset.disjoint_right.mp hGB hp] using
        card_box_not_injective_zmod_eq (hB p hp).two_le
          (hK.trans (Nat.pow_le_pow_left (hB p hp).two_le d))
  have hbox := periodic_box_splitting d N K m hd hK1 hm_pos P hper
  rwa [hrho] at hbox

end Papers.arxiv_2204_03147

end
