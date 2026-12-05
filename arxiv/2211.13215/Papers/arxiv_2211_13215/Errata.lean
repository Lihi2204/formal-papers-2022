module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, "Partial Liouville sums over
   divisors", arXiv:2211.13215, https://arxiv.org/abs/2211.13215. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13215.Defs

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Statement Discrepancies, Counterexamples, and Repaired Identities for `arXiv:2211.13215`

This module formalizes compiling counterexamples and repaired statements for the two compiled
results in Milo Moses, *Partial Liouville sums over divisors* (`arXiv:2211.13215`) whose printed
statements exhibit exact mathematical discrepancies:

1. **Lemma (`\label{LEMMA}` in `Partial_Sums.tex`)**: the printed identity
   $g_x(q) = x^{-1} \sum_{b \bmod q}^* S_x(b / q)$ carries a spurious outer factor of $x^{-1}$
   (since $S_x(b / q)$ already normalizes by $x^{-1}$). We construct an explicit $O(1)$-bounded
   counterexample at $x = 2$, $q = 1$, and prove the repaired identity
   $g_x(q) = \sum_{b \bmod q}^* S_x(b / q)$ for both zero-indexed ($n \ge 0$) and positive-indexed
   ($n \ge 1$) sequences via Ramanujan divisor orthogonality and Möbius inversion.
2. **Proposition (`\label{condition}` in `Partial_Sums.tex`)**: when $a_{n,x}$ is permitted to
   depend on $x$, the printed equivalence between convergence of
   $x^{-1} \sum_{1 \le n < x} a_{n,x} L(n, z)$ for all $z$ and convergence of
   $x^{-1} \sum_{1 \le n < x} a_{qn,x}$ for all $q \ge 1$ fails in both directions even under the
   standing uniform bound $|a_{n,x}| \le 1$ (since $L(n, z)$ probes $a_{qn,x}$ on $1 \le n < x / q$
   rather than $1 \le n < x$). We construct $O(1)$-bounded counterexamples to both implications,
   prove the repaired equivalence using the cutoff $1 \le n < x / q$ (used unconditionally by the
   main theorem), and prove the printed equivalence verbatim when $a_n$ is independent of $x$.

## Main declarations

- `Papers.«arxiv-2211.13215».lemma_printed_counterexample`,
  `Papers.«arxiv-2211.13215».not_lemma_printed`: disproof of the printed outer $x^{-1}$ factor in
  Lemma 1.
- `Papers.«arxiv-2211.13215».moebiusAvgSumFromZero_eq_sum_coprime`,
  `Papers.«arxiv-2211.13215».moebiusAvgSumFromZero_eq_sum_Icc_coprime`,
  `Papers.«arxiv-2211.13215».moebiusAvgSumFromZero_eq_sum_units`,
  `Papers.«arxiv-2211.13215».moebiusAvgSum_eq_sum_Icc_coprime`: repaired identities for $g_x(q)$.
- `Papers.«arxiv-2211.13215».proposition_forward_counterexample`,
  `Papers.«arxiv-2211.13215».proposition_backward_counterexample`,
  `Papers.«arxiv-2211.13215».not_proposition_printed`: bounded counterexamples refuting both
  directions of Proposition 1 for $x$-dependent sequences $a_{n,x}$.
- `Papers.«arxiv-2211.13215».tendsto_avgMultipleSum_of_tendsto_mul_liouvillePartialSum`,
  `Papers.«arxiv-2211.13215».exists_tendsto_mul_liouvillePartialSum_iff`,
  `Papers.«arxiv-2211.13215».exists_tendsto_mul_liouvillePartialSum_iff_of_indep`: repaired
  equivalence for general $(a_{n,x})_{n \ge 1}$ and verbatim equivalence for $x$-independent
  $(a_n)_{n \ge 1}$.

## Source correspondence

- `Partial-Liouville-Sums.tex`:
  - Lemma 2.1: `not_lemma_printed`, `moebiusAvgSumFromZero_eq_sum_coprime`,
    `moebiusAvgSumFromZero_eq_sum_Icc_coprime`, `moebiusAvgSumFromZero_eq_sum_units`,
    `moebiusAvgSum_eq_sum_Icc_coprime`.
  - Proposition 1: `not_proposition_printed`, `exists_tendsto_mul_liouvillePartialSum_iff`,
    `exists_tendsto_mul_liouvillePartialSum_iff_of_indep`.
-/

@[expose] public section

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2211_13215

/-! ### Lemma 1: Disproof of outer `x⁻¹` and repaired Ramanujan-sum identity -/

/-- Explicit bounded counterexample refuting the spurious outer $x^{-1}$ factor in the
Ramanujan-sum identity at $x = 2$, $q = 1$, with $a_{1,2} = 1$ and $a_{n,x} = 0$ otherwise. -/
theorem lemma_printed_counterexample :
    ∃ (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ),
      (∀ n y, ‖a n y‖ ≤ 1) ∧ 0 < x ∧ 1 ≤ q ∧
        moebiusAvgSumFromZero a x q ≠
          (x : ℂ)⁻¹ * ∑ b ∈ (Finset.range q).filter (Nat.Coprime · q),
            expAvgSumFromZero a x ((b : ℝ) / q) := by
  let a : ℕ → ℝ → ℂ := fun n _ ↦ if n = 1 then 1 else 0
  refine ⟨a, 2, 1, fun n _ ↦ ?_, by norm_num, le_rfl, ?_⟩
  · dsimp only [a]; split_ifs <;> norm_num
  · have hlhs : moebiusAvgSumFromZero a 2 1 = (1 : ℂ) / 2 := by
      simp [moebiusAvgSumFromZero_def, avgMultipleSumFromZero_def, a]
    have hfilter : (Finset.range 1).filter (Nat.Coprime · 1) = {0} := by decide
    have hrhs : ((2 : ℝ) : ℂ)⁻¹ * ∑ b ∈ (Finset.range 1).filter (Nat.Coprime · 1),
          expAvgSumFromZero a 2 ((b : ℝ) / ((1 : ℕ) : ℝ)) = (1 : ℂ) / 4 := by
      rw [hfilter, Finset.sum_singleton]
      simp [expAvgSumFromZero_def, a]
      norm_num
    rw [hlhs, hrhs]
    norm_num

/-- Negation of the $g_x(q)$ identity with a spurious outer factor $x^{-1}$, even when
restricted to uniformly bounded sequences. -/
theorem not_lemma_printed :
    ¬ (∀ (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ),
      (∀ n y, ‖a n y‖ ≤ 1) → 0 < x → 1 ≤ q →
      moebiusAvgSumFromZero a x q =
        (x : ℂ)⁻¹ * ∑ b ∈ (Finset.range q).filter (Nat.Coprime · q),
          expAvgSumFromZero a x ((b : ℝ) / q)) := by
  intro h
  obtain ⟨a, x, q, hbd, hx, hq, hne⟩ := lemma_printed_counterexample
  exact hne (h a x q hbd hx hq)

/-- Asymptotic disproof of the spurious outer $x^{-1}$ factor in $g_x(q)$: for the constant
sequence $a_{n,x} = 1$ and $q = 1$, $g_x(1) \to 1$ while $x^{-1} S_x(0 / 1) \to 0$ as
$x \to \infty$. -/
theorem lemma_printed_asymptotic_counterexample :
    let a : ℕ → ℝ → ℂ := fun _ _ ↦ 1
    Tendsto (fun x : ℝ ↦ moebiusAvgSumFromZero a x 1) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ ↦
      (x : ℂ)⁻¹ * ∑ b ∈ (Finset.range 1).filter (Nat.Coprime · 1),
        expAvgSumFromZero a x ((b : ℝ) / 1)) atTop (𝓝 0) := by
  intro a
  have hceil_div : Tendsto (fun x : ℝ ↦ ((⌈x⌉₊ : ℝ) / x : ℂ)) atTop (𝓝 1) := by
    have hreal : Tendsto (fun x : ℝ ↦ (⌈x⌉₊ : ℝ) / x) atTop (𝓝 1) := by
      have hhi : Tendsto (fun x : ℝ ↦ 1 + 1 / x) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      rw [add_zero] at hhi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact (one_le_div hx).mpr (Nat.le_ceil x)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hlt := Nat.ceil_lt_add_one hx.le
        rw [show 1 + 1 / x = (x + 1) / x by field_simp [hx.ne']]
        exact div_le_div_of_nonneg_right hlt.le hx.le
    have hc : Tendsto (fun x : ℝ ↦ (((⌈x⌉₊ : ℝ) / x : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    refine hc.congr fun x ↦ ?_
    push_cast
    rfl
  have hf1 : (fun x : ℝ ↦ moebiusAvgSumFromZero a x 1) =
      fun x : ℝ ↦ ((⌈x⌉₊ : ℝ) / x : ℂ) := by
    funext x
    simp [moebiusAvgSumFromZero_def, avgMultipleSumFromZero_def, a, div_eq_mul_inv, mul_comm]
  have hrhs : (fun x : ℝ ↦
      (x : ℂ)⁻¹ * ∑ b ∈ (Finset.range 1).filter (Nat.Coprime · 1),
        expAvgSumFromZero a x ((b : ℝ) / 1)) =
      fun x : ℝ ↦ ((x : ℂ)⁻¹) * ((x : ℂ)⁻¹ * (⌈x⌉₊ : ℂ)) := by
    funext x
    have hfilter : (Finset.range 1).filter (Nat.Coprime · 1) = {0} := by decide
    rw [hfilter, Finset.sum_singleton]
    simp [expAvgSumFromZero_def, a]
  refine ⟨hf1 ▸ hceil_div, ?_⟩
  rw [hrhs]
  have hinv0 : Tendsto (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_id)
  have hinv : Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_zero] using hinv0
  have hceil' : Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * (⌈x⌉₊ : ℂ)) atTop (𝓝 1) := by
    refine hceil_div.congr fun x ↦ ?_
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  simpa using hinv.mul hceil'

private lemma sum_coprime_range_expAvgSumFromZero_eq_ramanujan
    (a : ℕ → ℝ → ℂ) (x : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ b ∈ (Finset.range d).filter (Nat.Coprime · d), expAvgSumFromZero a x ((b : ℝ) / d) =
      (x : ℂ)⁻¹ * ∑ n ∈ Finset.range ⌈x⌉₊,
        a n x * @ZMod.ramanujanSum d ⟨by omega⟩ (n : ZMod d) := by
  have : NeZero d := ⟨by omega⟩
  simp_rw [expAvgSumFromZero_def, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [ZMod.ramanujanSum_eq_sum_coprime]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show (n : ℝ) * ((b : ℝ) / d) = (((n * b : ℕ) : ℤ) : ℝ) / d by push_cast; ring,
    CircleMethod.stdExp_div_eq_stdAddChar]
  push_cast
  rfl

private lemma sum_divisors_coprime_expAvgSumFromZero (a : ℕ → ℝ → ℂ) (x : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ N.divisors,
        ∑ b ∈ (Finset.range d).filter (Nat.Coprime · d), expAvgSumFromZero a x ((b : ℝ) / d) =
      avgMultipleSumFromZero a x N := by
  have : NeZero N := ⟨by omega⟩
  have hcongr : ∑ d ∈ N.divisors,
        ∑ b ∈ (Finset.range d).filter (Nat.Coprime · d), expAvgSumFromZero a x ((b : ℝ) / d) =
      ∑ d ∈ N.divisors.attach, (x : ℂ)⁻¹ * ∑ n ∈ Finset.range ⌈x⌉₊,
        a n x * ZMod.ramanujanSum d.1 (n : ZMod d.1) := by
    rw [← Finset.sum_attach (s := N.divisors)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact sum_coprime_range_expAvgSumFromZero_eq_ramanujan a x (Nat.pos_of_mem_divisors d.2)
  rw [hcongr, ← Finset.mul_sum, Finset.sum_comm]
  have hram : ∑ n ∈ Finset.range ⌈x⌉₊, ∑ d ∈ N.divisors.attach,
        a n x * ZMod.ramanujanSum d.1 (n : ZMod d.1) =
      (N : ℂ) * ∑ n ∈ Finset.range ⌈x⌉₊ with N ∣ n, a n x := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsum_d : ∑ d ∈ N.divisors.attach, ZMod.ramanujanSum d.1 ((n : ℤ) : ZMod d.1) =
        if (N : ℤ) ∣ (n : ℤ) then (N : ℂ) else 0 :=
      ZMod.sum_divisors_attach_ramanujanSum N (n : ℤ)
    have hsum_d' : ∑ d ∈ N.divisors.attach, ZMod.ramanujanSum d.1 (n : ZMod d.1) =
        if N ∣ n then (N : ℂ) else 0 := by
      simpa only [Int.cast_natCast, Int.ofNat_dvd] using hsum_d
    rw [hsum_d']
    split_ifs <;> simp [mul_comm]
  rw [hram, avgMultipleSumFromZero_def]
  have hbij : ∑ n ∈ Finset.range ⌈x⌉₊ with N ∣ n, a n x =
      ∑ m ∈ Finset.range ⌈x / (N : ℝ)⌉₊, a (N * m) x := by
    symm
    refine Finset.sum_bij (fun m _ ↦ N * m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter]
      rw [Finset.mem_range] at hm ⊢
      have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hm_lt : ((N * m : ℕ) : ℝ) < x := by
        rw [Nat.cast_mul, mul_comm (N : ℝ)]
        exact (lt_div_iff₀ hN_rpos).mp (Nat.lt_ceil.mp hm)
      exact ⟨Nat.lt_ceil.mpr hm_lt, dvd_mul_right N m⟩
    · intro m₁ _ m₂ _ h
      exact Nat.mul_left_cancel hN h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rcases hn.2 with ⟨m, rfl⟩
      have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hm_lt : (m : ℝ) < x / (N : ℝ) := by
        rw [lt_div_iff₀ hN_rpos]
        have hlt := Nat.lt_ceil.mp hn.1
        rw [Nat.cast_mul, mul_comm (N : ℝ)] at hlt
        exact hlt
      exact ⟨m, Finset.mem_range.mpr (Nat.lt_ceil.mpr hm_lt), rfl⟩
    · intro _ _; rfl
  rw [hbij, ← mul_assoc, mul_comm (x : ℂ)⁻¹ (N : ℂ), ← div_eq_mul_inv]

/-- Repaired Ramanujan-sum identity (`Finset.range q` coprime form): for every
$(a_{n,x})_{n \ge 0}$, $x \in \mathbb{R}$, and $q \ge 1$,
$g_x(q) = \sum_{0 \le b < q,\, \gcd(b, q) = 1} S_x(b/q)$. -/
theorem moebiusAvgSumFromZero_eq_sum_coprime (a : ℕ → ℝ → ℂ) (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    moebiusAvgSumFromZero a x q =
      ∑ b ∈ (Finset.range q).filter (Nat.Coprime · q), expAvgSumFromZero a x ((b : ℝ) / q) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
    (fun d hd ↦ sum_divisors_coprime_expAvgSumFromZero a x hd)) q hq
  rw [Nat.sum_divisorsAntidiagonal' (f := fun u v ↦ (μ u : ℂ) * avgMultipleSumFromZero a x v),
    ← moebiusAvgSumFromZero_def] at hinv
  exact hinv

/-- Equivalence between `Finset.range q` and `Finset.Icc 1 q` coprime sums for $1$-periodic
functions modulo $q$. -/
theorem sum_coprime_Icc_eq_sum_coprime_range {M : Type*} [AddCommMonoid M]
    {q : ℕ} (hq : 1 ≤ q) {f : ℝ → M} (hf : Function.Periodic f 1) :
    ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), f ((b : ℝ) / q) =
      ∑ b ∈ (Finset.range q).filter (Nat.Coprime · q), f ((b : ℝ) / q) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide,
      show (Finset.range 1).filter (Nat.Coprime · 1) = {0} by decide,
      Finset.sum_singleton, Finset.sum_singleton]
    simpa using hf 0
  · congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hbq⟩, hcop⟩
      refine ⟨lt_of_le_of_ne hbq fun hb_eq ↦ ?_, hcop⟩
      subst hb_eq
      rw [Nat.coprime_self] at hcop
      omega
    · rintro ⟨hbq, hcop⟩
      refine ⟨⟨Nat.pos_of_ne_zero fun hb0 ↦ ?_, hbq.le⟩, hcop⟩
      subst hb0
      rw [Nat.coprime_zero_left] at hcop
      omega

/-- Repaired Ramanujan-sum identity (`Finset.Icc 1 q` coprime form): for $q \ge 1$,
$g_x(q) = \sum_{1 \le b \le q,\, \gcd(b, q) = 1} S_x(b/q)$. -/
theorem moebiusAvgSumFromZero_eq_sum_Icc_coprime (a : ℕ → ℝ → ℂ) (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    moebiusAvgSumFromZero a x q =
      ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), expAvgSumFromZero a x ((b : ℝ) / q) := by
  rw [moebiusAvgSumFromZero_eq_sum_coprime a x hq]
  symm
  refine sum_coprime_Icc_eq_sum_coprime_range hq fun α ↦ ?_
  simp only [expAvgSumFromZero_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (α + 1) = (n : ℝ) * α + (n : ℕ) by ring, CircleMethod.stdExp_add,
    CircleMethod.stdExp_natCast, mul_one]

/-- Repaired Ramanujan-sum identity (`(ZMod q)ˣ` unit form): for $q \ge 1$,
$g_x(q) = \sum_{u \in (\mathbb{Z}/q\mathbb{Z})^\times} S_x(u / q)$. -/
theorem moebiusAvgSumFromZero_eq_sum_units (a : ℕ → ℝ → ℂ) (x : ℝ) (q : ℕ) [NeZero q] :
    moebiusAvgSumFromZero a x q =
      ∑ u : (ZMod q)ˣ, expAvgSumFromZero a x (((u : ZMod q).val : ℝ) / q) := by
  rw [moebiusAvgSumFromZero_eq_sum_coprime a x (NeZero.pos q)]
  refine Finset.sum_bij
    (fun b hb ↦ ((ZMod.isUnit_iff_coprime b q).mpr (Finset.mem_filter.mp hb).2).unit)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro b₁ hb₁ b₂ hb₂ heq
    have hv : (b₁ : ZMod q) = (b₂ : ZMod q) := by
      simpa [IsUnit.unit_spec] using congrArg (Units.val : (ZMod q)ˣ → ZMod q) heq
    have h1 := (Finset.mem_filter.mp hb₁).1
    have h2 := (Finset.mem_filter.mp hb₂).1
    rw [Finset.mem_range] at h1 h2
    rw [← ZMod.val_natCast_of_lt h1, ← ZMod.val_natCast_of_lt h2, hv]
  · intro u _
    have hcop : (u : ZMod q).val.Coprime q :=
      (ZMod.isUnit_iff_coprime _ q).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    refine ⟨(u : ZMod q).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hcop⟩,
      ?_⟩
    ext
    simp
  · intro b hb
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    simp [IsUnit.unit_spec, ZMod.val_natCast_of_lt hlt]

/-- Repaired Ramanujan-sum identity for positive-indexed sequences $(a_{n,x})_{n \ge 1}$
(`Finset.Icc 1 q`). -/
theorem moebiusAvgSum_eq_sum_Icc_coprime (a : ℕ → ℝ → ℂ) (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    moebiusAvgSum a x q =
      ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), expAvgSum a x ((b : ℝ) / q) := by
  simpa only [moebiusAvgSumFromZero_zeroAtZero, expAvgSumFromZero_zeroAtZero] using
    moebiusAvgSumFromZero_eq_sum_Icc_coprime (zeroAtZero a) x hq

/-! ### Proposition 1: Counterexamples to the printed `n < x` condition and repaired forms -/

private lemma limsup_inv_sum_Ico_norm_sq_lt_top_of_norm_le_one
    {a : ℕ → ℝ → ℂ} (hbd : ∀ n x, ‖a n x‖ ≤ 1) :
    Filter.limsup (fun x : ℝ ↦
      ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤ := by
  refine limsup_ereal_lt_top_iff_eventually_le.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hsum_le : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 ≤ x := by
    calc ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2
        ≤ ∑ _n ∈ Finset.Ico 1 ⌈x⌉₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have h1 := hbd n x
          nlinarith [norm_nonneg (a n x)]
      _ = ((⌈x⌉₊ - 1 : ℕ) : ℝ) := by simp
      _ ≤ x := by
          have h1 : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx_pos
          have hlt : ⌈x⌉₊ - 1 < ⌈x⌉₊ := by omega
          exact (Nat.lt_ceil.mp hlt).le
  calc x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 ≤ x⁻¹ * x :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hx_pos.le)
    _ = 1 := inv_mul_cancel₀ hx_pos.ne'

/-- Bounded counterexample refuting the forward implication of the unadjusted $n < x$
convergence equivalence: for $a_{n,x} = \mathbf{1}_{n \ge x} (-1)^{\lfloor x \rfloor_+}$, the
standing bound $|a_{n,x}| \le 1$ (hence $\limsup < \infty$) holds and every sum
$\sum_{1 \le n < x} a_{n,x} L(n, z)$ vanishes identically, whereas
$x^{-1} \sum_{1 \le n < x} a_{2n, x}$ oscillates between $1 / 2$ and $-1 / 2$. -/
theorem proposition_forward_counterexample :
    ∃ a : ℕ → ℝ → ℂ, (∀ n x, ‖a n x‖ ≤ 1) ∧
      Filter.limsup (fun x : ℝ ↦
        ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤ ∧
      (∀ z : ℝ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
        a n x * (liouvillePartialSum n z : ℂ)) atTop (𝓝 0)) ∧
      ¬ ∃ c : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a (2 * n) x)
        atTop (𝓝 c) := by
  let a : ℕ → ℝ → ℂ := fun n x ↦ if (n : ℝ) < x then 0 else (-1 : ℂ) ^ ⌊x⌋₊
  have hbd : ∀ n x, ‖a n x‖ ≤ 1 := fun n x ↦ by
    dsimp only [a]
    split_ifs <;> simp
  refine ⟨a, hbd, limsup_inv_sum_Ico_norm_sq_lt_top_of_norm_le_one hbd, fun z ↦ ?_, ?_⟩
  · have hzero : (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
        a n x * (liouvillePartialSum n z : ℂ)) = fun _ ↦ 0 := by
      funext x
      have hsum : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n x * (liouvillePartialSum n z : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hlt : (n : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
        simp [a, hlt]
      rw [hsum, mul_zero]
    rw [hzero]
    exact tendsto_const_nhds
  · rintro ⟨c, hc⟩
    have heven_seq : Tendsto (fun k : ℕ ↦ (2 * k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
    have hodd_seq : Tendsto (fun k : ℕ ↦ (2 * k + 1 : ℝ)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (1 : ℝ) heven_seq)
    have heven_val : ∀ k : ℕ, 1 ≤ k →
        ((2 * k : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈(2 * k : ℝ)⌉₊, a (2 * n) (2 * k) =
          (1 : ℂ) / 2 := by
      intro k hk
      have hceil : ⌈(2 * k : ℝ)⌉₊ = 2 * k := by
        rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]
      have hfl : ⌊(2 * k : ℝ)⌋₊ = 2 * k := by
        rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      rw [hceil]
      have hpart : Finset.Ico 1 (2 * k) = Finset.Ico 1 k ∪ Finset.Ico k (2 * k) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Ico k (2 * k)) :=
        Finset.Ico_disjoint_Ico_consecutive 1 k (2 * k)
      rw [hpart, Finset.sum_union hdisj]
      have h1 : ∑ n ∈ Finset.Ico 1 k, a (2 * n) (2 * k) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hlt : ((2 * n : ℕ) : ℝ) < 2 * (k : ℝ) := by
          have : n < k := (Finset.mem_Ico.mp ‹_›).2
          exact_mod_cast (by omega : 2 * n < 2 * k)
        dsimp only [a]
        exact ite_eq_left hlt
      have h2 : ∑ n ∈ Finset.Ico k (2 * k), a (2 * n) (2 * k) = (k : ℂ) := by
        have hcongr : ∑ n ∈ Finset.Ico k (2 * k), a (2 * n) (2 * k) =
            ∑ _n ∈ Finset.Ico k (2 * k), (1 : ℂ) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hkn : k ≤ n := (Finset.mem_Ico.mp hn).1
          have hnot : ¬ ((2 * n : ℕ) : ℝ) < 2 * (k : ℝ) := by
            push_cast; exact not_lt_of_ge (by exact_mod_cast (by omega : 2 * k ≤ 2 * n))
          dsimp only [a]
          rw [ite_eq_right hnot, hfl, pow_mul, neg_one_sq, one_pow]
        rw [hcongr, Finset.sum_const, Nat.card_Ico, show 2 * k - k = k by omega, nsmul_eq_mul,
          mul_one]
      rw [h1, h2, zero_add]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hk_ne]
    have hodd_val : ∀ k : ℕ, 1 ≤ k →
        ((2 * k + 1 : ℝ) : ℂ)⁻¹ *
            ∑ n ∈ Finset.Ico 1 ⌈(2 * k + 1 : ℝ)⌉₊, a (2 * n) (2 * k + 1) =
          -(k : ℂ) / ((2 * k + 1 : ℕ) : ℂ) := by
      intro k hk
      have hceil : ⌈(2 * k + 1 : ℝ)⌉₊ = 2 * k + 1 := by
        rw [show (2 * k + 1 : ℝ) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]
      have hfl : ⌊(2 * k + 1 : ℝ)⌋₊ = 2 * k + 1 := by
        rw [show (2 * k + 1 : ℝ) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      rw [hceil]
      have hpart : Finset.Ico 1 (2 * k + 1) =
          Finset.Ico 1 (k + 1) ∪ Finset.Ico (k + 1) (2 * k + 1) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 1 (k + 1)) (Finset.Ico (k + 1) (2 * k + 1)) :=
        Finset.Ico_disjoint_Ico_consecutive 1 (k + 1) (2 * k + 1)
      rw [hpart, Finset.sum_union hdisj]
      have h1 : ∑ n ∈ Finset.Ico 1 (k + 1), a (2 * n) (2 * k + 1) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hnk : n < k + 1 := (Finset.mem_Ico.mp hn).2
        have hlt : ((2 * n : ℕ) : ℝ) < 2 * (k : ℝ) + 1 := by
          have : 2 * n < 2 * k + 1 := by omega
          exact_mod_cast this
        dsimp only [a]
        exact ite_eq_left hlt
      have h2 : ∑ n ∈ Finset.Ico (k + 1) (2 * k + 1), a (2 * n) (2 * k + 1) = -(k : ℂ) := by
        have hcongr : ∑ n ∈ Finset.Ico (k + 1) (2 * k + 1), a (2 * n) (2 * k + 1) =
            ∑ _n ∈ Finset.Ico (k + 1) (2 * k + 1), (-1 : ℂ) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hkn : k + 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hnot : ¬ ((2 * n : ℕ) : ℝ) < 2 * (k : ℝ) + 1 := by
            have : 2 * k + 1 ≤ 2 * n := by omega
            exact not_lt_of_ge (by exact_mod_cast this)
          have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
            rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
          dsimp only [a]
          rw [ite_eq_right hnot, hfl, hpow]
        rw [hcongr, Finset.sum_const, Nat.card_Ico, show 2 * k + 1 - (k + 1) = k by omega,
          nsmul_eq_mul, mul_neg_one]
      rw [h1, h2, zero_add]
      push_cast
      ring
    have heven_lim : Tendsto (fun _ : ℕ ↦ (1 : ℂ) / 2) atTop (𝓝 c) :=
      (hc.comp heven_seq).congr' ((eventually_ge_atTop 1).mono fun k hk ↦ heven_val k hk)
    have hc_eq1 : c = (1 : ℂ) / 2 := tendsto_nhds_unique heven_lim tendsto_const_nhds
    have hodd_neg_half : Tendsto (fun k : ℕ ↦ -(k : ℂ) / ((2 * k + 1 : ℕ) : ℂ))
        atTop (𝓝 (-(1 : ℂ) / 2)) := by
      have hrew : (fun k : ℕ ↦ -(k : ℂ) / ((2 * k + 1 : ℕ) : ℂ)) =
          fun k : ℕ ↦ if k = 0 then 0 else (-(1 : ℂ) : ℂ) / (2 + (k : ℂ)⁻¹) := by
        funext k
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
          rw [ite_eq_right hk0]
          push_cast
          field_simp [hk_ne]
      have hden : Tendsto (fun k : ℕ ↦ (2 : ℂ) + (k : ℂ)⁻¹) atTop (𝓝 2) := by
        have hinv0 : Tendsto (fun k : ℕ ↦ (((k : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        have hinv : Tendsto (fun k : ℕ ↦ (k : ℂ)⁻¹) atTop (𝓝 0) := by
          simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero] using hinv0
        simpa using tendsto_const_nhds.add hinv
      have hq_lim : Tendsto (fun k : ℕ ↦ (-(1 : ℂ) : ℂ) / (2 + (k : ℂ)⁻¹))
          atTop (𝓝 (-(1 : ℂ) / 2)) :=
        Tendsto.div tendsto_const_nhds hden (by norm_num : (2 : ℂ) ≠ 0)
      rw [hrew]
      refine hq_lim.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      exact (ite_eq_right (by omega : k ≠ 0)).symm
    have hodd_lim : Tendsto (fun k : ℕ ↦ -(k : ℂ) / ((2 * k + 1 : ℕ) : ℂ)) atTop (𝓝 c) := by
      refine (hc.comp hodd_seq).congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      exact hodd_val k hk
    have hc_eq2 : c = -(1 : ℂ) / 2 := tendsto_nhds_unique hodd_lim hodd_neg_half
    rw [hc_eq1] at hc_eq2
    norm_num at hc_eq2

private lemma sum_Ico_neg_one_pow (A B : ℕ) :
    ∑ n ∈ Finset.Ico A B, (-1 : ℂ) ^ n =
      if A ≤ B then if Odd (B - A) then (-1 : ℂ) ^ A else 0 else 0 := by
  rcases lt_or_ge B A with hBA | hAB
  · simp [Finset.Ico_eq_empty_of_le hBA.le, not_le.mpr hBA]
  · rw [ite_eq_left hAB]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAB
    rw [Nat.add_sub_cancel_left]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right A k), ih (Nat.le_add_right A k)]
      rcases Nat.even_or_odd k with hk | hk
      · have hk_not : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
        have hk1_odd : Odd (k + 1) := hk.add_one
        rw [ite_eq_right hk_not, ite_eq_left hk1_odd, zero_add]
        obtain ⟨m, rfl⟩ := hk
        rw [← two_mul, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      · have hk1_not : ¬ Odd (k + 1) := by
          rw [Nat.not_odd_iff_even]
          exact hk.add_one
        rw [ite_eq_left hk, ite_eq_right hk1_not]
        obtain ⟨m, rfl⟩ := hk
        rw [show A + (2 * m + 1) = A + 2 * m + 1 by ring, pow_add, pow_add, pow_mul, neg_one_sq,
          one_pow]
        ring

private lemma norm_sum_Ico_neg_one_pow_le_one (A B : ℕ) :
    ‖∑ n ∈ Finset.Ico A B, (-1 : ℂ) ^ n‖ ≤ 1 := by
  rw [sum_Ico_neg_one_pow]
  split_ifs <;> simp

private noncomputable def backwardCounterexampleSeq (n : ℕ) (x : ℝ) : ℂ :=
  if (n : ℝ) < x then (-1 : ℂ) ^ ⌊x⌋₊ * (-1 : ℂ) ^ n
  else if (n : ℝ) < 2 * x then -((-1 : ℂ) ^ ⌊x⌋₊ * (-1 : ℂ) ^ n) else 0

private lemma backwardCounterexampleSeq_norm_le_one (n : ℕ) (x : ℝ) :
    ‖backwardCounterexampleSeq n x‖ ≤ 1 := by
  dsimp only [backwardCounterexampleSeq]
  split_ifs <;> simp

private lemma backwardCounterexample_q_tendsto {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
      backwardCounterexampleSeq (q * n) x) atTop (𝓝 0) := by
  have hbound : ∀ x : ℝ, (q : ℝ) ≤ x →
      ‖(x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, backwardCounterexampleSeq (q * n) x‖ ≤ 2 / x := by
    intro x hx
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hx_pos : 0 < x := lt_of_lt_of_le hq_rpos hx
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have hsum_le : ‖∑ n ∈ Finset.Ico 1 ⌈x⌉₊, backwardCounterexampleSeq (q * n) x‖ ≤ 2 := by
      rcases eq_or_lt_of_le hq with rfl | hq2
      · have hcongr : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, backwardCounterexampleSeq (1 * n) x =
            (-1 : ℂ) ^ ⌊x⌋₊ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, (-1 : ℂ) ^ n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hlt : (n : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
          simp [backwardCounterexampleSeq, hlt]
        rw [hcongr, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact (norm_sum_Ico_neg_one_pow_le_one 1 ⌈x⌉₊).trans (by norm_num)
      · have h1_le_c1 : 1 ≤ ⌈x / (q : ℝ)⌉₊ := Nat.ceil_pos.mpr (div_pos hx_pos hq_rpos)
        have hc1_le_c2 : ⌈x / (q : ℝ)⌉₊ ≤ ⌈2 * x / (q : ℝ)⌉₊ :=
          Nat.ceil_mono (by gcongr; linarith)
        have hc2_le_cx : ⌈2 * x / (q : ℝ)⌉₊ ≤ ⌈x⌉₊ := by
          refine Nat.ceil_mono ?_
          have hq_r2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
          rw [div_le_iff₀ hq_rpos]
          nlinarith
        have hpart1 : Finset.Ico 1 ⌈x⌉₊ =
            Finset.Ico 1 ⌈2 * x / (q : ℝ)⌉₊ ∪ Finset.Ico ⌈2 * x / (q : ℝ)⌉₊ ⌈x⌉₊ := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj1 : Disjoint (Finset.Ico 1 ⌈2 * x / (q : ℝ)⌉₊)
            (Finset.Ico ⌈2 * x / (q : ℝ)⌉₊ ⌈x⌉₊) :=
          Finset.Ico_disjoint_Ico_consecutive _ _ _
        have hpart2 : Finset.Ico 1 ⌈2 * x / (q : ℝ)⌉₊ =
            Finset.Ico 1 ⌈x / (q : ℝ)⌉₊ ∪ Finset.Ico ⌈x / (q : ℝ)⌉₊ ⌈2 * x / (q : ℝ)⌉₊ := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj2 : Disjoint (Finset.Ico 1 ⌈x / (q : ℝ)⌉₊)
            (Finset.Ico ⌈x / (q : ℝ)⌉₊ ⌈2 * x / (q : ℝ)⌉₊) :=
          Finset.Ico_disjoint_Ico_consecutive _ _ _
        have htail :
            ∑ n ∈ Finset.Ico ⌈2 * x / (q : ℝ)⌉₊ ⌈x⌉₊, backwardCounterexampleSeq (q * n) x = 0 := by
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          have hn_ge : 2 * x / (q : ℝ) ≤ (n : ℝ) :=
            (Nat.ceil_le).mp (Finset.mem_Ico.mp hn).1
          have hqn_ge : 2 * x ≤ ((q * n : ℕ) : ℝ) := by
            push_cast
            calc 2 * x = (q : ℝ) * (2 * x / (q : ℝ)) := by field_simp [hq_rpos.ne']
              _ ≤ (q : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge hq_rpos.le
          have hn1 : ¬ ((q * n : ℕ) : ℝ) < x := not_lt_of_ge (by linarith)
          have hn2 : ¬ ((q * n : ℕ) : ℝ) < 2 * x := not_lt_of_ge hqn_ge
          dsimp only [backwardCounterexampleSeq]
          rw [ite_eq_right hn1, ite_eq_right hn2]
        have hmid :
            ∑ n ∈ Finset.Ico ⌈x / (q : ℝ)⌉₊ ⌈2 * x / (q : ℝ)⌉₊,
                backwardCounterexampleSeq (q * n) x =
              -((-1 : ℂ) ^ ⌊x⌋₊ *
                ∑ n ∈ Finset.Ico ⌈x / (q : ℝ)⌉₊ ⌈2 * x / (q : ℝ)⌉₊, (-1 : ℂ) ^ (q * n)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn_lo : x / (q : ℝ) ≤ (n : ℝ) := (Nat.ceil_le).mp (Finset.mem_Ico.mp hn).1
          have hn_hi : (n : ℝ) < 2 * x / (q : ℝ) := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
          have hqn_lo : x ≤ ((q * n : ℕ) : ℝ) := by
            push_cast
            calc x = (q : ℝ) * (x / (q : ℝ)) := by field_simp [hq_rpos.ne']
              _ ≤ (q : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_lo hq_rpos.le
          have hqn_hi : ((q * n : ℕ) : ℝ) < 2 * x := by
            push_cast
            rw [mul_comm (q : ℝ)]
            exact (lt_div_iff₀ hq_rpos).mp hn_hi
          dsimp only [backwardCounterexampleSeq]
          rw [ite_eq_right (not_lt_of_ge hqn_lo), ite_eq_left hqn_hi]
        have hhead : ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, backwardCounterexampleSeq (q * n) x =
            (-1 : ℂ) ^ ⌊x⌋₊ *
              ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, (-1 : ℂ) ^ (q * n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn_hi : (n : ℝ) < x / (q : ℝ) := Nat.lt_ceil.mp (Finset.mem_Ico.mp hn).2
          have hqn_hi : ((q * n : ℕ) : ℝ) < x := by
            push_cast
            rw [mul_comm (q : ℝ)]
            exact (lt_div_iff₀ hq_rpos).mp hn_hi
          dsimp only [backwardCounterexampleSeq]
          rw [ite_eq_left hqn_hi]
        rw [hpart1, Finset.sum_union hdisj1, htail, add_zero, hpart2, Finset.sum_union hdisj2,
          hhead, hmid]
        rcases Nat.even_or_odd q with ⟨k, rfl⟩ | hq_odd
        · have h1pow : ∀ m : ℕ, (-1 : ℂ) ^ ((k + k) * m) = 1 := fun m ↦ by
            rw [← two_mul, mul_assoc, pow_mul, neg_one_sq, one_pow]
          simp only [h1pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          rw [← mul_neg, ← mul_add, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          have hc1_le : (⌈x / ((k + k : ℕ) : ℝ)⌉₊ : ℝ) < x / ((k + k : ℕ) : ℝ) + 1 :=
            Nat.ceil_lt_add_one (div_nonneg hx_pos.le (by positivity))
          have hc1_ge : x / ((k + k : ℕ) : ℝ) ≤ (⌈x / ((k + k : ℕ) : ℝ)⌉₊ : ℝ) :=
            Nat.le_ceil _
          have hc2_le : (⌈2 * x / ((k + k : ℕ) : ℝ)⌉₊ : ℝ) < 2 * x / ((k + k : ℕ) : ℝ) + 1 :=
            Nat.ceil_lt_add_one (div_nonneg (by positivity) (by positivity))
          have hc2_ge : 2 * x / ((k + k : ℕ) : ℝ) ≤ (⌈2 * x / ((k + k : ℕ) : ℝ)⌉₊ : ℝ) :=
            Nat.le_ceil _
          have hcast_eq :
              (((⌈x / ((k + k : ℕ) : ℝ)⌉₊ - 1 : ℕ) : ℂ) +
                -(((⌈2 * x / ((k + k : ℕ) : ℝ)⌉₊ - ⌈x / ((k + k : ℕ) : ℝ)⌉₊ : ℕ) : ℂ))) =
                (((2 * (⌈x / ((k + k : ℕ) : ℝ)⌉₊ : ℝ) -
                  (⌈2 * x / ((k + k : ℕ) : ℝ)⌉₊ : ℝ) - 1 : ℝ) : ℂ)) := by
            rw [Nat.cast_sub h1_le_c1, Nat.cast_sub hc1_le_c2]
            push_cast
            ring
          rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
          have h2div : 2 * (x / ((k + k : ℕ) : ℝ)) = 2 * x / ((k + k : ℕ) : ℝ) := by ring
          constructor <;> linarith
        · have hpow_odd : ∀ m : ℕ, (-1 : ℂ) ^ (q * m) = (-1 : ℂ) ^ m := fun m ↦ by
            rw [pow_mul, hq_odd.neg_one_pow]
          simp_rw [hpow_odd]
          rw [← mul_neg, ← mul_add, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact (norm_add_le _ _).trans (by
            rw [norm_neg]
            linarith [norm_sum_Ico_neg_one_pow_le_one 1 ⌈x / (q : ℝ)⌉₊,
              norm_sum_Ico_neg_one_pow_le_one ⌈x / (q : ℝ)⌉₊ ⌈2 * x / (q : ℝ)⌉₊])
    calc x⁻¹ * ‖∑ n ∈ Finset.Ico 1 ⌈x⌉₊, backwardCounterexampleSeq (q * n) x‖
        ≤ x⁻¹ * 2 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hx_pos.le)
      _ = 2 / x := by ring
  have hlim : Tendsto (fun x : ℝ ↦ 2 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (q : ℝ)] with x hx
  exact hbound x hx

private lemma backwardCounterexample_no_limit :
    ¬ ∃ L : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
      backwardCounterexampleSeq n x * (liouvillePartialSum n 3 : ℂ)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have heven_seq : Tendsto (fun k : ℕ ↦ (2 * k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
  have hodd_seq : Tendsto (fun k : ℕ ↦ (2 * k + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) heven_seq
  have hsum_odd_count : ∀ k : ℕ,
      ∑ n ∈ Finset.Ico 1 (2 * k + 1),
          (-1 : ℂ) ^ n * (liouvillePartialSum n 3 : ℂ) = -(k : ℂ) := by
    intro k
    have hcongr : ∑ n ∈ Finset.Ico 1 (2 * k + 1),
          (-1 : ℂ) ^ n * (liouvillePartialSum n 3 : ℂ) =
        ∑ n ∈ Finset.Ico 1 (2 * k + 1), if ¬ 2 ∣ n then (-1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      rw [liouvillePartialSum_three hn1]
      by_cases h2 : 2 ∣ n
      · simp [h2]
      · have hodd_n : Odd n := Nat.not_even_iff_odd.mp (fun h ↦ h2 (even_iff_two_dvd.mp h))
        simp [h2, hodd_n.neg_one_pow]
    rw [hcongr, ← Finset.sum_filter]
    have hcard : ((Finset.Ico 1 (2 * k + 1)).filter fun n ↦ ¬ 2 ∣ n).card = k := by
      have hbij : (Finset.Ico 1 (2 * k + 1)).filter (fun n ↦ ¬ 2 ∣ n) =
          (Finset.range k).image (fun j ↦ 2 * j + 1) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, hn2⟩, hnd⟩
          refine ⟨n / 2, ?_, ?_⟩ <;> omega
        · rintro ⟨j, hj, rfl⟩
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by omega), Finset.card_range]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_neg_one]
  have heven_val : ∀ k : ℕ, 1 ≤ k →
      ((2 * k : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈(2 * k : ℝ)⌉₊,
          backwardCounterexampleSeq n (2 * k) * (liouvillePartialSum n 3 : ℂ) = -(1 : ℂ) / 2 := by
    intro k hk
    have hceil : ⌈(2 * k : ℝ)⌉₊ = 2 * k := by
      rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]
    have hfl : ⌊(2 * k : ℝ)⌋₊ = 2 * k := by
      rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    have hcongr : ∑ n ∈ Finset.Ico 1 ⌈(2 * k : ℝ)⌉₊,
          backwardCounterexampleSeq n (2 * k) * (liouvillePartialSum n 3 : ℂ) =
        ∑ n ∈ Finset.Ico 1 (2 * k + 1),
          (-1 : ℂ) ^ n * (liouvillePartialSum n 3 : ℂ) := by
      rw [hceil, Finset.sum_Ico_succ_top (by omega)]
      have h2k_last : (-1 : ℂ) ^ (2 * k) * (liouvillePartialSum (2 * k) 3 : ℂ) = 0 := by
        rw [liouvillePartialSum_three (by omega), ite_eq_left (dvd_mul_right 2 k)]
        simp
      rw [h2k_last, add_zero]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : (n : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2
      have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      dsimp only [backwardCounterexampleSeq]
      rw [ite_eq_left hlt, hfl, hpow, one_mul]
    rw [hcongr, hsum_odd_count]
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hk_ne]
  have hodd_val : ∀ k : ℕ, 1 ≤ k →
      ((2 * k + 1 : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈(2 * k + 1 : ℝ)⌉₊,
          backwardCounterexampleSeq n (2 * k + 1) * (liouvillePartialSum n 3 : ℂ) =
        (k : ℂ) / ((2 * k + 1 : ℕ) : ℂ) := by
    intro k hk
    have hceil : ⌈(2 * k + 1 : ℝ)⌉₊ = 2 * k + 1 := by
      rw [show (2 * k + 1 : ℝ) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]
    have hfl : ⌊(2 * k + 1 : ℝ)⌋₊ = 2 * k + 1 := by
      rw [show (2 * k + 1 : ℝ) = ((2 * k + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    have hcongr : ∑ n ∈ Finset.Ico 1 ⌈(2 * k + 1 : ℝ)⌉₊,
          backwardCounterexampleSeq n (2 * k + 1) * (liouvillePartialSum n 3 : ℂ) =
        -∑ n ∈ Finset.Ico 1 (2 * k + 1),
          (-1 : ℂ) ^ n * (liouvillePartialSum n 3 : ℂ) := by
      rw [hceil, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : (n : ℝ) < 2 * (k : ℝ) + 1 := by exact_mod_cast (Finset.mem_Ico.mp hn).2
      have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      dsimp only [backwardCounterexampleSeq]
      rw [ite_eq_left hlt, hfl, hpow]
      ring
    rw [hcongr, hsum_odd_count, neg_neg]
    push_cast
    ring
  have heven_lim : Tendsto (fun _ : ℕ ↦ -(1 : ℂ) / 2) atTop (𝓝 L) :=
    (hL.comp heven_seq).congr' ((eventually_ge_atTop 1).mono fun k hk ↦ heven_val k hk)
  have hL_eq1 : L = -(1 : ℂ) / 2 := tendsto_nhds_unique heven_lim tendsto_const_nhds
  have hodd_half : Tendsto (fun k : ℕ ↦ (k : ℂ) / ((2 * k + 1 : ℕ) : ℂ))
      atTop (𝓝 ((1 : ℂ) / 2)) := by
    have hrew : (fun k : ℕ ↦ (k : ℂ) / ((2 * k + 1 : ℕ) : ℂ)) =
        fun k : ℕ ↦ if k = 0 then 0 else (1 : ℂ) / (2 + (k : ℂ)⁻¹) := by
      funext k
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        rw [ite_eq_right hk0]
        push_cast
        field_simp [hk_ne]
    have hden : Tendsto (fun k : ℕ ↦ (2 : ℂ) + (k : ℂ)⁻¹) atTop (𝓝 2) := by
      have hinv0 : Tendsto (fun k : ℕ ↦ (((k : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hinv : Tendsto (fun k : ℕ ↦ (k : ℂ)⁻¹) atTop (𝓝 0) := by
        simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero] using hinv0
      simpa using tendsto_const_nhds.add hinv
    have hq_lim : Tendsto (fun k : ℕ ↦ (1 : ℂ) / (2 + (k : ℂ)⁻¹)) atTop (𝓝 ((1 : ℂ) / 2)) :=
      Tendsto.div tendsto_const_nhds hden (by norm_num : (2 : ℂ) ≠ 0)
    rw [hrew]
    refine hq_lim.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    exact (ite_eq_right (by omega : k ≠ 0)).symm
  have hodd_lim : Tendsto (fun k : ℕ ↦ (k : ℂ) / ((2 * k + 1 : ℕ) : ℂ)) atTop (𝓝 L) := by
    refine (hL.comp hodd_seq).congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    exact hodd_val k hk
  have hL_eq2 : L = (1 : ℂ) / 2 := tendsto_nhds_unique hodd_lim hodd_half
  rw [hL_eq1] at hL_eq2
  norm_num at hL_eq2

/-- Bounded counterexample refuting the backward implication of the unadjusted $n < x$
convergence equivalence: for $a_{n,x}$ alternating in sign across $[1, x)$ and $[x, 2x)$ and
vanishing for $n \ge 2x$, the standing bound $|a_{n,x}| \le 1$ (hence $\limsup < \infty$) holds
and $x^{-1} \sum_{1 \le n < x} a_{qn, x} \to 0$ for every $q \ge 1$, whereas
$x^{-1} \sum_{1 \le n < x} a_{n,x} L(n, 3)$ oscillates between $-1/2$ and $1/2$. -/
theorem proposition_backward_counterexample :
    ∃ a : ℕ → ℝ → ℂ, (∀ n x, ‖a n x‖ ≤ 1) ∧
      Filter.limsup (fun x : ℝ ↦
        ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤ ∧
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a (q * n) x)
          atTop (𝓝 0)) ∧
      ¬ ∃ L : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
        a n x * (liouvillePartialSum n 3 : ℂ)) atTop (𝓝 L) :=
  ⟨backwardCounterexampleSeq, backwardCounterexampleSeq_norm_le_one,
    limsup_inv_sum_Ico_norm_sq_lt_top_of_norm_le_one backwardCounterexampleSeq_norm_le_one,
    fun _ hq ↦ backwardCounterexample_q_tendsto hq, backwardCounterexample_no_limit⟩

/-- Combined negation showing both directions of the unadjusted $n < x$ convergence equivalence
fail even for sequences $(a_{n,x})_{n \ge 1}$ satisfying the standing $\limsup < \infty$
assumption. -/
theorem not_proposition_printed :
    (¬ ∀ a : ℕ → ℝ → ℂ,
      Filter.limsup (fun x : ℝ ↦
        ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤ →
      (∀ z : ℝ, ∃ L : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
        a n x * (liouvillePartialSum n z : ℂ)) atTop (𝓝 L)) →
      (∀ q : ℕ, 1 ≤ q → ∃ c : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
        a (q * n) x) atTop (𝓝 c))) ∧
    (¬ ∀ a : ℕ → ℝ → ℂ,
      Filter.limsup (fun x : ℝ ↦
        ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤ →
      (∀ q : ℕ, 1 ≤ q → ∃ c : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
        a (q * n) x) atTop (𝓝 c)) →
      (∀ z : ℝ, ∃ L : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
        a n x * (liouvillePartialSum n z : ℂ)) atTop (𝓝 L))) := by
  constructor
  · intro h
    obtain ⟨a, _, hsup, hz, hnot⟩ := proposition_forward_counterexample
    exact hnot (h a hsup (fun z ↦ ⟨0, hz z⟩) 2 (by norm_num))
  · intro h
    obtain ⟨a, _, hsup, hq, hnot⟩ := proposition_backward_counterexample
    exact hnot (h a hsup (fun q hq1 ↦ ⟨0, hq q hq1⟩) 3)

/-- Forward extraction of `avgMultipleSum` limits from the convergence of
$x^{-1} \sum_{1 \le n < x} a_{n,x} L(n, z)$ for all $z$. -/
theorem tendsto_avgMultipleSum_of_tendsto_mul_liouvillePartialSum
    {a : ℕ → ℝ → ℂ} {L : ℝ → ℂ}
    (hL : ∀ z : ℝ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
      a n x * (liouvillePartialSum n z : ℂ)) atTop (𝓝 (L z))) :
    ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun x : ℝ ↦ avgMultipleSum a x k) atTop
        (𝓝 ((k : ℂ) * (ArithmeticFunction.liouville k : ℂ) * (L (k + 1 : ℕ) - L k))) := by
  intro k hk
  have hdiff : Tendsto (fun x : ℝ ↦
      ((x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n x * (liouvillePartialSum n (k + 1 : ℕ) : ℂ)) -
      ((x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n x * (liouvillePartialSum n k : ℂ)))
      atTop (𝓝 (L (k + 1 : ℕ) - L k)) :=
    (hL (k + 1 : ℕ)).sub (hL k)
  have hterm : ∀ x : ℝ,
      ((x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n x * (liouvillePartialSum n (k + 1 : ℕ) : ℂ)) -
      ((x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, a n x * (liouvillePartialSum n k : ℂ)) =
        ((ArithmeticFunction.liouville k : ℂ) / (k : ℂ)) * avgMultipleSum a x k := by
    intro x
    rw [inv_mul_sum_Ico_mul_liouvillePartialSum_eq, inv_mul_sum_Ico_mul_liouvillePartialSum_eq]
    have hck1 : ⌈((k + 1 : ℕ) : ℝ)⌉₊ = k + 1 := Nat.ceil_natCast (k + 1)
    have hck : ⌈(k : ℝ)⌉₊ = k := Nat.ceil_natCast k
    rw [hck1, hck, Finset.sum_Ico_succ_top hk, add_sub_cancel_left]
  simp_rw [hterm] at hdiff
  have hmul := hdiff.const_mul ((k : ℂ) * (ArithmeticFunction.liouville k : ℂ))
  have hl_sq : (ArithmeticFunction.liouville k : ℂ) * (ArithmeticFunction.liouville k : ℂ) = 1 := by
    have hk0 : k ≠ 0 := by omega
    rw [ArithmeticFunction.liouville_apply hk0]
    push_cast
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcongr : (fun x : ℝ ↦ ((k : ℂ) * (ArithmeticFunction.liouville k : ℂ)) *
      (((ArithmeticFunction.liouville k : ℂ) / (k : ℂ)) * avgMultipleSum a x k)) =
      fun x : ℝ ↦ avgMultipleSum a x k := by
    funext x
    calc ((k : ℂ) * (ArithmeticFunction.liouville k : ℂ)) *
          (((ArithmeticFunction.liouville k : ℂ) / (k : ℂ)) * avgMultipleSum a x k)
        = (((k : ℂ) / (k : ℂ)) *
            ((ArithmeticFunction.liouville k : ℂ) * (ArithmeticFunction.liouville k : ℂ))) *
            avgMultipleSum a x k := by ring
      _ = (1 * 1) * avgMultipleSum a x k := by rw [div_self hk_ne, hl_sq]
      _ = avgMultipleSum a x k := by ring
  rwa [hcongr] at hmul

/-- Repaired equivalence for general $x$-dependent sequences $(a_{n,x})_{n \ge 1}$: replacing
$1 \le n < x$ by $1 \le n < x / q$ in the right-hand sum yields a valid iff characterization. -/
theorem exists_tendsto_mul_liouvillePartialSum_iff (a : ℕ → ℝ → ℂ) :
    (∀ z : ℝ, ∃ L : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
      a n x * (liouvillePartialSum n z : ℂ)) atTop (𝓝 L)) ↔
    (∀ q : ℕ, 1 ≤ q → ∃ c : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ *
      ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n) x) atTop (𝓝 c)) := by
  constructor
  · intro hex q hq
    choose L hL using hex
    have hf := tendsto_avgMultipleSum_of_tendsto_mul_liouvillePartialSum hL q hq
    have hdiv := hf.const_mul ((q : ℂ)⁻¹)
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcongr : (fun x : ℝ ↦ (q : ℂ)⁻¹ * avgMultipleSum a x q) =
        fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n) x := by
      funext x
      rw [avgMultipleSum_def, div_eq_mul_inv]
      calc (q : ℂ)⁻¹ * (((q : ℂ) * (x : ℂ)⁻¹) *
              ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n) x)
          = (((q : ℂ)⁻¹ * (q : ℂ)) * (x : ℂ)⁻¹) *
              ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n) x := by ring
        _ = (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n) x := by
              rw [inv_mul_cancel₀ hq_ne, one_mul]
    rw [hcongr] at hdiv
    exact ⟨_, hdiv⟩
  · intro hq z
    choose c hc using hq
    have hf : ∀ d : ℕ, 1 ≤ d →
        ∃ fd : ℂ, Tendsto (fun x : ℝ ↦ avgMultipleSum a x d) atTop (𝓝 fd) := by
      intro d hd
      have hmul := (hc d hd).const_mul (d : ℂ)
      have hcongr : (fun x : ℝ ↦ (d : ℂ) *
          ((x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊, a (d * n) x)) =
          fun x : ℝ ↦ avgMultipleSum a x d := by
        funext x
        rw [avgMultipleSum_def, div_eq_mul_inv]
        ring
      rw [hcongr] at hmul
      exact ⟨_, hmul⟩
    choose f hf_lim using hf
    refine ⟨∑ d ∈ Finset.Ico 1 ⌈z⌉₊, ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) *
      if hd : 1 ≤ d then f d hd else 0, ?_⟩
    have hlim : Tendsto (fun x : ℝ ↦ ∑ d ∈ Finset.Ico 1 ⌈z⌉₊,
        ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) * avgMultipleSum a x d) atTop
        (𝓝 (∑ d ∈ Finset.Ico 1 ⌈z⌉₊, ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) *
          if hd : 1 ≤ d then f d hd else 0)) := by
      refine tendsto_finsetSum _ fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
      simpa only [dite_eq_left hd1] using (hf_lim d hd1).const_mul _
    refine hlim.congr fun x ↦ (inv_mul_sum_Ico_mul_liouvillePartialSum_eq a x z).symm

/-- Verbatim convergence equivalence for $x$-independent sequences $(a_n)_{n \ge 1}$: rescaling
$x \mapsto x/q$ recovers the unadjusted $n < x$ condition. -/
theorem exists_tendsto_mul_liouvillePartialSum_iff_of_indep (a : ℕ → ℂ) :
    (∀ z : ℝ, ∃ L : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
      a n * (liouvillePartialSum n z : ℂ)) atTop (𝓝 L)) ↔
    (∀ q : ℕ, 1 ≤ q → ∃ c : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
      a (q * n)) atTop (𝓝 c)) := by
  rw [exists_tendsto_mul_liouvillePartialSum_iff (fun n _ ↦ a n)]
  refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_cne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let h : ℝ → ℂ := fun y ↦ (y : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈y⌉₊, a (q * n)
  have hscale : ∀ x : ℝ, (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n) =
      (q : ℂ)⁻¹ * h (x / (q : ℝ)) := fun x ↦ by
    dsimp only [h]
    calc (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n)
        = ((q : ℂ)⁻¹ * ((q : ℂ) * (x : ℂ)⁻¹)) *
            ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n) := by
          rw [← mul_assoc, inv_mul_cancel₀ hq_cne, one_mul]
      _ = (q : ℂ)⁻¹ * (((x / (q : ℝ) : ℝ) : ℂ)⁻¹ *
            ∑ n ∈ Finset.Ico 1 ⌈x / (q : ℝ)⌉₊, a (q * n)) := by
          push_cast
          rw [inv_div]
          ring
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(q : ℂ) * c, ?_⟩
    have hcomp : Tendsto (fun y : ℝ ↦ (q : ℂ) * (((y * (q : ℝ) : ℝ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Ico 1 ⌈y * (q : ℝ) / (q : ℝ)⌉₊, a (q * n))) atTop (𝓝 ((q : ℂ) * c)) := by
      have hmul_top : Tendsto (fun y : ℝ ↦ y * (q : ℝ)) atTop atTop :=
        Tendsto.atTop_mul_const hq_rpos tendsto_id
      exact (hc.comp hmul_top).const_mul (q : ℂ)
    refine hcomp.congr fun y ↦ ?_
    rw [mul_div_cancel_right₀ y hq_rpos.ne']
    calc (q : ℂ) * (((y * (q : ℝ) : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈y⌉₊, a (q * n))
        = ((q : ℂ) * ((q : ℂ)⁻¹ * (y : ℂ)⁻¹)) * ∑ n ∈ Finset.Ico 1 ⌈y⌉₊, a (q * n) := by
          push_cast
          ring
      _ = (y : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈y⌉₊, a (q * n) := by
          rw [← mul_assoc, mul_inv_cancel₀ hq_cne, one_mul]
  · rintro ⟨c, hc⟩
    refine ⟨(q : ℂ)⁻¹ * c, ?_⟩
    have hdiv_top : Tendsto (fun x : ℝ ↦ x / (q : ℝ)) atTop atTop :=
      Tendsto.atTop_div_const hq_rpos tendsto_id
    refine ((hc.comp hdiv_top).const_mul (q : ℂ)⁻¹).congr fun x ↦ ?_
    exact (hscale x).symm

end Papers.arxiv_2211_13215
