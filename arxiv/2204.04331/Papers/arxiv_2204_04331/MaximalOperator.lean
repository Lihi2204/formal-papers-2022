module

public import PaperLib.Analysis.DiscreteHarmonic.Maximal

/-!
# Uncentered Discrete Fractional Hardy–Littlewood Maximal Operator on `ℤ`

The uncentered discrete fractional Hardy–Littlewood maximal operator `M_α` (`0 ≤ α < 1`) and the
uncentered discrete Hardy–Littlewood maximal operator `M = M_0` over arbitrary finite nonempty
discrete intervals `I ⊂ ℤ`, together with:

* basic algebraic, monotonicity, homogeneity, and subadditivity API (`discreteFracMaximalENorm`,
  `discreteFracMaximal`, `discreteHLMaximalENorm`, `discreteHLMaximal`);
* pointwise finiteness and `ℓ^p(ℤ)` domination for `1 ≤ p` and `α * p ≤ 1`
  (`Papers.arxiv_2204_04331.discreteFracMaximalENorm_le_rpow_tsum`);
* two-sided pointwise equivalence `M_centered a n ≤ M a n ≤ 2 * M_centered a n` with the centered
  discrete Hardy–Littlewood maximal operator `MeasureTheory.discreteMaximalENorm`;
* strong-type `(p, p)` boundedness of the uncentered operator `M` on `ℓ^p(ℤ)` for `1 < p`
  (`Papers.arxiv_2204_04331.discreteHLMaximal_lp_bound`,
  `Papers.arxiv_2204_04331.discreteHLMaximal_summable_rpow`).

## Main declarations

* `Papers.arxiv_2204_04331.discreteFracMaximalENorm`,
  `Papers.arxiv_2204_04331.discreteFracMaximal`:
  the `ℝ≥0∞`-valued and real-valued uncentered discrete fractional Hardy–Littlewood maximal
  operators `M_α a(n) = sup_{n ∈ I} |I|^{α - 1} ∑_{k ∈ I} |a(k)|` over discrete intervals
  `I ⊂ ℤ`.
* `Papers.arxiv_2204_04331.discreteHLMaximalENorm`,
  `Papers.arxiv_2204_04331.discreteHLMaximal`:
  the uncentered discrete Hardy–Littlewood maximal operators (`α = 0`).
* `Papers.arxiv_2204_04331.discreteFracMaximalENorm_le_rpow_tsum`,
  `Papers.arxiv_2204_04331.discreteFracMaximalENorm_lt_top_of_summable_rpow`:
  pointwise `ℓ^p(ℤ)` domination and finiteness of `M_α a(n)` for `1 ≤ p` and `α * p ≤ 1`.
* `Papers.arxiv_2204_04331.discreteMaximalENorm_le_discreteHLMaximalENorm`,
  `Papers.arxiv_2204_04331.discreteHLMaximalENorm_le_two_mul_discreteMaximalENorm`:
  two-sided comparison between the centered and uncentered discrete maximal operators on `ℤ`.
* `Papers.arxiv_2204_04331.discreteHLMaximal_lp_bound`,
  `Papers.arxiv_2204_04331.discreteHLMaximal_summable_rpow`:
  strong-type `(p, p)` boundedness of the uncentered discrete Hardy–Littlewood maximal operator on
  `ℓ^p(ℤ)` for `1 < p`.

## Source correspondence

* S. S. S. Anupindi and A. M. Alphonse, *The boundedness of Fractional Hardy-Littlewood maximal
  operator on variable `lp(Z)` spaces using Calderon-Zygmund decomposition*, `arXiv:2204.04331`
  (`CC0 1.0`, `main.tex`):
  - Definition 2.1 (lines 365–368): `discreteFracMaximalENorm`, `discreteFracMaximal`,
    `discreteHLMaximalENorm`, `discreteHLMaximal`.
  - Section 4 / Section 6 background (`ℓ^p(ℤ)` finiteness for `M_α` and `(p, p)` boundedness of
    `M` on `ℓ^p(ℤ)` for `1 < p`): `discreteFracMaximalENorm_le_rpow_tsum`,
    `discreteHLMaximal_lp_bound`, `discreteHLMaximal_summable_rpow`.

## Formalization Notes

* Definition 2.1 (lines 365–368) describes `{a(n)}` in prose as a non-negative sequence while
  writing `|a(k)|` inside the defining sum; we define `discreteFracMaximalENorm` on arbitrary
  sequences `a : ℤ → ℝ` using `|a k|`.
* `ofReal_abs_le_discreteFracMaximalENorm` holds for all `α : ℝ` (via `I = {n}`), and
  `discreteFracMaximalENorm_le_rpow_tsum`, `discreteFracMaximalENorm_lt_top_of_summable_rpow`, and
  `discreteFracMaximal_le_rpow_tsum` hold for all `α : ℝ` with `1 ≤ p` and `α * p ≤ 1` without
  requiring `0 ≤ α` or `α < 1`.
-/

public section

namespace Papers.arxiv_2204_04331

open MeasureTheory Finset Set
open scoped BigOperators ENNReal

/-! ### 1. Uncentered Discrete Fractional Hardy–Littlewood Maximal Operator -/

/-- The `ℝ≥0∞`-valued uncentered discrete fractional Hardy–Littlewood maximal operator on `ℤ`:
`M_α a(n) = sup_{n ∈ I} |I|^{α - 1} ∑_{k ∈ I} |a(k)|`, where the supremum ranges over all
finite nonempty discrete intervals `I ⊂ ℤ` containing `n`. -/
noncomputable def discreteFracMaximalENorm (α : ℝ) (a : ℤ → ℝ) (n : ℤ) : ℝ≥0∞ :=
  ⨆ (I : Finset ℤ) (_ : IsDiscreteInterval I) (_ : n ∈ I),
    ENNReal.ofReal ((I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|)

theorem discreteFracMaximalENorm_def (α : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    discreteFracMaximalENorm α a n =
      ⨆ (I : Finset ℤ) (_ : IsDiscreteInterval I) (_ : n ∈ I),
        ENNReal.ofReal ((I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|) := by rfl

/-- The real-valued uncentered discrete fractional Hardy–Littlewood maximal operator on `ℤ`,
given by `(discreteFracMaximalENorm α a n).toReal`. -/
noncomputable def discreteFracMaximal (α : ℝ) (a : ℤ → ℝ) (n : ℤ) : ℝ :=
  (discreteFracMaximalENorm α a n).toReal

theorem discreteFracMaximal_def (α : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    discreteFracMaximal α a n = (discreteFracMaximalENorm α a n).toReal := by rfl

/-- The `ℝ≥0∞`-valued uncentered discrete Hardy–Littlewood maximal operator on `ℤ`, defined as the
`α = 0` specialization of `discreteFracMaximalENorm`. -/
noncomputable def discreteHLMaximalENorm (a : ℤ → ℝ) (n : ℤ) : ℝ≥0∞ :=
  discreteFracMaximalENorm 0 a n

theorem discreteHLMaximalENorm_def (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximalENorm a n = discreteFracMaximalENorm 0 a n := by rfl

/-- The real-valued uncentered discrete Hardy–Littlewood maximal operator on `ℤ`, defined as the
`α = 0` specialization of `discreteFracMaximal`. -/
noncomputable def discreteHLMaximal (a : ℤ → ℝ) (n : ℤ) : ℝ :=
  discreteFracMaximal 0 a n

theorem discreteHLMaximal_def (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximal a n = discreteFracMaximal 0 a n := by rfl

/-- Nonnegativity of `discreteFracMaximal`. -/
theorem discreteFracMaximal_nonneg (α : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    0 ≤ discreteFracMaximal α a n := ENNReal.toReal_nonneg

/-- Nonnegativity of `discreteHLMaximal`. -/
theorem discreteHLMaximal_nonneg (a : ℤ → ℝ) (n : ℤ) :
    0 ≤ discreteHLMaximal a n := ENNReal.toReal_nonneg

private lemma intervalTerm_nonneg (α : ℝ) (a : ℤ → ℝ) (I : Finset ℤ) :
    0 ≤ (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k| :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Every discrete interval containing `n` bounds `discreteFracMaximalENorm α a n` from below. -/
theorem mul_sum_abs_le_discreteFracMaximalENorm (α : ℝ) (a : ℤ → ℝ) {n : ℤ} {I : Finset ℤ}
    (hI : IsDiscreteInterval I) (hn : n ∈ I) :
    ENNReal.ofReal ((I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|) ≤
      discreteFracMaximalENorm α a n :=
  le_iSup_of_le I <| le_iSup_of_le hI <| le_iSup_of_le hn le_rfl

/-- Elimination bound for `discreteFracMaximalENorm`: an upper bound on every discrete interval
containing `n` yields an upper bound on `discreteFracMaximalENorm α a n`. -/
theorem discreteFracMaximalENorm_le {α : ℝ} {a : ℤ → ℝ} {n : ℤ} {t : ℝ≥0∞}
    (h : ∀ I : Finset ℤ, IsDiscreteInterval I → n ∈ I →
      ENNReal.ofReal ((I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|) ≤ t) :
    discreteFracMaximalENorm α a n ≤ t :=
  iSup_le fun I ↦ iSup_le fun hI ↦ iSup_le fun hn ↦ h I hI hn

theorem discreteFracMaximalENorm_le_iff {α : ℝ} {a : ℤ → ℝ} {n : ℤ} {t : ℝ≥0∞} :
    discreteFracMaximalENorm α a n ≤ t ↔
      ∀ I : Finset ℤ, IsDiscreteInterval I → n ∈ I →
        ENNReal.ofReal ((I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|) ≤ t := by
  rw [discreteFracMaximalENorm_def]
  simp only [iSup_le_iff]

theorem lt_discreteFracMaximalENorm_iff {t : ℝ≥0∞} {α : ℝ} {a : ℤ → ℝ} {n : ℤ} :
    t < discreteFracMaximalENorm α a n ↔
      ∃ I : Finset ℤ, IsDiscreteInterval I ∧ n ∈ I ∧
        t < ENNReal.ofReal ((I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|) := by
  rw [discreteFracMaximalENorm_def]
  simp only [lt_iSup_iff, exists_prop]

@[simp] theorem discreteFracMaximalENorm_zero (α : ℝ) (n : ℤ) :
    discreteFracMaximalENorm α 0 n = 0 :=
  le_antisymm (discreteFracMaximalENorm_le fun _ _ _ ↦ by simp) bot_le

@[simp] theorem discreteFracMaximal_zero (α : ℝ) (n : ℤ) :
    discreteFracMaximal α 0 n = 0 := by
  rw [discreteFracMaximal_def, discreteFracMaximalENorm_zero, ENNReal.toReal_zero]

@[simp] theorem discreteHLMaximalENorm_zero (n : ℤ) :
    discreteHLMaximalENorm 0 n = 0 := by
  rw [discreteHLMaximalENorm_def, discreteFracMaximalENorm_zero]

@[simp] theorem discreteHLMaximal_zero (n : ℤ) :
    discreteHLMaximal 0 n = 0 := by
  rw [discreteHLMaximal_def, discreteFracMaximal_zero]

@[simp] theorem discreteFracMaximalENorm_abs (α : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    discreteFracMaximalENorm α (fun k ↦ |a k|) n = discreteFracMaximalENorm α a n := by
  simp only [discreteFracMaximalENorm_def, abs_abs]

@[simp] theorem discreteFracMaximal_abs (α : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    discreteFracMaximal α (fun k ↦ |a k|) n = discreteFracMaximal α a n := by
  rw [discreteFracMaximal_def, discreteFracMaximalENorm_abs, discreteFracMaximal_def]

@[simp] theorem discreteHLMaximalENorm_abs (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximalENorm (fun k ↦ |a k|) n = discreteHLMaximalENorm a n := by
  rw [discreteHLMaximalENorm_def, discreteFracMaximalENorm_abs, discreteHLMaximalENorm_def]

@[simp] theorem discreteHLMaximal_abs (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximal (fun k ↦ |a k|) n = discreteHLMaximal a n := by
  rw [discreteHLMaximal_def, discreteFracMaximal_abs, discreteHLMaximal_def]

@[simp] theorem discreteFracMaximalENorm_neg (α : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    discreteFracMaximalENorm α (-a) n = discreteFracMaximalENorm α a n := by
  simp only [discreteFracMaximalENorm_def, Pi.neg_apply, abs_neg]

@[simp] theorem discreteFracMaximal_neg (α : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    discreteFracMaximal α (-a) n = discreteFracMaximal α a n := by
  rw [discreteFracMaximal_def, discreteFracMaximalENorm_neg, discreteFracMaximal_def]

@[simp] theorem discreteHLMaximalENorm_neg (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximalENorm (-a) n = discreteHLMaximalENorm a n := by
  rw [discreteHLMaximalENorm_def, discreteFracMaximalENorm_neg, discreteHLMaximalENorm_def]

@[simp] theorem discreteHLMaximal_neg (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximal (-a) n = discreteHLMaximal a n := by
  rw [discreteHLMaximal_def, discreteFracMaximal_neg, discreteHLMaximal_def]

/-- Monotonicity of `discreteFracMaximalENorm` under pointwise absolute-value domination. -/
theorem discreteFracMaximalENorm_mono_abs (α : ℝ) {a b : ℤ → ℝ} (hab : ∀ k, |a k| ≤ |b k|)
    (n : ℤ) :
    discreteFracMaximalENorm α a n ≤ discreteFracMaximalENorm α b n := by
  refine discreteFracMaximalENorm_le fun I hI hn ↦ ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans (mul_sum_abs_le_discreteFracMaximalENorm α b hI hn)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hab k)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Monotonicity of `discreteHLMaximalENorm` under pointwise absolute-value domination. -/
theorem discreteHLMaximalENorm_mono_abs {a b : ℤ → ℝ} (hab : ∀ k, |a k| ≤ |b k|) (n : ℤ) :
    discreteHLMaximalENorm a n ≤ discreteHLMaximalENorm b n :=
  discreteFracMaximalENorm_mono_abs 0 hab n

/-- Absolute homogeneity of `discreteFracMaximalENorm`. -/
theorem discreteFracMaximalENorm_const_smul (α c : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    discreteFracMaximalENorm α (c • a) n = ENNReal.ofReal |c| * discreteFracMaximalENorm α a n := by
  rw [discreteFracMaximalENorm_def, discreteFracMaximalENorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun I ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg c)]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  ring

/-- Absolute homogeneity of `discreteHLMaximalENorm`. -/
theorem discreteHLMaximalENorm_const_smul (c : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximalENorm (c • a) n = ENNReal.ofReal |c| * discreteHLMaximalENorm a n :=
  discreteFracMaximalENorm_const_smul 0 c a n

/-- Subadditivity of `discreteFracMaximalENorm`. -/
theorem discreteFracMaximalENorm_add_le (α : ℝ) (a b : ℤ → ℝ) (n : ℤ) :
    discreteFracMaximalENorm α (a + b) n ≤
      discreteFracMaximalENorm α a n + discreteFracMaximalENorm α b n := by
  refine discreteFracMaximalENorm_le fun I hI hn ↦ ?_
  have hw : 0 ≤ (I.card : ℝ) ^ (α - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsum :
      (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |(a + b) k| ≤
        (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k| +
          (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |b k| := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ ↦ abs_add_le (a k) (b k)) hw
  calc
    ENNReal.ofReal ((I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |(a + b) k|)
      ≤ ENNReal.ofReal ((I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k| +
          (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |b k|) := ENNReal.ofReal_le_ofReal hsum
    _ = ENNReal.ofReal ((I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|) +
          ENNReal.ofReal ((I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |b k|) :=
      ENNReal.ofReal_add (intervalTerm_nonneg α a I) (intervalTerm_nonneg α b I)
    _ ≤ discreteFracMaximalENorm α a n + discreteFracMaximalENorm α b n :=
      add_le_add (mul_sum_abs_le_discreteFracMaximalENorm α a hI hn)
        (mul_sum_abs_le_discreteFracMaximalENorm α b hI hn)

/-- Subadditivity of `discreteHLMaximalENorm`. -/
theorem discreteHLMaximalENorm_add_le (a b : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximalENorm (a + b) n ≤ discreteHLMaximalENorm a n + discreteHLMaximalENorm b n :=
  discreteFracMaximalENorm_add_le 0 a b n

/-- Pointwise extended lower bound: `|a(n)| ≤ M_α a(n)` in `ℝ≥0∞` (taking `I = {n}`). -/
theorem ofReal_abs_le_discreteFracMaximalENorm (α : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    ENNReal.ofReal |a n| ≤ discreteFracMaximalENorm α a n := by
  have h := mul_sum_abs_le_discreteFracMaximalENorm α a
    (isDiscreteInterval_singleton n) (Finset.mem_singleton_self n)
  rwa [Finset.card_singleton, Nat.cast_one, Real.one_rpow, one_mul, Finset.sum_singleton] at h

/-- Pointwise extended lower bound for the uncentered Hardy–Littlewood maximal operator:
`|a(n)| ≤ M a(n)` in `ℝ≥0∞`. -/
theorem ofReal_abs_le_discreteHLMaximalENorm (a : ℤ → ℝ) (n : ℤ) :
    ENNReal.ofReal |a n| ≤ discreteHLMaximalENorm a n :=
  ofReal_abs_le_discreteFracMaximalENorm 0 a n

/-- Pointwise real lower bound: `|a(n)| ≤ M_α a(n)` whenever
`discreteFracMaximalENorm α a n < ⊤`. -/
theorem abs_le_discreteFracMaximal {α : ℝ} {a : ℤ → ℝ} {n : ℤ}
    (ha : discreteFracMaximalENorm α a n < ⊤) :
    |a n| ≤ discreteFracMaximal α a n := by
  have h := ENNReal.toReal_mono ha.ne (ofReal_abs_le_discreteFracMaximalENorm α a n)
  rwa [ENNReal.toReal_ofReal (abs_nonneg (a n))] at h

/-- Pointwise real lower bound: `|a(n)| ≤ M a(n)` whenever `discreteHLMaximalENorm a n < ⊤`. -/
theorem abs_le_discreteHLMaximal {a : ℤ → ℝ} {n : ℤ} (ha : discreteHLMaximalENorm a n < ⊤) :
    |a n| ≤ discreteHLMaximal a n :=
  abs_le_discreteFracMaximal ha

/-- `ℓ^∞` bound for `discreteHLMaximalENorm`: if `|a(k)| ≤ M` for all `k`, then
`discreteHLMaximalENorm a n ≤ ENNReal.ofReal M`. -/
theorem discreteHLMaximalENorm_le_of_bdd {a : ℤ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M) (n : ℤ) :
    discreteHLMaximalENorm a n ≤ ENNReal.ofReal M := by
  rw [discreteHLMaximalENorm_def]
  refine discreteFracMaximalENorm_le fun I hI _ ↦ ENNReal.ofReal_le_ofReal ?_
  have hcard : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  rw [zero_sub, Real.rpow_neg_one, inv_mul_eq_div, div_le_iff₀ hcard]
  calc
    ∑ k ∈ I, |a k| ≤ ∑ _k ∈ I, M := Finset.sum_le_sum fun k _ ↦ ha k
    _ = M * (I.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `ℓ^∞` bound for `discreteHLMaximal`: if `|a(k)| ≤ M` for all `k`, then
`discreteHLMaximal a n ≤ M`. -/
theorem discreteHLMaximal_le_of_bdd {a : ℤ → ℝ} {M : ℝ} (ha : ∀ k, |a k| ≤ M) (n : ℤ) :
    discreteHLMaximal a n ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (a n)).trans (ha n)
  rw [discreteHLMaximal_def, discreteFracMaximal_def, ← discreteHLMaximalENorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (discreteHLMaximalENorm_le_of_bdd ha n)).trans_eq (ENNReal.toReal_ofReal hM)

/-! ### 2. Pointwise Finiteness on `ℓ^p(ℤ)` for `1 ≤ p` and `α * p ≤ 1` -/

/-- Pointwise `ℓ^p(ℤ)` domination of `discreteFracMaximalENorm` for `1 ≤ p` and `α * p ≤ 1`:
`M_α a(n) ≤ (∑_{k ∈ ℤ} |a(k)|^p)^{1/p}` in `ℝ≥0∞`. -/
theorem discreteFracMaximalENorm_le_rpow_tsum {α p : ℝ} (hp : 1 ≤ p)
    (hαp : α * p ≤ 1) {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) (n : ℤ) :
    discreteFracMaximalENorm α a n ≤ ENNReal.ofReal ((∑' k : ℤ, |a k| ^ p) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hnonneg : ∀ k : ℤ, 0 ≤ |a k| ^ p := fun k ↦ Real.rpow_nonneg (abs_nonneg (a k)) p
  refine discreteFracMaximalENorm_le fun I hI _ ↦ ENNReal.ofReal_le_ofReal ?_
  have hcard1 : (1 : ℝ) ≤ (I.card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hI.card_pos
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := zero_lt_one.trans_le hcard1
  have hsum_le_tsum : ∑ k ∈ I, |a k| ^ p ≤ ∑' k : ℤ, |a k| ^ p :=
    ha.sum_le_tsum I fun k _ ↦ hnonneg k
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hα1 : α - 1 ≤ 0 := by linarith
    have hpow : (I.card : ℝ) ^ (α - 1) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hcard1 hα1).trans_eq (Real.rpow_zero _)
    have hsum1 : ∑ k ∈ I, |a k| ≤ ∑' k : ℤ, |a k| ^ (1 : ℝ) := by
      simpa only [Real.rpow_one] using hsum_le_tsum
    calc
      (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|
        ≤ 1 * ∑' k : ℤ, |a k| ^ (1 : ℝ) :=
        mul_le_mul hpow hsum1 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
      _ = (∑' k : ℤ, |a k| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) := by
        rw [one_mul, div_one, Real.rpow_one]
  · set q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp1, ?_⟩
      have hpm1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
      dsimp only [q]; field_simp; ring
    have hinvq : 1 / q = 1 - 1 / p := by
      have h := hpq.inv_add_inv_eq_inv
      simp only [one_div] at h ⊢
      linarith
    have hholder :
        ∑ k ∈ I, |a k| ≤
          (∑ k ∈ I, |a k| ^ p) ^ (1 / p) * (I.card : ℝ) ^ (1 - 1 / p) := by
      have h := Real.inner_le_Lp_mul_Lq_of_nonneg I hpq
        (fun k _ ↦ abs_nonneg (a k)) (fun _ _ ↦ zero_le_one)
      simpa only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, hinvq] using h
    have hexp : α - 1 / p ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hp0]
      exact hαp
    have hpow : (I.card : ℝ) ^ (α - 1 / p) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hcard1 hexp).trans_eq (Real.rpow_zero _)
    have hrpow_le :
        (∑ k ∈ I, |a k| ^ p) ^ (1 / p) ≤ (∑' k : ℤ, |a k| ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ hnonneg _) hsum_le_tsum
        (one_div_nonneg.mpr hp0.le)
    calc
      (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k|
        ≤ (I.card : ℝ) ^ (α - 1) *
            ((∑ k ∈ I, |a k| ^ p) ^ (1 / p) * (I.card : ℝ) ^ (1 - 1 / p)) :=
        mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hcard_pos.le _)
      _ = (I.card : ℝ) ^ (α - 1 / p) * (∑ k ∈ I, |a k| ^ p) ^ (1 / p) := by
        rw [← mul_assoc, mul_right_comm, ← Real.rpow_add hcard_pos]
        congr 2; ring
      _ ≤ 1 * (∑' k : ℤ, |a k| ^ p) ^ (1 / p) :=
        mul_le_mul hpow hrpow_le
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ hnonneg _) _) zero_le_one
      _ = (∑' k : ℤ, |a k| ^ p) ^ (1 / p) := one_mul _

/-- Pointwise finiteness of `discreteFracMaximalENorm` on `ℓ^p(ℤ)` when `1 ≤ p` and `α * p ≤ 1`. -/
theorem discreteFracMaximalENorm_lt_top_of_summable_rpow {α p : ℝ} (hp : 1 ≤ p)
    (hαp : α * p ≤ 1) {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) (n : ℤ) :
    discreteFracMaximalENorm α a n < ⊤ :=
  (discreteFracMaximalENorm_le_rpow_tsum hp hαp ha n).trans_lt ENNReal.ofReal_lt_top

/-- Real-valued `ℓ^p(ℤ)` domination of `discreteFracMaximal` for `1 ≤ p` and `α * p ≤ 1`. -/
theorem discreteFracMaximal_le_rpow_tsum {α p : ℝ} (hp : 1 ≤ p) (hαp : α * p ≤ 1)
    {a : ℤ → ℝ} (ha : Summable (fun k : ℤ ↦ |a k| ^ p)) (n : ℤ) :
    discreteFracMaximal α a n ≤ (∑' k : ℤ, |a k| ^ p) ^ (1 / p) := by
  rw [discreteFracMaximal_def]
  have hnonneg : 0 ≤ (∑' k : ℤ, |a k| ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (discreteFracMaximalENorm_le_rpow_tsum hp hαp ha n)).trans_eq (ENNReal.toReal_ofReal hnonneg)

/-- Each discrete interval term containing `n` is bounded above by `discreteFracMaximal α a n`
whenever `discreteFracMaximalENorm α a n < ⊤`. -/
theorem mul_sum_abs_le_discreteFracMaximal {α : ℝ} {a : ℤ → ℝ} {n : ℤ} {I : Finset ℤ}
    (ha : discreteFracMaximalENorm α a n < ⊤) (hI : IsDiscreteInterval I) (hn : n ∈ I) :
    (I.card : ℝ) ^ (α - 1) * ∑ k ∈ I, |a k| ≤ discreteFracMaximal α a n := by
  have h := ENNReal.toReal_mono ha.ne (mul_sum_abs_le_discreteFracMaximalENorm α a hI hn)
  rwa [ENNReal.toReal_ofReal (intervalTerm_nonneg α a I)] at h

/-- Subadditivity of `discreteFracMaximal` under pointwise finiteness. -/
theorem discreteFracMaximal_add_le {α : ℝ} {a b : ℤ → ℝ} {n : ℤ}
    (ha : discreteFracMaximalENorm α a n < ⊤) (hb : discreteFracMaximalENorm α b n < ⊤) :
    discreteFracMaximal α (a + b) n ≤
      discreteFracMaximal α a n + discreteFracMaximal α b n := by
  calc
    discreteFracMaximal α (a + b) n
      ≤ (discreteFracMaximalENorm α a n + discreteFracMaximalENorm α b n).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha.ne, hb.ne⟩)
        (discreteFracMaximalENorm_add_le α a b n)
    _ = discreteFracMaximal α a n + discreteFracMaximal α b n :=
      ENNReal.toReal_add ha.ne hb.ne

/-- Absolute homogeneity of `discreteFracMaximal`. -/
theorem discreteFracMaximal_const_smul (α c : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    discreteFracMaximal α (c • a) n = |c| * discreteFracMaximal α a n := by
  rw [discreteFracMaximal_def, discreteFracMaximalENorm_const_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), discreteFracMaximal_def]

/-- Subadditivity of `discreteHLMaximal` under pointwise finiteness. -/
theorem discreteHLMaximal_add_le {a b : ℤ → ℝ} {n : ℤ}
    (ha : discreteHLMaximalENorm a n < ⊤) (hb : discreteHLMaximalENorm b n < ⊤) :
    discreteHLMaximal (a + b) n ≤ discreteHLMaximal a n + discreteHLMaximal b n :=
  discreteFracMaximal_add_le ha hb

/-- Absolute homogeneity of `discreteHLMaximal`. -/
theorem discreteHLMaximal_const_smul (c : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximal (c • a) n = |c| * discreteHLMaximal a n :=
  discreteFracMaximal_const_smul 0 c a n

/-! ### 3. Comparison with Centered `discreteMaximalENorm` and `ℓ^p(ℤ)` Boundedness -/

/-- The centered discrete maximal operator is dominated pointwise by the uncentered discrete
Hardy–Littlewood maximal operator: `discreteMaximalENorm a n ≤ discreteHLMaximalENorm a n`. -/
theorem discreteMaximalENorm_le_discreteHLMaximalENorm (a : ℤ → ℝ) (n : ℤ) :
    discreteMaximalENorm a n ≤ discreteHLMaximalENorm a n := by
  rw [discreteMaximalENorm_def, discreteHLMaximalENorm_def]
  refine iSup_le fun N ↦ ?_
  have h := mul_sum_abs_le_discreteFracMaximalENorm 0 a
    (isDiscreteInterval_discreteSymmInterval n N) (self_mem_discreteSymmInterval n N)
  rwa [zero_sub, Real.rpow_neg_one, inv_mul_eq_div] at h

/-- The uncentered discrete Hardy–Littlewood maximal operator is dominated pointwise by twice the
centered discrete maximal operator: `discreteHLMaximalENorm a n ≤ 2 * discreteMaximalENorm a n`. -/
theorem discreteHLMaximalENorm_le_two_mul_discreteMaximalENorm (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximalENorm a n ≤ 2 * discreteMaximalENorm a n := by
  rw [discreteHLMaximalENorm_def]
  refine discreteFracMaximalENorm_le fun I hI hn ↦ ?_
  rcases hI with ⟨u, v, huv, rfl⟩
  rw [Finset.mem_Icc] at hn
  let R : ℕ := Int.toNat (max (n - u) (v - n))
  have hR_nonneg : 0 ≤ max (n - u) (v - n) := le_max_of_le_left (sub_nonneg.mpr hn.1)
  have hR_coe : (R : ℤ) = max (n - u) (v - n) := Int.toNat_of_nonneg hR_nonneg
  have hsub : Finset.Icc u v ⊆ discreteSymmInterval n R := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [mem_discreteSymmInterval]
    have hnu : n - u ≤ (R : ℤ) := hR_coe ▸ le_max_left _ _
    have hvn : v - n ≤ (R : ℤ) := hR_coe ▸ le_max_right _ _
    omega
  have hcard_le : (discreteSymmInterval n R).card ≤ 2 * (Finset.Icc u v).card := by
    rw [card_discreteSymmInterval, Int.card_Icc]
    have hv_nonneg : 0 ≤ v + 1 - u := by omega
    have hvu : (R : ℤ) ≤ v - u := hR_coe ▸ max_le (by omega) (by omega)
    zify [hv_nonneg]
    omega
  have hcardI_pos : (0 : ℝ) < ((Finset.Icc u v).card : ℝ) := by
    exact_mod_cast (Finset.nonempty_Icc.mpr huv).card_pos
  have hcardS_pos : (0 : ℝ) < ((discreteSymmInterval n R).card : ℝ) := by
    exact_mod_cast (discreteSymmInterval_nonempty n R).card_pos
  have hsum_le : ∑ k ∈ Finset.Icc u v, |a k| ≤ ∑ k ∈ discreteSymmInterval n R, |a k| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
  have hcard_leR :
      ((discreteSymmInterval n R).card : ℝ) ≤ 2 * ((Finset.Icc u v).card : ℝ) := by
    exact_mod_cast hcard_le
  have havg :
      ((Finset.Icc u v).card : ℝ) ^ (0 - 1 : ℝ) * ∑ k ∈ Finset.Icc u v, |a k| ≤
        2 * ((∑ k ∈ discreteSymmInterval n R, |a k|) /
          ((discreteSymmInterval n R).card : ℝ)) := by
    rw [zero_sub, Real.rpow_neg_one, inv_mul_eq_div, div_le_iff₀ hcardI_pos, mul_div_assoc',
      div_mul_eq_mul_div, le_div_iff₀ hcardS_pos]
    calc
      (∑ k ∈ Finset.Icc u v, |a k|) * ((discreteSymmInterval n R).card : ℝ)
        ≤ (∑ k ∈ discreteSymmInterval n R, |a k|) * (2 * ((Finset.Icc u v).card : ℝ)) :=
        mul_le_mul hsum_le hcard_leR (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = (2 * ∑ k ∈ discreteSymmInterval n R, |a k|) * ((Finset.Icc u v).card : ℝ) := by
        ring
  have hof := ENNReal.ofReal_le_ofReal havg
  rw [ENNReal.ofReal_mul zero_le_two] at hof
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  rw [h2] at hof
  refine hof.trans (mul_le_mul_right ?_ 2)
  rw [discreteMaximalENorm_def]
  exact le_iSup (f := fun N : ℕ ↦
    ENNReal.ofReal ((∑ k ∈ discreteSymmInterval n N, |a k|) /
      ((discreteSymmInterval n N).card : ℝ))) R

/-- Pointwise real-valued domination `discreteMaximal a n ≤ discreteHLMaximal a n`. -/
theorem discreteMaximal_le_discreteHLMaximal (a : ℤ → ℝ) (n : ℤ) :
    discreteMaximal a n ≤ discreteHLMaximal a n := by
  by_cases htop : discreteHLMaximalENorm a n = ⊤
  · have h2 : (2 : ℝ≥0∞) * discreteMaximalENorm a n = ⊤ :=
      top_unique (htop ▸ discreteHLMaximalENorm_le_two_mul_discreteMaximalENorm a n)
    have hmax : discreteMaximalENorm a n = ⊤ := by
      rcases ENNReal.mul_eq_top.mp h2 with ⟨-, hmax⟩ | ⟨h2top, -⟩
      · exact hmax
      · exact absurd h2top (by norm_num)
    rw [discreteMaximal_def, hmax, ENNReal.toReal_top]
    exact discreteHLMaximal_nonneg a n
  · rw [discreteMaximal_def, discreteHLMaximal_def, discreteFracMaximal_def,
      ← discreteHLMaximalENorm_def]
    exact ENNReal.toReal_mono htop (discreteMaximalENorm_le_discreteHLMaximalENorm a n)

/-- Pointwise real-valued domination `discreteHLMaximal a n ≤ 2 * discreteMaximal a n`. -/
theorem discreteHLMaximal_le_two_mul_discreteMaximal (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximal a n ≤ 2 * discreteMaximal a n := by
  by_cases htop : discreteMaximalENorm a n = ⊤
  · have hhl : discreteHLMaximalENorm a n = ⊤ :=
      top_unique (htop ▸ discreteMaximalENorm_le_discreteHLMaximalENorm a n)
    rw [discreteHLMaximal_def, discreteFracMaximal_def, ← discreteHLMaximalENorm_def,
      hhl, ENNReal.toReal_top]
    exact mul_nonneg zero_le_two (discreteMaximal_nonneg a n)
  · have h2top : (2 : ℝ≥0∞) * discreteMaximalENorm a n ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) htop
    calc
      discreteHLMaximal a n
        ≤ ((2 : ℝ≥0∞) * discreteMaximalENorm a n).toReal :=
        ENNReal.toReal_mono h2top (discreteHLMaximalENorm_le_two_mul_discreteMaximalENorm a n)
      _ = 2 * discreteMaximal a n := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, discreteMaximal_def]

/-- Equivalence of pointwise finiteness for the centered and uncentered discrete Hardy–Littlewood
maximal operators: `discreteHLMaximalENorm a n < ⊤ ↔ discreteMaximalENorm a n < ⊤`. -/
theorem discreteHLMaximalENorm_lt_top_iff (a : ℤ → ℝ) (n : ℤ) :
    discreteHLMaximalENorm a n < ⊤ ↔ discreteMaximalENorm a n < ⊤ :=
  ⟨fun h ↦ (discreteMaximalENorm_le_discreteHLMaximalENorm a n).trans_lt h,
    fun h ↦ (discreteHLMaximalENorm_le_two_mul_discreteMaximalENorm a n).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top h)⟩

/-- Strong-type `(p, p)` boundedness of the uncentered discrete Hardy–Littlewood maximal operator
`discreteHLMaximalENorm` on `ℓ^p(ℤ)` for `1 < p`. -/
theorem discreteHLMaximal_lp_bound {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ a : ℤ → ℝ,
      (∑' n : ℤ, discreteHLMaximalENorm a n ^ p) ^ (1 / p) ≤
        ENNReal.ofReal C * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C₀, hC₀, hbound⟩ := discreteMaximal_lp_bound hp
  refine ⟨2 * C₀, mul_pos zero_lt_two hC₀, fun a ↦ ?_⟩
  have hsum :
      ∑' n : ℤ, discreteHLMaximalENorm a n ^ p ≤
        (2 : ℝ≥0∞) ^ p * ∑' n : ℤ, discreteMaximalENorm a n ^ p := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    calc
      discreteHLMaximalENorm a n ^ p
        ≤ (2 * discreteMaximalENorm a n) ^ p :=
        ENNReal.rpow_le_rpow (discreteHLMaximalENorm_le_two_mul_discreteMaximalENorm a n) hp0.le
      _ = (2 : ℝ≥0∞) ^ p * discreteMaximalENorm a n ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
  have hrpow := ENNReal.rpow_le_rpow hsum (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hrpow
  calc
    (∑' n : ℤ, discreteHLMaximalENorm a n ^ p) ^ (1 / p)
      ≤ 2 * (∑' n : ℤ, discreteMaximalENorm a n ^ p) ^ (1 / p) := hrpow
    _ ≤ 2 * (ENNReal.ofReal C₀ * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p)) :=
      mul_le_mul_right (hbound a) 2
    _ = ENNReal.ofReal (2 * C₀) * (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) ^ (1 / p) := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [← mul_assoc, h2, ENNReal.ofReal_mul zero_le_two]

/-- Real-valued strong-type `(p, p)` boundedness and `ℓ^p(ℤ)` summability preservation for the
uncentered discrete Hardy–Littlewood maximal operator `discreteHLMaximal` when `1 < p`. -/
theorem discreteHLMaximal_summable_rpow {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ a : ℤ → ℝ, Summable (fun k : ℤ ↦ |a k| ^ p) →
      Summable (fun n : ℤ ↦ (discreteHLMaximal a n) ^ p) ∧
        ∑' n : ℤ, (discreteHLMaximal a n) ^ p ≤ C * ∑' k : ℤ, |a k| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨C₀, hC₀, hbound⟩ := discreteHLMaximal_lp_bound hp
  refine ⟨C₀ ^ p, Real.rpow_pos_of_pos hC₀ p, fun a ha ↦ ?_⟩
  have htsum_bound :
      ∑' n : ℤ, discreteHLMaximalENorm a n ^ p ≤
        ENNReal.ofReal (C₀ ^ p * ∑' k : ℤ, |a k| ^ p) := by
    have hpow := ENNReal.rpow_le_rpow (hbound a) hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hC₀.le hp0.le] at hpow
    have htsum_a :
        (∑' k : ℤ, ENNReal.ofReal |a k| ^ p) = ENNReal.ofReal (∑' k : ℤ, |a k| ^ p) := by
      have hcongr :
          (fun k : ℤ ↦ ENNReal.ofReal |a k| ^ p) = fun k : ℤ ↦ ENNReal.ofReal (|a k| ^ p) := by
        ext k
        exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (a k)) hp0.le
      rw [hcongr, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (abs_nonneg _) p) ha]
    rw [htsum_a, ← ENNReal.ofReal_mul (Real.rpow_nonneg hC₀.le p)] at hpow
    exact hpow
  have hfin : ∀ n : ℤ, discreteHLMaximalENorm a n < ⊤ :=
    discreteFracMaximalENorm_lt_top_of_summable_rpow hp.le (by linarith) ha
  have hreal_tsum :
      (∑' n : ℤ, ENNReal.ofReal ((discreteHLMaximal a n) ^ p)) ≤
        ENNReal.ofReal (C₀ ^ p * ∑' k : ℤ, |a k| ^ p) := by
    refine (le_of_eq ?_).trans htsum_bound
    refine tsum_congr fun n ↦ ?_
    rw [discreteHLMaximal_def, discreteFracMaximal_def, ← discreteHLMaximalENorm_def,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ENNReal.ofReal_toReal (hfin n).ne]
  have hpart :
      ∀ s : Finset ℤ,
        ∑ n ∈ s, (discreteHLMaximal a n) ^ p ≤ C₀ ^ p * ∑' k : ℤ, |a k| ^ p := by
    intro s
    have hle :
        ENNReal.ofReal (∑ n ∈ s, (discreteHLMaximal a n) ^ p) ≤
          ENNReal.ofReal (C₀ ^ p * ∑' k : ℤ, |a k| ^ p) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        Real.rpow_nonneg (discreteHLMaximal_nonneg a _) p]
      exact (sum_le_tsum s).trans hreal_tsum
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg hC₀.le p)
        (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p))).mp hle
  refine ⟨summable_of_sum_le (fun n ↦ Real.rpow_nonneg (discreteHLMaximal_nonneg a n) p) hpart,
    Real.tsum_le_of_sum_le (fun n ↦ Real.rpow_nonneg (discreteHLMaximal_nonneg a n) p) hpart⟩

end Papers.arxiv_2204_04331
