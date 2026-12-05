module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen, "Spectacularly large
   expansion coefficients in M\"untz's theorem", arXiv:2208.04176 (v1),
   https://arxiv.org/abs/2208.04176. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.MuntzSzasz
public import Mathlib.Data.Nat.Nth

import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Müntz's Approximation Theorem and Sparse Exponent Examples on $[0, 1]$

This module formalizes Section 1 of Lloyd N. Trefethen, *Spectacularly large expansion coefficients
in Müntz's theorem* (`arXiv:2208.04176v1`), establishing the uniform Müntz approximation criterion
for strictly increasing exponent sequences $0 = a_0 < a_1 < a_2 < \cdots$ on $C([0, 1], \mathbb{R})$
together with the even-power and prime-power density corollaries, the quantitative uniform
even-polynomial approximation bridge, and a convergent-reciprocal non-density sharpness witness.

## Main declarations

All declarations live in `namespace Papers.arxiv_2208_04176`:

* `topologicalClosure_span_muntzPower_eq_top_iff`, `dense_span_muntzPower_iff`,
  `tsum_ofReal_one_div_eq_top_iff`, `dense_span_muntzPower_iff_tsum_eq_top`: uniform Müntz
  approximation theorem on $C([0, 1], \mathbb{R})$ for $0 = a_0 < a_1 < a_2 < \cdots$ in both
  `Summable` and `ℝ≥0∞`-`tsum` forms.
* `evenMuntzExponent`, `evenMuntzExponent_def`, `evenMuntzExponent_apply`,
  `evenMuntzExponent_zero`, `evenMuntzExponent_nonneg`, `strictMono_evenMuntzExponent`,
  `not_summable_one_div_evenMuntzExponent_succ`, `topologicalClosure_span_even_muntzPower_eq_top`,
  `dense_span_even_muntzPower`, `exists_even_pow_approx`: even-power exponent sequence $a_k = 2k$,
  density of $\mathrm{span}\{1, x^2, x^4, \dots\}$ in $C([0, 1], \mathbb{R})$, and quantitative
  uniform approximation by finite sums $\sum_{k=0}^n c_k x^{2k}$.
* `primeMuntzExponent`, `primeMuntzExponent_def`, `primeMuntzExponent_zero`,
  `primeMuntzExponent_succ`, `primeMuntzExponent_nonneg`, `strictMono_primeMuntzExponent`,
  `not_summable_one_div_primeMuntzExponent_succ`, `topologicalClosure_span_prime_muntzPower_eq_top`,
  `dense_span_prime_muntzPower`: prime-power exponent sequence
  $0, 2, 3, 5, \dots, 89, 97, \dots$ and uniform density of
  $\mathrm{span}\{1, x^2, x^3, \dots\}$ in $C([0, 1], \mathbb{R})$.
* `sqMuntzExponent`, `sqMuntzExponent_def`, `sqMuntzExponent_zero`, `sqMuntzExponent_succ`,
  `sqMuntzExponent_nonneg`, `strictMono_sqMuntzExponent`, `summable_one_div_sqMuntzExponent_succ`,
  `topologicalClosure_span_sqMuntzExponent_ne_top`, `not_dense_span_sq_muntzPower`: square-exponent
  sequence $a_0 = 0$, $a_k = k^2$ ($k \ge 1$) witnessing the non-density direction of Müntz's
  criterion.

## Source correspondence

* `p.tex` (`sec1`, `arXiv:2208.04176v1`):
  - `thm1` and `muentzcond` (lines 52–80, with linear-span convention stated on lines 53–54):
    `topologicalClosure_span_muntzPower_eq_top_iff`, `dense_span_muntzPower_iff`,
    `tsum_ofReal_one_div_eq_top_iff`, `dense_span_muntzPower_iff_tsum_eq_top`.
  - `evens` (lines 67–70, 83) and existence of approximations in `prob` (lines 106–112):
    `evenMuntzExponent`, `topologicalClosure_span_even_muntzPower_eq_top`,
    `dense_span_even_muntzPower`, `exists_even_pow_approx`.
  - `primes` (lines 84–88): `primeMuntzExponent`,
    `topologicalClosure_span_prime_muntzPower_eq_top`, `dense_span_prime_muntzPower`.
  - Sharpness witness for the converse of `thm1`: `sqMuntzExponent`,
    `topologicalClosure_span_sqMuntzExponent_ne_top`, `not_dense_span_sq_muntzPower`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04176

open ContinuousMap
open scoped ENNReal

/-! ### Müntz's approximation theorem on $C([0, 1], \mathbb{R})$ -/

private theorem range_muntzPower_eq_insert_one {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha : ∀ k, 0 ≤ a k) (ha_succ : ∀ k, 0 ≤ a (k + 1)) :
    (Set.range fun k : ℕ ↦ muntzPower (a k) (ha k)) =
      insert (1 : C(Set.Icc (0 : ℝ) 1, ℝ))
        (Set.range fun k : ℕ ↦ muntzPower (a (k + 1)) (ha_succ k)) := by
  ext g
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨_ | k, rfl⟩
    · left
      ext t
      simp [ha0]
    · exact Or.inr ⟨k, rfl⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · refine ⟨0, ?_⟩
      ext t
      simp [ha0]
    · exact ⟨k + 1, rfl⟩

/-- For any strictly increasing real exponent sequence $(a_k)_{k \in \mathbb{N}}$ with $a_0 = 0$,
the closed linear span of $\{x^{a_k} : k \in \mathbb{N}\}$ in $C([0, 1], \mathbb{R})$ is the whole
space if and only if $\sum_{k=1}^\infty a_k^{-1}$ diverges. -/
theorem topologicalClosure_span_muntzPower_eq_top_iff {a : ℕ → ℝ}
    (ha0 : a 0 = 0) (ha : StrictMono a) :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦
      muntzPower (a k) (ha0 ▸ ha.monotone (Nat.zero_le k)))).topologicalClosure = ⊤ ↔
      ¬ Summable (fun k : ℕ ↦ 1 / a (k + 1)) := by
  have hmono : StrictMono (fun k : ℕ ↦ a (k + 1)) := ha.comp (strictMono_id.add_const 1)
  have hpos0 : 0 < a 1 := ha0 ▸ ha Nat.zero_lt_one
  rw [range_muntzPower_eq_insert_one ha0 (fun k ↦ ha0 ▸ ha.monotone (Nat.zero_le k))
    (fun k ↦ le_trans hpos0.le (hmono.monotone (Nat.zero_le k)))]
  exact topologicalClosure_span_insert_one_muntzPower_eq_top_iff_of_strictMono hmono hpos0

/-- Müntz's approximation theorem on $C([0, 1], \mathbb{R})$: for any strictly increasing real
exponent sequence $(a_k)_{k \in \mathbb{N}}$ with $a_0 = 0$, the real linear span of
$\{x^{a_k} : k \in \mathbb{N}\}$ is uniformly dense in $C([0, 1], \mathbb{R})$ if and only if
$\sum_{k=1}^\infty a_k^{-1}$ is not summable. -/
theorem dense_span_muntzPower_iff {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : StrictMono a) :
    Dense ((Submodule.span ℝ (Set.range fun k : ℕ ↦
      muntzPower (a k) (ha0 ▸ ha.monotone (Nat.zero_le k)))) :
        Set C(Set.Icc (0 : ℝ) 1, ℝ)) ↔
      ¬ Summable (fun k : ℕ ↦ 1 / a (k + 1)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact topologicalClosure_span_muntzPower_eq_top_iff ha0 ha

/-- For any strictly increasing real exponent sequence $(a_k)_{k \in \mathbb{N}}$ with $a_0 = 0$,
the extended nonnegative series $\sum_{k=1}^\infty a_k^{-1}$ in $\mathbb{R}_{\ge 0}^\infty$ equals
$\infty$ if and only if $(1 / a_{k+1})_{k \in \mathbb{N}}$ is not summable in $\mathbb{R}$. -/
theorem tsum_ofReal_one_div_eq_top_iff {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : StrictMono a) :
    (∑' k : ℕ, ENNReal.ofReal (1 / a (k + 1))) = ⊤ ↔
      ¬ Summable (fun k : ℕ ↦ 1 / a (k + 1)) := by
  refine ⟨fun htop hsum ↦ hsum.tsum_ofReal_ne_top htop, fun hdiv ↦ ?_⟩
  by_contra hne
  refine hdiv ?_
  let g : ℕ → NNReal := fun k ↦
    ⟨1 / a (k + 1), (one_div_pos.mpr (ha0 ▸ ha (Nat.succ_pos k))).le⟩
  have hcoe : (fun k : ℕ ↦ ENNReal.ofReal (1 / a (k + 1))) = fun k : ℕ ↦ (g k : ℝ≥0∞) := by
    ext k
    exact @ENNReal.ofReal_coe_nnreal (g k)
  rw [hcoe] at hne
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)

/-- Müntz's approximation theorem on $C([0, 1], \mathbb{R})$ expressed via divergence of the
extended series $\sum_{k=1}^\infty a_k^{-1} = \infty$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem dense_span_muntzPower_iff_tsum_eq_top {a : ℕ → ℝ}
    (ha0 : a 0 = 0) (ha : StrictMono a) :
    Dense ((Submodule.span ℝ (Set.range fun k : ℕ ↦
      muntzPower (a k) (ha0 ▸ ha.monotone (Nat.zero_le k)))) :
        Set C(Set.Icc (0 : ℝ) 1, ℝ)) ↔
      (∑' k : ℕ, ENNReal.ofReal (1 / a (k + 1))) = ⊤ :=
  (dense_span_muntzPower_iff ha0 ha).trans (tsum_ofReal_one_div_eq_top_iff ha0 ha).symm

/-! ### Even-power exponent sequence $a_k = 2k$ and uniform polynomial approximation -/

/-- The even Müntz exponent sequence $a_k = 2k$ corresponding to $1, x^2, x^4, \dots$. -/
noncomputable def evenMuntzExponent (k : ℕ) : ℝ := 2 * (k : ℝ)

/-- Definitional equation for `evenMuntzExponent`. -/
theorem evenMuntzExponent_def (k : ℕ) : evenMuntzExponent k = 2 * (k : ℝ) := by rfl

@[simp]
theorem evenMuntzExponent_apply (k : ℕ) : evenMuntzExponent k = 2 * (k : ℝ) := by rfl

/-- The initial even Müntz exponent is $0$. -/
theorem evenMuntzExponent_zero : evenMuntzExponent 0 = 0 := by simp

/-- Every even Müntz exponent is nonnegative. -/
theorem evenMuntzExponent_nonneg (k : ℕ) : 0 ≤ evenMuntzExponent k := by simp

/-- The even Müntz exponent sequence $k \mapsto 2k$ is strictly increasing. -/
theorem strictMono_evenMuntzExponent : StrictMono evenMuntzExponent := fun i j hij ↦ by
  simp [evenMuntzExponent_apply, hij]

/-- The reciprocal series $\sum_{k=0}^\infty \frac{1}{2(k + 1)}$ of positive even exponents
diverges. -/
theorem not_summable_one_div_evenMuntzExponent_succ :
    ¬ Summable (fun k : ℕ ↦ 1 / evenMuntzExponent (k + 1)) := by
  intro hsum
  have h2 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    refine (hsum.mul_left 2).congr fun k ↦ ?_
    simp only [evenMuntzExponent_apply, Nat.cast_add, Nat.cast_one]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using h2))

/-- The closed linear span of the even powers $\{1, x^2, x^4, \dots\}$ equals
$C([0, 1], \mathbb{R})$. -/
theorem topologicalClosure_span_even_muntzPower_eq_top :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦
      muntzPower (evenMuntzExponent k) (evenMuntzExponent_nonneg k))).topologicalClosure = ⊤ :=
  (topologicalClosure_span_muntzPower_eq_top_iff evenMuntzExponent_zero
    strictMono_evenMuntzExponent).mpr not_summable_one_div_evenMuntzExponent_succ

/-- The real linear span of the even powers $\{1, x^2, x^4, \dots\}$ is uniformly dense in
$C([0, 1], \mathbb{R})$. -/
theorem dense_span_even_muntzPower :
    Dense ((Submodule.span ℝ (Set.range fun k : ℕ ↦
      muntzPower (evenMuntzExponent k) (evenMuntzExponent_nonneg k))) :
        Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  (dense_span_muntzPower_iff evenMuntzExponent_zero
    strictMono_evenMuntzExponent).mpr not_summable_one_div_evenMuntzExponent_succ

/-- Quantitative uniform approximation on $[0, 1]$ by even-degree polynomials: for every
$f \in C([0, 1], \mathbb{R})$ and $\varepsilon > 0$, there exist $n \in \mathbb{N}$ and real
coefficients $c_0, \dots, c_n$ such that $|f(x) - \sum_{k=0}^n c_k x^{2k}| \le \varepsilon$ for all
$x \in [0, 1]$. -/
theorem exists_even_pow_approx (f : C(Set.Icc (0 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ),
      ∀ x : Set.Icc (0 : ℝ) 1,
        |f x - ∑ k : Fin (n + 1), c k * (x : ℝ) ^ (2 * (k : ℕ))| ≤ ε := by
  obtain ⟨g, ⟨hg_dist, hg_mem⟩⟩ := Metric.dense_iff.mp dense_span_even_muntzPower f ε hε
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg_mem
  let n : ℕ := d.support.sup id
  refine ⟨n, fun k ↦ d (k : ℕ), fun x ↦ ?_⟩
  have hsub : d.support ⊆ Finset.range (n + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hg_eval :
      (d.sum fun k a ↦ a • muntzPower (evenMuntzExponent k) (evenMuntzExponent_nonneg k)) x =
        ∑ k : Fin (n + 1), d (k : ℕ) * (x : ℝ) ^ (2 * (k : ℕ)) := by
    rw [Finsupp.sum_of_support_subset d hsub
      (fun k a ↦ a • muntzPower (evenMuntzExponent k) (evenMuntzExponent_nonneg k))
      (fun _ _ ↦ zero_smul _ _),
      ContinuousMap.coe_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousMap.smul_apply, smul_eq_mul, muntzPower_apply, evenMuntzExponent_apply]
    rw [show (2 * ((k : ℕ) : ℝ)) = ((2 * (k : ℕ) : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [← hg_eval]
  have hnorm : |f x - (d.sum fun k a ↦
      a • muntzPower (evenMuntzExponent k) (evenMuntzExponent_nonneg k)) x| ≤
      ‖f - d.sum fun k a ↦
        a • muntzPower (evenMuntzExponent k) (evenMuntzExponent_nonneg k)‖ := by
    simpa [Real.norm_eq_abs] using
      (f - d.sum fun k a ↦
        a • muntzPower (evenMuntzExponent k) (evenMuntzExponent_nonneg k)).norm_coe_le_norm x
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hg_dist
  exact hnorm.trans hg_dist.le

/-! ### Prime-power exponent sequence $0, 2, 3, 5, \dots$ -/

/-- The prime Müntz exponent sequence $a_0 = 0$ and $a_{k+1} = p_k$ (the $k$-th prime, 0-indexed),
corresponding to the family $1, x^2, x^3, x^5, \dots$. -/
noncomputable def primeMuntzExponent : ℕ → ℝ
  | 0 => 0
  | k + 1 => (Nat.nth Nat.Prime k : ℝ)

/-- Definitional equation for `primeMuntzExponent`. -/
theorem primeMuntzExponent_def (k : ℕ) :
    primeMuntzExponent k = match k with | 0 => 0 | k + 1 => (Nat.nth Nat.Prime k : ℝ) := by
  cases k <;> rfl

@[simp]
theorem primeMuntzExponent_zero : primeMuntzExponent 0 = 0 := by rfl

@[simp]
theorem primeMuntzExponent_succ (k : ℕ) :
    primeMuntzExponent (k + 1) = (Nat.nth Nat.Prime k : ℝ) := by rfl

/-- Every prime Müntz exponent is nonnegative. -/
theorem primeMuntzExponent_nonneg (k : ℕ) : 0 ≤ primeMuntzExponent k := by
  cases k <;> simp

/-- The prime Müntz exponent sequence $0, 2, 3, 5, \dots$ is strictly increasing. -/
theorem strictMono_primeMuntzExponent : StrictMono primeMuntzExponent := by
  rintro (_ | i) (_ | j) hij
  · exact (lt_irrefl 0 hij).elim
  · simp only [primeMuntzExponent_zero, primeMuntzExponent_succ, Nat.cast_pos]
    exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j).pos
  · exact (Nat.not_lt_zero _ hij).elim
  · simp only [primeMuntzExponent_succ, Nat.cast_lt]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_lt_succ_iff.mp hij)

/-- The reciprocal series $\sum_{k=0}^\infty p_k^{-1}$ of prime Müntz exponents diverges. -/
theorem not_summable_one_div_primeMuntzExponent_succ :
    ¬ Summable (fun k : ℕ ↦ 1 / primeMuntzExponent (k + 1)) := by
  intro hsum
  choose idx hidx using fun p : Nat.Primes ↦ Nat.subset_range_nth (p := Nat.Prime) p.prop
  have hinj : Function.Injective idx := fun p q hpq ↦
    Subtype.ext ((hidx p).symm.trans ((congrArg (Nat.nth Nat.Prime) hpq).trans (hidx q)))
  refine Nat.Primes.not_summable_one_div ((hsum.comp_injective hinj).congr fun p ↦ ?_)
  simp [Function.comp_apply, hidx p]

/-- The closed linear span of $1$ together with the prime powers $\{x^2, x^3, x^5, \dots\}$ equals
$C([0, 1], \mathbb{R})$. -/
theorem topologicalClosure_span_prime_muntzPower_eq_top :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦
      muntzPower (primeMuntzExponent k) (primeMuntzExponent_nonneg k))).topologicalClosure = ⊤ :=
  (topologicalClosure_span_muntzPower_eq_top_iff primeMuntzExponent_zero
    strictMono_primeMuntzExponent).mpr not_summable_one_div_primeMuntzExponent_succ

/-- The real linear span of $1$ together with the prime powers $\{x^2, x^3, x^5, \dots\}$ is
uniformly dense in $C([0, 1], \mathbb{R})$. -/
theorem dense_span_prime_muntzPower :
    Dense ((Submodule.span ℝ (Set.range fun k : ℕ ↦
      muntzPower (primeMuntzExponent k) (primeMuntzExponent_nonneg k))) :
        Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  (dense_span_muntzPower_iff primeMuntzExponent_zero
    strictMono_primeMuntzExponent).mpr not_summable_one_div_primeMuntzExponent_succ

/-! ### Square-exponent sharpness witness $a_0 = 0, a_{k+1} = (k + 1)^2$ -/

/-- The square Müntz exponent sequence $a_0 = 0$ and $a_{k+1} = (k + 1)^2$, whose reciprocal series
converges. -/
noncomputable def sqMuntzExponent : ℕ → ℝ
  | 0 => 0
  | k + 1 => ((k : ℝ) + 1) ^ 2

/-- Definitional equation for `sqMuntzExponent`. -/
theorem sqMuntzExponent_def (k : ℕ) :
    sqMuntzExponent k = match k with | 0 => 0 | k + 1 => ((k : ℝ) + 1) ^ 2 := by
  cases k <;> rfl

@[simp]
theorem sqMuntzExponent_zero : sqMuntzExponent 0 = 0 := by rfl

@[simp]
theorem sqMuntzExponent_succ (k : ℕ) :
    sqMuntzExponent (k + 1) = ((k : ℝ) + 1) ^ 2 := by rfl

/-- Every square Müntz exponent is nonnegative. -/
theorem sqMuntzExponent_nonneg (k : ℕ) : 0 ≤ sqMuntzExponent k := by
  cases k
  · simp
  · simp only [sqMuntzExponent_succ]
    positivity

/-- The square Müntz exponent sequence $0, 1, 4, 9, \dots$ is strictly increasing. -/
theorem strictMono_sqMuntzExponent : StrictMono sqMuntzExponent := by
  rintro (_ | i) (_ | j) hij
  · exact (lt_irrefl 0 hij).elim
  · simp only [sqMuntzExponent_zero, sqMuntzExponent_succ]
    positivity
  · exact (Nat.not_lt_zero _ hij).elim
  · simp only [sqMuntzExponent_succ]
    have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr (Nat.succ_lt_succ_iff.mp hij)
    nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-- The reciprocal series $\sum_{k=0}^\infty (k + 1)^{-2}$ of positive square Müntz exponents is
summable. -/
theorem summable_one_div_sqMuntzExponent_succ :
    Summable (fun k : ℕ ↦ 1 / sqMuntzExponent (k + 1)) := by
  simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

/-- The closed linear span of $\{1, x, x^4, x^9, \dots\}$ is a proper subspace of
$C([0, 1], \mathbb{R})$. -/
theorem topologicalClosure_span_sqMuntzExponent_ne_top :
    (Submodule.span ℝ (Set.range fun k : ℕ ↦
      muntzPower (sqMuntzExponent k) (sqMuntzExponent_nonneg k))).topologicalClosure ≠ ⊤ :=
  fun htop ↦ (topologicalClosure_span_muntzPower_eq_top_iff sqMuntzExponent_zero
    strictMono_sqMuntzExponent).mp htop summable_one_div_sqMuntzExponent_succ

/-- The real linear span of $\{1, x, x^4, x^9, \dots\}$ is not dense in $C([0, 1], \mathbb{R})$,
witnessing the necessity of the divergent-reciprocal condition in Müntz's theorem. -/
theorem not_dense_span_sq_muntzPower :
    ¬ Dense ((Submodule.span ℝ (Set.range fun k : ℕ ↦
      muntzPower (sqMuntzExponent k) (sqMuntzExponent_nonneg k))) :
        Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  fun hdense ↦ (dense_span_muntzPower_iff sqMuntzExponent_zero
    strictMono_sqMuntzExponent).mp hdense summable_one_div_sqMuntzExponent_succ

end Papers.arxiv_2208_04176

end
