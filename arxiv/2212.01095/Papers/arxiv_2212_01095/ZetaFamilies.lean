module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Elementary Continued
   Fractions for Linear Combinations of Zeta and L Values", arXiv:2212.01095,
   https://arxiv.org/abs/2212.01095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01095.Basic
public import Papers.arxiv_2212_01095.PolynomialMultipliers
public import Papers.arxiv_2212_01095.MultiplierSeries

import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Polynomial-Multiplier Classifications and Positive Zeta Families (Section 3)

Explicit positive-sign and alternating-sign polynomial multipliers (Propositions 3.1 and 3.2),
reusable partial-fraction telescoping and shift-scale continued-fraction bridges, all five positive
infinite continued-fraction families for $\mathbb{Q}$-linear combinations of $\zeta$ values
(Corollary 3.3, Families 1–5), and concrete counterexample witnesses plus sharp repairs for the two
printed statement discrepancies in Families 4 and 5, for Henri Cohen, *Elementary Continued
Fractions for Linear Combinations of Zeta and $L$ Values* (`arXiv:2212.01095v1`), formalized under
standard Lean axioms.

## Main declarations

- `ConvergesTo.polyCF_neg`: negating `(a₀, b₀)` in `polyCF` negates its limit.
- `isPolyMultiplier_even_two_X_sub_one`, `isPolyMultiplier_mod_three_two`,
  `isPolyMultiplier_mod_four_three`, `isPolyMultiplier_mod_six_five`,
  `isPolyMultiplier_five_deg_four`: all five cases of Proposition 3.1 (`ε = 1`).
- `isPolyMultiplier_odd_two_X_sub_one`, `isPolyMultiplier_mod_four_one`,
  `isPolyMultiplier_mod_six_two`: all three cases of Proposition 3.2 (`ε = -1`).
- `geom_sum_one_sub`, `tendsto_finset_sum`, `map_multiplierQuot_eq_div`,
  `pos_series_eq_of_telescoping`, `alt_series_eq_of_telescoping`,
  `convergesTo_pos_shift_scale`, `convergesTo_alt_shift_scale`: reusable partial-fraction
  telescoping and shift-scale bridges for positive and alternating multiplier families.
- `zetaQuotR1`..`zetaQuotR5`, `zetaQuotR1_eq_map`..`zetaQuotR5_eq_map`,
  `convergesTo_corollary_family1`..`convergesTo_corollary_family3`,
  `convergesTo_corollary_family4_repaired`, `convergesTo_corollary_family5_repaired`,
  `hasBidegreeAtMost_corollary_family1`..`hasBidegreeAtMost_corollary_family4`,
  `hasBidegreeAtMost_corollary_family5_repaired`: all five positive infinite continued-fraction
  families of Corollary 3.3 with bidegree bounds.
- `convergesTo_corollary_family4_printed_even`, `corollary_family4_printed_ne_at_one`: even-$k$
  agreement and odd-$k$ counterexample ($k = 1$) for the printed head term $a_0 = 4^k$ in Family 4.
- `corollary_family5_printed_not_dvd_zero`, `corollary_family5_printed_seqCF_ne_zero`: polynomial
  non-divisibility witness and pointwise rational `seqCF` limit-inequality witness ($k = 0$) for
  the printed numerator factor $x^3 - 3x + 3$ in Family 5.

## Source correspondence

- `main.tex` lines 286–301 (Section 3, Proposition 3.1): `isPolyMultiplier_even_two_X_sub_one`,
  `isPolyMultiplier_mod_three_two`, `isPolyMultiplier_mod_four_three`,
  `isPolyMultiplier_mod_six_five`, `isPolyMultiplier_five_deg_four`.
- `main.tex` lines 305–312 (Section 3, Proposition 3.2): `isPolyMultiplier_odd_two_X_sub_one`,
  `isPolyMultiplier_mod_four_one`, `isPolyMultiplier_mod_six_two`.
- `main.tex` lines 332–345 (Section 3, Corollary 3.3, Families 1–5): `zetaQuotR1`..`zetaQuotR5`,
  `convergesTo_corollary_family1`, `convergesTo_corollary_family2`,
  `convergesTo_corollary_family3`, `convergesTo_corollary_family4_repaired`,
  `convergesTo_corollary_family5_repaired`,
  `hasBidegreeAtMost_corollary_family1`..`hasBidegreeAtMost_corollary_family4`,
  `hasBidegreeAtMost_corollary_family5_repaired`.

## Formalization Notes

- On `main.tex` line 342 (`arXiv:2212.01095v1`), Family 4 of Corollary 3.3 prints $a_0 = 4^k$ in
  place of $a_0 = (-4)^k$. This holds for even $k$ (`convergesTo_corollary_family4_printed_even`)
  and is off by $2 \cdot 4^k$ for odd $k$ (`corollary_family4_printed_ne_at_one` at $k = 1$, where
  the printed continued fraction converges to $8 + \zeta(7) - 4\zeta(3) \neq \zeta(7) - 4\zeta(3)$,
  whereas line 361 uses the negated repaired value $a_0 = 4$ for $4\zeta(3) - \zeta(7)$).
- On `main.tex` line 345 (`arXiv:2212.01095v1`), Family 5 of Corollary 3.3 prints
  $(x - 1)^{6k + 5}(x^3 - 3x + 3)$ in the numerator of $R_5(x)$ in place of
  $(x - 1)^{6k + 5}(x^2 - 3x + 3) = (x - 1)^{6k + 5} P(x - 1)$ for $P(x) = x^2 - x + 1$. With
  $x^3 - 3x + 3$, $x^2 - x + 1$ does not divide the numerator
  (`corollary_family5_printed_not_dvd_zero` at $k = 0$, remainder $x - 1$), and even evaluating
  the rational quotient pointwise on $n \ge 1$ does not converge to $\zeta(5) - \zeta(3)$
  (`corollary_family5_printed_seqCF_ne_zero`). Replacing $x^3 - 3x + 3$ by $x^2 - 3x + 3$ yields a
  polynomial quotient for all $k$ (`convergesTo_corollary_family5_repaired`), matching the $k = 0$
  specialization on line 362.
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2212_01095

/-! ### 1. Negation of `polyCF` and Periodic Divisibility Criterion -/

section PolyCFScaling

private lemma polyCF_mul_aux' {K : Type*} [Field K] (c a₀ : K) (A : Polynomial K) (b₀ : K)
    (B : Polynomial K) (n : ℕ) :
    (polyCF (c * a₀) A (c * b₀) B).dens n = (polyCF a₀ A b₀ B).dens n ∧
      (polyCF (c * a₀) A (c * b₀) B).nums n = c * (polyCF a₀ A b₀ B).nums n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [polyCF_def, polyCF_def, seqCF_def, seqCF_def, cohenCF_dens_zero, cohenCF_dens_zero,
        cohenCF_nums_zero, cohenCF_nums_zero]
      exact ⟨rfl, by simp⟩
    · refine ⟨by simp, ?_⟩
      rw [polyCF_nums_one, polyCF_nums_one]; ring
    · obtain ⟨hd1, hn1⟩ := ih (m + 1) (by omega)
      obtain ⟨hd0, hn0⟩ := ih m (by omega)
      refine ⟨?_, ?_⟩
      · rw [polyCF_dens_add_two, polyCF_dens_add_two, hd1, hd0]
      · rw [polyCF_nums_add_two, polyCF_nums_add_two, hn1, hn0]; ring

/-- Scaling the initial entries `(a₀, b₀)` of `polyCF` by `c` leaves all denominators unchanged. -/
theorem polyCF_mul_dens {K : Type*} [Field K] (c a₀ : K) (A : Polynomial K) (b₀ : K)
    (B : Polynomial K) (n : ℕ) :
    (polyCF (c * a₀) A (c * b₀) B).dens n = (polyCF a₀ A b₀ B).dens n :=
  (polyCF_mul_aux' c a₀ A b₀ B n).1

private lemma polyCF_mul_nums' {K : Type*} [Field K] (c a₀ : K) (A : Polynomial K) (b₀ : K)
    (B : Polynomial K) (n : ℕ) :
    (polyCF (c * a₀) A (c * b₀) B).nums n = c * (polyCF a₀ A b₀ B).nums n :=
  (polyCF_mul_aux' c a₀ A b₀ B n).2

private lemma polyCF_mul_convs' {K : Type*} [Field K] (c a₀ : K) (A : Polynomial K) (b₀ : K)
    (B : Polynomial K) (n : ℕ) :
    (polyCF (c * a₀) A (c * b₀) B).convs n = c * (polyCF a₀ A b₀ B).convs n := by
  rw [GenContFract.conv_eq_num_div_den, polyCF_mul_nums', polyCF_mul_dens, mul_div_assoc,
    ← GenContFract.conv_eq_num_div_den]

/-- Scaling the initial entries `(a₀, b₀)` in `polyCF` by `c` scales its limit by `c`. -/
theorem ConvergesTo.polyCF_mul_scale {K : Type*} [Field K] [TopologicalSpace K] [ContinuousMul K]
    (c : K) {a₀ : K} {A : Polynomial K} {b₀ : K} {B : Polynomial K} {S : K}
    (hg : ConvergesTo (polyCF a₀ A b₀ B) S) :
    ConvergesTo (polyCF (c * a₀) A (c * b₀) B) (c * S) := by
  rw [convergesTo_iff] at hg ⊢
  exact (hg.const_mul c).congr fun n ↦ (polyCF_mul_convs' c a₀ A b₀ B n).symm

/-- Negating the initial entries `(a₀, b₀)` in `polyCF` negates its limit. -/
theorem ConvergesTo.polyCF_neg {K : Type*} [Field K] [TopologicalSpace K] [ContinuousMul K]
    {a₀ : K} {A : Polynomial K} {b₀ : K} {B : Polynomial K} {S : K}
    (hg : ConvergesTo (polyCF a₀ A b₀ B) S) :
    ConvergesTo (polyCF (-a₀) A (-b₀) B) (-S) := by
  simpa using hg.polyCF_mul_scale (-1)

end PolyCFScaling

private lemma sub_dvd_pow_sub_pow {R : Type*} [CommRing R] (a b : R) (q : ℕ) :
    a - b ∣ a ^ q - b ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨a * u + b ^ q, ?_⟩
    calc a ^ (q + 1) - b ^ (q + 1)
        = a * (a ^ q - b ^ q) + (a - b) * b ^ q := by ring
      _ = (a - b) * (a * u + b ^ q) := by rw [hu]; ring

private lemma isPolyMultiplier_of_period {m r k : ℕ} (hmod : k % m = r) {ε : ℚ}
    {P : Polynomial ℚ} (hP : P ≠ 0) (hper : P ∣ X ^ m - (X - 1) ^ m)
    (hbase : P ∣ X ^ r * P.comp (X + 1) + C ε * (X - 1) ^ r * P.comp (X - 1)) :
    IsPolyMultiplier k ε P := by
  refine isPolyMultiplier_iff.mpr ⟨hP, ?_⟩
  have hk_eq : k = m * (k / m) + r := by rw [← hmod]; exact (Nat.div_add_mod k m).symm
  rw [hk_eq, pow_add, pow_mul, pow_add, pow_mul]
  have hdvd_pow : P ∣ (X ^ m) ^ (k / m) - ((X - 1) ^ m) ^ (k / m) :=
    hper.trans (sub_dvd_pow_sub_pow (X ^ m) ((X - 1) ^ m) (k / m))
  have hsplit : (X ^ m) ^ (k / m) * X ^ r * P.comp (X + 1) +
        C ε * (((X - 1) ^ m) ^ (k / m) * (X - 1) ^ r) * P.comp (X - 1) =
      ((X ^ m) ^ (k / m) - ((X - 1) ^ m) ^ (k / m)) * (X ^ r * P.comp (X + 1)) +
        ((X - 1) ^ m) ^ (k / m) *
          (X ^ r * P.comp (X + 1) + C ε * (X - 1) ^ r * P.comp (X - 1)) := by
    ring
  rw [hsplit]
  exact dvd_add (hdvd_pow.mul_right _) (hbase.mul_left _)

/-! ### 2. Positive and Alternating Polynomial-Multiplier Classifications -/

/-- For even $k$, $P(X) = 2X - 1$ satisfies `IsPolyMultiplier k 1 P`. -/
theorem isPolyMultiplier_even_two_X_sub_one {k : ℕ} (hk : k % 2 = 0) :
    IsPolyMultiplier k 1 (2 * X - 1) := by
  refine isPolyMultiplier_of_period hk ?_ ⟨1, by ring⟩ ⟨2, ?_⟩
  · intro h0; have := congrArg (eval 0) h0; norm_num at this
  · simp only [pow_zero, one_mul, map_one, sub_comp, mul_comp, ofNat_comp, X_comp, one_comp]; ring

/-- For $k \equiv 2 \pmod 3$, $P(X) = 3X^2 - 3X + 1$ satisfies `IsPolyMultiplier k 1 P`. -/
theorem isPolyMultiplier_mod_three_two {k : ℕ} (hk : k % 3 = 2) :
    IsPolyMultiplier k 1 (3 * X ^ 2 - 3 * X + 1) := by
  refine isPolyMultiplier_of_period hk ?_ ⟨1, by ring⟩ ⟨2 * X ^ 2 - 2 * X + 7, ?_⟩
  · intro h0; have := congrArg (eval 0) h0; norm_num at this
  · simp only [map_one, one_mul, add_comp, sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp,
      one_comp]; ring

/-- For $k \equiv 3 \pmod 4$, $P(X) = 2X^2 - 2X + 1$ satisfies `IsPolyMultiplier k 1 P`. -/
theorem isPolyMultiplier_mod_four_three {k : ℕ} (hk : k % 4 = 3) :
    IsPolyMultiplier k 1 (2 * X ^ 2 - 2 * X + 1) := by
  refine isPolyMultiplier_of_period hk ?_ ⟨2 * X - 1, by ring⟩
    ⟨2 * X ^ 3 - 3 * X ^ 2 + 11 * X - 5, ?_⟩
  · intro h0; have := congrArg (eval 0) h0; norm_num at this
  · simp only [map_one, one_mul, add_comp, sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp,
      one_comp]; ring

/-- For $k \equiv 5 \pmod 6$, $P(X) = X^2 - X + 1$ satisfies `IsPolyMultiplier k 1 P`. -/
theorem isPolyMultiplier_mod_six_five {k : ℕ} (hk : k % 6 = 5) :
    IsPolyMultiplier k 1 (X ^ 2 - X + 1) := by
  refine isPolyMultiplier_of_period hk ?_ ⟨(2 * X - 1) * (3 * X ^ 2 - 3 * X + 1), by ring⟩
    ⟨2 * X ^ 5 - 5 * X ^ 4 + 22 * X ^ 3 - 28 * X ^ 2 + 15 * X - 3, ?_⟩
  · intro h0; have := congrArg (eval 0) h0; norm_num at this
  · simp only [map_one, one_mul, add_comp, sub_comp, pow_comp, X_comp, one_comp]; ring

/-- At $k = 5$, $P(X) = 5X^4 - 10X^3 + 19X^2 - 14X + 4$ satisfies `IsPolyMultiplier 5 1 P`. -/
theorem isPolyMultiplier_five_deg_four :
    IsPolyMultiplier 5 1 (5 * X ^ 4 - 10 * X ^ 3 + 19 * X ^ 2 - 14 * X + 4) := by
  refine isPolyMultiplier_iff.mpr
    ⟨?_, 2 * X ^ 5 - 5 * X ^ 4 + 42 * X ^ 3 - 58 * X ^ 2 + 45 * X - 13, ?_⟩
  · intro h0; have := congrArg (eval 0) h0; norm_num at this
  · simp only [map_one, one_mul, add_comp, sub_comp, mul_comp, pow_comp, ofNat_comp, X_comp]; ring

/-- For odd $k$, $P(X) = 2X - 1$ satisfies `IsPolyMultiplier k (-1) P`. -/
theorem isPolyMultiplier_odd_two_X_sub_one {k : ℕ} (hk : k % 2 = 1) :
    IsPolyMultiplier k (-1) (2 * X - 1) := by
  refine isPolyMultiplier_of_period hk ?_ ⟨1, by ring⟩ ⟨3, ?_⟩
  · intro h0; have := congrArg (eval 0) h0; norm_num at this
  · simp only [pow_one, map_neg, map_one, sub_comp, mul_comp, ofNat_comp, X_comp, one_comp]; ring

/-- For $k \equiv 1 \pmod 4$, $P(X) = 2X^2 - 2X + 1$ satisfies `IsPolyMultiplier k (-1) P`. -/
theorem isPolyMultiplier_mod_four_one {k : ℕ} (hk : k % 4 = 1) :
    IsPolyMultiplier k (-1) (2 * X ^ 2 - 2 * X + 1) := by
  refine isPolyMultiplier_of_period hk ?_ ⟨2 * X - 1, by ring⟩ ⟨5, ?_⟩
  · intro h0; have := congrArg (eval 0) h0; norm_num at this
  · simp only [pow_one, map_neg, map_one, add_comp, sub_comp, mul_comp, pow_comp, ofNat_comp,
      X_comp, one_comp]; ring

/-- For $k \equiv 2 \pmod 6$, $P(X) = X^2 - X + 1$ satisfies `IsPolyMultiplier k (-1) P`. -/
theorem isPolyMultiplier_mod_six_two {k : ℕ} (hk : k % 6 = 2) :
    IsPolyMultiplier k (-1) (X ^ 2 - X + 1) := by
  refine isPolyMultiplier_of_period hk ?_ ⟨(2 * X - 1) * (3 * X ^ 2 - 3 * X + 1), by ring⟩
    ⟨6 * X - 3, ?_⟩
  · intro h0; have := congrArg (eval 0) h0; norm_num at this
  · simp only [map_neg, map_one, add_comp, sub_comp, pow_comp, X_comp, one_comp]; ring

/-! ### 3. Partial-Fraction and Shift-Scale Bridges for Multiplier Families -/

/-- Finite geometric-sum identity $(1 - A) \sum_{j = 0}^{n - 1} A^j = 1 - A^n$ in a commutative
ring. -/
theorem geom_sum_one_sub {R : Type*} [CommRing R] (A : R) (n : ℕ) :
    (1 - A) * (∑ j ∈ Finset.range n, A ^ j) = 1 - A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- Pointwise finite sums of real sequences converge to the finite sum of their limits. -/
theorem tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eval_rat_cast (F : Polynomial ℚ) (q : ℚ) :
    ((F.eval q : ℚ) : ℝ) = (F.map (algebraMap ℚ ℝ)).eval (q : ℝ) := by
  change algebraMap ℚ ℝ (F.eval q) = (F.map (algebraMap ℚ ℝ)).eval (algebraMap ℚ ℝ q)
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

private lemma eval_nat_cast (F : Polynomial ℚ) (n : ℕ) :
    ((F.eval (n : ℚ) : ℚ) : ℝ) = (F.map (algebraMap ℚ ℝ)).eval (n : ℝ) := by
  have h := eval_rat_cast F (n : ℚ)
  rwa [Rat.cast_natCast] at h

private lemma eval_one_cast (F : Polynomial ℚ) :
    ((F.eval 1 : ℚ) : ℝ) = (F.map (algebraMap ℚ ℝ)).eval 1 := by
  have h := eval_rat_cast F 1
  rwa [Rat.cast_one] at h

private lemma multiplier_dens_eq {m : ℕ} (hm : 1 ≤ m) {ε : ℚ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier m ε P) (hP_int : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) ≠ 0)
    (b₀ : ℝ) (N : ℕ) :
    (polyCF 0 ((multiplierQuot m ε P).map (algebraMap ℚ ℝ)) b₀
        (C (-(ε : ℝ)) * (X : Polynomial ℝ) ^ (2 * m))).dens N =
      (∏ i ∈ Finset.Icc 1 N, (i : ℝ) ^ m) *
        ((P.map (algebraMap ℚ ℝ)).eval ((N + 1 : ℕ) : ℝ) /
          (P.map (algebraMap ℚ ℝ)).eval 1) := by
  let PR := P.map (algebraMap ℚ ℝ)
  let RR := (multiplierQuot m ε P).map (algebraMap ℚ ℝ)
  have hP_neR : ∀ n : ℕ, 1 ≤ n → PR.eval (n : ℝ) ≠ 0 := fun n hn ↦ by
    dsimp only [PR]
    rw [← eval_nat_cast P n]
    exact_mod_cast hP_int n hn
  have hP1 : PR.eval 1 ≠ 0 := by simpa using hP_neR 1 le_rfl
  have hR_eval : ∀ n : ℕ, 1 ≤ n →
      PR.eval (n : ℝ) * RR.eval (n : ℝ) =
        (n : ℝ) ^ m * PR.eval ((n + 1 : ℕ) : ℝ) +
          (ε : ℝ) * ((n - 1 : ℕ) : ℝ) ^ m * PR.eval ((n - 1 : ℕ) : ℝ) := fun n hn ↦ by
    have hqR := congrArg (fun x : ℚ ↦ (x : ℝ)) (h.eval_mul_multiplierQuot (n : ℚ))
    rw [show ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) by rw [Nat.cast_sub hn, Nat.cast_one],
      show ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) by push_cast; ring] at hqR
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_natCast] at hqR
    rw [eval_nat_cast P n, eval_nat_cast (multiplierQuot m ε P) n,
      eval_nat_cast P (n + 1), eval_nat_cast P (n - 1)] at hqR
    dsimp only [PR, RR]
    linarith
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | q
    · rw [polyCF_def, seqCF_def, cohenCF_dens_zero]
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.prod_empty, one_mul,
        zero_add, Nat.cast_one]
      exact (div_self hP1).symm
    · rw [polyCF_dens_one]
      have h1' := hR_eval 1 le_rfl
      simp only [Nat.cast_one, one_pow, one_mul, Nat.sub_self, Nat.cast_zero,
        zero_pow (Nat.ne_of_gt hm), mul_zero] at h1'
      simp only [zero_add, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one, one_pow, one_mul]
      dsimp only [PR, RR] at h1' ⊢
      rw [eq_div_iff hP1]
      linarith
    · rw [polyCF_dens_add_two, ih (q + 1) (by omega), ih q (by omega)]
      have hPm2 : PR.eval ((q + 2 : ℕ) : ℝ) ≠ 0 := hP_neR (q + 2) (by omega)
      have hR_m2 : RR.eval ((q + 2 : ℕ) : ℝ) =
          (((q + 2 : ℕ) : ℝ) ^ m * PR.eval ((q + 3 : ℕ) : ℝ) +
            (ε : ℝ) * ((q + 1 : ℕ) : ℝ) ^ m * PR.eval ((q + 1 : ℕ) : ℝ)) /
            PR.eval ((q + 2 : ℕ) : ℝ) := by
        have h2 := hR_eval (q + 2) (by omega)
        rw [eq_div_iff hPm2, mul_comm]
        exact h2
      dsimp only [PR, RR] at hR_m2 hPm2 hP1 ⊢
      rw [hR_m2, Finset.prod_Icc_succ_top (by omega : 1 ≤ q + 2),
        Finset.prod_Icc_succ_top (by omega : 1 ≤ q + 1)]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      rw [show ((q + 1 : ℕ) : ℝ) ^ (2 * m) = ((q + 1 : ℕ) : ℝ) ^ m * ((q + 1 : ℕ) : ℝ) ^ m by
        rw [two_mul, pow_add]]
      set P1 := (P.map (algebraMap ℚ ℝ)).eval 1
      set Pq2 := (P.map (algebraMap ℚ ℝ)).eval ((q + 2 : ℕ) : ℝ)
      field_simp [hP1, hPm2]
      ring

private lemma multiplier_dens_ne_zero {m : ℕ} (hm : 1 ≤ m) {ε : ℚ} (hε : ε = 1 ∨ ε = -1)
    {P : Polynomial ℚ} (h : IsPolyMultiplier m ε P) (b₀ : ℝ) (N : ℕ) :
    (polyCF 0 ((multiplierQuot m ε P).map (algebraMap ℚ ℝ)) b₀
        (C (-(ε : ℝ)) * (X : Polynomial ℝ) ^ (2 * m))).dens N ≠ 0 := by
  have hP_int : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) ≠ 0 := fun n _ ↦ by
    simpa using h.eval_int_ne_zero hm hε (n : ℤ)
  rw [multiplier_dens_eq hm h hP_int b₀ N]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero m ?_) (div_ne_zero ?_ ?_)
  · have := (Finset.mem_Icc.mp hi).1; positivity
  · rw [← eval_nat_cast P (N + 1)]
    exact_mod_cast hP_int (N + 1) (by omega)
  · rw [← eval_one_cast P]
    exact_mod_cast hP_int 1 le_rfl

/-- Real-mapped representation of `multiplierQuot m ε P` as a polynomial quotient in
$\mathbb{R}[X]$. -/
theorem map_multiplierQuot_eq_div {m : ℕ} {ε : ℚ} {P : Polynomial ℚ}
    (h : IsPolyMultiplier m ε P) :
    (multiplierQuot m ε P).map (algebraMap ℚ ℝ) =
      ((X : Polynomial ℝ) ^ m * (P.map (algebraMap ℚ ℝ)).comp (X + 1) +
        C (ε : ℝ) * (X - 1) ^ m * (P.map (algebraMap ℚ ℝ)).comp (X - 1)) /
        (P.map (algebraMap ℚ ℝ)) := by
  have hP0 : P.map (algebraMap ℚ ℝ) ≠ 0 := Polynomial.map_ne_zero h.ne_zero
  have hm := congrArg (Polynomial.map (algebraMap ℚ ℝ)) h.mul_multiplierQuot
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_C] at hm
  have hC : C (algebraMap ℚ ℝ ε) = C (ε : ℝ) := rfl
  rw [hC] at hm
  have hdvd : P.map (algebraMap ℚ ℝ) ∣
      (X : Polynomial ℝ) ^ m * (P.map (algebraMap ℚ ℝ)).comp (X + 1) +
        C (ε : ℝ) * (X - 1) ^ m * (P.map (algebraMap ℚ ℝ)).comp (X - 1) :=
    ⟨(multiplierQuot m ε P).map (algebraMap ℚ ℝ), hm.symm⟩
  exact mul_left_cancel₀ hP0 (hm.trans (EuclideanDomain.mul_div_cancel' hP0 hdvd).symm)

/-- Evaluation of `multiplierSeriesPos m P` from a pointwise partial-fraction decomposition with
telescoping rational remainder `U(n) / P(n + 1) - U(n - 1) / P(n)`. -/
theorem pos_series_eq_of_telescoping {m : ℕ} {P : Polynomial ℚ}
    (hm2 : 2 ≤ m + 2 * P.natDegree) (h : IsPolyMultiplier m 1 P)
    (g : ℕ → ℝ) (U : Polynomial ℝ) (L : ℝ)
    (hU : U = 0 ∨ U.natDegree < (P.map (algebraMap ℚ ℝ)).natDegree)
    (hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop (nhds L))
    (hid : ∀ n : ℕ, 1 ≤ n →
      1 / ((n : ℝ) ^ m * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) =
        g n + (U.eval (n : ℝ) / (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
          U.eval ((n - 1 : ℕ) : ℝ) / (P.map (algebraMap ℚ ℝ)).eval (n : ℝ))) :
    multiplierSeriesPos m P = L - U.eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1 := by
  let PR := P.map (algebraMap ℚ ℝ)
  have hLHS : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ m *
        PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (multiplierSeriesPos m P)) := by
    have hcongr : ∀ N : ℕ,
        (∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ m * PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))) =
        ∑ q ∈ Finset.range N, 1 / (((q + 1 : ℕ) : ℝ) ^ m *
          PR.eval ((q + 1 : ℕ) : ℝ) * PR.eval ((q + 2 : ℕ) : ℝ)) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Finset.sum_range_succ]
    simp_rw [hcongr]
    rw [multiplierSeriesPos_def]
    exact (summable_multiplierSeries_pos hm2 h.ne_zero).hasSum.tendsto_sum_nat
  have hU_lim : Filter.Tendsto (fun N : ℕ ↦ U.eval (N : ℝ) / PR.eval ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_poly_div_poly_zero (Polynomial.map_ne_zero h.ne_zero) hU
  have htele : ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, (U.eval (n : ℝ) / PR.eval ((n + 1 : ℕ) : ℝ) -
        U.eval ((n - 1 : ℕ) : ℝ) / PR.eval (n : ℝ))) =
      U.eval (N : ℝ) / PR.eval ((N + 1 : ℕ) : ℝ) - U.eval 0 / PR.eval 1 := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_lt_of_le hN with h1 | hlt
      · obtain rfl : N = 0 := by omega
        rw [show (0 + 1 : ℕ) = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]; simp
      · rw [Finset.sum_Icc_succ_top hN, ih (by omega), Nat.add_sub_cancel]; ring
  have hRHS0 : Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, g n) +
        (U.eval (N : ℝ) / PR.eval ((N + 1 : ℕ) : ℝ) - U.eval 0 / PR.eval 1))
      Filter.atTop (nhds (L - U.eval 0 / PR.eval 1)) := by
    simpa [zero_sub, ← sub_eq_add_neg] using hg.add (hU_lim.sub tendsto_const_nhds)
  have hRHS' : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / ((n : ℝ) ^ m *
        PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (L - U.eval 0 / PR.eval 1)) := by
    refine hRHS0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [← htele N hN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n hn ↦ (hid n (Finset.mem_Icc.mp hn).1).symm
  exact tendsto_nhds_unique hLHS hRHS'

/-- Evaluation of `multiplierSeriesAlt m P` from a pointwise partial-fraction decomposition with
alternating telescoping remainder `(-1)^{n - 1} U(n) / P(n + 1) - (-1)^n U(n - 1) / P(n)`. -/
theorem alt_series_eq_of_telescoping {m : ℕ} {P : Polynomial ℚ}
    (hm2 : 2 ≤ m + 2 * P.natDegree) (h : IsPolyMultiplier m (-1) P)
    (g : ℕ → ℝ) (U : Polynomial ℝ) (L : ℝ)
    (hU : U = 0 ∨ U.natDegree < (P.map (algebraMap ℚ ℝ)).natDegree)
    (hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop (nhds L))
    (hid : ∀ n : ℕ, 1 ≤ n →
      (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ m * (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) *
          (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ)) =
        g n + ((-1 : ℝ) ^ (n - 1) * U.eval (n : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) -
          (-1 : ℝ) ^ n * U.eval ((n - 1 : ℕ) : ℝ) /
            (P.map (algebraMap ℚ ℝ)).eval (n : ℝ))) :
    multiplierSeriesAlt m P = L + U.eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1 := by
  let PR := P.map (algebraMap ℚ ℝ)
  have hsum : Summable (fun q : ℕ ↦ (-1 : ℝ) ^ q / (((q + 1 : ℕ) : ℝ) ^ m *
      PR.eval ((q + 1 : ℕ) : ℝ) * PR.eval ((q + 2 : ℕ) : ℝ))) := by
    refine Summable.of_norm ?_
    refine (summable_multiplierSeries_pos hm2 h.ne_zero).abs.congr fun q ↦ ?_
    simp only [PR, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
  have hLHS : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ m *
        PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (multiplierSeriesAlt m P)) := by
    have hcongr : ∀ N : ℕ,
        (∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ m *
          PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ))) =
        ∑ q ∈ Finset.range N, (-1 : ℝ) ^ q / (((q + 1 : ℕ) : ℝ) ^ m *
          PR.eval ((q + 1 : ℕ) : ℝ) * PR.eval ((q + 2 : ℕ) : ℝ)) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Finset.sum_range_succ,
          Nat.add_sub_cancel]
    simp_rw [hcongr]
    rw [multiplierSeriesAlt_def]
    exact hsum.hasSum.tendsto_sum_nat
  have hU_lim : Filter.Tendsto
      (fun N : ℕ ↦ (-1 : ℝ) ^ (N - 1) * U.eval (N : ℝ) / PR.eval ((N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have h0 := (tendsto_poly_div_poly_zero (Polynomial.map_ne_zero h.ne_zero) hU).norm
    rw [norm_zero] at h0
    refine squeeze_zero_norm (fun N ↦ ?_) h0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  have htele : ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ (n - 1) * U.eval (n : ℝ) / PR.eval ((n + 1 : ℕ) : ℝ) -
          (-1 : ℝ) ^ n * U.eval ((n - 1 : ℕ) : ℝ) / PR.eval (n : ℝ))) =
      (-1 : ℝ) ^ (N - 1) * U.eval (N : ℝ) / PR.eval ((N + 1 : ℕ) : ℝ) +
        U.eval 0 / PR.eval 1 := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_lt_of_le hN with h1 | hlt
      · obtain rfl : N = 0 := by omega
        rw [show (0 + 1 : ℕ) = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]; simp; ring
      · rw [Finset.sum_Icc_succ_top hN, ih (by omega), Nat.add_sub_cancel]
        have hpow : (-1 : ℝ) ^ (N + 1) = (-1 : ℝ) ^ (N - 1) := by
          rw [show N + 1 = (N - 1) + 2 by omega, pow_add]; norm_num
        rw [hpow]; ring
  have hRHS0 : Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, g n) +
        ((-1 : ℝ) ^ (N - 1) * U.eval (N : ℝ) / PR.eval ((N + 1 : ℕ) : ℝ) +
          U.eval 0 / PR.eval 1))
      Filter.atTop (nhds (L + U.eval 0 / PR.eval 1)) := by
    simpa [zero_add] using hg.add (hU_lim.add tendsto_const_nhds)
  have hRHS' : Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ m *
        PR.eval (n : ℝ) * PR.eval ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (L + U.eval 0 / PR.eval 1)) := by
    refine hRHS0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [← htele N hN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n hn ↦ (hid n (Finset.mem_Icc.mp hn).1).symm
  exact tendsto_nhds_unique hLHS hRHS'

/-- Shift-and-scale convergence bridge for positive-sign polynomial multipliers (`ε = 1`) with
$P(1) = 1$: `polyCF a₀ R(n) c (-n^{2m})` converges to `a₀ + c * multiplierSeriesPos m P`. -/
theorem convergesTo_pos_shift_scale {m : ℕ} (hm : 1 ≤ m) {P : Polynomial ℚ}
    (hm2 : 2 ≤ m + 2 * P.natDegree) (h : IsPolyMultiplier m 1 P)
    (a₀ c : ℝ) {S : ℝ} (hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 1)
    (hL : a₀ + c * multiplierSeriesPos m P = S) :
    ConvergesTo (polyCF a₀ ((multiplierQuot m 1 P).map (algebraMap ℚ ℝ)) c
      (-(X : Polynomial ℝ) ^ (2 * m))) S := by
  have hbase : ConvergesTo (polyCF (0 : ℝ) ((multiplierQuot m 1 P).map (algebraMap ℚ ℝ))
      1 (-(X : Polynomial ℝ) ^ (2 * m))) (multiplierSeriesPos m P) := by
    have h0 := convergesTo_multiplierCF_pos hm hm2 h
    rwa [multiplierCFPos_def, hP1, one_pow, div_one] at h0
  have hmul : ConvergesTo (polyCF (0 : ℝ) ((multiplierQuot m 1 P).map (algebraMap ℚ ℝ))
      c (-(X : Polynomial ℝ) ^ (2 * m))) (c * multiplierSeriesPos m P) := by
    simpa only [mul_zero, mul_one] using hbase.polyCF_mul_scale c
  have hdens : ∀ᶠ N in Filter.atTop,
      (polyCF (0 : ℝ) ((multiplierQuot m 1 P).map (algebraMap ℚ ℝ))
        c (-(X : Polynomial ℝ) ^ (2 * m))).dens N ≠ 0 :=
    Filter.Eventually.of_forall fun N ↦ by
      have hd := multiplier_dens_ne_zero hm (Or.inl rfl) h c N
      rwa [Rat.cast_one, map_neg, map_one, neg_one_mul] at hd
  have hshift := hmul.polyCF_add a₀ 0 hdens
  rwa [add_zero, hL] at hshift

/-- Shift-and-scale convergence bridge for alternating-sign polynomial multipliers (`ε = -1`) with
$P(1) = 1$: `polyCF a₀ R(n) c (n^{2m})` converges to `a₀ + c * multiplierSeriesAlt m P`. -/
theorem convergesTo_alt_shift_scale {m : ℕ} (hm : 1 ≤ m) {P : Polynomial ℚ}
    (hm2 : 2 ≤ m + 2 * P.natDegree) (h : IsPolyMultiplier m (-1) P)
    (a₀ c : ℝ) {S : ℝ} (hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 1)
    (hL : a₀ + c * multiplierSeriesAlt m P = S) :
    ConvergesTo (polyCF a₀ ((multiplierQuot m (-1) P).map (algebraMap ℚ ℝ)) c
      ((X : Polynomial ℝ) ^ (2 * m))) S := by
  have hbase : ConvergesTo (polyCF (0 : ℝ) ((multiplierQuot m (-1) P).map (algebraMap ℚ ℝ))
      1 ((X : Polynomial ℝ) ^ (2 * m))) (multiplierSeriesAlt m P) := by
    have h0 := convergesTo_multiplierCF_alt_tsum hm hm2 h
    rwa [multiplierCFAlt_def, hP1, one_pow, div_one] at h0
  have hmul : ConvergesTo (polyCF (0 : ℝ) ((multiplierQuot m (-1) P).map (algebraMap ℚ ℝ))
      c ((X : Polynomial ℝ) ^ (2 * m))) (c * multiplierSeriesAlt m P) := by
    simpa only [mul_zero, mul_one] using hbase.polyCF_mul_scale c
  have hdens : ∀ᶠ N in Filter.atTop,
      (polyCF (0 : ℝ) ((multiplierQuot m (-1) P).map (algebraMap ℚ ℝ))
        c ((X : Polynomial ℝ) ^ (2 * m))).dens N ≠ 0 :=
    Filter.Eventually.of_forall fun N ↦ by
      have hd := multiplier_dens_ne_zero hm (Or.inr rfl) h c N
      rwa [Rat.cast_neg, Rat.cast_one, neg_neg, map_one, one_mul] at hd
  have hshift := hmul.polyCF_add a₀ 0 hdens
  rwa [add_zero, hL] at hshift

/-! ### 4. Quotient Polynomials and Positive Zeta Families 1–5 of Corollary 3.3 -/

/-- Partial-denominator polynomial $R_1(x) = (x^{2k}(2x + 1) + (x - 1)^{2k}(2x - 3))/(2x - 1)$
for the first positive zeta continued-fraction family. -/
noncomputable def zetaQuotR1 (k : ℕ) : Polynomial ℝ :=
  ((X : Polynomial ℝ) ^ (2 * k) * (2 * X + 1) + (X - 1) ^ (2 * k) * (2 * X - 3)) / (2 * X - 1)

/-- Definitional unfolding of `zetaQuotR1`. -/
theorem zetaQuotR1_def (k : ℕ) :
    zetaQuotR1 k =
      ((X : Polynomial ℝ) ^ (2 * k) * (2 * X + 1) + (X - 1) ^ (2 * k) * (2 * X - 3)) /
        (2 * X - 1) := by rfl

/-- Identification of `zetaQuotR1 k` with the real-mapped multiplier quotient for
$P(X) = 2X - 1$ at exponent $2k$. -/
theorem zetaQuotR1_eq_map (k : ℕ) :
    zetaQuotR1 k = (multiplierQuot (2 * k) 1 (2 * X - 1)).map (algebraMap ℚ ℝ) := by
  have h := isPolyMultiplier_even_two_X_sub_one (k := 2 * k) (by omega)
  rw [map_multiplierQuot_eq_div h, zetaQuotR1_def]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X,
    Polynomial.map_one, sub_comp, mul_comp, ofNat_comp, X_comp, one_comp, Rat.cast_one, map_one,
    one_mul]
  congr 1; ring

/-- Partial-denominator polynomial
$R_2(x) = (x^{6k + 2}(3x^2 + 3x + 1) + (x - 1)^{6k + 2}(3x^2 - 9x + 7))/(3x^2 - 3x + 1)$
for the second positive zeta continued-fraction family. -/
noncomputable def zetaQuotR2 (k : ℕ) : Polynomial ℝ :=
  ((X : Polynomial ℝ) ^ (6 * k + 2) * (3 * X ^ 2 + 3 * X + 1) +
    (X - 1) ^ (6 * k + 2) * (3 * X ^ 2 - 9 * X + 7)) / (3 * X ^ 2 - 3 * X + 1)

/-- Definitional unfolding of `zetaQuotR2`. -/
theorem zetaQuotR2_def (k : ℕ) :
    zetaQuotR2 k =
      ((X : Polynomial ℝ) ^ (6 * k + 2) * (3 * X ^ 2 + 3 * X + 1) +
        (X - 1) ^ (6 * k + 2) * (3 * X ^ 2 - 9 * X + 7)) / (3 * X ^ 2 - 3 * X + 1) := by rfl

/-- Identification of `zetaQuotR2 k` with the real-mapped multiplier quotient for
$P(X) = 3X^2 - 3X + 1$ at exponent $6k + 2$. -/
theorem zetaQuotR2_eq_map (k : ℕ) :
    zetaQuotR2 k = (multiplierQuot (6 * k + 2) 1 (3 * X ^ 2 - 3 * X + 1)).map (algebraMap ℚ ℝ) := by
  have h := isPolyMultiplier_mod_three_two (k := 6 * k + 2) (by omega)
  rw [map_multiplierQuot_eq_div h, zetaQuotR2_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one, add_comp, sub_comp, mul_comp,
    pow_comp, ofNat_comp, X_comp, one_comp, Rat.cast_one, map_one, one_mul]
  congr 1; ring

/-- Partial-denominator polynomial
$R_3(x) = (x^{6k + 5}(3x^2 + 3x + 1) + (x - 1)^{6k + 5}(3x^2 - 9x + 7))/(3x^2 - 3x + 1)$
for the third positive zeta continued-fraction family. -/
noncomputable def zetaQuotR3 (k : ℕ) : Polynomial ℝ :=
  ((X : Polynomial ℝ) ^ (6 * k + 5) * (3 * X ^ 2 + 3 * X + 1) +
    (X - 1) ^ (6 * k + 5) * (3 * X ^ 2 - 9 * X + 7)) / (3 * X ^ 2 - 3 * X + 1)

/-- Definitional unfolding of `zetaQuotR3`. -/
theorem zetaQuotR3_def (k : ℕ) :
    zetaQuotR3 k =
      ((X : Polynomial ℝ) ^ (6 * k + 5) * (3 * X ^ 2 + 3 * X + 1) +
        (X - 1) ^ (6 * k + 5) * (3 * X ^ 2 - 9 * X + 7)) / (3 * X ^ 2 - 3 * X + 1) := by rfl

/-- Identification of `zetaQuotR3 k` with the real-mapped multiplier quotient for
$P(X) = 3X^2 - 3X + 1$ at exponent $6k + 5$. -/
theorem zetaQuotR3_eq_map (k : ℕ) :
    zetaQuotR3 k = (multiplierQuot (6 * k + 5) 1 (3 * X ^ 2 - 3 * X + 1)).map (algebraMap ℚ ℝ) := by
  have h := isPolyMultiplier_mod_three_two (k := 6 * k + 5) (by omega)
  rw [map_multiplierQuot_eq_div h, zetaQuotR3_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one, add_comp, sub_comp, mul_comp,
    pow_comp, ofNat_comp, X_comp, one_comp, Rat.cast_one, map_one, one_mul]
  congr 1; ring

/-- Partial-denominator polynomial
$R_4(x) = (x^{4k + 3}(2x^2 + 2x + 1) + (x - 1)^{4k + 3}(2x^2 - 6x + 5))/(2x^2 - 2x + 1)$
for the fourth positive zeta continued-fraction family. -/
noncomputable def zetaQuotR4 (k : ℕ) : Polynomial ℝ :=
  ((X : Polynomial ℝ) ^ (4 * k + 3) * (2 * X ^ 2 + 2 * X + 1) +
    (X - 1) ^ (4 * k + 3) * (2 * X ^ 2 - 6 * X + 5)) / (2 * X ^ 2 - 2 * X + 1)

/-- Definitional unfolding of `zetaQuotR4`. -/
theorem zetaQuotR4_def (k : ℕ) :
    zetaQuotR4 k =
      ((X : Polynomial ℝ) ^ (4 * k + 3) * (2 * X ^ 2 + 2 * X + 1) +
        (X - 1) ^ (4 * k + 3) * (2 * X ^ 2 - 6 * X + 5)) / (2 * X ^ 2 - 2 * X + 1) := by rfl

/-- Identification of `zetaQuotR4 k` with the real-mapped multiplier quotient for
$P(X) = 2X^2 - 2X + 1$ at exponent $4k + 3$. -/
theorem zetaQuotR4_eq_map (k : ℕ) :
    zetaQuotR4 k = (multiplierQuot (4 * k + 3) 1 (2 * X ^ 2 - 2 * X + 1)).map (algebraMap ℚ ℝ) := by
  have h := isPolyMultiplier_mod_four_three (k := 4 * k + 3) (by omega)
  rw [map_multiplierQuot_eq_div h, zetaQuotR4_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one, add_comp, sub_comp, mul_comp,
    pow_comp, ofNat_comp, X_comp, one_comp, Rat.cast_one, map_one, one_mul]
  congr 1; ring

/-- Repaired partial-denominator polynomial
$R_5(x) = (x^{6k + 5}(x^2 + x + 1) + (x - 1)^{6k + 5}(x^2 - 3x + 3))/(x^2 - x + 1)$
for the fifth positive zeta continued-fraction family. -/
noncomputable def zetaQuotR5 (k : ℕ) : Polynomial ℝ :=
  ((X : Polynomial ℝ) ^ (6 * k + 5) * (X ^ 2 + X + 1) +
    (X - 1) ^ (6 * k + 5) * (X ^ 2 - 3 * X + 3)) / (X ^ 2 - X + 1)

/-- Definitional unfolding of `zetaQuotR5`. -/
theorem zetaQuotR5_def (k : ℕ) :
    zetaQuotR5 k =
      ((X : Polynomial ℝ) ^ (6 * k + 5) * (X ^ 2 + X + 1) +
        (X - 1) ^ (6 * k + 5) * (X ^ 2 - 3 * X + 3)) / (X ^ 2 - X + 1) := by rfl

/-- Identification of `zetaQuotR5 k` with the real-mapped multiplier quotient for
$P(X) = X^2 - X + 1$ at exponent $6k + 5$. -/
theorem zetaQuotR5_eq_map (k : ℕ) :
    zetaQuotR5 k = (multiplierQuot (6 * k + 5) 1 (X ^ 2 - X + 1)).map (algebraMap ℚ ℝ) := by
  have h := isPolyMultiplier_mod_six_five (k := 6 * k + 5) (by omega)
  rw [map_multiplierQuot_eq_div h, zetaQuotR5_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_one, add_comp, sub_comp, pow_comp, X_comp, one_comp, Rat.cast_one, map_one,
    one_mul]
  congr 1; ring

private lemma natDegree_map_rat_real (P : Polynomial ℚ) :
    (P.map (algebraMap ℚ ℝ)).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective P

private lemma pos_series_telescoping_step {m : ℕ} (hm : 1 ≤ m) {P : Polynomial ℚ}
    (hm2 : 2 ≤ m + 2 * P.natDegree) (hmult : IsPolyMultiplier m 1 P)
    (g : ℕ → ℝ) (U : Polynomial ℝ) (L : ℝ)
    (hU : U = 0 ∨ U.natDegree < (P.map (algebraMap ℚ ℝ)).natDegree)
    (hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop (nhds L))
    (hid : ∀ n : ℕ, 1 ≤ n → ∀ Pn Pn1 : ℝ,
      Pn = (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) →
      Pn1 = (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) →
      Pn ≠ 0 → Pn1 ≠ 0 →
      1 / ((n : ℝ) ^ m * Pn * Pn1) =
        g n + (U.eval (n : ℝ) / Pn1 - U.eval ((n - 1 : ℕ) : ℝ) / Pn)) :
    multiplierSeriesPos m P = L - U.eval 0 / (P.map (algebraMap ℚ ℝ)).eval 1 := by
  refine pos_series_eq_of_telescoping hm2 hmult g U L hU hg fun n hn ↦ ?_
  have hPn : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) ≠ 0 := by
    rw [← eval_nat_cast P n]; exact_mod_cast hmult.eval_int_ne_zero hm (Or.inl rfl) (n : ℤ)
  have hPn1 : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    rw [← eval_nat_cast P (n + 1)]
    exact_mod_cast hmult.eval_int_ne_zero hm (Or.inl rfl) ((n + 1 : ℕ) : ℤ)
  exact hid n hn _ _ rfl rfl hPn hPn1

/-! #### Family 1 (`main.tex` lines 336–337) -/

/-- For all $k \ge 1$, the polynomial continued fraction $[[2^{2k - 1}, R_1(n)], [-1, -n^{4k}]]$
converges to $\sum_{j = 0}^{k - 1} 2^{2j}\zeta(2(k - j))$. -/
theorem convergesTo_corollary_family1 {k : ℕ} (hk : 1 ≤ k) :
    ConvergesTo (polyCF ((2 : ℝ) ^ (2 * k - 1)) (zetaQuotR1 k) (-1) (-(X : Polynomial ℝ) ^ (4 * k)))
      (∑ j ∈ Finset.range k, (2 : ℝ) ^ (2 * j) * cohenZeta (2 * (k - j))) := by
  let P : Polynomial ℚ := 2 * X - 1
  have hmult : IsPolyMultiplier (2 * k) 1 P := isPolyMultiplier_even_two_X_sub_one (by omega)
  have hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 1 := by simp [P]; norm_num
  have hPdeg : (P.map (algebraMap ℚ ℝ)).natDegree = 1 := by
    rw [natDegree_map_rat_real]; dsimp [P]; compute_degree!
  have hS : multiplierSeriesPos (2 * k) P =
      (2 : ℝ) ^ (2 * k - 1) -
        ∑ j ∈ Finset.range k, (2 : ℝ) ^ (2 * j) * cohenZeta (2 * (k - j)) := by
    have htele := pos_series_telescoping_step (m := 2 * k) (by omega) (by omega) hmult
      (fun n ↦ -(∑ j ∈ Finset.range k, (2 : ℝ) ^ (2 * j) / (n : ℝ) ^ (2 * (k - j))))
      (C (-(2 : ℝ) ^ (2 * k - 1)))
      (-(∑ j ∈ Finset.range k, (2 : ℝ) ^ (2 * j) * cohenZeta (2 * (k - j))))
      (Or.inr (by rw [natDegree_C, hPdeg]; omega))
      (by
        refine (tendsto_finset_sum (Finset.range k) fun j hj ↦
          tendsto_const_nhds.mul
            (tendsto_sum_Icc_cohenZeta (by have := Finset.mem_range.mp hj; omega))).neg.congr
          fun N ↦ ?_
        rw [Finset.sum_neg_distrib, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring)
      (fun n hn Pn Pn1 hPne hPn1e hPn hPn1 ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hP_eval : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) = 2 * (n : ℝ) - 1 := by simp [P]
        have hP1_eval : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
          simp [P]; ring
        rw [eval_C, eval_C]
        have hgeom := geom_sum_one_sub (4 * (n : ℝ) ^ 2) k
        have hsum_eq : (∑ j ∈ Finset.range k, (2 : ℝ) ^ (2 * j) / (n : ℝ) ^ (2 * (k - j))) =
            (∑ j ∈ Finset.range k, (4 * (n : ℝ) ^ 2) ^ j) / (n : ℝ) ^ (2 * k) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.le_of_lt (Finset.mem_range.mp hj)
          rw [mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul,
            show (n : ℝ) ^ (2 * k) = (n : ℝ) ^ (2 * j) * (n : ℝ) ^ (2 * (k - j)) by
              rw [← pow_add, show 2 * j + 2 * (k - j) = 2 * k by omega]]
          field_simp [hn0]
        have hpow4 : (4 * (n : ℝ) ^ 2) ^ k = 2 * (2 : ℝ) ^ (2 * k - 1) * (n : ℝ) ^ (2 * k) := by
          rw [mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul,
            ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
        rw [hsum_eq]
        set S_sum := ∑ j ∈ Finset.range k, (4 * (n : ℝ) ^ 2) ^ j
        field_simp [hn0, hPn, hPn1]
        rw [hPne, hP_eval] at *; rw [hPn1e, hP1_eval] at *; rw [hpow4] at hgeom
        linear_combination -hgeom)
    rw [eval_C, hP1, div_one] at htele
    linarith
  rw [zetaQuotR1_eq_map, show 4 * k = 2 * (2 * k) by omega]
  exact convergesTo_pos_shift_scale (m := 2 * k) (by omega) (by omega) hmult
    ((2 : ℝ) ^ (2 * k - 1)) (-1) hP1 (by rw [hS]; linarith)

/-- Bidegree bound $(2k, 4k)$ for the first positive zeta continued-fraction family. -/
theorem hasBidegreeAtMost_corollary_family1 (k : ℕ) :
    HasBidegreeAtMost
      (polyCF ((2 : ℝ) ^ (2 * k - 1)) (zetaQuotR1 k) (-1) (-(X : Polynomial ℝ) ^ (4 * k)))
      (2 * k) (4 * k) := by
  have h := isPolyMultiplier_even_two_X_sub_one (k := 2 * k) (by omega)
  rw [zetaQuotR1_eq_map]
  exact hasBidegreeAtMost_polyCF _ (-1)
    (Polynomial.natDegree_map_le.trans (natDegree_multiplierQuot_le h))
    (by rw [natDegree_neg, natDegree_X_pow])

/-! #### Family 2 (`main.tex` lines 338–339) -/

/-- For all $k \in \mathbb{N}$, the polynomial continued fraction
$[[-(-3)^{3k + 1} / 2, R_2(n)], [1, -n^{12k + 4}]]$ converges to
$\sum_{j = 0}^k (-3)^{3j}(\zeta(6(k - j) + 2) + 3\zeta(6(k - j)))$. -/
theorem convergesTo_corollary_family2 (k : ℕ) :
    ConvergesTo
      (polyCF (-(-3 : ℝ) ^ (3 * k + 1) / 2) (zetaQuotR2 k) 1 (-(X : Polynomial ℝ) ^ (12 * k + 4)))
      (∑ j ∈ Finset.range (k + 1),
        (-3 : ℝ) ^ (3 * j) * (cohenZeta (6 * (k - j) + 2) + 3 * cohenZeta (6 * (k - j)))) := by
  let P : Polynomial ℚ := 3 * X ^ 2 - 3 * X + 1
  have hmult : IsPolyMultiplier (6 * k + 2) 1 P := isPolyMultiplier_mod_three_two (by omega)
  have hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 1 := by simp [P]
  have hPdeg : (P.map (algebraMap ℚ ℝ)).natDegree = 2 := by
    rw [natDegree_map_rat_real]; dsimp [P]; compute_degree!
  let U : Polynomial ℝ := C ((-27 : ℝ) ^ k * (3 / 2 : ℝ)) * (2 * X + 1)
  have hU_deg : U = 0 ∨ U.natDegree < (P.map (algebraMap ℚ ℝ)).natDegree :=
    Or.inr (by rw [hPdeg]; exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by compute_degree!))
  have hS : multiplierSeriesPos (6 * k + 2) P =
      (∑ j ∈ Finset.range (k + 1),
        (-3 : ℝ) ^ (3 * j) * (cohenZeta (6 * (k - j) + 2) + 3 * cohenZeta (6 * (k - j)))) +
        (-3 : ℝ) ^ (3 * k + 1) / 2 := by
    let g : ℕ → ℝ := fun n ↦
      (∑ j ∈ Finset.range k, (-27 : ℝ) ^ j *
        (1 / (n : ℝ) ^ (6 * (k - j) + 2) + 3 / (n : ℝ) ^ (6 * (k - j)))) +
        (-27 : ℝ) ^ k / (n : ℝ) ^ 2
    have hL_eq : (∑ j ∈ Finset.range k, (-27 : ℝ) ^ j *
          (cohenZeta (6 * (k - j) + 2) + 3 * cohenZeta (6 * (k - j)))) +
          (-27 : ℝ) ^ k * cohenZeta 2 =
        ∑ j ∈ Finset.range (k + 1),
          (-3 : ℝ) ^ (3 * j) * (cohenZeta (6 * (k - j) + 2) + 3 * cohenZeta (6 * (k - j))) := by
      rw [Finset.sum_range_succ]
      have hpow : ∀ j : ℕ, (-27 : ℝ) ^ j = (-3 : ℝ) ^ (3 * j) := fun j ↦ by rw [pow_mul]; norm_num
      simp_rw [hpow, Nat.sub_self, mul_zero, zero_add, cohenZeta_zero, mul_zero, add_zero]
    have hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop
        (nhds (∑ j ∈ Finset.range (k + 1),
          (-3 : ℝ) ^ (3 * j) * (cohenZeta (6 * (k - j) + 2) + 3 * cohenZeta (6 * (k - j))))) := by
      rw [← hL_eq]
      refine ((tendsto_finset_sum (Finset.range k) fun j hj ↦
        tendsto_const_nhds.mul
          ((tendsto_sum_Icc_cohenZeta (by have := Finset.mem_range.mp hj; omega)).add
            (tendsto_const_nhds.mul
              (tendsto_sum_Icc_cohenZeta (by have := Finset.mem_range.mp hj; omega))))).add
        (tendsto_const_nhds.mul (tendsto_sum_Icc_cohenZeta le_rfl))).congr fun N ↦ ?_
      dsimp only [g]
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      · refine Finset.sum_congr rfl fun n _ ↦ by ring
    have htele := pos_series_telescoping_step (m := 6 * k + 2) (by omega) (by omega) hmult
      g U _ hU_deg hg (fun n hn Pn Pn1 hPne hPn1e hPn hPn1 ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hP_eval : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) =
            3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) + 1 := by simp [P]
        have hP1_eval : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) =
            3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1 := by simp [P]; ring
        have hU_eval : U.eval (n : ℝ) = (-27 : ℝ) ^ k * (3 / 2 : ℝ) * (2 * (n : ℝ) + 1) := by
          simp [U]
        have hUm_eval : U.eval ((n - 1 : ℕ) : ℝ) =
            (-27 : ℝ) ^ k * (3 / 2 : ℝ) * (2 * (n : ℝ) - 1) := by
          simp only [U, eval_mul, eval_C, eval_add, eval_ofNat, eval_X, eval_one, Nat.cast_sub hn,
            Nat.cast_one]; ring
        rw [hU_eval, hUm_eval]
        have hgeom := geom_sum_one_sub (-27 * (n : ℝ) ^ 6) (k + 1)
        have hg_eq : g n =
            ((3 * (n : ℝ) ^ 2 + 1) * (∑ j ∈ Finset.range (k + 1), (-27 * (n : ℝ) ^ 6) ^ j) -
              3 * (-27 : ℝ) ^ k * (n : ℝ) ^ (6 * k + 2)) / (n : ℝ) ^ (6 * k + 2) := by
          dsimp only [g]
          rw [Finset.sum_range_succ, mul_add, sub_div, add_div, Finset.mul_sum, Finset.sum_div]
          have hlast : ((3 * (n : ℝ) ^ 2 + 1) * (-27 * (n : ℝ) ^ 6) ^ k -
                3 * (-27 : ℝ) ^ k * (n : ℝ) ^ (6 * k + 2)) / (n : ℝ) ^ (6 * k + 2) =
              (-27 : ℝ) ^ k / (n : ℝ) ^ 2 := by
            rw [mul_pow, ← pow_mul, pow_add]; field_simp [hn0]; ring
          rw [add_sub_assoc, ← sub_div, hlast]
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.mp hj
          rw [mul_pow, ← pow_mul,
            show (n : ℝ) ^ (6 * k + 2) = (n : ℝ) ^ (6 * j) * (n : ℝ) ^ (6 * (k - j) + 2) by
              rw [← pow_add, show 6 * j + (6 * (k - j) + 2) = 6 * k + 2 by omega],
            show (n : ℝ) ^ (6 * (k - j) + 2) = (n : ℝ) ^ 2 * (n : ℝ) ^ (6 * (k - j)) by
              rw [← pow_add, add_comm]]
          field_simp [hn0]; ring
        rw [hg_eq]
        have hpow : (-27 * (n : ℝ) ^ 6) ^ (k + 1) =
            -27 * (-27 : ℝ) ^ k * (n : ℝ) ^ (6 * k + 6) := by
          rw [mul_pow, pow_succ', ← pow_mul, show 6 * (k + 1) = 6 * k + 6 by omega]
        set S_sum := ∑ j ∈ Finset.range (k + 1), (-27 * (n : ℝ) ^ 6) ^ j
        field_simp [hn0, hPn, hPn1]
        rw [hPne, hP_eval] at *; rw [hPn1e, hP1_eval] at *; rw [hpow] at hgeom
        linear_combination -2 * hgeom)
    have hU0 : U.eval 0 = -(-3 : ℝ) ^ (3 * k + 1) / 2 := by
      simp only [U, eval_mul, eval_C, eval_add, eval_ofNat, eval_X, eval_one, mul_zero, zero_add,
        mul_one, pow_succ, pow_mul]; norm_num; ring
    rw [hU0, hP1, div_one] at htele; linarith
  rw [zetaQuotR2_eq_map, show 12 * k + 4 = 2 * (6 * k + 2) by omega]
  exact convergesTo_pos_shift_scale (m := 6 * k + 2) (by omega) (by omega) hmult
    (-(-3 : ℝ) ^ (3 * k + 1) / 2) 1 hP1 (by rw [hS]; linarith)

/-- Bidegree bound $(6k + 2, 12k + 4)$ for the second positive zeta continued-fraction family. -/
theorem hasBidegreeAtMost_corollary_family2 (k : ℕ) :
    HasBidegreeAtMost
      (polyCF (-(-3 : ℝ) ^ (3 * k + 1) / 2) (zetaQuotR2 k) 1 (-(X : Polynomial ℝ) ^ (12 * k + 4)))
      (6 * k + 2) (12 * k + 4) := by
  have h := isPolyMultiplier_mod_three_two (k := 6 * k + 2) (by omega)
  rw [zetaQuotR2_eq_map]
  exact hasBidegreeAtMost_polyCF _ 1
    (Polynomial.natDegree_map_le.trans (natDegree_multiplierQuot_le h))
    (by rw [natDegree_neg, natDegree_X_pow])

/-! #### Family 3 (`main.tex` lines 340–341) -/

/-- For all $k \in \mathbb{N}$, the polynomial continued fraction
$[[(-3)^{3k + 2} / 2, R_3(n)], [1, -n^{12k + 10}]]$ converges to
$\sum_{j = 0}^k (-3)^{3j}(\zeta(6(k - j) + 5) + 3\zeta(6(k - j) + 3))$. -/
theorem convergesTo_corollary_family3 (k : ℕ) :
    ConvergesTo
      (polyCF ((-3 : ℝ) ^ (3 * k + 2) / 2) (zetaQuotR3 k) 1 (-(X : Polynomial ℝ) ^ (12 * k + 10)))
      (∑ j ∈ Finset.range (k + 1),
        (-3 : ℝ) ^ (3 * j) * (cohenZeta (6 * (k - j) + 5) + 3 * cohenZeta (6 * (k - j) + 3))) := by
  let P : Polynomial ℚ := 3 * X ^ 2 - 3 * X + 1
  have hmult : IsPolyMultiplier (6 * k + 5) 1 P := isPolyMultiplier_mod_three_two (by omega)
  have hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 1 := by simp [P]
  have hPdeg : (P.map (algebraMap ℚ ℝ)).natDegree = 2 := by
    rw [natDegree_map_rat_real]; dsimp [P]; compute_degree!
  have hS : multiplierSeriesPos (6 * k + 5) P =
      (∑ j ∈ Finset.range (k + 1),
        (-3 : ℝ) ^ (3 * j) * (cohenZeta (6 * (k - j) + 5) + 3 * cohenZeta (6 * (k - j) + 3))) -
        (-3 : ℝ) ^ (3 * k + 2) / 2 := by
    let g : ℕ → ℝ := fun n ↦
      ∑ j ∈ Finset.range (k + 1), (-3 : ℝ) ^ (3 * j) *
        (1 / (n : ℝ) ^ (6 * (k - j) + 5) + 3 / (n : ℝ) ^ (6 * (k - j) + 3))
    have hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop
        (nhds (∑ j ∈ Finset.range (k + 1), (-3 : ℝ) ^ (3 * j) *
          (cohenZeta (6 * (k - j) + 5) + 3 * cohenZeta (6 * (k - j) + 3)))) := by
      refine (tendsto_finset_sum (Finset.range (k + 1)) fun j _ ↦
        tendsto_const_nhds.mul
          ((tendsto_sum_Icc_cohenZeta (by omega)).add
            (tendsto_const_nhds.mul (tendsto_sum_Icc_cohenZeta (by omega))))).congr fun N ↦ ?_
      dsimp only [g]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have htele := pos_series_telescoping_step (m := 6 * k + 5) (by omega) (by omega) hmult
      g (C ((-3 : ℝ) ^ (3 * k + 2) / 2)) _
      (Or.inr (by rw [natDegree_C, hPdeg]; omega)) hg (fun n hn Pn Pn1 hPne hPn1e hPn hPn1 ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hP_eval : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) =
            3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) + 1 := by simp [P]
        have hP1_eval : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) =
            3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) + 1 := by simp [P]; ring
        rw [eval_C, eval_C]
        have hgeom := geom_sum_one_sub (-27 * (n : ℝ) ^ 6) (k + 1)
        have hg_eq : g n =
            ((3 * (n : ℝ) ^ 2 + 1) * (∑ j ∈ Finset.range (k + 1), (-27 * (n : ℝ) ^ 6) ^ j)) /
              (n : ℝ) ^ (6 * k + 5) := by
          dsimp only [g]; rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [mul_pow, ← pow_mul, show (-27 : ℝ) ^ j = (-3 : ℝ) ^ (3 * j) by rw [pow_mul]; norm_num,
            show (n : ℝ) ^ (6 * k + 5) = (n : ℝ) ^ (6 * j) * (n : ℝ) ^ (6 * (k - j) + 5) by
              rw [← pow_add, show 6 * j + (6 * (k - j) + 5) = 6 * k + 5 by omega],
            show (n : ℝ) ^ (6 * (k - j) + 5) = (n : ℝ) ^ 2 * (n : ℝ) ^ (6 * (k - j) + 3) by
              rw [← pow_add, show 2 + (6 * (k - j) + 3) = 6 * (k - j) + 5 by omega]]
          field_simp [hn0]; ring
        rw [hg_eq]
        have hpow : (-27 * (n : ℝ) ^ 6) ^ (k + 1) =
            -3 * (-3 : ℝ) ^ (3 * k + 2) * (n : ℝ) ^ (6 * k + 6) := by
          rw [mul_pow, ← pow_mul, show (-27 : ℝ) ^ (k + 1) = (-3 : ℝ) ^ (3 * (k + 1)) by
              rw [pow_mul]; norm_num,
            show 3 * (k + 1) = (3 * k + 2) + 1 by omega, pow_succ',
            show 6 * (k + 1) = 6 * k + 6 by omega]
        set S_sum := ∑ j ∈ Finset.range (k + 1), (-27 * (n : ℝ) ^ 6) ^ j
        field_simp [hn0, hPn, hPn1]
        rw [hPne, hP_eval] at *; rw [hPn1e, hP1_eval] at *; rw [hpow] at hgeom
        linear_combination -2 * hgeom)
    rw [eval_C, hP1, div_one] at htele; exact htele
  rw [zetaQuotR3_eq_map, show 12 * k + 10 = 2 * (6 * k + 5) by omega]
  exact convergesTo_pos_shift_scale (m := 6 * k + 5) (by omega) (by omega) hmult
    ((-3 : ℝ) ^ (3 * k + 2) / 2) 1 hP1 (by rw [hS]; linarith)

/-- Bidegree bound $(6k + 5, 12k + 10)$ for the third positive zeta continued-fraction family. -/
theorem hasBidegreeAtMost_corollary_family3 (k : ℕ) :
    HasBidegreeAtMost
      (polyCF ((-3 : ℝ) ^ (3 * k + 2) / 2) (zetaQuotR3 k) 1 (-(X : Polynomial ℝ) ^ (12 * k + 10)))
      (6 * k + 5) (12 * k + 10) := by
  have h := isPolyMultiplier_mod_three_two (k := 6 * k + 5) (by omega)
  rw [zetaQuotR3_eq_map]
  exact hasBidegreeAtMost_polyCF _ 1
    (Polynomial.natDegree_map_le.trans (natDegree_multiplierQuot_le h))
    (by rw [natDegree_neg, natDegree_X_pow])

/-! #### Family 4 (`main.tex` lines 342–343, Repair and Odd-$k$ Counterexample) -/

/-- For all $k \in \mathbb{N}$, the repaired polynomial continued fraction
$[[(-4)^k, R_4(n)], [1, -n^{8k + 6}]]$ converges to
$\sum_{j = 0}^k (-4)^j \zeta(4(k - j) + 3)$. -/
theorem convergesTo_corollary_family4_repaired (k : ℕ) :
    ConvergesTo
      (polyCF ((-4 : ℝ) ^ k) (zetaQuotR4 k) 1 (-(X : Polynomial ℝ) ^ (8 * k + 6)))
      (∑ j ∈ Finset.range (k + 1), (-4 : ℝ) ^ j * cohenZeta (4 * (k - j) + 3)) := by
  let P : Polynomial ℚ := 2 * X ^ 2 - 2 * X + 1
  have hmult : IsPolyMultiplier (4 * k + 3) 1 P := isPolyMultiplier_mod_four_three (by omega)
  have hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 1 := by simp [P]
  have hPdeg : (P.map (algebraMap ℚ ℝ)).natDegree = 2 := by
    rw [natDegree_map_rat_real]; dsimp [P]; compute_degree!
  have hS : multiplierSeriesPos (4 * k + 3) P =
      (∑ j ∈ Finset.range (k + 1), (-4 : ℝ) ^ j * cohenZeta (4 * (k - j) + 3)) - (-4 : ℝ) ^ k := by
    let g : ℕ → ℝ := fun n ↦
      ∑ j ∈ Finset.range (k + 1), (-4 : ℝ) ^ j / (n : ℝ) ^ (4 * (k - j) + 3)
    have hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop
        (nhds (∑ j ∈ Finset.range (k + 1), (-4 : ℝ) ^ j * cohenZeta (4 * (k - j) + 3))) := by
      refine (tendsto_finset_sum (Finset.range (k + 1)) fun j _ ↦
        tendsto_const_nhds.mul (tendsto_sum_Icc_cohenZeta (by omega))).congr fun N ↦ ?_
      dsimp only [g]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring
    have htele := pos_series_telescoping_step (m := 4 * k + 3) (by omega) (by omega) hmult
      g (C ((-4 : ℝ) ^ k)) _ (Or.inr (by rw [natDegree_C, hPdeg]; omega)) hg
      (fun n hn Pn Pn1 hPne hPn1e hPn hPn1 ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hP_eval : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) =
            2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1 := by simp [P]
        have hP1_eval : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) =
            2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by simp [P]; ring
        rw [eval_C, eval_C]
        have hgeom := geom_sum_one_sub (-4 * (n : ℝ) ^ 4) (k + 1)
        have hg_eq : g n =
            (∑ j ∈ Finset.range (k + 1), (-4 * (n : ℝ) ^ 4) ^ j) / (n : ℝ) ^ (4 * k + 3) := by
          dsimp only [g]; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [mul_pow, ← pow_mul,
            show (n : ℝ) ^ (4 * k + 3) = (n : ℝ) ^ (4 * j) * (n : ℝ) ^ (4 * (k - j) + 3) by
              rw [← pow_add, show 4 * j + (4 * (k - j) + 3) = 4 * k + 3 by omega]]
          field_simp [hn0]
        rw [hg_eq]
        have hpow : (-4 * (n : ℝ) ^ 4) ^ (k + 1) =
            -4 * (-4 : ℝ) ^ k * (n : ℝ) ^ (4 * k + 4) := by
          rw [mul_pow, pow_succ', ← pow_mul, show 4 * (k + 1) = 4 * k + 4 by omega]
        set S_sum := ∑ j ∈ Finset.range (k + 1), (-4 * (n : ℝ) ^ 4) ^ j
        field_simp [hn0, hPn, hPn1]
        rw [hPne, hP_eval] at *; rw [hPn1e, hP1_eval] at *; rw [hpow] at hgeom
        linear_combination -hgeom)
    rw [eval_C, hP1, div_one] at htele; exact htele
  rw [zetaQuotR4_eq_map, show 8 * k + 6 = 2 * (4 * k + 3) by omega]
  exact convergesTo_pos_shift_scale (m := 4 * k + 3) (by omega) (by omega) hmult
    ((-4 : ℝ) ^ k) 1 hP1 (by rw [hS]; linarith)

/-- Bidegree bound $(4k + 3, 8k + 6)$ for the fourth positive zeta continued-fraction family. -/
theorem hasBidegreeAtMost_corollary_family4 (k : ℕ) :
    HasBidegreeAtMost
      (polyCF ((-4 : ℝ) ^ k) (zetaQuotR4 k) 1 (-(X : Polynomial ℝ) ^ (8 * k + 6)))
      (4 * k + 3) (8 * k + 6) := by
  have h := isPolyMultiplier_mod_four_three (k := 4 * k + 3) (by omega)
  rw [zetaQuotR4_eq_map]
  exact hasBidegreeAtMost_polyCF _ 1
    (Polynomial.natDegree_map_le.trans (natDegree_multiplierQuot_le h))
    (by rw [natDegree_neg, natDegree_X_pow])

/-- For even $k$, the printed head term $a_0 = 4^k$ agrees with $(-4)^k$ in the fourth positive
zeta continued-fraction family. -/
theorem convergesTo_corollary_family4_printed_even {k : ℕ} (hk : Even k) :
    ConvergesTo
      (polyCF ((4 : ℝ) ^ k) (zetaQuotR4 k) 1 (-(X : Polynomial ℝ) ^ (8 * k + 6)))
      (∑ j ∈ Finset.range (k + 1), (-4 : ℝ) ^ j * cohenZeta (4 * (k - j) + 3)) := by
  simpa [hk.neg_pow] using convergesTo_corollary_family4_repaired k

/-- At $k = 1$, the continued fraction `[[4^1, R_4(n)], [1, -n^{14}]]` with printed head term
$a_0 = 4^1$ converges to $8 + (\zeta(7) - 4\zeta(3))$, and therefore does not converge to
$\zeta(7) - 4\zeta(3)$. -/
theorem corollary_family4_printed_ne_at_one :
    ConvergesTo
      (polyCF ((4 : ℝ) ^ 1) (zetaQuotR4 1) 1 (-(X : Polynomial ℝ) ^ (8 * 1 + 6)))
      (8 + (cohenZeta 7 - 4 * cohenZeta 3)) ∧
    ¬ ConvergesTo
      (polyCF ((4 : ℝ) ^ 1) (zetaQuotR4 1) 1 (-(X : Polynomial ℝ) ^ (8 * 1 + 6)))
      (∑ j ∈ Finset.range (1 + 1), (-4 : ℝ) ^ j * cohenZeta (4 * (1 - j) + 3)) := by
  have hrep := convergesTo_corollary_family4_repaired 1
  have hlhs : (∑ j ∈ Finset.range (1 + 1), (-4 : ℝ) ^ j * cohenZeta (4 * (1 - j) + 3)) =
      cohenZeta 7 - 4 * cohenZeta 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; ring
  rw [hlhs] at hrep
  have hmult : IsPolyMultiplier 7 1 (2 * X ^ 2 - 2 * X + 1) :=
    isPolyMultiplier_mod_four_three (by omega)
  have hdens : ∀ᶠ N in Filter.atTop,
      (polyCF ((-4 : ℝ) ^ 1) (zetaQuotR4 1) 1 (-(X : Polynomial ℝ) ^ (8 * 1 + 6))).dens N ≠ 0 :=
    Filter.Eventually.of_forall fun N ↦ by
      have hd := multiplier_dens_ne_zero (m := 7) (by omega) (Or.inl rfl) hmult 1 N
      rw [zetaQuotR4_eq_map, show (-4 : ℝ) ^ 1 = (-4 : ℝ) + 0 by ring, polyCF_add_dens]
      rwa [Rat.cast_one, map_neg, map_one, neg_one_mul] at hd
  have hshift := hrep.polyCF_add 8 ((-4 : ℝ) ^ 1) hdens
  have hconv : ConvergesTo
      (polyCF ((4 : ℝ) ^ 1) (zetaQuotR4 1) 1 (-(X : Polynomial ℝ) ^ (8 * 1 + 6)))
      (8 + (cohenZeta 7 - 4 * cohenZeta 3)) := by
    rwa [show (8 : ℝ) + (-4 : ℝ) ^ 1 = (4 : ℝ) ^ 1 by norm_num] at hshift
  refine ⟨hconv, fun hbad ↦ ?_⟩
  rw [hlhs] at hbad; have heq := hconv.unique hbad; linarith

/-! #### Family 5 (`main.tex` lines 344–345, Repair and Errata Witnesses) -/

/-- For all $k \in \mathbb{N}$, the repaired polynomial continued fraction
$[[-1/2, R_5(n)], [1, -n^{12k + 10}]]$ with `zetaQuotR5 k` converges to
$\sum_{j = 0}^k (\zeta(6(k - j) + 5) - \zeta(6(k - j) + 3))$. -/
theorem convergesTo_corollary_family5_repaired (k : ℕ) :
    ConvergesTo
      (polyCF (-1 / 2 : ℝ) (zetaQuotR5 k) 1 (-(X : Polynomial ℝ) ^ (12 * k + 10)))
      (∑ j ∈ Finset.range (k + 1),
        (cohenZeta (6 * (k - j) + 5) - cohenZeta (6 * (k - j) + 3))) := by
  let P : Polynomial ℚ := X ^ 2 - X + 1
  have hmult : IsPolyMultiplier (6 * k + 5) 1 P := isPolyMultiplier_mod_six_five (by omega)
  have hP1 : (P.map (algebraMap ℚ ℝ)).eval 1 = 1 := by simp [P]
  have hPdeg : (P.map (algebraMap ℚ ℝ)).natDegree = 2 := by
    rw [natDegree_map_rat_real]; dsimp [P]; compute_degree!
  have hS : multiplierSeriesPos (6 * k + 5) P =
      (∑ j ∈ Finset.range (k + 1),
        (cohenZeta (6 * (k - j) + 5) - cohenZeta (6 * (k - j) + 3))) + 1 / 2 := by
    let g : ℕ → ℝ := fun n ↦
      ∑ j ∈ Finset.range (k + 1),
        (1 / (n : ℝ) ^ (6 * (k - j) + 5) - 1 / (n : ℝ) ^ (6 * (k - j) + 3))
    have hg : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, g n) Filter.atTop
        (nhds (∑ j ∈ Finset.range (k + 1),
          (cohenZeta (6 * (k - j) + 5) - cohenZeta (6 * (k - j) + 3)))) := by
      refine (tendsto_finset_sum (Finset.range (k + 1)) fun j _ ↦
        (tendsto_sum_Icc_cohenZeta (by omega)).sub
          (tendsto_sum_Icc_cohenZeta (by omega))).congr fun N ↦ ?_
      dsimp only [g]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_sub_distrib]
    have htele := pos_series_telescoping_step (m := 6 * k + 5) (by omega) (by omega) hmult
      g (C (-1 / 2 : ℝ)) _ (Or.inr (by rw [natDegree_C, hPdeg]; omega)) hg
      (fun n hn Pn Pn1 hPne hPn1e hPn hPn1 ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hP_eval : (P.map (algebraMap ℚ ℝ)).eval (n : ℝ) =
            (n : ℝ) ^ 2 - (n : ℝ) + 1 := by simp [P]
        have hP1_eval : (P.map (algebraMap ℚ ℝ)).eval ((n + 1 : ℕ) : ℝ) =
            (n : ℝ) ^ 2 + (n : ℝ) + 1 := by simp [P]; ring
        rw [eval_C, eval_C]
        have hgeom := geom_sum_one_sub ((n : ℝ) ^ 6) (k + 1)
        have hg_eq : g n =
            ((1 - (n : ℝ) ^ 2) * (∑ j ∈ Finset.range (k + 1), ((n : ℝ) ^ 6) ^ j)) /
              (n : ℝ) ^ (6 * k + 5) := by
          dsimp only [g]; rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [← pow_mul,
            show (n : ℝ) ^ (6 * k + 5) = (n : ℝ) ^ (6 * j) * (n : ℝ) ^ (6 * (k - j) + 5) by
              rw [← pow_add, show 6 * j + (6 * (k - j) + 5) = 6 * k + 5 by omega],
            show (n : ℝ) ^ (6 * (k - j) + 5) = (n : ℝ) ^ 2 * (n : ℝ) ^ (6 * (k - j) + 3) by
              rw [← pow_add, show 2 + (6 * (k - j) + 3) = 6 * (k - j) + 5 by omega]]
          field_simp [hn0]
        rw [hg_eq]
        have hpow : ((n : ℝ) ^ 6) ^ (k + 1) = (n : ℝ) ^ (6 * k + 5) * (n : ℝ) := by
          rw [← pow_mul, ← pow_succ, show 6 * (k + 1) = 6 * k + 5 + 1 by omega]
        set S_sum := ∑ j ∈ Finset.range (k + 1), ((n : ℝ) ^ 6) ^ j
        field_simp [hn0, hPn, hPn1]
        rw [hPne, hP_eval] at *; rw [hPn1e, hP1_eval] at *; rw [hpow] at hgeom
        linear_combination -2 * hgeom)
    rw [eval_C, hP1, div_one] at htele; linarith
  rw [zetaQuotR5_eq_map, show 12 * k + 10 = 2 * (6 * k + 5) by omega]
  exact convergesTo_pos_shift_scale (m := 6 * k + 5) (by omega) (by omega) hmult
    (-1 / 2) 1 hP1 (by rw [hS]; linarith)

/-- Bidegree bound $(6k + 5, 12k + 10)$ for the repaired fifth positive zeta continued-fraction
family. -/
theorem hasBidegreeAtMost_corollary_family5_repaired (k : ℕ) :
    HasBidegreeAtMost
      (polyCF (-1 / 2 : ℝ) (zetaQuotR5 k) 1 (-(X : Polynomial ℝ) ^ (12 * k + 10)))
      (6 * k + 5) (12 * k + 10) := by
  have h := isPolyMultiplier_mod_six_five (k := 6 * k + 5) (by omega)
  rw [zetaQuotR5_eq_map]
  exact hasBidegreeAtMost_polyCF _ 1
    (Polynomial.natDegree_map_le.trans (natDegree_multiplierQuot_le h))
    (by rw [natDegree_neg, natDegree_X_pow])

/-- At $k = 0$, the polynomial $x^5(x^2 + x + 1) + (x - 1)^5(x^3 - 3x + 3)$ is not divisible by
$x^2 - x + 1$ in $\mathbb{Q}[X]$ (leaving remainder $x - 1 \neq 0$). -/
theorem corollary_family5_printed_not_dvd_zero :
    ¬ ((X ^ 2 - X + 1 : Polynomial ℚ) ∣
      X ^ 5 * (X ^ 2 + X + 1) + (X - 1) ^ 5 * (X ^ 3 - 3 * X + 3)) := by
  rintro ⟨Q, hQ⟩
  have hrem : (X ^ 5 * (X ^ 2 + X + 1) + (X - 1) ^ 5 * (X ^ 3 - 3 * X + 3) : Polynomial ℚ) =
      (X ^ 2 - X + 1) * (X ^ 6 - 3 * X ^ 5 + 4 * X ^ 4 + 16 * X ^ 3 - 28 * X ^ 2 + 15 * X - 2) +
        (X - 1) := by ring
  have hdvd : (X ^ 2 - X + 1 : Polynomial ℚ) ∣ X - 1 :=
    ⟨Q - (X ^ 6 - 3 * X ^ 5 + 4 * X ^ 4 + 16 * X ^ 3 - 28 * X ^ 2 + 15 * X - 2),
      by linear_combination hQ - hrem⟩
  have hne : (X - 1 : Polynomial ℚ) ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; norm_num at this
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  have hd1 : (X ^ 2 - X + 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
  have hd2 : (X - 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
  omega

/-- Evaluating the rational quotient
$(n^5(n^2 + n + 1) + (n - 1)^5(n^3 - 3n + 3)) / (n^2 - n + 1)$ pointwise on $n \ge 1$ inside
`seqCF` with initial entries $(-1/2, 1)$ and partial numerators $-n^{10}$ does not converge to
$\zeta(5) - \zeta(3)$. -/
theorem corollary_family5_printed_seqCF_ne_zero :
    ¬ ConvergesTo
      (seqCF (-1 / 2 : ℝ)
        (fun n : ℕ ↦ ((n : ℝ) ^ 5 * ((n : ℝ) ^ 2 + (n : ℝ) + 1) +
            ((n : ℝ) - 1) ^ 5 * ((n : ℝ) ^ 3 - 3 * (n : ℝ) + 3)) /
          ((n : ℝ) ^ 2 - (n : ℝ) + 1))
        1 (fun n : ℕ ↦ -(n : ℝ) ^ 10))
      (cohenZeta 5 - cohenZeta 3) := by
  let A : ℕ → ℝ := fun n ↦
    ((n : ℝ) ^ 5 * ((n : ℝ) ^ 2 + (n : ℝ) + 1) +
      ((n : ℝ) - 1) ^ 5 * ((n : ℝ) ^ 3 - 3 * (n : ℝ) + 3)) /
    ((n : ℝ) ^ 2 - (n : ℝ) + 1)
  let B : ℕ → ℝ := fun n ↦ -(n : ℝ) ^ 10
  let g : GenContFract ℝ := seqCF (-1 / 2 : ℝ) A 1 B
  have hA1 : A 1 = 3 := by dsimp [A]; norm_num
  have hA2 : A 2 = 229 / 3 := by dsimp [A]; norm_num
  have hA3 : A 3 = 3831 / 7 := by dsimp [A]; norm_num
  have hA_lb : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ 5 + ((n - 1 : ℕ) : ℝ) ^ 5 ≤ A n := fun n hn ↦ by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hden : 0 < ((u + 2 : ℕ) : ℝ) ^ 2 - ((u + 2 : ℕ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; push_cast; nlinarith
    dsimp [A]; rw [le_div_iff₀ hden]
    have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    have hdiff : ((u : ℝ) + 2) ^ 5 * (((u : ℝ) + 2) ^ 2 + ((u : ℝ) + 2) + 1) +
        (((u : ℝ) + 2) - 1) ^ 5 * (((u : ℝ) + 2) ^ 3 - 3 * ((u : ℝ) + 2) + 3) -
        (((u : ℝ) + 2) ^ 5 + ((u : ℝ) + 1) ^ 5) *
          (((u : ℝ) + 2) ^ 2 - ((u : ℝ) + 2) + 1) =
        (u : ℝ) ^ 8 + 10 * (u : ℝ) ^ 7 + 43 * (u : ℝ) ^ 6 + 116 * (u : ℝ) ^ 5 +
          245 * (u : ℝ) ^ 4 + 426 * (u : ℝ) ^ 3 + 535 * (u : ℝ) ^ 2 + 400 * (u : ℝ) + 130 := by
      ring
    push_cast
    linarith [hdiff, pow_nonneg hu 8, pow_nonneg hu 7, pow_nonneg hu 6, pow_nonneg hu 5,
      pow_nonneg hu 4, pow_nonneg hu 3, pow_nonneg hu 2]
  have hq0 : g.dens 0 = 1 := rfl
  have hq1 : g.dens 1 = 3 := by simp [g, hA1]
  have hq2 : g.dens 2 = 228 := by
    rw [show g.dens 2 = A 2 * g.dens 1 + B 1 * g.dens 0 from seqCF_dens_add_two .., hq1, hq0, hA2]
    dsimp [B]; norm_num
  have hq3 : g.dens 3 = 851964 / 7 := by
    rw [show g.dens 3 = A 3 * g.dens 2 + B 2 * g.dens 1 from seqCF_dens_add_two .., hq2, hq1, hA3]
    dsimp [B]; norm_num
  have hp0 : g.nums 0 = -1 / 2 := seqCF_h ..
  have hp1 : g.nums 1 = -1 / 2 := by
    rw [show g.nums 1 = A 1 * (-1 / 2) + 1 from seqCF_nums_one .., hA1]; norm_num
  have hp2 : g.nums 2 = -113 / 3 := by
    rw [show g.nums 2 = A 2 * g.nums 1 + B 1 * g.nums 0 from seqCF_nums_add_two .., hp1, hp0, hA2]
    dsimp [B]; norm_num
  have hp3 : g.nums 3 = -140717 / 7 := by
    rw [show g.nums 3 = A 3 * g.nums 2 + B 2 * g.nums 1 from seqCF_nums_add_two .., hp2, hp1, hA3]
    dsimp [B]; norm_num
  have hconv3 : g.convs 3 = -140717 / 851964 := by
    rw [GenContFract.conv_eq_num_div_den, hp3, hq3]; norm_num
  have hq_step : ∀ m : ℕ, 0 < g.dens m ∧ (m + 1 : ℝ) ^ 5 * g.dens m ≤ g.dens (m + 1) := by
    intro m
    induction m with
    | zero => rw [hq0, hq1]; norm_num
    | succ m ih =>
      obtain ⟨hpos, hstep⟩ := ih
      have hpos1 : 0 < g.dens (m + 1) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ 5 * g.dens m) hstep
      refine ⟨hpos1, ?_⟩
      rw [show g.dens (m + 2) = A (m + 2) * g.dens (m + 1) + B (m + 1) * g.dens m from
        seqCF_dens_add_two ..]
      have hA := hA_lb (m + 2) (by omega)
      have hsub : ((m + 2 - 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hsub] at hA
      have hmul := mul_le_mul_of_nonneg_right hA hpos1.le
      have hB : B (m + 1) * g.dens m = -((m : ℝ) + 1) ^ 5 * (((m : ℝ) + 1) ^ 5 * g.dens m) := by
        dsimp [B]; push_cast; ring
      have hstep_mul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ ((m : ℝ) + 1) ^ 5)
      push_cast at hmul ⊢; linarith
  have hq_ge : ∀ N : ℕ, 3 ≤ N → 15 * (∏ i ∈ Finset.Icc 1 N, (i : ℝ) ^ 5) ≤ g.dens N := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_lt_of_le hN with h3 | hlt
      · obtain rfl : N = 2 := by omega
        rw [hq3, show Finset.Icc 1 3 = {1, 2, 3} by decide]; norm_num
      · have ih' := ih (by omega)
        have hstep := (hq_step N).2
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1)]
        have h1 := mul_le_mul_of_nonneg_left ih' (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ 5)
        push_cast at h1 ⊢; linarith
  have hsplit : ∀ k : ℕ, (∏ i ∈ Finset.range (k + 1), if i = 0 then (1 : ℝ) else B i) =
      ∏ i ∈ Finset.Icc 1 k, -(i : ℝ) ^ 10 := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_range_succ, ihm, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
      simp [B]
  have hdiff_le : ∀ n : ℕ, 3 ≤ n →
      g.convs (n + 1) - g.convs n ≤ (1 / 18000 : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
    intro n hn
    have hq_n_pos : 0 < g.dens n := (hq_step n).1
    have hq_n1_pos : 0 < g.dens (n + 1) := (hq_step (n + 1)).1
    have hg_def : g = cohenCF (fun m ↦ if m = 0 then (-1 / 2 : ℝ) else A m)
        (fun m ↦ if m = 0 then (1 : ℝ) else B m) := by dsimp [g]; rw [seqCF_def]
    have hq_n_ne : (cohenCF (fun m ↦ if m = 0 then (-1 / 2 : ℝ) else A m)
        (fun m ↦ if m = 0 then (1 : ℝ) else B m)).dens n ≠ 0 := by
      rw [← hg_def]; exact hq_n_pos.ne'
    have hq_n1_ne : (cohenCF (fun m ↦ if m = 0 then (-1 / 2 : ℝ) else A m)
        (fun m ↦ if m = 0 then (1 : ℝ) else B m)).dens (n + 1) ≠ 0 := by
      rw [← hg_def]; exact hq_n1_pos.ne'
    have hconvs := cohenCF_convs_succ_sub_convs
      (fun m ↦ if m = 0 then (-1 / 2 : ℝ) else A m)
      (fun m ↦ if m = 0 then (1 : ℝ) else B m) hq_n_ne hq_n1_ne
    rw [← hg_def] at hconvs
    have hprod_b : (-1 : ℝ) ^ n *
        (∏ i ∈ Finset.range (n + 1), if i = 0 then (1 : ℝ) else B i) =
        (∏ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 5) ^ 2 := by
      rw [hsplit n, Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel, ← mul_assoc, ← pow_add,
        show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow, one_mul, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul]
    rw [hconvs, hprod_b]
    have hP_pos : 0 < ∏ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 5 :=
      Finset.prod_pos fun i hi ↦
        pow_pos (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)) 5
    have hqn := hq_ge n hn
    have hqn1 : 15 * ((∏ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 5) * ((n + 1 : ℕ) : ℝ) ^ 5) ≤
        g.dens (n + 1) := by
      simpa [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)] using hq_ge (n + 1) (by omega)
    have hprod_den : 225 * (∏ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 5) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 5 ≤
        g.dens n * g.dens (n + 1) := by
      have hm := mul_le_mul hqn hqn1 (by positivity) hq_n_pos.le; linarith
    have hle1 : (∏ i ∈ Finset.Icc 1 n, (i : ℝ) ^ 5) ^ 2 / (g.dens n * g.dens (n + 1)) ≤
        1 / (225 * ((n + 1 : ℕ) : ℝ) ^ 5) := by
      rw [div_le_div_iff₀ (mul_pos hq_n_pos hq_n1_pos) (by positivity)]; linarith
    have hpow5 : 80 * (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 5 := by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      have hdiff : ((u : ℝ) + 4) ^ 5 - 80 * ((u : ℝ) + 3) * ((u : ℝ) + 4) =
          (u : ℝ) ^ 5 + 20 * (u : ℝ) ^ 4 + 160 * (u : ℝ) ^ 3 + 560 * (u : ℝ) ^ 2 +
            720 * (u : ℝ) + 64 := by ring
      push_cast
      linarith [hdiff, pow_nonneg hu 5, pow_nonneg hu 4, pow_nonneg hu 3, pow_nonneg hu 2]
    have hle2 : 1 / (225 * ((n + 1 : ℕ) : ℝ) ^ 5) ≤
        (1 / 18000 : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsub : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
          1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        field_simp [hn_pos.ne', hn1_pos.ne']; push_cast; ring
      rw [hsub, show (1 / 18000 : ℝ) * (1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) =
        1 / (18000 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) by ring]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hle1.trans hle2
  have hconv_ub : ∀ N : ℕ, 3 ≤ N → g.convs N ≤ -140717 / 851964 + 1 / 54000 := by
    intro N hN
    have hstep_sum : g.convs N - g.convs 3 ≤ (1 / 18000 : ℝ) * (1 / 3 - 1 / (N : ℝ)) := by
      induction N with
      | zero => omega
      | succ N ih =>
        rcases eq_or_lt_of_le hN with h3 | hlt
        · obtain rfl : N = 2 := by omega
          norm_num
        · linarith [ih (by omega), hdiff_le N (by omega)]
    have hinv : 0 < 1 / (N : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
    linarith [hconv3]
  have hzeta_lb : -16693 / 101088 ≤ cohenZeta 5 - cohenZeta 3 := by
    let P : Polynomial ℚ := X ^ 2 - X + 1
    have hmult : IsPolyMultiplier 5 1 P := isPolyMultiplier_mod_six_five (by omega)
    have hrep := convergesTo_corollary_family5_repaired 0
    have hlhs : (∑ j ∈ Finset.range (0 + 1), (cohenZeta (6 * (0 - j) + 5) -
        cohenZeta (6 * (0 - j) + 3))) = cohenZeta 5 - cohenZeta 3 := by simp
    rw [hlhs, zetaQuotR5_eq_map] at hrep
    have hbase : ConvergesTo
        (polyCF (-1 / 2 : ℝ) ((multiplierQuot 5 1 P).map (algebraMap ℚ ℝ)) 1
          (-(X : Polynomial ℝ) ^ 10))
        (-1 / 2 + multiplierSeriesPos 5 P) :=
      convergesTo_pos_shift_scale (m := 5) (by omega) (by omega) hmult (-1 / 2) 1 (by simp [P])
        (by linarith)
    rw [hrep.unique hbase, multiplierSeriesPos_def]
    let f : ℕ → ℝ := fun m ↦ 1 / (((m + 1 : ℕ) : ℝ) ^ 5 *
      (P.map (algebraMap ℚ ℝ)).eval ((m + 1 : ℕ) : ℝ) *
      (P.map (algebraMap ℚ ℝ)).eval ((m + 2 : ℕ) : ℝ))
    have hsum : Summable f := summable_multiplierSeries_pos (k := 5) (P := P) (by omega)
      hmult.ne_zero
    have hnonneg : ∀ m : ℕ, 0 ≤ f m := fun m ↦ by
      have h1 : 0 < (P.map (algebraMap ℚ ℝ)).eval ((m + 1 : ℕ) : ℝ) := by
        simp [P]; nlinarith [sq_nonneg (((m + 1 : ℕ) : ℝ) - 1)]
      have h2 : 0 < (P.map (algebraMap ℚ ℝ)).eval ((m + 2 : ℕ) : ℝ) := by
        simp [P]; nlinarith [sq_nonneg (((m + 2 : ℕ) : ℝ) - 1)]
      dsimp [f]; positivity
    have hle3 : ∑ m ∈ Finset.range 3, f m ≤ ∑' m : ℕ, f m :=
      hsum.sum_le_tsum (Finset.range 3) fun m _ ↦ hnonneg m
    have hval3 : ∑ m ∈ Finset.range 3, f m = 33851 / 101088 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      dsimp [f]; simp [P]; norm_num
    linarith
  intro hconv
  rw [convergesTo_iff] at hconv
  have hle_lim : cohenZeta 5 - cohenZeta 3 ≤ -140717 / 851964 + 1 / 54000 :=
    le_of_tendsto hconv
      (by filter_upwards [Filter.eventually_ge_atTop 3] with N hN using hconv_ub N hN)
  linarith

end Papers.arxiv_2212_01095
