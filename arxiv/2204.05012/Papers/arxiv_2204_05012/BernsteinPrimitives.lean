module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Patrik Lundström, "Primitives of continuous functions via
polynomials", arXiv:2204.05012 (v1, 2022-04-11), https://arxiv.org/abs/2204.05012.
Original paper copyright (c) 2022 Patrik Lundström, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.Polynomial.Bernstein

/-!
# Bernstein Basis Moment Identities and Polynomial Primitives (`arXiv:2204.05012v1`)

Integer-indexed Bernstein basis polynomials $p_{m, n}(X) \in \mathbb{R}[X]$, candidate polynomial
primitives $F_n(X)$ of continuous functions on $[0, 1]$, exact derivative and moment identities,
and uniform convergence of the Bernstein polynomial operator on $[0, 1]$, following Patrik
Lundström, *Primitives of continuous functions via polynomials* (`arXiv:2204.05012v1`).

## Main declarations

- `Papers.arxiv_2204_05012.bernsteinBasisZ`, `Papers.arxiv_2204_05012.bernsteinBasisZ_def`,
  `Papers.arxiv_2204_05012.bernsteinBasisZ_natCast`,
  `Papers.arxiv_2204_05012.bernsteinBasisZ_of_neg_left`,
  `Papers.arxiv_2204_05012.bernsteinBasisZ_of_neg_right`,
  `Papers.arxiv_2204_05012.bernsteinBasisZ_of_gt`,
  `Papers.arxiv_2204_05012.bernsteinBasisZ_eval_nonneg`,
  `Papers.arxiv_2204_05012.bernsteinBasisZ_eval_zero`: two-argument integer-indexed Bernstein
  basis polynomials $p_{m, n}(X)$ and boundary/sign properties.
- `Papers.arxiv_2204_05012.bernsteinPrimitivePoly`,
  `Papers.arxiv_2204_05012.bernsteinPrimitivePoly_def`,
  `Papers.arxiv_2204_05012.bernsteinPrimitivePoly_eval_zero`: candidate polynomial primitive
  $F_n(X) = \sum_{m=0}^{n} \frac{f(m / n)}{n + 1} \sum_{j=m+1}^{n+1} p_{j, n+1}(X)$ and vanishing
  at $0$.
- `Papers.arxiv_2204_05012.bernsteinOperator_eq_sum_bernsteinBasisZ`: integer-interval sum
  representation $f_n(X) = \sum_{m=0}^{n} f(m / n) p_{m, n}(X)$ of `Polynomial.bernsteinOperator`.
- `Papers.arxiv_2204_05012.derivative_bernsteinBasisZ`: derivative recurrence
  $p_{m, n}'(X) = n (p_{m - 1, n - 1}(X) - p_{m, n - 1}(X))$ for $n \ge 1$.
- `Papers.arxiv_2204_05012.sum_bernsteinBasisZ_eq_one`,
  `Papers.arxiv_2204_05012.sum_eval_bernsteinBasisZ_eq_one`,
  `Papers.arxiv_2204_05012.sum_mul_bernsteinBasisZ_eq`,
  `Papers.arxiv_2204_05012.sum_mul_eval_bernsteinBasisZ_eq`,
  `Papers.arxiv_2204_05012.sum_sub_sq_mul_bernsteinBasisZ_eq`,
  `Papers.arxiv_2204_05012.sum_sub_sq_mul_eval_bernsteinBasisZ_eq`: zeroth, first, and second
  central moment identities in $\mathbb{R}[X]$ and pointwise on $\mathbb{R}$.
- `Papers.arxiv_2204_05012.derivative_bernsteinPrimitivePoly_eq_sum`,
  `Papers.arxiv_2204_05012.derivative_bernsteinPrimitivePoly`,
  `Papers.arxiv_2204_05012.bernsteinPrimitivePoly_eval_zero_and_derivative`: $F_n(0) = 0$ and
  $F_n' = f_n$.
- `Papers.arxiv_2204_05012.tendstoUniformlyOn_bernsteinOperator`: uniform convergence $f_n \to f$
  on $[0, 1]$ for $f$ continuous on $[0, 1]$.

## Source correspondence

From `main.tex` (`arXiv:2204.05012v1`):
- Lines 190–194 ($p_{m, n}$): `Papers.arxiv_2204_05012.bernsteinBasisZ` and boundary/positivity
  lemmas.
- Lines 195–197 ($F_n$): `Papers.arxiv_2204_05012.bernsteinPrimitivePoly`,
  `Papers.arxiv_2204_05012.bernsteinPrimitivePoly_eval_zero`.
- Lines 211–235, 237–348 (Lemma, parts (1)–(6)):
  - Part (1): `Papers.arxiv_2204_05012.derivative_bernsteinBasisZ`
  - Part (2): `Papers.arxiv_2204_05012.sum_bernsteinBasisZ_eq_one`,
    `Papers.arxiv_2204_05012.sum_eval_bernsteinBasisZ_eq_one`
  - Part (3): `Papers.arxiv_2204_05012.sum_mul_bernsteinBasisZ_eq`,
    `Papers.arxiv_2204_05012.sum_mul_eval_bernsteinBasisZ_eq`
  - Part (4): `Papers.arxiv_2204_05012.sum_sub_sq_mul_bernsteinBasisZ_eq`,
    `Papers.arxiv_2204_05012.sum_sub_sq_mul_eval_bernsteinBasisZ_eq`
  - Part (5): `Papers.arxiv_2204_05012.bernsteinOperator_eq_sum_bernsteinBasisZ`,
    `Papers.arxiv_2204_05012.derivative_bernsteinPrimitivePoly_eq_sum`,
    `Papers.arxiv_2204_05012.derivative_bernsteinPrimitivePoly`,
    `Papers.arxiv_2204_05012.bernsteinPrimitivePoly_eval_zero_and_derivative`
  - Part (6): `Papers.arxiv_2204_05012.tendstoUniformlyOn_bernsteinOperator`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05012

open Polynomial

section BernsteinBasisZ

/-- Integer-indexed Bernstein basis polynomial $p_{m, n}(X) = \binom{n}{m} X^m (1 - X)^{n - m}$ in
$\mathbb{R}[X]$, extended by $0$ whenever $m < 0$, $n < 0$, or $m > n$. -/
noncomputable def bernsteinBasisZ (m n : ℤ) : ℝ[X] :=
  if 0 ≤ n then Polynomial.bernsteinInt ℝ n.toNat m else 0

/-- Definitional unfolding of `Papers.arxiv_2204_05012.bernsteinBasisZ`. -/
lemma bernsteinBasisZ_def (m n : ℤ) :
    bernsteinBasisZ m n = if 0 ≤ n then Polynomial.bernsteinInt ℝ n.toNat m else 0 := by
  unfold bernsteinBasisZ
  rfl

/-- On a natural-number degree index $(n : \mathbb{Z})$, `bernsteinBasisZ m n` agrees with
`Polynomial.bernsteinInt ℝ n m`. -/
@[simp, grind =]
theorem bernsteinBasisZ_natCast (m : ℤ) (n : ℕ) :
    bernsteinBasisZ m (n : ℤ) = Polynomial.bernsteinInt ℝ n m := by
  simp [bernsteinBasisZ_def]

/-- When $m < 0$, the integer-indexed Bernstein basis polynomial $p_{m, n}$ vanishes. -/
@[simp, grind =]
theorem bernsteinBasisZ_of_neg_left {m : ℤ} (hm : m < 0) (n : ℤ) :
    bernsteinBasisZ m n = 0 := by
  rw [bernsteinBasisZ_def]
  split_ifs with hn
  · exact bernsteinInt_of_neg ℝ n.toNat hm
  · rfl

/-- When $n < 0$, the integer-indexed Bernstein basis polynomial $p_{m, n}$ vanishes. -/
@[simp, grind =]
theorem bernsteinBasisZ_of_neg_right (m : ℤ) {n : ℤ} (hn : n < 0) :
    bernsteinBasisZ m n = 0 := by
  rw [bernsteinBasisZ_def, ite_eq_right hn.not_ge]

/-- When $n < m$, the integer-indexed Bernstein basis polynomial $p_{m, n}$ vanishes. -/
@[simp, grind =]
theorem bernsteinBasisZ_of_gt {m n : ℤ} (hmn : n < m) :
    bernsteinBasisZ m n = 0 := by
  rw [bernsteinBasisZ_def]
  split_ifs with hn
  · exact bernsteinInt_of_gt ℝ (by omega)
  · rfl

/-- On $[0, 1]$, every integer-indexed Bernstein basis polynomial $p_{m, n}$ is nonnegative. -/
theorem bernsteinBasisZ_eval_nonneg {m n : ℤ} {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ (bernsteinBasisZ m n).eval x := by
  rw [bernsteinBasisZ_def]
  split_ifs with hn
  · by_cases hm : 0 ≤ m
    · rw [bernsteinInt_apply ℝ n.toNat hm]
      exact bernsteinPolynomial_eval_nonneg hx.1 hx.2
    · rw [bernsteinInt_of_neg ℝ n.toNat (Int.lt_of_not_ge hm), eval_zero]
  · rw [eval_zero]

/-- For $n \ge 0$, evaluating $p_{m, n}$ at $0$ gives $1$ when $m = 0$ and $0$ otherwise. -/
@[simp, grind =]
theorem bernsteinBasisZ_eval_zero {m n : ℤ} (hn : 0 ≤ n) :
    (bernsteinBasisZ m n).eval 0 = if m = 0 then 1 else 0 := by
  rw [bernsteinBasisZ_def, ite_eq_left hn]
  by_cases hm : 0 ≤ m
  · rw [bernsteinInt_apply ℝ n.toNat hm, bernsteinPolynomial.eval_at_0]
    have h0 : m.toNat = 0 ↔ m = 0 := by omega
    simp [h0]
  · have hm0 : m ≠ 0 := by omega
    rw [bernsteinInt_of_neg ℝ n.toNat (Int.lt_of_not_ge hm), eval_zero, ite_eq_right hm0]

end BernsteinBasisZ

section BernsteinPrimitivePoly

/-- Candidate polynomial primitive
$F_n(X) = \sum_{m=0}^{n} \frac{f(m / n)}{n + 1} \sum_{j=m+1}^{n+1} p_{j, n+1}(X)$ in $\mathbb{R}[X]$
associated to $f : \mathbb{R} \to \mathbb{R}$ and $n \in \mathbb{N}$. -/
noncomputable def bernsteinPrimitivePoly (f : ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.C (f ((m : ℝ) / n) / ((n : ℝ) + 1)) *
      ∑ j ∈ Finset.Icc ((m : ℤ) + 1) ((n : ℤ) + 1), bernsteinBasisZ j ((n : ℤ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2204_05012.bernsteinPrimitivePoly`. -/
lemma bernsteinPrimitivePoly_def (f : ℝ → ℝ) (n : ℕ) :
    bernsteinPrimitivePoly f n =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (f ((m : ℝ) / n) / ((n : ℝ) + 1)) *
          ∑ j ∈ Finset.Icc ((m : ℤ) + 1) ((n : ℤ) + 1), bernsteinBasisZ j ((n : ℤ) + 1) := by
  unfold bernsteinPrimitivePoly
  rfl

/-- For every $f : \mathbb{R} \to \mathbb{R}$ and $n \in \mathbb{N}$, the candidate Bernstein
primitive polynomial satisfies $F_n(0) = 0$. -/
@[simp, grind =]
theorem bernsteinPrimitivePoly_eval_zero (f : ℝ → ℝ) (n : ℕ) :
    (bernsteinPrimitivePoly f n).eval 0 = 0 := by
  rw [bernsteinPrimitivePoly_def, eval_finsetSum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [eval_mul, eval_finsetSum]
  suffices ∑ j ∈ Finset.Icc ((m : ℤ) + 1) ((n : ℤ) + 1),
      (bernsteinBasisZ j ((n : ℤ) + 1)).eval 0 = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_pos : 0 < j := by
    have hjm := (Finset.mem_Icc.mp hj).1
    omega
  rw [bernsteinBasisZ_eval_zero (by positivity), ite_eq_right hj_pos.ne']

private lemma sum_Icc_zero_natCast {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℤ → M) :
    ∑ m ∈ Finset.Icc (0 : ℤ) (n : ℤ), g m = ∑ k ∈ Finset.range (n + 1), g (k : ℤ) := by
  refine (Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.cast_nonneg k, ?_⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun m hm ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  · exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · rcases Finset.mem_Icc.mp hm with ⟨hm0, hmn⟩
    exact ⟨m.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hm0⟩

/-- Integer-interval sum expansion $B_n(f) = \sum_{m=0}^{n} f(m / n) p_{m, n}(X)$ of
`Polynomial.bernsteinOperator` in terms of `Papers.arxiv_2204_05012.bernsteinBasisZ`. -/
theorem bernsteinOperator_eq_sum_bernsteinBasisZ (f : ℝ → ℝ) (n : ℕ) :
    PaperLib.Polynomial.bernsteinOperator n f =
      ∑ m ∈ Finset.Icc (0 : ℤ) (n : ℤ),
        Polynomial.C (f ((m : ℝ) / n)) * bernsteinBasisZ m (n : ℤ) := by
  rw [PaperLib.Polynomial.bernsteinOperator_apply,
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ Polynomial.C (f ((k : ℝ) / n)) * bernsteinPolynomial ℝ n k),
    sum_Icc_zero_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Int.cast_natCast]

end BernsteinPrimitivePoly

section MomentsAndConvergence

/-- Derivative recurrence for integer-indexed Bernstein basis polynomials: for $m, n \in \mathbb{Z}$
with $n \ge 1$, $p_{m, n}'(X) = n (p_{m - 1, n - 1}(X) - p_{m, n - 1}(X))$. -/
theorem derivative_bernsteinBasisZ (m : ℤ) {n : ℤ} (hn : 1 ≤ n) :
    (bernsteinBasisZ m n).derivative =
      (n : ℝ[X]) * (bernsteinBasisZ (m - 1) (n - 1) - bernsteinBasisZ m (n - 1)) := by
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have hn1 : 0 ≤ n - 1 := Int.sub_nonneg_of_le hn
  rw [bernsteinBasisZ_def m n, ite_eq_left hn0,
    bernsteinBasisZ_def (m - 1) (n - 1), ite_eq_left hn1,
    bernsteinBasisZ_def m (n - 1), ite_eq_left hn1,
    derivative_bernsteinInt]
  have hnat : (n - 1).toNat = n.toNat - 1 := by omega
  have hcast : (n.toNat : ℝ[X]) = (n : ℝ[X]) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0]
  rw [hnat, hcast]

/-- Polynomial partition-of-unity identity $\sum_{m=0}^{n} p_{m, n}(X) = 1$ in $\mathbb{R}[X]$ for
every integer $n \ge 1$. -/
theorem sum_bernsteinBasisZ_eq_one {n : ℤ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc (0 : ℤ) n, bernsteinBasisZ m n = 1 := by
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  rw [← Int.toNat_of_nonneg hn0, sum_Icc_zero_natCast]
  simp_rw [bernsteinBasisZ_natCast, bernsteinInt_natCast]
  exact bernsteinPolynomial.sum ℝ n.toNat

/-- Pointwise partition-of-unity identity $\sum_{m=0}^{n} p_{m, n}(x) = 1$ for every integer
$n \ge 1$ and $x \in \mathbb{R}$. -/
theorem sum_eval_bernsteinBasisZ_eq_one {n : ℤ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ m ∈ Finset.Icc (0 : ℤ) n, (bernsteinBasisZ m n).eval x = 1 := by
  rw [← eval_finsetSum, sum_bernsteinBasisZ_eq_one hn, eval_one]

/-- Polynomial first-moment identity $\sum_{m=0}^{n} m \, p_{m, n}(X) = n X$ in $\mathbb{R}[X]$ for
every integer $n \ge 1$. -/
theorem sum_mul_bernsteinBasisZ_eq {n : ℤ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc (0 : ℤ) n, (m : ℝ[X]) * bernsteinBasisZ m n =
      (n : ℝ[X]) * Polynomial.X := by
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  rw [← Int.toNat_of_nonneg hn0, sum_Icc_zero_natCast]
  have h := bernsteinPolynomial.sum_smul ℝ n.toNat
  simp only [nsmul_eq_mul, Int.cast_natCast] at h ⊢
  simpa only [bernsteinBasisZ_natCast, bernsteinInt_natCast] using h

/-- Pointwise first-moment identity $\sum_{m=0}^{n} m \, p_{m, n}(x) = n x$ for every integer
$n \ge 1$ and $x \in \mathbb{R}$. -/
theorem sum_mul_eval_bernsteinBasisZ_eq {n : ℤ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ m ∈ Finset.Icc (0 : ℤ) n, (m : ℝ) * (bernsteinBasisZ m n).eval x = (n : ℝ) * x := by
  have h := congrArg (eval x) (sum_mul_bernsteinBasisZ_eq hn)
  simpa [eval_finsetSum] using h

/-- Polynomial second central moment identity
$\sum_{m=0}^{n} (n X - m)^2 p_{m, n}(X) = n X (1 - X)$ in $\mathbb{R}[X]$ for every integer
$n \ge 1$. -/
theorem sum_sub_sq_mul_bernsteinBasisZ_eq {n : ℤ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc (0 : ℤ) n,
        ((n : ℝ[X]) * Polynomial.X - (m : ℝ[X])) ^ 2 * bernsteinBasisZ m n =
      (n : ℝ[X]) * Polynomial.X * (1 - Polynomial.X) := by
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  rw [← Int.toNat_of_nonneg hn0, sum_Icc_zero_natCast]
  have h := bernsteinPolynomial.variance ℝ n.toNat
  simp only [nsmul_eq_mul, Int.cast_natCast] at h ⊢
  simpa only [bernsteinBasisZ_natCast, bernsteinInt_natCast] using h

/-- Pointwise second central moment identity
$\sum_{m=0}^{n} (n x - m)^2 p_{m, n}(x) = n x (1 - x)$ for every integer $n \ge 1$ and
$x \in \mathbb{R}$. -/
theorem sum_sub_sq_mul_eval_bernsteinBasisZ_eq {n : ℤ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ m ∈ Finset.Icc (0 : ℤ) n,
        ((n : ℝ) * x - m) ^ 2 * (bernsteinBasisZ m n).eval x =
      (n : ℝ) * x * (1 - x) := by
  have h := congrArg (eval x) (sum_sub_sq_mul_bernsteinBasisZ_eq hn)
  simpa [eval_finsetSum] using h

private lemma sum_Icc_sub_bernsteinBasisZ (m n : ℕ) (hmn : m ≤ n) :
    ∑ j ∈ Finset.Icc ((m : ℤ) + 1) ((n : ℤ) + 1),
        (bernsteinBasisZ (j - 1) (n : ℤ) - bernsteinBasisZ j (n : ℤ)) =
      bernsteinBasisZ (m : ℤ) (n : ℤ) := by
  have hbij :
      ∑ j ∈ Finset.Icc ((m : ℤ) + 1) ((n : ℤ) + 1),
          (bernsteinBasisZ (j - 1) (n : ℤ) - bernsteinBasisZ j (n : ℤ)) =
        ∑ k ∈ Finset.range (n - m + 1),
          (bernsteinBasisZ ((m : ℤ) + (k : ℤ)) (n : ℤ) -
            bernsteinBasisZ ((m : ℤ) + ((k + 1 : ℕ) : ℤ)) (n : ℤ)) := by
    refine (Finset.sum_bij (fun (k : ℕ) _ ↦ (m : ℤ) + 1 + (k : ℤ))
      (fun k hk ↦ Finset.mem_Icc.mpr ?_)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ?_)
      (fun k _ ↦ ?_)).symm
    · have hk' := Finset.mem_range.mp hk
      omega
    · rcases Finset.mem_Icc.mp hj with ⟨hjm, hjn⟩
      exact ⟨(j - ((m : ℤ) + 1)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    · have h1 : (m : ℤ) + ((k + 1 : ℕ) : ℤ) = (m : ℤ) + 1 + (k : ℤ) := by omega
      have h2 : (m : ℤ) + 1 + (k : ℤ) - 1 = (m : ℤ) + (k : ℤ) := by omega
      rw [h1, h2]
  rw [hbij]
  have htel :=
    Finset.sum_range_sub' (fun k : ℕ ↦ bernsteinBasisZ ((m : ℤ) + (k : ℤ)) (n : ℤ)) (n - m + 1)
  have htop : (m : ℤ) + ((n - m + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
  have hgt : bernsteinBasisZ ((n : ℤ) + 1) (n : ℤ) = 0 := bernsteinBasisZ_of_gt (by omega)
  rw [htel, Nat.cast_zero, add_zero, htop, hgt, sub_zero]

private lemma derivative_bernsteinPrimitivePoly_aux (f : ℝ → ℝ) {n : ℕ}
    (hn1 : (1 : ℤ) ≤ (n : ℤ) + 1) (hn_pos : (0 : ℝ) < (n : ℝ) + 1) :
    (bernsteinPrimitivePoly f n).derivative =
      ∑ m ∈ Finset.Icc (0 : ℤ) (n : ℤ),
        Polynomial.C (f ((m : ℝ) / n)) * bernsteinBasisZ m (n : ℤ) := by
  rw [bernsteinPrimitivePoly_def, derivative_sum, sum_Icc_zero_natCast]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hderiv :
      (∑ j ∈ Finset.Icc ((m : ℤ) + 1) ((n : ℤ) + 1),
          bernsteinBasisZ j ((n : ℤ) + 1)).derivative =
        (((n : ℤ) + 1 : ℤ) : ℝ[X]) * bernsteinBasisZ (m : ℤ) (n : ℤ) := by
    rw [derivative_sum]
    have hstep : ∀ j : ℤ,
        (bernsteinBasisZ j ((n : ℤ) + 1)).derivative =
          (((n : ℤ) + 1 : ℤ) : ℝ[X]) *
            (bernsteinBasisZ (j - 1) (n : ℤ) - bernsteinBasisZ j (n : ℤ)) := fun j ↦ by
      simpa [add_sub_cancel_right] using derivative_bernsteinBasisZ j hn1
    simp_rw [hstep, ← Finset.mul_sum, sum_Icc_sub_bernsteinBasisZ m n hmn]
  have hc :
      Polynomial.C (f ((m : ℝ) / n) / ((n : ℝ) + 1)) * (((n : ℤ) + 1 : ℤ) : ℝ[X]) =
        Polynomial.C (f ((m : ℝ) / n)) := by
    have hcast : (((n : ℤ) + 1 : ℤ) : ℝ[X]) = Polynomial.C ((n : ℝ) + 1) := by simp
    rw [hcast, ← Polynomial.C_mul, div_mul_cancel₀ _ hn_pos.ne']
  rw [derivative_C_mul, hderiv, ← mul_assoc, hc, Int.cast_natCast]

/-- Explicit Bernstein-basis sum formula for the derivative of `bernsteinPrimitivePoly`:
$F_n'(X) = \sum_{m=0}^{n} f(m / n) p_{m, n}(X)$ in $\mathbb{R}[X]$. -/
theorem derivative_bernsteinPrimitivePoly_eq_sum (f : ℝ → ℝ) (n : ℕ) :
    (bernsteinPrimitivePoly f n).derivative =
      ∑ m ∈ Finset.Icc (0 : ℤ) (n : ℤ),
        Polynomial.C (f ((m : ℝ) / n)) * bernsteinBasisZ m (n : ℤ) :=
  derivative_bernsteinPrimitivePoly_aux f
    (Int.le_add_of_nonneg_left (Nat.cast_nonneg n)) (Nat.cast_add_one_pos n)

/-- Algebraic antiderivative identity `(bernsteinPrimitivePoly f n).derivative =
bernsteinOperator n f` in $\mathbb{R}[X]$. -/
@[simp, grind =]
theorem derivative_bernsteinPrimitivePoly (f : ℝ → ℝ) (n : ℕ) :
    (bernsteinPrimitivePoly f n).derivative = PaperLib.Polynomial.bernsteinOperator n f :=
  (derivative_bernsteinPrimitivePoly_eq_sum f n).trans
    (bernsteinOperator_eq_sum_bernsteinBasisZ f n).symm

/-- For every $f : \mathbb{R} \to \mathbb{R}$ and integer $n \ge 1$, the candidate polynomial
primitive $F_n$ satisfies $F_n(0) = 0$ and $F_n' = B_n(f)$. -/
theorem bernsteinPrimitivePoly_eval_zero_and_derivative (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (bernsteinPrimitivePoly f n).eval 0 = 0 ∧
      (bernsteinPrimitivePoly f n).derivative = PaperLib.Polynomial.bernsteinOperator n f := by
  refine ⟨bernsteinPrimitivePoly_eval_zero f n, ?_⟩
  have hn1 : (1 : ℤ) ≤ (n : ℤ) + 1 :=
    le_add_of_le_of_nonneg (Int.ofNat_le.mpr hn) zero_le_one
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := add_pos (Nat.cast_pos.mpr hn) zero_lt_one
  exact (derivative_bernsteinPrimitivePoly_aux f hn1 hn_pos).trans
    (bernsteinOperator_eq_sum_bernsteinBasisZ f n).symm

/-- Uniform Weierstrass convergence on $[0, 1]$ of the Bernstein polynomials
$f_n(x) = B_n(f)(x)$ to any function $f : \mathbb{R} \to \mathbb{R}$ continuous on $[0, 1]$. -/
theorem tendstoUniformlyOn_bernsteinOperator {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (fun n x ↦ (PaperLib.Polynomial.bernsteinOperator n f).eval x) f
      Filter.atTop (Set.Icc 0 1) := by
  have heq :
      (fun n x ↦ (PaperLib.Polynomial.bernsteinOperator n f).eval x) =
        fun n ↦ Polynomial.intervalBernsteinApprox 0 1 n f := by
    ext n x
    simp [intervalBernsteinApprox_def]
  rw [heq]
  exact tendstoUniformlyOn_intervalBernsteinApprox zero_lt_one hf

end MomentsAndConvergence

end Papers.arxiv_2204_05012
