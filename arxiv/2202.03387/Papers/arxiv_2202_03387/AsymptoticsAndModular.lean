module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gandolfo, Michel Rouleux,
   "Generalized Pell-Fermat equations and Pascal triangle", arXiv:2202.03387,
   https://arxiv.org/abs/2202.03387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2202_03387.Defs
public import Papers.arxiv_2202_03387.TriangularPell
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Asymptotic Quasi-Solutions, Modular Reductions, and Appendix Checks

Combinatorial growth of Pascal columns and asymmetric binomial coefficients, irrationality of
critical exponents, Diophantine `IsBigO` quasi-solutions and infinite sequences for `(C3)-(C6)`
and `(Q36)`, modular reductions modulo `3, 5, 7`, Proposition 5.1 on asymmetric Pascal triangles,
and Appendix `(A.1)-(A.2)` verifications for Daniel Gandolfo and Michel Rouleux, "Generalized
Pell-Fermat equations and Pascal triangle" (`arXiv:2202.03387`).

## Source correspondence

- `Rama_bis.tex` Section 1a-1c (L22-L40, L72-L75): `binomial_sum_two_pow`, `pascal_diag_fib`,
  `pascal_column_isBigO`, `asymChoose_isBigO`, and `tetrahedral_sum_choose`.
- `Rama_bis.tex` Section 2-4 irrationality and asymptotic quasi-solutions (L213-L233, L290, L302,
  L330, L391-L393): `irrational_rpow_four_one_third`, `irrational_rpow_two_two_thirds`,
  `irrational_rpow_two_one_third`, `irrational_rpow_two_five_fourths`,
  `irrational_rpow_two_four_fifths`, `irrational_rpow_two_one_sixth`,
  `irrational_rpow_four_thirds_one_sixth`, and the `c3*`, `c4*`, `c5*`, `c6*`, `q36*` theorems.
- `Rama_bis.tex` Section 5 modular reductions (L400-L429, noting the `F_3` typo for `F_5` at
  L413-L414), Section 6 Proposition 5.1 (L432-L455), and Appendix `(A.1)-(A.2)` (L457-L480,
  noting the `19/22` erratum for `19/12` at L462 and `(x, y)` swap in `Q_2` at L475).
-/

namespace Papers.arxiv_2202_03387

public section

/-! ### Section 1: Pascal Growth and Combinatorial Identities -/

/-- Sum of row `n` of Pascal's triangle equals `2 ^ n`. -/
theorem binomial_sum_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n

/-- Shallow diagonal sum of Pascal's triangle equals `Nat.fib (n + 1)`. -/
theorem pascal_diag_fib (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n - k).choose k = Nat.fib (n + 1) := by
  rw [Nat.fib_succ_eq_sum_choose, Finset.Nat.sum_antidiagonal_eq_sum_range_succ Nat.choose,
    ← Finset.sum_range_reflect (fun k ↦ k.choose (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]

private lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose n k).symm.trans_le (Nat.descFactorial_le_pow n k))

/-- Polynomial growth of the `k`-th column of Pascal's triangle: `(n.choose k) = O(n ^ k)`. -/
theorem pascal_column_isBigO (k : ℕ) :
    (fun n : ℕ ↦ (n.choose k : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ k) :=
  Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ by
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity), one_mul]
    exact_mod_cast nat_choose_le_pow n k)

/-- Partial-sum hockey-stick identity for columns of Pascal's triangle (`Section 1a`):
column `k + 1` gives the partial sums of column `k`. -/
theorem pascal_col_partial_sum (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (j + k).choose k = (n + k + 1).choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + k = n + k + 1 by omega,
      Nat.choose_succ_succ (n + k + 1) k, add_comm]

/-- Polynomial growth of the asymmetric Pascal column `asymChoose a n k = O(n ^ k)`. -/
theorem asymChoose_isBigO (a : ℝ) (k : ℕ) :
    (fun n : ℕ ↦ asymChoose a (n : ℝ) k) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ k) := by
  cases k with
  | zero => exact Asymptotics.IsBigO.of_bound 1 <|
      Filter.Eventually.of_forall fun _ ↦ by simp [asymChoose_zero]
  | succ j =>
    refine Asymptotics.IsBigO.of_bound (1 + |a|) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [asymChoose_succ, Ring.choose_natCast,
      show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by simp [Nat.cast_sub hn], Ring.choose_natCast,
      Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have h1 : (n.choose (j + 1) : ℝ) ≤ (n : ℝ) ^ (j + 1) := by
      exact_mod_cast nat_choose_le_pow n (j + 1)
    have hs : ((n - 1).choose j : ℝ) ≤ (n : ℝ) ^ j :=
      (by exact_mod_cast nat_choose_le_pow (n - 1) j : _ ≤ ((n - 1 : ℕ) : ℝ) ^ j).trans
        (by gcongr; exact_mod_cast Nat.sub_le n 1)
    have h2 : ((n - 1).choose j : ℝ) ≤ (n : ℝ) ^ (j + 1) :=
      pow_succ (n : ℝ) j ▸ hs.trans (le_mul_of_one_le_right (by positivity) hnR)
    have htri := (abs_add_le (n.choose (j + 1) : ℝ) (a * ((n - 1).choose j : ℝ))).trans_eq (by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
        show |((n - 1).choose j : ℝ)| = ((n - 1).choose j : ℝ) from
          abs_of_nonneg (Nat.cast_nonneg _)])
    nlinarith [abs_nonneg a]

/-- For `1 ≤ k`, the asymmetric correction `asymChoose a n k - n.choose k` is a lower-order
term `O(n ^ (k - 1))` (`Section 1a`). -/
theorem asymChoose_sub_choose_isBigO (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ asymChoose a (n : ℝ) k - (n.choose k : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (k - 1)) := by
  cases k with
  | zero => omega
  | succ j =>
    refine Asymptotics.IsBigO.of_bound |a| ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [asymChoose_succ, Ring.choose_natCast,
      show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by simp [Nat.cast_sub hn], Ring.choose_natCast,
      add_sub_cancel_left, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_mul,
      show |((n - 1).choose j : ℝ)| = ((n - 1).choose j : ℝ) from
        abs_of_nonneg (Nat.cast_nonneg _)]
    have hs : ((n - 1).choose j : ℝ) ≤ (n : ℝ) ^ j :=
      (by exact_mod_cast nat_choose_le_pow (n - 1) j : _ ≤ ((n - 1 : ℕ) : ℝ) ^ j).trans
        (by gcongr; exact_mod_cast Nat.sub_le n 1)
    simpa only [Nat.succ_sub_one] using mul_le_mul_of_nonneg_left hs (abs_nonneg a)

/-- Specialization of `asymChoose` to complex numbers `a, n : ℂ` (`Section 1a`). -/
theorem asymChoose_complex_one (a n : ℂ) : asymChoose a n 1 = n + a :=
  asymChoose_one a n

/-- Tetrahedral sum of triangular numbers `∑_{j=0}^n C(j+1, 2) = C(n+2, 3)`. -/
theorem tetrahedral_sum_choose (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (j + 1).choose 2 = (n + 2).choose 3 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (n + 2) 2, add_comm]

/-- Number of nonnegative integer triples `(x₁, x₂, x₃)` with `x₁ + x₂ + x₃ ≤ n` equals
`(n + 3).choose 3`. -/
theorem tetrahedron_nonneg_le_card (n : ℕ) :
    ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
      (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ n)).card = (n + 3).choose 3 := by
  have hslice :
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ n)).card =
        ∑ x ∈ Finset.range (n + 1), (n - x + 2).choose 2 := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    have hxy : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun p ↦ x + p.1 + p.2 ≤ n)).card = (n - x + 2).choose 2 := by
      have heq : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          (fun p ↦ x + p.1 + p.2 ≤ n) =
          (Finset.range (n - x + 1) ×ˢ Finset.range (n - x + 1)).filter
            (fun p ↦ p.1 + p.2 ≤ n - x) := by
        ext ⟨y, z⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      rw [heq, triangle_nonneg_le_card]
    simpa only [Finset.card_filter] using hxy
  rw [hslice]
  have hsum : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (k + 2).choose 2 = (m + 3).choose 3 := by
    intro m; induction m with
    | zero => decide
    | succ m ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (m + 3) 2, add_comm]
  rw [show ∑ x ∈ Finset.range (n + 1), (n - x + 2).choose 2 =
      ∑ x ∈ Finset.range (n + 1), (n + 1 - 1 - x + 2).choose 2 from
      Finset.sum_congr rfl fun x _ ↦ by rw [show n + 1 - 1 - x = n - x by omega],
    Finset.sum_range_reflect (fun k ↦ (k + 2).choose 2) (n + 1)]
  exact hsum n

/-- Number of positive integer triples `(x₁, x₂, x₃)` (`1 ≤ x₁, x₂, x₃`) with `x₁ + x₂ + x₃ ≤ n`
equals `n.choose 3`. -/
theorem tetrahedron_pos_le_card (n : ℕ) :
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
      (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ n)).card = n.choose 3 := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · have hemp : (Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
        (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ n) = ∅ := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.notMem_empty,
        iff_false, not_and]
      omega
    rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt hn]
  · refine (Finset.card_bij
        (t := (Finset.range (n - 3 + 1) ×ˢ
            Finset.range (n - 3 + 1) ×ˢ Finset.range (n - 3 + 1)).filter
          (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ n - 3))
        (fun p _ ↦ (p.1 - 1, p.2.1 - 1, p.2.2 - 1)) ?_ ?_ ?_).trans ?_
    · intro ⟨x, y, z⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      omega
    · intro ⟨x1, y1, z1⟩ h1 ⟨x2, y2, z2⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp <;> omega
    · intro ⟨a, b, c⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨(a + 1, b + 1, c + 1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · rw [tetrahedron_nonneg_le_card, show n - 3 + 3 = n by omega]

/-- Discrepancy in Section 1c (`Rama_bis.tex:72-75`): both positive-coordinate (`n.choose 3`) and
nonnegative-coordinate (`(n + 3).choose 3`) tetrahedron lattice counts for `x₁ + x₂ + x₃ ≤ n`
disagree with `(C3)` already at `(m, n) = (1, 1)` (`0 ≠ 1` and `4 ≠ 9`), whereas the shifted
positive-coordinate tetrahedra `x₁ + x₂ + x₃ ≤ n + 2` and `≤ m + 1` match `(C3)` identically. -/
theorem c3_tetrahedron_erratum :
    IsEqCkNat 3 1 1 ∧
      ((Finset.Icc 1 1 ×ˢ Finset.Icc 1 1 ×ˢ Finset.Icc 1 1).filter
        (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ 1)).card ≠
        2 * ((Finset.Icc 1 1 ×ˢ Finset.Icc 1 1 ×ˢ Finset.Icc 1 1).filter
          (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ 1)).card + (1 + 1).choose 2 ∧
      ((Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
        (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ 1)).card ≠
        2 * ((Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
          (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ 1)).card + (1 + 1).choose 2 ∧
      ∀ m n : ℕ, IsEqCkNat 3 m n ↔
        ((Finset.Icc 1 (n + 2) ×ˢ Finset.Icc 1 (n + 2) ×ˢ Finset.Icc 1 (n + 2)).filter
          (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ n + 2)).card =
          2 * ((Finset.Icc 1 (m + 1) ×ˢ Finset.Icc 1 (m + 1) ×ˢ Finset.Icc 1 (m + 1)).filter
            (fun p ↦ p.1 + p.2.1 + p.2.2 ≤ m + 1)).card + (m + 1).choose 2 := by
  refine ⟨by rw [isEqCkNat_def]; decide, ?_, ?_, fun m n ↦ ?_⟩
  · simp only [tetrahedron_pos_le_card]; decide
  · simp only [tetrahedron_nonneg_le_card]; decide
  · simp only [tetrahedron_pos_le_card, isEqCkNat_def]; rfl

/-! ### Section 2: Irrationality of Critical Exponents and Convergent Sequences -/

private lemma irrational_rpow_of_two_val (a b u v : ℕ) (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (hmod : (u * (a.factorization 2 : ℤ) - u * (b.factorization 2 : ℤ)) % v ≠ 0) :
    Irrational (((a : ℝ) / b) ^ ((u : ℝ) / v)) := by
  rw [irrational_iff_ne_rational]; rintro p q hq hpq
  have hcast : ∀ z : ℤ, |(z : ℝ)| = z.natAbs := fun z ↦ by
    rw [← Int.cast_abs (R := ℝ), ← Int.natCast_natAbs z, Int.cast_natCast]
  have hpq_abs : ((a : ℝ) / b) ^ ((u : ℝ) / v) = (p.natAbs : ℝ) / q.natAbs := by
    rw [← abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), hpq, abs_div, hcast, hcast]
  have hp_ne : p.natAbs ≠ 0 := fun h0 ↦ by
    have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < a / b) ((u : ℝ) / v)
    rw [h0, Nat.cast_zero, zero_div] at hpq_abs; linarith
  have hq_ne : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq
  have hdiv : ((p.natAbs : ℝ) / q.natAbs) ^ v = ((a : ℝ) / b) ^ u := by
    rw [← hpq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hv.ne'), Real.rpow_natCast]
  rw [div_pow, div_pow] at hdiv
  have heqN : p.natAbs ^ v * b ^ u = q.natAbs ^ v * a ^ u := by
    exact_mod_cast (by
      field_simp [Nat.cast_ne_zero.mpr hb.ne', Nat.cast_ne_zero.mpr hq_ne] at hdiv; linarith :
      (p.natAbs : ℝ) ^ v * (b : ℝ) ^ u = (q.natAbs : ℝ) ^ v * (a : ℝ) ^ u)
  have hfac := congr_arg (fun m : ℕ ↦ m.factorization 2) heqN
  rw [Nat.factorization_mul (pow_ne_zero v hp_ne) (pow_ne_zero u hb.ne'),
    Nat.factorization_mul (pow_ne_zero v hq_ne) (pow_ne_zero u ha.ne')] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul] at hfac
  have hZ : (v : ℤ) * (p.natAbs.factorization 2 : ℤ) + u * (b.factorization 2 : ℤ) =
      v * (q.natAbs.factorization 2 : ℤ) + u * (a.factorization 2 : ℤ) := by exact_mod_cast hfac
  exact hmod (by
    rw [show u * (a.factorization 2 : ℤ) - u * (b.factorization 2 : ℤ) =
      v * ((p.natAbs.factorization 2 : ℤ) - q.natAbs.factorization 2) by linarith,
      Int.mul_emod_right])

private lemma fac2_two : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
private lemma fac2_four : (4 : ℕ).factorization 2 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp

private lemma irrational_rpow_two (u v : ℕ) (hv : 0 < v) (hmod : (u : ℤ) % v ≠ 0) :
    Irrational ((2 : ℝ) ^ ((u : ℝ) / v)) := by
  simpa using
    irrational_rpow_of_two_val 2 1 u v (by decide) (by decide) hv (by simp [fac2_two, hmod])

/-- `4 ^ (1 / 3)` is irrational. -/
theorem irrational_rpow_four_one_third : Irrational ((4 : ℝ) ^ ((1 : ℝ) / 3)) := by
  simpa using
    irrational_rpow_of_two_val 4 1 1 3 (by decide) (by decide) (by decide) (by simp [fac2_four])

/-- `2 ^ (2 / 3)` is irrational. -/
theorem irrational_rpow_two_two_thirds : Irrational ((2 : ℝ) ^ ((2 : ℝ) / 3)) := by
  rw [show (2 : ℝ) ^ ((2 : ℝ) / 3) = (4 : ℝ) ^ ((1 : ℝ) / 3) by
    rw [show (2 : ℝ) / 3 = 2 * ((1 : ℝ) / 3) by ring, Real.rpow_mul (by norm_num)]; norm_num]
  exact irrational_rpow_four_one_third

/-- `2 ^ (1 / 3)` is irrational. -/
theorem irrational_rpow_two_one_third : Irrational ((2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  simpa using irrational_rpow_two 1 3 (by decide) (by decide)

/-- `2 ^ (5 / 4)` is irrational. -/
theorem irrational_rpow_two_five_fourths : Irrational ((2 : ℝ) ^ ((5 : ℝ) / 4)) := by
  simpa using irrational_rpow_two 5 4 (by decide) (by decide)

/-- `2 ^ (4 / 5)` is irrational. -/
theorem irrational_rpow_two_four_fifths : Irrational ((2 : ℝ) ^ ((4 : ℝ) / 5)) := by
  simpa using irrational_rpow_two 4 5 (by decide) (by decide)

/-- `2 ^ (1 / 6)` is irrational. -/
theorem irrational_rpow_two_one_sixth : Irrational ((2 : ℝ) ^ ((1 : ℝ) / 6)) := by
  simpa using irrational_rpow_two 1 6 (by decide) (by decide)

/-- `(4 / 3) ^ (1 / 6)` is irrational. -/
theorem irrational_rpow_four_thirds_one_sixth : Irrational (((4 / 3 : ℝ)) ^ ((1 : ℝ) / 6)) := by
  have f3 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simpa using irrational_rpow_of_two_val 4 3 1 6 (by decide) (by decide) (by decide)
    (by simp [fac2_four, f3])

private noncomputable def cfTail (ξ : ℝ) : ℕ → ℝ
  | 0 => ξ | k + 1 => (Int.fract (cfTail ξ k))⁻¹

private noncomputable def cfA (ξ : ℝ) (k : ℕ) : ℕ := ⌊cfTail ξ k⌋.toNat

private noncomputable def cfPair (ξ : ℝ) : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((1, 0), (0, 1))
  | k + 1 => let c := cfPair ξ k; ((cfA ξ k * c.1.1 + c.2.1, cfA ξ k * c.1.2 + c.2.2), c.1)

private lemma cfPair_succ (ξ : ℝ) (k : ℕ) : cfPair ξ (k + 1) =
    let c := cfPair ξ k; ((cfA ξ k * c.1.1 + c.2.1, cfA ξ k * c.1.2 + c.2.2), c.1) := rfl

private lemma cfTail_irr_gt {ξ : ℝ} (hξ : Irrational ξ) (hξ1 : 1 < ξ) (k : ℕ) :
    Irrational (cfTail ξ k) ∧ 1 < cfTail ξ k ∧ 1 ≤ cfA ξ k := by
  have h0 : ∀ n, Irrational (cfTail ξ n) ∧ 1 < cfTail ξ n := fun n ↦ by
    induction n with
    | zero => exact ⟨hξ, hξ1⟩
    | succ n ih =>
      have hfr : Irrational (Int.fract (cfTail ξ n)) := by
        rw [Int.fract]; convert ih.1.sub_ratCast ⌊cfTail ξ n⌋; norm_cast
      have hpos : 0 < Int.fract (cfTail ξ n) :=
        lt_of_le_of_ne (Int.fract_nonneg _) fun h ↦ hfr.ne_int 0 (by simpa using h.symm)
      exact ⟨hfr.inv, (one_lt_inv₀ hpos).mpr (Int.fract_lt_one _)⟩
  have hk := h0 k
  have : (1 : ℤ) ≤ ⌊cfTail ξ k⌋ := Int.le_floor.mpr (by exact_mod_cast hk.2.le)
  exact ⟨hk.1, hk.2, by change 1 ≤ ⌊cfTail ξ k⌋.toNat; omega⟩

private lemma cfPair_det (ξ : ℝ) (k : ℕ) :
    ((cfPair ξ k).1.1 : ℤ) * (cfPair ξ k).2.2 - ((cfPair ξ k).1.2 : ℤ) * (cfPair ξ k).2.1 =
      (-1) ^ k := by
  induction k with
  | zero => simp [cfPair]
  | succ k ih => rw [cfPair_succ]; dsimp; linear_combination -ih

private lemma cfPair_growth {ξ : ℝ} (hξ : Irrational ξ) (hξ1 : 1 < ξ) :
    (∀ j, 1 ≤ (cfPair ξ (j + 1)).1.1 ∧ 1 ≤ (cfPair ξ (j + 1)).1.2 ∧
      j ≤ (cfPair ξ (j + 1)).1.2) ∧
      (∀ k, (cfPair ξ (k + 3)).2.2 < (cfPair ξ (k + 3)).1.2 ∧
        (cfPair ξ (k + 3)).2.1 < (cfPair ξ (k + 3)).1.1) := by
  have hg : ∀ j, 1 ≤ (cfPair ξ (j + 1)).1.1 ∧ 1 ≤ (cfPair ξ (j + 1)).1.2 ∧
      j ≤ (cfPair ξ (j + 1)).1.2 := fun j ↦ by
    induction j using Nat.twoStepInduction with
    | zero =>
      have := (cfTail_irr_gt hξ hξ1 0).2.2; simp only [cfPair, Nat.mul_one, Nat.add_zero,
        Nat.mul_zero, Nat.zero_add]; omega
    | one =>
      have := (cfTail_irr_gt hξ hξ1 0).2.2; have ha1 := (cfTail_irr_gt hξ hξ1 1).2.2
      simp only [cfPair, Nat.mul_one, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
      exact ⟨by nlinarith, ha1, ha1⟩
    | more j ih1 ih2 =>
      have ha := (cfTail_irr_gt hξ hξ1 (j + 2)).2.2
      have hq2 : (cfPair ξ (j + 2)).2.2 = (cfPair ξ (j + 1)).1.2 := rfl
      rw [cfPair_succ]; dsimp
      exact ⟨by nlinarith [ih2.1], by nlinarith [ih2.2.1], by nlinarith [ih2.2.2, ih1.2.1]⟩
  refine ⟨hg, fun k ↦ ?_⟩
  have ha := (cfTail_irr_gt hξ hξ1 (k + 2)).2.2; have h1 := hg k; have h2 := hg (k + 1)
  have hq2 : (cfPair ξ (k + 2)).2.2 = (cfPair ξ (k + 1)).1.2 := rfl
  have hp2 : (cfPair ξ (k + 2)).2.1 = (cfPair ξ (k + 1)).1.1 := rfl
  rw [cfPair_succ]; dsimp; exact ⟨by nlinarith, by nlinarith⟩

private lemma cfPair_tail_eq {ξ : ℝ} (hξ : Irrational ξ) (hξ1 : 1 < ξ) (k : ℕ) :
    ξ = (cfTail ξ (k + 1) * (cfPair ξ (k + 1)).1.1 + (cfPair ξ (k + 1)).2.1) /
      (cfTail ξ (k + 1) * (cfPair ξ (k + 1)).1.2 + (cfPair ξ (k + 1)).2.2) := by
  induction k with
  | zero =>
    have hfl : (cfA ξ 0 : ℝ) = ⌊ξ⌋ := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith : 0 ≤ ξ))
    have ht1 : cfTail ξ 1 ≠ 0 := (zero_lt_one.trans (cfTail_irr_gt hξ hξ1 1).2.1).ne'
    have hξ_eq : ξ = cfA ξ 0 + (cfTail ξ 1)⁻¹ := by
      change ξ = _ + ((Int.fract ξ)⁻¹)⁻¹; rw [inv_inv, Int.fract, hfl]; ring
    simp only [cfPair, Nat.mul_one, Nat.add_zero, Nat.mul_zero, Nat.zero_add, Nat.cast_one]
    nth_rw 1 [hξ_eq]; field_simp [ht1]; ring
  | succ k ih =>
    have ht1 := (cfTail_irr_gt hξ hξ1 (k + 1)).2.1; have ht2 := (cfTail_irr_gt hξ hξ1 (k + 2)).2.1
    have hfl : (cfA ξ (k + 1) : ℤ) = ⌊cfTail ξ (k + 1)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
    have ht_eq : cfTail ξ (k + 1) = cfA ξ (k + 1) + 1 / cfTail ξ (k + 2) := by
      change _ = _ + 1 / (Int.fract (cfTail ξ (k + 1)))⁻¹
      rw [one_div, inv_inv, Int.fract, ← hfl]; norm_cast; ring
    have hq_ge : (1 : ℝ) ≤ (cfPair ξ (k + 1)).1.2 := by
      exact_mod_cast ((cfPair_growth hξ hξ1).1 k).2.1
    have ha_ge : (1 : ℝ) ≤ cfA ξ (k + 1) := by exact_mod_cast (cfTail_irr_gt hξ hξ1 (k + 1)).2.2
    have hq'_nn : (0 : ℝ) ≤ (cfPair ξ (k + 1)).2.2 := Nat.cast_nonneg _
    refine ih.trans ?_; conv_rhs => rw [cfPair_succ]; dsimp
    rw [ht_eq]; push_cast
    field_simp [(zero_lt_one.trans ht2).ne',
      (by positivity : (cfA ξ (k + 1) + 1 / cfTail ξ (k + 2)) * (cfPair ξ (k + 1)).1.2 +
        (cfPair ξ (k + 1)).2.2 ≠ 0),
      (by positivity : cfTail ξ (k + 2) * (cfA ξ (k + 1) * (cfPair ξ (k + 1)).1.2 +
        (cfPair ξ (k + 1)).2.2) + (cfPair ξ (k + 1)).1.2 ≠ 0)]; ring

private lemma approx_of_combo {ξ t p q p' q' : ℝ} {P Q : ℕ} (hQ : 0 < Q) (ht : 0 < t)
    (hq : 0 < q) (hq' : 0 ≤ q') (hξ : ξ = (t * p + p') / (t * q + q'))
    (hdet : |p * q' - q * p'| = 1) (α β : ℝ) (hP : (P : ℝ) = α * p + β * p')
    (hQeq : (Q : ℝ) = α * q + β * q') (hineq : |t * β - α| * Q < t * q + q') :
    IsDiophantineApprox ξ P Q := by
  have hD : 0 < t * q + q' := by positivity
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hd : ξ - (P : ℝ) / Q = ((t * β - α) * (p * q' - q * p')) / ((t * q + q') * Q) := by
    rw [hξ, hP, hQeq, div_sub_div _ _ hD.ne' (by linarith)]; congr 1; ring
  simp only [isDiophantineApprox_iff, Int.cast_natCast]; refine ⟨by exact_mod_cast hQ, ?_⟩
  rw [hd, abs_div, abs_mul, abs_mul, hdet, mul_one, abs_of_pos hD, abs_of_pos hQpos,
    div_lt_div_iff₀ (by positivity) (by positivity), one_mul]; nlinarith

private lemma exists_diophantineApprox_odd_parity_both_ge {ξ : ℝ} (hξ : Irrational ξ)
    (hξ1 : 1 < ξ) {r : ℕ} (hr : r = 0 ∨ r = 1) (K : ℕ) :
    ∃ p q : ℕ, K ≤ p ∧ K ≤ q ∧ p % 2 = 1 ∧ q % 2 = r ∧ IsDiophantineApprox ξ p q := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (ξ - 1))
  let L := max K (max M 2); set c := cfPair ξ (L + 3)
  set p := c.1.1; set q := c.1.2; set p' := c.2.1; set q' := c.2.2
  have ht : 1 < cfTail ξ (L + 3) := (cfTail_irr_gt hξ hξ1 (L + 3)).2.1
  have hg := cfPair_growth hξ hξ1; have hq'1 : 1 ≤ q' := (hg.1 (L + 1)).2.1
  have hqq' : q' < q := (hg.2 L).1; have hpp' : p' < p := (hg.2 L).2
  have hq'L : L ≤ q' := by have := (hg.1 (L + 1)).2.2; change L + 1 ≤ q' at this; omega
  have hq_diff : L ≤ q - q' := by
    have hq_rec : q = cfA ξ (L + 2) * q' + (cfPair ξ (L + 1)).1.2 := rfl
    have := (hg.1 L).2.2; have := Nat.le_mul_of_pos_left q' (cfTail_irr_gt hξ hξ1 (L + 2)).2.2
    omega
  have hdet : (p : ℤ) * q' - (q : ℤ) * p' = (-1) ^ (L + 3) := cfPair_det ξ (L + 3)
  have hdet_abs : |(p : ℝ) * q' - q * p'| = 1 := by
    rw [show (p : ℝ) * q' - q * p' = (-1 : ℝ) ^ (L + 3) by exact_mod_cast hdet]; simp
  set t : ℝ := cfTail ξ (L + 3)
  have hξ_eq : ξ = (t * p + p') / (t * q + q') := cfPair_tail_eq hξ hξ1 (L + 2)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq'_nn : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hodd_det : ((p : ℤ) * q' - (q : ℤ) * p') % 2 = 1 := by
    rw [hdet]; rcases Nat.even_or_odd (L + 3) with h | h <;> simp [h.neg_one_pow]
  have h_one : ∃ P Q : ℕ, L ≤ Q ∧ P % 2 = 1 ∧ Q % 2 = r ∧ IsDiophantineApprox ξ P Q := by
    by_cases h1 : p % 2 = 1 ∧ q % 2 = r
    · exact ⟨p, q, by omega, h1.1, h1.2, approx_of_combo (by omega) (by linarith) hq_pos hq'_nn
        hξ_eq hdet_abs 1 0 (by simp) (by simp) (by simp; nlinarith)⟩
    · by_cases h2 : p' % 2 = 1 ∧ q' % 2 = r
      · exact ⟨p', q', hq'L, h2.1, h2.2, approx_of_combo (by omega) (by linarith) hq_pos hq'_nn
          hξ_eq hdet_abs 0 1 (by simp) (by simp) (by
            have : (q' : ℝ) < q := by exact_mod_cast hqq'
            simp [abs_of_pos (by linarith : 0 < t)]
            nlinarith [mul_lt_mul_of_pos_left this (zero_lt_one.trans ht)])⟩
      · have hpar : (p + p') % 2 = 1 ∧ (q + q') % 2 = r ∧
            (p - p') % 2 = 1 ∧ (q - q') % 2 = r := by
          have h1' : ((p : ℤ) * q') % 2 = ((p % 2 : ℕ) * (q' % 2 : ℕ) : ℤ) % 2 := by
            rw [Int.mul_emod]; rfl
          have h2' : ((q : ℤ) * p') % 2 = ((q % 2 : ℕ) * (p' % 2 : ℕ) : ℤ) % 2 := by
            rw [Int.mul_emod]; rfl
          rw [show (p - p') % 2 = (p + p') % 2 by omega, show (q - q') % 2 = (q + q') % 2 by omega]
          rcases hr with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one p with _ | _ <;>
            rcases Nat.mod_two_eq_zero_or_one q with _ | _ <;>
            rcases Nat.mod_two_eq_zero_or_one p' with _ | _ <;>
            rcases Nat.mod_two_eq_zero_or_one q' with _ | _ <;> simp_all <;> omega
        by_cases hcond : (t - 2) * q' < q
        · exact ⟨p + p', q + q', by omega, hpar.1, hpar.2.1, approx_of_combo (by omega)
            (by linarith) hq_pos hq'_nn hξ_eq hdet_abs 1 1 (by push_cast; ring)
            (by push_cast; ring)
            (by rw [mul_one, abs_of_pos (by linarith : 0 < t - 1)]; push_cast; nlinarith)⟩
        · exact ⟨p - p', q - q', hq_diff, hpar.2.2.1, hpar.2.2.2, approx_of_combo (by omega)
            (by linarith) hq_pos hq'_nn hξ_eq hdet_abs 1 (-1) (by rw [Nat.cast_sub hpp'.le]; ring)
            (by rw [Nat.cast_sub hqq'.le]; ring) (by
              rw [Nat.cast_sub hqq'.le, show t * (-1) - 1 = -(t + 1) by ring, abs_neg,
                abs_of_pos (by linarith : 0 < t + 1)]; nlinarith)⟩
  obtain ⟨P, Q, hQL, hP2, hQ2, ha⟩ := h_one
  have hQM : (M : ℝ) ≤ Q := by
    exact_mod_cast le_trans (le_max_left M 2) (le_trans (le_max_right _ _) hQL)
  have hQ2' : (2 : ℝ) ≤ Q := by
    exact_mod_cast le_trans (le_max_right M 2) (le_trans (le_max_right _ _) hQL)
  have hQ_inv : 1 / (Q : ℝ) < ξ - 1 :=
    (div_lt_comm₀ (by positivity) (sub_pos.mpr hξ1)).mpr (lt_of_lt_of_le hM hQM)
  have hsub := (abs_lt.mp (by simpa only [Int.cast_natCast] using
    ((isDiophantineApprox_iff ξ P Q).mp ha).2)).2
  have hQsq : 1 / (Q : ℝ) ^ 2 ≤ 1 / (Q : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hP_gt_Q : (Q : ℝ) < P := (one_lt_div (by positivity)).mp (by linarith)
  exact ⟨P, Q, le_trans (le_trans (le_max_left K _) hQL) (by exact_mod_cast hP_gt_Q.le),
    le_trans (le_max_left K _) hQL, hP2, hQ2, ha⟩

private def cfMonoStep (f g : ℕ → ℕ) (K0 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (f K0, g K0)
  | α + 1 => let c := cfMonoStep f g K0 α; (f (max c.1 c.2 + 1), g (max c.1 c.2 + 1))

private lemma exists_strictMono_seq {ξ : ℝ} (hξ : Irrational ξ) (hξ1 : 1 < ξ)
    {r : ℕ} (hr : r = 0 ∨ r = 1) (K0 : ℕ) :
    ∃ p q : ℕ → ℕ, StrictMono p ∧ StrictMono q ∧
      ∀ α, K0 ≤ p α ∧ K0 ≤ q α ∧ p α % 2 = 1 ∧ q α % 2 = r ∧
        IsDiophantineApprox ξ (p α) (q α) := by
  choose f g hfg using fun K : ℕ ↦ exists_diophantineApprox_odd_parity_both_ge hξ hξ1 hr K
  have hstep : ∀ α, K0 ≤ (cfMonoStep f g K0 α).1 ∧ K0 ≤ (cfMonoStep f g K0 α).2 := fun α ↦ by
    induction α with
    | zero => exact ⟨(hfg K0).1, (hfg K0).2.1⟩
    | succ α _ =>
      have := hfg (max (cfMonoStep f g K0 α).1 (cfMonoStep f g K0 α).2 + 1)
      change K0 ≤ f _ ∧ K0 ≤ g _; omega
  refine ⟨fun α ↦ (cfMonoStep f g K0 α).1, fun α ↦ (cfMonoStep f g K0 α).2,
    strictMono_nat_of_lt_succ fun α ↦ ?_, strictMono_nat_of_lt_succ fun α ↦ ?_, fun α ↦ ?_⟩
  · have := (hfg (max (cfMonoStep f g K0 α).1 (cfMonoStep f g K0 α).2 + 1)).1; change _ < f _; omega
  · have := (hfg (max (cfMonoStep f g K0 α).1 (cfMonoStep f g K0 α).2 + 1)).2.1
    change _ < g _; omega
  · rcases α with _ | α
    · exact hfg K0
    · have h := hfg (max (cfMonoStep f g K0 α).1 (cfMonoStep f g K0 α).2 + 1)
      exact ⟨(hstep (α + 1)).1, (hstep (α + 1)).2, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma strictMono_tendsto_atTop_real {f : ℕ → ℕ} (hf : StrictMono f) :
    Filter.Tendsto (fun α ↦ (f α : ℝ)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ let ⟨N, hN⟩ := exists_nat_gt b
    ⟨N, fun k hk ↦ le_trans hN.le (by exact_mod_cast le_trans hk (hf.id_le k))⟩

private lemma strictMono_sub_const {f : ℕ → ℕ} (hf : StrictMono f) (c : ℕ) (hge : ∀ α, c ≤ f α) :
    StrictMono fun α ↦ f α - c :=
  strictMono_nat_of_lt_succ fun α ↦ by have := hge α; have := hf (by omega : α < α + 1); omega

private lemma strictMono_sub_div_two {f : ℕ → ℕ} (hf : StrictMono f) (c : ℕ)
    (hge : ∀ α, c ≤ f α) (hmod : ∀ α, f α % 2 = c % 2) :
    StrictMono fun α ↦ (f α - c) / 2 :=
  strictMono_nat_of_lt_succ fun α ↦ by
    have := hge α; have := hmod α; have := hmod (α + 1); have := hf (by omega : α < α + 1); omega

private lemma nat_sub_div2_real {X c : ℕ} (hge : c ≤ X) (hmod : X % 2 = c % 2) :
    (((X - c) / 2 : ℕ) : ℝ) = ((X : ℝ) - c) / 2 := by
  rw [Nat.cast_div (by omega) (by norm_num), Nat.cast_sub hge]; norm_num

/-! ### Section 3-4: Asymptotic Quasi-Solutions, Explicit Tables, and Infinite Sequences -/

private lemma list_terms_abs_le {C p q : ℝ} (hC : 0 ≤ C) (hp : |p| ≤ C * q) (hq : 1 ≤ q) :
    ∀ (m : ℕ) (ts : List (ℝ × ℕ × ℕ)), (∀ t ∈ ts, t.2.1 + t.2.2 ≤ m) →
      |(ts.map fun t ↦ t.1 * p ^ t.2.1 * q ^ t.2.2).sum| ≤
        (ts.map fun t ↦ |t.1| * C ^ t.2.1).sum * q ^ m
  | _, [], _ => by simp
  | m, t :: ts, ht => by
    have hm : |p ^ t.2.1 * q ^ t.2.2| ≤ C ^ t.2.1 * q ^ m := by
      rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg (by linarith : 0 ≤ q)]
      calc |p| ^ t.2.1 * q ^ t.2.2 ≤ (C * q) ^ t.2.1 * q ^ t.2.2 := by gcongr
        _ = C ^ t.2.1 * q ^ (t.2.1 + t.2.2) := by rw [mul_pow, mul_assoc, ← pow_add]
        _ ≤ C ^ t.2.1 * q ^ m := by gcongr; exact ht t (by simp)
    have h1 : |t.1 * p ^ t.2.1 * q ^ t.2.2| ≤ |t.1| * C ^ t.2.1 * q ^ m := by
      rw [mul_assoc, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    have h2 := list_terms_abs_le hC hp hq m ts fun x hx ↦ ht x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma diophantine_pow_sub_bound {ξ A B : ℝ} {d : ℕ} (hξ : 0 < ξ) (hB : 0 < B)
    (hd : 2 ≤ d) (hpow : ξ ^ d = A / B) {p q : ℝ} (hq : 1 ≤ q)
    (happrox : |ξ - p / q| < 1 / q ^ 2) :
    |p| ≤ (ξ + 1) * q ∧ |B * p ^ d - A * q ^ d| ≤ B * d * (ξ + 1) ^ (d - 1) * q ^ (d - 2) := by
  have hq0 : 0 < q := by linarith
  have h1 : |p / q - ξ| < 1 := by
    rw [abs_sub_comm]
    exact happrox.trans_le (div_le_one_of_le₀ (by nlinarith : 1 ≤ q ^ 2) (by positivity))
  have hpq_le : |p / q| ≤ ξ + 1 := by
    have := abs_sub_abs_le_abs_sub (p / q) ξ; rw [abs_of_pos hξ] at this; linarith
  have hp_le : |p| ≤ (ξ + 1) * q := by rwa [abs_div, abs_of_pos hq0, div_le_iff₀ hq0] at hpq_le
  have hid : (p / q) ^ d - ξ ^ d =
      (p / q - ξ) * ∑ i ∈ Finset.range d, (p / q) ^ i * ξ ^ (d - 1 - i) := by
    linarith [geom_sum₂_mul (p / q) ξ d]
  have hterm : ∀ i ∈ Finset.range d, |(p / q) ^ i * ξ ^ (d - 1 - i)| ≤ (ξ + 1) ^ (d - 1) := by
    intro i hi; rw [Finset.mem_range] at hi; rw [abs_mul, abs_pow, abs_pow, abs_of_pos hξ]
    calc |p / q| ^ i * ξ ^ (d - 1 - i) ≤ (ξ + 1) ^ i * (ξ + 1) ^ (d - 1 - i) := by gcongr; linarith
      _ = (ξ + 1) ^ (d - 1) := by rw [← pow_add, show i + (d - 1 - i) = d - 1 by omega]
  have hsum : |∑ i ∈ Finset.range d, (p / q) ^ i * ξ ^ (d - 1 - i)| ≤
      (d : ℝ) * (ξ + 1) ^ (d - 1) := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hterm).trans (by simp [Finset.sum_const, nsmul_eq_mul]))
  have hpow_diff : |(p / q) ^ d - ξ ^ d| ≤ (d : ℝ) * (ξ + 1) ^ (d - 1) / q ^ 2 := by
    rw [hid, abs_mul, abs_sub_comm (p / q) ξ]
    exact (mul_le_mul happrox.le hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨hp_le, ?_⟩
  have hid2 : B * p ^ d - A * q ^ d = B * q ^ d * ((p / q) ^ d - ξ ^ d) := by
    rw [show A = B * ξ ^ d by rw [hpow]; field_simp [hB.ne'], div_pow]; field_simp [hq0.ne']
  rw [hid2, abs_mul, abs_of_pos (by positivity : 0 < B * q ^ d)]
  have hqsub : q ^ d / q ^ 2 = q ^ (d - 2) := by rw [div_eq_mul_inv, ← pow_sub₀ _ hq0.ne' hd]
  calc B * q ^ d * |(p / q) ^ d - ξ ^ d|
      ≤ B * q ^ d * ((d : ℝ) * (ξ + 1) ^ (d - 1) / q ^ 2) := by gcongr
    _ = B * d * (ξ + 1) ^ (d - 1) * q ^ (d - 2) := by
        linear_combination (B * d * (ξ + 1) ^ (d - 1)) * hqsub

private lemma diophantine_linear_bound {ξ a b : ℝ} (hξ : 0 < ξ) (ha : 0 < a) {n q : ℕ → ℝ}
    (htend : Filter.Tendsto q Filter.atTop Filter.atTop)
    (happrox : ∀ᶠ α in Filter.atTop, 1 ≤ q α ∧ |ξ - (a * n α + b) / q α| < 1 / (q α) ^ 2) :
    ∀ᶠ α in Filter.atTop, 0 ≤ n α ∧ q α ≤ (2 * (a + |b|) / ξ) * n α := by
  filter_upwards [happrox, htend (Filter.mem_atTop (max 1 (max (2 / ξ) (2 * (|b| + a) / ξ))))]
    with α ⟨_, hα⟩ hQ
  dsimp at hQ
  have hq0 : 0 < q α := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hQ)
  have hq2 : 2 / ξ ≤ q α := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
  have hba : 2 * (|b| + a) / ξ ≤ q α :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
  have hinv : 1 / (q α) ^ 2 ≤ ξ / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two, one_mul]
    have := (div_le_iff₀ hξ).mp hq2; nlinarith
  have hp_ge : (ξ / 2) * q α ≤ a * n α + b := by rw [← le_div_iff₀ hq0]; linarith [(abs_lt.mp hα).2]
  have hba' : |b| + a ≤ (ξ / 2) * q α := by rw [div_le_iff₀ hξ] at hba; linarith
  have hn1 : 1 ≤ n α := by
    have : a ≤ a * n α := by linarith [abs_nonneg b, le_abs_self b]
    by_contra hlt; push Not at hlt; nlinarith
  have hp_le_n : a * n α + b ≤ (a + |b|) * n α := by
    linarith [le_trans (le_abs_self b) (le_mul_of_one_le_right (abs_nonneg b) hn1)]
  have h1 : q α ≤ (2 / ξ) * (a * n α + b) := by rw [div_mul_eq_mul_div, le_div_iff₀ hξ]; linarith
  exact ⟨by linarith,
    h1.trans ((mul_le_mul_of_nonneg_left hp_le_n (by positivity)).trans_eq (by ring))⟩

private lemma approx_eventually_real {ξ : ℝ} {p q : ℕ → ℝ} {pi qi : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop, IsDiophantineApprox ξ (pi α) (qi α))
    (hp : ∀ α, (pi α : ℝ) = p α) (hq : ∀ α, (qi α : ℝ) = q α)
    (htend : Filter.Tendsto q Filter.atTop Filter.atTop) :
    ∀ᶠ α in Filter.atTop, 1 ≤ q α ∧ |ξ - p α / q α| < 1 / (q α) ^ 2 := by
  filter_upwards [h, htend (Filter.mem_atTop (1 : ℝ))] with α hα h1
  rw [isDiophantineApprox_iff] at hα; exact ⟨h1, by simpa only [hp α, hq α] using hα.2⟩

private lemma real_add_le_mul {n : ℕ → ℝ} (c : ℝ) (hc : 0 ≤ c)
    (htend : Filter.Tendsto n Filter.atTop Filter.atTop) :
    ∀ᶠ α in Filter.atTop, 0 ≤ n α ∧ n α + c ≤ (1 + c) * n α := by
  filter_upwards [htend (Filter.mem_atTop (1 : ℝ))] with α hn; dsimp at hn
  exact ⟨by linarith, by nlinarith⟩

private lemma quasi_poly_isBigO_of_terms {ξ : ℝ} (A B : ℝ) (d : ℕ) (hξ : 0 < ξ) (hB : 0 < B)
    (hd : 2 ≤ d) (hpow : ξ ^ d = A / B) {p q n : ℕ → ℝ}
    (happrox : ∀ᶠ α in Filter.atTop, 1 ≤ q α ∧ |ξ - p α / q α| < 1 / (q α) ^ 2)
    {Cq : ℝ} (hqn : ∀ᶠ α in Filter.atTop, 0 ≤ n α ∧ q α ≤ Cq * n α)
    (s : ℝ) (terms : List (ℝ × ℕ × ℕ)) (hdeg : ∀ t ∈ terms, t.2.1 + t.2.2 ≤ d - 2)
    (f : ℕ → ℝ) (hf : ∀ α, f α = s * (B * (p α) ^ d - A * (q α) ^ d) +
      (terms.map fun t ↦ t.1 * (p α) ^ t.2.1 * (q α) ^ t.2.2).sum) :
    f =O[Filter.atTop] (fun α ↦ (n α) ^ (d - 2)) := by
  set C := (|s| * (B * (d * (ξ + 1) ^ (d - 1))) +
    (terms.map fun t ↦ |t.1| * (ξ + 1) ^ t.2.1).sum) * Cq ^ (d - 2)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [happrox, hqn] with α ⟨hq1, ha⟩ ⟨hn0, hq_le⟩
  have hbd := diophantine_pow_sub_bound hξ hB hd hpow hq1 ha
  have hts := list_terms_abs_le (by linarith : 0 ≤ ξ + 1) hbd.1 hq1 (d - 2) terms hdeg
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hn0 _), hf α]
  have hq_pow : (q α) ^ (d - 2) ≤ Cq ^ (d - 2) * (n α) ^ (d - 2) :=
    (pow_le_pow_left₀ (by linarith) hq_le _).trans_eq (mul_pow _ _ _)
  have hsum_nn : 0 ≤ (terms.map fun t ↦ |t.1| * (ξ + 1) ^ t.2.1).sum :=
    List.sum_nonneg fun x hx ↦ by
      simp only [List.mem_map] at hx; rcases hx with ⟨t, _, rfl⟩; positivity
  calc |s * (B * (p α) ^ d - A * (q α) ^ d) + _|
      ≤ |s| * |B * (p α) ^ d - A * (q α) ^ d| +
        |(terms.map fun t ↦ t.1 * (p α) ^ t.2.1 * (q α) ^ t.2.2).sum| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ (|s| * (B * ((d : ℝ) * (ξ + 1) ^ (d - 1))) +
        (terms.map fun t ↦ |t.1| * (ξ + 1) ^ t.2.1).sum) * (q α) ^ (d - 2) := by
        linarith [mul_le_mul_of_nonneg_left hbd.2 (abs_nonneg s)]
    _ ≤ C * (n α) ^ (d - 2) := by
        dsimp [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_pow (by positivity)

private lemma rpow_approx_from_list {ξ : ℝ} (A B deg : ℕ) (hξ : 0 ≤ ξ) (hB : 0 < B)
    (hpow : ξ ^ deg = (A : ℝ) / B) (pairs : List (ℕ × ℕ))
    (hok : pairs.all (fun pq ↦ decide (1 ≤ pq.2 ∧ 1 ≤ pq.1 * pq.2 ∧
      B * (pq.1 * pq.2 - 1) ^ deg < A * (pq.2 ^ 2) ^ deg ∧
      A * (pq.2 ^ 2) ^ deg < B * (pq.1 * pq.2 + 1) ^ deg)) = true := by decide) :
    ∀ pq ∈ pairs, IsDiophantineApprox ξ (pq.1 : ℤ) (pq.2 : ℤ) := by
  intro pq hpq
  rcases of_decide_eq_true ((List.all_eq_true.mp hok) pq hpq) with ⟨hq, hpq_le, hlo, hhi⟩
  have hlt1 : ((pq.1 * pq.2 - 1 : ℕ) : ℝ) / (pq.2 ^ 2 : ℕ) < ξ :=
    lt_of_pow_lt_pow_left₀ deg hξ (by
      rw [hpow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by linarith : (pq.1 * pq.2 - 1) ^ deg * B < A * (pq.2 ^ 2) ^ deg))
  have hlt2 : ξ < ((pq.1 * pq.2 + 1 : ℕ) : ℝ) / (pq.2 ^ 2 : ℕ) :=
    lt_of_pow_lt_pow_left₀ deg (by positivity) (by
      rw [hpow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by linarith : A * (pq.2 ^ 2) ^ deg < (pq.1 * pq.2 + 1) ^ deg * B))
  have hq0 : (pq.2 : ℝ) ≠ 0 := by positivity
  have hsub1 : (pq.1 : ℝ) / pq.2 - 1 / (pq.2 : ℝ) ^ 2 =
      ((pq.1 * pq.2 - 1 : ℕ) : ℝ) / (pq.2 ^ 2 : ℕ) := by
    rw [Nat.cast_sub hpq_le, Nat.cast_mul, Nat.cast_one, Nat.cast_pow]; field_simp
  have hadd1 : (pq.1 : ℝ) / pq.2 + 1 / (pq.2 : ℝ) ^ 2 =
      ((pq.1 * pq.2 + 1 : ℕ) : ℝ) / (pq.2 ^ 2 : ℕ) := by push_cast; field_simp
  simp only [isDiophantineApprox_iff, Int.cast_natCast]
  exact ⟨by exact_mod_cast hq, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Asymptotic `O(n)` quasi-solution bound for `(C3)` along integer Diophantine approximations
to `4 ^ (1 / 3)`. -/
theorem c3_quasi_poly_isBigO {m n : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop,
      IsDiophantineApprox ((4 : ℝ) ^ ((1 : ℝ) / 3)) (2 * m α + 1) (n α + 1))
    (htend : Filter.Tendsto (fun α ↦ (n α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ polyP3 ((n α : ℝ) + 1) (2 * (m α : ℝ) + 1)) =O[Filter.atTop]
      (fun α ↦ (n α : ℝ)) := by
  simpa using quasi_poly_isBigO_of_terms 4 1 3 (Real.rpow_pos_of_pos (by norm_num) _) zero_lt_one
    (by decide) (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    (approx_eventually_real h (fun α ↦ by push_cast; rfl) (fun α ↦ by push_cast; rfl)
      (htend.atTop_add tendsto_const_nhds))
    (real_add_le_mul 1 zero_le_one htend) (-1) [(1, 1, 0), (-4, 0, 1)] (by simp) _ fun α ↦ by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- Binomial `(C3)` quasi-solution bound `= O(n)`. -/
theorem c3_quasi_choose_isBigO {m n : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop,
      IsDiophantineApprox ((4 : ℝ) ^ ((1 : ℝ) / 3)) (2 * m α + 1) (n α + 1))
    (htend : Filter.Tendsto (fun α ↦ (n α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ Ring.choose ((n α : ℝ) + 2) 3 -
      (2 * Ring.choose ((m α : ℝ) + 1) 3 + Ring.choose ((m α : ℝ) + 1) 2)) =O[Filter.atTop]
      (fun α ↦ (n α : ℝ)) := by
  convert (c3_quasi_poly_isBigO h htend).const_mul_left (1 / 24 : ℝ) using 2 with α
  simp only [ringChoose_two, ringChoose_three, polyP3_apply]; ring

/-- Existence of an infinite sequence of integer pairs `(m α, n α)` satisfying `(C3)` mod `O(n)`. -/
theorem c3_exists_infinite_quasi_seq :
    ∃ m n : ℕ → ℕ, StrictMono n ∧
      (∀ α, IsDiophantineApprox ((4 : ℝ) ^ ((1 : ℝ) / 3)) (2 * (m α : ℤ) + 1) ((n α : ℤ) + 1)) ∧
      (fun α ↦ Ring.choose ((n α : ℝ) + 2) 3 -
        (2 * Ring.choose ((m α : ℝ) + 1) 3 + Ring.choose ((m α : ℝ) + 1) 2)) =O[Filter.atTop]
        (fun α ↦ (n α : ℝ)) := by
  obtain ⟨p, q, _, hq_sm, hs⟩ := exists_strictMono_seq irrational_rpow_four_one_third
    (Real.one_lt_rpow (by norm_num) (by norm_num)) (Or.inl rfl) 2
  have hn_sm := strictMono_sub_const hq_sm 1 fun α ↦ by have := (hs α).2.1; omega
  have hda : ∀ α, IsDiophantineApprox ((4 : ℝ) ^ ((1 : ℝ) / 3))
      (2 * (((p α - 1) / 2 : ℕ) : ℤ) + 1) (((q α - 1 : ℕ) : ℤ) + 1) := fun α ↦ by
    have := hs α; rw [show 2 * (((p α - 1) / 2 : ℕ) : ℤ) + 1 = p α by omega,
      show (((q α - 1 : ℕ) : ℤ) + 1) = q α by omega]; exact this.2.2.2.2
  simpa only [Int.cast_natCast] using ⟨fun α ↦ (p α - 1) / 2, fun α ↦ q α - 1, hn_sm, hda,
    c3_quasi_choose_isBigO (Filter.Eventually.of_forall hda)
      (by simpa only [Int.cast_natCast] using strictMono_tendsto_atTop_real hn_sm)⟩

/-- Verification of the integer `(C3)` Diophantine approximation table. -/
theorem c3_int_table_approx :
    ∀ p ∈ ([(10, 12), (14, 17), (114, 143), (391, 492), (1903, 2397), (2407, 3032),
      (74098, 93357)] : List (ℕ × ℕ)),
      IsDiophantineApprox ((4 : ℝ) ^ ((1 : ℝ) / 3)) (2 * (p.1 : ℤ) - 1) (p.2 : ℤ) := by
  have h := rpow_approx_from_list (ξ := (4 : ℝ) ^ ((1 : ℝ) / 3)) 4 1 3 (by positivity)
    (by decide) (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    ([(10, 12), (14, 17), (114, 143), (391, 492), (1903, 2397), (2407, 3032), (74098, 93357)].map
      fun p ↦ (2 * p.1 - 1, p.2))
  intro p hp
  have hp1 : 1 ≤ p.1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hda := h (2 * p.1 - 1, p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rwa [show ((2 * p.1 - 1 : ℕ) : ℤ) = 2 * (p.1 : ℤ) - 1 by omega] at hda

/-- Half-integer `(C3)` quasi-solution bound `= O(n)`. -/
theorem c3_half_quasi_poly_isBigO {p n : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop,
      IsDiophantineApprox ((2 : ℝ) ^ ((1 : ℝ) / 3)) (n α + 1) (p α))
    (htend : Filter.Tendsto (fun α ↦ (p α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ polyP3 ((n α : ℝ) + 1) (2 * (p α : ℝ))) =O[Filter.atTop]
      (fun α ↦ (n α : ℝ)) := by
  set ξ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3); have hξ : 0 < ξ := Real.rpow_pos_of_pos (by norm_num) _
  have happrox := approx_eventually_real h (fun α ↦ by push_cast; rfl) (fun _ ↦ rfl) htend
  simpa using quasi_poly_isBigO_of_terms 2 1 3 hξ zero_lt_one (by decide)
    (by dsimp [ξ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num) happrox
    (diophantine_linear_bound hξ zero_lt_one (b := 1) htend (by simpa only [one_mul] using happrox))
    4 [(-4, 1, 0), (2, 0, 1)] (by simp) _ fun α ↦ by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- Half-integer `(C3)` binomial quasi-solution bound `= O(n)`. -/
theorem c3_half_quasi_choose_isBigO {p n : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop,
      IsDiophantineApprox ((2 : ℝ) ^ ((1 : ℝ) / 3)) (n α + 1) (p α))
    (htend : Filter.Tendsto (fun α ↦ (p α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ Ring.choose ((n α : ℝ) + 2) 3 -
      (2 * Ring.choose ((p α : ℝ) + 1 / 2) 3 + Ring.choose ((p α : ℝ) + 1 / 2) 2)) =O[Filter.atTop]
      (fun α ↦ (n α : ℝ)) := by
  convert (c3_half_quasi_poly_isBigO h htend).const_mul_left (1 / 24 : ℝ) using 2 with α
  simp only [ringChoose_two, ringChoose_three, polyP3_apply]; ring

/-- Existence of an infinite sequence for half-integer `(C3)` mod `O(n)`. -/
theorem c3_half_exists_infinite_quasi_seq :
    ∃ p n : ℕ → ℕ, StrictMono n ∧
      (∀ α, IsDiophantineApprox ((2 : ℝ) ^ ((1 : ℝ) / 3)) ((n α : ℤ) + 1) (p α : ℤ)) ∧
      (fun α ↦ Ring.choose ((n α : ℝ) + 2) 3 -
        (2 * Ring.choose ((p α : ℝ) + 1 / 2) 3 +
          Ring.choose ((p α : ℝ) + 1 / 2) 2)) =O[Filter.atTop] (fun α ↦ (n α : ℝ)) := by
  obtain ⟨P, Q, hp_sm, hq_sm, hs⟩ := exists_strictMono_seq irrational_rpow_two_one_third
    (Real.one_lt_rpow (by norm_num) (by norm_num)) (Or.inl rfl) 2
  have hn_sm := strictMono_sub_const hp_sm 1 fun α ↦ by have := (hs α).1; omega
  have hda : ∀ α, IsDiophantineApprox ((2 : ℝ) ^ ((1 : ℝ) / 3))
      (((P α - 1 : ℕ) : ℤ) + 1) (Q α : ℤ) := fun α ↦ by
    have := hs α; rw [show (((P α - 1 : ℕ) : ℤ) + 1) = P α by omega]; exact this.2.2.2.2
  simpa only [Int.cast_natCast] using ⟨Q, fun α ↦ P α - 1, hn_sm, hda,
    c3_half_quasi_choose_isBigO (Filter.Eventually.of_forall hda)
      (by simpa only [Int.cast_natCast] using strictMono_tendsto_atTop_real hq_sm)⟩

/-- Verification of the half-integer `(C3)` Diophantine approximation table. -/
theorem c3_half_table_approx :
    ∀ p ∈ ([(3, 4), (4, 5), (23, 29), (27, 34), (50, 63), (227, 286)] : List (ℕ × ℕ)),
      IsDiophantineApprox ((2 : ℝ) ^ ((1 : ℝ) / 3)) (p.2 : ℤ) (p.1 : ℤ) := by
  have h := rpow_approx_from_list (ξ := (2 : ℝ) ^ ((1 : ℝ) / 3)) 2 1 3 (by positivity)
    (by decide) (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    ([(3, 4), (4, 5), (23, 29), (27, 34), (50, 63), (227, 286)].map fun p ↦ (p.2, p.1))
  exact fun p hp ↦ h (p.2, p.1) (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- Asymptotic `O(n ^ 2)` quasi-solution bound for `(C4)` (integer and half-integer `m`). -/
theorem c4_quasi_poly_isBigO {m n : ℕ → ℝ}
    (h : ∀ᶠ α in Filter.atTop, 1 ≤ m α + 1 ∧
      |((2 : ℝ) ^ ((5 : ℝ) / 4)) - (2 * n α + 3) / (m α + 1)| < 1 / (m α + 1) ^ 2)
    (htend : Filter.Tendsto (fun α ↦ m α + 1) Filter.atTop Filter.atTop) :
    (fun α ↦ polyP4 (2 * n α + 3) (m α + 1)) =O[Filter.atTop] (fun α ↦ (n α) ^ 2) := by
  set ξ : ℝ := (2 : ℝ) ^ ((5 : ℝ) / 4); have hξ : 0 < ξ := Real.rpow_pos_of_pos (by norm_num) _
  simpa using quasi_poly_isBigO_of_terms 32 1 4 hξ zero_lt_one (by decide)
    (by dsimp [ξ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num) h
    (diophantine_linear_bound hξ zero_lt_two htend h) 1 [(32, 0, 2), (-10, 2, 0), (9, 0, 0)]
    (by simp) _ fun α ↦ by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- Binomial `(C4)` quasi-solution bound `= O(n ^ 2)`. -/
theorem c4_quasi_choose_isBigO {m n : ℕ → ℝ}
    (h : ∀ᶠ α in Filter.atTop, 1 ≤ m α + 1 ∧
      |((2 : ℝ) ^ ((5 : ℝ) / 4)) - (2 * n α + 3) / (m α + 1)| < 1 / (m α + 1) ^ 2)
    (htend : Filter.Tendsto (fun α ↦ m α + 1) Filter.atTop Filter.atTop) :
    (fun α ↦ Ring.choose (n α + 3) 4 -
      (2 * Ring.choose (m α + 2) 4 + Ring.choose (m α + 2) 3)) =O[Filter.atTop]
      (fun α ↦ (n α) ^ 2) := by
  convert (c4_quasi_poly_isBigO h htend).const_mul_left (1 / 384 : ℝ) using 2 with α
  simp only [ringChoose_three, ringChoose_four, polyP4_apply]; ring

/-- Existence of an infinite integer sequence for `(C4)` mod `O(n ^ 2)`. -/
theorem c4_exists_infinite_quasi_seq :
    ∃ m n : ℕ → ℕ, StrictMono n ∧
      (∀ α, IsDiophantineApprox ((2 : ℝ) ^ ((5 : ℝ) / 4)) (2 * (n α : ℤ) + 3) ((m α : ℤ) + 1)) ∧
      (fun α ↦ Ring.choose ((n α : ℝ) + 3) 4 -
        (2 * Ring.choose ((m α : ℝ) + 2) 4 + Ring.choose ((m α : ℝ) + 2) 3)) =O[Filter.atTop]
        (fun α ↦ (n α : ℝ) ^ 2) := by
  obtain ⟨P, Q, hp_sm, hq_sm, hs⟩ := exists_strictMono_seq irrational_rpow_two_five_fourths
    (Real.one_lt_rpow (by norm_num) (by norm_num)) (Or.inl rfl) 3
  have hn_sm := strictMono_sub_div_two hp_sm 3 (fun α ↦ (hs α).1) (fun α ↦ (hs α).2.2.1)
  have hQ_eq : ∀ α, (((Q α - 1 : ℕ) : ℝ) + 1) = (Q α : ℝ) := fun α ↦ by
    have := (hs α).2.1; rw [Nat.cast_sub (by omega)]; norm_num
  have hda : ∀ α, IsDiophantineApprox ((2 : ℝ) ^ ((5 : ℝ) / 4))
      (2 * (((P α - 3) / 2 : ℕ) : ℤ) + 3) (((Q α - 1 : ℕ) : ℤ) + 1) := fun α ↦ by
    have := hs α; rw [show 2 * (((P α - 3) / 2 : ℕ) : ℤ) + 3 = P α by omega,
      show (((Q α - 1 : ℕ) : ℤ) + 1) = Q α by omega]; exact this.2.2.2.2
  refine ⟨fun α ↦ Q α - 1, fun α ↦ (P α - 3) / 2, hn_sm, hda, c4_quasi_choose_isBigO
    (Filter.Eventually.of_forall fun α ↦ ?_)
    (by simp_rw [hQ_eq]; exact strictMono_tendsto_atTop_real hq_sm)⟩
  have ha := (isDiophantineApprox_iff _ _ _).mp (hs α).2.2.2.2
  rw [show 2 * (((P α - 3) / 2 : ℕ) : ℝ) + 3 = P α by
    rw [nat_sub_div2_real (hs α).1 (hs α).2.2.1]; ring, hQ_eq α]
  exact ⟨by exact_mod_cast (by have := (hs α).2.1; omega : 1 ≤ Q α),
    by simpa only [Int.cast_natCast] using ha.2⟩

/-- Asymptotic `O(n ^ 3)` quasi-solution bound for `(C5)` (integer and half-integer `m`). -/
theorem c5_quasi_poly_isBigO {p n : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop,
      IsDiophantineApprox ((2 : ℝ) ^ ((4 : ℝ) / 5)) (p α) (n α + 2))
    (htend : Filter.Tendsto (fun α ↦ (n α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ polyP5 ((n α : ℝ) + 2) (p α : ℝ)) =O[Filter.atTop] (fun α ↦ (n α : ℝ) ^ 3) := by
  simpa using quasi_poly_isBigO_of_terms 16 1 5 (Real.rpow_pos_of_pos (by norm_num) _) zero_lt_one
    (by decide) (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    (approx_eventually_real h (fun _ ↦ rfl) (fun α ↦ by push_cast; rfl)
      (htend.atTop_add tendsto_const_nhds))
    (real_add_le_mul 2 (by norm_num) htend) (-1) [(10, 3, 0), (-80, 0, 3), (64, 0, 1), (-9, 1, 0)]
    (by simp) _ fun α ↦ by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- Binomial `(C5)` quasi-solution bound `= O(n ^ 3)`. -/
theorem c5_quasi_choose_isBigO {p n : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop,
      IsDiophantineApprox ((2 : ℝ) ^ ((4 : ℝ) / 5)) (p α) (n α + 2))
    (htend : Filter.Tendsto (fun α ↦ (n α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ Ring.choose ((n α : ℝ) + 4) 5 -
      (2 * Ring.choose ((((p α : ℝ) - 3) / 2) + 3) 5 +
        Ring.choose ((((p α : ℝ) - 3) / 2) + 3) 4)) =O[Filter.atTop]
      (fun α ↦ (n α : ℝ) ^ 3) := by
  convert (c5_quasi_poly_isBigO h htend).const_mul_left (1 / 1920 : ℝ) using 2 with α
  simp only [ringChoose_four, ringChoose_five, polyP5_apply]; ring

/-- Existence of an infinite integer sequence for `(C5)` mod `O(n ^ 3)`. -/
theorem c5_exists_infinite_quasi_seq :
    ∃ m n : ℕ → ℕ, StrictMono n ∧
      (∀ α, IsDiophantineApprox ((2 : ℝ) ^ ((4 : ℝ) / 5)) (2 * (m α : ℤ) + 3) ((n α : ℤ) + 2)) ∧
      (fun α ↦ Ring.choose ((n α : ℝ) + 4) 5 -
        (2 * Ring.choose ((m α : ℝ) + 3) 5 + Ring.choose ((m α : ℝ) + 3) 4)) =O[Filter.atTop]
        (fun α ↦ (n α : ℝ) ^ 3) := by
  obtain ⟨P, Q, _, hq_sm, hs⟩ := exists_strictMono_seq irrational_rpow_two_four_fifths
    (Real.one_lt_rpow (by norm_num) (by norm_num)) (Or.inl rfl) 3
  have hn_sm := strictMono_sub_const hq_sm 2 fun α ↦ by have := (hs α).2.1; omega
  have hda : ∀ α, IsDiophantineApprox ((2 : ℝ) ^ ((4 : ℝ) / 5))
      (2 * (((P α - 3) / 2 : ℕ) : ℤ) + 3) (((Q α - 2 : ℕ) : ℤ) + 2) := fun α ↦ by
    have := hs α; rw [show 2 * (((P α - 3) / 2 : ℕ) : ℤ) + 3 = P α by omega,
      show (((Q α - 2 : ℕ) : ℤ) + 2) = Q α by omega]; exact this.2.2.2.2
  have hO := c5_quasi_choose_isBigO (Filter.Eventually.of_forall hda)
    (by simpa only [Int.cast_natCast] using strictMono_tendsto_atTop_real hn_sm)
  refine ⟨fun α ↦ (P α - 3) / 2, fun α ↦ Q α - 2, hn_sm, hda, ?_⟩
  exact hO.congr'
    (Filter.Eventually.of_forall fun α ↦ by
      simp only [ringChoose_four, ringChoose_five, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast]
      ring)
    (Filter.Eventually.of_forall fun α ↦ by simp only [Int.cast_natCast])

/-- Asymptotic `O(n ^ 4)` quasi-solution bound for `(C6)` (integer and half-integer `m`). -/
theorem c6_quasi_poly_isBigO {q n : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop,
      IsDiophantineApprox ((2 : ℝ) ^ ((1 : ℝ) / 6)) (2 * n α + 5) (q α))
    (htend : Filter.Tendsto (fun α ↦ (q α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ polyP6 (2 * (n α : ℝ) + 5) (q α : ℝ)) =O[Filter.atTop]
      (fun α ↦ (n α : ℝ) ^ 4) := by
  set ξ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 6); have hξ : 0 < ξ := Real.rpow_pos_of_pos (by norm_num) _
  have happrox := approx_eventually_real h (fun α ↦ by push_cast; rfl) (fun _ ↦ rfl) htend
  simpa using quasi_poly_isBigO_of_terms 2 1 6 hξ zero_lt_one (by decide)
    (by dsimp [ξ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num) happrox
    (diophantine_linear_bound hξ zero_lt_two htend happrox) 1
    [(-35, 4, 0), (40, 0, 4), (259, 2, 0), (-128, 0, 2), (-225, 0, 0)] (by simp) _ fun α ↦ by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- Binomial `(C6)` quasi-solution bound `= O(n ^ 4)`. -/
theorem c6_quasi_choose_isBigO {q n : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop,
      IsDiophantineApprox ((2 : ℝ) ^ ((1 : ℝ) / 6)) (2 * n α + 5) (q α))
    (htend : Filter.Tendsto (fun α ↦ (q α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ Ring.choose ((n α : ℝ) + 5) 6 -
      (2 * Ring.choose ((((q α : ℝ) - 4) / 2) + 4) 6 +
        Ring.choose ((((q α : ℝ) - 4) / 2) + 4) 5)) =O[Filter.atTop]
      (fun α ↦ (n α : ℝ) ^ 4) := by
  convert (c6_quasi_poly_isBigO h htend).const_mul_left (1 / 46080 : ℝ) using 2 with α
  simp only [ringChoose_five, ringChoose_six, polyP6_apply]; ring

/-- Existence of an infinite integer sequence for `(C6)` mod `O(n ^ 4)`. -/
theorem c6_exists_infinite_quasi_seq :
    ∃ m n : ℕ → ℕ, StrictMono n ∧
      (∀ α, IsDiophantineApprox ((2 : ℝ) ^ ((1 : ℝ) / 6)) (2 * (n α : ℤ) + 5) (2 * (m α : ℤ) + 4)) ∧
      (fun α ↦ Ring.choose ((n α : ℝ) + 5) 6 -
        (2 * Ring.choose ((m α : ℝ) + 4) 6 + Ring.choose ((m α : ℝ) + 4) 5)) =O[Filter.atTop]
        (fun α ↦ (n α : ℝ) ^ 4) := by
  obtain ⟨P, Q, hp_sm, hq_sm, hs⟩ := exists_strictMono_seq irrational_rpow_two_one_sixth
    (Real.one_lt_rpow (by norm_num) (by norm_num)) (Or.inl rfl) 5
  have hn_sm := strictMono_sub_div_two hp_sm 5 (fun α ↦ (hs α).1) (fun α ↦ (hs α).2.2.1)
  have hm_sm := strictMono_sub_div_two hq_sm 4 (fun α ↦ by have := (hs α).2.1; omega)
    (fun α ↦ (hs α).2.2.2.1)
  have hda : ∀ α, IsDiophantineApprox ((2 : ℝ) ^ ((1 : ℝ) / 6))
      (2 * (((P α - 5) / 2 : ℕ) : ℤ) + 5) (2 * (((Q α - 4) / 2 : ℕ) : ℤ) + 4) := fun α ↦ by
    have := hs α; rw [show 2 * (((P α - 5) / 2 : ℕ) : ℤ) + 5 = P α by omega,
      show 2 * (((Q α - 4) / 2 : ℕ) : ℤ) + 4 = Q α by omega]; exact this.2.2.2.2
  have hqt : Filter.Tendsto (fun α ↦ ((2 * (((Q α - 4) / 2 : ℕ) : ℤ) + 4 : ℤ) : ℝ))
      Filter.atTop Filter.atTop := by
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
      (strictMono_tendsto_atTop_real hm_sm).const_mul_atTop zero_lt_two |>.atTop_add
        tendsto_const_nhds
  have hO := c6_quasi_choose_isBigO (Filter.Eventually.of_forall hda) hqt
  refine ⟨fun α ↦ (Q α - 4) / 2, fun α ↦ (P α - 5) / 2, hn_sm, hda, ?_⟩
  exact hO.congr'
    (Filter.Eventually.of_forall fun α ↦ by
      simp only [ringChoose_five, ringChoose_six, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast]
      ring)
    (Filter.Eventually.of_forall fun α ↦ by simp only [Int.cast_natCast])

/-- Asymptotic `O(n ^ 4)` quasi-solution bound for the third quartile `(Q36)`. -/
theorem q36_quasi_four_twelve_isBigO {k n : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop,
      IsDiophantineApprox ((4 / 3 : ℝ) ^ ((1 : ℝ) / 6)) (2 * n α + 5) (2 * k α - 3))
    (htend : Filter.Tendsto (fun α ↦ (k α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ (3 * (2 * (n α : ℝ) + 5) ^ 6 - 105 * (2 * (n α : ℝ) + 5) ^ 4 +
        777 * (2 * (n α : ℝ) + 5) ^ 2) -
      (4 * (2 * (k α : ℝ) - 3) ^ 6 - 95 * (2 * (k α : ℝ) - 3) ^ 4 -
        60 * (2 * (k α : ℝ) - 3) ^ 3 + (1939 / 4 : ℝ) * (2 * (k α : ℝ) - 3) ^ 2 +
        (1500 / 4 : ℝ) * (2 * (k α : ℝ) - 3) + 6075 / 16)) =O[Filter.atTop]
      (fun α ↦ (n α : ℝ) ^ 4) := by
  set ξ : ℝ := (4 / 3 : ℝ) ^ ((1 : ℝ) / 6); have hξ : 0 < ξ := Real.rpow_pos_of_pos (by norm_num) _
  have hq_tend : Filter.Tendsto (fun α ↦ 2 * (k α : ℝ) - 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      let ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend (Filter.mem_atTop ((b + 3) / 2)))
      ⟨N, fun α hα ↦ by have := hN α hα; dsimp at this; linarith⟩
  have happrox := approx_eventually_real h (fun α ↦ by push_cast; rfl)
    (fun α ↦ by push_cast; rfl) hq_tend
  simpa using quasi_poly_isBigO_of_terms 4 3 6 hξ (by norm_num) (by decide)
    (by dsimp [ξ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num) happrox
    (diophantine_linear_bound hξ zero_lt_two hq_tend happrox) 1
    [(-105, 4, 0), (777, 2, 0), (95, 0, 4), (60, 0, 3), (-1939 / 4, 0, 2), (-1500 / 4, 0, 1),
      (-6075 / 16, 0, 0)] (by simp) _ fun α ↦ by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- Binomial `(Q36)` quasi-solution bound `= O(n ^ 4)`. -/
theorem q36_quasi_choose_isBigO {k n : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop,
      IsDiophantineApprox ((4 / 3 : ℝ) ^ ((1 : ℝ) / 6)) (2 * n α + 5) (2 * k α - 3))
    (htend : Filter.Tendsto (fun α ↦ (k α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ Ring.choose ((n α : ℝ) + 5) 6 -
      ((4 / 3 : ℝ) * Ring.choose ((k α : ℝ) - 15 / 4 + 4) 6 +
        Ring.choose ((k α : ℝ) - 15 / 4 + 4) 5)) =O[Filter.atTop]
      (fun α ↦ (n α : ℝ) ^ 4) := by
  convert (q36_quasi_four_twelve_isBigO h htend).const_mul_left (1 / 138240 : ℝ) using 2 with α
  simp only [ringChoose_five, ringChoose_six]; ring

/-- Existence of an infinite sequence for `(Q36)` mod `O(n ^ 4)`. -/
theorem q36_exists_infinite_quasi_seq :
    ∃ n k : ℕ → ℕ, StrictMono n ∧
      (∀ α, 4 ≤ k α ∧
        IsDiophantineApprox ((4 / 3 : ℝ) ^ ((1 : ℝ) / 6)) (2 * (n α : ℤ) + 5)
          (2 * (k α : ℤ) - 3)) ∧
      (fun α ↦ Ring.choose ((n α : ℝ) + 5) 6 -
        ((4 / 3 : ℝ) * Ring.choose ((k α : ℝ) - 15 / 4 + 4) 6 +
          Ring.choose ((k α : ℝ) - 15 / 4 + 4) 5)) =O[Filter.atTop]
        (fun α ↦ (n α : ℝ) ^ 4) := by
  obtain ⟨P, Q, hp_sm, hq_sm, hs⟩ := exists_strictMono_seq irrational_rpow_four_thirds_one_sixth
    (Real.one_lt_rpow (by norm_num) (by norm_num)) (Or.inr rfl) 5
  have hn_sm := strictMono_sub_div_two hp_sm 5 (fun α ↦ (hs α).1) (fun α ↦ (hs α).2.2.1)
  have hk_sm : StrictMono fun α ↦ (Q α + 3) / 2 := strictMono_nat_of_lt_succ fun α ↦ by
    have := (hs α).2.2.2.1; have := (hs (α + 1)).2.2.2.1; have := hq_sm (by omega : α < α + 1)
    omega
  have hda : ∀ α, 4 ≤ (Q α + 3) / 2 ∧ IsDiophantineApprox ((4 / 3 : ℝ) ^ ((1 : ℝ) / 6))
        (2 * (((P α - 5) / 2 : ℕ) : ℤ) + 5) (2 * (((Q α + 3) / 2 : ℕ) : ℤ) - 3) := fun α ↦ by
    have := hs α; refine ⟨by omega, ?_⟩
    rw [show 2 * (((P α - 5) / 2 : ℕ) : ℤ) + 5 = P α by omega,
      show 2 * (((Q α + 3) / 2 : ℕ) : ℤ) - 3 = Q α by omega]; exact this.2.2.2.2
  simpa only [Int.cast_natCast] using ⟨fun α ↦ (P α - 5) / 2, fun α ↦ (Q α + 3) / 2, hn_sm, hda,
    q36_quasi_choose_isBigO (Filter.Eventually.of_forall fun α ↦ (hda α).2)
      (by simpa only [Int.cast_natCast] using strictMono_tendsto_atTop_real hk_sm)⟩

/-! ### Section 5: Modular Arithmetic Reductions (`ZMod 3`, `ZMod 5`, `ZMod 7`) -/

/-- `(C3)` reduced modulo `3`: `4(x^3 - x) = y^3 - y` holds for all `x, y : ZMod 3`. -/
theorem c3_mod3_all (x y : ZMod 3) : polyP3 x y = 0 := by
  simp only [polyP3_apply]; revert x y; decide

/-- Exact classification of `(C4)` modulo `5` (`ZMod 5`): zero iff `(x = 0 ∧ y ∈ {2, 3})` or
`(x ≠ 0 ∧ y ∈ {0, 1, 4})`; when `x, y ≠ 0`, `polyP4 x y = 0 ↔ 32 * y ^ 2 - 10 * x ^ 2 = 2`. -/
theorem c4_mod5_classification (x y : ZMod 5) :
    (polyP4 x y = 0 ↔ (x = 0 ∧ (y = 2 ∨ y = 3)) ∨ (x ≠ 0 ∧ (y = 0 ∨ y = 1 ∨ y = 4))) ∧
      (x ≠ 0 → y ≠ 0 → (polyP4 x y = 0 ↔ 32 * y ^ 2 - 10 * x ^ 2 = 2)) := by
  simp only [polyP4_apply]; revert x y; decide

/-- Identity check over `ZMod 3`: `polyP4 x y = 0` holds identically in `ZMod 3`. -/
theorem c4_mod3_typo_all (x y : ZMod 3) : polyP4 x y = 0 := by
  simp only [polyP4_apply]; revert x y; decide

/-- `(C5)` reduced modulo `5`: holds for all `x, y : ZMod 5`. -/
theorem c5_mod5_all (x y : ZMod 5) : polyP5 x y = 0 := by
  simp only [polyP5_apply]; revert x y; decide

/-- Exact classification of `(C6)` modulo `7` (`ZMod 7`). -/
theorem c6_mod7_classification (x y : ZMod 7) :
    (polyP6 x y = 0 ↔
        (x = 0 ∧ (y = 1 ∨ y = 6)) ∨ (x ≠ 0 ∧ (y = 0 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5))) ∧
      (x ≠ 0 → y ≠ 0 → (polyP6 x y = 0 ↔ 40 * y ^ 4 - 128 * y ^ 2 - 226 = 0)) ∧
      (x ≠ 0 → polyP6 x 0 = x ^ 6 - 1) ∧
      (polyP6 0 y = -(2 * y ^ 6 - 40 * y ^ 4 + 128 * y ^ 2 + 225)) := by
  simp only [polyP6_apply]; revert x y; decide

/-! ### Section 6: Asymmetric Pascal Triangle -/

/-- Asymmetric Pascal bound at order `2`: with `b = a * 2 ^ (-1 / 2)`, along `(c2M α, c2N α)` we
have `asymChoose a (n + 1) 2 - (2 * asymChoose b m 2 + m + b) = O(1)`. -/
theorem prop5_1_c2 (a : ℝ) :
    (fun α ↦ asymChoose a ((c2N α : ℝ) + 1) 2 -
      (2 * asymChoose (a * (2 : ℝ) ^ (-(1 : ℝ) / 2)) (c2M α : ℝ) 2 +
        (c2M α : ℝ) + a * (2 : ℝ) ^ (-(1 : ℝ) / 2))) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) := by
  set b : ℝ := a * (2 : ℝ) ^ (-(1 : ℝ) / 2)
  have hb_eq : 2 * b = a * Real.sqrt 8 / 2 := by
    have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hinv : (2 : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
      rw [neg_div, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    dsimp [b]; rw [hs8, hinv]; field_simp
    linear_combination -a * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine Asymptotics.IsBigO.of_bound (|a| + |b|) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with α hα
  have hc2 := (isEqC2_iff (c2M α : ℝ) (c2N α : ℝ)).mp (isEqC2_c2Pair α)
  simp only [ringChoose_two] at hc2
  have hda := (isDiophantineApprox_iff _ _ _).mp (c2_diophantine_approx hα)
  have hm_pos : (0 : ℝ) < c2M α := by exact_mod_cast hda.1
  have hm_ge : (1 : ℝ) ≤ c2M α := by exact_mod_cast (hda.1 : (1 : ℤ) ≤ c2M α)
  set err : ℝ := (Real.sqrt 8 - (2 * (c2N α : ℝ) + 1) / (c2M α : ℝ)) * (c2M α : ℝ)
  have hdiff : asymChoose a ((c2N α : ℝ) + 1) 2 -
      (2 * asymChoose b (c2M α : ℝ) 2 + (c2M α : ℝ) + b) = -(a / 2) * err - a / 2 + b := by
    have h1 : asymChoose a ((c2N α : ℝ) + 1) 2 -
        (2 * asymChoose b (c2M α : ℝ) 2 + (c2M α : ℝ) + b) =
        a * (c2N α : ℝ) - 2 * b * (c2M α : ℝ) + b := by
      simp only [asymChoose_two]; linear_combination hc2
    dsimp [err]; rw [h1, hb_eq]; field_simp [hm_pos.ne']; ring
  have herr : |err| ≤ 1 := by
    have ha' : |Real.sqrt 8 - (2 * (c2N α : ℝ) + 1) / (c2M α : ℝ)| < 1 / (c2M α : ℝ) ^ 2 := by
      push_cast at hda; exact hda.2
    rw [abs_mul, abs_of_pos hm_pos]
    calc |Real.sqrt 8 - (2 * (c2N α : ℝ) + 1) / (c2M α : ℝ)| * (c2M α : ℝ)
        ≤ (1 / (c2M α : ℝ) ^ 2) * (c2M α : ℝ) := by gcongr
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith
  rw [Real.norm_eq_abs, norm_one, mul_one, hdiff]
  have h1 : |-(a / 2) * err| ≤ |a| / 2 := by
    rw [abs_mul, abs_neg, abs_div, abs_two]; exact mul_le_of_le_one_right (by positivity) herr
  linarith [abs_add_le (-(a / 2) * err - a / 2) b, abs_sub (-(a / 2) * err) (a / 2),
    show |a / 2| = |a| / 2 by rw [abs_div, abs_two]]

/-- Asymmetric Pascal bound at order `3`: with `b = a * 2 ^ (-1 / 3)`, along any sequence
`(p α, q α)` approximating `4 ^ (1 / 3)` (covering integer and half-integer `m = (p + 1) / 2`)
with `q α → ∞`, we have `asymChoose a (q + 1) 3 - (2 * asymChoose b m 3 + asymChoose b m 2) = O(q)`.
-/
theorem prop5_1_c3 (a : ℝ) {p q : ℕ → ℤ}
    (h : ∀ᶠ α in Filter.atTop, IsDiophantineApprox ((4 : ℝ) ^ ((1 : ℝ) / 3)) (p α) (q α))
    (htend : Filter.Tendsto (fun α ↦ (q α : ℝ)) Filter.atTop Filter.atTop) :
    (fun α ↦ asymChoose a ((q α : ℝ) + 1) 3 -
      (2 * asymChoose (a * (2 : ℝ) ^ (-(1 : ℝ) / 3)) (((p α : ℝ) + 1) / 2) 3 +
        asymChoose (a * (2 : ℝ) ^ (-(1 : ℝ) / 3)) (((p α : ℝ) + 1) / 2) 2)) =O[Filter.atTop]
      (fun α ↦ (q α : ℝ)) := by
  set b : ℝ := a * (2 : ℝ) ^ (-(1 : ℝ) / 3); set ξ : ℝ := (4 : ℝ) ^ ((1 : ℝ) / 3)
  have hξ : 0 < ξ := Real.rpow_pos_of_pos (by norm_num) _
  have hξ3 : ξ ^ 3 = (4 : ℝ) / 1 := by
    dsimp [ξ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hbξ : (b / 4) * ξ ^ 2 = a / 2 := by
    have h24 : (2 : ℝ) ^ (-(1 : ℝ) / 3) * ξ ^ 2 = 2 := by
      dsimp [ξ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
    dsimp [b]; rw [div_mul_eq_mul_div, mul_assoc, h24]; ring
  refine Asymptotics.IsBigO.of_bound ((1 / 24) * (3 * (ξ + 1) ^ 2 + (ξ + 1) + 4) +
    (|b| / 4) * (2 * ξ + 1) + |a| / 2 + (|b| / 2) * (ξ + 1) + |b| / 4) ?_
  filter_upwards [h, htend (Filter.mem_atTop (1 : ℝ))] with α hα hq1
  dsimp at hq1; rw [isDiophantineApprox_iff] at hα
  have hbd := diophantine_pow_sub_bound hξ zero_lt_one (by decide) hξ3 hq1 hα.2
  norm_num at hbd; have hq_pos : (0 : ℝ) < q α := by linarith
  have hp_q : |(p α : ℝ) - ξ * (q α : ℝ)| ≤ 1 / (q α : ℝ) := by
    rw [show (p α : ℝ) - ξ * q α = q α * (p α / q α - ξ) by field_simp [hq_pos.ne'],
      abs_mul, abs_of_pos hq_pos, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left hα.2.le hq_pos.le).trans_eq (by field_simp)
  have hp_add : |(p α : ℝ) + ξ * (q α : ℝ)| ≤ (2 * ξ + 1) * (q α : ℝ) := by
    have := abs_add_le (p α : ℝ) (ξ * (q α : ℝ))
    rw [abs_of_pos (mul_pos hξ hq_pos)] at this; linarith [hbd.1]
  have hquad : |(a / 2) * (q α : ℝ) ^ 2 - (b / 4) * (p α : ℝ) ^ 2| ≤
      (|b| / 4) * (2 * ξ + 1) * (q α : ℝ) := by
    have hid : (a / 2) * (q α : ℝ) ^ 2 - (b / 4) * (p α : ℝ) ^ 2 =
        -(b / 4) * (((p α : ℝ) - ξ * (q α : ℝ)) * ((p α : ℝ) + ξ * (q α : ℝ))) := by
      linear_combination -(q α : ℝ) ^ 2 * hbξ
    rw [hid, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc (|b| / 4) * (|(p α : ℝ) - ξ * (q α : ℝ)| * |(p α : ℝ) + ξ * (q α : ℝ)|)
        ≤ (|b| / 4) * ((1 / (q α : ℝ)) * ((2 * ξ + 1) * (q α : ℝ))) := by gcongr
      _ ≤ (|b| / 4) * (2 * ξ + 1) * (q α : ℝ) := by
        rw [show (1 / (q α : ℝ)) * ((2 * ξ + 1) * (q α : ℝ)) = 2 * ξ + 1 by field_simp]
        exact le_mul_of_one_le_right (by positivity) hq1
  have hpoly : |4 * (q α : ℝ) ^ 3 - (p α : ℝ) ^ 3 - 4 * (q α : ℝ) + (p α : ℝ)| ≤
      (3 * (ξ + 1) ^ 2 + (ξ + 1) + 4) * (q α : ℝ) := by
    rw [show 4 * (q α : ℝ) ^ 3 - (p α : ℝ) ^ 3 - 4 * (q α : ℝ) + (p α : ℝ) =
      -((p α : ℝ) ^ 3 - 4 * (q α : ℝ) ^ 3) + (-4 * (q α : ℝ) + (p α : ℝ)) by ring]
    have ht1 := abs_add_le (-((p α : ℝ) ^ 3 - 4 * (q α : ℝ) ^ 3)) (-4 * (q α : ℝ) + (p α : ℝ))
    have ht2 := abs_add_le (-4 * (q α : ℝ)) (p α : ℝ)
    rw [abs_neg] at ht1; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hq_pos] at ht2; linarith [hbd.1, hbd.2]
  have hlin : |-(a / 2 * (q α : ℝ)) + ((b / 2) * (p α : ℝ) - b / 4)| ≤
      (|a| / 2 + (|b| / 2) * (ξ + 1) + |b| / 4) * (q α : ℝ) := by
    have h1 : |-(a / 2 * (q α : ℝ))| = (|a| / 2) * (q α : ℝ) := by
      rw [abs_neg, abs_mul, abs_div, abs_two, abs_of_pos hq_pos]
    have h2 : |(b / 2) * (p α : ℝ)| ≤ (|b| / 2) * (ξ + 1) * (q α : ℝ) := by
      rw [abs_mul, abs_div, abs_two]
      exact (mul_le_mul_of_nonneg_left hbd.1 (by positivity)).trans_eq (by ring)
    have h3 : |-(b / 4)| ≤ (|b| / 4) * (q α : ℝ) := by
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact le_mul_of_one_le_right (by positivity) hq1
    have ht1 := abs_add_le (-(a / 2 * (q α : ℝ))) ((b / 2) * (p α : ℝ) - b / 4)
    have ht2 := abs_sub ((b / 2) * (p α : ℝ)) (b / 4); rw [← abs_neg (b / 4)] at ht2; linarith
  set P3 := (1 / 24 : ℝ) * (4 * (q α : ℝ) ^ 3 - (p α : ℝ) ^ 3 - 4 * (q α : ℝ) + (p α : ℝ))
  set Q2 := (a / 2) * (q α : ℝ) ^ 2 - (b / 4) * (p α : ℝ) ^ 2
  set L1 := -(a / 2 * (q α : ℝ)) + ((b / 2) * (p α : ℝ) - b / 4)
  have hmain : asymChoose a ((q α : ℝ) + 1) 3 -
      (2 * asymChoose b (((p α : ℝ) + 1) / 2) 3 + asymChoose b (((p α : ℝ) + 1) / 2) 2) =
      P3 + Q2 + L1 := by dsimp [P3, Q2, L1]; simp only [asymChoose_two, asymChoose_three]; ring
  have ha1 := abs_add_le (P3 + Q2) L1; have ha2 := abs_add_le P3 Q2
  have hP3 : |P3| = (1 / 24 : ℝ) *
      |4 * (q α : ℝ) ^ 3 - (p α : ℝ) ^ 3 - 4 * (q α : ℝ) + (p α : ℝ)| := by
    dsimp [P3]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hq_pos.le, hmain]; linarith

/-! ### Appendix: Continued Fraction Convergents and Algebraic Curves -/

private def natCF : List ℕ → ℕ × ℕ
  | [] => (0, 1) | [a] => (a, 1)
  | a :: b :: t => let pq := natCF (b :: t); (a * pq.1 + pq.2, pq.1)

private def natBounds : List ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | [] => ((0, 1), (1, 1)) | [a] => ((a, 1), (a + 1, 1))
  | a :: b :: t => let r := natBounds (b :: t)
    ((a * r.2.1 + r.2.2, r.2.1), (a * r.1.1 + r.1.2, r.1.1))

private lemma natCF_pos : ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, 1 ≤ x) →
    1 ≤ (natCF l).1 ∧ 1 ≤ (natCF l).2
  | [], h, _ => absurd rfl h
  | [a], _, hall => ⟨hall a (by simp), le_rfl⟩
  | a :: b :: t, _, hall => by
    have ih := natCF_pos (b :: t) (by simp) fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
    have ha := hall a (by simp); dsimp [natCF]; exact ⟨by nlinarith, ih.1⟩

private lemma natBounds_spec : ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, 1 ≤ x) →
    let b := natBounds l
    1 ≤ b.1.2 ∧ 1 ≤ b.2.2 ∧ b.1.2 ≤ b.1.1 ∧ b.2.2 ≤ b.2.1 ∧
      (∀ a t, l = a :: t → a * b.1.2 ≤ b.1.1 ∧ b.2.1 ≤ (a + 1) * b.2.2)
  | [], h, _ => absurd rfl h
  | [a], _, hall => by
    have := hall a (by simp); dsimp [natBounds]
    exact ⟨le_rfl, le_rfl, this, by omega, fun a' t heq ↦ by cases heq; omega⟩
  | a :: b :: t, _, hall => by
    have ih := natBounds_spec (b :: t) (by simp) fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
    have ha := hall a (by simp); rcases ih with ⟨_, _, _, _, _⟩; dsimp [natBounds]
    exact ⟨by omega, by omega, by nlinarith, by nlinarith,
      fun a' t' heq ↦ by cases heq; exact ⟨by nlinarith, by nlinarith⟩⟩

private lemma convergent_eq_natCF_of_natBounds :
    ∀ (l : List ℕ) (ξ : ℝ), l ≠ [] → (∀ x ∈ l, 1 ≤ x) →
      ((natBounds l).1.1 : ℝ) / (natBounds l).1.2 < ξ →
      ξ < ((natBounds l).2.1 : ℝ) / (natBounds l).2.2 →
      ∀ k, k < l.length →
        ξ.convergent k = ((natCF (l.take (k + 1))).1 : ℚ) / (natCF (l.take (k + 1))).2
  | [], _, h, _, _, _, _, _ => absurd rfl h
  | [a], ξ, _, _, hlo, hhi, k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; dsimp [natBounds] at hlo hhi; norm_num at hlo hhi
    simp [Real.convergent_zero, Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩, natCF]
  | a :: b :: t, ξ, _, hall, hlo, hhi, k, hk => by
    have hall' : ∀ x ∈ b :: t, 1 ≤ x := fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
    have hsp := natBounds_spec (a :: b :: t) (by simp) hall
    have hsp' := natBounds_spec (b :: t) (by simp) hall'
    rcases hsp with ⟨hq1, hq2, _, _, ha_bd⟩
    have ha_le : (a : ℝ) < ξ := lt_of_le_of_lt ((le_div_iff₀ (by exact_mod_cast hq1)).mpr
      (by exact_mod_cast (ha_bd a (b :: t) rfl).1)) hlo
    have ha_lt : ξ < (a : ℝ) + 1 := lt_of_lt_of_le hhi ((div_le_iff₀ (by exact_mod_cast hq2)).mpr
      (by exact_mod_cast (ha_bd a (b :: t) rfl).2))
    have hfl : ⌊ξ⌋ = (a : ℤ) := Int.floor_eq_iff.mpr ⟨ha_le.le, by exact_mod_cast ha_lt⟩
    cases k with
    | zero => simp [Real.convergent_zero, hfl, natCF]
    | succ k =>
      have hk' : k < (b :: t).length := by simp only [List.length_cons] at hk ⊢; omega
      have hfr : Int.fract ξ = ξ - a := by rw [Int.fract, hfl, Int.cast_natCast]
      have hfr_pos : 0 < Int.fract ξ := by linarith
      dsimp [natBounds] at hlo hhi
      have hp1 : (0 : ℝ) < (natBounds (b :: t)).1.1 := by exact_mod_cast le_trans hsp'.1 hsp'.2.2.1
      have hp2 : (0 : ℝ) < (natBounds (b :: t)).2.1 := by
        exact_mod_cast le_trans hsp'.2.1 hsp'.2.2.2.1
      have hqb1 : (0 : ℝ) < (natBounds (b :: t)).1.2 := by exact_mod_cast hsp'.1
      have hqb2 : (0 : ℝ) < (natBounds (b :: t)).2.2 := by exact_mod_cast hsp'.2.1
      have hinv1 : ((natBounds (b :: t)).1.1 : ℝ) / (natBounds (b :: t)).1.2 <
          (Int.fract ξ)⁻¹ := by
        have := (lt_div_iff₀ hp1).mp (by push_cast at hhi; exact hhi)
        rw [lt_inv_comm₀ (div_pos hp1 hqb1) hfr_pos, inv_div, hfr, lt_div_iff₀ hp1]; linarith
      have hinv2 : (Int.fract ξ)⁻¹ <
          ((natBounds (b :: t)).2.1 : ℝ) / (natBounds (b :: t)).2.2 := by
        have := (div_lt_iff₀ hp2).mp (by push_cast at hlo; exact hlo)
        rw [inv_lt_comm₀ hfr_pos (div_pos hp2 hqb2), inv_div, hfr, div_lt_iff₀ hp2]; linarith
      have ih := convergent_eq_natCF_of_natBounds (b :: t) (Int.fract ξ)⁻¹ (by simp)
        hall' hinv1 hinv2 k hk'
      rw [Real.convergent_succ, hfl, ih]
      have hc_pos := natCF_pos ((b :: t).take (k + 1)) (by simp) fun x hx ↦
        hall' x (List.mem_of_mem_take hx)
      have hne : ((natCF ((b :: t).take (k + 1))).1 : ℚ) ≠ 0 := (Nat.cast_pos.mpr hc_pos.1).ne'
      change _ = ((natCF (a :: (b :: t).take (k + 1))).1 : ℚ) /
        (natCF (a :: (b :: t).take (k + 1))).2
      rcases htake_eq : (b :: t).take (k + 1) with _ | ⟨b', t'⟩
      · have hnil := List.take_eq_nil_iff.mp htake_eq; simp at hnil
      · rw [natCF, ← htake_eq]; push_cast; rw [inv_div]; field_simp [hne]

private lemma map_convergent_eq_of_zip (ξ : ℝ) (l : List ℕ)
    (hc : ∀ k, k < l.length →
      ξ.convergent k = ((natCF (l.take (k + 1))).1 : ℚ) / (natCF (l.take (k + 1))).2) :
    ∀ (ks : List ℕ) (expected : List (ℕ × ℕ)), ks.length = expected.length →
      (List.zipWith (fun k pq ↦ decide (k < l.length ∧ 0 < pq.2 ∧
        0 < (natCF (l.take (k + 1))).2 ∧
        (natCF (l.take (k + 1))).1 * pq.2 = pq.1 * (natCF (l.take (k + 1))).2))
        ks expected).all id = true →
      ks.map ξ.convergent = expected.map (fun pq ↦ (pq.1 : ℚ) / pq.2)
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | k :: ks, pq :: es, hlen, hchk => by
    simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hchk
    rcases of_decide_eq_true hchk.1 with ⟨hk, hq1, hq2, heq⟩
    have h1' : ξ.convergent k = (pq.1 : ℚ) / pq.2 := by
      rw [hc k hk, div_eq_div_iff (by exact_mod_cast hq2.ne') (by exact_mod_cast hq1.ne')]
      exact_mod_cast heq
    rw [List.map_cons, List.map_cons, h1',
      map_convergent_eq_of_zip ξ l hc ks es (by simpa using hlen) hchk.2]

private lemma rpow_convergents_and_approx {ξ : ℝ} (A B deg : ℕ) (hξ : 0 ≤ ξ) (hB : 0 < B)
    (hpow : ξ ^ deg = (A : ℝ) / B) (l : List ℕ) (ks : List ℕ) (expected : List (ℕ × ℕ))
    (hvalid : (decide (l ≠ [] ∧ ks.length = expected.length) &&
      l.all (fun x ↦ decide (1 ≤ x)) &&
      (let r := natBounds l;
        decide (r.1.1 ^ deg * B < A * r.1.2 ^ deg ∧ A * r.2.2 ^ deg < r.2.1 ^ deg * B)) &&
      (List.zipWith (fun k pq ↦ decide (k < l.length ∧ 0 < pq.2 ∧
        0 < (natCF (l.take (k + 1))).2 ∧
        (natCF (l.take (k + 1))).1 * pq.2 = pq.1 * (natCF (l.take (k + 1))).2))
        ks expected).all id &&
      expected.all (fun pq ↦ decide (1 ≤ pq.2 ∧ 1 ≤ pq.1 * pq.2 ∧
        B * (pq.1 * pq.2 - 1) ^ deg < A * (pq.2 ^ 2) ^ deg ∧
        A * (pq.2 ^ 2) ^ deg < B * (pq.1 * pq.2 + 1) ^ deg))) = true := by decide) :
    ks.map ξ.convergent = expected.map (fun pq ↦ (pq.1 : ℚ) / pq.2) ∧
      ∀ pq ∈ expected, IsDiophantineApprox ξ (pq.1 : ℤ) (pq.2 : ℤ) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨hl, hlen⟩, hall⟩, ⟨h1, h2⟩⟩, hchk⟩, hok⟩
  have hall' : ∀ x ∈ l, 1 ≤ x := fun x hx ↦ of_decide_eq_true ((List.all_eq_true.mp hall) x hx)
  have hsp := natBounds_spec l hl hall'
  have hlo : ((natBounds l).1.1 : ℝ) / (natBounds l).1.2 < ξ :=
    lt_of_pow_lt_pow_left₀ deg hξ (by
      rw [hpow, div_pow, div_lt_div_iff₀ (by exact_mod_cast pow_pos hsp.1 deg) (by positivity)]
      exact_mod_cast h1)
  have hhi : ξ < ((natBounds l).2.1 : ℝ) / (natBounds l).2.2 :=
    lt_of_pow_lt_pow_left₀ deg (by positivity) (by
      rw [hpow, div_pow, div_lt_div_iff₀ (by positivity) (by exact_mod_cast pow_pos hsp.2.1 deg)]
      exact_mod_cast h2)
  exact ⟨map_convergent_eq_of_zip ξ l (convergent_eq_natCF_of_natBounds l ξ hl hall' hlo hhi)
      ks expected hlen (by simpa using hchk),
    rpow_approx_from_list A B deg hξ hB hpow expected (by simpa using hok)⟩

/-- Exact continued fraction convergents and Diophantine approximations for `2 ^ (3 / 2)`. -/
theorem appendix_A1_two_three_halves :
    let x : ℝ := (2 : ℝ) ^ ((3 : ℝ) / 2)
    x.convergent 1 = 3 ∧ x.convergent 3 = 17 / 6 ∧
      x.convergent 5 = 99 / 35 ∧ x.convergent 7 = 577 / 204 ∧
      ∀ p ∈ ([(3, 1), (17, 6), (99, 35), (577, 204)] : List (ℕ × ℕ)),
        IsDiophantineApprox x p.1 p.2 := by
  dsimp only
  have h := rpow_convergents_and_approx (ξ := (2 : ℝ) ^ ((3 : ℝ) / 2)) 8 1 2 (by positivity)
    (by decide) (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    [2, 1, 4, 1, 4, 1, 4, 1] [1, 3, 5, 7] [(3, 1), (17, 6), (99, 35), (577, 204)]
  have hm := h.1; norm_num at hm; exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, h.2⟩

/-- Exact continued fraction convergents `0..12`, Diophantine approximations, and refutation of
`19 / 22` at index `4` (`convergent = 19 / 12`) for `2 ^ (2 / 3)`. -/
theorem appendix_A1_two_two_thirds :
    let x : ℝ := (2 : ℝ) ^ ((2 : ℝ) / 3)
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map x.convergent =
        [1, 2, 3 / 2, 8 / 5, 19 / 12, 27 / 17, 100 / 63, 227 / 143, 781 / 492, 1008 / 635,
          3805 / 2397, 4813 / 3032, 148195 / 93357] ∧
      x.convergent 4 = 19 / 12 ∧ x.convergent 4 ≠ 19 / 22 ∧ ¬ IsDiophantineApprox x 19 22 ∧
      ∀ p ∈ ([(1, 1), (2, 1), (3, 2), (8, 5), (19, 12), (27, 17), (100, 63), (227, 143),
        (781, 492), (1008, 635), (3805, 2397), (4813, 3032), (148195, 93357)] : List (ℕ × ℕ)),
        IsDiophantineApprox x p.1 p.2 := by
  dsimp only
  have h := rpow_convergents_and_approx (ξ := (2 : ℝ) ^ ((2 : ℝ) / 3)) 4 1 3 (by positivity)
    (by decide) (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    [1, 1, 1, 2, 2, 1, 3, 2, 3, 1, 3, 1, 30] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
    [(1, 1), (2, 1), (3, 2), (8, 5), (19, 12), (27, 17), (100, 63), (227, 143), (781, 492),
      (1008, 635), (3805, 2397), (4813, 3032), (148195, 93357)]
  have hc4 : ((2 : ℝ) ^ ((2 : ℝ) / 3)).convergent 4 = 19 / 12 := by
    have := congrArg (fun l : List ℚ ↦ l[4]?) h.1; simpa using this
  have hnot : ¬ IsDiophantineApprox ((2 : ℝ) ^ ((2 : ℝ) / 3)) 19 22 := by
    rw [isDiophantineApprox_iff]; rintro ⟨_, hlt⟩
    have hgt : (1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.one_lt_rpow (by norm_num) (by norm_num)
    rw [abs_of_pos (by linarith)] at hlt; push_cast at hlt; linarith
  exact ⟨by rw [h.1]; norm_num, hc4, by rw [hc4]; norm_num, hnot, h.2⟩

/-- Exact continued fraction convergents `0..6` and Diophantine approximations for `2 ^ (1 / 3)`. -/
theorem appendix_A1_two_one_third :
    let x : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
    [0, 1, 2, 3, 4, 5, 6].map x.convergent =
        [1, 4 / 3, 5 / 4, 29 / 23, 34 / 27, 63 / 50, 286 / 227] ∧
      ∀ p ∈ ([(1, 1), (4, 3), (5, 4), (29, 23), (34, 27), (63, 50), (286, 227)] : List (ℕ × ℕ)),
        IsDiophantineApprox x p.1 p.2 := by
  dsimp only
  have h := rpow_convergents_and_approx (ξ := (2 : ℝ) ^ ((1 : ℝ) / 3)) 2 1 3 (by positivity)
    (by decide) (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    [1, 3, 1, 5, 1, 1, 4] [0, 1, 2, 3, 4, 5, 6]
    [(1, 1), (4, 3), (5, 4), (29, 23), (34, 27), (63, 50), (286, 227)]
  exact ⟨by rw [h.1]; norm_num, h.2⟩

/-- Exact continued fraction convergents `0..7` and Diophantine approximations for `2 ^ (1 / 2)`. -/
theorem appendix_A1_two_one_half :
    let x : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)
    [0, 1, 2, 3, 4, 5, 6, 7].map x.convergent =
        [1, 3 / 2, 7 / 5, 17 / 12, 41 / 29, 99 / 70, 239 / 169, 577 / 408] ∧
      ∀ p ∈ ([(1, 1), (3, 2), (7, 5), (17, 12), (41, 29), (99, 70), (239, 169), (577, 408)] :
        List (ℕ × ℕ)), IsDiophantineApprox x p.1 p.2 := by
  dsimp only
  have h := rpow_convergents_and_approx (ξ := (2 : ℝ) ^ ((1 : ℝ) / 2)) 2 1 2 (by positivity)
    (by decide) (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    [1, 2, 2, 2, 2, 2, 2, 2] [0, 1, 2, 3, 4, 5, 6, 7]
    [(1, 1), (3, 2), (7, 5), (17, 12), (41, 29), (99, 70), (239, 169), (577, 408)]
  exact ⟨by rw [h.1]; norm_num, h.2⟩

/-- Exact continued fraction convergents `0..5` and Diophantine approximations for
`(4 / 3) ^ (1 / 6)`. -/
theorem appendix_A1_four_thirds_one_sixth :
    let x : ℝ := ((4 / 3 : ℝ)) ^ ((1 : ℝ) / 6)
    [0, 1, 2, 3, 4, 5].map x.convergent = [1, 21 / 20, 43 / 41, 64 / 61, 235 / 224, 534 / 509] ∧
      ∀ p ∈ ([(1, 1), (21, 20), (43, 41), (64, 61), (235, 224), (534, 509)] : List (ℕ × ℕ)),
        IsDiophantineApprox x p.1 p.2 := by
  dsimp only
  have h := rpow_convergents_and_approx (ξ := ((4 / 3 : ℝ)) ^ ((1 : ℝ) / 6)) 4 3 6 (by positivity)
    (by decide) (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
    [1, 20, 2, 1, 3, 2] [0, 1, 2, 3, 4, 5]
    [(1, 1), (21, 20), (43, 41), (64, 61), (235, 224), (534, 509)]
  exact ⟨by rw [h.1]; norm_num, h.2⟩

/-- Algebraic curve equivalences for `P_2, Q_2, P_3, P_4, P_5, P_6`. -/
theorem appendix_A2_curves {R : Type*} [Field R] [CharZero R] (m n : R) :
    (IsEqC2 m n ↔ polyP2 (2 * n + 1) m = 0) ∧ (IsEqQ3 m n ↔ polyQ2 (4 * m + 1) (2 * n + 1) = 0) ∧
      (IsEqC3 (m - 1) (n - 1) ↔ polyP3 n (2 * m - 1) = 0) ∧
      (IsEqC4 (m - 2) (n - 2) ↔ polyP4 (2 * n - 1) (m - 1) = 0) ∧
      (IsEqC5 (m - 3) (n - 3) ↔ polyP5 (n - 1) (2 * m - 3) = 0) ∧
      (IsEqC6 (m - 4) (n - 4) ↔ polyP6 (2 * n - 3) (2 * m - 4) = 0) := by
  refine ⟨isEqC2_iff_polyP2 m n, isEqQ3_iff_polyQ2 m n, ?_, ?_, ?_, ?_⟩
  · rw [isEqC3_iff_polyP3, show (n - 1) + 1 = n by ring, show 2 * (m - 1) + 1 = 2 * m - 1 by ring]
  · rw [isEqC4_iff_polyP4, show 2 * (n - 2) + 3 = 2 * n - 1 by ring,
      show (m - 2) + 1 = m - 1 by ring]
  · rw [isEqC5_iff_polyP5, show (n - 3) + 2 = n - 1 by ring,
      show 2 * (m - 3) + 3 = 2 * m - 3 by ring]
  · rw [isEqC6_iff_polyP6, show 2 * (n - 4) + 5 = 2 * n - 3 by ring,
      show 2 * (m - 4) + 4 = 2 * m - 4 by ring]

/-- Counterexample showing swapped variables `(2n + 1, 4m + 1)` fail for `Q_2` at `(9 / 2, 5)`. -/
theorem appendix_A2_q2_swap_counterexample :
    IsEqQ3 (9 / 2 : ℚ) 5 ∧ polyQ2 (2 * 5 + 1) (4 * (9 / 2 : ℚ) + 1) ≠ 0 := by
  simp only [isEqQ3_iff, ringChoose_two, polyQ2_apply]; norm_num

/-- Trivial nonnegative integer solutions `(0, 0)` and `(1, 1)` for `(C2)`, `(C4)`, and `(C5)`. -/
theorem isEqCk_trivial_pairs :
    IsEqCkNat 2 0 0 ∧ IsEqCkNat 2 1 1 ∧
      IsEqCkNat 4 0 0 ∧ IsEqCkNat 4 1 1 ∧
      IsEqCkNat 5 0 0 ∧ IsEqCkNat 5 1 1 := by
  simp only [isEqCkNat_def]; decide

/-- Quadratic equation `2 * p ^ 2 - 2 * p - w = 0` has an integer root iff `2 * w + 1` is square. -/
theorem eq3_14_half_quadratic_isSquare (w : ℤ) :
    (∃ p : ℤ, 2 * p ^ 2 - 2 * p - w = 0) ↔ IsSquare (2 * w + 1) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨2 * p - 1, by linear_combination -2 * hp⟩
  · rintro ⟨k, hk⟩
    have h2 : 2 * ((k + 1) / 2) = k + 1 := by
      rcases Int.emod_two_eq_zero_or_one k with h0 | h1
      · exfalso
        set q := k / 2
        have hq : k = 2 * q := by omega
        have hsq : k * k = 4 * q ^ 2 := by rw [hq]; ring
        omega
      · omega
    refine ⟨(k + 1) / 2, ?_⟩
    nlinarith [hk, h2]

end

end Papers.arxiv_2202_03387
