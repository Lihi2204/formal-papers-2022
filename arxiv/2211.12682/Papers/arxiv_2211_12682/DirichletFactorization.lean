module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lu, Xianchang Meng, "Asymptotic
   estimate on the distance energy of lattices", arXiv:2211.12682,
   https://arxiv.org/abs/2211.12682, DOI: https://doi.org/10.55016/ojs/cdm.v20i2.76744. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2211_12682/README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Convolution
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Injectivity
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Dirichlet-Series Factorization of Higher Powers of $r(n)$

This module formalizes the sum-of-two-squares representation count $r(n)$, Wilson's $k = 2$
mean-square asymptotic $\sum_{1 \le n \le x} r(n)^2 = 4x \log x + O(x)$, and the Dirichlet-series
factorization of $\sum_{n=1}^\infty r(n)^k n^{-s}$ from Section 3 of Zhipeng Lu and Xianchang
Meng, *Asymptotic estimate on the distance energy of lattices* (`arXiv:2211.12682v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_12682.twoSqReprCount`: sum-of-two-squares representation count $r(n)$.
* `Papers.arxiv_2211_12682.isBigO_sum_twoSqReprCount_sq_sub`,
  `Papers.arxiv_2211_12682.sum_twoSqReprCount_sq_isEquivalent`: Wilson's $k = 2$ mean-square
  estimate $\sum_{1 \le n \le x} r(n)^2 = 4x \log x + O(x)$.
* `Papers.arxiv_2211_12682.dirichletEtaFour`, `Papers.arxiv_2211_12682.wilsonCofactor`,
  `Papers.arxiv_2211_12682.wilson_twoSqReprCount_pow_lseries`: Dirichlet series $\eta(s)$ and
  exact factorization of $\sum_{n=1}^\infty r(n)^k n^{-s}$.
* `Papers.arxiv_2211_12682.not_exists_prime_independent_wilson_coeffs`: refutation of
  prime-independent local Euler-factor coefficients at $k = 2$.

## Source correspondence

* Section 3, Eq. (3.2) (`\label{eq-k=2}`, `main.tex:158-161`): `isBigO_sum_twoSqReprCount_sq_sub`,
  `sum_twoSqReprCount_sq_isEquivalent`.
* Section 3, Lemma 3.2 (`\label{lem-Wilson}`, `main.tex:163-167`):
  `wilson_twoSqReprCount_pow_lseries`, `not_exists_prime_independent_wilson_coeffs`.

## Formalization Notes

* Lemma 3.2 (`\label{lem-Wilson}`, `main.tex:166`) writes $\phi(s) = \prod_p (1 +
  \sum_{\nu=2}^{\infty} a_\nu p^{-\nu s})$ with prime-independent coefficients $a_\nu$. Because
  the local Euler factor depends on $p \bmod 4$, already at $k = 2$ comparing coefficients at
  $n = 4 = 2^2$ ($g_2(4) = 0$) and $n = 9 = 3^2$ ($g_2(9) = -1$) refutes prime-independent
  $a_\nu$, verified in `not_exists_prime_independent_wilson_coeffs` and repaired in
  `wilson_twoSqReprCount_pow_lseries`.
-/

public section

open Asymptotics Filter Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
  LSeries.notation Topology Real

namespace Papers.arxiv_2211_12682

/-! ### Part 1: Sum-of-Two-Squares Representation Function -/

/-- Number of ordered integer representations $r(n) = |\{(a, b) \in \mathbb{Z}^2 : a^2 + b^2 = n\}|$
of $n \in \mathbb{N}$ as a sum of two squares, realized via $\langle 1, 0, 1 \rangle$. -/
def twoSqReprCount (n : ℕ) : ℕ :=
  (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n

/-- Defining equation of `twoSqReprCount`. -/
theorem twoSqReprCount_def (n : ℕ) :
    twoSqReprCount n = (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n := by rfl

@[simp, grind =]
theorem twoSqReprCount_zero : twoSqReprCount 0 = 1 :=
  TauCeti.BinaryQuadraticForm.reprCount_zero_right _

/-- Set-cardinality characterization $r(n) = |\{(a, b) \in \mathbb{Z}^2 : a^2 + b^2 = n\}|$. -/
theorem twoSqReprCount_eq_ncard_sq_add_sq (n : ℕ) :
    twoSqReprCount n = {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)}.ncard := by
  have ha : 0 < (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).a := by decide
  have hD : (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).discrim < 0 := by
    norm_num [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
  have hset : (((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprShell n : Finset (ℤ × ℤ)) :
      Set (ℤ × ℤ)) = {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)} := by
    ext ⟨x, y⟩
    rw [Finset.mem_coe, TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD,
      TauCeti.BinaryQuadraticForm.eval_def]; simp
  rw [twoSqReprCount_def, TauCeti.BinaryQuadraticForm.reprCount_def, ← hset, Set.ncard_coe_finset]

/-- Jacobi divisor-sum formula $r(n) = 4 \sum_{d \mid n} \left(\frac{-4}{d}\right)$ for $n \ge 1$.
-/
theorem twoSqReprCount_eq_four_mul_sum_divisors {n : ℕ} (hn : 1 ≤ n) :
    (twoSqReprCount n : ℤ) = 4 * ∑ d ∈ n.divisors, TauCeti.kroneckerSym (-4) d :=
  TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one hn


/-! ### Part 3: Mean-Square Asymptotic at $k = 2$ -/

/-- Wilson's $O(x)$ remainder estimate $\sum_{1 \le n \le \lfloor x \rfloor} r(n)^2 - 4x \log x =
O(x)$ as $x \to +\infty$. -/
theorem isBigO_sum_twoSqReprCount_sq_sub :
    (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (twoSqReprCount n : ℝ) ^ 2) - 4 * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) :=
  TauCeti.BinaryQuadraticForm.isBigO_sum_reprCount_sq_one_zero_one_sub

/-- Asymptotic equivalence $\sum_{1 \le n \le \lfloor x \rfloor} r(n)^2 \sim 4x \log x$. -/
theorem sum_twoSqReprCount_sq_isEquivalent :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (twoSqReprCount n : ℝ) ^ 2)
      ~[Filter.atTop] (fun x : ℝ ↦ 4 * x * Real.log x) := by
  rw [Asymptotics.IsEquivalent]
  refine isBigO_sum_twoSqReprCount_sq_sub.trans_isLittleO ((Asymptotics.isLittleO_iff_tendsto'
    (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx h0
      linarith [mul_pos (by linarith : 0 < 4 * x) (Real.log_pos hx)])).mpr ?_)
  refine (tendsto_inv_atTop_zero.comp
    (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  dsimp only [Function.comp_apply]
  have hx0 : x ≠ 0 := by linarith
  have hl0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  field_simp [hx0, hl0]


/-! ### Part 4: Dirichlet Series Factorization of $r(n)^k$ and Prime-Dependence Counterexample -/

/-- The alternating odd-integer Dirichlet series
$\eta(s) = \sum_{n=1}^\infty \left(\frac{-4}{n}\right) n^{-s} = 1^{-s} - 3^{-s} + 5^{-s} - \cdots$.
-/
noncomputable def dirichletEtaFour (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (TauCeti.kroneckerSym (-4) (n : ℤ) : ℂ)) s

/-- Defining equation of `dirichletEtaFour`. -/
theorem dirichletEtaFour_def (s : ℂ) :
    dirichletEtaFour s = LSeries (fun n ↦ (TauCeti.kroneckerSym (-4) (n : ℤ) : ℂ)) s := by rfl

private theorem kroneckerSym_neg_four_mod_four (n : ℕ) :
    TauCeti.kroneckerSym (-4) (n : ℤ) =
      if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  have hD4 : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
  have hk0 : TauCeti.kroneckerSym (-4) 0 = 0 := by rw [TauCeti.kroneckerSym_eq_zero_iff]; decide
  have hk1 : TauCeti.kroneckerSym (-4) 1 = 1 := TauCeti.kroneckerSym_one_right (-4)
  have hk2 : TauCeti.kroneckerSym (-4) 2 = 0 := by rw [TauCeti.kroneckerSym_eq_zero_iff]; decide
  have hk3 : TauCeti.kroneckerSym (-4) 3 = -1 := by
    rw [TauCeti.kroneckerSym_mod_right' hD4 (m := (3 : ℤ)) (n := (-1 : ℤ)) (by decide)]; simp
  rw [TauCeti.kroneckerSym_mod_right' hD4 (m := (n : ℤ)) (n := ((n % 4 : ℕ) : ℤ)) (by
    rw [show (-4 : ℤ) = -(4 : ℤ) from rfl, Int.emod_neg, Int.emod_neg]; norm_cast; simp)]
  have := Nat.mod_lt n (by decide : 0 < 4)
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    rw [h] <;> simp [hk0, hk1, hk2, hk3]

/-- Even-index terms of `dirichletEtaFour` vanish identically. -/
theorem dirichletEtaFour_term_two_mul (s : ℂ) (m : ℕ) :
    LSeries.term (fun n ↦ (TauCeti.kroneckerSym (-4) (n : ℤ) : ℂ)) s (2 * m) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rw [LSeries.term_of_ne_zero (by omega), kroneckerSym_neg_four_mod_four]
  simp [show (2 * m) % 4 ≠ 1 by omega, show (2 * m) % 4 ≠ 3 by omega]

/-- Odd-index terms of `dirichletEtaFour` alternate as $(-1)^m (2m + 1)^{-s}$. -/
theorem dirichletEtaFour_term_two_mul_add_one (s : ℂ) (m : ℕ) :
    LSeries.term (fun n ↦ (TauCeti.kroneckerSym (-4) (n : ℤ) : ℂ)) s (2 * m + 1) =
      (-1 : ℂ) ^ m * ((2 * m + 1 : ℕ) : ℂ) ^ (-s) := by
  rw [LSeries.term_of_ne_zero (by omega), kroneckerSym_neg_four_mod_four, Complex.cpow_neg,
    div_eq_mul_inv]
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · rw [ite_eq_left (by omega : (2 * (2 * q) + 1) % 4 = 1), Even.neg_one_pow ⟨q, by omega⟩]; simp
  · rw [ite_eq_right (by omega), ite_eq_left (by omega : (2 * (2 * q + 1) + 1) % 4 = 3),
      Odd.neg_one_pow ⟨q, rfl⟩]; simp

private def quadCharZ : ArithmeticFunction ℤ where
  toFun n := TauCeti.kroneckerSym (-4) (n : ℤ)
  map_zero' := by rw [TauCeti.kroneckerSym_eq_zero_iff]; decide

private theorem quadCharZ_mul_right (a b : ℕ) : quadCharZ (a * b) = quadCharZ a * quadCharZ b := by
  simpa [quadCharZ, Nat.cast_mul] using
    TauCeti.kroneckerSym_mul_right_of_ne_neg_one (by decide : (-4 : ℤ) ≠ -1) (a : ℤ) (b : ℤ)

private theorem isMultiplicative_quadCharZ : quadCharZ.IsMultiplicative :=
  ⟨TauCeti.kroneckerSym_one_right (-4), fun {m n} _ ↦ quadCharZ_mul_right m n⟩

/-- Every value of the non-principal character modulo $4$ has absolute value at most $1$. -/
theorem abs_quadCharArith_neg_four_le_one (n : ℕ) : |ModularForm.quadCharArith (-4) n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  rw [ModularForm.quadCharArith_apply (-4) hn0]
  rcases TauCeti.kroneckerSym_trichotomy (-4) (n : ℤ) with h | h | h <;> simp [h]

private theorem abs_quadCharZ_le_one (n : ℕ) : |quadCharZ n| ≤ 1 := by
  change |TauCeti.kroneckerSym (-4) (n : ℤ)| ≤ 1
  rcases TauCeti.kroneckerSym_trichotomy (-4) (n : ℤ) with h | h | h <;> simp [h]

/-- Divisor-difference arithmetic function $\delta(n) = \sum_{d \mid n} \left(\frac{-4}{d}\right)$
satisfying $r(n) = 4\delta(n)$ for $n \ge 1$. -/
def twoSqDivisorDiff : ArithmeticFunction ℤ := (ζ : ArithmeticFunction ℤ) * quadCharZ

private theorem twoSqDivisorDiff_eq :
    twoSqDivisorDiff = (ζ : ArithmeticFunction ℤ) * quadCharZ := rfl

private abbrev deltaZ : ArithmeticFunction ℤ := twoSqDivisorDiff

private theorem isMultiplicative_deltaZ : deltaZ.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul isMultiplicative_quadCharZ

/-- For $n \ge 1$, the sum-of-two-squares representation count satisfies $r(n) = 4\delta(n)$. -/
theorem twoSqDivisorDiff_eq_twoSqReprCount {n : ℕ} (hn : 1 ≤ n) :
    (twoSqReprCount n : ℤ) = 4 * twoSqDivisorDiff n := by
  rw [twoSqReprCount_eq_four_mul_sum_divisors hn]; congr 1
  rw [twoSqDivisorDiff_eq, ArithmeticFunction.coe_zeta_mul_apply]; rfl

private theorem deltaZ_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    deltaZ (p ^ e) = ∑ i ∈ Finset.range (e + 1), quadCharZ p ^ i := by
  have hpow : ∀ i : ℕ, quadCharZ (p ^ i) = quadCharZ p ^ i := fun i ↦ by
    induction i with
    | zero => simp [isMultiplicative_quadCharZ.map_one]
    | succ i ih => rw [pow_succ, pow_succ, quadCharZ_mul_right, ih]
  rw [deltaZ, twoSqDivisorDiff_eq, ArithmeticFunction.coe_zeta_mul_apply,
    Nat.sum_divisors_prime_pow hp]
  exact Finset.sum_congr rfl fun i _ ↦ hpow i

private theorem deltaZ_two_pow (e : ℕ) : deltaZ (2 ^ e) = 1 := by
  rw [deltaZ_prime_pow Nat.prime_two]
  have h2 : quadCharZ 2 = 0 := by simpa [quadCharZ] using kroneckerSym_neg_four_mod_four 2
  rw [h2, Finset.sum_eq_single 0 (fun i _ hi ↦ zero_pow hi)
    (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; rfl

private theorem deltaZ_nonneg (n : ℕ) : 0 ≤ deltaZ n := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  rw [isMultiplicative_deltaZ.multiplicative_factorization deltaZ hn0, Finsupp.prod]
  refine Finset.prod_nonneg fun p hp ↦ ?_
  rw [deltaZ_prime_pow (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))]
  rcases TauCeti.kroneckerSym_trichotomy (-4) (p : ℤ) with h0 | h1 | hm1
  · rw [show quadCharZ p = 0 from h0]
    exact Finset.sum_nonneg fun i _ ↦ by rcases eq_or_ne i 0 with rfl | hi <;> simp [zero_pow, *]
  · rw [show quadCharZ p = 1 from h1]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · rw [show quadCharZ p = -1 from hm1]
    have hge0 : ∀ m : ℕ, 0 ≤ ∑ i ∈ range m, (-1 : ℤ) ^ i := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rcases m with _ | _ | m; · simp
        · decide
        · rw [sum_range_succ, sum_range_succ]; have := ih m (by omega)
          rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
          · rw [Even.neg_one_pow ⟨r, by omega⟩, Odd.neg_one_pow ⟨r, rfl⟩]; omega
          · rw [Odd.neg_one_pow ⟨r, rfl⟩, Even.neg_one_pow ⟨r + 1, by omega⟩]; omega
    exact hge0 _

/-- Divisor-count upper bound $\delta(n) \le d(n)$ for all $n \in \mathbb{N}$. -/
theorem twoSqDivisorDiff_le_card_divisors (n : ℕ) :
    twoSqDivisorDiff n ≤ (n.divisors.card : ℤ) := by
  rw [twoSqDivisorDiff_eq, ArithmeticFunction.coe_zeta_mul_apply, Finset.card_eq_sum_ones,
    Nat.cast_sum]
  exact Finset.sum_le_sum fun d _ ↦ (le_abs_self _).trans (abs_quadCharZ_le_one d)

private def eulerTwoFactor : ArithmeticFunction ℤ where
  toFun n := if n = 1 then 1 else if n = 2 then -1 else 0
  map_zero' := by decide

@[simp]
private theorem eulerTwoFactor_apply (n : ℕ) :
    eulerTwoFactor n = if n = 1 then 1 else if n = 2 then -1 else 0 := rfl

private theorem isMultiplicative_eulerTwoFactor : eulerTwoFactor.IsMultiplicative := by
  refine ⟨by decide, fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  rcases eq_or_ne m 1 with rfl | hm1; · simp
  rcases eq_or_ne n 1 with rfl | hn1; · simp
  have hmn_gt2 : 2 < m * n := by
    rcases eq_or_ne m 2 with rfl | hm2
    · have : n ≠ 2 := fun h ↦ by subst h; exact absurd hcop (by decide)
      have : 3 ≤ n := by omega
      nlinarith
    · have : 3 ≤ m := by omega
      have : 2 ≤ n := by omega
      nlinarith
  simp only [eulerTwoFactor_apply, show m * n ≠ 1 by omega, show m * n ≠ 2 by omega, hm1, hn1,
    ↓reduceIte]
  by_cases hm2 : m = 2
  · subst hm2; simp [show n ≠ 2 from fun h ↦ by subst h; exact absurd hcop (by decide)]
  · simp [hm2]

private def oddZetaZ : ArithmeticFunction ℤ := eulerTwoFactor * (ζ : ArithmeticFunction ℤ)

private theorem isMultiplicative_oddZetaZ : oddZetaZ.IsMultiplicative :=
  isMultiplicative_eulerTwoFactor.mul ArithmeticFunction.isMultiplicative_zeta.natCast

private theorem oddZetaZ_apply (n : ℕ) : oddZetaZ n = if Odd n then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  rw [oddZetaZ, ArithmeticFunction.coe_mul_zeta_apply]
  by_cases hodd : Odd n
  · rw [ite_eq_left hodd, Finset.sum_eq_single 1]; · decide
    · intro d hd hd1
      simp [hd1, show d ≠ 2 from fun h ↦
        Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_divisors (h ▸ hd)))]
    · exact fun h ↦ absurd (Nat.one_mem_divisors.mpr hn0) h
  · rw [ite_eq_right hodd]
    have hsub : ({1, 2} : Finset ℕ) ⊆ n.divisors := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Nat.one_mem_divisors.mpr hn0
      · rw [Finset.mem_singleton.mp hx']
        exact Nat.mem_divisors.mpr ⟨even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd), hn0⟩
    rw [← Finset.sum_subset hsub]; · decide
    intro d _ hd; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    simp [hd.1, hd.2]

private def oddMoebiusZ : ArithmeticFunction ℤ := (μ : ArithmeticFunction ℤ).pmul oddZetaZ

private theorem oddZetaZ_mul_oddMoebiusZ : oddZetaZ * oddMoebiusZ = 1 := by
  ext n; rcases eq_or_ne n 0 with rfl | hn0; · simp
  by_cases hodd : Odd n
  · rw [show (oddZetaZ * oddMoebiusZ) n = ((ζ : ArithmeticFunction ℤ) * μ) n from by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hpq).1
      have hp1_ne0 : pq.1 ≠ 0 := fun h ↦ hn0 (by rw [← hmul, h, zero_mul])
      simp [oddMoebiusZ, oddZetaZ_apply, hodd.of_dvd_nat ⟨pq.2, hmul.symm⟩,
        hodd.of_dvd_nat ⟨pq.1, by rw [mul_comm, hmul]⟩, hp1_ne0],
      ArithmeticFunction.coe_zeta_mul_moebius]
  · rw [ArithmeticFunction.one_apply_ne (fun h ↦ by subst h; exact hodd odd_one),
      ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hpq).1
    by_cases hp1 : Odd pq.1
    · have hp2 : ¬ Odd pq.2 := fun hp2 ↦ hodd (hmul ▸ hp1.mul hp2)
      simp [oddMoebiusZ, oddZetaZ_apply, hp2]
    · simp [oddZetaZ_apply, hp1]

private def quadCharMoebiusZ : ArithmeticFunction ℤ := (μ : ArithmeticFunction ℤ).pmul quadCharZ

private theorem quadCharZ_mul_quadCharMoebiusZ : quadCharZ * quadCharMoebiusZ = 1 := by
  ext n; rcases eq_or_ne n 0 with rfl | hn0; · simp
  have hrew : (quadCharZ * quadCharMoebiusZ) n =
      quadCharZ n * ((ζ : ArithmeticFunction ℤ) * μ) n := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := fun h ↦ hn0 (by rw [← hmul, h, zero_mul])
    simp only [quadCharMoebiusZ, ArithmeticFunction.pmul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply_ne hx1, Nat.cast_one, one_mul]
    rw [← hmul, quadCharZ_mul_right]; ring
  rw [hrew, ArithmeticFunction.coe_zeta_mul_moebius]
  rcases eq_or_ne n 1 with rfl | hn1 <;> simp [isMultiplicative_quadCharZ.map_one, *]

private def wilsonModel (k : ℕ) : ArithmeticFunction ℤ :=
  eulerTwoFactor ^ (2 ^ (k - 1) - 1) * deltaZ ^ (2 ^ (k - 1))

private def wilsonModelInv (k : ℕ) : ArithmeticFunction ℤ :=
  oddMoebiusZ ^ (2 ^ (k - 1) - 1) * (μ : ArithmeticFunction ℤ) * quadCharMoebiusZ ^ (2 ^ (k - 1))

private theorem wilsonModel_mul_wilsonModelInv (k : ℕ) :
    wilsonModel k * wilsonModelInv k = 1 := by
  set m := 2 ^ (k - 1)
  have hm1 : 1 ≤ m := Nat.one_le_pow (k - 1) 2 (by decide)
  have hmodel : wilsonModel k =
      oddZetaZ ^ (m - 1) * (ζ : ArithmeticFunction ℤ) * quadCharZ ^ m := by
    rw [wilsonModel, show 2 ^ (k - 1) = m from rfl, deltaZ, twoSqDivisorDiff_eq, mul_pow,
      oddZetaZ, mul_pow]
    have hzeta : (ζ : ArithmeticFunction ℤ) ^ m = (ζ : ArithmeticFunction ℤ) ^ (m - 1) * ζ := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1]; rw [pow_succ]
    rw [hzeta]; ring
  rw [hmodel, wilsonModelInv, show 2 ^ (k - 1) = m from rfl]
  calc (oddZetaZ ^ (m - 1) * (ζ : ArithmeticFunction ℤ) * quadCharZ ^ m) *
        (oddMoebiusZ ^ (m - 1) * (μ : ArithmeticFunction ℤ) * quadCharMoebiusZ ^ m)
      = (oddZetaZ * oddMoebiusZ) ^ (m - 1) * ((ζ : ArithmeticFunction ℤ) * μ) *
          (quadCharZ * quadCharMoebiusZ) ^ m := by simp only [mul_pow]; ring
    _ = 1 := by
        rw [oddZetaZ_mul_oddMoebiusZ, ArithmeticFunction.coe_zeta_mul_moebius,
          quadCharZ_mul_quadCharMoebiusZ]; simp

private theorem isMultiplicative_wilsonModel (k : ℕ) : (wilsonModel k).IsMultiplicative :=
  isMultiplicative_eulerTwoFactor.pow.mul isMultiplicative_deltaZ.pow

private theorem isMultiplicative_wilsonModelInv (k : ℕ) : (wilsonModelInv k).IsMultiplicative :=
  ((ArithmeticFunction.isMultiplicative_moebius.pmul isMultiplicative_oddZetaZ).pow.mul
    ArithmeticFunction.isMultiplicative_moebius).mul
    (ArithmeticFunction.isMultiplicative_moebius.pmul isMultiplicative_quadCharZ).pow

/-- The multiplicative integer cofactor $g_k = \delta^k \ast M_k^{-1}$ appearing in the
Dirichlet-series factorization of $\sum_{n=1}^\infty r(n)^k n^{-s}$. -/
def wilsonCofactor (k : ℕ) : ArithmeticFunction ℤ := deltaZ.ppow k * wilsonModelInv k

private theorem isMultiplicative_wilsonCofactor {k : ℕ} (_hk : 1 ≤ k) :
    (wilsonCofactor k).IsMultiplicative :=
  isMultiplicative_deltaZ.ppow.mul (isMultiplicative_wilsonModelInv k)

private theorem wilsonModel_mul_wilsonCofactor (k : ℕ) :
    wilsonModel k * wilsonCofactor k = deltaZ.ppow k := by
  rw [wilsonCofactor, mul_comm (deltaZ.ppow k), ← mul_assoc, wilsonModel_mul_wilsonModelInv,
    one_mul]

private theorem mul_prime_pow_int (f g : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (f * g) (p ^ e) = ∑ i ∈ Finset.range (e + 1), f (p ^ i) * g (p ^ (e - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos]

private theorem pow_apply_prime_of_map_one {f : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    {p : ℕ} (hp : p.Prime) (m : ℕ) : (f ^ m) p = (m : ℤ) * f p := by
  induction m with
  | zero => simp [ArithmeticFunction.one_apply_ne hp.ne_one]
  | succ m ih =>
    rw [pow_succ, show p = p ^ 1 from (pow_one p).symm, mul_prime_pow_int _ _ hp 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, hf.pow.map_one, hf.map_one,
      one_mul, mul_one]
    rw [ih]; push_cast; ring

private theorem wilsonModel_two_pow (k e : ℕ) : wilsonModel k (2 ^ e) = 1 := by
  set m := 2 ^ (k - 1)
  have hm1 : 1 ≤ m := Nat.one_le_pow (k - 1) 2 (by decide)
  have hfactor : wilsonModel k = deltaZ * (eulerTwoFactor * deltaZ) ^ (m - 1) := by
    rw [wilsonModel, show 2 ^ (k - 1) = m from rfl]
    have hd : deltaZ ^ m = deltaZ * deltaZ ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1]; rw [pow_succ']
    rw [hd, mul_pow]; ring
  have hed_mult : (eulerTwoFactor * deltaZ).IsMultiplicative :=
    isMultiplicative_eulerTwoFactor.mul isMultiplicative_deltaZ
  have hed : ∀ j : ℕ, (eulerTwoFactor * deltaZ) (2 ^ j) = if j = 0 then 1 else 0 := by
    intro j; rcases j with _ | j; · simp [hed_mult.map_one]
    rw [mul_prime_pow_int _ _ Nat.prime_two (j + 1)]
    rcases j with _ | j
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [isMultiplicative_deltaZ.map_one, show deltaZ 2 = 1 from deltaZ_two_pow 1]
    · rw [Finset.sum_range_succ' _ (j + 2), Finset.sum_range_succ' _ (j + 1)]
      have h0 : ∑ x ∈ Finset.range (j + 1),
          eulerTwoFactor (2 ^ (x + 1 + 1)) * deltaZ (2 ^ (j + 2 - (x + 1 + 1))) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have := Nat.pow_lt_pow_right (a := 2) (m := 1) (n := x + 2) (by decide) (by omega)
          rw [eulerTwoFactor_apply, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
      rw [h0]; simp [deltaZ_two_pow (j + 2), deltaZ_two_pow (j + 1)]
  have hed_pow : ∀ r j : ℕ, ((eulerTwoFactor * deltaZ) ^ r) (2 ^ j) = if j = 0 then 1 else 0 := by
    intro r; induction r with
    | zero =>
      intro j; rcases j with _ | j; · simp
      rw [pow_zero, ArithmeticFunction.one_apply_ne
        (Nat.one_lt_pow (by omega) (by decide : 1 < 2)).ne']; simp
    | succ r ihr =>
      intro j; rcases j with _ | j; · simp [hed_mult.pow.map_one]
      rw [pow_succ, mul_prime_pow_int _ _ Nat.prime_two (j + 1)]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans (by simp)
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [hed]
      · simp [ihr, hi0]
  rw [hfactor, mul_prime_pow_int _ _ Nat.prime_two e,
    Finset.sum_eq_single e (fun i hi _ ↦ ?_)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  · simp [deltaZ_two_pow, hed_mult.pow.map_one]
  · simp [hed_pow, show e - i ≠ 0 by have := Finset.mem_range.mp hi; omega]

private theorem wilsonModel_odd_prime_pow (k : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    wilsonModel k (p ^ e) = (deltaZ ^ (2 ^ (k - 1))) (p ^ e) := by
  have hp_gt1 : 1 < p := hp.one_lt
  have he2 : ∀ r i : ℕ, (eulerTwoFactor ^ r) (p ^ i) = if i = 0 then 1 else 0 := by
    intro r; induction r with
    | zero =>
      intro i; rcases i with _ | i; · simp
      rw [pow_zero, ArithmeticFunction.one_apply_ne (Nat.one_lt_pow (by omega) hp_gt1).ne']; simp
    | succ r ihr =>
      intro i; rcases i with _ | i; · simp [isMultiplicative_eulerTwoFactor.pow.map_one]
      rw [pow_succ, mul_prime_pow_int _ _ hp (i + 1)]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans (by simp)
      rcases eq_or_ne j 0 with rfl | hj0
      · have hne1 : p ^ (i + 1) ≠ 1 := (Nat.one_lt_pow (by omega) hp_gt1).ne'
        have hne2 : p ^ (i + 1) ≠ 2 := fun h ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ⟨p ^ i, by rw [← pow_succ', h]⟩)
        rw [Nat.sub_zero, eulerTwoFactor_apply, ite_eq_right hne1, ite_eq_right hne2, mul_zero]
      · simp [ihr j, hj0]
  rw [wilsonModel, mul_prime_pow_int _ _ hp e,
    Finset.sum_eq_single 0 (fun i _ hi0 ↦ by simp [he2, hi0])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  simp [isMultiplicative_eulerTwoFactor.pow.map_one]

/-- Every convolution power $\delta^{\ast r}$ of `twoSqDivisorDiff` takes nonnegative values. -/
theorem twoSqDivisorDiff_pow_nonneg (r m : ℕ) : 0 ≤ (twoSqDivisorDiff ^ r) m := by
  induction r generalizing m with
  | zero => by_cases hm : m = 1 <;> simp [hm]
  | succ r ihr =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ihr x.1) (deltaZ_nonneg x.2)

private theorem wilsonModel_nonneg (k n : ℕ) : 0 ≤ wilsonModel k n := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  rw [(isMultiplicative_wilsonModel k).multiplicative_factorization (wilsonModel k) hn0,
    Finsupp.prod]
  refine Finset.prod_nonneg fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  by_cases hp2 : p = 2
  · subst hp2; rw [wilsonModel_two_pow]; norm_num
  · rw [wilsonModel_odd_prime_pow k hpp hp2]; exact twoSqDivisorDiff_pow_nonneg _ _

private theorem wilsonCofactor_two_pow {k : ℕ} (hk : 1 ≤ k) {e : ℕ} (he : 1 ≤ e) :
    wilsonCofactor k (2 ^ e) = 0 := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    have hid := congrArg (fun f : ArithmeticFunction ℤ ↦ f (2 ^ e))
      (mul_comm (wilsonModel k) (wilsonCofactor k) ▸ wilsonModel_mul_wilsonCofactor k)
    rw [mul_prime_pow_int _ _ Nat.prime_two e, Finset.sum_range_succ,
      ArithmeticFunction.ppow_apply hk, deltaZ_two_pow, one_pow] at hid
    have hlow : ∑ i ∈ Finset.range e, wilsonCofactor k (2 ^ i) * wilsonModel k (2 ^ (e - i)) =
        1 := by
      rw [Finset.sum_eq_single 0]
      · simp [(isMultiplicative_wilsonCofactor hk).map_one, wilsonModel_two_pow]
      · intro i hi hi0; rw [ih i (Finset.mem_range.mp hi) (by omega), zero_mul]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
    rw [hlow, Nat.sub_self, pow_zero, (isMultiplicative_wilsonModel k).map_one, mul_one] at hid
    omega

private theorem wilsonCofactor_prime {k : ℕ} (hk : 1 ≤ k) {p : ℕ} (hp : p.Prime) :
    wilsonCofactor k p = 0 := by
  by_cases hp2 : p = 2
  · subst hp2; simpa using wilsonCofactor_two_pow hk le_rfl
  have hid := congrArg (fun f : ArithmeticFunction ℤ ↦ f (p ^ 1))
    (mul_comm (wilsonModel k) (wilsonCofactor k) ▸ wilsonModel_mul_wilsonCofactor k)
  rw [mul_prime_pow_int _ _ hp 1, Finset.sum_range_succ, Finset.sum_range_one, pow_one,
    ArithmeticFunction.ppow_apply hk] at hid
  simp only [pow_zero, Nat.sub_self, (isMultiplicative_wilsonCofactor hk).map_one,
    (isMultiplicative_wilsonModel k).map_one, one_mul, mul_one] at hid
  rw [show wilsonModel k p = wilsonModel k (p ^ 1) by rw [pow_one],
    wilsonModel_odd_prime_pow k hp hp2 1, pow_one,
    pow_apply_prime_of_map_one isMultiplicative_deltaZ hp] at hid
  have hdp : deltaZ p = 1 + quadCharZ p := by
    simpa [Finset.sum_range_succ, pow_zero, pow_one] using deltaZ_prime_pow hp 1
  rcases TauCeti.kroneckerSym_trichotomy (-4) (p : ℤ) with h0 | h1 | hm1
  · exfalso; rw [TauCeti.kroneckerSym_eq_zero_iff] at h0
    have hcop : p.Coprime 4 := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show 2 ^ 2 = 4 by decide ▸ hdvd)))
    exact h0 (by simpa [Int.gcd_eq_natAbs_gcd_natAbs] using hcop.symm.gcd_eq_one)
  · have hd2 : deltaZ p = 2 := by change quadCharZ p = 1 at h1; omega
    have hpow2 : (2 : ℤ) ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hd2] at hid; push_cast at hid; linarith
  · have hd0 : deltaZ p = 0 := by change quadCharZ p = -1 at hm1; omega
    rw [hd0, mul_zero, zero_pow (by omega : k ≠ 0), zero_add] at hid; exact hid

private theorem wilsonCofactor_squarefull {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn0 : n ≠ 0)
    (hne : wilsonCofactor k n ≠ 0) : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  by_contra hlt2
  rw [(isMultiplicative_wilsonCofactor hk).multiplicative_factorization _ hn0,
    Finsupp.prod, Nat.support_factorization] at hne
  exact hne (Finset.prod_eq_zero hp (by
    rw [show n.factorization p = 1 by omega, pow_one, wilsonCofactor_prime hk hpp]))

private theorem zeta_pow_le_card_divisors_pow (r : ℕ) {n : ℕ} (hn0 : n ≠ 0) :
    ((ζ : ArithmeticFunction ℕ) ^ r) n ≤ n.divisors.card ^ r := by
  induction r generalizing n with
  | zero => by_cases hn1 : n = 1 <;> simp [hn1]
  | succ r ih =>
    rw [pow_succ, ArithmeticFunction.mul_apply]
    refine (Finset.sum_le_sum (g := fun _ ↦ n.divisors.card ^ r) fun x hx ↦ ?_).trans_eq (by
      rw [Finset.sum_const, smul_eq_mul, ← Nat.map_div_right_divisors, Finset.card_map, pow_succ'])
    obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx10 : x.1 ≠ 0 := fun h ↦ hn0 (by rw [← hmul, h, zero_mul])
    have hx20 : x.2 ≠ 0 := fun h ↦ hn0 (by rw [← hmul, h, mul_zero])
    rw [ArithmeticFunction.zeta_apply_ne hx20, mul_one]
    exact (ih hx10).trans (Nat.pow_le_pow_left
      (Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 ⟨x.2, hmul.symm⟩)) r)

private theorem natAbs_mul_le {a b : ArithmeticFunction ℤ} {A B : ArithmeticFunction ℕ}
    (ha : ∀ j, (a j).natAbs ≤ A j) (hb : ∀ j, (b j).natAbs ≤ B j) (j : ℕ) :
    ((a * b) j).natAbs ≤ (A * B) j := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine (?_ : _ ≤ ∑ x ∈ j.divisorsAntidiagonal, (a x.1 * b x.2).natAbs).trans
    (Finset.sum_le_sum fun x _ ↦ by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ha x.1) (hb x.2))
  induction j.divisorsAntidiagonal using Finset.induction with
  | empty => simp
  | insert u s hus ihs =>
    rw [Finset.sum_insert hus, Finset.sum_insert hus]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ihs _)

private theorem abs_pow_le_zeta_pow {f : ArithmeticFunction ℤ}
    (hf : ∀ n : ℕ, (f n).natAbs ≤ (ζ : ArithmeticFunction ℕ) n) (r n : ℕ) :
    ((f ^ r) n).natAbs ≤ ((ζ : ArithmeticFunction ℕ) ^ r) n := by
  induction r generalizing n with
  | zero => by_cases hn1 : n = 1 <;> simp [hn1]
  | succ r ih => rw [pow_succ, pow_succ]; exact natAbs_mul_le ih hf n

private theorem natCast_natAbs_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  simpa only [Int.cast_natCast, Int.cast_abs] using
    congrArg (Int.cast (R := ℝ)) (Int.natCast_natAbs z)

private theorem natAbs_moebius_le_one (j : ℕ) : (μ j).natAbs ≤ 1 := by
  exact_mod_cast (Int.natCast_natAbs (μ j)).trans_le ArithmeticFunction.abs_moebius_le_one

private theorem natAbs_quadCharZ_le_zeta (j : ℕ) :
    (quadCharZ j).natAbs ≤ (ζ : ArithmeticFunction ℕ) j := by
  rcases eq_or_ne j 0 with rfl | hj0; · simp
  rw [ArithmeticFunction.zeta_apply_ne hj0]
  exact_mod_cast (Int.natCast_natAbs (quadCharZ j)).trans_le (abs_quadCharZ_le_one j)

private theorem abs_wilsonCofactor_le_card_divisors_pow {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn0 : n ≠ 0) :
    |(wilsonCofactor k n : ℝ)| ≤ (n.divisors.card : ℝ) ^ (k + 2 * 2 ^ (k - 1) + 1) := by
  set m := 2 ^ (k - 1)
  have hm1 : 1 ≤ m := Nat.one_le_pow (k - 1) 2 (by decide)
  have hμ_le : ∀ j : ℕ, ((μ : ArithmeticFunction ℤ) j).natAbs ≤ (ζ : ArithmeticFunction ℕ) j := by
    intro j; rcases eq_or_ne j 0 with rfl | hj0; · simp
    rw [ArithmeticFunction.zeta_apply_ne hj0]; exact natAbs_moebius_le_one j
  have hodd_le : ∀ j : ℕ, (oddMoebiusZ j).natAbs ≤ (ζ : ArithmeticFunction ℕ) j := by
    intro j; rcases eq_or_ne j 0 with rfl | hj0; · simp
    rw [ArithmeticFunction.zeta_apply_ne hj0, oddMoebiusZ, ArithmeticFunction.pmul_apply,
      oddZetaZ_apply, Int.natAbs_mul]
    have h1 := natAbs_moebius_le_one j; split_ifs <;> simp [h1]
  have hquad_le : ∀ j : ℕ, (quadCharMoebiusZ j).natAbs ≤ (ζ : ArithmeticFunction ℕ) j := by
    intro j; rcases eq_or_ne j 0 with rfl | hj0; · simp
    rw [ArithmeticFunction.zeta_apply_ne hj0, quadCharMoebiusZ, ArithmeticFunction.pmul_apply,
      Int.natAbs_mul]
    have h2 := natAbs_quadCharZ_le_zeta j; rw [ArithmeticFunction.zeta_apply_ne hj0] at h2
    exact Nat.mul_le_mul (natAbs_moebius_le_one j) h2
  have hinv_le : ∀ j : ℕ,
      (wilsonModelInv k j).natAbs ≤ ((ζ : ArithmeticFunction ℕ) ^ (2 * m)) j := fun j ↦ by
    have h2 := natAbs_mul_le (natAbs_mul_le (abs_pow_le_zeta_pow hodd_le (m - 1)) hμ_le)
      (abs_pow_le_zeta_pow hquad_le m) j
    rwa [← pow_succ, Nat.sub_add_cancel hm1, ← pow_add, ← two_mul] at h2
  let Dk : ArithmeticFunction ℕ :=
    ⟨fun j ↦ if j = 0 then 0 else j.divisors.card ^ k, rfl⟩
  have hdp_le : ∀ j : ℕ, (deltaZ.ppow k j).natAbs ≤ Dk j := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj0; · simp [Dk]
    simp only [Dk, ArithmeticFunction.coe_mk, ite_eq_right hj0]
    rw [ArithmeticFunction.ppow_apply hk, Int.natAbs_pow]
    exact Nat.pow_le_pow_left (by
      have hnn := deltaZ_nonneg j; have hleZ := twoSqDivisorDiff_le_card_divisors j
      exact_mod_cast (Int.natCast_natAbs _).trans_le ((abs_of_nonneg hnn).trans_le hleZ)) k
  have hnat : (wilsonCofactor k n).natAbs ≤ n.divisors.card ^ (k + 2 * m + 1) := by
    refine (natAbs_mul_le hdp_le hinv_le n).trans ?_
    rw [ArithmeticFunction.mul_apply]
    refine (Finset.sum_le_sum (g := fun _ ↦ n.divisors.card ^ (k + 2 * m)) fun x hx ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, ← Nat.map_div_right_divisors, Finset.card_map,
        pow_succ'])
    obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx10 : x.1 ≠ 0 := fun h ↦ hn0 (by rw [← hmul, h, zero_mul])
    have hx20 : x.2 ≠ 0 := fun h ↦ hn0 (by rw [← hmul, h, mul_zero])
    have hc1 := Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 ⟨x.2, hmul.symm⟩)
    have hc2 := Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 ⟨x.1, by rw [mul_comm, hmul]⟩)
    simp only [Dk, ArithmeticFunction.coe_mk, ite_eq_right hx10, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hc1 k)
      ((zeta_pow_le_card_divisors_pow (2 * m) hx20).trans (Nat.pow_le_pow_left hc2 (2 * m)))
  rw [← natCast_natAbs_real]; exact_mod_cast hnat

private def sqfullSqPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ ((n.factorization p - if Odd (n.factorization p) then 3 else 0) / 2)

private def sqfullCubePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with Odd (n.factorization p), p

private theorem sqfullSqPart_sq_mul_cubePart_cube {n : ℕ} (hn0 : n ≠ 0)
    (hsqf : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
    sqfullSqPart n ^ 2 * sqfullCubePart n ^ 3 = n := by
  have hcube : sqfullCubePart n ^ 3 =
      ∏ p ∈ n.primeFactors, p ^ (if Odd (n.factorization p) then 3 else 0) := by
    rw [sqfullCubePart, ← Finset.prod_pow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ ↦ ?_; split_ifs <;> simp
  rw [sqfullSqPart, ← Finset.prod_pow, hcube, ← Finset.prod_mul_distrib]
  have hprod : (∏ p ∈ n.primeFactors,
      (p ^ ((n.factorization p - if Odd (n.factorization p) then 3 else 0) / 2)) ^ 2 *
        p ^ (if Odd (n.factorization p) then 3 else 0)) =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← pow_mul, ← pow_add]; congr 1; have h2 := hsqf p hp
    by_cases hodd : Odd (n.factorization p)
    · rw [ite_eq_left hodd]; obtain ⟨q, hq⟩ := hodd; omega
    · rw [ite_eq_right hodd]; obtain ⟨q, hq⟩ := Nat.not_odd_iff_even.mp hodd; omega
  rw [hprod]
  simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0

private theorem lseriesSummable_wilsonCofactor {k : ℕ} (hk : 1 ≤ k) {s : ℂ}
    (hs : 1 / 2 < s.re) : LSeriesSummable (fun n ↦ (wilsonCofactor k n : ℂ)) s := by
  rw [LSeriesSummable, ← summable_norm_iff]
  set σ := s.re
  let ε : ℝ := (σ - 1 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hσε : 1 / 2 < σ - ε := by dsimp [ε]; linarith
  let D : ℕ := k + 2 * 2 ^ (k - 1) + 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  obtain ⟨C₀, hC₀, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow (div_pos hε hD_pos)
  let C : ℝ := C₀ ^ D
  have hC_nn : 0 ≤ C := pow_nonneg hC₀.le D
  have hcoeff : ∀ n : ℕ, n ≠ 0 → |(wilsonCofactor k n : ℝ)| ≤ C * (n : ℝ) ^ ε := fun n hn0 ↦
    (abs_wilsonCofactor_le_card_divisors_pow hk hn0).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv n) D).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
          div_mul_cancel₀ _ hD_pos.ne']))
  have hsum2 : Summable (fun a : ℕ ↦ ((a : ℝ) ^ (2 * (σ - ε)))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum3 : Summable (fun b : ℕ ↦ ((b : ℝ) ^ (3 * (σ - ε)))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  let B : ℝ := C * (∑' a : ℕ, ((a : ℝ) ^ (2 * (σ - ε)))⁻¹) *
    (∑' b : ℕ, ((b : ℝ) ^ (3 * (σ - ε)))⁻¹)
  refine summable_of_sum_le (c := B) (fun _ ↦ norm_nonneg _) fun (S : Finset ℕ) ↦ ?_
  let S' : Finset ℕ := Finset.filter (fun n : ℕ ↦ n ≠ 0 ∧ wilsonCofactor k n ≠ 0) S
  have hsum_eq : (∑ n ∈ S, ‖LSeries.term (fun m ↦ (wilsonCofactor k m : ℂ)) s n‖) =
      ∑ n ∈ S', ‖LSeries.term (fun m ↦ (wilsonCofactor k m : ℂ)) s n‖ := by
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun n : ℕ ↦ n ≠ 0 ∧ wilsonCofactor k n ≠ 0) S)]
    intro n hn hnot
    simp only [Finset.mem_filter, hn, true_and, not_and_or, Classical.not_not] at hnot
    rcases hnot with rfl | hz <;> simp [LSeries.term_def, *]
  rw [hsum_eq]
  let φ : ℕ → ℕ × ℕ := fun n ↦ (sqfullSqPart n, sqfullCubePart n)
  let w : ℕ × ℕ → ℝ := fun uv ↦
    C * (((uv.1 : ℝ) ^ (2 * (σ - ε)))⁻¹ * ((uv.2 : ℝ) ^ (3 * (σ - ε)))⁻¹)
  have hinj : Set.InjOn φ S' := by
    intro n₁ hn₁ n₂ hn₂ hφ
    obtain ⟨_, h10, h1w⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨_, h20, h2w⟩ := Finset.mem_filter.mp hn₂
    have ha : sqfullSqPart n₁ = sqfullSqPart n₂ := congrArg Prod.fst hφ
    have hb : sqfullCubePart n₁ = sqfullCubePart n₂ := congrArg Prod.snd hφ
    rw [← sqfullSqPart_sq_mul_cubePart_cube h10 (wilsonCofactor_squarefull hk h10 h1w),
      ← sqfullSqPart_sq_mul_cubePart_cube h20 (wilsonCofactor_squarefull hk h20 h2w), ha, hb]
  calc ∑ n ∈ S', ‖LSeries.term (fun m ↦ (wilsonCofactor k m : ℂ)) s n‖
      ≤ ∑ n ∈ S', w (φ n) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨_, hn0, hnw⟩ := Finset.mem_filter.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hdecomp := sqfullSqPart_sq_mul_cubePart_cube hn0 (wilsonCofactor_squarefull hk hn0 hnw)
        have ha_pos : (0 : ℝ) < (sqfullSqPart n : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hn0 (by rw [← hdecomp, h0]; simp))
        have hb_pos : (0 : ℝ) < (sqfullCubePart n : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ hn0 (by rw [← hdecomp, h0]; simp))
        rw [LSeries.norm_term_eq, ite_eq_right hn0, Complex.norm_intCast]
        have h1 : |(wilsonCofactor k n : ℝ)| / (n : ℝ) ^ s.re ≤ C * ((n : ℝ) ^ (σ - ε))⁻¹ :=
          (div_le_div_of_nonneg_right (hcoeff n hn0) (by positivity)).trans_eq
            (by rw [div_eq_mul_inv, mul_assoc, Real.rpow_sub hn_pos, inv_div, div_eq_mul_inv,
              mul_comm])
        have hncast : (n : ℝ) = (sqfullSqPart n : ℝ) ^ (2 : ℝ) *
            (sqfullCubePart n : ℝ) ^ (3 : ℝ) := by
          conv_lhs => rw [← hdecomp]
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast _ 2,
            ← Real.rpow_natCast _ 3]; norm_num
        refine h1.trans_eq ?_; dsimp only [w, φ]
        rw [hncast, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hb_pos.le, mul_inv]
    _ = ∑ uv ∈ S'.image φ, w uv := (Finset.sum_image hinj).symm
    _ ≤ ∑ uv ∈ S'.image sqfullSqPart ×ˢ S'.image sqfullCubePart, w uv := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by dsimp [w]; positivity
        intro uv huv; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp huv
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hn, Finset.mem_image_of_mem _ hn⟩
    _ = C * (∑ a ∈ S'.image sqfullSqPart, ((a : ℝ) ^ (2 * (σ - ε)))⁻¹) *
          (∑ b ∈ S'.image sqfullCubePart, ((b : ℝ) ^ (3 * (σ - ε)))⁻¹) := by
        simp only [w, Finset.sum_product, ← Finset.mul_sum]; rw [mul_assoc, ← Finset.sum_mul]
    _ ≤ B := by
        dsimp only [B]; gcongr
        · exact hsum2.sum_le_tsum _ fun _ _ ↦ by positivity
        · exact hsum3.sum_le_tsum _ fun _ _ ↦ by positivity

private theorem eulerProduct_hasProd_of_prime_zero {f : ArithmeticFunction ℂ}
    (hf : f.IsMultiplicative) (hp0 : ∀ p : ℕ, p.Prime → f p = 0) {s : ℂ}
    (hsum : LSeriesSummable (↗f) s) :
    HasProd
      (fun p : Nat.Primes ↦
        1 + ∑' ν : {ν : ℕ // 2 ≤ ν}, f ((p : ℕ) ^ ν.1) * (p : ℂ) ^ (-(ν.1 : ℂ) * s))
      (LSeries (↗f) s) := by
  have hsum_norm : Summable (fun n : ℕ ↦ ‖LSeries.term (↗f) s n‖) := summable_norm_iff.mpr hsum
  have hf1 : LSeries.term (↗f) s 1 = 1 := by simp [hf.map_one]
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      LSeries.term (↗f) s (m * n) = LSeries.term (↗f) s m * LSeries.term (↗f) s n := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm0; · simp
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    rw [LSeries.term_of_ne_zero (mul_ne_zero hm0 hn0), LSeries.term_of_ne_zero hm0,
      LSeries.term_of_ne_zero hn0, hf.map_mul_of_coprime hcop, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, mul_div_mul_comm]
  have hfun : (fun p : Nat.Primes ↦ ∑' e : ℕ, LSeries.term (↗f) s ((p : ℕ) ^ e)) =
      (fun p : Nat.Primes ↦
        1 + ∑' ν : {ν : ℕ // 2 ≤ ν}, f ((p : ℕ) ^ ν.1) * (p : ℂ) ^ (-(ν.1 : ℂ) * s)) := by
    ext p; set q : ℕ := (p : ℕ); have hqp : q.Prime := p.prop
    let gp : ℕ → ℂ := fun e ↦ LSeries.term (↗f) s (q ^ e)
    have hp_s : Summable gp :=
      (hsum_norm.comp_injective (Nat.pow_right_injective hqp.one_lt)).of_norm
    have hp_s1 : Summable (fun e : ℕ ↦ gp (e + 1)) := (summable_nat_add_iff 1).mpr hp_s
    change (∑' e : ℕ, gp e) = _
    rw [hp_s.tsum_eq_zero_add, hp_s1.tsum_eq_zero_add]
    have he0 : gp 0 = 1 := by simp [gp, hf.map_one]
    have he1 : gp 1 = 0 := by simp [gp, LSeries.term_of_ne_zero hqp.ne_zero, hp0 q hqp]
    rw [he0, zero_add, he1, zero_add]; congr 1
    let eEquiv : ℕ ≃ {ν : ℕ // 2 ≤ ν} :=
      { toFun := fun j ↦ ⟨j + 2, by omega⟩, invFun := fun ν ↦ ν.1 - 2
        left_inv := fun _ ↦ by simp, right_inv := fun ν ↦ Subtype.ext (Nat.sub_add_cancel ν.2) }
    rw [← eEquiv.tsum_eq]; refine tsum_congr fun j ↦ ?_
    dsimp [eEquiv, gp]
    rw [show j + 1 + 1 = j + 2 by omega, LSeries.term_of_ne_zero (pow_ne_zero _ hqp.ne_zero),
      div_eq_mul_inv, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_neg]
    congr 2; push_cast; ring
  rw [← hfun]; exact EulerProduct.eulerProduct_hasProd hf1 hmul hsum_norm (LSeries.term_zero _ s)

private theorem summable_prime_pow_div_of_le_zeta_pow {f : ArithmeticFunction ℤ} {r : ℕ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf_le : ∀ n, n ≠ 0 → (f n).natAbs ≤ n.divisors.card ^ r)
    (p : Nat.Primes) :
    Summable (fun e : ℕ ↦ ‖(f ((p : ℕ) ^ e) : ℝ) / ((p : ℕ) : ℝ) ^ e‖) := by
  have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_lt
  obtain ⟨C₀, _, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow
    (ε := (1 / 2 : ℝ) / (r + 1 : ℕ)) (by positivity)
  have hg : Summable (fun e : ℕ ↦ C₀ ^ (r + 1) * (((p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ e) :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num))).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun e ↦ ?_) hg
  rw [Real.norm_of_nonneg (div_nonneg (by exact_mod_cast hf_nn _) (by positivity))]
  have hne : (p : ℕ) ^ e ≠ 0 := pow_ne_zero e p.prop.ne_zero
  have hle1 : (f ((p : ℕ) ^ e) : ℝ) ≤ (((p : ℕ) ^ e).divisors.card : ℝ) ^ (r + 1) := by
    have h1 : (f ((p : ℕ) ^ e) : ℝ) = ((f ((p : ℕ) ^ e)).natAbs : ℝ) := by
      rw [natCast_natAbs_real, abs_of_nonneg (by exact_mod_cast hf_nn _)]
    have h2 := (hf_le _ hne).trans (Nat.pow_le_pow_right
      (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hne⟩) (Nat.le_succ r))
    rw [h1]; exact_mod_cast h2
  have hle2 : (((p : ℕ) ^ e).divisors.card : ℝ) ^ (r + 1) ≤
      C₀ ^ (r + 1) * (((p : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ e :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv _) _).trans_eq (by
      rw [mul_pow, ← Real.rpow_natCast ((((p : ℕ) ^ e : ℕ) : ℝ) ^ _),
        ← Real.rpow_mul (Nat.cast_nonneg _),
        div_mul_cancel₀ _ (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0), Nat.cast_pow,
        ← Real.rpow_natCast ((p : ℕ) : ℝ) e, ← Real.rpow_mul (by positivity),
        mul_comm (e : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast])
  exact (div_le_div_of_nonneg_right (hle1.trans hle2) (by positivity)).trans_eq (by
    rw [mul_div_assoc]; congr 1
    rw [← div_pow, ← Real.rpow_natCast _ e, ← Real.rpow_natCast _ e]
    congr 1; conv_lhs => rhs; rw [← Real.rpow_one ((p : ℕ) : ℝ)]
    rw [← Real.rpow_sub (by linarith)]; norm_num)

private theorem lseries_wilsonCofactor_one_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (LSeries (fun n ↦ (wilsonCofactor k n : ℂ)) 1).re ∧
      (LSeries (fun n ↦ (wilsonCofactor k n : ℂ)) 1).im = 0 := by
  have hsumC := lseriesSummable_wilsonCofactor hk (s := 1) (by norm_num)
  let fR : ℕ → ℝ := fun n ↦ if n = 0 then 0 else (wilsonCofactor k n : ℝ) / (n : ℝ)
  have htermC : ∀ n : ℕ, LSeries.term (fun m ↦ (wilsonCofactor k m : ℂ)) 1 n = (fR n : ℂ) :=
    fun n ↦ by rcases eq_or_ne n 0 with rfl | hn0 <;> simp [fR, *]
  have hsumR_norm : Summable (fun n : ℕ ↦ ‖fR n‖) :=
    (summable_norm_iff.mpr hsumC).congr fun n ↦ by rw [htermC, Complex.norm_real]
  have hLC : LSeries (fun n ↦ (wilsonCofactor k n : ℂ)) 1 = ((∑' n : ℕ, fR n : ℝ) : ℂ) := by
    rw [LSeries, tsum_congr htermC, Complex.ofReal_tsum]
  rw [hLC, Complex.ofReal_re, Complex.ofReal_im]; refine ⟨?_, rfl⟩
  have hfR1 : fR 1 = 1 := by simp [fR, (isMultiplicative_wilsonCofactor hk).map_one]
  have hfR_mul : ∀ {m n : ℕ}, m.Coprime n → fR (m * n) = fR m * fR n := by
    intro m n hcop
    rcases eq_or_ne m 0 with rfl | hm0; · simp [fR]
    rcases eq_or_ne n 0 with rfl | hn0; · simp [fR]
    simp only [fR, mul_ne_zero hm0 hn0, hm0, hn0, ↓reduceIte,
      (isMultiplicative_wilsonCofactor hk).map_mul_of_coprime hcop, Int.cast_mul, Nat.cast_mul]
    ring
  have hepR := EulerProduct.eulerProduct_hasProd hfR1 hfR_mul hsumR_norm (by simp [fR])
  have hloc_pos : ∀ p : Nat.Primes, 0 < ∑' e : ℕ, fR ((p : ℕ) ^ e) := by
    intro p
    let dSeq : ℕ → ℝ := fun e ↦ (deltaZ.ppow k ((p : ℕ) ^ e) : ℝ) / ((p : ℕ) : ℝ) ^ e
    let mSeq : ℕ → ℝ := fun e ↦ (wilsonModel k ((p : ℕ) ^ e) : ℝ) / ((p : ℕ) : ℝ) ^ e
    let gSeq : ℕ → ℝ := fun e ↦ fR ((p : ℕ) ^ e)
    have hd_sum : Summable (fun e : ℕ ↦ ‖dSeq e‖) :=
      summable_prime_pow_div_of_le_zeta_pow
        (fun n ↦ by rw [ArithmeticFunction.ppow_apply hk]; exact pow_nonneg (deltaZ_nonneg n) k)
        (fun n _ ↦ by
          rw [ArithmeticFunction.ppow_apply hk, Int.natAbs_pow]
          exact Nat.pow_le_pow_left (by
            have hnn := deltaZ_nonneg n; have hle := twoSqDivisorDiff_le_card_divisors n
            exact_mod_cast (Int.natCast_natAbs _).trans_le ((abs_of_nonneg hnn).trans_le hle)) k) p
    have hm_sum : Summable (fun e : ℕ ↦ ‖mSeq e‖) :=
      summable_prime_pow_div_of_le_zeta_pow (wilsonModel_nonneg k)
        (fun n hn0 ↦ by
          have he2_le : ∀ j, (eulerTwoFactor j).natAbs ≤ (ζ : ArithmeticFunction ℕ) j := by
            intro j; rcases eq_or_ne j 0 with rfl | hj0; · simp
            rw [ArithmeticFunction.zeta_apply_ne hj0, eulerTwoFactor_apply]; split_ifs <;> decide
          have hzeta_le : ∀ j, ((ζ : ArithmeticFunction ℤ) j).natAbs ≤
              (ζ : ArithmeticFunction ℕ) j := by
            intro j; rcases eq_or_ne j 0 with rfl | hj0; · simp
            rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hj0]; rfl
          have hd_z2 : ∀ j, (deltaZ j).natAbs ≤ ((ζ : ArithmeticFunction ℕ) ^ 2) j := fun j ↦ by
            simpa [deltaZ, twoSqDivisorDiff_eq, sq] using
              natAbs_mul_le hzeta_le natAbs_quadCharZ_le_zeta j
          have hd_pow : ∀ r j,
              ((deltaZ ^ r) j).natAbs ≤ (((ζ : ArithmeticFunction ℕ) ^ 2) ^ r) j := fun r ↦ by
            induction r with
            | zero => intro j; by_cases hj1 : j = 1 <;> simp [hj1]
            | succ r ihr => intro j; rw [pow_succ, pow_succ]; exact natAbs_mul_le ihr hd_z2 j
          have hm_z := natAbs_mul_le (abs_pow_le_zeta_pow he2_le (2 ^ (k - 1) - 1))
            (hd_pow (2 ^ (k - 1))) n
          rw [← pow_mul, ← pow_add] at hm_z
          exact hm_z.trans (zeta_pow_le_card_divisors_pow _ hn0)) p
    have hg_sum : Summable (fun e : ℕ ↦ ‖gSeq e‖) :=
      hsumR_norm.comp_injective (Nat.pow_right_injective p.prop.one_lt)
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hm_sum hg_sum
    have hantidiag : (∑' e : ℕ, ∑ ij ∈ Finset.antidiagonal e, mSeq ij.1 * gSeq ij.2) =
        ∑' e : ℕ, dSeq e := by
      refine tsum_congr fun e ↦ ?_
      have hid := congrArg (fun f : ArithmeticFunction ℤ ↦ f ((p : ℕ) ^ e))
        (wilsonModel_mul_wilsonCofactor k)
      rw [mul_prime_pow_int _ _ p.prop e] at hid
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ mSeq i * gSeq j)]
      have hterm_eq : ∀ i ∈ Finset.range (e + 1), mSeq i * gSeq (e - i) =
          ((wilsonModel k ((p : ℕ) ^ i) : ℝ) * (wilsonCofactor k ((p : ℕ) ^ (e - i)) : ℝ)) /
            ((p : ℕ) : ℝ) ^ e := by
        intro i hi
        have hie : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [mSeq, gSeq, fR, pow_ne_zero (e - i) p.prop.ne_zero, ↓reduceIte, Nat.cast_pow]
        rw [show ((p : ℕ) : ℝ) ^ e = ((p : ℕ) : ℝ) ^ i * ((p : ℕ) : ℝ) ^ (e - i) by
          rw [← pow_add, Nat.add_sub_of_le hie]]; ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div]
      have hidR : (∑ i ∈ Finset.range (e + 1),
          (wilsonModel k ((p : ℕ) ^ i) : ℝ) * (wilsonCofactor k ((p : ℕ) ^ (e - i)) : ℝ)) =
          (deltaZ.ppow k ((p : ℕ) ^ e) : ℝ) := by exact_mod_cast hid
      rw [hidR]
    rw [hantidiag] at hcauchy
    have hd_pos : 0 < ∑' e : ℕ, dSeq e := by
      rw [hd_sum.of_norm.tsum_eq_zero_add]
      have hd0 : dSeq 0 = 1 := by simp [dSeq, isMultiplicative_deltaZ.ppow.map_one]
      have htail : 0 ≤ ∑' e : ℕ, dSeq (e + 1) := tsum_nonneg fun e ↦ div_nonneg (by
        rw [ArithmeticFunction.ppow_apply hk, Int.cast_pow]
        exact pow_nonneg (by exact_mod_cast deltaZ_nonneg _) k) (by positivity)
      linarith
    have hm_pos : 0 < ∑' e : ℕ, mSeq e := by
      rw [hm_sum.of_norm.tsum_eq_zero_add]
      have hm0 : mSeq 0 = 1 := by simp [mSeq, (isMultiplicative_wilsonModel k).map_one]
      have htail : 0 ≤ ∑' e : ℕ, mSeq (e + 1) :=
        tsum_nonneg fun e ↦ div_nonneg (by exact_mod_cast wilsonModel_nonneg k _) (by positivity)
      linarith
    nlinarith
  let gpNorm : Nat.Primes → ℕ → ℝ := fun p e ↦ ‖fR ((p : ℕ) ^ e)‖
  have hgp_sum2 : ∀ p : Nat.Primes, Summable (fun e : ℕ ↦ gpNorm p (e + 2)) := fun p ↦
    (summable_nat_add_iff (f := gpNorm p) 2).mpr
      (hsumR_norm.comp_injective (Nat.pow_right_injective p.prop.one_lt))
  let u : Nat.Primes → ℝ := fun p ↦ (∑' e : ℕ, fR ((p : ℕ) ^ e)) - 1
  have hu_bound : ∀ p : Nat.Primes, ‖u p‖ ≤ ∑' e : ℕ, gpNorm p (e + 2) := by
    intro p; let gp : ℕ → ℝ := fun e ↦ fR ((p : ℕ) ^ e)
    have hp_s : Summable gp :=
      (hsumR_norm.comp_injective (Nat.pow_right_injective p.prop.one_lt)).of_norm
    have hp_s1 : Summable (fun e : ℕ ↦ gp (e + 1)) := (summable_nat_add_iff 1).mpr hp_s
    have hsplit : (∑' e : ℕ, gp e) = 1 + ∑' e : ℕ, gp (e + 2) := by
      rw [hp_s.tsum_eq_zero_add, hp_s1.tsum_eq_zero_add]
      have hf1_0 : gp 1 = 0 := by simp [gp, fR, p.prop.ne_zero, wilsonCofactor_prime hk p.prop]
      simp [gp, hfR1, hf1_0]
    rw [show u p = ∑' e : ℕ, gp (e + 2) by dsimp [u, gp] at hsplit ⊢; linarith]
    exact norm_tsum_le_tsum_norm (hgp_sum2 p)
  have hu_sum : Summable (fun p : Nat.Primes ↦ ‖u p‖) := by
    refine summable_of_sum_le (c := ∑' n : ℕ, ‖fR n‖) (fun _ ↦ norm_nonneg _) fun T ↦ ?_
    have hinj_pe : Set.InjOn (fun pe : Nat.Primes × ℕ ↦ (pe.1 : ℕ) ^ (pe.2 + 2))
        ((T : Set Nat.Primes) ×ˢ Set.univ) := by
      rintro ⟨p₁, e₁⟩ _ ⟨p₂, e₂⟩ _ heq; dsimp only at heq
      have hdvd : (p₁ : ℕ) ∣ (p₂ : ℕ) ^ (e₂ + 2) := ⟨(p₁ : ℕ) ^ (e₁ + 1), by rw [← pow_succ', heq]⟩
      have hp_eq : p₁ = p₂ := Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq p₁.prop p₂.prop).mp (p₁.prop.dvd_of_dvd_pow hdvd))
      subst hp_eq
      exact Prod.ext rfl (Nat.add_right_cancel (Nat.pow_right_injective p₁.prop.one_lt heq))
    refine (Finset.sum_le_sum fun p _ ↦ hu_bound p).trans ?_
    rw [← Summable.tsum_finsetSum fun p (_ : p ∈ T) ↦ hgp_sum2 p]
    refine Real.tsum_le_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun E ↦ ?_
    have hsubE : ((T ×ˢ E : Finset (Nat.Primes × ℕ)) : Set (Nat.Primes × ℕ)) ⊆
        (T : Set Nat.Primes) ×ˢ Set.univ := fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_product] at hx; exact ⟨hx.1, trivial⟩
    rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_image (f := fun n : ℕ ↦ ‖fR n‖)
      (hinj_pe.mono hsubE)]
    exact hsumR_norm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
  rw [show ∑' n : ℕ, fR n = ∏' p : Nat.Primes, (1 + u p) by
    rw [← hepR.tprod_eq]; exact tprod_congr fun p ↦ by dsimp [u]; ring]
  exact lt_of_le_of_ne (tprod_nonneg fun p ↦ by have := hloc_pos p; dsimp [u]; linarith)
    (tprod_one_add_ne_zero_of_summable (fun p ↦ by have := hloc_pos p; dsimp [u]; linarith)
      hu_sum).symm

private theorem lseriesSummable_eulerTwoFactor (s : ℂ) :
    LSeriesSummable (↗(eulerTwoFactor : ArithmeticFunction ℂ)) s := by
  refine summable_of_ne_finset_zero (s := ({1, 2} : Finset ℕ)) fun n hn ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rcases eq_or_ne n 0 with rfl | hn0 <;> simp [LSeries.term_of_ne_zero, *]

private theorem lseries_eulerTwoFactor (s : ℂ) :
    LSeries (↗(eulerTwoFactor : ArithmeticFunction ℂ)) s = 1 - (2 : ℂ) ^ (-s) := by
  rw [LSeries, tsum_eq_sum (s := ({1, 2} : Finset ℕ)) fun n hn ↦ ?_]
  · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [LSeries.term_of_ne_zero, Complex.cpow_neg, sub_eq_add_neg, div_eq_mul_inv]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases eq_or_ne n 0 with rfl | hn0 <;> simp [LSeries.term_of_ne_zero, *]

private theorem lseriesSummable_pow {f : ArithmeticFunction ℂ} {s : ℂ} (hf : LSeriesSummable ↗f s)
    (r : ℕ) : LSeriesSummable (↗(f ^ r)) s ∧ LSeries (↗(f ^ r)) s = (LSeries ↗f s) ^ r := by
  induction r with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_, ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn0 <;>
        simp [LSeries.term_of_ne_zero, ArithmeticFunction.one_apply,
          Finset.mem_singleton.not.mp hn, *]
    · rw [pow_zero, pow_zero, LSeries, tsum_eq_single 1 fun n hn1 ↦ ?_]; · simp
      rcases eq_or_ne n 0 with rfl | hn0 <;>
        simp [LSeries.term_of_ne_zero, ArithmeticFunction.one_apply_ne, *]
  | succ r ihr =>
    rw [pow_succ, pow_succ]
    exact ⟨ArithmeticFunction.LSeriesSummable_mul ihr.1 hf,
      (ArithmeticFunction.LSeries_mul' ihr.1 hf).trans (by rw [ihr.2])⟩

private theorem intCoe_pow (f : ArithmeticFunction ℤ) (r : ℕ) :
    ((f ^ r : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) = (f : ArithmeticFunction ℂ) ^ r := by
  induction r with
  | zero => simp
  | succ r ihr => rw [pow_succ, pow_succ, ArithmeticFunction.intCoe_mul, ihr]

/-- Prime-dependent Dirichlet-series factorization of $\sum_{n=1}^\infty r(n)^k n^{-s}$ ($k \ge 1$):
the multiplicative cofactor `wilsonCofactor k` vanishes at all primes, has an absolutely convergent
Dirichlet series and Euler product on $\mathrm{Re}(s) > 1/2$, takes a strictly positive real value
at $s = 1$, and satisfies
$\sum_{n=1}^\infty r(n)^k n^{-s} =
4^k (1 - 2^{-s})^{2^{k-1}-1} (\zeta(s)\eta(s))^{2^{k-1}} \phi_k(s)$
for all $\mathrm{Re}(s) > 1$. -/
theorem wilson_twoSqReprCount_pow_lseries {k : ℕ} (hk : 1 ≤ k) :
    (∀ p : ℕ, p.Prime → wilsonCofactor k p = 0) ∧
    (∀ ν : ℕ, 1 ≤ ν → wilsonCofactor k (2 ^ ν) = 0) ∧
    (∀ s : ℂ, 1 / 2 < s.re → LSeriesSummable (fun n ↦ (wilsonCofactor k n : ℂ)) s) ∧
    (∀ s : ℂ, 1 / 2 < s.re →
      HasProd
        (fun p : Nat.Primes ↦
          1 + ∑' ν : {ν : ℕ // 2 ≤ ν},
            (wilsonCofactor k ((p : ℕ) ^ ν.1) : ℂ) * (p : ℂ) ^ (-(ν.1 : ℂ) * s))
        (LSeries (fun n ↦ (wilsonCofactor k n : ℂ)) s)) ∧
    0 < (LSeries (fun n ↦ (wilsonCofactor k n : ℂ)) 1).re ∧
    (LSeries (fun n ↦ (wilsonCofactor k n : ℂ)) 1).im = 0 ∧
    (∀ s : ℂ, 1 < s.re →
      LSeries (fun n ↦ (twoSqReprCount n : ℂ) ^ k) s =
        (4 : ℂ) ^ k * (1 - (2 : ℂ) ^ (-s)) ^ (2 ^ (k - 1) - 1) *
          (riemannZeta s * dirichletEtaFour s) ^ (2 ^ (k - 1)) *
          LSeries (fun n ↦ (wilsonCofactor k n : ℂ)) s) := by
  have hcof_coe_sum : ∀ {s : ℂ}, 1 / 2 < s.re →
      LSeriesSummable (↗(wilsonCofactor k : ArithmeticFunction ℂ)) s := fun {s} hs ↦
    (LSeriesSummable_congr s fun {_} _ ↦ rfl).mpr (lseriesSummable_wilsonCofactor hk hs)
  refine ⟨fun p hp ↦ wilsonCofactor_prime hk hp, fun ν hν ↦ wilsonCofactor_two_pow hk hν,
    fun s hs ↦ lseriesSummable_wilsonCofactor hk hs,
    fun s hs ↦ by
      have hep := eulerProduct_hasProd_of_prime_zero
        (f := (wilsonCofactor k : ArithmeticFunction ℂ))
        (isMultiplicative_wilsonCofactor hk).intCast
        (fun p hp ↦ by simp [wilsonCofactor_prime hk hp]) (hcof_coe_sum hs)
      rwa [LSeries_congr (fun {_} _ ↦ rfl) s] at hep,
    (lseries_wilsonCofactor_one_pos hk).1, (lseries_wilsonCofactor_one_pos hk).2, fun s hs ↦ ?_⟩
  have hzeta_sum : LSeriesSummable (↗(ζ : ArithmeticFunction ℂ)) s :=
    (LSeriesSummable_congr s fun {n} hn ↦ by simp [hn]).mpr (LSeriesSummable_one_iff.mpr hs)
  have hzeta_val : LSeries (↗(ζ : ArithmeticFunction ℂ)) s = riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs]; exact LSeries_congr (fun {n} hn ↦ by simp [hn]) s
  have hquad_sum : LSeriesSummable (↗(quadCharZ : ArithmeticFunction ℂ)) s := by
    rw [LSeriesSummable, ← summable_norm_iff]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ LSeries.norm_term_le s ?_)
      (summable_norm_iff.mpr (LSeriesSummable_one_iff.mpr hs))
    rw [ArithmeticFunction.intCoe_apply, Complex.norm_intCast, ← Int.cast_abs, Pi.one_apply,
      norm_one]
    exact_mod_cast abs_quadCharZ_le_one n
  have hdelta_cast : (deltaZ : ArithmeticFunction ℂ) =
      (ζ : ArithmeticFunction ℂ) * (quadCharZ : ArithmeticFunction ℂ) := by
    rw [deltaZ, twoSqDivisorDiff_eq, ArithmeticFunction.intCoe_mul]; simp
  have hdelta_sum : LSeriesSummable (↗(deltaZ : ArithmeticFunction ℂ)) s := by
    rw [hdelta_cast]; exact ArithmeticFunction.LSeriesSummable_mul hzeta_sum hquad_sum
  have hdelta_val : LSeries (↗(deltaZ : ArithmeticFunction ℂ)) s =
      riemannZeta s * dirichletEtaFour s := by
    rw [hdelta_cast, ArithmeticFunction.LSeries_mul' hzeta_sum hquad_sum, hzeta_val]; rfl
  have hm1 := lseriesSummable_pow (lseriesSummable_eulerTwoFactor s) (2 ^ (k - 1) - 1)
  have hm2 := lseriesSummable_pow hdelta_sum (2 ^ (k - 1))
  have hmodel_cast : (wilsonModel k : ArithmeticFunction ℂ) =
      (eulerTwoFactor : ArithmeticFunction ℂ) ^ (2 ^ (k - 1) - 1) *
        (deltaZ : ArithmeticFunction ℂ) ^ (2 ^ (k - 1)) := by
    rw [wilsonModel, ArithmeticFunction.intCoe_mul, intCoe_pow, intCoe_pow]
  have hmodel_sum : LSeriesSummable (↗(wilsonModel k : ArithmeticFunction ℂ)) s := by
    rw [hmodel_cast]; exact ArithmeticFunction.LSeriesSummable_mul hm1.1 hm2.1
  have hppow_val : LSeries (↗(deltaZ.ppow k : ArithmeticFunction ℂ)) s =
      (1 - (2 : ℂ) ^ (-s)) ^ (2 ^ (k - 1) - 1) *
        (riemannZeta s * dirichletEtaFour s) ^ (2 ^ (k - 1)) *
        LSeries (fun n ↦ (wilsonCofactor k n : ℂ)) s := by
    rw [← wilsonModel_mul_wilsonCofactor k, ArithmeticFunction.intCoe_mul,
      ArithmeticFunction.LSeries_mul' hmodel_sum (hcof_coe_sum (by linarith)),
      hmodel_cast, ArithmeticFunction.LSeries_mul' hm1.1 hm2.1, hm1.2, hm2.2,
      lseries_eulerTwoFactor, hdelta_val]
    exact congrArg (_ * ·) (LSeries_congr (fun {_} _ ↦ rfl) s)
  have hlhs : LSeries (fun n ↦ (twoSqReprCount n : ℂ) ^ k) s =
      (4 : ℂ) ^ k * LSeries (↗(deltaZ.ppow k : ArithmeticFunction ℂ)) s := by
    rw [LSeries, LSeries, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0; · simp
    rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.ppow_apply hk, show (twoSqReprCount n : ℂ) = 4 * (deltaZ n : ℂ) by
        exact_mod_cast twoSqDivisorDiff_eq_twoSqReprCount (Nat.one_le_iff_ne_zero.mpr hn0),
      mul_pow, Int.cast_pow, mul_div_assoc]
  rw [hlhs, hppow_val]; ring

private theorem wilsonCofactor_two_nine : wilsonCofactor 2 9 = -1 := by
  have hid := congrArg (fun f : ArithmeticFunction ℤ ↦ f (3 ^ 2))
    (mul_comm (wilsonModel 2) (wilsonCofactor 2) ▸ wilsonModel_mul_wilsonCofactor 2)
  rw [mul_prime_pow_int _ _ Nat.prime_three 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, ArithmeticFunction.ppow_apply (by decide : 0 < 2)] at hid
  have hq3 : quadCharZ 3 = -1 := by simpa [quadCharZ] using kroneckerSym_neg_four_mod_four 3
  have hd3 : deltaZ 3 = 0 := by
    have := deltaZ_prime_pow Nat.prime_three 1
    rw [pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, hq3] at this; omega
  have hd9 : deltaZ 9 = 1 := by
    have := deltaZ_prime_pow Nat.prime_three 2
    rw [show 3 ^ 2 = 9 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hq3] at this; norm_num at this; exact this
  have hm9 : wilsonModel 2 9 = 2 := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide,
      wilsonModel_odd_prime_pow 2 Nat.prime_three (by decide) 2,
      show 2 ^ (2 - 1) = 2 by decide, sq, mul_prime_pow_int _ _ Nat.prime_three 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [isMultiplicative_deltaZ.map_one, hd3, hd9]
  have hm3 : wilsonModel 2 3 = 0 := by
    rw [show (3 : ℕ) = 3 ^ 1 by decide,
      wilsonModel_odd_prime_pow 2 Nat.prime_three (by decide) 1,
      show 2 ^ (2 - 1) = 2 by decide, pow_one,
      pow_apply_prime_of_map_one isMultiplicative_deltaZ Nat.prime_three, hd3]; simp
  have hc1 : wilsonCofactor 2 1 = 1 :=
    (isMultiplicative_wilsonCofactor (k := 2) (by decide)).map_one
  have hc3 : wilsonCofactor 2 3 = 0 := wilsonCofactor_prime (k := 2) (by decide) Nat.prime_three
  simp only [pow_zero, pow_one, show 3 ^ 2 = 9 by decide, Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 by decide, (isMultiplicative_wilsonModel 2).map_one] at hid
  rw [hc1, hm9, hc3, hm3, hd9] at hid; omega

/-- **Counterexample to prime-independent Euler-factor coefficients**: at $k = 2$, no sequence
$a : \mathbb{N} \to \mathbb{C}$ independent of $p$ yields a convergent Euler product
$\phi(s) = \prod_p \bigl(1 + \sum_{\nu=2}^\infty a_\nu p^{-\nu s}\bigr)$ satisfying
$\sum_{n=1}^\infty r(n)^2 n^{-s} = 16 (1 - 2^{-s}) (\zeta(s)\eta(s))^2 \phi(s)$ for all $s > 1$. -/
theorem not_exists_prime_independent_wilson_coeffs :
    ¬ ∃ a : ℕ → ℂ, ∀ s : ℝ, 1 < s →
      Multipliable
        (fun p : Nat.Primes ↦
          1 + ∑' ν : {ν : ℕ // 2 ≤ ν}, a ν.1 * (p : ℂ) ^ (-(ν.1 : ℂ) * (s : ℂ))) ∧
      LSeries (fun n ↦ (twoSqReprCount n : ℂ) ^ 2) (s : ℂ) =
        16 * (1 - (2 : ℂ) ^ (-(s : ℂ))) *
          (riemannZeta (s : ℂ) * dirichletEtaFour (s : ℂ)) ^ 2 *
          ∏' p : Nat.Primes,
            (1 + ∑' ν : {ν : ℕ // 2 ≤ ν}, a ν.1 * (p : ℂ) ^ (-(ν.1 : ℂ) * (s : ℂ))) := by
  rintro ⟨a, ha⟩
  let φ : ℝ → ℂ := fun s ↦ ∏' p : Nat.Primes,
    (1 + ∑' ν : {ν : ℕ // 2 ≤ ν}, a ν.1 * (p : ℂ) ^ (-(ν.1 : ℂ) * (s : ℂ)))
  have hφ_eq : ∀ s : ℝ, 1 < s → φ s = LSeries (fun n ↦ (wilsonCofactor 2 n : ℂ)) (s : ℂ) := by
    intro s hs; have hsC : 1 < (s : ℂ).re := by simpa using hs
    have h2 := (wilson_twoSqReprCount_pow_lseries (k := 2) (by decide)).2.2.2.2.2.2 (s : ℂ) hsC
    norm_num at h2
    have h2ne : 1 - (2 : ℂ) ^ (-(s : ℂ)) ≠ 0 := fun h0 ↦ by
      have hn : ‖((2 : ℕ) : ℂ) ^ (-(s : ℂ))‖ < 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (by decide), Complex.neg_re, Complex.ofReal_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      simp only [Nat.cast_ofNat] at hn; rw [(sub_eq_zero.mp h0).symm, norm_one] at hn; linarith
    have hD4 : (-4 : ℤ) ≡ 0 [ZMOD 4] ∨ (-4 : ℤ) ≡ 1 [ZMOD 4] := Or.inl (by decide)
    let χ4 : DirichletCharacter ℂ 4 := TauCeti.kroneckerChar ℂ (-4) hD4 (by decide)
    have heta_ne : dirichletEtaFour (s : ℂ) ≠ 0 := by
      have hχ_eq : ∀ {n : ℕ}, n ≠ 0 → (TauCeti.kroneckerSym (-4) (n : ℤ) : ℂ) = χ4 n := by
        intro n _; dsimp [χ4]; rw [TauCeti.kroneckerChar_natCast]
      rw [dirichletEtaFour_def, LSeries_congr hχ_eq]
      exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ4 hsC
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) h2ne)
      (pow_ne_zero 2 (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hsC) heta_ne)))
      (((ha s hs).2).symm.trans h2)
  have habs_g2 : LSeries.abscissaOfAbsConv (fun n ↦ (wilsonCofactor 2 n : ℂ)) < ⊤ :=
    lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le
      (lseriesSummable_wilsonCofactor (k := 2) (by decide) (s := 1) (by norm_num)))
      (EReal.coe_lt_top _)
  by_cases hconv : ∃ M : ℝ, 1 < M ∧
      Summable (fun ν : {ν : ℕ // 2 ≤ ν} ↦ ‖a ν.1‖ * M ^ (-(ν.1 : ℝ)))
  · obtain ⟨M, hM1, hMsum⟩ := hconv
    let hA : ArithmeticFunction ℂ :=
      { toFun := fun n ↦ if n = 0 then 0
          else ∏ p ∈ n.primeFactors, if n.factorization p = 1 then 0 else a (n.factorization p)
        map_zero' := rfl }
    have hA_mult : hA.IsMultiplicative := by
      refine ⟨by simp [hA], fun {m n} hcop ↦ ?_⟩
      rcases eq_or_ne m 0 with rfl | hm0; · simp [hA]
      rcases eq_or_ne n 0 with rfl | hn0; · simp [hA]
      simp only [hA, ArithmeticFunction.coe_mk, ite_eq_right (mul_ne_zero hm0 hn0),
        ite_eq_right hm0, ite_eq_right hn0, hcop.primeFactors_mul,
        Finset.prod_union hcop.disjoint_primeFactors]
      congr 1
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hfn := Nat.factorization_eq_zero_of_not_dvd (n := n) (p := p) fun hd ↦
          Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn0⟩)
        rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, hfn, add_zero]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hfm := Nat.factorization_eq_zero_of_not_dvd (n := m) (p := p) fun hd ↦
          Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm0⟩)
        rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, hfm, zero_add]
    have hA_pp : ∀ {p : ℕ}, p.Prime → ∀ {e : ℕ}, 1 ≤ e →
        hA (p ^ e) = if e = 1 then 0 else a e := fun {p} hp {e} he ↦ by
      have he0 : e ≠ 0 := by omega
      simp only [hA, ArithmeticFunction.coe_mk, ite_eq_right (pow_ne_zero e hp.ne_zero),
        Nat.primeFactors_pow p he0, hp.primeFactors, Finset.prod_singleton,
        hp.factorization_pow, Finsupp.single_eq_same]
    let B : ℝ := max 1 (∑' ν : {ν : ℕ // 2 ≤ ν}, ‖a ν.1‖ * M ^ (-(ν.1 : ℝ)))
    have hB1 : 1 ≤ B := le_max_left _ _
    let α₀ : ℝ := Real.log (B * M) / Real.log 2
    have hα₀_nn : 0 ≤ α₀ :=
      div_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_nonneg one_le_two)
    have hhA_sum : ∀ s : ℝ, α₀ + 2 ≤ s → LSeriesSummable (↗hA) (s : ℂ) := by
      intro s hs; rw [LSeriesSummable, ← summable_norm_iff]
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s - α₀))
      rcases eq_or_ne n 0 with rfl | hn0; · simp [Real.zero_rpow (by linarith : s - α₀ ≠ 0)]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hhA_bd : ‖hA n‖ ≤ (n : ℝ) ^ α₀ := by
        rw [hA_mult.multiplicative_factorization hA hn0, Finsupp.prod, Nat.support_factorization,
          norm_prod, show (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) by
            rw [← Nat.cast_prod]; exact congrArg Nat.cast (by
              simpa only [Finsupp.prod, Nat.support_factorization] using
                (Nat.prod_factorization_pow_eq_self hn0).symm),
          ← Real.finsetProd_rpow _ _ fun _ _ ↦ Nat.cast_nonneg _]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have he1 := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
        rw [hA_pp hpp he1]
        by_cases he_eq1 : n.factorization p = 1
        · rw [ite_eq_left he_eq1, norm_zero]; positivity
        · rw [ite_eq_right he_eq1]
          have hleB : ‖a (n.factorization p)‖ * M ^ (-(n.factorization p : ℝ)) ≤ B :=
            (hMsum.le_tsum ⟨n.factorization p, by omega⟩ fun _ _ ↦ by positivity).trans
              (le_max_right _ _)
          have hMpos : 0 < M ^ (n.factorization p : ℝ) := Real.rpow_pos_of_pos (by linarith) _
          have ha_le : ‖a (n.factorization p)‖ ≤ B * M ^ (n.factorization p : ℝ) := by
            have hm := mul_le_mul_of_nonneg_right hleB hMpos.le
            rwa [mul_assoc, ← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero,
              mul_one] at hm
          have h2α : B * M = (2 : ℝ) ^ α₀ := by
            dsimp [α₀]; rw [Real.rpow_def_of_pos two_pos,
              mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by nlinarith)]
          calc ‖a (n.factorization p)‖
              ≤ (B * M) ^ (n.factorization p : ℝ) := ha_le.trans (by
                rw [Real.mul_rpow (by linarith) (by linarith)]
                refine mul_le_mul_of_nonneg_right ?_ hMpos.le
                conv_lhs => rw [← Real.rpow_one B]
                exact Real.rpow_le_rpow_of_exponent_le hB1 (by exact_mod_cast he1))
            _ = ((2 ^ n.factorization p : ℕ) : ℝ) ^ α₀ := by
                rw [h2α, ← Real.rpow_mul two_pos.le, mul_comm α₀, Real.rpow_mul two_pos.le,
                  Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
            _ ≤ ((p ^ n.factorization p : ℕ) : ℝ) ^ α₀ :=
                Real.rpow_le_rpow (by positivity)
                  (by exact_mod_cast Nat.pow_le_pow_left hpp.two_le _) hα₀_nn
      rw [LSeries.norm_term_eq, ite_eq_right hn0, Complex.ofReal_re]
      exact (div_le_div_of_nonneg_right hhA_bd (by positivity)).trans_eq
        (by rw [Real.rpow_sub hn_pos, inv_div])
    have habs_hA : LSeries.abscissaOfAbsConv (↗hA) < ⊤ :=
      lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le (hhA_sum (α₀ + 2) le_rfl))
        (EReal.coe_lt_top _)
    have hev : (fun s : ℝ ↦ LSeries (↗hA) (s : ℂ)) =ᶠ[Filter.atTop]
        (fun s : ℝ ↦ LSeries (fun n ↦ (wilsonCofactor 2 n : ℂ)) (s : ℂ)) := by
      filter_upwards [eventually_ge_atTop (α₀ + 2)] with s hs
      have hep := (eulerProduct_hasProd_of_prime_zero hA_mult
        (fun p hp ↦ by simpa using hA_pp hp (e := 1) le_rfl) (hhA_sum s hs)).tprod_eq
      refine (?_ : φ s = LSeries (↗hA) (s : ℂ)).symm.trans (hφ_eq s (by linarith))
      rw [← hep]; dsimp [φ]
      refine tprod_congr fun p ↦ congrArg (1 + ·) (tsum_congr fun ν ↦ ?_)
      rw [hA_pp p.prop (by have := ν.2; omega), ite_eq_right (by have := ν.2; omega)]
    have h4 := LSeries.eq_of_LSeries_eventually_eq habs_hA habs_g2 hev (n := 4) (by decide)
    have h9 := LSeries.eq_of_LSeries_eventually_eq habs_hA habs_g2 hev (n := 9) (by decide)
    have ha2_0 : a 2 = 0 := by
      have hh4 : hA 4 = a 2 := by simpa using hA_pp Nat.prime_two (e := 2) (by decide)
      have hg4 : (wilsonCofactor 2 4 : ℂ) = 0 := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, wilsonCofactor_two_pow (by decide) (by decide)]
        norm_num
      exact hh4.symm.trans (h4.trans hg4)
    have ha2_m1 : a 2 = -1 := by
      have hh9 : hA 9 = a 2 := by simpa using hA_pp Nat.prime_three (e := 2) (by decide)
      have hg9 : (wilsonCofactor 2 9 : ℂ) = -1 := by rw [wilsonCofactor_two_nine]; norm_num
      exact hh9.symm.trans (h9.trans hg9)
    rw [ha2_0] at ha2_m1; norm_num at ha2_m1
  · push Not at hconv
    have hφ_one : ∀ s : ℝ, 1 < s → φ s = LSeries (↗(1 : ArithmeticFunction ℂ)) (s : ℂ) := by
      intro s hs
      have htsum0 : ∀ p : Nat.Primes,
          (∑' ν : {ν : ℕ // 2 ≤ ν}, a ν.1 * (p : ℂ) ^ (-(ν.1 : ℂ) * (s : ℂ))) = 0 :=
        fun p ↦ tsum_eq_zero_of_not_summable fun hsum ↦
          hconv (((p : ℕ) : ℝ) ^ s)
            (Real.one_lt_rpow (by exact_mod_cast p.prop.one_lt) (by linarith))
            ((summable_norm_iff.mpr hsum).congr fun ν ↦ by
              rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos,
                show (-(ν.1 : ℂ) * (s : ℂ)).re = -(ν.1 : ℝ) * s by simp,
                ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (-(ν.1 : ℝ)) s,
                Real.rpow_mul (Nat.cast_nonneg _)])
      rw [show LSeries (↗(1 : ArithmeticFunction ℂ)) (s : ℂ) = 1 by
        rw [LSeries, tsum_eq_single 1]; · simp
        intro n hn1; rcases eq_or_ne n 0 with rfl | hn0 <;>
          simp [LSeries.term_of_ne_zero, ArithmeticFunction.one_apply_ne, *]]
      dsimp [φ]; simp_rw [htsum0, add_zero, tprod_one]
    have habs_one : LSeries.abscissaOfAbsConv (↗(1 : ArithmeticFunction ℂ)) < ⊤ := by
      refine lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le (s := (1 : ℂ))
        (summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_)) (EReal.coe_lt_top 1)
      rcases eq_or_ne n 0 with rfl | hn0 <;>
        simp [LSeries.term_of_ne_zero, ArithmeticFunction.one_apply_ne
          (Finset.mem_singleton.not.mp hn), *]
    have hev : (fun s : ℝ ↦ LSeries (↗(1 : ArithmeticFunction ℂ)) (s : ℂ)) =ᶠ[Filter.atTop]
        (fun s : ℝ ↦ LSeries (fun n ↦ (wilsonCofactor 2 n : ℂ)) (s : ℂ)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
      exact (hφ_one s hs).symm.trans (hφ_eq s hs)
    have h9 := LSeries.eq_of_LSeries_eventually_eq habs_one habs_g2 hev (n := 9) (by decide)
    simp only [ArithmeticFunction.one_apply_ne (by decide : (9 : ℕ) ≠ 1), wilsonCofactor_two_nine,
      Int.cast_neg, Int.cast_one] at h9
    norm_num at h9


/-- Real coercion of `twoSqDivisorDiff` as the Dirichlet convolution $\zeta \ast \chi_{-4}$. -/
theorem twoSqDivisorDiff_coe_real :
    (twoSqDivisorDiff : ArithmeticFunction ℝ) =
      (ζ : ArithmeticFunction ℝ) * ModularForm.quadCharArith (-4) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn0; · simp
  rw [ArithmeticFunction.intCoe_apply, twoSqDivisorDiff_eq, ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.coe_zeta_mul_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun d hd ↦
    (ModularForm.quadCharArith_apply (-4) (Nat.pos_of_mem_divisors hd).ne').symm

/-- Existence of an absolutely convergent cofactor $h_k$ on $\mathrm{Re}(s) > 1/2$ satisfying
$h_k \ast \delta^{\ast 2^{k-1}} = \delta^k$ and $\sum_{d \ge 1} h_k(d) / d > 0$. -/
theorem exists_cofactor_conv_twoSqDivisorDiff_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃ hZ : ArithmeticFunction ℤ,
      hZ * twoSqDivisorDiff ^ (2 ^ (k - 1)) = twoSqDivisorDiff.ppow k ∧
      Summable (fun d : ℕ ↦ |(hZ d : ℝ)| / (d : ℝ) ^ (3 / 4 : ℝ)) ∧
      Summable (fun d : ℕ ↦ |(hZ d : ℝ)| / (d : ℝ)) ∧
      0 < ∑' d : ℕ, (hZ d : ℝ) / (d : ℝ) := by
  set m := 2 ^ (k - 1)
  let hZ : ArithmeticFunction ℤ := eulerTwoFactor ^ (m - 1) * wilsonCofactor k
  have hZ_id : hZ * twoSqDivisorDiff ^ m = twoSqDivisorDiff.ppow k := by
    rw [show hZ * twoSqDivisorDiff ^ m = wilsonModel k * wilsonCofactor k by
      dsimp [hZ, wilsonModel]; ring, wilsonModel_mul_wilsonCofactor]
  have hhC_sum : ∀ {s : ℂ}, 1 / 2 < s.re →
      LSeriesSummable (↗(hZ : ArithmeticFunction ℂ)) s ∧
        LSeries (↗(hZ : ArithmeticFunction ℂ)) s =
          (1 - (2 : ℂ) ^ (-s)) ^ (m - 1) *
            LSeries (fun n ↦ (wilsonCofactor k n : ℂ)) s := by
    intro s hs
    have he := lseriesSummable_pow (lseriesSummable_eulerTwoFactor s) (m - 1)
    have hc : LSeriesSummable (↗(wilsonCofactor k : ArithmeticFunction ℂ)) s :=
      (LSeriesSummable_congr s fun {_} _ ↦ rfl).mpr (lseriesSummable_wilsonCofactor hk hs)
    have hcast : (hZ : ArithmeticFunction ℂ) =
        (eulerTwoFactor : ArithmeticFunction ℂ) ^ (m - 1) *
          (wilsonCofactor k : ArithmeticFunction ℂ) := by
      rw [ArithmeticFunction.intCoe_mul, intCoe_pow]
    refine ⟨hcast ▸ ArithmeticFunction.LSeriesSummable_mul he.1 hc, ?_⟩
    rw [hcast, ArithmeticFunction.LSeries_mul' he.1 hc, he.2, lseries_eulerTwoFactor]
    exact congrArg (_ * ·) (LSeries_congr (fun {_} _ ↦ rfl) s)
  have hsum_34 : Summable (fun d : ℕ ↦ |(hZ d : ℝ)| / (d : ℝ) ^ (3 / 4 : ℝ)) := by
    have hs := (summable_norm_iff.mpr (hhC_sum (s := (3 / 4 : ℂ)) (by norm_num)).1)
    refine hs.congr fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
    rw [LSeries.norm_term_eq, ite_eq_right hd0, ArithmeticFunction.intCoe_apply,
      Complex.norm_intCast, show ((3 / 4 : ℂ)).re = (3 / 4 : ℝ) by norm_num]
  have hsum_1 : Summable (fun d : ℕ ↦ |(hZ d : ℝ)| / (d : ℝ)) := by
    have hs := (summable_norm_iff.mpr (hhC_sum (s := 1) (by norm_num)).1)
    refine hs.congr fun d ↦ ?_
    rcases eq_or_ne d 0 with rfl | hd0; · simp
    rw [LSeries.norm_term_eq, ite_eq_right hd0, ArithmeticFunction.intCoe_apply,
      Complex.norm_intCast, Complex.one_re, Real.rpow_one]
  have hLh_pos : 0 < ∑' d : ℕ, (hZ d : ℝ) / (d : ℝ) := by
    have hterm_eq : ∀ d : ℕ, LSeries.term (↗(hZ : ArithmeticFunction ℂ)) 1 d =
        (((hZ d : ℝ) / (d : ℝ) : ℝ) : ℂ) := fun d ↦ by
      rcases eq_or_ne d 0 with rfl | hd0; · simp
      simp [LSeries.term_of_ne_zero hd0]
    have hLC : LSeries (↗(hZ : ArithmeticFunction ℂ)) 1 =
        ((∑' d : ℕ, (hZ d : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
      rw [LSeries, tsum_congr hterm_eq, Complex.ofReal_tsum]
    have hval := (hhC_sum (s := 1) (by norm_num)).2
    rw [hLC, show (1 - (2 : ℂ) ^ (-(1 : ℂ))) = ((1 / 2 : ℝ) : ℂ) by
      rw [Complex.cpow_neg_one]; norm_num, ← Complex.ofReal_pow] at hval
    have hre := congrArg Complex.re hval
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    rw [hre]
    exact mul_pos (by positivity) (lseries_wilsonCofactor_one_pos hk).1
  exact ⟨hZ, hZ_id, hsum_34, hsum_1, hLh_pos⟩

end Papers.arxiv_2211_12682
