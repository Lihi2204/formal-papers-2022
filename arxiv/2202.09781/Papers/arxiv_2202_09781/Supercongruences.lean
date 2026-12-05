module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Chen, Chang Xu, Xiaoxia Wang, "Some
   new results about 𝑞-trinomial coefficients", arXiv:2202.09781,
   https://arxiv.org/abs/2202.09781, DOI: https://doi.org/10.1090/proc/16375. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.CentralQBinom
public import Mathlib.Algebra.Polynomial.Laurent
import PaperLib.RingTheory.HabiroRing.Cyclotomic

/-!
# Cyclotomic $q$-Supercongruences for Andrews–Baxter $q$-Trinomial Coefficients
Formalization of Sections 1 and 2 of Yifan Chen, Chang Xu, and Xiaoxia Wang, *"Some new results
about $q$-trinomial coefficients"* (`arXiv:2202.09781v1`), proving cyclotomic $q$-supercongruences
modulo $\Phi_n(q)^2$ for $\binom{an}{an - n}_q$ and $\binom{an}{an - 2n}_q$ and their $a = 1, 2$
specializations under standard Lean axioms.
## Main declarations
- `eq2_qTrinom_sum`, `qTrinom_eval_one_eq_coeff_laurent`: $q$-trinomial sum and $q = 1$ Laurent
  coefficient specialization.
- `lem1_counterexample_zero_cleared`, `lem1_counterexample_zero_ratFunc`,
  `lem1_liu_pentagonal_ratFunc`, `lem1_liu_pentagonal_three_mul`,
  `lem1_liu_pentagonal_three_mul_add_one`, `lem1_liu_pentagonal_three_mul_sub_one`,
  `pentagonalR_mod_cyclotomic`, `prop1_liu_central_qBinom`: $n = 0$ counterexamples, repaired
  pentagonal identity ($n \ge 1$) with its three mod-$3$ residue-class branches, and Liu's central
  $q$-binomial lemma.
- `eq13_qTrinom_split`–`eq20_polyQBinom_two_mod_sq` (including `eq15_polyQBinom_qLucas`),
  `thm2_qTrinom_mod_cyclotomic_sq`, `eq25_liu_qTrinom_zero`, `eq25_liu_qTrinom_three_mul`,
  `eq25_liu_qTrinom_three_mul_add_one`, `eq25_liu_qTrinom_three_mul_sub_one`,
  `eq4_liu_qTrinom_two_mul`, `thm3_qTrinom_mod_cyclotomic_sq`,
  `thm8_qTrinom_two_mul_zero`: Section 2 splits, $\Phi_n(q)^2$ supercongruences, and corollaries.
## Source correspondence
`main.tex` (`arXiv:2202.09781v1`), Section 1 (Eqs. (1.2)–(1.4), Theorems 1.1–1.3 / Eqs. (1.5)–(1.7))
and Section 2 (Lemmas 2.1–2.2, Eqs. (2.1)–(2.10)).
-/

public section

namespace Papers.arxiv_2202_09781

open Finset Nat Polynomial QAnalogue

/-- Andrews–Baxter $q$-trinomial coefficient summation formula over any semiring `A`. -/
theorem eq2_qTrinom_sum {A : Type*} [Semiring A] (q : A) (n : ℕ) (j : ℤ) : qTrinom q n j =
    ∑ k ∈ range (n + 1), if 0 ≤ (k : ℤ) + j then q ^ (k * ((k : ℤ) + j).toNat) *
      qBinom q n k * qBinom q (n - k) ((k : ℤ) + j).toNat else 0 := qTrinom_def q n j
/-- Polynomial $q$-trinomial summation formula for nonnegative index $j \in \mathbb{N}$. -/
theorem eq2_polyQTrinom_natCast (R : Type*) [Semiring R] (n j : ℕ) : polyQTrinom R n (j : ℤ) =
    ∑ k ∈ range (n + 1), X ^ (k * (k + j)) * polyQBinom R n k * polyQBinom R (n - k) (k + j) :=
  polyQTrinom_natCast R n j
/-- Specialization of the polynomial $q$-trinomial coefficient at $q = 1$ as a binomial sum. -/
theorem qTrinom_eval_one_sum (n : ℕ) (j : ℤ) : (polyQTrinom ℤ n j).eval 1 = ∑ k ∈ range (n + 1),
    if 0 ≤ (k : ℤ) + j then (choose n k : ℤ) * (choose (n - k) ((k : ℤ) + j).toNat : ℤ) else 0 :=
  polyQTrinom_eval_one n j
/-- Evaluating `polyQTrinom ℤ n j` at $q = 1$ recovers `[T^j](1 + T + T⁻¹)^n`. -/
theorem qTrinom_eval_one_eq_coeff_laurent (n : ℕ) (j : ℤ) : (polyQTrinom ℤ n j).eval 1 =
    ((1 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) ^ n).coeff j := by
  rw [eval_polyQTrinom, qTrinom_one_left_eq_coeff_laurent]
/-- At $n = 0$, the cleared polynomial pentagonal sum is $1 \in \mathbb{Z}[X]$, not $2$. -/
theorem lem1_counterexample_zero_cleared :
    (1 : ℤ[X]) + ∑ k ∈ Icc 1 (0 / 2), (-1 : ℤ[X]) ^ k * X ^ (k * (k - 1) / 2) *
      (polyQBinom ℤ (0 - k) k + X ^ (0 - k) * polyQBinom ℤ (0 - k - 1) (k - 1)) ≠
      (-1 : ℤ[X]) ^ 0 * (1 + X ^ 0) * X ^ (0 * (3 * 0 - 1) / 2) := by
  intro h; have he := congrArg (Polynomial.eval 0) h; norm_num at he
/-- At $n = 0$ in $\mathbb{Q}(X)$, $1 - X^0 = 0$ makes the rational pentagonal sum $0 \ne 2$. -/
theorem lem1_counterexample_zero_ratFunc :
    (1 - (RatFunc.X : RatFunc ℚ) ^ 0) * ∑ k ∈ range (0 / 2 + 1),
      (-1 : RatFunc ℚ) ^ k * (RatFunc.X : RatFunc ℚ) ^ (k * (k - 1) / 2) /
        (1 - (RatFunc.X : RatFunc ℚ) ^ (0 - k)) * qBinom (RatFunc.X : RatFunc ℚ) (0 - k) k ≠
      (-1 : RatFunc ℚ) ^ 0 * (1 + (RatFunc.X : RatFunc ℚ) ^ 0) *
        (RatFunc.X : RatFunc ℚ) ^ (0 * (3 * 0 - 1) / 2) := by norm_num
/-- Liu's finite pentagonal identity in $\mathbb{Q}(X)$ for all positive integers $n \ge 1$. -/
theorem lem1_liu_pentagonal_ratFunc {n : ℕ} (hn : 1 ≤ n) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ n) * ∑ k ∈ range (n / 2 + 1),
      (-1 : RatFunc ℚ) ^ k * (RatFunc.X : RatFunc ℚ) ^ (k * (k - 1) / 2) /
        (1 - (RatFunc.X : RatFunc ℚ) ^ (n - k)) * qBinom (RatFunc.X : RatFunc ℚ) (n - k) k =
      pentagonalR (RatFunc.X : RatFunc ℚ) n := one_sub_X_pow_mul_sum_div_eq_pentagonalR hn
/-- Field form of Liu's finite pentagonal identity for $n \ge 1$ when $q^m \ne 1$ ($m \le n$). -/
theorem lem1_liu_pentagonal_field {K : Type*} [Field K] (q : K) {n : ℕ} (hn : 1 ≤ n)
    (hq : ∀ m, 1 ≤ m → m ≤ n → q ^ m ≠ 1) : (1 - q ^ n) * ∑ k ∈ range (n / 2 + 1),
      (-1 : K) ^ k * q ^ (k * (k - 1) / 2) / (1 - q ^ (n - k)) * qBinom q (n - k) k =
      pentagonalR q n := one_sub_pow_mul_sum_div_eq_pentagonalR q hn hq
/-- Residue-class specialization $n = 3m$ ($m \ge 1$) of Liu's finite pentagonal identity. -/
theorem lem1_liu_pentagonal_three_mul {m : ℕ} (hm : 1 ≤ m) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ (3 * m)) * ∑ k ∈ range ((3 * m) / 2 + 1),
      (-1 : RatFunc ℚ) ^ k * (RatFunc.X : RatFunc ℚ) ^ (k * (k - 1) / 2) /
        (1 - (RatFunc.X : RatFunc ℚ) ^ (3 * m - k)) * qBinom (RatFunc.X : RatFunc ℚ) (3 * m - k) k =
      (-1 : RatFunc ℚ) ^ m * (1 + (RatFunc.X : RatFunc ℚ) ^ m) *
        (RatFunc.X : RatFunc ℚ) ^ (m * (3 * m - 1) / 2) := by
  rw [lem1_liu_pentagonal_ratFunc (by omega), pentagonalR_three_mul]
/-- Residue-class specialization $n = 3m + 1$ of Liu's finite pentagonal identity. -/
theorem lem1_liu_pentagonal_three_mul_add_one (m : ℕ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ (3 * m + 1)) * ∑ k ∈ range ((3 * m + 1) / 2 + 1),
      (-1 : RatFunc ℚ) ^ k * (RatFunc.X : RatFunc ℚ) ^ (k * (k - 1) / 2) /
        (1 - (RatFunc.X : RatFunc ℚ) ^ (3 * m + 1 - k)) *
        qBinom (RatFunc.X : RatFunc ℚ) (3 * m + 1 - k) k =
      (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m * (3 * m + 1) / 2) := by
  rw [lem1_liu_pentagonal_ratFunc (by omega), pentagonalR_three_mul_add_one]
/-- Residue-class specialization $n = 3m - 1$ ($m \ge 1$) of Liu's finite pentagonal identity. -/
theorem lem1_liu_pentagonal_three_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ (3 * m - 1)) * ∑ k ∈ range ((3 * m - 1) / 2 + 1),
      (-1 : RatFunc ℚ) ^ k * (RatFunc.X : RatFunc ℚ) ^ (k * (k - 1) / 2) /
        (1 - (RatFunc.X : RatFunc ℚ) ^ (3 * m - 1 - k)) *
        qBinom (RatFunc.X : RatFunc ℚ) (3 * m - 1 - k) k =
      (-1 : RatFunc ℚ) ^ m * (RatFunc.X : RatFunc ℚ) ^ (m * (3 * m - 1) / 2) := by
  rw [lem1_liu_pentagonal_ratFunc (by omega), pentagonalR_three_mul_sub_one _ hm]
/-- Cyclotomic congruence $R_n(X) \equiv 1 \pmod{\Phi_n(X)}$ in $\mathbb{Z}[X]$ for $n \ge 1$. -/
theorem pentagonalR_mod_cyclotomic {n : ℕ} (hn : 1 ≤ n) :
    cyclotomic n ℤ ∣ polyPentagonalR ℤ n - 1 := cyclotomic_dvd_polyPentagonalR_sub_one_int hn
/-- Cyclotomic congruence $R_n(X) \equiv 1 \pmod{\Phi_n(X)}$ over any commutative ring `R`. -/
theorem pentagonalR_mod_cyclotomic_ring (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    cyclotomic n R ∣ polyPentagonalR R n - 1 := cyclotomic_dvd_polyPentagonalR_sub_one R hn
/-- Liu's central $q$-binomial congruence modulo $\Phi_n(X)$ in $\mathbb{Q}[X]_{(\Phi_n(X))}$. -/
theorem prop1_liu_central_qBinom (n : ℕ) [NeZero n] :
    ∃ z ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (cyclotomicIdeal n)),
      localizationAtPrimeToRatFunc n z = centralQBinomSum n - pentagonalQuotRatFunc n :=
  centralQBinomSum_sub_mem_maximalIdeal_atPrime n
/-- Cleared polynomial form of Liu's central $q$-binomial congruence in $\mathbb{Q}[X]$. -/
theorem prop1_liu_central_qBinom_cleared {n : ℕ} (hn : 1 ≤ n) : ∃ (D P : ℚ[X]),
    ¬ cyclotomic n ℚ ∣ D ∧ centralQBinomSum n - pentagonalQuotRatFunc n =
      algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) D ∧ cyclotomic n ℚ ∣ P :=
  cyclotomic_dvd_centralQBinomSum_sub_cleared hn
private lemma dvd_eq_of_eq {D P Q : ℤ[X]} (h : D ∣ P) (heq : P = Q) : D ∣ Q := heq ▸ h
private lemma sum_range_succ_eq_Icc (R : ℕ) (f : ℕ → ℤ[X]) :
    ∑ k ∈ range (R + 1), f k = f 0 + ∑ k ∈ Icc 1 R, f k := by
  rw [sum_range_succ', add_comm]; congr 1
  exact sum_nbij' (· + 1) (· - 1) (fun _ hi ↦ mem_Icc.mpr ⟨by omega, mem_range.mp hi⟩)
    (fun _ hk ↦ mem_range.mpr (by have := mem_Icc.mp hk; omega)) (fun _ _ ↦ Nat.add_sub_cancel _ 1)
    (fun _ hk ↦ Nat.sub_add_cancel (mem_Icc.mp hk).1) (fun _ _ ↦ rfl)
private lemma nat_two_mul_choose_two (a : ℕ) : 2 * choose a 2 = a * (a - 1) := by
  have hd := descFactorial_eq_factorial_mul_choose a 2
  simp only [descFactorial_succ, descFactorial_zero, mul_one, Nat.sub_zero, factorial_two] at hd
  linarith
private lemma nat_six_mul_choose_succ_three {a : ℕ} (ha : 2 ≤ a) :
    6 * choose (a + 1) 3 = (a + 1) * a * (a - 1) := by
  have hd := descFactorial_eq_factorial_mul_choose (a + 1) 3
  simp only [descFactorial_succ, descFactorial_zero, mul_one, Nat.sub_zero,
    show factorial 3 = 6 by decide] at hd
  rw [show a + 1 - 2 = a - 1 by omega, Nat.add_sub_cancel] at hd; linarith
private lemma nat_exp_split_half :
    ∀ k : ℕ, k * (k - 1) / 2 + (3 * k - 1) * k / 2 = k * (k - 1) + k * k
  | 0 => rfl
  | m + 1 => by
    have h1 : (m + 1) * m = 2 * choose (m + 1) 2 := (nat_two_mul_choose_two (m + 1)).symm
    have h2 : (3 * (m + 1) - 1) * (m + 1) = 2 * (choose (m + 1) 2 + (m + 1) ^ 2) := by
      rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega,
        show (3 * m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) ^ 2 by ring, h1]; ring
    rw [Nat.add_sub_cancel, h2, h1, Nat.mul_div_cancel_left _ (by decide),
      Nat.mul_div_cancel_left _ (by decide)]; ring
private lemma sum_Icc_one (r : ℕ) : ∑ j ∈ Icc 1 r, j = r * (r + 1) / 2 := by
  have h : 2 * ∑ j ∈ Icc 1 r, j = r * (r + 1) := by
    induction r with
    | zero => simp
    | succ r ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring
  rw [← h, Nat.mul_div_cancel_left _ (by decide)]
private lemma cyclotomic_sq_dvd_one_sub_X_pow_mul (n m : ℕ) :
    cyclotomic n ℤ ^ 2 ∣ (1 - X ^ (m * n)) - (m : ℤ[X]) * (1 - X ^ n) := by
  have hn1 : cyclotomic n ℤ ∣ 1 - X ^ n := by
    simpa using QAnalogue.cyclotomic_dvd_one_sub_X_pow_mul ℤ n 1
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : cyclotomic n ℤ ^ 2 ∣ (1 - X ^ (m * n)) * (1 - X ^ n) := by
      rw [sq]; exact mul_dvd_mul (QAnalogue.cyclotomic_dvd_one_sub_X_pow_mul ℤ n m) hn1
    refine dvd_eq_of_eq (dvd_sub ih hmul) ?_
    rw [show (m + 1) * n = m * n + n by ring, pow_add]; push_cast; ring
private lemma not_cyclotomic_dvd_X_pow_mul_one_sub {n : ℕ} (hn : 1 ≤ n) (e : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) : ¬ cyclotomic n ℚ ∣ X ^ e * (1 - X ^ k) := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicField hn
  rw [cyclotomic_rat_dvd_iff_aeval_of_isPrimitiveRoot hn hζ, map_mul, map_pow, map_sub,
    map_one, map_pow, aeval_X]
  exact mul_ne_zero (pow_ne_zero e (hζ.ne_zero (by omega)))
    (sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) hk2).symm)
private lemma alg_ratFunc_ne_zero_of_not_dvd {n : ℕ} {D : ℚ[X]} (hD : ¬ cyclotomic n ℚ ∣ D) :
    algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 := fun h0 ↦
  hD (RatFunc.algebraMap_injective ℚ (by simpa using h0) ▸ dvd_zero _)
private lemma ratFunc_X_pow_ne_one {m : ℕ} (hm : 1 ≤ m) :
    (RatFunc.X : RatFunc ℚ) ^ m ≠ 1 := fun h ↦ by
  have hdeg := congrArg natDegree (RatFunc.algebraMap_injective ℚ
    (by simpa [RatFunc.algebraMap_X] using h :
      algebraMap ℚ[X] (RatFunc ℚ) (X ^ m) = algebraMap ℚ[X] (RatFunc ℚ) 1))
  simp only [natDegree_X_pow, natDegree_one] at hdeg; omega
private lemma qBinom_root_prod_eq {n : ℕ} {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (m s : ℕ) (hsm : s ≤ m) (hmn : m < n) :
    (∏ j ∈ Icc 1 s, (1 - ζ ^ j)) ≠ 0 ∧ qBinom ζ m s * ∏ j ∈ Icc 1 s, (1 - ζ ^ j) =
      ∏ i ∈ Icc 1 s, (1 - ζ ^ (m - s + i)) := by
  have hqp : ∀ r, (1 - ζ) ^ r * qFactorial ζ r = ∏ j ∈ Icc 1 r, (1 - ζ ^ j) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ihr => rw [pow_succ, qFactorial_succ, prod_Icc_succ_top (by omega), ← ihr,
        ← one_sub_mul_qInt]; ring
  have hne : ∀ r, r < n → (∏ j ∈ Icc 1 r, (1 - ζ ^ j)) ≠ 0 := fun r hr ↦
    prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt
      (by rw [mem_Icc] at hj; omega) (by rw [mem_Icc] at hj; omega)).symm
  have hsplit : ∀ a b (f : ℕ → K), ∏ j ∈ Icc 1 (a + b), f j =
      (∏ j ∈ Icc 1 a, f j) * ∏ i ∈ Icc 1 b, f (a + i) := fun a b f ↦ by
    induction b with
    | zero => simp
    | succ b ih => rw [← add_assoc, prod_Icc_succ_top (by omega), ih, prod_Icc_succ_top (by omega),
        mul_assoc, Nat.add_assoc]
  refine ⟨hne s (by omega), ?_⟩
  have hmul := congrArg ((1 - ζ) ^ m * ·) (qBinom_mul_qFactorial ζ (n := m) (k := s) hsm)
  have hps : (1 - ζ) ^ m * (qBinom ζ m s * (qFactorial ζ s * qFactorial ζ (m - s))) =
      qBinom ζ m s * ((1 - ζ) ^ s * qFactorial ζ s) *
        ((1 - ζ) ^ (m - s) * qFactorial ζ (m - s)) := by
    nth_rw 1 [show m = s + (m - s) by omega]; rw [pow_add]; ring
  rw [hps, hqp s, hqp (m - s), hqp m, show ∏ j ∈ Icc 1 m, (1 - ζ ^ j) =
      ∏ j ∈ Icc 1 ((m - s) + s), (1 - ζ ^ j) by rw [Nat.sub_add_cancel hsm],
    hsplit (m - s) s (fun j ↦ 1 - ζ ^ j)] at hmul
  exact mul_right_cancel₀ (hne (m - s) (by omega)) (by linear_combination hmul)
private lemma cyclotomic_dvd_qBinom_shift_pair {n a s : ℕ} (hn : 1 ≤ n) (has : a + s ≤ n - 1) :
    cyclotomic n ℤ ∣ X ^ (∑ j ∈ Icc 1 s, (a + j)) * polyQBinom ℤ (n - 1 - a) s -
      (-1 : ℤ[X]) ^ s * polyQBinom ℤ (a + s) s := by
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicField hn
  rw [cyclotomic_int_dvd_iff_aeval_of_isPrimitiveRoot hn hζ]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_neg, Polynomial.map_one, map_polyQBinom, _root_.map_sub, _root_.map_mul,
    _root_.map_pow, aeval_X, aeval_polyQBinom, _root_.map_neg, _root_.map_one, sub_eq_zero]
  obtain ⟨hne, hprod1⟩ := qBinom_root_prod_eq hζ (a + s) s (by omega) (by omega)
  obtain ⟨_, hprod2⟩ := qBinom_root_prod_eq hζ (n - 1 - a) s (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hprod1; apply mul_right_cancel₀ hne
  rw [mul_assoc, hprod2, mul_assoc, hprod1]
  have hrev : (∏ i ∈ Icc 1 s, (1 - ζ ^ (n - 1 - a - s + i))) =
      ∏ j ∈ Icc 1 s, (1 - ζ ^ (n - (a + j))) :=
    prod_bij (fun i _ ↦ s + 1 - i) (fun i hi ↦ by rw [mem_Icc] at hi ⊢; omega)
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨s + 1 - j, mem_Icc.mpr (by rw [mem_Icc] at hj; omega),
        by rw [mem_Icc] at hj; omega⟩) (fun i hi ↦ by rw [mem_Icc] at hi; congr 2; omega)
  rw [hrev, ← prod_pow_eq_pow_sum, ← prod_mul_distrib,
    ← show ∏ _j ∈ Icc 1 s, (-1 : CyclotomicField n ℚ) = (-1 : CyclotomicField n ℚ) ^ s by
      simp [Nat.card_Icc], ← prod_mul_distrib]
  refine prod_congr rfl fun j hj ↦ ?_; rw [mem_Icc] at hj
  have h1 : ζ ^ (a + j) * ζ ^ (n - (a + j)) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le (by omega), hζ.pow_eq_one]
  linear_combination -h1
private lemma cyclotomic_dvd_core_central_shift {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 1) : cyclotomic n ℤ ∣ X ^ ((3 * k - 1) * k / 2) * polyQBinom ℤ (n - k) k -
      (-1 : ℤ[X]) ^ k * polyQBinom ℤ (2 * k - 1) k := by
  by_cases hhalf : k ≤ n / 2
  · have h := cyclotomic_dvd_qBinom_shift_pair (a := k - 1) (s := k) hn (by omega)
    have hsum : ∑ j ∈ Icc 1 k, (k - 1 + j) = (3 * k - 1) * k / 2 := by
      rw [sum_add_distrib, sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega,
        smul_eq_mul, sum_Icc_one]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, show (3 * (m + 1) - 1) * (m + 1) =
          (m + 1) * (m + 1 + 1) + 2 * (m * (m + 1)) by
            rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega]; ring,
        Nat.add_mul_div_left _ _ (by decide)]; ring
    rwa [hsum, show n - 1 - (k - 1) = n - k by omega, show k - 1 + k = 2 * k - 1 by omega] at h
  · have hvan2 := cyclotomic_dvd_polyQBinom_of_lt ℤ hn 1 0 (r := 2 * k - 1 - n) (s := k)
      (by omega) (by omega)
    rw [one_mul, zero_mul, zero_add, show n + (2 * k - 1 - n) = 2 * k - 1 by omega] at hvan2
    rw [polyQBinom_def, qBinom_eq_zero_of_lt _ (by omega), mul_zero, zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hvan2 _)
private lemma cyclotomic_dvd_polyQBinom_shift {a d n k : ℕ} (hd : 1 ≤ d) (hda : d ≤ a)
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) : cyclotomic n ℤ ∣
      polyQBinom ℤ (a * n - k) (k + (a - d) * n) -
        (choose (a - 1) (a - d) : ℤ[X]) * polyQBinom ℤ (n - k) k := by
  have h := cyclotomic_dvd_polyQBinom_sub_int hn (a - 1) (a - d) (r := n - k) (s := k)
    (by omega) (by omega)
  rwa [show (a - 1) * n + (n - k) = a * n - k by
    rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left n (by omega : 0 < a); omega,
    add_comm ((a - d) * n) k] at h
private lemma cyclotomic_dvd_polyQBinom_shift_scaled {a d n k : ℕ} (hd : 1 ≤ d) (hda : d ≤ a)
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    (hc : (d * choose a d : ℤ[X]) = (a : ℤ[X]) * (choose (a - 1) (a - d) : ℤ[X])) :
    cyclotomic n ℤ ∣ (a : ℤ[X]) * X ^ ((3 * k - 1) * k / 2) *
        polyQBinom ℤ (a * n - k) (k + (a - d) * n) -
      (d : ℤ[X]) * polyQBinom ℤ (a * n) (d * n) * (-1 : ℤ[X]) ^ k * polyQBinom ℤ (2 * k - 1) k := by
  let T := (-1 : ℤ[X]) ^ k * polyQBinom ℤ (2 * k - 1) k
  refine dvd_eq_of_eq (dvd_sub (dvd_add
    (dvd_mul_of_dvd_right (cyclotomic_dvd_polyQBinom_shift hd hda hn hk1 hk2)
      ((a : ℤ[X]) * X ^ ((3 * k - 1) * k / 2)))
    (dvd_mul_of_dvd_right (cyclotomic_dvd_core_central_shift hn hk1 hk2)
      ((a : ℤ[X]) * (choose (a - 1) (a - d) : ℤ[X]))))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (cyclotomic_dvd_polyQBinom_mul_sub ℤ hn a d)
      (d : ℤ[X])) T)) ?_
  dsimp only [T]; linear_combination (-1 : ℤ[X]) ^ k * polyQBinom ℤ (2 * k - 1) k * hc
/-- Half-range truncation and $k = 0$ extraction for $\binom{an}{an - n}_X$ ($a \ge 1$). -/
theorem eq13_qTrinom_split {a n : ℕ} (ha : 1 ≤ a) :
    polyQTrinom ℤ (a * n) ((a : ℤ) * (n : ℤ) - (n : ℤ)) = polyQBinom ℤ (a * n) n +
      ∑ k ∈ Icc 1 (n / 2), X ^ (k * (k + (a - 1) * n)) *
        polyQBinom ℤ (a * n) k * polyQBinom ℤ (a * n - k) (k + (a - 1) * n) := by
  have hj : (a : ℤ) * (n : ℤ) - (n : ℤ) = (((a - 1) * n : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub ha]; ring
  have hsub : a * n - (a - 1) * n = n := by
    rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left n ha; omega
  rw [hj, polyQTrinom_def, qTrinom_natCast_eq_sum_div_two _ (by omega), hsub, sum_range_succ_eq_Icc]
  simp only [zero_mul, pow_zero, one_mul, qBinom_zero_right, Nat.sub_zero, zero_add, polyQBinom_def]
  rw [← qBinom_sub_self (X : ℤ[X]) (n := a * n) (k := n) (Nat.le_mul_of_pos_left n ha),
    show a * n - n = (a - 1) * n by rw [Nat.sub_mul, one_mul]]
/-- Cleared supercongruence modulo $\Phi_n(X)^2$ for $\binom{an}{k}_X$ ($1 \le k \le n - 1$). -/
theorem eq14_polyQBinom_mod_cyclotomic_sq {a n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 1) : cyclotomic n ℤ ^ 2 ∣ X ^ (k * (k - 1) / 2) * (1 - X ^ k) *
      polyQBinom ℤ (a * n) k - (a : ℤ[X]) * (1 - X ^ n) * (-1 : ℤ[X]) ^ (k - 1) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_mul, polyQBinom_def, qBinom_eq_zero_of_lt _ (by omega)]; simp
  · have ha : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have habs : (1 - X ^ k) * polyQBinom ℤ (a * n) k =
        (1 - X ^ (a * n)) * polyQBinom ℤ (a * n - 1) (k - 1) := by
      have h := congrArg ((1 - X : ℤ[X]) * ·) (qBinom_succ_mul_qInt (X : ℤ[X]) (a * n - 1) (k - 1))
      rw [show a * n - 1 + 1 = a * n by have := Nat.mul_pos ha hn; omega,
        show k - 1 + 1 = k by omega] at h; simp only [← polyQBinom_def] at h
      calc (1 - X ^ k) * polyQBinom ℤ (a * n) k
        _ = (1 - X) * (polyQBinom ℤ (a * n) k * qInt X k) := by rw [← one_sub_mul_qInt]; ring
        _ = _ := by rw [h, ← mul_assoc, one_sub_mul_qInt]
    have hpred := cyclotomic_dvd_qBinom_shift_pair (a := 0) (s := k - 1) hn (by omega)
    simp only [Nat.sub_zero, zero_add, sum_Icc_one, show k - 1 + 1 = k by omega,
      show polyQBinom ℤ (k - 1) (k - 1) = 1 by rw [polyQBinom_def, qBinom_self], mul_one] at hpred
    rw [mul_comm (k - 1) k] at hpred
    have hqlucas : cyclotomic n ℤ ∣
        polyQBinom ℤ (a * n - 1) (k - 1) - polyQBinom ℤ (n - 1) (k - 1) := by
      have h := cyclotomic_dvd_polyQBinom_sub_int hn (a - 1) 0 (r := n - 1) (s := k - 1)
        (by omega) (by omega)
      simpa [show (a - 1) * n + (n - 1) = a * n - 1 by
        rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left n ha; omega,
        choose_zero_right] using h
    have hV : cyclotomic n ℤ ∣ X ^ (k * (k - 1) / 2) * polyQBinom ℤ (a * n - 1) (k - 1) -
        (-1 : ℤ[X]) ^ (k - 1) := by
      simpa [mul_sub] using dvd_add (dvd_mul_of_dvd_right hqlucas (X ^ (k * (k - 1) / 2))) hpred
    have hmul : cyclotomic n ℤ ^ 2 ∣ (1 - X ^ n) *
        (X ^ (k * (k - 1) / 2) * polyQBinom ℤ (a * n - 1) (k - 1) - (-1 : ℤ[X]) ^ (k - 1)) := by
      rw [sq]
      exact mul_dvd_mul (by simpa using QAnalogue.cyclotomic_dvd_one_sub_X_pow_mul ℤ n 1) hV
    refine dvd_eq_of_eq (dvd_add (dvd_mul_of_dvd_left (cyclotomic_sq_dvd_one_sub_X_pow_mul n a)
      (X ^ (k * (k - 1) / 2) * polyQBinom ℤ (a * n - 1) (k - 1)))
      (dvd_mul_of_dvd_right hmul (a : ℤ[X]))) ?_
    rw [mul_assoc (X ^ (k * (k - 1) / 2)) (1 - X ^ k), habs]; ring
/-- $q$-Lucas congruence modulo $\Phi_n(X)$ for $\binom{an - k}{k + (a - 1)n}_X$ ($k < n$). -/
theorem eq15_polyQBinom_qLucas {a n k : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 1) : cyclotomic n ℤ ∣
      polyQBinom ℤ (a * n - k) (k + (a - 1) * n) - polyQBinom ℤ (n - k) k := by
  simpa using cyclotomic_dvd_polyQBinom_shift le_rfl ha hn hk1 hk2
/-- Cleared congruence modulo $\Phi_n(X)$ for $\binom{an - k}{k + (a - 1)n}_X$ ($k \le n / 2$). -/
theorem eq15_polyQBinom_mod_cyclotomic {a n k : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n / 2) : cyclotomic n ℤ ∣ (a : ℤ[X]) * X ^ ((3 * k - 1) * k / 2) *
      polyQBinom ℤ (a * n - k) (k + (a - 1) * n) -
      polyQBinom ℤ (a * n) n * (-1 : ℤ[X]) ^ k * polyQBinom ℤ (2 * k - 1) k := by
  simpa [choose_one_right, choose_self] using cyclotomic_dvd_polyQBinom_shift_scaled le_rfl ha hn
    hk1 (by omega) (by simp [choose_one_right])
/-- Identity in $\mathbb{Q}(X)$ expressing the shifted $\binom{2k - 1}{k}_X$ sum via Liu's sum. -/
theorem eq17_sum_central_qBinom_shifted (n : ℕ) :
    ∑ k ∈ Icc 1 (n / 2), ((RatFunc.X : RatFunc ℚ) ^ (k * (k - 1)))⁻¹ /
        (1 - (RatFunc.X : RatFunc ℚ) ^ k) * qBinom (RatFunc.X : RatFunc ℚ) (2 * k - 1) k =
      (1 - (RatFunc.X : RatFunc ℚ))⁻¹ * centralQBinomSum n := by
  rw [centralQBinomSum_def, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Icc] at hk; set q := (RatFunc.X : RatFunc ℚ)
  have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr (by simpa using (ratFunc_X_pow_ne_one le_rfl).symm)
  have h1mqk : 1 - q ^ k ≠ 0 := sub_ne_zero.mpr (ratFunc_X_pow_ne_one hk.1).symm
  have hq2k : qInt q (2 * k) ≠ 0 := fun h0 ↦ ratFunc_X_pow_ne_one (by omega : 1 ≤ 2 * k)
    (sub_eq_zero.mp (by simpa [h0] using (one_sub_mul_qInt q (2 * k)).symm)).symm
  have habs : qBinom q (2 * k) k * qInt q k = qInt q (2 * k) * qBinom q (2 * k - 1) k := by
    have h := qBinom_succ_mul_qInt q (2 * k - 1) (k - 1)
    have hsym : qBinom q (2 * k - 1) (k - 1) = qBinom q (2 * k - 1) k := by
      simpa [show 2 * k - 1 - k = k - 1 by omega] using
        qBinom_sub_self q (n := 2 * k - 1) (k := k) (by omega)
    rwa [show 2 * k - 1 + 1 = 2 * k by omega, show k - 1 + 1 = k by omega, hsym] at h
  rw [show (q ^ (k * (k - 1)))⁻¹ / (1 - q ^ k) * qBinom q (2 * k - 1) k =
      (q ^ (k * (k - 1)))⁻¹ * (qBinom q (2 * k - 1) k / (1 - q ^ k)) by ring,
    show (1 - q)⁻¹ * ((q ^ (k * (k - 1)))⁻¹ / qInt q (2 * k) * qBinom q (2 * k) k) =
      (q ^ (k * (k - 1)))⁻¹ * (qBinom q (2 * k) k / ((1 - q) * qInt q (2 * k))) by
      simp only [div_eq_mul_inv, mul_inv]; ring]
  congr 1; rw [div_eq_div_iff h1mqk (mul_ne_zero h1mq hq2k), ← one_sub_mul_qInt q k]
  linear_combination (1 - q) * habs.symm
/-- Congruence modulo $\Phi_n(X)$ in $\mathbb{Q}[X]_{(\Phi_n(X))}$ for the shifted sum. -/
theorem eq17_sum_central_qBinom_mod_cyclotomic (n : ℕ) [NeZero n] :
    ∃ z ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (cyclotomicIdeal n)),
      localizationAtPrimeToRatFunc n z =
        (∑ k ∈ Icc 1 (n / 2), ((RatFunc.X : RatFunc ℚ) ^ (k * (k - 1)))⁻¹ /
          (1 - (RatFunc.X : RatFunc ℚ) ^ k) * qBinom (RatFunc.X : RatFunc ℚ) (2 * k - 1) k) -
          (1 - pentagonalR (RatFunc.X : RatFunc ℚ) n) / (1 - (RatFunc.X : RatFunc ℚ) ^ n) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨0, Ideal.zero_mem _, by simp [pentagonalR_one]⟩
  · obtain ⟨z, hz, hz_eq⟩ := centralQBinomSum_sub_mem_maximalIdeal_atPrime n
    have hmem : (1 - X : ℚ[X]) ∈ (cyclotomicIdeal n).primeCompl := by
      rw [Ideal.mem_primeCompl_iff, mem_cyclotomicIdeal_iff]
      simpa using not_cyclotomic_dvd_X_pow_mul_one_sub hn 0 le_rfl hn2
    let u : Localization.AtPrime (cyclotomicIdeal n) := IsLocalization.mk' _ (1 : ℚ[X]) ⟨_, hmem⟩
    refine ⟨z * u, Ideal.mul_mem_right u _ hz, ?_⟩
    rw [map_mul, hz_eq, eq17_sum_central_qBinom_shifted, localizationAtPrimeToRatFunc_mk',
      _root_.map_one, _root_.map_sub, _root_.map_one, RatFunc.algebraMap_X, one_div,
      pentagonalQuotRatFunc_def]
    field_simp [sub_ne_zero.mpr (by simpa using (ratFunc_X_pow_ne_one le_rfl).symm :
      (1 : RatFunc ℚ) ≠ RatFunc.X)]
/-- Quadratic $q$-Lucas supercongruence modulo $\Phi_n(X)^2$ for $\binom{an}{n}_X$ ($n \ge 1$). -/
theorem eq18_polyQBinom_one_mod_sq {n : ℕ} (hn : 1 ≤ n) (a : ℕ) : cyclotomic n ℤ ^ 2 ∣
    polyQBinom ℤ (a * n) n - ((a : ℤ[X]) - (n : ℤ[X]) * (1 - X ^ n) * (choose a 2 : ℤ[X])) :=
  dvd_eq_of_eq (cyclotomic_sq_dvd_polyQBinom_one ℤ hn a) (by ring)
/-- Cyclotomic vanishing $\Phi_n(X) \mid \binom{2k - 1}{k}_X$ for $n/2 + 1 \le k \le n - 1$. -/
theorem eq294_polyQBinom_vanish_tail {n k : ℕ} (hn : 1 ≤ n) (hk1 : n / 2 + 1 ≤ k)
    (hk2 : k ≤ n - 1) : cyclotomic n ℤ ∣ polyQBinom ℤ (2 * k - 1) k := by
  have h := cyclotomic_dvd_polyQBinom_of_lt ℤ hn 1 0 (r := 2 * k - 1 - n) (s := k)
    (by omega) (by omega)
  rwa [one_mul, zero_mul, zero_add, show n + (2 * k - 1 - n) = 2 * k - 1 by omega] at h
/-- Cleared congruence modulo $\Phi_n(X)$ for $\binom{an - k}{k + (a - 2)n}_X$ ($a \ge 2$). -/
theorem eq30_polyQBinom_mod_cyclotomic {a n k : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk2 : k ≤ n - 1) : cyclotomic n ℤ ∣ (a : ℤ[X]) * X ^ ((3 * k - 1) * k / 2) *
      polyQBinom ℤ (a * n - k) (k + (a - 2) * n) -
      2 * polyQBinom ℤ (a * n) (2 * n) * (-1 : ℤ[X]) ^ k * polyQBinom ℤ (2 * k - 1) k := by
  have hch : (2 : ℤ[X]) * (choose a 2 : ℤ[X]) = (a : ℤ[X]) * (choose (a - 1) (a - 2) : ℤ[X]) := by
    rw [← choose_symm (by omega : a - 2 ≤ a - 1), show a - 1 - (a - 2) = 1 by omega,
      choose_one_right]; exact_mod_cast nat_two_mul_choose_two a
  simpa only [Nat.cast_ofNat] using
    cyclotomic_dvd_polyQBinom_shift_scaled (by decide : 1 ≤ 2) ha hn hk1 hk2 hch
/-- Three-part decomposition of $\binom{an}{an - 2n}_X$ in $\mathbb{Z}[X]$ ($a \ge 2, n \ge 1$). -/
theorem eq19_qTrinom_two_split {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    polyQTrinom ℤ (a * n) ((a : ℤ) * (n : ℤ) - 2 * (n : ℤ)) =
      polyQBinom ℤ (a * n) (2 * n) + X ^ ((a - 1) * n ^ 2) * polyQBinom ℤ (a * n) n +
        ∑ k ∈ Icc 1 (n - 1), X ^ (k * (k + (a - 2) * n)) *
          polyQBinom ℤ (a * n) k * polyQBinom ℤ (a * n - k) (k + (a - 2) * n) := by
  have hj : (a : ℤ) * (n : ℤ) - 2 * (n : ℤ) = (((a - 2) * n : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub ha]; ring
  have hsub : a * n - (a - 2) * n = 2 * n := by
    rw [Nat.sub_mul]; have := Nat.mul_le_mul_right n ha; omega
  rw [hj, polyQTrinom_def, qTrinom_natCast_eq_sum_div_two _ (by omega), hsub,
    Nat.mul_div_right n (by decide), sum_range_succ,
    show range n = range (n - 1 + 1) by congr 1; omega, sum_range_succ_eq_Icc]
  simp only [zero_mul, pow_zero, one_mul, qBinom_zero_right, Nat.sub_zero, zero_add, polyQBinom_def]
  have hk0 : qBinom (X : ℤ[X]) (a * n) ((a - 2) * n) = qBinom (X : ℤ[X]) (a * n) (2 * n) := by
    rw [← qBinom_sub_self (X : ℤ[X]) (n := a * n) (k := 2 * n) (Nat.mul_le_mul_right n ha)]
    congr 1; rw [Nat.sub_mul]
  rw [hk0, show n * (n + (a - 2) * n) = (a - 1) * n ^ 2 by zify [ha, show 1 ≤ a by omega]; ring,
    show a * n - n = n + (a - 2) * n by rw [Nat.sub_mul]; omega, qBinom_self, mul_one]; ring
/-- Quadratic $q$-Lucas supercongruence modulo $\Phi_n(X)^2$ for $\binom{an}{2n}_X$ ($n \ge 1$). -/
theorem eq20_polyQBinom_two_mod_sq {n : ℕ} (hn : 1 ≤ n) (a : ℕ) : cyclotomic n ℤ ^ 2 ∣
    polyQBinom ℤ (a * n) (2 * n) - ((choose a 2 : ℤ[X]) -
      (n : ℤ[X]) * (1 - X ^ n) * ((a - 2 : ℕ) : ℤ[X]) * (choose a 2 : ℤ[X])) :=
  dvd_eq_of_eq (cyclotomic_sq_dvd_polyQBinom_two ℤ hn a) (by ring)
private lemma cyclotomic_sq_dvd_summand_shift {a d n k : ℕ} (hd : 1 ≤ d) (hda : d ≤ a)
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) : cyclotomic n ℤ ^ 2 ∣
      X ^ (k * (k - 1)) * (1 - X ^ k) * (X ^ (k * (k + (a - d) * n)) * polyQBinom ℤ (a * n) k *
        polyQBinom ℤ (a * n - k) (k + (a - d) * n)) +
        ((a * choose (a - 1) (a - d) : ℕ) : ℤ[X]) * (1 - X ^ n) * polyQBinom ℤ (2 * k - 1) k := by
  let A := X ^ (k * (k - 1) / 2) * (1 - X ^ k) * polyQBinom ℤ (a * n) k
  let A₀ := (a : ℤ[X]) * (1 - X ^ n) * (-1 : ℤ[X]) ^ (k - 1)
  let B := X ^ ((k * (a - d)) * n) *
    (X ^ ((3 * k - 1) * k / 2) * polyQBinom ℤ (a * n - k) (k + (a - d) * n))
  let B₀ := (choose (a - 1) (a - d) : ℤ[X]) * (-1 : ℤ[X]) ^ k * polyQBinom ℤ (2 * k - 1) k
  have hA₀ : cyclotomic n ℤ ∣ A₀ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (by simpa using QAnalogue.cyclotomic_dvd_one_sub_X_pow_mul ℤ n 1) _) _
  have hXmn : cyclotomic n ℤ ∣ X ^ ((k * (a - d)) * n) - 1 := by
    rcases QAnalogue.cyclotomic_dvd_one_sub_X_pow_mul ℤ n (k * (a - d)) with ⟨c, hc⟩
    exact ⟨-c, by linear_combination -hc⟩
  have hB : cyclotomic n ℤ ∣ B - B₀ := by
    refine dvd_eq_of_eq (dvd_add (dvd_add (dvd_mul_of_dvd_left hXmn
      (X ^ ((3 * k - 1) * k / 2) * polyQBinom ℤ (a * n - k) (k + (a - d) * n)))
      (dvd_mul_of_dvd_right (cyclotomic_dvd_polyQBinom_shift hd hda hn hk1 hk2)
        (X ^ ((3 * k - 1) * k / 2))))
      (dvd_mul_of_dvd_right (cyclotomic_dvd_core_central_shift hn hk1 hk2)
        (choose (a - 1) (a - d) : ℤ[X]))) ?_; dsimp only [B, B₀]; ring
  have hAB : cyclotomic n ℤ ^ 2 ∣ A₀ * (B - B₀) := by rw [sq]; exact mul_dvd_mul hA₀ hB
  have hprod : X ^ (k * (k - 1)) * (1 - X ^ k) * (X ^ (k * (k + (a - d) * n)) *
      polyQBinom ℤ (a * n) k * polyQBinom ℤ (a * n - k) (k + (a - d) * n)) = A * B := by
    have hp : (X : ℤ[X]) ^ (k * (k - 1)) * X ^ (k * (k + (a - d) * n)) =
        X ^ (k * (k - 1) / 2) * X ^ ((3 * k - 1) * k / 2) * X ^ ((k * (a - d)) * n) := by
      rw [← pow_add, show k * (k - 1) + k * (k + (a - d) * n) =
        k * (k - 1) / 2 + (3 * k - 1) * k / 2 + (k * (a - d)) * n by
          linear_combination (nat_exp_split_half k).symm, pow_add, pow_add]
    dsimp only [A, B]; linear_combination (1 - X ^ k) * polyQBinom ℤ (a * n) k *
      polyQBinom ℤ (a * n - k) (k + (a - d) * n) * hp
  have hs : (-1 : ℤ[X]) ^ (k - 1) * (-1 : ℤ[X]) ^ k = -1 := by
    rw [← pow_add, show k - 1 + k = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  have hA : cyclotomic n ℤ ^ 2 ∣ A - A₀ := eq14_polyQBinom_mod_cyclotomic_sq (a := a) hn hk1 hk2
  refine dvd_eq_of_eq (dvd_add (dvd_mul_of_dvd_left hA B) hAB) ?_
  rw [hprod]; push_cast; dsimp only [A₀, B₀]
  linear_combination -(a : ℤ[X]) * (choose (a - 1) (a - d) : ℤ[X]) * (1 - X ^ n) *
    polyQBinom ℤ (2 * k - 1) k * hs
private lemma cyclotomic_sq_dvd_trinom_tail_sum {a d n : ℕ} (hd : 1 ≤ d) (hda : d ≤ a)
    (hn : 1 ≤ n) : cyclotomic n ℤ ^ 2 ∣ (∑ k ∈ Icc 1 (n / 2), X ^ (k * (k + (a - d) * n)) *
      polyQBinom ℤ (a * n) k * polyQBinom ℤ (a * n - k) (k + (a - d) * n)) +
      ((a * choose (a - 1) (a - d) : ℕ) : ℤ[X]) * (1 - polyPentagonalR ℤ n) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [polyPentagonalR_def, pentagonalR_one]
  · rw [← cyclotomic_sq_dvd_int_iff_rat, Polynomial.map_add, Polynomial.map_sum]
    let cℤ : ℤ[X] := ((a * choose (a - 1) (a - d) : ℕ) : ℤ[X])
    let cℚ : ℚ[X] := cℤ.map (Int.castRingHom ℚ)
    let Dₖℤ (k : ℕ) : ℤ[X] := X ^ (k * (k - 1)) * (1 - X ^ k)
    let Dₖ (k : ℕ) : ℚ[X] := X ^ (k * (k - 1)) * (1 - X ^ k)
    let D₀ : ℚ[X] := ∏ k ∈ Icc 1 (n / 2), Dₖ k
    let Tℤ (k : ℕ) : ℤ[X] := X ^ (k * (k + (a - d) * n)) *
      polyQBinom ℤ (a * n) k * polyQBinom ℤ (a * n - k) (k + (a - d) * n)
    let Qₖ (k : ℕ) : ℚ[X] := (Dₖℤ k * Tℤ k + cℤ * (1 - X ^ n) *
      polyQBinom ℤ (2 * k - 1) k).map (Int.castRingHom ℚ) * ∏ j ∈ (Icc 1 (n / 2)).erase k, Dₖ j
    have hD₀ : ¬ cyclotomic n ℚ ∣ D₀ := by
      obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicField hn
      rw [cyclotomic_rat_dvd_iff_aeval_of_isPrimitiveRoot hn hζ, map_prod, prod_eq_zero_iff]
      rintro ⟨k, hk, h0⟩; rw [mem_Icc] at hk
      exact absurd h0 ((cyclotomic_rat_dvd_iff_aeval_of_isPrimitiveRoot hn hζ (Dₖ k)).not.mp
        (not_cyclotomic_dvd_X_pow_mul_one_sub hn (k * (k - 1)) hk.1 (by omega)))
    set q := (RatFunc.X : RatFunc ℚ)
    let u (k : ℕ) : RatFunc ℚ := (q ^ (k * (k - 1)))⁻¹ / (1 - q ^ k) * qBinom q (2 * k - 1) k
    have hS₁_dvd : cyclotomic n ℚ ^ 2 ∣ ∑ k ∈ Icc 1 (n / 2), Qₖ k :=
      dvd_sum fun k hk ↦ dvd_mul_of_dvd_left ((cyclotomic_sq_dvd_int_iff_rat n _).mpr
        (cyclotomic_sq_dvd_summand_shift hd hda hn (mem_Icc.mp hk).1
          (by have := (mem_Icc.mp hk).2; omega))) _
    have hS₁_eq : algebraMap ℚ[X] (RatFunc ℚ) (∑ k ∈ Icc 1 (n / 2), Qₖ k) =
        algebraMap ℚ[X] (RatFunc ℚ) D₀ * (algebraMap ℚ[X] (RatFunc ℚ)
          (∑ k ∈ Icc 1 (n / 2), (Tℤ k).map (Int.castRingHom ℚ)) +
            algebraMap ℚ[X] (RatFunc ℚ) cℚ * ((1 - q ^ n) * ∑ k ∈ Icc 1 (n / 2), u k)) := by
      rw [_root_.map_sum, _root_.map_sum, mul_add, mul_sum,
        show algebraMap ℚ[X] (RatFunc ℚ) D₀ * (algebraMap ℚ[X] (RatFunc ℚ) cℚ *
          ((1 - q ^ n) * ∑ k ∈ Icc 1 (n / 2), u k)) = ∑ k ∈ Icc 1 (n / 2),
            algebraMap ℚ[X] (RatFunc ℚ) D₀ * (algebraMap ℚ[X] (RatFunc ℚ) cℚ *
              ((1 - q ^ n) * u k)) by simp only [mul_sum], ← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      have h1qk : 1 - q ^ k ≠ 0 := sub_ne_zero.mpr (ratFunc_X_pow_ne_one (mem_Icc.mp hk).1).symm
      have hX0 : q ^ (k * (k - 1)) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
      have hprod_k : D₀ = Dₖ k * ∏ j ∈ (Icc 1 (n / 2)).erase k, Dₖ j :=
        (mul_prod_erase (Icc 1 (n / 2)) Dₖ hk).symm
      dsimp only [Qₖ]; rw [_root_.map_mul, hprod_k, _root_.map_mul]
      have hP : algebraMap ℚ[X] (RatFunc ℚ) ((Dₖℤ k * Tℤ k + cℤ * (1 - X ^ n) *
            polyQBinom ℤ (2 * k - 1) k).map (Int.castRingHom ℚ)) =
          algebraMap ℚ[X] (RatFunc ℚ) (Dₖ k) * (algebraMap ℚ[X] (RatFunc ℚ)
            ((Tℤ k).map (Int.castRingHom ℚ)) + algebraMap ℚ[X] (RatFunc ℚ) cℚ *
              ((1 - q ^ n) * u k)) := by
        simp only [Dₖℤ, Dₖ, cℚ, u, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X, map_polyQBinom, _root_.map_add,
          _root_.map_mul, _root_.map_pow, _root_.map_sub, _root_.map_one, RatFunc.algebraMap_X]
        rw [show algebraMap ℚ[X] (RatFunc ℚ) (polyQBinom ℚ (2 * k - 1) k) =
          qBinom q (2 * k - 1) k by rw [polyQBinom_def, map_qBinom, RatFunc.algebraMap_X]]
        field_simp [hX0, h1qk]; ring
      rw [hP]; ring
    obtain ⟨D, P, hD, hfrac, hP⟩ := cyclotomic_dvd_centralQBinomSum_sub_cleared hn
    have h1mn : 1 - q ^ n ≠ 0 := sub_ne_zero.mpr (ratFunc_X_pow_ne_one hn).symm
    have h1mq : 1 - q ≠ 0 := sub_ne_zero.mpr (by simpa using (ratFunc_X_pow_ne_one le_rfl).symm)
    have htail_eq : algebraMap ℚ[X] (RatFunc ℚ) D * ((1 - q ^ n) * ∑ k ∈ Icc 1 (n / 2), u k -
          (1 - pentagonalR q n)) = algebraMap ℚ[X] (RatFunc ℚ) (P * polyQInt ℚ n) := by
      have hlhs : (1 - q ^ n) * ∑ k ∈ Icc 1 (n / 2), u k - (1 - pentagonalR q n) =
          (centralQBinomSum n - pentagonalQuotRatFunc n) * qInt q n := by
        dsimp only [u]; rw [eq17_sum_central_qBinom_shifted, pentagonalQuotRatFunc_def]
        have h1 : (1 - q ^ n) * ((1 - q)⁻¹ * centralQBinomSum n) =
            centralQBinomSum n * qInt q n := by rw [← one_sub_mul_qInt q n]; field_simp [h1mq]
        have h2 : (1 - q) * (1 - pentagonalR q n) / (1 - q ^ n) * qInt q n =
            1 - pentagonalR q n := by
          rw [show (1 - q) * (1 - pentagonalR q n) / (1 - q ^ n) * qInt q n =
            ((1 - q) * qInt q n) * (1 - pentagonalR q n) / (1 - q ^ n) by ring,
            one_sub_mul_qInt, mul_div_cancel_left₀ _ h1mn]
        linear_combination h1 + h2
      rw [hlhs, hfrac, _root_.map_mul, show algebraMap ℚ[X] (RatFunc ℚ) (polyQInt ℚ n) = qInt q n by
        rw [polyQInt_def, map_qInt, RatFunc.algebraMap_X]]
      field_simp [alg_ratFunc_ne_zero_of_not_dvd hD]
    have hpoly : (∑ k ∈ Icc 1 (n / 2), (Tℤ k).map (Int.castRingHom ℚ) +
          (cℤ * (1 - polyPentagonalR ℤ n)).map (Int.castRingHom ℚ)) * (D * D₀) =
        D * (∑ k ∈ Icc 1 (n / 2), Qₖ k) - D₀ * cℚ * (P * polyQInt ℚ n) :=
      RatFunc.algebraMap_injective ℚ (by
        have hpR : algebraMap ℚ[X] (RatFunc ℚ) ((polyPentagonalR ℤ n).map (Int.castRingHom ℚ)) =
            pentagonalR q n := by
          rw [map_polyPentagonalR, polyPentagonalR_def, map_pentagonalR, RatFunc.algebraMap_X]
        simp only [cℚ, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
          _root_.map_add, _root_.map_sub, _root_.map_mul, _root_.map_one, hpR, hS₁_eq, ← htail_eq]
        ring)
    have hDD₀ : ¬ cyclotomic n ℚ ∣ D * D₀ := by
      rw [← mem_cyclotomicIdeal_iff] at hD hD₀ ⊢
      exact fun hm ↦ ((isPrime_cyclotomicIdeal hn).mem_or_mem hm).elim hD hD₀
    have hPQ : cyclotomic n ℚ ^ 2 ∣ P * polyQInt ℚ n := by
      rw [sq]; exact mul_dvd_mul hP (cyclotomic_dvd_polyQInt ℚ dvd_rfl (by omega))
    exact cyclotomic_pow_dvd_of_dvd_mul_of_not_dvd hn 2 hDD₀
      (hpoly ▸ dvd_sub (dvd_mul_of_dvd_right hS₁_dvd D) (dvd_mul_of_dvd_right hPQ _))
/-- Supercongruence modulo $\Phi_n(X)^2$ for $\binom{an}{an - n}_X$ ($a, n \ge 1$). -/
theorem thm2_qTrinom_mod_cyclotomic_sq {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) :
    cyclotomic n ℤ ^ 2 ∣ polyQTrinom ℤ (a * n) ((a : ℤ) * (n : ℤ) - (n : ℤ)) -
      ((a : ℤ[X]) * polyPentagonalR ℤ n - (n : ℤ[X]) * (1 - X ^ n) * (choose a 2 : ℤ[X])) := by
  have htail := cyclotomic_sq_dvd_trinom_tail_sum le_rfl ha hn
  rw [choose_self, mul_one] at htail; rw [eq13_qTrinom_split ha]
  exact dvd_eq_of_eq (dvd_add (eq18_polyQBinom_one_mod_sq hn a) htail) (by ring)
/-- Supercongruence modulo $\Phi_n(X)^2$ over `R` for $\binom{an}{an - n}_X$ ($a, n \ge 1$). -/
theorem thm2_qTrinom_mod_cyclotomic_sq_ring (R : Type*) [CommRing R] {a n : ℕ} (ha : 1 ≤ a)
    (hn : 1 ≤ n) : cyclotomic n R ^ 2 ∣ polyQTrinom R (a * n) ((a : ℤ) * (n : ℤ) - (n : ℤ)) -
      ((a : R[X]) * polyPentagonalR R n - (n : R[X]) * (1 - X ^ n) * (choose a 2 : R[X])) := by
  rcases thm2_qTrinom_mod_cyclotomic_sq ha hn with ⟨Q, hQ⟩; refine ⟨Q.map (Int.castRingHom R), ?_⟩
  simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_cyclotomic_int,
    Polynomial.map_natCast, Polynomial.map_one, Polynomial.map_X, map_polyQTrinom,
    map_polyPentagonalR] using congrArg (Polynomial.map (Int.castRingHom R)) hQ
private lemma thm2_spec {a n : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) {j : ℤ} {rhs : ℤ[X]}
    (hj : (a : ℤ) * (n : ℤ) - (n : ℤ) = j) (hr : (a : ℤ[X]) * polyPentagonalR ℤ n -
      (n : ℤ[X]) * (1 - X ^ n) * (choose a 2 : ℤ[X]) = rhs) :
    cyclotomic n ℤ ^ 2 ∣ polyQTrinom ℤ (a * n) j - rhs :=
  hj ▸ hr ▸ thm2_qTrinom_mod_cyclotomic_sq ha hn
/-- Specialization $n = 3m$ ($a, m \ge 1$) of $\binom{an}{an - n}_X \pmod{\Phi_n(X)^2}$. -/
theorem thm2_qTrinom_three_mul {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    cyclotomic (3 * m) ℤ ^ 2 ∣ polyQTrinom ℤ (a * (3 * m)) ((a : ℤ) * (3 * (m : ℤ)) - 3 * (m : ℤ)) -
      ((-1 : ℤ[X]) ^ m * (a : ℤ[X]) * (1 + X ^ m) * X ^ (m * (3 * m - 1) / 2) -
        3 * (m : ℤ[X]) * (1 - X ^ (3 * m)) * (choose a 2 : ℤ[X])) :=
  thm2_spec ha (by omega) (by push_cast; ring) (by rw [polyPentagonalR_three_mul]; push_cast; ring)
/-- Specialization $n = 3m + 1$ ($a \ge 1$) of $\binom{an}{an - n}_X \pmod{\Phi_n(X)^2}$. -/
theorem thm2_qTrinom_three_mul_add_one {a m : ℕ} (ha : 1 ≤ a) : cyclotomic (3 * m + 1) ℤ ^ 2 ∣
    polyQTrinom ℤ (a * (3 * m + 1)) ((a : ℤ) * (3 * (m : ℤ) + 1) - (3 * (m : ℤ) + 1)) -
      ((-1 : ℤ[X]) ^ m * (a : ℤ[X]) * X ^ (m * (3 * m + 1) / 2) -
        (3 * (m : ℤ[X]) + 1) * (1 - X ^ (3 * m + 1)) * (choose a 2 : ℤ[X])) :=
  thm2_spec ha (by omega) (by push_cast; ring)
    (by rw [polyPentagonalR_three_mul_add_one]; push_cast; ring)
/-- Specialization $n = 3m - 1$ ($a, m \ge 1$) of $\binom{an}{an - n}_X \pmod{\Phi_n(X)^2}$. -/
theorem thm2_qTrinom_three_mul_sub_one {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    cyclotomic (3 * m - 1) ℤ ^ 2 ∣
      polyQTrinom ℤ (a * (3 * m - 1)) ((a : ℤ) * ((3 * m - 1 : ℕ) : ℤ) - ((3 * m - 1 : ℕ) : ℤ)) -
        ((-1 : ℤ[X]) ^ m * (a : ℤ[X]) * X ^ (m * (3 * m - 1) / 2) -
          ((3 * m - 1 : ℕ) : ℤ[X]) * (1 - X ^ (3 * m - 1)) * (choose a 2 : ℤ[X])) :=
  thm2_spec ha (by omega) rfl (by rw [polyPentagonalR_three_mul_sub_one ℤ hm]; ring)
/-- Liu's central supercongruence $\binom{n}{0}_X \equiv R_n(X) \pmod{\Phi_n(X)^2}$ ($a = 1$). -/
theorem eq25_liu_qTrinom_zero {n : ℕ} (hn : 1 ≤ n) :
    cyclotomic n ℤ ^ 2 ∣ polyQTrinom ℤ n 0 - polyPentagonalR ℤ n := by
  simpa using thm2_qTrinom_mod_cyclotomic_sq (a := 1) le_rfl hn
/-- Specialization $n = 3m$ ($m \ge 1$) of $\binom{n}{0}_X \pmod{\Phi_n(X)^2}$. -/
theorem eq25_liu_qTrinom_three_mul {m : ℕ} (hm : 1 ≤ m) : cyclotomic (3 * m) ℤ ^ 2 ∣
    polyQTrinom ℤ (3 * m) 0 - (-1 : ℤ[X]) ^ m * (1 + X ^ m) * X ^ (m * (3 * m - 1) / 2) := by
  simpa using thm2_qTrinom_three_mul (a := 1) le_rfl hm
/-- Specialization $n = 3m + 1$ of $\binom{n}{0}_X \pmod{\Phi_n(X)^2}$. -/
theorem eq25_liu_qTrinom_three_mul_add_one (m : ℕ) : cyclotomic (3 * m + 1) ℤ ^ 2 ∣
    polyQTrinom ℤ (3 * m + 1) 0 - (-1 : ℤ[X]) ^ m * X ^ (m * (3 * m + 1) / 2) := by
  simpa using thm2_qTrinom_three_mul_add_one (a := 1) (m := m) le_rfl
/-- Specialization $n = 3m - 1$ ($m \ge 1$) of $\binom{n}{0}_X \pmod{\Phi_n(X)^2}$. -/
theorem eq25_liu_qTrinom_three_mul_sub_one {m : ℕ} (hm : 1 ≤ m) : cyclotomic (3 * m - 1) ℤ ^ 2 ∣
    polyQTrinom ℤ (3 * m - 1) 0 - (-1 : ℤ[X]) ^ m * X ^ (m * (3 * m - 1) / 2) := by
  simpa using thm2_qTrinom_three_mul_sub_one (a := 1) le_rfl hm
/-- Liu's supercongruence $\binom{2n}{n}_X \equiv 2 R_n(X) - n(1 - X^n) \pmod{\Phi_n^2}$. -/
theorem eq4_liu_qTrinom_two_mul {n : ℕ} (hn : 1 ≤ n) : cyclotomic n ℤ ^ 2 ∣
    polyQTrinom ℤ (2 * n) (n : ℤ) - (2 * polyPentagonalR ℤ n - (n : ℤ[X]) * (1 - X ^ n)) :=
  thm2_spec (by decide) hn (by push_cast; ring) (by norm_num)
/-- Specialization $n = 3m$ ($m \ge 1$) of $\binom{2n}{n}_X \pmod{\Phi_n(X)^2}$. -/
theorem eq4_liu_qTrinom_three_mul {m : ℕ} (hm : 1 ≤ m) : cyclotomic (3 * m) ℤ ^ 2 ∣
    polyQTrinom ℤ (2 * (3 * m)) (3 * (m : ℤ)) - (2 * (-1 : ℤ[X]) ^ m * (1 + X ^ m) *
      X ^ (m * (3 * m - 1) / 2) - 3 * (m : ℤ[X]) * (1 - X ^ (3 * m))) :=
  thm2_spec (by decide) (by omega) (by push_cast; ring)
    (by rw [polyPentagonalR_three_mul]; push_cast; norm_num; ring)
/-- Specialization $n = 3m + 1$ of $\binom{2n}{n}_X \pmod{\Phi_n(X)^2}$. -/
theorem eq4_liu_qTrinom_three_mul_add_one (m : ℕ) : cyclotomic (3 * m + 1) ℤ ^ 2 ∣
    polyQTrinom ℤ (2 * (3 * m + 1)) (3 * (m : ℤ) + 1) - (2 * (-1 : ℤ[X]) ^ m *
      X ^ (m * (3 * m + 1) / 2) - (3 * (m : ℤ[X]) + 1) * (1 - X ^ (3 * m + 1))) :=
  thm2_spec (by decide) (by omega) (by push_cast; ring)
    (by rw [polyPentagonalR_three_mul_add_one]; push_cast; norm_num; ring)
/-- Specialization $n = 3m - 1$ ($m \ge 1$) of $\binom{2n}{n}_X \pmod{\Phi_n(X)^2}$. -/
theorem eq4_liu_qTrinom_three_mul_sub_one {m : ℕ} (hm : 1 ≤ m) : cyclotomic (3 * m - 1) ℤ ^ 2 ∣
    polyQTrinom ℤ (2 * (3 * m - 1)) ((3 * m - 1 : ℕ) : ℤ) - (2 * (-1 : ℤ[X]) ^ m *
      X ^ (m * (3 * m - 1) / 2) - ((3 * m - 1 : ℕ) : ℤ[X]) * (1 - X ^ (3 * m - 1))) :=
  thm2_spec (by decide) (by omega) (by push_cast; ring)
    (by rw [polyPentagonalR_three_mul_sub_one ℤ hm]; norm_num; ring)
/-- Parity divisibility $2 \mid 3a - a^2$ over $\mathbb{Z}$ ensuring $(3a - a^2) / 2$ is exact. -/
theorem even_three_mul_sub_sq (a : ℤ) : (2 : ℤ) ∣ 3 * a - a ^ 2 := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨3 * k - 2 * k ^ 2, by ring⟩
  · exact ⟨-2 * k ^ 2 + k + 1, by ring⟩
private lemma cyclotomic_sq_dvd_X_pow_mul_polyQBinom_one (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cyclotomic n ℤ ^ 2 ∣ X ^ ((a - 1) * n ^ 2) * polyQBinom ℤ (a * n) n - ((a : ℤ[X]) -
      (n : ℤ[X]) * (1 - X ^ n) * (((a * (a - 1) : ℕ) : ℤ[X]) + (choose a 2 : ℤ[X]))) := by
  let P₀ : ℤ[X] := 1 - ((a - 1 : ℕ) : ℤ[X]) * (n : ℤ[X]) * (1 - X ^ n)
  have hP : cyclotomic n ℤ ^ 2 ∣ X ^ ((a - 1) * n ^ 2) - P₀ := by
    have h := cyclotomic_sq_dvd_one_sub_X_pow_mul n ((a - 1) * n)
    rw [show (a - 1) * n * n = (a - 1) * n ^ 2 by rw [sq]; ring] at h; rcases h with ⟨c, hc⟩
    exact ⟨-c, by dsimp only [P₀]; push_cast at hc; linear_combination -hc⟩
  have hXn_sq : cyclotomic n ℤ ^ 2 ∣ (1 - X ^ n : ℤ[X]) ^ 2 :=
    pow_dvd_pow_of_dvd (by simpa using QAnalogue.cyclotomic_dvd_one_sub_X_pow_mul ℤ n 1) 2
  refine dvd_eq_of_eq (dvd_add (dvd_add (dvd_mul_of_dvd_left hP (polyQBinom ℤ (a * n) n))
    (dvd_mul_of_dvd_right (eq18_polyQBinom_one_mod_sq hn a) P₀))
    (dvd_mul_of_dvd_left hXn_sq (((a - 1 : ℕ) : ℤ[X]) * (n : ℤ[X]) ^ 2 * (choose a 2 : ℤ[X])))) ?_
  dsimp only [P₀]; push_cast; ring
/-- Supercongruence modulo $\Phi_n(X)^2$ for $\binom{an}{an - 2n}_X$ ($a \ge 2, n \ge 1$). -/
theorem thm3_qTrinom_mod_cyclotomic_sq {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    cyclotomic n ℤ ^ 2 ∣ polyQTrinom ℤ (a * n) ((a : ℤ) * (n : ℤ) - 2 * (n : ℤ)) -
      (2 * (choose a 2 : ℤ[X]) * polyPentagonalR ℤ n -
        3 * (n : ℤ[X]) * (1 - X ^ n) * (choose (a + 1) 3 : ℤ[X]) +
        C ((3 * (a : ℤ) - (a : ℤ) ^ 2) / 2)) := by
  let f (k : ℕ) : ℤ[X] := X ^ (k * (k + (a - 2) * n)) *
    polyQBinom ℤ (a * n) k * polyQBinom ℤ (a * n - k) (k + (a - 2) * n)
  have hsum_split : ∑ k ∈ Icc 1 (n - 1), f k =
      ∑ k ∈ Icc 1 (n / 2), f k + ∑ k ∈ Icc (n / 2 + 1) (n - 1), f k := by
    rw [← sum_union (disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [mem_Icc] at hx1 hx2; omega)]
    congr 1; ext x; simp only [mem_Icc, mem_union]; omega
  have htail_dvd : cyclotomic n ℤ ^ 2 ∣ ∑ k ∈ Icc (n / 2 + 1) (n - 1), f k :=
    dvd_sum fun k hk ↦ by
      have hmk := mem_Icc.mp hk
      have hd1 : cyclotomic n ℤ ∣ polyQBinom ℤ (a * n) k := by
        simpa using cyclotomic_dvd_polyQBinom_of_lt ℤ hn a 0 (r := 0) (s := k) (by omega) (by omega)
      have hd2 : cyclotomic n ℤ ∣ polyQBinom ℤ (a * n - k) (k + (a - 2) * n) := by
        have h := cyclotomic_dvd_polyQBinom_of_lt ℤ hn (a - 1) (a - 2) (r := n - k) (s := k)
          (by omega) (by omega)
        rwa [show (a - 1) * n + (n - k) = a * n - k by
          rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left n (by omega : 0 < a); omega,
          add_comm ((a - 2) * n) k] at h
      dsimp only [f]; rw [mul_assoc, sq]; exact dvd_mul_of_dvd_right (mul_dvd_mul hd1 hd2) _
  have hhead_tail := cyclotomic_sq_dvd_trinom_tail_sum (by decide : 1 ≤ 2) ha hn
  rw [show ((a * choose (a - 1) (a - 2) : ℕ) : ℤ[X]) = 2 * (choose a 2 : ℤ[X]) by
    exact_mod_cast show a * choose (a - 1) (a - 2) = 2 * choose a 2 by
      rw [← choose_symm (by omega : a - 2 ≤ a - 1), show a - 1 - (a - 2) = 1 by omega,
        choose_one_right, nat_two_mul_choose_two]] at hhead_tail
  have hch2 : (2 : ℤ) * (choose a 2 : ℤ) = (a : ℤ) * ((a : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) (nat_two_mul_choose_two a)
    push_cast [Nat.cast_sub (by omega : 1 ≤ a)] at this; exact this
  have hch3 : (6 : ℤ) * (choose (a + 1) 3 : ℤ) = ((a : ℤ) + 1) * (a : ℤ) * ((a : ℤ) - 1) := by
    have := congrArg (Nat.cast (R := ℤ)) (nat_six_mul_choose_succ_three ha)
    push_cast [Nat.cast_sub (by omega : 1 ≤ a)] at this; exact this
  have hp1 : ((choose a 2 : ℤ[X]) + (a : ℤ[X]) - 2 * (choose a 2 : ℤ[X])) =
      C ((3 * (a : ℤ) - (a : ℤ) ^ 2) / 2) := by
    have hc1 : (choose a 2 : ℤ) + (a : ℤ) - 2 * (choose a 2 : ℤ) =
        (3 * (a : ℤ) - (a : ℤ) ^ 2) / 2 := Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
      (by linear_combination -hch2 - Int.mul_ediv_cancel' (even_three_mul_sub_sq (a : ℤ)))
    simpa [_root_.map_sub, _root_.map_add, _root_.map_mul] using congrArg C hc1
  have hp2 : (((a - 2 : ℕ) : ℤ[X]) * (choose a 2 : ℤ[X]) +
      (((a * (a - 1) : ℕ) : ℤ[X]) + (choose a 2 : ℤ[X]))) = 3 * (choose (a + 1) 3 : ℤ[X]) := by
    have hc2 : ((a - 2 : ℕ) : ℤ) * (choose a 2 : ℤ) +
        (((a * (a - 1) : ℕ) : ℤ) + (choose a 2 : ℤ)) = 3 * (choose (a + 1) 3 : ℤ) := by
      rw [Nat.cast_sub ha, show ((2 : ℕ) : ℤ) = 2 by rfl, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
        (by linear_combination ((a : ℤ) - 1) * hch2 - hch3)
    simpa [_root_.map_add, _root_.map_mul] using congrArg C hc2
  have hdiv := dvd_add (dvd_add (dvd_add (eq20_polyQBinom_two_mod_sq hn a)
    (cyclotomic_sq_dvd_X_pow_mul_polyQBinom_one a hn)) hhead_tail) htail_dvd
  rw [eq19_qTrinom_two_split ha hn, show ∑ k ∈ Icc 1 (n - 1), _ = _ from hsum_split]
  exact dvd_eq_of_eq hdiv (by linear_combination -hp1 + (n : ℤ[X]) * (1 - X ^ n) * hp2)
/-- Supercongruence modulo $\Phi_n(X)^2$ over `R` for $\binom{an}{an - 2n}_X$ ($a \ge 2$). -/
theorem thm3_qTrinom_mod_cyclotomic_sq_ring (R : Type*) [CommRing R] {a n : ℕ} (ha : 2 ≤ a)
    (hn : 1 ≤ n) : cyclotomic n R ^ 2 ∣ polyQTrinom R (a * n) ((a : ℤ) * (n : ℤ) - 2 * (n : ℤ)) -
      (2 * (choose a 2 : R[X]) * polyPentagonalR R n -
        3 * (n : R[X]) * (1 - X ^ n) * (choose (a + 1) 3 : R[X]) +
        C (((3 * (a : ℤ) - (a : ℤ) ^ 2) / 2 : ℤ) : R)) := by
  rcases thm3_qTrinom_mod_cyclotomic_sq ha hn with ⟨Q, hQ⟩; refine ⟨Q.map (Int.castRingHom R), ?_⟩
  simpa only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_cyclotomic_int, Polynomial.map_natCast, Polynomial.map_ofNat, Polynomial.map_one,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, map_polyQTrinom,
    map_polyPentagonalR] using congrArg (Polynomial.map (Int.castRingHom R)) hQ
/-- Expanded-polynomial form of the supercongruence for $\binom{an}{an - 2n}_X \pmod{\Phi_n^2}$. -/
theorem thm3_qTrinom_mod_cyclotomic_sq_expanded {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) :
    cyclotomic n ℤ ^ 2 ∣ polyQTrinom ℤ (a * n) ((a : ℤ) * (n : ℤ) - 2 * (n : ℤ)) -
      (-(((a + 1) * a * (a - 1) / 2 : ℕ) : ℤ[X]) * (n : ℤ[X]) * (1 - X ^ n) +
        C ((3 * (a : ℤ) - (a : ℤ) ^ 2) / 2) +
        ((a * (a - 1) : ℕ) : ℤ[X]) * polyPentagonalR ℤ n) := by
  have hc1 : (2 : ℤ[X]) * (choose a 2 : ℤ[X]) = ((a * (a - 1) : ℕ) : ℤ[X]) := by
    exact_mod_cast nat_two_mul_choose_two a
  have hc2 : (3 : ℤ[X]) * (choose (a + 1) 3 : ℤ[X]) =
      (((a + 1) * a * (a - 1) / 2 : ℕ) : ℤ[X]) := by
    exact_mod_cast show 3 * choose (a + 1) 3 = (a + 1) * a * (a - 1) / 2 by
      rw [← nat_six_mul_choose_succ_three ha]; omega
  refine dvd_eq_of_eq (thm3_qTrinom_mod_cyclotomic_sq ha hn) ?_
  linear_combination -polyPentagonalR ℤ n * hc1 + (n : ℤ[X]) * (1 - X ^ n) * hc2
private lemma thm3_spec {a n : ℕ} (ha : 2 ≤ a) (hn : 1 ≤ n) {j : ℤ} {rhs : ℤ[X]}
    (hj : (a : ℤ) * (n : ℤ) - 2 * (n : ℤ) = j) (hr : 2 * (choose a 2 : ℤ[X]) *
      polyPentagonalR ℤ n - 3 * (n : ℤ[X]) * (1 - X ^ n) * (choose (a + 1) 3 : ℤ[X]) +
        C ((3 * (a : ℤ) - (a : ℤ) ^ 2) / 2) = rhs) :
    cyclotomic n ℤ ^ 2 ∣ polyQTrinom ℤ (a * n) j - rhs :=
  hj ▸ hr ▸ thm3_qTrinom_mod_cyclotomic_sq ha hn
/-- Specialization $n = 3m$ ($a \ge 2, m \ge 1$) of $\binom{an}{an - 2n}_X \pmod{\Phi_n^2}$. -/
theorem thm3_qTrinom_three_mul {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) : cyclotomic (3 * m) ℤ ^ 2 ∣
    polyQTrinom ℤ (a * (3 * m)) ((a : ℤ) * (3 * (m : ℤ)) - 2 * (3 * (m : ℤ))) -
      ((-1 : ℤ[X]) ^ m * 2 * (choose a 2 : ℤ[X]) * (1 + X ^ m) * X ^ (m * (3 * m - 1) / 2) -
        9 * (m : ℤ[X]) * (1 - X ^ (3 * m)) * (choose (a + 1) 3 : ℤ[X]) +
        C ((3 * (a : ℤ) - (a : ℤ) ^ 2) / 2)) :=
  thm3_spec ha (by omega) (by push_cast; ring) (by rw [polyPentagonalR_three_mul]; push_cast; ring)
/-- Specialization $n = 3m + 1$ ($a \ge 2$) of $\binom{an}{an - 2n}_X \pmod{\Phi_n^2}$. -/
theorem thm3_qTrinom_three_mul_add_one {a m : ℕ} (ha : 2 ≤ a) : cyclotomic (3 * m + 1) ℤ ^ 2 ∣
    polyQTrinom ℤ (a * (3 * m + 1)) ((a : ℤ) * (3 * (m : ℤ) + 1) - 2 * (3 * (m : ℤ) + 1)) -
      ((-1 : ℤ[X]) ^ m * 2 * (choose a 2 : ℤ[X]) * X ^ (m * (3 * m + 1) / 2) -
        3 * (3 * (m : ℤ[X]) + 1) * (1 - X ^ (3 * m + 1)) * (choose (a + 1) 3 : ℤ[X]) +
        C ((3 * (a : ℤ) - (a : ℤ) ^ 2) / 2)) :=
  thm3_spec ha (by omega) (by push_cast; ring)
    (by rw [polyPentagonalR_three_mul_add_one]; push_cast; ring)
/-- Specialization $n = 3m - 1$ ($a \ge 2, m \ge 1$) of $\binom{an}{an - 2n}_X \pmod{\Phi_n^2}$. -/
theorem thm3_qTrinom_three_mul_sub_one {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) :
    cyclotomic (3 * m - 1) ℤ ^ 2 ∣ polyQTrinom ℤ (a * (3 * m - 1))
        ((a : ℤ) * ((3 * m - 1 : ℕ) : ℤ) - 2 * ((3 * m - 1 : ℕ) : ℤ)) -
      ((-1 : ℤ[X]) ^ m * 2 * (choose a 2 : ℤ[X]) * X ^ (m * (3 * m - 1) / 2) -
        3 * ((3 * m - 1 : ℕ) : ℤ[X]) * (1 - X ^ (3 * m - 1)) * (choose (a + 1) 3 : ℤ[X]) +
        C ((3 * (a : ℤ) - (a : ℤ) ^ 2) / 2)) :=
  thm3_spec ha (by omega) rfl (by rw [polyPentagonalR_three_mul_sub_one ℤ hm]; ring)
/-- Central supercongruence $\binom{2n}{0}_X \equiv 2 R_n(X) - 3n(1 - X^n) + 1 \pmod{\Phi_n^2}$. -/
theorem thm8_qTrinom_two_mul_zero {n : ℕ} (hn : 1 ≤ n) : cyclotomic n ℤ ^ 2 ∣
    polyQTrinom ℤ (2 * n) 0 - (2 * polyPentagonalR ℤ n - 3 * (n : ℤ[X]) * (1 - X ^ n) + 1) :=
  thm3_spec le_rfl hn (by push_cast; ring) (by norm_num)
/-- Specialization $n = 3m$ ($m \ge 1$) of $\binom{2n}{0}_X \pmod{\Phi_n(X)^2}$. -/
theorem thm8_qTrinom_three_mul {m : ℕ} (hm : 1 ≤ m) : cyclotomic (3 * m) ℤ ^ 2 ∣
    polyQTrinom ℤ (2 * (3 * m)) 0 - (2 * (-1 : ℤ[X]) ^ m * (1 + X ^ m) *
      X ^ (m * (3 * m - 1) / 2) - 9 * (m : ℤ[X]) * (1 - X ^ (3 * m)) + 1) :=
  thm3_spec le_rfl (by omega) (by push_cast; ring)
    (by rw [polyPentagonalR_three_mul]; push_cast; norm_num; ring)
/-- Specialization $n = 3m + 1$ of $\binom{2n}{0}_X \pmod{\Phi_n(X)^2}$. -/
theorem thm8_qTrinom_three_mul_add_one (m : ℕ) : cyclotomic (3 * m + 1) ℤ ^ 2 ∣
    polyQTrinom ℤ (2 * (3 * m + 1)) 0 - (2 * (-1 : ℤ[X]) ^ m * X ^ (m * (3 * m + 1) / 2) -
      3 * (3 * (m : ℤ[X]) + 1) * (1 - X ^ (3 * m + 1)) + 1) :=
  thm3_spec le_rfl (by omega) (by push_cast; ring)
    (by rw [polyPentagonalR_three_mul_add_one]; push_cast; norm_num; ring)
/-- Specialization $n = 3m - 1$ ($m \ge 1$) of $\binom{2n}{0}_X \pmod{\Phi_n(X)^2}$. -/
theorem thm8_qTrinom_three_mul_sub_one {m : ℕ} (hm : 1 ≤ m) : cyclotomic (3 * m - 1) ℤ ^ 2 ∣
    polyQTrinom ℤ (2 * (3 * m - 1)) 0 - (2 * (-1 : ℤ[X]) ^ m * X ^ (m * (3 * m - 1) / 2) -
      3 * ((3 * m - 1 : ℕ) : ℤ[X]) * (1 - X ^ (3 * m - 1)) + 1) :=
  thm3_spec le_rfl (by omega) (by push_cast; ring)
    (by rw [polyPentagonalR_three_mul_sub_one ℤ hm]; norm_num; ring)

end Papers.arxiv_2202_09781
