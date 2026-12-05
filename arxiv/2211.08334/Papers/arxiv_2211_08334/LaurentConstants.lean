module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2211_08334.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Laurent Polynomial Constant Terms and Base-$p$ Digit Extraction

This module formalizes the Laurent-polynomial constant-term extraction and base-$p$ digit
framework underlying Florian Sprung's representation of the logarithm matrix in terms of $p$-adic
digits from `arXiv:2211.08334`:
- evaluation of Laurent polynomials and root-of-unity orthogonality yielding the constant-term
  summation identity $\sum_{\zeta \in \mu_{p^n}} P(\zeta) = c_0 p^n$ over any field with a
  primitive $p^n$-th root of unity and over $\mathbb{C}_p$;
- base-$p$ digits of natural numbers and $p$-adic integers $b \in \mathbb{Z}_p$, together with
  signed base-$p$ zero uniqueness (no cancellation across scales $p^i$);
- constant-term extraction for $x^{-b} \mathcal{Log}_{a_p}^{(n)}(x)$, yielding the algebraic core
  of Proposition `\label{Proposition}`:
  $$\sum_{\zeta \in \mu_{p^n}} \zeta^{-b} \mathcal{Log}_{a_p}^{(n)}(\zeta) =
    p^n Y_0 Y_1 \cdots Y_{n-1} R_n.$$

## Main declarations

- `Papers.«arxiv-2211.08334».evalLaurent`: evaluation of a Laurent polynomial at a field element.
- `Papers.«arxiv-2211.08334».sum_zpow_nthRootsFinset`: root-of-unity orthogonality for integer
  powers.
- `Papers.«arxiv-2211.08334».sum_evalLaurent_nthRootsFinset` and
  `Papers.«arxiv-2211.08334».sum_evalLaurent_nthRootsFinset_padicComplex`: constant-term summation
  over $p^n$-th roots of unity.
- `Papers.«arxiv-2211.08334».natDigit`, `Papers.«arxiv-2211.08334».padicDigit`,
  `Papers.«arxiv-2211.08334».signedBaseP_eq_zero_of_sum_eq_zero`: base-$p$ digits and signed
  base-$p$ zero uniqueness.
- `Papers.«arxiv-2211.08334».shiftedStepLaurent`,
  `Papers.«arxiv-2211.08334».coeff_zero_shifted_logMatrixApprox`,
  `Papers.«arxiv-2211.08334».sum_rootsOfUnity_logMatrixApprox`: constant-term extraction and root
  summation for $\mathcal{Log}_{a_p}^{(n)}$.

## Source correspondence

- Section 4 (`arXiv:2211.08334`, p. 3, `\label{Proposition}`): root-of-unity sum formula for
  $\mathcal{Log}_{a_p}^{(n)}$ in terms of chromatic digit matrices.
- Section 5 (`arXiv:2211.08334`, p. 4, `\label{constants}` and proof of `\label{Proposition}`):
  constant-term lemma for Laurent polynomials over $\mathbb{C}_p$, non-cancellation of signed
  base-$p$ exponents, and constant-term extraction of $x^{-b} \mathcal{Log}_{a_p}^{(n)}(x)$.
-/

public section

open Polynomial Matrix

namespace Papers.arxiv_2211_08334

/-! ### Laurent polynomial evaluation and root-of-unity orthogonality -/

section LaurentEval

variable {K : Type*} [Field K]

/-- Evaluation of a Laurent polynomial $P \in K[T, T^{-1}]$ at a field element $\zeta \in K$,
defined by $\sum_i c_i \zeta^i$. -/
noncomputable def evalLaurent (P : LaurentPolynomial K) (ζ : K) : K :=
  P.coeff.sum fun i c ↦ c * ζ ^ i

/-- Unfolding lemma for `evalLaurent`. -/
theorem evalLaurent_def (P : LaurentPolynomial K) (ζ : K) :
    evalLaurent P ζ = P.coeff.sum fun i c ↦ c * ζ ^ i := by
  rfl

/-- Evaluation of the zero Laurent polynomial is zero. -/
@[simp]
theorem evalLaurent_zero (ζ : K) : evalLaurent (0 : LaurentPolynomial K) ζ = 0 := by
  simp [evalLaurent_def]

/-- Evaluation of a Laurent polynomial is additive. -/
@[simp]
theorem evalLaurent_add (P Q : LaurentPolynomial K) (ζ : K) :
    evalLaurent (P + Q) ζ = evalLaurent P ζ + evalLaurent Q ζ := by
  rw [evalLaurent_def, evalLaurent_def, evalLaurent_def]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Evaluation of the negation of a Laurent polynomial. -/
@[simp]
theorem evalLaurent_neg (P : LaurentPolynomial K) (ζ : K) :
    evalLaurent (-P) ζ = -evalLaurent P ζ := by
  apply eq_neg_of_add_eq_zero_left
  rw [← evalLaurent_add, neg_add_cancel, evalLaurent_zero]

/-- Evaluation of the difference of two Laurent polynomials. -/
@[simp]
theorem evalLaurent_sub (P Q : LaurentPolynomial K) (ζ : K) :
    evalLaurent (P - Q) ζ = evalLaurent P ζ - evalLaurent Q ζ := by
  rw [sub_eq_add_neg, evalLaurent_add, evalLaurent_neg, ← sub_eq_add_neg]

/-- Evaluation of `C a * T n` at `ζ` is `a * ζ ^ n`. -/
theorem evalLaurent_C_mul_T (a ζ : K) (n : ℤ) :
    evalLaurent (LaurentPolynomial.C a * LaurentPolynomial.T n) ζ = a * ζ ^ n := by
  rw [evalLaurent_def, ← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.sum_single_index (zero_mul (ζ ^ n))

/-- Evaluation of a constant Laurent polynomial `C a` is `a`. -/
@[simp]
theorem evalLaurent_C (a ζ : K) : evalLaurent (LaurentPolynomial.C a) ζ = a := by
  simpa using evalLaurent_C_mul_T a ζ 0

/-- Evaluation of a Laurent monomial `T n` at `ζ` is `ζ ^ n`. -/
@[simp]
theorem evalLaurent_T (n : ℤ) (ζ : K) : evalLaurent (LaurentPolynomial.T n) ζ = ζ ^ n := by
  simpa using evalLaurent_C_mul_T 1 ζ n

/-- At a nonzero point $\zeta \neq 0$, `evalLaurent P ζ` agrees with `LaurentPolynomial.eval₂`. -/
theorem evalLaurent_eq_eval₂ (P : LaurentPolynomial K) {ζ : K} (hζ : ζ ≠ 0) :
    evalLaurent P ζ = LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 ζ hζ) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => rw [evalLaurent_add, map_add, hP, hQ]
  | C_mul_T n a => rw [evalLaurent_C_mul_T, LaurentPolynomial.eval₂_C_mul_T]; simp

/-- At a nonzero point $\zeta \neq 0$, `evalLaurent` is multiplicative. -/
@[simp]
theorem evalLaurent_mul (P Q : LaurentPolynomial K) {ζ : K} (hζ : ζ ≠ 0) :
    evalLaurent (P * Q) ζ = evalLaurent P ζ * evalLaurent Q ζ := by
  rw [evalLaurent_eq_eval₂ _ hζ, evalLaurent_eq_eval₂ _ hζ, evalLaurent_eq_eval₂ _ hζ, map_mul]

/-- Evaluating the Laurent image of an ordinary polynomial agrees with `Polynomial.eval`. -/
@[simp]
theorem evalLaurent_toLaurent (P : K[X]) (ζ : K) :
    evalLaurent P.toLaurent ζ = P.eval ζ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, evalLaurent_add, Polynomial.eval_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, evalLaurent_C_mul_T, Polynomial.eval_monomial, zpow_natCast]

/-- Root-of-unity orthogonality for integer powers over any field containing a primitive $N$-th
root of unity: $\sum_{\zeta \in \mu_N} \zeta^k = N$ if $N \mid k$ and $0$ otherwise. -/
theorem sum_zpow_nthRootsFinset {N : ℕ} (hN : 0 < N)
    (hζ₀ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ N) (k : ℤ) :
    ∑ ζ ∈ Polynomial.nthRootsFinset N (1 : K), ζ ^ k =
      if (N : ℤ) ∣ k then (N : K) else 0 := by
  classical
  obtain ⟨ζ₀, hζ₀⟩ := hζ₀
  have hNe : NeZero N := ⟨hN.ne'⟩
  have hfin : Polynomial.nthRootsFinset N (1 : K) = (Finset.range N).image (fun j ↦ ζ₀ ^ j) := by
    ext ξ; rw [Polynomial.mem_nthRootsFinset hN 1, Finset.mem_image]
    exact ⟨fun hξ ↦ let ⟨j, hj, hj'⟩ := hζ₀.eq_pow_of_pow_eq_one hξ
        ⟨j, Finset.mem_range.mpr hj, hj'⟩,
      fun ⟨j, _, hj⟩ ↦ by rw [← hj, ← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one, one_pow]⟩
  have hinj : Set.InjOn (fun j ↦ ζ₀ ^ j) (Finset.range N : Set ℕ) := fun i hi j hj hij ↦
    hζ₀.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  rw [hfin, Finset.sum_image hinj]
  have hreidx : ∑ j ∈ Finset.range N, (ζ₀ ^ j) ^ k = ∑ j ∈ Finset.range N, (ζ₀ ^ k) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← zpow_natCast ζ₀ j, ← zpow_mul, ← zpow_natCast (ζ₀ ^ k) j, ← zpow_mul, mul_comm]
  rw [hreidx]
  split_ifs with hdvd
  · simp [(hζ₀.zpow_eq_one_iff_dvd k).mpr hdvd]
  · have hne1 : ζ₀ ^ k ≠ 1 := fun h ↦ hdvd ((hζ₀.zpow_eq_one_iff_dvd k).mp h)
    have hpow : (ζ₀ ^ k) ^ N = 1 := by
      rw [← zpow_natCast (ζ₀ ^ k) N, ← zpow_mul, mul_comm, zpow_mul, hζ₀.zpow_eq_one, one_zpow]
    have hgeom := geom_sum_mul (ζ₀ ^ k) N
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)

/-- Constant-term summation over $p^n$-th roots of unity: if a Laurent polynomial $P \in
K[T, T^{-1}]$ is supported in $[-(p^n - 1), p^n - 1]$ and $K$ contains a primitive $p^n$-th root
of unity, then $\sum_{\zeta \in \mu_{p^n}} P(\zeta) = c_0 p^n$. -/
theorem sum_evalLaurent_nthRootsFinset {p n : ℕ} (hp : 0 < p)
    (hζ₀ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n)) (P : LaurentPolynomial K)
    (hsupp : ∀ i ∈ P.coeff.support,
      -((p ^ n - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ ((p ^ n - 1 : ℕ) : ℤ)) :
    ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K), evalLaurent P ζ =
      P.coeff 0 * (p : K) ^ n := by
  classical
  have hN : 0 < p ^ n := pow_pos hp n
  calc ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K), evalLaurent P ζ
      = ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
          ∑ i ∈ P.coeff.support, P.coeff i * ζ ^ i :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [evalLaurent_def, Finsupp.sum]
    _ = ∑ i ∈ P.coeff.support,
          P.coeff i * ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K), ζ ^ i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i ∈ P.coeff.support,
          P.coeff i * (if i = 0 then ((p ^ n : ℕ) : K) else 0) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [sum_zpow_nthRootsFinset hN hζ₀ i]
        congr 1
        have ⟨hlo, hhi⟩ := hsupp i hi
        have hcast : ((p ^ n - 1 : ℕ) : ℤ) = ((p ^ n : ℕ) : ℤ) - 1 := by omega
        have hiff : ((p ^ n : ℕ) : ℤ) ∣ i ↔ i = 0 := by
          constructor
          · rintro ⟨q, rfl⟩
            have hq0 : q = 0 := by nlinarith
            simp [hq0]
          · rintro rfl; exact dvd_zero _
        simp only [hiff]
    _ = P.coeff 0 * (p : K) ^ n := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Nat.cast_pow]
        split_ifs with h0
        · rfl
        · rw [Finsupp.notMem_support_iff.mp h0, zero_mul]

/-- Constant-term summation over $p^n$-th roots of unity in $\mathbb{C}_p$ (Lemma
`\label{constants}`): for any Laurent polynomial $P \in \mathbb{C}_p[T, T^{-1}]$ supported in
$[-(p^n - 1), p^n - 1]$, $\sum_{\zeta \in \mu_{p^n}} P(\zeta) = c_0 p^n$. -/
theorem sum_evalLaurent_nthRootsFinset_padicComplex {p : ℕ} [hp : Fact p.Prime] (n : ℕ)
    (P : LaurentPolynomial ℂ_[p])
    (hsupp : ∀ i ∈ P.coeff.support,
      -((p ^ n - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ ((p ^ n - 1 : ℕ) : ℤ)) :
    ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : ℂ_[p]), evalLaurent P ζ =
      P.coeff 0 * (p : ℂ_[p]) ^ n := by
  have : NeZero ((p ^ n : ℕ) : ℂ_[p]) := ⟨by exact_mod_cast pow_ne_zero n hp.out.ne_zero⟩
  have : HasEnoughRootsOfUnity ℂ_[p] (p ^ n) := IsSepClosed.hasEnoughRootsOfUnity ℂ_[p] (p ^ n)
  exact sum_evalLaurent_nthRootsFinset hp.out.pos
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (p ^ n)) P hsupp

end LaurentEval

/-! ### Base-$p$ digits and signed base-$p$ zero uniqueness -/

section BasePDigits

/-- The $i$-th base-$p$ digit of a natural number $b$: $\lfloor b / p^i \rfloor \bmod p$. -/
def natDigit (p b i : ℕ) : ℕ := (b / p ^ i) % p

/-- Unfolding lemma for `natDigit`. -/
theorem natDigit_def (p b i : ℕ) : natDigit p b i = (b / p ^ i) % p := by rfl

/-- Every base-$p$ digit of a natural number is strictly less than $p$ when $p > 0$. -/
theorem natDigit_lt {p : ℕ} (hp : 0 < p) (b i : ℕ) : natDigit p b i < p := Nat.mod_lt _ hp

/-- The list of the first $n$ base-$p$ digits of a natural number $b$. -/
def natDigitsList (p b n : ℕ) : List ℕ := (List.range n).map (natDigit p b)

/-- Unfolding lemma for `natDigitsList`. -/
theorem natDigitsList_def (p b n : ℕ) :
    natDigitsList p b n = (List.range n).map (natDigit p b) := by rfl

/-- Length of `natDigitsList p b n` is $n$. -/
@[simp]
theorem natDigitsList_length (p b n : ℕ) : (natDigitsList p b n).length = n := by
  simp [natDigitsList_def]

/-- The $i$-th entry of `natDigitsList p b n` is `natDigit p b i`. -/
@[simp]
theorem natDigitsList_getElem (p b n i : ℕ) (hi : i < (natDigitsList p b n).length) :
    (natDigitsList p b n)[i] = natDigit p b i := by simp [natDigitsList_def]

/-- The $i$-th base-$p$ digit of a $p$-adic integer $b \in \mathbb{Z}_p$, extracted from its
residue modulo $p^{i+1}$. -/
noncomputable def padicDigit {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) (i : ℕ) : ℕ :=
  natDigit p (PadicInt.toZModPow (i + 1) b).val i

/-- Unfolding lemma for `padicDigit`. -/
theorem padicDigit_def {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) (i : ℕ) :
    padicDigit b i = natDigit p (PadicInt.toZModPow (i + 1) b).val i := by rfl

/-- Every base-$p$ digit of $b \in \mathbb{Z}_p$ is strictly less than $p$. -/
theorem padicDigit_lt {p : ℕ} [hp : Fact p.Prime] (b : ℤ_[p]) (i : ℕ) : padicDigit b i < p :=
  natDigit_lt hp.out.pos _ i

/-- Consistency of `padicDigit`: for any $i < n$, the $i$-th base-$p$ digit of $b \in \mathbb{Z}_p$
agrees with the $i$-th base-$p$ digit of `(PadicInt.toZModPow n b).val`. -/
theorem padicDigit_eq_natDigit_toZModPow {p : ℕ} [hp : Fact p.Prime] (b : ℤ_[p]) {i n : ℕ}
    (hi : i < n) : padicDigit b i = natDigit p (PadicInt.toZModPow n b).val i := by
  have hle : i + 1 ≤ n := Nat.succ_le_of_lt hi
  have hdvd : p ^ (i + 1) ∣ p ^ n := pow_dvd_pow p hle
  have : NeZero (p ^ (i + 1)) := ⟨pow_ne_zero (i + 1) hp.out.ne_zero⟩
  have hcast : ZMod.castHom hdvd (ZMod (p ^ (i + 1))) (PadicInt.toZModPow n b) =
      PadicInt.toZModPow (i + 1) b :=
    congrArg (fun f ↦ f b) (PadicInt.zmod_cast_comp_toZModPow (i + 1) n hle)
  have hval : (PadicInt.toZModPow (i + 1) b).val =
      (PadicInt.toZModPow n b).val % p ^ (i + 1) := by
    conv_lhs =>
      rw [← hcast, ← ZMod.natCast_zmod_val (PadicInt.toZModPow n b), map_natCast, ZMod.val_natCast]
  rw [padicDigit_def, natDigit_def, natDigit_def, hval]
  set m := (PadicInt.toZModPow n b).val
  have hpi : 0 < p ^ i := pow_pos hp.out.pos i
  have hdecomp : m = m % p ^ (i + 1) + p ^ i * (p * (m / p ^ (i + 1))) := by
    simpa [pow_succ, mul_assoc] using (Nat.mod_add_div m (p ^ (i + 1))).symm
  conv_rhs => rw [hdecomp]
  rw [Nat.add_mul_div_left _ _ hpi, Nat.add_mul_mod_self_left]

/-- The list of the first $n$ base-$p$ digits of a $p$-adic integer $b \in \mathbb{Z}_p$. -/
noncomputable def padicDigitsList {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) (n : ℕ) : List ℕ :=
  (List.range n).map (padicDigit b)

/-- Unfolding lemma for `padicDigitsList`. -/
theorem padicDigitsList_def {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) (n : ℕ) :
    padicDigitsList b n = (List.range n).map (padicDigit b) := by rfl

/-- Length of `padicDigitsList b n` is $n$. -/
@[simp]
theorem padicDigitsList_length {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) (n : ℕ) :
    (padicDigitsList b n).length = n := by simp [padicDigitsList_def]

/-- The $i$-th entry of `padicDigitsList b n` is `padicDigit b i`. -/
@[simp]
theorem padicDigitsList_getElem {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) (n i : ℕ)
    (hi : i < (padicDigitsList b n).length) :
    (padicDigitsList b n)[i] = padicDigit b i := by simp [padicDigitsList_def]

/-- The first $n$ base-$p$ digits of $b \in \mathbb{Z}_p$ equal the first $n$ base-$p$ digits of
`(PadicInt.toZModPow n b).val`. -/
theorem padicDigitsList_eq_natDigitsList_toZModPow {p : ℕ} [Fact p.Prime] (b : ℤ_[p]) (n : ℕ) :
    padicDigitsList b n = natDigitsList p (PadicInt.toZModPow n b).val n := by
  rw [padicDigitsList_def, natDigitsList_def]
  exact List.map_congr_left fun i hi ↦ padicDigit_eq_natDigit_toZModPow b (List.mem_range.mp hi)

/-- Base-$p$ expansion of a natural number $b < p^n$. -/
theorem nat_eq_sum_digits {p b n : ℕ} (hb : b < p ^ n) :
    b = ∑ i ∈ Finset.range n, natDigit p b i * p ^ i := by
  induction n generalizing b with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at hb; simp [hb]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hdiv_lt : b / p < p ^ n := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hb)
    have hshift : ∀ i, natDigit p b (i + 1) = natDigit p (b / p) i := fun i ↦ by
      rw [natDigit_def, natDigit_def, pow_succ', Nat.div_div_eq_div_mul]
    simp_rw [hshift, pow_succ', ← mul_assoc, mul_comm _ p, mul_assoc]
    rw [← Finset.mul_sum, ← ih hdiv_lt, pow_zero, mul_one, natDigit_def, pow_zero, Nat.div_one,
      Nat.mul_comm, Nat.div_add_mod']

/-- Base-$p$ expansion of the canonical representative `(PadicInt.toZModPow n b).val` of
$b \in \mathbb{Z}_p$ modulo $p^n$. -/
theorem toZModPow_val_eq_sum_padicDigit {p : ℕ} [hp : Fact p.Prime] (b : ℤ_[p]) (n : ℕ) :
    (PadicInt.toZModPow n b).val = ∑ i ∈ Finset.range n, padicDigit b i * p ^ i := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rw [nat_eq_sum_digits (ZMod.val_lt (PadicInt.toZModPow n b))]
  exact Finset.sum_congr rfl fun i hi ↦
    (padicDigit_eq_natDigit_toZModPow b (Finset.mem_range.mp hi)).symm ▸ rfl

/-- Signed base-$p$ zero uniqueness (no cancellation across scales $p^i$): if $|j_i| < p$ for all
$i < n$ and $\sum_{i=0}^{n-1} j_i p^i = 0$, then $j_i = 0$ for all $i < n$. -/
theorem signedBaseP_eq_zero_of_sum_eq_zero {p n : ℕ} (hp : 2 ≤ p) {j : ℕ → ℤ}
    (hj : ∀ i < n, |j i| < (p : ℤ))
    (hsum : ∑ i ∈ Finset.range n, j i * (p : ℤ) ^ i = 0) :
    ∀ i < n, j i = 0 := by
  induction n generalizing j with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rw [Finset.sum_range_succ'] at hsum
    simp only [pow_zero, mul_one, pow_succ'] at hsum
    have hfactor : ∑ i ∈ Finset.range n, j (i + 1) * ((p : ℤ) * (p : ℤ) ^ i) =
        (p : ℤ) * ∑ i ∈ Finset.range n, j (i + 1) * (p : ℤ) ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor] at hsum
    have hp0 : (0 : ℤ) < (p : ℤ) := by omega
    have hj0 : j 0 = 0 := by
      have hj0_abs : |j 0| < (p : ℤ) := hj 0 (Nat.zero_lt_succ n)
      set S := ∑ i ∈ Finset.range n, j (i + 1) * (p : ℤ) ^ i
      have hmul : j 0 = (p : ℤ) * (-S) := by linarith
      rw [hmul, abs_mul, abs_of_pos hp0] at hj0_abs
      have hS0 : |-S| = 0 := by nlinarith [abs_nonneg (-S)]
      rw [abs_eq_zero] at hS0; rw [hmul, hS0, mul_zero]
    rw [hj0, add_zero] at hsum
    have hih := ih (fun i hi ↦ hj (i + 1) (Nat.succ_lt_succ hi))
      ((mul_eq_zero.mp hsum).resolve_left hp0.ne')
    intro i hi; cases i with
    | zero => exact hj0
    | succ k => exact hih k (Nat.lt_of_succ_lt_succ hi)

end BasePDigits

/-! ### Constant-term extraction and Proposition `\label{Proposition}` -/

section ConstantTermExtraction

/-- The $i$-th shifted Laurent cyclotomic factor $x^{-b_i p^i} M_{i+1}(x)$ over
`LaurentPolynomial R`. -/
noncomputable def shiftedStepLaurent {R : Type*} [CommRing R] (a_p ε : R) (p b_i i : ℕ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial R) :=
  (LaurentPolynomial.T (-((b_i * p ^ i : ℕ) : ℤ)) : LaurentPolynomial R) •
    (cyclotomicStepMatrix a_p ε p (i + 1)).map Polynomial.toLaurent

/-- Unfolding lemma for `shiftedStepLaurent`. -/
theorem shiftedStepLaurent_def {R : Type*} [CommRing R] (a_p ε : R) (p b_i i : ℕ) :
    shiftedStepLaurent a_p ε p b_i i =
      (LaurentPolynomial.T (-((b_i * p ^ i : ℕ) : ℤ)) : LaurentPolynomial R) •
        (cyclotomicStepMatrix a_p ε p (i + 1)).map Polynomial.toLaurent := by
  rfl

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide

private def IsScaledSupported {R : Type*} [CommRing R] (p s m : ℕ)
    (f : LaurentPolynomial R) : Prop :=
  ∀ e ∈ f.coeff.support, ∃ k : ℤ, e = k * (p : ℤ) ^ s ∧ |k| < (p : ℤ) ^ m

private lemma isScaledSupported_zero {R : Type*} [CommRing R] (p s m : ℕ) :
    IsScaledSupported p s m (0 : LaurentPolynomial R) := fun _ he ↦ by simp at he

private lemma isScaledSupported_add {R : Type*} [CommRing R] {p s m : ℕ}
    {f g : LaurentPolynomial R} (hf : IsScaledSupported p s m f)
    (hg : IsScaledSupported p s m g) : IsScaledSupported p s m (f + g) := fun e he ↦
  (Finset.mem_union.mp (Finsupp.support_add he)).elim (hf e) (hg e)

private lemma isScaledSupported_sum {R : Type*} [CommRing R] {ι : Type*} {p s m : ℕ}
    (t : Finset ι) (F : ι → LaurentPolynomial R) (hF : ∀ x ∈ t, IsScaledSupported p s m (F x)) :
    IsScaledSupported p s m (∑ x ∈ t, F x) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using isScaledSupported_zero p s m
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isScaledSupported_add (hF a (Finset.mem_insert_self a t))
      (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))

private lemma isScaledSupported_C_mul_T {R : Type*} [CommRing R] {p s m : ℕ}
    (a : R) {k : ℤ} (hk : |k| < (p : ℤ) ^ m) :
    IsScaledSupported p s m (LaurentPolynomial.C a * LaurentPolynomial.T (k * (p : ℤ) ^ s)) :=
  fun _ he ↦ ⟨k, Finset.mem_singleton.mp (LaurentPolynomial.support_C_mul_T a _ he), hk⟩

private lemma isScaledSupported_mul_step {R : Type*} [CommRing R] {p s m : ℕ} (hp : 0 < p)
    {f g : LaurentPolynomial R} (hf : IsScaledSupported p s 1 f)
    (hg : IsScaledSupported p (s + 1) m g) :
    IsScaledSupported p s (m + 1) (f * g) ∧ (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  have hps_ne : (p : ℤ) ^ s ≠ 0 := pow_ne_zero s hp_pos.ne'
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset f g he) with
      ⟨a, ha, b, hb, rfl⟩
    obtain ⟨j, rfl, hj⟩ := hf a ha
    obtain ⟨k, rfl, hk⟩ := hg b hb
    refine ⟨j + (p : ℤ) * k, by rw [pow_succ']; ring, ?_⟩
    rw [pow_one] at hj
    have hj_le : |j| ≤ (p : ℤ) - 1 := by omega
    have hk_le : |k| ≤ (p : ℤ) ^ m - 1 := by omega
    have h1 : |j + (p : ℤ) * k| ≤ |j| + (p : ℤ) * |k| := by
      simpa [abs_mul, abs_of_pos hp_pos] using abs_add_le j ((p : ℤ) * k)
    have h2 : (p : ℤ) * |k| ≤ (p : ℤ) * ((p : ℤ) ^ m - 1) :=
      mul_le_mul_of_nonneg_left hk_le hp_pos.le
    rw [pow_succ']; linarith
  · have huniq : UniqueAdd f.coeff.support g.coeff.support 0 0 := by
      intro a b ha hb hab
      rw [add_zero] at hab
      obtain ⟨j, rfl, hj⟩ := hf a ha
      obtain ⟨k, rfl, _⟩ := hg b hb
      have hlin : (j + (p : ℤ) * k) * (p : ℤ) ^ s = 0 := by rw [pow_succ'] at hab; linarith
      have hjk : j + (p : ℤ) * k = 0 := (mul_eq_zero.mp hlin).resolve_right hps_ne
      have hj0 : j = 0 := by
        have hjeq : j = (p : ℤ) * (-k) := by linarith
        rw [pow_one, hjeq, abs_mul, abs_of_pos hp_pos] at hj
        have hk0 : |-k| = 0 := by nlinarith [abs_nonneg (-k)]
        rw [abs_eq_zero] at hk0; rw [hjeq, hk0, mul_zero]
      have ha0 : j * (p : ℤ) ^ s = 0 := by simp [hj0]
      exact ⟨ha0, by linarith⟩
    simpa only [add_zero] using AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd huniq

private lemma coeff_finset_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial R) (e : ℤ) :
    (∑ x ∈ s, f x).coeff e = ∑ x ∈ s, (f x).coeff e := by simp

private lemma shiftedStepLaurent_one_zero_eq {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime]
    (a_p ε : R) (b_i i : ℕ) :
    shiftedStepLaurent a_p ε p b_i i 1 0 = ∑ k ∈ Finset.range p,
      LaurentPolynomial.C (-ε) * LaurentPolynomial.T (((k : ℤ) - (b_i : ℤ)) * (p : ℤ) ^ i) := by
  rw [shiftedStepLaurent_def, Matrix.smul_apply, Matrix.map_apply,
    cyclotomicStepMatrix_apply_one_zero, smul_eq_mul, map_neg, map_mul, Polynomial.toLaurent_C,
    Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out, map_sum, ← neg_mul, ← map_neg,
    ← mul_assoc, mul_comm (LaurentPolynomial.T _) (LaurentPolynomial.C (-ε)), mul_assoc,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; rw [← pow_mul, Polynomial.toLaurent_X_pow, ← LaurentPolynomial.T_add]
  congr 1; push_cast; ring

/-- Every entry of `shiftedStepLaurent a_p ε p b_i i` (for $b_i < p$) is supported in
$\{j p^i : |j| < p\}$. -/
theorem support_shiftedStepLaurent_subset {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime]
    (a_p ε : R) {b_i : ℕ} (hb : b_i < p) (i : ℕ) (r c : Fin 2) :
    ∀ e ∈ (shiftedStepLaurent a_p ε p b_i i r c).coeff.support,
      ∃ j : ℤ, e = j * (p : ℤ) ^ i ∧ |j| < (p : ℤ) := by
  have hb_abs : |-(b_i : ℤ)| < (p : ℤ) := by
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg b_i)]; exact_mod_cast hb
  rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases c with rfl | rfl
  · suffices IsScaledSupported p i 1 (shiftedStepLaurent a_p ε p b_i i 0 0) from
      fun e he ↦ by simpa only [pow_one] using this e he
    have h00 : shiftedStepLaurent a_p ε p b_i i 0 0 =
        LaurentPolynomial.C a_p * LaurentPolynomial.T ((-(b_i : ℤ)) * (p : ℤ) ^ i) := by
      rw [shiftedStepLaurent_def, Matrix.smul_apply, Matrix.map_apply,
        cyclotomicStepMatrix_apply_zero_zero, smul_eq_mul, Polynomial.toLaurent_C, mul_comm]
      congr 2; push_cast; ring
    rw [h00]; exact isScaledSupported_C_mul_T a_p (by simpa using hb_abs)
  · suffices IsScaledSupported p i 1 (shiftedStepLaurent a_p ε p b_i i 0 1) from
      fun e he ↦ by simpa only [pow_one] using this e he
    have h01 : shiftedStepLaurent a_p ε p b_i i 0 1 =
        LaurentPolynomial.C (1 : R) * LaurentPolynomial.T ((-(b_i : ℤ)) * (p : ℤ) ^ i) := by
      rw [shiftedStepLaurent_def, Matrix.smul_apply, Matrix.map_apply,
        cyclotomicStepMatrix_apply_zero_one, smul_eq_mul, map_one, mul_one, map_one, one_mul]
      congr 1; push_cast; ring
    rw [h01]; exact isScaledSupported_C_mul_T (1 : R) (by simpa using hb_abs)
  · suffices IsScaledSupported p i 1 (shiftedStepLaurent a_p ε p b_i i 1 0) from
      fun e he ↦ by simpa only [pow_one] using this e he
    rw [shiftedStepLaurent_one_zero_eq]
    refine isScaledSupported_sum _ _ fun k hk ↦ isScaledSupported_C_mul_T (-ε) ?_
    have hk_lt : k < p := Finset.mem_range.mp hk
    simpa only [pow_one, abs_lt] using show -(p : ℤ) < (k : ℤ) - (b_i : ℤ) ∧
      (k : ℤ) - (b_i : ℤ) < (p : ℤ) by omega
  · suffices IsScaledSupported p i 1 (shiftedStepLaurent a_p ε p b_i i 1 1) from
      fun e he ↦ by simpa only [pow_one] using this e he
    rw [show shiftedStepLaurent a_p ε p b_i i 1 1 = 0 by simp [shiftedStepLaurent_def]]
    exact isScaledSupported_zero p i 1

/-- The constant-term matrix of `shiftedStepLaurent a_p ε p b_i i` (for $b_i < p$) equals the
chromatic digit matrix `chromaticMatrix a_p ε b_i`. -/
theorem coeff_zero_shiftedStepLaurent {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime]
    (a_p ε : R) {b_i : ℕ} (hb : b_i < p) (i : ℕ) :
    (shiftedStepLaurent a_p ε p b_i i).map (fun f ↦ f.coeff 0) = chromaticMatrix a_p ε b_i := by
  have hpi_ne : ((p : ℤ) ^ i) ≠ 0 := pow_ne_zero i (Int.natCast_ne_zero.mpr hp.out.ne_zero)
  ext r c
  rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases c with rfl | rfl
  · have h00 : shiftedStepLaurent a_p ε p b_i i 0 0 =
        LaurentPolynomial.C a_p * LaurentPolynomial.T (-((b_i * p ^ i : ℕ) : ℤ)) := by
      rw [shiftedStepLaurent_def, Matrix.smul_apply, Matrix.map_apply,
        cyclotomicStepMatrix_apply_zero_zero, smul_eq_mul, Polynomial.toLaurent_C, mul_comm]
    rw [Matrix.map_apply, h00, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    by_cases hbi : b_i = 0
    · subst hbi; simp
    · have hpos : 0 < b_i * p ^ i := Nat.mul_pos (Nat.pos_of_ne_zero hbi) (pow_pos hp.out.pos i)
      rw [Finsupp.single_eq_of_ne (by omega), chromaticMatrix_of_ne_zero _ _ hbi,
        nonzeroDigitMatrix_apply_zero_zero]
  · have h01 : shiftedStepLaurent a_p ε p b_i i 0 1 =
        LaurentPolynomial.T (-((b_i * p ^ i : ℕ) : ℤ)) := by
      rw [shiftedStepLaurent_def, Matrix.smul_apply, Matrix.map_apply,
        cyclotomicStepMatrix_apply_zero_one, smul_eq_mul, map_one, mul_one]
    rw [Matrix.map_apply, h01, LaurentPolynomial.T_apply]
    by_cases hbi : b_i = 0
    · subst hbi; simp
    · have hpos : 0 < b_i * p ^ i := Nat.mul_pos (Nat.pos_of_ne_zero hbi) (pow_pos hp.out.pos i)
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), chromaticMatrix_of_ne_zero _ _ hbi,
        nonzeroDigitMatrix_apply_zero_one]
  · rw [Matrix.map_apply, shiftedStepLaurent_one_zero_eq, coeff_finset_sum]
    have hcoeff : ∀ k ∈ Finset.range p, (LaurentPolynomial.C (-ε) *
          LaurentPolynomial.T (((k : ℤ) - (b_i : ℤ)) * (p : ℤ) ^ i)).coeff 0 =
        if k = b_i then -ε else 0 := fun k _ ↦ by
      have hiff : ((k : ℤ) - (b_i : ℤ)) * (p : ℤ) ^ i = 0 ↔ k = b_i := by
        rw [mul_eq_zero, or_iff_left hpi_ne, sub_eq_zero, Int.natCast_inj]
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_congr hiff rfl rfl]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite_eq' _ b_i,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hb) h]
    by_cases hbi : b_i = 0 <;> simp [hbi]
  · rw [Matrix.map_apply, show shiftedStepLaurent a_p ε p b_i i 1 1 = 0 by
      simp [shiftedStepLaurent_def]]
    by_cases hbi : b_i = 0 <;> simp [hbi]

private lemma prod_shiftedLaurent_aux {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
    (M : ℕ → Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)) (m s : ℕ)
    (hM : ∀ i < m, ∀ r c : Fin 2, IsScaledSupported p (s + i) 1 (M (s + i) r c)) :
    (∀ r c : Fin 2, IsScaledSupported p s m
        (((List.range m).map fun i ↦ M (s + i)).prod r c)) ∧
      (((List.range m).map fun i ↦ M (s + i)).prod).map (fun f ↦ f.coeff 0) =
        ((List.range m).map fun i ↦ (M (s + i)).map (fun f ↦ f.coeff 0)).prod := by
  induction m generalizing s with
  | zero =>
    constructor
    · intro r c e he
      simp only [List.range_zero, List.map_nil, List.prod_nil] at he
      rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases c with rfl | rfl
      · rw [show ((1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)) 0 0) =
          LaurentPolynomial.C (1 : R) * LaurentPolynomial.T (0 * (p : ℤ) ^ s) by simp] at he
        exact isScaledSupported_C_mul_T (1 : R) (by simp) e he
      · simp at he
      · simp at he
      · rw [show ((1 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)) 1 1) =
          LaurentPolynomial.C (1 : R) * LaurentPolynomial.T (0 * (p : ℤ) ^ s) by simp] at he
        exact isScaledSupported_C_mul_T (1 : R) (by simp) e he
    · ext r c; rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases c with rfl | rfl <;> simp
  | succ m ih =>
    have hhead : ∀ r c : Fin 2, IsScaledSupported p s 1 (M s r c) := by
      simpa using hM 0 (Nat.zero_lt_succ m)
    obtain ⟨htail_supp, htail_coeff⟩ := ih (s + 1) fun i hi r c ↦ by
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using hM (i + 1) (Nat.succ_lt_succ hi) r c
    have hsplit : ((List.range (m + 1)).map fun i ↦ M (s + i)).prod =
        M s * ((List.range m).map fun i ↦ M (s + 1 + i)).prod := by
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 2; refine List.map_congr_left fun i _ ↦ ?_
      dsimp only [Function.comp_apply]; congr 1; omega
    have hsplit_c : ((List.range (m + 1)).map fun i ↦ (M (s + i)).map (·.coeff 0)).prod =
        (M s).map (·.coeff 0) *
          ((List.range m).map fun i ↦ (M (s + 1 + i)).map (·.coeff 0)).prod := by
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
      simp only [Nat.add_zero]
      congr 2; refine List.map_congr_left fun i _ ↦ ?_
      dsimp only [Function.comp_apply]; congr 2; omega
    rw [hsplit, hsplit_c, ← htail_coeff]
    refine ⟨fun r c ↦ ?_, ?_⟩
    · rw [Matrix.mul_apply]
      exact isScaledSupported_sum _ _ fun t _ ↦
        (isScaledSupported_mul_step hp (hhead r t) (htail_supp t c)).1
    · ext r c
      rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, coeff_finset_sum]
      exact Finset.sum_congr rfl fun t _ ↦
        (isScaledSupported_mul_step hp (hhead r t) (htail_supp t c)).2

/-- Support bound for a product of $n$ Laurent polynomial matrices whose $i$-th factor is supported
in $\{j p^i : |j| < p\}$: every entry of the product has support in $[-(p^n - 1), p^n - 1]$. -/
theorem support_prod_shiftedLaurent_subset {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
    (M : ℕ → Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)) (n : ℕ)
    (hM : ∀ i < n, ∀ r c : Fin 2, ∀ e ∈ (M i r c).coeff.support,
      ∃ j : ℤ, e = j * (p : ℤ) ^ i ∧ |j| < (p : ℤ)) (r c : Fin 2) :
    ∀ e ∈ (((List.range n).map M).prod r c).coeff.support,
      -((p ^ n - 1 : ℕ) : ℤ) ≤ e ∧ e ≤ ((p ^ n - 1 : ℕ) : ℤ) := by
  have hM' : ∀ i < n, ∀ r c : Fin 2, IsScaledSupported p (0 + i) 1 (M (0 + i) r c) :=
    fun i hi r c e he ↦ by
      rw [zero_add] at he; simpa only [zero_add, pow_one] using hM i hi r c e he
  have hsupp := (prod_shiftedLaurent_aux hp M n 0 hM').1 r c
  intro e he
  obtain ⟨k, rfl, hk⟩ := hsupp e (by simpa only [zero_add] using he)
  simp only [pow_zero, mul_one] at hk ⊢
  rw [Nat.cast_sub (one_le_pow₀ hp), Nat.cast_pow, Nat.cast_one]
  rw [abs_lt] at hk; omega

/-- Constant-term multiplicativity for a product of $n$ Laurent polynomial matrices whose $i$-th
factor is supported in $\{j p^i : |j| < p\}$: the constant term of the product equals the product
of the constant terms. -/
theorem coeff_zero_prod_shiftedLaurent {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
    (M : ℕ → Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)) (n : ℕ)
    (hM : ∀ i < n, ∀ r c : Fin 2, ∀ e ∈ (M i r c).coeff.support,
      ∃ j : ℤ, e = j * (p : ℤ) ^ i ∧ |j| < (p : ℤ)) :
    (((List.range n).map M).prod).map (fun f ↦ f.coeff 0) =
      ((List.range n).map fun i ↦ (M i).map (fun f ↦ f.coeff 0)).prod := by
  have hM' : ∀ i < n, ∀ r c : Fin 2, IsScaledSupported p (0 + i) 1 (M (0 + i) r c) :=
    fun i hi r c e he ↦ by
      rw [zero_add] at he; simpa only [zero_add, pow_one] using hM i hi r c e he
  simpa only [zero_add] using (prod_shiftedLaurent_aux hp M n 0 hM').2

private lemma list_prod_smul_matrix {R : Type*} [CommRing R] {α : Type*}
    (L : List α) (c : α → R) (A : α → Matrix (Fin 2) (Fin 2) R) :
    (L.map c).prod • (L.map A).prod = (L.map fun x ↦ c x • A x).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ← ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (c x)]

private lemma list_prod_T_eq {R : Type*} [CommRing R] (n : ℕ) (e : ℕ → ℤ) :
    ((List.range n).map fun i ↦ (LaurentPolynomial.T (e i) : LaurentPolynomial R)).prod =
      LaurentPolynomial.T (∑ i ∈ Finset.range n, e i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, Finset.sum_range_succ, LaurentPolynomial.T_add]

private lemma shifted_logMatrixApprox_eq {K : Type*} [Field K] {p : ℕ}
    (a_p ε α β : K) {b n : ℕ} (hb : b < p ^ n) :
    (LaurentPolynomial.T (-(b : ℤ)) : LaurentPolynomial K) •
        (logMatrixApprox a_p ε α β p n).map Polynomial.toLaurent =
      ((List.range n).map fun i ↦ shiftedStepLaurent a_p ε p (natDigit p b i) i).prod *
        (rootMatrix a_p ε α β p n).map LaurentPolynomial.C := by
  have hT : (LaurentPolynomial.T (-(b : ℤ)) : LaurentPolynomial K) = ((List.range n).map fun i ↦
      (LaurentPolynomial.T (-((natDigit p b i * p ^ i : ℕ) : ℤ)) :
        LaurentPolynomial K)).prod := by
    rw [list_prod_T_eq]; congr 1
    conv_lhs => rw [nat_eq_sum_digits hb]
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
  have hmap_log : (logMatrixApprox a_p ε α β p n).map Polynomial.toLaurent =
      ((List.range n).map fun i ↦
          (cyclotomicStepMatrix a_p ε p (i + 1)).map Polynomial.toLaurent).prod *
        (rootMatrix a_p ε α β p n).map LaurentPolynomial.C := by
    change Polynomial.toLaurent.mapMatrix (logMatrixApprox a_p ε α β p n) = _
    rw [logMatrixApprox_def, map_mul, map_list_prod, List.map_map]
    exact congr_arg₂ (· * ·) rfl (by ext r c; simp [RingHom.mapMatrix_apply])
  rw [hmap_log, ← Matrix.smul_mul, hT, list_prod_smul_matrix]; rfl

/-- Every entry of $x^{-b} \mathcal{Log}_{a_p}^{(n)}(x)$ (for $b < p^n$) has Laurent support in
$[-(p^n - 1), p^n - 1]$. -/
theorem support_shifted_logMatrixApprox_subset {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    (a_p ε α β : K) {b n : ℕ} (hb : b < p ^ n) (r c : Fin 2) :
    ∀ e ∈ (((LaurentPolynomial.T (-(b : ℤ)) : LaurentPolynomial K) •
        (logMatrixApprox a_p ε α β p n).map Polynomial.toLaurent) r c).coeff.support,
      -((p ^ n - 1 : ℕ) : ℤ) ≤ e ∧ e ≤ ((p ^ n - 1 : ℕ) : ℤ) := by
  rw [shifted_logMatrixApprox_eq a_p ε α β hb]
  set P := ((List.range n).map fun i ↦ shiftedStepLaurent a_p ε p (natDigit p b i) i).prod
  have hP : ∀ r' c' : Fin 2, ∀ e ∈ (P r' c').coeff.support,
      -((p ^ n - 1 : ℕ) : ℤ) ≤ e ∧ e ≤ ((p ^ n - 1 : ℕ) : ℤ) := fun r' c' ↦
    support_prod_shiftedLaurent_subset hp.out.pos
      (fun i ↦ shiftedStepLaurent a_p ε p (natDigit p b i) i) n
      (fun i _ r'' c'' ↦
        support_shiftedStepLaurent_subset a_p ε (natDigit_lt hp.out.pos b i) i r'' c'') r' c'
  intro e he
  rw [Matrix.mul_apply, Fin.sum_univ_two] at he
  have hC_sub : ∀ (f : LaurentPolynomial K) (a : K),
      (f * LaurentPolynomial.C a).coeff.support ⊆ f.coeff.support := fun f a x hx ↦ by
    rw [Finsupp.mem_support_iff] at hx ⊢
    exact fun h0 ↦ hx (by rw [mul_comm, ← LaurentPolynomial.smul_eq_C_mul]; simp [h0])
  rcases Finset.mem_union.mp (Finsupp.support_add he) with h0 | h1
  · exact hP r 0 e (hC_sub _ _ h0)
  · exact hP r 1 e (hC_sub _ _ h1)

/-- Constant-term extraction for $x^{-b} \mathcal{Log}_{a_p}^{(n)}(x)$: for $b < p^n$, the matrix
of constant terms equals the chromatic digit product times $R_n$. -/
theorem coeff_zero_shifted_logMatrixApprox {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    (a_p ε α β : K) {b n : ℕ} (hb : b < p ^ n) :
    ((LaurentPolynomial.T (-(b : ℤ)) : LaurentPolynomial K) •
        (logMatrixApprox a_p ε α β p n).map Polynomial.toLaurent).map (fun f ↦ f.coeff 0) =
      ((natDigitsList p b n).map (chromaticMatrix a_p ε)).prod *
        rootMatrix a_p ε α β p n := by
  rw [shifted_logMatrixApprox_eq a_p ε α β hb]
  set P := ((List.range n).map fun i ↦ shiftedStepLaurent a_p ε p (natDigit p b i) i).prod
  have hconst : (P * (rootMatrix a_p ε α β p n).map LaurentPolynomial.C).map (·.coeff 0) =
      P.map (·.coeff 0) * rootMatrix a_p ε α β p n := by
    ext r c
    rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, coeff_finset_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.map_apply, Matrix.map_apply, mul_comm (P r t), ← LaurentPolynomial.smul_eq_C_mul]
    simp [mul_comm]
  rw [hconst]; congr 1
  rw [coeff_zero_prod_shiftedLaurent hp.out.pos
      (fun i ↦ shiftedStepLaurent a_p ε p (natDigit p b i) i) n
      (fun i _ r c ↦ support_shiftedStepLaurent_subset a_p ε (natDigit_lt hp.out.pos b i) i r c),
    natDigitsList_def, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦
    coeff_zero_shiftedStepLaurent a_p ε (natDigit_lt hp.out.pos b i) i)

/-- Algebraic core of Proposition `\label{Proposition}` over any field $K$ with a primitive
$p^n$-th root of unity: for $b < p^n$,
$$\sum_{\zeta \in \mu_{p^n}} \zeta^{-b} \mathcal{Log}_{a_p}^{(n)}(\zeta) =
  p^n Y_0 Y_1 \cdots Y_{n-1} R_n.$$ -/
theorem sum_rootsOfUnity_logMatrixApprox {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    (a_p ε α β : K) {b n : ℕ} (hb : b < p ^ n)
    (hζ₀ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n)) :
    ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
        ζ ^ (-(b : ℤ)) • (logMatrixApprox a_p ε α β p n).map (Polynomial.eval ζ) =
      (p : K) ^ n •
        (((natDigitsList p b n).map (chromaticMatrix a_p ε)).prod *
          rootMatrix a_p ε α β p n) := by
  set Q := (LaurentPolynomial.T (-(b : ℤ)) : LaurentPolynomial K) •
    (logMatrixApprox a_p ε α β p n).map Polynomial.toLaurent
  ext r c
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ← coeff_zero_shifted_logMatrixApprox a_p ε α β hb, Matrix.map_apply, mul_comm]
  have hentry : ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
      (ζ ^ (-(b : ℤ)) • (logMatrixApprox a_p ε α β p n).map (Polynomial.eval ζ)) r c =
      ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K), evalLaurent (Q r c) ζ :=
    Finset.sum_congr rfl fun ζ hζ ↦ by
      have hζ_ne : ζ ≠ 0 := Polynomial.ne_zero_of_mem_nthRootsFinset one_ne_zero hζ
      simp [Q, evalLaurent_mul _ _ hζ_ne]; ring
  rw [hentry]
  exact sum_evalLaurent_nthRootsFinset hp.out.pos hζ₀ (Q r c)
    (support_shifted_logMatrixApprox_subset a_p ε α β hb r c)

/-- Version of `sum_rootsOfUnity_logMatrixApprox` indexed directly by a $p$-adic integer
$b \in \mathbb{Z}_p$ and its digit list `padicDigitsList b n`. -/
theorem sum_rootsOfUnity_logMatrixApprox_padicInt {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]
    (a_p ε α β : K) (b : ℤ_[p]) (n : ℕ)
    (hζ₀ : ∃ ζ₀ : K, IsPrimitiveRoot ζ₀ (p ^ n)) :
    ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : K),
        ζ ^ (-((PadicInt.toZModPow n b).val : ℤ)) •
          (logMatrixApprox a_p ε α β p n).map (Polynomial.eval ζ) =
      (p : K) ^ n •
        (((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod *
          rootMatrix a_p ε α β p n) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rw [padicDigitsList_eq_natDigitsList_toZModPow]
  exact sum_rootsOfUnity_logMatrixApprox a_p ε α β (ZMod.val_lt (PadicInt.toZModPow n b)) hζ₀

/-- Specialization of `sum_rootsOfUnity_logMatrixApprox_padicInt` to $\mathbb{C}_p$. -/
theorem sum_rootsOfUnity_logMatrixApprox_padicComplex {p : ℕ} [hp : Fact p.Prime]
    (a_p ε α β : ℂ_[p]) (b : ℤ_[p]) (n : ℕ) :
    ∑ ζ ∈ Polynomial.nthRootsFinset (p ^ n) (1 : ℂ_[p]),
        ζ ^ (-((PadicInt.toZModPow n b).val : ℤ)) •
          (logMatrixApprox a_p ε α β p n).map (Polynomial.eval ζ) =
      (p : ℂ_[p]) ^ n •
        (((padicDigitsList b n).map (chromaticMatrix a_p ε)).prod *
          rootMatrix a_p ε α β p n) := by
  have : NeZero ((p ^ n : ℕ) : ℂ_[p]) := ⟨by exact_mod_cast pow_ne_zero n hp.out.ne_zero⟩
  have : HasEnoughRootsOfUnity ℂ_[p] (p ^ n) := IsSepClosed.hasEnoughRootsOfUnity ℂ_[p] (p ^ n)
  exact sum_rootsOfUnity_logMatrixApprox_padicInt a_p ε α β b n
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] (p ^ n))

end ConstantTermExtraction

end Papers.arxiv_2211_08334

end
