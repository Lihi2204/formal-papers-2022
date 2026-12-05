module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxiong Zhang, "Irreducibility of
   Chebyshev-Lissajous polynomials", arXiv:2204.00083 (v1), https://arxiv.org/abs/2204.00083.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2204_00083.Defs

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Initial.Weight
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Coprime Irreducibility of Chebyshev-Lissajous Polynomials

This module proves Tverberg's bivariate irreducibility theorem and the real and complex
irreducibility of Chebyshev-Lissajous polynomials when the frequencies `m` and `n` are coprime
positive integers and `Real.sin δ ≠ 0`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_00083.irreducible_aeval_add_aeval_of_coprime` and
  `Papers.arxiv_2204_00083.irreducible_aeval_sub_aeval_of_coprime`: Tverberg's theorem that
  $f(x) + g(y)$ and $f(x) - g(y)$ are irreducible in `MvPolynomial (Fin 2) K` over any field `K`
  when `f` and `g` have positive coprime degrees.
* `Papers.arxiv_2204_00083.irreducible_aeval_add_aeval_complex`: specialization of Tverberg's
  theorem to `MvPolynomial (Fin 2) ℂ`.
* `Papers.arxiv_2204_00083.irreducible_chebyshevLissajous_of_coprime`: irreducibility of
  `chebyshevLissajous n m δ` over `ℝ` when `0 < m`, `0 < n`, `m.Coprime n`, and `Real.sin δ ≠ 0`.
* `Papers.arxiv_2204_00083.irreducible_chebyshevLissajousComplex_of_coprime`: irreducibility of
  `chebyshevLissajousComplex n m δ` over `ℂ` under the same hypotheses.
* `Papers.arxiv_2204_00083.eval_chebyshevLissajous_cos_pi_div_two` and
  `Papers.arxiv_2204_00083.eval_chebyshevLissajous_pi_div_two_point_pos`: repaired root-cosine
  evaluation `(-Real.sin δ ^ 2)` and concrete counterexample at `(π / 2, π / 2)` for `(m, n) =
  (1, 1)`, `δ = π / 2`.
* `Papers.arxiv_2204_00083.irreducible_T_sq_add_T_sq_sub_one_complex` and
  `Papers.arxiv_2204_00083.irreducible_T_sq_add_T_sq_sub_one_real`: irreducibility of
  $T_n(x)^2 + T_m(y)^2 - 1$ over `ℂ` and `ℝ` for coprime positive integers `m` and `n`.

## Source correspondence

* Section 5 (lines 242–313), including Tverberg's theorem (lines 251–252), of Hanxiong Zhang,
  *Irreducibility of Chebyshev-Lissajous polynomials*, `arXiv:2204.00083v1`.

## Formalization Notes

* In `arXiv:2204.00083v1`, Section 5, line 306 (final sentence of the proof of complex
  irreducibility), the evaluation point is written as $x = \pi / (2n)$ and $y = \pi / (2m)$ to
  make $T_n(x) = 0$ and $T_m(y) = 0$, so that the left-hand side evaluates to $-\sin^2\delta < 0$.
  Because $T_k(\cos\theta) = \cos(k\theta)$, the zeros of $T_n$ and $T_m$ are
  $x = \cos(\pi / (2n))$ and $y = \cos(\pi / (2m))$ rather than $\pi / (2n)$ and $\pi / (2m)$; for
  instance, when $m = n = 1$ and $\delta = \pi / 2$, evaluating $x^2 + y^2 - 1$ at
  $(\pi / 2, \pi / 2)$ gives $\pi^2 / 2 - 1 > 0$ (`eval_chebyshevLissajous_pi_div_two_point_pos`).
  The complex irreducibility theorem itself holds as stated by evaluating at
  $(\cos(\pi / (2n)), \cos(\pi / (2m)))$ (`eval_chebyshevLissajous_cos_pi_div_two`).
-/

public section

namespace Papers.arxiv_2204_00083

/-! ### Weighted monomial substitution and coprime homogeneous lower bounds -/

/-- Weighted monomial substitution $(x, y) \mapsto (x^m, y^n)$ on bivariate polynomials. -/
private noncomputable def powSubst (R : Type*) [CommSemiring R] (m n : ℕ) :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval ![MvPolynomial.X 0 ^ m, MvPolynomial.X 1 ^ n]

/-- Exponent rescaling $(a, b) \mapsto (a m, b n)$ corresponding to `powSubst`. -/
private noncomputable def expScale (m n : ℕ) (s : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (s 0 * m) + Finsupp.single 1 (s 1 * n)

private theorem expScale_apply_zero (m n : ℕ) (s : Fin 2 →₀ ℕ) :
    expScale m n s 0 = s 0 * m := by
  simp [expScale]

private theorem expScale_apply_one (m n : ℕ) (s : Fin 2 →₀ ℕ) :
    expScale m n s 1 = s 1 * n := by
  simp [expScale]

private theorem expScale_injective {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Function.Injective (expScale m n) := by
  intro s t h
  have h0 : s 0 * m = t 0 * m := by
    simpa [expScale] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have h1 : s 1 * n = t 1 * n := by
    simpa [expScale] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  ext i
  fin_cases i
  · exact Nat.eq_of_mul_eq_mul_right hm h0
  · exact Nat.eq_of_mul_eq_mul_right hn h1

private theorem powSubst_monomial {R : Type*} [CommSemiring R] (m n : ℕ)
    (s : Fin 2 →₀ ℕ) (r : R) :
    powSubst R m n (MvPolynomial.monomial s r) = MvPolynomial.monomial (expScale m n s) r := by
  rw [powSubst, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod :
      (s.prod fun i k ↦ (![MvPolynomial.X 0 ^ m, MvPolynomial.X 1 ^ n] i :
        MvPolynomial (Fin 2) R) ^ k) =
        MvPolynomial.monomial (expScale m n s) 1 := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← pow_mul]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, mul_comm m, mul_comm n, expScale]
  rw [hprod, MvPolynomial.C_mul_monomial, mul_one]

private theorem coeff_powSubst_expScale {R : Type*} [CommSemiring R] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (P : MvPolynomial (Fin 2) R) (s : Fin 2 →₀ ℕ) :
    (powSubst R m n P).coeff (expScale m n s) = P.coeff s := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [powSubst_monomial, MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ P.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      exact ite_eq_right (fun h ↦ hts (expScale_injective hm hn h))
    · intro hnot
      exact absurd hs hnot
  · rw [MvPolynomial.notMem_support_iff.mp hs]
    refine Finset.sum_eq_zero fun t ht ↦ ite_eq_right fun h ↦ ?_
    exact hs (expScale_injective hm hn h ▸ ht)

private theorem dvd_of_mem_support_powSubst {R : Type*} [CommSemiring R] (m n : ℕ)
    {P : MvPolynomial (Fin 2) R} {e : Fin 2 →₀ ℕ} (he : e ∈ (powSubst R m n P).support) :
    m ∣ e 0 ∧ n ∣ e 1 := by
  classical
  rw [MvPolynomial.mem_support_iff] at he
  have hsum : powSubst R m n P =
      ∑ s ∈ P.support, MvPolynomial.monomial (expScale m n s) (P.coeff s) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ powSubst_monomial m n s (P.coeff s)
  rw [hsum, MvPolynomial.coeff_sum] at he
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [MvPolynomial.coeff_monomial] at hs
  split_ifs at hs with hse
  · subst hse
    exact ⟨⟨s 0, by simp [expScale, mul_comm]⟩, ⟨s 1, by simp [expScale, mul_comm]⟩⟩
  · exact absurd rfl hs

private theorem powSubst_injective {R : Type*} [CommSemiring R] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    Function.Injective (powSubst R m n) := by
  intro P Q hPQ
  ext s
  rw [← coeff_powSubst_expScale hm hn P s, ← coeff_powSubst_expScale hm hn Q s, hPQ]

private theorem totalDegree_powSubst_pos {R : Type*} [CommSemiring R] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {P : MvPolynomial (Fin 2) R} (hd : 0 < P.totalDegree) :
    0 < (powSubst R m n P).totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.lt_sup_iff] at hd
  obtain ⟨s, hs, hspos⟩ := hd
  have hmem : expScale m n s ∈ (powSubst R m n P).support := by
    rw [MvPolynomial.mem_support_iff, coeff_powSubst_expScale hm hn]
    exact MvPolynomial.mem_support_iff.mp hs
  have hle := MvPolynomial.le_totalDegree hmem
  have hs01 : s 0 ≠ 0 ∨ s 1 ≠ 0 := by
    by_contra! h0
    have hsum : (s.sum fun _ e ↦ e) = 0 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, h0.1, h0.2]
    omega
  have hexp_pos : 0 < (expScale m n s).sum fun _ e ↦ e := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two,
      expScale_apply_zero, expScale_apply_one]
    rcases hs01 with hs0 | hs1
    · exact Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero hs0) hm) _
    · exact Nat.add_pos_right _ (Nat.mul_pos (Nat.pos_of_ne_zero hs1) hn)
  exact lt_of_lt_of_le hexp_pos hle

private theorem homogeneousComponent_totalDegree_mul {σ R : Type*} [CommRing R] [IsDomain R]
    (A B : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent (A * B).totalDegree (A * B) =
      MvPolynomial.homogeneousComponent A.totalDegree A *
        MvPolynomial.homogeneousComponent B.totalDegree B := by
  have htop (p : MvPolynomial σ R) :
      MvPolynomial.homogeneousComponent p.totalDegree p = MvPolynomial.weightInitialForm 1 p := by
    rw [MvPolynomial.weightInitialForm_def, MvPolynomial.weightedTotalDegree_one]
    rfl
  rw [htop, htop, htop, MvPolynomial.weightInitialForm_mul]

private theorem pi_single_zero_fin_two {R : Type*} [Zero R] [One R] :
    (Pi.single (0 : Fin 2) (1 : R) : Fin 2 → R) = ![1, 0] := by
  ext i
  fin_cases i <;> simp

private theorem pi_single_one_fin_two {R : Type*} [Zero R] [One R] :
    (Pi.single (1 : Fin 2) (1 : R) : Fin 2 → R) = ![0, 1] := by
  ext i
  fin_cases i <;> simp

private theorem mul_dvd_totalDegree_powSubst_of_eval_ne_zero {R : Type*} [CommRing R]
    {m n : ℕ} (hcop : m.Coprime n) {P : MvPolynomial (Fin 2) R}
    (h10 : MvPolynomial.eval ![1, 0]
      (MvPolynomial.homogeneousComponent (powSubst R m n P).totalDegree (powSubst R m n P)) ≠ 0)
    (h01 : MvPolynomial.eval ![0, 1]
      (MvPolynomial.homogeneousComponent (powSubst R m n P).totalDegree (powSubst R m n P)) ≠ 0) :
    m * n ∣ (powSubst R m n P).totalDegree := by
  set d := (powSubst R m n P).totalDegree
  set P₁ := MvPolynomial.homogeneousComponent d (powSubst R m n P)
  have hhom : P₁.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d _
  have hc0 : P₁.coeff (Finsupp.single 0 d) ≠ 0 := by
    rw [hhom.coeff_single_eq_eval, pi_single_zero_fin_two]
    exact h10
  have hc1 : P₁.coeff (Finsupp.single 1 d) ≠ 0 := by
    rw [hhom.coeff_single_eq_eval, pi_single_one_fin_two]
    exact h01
  have hsub : P₁.support ⊆ (powSubst R m n P).support := by
    rw [MvPolynomial.support_homogeneousComponent]
    exact Finset.filter_subset _ _
  have hm_dvd : m ∣ d := by
    have h := (dvd_of_mem_support_powSubst m n (hsub (MvPolynomial.mem_support_iff.mpr hc0))).1
    simpa using h
  have hn_dvd : n ∣ d := by
    have h := (dvd_of_mem_support_powSubst m n (hsub (MvPolynomial.mem_support_iff.mpr hc1))).2
    simpa using h
  exact hcop.mul_dvd_of_dvd_of_dvd hm_dvd hn_dvd

private theorem mul_le_totalDegree_powSubst {R : Type*} [CommRing R]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) {P : MvPolynomial (Fin 2) R}
    (hd : 0 < P.totalDegree)
    (h10 : MvPolynomial.eval ![1, 0]
      (MvPolynomial.homogeneousComponent (powSubst R m n P).totalDegree (powSubst R m n P)) ≠ 0)
    (h01 : MvPolynomial.eval ![0, 1]
      (MvPolynomial.homogeneousComponent (powSubst R m n P).totalDegree (powSubst R m n P)) ≠ 0) :
    m * n ≤ (powSubst R m n P).totalDegree :=
  Nat.le_of_dvd (totalDegree_powSubst_pos hm hn hd)
    (mul_dvd_totalDegree_powSubst_of_eval_ne_zero hcop h10 h01)

private theorem homogeneousComponent_powSubst_eq_two_terms {R : Type*} [CommRing R]
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) (P : MvPolynomial (Fin 2) R) :
    ∃ p p' : R,
      MvPolynomial.homogeneousComponent (m * n) (powSubst R m n P) =
        MvPolynomial.C p * MvPolynomial.X 0 ^ (m * n) +
          MvPolynomial.C p' * MvPolynomial.X 1 ^ (m * n) := by
  classical
  set P₁ := MvPolynomial.homogeneousComponent (m * n) (powSubst R m n P)
  refine ⟨P₁.coeff (Finsupp.single 0 (m * n)), P₁.coeff (Finsupp.single 1 (m * n)), ?_⟩
  have hsupp : P₁.support ⊆ {Finsupp.single 0 (m * n), Finsupp.single 1 (m * n)} := by
    intro e he
    have he' := he
    rw [MvPolynomial.support_homogeneousComponent, Finset.mem_filter] at he'
    obtain ⟨he_sub, he_deg⟩ := he'
    obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := dvd_of_mem_support_powSubst m n he_sub
    have hdeg_sum : e 0 + e 1 = m * n := by
      have h1 : Finsupp.degree e = e 0 + e 1 := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      omega
    have hkl : m * k + n * l = m * n := by omega
    have hle_ln : l ≤ m := by nlinarith
    have hn_dvd_mk : n ∣ m * k := ⟨m - l, by
      zify [hle_ln]
      linarith⟩
    have hn_dvd_k : n ∣ k := hcop.symm.dvd_of_dvd_mul_left hn_dvd_mk
    rcases eq_or_ne k 0 with rfl | hk0
    · have hl_eq : l = m := by nlinarith
      subst hl_eq
      rw [Finset.mem_insert, Finset.mem_singleton]
      right
      ext i
      fin_cases i
      · simpa using hk
      · simpa [mul_comm] using hl
    · have hnk : n ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hn_dvd_k
      have hk_eq : k = n := by nlinarith
      have hl_eq : l = 0 := by nlinarith
      subst hk_eq hl_eq
      rw [Finset.mem_insert, Finset.mem_singleton]
      left
      ext i
      fin_cases i
      · simpa using hk
      · simpa using hl
  have hdisj : Finsupp.single (0 : Fin 2) (m * n) ≠ Finsupp.single (1 : Fin 2) (m * n) := by
    intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp only [Finsupp.single_eq_same, Fin.isValue, ne_eq, zero_ne_one,
      not_false_eq_true, Finsupp.single_eq_of_ne] at h0
    exact (Nat.mul_pos hm hn).ne' h0
  conv_lhs => rw [P₁.as_sum]
  rw [Finset.sum_subset hsupp (fun x _ hx ↦ by simp [MvPolynomial.notMem_support_iff.mp hx])]
  rw [Finset.sum_pair hdisj, ← MvPolynomial.C_mul_X_pow_eq_monomial,
    ← MvPolynomial.C_mul_X_pow_eq_monomial]

/-! ### Univariate polynomial substitution in a single variable -/

private theorem powSubst_aeval_X_zero {R : Type*} [CommSemiring R] (m n : ℕ) (f : Polynomial R) :
    powSubst R m n (f.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) R)) =
      f.aeval (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 2) R) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k a =>
    simp [powSubst, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

private theorem powSubst_aeval_X_one {R : Type*} [CommSemiring R] (m n : ℕ) (g : Polynomial R) :
    powSubst R m n (g.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R)) =
      g.aeval (MvPolynomial.X 1 ^ n : MvPolynomial (Fin 2) R) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k a =>
    simp [powSubst, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

private theorem totalDegree_aeval_X_pow_le {R : Type*} [CommSemiring R] (i : Fin 2) (k : ℕ)
    (f : Polynomial R) :
    (f.aeval (MvPolynomial.X i ^ k : MvPolynomial (Fin 2) R)).totalDegree ≤ f.natDegree * k := by
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj ↦ ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← pow_mul, MvPolynomial.C_mul_X_pow_eq_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsum : ((Finsupp.single i (k * j)).sum fun _ ↦ id) = k * j := by simp
  rw [hsum, mul_comm]
  exact Nat.mul_le_mul_right k (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

private theorem homogeneousComponent_aeval_X_pow {R : Type*} [CommSemiring R] (i : Fin 2)
    {k : ℕ} (hk : 0 < k) {f : Polynomial R} (hf : 0 < f.natDegree) :
    MvPolynomial.homogeneousComponent (f.natDegree * k)
        (f.aeval (MvPolynomial.X i ^ k : MvPolynomial (Fin 2) R)) =
      MvPolynomial.C f.leadingCoeff * MvPolynomial.X i ^ (f.natDegree * k) := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, map_add]
  have hlow : MvPolynomial.homogeneousComponent (f.natDegree * k)
      (∑ x ∈ Finset.range f.natDegree,
        f.coeff x • (MvPolynomial.X i ^ k : MvPolynomial (Fin 2) R) ^ x) = 0 := by
    refine MvPolynomial.homogeneousComponent_eq_zero _ _ ?_
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (Nat.mul_pos hf hk)]
    intro x hx
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← pow_mul,
      MvPolynomial.C_mul_X_pow_eq_monomial]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans_lt ?_
    have hsum : ((Finsupp.single i (k * x)).sum fun _ ↦ id) = k * x := by simp
    rw [hsum, mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hx) hk
  rw [hlow, zero_add, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← pow_mul,
    Polynomial.coeff_natDegree, mul_comm f.natDegree k]
  have hhom : (MvPolynomial.C f.leadingCoeff *
      (MvPolynomial.X i : MvPolynomial (Fin 2) R) ^ (k * f.natDegree)).IsHomogeneous
      (k * f.natDegree) :=
    MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _
  rw [mul_comm k f.natDegree] at hhom ⊢
  exact MvPolynomial.homogeneousComponent_eq_self hhom

private theorem totalDegree_aeval_X_pow_eq {R : Type*} [CommSemiring R] (i : Fin 2)
    {k : ℕ} (hk : 0 < k) {f : Polynomial R} (hf : 0 < f.natDegree) :
    (f.aeval (MvPolynomial.X i ^ k : MvPolynomial (Fin 2) R)).totalDegree = f.natDegree * k := by
  refine le_antisymm (totalDegree_aeval_X_pow_le i k f) ?_
  by_contra! hlt
  have h0 := MvPolynomial.homogeneousComponent_eq_zero _ _ hlt
  rw [homogeneousComponent_aeval_X_pow i hk hf, MvPolynomial.C_mul_X_pow_eq_monomial] at h0
  have hc := congrArg (fun p ↦ p.coeff (Finsupp.single i (f.natDegree * k))) h0
  simp only [MvPolynomial.coeff_monomial, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc
  exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hf) hc

private theorem totalDegree_pos_of_not_isUnit {K : Type*} [Field K] {P : MvPolynomial (Fin 2) K}
    (hP0 : P ≠ 0) (hPu : ¬ IsUnit P) : 0 < P.totalDegree := by
  by_contra! hle
  have h0 : P.totalDegree = 0 := Nat.eq_zero_of_le_zero hle
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
  refine hPu ?_
  rw [h0]
  have hc : P.coeff 0 ≠ 0 := by
    intro hc0
    apply hP0
    rw [h0, hc0, map_zero]
  exact (Ne.isUnit hc).map MvPolynomial.C

/-! ### Tverberg's theorem on separated-variable polynomials -/

/-- Tverberg's theorem over an arbitrary field: if `f` and `g` are univariate polynomials over a
field `K` of positive coprime degrees, then $f(x) + g(y)$ is irreducible in
`MvPolynomial (Fin 2) K`. -/
theorem irreducible_aeval_add_aeval_of_coprime {K : Type*} [Field K] {f g : Polynomial K}
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) (hcop : f.natDegree.Coprime g.natDegree) :
    Irreducible (f.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
      g.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) := by
  set m := f.natDegree
  set n := g.natDegree
  set F : MvPolynomial (Fin 2) K := f.aeval (MvPolynomial.X 0) + g.aeval (MvPolynomial.X 1)
  have hmn_pos : 0 < m * n := Nat.mul_pos hf hg
  have hΦF : powSubst K g.natDegree f.natDegree F =
      f.aeval (MvPolynomial.X 0 ^ n) + g.aeval (MvPolynomial.X 1 ^ m) := by
    simp only [F, map_add, powSubst_aeval_X_zero, powSubst_aeval_X_one, m, n]
  have hcomp : MvPolynomial.homogeneousComponent (m * n) (powSubst K n m F) =
      MvPolynomial.C f.leadingCoeff * MvPolynomial.X 0 ^ (m * n) +
        MvPolynomial.C g.leadingCoeff * MvPolynomial.X 1 ^ (m * n) := by
    rw [hΦF, map_add, homogeneousComponent_aeval_X_pow 0 hg hf,
      mul_comm m n, homogeneousComponent_aeval_X_pow 1 hf hg, mul_comm n m]
  have hdeg_ΦF : (powSubst K n m F).totalDegree = m * n := by
    refine le_antisymm ?_ ?_
    · rw [hΦF]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact totalDegree_aeval_X_pow_le 0 n f
      · simpa [mul_comm] using totalDegree_aeval_X_pow_le 1 m g
    · by_contra! hlt
      have h0 := MvPolynomial.homogeneousComponent_eq_zero _ _ hlt
      rw [hcomp] at h0
      have heval := congrArg (MvPolynomial.eval ![1, 0]) h0
      simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
        zero_pow hmn_pos.ne', mul_one, mul_zero, add_zero, map_zero] at heval
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hf) heval
  have hF_not_unit : ¬ IsUnit F := by
    intro hu
    rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced] at hu
    have hd0 : 0 < (powSubst K n m F).totalDegree := hdeg_ΦF ▸ hmn_pos
    have hF_c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu.2
    rw [hF_c, powSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.totalDegree_C] at hd0
    exact lt_irrefl 0 hd0
  refine ⟨hF_not_unit, fun P Q hPQ ↦ ?_⟩
  by_contra! hnot
  obtain ⟨hPu, hQu⟩ := hnot
  have hF0 : F ≠ 0 := by
    intro h0
    rw [h0, map_zero, MvPolynomial.totalDegree_zero] at hdeg_ΦF
    exact hmn_pos.ne hdeg_ΦF
  have hP0 : P ≠ 0 := by rintro rfl; rw [zero_mul] at hPQ; exact hF0 hPQ
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hPQ; exact hF0 hPQ
  have hdP : 0 < P.totalDegree := totalDegree_pos_of_not_isUnit hP0 hPu
  have hdQ : 0 < Q.totalDegree := totalDegree_pos_of_not_isUnit hQ0 hQu
  have hΦP0 : powSubst K n m P ≠ 0 := by
    intro h0
    exact hP0 (powSubst_injective hg hf (h0.trans (map_zero _).symm))
  have hΦQ0 : powSubst K n m Q ≠ 0 := by
    intro h0
    exact hQ0 (powSubst_injective hg hf (h0.trans (map_zero _).symm))
  have hΦPQ : powSubst K n m F = powSubst K n m P * powSubst K n m Q := by
    rw [hPQ, map_mul]
  have hdeg_sum : m * n = (powSubst K n m P).totalDegree + (powSubst K n m Q).totalDegree := by
    rw [← hdeg_ΦF, hΦPQ, MvPolynomial.totalDegree_mul_of_isDomain hΦP0 hΦQ0]
  have hH_prod : MvPolynomial.homogeneousComponent (m * n) (powSubst K n m F) =
      MvPolynomial.homogeneousComponent (powSubst K n m P).totalDegree (powSubst K n m P) *
        MvPolynomial.homogeneousComponent (powSubst K n m Q).totalDegree (powSubst K n m Q) := by
    rw [← hdeg_ΦF, hΦPQ, homogeneousComponent_totalDegree_mul]
  have heval10 : MvPolynomial.eval ![1, 0]
      (MvPolynomial.homogeneousComponent (m * n) (powSubst K n m F)) ≠ 0 := by
    rw [hcomp]
    simp [hmn_pos.ne', Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hf)]
  have heval01 : MvPolynomial.eval ![0, 1]
      (MvPolynomial.homogeneousComponent (m * n) (powSubst K n m F)) ≠ 0 := by
    rw [hcomp]
    simp [hmn_pos.ne', Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hg)]
  rw [hH_prod, map_mul] at heval10 heval01
  have hleP : n * m ≤ (powSubst K n m P).totalDegree :=
    mul_le_totalDegree_powSubst hg hf hcop.symm hdP (left_ne_zero_of_mul heval10)
      (left_ne_zero_of_mul heval01)
  have hleQ : n * m ≤ (powSubst K n m Q).totalDegree :=
    mul_le_totalDegree_powSubst hg hf hcop.symm hdQ (right_ne_zero_of_mul heval10)
      (right_ne_zero_of_mul heval01)
  have hmn_comm : n * m = m * n := mul_comm n m
  omega

/-- Subtraction variant of Tverberg's theorem: if `f` and `g` are univariate polynomials over a
field `K` of positive coprime degrees, then $f(x) - g(y)$ is irreducible in
`MvPolynomial (Fin 2) K`. -/
theorem irreducible_aeval_sub_aeval_of_coprime {K : Type*} [Field K] {f g : Polynomial K}
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) (hcop : f.natDegree.Coprime g.natDegree) :
    Irreducible (f.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) -
      g.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) := by
  rw [sub_eq_add_neg, ← map_neg]
  exact irreducible_aeval_add_aeval_of_coprime hf (by simpa using hg) (by simpa using hcop)

/-- Complex specialization of Tverberg's theorem: if `f` and `g` are nonconstant complex
univariate polynomials with coprime degrees, then $f(x) + g(y)$ is irreducible over `ℂ`. -/
theorem irreducible_aeval_add_aeval_complex {f g : Polynomial ℂ}
    (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) (hcop : f.natDegree.Coprime g.natDegree) :
    Irreducible (f.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) +
      g.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) :=
  irreducible_aeval_add_aeval_of_coprime hf hg hcop

/-! ### Real irreducibility of Chebyshev-Lissajous polynomials for coprime frequencies -/

private theorem powSubst_chebyshevLissajous (m n : ℕ) (δ : ℝ) :
    powSubst ℝ m n (chebyshevLissajous n m δ) =
      (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 2) ℝ) ^ 2 -
        MvPolynomial.C (2 * Real.cos δ) *
          ((Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 2) ℝ) *
            (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 ^ n : MvPolynomial (Fin 2) ℝ)) +
        (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 ^ n : MvPolynomial (Fin 2) ℝ) ^ 2 -
        MvPolynomial.C (Real.sin δ ^ 2) := by
  rw [powSubst, aeval_chebyshevLissajous]
  simp only [MvPolynomial.algebraMap_eq, mul_assoc]

private theorem homogeneousComponent_powSubst_chebyshevLissajous {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (δ : ℝ) :
    MvPolynomial.homogeneousComponent (2 * (m * n)) (powSubst ℝ m n (chebyshevLissajous n m δ)) =
      MvPolynomial.C ((4 : ℝ) ^ (n - 1)) * MvPolynomial.X 0 ^ (2 * (m * n)) -
        MvPolynomial.C ((2 : ℝ) ^ (m + n - 1) * Real.cos δ) *
          MvPolynomial.X 0 ^ (m * n) * MvPolynomial.X 1 ^ (m * n) +
        MvPolynomial.C ((4 : ℝ) ^ (m - 1)) * MvPolynomial.X 1 ^ (2 * (m * n)) := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have h2mn : 0 < 2 * (m * n) := Nat.mul_pos two_pos hmn
  have hTn_deg : (Polynomial.Chebyshev.T ℝ n).natDegree = n := by simp
  have hTm_deg : (Polynomial.Chebyshev.T ℝ m).natDegree = m := by simp
  have hTn_lc : (Polynomial.Chebyshev.T ℝ n).leadingCoeff = (2 : ℝ) ^ (n - 1) := by simp
  have hTm_lc : (Polynomial.Chebyshev.T ℝ m).leadingCoeff = (2 : ℝ) ^ (m - 1) := by simp
  set A : MvPolynomial (Fin 2) ℝ :=
    (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 2) ℝ)
  set B : MvPolynomial (Fin 2) ℝ :=
    (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 ^ n : MvPolynomial (Fin 2) ℝ)
  have hA_deg : A.totalDegree = m * n := by
    have h := totalDegree_aeval_X_pow_eq (R := ℝ) 0 hm (f := Polynomial.Chebyshev.T ℝ n)
      (by simpa [hTn_deg] using hn)
    simpa [A, hTn_deg, mul_comm] using h
  have hB_deg : B.totalDegree = m * n := by
    have h := totalDegree_aeval_X_pow_eq (R := ℝ) 1 hn (f := Polynomial.Chebyshev.T ℝ m)
      (by simpa [hTm_deg] using hm)
    simpa [B, hTm_deg] using h
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hA_deg; exact hmn.ne hA_deg
  have hB0 : B ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hB_deg; exact hmn.ne hB_deg
  have hA_top : MvPolynomial.homogeneousComponent (m * n) A =
      MvPolynomial.C ((2 : ℝ) ^ (n - 1)) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) :=
    by
      have h := homogeneousComponent_aeval_X_pow (R := ℝ) 0 hm (f := Polynomial.Chebyshev.T ℝ n)
        (by simpa [hTn_deg] using hn)
      simpa [A, hTn_deg, hTn_lc, mul_comm n m] using h
  have hB_top : MvPolynomial.homogeneousComponent (m * n) B =
      MvPolynomial.C ((2 : ℝ) ^ (m - 1)) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) :=
    by
      have h := homogeneousComponent_aeval_X_pow (R := ℝ) 1 hn (f := Polynomial.Chebyshev.T ℝ m)
        (by simpa [hTm_deg] using hm)
      simpa [B, hTm_deg, hTm_lc] using h
  have hΦ : powSubst ℝ m n (chebyshevLissajous n m δ) =
      A ^ 2 - MvPolynomial.C (2 * Real.cos δ) * (A * B) + B ^ 2 -
        MvPolynomial.C (Real.sin δ ^ 2) :=
    powSubst_chebyshevLissajous m n δ
  have hA2 : MvPolynomial.homogeneousComponent (2 * (m * n)) (A ^ 2) =
      MvPolynomial.C ((4 : ℝ) ^ (n - 1)) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (2 * (m * n)) := by
    have hd : (A * A).totalDegree = 2 * (m * n) := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hA0 hA0, hA_deg, two_mul]
    have hcomp := homogeneousComponent_totalDegree_mul A A
    rw [hd, hA_deg, hA_top, ← sq] at hcomp
    rw [hcomp]
    have h4 : ((2 : ℝ) ^ (n - 1)) * ((2 : ℝ) ^ (n - 1)) = (4 : ℝ) ^ (n - 1) := by
      rw [← mul_pow]; norm_num
    have hmul :
        (MvPolynomial.C ((2 : ℝ) ^ (n - 1)) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) *
        (MvPolynomial.C ((2 : ℝ) ^ (n - 1)) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) =
        (MvPolynomial.C ((2 : ℝ) ^ (n - 1)) * MvPolynomial.C ((2 : ℝ) ^ (n - 1))) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) := by ring
    rw [hmul, ← map_mul, h4, ← pow_add, ← two_mul]
  have hB2 : MvPolynomial.homogeneousComponent (2 * (m * n)) (B ^ 2) =
      MvPolynomial.C ((4 : ℝ) ^ (m - 1)) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (2 * (m * n)) := by
    have hd : (B * B).totalDegree = 2 * (m * n) := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hB0 hB0, hB_deg, two_mul]
    have hcomp := homogeneousComponent_totalDegree_mul B B
    rw [hd, hB_deg, hB_top, ← sq] at hcomp
    rw [hcomp]
    have h4 : ((2 : ℝ) ^ (m - 1)) * ((2 : ℝ) ^ (m - 1)) = (4 : ℝ) ^ (m - 1) := by
      rw [← mul_pow]; norm_num
    have hmul :
        (MvPolynomial.C ((2 : ℝ) ^ (m - 1)) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) *
        (MvPolynomial.C ((2 : ℝ) ^ (m - 1)) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) =
        (MvPolynomial.C ((2 : ℝ) ^ (m - 1)) * MvPolynomial.C ((2 : ℝ) ^ (m - 1))) *
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) := by ring
    rw [hmul, ← map_mul, h4, ← pow_add, ← two_mul]
  have hAB : MvPolynomial.homogeneousComponent (2 * (m * n)) (A * B) =
      MvPolynomial.C ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - 1)) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) := by
    have hd : (A * B).totalDegree = 2 * (m * n) := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hA0 hB0, hA_deg, hB_deg, two_mul]
    have hcomp := homogeneousComponent_totalDegree_mul A B
    rw [hd, hA_deg, hB_deg, hA_top, hB_top] at hcomp
    rw [hcomp]
    have hmul :
        (MvPolynomial.C ((2 : ℝ) ^ (n - 1)) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) *
        (MvPolynomial.C ((2 : ℝ) ^ (m - 1)) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) =
        (MvPolynomial.C ((2 : ℝ) ^ (n - 1)) * MvPolynomial.C ((2 : ℝ) ^ (m - 1))) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) := by ring
    rw [hmul, ← map_mul]
  have hconst : MvPolynomial.homogeneousComponent (2 * (m * n))
      (MvPolynomial.C (Real.sin δ ^ 2) : MvPolynomial (Fin 2) ℝ) = 0 := by
    refine MvPolynomial.homogeneousComponent_eq_zero _ _ ?_
    rw [MvPolynomial.totalDegree_C]
    exact h2mn
  have hpow2 : (2 : ℝ) * ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - 1)) = (2 : ℝ) ^ (m + n - 1) := by
    have hexp : 1 + ((n - 1) + (m - 1)) = m + n - 1 := by omega
    calc
      (2 : ℝ) * ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - 1)) =
          (2 : ℝ) ^ 1 * ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - 1)) := by rw [pow_one]
      _ = (2 : ℝ) ^ (1 + ((n - 1) + (m - 1))) := by rw [← pow_add, ← pow_add]
      _ = (2 : ℝ) ^ (m + n - 1) := by rw [hexp]
  rw [hΦ, map_sub, map_add, map_sub, MvPolynomial.homogeneousComponent_C_mul, hA2, hB2, hAB,
    hconst, sub_zero]
  have hC : MvPolynomial.C (2 * Real.cos δ) *
      (MvPolynomial.C ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - 1)) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) =
      MvPolynomial.C ((2 : ℝ) ^ (m + n - 1) * Real.cos δ) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) := by
    have hcoeff_eq :
        2 * Real.cos δ * ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - 1)) =
          (2 : ℝ) ^ (m + n - 1) * Real.cos δ := by
      linear_combination Real.cos δ * hpow2
    calc
      MvPolynomial.C (2 * Real.cos δ) *
          (MvPolynomial.C ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - 1)) *
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) =
        (MvPolynomial.C (2 * Real.cos δ) *
          MvPolynomial.C ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (m - 1))) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) := by ring
      _ = MvPolynomial.C ((2 : ℝ) ^ (m + n - 1) * Real.cos δ) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) := by
        rw [← map_mul, hcoeff_eq]
  rw [hC]

private theorem totalDegree_powSubst_chebyshevLissajous {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (δ : ℝ) :
    (powSubst ℝ m n (chebyshevLissajous n m δ)).totalDegree = 2 * (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have h2mn : 0 < 2 * (m * n) := Nat.mul_pos two_pos hmn
  have hTn_deg : (Polynomial.Chebyshev.T ℝ n).natDegree = n := by simp
  have hTm_deg : (Polynomial.Chebyshev.T ℝ m).natDegree = m := by simp
  set A : MvPolynomial (Fin 2) ℝ :=
    (Polynomial.Chebyshev.T ℝ n).aeval (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 2) ℝ)
  set B : MvPolynomial (Fin 2) ℝ :=
    (Polynomial.Chebyshev.T ℝ m).aeval (MvPolynomial.X 1 ^ n : MvPolynomial (Fin 2) ℝ)
  have hA_le : A.totalDegree ≤ m * n := by
    simpa [A, hTn_deg, mul_comm] using
      totalDegree_aeval_X_pow_le (R := ℝ) 0 m (Polynomial.Chebyshev.T ℝ n)
  have hB_le : B.totalDegree ≤ m * n := by
    simpa [B, hTm_deg] using
      totalDegree_aeval_X_pow_le (R := ℝ) 1 n (Polynomial.Chebyshev.T ℝ m)
  have hΦ : powSubst ℝ m n (chebyshevLissajous n m δ) =
      A ^ 2 - MvPolynomial.C (2 * Real.cos δ) * (A * B) + B ^ 2 -
        MvPolynomial.C (Real.sin δ ^ 2) :=
    powSubst_chebyshevLissajous m n δ
  refine le_antisymm ?_ ?_
  · rw [hΦ]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [sq]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · rw [sq]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
  · by_contra! hlt
    have h0 := MvPolynomial.homogeneousComponent_eq_zero _ _ hlt
    rw [homogeneousComponent_powSubst_chebyshevLissajous hm hn δ] at h0
    have heval := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp [h2mn.ne', hmn.ne'] at heval

/-- For coprime positive integers `m` and `n` and any real phase `δ` with `Real.sin δ ≠ 0`,
the bivariate Chebyshev-Lissajous polynomial `chebyshevLissajous n m δ` is irreducible over `ℝ`. -/
theorem irreducible_chebyshevLissajous_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) {δ : ℝ} (hsin : Real.sin δ ≠ 0) :
    Irreducible (chebyshevLissajous n m δ) := by
  set F := chebyshevLissajous n m δ
  have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
  have h2mn_pos : 0 < 2 * (m * n) := Nat.mul_pos two_pos hmn_pos
  have hdeg_ΦF : (powSubst ℝ m n F).totalDegree = 2 * (m * n) :=
    totalDegree_powSubst_chebyshevLissajous hm hn δ
  have hH_eq : MvPolynomial.homogeneousComponent (2 * (m * n)) (powSubst ℝ m n F) =
      MvPolynomial.C ((4 : ℝ) ^ (n - 1)) *
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (2 * (m * n)) -
        MvPolynomial.C ((2 : ℝ) ^ (m + n - 1) * Real.cos δ) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) +
        MvPolynomial.C ((4 : ℝ) ^ (m - 1)) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (2 * (m * n)) :=
    homogeneousComponent_powSubst_chebyshevLissajous hm hn δ
  have hF_not_unit : ¬ IsUnit F := by
    intro hu
    rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced] at hu
    have hd0 : 0 < (powSubst ℝ m n F).totalDegree := hdeg_ΦF ▸ h2mn_pos
    have hF_c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu.2
    rw [hF_c, powSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.totalDegree_C] at hd0
    exact lt_irrefl 0 hd0
  refine ⟨hF_not_unit, fun P Q hPQ ↦ ?_⟩
  by_contra! hnot
  obtain ⟨hPu, hQu⟩ := hnot
  have hF0 : F ≠ 0 := by
    intro h0
    rw [h0, map_zero, MvPolynomial.totalDegree_zero] at hdeg_ΦF
    exact h2mn_pos.ne hdeg_ΦF
  have hP0 : P ≠ 0 := by rintro rfl; rw [zero_mul] at hPQ; exact hF0 hPQ
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hPQ; exact hF0 hPQ
  have hdP : 0 < P.totalDegree := totalDegree_pos_of_not_isUnit hP0 hPu
  have hdQ : 0 < Q.totalDegree := totalDegree_pos_of_not_isUnit hQ0 hQu
  have hΦP0 : powSubst ℝ m n P ≠ 0 := by
    intro h0
    exact hP0 (powSubst_injective hm hn (h0.trans (map_zero _).symm))
  have hΦQ0 : powSubst ℝ m n Q ≠ 0 := by
    intro h0
    exact hQ0 (powSubst_injective hm hn (h0.trans (map_zero _).symm))
  have hΦPQ : powSubst ℝ m n F = powSubst ℝ m n P * powSubst ℝ m n Q := by
    rw [hPQ, map_mul]
  have hdeg_sum :
      2 * (m * n) = (powSubst ℝ m n P).totalDegree + (powSubst ℝ m n Q).totalDegree := by
    rw [← hdeg_ΦF, hΦPQ, MvPolynomial.totalDegree_mul_of_isDomain hΦP0 hΦQ0]
  have hH_prod : MvPolynomial.homogeneousComponent (2 * (m * n)) (powSubst ℝ m n F) =
      MvPolynomial.homogeneousComponent (powSubst ℝ m n P).totalDegree (powSubst ℝ m n P) *
        MvPolynomial.homogeneousComponent (powSubst ℝ m n Q).totalDegree (powSubst ℝ m n Q) := by
    rw [← hdeg_ΦF, hΦPQ, homogeneousComponent_totalDegree_mul]
  have heval10 : MvPolynomial.eval ![1, 0]
      (MvPolynomial.homogeneousComponent (2 * (m * n)) (powSubst ℝ m n F)) ≠ 0 := by
    rw [hH_eq]
    simp [h2mn_pos.ne', hmn_pos.ne']
  have heval01 : MvPolynomial.eval ![0, 1]
      (MvPolynomial.homogeneousComponent (2 * (m * n)) (powSubst ℝ m n F)) ≠ 0 := by
    rw [hH_eq]
    simp [h2mn_pos.ne', hmn_pos.ne']
  rw [hH_prod, map_mul] at heval10 heval01
  have hleP : m * n ≤ (powSubst ℝ m n P).totalDegree :=
    mul_le_totalDegree_powSubst hm hn hcop hdP (left_ne_zero_of_mul heval10)
      (left_ne_zero_of_mul heval01)
  have hleQ : m * n ≤ (powSubst ℝ m n Q).totalDegree :=
    mul_le_totalDegree_powSubst hm hn hcop hdQ (right_ne_zero_of_mul heval10)
      (right_ne_zero_of_mul heval01)
  have hdP_eq : (powSubst ℝ m n P).totalDegree = m * n := by omega
  have hdQ_eq : (powSubst ℝ m n Q).totalDegree = m * n := by omega
  obtain ⟨p, p', hp_eq⟩ := homogeneousComponent_powSubst_eq_two_terms hm hn hcop P
  obtain ⟨q, q', hq_eq⟩ := homogeneousComponent_powSubst_eq_two_terms hm hn hcop Q
  have hident :
      MvPolynomial.C ((4 : ℝ) ^ (n - 1)) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (2 * (m * n)) -
        MvPolynomial.C ((2 : ℝ) ^ (m + n - 1) * Real.cos δ) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) +
        MvPolynomial.C ((4 : ℝ) ^ (m - 1)) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (2 * (m * n)) =
      MvPolynomial.C (p * q) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (2 * (m * n)) +
        MvPolynomial.C (p * q' + p' * q) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) +
        MvPolynomial.C (p' * q') *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (2 * (m * n)) := by
    have hprod_eq := hH_eq.symm.trans hH_prod
    rw [hdP_eq, hdQ_eq, hp_eq, hq_eq] at hprod_eq
    refine hprod_eq.trans ?_
    have hmul :
        (MvPolynomial.C p * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) +
          MvPolynomial.C p' * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) *
        (MvPolynomial.C q * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) +
          MvPolynomial.C q' * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) =
        (MvPolynomial.C p * MvPolynomial.C q) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
            (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) +
        (MvPolynomial.C p * MvPolynomial.C q' + MvPolynomial.C p' * MvPolynomial.C q) *
          (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) +
        (MvPolynomial.C p' * MvPolynomial.C q') *
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n) *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ (m * n)) := by ring
    rw [hmul]
    simp only [← map_mul, ← map_add, ← pow_add, ← two_mul]
  have hpq : (4 : ℝ) ^ (n - 1) = p * q := by
    have hc := congrArg (MvPolynomial.eval ![1, 0]) hident
    simpa [h2mn_pos.ne', hmn_pos.ne'] using hc
  have hp'q' : (4 : ℝ) ^ (m - 1) = p' * q' := by
    have hc := congrArg (MvPolynomial.eval ![0, 1]) hident
    simpa [h2mn_pos.ne', hmn_pos.ne'] using hc
  have hmid : -(2 : ℝ) ^ (m + n - 1) * Real.cos δ = p * q' + p' * q := by
    have hc := congrArg (MvPolynomial.eval ![1, 1]) hident
    simp only [map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one] at hc
    linarith [hpq, hp'q', hc]
  have hpow4 : (4 : ℝ) * (4 : ℝ) ^ (n - 1) * (4 : ℝ) ^ (m - 1) =
      ((2 : ℝ) ^ (m + n - 1)) ^ 2 := by
    have hexp : 2 + 2 * (n - 1) + 2 * (m - 1) = 2 * (m + n - 1) := by omega
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4eq, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, hexp, pow_mul']
  have hsq_zero :
      ((2 : ℝ) ^ (m + n - 1)) ^ 2 * Real.sin δ ^ 2 + (p * q' - p' * q) ^ 2 = 0 := by
    linear_combination
      ((2 : ℝ) ^ (m + n - 1)) ^ 2 * Real.cos_sq_add_sin_sq δ -
        (p * q' + p' * q - (2 : ℝ) ^ (m + n - 1) * Real.cos δ) * hmid +
        4 * p' * q' * hpq + 4 * (4 : ℝ) ^ (n - 1) * hp'q' - hpow4
  have hpos1 : 0 < ((2 : ℝ) ^ (m + n - 1)) ^ 2 * Real.sin δ ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero hsin)
  have hnonneg2 : 0 ≤ (p * q' - p' * q) ^ 2 := sq_nonneg _
  linarith

/-! ### Evaluations at Chebyshev roots and proof-step counterexample -/

/-- Evaluating `chebyshevLissajous n m δ` at `(cos (π / (2n)), cos (π / (2m)))` yields
`-Real.sin δ ^ 2` for positive integers `m` and `n`. -/
theorem eval_chebyshevLissajous_cos_pi_div_two {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (δ : ℝ) :
    MvPolynomial.eval ![Real.cos (Real.pi / (2 * n)), Real.cos (Real.pi / (2 * m))]
      (chebyshevLissajous n m δ) = -Real.sin δ ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg_n : (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 := by field_simp [hnR]
  have harg_m : (m : ℝ) * (Real.pi / (2 * m)) = Real.pi / 2 := by field_simp [hmR]
  rw [eval_chebyshevLissajous, Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos]
  simp only [Int.cast_natCast, harg_n, harg_m, Real.cos_pi_div_two]
  ring

/-- Evaluating `chebyshevLissajous 1 1 (π / 2)` at the point `(π / 2, π / 2)` yields a strictly
positive value `π ^ 2 / 2 - 1 > 0` rather than `-Real.sin (π / 2) ^ 2 = -1`. -/
theorem eval_chebyshevLissajous_pi_div_two_point_pos :
    0 < MvPolynomial.eval ![Real.pi / (2 * (1 : ℕ)), Real.pi / (2 * (1 : ℕ))]
          (chebyshevLissajous 1 1 (Real.pi / 2)) ∧
      MvPolynomial.eval ![Real.pi / (2 * (1 : ℕ)), Real.pi / (2 * (1 : ℕ))]
          (chebyshevLissajous 1 1 (Real.pi / 2)) ≠ -Real.sin (Real.pi / 2) ^ 2 := by
  have heval :
      MvPolynomial.eval ![Real.pi / (2 * (1 : ℕ)), Real.pi / (2 * (1 : ℕ))]
        (chebyshevLissajous 1 1 (Real.pi / 2)) = Real.pi ^ 2 / 2 - 1 := by
    rw [chebyshevLissajous_one_one_pi_div_two]
    simp only [Nat.cast_one, mul_one, map_sub, map_add, map_pow, map_one, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpos : 0 < Real.pi ^ 2 / 2 - 1 := by nlinarith
  rw [heval, Real.sin_pi_div_two]
  exact ⟨hpos, by linarith⟩

/-! ### Complex irreducibility via complex conjugation -/

private theorem exists_re_im_mvPolynomial (g : MvPolynomial (Fin 2) ℂ) :
    ∃ P Q : MvPolynomial (Fin 2) ℝ,
      g = MvPolynomial.map Complex.ofRealHom P +
        MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom Q := by
  induction g using MvPolynomial.induction_on with
  | C z =>
    refine ⟨MvPolynomial.C z.re, MvPolynomial.C z.im, ?_⟩
    simp only [MvPolynomial.map_C, Complex.ofRealHom_eq_coe, ← map_mul]
    rw [← map_add]
    congr 1
    calc
      z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      _ = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by ring
  | add g₁ g₂ ih₁ ih₂ =>
    obtain ⟨P₁, Q₁, rfl⟩ := ih₁
    obtain ⟨P₂, Q₂, rfl⟩ := ih₂
    refine ⟨P₁ + P₂, Q₁ + Q₂, ?_⟩
    simp only [map_add]
    ring
  | mul_X g i ih =>
    obtain ⟨P, Q, rfl⟩ := ih
    refine ⟨P * MvPolynomial.X i, Q * MvPolynomial.X i, ?_⟩
    simp only [map_mul, MvPolynomial.map_X]
    ring

private theorem map_ofReal_add_I_mul_eq_zero_iff (P Q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.map Complex.ofRealHom P +
        MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom Q = 0 ↔
      P = 0 ∧ Q = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hP, hQ⟩ ↦ by simp [hP, hQ]⟩
  · ext s
    have hc := congrArg (fun f : MvPolynomial (Fin 2) ℂ ↦ (f.coeff s).re) h
    simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using hc
  · ext s
    have hc := congrArg (fun f : MvPolynomial (Fin 2) ℂ ↦ (f.coeff s).im) h
    simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using hc

private theorem map_conj_map_ofReal (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.map Complex.ofRealHom P) =
      MvPolynomial.map Complex.ofRealHom P := by
  rw [MvPolynomial.map_map]
  have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext r
    simp
  rw [hcomp]

private theorem map_conj_chebyshevLissajousComplex (n m : ℕ) (δ : ℝ) :
    MvPolynomial.map (starRingEnd ℂ) (chebyshevLissajousComplex n m δ) =
      chebyshevLissajousComplex n m δ := by
  rw [← map_ofReal_chebyshevLissajous, map_conj_map_ofReal]

private theorem mul_map_conj_eq_map_sq_add_sq (P Q : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.map Complex.ofRealHom P +
        MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom Q) *
      MvPolynomial.map (starRingEnd ℂ)
        (MvPolynomial.map Complex.ofRealHom P +
          MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom Q) =
      MvPolynomial.map Complex.ofRealHom (P ^ 2 + Q ^ 2) := by
  simp only [map_add, map_mul, MvPolynomial.map_C, Complex.conj_I, map_neg, map_conj_map_ofReal,
    map_pow]
  have hI2 : (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  linear_combination
    -(MvPolynomial.map Complex.ofRealHom Q) ^ 2 * hI2

/-- For coprime positive integers `m` and `n` and any real phase `δ` with `Real.sin δ ≠ 0`,
the bivariate Chebyshev-Lissajous polynomial `chebyshevLissajousComplex n m δ` is irreducible
over `ℂ`. -/
theorem irreducible_chebyshevLissajousComplex_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) {δ : ℝ} (hsin : Real.sin δ ≠ 0) :
    Irreducible (chebyshevLissajousComplex n m δ) := by
  have hirr_real : Irreducible (chebyshevLissajous n m δ) :=
    irreducible_chebyshevLissajous_of_coprime hm hn hcop hsin
  set F := chebyshevLissajous n m δ
  set Fℂ := chebyshevLissajousComplex n m δ
  have hFℂ_eq : MvPolynomial.map Complex.ofRealHom F = Fℂ :=
    map_ofReal_chebyshevLissajous n m δ
  have hofReal_inj : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
  have hmap_inj : Function.Injective (MvPolynomial.map Complex.ofRealHom :
      MvPolynomial (Fin 2) ℝ → MvPolynomial (Fin 2) ℂ) :=
    MvPolynomial.map_injective Complex.ofRealHom hofReal_inj
  have hF0 : F ≠ 0 := hirr_real.ne_zero
  have hFℂ0 : Fℂ ≠ 0 := by
    intro h0
    rw [← hFℂ_eq] at h0
    exact hF0 (hmap_inj (h0.trans (map_zero _).symm))
  have hFℂ_not_unit : ¬ IsUnit Fℂ := by
    intro hu
    rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced] at hu
    have hdeg_eq : Fℂ.totalDegree = F.totalDegree := by
      rw [← hFℂ_eq, ← MvPolynomial.weightedTotalDegree_one,
        MvPolynomial.weightedTotalDegree_map_of_injective _ _ hofReal_inj,
        MvPolynomial.weightedTotalDegree_one]
    have hdF : 0 < F.totalDegree := totalDegree_pos_of_not_isUnit hF0 hirr_real.not_isUnit
    omega
  obtain ⟨g₀, hg₀_irr, hg₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hFℂ_not_unit hFℂ0
  have hg₀0 : g₀ ≠ 0 := hg₀_irr.ne_zero
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hg₀0
  have hcs : g₀.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  set f₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (g₀.coeff s)⁻¹ * g₀
  have hf₁_assoc : Associated g₀ f₁ := by
    refine ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (g₀.coeff s)⁻¹ (inv_ne_zero hcs)), ?_⟩
    simp [f₁, mul_comm]
  have hf₁_irr : Irreducible f₁ := hf₁_assoc.irreducible hg₀_irr
  have hf₁_dvd : f₁ ∣ Fℂ := hf₁_assoc.symm.dvd.trans hg₀_dvd
  have hf₁_coeff_s : f₁.coeff s = 1 := by
    simp [f₁, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hcs]
  let conjRingEquiv : ℂ ≃+* ℂ :=
    { starRingEnd ℂ with
      invFun := starRingEnd ℂ
      left_inv := star_star
      right_inv := star_star }
  let conjEquiv : MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.mapEquiv (Fin 2) conjRingEquiv
  set f₁_bar : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (starRingEnd ℂ) f₁
  have hf₁_bar_eq : f₁_bar = conjEquiv f₁ := rfl
  have hf₁_bar_irr : Irreducible f₁_bar := by
    rw [hf₁_bar_eq]
    exact MulEquiv.irreducible_iff conjEquiv.toMulEquiv |>.mpr hf₁_irr
  have hf₁_bar_dvd : f₁_bar ∣ Fℂ := by
    obtain ⟨k, hk⟩ := hf₁_dvd
    refine ⟨MvPolynomial.map (starRingEnd ℂ) k, ?_⟩
    have hconj := congrArg (MvPolynomial.map (starRingEnd ℂ)) hk
    rwa [map_conj_chebyshevLissajousComplex, map_mul] at hconj
  obtain ⟨P, Q, hPQ⟩ := exists_re_im_mvPolynomial f₁
  by_cases hassoc : Associated f₁ f₁_bar
  · obtain ⟨u, hu⟩ := hassoc
    have hu_unit : IsUnit (u : MvPolynomial (Fin 2) ℂ) := u.isUnit
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu_unit
    obtain ⟨c, -, hc_eq⟩ := hu_unit
    have hcs_bar : f₁_bar.coeff s = 1 := by
      simp [f₁_bar, MvPolynomial.coeff_map, hf₁_coeff_s]
    have hc1 : c = 1 := by
      have hcoeff := congrArg (fun p ↦ p.coeff s) hu
      rw [hc_eq, mul_comm, MvPolynomial.coeff_C_mul, hf₁_coeff_s, mul_one, hcs_bar] at hcoeff
      exact hcoeff
    have hf₁_real_conj : f₁ = f₁_bar := by
      rw [← hu, hc_eq, hc1, map_one, mul_one]
    have hQ0 : Q = 0 := by
      have hdiff : f₁ - f₁_bar = 0 := sub_eq_zero.mpr hf₁_real_conj
      have hbar_PQ : f₁_bar = MvPolynomial.map Complex.ofRealHom P -
          MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom Q := by
        simp only [f₁_bar, hPQ, map_add, map_mul, MvPolynomial.map_C, Complex.conj_I,
          map_conj_map_ofReal, map_neg, neg_mul, sub_eq_add_neg]
      rw [hPQ, hbar_PQ] at hdiff
      have h2Q : MvPolynomial.map Complex.ofRealHom (0 : MvPolynomial (Fin 2) ℝ) +
          MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (Q + Q) = 0 := by
        simp only [map_zero, zero_add, map_add]
        linear_combination hdiff
      have h2Q_zero := (map_ofReal_add_I_mul_eq_zero_iff 0 (Q + Q)).mp h2Q |>.2
      ext t
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have ht := congrArg (fun p ↦ p.coeff t) h2Q_zero
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] at ht
      linarith
    have hf₁_eq_P : f₁ = MvPolynomial.map Complex.ofRealHom P := by
      simp [hPQ, hQ0]
    obtain ⟨H, hH⟩ := hf₁_dvd
    obtain ⟨R, S, hRS⟩ := exists_re_im_mvPolynomial H
    have hrel : MvPolynomial.map Complex.ofRealHom (P * R - F) +
        MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (P * S) = 0 := by
      simp only [map_sub, map_mul, hFℂ_eq]
      rw [hH, hf₁_eq_P, hRS]
      ring
    have hF_PR : F = P * R :=
      (sub_eq_zero.mp ((map_ofReal_add_I_mul_eq_zero_iff _ _).mp hrel).1).symm
    have hP_not_unit : ¬ IsUnit P := by
      intro hPu
      exact hf₁_irr.not_isUnit (hf₁_eq_P ▸ hPu.map (MvPolynomial.map Complex.ofRealHom))
    have hR_unit : IsUnit R := (hirr_real.isUnit_or_isUnit hF_PR).resolve_left hP_not_unit
    have hS0 : S = 0 := by
      have hPS0 : P * S = 0 := ((map_ofReal_add_I_mul_eq_zero_iff _ _).mp hrel).2
      have hP0 : P ≠ 0 := by rintro rfl; rw [zero_mul] at hF_PR; exact hF0 hF_PR
      exact (mul_eq_zero.mp hPS0).resolve_left hP0
    have hH_unit : IsUnit H := by
      rw [hRS, hS0, map_zero, mul_zero, add_zero]
      exact hR_unit.map (MvPolynomial.map Complex.ofRealHom)
    exact Associated.irreducible ⟨hH_unit.unit, hH.symm⟩ hf₁_irr
  · exfalso
    have hrel_prime : IsRelPrime f₁ f₁_bar := by
      refine WfDvdMonoid.isRelPrime_of_no_irreducible_factors
        (fun h ↦ hf₁_irr.ne_zero h.1) ?_
      intro z hz hz1 hz2
      have ha1 : Associated z f₁ := hz.associated_of_dvd hf₁_irr hz1
      have ha2 : Associated z f₁_bar := hz.associated_of_dvd hf₁_bar_irr hz2
      exact hassoc (ha1.symm.trans ha2)
    have hprod_dvd : f₁ * f₁_bar ∣ Fℂ := hrel_prime.mul_dvd hf₁_dvd hf₁_bar_dvd
    obtain ⟨H, hH⟩ := hprod_dvd
    obtain ⟨R, S, hRS⟩ := exists_re_im_mvPolynomial H
    have hnorm : f₁ * f₁_bar = MvPolynomial.map Complex.ofRealHom (P ^ 2 + Q ^ 2) := by
      simpa only [f₁_bar, hPQ] using mul_map_conj_eq_map_sq_add_sq P Q
    have hF_norm : F = (P ^ 2 + Q ^ 2) * R := by
      have hrel : MvPolynomial.map Complex.ofRealHom ((P ^ 2 + Q ^ 2) * R - F) +
          MvPolynomial.C Complex.I *
            MvPolynomial.map Complex.ofRealHom ((P ^ 2 + Q ^ 2) * S) = 0 := by
        simp only [map_sub, map_mul, hFℂ_eq]
        rw [hH, hnorm, hRS]
        ring
      exact (sub_eq_zero.mp ((map_ofReal_add_I_mul_eq_zero_iff _ _).mp hrel).1).symm
    have hPQ_not_unit : ¬ IsUnit (P ^ 2 + Q ^ 2) := by
      intro hu
      have huℂ : IsUnit (f₁ * f₁_bar) := by
        rw [hnorm]
        exact hu.map (MvPolynomial.map Complex.ofRealHom)
      exact hf₁_irr.not_isUnit (isUnit_of_mul_isUnit_left huℂ)
    have hR_unit : IsUnit R := (hirr_real.isUnit_or_isUnit hF_norm).resolve_left hPQ_not_unit
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hR_unit
    obtain ⟨c, hc_unit, rfl⟩ := hR_unit
    have hcos_ne_one : Real.cos δ ≠ 1 := by
      intro hcos1
      apply hsin
      have hsq : Real.sin δ ^ 2 = 0 := by
        have h1 : Real.cos δ - 1 = 0 := sub_eq_zero.mpr hcos1
        linear_combination Real.cos_sq_add_sin_sq δ - (Real.cos δ + 1) * h1
      exact sq_eq_zero_iff.mp hsq
    have heval_one : MvPolynomial.eval ![1, 1] F = (1 - Real.cos δ) ^ 2 := by
      simp only [F, eval_chebyshevLissajous, Polynomial.Chebyshev.T_eval_one]
      linear_combination -Real.cos_sq_add_sin_sq δ
    have heval_one_pos : 0 < MvPolynomial.eval ![1, 1] F := by
      rw [heval_one]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hcos_ne_one.symm)
    have hc_pos : 0 < c := by
      rw [hF_norm] at heval_one_pos
      simp only [map_mul, map_add, map_pow, MvPolynomial.eval_C] at heval_one_pos
      have hsum_nonneg : 0 ≤ MvPolynomial.eval ![1, 1] P ^ 2 + MvPolynomial.eval ![1, 1] Q ^ 2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      by_contra! hc_nonpos
      have hle : (MvPolynomial.eval ![1, 1] P ^ 2 + MvPolynomial.eval ![1, 1] Q ^ 2) * c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hsum_nonneg hc_nonpos
      linarith
    let pt : Fin 2 → ℝ := ![Real.cos (Real.pi / (2 * n)), Real.cos (Real.pi / (2 * m))]
    have heval_pt_neg : MvPolynomial.eval pt F < 0 := by
      have hpt : MvPolynomial.eval pt F = -Real.sin δ ^ 2 :=
        eval_chebyshevLissajous_cos_pi_div_two hm hn δ
      rw [hpt]
      have hsin_pos : 0 < Real.sin δ ^ 2 := sq_pos_of_ne_zero hsin
      linarith
    have heval_pt_nonneg : 0 ≤ MvPolynomial.eval pt F := by
      rw [hF_norm]
      simp only [map_mul, map_add, map_pow, MvPolynomial.eval_C]
      exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hc_pos.le
    linarith

/-! ### Special case $\delta = \pi / 2$ -/

/-- For coprime positive integers `m` and `n`, the bivariate polynomial
$T_n(x)^2 + T_m(y)^2 - 1$ is irreducible over `ℂ`. -/
theorem irreducible_T_sq_add_T_sq_sub_one_complex {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) :
    Irreducible ((Polynomial.Chebyshev.T ℂ n).aeval
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 +
      (Polynomial.Chebyshev.T ℂ m).aeval
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ 2 - 1) := by
  rw [← chebyshevLissajousComplex_pi_div_two]
  refine irreducible_chebyshevLissajousComplex_of_coprime hm hn hcop ?_
  rw [Real.sin_pi_div_two]
  exact one_ne_zero

/-- For coprime positive integers `m` and `n`, the bivariate polynomial
$T_n(x)^2 + T_m(y)^2 - 1$ is irreducible over `ℝ`. -/
theorem irreducible_T_sq_add_T_sq_sub_one_real {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) :
    Irreducible ((Polynomial.Chebyshev.T ℝ n).aeval
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 +
      (Polynomial.Chebyshev.T ℝ m).aeval
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ 2 - 1) := by
  rw [← chebyshevLissajous_pi_div_two]
  refine irreducible_chebyshevLissajous_of_coprime hm hn hcop ?_
  rw [Real.sin_pi_div_two]
  exact one_ne_zero

end Papers.arxiv_2204_00083
