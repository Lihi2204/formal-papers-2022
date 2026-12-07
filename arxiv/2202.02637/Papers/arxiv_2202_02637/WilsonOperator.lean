module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, D. Mbouna, "Proof of two
   conjectures on Askey-Wilson polynomials", arXiv:2202.02637v3, https://arxiv.org/abs/2202.02637,
   DOI: https://doi.org/10.1090/proc/16250. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Wilson Quadratic-Lattice Operator and Limiting Calculus (`arXiv:2202.02637v3`)

Algebraic theory of the division-free Wilson quadratic-lattice difference and averaging operators
`wilsonDeriv c` and `wilsonAvg c` on `K[X]` over any characteristic-zero field `K`:

* `c = 0`: `wilsonDeriv 0 = Polynomial.derivative` and `wilsonAvg 0 = LinearMap.id`.
* `c = -1`: continuous dual Hahn / Wilson difference and averaging operators on `x(s) = -s^2`
  (or `x(s) = s^2` with imaginary shift `δ^2 = -1`).
* `c = 1`: Hahn / Racah quadratic-lattice operators on `x(s) = s^2`.

Establishes degree bounds, leading-coefficient formulas, the five Section 2 identities
(`wilsonDeriv_mul`, `wilsonAvg_mul`, `wilsonDeriv_wilsonAvg`, `wilsonAvg_wilsonAvg`,
`wilsonDeriv_iterate_X_mul`), `wilsonDeriv_iterate_eq_zero_imp_deg_lt`, and base-change
functoriality.
-/

public section

namespace Papers.arxiv_2202_02637

open Polynomial
open scoped Polynomial

section WilsonOperator

variable {K : Type*} [Field K]

/-- The division-free Wilson quadratic-lattice difference operator on `K[X]`:
`D_c(X^n) = ∑_{j < (n+1)/2} C(n, 2j+1) * (X + c/4)^{n - 1 - 2j} * (c X)^j`.
Specializes to `Polynomial.derivative` at `c = 0`, Wilson / continuous dual Hahn at `c = -1`,
and quadratic Hahn / Racah at `c = 1`. -/
noncomputable def wilsonDeriv (c : K) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ n ∈ p.support, C (p.coeff n) *
    ∑ j ∈ Finset.range ((n + 1) / 2),
      C ((Nat.choose n (2 * j + 1) : K)) *
        (X + C (c / 4)) ^ (n - 1 - 2 * j) * (C c * X) ^ j
  map_add' f g := by
    classical
    have hcoeff0 : ∀ (p : K[X]) n, n ∉ p.support → C (p.coeff n) *
        ∑ j ∈ Finset.range ((n + 1) / 2), C ((Nat.choose n (2 * j + 1) : K)) *
          (X + C (c / 4)) ^ (n - 1 - 2 * j) * (C c * X) ^ j = 0 :=
      fun p n hn ↦ by rw [notMem_support_iff.mp hn, map_zero, zero_mul]
    have hf := Finset.sum_subset (Finset.subset_union_left (s₁ := f.support) (s₂ := g.support))
      (fun n _ hn ↦ hcoeff0 f n hn)
    have hg := Finset.sum_subset (Finset.subset_union_right (s₁ := f.support) (s₂ := g.support))
      (fun n _ hn ↦ hcoeff0 g n hn)
    have hfg := Finset.sum_subset (support_add (p := f) (q := g))
      (fun n _ hn ↦ hcoeff0 (f + g) n hn)
    rw [hfg, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [coeff_add, map_add, add_mul]
  map_smul' a f := by
    classical
    have hcf : (∑ n ∈ (a • f).support, C ((a • f).coeff n) *
          ∑ j ∈ Finset.range ((n + 1) / 2), C ((Nat.choose n (2 * j + 1) : K)) *
            (X + C (c / 4)) ^ (n - 1 - 2 * j) * (C c * X) ^ j) =
        ∑ n ∈ f.support, C ((a • f).coeff n) *
          ∑ j ∈ Finset.range ((n + 1) / 2), C ((Nat.choose n (2 * j + 1) : K)) *
            (X + C (c / 4)) ^ (n - 1 - 2 * j) * (C c * X) ^ j :=
      Finset.sum_subset (support_smul a f) fun n _ hn ↦ by
        rw [notMem_support_iff.mp hn, map_zero, zero_mul]
    rw [hcf, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_eq_C_mul, coeff_C_mul, map_mul, mul_assoc, ← smul_eq_C_mul]

/-- The division-free Wilson quadratic-lattice averaging operator on `K[X]`:
`S_c(X^n) = ∑_{j < n/2 + 1} C(n, 2j) * (X + c/4)^{n - 2j} * (c X)^j`.
Specializes to `LinearMap.id` at `c = 0`. -/
noncomputable def wilsonAvg (c : K) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ n ∈ p.support, C (p.coeff n) *
    ∑ j ∈ Finset.range (n / 2 + 1),
      C ((Nat.choose n (2 * j) : K)) *
        (X + C (c / 4)) ^ (n - 2 * j) * (C c * X) ^ j
  map_add' f g := by
    classical
    have hcoeff0 : ∀ (p : K[X]) n, n ∉ p.support → C (p.coeff n) *
        ∑ j ∈ Finset.range (n / 2 + 1), C ((Nat.choose n (2 * j) : K)) *
          (X + C (c / 4)) ^ (n - 2 * j) * (C c * X) ^ j = 0 :=
      fun p n hn ↦ by rw [notMem_support_iff.mp hn, map_zero, zero_mul]
    have hf := Finset.sum_subset (Finset.subset_union_left (s₁ := f.support) (s₂ := g.support))
      (fun n _ hn ↦ hcoeff0 f n hn)
    have hg := Finset.sum_subset (Finset.subset_union_right (s₁ := f.support) (s₂ := g.support))
      (fun n _ hn ↦ hcoeff0 g n hn)
    have hfg := Finset.sum_subset (support_add (p := f) (q := g))
      (fun n _ hn ↦ hcoeff0 (f + g) n hn)
    rw [hfg, hf, hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [coeff_add, map_add, add_mul]
  map_smul' a f := by
    classical
    have hcf : (∑ n ∈ (a • f).support, C ((a • f).coeff n) *
          ∑ j ∈ Finset.range (n / 2 + 1), C ((Nat.choose n (2 * j) : K)) *
            (X + C (c / 4)) ^ (n - 2 * j) * (C c * X) ^ j) =
        ∑ n ∈ f.support, C ((a • f).coeff n) *
          ∑ j ∈ Finset.range (n / 2 + 1), C ((Nat.choose n (2 * j) : K)) *
            (X + C (c / 4)) ^ (n - 2 * j) * (C c * X) ^ j :=
      Finset.sum_subset (support_smul a f) fun n _ hn ↦ by
        rw [notMem_support_iff.mp hn, map_zero, zero_mul]
    rw [hcf, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_eq_C_mul, coeff_C_mul, map_mul, mul_assoc, ← smul_eq_C_mul]

theorem wilsonDeriv_apply (c : K) (p : K[X]) :
    wilsonDeriv c p = ∑ n ∈ p.support, C (p.coeff n) *
      ∑ j ∈ Finset.range ((n + 1) / 2),
        C ((Nat.choose n (2 * j + 1) : K)) *
          (X + C (c / 4)) ^ (n - 1 - 2 * j) * (C c * X) ^ j := by rfl

theorem wilsonAvg_apply (c : K) (p : K[X]) :
    wilsonAvg c p = ∑ n ∈ p.support, C (p.coeff n) *
      ∑ j ∈ Finset.range (n / 2 + 1),
        C ((Nat.choose n (2 * j) : K)) *
          (X + C (c / 4)) ^ (n - 2 * j) * (C c * X) ^ j := by rfl

theorem wilsonDeriv_X_pow (c : K) (n : ℕ) :
    wilsonDeriv c (X ^ n) = ∑ j ∈ Finset.range ((n + 1) / 2),
      C ((Nat.choose n (2 * j + 1) : K)) * (X + C (c / 4)) ^ (n - 1 - 2 * j) * (C c * X) ^ j := by
  change ∑ m ∈ (X ^ n : K[X]).support, _ = _
  rw [← one_mul (X ^ n : K[X]), ← map_one (C : K →+* K[X]), C_mul_X_pow_eq_monomial,
    support_monomial n one_ne_zero]
  simp

theorem wilsonAvg_X_pow (c : K) (n : ℕ) :
    wilsonAvg c (X ^ n) = ∑ j ∈ Finset.range (n / 2 + 1),
      C ((Nat.choose n (2 * j) : K)) * (X + C (c / 4)) ^ (n - 2 * j) * (C c * X) ^ j := by
  change ∑ m ∈ (X ^ n : K[X]).support, _ = _
  rw [← one_mul (X ^ n : K[X]), ← map_one (C : K →+* K[X]), C_mul_X_pow_eq_monomial,
    support_monomial n one_ne_zero]
  simp

@[simp] theorem wilsonDeriv_C (c a : K) : wilsonDeriv c (C a) = 0 := by
  rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, show (1 : K[X]) = X ^ 0 from rfl,
    wilsonDeriv_X_pow]
  simp

@[simp] theorem wilsonDeriv_one (c : K) : wilsonDeriv c 1 = 0 := by
  simpa using wilsonDeriv_C c 1

@[simp] theorem wilsonDeriv_X (c : K) : wilsonDeriv c X = 1 := by
  simpa using wilsonDeriv_X_pow c 1

@[simp] theorem wilsonAvg_C (c a : K) : wilsonAvg c (C a) = C a := by
  rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, show (1 : K[X]) = X ^ 0 from rfl,
    wilsonAvg_X_pow]
  simp [smul_eq_C_mul]

@[simp] theorem wilsonAvg_one (c : K) : wilsonAvg c 1 = 1 := by
  simpa using wilsonAvg_C c 1

@[simp] theorem wilsonAvg_X (c : K) : wilsonAvg c X = X + C (c / 4) := by
  simpa using wilsonAvg_X_pow c 1

theorem wilsonDeriv_C_mul (c a : K) (p : K[X]) :
    wilsonDeriv c (C a * p) = C a * wilsonDeriv c p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem wilsonAvg_C_mul (c a : K) (p : K[X]) :
    wilsonAvg c (C a * p) = C a * wilsonAvg c p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem wilsonDeriv_C_mul_iterate (c a : K) (p : K[X]) (m : ℕ) :
    (wilsonDeriv c)^[m] (C a * p) = C a * (wilsonDeriv c)^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih, wilsonDeriv_C_mul]

theorem wilsonDeriv_add_iterate (c : K) (f g : K[X]) (m : ℕ) :
    (wilsonDeriv c)^[m] (f + g) = (wilsonDeriv c)^[m] f + (wilsonDeriv c)^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

theorem wilsonDeriv_sub_iterate (c : K) (f g : K[X]) (m : ℕ) :
    (wilsonDeriv c)^[m] (f - g) = (wilsonDeriv c)^[m] f - (wilsonDeriv c)^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih]

theorem wilsonDeriv_zero_eq_derivative (p : K[X]) :
    wilsonDeriv (0 : K) p = p.derivative := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, wilsonDeriv_C_mul, wilsonDeriv_X_pow, derivative_C_mul,
        derivative_X_pow]
      rcases n with _ | n
      · simp
      · rw [Finset.sum_eq_single 0]
        · simp [Nat.choose_one_right]
        · intro j _ hj0
          have hpow : (C (0 : K) * X) ^ j = 0 := by
            rw [map_zero, zero_mul, zero_pow hj0]
          rw [hpow, mul_zero]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range]; omega

theorem wilsonAvg_zero_eq_id (p : K[X]) : wilsonAvg (0 : K) p = p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, wilsonAvg_C_mul, wilsonAvg_X_pow]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        have hpow : (C (0 : K) * X) ^ j = 0 := by
          rw [map_zero, zero_mul, zero_pow hj0]
        rw [hpow, mul_zero]
      · intro h0; exfalso; apply h0; rw [Finset.mem_range]; omega

theorem map_wilsonDeriv {L : Type*} [Field L] (φ : K →+* L) (c : K) (p : K[X]) :
    (wilsonDeriv c p).map φ = wilsonDeriv (φ c) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, Polynomial.map_add, hf, hg]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, wilsonDeriv_C_mul]
      simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
      rw [wilsonDeriv_C_mul, wilsonDeriv_X_pow, wilsonDeriv_X_pow, Polynomial.map_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_div₀, map_ofNat]

theorem map_wilsonAvg {L : Type*} [Field L] (φ : K →+* L) (c : K) (p : K[X]) :
    (wilsonAvg c p).map φ = wilsonAvg (φ c) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, Polynomial.map_add, hf, hg]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, wilsonAvg_C_mul]
      simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
      rw [wilsonAvg_C_mul, wilsonAvg_X_pow, wilsonAvg_X_pow, Polynomial.map_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_div₀, map_ofNat]

private lemma natDegree_wilsonDeriv_term_le (c : K) {n j : ℕ} (hj : 2 * j + 1 ≤ n) :
    (C ((Nat.choose n (2 * j + 1) : K)) * (X + C (c / 4)) ^ (n - 1 - 2 * j) *
      (C c * X) ^ j).natDegree ≤ n - 1 - j := by
  have h1 : ((X + C (c / 4)) ^ (n - 1 - 2 * j)).natDegree ≤ n - 1 - 2 * j :=
    (natDegree_pow_le).trans (by rw [natDegree_X_add_C, mul_one])
  have h2 : ((C c * X) ^ j).natDegree ≤ j :=
    (natDegree_pow_le).trans
      ((Nat.mul_le_mul_left j ((natDegree_C_mul_le c X).trans natDegree_X_le)).trans
        (Nat.le_of_eq (mul_one j)))
  have h3 : (C ((Nat.choose n (2 * j + 1) : K)) *
      (X + C (c / 4)) ^ (n - 1 - 2 * j)).natDegree ≤ n - 1 - 2 * j :=
    (natDegree_C_mul_le _ _).trans h1
  exact (natDegree_mul_le).trans ((Nat.add_le_add h3 h2).trans (by omega))

private lemma natDegree_wilsonAvg_term_le (c : K) {n j : ℕ} (hj : 2 * j ≤ n) :
    (C ((Nat.choose n (2 * j) : K)) * (X + C (c / 4)) ^ (n - 2 * j) *
      (C c * X) ^ j).natDegree ≤ n - j := by
  have h1 : ((X + C (c / 4)) ^ (n - 2 * j)).natDegree ≤ n - 2 * j :=
    (natDegree_pow_le).trans (by rw [natDegree_X_add_C, mul_one])
  have h2 : ((C c * X) ^ j).natDegree ≤ j :=
    (natDegree_pow_le).trans
      ((Nat.mul_le_mul_left j ((natDegree_C_mul_le c X).trans natDegree_X_le)).trans
        (Nat.le_of_eq (mul_one j)))
  have h3 : (C ((Nat.choose n (2 * j) : K)) * (X + C (c / 4)) ^ (n - 2 * j)).natDegree ≤
      n - 2 * j :=
    (natDegree_C_mul_le _ _).trans h1
  exact (natDegree_mul_le).trans ((Nat.add_le_add h3 h2).trans (by omega))

theorem natDegree_wilsonDeriv_le (c : K) (p : K[X]) :
    (wilsonDeriv c p).natDegree ≤ p.natDegree - 1 := by
  classical
  change (∑ n ∈ p.support, C (p.coeff n) * _).natDegree ≤ _
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun n hn ↦ ?_)
  have hn_le : n ≤ p.natDegree := le_natDegree_of_mem_supp n hn
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_))
  rw [Finset.mem_range] at hj
  exact (natDegree_wilsonDeriv_term_le c (by omega)).trans (by omega)

theorem natDegree_wilsonAvg_le (c : K) (p : K[X]) :
    (wilsonAvg c p).natDegree ≤ p.natDegree := by
  classical
  change (∑ n ∈ p.support, C (p.coeff n) * _).natDegree ≤ _
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun n hn ↦ ?_)
  have hn_le : n ≤ p.natDegree := le_natDegree_of_mem_supp n hn
  refine (natDegree_C_mul_le _ _).trans ((natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_))
  rw [Finset.mem_range] at hj
  exact (natDegree_wilsonAvg_term_le c (by omega)).trans (by omega)

theorem coeff_wilsonDeriv_top [CharZero K] (c : K) {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (wilsonDeriv c p).coeff (n - 1) = (n : K) * p.coeff n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hdeg0 : p.natDegree = 0 := by omega
    obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hdeg0
    simp
  change (∑ m ∈ p.support, C (p.coeff m) * _).coeff (n - 1) = _
  rw [finsetSum_coeff]
  have hterm : ∀ m ∈ p.support, (C (p.coeff m) *
      ∑ j ∈ Finset.range ((m + 1) / 2), C ((Nat.choose m (2 * j + 1) : K)) *
        (X + C (c / 4)) ^ (m - 1 - 2 * j) * (C c * X) ^ j).coeff (n - 1) =
      if m = n then (n : K) * p.coeff n else 0 := by
    intro m hm
    have hm_le : m ≤ n := (le_natDegree_of_mem_supp m hm).trans hp
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, coeff_C_mul, finsetSum_coeff]
      rw [Finset.sum_eq_single 0]
      · simp only [mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero,
          mul_one, coeff_C_mul]
        have hmon : ((X + C (c / 4)) ^ (m - 1)).Monic := (monic_X_add_C _).pow (m - 1)
        have hdeg : ((X + C (c / 4)) ^ (m - 1)).natDegree = m - 1 := by
          rw [natDegree_pow, natDegree_X_add_C, mul_one]
        have hcoeff : ((X + C (c / 4)) ^ (m - 1)).coeff (m - 1) = 1 := by
          nth_rw 2 [← hdeg]; exact hmon.coeff_natDegree
        rw [hcoeff, mul_one, mul_comm]
      · intro j hj hj0
        rw [Finset.mem_range] at hj
        have hj_deg : (C ((Nat.choose m (2 * j + 1) : K)) *
            (X + C (c / 4)) ^ (m - 1 - 2 * j) * (C c * X) ^ j).natDegree < m - 1 :=
          (natDegree_wilsonDeriv_term_le c (by omega)).trans_lt (by omega)
        exact coeff_eq_zero_of_natDegree_lt hj_deg
      · intro h0; exfalso; apply h0; rw [Finset.mem_range]; omega
    · simp only [hmn, ↓reduceIte]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · have hdeg_m : (C (p.coeff m) * ∑ j ∈ Finset.range ((m + 1) / 2),
            C ((Nat.choose m (2 * j + 1) : K)) *
              (X + C (c / 4)) ^ (m - 1 - 2 * j) * (C c * X) ^ j).natDegree < n - 1 := by
          refine (natDegree_C_mul_le _ _).trans_lt ?_
          have hpos : (⊥ : ℕ) < n - 1 := by change 0 < n - 1; omega
          refine (natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hpos).mpr fun j hj ↦ ?_)
          rw [Finset.mem_range] at hj
          exact (natDegree_wilsonDeriv_term_le c (by omega)).trans_lt (by omega)
        exact coeff_eq_zero_of_natDegree_lt hdeg_m
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hn_mem : n ∈ p.support
  · simp [hn_mem]
  · simp [hn_mem, notMem_support_iff.mp hn_mem]

theorem coeff_wilsonAvg_top (c : K) {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (wilsonAvg c p).coeff n = p.coeff n := by
  classical
  change (∑ m ∈ p.support, C (p.coeff m) * _).coeff n = _
  rw [finsetSum_coeff]
  have hterm : ∀ m ∈ p.support, (C (p.coeff m) *
      ∑ j ∈ Finset.range (m / 2 + 1), C ((Nat.choose m (2 * j) : K)) *
        (X + C (c / 4)) ^ (m - 2 * j) * (C c * X) ^ j).coeff n =
      if m = n then p.coeff n else 0 := by
    intro m hm
    have hm_le : m ≤ n := (le_natDegree_of_mem_supp m hm).trans hp
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, coeff_C_mul, finsetSum_coeff]
      rw [Finset.sum_eq_single 0]
      · simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, map_one, one_mul,
          Nat.sub_zero, pow_zero, mul_one]
        have hmon : ((X + C (c / 4)) ^ m).Monic := (monic_X_add_C _).pow m
        have hdeg : ((X + C (c / 4)) ^ m).natDegree = m := by
          rw [natDegree_pow, natDegree_X_add_C, mul_one]
        have hcoeff : ((X + C (c / 4)) ^ m).coeff m = 1 := by
          nth_rw 2 [← hdeg]; exact hmon.coeff_natDegree
        rw [hcoeff, mul_one]
      · intro j hj hj0
        rw [Finset.mem_range] at hj
        have hj_deg : (C ((Nat.choose m (2 * j) : K)) *
            (X + C (c / 4)) ^ (m - 2 * j) * (C c * X) ^ j).natDegree < m :=
          (natDegree_wilsonAvg_term_le c (by omega)).trans_lt (by omega)
        exact coeff_eq_zero_of_natDegree_lt hj_deg
      · intro h0; exfalso; apply h0; rw [Finset.mem_range]; omega
    · simp only [hmn, ↓reduceIte]
      have hdeg_m : (C (p.coeff m) * ∑ j ∈ Finset.range (m / 2 + 1),
          C ((Nat.choose m (2 * j) : K)) *
            (X + C (c / 4)) ^ (m - 2 * j) * (C c * X) ^ j).natDegree < n := by
        refine (natDegree_C_mul_le _ _).trans_lt ?_
        have hpos : (⊥ : ℕ) < n := by change 0 < n; omega
        refine (natDegree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hpos).mpr fun j hj ↦ ?_)
        rw [Finset.mem_range] at hj
        exact (natDegree_wilsonAvg_term_le c (by omega)).trans_lt (by omega)
      exact coeff_eq_zero_of_natDegree_lt hdeg_m
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hn_mem : n ∈ p.support
  · simp [hn_mem]
  · simp [hn_mem, notMem_support_iff.mp hn_mem]

theorem natDegree_wilsonDeriv [CharZero K] (c : K) {p : K[X]} (hp : 1 ≤ p.natDegree) :
    (wilsonDeriv c p).natDegree = p.natDegree - 1 ∧
      (wilsonDeriv c p).leadingCoeff = (p.natDegree : K) * p.leadingCoeff := by
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hp; omega
  have hle := natDegree_wilsonDeriv_le c p
  have hc := coeff_wilsonDeriv_top c (le_refl p.natDegree)
  have hne : (wilsonDeriv c p).coeff (p.natDegree - 1) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hp0)
  have hge : p.natDegree - 1 ≤ (wilsonDeriv c p).natDegree := le_natDegree_of_ne_zero hne
  have hdeg : (wilsonDeriv c p).natDegree = p.natDegree - 1 := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, hc, ← leadingCoeff]

theorem natDegree_wilsonAvg (c : K) {p : K[X]} (hp : p ≠ 0) :
    (wilsonAvg c p).natDegree = p.natDegree ∧
      (wilsonAvg c p).leadingCoeff = p.leadingCoeff := by
  have hle := natDegree_wilsonAvg_le c p
  have hc := coeff_wilsonAvg_top c (le_refl p.natDegree)
  have hne : (wilsonAvg c p).coeff p.natDegree ≠ 0 := by
    rw [hc]; exact leadingCoeff_ne_zero.mpr hp
  have hge : p.natDegree ≤ (wilsonAvg c p).natDegree := le_natDegree_of_ne_zero hne
  have hdeg : (wilsonAvg c p).natDegree = p.natDegree := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, hc, ← leadingCoeff]

theorem wilsonDeriv_ne_zero [CharZero K] (c : K) {p : K[X]} (hp : 1 ≤ p.natDegree) :
    wilsonDeriv c p ≠ 0 := by
  have h := natDegree_wilsonDeriv c hp
  intro h0
  rw [h0, leadingCoeff_zero] at h
  have hp0 : p ≠ 0 := by intro h'; rw [h', natDegree_zero] at hp; omega
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (leadingCoeff_ne_zero.mpr hp0) h.2.symm

theorem wilsonDeriv_iterate_eq_zero_imp_deg_lt [CharZero K] (c : K) :
    ∀ (m : ℕ) {p : K[X]}, (wilsonDeriv c)^[m] p = 0 → p = 0 ∨ p.natDegree < m
  | 0, p, h => Or.inl h
  | m + 1, p, h => by
      by_cases hp0 : p = 0
      · exact Or.inl hp0
      · by_cases hp1 : 1 ≤ p.natDegree
        · rw [Function.iterate_succ_apply] at h
          rcases wilsonDeriv_iterate_eq_zero_imp_deg_lt c m h with hD0 | hDlt
          · exact False.elim (wilsonDeriv_ne_zero c hp1 hD0)
          · right
            have hdg := (natDegree_wilsonDeriv c hp1).1
            omega
        · right; omega

end WilsonOperator

section WilsonIdentities

variable {K : Type*} [Field K] [CharZero K]

private lemma eq_zero_of_eval_sq_cofinite {L : Type*} [Field L] [Infinite L] (S : Finset L)
    {p : L[X]} (hp : ∀ s : L, s ∉ S → p.eval (s ^ 2) = 0) : p = 0 := by
  classical
  by_contra hp0
  let q : L[X] := p.comp (X ^ 2)
  have hq0 : q ≠ 0 := by
    intro h
    have hd : q.natDegree = p.natDegree * 2 := by
      rw [← natDegree_X_pow (R := L) 2]; exact natDegree_comp
    rw [h, natDegree_zero] at hd
    have hp_deg0 : p.natDegree = 0 := by omega
    obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hp_deg0
    have ha : a ≠ 0 := fun ha0 ↦ hp0 (by rw [ha0, map_zero])
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset S
    have := hp s hs
    simp [ha] at this
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (q.roots.toFinset ∪ S)
  rw [Finset.mem_union, not_or, Multiset.mem_toFinset, mem_roots hq0] at hs
  exact hs.1 (by simpa [q, eval_comp] using hp s hs.2)

private lemma eval_wilsonDeriv_sq {L : Type*} [Field L] [CharZero L] (δ : L) (hδ : δ ≠ 0)
    (p : L[X]) {s : L} (hs : s ≠ 0) :
    (wilsonDeriv (δ ^ 2) p).eval (s ^ 2) =
      (p.eval ((s + δ / 2) ^ 2) - p.eval ((s - δ / 2) ^ 2)) / (2 * δ * s) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
      simp only [map_add, eval_add, hf, hg]
      ring
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, wilsonDeriv_C_mul, wilsonDeriv_X_pow]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      have h2ds : 2 * δ * s ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hδ) hs
      apply eq_div_of_mul_eq h2ds
      let u : L := s ^ 2 + δ ^ 2 / 4
      let v : L := δ * s
      have hp1 : (s + δ / 2) ^ 2 = u + v := by dsimp [u, v]; ring
      have hp2 : (s - δ / 2) ^ 2 = u - v := by dsimp [u, v]; ring
      rw [hp1, hp2]
      have hbin1 : (u + v) ^ n = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : L) * u ^ (n - k) * v ^ k := by
        rw [add_comm u v, add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hbin2 : (u - v) ^ n = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : L) * u ^ (n - k) * (-v) ^ k := by
        rw [sub_eq_add_neg, add_comm u (-v), add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hsub : (u + v) ^ n - (u - v) ^ n = ∑ k ∈ Finset.range (n + 1),
          if k % 2 = 1 then 2 * (Nat.choose n k : L) * u ^ (n - k) * v ^ k else 0 := by
        rw [hbin1, hbin2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · have hmod : (2 * j) % 2 ≠ 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), pow_mul v 2 j, pow_mul (-v) 2 j,
            neg_sq, sub_self]
        · have hmod : (2 * j + 1) % 2 = 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), neg_pow, Odd.neg_one_pow ⟨j, rfl⟩]
          ring
      have hsum_odd : (∑ k ∈ Finset.range (n + 1),
            if k % 2 = 1 then 2 * (Nat.choose n k : L) * u ^ (n - k) * v ^ k else 0) =
          ∑ j ∈ Finset.range ((n + 1) / 2),
            2 * (Nat.choose n (2 * j + 1) : L) * u ^ (n - 1 - 2 * j) * v ^ (2 * j + 1) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ ↦ k / 2) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h
          rw [Finset.mem_filter] at hk₁ hk₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
            by omega⟩
        · intro k hk
          rw [Finset.mem_filter] at hk
          have hk_eq : 2 * (k / 2) + 1 = k := by omega
          rw [hk_eq, show n - k = n - 1 - 2 * (k / 2) by omega]
      rw [← mul_sub, hsub, hsum_odd, Finset.mul_sum, eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [u, v]
      rw [show δ ^ 2 * s ^ 2 = (δ * s) ^ 2 by ring, ← pow_mul, mul_comm 2 j, pow_succ]
      ring

private lemma eval_wilsonAvg_sq {L : Type*} [Field L] [CharZero L] (δ : L) (p : L[X]) (s : L) :
    (wilsonAvg (δ ^ 2) p).eval (s ^ 2) =
      (p.eval ((s + δ / 2) ^ 2) + p.eval ((s - δ / 2) ^ 2)) / 2 := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
      simp only [map_add, eval_add, hf, hg]
      ring
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, wilsonAvg_C_mul, wilsonAvg_X_pow]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      apply eq_div_of_mul_eq (two_ne_zero : (2 : L) ≠ 0)
      let u : L := s ^ 2 + δ ^ 2 / 4
      let v : L := δ * s
      have hp1 : (s + δ / 2) ^ 2 = u + v := by dsimp [u, v]; ring
      have hp2 : (s - δ / 2) ^ 2 = u - v := by dsimp [u, v]; ring
      rw [hp1, hp2]
      have hbin1 : (u + v) ^ n = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : L) * u ^ (n - k) * v ^ k := by
        rw [add_comm u v, add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hbin2 : (u - v) ^ n = ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : L) * u ^ (n - k) * (-v) ^ k := by
        rw [sub_eq_add_neg, add_comm u (-v), add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hadd : (u + v) ^ n + (u - v) ^ n = ∑ k ∈ Finset.range (n + 1),
          if k % 2 = 0 then 2 * (Nat.choose n k : L) * u ^ (n - k) * v ^ k else 0 := by
        rw [hbin1, hbin2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
        · have hmod : (2 * j) % 2 = 0 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), pow_mul v 2 j, pow_mul (-v) 2 j,
            neg_sq]
          ring
        · have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), neg_pow, Odd.neg_one_pow ⟨j, rfl⟩]
          ring
      have hsum_even : (∑ k ∈ Finset.range (n + 1),
            if k % 2 = 0 then 2 * (Nat.choose n k : L) * u ^ (n - k) * v ^ k else 0) =
          ∑ j ∈ Finset.range (n / 2 + 1),
            2 * (Nat.choose n (2 * j) : L) * u ^ (n - 2 * j) * v ^ (2 * j) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun k _ ↦ k / 2) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h
          rw [Finset.mem_filter] at hk₁ hk₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
            by omega⟩
        · intro k hk
          rw [Finset.mem_filter] at hk
          have hk_eq : 2 * (k / 2) = k := by omega
          rw [hk_eq]
      rw [← mul_add, hadd, hsum_even, Finset.mul_sum, eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [u, v]
      rw [show δ ^ 2 * s ^ 2 = (δ * s) ^ 2 by ring, ← pow_mul, mul_comm 2 j]
      ring

private lemma wilson_algebraicClosure_lift (c : K) {p q : K[X]}
    (h : ∀ [CharZero (AlgebraicClosure K)] [Infinite (AlgebraicClosure K)]
      (δ : AlgebraicClosure K), δ ≠ 0 →
      δ ^ 2 = algebraMap K (AlgebraicClosure K) c →
      p.map (algebraMap K (AlgebraicClosure K)) = q.map (algebraMap K (AlgebraicClosure K)))
    (h0 : c = 0 → p = q) : p = q := by
  by_cases hc : c = 0
  · exact h0 hc
  · let φ := algebraMap K (AlgebraicClosure K)
    have : CharZero (AlgebraicClosure K) := charZero_of_injective_algebraMap φ.injective
    have : Infinite (AlgebraicClosure K) :=
      Infinite.of_injective (Nat.cast : ℕ → AlgebraicClosure K) Nat.cast_injective
    obtain ⟨δ, hδsq⟩ := IsAlgClosed.isSquare (φ c)
    have hδ : δ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hδsq
      exact hc (φ.injective (hδsq.trans (map_zero φ).symm))
    exact map_injective φ φ.injective (h δ hδ (by simpa [sq] using hδsq.symm))

/-- Product rule for `wilsonDeriv c`: `D_c(f * g) = D_c f * S_c g + S_c f * D_c g`. -/
theorem wilsonDeriv_mul (c : K) (f g : K[X]) :
    wilsonDeriv c (f * g) = wilsonDeriv c f * wilsonAvg c g + wilsonAvg c f * wilsonDeriv c g := by
  apply wilson_algebraicClosure_lift c
  · intro _ _ δ hδ hδsq
    simp only [Polynomial.map_add, Polynomial.map_mul, map_wilsonDeriv, map_wilsonAvg, ← hδsq]
    classical
    refine sub_eq_zero.mp (eq_zero_of_eval_sq_cofinite ({0} : Finset (AlgebraicClosure K))
      fun s hs ↦ ?_)
    have hs0 : s ≠ 0 := by simpa using hs
    simp only [eval_sub, eval_add, eval_mul, eval_wilsonDeriv_sq δ hδ _ hs0, eval_wilsonAvg_sq]
    field_simp [two_ne_zero, hδ, hs0]
    ring
  · rintro rfl
    simp [wilsonDeriv_zero_eq_derivative, wilsonAvg_zero_eq_id, derivative_mul, add_comm]

/-- Product rule for `wilsonAvg c`: `S_c(f * g) = S_c f * S_c g + c * X * D_c f * D_c g`. -/
theorem wilsonAvg_mul (c : K) (f g : K[X]) :
    wilsonAvg c (f * g) =
      wilsonAvg c f * wilsonAvg c g + C c * X * wilsonDeriv c f * wilsonDeriv c g := by
  apply wilson_algebraicClosure_lift c
  · intro _ _ δ hδ hδsq
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, map_wilsonDeriv,
      map_wilsonAvg, ← hδsq]
    classical
    refine sub_eq_zero.mp (eq_zero_of_eval_sq_cofinite ({0} : Finset (AlgebraicClosure K))
      fun s hs ↦ ?_)
    have hs0 : s ≠ 0 := by simpa using hs
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_wilsonDeriv_sq δ hδ _ hs0,
      eval_wilsonAvg_sq]
    field_simp [two_ne_zero, hδ, hs0]
    ring
  · rintro rfl
    simp [wilsonDeriv_zero_eq_derivative, wilsonAvg_zero_eq_id]

/-- Commutator identity: `D_c (S_c p) = S_c (D_c p) + C (c / 2) * D_c^2 p`. -/
theorem wilsonDeriv_wilsonAvg (c : K) (p : K[X]) :
    wilsonDeriv c (wilsonAvg c p) =
      wilsonAvg c (wilsonDeriv c p) + C (c / 2) * (wilsonDeriv c)^[2] p := by
  apply wilson_algebraicClosure_lift c
  · intro _ _ δ hδ hδsq
    let L := AlgebraicClosure K
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_div₀, map_ofNat,
      map_wilsonDeriv, map_wilsonAvg, Function.iterate_succ_apply', Function.iterate_zero_apply,
      ← hδsq]
    classical
    refine sub_eq_zero.mp (eq_zero_of_eval_sq_cofinite ({0, -(δ / 2), δ / 2} : Finset L)
      fun s hs ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases hs with ⟨hs0, hsm, hsp⟩
    have hs_p : s + δ / 2 ≠ 0 := fun h ↦ hsm (eq_neg_of_add_eq_zero_left h)
    have hs_m : s - δ / 2 ≠ 0 := fun h ↦ hsp (sub_eq_zero.mp h)
    have hs2_p : s * 2 + δ ≠ 0 := fun h ↦
      hs_p (mul_left_cancel₀ (two_ne_zero : (2 : L) ≠ 0) (by linear_combination h))
    have hs2_m : s * 2 - δ ≠ 0 := fun h ↦
      hs_m (mul_left_cancel₀ (two_ne_zero : (2 : L) ≠ 0) (by linear_combination h))
    simp only [eval_sub, eval_add, eval_mul, eval_C,
      eval_wilsonDeriv_sq δ hδ _ hs0, eval_wilsonDeriv_sq δ hδ _ hs_p,
      eval_wilsonDeriv_sq δ hδ _ hs_m, eval_wilsonAvg_sq]
    have hadd_p : s + δ / 2 + δ / 2 = s + δ := by ring
    have hsub_p : s + δ / 2 - δ / 2 = s := by ring
    have hadd_m : s - δ / 2 + δ / 2 = s := by ring
    have hsub_m : s - δ / 2 - δ / 2 = s - δ := by ring
    rw [hadd_p, hsub_p, hadd_m, hsub_m]
    field_simp [two_ne_zero, hδ, hs0, hs_p, hs_m, hs2_p, hs2_m]
    ring
  · rintro rfl
    simp [wilsonDeriv_zero_eq_derivative, wilsonAvg_zero_eq_id]

/-- Double-averaging identity: `S_c (S_c p) = p + C (c / 2) * S_c (D_c p) + C c * X * D_c^2 p`. -/
theorem wilsonAvg_wilsonAvg (c : K) (p : K[X]) :
    wilsonAvg c (wilsonAvg c p) =
      p + C (c / 2) * wilsonAvg c (wilsonDeriv c p) + C c * X * (wilsonDeriv c)^[2] p := by
  apply wilson_algebraicClosure_lift c
  · intro _ _ δ hδ hδsq
    let L := AlgebraicClosure K
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, map_div₀, map_ofNat,
      map_wilsonDeriv, map_wilsonAvg, Function.iterate_succ_apply', Function.iterate_zero_apply,
      ← hδsq]
    classical
    refine sub_eq_zero.mp (eq_zero_of_eval_sq_cofinite ({0, -(δ / 2), δ / 2} : Finset L)
      fun s hs ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rcases hs with ⟨hs0, hsm, hsp⟩
    have hs_p : s + δ / 2 ≠ 0 := fun h ↦ hsm (eq_neg_of_add_eq_zero_left h)
    have hs_m : s - δ / 2 ≠ 0 := fun h ↦ hsp (sub_eq_zero.mp h)
    have hs2_p : s * 2 + δ ≠ 0 := fun h ↦
      hs_p (mul_left_cancel₀ (two_ne_zero : (2 : L) ≠ 0) (by linear_combination h))
    have hs2_m : s * 2 - δ ≠ 0 := fun h ↦
      hs_m (mul_left_cancel₀ (two_ne_zero : (2 : L) ≠ 0) (by linear_combination h))
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X,
      eval_wilsonDeriv_sq δ hδ _ hs0, eval_wilsonDeriv_sq δ hδ _ hs_p,
      eval_wilsonDeriv_sq δ hδ _ hs_m, eval_wilsonAvg_sq]
    have hadd_p : s + δ / 2 + δ / 2 = s + δ := by ring
    have hsub_p : s + δ / 2 - δ / 2 = s := by ring
    have hadd_m : s - δ / 2 + δ / 2 = s := by ring
    have hsub_m : s - δ / 2 - δ / 2 = s - δ := by ring
    rw [hadd_p, hsub_p, hadd_m, hsub_m]
    field_simp [two_ne_zero, hδ, hs0, hs_p, hs_m, hs2_p, hs2_m]
    ring
  · rintro rfl
    simp [wilsonDeriv_zero_eq_derivative, wilsonAvg_zero_eq_id]

/-- Iterated commutator identity:
`D_c^[k] (S_c p) = S_c (D_c^[k] p) + C ((k : K) * c / 2) * D_c^[k + 1] p`. -/
theorem wilsonDeriv_iterate_wilsonAvg (c : K) (p : K[X]) :
    ∀ k : ℕ, (wilsonDeriv c)^[k] (wilsonAvg c p) =
      wilsonAvg c ((wilsonDeriv c)^[k] p) +
        C ((k : K) * c / 2) * (wilsonDeriv c)^[k + 1] p
  | 0 => by simp
  | k + 1 => by
      rw [Function.iterate_succ_apply', wilsonDeriv_iterate_wilsonAvg c p k, map_add,
        wilsonDeriv_C_mul, wilsonDeriv_wilsonAvg,
        show (wilsonDeriv c) ((wilsonDeriv c)^[k + 1] p) = (wilsonDeriv c)^[k + 1 + 1] p from
          (Function.iterate_succ_apply' (wilsonDeriv c) (k + 1) p).symm,
        show (wilsonDeriv c) ((wilsonDeriv c)^[k] p) = (wilsonDeriv c)^[k + 1] p from
          (Function.iterate_succ_apply' (wilsonDeriv c) k p).symm,
        show (wilsonDeriv c)^[2] ((wilsonDeriv c)^[k] p) = (wilsonDeriv c)^[k + 2] p by
          rw [← Function.iterate_add_apply]; congr 1; omega,
        show k + 2 = k + 1 + 1 by omega]
      have hc : (((k + 1 : ℕ) : K) * c / 2) = (k : K) * c / 2 + c / 2 := by push_cast; ring
      rw [hc, map_add]
      ring

/-- Iterated `X`-multiplication identity (`k ≥ 1`):
`D_c^[k] (X * p) = C (k : K) * S_c (D_c^[k - 1] p) + (X + C ((k : K)^2 * c / 4)) * D_c^[k] p`. -/
theorem wilsonDeriv_iterate_X_mul (c : K) (p : K[X]) :
    ∀ k : ℕ, 1 ≤ k →
      (wilsonDeriv c)^[k] (X * p) =
        C (k : K) * wilsonAvg c ((wilsonDeriv c)^[k - 1] p) +
          (X + C ((k : K) ^ 2 * c / 4)) * (wilsonDeriv c)^[k] p
  | 0, hk => by omega
  | 1, _ => by
      simp only [Nat.sub_self, Function.iterate_one, Function.iterate_zero_apply, Nat.cast_one,
        map_one, one_mul, one_pow]
      rw [wilsonDeriv_mul, wilsonDeriv_X, wilsonAvg_X, one_mul, add_comm]
  | k + 2, _ => by
      have ih := wilsonDeriv_iterate_X_mul c p (k + 1) (by omega)
      rw [Function.iterate_succ_apply', ih, map_add, wilsonDeriv_C_mul, wilsonDeriv_mul,
        wilsonDeriv_wilsonAvg, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
      have hXc : wilsonDeriv c (X + C (((k + 1 : ℕ) : K) ^ 2 * c / 4)) = 1 := by
        simp [map_add]
      have hSXc : wilsonAvg c (X + C (((k + 1 : ℕ) : K) ^ 2 * c / 4)) =
          X + C (((k + 1 : ℕ) : K) ^ 2 * c / 4 + c / 4) := by
        simp [map_add]; ring
      rw [hXc, hSXc, one_mul,
        show (wilsonDeriv c)^[2] ((wilsonDeriv c)^[k] p) = (wilsonDeriv c)^[k + 2] p by
          rw [← Function.iterate_add_apply]; congr 1; omega,
        show (wilsonDeriv c) ((wilsonDeriv c)^[k] p) = (wilsonDeriv c)^[k + 1] p from
          (Function.iterate_succ_apply' (wilsonDeriv c) k p).symm,
        show (wilsonDeriv c) ((wilsonDeriv c)^[k + 1] p) = (wilsonDeriv c)^[k + 2] p from
          (Function.iterate_succ_apply' (wilsonDeriv c) (k + 1) p).symm]
      have hC1 : C ((k + 2 : ℕ) : K) = C ((k + 1 : ℕ) : K) + 1 := by
        rw [← map_one (C : K →+* K[X]), ← map_add]
        congr 1; push_cast; ring
      have hC2 : C (((k + 2 : ℕ) : K) ^ 2 * c / 4) =
          C (((k + 1 : ℕ) : K) ^ 2 * c / 4 + c / 4) + C ((k + 1 : ℕ) : K) * C (c / 2) := by
        rw [← map_mul, ← map_add]
        congr 1; push_cast; ring
      rw [hC1, hC2]
      ring

end WilsonIdentities

end Papers.arxiv_2202_02637
