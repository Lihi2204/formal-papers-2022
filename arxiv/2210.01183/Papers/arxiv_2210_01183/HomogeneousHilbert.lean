module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, Arian Nadjimzadah, "Notions
   of Tensor Rank", arXiv:2210.01183, https://arxiv.org/abs/2210.01183. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous Ideals, Binomial Polynomials, and Hilbert Filtrations

Elementary binomial-polynomial calculus, discrete integration, homogeneous ideal predicates,
Hilbert functions, and Noetherian homogeneous prime filtrations in `MvPolynomial σ K`.

## Main definitions

* `Papers.arxiv_2210_01183.IsHomogIdeal`: predicate for homogeneous ideals in `MvPolynomial σ K`.
* `Papers.arxiv_2210_01183.hilbertFun`: the Hilbert function
  $t \mapsto \dim_K(S_t / (J \cap S_t))$.

## Main results

* `Papers.arxiv_2210_01183.hilbertFun_exact_seq`: exact-sequence identity for multiplying by a
  homogeneous polynomial.
* `Papers.arxiv_2210_01183.exists_homog_prime_filtration`: finite homogeneous prime filtration
  of any homogeneous ideal in `MvPolynomial σ K`.
-/

public section

namespace Papers.arxiv_2210_01183

/-! ### Part 1: Binomial polynomials, discrete integration, and leading-coefficient positivity -/

section BinomialPolynomials

/-- The rational binomial polynomial $\binom{X + k}{k} \in \mathbb{Q}[X]$. -/
noncomputable def binomPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 =>
    Polynomial.C ((k + 1 : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (k + 1 : ℚ)) * binomPoly k

theorem eval_binomPoly (k t : ℕ) :
    (binomPoly k).eval (t : ℚ) = (Nat.choose (t + k) k : ℚ) := by
  induction k with
  | zero => simp [binomPoly]
  | succ k ih =>
    simp only [binomPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, ih]
    have hch : (t + k + 1) * Nat.choose (t + k) k = Nat.choose (t + k + 1) (k + 1) * (k + 1) := by
      have hgen : ∀ n j : ℕ, (n + 1) * Nat.choose n j = Nat.choose (n + 1) (j + 1) * (j + 1) := by
        intro n
        induction n with
        | zero =>
          intro j
          cases j with
          | zero => simp
          | succ j => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)]
        | succ n ihn =>
          intro j
          cases j with
          | zero => simp
          | succ j =>
            have h0 := Nat.choose_succ_succ n j
            have h1 := ihn (j + 1)
            have h2 := ihn j
            have hstep : (n + 2) * (n.choose j + n.choose (j + 1)) =
                (n + 1) * n.choose j + (n + 1) * n.choose (j + 1) +
                  (n.choose j + n.choose (j + 1)) := by ring
            rw [Nat.choose_succ_succ (n + 1), h0, hstep, h1, h2, ← h0]
            ring
      exact hgen (t + k) k
    have hq : ((t + k + 1 : ℕ) : ℚ) * (Nat.choose (t + k) k : ℚ) =
        (Nat.choose (t + k + 1) (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      exact_mod_cast hch
    have hk : (k + 1 : ℚ) ≠ 0 := by positivity
    push_cast at hq
    have hadd : (t : ℚ) + (k + 1 : ℚ) = (t : ℚ) + (k : ℚ) + 1 := by ring
    rw [hadd, mul_assoc, hq, mul_comm _ ((k : ℚ) + 1), ← mul_assoc, inv_mul_cancel₀ hk, one_mul,
      Nat.add_assoc]

private lemma binomPoly_natDegree_and_leadingCoeff (k : ℕ) :
    (binomPoly k).natDegree = k ∧ (binomPoly k).leadingCoeff = ((k.factorial : ℚ))⁻¹ := by
  induction k with
  | zero => simp [binomPoly]
  | succ k ih =>
    rcases ih with ⟨hdeg, hlc⟩
    have hlin_deg : (Polynomial.X + Polynomial.C (k + 1 : ℚ)).natDegree = 1 :=
      Polynomial.natDegree_X_add_C _
    have hlin_lc : (Polynomial.X + Polynomial.C (k + 1 : ℚ)).leadingCoeff = 1 :=
      (Polynomial.monic_X_add_C _).leadingCoeff
    have hlin_ne : Polynomial.X + Polynomial.C (k + 1 : ℚ) ≠ 0 :=
      (Polynomial.monic_X_add_C _).ne_zero
    have hcinv_ne : ((k + 1 : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
    have hC_ne : Polynomial.C ((k + 1 : ℚ)⁻¹) ≠ 0 := Polynomial.C_ne_zero.mpr hcinv_ne
    have hbk_ne : binomPoly k ≠ 0 := by
      intro h0
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      exact (inv_ne_zero (by positivity : (k.factorial : ℚ) ≠ 0)) hlc.symm
    have hprod_ne : Polynomial.C ((k + 1 : ℚ)⁻¹) * (Polynomial.X + Polynomial.C (k + 1 : ℚ)) ≠ 0 :=
      mul_ne_zero hC_ne hlin_ne
    refine ⟨?_, ?_⟩
    · simp only [binomPoly]
      rw [Polynomial.natDegree_mul hprod_ne hbk_ne, Polynomial.natDegree_mul hC_ne hlin_ne,
        Polynomial.natDegree_C, zero_add, hlin_deg, hdeg]
      omega
    · simp only [binomPoly]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hlin_lc, mul_one, hlc, Nat.factorial_succ]
      push_cast
      rw [mul_inv]

theorem binomPoly_natDegree (k : ℕ) : (binomPoly k).natDegree = k :=
  (binomPoly_natDegree_and_leadingCoeff k).1

theorem binomPoly_leadingCoeff (k : ℕ) :
    (binomPoly k).leadingCoeff = ((k.factorial : ℚ))⁻¹ :=
  (binomPoly_natDegree_and_leadingCoeff k).2

private lemma binomPoly_ne_zero (k : ℕ) : binomPoly k ≠ 0 := by
  intro h0
  have hlc := binomPoly_leadingCoeff k
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  exact (inv_ne_zero (by positivity : (k.factorial : ℚ) ≠ 0)) hlc.symm

private lemma binomPoly_diff (k t : ℕ) :
    (binomPoly (k + 1)).eval ((t + 1 : ℕ) : ℚ) - (binomPoly (k + 1)).eval (t : ℚ) =
      (binomPoly k).eval ((t + 1 : ℕ) : ℚ) := by
  rw [eval_binomPoly, eval_binomPoly, eval_binomPoly]
  have h := Nat.choose_succ_succ (t + k + 1) k
  have h1 : t + 1 + (k + 1) = (t + k + 1) + 1 := by omega
  have h2 : t + 1 + k = t + k + 1 := by omega
  have h3 : t + (k + 1) = t + k + 1 := by omega
  rw [h1, h2, h3, h]
  push_cast
  ring

private lemma leadingCoeff_nonneg_of_eventually_eval_nonneg (P : Polynomial ℚ) (T₀ : ℕ)
    (hP : ∀ t : ℕ, T₀ ≤ t → 0 ≤ P.eval (t : ℚ)) : 0 ≤ P.leadingCoeff := by
  by_cases h0 : P = 0
  · simp [h0]
  by_contra hlt
  push Not at hlt
  set d := P.natDegree
  set c := -P.leadingCoeff
  have hc : 0 < c := by linarith
  by_cases hd : d = 0
  · have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hlc : P.leadingCoeff = P.coeff 0 := by
      rw [Polynomial.leadingCoeff]
      change P.coeff d = P.coeff 0
      rw [hd]
    have hT := hP T₀ le_rfl
    rw [hPeq, Polynomial.eval_C, ← hlc] at hT
    linarith
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    set M : ℚ := ∑ i ∈ Finset.range d, |P.coeff i|
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    obtain ⟨t, ht⟩ := exists_nat_gt (max (T₀ : ℚ) (max 1 (M / c + 1)))
    have htT : T₀ ≤ t := by
      have : (T₀ : ℚ) < t := lt_of_le_of_lt (le_max_left _ _) ht
      exact_mod_cast this.le
    have ht1 : (1 : ℚ) ≤ t := le_of_lt (lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
    have htM : M / c < t := by
      have : M / c + 1 < t := lt_of_le_of_lt
        (le_trans (le_max_right _ _) (le_max_right _ _)) ht
      linarith
    have heval : P.eval (t : ℚ) =
        P.leadingCoeff * (t : ℚ) ^ d + ∑ i ∈ Finset.range d, P.coeff i * (t : ℚ) ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have hlow : ∑ i ∈ Finset.range d, P.coeff i * (t : ℚ) ^ i ≤ M * (t : ℚ) ^ (d - 1) := by
      calc ∑ i ∈ Finset.range d, P.coeff i * (t : ℚ) ^ i
          ≤ ∑ i ∈ Finset.range d, |P.coeff i| * (t : ℚ) ^ (d - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' : i ≤ d - 1 := by
              have := Finset.mem_range.mp hi; omega
            have h1 : P.coeff i * (t : ℚ) ^ i ≤ |P.coeff i| * (t : ℚ) ^ i :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
            have h2 : |P.coeff i| * (t : ℚ) ^ i ≤ |P.coeff i| * (t : ℚ) ^ (d - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hi') (abs_nonneg _)
            exact h1.trans h2
        _ = M * (t : ℚ) ^ (d - 1) := (Finset.sum_mul ..).symm
    have hlt_zero : P.eval (t : ℚ) < 0 := by
      rw [heval]
      have hMc : M < c * (t : ℚ) := by linarith [(div_lt_iff₀ hc).mp htM]
      have hpow_pos : (0 : ℚ) < (t : ℚ) ^ (d - 1) := by positivity
      have h1 : M * (t : ℚ) ^ (d - 1) < c * (t : ℚ) * (t : ℚ) ^ (d - 1) :=
        mul_lt_mul_of_pos_right hMc hpow_pos
      have hpow : (t : ℚ) * (t : ℚ) ^ (d - 1) = (t : ℚ) ^ d := by
        rw [← pow_succ', Nat.sub_add_cancel hd_pos]
      have h2 : c * (t : ℚ) * (t : ℚ) ^ (d - 1) = -P.leadingCoeff * (t : ℚ) ^ d := by
        rw [mul_assoc, hpow]
      linarith
    linarith [hP t htT]

theorem coeff_nonneg_of_natDegree_le_of_eventually_nonneg (P : Polynomial ℚ) (k T₀ : ℕ)
    (hdeg : P.natDegree ≤ k) (hP : ∀ t : ℕ, T₀ ≤ t → 0 ≤ P.eval (t : ℚ)) :
    0 ≤ P.coeff k := by
  by_cases h : P.natDegree = k
  · rw [← h]; exact leadingCoeff_nonneg_of_eventually_eval_nonneg P T₀ hP
  · have hlt : P.natDegree < k := lt_of_le_of_ne hdeg h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

theorem polynomial_eq_of_eventually_eval_eq (P Q : Polynomial ℚ) (T₀ : ℕ)
    (h : ∀ t : ℕ, T₀ ≤ t → P.eval (t : ℚ) = Q.eval (t : ℚ)) : P = Q := by
  apply sub_eq_zero.mp
  by_contra hne
  set D := P - Q
  have hsub : (Finset.range (D.natDegree + 1)).image (fun i : ℕ ↦ ((T₀ + i : ℕ) : ℚ)) ⊆
      D.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h (T₀ + i) (Nat.le_add_right _ _), sub_self]
  have hcard1 : ((Finset.range (D.natDegree + 1)).image
      (fun i : ℕ ↦ ((T₀ + i : ℕ) : ℚ))).card = D.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
      have : T₀ + a = T₀ + b := by exact_mod_cast hab
      omega), Finset.card_range]
  have hcard2 : D.roots.toFinset.card ≤ D.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' D)
  have hle := Finset.card_le_card hsub
  omega

private lemma exists_binomPoly_expansion (m : ℕ) :
    ∀ Q : Polynomial ℚ, Q.natDegree ≤ m →
      ∃ a : ℕ → ℚ, Q = ∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * binomPoly j := by
  induction m with
  | zero =>
    intro Q hQ
    refine ⟨fun _ ↦ Q.coeff 0, ?_⟩
    rw [Finset.sum_range_one, binomPoly, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)
  | succ m ih =>
    intro Q hQ
    set c : ℚ := Q.coeff (m + 1) * ((m + 1).factorial : ℚ)
    set R : Polynomial ℚ := Q - Polynomial.C c * binomPoly (m + 1)
    have hR_deg : R.natDegree ≤ m := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      have hn' : m + 1 ≤ n := hn
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hne : n = m + 1
      · subst hne
        have hlc := binomPoly_leadingCoeff (m + 1)
        rw [Polynomial.leadingCoeff, binomPoly_natDegree] at hlc
        rw [hlc]
        have hf : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
        simp only [c]
        field_simp [hf]
        ring
      · have hgt : m + 1 < n := lt_of_le_of_ne hn' (Ne.symm hne)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [binomPoly_natDegree]; exact hgt),
          mul_zero, sub_zero]
    obtain ⟨a, ha⟩ := ih R hR_deg
    refine ⟨fun j ↦ if j = m + 1 then c else a j, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (if j = m + 1 then c else a j) * binomPoly j = R := by
      rw [ha]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≠ m + 1 := by have := Finset.mem_range.mp hj; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj']
    rw [hsum]
    simp only [R]
    ring

theorem discrete_integrate_hilbert (f : ℕ → ℕ) (T₀ m : ℕ) (Q : Polynomial ℚ)
    (hQ_deg : Q.natDegree = m) (hQ_ne : Q ≠ 0)
    (hdiff : ∀ t : ℕ, T₀ ≤ t → (f (t + 1) : ℚ) - (f t : ℚ) = Q.eval ((t + 1 : ℕ) : ℚ)) :
    ∃ P : Polynomial ℚ, P.natDegree = m + 1 ∧
      P.leadingCoeff = Q.leadingCoeff / (m + 1 : ℚ) ∧
      ∀ t : ℕ, T₀ ≤ t → (f t : ℚ) = P.eval (t : ℚ) := by
  obtain ⟨a, ha⟩ := exists_binomPoly_expansion m Q hQ_deg.le
  set P₀ : Polynomial ℚ :=
    ∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * binomPoly (j + 1)
  set P : Polynomial ℚ := Polynomial.C ((f T₀ : ℚ) - P₀.eval (T₀ : ℚ)) + P₀
  have ham : a m = Q.leadingCoeff * (m.factorial : ℚ) := by
    have hcoeff : Q.coeff m = a m * ((m.factorial : ℚ))⁻¹ := by
      rw [ha, show (∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * binomPoly j).coeff m =
        ∑ j ∈ Finset.range (m + 1), (Polynomial.C (a j) * binomPoly j).coeff m from
          map_sum (Polynomial.lcoeff ℚ m) _ _, Finset.sum_range_succ]
      have hlow : ∑ j ∈ Finset.range m, (Polynomial.C (a j) * binomPoly j).coeff m = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [binomPoly_natDegree]; exact Finset.mem_range.mp hj), mul_zero]
      rw [hlow, zero_add, Polynomial.coeff_C_mul]
      have hlc := binomPoly_leadingCoeff m
      rw [Polynomial.leadingCoeff, binomPoly_natDegree] at hlc
      rw [hlc]
    rw [Polynomial.leadingCoeff, hQ_deg, hcoeff]
    have hf : (m.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hf]
  have ham_ne : a m ≠ 0 := by
    rw [ham]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) (by positivity)
  have hP_deg_le : P.natDegree ≤ m + 1 := by
    refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
    refine (Polynomial.natDegree_sum_le ..).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [binomPoly_natDegree]; omega)
  have hP_coeff : P.coeff (m + 1) = Q.leadingCoeff / (m + 1 : ℚ) := by
    simp only [P, P₀, Polynomial.coeff_add, Polynomial.coeff_C, Nat.succ_ne_zero, ↓reduceIte,
      zero_add]
    rw [show (∑ j ∈ Finset.range (m + 1), Polynomial.C (a j) * binomPoly (j + 1)).coeff (m + 1) =
        ∑ j ∈ Finset.range (m + 1), (Polynomial.C (a j) * binomPoly (j + 1)).coeff (m + 1) from
          map_sum (Polynomial.lcoeff ℚ (m + 1)) _ _, Finset.sum_range_succ]
    have hlow : ∑ j ∈ Finset.range m,
        (Polynomial.C (a j) * binomPoly (j + 1)).coeff (m + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [binomPoly_natDegree]; have := Finset.mem_range.mp hj; omega), mul_zero]
    rw [hlow, zero_add, Polynomial.coeff_C_mul]
    have hlc := binomPoly_leadingCoeff (m + 1)
    rw [Polynomial.leadingCoeff, binomPoly_natDegree] at hlc
    rw [hlc, ham, Nat.factorial_succ]
    push_cast
    have hf : (m.factorial : ℚ) ≠ 0 := by positivity
    have hm1 : (m + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hf, hm1]
  have hP_coeff_ne : P.coeff (m + 1) ≠ 0 := by
    rw [hP_coeff]
    exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne) (by positivity)
  have hP_deg : P.natDegree = m + 1 :=
    le_antisymm hP_deg_le (Polynomial.le_natDegree_of_ne_zero hP_coeff_ne)
  have hP_lc : P.leadingCoeff = Q.leadingCoeff / (m + 1 : ℚ) := by
    rw [Polynomial.leadingCoeff, hP_deg, hP_coeff]
  have hP_eval : ∀ t : ℕ, T₀ ≤ t → (f t : ℚ) = P.eval (t : ℚ) := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction k with
    | zero => simp [P]
    | succ k ih =>
      have hstep := hdiff (T₀ + k) (Nat.le_add_right _ _)
      have hPstep : P.eval ((T₀ + k + 1 : ℕ) : ℚ) - P.eval ((T₀ + k : ℕ) : ℚ) =
          Q.eval ((T₀ + k + 1 : ℕ) : ℚ) := by
        have hev_sum (x : ℚ) (g : ℕ → Polynomial ℚ) :
            (∑ j ∈ Finset.range (m + 1), g j).eval x = ∑ j ∈ Finset.range (m + 1), (g j).eval x :=
          map_sum (Polynomial.evalRingHom x) g _
        simp only [P, Polynomial.eval_add, Polynomial.eval_C, add_sub_add_left_eq_sub, P₀, ha,
          hev_sum, Polynomial.eval_mul, ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [binomPoly_diff]
      have h1 := ih (Nat.le_add_right _ _)
      have hadd : T₀ + (k + 1) = T₀ + k + 1 := by omega
      rw [hadd]
      linarith
  exact ⟨P, hP_deg, hP_lc, hP_eval⟩

theorem comp_X_sub_C_natDegree_and_leadingCoeff (P : Polynomial ℚ) (c : ℚ) :
    (P.comp (Polynomial.X - Polynomial.C c)).natDegree = P.natDegree ∧
      (P.comp (Polynomial.X - Polynomial.C c)).leadingCoeff = P.leadingCoeff := by
  have hq_deg : (Polynomial.X - Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_sub_C c
  have hq_monic : (Polynomial.X - Polynomial.C c).Monic := Polynomial.monic_X_sub_C c
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_comp, hq_deg, mul_one]
  · by_cases h0 : P = 0
    · simp [h0]
    · rw [Polynomial.leadingCoeff_comp (by rw [hq_deg]; decide), hq_monic.leadingCoeff, one_pow,
        mul_one]

theorem sub_comp_X_sub_C_degree_and_coeff (P : Polynomial ℚ) (k : ℕ) (d : ℚ)
    (hdeg : P.natDegree = k + 1) :
    (P - P.comp (Polynomial.X - Polynomial.C d)).natDegree ≤ k ∧
      (P - P.comp (Polynomial.X - Polynomial.C d)).coeff k =
        P.leadingCoeff * ((k + 1 : ℚ) * d) := by
  have hmono : ∀ n : ℕ,
      ((Polynomial.X : Polynomial ℚ) ^ n - (Polynomial.X - Polynomial.C d) ^ n).natDegree ≤
        n - 1 ∧
      ∀ j : ℕ, n = j + 1 →
        ((Polynomial.X : Polynomial ℚ) ^ n - (Polynomial.X - Polynomial.C d) ^ n).coeff j =
          ((j + 1 : ℚ) * d) := by
    intro n
    have hexp : (Polynomial.X - Polynomial.C d) ^ n =
        ∑ i ∈ Finset.range (n + 1),
          Polynomial.C ((-(d)) ^ (n - i) * (Nat.choose n i : ℚ)) * Polynomial.X ^ i := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        Polynomial.C_mul]
      ring
    have hdiff_eq : (Polynomial.X : Polynomial ℚ) ^ n - (Polynomial.X - Polynomial.C d) ^ n =
        -(∑ i ∈ Finset.range n,
          Polynomial.C ((-(d)) ^ (n - i) * (Nat.choose n i : ℚ)) * Polynomial.X ^ i) := by
      rw [hexp, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
        mul_one, map_one, one_mul]
      ring
    refine ⟨?_, ?_⟩
    · rw [hdiff_eq, Polynomial.natDegree_neg]
      refine (Polynomial.natDegree_sum_le ..).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
      have hi' := Finset.mem_range.mp hi
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
    · intro j hnj
      subst hnj
      rw [hdiff_eq, Polynomial.coeff_neg]
      have hcsum : (∑ i ∈ Finset.range (j + 1),
          Polynomial.C ((-d) ^ (j + 1 - i) * (Nat.choose (j + 1) i : ℚ)) *
            Polynomial.X ^ i).coeff j =
          ∑ i ∈ Finset.range (j + 1),
            (Polynomial.C ((-d) ^ (j + 1 - i) * (Nat.choose (j + 1) i : ℚ)) *
              Polynomial.X ^ i).coeff j := map_sum (Polynomial.lcoeff ℚ j) _ _
      rw [hcsum, Finset.sum_range_succ]
      have hlow : ∑ i ∈ Finset.range j,
          (Polynomial.C ((-d) ^ (j + 1 - i) * (Nat.choose (j + 1) i : ℚ)) *
            Polynomial.X ^ i).coeff j = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt (Finset.mem_range.mp hi))]
      rw [hlow, zero_add, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]
      push_cast
      ring
  have hdecomp : P - P.comp (Polynomial.X - Polynomial.C d) =
      ∑ i ∈ Finset.range (k + 2),
        Polynomial.C (P.coeff i) *
          ((Polynomial.X : Polynomial ℚ) ^ i - (Polynomial.X - Polynomial.C d) ^ i) := by
    have hP : P = ∑ i ∈ Finset.range (k + 2), Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
      rw [show k + 2 = P.natDegree + 1 by omega]
      exact Polynomial.as_sum_range_C_mul_X_pow P
    conv_lhs => rw [hP]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
  rw [hdecomp]
  refine ⟨?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le ..).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    have hi' := Finset.mem_range.mp hi
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hmono i).1.trans (by omega))
  · have hcsum : (∑ i ∈ Finset.range (k + 2), Polynomial.C (P.coeff i) *
        ((Polynomial.X : Polynomial ℚ) ^ i - (Polynomial.X - Polynomial.C d) ^ i)).coeff k =
      ∑ i ∈ Finset.range (k + 2), (Polynomial.C (P.coeff i) *
        ((Polynomial.X : Polynomial ℚ) ^ i - (Polynomial.X - Polynomial.C d) ^ i)).coeff k :=
      map_sum (Polynomial.lcoeff ℚ k) _ _
    rw [hcsum, Finset.sum_range_succ]
    have hlow : ∑ i ∈ Finset.range (k + 1),
        (Polynomial.C (P.coeff i) *
          ((Polynomial.X : Polynomial ℚ) ^ i -
            (Polynomial.X - Polynomial.C d) ^ i)).coeff k = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · subst hi0; simp
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (hmono i).1 (by omega)), mul_zero]
    rw [hlow, zero_add, Polynomial.coeff_C_mul, (hmono (k + 1)).2 k rfl, Polynomial.leadingCoeff,
      hdeg]

end BinomialPolynomials

/-! ### Part 2: Homogeneous ideals, Hilbert function, and homogeneous prime filtrations -/

section HomogeneousIdeals

/-- An ideal of `MvPolynomial σ K` is homogeneous if it contains every homogeneous component of
each of its elements. -/
def IsHomogIdeal {σ K : Type*} [CommRing K] (J : Ideal (MvPolynomial σ K)) : Prop :=
  ∀ f ∈ J, ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ J

theorem isHomogIdeal_iff {σ K : Type*} [CommRing K] {J : Ideal (MvPolynomial σ K)} :
    IsHomogIdeal J ↔ ∀ f ∈ J, ∀ d : ℕ, MvPolynomial.homogeneousComponent d f ∈ J := by
  rfl

theorem IsHomogIdeal.homogeneousComponent_mem {σ K : Type*} [CommRing K]
    {J : Ideal (MvPolynomial σ K)} (hJ : IsHomogIdeal J) {f : MvPolynomial σ K} (hf : f ∈ J)
    (d : ℕ) : MvPolynomial.homogeneousComponent d f ∈ J := by
  exact hJ f hf d

theorem isHomogIdeal_bot {σ K : Type*} [CommRing K] :
    IsHomogIdeal (⊥ : Ideal (MvPolynomial σ K)) := by
  intro f hf d
  rw [Ideal.mem_bot.mp hf, map_zero]
  exact Ideal.zero_mem _

private lemma isHomogIdeal_top {σ K : Type*} [CommRing K] :
    IsHomogIdeal (⊤ : Ideal (MvPolynomial σ K)) := fun _ _ _ ↦ trivial

theorem homogeneousComponent_mul_of_isHomogeneous {σ K : Type*} [CommRing K]
    {p g : MvPolynomial σ K} {a : ℕ} (hg : g.IsHomogeneous a) (d : ℕ) :
    MvPolynomial.homogeneousComponent d (p * g) =
      if a ≤ d then MvPolynomial.homogeneousComponent (d - a) p * g else 0 := by
  have hsum : p * g = ∑ i ∈ Finset.range (p.totalDegree + 1),
      MvPolynomial.homogeneousComponent i p * g := by
    rw [← Finset.sum_mul, MvPolynomial.sum_homogeneousComponent]
  rw [hsum, map_sum]
  have hterm (i : ℕ) :
      MvPolynomial.homogeneousComponent d (MvPolynomial.homogeneousComponent i p * g) =
        if d = i + a then MvPolynomial.homogeneousComponent i p * g else 0 :=
    MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.homogeneousComponent_isHomogeneous i p).mul hg)
  simp_rw [hterm]
  split_ifs with had
  · by_cases hlt : d - a < p.totalDegree + 1
    · rw [Finset.sum_eq_single (d - a)]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : d = d - a + a) h
      · intro i _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · have h0 : MvPolynomial.homogeneousComponent (d - a) p = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero (d - a) p (by omega)
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

theorem isHomogIdeal_sup_span_singleton {σ K : Type*} [CommRing K]
    {J : Ideal (MvPolynomial σ K)} (hJ : IsHomogIdeal J) {g : MvPolynomial σ K} {a : ℕ}
    (hg : g.IsHomogeneous a) : IsHomogIdeal (J ⊔ Ideal.span {g}) := by
  intro f hf d
  rw [Submodule.mem_sup] at hf
  rcases hf with ⟨j, hj, r, hr, rfl⟩
  rw [Ideal.mem_span_singleton] at hr
  rcases hr with ⟨p, rfl⟩
  rw [map_add, mul_comm g p, homogeneousComponent_mul_of_isHomogeneous hg]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (hJ j hj d)) ?_
  split_ifs
  · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  · exact Ideal.zero_mem _

private lemma isHomogIdeal_colon_span_singleton {σ K : Type*} [CommRing K]
    {J : Ideal (MvPolynomial σ K)} (hJ : IsHomogIdeal J) {g : MvPolynomial σ K} {a : ℕ}
    (hg : g.IsHomogeneous a) : IsHomogIdeal (J.colon (Ideal.span {g})) := by
  intro p hp d
  rw [Ideal.mem_colon_span_singleton] at hp ⊢
  have hcomp := hJ (p * g) hp (d + a)
  rw [homogeneousComponent_mul_of_isHomogeneous hg,
    ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left a d) h, Nat.add_sub_cancel] at hcomp
  exact hcomp

theorem isPrime_of_isHomogIdeal_of_homog_mul {σ K : Type*} [CommRing K]
    {P : Ideal (MvPolynomial σ K)} (hP : IsHomogIdeal P) (hne : P ≠ ⊤)
    (hmul : ∀ u v : MvPolynomial σ K, ∀ du dv : ℕ, u.IsHomogeneous du → v.IsHomogeneous dv →
      u * v ∈ P → u ∈ P ∨ v ∈ P) : P.IsPrime := by
  classical
  refine ⟨hne, fun {f h} hfh ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hfP, hhP⟩
  let f' := ∑ d ∈ (Finset.range (f.totalDegree + 1)).filter
    (fun d ↦ MvPolynomial.homogeneousComponent d f ∉ P), MvPolynomial.homogeneousComponent d f
  let h' := ∑ d ∈ (Finset.range (h.totalDegree + 1)).filter
    (fun d ↦ MvPolynomial.homogeneousComponent d h ∉ P), MvPolynomial.homogeneousComponent d h
  have hf_sub : f - f' ∈ P := by
    have hsplit : f = f' + ∑ d ∈ (Finset.range (f.totalDegree + 1)).filter
        (fun d ↦ MvPolynomial.homogeneousComponent d f ∈ P),
        MvPolynomial.homogeneousComponent d f := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.range (f.totalDegree + 1))
        (fun d ↦ MvPolynomial.homogeneousComponent d f ∉ P)
        (fun d ↦ MvPolynomial.homogeneousComponent d f)
      rw [MvPolynomial.sum_homogeneousComponent] at h1
      simpa only [not_not] using h1.symm
    rw [hsplit, add_sub_cancel_left]
    exact Ideal.sum_mem _ fun d hd ↦ (Finset.mem_filter.mp hd).2
  have hh_sub : h - h' ∈ P := by
    have hsplit : h = h' + ∑ d ∈ (Finset.range (h.totalDegree + 1)).filter
        (fun d ↦ MvPolynomial.homogeneousComponent d h ∈ P),
        MvPolynomial.homogeneousComponent d h := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.range (h.totalDegree + 1))
        (fun d ↦ MvPolynomial.homogeneousComponent d h ∉ P)
        (fun d ↦ MvPolynomial.homogeneousComponent d h)
      rw [MvPolynomial.sum_homogeneousComponent] at h1
      simpa only [not_not] using h1.symm
    rw [hsplit, add_sub_cancel_left]
    exact Ideal.sum_mem _ fun d hd ↦ (Finset.mem_filter.mp hd).2
  have hf'_not : f' ∉ P := fun hmem ↦ hfP (by simpa using Ideal.add_mem P hf_sub hmem)
  have hh'_not : h' ∉ P := fun hmem ↦ hhP (by simpa using Ideal.add_mem P hh_sub hmem)
  have hf'_ne : f' ≠ 0 := fun h0 ↦ hf'_not (h0 ▸ Ideal.zero_mem P)
  have hh'_ne : h' ≠ 0 := fun h0 ↦ hh'_not (h0 ▸ Ideal.zero_mem P)
  have hfh' : f' * h' ∈ P := by
    have heq : f' * h' = f * h - (f - f') * h - f' * (h - h') := by ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ hfh (Ideal.mul_mem_right _ _ hf_sub))
      (Ideal.mul_mem_left _ _ hh_sub)
  have hcomp_f' (d : ℕ) : MvPolynomial.homogeneousComponent d f' =
      if d ∈ (Finset.range (f.totalDegree + 1)).filter
          (fun d ↦ MvPolynomial.homogeneousComponent d f ∉ P) then
        MvPolynomial.homogeneousComponent d f else 0 := by
    simp only [f', map_sum]
    have h1 (i : ℕ) : MvPolynomial.homogeneousComponent d (MvPolynomial.homogeneousComponent i f) =
        if d = i then MvPolynomial.homogeneousComponent i f else 0 :=
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous i f)
    simp_rw [h1]
    rw [Finset.sum_ite_eq]
  have hcomp_h' (d : ℕ) : MvPolynomial.homogeneousComponent d h' =
      if d ∈ (Finset.range (h.totalDegree + 1)).filter
          (fun d ↦ MvPolynomial.homogeneousComponent d h ∉ P) then
        MvPolynomial.homogeneousComponent d h else 0 := by
    simp only [h', map_sum]
    have h1 (i : ℕ) : MvPolynomial.homogeneousComponent d (MvPolynomial.homogeneousComponent i h) =
        if d = i then MvPolynomial.homogeneousComponent i h else 0 :=
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous i h)
    simp_rw [h1]
    rw [Finset.sum_ite_eq]
  set df := f'.totalDegree
  set dh := h'.totalDegree
  have htop_f_ne : MvPolynomial.homogeneousComponent df f' ≠ 0 := by
    have hsupp : f'.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
      exact hf'_ne
    obtain ⟨m, hm, hdegm⟩ := Finset.exists_mem_eq_sup f'.support hsupp Finsupp.degree
    have hm_eq : m.degree = df := hdegm.symm
    intro h0
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m) h0
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hm_eq h] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  have htop_h_ne : MvPolynomial.homogeneousComponent dh h' ≠ 0 := by
    have hsupp : h'.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
      exact hh'_ne
    obtain ⟨m, hm, hdegm⟩ := Finset.exists_mem_eq_sup h'.support hsupp Finsupp.degree
    have hm_eq : m.degree = dh := hdegm.symm
    intro h0
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m) h0
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hm_eq h] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  have htop_f_not : MvPolynomial.homogeneousComponent df f' ∉ P := by
    rw [hcomp_f'] at htop_f_ne ⊢
    split_ifs at htop_f_ne ⊢ with hmem
    · exact (Finset.mem_filter.mp hmem).2
    · exact absurd rfl htop_f_ne
  have htop_h_not : MvPolynomial.homogeneousComponent dh h' ∉ P := by
    rw [hcomp_h'] at htop_h_ne ⊢
    split_ifs at htop_h_ne ⊢ with hmem
    · exact (Finset.mem_filter.mp hmem).2
    · exact absurd rfl htop_h_ne
  have htop_prod : MvPolynomial.homogeneousComponent (df + dh) (f' * h') =
      MvPolynomial.homogeneousComponent df f' * MvPolynomial.homogeneousComponent dh h' := by
    conv_lhs =>
      rw [← MvPolynomial.sum_homogeneousComponent (φ := f'),
        ← MvPolynomial.sum_homogeneousComponent (φ := h'), Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]
    have h1 (i j : ℕ) : MvPolynomial.homogeneousComponent (df + dh)
        (MvPolynomial.homogeneousComponent i f' * MvPolynomial.homogeneousComponent j h') =
        if df + dh = i + j then
          MvPolynomial.homogeneousComponent i f' * MvPolynomial.homogeneousComponent j h'
        else 0 :=
      MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous i f').mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j h'))
    simp_rw [h1]
    rw [Finset.sum_eq_single df]
    · rw [Finset.sum_eq_single dh]
      · simp
      · intro j _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self dh)) hnot
    · intro i hi hne
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self df)) hnot
  have hmemP : MvPolynomial.homogeneousComponent df f' * MvPolynomial.homogeneousComponent dh h' ∈
      P := by
    rw [← htop_prod]
    exact hP _ hfh' (df + dh)
  rcases hmul _ _ df dh (MvPolynomial.homogeneousComponent_isHomogeneous df f')
      (MvPolynomial.homogeneousComponent_isHomogeneous dh h') hmemP with h1 | h2
  · exact htop_f_not h1
  · exact htop_h_not h2

/-- The degree-`t` homogeneous piece of an ideal `J` inside `homogeneousSubmodule σ K t`. -/
noncomputable def homogPiece {σ K : Type*} [Field K] (J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    Submodule K (MvPolynomial.homogeneousSubmodule σ K t) :=
  (J.restrictScalars K).comap (MvPolynomial.homogeneousSubmodule σ K t).subtype

theorem mem_homogPiece_iff {σ K : Type*} [Field K] (J : Ideal (MvPolynomial σ K)) (t : ℕ)
    (x : MvPolynomial.homogeneousSubmodule σ K t) :
    x ∈ homogPiece J t ↔ x.1 ∈ J := by
  rfl

/-- The Hilbert function of an ideal `J ⊆ K[σ]`: `hilbertFun J t = dim_K (S_t / (J ∩ S_t))`. -/
noncomputable def hilbertFun {σ K : Type*} [Field K] (J : Ideal (MvPolynomial σ K)) (t : ℕ) : ℕ :=
  Module.finrank K (MvPolynomial.homogeneousSubmodule σ K t ⧸ homogPiece J t)

theorem hilbertFun_eq {σ K : Type*} [Field K] (J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    hilbertFun J t =
      Module.finrank K (MvPolynomial.homogeneousSubmodule σ K t ⧸ homogPiece J t) := by
  rfl

private lemma hilbertFun_top {σ K : Type*} [Field K] [Finite σ] (t : ℕ) :
    hilbertFun (⊤ : Ideal (MvPolynomial σ K)) t = 0 := by
  have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K t) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ K t)
  have htop : homogPiece (⊤ : Ideal (MvPolynomial σ K)) t = ⊤ := by
    ext x; simp [homogPiece]
  rw [hilbertFun, htop]
  have h := Submodule.finrank_quotient_add_finrank
    (⊤ : Submodule K (MvPolynomial.homogeneousSubmodule σ K t))
  rw [finrank_top] at h
  omega

private lemma hilbertFun_sup_span_of_lt {σ K : Type*} [Field K]
    {J : Ideal (MvPolynomial σ K)} (hJ : IsHomogIdeal J) {g : MvPolynomial σ K} {a t : ℕ}
    (hg : g.IsHomogeneous a) (ht : t < a) :
    hilbertFun (J ⊔ Ideal.span {g}) t = hilbertFun J t := by
  have hpiece : homogPiece (J ⊔ Ideal.span {g}) t = homogPiece J t := by
    ext ⟨p, hp⟩
    change p ∈ J ⊔ Ideal.span {g} ↔ p ∈ J
    constructor
    · intro hmem
      rw [Submodule.mem_sup] at hmem
      rcases hmem with ⟨j, hj, r, hr, rfl⟩
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨q, rfl⟩
      have hcomp := MvPolynomial.homogeneousComponent_eq_self hp
      rw [map_add, mul_comm g q, homogeneousComponent_mul_of_isHomogeneous hg,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht), add_zero] at hcomp
      rw [mul_comm g q, ← hcomp]
      exact hJ j hj t
    · intro hmem; exact Ideal.mem_sup_left hmem
  rw [hilbertFun, hpiece, hilbertFun]

theorem hilbertFun_exact_seq {σ K : Type*} [Field K] [Finite σ]
    {J : Ideal (MvPolynomial σ K)} (hJ : IsHomogIdeal J) {g : MvPolynomial σ K} {a t : ℕ}
    (hg : g.IsHomogeneous a) (ht : a ≤ t) :
    hilbertFun J t =
      hilbertFun (J ⊔ Ideal.span {g}) t + hilbertFun (J.colon (Ideal.span {g})) (t - a) := by
  have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K t) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ K t)
  have : Module.Finite K (MvPolynomial.homogeneousSubmodule σ K (t - a)) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg σ K (t - a))
  let St := MvPolynomial.homogeneousSubmodule σ K t
  let Sta := MvPolynomial.homogeneousSubmodule σ K (t - a)
  let PJ := homogPiece J t
  let PJ' := homogPiece (J ⊔ Ideal.span {g}) t
  let PC := homogPiece (J.colon (Ideal.span {g})) (t - a)
  -- Multiplication-by-`g` map `Sta → St / PJ`.
  let μ : Sta →ₗ[K] (St ⧸ PJ) :=
    { toFun := fun x ↦ PJ.mkQ ⟨x.1 * g, by
        rw [MvPolynomial.mem_homogeneousSubmodule, show t = (t - a) + a by omega]
        exact x.2.mul hg⟩
      map_add' := fun x y ↦ by
        rw [← map_add]; congr 1; apply Subtype.ext; exact add_mul x.1 y.1 g
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
        exact smul_mul_assoc c x.1 g }
  have hker : LinearMap.ker μ = PC := by
    ext ⟨p, hp⟩
    change PJ.mkQ ⟨p * g, _⟩ = 0 ↔ p ∈ J.colon (Ideal.span {g})
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_colon_span_singleton]
    rfl
  have hrange : LinearMap.range μ = Submodule.map PJ.mkQ PJ' := by
    ext y
    obtain ⟨⟨q, hq⟩, rfl⟩ := Submodule.Quotient.mk_surjective PJ y
    simp only [LinearMap.mem_range, μ, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_map,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    constructor
    · rintro ⟨⟨p, hp⟩, hsub⟩
      have hmem : p * g - q ∈ J := hsub
      refine ⟨⟨q, hq⟩, ?_, by simp⟩
      have hqeq : q = -(p * g - q) + p * g := by ring
      change q ∈ J ⊔ Ideal.span {g}
      rw [hqeq]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (neg_mem hmem))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
    · rintro ⟨⟨q', hq'⟩, hq'J', hsub⟩
      have hq_mem : q ∈ J ⊔ Ideal.span {g} := by
        have h1 : q' - q ∈ J := hsub
        have h2 : q = q' - (q' - q) := by ring
        rw [h2]
        exact Ideal.sub_mem _ hq'J' (Ideal.mem_sup_left h1)
      rw [Submodule.mem_sup] at hq_mem
      rcases hq_mem with ⟨j, hj, r, hr, hqeq⟩
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨u, rfl⟩
      have hcomp : MvPolynomial.homogeneousComponent t (j + g * u) = q :=
        hqeq.symm ▸ MvPolynomial.homogeneousComponent_eq_self hq
      rw [map_add, mul_comm g u, homogeneousComponent_mul_of_isHomogeneous hg,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h] at hcomp
      refine ⟨⟨MvPolynomial.homogeneousComponent (t - a) u,
        MvPolynomial.homogeneousComponent_mem (t - a) u⟩, ?_⟩
      change MvPolynomial.homogeneousComponent (t - a) u * g - q ∈ J
      have heq : MvPolynomial.homogeneousComponent (t - a) u * g - q =
          -MvPolynomial.homogeneousComponent t j := by
        rw [← hcomp]; ring
      rw [heq]
      exact neg_mem (hJ j hj t)
  have hle : PJ ≤ PJ' := fun x hx ↦ Ideal.mem_sup_left hx
  have hfin_ker : Module.finrank K (LinearMap.range μ) =
      hilbertFun (J.colon (Ideal.span {g})) (t - a) := by
    have e1 := μ.quotKerEquivRange
    rw [← e1.finrank_eq, hker]; rfl
  have hfin_quot : Module.finrank K ((St ⧸ PJ) ⧸ LinearMap.range μ) =
      hilbertFun (J ⊔ Ideal.span {g}) t := by
    rw [hrange]
    exact (Submodule.quotientQuotientEquivQuotient PJ PJ' hle).finrank_eq
  have hfin2 := Submodule.finrank_quotient_add_finrank (LinearMap.range μ)
  rw [hfin_quot, hfin_ker] at hfin2
  exact hfin2.symm

private lemma exists_homog_prime_colon {σ K : Type*} [Field K] [Finite σ]
    {J : Ideal (MvPolynomial σ K)} (hJ : IsHomogIdeal J) (hne : J ≠ ⊤) :
    ∃ (g : MvPolynomial σ K) (a : ℕ), g.IsHomogeneous a ∧ g ∉ J ∧
      IsHomogIdeal (J.colon (Ideal.span {g})) ∧ (J.colon (Ideal.span {g})).IsPrime := by
  let S : Set (Ideal (MvPolynomial σ K)) :=
    {I | IsHomogIdeal I ∧ I ≠ ⊤ ∧
      ∃ (g : MvPolynomial σ K) (a : ℕ), g.IsHomogeneous a ∧ g ∉ J ∧ I = J.colon (Ideal.span {g})}
  have hSne : S.Nonempty := by
    refine ⟨J, hJ, hne, 1, 0, MvPolynomial.isHomogeneous_one σ K, ?_, ?_⟩
    · intro h1; exact hne (Ideal.eq_top_of_isUnit_mem J h1 isUnit_one)
    · ext x; simp
  have : IsNoetherianRing (MvPolynomial σ K) := inferInstance
  obtain ⟨P, hPS, hPmax⟩ := WellFounded.has_min (wellFounded_gt (α := Ideal (MvPolynomial σ K))) S
    hSne
  rcases hPS with ⟨hPhom, hPne, g, a, hg, hgJ, rfl⟩
  refine ⟨g, a, hg, hgJ, hPhom, ?_⟩
  refine isPrime_of_isHomogIdeal_of_homog_mul hPhom hPne fun u v du dv hu hv huv ↦ ?_
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨huP, hvP⟩
  have hvgJ : v * g ∉ J := fun hmem ↦ hvP (Ideal.mem_colon_span_singleton.mpr hmem)
  set P' := J.colon (Ideal.span {v * g})
  have hP'S : P' ∈ S := by
    refine ⟨isHomogIdeal_colon_span_singleton hJ (hv.mul hg), ?_, v * g, dv + a, hv.mul hg,
      hvgJ, rfl⟩
    intro htop
    have h1 : (1 : MvPolynomial σ K) ∈ P' := htop ▸ trivial
    rw [Ideal.mem_colon_span_singleton, one_mul] at h1
    exact hvgJ h1
  have hle : J.colon (Ideal.span {g}) ≤ P' := fun x hx ↦ by
    rw [Ideal.mem_colon_span_singleton] at hx ⊢
    rw [show x * (v * g) = v * (x * g) by ring]
    exact Ideal.mul_mem_left _ _ hx
  have huP' : u ∈ P' := by
    rw [Ideal.mem_colon_span_singleton]
    rw [Ideal.mem_colon_span_singleton] at huv
    rwa [← mul_assoc]
  have hlt : J.colon (Ideal.span {g}) < P' := lt_of_le_of_ne hle fun heq ↦ huP (heq ▸ huP')
  exact hPmax P' hP'S hlt

theorem exists_homog_prime_filtration {σ K : Type*} [Field K] [Finite σ]
    (J : Ideal (MvPolynomial σ K)) (hJ : IsHomogIdeal J) :
    ∃ L : List (Ideal (MvPolynomial σ K) × ℕ),
      (∀ pa ∈ L, IsHomogIdeal pa.1 ∧ pa.1.IsPrime ∧ J ≤ pa.1) ∧
      (L.map Prod.fst).prod ≤ J ∧
      ∀ t : ℕ, hilbertFun J t =
        (L.map fun pa ↦ if pa.2 ≤ t then hilbertFun pa.1 (t - pa.2) else 0).sum := by
  have : IsNoetherianRing (MvPolynomial σ K) := inferInstance
  refine WellFounded.induction (wellFounded_gt (α := Ideal (MvPolynomial σ K))) J
    (C := fun J ↦ IsHomogIdeal J →
      ∃ L : List (Ideal (MvPolynomial σ K) × ℕ),
        (∀ pa ∈ L, IsHomogIdeal pa.1 ∧ pa.1.IsPrime ∧ J ≤ pa.1) ∧
        (L.map Prod.fst).prod ≤ J ∧
        ∀ t : ℕ, hilbertFun J t =
          (L.map fun pa ↦ if pa.2 ≤ t then hilbertFun pa.1 (t - pa.2) else 0).sum)
    (fun J ih hJ ↦ ?_) hJ
  by_cases htop : J = ⊤
  · subst htop
    exact ⟨[], by simp, le_top, fun t ↦ by simp [hilbertFun_top]⟩
  · obtain ⟨g, a, hg, hgJ, hPhom, hPprime⟩ := exists_homog_prime_colon hJ htop
    set P := J.colon (Ideal.span {g})
    set J' := J ⊔ Ideal.span {g}
    have hJlt : J < J' := lt_of_le_of_ne le_sup_left fun heq ↦
      hgJ (heq.symm ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
    obtain ⟨L', hL'mem, hL'prod, hL'hilb⟩ := ih J' hJlt (isHomogIdeal_sup_span_singleton hJ hg)
    refine ⟨(P, a) :: L', ?_, ?_, ?_⟩
    · intro pa hpa
      rcases List.mem_cons.mp hpa with rfl | hmem
      · exact ⟨hPhom, hPprime, Ideal.le_colon⟩
      · rcases hL'mem pa hmem with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, le_sup_left.trans h3⟩
    · simp only [List.map_cons, List.prod_cons]
      have hmul_le : P * J' ≤ J := by
        rw [Ideal.mul_le]
        intro p hp q hq
        rw [Submodule.mem_sup] at hq
        rcases hq with ⟨j, hj, r, hr, rfl⟩
        rw [Ideal.mem_span_singleton] at hr
        rcases hr with ⟨u, rfl⟩
        rw [mul_add]
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hj) ?_
        rw [show p * (g * u) = u * (p * g) by ring]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_colon_span_singleton.mp hp)
      exact (Ideal.mul_mono_right hL'prod).trans hmul_le
    · intro t
      simp only [List.map_cons, List.sum_cons]
      by_cases hat : a ≤ t
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hat h, hilbertFun_exact_seq hJ hg hat, hL'hilb t,
          add_comm]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hat, zero_add,
          ← hilbertFun_sup_span_of_lt hJ hg (not_le.mp hat), hL'hilb t]

end HomogeneousIdeals


end Papers.arxiv_2210_01183
