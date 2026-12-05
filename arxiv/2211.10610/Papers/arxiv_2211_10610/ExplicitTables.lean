/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2211_10610.PolyAlgebra
public import Papers.arxiv_2211_10610.PolynomialStructure

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Hamilton–Jacobi and Slow Roll Tables (`Q₀..Q₁₀`, `R₁..R₄`, `v₀..v₁₀`)

This file proves the quadratic generating-series recurrences for the Hamilton–Jacobi polynomials
`Q_n` and square-root jet polynomials `R_n`, verifies explicit formulas for `R₁..R₄` and `Q₁..Q₄`,
builds a verified computable sparse multivariate polynomial engine over `ℚ`, and verifies the full
Appendix B tables of `Q₀..Q₁₀`, `S₀..S₁₀`, and `v₀..v₁₀` from Calin Iuliu Lazaroiu,
*On the slow roll expansion of one-field cosmological models* (`arXiv:2211.10610v1`) under
standard Lean axioms.

## Main declarations

* `QSeries`, `DSeries`, `hjPoly_sq_recurrence`: formal generating series for `Q_n` and
  `D(2n - 1) Q_n`, proving
  `2 • Q_n = ∑_{a+b=n-1} D(2a-1)Q_a · D(2b-1)Q_b - ∑_{i=1}^{n-1} Q_i Q_{n-i}`.
* `RSeries`, `sqrtAuxSeries`, `sqrtJetPoly_sq_recurrence`: formal generating series for `R_n / n!`
  and the quadratic recurrence for `R_n`.
* `sqrtJetPoly_two`, `sqrtJetPoly_three`, `sqrtJetPoly_four`, `hjPoly_two`, `hjPoly_three`,
  `hjPoly_four`: explicit `MvPolynomial ℕ ℚ` formulas for `R₂..R₄` and `Q₂..Q₄`.
* `Mono`, `monoToMv`, `Dyadic`, `dyadicToRat`, `DyadicPoly`, `dyadicToMv`, `SparsePoly`,
  `toMvPoly`: computable sparse polynomial engine with `DyadicPoly` ring/`opD`/`eval₂` soundness
  and `explicitQ`/`explicitS` verification for `Q₀..Q₁₀` and `S₀..S₁₀`.
* `vRatFn_table_one`, `vRatFn_table_two`, `vRatFn_table_three`, `vRatFn_table_four`,
  `vRatFn_eq_explicitS`, `veff_truncation_four`: explicit rational formulas for `v₀..v₁₀` and the
  4th-order `V_eff/V₀` expansion.

## Source correspondence

* `single.tex` (`sec:deformed`, eq. `Veff4`; `app:list`, tables of
  `Q₀..Q₁₀`, `v₀..v₁₀`, `R₁..R₄`).
-/

public section

namespace Papers.arxiv_2211_10610

open Finset MvPolynomial

/-! ### 1. Quadratic Generating-Series Recurrences for `Q_n` and `R_n` -/

/-- The formal generating series `∑_{n ≥ 0} Q_n T^n` in `(ℚ[X₀, X₁, ...])⟦T⟧`. -/
noncomputable def QSeries : PowerSeries (MvPolynomial ℕ ℚ) := PowerSeries.mk hjPoly

theorem QSeries_def : QSeries = PowerSeries.mk hjPoly := by rfl

@[simp]
theorem coeff_QSeries (n : ℕ) : PowerSeries.coeff n QSeries = hjPoly n :=
  PowerSeries.coeff_mk n hjPoly

/-- The formal generating series `∑_{n ≥ 0} (D(2n - 1) Q_n) T^n` in `(ℚ[X₀, X₁, ...])⟦T⟧`. -/
noncomputable def DSeries : PowerSeries (MvPolynomial ℕ ℚ) :=
  PowerSeries.mk fun n ↦ opD ℚ (2 * (n : ℤ) - 1) (hjPoly n)

theorem DSeries_def :
    DSeries = PowerSeries.mk fun n ↦ opD ℚ (2 * (n : ℤ) - 1) (hjPoly n) := by rfl

@[simp]
theorem coeff_DSeries (n : ℕ) :
    PowerSeries.coeff n DSeries = opD ℚ (2 * (n : ℤ) - 1) (hjPoly n) :=
  PowerSeries.coeff_mk n _

private lemma coeff_pow_eq_sum_compTuples {R : Type*} [CommSemiring R] (f : PowerSeries R) :
    ∀ (m target : ℕ), PowerSeries.coeff target (f ^ m) =
      ∑ s ∈ compTuples m target, ∏ i : Fin m, PowerSeries.coeff (s i) f
  | 0, target => by
    rw [pow_zero, PowerSeries.coeff_one]; split_ifs with h
    · subst h
      have hc : compTuples 0 0 = {fun _ ↦ 0} := by
        ext s; simp only [mem_compTuples_iff, Finset.mem_singleton, Finset.univ_eq_empty,
          Finset.sum_empty, true_iff]; exact funext fun i ↦ Fin.elim0 i
      simp [hc]
    · have hc : compTuples 0 target = ∅ := by ext s; simp [mem_compTuples_iff, Ne.symm h]
      simp [hc]
  | m + 1, target => by
    rw [pow_succ', PowerSeries.coeff_mul]
    simp_rw [coeff_pow_eq_sum_compTuples f m, Finset.mul_sum]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ Fin.cons x.1.1 x.2) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ by
        rw [Fin.prod_univ_succ, Fin.cons_zero]; simp [Fin.cons_succ])
    · rw [Finset.mem_sigma] at hx
      rw [mem_compTuples_iff, Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      rw [mem_compTuples_iff.mp hx.2]; exact Finset.mem_antidiagonal.mp hx.1
    · rw [Finset.mem_sigma] at hx₁ hx₂
      have h0 : x₁.1.1 = x₂.1.1 := by simpa using congrFun h 0
      have ht : x₁.2 = x₂.2 := funext fun i ↦ by simpa [Fin.cons_succ] using congrFun h i.succ
      exact Sigma.ext (Prod.ext h0 (by
        rw [← mem_compTuples_iff.mp hx₁.2, ← mem_compTuples_iff.mp hx₂.2, ht])) (heq_of_eq ht)
    · refine ⟨⟨(s 0, ∑ i : Fin m, s i.succ), Fin.tail s⟩, ?_, Fin.cons_self_tail s⟩
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, mem_compTuples_iff]
      exact ⟨by rw [← Fin.sum_univ_succ s]; exact mem_compTuples_iff.mp hs, rfl⟩

private lemma coeff_pow_eq_sum_compPosTuples {R : Type*} [CommSemiring R] {f : PowerSeries R}
    (hf0 : PowerSeries.constantCoeff f = 0) (l target : ℕ) :
    PowerSeries.coeff target (f ^ l) =
      ∑ k ∈ compPosTuples l target, ∏ i : Fin l, PowerSeries.coeff (k i) f := by
  rw [coeff_pow_eq_sum_compTuples]
  refine (Finset.sum_subset (fun _ hk ↦ mem_compTuples_iff.mpr (mem_compPosTuples_iff.mp hk).2)
    fun k hk hnot ↦ ?_).symm
  have hfa : ¬ ∀ i, 1 ≤ k i := fun hp ↦
    hnot (mem_compPosTuples_iff.mpr ⟨hp, mem_compTuples_iff.mp hk⟩)
  push Not at hfa; obtain ⟨i, hi⟩ := hfa
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [show k i = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0])

private lemma sum_antidiagonal_eq_range {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ × ℕ → M) :
    ∑ p ∈ Finset.antidiagonal n, f p = ∑ i ∈ Finset.range (n + 1), f (i, n - i) := by
  refine (Finset.sum_bij (fun i _ ↦ (i, n - i))
    (fun i hi ↦ Finset.mem_antidiagonal.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun _ _ _ _ h ↦ congrArg Prod.fst h)
    (fun p hp ↦ ⟨p.1, Finset.mem_range.mpr (by have := Finset.mem_antidiagonal.mp hp; omega),
      Prod.ext rfl (by have := Finset.mem_antidiagonal.mp hp; omega)⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_range_succ_split {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : ℕ → M) :
    ∑ i ∈ Finset.range (n + 1), f i = f 0 + f n + ∑ i ∈ Finset.Ico 1 n, f i := by
  have h1 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h2 : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp), add_assoc, add_left_comm]

theorem QSeries_eq_subst :
    QSeries = PowerSeries.subst (PowerSeries.X * DSeries ^ 2)
      (PowerSeries.binomialSeries (MvPolynomial ℕ ℚ) (1 / 2 : ℚ)) := by
  let T : PowerSeries (MvPolynomial ℕ ℚ) := PowerSeries.X * DSeries ^ 2
  have hT : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [T])
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_QSeries, PowerSeries.coeff_subst' hT]
  have hpow : ∀ k : ℕ, T ^ k = PowerSeries.X ^ k * DSeries ^ (2 * k) := fun k ↦ by
    dsimp only [T]; rw [mul_pow, ← pow_mul, mul_comm 2 k]
  have hsupp : Function.support (fun k : ℕ ↦
      PowerSeries.coeff k (PowerSeries.binomialSeries (MvPolynomial ℕ ℚ) (1 / 2 : ℚ)) •
        PowerSeries.coeff n (T ^ k)) ⊆ Finset.range (n + 1) := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hnk
    rw [hpow k, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ by omega),
      smul_zero] at hk
    exact hk rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  cases n with
  | zero =>
    rw [hjPoly_zero, show Finset.range 1 = {0} from rfl, Finset.sum_singleton, pow_zero,
      PowerSeries.coeff_zero_one, coeff_binomialSeries_half, binomHalf_zero]; simp
  | succ m =>
    have hr : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), pow_zero, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), smul_zero, zero_add,
      hjPoly_succ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
    rw [hpow k, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hkm h),
      coeff_pow_eq_sum_compTuples DSeries (2 * k) (m + 1 - k), coeff_binomialSeries_half,
      MvPolynomial.algebraMap_eq, smul_eq_mul]
    simp only [coeff_DSeries]

theorem QSeries_sq_eq : QSeries ^ 2 = 1 + PowerSeries.X * DSeries ^ 2 := by
  let T : PowerSeries (MvPolynomial ℕ ℚ) := PowerSeries.X * DSeries ^ 2
  have hT : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [T])
  rw [QSeries_eq_subst, ← PowerSeries.subst_pow hT, binomialSeries_half_sq,
    PowerSeries.subst_add hT, show (1 : PowerSeries (MvPolynomial ℕ ℚ)) = PowerSeries.C 1 from rfl,
    PowerSeries.subst_C, PowerSeries.subst_X hT]; rfl

/-- Quadratic generating-series recurrence for `Q_n` (`n ≥ 1`):
`2 • Q_n = ∑_{a+b=n-1} D(2a - 1) Q_a · D(2b - 1) Q_b - ∑_{i=1}^{n-1} Q_i Q_{n-i}`. -/
theorem hjPoly_sq_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℚ) • hjPoly n =
      (∑ a ∈ Finset.antidiagonal (n - 1),
          opD ℚ (2 * (a.1 : ℤ) - 1) (hjPoly a.1) * opD ℚ (2 * (a.2 : ℤ) - 1) (hjPoly a.2)) -
        ∑ i ∈ Finset.Ico 1 n, hjPoly i * hjPoly (n - i) := by
  have hcoeff := congrArg (PowerSeries.coeff n) QSeries_sq_eq
  rw [sq, PowerSeries.coeff_mul, sum_antidiagonal_eq_range, sum_range_succ_split hn] at hcoeff
  simp only [coeff_QSeries, hjPoly_zero, Nat.sub_zero, Nat.sub_self, one_mul, mul_one] at hcoeff
  rw [show hjPoly n + hjPoly n = (2 : ℚ) • hjPoly n by
    rw [← one_add_one_eq_two, add_smul, one_smul]] at hcoeff
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
    zero_add, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul] at hcoeff
  simp only [coeff_DSeries, Nat.add_sub_cancel] at hcoeff ⊢
  exact eq_sub_of_add_eq hcoeff

/-- The formal generating series `∑_{n ≥ 0} (R_n / n!) T^n` in `(ℚ[X₀, X₁, ...])⟦T⟧`. -/
noncomputable def RSeries : PowerSeries (MvPolynomial ℕ ℚ) :=
  PowerSeries.mk fun n ↦ C (1 / (n.factorial : ℚ)) * sqrtJetPoly n

theorem RSeries_def :
    RSeries = PowerSeries.mk fun n ↦ C (1 / (n.factorial : ℚ)) * sqrtJetPoly n := by rfl

@[simp]
theorem coeff_RSeries (n : ℕ) :
    PowerSeries.coeff n RSeries = C (1 / (n.factorial : ℚ)) * sqrtJetPoly n :=
  PowerSeries.coeff_mk n _

/-- The Taylor increment series `∑_{k ≥ 1} (X₀^{k-1} X_k / k!) T^k`. -/
noncomputable def sqrtAuxSeries : PowerSeries (MvPolynomial ℕ ℚ) :=
  PowerSeries.mk fun k ↦
    if k = 0 then 0 else C (1 / (k.factorial : ℚ)) * X 0 ^ (k - 1) * X k

theorem sqrtAuxSeries_def :
    sqrtAuxSeries = PowerSeries.mk fun k ↦
      if k = 0 then 0 else C (1 / (k.factorial : ℚ)) * X 0 ^ (k - 1) * X k := by rfl

@[simp]
theorem coeff_sqrtAuxSeries (k : ℕ) :
    PowerSeries.coeff k sqrtAuxSeries =
      if k = 0 then 0 else C (1 / (k.factorial : ℚ)) * X 0 ^ (k - 1) * X k :=
  PowerSeries.coeff_mk k _

theorem RSeries_eq_subst :
    RSeries = PowerSeries.subst sqrtAuxSeries
      (PowerSeries.binomialSeries (MvPolynomial ℕ ℚ) (1 / 2 : ℚ)) := by
  have hV0 : PowerSeries.constantCoeff sqrtAuxSeries = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_sqrtAuxSeries,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hV : PowerSeries.HasSubst sqrtAuxSeries := PowerSeries.HasSubst.of_constantCoeff_zero' hV0
  refine PowerSeries.ext fun n ↦ ?_; rw [coeff_RSeries, PowerSeries.coeff_subst' hV]
  have hsupp : Function.support (fun l : ℕ ↦
      PowerSeries.coeff l (PowerSeries.binomialSeries (MvPolynomial ℕ ℚ) (1 / 2 : ℚ)) •
        PowerSeries.coeff n (sqrtAuxSeries ^ l)) ⊆ Finset.range (n + 1) := by
    intro l hl; rw [Function.mem_support] at hl; rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hnl; rw [coeff_pow_eq_sum_compPosTuples hV0 l n] at hl
    have hemp : compPosTuples l n = ∅ := by
      ext k; simp only [mem_compPosTuples_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hk1, hksum⟩
      have hle : l ≤ ∑ i : Fin l, k i :=
        calc l = ∑ _ : Fin l, 1 := by simp
          _ ≤ ∑ i : Fin l, k i := Finset.sum_le_sum fun i _ ↦ hk1 i
      omega
    rw [hemp, Finset.sum_empty, smul_zero] at hl; exact hl rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  cases n with
  | zero =>
    rw [show Finset.range 1 = {0} from rfl, Finset.sum_singleton, pow_zero,
      PowerSeries.coeff_zero_one, coeff_binomialSeries_half, binomHalf_zero, sqrtJetPoly_zero]; simp
  | succ m =>
    have hr : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), pow_zero, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), smul_zero, zero_add,
      sqrtJetPoly_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [coeff_pow_eq_sum_compPosTuples hV0 l (m + 1), coeff_binomialSeries_half,
      MvPolynomial.algebraMap_eq, smul_eq_mul, ← mul_assoc,
      mul_comm (C (1 / ((m + 1).factorial : ℚ))) (C (binomHalf l)), mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hksum⟩ := mem_compPosTuples_iff.mp hk
    have hprod_eq : (∏ i : Fin l, PowerSeries.coeff (k i) sqrtAuxSeries) =
        C (1 / (∏ i : Fin l, ((k i).factorial : ℚ))) *
          X 0 ^ (m + 1 - l) * ∏ i : Fin l, X (k i) := by
      have hterm : ∀ i : Fin l, PowerSeries.coeff (k i) sqrtAuxSeries =
          C (1 / ((k i).factorial : ℚ)) * X 0 ^ (k i - 1) * X (k i) := fun i ↦ by
        rw [coeff_sqrtAuxSeries, ite_eq_right_iff.mpr (fun h ↦ by have := hk1 i; omega)]
      simp_rw [hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      have hsub : ∑ i : Fin l, (k i - 1) = m + 1 - l := by
        have h1 : ∑ i : Fin l, (k i - 1 + 1) = ∑ i : Fin l, k i :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hk1 i)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, hksum] at h1; omega
      rw [hsub]; simp only [one_div, Finset.prod_inv_distrib]
    rw [hprod_eq, ← mul_assoc, ← mul_assoc, ← map_mul]; congr 2
    have h1 : (((m + 1).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (∏ i : Fin l, ((k i).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k i))
    field_simp

theorem RSeries_sq_eq : RSeries ^ 2 = 1 + sqrtAuxSeries := by
  have hV0 : PowerSeries.constantCoeff sqrtAuxSeries = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_sqrtAuxSeries,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hV : PowerSeries.HasSubst sqrtAuxSeries := PowerSeries.HasSubst.of_constantCoeff_zero' hV0
  rw [RSeries_eq_subst, ← PowerSeries.subst_pow hV, binomialSeries_half_sq,
    PowerSeries.subst_add hV, show (1 : PowerSeries (MvPolynomial ℕ ℚ)) = PowerSeries.C 1 from rfl,
    PowerSeries.subst_C, PowerSeries.subst_X hV]; rfl

/-- Quadratic recurrence for `R_n` (`n ≥ 1`):
`2 • R_n = X_0^(n-1) X_n - ∑_{i=1}^{n-1} C(n, i) • (R_i * R_{n-i})`. -/
theorem sqrtJetPoly_sq_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℚ) • sqrtJetPoly n =
      X 0 ^ (n - 1) * X n -
        ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : ℚ) • (sqrtJetPoly i * sqrtJetPoly (n - i)) := by
  have hcoeff := congrArg (fun s ↦ C (n.factorial : ℚ) * PowerSeries.coeff n s) RSeries_sq_eq
  rw [sq, PowerSeries.coeff_mul, sum_antidiagonal_eq_range, sum_range_succ_split hn, map_add,
    PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add,
    coeff_sqrtAuxSeries, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_add, mul_add] at hcoeff
  simp only [coeff_RSeries] at hcoeff
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have ht0 : C (n.factorial : ℚ) * (C (1 / (Nat.factorial 0 : ℚ)) * sqrtJetPoly 0 *
      (C (1 / (Nat.factorial (n - 0) : ℚ)) * sqrtJetPoly (n - 0))) = sqrtJetPoly n := by
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_one, sqrtJetPoly_zero, one_mul,
      Nat.sub_zero]
    rw [← mul_assoc, ← map_mul, mul_one_div_cancel hf, map_one, one_mul]
  have htn : C (n.factorial : ℚ) * (C (1 / (n.factorial : ℚ)) * sqrtJetPoly n *
      (C (1 / (Nat.factorial (n - n) : ℚ)) * sqrtJetPoly (n - n))) = sqrtJetPoly n := by
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, map_one, sqrtJetPoly_zero,
      mul_one]
    rw [← mul_assoc, ← map_mul, mul_one_div_cancel hf, map_one, one_mul]
  have hrhs : C (n.factorial : ℚ) * (C (1 / (n.factorial : ℚ)) * X 0 ^ (n - 1) * X n) =
      X 0 ^ (n - 1) * X n := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_one_div_cancel hf, map_one, one_mul]
  have hsum : C (n.factorial : ℚ) * ∑ i ∈ Finset.Ico 1 n, C (1 / (i.factorial : ℚ)) *
      sqrtJetPoly i * (C (1 / ((n - i).factorial : ℚ)) * sqrtJetPoly (n - i)) =
      ∑ i ∈ Finset.Ico 1 n, (Nat.choose n i : ℚ) • (sqrtJetPoly i * sqrtJetPoly (n - i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_Ico.mp hi).2.le
    have hch : (Nat.choose n i : ℚ) =
        (n.factorial : ℚ) / ((i.factorial : ℚ) * ((n - i).factorial : ℚ)) := by
      have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hin)
      push_cast at h
      rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))))]; linarith
    rw [MvPolynomial.smul_eq_C_mul, hch, show (C ((n.factorial : ℚ) /
        ((i.factorial : ℚ) * ((n - i).factorial : ℚ))) : MvPolynomial ℕ ℚ) =
      C (n.factorial : ℚ) * (C (1 / (i.factorial : ℚ)) * C (1 / ((n - i).factorial : ℚ))) by
        rw [← map_mul, ← map_mul]; congr 1; ring]; ring
  rw [ht0, htn, hsum, hrhs, show sqrtJetPoly n + sqrtJetPoly n = (2 : ℚ) • sqrtJetPoly n by
    rw [← one_add_one_eq_two, add_smul, one_smul]] at hcoeff
  exact eq_sub_of_add_eq hcoeff

/-! ### 2. Computable Dyadic/Sparse Polynomial Engine Over `ℚ` and Soundness -/

/-- Monomial representation as a list of `(variable, exponent)` pairs. -/
abbrev Mono : Type := List (ℕ × ℕ)

/-- Interpret a `Mono` inside `ℚ[X₀, X₁, ...]`. -/
noncomputable def monoToMv : Mono → MvPolynomial ℕ ℚ
  | [] => 1
  | (v, e) :: t => MvPolynomial.X v ^ e * monoToMv t

theorem monoToMv_def (m : Mono) : monoToMv m =
    match m with | [] => 1 | (v, e) :: t => MvPolynomial.X v ^ e * monoToMv t := by
  cases m <;> rfl

@[simp] theorem monoToMv_nil : monoToMv [] = 1 := by rfl
@[simp] theorem monoToMv_cons (v e : ℕ) (t : Mono) :
    monoToMv ((v, e) :: t) = MvPolynomial.X v ^ e * monoToMv t := by rfl

private def mulMonoCons (v₁ e₁ : ℕ) (m₁ : Mono) (rec_t₁ : Mono → Mono) : Mono → Mono
  | [] => m₁
  | (v₂, e₂) :: t₂ =>
    if v₁ < v₂ then (v₁, e₁) :: rec_t₁ ((v₂, e₂) :: t₂)
    else if v₂ < v₁ then (v₂, e₂) :: mulMonoCons v₁ e₁ m₁ rec_t₁ t₂
    else (v₁, e₁ + e₂) :: rec_t₁ t₂

private def mulMono : Mono → Mono → Mono
  | [], m₂ => m₂
  | (v₁, e₁) :: t₁, m₂ => mulMonoCons v₁ e₁ ((v₁, e₁) :: t₁) (mulMono t₁) m₂

private lemma monoToMv_mulMonoCons (v₁ e₁ : ℕ) (t₁ : Mono) (rec_t₁ : Mono → Mono)
    (hrec : ∀ m, monoToMv (rec_t₁ m) = monoToMv t₁ * monoToMv m) :
    ∀ m₂ : Mono, monoToMv (mulMonoCons v₁ e₁ ((v₁, e₁) :: t₁) rec_t₁ m₂) =
      monoToMv ((v₁, e₁) :: t₁) * monoToMv m₂
  | [] => by simp [mulMonoCons]
  | (v₂, e₂) :: t₂ => by
    unfold mulMonoCons; split_ifs with h1 h2
    · simp only [monoToMv_cons, hrec]; ring
    · simp only [monoToMv_cons, monoToMv_mulMonoCons v₁ e₁ t₁ rec_t₁ hrec t₂]; ring
    · obtain rfl : v₁ = v₂ := by omega
      simp only [monoToMv_cons, hrec, pow_add]; ring

private lemma monoToMv_mulMono :
    ∀ m₁ m₂ : Mono, monoToMv (mulMono m₁ m₂) = monoToMv m₁ * monoToMv m₂
  | [], m₂ => by simp [mulMono]
  | (v₁, e₁) :: t₁, m₂ => monoToMv_mulMonoCons v₁ e₁ t₁ (mulMono t₁) (monoToMv_mulMono t₁) m₂

private def cmpMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (v₁, e₁) :: t₁, (v₂, e₂) :: t₂ =>
    match compare v₁ v₂ with
    | .lt => .gt | .gt => .lt
    | .eq => match compare e₁ e₂ with | .lt => .lt | .gt => .gt | .eq => cmpMono t₁ t₂

private lemma eq_of_cmpMono_eq : ∀ {m₁ m₂ : Mono}, cmpMono m₁ m₂ = .eq → m₁ = m₂
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [cmpMono] at h
  | (v₁, e₁) :: t₁, (v₂, e₂) :: t₂, h => by
    unfold cmpMono at h
    cases hv : compare v₁ v₂ <;> rw [hv] at h <;> try cases h
    obtain rfl := Nat.compare_eq_eq.mp hv
    cases he : compare e₁ e₂ <;> rw [he] at h <;> try cases h
    obtain rfl := Nat.compare_eq_eq.mp he
    exact congrArg ((v₁, e₁) :: ·) (eq_of_cmpMono_eq h)

/-- Computable dyadic rational `(num, exp)` representing `num / 2 ^ exp`. -/
abbrev Dyadic : Type := ℤ × ℕ

/-- Interpret a `Dyadic` pair `(num, exp)` in `ℚ`. -/
noncomputable def dyadicToRat (d : Dyadic) : ℚ := (d.1 : ℚ) / (2 : ℚ) ^ d.2

theorem dyadicToRat_def (d : Dyadic) : dyadicToRat d = (d.1 : ℚ) / (2 : ℚ) ^ d.2 := by rfl

private def normDyadic (n : ℤ) : ℕ → Dyadic
  | 0 => if n == 0 then (0, 0) else (n, 0)
  | k + 1 =>
    if n == 0 then (0, 0)
    else if n % 2 == 0 then normDyadic (n / 2) k else (n, k + 1)

private lemma dyadicToRat_normDyadic :
    ∀ (k : ℕ) (n : ℤ), dyadicToRat (normDyadic n k) = (n : ℚ) / (2 : ℚ) ^ k
  | 0, n => by
    unfold normDyadic; split_ifs with h0
    · simp [dyadicToRat, beq_iff_eq.mp h0]
    · simp [dyadicToRat]
  | k + 1, n => by
    unfold normDyadic; split_ifs with h0 h2
    · simp [beq_iff_eq.mp h0, dyadicToRat]
    · rw [dyadicToRat_normDyadic k (n / 2)]
      have hdvd : 2 * (n / 2) = n := by have := beq_iff_eq.mp h2; omega
      have hcast : (n : ℚ) = 2 * ((n / 2 : ℤ) : ℚ) := by exact_mod_cast hdvd.symm
      rw [hcast, pow_succ', mul_div_mul_left _ _ (by norm_num)]
    · rfl

private def dyadicOfInt (n : ℤ) : Dyadic := if n == 0 then (0, 0) else (n, 0)

private lemma dyadicToRat_ofInt (n : ℤ) : dyadicToRat (dyadicOfInt n) = (n : ℚ) := by
  unfold dyadicOfInt; split_ifs with h0
  · simp [dyadicToRat, beq_iff_eq.mp h0]
  · simp [dyadicToRat]

private def addDyadic (a b : Dyadic) : Dyadic :=
  if a.2 ≤ b.2 then normDyadic (a.1 * ((2 ^ (b.2 - a.2) : ℕ) : ℤ) + b.1) b.2
  else normDyadic (a.1 + b.1 * ((2 ^ (a.2 - b.2) : ℕ) : ℤ)) a.2

private lemma dyadicToRat_addDyadic (a b : Dyadic) :
    dyadicToRat (addDyadic a b) = dyadicToRat a + dyadicToRat b := by
  unfold addDyadic; split_ifs with h
  · rw [dyadicToRat_normDyadic]
    simp only [dyadicToRat, Int.cast_add, Int.cast_mul]; push_cast
    rw [show (2 : ℚ) ^ b.2 = (2 : ℚ) ^ (b.2 - a.2) * (2 : ℚ) ^ a.2 by
      rw [← pow_add, Nat.sub_add_cancel h]]
    field_simp
  · rw [dyadicToRat_normDyadic]
    simp only [dyadicToRat, Int.cast_add, Int.cast_mul]; push_cast
    rw [show (2 : ℚ) ^ a.2 = (2 : ℚ) ^ (a.2 - b.2) * (2 : ℚ) ^ b.2 by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_not_ge h)]]
    field_simp

private def negDyadic (a : Dyadic) : Dyadic := (-a.1, a.2)

private lemma dyadicToRat_negDyadic (a : Dyadic) :
    dyadicToRat (negDyadic a) = -dyadicToRat a := by simp [negDyadic, dyadicToRat, neg_div]

private def mulDyadic (a b : Dyadic) : Dyadic := normDyadic (a.1 * b.1) (a.2 + b.2)

private lemma dyadicToRat_mulDyadic (a b : Dyadic) :
    dyadicToRat (mulDyadic a b) = dyadicToRat a * dyadicToRat b := by
  rw [mulDyadic, dyadicToRat_normDyadic]; simp [dyadicToRat, pow_add, div_mul_div_comm]

/-- Computable sparse multivariate polynomial with normalized `Dyadic` coefficients. -/
abbrev DyadicPoly : Type := List (Mono × Dyadic)

/-- Interpret a `DyadicPoly` inside `MvPolynomial ℕ ℚ`. -/
noncomputable def dyadicToMv : DyadicPoly → MvPolynomial ℕ ℚ
  | [] => 0
  | (m, c) :: t => MvPolynomial.C (dyadicToRat c) * monoToMv m + dyadicToMv t

theorem dyadicToMv_def (p : DyadicPoly) : dyadicToMv p = match p with
    | [] => 0 | (m, c) :: t => MvPolynomial.C (dyadicToRat c) * monoToMv m + dyadicToMv t := by
  cases p <;> rfl

@[simp] theorem dyadicToMv_nil : dyadicToMv [] = 0 := by rfl
@[simp] theorem dyadicToMv_cons (m : Mono) (c : Dyadic) (t : DyadicPoly) :
    dyadicToMv ((m, c) :: t) = MvPolynomial.C (dyadicToRat c) * monoToMv m + dyadicToMv t := by
  rfl

/-- Constant `1` as a `DyadicPoly`. -/
def dyadicOne : DyadicPoly := [([], (1, 0))]

@[simp] theorem dyadicToMv_one : dyadicToMv dyadicOne = 1 := by simp [dyadicOne, dyadicToRat]

private def dyadicAddCons (mc₁ : Mono × Dyadic) (p₁ : DyadicPoly)
    (rec_t₁ : DyadicPoly → DyadicPoly) : DyadicPoly → DyadicPoly
  | [] => p₁
  | (m₂, c₂) :: t₂ =>
    match cmpMono mc₁.1 m₂ with
    | .lt => mc₁ :: rec_t₁ ((m₂, c₂) :: t₂)
    | .gt => (m₂, c₂) :: dyadicAddCons mc₁ p₁ rec_t₁ t₂
    | .eq =>
      let c := addDyadic mc₁.2 c₂
      if c.1 == 0 then rec_t₁ t₂ else (mc₁.1, c) :: rec_t₁ t₂

/-- Add two sorted `DyadicPoly`s, cancelling zero terms. -/
def dyadicAdd : DyadicPoly → DyadicPoly → DyadicPoly
  | [], q => q
  | mc₁ :: t₁, q => dyadicAddCons mc₁ (mc₁ :: t₁) (dyadicAdd t₁) q

private lemma dyadicToMv_addCons (m₁ : Mono) (c₁ : Dyadic) (t₁ : DyadicPoly)
    (rec_t₁ : DyadicPoly → DyadicPoly)
    (hrec : ∀ q, dyadicToMv (rec_t₁ q) = dyadicToMv t₁ + dyadicToMv q) :
    ∀ q : DyadicPoly, dyadicToMv (dyadicAddCons (m₁, c₁) ((m₁, c₁) :: t₁) rec_t₁ q) =
      dyadicToMv ((m₁, c₁) :: t₁) + dyadicToMv q
  | [] => by simp [dyadicAddCons]
  | (m₂, c₂) :: t₂ => by
    unfold dyadicAddCons
    cases hcmp : cmpMono m₁ m₂ with
    | lt => simp only [dyadicToMv_cons, hrec, add_assoc]
    | gt => simp only [dyadicToMv_cons, dyadicToMv_addCons m₁ c₁ t₁ rec_t₁ hrec t₂]; ring
    | eq =>
      obtain rfl := eq_of_cmpMono_eq hcmp; dsimp only
      split_ifs with h0
      · have hc : dyadicToRat (addDyadic c₁ c₂) = 0 := by simp [dyadicToRat, beq_iff_eq.mp h0]
        rw [dyadicToRat_addDyadic] at hc; rw [hrec]
        calc dyadicToMv t₁ + dyadicToMv t₂
            = C (dyadicToRat c₁ + dyadicToRat c₂) * monoToMv m₁ +
                (dyadicToMv t₁ + dyadicToMv t₂) := by rw [hc, map_zero, zero_mul, zero_add]
          _ = _ := by rw [map_add, add_mul]; simp only [dyadicToMv_cons]; ring
      · rw [dyadicToMv_cons, hrec, dyadicToRat_addDyadic]
        simp only [dyadicToMv_cons, map_add, add_mul]; ring

theorem dyadicToMv_add :
    ∀ p q : DyadicPoly, dyadicToMv (dyadicAdd p q) = dyadicToMv p + dyadicToMv q
  | [], q => by simp [dyadicAdd]
  | (m₁, c₁) :: t₁, q => dyadicToMv_addCons m₁ c₁ t₁ (dyadicAdd t₁) (dyadicToMv_add t₁) q

/-- Negate a `DyadicPoly`. -/
def dyadicNeg (p : DyadicPoly) : DyadicPoly := p.map fun mc ↦ (mc.1, negDyadic mc.2)

theorem dyadicToMv_neg : ∀ p : DyadicPoly, dyadicToMv (dyadicNeg p) = -dyadicToMv p
  | [] => by simp [dyadicNeg]
  | (m, c) :: t => by
    simp only [dyadicNeg, List.map_cons, dyadicToMv_cons]
    rw [← dyadicNeg, dyadicToMv_neg t, dyadicToRat_negDyadic, map_neg]; ring

/-- Subtract two `DyadicPoly`s. -/
def dyadicSub (p q : DyadicPoly) : DyadicPoly := dyadicAdd p (dyadicNeg q)

theorem dyadicToMv_sub (p q : DyadicPoly) :
    dyadicToMv (dyadicSub p q) = dyadicToMv p - dyadicToMv q := by
  rw [dyadicSub, dyadicToMv_add, dyadicToMv_neg, sub_eq_add_neg]

/-- Scale a `DyadicPoly` by a `Dyadic` constant. -/
def dyadicSmul (r : Dyadic) (p : DyadicPoly) : DyadicPoly :=
  if r.1 == 0 then [] else p.map fun mc ↦ (mc.1, mulDyadic r mc.2)

theorem dyadicToMv_smul (r : Dyadic) (p : DyadicPoly) :
    dyadicToMv (dyadicSmul r p) = C (dyadicToRat r) * dyadicToMv p := by
  unfold dyadicSmul; split_ifs with hr
  · simp [show dyadicToRat r = 0 by simp [dyadicToRat, beq_iff_eq.mp hr]]
  · induction p with
    | nil => simp
    | cons mc t ih =>
      rcases mc with ⟨m, c⟩
      simp only [List.map_cons, dyadicToMv_cons, ih, dyadicToRat_mulDyadic, map_mul]; ring

private def dyadicMulTerm (m : Mono) (c : Dyadic) (q : DyadicPoly) : DyadicPoly :=
  if c.1 == 0 then [] else q.map fun mc ↦ (mulMono m mc.1, mulDyadic c mc.2)

private lemma dyadicToMv_mulTerm (m : Mono) (c : Dyadic) (q : DyadicPoly) :
    dyadicToMv (dyadicMulTerm m c q) = (C (dyadicToRat c) * monoToMv m) * dyadicToMv q := by
  unfold dyadicMulTerm; split_ifs with hc
  · simp [show dyadicToRat c = 0 by simp [dyadicToRat, beq_iff_eq.mp hc]]
  · induction q with
    | nil => simp
    | cons mc t ih =>
      rcases mc with ⟨m', c'⟩
      simp only [List.map_cons, dyadicToMv_cons, ih, monoToMv_mulMono, dyadicToRat_mulDyadic,
        map_mul]; ring

private lemma dyadicToMv_foldl_hom (g : MvPolynomial ℕ ℚ →+ MvPolynomial ℕ ℚ)
    (f : Mono × Dyadic → DyadicPoly)
    (hf : ∀ mc, dyadicToMv (f mc) = g (C (dyadicToRat mc.2) * monoToMv mc.1)) :
    ∀ p acc : DyadicPoly,
      dyadicToMv (p.foldl (fun acc mc ↦ dyadicAdd acc (f mc)) acc) =
        dyadicToMv acc + g (dyadicToMv p)
  | [], acc => by simp
  | (m, c) :: t, acc => by
    simp only [List.foldl_cons, dyadicToMv_foldl_hom g f hf t, dyadicToMv_add, hf (m, c),
      dyadicToMv_cons, map_add]; ring

/-- Multiply two `DyadicPoly`s. -/
def dyadicMul (p q : DyadicPoly) : DyadicPoly :=
  p.foldl (fun acc mc ↦ dyadicAdd acc (dyadicMulTerm mc.1 mc.2 q)) []

theorem dyadicToMv_mul (p q : DyadicPoly) :
    dyadicToMv (dyadicMul p q) = dyadicToMv p * dyadicToMv q := by
  simpa [dyadicMul] using
    dyadicToMv_foldl_hom (AddMonoidHom.mulRight (dyadicToMv q))
      (fun mc ↦ dyadicMulTerm mc.1 mc.2 q) (fun mc ↦ dyadicToMv_mulTerm mc.1 mc.2 q) p []

private def dyadicMulX (k : ℕ) (p : DyadicPoly) : DyadicPoly :=
  p.map fun mc ↦ (mulMono [(k, 1)] mc.1, mc.2)

private lemma dyadicToMv_mulX (k : ℕ) (p : DyadicPoly) :
    dyadicToMv (dyadicMulX k p) = X k * dyadicToMv p := by
  induction p with
  | nil => simp [dyadicMulX]
  | cons mc t ih =>
    rcases mc with ⟨m, c⟩
    simp only [dyadicMulX, List.map_cons, dyadicToMv_cons] at ih ⊢
    rw [ih, monoToMv_mulMono, monoToMv_cons, monoToMv_nil, pow_one, mul_one]; ring

private def monoDeriv : Mono → DyadicPoly
  | [] => []
  | (v, e) :: t =>
    let term1 : DyadicPoly :=
      if e == 0 then []
      else [(if e == 1 then mulMono [(v + 1, 1)] t else (v, e - 1) :: mulMono [(v + 1, 1)] t,
        dyadicOfInt (e : ℤ))]
    dyadicAdd term1 ((monoDeriv t).map fun mc ↦ (mulMono [(v, e)] mc.1, mc.2))

private lemma dyadicToMv_monoDeriv :
    ∀ m : Mono, dyadicToMv (monoDeriv m) = jetDeriv ℚ (monoToMv m)
  | [] => by simp [monoDeriv]
  | (v, e) :: t => by
    unfold monoDeriv
    have hmap : dyadicToMv ((monoDeriv t).map fun mc ↦ (mulMono [(v, e)] mc.1, mc.2)) =
        X v ^ e * dyadicToMv (monoDeriv t) := by
      induction monoDeriv t with
      | nil => simp
      | cons mc xs ih =>
        rcases mc with ⟨m', c'⟩
        simp only [List.map_cons, dyadicToMv_cons, ih, monoToMv_mulMono, monoToMv_cons,
          monoToMv_nil, mul_one]; ring
    rw [dyadicToMv_add, hmap, dyadicToMv_monoDeriv t, monoToMv_cons, (jetDeriv ℚ).leibniz,
      smul_eq_mul, smul_eq_mul, (jetDeriv ℚ).leibniz_pow, jetDeriv_X, smul_eq_mul, nsmul_eq_mul,
      add_comm (X v ^ e * jetDeriv ℚ (monoToMv t))]
    congr 1; split_ifs with he0 he1
    · obtain rfl : e = 0 := beq_iff_eq.mp he0; simp
    · obtain rfl : e = 1 := beq_iff_eq.mp he1; simp [dyadicToRat_ofInt, monoToMv_mulMono]; ring
    · simp only [dyadicToMv_cons, dyadicToMv_nil, add_zero, dyadicToRat_ofInt, Int.cast_natCast,
        ← MvPolynomial.C_eq_natCast, monoToMv_cons, monoToMv_mulMono, monoToMv_nil, pow_one,
        mul_one]; ring

/-- Compute `jetDeriv` on a `DyadicPoly`. -/
def dyadicJetDeriv (p : DyadicPoly) : DyadicPoly :=
  p.foldl (fun acc mc ↦ dyadicAdd acc (dyadicSmul mc.2 (monoDeriv mc.1))) []

theorem dyadicToMv_jetDeriv (p : DyadicPoly) :
    dyadicToMv (dyadicJetDeriv p) = jetDeriv ℚ (dyadicToMv p) := by
  simpa [dyadicJetDeriv] using dyadicToMv_foldl_hom (jetDeriv ℚ).toAddMonoidHom
    (fun mc ↦ dyadicSmul mc.2 (monoDeriv mc.1))
    (fun mc ↦ by simp [dyadicToMv_smul, dyadicToMv_monoDeriv, (jetDeriv ℚ).leibniz, smul_eq_mul])
    p []

/-- Compute `opD ℚ α` on a `DyadicPoly`. -/
def dyadicOpD (α : ℤ) (p : DyadicPoly) : DyadicPoly :=
  dyadicSub (dyadicMulX 0 (dyadicJetDeriv p)) (dyadicSmul (dyadicOfInt α) (dyadicMulX 1 p))

theorem dyadicToMv_opD (α : ℤ) (p : DyadicPoly) :
    dyadicToMv (dyadicOpD α p) = opD ℚ α (dyadicToMv p) := by
  rw [dyadicOpD, dyadicToMv_sub, dyadicToMv_mulX, dyadicToMv_jetDeriv,
    dyadicToMv_smul, dyadicToRat_ofInt, dyadicToMv_mulX, opD_apply, MvPolynomial.smul_eq_C_mul]

private def dyadicPow (q : DyadicPoly) : ℕ → DyadicPoly
  | 0 => dyadicOne
  | e + 1 => dyadicMul q (dyadicPow q e)

private lemma dyadicToMv_pow (q : DyadicPoly) :
    ∀ e : ℕ, dyadicToMv (dyadicPow q e) = dyadicToMv q ^ e
  | 0 => by simp [dyadicPow]
  | e + 1 => by rw [dyadicPow, dyadicToMv_mul, dyadicToMv_pow q e, pow_succ']

private def dyadicMonoEval (r : ℕ → DyadicPoly) : Mono → DyadicPoly
  | [] => dyadicOne
  | (v, e) :: t =>
    if v == 0 then dyadicMonoEval r t else dyadicMul (dyadicPow (r v) e) (dyadicMonoEval r t)

private lemma dyadicToMv_monoEval {r : ℕ → DyadicPoly} (hr0 : dyadicToMv (r 0) = 1) :
    ∀ m : Mono, dyadicToMv (dyadicMonoEval r m) =
      MvPolynomial.eval₂ MvPolynomial.C (fun k ↦ dyadicToMv (r k)) (monoToMv m)
  | [] => by simp [dyadicMonoEval]
  | (v, e) :: t => by
    unfold dyadicMonoEval; split_ifs with hv
    · obtain rfl : v = 0 := beq_iff_eq.mp hv; simp [dyadicToMv_monoEval hr0 t, hr0]
    · simp [dyadicToMv_mul, dyadicToMv_pow, dyadicToMv_monoEval hr0 t]

/-- Substitute `X_0 ↦ 1, X_k ↦ r k` (`k ≥ 1`) in a `DyadicPoly`. -/
def dyadicEvalVars (r : ℕ → DyadicPoly) (p : DyadicPoly) : DyadicPoly :=
  p.foldl (fun acc mc ↦ dyadicAdd acc (dyadicSmul mc.2 (dyadicMonoEval r mc.1))) []

theorem dyadicToMv_evalVars {r : ℕ → DyadicPoly} (hr0 : dyadicToMv (r 0) = 1)
    (p : DyadicPoly) :
    dyadicToMv (dyadicEvalVars r p) =
      MvPolynomial.eval₂ MvPolynomial.C (fun k ↦ dyadicToMv (r k)) (dyadicToMv p) := by
  simpa [dyadicEvalVars] using dyadicToMv_foldl_hom
    (MvPolynomial.eval₂Hom MvPolynomial.C fun k ↦ dyadicToMv (r k)).toAddMonoidHom
    (fun mc ↦ dyadicSmul mc.2 (dyadicMonoEval r mc.1))
    (fun mc ↦ by simp [dyadicToMv_smul, dyadicToMv_monoEval hr0]) p []

/-- Explicit sparse multivariate polynomial over `ℚ` stored as `(mono, num, den)` tuples. -/
abbrev SparsePoly : Type := List (Mono × (ℤ × ℕ))

/-- Interpret a `SparsePoly` inside `MvPolynomial ℕ ℚ`. -/
noncomputable def toMvPoly : SparsePoly → MvPolynomial ℕ ℚ
  | [] => 0
  | (m, a, d) :: t => MvPolynomial.C ((a : ℚ) / (d : ℚ)) * monoToMv m + toMvPoly t

theorem toMvPoly_def (p : SparsePoly) : toMvPoly p = match p with
    | [] => 0 | (m, a, d) :: t => MvPolynomial.C ((a : ℚ) / (d : ℚ)) * monoToMv m + toMvPoly t := by
  cases p <;> rfl

@[simp] theorem toMvPoly_nil : toMvPoly [] = 0 := by rfl
@[simp] theorem toMvPoly_cons (m : Mono) (a : ℤ) (d : ℕ) (t : SparsePoly) :
    toMvPoly ((m, a, d) :: t) = MvPolynomial.C ((a : ℚ) / (d : ℚ)) * monoToMv m + toMvPoly t := by
  rfl

/-- Convert a normalized `DyadicPoly` to `SparsePoly` by expanding `2 ^ exp`. -/
def dyadicToSparse (p : DyadicPoly) : SparsePoly :=
  p.map fun mc ↦ (mc.1, (mc.2.1, 2 ^ mc.2.2))

theorem toMvPoly_dyadicToSparse : ∀ p : DyadicPoly, toMvPoly (dyadicToSparse p) = dyadicToMv p
  | [] => by simp [dyadicToSparse]
  | (m, a, k) :: t => by
    simp only [dyadicToSparse, List.map_cons, toMvPoly_cons, dyadicToMv_cons, dyadicToRat,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← dyadicToSparse, toMvPoly_dyadicToSparse t]

private lemma list_foldl_congr {α β : Type*} {f g : β → α → β} :
    ∀ (l : List α) (b : β), (∀ acc a, a ∈ l → f acc a = g acc a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | x :: xs, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h b x (by simp)]
    exact list_foldl_congr xs _ fun acc a ha ↦ h acc a (by simp [ha])

private lemma sum_list_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      sum_list_map_range f n, Finset.sum_range_succ]

private lemma sum_range_succ_eq_Ico {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ((List.range m).map fun k ↦ f (k + 1)).sum = ∑ i ∈ Finset.Ico 1 (m + 1), f i := by
  rw [sum_list_map_range]
  exact Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega),
      Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1⟩) (fun _ _ ↦ rfl)

private lemma dyadicToMv_foldl_add_list {ι : Type*} (f : ι → DyadicPoly) :
    ∀ (l : List ι) (acc : DyadicPoly),
      dyadicToMv (l.foldl (fun acc x ↦ dyadicAdd acc (f x)) acc) =
        dyadicToMv acc + (l.map fun x ↦ dyadicToMv (f x)).sum
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, dyadicToMv_foldl_add_list f xs, dyadicToMv_add,
      List.map_cons, List.sum_cons]; ring

private def scanStep (base : DyadicPoly) (step : (ℕ → DyadicPoly) → ℕ → DyadicPoly) :
    ℕ → List DyadicPoly
  | 0 => [base]
  | m + 1 => scanStep base step m ++ [step (fun a ↦ (scanStep base step m).getD a []) m]

private lemma scanStep_length (base : DyadicPoly) (step : (ℕ → DyadicPoly) → ℕ → DyadicPoly) :
    ∀ n : ℕ, (scanStep base step n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp [scanStep, scanStep_length base step n]

private lemma scanStep_getD_le (base : DyadicPoly) (step : (ℕ → DyadicPoly) → ℕ → DyadicPoly) :
    ∀ {n k : ℕ}, k ≤ n → (scanStep base step n).getD k [] = (scanStep base step k).getD k []
  | 0, k, hk => by simp [Nat.le_zero.mp hk]
  | n + 1, k, hk => by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hlen : k < (scanStep base step n).length := by rw [scanStep_length]; omega
      change (scanStep base step n ++ [_]).getD k [] = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen,
        ← List.getD_eq_getElem?_getD, scanStep_getD_le base step (Nat.lt_succ_iff.mp hlt)]

private lemma scanStep_succ (base : DyadicPoly) (step : (ℕ → DyadicPoly) → ℕ → DyadicPoly)
    (m : ℕ) (hcongr : ∀ f g, (∀ a ≤ m, f a = g a) → step f m = step g m) :
    (scanStep base step (m + 1)).getD (m + 1) [] =
      step (fun a ↦ (scanStep base step a).getD a []) m := by
  change (scanStep base step m ++ [step (fun a ↦ (scanStep base step m).getD a []) m]).getD
    (m + 1) [] = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [scanStep_length]),
    scanStep_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  exact hcongr _ _ fun a ha ↦ scanStep_getD_le base step ha

private def dyadicHJStep (prev : ℕ → DyadicPoly) (m : ℕ) : DyadicPoly :=
  let sum1 := (List.range (m + 1)).foldl (fun acc (a : ℕ) ↦ dyadicAdd acc
    (dyadicMul (dyadicOpD (2 * (a : ℤ) - 1) (prev a))
      (dyadicOpD (2 * ((m - a : ℕ) : ℤ) - 1) (prev (m - a))))) []
  let sum2 := (List.range m).foldl
    (fun acc k ↦ dyadicAdd acc (dyadicMul (prev (k + 1)) (prev (m + 1 - (k + 1))))) []
  dyadicSmul (1, 1) (dyadicSub sum1 sum2)

private def dyadicHJ (n : ℕ) : DyadicPoly := (scanStep dyadicOne dyadicHJStep n).getD n []

private lemma dyadicHJStep_congr {f g : ℕ → DyadicPoly} {m : ℕ}
    (h : ∀ a ≤ m, f a = g a) : dyadicHJStep f m = dyadicHJStep g m := by
  unfold dyadicHJStep; dsimp only; congr 2
  · refine list_foldl_congr _ [] fun acc a ha ↦ ?_
    have ham : a ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp ha)
    rw [h a ham, h (m - a) (Nat.sub_le m a)]
  · refine list_foldl_congr _ [] fun acc k hk ↦ ?_
    have hkm : k < m := List.mem_range.mp hk
    rw [h (k + 1) (by omega), h (m + 1 - (k + 1)) (by omega)]

private lemma dyadicHJ_succ (m : ℕ) : dyadicHJ (m + 1) = dyadicHJStep dyadicHJ m :=
  scanStep_succ dyadicOne dyadicHJStep m fun _ _ h ↦ dyadicHJStep_congr h

private lemma dyadicToMv_dyadicHJ (n : ℕ) : dyadicToMv (dyadicHJ n) = hjPoly n := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero => simp [dyadicHJ, scanStep]
  | succ m =>
    rw [dyadicHJ_succ, dyadicHJStep, dyadicToMv_smul, dyadicToMv_sub, dyadicToMv_foldl_add_list,
      dyadicToMv_foldl_add_list, dyadicToMv_nil, zero_add, zero_add]
    have hsum1 : ((List.range (m + 1)).map fun (a : ℕ) ↦ dyadicToMv
        (dyadicMul (dyadicOpD (2 * (a : ℤ) - 1) (dyadicHJ a))
          (dyadicOpD (2 * ((m - a : ℕ) : ℤ) - 1) (dyadicHJ (m - a))))).sum =
        ∑ a ∈ Finset.antidiagonal m,
          opD ℚ (2 * (a.1 : ℤ) - 1) (hjPoly a.1) * opD ℚ (2 * (a.2 : ℤ) - 1) (hjPoly a.2) := by
      rw [sum_antidiagonal_eq_range, sum_list_map_range]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [dyadicToMv_mul, dyadicToMv_opD, dyadicToMv_opD, ih a (by omega), ih (m - a) (by omega)]
    have hsum2 : ((List.range m).map fun k ↦
          dyadicToMv (dyadicMul (dyadicHJ (k + 1)) (dyadicHJ (m + 1 - (k + 1))))).sum =
        ∑ i ∈ Finset.Ico 1 (m + 1), hjPoly i * hjPoly (m + 1 - i) := by
      rw [sum_range_succ_eq_Ico
        (fun i ↦ dyadicToMv (dyadicMul (dyadicHJ i) (dyadicHJ (m + 1 - i))))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_Ico.mp hi
      rw [dyadicToMv_mul, ih i hi'.2, ih (m + 1 - i) (by omega)]
    have hrec := hjPoly_sq_recurrence (by omega : 1 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hrec
    rw [hsum1, hsum2, ← hrec, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      show dyadicToRat (1, 1) * 2 = 1 by simp [dyadicToRat], map_one, one_mul]

private def dyadicRStep (prev : ℕ → DyadicPoly) (m : ℕ) : DyadicPoly :=
  let lead : DyadicPoly := [(if m == 0 then [(1, 1)] else [(0, m), (m + 1, 1)], (1, 0))]
  let sum := (List.range m).foldl (fun acc k ↦ dyadicAdd acc
    (dyadicSmul (dyadicOfInt (Nat.choose (m + 1) (k + 1) : ℤ))
      (dyadicMul (prev (k + 1)) (prev (m + 1 - (k + 1)))))) []
  dyadicSmul (1, 1) (dyadicSub lead sum)

private def dyadicR (n : ℕ) : DyadicPoly := (scanStep dyadicOne dyadicRStep n).getD n []

private lemma dyadicRStep_congr {f g : ℕ → DyadicPoly} {m : ℕ}
    (h : ∀ a ≤ m, f a = g a) : dyadicRStep f m = dyadicRStep g m := by
  unfold dyadicRStep; dsimp only; congr 2
  refine list_foldl_congr _ [] fun acc k hk ↦ ?_
  have hkm : k < m := List.mem_range.mp hk
  rw [h (k + 1) (by omega), h (m + 1 - (k + 1)) (by omega)]

private lemma dyadicR_succ (m : ℕ) : dyadicR (m + 1) = dyadicRStep dyadicR m :=
  scanStep_succ dyadicOne dyadicRStep m fun _ _ h ↦ dyadicRStep_congr h

private lemma dyadicToMv_dyadicR (n : ℕ) : dyadicToMv (dyadicR n) = sqrtJetPoly n := by
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero => simp [dyadicR, scanStep]
  | succ m =>
    rw [dyadicR_succ, dyadicRStep, dyadicToMv_smul, dyadicToMv_sub, dyadicToMv_foldl_add_list,
      dyadicToMv_nil, zero_add]
    have hlead : dyadicToMv [(if m == 0 then [(1, 1)] else [(0, m), (m + 1, 1)], (1, 0))] =
        X 0 ^ m * X (m + 1) := by cases m <;> simp [dyadicToRat]
    have hsum : ((List.range m).map fun k ↦ dyadicToMv
          (dyadicSmul (dyadicOfInt (Nat.choose (m + 1) (k + 1) : ℤ))
            (dyadicMul (dyadicR (k + 1)) (dyadicR (m + 1 - (k + 1)))))).sum =
        ∑ i ∈ Finset.Ico 1 (m + 1),
          (Nat.choose (m + 1) i : ℚ) • (sqrtJetPoly i * sqrtJetPoly (m + 1 - i)) := by
      rw [sum_range_succ_eq_Ico (fun i ↦ dyadicToMv (dyadicSmul
        (dyadicOfInt (Nat.choose (m + 1) i : ℤ)) (dyadicMul (dyadicR i) (dyadicR (m + 1 - i)))))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_Ico.mp hi
      rw [dyadicToMv_smul, dyadicToRat_ofInt, dyadicToMv_mul, ih i hi'.2,
        ih (m + 1 - i) (by omega), Int.cast_natCast, MvPolynomial.smul_eq_C_mul]
    have hrec := sqrtJetPoly_sq_recurrence (by omega : 1 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hrec
    rw [hlead, hsum, ← hrec, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      show dyadicToRat (1, 1) * 2 = 1 by simp [dyadicToRat], map_one, one_mul]

private def dyadicS (n : ℕ) : DyadicPoly := dyadicEvalVars dyadicR (dyadicHJ n)

private lemma dyadicToMv_dyadicS (n : ℕ) : dyadicToMv (dyadicS n) = ratJetPoly n := by
  have hr0 : dyadicToMv (dyadicR 0) = 1 := by simp [dyadicToMv_dyadicR 0]
  rw [dyadicS, dyadicToMv_evalVars hr0, dyadicToMv_dyadicHJ, ratJetPoly_def]
  simp only [dyadicToMv_dyadicR]


/-! ### 3. Explicit Tables `Q₀..Q₁₀` and `S₀..S₁₀` / `v₀..v₁₀` (`Appendix B`) -/

/-- Normalized sparse representation of the explicit Hamilton–Jacobi polynomials `Q₀ .. Q₁₀`. -/
def explicitQ : Fin 11 → SparsePoly
  | 0 => [([],1,1)]
  | 1 => [([(1,2)],1,2)]
  | 2 => [([(1,4)],-5,8),([(0,1),(1,2),(2,1)],1,1)]
  | 3 => [([(1,6)],37,16),([(0,1),(1,4),(2,1)],-11,2),([(0,2),(1,2),(2,2)],5,2),
  ([(0,2),(1,3),(3,1)],1,1)]
  | 4 => [([(1,8)],-1773,128),([(0,1),(1,6),(2,1)],347,8),([(0,2),(1,4),(2,2)],-147,4),
  ([(0,2),(1,5),(3,1)],-19,2),([(0,3),(1,2),(2,3)],7,1),([(0,3),(1,3),(2,1),(3,1)],9,1),
  ([(0,3),(1,4),(4,1)],1,1)]
  | 5 => [([(1,10)],28895,256),([(0,1),(1,8),(2,1)],-6983,16),([(0,2),(1,6),(2,2)],8543,16),
  ([(0,2),(1,7),(3,1)],819,8),([(0,3),(1,4),(2,3)],-222,1),([(0,3),(1,5),(2,1),(3,1)],-359,2),
  ([(0,3),(1,6),(4,1)],-29,2),([(0,4),(1,2),(2,4)],21,1),([(0,4),(1,3),(2,2),(3,1)],58,1),
  ([(0,4),(1,4),(3,2)],19,2),([(0,4),(1,4),(2,1),(4,1)],14,1),([(0,4),(1,5),(5,1)],1,1)]
  | 6 => [([(1,12)],-1181457,1024),([(0,1),(1,10),(2,1)],677619,128),
  ([(0,2),(1,8),(2,2)],-269319,32),([(0,2),(1,9),(3,1)],-20567,16),([(0,3),(1,6),(2,3)],43575,8),
  ([(0,3),(1,7),(2,1),(3,1)],25843,8),([(0,3),(1,8),(4,1)],1647,8),([(0,4),(1,4),(2,4)],-10217,8),
  ([(0,4),(1,5),(2,2),(3,1)],-4315,2),([(0,4),(1,6),(3,2)],-981,4),
  ([(0,4),(1,6),(2,1),(4,1)],-369,1),([(0,4),(1,7),(5,1)],-41,2),([(0,5),(1,2),(2,5)],66,1),
  ([(0,5),(1,3),(2,3),(3,1)],327,1),([(0,5),(1,4),(2,1),(3,2)],171,1),
  ([(0,5),(1,4),(2,2),(4,1)],129,1),([(0,5),(1,5),(3,1),(4,1)],34,1),
  ([(0,5),(1,5),(2,1),(5,1)],20,1),([(0,5),(1,6),(6,1)],1,1)]
  | 7 => [([(1,14)],28933037,2048),([(0,1),(1,12),(2,1)],-19165717,256),
  ([(0,2),(1,10),(2,2)],37359855,256),([(0,2),(1,11),(3,1)],2374083,128),
  ([(0,3),(1,8),(2,3)],-1026471,8),([(0,3),(1,9),(2,1),(3,1)],-963939,16),
  ([(0,3),(1,10),(4,1)],-50853,16),([(0,4),(1,6),(2,4)],799577,16),
  ([(0,4),(1,7),(2,2),(3,1)],122417,2),([(0,4),(1,8),(3,2)],85481,16),
  ([(0,4),(1,8),(2,1),(4,1)],32609,4),([(0,4),(1,9),(5,1)],2975,8),([(0,5),(1,4),(2,5)],-14301,2),
  ([(0,5),(1,5),(2,3),(3,1)],-21075,1),([(0,5),(1,6),(2,1),(3,2)],-7486,1),
  ([(0,5),(1,6),(2,2),(4,1)],-5735,1),([(0,5),(1,7),(3,1),(4,1)],-1120,1),
  ([(0,5),(1,7),(2,1),(5,1)],-677,1),([(0,5),(1,8),(6,1)],-55,2),([(0,6),(1,2),(2,6)],429,2),
  ([(0,6),(1,3),(2,4),(3,1)],1719,1),([(0,6),(1,4),(2,2),(3,2)],1917,1),
  ([(0,6),(1,4),(2,3),(4,1)],988,1),([(0,6),(1,5),(3,3)],180,1),
  ([(0,6),(1,5),(2,1),(3,1),(4,1)],824,1),([(0,6),(1,5),(2,2),(5,1)],250,1),
  ([(0,6),(1,6),(4,2)],69,2),([(0,6),(1,6),(3,1),(5,1)],55,1),([(0,6),(1,6),(2,1),(6,1)],27,1),
  ([(0,6),(1,7),(7,1)],1,1)]
  | 8 => [([(1,16)],-6591947773,32768),([(0,1),(1,14),(2,1)],1236367727,1024),
  ([(0,2),(1,12),(2,2)],-1424076061,512),([(0,2),(1,13),(3,1)],-77550429,256),
  ([(0,3),(1,10),(2,3)],395323017,128),([(0,3),(1,11),(2,1),(3,1)],153843435,128),
  ([(0,3),(1,12),(4,1)],6933787,128),([(0,4),(1,8),(2,4)],-108856779,64),
  ([(0,4),(1,9),(2,2),(3,1)],-26217965,16),([(0,4),(1,10),(3,2)],-3720065,32),
  ([(0,4),(1,10),(2,1),(4,1)],-1433753,8),([(0,4),(1,11),(5,1)],-111185,16),
  ([(0,5),(1,6),(2,5)],3429947,8),([(0,5),(1,7),(2,3),(3,1)],7241243,8),
  ([(0,5),(1,8),(2,1),(3,2)],1954939,8),([(0,5),(1,8),(2,2),(4,1)],1513777,8),
  ([(0,5),(1,9),(3,1),(4,1)],117565,4),([(0,5),(1,9),(2,1),(5,1)],18117,1),
  ([(0,5),(1,10),(6,1)],4971,8),([(0,6),(1,4),(2,6)],-157549,4),
  ([(0,6),(1,5),(2,4),(3,1)],-365341,2),([(0,6),(1,6),(2,2),(3,2)],-541547,4),
  ([(0,6),(1,6),(2,3),(4,1)],-70445,1),([(0,6),(1,7),(3,3)],-18469,2),
  ([(0,6),(1,7),(2,1),(3,1),(4,1)],-42828,1),([(0,6),(1,7),(2,2),(5,1)],-26545,2),
  ([(0,6),(1,8),(4,2)],-5639,4),([(0,6),(1,8),(3,1),(5,1)],-4531,2),
  ([(0,6),(1,8),(2,1),(6,1)],-2289,2),([(0,6),(1,9),(7,1)],-71,2),([(0,7),(1,2),(2,7)],715,1),
  ([(0,7),(1,3),(2,5),(3,1)],8665,1),([(0,7),(1,4),(2,3),(3,2)],17204,1),
  ([(0,7),(1,4),(2,4),(4,1)],6821,1),([(0,7),(1,5),(2,1),(3,3)],5131,1),
  ([(0,7),(1,5),(2,2),(3,1),(4,1)],12020,1),([(0,7),(1,5),(2,3),(5,1)],2510,1),
  ([(0,7),(1,6),(3,2),(4,1)],1406,1),([(0,7),(1,6),(2,1),(4,2)],1078,1),
  ([(0,7),(1,6),(2,1),(3,1),(5,1)],1735,1),([(0,7),(1,6),(2,2),(6,1)],440,1),
  ([(0,7),(1,7),(4,1),(5,1)],125,1),([(0,7),(1,7),(3,1),(6,1)],83,1),
  ([(0,7),(1,7),(2,1),(7,1)],35,1),([(0,7),(1,8),(8,1)],1,1)]
  | 9 => [([(1,18)],213861782587,65536),([(0,1),(1,16),(2,1)],-44761605983,2048),
  ([(0,2),(1,14),(2,2)],118797886803,2048),([(0,2),(1,15),(3,1)],5662417463,1024),
  ([(0,3),(1,12),(2,3)],-622034129,8),([(0,3),(1,13),(2,1),(3,1)],-6619146041,256),
  ([(0,3),(1,14),(4,1)],-260611419,256),([(0,4),(1,10),(2,4)],3557208131,64),
  ([(0,4),(1,11),(2,2),(3,1)],2828141365,64),([(0,4),(1,12),(3,2)],676563673,256),
  ([(0,4),(1,12),(2,1),(4,1)],262801405,64),([(0,4),(1,13),(5,1)],17743131,128),
  ([(0,5),(1,8),(2,5)],-82240313,4),([(0,5),(1,9),(2,3),(3,1)],-135618571,4),
  ([(0,5),(1,10),(2,1),(3,2)],-59158947,8),([(0,5),(1,10),(2,2),(4,1)],-23086241,4),
  ([(0,5),(1,11),(3,1),(4,1)],-2979009,4),([(0,5),(1,11),(2,1),(5,1)],-3727327,8),
  ([(0,5),(1,12),(6,1)],-221603,16),([(0,6),(1,6),(2,6)],14060677,4),
  ([(0,6),(1,7),(2,4),(3,1)],23060981,2),([(0,6),(1,8),(2,2),(3,2)],25706377,4),
  ([(0,6),(1,8),(2,3),(4,1)],3367779,1),([(0,6),(1,9),(3,3)],1379725,4),
  ([(0,6),(1,9),(2,1),(3,1),(4,1)],1614434,1),([(0,6),(1,9),(2,2),(5,1)],1016195,2),
  ([(0,6),(1,10),(4,2)],701519,16),([(0,6),(1,10),(3,1),(5,1)],567145,8),
  ([(0,6),(1,10),(2,1),(6,1)],292737,8),([(0,6),(1,11),(7,1)],7827,8),
  ([(0,7),(1,4),(2,7)],-214728,1),([(0,7),(1,5),(2,5),(3,1)],-1465806,1),
  ([(0,7),(1,6),(2,3),(3,2)],-1892114,1),([(0,7),(1,6),(2,4),(4,1)],-752572,1),
  ([(0,7),(1,7),(2,1),(3,3)],-402698,1),([(0,7),(1,7),(2,2),(3,1),(4,1)],-950720,1),
  ([(0,7),(1,7),(2,3),(5,1)],-201466,1),([(0,7),(1,8),(3,2),(4,1)],-169801,2),
  ([(0,7),(1,8),(2,1),(4,2)],-131719,2),([(0,7),(1,8),(2,1),(3,1),(5,1)],-213375,2),
  ([(0,7),(1,8),(2,2),(6,1)],-55379,2),([(0,7),(1,9),(4,1),(5,1)],-12487,2),
  ([(0,7),(1,9),(3,1),(6,1)],-8385,2),([(0,7),(1,9),(2,1),(7,1)],-3637,2),
  ([(0,7),(1,10),(8,1)],-89,2),([(0,8),(1,2),(2,8)],2431,1),([(0,8),(1,3),(2,6),(3,1)],42496,1),
  ([(0,8),(1,4),(2,4),(3,2)],135438,1),([(0,8),(1,4),(2,5),(4,1)],44100,1),
  ([(0,8),(1,5),(2,2),(3,3)],85672,1),([(0,8),(1,5),(2,3),(3,1),(4,1)],137052,1),
  ([(0,8),(1,5),(2,4),(5,1)],22176,1),([(0,8),(1,6),(3,4)],10685,2),
  ([(0,8),(1,6),(2,1),(3,2),(4,1)],50538,1),([(0,8),(1,6),(2,2),(4,2)],39571,2),
  ([(0,8),(1,6),(2,2),(3,1),(5,1)],32151,1),([(0,8),(1,6),(2,3),(6,1)],5619,1),
  ([(0,8),(1,7),(3,1),(4,2)],3957,1),([(0,8),(1,7),(3,2),(5,1)],3204,1),
  ([(0,8),(1,7),(2,1),(4,1),(5,1)],4922,1),([(0,8),(1,7),(2,1),(3,1),(6,1)],3312,1),
  ([(0,8),(1,7),(2,2),(7,1)],721,1),([(0,8),(1,8),(5,2)],251,2),([(0,8),(1,8),(4,1),(6,1)],209,1),
  ([(0,8),(1,8),(3,1),(7,1)],119,1),([(0,8),(1,8),(2,1),(8,1)],44,1),([(0,8),(1,9),(9,1)],1,1)]
  | 10 => [([(1,20)],-15567784510059,262144),([(0,1),(1,18),(2,1)],14377260617795,32768),
  ([(0,2),(1,16),(2,2)],-5393824549071,4096),([(0,2),(1,17),(3,1)],-228637979167,2048),
  ([(0,3),(1,14),(2,3)],2116195323375,1024),([(0,3),(1,15),(2,1),(3,1)],614576237127,1024),
  ([(0,3),(1,16),(4,1)],21490971643,1024),([(0,4),(1,12),(2,4)],-1862997228891,1024),
  ([(0,4),(1,13),(2,2),(3,1)],-315433939225,256),([(0,4),(1,14),(3,2)],-32623871227,512),
  ([(0,4),(1,14),(2,1),(4,1)],-12750162103,128),([(0,4),(1,15),(5,1)],-762737935,256),
  ([(0,5),(1,10),(2,5)],28683710727,32),([(0,5),(1,11),(2,3),(3,1)],155422675633,128),
  ([(0,5),(1,12),(2,1),(3,2)],28460434021,128),([(0,5),(1,12),(2,2),(4,1)],22347970303,128),
  ([(0,5),(1,13),(3,1),(4,1)],1233663527,64),([(0,5),(1,13),(2,1),(5,1)],390380533,32),
  ([(0,5),(1,14),(6,1)],40999155,128),([(0,6),(1,8),(2,6)],-1863626829,8),
  ([(0,6),(1,9),(2,4),(3,1)],-4739625715,8),([(0,6),(1,10),(2,2),(3,2)],-8482334789,32),
  ([(0,6),(1,10),(2,3),(4,1)],-1117333047,8),([(0,6),(1,11),(3,3)],-187838583,16),
  ([(0,6),(1,11),(2,1),(3,1),(4,1)],-55321742,1),([(0,6),(1,11),(2,2),(5,1)],-281870691,16),
  ([(0,6),(1,12),(4,2)],-40950891,32),([(0,6),(1,12),(3,1),(5,1)],-33267771,16),
  ([(0,6),(1,12),(2,1),(6,1)],-17461149,16),([(0,6),(1,13),(7,1)],-410763,16),
  ([(0,7),(1,6),(2,7)],55821327,2),([(0,7),(1,7),(2,5),(3,1)],132974554,1),
  ([(0,7),(1,8),(2,3),(3,2)],510649451,4),([(0,7),(1,8),(2,4),(4,1)],50945645,1),
  ([(0,7),(1,9),(2,1),(3,3)],169442771,8),([(0,7),(1,9),(2,2),(3,1),(4,1)],50294115,1),
  ([(0,7),(1,9),(2,3),(5,1)],43106169,4),([(0,7),(1,10),(3,2),(4,1)],3636387,1),
  ([(0,7),(1,10),(2,1),(4,2)],2844442,1),([(0,7),(1,10),(2,1),(3,1),(5,1)],37046737,8),
  ([(0,7),(1,10),(2,2),(6,1)],4892157,4),([(0,7),(1,11),(4,1),(5,1)],1826639,8),
  ([(0,7),(1,11),(3,1),(6,1)],1237553,8),([(0,7),(1,11),(2,1),(7,1)],548633,8),
  ([(0,7),(1,12),(8,1)],11759,8),([(0,8),(1,4),(2,8)],-4650921,4),
  ([(0,8),(1,5),(2,6),(3,1)],-11151514,1),([(0,8),(1,6),(2,4),(3,2)],-22602272,1),
  ([(0,8),(1,6),(2,5),(4,1)],-7333184,1),([(0,8),(1,7),(2,2),(3,3)],-10019604,1),
  ([(0,8),(1,7),(2,3),(3,1),(4,1)],-16061372,1),([(0,8),(1,7),(2,4),(5,1)],-2618948,1),
  ([(0,8),(1,8),(3,4)],-3747879,8),([(0,8),(1,8),(2,1),(3,2),(4,1)],-4458696,1),
  ([(0,8),(1,8),(2,2),(4,2)],-1758348,1),([(0,8),(1,8),(2,2),(3,1),(5,1)],-2871173,1),
  ([(0,8),(1,8),(2,3),(6,1)],-510501,1),([(0,8),(1,9),(3,1),(4,2)],-278425,1),
  ([(0,8),(1,9),(3,2),(5,1)],-453409,2),([(0,8),(1,9),(2,1),(4,1),(5,1)],-352021,1),
  ([(0,8),(1,9),(2,1),(3,1),(6,1)],-239099,1),([(0,8),(1,9),(2,2),(7,1)],-53281,1),
  ([(0,8),(1,10),(5,2)],-30073,4),([(0,8),(1,10),(4,1),(6,1)],-25133,2),
  ([(0,8),(1,10),(3,1),(7,1)],-14489,2),([(0,8),(1,10),(2,1),(8,1)],-2752,1),
  ([(0,8),(1,11),(9,1)],-109,2),([(0,9),(1,2),(2,9)],8398,1),([(0,9),(1,3),(2,7),(3,1)],204492,1),
  ([(0,9),(1,4),(2,5),(3,2)],978132,1),([(0,9),(1,4),(2,6),(4,1)],272676,1),
  ([(0,9),(1,5),(2,3),(3,3)],1095280,1),([(0,9),(1,5),(2,4),(3,1),(4,1)],1347128,1),
  ([(0,9),(1,5),(2,5),(5,1)],180280,1),([(0,9),(1,6),(2,1),(3,4)],216018,1),
  ([(0,9),(1,6),(2,2),(3,2),(4,1)],1045352,1),([(0,9),(1,6),(2,3),(4,2)],278810,1),
  ([(0,9),(1,6),(2,3),(3,1),(5,1)],457440,1),([(0,9),(1,6),(2,4),(6,1)],62008,1),
  ([(0,9),(1,7),(3,3),(4,1)],73740,1),([(0,9),(1,7),(2,1),(3,1),(4,2)],174738,1),
  ([(0,9),(1,7),(2,1),(3,2),(5,1)],142820,1),([(0,9),(1,7),(2,2),(4,1),(5,1)],111780,1),
  ([(0,9),(1,7),(2,2),(3,1),(6,1)],76220,1),([(0,9),(1,7),(2,3),(7,1)],11424,1),
  ([(0,9),(1,8),(4,3)],3991,1),([(0,9),(1,8),(3,1),(4,1),(5,1)],19455,1),
  ([(0,9),(1,8),(3,2),(6,1)],6607,1),([(0,9),(1,8),(2,1),(5,2)],6070,1),
  ([(0,9),(1,8),(2,1),(4,1),(6,1)],10153,1),([(0,9),(1,8),(2,1),(3,1),(7,1)],5866,1),
  ([(0,9),(1,8),(2,2),(8,1)],1118,1),([(0,9),(1,9),(5,1),(6,1)],461,1),
  ([(0,9),(1,9),(4,1),(7,1)],329,1),([(0,9),(1,9),(3,1),(8,1)],164,1),
  ([(0,9),(1,9),(2,1),(9,1)],54,1),([(0,9),(1,10),(10,1)],1,1)]

/-- Normalized sparse representation of the explicit polynomials `S₀ .. S₁₀ = X₀^{2n} v_n`. -/
def explicitS : Fin 11 → SparsePoly
  | 0 => [([],1,1)]
  | 1 => [([(1,2)],1,8)]
  | 2 => [([(1,4)],-13,128),([(0,1),(1,2),(2,1)],1,8)]
  | 3 => [([(1,6)],213,1024),([(0,1),(1,4),(2,1)],-27,64),([(0,2),(1,2),(2,2)],5,32),
  ([(0,2),(1,3),(3,1)],1,16)]
  | 4 => [([(1,8)],-21949,32768),([(0,1),(1,6),(2,1)],1907,1024),([(0,2),(1,4),(2,2)],-351,256),
  ([(0,2),(1,5),(3,1)],-45,128),([(0,3),(1,2),(2,3)],7,32),([(0,3),(1,3),(2,1),(3,1)],9,32),
  ([(0,3),(1,4),(4,1)],1,32)]
  | 5 => [([(1,10)],758751,262144),([(0,1),(1,8),(2,1)],-83271,8192),
  ([(0,2),(1,6),(2,2)],45671,4096),([(0,2),(1,7),(3,1)],4327,2048),([(0,3),(1,4),(2,3)],-261,64),
  ([(0,3),(1,5),(2,1),(3,1)],-837,256),([(0,3),(1,6),(4,1)],-67,256),([(0,4),(1,2),(2,4)],21,64),
  ([(0,4),(1,3),(2,2),(3,1)],29,32),([(0,4),(1,4),(3,2)],19,128),([(0,4),(1,4),(2,1),(4,1)],7,32),
  ([(0,4),(1,5),(5,1)],1,64)]
  | 6 => [([(1,12)],-65215177,4194304),([(0,1),(1,10),(2,1)],17242595,262144),
  ([(0,2),(1,8),(2,2)],-3131859,32768),([(0,2),(1,9),(3,1)],-235941,16384),
  ([(0,3),(1,6),(2,3)],228839,4096),([(0,3),(1,7),(2,1),(3,1)],134103,4096),
  ([(0,3),(1,8),(4,1)],8427,4096),([(0,4),(1,4),(2,4)],-23801,2048),
  ([(0,4),(1,5),(2,2),(3,1)],-9965,512),([(0,4),(1,6),(3,2)],-2249,1024),
  ([(0,4),(1,6),(2,1),(4,1)],-211,64),([(0,4),(1,7),(5,1)],-93,512),([(0,5),(1,2),(2,5)],33,64),
  ([(0,5),(1,3),(2,3),(3,1)],327,128),([(0,5),(1,4),(2,1),(3,2)],171,128),
  ([(0,5),(1,4),(2,2),(4,1)],129,128),([(0,5),(1,5),(3,1),(4,1)],17,64),
  ([(0,5),(1,5),(2,1),(5,1)],5,32),([(0,5),(1,6),(6,1)],1,128)]
  | 7 => [([(1,14)],3334526813,33554432),([(0,1),(1,12),(2,1)],-1029318213,2097152),
  ([(0,2),(1,10),(2,2)],929166495,1048576),([(0,2),(1,11),(3,1)],58200075,524288),
  ([(0,3),(1,8),(2,3)],-11726215,16384),([(0,3),(1,9),(2,1),(3,1)],-10863477,32768),
  ([(0,3),(1,10),(4,1)],-563479,32768),([(0,4),(1,6),(2,4)],4148465,16384),
  ([(0,4),(1,7),(2,2),(3,1)],627551,2048),([(0,4),(1,8),(3,2)],433577,16384),
  ([(0,4),(1,8),(2,1),(4,1)],164759,4096),([(0,4),(1,9),(5,1)],14831,8192),
  ([(0,5),(1,4),(2,5)],-33117,1024),([(0,5),(1,5),(2,3),(3,1)],-48377,512),
  ([(0,5),(1,6),(2,1),(3,2)],-533,16),([(0,5),(1,6),(2,2),(4,1)],-13033,512),
  ([(0,5),(1,7),(3,1),(4,1)],-1265,256),([(0,5),(1,7),(2,1),(5,1)],-1525,512),
  ([(0,5),(1,8),(6,1)],-123,1024),([(0,6),(1,2),(2,6)],429,512),
  ([(0,6),(1,3),(2,4),(3,1)],1719,256),([(0,6),(1,4),(2,2),(3,2)],1917,256),
  ([(0,6),(1,4),(2,3),(4,1)],247,64),([(0,6),(1,5),(3,3)],45,64),
  ([(0,6),(1,5),(2,1),(3,1),(4,1)],103,32),([(0,6),(1,5),(2,2),(5,1)],125,128),
  ([(0,6),(1,6),(4,2)],69,512),([(0,6),(1,6),(3,1),(5,1)],55,256),
  ([(0,6),(1,6),(2,1),(6,1)],27,256),([(0,6),(1,7),(7,1)],1,256)]
  | 8 => [([(1,16)],-1577687661981,2147483648),([(0,1),(1,14),(2,1)],139033974807,33554432),
  ([(0,2),(1,12),(2,2)],-74888368881,8388608),([(0,2),(1,13),(3,1)],-4018672971,4194304),
  ([(0,3),(1,10),(2,3)],9664024681,1048576),([(0,3),(1,11),(2,1),(3,1)],3707614707,1048576),
  ([(0,3),(1,12),(4,1)],164027379,1048576),([(0,4),(1,8),(2,4)],-1227426451,262144),
  ([(0,4),(1,9),(2,2),(3,1)],-291667191,65536),([(0,4),(1,10),(3,2)],-40882029,131072),
  ([(0,4),(1,10),(2,1),(4,1)],-7839267,16384),([(0,4),(1,11),(5,1)],-1195773,65536),
  ([(0,5),(1,6),(2,5)],17643971,16384),([(0,5),(1,7),(2,3),(3,1)],36805607,16384),
  ([(0,5),(1,8),(2,1),(3,2)],9831307,16384),([(0,5),(1,8),(2,2),(4,1)],7581045,16384),
  ([(0,5),(1,9),(3,1),(4,1)],583489,8192),([(0,5),(1,9),(2,1),(5,1)],89479,2048),
  ([(0,5),(1,10),(6,1)],24259,16384),([(0,6),(1,4),(2,6)],-363401,4096),
  ([(0,6),(1,5),(2,4),(3,1)],-835327,2048),([(0,6),(1,6),(2,2),(3,2)],-1228903,4096),
  ([(0,6),(1,6),(2,3),(4,1)],-159407,1024),([(0,6),(1,7),(3,3)],-41639,2048),
  ([(0,6),(1,7),(2,1),(3,1),(4,1)],-96323,1024),([(0,6),(1,7),(2,2),(5,1)],-59515,2048),
  ([(0,6),(1,8),(4,2)],-12591,4096),([(0,6),(1,8),(3,1),(5,1)],-10109,2048),
  ([(0,6),(1,8),(2,1),(6,1)],-5093,2048),([(0,6),(1,9),(7,1)],-157,2048),
  ([(0,7),(1,2),(2,7)],715,512),([(0,7),(1,3),(2,5),(3,1)],8665,512),
  ([(0,7),(1,4),(2,3),(3,2)],4301,128),([(0,7),(1,4),(2,4),(4,1)],6821,512),
  ([(0,7),(1,5),(2,1),(3,3)],5131,512),([(0,7),(1,5),(2,2),(3,1),(4,1)],3005,128),
  ([(0,7),(1,5),(2,3),(5,1)],1255,256),([(0,7),(1,6),(3,2),(4,1)],703,256),
  ([(0,7),(1,6),(2,1),(4,2)],539,256),([(0,7),(1,6),(2,1),(3,1),(5,1)],1735,512),
  ([(0,7),(1,6),(2,2),(6,1)],55,64),([(0,7),(1,7),(4,1),(5,1)],125,512),
  ([(0,7),(1,7),(3,1),(6,1)],83,512),([(0,7),(1,7),(2,1),(7,1)],35,512),
  ([(0,7),(1,8),(8,1)],1,512)]
  | 9 => [([(1,18)],105827327217339,17179869184),([(0,1),(1,16),(2,1)],-10475370519711,268435456),
  ([(0,2),(1,14),(2,2)],13099696441515,134217728),([(0,2),(1,15),(3,1)],615304657155,67108864),
  ([(0,3),(1,12),(2,3)],-128691280227,1048576),([(0,3),(1,13),(2,1),(3,1)],-337447157091,8388608),
  ([(0,3),(1,14),(4,1)],-13029980589,8388608),([(0,4),(1,10),(2,4)],85807052791,1048576),
  ([(0,4),(1,11),(2,2),(3,1)],67268613445,1048576),([(0,4),(1,12),(3,2)],15885206489,4194304),
  ([(0,4),(1,12),(2,1),(4,1)],6135385481,1048576),([(0,4),(1,13),(5,1)],406556795,2097152),
  ([(0,5),(1,8),(2,5)],-918217321,32768),([(0,5),(1,9),(2,3),(3,1)],-1494135783,32768),
  ([(0,5),(1,10),(2,1),(3,2)],-643914029,65536),([(0,5),(1,10),(2,2),(4,1)],-249975727,32768),
  ([(0,5),(1,11),(3,1),(4,1)],-498703,512),([(0,5),(1,11),(2,1),(5,1)],-39679391,65536),
  ([(0,5),(1,12),(6,1)],-2323479,131072),([(0,6),(1,6),(2,6)],71881751,16384),
  ([(0,6),(1,7),(2,4),(3,1)],116498187,8192),([(0,6),(1,8),(2,2),(3,2)],128491287,16384),
  ([(0,6),(1,8),(2,3),(4,1)],33517905,8192),([(0,6),(1,9),(3,3)],6831329,16384),
  ([(0,6),(1,9),(2,1),(3,1),(4,1)],15923461,8192),([(0,6),(1,9),(2,2),(5,1)],1246277,2048),
  ([(0,6),(1,10),(4,2)],3420375,65536),([(0,6),(1,10),(3,1),(5,1)],2761245,32768),
  ([(0,6),(1,10),(2,1),(6,1)],1418337,32768),([(0,6),(1,11),(7,1)],37527,32768),
  ([(0,7),(1,4),(2,7)],-123491,512),([(0,7),(1,5),(2,5),(3,1)],-1671363,1024),
  ([(0,7),(1,6),(2,3),(3,2)],-1070609,512),([(0,7),(1,6),(2,4),(4,1)],-849053,1024),
  ([(0,7),(1,7),(2,1),(3,3)],-113183,256),([(0,7),(1,7),(2,2),(3,1),(4,1)],-533005,512),
  ([(0,7),(1,7),(2,3),(5,1)],-112561,512),([(0,7),(1,8),(3,2),(4,1)],-378739,4096),
  ([(0,7),(1,8),(2,1),(4,2)],-293173,4096),([(0,7),(1,8),(2,1),(3,1),(5,1)],-474493,4096),
  ([(0,7),(1,8),(2,2),(6,1)],-122777,4096),([(0,7),(1,9),(4,1),(5,1)],-27601,4096),
  ([(0,7),(1,9),(3,1),(6,1)],-18515,4096),([(0,7),(1,9),(2,1),(7,1)],-8011,4096),
  ([(0,7),(1,10),(8,1)],-195,4096),([(0,8),(1,2),(2,8)],2431,1024),
  ([(0,8),(1,3),(2,6),(3,1)],83,2),([(0,8),(1,4),(2,4),(3,2)],67719,512),
  ([(0,8),(1,4),(2,5),(4,1)],11025,256),([(0,8),(1,5),(2,2),(3,3)],10709,128),
  ([(0,8),(1,5),(2,3),(3,1),(4,1)],34263,256),([(0,8),(1,5),(2,4),(5,1)],693,32),
  ([(0,8),(1,6),(3,4)],10685,2048),([(0,8),(1,6),(2,1),(3,2),(4,1)],25269,512),
  ([(0,8),(1,6),(2,2),(4,2)],39571,2048),([(0,8),(1,6),(2,2),(3,1),(5,1)],32151,1024),
  ([(0,8),(1,6),(2,3),(6,1)],5619,1024),([(0,8),(1,7),(3,1),(4,2)],3957,1024),
  ([(0,8),(1,7),(3,2),(5,1)],801,256),([(0,8),(1,7),(2,1),(4,1),(5,1)],2461,512),
  ([(0,8),(1,7),(2,1),(3,1),(6,1)],207,64),([(0,8),(1,7),(2,2),(7,1)],721,1024),
  ([(0,8),(1,8),(5,2)],251,2048),([(0,8),(1,8),(4,1),(6,1)],209,1024),
  ([(0,8),(1,8),(3,1),(7,1)],119,1024),([(0,8),(1,8),(2,1),(8,1)],11,256),
  ([(0,8),(1,9),(9,1)],1,1024)]
  | 10 => [([(1,20)],-15869874201854147,274877906944),
  ([(0,1),(1,18),(2,1)],6968235530124323,17179869184),
  ([(0,2),(1,16),(2,2)],-1239226092495387,1073741824),
  ([(0,2),(1,17),(3,1)],-51777526098357,536870912),
  ([(0,3),(1,14),(2,3)],229652647583487,134217728),
  ([(0,3),(1,15),(2,1),(3,1)],65745451959171,134217728),
  ([(0,3),(1,16),(4,1)],2253822123327,134217728),([(0,4),(1,12),(2,4)],-95081095828539,67108864),
  ([(0,4),(1,13),(2,2),(3,1)],-15872302764663,16777216),
  ([(0,4),(1,14),(3,2)],-1620053231895,33554432),([(0,4),(1,14),(2,1),(4,1)],-19664047737,262144),
  ([(0,4),(1,15),(5,1)],-36897440619,16777216),([(0,5),(1,10),(2,5)],684656180415,1048576),
  ([(0,5),(1,11),(2,3),(3,1)],3658886479929,4194304),
  ([(0,5),(1,12),(2,1),(3,2)],661505567877,4194304),
  ([(0,5),(1,12),(2,2),(4,1)],516379192119,4194304),
  ([(0,5),(1,13),(3,1),(4,1)],28183020879,2097152),
  ([(0,5),(1,13),(2,1),(5,1)],8851281549,1048576),([(0,5),(1,14),(6,1)],913545795,4194304),
  ([(0,6),(1,8),(2,6)],-20650143993,131072),([(0,6),(1,9),(2,4),(3,1)],-51831619715,131072),
  ([(0,6),(1,10),(2,2),(3,2)],-91656289433,524288),
  ([(0,6),(1,10),(2,3),(4,1)],-12007772903,131072),([(0,6),(1,11),(3,3)],-2007604153,262144),
  ([(0,6),(1,11),(2,1),(3,1),(4,1)],-4706661189,131072),
  ([(0,6),(1,11),(2,2),(5,1)],-2977346665,262144),([(0,6),(1,12),(4,2)],-429493939,524288),
  ([(0,6),(1,12),(3,1),(5,1)],-348231785,262144),([(0,6),(1,12),(2,1),(6,1)],-181589513,262144),
  ([(0,6),(1,13),(7,1)],-4214341,262144),([(0,7),(1,6),(2,7)],284065323,16384),
  ([(0,7),(1,7),(2,5),(3,1)],167190241,2048),([(0,7),(1,8),(2,3),(3,2)],2541271583,32768),
  ([(0,7),(1,8),(2,4),(4,1)],252344843,8192),([(0,7),(1,9),(2,1),(3,3)],835306623,65536),
  ([(0,7),(1,9),(2,2),(3,1),(4,1)],123445225,4096),([(0,7),(1,9),(2,3),(5,1)],210413865,32768),
  ([(0,7),(1,10),(3,2),(4,1)],17706977,8192),([(0,7),(1,10),(2,1),(4,2)],27603415,16384),
  ([(0,7),(1,10),(2,1),(3,1),(5,1)],179473365,65536),([(0,7),(1,10),(2,2),(6,1)],23576079,32768),
  ([(0,7),(1,11),(4,1),(5,1)],8763587,65536),([(0,7),(1,11),(3,1),(6,1)],5926069,65536),
  ([(0,7),(1,11),(2,1),(7,1)],2615381,65536),([(0,7),(1,12),(8,1)],55547,65536),
  ([(0,8),(1,4),(2,8)],-10679265,16384),([(0,8),(1,5),(2,6),(3,1)],-12693319,2048),
  ([(0,8),(1,6),(2,4),(3,2)],-12767375,1024),([(0,8),(1,6),(2,5),(4,1)],-4128751,1024),
  ([(0,8),(1,7),(2,2),(3,3)],-351417,64),([(0,8),(1,7),(2,3),(3,1),(4,1)],-8987261,1024),
  ([(0,8),(1,7),(2,4),(5,1)],-729995,512),([(0,8),(1,8),(3,4)],-8364263,32768),
  ([(0,8),(1,8),(2,1),(3,2),(4,1)],-9925559,4096),([(0,8),(1,8),(2,2),(4,2)],-976309,1024),
  ([(0,8),(1,8),(2,2),(3,1),(5,1)],-1592603,1024),([(0,8),(1,8),(2,3),(6,1)],-282231,1024),
  ([(0,8),(1,9),(3,1),(4,2)],-615585,4096),([(0,8),(1,9),(3,2),(5,1)],-1001561,8192),
  ([(0,8),(1,9),(2,1),(4,1),(5,1)],-379,2),([(0,8),(1,9),(2,1),(3,1),(6,1)],-526593,4096),
  ([(0,8),(1,9),(2,2),(7,1)],-58513,2048),([(0,8),(1,10),(5,2)],-65921,16384),
  ([(0,8),(1,10),(4,1),(6,1)],-55075,8192),([(0,8),(1,10),(3,1),(7,1)],-31717,8192),
  ([(0,8),(1,10),(2,1),(8,1)],-6011,4096),([(0,8),(1,11),(9,1)],-237,8192),
  ([(0,9),(1,2),(2,9)],4199,1024),([(0,9),(1,3),(2,7),(3,1)],51123,512),
  ([(0,9),(1,4),(2,5),(3,2)],244533,512),([(0,9),(1,4),(2,6),(4,1)],68169,512),
  ([(0,9),(1,5),(2,3),(3,3)],68455,128),([(0,9),(1,5),(2,4),(3,1),(4,1)],168391,256),
  ([(0,9),(1,5),(2,5),(5,1)],22535,256),([(0,9),(1,6),(2,1),(3,4)],108009,1024),
  ([(0,9),(1,6),(2,2),(3,2),(4,1)],130669,256),([(0,9),(1,6),(2,3),(4,2)],139405,1024),
  ([(0,9),(1,6),(2,3),(3,1),(5,1)],14295,64),([(0,9),(1,6),(2,4),(6,1)],7751,256),
  ([(0,9),(1,7),(3,3),(4,1)],18435,512),([(0,9),(1,7),(2,1),(3,1),(4,2)],87369,1024),
  ([(0,9),(1,7),(2,1),(3,2),(5,1)],35705,512),([(0,9),(1,7),(2,2),(4,1),(5,1)],27945,512),
  ([(0,9),(1,7),(2,2),(3,1),(6,1)],19055,512),([(0,9),(1,7),(2,3),(7,1)],357,64),
  ([(0,9),(1,8),(4,3)],3991,2048),([(0,9),(1,8),(3,1),(4,1),(5,1)],19455,2048),
  ([(0,9),(1,8),(3,2),(6,1)],6607,2048),([(0,9),(1,8),(2,1),(5,2)],3035,1024),
  ([(0,9),(1,8),(2,1),(4,1),(6,1)],10153,2048),([(0,9),(1,8),(2,1),(3,1),(7,1)],2933,1024),
  ([(0,9),(1,8),(2,2),(8,1)],559,1024),([(0,9),(1,9),(5,1),(6,1)],461,2048),
  ([(0,9),(1,9),(4,1),(7,1)],329,2048),([(0,9),(1,9),(3,1),(8,1)],41,512),
  ([(0,9),(1,9),(2,1),(9,1)],27,1024),([(0,9),(1,10),(10,1)],1,2048)]

private def explicitR : Fin 11 → DyadicPoly
  | 0 => [([],1,0)]
  | 1 => [([(1,1)],1,1)]
  | 2 => [([(1,2)],-1,2),([(0,1),(2,1)],1,1)]
  | 3 => [([(1,3)],3,3),([(0,1),(1,1),(2,1)],-3,2),([(0,2),(3,1)],1,1)]
  | 4 => [([(1,4)],-15,4),([(0,1),(1,2),(2,1)],9,2),([(0,2),(2,2)],-3,2),
  ([(0,2),(1,1),(3,1)],-1,0),([(0,3),(4,1)],1,1)]
  | 5 => [([(1,5)],105,5),([(0,1),(1,3),(2,1)],-75,3),([(0,2),(1,1),(2,2)],45,3),
  ([(0,2),(1,2),(3,1)],15,2),([(0,3),(2,1),(3,1)],-5,1),([(0,3),(1,1),(4,1)],-5,2),
  ([(0,4),(5,1)],1,1)]
  | 6 => [([(1,6)],-945,6),([(0,1),(1,4),(2,1)],1575,5),([(0,2),(1,2),(2,2)],-675,4),
  ([(0,2),(1,3),(3,1)],-75,2),([(0,3),(2,3)],45,3),([(0,3),(1,1),(2,1),(3,1)],45,1),
  ([(0,3),(1,2),(4,1)],45,3),([(0,4),(3,2)],-5,1),([(0,4),(2,1),(4,1)],-15,2),
  ([(0,4),(1,1),(5,1)],-3,1),([(0,5),(6,1)],1,1)]
  | 7 => [([(1,7)],10395,7),([(0,1),(1,5),(2,1)],-19845,6),([(0,2),(1,3),(2,2)],11025,5),
  ([(0,2),(1,4),(3,1)],3675,5),([(0,3),(1,1),(2,3)],-1575,4),([(0,3),(1,2),(2,1),(3,1)],-1575,3),
  ([(0,3),(1,3),(4,1)],-525,4),([(0,4),(2,2),(3,1)],315,3),([(0,4),(1,1),(3,2)],105,2),
  ([(0,4),(1,1),(2,1),(4,1)],315,3),([(0,4),(1,2),(5,1)],63,3),([(0,5),(3,1),(4,1)],-35,2),
  ([(0,5),(2,1),(5,1)],-21,2),([(0,5),(1,1),(6,1)],-7,2),([(0,6),(7,1)],1,1)]
  | 8 => [([(1,8)],-135135,8),([(0,1),(1,6),(2,1)],72765,5),([(0,2),(1,4),(2,2)],-99225,5),
  ([(0,2),(1,5),(3,1)],-6615,3),([(0,3),(1,2),(2,3)],11025,3),([(0,3),(1,3),(2,1),(3,1)],3675,1),
  ([(0,3),(1,4),(4,1)],3675,4),([(0,4),(2,4)],-1575,4),([(0,4),(1,1),(2,2),(3,1)],-1575,1),
  ([(0,4),(1,2),(3,2)],-525,1),([(0,4),(1,2),(2,1),(4,1)],-1575,2),([(0,4),(1,3),(5,1)],-105,1),
  ([(0,5),(2,1),(3,2)],105,0),([(0,5),(2,2),(4,1)],315,2),([(0,5),(1,1),(3,1),(4,1)],105,0),
  ([(0,5),(1,1),(2,1),(5,1)],63,0),([(0,5),(1,2),(6,1)],21,1),([(0,6),(4,2)],-35,2),
  ([(0,6),(3,1),(5,1)],-14,0),([(0,6),(2,1),(6,1)],-7,0),([(0,6),(1,1),(7,1)],-2,0),
  ([(0,7),(8,1)],1,1)]
  | 9 => [([(1,9)],2027025,9),([(0,1),(1,7),(2,1)],-1216215,6),([(0,2),(1,5),(2,2)],1964655,6),
  ([(0,2),(1,6),(3,1)],218295,5),([(0,3),(1,3),(2,3)],-297675,4),
  ([(0,3),(1,4),(2,1),(3,1)],-297675,4),([(0,3),(1,5),(4,1)],-59535,5),
  ([(0,4),(1,1),(2,4)],99225,5),([(0,4),(1,2),(2,2),(3,1)],99225,3),([(0,4),(1,3),(3,2)],11025,2),
  ([(0,4),(1,3),(2,1),(4,1)],33075,3),([(0,4),(1,4),(5,1)],6615,4),([(0,5),(2,3),(3,1)],-4725,2),
  ([(0,5),(1,1),(2,1),(3,2)],-4725,1),([(0,5),(1,1),(2,2),(4,1)],-14175,3),
  ([(0,5),(1,2),(3,1),(4,1)],-4725,2),([(0,5),(1,2),(2,1),(5,1)],-2835,2),
  ([(0,5),(1,3),(6,1)],-315,2),([(0,6),(3,3)],105,0),([(0,6),(2,1),(3,1),(4,1)],945,1),
  ([(0,6),(2,2),(5,1)],567,2),([(0,6),(1,1),(4,2)],945,3),([(0,6),(1,1),(3,1),(5,1)],189,0),
  ([(0,6),(1,1),(2,1),(6,1)],189,1),([(0,6),(1,2),(7,1)],27,1),([(0,7),(4,1),(5,1)],-63,1),
  ([(0,7),(3,1),(6,1)],-21,0),([(0,7),(2,1),(7,1)],-9,0),([(0,7),(1,1),(8,1)],-9,2),
  ([(0,8),(9,1)],1,1)]
  | 10 => [([(1,10)],-34459425,10),([(0,1),(1,8),(2,1)],91216125,9),
  ([(0,2),(1,6),(2,2)],-42567525,7),([(0,2),(1,7),(3,1)],-2027025,5),
  ([(0,3),(1,4),(2,3)],16372125,6),([(0,3),(1,5),(2,1),(3,1)],3274425,4),
  ([(0,3),(1,6),(4,1)],1091475,6),([(0,4),(1,2),(2,4)],-4465125,6),
  ([(0,4),(1,3),(2,2),(3,1)],-1488375,3),([(0,4),(1,4),(3,2)],-496125,4),
  ([(0,4),(1,4),(2,1),(4,1)],-1488375,5),([(0,4),(1,5),(5,1)],-59535,4),([(0,5),(2,5)],99225,5),
  ([(0,5),(1,1),(2,3),(3,1)],165375,2),([(0,5),(1,2),(2,1),(3,2)],165375,2),
  ([(0,5),(1,2),(2,2),(4,1)],496125,4),([(0,5),(1,3),(3,1),(4,1)],55125,2),
  ([(0,5),(1,3),(2,1),(5,1)],33075,2),([(0,5),(1,4),(6,1)],11025,4),
  ([(0,6),(2,2),(3,2)],-23625,2),([(0,6),(2,3),(4,1)],-23625,3),([(0,6),(1,1),(3,3)],-2625,0),
  ([(0,6),(1,1),(2,1),(3,1),(4,1)],-23625,1),([(0,6),(1,1),(2,2),(5,1)],-14175,2),
  ([(0,6),(1,2),(4,2)],-23625,4),([(0,6),(1,2),(3,1),(5,1)],-4725,1),
  ([(0,6),(1,2),(2,1),(6,1)],-4725,2),([(0,6),(1,3),(7,1)],-225,1),([(0,7),(3,2),(4,1)],1575,1),
  ([(0,7),(2,1),(4,2)],4725,3),([(0,7),(2,1),(3,1),(5,1)],945,0),([(0,7),(2,2),(6,1)],945,2),
  ([(0,7),(1,1),(4,1),(5,1)],945,1),([(0,7),(1,1),(3,1),(6,1)],315,0),
  ([(0,7),(1,1),(2,1),(7,1)],135,0),([(0,7),(1,2),(8,1)],135,3),([(0,8),(5,2)],-63,1),
  ([(0,8),(4,1),(6,1)],-105,1),([(0,8),(3,1),(7,1)],-30,0),([(0,8),(2,1),(8,1)],-45,2),
  ([(0,8),(1,1),(9,1)],-5,1),([(0,9),(10,1)],1,1)]

private def natLog2Fuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, d => if d ≤ 1 then 0 else 1 + natLog2Fuel fuel (d / 2)

private def dyadicOfSparse (p : SparsePoly) : DyadicPoly :=
  p.map fun mad ↦ (mad.1, (mad.2.1, natLog2Fuel 24 mad.2.2))

private def qDyadic (n : ℕ) : DyadicPoly :=
  if h : n < 11 then dyadicOfSparse (explicitQ ⟨n, h⟩) else []

private def rDyadic (n : ℕ) : DyadicPoly :=
  if h : n < 11 then explicitR ⟨n, h⟩ else []

private lemma dyadicToSparse_qDyadic (n : Fin 11) :
    dyadicToSparse (qDyadic n.1) = explicitQ n := by fin_cases n <;> decide +kernel

private lemma qDyadic_step_ok (m : Fin 10) :
    dyadicHJStep qDyadic m.1 = qDyadic (m.1 + 1) := by fin_cases m <;> decide +kernel

private lemma dyadicHJ_eq_qDyadic : ∀ {n : ℕ}, n < 11 → dyadicHJ n = qDyadic n
  | 0, _ => by decide +kernel
  | m + 1, hm => by
    rw [dyadicHJ_succ, dyadicHJStep_congr fun _ ha ↦ dyadicHJ_eq_qDyadic (by omega)]
    exact qDyadic_step_ok ⟨m, by omega⟩

private lemma rDyadic_step_ok (m : Fin 10) :
    dyadicRStep rDyadic m.1 = rDyadic (m.1 + 1) := by fin_cases m <;> decide +kernel

private lemma dyadicR_eq_rDyadic : ∀ {n : ℕ}, n < 11 → dyadicR n = rDyadic n
  | 0, _ => by decide +kernel
  | m + 1, hm => by
    rw [dyadicR_succ, dyadicRStep_congr fun _ ha ↦ dyadicR_eq_rDyadic (by omega)]
    exact rDyadic_step_ok ⟨m, by omega⟩

private def polyVarsLt (bound : ℕ) (p : DyadicPoly) : Bool :=
  p.all fun mc ↦ mc.1.all fun ve ↦ ve.1 < bound

private lemma dyadicMonoEval_congr_lt {bound : ℕ} {r₁ r₂ : ℕ → DyadicPoly}
    (hr : ∀ v < bound, r₁ v = r₂ v) :
    ∀ m : Mono, m.all (fun ve ↦ ve.1 < bound) = true →
      dyadicMonoEval r₁ m = dyadicMonoEval r₂ m
  | [], _ => rfl
  | (v, e) :: t, hm' => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hm'
    unfold dyadicMonoEval; split_ifs
    · exact dyadicMonoEval_congr_lt hr t hm'.2
    · rw [hr v hm'.1, dyadicMonoEval_congr_lt hr t hm'.2]

private lemma dyadicEvalVars_congr_lt {bound : ℕ} {r₁ r₂ : ℕ → DyadicPoly}
    (hr : ∀ v < bound, r₁ v = r₂ v) :
    ∀ {p : DyadicPoly}, polyVarsLt bound p = true → dyadicEvalVars r₁ p = dyadicEvalVars r₂ p := by
  intro p hp; unfold polyVarsLt at hp
  refine list_foldl_congr _ [] fun acc mc hmc ↦ ?_
  rw [dyadicMonoEval_congr_lt hr mc.1 (List.all_eq_true.mp hp mc hmc)]

private lemma qDyadic_vars_lt (n : Fin 11) :
    polyVarsLt 11 (qDyadic n.1) = true := by fin_cases n <;> decide +kernel

private lemma sDyadic_eq_explicitS (n : Fin 11) :
    dyadicToSparse (dyadicEvalVars rDyadic (qDyadic n.1)) = explicitS n := by
  fin_cases n <;> decide +kernel

private lemma dyadicHJ_eq_explicitQ (n : Fin 11) :
    dyadicToSparse (dyadicHJ n.1) = explicitQ n := by
  rw [dyadicHJ_eq_qDyadic n.2]; exact dyadicToSparse_qDyadic n

private lemma dyadicS_eq_explicitS (n : Fin 11) :
    dyadicToSparse (dyadicS n.1) = explicitS n := by
  rw [dyadicS, dyadicHJ_eq_qDyadic n.2,
    dyadicEvalVars_congr_lt (fun _ hv ↦ dyadicR_eq_rDyadic hv) (qDyadic_vars_lt n)]
  exact sDyadic_eq_explicitS n

/-- Exact verification of Appendix B (`Q₀ .. Q₁₀`) against the Hamilton–Jacobi recursion. -/
theorem toMvPoly_explicitQ (n : Fin 11) : toMvPoly (explicitQ n) = hjPoly n.1 := by
  rw [← dyadicHJ_eq_explicitQ n, toMvPoly_dyadicToSparse, dyadicToMv_dyadicHJ]

/-- Exact verification of Appendix B (`S₀ .. S₁₀ = X₀^{2n} v₀ .. X₀^{20} v₁₀`). -/
theorem toMvPoly_explicitS (n : Fin 11) : toMvPoly (explicitS n) = ratJetPoly n.1 := by
  rw [← dyadicS_eq_explicitS n, toMvPoly_dyadicToSparse, dyadicToMv_dyadicS]

theorem sqrtJetPoly_two :
    sqrtJetPoly 2 = C (-1 / 4 : ℚ) * X 1 ^ 2 + C (1 / 2 : ℚ) * (X 0 * X 2) := by
  rw [← dyadicToMv_dyadicR 2, dyadicR_eq_rDyadic (by decide),
    show rDyadic 2 = explicitR 2 by decide]
  simp only [explicitR, dyadicToMv_cons, dyadicToMv_nil, monoToMv_cons, monoToMv_nil, dyadicToRat]
  norm_num

theorem sqrtJetPoly_three :
    sqrtJetPoly 3 =
      C (3 / 8 : ℚ) * X 1 ^ 3 + C (-3 / 4 : ℚ) * (X 0 * X 1 * X 2) +
        C (1 / 2 : ℚ) * (X 0 ^ 2 * X 3) := by
  rw [← dyadicToMv_dyadicR 3, dyadicR_eq_rDyadic (by decide),
    show rDyadic 3 = explicitR 3 by decide]
  simp only [explicitR, dyadicToMv_cons, dyadicToMv_nil, monoToMv_cons, monoToMv_nil, dyadicToRat]
  norm_num; ring

theorem sqrtJetPoly_four :
    sqrtJetPoly 4 =
      C (-15 / 16 : ℚ) * X 1 ^ 4 + C (9 / 4 : ℚ) * (X 0 * X 1 ^ 2 * X 2) +
        C (-3 / 4 : ℚ) * (X 0 ^ 2 * X 2 ^ 2) - X 0 ^ 2 * X 1 * X 3 +
        C (1 / 2 : ℚ) * (X 0 ^ 3 * X 4) := by
  rw [← dyadicToMv_dyadicR 4, dyadicR_eq_rDyadic (by decide),
    show rDyadic 4 = explicitR 4 by decide]
  simp only [explicitR, dyadicToMv_cons, dyadicToMv_nil, monoToMv_cons, monoToMv_nil, dyadicToRat]
  norm_num; ring

theorem hjPoly_two : hjPoly 2 = C (-5 / 8 : ℚ) * X 1 ^ 4 + X 0 * X 1 ^ 2 * X 2 := by
  change hjPoly (2 : Fin 11).1 = _; rw [← toMvPoly_explicitQ 2]
  simp only [explicitQ, toMvPoly_cons, toMvPoly_nil, monoToMv_cons, monoToMv_nil]; norm_num; ring

theorem hjPoly_three :
    hjPoly 3 =
      C (37 / 16 : ℚ) * X 1 ^ 6 + C (-11 / 2 : ℚ) * (X 0 * X 1 ^ 4 * X 2) +
        C (5 / 2 : ℚ) * (X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2) + X 0 ^ 2 * X 1 ^ 3 * X 3 := by
  change hjPoly (3 : Fin 11).1 = _; rw [← toMvPoly_explicitQ 3]
  simp only [explicitQ, toMvPoly_cons, toMvPoly_nil, monoToMv_cons, monoToMv_nil]; norm_num; ring

theorem hjPoly_four :
    hjPoly 4 =
      C (-1773 / 128 : ℚ) * X 1 ^ 8 + C (347 / 8 : ℚ) * (X 0 * X 1 ^ 6 * X 2) +
        C (-147 / 4 : ℚ) * (X 0 ^ 2 * X 1 ^ 4 * X 2 ^ 2) +
        C (7 : ℚ) * (X 0 ^ 3 * X 1 ^ 2 * X 2 ^ 3) + C (-19 / 2 : ℚ) * (X 0 ^ 2 * X 1 ^ 5 * X 3) +
        C (9 : ℚ) * (X 0 ^ 3 * X 1 ^ 3 * X 2 * X 3) + X 0 ^ 3 * X 1 ^ 4 * X 4 := by
  change hjPoly (4 : Fin 11).1 = _; rw [← toMvPoly_explicitQ 4]
  simp only [explicitQ, toMvPoly_cons, toMvPoly_nil, monoToMv_cons, monoToMv_nil]; norm_num; ring

/-- Universal rational function `v_n` for `n ≤ 10` expressed via `explicitS n`. -/
theorem vRatFn_eq_explicitS (n : Fin 11) (w : ℕ → ℝ) :
    vRatFn n.1 w =
      MvPolynomial.eval w (MvPolynomial.map (algebraMap ℚ ℝ) (toMvPoly (explicitS n))) /
        w 0 ^ (2 * n.1) := by
  rw [vRatFn_def, toMvPoly_explicitS n]

theorem vRatFn_table_one (w : ℕ → ℝ) : vRatFn 1 w = w 1 ^ 2 / (8 * w 0 ^ 2) := by
  change vRatFn (1 : Fin 11).1 w = _; rw [vRatFn_eq_explicitS 1 w]; simp [explicitS]; ring

theorem vRatFn_table_two {w : ℕ → ℝ} (hw0 : w 0 ≠ 0) :
    vRatFn 2 w = -(13 * w 1 ^ 4) / (128 * w 0 ^ 4) + w 1 ^ 2 * w 2 / (8 * w 0 ^ 3) := by
  change vRatFn (2 : Fin 11).1 w = _; rw [vRatFn_eq_explicitS 2 w]; simp [explicitS]; field_simp

theorem vRatFn_table_three {w : ℕ → ℝ} (hw0 : w 0 ≠ 0) :
    vRatFn 3 w =
      213 * w 1 ^ 6 / (1024 * w 0 ^ 6) - 27 * w 1 ^ 4 * w 2 / (64 * w 0 ^ 5) +
        5 * w 1 ^ 2 * w 2 ^ 2 / (32 * w 0 ^ 4) + w 1 ^ 3 * w 3 / (16 * w 0 ^ 4) := by
  change vRatFn (3 : Fin 11).1 w = _
  rw [vRatFn_eq_explicitS 3 w]; simp [explicitS]; field_simp; ring

theorem vRatFn_table_four {w : ℕ → ℝ} (hw0 : w 0 ≠ 0) :
    vRatFn 4 w =
      -(21949 * w 1 ^ 8) / (32768 * w 0 ^ 8) + 1907 * w 1 ^ 6 * w 2 / (1024 * w 0 ^ 7) -
        351 * w 1 ^ 4 * w 2 ^ 2 / (256 * w 0 ^ 6) + 7 * w 1 ^ 2 * w 2 ^ 3 / (32 * w 0 ^ 5) -
        45 * w 1 ^ 5 * w 3 / (128 * w 0 ^ 6) + 9 * w 1 ^ 3 * w 2 * w 3 / (32 * w 0 ^ 5) +
        w 1 ^ 4 * w 4 / (32 * w 0 ^ 5) := by
  change vRatFn (4 : Fin 11).1 w = _
  rw [vRatFn_eq_explicitS 4 w]; simp [explicitS]; field_simp; ring

/-- Fourth-order `V_eff / V₀` expansion (`\eqref{Veff4}`) along a smooth potential `Φ`. -/
theorem veff_truncation_four (ε M₀ : ℝ) {Φ : ℝ → ℝ} {x : ℝ} (hx : Φ x ≠ 0) :
    (∑ n ∈ Finset.range 5, (ε * M₀) ^ (2 * n) * vRatFn n (fun k ↦ iteratedDeriv k Φ x)) =
      1 + (ε * M₀) ^ 2 * (deriv Φ x ^ 2 / (8 * Φ x ^ 2)) +
        (ε * M₀) ^ 4 *
          (-(13 * deriv Φ x ^ 4) / (128 * Φ x ^ 4) +
            deriv Φ x ^ 2 * iteratedDeriv 2 Φ x / (8 * Φ x ^ 3)) +
        (ε * M₀) ^ 6 *
          (213 * deriv Φ x ^ 6 / (1024 * Φ x ^ 6) -
            27 * deriv Φ x ^ 4 * iteratedDeriv 2 Φ x / (64 * Φ x ^ 5) +
            5 * deriv Φ x ^ 2 * iteratedDeriv 2 Φ x ^ 2 / (32 * Φ x ^ 4) +
            deriv Φ x ^ 3 * iteratedDeriv 3 Φ x / (16 * Φ x ^ 4)) +
        (ε * M₀) ^ 8 *
          (-(21949 * deriv Φ x ^ 8) / (32768 * Φ x ^ 8) +
            1907 * deriv Φ x ^ 6 * iteratedDeriv 2 Φ x / (1024 * Φ x ^ 7) -
            351 * deriv Φ x ^ 4 * iteratedDeriv 2 Φ x ^ 2 / (256 * Φ x ^ 6) +
            7 * deriv Φ x ^ 2 * iteratedDeriv 2 Φ x ^ 3 / (32 * Φ x ^ 5) -
            45 * deriv Φ x ^ 5 * iteratedDeriv 3 Φ x / (128 * Φ x ^ 6) +
            9 * deriv Φ x ^ 3 * iteratedDeriv 2 Φ x * iteratedDeriv 3 Φ x / (32 * Φ x ^ 5) +
            deriv Φ x ^ 4 * iteratedDeriv 4 Φ x / (32 * Φ x ^ 5)) := by
  have hx0 : (fun k ↦ iteratedDeriv k Φ x) 0 ≠ 0 := by simpa using hx
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, vRatFn_zero, vRatFn_table_one,
    vRatFn_table_two hx0, vRatFn_table_three hx0, vRatFn_table_four hx0]
  simp only [iteratedDeriv_zero, iteratedDeriv_one]; ring

end Papers.arxiv_2211_10610
