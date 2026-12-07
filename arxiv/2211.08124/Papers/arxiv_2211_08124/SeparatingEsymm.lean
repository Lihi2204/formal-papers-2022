module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Domokos, Botond Miklósi, "Symmetric
   polynomials over finite fields", arXiv:2211.08124, https://arxiv.org/abs/2211.08124v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08124.Defs
public import PaperLib.RingTheory.Invariant.SeparatingSet
public import PaperLib.RingTheory.Polynomial.LacunaryRoots

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# A Separating Set of Elementary Symmetric Polynomials over Finite Fields

This module proves the Domokos–Miklósi theorem that the elementary symmetric polynomials
`s_m^{(n)}` with `m ∈ [n]_q` form a separating set in `F[x_1, ..., x_n]^{S_n}` over any finite
field `F` of cardinality `q = p ^ (e + 1)`, together with its equivalent univariate polynomial
reformulation via Vieta's formulas.

## Main declarations

* `lemma_distinct_roots`: distinct-root lower bound in `AlgebraicClosure F` for polynomials with
  nonzero derivative, nonzero constant term, and vanishing coefficients in degrees `1, ..., m`.
* `cor_i1_eq_zero`: if `G_O(x)` has vanishing coefficients in degrees `1, ..., q - 1`, then
  `p ∣ O(a)` for all `a ∈ Fˣ`.
* `lemma_i1_eq_j1`: if `O : Fˣ → ℕ` and `P : Fˣ → {0, ..., q - 1}` have matching coefficients of
  `G_O` and `G_P` in degrees `1, ..., q - 1`, then `O(a) ≡ P(a) [MOD p]` for all `a ∈ Fˣ`.
* `lemma_zero`: matching `s_j(O) = s_j(P)` for `1 ≤ j ≤ q - 1` implies `O_{\{0\}} = P_{\{0\}}`.
* `lemma_inductive_step`: if `O_{\{k\}} = P_{\{k\}}` and `s_{j p^{k+1}}(O) = s_{j p^{k+1}}(P)`
  for `1 ≤ j ≤ q - 1`, then `O_{\{k+1\}} = P_{\{k+1\}}`.
* `cor_s_t`: matching `s_{j p^k}` for `1 ≤ j ≤ q - 1` and `0 ≤ k ≤ Nat.log p t` determines
  `O_{\{Nat.log p t\}}` and `s_t(O)` for any `t : ℕ`.
* `thm_main`: `{ s_m^{(n)} | m ∈ [n]_q }` is a symmetric separating set over `F`.
* `thm_main_reformulation`: two monic splitting polynomials of degree `n` over `F` agreeing in
  coefficients of degree `n - j` for all `j ∈ [n]_q` are equal.

## Source correspondence

* `main.tex` (`arXiv:2211.08124v2`):
  * Section 1 (`sec:intro`): `thm_main`,
    `thm_main_reformulation`.
  * Section 2: `lemma_distinct_roots`,
    `cor_i1_eq_zero`, `lemma_i1_eq_j1`.
  * Section 3 (`sec:a separating set`): `lemma_zero`,
    `lemma_inductive_step`, `cor_s_t`,
    proof of `thm_main`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08124

section Preliminaries

open Polynomial

/-- Distinct-root lower bound in `AlgebraicClosure F` for a polynomial `f : F[X]` with nonzero
formal derivative, nonzero constant term `f.coeff 0 ≠ 0`, and vanishing coefficients in degrees
`1, ..., m`. -/
theorem lemma_distinct_roots {F : Type*} [Field F] {f : F[X]} {m : ℕ}
    (hderiv : f.derivative ≠ 0) (hc0 : f.coeff 0 ≠ 0)
    (hvanish : ∀ i, 1 ≤ i → i ≤ m → f.coeff i = 0) :
    m + 1 ≤ (f.rootSet (AlgebraicClosure F)).ncard :=
  Polynomial.ncard_rootSet_algebraicClosure_ge_of_vanishing_low_coeffs hderiv hc0 hvanish

private lemma genPolyFn_coeff_zero {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ) :
    (genPolyFn O).coeff 0 = 1 := by
  let _ := Fintype.ofFinite Fˣ
  rw [coeff_zero_eq_eval_zero, genPolyFn_fintype, eval_prod]
  simp [eval_pow, eval_add, eval_mul, eval_C, eval_X]

private lemma genPolyFn_ne_zero {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ) :
    genPolyFn O ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : F[X] ↦ p.coeff 0) h0
  rw [genPolyFn_coeff_zero, coeff_zero] at hc
  exact one_ne_zero hc

private lemma genPolyFn_splits {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ) :
    (genPolyFn O).Splits := by
  let _ := Fintype.ofFinite Fˣ
  rw [genPolyFn_fintype]
  refine Splits.prod fun a _ ↦ Splits.pow ?_ (O a)
  have hlin : 1 + C (a : F) * X = C (a : F) * (X - C (-(a : F)⁻¹)) := by
    rw [map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_inv_cancel₀ a.ne_zero, map_one, add_comm]
  rw [hlin]
  exact (Splits.X_sub_C _).C_mul _

private lemma genPolyFn_add {F : Type*} [Field F] [Finite F] (O P : Fˣ → ℕ) :
    genPolyFn (fun a ↦ O a + P a) = genPolyFn O * genPolyFn P := by
  let _ := Fintype.ofFinite Fˣ
  rw [genPolyFn_fintype, genPolyFn_fintype, genPolyFn_fintype, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ pow_add _ _ _

private lemma genPolyFn_derivative_ne_zero_of_not_dvd {F : Type*} [Field F] [Finite F]
    {O : Fˣ → ℕ} {a : Fˣ} (ha : ¬ cardPrime F ∣ O a) :
    (genPolyFn O).derivative ≠ 0 := by
  let _ := Fintype.ofFinite Fˣ
  let _ := Classical.decEq Fˣ
  have ha_pos : 0 < O a := Nat.pos_of_ne_zero fun h0 ↦ ha (h0 ▸ dvd_zero _)
  let r : F := -((a : F)⁻¹)
  let H : F[X] := ∏ b ∈ (Finset.univ : Finset Fˣ).erase a, (1 + C (b : F) * X) ^ O b
  let Q : F[X] := C ((a : F) ^ O a) * H
  have hlin : 1 + C (a : F) * X = C (a : F) * (X - C r) := by
    dsimp only [r]
    rw [map_neg, sub_neg_eq_add, mul_add, ← map_mul, mul_inv_cancel₀ a.ne_zero, map_one, add_comm]
  have hfac : genPolyFn O = (X - C r) ^ O a * Q := by
    rw [genPolyFn_fintype, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    change (1 + C (a : F) * X) ^ O a * H = _
    rw [hlin, mul_pow, ← map_pow]
    simp only [Q]
    ring
  have hQ_eval : Q.eval r ≠ 0 := by
    have hH_eval : H.eval r ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro b hb
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      rw [eval_pow]
      apply pow_ne_zero
      simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, r, mul_neg]
      intro h0
      rw [← sub_eq_add_neg, sub_eq_zero] at h0
      have hba' : (b : F) = (a : F) := by
        calc
          (b : F) = (b : F) * (a : F)⁻¹ * (a : F) := by
            rw [mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one]
          _ = 1 * (a : F) := by rw [← h0]
          _ = (a : F) := one_mul _
      exact hba (Units.ext hba')
    rw [eval_mul, eval_C]
    exact mul_ne_zero (pow_ne_zero (O a) a.ne_zero) hH_eval
  have hderiv_eq : (genPolyFn O).derivative =
      (X - C r) ^ (O a - 1) * (C ((O a : ℕ) : F) * Q + (X - C r) * Q.derivative) := by
    rw [hfac, derivative_mul, derivative_X_sub_C_pow]
    have hpow : (X - C r) ^ O a = (X - C r) ^ (O a - 1) * (X - C r) := by
      conv_lhs => rw [← Nat.sub_add_cancel ha_pos, pow_succ]
    rw [hpow]
    ring
  intro h0
  rw [hderiv_eq] at h0
  have hpow_ne : (X - C r) ^ (O a - 1) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero r)
  have hinner : C ((O a : ℕ) : F) * Q + (X - C r) * Q.derivative = 0 :=
    (mul_eq_zero.mp h0).resolve_left hpow_ne
  have hev := congrArg (eval r) hinner
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero,
    eval_zero] at hev
  have hcast : ((O a : ℕ) : F) = 0 := (mul_eq_zero.mp hev).resolve_right hQ_eval
  have _ : CharP F (cardPrime F) := charP_cardPrime F
  exact ha ((CharP.cast_eq_zero_iff F (cardPrime F) (O a)).mp hcast)

/-- If the generating polynomial `genPolyFn O` has vanishing coefficients in degrees
`1, ..., Nat.card F - 1`, then `cardPrime F` divides `O a` for all `a : Fˣ`. -/
theorem cor_i1_eq_zero {F : Type*} [Field F] [Finite F] (O : Fˣ → ℕ)
    (hcoeff : ∀ i ∈ Set.Icc 1 (Nat.card F - 1), (genPolyFn O).coeff i = 0) :
    ∀ a : Fˣ, cardPrime F ∣ O a := by
  classical
  let _ := Fintype.ofFinite F
  by_contra hnot
  push Not at hnot
  obtain ⟨a, ha⟩ := hnot
  have hderiv : (genPolyFn O).derivative ≠ 0 := genPolyFn_derivative_ne_zero_of_not_dvd ha
  have hc0 : (genPolyFn O).coeff 0 ≠ 0 := by
    rw [genPolyFn_coeff_zero]
    exact one_ne_zero
  have hvanish : ∀ i, 1 ≤ i → i ≤ Nat.card F - 1 → (genPolyFn O).coeff i = 0 :=
    fun i hi1 him ↦ hcoeff i ⟨hi1, him⟩
  have hge := lemma_distinct_roots hderiv hc0 hvanish
  have hq : 1 < Nat.card F := one_lt_natCard F
  have hge' : Nat.card F ≤ ((genPolyFn O).rootSet (AlgebraicClosure F)).ncard := by
    omega
  have hsplit : (genPolyFn O).Splits := genPolyFn_splits O
  have hset : (genPolyFn O).rootSet (AlgebraicClosure F) =
      algebraMap F (AlgebraicClosure F) '' ((genPolyFn O).roots.toFinset : Set F) := by
    rw [rootSet_def, aroots_def, hsplit.roots_map (algebraMap F (AlgebraicClosure F)),
      Multiset.toFinset_map, Finset.coe_image]
  have hle_roots : ((genPolyFn O).rootSet (AlgebraicClosure F)).ncard ≤
      (genPolyFn O).roots.toFinset.card := by
    rw [hset]
    exact (Set.ncard_image_le (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
  have hzero_not_mem : (0 : F) ∉ (genPolyFn O).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (genPolyFn_ne_zero O), IsRoot, ← coeff_zero_eq_eval_zero]
    exact hc0
  have hsub : (genPolyFn O).roots.toFinset ⊆ (Finset.univ : Finset F).erase 0 := by
    intro x hx
    rw [Finset.mem_erase]
    exact ⟨fun h0 ↦ hzero_not_mem (h0 ▸ hx), Finset.mem_univ x⟩
  have hle_card : (genPolyFn O).roots.toFinset.card ≤ Nat.card F - 1 := by
    calc
      (genPolyFn O).roots.toFinset.card ≤ ((Finset.univ : Finset F).erase 0).card :=
        Finset.card_le_card hsub
      _ = Fintype.card F - 1 := Finset.card_erase_of_mem (Finset.mem_univ 0)
      _ = Nat.card F - 1 := by rw [Nat.card_eq_fintype_card]
  omega

/-- If `O : Fˣ → ℕ` and `P : Fˣ → {0, ..., Nat.card F - 1}` have matching coefficients of
`genPolyFn O` and `genPolyFn P` in degrees `1, ..., Nat.card F - 1`, then
`O a ≡ P a [MOD cardPrime F]` for all `a : Fˣ` (generalizing the paper statement where `O` is
also bounded by `Nat.card F - 1`). -/
theorem lemma_i1_eq_j1 {F : Type*} [Field F] [Finite F] (O P : Fˣ → ℕ)
    (hP : ∀ a, P a ≤ Nat.card F - 1)
    (hcoeff : ∀ j ∈ Set.Icc 1 (Nat.card F - 1),
      (genPolyFn O).coeff j = (genPolyFn P).coeff j) :
    ∀ a : Fˣ, O a ≡ P a [MOD cardPrime F] := by
  classical
  let _ := Fintype.ofFinite Fˣ
  have hq_pos : 0 < Nat.card F := lt_trans zero_lt_one (one_lt_natCard F)
  let R : Fˣ → ℕ := fun a ↦ min (O a) (P a)
  let K : Fˣ → ℕ := fun a ↦ O a - R a
  let M : Fˣ → ℕ := fun a ↦ P a - R a
  let D : F[X] := genPolyFn R
  let g : F[X] := genPolyFn K
  let h : F[X] := genPolyFn M
  have hGO : genPolyFn O = D * g := by
    rw [← genPolyFn_add]
    congr 1
    ext a
    exact (Nat.add_sub_of_le (min_le_left _ _)).symm
  have hGP : genPolyFn P = D * h := by
    rw [← genPolyFn_add]
    congr 1
    ext a
    exact (Nat.add_sub_of_le (min_le_right _ _)).symm
  have hXq_diff : X ^ Nat.card F ∣ genPolyFn O - genPolyFn P := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [genPolyFn_coeff_zero, genPolyFn_coeff_zero, sub_self]
    · rw [hcoeff i ⟨hi_pos, Nat.le_pred_of_lt hi⟩, sub_self]
  have hcop : IsCoprime (X ^ Nat.card F) D := by
    have h1 : IsCoprime X D := by
      refine ⟨-D.divX, 1, ?_⟩
      calc
        (-D.divX) * X + 1 * D = D - X * D.divX := by ring
        _ = C (D.coeff 0) := by
          nth_rw 1 [← X_mul_divX_add D]
          ring
        _ = 1 := by rw [genPolyFn_coeff_zero, map_one]
    exact h1.pow_left
  have hXq_gh : X ^ Nat.card F ∣ g - h := by
    refine hcop.dvd_of_dvd_mul_left ?_
    rw [mul_sub, ← hGO, ← hGP]
    exact hXq_diff
  let Q : Fˣ → ℕ := fun b ↦ if O b < P b then Nat.card F - M b else 0
  let f : F[X] := genPolyFn (fun a ↦ K a + Q a)
  have hf_eq : f = g * genPolyFn Q := genPolyFn_add K Q
  have hMQ : h * genPolyFn Q =
      ∏ b : Fˣ, (1 + C (b : F) * X) ^ (M b + Q b) := by
    rw [← genPolyFn_add, genPolyFn_fintype]
  have hXq_hQ : X ^ Nat.card F ∣ h * genPolyFn Q - 1 := by
    rw [hMQ]
    refine Finset.prod_induction _ (fun p : F[X] ↦ X ^ Nat.card F ∣ p - 1) ?_ ?_ ?_
    · intro p₁ p₂ hp₁ hp₂
      have hsplit : p₁ * p₂ - 1 = (p₁ - 1) * p₂ + (p₂ - 1) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left hp₁ p₂) hp₂
    · simp
    · intro b _
      by_cases hlt : O b < P b
      · have hRb : R b = O b := min_eq_left (le_of_lt hlt)
        have hMb_eq : M b = P b - O b := by simp [M, hRb]
        have hMb_le : M b ≤ Nat.card F := by
          have := hP b
          omega
        have hsum : M b + Q b = Nat.card F := by
          simp only [Q, ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hlt))]
          omega
        rw [hsum, natCard_eq_cardPrime_pow_succ F]
        have _ : CharP F (cardPrime F) := charP_cardPrime F
        have _ : Fact (cardPrime F).Prime := ⟨prime_cardPrime F⟩
        rw [← map_iterateFrobenius_expand (R := F) (p := cardPrime F) (1 + C (b : F) * X)
          (cardExponentPred F + 1)]
        simp only [map_add, map_one, map_mul, expand_C, expand_X, Polynomial.map_add,
          Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, add_sub_cancel_left]
        exact dvd_mul_left _ _
      · have hRb : R b = P b := min_eq_right (not_lt.mp hlt)
        have hMb : M b = 0 := by simp [M, hRb]
        have hQb : Q b = 0 := ite_eq_right_iff.mpr fun hnot ↦ False.elim (hlt hnot)
        rw [hMb, hQb, zero_add, pow_zero, sub_self]
        exact dvd_zero _
  have hXq_f : X ^ Nat.card F ∣ f - 1 := by
    have hsplit : f - 1 = (g - h) * genPolyFn Q + (h * genPolyFn Q - 1) := by
      rw [hf_eq]
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left hXq_gh _) hXq_hQ
  have hvanish : ∀ i ∈ Set.Icc 1 (Nat.card F - 1), f.coeff i = 0 := by
    intro i hi
    have hi_lt : i < Nat.card F := by
      have := hi.2
      omega
    have hci : (f - 1).coeff i = 0 := (X_pow_dvd_iff.mp hXq_f) i hi_lt
    rw [coeff_sub, coeff_one, ite_eq_right_iff.mpr (by have := hi.1; omega), sub_zero] at hci
    exact hci
  have hdvd_sum : ∀ a : Fˣ, cardPrime F ∣ K a + Q a := cor_i1_eq_zero _ hvanish
  intro a
  have ha_dvd := hdvd_sum a
  by_cases hlt : O a < P a
  · have hRa : R a = O a := min_eq_left (le_of_lt hlt)
    have hKa : K a = 0 := by simp [K, hRa]
    have hQa : Q a = Nat.card F - (P a - O a) := by
      simp [Q, hlt, M, hRa]
    rw [hKa, zero_add, hQa] at ha_dvd
    have hdvd_diff : cardPrime F ∣ P a - O a := by
      have hle : P a - O a ≤ Nat.card F := by
        have := hP a
        omega
      have hsum_dvd : cardPrime F ∣ (Nat.card F - (P a - O a)) + (P a - O a) := by
        rw [Nat.sub_add_cancel hle]
        exact cardPrime_dvd_natCard F
      exact (Nat.dvd_add_right ha_dvd).mp hsum_dvd
    obtain ⟨t, ht⟩ := hdvd_diff
    change O a % cardPrime F = P a % cardPrime F
    rw [show P a = O a + cardPrime F * t by omega, Nat.add_mul_mod_self_left]
  · have hle : P a ≤ O a := not_lt.mp hlt
    have hRa : R a = P a := min_eq_right hle
    have hQa : Q a = 0 := ite_eq_right_iff.mpr fun hnot ↦ False.elim (hlt hnot)
    have hKa : K a = O a - P a := by simp [K, hRa]
    rw [hQa, add_zero, hKa] at ha_dvd
    obtain ⟨t, ht⟩ := ha_dvd
    change O a % cardPrime F = P a % cardPrime F
    rw [show O a = P a + cardPrime F * t by omega, Nat.add_mul_mod_self_left]

end Preliminaries

section SeparatingEsymm

open Polynomial

private lemma genPoly_remDigits_eq_map_expand {F : Type*} [Field F] [Finite F]
    [ExpChar F (cardPrime F)] {n : ℕ} (W : OrbitWeight F n) (k : ℕ) :
    genPoly (remDigits W k) =
      Polynomial.map (iterateFrobenius F (cardPrime F) (k + 1))
        (Polynomial.expand F (cardPrime F ^ (k + 1)) (genPoly (shiftRemDigits W k))) := by
  rw [genPoly_remDigits_eq_pow, Polynomial.map_iterateFrobenius_expand]

private lemma orbitEsymm_remDigits_eq_zero_of_not_dvd {F : Type*} [Field F] [Finite F] {n : ℕ}
    (W : OrbitWeight F n) (k d : ℕ) (hd : ¬ cardPrime F ^ (k + 1) ∣ d) :
    orbitEsymm (remDigits W k) d = 0 := by
  have _ : CharP F (cardPrime F) := charP_cardPrime F
  have _ : Fact (cardPrime F).Prime := ⟨prime_cardPrime F⟩
  have hp_pos : 0 < cardPrime F ^ (k + 1) := pow_pos (prime_cardPrime F).pos (k + 1)
  rw [← coeff_genPoly, genPoly_remDigits_eq_map_expand, coeff_map,
    Polynomial.coeff_expand hp_pos, ite_eq_right_iff.mpr (fun h ↦ False.elim (hd h)), map_zero]

private lemma orbitEsymm_remDigits_mul_pow {F : Type*} [Field F] [Finite F] {n : ℕ}
    (W : OrbitWeight F n) (k j : ℕ) :
    orbitEsymm (remDigits W k) (j * cardPrime F ^ (k + 1)) =
      (orbitEsymm (shiftRemDigits W k) j) ^ (cardPrime F ^ (k + 1)) := by
  have _ : CharP F (cardPrime F) := charP_cardPrime F
  have _ : Fact (cardPrime F).Prime := ⟨prime_cardPrime F⟩
  have hp_pos : 0 < cardPrime F ^ (k + 1) := pow_pos (prime_cardPrime F).pos (k + 1)
  rw [← coeff_genPoly, genPoly_remDigits_eq_map_expand, coeff_map,
    Polynomial.coeff_expand_mul hp_pos, coeff_genPoly, iterateFrobenius_def]

private lemma orbitEsymm_eq_orbitEsymm_truncDigits_of_lt {F : Type*} [Field F] [Finite F]
    {n : ℕ} (W : OrbitWeight F n) {k t : ℕ} (ht : t < cardPrime F ^ (k + 1)) :
    orbitEsymm W t = orbitEsymm (truncDigits W k) t := by
  rw [← coeff_genPoly, genPoly_eq_mul_remDigits W k, coeff_mul]
  rw [Finset.sum_eq_single (t, 0)]
  · simp [coeff_genPoly, orbitEsymm_zero]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = t := Finset.mem_antidiagonal.mp hab
    have hb_pos : 0 < b := by
      by_contra hb0
      have hb' : b = 0 := by omega
      subst hb'
      exact hne (Prod.ext (by omega) rfl)
    have hb_lt : b < cardPrime F ^ (k + 1) := by omega
    have hndvd : ¬ cardPrime F ^ (k + 1) ∣ b := Nat.not_dvd_of_pos_of_lt hb_pos hb_lt
    dsimp only
    simp only [coeff_genPoly]
    rw [orbitEsymm_remDigits_eq_zero_of_not_dvd W k b hndvd, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero t)))

private lemma orbitEsymm_mul_pow_eq_sum {F : Type*} [Field F] [Finite F] {n : ℕ}
    (W : OrbitWeight F n) (k j : ℕ) :
    orbitEsymm W (j * cardPrime F ^ (k + 1)) =
      ∑ i ∈ Finset.range (j + 1),
        orbitEsymm (remDigits W k) (i * cardPrime F ^ (k + 1)) *
          orbitEsymm (truncDigits W k) ((j - i) * cardPrime F ^ (k + 1)) := by
  let m : ℕ := cardPrime F ^ (k + 1)
  have hm_pos : 0 < m := pow_pos (prime_cardPrime F).pos (k + 1)
  rw [← coeff_genPoly, genPoly_eq_mul_remDigits W k, coeff_mul]
  simp only [coeff_genPoly]
  symm
  refine Finset.sum_of_injOn (fun i ↦ ((j - i) * m, i * m)) ?_ ?_ ?_ ?_
  · intro i₁ _ i₂ _ heq
    have h2 := congrArg Prod.snd heq
    exact mul_right_cancel₀ hm_pos.ne' h2
  · intro i hi
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mem_coe, Finset.mem_antidiagonal, ← add_mul, Nat.sub_add_cancel hi_le]
  · rintro ⟨a, b⟩ hab hnot
    have hsum : a + b = j * m := Finset.mem_antidiagonal.mp hab
    by_cases hdvd : m ∣ b
    · exfalso
      apply hnot
      refine ⟨b / m, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : b ≤ j * m := by omega
        exact Nat.lt_succ_of_le
          ((Nat.div_le_div_right hle).trans_eq (Nat.mul_div_cancel j hm_pos))
      · obtain ⟨i, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left i hm_pos]
        dsimp only
        refine Prod.ext ?_ (mul_comm i m)
        have hi_le : i ≤ j := by
          have : m * i ≤ m * j := by rw [mul_comm m j]; omega
          exact Nat.le_of_mul_le_mul_left this hm_pos
        rw [Nat.sub_mul, ← hsum, mul_comm m i]
        omega
    · dsimp only
      rw [orbitEsymm_remDigits_eq_zero_of_not_dvd W k b hdvd, mul_zero]
  · intro i _
    exact mul_comm _ _

/-- If `O, P : OrbitWeight F n` satisfy `orbitEsymm O j = orbitEsymm P j` for all
`j ∈ Set.Icc 1 (Nat.card F - 1)`, then `truncDigits O 0 = truncDigits P 0`. -/
theorem lemma_zero {F : Type*} [Field F] [Finite F] {n : ℕ} (O P : OrbitWeight F n)
    (hs : ∀ j ∈ Set.Icc 1 (Nat.card F - 1), orbitEsymm O j = orbitEsymm P j) :
    truncDigits O 0 = truncDigits P 0 := by
  let e : ℕ := cardExponentPred F
  have hq : Nat.card F = cardPrime F ^ (e + 1) := natCard_eq_cardPrime_pow_succ F
  have hq_pos : 0 < Nat.card F := lt_trans zero_lt_one (one_lt_natCard F)
  have hcoeff : ∀ j ∈ Set.Icc 1 (Nat.card F - 1),
      (genPolyFn (truncDigits O e).count).coeff j =
        (genPolyFn (truncDigits P e).count).coeff j := by
    intro j hj
    have hj_lt : j < cardPrime F ^ (e + 1) := by
      have := hj.2
      omega
    rw [← genPoly_def, ← genPoly_def, coeff_genPoly, coeff_genPoly,
      ← orbitEsymm_eq_orbitEsymm_truncDigits_of_lt O hj_lt,
      ← orbitEsymm_eq_orbitEsymm_truncDigits_of_lt P hj_lt]
    exact hs j hj
  have hP_le : ∀ a, (truncDigits P e).count a ≤ Nat.card F - 1 := fun a ↦ by
    rw [truncDigits_count, ← hq]
    exact Nat.le_pred_of_lt (Nat.mod_lt _ hq_pos)
  have hmod := lemma_i1_eq_j1 (truncDigits O e).count (truncDigits P e).count hP_le hcoeff
  ext a
  have hdvd : cardPrime F ∣ cardPrime F ^ (e + 1) := by
    rw [pow_succ']
    exact dvd_mul_right _ _
  have hmod_a : (truncDigits O e).count a % cardPrime F =
      (truncDigits P e).count a % cardPrime F := hmod a
  simp only [truncDigits_count, zero_add, pow_one] at hmod_a ⊢
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at hmod_a
  exact hmod_a

/-- Inductive step for base-`p` digit equality: if `truncDigits O k = truncDigits P k` and
`orbitEsymm O (j * cardPrime F ^ (k + 1)) = orbitEsymm P (j * cardPrime F ^ (k + 1))` for all
`j ∈ Set.Icc 1 (Nat.card F - 1)`, then `truncDigits O (k + 1) = truncDigits P (k + 1)`. This
holds for all `k : ℕ`, and in particular for `k ∈ Set.Icc 0 (Nat.log (cardPrime F) n - 1)`. -/
theorem lemma_inductive_step {F : Type*} [Field F] [Finite F] {n : ℕ}
    (O P : OrbitWeight F n) (k : ℕ)
    (htrunc : truncDigits O k = truncDigits P k)
    (hs : ∀ j ∈ Set.Icc 1 (Nat.card F - 1),
      orbitEsymm O (j * cardPrime F ^ (k + 1)) = orbitEsymm P (j * cardPrime F ^ (k + 1))) :
    truncDigits O (k + 1) = truncDigits P (k + 1) := by
  have hrem : ∀ j, j ≤ Nat.card F - 1 →
      orbitEsymm (remDigits O k) (j * cardPrime F ^ (k + 1)) =
        orbitEsymm (remDigits P k) (j * cardPrime F ^ (k + 1)) := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simp [orbitEsymm_zero]
      · have hO := orbitEsymm_mul_pow_eq_sum O k j
        have hP := orbitEsymm_mul_pow_eq_sum P k j
        rw [Finset.sum_range_succ, Nat.sub_self, zero_mul, orbitEsymm_zero, mul_one] at hO hP
        have hsum_eq :
            (∑ i ∈ Finset.range j,
              orbitEsymm (remDigits O k) (i * cardPrime F ^ (k + 1)) *
                orbitEsymm (truncDigits O k) ((j - i) * cardPrime F ^ (k + 1))) =
            ∑ i ∈ Finset.range j,
              orbitEsymm (remDigits P k) (i * cardPrime F ^ (k + 1)) *
                orbitEsymm (truncDigits P k) ((j - i) * cardPrime F ^ (k + 1)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i < j := Finset.mem_range.mp hi
          rw [ih i hij (hij.le.trans hj), htrunc]
        have hsj : orbitEsymm O (j * cardPrime F ^ (k + 1)) =
            orbitEsymm P (j * cardPrime F ^ (k + 1)) := hs j ⟨hj_pos, hj⟩
        rw [hO, hP, hsum_eq] at hsj
        exact add_left_cancel hsj
  have hshift : ∀ j ∈ Set.Icc 1 (Nat.card F - 1),
      orbitEsymm (shiftRemDigits O k) j = orbitEsymm (shiftRemDigits P k) j := by
    intro j hj
    have hpow := hrem j hj.2
    rw [orbitEsymm_remDigits_mul_pow, orbitEsymm_remDigits_mul_pow] at hpow
    have _ : CharP F (cardPrime F) := charP_cardPrime F
    have _ : Fact (cardPrime F).Prime := ⟨prime_cardPrime F⟩
    apply iterateFrobenius_inj F (cardPrime F) (k + 1)
    rw [iterateFrobenius_def, iterateFrobenius_def]
    exact hpow
  have h0 := lemma_zero (shiftRemDigits O k) (shiftRemDigits P k) hshift
  refine (truncDigits_succ_eq_iff O P k).mpr ⟨htrunc, fun a ↦ ?_⟩
  have ha := congrArg (fun W : OrbitWeight F n ↦ W.count a) h0
  simpa [truncDigits_count, shiftRemDigits_count] using ha

/-- Matching `orbitEsymm` on all indices `j * cardPrime F ^ k` with
`j ∈ Set.Icc 1 (Nat.card F - 1)` and `k ∈ Set.Icc 0 (Nat.log (cardPrime F) t)` determines both
`truncDigits O (Nat.log (cardPrime F) t)` and `orbitEsymm O t` (holding for arbitrary `t : ℕ`,
generalizing `t ∈ Set.Icc 1 n`). -/
theorem cor_s_t {F : Type*} [Field F] [Finite F] {n : ℕ} (O P : OrbitWeight F n) (t : ℕ)
    (hs : ∀ j ∈ Set.Icc 1 (Nat.card F - 1), ∀ k ∈ Set.Icc 0 (Nat.log (cardPrime F) t),
      orbitEsymm O (j * cardPrime F ^ k) = orbitEsymm P (j * cardPrime F ^ k)) :
    truncDigits O (Nat.log (cardPrime F) t) = truncDigits P (Nat.log (cardPrime F) t) ∧
      orbitEsymm O t = orbitEsymm P t := by
  let d : ℕ := Nat.log (cardPrime F) t
  have htrunc : ∀ k ≤ d, truncDigits O k = truncDigits P k := by
    intro k hk
    induction k with
    | zero =>
      refine lemma_zero O P fun j hj ↦ ?_
      simpa using hs j hj 0 ⟨Nat.zero_le _, Nat.zero_le _⟩
    | succ k ih =>
      refine lemma_inductive_step O P k (ih (Nat.le_of_succ_le hk)) fun j hj ↦ ?_
      exact hs j hj (k + 1) ⟨Nat.zero_le _, hk⟩
  have hd_eq : truncDigits O d = truncDigits P d := htrunc d le_rfl
  refine ⟨hd_eq, ?_⟩
  have ht_lt : t < cardPrime F ^ (d + 1) :=
    Nat.lt_pow_succ_log_self (one_lt_cardPrime F) t
  rw [orbitEsymm_eq_orbitEsymm_truncDigits_of_lt O ht_lt,
    orbitEsymm_eq_orbitEsymm_truncDigits_of_lt P ht_lt, hd_eq]

/-- Over a finite field `F`, the elementary symmetric polynomials `MvPolynomial.esymm (Fin n) F m`
for `m ∈ sepEsymmIndices F n` form a symmetric separating set in `F[x_1, ..., x_n]^{S_n}`. -/
theorem thm_main (F : Type*) [Field F] [Finite F] (n : ℕ) :
    MvPolynomial.IsSymmSeparating (Fin n) F
      ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n) := by
  refine MvPolynomial.isSymmSeparating_iff.mpr ⟨?_, fun v w heq ↦ ?_⟩
  · rintro _ ⟨m, _, rfl⟩
    exact MvPolynomial.esymm_isSymmetric (Fin n) F m
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨1, funext fun i ↦ Fin.elim0 i⟩
    · let O : OrbitWeight F n := orbitWeightOfVec v
      let P : OrbitWeight F n := orbitWeightOfVec w
      have hagree : ∀ j ∈ Set.Icc 1 (Nat.card F - 1),
          ∀ k ∈ Set.Icc 0 (Nat.log (cardPrime F) n),
            orbitEsymm O (j * cardPrime F ^ k) = orbitEsymm P (j * cardPrime F ^ k) := by
        intro j hj k _
        let m : ℕ := j * cardPrime F ^ k
        by_cases hmn : m ≤ n
        · have hm_mem : m ∈ sepEsymmIndices F n :=
            (mem_sepEsymmIndices_iff F).mpr ⟨j, hj, k, rfl, hmn⟩
          have hes := heq (MvPolynomial.esymm (Fin n) F m) ⟨m, hm_mem, rfl⟩
          simpa only [O, P, orbitEsymm_orbitWeightOfVec] using hes
        · have hlt : n < m := Nat.lt_of_not_ge hmn
          rw [orbitEsymm_eq_zero_of_lt O hlt, orbitEsymm_eq_zero_of_lt P hlt]
      have htrunc := (cor_s_t O P n hagree).1
      have hOP : O = P := by
        rw [← truncDigits_log_eq_self O, ← truncDigits_log_eq_self P, htrunc]
      exact (orbitWeightOfVec_eq_iff v w).mp hOP

/-- Univariate polynomial reformulation of `thm_main`: two monic polynomials `f, g : F[X]` of
degree `n` that split over a finite field `F` and agree in their degree `n - j` coefficients for
all `j ∈ sepEsymmIndices F n` are equal. -/
theorem thm_main_reformulation {F : Type*} [Field F] [Finite F] {n : ℕ} {f g : F[X]}
    (hf_monic : f.Monic) (hg_monic : g.Monic)
    (hf_deg : f.natDegree = n) (hg_deg : g.natDegree = n)
    (hf_splits : f.Splits) (hg_splits : g.Splits)
    (hcoeff : ∀ j ∈ sepEsymmIndices F n, f.coeff (n - j) = g.coeff (n - j)) :
    f = g := by
  have hcard_f : f.roots.card = n := hf_splits.natDegree_eq_card_roots.symm.trans hf_deg
  have hcard_g : g.roots.card = n := hg_splits.natDegree_eq_card_roots.symm.trans hg_deg
  obtain ⟨v, hv⟩ := Sym.ofFn_surjective (⟨f.roots, hcard_f⟩ : Sym F n)
  obtain ⟨w, hw⟩ := Sym.ofFn_surjective (⟨g.roots, hcard_g⟩ : Sym F n)
  have hroots_v : Finset.univ.val.map v = f.roots := by
    have hcoe := congrArg (fun s : Sym F n ↦ (s : Multiset F)) hv
    rw [Sym.coe_ofFn, List.ofFn_eq_map] at hcoe
    simpa [Finset.val_univ_fin, Multiset.map_coe] using hcoe
  have hroots_w : Finset.univ.val.map w = g.roots := by
    have hcoe := congrArg (fun s : Sym F n ↦ (s : Multiset F)) hw
    rw [Sym.coe_ofFn, List.ofFn_eq_map] at hcoe
    simpa [Finset.val_univ_fin, Multiset.map_coe] using hcoe
  have heq_esymm :
      ∀ p ∈ (fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n,
        MvPolynomial.aeval v p = MvPolynomial.aeval w p := by
    rintro _ ⟨j, hj, rfl⟩
    have hjIcc : j ∈ Set.Icc 1 n := sepEsymmIndices_subset_Icc F n hj
    have hj_le : j ≤ n := hjIcc.2
    have hcf : f.coeff (n - j) =
        (-1 : F) ^ j * MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) F j) := by
      have hle : n - j ≤ f.natDegree := by omega
      rw [Polynomial.coeff_eq_esymm_roots_of_splits hf_splits hle, hf_monic.leadingCoeff,
        one_mul, hf_deg, Nat.sub_sub_self hj_le, ← hroots_v,
        MvPolynomial.aeval_esymm_eq_multiset_esymm]
    have hcg : g.coeff (n - j) =
        (-1 : F) ^ j * MvPolynomial.aeval w (MvPolynomial.esymm (Fin n) F j) := by
      have hle : n - j ≤ g.natDegree := by omega
      rw [Polynomial.coeff_eq_esymm_roots_of_splits hg_splits hle, hg_monic.leadingCoeff,
        one_mul, hg_deg, Nat.sub_sub_self hj_le, ← hroots_w,
        MvPolynomial.aeval_esymm_eq_multiset_esymm]
    have hc := hcoeff j hj
    rw [hcf, hcg] at hc
    exact mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero)) hc
  obtain ⟨π, hπ⟩ := (thm_main F n).2 v w heq_esymm
  have hOW : orbitWeightOfVec v = orbitWeightOfVec w :=
    (orbitWeightOfVec_eq_iff v w).mpr ⟨π, hπ⟩
  have hroots_eq : f.roots = g.roots := by
    rw [← hroots_v, ← hroots_w, ← orbitMultiset_orbitWeightOfVec v,
      ← orbitMultiset_orbitWeightOfVec w, hOW]
  rw [hf_splits.eq_prod_roots_of_monic hf_monic, hg_splits.eq_prod_roots_of_monic hg_monic,
    hroots_eq]

end SeparatingEsymm

end Papers.arxiv_2211_08124
