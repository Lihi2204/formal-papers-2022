module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Descartes's "Rule of
   Signs'' and Poincar\'e's Positivstellensatz", arXiv:2209.15599,
   https://arxiv.org/abs/2209.15599. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BivariateShift
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.Polynomial.RealNonnegative
import PaperLib.FieldTheory.IsRealClosed.Polynomial
import TauCeti.Data.List.SignVariations

/-!
# Coefficient Positivity and Descartes's Rule of Signs Parity

This module develops paper-specific properties of nonnegative-coefficient polynomials (via the
canonical carrier `Polynomial.HasNonnegCoeffs`), the positive-root count `posRootCount` (`Z(F)`),
the Descartes sign-variation defect `descartesDefect` (`ν(F)`), and Descartes's rule of signs
parity (`Z(F) = V(F) - ν(F)` with `Even (ν(F))`) from Section 1 of Melvyn B. Nathanson,
*Descartes's "Rule of Signs'' and Poincaré's Positivstellensatz* (`arXiv:2209.15599`).

## Main declarations

* `Papers.«arxiv-2209.15599».hasNonnegCoeffs_iff_ne_zero_pos`,
  `Papers.«arxiv-2209.15599».hasNonnegCoeffs_signVariations_eq_zero`,
  `Papers.«arxiv-2209.15599».hasNonnegCoeffs_posRootCount_eq_zero`: characterizations and basic
  properties of polynomials with nonnegative coefficients (`Polynomial.HasNonnegCoeffs`).
* `Papers.«arxiv-2209.15599».posRootCount`: number `Z(F)` of positive real roots of `F` counted
  with multiplicity.
* `Papers.«arxiv-2209.15599».descartesDefect`: Descartes defect `ν(F) = V(F) - Z(F)`.
* `Papers.«arxiv-2209.15599».posRootCount_le_signVariations`,
  `Papers.«arxiv-2209.15599».signVariations_eq_posRootCount_add_descartesDefect`,
  `Papers.«arxiv-2209.15599».even_descartesDefect`: Descartes's rule of signs (`Z(F) = V(F) - ν(F)`
  with `ν(F)` a nonnegative even integer).

## Source correspondence

* `main.tex` (`arXiv:2209.15599`):
  - Section 1 (`Z(F) = V(F) - ν(F)`, positive coefficients via `Polynomial.HasNonnegCoeffs`,
    `V(G) = 0`, no positive root): `hasNonnegCoeffs_iff_ne_zero_pos`,
    `hasNonnegCoeffs_signVariations_eq_zero`, `hasNonnegCoeffs_posRootCount_eq_zero`,
    `posRootCount`, `descartesDefect`, `posRootCount_le_signVariations`,
    `signVariations_eq_posRootCount_add_descartesDefect`, `even_descartesDefect`.
-/

public section

namespace Papers.arxiv_2209_15599

open Polynomial SignType

section PositiveCoefficients

/-- Equivalent formulation of `Polynomial.HasNonnegCoeffs`: all nonzero coefficients of `P` are
strictly positive. -/
theorem hasNonnegCoeffs_iff_ne_zero_pos {P : ℝ[X]} :
    P.HasNonnegCoeffs ↔ ∀ i : ℕ, P.coeff i ≠ 0 → 0 < P.coeff i := by
  rw [Polynomial.hasNonnegCoeffs_iff]
  refine ⟨fun h i hi ↦ lt_of_le_of_ne (h i) (Ne.symm hi), fun h i ↦ ?_⟩
  by_cases hi : P.coeff i = 0
  · simp [hi]
  · exact (h i hi).le

/-- Finset product of polynomials with nonnegative coefficients has nonnegative coefficients. -/
theorem hasNonnegCoeffs_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ[X]}
    (hf : ∀ i ∈ s, (f i).HasNonnegCoeffs) :
    (∏ i ∈ s, f i).HasNonnegCoeffs := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Polynomial.hasNonnegCoeffs_one (R := ℝ)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Multiset product of polynomials with nonnegative coefficients has nonnegative coefficients. -/
theorem hasNonnegCoeffs_multisetProd {S : Multiset ℝ[X]}
    (hS : ∀ P ∈ S, P.HasNonnegCoeffs) :
    S.prod.HasNonnegCoeffs := by
  induction S using Multiset.induction_on with
  | empty => simpa using Polynomial.hasNonnegCoeffs_one (R := ℝ)
  | cons P S ih =>
    rw [Multiset.prod_cons]
    exact (hS P (Multiset.mem_cons_self P S)).mul
      (ih fun Q hQ ↦ hS Q (Multiset.mem_cons_of_mem hQ))

/-- For `α ≤ 0`, the linear polynomial `X - C α` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_X_sub_C_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    (X - C α).HasNonnegCoeffs := by
  rw [Polynomial.hasNonnegCoeffs_iff]
  intro i
  rw [coeff_sub, coeff_X, coeff_C]
  rcases i with _ | _ | i <;> simp [hα]

/-- A real quadratic `X ^ 2 + C b * X + C c` with `0 ≤ b` and `0 ≤ c` has nonnegative
coefficients. -/
theorem hasNonnegCoeffs_quadratic_of_coeff_nonneg {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (X ^ 2 + C b * X + C c).HasNonnegCoeffs := by
  rw [Polynomial.hasNonnegCoeffs_iff]
  intro i
  rw [coeff_add, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  rcases i with _ | _ | _ | i <;> simp [hb, hc]

/-- For `0 ≤ α` and `q : ℕ`, the geometric-quotient polynomial
`∑_{i=0}^{q-1} α^{q - 1 - i} X^i` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_geomSum {α : ℝ} (hα : 0 ≤ α) (q : ℕ) :
    (∑ i ∈ Finset.range q, monomial i (α ^ (q - 1 - i))).HasNonnegCoeffs := by
  refine Polynomial.HasNonnegCoeffs.sum (Finset.range q) fun i _ ↦ ?_
  exact Polynomial.hasNonnegCoeffs_monomial i (pow_nonneg hα _)

/-- Evaluation of a nonzero polynomial with nonnegative coefficients at `x > 0` is strictly
positive. -/
theorem hasNonnegCoeffs_eval_pos_of_pos {P : ℝ[X]} (hP : P.HasNonnegCoeffs) (hP0 : P ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    0 < P.eval x := by
  rw [eval_eq_sum]
  have hmem : P.natDegree ∈ P.support := natDegree_mem_support_of_ne_zero hP0
  have hlead : 0 < P.leadingCoeff :=
    lt_of_le_of_ne (hP.coeff_nonneg P.natDegree) (Ne.symm (leadingCoeff_ne_zero.mpr hP0))
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hP.coeff_nonneg i) (pow_nonneg hx.le i))
    ⟨P.natDegree, hmem, mul_pos hlead (pow_pos hx _)⟩

/-- A nonzero polynomial with nonnegative coefficients has no positive real roots. -/
theorem hasNonnegCoeffs_not_isRoot_of_pos {P : ℝ[X]} (hP : P.HasNonnegCoeffs) (hP0 : P ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    ¬ P.IsRoot x :=
  (hasNonnegCoeffs_eval_pos_of_pos hP hP0 hx).ne'

private lemma exists_mem_sign_eq_firstSign {l : List ℝ} (hne : List.firstSign l ≠ 0) :
    ∃ x ∈ l, sign x = List.firstSign l := by
  induction l with
  | nil => simp at hne
  | cons b bs ihb =>
    by_cases hb : b = 0
    · subst hb
      rw [List.firstSign_zero_cons] at hne ⊢
      obtain ⟨x, hx1, hx2⟩ := ihb hne
      exact ⟨x, List.mem_cons_of_mem 0 hx1, hx2⟩
    · exact ⟨b, List.mem_cons_self, (List.firstSign_cons_of_ne_zero bs hb).symm⟩

/-- A list of nonnegative real numbers has `0` sign variations. -/
theorem list_signVariations_eq_zero_of_nonneg {l : List ℝ} (hl : ∀ x ∈ l, 0 ≤ x) :
    l.signVariations = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 0 ≤ a := hl a List.mem_cons_self
    have hl' : ∀ x ∈ l, 0 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
    rw [List.signVariations_cons, ih hl', add_zero, ite_eq_right_iff]
    intro hneg
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp at hneg
    · have hfs_nonneg : (0 : SignType) ≤ List.firstSign l := by
        rcases eq_or_ne (List.firstSign l) 0 with h0 | hne
        · simp [h0]
        · obtain ⟨x, hx_mem, hx_sign⟩ := exists_mem_sign_eq_firstSign hne
          rw [← hx_sign]
          exact sign_nonneg_iff.mpr (hl' x hx_mem)
      rw [sign_pos ha_pos, one_mul] at hneg
      rw [hneg] at hfs_nonneg
      exact absurd hfs_nonneg (by decide)

/-- A polynomial with nonnegative coefficients has `0` sign variations. -/
theorem hasNonnegCoeffs_signVariations_eq_zero {P : ℝ[X]} (hP : P.HasNonnegCoeffs) :
    P.signVariations = 0 := by
  rw [Polynomial.signVariations.eq_def]
  refine list_signVariations_eq_zero_of_nonneg fun x hx ↦ ?_
  by_cases hP0 : P = 0
  · subst hP0; simp at hx
  · rw [coeffList_of_ne_zero hP0, List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact hP.coeff_nonneg i

end PositiveCoefficients

section DescartesRuleOfSigns

/-- The number `Z(F)` of positive roots of `F : ℝ[X]`, counted with multiplicity. -/
noncomputable def posRootCount (P : ℝ[X]) : ℕ :=
  P.roots.countP (0 < ·)

/-- Unfolding equation for `posRootCount`. -/
theorem posRootCount_def : posRootCount = fun P : ℝ[X] ↦ P.roots.countP (0 < ·) := by rfl

/-- The Descartes sign-variation defect `ν(F) = V(F) - Z(F)`. -/
noncomputable def descartesDefect (P : ℝ[X]) : ℕ :=
  P.signVariations - posRootCount P

/-- Unfolding equation for `descartesDefect`. -/
theorem descartesDefect_def :
    descartesDefect = fun P : ℝ[X] ↦ P.signVariations - posRootCount P := by rfl

@[simp]
theorem posRootCount_zero : posRootCount (0 : ℝ[X]) = 0 := by
  simp [posRootCount]

@[simp]
theorem descartesDefect_zero : descartesDefect (0 : ℝ[X]) = 0 := by
  simp [descartesDefect]

/-- Positive root multiplicity is additive on nonzero products. -/
theorem posRootCount_mul {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    posRootCount (P * Q) = posRootCount P + posRootCount Q := by
  rw [posRootCount, roots_mul (mul_ne_zero hP hQ), Multiset.countP_add, posRootCount, posRootCount]

/-- Descartes's upper bound `Z(F) ≤ V(F)`. -/
theorem posRootCount_le_signVariations (P : ℝ[X]) :
    posRootCount P ≤ P.signVariations :=
  P.roots_countP_pos_le_signVariations

/-- Decomposition `V(F) = Z(F) + ν(F)`. -/
theorem signVariations_eq_posRootCount_add_descartesDefect (P : ℝ[X]) :
    P.signVariations = posRootCount P + descartesDefect P :=
  (Nat.add_sub_cancel' (posRootCount_le_signVariations P)).symm

/-- A polynomial with nonnegative coefficients has `0` positive roots. -/
theorem hasNonnegCoeffs_posRootCount_eq_zero {P : ℝ[X]} (hP : P.HasNonnegCoeffs) :
    posRootCount P = 0 := by
  have hle := posRootCount_le_signVariations P
  rw [hasNonnegCoeffs_signVariations_eq_zero hP] at hle
  omega

private lemma list_lastSign_zero_cons (l : List ℝ) :
    List.lastSign (0 :: l) = List.lastSign l := by
  rw [List.lastSign_cons, sign_zero]
  split_ifs with h
  · exact h.symm
  · rfl

private lemma list_even_signVariations_iff_firstSign_eq_lastSign {l : List ℝ}
    (hl : List.firstSign l ≠ 0) :
    Even l.signVariations ↔ List.firstSign l = List.lastSign l := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    by_cases ha : a = 0
    · subst ha
      simpa only [List.firstSign_zero_cons, list_lastSign_zero_cons,
        List.signVariations_zero_cons] using ih (by simpa using hl)
    · rw [List.firstSign_cons_of_ne_zero l ha, List.lastSign_cons, List.signVariations_cons]
      have ha' : sign a ≠ 0 := by simpa using ha
      by_cases hfl : List.firstSign l = 0
      · have hll : List.lastSign l = 0 := List.lastSign_eq_zero_iff_firstSign_eq_zero.mpr hfl
        have hsv : l.signVariations = 0 :=
          List.signVariations_eq_zero_of_forall_eq_zero (List.firstSign_eq_zero_iff.mp hfl)
        simp [hfl, hll, hsv]
      · have hll : List.lastSign l ≠ 0 :=
          List.lastSign_eq_zero_iff_firstSign_eq_zero.not.mpr hfl
        have ih' := ih hfl
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hll]
        revert ha' hfl hll ih'
        cases sign a <;> cases List.firstSign l <;> cases List.lastSign l <;>
          intro ha' hfl hll ih' <;> simp_all

private lemma firstSign_coeffList {P : ℝ[X]} (hP : P ≠ 0) :
    List.firstSign P.coeffList = sign P.leadingCoeff := by
  obtain ⟨ls, hls⟩ := coeffList_eq_cons_leadingCoeff hP
  rw [hls, List.firstSign_cons_of_ne_zero _ (leadingCoeff_ne_zero.mpr hP)]

private lemma lastSign_coeffList {P : ℝ[X]} (hP : P ≠ 0) :
    List.lastSign P.coeffList = sign (P.coeff P.natTrailingDegree) := by
  rw [← List.firstSign_reverse, coeffList_of_ne_zero hP, ← List.map_reverse, List.reverse_reverse]
  set k := P.natTrailingDegree
  have hk_ne : P.coeff k ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hP
  have hsplit : List.range (P.natDegree + 1) =
      List.range k ++ (k :: List.range' (k + 1) (P.natDegree - k)) := by
    have hk_le : k ≤ P.natDegree := natTrailingDegree_le_natDegree P
    refine List.ext_getElem (by simp; omega) fun idx h1 h2 ↦ ?_
    simp only [List.getElem_range]
    rcases lt_or_ge idx k with hlt | hge
    · rw [List.getElem_append_left (by simp only [List.length_range]; exact hlt),
        List.getElem_range]
    · rw [List.getElem_append_right (by simp only [List.length_range]; exact hge)]
      cases hd : idx - k with
      | zero =>
        have : idx = k := by omega
        subst this
        simp
      | succ d =>
        have hlen_sub : idx - (List.range k).length = d + 1 := by
          rw [List.length_range]
          exact hd
        simp only [hlen_sub, List.getElem_cons_succ, List.getElem_range']
        omega
  rw [hsplit, List.map_append, List.map_cons, List.firstSign_append]
  have hzero : List.firstSign ((List.range k).map P.coeff) = 0 := by
    rw [List.firstSign_eq_zero_iff]
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact coeff_eq_zero_of_lt_natTrailingDegree (List.mem_range.mp hi)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hzero h, List.firstSign_cons_of_ne_zero _ hk_ne]

private lemma sign_coeff_zero_eq_sign_leadingCoeff_mul_neg_one_pow {Q : ℝ[X]}
    (hQ0 : Q.coeff 0 ≠ 0) :
    sign (Q.coeff 0) = sign Q.leadingCoeff * (-1 : SignType) ^ posRootCount Q := by
  have hQne : Q ≠ 0 := fun h ↦ hQ0 (by simp [h])
  obtain ⟨M, hM, hQfac⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hQne
  have heval0 : Q.coeff 0 = Q.leadingCoeff *
      (Q.roots.map fun r ↦ -r).prod * (M.map fun q ↦ q.eval 0).prod := by
    have h0 := congrArg (eval 0) hQfac
    simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map,
      Function.comp_def, eval_sub, eval_X, zero_sub] at h0
    simpa [coeff_zero_eq_eval_zero] using h0
  have hMpos : 0 < (M.map fun q ↦ q.eval 0).prod := by
    refine Multiset.prod_pos fun y hy ↦ ?_
    rw [Multiset.mem_map] at hy
    obtain ⟨q, hqM, rfl⟩ := hy
    obtain ⟨hqm, hqi, hqd⟩ := hM q hqM
    have hpos_poly : q.IsPosRealPoly :=
      (isMonicIrreducibleQuadratic_iff.mpr ⟨hqm, hqd, hqi⟩).isPosRealPoly
    exact hpos_poly 0
  have hroots_sign : ∀ S : Multiset ℝ, (∀ r ∈ S, r ≠ 0) →
      sign (S.map fun r ↦ -r).prod = (-1 : SignType) ^ S.countP (0 < ·) := by
    intro S hS
    induction S using Multiset.induction_on with
    | empty => simp
    | cons r S ih =>
      have hr : r ≠ 0 := hS r (Multiset.mem_cons_self r S)
      have hS' : ∀ x ∈ S, x ≠ 0 := fun x hx ↦ hS x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.map_cons, Multiset.prod_cons, sign_mul, ih hS', Multiset.countP_cons]
      rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
      · have hnot : ¬ (0 < r) := by linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sign_pos (neg_pos.mpr hr_neg), one_mul]
        simp
      · exact absurd rfl hr
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_pos h, sign_neg (neg_lt_zero.mpr hr_pos),
          pow_succ']
  have hroots_ne : ∀ r ∈ Q.roots, r ≠ 0 := by
    intro r hr rfl
    have hroot : Q.IsRoot 0 := isRoot_of_mem_roots hr
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero] at hroot
    exact hQ0 hroot
  rw [heval0, sign_mul, sign_mul, sign_pos hMpos, mul_one, hroots_sign Q.roots hroots_ne,
    posRootCount]

/-- **Parity of Descartes's rule of signs**: the Descartes defect `ν(F) = V(F) - Z(F)` is always an
even natural number. -/
theorem even_descartesDefect (P : ℝ[X]) : Even (descartesDefect P) := by
  by_cases hP : P = 0
  · subst hP; simp
  · rw [descartesDefect_def]
    have hdvd : X ^ P.natTrailingDegree ∣ P :=
      X_pow_dvd_iff.mpr fun d hd ↦ coeff_eq_zero_of_lt_natTrailingDegree hd
    obtain ⟨Q, hPQ⟩ := hdvd
    have hQne : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP)
    have htrail : P.coeff P.natTrailingDegree = Q.coeff 0 := by
      have hcoeff := congrArg (fun R : ℝ[X] ↦ R.coeff (0 + P.natTrailingDegree)) hPQ
      rw [coeff_X_pow_mul] at hcoeff
      simpa using hcoeff
    have hQ0 : Q.coeff 0 ≠ 0 := by
      rw [← htrail]
      exact coeff_natTrailingDegree_ne_zero.mpr hP
    have hlead : P.leadingCoeff = Q.leadingCoeff := by
      rw [hPQ, leadingCoeff_mul, leadingCoeff_X_pow, one_mul]
    have hroots : posRootCount P = posRootCount Q := by
      have hxpow : posRootCount (X ^ P.natTrailingDegree) = 0 := by
        rw [posRootCount, roots_X_pow, Multiset.countP_nsmul, ← Multiset.cons_zero 0,
          Multiset.countP_cons_of_neg _ (lt_irrefl 0), Multiset.countP_zero, mul_zero]
      rw [hPQ, posRootCount_mul (pow_ne_zero _ X_ne_zero) hQne, hxpow, zero_add]
    have hfirst : List.firstSign P.coeffList ≠ 0 := by
      rw [firstSign_coeffList hP]
      simpa using leadingCoeff_ne_zero.mpr hP
    have heven_V : Even P.signVariations ↔
        sign P.leadingCoeff = sign (P.coeff P.natTrailingDegree) := by
      rw [Polynomial.signVariations.eq_def,
        list_even_signVariations_iff_firstSign_eq_lastSign hfirst,
        firstSign_coeffList hP, lastSign_coeffList hP]
    have hsign_rel := sign_coeff_zero_eq_sign_leadingCoeff_mul_neg_one_pow hQ0
    rw [← hlead, ← htrail, ← hroots] at hsign_rel
    have hlc_ne : sign P.leadingCoeff ≠ 0 := by
      simpa using leadingCoeff_ne_zero.mpr hP
    have heven_Z : Even (posRootCount P) ↔
        sign P.leadingCoeff = sign (P.coeff P.natTrailingDegree) := by
      rw [hsign_rel, Nat.even_iff]
      have hmod : posRootCount P % 2 = 0 ∨ posRootCount P % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hmod with h0 | h1
      · have hpow : (-1 : SignType) ^ posRootCount P = 1 := by
          rw [← Nat.div_add_mod (posRootCount P) 2, h0, add_zero, pow_mul]
          norm_num
        simp [h0, hpow]
      · have hpow : (-1 : SignType) ^ posRootCount P = -1 := by
          rw [← Nat.div_add_mod (posRootCount P) 2, h1, pow_add, pow_mul, pow_one]
          norm_num
        rw [hpow]
        have hfalse_left : ¬ (posRootCount P % 2 = 0) := by omega
        have hfalse_right : ¬ (sign P.leadingCoeff = sign P.leadingCoeff * -1) := by
          intro heq
          cases hlc : sign P.leadingCoeff with
          | zero => exact hlc_ne hlc
          | pos => rw [hlc] at heq; exact absurd heq (by decide)
          | neg => rw [hlc] at heq; exact absurd heq (by decide)
        exact iff_of_false hfalse_left hfalse_right
    have hle := posRootCount_le_signVariations P
    have heq_parity : Even P.signVariations ↔ Even (posRootCount P) := heven_V.trans heven_Z.symm
    rw [Nat.even_sub hle]
    exact heq_parity

end DescartesRuleOfSigns

end Papers.arxiv_2209_15599
