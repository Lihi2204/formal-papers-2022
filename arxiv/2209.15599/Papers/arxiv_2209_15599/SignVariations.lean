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

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2209_15599.PositiveCoeffs

import TauCeti.Data.List.SignVariations

/-!
# Alternating Sign Variations and Sparsity Invariance

This module formalizes the two sign-variation lemmas from Appendix A of Melvyn B. Nathanson,
*Descartes's "Rule of Signs'' and Poincaré's Positivstellensatz* (`arXiv:2209.15599`):

1. `\label{Poincare:lemma:alternate}`: `V(∏_{a ∈ S} (X - a)) = |S|` for positive `a ∈ S`.
2. `\label{Poincare:lemma:VLM}`: `V(L(X) * M(X^q)) = V(M(X))` whenever `q ≥ 1` and `L` is nonzero
   of degree `< q` with nonnegative coefficients.

## Main declarations

* `Papers.«arxiv-2209.15599».signVariations_prod_X_sub_C`: alternating sign variations
  `V(∏_{a ∈ S} (X - a)) = |S|` for positive `a ∈ S`.
* `Papers.«arxiv-2209.15599».poincare_signVariations_mul_expand`: invariance `V(L(X) M(X^q)) = V(M)`
  when `L` is nonzero of degree `< q` with nonnegative coefficients.
* `Papers.«arxiv-2209.15599».signVariations_expand`: `V(M(X^q)) = V(M)` for `q ≥ 1`.
* `Papers.«arxiv-2209.15599».poincare_signVariations_mul_expand_eq_expand`: direct
  `V(L(X) M(X^q)) = V(M(X^q))` form of `\label{Poincare:lemma:VLM}`.

## Source correspondence

* `main.tex` (`arXiv:2209.15599`):
  - `\label{Poincare:lemma:alternate}`: `signVariations_prod_X_sub_C`.
  - `\label{Poincare:lemma:VLM}`: `poincare_signVariations_mul_expand`,
    `poincare_signVariations_mul_expand_eq_expand`.
-/

public section

namespace Papers.arxiv_2209_15599

open Polynomial SignType

section AlternatingAndSparsityLemmas

private lemma prod_X_sub_C_natDegree_and_coeff_sign {S : Multiset ℝ} (hS : ∀ a ∈ S, 0 < a) :
    (S.map fun a ↦ X - C a).prod.natDegree = S.card ∧
      ∀ j ≤ S.card, 0 < (-1 : ℝ) ^ (S.card - j) * (S.map fun a ↦ X - C a).prod.coeff j := by
  induction S using Multiset.induction_on with
  | empty =>
    simp
  | cons a S ih =>
    have ha : 0 < a := hS a (Multiset.mem_cons_self a S)
    obtain ⟨hdegQ, hcoeffQ⟩ := ih fun r hr ↦ hS r (Multiset.mem_cons_of_mem hr)
    set Q := (S.map fun r ↦ X - C r).prod
    have hQmonic : Q.Monic := monic_multisetProd_X_sub_C S
    have hprod_eq : ((a ::ₘ S).map fun r ↦ X - C r).prod = (X - C a) * Q := by
      rw [Multiset.map_cons, Multiset.prod_cons]
    have hdeg_new : ((X - C a) * Q).natDegree = S.card + 1 := by
      rw [natDegree_mul (X_sub_C_ne_zero a) hQmonic.ne_zero, natDegree_X_sub_C, hdegQ, add_comm]
    refine ⟨by rw [hprod_eq, hdeg_new, Multiset.card_cons], fun j hj ↦ ?_⟩
    rw [hprod_eq, Multiset.card_cons, sub_mul, coeff_sub, coeff_C_mul]
    rcases j with _ | j
    · simp only [Nat.sub_zero, coeff_X_mul_zero, zero_sub]
      have h0 := hcoeffQ 0 (Nat.zero_le _)
      rw [Nat.sub_zero] at h0
      calc
        0 < a * ((-1 : ℝ) ^ S.card * Q.coeff 0) := mul_pos ha h0
        _ = (-1 : ℝ) ^ (S.card + 1) * -(a * Q.coeff 0) := by
          rw [pow_succ]
          ring
    · rw [coeff_X_mul]
      have hj_le : j ≤ S.card := Nat.succ_le_succ_iff.mp (by simpa using hj)
      have hexp1 : S.card + 1 - (j + 1) = S.card - j := by omega
      rw [hexp1]
      by_cases hjm : j = S.card
      · subst hjm
        have hQgt : Q.coeff (S.card + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hQgt, mul_zero, sub_zero]
        exact hcoeffQ S.card le_rfl
      · have hj1_le : j + 1 ≤ S.card := by omega
        have hexp2 : S.card - j = (S.card - (j + 1)) + 1 := by omega
        have hterm1 : 0 < (-1 : ℝ) ^ (S.card - j) * Q.coeff j := hcoeffQ j hj_le
        have hterm2 : 0 < a * ((-1 : ℝ) ^ (S.card - (j + 1)) * Q.coeff (j + 1)) :=
          mul_pos ha (hcoeffQ (j + 1) hj1_le)
        have hid : (-1 : ℝ) ^ (S.card - j) * (Q.coeff j - a * Q.coeff (j + 1)) =
            (-1 : ℝ) ^ (S.card - j) * Q.coeff j +
              a * ((-1 : ℝ) ^ (S.card - (j + 1)) * Q.coeff (j + 1)) := by
          rw [hexp2, pow_succ']
          ring
        rw [hid]
        exact add_pos hterm1 hterm2

private lemma list_signVariations_alt_neg_one (m : ℕ) :
    ((List.range (m + 1)).map fun k ↦ (-1 : SignType) ^ k).signVariations = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : List.range (m + 2) = 0 :: 1 :: (List.range m).map (· + 2) := by
      rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def, Nat.add_assoc]
    rw [hsplit, List.map_cons, List.map_cons, pow_zero, pow_one]
    have hstep :
        ((1 : SignType) :: (-1 : SignType) ::
            ((List.range m).map (· + 2)).map (fun k ↦ (-1 : SignType) ^ k)).signVariations =
          ((-1 : SignType) ::
              ((List.range m).map (· + 2)).map (fun k ↦ (-1 : SignType) ^ k)).signVariations +
            1 := by
      rw [List.signVariations_cons_cons_of_ne_zero _ (by decide) (by decide)]
      rw [ite_eq_right_iff.mpr (by decide)]
    have htail :
        ((-1 : SignType) :: ((List.range m).map (· + 2)).map (fun k ↦ (-1 : SignType) ^ k)) =
          ((List.range (m + 1)).map fun k ↦ (-1 : SignType) ^ k).map ((-1 : SignType) * ·) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.map_map, pow_zero,
        List.map_cons, mul_one, List.map_map]
      congr 1
    rw [hstep, htail, List.signVariations_map_signType_mul_left _ (by decide), ih]

private lemma sign_neg_one_pow (k : ℕ) : sign ((-1 : ℝ) ^ k) = (-1 : SignType) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, sign_mul, ih, sign_neg (by norm_num : (-1 : ℝ) < 0)]

/-- **Alternating sign variations** (`\label{Poincare:lemma:alternate}`): if `a > 0` for every
`a ∈ S`, then `V(∏_{a ∈ S} (X - a)) = |S|`. -/
theorem signVariations_prod_X_sub_C {S : Multiset ℝ} (hS : ∀ a ∈ S, 0 < a) :
    (S.map fun a ↦ X - C a).prod.signVariations = S.card := by
  obtain ⟨hdeg, hcoeff⟩ := prod_X_sub_C_natDegree_and_coeff_sign hS
  set P := (S.map fun a ↦ X - C a).prod
  have hP0 : P ≠ 0 := (monic_multisetProd_X_sub_C S).ne_zero
  rw [Polynomial.signVariations.eq_def, coeffList_of_ne_zero hP0, hdeg]
  have hrev : (List.range (S.card + 1)).reverse =
      (List.range (S.card + 1)).map fun j ↦ S.card - j := by
    refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
    simp only [List.length_reverse, List.length_range] at h1
    simp [List.getElem_reverse, List.getElem_range]
  rw [hrev, List.map_map]
  have hmap_sign :
      ((List.range (S.card + 1)).map (P.coeff ∘ fun j ↦ S.card - j)).map sign =
        ((List.range (S.card + 1)).map fun k ↦ (-1 : SignType) ^ k) := by
    rw [List.map_map]
    refine List.map_congr_left fun k hk ↦ ?_
    have hk_le : k ≤ S.card := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    have hsub : S.card - (S.card - k) = k := Nat.sub_sub_self hk_le
    have hpos := hcoeff (S.card - k) (Nat.sub_le _ _)
    rw [hsub] at hpos
    have hsign_eq : sign ((-1 : ℝ) ^ k * P.coeff (S.card - k)) = 1 := sign_pos hpos
    rw [sign_mul, sign_neg_one_pow] at hsign_eq
    simp only [Function.comp_def]
    cases hp : (-1 : SignType) ^ k <;>
      cases hs : sign (P.coeff (S.card - k)) <;> simp_all
  rw [← List.signVariations_map_sign, hmap_sign, list_signVariations_alt_neg_one]

private lemma coeff_mul_expand_block {q : ℕ} (hq : 1 ≤ q) {L : ℝ[X]}
    (hLdeg : L.natDegree < q) (M : ℝ[X]) (i j : ℕ) (hj : j < q) :
    (L * M.expand ℝ q).coeff (q * i + j) = L.coeff j * M.coeff i := by
  rw [coeff_mul]
  have hmem : (j, q * i) ∈ Finset.antidiagonal (q * i + j) := by
    rw [Finset.mem_antidiagonal]
    omega
  rw [Finset.sum_eq_single (j, q * i)]
  · rw [coeff_expand_mul' (by omega : 0 < q)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : q ≤ x.1
    · have hL0 : L.coeff x.1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hL0]
    · have hx1_lt : x.1 < q := by omega
      by_cases hdvd : q ∣ x.2
      · obtain ⟨i', hi'⟩ := hdvd
        have hsum : x.1 + q * i' = q * i + j := by rw [← hi']; exact hx
        have hmod : (x.1 + q * i') % q = (q * i + j) % q := congrArg (· % q) hsum
        rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod, Nat.mod_eq_of_lt hx1_lt,
          Nat.mod_eq_of_lt hj] at hmod
        have hi_eq : q * i' = q * i := by omega
        have hi'eq : i' = i := Nat.mul_left_cancel (by omega : 0 < q) hi_eq
        exact absurd (Prod.ext hmod (by rw [hi', hi_eq])) hne
      · have hM0 : (M.expand ℝ q).coeff x.2 = 0 := by
          rw [coeff_expand (by omega : 0 < q), ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
        simp [hM0]
  · intro hnot
    exact absurd hmem hnot

private lemma signVariations_block {q : ℕ} (L : ℝ[X]) (hLpos : L.HasNonnegCoeffs) (r : ℝ) :
    ((List.range q).reverse.map fun j ↦ r * L.coeff j).signVariations = 0 := by
  by_cases hr : r = 0
  · subst hr
    refine List.signVariations_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    simp
  · have hmap : ((List.range q).reverse.map fun j ↦ r * L.coeff j) =
        ((List.range q).reverse.map L.coeff).map (r * ·) := by
      rw [List.map_map]
      rfl
    rw [hmap, List.signVariations_map_mul_left _ hr]
    refine list_signVariations_eq_zero_of_nonneg fun x hx ↦ ?_
    rw [List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact hLpos.coeff_nonneg j

private lemma firstSign_of_all_eq_zero_or_sign {l : List ℝ} {s : SignType}
    (hall : ∀ x ∈ l, x = 0 ∨ sign x = s) (hne_all : ¬ ∀ x ∈ l, x = 0) :
    List.firstSign l = s := by
  induction l with
  | nil => simp at hne_all
  | cons a l ih =>
    by_cases ha : a = 0
    · subst ha
      rw [List.firstSign_zero_cons]
      exact ih (fun x hx ↦ hall x (List.mem_cons_of_mem 0 hx))
        (fun h ↦ hne_all fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact h x hx')
    · rw [List.firstSign_cons_of_ne_zero l ha]
      exact (hall a List.mem_cons_self).resolve_left ha

private lemma firstSign_block {q : ℕ} {L : ℝ[X]} (hL0 : L ≠ 0)
    (hLdeg : L.natDegree < q) (hLpos : L.HasNonnegCoeffs) (r : ℝ) :
    List.firstSign ((List.range q).reverse.map fun j ↦ r * L.coeff j) = sign r := by
  by_cases hr : r = 0
  · subst hr
    rw [sign_zero, List.firstSign_eq_zero_iff]
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    simp
  · refine firstSign_of_all_eq_zero_or_sign ?_ ?_
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      by_cases hj : L.coeff j = 0
      · exact .inl (by simp [hj])
      · refine .inr ?_
        have hj_pos : 0 < L.coeff j := lt_of_le_of_ne (hLpos.coeff_nonneg j) (Ne.symm hj)
        rw [sign_mul, sign_pos hj_pos, mul_one]
    · intro hzero
      have hmem : r * L.coeff L.natDegree ∈
          ((List.range q).reverse.map fun j ↦ r * L.coeff j) :=
        List.mem_map.mpr ⟨L.natDegree, List.mem_reverse.mpr (List.mem_range.mpr hLdeg), rfl⟩
      exact mul_ne_zero hr (leadingCoeff_ne_zero.mpr hL0) (hzero _ hmem)

private lemma lastSign_block {q : ℕ} {L : ℝ[X]} (hL0 : L ≠ 0)
    (hLdeg : L.natDegree < q) (hLpos : L.HasNonnegCoeffs) (r : ℝ) :
    List.lastSign ((List.range q).reverse.map fun j ↦ r * L.coeff j) = sign r := by
  by_cases hr : r = 0
  · subst hr
    rw [sign_zero, List.lastSign_eq_zero_iff]
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    simp
  · rw [← List.firstSign_reverse]
    refine firstSign_of_all_eq_zero_or_sign ?_ ?_
    · intro x hx
      rw [List.mem_reverse, List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      by_cases hj : L.coeff j = 0
      · exact .inl (by simp [hj])
      · refine .inr ?_
        have hj_pos : 0 < L.coeff j := lt_of_le_of_ne (hLpos.coeff_nonneg j) (Ne.symm hj)
        rw [sign_mul, sign_pos hj_pos, mul_one]
    · intro hzero
      have hmem : r * L.coeff L.natDegree ∈
          ((List.range q).reverse.map fun j ↦ r * L.coeff j).reverse :=
        List.mem_reverse.mpr
          (List.mem_map.mpr ⟨L.natDegree, List.mem_reverse.mpr (List.mem_range.mpr hLdeg), rfl⟩)
      exact mul_ne_zero hr (leadingCoeff_ne_zero.mpr hL0) (hzero _ hmem)

private lemma firstSign_flatMap_block {q : ℕ} {L : ℝ[X]} (hL0 : L ≠ 0)
    (hLdeg : L.natDegree < q) (hLpos : L.HasNonnegCoeffs) (cs : List ℝ) :
    List.firstSign (cs.flatMap fun r ↦ (List.range q).reverse.map fun j ↦ r * L.coeff j) =
      List.firstSign cs := by
  induction cs with
  | nil => simp
  | cons b bs ihb =>
    rw [List.flatMap_cons, List.firstSign_append, firstSign_block hL0 hLdeg hLpos b, ihb]
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb]

private lemma list_signVariations_flatMap_block {q : ℕ} {L : ℝ[X]} (hL0 : L ≠ 0)
    (hLdeg : L.natDegree < q) (hLpos : L.HasNonnegCoeffs) (cs : List ℝ) :
    (cs.flatMap fun r ↦ (List.range q).reverse.map fun j ↦ r * L.coeff j).signVariations =
      cs.signVariations := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    rw [List.flatMap_cons, List.signVariations_append, List.signVariations_cons,
      signVariations_block L hLpos a, lastSign_block hL0 hLdeg hLpos a, zero_add, ih,
      firstSign_flatMap_block hL0 hLdeg hLpos cs]

private lemma list_signVariations_replicate_zero_append (k : ℕ) (l : List ℝ) :
    (List.replicate k 0 ++ l).signVariations = l.signVariations := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.signVariations_zero_cons, ih]

private lemma length_flatMap_of_all_eq {α β : Type*} (l : List α) (f : α → List β)
    (q : ℕ) (hlen : ∀ a ∈ l, (f a).length = q) :
    (l.flatMap f).length = l.length * q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hlen a List.mem_cons_self,
      ih (fun b hb ↦ hlen b (List.mem_cons_of_mem a hb)), List.length_cons,
      Nat.succ_mul, Nat.add_comm]

private lemma getElem_flatMap_of_all_length_eq {α β : Type*} (l : List α) (f : α → List β)
    (q : ℕ) (hq : 0 < q) (hlen : ∀ a ∈ l, (f a).length = q) (idx : ℕ)
    (hidx : idx < (l.flatMap f).length) :
    (l.flatMap f)[idx] =
      (f (l[idx / q]'(by
        have htot := length_flatMap_of_all_eq l f q hlen
        rw [htot] at hidx
        exact Nat.div_lt_iff_lt_mul hq |>.mpr hidx)))[idx % q]'(by
          rw [hlen _ (List.getElem_mem _)]
          exact Nat.mod_lt _ hq) := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a l ih =>
    have ha : (f a).length = q := hlen a List.mem_cons_self
    have hl : ∀ b ∈ l, (f b).length = q := fun b hb ↦ hlen b (List.mem_cons_of_mem a hb)
    have hcons : List.flatMap f (a :: l) = f a ++ List.flatMap f l := List.flatMap_cons
    by_cases hlt : idx < q
    · have hdiv : idx / q = 0 := Nat.div_eq_of_lt hlt
      have hmod : idx % q = idx := Nat.mod_eq_of_lt hlt
      simp only [hcons, List.getElem_append_left (by omega : idx < (f a).length), hdiv, hmod,
        List.getElem_cons_zero]
    · have hge : q ≤ idx := Nat.le_of_not_lt hlt
      have hsub : idx - q < (l.flatMap f).length := by
        rw [List.flatMap_cons, List.length_append, ha] at hidx
        omega
      have ih' := ih hl (idx - q) hsub
      have hdiv : idx / q = (idx - q) / q + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hge, Nat.add_div_right _ hq]
      have hmod : (idx - q) % q = idx % q := by
        conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mod_right]
      simp only [hcons, List.getElem_append_right (by omega : (f a).length ≤ idx), ha]
      rw [ih']
      simp [hdiv, hmod]

/-- **Sparsity sign-variation invariance** (`\label{Poincare:lemma:VLM}`): if `L(X)` is a nonzero
polynomial of degree `< q` with nonnegative coefficients, then for every `M(X) ∈ ℝ[X]`,
`V(L(X) M(X^q)) = V(M(X))`. -/
theorem poincare_signVariations_mul_expand {q : ℕ} (hq : 1 ≤ q) {L : ℝ[X]} (hL0 : L ≠ 0)
    (hLdeg : L.natDegree < q) (hLpos : L.HasNonnegCoeffs) (M : ℝ[X]) :
    (L * M.expand ℝ q).signVariations = M.signVariations := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hLM0 : L * M.expand ℝ q ≠ 0 :=
      mul_ne_zero hL0 ((expand_ne_zero (by omega : 0 < q)).mpr hM)
    have hdeg_le : (L * M.expand ℝ q).natDegree ≤ M.natDegree * q + (q - 1) := by
      calc
        (L * M.expand ℝ q).natDegree ≤ L.natDegree + (M.expand ℝ q).natDegree :=
          natDegree_mul_le
        _ = L.natDegree + M.natDegree * q := by rw [natDegree_expand]
        _ ≤ (q - 1) + M.natDegree * q := by omega
        _ = M.natDegree * q + (q - 1) := by omega
    set N := (M.natDegree + 1) * q
    have hN_ge : (L * M.expand ℝ q).natDegree + 1 ≤ N := by
      have : (M.natDegree + 1) * q = M.natDegree * q + q := by ring
      omega
    have hpad : ((List.range N).reverse.map (L * M.expand ℝ q).coeff).signVariations =
        (L * M.expand ℝ q).signVariations := by
      have hsplit : List.range N =
          List.range ((L * M.expand ℝ q).natDegree + 1) ++
            List.range' ((L * M.expand ℝ q).natDegree + 1)
              (N - ((L * M.expand ℝ q).natDegree + 1)) := by
        refine List.ext_getElem (by simp; omega) fun idx h1 h2 ↦ ?_
        simp only [List.getElem_range]
        rcases lt_or_ge idx ((L * M.expand ℝ q).natDegree + 1) with hlt | hge
        · rw [List.getElem_append_left (by simp only [List.length_range]; exact hlt),
            List.getElem_range]
        · rw [List.getElem_append_right (by simp only [List.length_range]; exact hge),
            List.getElem_range']
          simp only [List.length_range]
          omega
      rw [Polynomial.signVariations.eq_def, coeffList_of_ne_zero hLM0, hsplit, List.reverse_append,
        List.map_append]
      have hzeros : ((List.range' ((L * M.expand ℝ q).natDegree + 1)
          (N - ((L * M.expand ℝ q).natDegree + 1))).reverse.map (L * M.expand ℝ q).coeff) =
          List.replicate (N - ((L * M.expand ℝ q).natDegree + 1)) 0 := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun x hx ↦ ?_⟩
        rw [List.mem_map] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        rw [List.mem_reverse, List.mem_range'] at hk
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzeros, list_signVariations_replicate_zero_append]
    have hflat : ((List.range N).reverse.map (L * M.expand ℝ q).coeff) =
        (M.coeffList.flatMap fun r ↦ (List.range q).reverse.map fun j ↦ r * L.coeff j) := by
      rw [coeffList_of_ne_zero hM, List.flatMap_map]
      refine List.ext_getElem ?_ ?_
      · have hlen_each : ∀ r ∈ (List.range (M.natDegree + 1)).reverse,
            ((List.range q).reverse.map fun j ↦ M.coeff r * L.coeff j).length = q := by
          intro _ _; simp
        simp only [List.length_map, List.length_reverse, List.length_range]
        rw [length_flatMap_of_all_eq _ _ q hlen_each, List.length_reverse, List.length_range]
      · intro idx h1 h2
        simp only [List.length_map, List.length_reverse, List.length_range] at h1
        have hidx_lt : idx < (M.natDegree + 1) * q := h1
        set i_rev := idx / q
        set j_rev := idx % q
        have hj_rev_lt : j_rev < q := Nat.mod_lt idx (by omega)
        have hi_rev_lt : i_rev < M.natDegree + 1 := Nat.div_lt_iff_lt_mul (by omega) |>.mpr hidx_lt
        set i := M.natDegree - i_rev
        set j := q - 1 - j_rev
        have hj_lt : j < q := by omega
        have hN_sub : N - 1 - idx = q * i + j := by
          have hdiv : q * i_rev + j_rev = idx := Nat.div_add_mod idx q
          have hN_eq : N = (M.natDegree + 1) * q := rfl
          have hmul_sub : q * i + j = q * (M.natDegree - i_rev) + (q - 1 - j_rev) := rfl
          have hq1 : q * M.natDegree + q - 1 = (M.natDegree + 1) * q - 1 := by
            have : (M.natDegree + 1) * q = q * M.natDegree + q := by ring
            omega
          have hmul_eq : q * (M.natDegree - i_rev) + q * i_rev = q * M.natDegree := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : i_rev ≤ M.natDegree)]
          omega
        have hget1 : ((List.range N).reverse.map (L * M.expand ℝ q).coeff)[idx] =
            L.coeff j * M.coeff i := by
          simp only [List.getElem_map, List.getElem_reverse, List.getElem_range]
          have hlen_eq : (List.range N).length - 1 - idx = N - 1 - idx := by simp
          rw [hlen_eq, hN_sub]
          exact coeff_mul_expand_block hq hLdeg M i j hj_lt
        have hget2 : ((List.range (M.natDegree + 1)).reverse.flatMap
            (fun r ↦ (List.range q).reverse.map fun k ↦ M.coeff r * L.coeff k))[idx] =
            M.coeff i * L.coeff j := by
          have hlen_each : ∀ r ∈ (List.range (M.natDegree + 1)).reverse,
              ((List.range q).reverse.map fun k ↦ M.coeff r * L.coeff k).length = q := by
            intro _ _
            simp
          rw [getElem_flatMap_of_all_length_eq _ _ q (by omega) hlen_each]
          simp [i_rev, j_rev, i, j]
        rw [hget1, hget2, mul_comm]
    rw [← hpad, hflat, list_signVariations_flatMap_block hL0 hLdeg hLpos,
      ← Polynomial.signVariations.eq_def]

/-- Expanding `M(X)` to `M(X^q)` for `q ≥ 1` preserves `signVariations`. -/
theorem signVariations_expand {q : ℕ} (hq : 1 ≤ q) (M : ℝ[X]) :
    (M.expand ℝ q).signVariations = M.signVariations := by
  have hdeg : (1 : ℝ[X]).natDegree < q := by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  have h := poincare_signVariations_mul_expand hq one_ne_zero hdeg
    (Polynomial.hasNonnegCoeffs_one (R := ℝ)) M
  simpa using h

/-- Direct form of `\label{Poincare:lemma:VLM}`: `V(L(X) * M(X^q)) = V(M(X^q))` whenever `q ≥ 1`
and `L` is nonzero of degree `< q` with nonnegative coefficients. -/
theorem poincare_signVariations_mul_expand_eq_expand {q : ℕ} (hq : 1 ≤ q) {L : ℝ[X]} (hL0 : L ≠ 0)
    (hLdeg : L.natDegree < q) (hLpos : L.HasNonnegCoeffs) (M : ℝ[X]) :
    (L * M.expand ℝ q).signVariations = (M.expand ℝ q).signVariations := by
  rw [poincare_signVariations_mul_expand hq hL0 hLdeg hLpos M, signVariations_expand hq M]

end AlternatingAndSparsityLemmas

end Papers.arxiv_2209_15599
