module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "On a Two-Parameter
   Family of Generalizations of Pascal's Triangle", arXiv:2209.01377,
   https://arxiv.org/abs/2209.01377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Papers.arxiv_2209_01377.Basic
public import Papers.arxiv_2209_01377.ElementaryIdentities
public import Papers.arxiv_2209_01377.Polynomials

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Zero-Band, Boundary, and Near-Diagonal Identities

Formalization of the maximum-comb bound, zero-band vanishing identity, vertical
and diagonal boundary identities (`\label{I:j^p}` and `\label{I:binom^p}`), and near-diagonal
identities from Section 6 of Michael A. Allen, *On a Two-Parameter Family of
Generalizations of Pascal's Triangle* (`arXiv:2209.01377`).

## Main declarations

- `Papers.arxiv_2209_01377.maxCombsBoard`,
  `Papers.arxiv_2209_01377.combCount_le_maxCombsBoard`: maximum comb bound on
  $(mJ + R)$-boards.
- `Papers.arxiv_2209_01377.chb_zero_band`: zero-band vanishing identity.
- `Papers.arxiv_2209_01377.chb_vertical_boundary`,
  `chb_vertical_boundary_rat`: vertical boundary identity and its rational falling-factorial form.
- `Papers.arxiv_2209_01377.chb_diagonal_boundary`: diagonal boundary identity.
- `Papers.arxiv_2209_01377.chb_near_diag_one`,
  `Papers.arxiv_2209_01377.chb_near_diag_two`,
  `Papers.arxiv_2209_01377.chb_near_diag_general`: near-diagonal identities for $s = 1$, $s = 2$,
  and general $s \ge 1$ via compositions.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 6 (`\label{s:idn}`, lines 648–807): Eq. `\label{e:K}`, zero-band identity, Identities
    `\label{I:j^p}` and `\label{I:binom^p}`, and near-diagonal identities.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_01377

open Finset

private lemma card_filter_lt_fin (m r : ℕ) (hr : r ≤ m) :
    #(Finset.univ.filter fun i : Fin m ↦ i.val < r) = r := by
  conv_rhs => rw [← Fintype.card_fin r, ← Finset.card_univ]
  refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
    (fun x _ ↦ ⟨⟨x.val, lt_of_lt_of_le x.isLt hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, Fin.ext rfl⟩)

private lemma card_filter_not_lt_fin (m r : ℕ) (hr : r ≤ m) :
    #(Finset.univ.filter fun i : Fin m ↦ ¬ i.val < r) = m - r := by
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun i : Fin m ↦ i.val < r)
  rw [Finset.card_univ, Fintype.card_fin, card_filter_lt_fin m r hr] at htot; omega

private lemma prod_fin_ite (m r : ℕ) (hr : r ≤ m) {α : Type*} [CommMonoid α] (p q : α) :
    (∏ i : Fin m, if i.val < r then p else q) = q ^ (m - r) * p ^ r := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    card_filter_lt_fin m r hr, card_filter_not_lt_fin m r hr, mul_comm]

private lemma sum_fin_ite (m r : ℕ) (hr : r ≤ m) (p q : ℕ) :
    (∑ i : Fin m, if i.val < r then p else q) = r * p + (m - r) * q := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    card_filter_lt_fin m r hr, card_filter_not_lt_fin m r hr, smul_eq_mul, smul_eq_mul]

private lemma sum_tuple_fin_succ {α : Type*} [CommSemiring α]
    (F : ℕ → ℕ → α) (m s : ℕ) :
    (∑ f ∈ (Finset.univ : Finset (Fin (m + 1) → Fin (s + 1))).filter
        (fun f ↦ ∑ i, (f i).val = s), ∏ i : Fin (m + 1), F i.val (f i).val) =
      ∑ a ∈ Finset.range (s + 1), F 0 a *
        ∑ g ∈ (Finset.univ : Finset (Fin m → Fin (s - a + 1))).filter
          (fun g ↦ ∑ i, (g i).val = s - a), ∏ i : Fin m, F (i.val + 1) (g i).val := by
  simp_rw [Finset.mul_sum]; symm; rw [Finset.sum_sigma']
  let f_map : (a : ℕ) × (Fin m → Fin (s - a + 1)) → Fin (m + 1) → Fin (s + 1) :=
    fun x ↦ if h : x.1 ≤ s then
      Fin.cons ⟨x.1, Nat.lt_succ_of_le h⟩ fun i ↦ ⟨(x.2 i).val, by omega⟩
    else fun _ ↦ 0
  refine Finset.sum_bij (fun x _ ↦ f_map x) ?_ ?_ ?_ ?_
  · rintro ⟨a, g⟩ hmem; rcases Finset.mem_sigma.mp hmem with ⟨ha, hg⟩
    have has : a ≤ s := Finset.mem_range_succ_iff.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [f_map, dite_eq_left has]; rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, (Finset.mem_filter.mp hg).2]; omega
  · rintro ⟨a₁, g₁⟩ hmem₁ ⟨a₂, g₂⟩ hmem₂ hEq
    have has₁ : a₁ ≤ s := Finset.mem_range_succ_iff.mp (Finset.mem_sigma.mp hmem₁).1
    have has₂ : a₂ ≤ s := Finset.mem_range_succ_iff.mp (Finset.mem_sigma.mp hmem₂).1
    have hEq' :
        (Fin.cons ⟨a₁, Nat.lt_succ_of_le has₁⟩ fun i ↦ ⟨(g₁ i).val, by omega⟩ :
          Fin (m + 1) → Fin (s + 1)) =
        Fin.cons ⟨a₂, Nat.lt_succ_of_le has₂⟩ fun i ↦ ⟨(g₂ i).val, by omega⟩ := by
      simpa [f_map, dite_eq_left has₁, dite_eq_left has₂] using hEq
    have ha12 : a₁ = a₂ := by
      simpa using congrArg (fun f : Fin (m + 1) → Fin (s + 1) ↦ (f 0).val) hEq'
    subst ha12; congr 1; ext i
    simpa using congrArg (fun f : Fin (m + 1) → Fin (s + 1) ↦ (f i.succ).val) hEq'
  · intro f hf; have hf_sum : ∑ i, (f i).val = s := (Finset.mem_filter.mp hf).2
    rw [Fin.sum_univ_succ] at hf_sum; have hf0 : (f 0).val ≤ s := by omega
    let g : Fin m → Fin (s - (f 0).val + 1) := fun i ↦ ⟨(f i.succ).val, by
      have hle := Finset.single_le_sum_of_canonicallyOrdered
        (f := fun j : Fin m ↦ (f j.succ).val) (Finset.mem_univ i)
      omega⟩
    refine ⟨⟨(f 0).val, g⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range_succ_iff.mpr hf0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ g, by simp only [g]; omega⟩⟩, ?_⟩
    simp only [f_map, dite_eq_left hf0]; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  · rintro ⟨a, g⟩ hmem
    have has : a ≤ s := Finset.mem_range_succ_iff.mp (Finset.mem_sigma.mp hmem).1
    simp only [f_map, dite_eq_left has]; rw [Fin.prod_univ_succ]; simp

private lemma coeff_fin_prod :
    ∀ (m : ℕ) (P : Fin m → Polynomial ℤ) (k : ℕ),
      (∏ i : Fin m, P i).coeff k =
        ∑ f ∈ (Finset.univ : Finset (Fin m → Fin (k + 1))).filter (fun f ↦ ∑ i, (f i).val = k),
          ∏ i : Fin m, (P i).coeff (f i).val
  | 0, P, k => by
    simp only [Fin.prod_univ_zero, Polynomial.coeff_one]
    have huniv : (Finset.univ : Finset (Fin 0 → Fin (k + 1))) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
    rw [huniv, Finset.filter_singleton, Fin.sum_univ_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk, Finset.sum_empty]
  | m + 1, P, k => by
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (P 0).coeff a * (∏ i : Fin m, P i.succ).coeff b), Nat.succ_eq_add_one]
    simp_rw [coeff_fin_prod m (fun i ↦ P i.succ)]
    let F : ℕ → ℕ → ℤ := fun i u ↦ if h : i < m + 1 then (P ⟨i, h⟩).coeff u else 0
    have hF0 : ∀ u, F 0 u = (P 0).coeff u := fun u ↦ dite_eq_left (Nat.zero_lt_succ m)
    have hFs : ∀ (i : Fin m) (u : ℕ), F (i.val + 1) u = (P i.succ).coeff u :=
      fun i u ↦ dite_eq_left (Nat.succ_lt_succ i.isLt)
    simp_rw [← hF0, ← hFs, ← sum_tuple_fin_succ F m k]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [F, dite_eq_left i.isLt]

private lemma sum_tuple_eq_single_of_le (m k : ℕ) (u : Fin m → ℕ)
    (hu_le : ∀ i, u i ≤ k) (hu_sum : ∑ i, u i = k)
    (G : Fin m → ℕ → ℤ) (hG : ∀ i x, u i < x → G i x = 0) :
    (∑ f ∈ (Finset.univ : Finset (Fin m → Fin (k + 1))).filter (fun f ↦ ∑ i, (f i).val = k),
      ∏ i : Fin m, G i (f i).val) = ∏ i : Fin m, G i (u i) := by
  let f₀ : Fin m → Fin (k + 1) := fun i ↦ ⟨u i, Nat.lt_succ_of_le (hu_le i)⟩
  have hf₀_mem : f₀ ∈ (Finset.univ : Finset (Fin m → Fin (k + 1))).filter
      (fun f ↦ ∑ i, (f i).val = k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sum⟩
  refine Finset.sum_eq_single f₀ ?_ ?_
  · intro f hf hfne; by_contra hprod
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)), (f i).val ≤ u i := fun i _ ↦ by
      by_contra hlt
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) (hG i (f i).val (not_le.mp hlt)))
    have hconst :=
      (Finset.sum_eq_sum_iff_of_le hle).mp ((Finset.mem_filter.mp hf).2.trans hu_sum.symm)
    exact hfne (funext fun i ↦ Fin.ext (hconst i (Finset.mem_univ i)))
  · intro hnot; exact (hnot hf₀_mem).elim

private lemma chb_eq_coeff_prod_genFibPoly {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (A : Fin m → ℕ) (r b : ℕ) (hr : r ≤ m)
    (hA : ∀ i : Fin m, A i = if i.val < r then b + 1 else b) (k : ℕ) :
    (chb m t ((m : ℤ) * b + r - ((t : ℤ) - 1) * k) k : ℤ) =
      (∏ i : Fin m, genFibPoly t (A i)).coeff k := by
  have hprod_eq :
      (∏ i : Fin m, genFibPoly t (A i)) =
        (genFibPoly t b) ^ (m - r) * (genFibPoly t (b + 1)) ^ r := by
    have h1 : (∏ i : Fin m, genFibPoly t (A i)) =
        ∏ i : Fin m, if i.val < r then genFibPoly t (b + 1) else genFibPoly t b := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [hA i]; split_ifs <;> rfl
    rw [h1, prod_fin_ite m r hr]
  rw [hprod_eq]
  rcases eq_or_lt_of_le hr with hEq | hlt
  · subst r
    have hch := chb_eq_coeff_pow_mul hm ht hm (b + 1) k
    have hsub : (m : ℤ) * ((b + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - ((t : ℤ) - 1) * k =
        (m : ℤ) * b + m - ((t : ℤ) - 1) * k := by push_cast; ring
    rw [hsub] at hch; simpa using hch
  · exact chb_eq_coeff_pow_mul hm ht hlt b k

private lemma le_of_coeff_genFibPoly_ne_zero {t L u : ℕ} (ht : 2 ≤ t)
    (hne : (genFibPoly t L).coeff u ≠ 0) : u * t ≤ L := by
  rw [coeff_genFibPoly_eq_choose ht L u] at hne
  split_ifs at hne with hlt
  · exact (hne rfl).elim
  · have hle : u ≤ L - (t - 1) * u := by
      by_contra hnot; rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hnot)] at hne; exact hne rfl
    have ht1 : t = 1 + (t - 1) := by omega
    calc u * t = u * (1 + (t - 1)) := by rw [← ht1]
      _ = u + (t - 1) * u := by ring
      _ ≤ L := by omega

/-! ### Maximum Comb Count and Zero-Band Identity -/

/-- Maximum number of `(1, m - 1; t)`-combs that can be used in a tiling of an `(m * J + R)`-board
with `0 ≤ R < m` (Eq. `\ref{e:K}`). -/
def maxCombsBoard (m t J R : ℕ) : ℕ :=
  if J % t < t - 1 then m * (J - J % t) / t
  else m * (J + 1 - t) / t + R

/-- Unfolding lemma for `maxCombsBoard`. -/
theorem maxCombsBoard_def (m t J R : ℕ) :
    maxCombsBoard m t J R =
      if J % t < t - 1 then m * (J - J % t) / t
      else m * (J + 1 - t) / t + R := rfl

/-- In any `(1, m - 1; t)`-comb tiling of an `(m * J + R)`-board (`1 ≤ m`, `2 ≤ t`, `R < m`),
the number of combs is at most `maxCombsBoard m t J R`. -/
theorem combCount_le_maxCombsBoard {m t J R : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (hR : R < m)
    {P : Finpartition (Finset.Icc 1 (m * J + R))} (hP : IsCombTiling m t (m * J + R) P) :
    combCount t P ≤ maxCombsBoard m t J R := by
  let tup := combBoardTupleEquiv hm ht (Nat.le_of_lt hR) ⟨P, hP⟩
  have hsum := sum_combCount_combBoardTupleEquiv hm ht (Nat.le_of_lt hR) P hP
  have hle_i : ∀ i : Fin m,
      combCount t (tup.1 i) ≤ (if i.val < R then (J + 1) / t else J / t) := fun i ↦ by
    have h1 := card_parts_add_mul_combCount le_rfl ht (tup.2 i)
    have h2 := combCount_le_card_parts t (tup.1 i)
    have hmul : combCount t (tup.1 i) * t ≤ if i.val < R then J + 1 else J := by
      have ht1 : t = 1 + (t - 1) := by omega
      calc combCount t (tup.1 i) * t
          = combCount t (tup.1 i) * (1 + (t - 1)) := congrArg (combCount t (tup.1 i) * ·) ht1
        _ = combCount t (tup.1 i) + (t - 1) * combCount t (tup.1 i) := by ring
        _ ≤ #(tup.1 i).parts + (t - 1) * combCount t (tup.1 i) := Nat.add_le_add_right h2 _
        _ = if i.val < R then J + 1 else J := h1
    split_ifs at hmul ⊢ <;> exact (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr hmul
  have hsum_le : combCount t P ≤ R * ((J + 1) / t) + (m - R) * (J / t) := by
    rw [← hsum, ← sum_fin_ite m R (Nat.le_of_lt hR) ((J + 1) / t) (J / t)]
    exact Finset.sum_le_sum fun i _ ↦ hle_i i
  refine le_trans hsum_le (le_of_eq ?_); rw [maxCombsBoard_def]
  have hdivJ := Nat.div_add_mod J t; have hmodJ : J % t < t := Nat.mod_lt J (by omega : 0 < t)
  have hRm : R + (m - R) = m := Nat.add_sub_cancel' (Nat.le_of_lt hR)
  split_ifs with hlt
  · have hJ1_div : (J + 1) / t = J / t := by
      have hEq : J + 1 = (J % t + 1) + (J / t) * t := by
        calc J + 1 = t * (J / t) + J % t + 1 := by rw [hdivJ]
          _ = (J % t + 1) + (J / t) * t := by ring
      rw [hEq, Nat.add_mul_div_right _ _ (by omega : 0 < t), Nat.div_eq_of_lt (by omega), zero_add]
    have hsub_eq : m * (J - J % t) = (m * (J / t)) * t := by
      rw [show J - J % t = t * (J / t) by omega]; ring
    rw [hJ1_div, hsub_eq, Nat.mul_div_cancel _ (by omega : 0 < t)]
    calc R * (J / t) + (m - R) * (J / t) = (R + (m - R)) * (J / t) := by ring
      _ = m * (J / t) := by rw [hRm]
  · have hmod_eq : J % t = t - 1 := by omega
    have hJ1_div : (J + 1) / t = J / t + 1 := by
      have hEq : J + 1 = (J / t + 1) * t := by
        calc J + 1 = t * (J / t) + J % t + 1 := by rw [hdivJ]
          _ = t * (J / t) + (t - 1) + 1 := by rw [hmod_eq]
          _ = (J / t + 1) * t := by rw [add_assoc, Nat.sub_add_cancel (by omega)]; ring
      rw [hEq, Nat.mul_div_cancel _ (by omega : 0 < t)]
    have hsub_eq : m * (J + 1 - t) = (m * (J / t)) * t := by
      rw [show J + 1 - t = t * (J / t) by omega]; ring
    rw [hJ1_div, hsub_eq, Nat.mul_div_cancel _ (by omega : 0 < t)]
    calc R * (J / t + 1) + (m - R) * (J / t) = (R + (m - R)) * (J / t) + R := by ring
      _ = m * (J / t) + R := by rw [hRm]

/-- Zero-band identity (Section `\label{s:idn}`, line 648): for `1 ≤ j`, `2 ≤ m`, `2 ≤ t`,
`1 ≤ p ≤ m - 1`, and `1 - (t - 2)p ≤ r ≤ p`, `chb m t (mj - r) (mj - p) = 0`. -/
theorem chb_zero_band {j m t p : ℕ} (hj : 1 ≤ j) (hm : 2 ≤ m) (ht : 2 ≤ t)
    (hp1 : 1 ≤ p) (hpm : p ≤ m - 1) {r : ℤ}
    (hr1 : 1 - ((t : ℤ) - 2) * p ≤ r) (hr2 : r ≤ p) :
    chb m t ((m : ℤ) * j - r) ((m : ℤ) * j - p) = 0 := by
  have hm1 : 1 ≤ m := by omega
  have hpmj : p ≤ m * j := le_trans (by omega) (Nat.le_mul_of_pos_right m hj)
  set k := m * j - p
  have hk_cast : ((k : ℕ) : ℤ) = (m : ℤ) * j - p := by rw [Int.ofNat_sub hpmj]; push_cast; rfl
  have hch := ch_eq_chb_int hm1 ht ((m : ℤ) * j - r + ((t : ℤ) - 1) * k) k
  rw [show (m : ℤ) * j - r + ((t : ℤ) - 1) * k - ((t : ℤ) - 1) * k = (m : ℤ) * j - r by ring] at hch
  rw [← hk_cast, ← hch]
  have htp_lt : (t : ℤ) * p < (t : ℤ) * m :=
    mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr (by omega)) (by omega)
  have htm_le : (t : ℤ) * m ≤ (t : ℤ) * m * j :=
    le_mul_of_one_le_right (by positivity) (Int.ofNat_le.mpr hj)
  have hsum_eq :
      (m : ℤ) * j - r + ((t : ℤ) - 1) * k = (t : ℤ) * m * j - (r + ((t : ℤ) - 1) * p) := by
    rw [hk_cast]; ring
  have hp1_Z : (1 : ℤ) ≤ p := Int.ofNat_le.mpr hp1
  have htp_eq : ((t : ℤ) - 1) * p = ((t : ℤ) - 2) * p + p := by ring
  have hge1 : (1 : ℤ) ≤ r + ((t : ℤ) - 1) * p := by linarith [hr1, hp1_Z, htp_eq]
  set d := (r + ((t : ℤ) - 1) * p).toNat
  have hd_cast : ((d : ℕ) : ℤ) = r + ((t : ℤ) - 1) * p := Int.toNat_of_nonneg (by omega)
  have hd_pos : 1 ≤ d := Int.ofNat_lt.mp (by rw [hd_cast]; omega)
  have hd_lt : d < t * m := Int.ofNat_lt.mp (by push_cast; linarith)
  have htmj_gt : d ≤ t * m * j := Int.ofNat_le.mp (by push_cast; linarith)
  set N := t * m * j - d
  have hN_cast : ((N : ℕ) : ℤ) = (t : ℤ) * m * j - (r + ((t : ℤ) - 1) * p) := by
    rw [Int.ofNat_sub htmj_gt, hd_cast]; push_cast; rfl
  rw [hsum_eq, ← hN_cast, ch_ofNat, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; rcases mem_boardCombTilings_iff.mp hP with ⟨hPt, hPc⟩
  set J := N / m; set R := N % m
  have hR_lt : R < m := Nat.mod_lt N hm1; have hJR : m * J + R = N := Nat.div_add_mod N m
  have combCount_le_of_eq : ∀ {M : ℕ} (hM : m * J + R = M)
      {Q : Finpartition (Finset.Icc 1 M)}, IsCombTiling m t M Q →
      combCount t Q ≤ maxCombsBoard m t J R := by
    rintro M rfl Q hQ; exact combCount_le_maxCombsBoard hm1 ht hR_lt hQ
  have hmax := combCount_le_of_eq hJR hPt; rw [hPc] at hmax
  have htmj_eq : t * m * j = m * (t * j) := by ring
  have h1 : N + d = m * (t * j) := by rw [← htmj_eq]; exact Nat.sub_add_cancel htmj_gt
  have htm_le' : t * m ≤ m * (t * j) :=
    Nat.mul_comm t m ▸ Nat.mul_le_mul_left m (Nat.le_mul_of_pos_right t hj)
  have h3 : m * (t * j - t) + t * m = m * (t * j) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm m t]; exact Nat.sub_add_cancel htm_le'
  have hJ_lo : t * j - t ≤ J := by
    have hmul : m * (t * j - t) < m * (J + 1) := by rw [Nat.mul_add, mul_one]; omega
    exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left hm1).mp hmul)
  have hJ_hi : J < t * j := (Nat.mul_lt_mul_left hm1).mp (by omega)
  set s := t * j - J; have hs_lo : 1 ≤ s := by omega
  have hR_eq : R + d = s * m := by
    have hsm : m * s ≤ m * (t * j) := Nat.mul_le_mul_left m (by omega)
    have h2 : m * J + s * m = m * (t * j) := by
      rw [show J = t * j - s by omega, Nat.mul_sub_left_distrib, Nat.mul_comm s m]
      exact Nat.sub_add_cancel hsm
    omega
  have hk_lt : maxCombsBoard m t J R < k := by
    rw [maxCombsBoard_def]
    have ht1 : t * j = t * (j - 1) + t := by
      conv_lhs => rw [← Nat.sub_add_cancel hj, Nat.mul_add, mul_one]
    rcases eq_or_lt_of_le hs_lo with hs1 | hs_gt
    · have hJ_eq1 : J = t * (j - 1) + (t - 1) := by omega
      have hJ_mod : J % t = t - 1 := by
        rw [hJ_eq1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_right (by omega : ¬ (J % t < t - 1))]
      have hmul_div : m * (J + 1 - t) / t = m * (j - 1) := by
        rw [show J + 1 - t = t * (j - 1) by omega,
          show m * (t * (j - 1)) = (m * (j - 1)) * t by ring,
          Nat.mul_div_cancel _ (by omega : 0 < t)]
      have hR_Z : (R : ℤ) = m - r - ((t : ℤ) - 1) * p := by
        have hRm : (R : ℤ) + (d : ℤ) = (m : ℤ) := by
          simpa [← hs1] using (show (R : ℤ) + (d : ℤ) = (s : ℤ) * (m : ℤ) by exact_mod_cast hR_eq)
        rw [hd_cast] at hRm; linarith
      have hmj1_Z : ((m * (j - 1) : ℕ) : ℤ) = (m : ℤ) * j - m := by
        rw [Nat.cast_mul, Int.ofNat_sub hj]; push_cast; ring
      rw [hmul_div]
      exact Int.ofNat_lt.mp (by rw [Nat.cast_add, hmj1_Z, hR_Z, hk_cast]; linarith [hr1, htp_eq])
    · have hJ_eqs : J = t * (j - 1) + (t - s) := by omega
      have hJ_mod : J % t = t - s := by
        rw [hJ_eqs, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [ite_eq_left (by omega : J % t < t - 1)]
      have hmul_div : m * (J - J % t) / t = m * (j - 1) := by
        rw [show J - J % t = t * (j - 1) by rw [hJ_mod, hJ_eqs]; exact Nat.add_sub_cancel _ _,
          show m * (t * (j - 1)) = (m * (j - 1)) * t by ring,
          Nat.mul_div_cancel _ (by omega : 0 < t)]
      rw [hmul_div, show m * (j - 1) = m * j - m by rw [Nat.mul_sub_left_distrib, mul_one]]
      have hpm' : p < m := by omega
      have hmj_ge : m ≤ m * j := Nat.le_mul_of_pos_right m hj
      dsimp only [k]; omega
  omega

/-! ### Boundary Identities (`\label{I:j^p}` and `\label{I:binom^p}`) -/

/-- Identity `\label{I:j^p}` (line 686): vertical boundary entries of `chb m t`. -/
theorem chb_vertical_boundary {j m t s r : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) (ht : 2 ≤ t)
    (hs : s ≤ t - 2) (hr : r ≤ m) :
    chb m t (m * (j + s - 1) + r) (m * (j - 1)) =
      Nat.choose (j + s - 1) s ^ (m - r) * Nat.choose (j + s) (s + 1) ^ r := by
  set b := t * (j - 1) + s; set k := m * (j - 1)
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := Int.ofNat_sub hj
  have harg1 : (m : ℤ) * ((j : ℤ) + s - 1) + r = (m : ℤ) * b + r - ((t : ℤ) - 1) * k := by
    dsimp only [b, k]; push_cast; rw [hj1]; ring
  have harg2 : (m : ℤ) * ((j : ℤ) - 1) = (k : ℤ) := by dsimp only [k]; push_cast; rw [hj1]
  let A : Fin m → ℕ := fun i ↦ if i.val < r then b + 1 else b
  have hZ :
      (chb m t ((m : ℤ) * ((j : ℤ) + s - 1) + r) ((m : ℤ) * ((j : ℤ) - 1)) : ℤ) =
        ((Nat.choose (j + s - 1) s ^ (m - r) * Nat.choose (j + s) (s + 1) ^ r : ℕ) : ℤ) := by
    rw [harg1, harg2, chb_eq_coeff_prod_genFibPoly hm ht A r b hr (fun _ ↦ rfl) k,
      coeff_fin_prod,
      sum_tuple_eq_single_of_le m k (fun _ ↦ j - 1)
        (fun _ ↦ Nat.le_mul_of_pos_left (j - 1) hm) (by simp [k])
        (fun i x ↦ (genFibPoly t (A i)).coeff x)
        (fun i x hlt ↦ by
          by_contra hne; have hmul := le_of_coeff_genFibPoly_ne_zero ht hne
          have hAi_lt : A i < t * j := by
            have ht1' : t * j = t * (j - 1) + t := by
              conv_lhs => rw [← Nat.sub_add_cancel hj, Nat.mul_add, mul_one]
            dsimp only [A]; split_ifs <;> omega
          have hxj : x < j := (Nat.mul_lt_mul_right (by omega : 0 < t)).mp
            (by rw [mul_comm j t]; exact lt_of_le_of_lt hmul hAi_lt)
          omega)]
    have hprod_val :
        (∏ i : Fin m, (genFibPoly t (A i)).coeff (j - 1)) =
          ∏ i : Fin m, if i.val < r then
            (Nat.choose (j + s) (s + 1) : ℤ) else (Nat.choose (j + s - 1) s : ℤ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [A]
      have htj : (t - 1) * (j - 1) + (j - 1) = t * (j - 1) := by
        have ht1' : t = 1 + (t - 1) := by omega
        calc (t - 1) * (j - 1) + (j - 1) = (1 + (t - 1)) * (j - 1) := by ring
          _ = t * (j - 1) := by rw [← ht1']
      split_ifs with hir
      · rw [coeff_genFibPoly_eq_choose ht (b + 1) (j - 1),
          ite_eq_right (by omega : ¬ (b + 1 < (t - 1) * (j - 1))),
          show b + 1 - (t - 1) * (j - 1) = j + s by omega,
          ← Nat.choose_symm (by omega : j - 1 ≤ j + s),
          show (j + s) - (j - 1) = s + 1 by omega]
      · rw [coeff_genFibPoly_eq_choose ht b (j - 1),
          ite_eq_right (by omega : ¬ (b < (t - 1) * (j - 1))),
          show b - (t - 1) * (j - 1) = j + s - 1 by omega,
          ← Nat.choose_symm (by omega : j - 1 ≤ j + s - 1),
          show (j + s - 1) - (j - 1) = s by omega]
    rw [hprod_val, prod_fin_ite m r hr]; push_cast; rfl
  exact Int.ofNat.inj hZ

private lemma succ_mul_choose_eq' :
    ∀ n k : ℕ, (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k
  | _, 0 => by simp
  | 0, k + 1 => by
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2),
      Nat.choose_eq_zero_of_lt (by omega : 0 < k + 1)]; simp
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose_eq' n k; have h2 := succ_mul_choose_eq' n (k + 1)
    rw [Nat.choose_succ_succ (n + 1) (k + 1)]
    calc (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 2))
        = (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
            (k + 2) * (n + 1).choose (k + 2) := by ring
      _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1) := by
            rw [h1, h2]
      _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
      _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by rw [← Nat.choose_succ_succ n k]; ring

/-- Rational closed form of Identity `\label{I:j^p}` (line 692). -/
theorem chb_vertical_boundary_rat {j m t s r : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) (ht : 2 ≤ t)
    (hs : s ≤ t - 2) (hr : r ≤ m) :
    (chb m t (m * (j + s - 1) + r) (m * (j - 1)) : ℚ) =
      ((∏ i ∈ Finset.range s, ((j + i : ℕ) : ℚ)) / (s.factorial : ℚ)) ^ m *
        (((j + s : ℕ) : ℚ) / ((s + 1 : ℕ) : ℚ)) ^ r := by
  rw [chb_vertical_boundary hj hm ht hs hr]
  have hprod_choose : ∀ u : ℕ,
      (u.factorial : ℚ) * (Nat.choose (j + u - 1) u : ℚ) =
        ∏ i ∈ Finset.range u, ((j + i : ℕ) : ℚ) := fun u ↦ by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Finset.prod_range_succ, ← ih]
      have h2 := succ_mul_choose_eq' (j + u - 1) u
      rw [← (by omega : j + (u + 1) - 1 = (j + u - 1) + 1)] at h2
      have h2Q : ((u : ℚ) + 1) * (Nat.choose (j + (u + 1) - 1) (u + 1) : ℚ) =
          ((j : ℚ) + u) * (Nat.choose (j + u - 1) u : ℚ) := by
        have : ((u + 1 : ℕ) : ℚ) = (u : ℚ) + 1 := by push_cast; rfl
        have : ((j + u : ℕ) : ℚ) = (j : ℚ) + u := by push_cast; rfl
        exact_mod_cast h2
      rw [Nat.factorial_succ]; push_cast
      rw [mul_comm ((u : ℚ) + 1) (u.factorial : ℚ), mul_assoc, h2Q]; ring
  have hch1 : (Nat.choose (j + s - 1) s : ℚ) =
      (∏ i ∈ Finset.range s, ((j + i : ℕ) : ℚ)) / (s.factorial : ℚ) :=
    (eq_div_iff_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))).mpr
      (by rw [mul_comm]; exact hprod_choose s)
  have hch2 : (Nat.choose (j + s) (s + 1) : ℚ) =
      (Nat.choose (j + s - 1) s : ℚ) * (((j + s : ℕ) : ℚ) / ((s + 1 : ℕ) : ℚ)) := by
    have h2 := succ_mul_choose_eq' (j + s - 1) s
    rw [(by omega : (j + s - 1) + 1 = j + s)] at h2
    have h2Q : ((s + 1 : ℕ) : ℚ) * (Nat.choose (j + s) (s + 1) : ℚ) =
        ((j + s : ℕ) : ℚ) * (Nat.choose (j + s - 1) s : ℚ) := by exact_mod_cast h2
    have hs1_ne : ((s + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
    field_simp; linarith
  push_cast; rw [hch2, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr, hch1]; simp

/-- Identity `\label{I:binom^p}` (line 717): diagonal boundary entries of `chb m t`. -/
theorem chb_diagonal_boundary {m j t p : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (ht : 2 ≤ t)
    (hp : p ≤ m) :
    chb m t (m * j + (t - 2) * p) (m * j - p) = Nat.choose (j + t - 2) (t - 1) ^ p := by
  have hpmj : p ≤ m * j := le_trans hp (Nat.le_mul_of_pos_right m hj)
  set k := m * j - p
  have hk_cast : ((k : ℕ) : ℤ) = (m : ℤ) * j - p := by rw [Int.ofNat_sub hpmj]; push_cast; rfl
  have htj_pos : 1 ≤ t * j := Nat.mul_pos (by omega) hj
  have harg1 :
      (m : ℤ) * j + ((t : ℤ) - 2) * p =
        (m : ℤ) * (t * j - 1 : ℕ) + ((m - p : ℕ) : ℤ) - ((t : ℤ) - 1) * k := by
    have htj1 : ((t * j - 1 : ℕ) : ℤ) = (t : ℤ) * j - 1 := Int.ofNat_sub htj_pos
    have hmp : ((m - p : ℕ) : ℤ) = (m : ℤ) - p := Int.ofNat_sub hp
    rw [htj1, hmp, hk_cast]; ring
  let A : Fin m → ℕ := fun i ↦ if i.val < m - p then (t * j - 1) + 1 else t * j - 1
  let u : Fin m → ℕ := fun i ↦ if i.val < m - p then j else j - 1
  have hu_le : ∀ i : Fin m, u i ≤ k := fun i ↦ by
    dsimp only [u, k]; split_ifs with hip
    · have hmj_ge : j ≤ m * j - (m - 1) := by
        have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
        conv_rhs => rw [hm1, Nat.add_mul, one_mul]
        have := Nat.le_mul_of_pos_right (m - 1) hj; omega
      have := Nat.sub_le_sub_left (by omega : p ≤ m - 1) (m * j); omega
    · have hmj1 : m * j - m = m * (j - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      have hsub := Nat.sub_le_sub_left hp (m * j)
      have hle := Nat.le_mul_of_pos_left (j - 1) hm; omega
  have hu_sum : ∑ i : Fin m, u i = k := by
    have h1 : (∑ i : Fin m, u i) = (m - p) * j + (m - (m - p)) * (j - 1) :=
      sum_fin_ite m (m - p) (Nat.sub_le m p) j (j - 1)
    rw [Nat.sub_sub_self hp] at h1
    have h2 : p * (j - 1) = p * j - p := by rw [Nat.mul_sub_left_distrib, mul_one]
    have h3 : (m - p) * j = m * j - p * j := Nat.mul_sub_right_distrib m p j
    have h4 : p ≤ p * j := Nat.le_mul_of_pos_right p hj
    have h5 : p * j ≤ m * j := Nat.mul_le_mul_right j hp; omega
  have hZ :
      (chb m t ((m : ℤ) * j + ((t : ℤ) - 2) * p) ((m : ℤ) * j - p) : ℤ) =
        ((Nat.choose (j + t - 2) (t - 1) ^ p : ℕ) : ℤ) := by
    rw [← hk_cast, harg1,
      chb_eq_coeff_prod_genFibPoly hm ht A (m - p) (t * j - 1) (Nat.sub_le m p) (fun _ ↦ rfl) k,
      coeff_fin_prod,
      sum_tuple_eq_single_of_le m k u hu_le hu_sum
        (fun i x ↦ (genFibPoly t (A i)).coeff x)
        (fun i x hlt ↦ by
          by_contra hne; have hmul := le_of_coeff_genFibPoly_ne_zero ht hne
          dsimp only [A, u] at hlt hmul; split_ifs at hlt hmul
          · rw [Nat.sub_add_cancel htj_pos, mul_comm t j] at hmul
            have hle_j : x ≤ j := Nat.le_of_mul_le_mul_right hmul (by omega); omega
          · have hxj : x < j := (Nat.mul_lt_mul_right (by omega : 0 < t)).mp
              (by rw [mul_comm j t]; exact lt_of_le_of_lt hmul (Nat.sub_lt htj_pos zero_lt_one))
            omega)]
    have hprod_val :
        (∏ i : Fin m, (genFibPoly t (A i)).coeff (u i)) =
          ∏ i : Fin m, if i.val < m - p then
            (1 : ℤ) else (Nat.choose (j + t - 2) (t - 1) : ℤ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [A, u]; split_ifs with hip
      · have htj_eq : (t - 1) * j + j = t * j := by
          have ht1 : t = 1 + (t - 1) := by omega
          calc (t - 1) * j + j = (1 + (t - 1)) * j := by ring
            _ = t * j := by rw [← ht1]
        rw [Nat.sub_add_cancel htj_pos, coeff_genFibPoly_eq_choose ht (t * j) j,
          ite_eq_right (by omega : ¬ (t * j < (t - 1) * j)),
          show t * j - (t - 1) * j = j by omega, Nat.choose_self]; rfl
      · have htj_eq : (t - 1) * (j - 1) + (j + t - 2) = t * j - 1 := by
          have ht1_le : 1 ≤ t := by omega
          have hjt2_le : 2 ≤ j + t := by omega
          zify [ht1_le, hj, htj_pos, hjt2_le]; ring
        rw [coeff_genFibPoly_eq_choose ht (t * j - 1) (j - 1),
          ite_eq_right (by omega : ¬ (t * j - 1 < (t - 1) * (j - 1))),
          show t * j - 1 - (t - 1) * (j - 1) = j + t - 2 by omega,
          ← Nat.choose_symm (by omega : j - 1 ≤ j + t - 2),
          show (j + t - 2) - (j - 1) = t - 1 by omega]
    rw [hprod_val, prod_fin_ite m (m - p) (Nat.sub_le m p), Nat.sub_sub_self hp]; simp
  exact Int.ofNat.inj hZ

/-! ### Near-Diagonal Identities -/

private def consComposition {s : ℕ} (a : Fin s) (c : Composition (s - (a.val + 1))) :
    Composition s where
  blocks := (a.val + 1) :: c.blocks
  blocks_pos := fun hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.succ_pos _
    · exact c.blocks_pos hx
  blocks_sum := by rw [List.sum_cons, c.blocks_sum]; omega

private def consCompositionEquiv {s : ℕ} (hs : 1 ≤ s) :
    (a : Fin s) × Composition (s - (a.val + 1)) ≃ Composition s where
  toFun x := consComposition x.1 x.2
  invFun c :=
    have hne : c.blocks ≠ [] := fun h ↦ by
      have hsum := c.blocks_sum; rw [h, List.sum_nil] at hsum; omega
    let b := c.blocks.head hne
    have hb_mem : b ∈ c.blocks := List.head_mem hne
    have hb_pos : 1 ≤ b := c.one_le_blocks hb_mem
    have hb_le : b ≤ s := c.blocks_le hb_mem
    ⟨⟨b - 1, by omega⟩,
      { blocks := c.blocks.tail
        blocks_pos := fun hx ↦ c.blocks_pos (List.mem_of_mem_tail hx)
        blocks_sum := by
          have hsum := c.blocks_sum
          conv_lhs at hsum => rw [← List.cons_head_tail hne, List.sum_cons]
          change b + c.blocks.tail.sum = s at hsum; dsimp only; omega }⟩
  left_inv x := by
    rcases x with ⟨a, c⟩
    exact Sigma.ext (Fin.ext (by simp [consComposition]))
      (heq_of_eq (Composition.ext (by simp [consComposition])))
  right_inv c := by
    ext1
    have hne : c.blocks ≠ [] := fun h ↦ by
      have hsum := c.blocks_sum; rw [h, List.sum_nil] at hsum; omega
    have hb_pos : 1 ≤ c.blocks.head hne := c.one_le_blocks (List.head_mem hne)
    simp only [consComposition]; rw [Nat.sub_add_cancel hb_pos, List.cons_head_tail hne]

private lemma composition_zero_unique (c : Composition 0) :
    c = ⟨[], fun h ↦ (List.not_mem_nil h).elim, rfl⟩ := by
  ext1; refine List.eq_nil_iff_forall_not_mem.mpr fun x hx ↦ ?_
  have hpos : 1 ≤ x := c.one_le_blocks hx
  have hle : x ≤ c.blocks.sum := List.le_sum_of_mem hx
  have hsum : c.blocks.sum = 0 := c.blocks_sum; omega

private lemma sum_tuple_eq_sum_composition (g : ℕ → ℕ) (hg0 : g 0 = 1) :
    ∀ (m s : ℕ),
      (∑ r ∈ (Finset.univ : Finset (Fin m → Fin (s + 1))).filter (fun r ↦ ∑ i, (r i).val = s),
        ∏ i : Fin m, g (r i).val) =
      ∑ c : Composition s,
        Nat.choose m c.length * ∏ i : Fin c.length, g c.blocks[i.1]
  | 0, 0 => by
    have huniv : (Finset.univ : Finset (Fin 0 → Fin 1)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
    let c₀ : Composition 0 := ⟨[], fun h ↦ (List.not_mem_nil h).elim, rfl⟩
    rw [huniv, Finset.filter_singleton, ite_eq_left (by simp), Finset.sum_singleton,
      Fintype.sum_eq_single c₀ (fun c hc ↦ (hc (composition_zero_unique c)).elim)]
    change 1 = Nat.choose 0 0 * ∏ i : Fin 0, g c₀.blocks[i.1]; simp
  | 0, s + 1 => by
    have hempty :
        (Finset.univ : Finset (Fin 0 → Fin (s + 2))).filter
          (fun r ↦ ∑ i, (r i).val = s + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro r _; simp
    rw [hempty, Finset.sum_empty]
    exact (Finset.sum_eq_zero fun c _ ↦ by
      rw [Nat.choose_eq_zero_of_lt (c.length_pos_of_pos (Nat.succ_pos s)), zero_mul]).symm
  | m + 1, s => by
    rw [sum_tuple_fin_succ (fun _ u ↦ g u) m s]
    have hih : ∀ a ∈ Finset.range (s + 1),
        (∑ r' ∈ (Finset.univ : Finset (Fin m → Fin (s - a + 1))).filter
          (fun r' ↦ ∑ i, (r' i).val = s - a), ∏ i : Fin m, g (r' i).val) =
        ∑ c' : Composition (s - a),
          Nat.choose m c'.length * ∏ i : Fin c'.length, g c'.blocks[i.1] :=
      fun a _ ↦ sum_tuple_eq_sum_composition g hg0 m (s - a)
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hih a ha]]
    cases s with
    | zero =>
      let c₀ : Composition 0 := ⟨[], fun h ↦ (List.not_mem_nil h).elim, rfl⟩
      rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, hg0, one_mul,
        Fintype.sum_eq_single c₀ (fun c hc ↦ (hc (composition_zero_unique c)).elim),
        Fintype.sum_eq_single c₀ (fun c hc ↦ (hc (composition_zero_unique c)).elim)]
      change Nat.choose m 0 * (∏ i : Fin 0, g c₀.blocks[i.1]) =
        Nat.choose (m + 1) 0 * (∏ i : Fin 0, g c₀.blocks[i.1]); simp
    | succ s' =>
      set n := s' + 1; have hn_pos : 1 ≤ n := Nat.succ_pos s'
      rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, hg0, one_mul]
      have hpos_sum :
          (∑ a ∈ Finset.range n, g (a + 1) * ∑ c' : Composition (n - (a + 1)),
            Nat.choose m c'.length * ∏ i : Fin c'.length, g c'.blocks[i.1]) =
          ∑ c : Composition n,
            Nat.choose m (c.length - 1) * ∏ i : Fin c.length, g c.blocks[i.1] := by
        have hrange :
            (∑ a ∈ Finset.range n, g (a + 1) * ∑ c' : Composition (n - (a + 1)),
              Nat.choose m c'.length * ∏ i : Fin c'.length, g c'.blocks[i.1]) =
            ∑ a : Fin n, g (a.val + 1) * ∑ c' : Composition (n - (a.val + 1)),
              Nat.choose m c'.length * ∏ i : Fin c'.length, g c'.blocks[i.1] :=
          (Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ g (a + 1) * ∑ c' : Composition (n - (a + 1)),
            Nat.choose m c'.length * ∏ i : Fin c'.length, g c'.blocks[i.1]) n).symm
        rw [hrange]; simp_rw [Finset.mul_sum]
        have h1 :
            (∑ a : Fin n, ∑ c' : Composition (n - (a.val + 1)),
              g (a.val + 1) * (Nat.choose m c'.length * ∏ i : Fin c'.length, g c'.blocks[i.1])) =
            ∑ x : (a : Fin n) × Composition (n - (a.val + 1)),
              Nat.choose m x.2.length * ∏ i : Fin (consComposition x.1 x.2).length,
                g (consComposition x.1 x.2).blocks[i.1] := by
          rw [Fintype.sum_sigma]; congr 1; ext a; congr 1; ext c'
          have hprod :
              (∏ i : Fin (consComposition a c').length, g (consComposition a c').blocks[i.1]) =
                g (a.val + 1) * ∏ i : Fin c'.length, g c'.blocks[i.1] :=
            Fin.prod_univ_succ fun i : Fin (c'.length + 1) ↦ g ((a.val + 1) :: c'.blocks)[i.1]
          rw [hprod]; ring
        rw [h1]
        refine Fintype.sum_equiv (consCompositionEquiv hn_pos) _ _ fun x ↦ ?_
        congr 1
      rw [add_comm, hpos_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hlen_pos : 1 ≤ c.length := c.length_pos_of_pos hn_pos
      have hlen_eq : (c.length - 1).succ = c.length := Nat.sub_add_cancel hlen_pos
      rw [← add_mul]; congr 1
      have hch := Nat.choose_succ_succ m (c.length - 1)
      rw [hlen_eq] at hch; rw [hch, add_comm]

/-- General near-diagonal identity (line 785): for `1 ≤ s`, `2 ≤ t`, `1 ≤ m`, `1 ≤ j`, and
`s ≤ m * j`, `chb m t (mj + s(t - 1)) (mj - s)` is a sum over compositions of `s`. -/
theorem chb_near_diag_general {s t m j : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t) (hm : 1 ≤ m)
    (hj : 1 ≤ j) (hsmj : s ≤ m * j) :
    chb m t (m * j + s * (t - 1)) (m * j - s) =
      ∑ c : Composition s,
        Nat.choose m c.length *
          ∏ i : Fin c.length, Nat.choose (j + c.blocks[i] * (t - 1)) (c.blocks[i] * t) := by
  have hmj_pos : 1 ≤ m * j := Nat.mul_pos hm hj
  set k := m * j - s
  have hk_lt_mj : k < m * j := Nat.sub_lt hmj_pos hs
  have hk_cast : ((k : ℕ) : ℤ) = (m : ℤ) * j - s := by rw [Int.ofNat_sub hsmj]; push_cast; rfl
  have harg1 :
      (m : ℤ) * j + (s : ℤ) * ((t : ℤ) - 1) =
        (m : ℤ) * ((j * t : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - ((t : ℤ) - 1) * k := by
    push_cast; rw [hk_cast]; ring
  let R := (Finset.univ : Finset (Fin m → Fin (s + 1))).filter (fun r ↦ ∑ i, (r i).val = s)
  let F := (Finset.univ : Finset (Fin m → Fin (k + 1))).filter (fun f ↦ ∑ i, (f i).val = k)
  have hZ :
      (chb m t ((m : ℤ) * j + (s : ℤ) * ((t : ℤ) - 1)) ((m : ℤ) * j - s) : ℤ) =
        ((∑ r ∈ R, ∏ i : Fin m, Nat.choose (j + (r i).val * (t - 1)) ((r i).val * t) : ℕ) : ℤ) := by
    rw [← hk_cast, harg1,
      chb_eq_coeff_prod_genFibPoly hm ht (fun _ ↦ j * t) 0 (j * t) (Nat.zero_le m)
        (fun _ ↦ by simp) k,
      coeff_fin_prod]
    let R_le := R.filter (fun r ↦ ∀ i : Fin m, (r i).val ≤ j)
    let F_le := F.filter (fun f ↦ ∀ i : Fin m, (f i).val ≤ j)
    have hF_eq :
        (∑ f ∈ F, ∏ i : Fin m, (genFibPoly t ((j * t : ℕ) : ℤ)).coeff (f i).val) =
          ∑ f ∈ F_le, ∏ i : Fin m, (genFibPoly t ((j * t : ℕ) : ℤ)).coeff (f i).val := by
      refine (Finset.sum_subset (Finset.filter_subset _ F) fun f hf hf_not ↦ ?_).symm
      rw [Finset.mem_filter, not_and_or, not_forall] at hf_not
      rcases hf_not with h | ⟨i, hi⟩
      · exact (h hf).elim
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        by_contra hne; have hmul := le_of_coeff_genFibPoly_ne_zero ht hne
        exact hi (Nat.le_of_mul_le_mul_right hmul (by omega))
    have hR_eq :
        (∑ r ∈ R, ∏ i : Fin m, Nat.choose (j + (r i).val * (t - 1)) ((r i).val * t)) =
          ∑ r ∈ R_le, ∏ i : Fin m, Nat.choose (j + (r i).val * (t - 1)) ((r i).val * t) := by
      refine (Finset.sum_subset (Finset.filter_subset _ R) fun r hr hr_not ↦ ?_).symm
      rw [Finset.mem_filter, not_and_or, not_forall] at hr_not
      rcases hr_not with h | ⟨i, hi⟩
      · exact (h hr).elim
      · refine Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt ?_)
        have ht1 : (r i).val * t = (r i).val + (r i).val * (t - 1) := by
          have : t = 1 + (t - 1) := by omega
          calc (r i).val * t = (r i).val * (1 + (t - 1)) := by rw [← this]
            _ = (r i).val + (r i).val * (t - 1) := by ring
        omega
    have hsum_sub : ∀ u : Fin m → ℕ, (∀ i, u i ≤ j) →
        (∑ i : Fin m, (j - u i)) + ∑ i : Fin m, u i = m * j := fun u hu ↦ by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hu i),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    change (∑ f ∈ F, ∏ i : Fin m, (genFibPoly t ((j * t : ℕ) : ℤ)).coeff (f i).val) =
      ((∑ r ∈ R, ∏ i : Fin m, Nat.choose (j + (r i).val * (t - 1)) ((r i).val * t) : ℕ) : ℤ)
    rw [hF_eq, hR_eq]; push_cast
    refine Finset.sum_bij
      (fun f hf ↦ fun i : Fin m ↦ ⟨j - (f i).val, by
        have hfle := (Finset.mem_filter.mp hf).2
        have hfsum : (∑ l : Fin m, (f l).val) = k :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hsub := hsum_sub (fun l ↦ (f l).val) hfle
        have h1 := Finset.single_le_sum_of_canonicallyOrdered
          (f := fun l : Fin m ↦ j - (f l).val) (Finset.mem_univ i)
        dsimp only [k] at hfsum; omega⟩)
      ?_ ?_ ?_ ?_
    · intro f hf; rcases Finset.mem_filter.mp hf with ⟨hfF, hfle⟩
      have hfsum : (∑ i : Fin m, (f i).val) = k := (Finset.mem_filter.mp hfF).2
      have hsub := hsum_sub (fun i ↦ (f i).val) hfle
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [k] at hfsum ⊢; omega⟩,
          fun _ ↦ Nat.sub_le j _⟩
    · intro f₁ hf₁ f₂ hf₂ hEq
      have hle₁ := (Finset.mem_filter.mp hf₁).2; have hle₂ := (Finset.mem_filter.mp hf₂).2
      ext i; have hi : j - (f₁ i).val = j - (f₂ i).val := congrArg (fun r ↦ (r i).val) hEq
      have h1 := hle₁ i; have h2 := hle₂ i; omega
    · intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrR, hrle⟩
      have hrsum : (∑ i : Fin m, (r i).val) = s := (Finset.mem_filter.mp hrR).2
      let f : Fin m → Fin (k + 1) := fun i ↦ ⟨j - (r i).val, by
        have hri_le : (r i).val ≤ j := hrle i
        have hother : ∑ l ∈ Finset.univ.erase i, (r l).val ≤ (m - 1) * j :=
          le_trans (Finset.sum_le_sum fun l _ ↦ hrle l) (by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin])
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun l ↦ (r l).val)
          (Finset.mem_univ i)
        rw [hrsum] at hsplit
        have hmj : m * j = (m - 1) * j + j := by
          conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.add_mul, one_mul]
        dsimp only [k]; omega⟩
      have hsub := hsum_sub (fun i ↦ (r i).val) hrle
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (∑ i : Fin m, (j - (r i).val)) = k; dsimp only [k]; omega⟩,
        fun _ ↦ Nat.sub_le j _⟩, ?_⟩
      ext i; exact Nat.sub_sub_self (hrle i)
    · intro f hf; have hfle := (Finset.mem_filter.mp hf).2
      refine Finset.prod_congr rfl fun i _ ↦ ?_; have hfi : (f i).val ≤ j := hfle i
      rw [show (j : ℤ) * t = ((j * t : ℕ) : ℤ) by push_cast; rfl,
        coeff_genFibPoly_eq_choose ht (j * t) (f i).val]
      have hnot : ¬ (j * t < (t - 1) * (f i).val) := by
        have h1 := Nat.mul_le_mul_left (t - 1) hfi
        have h2 := Nat.mul_le_mul_right j (Nat.sub_le t 1)
        rw [mul_comm j t]; exact not_lt.mpr (le_trans h1 h2)
      rw [ite_eq_right hnot]; set ri := j - (f i).val
      have ht1 : t = 1 + (t - 1) := by omega
      have hjt : j * t = j + j * (t - 1) := by
        calc j * t = j * (1 + (t - 1)) := by rw [← ht1]
          _ = j + j * (t - 1) := by ring
      have hmul : (t - 1) * (f i).val + ri * (t - 1) = j * (t - 1) := by
        calc (t - 1) * (f i).val + ri * (t - 1) = ((f i).val + ri) * (t - 1) := by ring
          _ = j * (t - 1) := by rw [Nat.add_sub_cancel' hfi]
      have hrt : ri * t = ri + ri * (t - 1) := by
        calc ri * t = ri * (1 + (t - 1)) := by rw [← ht1]
          _ = ri + ri * (t - 1) := by ring
      rw [show j * t - (t - 1) * (f i).val = j + ri * (t - 1) by omega,
        ← Nat.choose_symm (by omega : (f i).val ≤ j + ri * (t - 1)),
        show (j + ri * (t - 1)) - (f i).val = ri * t by omega]
  have hN : chb m t ((m : ℤ) * j + (s : ℤ) * ((t : ℤ) - 1)) ((m : ℤ) * j - s) =
      ∑ r ∈ R, ∏ i : Fin m, Nat.choose (j + (r i).val * (t - 1)) ((r i).val * t) :=
    Int.ofNat.inj hZ
  rw [hN]
  exact sum_tuple_eq_sum_composition (fun u ↦ Nat.choose (j + u * (t - 1)) (u * t))
    (by simp) m s

private lemma univ_composition_one :
    (Finset.univ : Finset (Composition 1)) = {Composition.single 1 zero_lt_one} := by
  ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext1
  have hlen1 : c.length ≤ 1 := c.length_le
  have hlen0 : 0 < c.length := c.length_pos_of_pos zero_lt_one
  rcases List.length_eq_one_iff.mp (by omega : c.length = 1) with ⟨a, ha⟩
  have hsum := c.blocks_sum; rw [ha, List.sum_singleton] at hsum; subst hsum; exact ha

private lemma univ_composition_two :
    (Finset.univ : Finset (Composition 2)) =
      {Composition.single 2 (by omega), Composition.ones 2} := by
  ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hlen_le : c.length ≤ 2 := c.length_le
  have hlen_pos : 0 < c.length := c.length_pos_of_pos (by omega)
  rcases (by omega : c.length = 1 ∨ c.length = 2) with h1 | h2
  · left; ext1; rcases List.length_eq_one_iff.mp h1 with ⟨a, ha⟩
    have hsum := c.blocks_sum; rw [ha, List.sum_singleton] at hsum; subst hsum; exact ha
  · right; ext1; rcases List.length_eq_two.mp h2 with ⟨a, b, hab⟩
    have ha_pos : 1 ≤ a := c.one_le_blocks (hab ▸ List.mem_cons_self)
    have hb_pos : 1 ≤ b := c.one_le_blocks (hab ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hsum := c.blocks_sum; rw [hab, List.sum_cons, List.sum_singleton] at hsum
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst ha1 hb1; rw [hab]; rfl

/-- First near-diagonal identity (line 740): for `1 ≤ j`, `1 ≤ m`, `2 ≤ t`,
`chb m t (m * j + t - 1) (m * j - 1) = m * Nat.choose (j + t - 1) t`. -/
theorem chb_near_diag_one {j m t : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m) (ht : 2 ≤ t) :
    chb m t (m * j + t - 1) (m * j - 1) = m * Nat.choose (j + t - 1) t := by
  have hmj : 1 ≤ m * j := Nat.mul_pos hm hj
  have harg1 : (m : ℤ) * j + t - 1 = (m : ℤ) * j + ((1 : ℕ) : ℤ) * ((t : ℤ) - 1) := by
    push_cast; ring
  have harg2 : (m : ℤ) * j - 1 = (m : ℤ) * j - ((1 : ℕ) : ℤ) := by push_cast; rfl
  rw [harg1, harg2, chb_near_diag_general le_rfl ht hm hj hmj, univ_composition_one,
    Finset.sum_singleton]
  change Nat.choose m 1 *
    (∏ i : Fin 1, Nat.choose (j + (Composition.single 1 zero_lt_one).blocks[i] * (t - 1))
      ((Composition.single 1 zero_lt_one).blocks[i] * t)) =
    m * Nat.choose (j + t - 1) t
  rw [Fin.prod_univ_one]
  change Nat.choose m 1 * Nat.choose (j + 1 * (t - 1)) (1 * t) = m * Nat.choose (j + t - 1) t
  rw [Nat.choose_one_right, one_mul, one_mul, show j + (t - 1) = j + t - 1 by omega]

/-- Second near-diagonal identity (line 758): for `2 ≤ t`, `1 ≤ m`, `1 ≤ j`, and `2 ≤ m * j`,
the three-case closed form for `chb m t (m * j + 2 * (t - 1)) (m * j - 2)`. -/
theorem chb_near_diag_two {t m j : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hmj : 2 ≤ m * j) :
    chb m t (m * j + 2 * (t - 1)) (m * j - 2) =
      if j = 1 then Nat.choose m 2
      else if m = 1 then Nat.choose (j + 2 * (t - 1)) (2 * t)
      else m * Nat.choose (j + 2 * (t - 1)) (2 * t) +
        Nat.choose m 2 * Nat.choose (j + t - 1) t ^ 2 := by
  have harg1 :
      (m : ℤ) * j + 2 * ((t : ℤ) - 1) = (m : ℤ) * j + ((2 : ℕ) : ℤ) * ((t : ℤ) - 1) := by
    push_cast; ring
  have harg2 : (m : ℤ) * j - 2 = (m : ℤ) * j - ((2 : ℕ) : ℤ) := by push_cast; rfl
  rw [harg1, harg2, chb_near_diag_general (by omega : 1 ≤ 2) ht hm hj hmj, univ_composition_two]
  have hne : Composition.single 2 (by omega : 0 < 2) ≠ Composition.ones 2 := fun h ↦ by
    have hlen := congrArg Composition.length h; change 1 = 2 at hlen; omega
  rw [Finset.sum_pair hne]
  have hterm1 :
      Nat.choose m (Composition.single 2 (by omega : 0 < 2)).length *
        (∏ i : Fin (Composition.single 2 (by omega : 0 < 2)).length,
          Nat.choose (j + (Composition.single 2 (by omega : 0 < 2)).blocks[i] * (t - 1))
            ((Composition.single 2 (by omega : 0 < 2)).blocks[i] * t)) =
        m * Nat.choose (j + 2 * (t - 1)) (2 * t) := by
    change Nat.choose m 1 *
      (∏ i : Fin 1, Nat.choose (j + (Composition.single 2 (by omega : 0 < 2)).blocks[i] * (t - 1))
        ((Composition.single 2 (by omega : 0 < 2)).blocks[i] * t)) =
      m * Nat.choose (j + 2 * (t - 1)) (2 * t)
    rw [Fin.prod_univ_one]
    change Nat.choose m 1 * Nat.choose (j + 2 * (t - 1)) (2 * t) =
      m * Nat.choose (j + 2 * (t - 1)) (2 * t)
    rw [Nat.choose_one_right]
  have hterm2 :
      Nat.choose m (Composition.ones 2).length *
        (∏ i : Fin (Composition.ones 2).length,
          Nat.choose (j + (Composition.ones 2).blocks[i] * (t - 1))
            ((Composition.ones 2).blocks[i] * t)) =
        Nat.choose m 2 * Nat.choose (j + t - 1) t ^ 2 := by
    change Nat.choose m 2 *
      (∏ i : Fin 2, Nat.choose (j + (Composition.ones 2).blocks[i] * (t - 1))
        ((Composition.ones 2).blocks[i] * t)) =
      Nat.choose m 2 * Nat.choose (j + t - 1) t ^ 2
    rw [Fin.prod_univ_two]
    change Nat.choose m 2 *
      (Nat.choose (j + 1 * (t - 1)) (1 * t) * Nat.choose (j + 1 * (t - 1)) (1 * t)) =
      Nat.choose m 2 * Nat.choose (j + t - 1) t ^ 2
    rw [one_mul, one_mul, show j + (t - 1) = j + t - 1 by omega, sq]
  rw [hterm1, hterm2]
  split_ifs with hj1 hm1
  · subst hj1
    rw [Nat.choose_eq_zero_of_lt (by omega : 1 + 2 * (t - 1) < 2 * t),
      show 1 + t - 1 = t by omega, Nat.choose_self]; ring
  · subst hm1; simp
  · rfl

end Papers.arxiv_2209_01377
