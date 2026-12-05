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

public import Papers.arxiv_2209_01377.Basic
public import Papers.arxiv_2209_01377.ElementaryIdentities
public import Papers.arxiv_2209_01377.Polynomials

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Pascal's Recurrence for Two-Parameter Comb Triangles

Formalization of Theorem `\label{e:PRchb}` (lines 814–840) of Michael A. Allen, *On a
Two-Parameter Family of Generalizations of Pascal's Triangle* (`arXiv:2209.01377`), establishing
Pascal's recurrence
$$\langle n \mid k \rangle_{m,t} = \langle n - 1 \mid k \rangle_{m,t} +
\langle n - 1 \mid k - 1 \rangle_{m,t}$$
for integers $k \ge 0$, $m \ge 1$, $t \ge 2$, and $n > (m - 1)(t - 1)k$.

## Main declarations

- `Papers.arxiv_2209_01377.chb_pascal_recurrence`: Pascal's recurrence on the
  region $n > (m - 1)(t - 1)k$.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 6 (`\label{s:idn}`, lines 814–840): Theorem / Eq. `\label{e:PRchb}`.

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

private lemma coeff_genFibPoly_mul_shift {t : ℕ} (ht : 2 ≤ t) :
    ∀ (s d M N : ℕ), (t - 1) * s ≤ M → (t - 1) * s ≤ N →
      (genFibPoly t (M + d) * genFibPoly t N).coeff s =
        (genFibPoly t M * genFibPoly t (N + d)).coeff s
  | 0, d, M, N, _, _ => by
    have hcoeff0 : ∀ K : ℕ, (genFibPoly t K).coeff 0 = 1 := fun K ↦ by
      rw [coeff_genFibPoly_eq_choose ht K 0]; simp
    simp only [Polynomial.mul_coeff_zero]
    rw [show (M : ℤ) + d = ((M + d : ℕ) : ℤ) by push_cast; rfl,
      show (N : ℤ) + d = ((N + d : ℕ) : ℤ) by push_cast; rfl,
      hcoeff0 (M + d), hcoeff0 N, hcoeff0 M, hcoeff0 (N + d)]
  | s + 1, d, M, N, hM, hN => by
    induction d with
    | zero => simp
    | succ d ihd =>
      have ht1 : 1 ≤ t := by omega
      have hst1 : t - 1 ≤ (t - 1) * (s + 1) := Nat.le_mul_of_pos_right (t - 1) (Nat.succ_pos s)
      have hMt : t ≤ M + d + 1 := by omega
      have hNt : t ≤ N + d + 1 := by omega
      have hrec : ∀ K : ℕ, t ≤ K →
          genFibPoly t (K : ℤ) =
            genFibPoly t ((K - 1 : ℕ) : ℤ) + Polynomial.X * genFibPoly t ((K - t : ℕ) : ℤ) :=
        fun K hK ↦ by
          have h := genFibPoly_rec ht1 (K : ℤ)
          have hne : (K : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
          rw [ite_eq_right hne, add_zero, show (K : ℤ) - 1 = ((K - 1 : ℕ) : ℤ) by omega,
            show (K : ℤ) - t = ((K - t : ℕ) : ℤ) by omega] at h; exact h
      have hcastM : (M : ℤ) + ((d + 1 : ℕ) : ℤ) = ((M + d + 1 : ℕ) : ℤ) := by push_cast; ring
      have hcastN : (N : ℤ) + ((d + 1 : ℕ) : ℤ) = ((N + d + 1 : ℕ) : ℤ) := by push_cast; ring
      have hcastMd : (M : ℤ) + (d : ℤ) = ((M + d : ℕ) : ℤ) := by push_cast; rfl
      have hcastNd : (N : ℤ) + (d : ℤ) = ((N + d : ℕ) : ℤ) := by push_cast; rfl
      rw [hcastM, hcastN, hrec (M + d + 1) hMt, hrec (N + d + 1) hNt,
        show M + d + 1 - 1 = M + d by omega, show N + d + 1 - 1 = N + d by omega, add_mul, mul_add]
      have hX1 :
          (Polynomial.X * genFibPoly t ((M + d + 1 - t : ℕ) : ℤ)) * genFibPoly t N =
            Polynomial.X * (genFibPoly t ((M + d + 1 - t : ℕ) : ℤ) * genFibPoly t N) := by ring
      have hX2 :
          genFibPoly t M * (Polynomial.X * genFibPoly t ((N + d + 1 - t : ℕ) : ℤ)) =
            Polynomial.X * (genFibPoly t M * genFibPoly t ((N + d + 1 - t : ℕ) : ℤ)) := by ring
      rw [hX1, hX2, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_mul, ← hcastMd, ← hcastNd, ihd]
      congr 1; set M' := M - (t - 1); set N' := N - (t - 1)
      have hmul_s : (t - 1) * (s + 1) = (t - 1) * s + (t - 1) := by ring
      have hM' : (t - 1) * s ≤ M' := by omega
      have hN' : (t - 1) * s ≤ N' := by omega
      rw [show M + d + 1 - t = M' + d by omega, show N + d + 1 - t = N' + d by omega]
      conv_lhs => rw [show N = N' + (t - 1) by omega]
      conv_rhs => rw [show M = M' + (t - 1) by omega]
      have h1 := coeff_genFibPoly_mul_shift ht s d M' (N' + (t - 1)) hM' (by omega)
      have h2 := coeff_genFibPoly_mul_shift ht s (t - 1) M' (N' + d) hM' (by omega)
      have hcomm :
          ((N' + (t - 1) : ℕ) : ℤ) + (d : ℤ) = ((N' + d : ℕ) : ℤ) + ((t - 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hcomm] at h1; exact h1.trans h2.symm

private lemma coeff_prod_genFibPoly_swap {t m s : ℕ} (ht : 2 ≤ t) (A A' : Fin m → ℕ)
    {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁) (d : ℕ)
    (h0 : (t - 1) * s ≤ A i₀) (h1 : (t - 1) * s + d ≤ A i₁)
    (hA'0 : A' i₀ = A i₀ + d) (hA'1 : A' i₁ = A i₁ - d)
    (hA'rest : ∀ i, i ≠ i₀ → i ≠ i₁ → A' i = A i) :
    (∏ i : Fin m, genFibPoly t (A i)).coeff s =
      (∏ i : Fin m, genFibPoly t (A' i)).coeff s := by
  let R : Finset (Fin m) := (Finset.univ.erase i₀).erase i₁
  have hi₀ : i₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i₀
  have hi₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
  have hR_eq : ∀ i ∈ R, genFibPoly t (A' i) = genFibPoly t (A i) := fun i hi ↦ by
    have hne1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hne0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [hA'rest i hne0 hne1]
  have hprod1 :
      (∏ i : Fin m, genFibPoly t (A i)) =
        (genFibPoly t (A i₀) * genFibPoly t (A i₁)) * ∏ i ∈ R, genFibPoly t (A i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ genFibPoly t (A i)) hi₀,
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ genFibPoly t (A i)) hi₁, mul_assoc]
  have hprod2 :
      (∏ i : Fin m, genFibPoly t (A' i)) =
        (genFibPoly t ((A i₀ + d : ℕ) : ℤ) * genFibPoly t ((A i₁ - d : ℕ) : ℤ)) *
          ∏ i ∈ R, genFibPoly t (A i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ genFibPoly t (A' i)) hi₀,
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) (fun i ↦ genFibPoly t (A' i)) hi₁, mul_assoc,
      hA'0, hA'1, Finset.prod_congr rfl hR_eq]
  rw [hprod1, hprod2, Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx_eq : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
  have hx1 : x.1 ≤ s := by omega
  have hu0 : (t - 1) * x.1 ≤ A i₀ := le_trans (Nat.mul_le_mul_left (t - 1) hx1) h0
  have hu1 : (t - 1) * x.1 ≤ A i₁ - d := le_trans (Nat.mul_le_mul_left (t - 1) hx1) (by omega)
  have hAi1 : ((A i₁ : ℕ) : ℤ) = (((A i₁ - d : ℕ) : ℤ) + (d : ℤ)) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  have hAd0 : ((A i₀ + d : ℕ) : ℤ) = (A i₀ : ℤ) + (d : ℤ) := by push_cast; rfl
  rw [hAi1, hAd0, coeff_genFibPoly_mul_shift ht x.1 d (A i₀) (A i₁ - d) hu0 hu1]

private lemma coeff_prod_genFibPoly_eq_of_sum_eq {t m s : ℕ} (ht : 2 ≤ t)
    (A B : Fin m → ℕ)
    (hA : ∀ i, (t - 1) * s ≤ A i) (hB : ∀ i, (t - 1) * s ≤ B i)
    (hsum : (∑ i : Fin m, A i) = ∑ i : Fin m, B i) :
    (∏ i : Fin m, genFibPoly t (A i)).coeff s =
      (∏ i : Fin m, genFibPoly t (B i)).coeff s := by
  suffices ∀ D : ℕ, ∀ A B : Fin m → ℕ,
      (∑ i : Fin m, Int.natAbs ((A i : ℤ) - B i)) = D →
      (∀ i, (t - 1) * s ≤ A i) → (∀ i, (t - 1) * s ≤ B i) →
      (∑ i : Fin m, A i) = (∑ i : Fin m, B i) →
      (∏ i : Fin m, genFibPoly t (A i)).coeff s =
        (∏ i : Fin m, genFibPoly t (B i)).coeff s from
    this _ A B rfl hA hB hsum
  intro D; induction D using Nat.strongRecOn with
  | ind D ih =>
    intro A B hD hA hB hsum
    by_cases hAB : A = B
    · subst hAB; rfl
    · have hex0 : ∃ i₀ : Fin m, A i₀ < B i₀ := by
        by_contra hnot; push Not at hnot
        have hEq := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hnot j)).mp hsum.symm
        exact hAB (funext fun i ↦ (hEq i (Finset.mem_univ i)).symm)
      have hex1 : ∃ i₁ : Fin m, B i₁ < A i₁ := by
        by_contra hnot; push Not at hnot
        exact hAB (funext fun i ↦
          (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hnot j)).mp hsum i (Finset.mem_univ i))
      rcases hex0 with ⟨i₀, hi₀⟩; rcases hex1 with ⟨i₁, hi₁⟩
      have hne : i₀ ≠ i₁ := fun h ↦ by subst h; omega
      set d := min (B i₀ - A i₀) (A i₁ - B i₁)
      have hd1 : 1 ≤ d := by omega
      have hd2 : d ≤ B i₀ - A i₀ := min_le_left _ _
      have hd3 : d ≤ A i₁ - B i₁ := min_le_right _ _
      let A' : Fin m → ℕ :=
        fun i ↦ if i = i₀ then A i₀ + d else if i = i₁ then A i₁ - d else A i
      have hswap := coeff_prod_genFibPoly_swap ht A A' hne d (hA i₀) (by have := hB i₁; omega)
        (by simp [A']) (by simp [A', hne.symm]) (fun i h0 h1 ↦ by simp [A', h0, h1])
      have hA' : ∀ i, (t - 1) * s ≤ A' i := fun i ↦ by
        dsimp only [A']; split_ifs
        · exact le_trans (hA i₀) (Nat.le_add_right _ _)
        · exact le_trans (hB i₁) (by omega)
        · exact hA i
      have hsum' : (∑ i : Fin m, A' i) = ∑ i : Fin m, B i := by
        rw [← hsum]
        have hi₀_mem : i₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i₀
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
        have hReq :
            (∑ i ∈ (Finset.univ.erase i₀).erase i₁, A' i) =
              ∑ i ∈ (Finset.univ.erase i₀).erase i₁, A i :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hne1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
            have hne0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [A', hne0, hne1]
        rw [← Finset.add_sum_erase Finset.univ A hi₀_mem,
          ← Finset.add_sum_erase (Finset.univ.erase i₀) A hi₁_mem,
          ← Finset.add_sum_erase Finset.univ A' hi₀_mem,
          ← Finset.add_sum_erase (Finset.univ.erase i₀) A' hi₁_mem,
          show A' i₀ = A i₀ + d by simp [A'], show A' i₁ = A i₁ - d by simp [A', hne.symm], hReq]
        omega
      set D' := ∑ i : Fin m, Int.natAbs ((A' i : ℤ) - B i)
      have hnatAbs_le : ∀ x y : ℕ, x ≤ y → Int.natAbs ((x : ℤ) - (y : ℤ)) = y - x :=
        fun x y h ↦ by rw [← Int.natAbs_neg, neg_sub, ← Int.ofNat_sub h, Int.natAbs_natCast]
      have hnatAbs_ge : ∀ x y : ℕ, y ≤ x → Int.natAbs ((x : ℤ) - (y : ℤ)) = x - y :=
        fun x y h ↦ by rw [← Int.ofNat_sub h, Int.natAbs_natCast]
      have hD_lt : D' < D := by
        rw [← hD]
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · dsimp only [A']; split_ifs with h1 h2
          · subst i
            rw [hnatAbs_le (A i₀ + d) (B i₀) (by omega), hnatAbs_le (A i₀) (B i₀) (by omega)]
            omega
          · subst i
            rw [hnatAbs_ge (A i₁ - d) (B i₁) (by omega), hnatAbs_ge (A i₁) (B i₁) (by omega)]
            omega
          · exact le_rfl
        · simp only [A', ↓reduceIte]
          rw [hnatAbs_le (A i₀ + d) (B i₀) (by omega), hnatAbs_le (A i₀) (B i₀) (by omega)]
          omega
      exact hswap.trans (ih D' hD_lt A' B rfl hA' hB hsum')

/-- Theorem `\label{e:PRchb}` (line 814): Pascal's recurrence for `chb m t` on the region
`n > (m - 1)(t - 1)k`. -/
theorem chb_pascal_recurrence {k m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) {n : ℤ}
    (hn : ((m : ℤ) - 1) * ((t : ℤ) - 1) * k < n) :
    chb m t n k = chb m t (n - 1) k + chb m t (n - 1) ((k : ℤ) - 1) := by
  cases k with
  | zero =>
    have hn_pos : (0 : ℤ) < n := by simpa using hn
    obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    obtain ⟨n1, hn1_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ (n' : ℤ) - 1)
    have h0 : chb m t (n' : ℤ) ((0 : ℕ) : ℤ) = 1 := chb_zero_right hm ht n'
    have h1 : chb m t ((n' : ℤ) - 1) ((0 : ℕ) : ℤ) = 1 := by
      rw [hn1_eq]; exact chb_zero_right hm ht n1
    have h2 : chb m t ((n' : ℤ) - 1) (((0 : ℕ) : ℤ) - 1) = 0 :=
      chb_of_neg_right m t _ (by omega)
    rw [h0, h1, h2]
  | succ s =>
    obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hm' : 1 ≤ m₀ + 1 := Nat.succ_pos m₀
    push_cast at hn
    have hn' : (m₀ : ℤ) * ((t : ℤ) - 1) * ((s : ℤ) + 1) < n := by linarith
    have ht_nonneg : (0 : ℤ) ≤ (t : ℤ) - 1 := by omega
    have hs_nonneg : (0 : ℤ) ≤ (s : ℤ) + 1 := by positivity
    have hn_pos : (0 : ℤ) < n := by
      have : (0 : ℤ) ≤ (m₀ : ℤ) * ((t : ℤ) - 1) * ((s : ℤ) + 1) :=
        mul_nonneg (mul_nonneg (Int.natCast_nonneg m₀) ht_nonneg) hs_nonneg
      linarith
    set M := (n + ((t : ℤ) - 1) * ((s : ℤ) + 1)).toNat
    have hM_Z : ((M : ℕ) : ℤ) = n + ((t : ℤ) - 1) * ((s : ℤ) + 1) :=
      Int.toNat_of_nonneg (add_nonneg (le_of_lt hn_pos) (mul_nonneg ht_nonneg hs_nonneg))
    have hM_gt : (m₀ + 1) * (t - 1) * (s + 1) < M := Int.ofNat_lt.mp (by
      rw [hM_Z]
      have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Int.ofNat_sub (by omega)
      push_cast; rw [ht1]; linarith)
    set j := (M - 1) / (m₀ + 1); set r := (M - 1) % (m₀ + 1)
    have hr_lt : r < m₀ + 1 := Nat.mod_lt (M - 1) hm'
    have hr_le : r ≤ m₀ := Nat.lt_succ_iff.mp hr_lt
    have hjr : (m₀ + 1) * j + r = M - 1 := Nat.div_add_mod (M - 1) (m₀ + 1)
    have hj_ge : (t - 1) * (s + 1) ≤ j := by
      rw [Nat.le_div_iff_mul_le hm', mul_comm ((t - 1) * (s + 1)) (m₀ + 1), ← mul_assoc]
      exact Nat.le_pred_of_lt hM_gt
    have hM_eq : M = (m₀ + 1) * j + r + 1 := by omega
    have hM_Z' : ((M : ℕ) : ℤ) = ((m₀ + 1 : ℕ) : ℤ) * j + r + 1 := by
      rw [hM_eq]; push_cast; rfl
    have hn1_eq : n - 1 = ((m₀ + 1 : ℕ) : ℤ) * j + r - ((t : ℤ) - 1) * ((s + 1 : ℕ) : ℤ) := by
      push_cast; linarith
    have hTerm2 :
        (chb (m₀ + 1) t (n - 1) ((s + 1 : ℕ) : ℤ) : ℤ) =
          ((genFibPoly t j) ^ ((m₀ - r) + 1) * (genFibPoly t (j + 1)) ^ r).coeff (s + 1) := by
      rw [hn1_eq]
      have h := chb_eq_coeff_pow_mul hm' ht hr_lt j (s + 1)
      rw [show (m₀ + 1) - r = (m₀ - r) + 1 by omega] at h; exact h
    have hTerm1 :
        (chb (m₀ + 1) t n ((s + 1 : ℕ) : ℤ) : ℤ) =
          ((genFibPoly t j) ^ (m₀ - r) * (genFibPoly t (j + 1)) ^ (r + 1)).coeff (s + 1) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr_lt) with hr1_lt | hr1_eq
      · have hn_eq : n =
            ((m₀ + 1 : ℕ) : ℤ) * j + ((r + 1 : ℕ) : ℤ) - ((t : ℤ) - 1) * ((s + 1 : ℕ) : ℤ) := by
          push_cast; linarith
        rw [hn_eq]
        have h := chb_eq_coeff_pow_mul hm' ht hr1_lt j (s + 1)
        rw [show (m₀ + 1) - (r + 1) = m₀ - r by omega] at h; exact h
      · have hn_eq : n =
            ((m₀ + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) -
              ((t : ℤ) - 1) * ((s + 1 : ℕ) : ℤ) := by
          have hr1_Z : (r : ℤ) + 1 = ((m₀ + 1 : ℕ) : ℤ) := by exact_mod_cast hr1_eq
          push_cast; linarith
        rw [hn_eq]
        have h := chb_eq_coeff_pow_mul hm' ht hm' (j + 1) (s + 1)
        have hmr : m₀ - r = 0 := by omega
        have hr1' : r + 1 = m₀ + 1 := hr1_eq
        have hj1 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; rfl
        rw [hmr, hr1', hj1]; simpa using h
    have hj1_rec :
        genFibPoly t ((j + 1 : ℕ) : ℤ) - genFibPoly t (j : ℤ) =
          Polynomial.X * genFibPoly t ((j + 1 - t : ℕ) : ℤ) := by
      have h := genFibPoly_rec (by omega : 1 ≤ t) ((j + 1 : ℕ) : ℤ)
      have hne : ((j + 1 : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hjt : t ≤ j + 1 := by
        have : t - 1 ≤ (t - 1) * (s + 1) := Nat.le_mul_of_pos_right (t - 1) (Nat.succ_pos s)
        omega
      rw [ite_eq_right hne, add_zero, show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring,
        show ((j + 1 : ℕ) : ℤ) - t = ((j + 1 - t : ℕ) : ℤ) by omega] at h
      rw [h]; ring
    have hdiff :
        (chb (m₀ + 1) t n ((s + 1 : ℕ) : ℤ) : ℤ) -
          (chb (m₀ + 1) t (n - 1) ((s + 1 : ℕ) : ℤ) : ℤ) =
          ((genFibPoly t j) ^ (m₀ - r) * (genFibPoly t (j + 1)) ^ r *
            genFibPoly t ((j + 1 - t : ℕ) : ℤ)).coeff s := by
      rw [hTerm1, hTerm2, ← Polynomial.coeff_sub]
      have hpoly :
          (genFibPoly t j) ^ (m₀ - r) * (genFibPoly t (j + 1)) ^ (r + 1) -
            (genFibPoly t j) ^ ((m₀ - r) + 1) * (genFibPoly t (j + 1)) ^ r =
          Polynomial.X * ((genFibPoly t j) ^ (m₀ - r) * (genFibPoly t (j + 1)) ^ r *
            genFibPoly t ((j + 1 - t : ℕ) : ℤ)) := by
        have h1 :
            (genFibPoly t j) ^ (m₀ - r) * (genFibPoly t (j + 1)) ^ (r + 1) -
              (genFibPoly t j) ^ ((m₀ - r) + 1) * (genFibPoly t (j + 1)) ^ r =
            (genFibPoly t j) ^ (m₀ - r) * (genFibPoly t (j + 1)) ^ r *
              (genFibPoly t (j + 1) - genFibPoly t j) := by ring
        have hj1_cast : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [h1, hj1_cast, hj1_rec]; ring
      rw [hpoly, Polynomial.coeff_X_mul]
    set M₃ := M - t
    have hM_step : (m₀ + 1) * (t - 1) * s + t ≤ M := by
      have h1 : (m₀ + 1) * (t - 1) * (s + 1) = (m₀ + 1) * (t - 1) * s + (m₀ + 1) * (t - 1) := by
        ring
      have h2 : t - 1 ≤ (m₀ + 1) * (t - 1) := Nat.le_mul_of_pos_left (t - 1) hm'
      omega
    have hMt_le : t ≤ M := by omega
    have hM₃_ge : (m₀ + 1) * (t - 1) * s ≤ M₃ := by omega
    set j' := M₃ / (m₀ + 1); set r' := M₃ % (m₀ + 1)
    have hr'_lt : r' < m₀ + 1 := Nat.mod_lt M₃ hm'
    have hjr' : (m₀ + 1) * j' + r' = M₃ := Nat.div_add_mod M₃ (m₀ + 1)
    have hj'_ge : (t - 1) * s ≤ j' := by
      rw [Nat.le_div_iff_mul_le hm', mul_comm ((t - 1) * s) (m₀ + 1), ← mul_assoc]
      exact hM₃_ge
    let A : Fin (m₀ + 1) → ℕ := fun i ↦
      if i.val < m₀ - r then j else if i.val < m₀ then j + 1 else j + 1 - t
    let B : Fin (m₀ + 1) → ℕ := fun i ↦
      if i.val < r' then j' + 1 else j'
    have hTerm3 :
        (chb (m₀ + 1) t (n - 1) (((s + 1 : ℕ) : ℤ) - 1) : ℤ) =
          (∏ i : Fin (m₀ + 1), genFibPoly t (B i)).coeff s := by
      rw [show (((s + 1 : ℕ) : ℤ) - 1) = (s : ℤ) by push_cast; ring]
      have hn1_s : n - 1 = ((m₀ + 1 : ℕ) : ℤ) * j' + r' - ((t : ℤ) - 1) * s := by
        have hM₃_Z : ((M₃ : ℕ) : ℤ) = ((M : ℕ) : ℤ) - t := Int.ofNat_sub hMt_le
        have hjr'_Z : ((M₃ : ℕ) : ℤ) = ((m₀ + 1 : ℕ) : ℤ) * j' + r' := by
          rw [← hjr']; push_cast; rfl
        push_cast; linarith
      rw [hn1_s]
      exact chb_eq_coeff_prod_genFibPoly hm' ht B r' j' (Nat.le_of_lt hr'_lt) (fun _ ↦ rfl) s
    have hlastA : A (Fin.last m₀) = j + 1 - t := by
      dsimp only [A]
      rw [Fin.val_last, ite_eq_right (by omega : ¬ (m₀ < m₀ - r)), ite_eq_right (lt_irrefl m₀)]
    have hprodA :
        (∏ i : Fin (m₀ + 1), genFibPoly t (A i)) =
          (genFibPoly t j) ^ (m₀ - r) * (genFibPoly t (j + 1)) ^ r *
            genFibPoly t ((j + 1 - t : ℕ) : ℤ) := by
      rw [Fin.prod_univ_castSucc, hlastA]
      have hcast :
          (∏ i : Fin m₀, genFibPoly t (A i.castSucc)) =
            ∏ i : Fin m₀, if i.val < m₀ - r then genFibPoly t j else genFibPoly t (j + 1) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_; simp only [A, Fin.val_castSucc]
        split_ifs with h1 h2
        · rfl
        · push_cast; rfl
        · exact absurd i.isLt h2
      rw [hcast, prod_fin_ite m₀ (m₀ - r) (Nat.sub_le m₀ r), Nat.sub_sub_self hr_le]; ring
    have hA_ge : ∀ i : Fin (m₀ + 1), (t - 1) * s ≤ A i := fun i ↦ by
      dsimp only [A]
      have hmul_s : (t - 1) * (s + 1) = (t - 1) * s + (t - 1) := by ring
      have hj1_t : (t - 1) * s ≤ j + 1 - t := by omega
      split_ifs <;> omega
    have hB_ge : ∀ i : Fin (m₀ + 1), (t - 1) * s ≤ B i := fun i ↦ by
      dsimp only [B]; split_ifs <;> omega
    have hsumA : (∑ i : Fin (m₀ + 1), A i) = M₃ := by
      rw [Fin.sum_univ_castSucc, hlastA]
      have hcast :
          (∑ i : Fin m₀, A i.castSucc) = ∑ i : Fin m₀, if i.val < m₀ - r then j else j + 1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [A, Fin.val_castSucc]
        split_ifs with h1 h2
        · rfl
        · rfl
        · exact absurd i.isLt h2
      rw [hcast, sum_fin_ite m₀ (m₀ - r) (Nat.sub_le m₀ r) j (j + 1), Nat.sub_sub_self hr_le]
      have ht_le_j1 : t ≤ j + 1 := by
        have : t - 1 ≤ (t - 1) * (s + 1) := Nat.le_mul_of_pos_right (t - 1) (Nat.succ_pos s)
        omega
      have hZ_sum : (((m₀ - r) * j + r * (j + 1) + (j + 1 - t) : ℕ) : ℤ) = (M₃ : ℤ) := by
        have h1 : ((j + 1 - t : ℕ) : ℤ) = (j : ℤ) + 1 - t := Int.ofNat_sub ht_le_j1
        have h2 : ((m₀ - r : ℕ) : ℤ) = (m₀ : ℤ) - r := Int.ofNat_sub hr_le
        have h3 : ((M₃ : ℕ) : ℤ) = (M : ℤ) - t := Int.ofNat_sub hMt_le
        push_cast; rw [h1, h2, h3, hM_Z']; push_cast; ring
      exact Nat.cast_inj.mp hZ_sum
    have hsumB : (∑ i : Fin (m₀ + 1), B i) = M₃ := by
      rw [show (∑ i : Fin (m₀ + 1), B i) = r' * (j' + 1) + (m₀ + 1 - r') * j' from
        sum_fin_ite (m₀ + 1) r' (Nat.le_of_lt hr'_lt) (j' + 1) j']
      have hZ_sum : ((r' * (j' + 1) + (m₀ + 1 - r') * j' : ℕ) : ℤ) = (M₃ : ℤ) := by
        have h2 : ((m₀ + 1 - r' : ℕ) : ℤ) = ((m₀ + 1 : ℕ) : ℤ) - r' :=
          Int.ofNat_sub (Nat.le_of_lt hr'_lt)
        have h3 : ((M₃ : ℕ) : ℤ) = ((m₀ + 1 : ℕ) : ℤ) * j' + r' := by
          rw [← hjr']; push_cast; rfl
        push_cast; rw [h2, h3]; ring
      exact Nat.cast_inj.mp hZ_sum
    have hinv := coeff_prod_genFibPoly_eq_of_sum_eq ht A B hA_ge hB_ge (hsumA.trans hsumB.symm)
    rw [hprodA] at hinv
    have hZ_eq := hdiff.trans (hinv.trans hTerm3.symm)
    simp only [Nat.succ_eq_add_one] at hZ_eq ⊢
    omega

end Papers.arxiv_2209_01377
