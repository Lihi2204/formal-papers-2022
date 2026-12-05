module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brody Lynch, Yihan Qin, "Statistics on
   Almost-Fibonacci Pattern-Avoiding Permutations", arXiv:2203.11416 (v1),
   https://arxiv.org/abs/2203.11416. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11416.Enumeration
public import Papers.arxiv_2203_11416.FibStat
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Inversion and Joint `(inv, Fib)` Distributions (`arXiv:2203.11416`)

Inversion-number distributions on `Av_n(A₁)`, `Av_n(A₂)`, `Av_n(B₁)`, and `Av_n(B₂)`, the
integer-indexed binomial helper `combChoose`, the hockey-stick summation identity, and the repaired
joint `(inv, Fib)` distributions across all four almost-Fibonacci permutation classes, proved under
standard Lean axioms.

## Main declarations

- **Integer-indexed binomial helper and hockey-stick identity**: `combChoose`, `combChoose_def`,
  `combChoose_ofNat`, `combChoose_of_neg_left`, `combChoose_of_neg_right`,
  `combChoose_eq_zero_of_lt`, `sum_Icc_choose_eq`.
- **Inversion distributions on `Av_n(A₁)` and `Av_n(A₂)`**: `card_avA1_invCount_eq_sum`,
  `card_avA1_invCount`, `card_avA1_invCount_of_le`, `card_avA1_invCount_of_le_two`,
  `card_avA2_invCount_eq_sum`, `card_avA2_invCount_eq_add`, `card_avA2_invCount`,
  `card_avA2_invCount_of_le`, `card_avA2_invCount_of_le_one`.
- **Inversion distributions on `Av_n(B₂)` and `Av_n(B₁)`**: `card_avB2_invCount`,
  `card_avB2_invCount_of_lt`, `card_avB2_invCount_fib_terms`, `card_avB1_invCount`.
- **Joint `(inv, Fib)` distributions**: `card_avA1_invCount_fibStat_eq_self`,
  `card_avA2_invCount_fibStat_eq_self`, `card_avB1_invCount_fibStat_eq_self`,
  `card_avB2_invCount_fibStat_eq_self`, `card_avA1_invCount_fibStat`,
  `card_avA2_invCount_fibStat`, `card_avB1_invCount_fibStat`, `card_avB2_invCount_fibStat`, and
  the zero-count boundary theorems `card_av*_invCount_fibStat_eq_zero`.

## Source correspondence

Corresponds to Section 3 of `main.tex`:
- Equation (2) (`\label{Hockey-Stick}`, `main.tex:414-417`): `sum_Icc_choose_eq`.
- Theorem 3.2 and remark (`main.tex:405-419, 430`): `card_avA1_invCount_eq_sum`,
  `card_avA1_invCount`, `card_avA1_invCount_of_le`, `card_avA1_invCount_of_le_two`.
- Theorem 3.3 and remark (`main.tex:422-430`): `card_avA2_invCount_eq_sum`,
  `card_avA2_invCount_eq_add`, `card_avA2_invCount`, `card_avA2_invCount_of_le`,
  `card_avA2_invCount_of_le_one`.
- Theorem 3.4 and remark (`main.tex:434-447`): `card_avB2_invCount`, `card_avB2_invCount_of_lt`,
  `card_avB2_invCount_fib_terms`.
- Theorem 3.5 (`main.tex:451-459`): `card_avB1_invCount`.
- Theorem 3.8 (`main.tex:478-487`, repaired): `card_av*_invCount_fibStat_eq_self`,
  `card_av*_invCount_fibStat`, and `card_av*_invCount_fibStat_eq_zero`.

## Notes

For the joint `(inv, Fib)` distribution (Theorem 3.8):
1. Non-Fibonacci permutations have a pre-Fibonacci block of length at least `3`, so the
   non-Fibonacci binomial formulas hold for `k + 3 ≤ n`, whereas for `n - 2 ≤ k < n` the exact
   count is `0`.
2. For `Av_n(B₂)` with `k + 3 ≤ n`, subtracting `j - (n - k - 1)` from `k` gives top entry
   `n - j - 1`, yielding `combChoose ((n : ℤ) - j - 1) ((j : ℤ) + k + 1 - n)`.
-/

public section

namespace Papers.arxiv_2203_11416

open Equiv (Perm)
open Finset

/-! ### 1. Integer-indexed binomial helper and hockey-stick identity -/

section BinomialHelpers

/-- Combinatorial integer-indexed binomial coefficient, returning `0` whenever either argument is
negative. -/
def combChoose (a b : ℤ) : ℕ :=
  if 0 ≤ a ∧ 0 ≤ b then a.toNat.choose b.toNat else 0

/-- Definitional unfolding of `combChoose`. -/
theorem combChoose_def (a b : ℤ) :
    combChoose a b = if 0 ≤ a ∧ 0 ≤ b then a.toNat.choose b.toNat else 0 := by rfl

/-- Evaluation of `combChoose` on natural numbers. -/
@[simp] theorem combChoose_ofNat (a b : ℕ) : combChoose a b = a.choose b := by
  rw [combChoose_def]
  simp only [Nat.cast_nonneg, and_self, ↓reduceIte, Int.toNat_natCast]

/-- `combChoose a b` vanishes when `a < 0`. -/
theorem combChoose_of_neg_left {a b : ℤ} (ha : a < 0) : combChoose a b = 0 := by
  rw [combChoose_def]
  split_ifs <;> omega

/-- `combChoose a b` vanishes when `b < 0`. -/
theorem combChoose_of_neg_right {a b : ℤ} (hb : b < 0) : combChoose a b = 0 := by
  rw [combChoose_def]
  split_ifs <;> omega

/-- `combChoose a b` vanishes whenever `a < b`. -/
theorem combChoose_eq_zero_of_lt {a b : ℤ} (h : a < b) : combChoose a b = 0 := by
  rw [combChoose_def]
  split_ifs with h0
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

private lemma combChoose_eq_ofNat {a b : ℤ} {x y : ℕ} (ha : a = (x : ℤ)) (hb : b = (y : ℤ)) :
    combChoose a b = x.choose y := by
  subst ha; subst hb; exact combChoose_ofNat x y

/-- Hockey-stick identity over `Finset.Icc`: `∑ i ∈ Icc r n, i.choose r = (n + 1).choose (r + 1)`.
-/
theorem sum_Icc_choose_eq (n r : ℕ) :
    ∑ i ∈ Finset.Icc r n, i.choose r = (n + 1).choose (r + 1) := by
  rcases lt_or_ge n r with hnr | hrn
  · rw [Finset.Icc_eq_empty_of_lt hnr, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
  · have hsum := Nat.sum_range_add_choose (n - r) r
    rw [show n - r + r + 1 = n + 1 by omega] at hsum
    rw [← hsum]
    refine Finset.sum_bij (fun i _ ↦ i - r) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + r, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Nat.sub_add_cancel hi.1]

end BinomialHelpers

/-! ### 2. Private counting transfer helpers -/

section CountingHelpers

private lemma card_avFib_invCount_int (n : ℕ) (z : ℤ) :
    (if 0 ≤ z then (n - z.toNat).choose z.toNat else 0) = combChoose ((n : ℤ) - z) z := by
  split_ifs with hz
  · by_cases hzn : z.toNat ≤ n
    · exact (combChoose_eq_ofNat (x := n - z.toNat) (y := z.toNat) (by omega) (by omega)).symm
    · rw [Nat.choose_eq_zero_of_lt (by omega), combChoose_of_neg_left (by omega)]
  · exact (combChoose_of_neg_right (by omega)).symm

private lemma card_filter_eq_card_subtype {α : Type*} (S : Finset α)
    (P : α → Prop) [DecidablePred P] :
    #{ω ∈ S | P ω} = Fintype.card {ω : S // P ω.1} := by
  rw [← Fintype.card_coe (S.filter P)]
  exact Fintype.card_congr
    { toFun := fun ⟨ω, hω⟩ ↦ ⟨⟨ω, (Finset.mem_filter.mp hω).1⟩, (Finset.mem_filter.mp hω).2⟩
      invFun := fun ⟨⟨ω, hS⟩, hω⟩ ↦ ⟨ω, Finset.mem_filter.mpr ⟨hS, hω⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

private def subtypeEquivOfEquiv {α β : Type*} (e : α ≃ β) (P : α → Prop) :
    {x : α // P x} ≃ {y : β // P (e.symm y)} :=
  Equiv.subtypeEquiv e (fun x ↦ show P x ↔ P (e.symm (e x)) by rw [e.symm_apply_apply])

private lemma card_avFib_add_invCount (t c k : ℕ) :
    Fintype.card {σ : avFib t // c + invCount σ.1 = k} =
      if c ≤ k then (t - (k - c)).choose (k - c) else 0 := by
  split_ifs with hc
  · rw [← card_avFib_invCount t (k - c), card_filter_eq_card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨σ, h⟩ ↦ ⟨σ, Nat.eq_sub_of_add_eq' h⟩
        invFun := fun ⟨σ, h⟩ ↦ ⟨σ, by omega⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  · have hempty : IsEmpty {σ : avFib t // c + invCount σ.1 = k} :=
      ⟨fun ⟨_, h⟩ ↦ hc (by omega)⟩
    exact Fintype.card_eq_zero

private lemma card_filter_invCount_of_sigmaEquiv {n k : ℕ} {S : Finset (Perm (Fin n))}
    {ι : Type*} [Fintype ι] {t : ι → ℕ} (e : S ≃ Σ i : ι, avFib (t i)) (c : ι → ℕ)
    (hinv : ∀ i (σ : avFib (t i)),
      invCount (e.symm ⟨i, σ⟩ : Perm (Fin n)) = c i + invCount σ.1) :
    #{ω ∈ S | invCount ω = k} =
      ∑ i : ι, if c i ≤ k then (t i - (k - c i)).choose (k - c i) else 0 := by
  classical
  have hcongr : Fintype.card {ω : S // invCount ω.1 = k} =
      Fintype.card (Σ i : ι, {σ : avFib (t i) // c i + invCount σ.1 = k}) := by
    refine Fintype.card_congr ((subtypeEquivOfEquiv e (fun ω ↦ invCount ω.1 = k)).trans ?_)
    exact
      { toFun := fun ⟨⟨i, σ⟩, h⟩ ↦ ⟨i, ⟨σ, by rwa [← hinv i σ]⟩⟩
        invFun := fun ⟨i, ⟨σ, h⟩⟩ ↦ ⟨⟨i, σ⟩, by rwa [hinv i σ]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [card_filter_eq_card_subtype, hcongr, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  convert card_avFib_add_invCount (t i) (c i) k

private lemma card_filter_invCount_of_decompEquiv {n k : ℕ} {S : Finset (Perm (Fin n))}
    (e : S ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1))
    (hinl : ∀ τ : avFib n, invCount (e.symm (Sum.inl τ) : Perm (Fin n)) = invCount τ.1)
    (c : ℕ)
    (hinr : ∀ p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1,
      invCount (e.symm (Sum.inr p) : Perm (Fin n)) = c + invCount p.2.1) :
    #{ω ∈ S | invCount ω = k} =
      (n - k).choose k +
        ∑ t ∈ Finset.range (n - 2), if c ≤ k then (t - (k - c)).choose (k - c) else 0 := by
  classical
  let eSum : {ω : S // invCount ω.1 = k} ≃
      {τ : avFib n // 0 + invCount τ.1 = k} ⊕
        (Σ i : Fin (n - 2), {σ : avFib i.1 // c + invCount σ.1 = k}) :=
    (subtypeEquivOfEquiv e (fun ω ↦ invCount ω.1 = k)).trans
      { toFun := fun ⟨y, hy⟩ ↦ match y with
          | Sum.inl τ => Sum.inl ⟨τ, by rw [zero_add, ← hinl τ]; exact hy⟩
          | Sum.inr ⟨⟨t, ht⟩, σ⟩ =>
            Sum.inr ⟨⟨t, by omega⟩, ⟨σ, by rwa [← hinr ⟨⟨t, ht⟩, σ⟩]⟩⟩
        invFun := fun z ↦ match z with
          | Sum.inl ⟨τ, h⟩ => ⟨Sum.inl τ, by rw [hinl τ]; simpa using h⟩
          | Sum.inr ⟨⟨t, ht⟩, ⟨σ, h⟩⟩ =>
            ⟨Sum.inr ⟨⟨t, by omega⟩, σ⟩, by rwa [hinr ⟨⟨t, by omega⟩, σ⟩]⟩
        left_inv := fun ⟨y, _⟩ ↦ match y with | Sum.inl _ => rfl | Sum.inr _ => rfl
        right_inv := fun z ↦ match z with | Sum.inl _ => rfl | Sum.inr _ => rfl }
  rw [card_filter_eq_card_subtype, Fintype.card_congr eSum, Fintype.card_sum, Fintype.card_sigma]
  have hleft : Fintype.card {τ : avFib n // 0 + invCount τ.1 = k} = (n - k).choose k := by
    convert card_avFib_add_invCount n 0 k; simp
  have hright : ∀ i : Fin (n - 2),
      Fintype.card {σ : avFib i.1 // c + invCount σ.1 = k} =
        if c ≤ k then (i.1 - (k - c)).choose (k - c) else 0 := fun i ↦ by
    convert card_avFib_add_invCount i.1 c k
  simp only [hleft, hright]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ if c ≤ k then (t - (k - c)).choose (k - c) else 0)]

private lemma sum_range_sub_choose (M r : ℕ) :
    ∑ t ∈ Finset.range M, (t - r).choose r = (M - r).choose (r + 1) := by
  rcases le_or_gt M r with hMr | hrM
  · rw [show M - r = 0 by omega, Nat.choose_zero_succ]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.mem_range] at ht
    rw [show t - r = 0 by omega]
    exact Nat.choose_eq_zero_of_lt (by omega)
  · rw [show M = r + (M - r) by omega, Finset.sum_range_add]
    have hzero : ∑ t ∈ Finset.range r, (t - r).choose r = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      rw [show t - r = 0 by omega]
      exact Nat.choose_eq_zero_of_lt (by omega)
    have hshift : ∑ i ∈ Finset.range (M - r), ((r + i) - r).choose r =
        ∑ i ∈ Finset.Icc r (M - r - 1), i.choose r := by
      have hIcc : Finset.range (M - r) = Finset.Icc 0 (M - r - 1) := by
        ext i; simp only [Finset.mem_range, Finset.mem_Icc]; omega
      simp_rw [Nat.add_sub_cancel_left]
      rw [hIcc]
      symm
      refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
      · simp only [Finset.mem_Icc] at hi ⊢; omega
      · simp only [Finset.mem_Icc] at hi hni
        exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, zero_add, hshift, sum_Icc_choose_eq, show M - r - 1 + 1 = M - r by omega,
      Nat.add_sub_cancel_left]

private lemma card_filter_invCount_fibStat_self_of_decompEquiv {n j : ℕ}
    {S : Finset (Perm (Fin n))}
    (e : S ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1))
    (hinl_inv : ∀ τ : avFib n, invCount (e.symm (Sum.inl τ) : Perm (Fin n)) = invCount τ.1)
    (hinl_fib : ∀ τ : avFib n, fibStat (e.symm (Sum.inl τ)).1 = n)
    (hinr_fib : ∀ p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1,
      fibStat (e.symm (Sum.inr p)).1 = p.1.1) :
    #{ω ∈ S | invCount ω = j ∧ fibStat ω = n} = (n - j).choose j := by
  classical
  have hcongr : Fintype.card {ω : S // invCount ω.1 = j ∧ fibStat ω.1 = n} =
      Fintype.card {τ : avFib n // 0 + invCount τ.1 = j} := by
    refine Fintype.card_congr
      ((subtypeEquivOfEquiv e (fun ω ↦ invCount ω.1 = j ∧ fibStat ω.1 = n)).trans ?_)
    exact
      { toFun := fun ⟨y, hy⟩ ↦ match y with
          | Sum.inl τ => ⟨τ, by rw [zero_add, ← hinl_inv τ]; exact hy.1⟩
          | Sum.inr p => False.elim (by have := hinr_fib p; have := p.1.2; omega)
        invFun := fun ⟨τ, hτ⟩ ↦ ⟨Sum.inl τ, by
          rw [hinl_inv τ]; exact ⟨by simpa using hτ, hinl_fib τ⟩⟩
        left_inv := fun ⟨y, hy⟩ ↦ match y with
          | Sum.inl _ => rfl
          | Sum.inr p => False.elim (by have := hinr_fib p; have := p.1.2; omega)
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [card_filter_eq_card_subtype, hcongr]
  have hfib : Fintype.card {τ : avFib n // 0 + invCount τ.1 = j} = (n - j).choose j := by
    convert card_avFib_add_invCount n 0 j; simp
  exact hfib

private lemma card_filter_invCount_fibStat_of_decompEquiv {n j k : ℕ} (hk : k + 3 ≤ n)
    {S : Finset (Perm (Fin n))}
    (e : S ≃ avFib n ⊕ (Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1))
    (hinl_fib : ∀ τ : avFib n, fibStat (e.symm (Sum.inl τ)).1 = n)
    (hinr_fib : ∀ p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1,
      fibStat (e.symm (Sum.inr p)).1 = p.1.1)
    (c : ℕ)
    (hinr_inv : ∀ p : Σ t : {t : ℕ // t + 3 ≤ n}, avFib t.1,
      p.1.1 = k → invCount (e.symm (Sum.inr p) : Perm (Fin n)) = c + invCount p.2.1) :
    #{ω ∈ S | invCount ω = j ∧ fibStat ω = k} = combChoose ((k : ℤ) - j + c) ((j : ℤ) - c) := by
  classical
  have hcongr : Fintype.card {ω : S // invCount ω.1 = j ∧ fibStat ω.1 = k} =
      Fintype.card {σ : avFib k // c + invCount σ.1 = j} := by
    refine Fintype.card_congr
      ((subtypeEquivOfEquiv e (fun ω ↦ invCount ω.1 = j ∧ fibStat ω.1 = k)).trans ?_)
    exact
      { toFun := fun ⟨y, hy⟩ ↦ match y with
          | Sum.inl τ => False.elim (by have := hinl_fib τ; omega)
          | Sum.inr ⟨⟨t, ht⟩, σ⟩ =>
            have htk : t = k := by simpa [hinr_fib ⟨⟨t, ht⟩, σ⟩] using hy.2
            ⟨⟨castPerm htk σ.1, (castPerm_mem_avFib_iff htk σ.1).mpr σ.2⟩, by
              rw [invCount_castPerm, ← hinr_inv ⟨⟨t, ht⟩, σ⟩ htk]; exact hy.1⟩
        invFun := fun ⟨σ, hσ⟩ ↦ ⟨Sum.inr ⟨⟨k, hk⟩, σ⟩, ⟨by
          rwa [hinr_inv _ rfl], hinr_fib _⟩⟩
        left_inv := fun ⟨y, hy⟩ ↦ match y with
          | Sum.inl τ => False.elim (by have := hinl_fib τ; omega)
          | Sum.inr ⟨⟨t, ht⟩, σ⟩ => by
            have htk : t = k := by simpa [hinr_fib ⟨⟨t, ht⟩, σ⟩] using hy.2
            subst htk; simp [castPerm_rfl]
        right_inv := fun ⟨_, _⟩ ↦ by simp [castPerm_rfl] }
  rw [card_filter_eq_card_subtype, hcongr]
  have hcard : Fintype.card {σ : avFib k // c + invCount σ.1 = j} =
      if c ≤ j then (k - (j - c)).choose (j - c) else 0 := by
    convert card_avFib_add_invCount k c j
  rw [hcard]
  by_cases hcj : c ≤ j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcj h)]
    have hci := card_avFib_invCount_int k ((j : ℤ) - c)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)] at hci
    rw [show ((j : ℤ) - c).toNat = j - c by omega] at hci
    rw [hci, show (k : ℤ) - ((j : ℤ) - c) = (k : ℤ) - j + c by omega]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcj), combChoose_of_neg_right (by omega)]

end CountingHelpers

/-! ### 3. Inversion-number distributions on `Av(A₁)` and `Av(A₂)` -/

section InversionDistributionA

/-- Concrete inversion-count example: `inv(15324) = 4`. -/
theorem invCount_example_15324 :
    invCount (permOfList [1, 5, 3, 2, 4] (by decide) (by decide) (by decide)) = 4 := by
  rw [invCount_def, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fin.lt_def, val_permOfList]
  decide

private lemma sum_range_sub_choose_eq_Icc_int (n r : ℕ) :
    ∑ t ∈ Finset.range (n - 2), (t - r).choose r =
      ∑ l ∈ Finset.Icc (r : ℤ) ((n : ℤ) - 3), combChoose (l - r) r := by
  rcases lt_or_ge n 3 with hn | hn
  · have h0 : n - 2 = 0 := by omega
    have hemp : Finset.Icc (r : ℤ) ((n : ℤ) - 3) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h0, Finset.range_zero, Finset.sum_empty, hemp, Finset.sum_empty]
  · have hbij : ∑ t ∈ Finset.range (n - 2), (t - r).choose r =
        ∑ t ∈ Finset.Icc r (n - 3), (t - r).choose r := by
      have hrange : Finset.range (n - 2) = Finset.Icc 0 (n - 3) := by
        ext t; simp only [Finset.mem_range, Finset.mem_Icc]; omega
      rw [hrange]
      symm
      refine Finset.sum_subset (fun t ht ↦ ?_) (fun t ht hnt ↦ ?_)
      · simp only [Finset.mem_Icc] at ht ⊢; omega
      · simp only [Finset.mem_Icc] at ht hnt
        rw [show t - r = 0 by omega]
        exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hbij]
    refine Finset.sum_bij (fun t _ ↦ (t : ℤ)) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro t₁ _ t₂ _ h; omega
    · intro l hl; simp only [Finset.mem_Icc] at hl
      exact ⟨l.toNat, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro t ht; simp only [Finset.mem_Icc] at ht
      exact (combChoose_eq_ofNat (x := t - r) (y := r) (by omega) rfl).symm

private lemma card_avA1_invCount_aux (n k : ℕ) :
    #{ω ∈ avA1 n | invCount ω = k} =
      (n - k).choose k +
        ∑ t ∈ Finset.range (n - 2), if 3 ≤ k then (t - (k - 3)).choose (k - 3) else 0 :=
  card_filter_invCount_of_decompEquiv (avA1DecompEquiv n)
    (fun τ ↦ by rw [avA1DecompEquiv_symm_inl]) 3
    (fun p ↦ by rw [avA1DecompEquiv_symm_inr, invCount_glueA1Block])

/-- Sum form of the inversion-number distribution on `Av_n(A₁)` for `3 ≤ k` and all `n : ℕ`. -/
theorem card_avA1_invCount_eq_sum {n k : ℕ} (hk : 3 ≤ k) :
    #{ω ∈ avA1 n | invCount ω = k} =
      (n - k).choose k +
        ∑ l ∈ Finset.Icc ((k : ℤ) - 3) ((n : ℤ) - 3),
          combChoose (l - ((k : ℤ) - 3)) ((k : ℤ) - 3) := by
  rw [card_avA1_invCount_aux n k]
  simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  rw [sum_range_sub_choose_eq_Icc_int n (k - 3),
    show ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 by omega]

/-- Closed-form inversion-number distribution on `Av_n(A₁)` for `3 ≤ k`. -/
theorem card_avA1_invCount {n k : ℕ} (hk : 3 ≤ k) :
    #{ω ∈ avA1 n | invCount ω = k} = (n - k).choose k + (n + 1 - k).choose (k - 2) := by
  rw [card_avA1_invCount_aux n k]
  simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  rw [sum_range_sub_choose (n - 2) (k - 3), show k - 3 + 1 = k - 2 by omega,
    show n - 2 - (k - 3) = n + 1 - k by omega]

/-- Closed-form inversion-number distribution on `Av_n(A₁)` when `3 ≤ k` and `k ≤ n`. -/
theorem card_avA1_invCount_of_le {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    #{ω ∈ avA1 n | invCount ω = k} = (n - k).choose k + (n - k + 1).choose (k - 2) := by
  rw [card_avA1_invCount hk, show n + 1 - k = n - k + 1 by omega]

/-- For `k ≤ 2`, the count of permutations in `Av_n(A₁)` with `k` inversions equals the Fibonacci
count `(n - k).choose k`. -/
theorem card_avA1_invCount_of_le_two {n k : ℕ} (hk : k ≤ 2) :
    #{ω ∈ avA1 n | invCount ω = k} = (n - k).choose k := by
  rw [card_avA1_invCount_aux n k]
  simp [show ¬ 3 ≤ k by omega]

private lemma card_avA2_invCount_aux (n k : ℕ) :
    #{ω ∈ avA2 n | invCount ω = k} =
      (n - k).choose k +
        ∑ t ∈ Finset.range (n - 2), if 2 ≤ k then (t - (k - 2)).choose (k - 2) else 0 :=
  card_filter_invCount_of_decompEquiv (avA2DecompEquiv n)
    (fun τ ↦ by rw [avA2DecompEquiv_symm_inl]) 2
    (fun p ↦ by rw [avA2DecompEquiv_symm_inr, invCount_glueA2Block])

/-- Sum form of the inversion-number distribution on `Av_n(A₂)` for `2 ≤ k` and all `n : ℕ`. -/
theorem card_avA2_invCount_eq_sum {n k : ℕ} (hk : 2 ≤ k) :
    #{ω ∈ avA2 n | invCount ω = k} =
      (n - k).choose k +
        ∑ l ∈ Finset.Icc ((k : ℤ) - 2) ((n : ℤ) - 3),
          combChoose (l - ((k : ℤ) - 2)) ((k : ℤ) - 2) := by
  rw [card_avA2_invCount_aux n k]
  simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  rw [sum_range_sub_choose_eq_Icc_int n (k - 2),
    show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega]

/-- Two-term binomial form of the inversion-number distribution on `Av_n(A₂)` for `2 ≤ k`. -/
theorem card_avA2_invCount_eq_add {n k : ℕ} (hk : 2 ≤ k) :
    #{ω ∈ avA2 n | invCount ω = k} = (n - k).choose k + (n - k).choose (k - 1) := by
  rw [card_avA2_invCount_aux n k]
  simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
  rw [sum_range_sub_choose (n - 2) (k - 2), show k - 2 + 1 = k - 1 by omega,
    show n - 2 - (k - 2) = n - k by omega]

/-- Single binomial closed form for the inversion-number distribution on `Av_n(A₂)` when `2 ≤ k`.
-/
theorem card_avA2_invCount {n k : ℕ} (hk : 2 ≤ k) :
    #{ω ∈ avA2 n | invCount ω = k} = (n + 1 - k).choose k := by
  rw [card_avA2_invCount_eq_add hk]
  rcases le_or_gt k n with hkn | hnk
  · rw [show n + 1 - k = n - k + 1 by omega, show k = (k - 1) + 1 by omega,
      Nat.choose_succ_succ', Nat.sub_add_cancel (by omega), add_comm]
  · rw [show n - k = 0 by omega, show n + 1 - k = 0 by omega,
      Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

/-- Single binomial closed form for the inversion-number distribution on `Av_n(A₂)` when
`2 ≤ k ≤ n`. -/
theorem card_avA2_invCount_of_le {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    #{ω ∈ avA2 n | invCount ω = k} = (n - k + 1).choose k := by
  rw [card_avA2_invCount hk, show n + 1 - k = n - k + 1 by omega]

/-- For `k ≤ 1`, the count of permutations in `Av_n(A₂)` with `k` inversions equals the Fibonacci
count `(n - k).choose k`. -/
theorem card_avA2_invCount_of_le_one {n k : ℕ} (hk : k ≤ 1) :
    #{ω ∈ avA2 n | invCount ω = k} = (n - k).choose k := by
  rw [card_avA2_invCount_aux n k]
  simp [show ¬ 2 ≤ k by omega]

end InversionDistributionA

/-! ### 4. Inversion-number distributions on `Av(B₂)` and `Av(B₁)` -/

section InversionDistributionB

/-- Inversion-number distribution on `Av_n(B₂)` for `1 ≤ n`. -/
theorem card_avB2_invCount {n k : ℕ} (hn : 1 ≤ n) :
    #{ω ∈ avB2 n | invCount ω = k} =
      ∑ l ∈ Finset.Icc 1 n, combChoose ((n : ℤ) - k - 1) ((k : ℤ) - l + 1) := by
  rw [card_filter_invCount_of_sigmaEquiv (avB2MinPosEquiv hn) (fun m : Fin n ↦ m.val)
    (fun m σ ↦ by rw [avB2MinPosEquiv_symm_apply, invCount_glueB2Block])]
  have hsum : (∑ m : Fin n, if m.val ≤ k then (n - 1 - m.val - (k - m.val)).choose (k - m.val)
      else 0) =
      ∑ m ∈ Finset.range n,
        combChoose ((n : ℤ) - k - 1) ((k : ℤ) - ((m : ℕ) + 1) + 1) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun m ↦ if m ≤ k then (n - 1 - m - (k - m)).choose (k - m) else 0)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hci := card_avFib_invCount_int (n - 1 - m) ((k : ℤ) - m)
    have heq1 : (if m ≤ k then (n - 1 - m - (k - m)).choose (k - m) else 0) =
        if 0 ≤ (k : ℤ) - m then
          (n - 1 - m - ((k : ℤ) - m).toNat).choose ((k : ℤ) - m).toNat
        else 0 := by
      split_ifs with h1 h2 h2
      · congr 1 <;> omega
      · omega
      · omega
      · rfl
    rw [heq1, hci]
    congr 1 <;> omega
  rw [hsum]
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr (by omega)
  · intro m₁ _ m₂ _ h; omega
  · intro l hl; rw [Finset.mem_Icc] at hl; exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m _; simp

/-- Simplified inversion-number distribution on `Av_n(B₂)` when `k < n`. -/
theorem card_avB2_invCount_of_lt {n k : ℕ} (hkn : k < n) :
    #{ω ∈ avB2 n | invCount ω = k} =
      ∑ l ∈ Finset.Icc 1 (k + 1), (n - k - 1).choose (k + 1 - l) := by
  rw [card_avB2_invCount (by omega : 1 ≤ n)]
  have h1 : ∑ l ∈ Finset.Icc 1 (k + 1), (n - k - 1).choose (k + 1 - l) =
      ∑ l ∈ Finset.Icc 1 (k + 1), combChoose ((n : ℤ) - k - 1) ((k : ℤ) - l + 1) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_Icc] at hl
    exact (combChoose_eq_ofNat (x := n - k - 1) (y := k + 1 - l) (by omega) (by omega)).symm
  rw [h1]
  symm
  refine Finset.sum_subset (fun l hl ↦ ?_) (fun l hl hnl ↦ ?_)
  · simp only [Finset.mem_Icc] at hl ⊢; omega
  · simp only [Finset.mem_Icc] at hl hnl
    exact combChoose_of_neg_right (by omega)

/-- For `2 ≤ n`, the `l = 1` and `l = 2` summands in `card_avB2_invCount` sum to the Fibonacci
inversion count `(n - k).choose k`. -/
theorem card_avB2_invCount_fib_terms {n k : ℕ} (hn : 2 ≤ n) :
    combChoose ((n : ℤ) - k - 1) ((k : ℤ) - 1) + combChoose ((n : ℤ) - k - 1) k =
      (n - k).choose k := by
  cases k with
  | zero =>
    rw [combChoose_of_neg_right (by omega), zero_add,
      combChoose_eq_ofNat (x := n - 1) (y := 0) (by omega) rfl]
    simp
  | succ k' =>
    rcases lt_or_ge (k' + 1) n with hkn | hnk
    · rw [combChoose_eq_ofNat (x := n - (k' + 1) - 1) (y := k') (by omega) (by omega),
        combChoose_eq_ofNat (x := n - (k' + 1) - 1) (y := k' + 1) (by omega) (by omega),
        ← Nat.choose_succ_succ (n - (k' + 1) - 1) k']
      congr 1; omega
    · rw [combChoose_of_neg_left (by omega), combChoose_of_neg_left (by omega), add_zero,
        show n - (k' + 1) = 0 by omega, Nat.choose_zero_succ]

/-- Inversion-number distribution on `Av_n(B₁)` for `1 ≤ n`. -/
theorem card_avB1_invCount {n k : ℕ} (hn : 1 ≤ n) :
    #{ω ∈ avB1 n | invCount ω = k} =
      ∑ l ∈ Finset.Icc 1 n,
        combChoose ((n : ℤ) - l - ((k : ℤ) - (l.choose 2 : ℕ))) ((k : ℤ) - (l.choose 2 : ℕ)) := by
  rw [card_filter_invCount_of_sigmaEquiv (avB1MinPosEquiv hn)
    (fun m : Fin n ↦ (m.val + 1).choose 2)
    (fun m σ ↦ by rw [avB1MinPosEquiv_symm_apply, invCount_glueB1Block])]
  have hsum : (∑ m : Fin n,
      if (m.val + 1).choose 2 ≤ k then
        (n - 1 - m.val - (k - (m.val + 1).choose 2)).choose (k - (m.val + 1).choose 2)
      else 0) =
      ∑ m ∈ Finset.range n,
        combChoose ((n : ℤ) - ((m : ℕ) + 1) - ((k : ℤ) - ((m + 1).choose 2 : ℕ)))
          ((k : ℤ) - ((m + 1).choose 2 : ℕ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ if (m + 1).choose 2 ≤ k then
      (n - 1 - m - (k - (m + 1).choose 2)).choose (k - (m + 1).choose 2) else 0)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hci := card_avFib_invCount_int (n - 1 - m) ((k : ℤ) - ((m + 1).choose 2 : ℕ))
    have heq1 : (if (m + 1).choose 2 ≤ k then
          (n - 1 - m - (k - (m + 1).choose 2)).choose (k - (m + 1).choose 2) else 0) =
        if 0 ≤ (k : ℤ) - ((m + 1).choose 2 : ℕ) then
          (n - 1 - m - ((k : ℤ) - ((m + 1).choose 2 : ℕ)).toNat).choose
            ((k : ℤ) - ((m + 1).choose 2 : ℕ)).toNat
        else 0 := by
      split_ifs with h1 h2 h2
      · congr 1 <;> omega
      · omega
      · omega
      · rfl
    rw [heq1, hci]
    congr 1; omega
  rw [hsum]
  refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr (by omega)
  · intro m₁ _ m₂ _ h; omega
  · intro l hl; rw [Finset.mem_Icc] at hl; exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro m _; simp

end InversionDistributionB

/-! ### 5. Joint `(inv, Fib)` distributions across all four classes -/

section JointDistribution

/-- Joint `(inv, fibStat)` count on `Av_n(A₁)` at the full-length slice `fibStat ω = n`. -/
theorem card_avA1_invCount_fibStat_eq_self (n j : ℕ) :
    #{ω ∈ avA1 n | invCount ω = j ∧ fibStat ω = n} = (n - j).choose j :=
  card_filter_invCount_fibStat_self_of_decompEquiv (avA1DecompEquiv n)
    (fun τ ↦ by rw [avA1DecompEquiv_symm_inl])
    (fibStat_avA1DecompEquiv_symm_inl n) (fibStat_avA1DecompEquiv_symm_inr n)

/-- Joint `(inv, fibStat)` count on `Av_n(A₂)` at the full-length slice `fibStat ω = n`. -/
theorem card_avA2_invCount_fibStat_eq_self (n j : ℕ) :
    #{ω ∈ avA2 n | invCount ω = j ∧ fibStat ω = n} = (n - j).choose j :=
  card_filter_invCount_fibStat_self_of_decompEquiv (avA2DecompEquiv n)
    (fun τ ↦ by rw [avA2DecompEquiv_symm_inl])
    (fibStat_avA2DecompEquiv_symm_inl n) (fibStat_avA2DecompEquiv_symm_inr n)

/-- Joint `(inv, fibStat)` count on `Av_n(B₁)` at the full-length slice `fibStat ω = n`. -/
theorem card_avB1_invCount_fibStat_eq_self (n j : ℕ) :
    #{ω ∈ avB1 n | invCount ω = j ∧ fibStat ω = n} = (n - j).choose j :=
  card_filter_invCount_fibStat_self_of_decompEquiv (avB1DecompEquiv n)
    (fun τ ↦ by rw [avB1DecompEquiv_symm_inl])
    (fibStat_avB1DecompEquiv_symm_inl n) (fibStat_avB1DecompEquiv_symm_inr n)

/-- Joint `(inv, fibStat)` count on `Av_n(B₂)` at the full-length slice `fibStat ω = n`. -/
theorem card_avB2_invCount_fibStat_eq_self (n j : ℕ) :
    #{ω ∈ avB2 n | invCount ω = j ∧ fibStat ω = n} = (n - j).choose j :=
  card_filter_invCount_fibStat_self_of_decompEquiv (avB2DecompEquiv n)
    (fun τ ↦ by rw [avB2DecompEquiv_symm_inl])
    (fibStat_avB2DecompEquiv_symm_inl n) (fibStat_avB2DecompEquiv_symm_inr n)

/-- Joint `(inv, fibStat)` distribution on `Av_n(A₁)` when `k + 3 ≤ n`. -/
theorem card_avA1_invCount_fibStat {n j k : ℕ} (hk : k + 3 ≤ n) :
    #{ω ∈ avA1 n | invCount ω = j ∧ fibStat ω = k} =
      combChoose ((k : ℤ) - j + 3) ((j : ℤ) - 3) :=
  card_filter_invCount_fibStat_of_decompEquiv hk (avA1DecompEquiv n)
    (fibStat_avA1DecompEquiv_symm_inl n) (fibStat_avA1DecompEquiv_symm_inr n) 3
    (fun p _ ↦ by rw [avA1DecompEquiv_symm_inr, invCount_glueA1Block])

/-- Joint `(inv, fibStat)` distribution on `Av_n(A₂)` when `k + 3 ≤ n`. -/
theorem card_avA2_invCount_fibStat {n j k : ℕ} (hk : k + 3 ≤ n) :
    #{ω ∈ avA2 n | invCount ω = j ∧ fibStat ω = k} =
      combChoose ((k : ℤ) - j + 2) ((j : ℤ) - 2) :=
  card_filter_invCount_fibStat_of_decompEquiv hk (avA2DecompEquiv n)
    (fibStat_avA2DecompEquiv_symm_inl n) (fibStat_avA2DecompEquiv_symm_inr n) 2
    (fun p _ ↦ by rw [avA2DecompEquiv_symm_inr, invCount_glueA2Block])

/-- Joint `(inv, fibStat)` distribution on `Av_n(B₁)` when `k + 3 ≤ n`. -/
theorem card_avB1_invCount_fibStat {n j k : ℕ} (hk : k + 3 ≤ n) :
    #{ω ∈ avB1 n | invCount ω = j ∧ fibStat ω = k} =
      combChoose ((k : ℤ) - j + ((n - k).choose 2 : ℕ)) ((j : ℤ) - ((n - k).choose 2 : ℕ)) :=
  card_filter_invCount_fibStat_of_decompEquiv hk (avB1DecompEquiv n)
    (fibStat_avB1DecompEquiv_symm_inl n) (fibStat_avB1DecompEquiv_symm_inr n)
    ((n - k).choose 2) (fun p _ ↦ by
      rw [avB1DecompEquiv_symm_inr, invCount_glueB1Block]
      have hsub : n - 1 - p.1.1 + 1 = n - k := by have := p.1.2; omega
      rw [hsub])

/-- Repaired joint `(inv, fibStat)` distribution on `Av_n(B₂)` when `k + 3 ≤ n`. -/
theorem card_avB2_invCount_fibStat {n j k : ℕ} (hk : k + 3 ≤ n) :
    #{ω ∈ avB2 n | invCount ω = j ∧ fibStat ω = k} =
      combChoose ((n : ℤ) - j - 1) ((j : ℤ) + k + 1 - n) := by
  have h := card_filter_invCount_fibStat_of_decompEquiv (j := j) hk (avB2DecompEquiv n)
    (fibStat_avB2DecompEquiv_symm_inl n) (fibStat_avB2DecompEquiv_symm_inr n)
    (n - k - 1) (fun p hp ↦ by
      rw [avB2DecompEquiv_symm_inr, invCount_glueB2Block]
      have hsub : n - 1 - p.1.1 = n - k - 1 := by omega
      rw [hsub])
  rw [h]
  congr 1 <;> omega

/-- Joint `(inv, fibStat)` count on `Av_n(A₁)` vanishes when `k ≠ n` and `¬ k + 3 ≤ n`. -/
theorem card_avA1_invCount_fibStat_eq_zero {n j k : ℕ} (hne : k ≠ n) (hnot : ¬ k + 3 ≤ n) :
    #{ω ∈ avA1 n | invCount ω = j ∧ fibStat ω = k} = 0 :=
  Nat.eq_zero_of_le_zero <|
    (Finset.card_le_card fun _ h ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.2⟩).trans
      (le_of_eq (card_avA1_fibStat_eq_zero hne hnot))

/-- Joint `(inv, fibStat)` count on `Av_n(A₂)` vanishes when `k ≠ n` and `¬ k + 3 ≤ n`. -/
theorem card_avA2_invCount_fibStat_eq_zero {n j k : ℕ} (hne : k ≠ n) (hnot : ¬ k + 3 ≤ n) :
    #{ω ∈ avA2 n | invCount ω = j ∧ fibStat ω = k} = 0 :=
  Nat.eq_zero_of_le_zero <|
    (Finset.card_le_card fun _ h ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.2⟩).trans
      (le_of_eq (card_avA2_fibStat_eq_zero hne hnot))

/-- Joint `(inv, fibStat)` count on `Av_n(B₁)` vanishes when `k ≠ n` and `¬ k + 3 ≤ n`. -/
theorem card_avB1_invCount_fibStat_eq_zero {n j k : ℕ} (hne : k ≠ n) (hnot : ¬ k + 3 ≤ n) :
    #{ω ∈ avB1 n | invCount ω = j ∧ fibStat ω = k} = 0 :=
  Nat.eq_zero_of_le_zero <|
    (Finset.card_le_card fun _ h ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.2⟩).trans
      (le_of_eq (card_avB1_fibStat_eq_zero hne hnot))

/-- Joint `(inv, fibStat)` count on `Av_n(B₂)` vanishes when `k ≠ n` and `¬ k + 3 ≤ n`. -/
theorem card_avB2_invCount_fibStat_eq_zero {n j k : ℕ} (hne : k ≠ n) (hnot : ¬ k + 3 ≤ n) :
    #{ω ∈ avB2 n | invCount ω = j ∧ fibStat ω = k} = 0 :=
  Nat.eq_zero_of_le_zero <|
    (Finset.card_le_card fun _ h ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.2⟩).trans
      (le_of_eq (card_avB2_fibStat_eq_zero hne hnot))

end JointDistribution

end Papers.arxiv_2203_11416
