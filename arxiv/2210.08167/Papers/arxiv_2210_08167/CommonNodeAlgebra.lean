module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common-Node Multinomial Recurrence Algebra (`arXiv:2210.08167`)

Formalizes the multinomial Pascal identity and the finite telescoping reduction used in the proof
of Theorem 4.3 (`T:CN`) of Michael A. Allen, "Combinations without specified separations and
restricted-overlap tiling with combs":

1. **Multinomial Pascal identity**: `multinomial_eq_sum_ite_update`,
   `multinomial_eq_sum_sub_unit`, and `multinomial_eq_sum_sdiff_of_eq_zero`, proving
   $\binom{j_1 + \cdots + j_N}{j_1, \ldots, j_N} = \sum_{r : j_r > 0} M_r$ whenever
   $\sum_{r} j_r > 0$.
2. **Common-circuit multinomial sums and telescoping**: `commonCircuitSum` and
   `commonCircuitKSum`, their truncation-bound stability in `M` (`commonCircuitSum_eq_of_le`,
   `commonCircuitKSum_eq_of_le`), and the telescoping identities `commonCircuitSum_eq_add_sum`,
   `commonNode_sum_multinomial_identity`, and `commonCircuitKSum_eq_add_sum`.
3. **Theorem 4.3 algebraic reduction**: `commonNode_recurrence_of_cond_B` and
   `commonNode_recurrence_of_cond_Bk` (together with `Fin`-indexed variants), reducing equations
   `(2a)`–`(2b)` to equations `(1a)`–`(1b)`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 4, lines 500–528 (Theorem 4.3, `T:CN`, equations `e:CNBn` and `e:CNBnk`):
  `commonNode_recurrence_of_cond_B`, `commonNode_recurrence_of_cond_Bk`,
  `commonNode_recurrence_of_cond_B_fin`, `commonNode_recurrence_of_cond_Bk_fin`.
- Section 4, lines 530–589 (proof of Theorem 4.3, equations `e:condCNn`, `e:condCNnk`, and the
  multinomial identity $M(\mathcal{R}) = \sum_{r \notin \mathcal{R}} M_r(\mathcal{R})$):
  `multinomial_eq_sum_sub_unit`, `multinomial_eq_sum_sdiff_of_eq_zero`, `commonCircuitSum`,
  `commonCircuitKSum`, `commonCircuitSum_eq_add_sum`, `commonNode_sum_multinomial_identity`,
  `commonCircuitKSum_eq_add_sum`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Multinomial Pascal Identity -/

section MultinomialPascal

/-- A multinomial coefficient with all entries equal to `0` is `1`. -/
@[simp]
theorem multinomial_const_zero {α : Type*} (s : Finset α) :
    Nat.multinomial s (fun _ ↦ 0) = 1 := by
  have hspec := Nat.multinomial_spec s (fun _ ↦ 0)
  simpa using hspec

private lemma sum_update_sub_one {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ}
    {r : α} (hr : r ∈ s) (hfr : 0 < f r) :
    ∑ x ∈ s, Function.update f r (f r - 1) x = (∑ x ∈ s, f x) - 1 := by
  have hs1 : ∑ x ∈ s, Function.update f r (f r - 1) x =
      (f r - 1) + ∑ x ∈ s.erase r, Function.update f r (f r - 1) x := by
    rw [← Finset.add_sum_erase s _ hr, Function.update_self]
  have hs2 : ∑ x ∈ s, f x = f r + ∑ x ∈ s.erase r, f x :=
    (Finset.add_sum_erase s f hr).symm
  have hcongr : ∑ x ∈ s.erase r, Function.update f r (f r - 1) x = ∑ x ∈ s.erase r, f x :=
    Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [hs1, hs2, hcongr]
  omega

private lemma prod_factorial_update {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℕ}
    {r : α} (hr : r ∈ s) (hfr : 0 < f r) :
    ∏ x ∈ s, Nat.factorial (f x) =
      f r * ∏ x ∈ s, Nat.factorial (Function.update f r (f r - 1) x) := by
  rw [← Finset.mul_prod_erase s (fun x ↦ Nat.factorial (f x)) hr]
  rw [← Finset.mul_prod_erase s (fun x ↦ Nat.factorial (Function.update f r (f r - 1) x)) hr]
  rw [Function.update_self, ← Nat.mul_factorial_pred hfr.ne', mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

/-- Multinomial Pascal identity (sum over all `r ∈ s` with positive `f r`): when
`0 < ∑ r ∈ s, f r`, `Nat.multinomial s f` equals the sum over indices `r ∈ s` with `0 < f r` of
`Nat.multinomial s (Function.update f r (f r - 1))`. -/
theorem multinomial_eq_sum_ite_update {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (hpos : 0 < ∑ r ∈ s, f r) :
    Nat.multinomial s f =
      ∑ r ∈ s, if 0 < f r then Nat.multinomial s (Function.update f r (f r - 1)) else 0 := by
  have hP : 0 < ∏ x ∈ s, Nat.factorial (f x) :=
    Finset.prod_pos fun x _ ↦ Nat.factorial_pos (f x)
  refine Nat.mul_left_cancel hP ?_
  rw [Nat.multinomial_spec, ← Nat.mul_factorial_pred hpos.ne', Finset.mul_sum]
  have hterm : ∀ r ∈ s,
      (∏ x ∈ s, Nat.factorial (f x)) *
          (if 0 < f r then Nat.multinomial s (Function.update f r (f r - 1)) else 0) =
        f r * Nat.factorial (∑ x ∈ s, f x - 1) := by
    intro r hr
    split_ifs with hfr
    · rw [prod_factorial_update hr hfr, mul_assoc, Nat.multinomial_spec,
        sum_update_sub_one hr hfr]
    · have hfr0 : f r = 0 := Nat.eq_zero_of_not_pos hfr
      rw [mul_zero, hfr0, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]

/-- Multinomial Pascal identity (filtered form): whenever `0 < ∑ r ∈ s, f r`,
`Nat.multinomial s f` equals the sum over `r ∈ s.filter (fun r ↦ 0 < f r)` of
`Nat.multinomial s (fun x ↦ if x = r then f r - 1 else f x)`. -/
theorem multinomial_eq_sum_sub_unit {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (hpos : 0 < ∑ r ∈ s, f r) :
    Nat.multinomial s f =
      ∑ r ∈ s.filter (fun r ↦ 0 < f r),
        Nat.multinomial s (fun x ↦ if x = r then f r - 1 else f x) := by
  rw [multinomial_eq_sum_ite_update s f hpos, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hfr
  · exact Nat.multinomial_congr fun x _ ↦ Function.update_apply f r (f r - 1) x
  · rfl

/-- Zero-support formulation of the multinomial Pascal identity (`M(R) = ∑ r ∈ s \ R, M_r(R)` in
the proof of Theorem 4.3). -/
theorem multinomial_eq_sum_sdiff_of_eq_zero {α : Type*} [DecidableEq α] (s R : Finset α)
    (f : α → ℕ) (hR0 : ∀ r ∈ R, f r = 0) (hRpos : ∀ r ∈ s \ R, 0 < f r)
    (hne : (s \ R).Nonempty) :
    Nat.multinomial s f =
      ∑ r ∈ s \ R, Nat.multinomial s (Function.update f r (f r - 1)) := by
  rcases hne with ⟨r₀, hr₀⟩
  have hpos : 0 < ∑ r ∈ s, f r := lt_of_lt_of_le (hRpos r₀ hr₀)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_sdiff.mp hr₀).1)
  rw [multinomial_eq_sum_ite_update s f hpos, ← Finset.sum_filter]
  have hfilt : s.filter (fun r ↦ 0 < f r) = s \ R := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨hrs, hfr⟩ ↦ ⟨hrs, fun hrR ↦ by have := hR0 r hrR; omega⟩,
      fun hr ↦ ⟨hr.1, hRpos r (Finset.mem_sdiff.mpr hr)⟩⟩
  rw [hfilt]

end MultinomialPascal

/-! ### Common-Circuit Multinomial Sums and Telescoping -/

section CommonCircuitSums

/-- Finite truncated common-circuit multinomial sum for the 1-parameter recurrence `(2a)`:
`∑ j : Fin N → Fin (M + 1), multinomial j * B (n - l_c - ∑ r, j r * L r)`.
When `∀ r, 1 ≤ L r`, `∀ m < 0, B m = 0`, and `n ≤ M`, all higher indices `j_r > M` vanish. -/
def commonCircuitSum (N : ℕ) (L : Fin N → ℕ) (B : ℤ → ℤ) (M l_c : ℕ) (n : ℤ) : ℤ :=
  ∑ j : Fin N → Fin (M + 1),
    (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
      B (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ))

/-- Definitional unfolding of `commonCircuitSum`. -/
theorem commonCircuitSum_def (N : ℕ) (L : Fin N → ℕ) (B : ℤ → ℤ) (M l_c : ℕ) :
    commonCircuitSum N L B M l_c = fun n ↦
      ∑ j : Fin N → Fin (M + 1),
        (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
          B (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ)) := by rfl

/-- Applied unfolding of `commonCircuitSum`. -/
@[simp]
theorem commonCircuitSum_apply (N : ℕ) (L : Fin N → ℕ) (B : ℤ → ℤ) (M l_c : ℕ) (n : ℤ) :
    commonCircuitSum N L B M l_c n =
      ∑ j : Fin N → Fin (M + 1),
        (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
          B (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ)) := by rfl

/-- Finite truncated common-circuit multinomial sum for the 2-parameter recurrence `(2b)`:
`∑ j, multinomial j * Bk (n - l_c - ∑ r, j r * L r) (k - k_c - ∑ r, j r * K r)`.
When `∀ r, 1 ≤ L r`, `∀ m k', m < 0 → Bk m k' = 0`, and `n ≤ M`, all higher indices `j_r > M`
vanish regardless of `K` or `k`. -/
def commonCircuitKSum (N : ℕ) (L K : Fin N → ℕ) (Bk : ℤ → ℤ → ℤ)
    (M l_c k_c : ℕ) (n k : ℤ) : ℤ :=
  ∑ j : Fin N → Fin (M + 1),
    (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
      Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ))
        (k - (k_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (K r : ℤ))

/-- Definitional unfolding of `commonCircuitKSum`. -/
theorem commonCircuitKSum_def (N : ℕ) (L K : Fin N → ℕ) (Bk : ℤ → ℤ → ℤ) (M l_c k_c : ℕ) :
    commonCircuitKSum N L K Bk M l_c k_c = fun n k ↦
      ∑ j : Fin N → Fin (M + 1),
        (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
          Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ))
            (k - (k_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (K r : ℤ)) := by rfl

/-- Applied unfolding of `commonCircuitKSum`. -/
@[simp]
theorem commonCircuitKSum_apply (N : ℕ) (L K : Fin N → ℕ) (Bk : ℤ → ℤ → ℤ)
    (M l_c k_c : ℕ) (n k : ℤ) :
    commonCircuitKSum N L K Bk M l_c k_c n k =
      ∑ j : Fin N → Fin (M + 1),
        (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
          Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ))
            (k - (k_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (K r : ℤ)) := by rfl

/-- Expressing the 1-parameter `commonCircuitSum` as an instance of `commonCircuitKSum`. -/
theorem commonCircuitSum_eq_commonCircuitKSum (N : ℕ) (L : Fin N → ℕ) (B : ℤ → ℤ)
    (M l_c k_c : ℕ) (n k : ℤ) :
    commonCircuitSum N L B M l_c n =
      commonCircuitKSum N L (fun _ ↦ 0) (fun m _ ↦ B m) M l_c k_c n k := by
  rfl

private lemma single_le_sum_nat_mul {N : ℕ} (L : Fin N → ℕ)
    (f : Fin N → ℕ) (r : Fin N) :
    ((f r : ℕ) : ℤ) * (L r : ℤ) ≤ ∑ s : Fin N, ((f s : ℕ) : ℤ) * (L s : ℤ) :=
  Finset.single_le_sum
    (fun s _ ↦ mul_nonneg (Int.natCast_nonneg (f s)) (Int.natCast_nonneg (L s)))
    (Finset.mem_univ r)

private lemma sub_lt_zero_of_lt {N : ℕ} {L : Fin N → ℕ} (hL : ∀ r, 1 ≤ L r)
    {M l_c : ℕ} {n : ℤ} (hn : n ≤ (M : ℤ)) (f : Fin N → ℕ) {r : Fin N}
    (hr : M < f r) :
    n - (l_c : ℤ) - ∑ s : Fin N, ((f s : ℕ) : ℤ) * (L s : ℤ) < 0 := by
  have hsingle := single_le_sum_nat_mul L f r
  have hLr : (1 : ℤ) ≤ (L r : ℤ) := by exact_mod_cast hL r
  have hfr : (M : ℤ) + 1 ≤ (f r : ℤ) := by exact_mod_cast hr
  have hmul : (M : ℤ) + 1 ≤ ((f r : ℕ) : ℤ) * (L r : ℤ) := by nlinarith
  omega

private lemma sub_sub_lt_zero_of_le {N : ℕ} {L : Fin N → ℕ} (hL : ∀ r, 1 ≤ L r)
    {M l_c : ℕ} {n : ℤ} (hn : n ≤ (M : ℤ)) (f : Fin N → ℕ) {r : Fin N}
    (hr : M ≤ f r) :
    n - (L r : ℤ) - (l_c : ℤ) - ∑ s : Fin N, ((f s : ℕ) : ℤ) * (L s : ℤ) < 0 := by
  have hsingle := single_le_sum_nat_mul L f r
  have hLr : (1 : ℤ) ≤ (L r : ℤ) := by exact_mod_cast hL r
  have hfr : (M : ℤ) ≤ (f r : ℤ) := by exact_mod_cast hr
  have hmul : (M : ℤ) ≤ ((f r : ℕ) : ℤ) * (L r : ℤ) := by nlinarith
  omega

/-- Truncation-bound stability of `commonCircuitKSum` under increasing `M`: whenever `M₁ ≤ M₂`
and `n ≤ M₁`, `commonCircuitKSum` is unchanged by replacing `M₁` with `M₂`. -/
theorem commonCircuitKSum_eq_of_le {N : ℕ} {L K : Fin N → ℕ} {Bk : ℤ → ℤ → ℤ}
    (hL : ∀ r, 1 ≤ L r) (hBk : ∀ m k', m < 0 → Bk m k' = 0)
    {M₁ M₂ l_c k_c : ℕ} (hM : M₁ ≤ M₂) {n k : ℤ} (hn : n ≤ (M₁ : ℤ)) :
    commonCircuitKSum N L K Bk M₁ l_c k_c n k = commonCircuitKSum N L K Bk M₂ l_c k_c n k := by
  rw [commonCircuitKSum_apply, commonCircuitKSum_apply]
  let S : Finset (Fin N → Fin (M₂ + 1)) :=
    Finset.univ.filter (fun j ↦ ∀ r : Fin N, (j r : ℕ) ≤ M₁)
  have hsub : ∑ j ∈ S,
      (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
        Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ))
          (k - (k_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (K r : ℤ)) =
      ∑ j : Fin N → Fin (M₂ + 1),
        (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
          Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ))
            (k - (k_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (K r : ℤ)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hjS
    rcases hjS with ⟨r, hr⟩
    rw [hBk _ _ (sub_lt_zero_of_lt hL hn (fun s ↦ (j s : ℕ)) hr), mul_zero]
  rw [← hsub]
  refine Finset.sum_bij (fun j _ r ↦ Fin.castLE (Nat.add_le_add_right hM 1) (j r))
    ?_ ?_ ?_ ?_
  · intro j _
    simp only [S, Finset.mem_filter, Finset.mem_univ, Fin.val_castLE, true_and]
    intro r
    exact Nat.lt_succ_iff.mp (j r).2
  · intro j₁ _ j₂ _ hEq
    funext r
    have hv := congrArg Fin.val (congrFun hEq r)
    simp only [Fin.val_castLE] at hv
    exact Fin.ext hv
  · intro j' hj'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    refine ⟨fun r ↦ ⟨(j' r : ℕ), Nat.lt_succ_of_le (hj' r)⟩, Finset.mem_univ _, ?_⟩
    funext r
    exact Fin.ext rfl
  · intro j _
    simp only [Fin.val_castLE]

/-- Truncation-bound stability of `commonCircuitKSum` for any two bounds `M₁, M₂ ≥ n`. -/
theorem commonCircuitKSum_eq_of_le_of_le {N : ℕ} {L K : Fin N → ℕ} {Bk : ℤ → ℤ → ℤ}
    (hL : ∀ r, 1 ≤ L r) (hBk : ∀ m k', m < 0 → Bk m k' = 0)
    {M₁ M₂ l_c k_c : ℕ} {n k : ℤ} (hn₁ : n ≤ (M₁ : ℤ)) (hn₂ : n ≤ (M₂ : ℤ)) :
    commonCircuitKSum N L K Bk M₁ l_c k_c n k = commonCircuitKSum N L K Bk M₂ l_c k_c n k := by
  rcases le_total M₁ M₂ with h12 | h21
  · exact commonCircuitKSum_eq_of_le hL hBk h12 hn₁
  · exact (commonCircuitKSum_eq_of_le hL hBk h21 hn₂).symm

/-- Truncation-bound stability of `commonCircuitSum` under increasing `M`. -/
theorem commonCircuitSum_eq_of_le {N : ℕ} {L : Fin N → ℕ} {B : ℤ → ℤ}
    (hL : ∀ r, 1 ≤ L r) (hB : ∀ m, m < 0 → B m = 0)
    {M₁ M₂ l_c : ℕ} (hM : M₁ ≤ M₂) {n : ℤ} (hn : n ≤ (M₁ : ℤ)) :
    commonCircuitSum N L B M₁ l_c n = commonCircuitSum N L B M₂ l_c n := by
  simp only [commonCircuitSum_eq_commonCircuitKSum (k_c := 0) (k := 0)]
  exact commonCircuitKSum_eq_of_le hL (fun m _ hm ↦ hB m hm) hM hn

/-- Truncation-bound stability of `commonCircuitSum` for any two bounds `M₁, M₂ ≥ n`. -/
theorem commonCircuitSum_eq_of_le_of_le {N : ℕ} {L : Fin N → ℕ} {B : ℤ → ℤ}
    (hL : ∀ r, 1 ≤ L r) (hB : ∀ m, m < 0 → B m = 0)
    {M₁ M₂ l_c : ℕ} {n : ℤ} (hn₁ : n ≤ (M₁ : ℤ)) (hn₂ : n ≤ (M₂ : ℤ)) :
    commonCircuitSum N L B M₁ l_c n = commonCircuitSum N L B M₂ l_c n := by
  simp only [commonCircuitSum_eq_commonCircuitKSum (k_c := 0) (k := 0)]
  exact commonCircuitKSum_eq_of_le_of_le hL (fun m _ hm ↦ hB m hm) hn₁ hn₂

private lemma sum_shift_update_eq {N : ℕ} (A : Fin N → ℕ) (j : Fin N → ℕ)
    {r : Fin N} (hr : 0 < j r) :
    ∑ s : Fin N, ((j s : ℕ) : ℤ) * (A s : ℤ) =
      (A r : ℤ) + ∑ s : Fin N, ((Function.update j r (j r - 1) s : ℕ) : ℤ) * (A s : ℤ) := by
  have hr_univ : r ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ r
  rw [← Finset.add_sum_erase _ _ hr_univ]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin N))
    (fun s ↦ ((Function.update j r (j r - 1) s : ℕ) : ℤ) * (A s : ℤ)) hr_univ]
  rw [Function.update_self]
  have hcongr :
      ∑ s ∈ (Finset.univ : Finset (Fin N)).erase r, ((j s : ℕ) : ℤ) * (A s : ℤ) =
        ∑ s ∈ (Finset.univ : Finset (Fin N)).erase r,
          ((Function.update j r (j r - 1) s : ℕ) : ℤ) * (A s : ℤ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [hcongr]
  have hjr : ((j r : ℕ) : ℤ) = 1 + ((j r - 1 : ℕ) : ℤ) := by omega
  rw [hjr]
  ring

private lemma commonCircuitKSum_shift_branch {N : ℕ} {L K : Fin N → ℕ} {Bk : ℤ → ℤ → ℤ}
    (hL : ∀ r, 1 ≤ L r) (hBk : ∀ m k', m < 0 → Bk m k' = 0)
    (M l_c k_c : ℕ) {n k : ℤ} (hn : n ≤ (M : ℤ)) (r : Fin N) :
    (∑ j : Fin N → Fin (M + 1),
      if 0 < (j r : ℕ) then
        (Nat.multinomial Finset.univ
            (Function.update (fun s ↦ (j s : ℕ)) r ((j r : ℕ) - 1)) : ℤ) *
          Bk (n - (l_c : ℤ) - ∑ s : Fin N, ((j s : ℕ) : ℤ) * (L s : ℤ))
            (k - (k_c : ℤ) - ∑ s : Fin N, ((j s : ℕ) : ℤ) * (K s : ℤ))
      else 0) =
      commonCircuitKSum N L K Bk M l_c k_c (n - (L r : ℤ)) (k - (K r : ℤ)) := by
  rw [← Finset.sum_filter, commonCircuitKSum_apply]
  let T : Finset (Fin N → Fin (M + 1)) := Finset.univ.filter (fun j' ↦ (j' r : ℕ) < M)
  have hT :
      ∑ j' ∈ T,
        (Nat.multinomial Finset.univ (fun s ↦ (j' s : ℕ)) : ℤ) *
          Bk (n - (L r : ℤ) - (l_c : ℤ) - ∑ s : Fin N, ((j' s : ℕ) : ℤ) * (L s : ℤ))
            (k - (K r : ℤ) - (k_c : ℤ) - ∑ s : Fin N, ((j' s : ℕ) : ℤ) * (K s : ℤ)) =
      ∑ j' : Fin N → Fin (M + 1),
        (Nat.multinomial Finset.univ (fun s ↦ (j' s : ℕ)) : ℤ) *
          Bk (n - (L r : ℤ) - (l_c : ℤ) - ∑ s : Fin N, ((j' s : ℕ) : ℤ) * (L s : ℤ))
            (k - (K r : ℤ) - (k_c : ℤ) - ∑ s : Fin N, ((j' s : ℕ) : ℤ) * (K s : ℤ)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j' _ hj' ↦ ?_
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj'
    rw [hBk _ _ (sub_sub_lt_zero_of_le hL hn (fun s ↦ (j' s : ℕ)) hj'), mul_zero]
  rw [← hT]
  refine Finset.sum_bij
    (fun j hj ↦ Function.update j r ⟨(j r : ℕ) - 1, by
      have hlt := (j r).2
      have hpos : 0 < (j r : ℕ) := (Finset.mem_filter.mp hj).2
      omega⟩)
    ?_ ?_ ?_ ?_
  · intro j hj
    have hlt := (j r).2
    have hpos : 0 < (j r : ℕ) := (Finset.mem_filter.mp hj).2
    simp only [T, Finset.mem_filter, Finset.mem_univ, Function.update_self, true_and]
    omega
  · intro j₁ hj₁ j₂ hj₂ hEq
    have hpos₁ : 0 < (j₁ r : ℕ) := (Finset.mem_filter.mp hj₁).2
    have hpos₂ : 0 < (j₂ r : ℕ) := (Finset.mem_filter.mp hj₂).2
    funext s
    by_cases hs : s = r
    · subst hs
      have hv := congrArg Fin.val (congrFun hEq s)
      simp only [Function.update_self] at hv
      exact Fin.ext (by omega)
    · have hfv := congrFun hEq s
      simpa [Function.update_of_ne hs] using hfv
  · intro j' hj'
    have hlt : (j' r : ℕ) < M := (Finset.mem_filter.mp hj').2
    refine ⟨Function.update j' r ⟨(j' r : ℕ) + 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, Function.update_self, true_and]
      omega
    · funext s
      by_cases hs : s = r
      · subst hs
        apply Fin.ext
        simp only [Function.update_self]
        omega
      · simp only [Function.update_of_ne hs]
  · intro j hj
    have hpos : 0 < (j r : ℕ) := (Finset.mem_filter.mp hj).2
    have hval : ∀ s : Fin N,
        ((Function.update j r ⟨(j r : ℕ) - 1, by
          have hlt := (j r).2; omega⟩ s : Fin (M + 1)) : ℕ) =
          Function.update (fun s ↦ (j s : ℕ)) r ((j r : ℕ) - 1) s := by
      intro s
      by_cases hs : s = r
      · subst hs; simp only [Function.update_self]
      · simp only [Function.update_of_ne hs]
    have hmult :
        Nat.multinomial Finset.univ
            (Function.update (fun s ↦ (j s : ℕ)) r ((j r : ℕ) - 1)) =
          Nat.multinomial Finset.univ (fun s ↦
            ((Function.update j r ⟨(j r : ℕ) - 1, by
              have hlt := (j r).2; omega⟩ s : Fin (M + 1)) : ℕ)) :=
      Nat.multinomial_congr fun s _ ↦ (hval s).symm
    have hLsum := sum_shift_update_eq L (fun s ↦ (j s : ℕ)) hpos
    have hKsum := sum_shift_update_eq K (fun s ↦ (j s : ℕ)) hpos
    have hLsum' :
        ∑ s : Fin N, ((Function.update (fun s ↦ (j s : ℕ)) r ((j r : ℕ) - 1) s : ℕ) : ℤ) *
            (L s : ℤ) =
          ∑ s : Fin N,
            ((Function.update j r ⟨(j r : ℕ) - 1, by
              have hlt := (j r).2; omega⟩ s : Fin (M + 1)) : ℤ) * (L s : ℤ) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hval s]
    have hKsum' :
        ∑ s : Fin N, ((Function.update (fun s ↦ (j s : ℕ)) r ((j r : ℕ) - 1) s : ℕ) : ℤ) *
            (K s : ℤ) =
          ∑ s : Fin N,
            ((Function.update j r ⟨(j r : ℕ) - 1, by
              have hlt := (j r).2; omega⟩ s : Fin (M + 1)) : ℤ) * (K s : ℤ) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hval s]
    rw [hmult, hLsum, hKsum, hLsum', hKsum']
    congr 2 <;> ring

/-- Core 2-parameter telescoping identity: whenever `∀ r, 1 ≤ L r`, `∀ m k', m < 0 → Bk m k' = 0`,
and `n ≤ M`, `commonCircuitKSum N L K Bk M l_c k_c n k` equals
`Bk (n - l_c) (k - k_c) + ∑ r, commonCircuitKSum N L K Bk M l_c k_c (n - L r) (k - K r)`. -/
theorem commonCircuitKSum_eq_add_sum {N : ℕ} {L K : Fin N → ℕ} {Bk : ℤ → ℤ → ℤ}
    (hL : ∀ r, 1 ≤ L r) (hBk : ∀ m k', m < 0 → Bk m k' = 0)
    {M l_c k_c : ℕ} {n k : ℤ} (hn : n ≤ (M : ℤ)) :
    commonCircuitKSum N L K Bk M l_c k_c n k =
      Bk (n - (l_c : ℤ)) (k - (k_c : ℤ)) +
        ∑ r : Fin N, commonCircuitKSum N L K Bk M l_c k_c (n - (L r : ℤ)) (k - (K r : ℤ)) := by
  rw [commonCircuitKSum_apply]
  have h0_mem : (0 : Fin N → Fin (M + 1)) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ _ h0_mem]
  have h0_term :
      (Nat.multinomial Finset.univ (fun r ↦ ((0 : Fin N → Fin (M + 1)) r : ℕ)) : ℤ) *
          Bk (n - (l_c : ℤ) - ∑ r : Fin N, (((0 : Fin N → Fin (M + 1)) r : ℕ) : ℤ) * (L r : ℤ))
            (k - (k_c : ℤ) - ∑ r : Fin N, (((0 : Fin N → Fin (M + 1)) r : ℕ) : ℤ) * (K r : ℤ)) =
        Bk (n - (l_c : ℤ)) (k - (k_c : ℤ)) := by
    have hz : (fun r ↦ ((0 : Fin N → Fin (M + 1)) r : ℕ)) = fun _ ↦ 0 := rfl
    rw [hz, multinomial_const_zero]
    simp
  rw [h0_term]
  congr 1
  have herase :
      (∑ j ∈ (Finset.univ : Finset (Fin N → Fin (M + 1))).erase 0,
        (Nat.multinomial Finset.univ (fun r ↦ (j r : ℕ)) : ℤ) *
          Bk (n - (l_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (L r : ℤ))
            (k - (k_c : ℤ) - ∑ r : Fin N, ((j r : ℕ) : ℤ) * (K r : ℤ))) =
      ∑ j ∈ (Finset.univ : Finset (Fin N → Fin (M + 1))).erase 0,
        ∑ r : Fin N,
          if 0 < (j r : ℕ) then
            (Nat.multinomial Finset.univ
                (Function.update (fun s ↦ (j s : ℕ)) r ((j r : ℕ) - 1)) : ℤ) *
              Bk (n - (l_c : ℤ) - ∑ s : Fin N, ((j s : ℕ) : ℤ) * (L s : ℤ))
                (k - (k_c : ℤ) - ∑ s : Fin N, ((j s : ℕ) : ℤ) * (K s : ℤ))
          else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hex : ∃ r : Fin N, 0 < (j r : ℕ) := by
      by_contra hno
      push Not at hno
      apply hjne
      funext r
      exact Fin.ext (Nat.eq_zero_of_le_zero (hno r))
    rcases hex with ⟨r₀, hr₀⟩
    have hpos : 0 < ∑ r : Fin N, (j r : ℕ) :=
      lt_of_lt_of_le hr₀
        (Finset.single_le_sum (f := fun r ↦ (j r : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ r₀))
    rw [multinomial_eq_sum_ite_update Finset.univ (fun r ↦ (j r : ℕ)) hpos,
      Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  have hall :
      (∑ j ∈ (Finset.univ : Finset (Fin N → Fin (M + 1))).erase 0,
        ∑ r : Fin N,
          if 0 < (j r : ℕ) then
            (Nat.multinomial Finset.univ
                (Function.update (fun s ↦ (j s : ℕ)) r ((j r : ℕ) - 1)) : ℤ) *
              Bk (n - (l_c : ℤ) - ∑ s : Fin N, ((j s : ℕ) : ℤ) * (L s : ℤ))
                (k - (k_c : ℤ) - ∑ s : Fin N, ((j s : ℕ) : ℤ) * (K s : ℤ))
          else 0) =
      ∑ j : Fin N → Fin (M + 1),
        ∑ r : Fin N,
          if 0 < (j r : ℕ) then
            (Nat.multinomial Finset.univ
                (Function.update (fun s ↦ (j s : ℕ)) r ((j r : ℕ) - 1)) : ℤ) *
              Bk (n - (l_c : ℤ) - ∑ s : Fin N, ((j s : ℕ) : ℤ) * (L s : ℤ))
                (k - (k_c : ℤ) - ∑ s : Fin N, ((j s : ℕ) : ℤ) * (K s : ℤ))
          else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ h0_mem]
    have hz :
        (∑ r : Fin N,
          if 0 < (((0 : Fin N → Fin (M + 1)) r : Fin (M + 1)) : ℕ) then
            (Nat.multinomial Finset.univ
                (Function.update (fun s ↦ (((0 : Fin N → Fin (M + 1)) s : Fin (M + 1)) : ℕ))
                  r (((0 : Fin N → Fin (M + 1)) r : ℕ) - 1)) : ℤ) *
              Bk (n - (l_c : ℤ) -
                  ∑ s : Fin N, (((0 : Fin N → Fin (M + 1)) s : ℕ) : ℤ) * (L s : ℤ))
                (k - (k_c : ℤ) -
                  ∑ s : Fin N, (((0 : Fin N → Fin (M + 1)) s : ℕ) : ℤ) * (K s : ℤ))
          else 0) = 0 := by
      simp
    rw [hz, zero_add]
  rw [herase, hall, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact commonCircuitKSum_shift_branch hL hBk M l_c k_c hn r

/-- Core 1-parameter telescoping identity: whenever `∀ r, 1 ≤ L r`, `∀ m < 0, B m = 0`,
and `n ≤ M`,
`commonCircuitSum N L B M l_c n = B (n - l_c) + ∑ r, commonCircuitSum N L B M l_c (n - L r)`. -/
theorem commonCircuitSum_eq_add_sum {N : ℕ} {L : Fin N → ℕ} {B : ℤ → ℤ}
    (hL : ∀ r, 1 ≤ L r) (hB : ∀ m, m < 0 → B m = 0)
    {M l_c : ℕ} {n : ℤ} (hn : n ≤ (M : ℤ)) :
    commonCircuitSum N L B M l_c n =
      B (n - (l_c : ℤ)) + ∑ r : Fin N, commonCircuitSum N L B M l_c (n - (L r : ℤ)) := by
  simp only [commonCircuitSum_eq_commonCircuitKSum (k_c := 0) (k := 0)]
  exact commonCircuitKSum_eq_add_sum hL (fun m _ hm ↦ hB m hm) hn

/-- Telescoping identity on finite `j`-sums at canonical truncation bounds `n.toNat` and
`(n - L r).toNat`. -/
theorem commonNode_sum_multinomial_identity {N : ℕ} {L : Fin N → ℕ} {B : ℤ → ℤ}
    (hL : ∀ r, 1 ≤ L r) (hB : ∀ m, m < 0 → B m = 0) (l_c : ℕ) (n : ℤ) :
    commonCircuitSum N L B n.toNat l_c n =
      B (n - (l_c : ℤ)) +
        ∑ r : Fin N, commonCircuitSum N L B (n - (L r : ℤ)).toNat l_c (n - (L r : ℤ)) := by
  rw [commonCircuitSum_eq_add_sum hL hB (by omega : n ≤ (n.toNat : ℤ))]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact commonCircuitSum_eq_of_le_of_le hL hB
    (by omega : n - (L r : ℤ) ≤ (n.toNat : ℤ))
    (by omega : n - (L r : ℤ) ≤ ((n - (L r : ℤ)).toNat : ℤ))

end CommonCircuitSums

/-! ### Theorem 4.3 Algebraic Reduction (`T:CN`) -/

section CommonNodeReduction

private lemma sum_finset_list_map {α ι : Type*} (s : Finset ι) (xs : List α) (f : α → ι → ℤ) :
    ∑ r ∈ s, (xs.map fun x ↦ f x r).sum = (xs.map fun x ↦ ∑ r ∈ s, f x r).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma list_map_add_sum {α : Type*} (xs : List α) (f g : α → ℤ) :
    (xs.map fun x ↦ f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_sub_sum {α : Type*} (xs : List α) (f g : α → ℤ) :
    (xs.map fun x ↦ f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma commonNode_recurrence_aux {N : ℕ} {L K : Fin N → ℕ}
    (hL : ∀ r, 1 ≤ L r) (outer common : List (ℕ × ℕ)) {Bk delta : ℤ → ℤ → ℤ}
    (hBk_neg : ∀ n k, n < 0 → Bk n k = 0)
    (hBk_rec : ∀ n k : ℤ, Bk n k =
      delta n k +
        (outer.map fun oc ↦ Bk (n - (oc.1 : ℤ)) (k - (oc.2 : ℤ))).sum +
        (common.map fun cc ↦ commonCircuitKSum N L K Bk n.toNat cc.1 cc.2 n k).sum)
    (n k : ℤ) :
    Bk n k =
      delta n k +
        ∑ r : Fin N,
          (Bk (n - (L r : ℤ)) (k - (K r : ℤ)) - delta (n - (L r : ℤ)) (k - (K r : ℤ))) +
        (outer.map fun oc ↦
          Bk (n - (oc.1 : ℤ)) (k - (oc.2 : ℤ)) -
            ∑ r : Fin N, Bk (n - (oc.1 : ℤ) - (L r : ℤ)) (k - (oc.2 : ℤ) - (K r : ℤ))).sum +
        (common.map fun cc ↦ Bk (n - (cc.1 : ℤ)) (k - (cc.2 : ℤ))).sum := by
  have hn := hBk_rec n k
  have hshift :
      ∑ r : Fin N, Bk (n - (L r : ℤ)) (k - (K r : ℤ)) =
        ∑ r : Fin N, delta (n - (L r : ℤ)) (k - (K r : ℤ)) +
          (outer.map fun oc ↦
            ∑ r : Fin N, Bk (n - (oc.1 : ℤ) - (L r : ℤ)) (k - (oc.2 : ℤ) - (K r : ℤ))).sum +
          (common.map fun cc ↦
            ∑ r : Fin N, commonCircuitKSum N L K Bk n.toNat cc.1 cc.2
              (n - (L r : ℤ)) (k - (K r : ℤ))).sum := by
    have hstep :
        ∑ r : Fin N, Bk (n - (L r : ℤ)) (k - (K r : ℤ)) =
          ∑ r : Fin N,
            (delta (n - (L r : ℤ)) (k - (K r : ℤ)) +
              (outer.map fun oc ↦
                Bk (n - (L r : ℤ) - (oc.1 : ℤ)) (k - (K r : ℤ) - (oc.2 : ℤ))).sum +
              (common.map fun cc ↦
                commonCircuitKSum N L K Bk (n - (L r : ℤ)).toNat cc.1 cc.2
                  (n - (L r : ℤ)) (k - (K r : ℤ))).sum) :=
      Finset.sum_congr rfl fun r _ ↦ hBk_rec (n - (L r : ℤ)) (k - (K r : ℤ))
    rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have houter :
        ∑ r : Fin N, (outer.map fun oc ↦
            Bk (n - (L r : ℤ) - (oc.1 : ℤ)) (k - (K r : ℤ) - (oc.2 : ℤ))).sum =
          (outer.map fun oc ↦
            ∑ r : Fin N, Bk (n - (oc.1 : ℤ) - (L r : ℤ)) (k - (oc.2 : ℤ) - (K r : ℤ))).sum := by
      rw [sum_finset_list_map]
      congr 1
      refine List.map_congr_left fun oc _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sub_right_comm n (L r : ℤ) (oc.1 : ℤ), sub_right_comm k (K r : ℤ) (oc.2 : ℤ)]
    have hcommon :
        ∑ r : Fin N, (common.map fun cc ↦
            commonCircuitKSum N L K Bk (n - (L r : ℤ)).toNat cc.1 cc.2
              (n - (L r : ℤ)) (k - (K r : ℤ))).sum =
          (common.map fun cc ↦
            ∑ r : Fin N, commonCircuitKSum N L K Bk n.toNat cc.1 cc.2
              (n - (L r : ℤ)) (k - (K r : ℤ))).sum := by
      rw [sum_finset_list_map]
      congr 1
      refine List.map_congr_left fun cc _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      exact commonCircuitKSum_eq_of_le_of_le hL hBk_neg
        (by omega : n - (L r : ℤ) ≤ ((n - (L r : ℤ)).toNat : ℤ))
        (by omega : n - (L r : ℤ) ≤ (n.toNat : ℤ))
    rw [houter, hcommon]
  have hcommon_tele :
      (common.map fun cc ↦ commonCircuitKSum N L K Bk n.toNat cc.1 cc.2 n k).sum =
        (common.map fun cc ↦ Bk (n - (cc.1 : ℤ)) (k - (cc.2 : ℤ))).sum +
          (common.map fun cc ↦
            ∑ r : Fin N, commonCircuitKSum N L K Bk n.toNat cc.1 cc.2
              (n - (L r : ℤ)) (k - (K r : ℤ))).sum := by
    have hmap :
        (common.map fun cc ↦ commonCircuitKSum N L K Bk n.toNat cc.1 cc.2 n k) =
          common.map fun cc ↦
            Bk (n - (cc.1 : ℤ)) (k - (cc.2 : ℤ)) +
              ∑ r : Fin N, commonCircuitKSum N L K Bk n.toNat cc.1 cc.2
                (n - (L r : ℤ)) (k - (K r : ℤ)) :=
      List.map_congr_left fun cc _ ↦
        commonCircuitKSum_eq_add_sum hL hBk_neg (by omega : n ≤ (n.toNat : ℤ))
    rw [hmap]
    exact list_map_add_sum common _ _
  have hdelta_sub :
      ∑ r : Fin N,
          (Bk (n - (L r : ℤ)) (k - (K r : ℤ)) - delta (n - (L r : ℤ)) (k - (K r : ℤ))) =
        ∑ r : Fin N, Bk (n - (L r : ℤ)) (k - (K r : ℤ)) -
          ∑ r : Fin N, delta (n - (L r : ℤ)) (k - (K r : ℤ)) :=
    Finset.sum_sub_distrib _ _
  have houter_sub :
      (outer.map fun oc ↦
        Bk (n - (oc.1 : ℤ)) (k - (oc.2 : ℤ)) -
          ∑ r : Fin N, Bk (n - (oc.1 : ℤ) - (L r : ℤ)) (k - (oc.2 : ℤ) - (K r : ℤ))).sum =
        (outer.map fun oc ↦ Bk (n - (oc.1 : ℤ)) (k - (oc.2 : ℤ))).sum -
          (outer.map fun oc ↦
            ∑ r : Fin N, Bk (n - (oc.1 : ℤ) - (L r : ℤ)) (k - (oc.2 : ℤ) - (K r : ℤ))).sum :=
    list_map_sub_sum outer _ _
  linarith

/-- Theorem 4.3 (`T:CN`), Equation `(1a)` (`e:CNBn`): algebraic reduction of the 1-parameter
common-node conditioning recurrence `(2a)` to the finite-sum recurrence `(1a)`. -/
theorem commonNode_recurrence_of_cond_B {N : ℕ} {L : Fin N → ℕ}
    (hL : ∀ r, 1 ≤ L r) (outer common : List (ℕ × ℕ)) {B : ℤ → ℤ}
    (hB_neg : ∀ n < 0, B n = 0)
    (hB_rec : ∀ n : ℤ, B n =
      (if n = 0 then (1 : ℤ) else 0) +
        (outer.map fun oc ↦ B (n - (oc.1 : ℤ))).sum +
        (common.map fun cc ↦ commonCircuitSum N L B n.toNat cc.1 n).sum)
    (n : ℤ) :
    B n =
      (if n = 0 then (1 : ℤ) else 0) +
        ∑ r : Fin N, (B (n - (L r : ℤ)) - (if n = (L r : ℤ) then (1 : ℤ) else 0)) +
        (outer.map fun oc ↦
          B (n - (oc.1 : ℤ)) - ∑ r : Fin N, B (n - (oc.1 : ℤ) - (L r : ℤ))).sum +
        (common.map fun cc ↦ B (n - (cc.1 : ℤ))).sum := by
  have haux := commonNode_recurrence_aux (K := fun _ ↦ 0) hL
    (outer.map fun oc ↦ (oc.1, 0)) (common.map fun cc ↦ (cc.1, 0))
    (Bk := fun m _ ↦ B m) (delta := fun m _ ↦ if m = 0 then (1 : ℤ) else 0)
    (fun m _ hm ↦ hB_neg m hm)
    (fun m _ ↦ by
      simpa [List.map_map, Function.comp_def, commonCircuitSum_eq_commonCircuitKSum]
        using hB_rec m)
    n 0
  have hdelta : ∀ r : Fin N,
      (if n - (L r : ℤ) = 0 then (1 : ℤ) else 0) = if n = (L r : ℤ) then (1 : ℤ) else 0 := by
    intro r
    simp only [sub_eq_zero]
  simpa [List.map_map, Function.comp_def, hdelta] using haux

/-- Theorem 4.3 (`T:CN`), Equation `(1b)` (`e:CNBnk`): algebraic reduction of the 2-parameter
common-node conditioning recurrence `(2b)` to the finite-sum recurrence `(1b)`. -/
theorem commonNode_recurrence_of_cond_Bk {N : ℕ} {L K : Fin N → ℕ}
    (hL : ∀ r, 1 ≤ L r) (outer common : List (ℕ × ℕ)) {Bk : ℤ → ℤ → ℤ}
    (hBk_neg : ∀ n k, n < 0 → Bk n k = 0)
    (hBk_rec : ∀ n k : ℤ, Bk n k =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) +
        (outer.map fun oc ↦ Bk (n - (oc.1 : ℤ)) (k - (oc.2 : ℤ))).sum +
        (common.map fun cc ↦ commonCircuitKSum N L K Bk n.toNat cc.1 cc.2 n k).sum)
    (n k : ℤ) :
    Bk n k =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) +
        ∑ r : Fin N,
          (Bk (n - (L r : ℤ)) (k - (K r : ℤ)) -
            (if n = (L r : ℤ) ∧ k = (K r : ℤ) then (1 : ℤ) else 0)) +
        (outer.map fun oc ↦
          Bk (n - (oc.1 : ℤ)) (k - (oc.2 : ℤ)) -
            ∑ r : Fin N, Bk (n - (oc.1 : ℤ) - (L r : ℤ)) (k - (oc.2 : ℤ) - (K r : ℤ))).sum +
        (common.map fun cc ↦ Bk (n - (cc.1 : ℤ)) (k - (cc.2 : ℤ))).sum := by
  have haux := commonNode_recurrence_aux hL outer common
    (Bk := Bk) (delta := fun m m' ↦ if m = 0 ∧ m' = 0 then (1 : ℤ) else 0)
    hBk_neg hBk_rec n k
  have hdelta : ∀ r : Fin N,
      (if n - (L r : ℤ) = 0 ∧ k - (K r : ℤ) = 0 then (1 : ℤ) else 0) =
        if n = (L r : ℤ) ∧ k = (K r : ℤ) then (1 : ℤ) else 0 := by
    intro r
    simp only [sub_eq_zero]
  simpa [hdelta] using haux

/-- `Fin`-indexed variant of `commonNode_recurrence_of_cond_B` (Equation `(1a)`). -/
theorem commonNode_recurrence_of_cond_B_fin {N No Nc : ℕ} {L : Fin N → ℕ}
    (hL : ∀ r, 1 ≤ L r) (outer : Fin No → ℕ × ℕ) (common : Fin Nc → ℕ × ℕ) {B : ℤ → ℤ}
    (hB_neg : ∀ n < 0, B n = 0)
    (hB_rec : ∀ n : ℤ, B n =
      (if n = 0 then (1 : ℤ) else 0) +
        (∑ i : Fin No, B (n - ((outer i).1 : ℤ))) +
        (∑ i : Fin Nc, commonCircuitSum N L B n.toNat (common i).1 n))
    (n : ℤ) :
    B n =
      (if n = 0 then (1 : ℤ) else 0) +
        ∑ r : Fin N, (B (n - (L r : ℤ)) - (if n = (L r : ℤ) then (1 : ℤ) else 0)) +
        (∑ i : Fin No,
          (B (n - ((outer i).1 : ℤ)) - ∑ r : Fin N, B (n - ((outer i).1 : ℤ) - (L r : ℤ)))) +
        ∑ i : Fin Nc, B (n - ((common i).1 : ℤ)) := by
  have hlist := commonNode_recurrence_of_cond_B hL (List.ofFn outer) (List.ofFn common)
    hB_neg (fun m ↦ by simpa [List.map_ofFn, List.sum_ofFn] using hB_rec m) n
  simpa [List.map_ofFn, List.sum_ofFn] using hlist

/-- `Fin`-indexed variant of `commonNode_recurrence_of_cond_Bk` (Equation `(1b)`). -/
theorem commonNode_recurrence_of_cond_Bk_fin {N No Nc : ℕ} {L K : Fin N → ℕ}
    (hL : ∀ r, 1 ≤ L r) (outer : Fin No → ℕ × ℕ) (common : Fin Nc → ℕ × ℕ) {Bk : ℤ → ℤ → ℤ}
    (hBk_neg : ∀ n k, n < 0 → Bk n k = 0)
    (hBk_rec : ∀ n k : ℤ, Bk n k =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) +
        (∑ i : Fin No, Bk (n - ((outer i).1 : ℤ)) (k - ((outer i).2 : ℤ))) +
        (∑ i : Fin Nc,
          commonCircuitKSum N L K Bk n.toNat (common i).1 (common i).2 n k))
    (n k : ℤ) :
    Bk n k =
      (if n = 0 ∧ k = 0 then (1 : ℤ) else 0) +
        ∑ r : Fin N,
          (Bk (n - (L r : ℤ)) (k - (K r : ℤ)) -
            (if n = (L r : ℤ) ∧ k = (K r : ℤ) then (1 : ℤ) else 0)) +
        (∑ i : Fin No,
          (Bk (n - ((outer i).1 : ℤ)) (k - ((outer i).2 : ℤ)) -
            ∑ r : Fin N,
              Bk (n - ((outer i).1 : ℤ) - (L r : ℤ)) (k - ((outer i).2 : ℤ) - (K r : ℤ)))) +
        ∑ i : Fin Nc, Bk (n - ((common i).1 : ℤ)) (k - ((common i).2 : ℤ)) := by
  have hlist := commonNode_recurrence_of_cond_Bk hL (List.ofFn outer) (List.ofFn common)
    hBk_neg (fun m m' ↦ by simpa [List.map_ofFn, List.sum_ofFn] using hBk_rec m m') n k
  simpa [List.map_ofFn, List.sum_ofFn] using hlist

end CommonNodeReduction

end Papers.arxiv_2210_08167
