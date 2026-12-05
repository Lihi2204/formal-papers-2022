module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2210_08543.HypergeometricExchangeability

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Prod.Lex.Basic

/-!
# Exact Chain Lattice-Word Formula and Poset Polynomial Lower Bound (`arXiv:2210.08543`)

Lean 4 formalization of the exact enumeration formula for lattice prefixes over a finite chain
`Fin r` and the resulting polynomial lower bound comparing the number of `k₀`-offset lattice
prefixes on an arbitrary finite poset `P` to all words of the same symbol counts, supporting
the combinatorial ballot/lattice-word estimates of A. M. Vershik, *One-dimensional central measures
on numberings of ordered sets* (`arXiv:2210.08543v1`), under standard Lean axioms.

## Main declarations

1. `card_latticePrefix_fin_eq`: exact hook/determinant formula for the number of zero-offset
   lattice prefixes over `Fin r` with monotone symbol counts `c : Fin r → ℕ`.
2. `card_wordsOfCount_le_poly_mul_card_offsetLatticePrefix`: polynomial lower bound comparing
   all words of count vector `c` over a finite poset `P` to `k₀`-offset lattice prefixes of the
   same count vector `c`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Polynomial

/-! ### 1. Lagrange interpolation identity for shifted nodal polynomials -/

section LagrangeIdentity

private theorem nodal_coeffs {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (Lagrange.nodal s a).Monic ∧
    (Lagrange.nodal s a).natDegree = s.card ∧
    (s.card ≥ 1 → (Lagrange.nodal s a).coeff (s.card - 1) = - ∑ i ∈ s, a i) ∧
    (s.card ≥ 2 → 2 * (Lagrange.nodal s a).coeff (s.card - 2) =
      (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, (a i) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Lagrange.nodal]
  | @insert x s hx ih =>
    rcases ih with ⟨hmon, hdeg, hc1, hc2⟩
    have hnod : Lagrange.nodal (insert x s) a = (X - C (a x)) * Lagrange.nodal s a := by
      simp [Lagrange.nodal, Finset.prod_insert hx]
    have hcard : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hx
    have hmon' : (Lagrange.nodal (insert x s) a).Monic := by
      rw [hnod]; exact (monic_X_sub_C _).mul hmon
    have hdeg' : (Lagrange.nodal (insert x s) a).natDegree = (insert x s).card := by
      rw [hnod, (monic_X_sub_C _).natDegree_mul hmon, natDegree_X_sub_C, hdeg, hcard, add_comm]
    have hcoeff_succ : ∀ k : ℕ,
        (Lagrange.nodal (insert x s) a).coeff (k + 1) =
          (Lagrange.nodal s a).coeff k - a x * (Lagrange.nodal s a).coeff (k + 1) := by
      intro k
      rw [hnod, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    have hcoeff_zero : (Lagrange.nodal (insert x s) a).coeff 0 =
        - a x * (Lagrange.nodal s a).coeff 0 := by
      rw [hnod, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul]; ring
    have hlead : (Lagrange.nodal s a).coeff s.card = 1 := by
      rw [← hdeg]; exact hmon.coeff_natDegree
    refine ⟨hmon', hdeg', ?_, ?_⟩
    · intro _
      rw [hcard, Nat.add_sub_cancel, Finset.sum_insert hx]
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · have hs : s = ∅ := Finset.card_eq_zero.mp h0
        subst hs
        rw [Finset.card_empty, hcoeff_zero]
        simp [Lagrange.nodal]
      · have hsucc : s.card = (s.card - 1) + 1 := by omega
        rw [hsucc, hcoeff_succ, ← hsucc, hlead, hc1 hpos]
        ring
    · intro h2
      rw [hcard] at h2 ⊢
      have hpos : 1 ≤ s.card := by omega
      rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
      · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1.symm
        have hsub : 1 + 1 - 2 = 0 := rfl
        rw [Finset.card_singleton, hsub, hcoeff_zero, Finset.sum_insert hx,
          Finset.sum_insert hx, Finset.sum_singleton, Finset.sum_singleton]
        have hy : (Lagrange.nodal {y} a).coeff 0 = - a y := by
          simpa using hc1 (by simp)
        rw [hy]
        ring
      · have hm2 : s.card ≥ 2 := hgt
        have hsub : s.card + 1 - 2 = (s.card - 2) + 1 := by omega
        have hsub1 : (s.card - 2) + 1 = s.card - 1 := by omega
        rw [hsub, hcoeff_succ, hsub1, Finset.sum_insert hx, Finset.sum_insert hx]
        have h1 := hc1 (by omega)
        have h2' := hc2 hm2
        rw [mul_sub, h2', h1]
        ring

private theorem lagrange_shift_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {v : ι → ℝ}
    (hvs : Set.InjOn v s) :
    ∑ i ∈ s, v i * (∏ j ∈ s.erase i, (v i - 1 - v j)) / (∏ j ∈ s.erase i, (v i - v j)) =
      (∑ i ∈ s, v i) - (s.card : ℝ) * ((s.card : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos s.card with h0 | hpos
  · have hs : s = ∅ := Finset.card_eq_zero.mp h0
    subst hs; simp
  · rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1.symm
      simp
    · set P := Lagrange.nodal s v
      set P1 := Lagrange.nodal s (fun i ↦ v i + 1)
      set m := s.card
      set Q : ℝ[X] := X * (P - P1) - C (m : ℝ) * P
      have hP := nodal_coeffs s v
      have hP1 := nodal_coeffs s (fun i ↦ v i + 1)
      have hP_lead : P.coeff m = 1 := by
        change (Lagrange.nodal s v).coeff s.card = 1
        rw [← hP.2.1]; exact hP.1.coeff_natDegree
      have hP1_lead : P1.coeff m = 1 := by
        change (Lagrange.nodal s (fun i ↦ v i + 1)).coeff s.card = 1
        rw [← hP1.2.1]; exact hP1.1.coeff_natDegree
      have hsum1 : ∑ i ∈ s, (v i + 1) = (∑ i ∈ s, v i) + (m : ℝ) := by
        simp [Finset.sum_add_distrib, m]
      have hsum2 : ∑ i ∈ s, (v i + 1) ^ 2 =
          (∑ i ∈ s, (v i) ^ 2) + 2 * (∑ i ∈ s, v i) + (m : ℝ) := by
        calc ∑ i ∈ s, (v i + 1) ^ 2
            = ∑ i ∈ s, ((v i) ^ 2 + 2 * v i + 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i ∈ s, (v i) ^ 2) + 2 * (∑ i ∈ s, v i) + (m : ℝ) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum, m]
      have hQ_coeff : ∀ k : ℕ, m ≤ k → Q.coeff k = 0 := by
        intro k hk
        have hk1 : k = (k - 1) + 1 := by omega
        rw [hk1]
        simp only [Q, coeff_sub, coeff_X_mul, coeff_C_mul]
        rcases eq_or_lt_of_le hk with rfl | hlt
        · rw [← hk1, hP_lead, hP.2.2.1 hpos, hP1.2.2.1 hpos, hsum1]
          ring
        · have hP0 : P.coeff ((k - 1) + 1) = 0 :=
            coeff_eq_zero_of_natDegree_lt (by rw [hP.2.1]; omega)
          have hsub_ge : m ≤ k - 1 := by omega
          rcases eq_or_lt_of_le hsub_ge with heq | hgt'
          · have hk1' : k - 1 = m := heq.symm
            rw [hP0, hk1', hP_lead, hP1_lead]
            ring
          · have hP' : P.coeff (k - 1) = 0 :=
              coeff_eq_zero_of_natDegree_lt (by rw [hP.2.1]; omega)
            have hP1' : P1.coeff (k - 1) = 0 :=
              coeff_eq_zero_of_natDegree_lt (by rw [hP1.2.1]; omega)
            rw [hP', hP1', hP0]; ring
      have hQ_deg : Q.degree < (m : ℕ) := by
        by_cases hQ0 : Q = 0
        · rw [hQ0, degree_zero]; exact WithBot.bot_lt_coe m
        · rw [degree_eq_natDegree hQ0, Nat.cast_lt]
          by_contra hge
          push Not at hge
          exact leadingCoeff_ne_zero.mpr hQ0 (by rw [leadingCoeff]; exact hQ_coeff _ hge)
      have hQ_top : Q.coeff (m - 1) = (∑ i ∈ s, v i) - (m : ℝ) * ((m : ℝ) - 1) / 2 := by
        have hm1 : m - 1 = (m - 2) + 1 := by omega
        have hstep : Q.coeff (m - 1) =
            (P.coeff (m - 2) - P1.coeff (m - 2)) - (m : ℝ) * P.coeff (m - 1) := by
          simp only [Q, coeff_sub, coeff_C_mul]
          rw [hm1, coeff_X_mul, coeff_sub, ← hm1]
        have hPc1 : P.coeff (m - 1) = - ∑ i ∈ s, v i := hP.2.2.1 hpos
        have hPc2 : 2 * P.coeff (m - 2) = (∑ i ∈ s, v i) ^ 2 - ∑ i ∈ s, (v i) ^ 2 := hP.2.2.2 hgt
        have hP1c2 : 2 * P1.coeff (m - 2) =
            (∑ i ∈ s, (v i + 1)) ^ 2 - ∑ i ∈ s, (v i + 1) ^ 2 := hP1.2.2.2 hgt
        rw [hsum1, hsum2] at hP1c2
        have hsum_sq : (∑ i ∈ s, v i + (m : ℝ)) ^ 2 =
            (∑ i ∈ s, v i) ^ 2 + 2 * (m : ℝ) * (∑ i ∈ s, v i) + (m : ℝ) ^ 2 := by ring
        rw [hsum_sq] at hP1c2
        have hdiff : P.coeff (m - 2) - P1.coeff (m - 2) =
            - (m : ℝ) * (∑ i ∈ s, v i) - (m : ℝ) * ((m : ℝ) - 1) / 2 + (∑ i ∈ s, v i) := by
          linarith
        rw [hstep, hdiff, hPc1]
        ring
      have hQ_eval : ∀ i ∈ s,
          Q.eval (v i) = v i * ∏ j ∈ s.erase i, (v i - 1 - v j) := by
        intro i hi
        have hPi : P.eval (v i) = 0 := by
          simp only [P, Lagrange.nodal, eval_prod, eval_sub, eval_X, eval_C]
          exact Finset.prod_eq_zero hi (sub_self _)
        have hP1i : P1.eval (v i) = - ∏ j ∈ s.erase i, (v i - 1 - v j) := by
          simp only [P1, Lagrange.nodal, eval_prod, eval_sub, eval_X, eval_C]
          rw [← Finset.mul_prod_erase s _ hi]
          have h1 : v i - (v i + 1) = -1 := by ring
          rw [h1, neg_one_mul]
          congr 1
          exact Finset.prod_congr rfl fun j _ ↦ by ring
        simp only [Q, eval_sub, eval_mul, eval_X, eval_C, hPi, hP1i]
        ring
      have hlag := Lagrange.coeff_eq_sum hvs hQ_deg
      rw [hQ_top] at hlag
      rw [hlag]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hQ_eval i hi]

end LagrangeIdentity

/-! ### 2. Exact `Fin r` chain lattice-word formula -/

section ChainFormula

private def hookFormula {r : ℕ} (n : ℕ) (c : Fin r → ℕ) : ℝ :=
  ((n.factorial : ℝ) / ∏ i : Fin r, ((c i + i.1).factorial : ℝ)) *
    ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
      ((c j + j.1 : ℝ) - (c i + i.1 : ℝ))

private theorem sum_fin_val_real (r : ℕ) :
    ∑ k : Fin r, (k.1 : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private theorem prod_lt_sub_eq_factorial {r : ℕ} :
    ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
        ((j.1 : ℝ) - (i.1 : ℝ)) =
      ∏ i : Fin r, ((i.1).factorial : ℝ) := by
  have hswap :
      ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
          ((j.1 : ℝ) - (i.1 : ℝ)) =
        ∏ j : Fin r, ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < j),
          ((j.1 : ℝ) - (i.1 : ℝ)) := by
    have h1 : ∀ i : Fin r,
        ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), ((j.1 : ℝ) - (i.1 : ℝ)) =
          ∏ j : Fin r, if i < j then ((j.1 : ℝ) - (i.1 : ℝ)) else 1 := fun i ↦ by
      rw [Finset.prod_filter]
    have h2 : ∀ j : Fin r,
        ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < j), ((j.1 : ℝ) - (i.1 : ℝ)) =
          ∏ i : Fin r, if i < j then ((j.1 : ℝ) - (i.1 : ℝ)) else 1 := fun j ↦ by
      rw [Finset.prod_filter]
    simp_rw [h1, h2]
    exact Finset.prod_comm
  rw [hswap]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hbij :
      ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < j), ((j.1 : ℝ) - (i.1 : ℝ)) =
        ∏ m ∈ Finset.range j.1, ((j.1 : ℝ) - (m : ℝ)) := by
    refine Finset.prod_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  simpa using prod_sub_mul_factorial (le_refl j.1)

private theorem vandermonde_update {r : ℕ} (x : Fin r → ℝ) (k : Fin r) :
    (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
        (Function.update x k (x k - 1) j - Function.update x k (x k - 1) i)) *
      (∏ j ∈ Finset.univ.erase k, (x k - x j)) =
    (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (x j - x i)) *
      (∏ j ∈ Finset.univ.erase k, (x k - 1 - x j)) := by
  have hsplit : ∀ y : Fin r → ℝ,
      ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (y j - y i) =
        (∏ i ∈ Finset.univ.erase k,
          ∏ j ∈ (Finset.univ.erase k).filter (fun j : Fin r ↦ i < j), (y j - y i)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < k), (y k - y i)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ k < j), (y j - y k)) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hinner :
        ∏ i ∈ Finset.univ.erase k,
            ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (y j - y i) =
          (∏ i ∈ Finset.univ.erase k,
            ∏ j ∈ (Finset.univ.erase k).filter (fun j : Fin r ↦ i < j), (y j - y i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < k), (y k - y i)) := by
      have hfactor : ∀ i ∈ Finset.univ.erase k,
          ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (y j - y i) =
            (∏ j ∈ (Finset.univ.erase k).filter (fun j : Fin r ↦ i < j), (y j - y i)) *
            (if i < k then y k - y i else 1) := by
        intro i _
        by_cases hik : i < k
        · have hkmem : k ∈ Finset.univ.filter (fun j : Fin r ↦ i < j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
          rw [← Finset.mul_prod_erase _ _ hkmem, ite_eq_left hik, mul_comm]
          congr 2
          ext j
          simp [and_comm]
        · rw [ite_eq_right hik, mul_one]
          refine Finset.prod_congr ?_ fun _ _ ↦ rfl
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          exact ⟨fun hij ↦ ⟨fun hjk ↦ hik (hjk ▸ hij), hij⟩, fun ⟨_, h⟩ ↦ h⟩
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_lt h, h⟩⟩
    rw [hinner]
    ring
  have herase : ∀ f : Fin r → ℝ,
      ∏ j ∈ Finset.univ.erase k, f j =
        (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < k), f i) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ k < j), f j) := by
    intro f
    have hunion : Finset.univ.erase k =
        Finset.univ.filter (fun i : Fin r ↦ i < k) ∪
          Finset.univ.filter (fun j : Fin r ↦ k < j) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin r ↦ i < k))
        (Finset.univ.filter (fun j : Fin r ↦ k < j)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2
    rw [hunion, Finset.prod_union hdisj]
  set x' := Function.update x k (x k - 1)
  have hsame1 :
      ∏ i ∈ Finset.univ.erase k,
          ∏ j ∈ (Finset.univ.erase k).filter (fun j : Fin r ↦ i < j), (x' j - x' i) =
        ∏ i ∈ Finset.univ.erase k,
          ∏ j ∈ (Finset.univ.erase k).filter (fun j : Fin r ↦ i < j), (x j - x i) := by
    refine Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hjk : j ≠ k := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    simp [x', hik, hjk]
  have hsame2 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < k), (x' k - x' i) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < k), (x k - 1 - x i) :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hik : i ≠ k := ne_of_lt (Finset.mem_filter.mp hi).2
      simp [x', hik]
  have hsame3 :
      (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ k < j), (x' j - x' k)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ k < j), (x k - x j)) =
      (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ k < j), (x j - x k)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ k < j), (x k - 1 - x j)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := ne_of_gt (Finset.mem_filter.mp hj).2
    simp only [x', Function.update_of_ne hjk, Function.update_self]
    ring
  rw [hsplit x', hsplit x, herase (fun j ↦ x k - x j), herase (fun j ↦ x k - 1 - x j),
    hsame1, hsame2]
  calc _ = (∏ i ∈ Finset.univ.erase k,
              ∏ j ∈ (Finset.univ.erase k).filter (fun j : Fin r ↦ i < j), (x j - x i)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < k), (x k - 1 - x i)) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < k), (x k - x i)) *
            ((∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ k < j), (x' j - x' k)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ k < j), (x k - x j))) := by ring
    _ = _ := by rw [hsame3]; ring

private theorem hookFormula_update {r n : ℕ} (c : Fin r → ℕ) (hc : Monotone c) (k : Fin r)
    (hck : 0 < c k) :
    hookFormula n (Function.update c k (c k - 1)) =
      (hookFormula (n + 1) c / (n + 1 : ℝ)) *
        (((c k + k.1 : ℝ) *
          ∏ j ∈ Finset.univ.erase k, ((c k + k.1 : ℝ) - 1 - (c j + j.1 : ℝ))) /
          ∏ j ∈ Finset.univ.erase k, ((c k + k.1 : ℝ) - (c j + j.1 : ℝ))) := by
  set x : Fin r → ℝ := fun i ↦ (c i + i.1 : ℝ)
  set c' : Fin r → ℕ := Function.update c k (c k - 1)
  have hx_strict : StrictMono x := fun i j hij ↦ by
    have h1 : (c i : ℝ) ≤ (c j : ℝ) := Nat.cast_le.mpr (hc hij.le)
    have h2 : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    dsimp only [x]; linarith
  have hden_ne : (∏ j ∈ Finset.univ.erase k, (x k - x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hj).1 (hx_strict.injective heq).symm
  have hfac_ne : (∏ i : Fin r, ((c i + i.1).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac'_ne : (∏ i : Fin r, ((c' i + i.1).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
  have hfac_rel :
      (∏ i : Fin r, ((c' i + i.1).factorial : ℝ)) * x k =
        ∏ i : Fin r, ((c i + i.1).factorial : ℝ) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ ((c' i + i.1).factorial : ℝ))
        (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ ((c i + i.1).factorial : ℝ))
        (Finset.mem_univ k)]
    have hrest :
        ∏ i ∈ Finset.univ.erase k, ((c' i + i.1).factorial : ℝ) =
          ∏ i ∈ Finset.univ.erase k, ((c i + i.1).factorial : ℝ) :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp [c', (Finset.mem_erase.mp hi).1]
    have hk_fac : ((c' k + k.1).factorial : ℝ) * x k = ((c k + k.1).factorial : ℝ) := by
      have heq : c k + k.1 = (c k - 1 + k.1) + 1 := by omega
      simp only [c', Function.update_self, x]
      rw [heq, Nat.factorial_succ]
      push_cast
      have hcast : ((c k - 1 : ℕ) : ℝ) = (c k : ℝ) - (1 : ℕ) := Nat.cast_sub hck
      rw [Nat.cast_one] at hcast
      rw [hcast]
      ring
    rw [hrest]
    calc _ = (((c' k + k.1).factorial : ℝ) * x k) *
              ∏ i ∈ Finset.univ.erase k, ((c i + i.1).factorial : ℝ) := by ring
      _ = _ := by rw [hk_fac]
  have hx'_eq : (fun i : Fin r ↦ ((c' i + i.1 : ℝ))) = Function.update x k (x k - 1) := by
    funext i
    by_cases hik : i = k
    · subst hik
      simp only [c', Function.update_self, x]
      have hcast : ((c i - 1 : ℕ) : ℝ) = (c i : ℝ) - (1 : ℕ) := Nat.cast_sub hck
      rw [Nat.cast_one] at hcast
      rw [hcast]; ring
    · simp [c', hik, x]
  have hvand := vandermonde_update x k
  simp only [hookFormula]
  have hn_fac : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hvand' :
      (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
          ((c' j + j.1 : ℝ) - (c' i + i.1 : ℝ))) *
        (∏ j ∈ Finset.univ.erase k, (x k - x j)) =
      (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (x j - x i)) *
        (∏ j ∈ Finset.univ.erase k, (x k - 1 - x j)) := by
    have hcongr :
        (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
            ((c' j + j.1 : ℝ) - (c' i + i.1 : ℝ))) =
          (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
            (Function.update x k (x k - 1) j - Function.update x k (x k - 1) i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← congrFun hx'_eq j, ← congrFun hx'_eq i]
    rw [hcongr]
    exact hvand
  change ((n.factorial : ℝ) / ∏ i : Fin r, ((c' i + i.1).factorial : ℝ)) *
      (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
        ((c' j + j.1 : ℝ) - (c' i + i.1 : ℝ))) =
    ((((n + 1).factorial : ℝ) / ∏ i : Fin r, ((c i + i.1).factorial : ℝ)) *
      (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (x j - x i)) /
      (n + 1 : ℝ)) *
      ((x k * ∏ j ∈ Finset.univ.erase k, (x k - 1 - x j)) /
        ∏ j ∈ Finset.univ.erase k, (x k - x j))
  rw [hn_fac]
  field_simp [hden_ne, hfac_ne, hfac'_ne, hn1_ne]
  calc ((∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
            ((c' j + j.1 : ℝ) - (c' i + i.1 : ℝ))) *
          (∏ i : Fin r, ((c i + i.1).factorial : ℝ))) *
          (∏ j ∈ Finset.univ.erase k, (x k - x j))
      = (∏ i : Fin r, ((c i + i.1).factorial : ℝ)) *
          ((∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
            ((c' j + j.1 : ℝ) - (c' i + i.1 : ℝ))) *
          (∏ j ∈ Finset.univ.erase k, (x k - x j))) := by ring
    _ = ((∏ i : Fin r, ((c' i + i.1).factorial : ℝ)) * x k) *
          ((∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (x j - x i)) *
            (∏ j ∈ Finset.univ.erase k, (x k - 1 - x j))) := by
          have hv' :
              (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
                  ((c' j + j.1 : ℝ) - (c' i + i.1 : ℝ))) *
                (∏ j ∈ Finset.univ.erase k, (x k - x j)) =
              (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (x j - x i)) *
                (∏ j ∈ Finset.univ.erase k, (x k - 1 - x j)) := hvand'
          calc (∏ i : Fin r, ((c i + i.1).factorial : ℝ)) *
                ((∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
                    ((c' j + j.1 : ℝ) - (c' i + i.1 : ℝ))) *
                  (∏ j ∈ Finset.univ.erase k, (x k - x j)))
              = (∏ i : Fin r, ((c i + i.1).factorial : ℝ)) *
                  ((∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (x j - x i)) *
                    (∏ j ∈ Finset.univ.erase k, (x k - 1 - x j))) := by rw [hv']
            _ = ((∏ i : Fin r, ((c' i + i.1).factorial : ℝ)) * x k) *
                  ((∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j), (x j - x i)) *
                    (∏ j ∈ Finset.univ.erase k, (x k - 1 - x j))) := by rw [← hfac_rel]
    _ = _ := by ring

private theorem wordCount_snoc {P : Type*} [DecidableEq P] {n : ℕ} (u : Fin n → P) (k p : P) :
    wordCount (Fin.snoc u k) p = wordCount u p + if k = p then 1 else 0 := by
  simp only [wordCount_def, count_prefixMultiset, Finset.card_filter, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]

private theorem isLatticePrefix_snoc_iff {P : Type*} [PartialOrder P] {n : ℕ}
    (u : Fin n → P) (k : P) :
    IsLatticePrefix (Fin.snoc u k) ↔
      IsLatticePrefix u ∧ ∀ ⦃a b : P⦄, b < a →
        wordCount (Fin.snoc u k) b ≤ wordCount (Fin.snoc u k) a := by
  classical
  simp only [isLatticePrefix_iff]
  have hprefix : ∀ (m : ℕ) (hm : m ≤ n) (p : P),
      (Finset.univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) < m ∧
          Fin.snoc (α := fun _ ↦ P) u k i = p).card =
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ u i = p).card := by
    intro m hm p
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hm⟩)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_)
    · have h1 := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, ?_⟩
      have hcast : Fin.castSucc (⟨i.1, lt_of_lt_of_le h1.1 hm⟩ : Fin n) = i := Fin.ext rfl
      have hsnoc : Fin.snoc (α := fun _ ↦ P) u k
          (Fin.castSucc (⟨i.1, lt_of_lt_of_le h1.1 hm⟩ : Fin n)) = p := by
        rw [hcast]; exact h1.2
      rwa [Fin.snoc_castSucc (α := fun _ ↦ P) k u] at hsnoc
    · have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
    · have h1 := (Finset.mem_filter.mp hj).2
      exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, by
        simpa [Fin.snoc_castSucc] using h1.2⟩, Fin.ext rfl⟩
  have hfull : ∀ p : P,
      (Finset.univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) < n + 1 ∧
          Fin.snoc (α := fun _ ↦ P) u k i = p).card =
        wordCount (Fin.snoc u k) p := fun p ↦ by
    simp only [wordCount_def, count_prefixMultiset]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨i.isLt, h⟩⟩
  constructor
  · intro h
    refine ⟨fun a b hba m hm ↦ ?_, fun a b hba ↦ ?_⟩
    · rw [← hprefix m hm b, ← hprefix m hm a]
      exact h hba m (Nat.le_succ_of_le hm)
    · rw [← hfull b, ← hfull a]
      exact h hba (n + 1) le_rfl
  · rintro ⟨hu, htot⟩ a b hba m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · rw [hfull b, hfull a]; exact htot hba
    · have hm' : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [hprefix m hm' b, hprefix m hm' a]
      exact hu hba m hm'

private theorem card_latticePrefix_fin_eq_aux {r : ℕ} :
    ∀ (n : ℕ) (c : Fin r → ℕ), ∑ i, c i = n → Monotone c →
      let _ := Classical.decPred (@IsLatticePrefix (Fin r) _ n)
      (((Finset.univ : Finset (Fin n → Fin r)).filter fun v ↦
          IsLatticePrefix v ∧ ∀ i : Fin r, wordCount v i = c i).card : ℝ) =
        hookFormula n c
  | 0, c, hsum, _ => by
    have hc0 : ∀ i : Fin r, c i = 0 := fun i ↦
      Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
    have hcard :
        let _ := Classical.decPred (@IsLatticePrefix (Fin r) _ 0)
        ((Finset.univ : Finset (Fin 0 → Fin r)).filter fun v ↦
            IsLatticePrefix v ∧ ∀ i : Fin r, wordCount v i = c i).card = 1 := by
      dsimp only
      let _ := Classical.decPred (@IsLatticePrefix (Fin r) _ 0)
      have hfilt : ((Finset.univ : Finset (Fin 0 → Fin r)).filter fun v ↦
            IsLatticePrefix v ∧ ∀ i : Fin r, wordCount v i = c i) = Finset.univ := by
        refine Finset.filter_true_of_mem fun v _ ↦ ⟨?_, fun i ↦ ?_⟩
        · rw [isLatticePrefix_iff]; intro a b _ m hm
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
          subst hm0; simp
        · simp [wordCount_def, count_prefixMultiset, hc0 i]
      have hcard_univ : (Finset.univ : Finset (Fin 0 → Fin r)).card = 1 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        exact pow_zero r
      rw [← hcard_univ]
      exact congrArg Finset.card ((Finset.filter_congr_decidable _ _ _).trans hfilt)
    dsimp only at hcard ⊢
    rw [hcard, Nat.cast_one]
    simp only [hookFormula, hc0, Nat.cast_zero, zero_add, Nat.factorial_zero,
      Nat.cast_one, prod_lt_sub_eq_factorial]
    have hne : (∏ i : Fin r, ((i.1).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (one_div_mul_cancel hne).symm
  | n + 1, c, hsum, hc => by
    dsimp only
    let _ := Classical.decPred (@IsLatticePrefix (Fin r) _ (n + 1))
    let S_top : Finset (Fin (n + 1) → Fin r) :=
      Finset.univ.filter fun v ↦ IsLatticePrefix v ∧ ∀ i : Fin r, wordCount v i = c i
    have hpart : S_top.card =
        ∑ k : Fin r, (S_top.filter fun v ↦ v (Fin.last n) = k).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun v : Fin (n + 1) → Fin r ↦ v (Fin.last n))
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ k : Fin r,
        ((S_top.filter fun v ↦ v (Fin.last n) = k).card : ℝ) =
          (hookFormula (n + 1) c / (n + 1 : ℝ)) *
            (((c k + k.1 : ℝ) *
              ∏ j ∈ Finset.univ.erase k, ((c k + k.1 : ℝ) - 1 - (c j + j.1 : ℝ))) /
              ∏ j ∈ Finset.univ.erase k, ((c k + k.1 : ℝ) - (c j + j.1 : ℝ))) := by
      intro k
      set c' : Fin r → ℕ := Function.update c k (c k - 1)
      by_cases hvalid : 0 < c k ∧ Monotone c'
      · rcases hvalid with ⟨hck, hc'⟩
        have hsum' : ∑ i : Fin r, c' i = n := by
          have h1 : ∑ i : Fin r, c' i + 1 = ∑ i : Fin r, c i := by
            rw [← Finset.add_sum_erase Finset.univ c' (Finset.mem_univ k),
              ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ k)]
            have hrest : ∑ i ∈ Finset.univ.erase k, c' i = ∑ i ∈ Finset.univ.erase k, c i :=
              Finset.sum_congr rfl fun i hi ↦ by simp [c', (Finset.mem_erase.mp hi).1]
            simp only [c', Function.update_self, hrest]
            omega
          omega
        let _ := Classical.decPred (@IsLatticePrefix (Fin r) _ n)
        have hbij : (S_top.filter fun v ↦ v (Fin.last n) = k).card =
            ((Finset.univ : Finset (Fin n → Fin r)).filter fun v ↦
              IsLatticePrefix v ∧ ∀ i : Fin r, wordCount v i = c' i).card := by
          refine Finset.card_bij (fun v _ ↦ Fin.init v) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ h ↦ ?_)
            (fun u hu ↦ ?_)
          · rcases Finset.mem_filter.mp hv with ⟨hvS, hlast⟩
            rcases Finset.mem_filter.mp hvS with ⟨_, hlat, hcnt⟩
            have hsnoc : Fin.snoc (Fin.init v) k = v := by
              rw [← hlast]; exact Fin.snoc_init_self v
            rw [← hsnoc] at hlat hcnt
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (isLatticePrefix_snoc_iff _ _).mp hlat |>.1, fun i ↦ ?_⟩
            have hi := hcnt i
            rw [wordCount_snoc] at hi
            by_cases hik : i = k
            · subst hik; simp only [c', Function.update_self]; simp only [↓reduceIte] at hi; omega
            · have hki : k ≠ i := Ne.symm hik
              simp only [c', Function.update_of_ne hik, hki, ↓reduceIte, add_zero] at hi ⊢
              exact hi
          · have h1 := (Finset.mem_filter.mp hv₁).2
            have h2 := (Finset.mem_filter.mp hv₂).2
            rw [← Fin.snoc_init_self v₁, ← Fin.snoc_init_self v₂, h, h1, h2]
          · rcases Finset.mem_filter.mp hu with ⟨_, hlat, hcnt⟩
            refine ⟨Fin.snoc u k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ?_, fun i ↦ ?_⟩, Fin.snoc_last (α := fun _ ↦ Fin r) k u⟩,
              Fin.init_snoc (α := fun _ ↦ Fin r) k u⟩
            · rw [isLatticePrefix_snoc_iff]
              refine ⟨hlat, fun a b hba ↦ ?_⟩
              have hb : wordCount (Fin.snoc u k) b = c b := by
                rw [wordCount_snoc, hcnt b]
                by_cases hkb : k = b
                · subst hkb; simp only [c', Function.update_self, ↓reduceIte]; omega
                · simp [c', Ne.symm hkb, hkb]
              have ha : wordCount (Fin.snoc u k) a = c a := by
                rw [wordCount_snoc, hcnt a]
                by_cases hka : k = a
                · subst hka; simp only [c', Function.update_self, ↓reduceIte]; omega
                · simp [c', Ne.symm hka, hka]
              rw [hb, ha]; exact hc hba.le
            · rw [wordCount_snoc, hcnt i]
              by_cases hki : k = i
              · subst hki; simp only [c', Function.update_self, ↓reduceIte]; omega
              · simp [c', Ne.symm hki, hki]
        rw [hbij]
        have hih := card_latticePrefix_fin_eq_aux n c' hsum' hc'
        dsimp only at hih
        rw [hih]
        exact hookFormula_update c hc k hck
      · have hempty : (S_top.filter fun v ↦ v (Fin.last n) = k) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvS, hlast⟩
          rcases Finset.mem_filter.mp hvS with ⟨_, hlat, hcnt⟩
          have hsnoc : Fin.snoc (Fin.init v) k = v := by
            rw [← hlast]; exact Fin.snoc_init_self v
          rw [← hsnoc] at hlat hcnt
          have hck : 0 < c k := by
            have hk := hcnt k
            rw [wordCount_snoc] at hk
            simp only [↓reduceIte] at hk; omega
          have hc' : Monotone c' := by
            intro a b hab
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            · have hlat_u := ((isLatticePrefix_snoc_iff _ _).mp hlat).1
              have hle := (isLatticePrefix_iff _).mp hlat_u hlt n le_rfl
              have hfull : ∀ p : Fin r,
                  (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < n ∧ Fin.init v i = p).card =
                    c' p := fun p ↦ by
                have hp : (Finset.univ.filter fun i : Fin n ↦
                    (i : ℕ) < n ∧ Fin.init v i = p).card = wordCount (Fin.init v) p := by
                  simp only [wordCount_def, count_prefixMultiset]; congr 1; ext i; simp
                rw [hp]
                have hcp := hcnt p
                rw [wordCount_snoc] at hcp
                by_cases hpk : p = k
                · subst hpk; simp only [c', Function.update_self]; simp only [↓reduceIte] at hcp
                  omega
                · have hkp : k ≠ p := Ne.symm hpk
                  simp only [c', Function.update_of_ne hpk, hkp, ↓reduceIte, add_zero] at hcp ⊢
                  exact hcp
              rw [hfull a, hfull b] at hle
              exact hle
          exact hvalid ⟨hck, hc'⟩
        have hzero :
            ((c k + k.1 : ℝ) *
              ∏ j ∈ Finset.univ.erase k, ((c k + k.1 : ℝ) - 1 - (c j + j.1 : ℝ))) = 0 := by
          by_cases hck : 0 < c k
          · have hnotmono : ¬ Monotone c' := fun hm ↦ hvalid ⟨hck, hm⟩
            rw [Monotone] at hnotmono
            push Not at hnotmono
            obtain ⟨a, b, hab, hlt⟩ := hnotmono
            have hbk : b = k := by
              by_contra hne
              have hcb : c' b = c b := by simp [c', hne]
              have hca : c' a ≤ c a := by
                by_cases hak : a = k
                · subst hak; simp [c']
                · simp [c', hak]
              have hle := hc hab
              omega
            subst hbk
            have hak : a < b := lt_of_le_of_ne hab (fun h ↦ by subst h; exact lt_irrefl _ hlt)
            have hkp : 0 < b.1 := Nat.pos_of_ne_zero (fun h0 ↦ by
              have : a.1 < b.1 := hak; omega)
            let j : Fin r := ⟨b.1 - 1, by omega⟩
            have hjk : j ∈ Finset.univ.erase b := Finset.mem_erase.mpr
              ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega, Finset.mem_univ _⟩
            have haj : a ≤ j := by
              change a.1 ≤ b.1 - 1
              have : a.1 < b.1 := hak; omega
            have hjk_le : j ≤ b := by change b.1 - 1 ≤ b.1; omega
            have hcaj : c a ≤ c j := hc haj
            have hcjk : c j ≤ c b := hc hjk_le
            have hca : c' a = c a := by simp [c', ne_of_lt hak]
            have hck_eq : c' b = c b - 1 := by simp [c']
            have hcj_eq : c j = c b := by omega
            have hfac0 : ((c b + b.1 : ℝ) - 1 - (c j + j.1 : ℝ)) = 0 := by
              rw [hcj_eq]
              have hjval : (j.1 : ℝ) = (b.1 : ℝ) - (1 : ℕ) := by
                change ((b.1 - 1 : ℕ) : ℝ) = (b.1 : ℝ) - (1 : ℕ)
                exact Nat.cast_sub hkp
              rw [Nat.cast_one] at hjval
              rw [hjval]; ring
            rw [Finset.prod_eq_zero hjk hfac0, mul_zero]
          · have hck0 : c k = 0 := by omega
            rcases Nat.eq_zero_or_pos k.1 with hk0 | hkp
            · simp [hck0, hk0]
            · let j : Fin r := ⟨k.1 - 1, by omega⟩
              have hjk : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr
                ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega, Finset.mem_univ _⟩
              have hcj0 : c j = 0 := by
                have := hc (show j ≤ k from by change k.1 - 1 ≤ k.1; omega); omega
              have hfac0 : ((c k + k.1 : ℝ) - 1 - (c j + j.1 : ℝ)) = 0 := by
                rw [hck0, hcj0]
                have hjval : (j.1 : ℝ) = (k.1 : ℝ) - (1 : ℕ) := by
                  change ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - (1 : ℕ)
                  exact Nat.cast_sub hkp
                rw [Nat.cast_one] at hjval
                rw [hjval]; ring
              rw [Finset.prod_eq_zero hjk hfac0, mul_zero]
        rw [hempty, Finset.card_empty, Nat.cast_zero, hzero, zero_div, mul_zero]
    rw [hpart, Nat.cast_sum]
    simp_rw [hfib, ← Finset.mul_sum]
    set x : Fin r → ℝ := fun i ↦ (c i + i.1 : ℝ)
    have hx_strict : StrictMono x := fun i j hij ↦ by
      have h1 : (c i : ℝ) ≤ (c j : ℝ) := Nat.cast_le.mpr (hc hij.le)
      have h2 : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
      dsimp only [x]; linarith
    have hlag := lagrange_shift_sum Finset.univ (v := x) hx_strict.injective.injOn
    have hlag_rhs :
        (∑ i : Fin r, x i) - ((Finset.univ : Finset (Fin r)).card : ℝ) *
          (((Finset.univ : Finset (Fin r)).card : ℝ) - 1) / 2 = (n + 1 : ℝ) := by
      simp only [x, Finset.sum_add_distrib, Finset.card_univ, Fintype.card_fin, sum_fin_val_real]
      have hsum_real : ∑ i : Fin r, (c i : ℝ) = (n + 1 : ℝ) := by exact_mod_cast hsum
      rw [hsum_real]; ring
    rw [hlag, hlag_rhs]
    have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hn1_ne

/-- **Exact chain lattice-word enumeration formula**: for a monotone count vector `c : Fin r → ℕ`
with total length `n = ∑ i, c i`, the number of zero-offset lattice prefixes over `Fin r` with
symbol counts `c` equals `(n! / ∏ i, (c i + i)!) * ∏_{i < j} ((c j + j) - (c i + i))`. -/
theorem card_latticePrefix_fin_eq {r : ℕ} (c : Fin r → ℕ) (hc : Monotone c) :
    let _ := Classical.decPred (@IsLatticePrefix (Fin r) _ (∑ i, c i))
    (((Finset.univ : Finset (Fin (∑ i, c i) → Fin r)).filter fun v ↦
        IsLatticePrefix v ∧ ∀ i : Fin r, wordCount v i = c i).card : ℝ) =
      (((∑ i, c i).factorial : ℝ) / ∏ i : Fin r, ((c i + i.1).factorial : ℝ)) *
        ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
          ((c j + j.1 : ℝ) - (c i + i.1 : ℝ)) :=
  card_latticePrefix_fin_eq_aux (∑ i, c i) c rfl hc

end ChainFormula

/-! ### 3. Polynomial lower bound for arbitrary finite posets and monotone offsets -/

section PosetLowerBound

private theorem factorial_add_le (a k : ℕ) : (a + k).factorial ≤ a.factorial * (a + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (a + (k + 1)).factorial = (a + k + 1) * (a + k).factorial := by
      rw [← add_assoc, Nat.factorial_succ]
    have h2 : (a + k) ^ k ≤ (a + (k + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    calc (a + (k + 1)).factorial
        = (a + (k + 1)) * (a + k).factorial := by rw [h1, add_assoc]
      _ ≤ (a + (k + 1)) * (a.factorial * (a + k) ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + (k + 1)) * (a.factorial * (a + (k + 1)) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = a.factorial * (a + (k + 1)) ^ (k + 1) := by rw [pow_succ']; ring

private theorem card_wordsOfCount_mul_prod_factorial {P : Type*} [Fintype P]
    {n : ℕ} (c : P → ℕ) (hsum : ∑ p : P, c p = n) :
    ((wordsOfCount n c).card : ℝ) * (∏ p : P, ((c p).factorial : ℝ)) = (n.factorial : ℝ) := by
  classical
  obtain ⟨w_ref, hw_ref⟩ := nonempty_wordsOfCount n c hsum
  exact_mod_cast (card_perm_word_fiber_and_total n c hw_ref).2

private theorem card_wordsOfCount_le_poly_fin {r n : ℕ} (c : Fin r → ℕ)
    (hsum : ∑ i : Fin r, c i = n) (hc : Monotone c) :
    let _ := Classical.decPred (@IsLatticePrefix (Fin r) _ n)
    ((wordsOfCount n c).card : ℝ) ≤
      ((n + r + 1 : ℝ) ^ (r * r)) *
        (((Finset.univ : Finset (Fin n → Fin r)).filter fun v ↦
          IsLatticePrefix v ∧ ∀ i : Fin r, wordCount v i = c i).card : ℝ) := by
  have hlat := card_latticePrefix_fin_eq_aux n c hsum hc
  dsimp only at hlat ⊢
  have hvand_ge :
      (1 : ℝ) ≤ ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j : Fin r ↦ i < j),
        ((c j + j.1 : ℝ) - (c i + i.1 : ℝ)) := by
    refine Finset.one_le_prod₀ fun i _ ↦ Finset.one_le_prod₀ fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hci : (c i : ℝ) ≤ (c j : ℝ) := Nat.cast_le.mpr (hc hij.le)
    have hji : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith
  have hfac_le :
      ∏ i : Fin r, ((c i + i.1).factorial : ℝ) ≤
        (∏ i : Fin r, ((c i).factorial : ℝ)) * ((n + r + 1 : ℝ) ^ (r * r)) := by
    have hpow : ((n + r + 1 : ℝ) ^ (r * r)) = ∏ _ : Fin r, ((n + r + 1 : ℝ) ^ r) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
    have hci_le : c i ≤ n :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
    have hbase : (c i + i.1 : ℝ) ≤ (n + r + 1 : ℝ) := by
      have : c i + i.1 ≤ n + r + 1 := by omega
      exact_mod_cast this
    have hbase1 : (1 : ℝ) ≤ (n + r + 1 : ℝ) := by
      have : (1 : ℕ) ≤ n + r + 1 := by omega
      exact_mod_cast this
    have hstep1 : ((c i + i.1).factorial : ℝ) ≤
        ((c i).factorial : ℝ) * (c i + i.1 : ℝ) ^ i.1 := by
      exact_mod_cast factorial_add_le (c i) i.1
    have hstep2 : (c i + i.1 : ℝ) ^ i.1 ≤ (n + r + 1 : ℝ) ^ i.1 :=
      pow_le_pow_left₀ (by positivity) hbase i.1
    have hstep3 : (n + r + 1 : ℝ) ^ i.1 ≤ (n + r + 1 : ℝ) ^ r :=
      pow_le_pow_right₀ hbase1 i.2.le
    calc ((c i + i.1).factorial : ℝ)
        ≤ ((c i).factorial : ℝ) * (c i + i.1 : ℝ) ^ i.1 := hstep1
      _ ≤ ((c i).factorial : ℝ) * (n + r + 1 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (Nat.cast_nonneg _)
  have hfac_shift_pos : 0 < ∏ i : Fin r, ((c i + i.1).factorial : ℝ) :=
    Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hw := card_wordsOfCount_mul_prod_factorial c hsum
  have hlat_ge : (n.factorial : ℝ) / (∏ i : Fin r, ((c i + i.1).factorial : ℝ)) ≤
      let _ := Classical.decPred (@IsLatticePrefix (Fin r) _ n)
      (((Finset.univ : Finset (Fin n → Fin r)).filter fun v ↦
        IsLatticePrefix v ∧ ∀ i : Fin r, wordCount v i = c i).card : ℝ) := by
    dsimp only
    rw [hlat]
    exact le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) hfac_shift_pos.le) hvand_ge
  have hbound : ((wordsOfCount n c).card : ℝ) * (∏ i : Fin r, ((c i + i.1).factorial : ℝ)) ≤
      ((n + r + 1 : ℝ) ^ (r * r)) * (n.factorial : ℝ) := by
    have h1 : ((wordsOfCount n c).card : ℝ) * (∏ i : Fin r, ((c i + i.1).factorial : ℝ)) ≤
        ((wordsOfCount n c).card : ℝ) *
          ((∏ i : Fin r, ((c i).factorial : ℝ)) * ((n + r + 1 : ℝ) ^ (r * r))) :=
      mul_le_mul_of_nonneg_left hfac_le (Nat.cast_nonneg _)
    calc ((wordsOfCount n c).card : ℝ) * (∏ i : Fin r, ((c i + i.1).factorial : ℝ))
        ≤ ((wordsOfCount n c).card : ℝ) *
            ((∏ i : Fin r, ((c i).factorial : ℝ)) * ((n + r + 1 : ℝ) ^ (r * r))) := h1
      _ = ((n + r + 1 : ℝ) ^ (r * r)) *
            (((wordsOfCount n c).card : ℝ) * (∏ i : Fin r, ((c i).factorial : ℝ))) := by ring
      _ = ((n + r + 1 : ℝ) ^ (r * r)) * (n.factorial : ℝ) := by rw [hw]
  have hdiv : ((wordsOfCount n c).card : ℝ) ≤
      ((n + r + 1 : ℝ) ^ (r * r)) *
        ((n.factorial : ℝ) / (∏ i : Fin r, ((c i + i.1).factorial : ℝ))) := by
    rw [← mul_div_assoc, le_div_iff₀ hfac_shift_pos]
    exact hbound
  exact hdiv.trans (mul_le_mul_of_nonneg_left hlat_ge (by positivity))

private theorem exists_finEquiv_order_embed {P α : Type*} [Fintype P] [LinearOrder α]
    (f : P → α) (hf : Function.Injective f) :
    ∃ e : Fin (Fintype.card P) ≃ P, ∀ p q : P, e.symm p < e.symm q ↔ f p < f q := by
  classical
  let S : Finset α := Finset.univ.image f
  have hcard : S.card = Fintype.card P := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let iso : Fin (Fintype.card P) ≃o S := S.orderIsoOfFin hcard
  let eImg : P ≃ S :=
    Equiv.ofBijective (fun p ↦ ⟨f p, Finset.mem_image_of_mem f (Finset.mem_univ p)⟩)
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
        exact ⟨p, rfl⟩⟩
  refine ⟨iso.toEquiv.trans eImg.symm, fun p q ↦ ?_⟩
  change iso.symm (eImg p) < iso.symm (eImg q) ↔ f p < f q
  rw [iso.symm.lt_iff_lt]
  rfl

private theorem toLinearExtension_strictMono {P : Type*} [PartialOrder P] :
    StrictMono (@toLinearExtension P _) := fun _ _ h ↦
  lt_of_le_of_ne (toLinearExtension.monotone h.le) (fun heq ↦ h.ne heq)

private theorem card_wordsOfCount_le_poly_poset_zero {P : Type*} [PartialOrder P] [Fintype P]
    {n : ℕ} (c : P → ℕ) (hsum : ∑ p : P, c p = n) (hc : ∀ ⦃a b : P⦄, b < a → c b ≤ c a) :
    let _ := Classical.decPred (@IsLatticePrefix P _ n)
    ((wordsOfCount n c).card : ℝ) ≤
      ((n + Fintype.card P + 1 : ℝ) ^ (Fintype.card P * Fintype.card P)) *
        (((Finset.univ : Finset (Fin n → P)).filter fun v ↦
          IsLatticePrefix v ∧ ∀ p : P, wordCount v p = c p).card : ℝ) := by
  dsimp only
  let _ := Classical.decPred (@IsLatticePrefix P _ n)
  let _ := Classical.decEq P
  let f : P → ℕ ×ₗ LinearExtension P := fun p ↦ toLex (c p, toLinearExtension p)
  have hf_inj : Function.Injective f := fun p q h ↦ by
    have h2 : toLinearExtension p = toLinearExtension q := congrArg (fun z ↦ (ofLex z).2) h
    exact h2
  obtain ⟨e, he⟩ := exists_finEquiv_order_embed f hf_inj
  have he_lt : ∀ ⦃a b : P⦄, b < a → e.symm b < e.symm a := fun a b hba ↦ by
    rw [he]
    rcases eq_or_lt_of_le (hc hba) with heq | hlt
    · change toLex (c b, toLinearExtension b) < toLex (c a, toLinearExtension a)
      rw [heq]
      exact Prod.Lex.right _ (toLinearExtension_strictMono hba)
    · exact Prod.Lex.left _ _ hlt
  have hmono : Monotone (c ∘ e) := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hflt : f (e i) < f (e j) := (he (e i) (e j)).mp (by simpa using hlt)
      rcases Prod.Lex.lt_iff.mp hflt with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le
  have hsum' : ∑ i : Fin (Fintype.card P), (c ∘ e) i = n := by
    rw [← hsum]; exact Fintype.sum_equiv e (c ∘ e) c (fun _ ↦ rfl)
  have hword_comp : ∀ (u : Fin n → Fin (Fintype.card P)) (p : P),
      wordCount (e ∘ u) p = wordCount u (e.symm p) := fun u p ↦ by
    simp only [wordCount_def, count_prefixMultiset]
    congr 1; ext i; simp [Function.comp_apply, (e.eq_symm_apply).symm]
  have hw_eq : (wordsOfCount n c).card = (wordsOfCount n (c ∘ e)).card := by
    refine (Finset.card_bij (fun u _ ↦ e ∘ u) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
      (fun v hv ↦ ?_)).symm
    · refine mem_wordsOfCount.mpr fun p ↦ ?_
      rw [hword_comp, mem_wordsOfCount.mp hu (e.symm p)]; simp
    · funext i; exact e.injective (congrFun h i)
    · refine ⟨e.symm ∘ v, mem_wordsOfCount.mpr fun i ↦ ?_, by ext i; simp⟩
      have h1 : wordCount (e ∘ (e.symm ∘ v)) (e i) = c (e i) := by
        rw [show e ∘ (e.symm ∘ v) = v from funext fun j ↦ e.apply_symm_apply (v j)]
        exact mem_wordsOfCount.mp hv (e i)
      rw [hword_comp, e.symm_apply_apply] at h1
      exact h1
  have hlat_le :
      let _ := Classical.decPred (@IsLatticePrefix (Fin (Fintype.card P)) _ n)
      ((Finset.univ : Finset (Fin n → Fin (Fintype.card P))).filter fun u ↦
          IsLatticePrefix u ∧ ∀ i, wordCount u i = (c ∘ e) i).card ≤
        ((Finset.univ : Finset (Fin n → P)).filter fun v ↦
          IsLatticePrefix v ∧ ∀ p, wordCount v p = c p).card := by
    let _ := Classical.decPred (@IsLatticePrefix (Fin (Fintype.card P)) _ n)
    refine Finset.card_le_card_of_injOn (fun u ↦ e ∘ u) (fun u hu ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ funext fun i ↦ e.injective (congrFun h i))
    rcases Finset.mem_filter.mp hu with ⟨_, hlat, hcnt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun p ↦ by
      rw [hword_comp, hcnt (e.symm p)]; simp⟩
    rw [isLatticePrefix_iff] at hlat ⊢
    intro a b hba m hm
    have hcount_eq : ∀ p : P,
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ (e ∘ u) i = p).card =
          (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ u i = e.symm p).card := fun p ↦ by
      congr 1; ext i; simp [Function.comp_apply, (e.eq_symm_apply).symm]
    rw [hcount_eq b, hcount_eq a]
    exact hlat (he_lt hba) m hm
  have hfin := card_wordsOfCount_le_poly_fin (c ∘ e) hsum' hmono
  dsimp only at hfin
  have hlat_le_real :
      let _ := Classical.decPred (@IsLatticePrefix (Fin (Fintype.card P)) _ n)
      (((Finset.univ : Finset (Fin n → Fin (Fintype.card P))).filter fun u ↦
          IsLatticePrefix u ∧ ∀ i, wordCount u i = (c ∘ e) i).card : ℝ) ≤
        (((Finset.univ : Finset (Fin n → P)).filter fun v ↦
          IsLatticePrefix v ∧ ∀ p, wordCount v p = c p).card : ℝ) := by
    dsimp only
    exact_mod_cast hlat_le
  have hw_eq_real : ((wordsOfCount n c).card : ℝ) = ((wordsOfCount n (c ∘ e)).card : ℝ) := by
    exact_mod_cast hw_eq
  rw [hw_eq_real]
  exact hfin.trans (mul_le_mul_of_nonneg_left hlat_le_real (by positivity))

private theorem exists_decreasing_word {P : Type*} [PartialOrder P] [Fintype P]
    (d : P → ℕ) :
    ∃ w : Fin (∑ p : P, d p) → P,
      (∀ p : P, wordCount w p = d p) ∧
      (∀ ⦃a b : P⦄, b < a → ∀ i j : Fin (∑ p : P, d p), w i = a → w j = b → i < j) := by
  classical
  let f : P → (LinearExtension P)ᵒᵈ := fun p ↦ OrderDual.toDual (toLinearExtension p)
  have hf_inj : Function.Injective f := fun _ _ h ↦ OrderDual.ofDual_inj.mp h
  obtain ⟨ord, hord⟩ := exists_finEquiv_order_embed f hf_inj
  let r := Fintype.card P
  let E := ∑ p : P, d p
  let S : Finset (Fin r ×ₗ ℕ) :=
    Finset.univ.biUnion fun k : Fin r ↦ (Finset.range (d (ord k))).image fun m ↦ toLex (k, m)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)))
      (fun k : Fin r ↦ (Finset.range (d (ord k))).image fun m ↦ toLex (k, m)) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases Finset.mem_image.mp hz₁ with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨m₂, _, h⟩
    exact hne (congrArg (fun x ↦ (ofLex x).1) h).symm
  have hcard : S.card = E := by
    rw [Finset.card_biUnion hdisj]
    have h1 : ∀ k : Fin r, ((Finset.range (d (ord k))).image fun m ↦ toLex (k, m)).card =
        d (ord k) := fun k ↦ by
      rw [Finset.card_image_of_injective _ (fun m₁ m₂ h ↦ congrArg (fun x ↦ (ofLex x).2) h),
        Finset.card_range]
    simp_rw [h1]
    exact Fintype.sum_equiv ord (fun k ↦ d (ord k)) d (fun _ ↦ rfl)
  let iso : Fin E ≃o S := S.orderIsoOfFin hcard
  let w : Fin E → P := fun i ↦ ord (ofLex (iso i).1).1
  refine ⟨w, fun p ↦ ?_, fun a b hba i j hi hj ↦ ?_⟩
  · simp only [wordCount_def, count_prefixMultiset]
    rw [← Finset.card_range (d p)]
    refine Finset.card_bij (fun i _ ↦ (ofLex (iso i).1).2) (fun i hi ↦ ?_)
      (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun m hm ↦ ?_)
    · have hw : w i = p := (Finset.mem_filter.mp hi).2
      have hmem : (iso i).1 ∈ S := (iso i).2
      rcases Finset.mem_biUnion.mp hmem with ⟨k, _, hk⟩
      rcases Finset.mem_image.mp hk with ⟨m, hm, hEq⟩
      have hk1 : (ofLex (iso i).1).1 = k := by rw [← hEq]; rfl
      have hm1 : (ofLex (iso i).1).2 = m := by rw [← hEq]; rfl
      have hordk : ord k = p := by simpa [w, hk1] using hw
      rw [hm1, ← hordk]; exact hm
    · have hw1 : w i₁ = p := (Finset.mem_filter.mp hi₁).2
      have hw2 : w i₂ = p := (Finset.mem_filter.mp hi₂).2
      have h1 : (ofLex (iso i₁).1).1 = (ofLex (iso i₂).1).1 := ord.injective (hw1.trans hw2.symm)
      have hlex : (iso i₁).1 = (iso i₂).1 := by
        apply ofLex.injective
        exact Prod.ext h1 h
      exact iso.injective (Subtype.ext hlex)
    · have hmem : toLex (ord.symm p, m) ∈ S :=
        Finset.mem_biUnion.mpr ⟨ord.symm p, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨m, by simpa using hm, rfl⟩⟩
      refine ⟨iso.symm ⟨toLex (ord.symm p, m), hmem⟩, ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [w]
  · have hfa : ord.symm a < ord.symm b := by
      rw [hord]
      exact OrderDual.toDual_lt_toDual.mpr (toLinearExtension_strictMono hba)
    have hki : (ofLex (iso i).1).1 = ord.symm a := by
      rw [← hi]; simp [w]
    have hkj : (ofLex (iso j).1).1 = ord.symm b := by
      rw [← hj]; simp [w]
    have hlt : (iso i).1 < (iso j).1 := by
      refine Prod.Lex.lt_iff.mpr (Or.inl ?_)
      rw [hki, hkj]; exact hfa
    exact iso.lt_iff_lt.mp hlt

/-- **Poset polynomial lower bound for offset lattice prefixes**: for any finite poset `P`,
monotone offset `k₀ : P → ℕ`, and count vector `c : P → ℕ` summing to `n` such that `k₀ + c` is
monotone, the total number of words of count `c` is at most
`(n + |P| + 1) ^ (|P|² + |P| * ∑ p, k₀ p)` times the number of `k₀`-offset lattice prefixes of
count `c`. -/
theorem card_wordsOfCount_le_poly_mul_card_offsetLatticePrefix {P : Type*}
    [PartialOrder P] [Fintype P] {k₀ : P → ℕ} (hk₀ : ∀ ⦃a b : P⦄, b < a → k₀ b ≤ k₀ a)
    {n : ℕ} (c : P → ℕ) (hsum : ∑ p : P, c p = n)
    (hc : ∀ ⦃a b : P⦄, b < a → k₀ b + c b ≤ k₀ a + c a) :
    let _ := Classical.decPred (@IsOffsetLatticePrefix P _ k₀ n)
    (((Finset.univ : Finset (Fin n → P)).filter fun v ↦ ∀ p, wordCount v p = c p).card : ℝ) ≤
      ((n + Fintype.card P + 1 : ℝ) ^ (Fintype.card P * Fintype.card P +
        Fintype.card P * (∑ p : P, k₀ p))) *
        (((Finset.univ : Finset (Fin n → P)).filter fun v ↦
          IsOffsetLatticePrefix k₀ v ∧ ∀ p, wordCount v p = c p).card : ℝ) := by
  dsimp only
  let _ := Classical.decPred (@IsOffsetLatticePrefix P _ k₀ n)
  let _ := Classical.decEq P
  let _ : DecidableRel (fun x y : P ↦ x ≤ y) := Classical.decRel _
  let r := Fintype.card P
  let K₀ := ∑ p : P, k₀ p
  let cStar : P → ℕ := fun p ↦ (Finset.univ.filter fun a : P ↦ p ≤ a).inf' ⟨p, by simp⟩ c
  have hcStar_le : ∀ p : P, cStar p ≤ c p := fun p ↦
    Finset.inf'_le c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
  have hcStar_mono : ∀ ⦃a b : P⦄, b < a → cStar b ≤ cStar a := fun a b hba ↦ by
    refine Finset.inf'_mono c ?_ ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba.le.trans (Finset.mem_filter.mp hq).2⟩
  have hdiff_le : ∀ p : P, c p - cStar p ≤ K₀ := fun p ↦ by
    obtain ⟨a, ha, hEq⟩ := Finset.exists_mem_eq_inf'
      (⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ :
        (Finset.univ.filter fun a : P ↦ p ≤ a).Nonempty) c
    have hpa : p ≤ a := (Finset.mem_filter.mp ha).2
    have hcs : cStar p = c a := hEq
    rcases eq_or_lt_of_le hpa with rfl | hlt
    · rw [hcs, Nat.sub_self]; exact Nat.zero_le _
    · have h1 := hc hlt
      have hka : k₀ a ≤ K₀ := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega
  let d : P → ℕ := fun p ↦ c p - cStar p
  let nStar : ℕ := ∑ p : P, cStar p
  let E : ℕ := ∑ p : P, d p
  have hn_add : nStar + E = n := by
    rw [← Finset.sum_add_distrib, ← hsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp [d]; have := hcStar_le p; omega
  have hE_le : E ≤ r * K₀ := by
    calc E = ∑ p : P, d p := rfl
      _ ≤ ∑ _ : P, K₀ := Finset.sum_le_sum fun p _ ↦ hdiff_le p
      _ = r * K₀ := by simp [r]
  obtain ⟨wTail, hwTail_cnt, hwTail_ord⟩ := exists_decreasing_word d
  let cat : (Fin nStar → P) → (Fin n → P) := fun u i ↦
    if h : i.1 < nStar then u ⟨i.1, h⟩ else wTail ⟨i.1 - nStar, by omega⟩
  have hcat_inj : Function.Injective cat := fun u₁ u₂ h ↦ funext fun i ↦ by
    have hi : cat u₁ ⟨i.1, by omega⟩ = cat u₂ ⟨i.1, by omega⟩ := congrFun h ⟨i.1, by omega⟩
    simpa [cat, i.2] using hi
  have hcat_prefix : ∀ (u : Fin nStar → P) (m : ℕ) (hm : m ≤ n) (p : P),
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ cat u i = p).card =
        if m ≤ nStar then
          (Finset.univ.filter fun i : Fin nStar ↦ (i : ℕ) < m ∧ u i = p).card
        else
          wordCount u p +
            (Finset.univ.filter fun j : Fin E ↦ (j : ℕ) < m - nStar ∧ wTail j = p).card := by
    intro u m hm p
    split_ifs with hmn
    · refine Finset.card_bij (fun i hi ↦ ⟨i.1, lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hmn⟩)
        (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_)
      · have h1 := (Finset.mem_filter.mp hi).2
        have hlt : i.1 < nStar := lt_of_lt_of_le h1.1 hmn
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, ?_⟩
        simpa [cat, hlt] using h1.2
      · have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
      · have h1 := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, by
          simpa [cat, j.2] using h1.2⟩, Fin.ext rfl⟩
    · have hpart : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m ∧ cat u i = p) =
          ((Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < nStar ∧ cat u i = p) ∪
            (Finset.univ.filter fun i : Fin n ↦ nStar ≤ (i : ℕ) ∧ (i : ℕ) < m ∧ cat u i = p)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro ⟨him, hp⟩
          rcases lt_or_ge i.1 nStar with hlt | hge
          · exact Or.inl ⟨hlt, hp⟩
          · exact Or.inr ⟨hge, him, hp⟩
        · rintro (⟨hlt, hp⟩ | ⟨_, him, hp⟩)
          · exact ⟨by omega, hp⟩
          · exact ⟨him, hp⟩
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < nStar ∧ cat u i = p)
          (Finset.univ.filter fun i : Fin n ↦ nStar ≤ (i : ℕ) ∧ (i : ℕ) < m ∧ cat u i = p) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h2.1 h1.1
      rw [hpart, Finset.card_union_of_disjoint hdisj]
      congr 1
      · simp only [wordCount_def, count_prefixMultiset]
        refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩)
          (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_)
        · have h1 := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [cat, h1.1] using h1.2⟩
        · have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv
        · exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, by
            simpa [cat, j.2] using (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩
      · refine Finset.card_bij (fun i hi ↦ ⟨i.1 - nStar, by omega⟩)
          (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_)
        · have h1 := (Finset.mem_filter.mp hi).2
          have hnot : ¬ (i.1 < nStar) := not_lt_of_ge h1.1
          have hi_lt : i.1 - nStar < m - nStar := by omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt, by
            simpa [cat, hnot] using h1.2.2⟩
        · have h1 := (Finset.mem_filter.mp hi₁).2.1
          have h2 := (Finset.mem_filter.mp hi₂).2.1
          have hv := congrArg Fin.val h; dsimp at hv
          exact Fin.ext (by omega)
        · have h1 := (Finset.mem_filter.mp hj).2
          have hnot : ¬ (nStar + j.1 < nStar) := by omega
          have hj_lt_m : nStar + j.1 < m := by omega
          refine ⟨⟨nStar + j.1, lt_of_lt_of_le hj_lt_m hm⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right nStar j.1, hj_lt_m, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          simpa [cat, hnot] using h1.2
  have hcat_mem : ∀ u : Fin nStar → P,
      IsLatticePrefix u → (∀ p, wordCount u p = cStar p) →
        IsOffsetLatticePrefix k₀ (cat u) ∧ ∀ p, wordCount (cat u) p = c p := by
    intro u hlat hcnt
    have hcat_cnt : ∀ p : P, wordCount (cat u) p = c p := fun p ↦ by
      have hfull : wordCount (cat u) p =
          (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < n ∧ cat u i = p).card := by
        simp only [wordCount_def, count_prefixMultiset]; congr 1; ext i; simp
      rw [hfull, hcat_prefix u n le_rfl p]
      by_cases hle : n ≤ nStar
      · have hE0 : E = 0 := by omega
        have hdp0 : d p = 0 := Nat.eq_zero_of_le_zero <|
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)).trans_eq hE0
        have h1 : (Finset.univ.filter fun i : Fin nStar ↦ (i : ℕ) < n ∧ u i = p).card =
            wordCount u p := by
          simp only [wordCount_def, count_prefixMultiset]; congr 1; ext i
          have : (i : ℕ) < n := by omega
          simp [this]
        rw [ite_eq_left hle, h1, hcnt p]
        dsimp [d] at hdp0; have := hcStar_le p; omega
      · rw [ite_eq_right hle, hcnt p]
        have htail : (Finset.univ.filter fun j : Fin E ↦ (j : ℕ) < n - nStar ∧ wTail j = p).card =
            wordCount wTail p := by
          simp only [wordCount_def, count_prefixMultiset]; congr 1; ext j
          have : (j : ℕ) < n - nStar := by omega
          simp [this]
        rw [htail, hwTail_cnt p]
        dsimp [d]; have := hcStar_le p; omega
    refine ⟨?_, hcat_cnt⟩
    rw [isOffsetLatticePrefix_iff]
    intro a b hba m hm
    rw [hcat_prefix u m hm b, hcat_prefix u m hm a]
    split_ifs with hmn
    · exact Nat.add_le_add ((isLatticePrefix_iff u).mp hlat hba m hmn) (hk₀ hba)
    · rw [hcnt b, hcnt a]
      set tb := (Finset.univ.filter fun j : Fin E ↦ (j : ℕ) < m - nStar ∧ wTail j = b).card
      set ta := (Finset.univ.filter fun j : Fin E ↦ (j : ℕ) < m - nStar ∧ wTail j = a).card
      rcases Nat.eq_zero_or_pos tb with htb0 | htb_pos
      · rw [htb0, add_zero]
        have h1 := hcStar_mono hba
        have h2 := hk₀ hba
        omega
      · obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp htb_pos
        rcases Finset.mem_filter.mp hj₀ with ⟨_, hj₀_lt, hj₀_eq⟩
        have hta_eq : ta = d a := by
          rw [← hwTail_cnt a, wordCount_def, count_prefixMultiset]
          refine congrArg Finset.card ?_
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun hja ↦ ⟨lt_trans (hwTail_ord hba j j₀ hja hj₀_eq) hj₀_lt, hja⟩⟩
        have htb_le : tb ≤ d b := by
          rw [← hwTail_cnt b, wordCount_def, count_prefixMultiset]
          exact Finset.card_le_card fun j hj ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
        have hcb : cStar b + d b = c b := Nat.add_sub_of_le (hcStar_le b)
        have hca : cStar a + d a = c a := Nat.add_sub_of_le (hcStar_le a)
        have hcab := hc hba
        omega
  have hlat_inj :
      let _ := Classical.decPred (@IsLatticePrefix P _ nStar)
      ((Finset.univ : Finset (Fin nStar → P)).filter fun u ↦
          IsLatticePrefix u ∧ ∀ p, wordCount u p = cStar p).card ≤
        ((Finset.univ : Finset (Fin n → P)).filter fun v ↦
          IsOffsetLatticePrefix k₀ v ∧ ∀ p, wordCount v p = c p).card := by
    let _ := Classical.decPred (@IsLatticePrefix P _ nStar)
    exact Finset.card_le_card_of_injOn cat
      (fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨_, hlat, hcnt⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcat_mem u hlat hcnt⟩)
      hcat_inj.injOn
  have hw_ratio :
      ((wordsOfCount n c).card : ℝ) ≤
        ((n + r + 1 : ℝ) ^ (r * K₀)) * ((wordsOfCount nStar cStar).card : ℝ) := by
    have hfac_c := card_wordsOfCount_mul_prod_factorial c hsum
    have hfac_cs := card_wordsOfCount_mul_prod_factorial cStar rfl
    have hprod_le : ∏ p : P, ((cStar p).factorial : ℝ) ≤ ∏ p : P, ((c p).factorial : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun p _ ↦
        Nat.cast_le.mpr (Nat.factorial_le (hcStar_le p))
    have hprod_pos : 0 < ∏ p : P, ((cStar p).factorial : ℝ) :=
      Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hn_fac_le : (n.factorial : ℝ) ≤ (nStar.factorial : ℝ) * (n : ℝ) ^ E := by
      rw [← hn_add]
      exact_mod_cast factorial_add_le nStar E
    have hpow_le : (n : ℝ) ^ E ≤ (n + r + 1 : ℝ) ^ (r * K₀) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith [Nat.cast_nonneg (α := ℝ) r]) E).trans
        (pow_le_pow_right₀ (by
          have : (1 : ℕ) ≤ n + r + 1 := by omega
          exact_mod_cast this) hE_le)
    have hmul : ((wordsOfCount n c).card : ℝ) * (∏ p : P, ((cStar p).factorial : ℝ)) ≤
        ((n + r + 1 : ℝ) ^ (r * K₀)) * ((wordsOfCount nStar cStar).card : ℝ) *
          (∏ p : P, ((cStar p).factorial : ℝ)) := by
      calc ((wordsOfCount n c).card : ℝ) * (∏ p : P, ((cStar p).factorial : ℝ))
          ≤ ((wordsOfCount n c).card : ℝ) * (∏ p : P, ((c p).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        _ = (n.factorial : ℝ) := hfac_c
        _ ≤ (nStar.factorial : ℝ) * (n : ℝ) ^ E := hn_fac_le
        _ ≤ (nStar.factorial : ℝ) * (n + r + 1 : ℝ) ^ (r * K₀) :=
            mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
        _ = ((n + r + 1 : ℝ) ^ (r * K₀)) *
              (((wordsOfCount nStar cStar).card : ℝ) * (∏ p : P, ((cStar p).factorial : ℝ))) := by
            rw [hfac_cs]; ring
        _ = _ := by ring
    exact le_of_mul_le_mul_right hmul hprod_pos
  have hzero := card_wordsOfCount_le_poly_poset_zero cStar rfl hcStar_mono
  dsimp only at hzero
  have hbase_le : (nStar + r + 1 : ℝ) ^ (r * r) ≤ (n + r + 1 : ℝ) ^ (r * r) := by
    refine pow_le_pow_left₀ (by positivity) ?_ (r * r)
    have : nStar ≤ n := by omega
    have hcast : (nStar : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
    linarith
  have hcard_lhs :
      (((Finset.univ : Finset (Fin n → P)).filter fun v ↦ ∀ p, wordCount v p = c p).card : ℝ) =
        ((wordsOfCount n c).card : ℝ) := by
    congr 1
    exact Finset.card_bij (fun v _ ↦ v)
      (fun v hv ↦ mem_wordsOfCount.mpr (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ h)
      (fun v hv ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_wordsOfCount.mp hv⟩, rfl⟩)
  have hlat_inj_real :
      let _ := Classical.decPred (@IsLatticePrefix P _ nStar)
      (((Finset.univ : Finset (Fin nStar → P)).filter fun u ↦
          IsLatticePrefix u ∧ ∀ p, wordCount u p = cStar p).card : ℝ) ≤
        (((Finset.univ : Finset (Fin n → P)).filter fun v ↦
          IsOffsetLatticePrefix k₀ v ∧ ∀ p, wordCount v p = c p).card : ℝ) := by
    dsimp only
    exact_mod_cast hlat_inj
  rw [hcard_lhs]
  calc ((wordsOfCount n c).card : ℝ)
      ≤ ((n + r + 1 : ℝ) ^ (r * K₀)) * ((wordsOfCount nStar cStar).card : ℝ) := hw_ratio
    _ ≤ ((n + r + 1 : ℝ) ^ (r * K₀)) *
          (((nStar + r + 1 : ℝ) ^ (r * r)) *
            (let _ := Classical.decPred (@IsLatticePrefix P _ nStar)
            (((Finset.univ : Finset (Fin nStar → P)).filter fun u ↦
              IsLatticePrefix u ∧ ∀ p, wordCount u p = cStar p).card : ℝ))) :=
        mul_le_mul_of_nonneg_left hzero (by positivity)
    _ ≤ ((n + r + 1 : ℝ) ^ (r * K₀)) *
          (((n + r + 1 : ℝ) ^ (r * r)) *
            (((Finset.univ : Finset (Fin n → P)).filter fun v ↦
              IsOffsetLatticePrefix k₀ v ∧ ∀ p, wordCount v p = c p).card : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hbase_le hlat_inj_real (Nat.cast_nonneg _) (by positivity))
          (by positivity)
    _ = ((n + r + 1 : ℝ) ^ (r * r + r * K₀)) *
          (((Finset.univ : Finset (Fin n → P)).filter fun v ↦
            IsOffsetLatticePrefix k₀ v ∧ ∀ p, wordCount v p = c p).card : ℝ) := by
        rw [pow_add]; ring

end PosetLowerBound

end Papers.arxiv_2210_08543
