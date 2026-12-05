module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetWalks
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small Subsets with Large Sumset Beyond the Cauchy–Davenport Bound

This module formalizes Section 2.1 of Jacob Fox, Sammy Luo,
Huy Tuan Pham, and Yunkun Zhou, *Small subsets with large sumset: Beyond the Cauchy–Davenport
bound* (`arXiv:2210.07196`), establishing lower bounds on sumsets and difference sets formed by
bounded-size subsets, together with sharpness constructions showing the optimality of the
exponent and the necessity of the symmetric maximum.

## Main declarations

* `Papers.arxiv_2210_07196.exists_subsets_card_le_max_card_add_ge`: asymmetric bounded-subset
  sumset lower bound `max #(A + B_s) #(B + A_s) ≥ c * min (κ ^ (1 / 3)) s * #A` (`c = 1 / 14`).
* `Papers.arxiv_2210_07196.exists_subset_card_le_card_add_ge`: symmetric bounded-subset sumset
  lower bound `#(A + A_s) ≥ c * min (κ ^ (1 / 3)) s * #A`.
* `Papers.arxiv_2210_07196.exists_subset_card_le_card_sub_ge` and
  `Papers.arxiv_2210_07196.exists_subset_card_le_card_add_ge_of_sub`: difference-set and sumset
  lower bounds with exponent `1 / 2` in `#(A - A) / #A` (`c = 1 / 6`).
* `Papers.arxiv_2210_07196.exists_finset_intVec_small_subset_upper`: high-dimensional integer
  grid construction `A = (I ∪ B)^d ⊆ (Fin d → ℤ)` bounding the achievable doubling exponent by
  `1 / 1.29` for `s ≤ n ^ (c / Real.log κ)`.
* `Papers.arxiv_2210_07196.exists_finset_int_asymmetric_necessity`: integer construction showing
  that `#(A + B_s)` alone can remain at most `(2 + ε) * n` even when `#(A + B) > k * n`.

## Source correspondence

From Section 2.1 of `main.tex`
(`arXiv:2210.07196`):
* Bipartite sumset graph `\Gamma_C(A, B)` (line 165): `Finset.sumsetBipartiteGraph` (imported from
  `PaperLib.Combinatorics.Additive.SumsetWalks`).
* Lemma 2.1 /  (line 167): `Finset.card_add_le_pow_div_of_odd_walks` (imported
  from `PaperLib.Combinatorics.Additive.SumsetWalks`).
* Lemma 2.2 /  (line 176): `Finset.card_sub_le_pow_div_of_even_walks`
  (imported from `PaperLib.Combinatorics.Additive.SumsetWalks`).
* Theorem 1.2 / Theorem 2.2 /  (lines 77, 185):
  `exists_subsets_card_le_max_card_add_ge`.
* Theorem 1.1 / Theorem 2.1 /  (lines 68, 183):
  `exists_subset_card_le_card_add_ge`.
* Proposition 2.3 /  (line 205): `exists_subset_card_le_card_sub_ge` and
  `exists_subset_card_le_card_add_ge_of_sub`.
* Proposition 2.4 /  (line 215):
  `exists_finset_intVec_small_subset_upper`.
* Proposition 2.5 /  (line 239): `exists_finset_int_asymmetric_necessity`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Private Finset Sumset and Real Power Helpers -/

section Helpers

private lemma card_add_singleton {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (b : G) : #(A + {b}) = #A := by
  refine (Finset.card_nbij' (s := A) (t := A + {b}) (· + b) (· - b) ?_ ?_
    (fun _ _ ↦ add_sub_cancel_right _ _) (fun _ _ ↦ sub_add_cancel _ _)).symm
  · intro a ha
    exact Finset.add_mem_add ha (Finset.mem_singleton_self b)
  · intro x hx
    rcases Finset.mem_add.mp hx with ⟨a, ha, u, hu, rfl⟩
    rw [Finset.mem_singleton] at hu
    subst hu
    simpa using ha

private lemma card_add_insert_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (b : G) :
    (#(A + insert b B) : ℝ) = (#(A + B) : ℝ) + (#((A + {b}) \ (A + B)) : ℝ) := by
  have hunion : A + insert b B = (A + {b}) ∪ (A + B) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, u, hu, rfl⟩
      rcases hu with hu | hu
      · rw [hu]
        exact Or.inl ⟨a, ha, b, rfl, rfl⟩
      · exact Or.inr ⟨a, ha, u, hu, rfl⟩
    · rintro (⟨a, ha, u, hu, rfl⟩ | ⟨a, ha, u, hu, rfl⟩)
      · rw [hu]
        exact ⟨a, ha, b, Or.inl rfl, rfl⟩
      · exact ⟨a, ha, u, Or.inr hu, rfl⟩
  have hsdiff : ((A + {b}) ∪ (A + B)) \ (A + B) = (A + {b}) \ (A + B) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hsub : A + B ⊆ (A + {b}) ∪ (A + B) := Finset.subset_union_right
  have hcard : #((A + {b}) \ (A + B)) + #(A + B) = #(A + insert b B) := by
    rw [hunion, ← hsdiff]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hcast : (#((A + {b}) \ (A + B)) : ℝ) + (#(A + B) : ℝ) = (#(A + insert b B) : ℝ) := by
    exact_mod_cast hcard
  linarith

private lemma card_add_le_mul {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : #(A + B) ≤ #A * #B := by
  have hsub : A + B ⊆ (A ×ˢ B).image (fun p ↦ p.1 + p.2) := by
    intro x hx
    rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans_eq (Finset.card_product A B))

private lemma card_inter_gt_of_sdiff_lt {α : Type*} [DecidableEq α]
    {S T : Finset α} {m b : ℝ} (hS : (#S : ℝ) = m) (hdiff : (#(S \ T) : ℝ) < b) :
    m - b < (#(S ∩ T) : ℝ) := by
  have hpart : (#(S \ T) : ℝ) + (#(S ∩ T) : ℝ) = (#S : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter S T
  linarith

private lemma rpow_three_eq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_two_eq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma card_Ico_zero_nat (N : ℕ) : #(Finset.Ico (0 : ℤ) (N : ℤ)) = N := by
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast]

private lemma card_Icc_zero_nat (N : ℕ) : #(Finset.Icc (0 : ℤ) (N : ℤ)) = N + 1 := by
  rw [Int.card_Icc, sub_zero, ← Nat.cast_one, ← Nat.cast_add, Int.toNat_natCast]

end Helpers

/-! ### Bounded-Subset Sumset Lower Bounds (Theorems 1.1, 1.2, 2.1, and 2.2) -/

section SumsetLowerBounds

private lemma exists_subsets_card_le_sum_card_add_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) (hcard : #A = #B) :
    ∀ s : ℕ, 1 ≤ s →
      ∃ A_s ⊆ A, ∃ B_s ⊆ B, #A_s ≤ s ∧ #B_s ≤ s ∧
        2 * ((1 : ℝ) / 14) * min (((#(A + B) : ℝ) / (#A : ℝ)) ^ ((1 : ℝ) / 3)) (s : ℝ) *
          (#A : ℝ) ≤ (#(A + B_s) : ℝ) + (#(B + A_s) : ℝ) := by
  set κ : ℝ := (#(A + B) : ℝ) / (#A : ℝ)
  have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hAB_pos : (0 : ℝ) < (#(A + B) : ℝ) := Nat.cast_pos.mpr (hA.add hB).card_pos
  have hκ_pos : 0 < κ := div_pos hAB_pos hn_pos
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    obtain ⟨a₀, ha₀⟩ := hA
    obtain ⟨b₀, hb₀⟩ := hB
    refine ⟨{a₀}, Finset.singleton_subset_iff.mpr ha₀,
      {b₀}, Finset.singleton_subset_iff.mpr hb₀, by simp, by simp, ?_⟩
    rw [card_add_singleton, card_add_singleton, hcard]
    have hmin : min (κ ^ ((1 : ℝ) / 3)) ((1 : ℕ) : ℝ) ≤ 1 := by simp
    nlinarith
  | succ s hs ih =>
    obtain ⟨A_s, hA_s_sub, B_s, hB_s_sub, hA_s_le, hB_s_le, hsum_ge⟩ := ih
    by_cases hsat : 2 * ((1 : ℝ) / 14) * (κ ^ ((1 : ℝ) / 3)) * (#A : ℝ) ≤
        (#(A + B_s) : ℝ) + (#(B + A_s) : ℝ)
    · refine ⟨A_s, hA_s_sub, B_s, hB_s_sub, hA_s_le.trans (Nat.le_succ s),
        hB_s_le.trans (Nat.le_succ s), ?_⟩
      have hmin : min (κ ^ ((1 : ℝ) / 3)) ((s + 1 : ℕ) : ℝ) ≤ κ ^ ((1 : ℝ) / 3) :=
        min_le_left _ _
      nlinarith
    push Not at hsat
    have hmin_eq : min (κ ^ ((1 : ℝ) / 3)) (s : ℝ) = (s : ℝ) := by
      rcases le_total (κ ^ ((1 : ℝ) / 3)) (s : ℝ) with hle | hle
      · rw [min_eq_left hle] at hsum_ge
        linarith
      · exact min_eq_right hle
    rw [hmin_eq] at hsum_ge
    by_cases hb_step :
        ∃ b ∈ B \ B_s, 2 * ((1 : ℝ) / 14) * (#A : ℝ) ≤ (#((A + {b}) \ (A + B_s)) : ℝ)
    · obtain ⟨b, hb, hgain⟩ := hb_step
      rw [Finset.mem_sdiff] at hb
      refine ⟨A_s, hA_s_sub, insert b B_s, Finset.insert_subset hb.1 hB_s_sub,
        hA_s_le.trans (Nat.le_succ s),
        (Finset.card_insert_le b B_s).trans (Nat.succ_le_succ hB_s_le), ?_⟩
      have hcard_union := card_add_insert_eq A B_s b
      have hmin_succ : min (κ ^ ((1 : ℝ) / 3)) ((s + 1 : ℕ) : ℝ) ≤ (s : ℝ) + 1 := by
        push_cast
        exact min_le_right _ _
      nlinarith
    by_cases ha_step :
        ∃ a ∈ A \ A_s, 2 * ((1 : ℝ) / 14) * (#A : ℝ) ≤ (#((B + {a}) \ (B + A_s)) : ℝ)
    · obtain ⟨a, ha, hgain⟩ := ha_step
      rw [Finset.mem_sdiff] at ha
      refine ⟨insert a A_s, Finset.insert_subset ha.1 hA_s_sub, B_s, hB_s_sub,
        (Finset.card_insert_le a A_s).trans (Nat.succ_le_succ hA_s_le),
        hB_s_le.trans (Nat.le_succ s), ?_⟩
      have hcard_union := card_add_insert_eq B A_s a
      have hmin_succ : min (κ ^ ((1 : ℝ) / 3)) ((s + 1 : ℕ) : ℝ) ≤ (s : ℝ) + 1 := by
        push_cast
        exact min_le_right _ _
      nlinarith
    push Not at hb_step ha_step
    let C : Finset G := (B + A_s) ∪ (A + B_s)
    have hdeg_inl : ∀ a : ↥A, (1 - 2 * ((1 : ℝ) / 14)) * (#A : ℝ) ≤
        ((Finset.sumsetBipartiteGraph A B C).degree (Sum.inl a) : ℝ) := by
      intro a
      rw [Finset.degree_sumsetBipartiteGraph_inl_eq_card_inter]
      have hsub : (B + {(a : G)}) ∩ (B + A_s) ⊆ ({(a : G)} + B) ∩ C := by
        intro x hx
        rw [Finset.mem_inter] at hx ⊢
        refine ⟨?_, Finset.mem_union_left _ hx.2⟩
        rw [add_comm]
        exact hx.1
      have hsub_le : (#((B + {(a : G)}) ∩ (B + A_s)) : ℝ) ≤
          (#(({(a : G)} + B) ∩ C) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hbig : (1 - 2 * ((1 : ℝ) / 14)) * (#A : ℝ) ≤
          (#((B + {(a : G)}) ∩ (B + A_s)) : ℝ) := by
        by_cases ha_mem : (a : G) ∈ A_s
        · have heq : (B + {(a : G)}) ∩ (B + A_s) = B + {(a : G)} := by
            refine Finset.inter_eq_left.mpr fun x hx ↦ ?_
            rcases Finset.mem_add.mp hx with ⟨b, hb, u, hu, rfl⟩
            rw [Finset.mem_singleton] at hu
            subst hu
            exact Finset.add_mem_add hb ha_mem
          rw [heq, card_add_singleton, hcard]
          nlinarith
        · have hdiff := ha_step (a : G) (Finset.mem_sdiff.mpr ⟨a.2, ha_mem⟩)
          have hBa : (#(B + {(a : G)}) : ℝ) = (#A : ℝ) := by
            rw [card_add_singleton, hcard]
          linarith [card_inter_gt_of_sdiff_lt hBa hdiff]
      linarith
    have hdeg_inr : ∀ b : ↥B, (1 - 2 * ((1 : ℝ) / 14)) * (#A : ℝ) ≤
        ((Finset.sumsetBipartiteGraph A B C).degree (Sum.inr b) : ℝ) := by
      intro b
      rw [Finset.degree_sumsetBipartiteGraph_inr_eq_card_inter]
      have hsub : (A + {(b : G)}) ∩ (A + B_s) ⊆ (A + {(b : G)}) ∩ C :=
        Finset.inter_subset_inter_left Finset.subset_union_right
      have hsub_le : (#((A + {(b : G)}) ∩ (A + B_s)) : ℝ) ≤
          (#((A + {(b : G)}) ∩ C) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hbig : (1 - 2 * ((1 : ℝ) / 14)) * (#A : ℝ) ≤
          (#((A + {(b : G)}) ∩ (A + B_s)) : ℝ) := by
        by_cases hb_mem : (b : G) ∈ B_s
        · have heq : (A + {(b : G)}) ∩ (A + B_s) = A + {(b : G)} := by
            refine Finset.inter_eq_left.mpr fun x hx ↦ ?_
            rcases Finset.mem_add.mp hx with ⟨a, ha, u, hu, rfl⟩
            rw [Finset.mem_singleton] at hu
            subst hu
            exact Finset.add_mem_add ha hb_mem
          rw [heq, card_add_singleton]
          nlinarith
        · have hdiff := hb_step (b : G) (Finset.mem_sdiff.mpr ⟨b.2, hb_mem⟩)
          have hAb : (#(A + {(b : G)}) : ℝ) = (#A : ℝ) := by rw [card_add_singleton]
          linarith [card_inter_gt_of_sdiff_lt hAb hdiff]
      linarith
    have hwalk : ∀ (a : ↥A) (b : ↥B),
        (1 - 6 * ((1 : ℝ) / 14)) * (#A : ℝ) ^ 2 ≤
          (#((Finset.sumsetBipartiteGraph A B C).finsetWalkLength 3
            (Sum.inl a) (Sum.inr b)) : ℝ) := by
      intro a b
      have hdA_nn : 0 ≤ (1 - 2 * ((1 : ℝ) / 14)) * (#A : ℝ) := by nlinarith
      have h3 := Finset.mul_two_mul_sub_le_card_finsetWalkLength_three
        (A := A) (B := B) (C := C) (a := a) (b := b) hdA_nn (hdeg_inl a) hdeg_inr
      have hpoly : (1 - 6 * ((1 : ℝ) / 14)) * (#A : ℝ) ^ 2 ≤
          ((1 - 2 * ((1 : ℝ) / 14)) * (#A : ℝ)) *
            (2 * ((1 - 2 * ((1 : ℝ) / 14)) * (#A : ℝ)) - (#A : ℝ)) := by
        nlinarith [sq_nonneg (#A : ℝ)]
      exact hpoly.trans h3
    have hodd := Finset.card_add_mul_le_pow_of_odd_walks (A := A) (B := B) (C := C)
      (by decide : Odd 3) hwalk
    have hC_lt : (#C : ℝ) < 2 * ((1 : ℝ) / 14) * (κ ^ ((1 : ℝ) / 3)) * (#A : ℝ) := by
      have hC_le : (#C : ℝ) ≤ (#(B + A_s) : ℝ) + (#(A + B_s) : ℝ) := by
        exact_mod_cast Finset.card_union_le (B + A_s) (A + B_s)
      linarith
    have hC_pow_lt :
        (#C : ℝ) ^ 3 < 8 * ((1 : ℝ) / 14) ^ 3 * (#(A + B) : ℝ) * (#A : ℝ) ^ 2 := by
      have hpow : (#C : ℝ) ^ 3 < (2 * ((1 : ℝ) / 14) * (κ ^ ((1 : ℝ) / 3)) * (#A : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ hC_lt (Nat.cast_nonneg _) (by decide)
      have hcube : (2 * ((1 : ℝ) / 14) * (κ ^ ((1 : ℝ) / 3)) * (#A : ℝ)) ^ 3 =
          8 * ((1 : ℝ) / 14) ^ 3 * (#(A + B) : ℝ) * (#A : ℝ) ^ 2 := by
        calc (2 * ((1 : ℝ) / 14) * (κ ^ ((1 : ℝ) / 3)) * (#A : ℝ)) ^ 3
            = 8 * ((1 : ℝ) / 14) ^ 3 * ((κ ^ ((1 : ℝ) / 3)) ^ 3) * (#A : ℝ) ^ 3 := by ring
          _ = 8 * ((1 : ℝ) / 14) ^ 3 * κ * (#A : ℝ) ^ 3 := by rw [rpow_three_eq hκ_pos.le]
          _ = 8 * ((1 : ℝ) / 14) ^ 3 * (κ * (#A : ℝ)) * (#A : ℝ) ^ 2 := by ring
          _ = 8 * ((1 : ℝ) / 14) ^ 3 * (#(A + B) : ℝ) * (#A : ℝ) ^ 2 := by
              rw [div_mul_cancel₀ _ hn_pos.ne']
      linarith
    exfalso
    have hprod_pos : 0 < (#(A + B) : ℝ) * (#A : ℝ) ^ 2 := by positivity
    nlinarith [hodd, hC_pow_lt]

/-- **Asymmetric Small-Subset Sumset Lower Bound** (Fox, Luo, Pham, and Zhou, `arXiv:2210.07196`,
Theorem 1.2 / Theorem 2.2): there exists an absolute constant `c > 0` (specifically `c = 1 / 14`)
such that for all nonempty finite subsets `A, B` of an additive commutative group `G` with
`#A = #B` and every integer `s ≥ 1`, there exist subsets `A_s ⊆ A` and `B_s ⊆ B` of cardinality
at most `s` satisfying
`max #(A + B_s) #(B + A_s) ≥ c * min ((#(A + B) / #A) ^ (1 / 3)) s * #A`. -/
theorem exists_subsets_card_le_max_card_add_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G),
        A.Nonempty → B.Nonempty → #A = #B → ∀ s : ℕ, 1 ≤ s →
        ∃ A_s ⊆ A, ∃ B_s ⊆ B, #A_s ≤ s ∧ #B_s ≤ s ∧
          c * min (((#(A + B) : ℝ) / (#A : ℝ)) ^ ((1 : ℝ) / 3)) (s : ℝ) * (#A : ℝ) ≤
            max (#(A + B_s) : ℝ) (#(B + A_s) : ℝ) := by
  refine ⟨(1 : ℝ) / 14, by norm_num, fun A B hA hB hcard s hs ↦ ?_⟩
  obtain ⟨A_s, hA_s, B_s, hB_s, hAs_le, hBs_le, hsum⟩ :=
    exists_subsets_card_le_sum_card_add_ge A B hA hB hcard s hs
  refine ⟨A_s, hA_s, B_s, hB_s, hAs_le, hBs_le, ?_⟩
  have hmax : (#(A + B_s) : ℝ) + (#(B + A_s) : ℝ) ≤
      2 * max (#(A + B_s) : ℝ) (#(B + A_s) : ℝ) := by
    linarith [le_max_left (#(A + B_s) : ℝ) (#(B + A_s) : ℝ),
      le_max_right (#(A + B_s) : ℝ) (#(B + A_s) : ℝ)]
  linarith

/-- **Symmetric Small-Subset Sumset Lower Bound** (Fox, Luo, Pham, and Zhou, `arXiv:2210.07196`,
Theorem 1.1 / Theorem 2.1): there exists an absolute constant `c > 0` such that for every
nonempty finite subset `A` of an additive commutative group `G` and every integer `s ≥ 1`, there
exists a subset `A_s ⊆ A` of cardinality at most `s` satisfying
`#(A + A_s) ≥ c * min ((#(A + A) / #A) ^ (1 / 3)) s * #A`. -/
theorem exists_subset_card_le_card_add_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G),
        A.Nonempty → ∀ s : ℕ, 1 ≤ s →
        ∃ A_s ⊆ A, #A_s ≤ s ∧
          c * min (((#(A + A) : ℝ) / (#A : ℝ)) ^ ((1 : ℝ) / 3)) (s : ℝ) * (#A : ℝ) ≤
            (#(A + A_s) : ℝ) := by
  obtain ⟨c, hc, hasym⟩ := exists_subsets_card_le_max_card_add_ge
  refine ⟨c, hc, fun A hA s hs ↦ ?_⟩
  obtain ⟨A_s, hA_s, B_s, hB_s, hAs_le, hBs_le, hmax⟩ := hasym A A hA hA rfl s hs
  rcases le_total (#(A + B_s) : ℝ) (#(A + A_s) : ℝ) with hle | hle
  · rw [max_eq_right hle] at hmax
    exact ⟨A_s, hA_s, hAs_le, hmax⟩
  · rw [max_eq_left hle] at hmax
    exact ⟨B_s, hB_s, hBs_le, hmax⟩

end SumsetLowerBounds

/-! ### Difference-Set Small-Subset Lower Bounds (Proposition 2.3) -/

section DifferenceSetLowerBounds

private lemma exists_subset_card_le_card_add_ge_of_diff {G : Type*} [AddCommGroup G]
    [DecidableEq G] (A B : Finset G) (hA : A.Nonempty) (hcard : #B = #A) :
    ∀ s : ℕ, 1 ≤ s →
      ∃ A_s ⊆ A, #A_s ≤ s ∧
        ((1 : ℝ) / 6) * min (((#(A - A) : ℝ) / (#A : ℝ)) ^ ((1 : ℝ) / 2)) (s : ℝ) * (#A : ℝ) ≤
          (#(B + A_s) : ℝ) := by
  set κ : ℝ := (#(A - A) : ℝ) / (#A : ℝ)
  have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hAA_pos : (0 : ℝ) < (#(A - A) : ℝ) := Nat.cast_pos.mpr (hA.sub hA).card_pos
  have hκ_pos : 0 < κ := div_pos hAA_pos hn_pos
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    obtain ⟨a₀, ha₀⟩ := hA
    refine ⟨{a₀}, Finset.singleton_subset_iff.mpr ha₀, by simp, ?_⟩
    rw [card_add_singleton, hcard]
    have hmin : min (κ ^ ((1 : ℝ) / 2)) ((1 : ℕ) : ℝ) ≤ 1 := by simp
    nlinarith
  | succ s hs ih =>
    obtain ⟨A_s, hA_s_sub, hA_s_le, hadd_ge⟩ := ih
    by_cases hsat : ((1 : ℝ) / 6) * (κ ^ ((1 : ℝ) / 2)) * (#A : ℝ) ≤ (#(B + A_s) : ℝ)
    · refine ⟨A_s, hA_s_sub, hA_s_le.trans (Nat.le_succ s), ?_⟩
      have hmin : min (κ ^ ((1 : ℝ) / 2)) ((s + 1 : ℕ) : ℝ) ≤ κ ^ ((1 : ℝ) / 2) :=
        min_le_left _ _
      nlinarith
    push Not at hsat
    have hmin_eq : min (κ ^ ((1 : ℝ) / 2)) (s : ℝ) = (s : ℝ) := by
      rcases le_total (κ ^ ((1 : ℝ) / 2)) (s : ℝ) with hle | hle
      · rw [min_eq_left hle] at hadd_ge
        linarith
      · exact min_eq_right hle
    rw [hmin_eq] at hadd_ge
    by_cases ha_step : ∃ a ∈ A \ A_s, ((1 : ℝ) / 6) * (#A : ℝ) ≤ (#((B + {a}) \ (B + A_s)) : ℝ)
    · obtain ⟨a, ha, hgain⟩ := ha_step
      rw [Finset.mem_sdiff] at ha
      refine ⟨insert a A_s, Finset.insert_subset ha.1 hA_s_sub,
        (Finset.card_insert_le a A_s).trans (Nat.succ_le_succ hA_s_le), ?_⟩
      have hcard_union := card_add_insert_eq B A_s a
      have hmin_succ : min (κ ^ ((1 : ℝ) / 2)) ((s + 1 : ℕ) : ℝ) ≤ (s : ℝ) + 1 := by
        push_cast
        exact min_le_right _ _
      nlinarith
    push Not at ha_step
    let C : Finset G := B + A_s
    have hdeg_inr : ∀ a : ↥A, (1 - ((1 : ℝ) / 6)) * (#A : ℝ) ≤
        ((Finset.sumsetBipartiteGraph B A C).degree (Sum.inr a) : ℝ) := by
      intro a
      rw [Finset.degree_sumsetBipartiteGraph_inr_eq_card_inter]
      by_cases ha_mem : (a : G) ∈ A_s
      · have heq : (B + {(a : G)}) ∩ C = B + {(a : G)} := by
          refine Finset.inter_eq_left.mpr fun x hx ↦ ?_
          rcases Finset.mem_add.mp hx with ⟨b, hb, u, hu, rfl⟩
          rw [Finset.mem_singleton] at hu
          subst hu
          exact Finset.add_mem_add hb ha_mem
        rw [heq, card_add_singleton, hcard]
        nlinarith
      · have hdiff_a := ha_step (a : G) (Finset.mem_sdiff.mpr ⟨a.2, ha_mem⟩)
        have hBa : (#(B + {(a : G)}) : ℝ) = (#A : ℝ) := by rw [card_add_singleton, hcard]
        linarith [card_inter_gt_of_sdiff_lt hBa hdiff_a]
    have hwalk : ∀ a₁ a₂ : ↥A,
        (1 - 2 * ((1 : ℝ) / 6)) * (#A : ℝ) ≤
          (#((Finset.sumsetBipartiteGraph B A C).finsetWalkLength 2
            (Sum.inr a₁) (Sum.inr a₂)) : ℝ) := by
      intro a₁ a₂
      have h2 := Finset.two_mul_sub_le_card_finsetWalkLength_two_inr
        (A := B) (B := A) (C := C) (b₁ := a₁) (b₂ := a₂) (hdeg_inr a₁) (hdeg_inr a₂)
      have hB_real : (#B : ℝ) = (#A : ℝ) := by exact_mod_cast hcard
      linarith
    have heven := Finset.card_sub_mul_le_pow_of_even_walks (A := B) (B := A) (C := C)
      (by decide : Even 2) hwalk
    have hC_sq_lt : (#C : ℝ) ^ 2 < ((1 : ℝ) / 6) ^ 2 * (#(A - A) : ℝ) * (#A : ℝ) := by
      have hpow : (#C : ℝ) ^ 2 < (((1 : ℝ) / 6) * (κ ^ ((1 : ℝ) / 2)) * (#A : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ hsat (Nat.cast_nonneg _) (by decide)
      have hsq : (((1 : ℝ) / 6) * (κ ^ ((1 : ℝ) / 2)) * (#A : ℝ)) ^ 2 =
          ((1 : ℝ) / 6) ^ 2 * (#(A - A) : ℝ) * (#A : ℝ) := by
        calc (((1 : ℝ) / 6) * (κ ^ ((1 : ℝ) / 2)) * (#A : ℝ)) ^ 2
            = ((1 : ℝ) / 6) ^ 2 * ((κ ^ ((1 : ℝ) / 2)) ^ 2) * (#A : ℝ) ^ 2 := by ring
          _ = ((1 : ℝ) / 6) ^ 2 * κ * (#A : ℝ) ^ 2 := by rw [rpow_two_eq hκ_pos.le]
          _ = ((1 : ℝ) / 6) ^ 2 * (κ * (#A : ℝ)) * (#A : ℝ) := by ring
          _ = ((1 : ℝ) / 6) ^ 2 * (#(A - A) : ℝ) * (#A : ℝ) := by
              rw [div_mul_cancel₀ _ hn_pos.ne']
      linarith
    exfalso
    have hprod_pos : 0 < (#(A - A) : ℝ) * (#A : ℝ) := by positivity
    nlinarith [heven, hC_sq_lt]

/-- **Difference-Set Small-Subset Lower Bound** (Fox, Luo, Pham, and Zhou, `arXiv:2210.07196`,
Proposition 2.3): there exists an absolute constant `c > 0` (specifically `c = 1 / 6`) such that
for every nonempty finite subset `A` of an additive commutative group `G` and every integer
`s ≥ 1`, there exists a subset `A_s ⊆ A` of cardinality at most `s` satisfying
`#(A - A_s) ≥ c * min ((#(A - A) / #A) ^ (1 / 2)) s * #A`. -/
theorem exists_subset_card_le_card_sub_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G),
        A.Nonempty → ∀ s : ℕ, 1 ≤ s →
        ∃ A_s ⊆ A, #A_s ≤ s ∧
          c * min (((#(A - A) : ℝ) / (#A : ℝ)) ^ ((1 : ℝ) / 2)) (s : ℝ) * (#A : ℝ) ≤
            (#(A - A_s) : ℝ) := by
  refine ⟨(1 : ℝ) / 6, by norm_num, fun A hA s hs ↦ ?_⟩
  obtain ⟨A_s, hA_s, hAs_le, hge⟩ :=
    exists_subset_card_le_card_add_ge_of_diff A (-A) hA (Finset.card_neg A) s hs
  have hneg_add : #((-A) + A_s) = #(A - A_s) := by
    have hset : (-A) + A_s = -(A - A_s) := by
      ext x
      simp only [Finset.mem_add, Finset.mem_sub, Finset.mem_neg]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
        exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by abel⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨-a, ⟨a, ha, rfl⟩, b, hb, by abel⟩
    rw [hset, Finset.card_neg]
  rw [hneg_add] at hge
  exact ⟨A_s, hA_s, hAs_le, hge⟩

/-- **Sumset Lower Bound Controlled by Difference Set** (Fox, Luo, Pham, and Zhou,
`arXiv:2210.07196`, Proposition 2.3 remark): there exists an absolute constant `c > 0`
(specifically `c = 1 / 6`) such that for every nonempty finite subset `A` of an additive
commutative group `G` and every integer `s ≥ 1`, there exists a subset `A_s ⊆ A` of cardinality
at most `s` satisfying `#(A + A_s) ≥ c * min ((#(A - A) / #A) ^ (1 / 2)) s * #A`. -/
theorem exists_subset_card_le_card_add_ge_of_sub :
    ∃ c : ℝ, 0 < c ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G),
        A.Nonempty → ∀ s : ℕ, 1 ≤ s →
        ∃ A_s ⊆ A, #A_s ≤ s ∧
          c * min (((#(A - A) : ℝ) / (#A : ℝ)) ^ ((1 : ℝ) / 2)) (s : ℝ) * (#A : ℝ) ≤
            (#(A + A_s) : ℝ) :=
  ⟨(1 : ℝ) / 6, by norm_num, fun A hA s hs ↦
    exists_subset_card_le_card_add_ge_of_diff A A hA rfl s hs⟩

end DifferenceSetLowerBounds

/-! ### High-Dimensional Grid Upper-Bound Construction (Proposition 2.4) -/

section ExponentUpperBound

private def expBlockI (t : ℕ) : Finset ℤ :=
  Finset.Ico (0 : ℤ) ((4 * t ^ 2 : ℕ) : ℤ)

private def expBlockB (t : ℕ) : Finset ℤ :=
  ((Finset.range (4 * t)).image (fun j : ℕ ↦ (j : ℤ) * ((4 * t : ℕ) : ℤ))) ∪
    ((Finset.range (4 * t)).image (fun j : ℕ ↦ ((16 * t ^ 2 : ℕ) : ℤ) - (j : ℤ)))

private def expBlock (t : ℕ) : Finset ℤ :=
  expBlockI t ∪ expBlockB t

private lemma card_expBlockI (t : ℕ) : #(expBlockI t) = 4 * t ^ 2 :=
  card_Ico_zero_nat (4 * t ^ 2)

private lemma card_expBlockB {t : ℕ} (ht : 1 ≤ t) : #(expBlockB t) = 8 * t := by
  have hk_pos : (0 : ℤ) < ((4 * t : ℕ) : ℤ) := by positivity
  have h1 : #((Finset.range (4 * t)).image (fun j : ℕ ↦ (j : ℤ) * ((4 * t : ℕ) : ℤ))) =
      4 * t := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (4 * t)
    · intro a b hab
      exact Nat.cast_injective (mul_right_cancel₀ hk_pos.ne' hab)
  have h2 : #((Finset.range (4 * t)).image (fun j : ℕ ↦ ((16 * t ^ 2 : ℕ) : ℤ) - (j : ℤ))) =
      4 * t := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (4 * t)
    · intro a b hab
      have hsub : (a : ℤ) = (b : ℤ) := by linarith
      exact Nat.cast_injective hsub
  have hdisj : Disjoint
      ((Finset.range (4 * t)).image (fun j : ℕ ↦ (j : ℤ) * ((4 * t : ℕ) : ℤ)))
      ((Finset.range (4 * t)).image (fun j : ℕ ↦ ((16 * t ^ 2 : ℕ) : ℤ) - (j : ℤ))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j₂, hj₂, heq⟩
    rw [Finset.mem_range] at hj₁ hj₂
    have hj₁_le : (j₁ : ℤ) ≤ 4 * (t : ℤ) - 1 := by omega
    have hj₂_le : (j₂ : ℤ) ≤ 4 * (t : ℤ) - 1 := by omega
    have hmul : (j₁ : ℤ) * ((4 * t : ℕ) : ℤ) ≤ (4 * (t : ℤ) - 1) * (4 * (t : ℤ)) := by
      push_cast
      nlinarith
    push_cast at hmul heq
    nlinarith
  rw [expBlockB, Finset.card_union_of_disjoint hdisj, h1, h2]
  ring

private lemma expBlock_subset_Icc (t : ℕ) :
    expBlock t ⊆ Finset.Icc (0 : ℤ) ((16 * t ^ 2 : ℕ) : ℤ) := by
  intro x hx
  rw [Finset.mem_Icc]
  rcases Finset.mem_union.mp hx with hxI | hxB
  · rw [expBlockI, Finset.mem_Ico] at hxI
    push_cast at hxI ⊢
    constructor <;> nlinarith
  · rcases Finset.mem_union.mp hxB with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      push_cast
      constructor <;> nlinarith
    · rcases Finset.mem_image.mp hx2 with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      push_cast
      constructor <;> nlinarith

private lemma card_expBlock_ge {t : ℕ} (ht : 10 ≤ t) :
    4 * t ^ 2 + 4 * t ≤ #(expBlock t) := by
  let B₂ := (Finset.range (4 * t)).image (fun j : ℕ ↦ ((16 * t ^ 2 : ℕ) : ℤ) - (j : ℤ))
  have hsub : expBlockI t ∪ B₂ ⊆ expBlock t :=
    Finset.union_subset_union_right Finset.subset_union_right
  have hdisj : Disjoint (expBlockI t) B₂ := by
    rw [Finset.disjoint_left]
    intro x hxI hx2
    rw [expBlockI, Finset.mem_Ico] at hxI
    rcases Finset.mem_image.mp hx2 with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    push_cast at hxI
    nlinarith
  have hB₂ : #B₂ = 4 * t := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range (4 * t)
    · intro a b hab
      have hsub' : (a : ℤ) = (b : ℤ) := by linarith
      exact Nat.cast_injective hsub'
  calc 4 * t ^ 2 + 4 * t = #(expBlockI t) + #B₂ := by rw [card_expBlockI, hB₂]
    _ = #(expBlockI t ∪ B₂) := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ #(expBlock t) := Finset.card_le_card hsub

private lemma card_expBlock_le {t : ℕ} (ht : 1 ≤ t) :
    #(expBlock t) ≤ 4 * t ^ 2 + 8 * t := by
  calc #(expBlock t) ≤ #(expBlockI t) + #(expBlockB t) := Finset.card_union_le _ _
    _ = 4 * t ^ 2 + 8 * t := by rw [card_expBlockI, card_expBlockB ht]

private lemma expBlock_add_self {t : ℕ} (ht : 10 ≤ t) :
    expBlock t + expBlock t = Finset.Icc (0 : ℤ) ((32 * t ^ 2 : ℕ) : ℤ) := by
  apply Finset.Subset.antisymm
  · intro z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx' := Finset.mem_Icc.mp (expBlock_subset_Icc t hx)
    have hy' := Finset.mem_Icc.mp (expBlock_subset_Icc t hy)
    rw [Finset.mem_Icc]
    push_cast at hx' hy' ⊢
    constructor <;> linarith
  · intro z hz
    rw [Finset.mem_Icc] at hz
    push_cast at hz
    set k : ℕ := 4 * t
    set m : ℕ := 16 * t ^ 2
    have hm_eq : (m : ℤ) = (k : ℤ) * (k : ℤ) := by
      dsimp [m, k]
      ring
    have hk_pos : 0 < k := by dsimp [k]; omega
    by_cases hz_le : z ≤ (m : ℤ)
    · by_cases hz_eq : z = (m : ℤ)
      · subst hz_eq
        have h0 : (0 : ℤ) ∈ expBlock t :=
          Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨le_rfl, by positivity⟩)
        have hm_mem : (m : ℤ) ∈ expBlock t := by
          refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, by simp [m]⟩
        exact Finset.mem_add.mpr ⟨0, h0, (m : ℤ), hm_mem, zero_add _⟩
      · have hz_lt : z < (m : ℤ) := lt_of_le_of_ne hz_le hz_eq
        set u : ℕ := z.toNat
        have hu_eq : (u : ℤ) = z := Int.toNat_of_nonneg hz.1
        have hu_lt : u < k * k := by
          have hcast : (u : ℤ) < ((k * k : ℕ) : ℤ) := by
            push_cast
            linarith [hm_eq]
          exact Nat.cast_lt.mp hcast
        set j₁ : ℕ := u / k
        set r : ℕ := u % k
        have hj₁_lt : j₁ < k := Nat.div_lt_of_lt_mul hu_lt
        have hr_lt : r < k := Nat.mod_lt u hk_pos
        have hr_mem : (r : ℤ) ∈ expBlock t := by
          refine Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨Nat.cast_nonneg r, ?_⟩)
          have hr_bound : r < 4 * t ^ 2 := by
            dsimp [k] at hr_lt
            nlinarith
          exact_mod_cast hr_bound
        have hj₁_mem : (j₁ : ℤ) * (k : ℤ) ∈ expBlock t := by
          refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          exact Finset.mem_image.mpr ⟨j₁, Finset.mem_range.mpr hj₁_lt, rfl⟩
        refine Finset.mem_add.mpr ⟨(r : ℤ), hr_mem, (j₁ : ℤ) * (k : ℤ), hj₁_mem, ?_⟩
        have hdiv : (r : ℤ) + (j₁ : ℤ) * (k : ℤ) = (u : ℤ) := by
          have hnat : r + j₁ * k = u := by
            rw [Nat.mul_comm]
            exact Nat.mod_add_div u k
          exact_mod_cast hnat
        linarith
    · push Not at hz_le
      by_cases hz_hi : z ≤ 2 * (m : ℤ) - (k : ℤ)
      · set w : ℕ := (z - (m : ℤ)).toNat
        have hw_eq : (w : ℤ) = z - (m : ℤ) := Int.toNat_of_nonneg (by linarith)
        have hw_le : w ≤ (k - 1) * k := by
          have hcast : (w : ℤ) ≤ (((k - 1) * k : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub hk_pos]
            push_cast
            nlinarith [hm_eq]
          exact Nat.cast_le.mp hcast
        set j₁ : ℕ := (w + k - 1) / k
        have hj₁_lt : j₁ < k := by
          have hmul : (k - 1) * k + k = k * k := by
            cases k with
            | zero => omega
            | succ k' =>
              have : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
              rw [this]
              ring
          have hlt : w + k - 1 < k * k := by
            have h1 : w + k - 1 < w + k := by omega
            linarith [hw_le, hmul]
          exact Nat.div_lt_of_lt_mul hlt
        have hw_le_mul : w ≤ j₁ * k := by
          have hlt : w + k - 1 < j₁ * k + k := by
            calc w + k - 1 < k * ((w + k - 1) / k + 1) := Nat.lt_mul_div_succ (w + k - 1) hk_pos
              _ = j₁ * k + k := by dsimp [j₁]; ring
          omega
        have hj₂_lt : j₁ * k - w < k := by
          have hmul_le : j₁ * k ≤ w + k - 1 := by
            rw [Nat.mul_comm]
            exact Nat.mul_div_le (w + k - 1) k
          have hsub : (j₁ * k - w) + w = j₁ * k := Nat.sub_add_cancel hw_le_mul
          have h1 : w + k - 1 < w + k := by omega
          linarith
        have hj₁_mem : (j₁ : ℤ) * (k : ℤ) ∈ expBlock t := by
          refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          exact Finset.mem_image.mpr ⟨j₁, Finset.mem_range.mpr hj₁_lt, rfl⟩
        have hj₂_mem : (m : ℤ) - ((j₁ * k - w : ℕ) : ℤ) ∈ expBlock t := by
          refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr ⟨j₁ * k - w, Finset.mem_range.mpr hj₂_lt, rfl⟩
        refine Finset.mem_add.mpr
          ⟨(j₁ : ℤ) * (k : ℤ), hj₁_mem, (m : ℤ) - ((j₁ * k - w : ℕ) : ℤ), hj₂_mem, ?_⟩
        have hj₂_cast : ((j₁ * k - w : ℕ) : ℤ) = (j₁ : ℤ) * (k : ℤ) - (w : ℤ) := by
          rw [Nat.cast_sub hw_le_mul, Nat.cast_mul]
        linarith
      · push Not at hz_hi
        set j₂ : ℕ := (2 * (m : ℤ) - z).toNat
        have hj₂_eq : (j₂ : ℤ) = 2 * (m : ℤ) - z := by
          refine Int.toNat_of_nonneg ?_
          dsimp [m] at hz ⊢
          linarith
        have hj₂_lt : j₂ < k := by
          have hcast : (j₂ : ℤ) < (k : ℤ) := by linarith
          exact Nat.cast_lt.mp hcast
        have hm_mem : (m : ℤ) ∈ expBlock t := by
          refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, by dsimp [m]; simp⟩
        have hj₂_mem : (m : ℤ) - (j₂ : ℤ) ∈ expBlock t := by
          refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.mpr ⟨j₂, Finset.mem_range.mpr hj₂_lt, rfl⟩
        refine Finset.mem_add.mpr ⟨(m : ℤ), hm_mem, (m : ℤ) - (j₂ : ℤ), hj₂_mem, ?_⟩
        linarith

private lemma expBlock_add_mem_Icc_of_not_both_mem_B {t : ℕ} {x y : ℤ}
    (hx : x ∈ expBlock t) (hy : y ∈ expBlock t)
    (hnot : ¬(x ∈ expBlockB t ∧ y ∈ expBlockB t)) :
    x + y ∈ Finset.Icc (0 : ℤ) ((20 * t ^ 2 : ℕ) : ℤ) := by
  have hx_bound := Finset.mem_Icc.mp (expBlock_subset_Icc t hx)
  have hy_bound := Finset.mem_Icc.mp (expBlock_subset_Icc t hy)
  rw [Finset.mem_Icc]
  push_cast at hx_bound hy_bound ⊢
  rcases Finset.mem_union.mp hx with hxI | hxB
  · rw [expBlockI, Finset.mem_Ico] at hxI
    push_cast at hxI
    constructor <;> linarith
  · rcases Finset.mem_union.mp hy with hyI | hyB
    · rw [expBlockI, Finset.mem_Ico] at hyI
      push_cast at hyI
      constructor <;> linarith
    · exact False.elim (hnot ⟨hxB, hyB⟩)

private lemma card_piFinset_coord_mem_B {d t : ℕ} (ht : 1 ≤ t)
    (A : Finset (Fin d → ℤ)) (hA : ∀ x, x ∈ A ↔ ∀ i, x i ∈ expBlock t) (i : Fin d) :
    #(A.filter (fun b ↦ b i ∈ expBlockB t)) * #(expBlock t) = (8 * t) * #A := by
  classical
  let Ai := A.filter (fun b ↦ b i ∈ expBlockB t)
  let Rest := Fintype.piFinset (fun _ : {j : Fin d // j ≠ i} ↦ expBlock t)
  have hequiv1 : ↥Ai ≃ ↥(expBlockB t) × ↥Rest :=
    { toFun := fun b ↦
        ⟨⟨b.1 i, (Finset.mem_filter.mp b.2).2⟩,
          ⟨fun j ↦ b.1 j.1, Fintype.mem_piFinset.mpr fun j ↦
            (hA b.1).mp (Finset.mem_filter.mp b.2).1 j.1⟩⟩
      invFun := fun p ↦
        ⟨fun j ↦ if h : j = i then p.1.1 else p.2.1 ⟨j, h⟩,
          Finset.mem_filter.mpr ⟨(hA _).mpr fun j ↦ by
            by_cases h : j = i
            · simp only [h, ↓reduceDIte]
              exact Finset.mem_union_right _ p.1.2
            · simp [h, Fintype.mem_piFinset.mp p.2.2 ⟨j, h⟩],
            by simp [p.1.2]⟩⟩
      left_inv := fun b ↦ by
        ext j
        by_cases h : j = i <;> simp [h]
      right_inv := fun p ↦
        Prod.ext (Subtype.ext (by simp)) (Subtype.ext (funext fun j ↦ by simp [j.2])) }
  have hequiv2 : ↥A ≃ ↥(expBlock t) × ↥Rest :=
    { toFun := fun b ↦
        ⟨⟨b.1 i, (hA b.1).mp b.2 i⟩,
          ⟨fun j ↦ b.1 j.1, Fintype.mem_piFinset.mpr fun j ↦
            (hA b.1).mp b.2 j.1⟩⟩
      invFun := fun p ↦
        ⟨fun j ↦ if h : j = i then p.1.1 else p.2.1 ⟨j, h⟩,
          (hA _).mpr fun j ↦ by
            by_cases h : j = i
            · simp [h, p.1.2]
            · simp [h, Fintype.mem_piFinset.mp p.2.2 ⟨j, h⟩]⟩
      left_inv := fun b ↦ by
        ext j
        by_cases h : j = i <;> simp [h]
      right_inv := fun p ↦
        Prod.ext (Subtype.ext (by simp)) (Subtype.ext (funext fun j ↦ by simp [j.2])) }
  have hAi_card : #Ai = #(expBlockB t) * #Rest := by
    simpa [Fintype.card_coe] using Fintype.card_congr hequiv1
  have hA_card : #A = #(expBlock t) * #Rest := by
    simpa [Fintype.card_coe] using Fintype.card_congr hequiv2
  change #Ai * #(expBlock t) = (8 * t) * #A
  rw [hAi_card, hA_card, card_expBlockB ht]
  ring

private lemma card_add_sdiff_box_le {G ι : Type*} [AddCommGroup G] [DecidableEq G] [Fintype ι]
    {t N : ℕ} (A Box : Finset G) (P : G → ι → Prop) [DecidableRel P]
    (hBset : ∀ x ∈ A, ∀ y ∈ A, (∀ j : ι, ¬(P x j ∧ P y j)) → x + y ∈ Box)
    (hBset_card : ∀ i : ι, #(A.filter (fun b ↦ P b i)) * N = (8 * t) * #A)
    {A_s : Finset G} (hA_s : A_s ⊆ A) :
    #((A + A_s) \ Box) * N ≤ #A_s * Fintype.card ι * (8 * t) * #A := by
  have hsingle_card : ∀ a ∈ A, #((A + {a}) \ Box) ≤ ∑ i : ι, #(A.filter (fun b ↦ P b i)) := by
    intro a ha
    have hsub : (A + {a}) \ Box ⊆
        Finset.univ.biUnion (fun i : ι ↦ (A.filter (fun b ↦ P b i)) + {a}) := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      rcases Finset.mem_add.mp hy.1 with ⟨b, hb, u, hu, rfl⟩
      rw [Finset.mem_singleton] at hu
      rw [hu] at hy ⊢
      have hex : ∃ i : ι, P b i ∧ P a i := by
        by_contra hall
        push Not at hall
        exact hy.2 (hBset b hb a ha fun j hj ↦ hall j hj.1 hj.2)
      rcases hex with ⟨i, hbi, _⟩
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      exact Finset.add_mem_add (Finset.mem_filter.mpr ⟨hb, hbi⟩) (Finset.mem_singleton_self a)
    calc #((A + {a}) \ Box)
        ≤ ∑ i : ι, #((A.filter (fun b ↦ P b i)) + {a}) :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ i : ι, #(A.filter (fun b ↦ P b i)) :=
          Finset.sum_congr rfl fun i _ ↦ card_add_singleton _ a
  have hsingle : ∀ a ∈ A, #((A + {a}) \ Box) * N ≤ Fintype.card ι * (8 * t) * #A := by
    intro a ha
    calc #((A + {a}) \ Box) * N
        ≤ (∑ i : ι, #(A.filter (fun b ↦ P b i))) * N :=
          Nat.mul_le_mul_right N (hsingle_card a ha)
      _ = ∑ i : ι, #(A.filter (fun b ↦ P b i)) * N := by rw [Finset.sum_mul]
      _ = ∑ _i : ι, (8 * t) * #A := Finset.sum_congr rfl fun i _ ↦ hBset_card i
      _ = Fintype.card ι * (8 * t) * #A := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          ring
  have hunion_sub : (A + A_s) \ Box ⊆ A_s.biUnion (fun a ↦ (A + {a}) \ Box) := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    rcases Finset.mem_add.mp hy.1 with ⟨b, hb, a, ha, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_sdiff.mpr ⟨?_, hy.2⟩⟩
    exact Finset.add_mem_add hb (Finset.mem_singleton_self a)
  have hunion_card : #((A + A_s) \ Box) ≤ ∑ a ∈ A_s, #((A + {a}) \ Box) :=
    (Finset.card_le_card hunion_sub).trans Finset.card_biUnion_le
  calc #((A + A_s) \ Box) * N
      ≤ (∑ a ∈ A_s, #((A + {a}) \ Box)) * N := Nat.mul_le_mul_right N hunion_card
    _ = ∑ a ∈ A_s, #((A + {a}) \ Box) * N := by rw [Finset.sum_mul]
    _ ≤ ∑ _a ∈ A_s, Fintype.card ι * (8 * t) * #A :=
        Finset.sum_le_sum fun a ha ↦ hsingle a (hA_s ha)
    _ = #A_s * Fintype.card ι * (8 * t) * #A := by
        rw [Finset.sum_const, smul_eq_mul]
        ring

private lemma pow_five_zero_zero_five_add_le {d : ℕ} (hd : 1 ≤ d) :
    (5.005 : ℝ) ^ d + (0.005 : ℝ) ^ d ≤ (5.01 : ℝ) ^ d := by
  have h501 : (5.01 : ℝ) = 5.005 + 0.005 := by norm_num
  rw [h501]
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have hpos1 : (0 : ℝ) ≤ (5.005 : ℝ) ^ k := by positivity
    have hpos2 : (0 : ℝ) ≤ (0.005 : ℝ) ^ k := by positivity
    calc (5.005 : ℝ) ^ (k + 1) + (0.005 : ℝ) ^ (k + 1)
        = 5.005 * (5.005 : ℝ) ^ k + 0.005 * (0.005 : ℝ) ^ k := by ring
      _ ≤ (5.005 + 0.005) * ((5.005 : ℝ) ^ k + (0.005 : ℝ) ^ k) := by nlinarith
      _ ≤ (5.005 + 0.005) * (5.005 + 0.005) ^ k :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (5.005 + 0.005) ^ (k + 1) := by ring

private lemma pow_five_zero_one_le_rpow (d : ℕ) :
    (5.01 : ℝ) ^ d ≤ ((7.995 : ℝ) ^ d) ^ ((1 : ℝ) / 1.29) := by
  have hbase : (5.01 : ℝ) ^ (129 : ℕ) ≤ (7.995 : ℝ) ^ (100 : ℕ) := by norm_num
  have hpow_d : ((5.01 : ℝ) ^ d) ^ (129 : ℕ) ≤ ((7.995 : ℝ) ^ d) ^ (100 : ℕ) := by
    have h0 := pow_le_pow_left₀ (by positivity) hbase d
    rwa [← pow_mul, ← pow_mul, mul_comm 129 d, mul_comm 100 d, pow_mul, pow_mul] at h0
  have hpow_r : (((5.01 : ℝ) ^ d) ^ (129 : ℕ)) ^ ((1 : ℝ) / 129) ≤
      (((7.995 : ℝ) ^ d) ^ (100 : ℕ)) ^ ((1 : ℝ) / 129) :=
    Real.rpow_le_rpow (by positivity) hpow_d (by norm_num)
  rw [← Real.rpow_natCast ((5.01 : ℝ) ^ d), ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast ((7.995 : ℝ) ^ d), ← Real.rpow_mul (by positivity)] at hpow_r
  have h1 : ((129 : ℕ) : ℝ) * ((1 : ℝ) / 129) = 1 := by norm_num
  have h2 : ((100 : ℕ) : ℝ) * ((1 : ℝ) / 129) = (1 : ℝ) / 1.29 := by norm_num
  rw [h1, Real.rpow_one, h2] at hpow_r
  exact hpow_r

private lemma s_le_threshold_of_rpow_log {d t : ℕ} (hd : 1 ≤ d) (ht : 4000 ≤ t)
    (ht_ceil : 48 * (d : ℝ) ^ 4 / (0.005 : ℝ) ^ (4 * d) ≤ (t : ℝ) ^ 3)
    {n κ s : ℝ} (hn1 : 1 ≤ n) (hn_ub : n ≤ (3 * (t : ℝ)) ^ (2 * d))
    (hκ : (7 : ℝ) ^ d ≤ κ) (hs : s ≤ n ^ ((Real.log 7 / 8) / Real.log κ)) :
    s ≤ (t : ℝ) * (0.005 : ℝ) ^ d / (2 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog7_pos : 0 < Real.log 7 := Real.log_pos (by norm_num)
  have hlog_κ : (d : ℝ) * Real.log 7 ≤ Real.log κ := by
    have hpow := Real.log_le_log (by positivity) hκ
    rwa [Real.log_pow] at hpow
  have hexp_le : (Real.log 7 / 8) / Real.log κ ≤ 1 / (8 * (d : ℝ)) := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hlog_κ) (by positivity)]
    nlinarith
  have hs_upper : s ≤ (3 * (t : ℝ)) ^ ((1 : ℝ) / 4) := by
    calc s ≤ n ^ ((Real.log 7 / 8) / Real.log κ) := hs
      _ ≤ n ^ (1 / (8 * (d : ℝ))) := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
      _ ≤ ((3 * (t : ℝ)) ^ (2 * d)) ^ (1 / (8 * (d : ℝ))) :=
          Real.rpow_le_rpow (by positivity) hn_ub (by positivity)
      _ = (3 * (t : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
          field_simp
          norm_num
  have hpow4 : 3 * (t : ℝ) ≤ ((t : ℝ) * (0.005 : ℝ) ^ d / (2 * (d : ℝ))) ^ (4 : ℕ) := by
    have hnum : 48 * (d : ℝ) ^ 4 ≤ (t : ℝ) ^ 3 * (0.005 : ℝ) ^ (4 * d) := by
      rwa [div_le_iff₀ (by positivity)] at ht_ceil
    have hrewrite : ((t : ℝ) * (0.005 : ℝ) ^ d / (2 * (d : ℝ))) ^ (4 : ℕ) =
        ((t : ℝ) ^ 4 * ((0.005 : ℝ) ^ d) ^ (4 : ℕ)) / (16 * (d : ℝ) ^ 4) := by
      ring
    rw [hrewrite, ← pow_mul, mul_comm d 4, le_div_iff₀ (by positivity)]
    nlinarith
  have hrpow4 := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrpow4
  have h4 : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by norm_num
  rw [h4, Real.rpow_one] at hrpow4
  exact hs_upper.trans hrpow4

/-- **Upper Bound on the Optimal Doubling Exponent** (Fox, Luo, Pham, and Zhou,
`arXiv:2210.07196`, Proposition 2.4): there exists an absolute constant `c > 0` such that for
every dimension `d ≥ 1` and every `M₀ : ℕ`, there exist `n ≥ M₀` and a finite subset
`A ⊆ (Fin d → ℤ)` of cardinality `n` with doubling `κ = #(A + A) / #A ≥ 7 ^ d` such that for
every `0 ≤ s ≤ n ^ (c / Real.log κ)` and every subset `A_s ⊆ A` with `#A_s ≤ s`,
`#(A + A_s) ≤ min (κ ^ (1 / 1.29)) s * #A`. -/
theorem exists_finset_intVec_small_subset_upper :
    ∃ c : ℝ, 0 < c ∧
      ∀ d : ℕ, 1 ≤ d → ∀ M₀ : ℕ,
        ∃ n : ℕ, M₀ ≤ n ∧
          ∃ A : Finset (Fin d → ℤ),
            #A = n ∧
            let κ : ℝ := (#(A + A) : ℝ) / (#A : ℝ)
            ((7 : ℝ) ^ d ≤ κ) ∧
            ∀ s : ℝ, 0 ≤ s → s ≤ (n : ℝ) ^ (c / Real.log κ) →
              ∀ A_s ⊆ A, (#A_s : ℝ) ≤ s →
                (#(A + A_s) : ℝ) ≤ min (κ ^ ((1 : ℝ) / 1.29)) s * (#A : ℝ) := by
  have hlog7_pos : 0 < Real.log 7 := Real.log_pos (by norm_num)
  refine ⟨Real.log 7 / 8, by positivity, fun d hd M₀ ↦ ?_⟩
  let t : ℕ := max (max 4000 M₀) (Nat.ceil (48 * (d : ℝ) ^ 4 / (0.005 : ℝ) ^ (4 * d)) + 1)
  have ht_ge_4000 : 4000 ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht_ge_M₀ : M₀ ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht_ge_ceil : 48 * (d : ℝ) ^ 4 / (0.005 : ℝ) ^ (4 * d) ≤ (t : ℝ) ^ 3 := by
    have hceil_nat : Nat.ceil (48 * (d : ℝ) ^ 4 / (0.005 : ℝ) ^ (4 * d)) ≤ t :=
      (Nat.le_succ _).trans (le_max_right _ _)
    have h1 : 48 * (d : ℝ) ^ 4 / (0.005 : ℝ) ^ (4 * d) ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil_nat)
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 4000) ht_ge_4000
    nlinarith [sq_nonneg ((t : ℝ) - 1)]
  let A : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d ↦ expBlock t)
  have hA_mem : ∀ x, x ∈ A ↔ ∀ i, x i ∈ expBlock t := fun x ↦ Fintype.mem_piFinset
  have hA_card : #A = #(expBlock t) ^ d := by simp [A]
  have hAA_eq : A + A = Fintype.piFinset (fun _ : Fin d ↦ expBlock t + expBlock t) := by
    ext x
    rw [Fintype.mem_piFinset]
    constructor
    · rintro hx i
      rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
      exact Finset.add_mem_add ((hA_mem a).mp ha i) ((hA_mem b).mp hb i)
    · intro hx
      choose a ha b hb hab using fun i ↦ Finset.mem_add.mp (hx i)
      exact Finset.mem_add.mpr ⟨a, (hA_mem a).mpr ha, b, (hA_mem b).mpr hb, funext hab⟩
  have hAA_card : #(A + A) = (32 * t ^ 2 + 1) ^ d := by
    rw [hAA_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      expBlock_add_self (le_trans (by decide : 10 ≤ 4000) ht_ge_4000),
      card_Icc_zero_nat (32 * t ^ 2)]
  have ht_real : (4000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_4000
  have hblock_ge_r : (4 : ℝ) * (t : ℝ) ^ 2 + 4 * (t : ℝ) ≤ (#(expBlock t) : ℝ) := by
    exact_mod_cast card_expBlock_ge (le_trans (by decide : 10 ≤ 4000) ht_ge_4000)
  have hblock_le_r : (#(expBlock t) : ℝ) ≤ 4 * (t : ℝ) ^ 2 + 8 * (t : ℝ) := by
    exact_mod_cast card_expBlock_le (le_trans (by decide : 1 ≤ 4000) ht_ge_4000)
  have hblock_pos : (0 : ℝ) < (#(expBlock t) : ℝ) := by nlinarith
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    rw [hA_card]
    push_cast
    exact pow_pos hblock_pos d
  have hκ_ge_base : (7.995 : ℝ) ^ d ≤ (#(A + A) : ℝ) / (#A : ℝ) := by
    rw [hAA_card, hA_card]
    push_cast
    rw [← div_pow]
    refine pow_le_pow_left₀ (by norm_num) ?_ d
    rw [le_div_iff₀ hblock_pos]
    nlinarith
  have hκ_ge_seven : (7 : ℝ) ^ d ≤ (#(A + A) : ℝ) / (#A : ℝ) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num) d).trans hκ_ge_base
  refine ⟨#A, ?_, A, rfl, hκ_ge_seven, ?_⟩
  · have hblock_ge : t ≤ #(expBlock t) := by
      have hge := card_expBlock_ge (le_trans (by decide : 10 ≤ 4000) ht_ge_4000)
      nlinarith
    calc M₀ ≤ t := ht_ge_M₀
      _ ≤ #(expBlock t) := hblock_ge
      _ = #(expBlock t) ^ 1 := (pow_one _).symm
      _ ≤ #(expBlock t) ^ d := Nat.pow_le_pow_right (le_trans (by omega) hblock_ge) hd
      _ = #A := hA_card.symm
  · intro s hs_nonneg hs_le A_s hA_s hAs_card
    have hbound1 : (#(A + A_s) : ℝ) ≤ s * (#A : ℝ) := by
      by_cases hs_lt : s < 1
      · have hAs_zero : #A_s = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ (#A_s : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          linarith
        rw [Finset.card_eq_zero.mp hAs_zero]
        simp [mul_nonneg hs_nonneg (Nat.cast_nonneg _)]
      · push Not at hs_lt
        have hmul : (#(A + A_s) : ℝ) ≤ (#A_s : ℝ) * (#A : ℝ) := by
          exact_mod_cast (card_add_le_mul A A_s).trans_eq (Nat.mul_comm _ _)
        exact hmul.trans (mul_le_mul_of_nonneg_right hAs_card (Nat.cast_nonneg _))
    have hbound2 : (#(A + A_s) : ℝ) ≤
        ((#(A + A) : ℝ) / (#A : ℝ)) ^ ((1 : ℝ) / 1.29) * (#A : ℝ) := by
      let Box := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (0 : ℤ) ((20 * t ^ 2 : ℕ) : ℤ))
      have hBox_mem : ∀ x, x ∈ Box ↔ ∀ i, x i ∈ Finset.Icc (0 : ℤ) ((20 * t ^ 2 : ℕ) : ℤ) :=
        fun x ↦ Fintype.mem_piFinset
      have hBox_card : #Box = (20 * t ^ 2 + 1) ^ d := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          card_Icc_zero_nat (20 * t ^ 2)]
      have hsplit : (#(A + A_s) : ℝ) ≤ (#Box : ℝ) + (#((A + A_s) \ Box) : ℝ) := by
        have hsub : A + A_s ⊆ Box ∪ ((A + A_s) \ Box) := fun x hx ↦
          by_cases (fun h : x ∈ Box ↦ Finset.mem_union_left _ h)
            (fun h ↦ Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩))
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Box ((A + A_s) \ Box))
      have hBset : ∀ x ∈ A, ∀ y ∈ A, (∀ j : Fin d, ¬(x j ∈ expBlockB t ∧ y j ∈ expBlockB t)) →
          x + y ∈ Box := by
        intro x hx y hy hall
        exact (hBox_mem _).mpr fun j ↦
          expBlock_add_mem_Icc_of_not_both_mem_B ((hA_mem x).mp hx j) ((hA_mem y).mp hy j) (hall j)
      have hsdiff_mul : #((A + A_s) \ Box) * #(expBlock t) ≤ #A_s * d * (8 * t) * #A := by
        simpa using card_add_sdiff_box_le A Box (fun b i ↦ b i ∈ expBlockB t) hBset
          (card_piFinset_coord_mem_B (le_trans (by decide : 1 ≤ 4000) ht_ge_4000) A hA_mem) hA_s
      have hsdiff_r : (#((A + A_s) \ Box) : ℝ) ≤
          (#A_s : ℝ) * (d : ℝ) * (8 * (t : ℝ)) / (#(expBlock t) : ℝ) * (#A : ℝ) := by
        have hcast : (#((A + A_s) \ Box) : ℝ) * (#(expBlock t) : ℝ) ≤
            (#A_s : ℝ) * (d : ℝ) * (8 * (t : ℝ)) * (#A : ℝ) := by
          exact_mod_cast hsdiff_mul
        rw [div_mul_eq_mul_div, le_div_iff₀ hblock_pos]
        exact hcast
      have hterm1 : (#Box : ℝ) ≤ (5.005 : ℝ) ^ d * (#A : ℝ) := by
        rw [hBox_card, hA_card]
        push_cast
        rw [← div_le_iff₀ (pow_pos hblock_pos d), ← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        rw [div_le_iff₀ hblock_pos]
        nlinarith
      have hA_ge_one : (1 : ℝ) ≤ (#A : ℝ) := by
        have : 1 ≤ #A := by
          rw [hA_card]
          exact Nat.one_le_pow d _ (by
            have hge := card_expBlock_ge (le_trans (by decide : 10 ≤ 4000) ht_ge_4000)
            omega)
        exact_mod_cast this
      have hn_le : (#A : ℝ) ≤ (3 * (t : ℝ)) ^ (2 * d) := by
        rw [hA_card, pow_mul]
        push_cast
        refine pow_le_pow_left₀ (by positivity) ?_ d
        nlinarith
      have hs_small := s_le_threshold_of_rpow_log hd ht_ge_4000 ht_ge_ceil
        hA_ge_one hn_le hκ_ge_seven hs_le
      have hterm2 : (#((A + A_s) \ Box) : ℝ) ≤ (0.005 : ℝ) ^ d * (#A : ℝ) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        have hstep1 : (#A_s : ℝ) * (d : ℝ) * (8 * (t : ℝ)) / (#(expBlock t) : ℝ) ≤
            (s * (d : ℝ) * 2) / (t : ℝ) := by
          rw [div_le_div_iff₀ hblock_pos (by positivity)]
          calc (#A_s : ℝ) * (d : ℝ) * (8 * (t : ℝ)) * (t : ℝ)
              = (#A_s : ℝ) * (d : ℝ) * 2 * (4 * (t : ℝ) ^ 2) := by ring
            _ ≤ s * (d : ℝ) * 2 * (#(expBlock t) : ℝ) := by
                gcongr
                linarith
        have hstep2 : (s * (d : ℝ) * 2) / (t : ℝ) ≤ (0.005 : ℝ) ^ d := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hs_small (by positivity : 0 ≤ (d : ℝ) * 2)
          have hsimp : (t : ℝ) * (0.005 : ℝ) ^ d / (2 * (d : ℝ)) * ((d : ℝ) * 2) =
              (0.005 : ℝ) ^ d * (t : ℝ) := by
            have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
            field_simp
          linarith
        exact hsdiff_r.trans (mul_le_mul_of_nonneg_right (hstep1.trans hstep2) hA_pos.le)
      have hκ_rpow : ((7.995 : ℝ) ^ d) ^ ((1 : ℝ) / 1.29) ≤
          ((#(A + A) : ℝ) / (#A : ℝ)) ^ ((1 : ℝ) / 1.29) :=
        Real.rpow_le_rpow (by positivity) hκ_ge_base (by norm_num)
      have htotal_le : (#(A + A_s) : ℝ) ≤ (5.01 : ℝ) ^ d * (#A : ℝ) := by
        nlinarith [hterm1, hterm2, pow_five_zero_zero_five_add_le hd, hA_pos]
      exact htotal_le.trans
        (mul_le_mul_of_nonneg_right ((pow_five_zero_one_le_rpow d).trans hκ_rpow) hA_pos.le)
    rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact le_min hbound2 hbound1

end ExponentUpperBound

/-! ### Asymmetric Sumset Necessity Construction (Proposition 2.5) -/

section AsymmetricNecessity

/-- **Necessity of the Symmetric Maximum in Theorem 1.2** (Fox, Luo, Pham, and Zhou,
`arXiv:2210.07196`, Proposition 2.5): for all integers `s ≥ 1` and `k ≥ 1` and every
`ε ∈ (0, 1)`, for all sufficiently large `n` there exist finite subsets `A, B ⊆ ℤ` of size `n`
such that `#(A + B) > k * n` while `#(A + B_s) ≤ (2 + ε) * n` for every `B_s ⊆ B` of
cardinality at most `s`. -/
theorem exists_finset_int_asymmetric_necessity :
    ∀ s k : ℕ, 1 ≤ s → 1 ≤ k → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ A B : Finset ℤ, #A = n ∧ #B = n ∧
          (k : ℝ) * (n : ℝ) < (#(A + B) : ℝ) ∧
          ∀ B_s ⊆ B, #B_s ≤ s → (#(A + B_s) : ℝ) ≤ (2 + ε) * (n : ℝ) := by
  intro s k hs hk ε hε_pos _
  refine ⟨max (k + 1) (Nat.ceil ((max 1 ((s * k : ℝ))) / ε) + 1), fun n hn ↦ ?_⟩
  have hn_gt_k : k + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hceil_nat : Nat.ceil ((max 1 ((s * k : ℝ))) / ε) ≤ n :=
    (Nat.le_succ _).trans ((le_max_right _ _).trans hn)
  have hn_ceil : (max 1 ((s * k : ℝ))) / ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_nat)
  have hεn_ge_one : 1 ≤ ε * (n : ℝ) := by
    have h1 : 1 / ε ≤ (n : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (le_max_left _ _) hε_pos.le) hn_ceil
    rwa [div_le_iff₀ hε_pos, mul_comm] at h1
  have hεn_ge_sk : (s * k : ℝ) ≤ ε * (n : ℝ) := by
    have h2 : (s * k : ℝ) / ε ≤ (n : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (le_max_right _ _) hε_pos.le) hn_ceil
    rw [div_le_iff₀ hε_pos] at h2
    linarith
  let m : ℕ := n - k
  have hm_add : m + k = n := Nat.sub_add_cancel (by omega)
  let step : ℤ := Int.ceil ((n : ℝ) / ε) + 1
  have hstep_gt_n : (n : ℤ) < step := by
    have h1 : (n : ℝ) ≤ (n : ℝ) / ε := by
      rw [le_div_iff₀ hε_pos]
      nlinarith
    have h2 : ((n : ℤ) : ℝ) < (step : ℝ) := by
      dsimp [step]
      push_cast
      linarith [Int.le_ceil ((n : ℝ) / ε)]
    exact_mod_cast h2
  have hstep_pos : 0 < step := by
    have : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    omega
  let P : Finset ℤ := Finset.Ico (0 : ℤ) (m : ℤ)
  let Q : Finset ℤ := (Finset.range k).image (fun j : ℕ ↦ ((j + 1 : ℕ) : ℤ) * step)
  let A : Finset ℤ := P ∪ Q
  let B : Finset ℤ := Finset.Ico (0 : ℤ) (n : ℤ)
  have hQ_card : #Q = k := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range k
    · intro a b hab
      have hcast : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := mul_right_cancel₀ hstep_pos.ne' hab
      exact Nat.succ_injective (Nat.cast_injective hcast)
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    rw [Finset.mem_Ico] at hxP
    rcases Finset.mem_image.mp hxQ with ⟨j, _, rfl⟩
    have hj_ge : (1 : ℤ) ≤ ((j + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos j
    have hm_le_n : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.sub_le n k
    nlinarith
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hPQ_disj, hQ_card, card_Ico_zero_nat, hm_add]
  · exact card_Ico_zero_nat n
  · let U : Finset ℤ := (Finset.range k).biUnion (fun j : ℕ ↦ B + {((j + 1 : ℕ) : ℤ) * step})
    have hdisj_pieces : (Finset.range k : Set ℕ).PairwiseDisjoint
        (fun j : ℕ ↦ B + {((j + 1 : ℕ) : ℤ) * step}) := by
      intro j₁ _ j₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_add.mp hx1 with ⟨b₁, hb₁, u₁, hu₁, rfl⟩
      rcases Finset.mem_add.mp hx2 with ⟨b₂, hb₂, u₂, hu₂, heq⟩
      rw [Finset.mem_singleton] at hu₁ hu₂
      subst hu₁ hu₂
      rw [Finset.mem_Ico] at hb₁ hb₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : (1 : ℤ) ≤ ((j₂ + 1 : ℕ) : ℤ) - ((j₁ + 1 : ℕ) : ℤ) := by omega
        have hmul : step ≤ (((j₂ + 1 : ℕ) : ℤ) - ((j₁ + 1 : ℕ) : ℤ)) * step := by nlinarith
        linarith
      · have hdiff : (1 : ℤ) ≤ ((j₁ + 1 : ℕ) : ℤ) - ((j₂ + 1 : ℕ) : ℤ) := by omega
        have hmul : step ≤ (((j₁ + 1 : ℕ) : ℤ) - ((j₂ + 1 : ℕ) : ℤ)) * step := by nlinarith
        linarith
    have hU_card : #U = k * n := by
      rw [Finset.card_biUnion hdisj_pieces]
      calc ∑ j ∈ Finset.range k, #(B + {((j + 1 : ℕ) : ℤ) * step})
          = ∑ _j ∈ Finset.range k, #B := Finset.sum_congr rfl fun j _ ↦ card_add_singleton B _
        _ = k * n := by simp [B]
    have h0_not_U : (0 : ℤ) ∉ U := by
      intro h0
      rcases Finset.mem_biUnion.mp h0 with ⟨j, _, hx⟩
      rcases Finset.mem_add.mp hx with ⟨b, hb, u, hu, heq⟩
      rw [Finset.mem_singleton] at hu
      subst hu
      rw [Finset.mem_Ico] at hb
      have hj_ge : (1 : ℤ) ≤ ((j + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.succ_pos j
      nlinarith
    have hins_sub : insert (0 : ℤ) U ⊆ A + B := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxU
      · refine Finset.mem_add.mpr ⟨0, Finset.mem_union_left _ ?_, 0, ?_, zero_add 0⟩
        · rw [Finset.mem_Ico]
          exact ⟨le_rfl, by exact_mod_cast (by omega : 0 < m)⟩
        · rw [Finset.mem_Ico]
          exact ⟨le_rfl, by exact_mod_cast (by omega : 0 < n)⟩
      · rcases Finset.mem_biUnion.mp hxU with ⟨j, hj, hmem⟩
        rcases Finset.mem_add.mp hmem with ⟨b, hb, u, hu, rfl⟩
        rw [Finset.mem_singleton] at hu
        subst hu
        rw [add_comm b]
        exact Finset.add_mem_add
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)) hb
    have hcard_ge : k * n + 1 ≤ #(A + B) := by
      have h1 : #(insert (0 : ℤ) U) = k * n + 1 := by
        rw [Finset.card_insert_of_notMem h0_not_U, hU_card, add_comm]
      exact h1 ▸ Finset.card_le_card hins_sub
    have hcast_ge : ((k * n + 1 : ℕ) : ℝ) ≤ (#(A + B) : ℝ) := by exact_mod_cast hcard_ge
    push_cast at hcast_ge
    linarith
  · intro B_s hB_s hBs_card
    have hsplit : A + B_s = (P + B_s) ∪ (Q + B_s) := by
      ext x
      simp only [A, Finset.mem_add, Finset.mem_union]
      constructor
      · rintro ⟨a, haP | haQ, b, hb, rfl⟩
        · exact Or.inl ⟨a, haP, b, hb, rfl⟩
        · exact Or.inr ⟨a, haQ, b, hb, rfl⟩
      · rintro (⟨a, haP, b, hb, rfl⟩ | ⟨a, haQ, b, hb, rfl⟩)
        · exact ⟨a, Or.inl haP, b, hb, rfl⟩
        · exact ⟨a, Or.inr haQ, b, hb, rfl⟩
    have hPB_sub : P + B_s ⊆ Finset.Ico (0 : ℤ) ((m + n : ℕ) : ℤ) := by
      intro x hx
      rcases Finset.mem_add.mp hx with ⟨p, hp, b, hb, rfl⟩
      rw [Finset.mem_Ico] at hp ⊢
      have hb' := Finset.mem_Ico.mp (hB_s hb)
      push_cast
      constructor <;> linarith
    have hPB_le : #(P + B_s) ≤ 2 * n := by
      calc #(P + B_s) ≤ #(Finset.Ico (0 : ℤ) ((m + n : ℕ) : ℤ)) := Finset.card_le_card hPB_sub
        _ = m + n := card_Ico_zero_nat (m + n)
        _ ≤ 2 * n := by omega
    have hQB_le : #(Q + B_s) ≤ s * k := by
      calc #(Q + B_s) ≤ #Q * #B_s := card_add_le_mul Q B_s
        _ = k * #B_s := by rw [hQ_card]
        _ ≤ k * s := Nat.mul_le_mul_left k hBs_card
        _ = s * k := Nat.mul_comm k s
    have htotal : #(A + B_s) ≤ 2 * n + s * k := by
      rw [hsplit]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add hPB_le hQB_le)
    have htotal_r : (#(A + B_s) : ℝ) ≤ 2 * (n : ℝ) + (s * k : ℝ) := by
      exact_mod_cast htotal
    linarith

end AsymmetricNecessity

end Papers.arxiv_2210_07196
