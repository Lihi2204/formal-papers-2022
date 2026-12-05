module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Ascoli, Justin Cheigh, Guilherme Zeus
   Dantas e Moura, Ryan Jeong, Andrew Keisling, Astrid Lilly, Steven J. Miller, Prakod
   Ngamlamai, Matthew Phang, "Sum and Difference Sets in Generalized Dihedral Groups",
   arXiv:2210.00669, https://arxiv.org/abs/2210.00669. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2210_00669.Defs
public import Papers.arxiv_2210_00669.ExpectationReduction
public import Papers.arxiv_2210_00669.CyclicMissingSum
public import Papers.arxiv_2210_00669.CyclicMissingDif

import Mathlib.Tactic.Ring

/-!
# Expected Size of Difference Sets in Prime-Order Dihedral Groups

Formalization of Theorem `thm:expectation_dif_prime` (Section 4 and Appendix C of
`arXiv:2210.00669`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard
Lean axioms.

## Main declarations

* `expectation_card_div_self_prime`: exact expectation $\mathbb{E}[|A / A|]$ for uniformly random
  $A \in \mathcal{S}_{2n, m}$ when $n$ is prime and $1 \le m \le 2n$.
-/

public section

namespace Papers.arxiv_2210_00669

open MeasureTheory ProbabilityTheory
open scoped Finset Pointwise

section ExpectationMain

/-- **Theorem `thm:expectation_dif_prime`** (Eq. 160–165, Appendix C Eq. 981–996): when `n` is
prime and `1 ≤ m ≤ 2 * n`, expected size of `A / A` for uniformly random `A ∈ dihedralCardSubsets
n m`. -/
theorem expectation_card_div_self_prime (n m : ℕ) [NeZero n] (hn : Nat.Prime n)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * n) :
    expectationUniformFinset (dihedralCardSubsets n m) (fun A ↦ (#(A / A) : ℝ)) =
      2 * (n : ℝ) -
        ((n : ℝ) * (m : ℝ) * (2 : ℝ) ^ m * (n.choose m : ℝ) +
            2 * (n : ℝ) * ((n : ℝ) - 1) * ((n - m - 1).choose (m - 1) : ℝ)) /
          ((m : ℝ) * ((2 * n).choose m : ℝ)) -
        ((n : ℝ) ^ 2 * ((n : ℝ) - 1) / ((2 * n).choose m : ℝ)) *
          ∑ k ∈ Finset.Ico 1 m,
            (((n + k - m - 1).choose (m - k - 1) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ)) /
              ((k : ℝ) * ((m - k : ℕ) : ℝ)) := by
  classical
  have hn2 : 2 ≤ n := hn.two_le
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n_ne : ((2 * n).choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm2).ne'
  have hcard_dih : (#(dihedralCardSubsets n m) : ℝ) ≠ 0 := by
    rw [card_dihedralCardSubsets]
    exact h2n_ne
  have hexp_eq :
      expectationUniformFinset (dihedralCardSubsets n m) (fun A ↦ (#(A / A) : ℝ)) =
        2 * (n : ℝ) -
          ∑ g : DihedralGroup n,
            (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
              {A | g ∉ A / A} := by
    have hcard_univ : (2 * n : ℝ) = ∑ _g : DihedralGroup n, (1 : ℝ) := by
      simp [DihedralGroup.card]
    have hrewrite :
        (∑ A ∈ dihedralCardSubsets n m, (#(A / A) : ℝ)) =
          #(dihedralCardSubsets n m) * (2 * (n : ℝ)) -
            ∑ g : DihedralGroup n,
              (#((dihedralCardSubsets n m).filter fun A ↦ g ∉ A / A) : ℝ) := by
      have hpt : ∀ A : Finset (DihedralGroup n),
          (#(A / A) : ℝ) =
            2 * (n : ℝ) - ∑ g : DihedralGroup n, if g ∉ A / A then (1 : ℝ) else 0 := by
        intro A
        have h1 : (#(A / A) : ℝ) = ∑ g : DihedralGroup n, if g ∈ A / A then (1 : ℝ) else 0 := by
          simp
        rw [h1, hcard_univ, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        split_ifs <;> norm_num
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_boole]
    rw [expectationUniformFinset_def, hrewrite, sub_div, mul_div_cancel_left₀ _ hcard_dih,
      Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [uniformOn_finset_real_eq]
    refine congrArg (fun k : ℕ ↦ (k : ℝ) / (#(dihedralCardSubsets n m) : ℝ)) ?_
    congr 1
    ext A
    simp
  let eDih : ZMod n ⊕ ZMod n ≃ DihedralGroup n :=
    { toFun := Sum.elim DihedralGroup.r (fun i ↦ DihedralGroup.r i * DihedralGroup.sr 0)
      invFun := fun g ↦ match g with
        | DihedralGroup.r i => Sum.inl i
        | DihedralGroup.sr i => Sum.inr (-i)
      left_inv := by
        rintro (i | i)
        · rfl
        · simp
      right_inv := by
        rintro (i | i)
        · rfl
        · simp }
  have hsum_dih :
      (∑ g : DihedralGroup n,
          (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | g ∉ A / A}) =
        (∑ i : ZMod n,
          (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | DihedralGroup.r i ∉ A / A}) +
        (∑ i : ZMod n,
          (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | DihedralGroup.r i * DihedralGroup.sr 0 ∉ A / A}) := by
    rw [← Fintype.sum_equiv eDih
      (fun p ↦ (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
        {A | eDih p ∉ A / A})
      (fun g ↦ (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
        {A | g ∉ A / A})
      (fun _ ↦ rfl)]
    simp [Fintype.sum_sum_type, eDih]
  have hr0_zero :
      (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
        {A | DihedralGroup.r (0 : ZMod n) ∉ A / A} = 0 := by
    rw [uniformOn_finset_real_eq]
    have hempty :
        ((dihedralCardSubsets n m).filter fun A ↦ DihedralGroup.r (0 : ZMod n) ∉ A / A) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A hA hnot
      rw [mem_dihedralCardSubsets_iff] at hA
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hne
      have h1 : (1 : DihedralGroup n) ∈ A / A := by
        simpa [div_self'] using Finset.div_mem_div ha ha
      exact hnot (by simpa [DihedralGroup.r_zero] using h1)
    have heq_f :
        (@Finset.filter (Finset (DihedralGroup n))
            (fun A ↦ DihedralGroup.r (0 : ZMod n) ∉ A / A) (Classical.decPred _)
            (dihedralCardSubsets n m)) =
          ((dihedralCardSubsets n m).filter fun A ↦ DihedralGroup.r (0 : ZMod n) ∉ A / A) := by
      ext A; simp
    rw [heq_f, hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  have hcyc_zero : ∀ t : ℕ, n < t → cyclicNonAdjCount n t = 0 := fun t ht ↦ by
    rw [cyclicNonAdjCount_of_pos n (by omega)]
    rw [show n - 1 - t = 0 by omega, Nat.choose_eq_zero_of_lt (by omega), mul_zero, Nat.zero_div]
  have hrot_term : ∀ i : ZMod n, i ≠ 0 →
      (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
          {A | DihedralGroup.r i ∉ A / A} =
        (∑ k ∈ Finset.range (m + 1),
          (cyclicNonAdjCount n (m - k) : ℝ) * (cyclicNonAdjCount n k : ℝ)) /
            ((2 * n).choose m : ℝ) := by
    intro i hi
    rw [prob_rot_not_mem_div_self_dihedral, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [prob_card_flips_dihedral n m k hkm, prob_not_mem_sub_self_cyclic_prime (m - k) hn hi,
      prob_not_mem_sub_self_cyclic_prime k hn hi]
    by_cases hk_le : k ≤ n
    · by_cases hmk_le : m - k ≤ n
      · have h1 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
        have h2 : (n.choose (m - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmk_le).ne'
        field_simp [h1, h2, h2n_ne]
      · have hmk_gt : n < m - k := by omega
        rw [Nat.choose_eq_zero_of_lt hmk_gt, hcyc_zero (m - k) hmk_gt]
        simp
    · have hk_gt : n < k := by omega
      rw [Nat.choose_eq_zero_of_lt hk_gt, hcyc_zero k hk_gt]
      simp
  have hrot_sum :
      (∑ i : ZMod n,
          (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | DihedralGroup.r i ∉ A / A}) =
        (2 * (n : ℝ) * ((n : ℝ) - 1) * ((n - m - 1).choose (m - 1) : ℝ) /
            ((m : ℝ) * ((2 * n).choose m : ℝ))) +
          ((n : ℝ) ^ 2 * ((n : ℝ) - 1) / ((2 * n).choose m : ℝ)) *
            ∑ k ∈ Finset.Ico 1 m,
              (((n + k - m - 1).choose (m - k - 1) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ)) /
                ((k : ℝ) * ((m - k : ℕ) : ℝ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod n)), hr0_zero, zero_add]
    have hconst :
        (∑ i ∈ Finset.univ.erase (0 : ZMod n),
            (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
              {A | DihedralGroup.r i ∉ A / A}) =
          ((n : ℝ) - 1) *
            ((∑ k ∈ Finset.range (m + 1),
              (cyclicNonAdjCount n (m - k) : ℝ) * (cyclicNonAdjCount n k : ℝ)) /
                ((2 * n).choose m : ℝ)) := by
      have hcongr :
          ∑ i ∈ Finset.univ.erase (0 : ZMod n),
              (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
                {A | DihedralGroup.r i ∉ A / A} =
            ∑ _i ∈ Finset.univ.erase (0 : ZMod n),
              (∑ k ∈ Finset.range (m + 1),
                (cyclicNonAdjCount n (m - k) : ℝ) * (cyclicNonAdjCount n k : ℝ)) /
                  ((2 * n).choose m : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ hrot_term i (Finset.ne_of_mem_erase hi)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, Nat.cast_sub hn.pos]
      simp
    rw [hconst]
    have hsplit_sum :
        (∑ k ∈ Finset.range (m + 1),
            (cyclicNonAdjCount n (m - k) : ℝ) * (cyclicNonAdjCount n k : ℝ)) =
          2 * (cyclicNonAdjCount n m : ℝ) +
            ∑ k ∈ Finset.Ico 1 m,
              (cyclicNonAdjCount n (m - k) : ℝ) * (cyclicNonAdjCount n k : ℝ) := by
      rw [Finset.sum_range_succ, Nat.sub_self, cyclicNonAdjCount_zero, Nat.cast_one, one_mul]
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [Finset.sum_range_succ', Nat.sub_zero, cyclicNonAdjCount_zero, Nat.cast_one, mul_one]
      have hico :
          (∑ k ∈ Finset.Ico 1 (m' + 1),
              (cyclicNonAdjCount n (m' + 1 - k) : ℝ) * (cyclicNonAdjCount n k : ℝ)) =
            ∑ x ∈ Finset.range m',
              (cyclicNonAdjCount n (m' + 1 - (x + 1)) : ℝ) * (cyclicNonAdjCount n (x + 1) : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [add_comm 1 x]
      rw [hico]
      ring
    rw [hsplit_sum, cyclicNonAdjCount_cast_real hn2 hm1, show n - 1 - m = n - m - 1 by omega]
    have hico_cast :
        (∑ k ∈ Finset.Ico 1 m,
            (cyclicNonAdjCount n (m - k) : ℝ) * (cyclicNonAdjCount n k : ℝ)) =
          (n : ℝ) ^ 2 *
            ∑ k ∈ Finset.Ico 1 m,
              (((n + k - m - 1).choose (m - k - 1) : ℝ) * ((n - k - 1).choose (k - 1) : ℝ)) /
                ((k : ℝ) * ((m - k : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [cyclicNonAdjCount_cast_real hn2 (by omega : 1 ≤ m - k),
        cyclicNonAdjCount_cast_real hn2 hk.1, show n - 1 - (m - k) = n + k - m - 1 by omega,
        show n - 1 - k = n - k - 1 by omega]
      ring
    rw [hico_cast]
    ring
  have hflip_sum :
      (∑ i : ZMod n,
          (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | DihedralGroup.r i * DihedralGroup.sr 0 ∉ A / A}) =
        ((n : ℝ) * (2 : ℝ) ^ m * (n.choose m : ℝ)) / ((2 * n).choose m : ℝ) := by
    have hterm : ∀ i : ZMod n,
        (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
            {A | DihedralGroup.r i * DihedralGroup.sr 0 ∉ A / A} =
          ((2 : ℝ) ^ m * (n.choose m : ℝ)) / ((2 * n).choose m : ℝ) := by
      intro i
      rw [prob_flip_not_mem_div_self_dihedral]
      have hcongr :
          ∑ k ∈ Finset.range (m + 1),
              (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
                  {A | #(Finset.univ.filter fun j : ZMod n ↦ DihedralGroup.sr j ∈ A) = k} *
                (uniformOn ((((Finset.univ : Finset (ZMod n)).powersetCard (m - k) ×ˢ
                    (Finset.univ : Finset (ZMod n)).powersetCard k :
                    Finset (Finset (ZMod n) × Finset (ZMod n))) :
                    Set (Finset (ZMod n) × Finset (ZMod n))))).real
                  {p | i ∉ p.1 + p.2} =
            ∑ k ∈ Finset.range (m + 1),
              ((n.choose k * (n - k).choose (m - k) : ℕ) : ℝ) / ((2 * n).choose m : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [prob_card_flips_dihedral n m k hkm]
        by_cases hk_le : k ≤ n
        · by_cases hmk_le : m - k ≤ n
          · rw [prob_two_set_not_mem_add_cyclic n m k hkm hmk_le hk_le i]
            have hne : (n.choose (m - k) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos hmk_le).ne'
            push_cast
            field_simp [hne, h2n_ne]
          · have hmk_gt : n < m - k := by omega
            have hm_gt : n - k < m - k := by omega
            rw [Nat.choose_eq_zero_of_lt hmk_gt, Nat.choose_eq_zero_of_lt hm_gt]
            simp
        · have hk_gt : n < k := by omega
          rw [Nat.choose_eq_zero_of_lt hk_gt]
          simp
      rw [hcongr, ← Finset.sum_div, ← Nat.cast_sum, sum_choose_mul_choose_sub n m]
      push_cast
      rfl
    have hcongr :
        (∑ i : ZMod n,
            (uniformOn (dihedralCardSubsets n m : Set (Finset (DihedralGroup n)))).real
              {A | DihedralGroup.r i * DihedralGroup.sr 0 ∉ A / A}) =
          ∑ _i : ZMod n, ((2 : ℝ) ^ m * (n.choose m : ℝ)) / ((2 * n).choose m : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [hcongr, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  rw [hexp_eq, hsum_dih, hrot_sum, hflip_sum]
  field_simp [hm_ne, h2n_ne]
  ring

end ExpectationMain

end Papers.arxiv_2210_00669

end
