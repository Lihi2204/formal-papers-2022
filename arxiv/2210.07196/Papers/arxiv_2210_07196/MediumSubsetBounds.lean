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

public import Papers.arxiv_2210_07196.Defs
public import PaperLib.Combinatorics.Additive.SumsetWalks
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2210_07196.MediumZModLift
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Medium-Sized Subset Sumset Bounds in $\mathbb{Z}_p$ and $\mathbb{Z}$

This module formalizes Section 2.2 ("Large sumsets from medium-sized subsets") of Jacob Fox,
Sammy Luo, Huy Tuan Pham, and Yunkun Zhou, *Small subsets with large sumset: Beyond the
Cauchy–Davenport bound* (`arXiv:2210.07196`):

1. **Lower bound in $\mathbb{Z}_p$ beyond Cauchy–Davenport (`exists_medium_subsets_card_add_ge`)**:
   Without assuming any preprint hypothesis (using `MediumZModLift.exists_init_medium_sumset`,
   proved from `MediumPollardReduction`, `MediumIntSubsetSumset`, and
   `PaperLib.ZMod.exists_ap_cover_of_card_add_le`),
   for every $\beta > 0$ there exists $c' > 0$ such that for any prime $p$, nonempty equal-sized
   sets $A, B \subseteq \mathbb{Z}_p$ with $|A| = |B| = n \le \frac{1 - \beta}{2} p$ and doubling
   $\kappa = |A + B| / n$, and every $c \in (0, \sqrt{n}]$, there exist subsets $A_s \subseteq A$
   and $B_s \subseteq B$ of size at most $(c' + c)\sqrt{n}$ satisfying
   $$|A_s + B_s| \ge 2n - 1 + c \min\left(\frac{n}{4},
     \left(\frac{\kappa^{1/3}}{2} - 2\right)\sqrt{n}\right).$$
2. **Matching upper-bound construction in $\mathbb{Z}$ (`exists_finset_int_medium_subset_upper`)**:
   For all integers $n \ge 2$ and $1 \le k \le \lfloor\sqrt{n}\rfloor$, the set
   $A = [n_0] \cup \{2n_0, \dots, k n_0\}$ ($n_0 = n - k + 1$) satisfies $|A| = n$,
   $\kappa = |A + A| / |A| \in (k, k + 1]$, and $|A_s + B_s| \le 2n + 2\kappa s$ for all
   $A_s, B_s \subseteq A$ of cardinality at most $s \le n$.

## Main declarations

* `Papers.arxiv_2210_07196.exists_medium_subsets_card_add_ge`
* `Papers.arxiv_2210_07196.exists_finset_int_medium_subset_upper`
* `Papers.arxiv_2210_07196.not_exists_finset_int_medium_subset_upper_one`

## Source correspondence

From `main.tex` (`arXiv:2210.07196`, Section 2.2):
*  (lines 255–278): `exists_medium_subsets_card_add_ge`.
*  (lines 282–298): `exists_finset_int_medium_subset_upper` (for `n ≥ 2`) and
  `not_exists_finset_int_medium_subset_upper_one` (counterexample at `n = 1, k = 1`).

## Formalization notes

In Proposition 2.8 (, `main.tex:283, 289`,
`arXiv:2210.07196`), the statement quantifies over all positive integers `n, k` with `k ≤ √n`,
and its proof bounds `|[(k + 1) * n₀]|` from below by `(k + 1) * (n - k + 1)` while taking
`|[2, 2n₀]|` to have size `2n₀` instead of `2n₀ - 1`. At `n = 1, k = 1` (so `n₀ = 1`), any
`1`-element set `A ⊆ ℤ` satisfies `#(A + A) = 1`, so `κ = 1 ∉ (1, 2]`
(`not_exists_finset_int_medium_subset_upper_one`). `exists_finset_int_medium_subset_upper`
formalizes the sharp bound for `2 ≤ n`.
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Theorem 2.7: Lower Bound for Medium-Sized Subsets in `ZMod p` -/


private lemma card_add_ge_of_small_sdiff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B S_l : Finset G} (hA : A.Nonempty) (hAB : #A = #B)
    (ha_all : ∀ a ∈ A, (#(({a} + B) \ S_l) : ℝ) < (1 / 4 : ℝ) * (#A : ℝ))
    (hb_all : ∀ b ∈ B, (#((A + {b}) \ S_l) : ℝ) < (1 / 4 : ℝ) * (#A : ℝ)) :
    (((#(A + B) : ℝ) / (#A : ℝ)) ^ ((1 : ℝ) / 3) / 2) * (#A : ℝ) ≤ (#S_l : ℝ) := by
  let n : ℕ := #A
  have hrn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hdegA : ∀ a : ↥A,
      (3 / 4 : ℝ) * (n : ℝ) ≤ ((Finset.sumsetBipartiteGraph A B S_l).degree (Sum.inl a) : ℝ) := by
    intro a
    rw [Finset.degree_sumsetBipartiteGraph_inl_eq_card_inter]
    have hpart := Finset.card_inter_add_card_sdiff ({(a : G)} + B) S_l
    rw [Finset.card_singleton_add, ← hAB] at hpart
    have hpart_real : (#(({(a : G)} + B) ∩ S_l) : ℝ) + (#(({(a : G)} + B) \ S_l) : ℝ) =
        (n : ℝ) := by exact_mod_cast hpart
    linarith only [hpart_real, ha_all (a : G) a.2]
  have hdegB : ∀ b : ↥B,
      (3 / 4 : ℝ) * (n : ℝ) ≤ ((Finset.sumsetBipartiteGraph A B S_l).degree (Sum.inr b) : ℝ) := by
    intro b
    rw [Finset.degree_sumsetBipartiteGraph_inr_eq_card_inter]
    have hpart := Finset.card_inter_add_card_sdiff (A + {(b : G)}) S_l
    rw [Finset.card_add_singleton] at hpart
    have hpart_real : (#((A + {(b : G)}) ∩ S_l) : ℝ) + (#((A + {(b : G)}) \ S_l) : ℝ) =
        (n : ℝ) := by exact_mod_cast hpart
    linarith only [hpart_real, hb_all (b : G) b.2]
  have hwalks : ∀ (a : ↥A) (b : ↥B),
      (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤
        (#((Finset.sumsetBipartiteGraph A B S_l).finsetWalkLength 3
          (Sum.inl a) (Sum.inr b)) : ℝ) := by
    intro a b
    have hw3 := Finset.mul_two_mul_sub_le_card_finsetWalkLength_three (b := b)
      (show 0 ≤ (3 / 4 : ℝ) * (n : ℝ) by positivity) (hdegA a) hdegB
    have halg : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤
        ((3 / 4 : ℝ) * (n : ℝ)) * (2 * ((3 / 4 : ℝ) * (n : ℝ)) - (n : ℝ)) := by
      nlinarith only [hrn_pos]
    exact halg.trans hw3
  let κ : ℝ := (#(A + B) : ℝ) / (n : ℝ)
  have hκ_nonneg : 0 ≤ κ := by positivity
  have hAB_eq : (#(A + B) : ℝ) = κ * (n : ℝ) := (div_mul_cancel₀ _ hrn_pos.ne').symm
  have hcube : ((1 / 4 : ℝ) * κ) * (n : ℝ) ^ 3 ≤ (#S_l : ℝ) ^ 3 := by
    calc ((1 / 4 : ℝ) * κ) * (n : ℝ) ^ 3 = (κ * (n : ℝ)) * ((1 / 4 : ℝ) * (n : ℝ) ^ 2) := by ring
      _ = (#(A + B) : ℝ) * ((1 / 4 : ℝ) * (n : ℝ) ^ 2) := by rw [← hAB_eq]
      _ ≤ (#S_l : ℝ) ^ 3 := Finset.card_add_mul_le_pow_of_odd_walks (by decide : Odd 3) hwalks
  have hrpow := Real.rpow_le_rpow (by positivity) hcube (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hκ_nonneg,
    ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hrn_pos.le,
    ← Real.rpow_natCast (#S_l : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)] at hrpow
  norm_num at hrpow
  have hquarter : (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (by positivity) (show ((1 / 2 : ℝ) ^ 3) ≤ 1 / 4 by norm_num)
      (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    rw [← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1; exact h1
  have hprod : κ ^ ((1 : ℝ) / 3) / 2 ≤ (1 / 4 : ℝ) ^ ((1 : ℝ) / 3) * κ ^ ((1 : ℝ) / 3) := by
    nlinarith only [hquarter, Real.rpow_nonneg hκ_nonneg ((1 : ℝ) / 3)]
  exact (mul_le_mul_of_nonneg_right hprod hrn_pos.le).trans hrpow

private lemma exists_greedy_medium_closure {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B S₀ : Finset G} (hA : A.Nonempty) (hAB : #A = #B) (hS₀_sub : S₀ ⊆ A + B) :
    ∃ A_star ⊆ A, ∃ B_star ⊆ B,
      let S_l := S₀ ∪ (A_star + B) ∪ (A + B_star)
      (#A_star : ℝ) ≤ 2 * Real.sqrt (#A : ℝ) ∧
      (#B_star : ℝ) ≤ 2 * Real.sqrt (#A : ℝ) ∧
      S₀ ⊆ S_l ∧ S_l ⊆ A + B ∧
      ((#S₀ : ℝ) + (1 / 4 : ℝ) * (#A : ℝ) * Real.sqrt (#A : ℝ) ≤ (#S_l : ℝ) ∨
        (((#(A + B) : ℝ) / (#A : ℝ)) ^ ((1 : ℝ) / 3) / 2) * (#A : ℝ) ≤ (#S_l : ℝ)) := by
  let n : ℕ := #A
  let M : ℕ := ⌈Real.sqrt (n : ℝ)⌉₊
  have hM_bound : (M : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hA.card_pos)
    have h2 : (M : ℝ) < Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith only [h1, h2]
  have hind : ∀ k ≤ M,
      (∃ A_k ⊆ A, ∃ B_k ⊆ B, #A_k ≤ k ∧ #B_k ≤ k ∧
        (#S₀ : ℝ) + (k : ℝ) * ((1 / 4 : ℝ) * (n : ℝ)) ≤ (#(S₀ ∪ (A_k + B) ∪ (A + B_k)) : ℝ)) ∨
      (∃ A_star ⊆ A, ∃ B_star ⊆ B,
        let S_l := S₀ ∪ (A_star + B) ∪ (A + B_star)
        #A_star ≤ M ∧ #B_star ≤ M ∧ S₀ ⊆ S_l ∧ S_l ⊆ A + B ∧
        (∀ a ∈ A, (#(({a} + B) \ S_l) : ℝ) < (1 / 4 : ℝ) * (n : ℝ)) ∧
        (∀ b ∈ B, (#((A + {b}) \ S_l) : ℝ) < (1 / 4 : ℝ) * (n : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro _; left
      exact ⟨∅, Finset.empty_subset _, ∅, Finset.empty_subset _, by simp, by simp, by simp⟩
    | succ k ih =>
      intro hkM
      rcases ih (Nat.le_of_succ_le hkM) with ⟨A_k, hA_k, B_k, hB_k, hcA_k, hcB_k, hgrow⟩ | hdone
      · let S_k := S₀ ∪ (A_k + B) ∪ (A + B_k)
        have hSk_sub : S_k ⊆ A + B := Finset.union_subset
          (Finset.union_subset hS₀_sub (Finset.add_subset_add_right hA_k))
          (Finset.add_subset_add_left hB_k)
        by_cases ha_ex : ∃ a ∈ A, (1 / 4 : ℝ) * (n : ℝ) ≤ (#(({a} + B) \ S_k) : ℝ)
        · obtain ⟨a, haA, ha_gain⟩ := ha_ex
          left
          refine ⟨insert a A_k, Finset.insert_subset haA hA_k, B_k, hB_k,
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcA_k),
            hcB_k.trans (Nat.le_succ _), ?_⟩
          have hS_eq : S₀ ∪ (insert a A_k + B) ∪ (A + B_k) = S_k ∪ ({a} + B) := by
            rw [Finset.insert_eq, Finset.union_add]; ext x; simp only [S_k, Finset.mem_union]; tauto
          rw [hS_eq]
          have hcu_nat : #S_k + #(({a} + B) \ S_k) = #(S_k ∪ ({a} + B)) := by
            rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
              Finset.union_sdiff_self_eq_union]
          have hcu : (#S_k : ℝ) + (#(({a} + B) \ S_k) : ℝ) = (#(S_k ∪ ({a} + B)) : ℝ) := by
            exact_mod_cast hcu_nat
          push_cast; linarith only [hgrow, ha_gain, hcu]
        · by_cases hb_ex : ∃ b ∈ B, (1 / 4 : ℝ) * (n : ℝ) ≤ (#((A + {b}) \ S_k) : ℝ)
          · obtain ⟨b, hbB, hb_gain⟩ := hb_ex
            left
            refine ⟨A_k, hA_k, insert b B_k, Finset.insert_subset hbB hB_k,
              hcA_k.trans (Nat.le_succ _),
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hcB_k), ?_⟩
            have hS_eq : S₀ ∪ (A_k + B) ∪ (A + insert b B_k) = S_k ∪ (A + {b}) := by
              rw [Finset.insert_eq, Finset.add_union]
              ext x; simp only [S_k, Finset.mem_union]; tauto
            rw [hS_eq]
            have hcu_nat : #S_k + #((A + {b}) \ S_k) = #(S_k ∪ (A + {b})) := by
              rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
                Finset.union_sdiff_self_eq_union]
            have hcu : (#S_k : ℝ) + (#((A + {b}) \ S_k) : ℝ) = (#(S_k ∪ (A + {b})) : ℝ) := by
              exact_mod_cast hcu_nat
            push_cast; linarith only [hgrow, hb_gain, hcu]
          · push Not at ha_ex hb_ex
            exact Or.inr ⟨A_k, hA_k, B_k, hB_k, hcA_k.trans (Nat.le_of_succ_le hkM),
              hcB_k.trans (Nat.le_of_succ_le hkM),
              Finset.subset_union_left.trans Finset.subset_union_left, hSk_sub, ha_ex, hb_ex⟩
      · exact Or.inr hdone
  rcases hind M le_rfl with ⟨A_star, hA_star, B_star, hB_star, hcA, hcB, hgrow⟩ |
    ⟨A_star, hA_star, B_star, hB_star, hcA, hcB, hS₀_le, hSl_sub, ha_all, hb_all⟩
  · refine ⟨A_star, hA_star, B_star, hB_star,
      (Nat.cast_le.mpr hcA).trans hM_bound, (Nat.cast_le.mpr hcB).trans hM_bound,
      Finset.subset_union_left.trans Finset.subset_union_left,
      Finset.union_subset (Finset.union_subset hS₀_sub (Finset.add_subset_add_right hA_star))
        (Finset.add_subset_add_left hB_star), Or.inl ?_⟩
    have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (Real.sqrt (n : ℝ)))
      (show 0 ≤ (1 / 4 : ℝ) * (n : ℝ) by positivity)
    linarith only [hgrow, hmul]
  · exact ⟨A_star, hA_star, B_star, hB_star,
      (Nat.cast_le.mpr hcA).trans hM_bound, (Nat.cast_le.mpr hcB).trans hM_bound,
      hS₀_le, hSl_sub, Or.inr (card_add_ge_of_small_sdiff hA hAB ha_all hb_all)⟩

private lemma card_powersetCard_filter_mem_mul {α : Type*} [DecidableEq α]
    (s : Finset α) {r : ℕ} {x : α} (hx : x ∈ s) :
    #((s.powersetCard r).filter fun T ↦ x ∈ T) * #s = #(s.powersetCard r) * r := by
  let P := s.powersetCard r
  have hsum_P : ∑ T ∈ P, #T = #P * r := by
    calc ∑ T ∈ P, #T = ∑ _T ∈ P, r :=
          Finset.sum_congr rfl fun T hT ↦ (Finset.mem_powersetCard.mp hT).2
      _ = #P * r := by simp
  have hdouble : ∑ T ∈ P, #T = ∑ y ∈ s, #(P.filter fun T ↦ y ∈ T) := by
    have h1 : ∀ T ∈ P, #T = ∑ y ∈ s, if y ∈ T then 1 else 0 := by
      intro T hT
      simp [Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT).1]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Finset.sum_boole]
  have hconst : ∀ y ∈ s, #(P.filter fun T ↦ y ∈ T) = #(P.filter fun T ↦ x ∈ T) := by
    intro y hy
    let σ : α ≃ α := Equiv.swap x y
    refine Finset.card_nbij' (fun T ↦ T.map σ.toEmbedding) (fun T ↦ T.map σ.toEmbedding)
      ?_ ?_ (fun T _ ↦ by ext z; simp [σ]) (fun T _ ↦ by ext z; simp [σ])
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
      refine ⟨⟨fun z hz ↦ ?_, by simp [hT.1.2]⟩, Finset.mem_map.mpr ⟨y, hT.2, by simp [σ]⟩⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      rcases eq_or_ne w x with rfl | hwx
      · simp [σ, hy]
      · rcases eq_or_ne w y with rfl | hwy
        · simp [σ, hx]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hwx hwy, hT.1.1 hw]
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
      refine ⟨⟨fun z hz ↦ ?_, by simp [hT.1.2]⟩, Finset.mem_map.mpr ⟨x, hT.2, by simp [σ]⟩⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      rcases eq_or_ne w x with rfl | hwx
      · simp [σ, hy]
      · rcases eq_or_ne w y with rfl | hwy
        · simp [σ, hx]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne hwx hwy, hT.1.1 hw]
  have hsum_s : ∑ y ∈ s, #(P.filter fun T ↦ y ∈ T) = #s * #(P.filter fun T ↦ x ∈ T) := by
    rw [Finset.sum_congr rfl hconst]; simp
  linarith only [hsum_P, hdouble, hsum_s]

private lemma exists_powersetCard_pair_cover_sdiff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B A' B' A_star B_star : Finset G} (hAB : #A = #B) {r : ℕ} (hr : r ≤ #A) :
    let S₀ := A' + B'
    let S_l := S₀ ∪ (A_star + B) ∪ (A + B_star)
    ∃ A_tilde ∈ A.powersetCard r, ∃ B_tilde ∈ B.powersetCard r,
      #(S_l \ S₀) * r ≤ #(((A' ∪ A_star ∪ A_tilde) + (B' ∪ B_star ∪ B_tilde)) \ S₀) * #A := by
  intro S₀ S_l
  let PA := A.powersetCard r; let PB := B.powersetCard r; let Ω := PA ×ˢ PB
  have hΩ_ne : Ω.Nonempty :=
    (Finset.powersetCard_nonempty.mpr hr).product (Finset.powersetCard_nonempty.mpr (hAB ▸ hr))
  let D := S_l \ S₀
  let F : Finset G × Finset G → Finset G := fun ω ↦
    ((A' ∪ A_star ∪ ω.1) + (B' ∪ B_star ∪ ω.2)) \ S₀
  have hrep_left : ∀ x ∈ D ∩ (A_star + B), ∃ b ∈ B, ∃ a ∈ A_star, a + b = x := fun x hx ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp (Finset.mem_inter.mp hx).2
    exact ⟨b, hb, a, ha, hab⟩
  have hrep_right : ∀ x ∈ D \ (A_star + B), ∃ a ∈ A, ∃ b ∈ B_star, a + b = x := fun x hx ↦ by
    have hxSl : x ∈ S_l := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
    have hxnotS₀ : x ∉ S₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2
    have hxnotL : x ∉ A_star + B := (Finset.mem_sdiff.mp hx).2
    have hxR : x ∈ A + B_star := by simp only [S_l, Finset.mem_union] at hxSl; tauto
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hxR
    exact ⟨a, ha, b, hb, hab⟩
  choose bWit hbWit_mem hbWit_ex using hrep_left
  choose aWit haWit_mem haWit_ex using hrep_right
  let good : G → Finset G × Finset G → Prop := fun x ω ↦
    if hx : x ∈ D ∩ (A_star + B) then bWit x hx ∈ ω.2
    else if hx' : x ∈ D \ (A_star + B) then aWit x hx' ∈ ω.1 else False
  have hgood_mem : ∀ x ∈ D, ∀ ω ∈ Ω, good x ω → x ∈ F ω := by
    intro x hxD ω _ hgood
    refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hxD).2⟩
    dsimp only [good] at hgood
    split_ifs at hgood with hx1 hx2
    · obtain ⟨a, ha, hab⟩ := hbWit_ex x hx1
      exact hab ▸ Finset.add_mem_add (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
        (Finset.mem_union_right _ hgood)
    · obtain ⟨b, hb, hab⟩ := haWit_ex x hx2
      exact hab ▸ Finset.add_mem_add (Finset.mem_union_right _ hgood)
        (Finset.mem_union_left _ (Finset.mem_union_right _ hb))
  have hgood_count : ∀ x ∈ D, #(Ω.filter (good x)) * #A = #Ω * r := by
    intro x hxD
    by_cases hx1 : x ∈ D ∩ (A_star + B)
    · have hfilt : Ω.filter (good x) = PA ×ˢ (PB.filter fun T ↦ bWit x hx1 ∈ T) := by
        ext ⟨T₁, T₂⟩; simp only [Ω, good, hx1, ↓reduceDIte, Finset.mem_filter, Finset.mem_product]
        tauto
      rw [hfilt, Finset.card_product, Finset.card_product, hAB]
      have hc := card_powersetCard_filter_mem_mul B (r := r) (hbWit_mem x hx1)
      nlinarith only [hc]
    · have hx2 : x ∈ D \ (A_star + B) :=
        Finset.mem_sdiff.mpr ⟨hxD, fun h ↦ hx1 (Finset.mem_inter.mpr ⟨hxD, h⟩)⟩
      have hfilt : Ω.filter (good x) = (PA.filter fun T ↦ aWit x hx2 ∈ T) ×ˢ PB := by
        ext ⟨T₁, T₂⟩
        simp only [Ω, good, hx1, hx2, ↓reduceDIte, Finset.mem_filter, Finset.mem_product]; tauto
      rw [hfilt, Finset.card_product, Finset.card_product]
      have hc := card_powersetCard_filter_mem_mul A (r := r) (haWit_mem x hx2)
      nlinarith only [hc]
  have hsum_le : ∑ x ∈ D, #(Ω.filter (good x)) ≤ ∑ ω ∈ Ω, #(F ω) := by
    have hleft : ∑ x ∈ D, #(Ω.filter (good x)) = ∑ ω ∈ Ω, #{x ∈ D | good x ω} := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
    rw [hleft]
    refine Finset.sum_le_sum fun ω hω ↦ Finset.card_le_card fun x hx ↦ ?_
    exact hgood_mem x (Finset.mem_filter.mp hx).1 ω hω (Finset.mem_filter.mp hx).2
  have htot : #Ω * (#D * r) ≤ (∑ ω ∈ Ω, #(F ω)) * #A := by
    calc #Ω * (#D * r) = ∑ _x ∈ D, (#Ω * r) := by simp; ring
      _ = ∑ x ∈ D, (#(Ω.filter (good x)) * #A) :=
          Finset.sum_congr rfl fun x hx ↦ (hgood_count x hx).symm
      _ = (∑ x ∈ D, #(Ω.filter (good x))) * #A := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ ω ∈ Ω, #(F ω)) * #A := Nat.mul_le_mul_right _ hsum_le
  by_contra! hall
  have hlt_sum := Finset.sum_lt_sum_of_nonempty hΩ_ne fun ω hω ↦
    hall ω.1 (Finset.mem_product.mp hω).1 ω.2 (Finset.mem_product.mp hω).2
  rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul] at hlt_sum
  linarith only [htot, hlt_sum]

/-- **Theorem 2.7**: via `MediumZModLift.exists_init_medium_sumset` and
`PaperLib.ZMod.exists_ap_cover_of_card_add_le`, for every `β > 0`, there exists `c' > 0`
such that for every prime `p`, all nonempty subsets `A, B ⊆ ZMod p` with `#A = #B`,
`(#A : ℝ) ≤ ((1 - β) / 2) * (p : ℝ)`, and `c ∈ Set.Ioc 0 (Real.sqrt (#A : ℝ))`, setting
`κ := (#(A + B) : ℝ) / (#A : ℝ)`, there exist subsets `A_s ⊆ A` and `B_s ⊆ B` of size at most
`(c' + c) * Real.sqrt (#A : ℝ)` such that
`2 * (#A : ℝ) - 1 + c * min ((1 / 4 : ℝ) * (#A : ℝ))`
`  ((κ ^ ((1 : ℝ) / 3) / 2 - 2) * Real.sqrt (#A : ℝ)) ≤ (#(A_s + B_s) : ℝ)`. -/
theorem exists_medium_subsets_card_add_ge
    {β : ℝ} (hβ : 0 < β) :
    ∃ c' : ℝ, 0 < c' ∧
      ∀ {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)),
        A.Nonempty → B.Nonempty → #A = #B →
        (#A : ℝ) ≤ ((1 - β) / 2) * (p : ℝ) →
        ∀ {c : ℝ}, c ∈ Set.Ioc 0 (Real.sqrt (#A : ℝ)) →
          let κ : ℝ := (#(A + B) : ℝ) / (#A : ℝ)
          ∃ A_s ⊆ A, ∃ B_s ⊆ B,
            (#A_s : ℝ) ≤ (c' + c) * Real.sqrt (#A : ℝ) ∧
            (#B_s : ℝ) ≤ (c' + c) * Real.sqrt (#A : ℝ) ∧
            2 * (#A : ℝ) - 1 +
              c * min ((1 / 4 : ℝ) * (#A : ℝ))
                ((κ ^ ((1 : ℝ) / 3) / 2 - 2) * Real.sqrt (#A : ℝ)) ≤
              (#(A_s + B_s) : ℝ) := by
  obtain ⟨c_init, hc_init, hinit⟩ := exists_init_medium_sumset hβ
  refine ⟨c_init + 3, by positivity, ?_⟩
  intro p hp A B hA hB hAB hAp c hc κ
  have hc_pos : 0 < c := hc.1
  let n : ℕ := #A
  have hrn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hrn_pos
  obtain ⟨A', hA', B', hB', hcA', hcB', hS₀_ge⟩ := hinit A B hA hB hAB hAp
  let S₀ := A' + B'
  obtain ⟨A_star, hA_star, B_star, hB_star, hcA_star, hcB_star, hS₀_le, _, hcases⟩ :=
    exists_greedy_medium_closure hA hAB (Finset.add_subset_add hA' hB')
  let S_l := S₀ ∪ (A_star + B) ∪ (A + B_star)
  let r : ℕ := ⌈c * Real.sqrt (n : ℝ)⌉₊
  have hr_le_n : r ≤ n := Nat.ceil_le.mpr <|
    (mul_le_mul_of_nonneg_right hc.2 (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hrn_pos.le)
  have hr_upper : (r : ℝ) ≤ (c + 1) * Real.sqrt (n : ℝ) := by
    have h1 : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hA.card_pos)
    have h2 : (r : ℝ) < c * Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1, h2]
  obtain ⟨A_tilde, hA_tilde_mem, B_tilde, hB_tilde_mem, hcover⟩ :=
    exists_powersetCard_pair_cover_sdiff (A' := A') (B' := B') (A_star := A_star)
      (B_star := B_star) hAB hr_le_n
  obtain ⟨hA_tilde, hcA_tilde⟩ := Finset.mem_powersetCard.mp hA_tilde_mem
  obtain ⟨hB_tilde, hcB_tilde⟩ := Finset.mem_powersetCard.mp hB_tilde_mem
  let A_s := A' ∪ A_star ∪ A_tilde; let B_s := B' ∪ B_star ∪ B_tilde
  refine ⟨A_s, Finset.union_subset (Finset.union_subset hA' hA_star) hA_tilde,
    B_s, Finset.union_subset (Finset.union_subset hB' hB_star) hB_tilde, ?_, ?_, ?_⟩
  · have h1 : (#A_s : ℝ) ≤ (#A' : ℝ) + (#A_star : ℝ) + (#A_tilde : ℝ) := by
      exact_mod_cast (Finset.card_union_le (A' ∪ A_star) A_tilde).trans
        (Nat.add_le_add_right (Finset.card_union_le A' A_star) _)
    rw [hcA_tilde] at h1; linarith only [h1, hcA', hcA_star, hr_upper]
  · have h1 : (#B_s : ℝ) ≤ (#B' : ℝ) + (#B_star : ℝ) + (#B_tilde : ℝ) := by
      exact_mod_cast (Finset.card_union_le (B' ∪ B_star) B_tilde).trans
        (Nat.add_le_add_right (Finset.card_union_le B' B_star) _)
    rw [hcB_tilde] at h1; linarith only [h1, hcB', hcB_star, hr_upper]
  · have hFs_split : (#(A_s + B_s) : ℝ) = (#S₀ : ℝ) + (#((A_s + B_s) \ S₀) : ℝ) := by
      have hsub : S₀ ⊆ A_s + B_s := Finset.add_subset_add
        (Finset.subset_union_left.trans Finset.subset_union_left)
        (Finset.subset_union_left.trans Finset.subset_union_left)
      have h1 : #S₀ + #((A_s + B_s) \ S₀) = #(A_s + B_s) := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub]
      exact_mod_cast h1.symm
    have hSl_split : (#(S_l \ S₀) : ℝ) = (#S_l : ℝ) - (#S₀ : ℝ) := by
      have h1_nat : #S₀ + #(S_l \ S₀) = #S_l := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card hS₀_le]
      have h1 : (#S₀ : ℝ) + (#(S_l \ S₀) : ℝ) = (#S_l : ℝ) := by exact_mod_cast h1_nat
      linarith only [h1]
    have hr_div_ge : c / Real.sqrt (n : ℝ) ≤ (r : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hsqrt_pos hrn_pos]
      calc c * (n : ℝ) = (c * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
            rw [mul_assoc, Real.mul_self_sqrt hrn_pos.le]
        _ ≤ (r : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.sqrt_nonneg _)
    have hcover_real : (#(S_l \ S₀) : ℝ) * (r : ℝ) ≤ (#((A_s + B_s) \ S₀) : ℝ) * (n : ℝ) := by
      exact_mod_cast hcover
    have hFs_ge : (#S₀ : ℝ) + (c / Real.sqrt (n : ℝ)) * ((#S_l : ℝ) - (#S₀ : ℝ)) ≤
        (#(A_s + B_s) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hr_div_ge
        (show 0 ≤ (#S_l : ℝ) - (#S₀ : ℝ) by rw [← hSl_split]; exact Nat.cast_nonneg _)
      have h2 : ((r : ℝ) / (n : ℝ)) * (#(S_l \ S₀) : ℝ) ≤ (#((A_s + B_s) \ S₀) : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hrn_pos, mul_comm]; exact hcover_real
      rw [hSl_split] at h2
      rw [hFs_split]; linarith only [h1, h2]
    have hcdiv_nn : 0 ≤ c / Real.sqrt (n : ℝ) := div_nonneg hc_pos.le hsqrt_pos.le
    rcases hcases with hcase1 | hcase2
    · have hstep : (c / Real.sqrt (n : ℝ)) * ((1 / 4 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)) =
          c * ((1 / 4 : ℝ) * (n : ℝ)) := by field_simp
      have hterm := mul_le_mul_of_nonneg_left
        (show (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) ≤ (#S_l : ℝ) - (#S₀ : ℝ) by
          linarith only [hcase1]) hcdiv_nn
      have hmin := mul_le_mul_of_nonneg_left (min_le_left ((1 / 4 : ℝ) * (n : ℝ))
        ((κ ^ ((1 : ℝ) / 3) / 2 - 2) * Real.sqrt (n : ℝ))) hc_pos.le
      linarith only [hFs_ge, hS₀_ge, hstep, hterm, hmin]
    · have h1_sub_nn : 0 ≤ 1 - c / Real.sqrt (n : ℝ) :=
        sub_nonneg.mpr ((div_le_one hsqrt_pos).mpr hc.2)
      have hS₀_part := mul_le_mul_of_nonneg_left hS₀_ge h1_sub_nn
      have hSl_part := mul_le_mul_of_nonneg_left hcase2 hcdiv_nn
      have hsqrt_div : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) :=
        (div_eq_iff hsqrt_pos.ne').mpr (Real.mul_self_sqrt hrn_pos.le).symm
      have hident : (#S₀ : ℝ) + (c / Real.sqrt (n : ℝ)) * ((#S_l : ℝ) - (#S₀ : ℝ)) =
          (1 - c / Real.sqrt (n : ℝ)) * (#S₀ : ℝ) + (c / Real.sqrt (n : ℝ)) * (#S_l : ℝ) := by ring
      have hident2 : (1 - c / Real.sqrt (n : ℝ)) * (2 * (n : ℝ) - 1) +
          (c / Real.sqrt (n : ℝ)) * ((κ ^ ((1 : ℝ) / 3) / 2) * (n : ℝ)) =
          2 * (n : ℝ) - 1 +
            c * ((κ ^ ((1 : ℝ) / 3) / 2 - 2) * ((n : ℝ) / Real.sqrt (n : ℝ))) +
            c / Real.sqrt (n : ℝ) := by ring
      rw [hsqrt_div] at hident2
      have hmin := mul_le_mul_of_nonneg_left (min_le_right ((1 / 4 : ℝ) * (n : ℝ))
        ((κ ^ ((1 : ℝ) / 3) / 2 - 2) * Real.sqrt (n : ℝ))) hc_pos.le
      linarith only [hFs_ge, hident, hS₀_part, hSl_part, hident2, hcdiv_nn, hmin]

/-! ### Proposition 2.8: Upper-Bound Construction in `ℤ` -/

private def mediumUpperProg (n k : ℕ) : Finset ℤ :=
  Finset.Icc 1 ((n - k + 1 : ℕ) : ℤ)

private def mediumUpperJumps (n k : ℕ) : Finset ℤ :=
  (Finset.Icc 2 k).image (fun j : ℕ ↦ (j : ℤ) * ((n - k + 1 : ℕ) : ℤ))

private def mediumUpperSet (n k : ℕ) : Finset ℤ :=
  mediumUpperProg n k ∪ mediumUpperJumps n k

private lemma card_mediumUpperSet {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Nat.sqrt n) :
    #(mediumUpperSet n k) = n := by
  have hkn_le : k ≤ n := (Nat.le_mul_self k).trans (Nat.le_sqrt.mp hkn)
  let n₀ : ℕ := n - k + 1
  have hdisj : Disjoint (mediumUpperProg n k) (mediumUpperJumps n k) := by
    rw [Finset.disjoint_left]
    intro x hxP hxJ
    rw [mediumUpperProg, Finset.mem_Icc] at hxP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxJ
    have h2 : (2 : ℤ) * (n₀ : ℤ) ≤ (j : ℤ) * (n₀ : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hj).1) (Nat.cast_nonneg _)
    have hn₀_z : (1 : ℤ) ≤ (n₀ : ℤ) := by exact_mod_cast (show 1 ≤ n₀ by omega)
    have hxP2 : (j : ℤ) * (n₀ : ℤ) ≤ (n₀ : ℤ) := hxP.2
    linarith only [h2, hn₀_z, hxP2]
  have hinj : Function.Injective (fun j : ℕ ↦ (j : ℤ) * (n₀ : ℤ)) := fun j₁ j₂ heq ↦
    Nat.cast_injective (mul_right_cancel₀ (show ((n₀ : ℕ) : ℤ) ≠ 0 by positivity) heq)
  rw [mediumUpperSet, Finset.card_union_of_disjoint hdisj, mediumUpperProg, mediumUpperJumps,
    Int.card_Icc, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  have h1 : (((n₀ : ℕ) : ℤ) + 1 - 1).toNat = n₀ := by omega
  change (((n₀ : ℕ) : ℤ) + 1 - 1).toNat + (k + 1 - 2) = n
  rw [h1]; omega

private lemma card_mediumUpperSet_add_self_gt {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ Nat.sqrt n) :
    k * n < #(mediumUpperSet n k + mediumUpperSet n k) := by
  have hksq : k * k ≤ n := Nat.le_sqrt.mp hkn
  have hkn_le : k ≤ n := (Nat.le_mul_self k).trans hksq
  let n₀ : ℕ := n - k + 1
  have hn₀_pos : 1 ≤ n₀ := by omega
  have hn₀_z : (1 : ℤ) ≤ (n₀ : ℤ) := by exact_mod_cast hn₀_pos
  let S_base : Finset ℤ := Finset.Icc 2 (2 * (n₀ : ℤ))
  let S_mid : Finset ℤ :=
    (Finset.Icc 2 k).biUnion fun j : ℕ ↦
      Finset.Icc ((j : ℤ) * (n₀ : ℤ) + 1) ((j + 1 : ℤ) * (n₀ : ℤ))
  let S_top : Finset ℤ :=
    (Finset.Icc (k + 2) (2 * k)).image fun j : ℕ ↦ (j : ℤ) * (n₀ : ℤ)
  have hsub_base : S_base ⊆ mediumUpperSet n k + mediumUpperSet n k := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    by_cases hx_low : x ≤ (n₀ : ℤ) + 1
    · exact Finset.mem_add.mpr ⟨1, Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨le_rfl, hn₀_z⟩),
        x - 1, Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩), by ring⟩
    · refine Finset.mem_add.mpr ⟨(n₀ : ℤ),
        Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn₀_z, le_rfl⟩),
        x - (n₀ : ℤ), Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩),
        by ring⟩
  have hsub_mid : S_mid ⊆ mediumUpperSet n k + mediumUpperSet n k := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hxj
    refine Finset.mem_add.mpr ⟨x - (j : ℤ) * (n₀ : ℤ),
      Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by linarith, ?_⟩),
      (j : ℤ) * (n₀ : ℤ), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩), by ring⟩
    have hmul : ((j + 1 : ℤ)) * (n₀ : ℤ) = (j : ℤ) * (n₀ : ℤ) + (n₀ : ℤ) := by ring
    linarith only [hx2, hmul]
  have hsub_top : S_top ⊆ mediumUpperSet n k + mediumUpperSet n k := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_add.mpr ⟨(k : ℤ) * (n₀ : ℤ),
      Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩),
      ((j - k : ℕ) : ℤ) * (n₀ : ℤ),
      Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩), ?_⟩
    have hjk : ((j - k : ℕ) : ℤ) = (j : ℤ) - (k : ℤ) := Int.ofNat_sub (by omega)
    rw [hjk]; ring
  have hdisj_bm : Disjoint S_base S_mid := by
    rw [Finset.disjoint_left]
    intro x hxB hxM
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxM
    have hj2 : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hmul : (2 : ℤ) * (n₀ : ℤ) ≤ (j : ℤ) * (n₀ : ℤ) :=
      mul_le_mul_of_nonneg_right hj2 (Nat.cast_nonneg _)
    linarith only [(Finset.mem_Icc.mp hxB).2, (Finset.mem_Icc.mp hxj).1, hmul]
  have hdisj_bmt : Disjoint (S_base ∪ S_mid) S_top := by
    rw [Finset.disjoint_left]
    intro x hxBM hxT
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxT
    have hj_ge : ((k + 2 : ℕ) : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hk_ge : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hgt : ((k + 1 : ℤ)) * (n₀ : ℤ) < (j : ℤ) * (n₀ : ℤ) := by
      push_cast at hj_ge; nlinarith only [hj_ge, hn₀_z]
    rcases Finset.mem_union.mp hxBM with hxB | hxM
    · have hxB2 := (Finset.mem_Icc.mp hxB).2
      nlinarith only [hxB2, hgt, hk_ge, hn₀_z]
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxM
      have hi_le : (i : ℤ) + 1 ≤ (k : ℤ) + 1 := by
        have := (Finset.mem_Icc.mp hi).2; exact_mod_cast Nat.add_le_add_right this 1
      have hxi2 := (Finset.mem_Icc.mp hxi).2
      nlinarith only [hxi2, hi_le, hgt, hn₀_z]
  have hmid_disj : (Finset.Icc 2 k : Set ℕ).PairwiseDisjoint
      (fun j : ℕ ↦ Finset.Icc ((j : ℤ) * (n₀ : ℤ) + 1) ((j + 1 : ℤ) * (n₀ : ℤ))) := by
    intro i _ j _ hij
    change Disjoint (Finset.Icc ((i : ℤ) * (n₀ : ℤ) + 1) ((i + 1 : ℤ) * (n₀ : ℤ)))
      (Finset.Icc ((j : ℤ) * (n₀ : ℤ) + 1) ((j + 1 : ℤ) * (n₀ : ℤ)))
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hi1 : (i : ℤ) + 1 ≤ (j : ℤ) := by exact_mod_cast hlt
      have hmul : ((i + 1 : ℤ)) * (n₀ : ℤ) ≤ (j : ℤ) * (n₀ : ℤ) :=
        mul_le_mul_of_nonneg_right hi1 (Nat.cast_nonneg _)
      linarith only [(Finset.mem_Icc.mp hxi).2, (Finset.mem_Icc.mp hxj).1, hmul]
    · have hj1 : (j : ℤ) + 1 ≤ (i : ℤ) := by exact_mod_cast hgt
      have hmul : ((j + 1 : ℤ)) * (n₀ : ℤ) ≤ (i : ℤ) * (n₀ : ℤ) :=
        mul_le_mul_of_nonneg_right hj1 (Nat.cast_nonneg _)
      linarith only [(Finset.mem_Icc.mp hxj).2, (Finset.mem_Icc.mp hxi).1, hmul]
  have hbase_c : #S_base = 2 * n₀ - 1 := by dsimp only [S_base]; rw [Int.card_Icc]; omega
  have hmid_c : #S_mid = (k - 1) * n₀ := by
    dsimp only [S_mid]; rw [Finset.card_biUnion hmid_disj]
    have hterm : ∀ j ∈ Finset.Icc 2 k,
        #(Finset.Icc ((j : ℤ) * (n₀ : ℤ) + 1) ((j + 1 : ℤ) * (n₀ : ℤ))) = n₀ := by
      intro j _; rw [Int.card_Icc]
      have heq : (j + 1 : ℤ) * (n₀ : ℤ) + 1 - ((j : ℤ) * (n₀ : ℤ) + 1) = (n₀ : ℤ) := by ring
      rw [heq]; exact Int.toNat_natCast n₀
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    congr 1
  have htop_c : #S_top = k - 1 := by
    have hinj : Function.Injective (fun j : ℕ ↦ (j : ℤ) * (n₀ : ℤ)) := fun j₁ j₂ heq ↦
      Nat.cast_injective (mul_right_cancel₀ (show ((n₀ : ℕ) : ℤ) ≠ 0 by positivity) heq)
    dsimp only [S_top]; rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]; omega
  have htot_ge : (2 * n₀ - 1) + (k - 1) * n₀ + (k - 1) ≤
      #(mediumUpperSet n k + mediumUpperSet n k) := by
    have hle := Finset.card_le_card
      (Finset.union_subset (Finset.union_subset hsub_base hsub_mid) hsub_top)
    rw [Finset.card_union_of_disjoint hdisj_bmt, Finset.card_union_of_disjoint hdisj_bm,
      hbase_c, hmid_c, htop_c] at hle
    exact hle
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · dsimp only [n₀] at htot_ge; omega
  · have hn₀_ge2 : 2 ≤ n₀ := by
      have hksq_k : 2 * k ≤ k * k := by nlinarith only [hk2]
      dsimp only [n₀]; omega
    have hsub_mul : (k - 1) * n₀ = k * n₀ - n₀ := Nat.sub_one_mul k n₀
    have hn₀_le_kn₀ : n₀ ≤ k * n₀ := Nat.le_mul_of_pos_left n₀ hk
    have h2 : (2 * n₀ - 1) + (k - 1) * n₀ + (k - 1) = (k + 1) * n₀ + k - 2 := by
      rw [hsub_mul]
      have hdist : (k + 1) * n₀ = k * n₀ + n₀ := Nat.succ_mul k n₀
      omega
    rw [h2] at htot_ge
    have hpos2 : 2 ≤ (k + 1) * n₀ + k := by nlinarith only [hn₀_pos, hk2]
    dsimp only [n₀] at htot_ge hpos2
    zify [hkn_le, hpos2] at htot_ge ⊢
    nlinarith only [htot_ge, show (k : ℤ) * (k : ℤ) ≤ (n : ℤ) from by exact_mod_cast hksq,
      show (2 : ℤ) ≤ (k : ℤ) from by exact_mod_cast hk2]

private lemma card_mediumUpperSet_subset_add_le {n k s : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Nat.sqrt n)
    {A_s B_s : Finset ℤ} (hAs : A_s ⊆ mediumUpperSet n k) (hBs : B_s ⊆ mediumUpperSet n k)
    (hcAs : #A_s ≤ s) (hcBs : #B_s ≤ s) :
    #(A_s + B_s) ≤ 2 * n + 2 * k * s := by
  have hkn_le : k ≤ n := (Nat.le_mul_self k).trans (Nat.le_sqrt.mp hkn)
  let n₀ : ℕ := n - k + 1
  let P := mediumUpperProg n k; let Q := mediumUpperJumps n k
  let A₀ := A_s ∩ P; let A₁ := A_s ∩ Q; let B₀ := B_s ∩ P; let B₁ := B_s ∩ Q
  have hAs_part : A_s ⊆ A₀ ∪ A₁ := fun x hx ↦ by
    rcases Finset.mem_union.mp (hAs hx) with hxP | hxQ
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxQ⟩)
  have hBs_part : B_s ⊆ B₀ ∪ B₁ := fun x hx ↦ by
    rcases Finset.mem_union.mp (hBs hx) with hxP | hxQ
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, hxQ⟩)
  have hsum_cov : A_s + B_s ⊆ (A₀ + B₀) ∪ (A₀ + B₁) ∪ (A₁ + B₀) ∪ (A₁ + B₁) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    rcases Finset.mem_union.mp (hAs_part ha) with ha₀ | ha₁
    · rcases Finset.mem_union.mp (hBs_part hb) with hb₀ | hb₁
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.add_mem_add ha₀ hb₀)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.add_mem_add ha₀ hb₁)))
    · rcases Finset.mem_union.mp (hBs_part hb) with hb₀ | hb₁
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.add_mem_add ha₁ hb₀))
      · exact Finset.mem_union_right _ (Finset.add_mem_add ha₁ hb₁)
  have hQ_card : #Q = k - 1 := by
    have hinj : Function.Injective (fun j : ℕ ↦ (j : ℤ) * ((n₀ : ℕ) : ℤ)) := fun j₁ j₂ heq ↦
      Nat.cast_injective (mul_right_cancel₀ (show ((n₀ : ℕ) : ℤ) ≠ 0 by positivity) heq)
    dsimp only [Q, mediumUpperJumps]
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]; omega
  have hA₀B₀_le : #(A₀ + B₀) ≤ 2 * n₀ - 1 := by
    have h2n₀ : 2 ≤ 2 * n₀ := by dsimp only [n₀]; omega
    refine (Finset.card_le_card (t := Finset.Icc 2 (2 * (n₀ : ℤ))) fun z hz ↦ ?_).trans ?_
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      have haP := Finset.mem_Icc.mp (Finset.mem_inter.mp ha).2
      have hbP := Finset.mem_Icc.mp (Finset.mem_inter.mp hb).2
      dsimp only [n₀] at haP hbP ⊢
      exact Finset.mem_Icc.mpr ⟨by linarith only [haP.1, hbP.1], by linarith only [haP.2, hbP.2]⟩
    · dsimp only [n₀] at h2n₀ ⊢
      rw [Int.card_Icc]
      omega
  have hA₀B₁_le : #(A₀ + B₁) ≤ s * (k - 1) := Finset.card_add_le.trans (Nat.mul_le_mul
    ((Finset.card_le_card Finset.inter_subset_left).trans hcAs)
    (hQ_card ▸ Finset.card_le_card Finset.inter_subset_right))
  have hA₁B₀_le : #(A₁ + B₀) ≤ (k - 1) * s := Finset.card_add_le.trans (Nat.mul_le_mul
    (hQ_card ▸ Finset.card_le_card Finset.inter_subset_right)
    ((Finset.card_le_card Finset.inter_subset_left).trans hcBs))
  have hA₁B₁_le : #(A₁ + B₁) ≤ 2 * k - 2 := by
    refine (Finset.card_le_card (t := (Finset.Icc 4 (2 * k)).image
      (fun j : ℕ ↦ (j : ℤ) * ((n₀ : ℕ) : ℤ))) fun z hz ↦ ?_).trans
      (Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega))
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).2
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hb).2
    rw [Finset.mem_Icc] at hi hj
    refine Finset.mem_image.mpr ⟨i + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp only [n₀]; push_cast; ring
  have h1 := (Finset.card_le_card hsum_cov).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have h2 : #(A_s + B_s) ≤ (2 * n₀ - 1) + s * (k - 1) + (k - 1) * s + (2 * k - 2) := by
    linarith only [h1, hA₀B₀_le, hA₀B₁_le, hA₁B₀_le, hA₁B₁_le]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · simp only [n₀, Nat.sub_self] at h2; omega
  · have hks : 2 * (k - 1) * s ≤ 2 * k * s := Nat.mul_le_mul_right s (by omega)
    have hn_part : (2 * n₀ - 1) + (2 * k - 2) ≤ 2 * n := by dsimp only [n₀]; omega
    calc #(A_s + B_s) ≤ ((2 * n₀ - 1) + (2 * k - 2)) + 2 * (k - 1) * s := by linarith only [h2]
      _ ≤ 2 * n + 2 * k * s := Nat.add_le_add hn_part hks

/-- **Proposition 2.8**: for all integers `n ≥ 2` and `1 ≤ k ≤ Nat.sqrt n`,
there exists `A : Finset ℤ` with `#A = n`, `(k : ℝ) < (#(A + A) : ℝ) / (#A : ℝ) ≤ (k : ℝ) + 1`,
and `#(A_s + B_s) ≤ 2 * n + 2 * ((#(A + A) : ℝ) / (#A : ℝ)) * s` for all `s ≤ n` and all
subsets `A_s ⊆ A`, `B_s ⊆ A` of cardinality at most `s`. -/
theorem exists_finset_int_medium_subset_upper {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ Nat.sqrt n) :
    ∃ A : Finset ℤ,
      #A = n ∧
      (k : ℝ) < (#(A + A) : ℝ) / (#A : ℝ) ∧
      (#(A + A) : ℝ) / (#A : ℝ) ≤ (k : ℝ) + 1 ∧
      ∀ {s : ℕ}, s ≤ n → ∀ A_s ⊆ A, ∀ B_s ⊆ A,
        #A_s ≤ s → #B_s ≤ s →
        (#(A_s + B_s) : ℝ) ≤
          2 * (n : ℝ) + 2 * ((#(A + A) : ℝ) / (#A : ℝ)) * (s : ℝ) := by
  let A := mediumUpperSet n k
  have hA_card : #A = n := card_mediumUpperSet hk hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hκ_gt : (k : ℝ) < (#(A + A) : ℝ) / (#A : ℝ) := by
    rw [hA_card, lt_div_iff₀ hn_pos]
    exact_mod_cast card_mediumUpperSet_add_self_gt hn hk hkn
  have hAA_le : #(A + A) ≤ (k + 1) * n := by
    have hksq : k * k ≤ n := Nat.le_sqrt.mp hkn
    have hkn_le : k ≤ n := (Nat.le_mul_self k).trans hksq
    let n₀ : ℕ := n - k + 1
    have hn₀_pos : 1 ≤ n₀ := by omega
    have hsub : A + A ⊆ Finset.Icc 2 (((k + 1) * n₀ : ℕ) : ℤ) ∪
        (Finset.Icc (k + 2) (2 * k)).image (fun j : ℕ ↦ (j : ℤ) * (n₀ : ℤ)) := by
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
      have hbound : ∀ y ∈ A, (1 ≤ y ∧ y ≤ (n₀ : ℤ)) ∨
          ∃ j : ℕ, 2 ≤ j ∧ j ≤ k ∧ y = (j : ℤ) * (n₀ : ℤ) := by
        intro y hy
        rcases Finset.mem_union.mp hy with hyP | hyQ
        · exact Or.inl (Finset.mem_Icc.mp hyP)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyQ
          have hjI := Finset.mem_Icc.mp hj
          exact Or.inr ⟨j, hjI.1, hjI.2, rfl⟩
      have hn₀_z : (1 : ℤ) ≤ (n₀ : ℤ) := by exact_mod_cast hn₀_pos
      have hk_z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      rcases hbound a ha with ⟨ha1, ha2⟩ | ⟨i, hi1, hi2, rfl⟩
      · rcases hbound b hb with ⟨hb1, hb2⟩ | ⟨j, hj1, hj2, rfl⟩
        · refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by linarith, ?_⟩)
          push_cast; nlinarith only [ha2, hb2, hk_z, hn₀_z]
        · refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
          · have hj1_z : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
            nlinarith only [ha1, hj1_z, hn₀_z]
          · have hj2_z : (j : ℤ) ≤ (k : ℤ) := by exact_mod_cast hj2
            push_cast; nlinarith only [ha2, hj2_z, hn₀_z]
      · rcases hbound b hb with ⟨hb1, hb2⟩ | ⟨j, hj1, hj2, rfl⟩
        · refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
          · have hi1_z : (2 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi1
            nlinarith only [hb1, hi1_z, hn₀_z]
          · have hi2_z : (i : ℤ) ≤ (k : ℤ) := by exact_mod_cast hi2
            push_cast; nlinarith only [hb2, hi2_z, hn₀_z]
        · by_cases hij : i + j ≤ k + 1
          · refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
            · have hi1_z : (2 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hi1
              have hj1_z : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
              nlinarith only [hi1_z, hj1_z, hn₀_z]
            · have hij_z : (i : ℤ) + (j : ℤ) ≤ (k : ℤ) + 1 := by exact_mod_cast hij
              push_cast; nlinarith only [hij_z, hn₀_z]
          · refine Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
            push_cast; ring
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Int.card_Icc] at hcard_le
    have himg_le : #((Finset.Icc (k + 2) (2 * k)).image (fun j : ℕ ↦ (j : ℤ) * (n₀ : ℤ))) ≤
        k - 1 := Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
    have hpos : 2 ≤ (k + 1) * n₀ := by nlinarith only [hn₀_pos, hk]
    have h1 : ((((k + 1) * n₀ : ℕ) : ℤ) + 1 - 2).toNat = (k + 1) * n₀ - 1 := by omega
    rw [h1] at hcard_le
    have h2 : #(A + A) ≤ (k + 1) * n₀ - 1 + (k - 1) := by linarith only [hcard_le, himg_le]
    dsimp only [n₀] at h2 hpos
    zify [hkn_le, show 1 ≤ (k + 1) * (n - k + 1) by omega, hk] at h2 ⊢
    nlinarith only [h2, show (1 : ℤ) ≤ (k : ℤ) from by exact_mod_cast hk]
  have hκ_le : (#(A + A) : ℝ) / (#A : ℝ) ≤ (k : ℝ) + 1 := by
    rw [hA_card, div_le_iff₀ hn_pos]
    exact_mod_cast hAA_le
  refine ⟨A, hA_card, hκ_gt, hκ_le, fun {s} _hs A_s hAs B_s hBs hcAs hcBs ↦ ?_⟩
  have hreal_tot : (#(A_s + B_s) : ℝ) ≤ 2 * (n : ℝ) + 2 * (k : ℝ) * (s : ℝ) := by
    exact_mod_cast card_mediumUpperSet_subset_add_le hk hkn hAs hBs hcAs hcBs
  have hmono := mul_le_mul_of_nonneg_right
    (show 2 * (k : ℝ) ≤ 2 * ((#(A + A) : ℝ) / (#A : ℝ)) by linarith only [hκ_gt])
    (Nat.cast_nonneg s)
  linarith only [hreal_tot, hmono]

/-- **Case 1 counterexample for Proposition 2.8 (, `main.tex:283, 289`)**:
for `n = 1` and `k = 1`, no finite subset `A : Finset ℤ` of cardinality `1` satisfies
`1 < #(A + A) / #A`, because `#(A + A) = 1` and `κ = 1 ∉ (1, 2]`. -/
theorem not_exists_finset_int_medium_subset_upper_one :
    ¬ ∃ A : Finset ℤ, #A = 1 ∧ (1 : ℝ) < (#(A + A) : ℝ) / (#A : ℝ) := by
  rintro ⟨A, hA1, hgt⟩
  rcases Finset.card_eq_one.mp hA1 with ⟨a, rfl⟩
  norm_num [Finset.singleton_add_singleton] at hgt

end Papers.arxiv_2210_07196
