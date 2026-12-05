module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadTaghi Hajiaghayi, MohammadReza
   Khani, Debmalya Panigrahi, Max Springer, "Online Algorithms for the Santa Claus Problem",
   arXiv:2210.07333, https://arxiv.org/abs/2210.07333. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2210_07333.AdversarialLower
public import Papers.arxiv_2210_07333.MultiBlockLower
public import Papers.arxiv_2210_07333.RandomOrderLowerLemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Order Impossibility Results (Theorems 3.1 and 1.5)

This module proves the random-order impossibility theorems (Theorem 3.1 / `thm:lower` and
Theorem 1.5 / `thm:main_lower`, `main.tex:212-214, 445-451, 499-536`) of Hajiaghayi, Khani,
Panigrahi, and Springer (`arXiv:2210.07333`) for all `γ ∈ (0, 1)` unconditionally under standard
Lean axioms:

- **Small-gap regime (`γ ∈ (0, 1 / 100]`)**: uses the single-block private/public instance
  `instOfAgentPerm n k ρ` with `k = ⌊(1 / 10000) · (ln n) / γ⌋`, `ε₀ = 26 γ`, `lem_public_items`,
  `lem_private_items`, and an involution Yao argument (`single_block_yao_bound`,
  `thm_lower_small_gamma`).
- **Large-gap regime (`γ ∈ (1 / 100, 1)`)**: delegates to `thm_lower_large_gamma` in
  `Papers.arxiv_2210_07333.MultiBlockLower`.
- **Unified Theorems 3.1 and 1.5**: establishes the impossibility across deterministic online
  fractional algorithms (`thm_random_order_lower_frac`), randomized online fractional algorithms
  (`thm_random_order_lower_randFrac`), and behavioral randomized online integral algorithms
  (`thm_random_order_lower_randInt`), together with the threshold contrapositive form
  (`thm_lower`, `thm_lower_randFrac`) and direct impossibility form (`thm_main_lower`,
  `thm_main_lower_frac`).

## Main results

- `Papers.arxiv_2210_07333.thm_random_order_lower_frac`
- `Papers.arxiv_2210_07333.thm_random_order_lower_randFrac`
- `Papers.arxiv_2210_07333.thm_random_order_lower_randInt`
- `Papers.arxiv_2210_07333.thm_lower`, `Papers.arxiv_2210_07333.thm_lower_randFrac`
- `Papers.arxiv_2210_07333.thm_main_lower`, `Papers.arxiv_2210_07333.thm_main_lower_frac`
- `Papers.arxiv_2210_07333.witness_nondegenerate_instances`
-/

public section

namespace Papers.arxiv_2210_07333

open Finset

/-! ### Elementary Helpers -/

/-- Pigeonhole on a finite type: if the average of `f` is `≤ B`, some point satisfies `f x ≤ B`. -/
private theorem exists_le_of_avg_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) {B : ℝ}
    (h : (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a ≤ B) :
    ∃ a : α, f a ≤ B := by
  by_contra hnot
  push Not at hnot
  have hsum_gt : ∑ _a : α, B < ∑ a : α, f a :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hnot a
  have hN_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hB : ∑ _a : α, B = (Fintype.card α : ℝ) * B := by simp
  rw [hB] at hsum_gt
  have havg_gt : B < (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a := by
    have hmul := mul_lt_mul_of_pos_left hsum_gt (inv_pos.mpr hN_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul
  linarith

/-- Elementary exponential bound: `Real.exp (-1) ≤ 1 / 2`. -/
private theorem exp_neg_one_le_half : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h2

/-- Elementary logarithm bound: `Real.log 4 ≤ 2`. -/
private theorem log_four_le_two : Real.log (4 : ℝ) ≤ 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.log (4 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
    _ = 2 := Real.log_exp 2

/-! ### Part A: Single-Block Yao Bound and Small-`γ` Impossibility (`γ ∈ (0, 1 / 100]`) -/

/-- A permutation `π` is good for the single-block Yao argument (at prefix length `s` and public
count threshold `q_min`) if at least `q_min` public items appear in the `s`-prefix and at least
one private item type `j ≠ 0` is completely absent from the `s`-prefix. -/
private def GoodSinglePerm {n k s : ℕ} [NeZero n] (hs : s ≤ n * k) (q_min : ℝ)
    (π : Equiv.Perm (Fin (n * k))) : Prop :=
  q_min ≤ ((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ) ∧
    ∃ j : Fin n, j ≠ 0 ∧ Disjoint (permPrefixSet π s hs) (blockItemSet n k j)

/-- **Single-block Yao indistinguishability bound** (`main.tex:523`): for any deterministic online
fractional algorithm `alg` on `n * k` items and `n` agents, there exists an agent relabeling
`ρ : Equiv.Perm (Fin n)` such that `alg`'s random-order expectation on `instOfAgentPerm n k ρ`
loses at least `(q_min / 2) · Pr[GoodSinglePerm]` relative to `optFrac = k`. -/
private theorem single_block_yao_bound {n k s : ℕ} [NeZero n] (hk : 0 < k) (hs : s ≤ n * k)
    (q_min : ℝ) [DecidablePred (GoodSinglePerm (n := n) (k := k) (s := s) hs q_min)]
    (alg : OnlineFracAlg (n * k) n) :
    ∃ ρ : Equiv.Perm (Fin n),
      alg.expectedValRandomOrder (instOfAgentPerm n k ρ) ≤
        (k : ℝ) - (q_min / 2) *
          ((Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
              GoodSinglePerm hs q_min π)).card : ℝ)) := by
  -- Step 1: Upper bound on `alg.valOn` for any `(ρ, π)`.
  have hval_le_k : ∀ (ρ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin (n * k))),
      alg.valOn ((instOfAgentPerm n k ρ).permute π) ≤ (k : ℝ) := by
    intro ρ π
    rw [OnlineFracAlg.valOn_eq]
    calc minAgentValue ((instOfAgentPerm n k ρ).permute π)
            (alg.run ((instOfAgentPerm n k ρ).permute π).val)
        ≤ optFrac ((instOfAgentPerm n k ρ).permute π) :=
          le_optFrac _ (alg.isFracAlloc_run _)
      _ = optFrac (instOfAgentPerm n k ρ) := optFrac_permute _ π
      _ = (k : ℝ) := optFrac_instOfAgentPerm ρ
  -- Step 2: For any good permutation `π`, averaging over `ρ` yields `≤ k - q_min / 2`.
  have hgood_avg : ∀ π : Equiv.Perm (Fin (n * k)), GoodSinglePerm hs q_min π →
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k ρ).permute π) ≤
        (k : ℝ) - q_min / 2 := by
    intro π hgood
    obtain ⟨hq_ge, j₀, hj₀_ne, hj₀_disj⟩ := hgood
    let sw : Equiv.Perm (Fin n) := Equiv.swap (0 : Fin n) j₀
    let τ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight sw
    let A : Finset (Fin (n * k)) :=
      Finset.univ.filter (fun t : Fin (n * k) ↦ t.val < s ∧ π t ∈ publicItemSet n k)
    let B : Finset (Fin (n * k)) :=
      Finset.univ.filter (fun t : Fin (n * k) ↦ s ≤ t.val ∧ π t ∈ publicItemSet n k)
    have hA_card : A.card = (permPrefixSet π s hs ∩ publicItemSet n k).card := by
      refine Finset.card_bij (fun t _ ↦ π t) ?_ ?_ ?_
      · intro t ht
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine Finset.mem_inter.mpr ⟨?_, ht.2⟩
        rw [mem_permPrefixSet_iff]
        simpa using ht.1
      · intro t₁ _ t₂ _ heq
        exact π.injective heq
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx1, hx2⟩
        rw [mem_permPrefixSet_iff] at hx1
        refine ⟨π.symm x, ?_, by simp⟩
        simp [A, hx1, hx2]
    have hAB_card : A.card + B.card = k := by
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro t h1 h2
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hunion : A ∪ B =
          Finset.univ.filter (fun t : Fin (n * k) ↦ π t ∈ publicItemSet n k) := by
        ext t
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h
          rcases lt_or_ge t.val s with hlt | hge
          · exact Or.inl ⟨hlt, h⟩
          · exact Or.inr ⟨hge, h⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hbij : (Finset.univ.filter (fun t : Fin (n * k) ↦ π t ∈ publicItemSet n k)).card =
          (publicItemSet n k).card := by
        refine Finset.card_bij (fun t _ ↦ π t) ?_ ?_ ?_
        · intro t ht; exact (Finset.mem_filter.mp ht).2
        · intro t₁ _ t₂ _ heq; exact π.injective heq
        · intro x hx; exact ⟨π.symm x, by simp [hx], by simp⟩
      rw [hbij, card_publicItemSet]
    have hpair : ∀ ρ : Equiv.Perm (Fin n),
        alg.valOn ((instOfAgentPerm n k ρ).permute π) +
          alg.valOn ((instOfAgentPerm n k (τ ρ)).permute π) ≤
        2 * (k : ℝ) - q_min := by
      intro ρ
      set I₁ := (instOfAgentPerm n k ρ).permute π
      set I₂ := (instOfAgentPerm n k (τ ρ)).permute π
      have hpref_eq : ∀ t : Fin (n * k), t.val < s → I₁.val t = I₂.val t := by
        intro t ht
        funext i
        simp only [I₁, I₂, SantaClausInstance.permute_val]
        by_cases hpub : (π t).val < k
        · rw [instOfAgentPerm_val_public ρ hpub, instOfAgentPerm_val_public (τ ρ) hpub]
        · have hpriv : k ≤ (π t).val := not_lt.mp hpub
          rw [instOfAgentPerm_val_private ρ hpriv, instOfAgentPerm_val_private (τ ρ) hpriv]
          set j : Fin n :=
            ⟨(π t).val / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (π t).isLt (mul_comm n k))⟩
          have hj_ne0 : j ≠ 0 := by
            intro h0
            have hdiv0 : (π t).val / k = 0 := congrArg Fin.val h0
            have hpos : 0 < (π t).val / k := Nat.div_pos hpriv hk
            omega
          have hj_nej0 : j ≠ j₀ := by
            intro heq
            have hmem_pref : π t ∈ permPrefixSet π s hs := by
              rw [mem_permPrefixSet_iff]; simpa using ht
            have hmem_blk : π t ∈ blockItemSet n k j₀ := by
              rw [mem_blockItemSet_iff]; exact congrArg Fin.val heq
            exact Finset.disjoint_left.mp hj₀_disj hmem_pref hmem_blk
          have hτj : (τ ρ) j = ρ j := by
            change (ρ * sw) j = ρ j
            simp [Equiv.Perm.coe_mul, sw, Equiv.swap_apply_of_ne_of_ne hj_ne0 hj_nej0]
          rw [hτj]
      have hrun_eq : ∀ t : Fin (n * k), t.val < s → alg.run I₁.val t = alg.run I₂.val t := by
        intro t ht
        exact alg.run_eq_of_prefix_eq fun u hu ↦ hpref_eq u (lt_of_le_of_lt hu ht)
      have hbound_pub : ∀ (σ : Equiv.Perm (Fin n)),
          alg.valOn ((instOfAgentPerm n k σ).permute π) ≤
            (B.card : ℝ) +
              ∑ t ∈ A, alg.run ((instOfAgentPerm n k σ).permute π).val t (σ 0) := by
        intro σ
        set Iσ := (instOfAgentPerm n k σ).permute π
        rw [OnlineFracAlg.valOn_eq]
        refine (minAgentValue_le Iσ _ (σ 0)).trans ?_
        rw [agentValue_eq_sum]
        have hterm : ∀ t : Fin (n * k),
            Iσ.val t (σ 0) * alg.run Iσ.val t (σ 0) =
              if π t ∈ publicItemSet n k then alg.run Iσ.val t (σ 0) else 0 := by
          intro t
          simp only [Iσ, SantaClausInstance.permute_val]
          by_cases hpub : π t ∈ publicItemSet n k
          · have hlt : (π t).val < k := mem_publicItemSet_iff.mp hpub
            simp [hpub, instOfAgentPerm_val_public σ hlt]
          · have hge : k ≤ (π t).val := not_lt.mp (fun h ↦ hpub (mem_publicItemSet_iff.mpr h))
            simp [hpub, instOfAgentPerm_val_pubAgent_private σ hge]
        simp_rw [hterm, ← Finset.sum_filter]
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro t h1 h2
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        have hunion : Finset.univ.filter (fun t : Fin (n * k) ↦ π t ∈ publicItemSet n k) =
            A ∪ B := by
          ext t
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            rcases lt_or_ge t.val s with hlt | hge
            · exact Or.inl ⟨hlt, h⟩
            · exact Or.inr ⟨hge, h⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        rw [hunion, Finset.sum_union hdisj, add_comm]
        gcongr
        calc ∑ t ∈ B, alg.run Iσ.val t (σ 0)
            ≤ ∑ _t ∈ B, (1 : ℝ) :=
              Finset.sum_le_sum fun t _ ↦ (alg.isFracAlloc_run Iσ.val).le_one t (σ 0)
          _ = (B.card : ℝ) := by simp
      have hb1 := hbound_pub ρ
      have hb2 := hbound_pub (τ ρ)
      have hτ0 : (τ ρ) 0 = ρ j₀ := by
        change (ρ * sw) 0 = ρ j₀
        simp [Equiv.Perm.coe_mul, sw]
      have hsum2_eq : ∑ t ∈ A, alg.run I₂.val t ((τ ρ) 0) =
          ∑ t ∈ A, alg.run I₁.val t (ρ j₀) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hts : t.val < s := (Finset.mem_filter.mp ht).2.1
        rw [hτ0, hrun_eq t hts]
      have hpair_sum :
          ∑ t ∈ A, alg.run I₁.val t (ρ 0) + ∑ t ∈ A, alg.run I₁.val t (ρ j₀) ≤ (A.card : ℝ) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ t ∈ A, (alg.run I₁.val t (ρ 0) + alg.run I₁.val t (ρ j₀))
            ≤ ∑ _t ∈ A, (1 : ℝ) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              have hne : ρ 0 ≠ ρ j₀ := fun h ↦ hj₀_ne (ρ.injective h).symm
              have hsub : ({ρ 0, ρ j₀} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun i _ _ ↦ (alg.isFracAlloc_run I₁.val).nonneg t i)
              rw [Finset.sum_pair hne] at hle
              exact hle.trans ((alg.isFracAlloc_run I₁.val).sum_le_one t)
          _ = (A.card : ℝ) := by simp
      have hAB_R : (A.card : ℝ) + (B.card : ℝ) = (k : ℝ) := by exact_mod_cast hAB_card
      have hq_A : q_min ≤ (A.card : ℝ) := by rw [hA_card]; exact hq_ge
      change alg.valOn I₁ + alg.valOn I₂ ≤ 2 * (k : ℝ) - q_min
      change alg.valOn I₁ ≤ (B.card : ℝ) + ∑ t ∈ A, alg.run I₁.val t (ρ 0) at hb1
      change alg.valOn I₂ ≤ (B.card : ℝ) + ∑ t ∈ A, alg.run I₂.val t ((τ ρ) 0) at hb2
      rw [hsum2_eq] at hb2
      linarith
    have hsum_τ : ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k (τ ρ)).permute π) =
        ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k ρ).permute π) :=
      Fintype.sum_equiv τ _ _ fun _ ↦ rfl
    have hsum_le :
        2 * ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k ρ).permute π) ≤
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (2 * (k : ℝ) - q_min) := by
      calc 2 * ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k ρ).permute π)
          = ∑ ρ : Equiv.Perm (Fin n),
              (alg.valOn ((instOfAgentPerm n k ρ).permute π) +
                alg.valOn ((instOfAgentPerm n k (τ ρ)).permute π)) := by
            rw [Finset.sum_add_distrib, hsum_τ]; ring
        _ ≤ ∑ _ρ : Equiv.Perm (Fin n), (2 * (k : ℝ) - q_min) :=
            Finset.sum_le_sum fun ρ _ ↦ hpair ρ
        _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (2 * (k : ℝ) - q_min) := by simp; ring
    have hN_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
    have hdiv := mul_le_mul_of_nonneg_left hsum_le
      (by positivity : (0 : ℝ) ≤ (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹)
    have hL : (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
          (2 * ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k ρ).permute π)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k ρ).permute π) := by
      field_simp [hN_pos.ne']
    have hR : (2 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (2 * (k : ℝ) - q_min)) =
        (k : ℝ) - q_min / 2 := by
      field_simp [hN_pos.ne']
    linarith
  -- Step 3: Average over all permutations `π` and swap sums.
  have havg_all :
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∑ ρ : Equiv.Perm (Fin n), alg.expectedValRandomOrder (instOfAgentPerm n k ρ) ≤
        (k : ℝ) - (q_min / 2) *
          ((Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
              GoodSinglePerm hs q_min π)).card : ℝ)) := by
    simp_rw [OnlineFracAlg.expectedValRandomOrder_eq]
    have hswap :
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
            ∑ ρ : Equiv.Perm (Fin n),
              ((Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
                ∑ π : Equiv.Perm (Fin (n * k)),
                  alg.valOn ((instOfAgentPerm n k ρ).permute π)) =
          (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin (n * k)),
              ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
                ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k ρ).permute π)) := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹,
        mul_assoc, Finset.sum_comm]
      congr 1
      rw [Finset.mul_sum]
    rw [hswap]
    have hpt : ∀ π : Equiv.Perm (Fin (n * k)),
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
            ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k ρ).permute π) ≤
          (k : ℝ) - if GoodSinglePerm hs q_min π then q_min / 2 else 0 := by
      intro π
      by_cases hg : GoodSinglePerm hs q_min π
      · simp only [hg, ite_true]
        exact hgood_avg π hg
      · simp only [hg, ite_false, sub_zero]
        have hN_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
        calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
              ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k ρ).permute π)
            ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ _ρ : Equiv.Perm (Fin n), (k : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ ↦ hval_le_k ρ π)
                (inv_nonneg.mpr hN_pos.le)
          _ = (k : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp [hN_pos.ne']
    have hM_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin (n * k)))
    calc (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin (n * k)),
              ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
                ∑ ρ : Equiv.Perm (Fin n), alg.valOn ((instOfAgentPerm n k ρ).permute π))
        ≤ (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin (n * k)),
              ((k : ℝ) - if GoodSinglePerm hs q_min π then q_min / 2 else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦ hpt π)
            (inv_nonneg.mpr hM_pos.le)
      _ = (k : ℝ) - (q_min / 2) *
            ((Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
              ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
                GoodSinglePerm hs q_min π)).card : ℝ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
          field_simp [hM_pos.ne']
  exact exists_le_of_avg_le _ havg_all

/-- Small-gap random-order lower bound (`γ ∈ (0, 1 / 100]`): using the single-block private/public
construction (`instOfAgentPerm`) together with Lemma 3.3 (`lem_public_items`) and Lemma 3.4
(`lem_private_items`). -/
private theorem thm_lower_small_gamma {γ : ℝ} (hγ0 : 0 < γ) (hγ_le : γ ≤ 1 / 100) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n],
      ∃ k : ℕ, 0 < k ∧
        (1 / 20000 : ℝ) * Real.log (n : ℝ) / γ ≤ (k : ℝ) ∧
        (k : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ ∧
        ∀ (alg : OnlineFracAlg (n * k) n),
          ∃ inst : SantaClausInstance (n * k) n,
            optInt inst = (k : ℝ) ∧ optFrac inst = (k : ℝ) ∧
              alg.expectedValRandomOrder inst < (1 - γ) * optInt inst := by
  classical
  refine ⟨max 10 (max (Nat.ceil (Real.exp 25600)) (Nat.ceil (1 / γ))), fun n hn _ ↦ ?_⟩
  have hn10 : 10 ≤ n := le_trans (le_max_left _ _) hn
  have hn_exp : Real.exp 25600 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  have hn_invγ : 1 / γ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hlog_ge : (25600 : ℝ) ≤ Real.log (n : ℝ) := by
    calc (25600 : ℝ) = Real.log (Real.exp 25600) := (Real.log_exp 25600).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hn_exp
  set k : ℕ := Nat.floor ((1 / 10000 : ℝ) * Real.log (n : ℝ) / γ)
  have htarget_ge : (256 : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ := by
    have h1 : (256 : ℝ) * γ ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) := by nlinarith
    exact (le_div_iff₀ hγ0).mpr h1
  have hk_le : (k : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ := Nat.floor_le (by linarith)
  have hk_gt : (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hk_ge : (1 / 20000 : ℝ) * Real.log (n : ℝ) / γ ≤ (k : ℝ) := by
    have hhalf : (1 / 20000 : ℝ) * Real.log (n : ℝ) / γ =
        ((1 / 10000 : ℝ) * Real.log (n : ℝ) / γ) / 2 := by ring
    linarith
  have hk_pos : 0 < k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨k, hk_pos, hk_ge, hk_le, fun alg ↦ ?_⟩
  set eps0 : ℝ := 26 * γ
  set s : ℕ := Nat.floor (eps0 * ((n * k : ℕ) : ℝ))
  have hm_pos : 0 < n * k := Nat.mul_pos (by omega) hk_pos
  have hm_Rpos : (0 : ℝ) < ((n * k : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
  have hs_leR : (s : ℝ) ≤ eps0 * ((n * k : ℕ) : ℝ) := Nat.floor_le (by dsimp [eps0]; positivity)
  have hs_gtR : eps0 * ((n * k : ℕ) : ℝ) - 1 < (s : ℝ) := Nat.sub_one_lt_floor _
  set eps : ℝ := (s : ℝ) / ((n * k : ℕ) : ℝ)
  have heps_le : eps ≤ 26 * γ := by
    dsimp [eps]; exact (div_le_iff₀ hm_Rpos).mpr hs_leR
  have heps_lt_half : eps ≤ 26 / 100 := by linarith
  have hinv_nk : 1 / ((n * k : ℕ) : ℝ) ≤ γ := by
    have h1 : (1 / γ) ≤ ((n * k : ℕ) : ℝ) := by
      have hnk_ge : (n : ℝ) ≤ ((n * k : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right n hk_pos
      linarith
    have hmul := (div_le_iff₀ hγ0).mp h1
    rw [div_le_iff₀ hm_Rpos]
    linarith
  have heps_ge : 25 * γ ≤ eps := by
    have h1 : eps0 - 1 / ((n * k : ℕ) : ℝ) < eps := by
      dsimp [eps]
      rw [lt_div_iff₀ hm_Rpos]
      have hcancel : 1 / ((n * k : ℕ) : ℝ) * ((n * k : ℕ) : ℝ) = 1 :=
        one_div_mul_cancel hm_Rpos.ne'
      linarith [show (eps0 - 1 / ((n * k : ℕ) : ℝ)) * ((n * k : ℕ) : ℝ) =
        eps0 * ((n * k : ℕ) : ℝ) - 1 by rw [sub_mul, hcancel]]
    dsimp [eps0] at h1
    linarith
  have heps_nonneg : 0 ≤ eps := by linarith
  have h1me_pos : 0 < 1 - eps := by linarith
  have hs_pos : 0 < s := by
    have hpos : (0 : ℝ) < (s : ℝ) := by
      have : (0 : ℝ) < eps := by linarith
      dsimp [eps] at this
      exact (div_pos_iff_of_pos_right hm_Rpos).mp this
    exact_mod_cast hpos
  have hs_lt : s < n * k := by
    have hlt : (s : ℝ) < ((n * k : ℕ) : ℝ) := by
      have : eps < 1 := by linarith
      exact (div_lt_one hm_Rpos).mp this
    exact_mod_cast hlt
  -- Bound the public-item bad event by `1 / 8` via Lemma 3.3 (`lem_public_items`).
  set q_min : ℝ := (5 * eps / 12) * (k : ℝ)
  have hpub_bad :
      (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
            ((permPrefixSet π s hs_lt.le ∩ publicItemSet n k).card : ℝ) ≤ q_min)).card : ℝ) ≤
        1 / 8 := by
    have hlem := lem_public_items (n := n) hk_pos hs_lt.le
    have hexp_ge4 : (4 : ℝ) ≤ eps * (k : ℝ) / 8 := by
      have hprod : (25 / 20000 : ℝ) * Real.log (n : ℝ) ≤ eps * (k : ℝ) := by
        calc (25 / 20000 : ℝ) * Real.log (n : ℝ)
            = (25 * γ) * ((1 / 20000 : ℝ) * Real.log (n : ℝ) / γ) := by field_simp [hγ0.ne']
          _ ≤ eps * (k : ℝ) := mul_le_mul heps_ge hk_ge (by positivity) (by linarith)
      linarith
    have h2exp : 2 * Real.exp (-(eps * (k : ℝ) / 8)) ≤ 1 / 8 := by
      calc 2 * Real.exp (-(eps * (k : ℝ) / 8))
          ≤ 2 * Real.exp (-4 : ℝ) := by gcongr
        _ = 2 * (Real.exp (-1 : ℝ)) ^ 4 := by
            rw [← Real.exp_nat_mul]
            congr 1
            norm_num
        _ ≤ 2 * (1 / 2 : ℝ) ^ 4 := by gcongr; exact exp_neg_one_le_half
        _ = 1 / 8 := by norm_num
    exact hlem.trans h2exp
  -- Bound the private-item bad event by `1 / 4` via Lemma 3.4 (`lem_private_items`).
  have hpriv_bad :
      (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
            ∀ j : Fin (n - 1),
              (permPrefixSet π s hs_lt.le ∩
                blockItemSet n k ⟨j.val + 1, by omega⟩).Nonempty)).card : ℝ) ≤
        1 / 4 := by
    have hn_large : 2 / (1 - eps) ≤ (n : ℝ) := by
      have h1 : 2 / (1 - eps) ≤ 4 := by
        rw [div_le_iff₀ h1me_pos]; linarith
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      linarith
    have hlem :=
      lem_private_items (n := n) (k := k) (s := s) (by omega) hk_pos hs_pos hs_lt hn_large
    have hek_le : eps * (k : ℝ) / (1 - eps) ≤ (1 / 100 : ℝ) * Real.log (n : ℝ) := by
      have hnum : eps * (k : ℝ) ≤ (26 / 10000 : ℝ) * Real.log (n : ℝ) := by
        calc eps * (k : ℝ)
            ≤ (26 * γ) * ((1 / 10000 : ℝ) * Real.log (n : ℝ) / γ) :=
              mul_le_mul heps_le hk_le (by positivity) (by positivity)
          _ = (26 / 10000 : ℝ) * Real.log (n : ℝ) := by field_simp [hγ0.ne']
      rw [div_le_iff₀ h1me_pos]
      nlinarith
    have hlog_nm1 : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n - 1 : ℕ) : ℝ) := by
      have hsq : (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by
        have hnat : n ≤ (n - 1) ^ 2 := by
          have hsub : n - 1 + 1 = n := by omega
          nlinarith
        exact_mod_cast hnat
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ)) hsq
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hexp_inner : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ (-(eps * (k : ℝ) / (1 - eps))) := by
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        have : 0 < n - 1 := by omega
        positivity
      have hrw : ((n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ (-(eps * (k : ℝ) / (1 - eps))) =
          Real.exp (Real.log ((n - 1 : ℕ) : ℝ) - Real.log 4 * (eps * (k : ℝ) / (1 - eps))) := by
        calc ((n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ (-(eps * (k : ℝ) / (1 - eps)))
            = Real.exp (Real.log ((n - 1 : ℕ) : ℝ)) *
                Real.exp (Real.log 4 * (-(eps * (k : ℝ) / (1 - eps)))) := by
              rw [Real.exp_log hnm1_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
          _ = Real.exp (Real.log ((n - 1 : ℕ) : ℝ) - Real.log 4 * (eps * (k : ℝ) / (1 - eps))) := by
              rw [← Real.exp_add]; congr 1; ring
      rw [hrw]
      have harg : (1 : ℝ) ≤
          Real.log ((n - 1 : ℕ) : ℝ) - Real.log 4 * (eps * (k : ℝ) / (1 - eps)) := by
        have hfrac_nonneg : 0 ≤ eps * (k : ℝ) / (1 - eps) := by positivity
        have hprod : Real.log 4 * (eps * (k : ℝ) / (1 - eps)) ≤
            2 * ((1 / 100 : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul log_four_le_two hek_le hfrac_nonneg (by norm_num)
        linarith
      calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp (Real.log ((n - 1 : ℕ) : ℝ) - Real.log 4 * (eps * (k : ℝ) / (1 - eps))) :=
            Real.exp_le_exp.mpr harg
    have hbound : Real.exp (-((n - 1 : ℕ) : ℝ) *
        (4 : ℝ) ^ (-(eps * (k : ℝ) / (1 - eps)))) ≤ 1 / 4 := by
      calc Real.exp (-((n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ (-(eps * (k : ℝ) / (1 - eps))))
          ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-1 : ℝ)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_le_half 2
        _ = 1 / 4 := by norm_num
    exact hlem.trans hbound
  -- Union bound: `Pr[GoodSinglePerm] ≥ 1 - 1 / 8 - 1 / 4 = 5 / 8`.
  have hgood_prob :
      (5 / 8 : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
          GoodSinglePerm hs_lt.le q_min π)).card : ℝ) := by
    let F_good := Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
      GoodSinglePerm hs_lt.le q_min π)
    let F_pub := Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
      ((permPrefixSet π s hs_lt.le ∩ publicItemSet n k).card : ℝ) ≤ q_min)
    let F_priv := Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
      ∀ j : Fin (n - 1),
        (permPrefixSet π s hs_lt.le ∩ blockItemSet n k ⟨j.val + 1, by omega⟩).Nonempty)
    have hcov : (Finset.univ : Finset (Equiv.Perm (Fin (n * k)))) ⊆
        F_good ∪ (F_pub ∪ F_priv) := by
      intro π _
      by_cases hpub : ((permPrefixSet π s hs_lt.le ∩ publicItemSet n k).card : ℝ) ≤ q_min
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpub⟩))
      · by_cases hpriv : ∀ j : Fin (n - 1),
            (permPrefixSet π s hs_lt.le ∩ blockItemSet n k ⟨j.val + 1, by omega⟩).Nonempty
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpriv⟩))
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
          · linarith
          · push Not at hpriv
            obtain ⟨j, hj⟩ := hpriv
            refine ⟨⟨j.val + 1, by omega⟩, ?_, Finset.disjoint_iff_inter_eq_empty.mpr hj⟩
            intro h0
            have := congrArg Fin.val h0
            simp only [Fin.val_zero] at this
            omega
    have hcard : Fintype.card (Equiv.Perm (Fin (n * k))) ≤
        F_good.card + F_pub.card + F_priv.card := by
      calc Fintype.card (Equiv.Perm (Fin (n * k)))
          = (Finset.univ : Finset (Equiv.Perm (Fin (n * k)))).card := by simp
        _ ≤ (F_good ∪ (F_pub ∪ F_priv)).card := Finset.card_le_card hcov
        _ ≤ F_good.card + (F_pub ∪ F_priv).card := Finset.card_union_le _ _
        _ ≤ F_good.card + (F_pub.card + F_priv.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = F_good.card + F_pub.card + F_priv.card := by omega
    have hcardR : (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ) ≤
        (F_good.card : ℝ) + (F_pub.card : ℝ) + (F_priv.card : ℝ) := by exact_mod_cast hcard
    have hM_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin (n * k)))
    have hmul := mul_le_mul_of_nonneg_left hcardR (inv_nonneg.mpr hM_pos.le)
    rw [inv_mul_cancel₀ hM_pos.ne', mul_add, mul_add] at hmul
    change (5 / 8 : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ * (F_good.card : ℝ)
    linarith
  -- Conclude via `single_block_yao_bound`.
  obtain ⟨ρ, hρ⟩ := single_block_yao_bound hk_pos hs_lt.le q_min alg
  refine ⟨instOfAgentPerm n k ρ, optInt_instOfAgentPerm ρ, optFrac_instOfAgentPerm ρ, ?_⟩
  rw [optInt_instOfAgentPerm]
  have hq_ge : (125 / 12 : ℝ) * γ * (k : ℝ) ≤ q_min := by
    dsimp [q_min]
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hloss : (625 / 192 : ℝ) * γ * (k : ℝ) ≤
      (q_min / 2) *
        ((Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
            GoodSinglePerm hs_lt.le q_min π)).card : ℝ)) := by
    have h1 : (125 / 24 : ℝ) * γ * (k : ℝ) ≤ q_min / 2 := by linarith
    have h2 : (125 / 24 : ℝ) * γ * (k : ℝ) * (5 / 8 : ℝ) ≤
        (q_min / 2) *
          ((Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
            ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
              GoodSinglePerm hs_lt.le q_min π)).card : ℝ)) :=
      mul_le_mul h1 hgood_prob (by norm_num)
        (by linarith [show (0 : ℝ) ≤ γ * (k : ℝ) by positivity])
    linarith
  have hgk_pos : (0 : ℝ) < γ * (k : ℝ) := mul_pos hγ0 (Nat.cast_pos.mpr hk_pos)
  linarith

/-! ### Part C: Unified Theorems 3.1 (`thm:lower`) and 1.5 (`thm:main_lower`) -/

/-- **Random-order impossibility bound (deterministic online fractional form)** (`thm:lower` /
`thm:main_lower`, `main.tex:212-214, 445-451`): for every `γ ∈ (0, 1)`, for all sufficiently large
`n ≥ N₀`, there exists `k ∈ [(1/20000) · (ln n) / γ, (1/10000) · (ln n) / γ]` such that no
deterministic causal online fractional algorithm on `n * k` items and `n` agents achieves
random-order expected value `(1 - γ) · optInt` on all instances with `optInt = optFrac = k`. -/
theorem thm_random_order_lower_frac {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n],
      ∃ k : ℕ, 0 < k ∧
        (1 / 20000 : ℝ) * Real.log (n : ℝ) / γ ≤ (k : ℝ) ∧
        (k : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ ∧
        ∀ (alg : OnlineFracAlg (n * k) n),
          ∃ inst : SantaClausInstance (n * k) n,
            optInt inst = (k : ℝ) ∧ optFrac inst = (k : ℝ) ∧
              alg.expectedValRandomOrder inst < (1 - γ) * optInt inst := by
  by_cases hsmall : γ ≤ 1 / 100
  · exact thm_lower_small_gamma hγ0 hsmall
  · exact thm_lower_large_gamma (lt_of_not_ge hsmall) hγ1

/-- **Random-order impossibility bound (randomized online fractional form)** (`thm:lower` /
`thm:main_lower`): extends `thm_random_order_lower_frac` to any randomized online fractional
algorithm via concavity dominance (`OnlineRandFracAlg.expectedValRandomOrder_le_expectedAlloc`). -/
theorem thm_random_order_lower_randFrac {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n],
      ∃ k : ℕ, 0 < k ∧
        (1 / 20000 : ℝ) * Real.log (n : ℝ) / γ ≤ (k : ℝ) ∧
        (k : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ ∧
        ∀ {Ω : Type*} [Fintype Ω] (alg : OnlineRandFracAlg Ω (n * k) n),
          ∃ inst : SantaClausInstance (n * k) n,
            optInt inst = (k : ℝ) ∧ optFrac inst = (k : ℝ) ∧
              alg.expectedValRandomOrder inst < (1 - γ) * optInt inst := by
  obtain ⟨N₀, hN₀⟩ := thm_random_order_lower_frac hγ0 hγ1
  refine ⟨N₀, fun n hn _ ↦ ?_⟩
  obtain ⟨k, hk0, hk_lo, hk_hi, halg⟩ := hN₀ n hn
  refine ⟨k, hk0, hk_lo, hk_hi, fun alg ↦ ?_⟩
  obtain ⟨inst, hint, hfrac, hlt⟩ := halg alg.expectedAlloc
  exact ⟨inst, hint, hfrac, (alg.expectedValRandomOrder_le_expectedAlloc inst).trans_lt hlt⟩

/-- **Random-order impossibility bound (behavioral randomized online integral form)** (`thm:lower` /
`thm:main_lower`): extends `thm_random_order_lower_frac` to any behavioral randomized online
integral algorithm via concavity dominance
(`OnlineRandIntAlg.expectedValRandomOrder_le_expectedAlloc`). -/
theorem thm_random_order_lower_randInt {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n],
      ∃ k : ℕ, 0 < k ∧
        (1 / 20000 : ℝ) * Real.log (n : ℝ) / γ ≤ (k : ℝ) ∧
        (k : ℝ) ≤ (1 / 10000 : ℝ) * Real.log (n : ℝ) / γ ∧
        ∀ (alg : OnlineRandIntAlg (n * k) n),
          ∃ inst : SantaClausInstance (n * k) n,
            optInt inst = (k : ℝ) ∧ optFrac inst = (k : ℝ) ∧
              alg.expectedValRandomOrder inst < (1 - γ) * optInt inst := by
  obtain ⟨N₀, hN₀⟩ := thm_random_order_lower_frac hγ0 hγ1
  refine ⟨N₀, fun n hn _ ↦ ?_⟩
  obtain ⟨k, hk0, hk_lo, hk_hi, halg⟩ := hN₀ n hn
  refine ⟨k, hk0, hk_lo, hk_hi, fun alg ↦ ?_⟩
  obtain ⟨inst, hint, hfrac, hlt⟩ := halg alg.expectedAlloc
  exact ⟨inst, hint, hfrac, (alg.expectedValRandomOrder_le_expectedAlloc inst).trans_lt hlt⟩

/-- **Theorem 3.1 (`thm:lower`, `main.tex:445-451`, threshold contrapositive form for randomized
online integral algorithms)**: there exists an absolute constant `C > 0` (`C = 1 / 20000`) such
that for every `γ ∈ (0, 1)` and all sufficiently large `n ≥ N₀`, if a family of behavioral
randomized online integral algorithms guarantees `ALG ≥ (1 - γ) · OPT` in the random-order model
on all instances with `OPT ≥ T`, then necessarily `T ≥ C · (ln n) / γ`. -/
theorem thm_lower :
    ∃ C : ℝ, 0 < C ∧
      ∀ {γ : ℝ}, 0 < γ → γ < 1 →
        ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n] (T : ℝ),
          (∀ (m : ℕ), ∃ (alg : OnlineRandIntAlg m n),
            ∀ inst : SantaClausInstance m n, T ≤ optInt inst →
              (1 - γ) * optInt inst ≤ alg.expectedValRandomOrder inst) →
          C * Real.log (n : ℝ) / γ ≤ T := by
  refine ⟨1 / 20000, by norm_num, fun {γ} hγ0 hγ1 ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := thm_random_order_lower_randInt hγ0 hγ1
  refine ⟨N₀, fun n hn _ T hcomp ↦ ?_⟩
  obtain ⟨k, _, hk_lo, _, halg⟩ := hN₀ n hn
  by_contra hlt
  push Not at hlt
  obtain ⟨alg, hguarantee⟩ := hcomp (n * k)
  obtain ⟨inst, hint, _, hfail⟩ := halg alg
  have hT_le : T ≤ optInt inst := by rw [hint]; linarith
  have hok := hguarantee inst hT_le
  linarith

/-- **Theorem 3.1 (`thm:lower`, `main.tex:445-451`, threshold contrapositive form for randomized
online fractional algorithms)**. -/
theorem thm_lower_randFrac :
    ∃ C : ℝ, 0 < C ∧
      ∀ {γ : ℝ}, 0 < γ → γ < 1 →
        ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n] (T : ℝ),
          (∀ (m : ℕ), ∃ (Ω : Type) (_ : Fintype Ω) (alg : OnlineRandFracAlg Ω m n),
            ∀ inst : SantaClausInstance m n, T ≤ optInt inst →
              (1 - γ) * optInt inst ≤ alg.expectedValRandomOrder inst) →
          C * Real.log (n : ℝ) / γ ≤ T := by
  refine ⟨1 / 20000, by norm_num, fun {γ} hγ0 hγ1 ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := thm_random_order_lower_randFrac hγ0 hγ1
  refine ⟨N₀, fun n hn _ T hcomp ↦ ?_⟩
  obtain ⟨k, _, hk_lo, _, halg⟩ := hN₀ n hn
  by_contra hlt
  push Not at hlt
  obtain ⟨Ω, _, alg, hguarantee⟩ := hcomp (n * k)
  obtain ⟨inst, hint, _, hfail⟩ := halg alg
  have hT_le : T ≤ optInt inst := by rw [hint]; linarith
  have hok := hguarantee inst hT_le
  linarith

/-- **Theorem 1.5 (`thm:main_lower`, `main.tex:212-214`, randomized online integral form)**: there
exists an absolute constant `C > 0` (`C = 1 / 5000`) such that for every `ε ∈ (0, 1)` and all
sufficiently large `n ≥ N₀`, no family of randomized online integral algorithms achieves
competitive ratio `(1 - ε)` in the random-order model across instances with
`OPT < C · (ln n) / ε`. -/
theorem thm_main_lower :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n],
          ¬ (∀ (m : ℕ), ∃ (alg : OnlineRandIntAlg m n),
            ∀ inst : SantaClausInstance m n, optInt inst < C * Real.log (n : ℝ) / ε →
              (1 - ε) * optInt inst ≤ alg.expectedValRandomOrder inst) := by
  refine ⟨1 / 5000, by norm_num, fun {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := thm_random_order_lower_randInt hε0 hε1
  refine ⟨max N₀ 2, fun n hn _ hcomp ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨k, _, _, hk_hi, halg⟩ := hN₀ n hnN₀
  obtain ⟨alg, hguarantee⟩ := hcomp (n * k)
  obtain ⟨inst, hint, _, hfail⟩ := halg alg
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hopt_lt : optInt inst < (1 / 5000 : ℝ) * Real.log (n : ℝ) / ε := by
    rw [hint]
    have hpos : 0 < (1 / 10000 : ℝ) * Real.log (n : ℝ) / ε := by positivity
    have h2 : (1 / 5000 : ℝ) * Real.log (n : ℝ) / ε =
        2 * ((1 / 10000 : ℝ) * Real.log (n : ℝ) / ε) := by ring
    linarith
  have hok := hguarantee inst hopt_lt
  linarith

/-- **Theorem 1.5 (`thm:main_lower`, `main.tex:212-214`, deterministic online fractional form)**:
the impossibility holds even for online fractional algorithms. -/
theorem thm_main_lower_frac :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n],
          ¬ (∀ (m : ℕ), ∃ (alg : OnlineFracAlg m n),
            ∀ inst : SantaClausInstance m n, optInt inst < C * Real.log (n : ℝ) / ε →
              (1 - ε) * optInt inst ≤ alg.expectedValRandomOrder inst) := by
  refine ⟨1 / 5000, by norm_num, fun {ε} hε0 hε1 ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := thm_random_order_lower_frac hε0 hε1
  refine ⟨max N₀ 2, fun n hn _ hcomp ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨k, _, _, hk_hi, halg⟩ := hN₀ n hnN₀
  obtain ⟨alg, hguarantee⟩ := hcomp (n * k)
  obtain ⟨inst, hint, _, hfail⟩ := halg alg
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hopt_lt : optInt inst < (1 / 5000 : ℝ) * Real.log (n : ℝ) / ε := by
    rw [hint]
    have hpos : 0 < (1 / 10000 : ℝ) * Real.log (n : ℝ) / ε := by positivity
    have h2 : (1 / 5000 : ℝ) * Real.log (n : ℝ) / ε =
        2 * ((1 / 10000 : ℝ) * Real.log (n : ℝ) / ε) := by ring
    linarith
  have hok := hguarantee inst hopt_lt
  linarith

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate witness verifying that both hard-instance families
(`privatePublicInstance` on `3` agents and `6` items, and `multiBlockInstance` on `6` agents,
`2` blocks of size `3`, and `12` items) satisfy `optInt = optFrac = 2 > 0` with strictly
heterogeneous valuations. -/
theorem witness_nondegenerate_instances :
    optInt (privatePublicInstance 3 2 (1 : Fin 3)) = 2 ∧
      optFrac (privatePublicInstance 3 2 (1 : Fin 3)) = 2 ∧
      optInt (multiBlockInstance 6 2 2 3 (by decide) (fun _ ↦ 1)) = 2 ∧
      optFrac (multiBlockInstance 6 2 2 3 (by decide) (fun _ ↦ 1)) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using optInt_privatePublicInstance (n := 3) (k := 2) (1 : Fin 3)
  · simpa using optFrac_privatePublicInstance (n := 3) (k := 2) (1 : Fin 3)
  · simpa using optInt_multiBlockInstance (n := 6) (k := 2) (B := 2) (r := 3)
      (by decide) (by decide) (fun _ ↦ 1)
  · simpa using optFrac_multiBlockInstance (n := 6) (k := 2) (B := 2) (r := 3)
      (by decide) (by decide) (fun _ ↦ 1)

end Papers.arxiv_2210_07333
