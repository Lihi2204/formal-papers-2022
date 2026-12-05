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
public import PaperLib.Combinatorics.Additive.EllenbergSaturation
public import PaperLib.Combinatorics.Additive.FoxLovaszRemoval
public import PaperLib.Combinatorics.Additive.PlunneckeRuzsa
public import PaperLib.Combinatorics.Additive.Regularization
public import PaperLib.Combinatorics.Additive.TricoloredSumFree

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Saturating the Entire Sumset from a Small Subset

This module formalizes Section 5 of Jacob Fox, Sammy Luo, Huy Tuan Pham, and
Yunkun Zhou, *Small subsets with large sumset: Beyond the Cauchy–Davenport bound*
(`arXiv:2210.07196`), together with Corollaries 1.5 and 1.6 from Section 1:

1. **General and bounded-doubling saturation upper bounds (Section 5.1)**:
   - `exists_subsets_mul_eq_union_small` (Theorem 5.1 / ): for subsets
     `S, T, X` of a group `G`, there exist `S' ⊆ S` and `T' ⊆ T` with
     `S * T = S' * T ∪ S * T'` and `#S' + #T' = o(#(X * S * T) ^ 2 / #X)`.
   - `exists_subsets_mul_eq_union_group` (Corollary 5.3 / ):
     specialization to finite groups giving `#S' + #T' = o(|G|)`.
   - `exists_subsets_add_eq_union_bounded_doubling` (Corollary 1.5 / Corollary 5.4 /
     ): in an abelian group, nonempty subsets `S, T` with `#S = #T` and
     `#(S + T) ≤ lam * #S` admit saturating subsets with `#S' + #T' = o(#S)`.
   - `exists_subsets_mul_eq_union_bounded_doubling` (Corollary 1.6 / Corollary 5.5 /
     ): in an arbitrary group, nonempty subsets `S, T` with `#S = #T`
     and `#(S * S * T) ≤ lam * #S` admit saturating subsets with `#S' + #T' = o(#S)`.
2. **Quantitative power-saving bounds in `𝔽_p^n` (Section 5.1)**:
   - `exists_subsets_add_eq_union_fintype_power_saving` (equation (7)): combining the greedy
     decomposition with `PaperLib.ZMod.fox_lovasz_arithmetic_triangle_removal` yields
     `#S' + #T' ≤ p ^ ((1 - 1 / (1 + C_p) + η) * n)`.
   - `exists_subsets_add_eq_union_ellenberg` (Corollary 5.7): Ellenberg's slice-rank saturation
     bound `#S' + #T' ≤ K * #S ^ (1 - c_p)` for bounded-doubling subsets in `𝔽_p^n`.
3. **Lower-bound constructions in `ℤ` and `𝔽_p^n` (Section 5.2)**:
   - `behrendSphere_no_three_ap` (Proposition 5.8 / ): Behrend's constant-norm
     sphere `behrendSphere m r n t` contains no nontrivial 3-term arithmetic progression when
     `m ≥ 2 * r` and `r ≥ 1`.
   - `exists_finset_int_saturation_lower` (Proposition 5.9): sets `A ⊆ ℤ` of size `≤ N` with
     `#(A + A) ≤ 6 * #A` requiring `#A' ≥ N * exp(-c * sqrt(log N))` whenever `A' + A = A + A`.
   - `exists_finset_zmod_vec_saturation_lower` (Proposition 5.11): via
     `PaperLib.ZMod.exists_tricolored_sumFree_ge_rpow`, sets `A ⊆ 𝔽_p^n` with `#(A + A) ≤ 6 * #A`
     requiring `#A' ≥ p ^ ((1 - c_p - ε) * n)` whenever `A' + A = A + A`.

## Main declarations

* `Papers.arxiv_2210_07196.exists_subsets_mul_eq_union_small`
* `Papers.arxiv_2210_07196.exists_subsets_mul_eq_union_group`
* `Papers.arxiv_2210_07196.exists_subsets_add_eq_union_bounded_doubling`
* `Papers.arxiv_2210_07196.exists_subsets_mul_eq_union_bounded_doubling`
* `Papers.arxiv_2210_07196.exists_subsets_add_eq_union_fintype_power_saving`
* `Papers.arxiv_2210_07196.exists_subsets_add_eq_union_ellenberg`
* `Papers.arxiv_2210_07196.behrendSphere_no_three_ap`
* `Papers.arxiv_2210_07196.exists_finset_int_saturation_lower`
* `Papers.arxiv_2210_07196.exists_finset_zmod_vec_saturation_lower`

## Source correspondence

From `main.tex` (`arXiv:2210.07196`, Section 5, lines 489–604):
*  (line 494): `exists_subsets_mul_eq_union_small`.
*  (line 520): `exists_subsets_mul_eq_union_group`.
*  (lines 108, 525): `exists_subsets_add_eq_union_bounded_doubling`.
*  (lines 114, 530): `exists_subsets_mul_eq_union_bounded_doubling`.
* Section 5.1, eq. (7) (lines 539–546): `exists_subsets_add_eq_union_fintype_power_saving`.
* Corollary 5.7 (line 552): `exists_subsets_add_eq_union_ellenberg`.
*  (line 560): `behrendSphere_no_three_ap`.
* Proposition 5.9 (line 573): `exists_finset_int_saturation_lower`.
* Proposition 5.11 (line 594): `exists_finset_zmod_vec_saturation_lower`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Section 5.1: General and Bounded-Doubling Saturation Upper Bounds -/

/-- **Theorem 5.1**: for every `η > 0`, there exists `N₀ ≥ 1` such that
for any group `G` and finite subsets `S, T, X ⊆ G` with `N₀ ≤ #(X * S * T)`, there exist `S' ⊆ S`
and `T' ⊆ T` satisfying `S * T = S' * T ∪ S * T'` and
`#S' + #T' ≤ η * #(X * S * T) ^ 2 / #X`. -/
theorem exists_subsets_mul_eq_union_small {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {G : Type*} [Group G] [DecidableEq G] (S T X : Finset G),
        N₀ ≤ #(X * S * T) →
          ∃ S' ⊆ S, ∃ T' ⊆ T,
            S * T = S' * T ∪ S * T' ∧
              (#S' + #T' : ℝ) ≤ η * (#(X * S * T) : ℝ) ^ 2 / (#X : ℝ) :=
  Finset.exists_subsets_mul_eq_union_small hη

/-- **Corollary 5.3**: for every `η > 0`, there exists `N₀ ≥ 1` such
that for any finite group `G` of order at least `N₀` and any subsets `S, T ⊆ G`, there exist
`S' ⊆ S` and `T' ⊆ T` satisfying `S * T = S' * T ∪ S * T'` and `#S' + #T' ≤ η * Fintype.card G`. -/
theorem exists_subsets_mul_eq_union_group {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S T : Finset G),
        N₀ ≤ Fintype.card G →
          ∃ S' ⊆ S, ∃ T' ⊆ T,
            S * T = S' * T ∪ S * T' ∧
              (#S' + #T' : ℝ) ≤ η * (Fintype.card G : ℝ) :=
  Finset.exists_subsets_mul_eq_union_card_le hη

@[to_additive]
private lemma card_le_card_mul_right_of_nonempty {G : Type*} [Group G] [DecidableEq G]
    {A B : Finset G} (hB : B.Nonempty) : #A ≤ #(A * B) := by
  obtain ⟨b, hb⟩ := hB
  refine (Finset.card_image_of_injective A (mul_left_injective b)).symm.trans_le
    (Finset.card_le_card ?_)
  intro z hz; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz; exact Finset.mul_mem_mul ha hb

/-- **Corollary 1.5 / Corollary 5.4**: for any `lam > 0` and `η > 0`,
there exists `N₀ : ℕ` such that for any abelian group `G` and nonempty subsets `S, T ⊆ G` with
`#S = #T`, `N₀ ≤ #S`, and `#(S + T) ≤ lam * #S`, there exist `S' ⊆ S` and `T' ⊆ T` satisfying
`S + T = (S' + T) ∪ (S + T')` and `(#S' : ℝ) + (#T' : ℝ) ≤ η * (#S : ℝ)`. -/
theorem exists_subsets_add_eq_union_bounded_doubling
    {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (S T : Finset G),
      S.Nonempty → T.Nonempty → #S = #T → N₀ ≤ #S →
      (#(S + T) : ℝ) ≤ lam * (#S : ℝ) →
      ∃ S' ⊆ S, ∃ T' ⊆ T,
        S + T = (S' + T) ∪ (S + T') ∧ (#S' : ℝ) + (#T' : ℝ) ≤ η * (#S : ℝ) := by
  let M : ℝ := max 1 lam
  have hM_pos : 0 < M := lt_max_of_lt_right hlam
  obtain ⟨N₀, _, hsmall⟩ := Finset.exists_subsets_add_eq_union_small (div_pos hη (pow_pos hM_pos 8))
  refine ⟨N₀, fun {G} _ _ S T hS hT hST_card hN hST_le ↦ ?_⟩
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hZ_eq : S + S + T = 1 • T - 0 • T + 2 • S - 0 • S := by
    simp only [one_nsmul, zero_nsmul, sub_zero, two_nsmul]; ac_rfl
  have hZ_le : (#(S + S + T) : ℝ) ≤ M ^ 4 * (#S : ℝ) := by
    rw [hZ_eq]
    simpa [M] using Finset.card_nsmul_sub_nsmul_add_nsmul_sub_nsmul_le hS hST_card hST_le 1 0 2 0
  have hS_le_Z : #S ≤ #(S + S + T) := by
    rw [add_assoc]; exact card_le_card_add_right_of_nonempty (hS.add hT)
  obtain ⟨S', hS'_sub, T', hT'_sub, hcov, hbound⟩ := hsmall S T S (hN.trans hS_le_Z)
  refine ⟨S', hS'_sub, T', hT'_sub, hcov, ?_⟩
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hS_ne : (#S : ℝ) ≠ 0 := hS_pos.ne'
  calc (#S' : ℝ) + (#T' : ℝ)
      ≤ (η / M ^ 8) * (#(S + S + T) : ℝ) ^ 2 / (#S : ℝ) := hbound
    _ ≤ (η / M ^ 8) * (M ^ 4 * (#S : ℝ)) ^ 2 / (#S : ℝ) := by gcongr
    _ = η * (#S : ℝ) := by field_simp

/-- **Corollary 1.6 / Corollary 5.5**: for any `lam > 0` and
`η > 0`, there exists `N₀ : ℕ` such that for any group `G` and nonempty subsets `S, T ⊆ G` with
`#S = #T`, `N₀ ≤ #S`, and `#(S * S * T) ≤ lam * #S`, there exist `S' ⊆ S` and `T' ⊆ T`
satisfying `S * T = (S' * T) ∪ (S * T')` and `(#S' : ℝ) + (#T' : ℝ) ≤ η * (#S : ℝ)`. -/
theorem exists_subsets_mul_eq_union_bounded_doubling
    {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {G : Type*} [Group G] [DecidableEq G] (S T : Finset G),
      S.Nonempty → T.Nonempty → #S = #T → N₀ ≤ #S →
      (#(S * S * T) : ℝ) ≤ lam * (#S : ℝ) →
      ∃ S' ⊆ S, ∃ T' ⊆ T,
        S * T = (S' * T) ∪ (S * T') ∧ (#S' : ℝ) + (#T' : ℝ) ≤ η * (#S : ℝ) := by
  obtain ⟨N₀, _, hsmall⟩ :=
    Finset.exists_subsets_mul_eq_union_small (div_pos hη (sq_pos_of_pos hlam))
  refine ⟨N₀, fun {G} _ _ S T hS hT _ hN hSST_le ↦ ?_⟩
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hS_le_Z : #S ≤ #(S * S * T) := by
    rw [mul_assoc]; exact card_le_card_mul_right_of_nonempty (hS.mul hT)
  obtain ⟨S', hS'_sub, T', hT'_sub, hcov, hbound⟩ := hsmall S T S (hN.trans hS_le_Z)
  refine ⟨S', hS'_sub, T', hT'_sub, hcov, ?_⟩
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hS_ne : (#S : ℝ) ≠ 0 := hS_pos.ne'
  calc (#S' : ℝ) + (#T' : ℝ)
      ≤ (η / lam ^ 2) * (#(S * S * T) : ℝ) ^ 2 / (#S : ℝ) := hbound
    _ ≤ (η / lam ^ 2) * (lam * (#S : ℝ)) ^ 2 / (#S : ℝ) := by gcongr
    _ = η * (#S : ℝ) := by field_simp

/-- **Section 5.1, Equation (7)** (quantitative sumset saturation in `𝔽_p^n` via the Fox–Lovász
arithmetic removal lemma): via `PaperLib.ZMod.fox_lovasz_arithmetic_triangle_removal`, for every
prime `p` and every `η > 0`, there exists `N₀ : ℕ` such that for every `n ≥ N₀` and all subsets
`S, T ⊆ Fin n → ZMod p`, there exist `S' ⊆ S` and `T' ⊆ T` satisfying
`S + T = (S' + T) ∪ (S + T')` and
`#S' + #T' ≤ p ^ ((1 - 1 / (1 + ZMod.arithmeticRemovalExponent p) + η) * n)`. -/
theorem exists_subsets_add_eq_union_fintype_power_saving
    {p : ℕ} [Fact p.Prime] {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ (S T : Finset (Fin n → ZMod p)),
        ∃ S' ⊆ S, ∃ T' ⊆ T,
          S + T = (S' + T) ∪ (S + T') ∧
            (#S' : ℝ) + (#T' : ℝ) ≤
              (p : ℝ) ^ ((1 - 1 / (1 + ZMod.arithmeticRemovalExponent p) + η) * (n : ℝ)) := by
  have hp : p.Prime := ‹Fact p.Prime›.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by linarith
  let C : ℝ := ZMod.arithmeticRemovalExponent p
  have hC_gt2 : 2 < C := ZMod.two_lt_arithmeticRemovalExponent hp.two_le
  have hC_pos : 0 < C := by linarith
  have h1C_pos : 0 < 1 + C := by linarith
  let η₁ : ℝ := η / 2
  have hη₁ : 0 < η₁ := half_pos hη
  obtain ⟨δ₀, hδ₀, hFL_spec⟩ := PaperLib.ZMod.fox_lovasz_arithmetic_triangle_removal (p := p) hη₁
  let β : ℝ := 1 - 1 / (1 + C)
  have hβ_pos : 0 < β := by dsimp [β]; rw [sub_pos, div_lt_one h1C_pos]; linarith
  have htend_exp : Filter.Tendsto (fun n : ℕ ↦ Real.exp ((Real.log (p : ℝ) * β) * (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop
      (mul_pos (Real.log_pos hp_gt1) hβ_pos) tendsto_natCast_atTop_atTop)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (htend_exp.eventually (Filter.eventually_gt_atTop (1 / δ₀)))
  refine ⟨max N₁ (⌈2 / η⌉₊ + 1), fun {n} hn S T ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, Finset.Subset.rfl, ∅, Finset.empty_subset T, by simp,
      by simp only [Finset.card_empty, Nat.cast_zero, add_zero]; positivity⟩
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨∅, Finset.empty_subset S, ∅, Finset.Subset.rfl, by simp,
      by simp only [Finset.card_empty, Nat.cast_zero, add_zero]; positivity⟩
  let τ : ℝ := (p : ℝ) ^ ((1 / (1 + C)) * (n : ℝ))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hp_pos _
  let δ : ℝ := τ / (p : ℝ) ^ n
  have hδ_pos : 0 < δ := div_pos hτ_pos (pow_pos hp_pos n)
  have hδ_rpow : δ = (p : ℝ) ^ (-β * (n : ℝ)) := by
    dsimp [δ, τ, β]; rw [← Real.rpow_natCast (p : ℝ) n, ← Real.rpow_sub hp_pos]; congr 1; ring
  have hδ_lt : δ < δ₀ := by
    have hgt : 1 / δ₀ < (p : ℝ) ^ (β * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hp_pos, ← mul_assoc]; exact hN₁ n ((le_max_left _ _).trans hn)
    rw [hδ_rpow, neg_mul, Real.rpow_neg hp_pos.le]; rw [one_div] at hgt
    exact (inv_lt_comm₀ (Real.rpow_pos_of_pos hp_pos _) hδ₀).mpr hgt
  let score : Finset (Fin n → ZMod p) → ℝ := fun S₀ ↦ (#(S₀ + T) : ℝ) - τ * (#S₀ : ℝ)
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_max_image S.powerset score
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset S)⟩
  have hS₀_sub : S₀ ⊆ S := Finset.mem_powerset.mp hS₀_mem
  have hS₀_card : (#S₀ : ℝ) ≤ (p : ℝ) ^ n / τ := by
    have h0 := hS₀_max ∅ (Finset.mem_powerset.mpr (Finset.empty_subset S))
    simp only [score, Finset.empty_add, Finset.card_empty, Nat.cast_zero, mul_zero,
      sub_self] at h0
    have hS₀_add : (#(S₀ + T) : ℝ) ≤ (p : ℝ) ^ n := by
      exact_mod_cast (by simpa [ZMod.card, Fintype.card_fin] using Finset.card_le_univ (S₀ + T) :
        #(S₀ + T) ≤ p ^ n)
    rw [le_div_iff₀ hτ_pos]; linarith
  have h_diff_le : ∀ s ∈ S \ S₀, (#(({s} + T) \ (S₀ + T)) : ℝ) ≤ τ := by
    intro s hs; rw [Finset.mem_sdiff] at hs
    have hle := hS₀_max (insert s S₀)
      (Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hs.1, hS₀_sub⟩))
    have hcard_ins : #(insert s S₀) = #S₀ + 1 := Finset.card_insert_of_notMem hs.2
    have hcard_union : #((insert s S₀) + T) = #(S₀ + T) + #(({s} + T) \ (S₀ + T)) := by
      rw [Finset.insert_eq, Finset.union_add, ← Finset.sdiff_union_self_eq_union,
        Finset.card_union_of_disjoint Finset.sdiff_disjoint, add_comm]
    dsimp [score] at hle; rw [hcard_ins, hcard_union] at hle; push_cast at hle; linarith
  let X : Finset (Fin n → ZMod p) := S \ S₀
  let Z : Finset (Fin n → ZMod p) := (S + T) \ (S₀ + T)
  have htri : (#((X ×ˢ T ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) : ℝ) ≤
      δ * (p : ℝ) ^ (2 * n) := by
    have hsub_tri : (X ×ˢ T ×ˢ Z).filter (fun t ↦ t.1 + t.2.1 = t.2.2) ⊆
        X.biUnion fun s ↦ ({t ∈ T | s + t ∈ Z}).image (fun t ↦ (s, t, s + t)) := by
      intro q hq; rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at hq
      refine Finset.mem_biUnion.mpr ⟨q.1, hq.1.1, Finset.mem_image.mpr
        ⟨q.2.1, Finset.mem_filter.mpr ⟨hq.1.2.1, hq.2 ▸ hq.1.2.2⟩,
          Prod.ext rfl (Prod.ext rfl hq.2)⟩⟩
    have hcard_fiber : ∀ s ∈ X, #{t ∈ T | s + t ∈ Z} ≤ #(({s} + T) \ (S₀ + T)) := by
      intro s _
      refine Finset.card_le_card_of_injOn (fun t ↦ s + t) (fun t ht ↦ ?_)
        (fun _ _ _ _ heq ↦ add_right_injective s heq)
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      exact Finset.mem_sdiff.mpr ⟨Finset.add_mem_add (Finset.mem_singleton_self s) ht.1,
        (Finset.mem_sdiff.mp ht.2).2⟩
    have hX_le_pn : (#X : ℝ) ≤ (p : ℝ) ^ n := by
      exact_mod_cast (by simpa [ZMod.card, Fintype.card_fin] using Finset.card_le_univ X :
        #X ≤ p ^ n)
    calc (#((X ×ˢ T ×ˢ Z).filter fun t ↦ t.1 + t.2.1 = t.2.2) : ℝ)
        ≤ (#(X.biUnion fun s ↦ ({t ∈ T | s + t ∈ Z}).image (fun t ↦ (s, t, s + t))) : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_tri
      _ ≤ ∑ s ∈ X, (#(({t ∈ T | s + t ∈ Z}).image (fun t ↦ (s, t, s + t))) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ s ∈ X, (#{t ∈ T | s + t ∈ Z} : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ by exact_mod_cast Finset.card_image_le
      _ ≤ ∑ s ∈ X, (#(({s} + T) \ (S₀ + T)) : ℝ) :=
            Finset.sum_le_sum fun s hs ↦ by exact_mod_cast hcard_fiber s hs
      _ ≤ ∑ _ ∈ X, τ := Finset.sum_le_sum fun s hs ↦ h_diff_le s hs
      _ = τ * (#X : ℝ) := by simp [mul_comm]
      _ ≤ τ * (p : ℝ) ^ n := mul_le_mul_of_nonneg_left hX_le_pn hτ_pos.le
      _ = δ * (p : ℝ) ^ (2 * n) := by dsimp [δ]; rw [two_mul, pow_add]; field_simp
  obtain ⟨X', hX'_sub, Y', hY'_sub, Z', hZ'_sub, hfree, hrem⟩ :=
    hFL_spec n hδ_pos hδ_lt X T Z htri
  let witnessS : (Fin n → ZMod p) → (Fin n → ZMod p) :=
    fun u ↦ if h : u ∈ S + T then (Finset.mem_add.mp h).choose else 0
  have hwitnessS_spec : ∀ u ∈ Z \ Z', witnessS u ∈ S ∧ ∃ t ∈ T, witnessS u + t = u := by
    intro u hu; have huST : u ∈ S + T := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).1
    dsimp [witnessS]; simp only [huST, ↓reduceDIte]
    have hsp := (Finset.mem_add.mp huST).choose_spec
    exact ⟨hsp.1, hsp.2.choose, hsp.2.choose_spec.1, hsp.2.choose_spec.2⟩
  let S' : Finset (Fin n → ZMod p) := S₀ ∪ (X \ X') ∪ (Z \ Z').image witnessS
  let T' : Finset (Fin n → ZMod p) := T \ Y'
  have hS'_sub : S' ⊆ S := by
    refine Finset.union_subset (Finset.union_subset hS₀_sub
      (Finset.sdiff_subset.trans Finset.sdiff_subset)) ?_
    intro s hs; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs; exact (hwitnessS_spec u hu).1
  refine ⟨S', hS'_sub, T', Finset.sdiff_subset, ?_, ?_⟩
  · refine Finset.Subset.antisymm (fun w hw ↦ ?_)
      (Finset.union_subset (Finset.add_subset_add_right hS'_sub)
        (Finset.add_subset_add_left Finset.sdiff_subset))
    by_cases hw₀ : w ∈ S₀ + T
    · exact Finset.mem_union_left _
        (Finset.add_subset_add_right (Finset.subset_union_left.trans Finset.subset_union_left) hw₀)
    obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.mp hw
    have hsX : s ∈ X := Finset.mem_sdiff.mpr ⟨hs, fun hs₀ ↦ hw₀ (Finset.add_mem_add hs₀ ht)⟩
    have hstZ : s + t ∈ Z := Finset.mem_sdiff.mpr ⟨hw, hw₀⟩
    by_cases hsX' : s ∈ X'
    · by_cases htY' : t ∈ Y'
      · by_cases hstZ' : s + t ∈ Z'
        · exact absurd rfl (hfree s hsX' t htY' (s + t) hstZ')
        · have hst_diff : s + t ∈ Z \ Z' := Finset.mem_sdiff.mpr ⟨hstZ, hstZ'⟩
          obtain ⟨_, t', ht', hwt'⟩ := hwitnessS_spec (s + t) hst_diff
          refine Finset.mem_union_left _ ?_; rw [← hwt']
          exact Finset.add_mem_add
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hst_diff)) ht'
      · exact Finset.mem_union_right _ (Finset.add_mem_add hs (Finset.mem_sdiff.mpr ⟨ht, htY'⟩))
    · exact Finset.mem_union_left _ (Finset.add_mem_add (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hsX, hsX'⟩))) ht)
  · have hS'_card : (#S' : ℝ) ≤ (#S₀ : ℝ) + (#(X \ X') : ℝ) + (#(Z \ Z') : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
    let e₂ : ℝ := β + η₁
    have hS₀_rpow₂ : (#S₀ : ℝ) ≤ (p : ℝ) ^ (e₂ * (n : ℝ)) := by
      have hS₀_rpow : (#S₀ : ℝ) ≤ (p : ℝ) ^ (β * (n : ℝ)) := by
        calc (#S₀ : ℝ) ≤ (p : ℝ) ^ n / τ := hS₀_card
          _ = (p : ℝ) ^ (β * (n : ℝ)) := by
              dsimp [β, τ]; rw [← Real.rpow_natCast (p : ℝ) n, ← Real.rpow_sub hp_pos]
              congr 1; ring
      exact hS₀_rpow.trans (Real.rpow_le_rpow_of_exponent_le hp_gt1.le
        (mul_le_mul_of_nonneg_right (by dsimp [e₂]; linarith) (Nat.cast_nonneg n)))
    have hrem_exp : -β * (1 / C - η₁) + 1 ≤ e₂ := by
      have hβC : β * (1 / C) = 1 / (1 + C) := by
        dsimp [β]; have hC_ne : C ≠ 0 := hC_pos.ne'; have h1C_ne : 1 + C ≠ 0 := h1C_pos.ne'
        field_simp; ring
      have hcoeff_le : β * η₁ ≤ η₁ := mul_le_of_le_one_left hη₁.le
        (by dsimp [β]; linarith [div_pos zero_lt_one h1C_pos])
      calc -β * (1 / C - η₁) + 1 = 1 - β * (1 / C) + β * η₁ := by ring
        _ = β + β * η₁ := by rw [hβC]
        _ ≤ e₂ := by dsimp [e₂]; linarith
    have hrem_rpow : (#(X \ X') : ℝ) + (#(T \ Y') : ℝ) + (#(Z \ Z') : ℝ) ≤
        (p : ℝ) ^ (e₂ * (n : ℝ)) := by
      calc (#(X \ X') : ℝ) + (#(T \ Y') : ℝ) + (#(Z \ Z') : ℝ)
          ≤ δ ^ (1 / C - η₁) * (p : ℝ) ^ n := hrem
        _ = (p : ℝ) ^ ((-β * (1 / C - η₁) + 1) * (n : ℝ)) := by
            rw [hδ_rpow, ← Real.rpow_mul hp_pos.le, ← Real.rpow_natCast (p : ℝ) n,
              ← Real.rpow_add hp_pos]
            congr 1; ring
        _ ≤ (p : ℝ) ^ (e₂ * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp_gt1.le
            (mul_le_mul_of_nonneg_right hrem_exp (Nat.cast_nonneg n))
    have htwo_le : (2 : ℝ) ≤ (p : ℝ) ^ (η₁ * (n : ℝ)) := by
      have hn_ceil : ⌈2 / η⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
      have hn_gt : (2 / η : ℝ) < (n : ℝ) :=
        (Nat.le_ceil (2 / η)).trans_lt (by exact_mod_cast (show ⌈2 / η⌉₊ < n by omega))
      have h_one_le : 1 ≤ η₁ * (n : ℝ) := by dsimp [η₁]; rw [div_lt_iff₀ hη] at hn_gt; linarith
      calc (2 : ℝ) ≤ (p : ℝ) := hp_ge2
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ (η₁ * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp_gt1.le h_one_le
    calc (#S' : ℝ) + (#T' : ℝ)
        ≤ (#S₀ : ℝ) + ((#(X \ X') : ℝ) + (#(T \ Y') : ℝ) + (#(Z \ Z') : ℝ)) := by
          dsimp [T']; linarith
      _ ≤ 2 * (p : ℝ) ^ (e₂ * (n : ℝ)) := by linarith
      _ ≤ (p : ℝ) ^ (η₁ * (n : ℝ)) * (p : ℝ) ^ (e₂ * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right htwo_le (Real.rpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ ((1 - 1 / (1 + C) + η) * (n : ℝ)) := by
          rw [← Real.rpow_add hp_pos]; congr 1; dsimp [e₂, β, η₁]; ring

/-- **Corollary 5.7** (Ellenberg's bounded-doubling saturation bound in `𝔽_p^n`): for every prime
`p` and every `lam > 0`, there exists `K > 0` such that for every `n : ℕ` and all nonempty subsets
`S, T ⊆ Fin n → ZMod p` with `#S = #T` and `#(S + T) ≤ lam * #S`, there exist `S' ⊆ S` and
`T' ⊆ T` satisfying `S + T = (S' + T) ∪ (S + T')` and
`#S' + #T' ≤ K * #S ^ (1 - ZMod.capSetExponent p)`. -/
theorem exists_subsets_add_eq_union_ellenberg {p : ℕ} [Fact p.Prime] {lam : ℝ} (hlam : 0 < lam) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n : ℕ} {S T : Finset (Fin n → ZMod p)},
        S.Nonempty → #S = #T → (#(S + T) : ℝ) ≤ lam * (#S : ℝ) →
        ∃ S' ⊆ S, ∃ T' ⊆ T,
          S + T = (S' + T) ∪ (S + T') ∧
            (#S' + #T' : ℝ) ≤ K * (#S : ℝ) ^ (1 - ZMod.capSetExponent p) :=
  Finset.exists_subset_add_eq_union_card_le_rpow ‹Fact p.Prime›.out hlam

/-! ### Section 5.2: Behrend's Sphere and Lower-Bound Constructions -/

private lemma eq_of_mod_eq_of_le {a b m : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ m)
    (hb1 : 1 ≤ b) (hbm : b ≤ m) (hmod : a % m = b % m) : a = b := by
  rcases lt_or_eq_of_le ham with ha_lt | rfl <;> rcases lt_or_eq_of_le hbm with hb_lt | rfl
  · rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
  · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_self] at hmod; omega
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hb_lt] at hmod; omega
  · rfl

/-- **Proposition 5.8**: when `m ≥ 2 * r` and `r ≥ 1`, Behrend's
constant-radius sphere `behrendSphere m r n t ⊆ (Fin n → ZMod m)` contains no nontrivial 3-term
arithmetic progression: if `x, y, z ∈ behrendSphere m r n t` satisfy `x + z = 2 • y`, then
`x = y` and `y = z`. -/
theorem behrendSphere_no_three_ap {m r n t : ℕ} [NeZero m] (hm : 2 * r ≤ m) (hr : 1 ≤ r)
    {x y z : Fin n → ZMod m}
    (hx : x ∈ behrendSphere m r n t) (hy : y ∈ behrendSphere m r n t)
    (hz : z ∈ behrendSphere m r n t) (hap : x + z = 2 • y) :
    x = y ∧ y = z := by
  rw [mem_behrendSphere_iff] at hx hy hz
  have hm_pos : 0 < m := by omega
  have hcoord_nat : ∀ i : Fin n, (x i).val + (z i).val = 2 * (y i).val := by
    intro i; have hi : (x + z) i = (2 • y) i := congrFun hap i
    simp only [Pi.add_apply, Pi.smul_apply, two_smul] at hi
    have hval := congrArg ZMod.val hi
    rw [ZMod.val_add, ZMod.val_add, ← two_mul] at hval
    have hx_i := hx.1 i; have hy_i := hy.1 i; have hz_i := hz.1 i
    exact eq_of_mod_eq_of_le (by omega) (by omega) (by omega) (by omega) hval
  have hsq_zero : ∑ i : Fin n, (((x i).val : ℤ) - ((z i).val : ℤ)) ^ 2 = 0 := by
    have hterm : ∀ i : Fin n,
        (((x i).val : ℤ) - ((z i).val : ℤ)) ^ 2 =
          2 * ((x i).val : ℤ) ^ 2 + 2 * ((z i).val : ℤ) ^ 2 - 4 * ((y i).val : ℤ) ^ 2 := by
      intro i
      have hc : ((x i).val : ℤ) + ((z i).val : ℤ) = 2 * ((y i).val : ℤ) := by
        exact_mod_cast hcoord_nat i
      linarith [sq (((x i).val : ℤ) - ((z i).val : ℤ)),
        sq (((x i).val : ℤ) + ((z i).val : ℤ)), sq (2 * ((y i).val : ℤ)), congrArg (· ^ 2) hc]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hx_t : (∑ i : Fin n, ((x i).val : ℤ) ^ 2) = (t : ℤ) := by exact_mod_cast hx.2
    have hy_t : (∑ i : Fin n, ((y i).val : ℤ) ^ 2) = (t : ℤ) := by exact_mod_cast hy.2
    have hz_t : (∑ i : Fin n, ((z i).val : ℤ) ^ 2) = (t : ℤ) := by exact_mod_cast hz.2
    rw [hx_t, hy_t, hz_t]; ring
  have hterm_eq : ∀ i : Fin n, (x i).val = (z i).val := by
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsq_zero i
      (Finset.mem_univ i)
    exact Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))
  refine ⟨?_, ?_⟩ <;> ext i <;> apply ZMod.val_injective m <;>
    have hc := hcoord_nat i <;> have hxz := hterm_eq i <;> omega

private lemma base_repr_eq_of_lt {b : ℤ} (hb : 2 ≤ b) :
    ∀ {n : ℕ} {u v : Fin n → ℤ},
      (∀ i : Fin n, 0 ≤ u i ∧ u i < b) → (∀ i : Fin n, 0 ≤ v i ∧ v i < b) →
      (∑ i : Fin n, u i * b ^ (i : ℕ)) = (∑ i : Fin n, v i * b ^ (i : ℕ)) → u = v
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | n + 1, u, v, hu, hv, hsum => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hstep : ∀ w : Fin (n + 1) → ℤ,
        ∑ i : Fin n, w i.succ * b ^ (i.succ : ℕ) = (∑ i : Fin n, w i.succ * b ^ (i : ℕ)) * b := by
      intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ]; ring
    simp only [Fin.val_zero, pow_zero, mul_one, hstep] at hsum
    have hmod := congrArg (· % b) hsum
    rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (hu 0).1 (hu 0).2, Int.emod_eq_of_lt (hv 0).1 (hv 0).2] at hmod
    rw [hmod] at hsum
    have htail := base_repr_eq_of_lt hb (fun i ↦ hu i.succ) (fun i ↦ hv i.succ)
      (mul_right_cancel₀ (by omega) (add_left_cancel hsum))
    ext i; exact Fin.cases hmod (fun j ↦ congrFun htail j) i

private def baseEmbed (m n : ℕ) (x : Fin n → ZMod m) : ℤ :=
  ∑ i : Fin n, ((x i).val : ℤ) * ((m : ℤ) ^ (i : ℕ))

private lemma baseEmbed_bounds {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {x : Fin n → ZMod (2 * r)} (hx : ∀ i : Fin n, 1 ≤ (x i).val ∧ (x i).val ≤ r) :
    1 ≤ baseEmbed (2 * r) n x ∧ baseEmbed (2 * r) n x ≤ ((2 * r : ℤ) ^ n) - 1 := by
  have hb : (0 : ℤ) ≤ (2 * r : ℤ) := by omega
  refine ⟨?_, ?_⟩
  · dsimp [baseEmbed]
    have hle := Finset.single_le_sum
      (f := fun i : Fin n ↦ ((x i).val : ℤ) * ((2 * r : ℤ) ^ (i : ℕ)))
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb _))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    simp only [pow_zero, mul_one] at hle
    exact (by exact_mod_cast (hx ⟨0, hn⟩).1 : (1 : ℤ) ≤ ((x ⟨0, hn⟩).val : ℤ)).trans hle
  · dsimp [baseEmbed]
    have hgeom : ∀ k : ℕ,
        ∑ i : Fin k, ((2 * r : ℤ) - 1) * ((2 * r : ℤ) ^ (i : ℕ)) = ((2 * r : ℤ) ^ k) - 1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_succ]
        have htail : ∑ i : Fin k, ((2 * r : ℤ) - 1) * ((2 * r : ℤ) ^ (i.succ : ℕ)) =
            (∑ i : Fin k, ((2 * r : ℤ) - 1) * ((2 * r : ℤ) ^ (i : ℕ))) * (2 * r : ℤ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.val_succ, pow_succ]; ring
        simp only [Fin.val_zero, pow_zero, mul_one, htail, ih]; ring
    calc ∑ i : Fin n, ((x i).val : ℤ) * ((2 * r : ℤ) ^ (i : ℕ))
        ≤ ∑ i : Fin n, ((2 * r : ℤ) - 1) * ((2 * r : ℤ) ^ (i : ℕ)) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (by have := (hx i).2; omega) (pow_nonneg hb _)
      _ = ((2 * r : ℤ) ^ n) - 1 := hgeom n

private lemma baseEmbed_injOn {r n : ℕ} [NeZero (2 * r)] (hr : 1 ≤ r) :
    Set.InjOn (baseEmbed (2 * r) n)
      {x : Fin n → ZMod (2 * r) | ∀ i : Fin n, 1 ≤ (x i).val ∧ (x i).val ≤ r} := by
  intro x hx y hy hxy
  have hval := base_repr_eq_of_lt (by omega : (2 : ℤ) ≤ 2 * r)
    (fun i ↦ by have := hx i; omega) (fun i ↦ by have := hy i; omega) hxy
  ext i; exact ZMod.val_injective (2 * r) (Int.ofNat.inj (congrFun hval i))

private lemma baseEmbed_three_ap {r n : ℕ} [NeZero (2 * r)] (hr : 1 ≤ r)
    {x y z : Fin n → ZMod (2 * r)}
    (hx : ∀ i : Fin n, 1 ≤ (x i).val ∧ (x i).val ≤ r)
    (hy : ∀ i : Fin n, 1 ≤ (y i).val ∧ (y i).val ≤ r)
    (hz : ∀ i : Fin n, 1 ≤ (z i).val ∧ (z i).val ≤ r)
    (hap : baseEmbed (2 * r) n x + baseEmbed (2 * r) n z = 2 * baseEmbed (2 * r) n y) :
    x + z = 2 • y := by
  let u : Fin n → ℤ := fun i ↦ ((x i).val : ℤ) + ((z i).val : ℤ) - 1
  let v : Fin n → ℤ := fun i ↦ 2 * ((y i).val : ℤ) - 1
  have hsum : (∑ i : Fin n, u i * ((2 * r : ℤ) ^ (i : ℕ))) =
      (∑ i : Fin n, v i * ((2 * r : ℤ) ^ (i : ℕ))) := by
    have hu_eq : (∑ i : Fin n, u i * ((2 * r : ℤ) ^ (i : ℕ))) =
        baseEmbed (2 * r) n x + baseEmbed (2 * r) n z - ∑ i : Fin n, ((2 * r : ℤ) ^ (i : ℕ)) := by
      dsimp [u, baseEmbed]; simp_rw [sub_mul, add_mul, one_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hv_eq : (∑ i : Fin n, v i * ((2 * r : ℤ) ^ (i : ℕ))) =
        2 * baseEmbed (2 * r) n y - ∑ i : Fin n, ((2 * r : ℤ) ^ (i : ℕ)) := by
      dsimp [v, baseEmbed]; simp_rw [sub_mul, one_mul, mul_assoc]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hu_eq, hv_eq, hap]
  have huv := base_repr_eq_of_lt (by omega : (2 : ℤ) ≤ 2 * r)
    (fun i ↦ by have := hx i; have := hz i; dsimp [u]; omega)
    (fun i ↦ by have := hy i; dsimp [v]; omega) hsum
  ext i
  have hi_nat : (x i).val + (z i).val = 2 * (y i).val := by
    have := congrFun huv i; dsimp [u, v] at this; omega
  simp only [Pi.add_apply, Pi.smul_apply, two_smul]
  apply ZMod.val_injective (2 * r)
  rw [ZMod.val_add, ZMod.val_add, ← two_mul, hi_nat]

private lemma exists_behrendSphere_card_ge (r n : ℕ) [NeZero (2 * r)] (hr : 1 ≤ r) (hn : 1 ≤ n) :
    ∃ t ∈ Finset.Icc n (n * r ^ 2),
      r ^ n ≤ #(behrendSphere (2 * r) r n t) * (n * r ^ 2) := by
  let B : Finset (Fin n → ZMod (2 * r)) :=
    Finset.univ.filter fun x ↦ ∀ i : Fin n, 1 ≤ (x i).val ∧ (x i).val ≤ r
  have hB_card : #B = r ^ n := by
    let emb : (Fin n → Fin r) → (Fin n → ZMod (2 * r)) :=
      fun f i ↦ (((f i).1 + 1 : ℕ) : ZMod (2 * r))
    have himg : (Finset.univ : Finset (Fin n → Fin r)).image emb = B := by
      ext x; simp only [B, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨?_, fun hx ↦ ⟨fun i ↦ ⟨(x i).val - 1,
        by have := (hx i).1; have := (hx i).2; omega⟩, ?_⟩⟩
      · rintro ⟨f, rfl⟩ i
        have hlt : (f i).1 + 1 < 2 * r := by omega
        dsimp [emb]; rw [ZMod.val_natCast_of_lt hlt]; omega
      · ext i; have h1 : (x i).val - 1 + 1 = (x i).val := by have := (hx i).1; omega
        dsimp [emb]; rw [h1, ZMod.natCast_zmod_val]
    rw [← himg, Finset.card_image_of_injective]
    · simp [Fintype.card_fin]
    · intro f g hfg; ext i
      have hi := congrArg ZMod.val (congrFun hfg i); dsimp [emb] at hi
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hi; omega
  let f : (Fin n → ZMod (2 * r)) → ℕ := fun x ↦ ∑ i : Fin n, ((x i).val) ^ 2
  have hf_maps : ∀ x ∈ B, f x ∈ Finset.Icc n (n * r ^ 2) := by
    intro x hx; rw [Finset.mem_filter] at hx; rw [Finset.mem_Icc]
    have hlow : n ≤ ∑ i : Fin n, ((x i).val) ^ 2 := by
      calc n = ∑ _ : Fin n, 1 := by simp
        _ ≤ ∑ i : Fin n, ((x i).val) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by have := (hx.2 i).1; nlinarith
    have hhigh : ∑ i : Fin n, ((x i).val) ^ 2 ≤ n * r ^ 2 := by
      calc ∑ i : Fin n, ((x i).val) ^ 2 ≤ ∑ _ : Fin n, r ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by have := (hx.2 i).2; nlinarith
        _ = n * r ^ 2 := by simp
    exact ⟨hlow, hhigh⟩
  have hpart : B = (Finset.Icc n (n * r ^ 2)).biUnion fun t ↦ behrendSphere (2 * r) r n t := by
    ext x; simp only [B, behrendSphere_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun hx ↦ ⟨f x, ?_, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    simpa [B] using hf_maps x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hsum_card : r ^ n = ∑ t ∈ Finset.Icc n (n * r ^ 2), #(behrendSphere (2 * r) r n t) := by
    rw [← hB_card, hpart, Finset.card_biUnion]
    intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rw [mem_behrendSphere_iff] at hx₁ hx₂; exact hne (hx₁.2.symm.trans hx₂.2)
  by_contra! hall
  have hlt_sum : ∑ t ∈ Finset.Icc n (n * r ^ 2), #(behrendSphere (2 * r) r n t) * (n * r ^ 2) <
      ∑ _ ∈ Finset.Icc n (n * r ^ 2), r ^ n :=
    Finset.sum_lt_sum_of_nonempty
      ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_mul_of_pos_right n (sq_pos_of_pos hr)⟩⟩ hall
  rw [← Finset.sum_mul, ← hsum_card, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at hlt_sum
  have hle_rhs : (n * r ^ 2 + 1 - n) * r ^ n ≤ r ^ n * (n * r ^ 2) := by
    rw [mul_comm (r ^ n)]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Proposition 5.9** (lower-bound construction in `ℤ`): there exist an absolute constant
`c > 0` and `N₀ : ℕ` such that for every `N ≥ N₀`, there exists a nonempty finite set `A ⊆ ℤ`
satisfying `#A ≤ N`, `#(A + A) ≤ 6 * #A`, and `#A' ≥ N * exp(-c * sqrt(log N))` for every subset
`A' ⊆ A` with `A' + A = A + A`. -/
theorem exists_finset_int_saturation_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℤ, A.Nonempty ∧ #A ≤ N ∧ (#(A + A) : ℝ) ≤ 6 * (#A : ℝ) ∧
        ∀ A' ⊆ A, A' + A = A + A →
          (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) ≤ (#A' : ℝ) := by
  let c : ℝ := 4 + Real.log 8
  have hc_pos : 0 < c := by dsimp [c]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 8)]
  refine ⟨c, hc_pos, ⌈Real.exp 100⌉₊ + 1, fun N hN ↦ ?_⟩
  have hN_gt : Real.exp 100 < (N : ℝ) :=
    (Nat.le_ceil (Real.exp 100)).trans_lt (by exact_mod_cast (show ⌈Real.exp 100⌉₊ < N by omega))
  have hN_pos : (0 : ℝ) < (N : ℝ) := (Real.exp_pos 100).trans hN_gt
  have hlogN_gt : 100 < Real.log (N : ℝ) := by
    rw [← Real.log_exp 100]; exact Real.log_lt_log (Real.exp_pos 100) hN_gt
  let s : ℝ := Real.sqrt (Real.log (N : ℝ))
  have hs_pos : 0 ≤ s := Real.sqrt_nonneg _
  have hs_gt10 : 10 < s := by
    have h10 : (10 : ℝ) = Real.sqrt 100 := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h10]; exact Real.sqrt_lt_sqrt (by norm_num) hlogN_gt
  have hexp_s_gt : 200 < Real.exp s := by
    have hsum := Real.sum_le_exp_of_nonneg hs_pos 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum; nlinarith
  let n : ℕ := max 1 ⌊s⌋₊
  let r : ℕ := max 1 ⌊Real.exp s / 4⌋₊
  have hn_ge10 : 10 ≤ n := (Nat.le_floor hs_gt10.le).trans (le_max_right 1 ⌊s⌋₊)
  have hn_ge1 : 1 ≤ n := by omega
  have hn_eq : n = ⌊s⌋₊ := max_eq_right (by omega)
  have hn_le_s : (n : ℝ) ≤ s := hn_eq ▸ Nat.floor_le hs_pos
  have hs_lt_n1 : s < (n : ℝ) + 1 := hn_eq ▸ Nat.lt_floor_add_one s
  have hr_ge50 : 50 ≤ r := (Nat.le_floor (by linarith)).trans (le_max_right 1 _)
  have hr_ge1 : 1 ≤ r := by omega
  have hr_eq : r = ⌊Real.exp s / 4⌋₊ := max_eq_right (by omega)
  have hr_le : (r : ℝ) ≤ Real.exp s / 4 := hr_eq ▸ Nat.floor_le (by positivity)
  have hr_ge : Real.exp s / 8 ≤ (r : ℝ) := by
    have h1 : Real.exp s / 4 < (⌊Real.exp s / 4⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hr_eq]; linarith
  let T : ℕ := (2 * r) ^ n
  have h2T_le_N : 2 * T ≤ N := by
    suffices hreal : (2 * T : ℝ) ≤ (N : ℝ) by exact_mod_cast hreal
    have h2r_le : (2 * (r : ℝ)) ^ n ≤ (Real.exp s / 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have hexp_ns : (Real.exp s) ^ n ≤ (N : ℝ) := by
      rw [← Real.exp_nat_mul]
      calc Real.exp ((n : ℝ) * s) ≤ Real.exp (s ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (Real.log (N : ℝ)) := by rw [Real.sq_sqrt (by linarith)]
        _ = (N : ℝ) := Real.exp_log hN_pos
    have h2n_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn_ge1
    calc (2 * T : ℝ) = 2 * (2 * (r : ℝ)) ^ n := by dsimp [T]; push_cast; ring
      _ ≤ 2 * (Real.exp s / 2) ^ n := by gcongr
      _ = (2 / (2 : ℝ) ^ n) * (Real.exp s) ^ n := by rw [div_pow]; ring
      _ ≤ 1 * (N : ℝ) := mul_le_mul ((div_le_one (by positivity)).mpr h2n_ge2) hexp_ns
          (pow_nonneg (Real.exp_nonneg _) _) zero_le_one
      _ = (N : ℝ) := one_mul _
  have : NeZero (2 * r) := ⟨by omega⟩
  obtain ⟨t, _, ht_card⟩ := exists_behrendSphere_card_ge r n hr_ge1 hn_ge1
  let X₀ := behrendSphere (2 * r) r n t
  let A₀ : Finset ℤ := X₀.image (baseEmbed (2 * r) n)
  let A₁ : Finset ℤ := Finset.Icc (-(2 * (T : ℤ))) (-(T : ℤ) - 1)
  let A : Finset ℤ := A₀ ∪ A₁
  have hA₀_card : #A₀ = #X₀ := Finset.card_image_of_injOn fun x hx y hy hxy ↦
    baseEmbed_injOn hr_ge1 (mem_behrendSphere_iff.mp hx).1 (mem_behrendSphere_iff.mp hy).1 hxy
  have hA₀_bounds : ∀ a ∈ A₀, 1 ≤ a ∧ a ≤ (T : ℤ) - 1 := by
    intro a ha; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    simpa [T] using baseEmbed_bounds hr_ge1 hn_ge1 (mem_behrendSphere_iff.mp hx).1
  have hA₁_card : #A₁ = T := by dsimp [A₁]; rw [Int.card_Icc]; omega
  have hA₀_le_T : #A₀ ≤ T :=
    (Finset.card_le_card fun a ha ↦ Finset.mem_Icc.mpr (hA₀_bounds a ha)).trans
      (by rw [Int.card_Icc]; omega)
  have hA_ge_T : T ≤ #A := hA₁_card ▸ Finset.card_le_card Finset.subset_union_right
  have hA_ne : A.Nonempty := by
    rw [← Finset.card_pos]; have hT_pos : 0 < T := pow_pos (by omega) n; omega
  have hA_le_N : #A ≤ N := by
    have hle : #A ≤ #A₀ + #A₁ := Finset.card_union_le A₀ A₁
    omega
  have hAA_le : (#(A + A) : ℝ) ≤ 6 * (#A : ℝ) := by
    have hA_sub : A ⊆ Finset.Icc (-(2 * (T : ℤ))) ((T : ℤ) - 1) := by
      intro a ha; rw [Finset.mem_Icc]
      rcases Finset.mem_union.mp ha with ha₀ | ha₁
      · have := hA₀_bounds a ha₀; omega
      · rw [Finset.mem_Icc] at ha₁; omega
    have hAA_sub : A + A ⊆ Finset.Icc (-(4 * (T : ℤ))) (2 * (T : ℤ) - 2) := by
      intro w hw; obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Finset.mem_add.mp hw
      have h1 := Finset.mem_Icc.mp (hA_sub ha₁); have h2 := Finset.mem_Icc.mp (hA_sub ha₂)
      rw [Finset.mem_Icc]; omega
    exact_mod_cast (Finset.card_le_card hAA_sub).trans ((by rw [Int.card_Icc]; omega :
      #(Finset.Icc (-(4 * (T : ℤ))) (2 * (T : ℤ) - 2)) ≤ 6 * T).trans
      (Nat.mul_le_mul_left 6 hA_ge_T))
  refine ⟨A, hA_ne, hA_le_N, hAA_le, fun A' hA'_sub hcov ↦ ?_⟩
  have hA₀_sub_A' : A₀ ⊆ A' := by
    intro a ha; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    have h2a_mem : baseEmbed (2 * r) n x + baseEmbed (2 * r) n x ∈ A' + A := by
      rw [hcov]; exact Finset.add_mem_add (Finset.mem_union_left _ ha) (Finset.mem_union_left _ ha)
    obtain ⟨a₁, ha₁', a₂, ha₂, heq⟩ := Finset.mem_add.mp h2a_mem
    have ha_ge1 := (hA₀_bounds _ ha).1
    have hA_le_T : ∀ d ∈ A, d ≤ (T : ℤ) - 1 := by
      intro d hd; rcases Finset.mem_union.mp hd with hd₀ | hd₁
      · exact (hA₀_bounds d hd₀).2
      · have := (Finset.mem_Icc.mp hd₁).2; omega
    have ha₁_A₀ : a₁ ∈ A₀ := (Finset.mem_union.mp (hA'_sub ha₁')).resolve_right fun h1 ↦ by
      have := (Finset.mem_Icc.mp h1).2; have := hA_le_T a₂ ha₂; omega
    have ha₂_A₀ : a₂ ∈ A₀ := (Finset.mem_union.mp ha₂).resolve_right fun h2 ↦ by
      have := (Finset.mem_Icc.mp h2).2; have := hA_le_T a₁ (hA'_sub ha₁'); omega
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha₁_A₀
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha₂_A₀
    obtain ⟨hyx, _⟩ := behrendSphere_no_three_ap le_rfl hr_ge1 hy hx hz
      (baseEmbed_three_ap hr_ge1 (mem_behrendSphere_iff.mp hy).1
        (mem_behrendSphere_iff.mp hx).1 (mem_behrendSphere_iff.mp hz).1 (by linarith))
    rwa [hyx] at ha₁'
  have hX₀_le_A' : (#X₀ : ℝ) ≤ (#A' : ℝ) :=
    hA₀_card ▸ by exact_mod_cast Finset.card_le_card hA₀_sub_A'
  have hX₀_ge : (N : ℝ) * Real.exp (-c * s) ≤ (#X₀ : ℝ) := by
    have hnr2_pos : (0 : ℝ) < (n : ℝ) * (r : ℝ) ^ 2 := by positivity
    have hpig : (r : ℝ) ^ n / ((n : ℝ) * (r : ℝ) ^ 2) ≤ (#X₀ : ℝ) := by
      rw [div_le_iff₀ hnr2_pos]; exact_mod_cast ht_card
    have h8n_le : (8 : ℝ) ^ n ≤ Real.exp (s * Real.log 8) := by
      rw [← Real.rpow_natCast (8 : ℝ) n, Real.rpow_def_of_pos (by norm_num)]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 8)])
    have hexp_ns_ge : (N : ℝ) * Real.exp (-s) ≤ (Real.exp s) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_log hN_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ Real.log (N : ℝ))])
    have hnr2_le : (n : ℝ) * (r : ℝ) ^ 2 ≤ Real.exp (3 * s) := by
      have hs_exp : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
      have hn_exp : (n : ℝ) ≤ Real.exp s := hn_le_s.trans hs_exp
      have hr_exp : (r : ℝ) ≤ Real.exp s := hr_le.trans (by linarith)
      calc (n : ℝ) * (r : ℝ) ^ 2 ≤ Real.exp s * (Real.exp s) ^ 2 := by gcongr
        _ = Real.exp (3 * s) := by
            rw [show 3 * s = s + (s + s) by ring, Real.exp_add, Real.exp_add, sq]
    have hnum_ge : (N : ℝ) * Real.exp (-s) ≤ (r : ℝ) ^ n * Real.exp (s * Real.log 8) := by
      calc (N : ℝ) * Real.exp (-s) ≤ (Real.exp s) ^ n := hexp_ns_ge
        _ = (Real.exp s / 8) ^ n * (8 : ℝ) ^ n := by
            rw [div_pow, div_mul_cancel₀ _ (by positivity)]
        _ ≤ (r : ℝ) ^ n * Real.exp (s * Real.log 8) := mul_le_mul
            (pow_le_pow_left₀ (by positivity) hr_ge n) h8n_le
            (by positivity) (pow_nonneg (by positivity) n)
    have hprod_le : (N : ℝ) * Real.exp (-c * s) * (Real.exp (3 * s) * Real.exp (s * Real.log 8)) =
        (N : ℝ) * Real.exp (-s) := by
      calc (N : ℝ) * Real.exp (-c * s) * (Real.exp (3 * s) * Real.exp (s * Real.log 8))
          = (N : ℝ) * (Real.exp (-c * s) * (Real.exp (3 * s) * Real.exp (s * Real.log 8))) := by
              ring
        _ = (N : ℝ) * Real.exp (-c * s + (3 * s + s * Real.log 8)) := by
              rw [← Real.exp_add, ← Real.exp_add]
        _ = (N : ℝ) * Real.exp (-s) := by congr 2; dsimp [c]; ring
    have hden_pos : 0 < Real.exp (3 * s) * Real.exp (s * Real.log 8) := by positivity
    calc (N : ℝ) * Real.exp (-c * s)
        = ((N : ℝ) * Real.exp (-s)) / (Real.exp (3 * s) * Real.exp (s * Real.log 8)) := by
            rw [← hprod_le, mul_div_cancel_right₀ _ hden_pos.ne']
      _ ≤ ((r : ℝ) ^ n * Real.exp (s * Real.log 8)) /
            (Real.exp (3 * s) * Real.exp (s * Real.log 8)) := by gcongr
      _ = (r : ℝ) ^ n / Real.exp (3 * s) := by rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']
      _ ≤ (r : ℝ) ^ n / ((n : ℝ) * (r : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (pow_nonneg (by positivity) n) hnr2_pos hnr2_le
      _ ≤ (#X₀ : ℝ) := hpig
  exact hX₀_ge.trans hX₀_le_A'

/-! ### Section 5.2: Lower-Bound Construction in `𝔽_p^n` -/

private def head2Cons {p d : ℕ} (a b : ZMod p) (v : Fin d → ZMod p) : Fin (d + 2) → ZMod p :=
  Fin.cons a (Fin.cons b v)

private lemma head2Cons_add {p d : ℕ} (a₁ a₂ b₁ b₂ : ZMod p) (v₁ v₂ : Fin d → ZMod p) :
    head2Cons a₁ b₁ v₁ + head2Cons a₂ b₂ v₂ = head2Cons (a₁ + a₂) (b₁ + b₂) (v₁ + v₂) := by
  ext i; refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i

private lemma head2Cons_inj {p d : ℕ} {a₁ a₂ b₁ b₂ : ZMod p} {v₁ v₂ : Fin d → ZMod p}
    (h : head2Cons a₁ b₁ v₁ = head2Cons a₂ b₂ v₂) : a₁ = a₂ ∧ b₁ = b₂ ∧ v₁ = v₂ :=
  ⟨congrFun h 0, congrFun h 1, funext fun i ↦ congrFun h i.succ.succ⟩

/-- **Proposition 5.11** (lower-bound construction in `𝔽_p^n`): via
`PaperLib.ZMod.exists_tricolored_sumFree_ge_rpow`, for every prime `p` and every `ε > 0`, there
exists `N₀ : ℕ` such that for every `n ≥ N₀`, there exists a nonempty subset
`A ⊆ Fin n → ZMod p` satisfying `#(A + A) ≤ 6 * #A` and
`(p : ℝ) ^ ((1 - ZMod.capSetExponent p - ε) * n) ≤ #A'` for every subset `A' ⊆ A` with
`A' + A = A + A`.
-/
theorem exists_finset_zmod_vec_saturation_lower
    {p : ℕ} [Fact p.Prime] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∃ A : Finset (Fin n → ZMod p), A.Nonempty ∧ #(A + A) ≤ 6 * #A ∧
        ∀ A' ⊆ A, A' + A = A + A →
          (p : ℝ) ^ ((1 - ZMod.capSetExponent p - ε) * (n : ℝ)) ≤ (#A' : ℝ) := by
  have hp : p.Prime := ‹Fact p.Prime›.out
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  let ε₁ : ℝ := ε / 2
  obtain ⟨M₀, hM₀⟩ := PaperLib.ZMod.exists_tricolored_sumFree_ge_rpow (p := p) (half_pos hε)
  refine ⟨max (M₀ + 2) (⌈4 / ε⌉₊ + 3), fun {n} hn ↦ ?_⟩
  let d : ℕ := n - 2
  have hn_ge_M2 : M₀ + 2 ≤ n := (le_max_left _ _).trans hn
  have hd_eq : d + 2 = n := by omega
  obtain ⟨m, x, y, z, htsf, hm_ge⟩ := hM₀ (show M₀ ≤ d by omega)
  let A₀₀ : Finset (Fin (d + 2) → ZMod p) := (Finset.univ.image x).image (head2Cons 0 0)
  let A₀₁ : Finset (Fin (d + 2) → ZMod p) := (Finset.univ.image y).image (head2Cons 0 1)
  let A₁₀ : Finset (Fin (d + 2) → ZMod p) :=
    (Finset.univ : Finset (Fin d → ZMod p)).image (head2Cons 1 0)
  let A_d : Finset (Fin (d + 2) → ZMod p) := A₀₀ ∪ A₀₁ ∪ A₁₀
  have hA_cases : ∀ u ∈ A_d, (∃ j, u = head2Cons 0 0 (x j)) ∨
      (∃ k, u = head2Cons 0 1 (y k)) ∨ (∃ v, u = head2Cons 1 0 v) := by
    intro u hu; rcases Finset.mem_union.mp hu with hu01 | hu10
    · rcases Finset.mem_union.mp hu01 with hu00 | hu01'
      · obtain ⟨_, hj, rfl⟩ := Finset.mem_image.mp hu00
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hj; exact Or.inl ⟨j, rfl⟩
      · obtain ⟨_, hk, rfl⟩ := Finset.mem_image.mp hu01'
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hk; exact Or.inr (Or.inl ⟨k, rfl⟩)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu10; exact Or.inr (Or.inr ⟨v, rfl⟩)
  have hA₁₀_card : #A₁₀ = p ^ d := by
    rw [Finset.card_image_of_injOn (fun _ _ _ _ h ↦ (head2Cons_inj h).2.2)]
    simp [ZMod.card, Fintype.card_fin]
  have hA_ge_pd : p ^ d ≤ #A_d := hA₁₀_card ▸ Finset.card_le_card Finset.subset_union_right
  have hA_d_ne : A_d.Nonempty := by
    rw [← Finset.card_pos]; have hpd_pos : 0 < p ^ d := pow_pos hp.pos d; omega
  have hA_d_sum : #(A_d + A_d) ≤ 6 * #A_d := by
    let tags : Finset (ZMod p × ZMod p) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)}
    have htags_card : #tags ≤ 6 := by
      dsimp [tags]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))))))
    have hA_tag : ∀ u ∈ A_d,
        (u 0, u 1) ∈ (({(0, 0), (0, 1), (1, 0)} : Finset (ZMod p × ZMod p))) := by
      intro u hu; rcases hA_cases u hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [head2Cons]
    have hsub : A_d + A_d ⊆
        (tags ×ˢ (Finset.univ : Finset (Fin d → ZMod p))).image
          fun q ↦ head2Cons q.1.1 q.1.2 q.2 := by
      intro w hw; obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hw
      have htu := hA_tag u hu; have htv := hA_tag v hv
      refine Finset.mem_image.mpr ⟨((u 0 + v 0, u 1 + v 1), fun i ↦ u i.succ.succ + v i.succ.succ),
        Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩,
        funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at htu htv
      rcases htu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases htv with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp [tags, h1, h2, h3, h4, one_add_one_eq_two]
    calc #(A_d + A_d) ≤ #tags * #(Finset.univ : Finset (Fin d → ZMod p)) :=
          (Finset.card_le_card hsub).trans
            (Finset.card_image_le.trans (by rw [Finset.card_product]))
      _ ≤ 6 * p ^ d := by
          have huniv : #(Finset.univ : Finset (Fin d → ZMod p)) = p ^ d := by
            simp [ZMod.card, Fintype.card_fin]
          rw [huniv]; exact Nat.mul_le_mul_right _ htags_card
      _ ≤ 6 * #A_d := Nat.mul_le_mul_left 6 hA_ge_pd
  have hA_d_lower : ∀ B' ⊆ A_d, B' + A_d = A_d + A_d → m ≤ #B' := by
    intro B' hB'_sub hcov
    have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
    have h21 : (2 : ZMod p) ≠ 1 := fun h ↦ h10 (by linear_combination h)
    have hrep : ∀ i : Fin m, ∃ u ∈ B',
        u = head2Cons 0 0 (x i) ∨ u = head2Cons 0 1 (y i) := by
      intro i
      have hw_mem : head2Cons 0 1 (-z i) ∈ B' + A_d := by
        rw [hcov]
        have hsum_eq : head2Cons 0 0 (x i) + head2Cons 0 1 (y i) = head2Cons 0 1 (-z i) := by
          rw [head2Cons_add, zero_add, zero_add]
          exact congrArg (head2Cons 0 1)
            (eq_neg_of_add_eq_zero_left ((htsf i i i).mpr ⟨rfl, rfl⟩))
        rw [← hsum_eq]
        exact Finset.add_mem_add
          (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
      obtain ⟨u, huB', v, hvA, huv⟩ := Finset.mem_add.mp hw_mem
      have hcoord0 : u 0 + v 0 = 0 := congrFun huv 0
      have hcoord1 : u 1 + v 1 = 1 := congrFun huv 1
      have htail : ∀ r : Fin d, u r.succ.succ + v r.succ.succ = -z i r :=
        fun r ↦ congrFun huv r.succ.succ
      rcases hA_cases u (hB'_sub huB') with ⟨j, rfl⟩ | ⟨k, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases hA_cases v hvA with ⟨j', rfl⟩ | ⟨k', rfl⟩ | ⟨_, rfl⟩
      · simp [head2Cons] at hcoord1
      · have hxyz : x j + y k' + z i = 0 := add_eq_zero_iff_eq_neg.mpr
          (funext fun r ↦ by simpa [head2Cons] using htail r)
        obtain ⟨rfl, rfl⟩ := (htsf j k' i).mp hxyz
        exact ⟨head2Cons 0 0 (x j), huB', Or.inl rfl⟩
      · simp [head2Cons] at hcoord0
      · have hxyz : x j' + y k + z i = 0 := add_eq_zero_iff_eq_neg.mpr
          (funext fun r ↦ by rw [add_comm]; simpa [head2Cons] using htail r)
        obtain ⟨hj'k, hki⟩ := (htsf j' k i).mp hxyz
        subst hj'k hki
        exact ⟨head2Cons 0 1 (y _), huB', Or.inr rfl⟩
      · simp only [head2Cons, Fin.cons_one, Fin.cons_zero, one_add_one_eq_two] at hcoord1
        exact absurd hcoord1 h21
      · simp [head2Cons] at hcoord0
      · simp [head2Cons] at hcoord0
      · simp [head2Cons] at hcoord0
      · simp [head2Cons] at hcoord1
    choose u huB' hu_eq using hrep
    have hu_inj : Function.Injective u := by
      intro i₁ i₂ heq
      rcases hu_eq i₁ with h1 | h1 <;> rcases hu_eq i₂ with h2 | h2
      · rw [h1, h2] at heq
        have hxyz : x i₁ + y i₂ + z i₂ = 0 := by
          rw [(head2Cons_inj heq).2.2]; exact (htsf i₂ i₂ i₂).mpr ⟨rfl, rfl⟩
        exact ((htsf i₁ i₂ i₂).mp hxyz).1
      · exact absurd (congrFun (h1.symm.trans (heq.trans h2)) 1).symm h10
      · exact absurd (congrFun (h1.symm.trans (heq.trans h2)) 1) h10
      · rw [h1, h2] at heq
        have hxyz : x i₂ + y i₁ + z i₂ = 0 := by
          rw [(head2Cons_inj heq).2.2]; exact (htsf i₂ i₂ i₂).mpr ⟨rfl, rfl⟩
        exact ((htsf i₂ i₁ i₂).mp hxyz).2
    calc m = #(Finset.univ : Finset (Fin m)) := by simp
      _ = #((Finset.univ : Finset (Fin m)).image u) :=
          (Finset.card_image_of_injective _ hu_inj).symm
      _ ≤ #B' := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ huB' i)
  let e : (Fin (d + 2) → ZMod p) ≃ (Fin n → ZMod p) :=
    Equiv.piCongrLeft (fun _ ↦ ZMod p) (finCongr hd_eq)
  have he_add : ∀ u v : Fin (d + 2) → ZMod p, e (u + v) = e u + e v := fun _ _ ↦ rfl
  let A : Finset (Fin n → ZMod p) := A_d.map e.toEmbedding
  have hA_map_add : A + A = (A_d + A_d).map e.toEmbedding := by
    ext w; simp only [A, Finset.mem_add, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩,
        he_add u v⟩,
      by rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩; exact ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩,
        (he_add u v).symm⟩⟩
  refine ⟨A, Finset.map_nonempty.mpr hA_d_ne, ?_, fun A' hA'_sub hcov ↦ ?_⟩
  · rw [hA_map_add, Finset.card_map, Finset.card_map]; exact hA_d_sum
  · let B' : Finset (Fin (d + 2) → ZMod p) := A_d.filter fun u ↦ e u ∈ A'
    have hB'_map : B'.map e.toEmbedding = A' := by
      ext w; simp only [B', Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, ⟨_, huA'⟩, h_eq⟩ ↦ h_eq ▸ huA', fun hwA' ↦ by
        obtain ⟨u, huA_d, rfl⟩ := Finset.mem_map.mp (hA'_sub hwA'); exact ⟨u, ⟨huA_d, hwA'⟩, rfl⟩⟩
    have hB'_cov : B' + A_d = A_d + A_d := by
      apply Finset.map_injective e.toEmbedding
      have hmap_BA : (B' + A_d).map e.toEmbedding = A' + A := by
        ext w; simp only [A, Finset.mem_add, Finset.mem_map, Function.Embedding.coeFn_mk]
        refine ⟨by rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩; exact ⟨e u, hB'_map ▸
            Finset.mem_map.mpr ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, (he_add u v).symm⟩, ?_⟩
        rintro ⟨a, ha, _, ⟨v, hv, rfl⟩, rfl⟩
        obtain ⟨u', hu', h_eq⟩ := Finset.mem_map.mp (hB'_map ▸ ha)
        dsimp only [Equiv.toEmbedding, Function.Embedding.coeFn_mk] at h_eq
        exact ⟨u' + v, ⟨u', hu', v, hv, rfl⟩, by rw [he_add, h_eq]⟩
      rw [hmap_BA, ← hA_map_add, hcov]
    have hm_le_A' : (m : ℝ) ≤ (#A' : ℝ) := by
      rw [← (by rw [← hB'_map, Finset.card_map] : #B' = #A')]
      exact_mod_cast hA_d_lower B' (Finset.filter_subset _ _) hB'_cov
    have hexp_le : (1 - ZMod.capSetExponent p - ε) * (n : ℝ) ≤
        (1 - ZMod.capSetExponent p - ε₁) * (d : ℝ) := by
      have hn_ceil : ⌈4 / ε⌉₊ + 3 ≤ n := (le_max_right _ _).trans hn
      have hn_gt : (4 / ε : ℝ) < (n : ℝ) :=
        (Nat.le_ceil (4 / ε)).trans_lt (by exact_mod_cast (show ⌈4 / ε⌉₊ < n by omega))
      have hεn : 2 ≤ ε₁ * (n : ℝ) := by dsimp [ε₁]; rw [div_lt_iff₀ hε] at hn_gt; linarith
      have hd_real : (d : ℝ) = (n : ℝ) - 2 := by
        have hcast : ((d + 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hd_eq
        push_cast at hcast; linarith
      have hc_pos : 0 < ZMod.capSetExponent p := ZMod.capSetExponent_pos hp.two_le
      have hε₁_pos : 0 < ε₁ := half_pos hε
      have hexp_eq : (1 - ZMod.capSetExponent p - ε₁) * ((n : ℝ) - 2) =
          (1 - ZMod.capSetExponent p - ε) * (n : ℝ) +
            ((ε₁ * (n : ℝ) - 2) + 2 * ZMod.capSetExponent p + 2 * ε₁) := by
        dsimp [ε₁]; ring
      rw [hd_real, hexp_eq]; linarith
    calc (p : ℝ) ^ ((1 - ZMod.capSetExponent p - ε) * (n : ℝ))
        ≤ (p : ℝ) ^ ((1 - ZMod.capSetExponent p - ε₁) * (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp_gt1.le hexp_le
      _ ≤ (m : ℝ) := hm_ge
      _ ≤ (#A' : ℝ) := hm_le_A'

end Papers.arxiv_2210_07196
