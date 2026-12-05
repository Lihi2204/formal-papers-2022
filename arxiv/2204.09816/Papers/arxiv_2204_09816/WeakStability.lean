module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bollobas, Imre Leader, Marius Tiba, "A
   strengthening of Freiman's 3k-4 theorem", arXiv:2204.09816, https://arxiv.org/abs/2204.09816.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.IntProgression
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2204_09816.Prerequisites

import PaperLib.Combinatorics.Additive.Kneser
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Linear Stability for Four Translates (Theorem 8 of `arXiv:2204.09816v1`)

This module formalizes Theorem 8 and its
three supporting lemmas (Lemmas 10, 11, and 12, together with their internal Claims A and B)
from Bollobás, Leader, and Tiba, *A Strengthening of Freiman's `3k - 4` Theorem*
(`arXiv:2204.09816v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2204_09816.lemma10_claimA`, `Papers.arxiv_2204_09816.lemma10_claimB`,
  `Papers.arxiv_2204_09816.lemma10_proj_lower_tight`,
  `Papers.arxiv_2204_09816.lemma10_proj_lower`: Lemma 10 and its Claims A and B,
  plus the tighter `(1 - 2.5 * ε^(1/4)) * #A` projection lower bound used in Lemma 11.
- `Papers.arxiv_2204_09816.lemma11_claimA`, `Papers.arxiv_2204_09816.lemma11_claimB`,
  `Papers.arxiv_2204_09816.lemma11_Q_approx`: Lemma 11 and its Claims A
  and B, approximating `B` by an arithmetic progression `Q` via additive energy and Kneser's
  addition theorem.
- `Papers.arxiv_2204_09816.lemma12_A_approx`: Lemma 12, approximating `A`
  by a translate `P` of `Q`.
- `Papers.arxiv_2204_09816.weak_linear_stability_four_translates`: Theorem 8.
-/

public section

open scoped Pointwise Finset

namespace Papers.arxiv_2204_09816

/-! ### 1. Fractional-power, set-sumset, and residue-fibre helpers -/

private lemma rpow_eighth_pows {ε : ℝ} (hε : 0 < ε) :
    (ε ^ ((1 : ℝ) / 8)) ^ 2 = ε ^ ((1 : ℝ) / 4) ∧
      (ε ^ ((1 : ℝ) / 8)) ^ 4 = ε ^ ((1 : ℝ) / 2) ∧
      (ε ^ ((1 : ℝ) / 8)) ^ 8 = ε := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num

private lemma eta_pow_bounds {ε : ℝ} (hε_pos : 0 < ε)
    (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ)) :
    let η : ℝ := ε ^ ((1 : ℝ) / 8)
    0 < η ∧ η ≤ 1 ∧ η ^ 2 ≤ (2 : ℝ) ^ (-20 : ℤ) ∧ η ^ 4 ≤ (2 : ℝ) ^ (-40 : ℤ) := by
  intro η
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hε_pos _
  have hη1 : η ≤ 1 := hε_le.trans (by norm_num)
  have h2 : η ^ 2 ≤ (2 : ℝ) ^ (-20 : ℤ) :=
    (pow_le_pow_left₀ hη_pos.le hε_le 2).trans_eq (by norm_num)
  have h4 : η ^ 4 ≤ (2 : ℝ) ^ (-40 : ℤ) :=
    (pow_le_pow_left₀ hη_pos.le hε_le 4).trans_eq (by norm_num)
  exact ⟨hη_pos, hη1, h2, h4⟩

private lemma card_ge_two_pow_sixty {ε : ℝ} {n : ℕ} (hε_pos : 0 < ε)
    (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * (n : ℝ)) :
    (2 : ℝ) ^ 60 ≤ (n : ℝ) := by
  obtain ⟨_, _, _, hη4_le⟩ := eta_pow_bounds hε_pos hε_le
  have hpow4 := (rpow_eighth_pows hε_pos).2.1
  have hmul : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (-40 : ℤ) * (n : ℝ) :=
    hε_n.trans (by rw [← hpow4]; exact mul_le_mul_of_nonneg_right hη4_le (Nat.cast_nonneg n))
  have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 40)
  have hcancel : (2 : ℝ) ^ 40 * ((2 : ℝ) ^ (-40 : ℤ) * (n : ℝ)) = (n : ℝ) := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have hpow60 : (2 : ℝ) ^ 60 = (2 : ℝ) ^ 40 * (2 : ℝ) ^ 20 := by rw [← pow_add]
  linarith [hmul2, hcancel, hpow60]

private lemma card_ge_two_of_rpow {ε : ℝ} {n : ℕ} (hε_pos : 0 < ε)
    (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * (n : ℝ)) :
    2 ≤ n := by
  have h60 := card_ge_two_pow_sixty hε_pos hε_le hε_n
  exact_mod_cast (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 60).trans h60

private lemma pos_of_min'_zero_max' {B : Finset ℤ} {hB : B.Nonempty} (hB2 : 2 ≤ #B)
    {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ)) :
    0 < m := by
  by_contra hm0
  have hm_eq : (m : ℤ) = 0 := by omega
  have hsub : B ⊆ {0} := fun b hb ↦ Finset.mem_singleton.mpr
    (le_antisymm (hm_eq ▸ hmax ▸ Finset.le_max' B b hb) (hmin ▸ Finset.min'_le B b hb))
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hle
  omega

private lemma card_erase_max_eq {B : Finset ℤ} {hB : B.Nonempty} {m : ℕ}
    (hmax : B.max' hB = (m : ℤ)) :
    #(B.erase (m : ℤ)) = #B - 1 :=
  Finset.card_erase_of_mem (hmax ▸ Finset.max'_mem B hB)

private lemma add_pair_eq_union (A : Finset ℤ) (b₁ b₂ : ℤ) :
    A + ({b₁, b₂} : Finset ℤ) = (b₁ +ᵥ A) ∪ (b₂ +ᵥ A) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨a, ha, c, hc | hc, rfl⟩
    · exact Or.inl ⟨a, ha, by rw [hc, add_comm]⟩
    · exact Or.inr ⟨a, ha, by rw [hc, add_comm]⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, ha, b₁, Or.inl rfl, add_comm a b₁⟩
    · exact ⟨a, ha, b₂, Or.inr rfl, add_comm a b₂⟩

private lemma add_triple_eq_union (A : Finset ℤ) (b₁ b₂ b₃ : ℤ) :
    A + ({b₁, b₂, b₃} : Finset ℤ) = (A + ({b₁, b₃} : Finset ℤ)) ∪ (b₂ +ᵥ A) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨a, ha, c, h | h | h, rfl⟩
    · exact Or.inl ⟨a, ha, b₁, Or.inl rfl, by rw [h]⟩
    · exact Or.inr ⟨a, ha, by rw [h, add_comm]⟩
    · exact Or.inl ⟨a, ha, b₃, Or.inr rfl, by rw [h]⟩
  · rintro (⟨a, ha, c, h | h, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, ha, b₁, Or.inl rfl, by rw [h]⟩
    · exact ⟨a, ha, b₃, Or.inr (Or.inr rfl), by rw [h]⟩
    · exact ⟨a, ha, b₂, Or.inr (Or.inl rfl), add_comm a b₂⟩

private lemma add_quad_eq_triple_union (A : Finset ℤ) (b₁ b₂ b₃ b₄ : ℤ) :
    A + ({b₁, b₂, b₃, b₄} : Finset ℤ) = (A + ({b₁, b₂, b₄} : Finset ℤ)) ∪ (b₃ +ᵥ A) := by
  ext x
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
    Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨a, ha, c, h | h | h | h, rfl⟩
    · exact Or.inl ⟨a, ha, b₁, Or.inl rfl, by rw [h]⟩
    · exact Or.inl ⟨a, ha, b₂, Or.inr (Or.inl rfl), by rw [h]⟩
    · exact Or.inr ⟨a, ha, by rw [h, add_comm]⟩
    · exact Or.inl ⟨a, ha, b₄, Or.inr (Or.inr rfl), by rw [h]⟩
  · rintro (⟨a, ha, c, h | h | h, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, ha, b₁, Or.inl rfl, by rw [h]⟩
    · exact ⟨a, ha, b₂, Or.inr (Or.inl rfl), by rw [h]⟩
    · exact ⟨a, ha, b₄, Or.inr (Or.inr (Or.inr rfl)), by rw [h]⟩
    · exact ⟨a, ha, b₃, Or.inr (Or.inr (Or.inl rfl)), add_comm a b₃⟩

private lemma card_add_triple_le_of_h4 {A B : Finset ℤ} (hB : B.Nonempty) {m : ℕ}
    (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ)) {ε : ℝ}
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A)
    {b : ℤ} (hb : b ∈ B) :
    (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A := by
  have h0B : (0 : ℤ) ∈ B := hmin ▸ Finset.min'_mem B hB
  have hmB : (m : ℤ) ∈ B := hmax ▸ Finset.max'_mem B hB
  have heq : ({0, b, (m : ℤ), (m : ℤ)} : Finset ℤ) = {0, b, (m : ℤ)} := by
    ext x; simp [Finset.mem_insert, Finset.mem_singleton]
  simpa only [heq] using h4 0 h0B b hb (m : ℤ) hmB (m : ℤ) hmB

private lemma card_filter_vadd_not_mem_proj_eq_sum {A S : Finset ℤ} (hSA : S ⊆ A)
    {m : ℕ} (b : ℤ) :
    #((b +ᵥ S).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) =
      ∑ u ∈ (((b : ZMod m) +ᵥ projZMod m A) \ projZMod m A),
        #(fibre m S (u - (b : ZMod m))) := by
  set tA : Finset (ZMod m) := projZMod m A
  set U : Finset (ZMod m) := ((b : ZMod m) +ᵥ tA) \ tA
  set F : Finset ℤ := (b +ᵥ S).filter fun x : ℤ ↦ (x : ZMod m) ∉ tA
  have hpart : F = U.biUnion fun u ↦ b +ᵥ fibre m S (u - (b : ZMod m)) := by
    ext z
    simp only [F, U, Finset.mem_filter, Finset.mem_vadd_finset, Finset.mem_biUnion,
      Finset.mem_sdiff, mem_fibre_iff, vadd_eq_add]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hz⟩
      refine ⟨((b + a : ℤ) : ZMod m),
        ⟨⟨(a : ZMod m), mem_projZMod_iff.mpr ⟨a, hSA ha, rfl⟩, by push_cast; rfl⟩, hz⟩,
        a, ⟨ha, by push_cast; ring⟩, rfl⟩
    · rintro ⟨u, ⟨_, hu_not⟩, a, ⟨ha, hau⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      have hzu : ((b + a : ℤ) : ZMod m) = u := by push_cast; rw [hau]; ring
      rwa [hzu]
  have hdisj : Set.PairwiseDisjoint (U : Set (ZMod m))
      fun u ↦ b +ᵥ fibre m S (u - (b : ZMod m)) := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_vadd_finset.mp hz₁
    obtain ⟨a₂, ha₂, h_eq⟩ := Finset.mem_vadd_finset.mp hz₂
    have ha_eq : a₁ = a₂ := by simp only [vadd_eq_add] at h_eq; omega
    apply hne
    have h1 : u₁ = (b : ZMod m) + (a₁ : ZMod m) := by rw [(mem_fibre_iff.mp ha₁).2]; ring
    have h2 : u₂ = (b : ZMod m) + (a₂ : ZMod m) := by rw [(mem_fibre_iff.mp ha₂).2]; ring
    rw [h1, h2, ha_eq]
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.card_vadd_finset _ _

private lemma mem_sdiff_vadd_proj_sub {m : ℕ} {A : Finset ℤ} {b : ℤ} {u : ZMod m}
    (hu : u ∈ ((b : ZMod m) +ᵥ projZMod m A) \ projZMod m A) :
    u - (b : ZMod m) ∈ projZMod m A := by
  obtain ⟨a_mod, ha_mod, h_eq⟩ := Finset.mem_vadd_finset.mp (Finset.sdiff_subset hu)
  simp only [vadd_eq_add] at h_eq
  rw [← h_eq, add_sub_cancel_left]
  exact ha_mod

private lemma card_sdiff_projZMod_le_filter (A : Finset ℤ) {m : ℕ} (b : ℤ) :
    #(((b : ZMod m) +ᵥ projZMod m A) \ projZMod m A) ≤
      #((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) := by
  rw [card_filter_vadd_not_mem_proj_eq_sum Finset.Subset.rfl b]
  have hle : ∑ _u ∈ ((b : ZMod m) +ᵥ projZMod m A) \ projZMod m A, 1 ≤
      ∑ u ∈ ((b : ZMod m) +ᵥ projZMod m A) \ projZMod m A, #(fibre m A (u - (b : ZMod m))) :=
    Finset.sum_le_sum fun u hu ↦ (fibre_nonempty_iff.mpr (mem_sdiff_vadd_proj_sub hu)).card_pos
  simpa [Finset.sum_const] using hle

private lemma two_mul_card_filter_vadd_ge (A : Finset ℤ) (m : ℕ) (b : ℤ) :
    2 * #(((b : ZMod m) +ᵥ projZMod m A) \ projZMod m A) +
        #((b +ᵥ (A.filter fun a : ℤ ↦ 2 ≤ #(fibre m A (a : ZMod m)))).filter
          fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) ≤
      2 * #((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) := by
  set A₁ : Finset ℤ := A.filter fun a : ℤ ↦ 2 ≤ #(fibre m A (a : ZMod m))
  set U : Finset (ZMod m) := ((b : ZMod m) +ᵥ projZMod m A) \ projZMod m A
  rw [card_filter_vadd_not_mem_proj_eq_sum Finset.Subset.rfl b,
    card_filter_vadd_not_mem_proj_eq_sum (Finset.filter_subset _ _) b, Finset.mul_sum]
  have hsum : 2 * #U + ∑ u ∈ U, #(fibre m A₁ (u - (b : ZMod m))) =
      ∑ u ∈ U, (2 + #(fibre m A₁ (u - (b : ZMod m)))) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm (#U) 2]
  rw [hsum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  set x : ZMod m := u - (b : ZMod m)
  have hx_pos : 1 ≤ #(fibre m A x) := (fibre_nonempty_iff.mpr (mem_sdiff_vadd_proj_sub hu)).card_pos
  by_cases hx2 : 2 ≤ #(fibre m A x)
  · have hsub : fibre m A₁ x ⊆ fibre m A x := fun y hy ↦ by
      rw [mem_fibre_iff] at hy ⊢; exact ⟨(Finset.mem_filter.mp hy.1).1, hy.2⟩
    have hle := Finset.card_le_card hsub
    omega
  · have h_empty : fibre m A₁ x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_fibre_iff] at hy
      have hy2 := (Finset.mem_filter.mp hy.1).2
      rw [hy.2] at hy2
      omega
    rw [h_empty, Finset.card_empty]
    omega

private lemma card_add_triple_ge_add_proj_filter (A : Finset ℤ) {m : ℕ} (hm : 0 < m) (b : ℤ) :
    #A + #(projZMod m A) +
        #((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) ≤
      #(A + ({0, b, (m : ℤ)} : Finset ℤ)) := by
  have hpair := card_add_pair_zero_ge A hm
  have hproj := projZMod_add_pair_zero A m
  have hdisj :
      Disjoint (A + ({0, (m : ℤ)} : Finset ℤ))
        ((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) := by
    rw [Finset.disjoint_left]
    intro x hxS hxF
    exact (Finset.mem_filter.mp hxF).2 (hproj ▸ mem_projZMod_iff.mpr ⟨x, hxS, rfl⟩)
  have hsub :
      (A + ({0, (m : ℤ)} : Finset ℤ)) ∪
          ((b +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) ⊆
        A + ({0, b, (m : ℤ)} : Finset ℤ) := by
    rw [add_triple_eq_union]
    exact Finset.union_subset Finset.subset_union_left
      (Finset.filter_subset _ _ |>.trans Finset.subset_union_right)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

private lemma card_filter_two_le_fibre_ge (A : Finset ℤ) (m : ℕ) :
    #A ≤ #(projZMod m A) +
      #(A.filter fun a : ℤ ↦ 2 ≤ #(fibre m A (a : ZMod m))) := by
  set A₁ : Finset ℤ := A.filter fun a : ℤ ↦ 2 ≤ #(fibre m A (a : ZMod m))
  have hpt : ∀ x ∈ projZMod m A, #(fibre m A x) ≤ 1 + #(fibre m A₁ x) := by
    intro x _
    by_cases hx2 : 2 ≤ #(fibre m A x)
    · have hsub : fibre m A x ⊆ fibre m A₁ x := fun y hy ↦ by
        rw [mem_fibre_iff] at hy ⊢
        exact ⟨Finset.mem_filter.mpr ⟨hy.1, hy.2 ▸ hx2⟩, hy.2⟩
      have hle := Finset.card_le_card hsub
      omega
    · omega
  have hsum := Finset.sum_le_sum hpt
  rw [sum_card_fibre_eq_card m A, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one] at hsum
  exact hsum.trans (Nat.add_le_add_left (sum_card_fibre_le_card m A₁ (projZMod m A)) _)

private lemma projZMod_add_triple_zero (A : Finset ℤ) (b : ℤ) (m : ℕ) :
    projZMod m (A + ({0, b, (m : ℤ)} : Finset ℤ)) =
      projZMod m A ∪ ((b : ZMod m) +ᵥ projZMod m A) := by
  rw [add_triple_eq_union, projZMod_union, projZMod_add_pair_zero, projZMod_vadd]

private lemma card_union_vadd_eq {m : ℕ} (tA : Finset (ZMod m)) (b_mod : ZMod m) :
    #(tA ∪ (b_mod +ᵥ tA)) = #tA + #((b_mod +ᵥ tA) \ tA) := by
  have heq : tA ∪ (b_mod +ᵥ tA) = tA ∪ ((b_mod +ᵥ tA) \ tA) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [heq, Finset.card_union_of_disjoint disjoint_sdiff_self_right]

/-! ### 2. Lemma 10 and Claims A–B -/

private lemma lemma10_claimA_aux {A B : Finset ℤ} (hB : B.Nonempty)
    (hAB : #A = #B) {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * #A)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A)
    {c : ℝ} (hc : (2.5 : ℝ) ≤ c)
    (h_contra : (#(projZMod m A) : ℝ) ≤ (1 - c * ε ^ ((1 : ℝ) / 4)) * #A) :
    ∃ b₁ ∈ B,
      (#(A + ({0, b₁, (m : ℤ)} : Finset ℤ)) : ℝ) ≥
        2 * #A - 1 - 2⁻¹ * ε ^ ((1 : ℝ) / 2) * #A ∧
      (#(projZMod m (A + ({0, b₁, (m : ℤ)} : Finset ℤ))) : ℝ) ≤
        (1 - ε ^ ((1 : ℝ) / 2)) * #A := by
  set η : ℝ := ε ^ ((1 : ℝ) / 8)
  obtain ⟨hη_pos, hη1, hη2_le, _⟩ := eta_pow_bounds hε_pos hε_le
  obtain ⟨hpow2, hpow4, hpow8⟩ := rpow_eighth_pows hε_pos
  have hB2 : 2 ≤ #B := hAB ▸ card_ge_two_of_rpow hε_pos hε_le hε_n
  have hm_pos : 0 < m := pos_of_min'_zero_max' hB2 hmin hmax
  have hcardE : #(B.erase (m : ℤ)) = #B - 1 := card_erase_max_eq hmax
  have hcardB : #(projZMod m B) = #B - 1 := card_projZMod_eq_card_sub_one hB2 hmin hmax
  set E : Finset ℤ := B.erase (m : ℤ)
  have hE_ne : E.Nonempty := by rw [← Finset.card_pos, hcardE]; omega
  have hE_pos : (0 : ℝ) < (#E : ℝ) := by exact_mod_cast hE_ne.card_pos
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
  set G₁ : Finset ℤ := E.filter fun b : ℤ ↦
    2 * (#A : ℝ) - 1 - 2⁻¹ * η ^ 4 * (#A : ℝ) ≤ (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ)
  set S₁ : Finset ℤ := E.filter fun b : ℤ ↦
    (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) < 2 * (#A : ℝ) - 1 - 2⁻¹ * η ^ 4 * (#A : ℝ)
  have hS₁_lt : (#S₁ : ℝ) < 2 * η ^ 4 * (#E : ℝ) := by
    by_cases hS₁_empty : S₁ = ∅
    · rw [hS₁_empty, Finset.card_empty, Nat.cast_zero]; positivity
    · have hS₁_ne : S₁.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS₁_empty
      have hstr := strengthening_of_three_translates hB hAB hB2 hmin hmax
      have hmax0 : 0 ≤ max 0 (((2 * (#(projZMod m A) : ℝ) - m) * ((m : ℝ) - (#B - 1)) - 1) /
          (#B - 1)) := le_max_left _ _
      have hAB_real : (#B : ℝ) = (#A : ℝ) := by exact_mod_cast hAB.symm
      have hexp_ge : 2 * (#A : ℝ) - 1 ≤
          (#E : ℝ)⁻¹ * ∑ b ∈ E, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by linarith
      have hsum_ge : (#E : ℝ) * (2 * (#A : ℝ) - 1) ≤
          ∑ b ∈ E, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hexp_ge hE_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hE_pos.ne', one_mul] at hmul
      have hsum_split :
          ∑ b ∈ E, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) =
            ∑ b ∈ E \ S₁, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) +
              ∑ b ∈ S₁, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) :=
        (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
      have hsum_S₁ :
          ∑ b ∈ S₁, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) <
            (#S₁ : ℝ) * (2 * (#A : ℝ) - 1 - 2⁻¹ * η ^ 4 * (#A : ℝ)) :=
        (Finset.sum_lt_sum_of_nonempty hS₁_ne fun b hb ↦ (Finset.mem_filter.mp hb).2).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      have hsum_ES₁ :
          ∑ b ∈ E \ S₁, (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) ≤
            (#(E \ S₁) : ℝ) * (2 * (#A : ℝ) - 1 + η ^ 8 * (#A : ℝ)) :=
        (Finset.sum_le_sum fun b hb ↦ hpow8 ▸ card_add_triple_le_of_h4 hB hmin hmax h4
          (Finset.erase_subset _ _ (Finset.sdiff_subset hb))).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
      have hcard_split : (#(E \ S₁) : ℝ) + (#S₁ : ℝ) = (#E : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have h_alg : (#S₁ : ℝ) * (2 * (#A : ℝ) - 1 - 2⁻¹ * η ^ 4 * (#A : ℝ)) +
            (#(E \ S₁) : ℝ) * (2 * (#A : ℝ) - 1 + η ^ 8 * (#A : ℝ)) =
          (#E : ℝ) * (2 * (#A : ℝ) - 1) + (#E : ℝ) * (η ^ 8 * (#A : ℝ)) -
            (#S₁ : ℝ) * (2⁻¹ * η ^ 4 * (#A : ℝ)) - (#S₁ : ℝ) * (η ^ 8 * (#A : ℝ)) := by
        have hES₁ : (#(E \ S₁) : ℝ) = (#E : ℝ) - (#S₁ : ℝ) := by linarith
        rw [hES₁]; ring
      have hmul_nn : 0 ≤ (#S₁ : ℝ) * (η ^ 8 * (#A : ℝ)) := by positivity
      have hdiff_lt :
          (#S₁ : ℝ) * (2⁻¹ * η ^ 4 * (#A : ℝ)) < (#E : ℝ) * (η ^ 8 * (#A : ℝ)) := by linarith
      have hfac : (#E : ℝ) * (η ^ 8 * (#A : ℝ)) =
          (2 * η ^ 4 * (#E : ℝ)) * (2⁻¹ * η ^ 4 * (#A : ℝ)) := by ring
      rw [hfac] at hdiff_lt
      exact lt_of_mul_lt_mul_right hdiff_lt (by positivity)
  have hG₁_gt : (1 - 2 * η ^ 4) * (#E : ℝ) < (#G₁ : ℝ) := by
    have hdisj : Disjoint G₁ S₁ := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      linarith [(Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hb2).2]
    have hunion : G₁ ∪ S₁ = E := by
      ext b
      simp only [G₁, S₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · intro hb
        rcases le_or_gt (2 * (#A : ℝ) - 1 - 2⁻¹ * η ^ 4 * (#A : ℝ))
            (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) with hle | hlt
        · exact Or.inl ⟨hb, hle⟩
        · exact Or.inr ⟨hb, hlt⟩
    have hcard_sum : (#G₁ : ℝ) + (#S₁ : ℝ) = (#E : ℝ) := by
      have h := Finset.card_union_of_disjoint hdisj
      rw [hunion] at h; exact_mod_cast h.symm
    linarith
  set A₁ : Finset ℤ := A.filter fun a : ℤ ↦ 2 ≤ #(fibre m A (a : ZMod m))
  have hA₁_ge25 : (2.5 : ℝ) * η ^ 2 * (#A : ℝ) ≤ (#A₁ : ℝ) := by
    have hnat : (#A : ℝ) ≤ (#(projZMod m A) : ℝ) + (#A₁ : ℝ) := by
      exact_mod_cast card_filter_two_le_fibre_ge A m
    have h1 : (2.5 : ℝ) * (η ^ 2 * (#A : ℝ)) ≤ c * (η ^ 2 * (#A : ℝ)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    rw [← hpow2] at h_contra
    linarith
  have hlem := lem8_2 A A₁ hB hB2 hmin hmax
  have havg_Y :
      6 * η ^ 4 * (#A : ℝ) ≤
        (#E : ℝ)⁻¹ * ∑ b ∈ E,
          (#((b +ᵥ A₁).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) : ℝ) := by
    have htB_eq_E : (#(projZMod m B) : ℝ) = (#E : ℝ) := by
      exact_mod_cast hcardB.trans hcardE.symm
    have hE_eq_n1 : (#E : ℝ) = (#A : ℝ) - 1 := by
      have h1 : (#E : ℝ) + 1 = (#A : ℝ) := by exact_mod_cast (by omega : #E + 1 = #A)
      linarith
    have htA_le25 : (#(projZMod m A) : ℝ) ≤ (1 - (2.5 : ℝ) * η ^ 2) * (#A : ℝ) := by
      have h1 : (2.5 : ℝ) * (η ^ 2 * (#A : ℝ)) ≤ c * (η ^ 2 * (#A : ℝ)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      rw [← hpow2] at h_contra; linarith
    have hnum_ge : (2.5 : ℝ) * η ^ 2 * (#A : ℝ) - 1 ≤
        (#(projZMod m B) : ℝ) - (#(projZMod m A) : ℝ) := by
      rw [htB_eq_E, hE_eq_n1]; linarith
    have hfrac_ge :
        ((2.5 : ℝ) * η ^ 2 * (#A : ℝ) - 1) / (#E : ℝ) ≤
          max 0 (((#(projZMod m B) : ℝ) - (#(projZMod m A) : ℝ)) / (#(projZMod m B) : ℝ)) := by
      refine le_trans ?_ (le_max_right _ _)
      rw [htB_eq_E] at hnum_ge ⊢
      exact div_le_div_of_nonneg_right hnum_ge hE_pos.le
    have h20 : (2 : ℝ) ^ 20 ≤ η ^ 4 * (#A : ℝ) := by rw [hpow4]; exact hε_n
    have hprod_ge :
        ((2.5 : ℝ) * η ^ 2 * (#A : ℝ)) * (((2.5 : ℝ) * η ^ 2 * (#A : ℝ) - 1) / (#E : ℝ)) ≤
          (#A₁ : ℝ) *
            max 0 (((#(projZMod m B) : ℝ) - (#(projZMod m A) : ℝ)) / (#(projZMod m B) : ℝ)) := by
      refine mul_le_mul hA₁_ge25 hfrac_ge ?_ (Nat.cast_nonneg _)
      have hη2_ge : η ^ 4 ≤ η ^ 2 := by nlinarith [sq_nonneg η]
      have h2_nn : (0 : ℝ) ≤ (2.5 : ℝ) * η ^ 2 * (#A : ℝ) - 1 := by
        have : η ^ 4 * (#A : ℝ) ≤ η ^ 2 * (#A : ℝ) :=
          mul_le_mul_of_nonneg_right hη2_ge hA_pos.le
        norm_num at h20; linarith
      exact div_nonneg h2_nn hE_pos.le
    have h6_le :
        6 * η ^ 4 * (#A : ℝ) * (#E : ℝ) ≤
          ((2.5 : ℝ) * η ^ 2 * (#A : ℝ)) * ((2.5 : ℝ) * η ^ 2 * (#A : ℝ) - 1) := by
      rw [hE_eq_n1]
      norm_num at h20 hη2_le
      have hgap : (0 : ℝ) ≤ (0.25 : ℝ) * (η ^ 4 * (#A : ℝ)) - (2.5 : ℝ) * η ^ 2 := by linarith
      have hmul_gap : 0 ≤ (#A : ℝ) * ((0.25 : ℝ) * (η ^ 4 * (#A : ℝ)) - (2.5 : ℝ) * η ^ 2) :=
        mul_nonneg hA_pos.le hgap
      have hη4_nn : 0 ≤ 6 * η ^ 4 * (#A : ℝ) := by positivity
      linarith
    have h6_div :
        6 * η ^ 4 * (#A : ℝ) ≤
          ((2.5 : ℝ) * η ^ 2 * (#A : ℝ)) * (((2.5 : ℝ) * η ^ 2 * (#A : ℝ) - 1) / (#E : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hE_pos]; exact h6_le
    exact h6_div.trans (hprod_ge.trans (ge_iff_le.mp hlem))
  set Y : ℤ → ℕ := fun b ↦ #((b +ᵥ A₁).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A)
  set G₂ : Finset ℤ := E.filter fun b : ℤ ↦ 4 * η ^ 4 * (#A : ℝ) ≤ (Y b : ℝ)
  have hG₂_ge : 2 * η ^ 4 * (#E : ℝ) ≤ (#G₂ : ℝ) := by
    have hsum_Y : 6 * η ^ 4 * (#A : ℝ) * (#E : ℝ) ≤ ∑ b ∈ E, (Y b : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left havg_Y hE_pos.le
      rw [mul_inv_cancel_left₀ hE_pos.ne'] at hmul
      exact (by ring : 6 * η ^ 4 * (#A : ℝ) * (#E : ℝ) = (#E : ℝ) * (6 * η ^ 4 * (#A : ℝ))).trans_le
        hmul
    have hsplit_Y :
        ∑ b ∈ E, (Y b : ℝ) = ∑ b ∈ E \ G₂, (Y b : ℝ) + ∑ b ∈ G₂, (Y b : ℝ) :=
      (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
    have hY_le_A : ∀ b : ℤ, (Y b : ℝ) ≤ (#A : ℝ) := fun b ↦ by
      have h1 : Y b ≤ #(b +ᵥ A₁) := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_vadd_finset] at h1
      exact_mod_cast h1.trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hsum_G₂ : ∑ b ∈ G₂, (Y b : ℝ) ≤ (#G₂ : ℝ) * (#A : ℝ) :=
      (Finset.sum_le_sum fun b _ ↦ hY_le_A b).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hsum_EG₂ : ∑ b ∈ E \ G₂, (Y b : ℝ) ≤ (#(E \ G₂) : ℝ) * (4 * η ^ 4 * (#A : ℝ)) :=
      (Finset.sum_le_sum fun b hb ↦ le_of_lt (lt_of_not_ge fun h ↦
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, h⟩)))
        |>.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hEG₂_mul : (#(E \ G₂) : ℝ) * (4 * η ^ 4 * (#A : ℝ)) ≤
        (#E : ℝ) * (4 * η ^ 4 * (#A : ℝ)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (by positivity)
    exact le_of_mul_le_mul_right (by linarith : 2 * η ^ 4 * (#E : ℝ) * (#A : ℝ) ≤
      (#G₂ : ℝ) * (#A : ℝ)) hA_pos
  have hinter_ne : (G₁ ∩ G₂).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at h_empty
    have hcard_real : (#G₁ : ℝ) + (#G₂ : ℝ) ≤ (#E : ℝ) := by
      exact_mod_cast (Finset.card_union_of_disjoint h_empty).symm.trans_le
        (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)))
    linarith
  obtain ⟨b₁, hb₁_inter⟩ := hinter_ne
  obtain ⟨hb₁_G₁, hb₁_G₂⟩ := Finset.mem_inter.mp hb₁_inter
  have hb₁_B : b₁ ∈ B := Finset.erase_subset _ _ (Finset.mem_filter.mp hb₁_G₁).1
  refine ⟨b₁, hb₁_B, ?_, ?_⟩
  · rw [← hpow4]; exact (Finset.mem_filter.mp hb₁_G₁).2
  · have hb₁_Y : 4 * η ^ 4 * (#A : ℝ) ≤ (Y b₁ : ℝ) := (Finset.mem_filter.mp hb₁_G₂).2
    have hnat1 := card_add_triple_ge_add_proj_filter A hm_pos b₁
    have hnat2 := two_mul_card_filter_vadd_ge A m b₁
    change 2 * #(((b₁ : ZMod m) +ᵥ projZMod m A) \ projZMod m A) + Y b₁ ≤
      2 * #((b₁ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m A) at hnat2
    have hproj_card :
        #(projZMod m (A + ({0, b₁, (m : ℤ)} : Finset ℤ))) =
          #(projZMod m A) + #(((b₁ : ZMod m) +ᵥ projZMod m A) \ projZMod m A) := by
      rw [projZMod_add_triple_zero, card_union_vadd_eq]
    have hreal_lower :
        2 * (#A : ℝ) + 2 * (#(projZMod m (A + ({0, b₁, (m : ℤ)} : Finset ℤ))) : ℝ) + (Y b₁ : ℝ) ≤
          2 * (#(A + ({0, b₁, (m : ℤ)} : Finset ℤ)) : ℝ) := by
      have hnat_comb :
          2 * #A + 2 * #(projZMod m (A + ({0, b₁, (m : ℤ)} : Finset ℤ))) + Y b₁ ≤
            2 * #(A + ({0, b₁, (m : ℤ)} : Finset ℤ)) := by
        rw [hproj_card]; omega
      exact_mod_cast hnat_comb
    have hreal_upper :
        (#(A + ({0, b₁, (m : ℤ)} : Finset ℤ)) : ℝ) ≤ 2 * (#A : ℝ) - 1 + η ^ 8 * (#A : ℝ) := by
      rw [hpow8]; exact card_add_triple_le_of_h4 hB hmin hmax h4 hb₁_B
    have hη4_le1 : η ^ 4 ≤ 1 := pow_le_one₀ hη_pos.le hη1
    have hη8_le4 : η ^ 8 ≤ η ^ 4 :=
      (by ring : η ^ 8 = η ^ 4 * η ^ 4).trans_le (mul_le_of_le_one_left (by positivity) hη4_le1)
    have hη_diff : η ^ 8 * (#A : ℝ) ≤ η ^ 4 * (#A : ℝ) :=
      mul_le_mul_of_nonneg_right hη8_le4 hA_pos.le
    have hsplit1 : (1 - η ^ 4) * (#A : ℝ) = (#A : ℝ) - η ^ 4 * (#A : ℝ) := by ring
    have hsplit4 : 4 * η ^ 4 * (#A : ℝ) = 4 * (η ^ 4 * (#A : ℝ)) := by ring
    rw [← hpow4]
    linarith only [hb₁_Y, hreal_lower, hreal_upper, hη_diff, hsplit1, hsplit4]

/-- Claim A in Lemma 10 (`main.tex:614-616`): if `#(projZMod m A) ≤ (1 - 4 * ε^(1/4)) * #A`, then
there exists `b₁ ∈ B` with `#(A + {0, b₁, m}) ≥ 2 * #A - 1 - 2⁻¹ * ε^(1/2) * #A` and
`#(projZMod m (A + {0, b₁, m})) ≤ (1 - ε^(1/2)) * #A`. -/
theorem lemma10_claimA {A B : Finset ℤ} (hB : B.Nonempty)
    (hAB : #A = #B) {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * #A)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A)
    (h_contra : (#(projZMod m A) : ℝ) ≤ (1 - 4 * ε ^ ((1 : ℝ) / 4)) * #A) :
    ∃ b₁ ∈ B,
      (#(A + ({0, b₁, (m : ℤ)} : Finset ℤ)) : ℝ) ≥
        2 * #A - 1 - 2⁻¹ * ε ^ ((1 : ℝ) / 2) * #A ∧
      (#(projZMod m (A + ({0, b₁, (m : ℤ)} : Finset ℤ))) : ℝ) ≤
        (1 - ε ^ ((1 : ℝ) / 2)) * #A :=
  lemma10_claimA_aux hB hAB hmin hmax hε_pos hε_le hε_n h4 (by norm_num) h_contra

/-- Claim B in Lemma 10 (`main.tex:680-682`): for any `b₁ : ℤ` satisfying the two conclusions of
Claim A, the average of `#(A + {0, b₁, b₂, m})` over `b₂ ∈ B \ {m}` strictly exceeds
`2 * #A - 1 + ε * #A`. -/
theorem lemma10_claimB {A B : Finset ℤ} (hB : B.Nonempty)
    (hAB : #A = #B) {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * #A)
    {b₁ : ℤ}
    (hb₁_size : (#(A + ({0, b₁, (m : ℤ)} : Finset ℤ)) : ℝ) ≥
      2 * #A - 1 - 2⁻¹ * ε ^ ((1 : ℝ) / 2) * #A)
    (hb₁_proj : (#(projZMod m (A + ({0, b₁, (m : ℤ)} : Finset ℤ))) : ℝ) ≤
      (1 - ε ^ ((1 : ℝ) / 2)) * #A) :
    (#(B.erase (m : ℤ)) : ℝ)⁻¹ *
      ∑ b₂ ∈ B.erase (m : ℤ), (#(A + ({0, b₁, b₂, (m : ℤ)} : Finset ℤ)) : ℝ) >
      2 * #A - 1 + ε * #A := by
  set η : ℝ := ε ^ ((1 : ℝ) / 8)
  obtain ⟨_, _, _, hη4_le⟩ := eta_pow_bounds hε_pos hε_le
  obtain ⟨_, hpow4, hpow8⟩ := rpow_eighth_pows hε_pos
  have hB2 : 2 ≤ #B := hAB ▸ card_ge_two_of_rpow hε_pos hε_le hε_n
  have hcardE : #(B.erase (m : ℤ)) = #B - 1 := card_erase_max_eq hmax
  have hcardB : #(projZMod m B) = #B - 1 := card_projZMod_eq_card_sub_one hB2 hmin hmax
  set E : Finset ℤ := B.erase (m : ℤ)
  have hE_ne : E.Nonempty := by rw [← Finset.card_pos, hcardE]; omega
  have hE_pos : (0 : ℝ) < (#E : ℝ) := by exact_mod_cast hE_ne.card_pos
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
  set S : Finset ℤ := A + ({0, b₁, (m : ℤ)} : Finset ℤ)
  have hlem := lem8_2 S A hB hB2 hmin hmax
  have hpt : ∀ b₂ ∈ E,
      (#S : ℝ) + (#((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m S) : ℝ) ≤
        (#(A + ({0, b₁, b₂, (m : ℤ)} : Finset ℤ)) : ℝ) := by
    intro b₂ _
    have hdisj : Disjoint S ((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m S) := by
      rw [Finset.disjoint_left]
      intro x hxS hxF
      exact (Finset.mem_filter.mp hxF).2 (mem_projZMod_iff.mpr ⟨x, hxS, rfl⟩)
    have hsub : S ∪ ((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m S) ⊆
        A + ({0, b₁, b₂, (m : ℤ)} : Finset ℤ) := by
      rw [add_quad_eq_triple_union]
      exact Finset.union_subset Finset.subset_union_left
        (Finset.filter_subset _ _ |>.trans Finset.subset_union_right)
    have hnat := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hnat
    exact_mod_cast hnat
  have hsum_le :
      (#E : ℝ) * (#S : ℝ) +
          ∑ b₂ ∈ E, (#((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m S) : ℝ) ≤
        ∑ b₂ ∈ E, (#(A + ({0, b₁, b₂, (m : ℤ)} : Finset ℤ)) : ℝ) := by
    have h1 := Finset.sum_le_sum hpt
    rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  have havg_ge :
      (#S : ℝ) + (#E : ℝ)⁻¹ *
          ∑ b₂ ∈ E, (#((b₂ +ᵥ A).filter fun x : ℤ ↦ (x : ZMod m) ∉ projZMod m S) : ℝ) ≤
        (#E : ℝ)⁻¹ * ∑ b₂ ∈ E, (#(A + ({0, b₁, b₂, (m : ℤ)} : Finset ℤ)) : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hE_pos.le)
    rwa [mul_add, inv_mul_cancel_left₀ hE_pos.ne'] at hmul
  have htB_eq_E : (#(projZMod m B) : ℝ) = (#E : ℝ) := by
    exact_mod_cast hcardB.trans hcardE.symm
  have hE_eq_n1 : (#E : ℝ) = (#A : ℝ) - 1 := by
    have h1 : (#E : ℝ) + 1 = (#A : ℝ) := by exact_mod_cast (by omega : #E + 1 = #A)
    linarith
  rw [← hpow4] at hb₁_proj hb₁_size
  have hnum_ge : η ^ 4 * (#A : ℝ) - 1 ≤ (#(projZMod m B) : ℝ) - (#(projZMod m S) : ℝ) := by
    rw [htB_eq_E, hE_eq_n1]; linarith
  have h20 : (2 : ℝ) ^ 20 ≤ η ^ 4 * (#A : ℝ) := by rw [hpow4]; exact hε_n
  have hfrac_ge : (3 / 4 : ℝ) * η ^ 4 * (#A : ℝ) ≤
      (#A : ℝ) * max 0 (((#(projZMod m B) : ℝ) - (#(projZMod m S) : ℝ)) /
        (#(projZMod m B) : ℝ)) := by
    have h1 : ((3 / 4 : ℝ) * η ^ 4 * (#A : ℝ)) * (#E : ℝ) ≤
        (#A : ℝ) * (η ^ 4 * (#A : ℝ) - 1) := by
      rw [hE_eq_n1]; norm_num at h20
      have hmul : 0 ≤ (#A : ℝ) * ((1 / 4 : ℝ) * (η ^ 4 * (#A : ℝ)) - 1) :=
        mul_nonneg hA_pos.le (by linarith)
      have hη4_nn : 0 ≤ (3 / 4 : ℝ) * η ^ 4 * (#A : ℝ) := by positivity
      linarith
    have h2 : (3 / 4 : ℝ) * η ^ 4 * (#A : ℝ) ≤
        (#A : ℝ) * ((η ^ 4 * (#A : ℝ) - 1) / (#E : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hE_pos]; exact h1
    have h3 : (η ^ 4 * (#A : ℝ) - 1) / (#E : ℝ) ≤
        max 0 (((#(projZMod m B) : ℝ) - (#(projZMod m S) : ℝ)) / (#(projZMod m B) : ℝ)) := by
      refine le_trans ?_ (le_max_right _ _)
      rw [htB_eq_E] at hnum_ge ⊢
      exact div_le_div_of_nonneg_right hnum_ge hE_pos.le
    exact h2.trans (mul_le_mul_of_nonneg_left h3 hA_pos.le)
  have hη4_lt : η ^ 8 < (1 / 4 : ℝ) * η ^ 4 := by
    norm_num at hη4_le
    have h4_pos : 0 < η ^ 4 := by positivity
    nlinarith
  have hε_lt : η ^ 8 * (#A : ℝ) < (1 / 4 : ℝ) * η ^ 4 * (#A : ℝ) := by
    have h := mul_lt_mul_of_pos_right hη4_lt hA_pos
    linarith
  rw [← hpow8]
  linarith

private lemma lemma10_proj_lower_aux {A B : Finset ℤ} (hB : B.Nonempty)
    (hAB : #A = #B) {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * #A)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A)
    {c : ℝ} (hc : (2.5 : ℝ) ≤ c) :
    (#(projZMod m A) : ℝ) ≥ (1 - c * ε ^ ((1 : ℝ) / 4)) * #A := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b₁, hb₁, hb₁_size, hb₁_proj⟩ :=
    lemma10_claimA_aux hB hAB hmin hmax hε_pos hε_le hε_n h4 hc hlt.le
  have hclaimB := lemma10_claimB hB hAB hmin hmax hε_pos hε_le hε_n hb₁_size hb₁_proj
  have hB2 : 2 ≤ #B := hAB ▸ card_ge_two_of_rpow hε_pos hε_le hε_n
  set E : Finset ℤ := B.erase (m : ℤ)
  have hE_ne : E.Nonempty := by rw [← Finset.card_pos, card_erase_max_eq hmax]; omega
  have hE_pos : (0 : ℝ) < (#E : ℝ) := by exact_mod_cast hE_ne.card_pos
  have h0B : (0 : ℤ) ∈ B := hmin ▸ Finset.min'_mem B hB
  have hmB : (m : ℤ) ∈ B := hmax ▸ Finset.max'_mem B hB
  have hsum_le :
      ∑ b₂ ∈ E, (#(A + ({0, b₁, b₂, (m : ℤ)} : Finset ℤ)) : ℝ) ≤
        (#E : ℝ) * (2 * (#A : ℝ) - 1 + ε * (#A : ℝ)) :=
    (Finset.sum_le_sum fun b₂ hb₂ ↦
      h4 0 h0B b₁ hb₁ b₂ (Finset.erase_subset _ _ hb₂) (m : ℤ) hmB).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have havg_le :
      (#E : ℝ)⁻¹ * ∑ b₂ ∈ E, (#(A + ({0, b₁, b₂, (m : ℤ)} : Finset ℤ)) : ℝ) ≤
        2 * (#A : ℝ) - 1 + ε * (#A : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hE_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hE_pos.ne', one_mul] at hmul
  linarith

/-- Tight form of Lemma 10: `#(projZMod m A) ≥ (1 - 2.5 * ε^(1/4)) * #A`. -/
theorem lemma10_proj_lower_tight {A B : Finset ℤ} (hB : B.Nonempty)
    (hAB : #A = #B) {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * #A)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A) :
    (#(projZMod m A) : ℝ) ≥ (1 - (2.5 : ℝ) * ε ^ ((1 : ℝ) / 4)) * #A :=
  lemma10_proj_lower_aux hB hAB hmin hmax hε_pos hε_le hε_n h4 (le_refl _)

/-- Lemma 10 (, `main.tex:602-604`): `#(projZMod m A) ≥ (1 - 4 * ε^(1/4)) * #A`. -/
theorem lemma10_proj_lower {A B : Finset ℤ} (hB : B.Nonempty)
    (hAB : #A = #B) {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * #A)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A) :
    (#(projZMod m A) : ℝ) ≥ (1 - 4 * ε ^ ((1 : ℝ) / 4)) * #A :=
  lemma10_proj_lower_aux hB hAB hmin hmax hε_pos hε_le hε_n h4 (by norm_num)

/-! ### 3. Lemma 11 and Claims A–B -/

private lemma card_sdiff_vadd_sum_le {m : ℕ} {tA : Finset (ZMod m)} (b₁ b₂ : ZMod m) :
    #(((b₁ + b₂) +ᵥ tA) \ tA) ≤ #((b₁ +ᵥ tA) \ tA) + #((b₂ +ᵥ tA) \ tA) := by
  have hsub : ((b₁ + b₂) +ᵥ tA) \ tA ⊆ (b₂ +ᵥ ((b₁ +ᵥ tA) \ tA)) ∪ ((b₂ +ᵥ tA) \ tA) := by
    intro z hz
    obtain ⟨hz_vadd, hz_not⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp hz_vadd
    simp only [vadd_eq_add] at hz_not ⊢
    by_cases hmid : b₁ + a ∈ tA
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_vadd_finset.mpr ⟨b₁ + a, hmid, by simp only [vadd_eq_add]; ring⟩, hz_not⟩)
    · refine Finset.mem_union_left _ (Finset.mem_vadd_finset.mpr ⟨b₁ + a,
        Finset.mem_sdiff.mpr ⟨Finset.mem_vadd_finset.mpr ⟨a, ha, rfl⟩, hmid⟩,
        by simp only [vadd_eq_add]; ring⟩)
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans_eq
    (by rw [Finset.card_vadd_finset])

private lemma card_filter_add_mem_eq {m : ℕ} (tA : Finset (ZMod m)) (c : ZMod m) :
    #(tA.filter fun a : ZMod m ↦ a + c ∈ tA) + #((c +ᵥ tA) \ tA) = #tA := by
  set F : Finset (ZMod m) := tA.filter fun a ↦ a + c ∈ tA
  set G : Finset (ZMod m) := tA.filter fun a ↦ a + c ∉ tA
  have hFG : #F + #G = #tA := Finset.card_filter_add_card_filter_not _
  have himg : G.image (c + ·) = (c +ᵥ tA) \ tA := by
    ext z
    simp only [G, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨a, ⟨ha, hac⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by rwa [add_comm]⟩
    · rintro ⟨⟨a, ha, rfl⟩, hca⟩; exact ⟨a, ⟨ha, by rwa [add_comm]⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ fun _ _ h ↦ add_left_cancel h]
  exact hFG

/-- Claim A in Lemma 11 (`main.tex:715-717`): every `c_tilde ∈ projZMod m B + projZMod m B` admits
`A'_tilde ⊆ projZMod m A` with `A'_tilde + {c_tilde} ⊆ projZMod m A` and
`#A'_tilde ≥ (1 - 10 * ε^(1/4)) * #A`. -/
theorem lemma11_claimA {A B : Finset ℤ} (hB : B.Nonempty)
    (hAB : #A = #B) {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * #A)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A)
    {c_tilde : ZMod m} (hc : c_tilde ∈ projZMod m B + projZMod m B) :
    ∃ A'_tilde ⊆ projZMod m A,
      A'_tilde + {c_tilde} ⊆ projZMod m A ∧
      (#A'_tilde : ℝ) ≥ (1 - 10 * ε ^ ((1 : ℝ) / 4)) * #A := by
  set η : ℝ := ε ^ ((1 : ℝ) / 8)
  obtain ⟨hη_pos, hη1, _, _⟩ := eta_pow_bounds hε_pos hε_le
  obtain ⟨hpow2, _, hpow8⟩ := rpow_eighth_pows hε_pos
  have hB2 : 2 ≤ #B := hAB ▸ card_ge_two_of_rpow hε_pos hε_le hε_n
  have hm_pos : 0 < m := pos_of_min'_zero_max' hB2 hmin hmax
  have htight := lemma10_proj_lower_tight hB hAB hmin hmax hε_pos hε_le hε_n h4
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Finset.mem_add.mp hc
  obtain ⟨b₁, hb₁, rfl⟩ := mem_projZMod_iff.mp hx₁
  obtain ⟨b₂, hb₂, rfl⟩ := mem_projZMod_iff.mp hx₂
  have hb_step : ∀ b ∈ B,
      (#(((b : ZMod m) +ᵥ projZMod m A) \ projZMod m A) : ℝ) ≤
        (2.5 : ℝ) * η ^ 2 * (#A : ℝ) + η ^ 8 * (#A : ℝ) := by
    intro b hb
    have hnat1 : #A + #(projZMod m A) +
        #(((b : ZMod m) +ᵥ projZMod m A) \ projZMod m A) ≤
        #(A + ({0, b, (m : ℤ)} : Finset ℤ)) := by
      have h1 := card_add_triple_ge_add_proj_filter A hm_pos b
      have h2 := card_sdiff_projZMod_le_filter A (m := m) b
      omega
    have hreal1 : (#A : ℝ) + (#(projZMod m A) : ℝ) +
        (#(((b : ZMod m) +ᵥ projZMod m A) \ projZMod m A) : ℝ) ≤
        (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by exact_mod_cast hnat1
    have hreal2 := card_add_triple_le_of_h4 hB hmin hmax h4 hb
    rw [← hpow2] at htight; rw [← hpow8] at hreal2; linarith
  have hc_sdiff :
      (#((((b₁ : ZMod m) + (b₂ : ZMod m)) +ᵥ projZMod m A) \ projZMod m A) : ℝ) ≤
        5 * η ^ 2 * (#A : ℝ) + 2 * η ^ 8 * (#A : ℝ) := by
    have hreal : (#((((b₁ : ZMod m) + (b₂ : ZMod m)) +ᵥ projZMod m A) \ projZMod m A) : ℝ) ≤
        (#(((b₁ : ZMod m) +ᵥ projZMod m A) \ projZMod m A) : ℝ) +
          (#(((b₂ : ZMod m) +ᵥ projZMod m A) \ projZMod m A) : ℝ) := by
      exact_mod_cast card_sdiff_vadd_sum_le (b₁ : ZMod m) (b₂ : ZMod m)
    linarith [hb_step b₁ hb₁, hb_step b₂ hb₂]
  set c_tilde : ZMod m := (b₁ : ZMod m) + (b₂ : ZMod m)
  set A'_tilde : Finset (ZMod m) := (projZMod m A).filter fun a ↦ a + c_tilde ∈ projZMod m A
  refine ⟨A'_tilde, Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hx
    rw [Finset.mem_singleton.mp hy]
    exact (Finset.mem_filter.mp ha).2
  · have hsum_eq : (#A'_tilde : ℝ) + (#((c_tilde +ᵥ projZMod m A) \ projZMod m A) : ℝ) =
        (#(projZMod m A) : ℝ) := by
      exact_mod_cast card_filter_add_mem_eq (projZMod m A) c_tilde
    have hη6_le1 : η ^ 6 ≤ 1 := pow_le_one₀ hη_pos.le hη1
    have hη8_le2 : η ^ 8 ≤ η ^ 2 := by nlinarith [sq_nonneg η]
    have hη_diff : η ^ 8 * (#A : ℝ) ≤ η ^ 2 * (#A : ℝ) :=
      mul_le_mul_of_nonneg_right hη8_le2 (Nat.cast_nonneg _)
    rw [← hpow2] at htight ⊢
    linarith

/-- Claim B in Lemma 11 (`main.tex:741-743`):
`#(projZMod m B + projZMod m B) ≤ (1 + 32 * ε^(1/4)) * #(projZMod m B)`. -/
theorem lemma11_claimB {A B : Finset ℤ} (hB : B.Nonempty)
    (hAB : #A = #B) {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * #A)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A) :
    (#(projZMod m B + projZMod m B) : ℝ) ≤
      (1 + 32 * ε ^ ((1 : ℝ) / 4)) * #(projZMod m B) := by
  set η : ℝ := ε ^ ((1 : ℝ) / 8)
  obtain ⟨hη_pos, _, hη2_le, _⟩ := eta_pow_bounds hε_pos hε_le
  obtain ⟨hpow2, hpow4, _⟩ := rpow_eighth_pows hε_pos
  have hB2 : 2 ≤ #B := hAB ▸ card_ge_two_of_rpow hε_pos hε_le hε_n
  have hcardB : #(projZMod m B) = #B - 1 := card_projZMod_eq_card_sub_one hB2 hmin hmax
  set tA : Finset (ZMod m) := projZMod m A
  set tB : Finset (ZMod m) := projZMod m B
  set E : Finset ((ZMod m × ZMod m) × (ZMod m × ZMod m)) :=
    ((tA ×ˢ tA) ×ˢ (tA ×ˢ tA)).filter fun p ↦ p.1.1 - p.1.2 = p.2.1 - p.2.2
  have hE_upper : #E ≤ (#A) ^ 3 := by
    let f : (ZMod m × ZMod m) × (ZMod m × ZMod m) → (ZMod m × ZMod m) × ZMod m :=
      fun p ↦ (p.1, p.2.1)
    have hinj : Set.InjOn f E := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only [f] at heq
      have hp1_eq := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have hp2_eq := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      have h1 : p₁.1 = p₂.1 := (Prod.ext_iff.mp heq).1
      have h21 : p₁.2.1 = p₂.2.1 := (Prod.ext_iff.mp heq).2
      have h11 : p₁.1.1 = p₂.1.1 := (Prod.ext_iff.mp h1).1
      have h12 : p₁.1.2 = p₂.1.2 := (Prod.ext_iff.mp h1).2
      have h22 : p₁.2.2 = p₂.2.2 := by
        calc p₁.2.2 = p₁.2.1 - (p₁.1.1 - p₁.1.2) := by rw [hp1_eq]; ring
          _ = p₂.2.1 - (p₂.1.1 - p₂.1.2) := by rw [h11, h12, h21]
          _ = p₂.2.2 := by rw [hp2_eq]; ring
      exact Prod.ext h1 (Prod.ext h21 h22)
    have hsub : E.image f ⊆ (tA ×ˢ tA) ×ˢ tA := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hp_prod := (Finset.mem_filter.mp hp).1
      rw [Finset.mem_product] at hp_prod ⊢
      exact ⟨hp_prod.1, (Finset.mem_product.mp hp_prod.2).1⟩
    exact (Finset.card_image_of_injOn hinj).symm.trans_le ((Finset.card_le_card hsub).trans
      ((by simp [Finset.card_product, pow_succ] : #((tA ×ˢ tA) ×ˢ tA) = (#tA) ^ 3).trans_le
        (Nat.pow_le_pow_left (card_projZMod_le m A) 3)))
  set P : ZMod m → Finset (ZMod m) := fun c ↦ tA.filter fun a ↦ a + c ∈ tA
  have hP_ge : ∀ c ∈ tB + tB, (1 - 10 * η ^ 2) * (#A : ℝ) ≤ (#(P c) : ℝ) := fun c hc ↦ by
    obtain ⟨A', hA'tA, hA'c, hA'card⟩ :=
      lemma11_claimA hB hAB hmin hmax hε_pos hε_le hε_n h4 hc
    have hsub : A' ⊆ P c := fun a ha ↦
      Finset.mem_filter.mpr ⟨hA'tA ha, hA'c (Finset.add_mem_add ha (Finset.mem_singleton_self c))⟩
    have hle : (#A' : ℝ) ≤ (#(P c) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    rw [← hpow2] at hA'card
    exact hA'card.trans hle
  have hE_lower_nat : ∑ c ∈ tB + tB, (#(P c)) ^ 2 ≤ #E := by
    let g : ZMod m → Finset ((ZMod m × ZMod m) × (ZMod m × ZMod m)) := fun c ↦
      (P c ×ˢ P c).image fun q ↦ ((q.1 + c, q.1), (q.2 + c, q.2))
    have hsub : (tB + tB).biUnion g ⊆ E := by
      intro p hp
      obtain ⟨c, _, hp_g⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨⟨a₁, a₃⟩, ha, rfl⟩ := Finset.mem_image.mp hp_g
      obtain ⟨ha₁, ha₃⟩ := Finset.mem_product.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₁).1⟩,
          Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha₃).2, (Finset.mem_filter.mp ha₃).1⟩⟩,
        by simp⟩
    have hdisj : Set.PairwiseDisjoint ((tB + tB : Finset (ZMod m)) : Set (ZMod m)) g := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨⟨a₁, _⟩, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨⟨b₁, _⟩, _, h_eq⟩ := Finset.mem_image.mp hp₂
      have h12 : b₁ = a₁ := congrArg (fun x ↦ x.1.2) h_eq
      have h11 : b₁ + c₂ = a₁ + c₁ := congrArg (fun x ↦ x.1.1) h_eq
      apply hne
      calc c₁ = (a₁ + c₁) - a₁ := by ring
        _ = (b₁ + c₂) - b₁ := by rw [h11, h12]
        _ = c₂ := by ring
    have hcard_g : ∀ c : ZMod m, #(g c) = (#(P c)) ^ 2 := fun c ↦ by
      have hinj : Function.Injective fun q : ZMod m × ZMod m ↦
          ((q.1 + c, q.1), (q.2 + c, q.2)) := fun q₁ q₂ h_eq ↦
        Prod.ext (congrArg (fun x ↦ x.1.2) h_eq) (congrArg (fun x ↦ x.2.2) h_eq)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product, sq]
    rw [Finset.sum_congr rfl fun c _ ↦ (hcard_g c).symm, ← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have h10_pos : 0 < 1 - 10 * η ^ 2 := by norm_num at hη2_le; linarith
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
  have hsum_real : (#(tB + tB) : ℝ) * ((1 - 10 * η ^ 2) * (#A : ℝ)) ^ 2 ≤ (#A : ℝ) ^ 3 := by
    have h1 : (#(tB + tB) : ℝ) * ((1 - 10 * η ^ 2) * (#A : ℝ)) ^ 2 ≤
        ∑ c ∈ tB + tB, ((#(P c) : ℝ)) ^ 2 :=
      (Finset.sum_le_sum fun c hc ↦ pow_le_pow_left₀ (by positivity) (hP_ge c hc) 2).trans_eq'
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : ∑ c ∈ tB + tB, ((#(P c) : ℝ)) ^ 2 ≤ (#E : ℝ) := by exact_mod_cast hE_lower_nat
    exact h1.trans (h2.trans (by exact_mod_cast hE_upper))
  have hdiv : (#(tB + tB) : ℝ) * (1 - 10 * η ^ 2) ^ 2 ≤ (#A : ℝ) := by
    have hfac : (#(tB + tB) : ℝ) * ((1 - 10 * η ^ 2) * (#A : ℝ)) ^ 2 =
        ((#(tB + tB) : ℝ) * (1 - 10 * η ^ 2) ^ 2) * (#A : ℝ) ^ 2 := by ring
    have hA3 : (#A : ℝ) ^ 3 = (#A : ℝ) * (#A : ℝ) ^ 2 := by ring
    rw [hfac, hA3] at hsum_real
    exact le_of_mul_le_mul_right hsum_real (by positivity)
  have htB_real : (#tB : ℝ) = (#A : ℝ) - 1 := by
    have h1 : (#tB : ℝ) + 1 = (#A : ℝ) := by exact_mod_cast (by omega : #tB + 1 = #A)
    linarith
  have hpoly : (#A : ℝ) ≤ (1 + 32 * η ^ 2) * (1 - 10 * η ^ 2) ^ 2 * (#tB : ℝ) := by
    rw [htB_real]
    have h1 : (1048576 : ℝ) ≤ η ^ 4 * (#A : ℝ) :=
      (by norm_num : (1048576 : ℝ) = (2 : ℝ) ^ 20).trans_le (hpow4 ▸ hε_n)
    have hη2_num : η ^ 2 ≤ (1 / 1048576 : ℝ) := hη2_le.trans (by norm_num)
    have hη4_le : η ^ 4 ≤ (1 / 1048576 : ℝ) * η ^ 2 :=
      (by ring : η ^ 4 = η ^ 2 * η ^ 2).trans_le
        (mul_le_mul_of_nonneg_right hη2_num (sq_nonneg η))
    have hη_mul : (1 : ℝ) ≤ η ^ 2 * (#A : ℝ) := by
      have hη42 : η ^ 4 ≤ η ^ 2 := hη4_le.trans (by linarith only [sq_nonneg η])
      have h2 : η ^ 4 * (#A : ℝ) ≤ η ^ 2 * (#A : ℝ) :=
        mul_le_mul_of_nonneg_right hη42 hA_pos.le
      linarith only [h1, h2]
    have hcoeff : 1 + 11 * η ^ 2 ≤ (1 + 32 * η ^ 2) * (1 - 10 * η ^ 2) ^ 2 := by
      have hexp : (1 + 32 * η ^ 2) * (1 - 10 * η ^ 2) ^ 2 =
          1 + 12 * η ^ 2 - 540 * η ^ 4 + 3200 * η ^ 6 := by ring
      rw [hexp]
      have hpos6 : 0 ≤ 3200 * η ^ 6 := by positivity
      linarith only [hη4_le, hpos6, sq_nonneg η]
    have hmul_pos : 0 ≤ (#A : ℝ) - 1 := by
      have := card_ge_two_pow_sixty hε_pos hε_le hε_n; norm_num at this; linarith
    have hstep1 := mul_le_mul_of_nonneg_right hcoeff hmul_pos
    have hstep2_alg : (1 + 11 * η ^ 2) * ((#A : ℝ) - 1) =
        (#A : ℝ) + (11 * (η ^ 2 * (#A : ℝ)) - 1 - 11 * η ^ 2) := by ring
    have hstep2 : (#A : ℝ) ≤ (1 + 11 * η ^ 2) * ((#A : ℝ) - 1) := by
      rw [hstep2_alg]; linarith only [hη_mul, hη2_num]
    exact hstep2.trans hstep1
  have hcomb : (#(tB + tB) : ℝ) * (1 - 10 * η ^ 2) ^ 2 ≤
      ((1 + 32 * η ^ 2) * (#tB : ℝ)) * (1 - 10 * η ^ 2) ^ 2 :=
    (hdiv.trans hpoly).trans_eq (by ring)
  rw [← hpow2]
  exact le_of_mul_le_mul_right hcomb (sq_pos_of_pos h10_pos)

/-- Lemma 11 (, `main.tex:706-709`): there exists an integer arithmetic progression
`Q` with common difference `d > 0`, `#Q = Nat.floor ((1 + 32 * ε^(1/4)) * #A)`, and `B ⊆ Q`. -/
theorem lemma11_Q_approx {A B : Finset ℤ} (hB : B.Nonempty)
    (hAB : #A = #B) {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * #A)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A) :
    ∃ Q : Finset ℤ, ∃ d > (0 : ℤ),
      Q.IsIntArithProgWith d ∧
      #Q = Nat.floor ((1 + 32 * ε ^ ((1 : ℝ) / 4)) * #A) ∧ B ⊆ Q := by
  set η : ℝ := ε ^ ((1 : ℝ) / 8)
  obtain ⟨_, _, hη2_le, _⟩ := eta_pow_bounds hε_pos hε_le
  obtain ⟨hpow2, _, _⟩ := rpow_eighth_pows hε_pos
  have hB2 : 2 ≤ #B := hAB ▸ card_ge_two_of_rpow hε_pos hε_le hε_n
  have hm_pos : 0 < m := pos_of_min'_zero_max' hB2 hmin hmax
  have hcardB : #(projZMod m B) = #B - 1 := card_projZMod_eq_card_sub_one hB2 hmin hmax
  set tB : Finset (ZMod m) := projZMod m B
  set H : Finset (ZMod m) := (tB + tB).addStabilizer
  have htB_ne : tB.Nonempty := projZMod_nonempty m hB
  have htBB_ne : (tB + tB).Nonempty := htB_ne.add htB_ne
  have hkneser : #(tB + H) + #(tB + H) ≤ #(tB + tB) + #H :=
    Finset.card_add_stabilizer_add_le htB_ne htB_ne
  have hclaimB : (#(tB + tB) : ℝ) ≤ (1 + 32 * η ^ 2) * (#tB : ℝ) := by
    rw [hpow2]; exact lemma11_claimB hB hAB hmin hmax hε_pos hε_le hε_n h4
  have h0_tB : (0 : ZMod m) ∈ tB :=
    mem_projZMod_iff.mpr ⟨0, hmin ▸ Finset.min'_mem B hB, Int.cast_zero⟩
  have h0_H : (0 : ZMod m) ∈ H := Finset.zero_mem_addStabilizer htBB_ne
  have htB_le_tBH : #tB ≤ #(tB + H) := Finset.card_le_card fun x hx ↦ by
    simpa only [add_zero] using Finset.add_mem_add hx h0_H
  have hH_lower : (1 - 32 * η ^ 2) * (#tB : ℝ) ≤ (#H : ℝ) := by
    have hk_real : 2 * (#(tB + H) : ℝ) ≤ (#(tB + tB) : ℝ) + (#H : ℝ) := by
      exact_mod_cast (by omega : 2 * #(tB + H) ≤ #(tB + tB) + #H)
    have htB_real : (#tB : ℝ) ≤ (#(tB + H) : ℝ) := by exact_mod_cast htB_le_tBH
    linarith
  have htB_sub_H : tB ⊆ H := by
    by_contra hnsub
    rw [Finset.not_subset] at hnsub
    obtain ⟨x, hx_tB, hx_not_H⟩ := hnsub
    have hdisj : Disjoint H (x +ᵥ H) := by
      rw [Finset.disjoint_left]
      intro z hzH hzx
      obtain ⟨h, hhH, rfl⟩ := Finset.mem_vadd_finset.mp hzx
      apply hx_not_H
      rw [Finset.mem_addStabilizer_iff_mem_stabilizer htBB_ne] at hzH hhH ⊢
      have hsub := (AddAction.stabilizer (ZMod m) (tB + tB)).sub_mem hzH hhH
      simpa only [vadd_eq_add, add_sub_cancel_right] using hsub
    have hsub : H ∪ (x +ᵥ H) ⊆ tB + H := Finset.union_subset
      (fun h hh ↦ by simpa only [zero_add] using Finset.add_mem_add h0_tB hh)
      (fun z hz ↦ by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_vadd_finset.mp hz
        exact Finset.add_mem_add hx_tB hh)
    have h2H_le : 2 * #H ≤ #(tB + H) := by
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_vadd_finset] at hcard
      omega
    have h3H_le : 3 * (#H : ℝ) ≤ (#(tB + tB) : ℝ) := by
      exact_mod_cast (by omega : 3 * #H ≤ #(tB + tB))
    have htB_pos_real : (0 : ℝ) < (#tB : ℝ) := by exact_mod_cast htB_ne.card_pos
    have h32 : 3 * (1 - 32 * η ^ 2) * (#tB : ℝ) ≤ (1 + 32 * η ^ 2) * (#tB : ℝ) := by linarith
    have h32' := le_of_mul_le_mul_right h32 htB_pos_real
    norm_num at hη2_le; linarith
  have hH_le_tBB : #H ≤ #(tB + tB) :=
    Nat.le_of_dvd htBB_ne.card_pos (Finset.card_addStabilizer_dvd_card htBB_ne)
  set Q₀ : Finset ℤ := (Finset.Icc (0 : ℤ) m).filter fun x : ℤ ↦ (x : ZMod m) ∈ H
  set d : ℤ := ((m / #H : ℕ) : ℤ)
  have hd_pos : 0 < d := Finset.natCast_div_card_addStabilizer_pos hm_pos htBB_ne
  have hQ₀_prog : Q₀.IsIntArithProgWith d :=
    Finset.isIntArithProgWith_filter_Icc_mem_addStabilizer hm_pos htBB_ne
  have hQ₀_card : #Q₀ = #H + 1 := Finset.card_filter_Icc_mem_addStabilizer hm_pos htBB_ne
  have hB_sub_Q₀ : B ⊆ Q₀ := fun b hb ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hmin ▸ Finset.min'_le B b hb, hmax ▸ Finset.le_max' B b hb⟩,
      htB_sub_H (mem_projZMod_iff.mpr ⟨b, hb, rfl⟩)⟩
  have hQ₀_le_floor : #Q₀ ≤ Nat.floor ((1 + 32 * ε ^ ((1 : ℝ) / 4)) * (#A : ℝ)) := by
    refine Nat.le_floor ?_
    have h1 : (#Q₀ : ℝ) ≤ (#(tB + tB) : ℝ) + 1 := by
      exact_mod_cast (by omega : #Q₀ ≤ #(tB + tB) + 1)
    have htB_real : (#tB : ℝ) = (#A : ℝ) - 1 := by
      have h1' : (#tB : ℝ) + 1 = (#A : ℝ) := by exact_mod_cast (by omega : #tB + 1 = #A)
      linarith
    have h_alg : (1 + 32 * η ^ 2) * (#tB : ℝ) + 1 =
        (1 + 32 * η ^ 2) * (#A : ℝ) - 32 * η ^ 2 := by rw [htB_real]; ring
    have hη2_pos : 0 ≤ 32 * η ^ 2 := by positivity
    rw [← hpow2]; linarith only [h1, hclaimB, h_alg, hη2_pos]
  obtain ⟨Q, hQ₀Q, hQ_card, hQ_prog⟩ := hQ₀_prog.exists_superset_card_eq hQ₀_le_floor
  exact ⟨Q, d, hd_pos, hQ_prog, hQ_card, hB_sub_Q₀.trans hQ₀Q⟩

/-! ### 4. Lemma 12 -/

/-- Lemma 12 (, `main.tex:773-775`): given `B ⊆ Q` under Lemma 10's standing
hypotheses, there exists a translate `P = t +ᵥ Q` such that `#(A \ P) ≤ 16 * ε^(1/8) * #A`. -/
theorem lemma12_A_approx {A B Q : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : #A = #B) {m : ℕ} (hmin : B.min' hB = 0) (hmax : B.max' hB = (m : ℤ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ))
    (hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * #A)
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A)
    (hBQ : B ⊆ Q) :
    ∃ P : Finset ℤ, (∃ t : ℤ, P = t +ᵥ Q) ∧
      (#(A \ P) : ℝ) ≤ 16 * ε ^ ((1 : ℝ) / 8) * #A := by
  set η : ℝ := ε ^ ((1 : ℝ) / 8)
  obtain ⟨hη_pos, hη1, _, _⟩ := eta_pow_bounds hε_pos hε_le
  obtain ⟨hpow2, hpow4, hpow8⟩ := rpow_eighth_pows hε_pos
  have hB2 : 2 ≤ #B := hAB ▸ card_ge_two_of_rpow hε_pos hε_le hε_n
  have hm_pos : 0 < m := pos_of_min'_zero_max' hB2 hmin hmax
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA.card_pos
  have h20 : (2 : ℝ) ^ 20 ≤ η ^ 4 * (#A : ℝ) := by rw [hpow4]; exact hε_n
  have hη_prod_ge : (2 : ℝ) ^ 20 ≤ η * (#A : ℝ) := by
    have hη3 : η ^ 3 ≤ 1 := pow_le_one₀ hη_pos.le hη1
    have hη4_le1 : η ^ 4 ≤ η := by nlinarith
    exact h20.trans (mul_le_mul_of_nonneg_right hη4_le1 hA_pos.le)
  set k : ℕ := Nat.floor (η * (#A : ℝ))
  have hk_le : k ≤ #A := Nat.floor_le_of_le (by nlinarith)
  have hk_real_le : (k : ℝ) ≤ η * (#A : ℝ) := Nat.floor_le (by positivity)
  have hk_real_ge : 2⁻¹ * η * (#A : ℝ) ≤ (k : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (η * (#A : ℝ)); norm_num at hη_prod_ge; linarith
  have hk_pos : 0 < k := by
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < 2⁻¹ * η * (#A : ℝ)) hk_real_ge
  let e : Fin #A ≃o A := A.orderIsoOfFin rfl
  set X : Finset ℤ := (Finset.univ : Finset (Fin k)).image fun i : Fin k ↦
    (e (Fin.castLE hk_le i) : ℤ)
  have hXA : X ⊆ A := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e (Fin.castLE hk_le i)).2
  have hX_card : #X = k := by
    have hinj : Function.Injective fun i : Fin k ↦ (e (Fin.castLE hk_le i) : ℤ) := by
      intro i₁ i₂ h_eq
      have h2 := e.injective (Subtype.ext h_eq)
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hX_down : ∀ x ∈ X, ∀ a ∈ A, a ≤ x → a ∈ X := by
    intro x hx a ha hax
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    let j : Fin #A := e.symm ⟨a, ha⟩
    have hej : (e j : ℤ) = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
    have hle_fin : j ≤ Fin.castLE hk_le i :=
      e.le_iff_le.mp (show (e j : ℤ) ≤ (e (Fin.castLE hk_le i) : ℤ) from hej ▸ hax)
    have hj_lt : (j : ℕ) < k := lt_of_le_of_lt hle_fin i.isLt
    exact Finset.mem_image.mpr ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, by
      have hcast : Fin.castLE hk_le ⟨j.1, hj_lt⟩ = j := Fin.ext rfl
      rw [hcast, hej]⟩
  by_contra hcontra
  push Not at hcontra
  have hX_lower : ∀ x ∈ X,
      15 * η * (#A : ℝ) < (#((x +ᵥ B) \ (A ∪ ((m : ℤ) +ᵥ X))) : ℝ) := by
    intro x _
    have hinter_Q : (#((x +ᵥ Q) ∩ A) : ℝ) < (1 - 16 * η) * (#A : ℝ) := by
      have hreal_split : (#(A \ (x +ᵥ Q)) : ℝ) + (#(A ∩ (x +ᵥ Q)) : ℝ) = (#A : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_inter A (x +ᵥ Q)
      rw [Finset.inter_comm] at hreal_split
      linarith [hcontra (x +ᵥ Q) ⟨x, rfl⟩]
    have hinter_B : (#((x +ᵥ B) ∩ A) : ℝ) < (1 - 16 * η) * (#A : ℝ) := by
      have hsub : (x +ᵥ B) ∩ A ⊆ (x +ᵥ Q) ∩ A :=
        Finset.inter_subset_inter (Finset.vadd_finset_subset_vadd_finset hBQ) Finset.Subset.rfl
      exact lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) hinter_Q
    have hcover : x +ᵥ B ⊆ ((x +ᵥ B) \ (A ∪ ((m : ℤ) +ᵥ X))) ∪
        (((x +ᵥ B) ∩ A) ∪ ((m : ℤ) +ᵥ X)) := by
      intro y hy
      by_cases hyA : y ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyA⟩))
      · by_cases hyX : y ∈ (m : ℤ) +ᵥ X
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hyX)
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, ?_⟩)
          intro hyU
          rcases Finset.mem_union.mp hyU with h1 | h2 <;> [exact hyA h1; exact hyX h2]
    have hnat_cover : #B ≤ #((x +ᵥ B) \ (A ∪ ((m : ℤ) +ᵥ X))) + #((x +ᵥ B) ∩ A) + k := by
      have h1 := (Finset.card_le_card hcover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      rwa [Finset.card_vadd_finset x B, Finset.card_vadd_finset (m : ℤ) X, hX_card, ← add_assoc]
        at h1
    have hreal_cover : (#A : ℝ) ≤
        (#((x +ᵥ B) \ (A ∪ ((m : ℤ) +ᵥ X))) : ℝ) + (#((x +ᵥ B) ∩ A) : ℝ) + (k : ℝ) := by
      rw [hAB]; exact_mod_cast hnat_cover
    linarith
  have hmem_equiv : ∀ x ∈ X, ∀ b ∈ B,
      x + b ∉ A ∪ ((m : ℤ) +ᵥ A) ↔ x + b ∉ A ∪ ((m : ℤ) +ᵥ X) := by
    intro x hx b hb
    refine not_congr ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_union_left _ h1
      · obtain ⟨a, ha, ha_eq⟩ := Finset.mem_vadd_finset.mp h2
        have hb_le : b ≤ (m : ℤ) := hmax ▸ Finset.le_max' B b hb
        have hax : a ≤ x := by simp only [vadd_eq_add] at ha_eq; omega
        exact Finset.mem_union_right _
          (Finset.mem_vadd_finset.mpr ⟨a, hX_down x hx a ha hax, ha_eq⟩)
    · rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.vadd_finset_subset_vadd_finset hXA h2)
  have hsum_X :
      ∑ x ∈ X, #((x +ᵥ B) \ (A ∪ ((m : ℤ) +ᵥ X))) =
        ∑ b ∈ B, #((b +ᵥ X) \ (A ∪ ((m : ℤ) +ᵥ A))) := by
    have hlhs : ∀ x ∈ X,
        #((x +ᵥ B) \ (A ∪ ((m : ℤ) +ᵥ X))) =
          ∑ b ∈ B, if x + b ∉ A ∪ ((m : ℤ) +ᵥ A) then 1 else 0 := fun x hx ↦ by
      have hmap : (B.filter fun b ↦ x + b ∉ A ∪ ((m : ℤ) +ᵥ A)).image (x + ·) =
          (x +ᵥ B) \ (A ∪ ((m : ℤ) +ᵥ X)) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_vadd_finset, vadd_eq_add]
        constructor
        · rintro ⟨b, ⟨hb, hnot⟩, rfl⟩; exact ⟨⟨b, hb, rfl⟩, (hmem_equiv x hx b hb).mp hnot⟩
        · rintro ⟨⟨b, hb, rfl⟩, hnot⟩; exact ⟨b, ⟨hb, (hmem_equiv x hx b hb).mpr hnot⟩, rfl⟩
      rw [← hmap, Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h),
        Finset.card_filter]
    have hrhs : ∀ b ∈ B,
        #((b +ᵥ X) \ (A ∪ ((m : ℤ) +ᵥ A))) =
          ∑ x ∈ X, if x + b ∉ A ∪ ((m : ℤ) +ᵥ A) then 1 else 0 := fun b _ ↦ by
      have hmap : (X.filter fun x ↦ x + b ∉ A ∪ ((m : ℤ) +ᵥ A)).image (b + ·) =
          (b +ᵥ X) \ (A ∪ ((m : ℤ) +ᵥ A)) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_vadd_finset, vadd_eq_add]
        constructor
        · rintro ⟨x, ⟨hx, hnot⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [add_comm]⟩
        · rintro ⟨⟨x, hx, rfl⟩, hnot⟩; exact ⟨x, ⟨hx, by rwa [add_comm]⟩, rfl⟩
      rw [← hmap, Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h),
        Finset.card_filter]
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm, Finset.sum_congr rfl hrhs]
  have htight := lemma10_proj_lower hB hAB hmin hmax hε_pos hε_le hε_n h4
  have hb_upper : ∀ b ∈ B,
      (#((b +ᵥ X) \ (A ∪ ((m : ℤ) +ᵥ A))) : ℝ) ≤ (4 * η ^ 2 + η ^ 8) * (#A : ℝ) := by
    intro b hb
    have hsubX : (b +ᵥ X) \ (A ∪ ((m : ℤ) +ᵥ A)) ⊆ (b +ᵥ A) \ (A ∪ ((m : ℤ) +ᵥ A)) :=
      Finset.sdiff_subset_sdiff (Finset.vadd_finset_subset_vadd_finset hXA) Finset.Subset.rfl
    have hpair := card_add_pair_zero_ge A hm_pos
    have hpair_eq : A + ({0, (m : ℤ)} : Finset ℤ) = A ∪ ((m : ℤ) +ᵥ A) := by
      rw [add_pair_eq_union, zero_vadd]
    have hunion_eq :
        (A ∪ ((m : ℤ) +ᵥ A)) ∪ ((b +ᵥ A) \ (A ∪ ((m : ℤ) +ᵥ A))) =
          A + ({0, b, (m : ℤ)} : Finset ℤ) := by
      rw [add_triple_eq_union, hpair_eq]
      ext y; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have hnat : #A + #(projZMod m A) + #((b +ᵥ X) \ (A ∪ ((m : ℤ) +ᵥ A))) ≤
        #(A + ({0, b, (m : ℤ)} : Finset ℤ)) := by
      have h1 := Finset.card_le_card hsubX
      have h2 := Finset.card_union_of_disjoint (disjoint_sdiff_self_right :
        Disjoint (A ∪ ((m : ℤ) +ᵥ A)) ((b +ᵥ A) \ (A ∪ ((m : ℤ) +ᵥ A))))
      rw [hunion_eq] at h2; rw [hpair_eq] at hpair; omega
    have hreal : (#A : ℝ) + (#(projZMod m A) : ℝ) +
        (#((b +ᵥ X) \ (A ∪ ((m : ℤ) +ᵥ A))) : ℝ) ≤
        (#(A + ({0, b, (m : ℤ)} : Finset ℤ)) : ℝ) := by exact_mod_cast hnat
    have hup := card_add_triple_le_of_h4 hB hmin hmax h4 hb
    rw [← hpow2] at htight; rw [← hpow8] at hup; linarith
  have hX_ne : X.Nonempty := by rw [← Finset.card_pos, hX_card]; exact hk_pos
  have hsum_lower : (k : ℝ) * (15 * η * (#A : ℝ)) <
      ∑ x ∈ X, (#((x +ᵥ B) \ (A ∪ ((m : ℤ) +ᵥ X))) : ℝ) :=
    (Finset.sum_lt_sum_of_nonempty hX_ne hX_lower).trans_eq'
      (by rw [Finset.sum_const, nsmul_eq_mul, hX_card])
  have hsum_upper :
      ∑ b ∈ B, (#((b +ᵥ X) \ (A ∪ ((m : ℤ) +ᵥ A))) : ℝ) ≤
        (#A : ℝ) * ((4 * η ^ 2 + η ^ 8) * (#A : ℝ)) :=
    (Finset.sum_le_sum hb_upper).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hAB])
  have hsum_eq_real :
      ∑ x ∈ X, (#((x +ᵥ B) \ (A ∪ ((m : ℤ) +ᵥ X))) : ℝ) =
        ∑ b ∈ B, (#((b +ᵥ X) \ (A ∪ ((m : ℤ) +ᵥ A))) : ℝ) := by exact_mod_cast hsum_X
  have hη6_le1 : η ^ 6 ≤ 1 := pow_le_one₀ hη_pos.le hη1
  have hη8_le2 : η ^ 8 ≤ η ^ 2 := by nlinarith [sq_nonneg η]
  have hA2_pos : 0 < η ^ 2 * (#A : ℝ) ^ 2 := by positivity
  nlinarith

/-! ### 5. Theorem 8 -/

private lemma normalize_min_max_B {B : Finset ℤ} (hB : B.Nonempty) :
    let b₀ : ℤ := B.min' hB
    let B' : Finset ℤ := (-b₀) +ᵥ B
    let m : ℕ := (B.max' hB - b₀).toNat
    ∃ hB' : B'.Nonempty, #B' = #B ∧ B'.min' hB' = 0 ∧ B'.max' hB' = (m : ℤ) := by
  intro b₀ B' m
  have hb₀_le_b₁ : b₀ ≤ B.max' hB := Finset.min'_le B (B.max' hB) (Finset.max'_mem B hB)
  have hm_cast : (m : ℤ) = B.max' hB - b₀ := Int.toNat_of_nonneg (by omega)
  refine ⟨hB.vadd_finset, Finset.card_vadd_finset _ _, le_antisymm
    (Finset.min'_le B' 0 (Finset.mem_vadd_finset.mpr ⟨b₀, Finset.min'_mem B hB, by simp [b₀]⟩))
    (Finset.le_min' B' hB.vadd_finset 0 fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
      have hle := Finset.min'_le B b hb; simp only [vadd_eq_add]; omega),
    le_antisymm
    (Finset.max'_le B' hB.vadd_finset (m : ℤ) fun x hx ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hx
      have hle := Finset.le_max' B b hb; simp only [vadd_eq_add]; omega)
    (Finset.le_max' B' (m : ℤ) (Finset.mem_vadd_finset.mpr
      ⟨B.max' hB, Finset.max'_mem B hB, by simp only [vadd_eq_add]; omega⟩))⟩

private lemma h4_vadd_B {A B : Finset ℤ} {ε : ℝ}
    (h4 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A)
    (t : ℤ) :
    ∀ b₁ ∈ t +ᵥ B, ∀ b₂ ∈ t +ᵥ B, ∀ b₃ ∈ t +ᵥ B, ∀ b₄ ∈ t +ᵥ B,
      (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A := by
  intro b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄
  obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_vadd_finset.mp hb₁
  obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_vadd_finset.mp hb₂
  obtain ⟨c₃, hc₃, rfl⟩ := Finset.mem_vadd_finset.mp hb₃
  obtain ⟨c₄, hc₄, rfl⟩ := Finset.mem_vadd_finset.mp hb₄
  have hshift :
      A + ({t +ᵥ c₁, t +ᵥ c₂, t +ᵥ c₃, t +ᵥ c₄} : Finset ℤ) =
        t +ᵥ (A + ({c₁, c₂, c₃, c₄} : Finset ℤ)) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, Finset.mem_vadd_finset,
      vadd_eq_add]
    constructor
    · rintro ⟨a, ha, u, h | h | h | h, rfl⟩ <;>
        [exact ⟨a + c₁, ⟨a, ha, c₁, Or.inl rfl, rfl⟩, by rw [h]; ring⟩;
         exact ⟨a + c₂, ⟨a, ha, c₂, Or.inr (Or.inl rfl), rfl⟩, by rw [h]; ring⟩;
         exact ⟨a + c₃, ⟨a, ha, c₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩, by rw [h]; ring⟩;
         exact ⟨a + c₄, ⟨a, ha, c₄, Or.inr (Or.inr (Or.inr rfl)), rfl⟩, by rw [h]; ring⟩]
    · rintro ⟨y, ⟨a, ha, u, h | h | h | h, rfl⟩, rfl⟩ <;>
        [exact ⟨a, ha, t + c₁, Or.inl rfl, by rw [h]; ring⟩;
         exact ⟨a, ha, t + c₂, Or.inr (Or.inl rfl), by rw [h]; ring⟩;
         exact ⟨a, ha, t + c₃, Or.inr (Or.inr (Or.inl rfl)), by rw [h]; ring⟩;
         exact ⟨a, ha, t + c₄, Or.inr (Or.inr (Or.inr rfl)), by rw [h]; ring⟩]
  rw [hshift, Finset.card_vadd_finset]
  exact h4 c₁ hc₁ c₂ hc₂ c₃ hc₃ c₄ hc₄

/-- Theorem 8 (, `main.tex:331-337`): weak linear
stability for four translates in `ℤ`. For every `δ > 0`, there exists `ε > 0` such that any
nonempty finite subsets `A, B ⊆ ℤ` with `#A = #B` and `#(A + {b₁, b₂, b₃, b₄}) ≤ 2 #A - 1 + ε #A`
for all `b₁, b₂, b₃, b₄ ∈ B` admit arithmetic progressions `P, Q ⊆ ℤ` of common difference `d` and
cardinality `⌊(1 + δ) #A⌋` satisfying `#(A \ P) ≤ δ #A` and `B ⊆ Q`. -/
theorem weak_linear_stability_four_translates :
    ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ A B : Finset ℤ,
      A.Nonempty → B.Nonempty → #A = #B →
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, ∀ b₄ ∈ B,
        (#(A + ({b₁, b₂, b₃, b₄} : Finset ℤ)) : ℝ) ≤ 2 * #A - 1 + ε * #A) →
      ∃ P Q : Finset ℤ, ∃ d : ℤ,
        P.IsIntArithProgWith d ∧ Q.IsIntArithProgWith d ∧
        #P = Nat.floor ((1 + δ) * #A) ∧ #Q = Nat.floor ((1 + δ) * #A) ∧
        (#(A \ P) : ℝ) ≤ δ * #A ∧ B ⊆ Q := by
  intro δ hδ
  set δ' : ℝ := min δ ((2 : ℝ) ^ (-11 : ℤ))
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_le_2 : δ' ≤ (2 : ℝ) ^ (-11 : ℤ) := min_le_right _ _
  set ε : ℝ := (2 : ℝ) ^ (-40 : ℤ) * δ' ^ 8
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, fun A B hA hB hAB h4 ↦ ?_⟩
  set L : ℕ := Nat.floor ((1 + δ) * (#A : ℝ))
  by_cases hsmall : ε * (#A : ℝ) < 1
  · have h3 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B,
        #(A + ({b₁, b₂, b₃} : Finset ℤ)) ≤ #A + #B - 1 := fun b₁ hb₁ b₂ hb₂ b₃ hb₃ ↦ by
      have heq : ({b₁, b₂, b₃, b₃} : Finset ℤ) = {b₁, b₂, b₃} := by
        ext x; simp [Finset.mem_insert, Finset.mem_singleton]
      have hreal := heq ▸ h4 b₁ hb₁ b₂ hb₂ b₃ hb₃ b₃ hb₃
      have hA_pos : 1 ≤ #A := hA.card_pos
      have hcast : ((#A + #B - 1 : ℕ) : ℝ) = 2 * (#A : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, hAB]; ring
      have hlt' : #(A + ({b₁, b₂, b₃} : Finset ℤ)) < (#A + #B - 1) + 1 := by
        exact_mod_cast (by linarith :
          (#(A + ({b₁, b₂, b₃} : Finset ℤ)) : ℝ) < ((#A + #B - 1 : ℕ) : ℝ) + 1)
      omega
    obtain ⟨d, _, hAd, hBd⟩ := equality_four_translates hA hB hAB h3
    have hAL : #A ≤ L := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))
    have hBL : #B ≤ L := hAB ▸ hAL
    obtain ⟨P, hAP, hP_card, hPd⟩ := hAd.exists_superset_card_eq hAL
    obtain ⟨Q, hBQ, hQ_card, hQd⟩ := hBd.exists_superset_card_eq hBL
    refine ⟨P, Q, d, hPd, hQd, hP_card, hQ_card, ?_, hBQ⟩
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hAP, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hε_n1 : 1 ≤ ε * (#A : ℝ) := le_of_not_gt hsmall
    have hη_eq : ε ^ ((1 : ℝ) / 8) = (2 : ℝ) ^ (-5 : ℤ) * δ' := by
      have hbase_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-5 : ℤ) * δ' := by positivity
      have hpow : ((2 : ℝ) ^ (-5 : ℤ) * δ') ^ (8 : ℕ) = ε := by
        rw [mul_pow]; norm_num [ε]
      rw [← hpow, ← Real.rpow_natCast, ← Real.rpow_mul hbase_pos]; norm_num
    have hε_le : ε ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (-10 : ℤ) := by
      rw [hη_eq]; norm_num at hδ'_le_2 ⊢; linarith
    obtain ⟨hpow2, hpow4, hpow8⟩ := rpow_eighth_pows hε_pos
    have hε_n : (2 : ℝ) ^ 20 ≤ ε ^ ((1 : ℝ) / 2) * (#A : ℝ) := by
      have hhalf_le : ε ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (-40 : ℤ) := by
        rw [← hpow4]
        exact (pow_le_pow_left₀ (Real.rpow_pos_of_pos hε_pos _).le hε_le 4).trans_eq (by norm_num)
      have hε_eq_sq : ε = (ε ^ ((1 : ℝ) / 2)) ^ 2 :=
        hpow8.symm.trans ((by ring : (ε ^ ((1 : ℝ) / 8)) ^ 8 = ((ε ^ ((1 : ℝ) / 8)) ^ 4) ^ 2).trans
          (congrArg (· ^ 2) hpow4))
      have hhalf_pos : 0 < ε ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hε_pos _
      have hinv_ge : (2 : ℝ) ^ 40 ≤ (ε ^ ((1 : ℝ) / 2))⁻¹ :=
        (by norm_num : (2 : ℝ) ^ 40 = ((2 : ℝ) ^ (-40 : ℤ))⁻¹).trans_le
          (inv_anti₀ hhalf_pos hhalf_le)
      have hε_n1' : (ε ^ ((1 : ℝ) / 2))⁻¹ ≤ ε ^ ((1 : ℝ) / 2) * (#A : ℝ) := by
        have h1 : 1 ≤ ε ^ ((1 : ℝ) / 2) * (ε ^ ((1 : ℝ) / 2) * (#A : ℝ)) :=
          hε_n1.trans_eq ((congrArg (· * (#A : ℝ)) hε_eq_sq).trans (by ring))
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hhalf_pos.le)
        rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ hhalf_pos.ne', one_mul] at hmul
      exact (by norm_num : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 40).trans (hinv_ge.trans hε_n1')
    set b₀ : ℤ := B.min' hB
    set B' : Finset ℤ := (-b₀) +ᵥ B
    set m : ℕ := (B.max' hB - b₀).toNat
    obtain ⟨hB', hcardB', hmin', hmax'⟩ := normalize_min_max_B hB
    have hAB' : #A = #B' := hAB.trans hcardB'.symm
    have h4' := h4_vadd_B h4 (-b₀)
    obtain ⟨Q', d, _, hQ'd, hQ'_card, hB'Q'⟩ :=
      lemma11_Q_approx hB' hAB' hmin' hmax' hε_pos hε_le hε_n h4'
    obtain ⟨P₀, ⟨t, rfl⟩, hAP₀⟩ :=
      lemma12_A_approx hA hB' hAB' hmin' hmax' hε_pos hε_le hε_n h4' hB'Q'
    set Q₀ : Finset ℤ := b₀ +ᵥ Q'
    have hBQ₀ : B ⊆ Q₀ := fun b hb ↦ Finset.mem_vadd_finset.mpr
      ⟨-b₀ +ᵥ b, hB'Q' (Finset.mem_vadd_finset.mpr ⟨b, hb, rfl⟩),
        by simp only [vadd_eq_add]; ring⟩
    have hP₀d : (t +ᵥ Q').IsIntArithProgWith d :=
      (Finset.isIntArithProgWith_vadd_iff t d Q').mpr hQ'd
    have hQ₀d : Q₀.IsIntArithProgWith d :=
      (Finset.isIntArithProgWith_vadd_iff b₀ d Q').mpr hQ'd
    have hquart_le : 32 * ε ^ ((1 : ℝ) / 4) ≤ δ := by
      rw [← hpow2, hη_eq]
      have h1 : 32 * ((2 : ℝ) ^ (-5 : ℤ) * δ') ^ 2 = (1 / 32 : ℝ) * (δ' * δ') := by ring_nf
      have h2 : δ' * δ' ≤ δ' * 1 :=
        mul_le_mul_of_nonneg_left (hδ'_le_2.trans (by norm_num)) hδ'_pos.le
      rw [h1]; linarith only [h2, hδ'_le_δ, hδ'_pos]
    have hA_nn : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
    have hQ'_le_L : #Q' ≤ L := by
      rw [hQ'_card]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hA_nn)
    have hP₀_le_L : #(t +ᵥ Q') ≤ L := by rwa [Finset.card_vadd_finset]
    have hQ₀_le_L : #Q₀ ≤ L := by rwa [Finset.card_vadd_finset]
    obtain ⟨P, hP₀P, hP_card, hPd⟩ := hP₀d.exists_superset_card_eq hP₀_le_L
    obtain ⟨Q, hQ₀Q, hQ_card, hQd⟩ := hQ₀d.exists_superset_card_eq hQ₀_le_L
    refine ⟨P, Q, d, hPd, hQd, hP_card, hQ_card, ?_, hBQ₀.trans hQ₀Q⟩
    have hdiff_le : (#(A \ P) : ℝ) ≤ (#(A \ (t +ᵥ Q')) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hP₀P)
    have h16_le : 16 * ε ^ ((1 : ℝ) / 8) ≤ δ := by
      rw [hη_eq]
      have h1 : 16 * ((2 : ℝ) ^ (-5 : ℤ) * δ') = (1 / 2 : ℝ) * δ' := by ring_nf
      rw [h1]; linarith only [hδ'_pos, hδ'_le_δ]
    exact hdiff_le.trans (hAP₀.trans (mul_le_mul_of_nonneg_right h16_le hA_nn))

end Papers.arxiv_2204_09816
