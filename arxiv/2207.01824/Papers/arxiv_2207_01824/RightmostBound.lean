module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "Large $p$-core
   $p'$-partitions and walks on the additive residue graph", arXiv:2207.01824,
   https://arxiv.org/abs/2207.01824. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01824.AbacusSequence

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rightmost Abacus Extremality (Lemma 2.3)

This module formalizes Lemma 2.3 of Eoghan McDowell,
*Large $p$-core $p'$-partitions and walks on the additive residue graph* (`arXiv:2207.01824`):
any $p$-core $p'$-partition whose beads are not all rightmost in their rows is strictly smaller
than some rightmost $p$-core $p'$-partition, so any largest $p$-core $p'$-partition has all
beads rightmost in their rows.

## Main declarations

- `Papers.«arxiv-2207.01824».exists_rightmost_gt_of_not_isRightmost`: constructive strict
  improvement by rotating runners to place a maximal runner last and right-shifting each row.
- `Papers.«arxiv-2207.01824».isRightmost_of_isLargest`: maximality contrapositive (Lemma 2.3).

## Source correspondence

Source file: `p-core_pprime-partitions_arxiv2.tex`
(`arXiv:2207.01824v2`):

- `\label{lemma:rightmost}`: `exists_rightmost_gt_of_not_isRightmost`, `isRightmost_of_isLargest`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2207_01824

private theorem card_betaSet_eq_sum_beadMult {p n : ℕ} (hp : 1 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) :
    μ.betaSet.card = ∑ i ∈ Finset.Ico 1 p, beadMult p μ i := by
  rw [Nat.Partition.betaSet_def, YoungDiagram.card_betaSet, YoungDiagram.colLen_zero_ofPartition,
    card_parts_eq_sum_beadMult hp hcore]

private theorem gaps_before_row_bead_of_mono {p r c : ℕ} (hp : 2 ≤ p) {b : ℕ → ℕ}
    (hb : MonotoneOn b (Set.Ico 1 p)) (hc1 : 1 ≤ c) (hcp : c < p)
    (hmem : r * p + c ∈ abacusBetaSet p b) :
    #{x ∈ Finset.range (r * p + c) | x ∉ abacusBetaSet p b} =
      ∑ s ∈ Finset.range (r + 1), (p - #{j ∈ Finset.Ico 1 p | s < b j}) := by
  have hrc : r < b c := by
    obtain ⟨j, hj, k, hk, heq⟩ := mem_abacusBetaSet_iff.mp hmem
    obtain ⟨_, hjp⟩ := Finset.mem_Ico.mp hj
    have hmod := congrArg (· % p) heq
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcp,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjp] at hmod
    subst hmod
    have : r = k := by nlinarith
    rwa [this]
  have hrange_split : Finset.range (r * p + c) =
      ((Finset.range r).biUnion fun s ↦ (Finset.range p).image fun j ↦ s * p + j) ∪
        ((Finset.range c).image fun j ↦ r * p + j) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hx
      have hdiv : (x / p) * p + x % p = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x p
      have hmod_lt : x % p < p := Nat.mod_lt x (by omega)
      by_cases hxr : x / p < r
      · exact Or.inl ⟨x / p, hxr, x % p, hmod_lt, hdiv⟩
      · have hle_div : x / p ≤ r :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith))
        have hxeq : x / p = r := le_antisymm hle_div (not_lt.mp hxr)
        exact Or.inr ⟨x % p, by nlinarith, by rw [← hxeq, hdiv]⟩
    · rintro (⟨s, hs, j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · nlinarith
      · omega
  have hdisj : Disjoint
      ((Finset.range r).biUnion fun s ↦ (Finset.range p).image fun j ↦ s * p + j)
      ((Finset.range c).image fun j ↦ r * p + j) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx1 hx2
    obtain ⟨s, _, j₁, _, rfl⟩ := hx1
    obtain ⟨j₂, _, heq⟩ := hx2
    nlinarith
  have hpwd : ((Finset.range r : Set ℕ)).PairwiseDisjoint
      fun s ↦ (Finset.range p).image fun j ↦ s * p + j := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
    obtain ⟨j₁, _, rfl⟩ := hx1
    obtain ⟨j₂, _, heq⟩ := hx2
    have : s₁ = s₂ := by nlinarith
    exact hne this
  rw [hrange_split, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj), Finset.filter_biUnion,
    Finset.card_biUnion fun s₁ hs₁ s₂ hs₂ hne ↦
      Finset.disjoint_filter_filter (hpwd hs₁ hs₂ hne)]
  have hrow_prev : ∀ s < r,
      #{x ∈ (Finset.range p).image (fun j ↦ s * p + j) | x ∉ abacusBetaSet p b} =
        p - #{j ∈ Finset.Ico 1 p | s < b j} := by
    intro s _
    have hfilt : {x ∈ (Finset.range p).image (fun j ↦ s * p + j) | x ∉ abacusBetaSet p b} =
        ((Finset.range p).filter fun j ↦ s * p + j ∉ abacusBetaSet p b).image
          (fun j ↦ s * p + j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      aesop
    rw [hfilt, Finset.card_image_of_injective _ (fun a d had ↦ by omega)]
    have hsplit_p : #{j ∈ Finset.range p | s * p + j ∈ abacusBetaSet p b} +
        #{j ∈ Finset.range p | s * p + j ∉ abacusBetaSet p b} = (Finset.range p).card :=
      Finset.card_filter_add_card_filter_not (p := fun j ↦ s * p + j ∈ abacusBetaSet p b)
    have hbeads_s : {j ∈ Finset.range p | s * p + j ∈ abacusBetaSet p b} =
        {j ∈ Finset.Ico 1 p | s < b j} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, mem_abacusBetaSet_iff]
      constructor
      · rintro ⟨hjp, j', hj', k', hk', heq⟩
        obtain ⟨hj'1, hj'p⟩ := Finset.mem_Ico.mp hj'
        have hmod := congrArg (· % p) heq
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjp,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj'p] at hmod
        subst hmod
        have : s = k' := by nlinarith
        exact ⟨Finset.mem_Ico.mpr ⟨hj'1, hjp⟩, this ▸ hk'⟩
      · rintro ⟨hj_ico, hsb⟩
        obtain ⟨_, hjp⟩ := Finset.mem_Ico.mp hj_ico
        exact ⟨hjp, j, hj_ico, s, hsb, rfl⟩
    rw [Finset.card_range, hbeads_s] at hsplit_p
    omega
  have hrow_curr :
      #{x ∈ (Finset.range c).image (fun j ↦ r * p + j) | x ∉ abacusBetaSet p b} =
        p - #{j ∈ Finset.Ico 1 p | r < b j} := by
    have hmin_ne : ({j ∈ Finset.Ico 1 p | r < b j}).Nonempty :=
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc1, hcp⟩, hrc⟩⟩
    set c₀ := ({j ∈ Finset.Ico 1 p | r < b j}).min' hmin_ne
    have hc₀_mem : c₀ ∈ {j ∈ Finset.Ico 1 p | r < b j} := Finset.min'_mem _ hmin_ne
    obtain ⟨hc₀_ico, hrc₀⟩ := Finset.mem_filter.mp hc₀_mem
    obtain ⟨hc₀_1, hc₀_p⟩ := Finset.mem_Ico.mp hc₀_ico
    have hc₀_le_c : c₀ ≤ c :=
      Finset.min'_le _ c (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc1, hcp⟩, hrc⟩)
    have hbeads_r : {j ∈ Finset.Ico 1 p | r < b j} = Finset.Ico c₀ p := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨fun ⟨⟨hj1, hjp⟩, hrj⟩ ↦ ⟨?_, hjp⟩, fun ⟨hc₀j, hjp⟩ ↦ ⟨⟨by omega, hjp⟩, ?_⟩⟩
      · exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hjp⟩, hrj⟩)
      · exact hrc₀.trans_le (hb ⟨hc₀_1, hc₀_p⟩ ⟨by omega, hjp⟩ hc₀j)
    have hfilt : {x ∈ (Finset.range c).image (fun j ↦ r * p + j) | x ∉ abacusBetaSet p b} =
        (Finset.range c₀).image (fun j ↦ r * p + j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨j, hjc, rfl⟩, hnot⟩
        refine ⟨j, ?_, rfl⟩
        by_contra hge
        exact hnot (mem_abacusBetaSet_iff.mpr ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, r,
          hrc₀.trans_le (hb ⟨hc₀_1, hc₀_p⟩ ⟨by omega, by omega⟩ (by omega)), rfl⟩)
      · rintro ⟨j, hjc₀, rfl⟩
        refine ⟨⟨j, by omega, rfl⟩, ?_⟩
        rw [mem_abacusBetaSet_iff]
        rintro ⟨j', hj', k', hk', heq⟩
        obtain ⟨hj'1, hj'p⟩ := Finset.mem_Ico.mp hj'
        have hmod := congrArg (· % p) heq
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : j < p),
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj'p] at hmod
        subst hmod
        have hrk : r = k' := by nlinarith
        subst hrk
        have hj_mem : j ∈ {u ∈ Finset.Ico 1 p | r < b u} :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj'1, hj'p⟩, hk'⟩
        have hle := Finset.min'_le _ j hj_mem
        omega
    rw [hfilt, Finset.card_image_of_injective _ (fun a d had ↦ by omega), Finset.card_range,
      hbeads_r, Nat.card_Ico]
    omega
  rw [Finset.sum_range_succ, Finset.sum_congr rfl fun s hs ↦ hrow_prev s (Finset.mem_range.mp hs),
    hrow_curr]

private def rotColBeads (_p : ℕ) (c : ℕ → ℕ) (s t r : ℕ) : ℕ :=
  if r < s then c (r + t + 1) + 1 else c (r - s)

private def rotRowBeads (p : ℕ) (c : ℕ → ℕ) (s t k : ℕ) : ℕ :=
  #{r ∈ Finset.range p | k < rotColBeads p c s t r}

private def rotRightBeadMult (p M : ℕ) (c : ℕ → ℕ) (s t i : ℕ) : ℕ :=
  #{k ∈ Finset.range M | p - rotRowBeads p c s t k ≤ i}

private theorem rot_sum_rowBeads {p n M t : ℕ} (hp : 2 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) (htp : t < p)
    (ht_max : beadMult p μ t = M)
    (hc_le_M : ∀ r < p, beadMult p μ r ≤ M)
    (hc_lt_M : ∀ r, t < r → r < p → beadMult p μ r < M) :
    ∀ k < M,
      ∑ u ∈ Finset.range (k + 1), rotRowBeads p (beadMult p μ) (p - 1 - t) t u =
        (p - 1 - t) + 1 +
          ((∑ u ∈ Finset.range k, #{j ∈ Finset.range p | u < beadMult p μ j}) +
            #{j ∈ Finset.range t | k < beadMult p μ j}) := by
  intro k hk
  have hp1 : 1 ≤ p := by omega
  set c := beadMult p μ
  have ht_max' : c t = M := ht_max
  have hc_le_M' : ∀ r < p, c r ≤ M := hc_le_M
  have hc_lt_M' : ∀ r, t < r → r < p → c r < M := hc_lt_M
  have hc0 : c 0 = 0 := beadMult_zero_eq_zero hp1 hcore
  set s := p - 1 - t
  have hsp : s < p := by omega
  have hsplit_u : ∀ u : ℕ,
      rotRowBeads p c s t u =
        #{r ∈ Finset.range s | u < c (r + t + 1) + 1} +
          #{r ∈ Finset.Ioo s p | u < c (r - s)} := by
    intro u
    simp only [rotRowBeads]
    have hdecomp : Finset.range p = Finset.range s ∪ ({s} ∪ Finset.Ioo s p) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
      omega
    have hdisj1 : Disjoint (Finset.range s) ({s} ∪ Finset.Ioo s p) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_Ioo] at hr1 hr2
      omega
    have hdisj2 : Disjoint ({s} : Finset ℕ) (Finset.Ioo s p) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_singleton, Finset.mem_Ioo] at hr1 hr2
      omega
    rw [hdecomp, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj1), Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj2)]
    have hmid : #{r ∈ ({s} : Finset ℕ) | u < rotColBeads p c s t r} = 0 := by
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_singleton]
      rintro r rfl
      simp [rotColBeads, hc0]
    rw [hmid, zero_add]
    have hfilt1 : {r ∈ Finset.range s | u < rotColBeads p c s t r} =
        {r ∈ Finset.range s | u < c (r + t + 1) + 1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hrs, huc⟩
        simp only [rotColBeads, hrs, ↓reduceIte] at huc
        exact ⟨hrs, huc⟩
      · rintro ⟨hrs, huc⟩
        refine ⟨hrs, ?_⟩
        simp only [rotColBeads, hrs, ↓reduceIte]
        exact huc
    have hfilt2 : {r ∈ Finset.Ioo s p | u < rotColBeads p c s t r} =
        {r ∈ Finset.Ioo s p | u < c (r - s)} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Ioo]
      constructor
      · rintro ⟨⟨hsr, hrp⟩, huc⟩
        simp only [rotColBeads, show ¬(r < s) by omega, ↓reduceIte] at huc
        exact ⟨⟨hsr, hrp⟩, huc⟩
      · rintro ⟨⟨hsr, hrp⟩, huc⟩
        refine ⟨⟨hsr, hrp⟩, ?_⟩
        simp only [rotColBeads, show ¬(r < s) by omega, ↓reduceIte]
        exact huc
    rw [hfilt1, hfilt2]
  simp_rw [hsplit_u]
  rw [Finset.sum_add_distrib]
  have hleft_0 : #{r ∈ Finset.range s | 0 < c (r + t + 1) + 1} = s := by
    have : {r ∈ Finset.range s | 0 < c (r + t + 1) + 1} = Finset.range s := by
      ext r; simp
    rw [this, Finset.card_range]
  have hleft_succ : ∀ v : ℕ,
      #{r ∈ Finset.range s | v + 1 < c (r + t + 1) + 1} =
        #{j ∈ Finset.Ioo t p | v < c j} := by
    intro v
    refine Finset.card_bij (fun r _ ↦ r + t + 1) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo] at hr ⊢
      omega
    · intro _ _ _ _ h; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_range] at hj ⊢
      have hsub : j - t - 1 + t + 1 = j := by omega
      exact ⟨j - t - 1, ⟨by omega, by rw [hsub]; exact Nat.succ_lt_succ hj.2⟩, hsub⟩
  have hleft_sum : ∑ u ∈ Finset.range (k + 1), #{r ∈ Finset.range s | u < c (r + t + 1) + 1} =
      s + ∑ v ∈ Finset.range k, #{j ∈ Finset.Ioo t p | v < c j} := by
    rw [Finset.sum_range_succ', hleft_0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ hleft_succ v
  have hright_u : ∀ u ≤ k,
      #{r ∈ Finset.Ioo s p | u < c (r - s)} = #{j ∈ Finset.range t | u < c j} + 1 := by
    intro u huk
    have hbij : #{r ∈ Finset.Ioo s p | u < c (r - s)} =
        #{j ∈ Finset.Icc 1 t | u < c j} := by
      refine Finset.card_bij (fun r _ ↦ r - s) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hr ⊢
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        simp only [Finset.mem_filter, Finset.mem_Ioo] at hr₁ hr₂
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo] at hj ⊢
        have hsub : j + s - s = j := by omega
        exact ⟨j + s, ⟨by omega, by rw [hsub]; exact hj.2⟩, hsub⟩
    rw [hbij]
    have hsplit_t : {j ∈ Finset.Icc 1 t | u < c j} =
        {j ∈ Finset.range t | u < c j} ∪ {t} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_range,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hj1, hjt⟩, huc⟩
        rcases eq_or_lt_of_le hjt with hjt_eq | hlt
        · exact Or.inr hjt_eq
        · exact Or.inl ⟨hlt, huc⟩
      · rintro (⟨hjt, huc⟩ | hjt_eq)
        · have hj1 : 1 ≤ j := by
            by_contra h0
            have hj0 : j = 0 := by omega
            subst hj0
            rw [hc0] at huc
            omega
          exact ⟨⟨hj1, by omega⟩, huc⟩
        · have ht_ne0 : t ≠ 0 := by
            rintro rfl
            rw [hc0] at ht_max'
            omega
          rw [hjt_eq, ht_max']
          exact ⟨⟨by omega, le_refl t⟩, by omega⟩
    rw [hsplit_t, Finset.card_union_of_disjoint, Finset.card_singleton]
    rw [Finset.disjoint_singleton_right]
    simp
  have hright_sum : ∑ u ∈ Finset.range (k + 1), #{r ∈ Finset.Ioo s p | u < c (r - s)} =
      (k + 1) + ∑ u ∈ Finset.range (k + 1), #{j ∈ Finset.range t | u < c j} := by
    have : ∑ u ∈ Finset.range (k + 1), #{r ∈ Finset.Ioo s p | u < c (r - s)} =
        ∑ u ∈ Finset.range (k + 1), (#{j ∈ Finset.range t | u < c j} + 1) :=
      Finset.sum_congr rfl fun u hu ↦ hright_u u (by have := Finset.mem_range.mp hu; omega)
    rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      add_comm]
  rw [hleft_sum, hright_sum, Finset.sum_range_succ (f := fun u ↦ #{j ∈ Finset.range t | u < c j})]
  have hrange_split : ∀ v < k,
      #{j ∈ Finset.range p | v < c j} =
        #{j ∈ Finset.range t | v < c j} + 1 + #{j ∈ Finset.Ioo t p | v < c j} := by
    intro v hv
    have hdecomp : Finset.range p = Finset.range t ∪ ({t} ∪ Finset.Ioo t p) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
      omega
    have hd1 : Disjoint (Finset.range t) ({t} ∪ Finset.Ioo t p) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo] at h1 h2
      omega
    have hd2 : Disjoint ({t} : Finset ℕ) (Finset.Ioo t p) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_singleton, Finset.mem_Ioo] at h1 h2
      omega
    rw [hdecomp, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hd1), Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2)]
    have ht_in : #{j ∈ ({t} : Finset ℕ) | v < c j} = 1 := by
      have : {j ∈ ({t} : Finset ℕ) | v < c j} = {t} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        rw [h, ht_max']; omega
      rw [this, Finset.card_singleton]
    rw [ht_in]
    omega
  rw [Finset.sum_congr rfl fun v hv ↦ hrange_split v (Finset.mem_range.mp hv),
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]
  have _ := hc_le_M'
  have _ := hc_lt_M'
  ring

private theorem rot_part_mem {p n M t : ℕ} (hp : 2 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) (htp : t < p)
    (ht_max : beadMult p μ t = M)
    (hc_le_M : ∀ r < p, beadMult p μ r ≤ M)
    (hc_lt_M : ∀ r, t < r → r < p → beadMult p μ r < M) :
    ∀ k < M,
      ∑ u ∈ Finset.range (k + 1), (p - rotRowBeads p (beadMult p μ) (p - 1 - t) t u) ∈ μ.parts := by
  intro k hk
  have hp1 : 1 ≤ p := by omega
  have hp_pos : 0 < p := by omega
  set c := beadMult p μ
  have hc0 : c 0 = 0 := beadMult_zero_eq_zero hp1 hcore
  have hmem_t : k * p + t ∈ μ.betaSet := by
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      rw [hc0] at ht_max
      omega
    have htk : k < beadMult p μ t := by change k < c t; rw [ht_max]; exact hk
    exact (mem_betaSet_iff_of_isCore hp1 hcore).mpr
      ⟨t, Finset.mem_Ico.mpr ⟨ht1, htp⟩, k, htk, rfl⟩
  refine (mem_parts_iff_exists_betaSet μ).mpr ⟨k * p + t, hmem_t, ?_⟩
  have hsplit : Finset.range (k * p + t) =
      ((Finset.range k).biUnion fun u ↦ (Finset.range p).image fun j ↦ u * p + j) ∪
        ((Finset.range t).image fun j ↦ k * p + j) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hx
      have hdiv : (x / p) * p + x % p = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x p
      have hmod_lt : x % p < p := Nat.mod_lt x hp_pos
      by_cases hxk : x / p < k
      · exact Or.inl ⟨x / p, hxk, x % p, hmod_lt, hdiv⟩
      · have hle_div : x / p ≤ k :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp_pos).mpr (by nlinarith))
        have hxeq : x / p = k := le_antisymm hle_div (not_lt.mp hxk)
        exact Or.inr ⟨x % p, by nlinarith, by rw [← hxeq, hdiv]⟩
    · rintro (⟨u, hu, j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · have hmul : (u + 1) * p ≤ k * p := Nat.mul_le_mul_right p hu
        linarith
      · omega
  have hdisj : Disjoint
      ((Finset.range k).biUnion fun u ↦ (Finset.range p).image fun j ↦ u * p + j)
      ((Finset.range t).image fun j ↦ k * p + j) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx1 hx2
    obtain ⟨u, _, j₁, _, rfl⟩ := hx1
    obtain ⟨j₂, _, heq⟩ := hx2
    nlinarith
  have hpwd : ((Finset.range k : Set ℕ)).PairwiseDisjoint
      fun u ↦ (Finset.range p).image fun j ↦ u * p + j := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
    obtain ⟨j₁, _, rfl⟩ := hx1
    obtain ⟨j₂, _, heq⟩ := hx2
    have : u₁ = u₂ := by nlinarith
    exact hne this
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj), Finset.filter_biUnion,
    Finset.card_biUnion fun u₁ hu₁ u₂ hu₂ hne ↦
      Finset.disjoint_filter_filter (hpwd hu₁ hu₂ hne)]
  have hrow_u : ∀ u : ℕ,
      #{x ∈ (Finset.range p).image (fun j ↦ u * p + j) | x ∉ μ.betaSet} =
        p - #{j ∈ Finset.range p | u < c j} := by
    intro u
    have hfilt : {x ∈ (Finset.range p).image (fun j ↦ u * p + j) | x ∉ μ.betaSet} =
        ((Finset.range p).filter fun j ↦ u * p + j ∉ μ.betaSet).image (fun j ↦ u * p + j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      aesop
    rw [hfilt, Finset.card_image_of_injective _ (fun a d had ↦ by omega)]
    have hsplit_p : #{j ∈ Finset.range p | u * p + j ∈ μ.betaSet} +
        #{j ∈ Finset.range p | u * p + j ∉ μ.betaSet} = (Finset.range p).card :=
      Finset.card_filter_add_card_filter_not (p := fun j ↦ u * p + j ∈ μ.betaSet)
    have hbeads_u : {j ∈ Finset.range p | u * p + j ∈ μ.betaSet} =
        {j ∈ Finset.range p | u < c j} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, mem_betaSet_iff_of_isCore hp1 hcore,
        Finset.mem_Ico, c]
      constructor
      · rintro ⟨hjp, j', ⟨hj'1, hj'p⟩, k', hk', heq⟩
        have hmod := congrArg (· % p) heq
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjp,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj'p] at hmod
        subst hmod
        have : u = k' := by nlinarith
        exact ⟨hjp, this ▸ hk'⟩
      · rintro ⟨hjp, huc⟩
        have hj1 : 1 ≤ j := by
          by_contra h0
          have hj0 : j = 0 := by omega
          subst hj0
          have hc0' : beadMult p μ 0 = 0 := hc0
          rw [hc0'] at huc
          omega
        exact ⟨hjp, j, ⟨hj1, hjp⟩, u, huc, rfl⟩
    rw [Finset.card_range, hbeads_u] at hsplit_p
    omega
  have hrow_t :
      #{x ∈ (Finset.range t).image (fun j ↦ k * p + j) | x ∉ μ.betaSet} =
        t - #{j ∈ Finset.range t | k < c j} := by
    have hfilt : {x ∈ (Finset.range t).image (fun j ↦ k * p + j) | x ∉ μ.betaSet} =
        ((Finset.range t).filter fun j ↦ k * p + j ∉ μ.betaSet).image (fun j ↦ k * p + j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      aesop
    rw [hfilt, Finset.card_image_of_injective _ (fun a d had ↦ by omega)]
    have hsplit_t : #{j ∈ Finset.range t | k * p + j ∈ μ.betaSet} +
        #{j ∈ Finset.range t | k * p + j ∉ μ.betaSet} = (Finset.range t).card :=
      Finset.card_filter_add_card_filter_not (p := fun j ↦ k * p + j ∈ μ.betaSet)
    have hbeads_t : {j ∈ Finset.range t | k * p + j ∈ μ.betaSet} =
        {j ∈ Finset.range t | k < c j} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, mem_betaSet_iff_of_isCore hp1 hcore,
        Finset.mem_Ico, c]
      constructor
      · rintro ⟨hjt, j', ⟨hj'1, hj'p⟩, k', hk', heq⟩
        have hmod := congrArg (· % p) heq
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : j < p),
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj'p] at hmod
        subst hmod
        have : k = k' := by nlinarith
        exact ⟨hjt, this ▸ hk'⟩
      · rintro ⟨hjt, hkc⟩
        have hj1 : 1 ≤ j := by
          by_contra h0
          have hj0 : j = 0 := by omega
          subst hj0
          have hc0' : beadMult p μ 0 = 0 := hc0
          rw [hc0'] at hkc
          omega
        exact ⟨hjt, j, ⟨hj1, by omega⟩, k, hkc, rfl⟩
    rw [Finset.card_range, hbeads_t] at hsplit_t
    omega
  rw [Finset.sum_congr rfl fun u _ ↦ hrow_u u, hrow_t]
  have hsum1 : ∑ u ∈ Finset.range k, (p - #{j ∈ Finset.range p | u < c j}) =
      k * p - ∑ u ∈ Finset.range k, #{j ∈ Finset.range p | u < c j} := by
    have hle : ∀ u ∈ Finset.range k, #{j ∈ Finset.range p | u < c j} ≤ p := fun u _ ↦
      (Finset.card_filter_le _ _).trans (by simp)
    rw [Finset.sum_tsub_distrib _ hle, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsum2 : ∑ u ∈ Finset.range (k + 1), (p - rotRowBeads p c (p - 1 - t) t u) =
      (k + 1) * p - ∑ u ∈ Finset.range (k + 1), rotRowBeads p c (p - 1 - t) t u := by
    have hle : ∀ u ∈ Finset.range (k + 1), rotRowBeads p c (p - 1 - t) t u ≤ p := fun u _ ↦
      (Finset.card_filter_le _ _).trans (by simp)
    rw [Finset.sum_tsub_distrib _ hle, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hle_k : (∑ u ∈ Finset.range k, #{j ∈ Finset.range p | u < c j}) + k ≤ k * p := by
    have h1 :
        ∑ u ∈ Finset.range k, #{j ∈ Finset.range p | u < c j} ≤
          ∑ _ ∈ Finset.range k, (p - 1) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hsub : {j ∈ Finset.range p | u < c j} ⊆ (Finset.range p).erase 0 := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        simp only [Finset.mem_erase, Finset.mem_range]
        refine ⟨?_, hj.1⟩
        rintro rfl
        rw [hc0] at hj
        omega
      calc #{j ∈ Finset.range p | u < c j}
        _ ≤ ((Finset.range p).erase 0).card := Finset.card_le_card hsub
        _ = p - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp_pos), Finset.card_range]
    have h2 : ∑ _ ∈ Finset.range k, (p - 1) = k * (p - 1) := by simp
    have h3 : k * (p - 1) + k = k * p := by
      calc k * (p - 1) + k = k * ((p - 1) + 1) := by ring
        _ = k * p := by rw [Nat.sub_add_cancel hp1]
    omega
  have hle_t : #{j ∈ Finset.range t | k < c j} ≤ t :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hrb := rot_sum_rowBeads hp hcore htp ht_max hc_le_M hc_lt_M k hk
  have hkp : (k + 1) * p = k * p + p := Nat.succ_mul k p
  dsimp only [c] at *
  rw [hsum1, hsum2, hrb, hkp]
  have hbound_sub :
      p - 1 - t + 1 +
        ((∑ u ∈ Finset.range k, #{j ∈ Finset.range p | u < beadMult p μ j}) +
          #{j ∈ Finset.range t | k < beadMult p μ j}) ≤ k * p + p := by
    omega
  omega

/-- **Lemma 2.3 (constructive form)**: For `2 ≤ p`, any $p$-core $p'$-partition
`μ : Nat.Partition n` whose beads are not all rightmost in their rows is strictly smaller than some
rightmost $p$-core $p'$-partition. -/
theorem exists_rightmost_gt_of_not_isRightmost {p n : ℕ} (hp : 2 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) (hpprime : IsPPrimePartition p μ) (hnot : ¬ IsRightmostAbacus p μ) :
    ∃ (n' : ℕ) (μ' : Nat.Partition n'),
      IsPCorePPrime p μ' ∧ IsRightmostAbacus p μ' ∧ n < n' := by
  have hp1 : 1 ≤ p := by omega
  have hp_pos : 0 < p := by omega
  set c := beadMult p μ
  have hc0 : c 0 = 0 := beadMult_zero_eq_zero hp1 hcore
  have hrange_ne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp_pos⟩
  set M := (Finset.range p).sup' hrange_ne c
  have hmax_ne : ({r ∈ Finset.range p | c r = M}).Nonempty := by
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Finset.exists_mem_eq_sup' hrange_ne c
    exact ⟨t₀, Finset.mem_filter.mpr ⟨ht₀_mem, ht₀_eq.symm⟩⟩
  set t := ({r ∈ Finset.range p | c r = M}).max' hmax_ne
  have ht_mem : t ∈ {r ∈ Finset.range p | c r = M} := Finset.max'_mem _ hmax_ne
  obtain ⟨ht_range, ht_max⟩ := Finset.mem_filter.mp ht_mem
  have htp : t < p := Finset.mem_range.mp ht_range
  have hc_le_M : ∀ r < p, c r ≤ M := fun r hr ↦ Finset.le_sup' c (Finset.mem_range.mpr hr)
  have hc_lt_M_of_gt : ∀ r, t < r → r < p → c r < M := by
    intro r htr hrp
    have hle := hc_le_M r hrp
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hmem : r ∈ {r ∈ Finset.range p | c r = M} :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrp, heq⟩
    have := Finset.le_max' _ r hmem
    omega
  set s := p - 1 - t
  have hsp : s < p := by omega
  set cRot := rotColBeads p c s t
  have hcRot_last : cRot (p - 1) = M := by
    simp only [cRot, rotColBeads]
    split_ifs with hlt
    · omega
    · have heq : p - 1 - s = t := by omega
      rw [heq, ht_max]
  have hcRot_s : cRot s = 0 := by
    simp only [cRot, rotColBeads, lt_irrefl, ↓reduceIte, Nat.sub_self, hc0]
  have hcRot_le_M : ∀ r < p, cRot r ≤ M := by
    intro r hrp
    simp only [cRot, rotColBeads]
    split_ifs with hlt
    · have hltM := hc_lt_M_of_gt (r + t + 1) (by omega) (by omega)
      omega
    · exact hc_le_M (r - s) (by omega)
  set rowBeads := rotRowBeads p c s t
  have hrowBeads_bounds : ∀ k < M, 1 ≤ rowBeads k ∧ rowBeads k ≤ p - 1 := by
    intro k hk
    refine ⟨?_, ?_⟩
    · have hlast_lt : k < cRot (p - 1) := by rw [hcRot_last]; exact hk
      exact Finset.card_pos.mpr
        ⟨p - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlast_lt⟩⟩
    · have hsub : {r ∈ Finset.range p | k < cRot r} ⊆ (Finset.range p).erase s := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        simp only [Finset.mem_erase, Finset.mem_range]
        refine ⟨?_, hr.1⟩
        rintro rfl
        rw [hcRot_s] at hr
        omega
      calc rowBeads k
        _ ≤ ((Finset.range p).erase s).card := Finset.card_le_card hsub
        _ = p - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hsp), Finset.card_range]
  have hrowBeads_anti : Antitone rowBeads := by
    intro a b hab
    exact Finset.card_le_card fun r hr ↦ by
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, lt_of_le_of_lt hab hr.2⟩
  set b' := rotRightBeadMult p M c s t
  have hb'_mono : MonotoneOn b' (Set.Ico 1 p) := by
    intro i _ j _ hij
    exact Finset.card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.trans hij⟩
  have hb'_row_count : ∀ k < M, p - #{j ∈ Finset.Ico 1 p | k < b' j} = p - rowBeads k := by
    intro k hk
    obtain ⟨hrb1, hrbp⟩ := hrowBeads_bounds k hk
    have hset : {j ∈ Finset.Ico 1 p | k < b' j} = Finset.Ico (p - rowBeads k) p := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hj1, hjp⟩, hk_lt⟩
        refine ⟨?_, hjp⟩
        by_contra hlt
        have hsub : {u ∈ Finset.range M | p - rowBeads u ≤ j} ⊆ Finset.range k := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
          by_contra hku
          have hanti := hrowBeads_anti (Nat.not_lt.mp hku)
          omega
        have hle : b' j ≤ k := (Finset.card_le_card hsub).trans (by simp)
        omega
      · rintro ⟨hge, hjp⟩
        refine ⟨⟨by omega, hjp⟩, ?_⟩
        have hsub : Finset.range (k + 1) ⊆ {u ∈ Finset.range M | p - rowBeads u ≤ j} := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
          refine ⟨by omega, ?_⟩
          have hanti := hrowBeads_anti (by omega : u ≤ k)
          omega
        have hle : k + 1 ≤ b' j := (Finset.card_le_card hsub).trans_eq' (by simp)
        omega
    rw [hset, Nat.card_Ico]
    have hle : rowBeads k ≤ p := hrbp.trans (Nat.sub_le p 1)
    omega
  set μ' := (ofBeadMult p b').2
  have hcore' : μ'.IsCore p := isCore_ofBeadMult hp1 b'
  have hrm' : IsRightmostAbacus p μ' := by
    intro i hi j hj hij
    rw [beadMult_ofBeadMult (Finset.mem_Ico.mpr hi), beadMult_ofBeadMult (Finset.mem_Ico.mpr hj)]
    exact hb'_mono hi hj hij
  have hpprime' : IsPPrimePartition p μ' := by
    rw [isPPrimePartition_iff]
    intro a ha
    have hβ' : μ'.betaSet = abacusBetaSet p b' := by
      dsimp only [μ']
      rw [ofBeadMult_def, Nat.Partition.betaSet_def, YoungDiagram.ofPartition_toPartition,
        YoungDiagram.betaSet_ofBetaSet (fun _ hx ↦ pos_of_mem_abacusBetaSet hx)]
    obtain ⟨h, hh, rfl⟩ := (mem_parts_iff_exists_betaSet μ').mp ha
    rw [hβ'] at hh ⊢
    obtain ⟨col, hcol, k, hk, rfl⟩ := mem_abacusBetaSet_iff.mp hh
    obtain ⟨hcol1, hcolp⟩ := Finset.mem_Ico.mp hcol
    have hkM : k < M := by
      have hle : b' col ≤ M := (Finset.card_filter_le _ _).trans (by simp)
      exact hk.trans_le hle
    rw [gaps_before_row_bead_of_mono hp hb'_mono hcol1 hcolp hh]
    have hsum_rc :
        ∑ u ∈ Finset.range (k + 1), (p - #{j ∈ Finset.Ico 1 p | u < b' j}) =
          ∑ u ∈ Finset.range (k + 1), (p - rowBeads u) :=
      Finset.sum_congr rfl fun u hu ↦
        hb'_row_count u (by have := Finset.mem_range.mp hu; omega)
    rw [hsum_rc]
    exact hpprime _ (rot_part_mem hp hcore htp ht_max hc_le_M hc_lt_M_of_gt k hkM)
  have hM_pos : 0 < M := by
    by_contra hM0
    have hM_eq : M = 0 := by omega
    apply hnot
    intro i hi j hj hij
    have hci : beadMult p μ i ≤ 0 := hM_eq ▸ hc_le_M i hi.2
    have hcj : beadMult p μ j ≤ 0 := hM_eq ▸ hc_le_M j hj.2
    omega
  have hsum_b'_eq : ∑ i ∈ Finset.Ico 1 p, b' i = ∑ k ∈ Finset.range M, rowBeads k := by
    have h1 : ∑ i ∈ Finset.Ico 1 p, b' i =
        ∑ i ∈ Finset.Ico 1 p, ∑ k ∈ Finset.range M, (if p - rowBeads k ≤ i then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [b', rotRightBeadMult, rowBeads, Finset.card_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hrb1, hrbp⟩ := hrowBeads_bounds k (Finset.mem_range.mp hk)
    have hset : {i ∈ Finset.Ico 1 p | p - rowBeads k ≤ i} = Finset.Ico (p - rowBeads k) p := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [← Finset.card_filter, hset, Nat.card_Ico]
    omega
  have hsum_rowBeads_M : ∑ k ∈ Finset.range M, rowBeads k = μ.betaSet.card + s := by
    have h1 : ∑ k ∈ Finset.range M, rowBeads k =
        ∑ k ∈ Finset.range M, ∑ r ∈ Finset.range p, (if k < cRot r then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [rowBeads, rotRowBeads, cRot, Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have hcol : ∀ r ∈ Finset.range p,
        ∑ k ∈ Finset.range M, (if k < cRot r then 1 else 0) = cRot r := by
      intro r hr
      rw [← Finset.card_filter]
      have hset : {k ∈ Finset.range M | k < cRot r} = Finset.range (cRot r) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        have := hcRot_le_M r (Finset.mem_range.mp hr)
        omega
      rw [hset, Finset.card_range]
    rw [Finset.sum_congr rfl hcol]
    have hdecomp : Finset.range p = Finset.range s ∪ ({s} ∪ Finset.Ioo s p) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]
      omega
    have hd1 : Disjoint (Finset.range s) ({s} ∪ Finset.Ioo s p) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo] at h1 h2
      omega
    have hd2 : Disjoint ({s} : Finset ℕ) (Finset.Ioo s p) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      simp only [Finset.mem_singleton, Finset.mem_Ioo] at h1 h2
      omega
    rw [hdecomp, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    change (∑ x ∈ Finset.range s, cRot x) + (cRot s + ∑ x ∈ Finset.Ioo s p, cRot x) =
      μ.betaSet.card + s
    rw [hcRot_s, zero_add]
    have hs1 : ∑ r ∈ Finset.range s, cRot r = (∑ r ∈ Finset.range s, c (r + t + 1)) + s := by
      have : ∑ r ∈ Finset.range s, cRot r = ∑ r ∈ Finset.range s, (c (r + t + 1) + 1) :=
        Finset.sum_congr rfl fun r hr ↦ by simp [cRot, rotColBeads, Finset.mem_range.mp hr]
      rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hs2 : ∑ r ∈ Finset.Ioo s p, cRot r = ∑ i ∈ Finset.Icc 1 t, c i := by
      refine Finset.sum_bij (fun r _ ↦ r - s) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Ioo, Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Ioo] at hr₁ hr₂; omega
      · intro i hi; simp only [Finset.mem_Icc, Finset.mem_Ioo] at hi ⊢
        exact ⟨i + s, ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; simp only [Finset.mem_Ioo] at hr
        simp [cRot, rotColBeads, show ¬(r < s) by omega]
    have hs1' : ∑ r ∈ Finset.range s, c (r + t + 1) = ∑ i ∈ Finset.Ioo t p, c i := by
      refine Finset.sum_bij (fun r _ ↦ r + t + 1) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_range, Finset.mem_Ioo] at hr ⊢; omega
      · intro _ _ _ _ h; omega
      · intro i hi; simp only [Finset.mem_Ioo, Finset.mem_range] at hi ⊢
        exact ⟨i - t - 1, by omega, by omega⟩
      · intro _ _; rfl
    have hico_split : Finset.Ico 1 p = Finset.Icc 1 t ∪ Finset.Ioo t p := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo]
      omega
    have hico_disj : Disjoint (Finset.Icc 1 t) (Finset.Ioo t p) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioo] at h1 h2
      omega
    rw [hs1, hs1', hs2, card_betaSet_eq_sum_beadMult hp1 hcore, hico_split,
      Finset.sum_union hico_disj]
    simp only [c]
    omega
  set βRot : Finset ℕ := Finset.range s ∪ μ.betaSet.image (· + s)
  have hβRot_disj : Disjoint (Finset.range s) (μ.betaSet.image (· + s)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
    obtain ⟨h, _, rfl⟩ := hx2
    omega
  have hβRot_sum : ∑ x ∈ βRot, x =
      (∑ x ∈ Finset.range s, x) + (∑ h ∈ μ.betaSet, h) + μ.betaSet.card * s := by
    rw [Finset.sum_union hβRot_disj, Finset.sum_image (fun a _ d _ had ↦ by omega),
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, add_assoc]
  have hβ'_rows : abacusBetaSet p b' =
      (Finset.range M).biUnion fun k ↦
        (Finset.Ico (p - rowBeads k) p).image fun j ↦ k * p + j := by
    ext x
    simp only [mem_abacusBetaSet_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_Ico]
    constructor
    · rintro ⟨j, ⟨hj1, hjp⟩, k, hkb, rfl⟩
      have hkM : k < M := hkb.trans_le ((Finset.card_filter_le _ _).trans (by simp))
      have hge : p - rowBeads k ≤ j := by
        by_contra hlt
        have hsub : {u ∈ Finset.range M | p - rowBeads u ≤ j} ⊆ Finset.range k := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
          by_contra hku
          have := hrowBeads_anti (Nat.not_lt.mp hku)
          omega
        have : b' j ≤ k := (Finset.card_le_card hsub).trans (by simp)
        omega
      exact ⟨k, hkM, j, ⟨hge, hjp⟩, rfl⟩
    · rintro ⟨k, hkM, j, ⟨hge, hjp⟩, rfl⟩
      obtain ⟨hrb1, hrbp⟩ := hrowBeads_bounds k hkM
      refine ⟨j, ⟨by omega, hjp⟩, k, ?_, rfl⟩
      have hsub : Finset.range (k + 1) ⊆ {u ∈ Finset.range M | p - rowBeads u ≤ j} := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
        refine ⟨by omega, ?_⟩
        have := hrowBeads_anti (by omega : u ≤ k)
        omega
      have : k + 1 ≤ b' j := (Finset.card_le_card hsub).trans_eq' (by simp)
      omega
  have hβRot_rows : βRot =
      (Finset.range M).biUnion fun k ↦
        ({r ∈ Finset.range p | k < cRot r}).image fun r ↦ k * p + r := by
    have hc_le_M' : ∀ r < p, beadMult p μ r ≤ M := hc_le_M
    have hc_lt_M_of_gt' : ∀ r, t < r → r < p → beadMult p μ r < M := hc_lt_M_of_gt
    ext x
    simp only [βRot, Finset.mem_union, Finset.mem_range, Finset.mem_image,
      mem_betaSet_iff_of_isCore hp1 hcore, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro (hxs | ⟨h, ⟨i, ⟨hi1, hip⟩, k, hkc, rfl⟩, rfl⟩)
      · refine ⟨0, hM_pos, x, ⟨by omega, ?_⟩, by simp⟩
        simp [cRot, rotColBeads, hxs]
      · by_cases h_le : i ≤ t
        · refine ⟨k, hkc.trans_le (hc_le_M' i hip), i + s, ⟨by omega, ?_⟩, by ring⟩
          simp only [cRot, rotColBeads, show ¬(i + s < s) by omega, ↓reduceIte]
          have : i + s - s = i := by omega
          rwa [this]
        · refine ⟨k + 1, ?_, i - t - 1, ⟨by omega, ?_⟩, ?_⟩
          · have hltM := hc_lt_M_of_gt' i (by omega) hip
            omega
          · simp only [cRot, rotColBeads, show i - t - 1 < s by dsimp only [s]; omega, ↓reduceIte]
            have : i - t - 1 + t + 1 = i := by omega
            rw [this]
            dsimp only [c]
            omega
          · have : p + (i - t - 1) = i + s := by omega
            calc (k + 1) * p + (i - t - 1)
              _ = k * p + (p + (i - t - 1)) := by ring
              _ = k * p + (i + s) := by rw [this]
              _ = k * p + i + s := by ring
    · rintro ⟨k, hkM, r, ⟨hrp, hkc⟩, rfl⟩
      simp only [cRot, rotColBeads] at hkc
      dsimp only [c] at hkc
      split_ifs at hkc with hrs
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact Or.inl (by omega)
        · refine Or.inr ⟨(k - 1) * p + (r + t + 1),
            ⟨r + t + 1, ⟨by omega, by omega⟩, k - 1, by omega, rfl⟩, ?_⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkpos
          have : 1 + m - 1 = m := by omega
          rw [this]
          have : (1 + m) * p + r = m * p + (p + r) := by ring
          rw [this]
          omega
      · have hrs_ne : r ≠ s := by
          rintro rfl
          have hc0' : beadMult p μ 0 = 0 := hc0
          rw [Nat.sub_self, hc0'] at hkc
          omega
        refine Or.inr ⟨k * p + (r - s),
          ⟨r - s, ⟨by omega, by omega⟩, k, hkc, rfl⟩, ?_⟩
        have : r - s + s = r := Nat.sub_add_cancel (by omega)
        calc k * p + (r - s) + s = k * p + (r - s + s) := by ring
          _ = k * p + r := by rw [this]
  have hpwd1 : ((Finset.range M : Set ℕ)).PairwiseDisjoint
      fun k ↦ (Finset.Ico (p - rowBeads k) p).image fun j ↦ k * p + j := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_Ico] at hx1 hx2
    obtain ⟨j₁, ⟨_, hj₁p⟩, rfl⟩ := hx1
    obtain ⟨j₂, ⟨_, hj₂p⟩, heq⟩ := hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : (k₁ + 1) * p ≤ k₂ * p := Nat.mul_le_mul_right p hlt
      linarith
    · have hmul : (k₂ + 1) * p ≤ k₁ * p := Nat.mul_le_mul_right p hgt
      linarith
  have hpwd2 : ((Finset.range M : Set ℕ)).PairwiseDisjoint
      fun k ↦ ({r ∈ Finset.range p | k < cRot r}).image fun r ↦ k * p + r := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx1 hx2
    obtain ⟨r₁, _, rfl⟩ := hx1
    obtain ⟨r₂, _, heq⟩ := hx2
    have : k₁ = k₂ := by nlinarith
    exact hne this
  have hrow_sum_le : ∀ k < M,
      ∑ r ∈ {r ∈ Finset.range p | k < cRot r}, (k * p + r) ≤
        ∑ j ∈ Finset.Ico (p - rowBeads k) p, (k * p + j) := by
    intro k hk
    set S := {r ∈ Finset.range p | k < cRot r}
    set I := Finset.Ico (p - rowBeads k) p
    have hcard_eq : S.card = I.card := by
      have hle : rowBeads k ≤ p := (hrowBeads_bounds k hk).2.trans (Nat.sub_le p 1)
      dsimp only [rowBeads, rotRowBeads, cRot] at hle
      simp [I, S, rowBeads, rotRowBeads, cRot, Nat.card_Ico]
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      hcard_eq, add_le_add_iff_left]
    have hsplit_SI : (∑ r ∈ S, r) = (∑ r ∈ S \ I, r) + (∑ r ∈ S ∩ I, r) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S I), Finset.sdiff_union_inter]
    have hsplit_IS : (∑ j ∈ I, j) = (∑ j ∈ I \ S, j) + (∑ j ∈ I ∩ S, j) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I S), Finset.sdiff_union_inter]
    rw [hsplit_SI, hsplit_IS, Finset.inter_comm I S, add_le_add_iff_right]
    have hcard_sdiff : (S \ I).card = (I \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter S I
      have h2 := Finset.card_sdiff_add_card_inter I S
      rw [Finset.inter_comm I S] at h2
      omega
    calc ∑ r ∈ S \ I, r
      _ ≤ ∑ _ ∈ S \ I, (p - rowBeads k) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        simp only [Finset.mem_sdiff, S, I, Finset.mem_filter, Finset.mem_range,
          Finset.mem_Ico] at hr
        omega
      _ = (S \ I).card * (p - rowBeads k) := by simp
      _ = (I \ S).card * (p - rowBeads k) := by rw [hcard_sdiff]
      _ = ∑ _ ∈ I \ S, (p - rowBeads k) := by simp
      _ ≤ ∑ j ∈ I \ S, j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [Finset.mem_sdiff, I, Finset.mem_Ico] at hj
        exact hj.1.1
  have hex_strict_row : ∃ k < M,
      ∑ r ∈ {r ∈ Finset.range p | k < cRot r}, (k * p + r) <
        ∑ j ∈ Finset.Ico (p - rowBeads k) p, (k * p + j) := by
    by_contra hall
    push Not at hall
    have heq_rows : ∀ k < M, {r ∈ Finset.range p | k < cRot r} = Finset.Ico (p - rowBeads k) p := by
      intro k hk
      set S := {r ∈ Finset.range p | k < cRot r}
      set I := Finset.Ico (p - rowBeads k) p
      have hcard_eq : S.card = I.card := by
        have hle : rowBeads k ≤ p := (hrowBeads_bounds k hk).2.trans (Nat.sub_le p 1)
        dsimp only [rowBeads, rotRowBeads, cRot] at hle
        simp [I, S, rowBeads, rotRowBeads, cRot, Nat.card_Ico]
        omega
      have hsum_eq : ∑ r ∈ S, r = ∑ j ∈ I, j := by
        have hle1 := hrow_sum_le k hk
        have hle2 := hall k hk
        have heq_add : ∑ r ∈ S, (k * p + r) = ∑ j ∈ I, (k * p + j) := le_antisymm hle1 hle2
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          hcard_eq] at heq_add
        omega
      have hsplit_SI : (∑ r ∈ S, r) = (∑ r ∈ S \ I, r) + (∑ r ∈ S ∩ I, r) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S I), Finset.sdiff_union_inter]
      have hsplit_IS : (∑ j ∈ I, j) = (∑ j ∈ I \ S, j) + (∑ j ∈ I ∩ S, j) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I S), Finset.sdiff_union_inter]
      have hcard_sdiff : (S \ I).card = (I \ S).card := by
        have h1 := Finset.card_sdiff_add_card_inter S I
        have h2 := Finset.card_sdiff_add_card_inter I S
        rw [Finset.inter_comm I S] at h2
        omega
      have hsdiff_empty : S \ I = ∅ := by
        by_contra hne
        obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hr₀' := hr₀
        simp only [Finset.mem_sdiff, S, I, Finset.mem_filter, Finset.mem_range,
          Finset.mem_Ico] at hr₀'
        have hlt_left : ∑ r ∈ S \ I, r < (S \ I).card * (p - rowBeads k) := by
          calc ∑ r ∈ S \ I, r
            _ < ∑ _ ∈ S \ I, (p - rowBeads k) := by
              refine Finset.sum_lt_sum ?_ ⟨r₀, hr₀, by omega⟩
              intro r hr
              simp only [Finset.mem_sdiff, S, I, Finset.mem_filter, Finset.mem_range,
                Finset.mem_Ico] at hr
              omega
            _ = (S \ I).card * (p - rowBeads k) := by simp
        have hge_right : (I \ S).card * (p - rowBeads k) ≤ ∑ j ∈ I \ S, j := by
          calc (I \ S).card * (p - rowBeads k)
            _ = ∑ _ ∈ I \ S, (p - rowBeads k) := by simp
            _ ≤ ∑ j ∈ I \ S, j := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              simp only [Finset.mem_sdiff, I, Finset.mem_Ico] at hj
              exact hj.1.1
        rw [hcard_sdiff] at hlt_left
        have hinter_eq : ∑ r ∈ S ∩ I, r = ∑ j ∈ I ∩ S, j := by
          rw [Finset.inter_comm]
        linarith
      have his_empty : I \ S = ∅ :=
        Finset.card_eq_zero.mp (by rw [← hcard_sdiff, Finset.card_eq_zero.mpr hsdiff_empty])
      ext x
      have hx1 : x ∈ S → x ∈ I := fun hx ↦ by
        by_contra hni
        have : x ∈ S \ I := Finset.mem_sdiff.mpr ⟨hx, hni⟩
        rw [hsdiff_empty] at this
        exact Finset.notMem_empty x this
      have hx2 : x ∈ I → x ∈ S := fun hx ↦ by
        by_contra hns
        have : x ∈ I \ S := Finset.mem_sdiff.mpr ⟨hx, hns⟩
        rw [his_empty] at this
        exact Finset.notMem_empty x this
      exact ⟨hx1, hx2⟩
    have hcRot_mono : MonotoneOn cRot (Set.Ico 0 p) := by
      intro r₁ hr₁ r₂ hr₂ hr12
      by_contra hlt
      have hgt : cRot r₂ < cRot r₁ := Nat.lt_of_not_ge hlt
      have hkM : cRot r₂ < M := hgt.trans_le (hcRot_le_M r₁ hr₁.2)
      have hr₁_mem : r₁ ∈ {r ∈ Finset.range p | cRot r₂ < cRot r} :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₁.2, hgt⟩
      rw [heq_rows (cRot r₂) hkM, Finset.mem_Ico] at hr₁_mem
      have hr₂_mem : r₂ ∈ Finset.Ico (p - rowBeads (cRot r₂)) p :=
        Finset.mem_Ico.mpr ⟨hr₁_mem.1.trans hr12, hr₂.2⟩
      rw [← heq_rows (cRot r₂) hkM, Finset.mem_filter] at hr₂_mem
      exact lt_irrefl _ hr₂_mem.2
    have hs_zero : s = 0 := by
      by_contra hs_ne
      have hle : cRot 0 ≤ cRot s :=
        hcRot_mono ⟨Nat.zero_le 0, hp_pos⟩ ⟨Nat.zero_le s, hsp⟩ (Nat.zero_le s)
      rw [hcRot_s] at hle
      simp only [cRot, rotColBeads, show 0 < s by omega, ↓reduceIte] at hle
      omega
    apply hnot
    intro i hi j hj hij
    have hle := hcRot_mono ⟨Nat.zero_le i, hi.2⟩ ⟨Nat.zero_le j, hj.2⟩ hij
    simp only [cRot, rotColBeads, show ¬(i < s) by omega,
      show ¬(j < s) by omega, ↓reduceIte] at hle
    have hsubi : i - s = i := by omega
    have hsubj : j - s = j := by omega
    rw [hsubi, hsubj] at hle
    exact hle
  have hsum_strict : ∑ x ∈ βRot, x < ∑ x ∈ abacusBetaSet p b', x := by
    rw [hβRot_rows, hβ'_rows, Finset.sum_biUnion hpwd2, Finset.sum_biUnion hpwd1]
    simp_rw [Finset.sum_image (fun _ _ _ _ had ↦ Nat.add_left_cancel had)]
    obtain ⟨k₀, hk₀M, hk₀_lt⟩ := hex_strict_row
    exact Finset.sum_lt_sum (fun k hk ↦ hrow_sum_le k (Finset.mem_range.mp hk))
      ⟨k₀, Finset.mem_range.mpr hk₀M, hk₀_lt⟩
  have hβ_sum_μ : n + μ.parts.card.choose 2 = ∑ h ∈ μ.betaSet, h := by
    have h := YoungDiagram.card_add_choose_two_betaSet (YoungDiagram.ofPartition μ)
    rw [YoungDiagram.card_ofPartition, YoungDiagram.card_betaSet,
      YoungDiagram.colLen_zero_ofPartition] at h
    exact h
  have hβ_sum_μ' : (ofBeadMult p b').1 + μ'.parts.card.choose 2 = ∑ h ∈ μ'.betaSet, h := by
    have h := YoungDiagram.card_add_choose_two_betaSet (YoungDiagram.ofPartition μ')
    rw [YoungDiagram.card_ofPartition, YoungDiagram.card_betaSet,
      YoungDiagram.colLen_zero_ofPartition] at h
    exact h
  have hβ'_set : μ'.betaSet = abacusBetaSet p b' := by
    dsimp only [μ']
    rw [ofBeadMult_def, Nat.Partition.betaSet_def, YoungDiagram.ofPartition_toPartition,
      YoungDiagram.betaSet_ofBetaSet (fun _ hx ↦ pos_of_mem_abacusBetaSet hx)]
  have hcard_μ' : μ'.parts.card = μ.parts.card + s := by
    rw [card_parts_eq_sum_beadMult hp1 hcore',
      Finset.sum_congr rfl fun i hi ↦ beadMult_ofBeadMult hi b',
      hsum_b'_eq, hsum_rowBeads_M, Nat.Partition.betaSet_def, YoungDiagram.card_betaSet,
      YoungDiagram.colLen_zero_ofPartition]
  have hrange_sum : 2 * ∑ x ∈ Finset.range s, x = s * (s - 1) := by
    have := Finset.sum_range_id_mul_two s
    omega
  have hchoose_id : Nat.choose (μ.parts.card + s) 2 =
      Nat.choose μ.parts.card 2 + Nat.choose s 2 + μ.parts.card * s := by
    have h1 :
        2 * Nat.choose (μ.parts.card + s) 2 =
          (μ.parts.card + s) * (μ.parts.card + s - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have h2 : 2 * Nat.choose μ.parts.card 2 = μ.parts.card * (μ.parts.card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have h3 : 2 * Nat.choose s 2 = s * (s - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have hquad : ∀ a b : ℕ, (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
      intro a b
      cases a <;> cases b <;> simp
      ring
    have h2eq : 2 * Nat.choose (μ.parts.card + s) 2 =
        2 * (Nat.choose μ.parts.card 2 + Nat.choose s 2 + μ.parts.card * s) := by
      linarith [h1, h2, h3, hquad μ.parts.card s]
    omega
  have h2_choose_s : 2 * Nat.choose s 2 = s * (s - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd
  have hsum_s_eq : ∑ x ∈ Finset.range s, x = Nat.choose s 2 := by omega
  have hbeta_card : μ.betaSet.card = μ.parts.card := by
    rw [Nat.Partition.betaSet_def, YoungDiagram.card_betaSet,
      YoungDiagram.colLen_zero_ofPartition]
  have hμ_eq : n + μ.parts.card.choose 2 = ∑ h ∈ μ.betaSet, h := hβ_sum_μ
  have hμ'_eq : (ofBeadMult p b').1 + μ'.parts.card.choose 2 = ∑ h ∈ μ'.betaSet, h := hβ_sum_μ'
  rw [hcard_μ', hchoose_id] at hμ'_eq
  refine ⟨(ofBeadMult p b').1, μ', ⟨hcore', hpprime'⟩, hrm', ?_⟩
  rw [← hβ'_set] at hsum_strict
  rw [hβRot_sum, hsum_s_eq, hbeta_card] at hsum_strict
  omega

/-- **Lemma 2.3 (maximality contrapositive)**: For `2 ≤ p`, if `μ : Nat.Partition n` is a largest
$p$-core $p'$-partition (no $p$-core $p'$-partition has strictly larger size), then all beads of `μ`
are rightmost in their rows. -/
theorem isRightmost_of_isLargest {p n : ℕ} (hp : 2 ≤ p) {μ : Nat.Partition n}
    (hcore : μ.IsCore p) (hpprime : IsPPrimePartition p μ)
    (hlargest : ∀ (n' : ℕ) (μ' : Nat.Partition n'), IsPCorePPrime p μ' → n' ≤ n) :
    IsRightmostAbacus p μ := by
  by_contra hnot
  obtain ⟨n', μ', hpcore', _, hlt⟩ := exists_rightmost_gt_of_not_isRightmost hp hcore hpprime hnot
  have hle := hlargest n' μ' hpcore'
  omega

end Papers.arxiv_2207_01824
