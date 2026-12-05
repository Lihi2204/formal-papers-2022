module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntervalPeeling
public import Papers.arxiv_2210_09899.Similarity
import Mathlib.Combinatorics.Pigeonhole

/-!
# Normalized Ranked Path Decompositions and Isomorphic Bag Blocks

This module formalizes Sections 4.1 and 4.2 of Michael Lampis, *First Order Logic on Pathwidth
Revisited Again* (`arXiv:2210.09899`, `fopathwidth.tex:843–1152`):

* Ranked path decompositions (, `fopathwidth.tex:858–862`), bag-occurrence
  intervals, separator and degree bounds, and normalized ranked path decompositions
  (, `fopathwidth.tex:864–957`).
* Bag blocks `ℬ(s, t)`, canonical rank-matching maps, block isomorphism (,
  `fopathwidth.tex:968–995`), and the length-`L` block-isomorphism relation `≈_L`
  (`fopathwidth.tex:997–1000`).
* Equivalence relation structure and the `2 ^ ((L + 1)(p ^ 2 + 2p + kp))` upper bound on the
  number of `≈_L`-equivalence classes (Lemma, `fopathwidth.tex:1014–1065`).
* Pigeonhole existence of a pair of disjoint isomorphic `L`-blocks (,
  `fopathwidth.tex:1071–1084`) and of `q + 1` pairwise separated isomorphic `R`-blocks
  (, `fopathwidth.tex:1090–1105`).
* Approximation of non-terminal-internal graph distance by bag-index distance when non-terminals
  appear in at most `Δ` bags (, `fopathwidth.tex:1124–1152`).
-/

public section

namespace Papers.arxiv_2210_09899

open PaperLib

/-! ### Section 4.1: Ranked and normalized path decompositions (`fopathwidth.tex:856–957`) -/

section RankedPathDecomp

variable {V : Type*}

/-- **Definition (, `fopathwidth.tex:858–862`)**: A *ranked path decomposition*
of `G` with rank bound `p` is a path decomposition `X : Fin ℓ → Set V` together with a ranking
`ρ : V → Fin p` such that no bag contains two distinct vertices of the same rank. -/
structure IsRankedPathDecomp (G : _root_.SimpleGraph V) {ℓ p : ℕ}
    (X : Fin ℓ → Set V) (ρ : V → Fin p) : Prop where
  /-- `X` is a path decomposition of `G`. -/
  isPathDecomp : G.IsPathDecomposition X
  /-- No bag contains two distinct vertices with equal rank. -/
  bag_injOn : ∀ j : Fin ℓ, (X j).InjOn ρ

/-- Every bag of a ranked path decomposition with `ρ : V → Fin p` is finite of cardinality at
most `p`. -/
theorem IsRankedPathDecomp.finite_and_ncard_le {G : _root_.SimpleGraph V} {ℓ p : ℕ}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (h : IsRankedPathDecomp G X ρ) (j : Fin ℓ) :
    (X j).Finite ∧ (X j).ncard ≤ p := by
  have hfin : (X j).Finite := Set.Finite.of_finite_image (Set.toFinite (ρ '' X j)) (h.bag_injOn j)
  refine ⟨hfin, ?_⟩
  classical
  have himg : (hfin.toFinset.image ρ).card = hfin.toFinset.card :=
    Finset.card_image_of_injOn fun a ha b hb heq ↦
      h.bag_injOn j (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) heq
  rw [Set.ncard_eq_toFinset_card (X j) hfin, ← himg]
  exact (Finset.card_le_univ _).trans (by simp)

/-- Number of bags in `X : Fin ℓ → Set V` containing a vertex `v`. -/
@[expose]
noncomputable def bagCount {ℓ : ℕ} (X : Fin ℓ → Set V) (v : V) : ℕ :=
  {j : Fin ℓ | v ∈ X j}.ncard

/-- Cardinality characterization of `bagCount X v`. -/
theorem bagCount_eq_ncard {ℓ : ℕ} (X : Fin ℓ → Set V) (v : V) :
    bagCount X v = {j : Fin ℓ | v ∈ X j}.ncard := rfl

/-- If `v ∈ X a` and `v ∈ X b` with `a ≤ b` in a path decomposition, then `v` appears in at least
`b - a + 1` bags. -/
theorem span_le_bagCount {G : _root_.SimpleGraph V} {ℓ : ℕ} {X : Fin ℓ → Set V}
    (hPD : G.IsPathDecomposition X) {v : V} {a b : Fin ℓ} (hab : a ≤ b)
    (ha : v ∈ X a) (hb : v ∈ X b) : b.val - a.val + 1 ≤ bagCount X v := by
  classical
  let S : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ a ≤ j ∧ j ≤ b
  have hsub : (S : Set (Fin ℓ)) ⊆ {j : Fin ℓ | v ∈ X j} := by
    intro j hj
    have ⟨haj, hjb⟩ := (Finset.mem_filter.mp hj).2
    exact hPD.inter_subset_of_le haj hjb ⟨ha, hb⟩
  have hcard : S.card = b.val - a.val + 1 := by
    have himg : S.image Fin.val = Finset.Icc a.val b.val := by
      ext x
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Icc, Fin.le_def]
      exact ⟨fun ⟨j, hj, hxj⟩ ↦ hxj ▸ hj, fun hx ↦ ⟨⟨x, by have := b.isLt; omega⟩, hx, rfl⟩⟩
    rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Nat.card_Icc]
    have : a.val ≤ b.val := hab
    omega
  calc b.val - a.val + 1 = S.card := hcard.symm
    _ = (S : Set (Fin ℓ)).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ bagCount X v := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Separator property of a single bag `X s`: if `u` hits a bag `< s` with `u ∉ X s`, then `u`
belongs to no bag `≥ s`. -/
theorem notMem_of_lt_of_notMem {G : _root_.SimpleGraph V} {ℓ : ℕ} {X : Fin ℓ → Set V}
    (hPD : G.IsPathDecomposition X) {u : V} {a s j : Fin ℓ}
    (has : a < s) (hu_a : u ∈ X a) (hu_s : u ∉ X s) (hsj : s ≤ j) : u ∉ X j :=
  fun hu_j ↦ hu_s (hPD.inter_subset_of_le has.le hsj ⟨hu_a, hu_j⟩)

/-- Symmetric separator property: if `u` hits a bag `> s` with `u ∉ X s`, then `u` belongs to no
bag `≤ s`. -/
theorem notMem_of_gt_of_notMem {G : _root_.SimpleGraph V} {ℓ : ℕ} {X : Fin ℓ → Set V}
    (hPD : G.IsPathDecomposition X) {u : V} {a s j : Fin ℓ}
    (hsa : s < a) (hu_a : u ∈ X a) (hu_s : u ∉ X s) (hjs : j ≤ s) : u ∉ X j :=
  fun hu_j ↦ hu_s (hPD.inter_subset_of_le hjs hsa.le ⟨hu_j, hu_a⟩)

/-- Two vertices separated by a bag `X s` cannot be adjacent in `G`. -/
theorem not_adj_of_separated_by_bag {G : _root_.SimpleGraph V} {ℓ : ℕ} {X : Fin ℓ → Set V}
    (hPD : G.IsPathDecomposition X) {u w : V} {a s b : Fin ℓ}
    (has : a < s) (hsb : s < b) (hua : u ∈ X a) (hus : u ∉ X s)
    (hwb : w ∈ X b) (hws : w ∉ X s) : ¬ G.Adj u w := by
  intro hadj
  obtain ⟨j, huj, hwj⟩ := hPD.exists_bag_of_adj hadj
  rcases le_or_gt s j with hsj | hjs
  · exact notMem_of_lt_of_notMem hPD has hua hus hsj huj
  · exact notMem_of_gt_of_notMem hPD hsb hwb hws hjs.le hwj

/-- If adjacent vertices `u, w` both appear in bags within `[s, t]`, they share a common bag
within `[s, t]`. -/
theorem exists_common_bag_in_Icc {G : _root_.SimpleGraph V} {ℓ : ℕ} {X : Fin ℓ → Set V}
    (hPD : G.IsPathDecomposition X) {s t : ℕ} {u w : V} {a b : Fin ℓ}
    (ha : s ≤ a.val ∧ a.val ≤ t) (hb : s ≤ b.val ∧ b.val ≤ t)
    (hua : u ∈ X a) (hwb : w ∈ X b) (hadj : G.Adj u w) :
    ∃ c : Fin ℓ, s ≤ c.val ∧ c.val ≤ t ∧ u ∈ X c ∧ w ∈ X c := by
  obtain ⟨j, huj, hwj⟩ := hPD.exists_bag_of_adj hadj
  by_cases hjs : j.val < s
  · rcases le_total a b with hab | hba
    · exact ⟨a, ha.1, ha.2, hua,
        hPD.inter_subset_of_le (Fin.le_def.mpr (by simp; omega)) hab ⟨hwj, hwb⟩⟩
    · exact ⟨b, hb.1, hb.2,
        hPD.inter_subset_of_le (Fin.le_def.mpr (by simp; omega)) hba ⟨huj, hua⟩, hwb⟩
  · by_cases hjt : j.val ≤ t
    · exact ⟨j, by omega, hjt, huj, hwj⟩
    · rcases le_total a b with hab | hba
      · exact ⟨b, hb.1, hb.2,
          hPD.inter_subset_of_le hab (Fin.le_def.mpr (by simp; omega)) ⟨hua, huj⟩, hwb⟩
      · exact ⟨a, ha.1, ha.2, hua,
          hPD.inter_subset_of_le hba (Fin.le_def.mpr (by simp; omega)) ⟨hwb, hwj⟩⟩

/-- A *normalized ranked path decomposition* (, `fopathwidth.tex:864–872,
950–952`): a ranked path decomposition with `ρ : V → Fin p` in which every vertex shares a bag
with at most two vertices of each strictly higher rank and every bag introduces at least one
vertex absent from the preceding bag. -/
structure IsNormalizedPathDecomp (G : _root_.SimpleGraph V) {ℓ p : ℕ}
    (X : Fin ℓ → Set V) (ρ : V → Fin p) : Prop where
  /-- `X, ρ` is a ranked path decomposition of `G`. -/
  isRanked : IsRankedPathDecomp G X ρ
  /-- Every vertex `v` shares a bag with at most `2` vertices of each rank `j > ρ v`. -/
  ncard_higher_le : ∀ (v : V) (j : Fin p), ρ v < j →
    {u : V | ρ u = j ∧ ∃ b : Fin ℓ, v ∈ X b ∧ u ∈ X b}.ncard ≤ 2
  /-- Every bag after the first contains at least one vertex not in the previous bag. -/
  not_subset_prev : ∀ (b : Fin ℓ) (hb : 0 < b.val), ¬ (X b ⊆ X ⟨b.val - 1, by omega⟩)

/-- **Lemma (, `fopathwidth.tex:864–872`)**: Every path decomposition of a
finite graph `G` with bags of size at most `p` can be converted into a normalized ranked path
decomposition with ranking `ρ : V → Fin (8 * p)` and bags of size at most `p` (of length at most
the original length). The companion polynomial-time multi-tape Turing machine implementation is
given in `computableInPolyTime_normalizePathDecomp`. -/
theorem exists_isNormalizedPathDecomp [Finite V] (G : _root_.SimpleGraph V) {ℓ p : ℕ}
    (X : Fin ℓ → Set V) (hPD : G.IsPathDecomposition X) (hcard : ∀ j : Fin ℓ, (X j).ncard ≤ p) :
    ∃ (ℓ' : ℕ) (X' : Fin ℓ' → Set V) (ρ : V → Fin (8 * p)),
      ℓ' ≤ ℓ ∧ (∀ b : Fin ℓ', (X' b).ncard ≤ p) ∧ IsNormalizedPathDecomp G X' ρ := by
  obtain ⟨ℓ', X', ρ₀, hle, hPD', hcard', hinj₀, hdeg₀, hnr⟩ :=
    PaperLib.SimpleGraph.exists_normalized_ranked_pathDecomposition G X hPD hcard
  have h28 : 2 * p ≤ 8 * p := by omega
  let ρ : V → Fin (8 * p) := fun v ↦ Fin.castLE h28 (ρ₀ v)
  refine ⟨ℓ', X', ρ, hle, hcard', ⟨hPD', fun b u hu v hv heq ↦
    hinj₀ b hu hv (Fin.ext (by simpa [ρ] using congrArg Fin.val heq))⟩, ?_, hnr⟩
  intro v j hj
  by_cases hj2 : j.val < 2 * p
  · let j₀ : Fin (2 * p) := ⟨j.val, hj2⟩
    have hset : {u : V | ρ u = j ∧ ∃ b : Fin ℓ', v ∈ X' b ∧ u ∈ X' b} =
        {u : V | ρ₀ u = j₀ ∧ ∃ b : Fin ℓ', v ∈ X' b ∧ u ∈ X' b} := by
      ext u; simp [ρ, j₀, Fin.ext_iff]
    rw [hset]
    exact hdeg₀ v j₀ (Fin.lt_def.mpr hj)
  · have hemp : {u : V | ρ u = j ∧ ∃ b : Fin ℓ', v ∈ X' b ∧ u ∈ X' b} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, ρ, Fin.ext_iff,
        Fin.val_castLE]
      intro heq
      have := (ρ₀ u).isLt
      omega
    simp [hemp]

/-- In a normalized ranked path decomposition with `p` ranks, every vertex of minimum rank `0`
(rank `1` in 1-indexed notation) appears in at most `2 * p` bags (`fopathwidth.tex:1503–1507`). -/
theorem IsNormalizedPathDecomp.bagCount_rank_zero_le [Finite V] {G : _root_.SimpleGraph V}
    {ℓ p : ℕ} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hN : IsNormalizedPathDecomp G X ρ)
    {v : V} (hv : (ρ v).val = 0) : bagCount X v ≤ 2 * p := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hp : 1 ≤ p := by have := (ρ v).isLt; omega
  let S : Finset (Fin ℓ) := Finset.univ.filter fun b ↦ v ∈ X b
  obtain ⟨b₀, hb₀⟩ := hN.isRanked.isPathDecomp.exists_mem_of_vertex v
  have hSne : S.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩⟩
  let a₁ := S.min' hSne
  let a₂ := S.max' hSne
  have hmemS (b : Fin ℓ) : b ∈ S ↔ a₁ ≤ b ∧ b ≤ a₂ := by
    refine ⟨fun hb ↦ ⟨S.min'_le b hb, S.le_max' b hb⟩, fun ⟨h1, h2⟩ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hN.isRanked.isPathDecomp.inter_subset_of_le h1 h2
          ⟨(Finset.mem_filter.mp (S.min'_mem hSne)).2,
           (Finset.mem_filter.mp (S.max'_mem hSne)).2⟩⟩⟩
  let S' : Finset (Fin ℓ) := S.erase a₁
  have hnew (b : Fin ℓ) (hb : b ∈ S') :
      ∃ u : V, u ∈ X b ∧ u ∉ X ⟨b.val - 1, by
        have hlt : a₁ < b := lt_of_le_of_ne ((hmemS b).mp (Finset.mem_of_mem_erase hb)).1
          (Finset.ne_of_mem_erase hb).symm
        omega⟩ := by
    have hlt : a₁ < b := lt_of_le_of_ne ((hmemS b).mp (Finset.mem_of_mem_erase hb)).1
      (Finset.ne_of_mem_erase hb).symm
    have hns := hN.not_subset_prev b (by omega)
    rw [Set.not_subset] at hns
    exact hns
  let H : Finset V := Finset.univ.filter fun u ↦ ρ v < ρ u ∧ ∃ b : Fin ℓ, v ∈ X b ∧ u ∈ X b
  have hS'_le_H : S'.card ≤ H.card := by
    refine Finset.card_le_card_of_injOn
      (fun b ↦ if hb : b ∈ S' then (hnew b hb).choose else v)
      (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_)
    · change (if hb' : b ∈ S' then (hnew b hb').choose else v) ∈ (H : Set V)
      have hb' : b ∈ S' := Finset.mem_coe.mp hb
      simp only [hb', ↓reduceDIte, Finset.mem_coe]
      obtain ⟨hub, hunot⟩ := (hnew b hb').choose_spec
      have hvb : v ∈ X b := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb')).2
      have hlt_a : a₁ < b :=
        lt_of_le_of_ne ((hmemS b).mp (Finset.mem_of_mem_erase hb')).1
          (Finset.ne_of_mem_erase hb').symm
      have hlt_av : a₁.val < b.val := hlt_a
      have hle_a : b.val ≤ a₂.val := ((hmemS b).mp (Finset.mem_of_mem_erase hb')).2
      have hb_lt := b.isLt
      have hvprev : v ∈ X ⟨b.val - 1, by omega⟩ :=
        (Finset.mem_filter.mp ((hmemS ⟨b.val - 1, by omega⟩).mpr
          ⟨Fin.le_def.mpr (by simp; omega), Fin.le_def.mpr (by simp; omega)⟩)).2
      have huv : (hnew b hb').choose ≠ v := fun h ↦ hunot (by rwa [h])
      have hρne : ρ (hnew b hb').choose ≠ ρ v := fun h ↦ huv (hN.isRanked.bag_injOn b hub hvb h)
      have hρlt : ρ v < ρ (hnew b hb').choose := Fin.lt_def.mpr (by
        have : (ρ (hnew b hb').choose).val ≠ (ρ v).val := fun h ↦ hρne (Fin.ext h)
        omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρlt, b, hvb, hub⟩
    · dsimp only at heq
      have hb₁' : b₁ ∈ S' := Finset.mem_coe.mp hb₁
      have hb₂' : b₂ ∈ S' := Finset.mem_coe.mp hb₂
      simp only [hb₁', hb₂', ↓reduceDIte] at heq
      obtain ⟨hu₁, hnot₁⟩ := (hnew b₁ hb₁').choose_spec
      obtain ⟨hu₂, hnot₂⟩ := (hnew b₂ hb₂').choose_spec
      have hb₁_lt := b₁.isLt; have hb₂_lt := b₂.isLt
      rcases lt_trichotomy b₁ b₂ with hlt | he | hgt
      · have hlt' : b₁.val < b₂.val := hlt
        have hprev : (hnew b₂ hb₂').choose ∈ X ⟨b₂.val - 1, by omega⟩ :=
          hN.isRanked.isPathDecomp.inter_subset_of_le (i := b₁) (l := b₂)
            (Fin.le_def.mpr (show b₁.val ≤ b₂.val - 1 by omega))
            (Fin.le_def.mpr (show b₂.val - 1 ≤ b₂.val by omega)) ⟨by rwa [← heq], hu₂⟩
        exact absurd hprev hnot₂
      · exact he
      · have hgt' : b₂.val < b₁.val := hgt
        have hprev : (hnew b₁ hb₁').choose ∈ X ⟨b₁.val - 1, by omega⟩ :=
          hN.isRanked.isPathDecomp.inter_subset_of_le (i := b₂) (l := b₁)
            (Fin.le_def.mpr (show b₂.val ≤ b₁.val - 1 by omega))
            (Fin.le_def.mpr (show b₁.val - 1 ≤ b₁.val by omega)) ⟨by rwa [heq], hu₁⟩
        exact absurd hprev hnot₁
  have hH_le : H.card ≤ 2 * (p - 1) := by
    let ranks : Finset (Fin p) := Finset.univ.filter fun j ↦ ρ v < j
    have hbi : H = ranks.biUnion fun j ↦
        Finset.univ.filter fun u : V ↦ ρ u = j ∧ ∃ b : Fin ℓ, v ∈ X b ∧ u ∈ X b := by
      ext u
      simp [H, ranks]
    rw [hbi]
    have hranks_card : ranks.card = p - 1 := by
      have : ranks = Finset.univ.erase (ρ v) := by
        ext j
        simp only [ranks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true, Fin.lt_def, ne_eq, Fin.ext_iff, hv]
        omega
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    calc (ranks.biUnion _).card
        ≤ ∑ j ∈ ranks,
            (Finset.univ.filter fun u : V ↦ ρ u = j ∧ ∃ b : Fin ℓ, v ∈ X b ∧ u ∈ X b).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ ranks, 2 := Finset.sum_le_sum fun j hj ↦ by
          have := hN.ncard_higher_le v j (Finset.mem_filter.mp hj).2
          simpa [Set.ncard_eq_toFinset_card'] using this
      _ = 2 * (p - 1) := by simp [hranks_card, Nat.mul_comm]
  have hS_card : S.card = S'.card + 1 :=
    (Finset.card_erase_add_one (S.min'_mem hSne)).symm
  have hbc : bagCount X v = S.card := by
    simp [bagCount, S, Set.ncard_eq_toFinset_card']
  omega

/-- A normalized path decomposition on a finite graph has at most `Nat.card V + 1` bags. -/
theorem IsNormalizedPathDecomp.length_le [Finite V] {G : _root_.SimpleGraph V} {ℓ p : ℕ}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hN : IsNormalizedPathDecomp G X ρ) :
    ℓ ≤ Nat.card V + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
  · omega
  have hnew (k : Fin (ℓ - 1)) :
      ∃ u : V, u ∈ X ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ ∧
        u ∉ X ⟨k.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k.isLt)⟩ := by
    have hns := hN.not_subset_prev ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ (Nat.succ_pos _)
    rwa [Set.not_subset] at hns
  have hinj : Function.Injective (fun k : Fin (ℓ - 1) ↦ (hnew k).choose) := by
    intro k₁ k₂ heq
    dsimp only at heq
    obtain ⟨hu₁, hnot₁⟩ := (hnew k₁).choose_spec
    obtain ⟨hu₂, hnot₂⟩ := (hnew k₂).choose_spec
    rcases lt_trichotomy k₁.val k₂.val with hlt | he | hgt
    · have hk1 : k₁.val + 1 ≤ k₂.val := hlt
      have : (hnew k₂).choose ∈
          X ⟨k₂.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k₂.isLt)⟩ :=
        hN.isRanked.isPathDecomp.inter_subset_of_le
          (i := ⟨k₁.val + 1, Nat.add_lt_of_lt_sub k₁.isLt⟩)
          (l := ⟨k₂.val + 1, Nat.add_lt_of_lt_sub k₂.isLt⟩)
          (Fin.le_def.mpr hk1) (Fin.le_def.mpr (Nat.le_succ _)) ⟨by rwa [← heq], hu₂⟩
      exact absurd this hnot₂
    · exact Fin.ext he
    · have hk2 : k₂.val + 1 ≤ k₁.val := hgt
      have : (hnew k₁).choose ∈
          X ⟨k₁.val, Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub k₁.isLt)⟩ :=
        hN.isRanked.isPathDecomp.inter_subset_of_le
          (i := ⟨k₂.val + 1, Nat.add_lt_of_lt_sub k₂.isLt⟩)
          (l := ⟨k₁.val + 1, Nat.add_lt_of_lt_sub k₁.isLt⟩)
          (Fin.le_def.mpr hk2) (Fin.le_def.mpr (Nat.le_succ _)) ⟨by rwa [heq], hu₁⟩
      exact absurd this hnot₁
  have hcard : ℓ - 1 ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  omega

/-- If a vertex `v` appears in at most `δ` bags of a ranked path decomposition with `p` ranks, then
`v` has at most `p * δ` neighbors in `G` (`fopathwidth.tex:1633–1634`). -/
theorem IsRankedPathDecomp.degree_le_mul_bagCount [Fintype V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {ℓ p : ℕ} {X : Fin ℓ → Set V} {ρ : V → Fin p}
    (hR : IsRankedPathDecomp G X ρ) {v : V} {δ : ℕ} (hδ : bagCount X v ≤ δ) :
    G.degree v ≤ p * δ := by
  classical
  let S : Finset (Fin ℓ) := Finset.univ.filter fun b ↦ v ∈ X b
  have hScard : S.card ≤ δ := by
    simpa [bagCount, S, Set.ncard_eq_toFinset_card'] using hδ
  have hsub : G.neighborFinset v ⊆ S.biUnion fun b ↦ (X b).toFinset := by
    intro u hu
    obtain ⟨b, hvb, hub⟩ := hR.isPathDecomp.exists_bag_of_adj ((G.mem_neighborFinset v u).mp hu)
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩,
      Set.mem_toFinset.mpr hub⟩
  calc G.degree v = (G.neighborFinset v).card := rfl
    _ ≤ (S.biUnion fun b ↦ (X b).toFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ S, (X b).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ S, p := Finset.sum_le_sum fun b _ ↦ by
        simpa [Set.ncard_eq_toFinset_card'] using (hR.finite_and_ncard_le b).2
    _ = S.card * p := by simp
    _ ≤ p * δ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left p hScard

end RankedPathDecomp

/-! ### Section 4.2: Block isomorphism and pigeonhole lemmas (`fopathwidth.tex:959–1152`) -/

section BlockIsomorphism

variable {V : Type*}

/-- The *block* `ℬ(s, t) = {X j | s ≤ j ≤ t}` of bags corresponding to an index interval `[s, t]`
(, `fopathwidth.tex:971–973`). -/
@[expose]
def blockBags {ℓ : ℕ} (X : Fin ℓ → Set V) (s t : ℕ) : Set (Set V) :=
  {B | ∃ j : Fin ℓ, s ≤ j.val ∧ j.val ≤ t ∧ B = X j}

/-- The union `⋃_{j ∈ [s, t]} X j` of vertices appearing in bags of `ℬ(s, t)`
(, `fopathwidth.tex:987–988`). -/
@[expose]
def blockVertexSet {ℓ : ℕ} (X : Fin ℓ → Set V) (s t : ℕ) : Set V :=
  {v : V | ∃ j : Fin ℓ, s ≤ j.val ∧ j.val ≤ t ∧ v ∈ X j}

/-- The vertex set `T ∪ ⋃_{j ∈ [s, t]} X j` of the block-induced `k`-terminal subgraph
(, `fopathwidth.tex:987–988`). -/
@[expose]
def blockSubgraphSet {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (s t : ℕ) : Set V :=
  terminalSet T ∪ blockVertexSet X s t

/-- Terminal labeling `𝒯` inside `G[T ∪ ⋃_{j ∈ [s, t]} X j]`. -/
@[expose]
def blockTerminals {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (s t : ℕ) (i : Fin k) :
    blockSubgraphSet T X s t :=
  ⟨T i, Or.inl ⟨i, rfl⟩⟩

/-- Underlying vertex of `blockTerminals`. -/
@[simp]
theorem blockTerminals_val {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (s t : ℕ)
    (i : Fin k) : (blockTerminals T X s t i).val = T i := rfl

/-- Membership characterization of `blockVertexSet`. -/
theorem mem_blockVertexSet_iff {ℓ : ℕ} {X : Fin ℓ → Set V} {s t : ℕ} {v : V} :
    v ∈ blockVertexSet X s t ↔ ∃ j : Fin ℓ, s ≤ j.val ∧ j.val ≤ t ∧ v ∈ X j := Iff.rfl

/-- Membership characterization of `blockSubgraphSet`. -/
theorem mem_blockSubgraphSet_iff {k ℓ : ℕ} {T : Fin k → V} {X : Fin ℓ → Set V}
    {s t : ℕ} {v : V} :
    v ∈ blockSubgraphSet T X s t ↔ v ∈ terminalSet T ∨ v ∈ blockVertexSet X s t := Iff.rfl

/-- Two blocks `ℬ(s₁, t₁)` and `ℬ(s₂, t₂)` have *matching rank profiles* when they satisfy
conditions (1) and (2) of  (`fopathwidth.tex:978–985`). -/
structure HasSameRankProfile {ℓ p : ℕ} (X : Fin ℓ → Set V) (ρ : V → Fin p)
    (s₁ t₁ s₂ t₂ : ℕ) : Prop where
  /-- First interval is nonempty. -/
  le_one : s₁ ≤ t₁
  /-- First interval fits in `Fin ℓ`. -/
  lt_one : t₁ < ℓ
  /-- Second interval is nonempty. -/
  le_two : s₂ ≤ t₂
  /-- Second interval fits in `Fin ℓ`. -/
  lt_two : t₂ < ℓ
  /-- Equal interval spans `t₁ - s₁ = t₂ - s₂`. -/
  span_eq : t₁ - s₁ = t₂ - s₂
  /-- Condition 1 (`fopathwidth.tex:978–979`): equal rank occupancy at every offset `d`. -/
  same_ranks : ∀ (d : ℕ) (hd : d ≤ t₁ - s₁) (i : Fin p),
    (∃ v ∈ X ⟨s₁ + d, by omega⟩, ρ v = i) ↔ (∃ v' ∈ X ⟨s₂ + d, by omega⟩, ρ v' = i)
  /-- Condition 2 (`fopathwidth.tex:981–984`): equal newly introduced ranks at every offset
  `d ≥ 1`. -/
  same_intro : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ t₁ - s₁) (i : Fin p),
    (∃ v ∈ X ⟨s₁ + d, by omega⟩, ρ v = i ∧ v ∉ X ⟨s₁ + d - 1, by omega⟩) ↔
      (∃ v' ∈ X ⟨s₂ + d, by omega⟩, ρ v' = i ∧ v' ∉ X ⟨s₂ + d - 1, by omega⟩)

/-- Minimum offset `d_v ∈ [0, t₁ - s₁]` at which `v ∈ blockVertexSet X s₁ t₁` enters the block
(`fopathwidth.tex:989–990`). -/
noncomputable def firstBlockOffset {ℓ : ℕ} (X : Fin ℓ → Set V) {s₁ t₁ : ℕ} (ht₁ : t₁ < ℓ)
    {v : V} (hv : v ∈ blockVertexSet X s₁ t₁) : ℕ := by
  classical
  have hex : ∃ d : ℕ, ∃ _ : s₁ + d ≤ t₁, v ∈ X ⟨s₁ + d, by omega⟩ := by
    obtain ⟨j, hjs, hjt, hjv⟩ := hv
    have hjeq : (⟨s₁ + (j.val - s₁), by omega⟩ : Fin ℓ) = j := Fin.ext (by simp; omega)
    exact ⟨j.val - s₁, by omega, hjeq.symm ▸ hjv⟩
  exact Nat.find hex

private lemma firstBlockOffset_spec {ℓ : ℕ} (X : Fin ℓ → Set V) {s₁ t₁ : ℕ} (ht₁ : t₁ < ℓ)
    {v : V} (hv : v ∈ blockVertexSet X s₁ t₁) :
    ∃ hd : s₁ + firstBlockOffset X ht₁ hv ≤ t₁,
      v ∈ X ⟨s₁ + firstBlockOffset X ht₁ hv, by omega⟩ ∧
      ∀ (d' : ℕ) (hd' : d' < firstBlockOffset X ht₁ hv), v ∉ X ⟨s₁ + d', by omega⟩ := by
  classical
  have hex : ∃ d : ℕ, ∃ _ : s₁ + d ≤ t₁, v ∈ X ⟨s₁ + d, by omega⟩ := by
    obtain ⟨j, hjs, hjt, hjv⟩ := hv
    have hjeq : (⟨s₁ + (j.val - s₁), by omega⟩ : Fin ℓ) = j := Fin.ext (by simp; omega)
    exact ⟨j.val - s₁, by omega, hjeq.symm ▸ hjv⟩
  obtain ⟨hd, hmem⟩ := Nat.find_spec hex
  have hd_eq : s₁ + firstBlockOffset X ht₁ hv ≤ t₁ := hd
  exact ⟨hd_eq, hmem, fun d' hd' hmem' ↦ Nat.find_min hex hd' ⟨by omega, hmem'⟩⟩

/-- Canonical vertex mapping of  (`fopathwidth.tex:988–992`): maps each
`v ∈ ⋃_{j ∈ [s₁, t₁]} X j` to the unique vertex of `X (s₂ + d_v)` having rank `ρ v`, and fixes
every vertex outside `⋃_{j ∈ [s₁, t₁]} X j`. -/
noncomputable def canonicalBlockMap {ℓ p : ℕ} (X : Fin ℓ → Set V) (ρ : V → Fin p)
    {s₁ t₁ s₂ t₂ : ℕ} (hp : HasSameRankProfile X ρ s₁ t₁ s₂ t₂) (v : V) : V := by
  classical
  exact if hv : v ∈ blockVertexSet X s₁ t₁ then
    let spec := firstBlockOffset_spec X hp.lt_one hv
    ((hp.same_ranks (firstBlockOffset X hp.lt_one hv) (by have := spec.1; omega) (ρ v)).mp
      ⟨v, spec.2.1, rfl⟩).choose
  else v

/-- `canonicalBlockMap` fixes every vertex outside `blockVertexSet X s₁ t₁`. -/
theorem canonicalBlockMap_of_notMem {ℓ p : ℕ} (X : Fin ℓ → Set V) (ρ : V → Fin p)
    {s₁ t₁ s₂ t₂ : ℕ} (hp : HasSameRankProfile X ρ s₁ t₁ s₂ t₂) {v : V}
    (hv : v ∉ blockVertexSet X s₁ t₁) : canonicalBlockMap X ρ hp v = v := by
  simp [canonicalBlockMap, hv]

/-- Symmetry of `HasSameRankProfile`. -/
theorem HasSameRankProfile.symm {ℓ p : ℕ} {X : Fin ℓ → Set V} {ρ : V → Fin p}
    {s₁ t₁ s₂ t₂ : ℕ} (hp : HasSameRankProfile X ρ s₁ t₁ s₂ t₂) :
    HasSameRankProfile X ρ s₂ t₂ s₁ t₁ where
  le_one := hp.le_two
  lt_one := hp.lt_two
  le_two := hp.le_one
  lt_two := hp.lt_one
  span_eq := hp.span_eq.symm
  same_ranks d hd i := (hp.same_ranks d (hp.span_eq ▸ hd) i).symm
  same_intro d hd1 hd i := (hp.same_intro d hd1 (hp.span_eq ▸ hd) i).symm

/-- Key coherence lemma for `canonicalBlockMap`: for every offset `d ≤ t₁ - s₁` and every `v ∈
X (s₁ + d)`, `canonicalBlockMap X ρ hp v` belongs to `X (s₂ + d)` and preserves rank `ρ`. -/
theorem canonicalBlockMap_mem_and_rank {G : _root_.SimpleGraph V} {ℓ p : ℕ}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {s₁ t₁ s₂ t₂ : ℕ} (hp : HasSameRankProfile X ρ s₁ t₁ s₂ t₂)
    {v : V} {d : ℕ} (hd : d ≤ t₁ - s₁)
    (hvd : v ∈ X ⟨s₁ + d, by have := hp.le_one; have := hp.lt_one; omega⟩) :
    canonicalBlockMap X ρ hp v ∈ X ⟨s₂ + d, by
      have := hp.le_two; have := hp.lt_two; have := hp.span_eq; omega⟩ ∧
      ρ (canonicalBlockMap X ρ hp v) = ρ v := by
  have h1le := hp.le_one; have h1lt := hp.lt_one
  have h2le := hp.le_two; have h2lt := hp.lt_two; have hsp := hp.span_eq
  have hv : v ∈ blockVertexSet X s₁ t₁ :=
    ⟨⟨s₁ + d, by omega⟩, by dsimp; omega, by dsimp; omega, hvd⟩
  set d₀ := firstBlockOffset X hp.lt_one hv
  obtain ⟨hd₀, hvd₀, hmin⟩ := firstBlockOffset_spec X hp.lt_one hv
  have hmap_spec : canonicalBlockMap X ρ hp v ∈ X ⟨s₂ + d₀, by omega⟩ ∧
      ρ (canonicalBlockMap X ρ hp v) = ρ v := by
    simp only [canonicalBlockMap, hv, ↓reduceDIte]
    exact ((hp.same_ranks d₀ (by omega) (ρ v)).mp ⟨v, hvd₀, rfl⟩).choose_spec
  refine ⟨?_, hmap_spec.2⟩
  have hd₀_le : d₀ ≤ d := lt_or_ge d d₀ |>.resolve_left fun hgt ↦ hmin d hgt hvd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd₀_le
  clear hd₀_le
  induction k with
  | zero => simpa using hmap_spec.1
  | succ k ih =>
    have hv_prev : v ∈ X ⟨s₁ + (d₀ + k), by omega⟩ :=
      hR.isPathDecomp.inter_subset_of_le (Fin.le_def.mpr (by dsimp; omega))
        (Fin.le_def.mpr (by dsimp; omega)) ⟨hvd₀, hvd⟩
    have hprev_mem : canonicalBlockMap X ρ hp v ∈ X ⟨s₂ + (d₀ + k), by omega⟩ :=
      ih (by omega) hv_prev hmap_spec
    obtain ⟨w, hw_mem, hw_ρ⟩ := (hp.same_ranks (d₀ + (k + 1)) hd (ρ v)).mp ⟨v, hvd, rfl⟩
    have hw_prev : w ∈ X ⟨s₂ + (d₀ + k), by omega⟩ := by
      by_contra hnot
      have hfeq2 : (⟨s₂ + (d₀ + (k + 1)) - 1, by omega⟩ : Fin ℓ) = ⟨s₂ + (d₀ + k), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hnot' : w ∉ X ⟨s₂ + (d₀ + (k + 1)) - 1, by omega⟩ := by rwa [hfeq2]
      obtain ⟨v', hv'_mem, hv'_ρ, hv'_not⟩ :=
        (hp.same_intro (d₀ + (k + 1)) (by omega) hd (ρ v)).mpr ⟨w, hw_mem, hw_ρ, hnot'⟩
      have hv'eq : v' = v := hR.bag_injOn _ hv'_mem hvd hv'_ρ
      have hfeq1 : (⟨s₁ + (d₀ + (k + 1)) - 1, by omega⟩ : Fin ℓ) = ⟨s₁ + (d₀ + k), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact hv'_not (by rwa [hv'eq, hfeq1])
    have hweq : w = canonicalBlockMap X ρ hp v :=
      hR.bag_injOn _ hw_prev hprev_mem (hw_ρ.trans hmap_spec.2.symm)
    exact hweq ▸ hw_mem

/-- `canonicalBlockMap X ρ hp` and `canonicalBlockMap X ρ hp.symm` are mutual inverses on
`blockVertexSet X s₁ t₁` and `blockVertexSet X s₂ t₂`. -/
theorem canonicalBlockMap_symm_apply {G : _root_.SimpleGraph V} {ℓ p : ℕ}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {s₁ t₁ s₂ t₂ : ℕ} (hp : HasSameRankProfile X ρ s₁ t₁ s₂ t₂)
    {v : V} (hv : v ∈ blockVertexSet X s₁ t₁) :
    canonicalBlockMap X ρ hp v ∈ blockVertexSet X s₂ t₂ ∧
      canonicalBlockMap X ρ hp.symm (canonicalBlockMap X ρ hp v) = v := by
  have h1le := hp.le_one; have h1lt := hp.lt_one
  have h2le := hp.le_two; have h2lt := hp.lt_two; have hsp := hp.span_eq
  obtain ⟨j, hjs, hjt, hjv⟩ := hv
  let d := j.val - s₁
  have hd : d ≤ t₁ - s₁ := by omega
  have hvd : v ∈ X ⟨s₁ + d, by omega⟩ := by
    convert hjv using 2; exact Fin.ext (by simp [d]; omega)
  obtain ⟨hw_mem, hw_ρ⟩ := canonicalBlockMap_mem_and_rank hR hp hd hvd
  have hw_blk : canonicalBlockMap X ρ hp v ∈ blockVertexSet X s₂ t₂ :=
    ⟨⟨s₂ + d, by omega⟩, by dsimp; omega, by dsimp; omega, hw_mem⟩
  obtain ⟨hback_mem, hback_ρ⟩ :=
    canonicalBlockMap_mem_and_rank hR hp.symm (hp.span_eq ▸ hd) hw_mem
  exact ⟨hw_blk, hR.bag_injOn _ hback_mem hvd (hback_ρ.trans hw_ρ)⟩

/-- Exact bag-membership preservation of `canonicalBlockMap` at every offset `d ∈ [0, t₁ - s₁]`. -/
theorem canonicalBlockMap_mem_bag_iff {G : _root_.SimpleGraph V} {ℓ p : ℕ}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {s₁ t₁ s₂ t₂ : ℕ} (hp : HasSameRankProfile X ρ s₁ t₁ s₂ t₂)
    {v : V} (hv : v ∈ blockVertexSet X s₁ t₁) {d : ℕ} (hd : d ≤ t₁ - s₁) :
    canonicalBlockMap X ρ hp v ∈ X ⟨s₂ + d, by
      have := hp.le_two; have := hp.lt_two; have := hp.span_eq; omega⟩ ↔
      v ∈ X ⟨s₁ + d, by have := hp.le_one; have := hp.lt_one; omega⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (canonicalBlockMap_mem_and_rank hR hp hd h).1⟩
  have hmem := (canonicalBlockMap_mem_and_rank hR hp.symm (hp.span_eq ▸ hd) h).1
  rwa [(canonicalBlockMap_symm_apply hR hp hv).2] at hmem

/-- **Definition (, `fopathwidth.tex:968–995`)**: The block `ℬ(s₁, t₁)` is
*block-isomorphic* to `ℬ(s₂, t₂)` in a `k`-terminal graph `(G, T)` with ranked path decomposition
`(X, ρ)` if they have the same rank profile (conditions 1 and 2) and the canonical map `f` is a
terminal-respecting isomorphism from `G[T ∪ ⋃_{j ∈ [s₁, t₁]} X j]` to
`G[T ∪ ⋃_{j ∈ [s₂, t₂]} X j]` (condition 3). -/
@[expose]
def IsBlockIsomorphic (G : _root_.SimpleGraph V) {k ℓ p : ℕ} (T : Fin k → V)
    (X : Fin ℓ → Set V) (ρ : V → Fin p) (s₁ t₁ s₂ t₂ : ℕ) : Prop :=
  ∃ (hp : HasSameRankProfile X ρ s₁ t₁ s₂ t₂)
    (iso : G.induce (blockSubgraphSet T X s₁ t₁) ≃g G.induce (blockSubgraphSet T X s₂ t₂)),
    (∀ x : blockSubgraphSet T X s₁ t₁, (iso x).val = canonicalBlockMap X ρ hp x.val) ∧
    IsTerminalIso _ (blockTerminals T X s₁ t₁) _ (blockTerminals T X s₂ t₂) iso

/-- **Definition (`≈_L`, `fopathwidth.tex:997–1000`)**: `s₁ ≈_L s₂` means `ℬ(s₁, s₁ + L)` is
block-isomorphic to `ℬ(s₂, s₂ + L)`. -/
@[expose]
def ApproxBlockL (G : _root_.SimpleGraph V) {k ℓ p : ℕ} (T : Fin k → V)
    (X : Fin ℓ → Set V) (ρ : V → Fin p) (L s₁ s₂ : ℕ) : Prop :=
  IsBlockIsomorphic G T X ρ s₁ (s₁ + L) s₂ (s₂ + L)

/-- Construct `IsBlockIsomorphic` from `HasSameRankProfile`, terminal fixation, and adjacency
preservation on block vertices and terminals. -/
theorem IsBlockIsomorphic.of_profile {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {s₁ t₁ s₂ t₂ : ℕ} (hp : HasSameRankProfile X ρ s₁ t₁ s₂ t₂)
    (hTfix : ∀ i : Fin k, canonicalBlockMap X ρ hp (T i) = T i ∧
      (T i ∈ blockVertexSet X s₁ t₁ ↔ T i ∈ blockVertexSet X s₂ t₂))
    (hadj_blk : ∀ ⦃u w : V⦄, u ∈ blockVertexSet X s₁ t₁ → w ∈ blockVertexSet X s₁ t₁ →
      (G.Adj u w ↔ G.Adj (canonicalBlockMap X ρ hp u) (canonicalBlockMap X ρ hp w)))
    (hadj_term : ∀ ⦃u : V⦄, u ∈ blockVertexSet X s₁ t₁ → ∀ i : Fin k,
      (G.Adj u (T i) ↔ G.Adj (canonicalBlockMap X ρ hp u) (T i))) :
    IsBlockIsomorphic G T X ρ s₁ t₁ s₂ t₂ := by
  let f := canonicalBlockMap X ρ hp
  let g := canonicalBlockMap X ρ hp.symm
  have hfwd (x : V) (hx : x ∈ blockSubgraphSet T X s₁ t₁) : f x ∈ blockSubgraphSet T X s₂ t₂ := by
    rcases hx with ⟨i, rfl⟩ | hxb
    · dsimp only [f]; rw [(hTfix i).1]; exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (canonicalBlockMap_symm_apply hR hp hxb).1
  have hbwd (y : V) (hy : y ∈ blockSubgraphSet T X s₂ t₂) : g y ∈ blockSubgraphSet T X s₁ t₁ := by
    rcases hy with ⟨i, rfl⟩ | hyb
    · by_cases hi₂ : T i ∈ blockVertexSet X s₂ t₂
      · have hi₁ : T i ∈ blockVertexSet X s₁ t₁ := (hTfix i).2.mpr hi₂
        have hgi : g (T i) = T i := by
          simpa only [f, g, (hTfix i).1] using (canonicalBlockMap_symm_apply hR hp hi₁).2
        rw [hgi]; exact Or.inl ⟨i, rfl⟩
      · have hgi : g (T i) = T i := by simp [g, canonicalBlockMap, hi₂]
        rw [hgi]; exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (canonicalBlockMap_symm_apply hR hp.symm hyb).1
  have hleft (x : V) (hx : x ∈ blockSubgraphSet T X s₁ t₁) : g (f x) = x := by
    by_cases hxb : x ∈ blockVertexSet X s₁ t₁
    · exact (canonicalBlockMap_symm_apply hR hp hxb).2
    · obtain ⟨i, rfl⟩ := hx.resolve_right hxb
      have hi₂ : T i ∉ blockVertexSet X s₂ t₂ := fun h ↦ hxb ((hTfix i).2.mpr h)
      simp [f, g, canonicalBlockMap, hxb, hi₂]
  have hright (y : V) (hy : y ∈ blockSubgraphSet T X s₂ t₂) : f (g y) = y := by
    by_cases hyb : y ∈ blockVertexSet X s₂ t₂
    · exact (canonicalBlockMap_symm_apply hR hp.symm hyb).2
    · obtain ⟨i, rfl⟩ := hy.resolve_right hyb
      have hi₁ : T i ∉ blockVertexSet X s₁ t₁ := fun h ↦ hyb ((hTfix i).2.mp h)
      simp [f, g, canonicalBlockMap, hyb, hi₁]
  let iso : G.induce (blockSubgraphSet T X s₁ t₁) ≃g G.induce (blockSubgraphSet T X s₂ t₂) :=
    { toFun := fun x ↦ ⟨f x.val, hfwd x.val x.2⟩
      invFun := fun y ↦ ⟨g y.val, hbwd y.val y.2⟩
      left_inv := fun x ↦ Subtype.ext (hleft x.val x.2)
      right_inv := fun y ↦ Subtype.ext (hright y.val y.2)
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (canonicalBlockMap X ρ hp a.val) (canonicalBlockMap X ρ hp b.val) ↔
          G.Adj a.val b.val
        by_cases ha : a.val ∈ blockVertexSet X s₁ t₁ <;>
          by_cases hb : b.val ∈ blockVertexSet X s₁ t₁
        · exact (hadj_blk ha hb).symm
        · obtain ⟨j, hj⟩ := b.2.resolve_right hb
          rw [← hj, (hTfix j).1]
          exact (hadj_term ha j).symm
        · obtain ⟨i, hi⟩ := a.2.resolve_right ha
          rw [← hi, (hTfix i).1, G.adj_comm (T i), G.adj_comm (T i)]
          exact (hadj_term hb i).symm
        · obtain ⟨i, hi⟩ := a.2.resolve_right ha
          obtain ⟨j, hj⟩ := b.2.resolve_right hb
          rw [← hi, ← hj, (hTfix i).1, (hTfix j).1] }
  exact ⟨hp, iso, fun _ ↦ rfl, fun i ↦ Subtype.ext (hTfix i).1⟩

/-- Extract terminal-membership equivalence from `IsBlockIsomorphic`. -/
theorem IsBlockIsomorphic.terminal_mem_iff {G : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {s₁ t₁ s₂ t₂ : ℕ} (h : IsBlockIsomorphic G T X ρ s₁ t₁ s₂ t₂) (i : Fin k) :
    T i ∈ blockVertexSet X s₁ t₁ ↔ T i ∈ blockVertexSet X s₂ t₂ := by
  obtain ⟨hp, iso, hiso, hT⟩ := h
  have hfix : canonicalBlockMap X ρ hp (T i) = T i :=
    (hiso (blockTerminals T X s₁ t₁ i)).symm.trans (congrArg Subtype.val (hT i))
  refine ⟨fun h1 ↦ hfix ▸ (canonicalBlockMap_symm_apply hR hp h1).1, fun h2 ↦ ?_⟩
  by_contra h1
  let x : blockSubgraphSet T X s₁ t₁ := ⟨canonicalBlockMap X ρ hp.symm (T i),
    Or.inr (canonicalBlockMap_symm_apply hR hp.symm h2).1⟩
  have hfx : (iso x).val = T i :=
    (hiso x).trans (canonicalBlockMap_symm_apply hR hp.symm h2).2
  have hft : (iso (blockTerminals T X s₁ t₁ i)).val = T i := congrArg Subtype.val (hT i)
  have heq : x.val = T i := congrArg Subtype.val (iso.injective (Subtype.ext (hfx.trans hft.symm)))
  exact h1 (heq ▸ x.2.resolve_left (by
    intro _; exact absurd (heq ▸ (canonicalBlockMap_symm_apply hR hp.symm h2).1) h1))

/-- Reflexivity of `IsBlockIsomorphic`. -/
theorem IsBlockIsomorphic.refl {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {s t : ℕ} (hst : s ≤ t) (ht : t < ℓ) :
    IsBlockIsomorphic G T X ρ s t s t := by
  have hp : HasSameRankProfile X ρ s t s t :=
    ⟨hst, ht, hst, ht, rfl, fun _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩
  have hid (v : V) : canonicalBlockMap X ρ hp v = v := by
    by_cases hv : v ∈ blockVertexSet X s t
    · obtain ⟨j, hjs, hjt, hjv⟩ := hv
      obtain ⟨hmem, hρ⟩ := canonicalBlockMap_mem_and_rank hR hp (d := j.val - s) (by omega)
        (by convert hjv using 2; exact Fin.ext (by simp; omega))
      exact hR.bag_injOn _ hmem (by convert hjv using 2; exact Fin.ext (by simp; omega)) hρ
    · simp [canonicalBlockMap, hv]
  exact IsBlockIsomorphic.of_profile hR hp (fun i ↦ ⟨hid _, Iff.rfl⟩)
    (fun u w _ _ ↦ by rw [hid u, hid w]) (fun u _ i ↦ by rw [hid u])

/-- Symmetry of `IsBlockIsomorphic`. -/
theorem IsBlockIsomorphic.symm {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {s₁ t₁ s₂ t₂ : ℕ} (h : IsBlockIsomorphic G T X ρ s₁ t₁ s₂ t₂) :
    IsBlockIsomorphic G T X ρ s₂ t₂ s₁ t₁ := by
  have hTiff := h.terminal_mem_iff hR
  obtain ⟨hp, iso, hiso, hT⟩ := h
  have hfix (i : Fin k) : canonicalBlockMap X ρ hp (T i) = T i :=
    (hiso (blockTerminals T X s₁ t₁ i)).symm.trans (congrArg Subtype.val (hT i))
  have hadj_f {a b : V} (ha : a ∈ blockSubgraphSet T X s₁ t₁)
      (hb : b ∈ blockSubgraphSet T X s₁ t₁) :
      G.Adj (canonicalBlockMap X ρ hp a) (canonicalBlockMap X ρ hp b) ↔ G.Adj a b := by
    rw [← hiso ⟨a, ha⟩, ← hiso ⟨b, hb⟩]
    exact iso.map_adj_iff
  refine IsBlockIsomorphic.of_profile hR hp.symm (fun i ↦ ⟨?_, (hTiff i).symm⟩)
    (fun u w hu hw ↦ ?_) (fun u hu i ↦ ?_)
  · by_cases hi₂ : T i ∈ blockVertexSet X s₂ t₂
    · have hi₁ := (hTiff i).mpr hi₂
      simpa only [hfix i] using (canonicalBlockMap_symm_apply hR hp hi₁).2
    · simp [canonicalBlockMap, hi₂]
  · obtain ⟨hu₁, hfu⟩ := canonicalBlockMap_symm_apply hR hp.symm hu
    obtain ⟨hw₁, hfw⟩ := canonicalBlockMap_symm_apply hR hp.symm hw
    have := hadj_f (Or.inr hu₁) (Or.inr hw₁)
    rwa [hfu, hfw] at this
  · obtain ⟨hu₁, hfu⟩ := canonicalBlockMap_symm_apply hR hp.symm hu
    have := hadj_f (Or.inr hu₁) (Or.inl ⟨i, rfl⟩)
    rwa [hfu, hfix i] at this

/-- Transitivity of `IsBlockIsomorphic`. -/
theorem IsBlockIsomorphic.trans {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {s₁ t₁ s₂ t₂ s₃ t₃ : ℕ} (h12 : IsBlockIsomorphic G T X ρ s₁ t₁ s₂ t₂)
    (h23 : IsBlockIsomorphic G T X ρ s₂ t₂ s₃ t₃) :
    IsBlockIsomorphic G T X ρ s₁ t₁ s₃ t₃ := by
  have hT12 := h12.terminal_mem_iff hR
  have hT23 := h23.terminal_mem_iff hR
  obtain ⟨hp12, iso12, hiso12, hT12'⟩ := h12
  obtain ⟨hp23, iso23, hiso23, hT23'⟩ := h23
  have hp13 : HasSameRankProfile X ρ s₁ t₁ s₃ t₃ :=
    { le_one := hp12.le_one
      lt_one := hp12.lt_one
      le_two := hp23.le_two
      lt_two := hp23.lt_two
      span_eq := hp12.span_eq.trans hp23.span_eq
      same_ranks := fun d hd i ↦
        (hp12.same_ranks d hd i).trans (hp23.same_ranks d (hp12.span_eq ▸ hd) i)
      same_intro := fun d hd1 hd i ↦
        (hp12.same_intro d hd1 hd i).trans (hp23.same_intro d hd1 (hp12.span_eq ▸ hd) i) }
  have hcomp_eq {v : V} (hv : v ∈ blockVertexSet X s₁ t₁) :
      canonicalBlockMap X ρ hp13 v =
        canonicalBlockMap X ρ hp23 (canonicalBlockMap X ρ hp12 v) := by
    obtain ⟨j, hjs, hjt, hjv⟩ := hv
    let d := j.val - s₁
    have hd : d ≤ t₁ - s₁ := by omega
    have hvd : v ∈ X ⟨s₁ + d, by have := hp12.lt_one; omega⟩ := by
      convert hjv using 2; exact Fin.ext (by simp [d]; omega)
    obtain ⟨hm13, hρ13⟩ := canonicalBlockMap_mem_and_rank hR hp13 hd hvd
    obtain ⟨hm12, hρ12⟩ := canonicalBlockMap_mem_and_rank hR hp12 hd hvd
    obtain ⟨hm23, hρ23⟩ := canonicalBlockMap_mem_and_rank hR hp23 (hp12.span_eq ▸ hd) hm12
    exact hR.bag_injOn _ hm13 hm23 (hρ13.trans (hρ23.trans hρ12).symm)
  have hfix12 (i : Fin k) : canonicalBlockMap X ρ hp12 (T i) = T i :=
    (hiso12 (blockTerminals T X s₁ t₁ i)).symm.trans (congrArg Subtype.val (hT12' i))
  have hfix23 (i : Fin k) : canonicalBlockMap X ρ hp23 (T i) = T i :=
    (hiso23 (blockTerminals T X s₂ t₂ i)).symm.trans (congrArg Subtype.val (hT23' i))
  refine IsBlockIsomorphic.of_profile hR hp13
    (fun i ↦ ⟨?_, (hT12 i).trans (hT23 i)⟩) (fun u w hu hw ↦ ?_) (fun u hu i ↦ ?_)
  · by_cases hi : T i ∈ blockVertexSet X s₁ t₁
    · rw [hcomp_eq hi, hfix12 i, hfix23 i]
    · simp [canonicalBlockMap, hi]
  · have hu2 := (canonicalBlockMap_symm_apply hR hp12 hu).1
    have hw2 := (canonicalBlockMap_symm_apply hR hp12 hw).1
    have h1 : G.Adj u w ↔
        G.Adj (canonicalBlockMap X ρ hp12 u) (canonicalBlockMap X ρ hp12 w) := by
      rw [← hiso12 ⟨u, Or.inr hu⟩, ← hiso12 ⟨w, Or.inr hw⟩]
      exact (@_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ iso12 ⟨u, Or.inr hu⟩ ⟨w, Or.inr hw⟩).symm
    have h2 : G.Adj (canonicalBlockMap X ρ hp12 u) (canonicalBlockMap X ρ hp12 w) ↔
        G.Adj (canonicalBlockMap X ρ hp23 (canonicalBlockMap X ρ hp12 u))
          (canonicalBlockMap X ρ hp23 (canonicalBlockMap X ρ hp12 w)) := by
      rw [← hiso23 ⟨_, Or.inr hu2⟩, ← hiso23 ⟨_, Or.inr hw2⟩]
      exact (@_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ iso23
        ⟨_, Or.inr hu2⟩ ⟨_, Or.inr hw2⟩).symm
    rw [hcomp_eq hu, hcomp_eq hw]; exact h1.trans h2
  · have hu2 := (canonicalBlockMap_symm_apply hR hp12 hu).1
    have h1 : G.Adj u (T i) ↔ G.Adj (canonicalBlockMap X ρ hp12 u) (T i) := by
      have hm := (@_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ iso12
        ⟨u, Or.inr hu⟩ (blockTerminals T X s₁ t₁ i)).symm
      change G.Adj u (T i) ↔ G.Adj (iso12 ⟨u, Or.inr hu⟩).val
        (iso12 (blockTerminals T X s₁ t₁ i)).val at hm
      rwa [hiso12, hiso12, blockTerminals_val, hfix12 i] at hm
    have h2 : G.Adj (canonicalBlockMap X ρ hp12 u) (T i) ↔
        G.Adj (canonicalBlockMap X ρ hp23 (canonicalBlockMap X ρ hp12 u)) (T i) := by
      have hm := (@_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ iso23
        ⟨_, Or.inr hu2⟩ (blockTerminals T X s₂ t₂ i)).symm
      change G.Adj (canonicalBlockMap X ρ hp12 u) (T i) ↔
        G.Adj (iso23 ⟨_, Or.inr hu2⟩).val (iso23 (blockTerminals T X s₂ t₂ i)).val at hm
      rwa [hiso23, hiso23, blockTerminals_val, hfix23 i] at hm
    rw [hcomp_eq hu]; exact h1.trans h2

/-- Restricting a block isomorphism `ℬ(s₁, t₁) ≅ ℬ(s₂, t₂)` to a sub-interval `[a, b] ⊆
[0, t₁ - s₁]` yields a block isomorphism `ℬ(s₁ + a, s₁ + b) ≅ ℬ(s₂ + a, s₂ + b)`. -/
theorem IsBlockIsomorphic.subblock {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {s₁ t₁ s₂ t₂ a b : ℕ} (h : IsBlockIsomorphic G T X ρ s₁ t₁ s₂ t₂)
    (hab : a ≤ b) (hb : b ≤ t₁ - s₁) :
    IsBlockIsomorphic G T X ρ (s₁ + a) (s₁ + b) (s₂ + a) (s₂ + b) := by
  have hTiff := h.terminal_mem_iff hR
  obtain ⟨hp, iso, hiso, hT⟩ := h
  have hpsub : HasSameRankProfile X ρ (s₁ + a) (s₁ + b) (s₂ + a) (s₂ + b) :=
    { le_one := by omega
      lt_one := by have := hp.lt_one; have := hp.le_one; omega
      le_two := by omega
      lt_two := by have := hp.lt_two; have := hp.le_two; have := hp.span_eq; omega
      span_eq := by omega
      same_ranks := fun d hd i ↦ by
        simpa only [Nat.add_assoc] using hp.same_ranks (a + d) (by omega) i
      same_intro := fun d hd1 hd i ↦ by
        have hsi := hp.same_intro (a + d) (by omega) (by omega) i
        have hf1 : (⟨s₁ + a + d, by have := hp.lt_one; have := hp.le_one; omega⟩ : Fin ℓ) =
          ⟨s₁ + (a + d), by have := hp.lt_one; have := hp.le_one; omega⟩ :=
            Fin.ext (Nat.add_assoc s₁ a d)
        have hf2 : (⟨s₁ + a + d - 1, by have := hp.lt_one; have := hp.le_one; omega⟩ : Fin ℓ) =
          ⟨s₁ + (a + d) - 1, by have := hp.lt_one; have := hp.le_one; omega⟩ :=
            Fin.ext (congrArg (· - 1) (Nat.add_assoc s₁ a d))
        have hf3 : (⟨s₂ + a + d, by
            have := hp.lt_two; have := hp.le_two; have := hp.span_eq; omega⟩ : Fin ℓ) =
          ⟨s₂ + (a + d), by have := hp.lt_two; have := hp.le_two; have := hp.span_eq; omega⟩ :=
            Fin.ext (Nat.add_assoc s₂ a d)
        have hf4 : (⟨s₂ + a + d - 1, by
            have := hp.lt_two; have := hp.le_two; have := hp.span_eq; omega⟩ : Fin ℓ) =
          ⟨s₂ + (a + d) - 1, by have := hp.lt_two; have := hp.le_two; have := hp.span_eq; omega⟩ :=
            Fin.ext (congrArg (· - 1) (Nat.add_assoc s₂ a d))
        rwa [hf1, hf2, hf3, hf4] }
  have hsub₁ : blockVertexSet X (s₁ + a) (s₁ + b) ⊆ blockVertexSet X s₁ t₁ := by
    rintro v ⟨j, h1, h2, hjv⟩
    exact ⟨j, by omega, by have := hp.le_one; omega, hjv⟩
  have hmap_agree {v : V} (hv : v ∈ blockVertexSet X (s₁ + a) (s₁ + b)) :
      canonicalBlockMap X ρ hpsub v = canonicalBlockMap X ρ hp v := by
    obtain ⟨j, h1, h2, hjv⟩ := hv
    let d := j.val - (s₁ + a)
    have hvd : v ∈ X ⟨s₁ + a + d, by have := hp.lt_one; have := hp.le_one; omega⟩ := by
      convert hjv using 2; exact Fin.ext (by simp [d]; omega)
    obtain ⟨hm1, hρ1⟩ := canonicalBlockMap_mem_and_rank hR hpsub (d := d) (by omega) hvd
    have hvd' : v ∈ X ⟨s₁ + (a + d), by have := hp.lt_one; have := hp.le_one; omega⟩ := by
      convert hvd using 2; exact Fin.ext (by simp; omega)
    obtain ⟨hm2, hρ2⟩ := canonicalBlockMap_mem_and_rank hR hp (d := a + d) (by omega) hvd'
    have hm2' : canonicalBlockMap X ρ hp v ∈
        X ⟨s₂ + a + d, by have := hp.lt_two; have := hp.le_two; have := hp.span_eq; omega⟩ := by
      convert hm2 using 2; exact Fin.ext (by simp; omega)
    exact hR.bag_injOn _ hm1 hm2' (hρ1.trans hρ2.symm)
  have hfix (i : Fin k) : canonicalBlockMap X ρ hp (T i) = T i :=
    (hiso (blockTerminals T X s₁ t₁ i)).symm.trans (congrArg Subtype.val (hT i))
  refine IsBlockIsomorphic.of_profile hR hpsub (fun i ↦ ?_) (fun u w hu hw ↦ ?_)
    (fun u hu i ↦ ?_)
  · have hmem_eq : T i ∈ blockVertexSet X (s₁ + a) (s₁ + b) ↔
        T i ∈ blockVertexSet X (s₂ + a) (s₂ + b) := by
      constructor
      · rintro ⟨j, h1, h2, hjv⟩
        have hTi1 : T i ∈ blockVertexSet X s₁ t₁ := hsub₁ ⟨j, h1, h2, hjv⟩
        let d := j.val - s₁
        have h2' := (canonicalBlockMap_mem_bag_iff hR hp hTi1 (d := d) (by omega)).mpr
          (by convert hjv using 2; exact Fin.ext (by simp [d]; omega))
        rw [hfix i] at h2'
        exact ⟨⟨s₂ + d, by have := hp.le_two; have := hp.lt_two; have := hp.span_eq; omega⟩,
          by dsimp; omega, by dsimp; omega, h2'⟩
      · rintro ⟨j, h1, h2, hjv⟩
        have hTi2 : T i ∈ blockVertexSet X s₂ t₂ :=
          ⟨j, by omega, by have := hp.le_two; have := hp.span_eq; omega, hjv⟩
        have hTi1 : T i ∈ blockVertexSet X s₁ t₁ := (hTiff i).mpr hTi2
        let d := j.val - s₂
        have h1' := (canonicalBlockMap_mem_bag_iff hR hp hTi1 (d := d)
          (by have := hp.span_eq; omega)).mp
          (by rw [hfix i]; convert hjv using 2; exact Fin.ext (by simp [d]; omega))
        exact ⟨⟨s₁ + d, by have := hp.le_one; have := hp.lt_one; have := hp.span_eq; omega⟩,
          by dsimp; omega, by dsimp; omega, h1'⟩
    refine ⟨?_, hmem_eq⟩
    by_cases hi : T i ∈ blockVertexSet X (s₁ + a) (s₁ + b)
    · rw [hmap_agree hi, hfix i]
    · simp [canonicalBlockMap, hi]
  · rw [hmap_agree hu, hmap_agree hw,
      ← hiso ⟨u, Or.inr (hsub₁ hu)⟩, ← hiso ⟨w, Or.inr (hsub₁ hw)⟩]
    exact (@_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ iso
      ⟨u, Or.inr (hsub₁ hu)⟩ ⟨w, Or.inr (hsub₁ hw)⟩).symm
  · have hm := (@_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ iso
      ⟨u, Or.inr (hsub₁ hu)⟩ (blockTerminals T X s₁ t₁ i)).symm
    change G.Adj u (T i) ↔
      G.Adj (iso ⟨u, Or.inr (hsub₁ hu)⟩).val (iso (blockTerminals T X s₁ t₁ i)).val at hm
    rwa [hiso, hiso, blockTerminals_val, hfix i, ← hmap_agree hu] at hm

/-- Finite invariant signature classifying `≈_L` on any constant-terminal interval
(`fopathwidth.tex:1028–1065`). -/
private noncomputable def blockSig (G : _root_.SimpleGraph V) {k ℓ p : ℕ} (T : Fin k → V)
    (X : Fin ℓ → Set V) (ρ : V → Fin p) (L : ℕ) (s : ℕ) (hs : s + L < ℓ) :
    Fin (L + 1) → (Fin p → Fin 3) × (Fin p → Fin p → Bool) × (Fin p → Fin k → Bool) := by
  classical
  exact fun d ↦
    let bag := X ⟨s + d.val, by omega⟩
    (fun i ↦
      if ∃ v ∈ bag, ρ v = i then
        if hd : 0 < d.val then
          if ∃ v ∈ bag, ρ v = i ∧ v ∉ X ⟨s + d.val - 1, by omega⟩ then 2 else 1
        else 2
      else 0,
     fun i₁ i₂ ↦ decide (∃ v₁ ∈ bag, ∃ v₂ ∈ bag, ρ v₁ = i₁ ∧ ρ v₂ = i₂ ∧ G.Adj v₁ v₂),
     fun i a ↦ decide (∃ v ∈ bag, ρ v = i ∧ G.Adj v (T a)))

private lemma card_blockSig_le (L p k : ℕ) :
    Fintype.card
      (Fin (L + 1) → (Fin p → Fin 3) × (Fin p → Fin p → Bool) × (Fin p → Fin k → Bool)) ≤
      2 ^ ((L + 1) * (p ^ 2 + 2 * p + k * p)) := by
  have hstep : 3 ^ p * (2 ^ (p * p) * 2 ^ (p * k)) ≤ 2 ^ (p ^ 2 + 2 * p + k * p) := by
    have h3 : 3 ^ p ≤ 2 ^ (2 * p) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) p
    calc 3 ^ p * (2 ^ (p * p) * 2 ^ (p * k))
        ≤ 2 ^ (2 * p) * (2 ^ (p * p) * 2 ^ (p * k)) := Nat.mul_le_mul_right _ h3
      _ = 2 ^ (2 * p + (p * p + p * k)) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 2 ^ (p ^ 2 + 2 * p + k * p) := by congr 1; ring
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_fin]
  simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_bool]
  calc (3 ^ p * ((2 ^ p) ^ p * (2 ^ k) ^ p)) ^ (L + 1)
      = (3 ^ p * (2 ^ (p * p) * 2 ^ (p * k))) ^ (L + 1) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k p]
    _ ≤ (2 ^ (p ^ 2 + 2 * p + k * p)) ^ (L + 1) := Nat.pow_le_pow_left hstep (L + 1)
    _ = 2 ^ ((L + 1) * (p ^ 2 + 2 * p + k * p)) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- Equality of `blockSig` on a constant-terminal interval implies `ApproxBlockL`
(`fopathwidth.tex:1028–1065`). -/
private lemma approxBlockL_of_blockSig_eq {G : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {t₁ t₂ L : ℕ} (ht₂ : t₂ < ℓ)
    (hconstT : ∀ j j' : Fin ℓ, t₁ ≤ j.val → j.val ≤ t₂ → t₁ ≤ j'.val → j'.val ≤ t₂ →
      X j ∩ terminalSet T = X j' ∩ terminalSet T)
    {s₁ s₂ : ℕ} (hs₁ : t₁ ≤ s₁ ∧ s₁ + L ≤ t₂) (hs₂ : t₁ ≤ s₂ ∧ s₂ + L ≤ t₂)
    (hsig : blockSig G T X ρ L s₁ (by omega) = blockSig G T X ρ L s₂ (by omega)) :
    ApproxBlockL G T X ρ L s₁ s₂ := by
  have hsig_d (d : Fin (L + 1)) := congrFun hsig d
  have hp : HasSameRankProfile X ρ s₁ (s₁ + L) s₂ (s₂ + L) := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
    · intro d hd i
      have h1 := congrFun (congrArg Prod.fst (hsig_d ⟨d, by omega⟩)) i
      simp only [blockSig] at h1
      constructor <;> intro hex
      · by_contra hnot
        simp only [ite_eq_left hex, ite_eq_right hnot] at h1
        split_ifs at h1 <;> exact absurd h1 (by decide)
      · by_contra hnot
        simp only [ite_eq_right hnot, ite_eq_left hex] at h1
        split_ifs at h1 <;> exact absurd h1 (by decide)
    · intro d hd1 hd i
      have h1 := congrFun (congrArg Prod.fst (hsig_d ⟨d, by omega⟩)) i
      have hdpos : 0 < d := by omega
      simp only [blockSig, dite_eq_left hdpos] at h1
      constructor
      · rintro ⟨v, hvm, hvρ, hvn⟩
        have hex1 : ∃ u ∈ X ⟨s₁ + d, by omega⟩, ρ u = i := ⟨v, hvm, hvρ⟩
        have hnew1 : ∃ u ∈ X ⟨s₁ + d, by omega⟩, ρ u = i ∧ u ∉ X ⟨s₁ + d - 1, by omega⟩ :=
          ⟨v, hvm, hvρ, hvn⟩
        simp only [ite_eq_left hex1, ite_eq_left hnew1] at h1
        by_cases hex2 : ∃ u ∈ X ⟨s₂ + d, by omega⟩, ρ u = i
        · by_cases hnew2 : ∃ u ∈ X ⟨s₂ + d, by omega⟩, ρ u = i ∧ u ∉ X ⟨s₂ + d - 1, by omega⟩
          · exact hnew2
          · simp only [ite_eq_left hex2, ite_eq_right hnew2] at h1; exact absurd h1 (by decide)
        · simp only [ite_eq_right hex2] at h1; exact absurd h1 (by decide)
      · rintro ⟨v, hvm, hvρ, hvn⟩
        have hex2 : ∃ u ∈ X ⟨s₂ + d, by omega⟩, ρ u = i := ⟨v, hvm, hvρ⟩
        have hnew2 : ∃ u ∈ X ⟨s₂ + d, by omega⟩, ρ u = i ∧ u ∉ X ⟨s₂ + d - 1, by omega⟩ :=
          ⟨v, hvm, hvρ, hvn⟩
        simp only [ite_eq_left hex2, ite_eq_left hnew2] at h1
        by_cases hex1 : ∃ u ∈ X ⟨s₁ + d, by omega⟩, ρ u = i
        · by_cases hnew1 : ∃ u ∈ X ⟨s₁ + d, by omega⟩, ρ u = i ∧ u ∉ X ⟨s₁ + d - 1, by omega⟩
          · exact hnew1
          · simp only [ite_eq_left hex1, ite_eq_right hnew1] at h1; exact absurd h1 (by decide)
        · simp only [ite_eq_right hex1] at h1; exact absurd h1 (by decide)
  refine IsBlockIsomorphic.of_profile hR hp (fun a ↦ ?_) (fun u w hu hw ↦ ?_) (fun u hu a ↦ ?_)
  · have hTa_iff : T a ∈ blockVertexSet X s₁ (s₁ + L) ↔ T a ∈ blockVertexSet X s₂ (s₂ + L) := by
      constructor
      · rintro ⟨j, h1, h2, hjv⟩
        have hmem : T a ∈ X ⟨s₂, by omega⟩ ∩ terminalSet T := by
          rw [← hconstT j ⟨s₂, by omega⟩ (by omega) (by omega) hs₂.1 (by simp; omega)]
          exact ⟨hjv, terminal_mem_terminalSet T a⟩
        exact ⟨⟨s₂, by omega⟩, le_rfl, by simp, hmem.1⟩
      · rintro ⟨j, h1, h2, hjv⟩
        have hmem : T a ∈ X ⟨s₁, by omega⟩ ∩ terminalSet T := by
          rw [← hconstT j ⟨s₁, by omega⟩ (by omega) (by omega) hs₁.1 (by simp; omega)]
          exact ⟨hjv, terminal_mem_terminalSet T a⟩
        exact ⟨⟨s₁, by omega⟩, le_rfl, by simp, hmem.1⟩
    refine ⟨?_, hTa_iff⟩
    by_cases h1 : T a ∈ blockVertexSet X s₁ (s₁ + L)
    · obtain ⟨j, hj1, hj2, hjv⟩ := h1
      have hTa_s1 : T a ∈ X ⟨s₁ + 0, by omega⟩ := by
        have hm : T a ∈ X ⟨s₁ + 0, by omega⟩ ∩ terminalSet T := by
          rw [← hconstT j ⟨s₁ + 0, by omega⟩ (by omega) (by omega)
            (by simp; omega) (by simp; omega)]
          exact ⟨hjv, terminal_mem_terminalSet T a⟩
        exact hm.1
      have hTa_s2 : T a ∈ X ⟨s₂ + 0, by omega⟩ := by
        have hm : T a ∈ X ⟨s₂ + 0, by omega⟩ ∩ terminalSet T := by
          rw [← hconstT j ⟨s₂ + 0, by omega⟩ (by omega) (by omega)
            (by simp; omega) (by simp; omega)]
          exact ⟨hjv, terminal_mem_terminalSet T a⟩
        exact hm.1
      obtain ⟨hm, hρ⟩ := canonicalBlockMap_mem_and_rank hR hp (d := 0) (by omega) hTa_s1
      exact hR.bag_injOn _ hm hTa_s2 hρ
    · simp [canonicalBlockMap, h1]
  · obtain ⟨ju, hju1, hju2, hjuv⟩ := hu
    obtain ⟨jw, hjw1, hjw2, hjwv⟩ := hw
    have hbag_adj (d : ℕ) (hd : d ≤ L) {x y : V}
        (hx : x ∈ X ⟨s₁ + d, by omega⟩) (hy : y ∈ X ⟨s₁ + d, by omega⟩) :
        G.Adj x y ↔ G.Adj (canonicalBlockMap X ρ hp x) (canonicalBlockMap X ρ hp y) := by
      obtain ⟨hfx, hρx⟩ := canonicalBlockMap_mem_and_rank hR hp (d := d) (by omega) hx
      obtain ⟨hfy, hρy⟩ := canonicalBlockMap_mem_and_rank hR hp (d := d) (by omega) hy
      have h2 := congrFun (congrFun (congrArg (fun q ↦ q.2.1) (hsig_d ⟨d, by omega⟩)) (ρ x)) (ρ y)
      simp only [blockSig, decide_eq_decide] at h2
      constructor
      · intro hadj
        obtain ⟨v₁, hv₁m, v₂, hv₂m, hv₁ρ, hv₂ρ, hvadj⟩ := h2.mp ⟨x, hx, y, hy, rfl, rfl, hadj⟩
        rwa [hR.bag_injOn _ hfx hv₁m (hρx.trans hv₁ρ.symm),
          hR.bag_injOn _ hfy hv₂m (hρy.trans hv₂ρ.symm)]
      · intro hadj
        obtain ⟨v₁, hv₁m, v₂, hv₂m, hv₁ρ, hv₂ρ, hvadj⟩ := h2.mpr ⟨_, hfx, _, hfy, hρx, hρy, hadj⟩
        rwa [hR.bag_injOn _ hx hv₁m hv₁ρ.symm, hR.bag_injOn _ hy hv₂m hv₂ρ.symm]
    constructor
    · intro hadj
      obtain ⟨c, hc1, hc2, huc, hwc⟩ :=
        exists_common_bag_in_Icc hR.isPathDecomp ⟨hju1, hju2⟩ ⟨hjw1, hjw2⟩ hjuv hjwv hadj
      exact (hbag_adj (c.val - s₁) (by omega)
        (by convert huc using 2; exact Fin.ext (by simp; omega))
          (by convert hwc using 2; exact Fin.ext (by simp; omega))).mp hadj
    · intro hadj
      obtain ⟨hfu, _⟩ := canonicalBlockMap_mem_and_rank hR hp (d := ju.val - s₁) (by omega)
        (by convert hjuv using 2; exact Fin.ext (by simp; omega))
      obtain ⟨hfw, _⟩ := canonicalBlockMap_mem_and_rank hR hp (d := jw.val - s₁) (by omega)
        (by convert hjwv using 2; exact Fin.ext (by simp; omega))
      obtain ⟨c, hc1, hc2, huc, hwc⟩ := exists_common_bag_in_Icc hR.isPathDecomp
        (s := s₂) (t := s₂ + L) ⟨by simp, by simp; omega⟩ ⟨by simp, by simp; omega⟩ hfu hfw hadj
      let d := c.val - s₂
      have hu_d : u ∈ X ⟨s₁ + d, by omega⟩ :=
        (canonicalBlockMap_mem_bag_iff hR hp ⟨ju, hju1, hju2, hjuv⟩ (d := d) (by omega)).mp
          (by convert huc using 2; exact Fin.ext (by simp [d]; omega))
      have hw_d : w ∈ X ⟨s₁ + d, by omega⟩ :=
        (canonicalBlockMap_mem_bag_iff hR hp ⟨jw, hjw1, hjw2, hjwv⟩ (d := d) (by omega)).mp
          (by convert hwc using 2; exact Fin.ext (by simp [d]; omega))
      exact (hbag_adj d (by omega) hu_d hw_d).mpr hadj
  · obtain ⟨ju, hju1, hju2, hjuv⟩ := hu
    let d := ju.val - s₁
    have hud : u ∈ X ⟨s₁ + d, by omega⟩ := by
      convert hjuv using 2; exact Fin.ext (by simp [d]; omega)
    obtain ⟨hfu, hρu⟩ := canonicalBlockMap_mem_and_rank hR hp (d := d) (by omega) hud
    have h3 := congrFun (congrFun (congrArg (fun q ↦ q.2.2) (hsig_d ⟨d, by omega⟩)) (ρ u)) a
    simp only [blockSig, decide_eq_decide] at h3
    constructor
    · intro hadj
      obtain ⟨v', hv'm, hv'ρ, hv'adj⟩ := h3.mp ⟨u, hud, rfl, hadj⟩
      rwa [hR.bag_injOn _ hfu hv'm (hρu.trans hv'ρ.symm)]
    · intro hadj
      obtain ⟨v', hv'm, hv'ρ, hv'adj⟩ := h3.mpr ⟨_, hfu, hρu, hadj⟩
      rwa [hR.bag_injOn _ hud hv'm hv'ρ.symm]

/-- Setoid of the equivalence relation `≈_L` on the valid index interval
`{s : ℕ // t₁ ≤ s ∧ s + L ≤ t₂}` (`fopathwidth.tex:1014–1019`). -/
@[expose]
def approxBlockLSetoid {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    (L t₁ t₂ : ℕ) (ht₂ : t₂ < ℓ) : Setoid {s : ℕ // t₁ ≤ s ∧ s + L ≤ t₂} where
  r a b := ApproxBlockL G T X ρ L a.val b.val
  iseqv :=
    { refl := fun a ↦ IsBlockIsomorphic.refl hR (by omega) (by have := a.2.2; omega)
      symm := fun h ↦ h.symm hR
      trans := fun h1 h2 ↦ h1.trans hR h2 }

/-- **Lemma (unnamed, `fopathwidth.tex:1014–1019`)**: If `X j ∩ T = X j' ∩ T` for all
`j, j' ∈ [t₁, t₂]`, then `≈_L` is an equivalence relation on `[t₁, t₂ - L]` with at most
`2 ^ ((L + 1) * (p ^ 2 + 2 * p + k * p))` equivalence classes. -/
theorem approxBlockL_classes_le {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    (L t₁ t₂ : ℕ) (ht₂ : t₂ < ℓ)
    (hconstT : ∀ j j' : Fin ℓ, t₁ ≤ j.val → j.val ≤ t₂ → t₁ ≤ j'.val → j'.val ≤ t₂ →
      X j ∩ terminalSet T = X j' ∩ terminalSet T) :
    Equivalence (fun a b : {s : ℕ // t₁ ≤ s ∧ s + L ≤ t₂} ↦
      ApproxBlockL G T X ρ L a.val b.val) ∧
      Nat.card (Quotient (approxBlockLSetoid (G := G) (T := T) hR L t₁ t₂ ht₂)) ≤
        2 ^ ((L + 1) * (p ^ 2 + 2 * p + k * p)) := by
  classical
  let st := approxBlockLSetoid (G := G) (T := T) hR L t₁ t₂ ht₂
  refine ⟨st.iseqv, ?_⟩
  let _ : Finite {s : ℕ // t₁ ≤ s ∧ s + L ≤ t₂} :=
    Finite.of_injective (fun x : {s : ℕ // t₁ ≤ s ∧ s + L ≤ t₂} ↦
      (⟨x.val, by have := x.2.2; omega⟩ : Fin ℓ))
      fun a b h ↦ Subtype.ext (congrArg Fin.val h)
  let _ : Finite (Quotient st) := Finite.of_surjective (Quotient.mk st) Quotient.mk_surjective
  let _ : Fintype (Quotient st) := Fintype.ofFinite _
  let rep (q : Quotient st) : {s : ℕ // t₁ ≤ s ∧ s + L ≤ t₂} := q.out
  let toSig (q : Quotient st) :=
    blockSig G T X ρ L (rep q).val (by have := (rep q).2.2; omega)
  have hinj : Function.Injective toSig := by
    intro q₁ q₂ heq
    have hrel : ApproxBlockL G T X ρ L (rep q₁).val (rep q₂).val :=
      approxBlockL_of_blockSig_eq hR ht₂ hconstT (rep q₁).2 (rep q₂).2 heq
    have hmk : Quotient.mk st (rep q₁) = Quotient.mk st (rep q₂) := Quotient.sound hrel
    simpa [rep] using hmk
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective toSig hinj).trans (card_blockSig_le L p k)

/-- **Lemma (, `fopathwidth.tex:1071–1077`)**: With
`R = (L + 1) * (2 ^ ((L + 1) * (p ^ 2 + 2 * p + k * p)) + 1)`, if `X j ∩ T = X j' ∩ T` on
`[t₁, t₂]` and `s ∈ [t₁, t₂ - R]`, there exist `s₁, s₂ ∈ [s, s + R - (L + 1)]` with
`s₁ + L < s₂` and `s₁ ≈_L s₂`. -/
theorem exists_approxBlockL_pair {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    (L t₁ t₂ : ℕ) (ht₂ : t₂ < ℓ)
    (hconstT : ∀ j j' : Fin ℓ, t₁ ≤ j.val → j.val ≤ t₂ → t₁ ≤ j'.val → j'.val ≤ t₂ →
      X j ∩ terminalSet T = X j' ∩ terminalSet T)
    {s : ℕ} (hs₁ : t₁ ≤ s)
    (hs₂ : s + (L + 1) * (2 ^ ((L + 1) * (p ^ 2 + 2 * p + k * p)) + 1) ≤ t₂) :
    let R := (L + 1) * (2 ^ ((L + 1) * (p ^ 2 + 2 * p + k * p)) + 1)
    ∃ s₁ s₂ : ℕ, s ≤ s₁ ∧ s₁ ≤ s + R - (L + 1) ∧ s ≤ s₂ ∧ s₂ ≤ s + R - (L + 1) ∧
      s₁ + L < s₂ ∧ ApproxBlockL G T X ρ L s₁ s₂ := by
  classical
  let M := 2 ^ ((L + 1) * (p ^ 2 + 2 * p + k * p))
  let R := (L + 1) * (M + 1)
  have hs₂R : s + R ≤ t₂ := hs₂
  have hstep_bound (m : Fin (M + 1)) : s + m.val * (L + 1) ≤ s + R - (L + 1) := by
    have hm : m.val ≤ M := Nat.le_of_lt_succ m.isLt
    have hmul : m.val * (L + 1) ≤ M * (L + 1) := Nat.mul_le_mul_right _ hm
    have hR : R = M * (L + 1) + (L + 1) := by simp only [R]; ring
    omega
  have hlt_bound (m : Fin (M + 1)) : s + m.val * (L + 1) + L < ℓ := by
    have := hstep_bound m
    have hR : L + 1 ≤ R := Nat.le_mul_of_pos_right _ (Nat.succ_pos M)
    omega
  have hcard : Fintype.card
      (Fin (L + 1) → (Fin p → Fin 3) × (Fin p → Fin p → Bool) × (Fin p → Fin k → Bool)) <
      Fintype.card (Fin (M + 1)) := by
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le (card_blockSig_le L p k)
  obtain ⟨m₁, m₂, hne, hsig⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m : Fin (M + 1) ↦ blockSig G T X ρ L (s + m.val * (L + 1)) (hlt_bound m)) hcard
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this m₂ m₁ hne.symm hsig.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have h1 := hstep_bound m₁
  have h2 := hstep_bound m₂
  have hR_pos : L + 1 ≤ R := Nat.le_mul_of_pos_right _ (Nat.succ_pos M)
  have hgap : (s + m₁.val * (L + 1)) + L < s + m₂.val * (L + 1) := by
    have : (m₁.val + 1) * (L + 1) ≤ m₂.val * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
    linarith
  refine ⟨s + m₁.val * (L + 1), s + m₂.val * (L + 1), by omega, h1, by omega, h2, hgap,
    approxBlockL_of_blockSig_eq hR ht₂ hconstT ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hsig⟩

/-- **Lemma (, `fopathwidth.tex:1090–1097`)**: With
`R* = (R + 1) * (q * 2 ^ ((R + 1) * (p ^ 2 + 2 * p + k * p)) + 1)`, if `X j ∩ T = X j' ∩ T` on
`[t₁, t₂]` and `s ∈ [t₁, t₂ - R*]`, there exist `q + 1` indices `seq : Fin (q + 1) → ℕ` in
`[s, s + R* - (R + 1)]` strictly increasing with pairwise gap `> R` and pairwise `≈_R`. -/
theorem exists_approxBlockL_family {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    (R q t₁ t₂ : ℕ) (ht₂ : t₂ < ℓ)
    (hconstT : ∀ j j' : Fin ℓ, t₁ ≤ j.val → j.val ≤ t₂ → t₁ ≤ j'.val → j'.val ≤ t₂ →
      X j ∩ terminalSet T = X j' ∩ terminalSet T)
    {s : ℕ} (hs₁ : t₁ ≤ s)
    (hs₂ : s + (R + 1) * (q * 2 ^ ((R + 1) * (p ^ 2 + 2 * p + k * p)) + 1) ≤ t₂) :
    let Rstar := (R + 1) * (q * 2 ^ ((R + 1) * (p ^ 2 + 2 * p + k * p)) + 1)
    ∃ seq : Fin (q + 1) → ℕ,
      (∀ a : Fin (q + 1), s ≤ seq a ∧ seq a ≤ s + Rstar - (R + 1)) ∧
      (∀ a b : Fin (q + 1), a < b → seq a + R < seq b) ∧
      (∀ a b : Fin (q + 1), ApproxBlockL G T X ρ R (seq a) (seq b)) := by
  classical
  let M := 2 ^ ((R + 1) * (p ^ 2 + 2 * p + k * p))
  let N := q * M + 1
  let Rstar := (R + 1) * N
  have hs₂Rs : s + Rstar ≤ t₂ := hs₂
  have hstep_bound (m : Fin N) : s + m.val * (R + 1) ≤ s + Rstar - (R + 1) := by
    have hm : m.val ≤ q * M := Nat.le_of_lt_succ m.isLt
    have hmul : m.val * (R + 1) ≤ (q * M) * (R + 1) := Nat.mul_le_mul_right _ hm
    have hRs : Rstar = (q * M) * (R + 1) + (R + 1) := by simp only [Rstar, N]; ring
    omega
  have hlt_bound (m : Fin N) : s + m.val * (R + 1) + R < ℓ := by
    have := hstep_bound m
    have hRs : R + 1 ≤ Rstar := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  let sigFn (m : Fin N) := blockSig G T X ρ R (s + m.val * (R + 1)) (hlt_bound m)
  have hmul_lt : (Finset.univ.image sigFn).card * q < (Finset.univ : Finset (Fin N)).card := by
    have himg : (Finset.univ.image sigFn).card ≤ M :=
      (Finset.card_le_univ _).trans (card_blockSig_le R p k)
    have hmul : (Finset.univ.image sigFn).card * q ≤ q * M := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left q himg
    rw [Finset.card_fin]
    omega
  obtain ⟨y, _, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun m hm ↦ Finset.mem_image_of_mem sigFn hm) hmul_lt
  let F : Finset (Fin N) := Finset.univ.filter fun m ↦ sigFn m = y
  have hFcard : q + 1 ≤ F.card := Nat.succ_le_of_lt hfiber
  let emb := F.orderEmbOfFin rfl
  let pick (a : Fin (q + 1)) : Fin N := emb ⟨a.val, a.isLt.trans_le hFcard⟩
  have hpick_mono : StrictMono pick := fun a b hab ↦ emb.strictMono (Fin.lt_def.mpr hab)
  have hpick_sig (a : Fin (q + 1)) : sigFn (pick a) = y :=
    (Finset.mem_filter.mp (F.orderEmbOfFin_mem rfl _)).2
  have hRs_pos : R + 1 ≤ Rstar := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨fun a ↦ s + (pick a).val * (R + 1),
    fun a ↦ ⟨Nat.le_add_right s _, hstep_bound (pick a)⟩,
    fun a b hab ↦ ?_,
    fun a b ↦ ?_⟩
  · dsimp only
    have hlt : (pick a).val + 1 ≤ (pick b).val := Nat.succ_le_of_lt (hpick_mono hab)
    have hmul : ((pick a).val + 1) * (R + 1) ≤ (pick b).val * (R + 1) :=
      Nat.mul_le_mul_right _ hlt
    have hexp : ((pick a).val + 1) * (R + 1) = (pick a).val * (R + 1) + R + 1 := by ring
    omega
  · dsimp only
    have h1 := hstep_bound (pick a)
    have h2 := hstep_bound (pick b)
    exact approxBlockL_of_blockSig_eq hR ht₂ hconstT ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ((hpick_sig a).trans (hpick_sig b).symm)

/-- **Lemma (, `fopathwidth.tex:1124–1130`)**: If every non-terminal vertex
appears in at most `Δ` bags of a path decomposition `X : Fin ℓ → Set V`, then for every `r ≥ 0`,
every non-terminal `v ∈ X j`, and every non-terminal `u ∈ B_r^G(v)`, there exists a bag `X j'`
containing `u` with `j - r * Δ ≤ j' ≤ j + r * Δ` (stated in `ℕ` as
`j.val ≤ j'.val + r * Δ ∧ j'.val ≤ j.val + r * Δ`). -/
theorem nonterminalBall_subset_block {G : _root_.SimpleGraph V} {k ℓ : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} (hPD : G.IsPathDecomposition X) {Δ : ℕ}
    (hΔ : ∀ w ∈ nonterminalSet T, bagCount X w ≤ Δ)
    (r : ℕ) {v : V} (hvT : v ∈ nonterminalSet T) {j : Fin ℓ} (hvj : v ∈ X j)
    {u : V} (huT : u ∈ nonterminalSet T) (hub : u ∈ nonterminalBallSet G T r v) :
    ∃ j' : Fin ℓ, j.val ≤ j'.val + r * Δ ∧ j'.val ≤ j.val + r * Δ ∧ u ∈ X j' := by
  obtain ⟨w, hwl, hws⟩ := ((mem_nonterminalBallSet_of_notMem hvT).mp hub).resolve_left huT
  -- Prove by induction on `r` following `fopathwidth.tex:1134–1152`.
  induction r generalizing u with
  | zero =>
    cases w with
    | nil => exact ⟨j, by simp, by simp, hvj⟩
    | cons _ _ => simp at hwl
  | succ r ih =>
    have hsplit : ∀ {a z : V} (q : G.Walk a z),
        q.length = 0 ∨ ∃ (y : V) (p : G.Walk a y) (hadj : G.Adj y z), q = p.concat hadj := by
      intro a z q; induction q with
      | nil => exact Or.inl rfl
      | @cons a b c hab q ihq =>
        rcases ihq with h0 | ⟨y, p, hyc, rfl⟩
        · cases q with
          | nil => exact Or.inr ⟨a, .nil, hab, rfl⟩
          | cons _ _ => simp at h0
        · exact Or.inr ⟨y, .cons hab p, hyc, rfl⟩
    rcases hsplit w with h0 | ⟨y, p, hyu, rfl⟩
    · cases w with
      | nil => exact ⟨j, by omega, by omega, hvj⟩
      | cons _ _ => simp at h0
    · simp only [_root_.SimpleGraph.Walk.length_concat] at hwl
      have hps : ∀ x ∈ p.support, x ∉ terminalSet T := fun x hx ↦
        hws x (by rw [_root_.SimpleGraph.Walk.support_concat]; exact List.mem_append_left _ hx)
      have hyT : y ∈ nonterminalSet T := hps y p.end_mem_support
      have hyb : y ∈ nonterminalBallSet G T r v :=
        (mem_nonterminalBallSet_of_notMem hvT).mpr (Or.inr ⟨p, by omega, hps⟩)
      obtain ⟨jy, hjy1, hjy2, hy_jy⟩ := ih hyT hyb p (by omega) hps
      obtain ⟨b, hy_b, hu_b⟩ := hPD.exists_bag_of_adj hyu
      have hr_step : (r + 1) * Δ = r * Δ + Δ := by ring
      refine ⟨b, ?_, ?_, hu_b⟩
      · by_contra hlt
        have hle : b ≤ jy := Fin.le_def.mpr (by omega)
        have hspan := span_le_bagCount hPD hle hy_b hy_jy
        have hbc := hΔ y hyT
        omega
      · by_contra hgt
        have hle : jy ≤ b := Fin.le_def.mpr (by omega)
        have hspan := span_le_bagCount hPD hle hy_jy hy_b
        have hbc := hΔ y hyT
        omega

end BlockIsomorphism

end Papers.arxiv_2210_09899
