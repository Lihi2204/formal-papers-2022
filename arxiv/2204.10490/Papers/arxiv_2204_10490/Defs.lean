module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Piercing families of
   convex sets in the plane that avoid a certain subfamily with lines", arXiv:2204.10490v1,
   https://arxiv.org/abs/2204.10490v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Transversal.CkFreePiercing
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Finset.Card
import Mathlib.Topology.MetricSpace.Basic

/-!
# Core Definitions for Line Piercing and $C(k)$-Free Planar Families

This module introduces the basic definitions from Section 1 of Daniel McGinnis,
"Piercing families of convex sets in the plane that avoid a certain subfamily with lines"
(`arXiv:2204.10490v1`):

- `IsLine`, `lineThrough`: lines in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
- `IsPiercedByLines`, `HasTrProperty`: the $T^n$ line-piercing property (bridged to
  `Convex.HasLineTransversal` for $n = 1$) and the $T(r)$ property.
- `IsTightTriple`, `IsFamilyOfTightTriples`: Holmsen's tight triple condition for planar sets.
- `IsCk`, `IsCkFree`: the $C(k)$ configuration ($k = 3$ and $k \ge 4$) and $C(k)$-free families.
- `piercingNumber`, `piercingNumberConjecture`: the piercing number $L(k)$ on families of planar
  convex bodies (`ConvexBody (EuclideanSpace ℝ (Fin 2))`) and the concluding conjecture
  $L(k) = \lceil k/2 \rceil$.

## Main declarations

- `Papers.arxiv_2204_10490.IsLine`, `Papers.arxiv_2204_10490.lineThrough`
- `Papers.arxiv_2204_10490.IsPiercedByLines`, `Papers.arxiv_2204_10490.HasTrProperty`,
  `Papers.arxiv_2204_10490.hasTrProperty_iff_forall_injective_of_exists_finset`
- `Papers.arxiv_2204_10490.IsTightTriple`,
  `Papers.arxiv_2204_10490.isTightTriple_of_isPiercedByLines_one`,
  `Papers.arxiv_2204_10490.IsFamilyOfTightTriples`,
  `Papers.arxiv_2204_10490.isFamilyOfTightTriples_iff_pairwise_ne`,
  `Papers.arxiv_2204_10490.IsCk`, `Papers.arxiv_2204_10490.IsCkFree`
- `Papers.arxiv_2204_10490.IsCk.pairwise_disjoint`,
  `Papers.arxiv_2204_10490.IsCk.not_isPiercedByLines_one`,
  `Papers.arxiv_2204_10490.isCkFree_four_of_hasTrProperty`
- `Papers.arxiv_2204_10490.piercingNumber`, `Papers.arxiv_2204_10490.piercingNumberConjecture`

## Source correspondence

- `main.tex:111`: `IsLine`, `HasTrProperty`, `hasTrProperty_iff_forall_finset`,
  `hasTrProperty_iff_forall_injective_of_exists_finset`, `IsPiercedByLines`,
  `isPiercedByLines_one_iff_hasLineTransversal`.
- `main.tex:113`: `IsTightTriple`, `isTightTriple_of_isPiercedByLines_one`,
  `IsFamilyOfTightTriples`, `isFamilyOfTightTriples_iff_pairwise_ne`.
- `main.tex:121-123`: `IsCk`.
- `main.tex:125`: `IsCk.pairwise_disjoint`.
- `main.tex:134`: `IsCkFree`.
- `main.tex:145`: `piercingNumber`.
- `main.tex:154`: `IsCk.not_isPiercedByLines_one`, `isCkFree_four_of_hasTrProperty`.
- `main.tex:308-310`: `piercingNumberConjecture`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_10490

open Set

/-! ### 1. Lines in the Euclidean plane -/

/-- An affine subspace `L` of `EuclideanSpace ℝ (Fin 2)` is a line if its direction has
`ℝ`-dimension `1`. -/
def IsLine (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Module.finrank ℝ L.direction = 1

/-- Definitional unfolding of `IsLine`. -/
lemma isLine_def (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsLine L = (Module.finrank ℝ L.direction = 1) := by
  rfl

/-- Characterization of `IsLine`. -/
@[simp, grind =]
lemma isLine_iff {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsLine L ↔ Module.finrank ℝ L.direction = 1 := by
  rfl

/-- Every line in `EuclideanSpace ℝ (Fin 2)` is nonempty. -/
lemma IsLine.nonempty {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : IsLine L) :
    (L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, L.coe_eq_bot_iff] at hemp
  rw [isLine_def, hemp, AffineSubspace.direction_bot,
    finrank_bot ℝ (EuclideanSpace ℝ (Fin 2))] at hL
  omega

/-- Every line in `EuclideanSpace ℝ (Fin 2)` is convex. -/
lemma IsLine.convex (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    Convex ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) :=
  L.convex

/-- Affine equivalences preserve lines. -/
lemma IsLine.map_affineEquiv {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : IsLine L)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    IsLine (L.map e.toAffineMap) := by
  rw [isLine_iff, AffineSubspace.map_direction]
  exact (e.linear.finrank_map_eq L.direction).trans hL

/-- The affine line passing through two points `a` and `b` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lineThrough (a b : EuclideanSpace ℝ (Fin 2)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' a (ℝ ∙ (b -ᵥ a))

/-- Definitional unfolding of `lineThrough`. -/
lemma lineThrough_def (a b : EuclideanSpace ℝ (Fin 2)) :
    lineThrough a b = AffineSubspace.mk' a (ℝ ∙ (b -ᵥ a)) := by
  rfl

/-- `lineThrough a b` is a line whenever `a ≠ b`. -/
lemma isLine_lineThrough {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    IsLine (lineThrough a b) := by
  rw [isLine_iff, lineThrough_def, AffineSubspace.direction_mk']
  exact finrank_span_singleton (vsub_ne_zero.mpr hab.symm)

/-- The first endpoint belongs to `lineThrough a b`. -/
lemma left_mem_lineThrough (a b : EuclideanSpace ℝ (Fin 2)) : a ∈ lineThrough a b :=
  AffineSubspace.self_mem_mk' a _

/-- The second endpoint belongs to `lineThrough a b`. -/
lemma right_mem_lineThrough (a b : EuclideanSpace ℝ (Fin 2)) : b ∈ lineThrough a b := by
  rw [lineThrough_def, AffineSubspace.mem_mk']
  exact Submodule.mem_span_singleton_self (b -ᵥ a)

/-- The closed segment `[a, b]` is contained in `lineThrough a b`. -/
lemma segment_subset_lineThrough (a b : EuclideanSpace ℝ (Fin 2)) :
    segment ℝ a b ⊆ (lineThrough a b : Set (EuclideanSpace ℝ (Fin 2))) :=
  (lineThrough a b).convex.segment_subset (left_mem_lineThrough a b) (right_mem_lineThrough a b)

/-- A point lies on `lineThrough a b` if and only if it has the form `(1 - t) • a + t • b`. -/
lemma mem_lineThrough_iff {a b p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ lineThrough a b ↔ ∃ t : ℝ, p = (1 - t) • a + t • b := by
  rw [lineThrough_def, AffineSubspace.mem_mk', Submodule.mem_span_singleton, vsub_eq_sub,
    vsub_eq_sub]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hp : p = a + t • (b - a) := by
      calc p = (p - a) + a := by abel
        _ = t • (b - a) + a := by rw [ht]
        _ = a + t • (b - a) := add_comm _ _
    rw [hp]
    module
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    module

/-! ### 2. Piercing numbers, $T^n$, and $T(r)$ -/

/-- A family `ℱ` of planar sets is $T^n$ (`IsPiercedByLines n ℱ`) if there exist `n` lines whose
union intersects every set in `ℱ`. -/
def IsPiercedByLines (n : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  ∃ L : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
    (∀ i, IsLine (L i)) ∧ ∀ F ∈ ℱ, ∃ i, (F ∩ (L i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty

/-- Definitional unfolding of `IsPiercedByLines`. -/
lemma isPiercedByLines_def (n : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    IsPiercedByLines n ℱ =
      (∃ L : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        (∀ i, IsLine (L i)) ∧
          ∀ F ∈ ℱ, ∃ i, (F ∩ (L i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) := by
  rfl

/-- Characterization of `IsPiercedByLines`. -/
@[simp, grind =]
lemma isPiercedByLines_iff {n : ℕ} {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))} :
    IsPiercedByLines n ℱ ↔
      ∃ L : Fin n → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        (∀ i, IsLine (L i)) ∧
          ∀ F ∈ ℱ, ∃ i, (F ∩ (L i : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  rfl

/-- Restricting to a subfamily preserves `IsPiercedByLines`. -/
lemma IsPiercedByLines.mono {n : ℕ} {ℱ 𝒢 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h : IsPiercedByLines n 𝒢) (hℱ𝒢 : ℱ ⊆ 𝒢) : IsPiercedByLines n ℱ := by
  obtain ⟨L, hL, hpierce⟩ := h
  exact ⟨L, hL, fun F hF ↦ hpierce F (hℱ𝒢 hF)⟩

/-- Monotonicity of `IsPiercedByLines` in the number of lines `n`. -/
lemma IsPiercedByLines.of_le {m n : ℕ} (hmn : m ≤ n)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))} (h : IsPiercedByLines m ℱ) :
    IsPiercedByLines n ℱ := by
  obtain ⟨L, hL, hpierce⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hℱ : ℱ = ∅ := by
      ext F
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hF
      obtain ⟨i, -⟩ := hpierce F hF
      exact Fin.elim0 i
    subst hℱ
    let L₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      lineThrough 0 (EuclideanSpace.single 0 1)
    have hL₀ : IsLine L₀ := isLine_lineThrough (by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      simp at this)
    exact ⟨fun _ ↦ L₀, fun _ ↦ hL₀, fun _ hF ↦ by cases hF⟩
  · let g : Fin n → Fin m := fun i ↦ if hi : i.1 < m then ⟨i.1, hi⟩ else ⟨0, hm⟩
    refine ⟨L ∘ g, fun i ↦ hL (g i), fun F hF ↦ ?_⟩
    obtain ⟨j, hj⟩ := hpierce F hF
    refine ⟨⟨j.1, lt_of_lt_of_le j.2 hmn⟩, ?_⟩
    simpa [g, j.2] using hj

/-- `IsPiercedByLines 1 ℱ` agrees with `Convex.HasLineTransversal` on the indexed subfamily
`ℱ`. -/
theorem isPiercedByLines_one_iff_hasLineTransversal
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    IsPiercedByLines 1 ℱ ↔
      Convex.HasLineTransversal (fun F : ℱ ↦ (F.1 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [isPiercedByLines_iff, Convex.hasLineTransversal_iff]
  constructor
  · rintro ⟨L, hL, hpierce⟩
    refine ⟨L 0, isLine_iff.mp (hL 0), fun F ↦ ?_⟩
    obtain ⟨i, hi⟩ := hpierce F.1 F.2
    fin_cases i
    exact hi
  · rintro ⟨L, hLdim, hpierce⟩
    refine ⟨fun _ ↦ L, fun _ ↦ isLine_iff.mpr hLdim, fun F hF ↦ ⟨0, hpierce ⟨F, hF⟩⟩⟩

/-- Affine equivalences preserve `IsPiercedByLines`. -/
lemma IsPiercedByLines.image_affineEquiv {n : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : IsPiercedByLines n ℱ) :
    IsPiercedByLines n ((fun F ↦ e '' F) '' ℱ) := by
  obtain ⟨L, hL, hpierce⟩ := h
  refine ⟨fun i ↦ (L i).map e.toAffineMap, fun i ↦ (hL i).map_affineEquiv e, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨i, x, hxF, hxL⟩ := hpierce F hF
  exact ⟨i, e x, ⟨x, hxF, rfl⟩, AffineSubspace.mem_map_of_mem e.toAffineMap hxL⟩

/-- Affine equivalences preserve and reflect `IsPiercedByLines`. -/
lemma isPiercedByLines_image_affineEquiv_iff {n : ℕ}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    IsPiercedByLines n ((fun F ↦ e '' F) '' ℱ) ↔ IsPiercedByLines n ℱ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineEquiv e⟩
  have hback := h.image_affineEquiv e.symm
  have heq : (fun F ↦ e.symm '' F) '' ((fun F ↦ e '' F) '' ℱ) = ℱ := by
    ext F
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩
      rwa [show e.symm '' (e '' G) = G by ext x; simp]
    · intro hF
      exact ⟨e '' F, ⟨F, hF, rfl⟩, by ext x; simp⟩
  rwa [heq] at hback

/-- A family `ℱ` of planar sets has the $T(r)$-property (`HasTrProperty r ℱ`) if every
subfamily of at most `r` sets in `ℱ` admits a line transversal. -/
abbrev HasTrProperty (r : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  Convex.HasLineTransversalProperty r ℱ

/-- Definitional unfolding of `HasTrProperty`. -/
lemma hasTrProperty_def (r : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    HasTrProperty r ℱ =
      (∀ G : Fin r → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, G i ∈ ℱ) → IsPiercedByLines 1 (Set.range G)) :=
  Convex.hasLineTransversalProperty_def r ℱ

/-- Characterization of `HasTrProperty` in terms of finite subfamilies of size at most `r`. -/
lemma hasTrProperty_iff_forall_finset {r : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))} :
    HasTrProperty r ℱ ↔
      ∀ S : Finset (Set (EuclideanSpace ℝ (Fin 2))),
        (S : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ ℱ → S.card ≤ r →
          IsPiercedByLines 1 (S : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  rw [hasTrProperty_def]
  constructor
  · intro hTr S hSℱ hcard
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · simpa using IsPiercedByLines.of_le (m := 0) (n := 1) (ℱ := ∅) (Nat.zero_le 1)
        ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun _ hF ↦ absurd hF (Set.notMem_empty _)⟩
    · let e := S.equivFin
      let G : Fin r → Set (EuclideanSpace ℝ (Fin 2)) :=
        fun i ↦ if hi : i.1 < S.card then (e.symm ⟨i.1, hi⟩).1 else s₀
      have hG_mem : ∀ i, G i ∈ ℱ := fun i ↦ by
        dsimp [G]
        split_ifs with hi
        · exact hSℱ (e.symm ⟨i.1, hi⟩).2
        · exact hSℱ hs₀
      have hG_range : (S : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ Set.range G := by
        intro s hs
        let idx := e ⟨s, hs⟩
        refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hcard⟩, ?_⟩
        dsimp [G]
        split_ifs with h
        · exact congrArg Subtype.val (e.symm_apply_apply ⟨s, hs⟩)
        · exact absurd idx.2 h
      exact (hTr G hG_mem).mono hG_range
  · intro hFin G hG
    let S : Finset (Set (EuclideanSpace ℝ (Fin 2))) := Finset.univ.image G
    have hSℱ : (S : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ ℱ := by
      intro s hs
      rw [Finset.mem_coe, Finset.mem_image] at hs
      rcases hs with ⟨i, _, rfl⟩
      exact hG i
    have hScard : S.card ≤ r :=
      Finset.card_image_le.trans (by simp)
    have hrange : Set.range G = (S : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
      ext s
      simp [S]
    rw [hrange]
    exact hFin S hSℱ hScard

/-- Characterization of `HasTrProperty` in terms of injective `r`-tuples when `ℱ` contains at
least `r` sets. -/
lemma hasTrProperty_iff_forall_injective_of_exists_finset {r : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hge : ∃ T : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      (T : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ ℱ ∧ T.card = r) :
    HasTrProperty r ℱ ↔
      ∀ G : Fin r → Set (EuclideanSpace ℝ (Fin 2)),
        Function.Injective G → (∀ i, G i ∈ ℱ) → IsPiercedByLines 1 (Set.range G) := by
  classical
  constructor
  · intro hTr G _ hG
    rw [hasTrProperty_def] at hTr
    exact hTr G hG
  · intro hinj
    rw [hasTrProperty_iff_forall_finset]
    obtain ⟨T, hTℱ, hTcard⟩ := hge
    intro S hSℱ hScard
    have hTsub : T ⊆ (T \ S) ∪ S := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_right _ hxS
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    have hcard_le : r ≤ (T \ S).card + S.card := by
      calc r = T.card := hTcard.symm
        _ ≤ ((T \ S) ∪ S).card := Finset.card_le_card hTsub
        _ = (T \ S).card + S.card := Finset.card_union_of_disjoint disjoint_sdiff_self_left
    obtain ⟨U, hUTS, hUcard⟩ :=
      Finset.exists_subset_card_eq (show r - S.card ≤ (T \ S).card by omega)
    let S' : Finset (Set (EuclideanSpace ℝ (Fin 2))) := S ∪ U
    have hdisj : Disjoint S U := disjoint_sdiff_self_right.mono_right hUTS
    have hS'card : S'.card = r := by
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      omega
    have hS'ℱ : (S' : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ ℱ := by
      intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxS | hxU
      · exact hSℱ hxS
      · exact hTℱ (Finset.mem_sdiff.mp (hUTS hxU)).1
    let e := S'.equivFin
    let G : Fin r → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ (e.symm (finCongr hS'card.symm i)).1
    have hGinj : Function.Injective G :=
      Subtype.coe_injective.comp (e.symm.injective.comp (finCongr hS'card.symm).injective)
    have hGmem : ∀ i, G i ∈ ℱ := fun i ↦ hS'ℱ (e.symm (finCongr hS'card.symm i)).2
    have hrange : (S : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ Set.range G := by
      intro x hxS
      have hxS' : x ∈ S' := Finset.mem_union_left U hxS
      refine ⟨finCongr hS'card (e ⟨x, hxS'⟩), ?_⟩
      have hcast : finCongr hS'card.symm (finCongr hS'card (e ⟨x, hxS'⟩)) = e ⟨x, hxS'⟩ := by
        ext
        simp
      dsimp [G]
      rw [hcast]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hxS'⟩)
    exact (hinj G hGinj hGmem).mono hrange

/-! ### 3. Tight triples and $C(k)$ configurations -/

/-- Three planar sets `F₁, F₂, F₃` form a tight triple if
`conv(F₁ ∪ F₂) ∩ conv(F₂ ∪ F₃) ∩ conv(F₃ ∪ F₁) ≠ ∅`. -/
def IsTightTriple (F₁ F₂ F₃ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (convexHull ℝ (F₁ ∪ F₂) ∩ convexHull ℝ (F₂ ∪ F₃) ∩ convexHull ℝ (F₃ ∪ F₁)).Nonempty

/-- Definitional unfolding of `IsTightTriple`. -/
lemma isTightTriple_def (F₁ F₂ F₃ : Set (EuclideanSpace ℝ (Fin 2))) :
    IsTightTriple F₁ F₂ F₃ =
      (convexHull ℝ (F₁ ∪ F₂) ∩ convexHull ℝ (F₂ ∪ F₃) ∩ convexHull ℝ (F₃ ∪ F₁)).Nonempty := by
  rfl

/-- A family `ℱ` of planar sets is a family of tight triples if every three sets in `ℱ` form a
tight triple. -/
abbrev IsFamilyOfTightTriples (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  Convex.IsFamilyOfTightTriples ℱ

/-- Definitional unfolding of `IsFamilyOfTightTriples`. -/
lemma isFamilyOfTightTriples_def (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    IsFamilyOfTightTriples ℱ =
      (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∀ F₃ ∈ ℱ, IsTightTriple F₁ F₂ F₃) :=
  Convex.isFamilyOfTightTriples_def ℱ

/-- For families of nonempty sets, `IsFamilyOfTightTriples` reduces to checking triples of
pairwise distinct sets. -/
lemma isFamilyOfTightTriples_iff_pairwise_ne {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hne : ∀ F ∈ ℱ, F.Nonempty) :
    IsFamilyOfTightTriples ℱ ↔
      ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∀ F₃ ∈ ℱ,
        F₁ ≠ F₂ → F₂ ≠ F₃ → F₃ ≠ F₁ → IsTightTriple F₁ F₂ F₃ := by
  rw [isFamilyOfTightTriples_def]
  refine ⟨fun h F₁ h1 F₂ h2 F₃ h3 _ _ _ ↦ h F₁ h1 F₂ h2 F₃ h3, fun h F₁ h1 F₂ h2 F₃ h3 ↦ ?_⟩
  rw [isTightTriple_def]
  by_cases h12 : F₁ = F₂
  · obtain ⟨x, hx⟩ := hne F₁ h1
    rw [← h12]
    exact ⟨x, ⟨subset_convexHull ℝ _ (Or.inl hx), subset_convexHull ℝ _ (Or.inl hx)⟩,
      subset_convexHull ℝ _ (Or.inr hx)⟩
  · by_cases h23 : F₂ = F₃
    · obtain ⟨x, hx⟩ := hne F₂ h2
      rw [← h23]
      exact ⟨x, ⟨subset_convexHull ℝ _ (Or.inr hx), subset_convexHull ℝ _ (Or.inl hx)⟩,
        subset_convexHull ℝ _ (Or.inl hx)⟩
    · by_cases h31 : F₃ = F₁
      · obtain ⟨x, hx⟩ := hne F₁ h1
        rw [h31]
        exact ⟨x, ⟨subset_convexHull ℝ _ (Or.inl hx), subset_convexHull ℝ _ (Or.inr hx)⟩,
          subset_convexHull ℝ _ (Or.inl hx)⟩
      · rw [← isTightTriple_def]
        exact h F₁ h1 F₂ h2 F₃ h3 h12 h23 h31

/-- Cyclic successor `(i + 1) mod k` on `Fin k`. -/
abbrev cyclicSucc {k : ℕ} (i : Fin k) : Fin k :=
  Convex.ckCyclicSucc i

/-- Value of `cyclicSucc i`. -/
@[grind =]
lemma cyclicSucc_val {k : ℕ} (i : Fin k) : (cyclicSucc i).1 = (i.1 + 1) % k :=
  Convex.ckCyclicSucc_val i

/-- For `2 ≤ k`, `cyclicSucc i` agrees with `i + 1` in `Fin k`. -/
lemma cyclicSucc_eq_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) :
    cyclicSucc i = i + 1 :=
  Convex.ckCyclicSucc_eq_add_one hk i

/-- An ordered `k`-tuple `F : Fin k → Set (EuclideanSpace ℝ (Fin 2))` forms a $C(k)$ if:
- for `k = 3`: the three sets are distinct and pairwise disjoint, and not a tight triple;
- for `k ≥ 4`: the `k` sets are distinct and `conv(F i ∪ F (i + 1))` is disjoint from
  `conv(F j ∪ F (j + 1))` whenever `{i, i + 1} ∩ {j, j + 1} = ∅` (indices modulo `k`). -/
abbrev IsCk (k : ℕ) (F : Fin k → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Convex.IsCkConfig k F

/-- Simplification of `IsCk` at `k = 3`. -/
lemma isCk_three_iff (F : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))) :
    IsCk 3 F ↔
      Function.Injective F ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
        ¬ IsTightTriple (F 0) (F 1) (F 2) :=
  Convex.isCkConfig_three_iff

/-- Characterization of `IsCk` for `4 ≤ k`. -/
lemma isCk_of_four_le_iff {k : ℕ} (hk : 4 ≤ k) (F : Fin k → Set (EuclideanSpace ℝ (Fin 2))) :
    IsCk k F ↔
      Function.Injective F ∧
        ∀ i j : Fin k,
          Disjoint ({i, cyclicSucc i} : Finset (Fin k))
            ({j, cyclicSucc j} : Finset (Fin k)) →
          Disjoint (convexHull ℝ (F i ∪ F (cyclicSucc i)))
            (convexHull ℝ (F j ∪ F (cyclicSucc j))) :=
  Convex.isCkConfig_of_four_le_iff hk

/-- Characterization of `IsCk` for `4 ≤ k` using `i + 1` when `[NeZero k]` is available. -/
lemma isCk_of_four_le_iff_add {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    (F : Fin k → Set (EuclideanSpace ℝ (Fin 2))) :
    IsCk k F ↔
      Function.Injective F ∧
        ∀ i j : Fin k,
          Disjoint ({i, i + 1} : Finset (Fin k)) ({j, j + 1} : Finset (Fin k)) →
          Disjoint (convexHull ℝ (F i ∪ F (i + 1))) (convexHull ℝ (F j ∪ F (j + 1))) :=
  Convex.isCkConfig_of_four_le_iff_add hk

/-- A family `ℱ` of planar sets is $C(k)$-free if it contains no $C(k)$ as a subfamily. -/
abbrev IsCkFree (k : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  Convex.IsCkFree k ℱ

/-- Definitional unfolding of `IsCkFree`. -/
lemma isCkFree_def (k : ℕ) (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    IsCkFree k ℱ =
      (¬ ∃ F : Fin k → Set (EuclideanSpace ℝ (Fin 2)), (∀ i, F i ∈ ℱ) ∧ IsCk k F) :=
  Convex.isCkFree_def k ℱ

/-- Monotonicity of `IsCkFree` under taking subfamilies. -/
lemma IsCkFree.mono {k : ℕ} {ℱ 𝒢 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (h𝒢 : IsCkFree k 𝒢) (hsub : ℱ ⊆ 𝒢) : IsCkFree k ℱ :=
  Convex.IsCkFree.mono h𝒢 hsub

/-- Any `IsCk k F` forces `3 ≤ k`. -/
lemma IsCk.three_le {k : ℕ} {F : Fin k → Set (EuclideanSpace ℝ (Fin 2))} (hF : IsCk k F) :
    3 ≤ k :=
  Convex.IsCkConfig.three_le hF

/-- Affine equivalences preserve `IsCk`. -/
lemma IsCk.image_affineEquiv {k : ℕ} {F : Fin k → Set (EuclideanSpace ℝ (Fin 2))}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (hF : IsCk k F) :
    IsCk k (fun i ↦ e '' F i) :=
  Convex.IsCkConfig.image_affineEquiv e hF

/-- Affine equivalences preserve and reflect `IsCkFree`. -/
lemma isCkFree_image_affineEquiv_iff {k : ℕ}
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))) :
    IsCkFree k ((fun F ↦ e '' F) '' ℱ) ↔ IsCkFree k ℱ :=
  Convex.isCkFree_image_affineEquiv_iff e ℱ

private def finShift {k : ℕ} (a : Fin k) (d : ℕ) : Fin k :=
  ⟨(a.1 + d) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

private def finNeg {k : ℕ} (a : Fin k) : Fin k :=
  ⟨(k - a.1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

private lemma finShift_zero {k : ℕ} (a : Fin k) : finShift a 0 = a := by
  ext
  simp [finShift, Nat.mod_eq_of_lt a.isLt]

private lemma finShift_add {k : ℕ} (a : Fin k) (m n : ℕ) :
    finShift (finShift a m) n = finShift a (m + n) := by
  ext
  simp [finShift, Nat.add_assoc]

private lemma finShift_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (a : Fin k) :
    finShift a 1 = a + 1 := by
  ext
  simp [finShift, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k)]

private lemma finShift_pred_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (a : Fin k) :
    finShift a (k - 1) + 1 = a := by
  rw [← finShift_one hk, finShift_add]
  ext
  simp [finShift, show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt a.isLt]

private lemma finNeg_finNeg {k : ℕ} (a : Fin k) : finNeg (finNeg a) = a := by
  ext
  change (k - (k - a.1) % k) % k = a.1
  rcases Nat.eq_zero_or_pos a.1 with h0 | hpos
  · simp [h0]
  · have hlt : k - a.1 < k := by omega
    rw [Nat.mod_eq_of_lt hlt, show k - (k - a.1) = a.1 by omega, Nat.mod_eq_of_lt a.isLt]

private lemma finShift_pred_eq_of_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) {x y : Fin k}
    (h : x + 1 = y) : x = finShift y (k - 1) := by
  have hx : finShift x 1 = y := by rwa [finShift_one hk]
  rw [← hx, finShift_add]
  ext
  simp [finShift, show 1 + (k - 1) = k by omega, Nat.mod_eq_of_lt x.isLt]

private lemma finNeg_shift_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (u : Fin k) :
    finNeg (u + 1) + 1 = finNeg u := by
  rw [← finShift_one hk u, ← finShift_one hk (finNeg _)]
  ext
  simp only [finShift, finNeg]
  have hu : u.1 < k := u.isLt
  by_cases hlast : u.1 + 1 = k
  · have h0 : (u.1 + 1) % k = 0 := by rw [hlast, Nat.mod_self]
    have hneg : (k - u.1) % k = k - u.1 := Nat.mod_eq_of_lt (by omega)
    rw [h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < k), hneg]
    omega
  · have hlt1 : u.1 + 1 < k := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    have hlt2 : k - (u.1 + 1) < k := by omega
    rw [Nat.mod_eq_of_lt hlt2, show k - (u.1 + 1) + 1 = k - u.1 by omega]

private lemma finShift_inj {k : ℕ} (a : Fin k) {d₁ d₂ : ℕ} (hd₁ : d₁ < k) (hd₂ : d₂ < k)
    (h : finShift a d₁ = finShift a d₂) : d₁ = d₂ := by
  have hv : (a.1 + d₁) % k = (a.1 + d₂) % k := congrArg Fin.val h
  have ha : a.1 < k := a.isLt
  rcases lt_or_ge (a.1 + d₁) k with h1 | h1 <;> rcases lt_or_ge (a.1 + d₂) k with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
  · rw [Nat.mod_eq_of_lt h1, show a.1 + d₂ = k + (a.1 + d₂ - k) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_of_lt h2, show a.1 + d₁ = k + (a.1 + d₁ - k) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [show a.1 + d₁ = k + (a.1 + d₁ - k) by omega,
      show a.1 + d₂ = k + (a.1 + d₂ - k) by omega,
      Nat.add_mod_left, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma finShift_sub_eq {k : ℕ} (a b : Fin k) :
    finShift a ((b.1 + k - a.1) % k) = b := by
  ext
  change (a.1 + (b.1 + k - a.1) % k) % k = b.1
  have ha : a.1 < k := a.isLt
  have hb : b.1 < k := b.isLt
  by_cases h : a.1 ≤ b.1
  · have hk : b.1 + k - a.1 = k + (b.1 - a.1) := by omega
    have hm : (b.1 - a.1) % k = b.1 - a.1 := Nat.mod_eq_of_lt (by omega)
    rw [hk, Nat.add_mod_left, hm, show a.1 + (b.1 - a.1) = b.1 by omega, Nat.mod_eq_of_lt hb]
  · have hlt : (b.1 + k - a.1) % k = b.1 + k - a.1 := Nat.mod_eq_of_lt (by omega)
    rw [hlt, show a.1 + (b.1 + k - a.1) = k + b.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hb]

private lemma finShift_disjoint_pair {k : ℕ} [NeZero k] (hk : 4 ≤ k) (a : Fin k) {m : ℕ}
    (hm2 : 2 ≤ m) (hmk : m + 1 ≤ k - 1) :
    Disjoint ({a, a + 1} : Finset (Fin k))
      {finShift a m, finShift a m + 1} := by
  rw [← finShift_one (by omega : 2 ≤ k) a, ← finShift_one (by omega : 2 ≤ k) (finShift a m),
    finShift_add, Finset.disjoint_left]
  intro z hz₁ hz₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
  have h1 : z = finShift a 0 ∨ z = finShift a 1 := by
    simpa [finShift_zero] using hz₁
  rcases h1 with rfl | rfl <;> rcases hz₂ with hz₂ | hz₂
  · exact absurd (finShift_inj a (by omega) (by omega) hz₂) (by omega)
  · exact absurd (finShift_inj a (by omega) (by omega) hz₂) (by omega)
  · exact absurd (finShift_inj a (by omega) (by omega) hz₂) (by omega)
  · exact absurd (finShift_inj a (by omega) (by omega) hz₂) (by omega)

private lemma fin_disjoint_pair_of_ne {k : ℕ} [NeZero k] (hk : 4 ≤ k) {i j : Fin k}
    (hij : i ≠ j) :
    Disjoint ({finShift i (k - 1), finShift i (k - 1) + 1} : Finset (Fin k)) {j, j + 1} ∨
      Disjoint ({i, i + 1} : Finset (Fin k)) {finShift j (k - 1), finShift j (k - 1) + 1} ∨
      Disjoint ({i, i + 1} : Finset (Fin k)) {j, j + 1} := by
  let d : ℕ := (j.1 + k - i.1) % k
  have hd_lt : d < k := Nat.mod_lt _ (by omega)
  have hj_eq : finShift i d = j := finShift_sub_eq i j
  have hd0 : d ≠ 0 := fun h ↦ hij (by rw [← hj_eq, h, finShift_zero])
  by_cases hd1 : d = 1
  · left
    have heq : j = finShift (finShift i (k - 1)) 2 := by
      rw [← hj_eq, hd1, finShift_add]
      ext
      change (i.1 + 1) % k = (i.1 + (k - 1 + 2)) % k
      rw [show k - 1 + 2 = k + 1 by omega, show i.1 + (k + 1) = k + (i.1 + 1) by omega,
        Nat.add_mod_left]
    rw [heq]
    exact finShift_disjoint_pair hk (finShift i (k - 1)) (by omega) (by omega)
  · by_cases hdkm1 : d = k - 1
    · right; left
      have heq : finShift j (k - 1) = finShift i (k - 2) := by
        rw [← hj_eq, hdkm1, finShift_add]
        ext
        change (i.1 + ((k - 1) + (k - 1))) % k = (i.1 + (k - 2)) % k
        rw [show (k - 1) + (k - 1) = k + (k - 2) by omega,
          show i.1 + (k + (k - 2)) = k + (i.1 + (k - 2)) by omega, Nat.add_mod_left]
      rw [heq]
      exact finShift_disjoint_pair hk i (by omega) (by omega)
    · right; right
      rw [← hj_eq]
      exact finShift_disjoint_pair hk i (by omega) (by omega)

/-- Every $C(k)$ (`3 ≤ k`) consists of pairwise disjoint sets (`main.tex:125`). -/
theorem IsCk.pairwise_disjoint {k : ℕ} {F : Fin k → Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsCk k F) : Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by
  rcases eq_or_ne k 3 with rfl | hk3
  · exact ((isCk_three_iff F).mp hF).2.1
  · have hk4 : 4 ≤ k := by
      have := hF.three_le
      omega
    have : NeZero k := ⟨by omega⟩
    have hdisj := ((isCk_of_four_le_iff_add hk4 F).mp hF).2
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hsub_left : ∀ r : Fin k, F r ⊆ convexHull ℝ (F r ∪ F (r + 1)) := fun r ↦
      (Set.subset_union_left.trans (subset_convexHull ℝ _))
    have hsub_right : ∀ r : Fin k, F (r + 1) ⊆ convexHull ℝ (F r ∪ F (r + 1)) := fun r ↦
      (Set.subset_union_right.trans (subset_convexHull ℝ _))
    rcases fin_disjoint_pair_of_ne hk4 hij with hd | hd | hd
    · have hx1 : x ∈ F (finShift i (k - 1) + 1) := by
        rwa [finShift_pred_add_one (by omega : 2 ≤ k)]
      exact (Set.disjoint_left.mp (hdisj (finShift i (k - 1)) j hd)
        (hsub_right (finShift i (k - 1)) hx1)) (hsub_left j hxj)
    · have hx2 : x ∈ F (finShift j (k - 1) + 1) := by
        rwa [finShift_pred_add_one (by omega : 2 ≤ k)]
      exact (Set.disjoint_left.mp (hdisj i (finShift j (k - 1)) hd) (hsub_left i hxi))
        (hsub_right (finShift j (k - 1)) hx2)
    · exact (Set.disjoint_left.mp (hdisj i j hd) (hsub_left i hxi)) (hsub_left j hxj)

private lemma mem_convexHull_of_between_on_line {a b c : EuclideanSpace ℝ (Fin 2)}
    {p₀ v : EuclideanSpace ℝ (Fin 2)} {ta tb tc : ℝ}
    (ha : a = p₀ + ta • v) (hb : b = p₀ + tb • v) (hc : c = p₀ + tc • v)
    (hac : ta ≤ tb) (hbc : tb ≤ tc) {A C : Set (EuclideanSpace ℝ (Fin 2))}
    (haA : a ∈ A) (hcC : c ∈ C) : b ∈ convexHull ℝ (A ∪ C) := by
  by_cases htac : ta = tc
  · have htab : tb = ta := le_antisymm (hbc.trans_eq htac.symm) hac
    have hba : b = a := by rw [hb, ha, htab]
    rw [hba]
    exact subset_convexHull ℝ _ (Or.inl haA)
  · have hlt : ta < tc := lt_of_le_of_ne (hac.trans hbc) htac
    have hdenom : 0 < tc - ta := sub_pos.mpr hlt
    let s : ℝ := (tb - ta) / (tc - ta)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hac) hdenom.le
    have hs1 : s ≤ 1 := (div_le_one hdenom).mpr (by linarith)
    have hb_comb : (1 - s) • a + s • c = b := by
      rw [ha, hc, hb]
      have hcoord : (1 - s) * ta + s * tc = tb := by
        dsimp [s]
        field_simp [hdenom.ne']
        ring
      calc
        (1 - s) • (p₀ + ta • v) + s • (p₀ + tc • v)
            = ((1 - s) + s) • p₀ + ((1 - s) * ta + s * tc) • v := by module
        _ = p₀ + tb • v := by rw [sub_add_cancel, one_smul, hcoord]
    rw [← hb_comb]
    exact (convex_convexHull ℝ (A ∪ C)).segment_subset
      (subset_convexHull ℝ _ (Or.inl haA))
      (subset_convexHull ℝ _ (Or.inr hcC))
      ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, by ring, rfl⟩

private lemma exists_intersecting_nonadjacent_edges {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    (t : Fin k → ℝ) :
    ∃ u v : Fin k, Disjoint ({u, u + 1} : Finset (Fin k)) {v, v + 1} ∧
      ∃ r ∈ ({u, u + 1} : Finset (Fin k)),
        min (t v) (t (v + 1)) ≤ t r ∧ t r ≤ max (t v) (t (v + 1)) := by
  classical
  suffices hmain : ∀ s : Fin k → ℝ,
      ∀ a : Fin k, (∀ i, s a ≤ s i) → s (finShift a (k - 1)) ≤ s (a + 1) →
        ∃ u v : Fin k, Disjoint ({u, u + 1} : Finset (Fin k)) {v, v + 1} ∧
          ∃ r ∈ ({u, u + 1} : Finset (Fin k)),
            min (s v) (s (v + 1)) ≤ s r ∧ s r ≤ max (s v) (s (v + 1)) by
    obtain ⟨a, -, ha⟩ := Finset.univ.exists_min_image t Finset.univ_nonempty
    rcases le_total (t (finShift a (k - 1))) (t (a + 1)) with hle | hle
    · exact hmain t a (fun i ↦ ha i (Finset.mem_univ i)) hle
    · let t' : Fin k → ℝ := fun i ↦ t (finNeg i)
      have ha' : ∀ i, t' (finNeg a) ≤ t' i := fun i ↦ by
        simpa [t', finNeg_finNeg] using ha (finNeg i) (Finset.mem_univ _)
      have hpred_eq : finNeg (a + 1) = finShift (finNeg a) (k - 1) :=
        finShift_pred_eq_of_add_one (by omega : 2 ≤ k) (finNeg_shift_one (by omega : 2 ≤ k) a)
      have hsucc_eq : finNeg (finShift a (k - 1)) = finNeg a + 1 := by
        have h1 : finNeg (finShift a (k - 1) + 1) + 1 = finNeg (finShift a (k - 1)) :=
          finNeg_shift_one (by omega : 2 ≤ k) (finShift a (k - 1))
        rw [finShift_pred_add_one (by omega : 2 ≤ k)] at h1
        exact h1.symm
      have hle' : t' (finShift (finNeg a) (k - 1)) ≤ t' (finNeg a + 1) := by
        simpa [t', ← hpred_eq, ← hsucc_eq, finNeg_finNeg] using hle
      obtain ⟨u, v, hdisj, r, hr, hmin, hmax⟩ := hmain t' (finNeg a) ha' hle'
      have hmem_pair : ∀ x w : Fin k,
          x ∈ ({finNeg (w + 1), finNeg (w + 1) + 1} : Finset (Fin k)) →
          finNeg x ∈ ({w, w + 1} : Finset (Fin k)) := fun x w hx ↦ by
        rw [finNeg_shift_one (by omega : 2 ≤ k)] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · right; exact finNeg_finNeg _
        · left; exact finNeg_finNeg _
      refine ⟨finNeg (u + 1), finNeg (v + 1), ?_, finNeg r, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left] at hdisj ⊢
        intro z hz₁ hz₂
        exact hdisj (hmem_pair z u hz₁) (hmem_pair z v hz₂)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢
        rcases hr with rfl | rfl
        · right; rw [finNeg_shift_one (by omega : 2 ≤ k)]
        · left; rfl
      · rw [finNeg_shift_one (by omega : 2 ≤ k)]
        simpa [t', min_comm, finNeg_finNeg] using hmin
      · rw [finNeg_shift_one (by omega : 2 ≤ k)]
        simpa [t', max_comm, finNeg_finNeg] using hmax
  intro s a ha hnext
  obtain ⟨b, -, hb⟩ := Finset.univ.exists_max_image s Finset.univ_nonempty
  have hba : s (a + 1) ≤ s b := hb (a + 1) (Finset.mem_univ _)
  rcases eq_or_lt_of_le hba with heq | hlt
  · refine ⟨finShift a 2, a, (finShift_disjoint_pair hk a (by omega) (by omega)).symm,
      finShift a 2, by simp, ?_, ?_⟩
    · exact min_le_of_left_le (ha (finShift a 2))
    · exact ((hb (finShift a 2) (Finset.mem_univ _)).trans_eq heq.symm).trans (le_max_right _ _)
  · let d : ℕ := (b.1 + k - a.1) % k
    have hd_lt : d < k := Nat.mod_lt _ (by omega)
    have hbd_eq : finShift a d = b := finShift_sub_eq a b
    have hba0 : b ≠ a := fun h ↦ by rw [h] at hlt; linarith [ha (a + 1)]
    have hba1 : b ≠ a + 1 := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    have hbam1 : b ≠ finShift a (k - 1) := fun h ↦ by rw [h] at hlt; linarith [hnext]
    have hd0 : d ≠ 0 := fun h ↦ hba0 (by rw [← hbd_eq, h, finShift_zero])
    have hd1 : d ≠ 1 := fun h ↦ hba1 (by rw [← hbd_eq, h, finShift_one (by omega : 2 ≤ k)])
    have hdkm1 : d ≠ k - 1 := fun h ↦ hbam1 (by rw [← hbd_eq, h])
    have hd2 : 2 ≤ d := by omega
    have hdk2 : d ≤ k - 2 := by omega
    let Q : ℕ → Prop := fun m ↦ d < m ∧ m ≤ k - 1 ∧ s (finShift a m) ≤ s (a + 1)
    have hQex : ∃ m, Q m := ⟨k - 1, by omega, le_rfl, hnext⟩
    let m₀ := Nat.find hQex
    have hm₀ : Q m₀ := Nat.find_spec hQex
    let m := m₀ - 1
    have hm_ge : d ≤ m := by omega
    have hm_le : m + 1 ≤ k - 1 := by omega
    have hm_gt : s (a + 1) < s (finShift a m) := by
      rcases eq_or_lt_of_le hm_ge with hdm_eq | hdm
      · simpa [← hdm_eq, hbd_eq] using hlt
      · by_contra hle
        push Not at hle
        exact Nat.find_min hQex (by omega : m < m₀) ⟨hdm, by omega, hle⟩
    have hm_next : s (finShift a m + 1) ≤ s (a + 1) := by
      have heq : finShift a m + 1 = finShift a m₀ := by
        rw [← finShift_one (by omega : 2 ≤ k), finShift_add, show m + 1 = m₀ by omega]
      rw [heq]
      exact hm₀.2.2
    refine ⟨a, finShift a m, finShift_disjoint_pair hk a (by omega) hm_le, a + 1, by simp, ?_, ?_⟩
    · exact min_le_of_right_le hm_next
    · exact le_max_of_le_left hm_gt.le

private lemma mem_convexHull_union_symm_on_line {p₀ v : EuclideanSpace ℝ (Fin 2)}
    {F : Fin 3 → Set (EuclideanSpace ℝ (Fin 2))} {x : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {t : Fin 3 → ℝ} (hxF : ∀ i, x i ∈ F i) (hxt : ∀ i, x i = p₀ + t i • v)
    {a b c : Fin 3} (hab : t a ≤ t b) (hbc : t b ≤ t c) :
    x b ∈ convexHull ℝ (F c ∪ F a) := by
  rw [Set.union_comm]
  exact mem_convexHull_of_between_on_line (hxt a) (hxt b) (hxt c) hab hbc (hxF a) (hxF c)

private lemma exists_origin_dir_of_isLine {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsLine L) :
    ∃ p₀ v : EuclideanSpace ℝ (Fin 2), ∀ p ∈ L, ∃ t : ℝ, p = p₀ + t • v := by
  obtain ⟨p₀, hp₀⟩ := hL.nonempty
  have hne_bot : L.direction ≠ ⊥ := fun h ↦ by
    have hfr := hL
    rw [isLine_def, h, finrank_bot ℝ (EuclideanSpace ℝ (Fin 2))] at hfr
    omega
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hv_span : L.direction = ℝ ∙ v := by
    have hfin : FiniteDimensional ℝ L.direction := FiniteDimensional.of_finrank_eq_succ hL
    exact (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL))
      (by rw [finrank_span_singleton hv0]; exact hL.symm)).symm
  refine ⟨p₀, v, fun p hp ↦ ?_⟩
  have hdir : p -ᵥ p₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hp hp₀
  rw [hv_span, Submodule.mem_span_singleton] at hdir
  obtain ⟨t, ht⟩ := hdir
  refine ⟨t, ?_⟩
  rw [vsub_eq_sub] at ht
  calc p = p₀ + (p - p₀) := by abel
    _ = p₀ + t • v := by rw [ht]

/-- If three planar sets admit a line transversal, then they form a tight triple
(`main.tex:113`). -/
theorem isTightTriple_of_isPiercedByLines_one
    {F₁ F₂ F₃ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsPiercedByLines 1 ({F₁, F₂, F₃} : Set (Set (EuclideanSpace ℝ (Fin 2))))) :
    IsTightTriple F₁ F₂ F₃ := by
  obtain ⟨L, hL, hpierce⟩ := isPiercedByLines_iff.mp h
  obtain ⟨p₀, v, hcoord⟩ := exists_origin_dir_of_isLine (hL 0)
  let F : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) := ![F₁, F₂, F₃]
  have hmem_F : ∀ i : Fin 3, ∃ x ∈ F i, ∃ t : ℝ, x = p₀ + t • v := fun i ↦ by
    have hi : F i ∈ ({F₁, F₂, F₃} : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
      fin_cases i <;> simp [F]
    obtain ⟨j, x, hxF, hxL⟩ := hpierce (F i) hi
    fin_cases j
    obtain ⟨t, ht⟩ := hcoord x hxL
    exact ⟨x, hxF, t, ht⟩
  choose x hxF t hxt using hmem_F
  have hmem : ∀ {a b c : Fin 3}, t a ≤ t b → t b ≤ t c →
      x b ∈ convexHull ℝ (F a ∪ F c) := fun {a b c} hab hbc ↦
    mem_convexHull_of_between_on_line (hxt a) (hxt b) (hxt c) hab hbc (hxF a) (hxF c)
  have hmem' : ∀ {a b c : Fin 3}, t a ≤ t b → t b ≤ t c →
      x b ∈ convexHull ℝ (F c ∪ F a) := fun {a b c} hab hbc ↦
    mem_convexHull_union_symm_on_line hxF hxt hab hbc
  rw [isTightTriple_def]
  change (convexHull ℝ (F 0 ∪ F 1) ∩ convexHull ℝ (F 1 ∪ F 2) ∩
    convexHull ℝ (F 2 ∪ F 0)).Nonempty
  rcases le_total (t 0) (t 1) with h01 | h10
  · rcases le_total (t 1) (t 2) with h12 | h21
    · exact ⟨x 1, ⟨subset_convexHull ℝ _ (Or.inr (hxF 1)),
        subset_convexHull ℝ _ (Or.inl (hxF 1))⟩, hmem' h01 h12⟩
    · rcases le_total (t 0) (t 2) with h02 | h20
      · exact ⟨x 2, ⟨hmem h02 h21, subset_convexHull ℝ _ (Or.inr (hxF 2))⟩,
          subset_convexHull ℝ _ (Or.inl (hxF 2))⟩
      · exact ⟨x 0, ⟨subset_convexHull ℝ _ (Or.inl (hxF 0)), hmem' h20 h01⟩,
          subset_convexHull ℝ _ (Or.inr (hxF 0))⟩
  · rcases le_total (t 0) (t 2) with h02 | h20
    · exact ⟨x 0, ⟨subset_convexHull ℝ _ (Or.inl (hxF 0)), hmem h10 h02⟩,
        subset_convexHull ℝ _ (Or.inr (hxF 0))⟩
    · rcases le_total (t 1) (t 2) with h12 | h21
      · exact ⟨x 2, ⟨hmem' h12 h20, subset_convexHull ℝ _ (Or.inr (hxF 2))⟩,
          subset_convexHull ℝ _ (Or.inl (hxF 2))⟩
      · exact ⟨x 1, ⟨subset_convexHull ℝ _ (Or.inr (hxF 1)),
          subset_convexHull ℝ _ (Or.inl (hxF 1))⟩, hmem h21 h10⟩

/-- Every $C(k)$ (`3 ≤ k`) fails to admit a line transversal (`main.tex:113, 154`). -/
theorem IsCk.not_isPiercedByLines_one {k : ℕ} {F : Fin k → Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsCk k F) :
    ¬ IsPiercedByLines 1 (Set.range F) := by
  rintro hline
  rcases eq_or_ne k 3 with rfl | hk3
  · have hntight : ¬ IsTightTriple (F 0) (F 1) (F 2) := ((isCk_three_iff F).mp hF).2.2
    apply hntight
    apply isTightTriple_of_isPiercedByLines_one
    refine hline.mono ?_
    intro G hG
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hG
    rcases hG with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · obtain ⟨L, hL, hpierce⟩ := isPiercedByLines_iff.mp hline
    obtain ⟨p₀, v, hcoord⟩ := exists_origin_dir_of_isLine (hL 0)
    have hmem_F : ∀ i : Fin k, ∃ x ∈ F i, ∃ t : ℝ, x = p₀ + t • v := fun i ↦ by
      obtain ⟨j, x, hxF, hxL⟩ := hpierce (F i) ⟨i, rfl⟩
      fin_cases j
      obtain ⟨t, ht⟩ := hcoord x hxL
      exact ⟨x, hxF, t, ht⟩
    choose x hxF t hxt using hmem_F
    have hk4 : 4 ≤ k := by
      have := hF.three_le
      omega
    have : NeZero k := ⟨by omega⟩
    have hdisj := ((isCk_of_four_le_iff_add hk4 F).mp hF).2
    obtain ⟨u, v', huv_disj, r, hr, hmin, hmax⟩ := exists_intersecting_nonadjacent_edges hk4 t
    have hxr_u : x r ∈ convexHull ℝ (F u ∪ F (u + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact subset_convexHull ℝ _ (Or.inl (hxF r))
      · exact subset_convexHull ℝ _ (Or.inr (hxF (u + 1)))
    have hxr_v : x r ∈ convexHull ℝ (F v' ∪ F (v' + 1)) := by
      rcases le_total (t v') (t (v' + 1)) with hle | hle
      · rw [min_eq_left hle] at hmin
        rw [max_eq_right hle] at hmax
        exact mem_convexHull_of_between_on_line (hxt v') (hxt r) (hxt (v' + 1)) hmin hmax
          (hxF v') (hxF (v' + 1))
      · rw [min_eq_right hle] at hmin
        rw [max_eq_left hle] at hmax
        rw [Set.union_comm]
        exact mem_convexHull_of_between_on_line (hxt (v' + 1)) (hxt r) (hxt v') hmin hmax
          (hxF (v' + 1)) (hxF v')
    exact Set.disjoint_left.mp (hdisj u v' huv_disj) hxr_u hxr_v

/-- Any planar family with the $T(4)$-property is $C(4)$-free (`main.tex:154`). -/
theorem isCkFree_four_of_hasTrProperty {ℱ : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hT4 : HasTrProperty 4 ℱ) :
    IsCkFree 4 ℱ := by
  rw [hasTrProperty_def] at hT4
  rw [isCkFree_def]
  rintro ⟨F, hF, hC4⟩
  exact IsCk.not_isPiercedByLines_one hC4 (hT4 F hF)

/-! ### 4. The piercing number $L(k)$ and concluding conjecture -/

/-- The piercing number $L(k)$: the smallest natural number `n` such that every $C(k)$-free
family of planar convex bodies (`ConvexBody (EuclideanSpace ℝ (Fin 2))`) is pierced by `n`
lines (`main.tex:145`). -/
noncomputable abbrev piercingNumber (k : ℕ) : ℕ :=
  Convex.ckFreePiercingNumber k

/-- Definitional unfolding of `piercingNumber`. -/
lemma piercingNumber_def (k : ℕ) :
    piercingNumber k =
      sInf {n : ℕ | ∀ ℱ : Set (ConvexBody (EuclideanSpace ℝ (Fin 2))),
        IsCkFree k ((↑) '' ℱ) → IsPiercedByLines n ((↑) '' ℱ)} :=
  Convex.ckFreePiercingNumber_def k

/-- Concluding conjecture (`main.tex:308-310`): for every `k ≥ 4`,
$L(k) = \lceil k/2 \rceil$. -/
abbrev piercingNumberConjecture : Prop :=
  Convex.CkFreePiercingConjecture

/-- Definitional unfolding of `piercingNumberConjecture`. -/
lemma piercingNumberConjecture_def :
    piercingNumberConjecture =
      (∀ k : ℕ, 4 ≤ k → piercingNumber k = Nat.ceil ((k : ℝ) / 2)) :=
  Convex.ckFreePiercingConjecture_def

end Papers.arxiv_2204_10490
