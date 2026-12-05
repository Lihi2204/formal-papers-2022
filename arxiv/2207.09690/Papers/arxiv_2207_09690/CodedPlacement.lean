module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianzhang Wu, Minquan Cheng, Li Chen,
   Congduan Li, Zifan Shi, "Design of Coded Caching Schemes with Linear Subpacketizations Based
   on Injective Arc Coloring of Regular Digraphs", arXiv:2207.09690 (v1),
   https://arxiv.org/abs/2207.09690. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09690.Schemes

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic

/-!
# MDS Coded Placement on Mixed-Radix and Uniform Hamming Digraphs

This module formalizes the characterization of useful and useless stars in the Hamming-digraph
placement delivery array `pdaTheorem5 m n p w`, the exact cardinality of the Hamming ball of
radius `< w`, and the reduced-subpacketization, reduced-memory-ratio coded caching schemes from
Section V-B of Wu, Cheng, Chen, Li, and Shi, *Design of Coded Caching Schemes with Linear
Subpacketizations Based on Injective Arc Coloring of Regular Digraphs* (`arXiv:2207.09690v1`),
under standard Lean axioms.

## Main declarations

* **Useless-star characterization**: `usefulStar_pdaTheorem5_of_w_lt_hammingDist`,
  `w_lt_hammingDist_of_isUsefulStar_pdaTheorem5`, `isUsefulStar_pdaTheorem5_iff`,
  `isUselessStar_pdaTheorem5_of_hammingDist_lt`, `isUselessStar_pdaTheorem5_iff`.
* **Hamming balls and parameter bounds**: `mixedBallLtFinset`, `mixedSphereCard_zero`,
  `card_mixedBallLtFinset_eq_sum_range`, `card_mixedBallLtFinset`, `exists_hammingDist_gt_of_lt`,
  `mixedBallLt_add_mixedSphereCard_lt`, `theorem6_params_bounds`.
* **Theorem 6**: `theorem6_codedCaching`, `theorem6_codedCaching_of_card_le`,
  `theorem6_codedCaching_exists_prime`, `theorem6_transmissionRate_eq_sum`.
* **Corollary 4**: `mixedVertexOneEquiv`, `corollary4_sum_add_choose_lt`,
  `corollary4_params_bounds`, `corollary4_denom_cast`, `corollary4_codedCaching`,
  `corollary4_codedCaching_of_card_le`, `corollary4_codedCaching_exists_prime`.

## Source correspondence

* `PDA_1_.tex`, Section V-B, Theorem 6 (lines 895–908) and
  Corollary 4 (lines 1022–1025).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_09690

open scoped BigOperators Finset Papers.arxiv_2207_09690
open Finset Function

universe v

/-! ### Useless-Star Characterization for `pdaTheorem5` -/

private theorem mixedArcColoringFin_apply {m : ℕ} {n p : Fin m → ℕ} {w : ℕ}
    [∀ i, NeZero (p i)] (a : (mixedHammingDigraph m n p w).arcSet) :
    mixedArcColoringFin m n p w a = mixedArcColorEquivFin m n p w (mixedArcColoring a) :=
  rfl

/-- Any star entry `(x, y)` of `pdaTheorem5 m n p w` with `w < hammingDist x y` is a useful star:
choosing a `w`-element subset of coordinates where `x` and `y` differ places `(x, y)` inside a
C3-(b) `2 × 2` subarray with identical arc colors at `(x, y')` and `(x', y)`. -/
theorem usefulStar_pdaTheorem5_of_w_lt_hammingDist {m w : ℕ} {n p : Fin m → ℕ}
    [∀ i, NeZero (p i)] {x y : MixedVertex m n p} (hxy : w < hammingDist x y) :
    IsUsefulStar (pdaTheorem5 m n p w) x y := by
  have hnone : pdaTheorem5 m n p w x y = none := pdaTheorem5_of_not_adj (ne_of_gt hxy)
  let D : Finset (BlockCoord m n) := Finset.univ.filter fun c ↦ x c ≠ y c
  have hw_le : w ≤ #D := hxy.le
  obtain ⟨A, hAD, hA⟩ := Finset.exists_subset_card_eq hw_le
  let y' : MixedVertex m n p := fun c ↦ if c ∈ A then y c else x c
  let x' : MixedVertex m n p := fun c ↦ if c ∈ A then x c else y c
  have hx_y' : ∀ c, x c ≠ y' c ↔ c ∈ A := by
    intro c
    by_cases hc : c ∈ A
    · have hne : x c ≠ y c := (Finset.mem_filter.mp (hAD hc)).2
      simp [y', hc, hne]
    · simp [y', hc]
  have hx'_y : ∀ c, x' c ≠ y c ↔ c ∈ A := by
    intro c
    by_cases hc : c ∈ A
    · have hne : x c ≠ y c := (Finset.mem_filter.mp (hAD hc)).2
      simp [x', hc, hne]
    · simp [x', hc]
  have hdist₁ : hammingDist x y' = w := by
    change #(Finset.univ.filter fun c ↦ x c ≠ y' c) = w
    have hfilt : (Finset.univ.filter fun c ↦ x c ≠ y' c) = A := by
      ext c
      simp [hx_y']
    rw [hfilt, hA]
  have hdist₂ : hammingDist x' y = w := by
    change #(Finset.univ.filter fun c ↦ x' c ≠ y c) = w
    have hfilt : (Finset.univ.filter fun c ↦ x' c ≠ y c) = A := by
      ext c
      simp [hx'_y]
    rw [hfilt, hA]
  have hsub : x - y' = x' - y := by
    ext c
    by_cases hc : c ∈ A <;> simp [y', x', hc]
  have hagree : ∀ c ∈ diffCoords (x - y'), y' c = y c := by
    intro c hc
    rw [mem_diffCoords, Pi.sub_apply, sub_ne_zero] at hc
    have hcA : c ∈ A := (hx_y' c).mp hc
    simp [y', hcA]
  let a₁ : (mixedHammingDigraph m n p w).arcSet := ⟨(x, y'), hdist₁⟩
  let a₂ : (mixedHammingDigraph m n p w).arcSet := ⟨(x', y), hdist₂⟩
  have hcol : mixedArcColoring a₁ = mixedArcColoring a₂ :=
    mixedArcColoring_eq_iff.mpr ⟨hsub, hagree⟩
  have hcolFin : mixedArcColoringFin m n p w a₁ = mixedArcColoringFin m n p w a₂ := by
    simp only [mixedArcColoringFin_apply, hcol]
  refine ⟨hnone, x', y', mixedArcColoringFin m n p w a₁, ?_, ?_⟩
  · exact pdaTheorem5_of_adj hdist₁
  · rw [pdaTheorem5_of_adj hdist₂, hcolFin]

/-- By Proposition 1, any useful star `(x, y)` of `pdaTheorem5 m n p w` satisfies
`w < hammingDist x y`. -/
theorem w_lt_hammingDist_of_isUsefulStar_pdaTheorem5 {m w : ℕ} {n p : Fin m → ℕ}
    [∀ i, NeZero (p i)] {x y : MixedVertex m n p}
    (h : IsUsefulStar (pdaTheorem5 m n p w) x y) :
    w < hammingDist x y := by
  rcases h with ⟨hnone, x', y', s, h₁, h₂⟩
  have hne_dist : hammingDist x y ≠ w := by
    rw [pdaTheorem5_eq_none_iff, mixedHammingDigraph_adj] at hnone
    exact hnone
  obtain ⟨hadj₁, hc₁⟩ := (pdaTheorem5_eq_some_iff x y' s).mp h₁
  obtain ⟨hadj₂, hc₂⟩ := (pdaTheorem5_eq_some_iff x' y s).mp h₂
  let a₁ : (mixedHammingDigraph m n p w).arcSet := ⟨(x, y'), hadj₁⟩
  let a₂ : (mixedHammingDigraph m n p w).arcSet := ⟨(x', y), hadj₂⟩
  have ha_ne : a₁ ≠ a₂ := by
    intro heq
    have hy' : y' = y := congrArg (fun a ↦ a.1.2) heq
    exact hne_dist (by rw [← hy']; exact hadj₁)
  have ha_colFin : mixedArcColoringFin m n p w a₁ = mixedArcColoringFin m n p w a₂ :=
    hc₁.trans hc₂.symm
  simp only [mixedArcColoringFin_apply] at ha_colFin
  have ha_col : mixedArcColoring a₁ = mixedArcColoring a₂ :=
    (mixedArcColorEquivFin m n p w).injective ha_colFin
  exact prop1_hammingDist_gt_w_of_same_color ha_ne ha_col

/-- Exact characterization of useful stars in `pdaTheorem5 m n p w`: `(x, y)` is a useful star if
and only if `w < hammingDist x y`. -/
theorem isUsefulStar_pdaTheorem5_iff {m w : ℕ} {n p : Fin m → ℕ} [∀ i, NeZero (p i)]
    (x y : MixedVertex m n p) :
    IsUsefulStar (pdaTheorem5 m n p w) x y ↔ w < hammingDist x y :=
  ⟨w_lt_hammingDist_of_isUsefulStar_pdaTheorem5, usefulStar_pdaTheorem5_of_w_lt_hammingDist⟩

/-- Every entry `(x, y)` of `pdaTheorem5 m n p w` with `hammingDist x y < w` is a useless star. -/
theorem isUselessStar_pdaTheorem5_of_hammingDist_lt {m w : ℕ} {n p : Fin m → ℕ}
    [∀ i, NeZero (p i)] {x y : MixedVertex m n p} (hxy : hammingDist x y < w) :
    IsUselessStar (pdaTheorem5 m n p w) x y := by
  rw [isUselessStar_iff_eq_none_and_not_isUsefulStar, pdaTheorem5_eq_none_iff,
    mixedHammingDigraph_adj, isUsefulStar_pdaTheorem5_iff]
  omega

/-- Exact characterization of useless stars in `pdaTheorem5 m n p w` (proof of Theorem 6,
lines 906–908): `(x, y)` is a useless star if and only if `hammingDist x y < w`. -/
theorem isUselessStar_pdaTheorem5_iff {m w : ℕ} {n p : Fin m → ℕ} [∀ i, NeZero (p i)]
    (x y : MixedVertex m n p) :
    IsUselessStar (pdaTheorem5 m n p w) x y ↔ hammingDist x y < w := by
  rw [isUselessStar_iff_eq_none_and_not_isUsefulStar, pdaTheorem5_eq_none_iff,
    mixedHammingDigraph_adj, isUsefulStar_pdaTheorem5_iff]
  omega

/-! ### Hamming Ball Cardinality and Strict Parameter Bounds -/

/-- The open Hamming ball `{x : MixedVertex m n p | hammingDist x y < w}` of radius `w` centered
at `y`, comprising all useless stars in column `y` of `pdaTheorem5 m n p w`. -/
@[expose] def mixedBallLtFinset (m : ℕ) (n p : Fin m → ℕ) (w : ℕ) [∀ i, NeZero (p i)]
    (y : MixedVertex m n p) : Finset (MixedVertex m n p) :=
  Finset.univ.filter fun x ↦ hammingDist x y < w

/-- Definitional expansion of `mixedBallLtFinset`. -/
theorem mixedBallLtFinset_def (m : ℕ) (n p : Fin m → ℕ) (w : ℕ) [∀ i, NeZero (p i)]
    (y : MixedVertex m n p) :
    mixedBallLtFinset m n p w y = Finset.univ.filter fun x ↦ hammingDist x y < w :=
  rfl

/-- Membership characterization for `mixedBallLtFinset`. -/
@[simp, grind =]
theorem mem_mixedBallLtFinset {m : ℕ} {n p : Fin m → ℕ} {w : ℕ} [∀ i, NeZero (p i)]
    {y x : MixedVertex m n p} :
    x ∈ mixedBallLtFinset m n p w y ↔ hammingDist x y < w := by
  simp [mixedBallLtFinset]

/-- Every element of `mixedBallLtFinset m n p w y` is a useless star in column `y` of
`pdaTheorem5 m n p w`. -/
theorem isUselessStar_of_mem_mixedBallLtFinset {m w : ℕ} {n p : Fin m → ℕ}
    [∀ i, NeZero (p i)] {y x : MixedVertex m n p} (hx : x ∈ mixedBallLtFinset m n p w y) :
    IsUselessStar (pdaTheorem5 m n p w) x y :=
  isUselessStar_pdaTheorem5_of_hammingDist_lt (mem_mixedBallLtFinset.mp hx)

/-- The Hamming sphere of radius `0` in `MixedVertex m n p` has cardinality `1`. -/
@[simp]
theorem mixedSphereCard_zero (m : ℕ) (n p : Fin m → ℕ) :
    mixedSphereCard m n p 0 = 1 := by
  rw [mixedSphereCard_def]
  simp

/-- The cardinality of `mixedBallLtFinset m n p w y` is the sum of sphere cardinalities
`∑ i ∈ Finset.range w, mixedSphereCard m n p i`. -/
theorem card_mixedBallLtFinset_eq_sum_range (m : ℕ) (n p : Fin m → ℕ) (w : ℕ)
    [∀ i, NeZero (p i)] (y : MixedVertex m n p) :
    #(mixedBallLtFinset m n p w y) = ∑ i ∈ Finset.range w, mixedSphereCard m n p i := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : MixedVertex m n p ↦ hammingDist x y)
    (t := Finset.range w)
    (fun x hx ↦ Finset.mem_range.mpr (mem_mixedBallLtFinset.mp hx))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfib : ((mixedBallLtFinset m n p w y).filter fun x ↦ hammingDist x y = i) =
      Finset.univ.filter fun x ↦ hammingDist x y = i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_mixedBallLtFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ Finset.mem_range.mp hi, h⟩⟩
  rw [hfib, card_filter_hammingDist_left_eq_mixedSphereCard]

/-- When `0 < w`, the cardinality of `mixedBallLtFinset m n p w y` equals
`1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard m n p i` (proof of Theorem 6, lines 906–908). -/
theorem card_mixedBallLtFinset {m w : ℕ} (hw : 0 < w) (n p : Fin m → ℕ)
    [∀ i, NeZero (p i)] (y : MixedVertex m n p) :
    #(mixedBallLtFinset m n p w y) =
      1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard m n p i := by
  rw [card_mixedBallLtFinset_eq_sum_range, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hw, mixedSphereCard_zero]

/-- When `∀ i, 2 ≤ p i` and `w < ∑ i, n i`, the all-ones vector has Hamming distance `∑ i, n i`
from `0`, so there exists a vertex at Hamming distance strictly greater than `w` from `0`. -/
theorem exists_hammingDist_gt_of_lt {m w : ℕ} {n p : Fin m → ℕ}
    (hp : ∀ i : Fin m, 2 ≤ p i) (hw_lt : w < ∑ i : Fin m, n i) :
    ∃ x : MixedVertex m n p, w < hammingDist x 0 := by
  refine ⟨(1 : MixedVertex m n p), ?_⟩
  have hne : ∀ c : BlockCoord m n, (1 : MixedVertex m n p) c ≠ (0 : MixedVertex m n p) c := by
    intro c heq
    have hval := congrArg ZMod.val heq
    change (1 : ZMod (p c.1)).val = (0 : ZMod (p c.1)).val at hval
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero,
      Nat.mod_eq_of_lt (by have := hp c.1; omega)] at hval
    omega
  have hfilt : (Finset.univ.filter fun c : BlockCoord m n ↦
      (1 : MixedVertex m n p) c ≠ (0 : MixedVertex m n p) c) = Finset.univ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hne c
  have hdist : hammingDist (1 : MixedVertex m n p) 0 = ∑ i : Fin m, n i := by
    change #(Finset.univ.filter fun c : BlockCoord m n ↦
      (1 : MixedVertex m n p) c ≠ (0 : MixedVertex m n p) c) = _
    rw [hfilt, Finset.card_univ, card_blockCoord]
  rwa [hdist]

/-- Strict cardinality bound for `0 < w`, `∀ i, 2 ≤ p i`, and `w < ∑ i, n i`: the closed Hamming
ball of radius `w` has cardinality strictly less than `F = ∏ i, p i ^ n i`, ensuring
`Z' < Z < F`, `0 < Z - Z'`, and `0 < F - Z'`. -/
theorem mixedBallLt_add_mixedSphereCard_lt {m w : ℕ} {n p : Fin m → ℕ}
    (hw : 0 < w) (hp : ∀ i : Fin m, 2 ≤ p i) (hw_lt : w < ∑ i : Fin m, n i) :
    (1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard m n p i) + mixedSphereCard m n p w <
      ∏ i : Fin m, p i ^ n i := by
  have : ∀ i, NeZero (p i) := fun i ↦ ⟨(Nat.zero_lt_two.trans_le (hp i)).ne'⟩
  have hsum_eq : (1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard m n p i) + mixedSphereCard m n p w =
      #(mixedBallLtFinset m n p (w + 1) 0) := by
    rw [card_mixedBallLtFinset_eq_sum_range, Finset.sum_range_succ,
      ← card_mixedBallLtFinset_eq_sum_range m n p w 0, card_mixedBallLtFinset hw n p 0]
  obtain ⟨x, hx⟩ := exists_hammingDist_gt_of_lt hp hw_lt
  have hx_not : x ∉ mixedBallLtFinset m n p (w + 1) 0 := by
    rw [mem_mixedBallLtFinset]
    omega
  have hssub : mixedBallLtFinset m n p (w + 1) 0 ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun heq ↦ hx_not (heq ▸ Finset.mem_univ x)
  rw [hsum_eq, ← card_mixedVertex m n p, ← Finset.card_univ]
  exact Finset.card_lt_card hssub

/-- Positivity and strict ordering of the Theorem 6 subpacketization and cache parameters
(`0 < Z'`, `0 < Z - Z'`, `0 < F - Z'`, and `Z' < Z < F`) when `0 < w`, `∀ i, 2 ≤ p i`, and
`w < ∑ i, n i`. -/
theorem theorem6_params_bounds {m w : ℕ} {n p : Fin m → ℕ}
    (hw : 0 < w) (hp : ∀ i : Fin m, 2 ≤ p i) (hw_lt : w < ∑ i : Fin m, n i) :
    let F := ∏ i : Fin m, p i ^ n i
    let Z' := 1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard m n p i
    let Z := F - mixedSphereCard m n p w
    0 < Z' ∧ 0 < Z - Z' ∧ 0 < F - Z' ∧ Z' < Z ∧ Z < F := by
  intro F Z' Z
  have hlt := mixedBallLt_add_mixedSphereCard_lt hw hp hw_lt
  have hsph_pos : 0 < mixedSphereCard m n p w := mixedSphereCard_pos hp hw_lt.le
  have hZ'_pos : 0 < Z' := by positivity
  refine ⟨hZ'_pos, by omega, by omega, by omega, by omega⟩

/-! ### Theorem 6: MDS Coded Placement on Mixed-Radix Hamming Digraphs -/

/-- **Theorem 6 (Section V-B, lines 895–908)**: for `0 < w`, radices `2 ≤ p i`, and
`w < ∑ i, n i`, deleting the `Z' = 1 + ∑_{i=1}^{w-1} mixedSphereCard m n p i` useless stars in
each column of `pdaTheorem5 m n p w` and applying an `[F, F - Z']` MDS code over any field `Fq`
admitting an injection `v : MixedVertex m n p → Fq` yields an `(F - Z')`-division `(F, M, N)`
coded caching scheme with strictly reduced subpacketization `F - Z' < F`, strictly reduced memory
ratio `1 - mixedSphereCard m n p w / (F - Z') < 1 - mixedSphereCard m n p w / F`, transmission
rate `S / (F - Z')`, and identical per-slot coding gains. -/
theorem theorem6_codedCaching {m w : ℕ} {n p : Fin m → ℕ}
    (hw : 0 < w) (hp : ∀ i : Fin m, 2 ≤ p i) (hw_lt : w < ∑ i : Fin m, n i)
    (N : ℕ) {Fq : Type v} [Field Fq]
    {v : MixedVertex m n p → Fq} (hv : Function.Injective v) :
    have : ∀ i, NeZero (p i) := fun i ↦ ⟨(Nat.zero_lt_two.trans_le (hp i)).ne'⟩
    let F := ∏ i : Fin m, p i ^ n i
    let Z' := 1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard m n p i
    let Z := F - mixedSphereCard m n p w
    let S := Fintype.card (MixedArcColor m n p w)
    ∃ scheme : CodedCachingScheme (MixedVertex m n p) (Fin (F - Z')) N (F - Z') (Z - Z') S Fq,
      scheme.memoryRatio = 1 - (mixedSphereCard m n p w : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.memoryRatio < 1 - (mixedSphereCard m n p w : ℚ) / (F : ℚ) ∧
      F - Z' < F ∧
      ∀ s : Fin S, scheme.codingGain s = pdaCodingGain (pdaTheorem5 m n p w) s := by
  intro hne F Z' Z S
  have : ∀ i, NeZero (p i) := hne
  have hPDA := theorem5_isParamPDA hw hp hw_lt
  have hU : ∀ y : MixedVertex m n p, ∀ x ∈ mixedBallLtFinset m n p w y,
      IsUselessStar (pdaTheorem5 m n p w) x y :=
    fun _ _ hx ↦ isUselessStar_of_mem_mixedBallLtFinset hx
  have hcard : ∀ y : MixedVertex m n p, #(mixedBallLtFinset m n p w y) = Z' :=
    fun y ↦ card_mixedBallLtFinset hw n p y
  obtain ⟨scheme, hmem, hrate, hgain⟩ :=
    lemma4_codedCaching_of_useless_stars_of_injective hPDA hU hcard hv N
  obtain ⟨hZ'_pos, _, hFZ'_pos, hZ'_lt_Z, hZ_lt_F⟩ := theorem6_params_bounds hw hp hw_lt
  have hsph_lt : mixedSphereCard m n p w < F := mixedSphereCard_lt_card_mixedVertex hw hp
  have hZ'_lt_F : Z' < F := lt_trans hZ'_lt_Z hZ_lt_F
  have hF_pos : 0 < F := lt_trans hZ'_pos hZ'_lt_F
  refine ⟨scheme, ?_, ?_, ?_, subpacketization_mds_lt hF_pos hZ'_pos, hgain⟩
  · rw [hmem, ← Nat.cast_sub hZ'_lt_F.le, Nat.cast_sub hsph_lt.le]
    have hsub_eq : (F : ℚ) - (mixedSphereCard m n p w : ℚ) - (Z' : ℚ) =
        ((F - Z' : ℕ) : ℚ) - (mixedSphereCard m n p w : ℚ) := by
      rw [Nat.cast_sub hZ'_lt_F.le]
      ring
    have hFZ'_ne : ((F - Z' : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hsub_eq]
    dsimp only [F, Z'] at hFZ'_ne ⊢
    field_simp
  · rw [hrate, ← Nat.cast_sub hZ'_lt_F.le]
  · have hlt := memoryRatio_mds_lt hZ'_pos hZ'_lt_Z.le hZ_lt_F
    rw [← hmem] at hlt
    have hZF_eq : (Z : ℚ) / (F : ℚ) = 1 - (mixedSphereCard m n p w : ℚ) / (F : ℚ) := by
      rw [Nat.cast_sub hsph_lt.le]
      have hF_ne : (F : ℚ) ≠ 0 := by positivity
      field_simp
    rwa [hZF_eq] at hlt

/-- **Theorem 6 (finite-field size condition)**: the scheme of `theorem6_codedCaching` exists over
any finite field `Fq` of cardinality at least `∏ i, p i ^ n i`. -/
theorem theorem6_codedCaching_of_card_le {m w : ℕ} {n p : Fin m → ℕ}
    (hw : 0 < w) (hp : ∀ i : Fin m, 2 ≤ p i) (hw_lt : w < ∑ i : Fin m, n i)
    (N : ℕ) {Fq : Type v} [Field Fq] [Fintype Fq]
    (hFq : ∏ i : Fin m, p i ^ n i ≤ Fintype.card Fq) :
    have : ∀ i, NeZero (p i) := fun i ↦ ⟨(Nat.zero_lt_two.trans_le (hp i)).ne'⟩
    let F := ∏ i : Fin m, p i ^ n i
    let Z' := 1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard m n p i
    let Z := F - mixedSphereCard m n p w
    let S := Fintype.card (MixedArcColor m n p w)
    ∃ scheme : CodedCachingScheme (MixedVertex m n p) (Fin (F - Z')) N (F - Z') (Z - Z') S Fq,
      scheme.memoryRatio = 1 - (mixedSphereCard m n p w : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.memoryRatio < 1 - (mixedSphereCard m n p w : ℚ) / (F : ℚ) ∧
      F - Z' < F ∧
      ∀ s : Fin S, scheme.codingGain s = pdaCodingGain (pdaTheorem5 m n p w) s := by
  have : ∀ i, NeZero (p i) := fun i ↦ ⟨(Nat.zero_lt_two.trans_le (hp i)).ne'⟩
  have hcard_le : Fintype.card (MixedVertex m n p) ≤ Fintype.card Fq := by
    rw [card_mixedVertex]
    exact hFq
  let eV := Fintype.equivFin (MixedVertex m n p)
  let eF := Fintype.equivFin Fq
  let v : MixedVertex m n p → Fq := fun x ↦ eF.symm (Fin.castLE hcard_le (eV x))
  have hv : Function.Injective v :=
    eF.symm.injective.comp ((Fin.castLE_injective hcard_le).comp eV.injective)
  exact theorem6_codedCaching hw hp hw_lt N hv

/-- **Theorem 6 (unconditional prime-field existence)**: for any `0 < w`, `2 ≤ p i`, and
`w < ∑ i, n i`, there exists a prime `q ≥ ∏ i, p i ^ n i` realizing the coded caching scheme of
`theorem6_codedCaching` over `ZMod q`. -/
theorem theorem6_codedCaching_exists_prime {m w : ℕ} {n p : Fin m → ℕ}
    (hw : 0 < w) (hp : ∀ i : Fin m, 2 ≤ p i) (hw_lt : w < ∑ i : Fin m, n i) (N : ℕ) :
    have : ∀ i, NeZero (p i) := fun i ↦ ⟨(Nat.zero_lt_two.trans_le (hp i)).ne'⟩
    let F := ∏ i : Fin m, p i ^ n i
    let Z' := 1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard m n p i
    let S := Fintype.card (MixedArcColor m n p w)
    F - Z' < F ∧
    ∃ (q : ℕ) (_ : Fact q.Prime)
      (scheme : CodedCachingScheme (MixedVertex m n p) (Fin (F - Z')) N (F - Z')
        (F - mixedSphereCard m n p w - Z') S (ZMod q)),
      scheme.memoryRatio = 1 - (mixedSphereCard m n p w : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.memoryRatio < 1 - (mixedSphereCard m n p w : ℚ) / (F : ℚ) ∧
      ∀ s : Fin S, scheme.codingGain s = pdaCodingGain (pdaTheorem5 m n p w) s := by
  have : ∀ i, NeZero (p i) := fun i ↦ ⟨(Nat.zero_lt_two.trans_le (hp i)).ne'⟩
  obtain ⟨q, hFq, hq_prime⟩ := Nat.exists_infinite_primes (∏ i : Fin m, p i ^ n i)
  have hfact : Fact q.Prime := ⟨hq_prime⟩
  have hcard : ∏ i : Fin m, p i ^ n i ≤ Fintype.card (ZMod q) := by simpa [ZMod.card]
  obtain ⟨scheme, hmem, hrate, hmem_lt, hsub_lt, hgain⟩ :=
    theorem6_codedCaching_of_card_le hw hp hw_lt N hcard
  exact ⟨hsub_lt, q, hfact, scheme, hmem, hrate, hmem_lt, hgain⟩

/-- Explicit weight-`w` difference-vector sum formula for the transmission rate of Theorem 6
(line 901), matching `card_mixedArcColor`. -/
theorem theorem6_transmissionRate_eq_sum {m : ℕ} (n p : Fin m → ℕ) (w : ℕ)
    [∀ i, NeZero (p i)] :
    let F := ∏ i : Fin m, p i ^ n i
    let Z' := 1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard m n p i
    (Fintype.card (MixedArcColor m n p w) : ℚ) / ((F - Z' : ℕ) : ℚ) =
      ((∑ e ∈ Finset.univ.filter (fun e : MixedVertex m n p ↦ hammingNorm e = w),
        ∏ c ∈ diffCoords e, p c.1 : ℕ) : ℚ) / ((F - Z' : ℕ) : ℚ) := by
  rw [card_mixedArcColor]

/-! ### Corollary 4: MDS Coded Placement on Uniform Hamming Digraphs -/

/-- Canonical equivalence `(Fin n₀ → ZMod p₀) ≃ MixedVertex 1 (fun _ ↦ n₀) (fun _ ↦ p₀)`
underlying the uniform (`m = 1`) specialization of Theorem 6. -/
@[expose] def mixedVertexOneEquiv (n₀ p₀ : ℕ) :
    (Fin n₀ → ZMod p₀) ≃ MixedVertex 1 (fun _ ↦ n₀) (fun _ ↦ p₀) :=
  (uniformHammingDigraphIso n₀ p₀ 0).toEquiv

/-- Forward evaluation of `mixedVertexOneEquiv`. -/
@[simp, grind =]
theorem mixedVertexOneEquiv_apply (n₀ p₀ : ℕ) (x : Fin n₀ → ZMod p₀)
    (c : BlockCoord 1 (fun _ ↦ n₀)) :
    mixedVertexOneEquiv n₀ p₀ x c = x c.2 :=
  rfl

/-- Inverse evaluation of `mixedVertexOneEquiv`. -/
@[simp, grind =]
theorem mixedVertexOneEquiv_symm_apply (n₀ p₀ : ℕ)
    (y : MixedVertex 1 (fun _ ↦ n₀) (fun _ ↦ p₀)) (i : Fin n₀) :
    (mixedVertexOneEquiv n₀ p₀).symm y i = y ⟨0, i⟩ :=
  rfl

private def reindexScheme {κ κ' : Type} {ι ι' : Type*} {Fq : Type v} [Fintype κ] [Fintype κ']
    [Fintype ι] [Fintype ι'] {N F F' Z Z' S S' : ℕ}
    (scheme : CodedCachingScheme κ' ι' N F' Z' S' Fq)
    (eκ : κ ≃ κ') (eι : ι ≃ ι') (hF : F' = F) (hZ : Z' = Z) (hS : S' = S) :
    CodedCachingScheme κ ι N F Z S Fq where
  CacheIdx k := scheme.CacheIdx (eκ k)
  fintypeCacheIdx k := scheme.fintypeCacheIdx (eκ k)
  card_pkt := (Fintype.card_congr eι).trans (scheme.card_pkt.trans hF)
  card_cache k := (scheme.card_cache (eκ k)).trans hZ
  place k W := scheme.place (eκ k) fun n j' ↦ W n (eι.symm j')
  deliver W d := scheme.deliver (fun n j' ↦ W n (eι.symm j')) (d ∘ eκ.symm) ∘ Fin.cast hS.symm
  decode k d c Y i := scheme.decode (eκ k) (d ∘ eκ.symm) c (Y ∘ Fin.cast hS) (eι i)
  servedUsers s := (scheme.servedUsers (Fin.cast hS.symm s)).map eκ.symm.toEmbedding
  decode_slot_local k d c Y₁ Y₂ hY := by
    ext i
    have hY' : ∀ s' : Fin S', eκ k ∈ scheme.servedUsers s' →
        (Y₁ ∘ Fin.cast hS) s' = (Y₂ ∘ Fin.cast hS) s' := by
      intro s' hs'
      have hmem : k ∈ (scheme.servedUsers (Fin.cast hS.symm (Fin.cast hS s'))).map
          eκ.symm.toEmbedding := by
        rw [Finset.mem_map]
        exact ⟨eκ k, by simpa using hs', eκ.symm_apply_apply k⟩
      exact hY (Fin.cast hS s') hmem
    exact congrFun (scheme.decode_slot_local (eκ k) (d ∘ eκ.symm) c
      (Y₁ ∘ Fin.cast hS) (Y₂ ∘ Fin.cast hS) hY') (eι i)
  decode_slot_sensitive s k hk d c Y₁ Y₂ hY' hYs hdec := by
    rw [Finset.mem_map] at hk
    obtain ⟨k', hk', hk_eq⟩ := hk
    have hk'_eq : eκ k = k' := by
      dsimp at hk_eq
      rw [← hk_eq, eκ.apply_symm_apply]
    rw [← hk'_eq] at hk'
    have hother : ∀ s' : Fin S', s' ≠ Fin.cast hS.symm s →
        (Y₁ ∘ Fin.cast hS) s' = (Y₂ ∘ Fin.cast hS) s' := by
      intro s' hs'
      apply hY' (Fin.cast hS s')
      intro heq
      exact hs' (by rw [← heq]; simp)
    have hslot : (Y₁ ∘ Fin.cast hS) (Fin.cast hS.symm s) ≠
        (Y₂ ∘ Fin.cast hS) (Fin.cast hS.symm s) := by
      simpa using hYs
    have hne := scheme.decode_slot_sensitive (Fin.cast hS.symm s) (eκ k) hk'
      (d ∘ eκ.symm) c (Y₁ ∘ Fin.cast hS) (Y₂ ∘ Fin.cast hS) hother hslot
    apply hne
    ext j
    have hj := congrFun hdec (eι.symm j)
    simpa using hj
  decodable W d k := by
    ext i
    have hcast :
        (scheme.deliver (fun n j' ↦ W n (eι.symm j')) (d ∘ eκ.symm) ∘ Fin.cast hS.symm) ∘
          Fin.cast hS =
        scheme.deliver (fun n j' ↦ W n (eι.symm j')) (d ∘ eκ.symm) := by
      ext s
      rfl
    have hdec := congrFun
      (scheme.decodable (fun n j' ↦ W n (eι.symm j')) (d ∘ eκ.symm) (eκ k)) (eι i)
    simp only [hcast] at hdec ⊢
    rw [hdec]
    simp

/-- Strict bound for the uniform (`m = 1`) Hamming ball plus sphere when `0 < w`, `2 ≤ p₀`,
and `w < n₀`:
`(∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i) +`
`Nat.choose n₀ w * (p₀ - 1) ^ w < p₀ ^ n₀`,
implying `0 < F - Z'` and `Z' < Z < F`. -/
theorem corollary4_sum_add_choose_lt {n₀ w p₀ : ℕ}
    (hw : 0 < w) (hp₀ : 2 ≤ p₀) (hw_lt : w < n₀) :
    (∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i) +
      Nat.choose n₀ w * (p₀ - 1) ^ w < p₀ ^ n₀ := by
  have : ∀ _ : Fin 1, NeZero p₀ := fun _ ↦ ⟨(Nat.zero_lt_two.trans_le hp₀).ne'⟩
  have hlt := mixedBallLt_add_mixedSphereCard_lt (m := 1) (n := fun _ ↦ n₀)
    (p := fun _ ↦ p₀) hw (fun _ ↦ hp₀) (by simpa using hw_lt)
  have hsum :
      ∑ i ∈ Finset.range w, mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) i =
      1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) i := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hw, mixedSphereCard_zero]
  have hZ'_eq : 1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) i =
      ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ ↦ mixedSphereCard_one n₀ p₀ i
  have hF_eq : (∏ i : Fin 1, p₀ ^ n₀) = p₀ ^ n₀ := by simp
  rwa [hZ'_eq, mixedSphereCard_one, hF_eq] at hlt

/-- Positivity and ordering bounds for the `Corollary 4` parameters (`0 < F - Z'`, `Z' ≤ Z`,
and `Z < F`) when `0 < w`, `2 ≤ p₀`, and `w < n₀`. -/
theorem corollary4_params_bounds {n₀ w p₀ : ℕ}
    (hw : 0 < w) (hp₀ : 2 ≤ p₀) (hw_lt : w < n₀) :
    let F := p₀ ^ n₀
    let Z' := ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i
    let Z := F - Nat.choose n₀ w * (p₀ - 1) ^ w
    0 < F - Z' ∧ Z' ≤ Z ∧ Z < F := by
  intro F Z' Z
  have hlt := corollary4_sum_add_choose_lt hw hp₀ hw_lt
  have hsph_pos : 0 < Nat.choose n₀ w * (p₀ - 1) ^ w :=
    Nat.mul_pos (Nat.choose_pos hw_lt.le) (pow_pos (by omega) w)
  exact ⟨by omega, by omega, by omega⟩

/-- Cast expansion of the `Corollary 4` denominator
`((p₀ ^ n₀ - ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i : ℕ) : ℚ)`. -/
theorem corollary4_denom_cast {n₀ w p₀ : ℕ}
    (hw : 0 < w) (hp₀ : 2 ≤ p₀) (hw_lt : w < n₀) :
    ((p₀ ^ n₀ - ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i : ℕ) : ℚ) =
      (p₀ : ℚ) ^ n₀ -
        ∑ i ∈ Finset.range w, (Nat.choose n₀ i : ℚ) * ((p₀ : ℚ) - 1) ^ i := by
  have hlt := corollary4_sum_add_choose_lt hw hp₀ hw_lt
  have hle : ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i ≤ p₀ ^ n₀ := by omega
  rw [Nat.cast_sub hle]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ p₀)]
  push_cast
  rfl

/-- **Corollary 4 (Section V-B, lines 1022–1025)**: for `0 < w`, `2 ≤ p₀`, and `w < n₀`,
applying `theorem6_codedCaching` to the uniform Hamming digraph on `Fin n₀ → ZMod p₀` over any
field `Fq` admitting an injection `v : (Fin n₀ → ZMod p₀) → Fq` yields an `(F - Z')`-division
`(F, M, N)` coded caching scheme with `F = p₀ ^ n₀`,
`Z' = ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i`,
`Z = F - Nat.choose n₀ w * (p₀ - 1) ^ w`, `S = Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w`,
memory ratio `1 - Nat.choose n₀ w * (p₀ - 1) ^ w / (F - Z')`, and transmission rate
`S / (F - Z')`. -/
theorem corollary4_codedCaching {n₀ w p₀ : ℕ}
    (hw : 0 < w) (hp₀ : 2 ≤ p₀) (hw_lt : w < n₀)
    (N : ℕ) {Fq : Type v} [Field Fq]
    {v : (Fin n₀ → ZMod p₀) → Fq} (hv : Function.Injective v) :
    have : NeZero p₀ := ⟨(Nat.zero_lt_two.trans_le hp₀).ne'⟩
    let F := p₀ ^ n₀
    let Z' := ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i
    let Z := F - Nat.choose n₀ w * (p₀ - 1) ^ w
    let S := Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w
    ∃ scheme : CodedCachingScheme (Fin n₀ → ZMod p₀) (Fin (F - Z')) N (F - Z') (Z - Z') S Fq,
      scheme.memoryRatio =
        1 - (Nat.choose n₀ w * (p₀ - 1) ^ w : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.memoryRatio < 1 - (Nat.choose n₀ w * (p₀ - 1) ^ w : ℚ) / (F : ℚ) ∧
      F - Z' < F := by
  have : NeZero p₀ := ⟨(Nat.zero_lt_two.trans_le hp₀).ne'⟩
  let e := mixedVertexOneEquiv n₀ p₀
  have hv' : Function.Injective (v ∘ e.symm) := hv.comp e.symm.injective
  obtain ⟨scheme₁, hmem₁, hrate₁, hmem_lt₁, hsub_lt₁, _⟩ :=
    theorem6_codedCaching (m := 1) (n := fun _ ↦ n₀) (p := fun _ ↦ p₀)
      hw (fun _ ↦ hp₀) (by simpa using hw_lt) N hv'
  have hF_eq : (∏ i : Fin 1, p₀ ^ n₀) = p₀ ^ n₀ := by simp
  have hsum :
      ∑ i ∈ Finset.range w, mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) i =
      1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) i := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hw, mixedSphereCard_zero]
  have hZ'_eq : 1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) i =
      ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ ↦ mixedSphereCard_one n₀ p₀ i
  have hsph_eq : mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) w =
      Nat.choose n₀ w * (p₀ - 1) ^ w := mixedSphereCard_one n₀ p₀ w
  have hS_eq : Fintype.card (MixedArcColor 1 (fun _ ↦ n₀) (fun _ ↦ p₀) w) =
      Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w := card_mixedArcColor_one n₀ p₀ w
  have hF_sub :
      (∏ i : Fin 1, p₀ ^ n₀) -
        (1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) i) =
      p₀ ^ n₀ - ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i := by
    rw [hF_eq, hZ'_eq]
  have hZ_sub :
      ((∏ i : Fin 1, p₀ ^ n₀) - mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) w) -
        (1 + ∑ i ∈ Finset.Ico 1 w, mixedSphereCard 1 (fun _ ↦ n₀) (fun _ ↦ p₀) i) =
      (p₀ ^ n₀ - Nat.choose n₀ w * (p₀ - 1) ^ w) -
        ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i := by
    rw [hF_eq, hsph_eq, hZ'_eq]
  let scheme := reindexScheme scheme₁ e (finCongr hF_sub.symm) hF_sub hZ_sub hS_eq
  have hmem_eq : scheme.memoryRatio = scheme₁.memoryRatio := by
    rw [CodedCachingScheme.memoryRatio_def, CodedCachingScheme.memoryRatio_def, hZ_sub, hF_sub]
  have hp₀_cast : (((p₀ - 1 : ℕ) : ℚ)) = (p₀ : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p₀)]
    norm_num
  refine ⟨scheme, ?_, ?_, ?_, ?_⟩
  · rw [hmem_eq, hmem₁, hsph_eq, hF_eq, hZ'_eq]
    push_cast
    rw [hp₀_cast]
  · rfl
  · rw [hmem_eq]
    refine lt_of_lt_of_eq hmem_lt₁ ?_
    rw [hsph_eq, hF_eq]
    push_cast
    rw [hp₀_cast]
  · rwa [hF_eq, hZ'_eq] at hsub_lt₁

/-- **Corollary 4 (finite-field size condition)**: the scheme of `corollary4_codedCaching` exists
over any finite field `Fq` of cardinality at least `p₀ ^ n₀`. -/
theorem corollary4_codedCaching_of_card_le {n₀ w p₀ : ℕ}
    (hw : 0 < w) (hp₀ : 2 ≤ p₀) (hw_lt : w < n₀)
    (N : ℕ) {Fq : Type v} [Field Fq] [Fintype Fq]
    (hFq : p₀ ^ n₀ ≤ Fintype.card Fq) :
    have : NeZero p₀ := ⟨(Nat.zero_lt_two.trans_le hp₀).ne'⟩
    let F := p₀ ^ n₀
    let Z' := ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i
    let Z := F - Nat.choose n₀ w * (p₀ - 1) ^ w
    let S := Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w
    ∃ scheme : CodedCachingScheme (Fin n₀ → ZMod p₀) (Fin (F - Z')) N (F - Z') (Z - Z') S Fq,
      scheme.memoryRatio =
        1 - (Nat.choose n₀ w * (p₀ - 1) ^ w : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.memoryRatio < 1 - (Nat.choose n₀ w * (p₀ - 1) ^ w : ℚ) / (F : ℚ) ∧
      F - Z' < F := by
  have : NeZero p₀ := ⟨(Nat.zero_lt_two.trans_le hp₀).ne'⟩
  have hcard_le : Fintype.card (Fin n₀ → ZMod p₀) ≤ Fintype.card Fq := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact hFq
  let eV := Fintype.equivFin (Fin n₀ → ZMod p₀)
  let eF := Fintype.equivFin Fq
  let v : (Fin n₀ → ZMod p₀) → Fq := fun x ↦ eF.symm (Fin.castLE hcard_le (eV x))
  have hv : Function.Injective v :=
    eF.symm.injective.comp ((Fin.castLE_injective hcard_le).comp eV.injective)
  exact corollary4_codedCaching hw hp₀ hw_lt N hv

/-- **Corollary 4 (unconditional prime-field existence)**: for any `0 < w`, `2 ≤ p₀`, and
`w < n₀`, there exists a prime `q ≥ p₀ ^ n₀` realizing the coded caching scheme of
`corollary4_codedCaching` over `ZMod q`. -/
theorem corollary4_codedCaching_exists_prime {n₀ w p₀ : ℕ}
    (hw : 0 < w) (hp₀ : 2 ≤ p₀) (hw_lt : w < n₀) (N : ℕ) :
    have : NeZero p₀ := ⟨(Nat.zero_lt_two.trans_le hp₀).ne'⟩
    let F := p₀ ^ n₀
    let Z' := ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i
    let S := Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w
    F - Z' < F ∧
    ∃ (q : ℕ) (_ : Fact q.Prime)
      (scheme : CodedCachingScheme (Fin n₀ → ZMod p₀) (Fin (F - Z')) N (F - Z')
        (F - Nat.choose n₀ w * (p₀ - 1) ^ w - Z') S (ZMod q)),
      scheme.memoryRatio =
        1 - (Nat.choose n₀ w * (p₀ - 1) ^ w : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.transmissionRate = (S : ℚ) / ((F - Z' : ℕ) : ℚ) ∧
      scheme.memoryRatio < 1 - (Nat.choose n₀ w * (p₀ - 1) ^ w : ℚ) / (F : ℚ) := by
  have : NeZero p₀ := ⟨(Nat.zero_lt_two.trans_le hp₀).ne'⟩
  obtain ⟨q, hFq, hq_prime⟩ := Nat.exists_infinite_primes (p₀ ^ n₀)
  have hfact : Fact q.Prime := ⟨hq_prime⟩
  have hcard : p₀ ^ n₀ ≤ Fintype.card (ZMod q) := by simpa [ZMod.card]
  obtain ⟨scheme, hmem, hrate, hmem_lt, hsub_lt⟩ :=
    corollary4_codedCaching_of_card_le hw hp₀ hw_lt N hcard
  exact ⟨hsub_lt, q, hfact, scheme, hmem, hrate, hmem_lt⟩

end Papers.arxiv_2207_09690
