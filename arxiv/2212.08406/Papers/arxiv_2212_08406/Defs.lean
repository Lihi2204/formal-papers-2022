module

/- Source paper attribution (adapted work):
   Adapted from: Benjamin Gunby, Xiaoyu He, Bhargav Narayanan, and Sam Spiro,
   "Antichain Codes", arXiv:2212.08406v1 (2022-12-16), https://arxiv.org/abs/2212.08406v1.
   Copyright (c) 2022 the authors, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.SetFamily.HausslerPacking
public import PaperLib.InformationTheory.Coding.PrescribedDistance
public import Mathlib.Combinatorics.SetFamily.Shadow

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Antichain Codes: Distance Codes, Iterated Shadow Growth, and Binomial Bounds

Foundational definitions and combinatorial/analytic lemmas for the formalization of Benjamin Gunby,
Xiaoyu He, Bhargav Narayanan, and Sam Spiro, *Antichain Codes* (`arXiv:2212.08406`,
`Temp_Antichains.tex`), built over Mathlib's set-family and
shadow infrastructure together with `PaperLib` coding, packing, and central-binomial modules:

1. **Distance-$d$ codes (`Papers.«arxiv-2212.08406».IsDistCode`) and extremal size
   (`Papers.«arxiv-2212.08406».maxAntichainCodeCard`)**:
   pairwise Hamming separation `d ≤ #(symmDiff x y)` on `Finset (Finset α)`, monotonicity,
   subset heredity, complementation and symmetric-difference shift invariance, bridges to
   `hammingDist` on `α → Bool`, `TauCeti.IsPrescribedDistCode` over `ZMod 2`, and
   `Finset.IsHammingSeparated`, concrete positive and negative witnesses on `Fin 4`, and the
   extremal function `Papers.«arxiv-2212.08406».maxAntichainCodeCard n d` with Sperner evaluation
   at `d = 0, 1`.
2. **Iterated shadows and local-LYM growth**:
   iterated shadow and upper-shadow calculus (`∂^[r]`, `∂⁺^[r]`), local-LYM cardinality growth in
   the upper half of the Boolean lattice, unique parent recovery for distance-$(2r + 1)$ codes
   under $r$-element deletions and additions, exact iterated shadow and upper-shadow cardinalities,
   and the single-layer distance-$(2r + 1)$ binomial bound.
3. **Binomial and central binomial bounds**:
   elementary lower and upper bounds on `Nat.choose`, two-sided middle-layer Wallis bounds derived
   from `Real.centralBinomHalf_le_inv_sqrt` and `Real.inv_two_mul_sqrt_le_centralBinomHalf`, and
   a Chernoff-style upper-tail binomial sum bound `≤ (1.9 : ℝ) ^ n`.

## Main declarations

* `Papers.«arxiv-2212.08406».IsDistCode`, `Papers.«arxiv-2212.08406».isDistCode_def`,
  `Papers.«arxiv-2212.08406».isDistCode_iff`, `Papers.«arxiv-2212.08406».isDistCode_zero`,
  `Papers.«arxiv-2212.08406».isDistCode_one`, `Papers.«arxiv-2212.08406».isDistCode_empty`,
  `Papers.«arxiv-2212.08406».isDistCode_singleton`,
  `Papers.«arxiv-2212.08406».IsDistCode.mono`, `Papers.«arxiv-2212.08406».IsDistCode.subset`,
  `Papers.«arxiv-2212.08406».IsDistCode.compls`,
  `Papers.«arxiv-2212.08406».IsDistCode.image_symmDiff`,
  `Papers.«arxiv-2212.08406».card_symmDiff_eq_hammingDist_decide`,
  `Papers.«arxiv-2212.08406».isDistCode_iff_hammingDist_decide`,
  `Papers.«arxiv-2212.08406».isDistCode_iff_isPrescribedDistCode_zmod2`,
  `Papers.«arxiv-2212.08406».isDistCode_iff_isHammingSeparated`,
  `Papers.«arxiv-2212.08406».isAntichain_pair_fin_four`,
  `Papers.«arxiv-2212.08406».isDistCode_pair_fin_four`,
  `Papers.«arxiv-2212.08406».not_isDistCode_powersetCard_two_fin_four`.
* `Papers.«arxiv-2212.08406».maxAntichainCodeCard`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_def`,
  `Papers.«arxiv-2212.08406».card_le_maxAntichainCodeCard_fin`,
  `Papers.«arxiv-2212.08406».card_le_maxAntichainCodeCard`,
  `Papers.«arxiv-2212.08406».exists_antichain_isDistCode_card_eq_maxAntichainCodeCard`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_mono_dist`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_zero`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_dist_zero`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_one_eq_choose`.
* `Papers.«arxiv-2212.08406».shadow_iterate_add`,
  `Papers.«arxiv-2212.08406».upShadow_iterate_add`,
  `Papers.«arxiv-2212.08406».shadow_iterate_union`,
  `Papers.«arxiv-2212.08406».upShadow_iterate_union`,
  `Papers.«arxiv-2212.08406».shadow_iterate_mono`,
  `Papers.«arxiv-2212.08406».upShadow_iterate_mono`,
  `Papers.«arxiv-2212.08406».shadow_iterate_subset_powersetCard`,
  `Papers.«arxiv-2212.08406».upShadow_iterate_subset_powersetCard`.
* `Papers.«arxiv-2212.08406».card_le_card_shadow_of_half_lt`,
  `Papers.«arxiv-2212.08406».card_le_card_shadow_iterate_of_half_le`,
  `Papers.«arxiv-2212.08406».card_shadow_iterate_le_card_shadow_iterate`.
* `Papers.«arxiv-2212.08406».eq_of_sdiff_eq_sdiff_of_isDistCode`,
  `Papers.«arxiv-2212.08406».eq_of_union_eq_union_of_isDistCode`,
  `Papers.«arxiv-2212.08406».card_shadow_iterate_of_isDistCode`,
  `Papers.«arxiv-2212.08406».card_upShadow_iterate_of_isDistCode`,
  `Papers.«arxiv-2212.08406».card_mul_choose_le_of_isDistCode`.
* `Papers.«arxiv-2212.08406».pow_div_le_choose`,
  `Papers.«arxiv-2212.08406».choose_le_pow_div_factorial`,
  `Papers.«arxiv-2212.08406».choose_le_pow`,
  `Papers.«arxiv-2212.08406».choose_middle_le_two_pow_div_sqrt`,
  `Papers.«arxiv-2212.08406».two_pow_div_sqrt_le_choose_middle`,
  `Papers.«arxiv-2212.08406».sum_choose_tail_le_one_point_nine`.

## Source correspondence

From `Temp_Antichains.tex` (`arXiv:2212.08406`, lines 1-283):

* Section 1 (`\label{thm:main}`): `Papers.«arxiv-2212.08406».IsDistCode`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard`,
  `Papers.«arxiv-2212.08406».IsDistCode.image_symmDiff`,
  `Papers.«arxiv-2212.08406».maxAntichainCodeCard_one_eq_choose`.
* Section 2 (`\label{lem:shadow}`, `\label{thm:main}`): iterated shadows `∂^[r]` and `∂⁺^[r]`,
  upper-half local-LYM growth (`Papers.«arxiv-2212.08406».card_le_card_shadow_of_half_lt`,
  `Papers.«arxiv-2212.08406».card_le_card_shadow_iterate_of_half_le`), unique parent recovery and
  exact iterated shadow cardinalities for distance-$(2r + 1)$ codes
  (`Papers.«arxiv-2212.08406».eq_of_sdiff_eq_sdiff_of_isDistCode`,
  `Papers.«arxiv-2212.08406».eq_of_union_eq_union_of_isDistCode`,
  `Papers.«arxiv-2212.08406».card_shadow_iterate_of_isDistCode`,
  `Papers.«arxiv-2212.08406».card_upShadow_iterate_of_isDistCode`), and binomial estimates
  (`Papers.«arxiv-2212.08406».pow_div_le_choose`,
  `Papers.«arxiv-2212.08406».choose_le_pow_div_factorial`,
  `Papers.«arxiv-2212.08406».choose_le_pow`,
  `Papers.«arxiv-2212.08406».choose_middle_le_two_pow_div_sqrt`,
  `Papers.«arxiv-2212.08406».two_pow_div_sqrt_le_choose_middle`,
  `Papers.«arxiv-2212.08406».sum_choose_tail_le_one_point_nine`).
-/

public section

namespace Papers.arxiv_2212_08406

open scoped FinsetFamily
open Finset

/-! ### 1. Distance-`d` codes and extremal antichain-code cardinality -/

section IsDistCode

variable {α : Type*} [DecidableEq α]

/-- A finite set family `A` is a distance-`d` code if every two distinct members `x, y ∈ A` have
symmetric difference of cardinality at least `d`. -/
def IsDistCode (d : ℕ) (A : Finset (Finset α)) : Prop :=
  (A : Set (Finset α)).Pairwise fun x y ↦ d ≤ #(symmDiff x y)

/-- Definitional unfolding of `Papers.«arxiv-2212.08406».IsDistCode`. -/
theorem isDistCode_def (d : ℕ) (A : Finset (Finset α)) :
    IsDistCode d A = ((A : Set (Finset α)).Pairwise fun x y ↦ d ≤ #(symmDiff x y)) := by
  unfold IsDistCode
  rfl

/-- Elementwise characterization of `Papers.«arxiv-2212.08406».IsDistCode`. -/
@[simp, grind =]
theorem isDistCode_iff {d : ℕ} {A : Finset (Finset α)} :
    IsDistCode d A ↔ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → d ≤ #(symmDiff x y) := by
  unfold IsDistCode
  rfl

/-- Every finite set family is a distance-`0` code. -/
theorem isDistCode_zero (A : Finset (Finset α)) : IsDistCode 0 A := by
  simp

/-- Every finite set family is a distance-`1` code, since distinct finsets have nonempty symmetric
difference. -/
theorem isDistCode_one (A : Finset (Finset α)) : IsDistCode 1 A := by
  rw [isDistCode_iff]
  intro x _ y _ hxy
  rw [Nat.succ_le_iff, card_pos, nonempty_iff_ne_empty]
  exact fun hemp ↦ hxy (symmDiff_eq_bot.mp hemp)

/-- The empty family is a distance-`d` code for every `d`. -/
theorem isDistCode_empty (d : ℕ) : IsDistCode d (∅ : Finset (Finset α)) := by
  simp

/-- Every singleton family `{x}` is a distance-`d` code for every `d`. -/
theorem isDistCode_singleton (d : ℕ) (x : Finset α) : IsDistCode d ({x} : Finset (Finset α)) := by
  simp

/-- Decreasing the minimum-distance parameter preserves `Papers.«arxiv-2212.08406».IsDistCode`. -/
theorem IsDistCode.mono {d₁ d₂ : ℕ} {A : Finset (Finset α)} (hA : IsDistCode d₂ A)
    (hd : d₁ ≤ d₂) : IsDistCode d₁ A :=
  fun _ hx _ hy hne ↦ hd.trans (hA hx hy hne)

/-- Any subfamily of a distance-`d` code is a distance-`d` code. -/
theorem IsDistCode.subset {d : ℕ} {A B : Finset (Finset α)} (hB : IsDistCode d B) (hAB : A ⊆ B) :
    IsDistCode d A :=
  fun _ hx _ hy hne ↦ hB (hAB hx) (hAB hy) hne

/-- Elementwise complementation preserves `Papers.«arxiv-2212.08406».IsDistCode`. -/
theorem IsDistCode.compls [Fintype α] {d : ℕ} {A : Finset (Finset α)} (hA : IsDistCode d A) :
    IsDistCode d Aᶜˢ := by
  rw [isDistCode_iff]
  intro u hu v hv huv
  rw [mem_compls] at hu hv
  have huv' : uᶜ ≠ vᶜ := fun h ↦ huv (compl_injective h)
  have hsym : symmDiff u v = symmDiff uᶜ vᶜ := by
    ext z
    simp only [mem_symmDiff, mem_compl]
    tauto
  rw [hsym]
  exact hA hu hv huv'

/-- Translating a family by symmetric difference with a fixed set `x` preserves
`Papers.«arxiv-2212.08406».IsDistCode`. -/
theorem IsDistCode.image_symmDiff {d : ℕ} {A : Finset (Finset α)} (hA : IsDistCode d A)
    (x : Finset α) : IsDistCode d (A.image (symmDiff x)) := by
  rw [isDistCode_iff]
  intro u hu v hv huv
  rcases mem_image.mp hu with ⟨a, ha, rfl⟩
  rcases mem_image.mp hv with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h ↦ huv (congrArg (symmDiff x) h)
  have hsym : symmDiff (symmDiff x a) (symmDiff x b) = symmDiff a b := by
    ext z
    simp only [mem_symmDiff]
    tauto
  rw [hsym]
  exact hA ha hb hab

/-- The cardinality of the symmetric difference `symmDiff x y` equals the Hamming distance between
the Boolean indicator vectors `fun i ↦ decide (i ∈ x)` and `fun i ↦ decide (i ∈ y)`. -/
theorem card_symmDiff_eq_hammingDist_decide [Fintype α] (x y : Finset α) :
    #(symmDiff x y) = hammingDist (fun i ↦ decide (i ∈ x)) (fun i ↦ decide (i ∈ y)) := by
  rw [hammingDist]
  congr 1
  ext i
  simp only [mem_symmDiff, mem_filter, mem_univ, true_and, ne_eq, decide_eq_decide]
  tauto

/-- Equivalence between `Papers.«arxiv-2212.08406».IsDistCode` and pairwise Hamming distance at
least `d` on Boolean indicator vectors. -/
theorem isDistCode_iff_hammingDist_decide [Fintype α] {d : ℕ} {A : Finset (Finset α)} :
    IsDistCode d A ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        d ≤ hammingDist (fun i ↦ decide (i ∈ x)) (fun i ↦ decide (i ∈ y)) := by
  simp_rw [isDistCode_iff, card_symmDiff_eq_hammingDist_decide]

private lemma card_symmDiff_eq_hammingDist_zmod2 [Fintype α] (x y : Finset α) :
    #(symmDiff x y) =
      hammingDist (fun i ↦ if i ∈ x then (1 : ZMod 2) else 0)
        (fun i ↦ if i ∈ y then (1 : ZMod 2) else 0) := by
  rw [hammingDist]
  congr 1
  ext i
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;>
    simp [mem_symmDiff, hx, hy, h10, h10.symm]

/-- Equivalence between `Papers.«arxiv-2212.08406».IsDistCode d A` and
`TauCeti.IsPrescribedDistCode (Set.Ici d)` on the image of `A` in `α → ZMod 2`. -/
theorem isDistCode_iff_isPrescribedDistCode_zmod2 [Fintype α] {d : ℕ} {A : Finset (Finset α)} :
    IsDistCode d A ↔
      TauCeti.IsPrescribedDistCode (Set.Ici d)
        (A.image fun x i ↦ if i ∈ x then (1 : ZMod 2) else 0) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hinj : Function.Injective (fun x : Finset α ↦ fun i : α ↦
      if i ∈ x then (1 : ZMod 2) else 0) := by
    intro x y hxy
    ext i
    have hi := congrFun hxy i
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [hx, hy, h10, h10.symm] at hi ⊢
  rw [isDistCode_iff, TauCeti.isPrescribedDistCode_iff]
  constructor
  · intro hA u hu v hv huv
    rcases mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases mem_image.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg (fun z i ↦ if i ∈ z then (1 : ZMod 2) else 0) h)
    rw [Set.mem_Ici, ← card_symmDiff_eq_hammingDist_zmod2]
    exact hA x hx y hy hxy
  · intro hC x hx y hy hxy
    have huv : (fun i ↦ if i ∈ x then (1 : ZMod 2) else 0) ≠
        (fun i ↦ if i ∈ y then (1 : ZMod 2) else 0) := fun h ↦ hxy (hinj h)
    have hmem := hC _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) huv
    rw [Set.mem_Ici, ← card_symmDiff_eq_hammingDist_zmod2] at hmem
    exact hmem

/-- For `1 ≤ d`, `Papers.«arxiv-2212.08406».IsDistCode d A` is equivalent to strict
`((d : ℝ) - 1)`-Hamming separation `Finset.IsHammingSeparated ((d : ℝ) - 1) A`. -/
theorem isDistCode_iff_isHammingSeparated {d : ℕ} (hd : 1 ≤ d) {A : Finset (Finset α)} :
    IsDistCode d A ↔ IsHammingSeparated ((d : ℝ) - 1) A := by
  rw [isDistCode_iff, isHammingSeparated_iff]
  refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦ ?_
  have hnat : d ≤ #(symmDiff x y) ↔ d - 1 < #(symmDiff x y) := by omega
  rw [hnat, ← Nat.cast_lt (α := ℝ), Nat.cast_sub hd, Nat.cast_one]

end IsDistCode

section WitnessesAndExtremal

/-- Concrete positive witness on `Fin 4`: `{{0, 1}, {2, 3}}` is an antichain. -/
theorem isAntichain_pair_fin_four :
    IsAntichain (· ⊆ ·) ({{0, 1}, {2, 3}} : Set (Finset (Fin 4))) := by
  intro x hx y hy hne hsub
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hne rfl
  · exact absurd hsub (by decide)
  · exact absurd hsub (by decide)
  · exact hne rfl

/-- Concrete positive witness on `Fin 4`: `{{0, 1}, {2, 3}}` is a distance-`4` code. -/
theorem isDistCode_pair_fin_four :
    IsDistCode 4 ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := by
  rw [isDistCode_iff]
  intro x hx y hy hne
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · decide
  · decide
  · exact absurd rfl hne

/-- Concrete negative witness on `Fin 4`: the middle layer `powersetCard 2 univ` is not a
distance-`3` code. -/
theorem not_isDistCode_powersetCard_two_fin_four :
    ¬ IsDistCode 3 (powersetCard 2 (univ : Finset (Fin 4))) := by
  intro h
  have h1 : ({0, 1} : Finset (Fin 4)) ∈ powersetCard 2 (univ : Finset (Fin 4)) := by decide
  have h2 : ({0, 2} : Finset (Fin 4)) ∈ powersetCard 2 (univ : Finset (Fin 4)) := by decide
  have hle := isDistCode_iff.mp h {0, 1} h1 {0, 2} h2 (by decide)
  have hcard : #(symmDiff ({0, 1} : Finset (Fin 4)) {0, 2}) = 2 := by decide
  omega

/-- The maximum cardinality of a family `A : Finset (Finset (Fin n))` that is simultaneously an
antichain and a distance-`d` code. -/
noncomputable def maxAntichainCodeCard (n d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun A : Finset (Finset (Fin n)) ↦
    IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) ∧ IsDistCode d A).sup Finset.card

/-- Definitional expansion of `Papers.«arxiv-2212.08406».maxAntichainCodeCard` for any
`DecidablePred` instance. -/
theorem maxAntichainCodeCard_def (n d : ℕ)
    [DecidablePred fun A : Finset (Finset (Fin n)) ↦
      IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) ∧ IsDistCode d A] :
    maxAntichainCodeCard n d =
      (Finset.univ.filter fun A : Finset (Finset (Fin n)) ↦
        IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) ∧ IsDistCode d A).sup Finset.card := by
  unfold maxAntichainCodeCard
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Every antichain distance-`d` code in `Finset (Fin n)` has cardinality at most
`maxAntichainCodeCard n d`. -/
theorem card_le_maxAntichainCodeCard_fin {n d : ℕ} {A : Finset (Finset (Fin n))}
    (hAnti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))) (hDist : IsDistCode d A) :
    #A ≤ maxAntichainCodeCard n d := by
  classical
  rw [maxAntichainCodeCard_def]
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ A, hAnti, hDist⟩)

/-- Every antichain distance-`d` code on a finite ground type `α` of cardinality `n` has
cardinality at most `maxAntichainCodeCard n d`. -/
theorem card_le_maxAntichainCodeCard {α : Type*} [Fintype α] [DecidableEq α] {n d : ℕ}
    {A : Finset (Finset α)} (hAnti : IsAntichain (· ⊆ ·) (A : Set (Finset α)))
    (hDist : IsDistCode d A) (hn : Fintype.card α = n) :
    #A ≤ maxAntichainCodeCard n d := by
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  let f : Finset α ↪ Finset (Fin n) :=
    ⟨Finset.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩
  let A' : Finset (Finset (Fin n)) := A.map f
  have hAnti' : IsAntichain (· ⊆ ·) (A' : Set (Finset (Fin n))) := by
    intro u hu v hv huv hsub
    rw [mem_coe, mem_map] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hxy : x ≠ y := fun h ↦ huv (congrArg f h)
    exact hAnti hx hy hxy (Finset.map_subset_map.mp hsub)
  have hDist' : IsDistCode d A' := by
    rw [isDistCode_iff]
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    have hxy : x ≠ y := fun h ↦ huv (congrArg f h)
    have hsym : symmDiff (f x) (f y) = f (symmDiff x y) := by
      ext i
      simp only [f, Function.Embedding.coeFn_mk, mem_symmDiff, mem_map]
      constructor
      · rintro (⟨⟨a, ha, rfl⟩, hnot⟩ | ⟨⟨a, ha, rfl⟩, hnot⟩)
        · exact ⟨a, Or.inl ⟨ha, fun hay ↦ hnot ⟨a, hay, rfl⟩⟩, rfl⟩
        · exact ⟨a, Or.inr ⟨ha, fun hax ↦ hnot ⟨a, hax, rfl⟩⟩, rfl⟩
      · rintro ⟨a, (⟨ha, hnot⟩ | ⟨ha, hnot⟩), rfl⟩
        · exact Or.inl ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hbe⟩ ↦ hnot (e.injective hbe ▸ hb)⟩
        · exact Or.inr ⟨⟨a, ha, rfl⟩, fun ⟨b, hb, hbe⟩ ↦ hnot (e.injective hbe ▸ hb)⟩
    rw [hsym]
    simpa [f, card_map] using hDist hx hy hxy
  have hcard : #A' = #A := card_map f
  exact hcard ▸ card_le_maxAntichainCodeCard_fin hAnti' hDist'

/-- The extremal cardinality `maxAntichainCodeCard n d` is attained by some antichain distance-`d`
code in `Finset (Fin n)`. -/
theorem exists_antichain_isDistCode_card_eq_maxAntichainCodeCard (n d : ℕ) :
    ∃ A : Finset (Finset (Fin n)),
      IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) ∧ IsDistCode d A ∧
        #A = maxAntichainCodeCard n d := by
  classical
  let S : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter fun A : Finset (Finset (Fin n)) ↦
      IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) ∧ IsDistCode d A
  have hne : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_, isDistCode_empty d⟩⟩
    simp
  obtain ⟨A, hAS, hsup⟩ := exists_mem_eq_sup S hne Finset.card
  rw [mem_filter] at hAS
  refine ⟨A, hAS.2.1, hAS.2.2, ?_⟩
  rw [maxAntichainCodeCard_def]
  exact hsup.symm

/-- Increasing the distance requirement `d₁ ≤ d₂` decreases `maxAntichainCodeCard n d`. -/
theorem maxAntichainCodeCard_mono_dist (n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    maxAntichainCodeCard n d₂ ≤ maxAntichainCodeCard n d₁ := by
  obtain ⟨A, hAnti, hDist, hcard⟩ := exists_antichain_isDistCode_card_eq_maxAntichainCodeCard n d₂
  exact hcard ▸ card_le_maxAntichainCodeCard_fin hAnti (hDist.mono hd)

/-- At `n = 0`, `maxAntichainCodeCard 0 d = 1` for every distance threshold `d`. -/
theorem maxAntichainCodeCard_zero (d : ℕ) : maxAntichainCodeCard 0 d = 1 := by
  apply le_antisymm
  · obtain ⟨A, _, _, hcard⟩ := exists_antichain_isDistCode_card_eq_maxAntichainCodeCard 0 d
    rw [← hcard]
    exact (card_le_univ A).trans (by decide)
  · have hAnti : IsAntichain (· ⊆ ·) (({∅} : Finset (Finset (Fin 0))) : Set (Finset (Fin 0))) := by
      simp
    have hle := card_le_maxAntichainCodeCard_fin hAnti (isDistCode_singleton d (∅ : Finset (Fin 0)))
    simpa using hle

/-- At `d = 0`, `maxAntichainCodeCard n 0` equals the Sperner middle binomial coefficient
`n.choose (n / 2)`. -/
theorem maxAntichainCodeCard_dist_zero (n : ℕ) :
    maxAntichainCodeCard n 0 = n.choose (n / 2) := by
  apply le_antisymm
  · obtain ⟨A, hAnti, _, hcard⟩ := exists_antichain_isDistCode_card_eq_maxAntichainCodeCard n 0
    simpa [hcard, Fintype.card_fin] using IsAntichain.sperner hAnti
  · let M : Finset (Finset (Fin n)) := powersetCard (n / 2) univ
    have hAnti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin n))) :=
      (Set.sized_powersetCard (univ : Finset (Fin n)) (n / 2)).isAntichain
    have hle := card_le_maxAntichainCodeCard_fin hAnti (isDistCode_zero M)
    simpa [M, card_powersetCard, Fintype.card_fin] using hle

/-- At `d = 1`, `maxAntichainCodeCard n 1` equals the Sperner middle binomial coefficient
`n.choose (n / 2)`. -/
theorem maxAntichainCodeCard_one_eq_choose (n : ℕ) :
    maxAntichainCodeCard n 1 = n.choose (n / 2) := by
  apply le_antisymm
  · exact (maxAntichainCodeCard_mono_dist n (Nat.zero_le 1)).trans_eq
      (maxAntichainCodeCard_dist_zero n)
  · let M : Finset (Finset (Fin n)) := powersetCard (n / 2) univ
    have hAnti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin n))) :=
      (Set.sized_powersetCard (univ : Finset (Fin n)) (n / 2)).isAntichain
    have hle := card_le_maxAntichainCodeCard_fin hAnti (isDistCode_one M)
    simpa [M, card_powersetCard, Fintype.card_fin] using hle

end WitnessesAndExtremal

/-! ### 2. Iterated shadows, upper-half local-LYM growth, and distance-`(2r + 1)` shadows -/

section IteratedShadow

variable {α : Type*} [DecidableEq α]

/-- Iterating `Finset.shadow` `i + j` times equals applying `∂^[i]` to `∂^[j] 𝒜`. -/
theorem shadow_iterate_add (i j : ℕ) (𝒜 : Finset (Finset α)) :
    ∂^[i + j] 𝒜 = ∂^[i] (∂^[j] 𝒜) :=
  Function.iterate_add_apply shadow i j 𝒜

/-- Iterating `Finset.upShadow` `i + j` times equals applying `∂⁺^[i]` to `∂⁺^[j] 𝒜`. -/
theorem upShadow_iterate_add [Fintype α] (i j : ℕ) (𝒜 : Finset (Finset α)) :
    ∂⁺^[i + j] 𝒜 = ∂⁺^[i] (∂⁺^[j] 𝒜) :=
  Function.iterate_add_apply upShadow i j 𝒜

private lemma shadow_union (𝒜 ℬ : Finset (Finset α)) : ∂ (𝒜 ∪ ℬ) = ∂ 𝒜 ∪ ∂ ℬ := by
  ext t
  simp only [mem_union, mem_shadow_iff]
  constructor
  · rintro ⟨s, hs | hs, a, ha, rfl⟩
    · exact Or.inl ⟨s, hs, a, ha, rfl⟩
    · exact Or.inr ⟨s, hs, a, ha, rfl⟩
  · rintro (⟨s, hs, a, ha, rfl⟩ | ⟨s, hs, a, ha, rfl⟩)
    · exact ⟨s, Or.inl hs, a, ha, rfl⟩
    · exact ⟨s, Or.inr hs, a, ha, rfl⟩

/-- Iterated shadow distributes over binary union. -/
theorem shadow_iterate_union (r : ℕ) (𝒜 ℬ : Finset (Finset α)) :
    ∂^[r] (𝒜 ∪ ℬ) = ∂^[r] 𝒜 ∪ ∂^[r] ℬ := by
  induction r with
  | zero => simp
  | succ r ih => simp only [Function.iterate_succ_apply', ih, shadow_union]

private lemma upShadow_union [Fintype α] (𝒜 ℬ : Finset (Finset α)) :
    ∂⁺ (𝒜 ∪ ℬ) = ∂⁺ 𝒜 ∪ ∂⁺ ℬ := by
  ext t
  simp only [mem_union, mem_upShadow_iff]
  constructor
  · rintro ⟨s, hs | hs, a, ha, rfl⟩
    · exact Or.inl ⟨s, hs, a, ha, rfl⟩
    · exact Or.inr ⟨s, hs, a, ha, rfl⟩
  · rintro (⟨s, hs, a, ha, rfl⟩ | ⟨s, hs, a, ha, rfl⟩)
    · exact ⟨s, Or.inl hs, a, ha, rfl⟩
    · exact ⟨s, Or.inr hs, a, ha, rfl⟩

/-- Iterated upper shadow distributes over binary union. -/
theorem upShadow_iterate_union [Fintype α] (r : ℕ) (𝒜 ℬ : Finset (Finset α)) :
    ∂⁺^[r] (𝒜 ∪ ℬ) = ∂⁺^[r] 𝒜 ∪ ∂⁺^[r] ℬ := by
  induction r with
  | zero => simp
  | succ r ih => simp only [Function.iterate_succ_apply', ih, upShadow_union]

/-- Monotonicity of the `r`-th iterated shadow. -/
theorem shadow_iterate_mono {r : ℕ} {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) :
    ∂^[r] 𝒜 ⊆ ∂^[r] ℬ :=
  shadow_monotone.iterate r h

/-- Monotonicity of the `r`-th iterated upper shadow. -/
theorem upShadow_iterate_mono [Fintype α] {r : ℕ} {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) :
    ∂⁺^[r] 𝒜 ⊆ ∂⁺^[r] ℬ :=
  upShadow_monotone.iterate r h

/-- The `r`-th iterated shadow of a family in `X.powersetCard m` lies in
`X.powersetCard (m - r)`. -/
theorem shadow_iterate_subset_powersetCard {X : Finset α} {𝒜 : Finset (Finset α)} {m r : ℕ}
    (h𝒜 : 𝒜 ⊆ X.powersetCard m) : ∂^[r] 𝒜 ⊆ X.powersetCard (m - r) := by
  intro t ht
  rw [mem_shadow_iterate_iff_exists_sdiff] at ht
  obtain ⟨s, hs, hts, hdiff⟩ := ht
  have hsX := mem_powersetCard.mp (h𝒜 hs)
  rw [mem_powersetCard]
  refine ⟨hts.trans hsX.1, ?_⟩
  have hcard := card_sdiff_add_card_eq_card hts
  omega

/-- The `r`-th iterated upper shadow of a family in `powersetCard m univ` lies in
`powersetCard (m + r) univ`. -/
theorem upShadow_iterate_subset_powersetCard [Fintype α] {𝒜 : Finset (Finset α)} {m r : ℕ}
    (h𝒜 : 𝒜 ⊆ powersetCard m univ) : ∂⁺^[r] 𝒜 ⊆ powersetCard (m + r) univ := by
  intro t ht
  rw [mem_upShadow_iterate_iff_exists_sdiff] at ht
  obtain ⟨s, hs, hst, hdiff⟩ := ht
  have hsCard := (mem_powersetCard.mp (h𝒜 hs)).2
  rw [mem_powersetCard]
  refine ⟨subset_univ t, ?_⟩
  have hcard := card_sdiff_add_card_eq_card hst
  omega

end IteratedShadow

section LocalLYMGrowth

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- One-step downward local-LYM growth in the upper half: if `S ⊆ powersetCard k univ` and
`Fintype.card α + 1 ≤ 2 * k`, then `#S ≤ #(∂ S)`. -/
theorem card_le_card_shadow_of_half_lt {k : ℕ} {S : Finset (Finset α)}
    (hS : S ⊆ powersetCard k univ) (hk : Fintype.card α + 1 ≤ 2 * k) : #S ≤ #(∂ S) := by
  have hk_pos : 0 < k := by omega
  have hSized : (S : Set (Finset α)).Sized k := subset_powersetCard_univ_iff.mp hS
  have hlym := local_lubell_yamamoto_meshalkin_inequality_mul hSized
  have hcoeff : Fintype.card α - k + 1 ≤ k := by omega
  exact Nat.le_of_mul_le_mul_right (hlym.trans (Nat.mul_le_mul_left _ hcoeff)) hk_pos

/-- Multi-step downward local-LYM growth in the upper half: if `S ⊆ powersetCard k univ` and
`j = 0 ∨ Fintype.card α + 2 * j ≤ 2 * k + 1`, then `#S ≤ #(∂^[j] S)`. -/
theorem card_le_card_shadow_iterate_of_half_le {k j : ℕ} {S : Finset (Finset α)}
    (hS : S ⊆ powersetCard k univ) (hj : j = 0 ∨ Fintype.card α + 2 * j ≤ 2 * k + 1) :
    #S ≤ #(∂^[j] S) := by
  induction j generalizing k S with
  | zero => simp
  | succ m ih =>
    have hbound : Fintype.card α + 2 * (m + 1) ≤ 2 * k + 1 :=
      hj.resolve_left (Nat.succ_ne_zero m)
    have hstep1 : #S ≤ #(∂ S) := card_le_card_shadow_of_half_lt hS (by omega)
    have hS' : ∂ S ⊆ powersetCard (k - 1) univ :=
      shadow_iterate_subset_powersetCard (r := 1) hS
    have hm : m = 0 ∨ Fintype.card α + 2 * m ≤ 2 * (k - 1) + 1 := Or.inr (by omega)
    have hstep2 : #(∂ S) ≤ #(∂^[m] (∂ S)) := ih hS' hm
    rw [Function.iterate_succ_apply]
    exact hstep1.trans hstep2

/-- Monotonicity of iterated shadow cardinalities in the upper half: for `i ≤ j`, if
`S ⊆ powersetCard k univ` and `j = i ∨ Fintype.card α + 2 * j ≤ 2 * k + 1`, then
`#(∂^[i] S) ≤ #(∂^[j] S)`. -/
theorem card_shadow_iterate_le_card_shadow_iterate {k i j : ℕ} {S : Finset (Finset α)}
    (hS : S ⊆ powersetCard k univ) (hij : i ≤ j)
    (hj : j = i ∨ Fintype.card α + 2 * j ≤ 2 * k + 1) :
    #(∂^[i] S) ≤ #(∂^[j] S) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm i d, shadow_iterate_add]
  have hSi : ∂^[i] S ⊆ powersetCard (k - i) univ := shadow_iterate_subset_powersetCard hS
  have hd : d = 0 ∨ Fintype.card α + 2 * d ≤ 2 * (k - i) + 1 := by
    rcases hj with heq | hle
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact card_le_card_shadow_iterate_of_half_le hSi hd

end LocalLYMGrowth

section DistCodeShadow

variable {α : Type*} [DecidableEq α]

/-- Unique parent recovery under small deletions for a distance-`(2 * r + 1)` code: if `a₁, a₂ ∈ A`,
`b₁ ⊆ a₁`, `b₂ ⊆ a₂` have size at most `r`, and `a₁ \ b₁ = a₂ \ b₂`, then `a₁ = a₂` and `b₁ = b₂`.
-/
theorem eq_of_sdiff_eq_sdiff_of_isDistCode {r : ℕ} {A : Finset (Finset α)}
    (hA : IsDistCode (2 * r + 1) A) {a₁ a₂ b₁ b₂ : Finset α} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hb₁ : b₁ ⊆ a₁) (hb₂ : b₂ ⊆ a₂) (hc₁ : #b₁ ≤ r) (hc₂ : #b₂ ≤ r)
    (heq : a₁ \ b₁ = a₂ \ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hsub : symmDiff a₁ a₂ ⊆ b₁ ∪ b₂ := by
    intro x hx
    rw [mem_symmDiff] at hx
    rw [mem_union]
    rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₂, hx₁⟩
    · refine Or.inl (by_contra fun hxb₁ ↦ ?_)
      have hx_diff : x ∈ a₁ \ b₁ := mem_sdiff.mpr ⟨hx₁, hxb₁⟩
      rw [heq] at hx_diff
      exact hx₂ (mem_sdiff.mp hx_diff).1
    · refine Or.inr (by_contra fun hxb₂ ↦ ?_)
      have hx_diff : x ∈ a₂ \ b₂ := mem_sdiff.mpr ⟨hx₂, hxb₂⟩
      rw [← heq] at hx_diff
      exact hx₁ (mem_sdiff.mp hx_diff).1
  have hcard : #(symmDiff a₁ a₂) ≤ 2 * r :=
    (card_le_card hsub).trans ((card_union_le b₁ b₂).trans (by omega))
  have ha_eq : a₁ = a₂ := by
    by_contra hne
    have hdist := isDistCode_iff.mp hA a₁ ha₁ a₂ ha₂ hne
    omega
  refine ⟨ha_eq, ?_⟩
  subst ha_eq
  rw [← Finset.sdiff_sdiff_eq_self hb₁, ← Finset.sdiff_sdiff_eq_self hb₂, heq]

/-- Unique parent recovery under small disjoint additions for a distance-`(2 * r + 1)` code: if
`a₁, a₂ ∈ A`, `c₁` is disjoint from `a₁`, `c₂` is disjoint from `a₂`, `#c₁ ≤ r`, `#c₂ ≤ r`, and
`a₁ ∪ c₁ = a₂ ∪ c₂`, then `a₁ = a₂` and `c₁ = c₂`. -/
theorem eq_of_union_eq_union_of_isDistCode {r : ℕ} {A : Finset (Finset α)}
    (hA : IsDistCode (2 * r + 1) A) {a₁ a₂ c₁ c₂ : Finset α} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hd₁ : Disjoint a₁ c₁) (hd₂ : Disjoint a₂ c₂) (hc₁ : #c₁ ≤ r) (hc₂ : #c₂ ≤ r)
    (heq : a₁ ∪ c₁ = a₂ ∪ c₂) : a₁ = a₂ ∧ c₁ = c₂ := by
  have hsub : symmDiff a₁ a₂ ⊆ c₂ ∪ c₁ := by
    intro x hx
    rw [mem_symmDiff] at hx
    rw [mem_union]
    rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₂, hx₁⟩
    · have hxu : x ∈ a₁ ∪ c₁ := mem_union_left c₁ hx₁
      rw [heq, mem_union] at hxu
      exact Or.inl (hxu.resolve_left hx₂)
    · have hxu : x ∈ a₂ ∪ c₂ := mem_union_left c₂ hx₂
      rw [← heq, mem_union] at hxu
      exact Or.inr (hxu.resolve_left hx₁)
  have hcard : #(symmDiff a₁ a₂) ≤ 2 * r :=
    (card_le_card hsub).trans ((card_union_le c₂ c₁).trans (by omega))
  have ha_eq : a₁ = a₂ := by
    by_contra hne
    have hdist := isDistCode_iff.mp hA a₁ ha₁ a₂ ha₂ hne
    omega
  refine ⟨ha_eq, ?_⟩
  subst ha_eq
  rw [← union_sdiff_cancel_left hd₁, ← union_sdiff_cancel_left hd₂, heq]

/-- Exact cardinality of the `r`-th shadow of a uniform distance-`(2 * r + 1)` code: if
`IsDistCode (2 * r + 1) A` and `A ⊆ powersetCard m univ`, then `#(∂^[r] A) = m.choose r * #A`. -/
theorem card_shadow_iterate_of_isDistCode [Fintype α] {m r : ℕ} {A : Finset (Finset α)}
    (hA : IsDistCode (2 * r + 1) A) (hm : A ⊆ powersetCard m univ) :
    #(∂^[r] A) = m.choose r * #A := by
  let S : Finset (Σ _ : Finset α, Finset α) := A.sigma fun a ↦ a.powersetCard r
  have hS_card : #S = m.choose r * #A := by
    rw [card_sigma]
    calc
      ∑ a ∈ A, #(a.powersetCard r) = ∑ _a ∈ A, m.choose r := by
        refine sum_congr rfl fun a ha ↦ ?_
        rw [card_powersetCard, (mem_powersetCard.mp (hm ha)).2]
      _ = m.choose r * #A := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [← hS_card]
  symm
  refine card_bij (fun p _ ↦ p.1 \ p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [S, mem_sigma, mem_powersetCard] at hp
    rw [mem_shadow_iterate_iff_exists_sdiff]
    exact ⟨a, hp.1, sdiff_subset, by rw [Finset.sdiff_sdiff_eq_self hp.2.1, hp.2.2]⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [S, mem_sigma, mem_powersetCard] at hp₁ hp₂
    obtain ⟨rfl, rfl⟩ := eq_of_sdiff_eq_sdiff_of_isDistCode hA hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1
      hp₁.2.2.le hp₂.2.2.le heq
    rfl
  · intro t ht
    rw [mem_shadow_iterate_iff_exists_sdiff] at ht
    obtain ⟨a, ha, hta, hcard⟩ := ht
    refine ⟨⟨a, a \ t⟩, mem_sigma.mpr ⟨ha, mem_powersetCard.mpr ⟨sdiff_subset, hcard⟩⟩, ?_⟩
    exact Finset.sdiff_sdiff_eq_self hta

/-- Exact cardinality of the `r`-th upper shadow of a uniform distance-`(2 * r + 1)` code: if
`IsDistCode (2 * r + 1) A` and `A ⊆ powersetCard m univ`, then
`#(∂⁺^[r] A) = (Fintype.card α - m).choose r * #A`. -/
theorem card_upShadow_iterate_of_isDistCode [Fintype α] {m r : ℕ} {A : Finset (Finset α)}
    (hA : IsDistCode (2 * r + 1) A) (hm : A ⊆ powersetCard m univ) :
    #(∂⁺^[r] A) = (Fintype.card α - m).choose r * #A := by
  let S : Finset (Σ _ : Finset α, Finset α) := A.sigma fun a ↦ aᶜ.powersetCard r
  have hS_card : #S = (Fintype.card α - m).choose r * #A := by
    rw [card_sigma]
    calc
      ∑ a ∈ A, #(aᶜ.powersetCard r) = ∑ _a ∈ A, (Fintype.card α - m).choose r := by
        refine sum_congr rfl fun a ha ↦ ?_
        rw [card_powersetCard, card_compl, (mem_powersetCard.mp (hm ha)).2]
      _ = (Fintype.card α - m).choose r * #A := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [← hS_card]
  symm
  refine card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_
  · rintro ⟨a, c⟩ hp
    simp only [S, mem_sigma, mem_powersetCard, subset_compl_iff_disjoint_left] at hp
    rw [mem_upShadow_iterate_iff_exists_sdiff]
    exact ⟨a, hp.1, subset_union_left, by rw [union_sdiff_cancel_left hp.2.1, hp.2.2]⟩
  · rintro ⟨a₁, c₁⟩ hp₁ ⟨a₂, c₂⟩ hp₂ heq
    simp only [S, mem_sigma, mem_powersetCard, subset_compl_iff_disjoint_left] at hp₁ hp₂
    obtain ⟨rfl, rfl⟩ := eq_of_union_eq_union_of_isDistCode hA hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1
      hp₁.2.2.le hp₂.2.2.le heq
    rfl
  · intro t ht
    rw [mem_upShadow_iterate_iff_exists_sdiff] at ht
    obtain ⟨a, ha, hat, hcard⟩ := ht
    refine ⟨⟨a, t \ a⟩, mem_sigma.mpr ⟨ha, mem_powersetCard.mpr
      ⟨subset_compl_iff_disjoint_left.mpr disjoint_sdiff_self_right, hcard⟩⟩, ?_⟩
    rw [union_sdiff_self_eq_union, union_eq_right.mpr hat]

/-- Single-layer bound for uniform distance-`(2 * r + 1)` codes: if `r ≤ m` and
`A ⊆ powersetCard m univ`, then `#A * m.choose r ≤ (Fintype.card α).choose (m - r)`. -/
theorem card_mul_choose_le_of_isDistCode [Fintype α] {m r : ℕ} {A : Finset (Finset α)}
    (hA : IsDistCode (2 * r + 1) A) (hm : A ⊆ powersetCard m univ) (hr : r ≤ m) :
    #A * m.choose r ≤ (Fintype.card α).choose (m - r) := by
  have hm' : A ⊆ powersetCard (m - r + r) (univ : Finset α) := by rwa [Nat.sub_add_cancel hr]
  have hsub : ∂^[r] A ⊆ powersetCard (m - r) (univ : Finset α) := by
    simpa only [Nat.add_sub_cancel] using shadow_iterate_subset_powersetCard (r := r) hm'
  have hle : #(∂^[r] A) ≤ (Fintype.card α).choose (m - r) := by
    simpa [card_powersetCard] using card_le_card hsub
  rw [mul_comm, ← card_shadow_iterate_of_isDistCode hA hm]
  exact hle

end DistCodeShadow

/-! ### 3. Binomial and central binomial bounds -/

/-- Lower bound `((m : ℝ) / r) ^ r ≤ (m.choose r : ℝ)` for `1 ≤ r ≤ m`. -/
theorem pow_div_le_choose {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    ((m : ℝ) / r) ^ r ≤ (m.choose r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hchoose : (m.choose r : ℝ) =
      (m.descFactorial r : ℝ) / (r.descFactorial r : ℝ) := by
    rw [Nat.descFactorial_self, eq_div_iff (Nat.cast_ne_zero.mpr r.factorial_ne_zero)]
    exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose m r).symm
  rw [hchoose, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  push_cast
  rw [← Finset.prod_div_distrib]
  refine le_of_eq_of_le (by rw [Finset.prod_const, Finset.card_range])
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_)
  have hir : i < r := Finset.mem_range.mp hi
  have hri_pos : (0 : ℝ) < ((r - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hir)
  rw [div_le_div_iff₀ hr_pos hri_pos, Nat.cast_sub (hir.le.trans hrm), Nat.cast_sub hir.le]
  have him : (r : ℝ) * i ≤ (m : ℝ) * i :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hrm) (Nat.cast_nonneg i)
  linarith

/-- Upper bound `(m.choose r : ℝ) ≤ (m : ℝ) ^ r / (Nat.factorial r : ℝ)`. -/
theorem choose_le_pow_div_factorial (m r : ℕ) :
    (m.choose r : ℝ) ≤ (m : ℝ) ^ r / (Nat.factorial r : ℝ) :=
  Nat.choose_le_pow_div r m

/-- Upper bound `(m.choose r : ℝ) ≤ (m : ℝ) ^ r`. -/
theorem choose_le_pow (m r : ℕ) : (m.choose r : ℝ) ≤ (m : ℝ) ^ r := by
  exact_mod_cast Nat.choose_le_pow m r

/-- Upper bound on the middle binomial coefficient:
`(n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1)`. -/
theorem choose_middle_le_two_pow_div_sqrt (n : ℕ) :
    (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1) := by
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hsqrt_pos]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hdiv : 2 * m / 2 = m := Nat.mul_div_right m zero_lt_two
    have hw := Real.centralBinomHalf_le_inv_sqrt m
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hw
    have hpow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    rw [hpow, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity)), one_mul] at hw
    rw [hdiv]
    push_cast
    linarith [hw]
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hpas : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ',
        show 2 * m + 1 = m + (m + 1) by omega, Nat.choose_symm_add, add_comm m (m + 1), ← two_mul]
    have hw := Real.centralBinomHalf_le_inv_sqrt (m + 1)
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, hpas] at hw
    have hpow : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      rw [pow_succ', pow_succ', pow_mul]; norm_num; ring
    have hsqrt_le : Real.sqrt ((2 * m + 1 : ℕ) + 1 : ℝ) ≤
        Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
      refine Real.sqrt_le_sqrt ?_
      push_cast; linarith
    rw [hdiv]
    rw [hpow, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero] at hw
    have hw' := (div_le_div_iff₀ (by positivity)
      (Real.sqrt_pos.mpr (by positivity))).mp hw
    rw [one_mul] at hw'
    calc
      ((2 * m + 1).choose m : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) + 1 : ℝ)
          ≤ ((2 * m + 1).choose m : ℝ) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)
      _ ≤ (2 : ℝ) ^ (2 * m + 1) := hw'

/-- Lower bound on the middle binomial coefficient for `1 ≤ n`:
`(2 : ℝ) ^ n / (2 * Real.sqrt ((n : ℝ) + 1)) ≤ (n.choose (n / 2) : ℝ)`. -/
theorem two_pow_div_sqrt_le_choose_middle {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / (2 * Real.sqrt ((n : ℝ) + 1)) ≤ (n.choose (n / 2) : ℝ) := by
  have hsqrt_pos : 0 < 2 * Real.sqrt ((n : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hsqrt_pos]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hdiv : 2 * m / 2 = m := Nat.mul_div_right m zero_lt_two
    have hw := Real.inv_two_mul_sqrt_le_centralBinomHalf hm
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hw
    have hpow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at hw
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((2 * m : ℕ) + 1 : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      push_cast; linarith
    rw [hdiv]
    calc
      (2 : ℝ) ^ (2 * m) ≤ ((2 * m).choose m : ℝ) * (2 * Real.sqrt (m : ℝ)) := hw
      _ ≤ ((2 * m).choose m : ℝ) * (2 * Real.sqrt ((2 * m : ℕ) + 1 : ℝ)) := by
            gcongr
  · have hm : 1 ≤ m + 1 := Nat.succ_pos m
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hpas : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ',
        show 2 * m + 1 = m + (m + 1) by omega, Nat.choose_symm_add, add_comm m (m + 1), ← two_mul]
    have hw := Real.inv_two_mul_sqrt_le_centralBinomHalf hm
    rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, hpas] at hw
    have hpow : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      rw [pow_succ', pow_succ', pow_mul]; norm_num; ring
    rw [hpow, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero] at hw
    have hw' := (div_le_div_iff₀ (by positivity) (by positivity)).mp hw
    rw [one_mul] at hw'
    have hsqrt_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt ((2 * m + 1 : ℕ) + 1 : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      push_cast; linarith
    rw [hdiv]
    calc
      (2 : ℝ) ^ (2 * m + 1)
          ≤ ((2 * m + 1).choose m : ℝ) * (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := hw'
      _ ≤ ((2 * m + 1).choose m : ℝ) * (2 * Real.sqrt ((2 * m + 1 : ℕ) + 1 : ℝ)) := by
            gcongr

/-- Chernoff-style upper-tail binomial bound: for every `r : ℕ`, for all sufficiently large `n`,
the sum of `n.choose l` over `3 * n / 4 - 3 * r ≤ l ≤ n` is at most `(1.9 : ℝ) ^ n`. -/
theorem sum_choose_tail_le_one_point_nine (r : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ ↦ (3 : ℝ) * n / 4 - 3 * r ≤ (l : ℝ)),
        (n.choose l : ℝ) ≤ (1.9 : ℝ) ^ n := by
  have hbase_pos : 0 ≤ (4 : ℝ) ^ 4 / (3 : ℝ) ^ 3 / (1.9 : ℝ) ^ 4 := by positivity
  have hbase_lt : (4 : ℝ) ^ 4 / (3 : ℝ) ^ 3 / (1.9 : ℝ) ^ 4 < 1 := by norm_num
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ((4 : ℝ) ^ 4 / (3 : ℝ) ^ 3 / (1.9 : ℝ) ^ 4) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbase_pos hbase_lt
  have heps : (0 : ℝ) < ((3 : ℝ) ^ (12 * r + 3))⁻¹ := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend _ heps
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let F := (Finset.range (n + 1)).filter (fun l : ℕ ↦ (3 : ℝ) * n / 4 - 3 * r ≤ (l : ℝ))
  let S : ℝ := ∑ l ∈ F, (n.choose l : ℝ)
  let k : ℕ := 3 * n / 4 - 3 * r
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hk_le : ∀ l ∈ F, k ≤ l := fun l hl ↦ by
    have hfl : (3 : ℝ) * n / 4 - 3 * r ≤ (l : ℝ) := (Finset.mem_filter.mp hl).2
    by_cases hk0 : 3 * n / 4 ≤ 3 * r
    · have : k = 0 := Nat.sub_eq_zero_of_le hk0
      omega
    · have hkr : k + 3 * r = 3 * n / 4 := Nat.sub_add_cancel (Nat.le_of_not_ge hk0)
      have hmul : 4 * (k + 3 * r) ≤ 3 * n := by
        rw [hkr]
        exact Nat.mul_div_le (3 * n) 4
      have hreal : (k : ℝ) ≤ (3 : ℝ) * n / 4 - 3 * r := by
        have hmul_r : (4 : ℝ) * ((k : ℝ) + 3 * r) ≤ 3 * n := by exact_mod_cast hmul
        linarith
      exact_mod_cast hreal.trans hfl
  have hS_tilt : (3 : ℝ) ^ k * S ≤ (4 : ℝ) ^ n := by
    calc
      (3 : ℝ) ^ k * S = ∑ l ∈ F, (n.choose l : ℝ) * (3 : ℝ) ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ l ∈ F, (n.choose l : ℝ) * (3 : ℝ) ^ l := by
        refine Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact pow_le_pow_right₀ (by norm_num) (hk_le l hl)
      _ ≤ ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (3 : ℝ) ^ l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (3 + 1 : ℝ) ^ n := by
        rw [add_pow]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]
      _ = (4 : ℝ) ^ n := by norm_num
  have hpow4 : (3 : ℝ) ^ (3 * n) * S ^ 4 ≤ (3 : ℝ) ^ (12 * r + 3) * (4 : ℝ) ^ (4 * n) := by
    have hnat_le : 3 * n ≤ 4 * k + (12 * r + 3) := by omega
    have h3_le : (3 : ℝ) ^ (3 * n) ≤ (3 : ℝ) ^ (4 * k) * (3 : ℝ) ^ (12 * r + 3) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hnat_le
    have hS4_le : ((3 : ℝ) ^ k * S) ^ 4 ≤ ((4 : ℝ) ^ n) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hS_tilt 4
    calc
      (3 : ℝ) ^ (3 * n) * S ^ 4
          ≤ ((3 : ℝ) ^ (4 * k) * (3 : ℝ) ^ (12 * r + 3)) * S ^ 4 :=
            mul_le_mul_of_nonneg_right h3_le (by positivity)
      _ = (3 : ℝ) ^ (12 * r + 3) * ((3 : ℝ) ^ k * S) ^ 4 := by
            rw [mul_pow, ← pow_mul, mul_comm k 4]; ring
      _ ≤ (3 : ℝ) ^ (12 * r + 3) * ((4 : ℝ) ^ n) ^ 4 :=
            mul_le_mul_of_nonneg_left hS4_le (by positivity)
      _ = (3 : ℝ) ^ (12 * r + 3) * (4 : ℝ) ^ (4 * n) := by
            rw [← pow_mul, mul_comm n 4]
  have hS4_div : S ^ 4 ≤ (3 : ℝ) ^ (12 * r + 3) * ((4 : ℝ) ^ 4 / (3 : ℝ) ^ 3) ^ n := by
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (3 * n) := by positivity
    rw [div_pow, ← pow_mul, ← pow_mul, mul_div_assoc', le_div_iff₀ h3_pos, mul_comm (S ^ 4)]
    exact hpow4
  have hdist := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hbase_pos n)] at hdist
  have h1 : (3 : ℝ) ^ (12 * r + 3) * ((4 : ℝ) ^ 4 / (3 : ℝ) ^ 3 / (1.9 : ℝ) ^ 4) ^ n ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hdist.le
      (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (12 * r + 3))
    refine hmul.trans_eq ?_
    rw [mul_inv_cancel₀ (by positivity)]
  have hS4_target : S ^ 4 ≤ ((1.9 : ℝ) ^ n) ^ 4 := by
    have h1' :
        (3 : ℝ) ^ (12 * r + 3) * ((4 : ℝ) ^ 4 / (3 : ℝ) ^ 3) ^ n ≤ ((1.9 : ℝ) ^ 4) ^ n := by
      rw [div_pow, mul_div_assoc', div_le_one (by positivity)] at h1
      exact h1
    refine hS4_div.trans (h1'.trans_eq ?_)
    rw [← pow_mul, mul_comm 4 n, pow_mul]
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hS4_target

end Papers.arxiv_2212_08406
