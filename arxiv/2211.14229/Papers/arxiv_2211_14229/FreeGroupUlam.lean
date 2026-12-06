module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Mandelshtam, "On fractal patterns in
   Ulam words", arXiv:2211.14229, https://arxiv.org/abs/2211.14229v2, DOI:
   https://doi.org/10.1016/j.aam.2025.102954. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14229.BinaryUlam

import PaperLib.Data.Nat.Popcount
import Mathlib.Tactic

/-!
# Binary Ulam Set in the Free Group `FreeGroup Bool` and Single-`0` Ulam Words

Direct formalization of the binary Ulam set `𝒰 = ⋃_{n ≥ 1} 𝒰(n)` on the free group on two
letters `FreeGroup Bool` (`introduction.tex:7-10`) together with the bitwise characterization of
Ulam words containing a single `0` (`introduction.tex:45`).

## Main definitions and theorems

* `ulamFreeGroupWords` / `ulamFreeGroupSet`: the sets `𝒰(n)` and `𝒰 = ⋃_{n ≥ 1} 𝒰(n)` as subsets
  of `FreeGroup Bool` via `toFreeGroup : List Bool → FreeGroup Bool`.
* `mem_ulamFreeGroupWords_add_two`: intrinsic inductive characterization of
  `ulamFreeGroupWords (n + 2)` in `FreeGroup Bool` via unique product decomposition `g = g₁ * g₂`
  of distinct shorter elements.
* `singleZeroWord_mem_ulamSet_iff_odd_choose`, `singleZeroWord_mem_ulamSet_iff_land_eq_zero`:
  characterization of Ulam words `1^m 0 1^n` with a single `0` (`introduction.tex:45`).
-/

public section

namespace Papers.arxiv_2211_14229

/-! ### Binary Ulam sets in `FreeGroup Bool` (`introduction.tex:7-10`) -/

/-- The set `𝒰(n) ⊆ FreeGroup Bool` of length-`n` binary Ulam words embedded in the free group
on two generators `false` (`0`) and `true` (`1`) (`introduction.tex:8-10`). -/
@[expose] def ulamFreeGroupWords (n : ℕ) : Set (FreeGroup Bool) :=
  toFreeGroup '' ulamWords n

/-- Definitional expansion of `ulamFreeGroupWords`. -/
theorem ulamFreeGroupWords_def (n : ℕ) :
    ulamFreeGroupWords n = toFreeGroup '' ulamWords n :=
  rfl

/-- Membership characterization of `ulamFreeGroupWords n`. -/
theorem mem_ulamFreeGroupWords_iff {n : ℕ} {g : FreeGroup Bool} :
    g ∈ ulamFreeGroupWords n ↔ ∃ w ∈ ulamWords n, toFreeGroup w = g :=
  Iff.rfl

/-- Injectivity bridge: `toFreeGroup w ∈ ulamFreeGroupWords n ↔ w ∈ ulamWords n`. -/
@[simp] theorem toFreeGroup_mem_ulamFreeGroupWords_iff {n : ℕ} {w : List Bool} :
    toFreeGroup w ∈ ulamFreeGroupWords n ↔ w ∈ ulamWords n :=
  toFreeGroup_injective.mem_set_image

/-- `ulamFreeGroupWords 0` is empty. -/
@[simp] theorem ulamFreeGroupWords_zero : ulamFreeGroupWords 0 = ∅ := by
  simp [ulamFreeGroupWords_def]

/-- `ulamFreeGroupWords 1` consists of the two generators `FreeGroup.of false` and
`FreeGroup.of true`. -/
@[simp] theorem ulamFreeGroupWords_one :
    ulamFreeGroupWords 1 = {FreeGroup.of false, FreeGroup.of true} := by
  ext g
  simp only [mem_ulamFreeGroupWords_iff, ulamWords_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, rfl | rfl, rfl⟩ <;> simp [toFreeGroup_def]
  · rintro (rfl | rfl)
    · exact ⟨[false], Or.inl rfl, by simp [toFreeGroup_def]⟩
    · exact ⟨[true], Or.inr rfl, by simp [toFreeGroup_def]⟩

/-- The binary Ulam set `𝒰 = ⋃_{n ≥ 1} 𝒰(n)` in `FreeGroup Bool` (`introduction.tex:9`). -/
@[expose] def ulamFreeGroupSet : Set (FreeGroup Bool) :=
  toFreeGroup '' ulamSet

/-- Definitional expansion of `ulamFreeGroupSet`. -/
theorem ulamFreeGroupSet_def : ulamFreeGroupSet = toFreeGroup '' ulamSet :=
  rfl

/-- Union decomposition `ulamFreeGroupSet = ⋃ n, ulamFreeGroupWords n`. -/
theorem ulamFreeGroupSet_eq_iUnion : ulamFreeGroupSet = ⋃ n, ulamFreeGroupWords n := by
  simp [ulamFreeGroupSet_def, ulamSet_def, ulamFreeGroupWords_def, Set.image_iUnion]

/-- Membership characterization of `ulamFreeGroupSet`. -/
theorem mem_ulamFreeGroupSet_iff {g : FreeGroup Bool} :
    g ∈ ulamFreeGroupSet ↔ ∃ n, g ∈ ulamFreeGroupWords n := by
  rw [ulamFreeGroupSet_eq_iUnion, Set.mem_iUnion]

/-- Injectivity bridge: `toFreeGroup w ∈ ulamFreeGroupSet ↔ w ∈ ulamSet`. -/
@[simp] theorem toFreeGroup_mem_ulamFreeGroupSet_iff {w : List Bool} :
    toFreeGroup w ∈ ulamFreeGroupSet ↔ w ∈ ulamSet :=
  toFreeGroup_injective.mem_set_image

/-- Intrinsic inductive characterization of `ulamFreeGroupWords (n + 2)` in `FreeGroup Bool`:
an element `g` lies in `ulamFreeGroupWords (n + 2)` iff it is the image of a length-`(n + 2)` binary
word and has a unique decomposition `g = g₁ * g₂` into distinct elements `g₁ ∈ ulamFreeGroupWords i`
and `g₂ ∈ ulamFreeGroupWords j` with `i, j < n + 2` (`introduction.tex:8-10`). -/
theorem mem_ulamFreeGroupWords_add_two {n : ℕ} {g : FreeGroup Bool} :
    g ∈ ulamFreeGroupWords (n + 2) ↔
      (∃ w : List Bool, w.length = n + 2 ∧ toFreeGroup w = g) ∧
        ∃! q : FreeGroup Bool × FreeGroup Bool,
          (∃ i < n + 2, q.1 ∈ ulamFreeGroupWords i) ∧
          (∃ j < n + 2, q.2 ∈ ulamFreeGroupWords j) ∧
          q.1 ≠ q.2 ∧ q.1 * q.2 = g := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_ulamWords_add_two] at hw
    rcases hw with ⟨hlen, p, hp, huniq⟩
    refine ⟨⟨w, hlen, rfl⟩, (toFreeGroup p.1, toFreeGroup p.2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨i, hi, hp1⟩ := hp.1
      exact ⟨i, hi, toFreeGroup_mem_ulamFreeGroupWords_iff.mpr hp1⟩
    · obtain ⟨j, hj, hp2⟩ := hp.2.1
      exact ⟨j, hj, toFreeGroup_mem_ulamFreeGroupWords_iff.mpr hp2⟩
    · exact fun h ↦ hp.2.2.1 (toFreeGroup_injective h)
    · rw [← toFreeGroup_append, hp.2.2.2]
    · rintro ⟨g₁, g₂⟩ ⟨⟨i, hi, w₁, hw₁, rfl⟩, ⟨j, hj, w₂, hw₂, rfl⟩, hne, hmul⟩
      have hp_eq : (w₁, w₂) = p :=
        huniq (w₁, w₂) ⟨⟨i, hi, hw₁⟩, ⟨j, hj, hw₂⟩, fun h ↦ hne (congrArg toFreeGroup h),
          toFreeGroup_injective (by simpa [toFreeGroup_append] using hmul)⟩
      exact Prod.ext (congrArg (toFreeGroup ∘ Prod.fst) hp_eq)
        (congrArg (toFreeGroup ∘ Prod.snd) hp_eq)
  · rintro ⟨⟨w, hlen, rfl⟩, ⟨g₁, g₂⟩, ⟨⟨i, hi, w₁, hw₁, rfl⟩, ⟨j, hj, w₂, hw₂, rfl⟩, hne, hmul⟩,
      huniq⟩
    refine ⟨w, mem_ulamWords_add_two.mpr ⟨hlen, (w₁, w₂), ⟨⟨i, hi, hw₁⟩, ⟨j, hj, hw₂⟩, ?_, ?_⟩, ?_⟩,
      rfl⟩
    · exact fun h ↦ hne (congrArg toFreeGroup h)
    · exact toFreeGroup_injective (by simpa [toFreeGroup_append] using hmul)
    · rintro ⟨u₁, u₂⟩ ⟨⟨i', hi', hu₁⟩, ⟨j', hj', hu₂⟩, hune, huapp⟩
      have hq_eq : (toFreeGroup u₁, toFreeGroup u₂) = (toFreeGroup w₁, toFreeGroup w₂) :=
        huniq (toFreeGroup u₁, toFreeGroup u₂)
          ⟨⟨i', hi', toFreeGroup_mem_ulamFreeGroupWords_iff.mpr hu₁⟩,
           ⟨j', hj', toFreeGroup_mem_ulamFreeGroupWords_iff.mpr hu₂⟩,
           fun h ↦ hune (toFreeGroup_injective h),
           by rw [← toFreeGroup_append, huapp]⟩
      exact Prod.ext (toFreeGroup_injective (congrArg Prod.fst hq_eq))
        (toFreeGroup_injective (congrArg Prod.snd hq_eq))

/-! ### Single-`0` Ulam words (`introduction.tex:45`) -/

/-- A binary word `1^m 0 1^n` with a single `0` belongs to `ulamSet` iff `Odd ((m + n).choose m)`
(`introduction.tex:45`). -/
theorem singleZeroWord_mem_ulamSet_iff_odd_choose (m n : ℕ) :
    List.replicate m true ++ [false] ++ List.replicate n true ∈ ulamSet ↔
      Odd ((m + n).choose m) := by
  have hcomp :
      (List.replicate m true ++ [false] ++ List.replicate n true).map (! ·) = binWord₁ m n := by
    simp [binWord₁_def]
  rw [← map_not_mem_ulamSet_iff, hcomp]
  exact binWord₁_mem_ulamSet_iff_odd_choose m n

/-- A binary word `1^m 0 1^n` with a single `0` belongs to `ulamSet` iff `m &&& n = 0`
(`introduction.tex:45`). -/
theorem singleZeroWord_mem_ulamSet_iff_land_eq_zero (m n : ℕ) :
    List.replicate m true ++ [false] ++ List.replicate n true ∈ ulamSet ↔ m &&& n = 0 := by
  rw [singleZeroWord_mem_ulamSet_iff_odd_choose, Nat.odd_choose_add_iff_land_eq_zero]

/-- Free-group version of the single-`0` Ulam word characterization (`introduction.tex:45`). -/
theorem toFreeGroup_singleZeroWord_mem_ulamFreeGroupSet_iff_land_eq_zero (m n : ℕ) :
    toFreeGroup (List.replicate m true ++ [false] ++ List.replicate n true) ∈ ulamFreeGroupSet ↔
      m &&& n = 0 := by
  rw [toFreeGroup_mem_ulamFreeGroupSet_iff, singleZeroWord_mem_ulamSet_iff_land_eq_zero]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity and sharpness witnesses for `ulamFreeGroupSet` and single-`0` Ulam words. -/
theorem freeGroup_ulam_witnesses :
    toFreeGroup (binWord₂ 2 1 1) ∈ ulamFreeGroupSet ∧
      toFreeGroup (binWord₂ 0 1 0) ∉ ulamFreeGroupSet ∧
      toFreeGroup (List.replicate 2 true ++ [false] ++ List.replicate 1 true) ∈
        ulamFreeGroupSet := by
  refine ⟨?_, ?_, ?_⟩
  · rw [toFreeGroup_mem_ulamFreeGroupSet_iff, easy_cases_one]
    exact ⟨⟨1, by omega⟩, by decide⟩
  · rw [toFreeGroup_mem_ulamFreeGroupSet_iff, easy_cases_one]
    omega
  · rw [toFreeGroup_singleZeroWord_mem_ulamFreeGroupSet_iff_land_eq_zero]
    decide

end Papers.arxiv_2211_14229
