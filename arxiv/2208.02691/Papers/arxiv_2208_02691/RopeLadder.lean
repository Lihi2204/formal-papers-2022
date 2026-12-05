module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Infinite
   Separation between General and Chromatic Memory", arXiv:2208.02691,
   https://arxiv.org/abs/2208.02691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02691.Defs
public import Mathlib.Order.Hom.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# The Rope Ladder Poset and Winning Condition (`arXiv:2208.02691`, Sections 3 and 5)

Defines the poset `Ω = (ℕ × {0, 1}, ≼)`, the space `𝕄 = (Ω →o Ω)` of monotone maps on `Ω`,
the Rope Ladder winning condition `RL ⊆ 𝕄^ω`, and incremental functions on `Ω`.

## Main definitions

- `Omega`, `Omega.zero`, `PartialOrder Omega`: the Rope Ladder poset (`main.tex:276-280, 305`).
- `MonotoneMap`: `Omega →o Omega` (`main.tex:306`).
- `antPos`, `ropeLadder`: cumulative ant position and the Rope Ladder condition `RL`
  (`main.tex:308-311, 459-460`).
- `IsIncremental`: incremental functions on `Ω` (`main.tex:567-569`).

## Main results

- `Omega.exists_two_maxima`: every nonempty finite subset of `Ω` is dominated by at most two
  maximal elements, with `0̄ ≤ m₀` whenever `0̄` lies in the subset (`main.tex:483, 499`).
- `mem_ropeLadder_iff_layer_bdd`: `α ∈ ropeLadder` iff the ant's layer stays bounded
  (`main.tex:312, 462`).
- `IsIncremental.monotone`: every incremental function on `Ω` is monotone (`main.tex:570`).
-/

public section

namespace Papers.arxiv_2208_02691

/-- The underlying set `ℕ × {0, 1}` of the Rope Ladder poset `Ω` (`main.tex:276-280`). -/
@[ext]
structure Omega where
  /-- The vertical layer coordinate `n ∈ ℕ`. -/
  layer : ℕ
  /-- The horizontal side coordinate `a ∈ {0, 1}` (`false = 0`, `true = 1`). -/
  side : Bool
deriving DecidableEq

namespace Omega

/-- The distinguished starting element `0̄ = (0, 0)` of `Ω` (`main.tex:305`). -/
def zero : Omega := ⟨0, false⟩

/-- Equality `Omega.zero = ⟨0, false⟩`. -/
theorem zero_eq : zero = ⟨0, false⟩ := by rfl

/-- Layer of `0̄` is `0`. -/
@[simp]
theorem zero_layer : zero.layer = 0 := by rfl

/-- Side of `0̄` is `false`. -/
@[simp]
theorem zero_side : zero.side = false := by rfl

/-- The partial order on `Ω`: `(n, a) ≼ (m, b) ↔ (n, a) = (m, b) ∨ n < m` (`main.tex:279`). -/
instance : PartialOrder Omega where
  le x y := x = y ∨ x.layer < y.layer
  lt x y := x.layer < y.layer
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h1
    · exact hyz
    · rcases hyz with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (Nat.lt_trans h1 h2)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h1
    · rfl
    · rcases hyx with rfl | h2
      · rfl
      · exact absurd (Nat.lt_trans h1 h2) (Nat.lt_irrefl _)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · exact Nat.lt_irrefl _ h
      · exact Nat.lt_asymm h h2
    · rintro ⟨rfl | h, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact h

/-- Characterization of `≤` on `Ω` (`main.tex:279`). -/
theorem le_iff (x y : Omega) : x ≤ y ↔ x = y ∨ x.layer < y.layer := by rfl

/-- Characterization of `<` on `Ω`. -/
theorem lt_iff (x y : Omega) : x < y ↔ x.layer < y.layer := by rfl

/-- Order implies layer inequality. -/
theorem layer_le_of_le {x y : Omega} (h : x ≤ y) : x.layer ≤ y.layer := by
  rcases h with rfl | hlt
  · exact le_rfl
  · exact Nat.le_of_lt hlt

/-- Strict layer inequality implies `≤` in `Ω`. -/
theorem le_of_layer_lt {x y : Omega} (h : x.layer < y.layer) : x ≤ y := Or.inr h

/-- `0̄ = (0, 0)` lies below every `(n, 0)` (`main.tex:499`). -/
theorem zero_le_of_side_false (n : ℕ) : zero ≤ ⟨n, false⟩ := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k => exact Or.inr (Nat.zero_lt_succ k)

/-- Every nonempty finite subset `S ⊆ Ω` has a pair of maximal elements `m₀, m₁ ∈ S` (possibly
equal) dominating every element of `S`, with `zero ≤ m₀` whenever `zero ∈ S`
(`main.tex:483, 499`). -/
theorem exists_two_maxima {S : Set Omega} (hne : S.Nonempty) (hfin : S.Finite) :
    ∃ m₀ m₁ : Omega, m₀ ∈ S ∧ m₁ ∈ S ∧
      (∀ x ∈ S, x ≤ m₀ ∨ x ≤ m₁) ∧ (zero ∈ S → zero ≤ m₀) := by
  classical
  let fs : Finset Omega := hfin.toFinset
  have hfs_ne : fs.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  let L : ℕ := (fs.image Omega.layer).max' (hfs_ne.image Omega.layer)
  have hL_le : ∀ x ∈ S, x.layer ≤ L := fun x hx ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hx))
  have hL_mem : ∃ x ∈ S, x.layer = L := by
    have hmax := Finset.max'_mem (fs.image Omega.layer) (hfs_ne.image Omega.layer)
    rcases Finset.mem_image.mp hmax with ⟨x, hx, hxl⟩
    exact ⟨x, hfin.mem_toFinset.mp hx, hxl⟩
  by_cases h0 : (⟨L, false⟩ : Omega) ∈ S
  · by_cases h1 : (⟨L, true⟩ : Omega) ∈ S
    · refine ⟨⟨L, false⟩, ⟨L, true⟩, h0, h1, ?_, fun _ ↦ zero_le_of_side_false L⟩
      intro x hx
      rcases Nat.lt_or_eq_of_le (hL_le x hx) with hlt | heq
      · exact Or.inl (Or.inr hlt)
      · cases hs : x.side with
        | false =>
          left; left; exact Omega.ext heq hs
        | true =>
          right; left; exact Omega.ext heq hs
    · refine ⟨⟨L, false⟩, ⟨L, false⟩, h0, h0, ?_, fun _ ↦ zero_le_of_side_false L⟩
      intro x hx
      rcases Nat.lt_or_eq_of_le (hL_le x hx) with hlt | heq
      · exact Or.inl (Or.inr hlt)
      · cases hs : x.side with
        | false => left; left; exact Omega.ext heq hs
        | true =>
          have hx_eq : x = ⟨L, true⟩ := Omega.ext heq hs
          exact absurd (hx_eq ▸ hx) h1
  · obtain ⟨y, hyS, hyl⟩ := hL_mem
    have hys : y.side = true := by
      cases hs : y.side with
      | false =>
        have hy_eq : y = ⟨L, false⟩ := Omega.ext hyl hs
        exact absurd (hy_eq ▸ hyS) h0
      | true => rfl
    have hy_eq : y = ⟨L, true⟩ := Omega.ext hyl hys
    have h1 : (⟨L, true⟩ : Omega) ∈ S := hy_eq ▸ hyS
    refine ⟨⟨L, true⟩, ⟨L, true⟩, h1, h1, ?_, ?_⟩
    · intro x hx
      rcases Nat.lt_or_eq_of_le (hL_le x hx) with hlt | heq
      · exact Or.inl (Or.inr hlt)
      · cases hs : x.side with
        | false =>
          have hx_eq : x = ⟨L, false⟩ := Omega.ext heq hs
          exact absurd (hx_eq ▸ hx) h0
        | true => left; left; exact Omega.ext heq hs
    · intro hzero
      have hLpos : 0 < L := by
        by_contra hle
        have hL0 : L = 0 := Nat.eq_zero_of_not_pos hle
        exact h0 (hL0.symm ▸ hzero)
      exact Or.inr hLpos

end Omega

/-- The set `𝕄` of monotone functions `Ω → Ω` (`main.tex:306`), represented by Mathlib's
`Omega →o Omega`. -/
abbrev MonotoneMap : Type := Omega →o Omega

/-- The position of the ant in `Ω` after applying a finite list of monotone maps to `0̄`
(`main.tex:310, 459-460`). -/
def antPos (fs : List MonotoneMap) : Omega :=
  fs.foldl (fun x f ↦ f x) Omega.zero

/-- Ant position after the empty sequence is `0̄`. -/
@[simp]
theorem antPos_nil : antPos [] = Omega.zero := by rfl

/-- Ant position after appending a single monotone map `f`. -/
@[simp]
theorem antPos_snoc (fs : List MonotoneMap) (f : MonotoneMap) :
    antPos (fs ++ [f]) = f (antPos fs) := by
  simp [antPos]

/-- Ant position after a single monotone map `f`. -/
@[simp]
theorem antPos_singleton (f : MonotoneMap) : antPos [f] = f Omega.zero := by
  simpa using antPos_snoc [] f

/-- Ant position after concatenating two sequences of monotone maps. -/
theorem antPos_append (fs₁ fs₂ : List MonotoneMap) :
    antPos (fs₁ ++ fs₂) = fs₂.foldl (fun x f ↦ f x) (antPos fs₁) := by
  simp [antPos]

/-- The Rope Ladder winning condition `RL ⊆ 𝕄^ω` (`main.tex:308-311`): infinite sequences of
monotone maps whose cumulative action on `0̄` stays bounded above in `Ω`. -/
def ropeLadder : Cslib.ωLanguage MonotoneMap :=
  Cslib.ωLanguage.ofSet
    { α | ∃ bound : Omega, ∀ n : ℕ, 1 ≤ n → antPos (α.take n) ≤ bound }

/-- Membership characterization of the Rope Ladder winning condition `RL` (`main.tex:308-311`). -/
theorem mem_ropeLadder_iff (α : Cslib.ωSequence MonotoneMap) :
    α ∈ ropeLadder ↔ ∃ bound : Omega, ∀ n : ℕ, 1 ≤ n → antPos (α.take n) ≤ bound := by rfl

/-- An infinite sequence of monotone maps belongs to `RL` iff the layer coordinate of the ant
stays uniformly bounded (`main.tex:312, 462`). -/
theorem mem_ropeLadder_iff_layer_bdd (α : Cslib.ωSequence MonotoneMap) :
    α ∈ ropeLadder ↔ ∃ N : ℕ, ∀ n : ℕ, (antPos (α.take n)).layer ≤ N := by
  constructor
  · rintro ⟨bound, hbound⟩
    refine ⟨bound.layer, fun n ↦ ?_⟩
    cases n with
    | zero => exact Nat.zero_le _
    | succ k => exact Omega.layer_le_of_le (hbound (k + 1) (Nat.succ_pos k))
  · rintro ⟨N, hN⟩
    refine ⟨⟨N + 1, false⟩, fun n _ ↦ ?_⟩
    exact Omega.le_of_layer_lt (Nat.lt_succ_of_le (hN n))

/-- A function `f : Ω → Ω` is incremental (`main.tex:567-569`) if it increases the first
coordinate of every element of `Ω` by `1`. -/
def IsIncremental (f : Omega → Omega) : Prop :=
  ∀ x : Omega, (f x).layer = x.layer + 1

/-- Characterization of incremental functions on `Ω`. -/
theorem isIncremental_iff {f : Omega → Omega} :
    IsIncremental f ↔ ∀ x : Omega, (f x).layer = x.layer + 1 := by rfl

/-- Every incremental function on `Ω` is monotone (`main.tex:570`). -/
theorem IsIncremental.monotone {f : Omega → Omega} (hf : IsIncremental f) : Monotone f := by
  intro x y hxy
  rcases hxy with rfl | hlt
  · exact le_rfl
  · exact Omega.le_of_layer_lt (by rw [hf x, hf y]; exact Nat.add_lt_add_right hlt 1)

/-- Package an incremental function as a `MonotoneMap`. -/
def IsIncremental.toMonotoneMap {f : Omega → Omega} (hf : IsIncremental f) : MonotoneMap :=
  ⟨f, hf.monotone⟩

/-- Application of `IsIncremental.toMonotoneMap`. -/
@[simp]
theorem IsIncremental.toMonotoneMap_apply {f : Omega → Omega} (hf : IsIncremental f) (x : Omega) :
    hf.toMonotoneMap x = f x := by rfl

end Papers.arxiv_2208_02691
