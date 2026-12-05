module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe, and Shunsuke
Nakamura, "Previous Player's Positions of Impartial Three-Dimensional Chocolate-Bar Games",
arXiv:2205.11884 (v1), https://arxiv.org/abs/2205.11884. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.ChocolateBar
public import PaperLib.Combinatorics.ImpartialGame.Grundy

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Introductory Sprague–Grundy Theory, Rectangular/Cuboid Nim Formulas, and Cut Examples

This module formalizes the foundational Sprague–Grundy results, rectangular and cuboid Nim
equivalences, and concrete coordinate-cutting examples from Sections 1 and 2.1 of Ryohei Miyadera,
Hikaru Manabe, and Shunsuke Nakamura, *"Previous Player's Positions of Impartial Three-Dimensional
Chocolate-Bar Games"* (`arXiv:2205.11884v1`):

1. **Induced Grundy transfer and zero-Grundy P-position characterizations**:
   - `Papers.arxiv_2205_11884.induce_isOutLocallyFinite` and
     `Papers.arxiv_2205_11884.induce_grundy_eq`, transferring Grundy values along forward-closed
     induced subdigraphs;
   - `Papers.arxiv_2205_11884.geom_grundy_eq_of_le` and
     `Papers.arxiv_2205_11884.geom_grundy_eq`, identifying the Grundy values of the geometric
     groove-cutting digraph `Digraph.chocolateBarGeomDigraph` and the coordinate move digraph
     `Digraph.chocolateBarDigraph`;
   - `Papers.arxiv_2205_11884.grundy_eq_zero_iff_isPPosition`,
     `Papers.arxiv_2205_11884.chocolateBarDigraph_grundy_eq_zero_iff_isPPosition`, and
     `Papers.arxiv_2205_11884.chocolateBarGeom_grundy_eq_zero_iff_isPPosition`, giving the
     general vanishing-Grundy characterization of P-positions and specializing it to both models.
2. **Rectangular 2D (`m × n`) and cuboid 3D (`p × q × r`) Nim equivalences and Grundy formulas**:
   - `Papers.arxiv_2205_11884.chocolateBarZeroHeightIsoCartSum`: explicit digraph isomorphism
     between the flat (`y = 0`) subdigraph of `chocolateBarDigraph f` and two-heap Nim
     `nimHeap.cartSum nimHeap`, yielding
     `Papers.arxiv_2205_11884.chocolateBar_zero_height_grundy`,
     `Papers.arxiv_2205_11884.rectangularChocolateBar_grundy`, and the `6 × 4` example
     `Papers.arxiv_2205_11884.rectangularChocolateBar_six_four_example`;
   - `Papers.arxiv_2205_11884.cuboid_grundy_eq_xor`, identifying the Grundy value of any
     three-dimensional chocolate bar below its base ceiling `y ≤ f 0 0` as `x ^^^ y ^^^ z`,
     yielding `Papers.arxiv_2205_11884.cuboidChocolateBar_card_and_grundy` for `p × q × r`
     cuboids and the `5 × 5 × 5` cuboid example
     `Papers.arxiv_2205_11884.cuboidChocolateBar_five_five_five_example`.
3. **Concrete three-dimensional groove cuts for `f(x, z) = ⌊(x + z) / 3⌋`**:
   - `Papers.arxiv_2205_11884.example_cut_14_3_10_to_9_3_10` and
     `Papers.arxiv_2205_11884.example_cut_13_6_7_to_4_3_7`, verifying both coordinate-level and
     geometric planar-cut transitions into Nim-sum-zero positions with non-clamping and
     height-clamping behavior.

## Main declarations

- `Papers.arxiv_2205_11884.induce_isOutLocallyFinite`,
  `Papers.arxiv_2205_11884.induce_grundy_eq`
- `Papers.arxiv_2205_11884.geom_grundy_eq_of_le`, `Papers.arxiv_2205_11884.geom_grundy_eq`
- `Papers.arxiv_2205_11884.grundy_eq_zero_iff_isPPosition`,
  `Papers.arxiv_2205_11884.chocolateBarDigraph_grundy_eq_zero_iff_isPPosition`,
  `Papers.arxiv_2205_11884.chocolateBarGeom_grundy_eq_zero_iff_isPPosition`
- `Papers.arxiv_2205_11884.chocolateBarZeroHeightIsoCartSum`,
  `Papers.arxiv_2205_11884.chocolateBar_zero_height_grundy`,
  `Papers.arxiv_2205_11884.rectangularChocolateBar_grundy`,
  `Papers.arxiv_2205_11884.rectangularChocolateBar_six_four_example`
- `Papers.arxiv_2205_11884.cuboid_grundy_eq_xor`,
  `Papers.arxiv_2205_11884.cuboidChocolateBar_card_and_grundy`,
  `Papers.arxiv_2205_11884.cuboidChocolateBar_five_five_five_example`
- `Papers.arxiv_2205_11884.example_cut_14_3_10_to_9_3_10`,
  `Papers.arxiv_2205_11884.example_cut_13_6_7_to_4_3_7`

## Source correspondence

- `mainthai.tex`:
  - : `Digraph.chocolateBarGeomDigraph` (imported from
    `PaperLib.Combinatorics.ImpartialGame.ChocolateBar`).
  - : `Digraph.IsPPosition`, `Digraph.IsNPosition` (imported from
    `PaperLib.Combinatorics.ImpartialGame.Remoteness`).
  - : `Finset.mex`, `Nat.mex`, `Digraph.grundy`, `Digraph.grundy_def`
    (imported from `PaperLib.Combinatorics.ImpartialGame.Grundy`), together with
    `Papers.arxiv_2205_11884.induce_isOutLocallyFinite`,
    `Papers.arxiv_2205_11884.induce_grundy_eq`,
    `Papers.arxiv_2205_11884.geom_grundy_eq_of_le`,
    `Papers.arxiv_2205_11884.geom_grundy_eq`.
  - : `Papers.arxiv_2205_11884.grundy_eq_zero_iff_isPPosition`
    (recalling `Digraph.grundy_eq_zero_iff_isPPosition`), specialized to
    `Papers.arxiv_2205_11884.chocolateBarDigraph_grundy_eq_zero_iff_isPPosition` and
    `Papers.arxiv_2205_11884.chocolateBarGeom_grundy_eq_zero_iff_isPPosition`.
  -  (Section 1 rectangular `m × n` and cuboid `p × q × r` Nim
    equivalences and Grundy formulas):
    `Papers.arxiv_2205_11884.chocolateBarZeroHeightIsoCartSum`,
    `Papers.arxiv_2205_11884.chocolateBar_zero_height_grundy`,
    `Papers.arxiv_2205_11884.rectangularChocolateBar_grundy`,
    `Papers.arxiv_2205_11884.rectangularChocolateBar_six_four_example`,
    `Papers.arxiv_2205_11884.cuboid_grundy_eq_xor`,
    `Papers.arxiv_2205_11884.cuboidChocolateBar_card_and_grundy`,
    `Papers.arxiv_2205_11884.cuboidChocolateBar_five_five_five_example`.
  - : `Digraph.IsMonotoneCeiling` (imported from
    `PaperLib.Combinatorics.ImpartialGame.ChocolateBar`).
  - : `Digraph.chocolateBarCells`,
    `Digraph.card_filter_chocolateBarCells_column` (imported from
    `PaperLib.Combinatorics.ImpartialGame.ChocolateBar`).
  - : `Digraph.chocolateBarMoveSet`, `Digraph.chocolateBarDigraph`,
    `Digraph.chocolateBarValidIsoGeom` (imported from
    `PaperLib.Combinatorics.ImpartialGame.ChocolateBar`).
  - : `Papers.arxiv_2205_11884.example_cut_14_3_10_to_9_3_10`,
    `Papers.arxiv_2205_11884.example_cut_13_6_7_to_4_3_7`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_11884

open Function Digraph

/-! ### 1. Induced Grundy transfer and zero-Grundy P-position characterizations -/

section InducedGrundy

/-- Every induced subdigraph `G.induce S` of an out-locally finite digraph `G` is out-locally
finite. -/
theorem induce_isOutLocallyFinite {V : Type*} {G : Digraph V} (hfin : G.IsOutLocallyFinite)
    (S : Set V) : (G.induce S).IsOutLocallyFinite :=
  hfin.induce S

/-- On a forward-closed vertex subset `S` (`s ∈ S → G.Adj s t → t ∈ S`), the Grundy value of any
vertex `x : S` in `G.induce S` equals the Grundy value of `x.1` in `G`. -/
theorem induce_grundy_eq {V : Type*} {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {S : Set V} (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj)) (hfinS : (G.induce S).IsOutLocallyFinite)
    (x : S) :
    (G.induce S).grundy hwfS hfinS x = G.grundy hwf hfin x.1 := by
  induction x using hwfS.induction with
  | h x ih =>
    refine grundy_eq_iff.mpr ⟨fun y hxy ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih y hxy]
      exact grundy_ne_of_adj (induce_adj.mp hxy)
    · obtain ⟨t, hxt, hgt⟩ := exists_adj_grundy_eq hb
      have htS : t ∈ S := hS x.2 hxt
      have hxy : (G.induce S).Adj x ⟨t, htS⟩ := induce_adj.mpr hxt
      exact ⟨⟨t, htS⟩, hxy, (ih ⟨t, htS⟩ hxy).trans hgt⟩

/-- Under a monotone ceiling `f`, for every valid coordinate triple `y ≤ f x z`, the Grundy value
of the geometric chocolate bar `chocolateBarCells f x y z` in `chocolateBarGeomDigraph` equals the
Grundy value of `(x, y, z)` in `chocolateBarDigraph f`. -/
theorem geom_grundy_eq_of_le {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    {x y z : ℕ} (hy : y ≤ f x z) :
    chocolateBarGeomDigraph.grundy chocolateBarGeomDigraph_wellFounded_flip
        chocolateBarGeomDigraph_isOutLocallyFinite (chocolateBarCells f x y z) =
      (chocolateBarDigraph f).grundy (chocolateBarDigraph_wellFounded_flip f)
        (chocolateBarDigraph_isOutLocallyFinite f) (x, y, z) := by
  let SD : Set (ℕ × ℕ × ℕ) := { p | p.2.1 ≤ f p.1 p.2.2 }
  let SG : Set (Finset (ℕ × ℕ × ℕ)) := { B | ∃ x y z : ℕ, B = chocolateBarCells f x y z }
  let hwfD := Induce.wellFounded_flip (chocolateBarDigraph_wellFounded_flip f) SD
  let hfinD := induce_isOutLocallyFinite (chocolateBarDigraph_isOutLocallyFinite f) SD
  let hwfG := Induce.wellFounded_flip chocolateBarGeomDigraph_wellFounded_flip SG
  let hfinG := induce_isOutLocallyFinite chocolateBarGeomDigraph_isOutLocallyFinite SG
  let p : SD := ⟨(x, y, z), hy⟩
  have hgG := induce_grundy_eq chocolateBarGeomDigraph_wellFounded_flip
    chocolateBarGeomDigraph_isOutLocallyFinite (fun {_ _} ↦ chocolateBarCells_mem_of_geom_adj)
    hwfG hfinG (chocolateBarValidIsoGeom hf p)
  have hgIso := (chocolateBarValidIsoGeom hf).grundy_eq hwfD hfinD hwfG hfinG p
  have hgD := induce_grundy_eq (chocolateBarDigraph_wellFounded_flip f)
    (chocolateBarDigraph_isOutLocallyFinite f) (fun {_ _} ↦ IsMonotoneCeiling.valid_of_adj)
    hwfD hfinD p
  exact hgG.symm.trans (hgIso.trans hgD)

/-- Under a monotone ceiling `f`, for arbitrary coordinates `(x, y, z)`, the Grundy value of the
geometric chocolate bar `chocolateBarCells f x y z` in `chocolateBarGeomDigraph` equals the Grundy
value of the height-clamped triple `(x, min (f x z) y, z)` in `chocolateBarDigraph f`. -/
theorem geom_grundy_eq {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    (x y z : ℕ) :
    chocolateBarGeomDigraph.grundy chocolateBarGeomDigraph_wellFounded_flip
        chocolateBarGeomDigraph_isOutLocallyFinite (chocolateBarCells f x y z) =
      (chocolateBarDigraph f).grundy (chocolateBarDigraph_wellFounded_flip f)
        (chocolateBarDigraph_isOutLocallyFinite f) (x, min (f x z) y, z) := by
  rw [hf.chocolateBarCells_eq_min x y z]
  exact geom_grundy_eq_of_le hf (Nat.min_le_left _ _)

/-- General Sprague–Grundy zero characterization (Theorem 1, ):
for any well-founded out-locally finite impartial game digraph `G`, a position `s` has
Grundy value `0` if and only if `s` is a P-position. -/
theorem grundy_eq_zero_iff_isPPosition {V : Type*} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite) (s : V) :
    G.grundy hwf hfin s = 0 ↔ G.IsPPosition hwf s :=
  Digraph.grundy_eq_zero_iff_isPPosition

/-- A coordinate chocolate-bar position `p` has Grundy value `0` in `chocolateBarDigraph f` if and
only if it is a P-position. -/
theorem chocolateBarDigraph_grundy_eq_zero_iff_isPPosition (f : ℕ → ℕ → ℕ) (p : ℕ × ℕ × ℕ) :
    (chocolateBarDigraph f).grundy (chocolateBarDigraph_wellFounded_flip f)
        (chocolateBarDigraph_isOutLocallyFinite f) p = 0 ↔
      (chocolateBarDigraph f).IsPPosition (chocolateBarDigraph_wellFounded_flip f) p :=
  Digraph.grundy_eq_zero_iff_isPPosition

/-- A geometric chocolate-bar position `B` has Grundy value `0` in `chocolateBarGeomDigraph` if and
only if it is a P-position. -/
theorem chocolateBarGeom_grundy_eq_zero_iff_isPPosition (B : Finset (ℕ × ℕ × ℕ)) :
    chocolateBarGeomDigraph.grundy chocolateBarGeomDigraph_wellFounded_flip
        chocolateBarGeomDigraph_isOutLocallyFinite B = 0 ↔
      chocolateBarGeomDigraph.IsPPosition chocolateBarGeomDigraph_wellFounded_flip B :=
  Digraph.grundy_eq_zero_iff_isPPosition

end InducedGrundy

/-! ### 2. Rectangular 2D and cuboid 3D Nim equivalences and Grundy formulas -/

section RectangularAndCuboidNim

private lemma zero_height_mem_of_adj {f : ℕ → ℕ → ℕ} {p q : ℕ × ℕ × ℕ}
    (hp : p ∈ { p : ℕ × ℕ × ℕ | p.2.1 = 0 }) (hadj : (chocolateBarDigraph f).Adj p q) :
    q ∈ { p : ℕ × ℕ × ℕ | p.2.1 = 0 } := by
  rcases p with ⟨x, y, z⟩
  dsimp only [Set.mem_ofPred_eq] at hp ⊢
  subst hp
  rcases chocolateBarDigraph_adj_iff.mp hadj with ⟨u, _, rfl⟩ | ⟨v, hv, _⟩ | ⟨w, _, rfl⟩
  · exact Nat.min_zero _
  · dsimp only at hv
    omega
  · exact Nat.zero_min _

/-- Explicit digraph isomorphism between the induced subdigraph of `chocolateBarDigraph f` on flat
(`y = 0`) positions `{p | p.2.1 = 0}` and the two-heap Nim game `nimHeap.cartSum nimHeap`, sending
`(x, 0, z)` to `(x, z)`. -/
@[expose] def chocolateBarZeroHeightIsoCartSum (f : ℕ → ℕ → ℕ) :
    ((chocolateBarDigraph f).induce { p : ℕ × ℕ × ℕ | p.2.1 = 0 }).Iso
      (nimHeap.cartSum nimHeap) where
  toFun p := (p.1.1, p.1.2.2)
  invFun q := ⟨(q.1, 0, q.2), rfl⟩
  left_inv := by
    rintro ⟨⟨x, y, z⟩, hy⟩
    dsimp only [Set.mem_ofPred_eq] at hy
    subst hy
    rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := by
    rintro ⟨⟨x₁, y₁, z₁⟩, hy₁⟩ ⟨⟨x₂, y₂, z₂⟩, hy₂⟩
    dsimp only [Set.mem_ofPred_eq] at hy₁ hy₂
    subst hy₁ hy₂
    simp only [Equiv.coe_fn_mk, cartSum_adj_iff, nimHeap_adj_iff, induce_adj,
      chocolateBarDigraph_adj_iff, Nat.min_zero, Nat.zero_min]
    constructor
    · rintro (⟨hx, rfl⟩ | ⟨rfl, hz⟩)
      · exact .inl ⟨x₂, hx, rfl⟩
      · exact .inr (.inr ⟨z₂, hz, rfl⟩)
    · rintro (⟨u, hu, hq⟩ | ⟨v, hv, -⟩ | ⟨w, hw, hq⟩)
      · simp only [Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, -, rfl⟩
        exact .inl ⟨hu, rfl⟩
      · exact (Nat.not_lt_zero v hv).elim
      · simp only [Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, -, rfl⟩
        exact .inr ⟨rfl, hw⟩

@[simp] theorem chocolateBarZeroHeightIsoCartSum_apply (f : ℕ → ℕ → ℕ)
    (p : { p : ℕ × ℕ × ℕ | p.2.1 = 0 }) :
    chocolateBarZeroHeightIsoCartSum f p = (p.1.1, p.1.2.2) := rfl

@[simp] theorem chocolateBarZeroHeightIsoCartSum_symm_apply_coe (f : ℕ → ℕ → ℕ) (q : ℕ × ℕ) :
    (((chocolateBarZeroHeightIsoCartSum f).symm q :
      { p : ℕ × ℕ × ℕ | p.2.1 = 0 }) : ℕ × ℕ × ℕ) = (q.1, 0, q.2) := rfl

/-- For every ceiling function `f`, the Grundy value of a flat (`y = 0`) chocolate-bar position
`(x, 0, z)` in `chocolateBarDigraph f` equals the two-heap Nim-sum `x ^^^ z`. -/
theorem chocolateBar_zero_height_grundy (f : ℕ → ℕ → ℕ) (x z : ℕ) :
    (chocolateBarDigraph f).grundy (chocolateBarDigraph_wellFounded_flip f)
      (chocolateBarDigraph_isOutLocallyFinite f) (x, 0, z) = x ^^^ z := by
  let S₀ : Set (ℕ × ℕ × ℕ) := { p | p.2.1 = 0 }
  let hwfS₀ := Induce.wellFounded_flip (chocolateBarDigraph_wellFounded_flip f) S₀
  let hfinS₀ := induce_isOutLocallyFinite (chocolateBarDigraph_isOutLocallyFinite f) S₀
  let hwfNim := cartSum_wellFounded_flip nimHeap_wellFounded_flip nimHeap_wellFounded_flip
  let hfinNim := nimHeap_isOutLocallyFinite.cartSum nimHeap_isOutLocallyFinite
  let p : S₀ := ⟨(x, 0, z), rfl⟩
  have hgInd := induce_grundy_eq (chocolateBarDigraph_wellFounded_flip f)
    (chocolateBarDigraph_isOutLocallyFinite f) (fun {_ _} ↦ zero_height_mem_of_adj)
    hwfS₀ hfinS₀ p
  have hgIso := (chocolateBarZeroHeightIsoCartSum f).grundy_eq hwfS₀ hfinS₀ hwfNim hfinNim p
  rw [← hgInd, ← hgIso, chocolateBarZeroHeightIsoCartSum_apply,
    grundy_cartSum (hwfG := nimHeap_wellFounded_flip) (hfinG := nimHeap_isOutLocallyFinite)
      (hwfH := nimHeap_wellFounded_flip) (hfinH := nimHeap_isOutLocallyFinite),
    grundy_nimHeap, grundy_nimHeap]

private lemma chocolateBarCells_zero_eq_box (f : ℕ → ℕ → ℕ) (x z : ℕ) :
    chocolateBarCells f x 0 z = Finset.Iic x ×ˢ (Finset.Iic 0 ×ˢ Finset.Iic z) := by
  ext ⟨a, b, c⟩
  rw [mem_chocolateBarCells, Finset.mem_product, Finset.mem_product,
    Finset.mem_Iic, Finset.mem_Iic, Finset.mem_Iic, Nat.min_zero]
  dsimp only
  tauto

/-- For positive side lengths `1 ≤ m` and `1 ≤ n` and any ceiling profile `f`, the flat `m × n`
rectangular chocolate bar `chocolateBarCells f (m - 1) 0 (n - 1)` consists of `m * n` unit blocks
and has Grundy value `(m - 1) ^^^ (n - 1)` in `chocolateBarGeomDigraph`. -/
theorem rectangularChocolateBar_grundy {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : ℕ → ℕ → ℕ) :
    (chocolateBarCells f (m - 1) 0 (n - 1)).card = m * n ∧
      chocolateBarGeomDigraph.grundy chocolateBarGeomDigraph_wellFounded_flip
        chocolateBarGeomDigraph_isOutLocallyFinite (chocolateBarCells f (m - 1) 0 (n - 1)) =
        (m - 1) ^^^ (n - 1) := by
  refine ⟨?_, ?_⟩
  · rw [chocolateBarCells_zero_eq_box, Finset.card_product, Finset.card_product,
      Nat.card_Iic, Nat.card_Iic, Nat.card_Iic, Nat.zero_add, one_mul,
      Nat.sub_add_cancel hm, Nat.sub_add_cancel hn]
  · have hcells :
        chocolateBarCells f (m - 1) 0 (n - 1) =
          chocolateBarCells (fun _ _ ↦ 0) (m - 1) 0 (n - 1) := by
      rw [chocolateBarCells_zero_eq_box, chocolateBarCells_zero_eq_box]
    rw [hcells, geom_grundy_eq_of_le (IsMonotoneCeiling.const 0) (le_refl 0),
      chocolateBar_zero_height_grundy]

/-- Concrete `6 × 4` rectangular chocolate bar (`x = 5`, `y = 0`, `z = 3`): the bar contains `24`
unit blocks and corresponds to two-heap Nim with heaps of `5` and `3` stones, having Grundy value
`5 ^^^ 3 = 6`. -/
theorem rectangularChocolateBar_six_four_example (f : ℕ → ℕ → ℕ) :
    (chocolateBarCells f 5 0 3).card = 6 * 4 ∧
      chocolateBarGeomDigraph.grundy chocolateBarGeomDigraph_wellFounded_flip
        chocolateBarGeomDigraph_isOutLocallyFinite (chocolateBarCells f 5 0 3) = 5 ^^^ 3 ∧
      5 ^^^ 3 = 6 := by
  obtain ⟨hcard, hgrundy⟩ := rectangularChocolateBar_grundy (m := 6) (n := 4)
    (by decide) (by decide) f
  exact ⟨hcard, hgrundy, by decide⟩

/-- Under a monotone ceiling `f`, whenever `y ≤ f 0 0` (so no horizontal cut can truncate the
vertical coordinate), the Grundy value of `(x, y, z)` in `chocolateBarDigraph f` equals the
three-heap Nim-sum `x ^^^ y ^^^ z`. -/
theorem cuboid_grundy_eq_xor {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    {x y z : ℕ} (hy : y ≤ f 0 0) :
    (chocolateBarDigraph f).grundy (chocolateBarDigraph_wellFounded_flip f)
      (chocolateBarDigraph_isOutLocallyFinite f) (x, y, z) = x ^^^ y ^^^ z := by
  induction hs : x + y + z using Nat.strong_induction_on generalizing x y z with
  | ind s ih =>
    subst hs
    refine grundy_eq_iff.mpr ⟨fun q hadj ↦ ?_, fun b hb ↦ ?_⟩
    · rcases chocolateBarDigraph_adj_iff.mp hadj with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
      · dsimp only at hu ⊢
        have hyu : y ≤ f u z := hy.trans (hf (Nat.zero_le u) (Nat.zero_le z))
        rw [Nat.min_eq_right hyu, ih (u + y + z) (by omega) hy rfl]
        intro hxor
        exact hu.ne <| by
          simpa only [Nat.xor_xor_cancel_right] using
            congrArg (fun k ↦ (k ^^^ z) ^^^ y) hxor
      · dsimp only at hv ⊢
        rw [ih (x + v + z) (by omega) (hv.le.trans hy) rfl]
        intro hxor
        exact hv.ne <| by
          simpa only [Nat.xor_xor_cancel_right, Nat.xor_xor_cancel_left] using
            congrArg (fun k ↦ x ^^^ (k ^^^ z)) hxor
      · dsimp only at hw ⊢
        have hyw : y ≤ f x w := hy.trans (hf (Nat.zero_le x) (Nat.zero_le w))
        rw [Nat.min_eq_left hyw, ih (x + y + w) (by omega) hy rfl]
        intro hxor
        exact hw.ne <| by
          simpa only [Nat.xor_xor_cancel_left] using
            congrArg ((x ^^^ y) ^^^ ·) hxor
    · rcases Nat.lt_xor_cases hb with hbxy | hbz
      · rcases Nat.lt_xor_cases hbxy with hbx | hby
        · let u := (b ^^^ z) ^^^ y
          have hyu : y ≤ f u z := hy.trans (hf (Nat.zero_le u) (Nat.zero_le z))
          refine ⟨(u, y, z), chocolateBarDigraph_adj_iff.mpr
            (.inl ⟨u, hbx, by rw [Nat.min_eq_right hyu]⟩), ?_⟩
          rw [ih (u + y + z) (by omega) hy rfl,
            Nat.xor_xor_cancel_right, Nat.xor_xor_cancel_right]
        · let v := (b ^^^ z) ^^^ x
          refine ⟨(x, v, z), chocolateBarDigraph_adj_iff.mpr (.inr (.inl ⟨v, hby, rfl⟩)), ?_⟩
          rw [ih (x + v + z) (by omega) (hby.le.trans hy) rfl,
            Nat.xor_comm (b ^^^ z) x, Nat.xor_xor_cancel_left, Nat.xor_xor_cancel_right]
      · let w := b ^^^ (x ^^^ y)
        have hyw : y ≤ f x w := hy.trans (hf (Nat.zero_le x) (Nat.zero_le w))
        refine ⟨(x, y, w), chocolateBarDigraph_adj_iff.mpr
          (.inr (.inr ⟨w, hbz, by rw [Nat.min_eq_left hyw]⟩)), ?_⟩
        rw [ih (x + y + w) (by omega) hy rfl]
        change (x ^^^ y) ^^^ (b ^^^ (x ^^^ y)) = b
        rw [Nat.xor_comm b (x ^^^ y), Nat.xor_xor_cancel_left]

private lemma chocolateBarCells_eq_box_of_le {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    {x y z : ℕ} (hy : y ≤ f 0 0) :
    chocolateBarCells f x y z = Finset.Iic x ×ˢ (Finset.Iic y ×ˢ Finset.Iic z) := by
  ext ⟨a, b, c⟩
  rw [mem_chocolateBarCells, Finset.mem_product, Finset.mem_product,
    Finset.mem_Iic, Finset.mem_Iic, Finset.mem_Iic,
    Nat.min_eq_right (hy.trans (hf (Nat.zero_le a) (Nat.zero_le c)))]
  tauto

/-- For positive dimensions `1 ≤ p`, `1 ≤ q`, and `1 ≤ r`, the `p × q × r` cuboid chocolate bar
`chocolateBarCells (fun _ _ ↦ q - 1) (p - 1) (q - 1) (r - 1)` consists of `p * q * r` unit blocks
and has Grundy value `(p - 1) ^^^ (q - 1) ^^^ (r - 1)` in `chocolateBarGeomDigraph`. -/
theorem cuboidChocolateBar_card_and_grundy {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    (chocolateBarCells (fun _ _ ↦ q - 1) (p - 1) (q - 1) (r - 1)).card = p * q * r ∧
      chocolateBarGeomDigraph.grundy chocolateBarGeomDigraph_wellFounded_flip
        chocolateBarGeomDigraph_isOutLocallyFinite
        (chocolateBarCells (fun _ _ ↦ q - 1) (p - 1) (q - 1) (r - 1)) =
        (p - 1) ^^^ (q - 1) ^^^ (r - 1) := by
  have hf := IsMonotoneCeiling.const (q - 1)
  refine ⟨?_, ?_⟩
  · rw [chocolateBarCells_eq_box_of_le hf le_rfl, Finset.card_product, Finset.card_product,
      Nat.card_Iic, Nat.card_Iic, Nat.card_Iic, ← Nat.mul_assoc,
      Nat.sub_add_cancel hp, Nat.sub_add_cancel hq, Nat.sub_add_cancel hr]
  · rw [geom_grundy_eq_of_le hf le_rfl, cuboid_grundy_eq_xor hf le_rfl]

/-- Concrete `5 × 5 × 5` cubic chocolate bar (`x = 4`, `y = 4`, `z = 4`, constant ceiling `4`):
the bar contains `125` unit blocks and corresponds to three-heap Nim with heaps of `4`, `4`, and
`4` stones, having Grundy value `4 ^^^ 4 ^^^ 4 = 4`. -/
theorem cuboidChocolateBar_five_five_five_example :
    (chocolateBarCells (fun _ _ ↦ 4) 4 4 4).card = 5 * 5 * 5 ∧
      chocolateBarGeomDigraph.grundy chocolateBarGeomDigraph_wellFounded_flip
        chocolateBarGeomDigraph_isOutLocallyFinite
        (chocolateBarCells (fun _ _ ↦ 4) 4 4 4) = 4 ^^^ 4 ^^^ 4 ∧
      4 ^^^ 4 ^^^ 4 = 4 := by
  obtain ⟨hcard, hgrundy⟩ := cuboidChocolateBar_card_and_grundy (p := 5) (q := 5) (r := 5)
    (by decide) (by decide) (by decide)
  exact ⟨hcard, hgrundy, by decide⟩

end RectangularAndCuboidNim

/-! ### 3. Concrete coordinate and geometric cuts for `f(x, z) = ⌊(x + z) / 3⌋` -/

section CutExamples

private lemma geom_adj_of_valid_move {f : ℕ → ℕ → ℕ} (hf : IsMonotoneCeiling f)
    {x₁ y₁ z₁ x₂ y₂ z₂ : ℕ} (hy₁ : y₁ ≤ f x₁ z₁) (hy₂ : y₂ ≤ f x₂ z₂)
    (hmove : (x₂, y₂, z₂) ∈ chocolateBarMoveSet f (x₁, y₁, z₁)) :
    chocolateBarGeomDigraph.Adj (chocolateBarCells f x₁ y₁ z₁) (chocolateBarCells f x₂ y₂ z₂) := by
  have hadj : ((chocolateBarDigraph f).induce { p : ℕ × ℕ × ℕ | p.2.1 ≤ f p.1 p.2.2 }).Adj
      ⟨(x₁, y₁, z₁), hy₁⟩ ⟨(x₂, y₂, z₂), hy₂⟩ :=
    induce_adj.mpr (chocolateBarDigraph_adj_iff.mpr (mem_chocolateBarMoveSet_iff.mp hmove))
  simpa only [induce_adj, chocolateBarValidIsoGeom_apply_coe] using
    (chocolateBarValidIsoGeom hf).map_rel_iff.mpr hadj

/-- Concrete groove cut on ceiling `f(x, z) = (x + z) / 3` from `(14, 3, 10)` (Nim-sum `7`) to
`(9, 3, 10)` (Nim-sum `0`) without height truncation (`min (f 9 10) 3 = min 6 3 = 3`), realized in
both `chocolateBarMoveSet f` and `chocolateBarGeomDigraph`. -/
theorem example_cut_14_3_10_to_9_3_10 :
    let f : ℕ → ℕ → ℕ := fun x z ↦ (x + z) / 3
    (9, 3, 10) ∈ chocolateBarMoveSet f (14, 3, 10) ∧
      chocolateBarGeomDigraph.Adj (chocolateBarCells f 14 3 10) (chocolateBarCells f 9 3 10) ∧
      14 ^^^ 3 ^^^ 10 = 7 ∧
      9 ^^^ 3 ^^^ 10 = 0 := by
  intro f
  have hmove : (9, 3, 10) ∈ chocolateBarMoveSet f (14, 3, 10) :=
    mem_chocolateBarMoveSet_iff.mpr (.inl ⟨9, by decide, by decide⟩)
  exact ⟨hmove,
    geom_adj_of_valid_move (IsMonotoneCeiling.add_div 3) (by decide) (by decide) hmove,
    by decide, by decide⟩

/-- Concrete groove cut on ceiling `f(x, z) = (x + z) / 3` from `(13, 6, 7)` (Nim-sum `12`) to
`(4, 3, 7)` (Nim-sum `0`) with simultaneous height truncation (`min (f 4 7) 6 = min 3 6 = 3` and
`f 4 7 = 3`), realized in both `chocolateBarMoveSet f` and `chocolateBarGeomDigraph`. -/
theorem example_cut_13_6_7_to_4_3_7 :
    let f : ℕ → ℕ → ℕ := fun x z ↦ (x + z) / 3
    (4, 3, 7) ∈ chocolateBarMoveSet f (13, 6, 7) ∧
      chocolateBarGeomDigraph.Adj (chocolateBarCells f 13 6 7) (chocolateBarCells f 4 3 7) ∧
      13 ^^^ 6 ^^^ 7 = 12 ∧
      4 ^^^ 3 ^^^ 7 = 0 ∧
      f 4 7 = 3 := by
  intro f
  have hmove : (4, 3, 7) ∈ chocolateBarMoveSet f (13, 6, 7) :=
    mem_chocolateBarMoveSet_iff.mpr (.inl ⟨4, by decide, by decide⟩)
  exact ⟨hmove,
    geom_adj_of_valid_move (IsMonotoneCeiling.add_div 3) (by decide) (by decide) hmove,
    by decide, by decide, by decide⟩

end CutExamples

end Papers.arxiv_2205_11884
