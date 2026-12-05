module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Order.Chain.SymmetricChain
public import Papers.arxiv_2212_02700.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Recursive Perimeter Peeling of Rectangles and the $L(2, k)$ Symmetric Chain Decomposition

This module formalizes Section 3 of `arXiv:2212.02700`:

1. **Recursive perimeter peeling (`peelRect`)**: Given an `H × M` rectangular grid
   `Fin H × Fin M` with rank `rectRank (r, c) = r + c` and top rank `(H - 1) + (M - 1)`,
   `peelRect H M` peels the outer left-bottom perimeter chain `(0, 0) → ⋯ → (H - 1, 0) → ⋯ →
   (H - 1, M - 1)` and (when `2 ≤ H` and `2 ≤ M`) the outer top-right perimeter chain
   `(0, 1) → ⋯ → (0, M - 1) → ⋯ → (H - 2, M - 1)`, then recurses on the inner
   `(H - 2) × (M - 2)` rectangle. `isSymmetricChainDecomp_peelRect` proves that `peelRect H M`
   is a symmetric chain decomposition of `Fin H × Fin M`.
2. **Grid pushforward into $L(m, n)$ (`RectChainGrid`)**: Any injective placement
   `grid : Fin H → Fin M → YoungLattice m n` (`0 < H`, `0 < M`) whose horizontal steps, left
   boundary vertical steps, and right boundary vertical steps are monotone in `YoungLattice m n`,
   whose ranks satisfy `(grid r c).rank = (grid 0 0).rank + r + c`, and whose extreme corners
   satisfy `(grid 0 0).rank + (grid (H - 1) (M - 1)).rank = m * n` pushes `peelRect H M` forward
   to a family `RectChainGrid.chains` of pairwise disjoint saturated symmetric chains of top
   rank `m * n` partitioning the grid image (`RectChainGrid.isSymmetricChain_of_mem_chains`,
   `RectChainGrid.pairwiseDisjoint_chains`, `RectChainGrid.biUnion_chains`).
3. **Symmetric chain decomposition of $L(2, k)$ (`l2Chain`, `l2Scd`)**: Formalizes the explicit
   symmetric chains `(t, t) → (t, t + 1) → ⋯ → (t, k - t) → (t + 1, k - t) → ⋯ → (k - t, k - t)`
   (`0 ≤ t ≤ k / 2`) indexing the parallel-chain rectangles of $C_7, C_8, C_9$.

## Main declarations

- `Papers.arxiv_2212_02700.rectRank`, `Papers.arxiv_2212_02700.peelRect`,
  `Papers.arxiv_2212_02700.isSymmetricChainDecomp_peelRect`.
- `Papers.arxiv_2212_02700.RectChainGrid`,
  `Papers.arxiv_2212_02700.RectChainGrid.chains`,
  `Papers.arxiv_2212_02700.RectChainGrid.isSymmetricChain_of_mem_chains`,
  `Papers.arxiv_2212_02700.RectChainGrid.pairwiseDisjoint_chains`,
  `Papers.arxiv_2212_02700.RectChainGrid.biUnion_chains`.
- `Papers.arxiv_2212_02700.l2ChainElem`, `Papers.arxiv_2212_02700.l2Chain`,
  `Papers.arxiv_2212_02700.l2Scd`, `Papers.arxiv_2212_02700.isSymmetricChainDecomp_l2Scd`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Section 3):

- Figures 1 & 2 (recursive perimeter peeling of a rectangle of parallel chains):
  `peelRect`, `isSymmetricChainDecomp_peelRect`, `RectChainGrid`.
- Figure 3 (symmetric chain decomposition of $L(2, k)$ indexing $C_7, C_8, C_9$):
  `l2ChainElem`, `l2Chain`, `l2Scd`, `isSymmetricChainDecomp_l2Scd`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2212_02700

/-! ### Recursive perimeter peeling of `Fin H × Fin M` -/

section PeelRect

/-- Coordinate-sum rank `r + c` on a rectangular grid `Fin H × Fin M`. -/
def rectRank {H M : ℕ} (p : Fin H × Fin M) : ℕ :=
  p.1.val + p.2.val

/-- Definitional unfolding of `rectRank`. -/
theorem rectRank_def {H M : ℕ} (p : Fin H × Fin M) : rectRank p = p.1.val + p.2.val :=
  rfl

/-- `rectRank` is strictly monotone on `Fin H × Fin M`. -/
theorem rectRank_strictMono {H M : ℕ} {p q : Fin H × Fin M} (hpq : p < q) :
    rectRank p < rectRank q := by
  rcases Prod.lt_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : p.1.val < q.1.val := h1
    have h2' : p.2.val ≤ q.2.val := h2
    simp only [rectRank_def]; omega
  · have h1' : p.1.val ≤ q.1.val := h1
    have h2' : p.2.val < q.2.val := h2
    simp only [rectRank_def]; omega

/-- Outer left-bottom perimeter chain `(0, 0) → ⋯ → (H' + 1, 0) → ⋯ → (H' + 1, M' + 1)`
of `Fin (H' + 2) × Fin (M' + 2)`. -/
def outerLeftBottom (H' M' : ℕ) : Finset (Fin (H' + 2) × Fin (M' + 2)) :=
  (Finset.univ.image fun r : Fin (H' + 2) ↦ (r, (0 : Fin (M' + 2)))) ∪
    (Finset.univ.image fun c : Fin (M' + 2) ↦ (Fin.last (H' + 1), c))

/-- Outer top-right perimeter chain `(0, 1) → ⋯ → (0, M' + 1) → ⋯ → (H', M' + 1)`
of `Fin (H' + 2) × Fin (M' + 2)`. -/
def outerTopRight (H' M' : ℕ) : Finset (Fin (H' + 2) × Fin (M' + 2)) :=
  (Finset.univ.image fun c : Fin (M' + 1) ↦ ((0 : Fin (H' + 2)), c.succ)) ∪
    (Finset.univ.image fun r : Fin (H' + 1) ↦ (r.castSucc, Fin.last (M' + 1)))

/-- Shift embedding `(r, c) ↦ (r + 1, c + 1)` from `Fin H' × Fin M'` into the interior of
`Fin (H' + 2) × Fin (M' + 2)`. -/
def shiftRectEmb (H' M' : ℕ) : (Fin H' × Fin M') ↪ (Fin (H' + 2) × Fin (M' + 2)) where
  toFun p := (p.1.succ.castSucc, p.2.succ.castSucc)
  inj' p q h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1' : p.1.val + 1 = q.1.val + 1 := congrArg Fin.val h1
    have h2' : p.2.val + 1 = q.2.val + 1 := congrArg Fin.val h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

@[simp]
theorem shiftRectEmb_apply {H' M' : ℕ} (p : Fin H' × Fin M') :
    shiftRectEmb H' M' p = (p.1.succ.castSucc, p.2.succ.castSucc) :=
  rfl

/-- Shifting a rectangle point by `(1, 1)` increases its rank by `2`. -/
theorem rectRank_shiftRectEmb {H' M' : ℕ} (p : Fin H' × Fin M') :
    rectRank (shiftRectEmb H' M' p) = rectRank p + 2 := by
  simp only [rectRank_def, shiftRectEmb_apply, Fin.val_castSucc, Fin.val_succ]
  omega

/-- Recursive perimeter peeling of `Fin H × Fin M` into saturated symmetric chains. -/
def peelRect : (H M : ℕ) → Finset (Finset (Fin H × Fin M))
  | 0, _ => ∅
  | _, 0 => ∅
  | 1, _M + 1 => {Finset.univ}
  | _H + 2, 1 => {Finset.univ}
  | H' + 2, M' + 2 =>
    insert (outerLeftBottom H' M')
      (insert (outerTopRight H' M')
        ((peelRect H' M').image fun C ↦ C.map (shiftRectEmb H' M')))

private lemma isSymmetricChain_outerLeftBottom (H' M' : ℕ) :
    Order.IsSymmetricChain rectRank (H' + M' + 2) (outerLeftBottom H' M') := by
  have himg : (outerLeftBottom H' M').image rectRank = Finset.Icc 0 (H' + M' + 2) := by
    ext k
    simp only [outerLeftBottom, Finset.image_union, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro (⟨_, ⟨r, rfl⟩, rfl⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
      · simp only [rectRank_def, Fin.val_zero, add_zero]; omega
      · simp only [rectRank_def, Fin.val_last]; omega
    · rintro ⟨_, hk⟩
      by_cases hkr : k ≤ H' + 1
      · left
        refine ⟨(⟨k, by omega⟩, 0), ⟨⟨k, by omega⟩, rfl⟩, ?_⟩
        simp [rectRank_def]
      · right
        refine ⟨(Fin.last (H' + 1), ⟨k - (H' + 1), by omega⟩),
          ⟨⟨k - (H' + 1), by omega⟩, rfl⟩, ?_⟩
        simp only [rectRank_def, Fin.val_last]; omega
  refine ⟨⟨(0, 0), by simp [outerLeftBottom]⟩, ⟨?_, fun x _ y _ hxy ↦ rectRank_strictMono hxy,
    0, H' + M' + 2, himg⟩, 0, by omega, by simpa using himg⟩
  intro p hp q hq _
  simp only [Finset.mem_coe, outerLeftBottom, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hp hq
  rcases hp with ⟨r₁, rfl⟩ | ⟨c₁, rfl⟩ <;> rcases hq with ⟨r₂, rfl⟩ | ⟨c₂, rfl⟩
  · rcases le_total r₁ r₂ with h | h
    · exact Or.inl ⟨h, le_rfl⟩
    · exact Or.inr ⟨h, le_rfl⟩
  · exact Or.inl ⟨Fin.le_last r₁, Fin.zero_le c₂⟩
  · exact Or.inr ⟨Fin.le_last r₂, Fin.zero_le c₁⟩
  · rcases le_total c₁ c₂ with h | h
    · exact Or.inl ⟨le_rfl, h⟩
    · exact Or.inr ⟨le_rfl, h⟩

private lemma isSymmetricChain_outerTopRight (H' M' : ℕ) :
    Order.IsSymmetricChain rectRank (H' + M' + 2) (outerTopRight H' M') := by
  have himg : (outerTopRight H' M').image rectRank = Finset.Icc 1 (H' + M' + 1) := by
    ext k
    simp only [outerTopRight, Finset.image_union, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro (⟨_, ⟨c, rfl⟩, rfl⟩ | ⟨_, ⟨r, rfl⟩, rfl⟩)
      · simp only [rectRank_def, Fin.val_zero, zero_add, Fin.val_succ]; omega
      · simp only [rectRank_def, Fin.val_castSucc, Fin.val_last]; omega
    · rintro ⟨hk1, hk2⟩
      by_cases hkc : k ≤ M' + 1
      · left
        refine ⟨(0, (⟨k - 1, by omega⟩ : Fin (M' + 1)).succ), ⟨⟨k - 1, by omega⟩, rfl⟩, ?_⟩
        simp only [rectRank_def, Fin.val_zero, zero_add, Fin.val_succ]; omega
      · right
        refine ⟨((⟨k - (M' + 1), by omega⟩ : Fin (H' + 1)).castSucc, Fin.last (M' + 1)),
          ⟨⟨k - (M' + 1), by omega⟩, rfl⟩, ?_⟩
        simp only [rectRank_def, Fin.val_castSucc, Fin.val_last]; omega
  refine ⟨⟨(0, ⟨1, by omega⟩), by
      simp only [outerTopRight, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩,
    ⟨?_, fun x _ y _ hxy ↦ rectRank_strictMono hxy, 1, H' + M' + 1, himg⟩,
    1, by omega, by simpa [show H' + M' + 2 - 1 = H' + M' + 1 by omega] using himg⟩
  intro p hp q hq _
  simp only [Finset.mem_coe, outerTopRight, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hp hq
  rcases hp with ⟨c₁, rfl⟩ | ⟨r₁, rfl⟩ <;> rcases hq with ⟨c₂, rfl⟩ | ⟨r₂, rfl⟩
  · rcases le_total c₁ c₂ with h | h
    · exact Or.inl ⟨le_rfl, Fin.succ_le_succ_iff.mpr h⟩
    · exact Or.inr ⟨le_rfl, Fin.succ_le_succ_iff.mpr h⟩
  · exact Or.inl ⟨Fin.zero_le _, Fin.le_last _⟩
  · exact Or.inr ⟨Fin.zero_le _, Fin.le_last _⟩
  · rcases le_total r₁ r₂ with h | h
    · exact Or.inl ⟨Fin.castSucc_le_castSucc_iff.mpr h, le_rfl⟩
    · exact Or.inr ⟨Fin.castSucc_le_castSucc_iff.mpr h, le_rfl⟩

private lemma isSymmetricChain_shiftRectEmb {H' M' : ℕ} {C : Finset (Fin H' × Fin M')}
    (hC : Order.IsSymmetricChain rectRank (H' - 1 + (M' - 1)) C) :
    Order.IsSymmetricChain rectRank (H' + M' + 2) (C.map (shiftRectEmb H' M')) := by
  rcases hC with ⟨hne, ⟨hchain, _, _, _, _⟩, lo, h2lo, himg⟩
  have hH' : 1 ≤ H' := by
    obtain ⟨p, _⟩ := hne
    have := p.1.isLt; omega
  have hM' : 1 ≤ M' := by
    obtain ⟨p, _⟩ := hne
    have := p.2.isLt; omega
  have himg' : (C.map (shiftRectEmb H' M')).image rectRank =
      Finset.Icc (lo + 2) (H' + M' + 2 - (lo + 2)) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p, hpC, rfl⟩, rfl⟩
      rw [rectRank_shiftRectEmb]
      have hp : rectRank p ∈ Finset.Icc lo (H' - 1 + (M' - 1) - lo) :=
        himg ▸ Finset.mem_image_of_mem rectRank hpC
      rw [Finset.mem_Icc] at hp
      omega
    · rintro ⟨hk1, hk2⟩
      have hmem : k - 2 ∈ Finset.Icc lo (H' - 1 + (M' - 1) - lo) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← himg, Finset.mem_image] at hmem
      rcases hmem with ⟨p, hpC, hpk⟩
      refine ⟨shiftRectEmb H' M' p, ⟨p, hpC, rfl⟩, ?_⟩
      rw [rectRank_shiftRectEmb]; omega
  refine ⟨hne.map (f := shiftRectEmb H' M'),
    ⟨?_, fun x _ y _ hxy ↦ rectRank_strictMono hxy, lo + 2, H' + M' + 2 - (lo + 2), himg'⟩,
    lo + 2, by omega, himg'⟩
  intro x hx y hy hne_xy
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  rcases hx with ⟨p, hpC, rfl⟩
  rcases hy with ⟨q, hqC, rfl⟩
  have hpq : p ≠ q := fun h ↦ hne_xy (congrArg _ h)
  rcases hchain hpC hqC hpq with hle | hle
  · exact Or.inl ⟨Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hle.1),
      Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hle.2)⟩
  · exact Or.inr ⟨Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hle.1),
      Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr hle.2)⟩

private lemma peelRect_case_one_row (M : ℕ) :
    Order.IsSymmetricChainDecomp (rectRank (H := 1) (M := M + 1)) (1 - 1 + (M + 1 - 1))
      (peelRect 1 (M + 1)) := by
  rw [peelRect, Order.isSymmetricChainDecomp_iff]
  refine ⟨?_, by simp, by simp⟩
  intro C hC
  rw [Finset.mem_singleton] at hC
  subst hC
  have himg : (Finset.univ : Finset (Fin 1 × Fin (M + 1))).image rectRank = Finset.Icc 0 M := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, rfl⟩
      simp only [rectRank_def, Fin.eq_zero p.1, Fin.val_zero, zero_add]; omega
    · rintro ⟨_, hk⟩
      exact ⟨(0, ⟨k, by omega⟩), by simp [rectRank_def]⟩
  refine ⟨Finset.univ_nonempty, ⟨?_, fun x _ y _ hxy ↦ rectRank_strictMono hxy, 0, M, himg⟩,
    0, by omega, by simpa using himg⟩
  intro p _ q _ _
  have hp1 : p.1 = 0 := Fin.eq_zero p.1
  have hq1 : q.1 = 0 := Fin.eq_zero q.1
  rcases le_total p.2 q.2 with h | h
  · exact Or.inl ⟨by simp [hp1, hq1], h⟩
  · exact Or.inr ⟨by simp [hp1, hq1], h⟩

private lemma peelRect_case_one_col (H' : ℕ) :
    Order.IsSymmetricChainDecomp (rectRank (H := H' + 2) (M := 1)) (H' + 2 - 1 + (1 - 1))
      (peelRect (H' + 2) 1) := by
  rw [peelRect, Order.isSymmetricChainDecomp_iff]
  refine ⟨?_, by simp, by simp⟩
  intro C hC
  rw [Finset.mem_singleton] at hC
  subst hC
  have himg : (Finset.univ : Finset (Fin (H' + 2) × Fin 1)).image rectRank =
      Finset.Icc 0 (H' + 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, rfl⟩
      simp only [rectRank_def, Fin.eq_zero p.2, Fin.val_zero, add_zero]; omega
    · rintro ⟨_, hk⟩
      exact ⟨(⟨k, by omega⟩, 0), by simp [rectRank_def]⟩
  refine ⟨Finset.univ_nonempty,
    ⟨?_, fun x _ y _ hxy ↦ rectRank_strictMono hxy, 0, H' + 1, himg⟩,
    0, by omega, by simpa using himg⟩
  intro p _ q _ _
  have hp2 : p.2 = 0 := Fin.eq_zero p.2
  have hq2 : q.2 = 0 := Fin.eq_zero q.2
  rcases le_total p.1 q.1 with h | h
  · exact Or.inl ⟨h, by simp [hp2, hq2]⟩
  · exact Or.inr ⟨h, by simp [hp2, hq2]⟩

private lemma disjoint_outerLeftBottom_outerTopRight (H' M' : ℕ) :
    Disjoint (outerLeftBottom H' M') (outerTopRight H' M') := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [outerLeftBottom, outerTopRight, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hp1 hp2
  rcases hp1 with ⟨r₁, rfl⟩ | ⟨c₁, rfl⟩ <;> rcases hp2 with ⟨c₂, h⟩ | ⟨r₂, h⟩
  · have h2 := congrArg (fun x ↦ x.2.val) h; simp at h2
  · have h2 := congrArg (fun x ↦ x.2.val) h; simp at h2
  · have h1 := congrArg (fun x ↦ x.1.val) h; simp at h1
  · have h1 := congrArg (fun x ↦ x.1.val) h; simp at h1; omega

private lemma disjoint_outerLeftBottom_shift {H' M' : ℕ} (C : Finset (Fin H' × Fin M')) :
    Disjoint (outerLeftBottom H' M') (C.map (shiftRectEmb H' M')) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [outerLeftBottom, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp1
  rw [Finset.mem_map] at hp2
  rcases hp2 with ⟨q, _, rfl⟩
  rcases hp1 with ⟨r₁, h⟩ | ⟨c₁, h⟩
  · have h2 := congrArg (fun x ↦ x.2.val) h; simp at h2
  · have h1 := congrArg (fun x ↦ x.1.val) h; simp at h1; omega

private lemma disjoint_outerTopRight_shift {H' M' : ℕ} (C : Finset (Fin H' × Fin M')) :
    Disjoint (outerTopRight H' M') (C.map (shiftRectEmb H' M')) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [outerTopRight, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp1
  rw [Finset.mem_map] at hp2
  rcases hp2 with ⟨q, _, rfl⟩
  rcases hp1 with ⟨c₁, h⟩ | ⟨r₁, h⟩
  · have h1 := congrArg (fun x ↦ x.1.val) h; simp at h1
  · have h2 := congrArg (fun x ↦ x.2.val) h; simp at h2; omega

/-- Recursive perimeter peeling `peelRect H M` is a symmetric chain decomposition of
`Fin H × Fin M` with respect to `rectRank` and top rank `(H - 1) + (M - 1)`. -/
theorem isSymmetricChainDecomp_peelRect (H M : ℕ) :
    Order.IsSymmetricChainDecomp (rectRank (H := H) (M := M)) (H - 1 + (M - 1)) (peelRect H M) := by
  induction H using Nat.strong_induction_on generalizing M with
  | ind H ih =>
    rcases H with _ | H1
    · simp [peelRect]
    · rcases H1 with _ | H'
      · rcases M with _ | M'
        · simp [peelRect]
        · exact peelRect_case_one_row M'
      · rcases M with _ | M1
        · simp [peelRect]
        · rcases M1 with _ | M'
          · exact peelRect_case_one_col H'
          · have ih' := ih H' (by omega) M'
            have htop : H' + 2 - 1 + (M' + 2 - 1) = H' + M' + 2 := by omega
            rw [htop, peelRect, Order.isSymmetricChainDecomp_iff]
            refine ⟨?_, ?_, ?_⟩
            · intro C hC
              simp only [Finset.mem_insert, Finset.mem_image] at hC
              rcases hC with rfl | rfl | ⟨C₀, hC₀, rfl⟩
              · exact isSymmetricChain_outerLeftBottom H' M'
              · exact isSymmetricChain_outerTopRight H' M'
              · exact isSymmetricChain_shiftRectEmb (ih'.isSymmetricChain hC₀)
            · intro C₁ hC₁ C₂ hC₂ hne
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hC₁ hC₂
              rcases hC₁ with rfl | rfl | ⟨D₁, hD₁, rfl⟩ <;>
                rcases hC₂ with rfl | rfl | ⟨D₂, hD₂, rfl⟩
              · exact absurd rfl hne
              · exact disjoint_outerLeftBottom_outerTopRight H' M'
              · exact disjoint_outerLeftBottom_shift D₂
              · exact (disjoint_outerLeftBottom_outerTopRight H' M').symm
              · exact absurd rfl hne
              · exact disjoint_outerTopRight_shift D₂
              · exact (disjoint_outerLeftBottom_shift D₁).symm
              · exact (disjoint_outerTopRight_shift D₁).symm
              · exact (Finset.disjoint_map (shiftRectEmb H' M')).mpr
                  (ih'.pairwiseDisjoint hD₁ hD₂ fun h ↦ hne (congrArg _ h))
            · ext p
              simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, id_eq,
                Finset.mem_univ, iff_true]
              by_cases hc0 : p.2.val = 0
              · refine ⟨outerLeftBottom H' M', Or.inl rfl, ?_⟩
                simp only [outerLeftBottom, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                  true_and]
                exact Or.inl ⟨p.1, Prod.ext rfl (Fin.ext hc0.symm)⟩
              · by_cases hr_last : p.1.val = H' + 1
                · refine ⟨outerLeftBottom H' M', Or.inl rfl, ?_⟩
                  simp only [outerLeftBottom, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                    true_and]
                  exact Or.inr ⟨p.2, Prod.ext (Fin.ext hr_last.symm) rfl⟩
                · by_cases hr0 : p.1.val = 0
                  · refine ⟨outerTopRight H' M', Or.inr (Or.inl rfl), ?_⟩
                    simp only [outerTopRight, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                      true_and]
                    refine Or.inl ⟨⟨p.2.val - 1, by omega⟩,
                      Prod.ext (Fin.ext hr0.symm) (Fin.ext ?_)⟩
                    simp only [Fin.val_succ]; omega
                  · by_cases hc_last : p.2.val = M' + 1
                    · refine ⟨outerTopRight H' M', Or.inr (Or.inl rfl), ?_⟩
                      simp only [outerTopRight, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                        true_and]
                      refine Or.inr ⟨⟨p.1.val, by omega⟩, Prod.ext (Fin.ext rfl) (Fin.ext ?_)⟩
                      simp only [Fin.val_last]; omega
                    · let q : Fin H' × Fin M' := (⟨p.1.val - 1, by omega⟩, ⟨p.2.val - 1, by omega⟩)
                      obtain ⟨D, ⟨hD, hqD⟩, _⟩ := ih'.existsUnique_mem q
                      refine ⟨D.map (shiftRectEmb H' M'), Or.inr (Or.inr ⟨D, hD, rfl⟩), ?_⟩
                      rw [Finset.mem_map]
                      refine ⟨q, hqD, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;>
                        simp only [shiftRectEmb_apply, Fin.val_castSucc, Fin.val_succ, q] <;> omega

end PeelRect

/-! ### Grid pushforward into $L(m, n)$ -/

section GridPushforward

/-- Elementary single-step relation along a perimeter-peeled chain in `Fin H × Fin M`:
either a horizontal right step `(r, c) → (r, c + 1)`, a left-boundary vertical down step
`(r, d) → (r + 1, d)` with `d ≤ r` and `r + 1 + d < H`, or a right-boundary vertical down step
`(r, M - 1 - d) → (r + 1, M - 1 - d)` with `d ≤ r` and `r + 1 + d + 1 < H`. -/
def IsPeelStep (H M : ℕ) (p q : Fin H × Fin M) : Prop :=
  (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨
    (p.2 = q.2 ∧ p.1.val + 1 = q.1.val ∧ p.2.val ≤ p.1.val ∧ p.1.val + 1 + p.2.val < H) ∨
    (p.2 = q.2 ∧ p.1.val + 1 = q.1.val ∧
      M - 1 - p.2.val ≤ p.1.val ∧ p.1.val + 1 + (M - 1 - p.2.val) + 1 < H)

private lemma isPeelStep_shiftRectEmb {H' M' : ℕ} {p q : Fin H' × Fin M'}
    (h : IsPeelStep H' M' p q) :
    IsPeelStep (H' + 2) (M' + 2) (shiftRectEmb H' M' p) (shiftRectEmb H' M' q) := by
  simp only [IsPeelStep, shiftRectEmb_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)

private lemma peelRect_has_isPeelStep (H M : ℕ) :
    ∀ C ∈ peelRect H M, ∀ p ∈ C, ∀ q ∈ C, rectRank p + 1 = rectRank q → IsPeelStep H M p q := by
  induction H using Nat.strong_induction_on generalizing M with
  | ind H ih =>
    rcases H with _ | H1
    · intro C hC; simp [peelRect] at hC
    · rcases H1 with _ | H'
      · rcases M with _ | M'
        · intro C hC; simp [peelRect] at hC
        · intro C hC p _ q _ hrk
          simp only [IsPeelStep, rectRank_def] at hrk ⊢
          have hp1 : p.1 = 0 := Fin.eq_zero p.1
          have hq1 : q.1 = 0 := Fin.eq_zero q.1
          exact Or.inl ⟨hp1.trans hq1.symm, by simp [hp1, hq1] at hrk; omega⟩
      · rcases M with _ | M1
        · intro C hC; simp [peelRect] at hC
        · rcases M1 with _ | M'
          · intro C hC p _ q _ hrk
            simp only [IsPeelStep, rectRank_def] at hrk ⊢
            have hp2 : p.2 = 0 := Fin.eq_zero p.2
            have hq2 : q.2 = 0 := Fin.eq_zero q.2
            exact Or.inr (Or.inl ⟨hp2.trans hq2.symm, by simp [hp2, hq2] at hrk; omega,
              by simp [hp2], by simp [hp2, hq2] at hrk; omega⟩)
          · intro C hC p hp q hq hrk
            rw [peelRect, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hC
            rcases hC with rfl | rfl | ⟨D, hD, rfl⟩
            · simp only [outerLeftBottom, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and] at hp hq
              rcases hp with ⟨r₁, rfl⟩ | ⟨c₁, rfl⟩ <;> rcases hq with ⟨r₂, rfl⟩ | ⟨c₂, rfl⟩
              all_goals simp only [IsPeelStep, rectRank_def, Fin.val_zero, Fin.val_last] at hrk ⊢
              · exact Or.inr (Or.inl ⟨trivial, by omega, by simp, by omega⟩)
              · by_cases hc₂ : c₂.val = 0
                · exact Or.inr (Or.inl ⟨Fin.ext (by simp [hc₂]), by omega, by simp, by omega⟩)
                · have hr₁ : r₁.val = H' + 1 := by omega
                  exact Or.inl ⟨Fin.ext (by simp [hr₁]), by omega⟩
              · omega
              · exact Or.inl ⟨trivial, by omega⟩
            · simp only [outerTopRight, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and] at hp hq
              rcases hp with ⟨c₁, rfl⟩ | ⟨r₁, rfl⟩ <;> rcases hq with ⟨c₂, rfl⟩ | ⟨r₂, rfl⟩
              all_goals
                simp only [IsPeelStep, rectRank_def, Fin.val_zero, Fin.val_last, Fin.val_succ,
                  Fin.val_castSucc] at hrk ⊢
              · exact Or.inl ⟨trivial, by omega⟩
              · by_cases hr₂ : r₂.val = 0
                · exact Or.inl ⟨Fin.ext (by simp [hr₂]), by omega⟩
                · have hc₁ : c₁.val = M' := by omega
                  exact Or.inr (Or.inr ⟨Fin.ext (by simp [hc₁]), by omega, by omega, by omega⟩)
              · omega
              · exact Or.inr (Or.inr ⟨trivial, by omega, by omega, by omega⟩)
            · rw [Finset.mem_map] at hp hq
              rcases hp with ⟨p₀, hp₀, rfl⟩
              rcases hq with ⟨q₀, hq₀, rfl⟩
              rw [rectRank_shiftRectEmb, rectRank_shiftRectEmb] at hrk
              exact isPeelStep_shiftRectEmb
                (ih H' (by omega) M' D hD p₀ hp₀ q₀ hq₀ (by omega))

/-- An `H × M` grid of elements of `YoungLattice m n` (`0 < H`, `0 < M`) whose perimeter-peeling
steps are monotone in `YoungLattice m n` and whose ranks match `(grid 0 0).rank + r + c` with
symmetric extreme corners. -/
structure RectChainGrid (m n H M : ℕ) where
  /-- Nonzero row count `0 < H`. -/
  posH : 0 < H
  /-- Nonzero column count `0 < M`. -/
  posM : 0 < M
  /-- The grid placement `(r, c) ↦ grid r c` in `YoungLattice m n`. -/
  grid : Fin H → Fin M → YoungLattice m n
  /-- Injectivity of the grid placement on `Fin H × Fin M`. -/
  injective : Function.Injective fun p : Fin H × Fin M ↦ grid p.1 p.2
  /-- Monotonicity along horizontal edges `(r, c) → (r, c + 1)`. -/
  horiz_step : ∀ (r : Fin H) (c : Fin M) (hc : c.val + 1 < M),
    grid r c ≤ grid r ⟨c.val + 1, hc⟩
  /-- Monotonicity along left-boundary vertical edges `(r, d) → (r + 1, d)`. -/
  left_vert_step : ∀ (d r : ℕ) (hd : d < M) (_hr1 : d ≤ r) (hr2 : r + 1 + d < H),
    grid ⟨r, by omega⟩ ⟨d, hd⟩ ≤ grid ⟨r + 1, by omega⟩ ⟨d, hd⟩
  /-- Monotonicity along right-boundary vertical edges `(r, M - 1 - d) → (r + 1, M - 1 - d)`. -/
  right_vert_step : ∀ (d r : ℕ) (hd : d < M) (_hr1 : d ≤ r) (hr2 : r + 1 + d + 1 < H),
    grid ⟨r, by omega⟩ ⟨M - 1 - d, by omega⟩ ≤ grid ⟨r + 1, by omega⟩ ⟨M - 1 - d, by omega⟩
  /-- Additive rank formula `(grid r c).rank = (grid 0 0).rank + r + c`. -/
  rank_entry : ∀ (r : Fin H) (c : Fin M),
    (grid r c).rank = (grid ⟨0, posH⟩ ⟨0, posM⟩).rank + r.val + c.val
  /-- Corner symmetry `(grid 0 0).rank + (grid (H - 1) (M - 1)).rank = m * n`. -/
  symm_corners :
    (grid ⟨0, posH⟩ ⟨0, posM⟩).rank +
      (grid ⟨H - 1, Nat.sub_lt posH Nat.one_pos⟩ ⟨M - 1, Nat.sub_lt posM Nat.one_pos⟩).rank = m * n

namespace RectChainGrid

variable {m n H M : ℕ} (G : RectChainGrid m n H M)

/-- Embedding `Fin H × Fin M ↪ YoungLattice m n` induced by `G.grid`. -/
def emb : (Fin H × Fin M) ↪ YoungLattice m n :=
  ⟨fun p ↦ G.grid p.1 p.2, G.injective⟩

/-- The finite set of symmetric chains obtained by pushing `peelRect H M` forward along `G.emb`. -/
def chains : Finset (Finset (YoungLattice m n)) :=
  (peelRect H M).image fun C ↦ C.map G.emb

/-- The finite set of all elements of `YoungLattice m n` covered by `G.grid`. -/
def support : Finset (YoungLattice m n) :=
  Finset.univ.map G.emb

/-- Membership in `G.support` means being an entry `G.grid p.1 p.2`. -/
theorem mem_support {a : YoungLattice m n} :
    a ∈ G.support ↔ ∃ p : Fin H × Fin M, G.grid p.1 p.2 = a := by
  simp [support, emb]

private lemma le_of_isPeelStep {p q : Fin H × Fin M} (h : IsPeelStep H M p q) :
    G.grid p.1 p.2 ≤ G.grid q.1 q.2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have hq : q = (p.1, ⟨p.2.val + 1, by omega⟩) := Prod.ext h1.symm (Fin.ext h2.symm)
    rw [hq]
    exact G.horiz_step p.1 p.2 (by omega)
  · have hp : p = (⟨p.1.val, p.1.isLt⟩, ⟨p.2.val, p.2.isLt⟩) := rfl
    have hq : q = (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, p.2.isLt⟩) :=
      Prod.ext (Fin.ext h2.symm) h1.symm
    rw [hp, hq]
    exact G.left_vert_step p.2.val p.1.val p.2.isLt h3 h4
  · set d := M - 1 - p.2.val
    have hlhs : G.grid p.1 p.2 = G.grid ⟨p.1.val, p.1.isLt⟩ ⟨M - 1 - d, by omega⟩ := by
      congr 1
      exact Fin.ext (by simp [d]; omega)
    have hrhs : G.grid q.1 q.2 = G.grid ⟨p.1.val + 1, by omega⟩ ⟨M - 1 - d, by omega⟩ := by
      congr 1
      · exact Fin.ext h2.symm
      · rw [← h1]
        exact Fin.ext (by simp [d]; omega)
    rw [hlhs, hrhs]
    exact G.right_vert_step d p.1.val (by omega) h3 h4

/-- Every chain in `G.chains` is a symmetric chain in `YoungLattice m n` of top rank `m * n`. -/
theorem isSymmetricChain_of_mem_chains {D : Finset (YoungLattice m n)} (hD : D ∈ G.chains) :
    Order.IsSymmetricChain YoungLattice.rank (m * n) D := by
  rw [chains, Finset.mem_image] at hD
  rcases hD with ⟨C, hC, rfl⟩
  have hSCD := isSymmetricChainDecomp_peelRect H M
  have hsym := hSCD.isSymmetricChain hC
  rcases hsym with ⟨hne, ⟨hchain, _, _, _, _⟩, lo, h2lo, himg⟩
  have hposH := G.posH
  have hposM := G.posM
  let base := (G.grid ⟨0, hposH⟩ ⟨0, hposM⟩).rank
  have hbase : 2 * base + (H - 1 + (M - 1)) = m * n := by
    have hcorner := G.symm_corners
    have hlast := G.rank_entry ⟨H - 1, Nat.sub_lt hposH Nat.one_pos⟩
      ⟨M - 1, Nat.sub_lt hposM Nat.one_pos⟩
    dsimp only [base] at hcorner hlast ⊢
    omega
  have hrank : ∀ p : Fin H × Fin M, YoungLattice.rank (G.emb p) = base + rectRank p := fun p ↦ by
    change (G.grid p.1 p.2).rank = base + (p.1.val + p.2.val)
    rw [G.rank_entry]
    dsimp only [base]
    omega
  have himg' : (C.map G.emb).image YoungLattice.rank =
      Finset.Icc (base + lo) (m * n - (base + lo)) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨p, hpC, rfl⟩, rfl⟩
      rw [hrank p]
      have hp := Finset.mem_Icc.mp (himg ▸ Finset.mem_image_of_mem rectRank hpC)
      omega
    · rintro ⟨hk1, hk2⟩
      have hmem : k - base ∈ Finset.Icc lo (H - 1 + (M - 1) - lo) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← himg, Finset.mem_image] at hmem
      rcases hmem with ⟨p, hpC, hpk⟩
      refine ⟨G.emb p, ⟨p, hpC, rfl⟩, ?_⟩
      rw [hrank p]; omega
  have hwalk : ∀ (k : ℕ) (p q : Fin H × Fin M), p ∈ C → q ∈ C →
      rectRank q - rectRank p = k → rectRank p ≤ rectRank q → G.emb p ≤ G.emb q := by
    intro k
    induction k with
    | zero =>
      intro p q hpC hqC hdiff hle
      have hrk_eq : rectRank p = rectRank q := by omega
      rcases eq_or_ne p q with rfl | hpq
      · exact le_rfl
      · rcases hchain hpC hqC hpq with hlt | hlt
        · exact ((rectRank_strictMono (lt_of_le_of_ne hlt hpq)).ne hrk_eq).elim
        · exact ((rectRank_strictMono (lt_of_le_of_ne hlt hpq.symm)).ne hrk_eq.symm).elim
    | succ k ihk =>
      intro p q hpC hqC hdiff hle
      have hmid_mem : rectRank p + 1 ∈ Finset.Icc lo (H - 1 + (M - 1) - lo) := by
        have hp_mem := Finset.mem_Icc.mp (himg ▸ Finset.mem_image_of_mem rectRank hpC)
        have hq_mem := Finset.mem_Icc.mp (himg ▸ Finset.mem_image_of_mem rectRank hqC)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← himg, Finset.mem_image] at hmid_mem
      rcases hmid_mem with ⟨r, hrC, hr_rk⟩
      have hstep := peelRect_has_isPeelStep H M C hC p hpC r hrC hr_rk.symm
      exact le_trans (G.le_of_isPeelStep hstep) (ihk r q hrC hqC (by omega) (by omega))
  refine ⟨hne.map (f := G.emb),
    ⟨?_, fun x _ y _ hxy ↦ YoungLattice.rank_strictMono hxy,
      base + lo, m * n - (base + lo), himg'⟩,
    base + lo, by omega, himg'⟩
  intro x hx y hy hne_xy
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  rcases hx with ⟨p, hpC, rfl⟩
  rcases hy with ⟨q, hqC, rfl⟩
  have hpq : p ≠ q := fun h ↦ hne_xy (congrArg _ h)
  rcases hchain hpC hqC hpq with hle | hle
  · have hlt := lt_of_le_of_ne hle hpq
    have hrk := rectRank_strictMono hlt
    exact Or.inl (hwalk (rectRank q - rectRank p) p q hpC hqC rfl hrk.le)
  · have hlt := lt_of_le_of_ne hle hpq.symm
    have hrk := rectRank_strictMono hlt
    exact Or.inr (hwalk (rectRank p - rectRank q) q p hqC hpC rfl hrk.le)

/-- The chains in `G.chains` are pairwise disjoint. -/
theorem pairwiseDisjoint_chains :
    (G.chains : Set (Finset (YoungLattice m n))).PairwiseDisjoint id := by
  intro D₁ hD₁ D₂ hD₂ hne
  rw [Finset.mem_coe, chains, Finset.mem_image] at hD₁ hD₂
  rcases hD₁ with ⟨C₁, hC₁, rfl⟩
  rcases hD₂ with ⟨C₂, hC₂, rfl⟩
  exact (Finset.disjoint_map G.emb).mpr
    ((isSymmetricChainDecomp_peelRect H M).pairwiseDisjoint hC₁ hC₂
      fun h ↦ hne (congrArg _ h))

/-- The union of the chains in `G.chains` equals `G.support`. -/
theorem biUnion_chains : G.chains.biUnion id = G.support := by
  ext x
  simp only [chains, support, Finset.mem_biUnion, Finset.mem_image, id_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨C, _, rfl⟩, hx⟩
    rw [Finset.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    exact Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩
  · intro hx
    rw [Finset.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    obtain ⟨C, ⟨hC, hpC⟩, _⟩ := (isSymmetricChainDecomp_peelRect H M).existsUnique_mem p
    exact ⟨C.map G.emb, ⟨C, hC, rfl⟩, Finset.mem_map.mpr ⟨p, hpC, rfl⟩⟩

end RectChainGrid

end GridPushforward

/-! ### Explicit symmetric chain decomposition of $L(2, k)$ -/

section L2SCD

/-- The `l`-th element (`0 ≤ l < 2 * (k - 2 * t) + 1`) along the `t`-th symmetric chain of
`YoungLattice 2 k` (`2 * t ≤ k`), tracing `(t, t) → ⋯ → (t, k - t) → ⋯ → (k - t, k - t)`. -/
def l2ChainElem (k t : ℕ) (ht : 2 * t ≤ k) (l : Fin (2 * (k - 2 * t) + 1)) : YoungLattice 2 k where
  val i :=
    if l.val ≤ k - 2 * t then
      if i.val = 0 then t else t + l.val
    else
      if i.val = 0 then t + (l.val - (k - 2 * t)) else k - t
  monotone i₁ i₂ hij := by
    fin_cases i₁ <;> fin_cases i₂ <;> simp only [Fin.le_iff_val_le_val] at hij
    all_goals dsimp only; split_ifs <;> omega
  le_top i := by
    fin_cases i <;> simp <;> split_ifs <;> omega

/-- The `t`-th symmetric chain of `YoungLattice 2 k` for `2 * t ≤ k`. -/
def l2Chain (k t : ℕ) (ht : 2 * t ≤ k) : Finset (YoungLattice 2 k) :=
  Finset.univ.image (l2ChainElem k t ht)

/-- The collection of symmetric chains `l2Chain k t` for `0 ≤ t ≤ k / 2`. -/
def l2Scd (k : ℕ) : Finset (Finset (YoungLattice 2 k)) :=
  Finset.univ.image fun t : Fin (k / 2 + 1) ↦ l2Chain k t.val (by omega)

/-- Unfolding lemma for `l2Chain`. -/
theorem l2Chain_def (k t : ℕ) (ht : 2 * t ≤ k) :
    l2Chain k t ht = Finset.univ.image (l2ChainElem k t ht) := rfl

/-- Unfolding lemma for `l2Scd`. -/
theorem l2Scd_def (k : ℕ) :
    l2Scd k = Finset.univ.image fun t : Fin (k / 2 + 1) ↦ l2Chain k t.val (by omega) := rfl

@[simp]
theorem rank_l2ChainElem (k t : ℕ) (ht : 2 * t ≤ k) (l : Fin (2 * (k - 2 * t) + 1)) :
    (l2ChainElem k t ht l).rank = 2 * t + l.val := by
  simp only [YoungLattice.rank_def, Fin.sum_univ_two, l2ChainElem]
  split_ifs <;> omega

/-- Coordinate 0 of `l2ChainElem k t ht l`. -/
theorem l2ChainElem_val_zero (k t : ℕ) (ht : 2 * t ≤ k) (l : Fin (2 * (k - 2 * t) + 1)) :
    (l2ChainElem k t ht l).val 0 =
      if l.val ≤ k - 2 * t then t else t + (l.val - (k - 2 * t)) :=
  rfl

/-- Coordinate 1 of `l2ChainElem k t ht l`. -/
theorem l2ChainElem_val_one (k t : ℕ) (ht : 2 * t ≤ k) (l : Fin (2 * (k - 2 * t) + 1)) :
    (l2ChainElem k t ht l).val 1 =
      if l.val ≤ k - 2 * t then t + l.val else k - t :=
  rfl

/-- Injectivity of `l2ChainElem k t ht`. -/
theorem l2ChainElem_injective (k t : ℕ) (ht : 2 * t ≤ k) :
    Function.Injective (l2ChainElem k t ht) := by
  intro l₁ l₂ h
  have hrk := congrArg YoungLattice.rank h
  simp only [rank_l2ChainElem] at hrk
  exact Fin.ext (by omega)

/-- Single-step monotonicity along `l2ChainElem k t ht`. -/
theorem l2ChainElem_step_coord {k t : ℕ} (ht : 2 * t ≤ k)
    (l : Fin (2 * (k - 2 * t) + 1)) (hl : l.val + 1 < 2 * (k - 2 * t) + 1) :
    (l2ChainElem k t ht l).val 0 ≤ (l2ChainElem k t ht ⟨l.val + 1, hl⟩).val 0 ∧
      (l2ChainElem k t ht l).val 1 ≤ (l2ChainElem k t ht ⟨l.val + 1, hl⟩).val 1 ∧
      (l2ChainElem k t ht ⟨l.val + 1, hl⟩).val 0 +
        (l2ChainElem k t ht ⟨l.val + 1, hl⟩).val 1 =
        (l2ChainElem k t ht l).val 0 + (l2ChainElem k t ht l).val 1 + 1 := by
  simp only [l2ChainElem_val_zero, l2ChainElem_val_one]
  split_ifs <;> omega

/-- Each `l2Chain k t` (`2 * t ≤ k`) is a symmetric chain in `YoungLattice 2 k`
of top rank `2 * k`. -/
theorem isSymmetricChain_l2Chain (k t : ℕ) (ht : 2 * t ≤ k) :
    Order.IsSymmetricChain YoungLattice.rank (2 * k) (l2Chain k t ht) := by
  have himg : (l2Chain k t ht).image YoungLattice.rank = Finset.Icc (2 * t) (2 * k - 2 * t) := by
    ext r
    simp only [l2Chain, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨l, rfl⟩, rfl⟩
      simp only [rank_l2ChainElem]
      omega
    · rintro ⟨hr1, hr2⟩
      exact ⟨l2ChainElem k t ht ⟨r - 2 * t, by omega⟩, ⟨⟨r - 2 * t, by omega⟩, rfl⟩,
        by simp only [rank_l2ChainElem]; omega⟩
  refine ⟨⟨l2ChainElem k t ht ⟨0, by omega⟩,
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩,
    ⟨?_, fun x _ y _ hxy ↦ YoungLattice.rank_strictMono hxy, 2 * t, 2 * k - 2 * t, himg⟩,
    2 * t, by omega, himg⟩
  intro x hx y hy _
  rw [Finset.mem_coe, l2Chain, Finset.mem_image] at hx hy
  rcases hx with ⟨l₁, _, rfl⟩
  rcases hy with ⟨l₂, _, rfl⟩
  have hmono : ∀ a b : Fin (2 * (k - 2 * t) + 1), a ≤ b →
      l2ChainElem k t ht a ≤ l2ChainElem k t ht b := by
    intro a b hab i
    have hab' : a.val ≤ b.val := hab
    fin_cases i <;> simp only [l2ChainElem] <;> split_ifs <;> omega
  rcases le_total l₁ l₂ with h | h
  · exact Or.inl (hmono l₁ l₂ h)
  · exact Or.inr (hmono l₂ l₁ h)

/-- `l2Scd k` is a symmetric chain decomposition of `YoungLattice 2 k` of top rank `2 * k`. -/
theorem isSymmetricChainDecomp_l2Scd (k : ℕ) :
    Order.IsSymmetricChainDecomp YoungLattice.rank (2 * k) (l2Scd k) := by
  rw [Order.isSymmetricChainDecomp_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro C hC
    rw [l2Scd, Finset.mem_image] at hC
    rcases hC with ⟨t, _, rfl⟩
    exact isSymmetricChain_l2Chain k t.val (by omega)
  · intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.mem_coe, l2Scd, Finset.mem_image] at hC₁ hC₂
    rcases hC₁ with ⟨t₁, _, rfl⟩
    rcases hC₂ with ⟨t₂, _, rfl⟩
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [id_eq] at hx₁ hx₂
    rw [l2Chain, Finset.mem_image] at hx₁ hx₂
    rcases hx₁ with ⟨l₁, _, rfl⟩
    rcases hx₂ with ⟨l₂, _, heq⟩
    have h0 : (l2ChainElem k t₁.val (by omega) l₁).val 0 =
        (l2ChainElem k t₂.val (by omega) l₂).val 0 := congrArg (fun a ↦ a.val 0) heq.symm
    have h1 : (l2ChainElem k t₁.val (by omega) l₁).val 1 =
        (l2ChainElem k t₂.val (by omega) l₂).val 1 := congrArg (fun a ↦ a.val 1) heq.symm
    simp only [l2ChainElem] at h0 h1
    have ht_eq : t₁ = t₂ := Fin.ext (by split_ifs at h0 h1 <;> omega)
    subst ht_eq
    exact hne rfl
  · ext a
    simp only [l2Scd, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
      iff_true]
    have ha01 : a.val 0 ≤ a.val 1 := a.monotone (by decide)
    have ha1k : a.val 1 ≤ k := a.le_top 1
    let tVal := min (a.val 0) (k - a.val 1)
    have ht : 2 * tVal ≤ k := by dsimp only [tVal]; omega
    refine ⟨l2Chain k tVal ht, ⟨⟨tVal, by omega⟩, rfl⟩, ?_⟩
    rw [l2Chain, Finset.mem_image]
    refine ⟨⟨a.val 0 + a.val 1 - 2 * tVal, by dsimp only [tVal]; omega⟩, Finset.mem_univ _, ?_⟩
    ext i
    fin_cases i
    · change (l2ChainElem k tVal ht _).val 0 = a.val 0
      simp only [l2ChainElem]; dsimp only [tVal]; simp only [min_def]; split_ifs <;> omega
    · change (l2ChainElem k tVal ht _).val 1 = a.val 1
      simp only [l2ChainElem]; dsimp only [tVal]; simp only [min_def]; split_ifs <;> omega

end L2SCD

end Papers.arxiv_2212_02700
