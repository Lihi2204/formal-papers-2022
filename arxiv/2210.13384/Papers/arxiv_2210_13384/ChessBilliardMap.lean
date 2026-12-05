module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sally Zhu, Zhenhao Li, "On the Smoothness
   and Regularity of the Chess Billiard Flow and the Poincar'e Problem", arXiv:2210.13384,
   https://arxiv.org/abs/2210.13384. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.HomeomorphLift

/-!
# The Chess Billiard Map and Boundary Parameterizations (`arXiv:2210.13384`)

Formalization of the chess billiard map on the boundary $\partial([0, L]^2)$ of the square of side
length $L > 0$ and its weighted counterclockwise perimeter conjugacy to a rigid circle rotation,
from Section 2.1 of Sally Zhu (under the direction of Zhenhao Li), *On the Smoothness and
Regularity of the Chess Billiard Flow and the Poincaré Problem* (`arXiv:2210.13384v1`,
`paper.tex`, lines 77–141).

## Main declarations

- `Papers.arxiv_2210_13384.closedSquare`, `Papers.arxiv_2210_13384.squareBoundary`,
  `Papers.arxiv_2210_13384.squareBoundary_eq`: closed square $[0, L]^2$ and its topological
  frontier.
- `Papers.arxiv_2210_13384.chessSlope`, `Papers.arxiv_2210_13384.chessStepPos`,
  `Papers.arxiv_2210_13384.chessStepNeg`, `Papers.arxiv_2210_13384.chessBilliardMap`,
  `Papers.arxiv_2210_13384.chessStepPos_mem_line`,
  `Papers.arxiv_2210_13384.chessStepPos_unique_other`,
  `Papers.arxiv_2210_13384.chessStepNeg_mem_line`,
  `Papers.arxiv_2210_13384.chessStepNeg_unique_other`,
  `Papers.arxiv_2210_13384.chessBilliardHomeo`: positive/negative-slope chess billiard
  reflections, exact chord intersection characterization, and the induced boundary homeomorphism.
- `Papers.arxiv_2210_13384.weightedSquareParam`, `Papers.arxiv_2210_13384.arcSquareParam`,
  `Papers.arxiv_2210_13384.weightedSquareParam_conj_chessStepPos`,
  `Papers.arxiv_2210_13384.weightedSquareParam_conj_chessStepNeg`,
  `Papers.arxiv_2210_13384.weightedSquareParam_conj_chessBilliardHomeo`,
  `Papers.arxiv_2210_13384.hasDegPosOneLift_weightedSquareParam_transition`,
  `Papers.arxiv_2210_13384.isOrientationPreservingCircleHomeo_weightedSquareParam_transition`:
  weighted and Euclidean arc-length boundary parameterizations, conjugacy to
  `Dynamics.circleRotation`, and degree-$+1$ transition lifts.

## Source correspondence

- `arXiv:2210.13384v1` (`paper.tex`, Section 2.1, lines 77–141):
  - Chess billiard map (lines 79–84): `Papers.arxiv_2210_13384.closedSquare`,
    `Papers.arxiv_2210_13384.squareBoundary`, `Papers.arxiv_2210_13384.squareBoundary_eq`,
    `Papers.arxiv_2210_13384.chessSlope`, `Papers.arxiv_2210_13384.chessStepPos`,
    `Papers.arxiv_2210_13384.chessStepNeg`, `Papers.arxiv_2210_13384.chessBilliardMap`,
    `Papers.arxiv_2210_13384.chessStepPos_mem_line`,
    `Papers.arxiv_2210_13384.chessStepPos_unique_other`,
    `Papers.arxiv_2210_13384.chessStepNeg_mem_line`,
    `Papers.arxiv_2210_13384.chessStepNeg_unique_other`,
    `Papers.arxiv_2210_13384.chessBilliardHomeo`.
  - Weighted boundary conjugacy (Proposition 2.2 setup, lines 99–141):
    `Papers.arxiv_2210_13384.weightedSquareParam`, `Papers.arxiv_2210_13384.arcSquareParam`,
    `Papers.arxiv_2210_13384.weightedSquareParam_conj_chessBilliardHomeo`,
    `Papers.arxiv_2210_13384.hasDegPosOneLift_weightedSquareParam_transition`,
    `Papers.arxiv_2210_13384.isOrientationPreservingCircleHomeo_weightedSquareParam_transition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_13384

open Filter Function Set
open scoped Topology
section SquareBoundary

/-- The closed square $[0, L]^2 \subset \mathbb{R}^2$. -/
def closedSquare (L : ℝ) : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc 0 L
/-- Definitional unfolding of `closedSquare`. -/
lemma closedSquare_def (L : ℝ) : closedSquare L = Icc 0 L ×ˢ Icc 0 L := rfl
/-- Membership characterization for `closedSquare L`. -/
@[simp, grind =] lemma mem_closedSquare_iff (L : ℝ) (p : ℝ × ℝ) :
    p ∈ closedSquare L ↔ p.1 ∈ Icc 0 L ∧ p.2 ∈ Icc 0 L := Iff.rfl
/-- The boundary $\partial([0, L]^2)$ defined as the topological frontier of `closedSquare L`. -/
def squareBoundary (L : ℝ) : Set (ℝ × ℝ) := frontier (closedSquare L)
/-- Definitional unfolding of `squareBoundary`. -/
lemma squareBoundary_def (L : ℝ) : squareBoundary L = frontier (closedSquare L) := rfl

/-- The boundary $\partial([0, L]^2)$ for $L > 0$ equals the union of the four edges. -/
theorem squareBoundary_eq {L : ℝ} (hL : 0 < L) :
    squareBoundary L =
      (Icc 0 L ×ˢ {0}) ∪ ({L} ×ˢ Icc 0 L) ∪ (Icc 0 L ×ˢ {L}) ∪ ({0} ×ˢ Icc 0 L) := by
  have hcl : IsClosed (closedSquare L) := isClosed_Icc.prod isClosed_Icc
  have hint : interior (closedSquare L) = Ioo 0 L ×ˢ Ioo 0 L := by
    rw [closedSquare_def, interior_prod_eq, interior_Icc]
  ext ⟨x, y⟩
  rw [squareBoundary_def, frontier, hcl.closure_eq, hint]
  simp only [Set.mem_sdiff, mem_prod, mem_Icc, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨hx0, hxL⟩, ⟨hy0, hyL⟩⟩, hnot⟩
    rcases eq_or_lt_of_le hx0 with rfl | hx0'; · exact Or.inr ⟨rfl, hy0, hyL⟩
    rcases eq_or_lt_of_le hxL with rfl | hxL'; · exact Or.inl (Or.inl (Or.inr ⟨rfl, hy0, hyL⟩))
    rcases eq_or_lt_of_le hy0 with rfl | hy0'
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hx0'.le, hxL'.le⟩, rfl⟩))
    rcases eq_or_lt_of_le hyL with rfl | hyL'
    · exact Or.inl (Or.inr ⟨⟨hx0'.le, hxL'.le⟩, rfl⟩)
    exact (hnot ⟨⟨hx0', hxL'⟩, ⟨hy0', hyL'⟩⟩).elim
  · rintro (((⟨⟨hx0, hxL⟩, rfl⟩ | ⟨rfl, hy0, hyL⟩) | ⟨⟨hx0, hxL⟩, rfl⟩) | ⟨rfl, hy0, hyL⟩)
    · exact ⟨⟨⟨hx0, hxL⟩, le_rfl, hL.le⟩, fun h ↦ lt_irrefl _ h.2.1⟩
    · exact ⟨⟨⟨hL.le, le_rfl⟩, hy0, hyL⟩, fun h ↦ lt_irrefl _ h.1.2⟩
    · exact ⟨⟨⟨hx0, hxL⟩, hL.le, le_rfl⟩, fun h ↦ lt_irrefl _ h.2.2⟩
    · exact ⟨⟨⟨le_rfl, hL.le⟩, hy0, hyL⟩, fun h ↦ lt_irrefl _ h.1.1⟩

/-- Coordinate characterization of membership in `squareBoundary L` for $L > 0$. -/
@[simp, grind =] lemma mem_squareBoundary_iff {L : ℝ} (hL : 0 < L) {p : ℝ × ℝ} :
    p ∈ squareBoundary L ↔
      (p.1 ∈ Icc 0 L ∧ p.2 = 0) ∨ (p.1 = L ∧ p.2 ∈ Icc 0 L) ∨
        (p.1 ∈ Icc 0 L ∧ p.2 = L) ∨ (p.1 = 0 ∧ p.2 ∈ Icc 0 L) := by
  rw [squareBoundary_eq hL]; simp only [mem_union, mem_prod, mem_Icc, mem_singleton_iff]; tauto

/-- Every point of `squareBoundary L` lies in `closedSquare L`. -/
lemma squareBoundary_subset_closedSquare (L : ℝ) : squareBoundary L ⊆ closedSquare L := by
  have hcl : IsClosed (closedSquare L) := isClosed_Icc.prod isClosed_Icc
  simpa only [squareBoundary_def, frontier, hcl.closure_eq] using sdiff_subset

/-- Coordinate bounds for any point on `squareBoundary L`. -/
lemma squareBoundary_mem_Icc {L : ℝ} {p : ℝ × ℝ} (hp : p ∈ squareBoundary L) :
    p.1 ∈ Icc 0 L ∧ p.2 ∈ Icc 0 L := squareBoundary_subset_closedSquare L hp

/-- Compactness of the boundary `squareBoundary L` in $\mathbb{R}^2$. -/
theorem isCompact_squareBoundary (L : ℝ) : IsCompact (squareBoundary L) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_frontier
    (squareBoundary_subset_closedSquare L)

instance instCompactSpaceSquareBoundary (L : ℝ) : CompactSpace (squareBoundary L) :=
  isCompact_iff_compactSpace.mp (isCompact_squareBoundary L)
end SquareBoundary
section ChessBilliardMap

/-- The chess billiard slope $\rho(\lambda) = \sqrt{1 - \lambda^2} / \lambda$. -/
noncomputable def chessSlope (lam : ℝ) : ℝ := Real.sqrt (1 - lam ^ 2) / lam
/-- Definitional unfolding of `chessSlope`. -/
lemma chessSlope_def (lam : ℝ) : chessSlope lam = Real.sqrt (1 - lam ^ 2) / lam := rfl
/-- Pointwise evaluation of `chessSlope`. -/
@[simp, grind =] lemma chessSlope_apply (lam : ℝ) :
    chessSlope lam = Real.sqrt (1 - lam ^ 2) / lam := rfl
/-- For $\lambda \in (0, 1)$, `chessSlope lam` is strictly positive. -/
theorem chessSlope_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) : 0 < chessSlope lam := by
  rw [chessSlope_apply]; exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) hlam0

/-- Horizontal reflection $(x, y) \mapsto (L - x, y)$ across the square center line. -/
def flipXRaw (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (L - p.1, p.2)

/-- Horizontal reflection preserves `squareBoundary L` when $L > 0$. -/
lemma flipXRaw_mem_boundary {L : ℝ} (hL : 0 < L) {p : ℝ × ℝ}
    (hp : p ∈ squareBoundary L) : flipXRaw L p ∈ squareBoundary L := by
  rcases p with ⟨x, y⟩
  rw [mem_squareBoundary_iff hL] at hp ⊢
  dsimp only [flipXRaw]
  rcases hp with ⟨⟨h1, h2⟩, rfl⟩ | ⟨rfl, ⟨h1, h2⟩⟩ | ⟨⟨h1, h2⟩, rfl⟩ | ⟨rfl, ⟨h1, h2⟩⟩
  · exact Or.inl ⟨⟨by linarith, by linarith⟩, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by ring, ⟨h1, h2⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, rfl⟩))
  · exact Or.inr (Or.inl ⟨by ring, ⟨h1, h2⟩⟩)

/-- Horizontal reflection restricted to `squareBoundary L`. -/
def flipX (L : ℝ) (hL : 0 < L) (p : squareBoundary L) : squareBoundary L :=
  ⟨flipXRaw L p.1, flipXRaw_mem_boundary hL p.2⟩

private lemma flipX_involutive (L : ℝ) (hL : 0 < L) : Involutive (flipX L hL) := fun p ↦ by
  apply Subtype.ext; ext <;> [change L - (L - p.1.1) = p.1.1; rfl]; ring

/-- Ambient positive-slope reflection map along slope $+\rho$ in $\mathbb{R}^2$. -/
noncomputable def stepPosRaw (L ρ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let xmin := max 0 (p.1 - p.2 / ρ)
  let xmax := min L (p.1 + (L - p.2) / ρ)
  let x' := xmin + xmax - p.1
  (x', p.2 + ρ * (x' - p.1))

/-- Continuity of the ambient positive-slope reflection map `stepPosRaw L ρ`. -/
lemma continuous_stepPosRaw (L ρ : ℝ) : Continuous (stepPosRaw L ρ) := by
  change Continuous fun p : ℝ × ℝ ↦
    (max 0 (p.1 - p.2 / ρ) + min L (p.1 + (L - p.2) / ρ) - p.1,
     p.2 + ρ * (max 0 (p.1 - p.2 / ρ) + min L (p.1 + (L - p.2) / ρ) - p.1 - p.1))
  fun_prop

/-- Positive-slope reflection `stepPosRaw L ρ` preserves `squareBoundary L` for $L, \rho > 0$. -/
lemma stepPosRaw_mem_boundary {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) {p : ℝ × ℝ}
    (hp : p ∈ squareBoundary L) : stepPosRaw L ρ p ∈ squareBoundary L := by
  obtain ⟨hx0, hxL⟩ := (squareBoundary_mem_Icc hp).1
  obtain ⟨hy0, hyL⟩ := (squareBoundary_mem_Icc hp).2
  set xmin := max 0 (p.1 - p.2 / ρ)
  set xmax := min L (p.1 + (L - p.2) / ρ)
  have hxmin_le : xmin ≤ xmax := by
    refine max_le (le_min hL.le (add_nonneg hx0 (div_nonneg (sub_nonneg.mpr hyL) hρ.le)))
      (le_min (by linarith [div_nonneg hy0 hρ.le]) ?_)
    have h1 : p.1 - p.2 / ρ ≤ p.1 := sub_le_self _ (div_nonneg hy0 hρ.le)
    have h2 : p.1 ≤ p.1 + (L - p.2) / ρ :=
      le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hyL) hρ.le)
    exact h1.trans h2
  have hxmin_ge0 : 0 ≤ xmin := le_max_left 0 _
  have hxmin_leL : xmin ≤ L := hxmin_le.trans (min_le_left L _)
  have hxmax_ge0 : 0 ≤ xmax := hxmin_ge0.trans hxmin_le
  have hxmax_leL : xmax ≤ L := min_le_left L _
  have hy_bound : ∀ x ∈ Icc xmin xmax, p.2 + ρ * (x - p.1) ∈ Icc 0 L := fun x hx ↦ by
    have h1 : p.1 - p.2 / ρ ≤ x := (le_max_right _ _).trans hx.1
    have h2 : x ≤ p.1 + (L - p.2) / ρ := hx.2.trans (min_le_right _ _)
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (sub_le_sub_right h1 p.1) hρ.le
      rw [sub_sub_cancel_left, mul_neg, mul_div_cancel₀ _ hρ.ne'] at this; linarith
    · have := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 p.1) hρ.le
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hρ.ne'] at this; linarith
  have hcase : p.1 = xmin ∨ p.1 = xmax := by
    rcases (mem_squareBoundary_iff hL).mp hp with ⟨_, hy⟩ | ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨hx, _⟩
    · left; dsimp only [xmin]; rw [hy, zero_div, sub_zero, max_eq_right hx0]
    · right; dsimp only [xmax]; rw [hx]
      exact (min_eq_left (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hyL) hρ.le))).symm
    · right; dsimp only [xmax]; rw [hy, sub_self, zero_div, add_zero, min_eq_right hxL]
    · left; dsimp only [xmin]; rw [hx, zero_sub]
      exact (max_eq_left (neg_nonpos.mpr (div_nonneg hy0 hρ.le))).symm
  rw [mem_squareBoundary_iff hL]
  rcases hcase with hp1 | hp1
  · have hx' : xmin + xmax - p.1 = xmax := by linarith
    rcases min_cases L (p.1 + (L - p.2) / ρ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · change xmin + xmax - p.1 = L; rw [hx']; dsimp only [xmax]; exact hmin
      · change p.2 + ρ * (xmin + xmax - p.1 - p.1) ∈ Icc 0 L
        rw [hx']; exact hy_bound xmax ⟨hxmin_le, le_rfl⟩
    · refine Or.inr (Or.inr (Or.inl ⟨⟨?_, ?_⟩, ?_⟩))
      · change 0 ≤ xmin + xmax - p.1; rw [hx']; exact hxmax_ge0
      · change xmin + xmax - p.1 ≤ L; rw [hx']; exact hxmax_leL
      · change p.2 + ρ * (xmin + xmax - p.1 - p.1) = L
        rw [hx']; dsimp only [xmax]; rw [hmin, add_sub_cancel_left, mul_div_cancel₀ _ hρ.ne']; ring
  · have hx' : xmin + xmax - p.1 = xmin := by linarith
    rcases max_cases 0 (p.1 - p.2 / ρ) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · change xmin + xmax - p.1 = 0; rw [hx']; dsimp only [xmin]; exact hmax
      · change p.2 + ρ * (xmin + xmax - p.1 - p.1) ∈ Icc 0 L
        rw [hx']; exact hy_bound xmin ⟨le_rfl, hxmin_le⟩
    · refine Or.inl ⟨⟨?_, ?_⟩, ?_⟩
      · change 0 ≤ xmin + xmax - p.1; rw [hx']; exact hxmin_ge0
      · change xmin + xmax - p.1 ≤ L; rw [hx']; exact hxmin_leL
      · change p.2 + ρ * (xmin + xmax - p.1 - p.1) = 0
        rw [hx']; dsimp only [xmin]
        rw [hmax, sub_sub_cancel_left, mul_neg, mul_div_cancel₀ _ hρ.ne']; ring

private lemma stepPosRaw_involutive {L ρ : ℝ} (hρ : ρ ≠ 0) (p : ℝ × ℝ) :
    stepPosRaw L ρ (stepPosRaw L ρ p) = p := by
  dsimp only [stepPosRaw]
  set xmin := max 0 (p.1 - p.2 / ρ)
  set xmax := min L (p.1 + (L - p.2) / ρ)
  set x' := xmin + xmax - p.1
  set y' := p.2 + ρ * (x' - p.1)
  have h1 : x' - y' / ρ = p.1 - p.2 / ρ := by dsimp only [y']; field_simp [hρ]; ring
  have h2 : x' + (L - y') / ρ = p.1 + (L - p.2) / ρ := by dsimp only [y']; field_simp [hρ]; ring
  ext <;> dsimp only <;> rw [h1, h2]
  · change xmin + xmax - (xmin + xmax - p.1) = p.1; ring
  · change p.2 + ρ * (x' - p.1) + ρ * (xmin + xmax - x' - x') = p.2
    dsimp only [x']; ring

/-- Positive-slope chess billiard reflection on $\partial([0, L]^2)$ along slope
$+\rho = \sqrt{1 - \lambda^2} / \lambda$. -/
noncomputable def chessStepPos (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    squareBoundary L → squareBoundary L :=
  fun p ↦ ⟨stepPosRaw L (chessSlope lam) p.1,
    stepPosRaw_mem_boundary hL (chessSlope_pos hlam0 hlam1) p.2⟩

/-- Negative-slope chess billiard reflection on $\partial([0, L]^2)$ along slope
$-\rho = -\sqrt{1 - \lambda^2} / \lambda$, obtained by horizontal reflection from `chessStepPos`. -/
noncomputable def chessStepNeg (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    squareBoundary L → squareBoundary L :=
  fun p ↦ flipX L hL (chessStepPos L lam hL hlam0 hlam1 (flipX L hL p))

/-- The chess billiard map $b(\cdot, \lambda)$ on $\partial([0, L]^2)$: first reflect along slope
$+\rho(\lambda)$, then along slope $-\rho(\lambda)$. -/
noncomputable def chessBilliardMap (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    squareBoundary L → squareBoundary L :=
  chessStepNeg L lam hL hlam0 hlam1 ∘ chessStepPos L lam hL hlam0 hlam1

/-- Definitional unfolding of `chessBilliardMap`. -/
lemma chessBilliardMap_def (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    chessBilliardMap L lam hL hlam0 hlam1 =
      chessStepNeg L lam hL hlam0 hlam1 ∘ chessStepPos L lam hL hlam0 hlam1 := rfl

/-- Pointwise evaluation of `chessBilliardMap`. -/
@[simp, grind =] lemma chessBilliardMap_apply (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (p : squareBoundary L) :
    chessBilliardMap L lam hL hlam0 hlam1 p =
      chessStepNeg L lam hL hlam0 hlam1 (chessStepPos L lam hL hlam0 hlam1 p) := rfl

/-- Line-membership property of `chessStepPos`: $p' = \mathrm{chessStepPos}(p)$ satisfies
$p'_2 - p_2 = \rho(\lambda)(p'_1 - p_1)$. -/
theorem chessStepPos_mem_line {L lam : ℝ} (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (p : squareBoundary L) :
    let p' := (chessStepPos L lam hL hlam0 hlam1 p).1
    p'.2 - p.1.2 = chessSlope lam * (p'.1 - p.1.1) := by
  dsimp only [chessStepPos, stepPosRaw]; ring

/-- Line-membership property of `chessStepNeg`: $p' = \mathrm{chessStepNeg}(p)$ satisfies
$p'_2 - p_2 = -\rho(\lambda)(p'_1 - p_1)$. -/
theorem chessStepNeg_mem_line {L lam : ℝ} (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (p : squareBoundary L) :
    let p' := (chessStepNeg L lam hL hlam0 hlam1 p).1
    p'.2 - p.1.2 = -chessSlope lam * (p'.1 - p.1.1) := by
  have h := chessStepPos_mem_line hL hlam0 hlam1 (flipX L hL p)
  dsimp only [chessStepNeg, flipX, flipXRaw] at h ⊢; linarith

/-- Exact geometric characterization of `chessStepPos`: $p' = \mathrm{chessStepPos}(p)$ equals
$p$ precisely at the two tangent corners $(L, 0)$ and $(0, L)$, and away from those two corners it
is the unique point of $\partial([0, L]^2) \setminus \{p\}$ on
$y - p_2 = \rho(\lambda)(x - p_1)$. -/
theorem chessStepPos_unique_other {L lam : ℝ} (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (p : squareBoundary L) :
    (chessStepPos L lam hL hlam0 hlam1 p = p ↔ p.1 = (L, 0) ∨ p.1 = (0, L)) ∧
      (∀ q : squareBoundary L, q ≠ p →
        q.1.2 - p.1.2 = chessSlope lam * (q.1.1 - p.1.1) →
          q = chessStepPos L lam hL hlam0 hlam1 p) := by
  set ρ := chessSlope lam
  have hρ : 0 < ρ := chessSlope_pos hlam0 hlam1
  set xmin := max 0 (p.1.1 - p.1.2 / ρ)
  set xmax := min L (p.1.1 + (L - p.1.2) / ρ)
  have hline : ∀ q : squareBoundary L,
      q.1.2 - p.1.2 = ρ * (q.1.1 - p.1.1) → q.1.1 = xmin ∨ q.1.1 = xmax := by
    intro q hq
    obtain ⟨hqx0, hqxL⟩ := (squareBoundary_mem_Icc q.2).1
    obtain ⟨hqy0, hqyL⟩ := (squareBoundary_mem_Icc q.2).2
    have hq_ge : xmin ≤ q.1.1 := by
      refine max_le hqx0 ?_
      have h2 : -p.1.2 ≤ ρ * (q.1.1 - p.1.1) := by linarith
      have h3 : -(p.1.2 / ρ) ≤ q.1.1 - p.1.1 := by
        rw [← neg_div]; exact (div_le_iff₀' hρ).mpr h2
      linarith
    have hq_le : q.1.1 ≤ xmax := by
      refine le_min hqxL ?_
      have h3 : q.1.1 - p.1.1 ≤ (L - p.1.2) / ρ := (le_div_iff₀' hρ).mpr (by linarith)
      linarith
    rcases eq_or_lt_of_le hq_ge with h1 | h1; · exact Or.inl h1.symm
    rcases eq_or_lt_of_le hq_le with h2 | h2; · exact Or.inr h2
    exfalso
    have hqx0' : 0 < q.1.1 := (le_max_left 0 _).trans_lt h1
    have hqxL' : q.1.1 < L := h2.trans_le (min_le_left L _)
    have hlow : p.1.1 - p.1.2 / ρ < q.1.1 := (le_max_right _ _).trans_lt h1
    have hhigh : q.1.1 < p.1.1 + (L - p.1.2) / ρ := h2.trans_le (min_le_right _ _)
    have hqy0' : 0 < q.1.2 := by
      have := mul_lt_mul_of_pos_left hlow hρ
      rw [mul_sub, mul_div_cancel₀ _ hρ.ne'] at this; linarith
    have hqyL' : q.1.2 < L := by
      have := mul_lt_mul_of_pos_left (show q.1.1 - p.1.1 < (L - p.1.2) / ρ by linarith) hρ
      rw [mul_div_cancel₀ _ hρ.ne'] at this; linarith
    rcases (mem_squareBoundary_iff hL).mp q.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  have hp_mem : p.1.1 = xmin ∨ p.1.1 = xmax := hline p (by ring)
  constructor
  · constructor
    · intro hfix
      have hx_eq : xmin + xmax - p.1.1 = p.1.1 := congrArg (fun z : squareBoundary L ↦ z.1.1) hfix
      have hmin_max : xmin = xmax := by rcases hp_mem with h | h <;> linarith
      rcases le_or_gt (p.1.1 - p.1.2 / ρ) 0 with hlow | hlow
      · have hxmin0 : xmin = 0 := max_eq_left hlow
        have hxmax0 : xmax = 0 := hmin_max.symm.trans hxmin0
        have hp10 : p.1.1 = 0 := by rcases hp_mem with h | h <;> linarith
        have hright0 : p.1.1 + (L - p.1.2) / ρ = 0 := by
          rcases min_cases L (p.1.1 + (L - p.1.2) / ρ) with ⟨hL0, _⟩ | ⟨hr, _⟩
          · linarith
          · exact hxmax0 ▸ hr.symm
        have hp2L : p.1.2 = L := by
          rw [hp10, zero_add, div_eq_zero_iff] at hright0
          rcases hright0 with h | h <;> linarith
        exact Or.inr (Prod.ext hp10 hp2L)
      · have hxmin_val : xmin = p.1.1 - p.1.2 / ρ := max_eq_right hlow.le
        have hxmax_L : xmax = L := by
          rcases min_cases L (p.1.1 + (L - p.1.2) / ρ) with ⟨hL0, _⟩ | ⟨hr, _⟩
          · exact hL0
          · exfalso
            have hdiv : p.1.1 + (L - p.1.2) / ρ = p.1.1 - p.1.2 / ρ := by
              dsimp only [xmax] at hmin_max; rw [← hr, ← hmin_max, hxmin_val]
            have hdiv' : (L - p.1.2) / ρ = -(p.1.2 / ρ) := by linarith
            rw [← neg_div] at hdiv'
            have : L - p.1.2 = -p.1.2 := by field_simp [hρ.ne'] at hdiv'; exact hdiv'
            linarith
        have hp1L : p.1.1 = L := by rcases hp_mem with h | h <;> linarith
        have hp20 : p.1.2 = 0 := by
          have : p.1.1 - p.1.2 / ρ = L := hxmin_val.symm.trans (hmin_max.trans hxmax_L)
          rw [hp1L, sub_eq_self, div_eq_zero_iff] at this
          exact this.resolve_right hρ.ne'
        exact Or.inl (Prod.ext hp1L hp20)
    · rintro (hp0 | hpL)
      · have h1 : p.1.1 = L := congrArg Prod.fst hp0
        have h2 : p.1.2 = 0 := congrArg Prod.snd hp0
        have hm : xmin = L := by
          dsimp only [xmin]; rw [h1, h2, zero_div, sub_zero]; exact max_eq_right hL.le
        have hM : xmax = L := by
          dsimp only [xmax]; rw [h1, h2, sub_zero]
          exact min_eq_left (by linarith [div_nonneg hL.le hρ.le])
        apply Subtype.ext; dsimp only [chessStepPos, stepPosRaw]
        ext <;> [change xmin + xmax - p.1.1 = p.1.1;
          change p.1.2 + ρ * (xmin + xmax - p.1.1 - p.1.1) = p.1.2] <;>
          rw [hm, hM, h1] <;> ring
      · have h1 : p.1.1 = 0 := congrArg Prod.fst hpL
        have h2 : p.1.2 = L := congrArg Prod.snd hpL
        have hm : xmin = 0 := by
          dsimp only [xmin]; rw [h1, h2, zero_sub]
          exact max_eq_left (neg_nonpos.mpr (div_nonneg hL.le hρ.le))
        have hM : xmax = 0 := by
          dsimp only [xmax]; rw [h1, h2, sub_self, zero_div, add_zero]; exact min_eq_right hL.le
        apply Subtype.ext; dsimp only [chessStepPos, stepPosRaw]
        ext <;> [change xmin + xmax - p.1.1 = p.1.1;
          change p.1.2 + ρ * (xmin + xmax - p.1.1 - p.1.1) = p.1.2] <;>
          rw [hm, hM, h1] <;> ring
  · intro q hqp hqline
    have hq_mem : q.1.1 = xmin ∨ q.1.1 = xmax := hline q hqline
    have hq1_ne : q.1.1 ≠ p.1.1 := fun h ↦ hqp (Subtype.ext (Prod.ext h (by
      have h2 : q.1.2 - p.1.2 = 0 := by rw [hqline, h, sub_self, mul_zero]
      linarith)))
    have hq1_eq : q.1.1 = xmin + xmax - p.1.1 := by
      rcases hp_mem with hp1 | hp1 <;> rcases hq_mem with hq1 | hq1 <;>
        first | exact absurd (hq1.trans hp1.symm) hq1_ne | linarith
    apply Subtype.ext; dsimp only [chessStepPos, stepPosRaw]; apply Prod.ext hq1_eq
    change q.1.2 = p.1.2 + ρ * (xmin + xmax - p.1.1 - p.1.1)
    rw [← hq1_eq]; linarith

/-- Exact geometric characterization of `chessStepNeg`: $p' = \mathrm{chessStepNeg}(p)$ equals
$p$ precisely at the two tangent corners $(0, 0)$ and $(L, L)$, and away from those two corners it
is the unique point of $\partial([0, L]^2) \setminus \{p\}$ on
$y - p_2 = -\rho(\lambda)(x - p_1)$. -/
theorem chessStepNeg_unique_other {L lam : ℝ} (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (p : squareBoundary L) :
    (chessStepNeg L lam hL hlam0 hlam1 p = p ↔ p.1 = (0, 0) ∨ p.1 = (L, L)) ∧
      (∀ q : squareBoundary L, q ≠ p →
        q.1.2 - p.1.2 = -chessSlope lam * (q.1.1 - p.1.1) →
          q = chessStepNeg L lam hL hlam0 hlam1 p) := by
  have hpos := chessStepPos_unique_other hL hlam0 hlam1 (flipX L hL p)
  constructor
  · rw [chessStepNeg]
    have hfix : flipX L hL (chessStepPos L lam hL hlam0 hlam1 (flipX L hL p)) = p ↔
        chessStepPos L lam hL hlam0 hlam1 (flipX L hL p) = flipX L hL p :=
      ⟨fun h ↦ by have h' := congrArg (flipX L hL) h; rwa [flipX_involutive L hL] at h',
       fun h ↦ by rw [h, flipX_involutive L hL]⟩
    rw [hfix, hpos.1]
    constructor
    · rintro (h | h)
      · left; exact Prod.ext
          (by have := congrArg Prod.fst h; dsimp [flipX, flipXRaw] at this; linarith)
          (by have := congrArg Prod.snd h; dsimp [flipX, flipXRaw] at this; exact this)
      · right; exact Prod.ext
          (by have := congrArg Prod.fst h; dsimp [flipX, flipXRaw] at this; linarith)
          (by have := congrArg Prod.snd h; dsimp [flipX, flipXRaw] at this; exact this)
    · rintro (h | h) <;> [left; right] <;>
        exact Prod.ext (by dsimp [flipX, flipXRaw]; rw [h]; dsimp; ring)
          (by dsimp [flipX, flipXRaw]; rw [h])
  · intro q hqp hline
    have hq_ne : flipX L hL q ≠ flipX L hL p := fun h ↦ hqp (by
      have h' := congrArg (flipX L hL) h
      rw [flipX_involutive L hL, flipX_involutive L hL] at h'; exact h')
    have hq_line : (flipX L hL q).1.2 - (flipX L hL p).1.2 =
        chessSlope lam * ((flipX L hL q).1.1 - (flipX L hL p).1.1) := by
      dsimp only [flipX, flipXRaw]; linarith
    have h' := congrArg (flipX L hL) (hpos.2 (flipX L hL q) hq_ne hq_line)
    rw [flipX_involutive L hL] at h'; exact h'

/-- `chessStepPos` is an involution on `squareBoundary L`. -/
theorem chessStepPos_involutive {L lam : ℝ} (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Involutive (chessStepPos L lam hL hlam0 hlam1) := fun p ↦
  Subtype.ext (stepPosRaw_involutive (chessSlope_pos hlam0 hlam1).ne' p.1)

/-- `chessStepNeg` is an involution on `squareBoundary L`. -/
theorem chessStepNeg_involutive {L lam : ℝ} (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Involutive (chessStepNeg L lam hL hlam0 hlam1) := fun p ↦ by
  dsimp only [chessStepNeg]
  rw [flipX_involutive L hL, chessStepPos_involutive hL hlam0 hlam1, flipX_involutive L hL]

/-- `chessStepPos` as a self-homeomorphism of `squareBoundary L`. -/
noncomputable def chessStepPosHomeo (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    squareBoundary L ≃ₜ squareBoundary L where
  toFun := chessStepPos L lam hL hlam0 hlam1
  invFun := chessStepPos L lam hL hlam0 hlam1
  left_inv := chessStepPos_involutive hL hlam0 hlam1
  right_inv := chessStepPos_involutive hL hlam0 hlam1
  continuous_toFun :=
    ((continuous_stepPosRaw L (chessSlope lam)).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_stepPosRaw L (chessSlope lam)).comp continuous_subtype_val).subtype_mk _

/-- Continuity of `flipX L hL` on `squareBoundary L`. -/
lemma continuous_flipX (L : ℝ) (hL : 0 < L) : Continuous (flipX L hL) :=
  Continuous.subtype_mk ((continuous_const.sub (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)) _

/-- `chessStepNeg` as a self-homeomorphism of `squareBoundary L`. -/
noncomputable def chessStepNegHomeo (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    squareBoundary L ≃ₜ squareBoundary L where
  toFun := chessStepNeg L lam hL hlam0 hlam1
  invFun := chessStepNeg L lam hL hlam0 hlam1
  left_inv := chessStepNeg_involutive hL hlam0 hlam1
  right_inv := chessStepNeg_involutive hL hlam0 hlam1
  continuous_toFun :=
    (continuous_flipX L hL).comp ((chessStepPosHomeo L lam hL hlam0 hlam1).continuous.comp
      (continuous_flipX L hL))
  continuous_invFun :=
    (continuous_flipX L hL).comp ((chessStepPosHomeo L lam hL hlam0 hlam1).continuous.comp
      (continuous_flipX L hL))

/-- The chess billiard map as a homeomorphism `squareBoundary L ≃ₜ squareBoundary L`. -/
noncomputable def chessBilliardHomeo (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    squareBoundary L ≃ₜ squareBoundary L :=
  (chessStepPosHomeo L lam hL hlam0 hlam1).trans (chessStepNegHomeo L lam hL hlam0 hlam1)
/-- Definitional unfolding of `chessBilliardHomeo`. -/
lemma chessBilliardHomeo_def (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    chessBilliardHomeo L lam hL hlam0 hlam1 =
      (chessStepPosHomeo L lam hL hlam0 hlam1).trans (chessStepNegHomeo L lam hL hlam0 hlam1) := rfl
/-- Coercion of `chessBilliardHomeo` to a function agrees with `chessBilliardMap`. -/
@[simp, grind =] lemma coe_chessBilliardHomeo (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    ⇑(chessBilliardHomeo L lam hL hlam0 hlam1) = chessBilliardMap L lam hL hlam0 hlam1 := rfl
end ChessBilliardMap
section BoundaryParameterizations

/-- Weighted perimeter $2 L (\rho + 1)$ of the square $[0, L]^2$ under $\rho |dx| + |dy|$. -/
def weightedPerim (L ρ : ℝ) : ℝ := 2 * L * (ρ + 1)
/-- Positivity of `weightedPerim L ρ` for $L > 0$ and $\rho > 0$. -/
lemma weightedPerim_pos {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) : 0 < weightedPerim L ρ := by
  rw [weightedPerim]; positivity
/-- Weighted counterclockwise perimeter coordinate $s \in [0, 2 L (\rho + 1))$ on
$\partial([0, L]^2)$ measuring $\rho |dx| + |dy|$ starting counterclockwise from $(0, 0)$. -/
noncomputable def weightedPerimeterCoord (L ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = 0 then ρ * p.1
  else if p.1 = L then ρ * L + p.2
  else if p.2 = L then 2 * ρ * L + L - ρ * p.1
  else 2 * ρ * L + 2 * L - p.2

/-- Continuous piecewise-linear boundary curve $[0, 1] \to \mathbb{R}^2$ parametrizing
$\partial([0, L]^2)$ counterclockwise by weighted arc length. -/
noncomputable def weightedSquareCurve (L ρ : ℝ) (t : ℝ) : ℝ × ℝ :=
  let s := t * weightedPerim L ρ
  (min L (max 0 (s / ρ)) - min L (max 0 ((s - ρ * L - L) / ρ)),
   min L (max 0 (s - ρ * L)) - min L (max 0 (s - 2 * ρ * L - L)))

private lemma weightedSquareCurve_branch1 {L ρ t : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (ht0 : 0 ≤ t * weightedPerim L ρ) (ht1 : t * weightedPerim L ρ ≤ ρ * L) :
    weightedSquareCurve L ρ t = (t * weightedPerim L ρ / ρ, 0) := by
  set s := t * weightedPerim L ρ; dsimp only [weightedSquareCurve]
  rw [max_eq_right (div_nonneg ht0 hρ.le), min_eq_right ((div_le_iff₀' hρ).mpr (by linarith)),
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le), min_eq_right hL.le, sub_zero,
    max_eq_left (by linarith : s - ρ * L ≤ 0), min_eq_right hL.le,
    max_eq_left (by nlinarith : s - 2 * ρ * L - L ≤ 0), min_eq_right hL.le, sub_zero]

private lemma weightedSquareCurve_branch2 {L ρ t : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (ht0 : ρ * L ≤ t * weightedPerim L ρ) (ht1 : t * weightedPerim L ρ ≤ ρ * L + L) :
    weightedSquareCurve L ρ t = (L, t * weightedPerim L ρ - ρ * L) := by
  set s := t * weightedPerim L ρ; have h1 : L ≤ s / ρ := (le_div_iff₀' hρ).mpr (by linarith)
  dsimp only [weightedSquareCurve]
  rw [max_eq_right (hL.le.trans h1), min_eq_left h1,
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le), min_eq_right hL.le, sub_zero,
    max_eq_right (by linarith : 0 ≤ s - ρ * L), min_eq_right (by linarith : s - ρ * L ≤ L),
    max_eq_left (by nlinarith : s - 2 * ρ * L - L ≤ 0), min_eq_right hL.le, sub_zero]

private lemma weightedSquareCurve_branch3 {L ρ t : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (ht0 : ρ * L + L ≤ t * weightedPerim L ρ) (ht1 : t * weightedPerim L ρ ≤ 2 * ρ * L + L) :
    weightedSquareCurve L ρ t = ((2 * ρ * L + L - t * weightedPerim L ρ) / ρ, L) := by
  set s := t * weightedPerim L ρ; have h1 : L ≤ s / ρ := (le_div_iff₀' hρ).mpr (by linarith)
  have h4 : L ≤ s - ρ * L := by linarith
  dsimp only [weightedSquareCurve]
  rw [max_eq_right (hL.le.trans h1), min_eq_left h1,
    max_eq_right (div_nonneg (by linarith) hρ.le),
    min_eq_right ((div_le_iff₀' hρ).mpr (by linarith)),
    max_eq_right (hL.le.trans h4), min_eq_left h4,
    max_eq_left (by linarith : s - 2 * ρ * L - L ≤ 0), min_eq_right hL.le, sub_zero]
  ext <;> dsimp only; · field_simp [hρ.ne']; ring

private lemma weightedSquareCurve_branch4 {L ρ t : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (ht0 : 2 * ρ * L + L ≤ t * weightedPerim L ρ)
    (ht1 : t * weightedPerim L ρ ≤ weightedPerim L ρ) :
    weightedSquareCurve L ρ t = (0, weightedPerim L ρ - t * weightedPerim L ρ) := by
  set s := t * weightedPerim L ρ
  have h1 : L ≤ s / ρ := (le_div_iff₀' hρ).mpr (by nlinarith)
  have h2 : L ≤ (s - ρ * L - L) / ρ := (le_div_iff₀' hρ).mpr (by linarith)
  have h3 : L ≤ s - ρ * L := by nlinarith
  have hP_eq : weightedPerim L ρ = 2 * ρ * L + 2 * L := by rw [weightedPerim]; ring
  dsimp only [weightedSquareCurve]
  rw [max_eq_right (hL.le.trans h1), min_eq_left h1, max_eq_right (hL.le.trans h2), min_eq_left h2,
    sub_self, max_eq_right (hL.le.trans h3), min_eq_left h3,
    max_eq_right (by linarith : 0 ≤ s - 2 * ρ * L - L),
    min_eq_right (by linarith : s - 2 * ρ * L - L ≤ L)]
  ext <;> dsimp only; · rw [hP_eq]; ring

/-- For $t \in [0, 1]$, `weightedSquareCurve L ρ t` lies on `squareBoundary L`. -/
lemma weightedSquareCurve_mem_boundary {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : weightedSquareCurve L ρ t ∈ squareBoundary L := by
  set s := t * weightedPerim L ρ; have hP := weightedPerim_pos hL hρ
  have hs0 : 0 ≤ s := mul_nonneg ht.1 hP.le
  have hs1 : s ≤ weightedPerim L ρ := by simpa [s] using mul_le_mul_of_nonneg_right ht.2 hP.le
  rw [mem_squareBoundary_iff hL]
  by_cases h1 : s ≤ ρ * L
  · rw [weightedSquareCurve_branch1 hL hρ hs0 h1]
    exact Or.inl ⟨⟨div_nonneg hs0 hρ.le, (div_le_iff₀' hρ).mpr (by linarith)⟩, rfl⟩
  push Not at h1
  by_cases h2 : s ≤ ρ * L + L
  · rw [weightedSquareCurve_branch2 hL hρ h1.le h2]
    exact Or.inr (Or.inl ⟨rfl, ⟨by linarith, by linarith⟩⟩)
  push Not at h2
  by_cases h3 : s ≤ 2 * ρ * L + L
  · rw [weightedSquareCurve_branch3 hL hρ h2.le h3]
    exact Or.inr (Or.inr (Or.inl
      ⟨⟨div_nonneg (by linarith) hρ.le, (div_le_iff₀' hρ).mpr (by linarith)⟩, rfl⟩))
  push Not at h3
  rw [weightedSquareCurve_branch4 hL hρ h3.le hs1]
  have hP_eq : weightedPerim L ρ = 2 * ρ * L + 2 * L := by rw [weightedPerim]; ring
  exact Or.inr (Or.inr (Or.inr ⟨rfl, ⟨by linarith, by linarith⟩⟩))

/-- Clamped lift of `weightedSquareCurve L ρ` to `squareBoundary L`. -/
noncomputable def weightedSquareCurvePt (L ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ)
    (t : ℝ) : squareBoundary L :=
  ⟨weightedSquareCurve L ρ (max 0 (min 1 t)),
    weightedSquareCurve_mem_boundary hL hρ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩

private lemma weightedSquareCurvePt_zero_eq_one (L ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ) :
    weightedSquareCurvePt L ρ hL hρ 0 = weightedSquareCurvePt L ρ hL hρ 1 := by
  apply Subtype.ext
  change weightedSquareCurve L ρ (max 0 (min 1 0)) = weightedSquareCurve L ρ (max 0 (min 1 1))
  rw [show max (0 : ℝ) (min 1 0) = 0 by norm_num, show max (0 : ℝ) (min 1 1) = 1 by norm_num,
    weightedSquareCurve_branch1 hL hρ (by simp) (by rw [zero_mul]; positivity),
    weightedSquareCurve_branch4 hL hρ (by rw [one_mul, weightedPerim]; linarith [mul_pos hL hρ])
      (by rw [one_mul])]; simp

private lemma weightedPerimeterCoord_mem_Ico {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) {p : ℝ × ℝ}
    (hp : p ∈ squareBoundary L) : weightedPerimeterCoord L ρ p ∈ Ico 0 (weightedPerim L ρ) := by
  obtain ⟨hx0, hxL⟩ := (squareBoundary_mem_Icc hp).1
  obtain ⟨hy0, hyL⟩ := (squareBoundary_mem_Icc hp).2
  have hP_eq : weightedPerim L ρ = 2 * ρ * L + 2 * L := by rw [weightedPerim]; ring
  rw [weightedPerimeterCoord, hP_eq]
  by_cases hp20 : p.2 = 0
  · rw [ite_eq_left hp20]
    exact ⟨mul_nonneg hρ.le hx0,
      by have := mul_le_mul_of_nonneg_left hxL hρ.le; linarith [mul_pos hρ hL]⟩
  by_cases hp1L : p.1 = L
  · rw [ite_eq_right hp20, ite_eq_left hp1L]; exact ⟨by positivity, by linarith [mul_pos hρ hL]⟩
  by_cases hp2L : p.2 = L
  · rw [ite_eq_right hp20, ite_eq_right hp1L, ite_eq_left hp2L]
    have hpx := mul_le_mul_of_nonneg_left hxL hρ.le
    have hpx0 := mul_nonneg hρ.le hx0
    exact ⟨by linarith, by linarith⟩
  have hy0' : 0 < p.2 := lt_of_le_of_ne hy0 (Ne.symm hp20)
  rw [ite_eq_right hp20, ite_eq_right hp1L, ite_eq_right hp2L]
  exact ⟨by linarith [mul_pos hρ hL], by linarith⟩

/-- Circle-to-square map `UnitAddCircle → squareBoundary L` induced by `weightedSquareCurvePt`. -/
noncomputable def weightedSquareInv (L ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ) :
    UnitAddCircle → squareBoundary L :=
  AddCircle.liftIco 1 0 (weightedSquareCurvePt L ρ hL hρ)

/-- Continuity of `weightedSquareInv L ρ`. -/
lemma continuous_weightedSquareInv (L ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ) :
    Continuous (weightedSquareInv L ρ hL hρ) := by
  refine AddCircle.liftIco_zero_continuous (weightedSquareCurvePt_zero_eq_one L ρ hL hρ) ?_
  refine (Continuous.subtype_mk ?_ _).continuousOn
  change Continuous fun t : ℝ ↦ weightedSquareCurve L ρ (max 0 (min 1 t))
  dsimp only [weightedSquareCurve]
  fun_prop

/-- Square-to-circle map `squareBoundary L → UnitAddCircle` via `weightedPerimeterCoord`. -/
noncomputable def weightedSquareFwd (L ρ : ℝ) (p : squareBoundary L) : UnitAddCircle :=
  ((weightedPerimeterCoord L ρ p.1 / weightedPerim L ρ : ℝ) : UnitAddCircle)

/-- Right inverse property `weightedSquareInv ∘ weightedSquareFwd = id`. -/
lemma weightedSquareInv_fwd {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (p : squareBoundary L) :
    weightedSquareInv L ρ hL hρ (weightedSquareFwd L ρ p) = p := by
  have hP := weightedPerim_pos hL hρ
  have hs := weightedPerimeterCoord_mem_Ico hL hρ p.2
  have ht_mem : weightedPerimeterCoord L ρ p.1 / weightedPerim L ρ ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hP.le, (div_lt_one hP).mpr hs.2⟩
  rw [weightedSquareInv, weightedSquareFwd, AddCircle.liftIco_zero_coe_apply ht_mem]
  apply Subtype.ext
  change weightedSquareCurve L ρ (max 0 (min 1 (weightedPerimeterCoord L ρ p.1 /
    weightedPerim L ρ))) = p.1
  rw [min_eq_right ht_mem.2.le, max_eq_right ht_mem.1]
  have hs_mul : (weightedPerimeterCoord L ρ p.1 / weightedPerim L ρ) * weightedPerim L ρ =
      weightedPerimeterCoord L ρ p.1 := div_mul_cancel₀ _ hP.ne'
  obtain ⟨hx0, hxL⟩ := (squareBoundary_mem_Icc p.2).1
  obtain ⟨hy0, hyL⟩ := (squareBoundary_mem_Icc p.2).2
  by_cases hp20 : p.1.2 = 0
  · have hsm : (weightedPerimeterCoord L ρ p.1 / weightedPerim L ρ) * weightedPerim L ρ =
        ρ * p.1.1 := hs_mul.trans (by rw [weightedPerimeterCoord, ite_eq_left hp20])
    rw [weightedSquareCurve_branch1 hL hρ (by rw [hsm]; exact mul_nonneg hρ.le hx0)
      (by rw [hsm]; exact mul_le_mul_of_nonneg_left hxL hρ.le), hsm]
    ext <;> [exact mul_div_cancel_left₀ p.1.1 hρ.ne'; exact hp20.symm]
  by_cases hp1L : p.1.1 = L
  · have hsm : (weightedPerimeterCoord L ρ p.1 / weightedPerim L ρ) * weightedPerim L ρ =
        ρ * L + p.1.2 := hs_mul.trans (by
      rw [weightedPerimeterCoord, ite_eq_right hp20, ite_eq_left hp1L])
    rw [weightedSquareCurve_branch2 hL hρ (by rw [hsm]; linarith) (by rw [hsm]; linarith), hsm]
    ext <;> [exact hp1L.symm; ring]
  by_cases hp2L : p.1.2 = L
  · have hsm : (weightedPerimeterCoord L ρ p.1 / weightedPerim L ρ) * weightedPerim L ρ =
        2 * ρ * L + L - ρ * p.1.1 := hs_mul.trans (by
      rw [weightedPerimeterCoord, ite_eq_right hp20, ite_eq_right hp1L, ite_eq_left hp2L])
    have hx_b := mul_le_mul_of_nonneg_left hxL hρ.le
    have hx_0 := mul_nonneg hρ.le hx0
    rw [weightedSquareCurve_branch3 hL hρ (by rw [hsm]; linarith) (by rw [hsm]; linarith), hsm]
    ext; · field_simp [hρ.ne']; ring
    · exact hp2L.symm
  have hp10 : p.1.1 = 0 := by
    rcases (mem_squareBoundary_iff hL).mp p.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
      first | exact absurd h hp20 | exact absurd h hp1L | exact absurd h hp2L | exact h
  have hsm : (weightedPerimeterCoord L ρ p.1 / weightedPerim L ρ) * weightedPerim L ρ =
      2 * ρ * L + 2 * L - p.1.2 := hs_mul.trans (by
    rw [weightedPerimeterCoord, ite_eq_right hp20, ite_eq_right hp1L, ite_eq_right hp2L])
  have hP_eq : weightedPerim L ρ = 2 * ρ * L + 2 * L := by rw [weightedPerim]; ring
  rw [weightedSquareCurve_branch4 hL hρ (by rw [hsm]; linarith)
    (by rw [hsm, hP_eq]; linarith), hsm]
  ext; · exact hp10.symm
  · rw [hP_eq]; ring

/-- Left inverse property `weightedSquareFwd ∘ weightedSquareInv = id`. -/
lemma weightedSquareFwd_inv {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (z : UnitAddCircle) :
    weightedSquareFwd L ρ (weightedSquareInv L ρ hL hρ z) = z := by
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico z
  have hP := weightedPerim_pos hL hρ
  have hP_eq : weightedPerim L ρ = 2 * ρ * L + 2 * L := by rw [weightedPerim]; ring
  set s := t * weightedPerim L ρ
  have hs0 : 0 ≤ s := mul_nonneg ht.1 hP.le
  have hs1 : s < weightedPerim L ρ := by simpa [s] using mul_lt_of_lt_one_left hP ht.2
  have hinv_eq : (weightedSquareInv L ρ hL hρ (t : UnitAddCircle)).1 =
      weightedSquareCurve L ρ t := by
    rw [weightedSquareInv, AddCircle.liftIco_zero_coe_apply ht]
    change weightedSquareCurve L ρ (max 0 (min 1 t)) = _
    rw [min_eq_right ht.2.le, max_eq_right ht.1]
  rw [weightedSquareFwd, hinv_eq]
  suffices hcoord : weightedPerimeterCoord L ρ (weightedSquareCurve L ρ t) = s by
    rw [hcoord]; dsimp only [s]; rw [mul_div_cancel_right₀ t hP.ne']
  dsimp only [weightedPerimeterCoord]
  by_cases h1 : s ≤ ρ * L
  · rw [weightedSquareCurve_branch1 hL hρ hs0 h1, ite_eq_left rfl]
    dsimp only [s]; field_simp [hρ.ne']
  push Not at h1
  by_cases h2 : s ≤ ρ * L + L
  · rw [weightedSquareCurve_branch2 hL hρ h1.le h2, ite_eq_right (by linarith), ite_eq_left rfl]
    dsimp only [s]; ring
  push Not at h2
  by_cases h3 : s ≤ 2 * ρ * L + L
  · rw [weightedSquareCurve_branch3 hL hρ h2.le h3]
    have hne2 : (2 * ρ * L + L - s) / ρ ≠ L := fun h ↦ by
      have := (div_eq_iff hρ.ne').mp h; linarith
    rw [ite_eq_right hL.ne', ite_eq_right hne2, ite_eq_left rfl]
    dsimp only [s]; field_simp [hρ.ne']; ring
  push Not at h3
  rw [weightedSquareCurve_branch4 hL hρ h3.le hs1.le, ite_eq_right (by linarith),
    ite_eq_right hL.ne, ite_eq_right (by linarith), hP_eq]
  dsimp only [s]; rw [hP_eq]; ring

/-- Weighted counterclockwise boundary parameterization `squareBoundary L ≃ₜ UnitAddCircle`
sending $p \in \partial([0, L]^2)$ to its normalized $\rho|dx| + |dy|$ perimeter coordinate in
$\mathbb{R}/\mathbb{Z}$. -/
noncomputable def weightedSquareParam (L ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ) :
    squareBoundary L ≃ₜ UnitAddCircle :=
  (Continuous.homeoOfEquivCompactToT2
    (f := ⟨weightedSquareInv L ρ hL hρ, weightedSquareFwd L ρ,
      weightedSquareFwd_inv hL hρ, weightedSquareInv_fwd hL hρ⟩)
    (continuous_weightedSquareInv L ρ hL hρ)).symm
/-- Explicit coordinate formula for `weightedSquareParam`. -/
@[simp, grind =] lemma weightedSquareParam_apply (L ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ)
    (p : squareBoundary L) :
    weightedSquareParam L ρ hL hρ p =
      ((weightedPerimeterCoord L ρ p.1 / weightedPerim L ρ : ℝ) : UnitAddCircle) := rfl
private lemma weightedSquareParam_symm_coe {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    ((weightedSquareParam L ρ hL hρ).symm (t : UnitAddCircle)).1 = weightedSquareCurve L ρ t := by
  change (weightedSquareInv L ρ hL hρ (t : UnitAddCircle)).1 = _
  rw [weightedSquareInv, AddCircle.liftIco_zero_coe_apply ht]
  change weightedSquareCurve L ρ (max 0 (min 1 t)) = _
  rw [min_eq_right ht.2.le, max_eq_right ht.1]
/-- Evaluation of `weightedSquareParam` on the bottom edge $y = 0$. -/
lemma weightedSquareParam_bottom {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (p : squareBoundary L)
    (hp : p.1.2 = 0) :
    weightedSquareParam L ρ hL hρ p = ((ρ * p.1.1 / weightedPerim L ρ : ℝ) : UnitAddCircle) := by
  rw [weightedSquareParam_apply, weightedPerimeterCoord, ite_eq_left hp]
/-- Evaluation of `weightedSquareParam` on the right edge $x = L$. -/
lemma weightedSquareParam_right {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (p : squareBoundary L)
    (hp : p.1.1 = L) :
    weightedSquareParam L ρ hL hρ p =
      (((ρ * L + p.1.2) / weightedPerim L ρ : ℝ) : UnitAddCircle) := by
  by_cases hp2 : p.1.2 = 0
  · rw [weightedSquareParam_bottom hL hρ p hp2, hp, hp2, add_zero]
  · rw [weightedSquareParam_apply, weightedPerimeterCoord, ite_eq_right hp2, ite_eq_left hp]
/-- Evaluation of `weightedSquareParam` on the top edge $y = L$. -/
lemma weightedSquareParam_top {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (p : squareBoundary L)
    (hp : p.1.2 = L) :
    weightedSquareParam L ρ hL hρ p =
      (((2 * ρ * L + L - ρ * p.1.1) / weightedPerim L ρ : ℝ) : UnitAddCircle) := by
  by_cases hp1 : p.1.1 = L
  · rw [weightedSquareParam_right hL hρ p hp1, hp, hp1]; congr 1; ring_nf
  · rw [weightedSquareParam_apply, weightedPerimeterCoord,
      ite_eq_right (by rw [hp]; exact hL.ne'), ite_eq_right hp1, ite_eq_left hp]
/-- Evaluation of `weightedSquareParam` on the left edge $x = 0$. -/
lemma weightedSquareParam_left {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (p : squareBoundary L)
    (hp : p.1.1 = 0) :
    weightedSquareParam L ρ hL hρ p =
      (((2 * ρ * L + 2 * L - p.1.2) / weightedPerim L ρ : ℝ) : UnitAddCircle) := by
  have hP := weightedPerim_pos hL hρ
  have hP_eq : weightedPerim L ρ = 2 * ρ * L + 2 * L := by rw [weightedPerim]; ring
  by_cases hp20 : p.1.2 = 0
  · rw [weightedSquareParam_bottom hL hρ p hp20, hp, hp20, mul_zero, zero_div, sub_zero, ← hP_eq,
      div_self hP.ne', AddCircle.coe_zero, AddCircle.coe_period]
  by_cases hp2L : p.1.2 = L
  · rw [weightedSquareParam_top hL hρ p hp2L, hp, hp2L]; congr 1; ring_nf
  · rw [weightedSquareParam_apply, weightedPerimeterCoord, ite_eq_right hp20,
      ite_eq_right (by rw [hp]; exact hL.ne), ite_eq_right hp2L]
/-- Euclidean arc-length boundary parameterization `squareBoundary L ≃ₜ UnitAddCircle`,
normalizing Euclidean boundary arc length by the perimeter $4 L$. -/
noncomputable def arcSquareParam (L : ℝ) (hL : 0 < L) : squareBoundary L ≃ₜ UnitAddCircle :=
  weightedSquareParam L 1 hL one_pos
/-- Definitional unfolding of `arcSquareParam`. -/
lemma arcSquareParam_def (L : ℝ) (hL : 0 < L) :
    arcSquareParam L hL = weightedSquareParam L 1 hL one_pos := rfl

private lemma weightedSquareParam_flipX {L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    (p : squareBoundary L) :
    weightedSquareParam L ρ hL hρ (flipX L hL p) =
      ((ρ / (2 * (ρ + 1)) : ℝ) : UnitAddCircle) - weightedSquareParam L ρ hL hρ p := by
  have hP := weightedPerim_pos hL hρ
  have hP_eq : weightedPerim L ρ = 2 * ρ * L + 2 * L := by rw [weightedPerim]; ring
  have hc : ρ / (2 * (ρ + 1)) = (ρ * L) / weightedPerim L ρ := by
    rw [weightedPerim]; field_simp [hL.ne']
  rw [hc]
  rcases (mem_squareBoundary_iff hL).mp p.2 with ⟨_, hp2⟩ | ⟨hp1, _⟩ | ⟨_, hp2⟩ | ⟨hp1, _⟩
  · rw [weightedSquareParam_bottom hL hρ (flipX L hL p) hp2, weightedSquareParam_bottom hL hρ p hp2,
      ← AddCircle.coe_sub]; congr 1; dsimp [flipX, flipXRaw]; ring
  · rw [weightedSquareParam_left hL hρ (flipX L hL p) (by dsimp [flipX, flipXRaw]; linarith),
      weightedSquareParam_right hL hρ p hp1, ← AddCircle.coe_sub]; dsimp only [flipX, flipXRaw]
    rw [show (2 * ρ * L + 2 * L - p.1.2) / weightedPerim L ρ =
      (ρ * L / weightedPerim L ρ - (ρ * L + p.1.2) / weightedPerim L ρ) + 1 by
        rw [hP_eq]; field_simp [hP.ne']; ring, AddCircle.coe_add_period]
  · rw [weightedSquareParam_top hL hρ (flipX L hL p) hp2, weightedSquareParam_top hL hρ p hp2,
      ← AddCircle.coe_sub]; dsimp only [flipX, flipXRaw]
    rw [show (2 * ρ * L + L - ρ * (L - p.1.1)) / weightedPerim L ρ =
      (ρ * L / weightedPerim L ρ - (2 * ρ * L + L - ρ * p.1.1) / weightedPerim L ρ) + 1 by
        rw [hP_eq]; field_simp [hP.ne']; ring, AddCircle.coe_add_period]
  · rw [weightedSquareParam_right hL hρ (flipX L hL p) (by dsimp [flipX, flipXRaw]; linarith),
      weightedSquareParam_left hL hρ p hp1, ← AddCircle.coe_sub]; dsimp only [flipX, flipXRaw]
    rw [show (ρ * L + p.1.2) / weightedPerim L ρ =
      (ρ * L / weightedPerim L ρ - (2 * ρ * L + 2 * L - p.1.2) / weightedPerim L ρ) + 1 by
        rw [hP_eq]; field_simp [hP.ne']; ring, AddCircle.coe_add_period]

private lemma weightedSquareParam_chessStepPos_bottom_or_left {L lam : ℝ} (hL : 0 < L)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {p : squareBoundary L}
    (hp : p.1.2 = 0 ∨ p.1.1 = 0) :
    let ρ := chessSlope lam
    let Φ := weightedSquareParam L ρ hL (chessSlope_pos hlam0 hlam1)
    Φ (chessStepPos L lam hL hlam0 hlam1 p) =
      ((ρ / (ρ + 1) : ℝ) : UnitAddCircle) - Φ p := by
  dsimp only
  set ρ := chessSlope lam
  have hρ : 0 < ρ := chessSlope_pos hlam0 hlam1
  have hρne : ρ ≠ 0 := hρ.ne'
  have hρ1 : ρ + 1 ≠ 0 := by positivity
  set Φ := weightedSquareParam L ρ hL hρ
  set q := chessStepPos L lam hL hlam0 hlam1 p
  have hc : ρ / (ρ + 1) = (2 * ρ * L) / weightedPerim L ρ := by
    rw [weightedPerim]; field_simp [hL.ne', hρ1]
  obtain ⟨hx0, _⟩ := (squareBoundary_mem_Icc p.2).1
  obtain ⟨hy0, _⟩ := (squareBoundary_mem_Icc p.2).2
  rw [hc]
  rcases hp with hp2 | hp1
  · have hxmin : max 0 (p.1.1 - p.1.2 / ρ) = p.1.1 := by
      rw [hp2, zero_div, sub_zero, max_eq_right hx0]
    have hq_fst : q.1.1 = min L (p.1.1 + L / ρ) := by
      dsimp only [q, chessStepPos, stepPosRaw]
      change max 0 (p.1.1 - p.1.2 / ρ) + min L (p.1.1 + (L - p.1.2) / ρ) - p.1.1 = _
      rw [hxmin, hp2, sub_zero]; ring_nf
    have hq_snd : q.1.2 = ρ * (q.1.1 - p.1.1) := by
      have := chessStepPos_mem_line hL hlam0 hlam1 p; dsimp only [q, ρ]; linarith [hp2]
    rw [weightedSquareParam_bottom hL hρ p hp2, ← AddCircle.coe_sub]
    rcases le_total L (p.1.1 + L / ρ) with hmax | hmax
    · rw [min_eq_left hmax] at hq_fst
      rw [weightedSquareParam_right hL hρ q hq_fst, hq_snd, hq_fst]; congr 1; ring
    · rw [min_eq_right hmax] at hq_fst
      have hq2 : q.1.2 = L := by rw [hq_snd, hq_fst]; field_simp [hρne]; ring
      rw [weightedSquareParam_top hL hρ q hq2, hq_fst]
      congr 1; rw [weightedPerim]; field_simp [hρne, hL.ne', hρ1]; ring
  · have hxmin : max 0 (p.1.1 - p.1.2 / ρ) = 0 := by
      rw [hp1, zero_sub, max_eq_left (neg_nonpos.mpr (div_nonneg hy0 hρ.le))]
    have hq_fst : q.1.1 = min L ((L - p.1.2) / ρ) := by
      dsimp only [q, chessStepPos, stepPosRaw]
      change max 0 (p.1.1 - p.1.2 / ρ) + min L (p.1.1 + (L - p.1.2) / ρ) - p.1.1 = _
      rw [hxmin, hp1]; ring_nf
    have hq_snd : q.1.2 = p.1.2 + ρ * q.1.1 := by
      have := chessStepPos_mem_line hL hlam0 hlam1 p
      dsimp only [q, ρ] at *; rw [hp1, sub_zero] at this; linarith
    rw [weightedSquareParam_left hL hρ p hp1, ← AddCircle.coe_sub]
    rcases le_total L ((L - p.1.2) / ρ) with hmax | hmax
    · rw [min_eq_left hmax] at hq_fst
      rw [weightedSquareParam_right hL hρ q hq_fst, hq_snd, hq_fst]
      rw [show (ρ * L + (p.1.2 + ρ * L)) / weightedPerim L ρ =
        (2 * ρ * L / weightedPerim L ρ -
          (2 * ρ * L + 2 * L - p.1.2) / weightedPerim L ρ) + 1 by
          rw [weightedPerim]; field_simp [hL.ne', hρ1]; ring, AddCircle.coe_add_period]
    · rw [min_eq_right hmax] at hq_fst
      have hq2 : q.1.2 = L := by rw [hq_snd, hq_fst]; field_simp [hρne]; ring
      rw [weightedSquareParam_top hL hρ q hq2, hq_fst]
      rw [show (2 * ρ * L + L - ρ * ((L - p.1.2) / ρ)) / weightedPerim L ρ =
        (2 * ρ * L / weightedPerim L ρ -
          (2 * ρ * L + 2 * L - p.1.2) / weightedPerim L ρ) + 1 by
          rw [weightedPerim]; field_simp [hL.ne', hρ1, hρne]; ring, AddCircle.coe_add_period]

private lemma chessStepPos_right_or_top_lands_bottom_or_left {L lam : ℝ} (hL : 0 < L)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {p : squareBoundary L}
    (hp : p.1.1 = L ∨ p.1.2 = L) :
    (chessStepPos L lam hL hlam0 hlam1 p).1.2 = 0 ∨
      (chessStepPos L lam hL hlam0 hlam1 p).1.1 = 0 := by
  set ρ := chessSlope lam
  have hρ := chessSlope_pos hlam0 hlam1
  have hρne : ρ ≠ 0 := hρ.ne'
  set q := chessStepPos L lam hL hlam0 hlam1 p
  have hxmax : min L (p.1.1 + (L - p.1.2) / ρ) = p.1.1 := by
    rcases hp with hp1 | hp2
    · rw [hp1]; exact min_eq_left (le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr (squareBoundary_mem_Icc p.2).2.2) hρ.le))
    · rw [hp2, sub_self, zero_div, add_zero]; exact min_eq_right (squareBoundary_mem_Icc p.2).1.2
  have hq1 : q.1.1 = max 0 (p.1.1 - p.1.2 / ρ) := by
    dsimp only [q, chessStepPos, stepPosRaw]
    change max 0 (p.1.1 - p.1.2 / ρ) + min L (p.1.1 + (L - p.1.2) / ρ) - p.1.1 = _
    rw [hxmax]; ring_nf
  rcases max_cases 0 (p.1.1 - p.1.2 / ρ) with ⟨h0, _⟩ | ⟨hval, _⟩
  · right; rw [hq1, h0]
  · left; have hline := chessStepPos_mem_line hL hlam0 hlam1 p
    change q.1.2 - p.1.2 = ρ * (q.1.1 - p.1.1) at hline
    rw [hq1, hval] at hline; field_simp [hρne] at hline; linarith

/-- Under `Φ = weightedSquareParam L (chessSlope lam)`, `chessStepPos` conjugates to the circle
reflection $z \mapsto \rho / (\rho + 1) - z$. -/
theorem weightedSquareParam_conj_chessStepPos (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    let ρ := chessSlope lam
    let Φ := weightedSquareParam L ρ hL (chessSlope_pos hlam0 hlam1)
    ⇑Φ ∘ chessStepPos L lam hL hlam0 hlam1 ∘ ⇑Φ.symm =
      fun z : UnitAddCircle ↦ ((ρ / (ρ + 1) : ℝ) : UnitAddCircle) - z := by
  ext z; set ρ := chessSlope lam; have hρ := chessSlope_pos hlam0 hlam1
  set Φ := weightedSquareParam L ρ hL hρ; set p := Φ.symm z
  change Φ (chessStepPos L lam hL hlam0 hlam1 p) = ((ρ / (ρ + 1) : ℝ) : UnitAddCircle) - z
  rw [show z = Φ p from (Φ.apply_symm_apply z).symm]
  rcases (mem_squareBoundary_iff hL).mp p.2 with ⟨_, hp2⟩ | ⟨hp1, _⟩ | ⟨_, hp2⟩ | ⟨hp1, _⟩
  · exact weightedSquareParam_chessStepPos_bottom_or_left hL hlam0 hlam1 (Or.inl hp2)
  · have hq_step := weightedSquareParam_chessStepPos_bottom_or_left hL hlam0 hlam1
      (chessStepPos_right_or_top_lands_bottom_or_left hL hlam0 hlam1 (Or.inl hp1))
    rw [chessStepPos_involutive hL hlam0 hlam1 p] at hq_step; rw [hq_step]; abel
  · have hq_step := weightedSquareParam_chessStepPos_bottom_or_left hL hlam0 hlam1
      (chessStepPos_right_or_top_lands_bottom_or_left hL hlam0 hlam1 (Or.inr hp2))
    rw [chessStepPos_involutive hL hlam0 hlam1 p] at hq_step; rw [hq_step]; abel
  · exact weightedSquareParam_chessStepPos_bottom_or_left hL hlam0 hlam1 (Or.inr hp1)

/-- Under `Φ = weightedSquareParam L (chessSlope lam)`, `chessStepNeg` conjugates to negation
$z \mapsto -z$ on `UnitAddCircle`. -/
theorem weightedSquareParam_conj_chessStepNeg (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    let Φ := weightedSquareParam L (chessSlope lam) hL (chessSlope_pos hlam0 hlam1)
    ⇑Φ ∘ chessStepNeg L lam hL hlam0 hlam1 ∘ ⇑Φ.symm = Neg.neg := by
  ext z; set ρ := chessSlope lam; have hρ := chessSlope_pos hlam0 hlam1
  set Φ := weightedSquareParam L ρ hL hρ; set p := Φ.symm z
  change Φ (flipX L hL (chessStepPos L lam hL hlam0 hlam1 (flipX L hL p))) = -z
  have hpos := congr_fun (weightedSquareParam_conj_chessStepPos L lam hL hlam0 hlam1)
    (Φ (flipX L hL p))
  dsimp only [comp_apply] at hpos; rw [Φ.symm_apply_apply] at hpos
  rw [weightedSquareParam_flipX hL hρ, hpos, weightedSquareParam_flipX hL hρ]
  have hρ1 : ρ + 1 ≠ 0 := by positivity
  have htwo : ((ρ / (2 * (ρ + 1)) : ℝ) : UnitAddCircle) +
      ((ρ / (2 * (ρ + 1)) : ℝ) : UnitAddCircle) = ((ρ / (ρ + 1) : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_add]; congr 1; field_simp [hρ1]; ring
  rw [Φ.apply_symm_apply, ← htwo]; abel

/-- Under `Φ = weightedSquareParam L (chessSlope lam)`, `chessBilliardMap` conjugates to rigid
rotation by $\lambda / (\sqrt{1 - \lambda^2} + \lambda)$. -/
theorem weightedSquareParam_conj_chessBilliardHomeo (L lam : ℝ) (hL : 0 < L) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) :
    let Φ := weightedSquareParam L (chessSlope lam) hL (chessSlope_pos hlam0 hlam1)
    ⇑Φ ∘ chessBilliardMap L lam hL hlam0 hlam1 ∘ ⇑Φ.symm =
      Dynamics.circleRotation (lam / (Real.sqrt (1 - lam ^ 2) + lam)) := by
  set ρ := chessSlope lam; have hρ := chessSlope_pos hlam0 hlam1
  set Φ := weightedSquareParam L ρ hL hρ
  have hpos := weightedSquareParam_conj_chessStepPos L lam hL hlam0 hlam1
  have hneg := weightedSquareParam_conj_chessStepNeg L lam hL hlam0 hlam1
  ext z
  change Φ (chessStepNeg L lam hL hlam0 hlam1 (chessStepPos L lam hL hlam0 hlam1 (Φ.symm z))) =
    Dynamics.circleRotation (lam / (Real.sqrt (1 - lam ^ 2) + lam)) z
  rw [← Φ.symm_apply_apply (chessStepPos L lam hL hlam0 hlam1 (Φ.symm z))]
  have h1 := congr_fun hneg (Φ (chessStepPos L lam hL hlam0 hlam1 (Φ.symm z)))
  have h2 := congr_fun hpos z; dsimp only [comp_apply] at h1 h2; rw [h1, h2]
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [Dynamics.circleRotation_coe, neg_sub, sub_eq_add_neg, ← AddCircle.coe_neg,
    ← AddCircle.coe_add]
  have hrot : -(ρ / (ρ + 1)) + 1 = lam / (Real.sqrt (1 - lam ^ 2) + lam) := by
    have hdenom : Real.sqrt (1 - lam ^ 2) + lam ≠ 0 := by
      have hs : 0 < Real.sqrt (1 - lam ^ 2) := Real.sqrt_pos.mpr (by nlinarith); linarith
    dsimp only [ρ, chessSlope]; field_simp [hlam0.ne', hρ.ne', hdenom]; ring
  have hadd : (x + -(ρ / (ρ + 1)) : ℝ) + 1 = lam / (Real.sqrt (1 - lam ^ 2) + lam) + x := by
    linarith [hrot]
  rw [← AddCircle.coe_add_period 1 (x + -(ρ / (ρ + 1))), hadd]

private noncomputable def sqNodes (ρ : ℝ) : Fin 4 → ℝ :=
  ![0, ρ / (2 * (ρ + 1)), 1 / 2, (2 * ρ + 1) / (2 * (ρ + 1))]
private lemma sqNodes_zero (ρ : ℝ) : sqNodes ρ 0 = 0 := rfl
private lemma sqNodes_one (ρ : ℝ) : sqNodes ρ 1 = ρ / (2 * (ρ + 1)) := rfl
private lemma sqNodes_two (ρ : ℝ) : sqNodes ρ 2 = 1 / 2 := rfl
private lemma sqNodes_three (ρ : ℝ) : sqNodes ρ 3 = (2 * ρ + 1) / (2 * (ρ + 1)) := rfl

private lemma strictMono_sqNodes {ρ : ℝ} (hρ : 0 < ρ) : StrictMono (sqNodes ρ) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_; fin_cases k
  · change (0 : ℝ) < ρ / (2 * (ρ + 1)); positivity
  · change ρ / (2 * (ρ + 1)) < 1 / 2; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  · change (1 / 2 : ℝ) < (2 * ρ + 1) / (2 * (ρ + 1))
    rw [div_lt_div_iff₀ zero_lt_two (by positivity)]; linarith

private lemma sqNodes_span {ρ : ℝ} (hρ : 0 < ρ) :
    sqNodes ρ ⟨4 - 1, by omega⟩ < sqNodes ρ ⟨0, by omega⟩ + 1 := by
  change (2 * ρ + 1) / (2 * (ρ + 1)) < 0 + 1; rw [zero_add, div_lt_one (by positivity)]; linarith

private lemma weightedSquareParam_transition_eq_pl {L ρ₁ ρ₂ : ℝ} (hL : 0 < L) (hρ₁ : 0 < ρ₁)
    (hρ₂ : 0 < ρ₂) :
    (weightedSquareParam L ρ₁ hL hρ₁).symm.trans (weightedSquareParam L ρ₂ hL hρ₂) =
      Dynamics.piecewiseLinearCircleHomeomorph (sqNodes ρ₁) (sqNodes ρ₂)
        (strictMono_sqNodes hρ₁) (sqNodes_span hρ₁)
        (strictMono_sqNodes hρ₂) (sqNodes_span hρ₂) := by
  ext z
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico z
  have hP₁ := weightedPerim_pos hL hρ₁; have hP₂ := weightedPerim_pos hL hρ₂
  have hP₁_eq : weightedPerim L ρ₁ = 2 * ρ₁ * L + 2 * L := by rw [weightedPerim]; ring
  have hP₂_eq : weightedPerim L ρ₂ = 2 * ρ₂ * L + 2 * L := by rw [weightedPerim]; ring
  have h0_val : ∀ ρ : ℝ, sqNodes ρ ⟨0, by omega⟩ = 0 := sqNodes_zero
  rw [Homeomorph.trans_apply, Dynamics.piecewiseLinearCircleHomeomorph_coe,
    Dynamics.plCircleLift_eq_plCircleBase_of_mem_Ico _ _ (by simpa [sqNodes_zero] using ht)]
  set p := (weightedSquareParam L ρ₁ hL hρ₁).symm (t : UnitAddCircle)
  have hp_eq : p.1 = weightedSquareCurve L ρ₁ t := weightedSquareParam_symm_coe hL hρ₁ ht
  set s := t * weightedPerim L ρ₁
  have hs0 : 0 ≤ s := mul_nonneg ht.1 hP₁.le
  have hs1 : s ≤ weightedPerim L ρ₁ := mul_le_of_le_one_left hP₁.le ht.2.le
  have hs_eq1 : (ρ₁ / (2 * (ρ₁ + 1))) * weightedPerim L ρ₁ = ρ₁ * L := by
    rw [hP₁_eq]; field_simp
  have hs_eq2 : (1 / 2 : ℝ) * weightedPerim L ρ₁ = ρ₁ * L + L := by rw [hP₁_eq]; ring
  have hs_eq3 : ((2 * ρ₁ + 1) / (2 * (ρ₁ + 1))) * weightedPerim L ρ₁ = 2 * ρ₁ * L + L := by
    rw [hP₁_eq]; field_simp
  have h0s : (0 : Fin 4).succ = (1 : Fin 4).castSucc := rfl
  have h1s : (1 : Fin 4).succ = (2 : Fin 4).castSucc := rfl
  have h2s : (2 : Fin 4).succ = (3 : Fin 4).castSucc := rfl
  have h3s : (3 : Fin 4).succ = Fin.last 4 := rfl
  by_cases h1 : s ≤ ρ₁ * L
  · have ht_Icc : t ∈ Icc (Dynamics.extCircleNodes (sqNodes ρ₁) (0 : Fin 4).castSucc)
        (Dynamics.extCircleNodes (sqNodes ρ₁) (0 : Fin 4).succ) := by
      rw [h0s, Dynamics.extCircleNodes_castSucc, Dynamics.extCircleNodes_castSucc,
        sqNodes_zero, sqNodes_one]
      exact ⟨ht.1, (mul_le_mul_iff_left₀ hP₁).mp (by rw [hs_eq1]; exact h1)⟩
    rw [Dynamics.plCircleBase_eq_affine_of_mem_Icc _ (strictMono_sqNodes hρ₁)
      (sqNodes_span hρ₁) 0 ht_Icc, h0s]
    have hp_b : p.1 = (s / ρ₁, 0) := hp_eq.trans (weightedSquareCurve_branch1 hL hρ₁ hs0 h1)
    rw [weightedSquareParam_bottom hL hρ₂ p (by rw [hp_b]), hp_b]
    simp only [Dynamics.extCircleNodes_castSucc, sqNodes_zero, sqNodes_one]
    congr 1; dsimp only [s]; rw [hP₁_eq, hP₂_eq]; field_simp [hρ₁.ne']; ring
  push Not at h1
  by_cases h2 : s ≤ ρ₁ * L + L
  · have ht_Icc : t ∈ Icc (Dynamics.extCircleNodes (sqNodes ρ₁) (1 : Fin 4).castSucc)
        (Dynamics.extCircleNodes (sqNodes ρ₁) (1 : Fin 4).succ) := by
      rw [h1s, Dynamics.extCircleNodes_castSucc, Dynamics.extCircleNodes_castSucc,
        sqNodes_one, sqNodes_two]
      exact ⟨(mul_le_mul_iff_left₀ hP₁).mp (by rw [hs_eq1]; exact h1.le),
        (mul_le_mul_iff_left₀ hP₁).mp (by rw [hs_eq2]; exact h2)⟩
    rw [Dynamics.plCircleBase_eq_affine_of_mem_Icc _ (strictMono_sqNodes hρ₁)
      (sqNodes_span hρ₁) 1 ht_Icc, h1s]
    have hp_b : p.1 = (L, s - ρ₁ * L) := hp_eq.trans (weightedSquareCurve_branch2 hL hρ₁ h1.le h2)
    rw [weightedSquareParam_right hL hρ₂ p (by rw [hp_b]), hp_b]
    simp only [Dynamics.extCircleNodes_castSucc, sqNodes_one, sqNodes_two]
    congr 1; dsimp only [s]; rw [hP₁_eq, hP₂_eq]; field_simp [hL.ne']; ring
  push Not at h2
  by_cases h3 : s ≤ 2 * ρ₁ * L + L
  · have ht_Icc : t ∈ Icc (Dynamics.extCircleNodes (sqNodes ρ₁) (2 : Fin 4).castSucc)
        (Dynamics.extCircleNodes (sqNodes ρ₁) (2 : Fin 4).succ) := by
      rw [h2s, Dynamics.extCircleNodes_castSucc, Dynamics.extCircleNodes_castSucc,
        sqNodes_two, sqNodes_three]
      exact ⟨(mul_le_mul_iff_left₀ hP₁).mp (by rw [hs_eq2]; exact h2.le),
        (mul_le_mul_iff_left₀ hP₁).mp (by rw [hs_eq3]; exact h3)⟩
    rw [Dynamics.plCircleBase_eq_affine_of_mem_Icc _ (strictMono_sqNodes hρ₁)
      (sqNodes_span hρ₁) 2 ht_Icc, h2s]
    have hp_b : p.1 = ((2 * ρ₁ * L + L - s) / ρ₁, L) :=
      hp_eq.trans (weightedSquareCurve_branch3 hL hρ₁ h2.le h3)
    rw [weightedSquareParam_top hL hρ₂ p (by rw [hp_b]), hp_b]
    simp only [Dynamics.extCircleNodes_castSucc, sqNodes_two, sqNodes_three]
    have hd₁ : (2 * ρ₁ + 1) / (2 * (ρ₁ + 1)) - 1 / 2 = ρ₁ / (2 * (ρ₁ + 1)) := by
      field_simp; ring
    have hd₂ : (2 * ρ₂ + 1) / (2 * (ρ₂ + 1)) - 1 / 2 = ρ₂ / (2 * (ρ₂ + 1)) := by
      field_simp; ring
    congr 1; rw [hd₁, hd₂]; dsimp only [s]; rw [hP₁_eq, hP₂_eq]; field_simp [hρ₁.ne', hL.ne']; ring
  push Not at h3
  have ht_Icc : t ∈ Icc (Dynamics.extCircleNodes (sqNodes ρ₁) (3 : Fin 4).castSucc)
      (Dynamics.extCircleNodes (sqNodes ρ₁) (3 : Fin 4).succ) := by
    rw [h3s, Dynamics.extCircleNodes_last, Dynamics.extCircleNodes_castSucc, h0_val, sqNodes_three]
    exact ⟨(mul_le_mul_iff_left₀ hP₁).mp (by rw [hs_eq3]; exact h3.le),
      by rw [zero_add]; exact ht.2.le⟩
  rw [Dynamics.plCircleBase_eq_affine_of_mem_Icc _ (strictMono_sqNodes hρ₁)
    (sqNodes_span hρ₁) 3 ht_Icc, h3s, Dynamics.extCircleNodes_last,
    Dynamics.extCircleNodes_last, Dynamics.extCircleNodes_castSucc,
    Dynamics.extCircleNodes_castSucc, h0_val ρ₁, h0_val ρ₂, sqNodes_three, sqNodes_three]
  have hp_b : p.1 = (0, weightedPerim L ρ₁ - s) :=
    hp_eq.trans (weightedSquareCurve_branch4 hL hρ₁ h3.le hs1)
  rw [weightedSquareParam_left hL hρ₂ p (by rw [hp_b]), hp_b]
  congr 1; dsimp only [s]; rw [hP₁_eq, hP₂_eq]; field_simp [hL.ne']; ring

/-- For any $L > 0$ and $\rho_1, \rho_2 > 0$, the transition homeomorphism between the weighted
boundary parameterizations has a degree-$+1$ lift. -/
theorem hasDegPosOneLift_weightedSquareParam_transition {L ρ₁ ρ₂ : ℝ} (hL : 0 < L)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    Dynamics.HasDegPosOneLift
      ((weightedSquareParam L ρ₁ hL hρ₁).symm.trans (weightedSquareParam L ρ₂ hL hρ₂)) := by
  rw [weightedSquareParam_transition_eq_pl hL hρ₁ hρ₂]
  exact Dynamics.hasDegPosOneLift_piecewiseLinearCircleHomeomorph _ _ _ _

/-- For any $L > 0$ and $\rho_1, \rho_2 > 0$, the transition homeomorphism between the weighted
boundary parameterizations is an orientation-preserving circle homeomorphism. -/
theorem isOrientationPreservingCircleHomeo_weightedSquareParam_transition {L ρ₁ ρ₂ : ℝ}
    (hL : 0 < L) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    Dynamics.IsOrientationPreservingCircleHomeo
      ((weightedSquareParam L ρ₁ hL hρ₁).symm.trans (weightedSquareParam L ρ₂ hL hρ₂)) := by
  rw [weightedSquareParam_transition_eq_pl hL hρ₁ hρ₂]
  exact Dynamics.isOrientationPreservingCircleHomeo_piecewiseLinearCircleHomeomorph _ _ _ _
end BoundaryParameterizations
end Papers.arxiv_2210_13384
