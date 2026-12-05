module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Zhigljavsky, Jack Noonan, "Covering
   of high-dimensional sets", arXiv:2211.02312, https://arxiv.org/abs/2211.02312. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Optimal Covering Designs and Covering Radius

This module formalizes the "Optimal covering" section of Anatoly Zhigljavsky and Jack Noonan's
article *Covering of high-dimensional sets* (`arXiv:2211.02312`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_02312.designPointDist`,
  `Papers.arxiv_2211_02312.designBallsUnion`,
  `Papers.arxiv_2211_02312.designBallsUnionOn`,
  `Papers.arxiv_2211_02312.coveringRadius`:
  the distance from a point to a finite design $X_n$, the union of closed covering balls
  $\mathcal{B}(X_n, r)$ and its restriction $B(X_n, r) = \mathcal{B}(X_n, r) \cap \mathbf{X}$,
  and the covering radius $\mathrm{CR}(X_n)$ realized via `Metric.fillDistance`.
* `Papers.arxiv_2211_02312.isGreatest_coveringRadius`,
  `Papers.arxiv_2211_02312.isLeast_coveringRadius_covered`,
  `Papers.arxiv_2211_02312.coveringRadius_eq_sInf_pos`:
  attainment of the maximum distance on compact domains and the minimal covering-radius
  characterizations.
* `Papers.arxiv_2211_02312.IsCROptimal`,
  `Papers.arxiv_2211_02312.exists_subset_coveringRadius_le`,
  `Papers.arxiv_2211_02312.exists_isCROptimal_subset`,
  `Papers.arxiv_2211_02312.exists_isCROptimal_card_eq_subset`:
  $\mathrm{CR}$-optimality, non-expansive interior projection onto closed convex sets in Hilbert
  spaces, and existence of interior $\mathrm{CR}$-optimal designs on compact convex sets in
  finite-dimensional real inner product spaces.
* `Papers.arxiv_2211_02312.oneDimUniformDesign`,
  `Papers.arxiv_2211_02312.coveringRadius_oneDimUniformDesign`,
  `Papers.arxiv_2211_02312.inv_two_mul_le_coveringRadius_Icc`,
  `Papers.arxiv_2211_02312.isCROptimal_oneDimUniformDesign`,
  `Papers.arxiv_2211_02312.oneDimUniformDesign_eq_of_coveringRadius_le`:
  exact covering radius, optimality, and uniqueness of the uniform midpoint design on $[0, 1]$.
* `Papers.arxiv_2211_02312.paperClaimedOneDimDesign`,
  `Papers.arxiv_2211_02312.coveringRadius_paperClaimedOneDimDesign`,
  `Papers.arxiv_2211_02312.not_isCROptimal_paperClaimedOneDimDesign`:
  disproof of the paper's one-dimensional formula $(2j - 1)/(2n - 1)$ for all $n \ge 1$.

## Source correspondence

`covering_encyclop.tex`, compiled lines 148–222 ("Optimal covering"):
* Line 154: `coveringRadius`, `isGreatest_coveringRadius`.
* Line 158: `designPointDist`, `designPointDist_eq_inf'`.
* Line 164: `isLeast_coveringRadius_covered`, `coveringRadius_eq_sInf_pos`,
  `isLeast_coveringRadius_covered_pos`.
* Line 168: `designBallsUnion`.
* Line 172 (`\mathrm{CR}`-optimal design): `IsCROptimal`.
* Line 196 (restriction of designs to $\mathbf{X}$): `exists_subset_coveringRadius_le`,
  `exists_isCROptimal_subset`, `exists_isCROptimal_card_eq_subset`.
* Line 198 (1D $[0, 1]$ optimal design): repaired by `oneDimUniformDesign`,
  `isCROptimal_oneDimUniformDesign`, `oneDimUniformDesign_eq_of_coveringRadius_le`.
* Lines 232–237: `designBallsUnionOn`, `designBallsUnionOn_eq_biUnion_inter`,
  `designBallsUnionOn_eq_sep_le`.

## Formalization Notes

* Compiled line 198 (`covering_encyclop.tex`, `arXiv:2211.02312`)
  writes that the $n$-point $\mathrm{CR}$-optimal design on $\mathbf{X} = [0, 1]$ consists of
  $x_j^* = (2j - 1) / (2n - 1)$ ($j = 1, \dots, n$). For every $n \ge 1$, this design attains
  covering radius $1 / (2n - 1)$ (`coveringRadius_paperClaimedOneDimDesign`), whereas the uniform
  midpoint design $x_j = (2j - 1) / (2n)$ attains the strictly smaller covering radius $1 / (2n)$
  (`coveringRadius_oneDimUniformDesign`) and is the unique $\mathrm{CR}$-optimal $n$-point design
  on $[0, 1]$ (`oneDimUniformDesign_eq_of_coveringRadius_le`).
-/

public section

namespace Papers.arxiv_2211_02312

/-! ### General metric-space covering radius and covering balls -/

section PseudoMetricSpace

variable {𝒳 : Type*} [PseudoMetricSpace 𝒳]

/-- Distance $\rho(x, X_n) = \min_{y \in X_n} \rho(x, y)$ from a point $x \in \mathcal{X}$ to a
finite design $X_n$. -/
noncomputable def designPointDist (x : 𝒳) (X_n : Finset 𝒳) : ℝ :=
  Metric.infDist x (X_n : Set 𝒳)

/-- Definitional unfolding of `designPointDist`. -/
theorem designPointDist_def (x : 𝒳) (X_n : Finset 𝒳) :
    designPointDist x X_n = Metric.infDist x (X_n : Set 𝒳) := by
  rfl

/-- The point-to-design distance is always nonnegative. -/
theorem designPointDist_nonneg (x : 𝒳) (X_n : Finset 𝒳) :
    0 ≤ designPointDist x X_n :=
  Metric.infDist_nonneg

/-- The map $x \mapsto \rho(x, X_n)$ is $1$-Lipschitz. -/
theorem lipschitz_designPointDist (X_n : Finset 𝒳) :
    LipschitzWith 1 (designPointDist · X_n) :=
  Metric.lipschitz_infDist_pt (X_n : Set 𝒳)

/-- The map $x \mapsto \rho(x, X_n)$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_designPointDist (X_n : Finset 𝒳) :
    Continuous (designPointDist · X_n) :=
  Metric.continuous_infDist_pt (X_n : Set 𝒳)

/-- For a nonempty design $X_n$, $\rho(x, X_n)$ equals the finite minimum
$\min_{y \in X_n} \rho(x, y)$. -/
theorem designPointDist_eq_inf' (x : 𝒳) {X_n : Finset 𝒳} (hX : X_n.Nonempty) :
    designPointDist x X_n = X_n.inf' hX (fun y ↦ dist x y) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' hX _ fun y hy ↦ Metric.infDist_le_dist_of_mem hy
  · exact (Metric.le_infDist hX).mpr fun y hy ↦ Finset.inf'_le (fun y ↦ dist x y) hy

/-- The distance from $x$ to $X_n$ is bounded above by the distance to any member of $X_n$. -/
theorem designPointDist_le_dist_of_mem {x y : 𝒳} {X_n : Finset 𝒳} (hy : y ∈ X_n) :
    designPointDist x X_n ≤ dist x y :=
  Metric.infDist_le_dist_of_mem hy

/-- For a nonempty design $X_n$, $\rho(x, X_n) \le r$ if and only if some $y \in X_n$ lies within
distance $r$ of $x$. -/
theorem designPointDist_le_iff {x : 𝒳} {X_n : Finset 𝒳} (hX : X_n.Nonempty) {r : ℝ} :
    designPointDist x X_n ≤ r ↔ ∃ y ∈ X_n, dist x y ≤ r := by
  rw [designPointDist_eq_inf' x hX, Finset.inf'_le_iff]

/-- For a nonempty design $X_n$, $r \le \rho(x, X_n)$ if and only if every $y \in X_n$ lies at
distance at least $r$ from $x$. -/
theorem le_designPointDist_iff {x : 𝒳} {X_n : Finset 𝒳} (hX : X_n.Nonempty) {r : ℝ} :
    r ≤ designPointDist x X_n ↔ ∀ y ∈ X_n, r ≤ dist x y :=
  Metric.le_infDist hX

/-- The point-to-design distance to a singleton `{y}` is `dist x y`. -/
@[simp, grind =]
theorem designPointDist_singleton (x y : 𝒳) :
    designPointDist x {y} = dist x y := by
  simp [designPointDist]

/-- The totalized point-to-design distance to the empty design is `0`. -/
@[simp, grind =]
theorem designPointDist_empty (x : 𝒳) :
    designPointDist x ∅ = 0 := by
  simp [designPointDist]

/-- The distance from any member of $X_n$ to $X_n$ vanishes. -/
theorem designPointDist_zero_of_mem {x : 𝒳} {X_n : Finset 𝒳} (hx : x ∈ X_n) :
    designPointDist x X_n = 0 :=
  Metric.infDist_zero_of_mem hx

/-- The union $\mathcal{B}(X_n, r) = \bigcup_{x \in X_n} \mathcal{B}(x, r)$ of closed balls of
radius $r$ centered at the points of $X_n$. -/
def designBallsUnion (X_n : Finset 𝒳) (r : ℝ) : Set 𝒳 :=
  ⋃ x ∈ X_n, Metric.closedBall x r

/-- Definitional unfolding of `designBallsUnion`. -/
theorem designBallsUnion_def (X_n : Finset 𝒳) (r : ℝ) :
    designBallsUnion X_n r = ⋃ x ∈ X_n, Metric.closedBall x r := by
  rfl

/-- Membership characterization for `designBallsUnion`. -/
@[simp, grind =]
theorem mem_designBallsUnion {X_n : Finset 𝒳} {r : ℝ} {z : 𝒳} :
    z ∈ designBallsUnion X_n r ↔ ∃ x ∈ X_n, dist z x ≤ r := by
  simp [designBallsUnion]

/-- Enlarging the radius enlarges `designBallsUnion`. -/
theorem designBallsUnion_mono {X_n : Finset 𝒳} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    designBallsUnion X_n r₁ ⊆ designBallsUnion X_n r₂ := by
  intro z hz
  obtain ⟨x, hx, hzx⟩ := mem_designBallsUnion.mp hz
  exact mem_designBallsUnion.mpr ⟨x, hx, hzx.trans h⟩

/-- The intersection $B(X_n, r) = \mathcal{B}(X_n, r) \cap X$ of the covering balls with the
domain $X$. -/
def designBallsUnionOn (X : Set 𝒳) (X_n : Finset 𝒳) (r : ℝ) : Set 𝒳 :=
  designBallsUnion X_n r ∩ X

/-- Definitional unfolding of `designBallsUnionOn`. -/
theorem designBallsUnionOn_def (X : Set 𝒳) (X_n : Finset 𝒳) (r : ℝ) :
    designBallsUnionOn X X_n r = designBallsUnion X_n r ∩ X := by
  rfl

/-- Membership characterization for `designBallsUnionOn`. -/
@[simp, grind =]
theorem mem_designBallsUnionOn {X : Set 𝒳} {X_n : Finset 𝒳} {r : ℝ} {z : 𝒳} :
    z ∈ designBallsUnionOn X X_n r ↔ z ∈ X ∧ ∃ x ∈ X_n, dist z x ≤ r := by
  simp [designBallsUnionOn, and_comm]

/-- Distributivity of `designBallsUnionOn` over the design points. -/
theorem designBallsUnionOn_eq_biUnion_inter (X : Set 𝒳) (X_n : Finset 𝒳) (r : ℝ) :
    designBallsUnionOn X X_n r = ⋃ x ∈ X_n, (Metric.closedBall x r ∩ X) := by
  ext z
  simp only [mem_designBallsUnionOn, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall,
    exists_prop]
  exact ⟨fun ⟨hzX, x, hx, hzx⟩ ↦ ⟨x, hx, hzx, hzX⟩, fun ⟨x, hx, hzx, hzX⟩ ↦ ⟨hzX, x, hx, hzx⟩⟩

/-- For a nonempty design $X_n$, $B(X_n, r) = \{x \in X : \rho(x, X_n) \le r\}$. -/
theorem designBallsUnionOn_eq_sep_le {X : Set 𝒳} {X_n : Finset 𝒳} (hX : X_n.Nonempty) (r : ℝ) :
    designBallsUnionOn X X_n r = {x ∈ X | designPointDist x X_n ≤ r} := by
  ext x
  simp [designPointDist_le_iff hX]

/-- When $r < 0$, $B(X_n, r)$ is empty. -/
theorem designBallsUnionOn_of_neg (X : Set 𝒳) (X_n : Finset 𝒳) {r : ℝ} (hr : r < 0) :
    designBallsUnionOn X X_n r = ∅ := by
  ext x
  simp only [mem_designBallsUnionOn, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
  intro _ y _ hxy
  linarith [dist_nonneg (x := x) (y := y)]

/-- Enlarging the radius enlarges `designBallsUnionOn`. -/
theorem designBallsUnionOn_mono (X : Set 𝒳) (X_n : Finset 𝒳) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    designBallsUnionOn X X_n r₁ ⊆ designBallsUnionOn X X_n r₂ :=
  Set.inter_subset_inter_left X (designBallsUnion_mono h)

/-- The covering radius $\mathrm{CR}(X_n) = \sup_{x \in X} \rho(x, X_n)$ of a design $X_n$ for a
domain $X \subseteq \mathcal{X}$, defined via `Metric.fillDistance`. -/
noncomputable def coveringRadius (X : Set 𝒳) (X_n : Finset 𝒳) : ℝ :=
  Metric.fillDistance (X_n : Set 𝒳) X

/-- Definitional unfolding of `coveringRadius`. -/
theorem coveringRadius_def (X : Set 𝒳) (X_n : Finset 𝒳) :
    coveringRadius X X_n = Metric.fillDistance (X_n : Set 𝒳) X := by
  rfl

/-- The covering radius over an empty domain is `0`. -/
@[simp, grind =]
theorem coveringRadius_empty_right (X_n : Finset 𝒳) :
    coveringRadius (∅ : Set 𝒳) X_n = 0 :=
  Metric.fillDistance_empty_right (X_n : Set 𝒳)

/-- The totalized covering radius of the empty design is `0`. -/
@[simp, grind =]
theorem coveringRadius_empty_left (X : Set 𝒳) :
    coveringRadius X ∅ = 0 := by
  simp [coveringRadius]

/-- The covering radius is always nonnegative. -/
theorem coveringRadius_nonneg (X : Set 𝒳) (X_n : Finset 𝒳) :
    0 ≤ coveringRadius X X_n :=
  Metric.fillDistance_nonneg (X_n : Set 𝒳) X

/-- On a bounded domain $X$, $\rho(x, X_n) \le \mathrm{CR}(X_n)$ for every $x \in X$. -/
theorem designPointDist_le_coveringRadius {X : Set 𝒳} (hX : Bornology.IsBounded X)
    (X_n : Finset 𝒳) {x : 𝒳} (hx : x ∈ X) :
    designPointDist x X_n ≤ coveringRadius X X_n :=
  Metric.le_fillDistance_of_mem hX hx

/-- On a nonempty bounded domain $X$, $\mathrm{CR}(X_n) \le r$ if and only if
$\rho(x, X_n) \le r$ for every $x \in X$. -/
theorem coveringRadius_le_iff {X : Set 𝒳} (hX_ne : X.Nonempty) (hX_bd : Bornology.IsBounded X)
    (X_n : Finset 𝒳) {r : ℝ} :
    coveringRadius X X_n ≤ r ↔ ∀ x ∈ X, designPointDist x X_n ≤ r :=
  Metric.fillDistance_le_iff hX_ne hX_bd

/-- Enlarging a nonempty design cannot increase its covering radius on a bounded domain. -/
theorem coveringRadius_anti_left {X : Set 𝒳} {X_n Y_n : Finset 𝒳} (hX_ne : X_n.Nonempty)
    (hXY : X_n ⊆ Y_n) (hbd : Bornology.IsBounded X) :
    coveringRadius X Y_n ≤ coveringRadius X X_n :=
  Metric.fillDistance_anti_left hX_ne hXY hbd

/-- Whenever $r \ge \mathrm{CR}(X_n)$ on a bounded domain $X$ and $X_n$ is nonempty, the balls
$B(X_n, r)$ cover all of $X$. -/
theorem designBallsUnionOn_eq_self_of_coveringRadius_le {X : Set 𝒳} {X_n : Finset 𝒳}
    (hXn : X_n.Nonempty) (hbd : Bornology.IsBounded X) {r : ℝ}
    (hr : coveringRadius X X_n ≤ r) :
    designBallsUnionOn X X_n r = X := by
  rw [designBallsUnionOn_eq_sep_le hXn r]
  ext x
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, (designPointDist_le_coveringRadius hbd X_n hx).trans hr⟩⟩

/-- On a nonempty compact domain $X$, the covering radius is attained at some point $x \in X$. -/
theorem exists_mem_designPointDist_eq_coveringRadius {X : Set 𝒳} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) (X_n : Finset 𝒳) :
    ∃ x ∈ X, designPointDist x X_n = coveringRadius X X_n := by
  obtain ⟨x, hx, hmax⟩ :=
    hX_comp.exists_isMaxOn hX_ne (continuous_designPointDist X_n).continuousOn
  refine ⟨x, hx, le_antisymm (designPointDist_le_coveringRadius hX_comp.isBounded X_n hx) ?_⟩
  exact (coveringRadius_le_iff hX_ne hX_comp.isBounded X_n).mpr fun y hy ↦ hmax hy

/-- On a nonempty compact domain $X$, `coveringRadius X X_n` is the greatest value of
$x \mapsto \rho(x, X_n)$ on $X$. -/
theorem isGreatest_coveringRadius {X : Set 𝒳} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) (X_n : Finset 𝒳) :
    IsGreatest ((fun x ↦ designPointDist x X_n) '' X) (coveringRadius X X_n) := by
  obtain ⟨x, hx, heq⟩ := exists_mem_designPointDist_eq_coveringRadius hX_comp hX_ne X_n
  refine ⟨⟨x, hx, heq⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact designPointDist_le_coveringRadius hX_comp.isBounded X_n hy

/-- On a nonempty bounded domain $X$ with nonempty design $X_n$, `coveringRadius X X_n` is the
smallest nonnegative radius $r$ such that $X \subseteq \mathcal{B}(X_n, r)$. -/
theorem isLeast_coveringRadius_covered {X : Set 𝒳} (hX_ne : X.Nonempty)
    (hX_bd : Bornology.IsBounded X) {X_n : Finset 𝒳} (hXn : X_n.Nonempty) :
    IsLeast {r : ℝ | 0 ≤ r ∧ X ⊆ designBallsUnion X_n r} (coveringRadius X X_n) := by
  refine ⟨⟨coveringRadius_nonneg X X_n, fun x hx ↦ ?_⟩, fun r hr ↦ ?_⟩
  · exact mem_designBallsUnion.mpr
      ((designPointDist_le_iff hXn).mp (designPointDist_le_coveringRadius hX_bd X_n hx))
  · refine (coveringRadius_le_iff hX_ne hX_bd X_n).mpr fun x hx ↦ ?_
    exact (designPointDist_le_iff hXn).mpr (mem_designBallsUnion.mp (hr.2 hx))

/-- On a nonempty bounded domain $X$ with nonempty design $X_n$, `coveringRadius X X_n` equals
the infimum of all strictly positive radii $r$ such that $X \subseteq \mathcal{B}(X_n, r)$. -/
theorem coveringRadius_eq_sInf_pos {X : Set 𝒳} (hX_ne : X.Nonempty)
    (hX_bd : Bornology.IsBounded X) {X_n : Finset 𝒳} (hXn : X_n.Nonempty) :
    coveringRadius X X_n = sInf {r : ℝ | 0 < r ∧ X ⊆ designBallsUnion X_n r} := by
  have hleast := isLeast_coveringRadius_covered hX_ne hX_bd hXn
  rcases eq_or_lt_of_le (coveringRadius_nonneg X X_n) with hzero | hpos
  · rw [← hzero]
    have hneS : Set.Nonempty {r : ℝ | 0 < r ∧ X ⊆ designBallsUnion X_n r} :=
      ⟨(1 : ℝ), zero_lt_one, hleast.1.2.trans (designBallsUnion_mono (hzero ▸ zero_le_one))⟩
    refine le_antisymm (le_csInf hneS fun r hr ↦ hr.1.le) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hbdd : BddBelow {r : ℝ | 0 < r ∧ X ⊆ designBallsUnion X_n r} :=
      ⟨(0 : ℝ), fun r hr ↦ hr.1.le⟩
    have hmem : ε ∈ {r : ℝ | 0 < r ∧ X ⊆ designBallsUnion X_n r} :=
      ⟨hε, hleast.1.2.trans (designBallsUnion_mono (hzero ▸ hε.le))⟩
    exact csInf_le hbdd hmem
  · have hleast_pos :
        IsLeast {r : ℝ | 0 < r ∧ X ⊆ designBallsUnion X_n r} (coveringRadius X X_n) :=
      ⟨⟨hpos, hleast.1.2⟩, fun r hr ↦ hleast.2 ⟨hr.1.le, hr.2⟩⟩
    exact hleast_pos.csInf_eq.symm

end PseudoMetricSpace

section MetricSpace

variable {𝒳 : Type*} [MetricSpace 𝒳]

/-- In a metric space, if a bounded domain $X$ is not contained in a nonempty finite design $X_n$,
then its covering radius is strictly positive. -/
theorem coveringRadius_pos_of_not_subset {X : Set 𝒳} (hX_bd : Bornology.IsBounded X)
    {X_n : Finset 𝒳} (hXn : X_n.Nonempty) (hnot : ¬ X ⊆ (X_n : Set 𝒳)) :
    0 < coveringRadius X X_n := by
  obtain ⟨x, hxX, hx_not⟩ := Set.not_subset.mp hnot
  have hx_pos : 0 < designPointDist x X_n :=
    (X_n.finite_toSet.isClosed.notMem_iff_infDist_pos hXn).mp hx_not
  exact hx_pos.trans_le (designPointDist_le_coveringRadius hX_bd X_n hxX)

/-- In a metric space, when $X$ is nonempty, bounded, and not contained in nonempty $X_n$,
`coveringRadius X X_n` is the minimum strictly positive radius $r$ covering $X$. -/
theorem isLeast_coveringRadius_covered_pos {X : Set 𝒳} (hX_ne : X.Nonempty)
    (hX_bd : Bornology.IsBounded X) {X_n : Finset 𝒳} (hXn : X_n.Nonempty)
    (hnot : ¬ X ⊆ (X_n : Set 𝒳)) :
    IsLeast {r : ℝ | 0 < r ∧ X ⊆ designBallsUnion X_n r} (coveringRadius X X_n) := by
  have hleast := isLeast_coveringRadius_covered hX_ne hX_bd hXn
  exact ⟨⟨coveringRadius_pos_of_not_subset hX_bd hXn hnot, hleast.1.2⟩,
    fun r hr ↦ hleast.2 ⟨hr.1.le, hr.2⟩⟩

end MetricSpace

/-! ### CR-optimality, interior projection reduction, and existence -/

section CROptimal

variable {𝒳 : Type*} [PseudoMetricSpace 𝒳]

/-- A finite design $X_n$ is $\mathrm{CR}$-optimal of budget $n$ for $X$ if it is nonempty,
has cardinality at most $n$, and minimizes `coveringRadius X` among all nonempty designs of
cardinality at most $n$. -/
def IsCROptimal (X : Set 𝒳) (n : ℕ) (X_n : Finset 𝒳) : Prop :=
  X_n.Nonempty ∧ X_n.card ≤ n ∧
    ∀ Y_n : Finset 𝒳, Y_n.Nonempty → Y_n.card ≤ n →
      coveringRadius X X_n ≤ coveringRadius X Y_n

/-- Definitional unfolding of `IsCROptimal`. -/
theorem isCROptimal_def (X : Set 𝒳) (n : ℕ) (X_n : Finset 𝒳) :
    IsCROptimal X n X_n ↔
      X_n.Nonempty ∧ X_n.card ≤ n ∧
        ∀ Y_n : Finset 𝒳, Y_n.Nonempty → Y_n.card ≤ n →
          coveringRadius X X_n ≤ coveringRadius X Y_n :=
  Iff.rfl

/-- Characterization of `IsCROptimal`. -/
@[grind =]
theorem isCROptimal_iff (X : Set 𝒳) (n : ℕ) (X_n : Finset 𝒳) :
    IsCROptimal X n X_n ↔
      X_n.Nonempty ∧ X_n.card ≤ n ∧
        ∀ Y_n : Finset 𝒳, Y_n.Nonempty → Y_n.card ≤ n →
          coveringRadius X X_n ≤ coveringRadius X Y_n :=
  Iff.rfl

/-- In an infinite ambient space, minimizing the covering radius over all designs of exact
cardinality $n > 0$ implies `IsCROptimal` over all nonempty designs of cardinality at most $n$. -/
theorem isCROptimal_of_card_eq [Infinite 𝒳] {X : Set 𝒳} (hX_bd : Bornology.IsBounded X)
    {n : ℕ} (hn : 0 < n) {X_n : Finset 𝒳} (hX_card : X_n.card = n)
    (hmin : ∀ Y_n : Finset 𝒳, Y_n.card = n → coveringRadius X X_n ≤ coveringRadius X Y_n) :
    IsCROptimal X n X_n := by
  classical
  refine ⟨Finset.card_pos.mp (hX_card.symm ▸ hn), hX_card.le, fun Y_n hY_ne hY_card ↦ ?_⟩
  have hcompl_inf : (Set.univ \ (Y_n : Set 𝒳)).Infinite :=
    Set.infinite_univ.sdiff Y_n.finite_toSet
  obtain ⟨S, hS_sub, hS_card⟩ := hcompl_inf.exists_subset_card_eq (n - Y_n.card)
  have hdisj : Disjoint Y_n S := by
    rw [Finset.disjoint_left]
    intro y hyY hyS
    exact (hS_sub hyS).2 hyY
  have hcard_union : (Y_n ∪ S).card = n := by
    rw [Finset.card_union_of_disjoint hdisj, hS_card]
    omega
  exact (hmin (Y_n ∪ S) hcard_union).trans
    (coveringRadius_anti_left hY_ne Finset.subset_union_left hX_bd)

/-- When the domain $X$ is infinite, minimizing the covering radius over all designs of exact
cardinality $n > 0$ implies `IsCROptimal`. -/
theorem isCROptimal_of_card_eq_of_infinite {X : Set 𝒳} (hX_inf : X.Infinite)
    (hX_bd : Bornology.IsBounded X) {n : ℕ} (hn : 0 < n) {X_n : Finset 𝒳}
    (hX_card : X_n.card = n)
    (hmin : ∀ Y_n : Finset 𝒳, Y_n.card = n → coveringRadius X X_n ≤ coveringRadius X Y_n) :
    IsCROptimal X n X_n := by
  have : Infinite 𝒳 := hX_inf.to_subtype.of_injective Subtype.val Subtype.val_injective
  exact isCROptimal_of_card_eq hX_bd hn hX_card hmin

end CROptimal

section HilbertProjection

open scoped InnerProductSpace

/-- Projecting any finite design $X_n$ onto a nonempty closed bounded convex subset $X$ of a
Hilbert space produces a nonempty design $Y_n \subseteq X$ of no larger cardinality and no larger
covering radius. -/
theorem exists_subset_coveringRadius_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} (hX_ne : X.Nonempty)
    (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (hX_bd : Bornology.IsBounded X)
    {X_n : Finset E} (hXn_ne : X_n.Nonempty) :
    ∃ Y_n : Finset E, (Y_n : Set E) ⊆ X ∧ Y_n.Nonempty ∧ Y_n.card ≤ X_n.card ∧
      coveringRadius X Y_n ≤ coveringRadius X X_n := by
  classical
  have hX_comp : IsComplete X := hX_cl.isComplete
  have hproj_ex : ∀ u : E, ∃ v ∈ X, ‖u - v‖ = ⨅ w : X, ‖u - w‖ :=
    exists_norm_eq_iInf_of_complete_convex hX_ne hX_comp hX_conv
  let proj : E → E := fun u ↦ Classical.choose (hproj_ex u)
  have hproj_mem : ∀ u, proj u ∈ X := fun u ↦ (Classical.choose_spec (hproj_ex u)).1
  have hproj_min : ∀ u, ‖u - proj u‖ = ⨅ w : X, ‖u - w‖ :=
    fun u ↦ (Classical.choose_spec (hproj_ex u)).2
  have hproj_fix : ∀ x ∈ X, proj x = x := by
    intro x hx
    let : Nonempty X := ⟨⟨x, hx⟩⟩
    have hle : ‖x - proj x‖ ≤ 0 := by
      rw [hproj_min x]
      have hbdd : BddBelow (Set.range fun w : X ↦ ‖x - w‖) :=
        ⟨(0 : ℝ), Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      calc
        ⨅ w : X, ‖x - w‖ ≤ ‖x - x‖ := ciInf_le hbdd ⟨x, hx⟩
        _ = 0 := by simp
    have hzero : ‖x - proj x‖ = 0 := le_antisymm hle (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  have hproj_lip : ∀ u₁ u₂ : E, dist (proj u₁) (proj u₂) ≤ dist u₁ u₂ := by
    intro u₁ u₂
    have h1 : ⟪u₁ - proj u₁, proj u₂ - proj u₁⟫_ℝ ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hX_conv (hproj_mem u₁)).mp (hproj_min u₁)
        (proj u₂) (hproj_mem u₂)
    have h2 : ⟪u₂ - proj u₂, proj u₁ - proj u₂⟫_ℝ ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hX_conv (hproj_mem u₂)).mp (hproj_min u₂)
        (proj u₁) (hproj_mem u₁)
    have h1' : ⟪-(u₁ - proj u₁), proj u₁ - proj u₂⟫_ℝ ≤ 0 := by
      rw [inner_neg_left, ← inner_neg_right, neg_sub]
      exact h1
    have hid : ‖proj u₁ - proj u₂‖ ^ 2 =
        ⟪u₁ - u₂, proj u₁ - proj u₂⟫_ℝ + ⟪-(u₁ - proj u₁), proj u₁ - proj u₂⟫_ℝ +
          ⟪u₂ - proj u₂, proj u₁ - proj u₂⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_left, ← inner_add_left]
      congr 1
      abel
    have hsq : ‖proj u₁ - proj u₂‖ ^ 2 ≤ ‖u₁ - u₂‖ * ‖proj u₁ - proj u₂‖ := by
      calc
        ‖proj u₁ - proj u₂‖ ^ 2 ≤ ⟪u₁ - u₂, proj u₁ - proj u₂⟫_ℝ := by linarith [hid, h1', h2]
        _ ≤ ‖u₁ - u₂‖ * ‖proj u₁ - proj u₂‖ := real_inner_le_norm _ _
    rw [dist_eq_norm, dist_eq_norm]
    rcases eq_or_ne (proj u₁) (proj u₂) with heq | hne
    · simp [heq]
    · have hpos : 0 < ‖proj u₁ - proj u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      rw [sq] at hsq
      exact le_of_mul_le_mul_right hsq hpos
  let Y_n : Finset E := X_n.image proj
  refine ⟨Y_n, ?_, hXn_ne.image proj, Finset.card_image_le, ?_⟩
  · intro y hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hproj_mem u
  · refine (coveringRadius_le_iff hX_ne hX_bd Y_n).mpr fun x hx ↦ ?_
    have hpt : designPointDist x Y_n ≤ designPointDist x X_n := by
      refine (le_designPointDist_iff hXn_ne).mpr fun y hy ↦ ?_
      have hmem : proj y ∈ Y_n := Finset.mem_image_of_mem proj hy
      calc
        designPointDist x Y_n ≤ dist x (proj y) := designPointDist_le_dist_of_mem hmem
        _ = dist (proj x) (proj y) := by rw [hproj_fix x hx]
        _ ≤ dist x y := hproj_lip x y
    exact hpt.trans (designPointDist_le_coveringRadius hX_bd X_n hx)

private lemma exists_surj_fin_of_card_le {α : Type*} [DecidableEq α] {Z : Finset α}
    (hZ_ne : Z.Nonempty) {n : ℕ} (hZ_card : Z.card ≤ n) :
    ∃ q : Fin n → α, Finset.univ.image q = Z := by
  obtain ⟨z₀, hz₀⟩ := hZ_ne
  let e : Z ≃ Fin Z.card := Z.equivFin
  let q : Fin n → α := fun i ↦ if hi : (i : ℕ) < Z.card then (e.symm ⟨i.1, hi⟩ : α) else z₀
  refine ⟨q, Finset.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    dsimp [q]
    split_ifs with hi
    · exact (e.symm ⟨i.1, hi⟩).2
    · exact hz₀
  · let k : Fin Z.card := e ⟨z, hz⟩
    have hk_lt : (k : ℕ) < n := lt_of_lt_of_le k.2 hZ_card
    refine Finset.mem_image.mpr ⟨⟨k.1, hk_lt⟩, Finset.mem_univ _, ?_⟩
    simp only [q, k.2, ↓reduceDIte]
    change (e.symm (e ⟨z, hz⟩) : α) = z
    simp

/-- On a nonempty compact convex subset $X$ of a finite-dimensional real inner product space,
there exists an interior $\mathrm{CR}$-optimal design of budget $n > 0$. -/
theorem exists_isCROptimal_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) {n : ℕ} (hn : 0 < n) :
    ∃ X_n : Finset E, (X_n : Set E) ⊆ X ∧ X_n.Nonempty ∧ X_n.card ≤ n ∧
      IsCROptimal X n X_n := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
  have : Nonempty X := hX_ne.to_subtype
  have hX_bd : Bornology.IsBounded X := hX_comp.isBounded
  let f : (Fin n → X) → ℝ := fun p ↦ coveringRadius X (Finset.univ.image fun i ↦ (p i : E))
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [Metric.continuousAt_iff']
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let U : Set (Fin n → X) := {q | ∀ i : Fin n, dist (q i : E) (p i : E) < δ}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ i : Fin n, {q : Fin n → X | dist (q i : E) (p i : E) < δ} := by
        ext q
        simp [U]
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      exact isOpen_lt ((continuous_subtype_val.comp (continuous_apply i)).dist continuous_const)
        continuous_const
    have hpU : p ∈ U := fun i ↦ by simpa using hδ
    filter_upwards [hU_open.mem_nhds hpU] with q hq
    let P : Finset E := Finset.univ.image fun i ↦ (p i : E)
    let Q : Finset E := Finset.univ.image fun i ↦ (q i : E)
    have hPQ : ∀ x ∈ X, designPointDist x Q ≤ designPointDist x P + δ := by
      intro x _
      have hneP : P.Nonempty := ⟨(p ⟨0, hn⟩ : E), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      obtain ⟨y, hyP, hy_eq⟩ := P.exists_mem_eq_inf' hneP (fun y ↦ dist x y)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyP
      have hyQ : (q i : E) ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hdist_qp : dist (p i : E) (q i : E) ≤ δ := by
        rw [dist_comm]
        exact (hq i).le
      calc
        designPointDist x Q ≤ dist x (q i : E) := designPointDist_le_dist_of_mem hyQ
        _ ≤ dist x (p i : E) + dist (p i : E) (q i : E) := dist_triangle _ _ _
        _ ≤ dist x (p i : E) + δ := by gcongr
        _ = designPointDist x P + δ := by rw [← hy_eq, ← designPointDist_eq_inf' x hneP]
    have hQP : ∀ x ∈ X, designPointDist x P ≤ designPointDist x Q + δ := by
      intro x _
      have hneQ : Q.Nonempty := ⟨(q ⟨0, hn⟩ : E), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      obtain ⟨y, hyQ, hy_eq⟩ := Q.exists_mem_eq_inf' hneQ (fun y ↦ dist x y)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyQ
      have hdist_pq : dist (q i : E) (p i : E) ≤ δ := (hq i).le
      calc
        designPointDist x P ≤ dist x (p i : E) :=
          designPointDist_le_dist_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        _ ≤ dist x (q i : E) + dist (q i : E) (p i : E) := dist_triangle _ _ _
        _ ≤ dist x (q i : E) + δ := by gcongr
        _ = designPointDist x Q + δ := by rw [← hy_eq, ← designPointDist_eq_inf' x hneQ]
    have h1 : f q - f p ≤ δ := by
      have hle : coveringRadius X Q ≤ coveringRadius X P + δ :=
        (coveringRadius_le_iff hX_ne hX_bd Q).mpr fun x hx ↦
          (hPQ x hx).trans (by linarith [designPointDist_le_coveringRadius hX_bd P hx])
      change coveringRadius X Q - coveringRadius X P ≤ δ
      linarith
    have h2 : f p - f q ≤ δ := by
      have hle : coveringRadius X P ≤ coveringRadius X Q + δ :=
        (coveringRadius_le_iff hX_ne hX_bd P).mpr fun x hx ↦
          (hQP x hx).trans (by linarith [designPointDist_le_coveringRadius hX_bd Q hx])
      change coveringRadius X P - coveringRadius X Q ≤ δ
      linarith
    have habs : |f q - f p| ≤ δ := abs_sub_le_iff.mpr ⟨h1, h2⟩
    simpa [Real.dist_eq] using habs.trans_lt (by dsimp [δ]; linarith)
  obtain ⟨p₀, -, hp₀_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  let X_n : Finset E := Finset.univ.image fun i ↦ (p₀ i : E)
  have hXn_sub : (X_n : Set E) ⊆ X := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact (p₀ i).2
  have hXn_ne : X_n.Nonempty :=
    ⟨(p₀ ⟨0, hn⟩ : E), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hXn_card : X_n.card ≤ n := by
    simpa [X_n] using (Finset.card_image_le (f := fun i : Fin n ↦ (p₀ i : E))
      (s := Finset.univ))
  refine ⟨X_n, hXn_sub, hXn_ne, hXn_card, hXn_ne, hXn_card, fun Y_n hYn_ne hYn_card ↦ ?_⟩
  obtain ⟨Z_n, hZ_sub, hZ_ne, hZ_card, hZ_le⟩ :=
    exists_subset_coveringRadius_le hX_ne hX_comp.isClosed hX_conv hX_bd hYn_ne
  obtain ⟨q, hq_img⟩ := exists_surj_fin_of_card_le hZ_ne (hZ_card.trans hYn_card)
  have hq_mem : ∀ i : Fin n, q i ∈ X := fun i ↦ by
    apply hZ_sub
    rw [← hq_img]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let q' : Fin n → X := fun i ↦ ⟨q i, hq_mem i⟩
  have hq'_img : (Finset.univ.image fun i ↦ (q' i : E)) = Z_n := by
    simpa [q'] using hq_img
  calc
    coveringRadius X X_n = f p₀ := rfl
    _ ≤ f q' := hp₀_min (Set.mem_univ q')
    _ = coveringRadius X Z_n := by simp [f, hq'_img]
    _ ≤ coveringRadius X Y_n := hZ_le

/-- On a compact infinite convex subset $X$ of a finite-dimensional real inner product space,
there exists an interior $\mathrm{CR}$-optimal design of exact cardinality $n$ for every $n > 0$. -/
theorem exists_isCROptimal_card_eq_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} (hX_comp : IsCompact X)
    (hX_inf : X.Infinite) (hX_conv : Convex ℝ X) {n : ℕ} (hn : 0 < n) :
    ∃ X_n : Finset E, (X_n : Set E) ⊆ X ∧ X_n.card = n ∧ IsCROptimal X n X_n := by
  classical
  obtain ⟨X₀, hX₀_sub, hX₀_ne, hX₀_card, hX₀_opt⟩ :=
    exists_isCROptimal_subset hX_comp hX_inf.nonempty hX_conv hn
  have hdiff_inf : (X \ (X₀ : Set E)).Infinite := hX_inf.sdiff X₀.finite_toSet
  obtain ⟨S, hS_sub, hS_card⟩ := hdiff_inf.exists_subset_card_eq (n - X₀.card)
  have hdisj : Disjoint X₀ S := by
    rw [Finset.disjoint_left]
    intro x hx₀ hxS
    exact (hS_sub hxS).2 hx₀
  let X_n : Finset E := X₀ ∪ S
  have hXn_sub : (X_n : Set E) ⊆ X := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx₀ | hxS
    · exact hX₀_sub hx₀
    · exact (hS_sub hxS).1
  have hXn_card : X_n.card = n := by
    rw [Finset.card_union_of_disjoint hdisj, hS_card]
    omega
  have hXn_ne : X_n.Nonempty := Finset.card_pos.mp (hXn_card.symm ▸ hn)
  refine ⟨X_n, hXn_sub, hXn_card, hXn_ne, hXn_card.le, fun Y_n hYn_ne hYn_card ↦ ?_⟩
  exact (coveringRadius_anti_left hX₀_ne Finset.subset_union_left hX_comp.isBounded).trans
    (hX₀_opt.2.2 Y_n hYn_ne hYn_card)

end HilbertProjection

/-! ### One-dimensional `[0, 1]` optimal covering design and Erratum #1 -/

section OneDimensional

open MeasureTheory
open scoped ENNReal

/-- The $n$-point uniform midpoint design on $[0, 1]$, consisting of
$x_j = (2j + 1) / (2n)$ for $j = 0, \dots, n - 1$. -/
noncomputable def oneDimUniformDesign (n : ℕ) : Finset ℝ :=
  (Finset.range n).image fun j : ℕ ↦ (2 * (j : ℝ) + 1) / (2 * (n : ℝ))

/-- Definitional unfolding of `oneDimUniformDesign`. -/
theorem oneDimUniformDesign_def (n : ℕ) :
    oneDimUniformDesign n =
      (Finset.range n).image fun j : ℕ ↦ (2 * (j : ℝ) + 1) / (2 * (n : ℝ)) := by
  rfl

/-- Membership characterization for `oneDimUniformDesign`. -/
@[simp, grind =]
theorem mem_oneDimUniformDesign {n : ℕ} {x : ℝ} :
    x ∈ oneDimUniformDesign n ↔ ∃ j < n, (2 * (j : ℝ) + 1) / (2 * (n : ℝ)) = x := by
  simp [oneDimUniformDesign]

/-- For $n > 0$, `oneDimUniformDesign n` is nonempty. -/
theorem oneDimUniformDesign_nonempty {n : ℕ} (hn : 0 < n) :
    (oneDimUniformDesign n).Nonempty :=
  ⟨1 / (2 * (n : ℝ)), mem_oneDimUniformDesign.mpr ⟨0, hn, by simp⟩⟩

/-- For $n > 0$, `oneDimUniformDesign n` has exact cardinality $n$. -/
theorem oneDimUniformDesign_card {n : ℕ} (hn : 0 < n) :
    (oneDimUniformDesign n).card = n := by
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  rw [oneDimUniformDesign, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ _ j₂ _ heq
  have h1 : 2 * (j₁ : ℝ) + 1 = 2 * (j₂ : ℝ) + 1 :=
    (div_left_inj₀ hn_pos.ne').mp heq
  have h2 : (j₁ : ℝ) = (j₂ : ℝ) := by linarith
  exact Nat.cast_injective h2

/-- For $n > 0$, every point of `oneDimUniformDesign n` lies in $[0, 1]$. -/
theorem oneDimUniformDesign_subset_Icc {n : ℕ} (hn : 0 < n) :
    (oneDimUniformDesign n : Set ℝ) ⊆ Set.Icc 0 1 := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_oneDimUniformDesign.mp (Finset.mem_coe.mp hx)
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
  refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
  linarith

/-- The covering radius of `oneDimUniformDesign n` on $[0, 1]$ equals $1 / (2n)$ for $n > 0$. -/
theorem coveringRadius_oneDimUniformDesign {n : ℕ} (hn : 0 < n) :
    coveringRadius (Set.Icc 0 1) (oneDimUniformDesign n) = 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hne_Icc : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hbd_Icc : Bornology.IsBounded (Set.Icc (0 : ℝ) 1) := Metric.isBounded_Icc 0 1
  have hne_des : (oneDimUniformDesign n).Nonempty := oneDimUniformDesign_nonempty hn
  refine le_antisymm ?_ ?_
  · refine (coveringRadius_le_iff hne_Icc hbd_Icc _).mpr fun x hx ↦ ?_
    let j : ℕ := if x = 1 then n - 1 else Nat.floor ((n : ℝ) * x)
    have hj_lt : j < n := by
      dsimp [j]
      split_ifs with hx1
      · omega
      · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
        exact Nat.floor_lt (mul_nonneg hn_pos.le hx.1) |>.mpr (by nlinarith)
    have hj_lo : (j : ℝ) ≤ (n : ℝ) * x := by
      dsimp [j]
      split_ifs with hx1
      · subst hx1
        have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        linarith
      · exact Nat.floor_le (mul_nonneg hn_pos.le hx.1)
    have hj_hi : (n : ℝ) * x ≤ (j : ℝ) + 1 := by
      dsimp [j]
      split_ifs with hx1
      · subst hx1
        have h1 : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hn]
          simp
        linarith
      · exact (Nat.lt_floor_add_one ((n : ℝ) * x)).le
    have hmem : (2 * (j : ℝ) + 1) / (2 * (n : ℝ)) ∈ oneDimUniformDesign n :=
      mem_oneDimUniformDesign.mpr ⟨j, hj_lt, rfl⟩
    refine (designPointDist_le_dist_of_mem hmem).trans ?_
    rw [Real.dist_eq, abs_le]
    have hdiff : x - (2 * (j : ℝ) + 1) / (2 * (n : ℝ)) =
        (2 * ((n : ℝ) * x - (j : ℝ)) - 1) / (2 * (n : ℝ)) := by
      field_simp
      ring
    rw [hdiff]
    constructor
    · rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) h2n_pos.le
    · exact div_le_div_of_nonneg_right (by linarith) h2n_pos.le
  · refine le_trans ?_ (designPointDist_le_coveringRadius hbd_Icc _ (x := 0) (by norm_num))
    refine (le_designPointDist_iff hne_des).mpr fun y hy ↦ ?_
    obtain ⟨j, _, rfl⟩ := mem_oneDimUniformDesign.mp hy
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) h2n_pos.le

/-- Any nonempty design $Y$ of cardinality at most $n$ covering $[0, 1]$ has covering radius at
least $1 / (2n)$. -/
theorem inv_two_mul_le_coveringRadius_Icc {n : ℕ} (hn : 0 < n) {Y : Finset ℝ}
    (hY_ne : Y.Nonempty) (hY_card : Y.card ≤ n) :
    1 / (2 * (n : ℝ)) ≤ coveringRadius (Set.Icc 0 1) Y := by
  let r : ℝ := coveringRadius (Set.Icc 0 1) Y
  have hr_nonneg : 0 ≤ r := coveringRadius_nonneg _ Y
  have hbd : Bornology.IsBounded (Set.Icc (0 : ℝ) 1) := Metric.isBounded_Icc 0 1
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ designBallsUnion Y r :=
    (isLeast_coveringRadius_covered hne hbd hY_ne).1.2
  have hvol : ENNReal.ofReal 1 ≤ ENNReal.ofReal ((n : ℝ) * (2 * r)) := by
    calc
      ENNReal.ofReal 1 = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
      _ ≤ volume (⋃ y ∈ Y, Metric.closedBall y r) := measure_mono hcov
      _ ≤ ∑ y ∈ Y, volume (Metric.closedBall y r) := measure_biUnion_finset_le Y _
      _ = (Y.card : ENNReal) * ENNReal.ofReal (2 * r) := by
        simp [Real.volume_closedBall]
      _ ≤ (n : ENNReal) * ENNReal.ofReal (2 * r) := by
        gcongr
      _ = ENNReal.ofReal ((n : ℝ) * (2 * r)) := by
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  have h1 : 1 ≤ (n : ℝ) * (2 * r) := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-- For $n > 0$, `oneDimUniformDesign n` is $\mathrm{CR}$-optimal of budget $n$ on $[0, 1]$. -/
theorem isCROptimal_oneDimUniformDesign {n : ℕ} (hn : 0 < n) :
    IsCROptimal (Set.Icc 0 1) n (oneDimUniformDesign n) := by
  refine ⟨oneDimUniformDesign_nonempty hn, (oneDimUniformDesign_card hn).le,
    fun Y hY_ne hY_card ↦ ?_⟩
  rw [coveringRadius_oneDimUniformDesign hn]
  exact inv_two_mul_le_coveringRadius_Icc hn hY_ne hY_card

private lemma sum_eq_of_le_of_sum_eq {α : Type*} (s : Finset α) (f g : α → ℝ≥0∞)
    (hle : ∀ a ∈ s, f a ≤ g a) (hsum : ∑ a ∈ s, f a = ∑ a ∈ s, g a)
    (hfin : ∑ a ∈ s, g a ≠ ⊤) :
    ∀ a ∈ s, f a = g a := by
  classical
  intro a ha
  refine le_antisymm (hle a ha) (le_of_not_gt fun hlt ↦ ?_)
  have hrest_le : ∑ b ∈ s.erase a, f b ≤ ∑ b ∈ s.erase a, g b :=
    Finset.sum_le_sum fun b hb ↦ hle b (Finset.mem_of_mem_erase hb)
  have hrest_ne_top : ∑ b ∈ s.erase a, f b ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin (le_trans hrest_le ?_)
    exact Finset.sum_le_sum_of_subset (Finset.erase_subset a s)
  have hlt_sum : ∑ b ∈ s, f b < ∑ b ∈ s, g b := by
    rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase s g ha]
    exact ENNReal.add_lt_add_of_lt_of_le hrest_ne_top hlt hrest_le
  exact hlt_sum.ne hsum

/-- Uniqueness of the optimal covering design on $[0, 1]$: any nonempty design $Y$ of cardinality at
most $n$ whose covering radius on $[0, 1]$ is at most $1 / (2n)$ must equal
`oneDimUniformDesign n`. -/
theorem oneDimUniformDesign_eq_of_coveringRadius_le {n : ℕ} (hn : 0 < n) {Y : Finset ℝ}
    (hY_ne : Y.Nonempty) (hY_card : Y.card ≤ n)
    (hCR : coveringRadius (Set.Icc 0 1) Y ≤ 1 / (2 * (n : ℝ))) :
    Y = oneDimUniformDesign n := by
  let r : ℝ := 1 / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < r := by positivity
  have h2nr : 2 * (n : ℝ) * r = 1 := by
    dsimp [r]
    field_simp
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ designBallsUnion Y r := by
    have hbd : Bornology.IsBounded (Set.Icc (0 : ℝ) 1) := Metric.isBounded_Icc 0 1
    have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
    exact (isLeast_coveringRadius_covered hne hbd hY_ne).1.2.trans (designBallsUnion_mono hCR)
  have hY_card_eq : Y.card = n := by
    have hvol : ENNReal.ofReal 1 ≤ ENNReal.ofReal ((Y.card : ℝ) * (2 * r)) := by
      calc
        ENNReal.ofReal 1 = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
        _ ≤ volume (⋃ y ∈ Y, Metric.closedBall y r) := measure_mono hcov
        _ ≤ ∑ y ∈ Y, volume (Metric.closedBall y r) := measure_biUnion_finset_le Y _
        _ = (Y.card : ENNReal) * ENNReal.ofReal (2 * r) := by
          simp [Real.volume_closedBall]
        _ = ENNReal.ofReal ((Y.card : ℝ) * (2 * r)) := by
          rw [← ENNReal.ofReal_natCast Y.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg Y.card)]
    have hle : 1 ≤ (Y.card : ℝ) * (2 * r) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
    have hn_le : (n : ℝ) ≤ (Y.card : ℝ) := by
      nlinarith [h2nr]
    have hcard_ge : n ≤ Y.card := by exact_mod_cast hn_le
    omega
  have hsum_balls : ∑ y ∈ Y, volume (Metric.closedBall y r) = volume (Set.Icc (0 : ℝ) 1) := by
    calc
      ∑ y ∈ Y, volume (Metric.closedBall y r) = (Y.card : ENNReal) * ENNReal.ofReal (2 * r) := by
        simp [Real.volume_closedBall]
      _ = (n : ENNReal) * ENNReal.ofReal (2 * r) := by rw [hY_card_eq]
      _ = ENNReal.ofReal ((n : ℝ) * (2 * r)) := by
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      _ = ENNReal.ofReal 1 := by
        congr 1
        linarith [h2nr]
      _ = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
  have hcov_inter : Set.Icc (0 : ℝ) 1 ⊆ ⋃ y ∈ Y, (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_designBallsUnion.mp (hcov hx)
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hx, Metric.mem_closedBall.mpr hxy⟩
  have hsum_inter_ge :
      volume (Set.Icc (0 : ℝ) 1) ≤ ∑ y ∈ Y, volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r) :=
    (measure_mono hcov_inter).trans (measure_biUnion_finset_le Y _)
  have hsum_inter_le :
      ∑ y ∈ Y, volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r) ≤
        ∑ y ∈ Y, volume (Metric.closedBall y r) :=
    Finset.sum_le_sum fun y _ ↦ measure_mono Set.inter_subset_right
  have hsum_inter_eq :
      ∑ y ∈ Y, volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r) =
        ∑ y ∈ Y, volume (Metric.closedBall y r) :=
    le_antisymm hsum_inter_le (by simpa only [hsum_balls] using hsum_inter_ge)
  have hfin_Icc : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp [Real.volume_Icc]
  have hinter_eq : ∀ y ∈ Y,
      volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r) = volume (Metric.closedBall y r) :=
    sum_eq_of_le_of_sum_eq Y _ _ (fun y _ ↦ measure_mono Set.inter_subset_right)
      hsum_inter_eq (hsum_balls ▸ hfin_Icc)
  have hbounds : ∀ y ∈ Y, r ≤ y ∧ y ≤ 1 - r := by
    intro y hy
    have heq := hinter_eq y hy
    rw [Real.closedBall_eq_Icc, Set.Icc_inter_Icc, Real.volume_Icc, Real.volume_Icc] at heq
    have htoReal := congrArg ENNReal.toReal heq
    have h2r_pos : 0 < 2 * r := by positivity
    have h2r_eq : y + r - (y - r) = 2 * r := by ring
    rw [h2r_eq, ENNReal.toReal_ofReal h2r_pos.le, ENNReal.toReal_ofReal'] at htoReal
    have hsub : min 1 (y + r) - max 0 (y - r) = 2 * r := by
      rcases max_choice (min 1 (y + r) - max 0 (y - r)) 0 with hmax | hmax
      · rw [hmax] at htoReal
        exact htoReal
      · rw [hmax] at htoReal
        linarith
    have h1 : min 1 (y + r) ≤ y + r := min_le_right _ _
    have h2 : y - r ≤ max 0 (y - r) := le_max_right _ _
    have hmin_eq : min 1 (y + r) = y + r := by linarith
    have hmax_eq : max 0 (y - r) = y - r := by linarith
    have hy_ub : y + r ≤ 1 := hmin_eq ▸ min_le_left 1 (y + r)
    have hy_lb : 0 ≤ y - r := hmax_eq ▸ le_max_left 0 (y - r)
    exact ⟨by linarith, by linarith⟩
  have hsep : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 2 * r ≤ |y₁ - y₂| := by
    classical
    intro y₁ hy₁ y₂ hy₂ hne
    by_contra hlt
    rw [not_le] at hlt
    wlog hy_le : y₁ ≤ y₂ generalizing y₁ y₂
    · exact this y₂ hy₂ y₁ hy₁ hne.symm (by rwa [abs_sub_comm]) (le_of_not_ge hy_le)
    have hy_lt : y₁ < y₂ := lt_of_le_of_ne hy_le hne
    have hlt' : y₂ - r < y₁ + r := by
      rw [abs_of_neg (sub_neg.mpr hy_lt), neg_sub] at hlt
      linarith
    have hinter_ball : Metric.closedBall y₁ r ∩ Metric.closedBall y₂ r =
        Set.Icc (y₂ - r) (y₁ + r) := by
      rw [Real.closedBall_eq_Icc, Real.closedBall_eq_Icc, Set.Icc_inter_Icc,
        max_eq_right (by linarith), min_eq_left (by linarith)]
    have hinter_pos : 0 < volume (Metric.closedBall y₁ r ∩ Metric.closedBall y₂ r) := by
      rw [hinter_ball, Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    let S : Finset ℝ := (Y.erase y₁).erase y₂
    have hcov_split :
        Set.Icc (0 : ℝ) 1 ⊆
          (Metric.closedBall y₁ r ∪ Metric.closedBall y₂ r) ∪
            ⋃ y ∈ S, Metric.closedBall y r := by
      intro x hx
      obtain ⟨y, hyY, hxy⟩ := mem_designBallsUnion.mp (hcov hx)
      have hball : x ∈ Metric.closedBall y r := Metric.mem_closedBall.mpr hxy
      by_cases h1 : y = y₁
      · exact Set.mem_union_left _ (Set.mem_union_left _ (h1 ▸ hball))
      · by_cases h2 : y = y₂
        · exact Set.mem_union_left _ (Set.mem_union_right _ (h2 ▸ hball))
        · refine Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨y, ?_, hball⟩)
          exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hyY⟩⟩
    have hvol_le :
        volume (Set.Icc (0 : ℝ) 1) + volume (Metric.closedBall y₁ r ∩ Metric.closedBall y₂ r) ≤
          volume (Set.Icc (0 : ℝ) 1) := by
      have h1 : volume (Set.Icc (0 : ℝ) 1) ≤
          volume (Metric.closedBall y₁ r ∪ Metric.closedBall y₂ r) +
            ∑ y ∈ S, volume (Metric.closedBall y r) := by
        calc
          volume (Set.Icc (0 : ℝ) 1)
              ≤ volume ((Metric.closedBall y₁ r ∪ Metric.closedBall y₂ r) ∪
                  ⋃ y ∈ S, Metric.closedBall y r) := measure_mono hcov_split
          _ ≤ volume (Metric.closedBall y₁ r ∪ Metric.closedBall y₂ r) +
                volume (⋃ y ∈ S, Metric.closedBall y r) := measure_union_le _ _
          _ ≤ volume (Metric.closedBall y₁ r ∪ Metric.closedBall y₂ r) +
                ∑ y ∈ S, volume (Metric.closedBall y r) := by
            gcongr
            exact measure_biUnion_finset_le S _
      have hy₂_erase : y₂ ∈ Y.erase y₁ := Finset.mem_erase.mpr ⟨hne.symm, hy₂⟩
      have hsum_split :
          volume (Metric.closedBall y₁ r) + volume (Metric.closedBall y₂ r) +
              ∑ y ∈ S, volume (Metric.closedBall y r) =
            ∑ y ∈ Y, volume (Metric.closedBall y r) := by
        rw [add_assoc]
        have hstep1 := Finset.add_sum_erase (Y.erase y₁)
          (fun y ↦ volume (Metric.closedBall y r)) hy₂_erase
        have hstep2 := Finset.add_sum_erase Y (fun y ↦ volume (Metric.closedBall y r)) hy₁
        change volume (Metric.closedBall y₁ r) + (volume (Metric.closedBall y₂ r) +
            ∑ y ∈ (Y.erase y₁).erase y₂, volume (Metric.closedBall y r)) =
          ∑ y ∈ Y, volume (Metric.closedBall y r)
        rw [hstep1, hstep2]
      calc
        volume (Set.Icc (0 : ℝ) 1) + volume (Metric.closedBall y₁ r ∩ Metric.closedBall y₂ r)
            ≤ (volume (Metric.closedBall y₁ r ∪ Metric.closedBall y₂ r) +
                ∑ y ∈ S, volume (Metric.closedBall y r)) +
                volume (Metric.closedBall y₁ r ∩ Metric.closedBall y₂ r) := by
          gcongr
        _ = (volume (Metric.closedBall y₁ r ∪ Metric.closedBall y₂ r) +
              volume (Metric.closedBall y₁ r ∩ Metric.closedBall y₂ r)) +
              ∑ y ∈ S, volume (Metric.closedBall y r) := by ac_rfl
        _ = volume (Metric.closedBall y₁ r) + volume (Metric.closedBall y₂ r) +
              ∑ y ∈ S, volume (Metric.closedBall y r) := by
          rw [measure_union_add_inter _ measurableSet_closedBall]
        _ = volume (Set.Icc (0 : ℝ) 1) := hsum_split.trans hsum_balls
    have hinter_zero : volume (Metric.closedBall y₁ r ∩ Metric.closedBall y₂ r) = 0 := by
      have hvol_le' :
          volume (Set.Icc (0 : ℝ) 1) + volume (Metric.closedBall y₁ r ∩ Metric.closedBall y₂ r) ≤
            volume (Set.Icc (0 : ℝ) 1) + 0 := by
        simpa only [add_zero] using hvol_le
      have hle_zero := (ENNReal.add_le_add_iff_left hfin_Icc).mp hvol_le'
      exact le_antisymm hle_zero bot_le
    exact hinter_pos.ne' hinter_zero
  let e : Fin n ↪o ℝ := Y.orderEmbOfFin hY_card_eq
  have hstep : ∀ (j : ℕ) (hj : j + 1 < n),
      e ⟨j, Nat.lt_of_succ_lt hj⟩ + 2 * r ≤ e ⟨j + 1, hj⟩ := by
    intro j hj
    have hlt : e ⟨j, Nat.lt_of_succ_lt hj⟩ < e ⟨j + 1, hj⟩ := e.strictMono (by simp)
    have hgap := hsep _ (Y.orderEmbOfFin_mem hY_card_eq _) _ (Y.orderEmbOfFin_mem hY_card_eq _)
      hlt.ne
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgap
    linarith
  have hlower : ∀ (j : ℕ) (hj : j < n), (2 * (j : ℝ) + 1) * r ≤ e ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro hj
      simpa using (hbounds _ (Y.orderEmbOfFin_mem hY_card_eq ⟨0, hj⟩)).1
    | succ j ih =>
      intro hj
      have hj0 := ih (Nat.lt_of_succ_lt hj)
      have hs := hstep j hj
      push_cast
      linarith
  have hupper : ∀ (k : ℕ) (hk : k < n),
      e ⟨n - 1 - k, by omega⟩ ≤ 1 - (2 * (k : ℝ) + 1) * r := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa using (hbounds _ (Y.orderEmbOfFin_mem hY_card_eq ⟨n - 1 - 0, by omega⟩)).2
    | succ k ih =>
      intro hk
      have hk0 := ih (Nat.lt_of_succ_lt hk)
      have hidx : n - 1 - (k + 1) + 1 = n - 1 - k := by omega
      have hs := hstep (n - 1 - (k + 1)) (by omega)
      have heq_idx : (⟨n - 1 - (k + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - k, by omega⟩ :=
        Fin.ext hidx
      rw [heq_idx] at hs
      push_cast
      linarith
  have he_eq : ∀ j : Fin n, e j = (2 * (j.1 : ℝ) + 1) / (2 * (n : ℝ)) := by
    intro j
    have hlo : (2 * (j.1 : ℝ) + 1) * r ≤ e j := hlower j.1 j.2
    have hhi_raw := hupper (n - 1 - j.1) (by omega)
    have hj_idx : (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin n) = j := by
      ext
      dsimp
      omega
    rw [hj_idx] at hhi_raw
    have hcast : ((n - 1 - j.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (j.1 : ℝ) := by
      have hj_le_n1 : j.1 ≤ n - 1 := Nat.le_sub_one_of_lt j.2
      rw [Nat.cast_sub hj_le_n1, Nat.cast_sub hn, Nat.cast_one]
    rw [hcast] at hhi_raw
    have hhi_eq : 1 - (2 * ((n : ℝ) - 1 - (j.1 : ℝ)) + 1) * r = (2 * (j.1 : ℝ) + 1) * r := by
      dsimp [r]
      field_simp
      ring
    have heq_r : e j = (2 * (j.1 : ℝ) + 1) * r := le_antisymm (hhi_eq ▸ hhi_raw) hlo
    rw [heq_r]
    dsimp [r]
    ring
  rw [← Finset.image_orderEmbOfFin_univ Y hY_card_eq]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_oneDimUniformDesign]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.1, j.2, (he_eq j).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, he_eq ⟨j, hj⟩⟩

/-- The $n$-point design $x_j^* = (2j - 1) / (2n - 1)$ ($j = 1, \dots, n$) stated in the source
article for $[0, 1]$, translated to $0$-based indexing. -/
noncomputable def paperClaimedOneDimDesign (n : ℕ) : Finset ℝ :=
  (Finset.range n).image fun j : ℕ ↦ (2 * (j : ℝ) + 1) / (2 * (n : ℝ) - 1)

/-- Definitional unfolding of `paperClaimedOneDimDesign`. -/
theorem paperClaimedOneDimDesign_def (n : ℕ) :
    paperClaimedOneDimDesign n =
      (Finset.range n).image fun j : ℕ ↦ (2 * (j : ℝ) + 1) / (2 * (n : ℝ) - 1) := by
  rfl

/-- Membership characterization for `paperClaimedOneDimDesign`. -/
@[simp, grind =]
theorem mem_paperClaimedOneDimDesign {n : ℕ} {x : ℝ} :
    x ∈ paperClaimedOneDimDesign n ↔ ∃ j < n, (2 * (j : ℝ) + 1) / (2 * (n : ℝ) - 1) = x := by
  simp [paperClaimedOneDimDesign]

/-- For $n > 0$, `paperClaimedOneDimDesign n` is nonempty. -/
theorem paperClaimedOneDimDesign_nonempty {n : ℕ} (hn : 0 < n) :
    (paperClaimedOneDimDesign n).Nonempty :=
  ⟨1 / (2 * (n : ℝ) - 1), mem_paperClaimedOneDimDesign.mpr ⟨0, hn, by simp⟩⟩

/-- Exact covering radius of `paperClaimedOneDimDesign n` on $[0, 1]$: for every $n > 0$, it
equals $1 / (2n - 1)$. -/
theorem coveringRadius_paperClaimedOneDimDesign {n : ℕ} (hn : 0 < n) :
    coveringRadius (Set.Icc 0 1) (paperClaimedOneDimDesign n) = 1 / (2 * (n : ℝ) - 1) := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hne_Icc : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hbd_Icc : Bornology.IsBounded (Set.Icc (0 : ℝ) 1) := Metric.isBounded_Icc 0 1
  have hne_des : (paperClaimedOneDimDesign n).Nonempty := paperClaimedOneDimDesign_nonempty hn
  refine le_antisymm ?_ ?_
  · refine (coveringRadius_le_iff hne_Icc hbd_Icc _).mpr fun x hx ↦ ?_
    let k : ℕ := Nat.floor (((2 * (n : ℝ) - 1) * x) / 2)
    let j : ℕ := min (n - 1) k
    have hj_lt : j < n := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn zero_lt_one)
    have hscaled_nonneg : 0 ≤ ((2 * (n : ℝ) - 1) * x) / 2 := by positivity [hx.1]
    have hj_lo : 2 * (j : ℝ) ≤ (2 * (n : ℝ) - 1) * x := by
      have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast min_le_right (n - 1) k
      have hk_le : (k : ℝ) ≤ ((2 * (n : ℝ) - 1) * x) / 2 := Nat.floor_le hscaled_nonneg
      linarith
    have hj_hi : (2 * (n : ℝ) - 1) * x ≤ 2 * (j : ℝ) + 2 := by
      rcases le_or_gt (n - 1) k with hmin | hmin
      · have hj_eq : j = n - 1 := min_eq_left hmin
        have hcast : (j : ℝ) = (n : ℝ) - 1 := by
          rw [hj_eq, Nat.cast_sub hn, Nat.cast_one]
        have hmul : (2 * (n : ℝ) - 1) * x ≤ 2 * (n : ℝ) - 1 :=
          mul_le_of_le_one_right hden_pos.le hx.2
        linarith
      · have hj_eq : j = k := min_eq_right hmin.le
        have hlt_floor := Nat.lt_floor_add_one (((2 * (n : ℝ) - 1) * x) / 2)
        change ((2 * (n : ℝ) - 1) * x) / 2 < (k : ℝ) + 1 at hlt_floor
        rw [← hj_eq] at hlt_floor
        linarith
    have hmem : (2 * (j : ℝ) + 1) / (2 * (n : ℝ) - 1) ∈ paperClaimedOneDimDesign n :=
      mem_paperClaimedOneDimDesign.mpr ⟨j, hj_lt, rfl⟩
    refine (designPointDist_le_dist_of_mem hmem).trans ?_
    rw [Real.dist_eq, abs_le]
    have hdiff : x - (2 * (j : ℝ) + 1) / (2 * (n : ℝ) - 1) =
        ((2 * (n : ℝ) - 1) * x - (2 * (j : ℝ) + 1)) / (2 * (n : ℝ) - 1) := by
      field_simp
    rw [hdiff]
    constructor
    · rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    · exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  · refine le_trans ?_ (designPointDist_le_coveringRadius hbd_Icc _ (x := 0) (by norm_num))
    refine (le_designPointDist_iff hne_des).mpr fun y hy ↦ ?_
    obtain ⟨j, _, rfl⟩ := mem_paperClaimedOneDimDesign.mp hy
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) hden_pos.le

/-- For every $n > 0$, `paperClaimedOneDimDesign n` is not $\mathrm{CR}$-optimal on $[0, 1]$. -/
theorem not_isCROptimal_paperClaimedOneDimDesign {n : ℕ} (hn : 0 < n) :
    ¬ IsCROptimal (Set.Icc 0 1) n (paperClaimedOneDimDesign n) := by
  intro hopt
  have hle := hopt.2.2 (oneDimUniformDesign n) (oneDimUniformDesign_nonempty hn)
    (oneDimUniformDesign_card hn).le
  rw [coveringRadius_paperClaimedOneDimDesign hn, coveringRadius_oneDimUniformDesign hn] at hle
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hden2 : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have hlt : 1 / (2 * (n : ℝ)) < 1 / (2 * (n : ℝ) - 1) :=
    one_div_lt_one_div_of_lt hden1 (by linarith)
  linarith

/-- Concrete $n = 1$ disproof of the source paper's claimed $[0, 1]$ optimal design formula. -/
theorem not_isCROptimal_paperClaimedOneDimDesign_one :
    ¬ IsCROptimal (Set.Icc 0 1) 1 (paperClaimedOneDimDesign 1) :=
  not_isCROptimal_paperClaimedOneDimDesign Nat.zero_lt_one

/-- Concrete $n = 2$ disproof of the source paper's claimed $[0, 1]$ optimal design formula. -/
theorem not_isCROptimal_paperClaimedOneDimDesign_two :
    ¬ IsCROptimal (Set.Icc 0 1) 2 (paperClaimedOneDimDesign 2) :=
  not_isCROptimal_paperClaimedOneDimDesign (by omega)

/-- Non-vacuity witness on $[0, 1]$: `oneDimUniformDesign 3` is a genuine $3$-point
$\mathrm{CR}$-optimal interior design on $[0, 1]$. -/
theorem exists_isCROptimal_nondegenerate :
    ∃ X_n : Finset ℝ, (X_n : Set ℝ) ⊆ Set.Icc 0 1 ∧ X_n.card = 3 ∧
      IsCROptimal (Set.Icc 0 1) 3 X_n :=
  ⟨oneDimUniformDesign 3, oneDimUniformDesign_subset_Icc (by omega),
    oneDimUniformDesign_card (by omega), isCROptimal_oneDimUniformDesign (by omega)⟩

end OneDimensional

end Papers.arxiv_2211_02312

end
