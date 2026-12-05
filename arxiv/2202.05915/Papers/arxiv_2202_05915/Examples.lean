module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Thompson, Davin Hemmila, "Collapsing
   Maps and Quasi-Isometries", arXiv:2202.05915, https://arxiv.org/abs/2202.05915. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05915.QuasiIsometry

import Mathlib.Tactic

/-!
# Concrete Collapsing Space Examples on Euclidean and $(b, c)$-Metric Spaces

This module constructs genuine `MetricCollapsingSpace` and `CollapsingSpace` instances for the
positive examples in Thompson and Hemmila, *Collapsing Maps and Quasi-Isometries*
(`arXiv:2202.05915`), instantiating Theorem 1, Theorem 2, and Corollary 2.1 on each:

1. **Closed unit ball in $\mathbb{R}^n$ (Examples 1.2, 1.3, 1.4, and 1.6)**:
   - `unitBallCollapsingSpace`: collapses $S = \overline{B}(0, 1) \subseteq \mathbb{R}^n$ onto
     $T = \{0\}$ with fiber bound $f = 1$, path Lipschitz constant $L = 0$, and radial
     closest-point projection $x \mapsto x / \max(1, \|x\|)$.
   - `isSemimetric_unitBall_collapsedDist`, `exists_isSurjDistQuasiIsometry_unitBall`,
     `isSurjDistQuasiIsometry_unitBall_one_two`, and `exists_isBCMetric_unitBall`: instantiations
     of Theorem 1, Theorem 2 (including the sharp $(1, 2)$ constants), and Corollary 2.1.
   - `not_unitBall_quasiIsometry_C_one`: shows that on $\overline{B}(0, 1) \subseteq
     \mathbb{R}^{n+1}$, collapsing $S$ to a point collapses points at Euclidean distance $2$, so
     $C = 1$ fails (and $C = 2$ is sharp) for the $(1, C)$-quasi-isometry lower bound.
   - `unitBall_geodesic_sub_not_triangle`: verifies the explicit numerical example in Example 1.3
     for $a = (-1.1, 0)$, $b = (1.1, 0)$, and $c = (1.1, 10)$ in $\mathbb{R}^2$.
2. **Closed horizontal strip collapsing onto $y = \cos(2x)$ in $\mathbb{R}^2$ (Example 1.7)**:
   - `cosineStripCollapsingSpace`: collapses $S = \{(x, y) \in \mathbb{R}^2 : -2 \le y \le 2\}$
     onto the graph $T = \{(x, y) \in \mathbb{R}^2 : y = \cos(2x)\}$ along vertical fibers with
     fiber bound $f = 3$ and intrinsic path Lipschitz constant $L = \sqrt{17}$ (proved via
     `TauCeti.intrinsicEDist` and `eVariationOn`).
   - `isSemimetric_cosineStrip_collapsedDist`, `exists_isSurjDistQuasiIsometry_cosineStrip`, and
     `exists_isBCMetric_cosineStrip`: instantiations of Theorem 1, Theorem 2, and Corollary 2.1.
3. **Unbounded fibering and non-metric $(b, c)$-metric realizations (Example 1.6 & Section 2)**:
   - `unbounded_vertical_fibers_parabola_line`: vertical fibering between $y = x^2$ and $y = x$
     in $\mathbb{R}^2$ has unbounded fiber lengths (Example 1.6).
   - `sqDistCollapsingSpace`: a `CollapsingSpace ℝ BMetric.sqDist` on the genuine $2$-metric
     space $(\mathbb{R}, \mathrm{sqDist})$, instantiating `exists_isBMetric_collapsedDist_of_zero`.
   - `jumpStepDist` and `jumpStepCollapsingSpace`: a genuine $(1, 1)$-metric (not a $1$-metric)
     collapsing $[-1, 1]$ onto $\{0\}$ with nontrivial fiber bound $f = 1$, instantiating
     Theorem 2 and Corollary 2.1.

## Main declarations

- `unitBallCollapsingSpace`, `isSemimetric_unitBall_collapsedDist`,
  `exists_isSurjDistQuasiIsometry_unitBall`, `isSurjDistQuasiIsometry_unitBall_one_two`,
  `exists_isBCMetric_unitBall`.
- `not_unitBall_quasiIsometry_C_one`, `unitBall_geodesic_sub_not_triangle`.
- `cosineStripCollapsingSpace`, `isSemimetric_cosineStrip_collapsedDist`,
  `exists_isSurjDistQuasiIsometry_cosineStrip`, `exists_isBCMetric_cosineStrip`.
- `unbounded_vertical_fibers_parabola_line`, `sqDistCollapsingSpace`,
  `jumpStepDist`, `isBCMetric_jumpStepDist`, `jumpStepCollapsingSpace`.
-/

public section

open Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2202_05915

/-! ### Example 1.2 & Example 1.3: Collapsing the Closed Unit Ball in $\mathbb{R}^n$ -/

section UnitBallExample

private noncomputable def unitBallProj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  if hx : ‖x‖ ≤ 1 then
    ⟨x, mem_closedBall_zero_iff.mpr hx⟩
  else
    ⟨‖x‖⁻¹ • x, by
      have hxpos : 0 < ‖x‖ := lt_trans zero_lt_one (not_le.mp hx)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']⟩

private lemma dist_unitBallProj (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    dist x (unitBallProj n x).1 =
      Metric.infDist x (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  by_cases hx : ‖x‖ ≤ 1
  · have hproj : (unitBallProj n x).1 = x := by
      dsimp only [unitBallProj]
      split_ifs
      rfl
    rw [hproj, dist_self]
    exact (Metric.infDist_zero_of_mem (mem_closedBall_zero_iff.mpr hx)).symm
  · have hx1 : 1 < ‖x‖ := not_le.mp hx
    have hxpos : 0 < ‖x‖ := zero_lt_one.trans hx1
    have hproj : (unitBallProj n x).1 = ‖x‖⁻¹ • x := by
      dsimp only [unitBallProj]
      split_ifs
      rfl
    have hdist : dist x (unitBallProj n x).1 = ‖x‖ - 1 := by
      rw [hproj]
      have hsub : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
      have h1 : 0 ≤ 1 - ‖x‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hx1.le)
      calc
        dist x (‖x‖⁻¹ • x) = ‖x - ‖x‖⁻¹ • x‖ := dist_eq_norm x _
        _ = ‖(1 - ‖x‖⁻¹) • x‖ := by rw [hsub]
        _ = ‖1 - ‖x‖⁻¹‖ * ‖x‖ := norm_smul _ _
        _ = (1 - ‖x‖⁻¹) * ‖x‖ := by rw [Real.norm_of_nonneg h1]
        _ = ‖x‖ - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hxpos.ne']
    rw [hdist]
    refine le_antisymm ?_ ?_
    · exact (Metric.le_infDist hne).mpr fun s hs ↦ by
        have hs1 : ‖s‖ ≤ 1 := mem_closedBall_zero_iff.mp hs
        have htri : ‖x‖ ≤ dist x s + ‖s‖ := by
          calc
            ‖x‖ = ‖(x - s) + s‖ := by abel_nf
            _ ≤ ‖x - s‖ + ‖s‖ := norm_add_le _ _
            _ = dist x s + ‖s‖ := by rw [dist_eq_norm]
        linarith
    · exact (Metric.infDist_le_dist_of_mem (unitBallProj n x).2).trans_eq hdist

/-- **Examples 1.2, 1.3, 1.4, and 1.6**: collapsing the closed unit ball
$S = \overline{B}(0, 1) \subseteq \mathbb{R}^n$ onto $T = \{0\}$ defines a canonical
`MetricCollapsingSpace` with fiber bound $f = 1$ and path Lipschitz constant $L = 0$. -/
noncomputable def unitBallCollapsingSpace (n : ℕ) :
    MetricCollapsingSpace (EuclideanSpace ℝ (Fin n)) where
  collapseSet := Metric.closedBall 0 1
  collapseSet_nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  collapseSet_isClosed := Metric.isClosed_closedBall
  retractSet := {0}
  retractSet_subset := Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self zero_le_one)
  retract := fun _ ↦ ⟨0, rfl⟩
  retract_self := fun t ↦ Subtype.ext t.2.symm
  projS := unitBallProj n
  dist_projS := dist_unitBallProj n
  unique_closest_fiber := fun _ _ _ ↦ rfl
  fiberBound := 1
  fiberBound_nonneg := zero_le_one
  dist_retract_le := fun s ↦ by
    simpa [dist_zero_right] using mem_closedBall_zero_iff.mp s.2
  pathLipschitz := 0
  pathLipschitz_nonneg := le_rfl
  intrinsicEDist_le := fun u v ↦ by
    have huv : u = v := Subtype.ext (u.2.trans v.2.symm)
    subst huv
    simp [TauCeti.intrinsicEDist_self]

/-- Points in the closed unit ball $\overline{B}(0, 1) \subseteq \mathbb{R}^n$ are identified by
the collapsing map of `unitBallCollapsingSpace n`. -/
theorem collapsingMap_unitBall_eq_of_mem_closedBall {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1) :
    (unitBallCollapsingSpace n).toCollapsingSpace.collapsingMap x =
      (unitBallCollapsingSpace n).toCollapsingSpace.collapsingMap y :=
  Quotient.sound (Or.inr ⟨hx, hy, rfl⟩)

/-- **Theorem 1** instantiated on `unitBallCollapsingSpace n`. -/
theorem isSemimetric_unitBall_collapsedDist (n : ℕ) :
    Metric.IsSemimetric
      ((unitBallCollapsingSpace n).toCollapsingSpace.collapsedDist isBCMetric_dist.isSemimetric) :=
  (unitBallCollapsingSpace n).toCollapsingSpace.isSemimetric_collapsedDist
    isBCMetric_dist.isSemimetric

/-- **Theorem 2** instantiated on `unitBallCollapsingSpace n`. -/
theorem exists_isSurjDistQuasiIsometry_unitBall (n : ℕ) :
    ∃ K C₀ : ℝ,
      IsSurjDistQuasiIsometry K C₀ dist
        ((unitBallCollapsingSpace n).toCollapsingSpace.collapsedDist isBCMetric_dist.isSemimetric)
        (unitBallCollapsingSpace n).toCollapsingSpace.collapsingMap :=
  (unitBallCollapsingSpace n).toCollapsingSpace.exists_isSurjDistQuasiIsometry_collapsingMap
    isBCMetric_dist

/-- **Sharp $(1, 2)$ quasi-isometry constants for `unitBallCollapsingSpace n` (Example 1.3)**:
collapsing $\overline{B}(0, 1) \subseteq \mathbb{R}^n$ to a point yields a surjective
$(1, 2)$-quasi-isometry (whereas $C = 1$ fails for $n \ge 1$). -/
theorem isSurjDistQuasiIsometry_unitBall_one_two (n : ℕ) :
    IsSurjDistQuasiIsometry 1 2 dist
      ((unitBallCollapsingSpace n).toCollapsingSpace.collapsedDist isBCMetric_dist.isSemimetric)
      (unitBallCollapsingSpace n).toCollapsingSpace.collapsingMap := by
  let C := (unitBallCollapsingSpace n).toCollapsingSpace
  refine ⟨⟨le_rfl, by norm_num, fun x y ↦ ?_⟩, C.surjective_collapsingMap⟩
  rw [inv_one, one_mul]
  by_cases hvic : dist x y ≤ C.distToSet x + C.distToSet y
  · rw [C.collapsedDist_eq_of_le isBCMetric_dist.isSemimetric hvic]
    exact ⟨by linarith, by linarith⟩
  · push Not at hvic
    rw [C.collapsedDist_eq_of_lt isBCMetric_dist.isSemimetric hvic]
    have hrep_eq : C.rep x = C.rep y := Subtype.ext ((C.rep x).2.trans (C.rep y).2.symm)
    have hpath0 : C.pathDist (C.rep x) (C.rep y) = 0 := by
      rw [hrep_eq]
      exact C.isSemimetric_pathDist.self _
    have hx_proj : (C.projS x).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      (C.projS x).2
    have hy_proj : (C.projS y).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      (C.projS y).2
    have hproj_dist : dist (C.projS x).1 (C.projS y).1 ≤ 2 := by
      calc
        dist (C.projS x).1 (C.projS y).1 ≤ dist (C.projS x).1 0 + dist 0 (C.projS y).1 :=
            dist_triangle _ _ _
        _ = dist (C.projS x).1 0 + dist (C.projS y).1 0 := by rw [dist_comm 0 (C.projS y).1]
        _ ≤ 1 + 1 := add_le_add (Metric.mem_closedBall.mp hx_proj)
            (Metric.mem_closedBall.mp hy_proj)
        _ = 2 := by norm_num
    have htri : dist x y ≤ C.distToSet x + C.distToSet y + 2 := by
      have h1 : dist x y ≤ dist x (C.projS x).1 + dist (C.projS x).1 y := dist_triangle _ _ _
      have h2 : dist (C.projS x).1 y ≤ dist (C.projS x).1 (C.projS y).1 + dist (C.projS y).1 y :=
        dist_triangle _ _ _
      have hdx : dist x (C.projS x).1 = C.distToSet x := C.dist_projS x
      have hdy : dist (C.projS y).1 y = C.distToSet y := by
        rw [dist_comm]
        exact C.dist_projS y
      linarith
    rw [hpath0, zero_add]
    exact ⟨by linarith, by linarith⟩

/-- **Corollary 2.1** instantiated on `unitBallCollapsingSpace n`. -/
theorem exists_isBCMetric_unitBall (n : ℕ) :
    ∃ b' c' : ℝ,
      IsBCMetric b' c'
        ((unitBallCollapsingSpace n).toCollapsingSpace.collapsedDist
          isBCMetric_dist.isSemimetric) :=
  (unitBallCollapsingSpace n).toCollapsingSpace.exists_isBCMetric_collapsedDist isBCMetric_dist

/-- **Sharpness of additive constant in Example 1.3**: for the unit ball
$\overline{B}(0, 1) \subseteq \mathbb{R}^{n+1}$ (of diameter $2$), the antipodal boundary points
$e_0$ and $-e_0$ lie in $\overline{B}(0, 1)$ at Euclidean distance $2$, so collapsing
$\overline{B}(0, 1)$ to a point maps both to the same class at collapsed distance $0$; thus $C = 1$
fails for the $(1, C)$-quasi-isometry lower bound. -/
theorem not_unitBall_quasiIsometry_C_one (n : ℕ) :
    let M := unitBallCollapsingSpace (n + 1)
    ¬ IsDistQuasiIsometricEmbedding 1 1 dist
      (M.toCollapsingSpace.collapsedDist isBCMetric_dist.isSemimetric)
      M.toCollapsingSpace.collapsingMap := by
  intro M hqi
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let x : EuclideanSpace ℝ (Fin (n + 1)) := -e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hx_mem : x ∈ M.toCollapsingSpace.collapseSet := by
    change x ∈ Metric.closedBall 0 1
    rw [mem_closedBall_zero_iff, norm_neg, he₀_norm]
  have hy_mem : e₀ ∈ M.toCollapsingSpace.collapseSet := by
    change e₀ ∈ Metric.closedBall 0 1
    rw [mem_closedBall_zero_iff, he₀_norm]
  have hrel : collapsingRel M.toCollapsingSpace.retract x e₀ :=
    Or.inr ⟨hx_mem, hy_mem, rfl⟩
  have hmap : M.toCollapsingSpace.collapsingMap x = M.toCollapsingSpace.collapsingMap e₀ :=
    Quotient.sound hrel
  have hcd0 :
      M.toCollapsingSpace.collapsedDist isBCMetric_dist.isSemimetric
        (M.toCollapsingSpace.collapsingMap x) (M.toCollapsingSpace.collapsingMap e₀) = 0 := by
    rw [hmap]
    exact (M.toCollapsingSpace.isSemimetric_collapsedDist isBCMetric_dist.isSemimetric).self _
  have hdist : dist x e₀ = 2 := by
    have hsub : x - e₀ = (-2 : ℝ) • e₀ := by
      dsimp only [x]
      module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, he₀_norm]
    norm_num
  have hlo := (hqi.2.2 x e₀).1
  rw [hdist, hcd0, inv_one, one_mul] at hlo
  linarith

/-- **Numerical verification for Example 1.3**: for $a = (-1.1, 0)$, $b = (1.1, 0)$, and
$c = (1.1, 10)$ in $\mathbb{R}^2$, subtracting the chord length inside the closed unit disk
($2$ on $[a, b]$, $0$ on $[b, c]$ and $[a, c]$) gives $\sigma([a], [b]) = 0.2$,
$\sigma([b], [c]) = 10$, and $\sigma([a], [c]) = \sqrt{2.2^2 + 10^2}$, which violates the
ordinary triangle inequality ($\sigma([a], [b]) + \sigma([b], [c]) < \sigma([a], [c])$) while
satisfying the $2$-metric inequality
$\sigma([a], [c]) \le 2(\sigma([a], [b]) + \sigma([b], [c]))$. -/
theorem unitBall_geodesic_sub_not_triangle :
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(11 / 10), 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![11 / 10, 0]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![11 / 10, 10]
    let σ_ab : ℝ := dist a b - 2
    let σ_bc : ℝ := dist b c
    let σ_ac : ℝ := dist a c
    σ_ab = 1 / 5 ∧ σ_bc = 10 ∧ σ_ab + σ_bc < σ_ac ∧ σ_ac ≤ 2 * (σ_ab + σ_bc) := by
  intro a b c σ_ab σ_bc σ_ac
  have hab : dist a b = 11 / 5 := by
    have hsq : dist a b ^ 2 = (11 / 5) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (-(11 / 10 : ℝ)) (11 / 10) ^ 2 + dist (0 : ℝ) 0 ^ 2 = (11 / 5) ^ 2
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.dist_eq]
      norm_num
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by norm_num)] at h1
  have hbc : dist b c = 10 := by
    have hsq : dist b c ^ 2 = 10 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (11 / 10 : ℝ) (11 / 10) ^ 2 + dist (0 : ℝ) 10 ^ 2 = 10 ^ 2
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.dist_eq]
      norm_num
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by norm_num)] at h1
  have hac_sq : dist a c ^ 2 = 2621 / 25 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    change dist (-(11 / 10 : ℝ)) (11 / 10) ^ 2 + dist (0 : ℝ) 10 ^ 2 = 2621 / 25
    simp only [Real.dist_eq]
    norm_num
  have hσ_ab : σ_ab = 1 / 5 := by
    dsimp only [σ_ab]
    linarith
  have hσ_bc : σ_bc = 10 := hbc
  refine ⟨hσ_ab, hσ_bc, ?_, ?_⟩
  · have hlt_sq : (σ_ab + σ_bc) ^ 2 < σ_ac ^ 2 := by
      dsimp only [σ_ac]
      rw [hac_sq, hσ_ab, hσ_bc]
      norm_num
    have hnn : 0 ≤ σ_ab + σ_bc := by linarith
    nlinarith [dist_nonneg (x := a) (y := c)]
  · have hle_sq : σ_ac ^ 2 ≤ (2 * (σ_ab + σ_bc)) ^ 2 := by
      dsimp only [σ_ac]
      rw [hac_sq, hσ_ab, hσ_bc]
      norm_num
    have hnn : 0 ≤ 2 * (σ_ab + σ_bc) := by linarith
    nlinarith [dist_nonneg (x := a) (y := c)]

end UnitBallExample

/-! ### Example 1.7: Collapsing a Horizontal Strip onto $y = \cos(2x)$ in $\mathbb{R}^2$ -/

section CosineStripExample

private def cosineStripSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | -2 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 2}

private def cosineStripRetractSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p.ofLp 1 = Real.cos (2 * p.ofLp 0)}

private lemma isClosed_cosineStripSet : IsClosed cosineStripSet := by
  have hcoord : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  exact (isClosed_le continuous_const hcoord).inter (isClosed_le hcoord continuous_const)

private lemma cosineStripRetractSet_subset : cosineStripRetractSet ⊆ cosineStripSet := by
  intro p hp
  change p.ofLp 1 = Real.cos (2 * p.ofLp 0) at hp
  change -2 ≤ p.ofLp 1 ∧ p.ofLp 1 ≤ 2
  rw [hp]
  exact ⟨by linarith [Real.neg_one_le_cos (2 * p.ofLp 0)],
    by linarith [Real.cos_le_one (2 * p.ofLp 0)]⟩

private noncomputable def cosineStripRetract (s : cosineStripSet) : cosineStripRetractSet :=
  ⟨WithLp.toLp 2 ![s.1.ofLp 0, Real.cos (2 * s.1.ofLp 0)], rfl⟩

private noncomputable def cosineStripProj (p : EuclideanSpace ℝ (Fin 2)) : cosineStripSet :=
  ⟨WithLp.toLp 2 ![p.ofLp 0, max (-2) (min 2 (p.ofLp 1))], by
    change -2 ≤ max (-2) (min 2 (p.ofLp 1)) ∧ max (-2) (min 2 (p.ofLp 1)) ≤ 2
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private lemma abs_sub_clamp_le (y z : ℝ) (hz1 : -2 ≤ z) (hz2 : z ≤ 2) :
    |y - max (-2) (min 2 y)| ≤ |y - z| := by
  rcases lt_trichotomy y (-2) with hlt | rfl | hgt
  · have hmin : min 2 y = y := min_eq_right (by linarith)
    have hmax : max (-2) (min 2 y) = -2 := by rw [hmin]; exact max_eq_left hlt.le
    rw [hmax, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · simp
  · rcases le_total y 2 with hle2 | hgt2
    · have hmin : min 2 y = y := min_eq_right hle2
      have hmax : max (-2) (min 2 y) = y := by rw [hmin]; exact max_eq_right hgt.le
      rw [hmax, sub_self, abs_zero]
      exact abs_nonneg _
    · have hmin : min 2 y = 2 := min_eq_left hgt2
      have hmax : max (-2) (min 2 y) = 2 := by rw [hmin]; exact max_eq_right (by norm_num)
      rw [hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

private lemma dist_cosineStripProj (p : EuclideanSpace ℝ (Fin 2)) :
    dist p (cosineStripProj p).1 = |p.ofLp 1 - max (-2) (min 2 (p.ofLp 1))| := by
  have hsq : dist p (cosineStripProj p).1 ^ 2 =
      |p.ofLp 1 - max (-2) (min 2 (p.ofLp 1))| ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    change dist (p.ofLp 0) (p.ofLp 0) ^ 2 +
      dist (p.ofLp 1) (max (-2) (min 2 (p.ofLp 1))) ^ 2 = _
    simp [Real.dist_eq]
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (abs_nonneg _)] at h1

private lemma dist_cosineStripProj_eq_infDist (p : EuclideanSpace ℝ (Fin 2)) :
    dist p (cosineStripProj p).1 = Metric.infDist p cosineStripSet := by
  have hne : cosineStripSet.Nonempty :=
    ⟨WithLp.toLp 2 ![0, 0], by change (-2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2; norm_num⟩
  rw [dist_cosineStripProj p]
  refine le_antisymm ?_ ?_
  · exact (Metric.le_infDist hne).mpr fun s hs ↦ by
      have hs1 : -2 ≤ s.ofLp 1 ∧ s.ofLp 1 ≤ 2 := hs
      have hclamp : |p.ofLp 1 - max (-2) (min 2 (p.ofLp 1))| ≤ |p.ofLp 1 - s.ofLp 1| :=
        abs_sub_clamp_le (p.ofLp 1) (s.ofLp 1) hs1.1 hs1.2
      have hcoord : |p.ofLp 1 - s.ofLp 1| ≤ dist p s := by
        have hsq : |p.ofLp 1 - s.ofLp 1| ^ 2 ≤ dist p s ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
          nlinarith [sq_nonneg |p.ofLp 0 - s.ofLp 0|]
        exact le_of_sq_le_sq hsq dist_nonneg
      exact hclamp.trans hcoord
  · exact (Metric.infDist_le_dist_of_mem (cosineStripProj p).2).trans_eq (dist_cosineStripProj p)

private lemma unique_closest_fiber_cosineStrip (p : EuclideanSpace ℝ (Fin 2)) (s : cosineStripSet)
    (hs : dist p s.1 = Metric.infDist p cosineStripSet) :
    cosineStripRetract s = cosineStripRetract (cosineStripProj p) := by
  have hdist : dist p s.1 = |p.ofLp 1 - max (-2) (min 2 (p.ofLp 1))| :=
    hs.trans ((dist_cosineStripProj_eq_infDist p).symm.trans (dist_cosineStripProj p))
  have hs1 : -2 ≤ s.1.ofLp 1 ∧ s.1.ofLp 1 ≤ 2 := s.2
  have hclamp : |p.ofLp 1 - max (-2) (min 2 (p.ofLp 1))| ≤ |p.ofLp 1 - s.1.ofLp 1| :=
    abs_sub_clamp_le (p.ofLp 1) (s.1.ofLp 1) hs1.1 hs1.2
  have hsq : |p.ofLp 0 - s.1.ofLp 0| ^ 2 + |p.ofLp 1 - s.1.ofLp 1| ^ 2 =
      |p.ofLp 1 - max (-2) (min 2 (p.ofLp 1))| ^ 2 := by
    have h1 := congrArg (fun r : ℝ ↦ r ^ 2) hdist
    dsimp only at h1
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq] at h1
    exact h1
  have hclamp_sq : |p.ofLp 1 - max (-2) (min 2 (p.ofLp 1))| ^ 2 ≤ |p.ofLp 1 - s.1.ofLp 1| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hclamp 2
  have hx_sq : |p.ofLp 0 - s.1.ofLp 0| ^ 2 ≤ 0 := by linarith
  have hx_abs : |p.ofLp 0 - s.1.ofLp 0| = 0 :=
    le_antisymm (by nlinarith [abs_nonneg (p.ofLp 0 - s.1.ofLp 0)]) (abs_nonneg _)
  have hx_eq : s.1.ofLp 0 = p.ofLp 0 := (sub_eq_zero.mp (abs_eq_zero.mp hx_abs)).symm
  apply Subtype.ext
  rw [WithLp.ext_iff]
  funext i
  fin_cases i
  · exact hx_eq
  · change Real.cos (2 * s.1.ofLp 0) = Real.cos (2 * p.ofLp 0)
    rw [hx_eq]

private lemma intrinsicEDist_cosineStripRetract_le (u v : cosineStripRetractSet) :
    TauCeti.intrinsicEDist u v ≤ ENNReal.ofReal (Real.sqrt 17 * dist u.1 v.1) := by
  let x₀ : ℝ := u.1.ofLp 0
  let x₁ : ℝ := v.1.ofLp 0
  let γVec : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    WithLp.toLp 2 ![(1 - t) * x₀ + t * x₁, Real.cos (2 * ((1 - t) * x₀ + t * x₁))]
  let γFun : ℝ → cosineStripRetractSet := fun t ↦ ⟨γVec t, rfl⟩
  let K : ℝ≥0 := ⟨Real.sqrt 17 * |x₁ - x₀|, mul_nonneg (Real.sqrt_nonneg 17) (abs_nonneg _)⟩
  have hLip : LipschitzWith K γFun := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    have hsq : dist (γFun s) (γFun t) ^ 2 ≤ (Real.sqrt 17 * |x₁ - x₀| * dist s t) ^ 2 := by
      rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist ((1 - s) * x₀ + s * x₁) ((1 - t) * x₀ + t * x₁) ^ 2 +
        dist (Real.cos (2 * ((1 - s) * x₀ + s * x₁)))
          (Real.cos (2 * ((1 - t) * x₀ + t * x₁))) ^ 2 ≤ _
      have hξ : ((1 - s) * x₀ + s * x₁) - ((1 - t) * x₀ + t * x₁) = (s - t) * (x₁ - x₀) := by ring
      have hcos : |Real.cos (2 * ((1 - s) * x₀ + s * x₁)) -
          Real.cos (2 * ((1 - t) * x₀ + t * x₁))| ≤ 2 * (|s - t| * |x₁ - x₀|) := by
        calc
          |Real.cos (2 * ((1 - s) * x₀ + s * x₁)) - Real.cos (2 * ((1 - t) * x₀ + t * x₁))|
            ≤ |2 * ((1 - s) * x₀ + s * x₁) - 2 * ((1 - t) * x₀ + t * x₁)| :=
              Real.abs_cos_sub_cos_le _ _
          _ = 2 * |((1 - s) * x₀ + s * x₁) - ((1 - t) * x₀ + t * x₁)| := by
              rw [← mul_sub, abs_mul, abs_of_pos two_pos]
          _ = 2 * (|s - t| * |x₁ - x₀|) := by rw [hξ, abs_mul]
      have hcos_sq : |Real.cos (2 * ((1 - s) * x₀ + s * x₁)) -
          Real.cos (2 * ((1 - t) * x₀ + t * x₁))| ^ 2 ≤ (2 * (|s - t| * |x₁ - x₀|)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcos 2
      have hsqrt17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, hξ, abs_mul]
      nlinarith [sq_nonneg (|s - t| * |x₁ - x₀|)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hu0 : γFun 0 = u := by
    apply Subtype.ext
    rw [WithLp.ext_iff]
    funext i
    fin_cases i
    · change (1 - (0 : ℝ)) * x₀ + 0 * x₁ = u.1.ofLp 0
      dsimp only [x₀]
      ring
    · have hu_mem : u.1.ofLp 1 = Real.cos (2 * u.1.ofLp 0) := u.2
      change Real.cos (2 * ((1 - (0 : ℝ)) * x₀ + 0 * x₁)) = u.1.ofLp 1
      rw [hu_mem]
      congr 1
      dsimp only [x₀]
      ring
  have hv1 : γFun 1 = v := by
    apply Subtype.ext
    rw [WithLp.ext_iff]
    funext i
    fin_cases i
    · change (1 - (1 : ℝ)) * x₀ + 1 * x₁ = v.1.ofLp 0
      dsimp only [x₁]
      ring
    · have hv_mem : v.1.ofLp 1 = Real.cos (2 * v.1.ofLp 0) := v.2
      change Real.cos (2 * ((1 - (1 : ℝ)) * x₀ + 1 * x₁)) = v.1.ofLp 1
      rw [hv_mem]
      congr 1
      dsimp only [x₁]
      ring
  let γ : Path u v :=
    { toFun := fun t ↦ γFun t.1
      continuous_toFun := hLip.continuous.comp continuous_subtype_val
      source' := hu0
      target' := hv1 }
  have heq_ext : EqOn γ.extend γFun (Icc (0 : ℝ) 1) := fun t ht ↦ γ.extend_apply ht
  have hK_eq : (K : ℝ≥0∞) * ENNReal.ofReal (1 - 0) = ENNReal.ofReal (Real.sqrt 17 * |x₁ - x₀|) := by
    rw [sub_zero, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_coe_nnreal]
    rfl
  have hvar : eVariationOn γ univ ≤ ENNReal.ofReal (Real.sqrt 17 * |x₁ - x₀|) := by
    calc
      eVariationOn γ univ = eVariationOn γ.extend (Icc (0 : ℝ) 1) := γ.eVariationOn_extend.symm
      _ = eVariationOn γFun (Icc (0 : ℝ) 1) := eVariationOn.eq_of_eqOn heq_ext
      _ = eVariationOn (γFun ∘ id) (Icc (0 : ℝ) 1) := rfl
      _ ≤ (K : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
          hLip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
      _ = (K : ℝ≥0∞) * ENNReal.ofReal (1 - 0) := by rw [eVariationOn_id_Icc]
      _ = ENNReal.ofReal (Real.sqrt 17 * |x₁ - x₀|) := hK_eq
  have hx_le : |x₁ - x₀| ≤ dist u.1 v.1 := by
    have hsq : |x₁ - x₀| ^ 2 ≤ dist u.1 v.1 ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, abs_sub_comm]
      nlinarith [sq_nonneg |u.1.ofLp 1 - v.1.ofLp 1|]
    exact le_of_sq_le_sq hsq dist_nonneg
  calc
    TauCeti.intrinsicEDist u v ≤ eVariationOn γ univ := γ.intrinsicEDist_le_eVariationOn
    _ ≤ ENNReal.ofReal (Real.sqrt 17 * |x₁ - x₀|) := hvar
    _ ≤ ENNReal.ofReal (Real.sqrt 17 * dist u.1 v.1) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hx_le (Real.sqrt_nonneg 17))

/-- **Example 1.7**: collapsing the closed horizontal strip
$S = \{(x, y) \in \mathbb{R}^2 : -2 \le y \le 2\}$ onto the curve
$T = \{(x, y) \in \mathbb{R}^2 : y = \cos(2x)\}$ along vertical fibers defines a canonical
`MetricCollapsingSpace` with fiber bound $f = 3$ and intrinsic path Lipschitz constant
$L = \sqrt{17}$. -/
noncomputable def cosineStripCollapsingSpace :
    MetricCollapsingSpace (EuclideanSpace ℝ (Fin 2)) where
  collapseSet := cosineStripSet
  collapseSet_nonempty :=
    ⟨WithLp.toLp 2 ![0, 0], by change (-2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2; norm_num⟩
  collapseSet_isClosed := isClosed_cosineStripSet
  retractSet := cosineStripRetractSet
  retractSet_subset := cosineStripRetractSet_subset
  retract := cosineStripRetract
  retract_self := fun t ↦ by
    apply Subtype.ext
    rw [WithLp.ext_iff]
    funext i
    fin_cases i
    · rfl
    · exact t.2.symm
  projS := cosineStripProj
  dist_projS := dist_cosineStripProj_eq_infDist
  unique_closest_fiber := unique_closest_fiber_cosineStrip
  fiberBound := 3
  fiberBound_nonneg := by norm_num
  dist_retract_le := fun s ↦ by
    have hs : -2 ≤ s.1.ofLp 1 ∧ s.1.ofLp 1 ≤ 2 := s.2
    have hsq : dist s.1 (cosineStripRetract s).1 ^ 2 =
        |s.1.ofLp 1 - Real.cos (2 * s.1.ofLp 0)| ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist (s.1.ofLp 0) (s.1.ofLp 0) ^ 2 +
        dist (s.1.ofLp 1) (Real.cos (2 * s.1.ofLp 0)) ^ 2 = _
      simp [Real.dist_eq]
    have hdist : dist s.1 (cosineStripRetract s).1 = |s.1.ofLp 1 - Real.cos (2 * s.1.ofLp 0)| := by
      have h1 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (abs_nonneg _)] at h1
    rw [hdist]
    have hcos_le : |Real.cos (2 * s.1.ofLp 0)| ≤ 1 := Real.abs_cos_le_one _
    have hy_le : |s.1.ofLp 1| ≤ 2 := abs_le.mpr hs
    calc
      |s.1.ofLp 1 - Real.cos (2 * s.1.ofLp 0)| ≤ |s.1.ofLp 1| + |Real.cos (2 * s.1.ofLp 0)| :=
        abs_sub _ _
      _ ≤ 2 + 1 := add_le_add hy_le hcos_le
      _ = 3 := by norm_num
  pathLipschitz := Real.sqrt 17
  pathLipschitz_nonneg := Real.sqrt_nonneg 17
  intrinsicEDist_le := intrinsicEDist_cosineStripRetract_le

/-- **Theorem 1** instantiated on `cosineStripCollapsingSpace`. -/
theorem isSemimetric_cosineStrip_collapsedDist :
    Metric.IsSemimetric
      (cosineStripCollapsingSpace.toCollapsingSpace.collapsedDist isBCMetric_dist.isSemimetric) :=
  cosineStripCollapsingSpace.toCollapsingSpace.isSemimetric_collapsedDist
    isBCMetric_dist.isSemimetric

/-- **Theorem 2** instantiated on `cosineStripCollapsingSpace`. -/
theorem exists_isSurjDistQuasiIsometry_cosineStrip :
    ∃ K C₀ : ℝ,
      IsSurjDistQuasiIsometry K C₀ dist
        (cosineStripCollapsingSpace.toCollapsingSpace.collapsedDist isBCMetric_dist.isSemimetric)
        cosineStripCollapsingSpace.toCollapsingSpace.collapsingMap :=
  cosineStripCollapsingSpace.toCollapsingSpace.exists_isSurjDistQuasiIsometry_collapsingMap
    isBCMetric_dist

/-- **Corollary 2.1** instantiated on `cosineStripCollapsingSpace`. -/
theorem exists_isBCMetric_cosineStrip :
    ∃ b' c' : ℝ,
      IsBCMetric b' c'
        (cosineStripCollapsingSpace.toCollapsingSpace.collapsedDist isBCMetric_dist.isSemimetric) :=
  cosineStripCollapsingSpace.toCollapsingSpace.exists_isBCMetric_collapsedDist isBCMetric_dist

end CosineStripExample

/-! ### Unbounded Fibering (Example 1.6) and Non-Metric $(b, c)$-Metric Realizations -/

section ParabolaAndNonMetricExamples

/-- **Example 1.6 (unbounded vertical fibering)**: the region
$S = \{(x, y) \in \mathbb{R}^2 : \min(x, x^2) \le y \le \max(x, x^2)\}$ between $y = x^2$ and
$y = x$ has arbitrarily long vertical fibers. -/
theorem unbounded_vertical_fibers_parabola_line :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | min (p.ofLp 0) (p.ofLp 0 ^ 2) ≤ p.ofLp 1 ∧
        p.ofLp 1 ≤ max (p.ofLp 0) (p.ofLp 0 ^ 2)}
    ∀ M : ℝ, ∃ p q : EuclideanSpace ℝ (Fin 2),
      p ∈ S ∧ q ∈ S ∧ p.ofLp 0 = q.ofLp 0 ∧ M < dist p q := by
  intro S M
  let x : ℝ := max M 0 + 2
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, x]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, x ^ 2]
  have hx2 : 2 ≤ x := by
    dsimp only [x]
    linarith [le_max_right M 0]
  have hx_lt_sq : x < x ^ 2 := by nlinarith
  have hp : p ∈ S := by
    change min x (x ^ 2) ≤ x ∧ x ≤ max x (x ^ 2)
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  have hq : q ∈ S := by
    change min x (x ^ 2) ≤ x ^ 2 ∧ x ^ 2 ≤ max x (x ^ 2)
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hdist : dist p q = x ^ 2 - x := by
    have hsq : dist p q ^ 2 = (x ^ 2 - x) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      change dist x x ^ 2 + dist x (x ^ 2) ^ 2 = (x ^ 2 - x) ^ 2
      rw [dist_self, zero_pow two_ne_zero, zero_add, Real.dist_eq, sq_abs]
      ring
    have hnn : 0 ≤ x ^ 2 - x := by linarith
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hnn] at h1
  have hM_lt : M < x ^ 2 - x := by
    have hMx : M + 2 ≤ x := by
      dsimp only [x]
      linarith [le_max_left M 0]
    nlinarith
  exact ⟨p, q, hp, hq, rfl, hdist.symm ▸ hM_lt⟩

/-- A `CollapsingSpace` realization on the genuine $2$-metric space $(\mathbb{R}, \mathrm{sqDist})$
(where $b = 2 > 1$, $c = 0$, $f = 0$), collapsing $S = \{0\}$ onto $T = \{0\}$. -/
noncomputable def sqDistCollapsingSpace : CollapsingSpace ℝ BMetric.sqDist where
  collapseSet := {0}
  collapseSet_nonempty := ⟨0, rfl⟩
  retractSet := {0}
  retractSet_subset := Subset.rfl
  retract := id
  retract_self := fun _ ↦ rfl
  distToSet := fun x ↦ BMetric.sqDist x 0
  distToSet_nonneg := fun x ↦ BMetric.isBMetric_two_sqDist.nonneg x 0
  distToSet_eq_zero_iff := fun x ↦ BMetric.isBMetric_two_sqDist.eq_zero_iff
  distToSet_le := fun x s hs ↦ by
    rw [mem_singleton_iff.mp hs]
  projS := fun _ ↦ ⟨0, rfl⟩
  dist_projS := fun _ ↦ rfl
  unique_closest_fiber := fun _ s _ ↦ Subtype.ext (mem_singleton_iff.mp s.2)
  pathDist := fun _ _ ↦ 0
  isSemimetric_pathDist := by
    rw [Metric.isSemimetric_iff]
    refine ⟨fun _ _ ↦ le_rfl, fun u v ↦ ?_, fun _ _ ↦ rfl⟩
    constructor
    · intro _
      exact Subtype.ext (u.2.trans v.2.symm)
    · intro _
      rfl
  dist_le_pathDist := fun u v ↦ by
    have huv : u = v := Subtype.ext (u.2.trans v.2.symm)
    subst huv
    simp [BMetric.sqDist_apply]
  fiberBound := 0
  fiberBound_nonneg := le_rfl
  dist_retract_le := fun s ↦ le_of_eq (BMetric.isBMetric_two_sqDist.self s.1)
  pathLipschitz := 0
  pathLipschitz_nonneg := le_rfl
  pathDist_le := fun _ _ ↦ le_of_eq (zero_mul _).symm

/-- Instantiation of `exists_isBMetric_collapsedDist_of_zero` on `sqDistCollapsingSpace`
($b = 2 > 1$, which is not a $1$-metric). -/
theorem exists_isBMetric_sqDist_collapsedDist :
    ∃ b' : ℝ,
      BMetric.IsBMetric b'
        (sqDistCollapsingSpace.collapsedDist
          (isBCMetric_b_zero_iff.mpr BMetric.isBMetric_two_sqDist).isSemimetric) := by
  exact sqDistCollapsingSpace.exists_isBMetric_collapsedDist_of_zero
    BMetric.isBMetric_two_sqDist rfl

/-- A $(1, 1)$-metric distance on $\mathbb{R}$ that fails the ordinary triangle inequality:
$\mathrm{jumpStepDist}(x, y) = |x - y|$ when $|x - y| \le 1$, and $|x - y| + 1$ when
$|x - y| > 1$. -/
noncomputable def jumpStepDist (x y : ℝ) : ℝ :=
  if |x - y| ≤ 1 then |x - y| else |x - y| + 1

/-- Definitional unfolding of `jumpStepDist`. -/
lemma jumpStepDist_def (x y : ℝ) :
    jumpStepDist x y = if |x - y| ≤ 1 then |x - y| else |x - y| + 1 := by
  rfl

private lemma abs_sub_le_jumpStepDist (x y : ℝ) : |x - y| ≤ jumpStepDist x y := by
  rw [jumpStepDist_def]
  split_ifs <;> linarith

private lemma jumpStepDist_le_abs_sub_add_one (x y : ℝ) : jumpStepDist x y ≤ |x - y| + 1 := by
  rw [jumpStepDist_def]
  split_ifs <;> linarith

private lemma jumpStepDist_mono_abs {a b c d : ℝ} (h : |a - b| ≤ |c - d|) :
    jumpStepDist a b ≤ jumpStepDist c d := by
  rw [jumpStepDist_def, jumpStepDist_def]
  split_ifs with h1 h2 h2
  · exact h
  · linarith
  · exfalso
    linarith
  · linarith

/-- `jumpStepDist` is a $(1, 1)$-metric on $\mathbb{R}$. -/
theorem isBCMetric_jumpStepDist : IsBCMetric 1 1 jumpStepDist := by
  refine ⟨le_rfl, zero_le_one, ?_, fun x y z ↦ ?_⟩
  · rw [Metric.isSemimetric_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [jumpStepDist_def]
      split_ifs <;> positivity
    · rw [jumpStepDist_def]
      split_ifs with h
      · exact abs_eq_zero.trans sub_eq_zero
      · constructor
        · intro h0
          exfalso
          have hpos : 0 < |x - y| + 1 := by positivity
          linarith
        · rintro rfl
          exfalso
          simp at h
    · simp only [jumpStepDist_def, abs_sub_comm]
  · have h1 := jumpStepDist_le_abs_sub_add_one x z
    have h2 : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
    have h3 := abs_sub_le_jumpStepDist x y
    have h4 := abs_sub_le_jumpStepDist y z
    linarith

/-- `jumpStepDist` is not a $(1, 0)$-metric (ordinary metric) on $\mathbb{R}$. -/
theorem not_isBCMetric_one_zero_jumpStepDist : ¬ IsBCMetric 1 0 jumpStepDist := by
  intro h
  have htri := h.triangle 0 1 2
  have h02 : jumpStepDist 0 2 = 3 := by
    rw [jumpStepDist_def]
    norm_num
  have h01 : jumpStepDist 0 1 = 1 := by
    rw [jumpStepDist_def]
    norm_num
  have h12 : jumpStepDist 1 2 = 1 := by
    rw [jumpStepDist_def]
    norm_num
  rw [h02, h01, h12] at htri
  linarith

private lemma abs_sub_clamp1_le (x s : ℝ) (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    |x - max (-1) (min 1 x)| ≤ |x - s| := by
  rcases lt_trichotomy x (-1) with hlt | rfl | hgt
  · have hmin : min 1 x = x := min_eq_right (by linarith)
    have hmax : max (-1) (min 1 x) = -1 := by rw [hmin]; exact max_eq_left hlt.le
    rw [hmax, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · simp
  · rcases le_total x 1 with hle1 | hgt1
    · have hmin : min 1 x = x := min_eq_right hle1
      have hmax : max (-1) (min 1 x) = x := by rw [hmin]; exact max_eq_right hgt.le
      rw [hmax, sub_self, abs_zero]
      exact abs_nonneg _
    · have hmin : min 1 x = 1 := min_eq_left hgt1
      have hmax : max (-1) (min 1 x) = 1 := by rw [hmin]; exact max_eq_right (by norm_num)
      rw [hmax, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- A genuine non-metric $(1, 1)$-metric `CollapsingSpace` with nontrivial fibers ($S = [-1, 1]$,
$T = \{0\}$, $f = 1$). -/
noncomputable def jumpStepCollapsingSpace : CollapsingSpace ℝ jumpStepDist where
  collapseSet := Icc (-1) 1
  collapseSet_nonempty := ⟨0, by norm_num⟩
  retractSet := {0}
  retractSet_subset := fun _ hx ↦ by rw [mem_singleton_iff.mp hx]; norm_num
  retract := fun _ ↦ ⟨0, rfl⟩
  retract_self := fun t ↦ Subtype.ext t.2.symm
  distToSet := fun x ↦ jumpStepDist x (max (-1) (min 1 x))
  distToSet_nonneg := fun x ↦ isBCMetric_jumpStepDist.nonneg x _
  distToSet_eq_zero_iff := fun x ↦ by
    rw [isBCMetric_jumpStepDist.eq_zero_iff]
    constructor
    · intro h
      rw [h]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · intro hx
      rw [min_eq_right hx.2, max_eq_right hx.1]
  distToSet_le := fun x s hs ↦ jumpStepDist_mono_abs (abs_sub_clamp1_le x s hs.1 hs.2)
  projS := fun x ↦ ⟨max (-1) (min 1 x), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  dist_projS := fun _ ↦ rfl
  unique_closest_fiber := fun _ _ _ ↦ rfl
  pathDist := fun _ _ ↦ 0
  isSemimetric_pathDist := by
    rw [Metric.isSemimetric_iff]
    refine ⟨fun _ _ ↦ le_rfl, fun u v ↦ ?_, fun _ _ ↦ rfl⟩
    constructor
    · intro _
      exact Subtype.ext (u.2.trans v.2.symm)
    · intro _
      rfl
  dist_le_pathDist := fun u v ↦ by
    have huv : u = v := Subtype.ext (u.2.trans v.2.symm)
    subst huv
    exact le_of_eq (isBCMetric_jumpStepDist.self u.1)
  fiberBound := 1
  fiberBound_nonneg := zero_le_one
  dist_retract_le := fun s ↦ by
    have hs : |s.1 - 0| ≤ 1 := by
      rw [sub_zero, abs_le]
      exact s.2
    rw [jumpStepDist_def]
    split_ifs <;> linarith
  pathLipschitz := 0
  pathLipschitz_nonneg := le_rfl
  pathDist_le := fun _ _ ↦ le_of_eq (zero_mul _).symm

/-- Instantiation of Theorem 2 on the non-metric $(1, 1)$-metric space `jumpStepCollapsingSpace`. -/
theorem exists_isSurjDistQuasiIsometry_jumpStep :
    ∃ K C₀ : ℝ,
      IsSurjDistQuasiIsometry K C₀ jumpStepDist
        (jumpStepCollapsingSpace.collapsedDist isBCMetric_jumpStepDist.isSemimetric)
        jumpStepCollapsingSpace.collapsingMap :=
  jumpStepCollapsingSpace.exists_isSurjDistQuasiIsometry_collapsingMap isBCMetric_jumpStepDist

/-- Instantiation of Corollary 2.1 on the non-metric $(1, 1)$-metric space
`jumpStepCollapsingSpace`. -/
theorem exists_isBCMetric_jumpStep :
    ∃ b' c' : ℝ,
      IsBCMetric b' c'
        (jumpStepCollapsingSpace.collapsedDist isBCMetric_jumpStepDist.isSemimetric) :=
  jumpStepCollapsingSpace.exists_isBCMetric_collapsedDist isBCMetric_jumpStepDist

end ParabolaAndNonMetricExamples

end Papers.arxiv_2202_05915
