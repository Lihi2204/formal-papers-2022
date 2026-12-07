module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Flores-Velazco, "Improved Search
   of Relevant Points for Nearest-Neighbor Classification", arXiv:2203.03567,
   https://arxiv.org/abs/2203.03567. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2203_03567.Algorithm
public import Papers.arxiv_2203_03567.Complexity
public import Papers.arxiv_2203_03567.Connectivity
public import Papers.arxiv_2203_03567.Defs
public import Papers.arxiv_2203_03567.Inversion

/-!
# Intended-Domain Non-Vacuity Witnesses and Degenerate Cocircular Example

Provides concrete non-degenerate intended-domain witnesses in `ℝ²`, `ℝ³`, and `ℝ⁴` verifying
joint satisfiability of the hypotheses of Lemmas 1–4 and Theorems 1–2, together with a concrete
4-point cocircular example in `ℝ²` separating weak (non-strict empty-ball) border points from
strict Voronoi-wall / relevant border points:

* `Papers.arxiv_2203_03567.witness_two_disconnected_boundaries`: 5-point, 3-class planar
  training set with an interior non-border seed `(0, 0)`, two disjoint bichromatic walls separated
  by a red class region, a continuous path witnessing Lemma 4, and exact recovery by Algorithm 2.
* `Papers.arxiv_2203_03567.witness_adjacent_walls`: 3-point, 3-class non-collinear planar
  configuration witnessing Lemma 2 and Lemma 3 (`BichromaticWallsAdjacent`).
* `Papers.arxiv_2203_03567.cocircular_weak_not_strict_border`: 4-point cocircular configuration
  in `ℝ²` where `(0, 1)` satisfies `IsWeakBorderPoint` but fails `IsBorderPoint`, fails
  `IsRelevantPoint`, and is not selected by Algorithm 2.
* `Papers.arxiv_2203_03567.witness_thm_main_best_dim3`,
  `Papers.arxiv_2203_03567.witness_thm_main_best_dim4`: concrete joint-hypothesis witnesses in
  `ℝ³` and `ℝ⁴` for Theorem 2 (`thm_main_best_dim3`, `thm_main_best_highDim`,
  `thm_main_best_highDim_largeK`).
-/

public section

namespace Papers.arxiv_2203_03567

section PlanarHelper

/-- Construct a point `(x, y)` in `Point 2 = EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def pt2 (x y : ℝ) : Point 2 :=
  WithLp.toLp 2 ![x, y]

private theorem dist_sq_pt2 (q : Point 2) (x y : ℝ) :
    dist q (pt2 x y) ^ 2 = (q 0 - x) ^ 2 + (q 1 - y) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [pt2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]

private theorem dist_sq_pt2_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_sq_pt2]
  simp [pt2]

private theorem pt2_inj {x₁ y₁ x₂ y₂ : ℝ} (h : pt2 x₁ y₁ = pt2 x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h0 := congrArg (fun p : Point 2 ↦ p 0) h
  have h1 := congrArg (fun p : Point 2 ↦ p 1) h
  simpa [pt2] using And.intro h0 h1

end PlanarHelper

section DisconnectedBoundariesWitness

/-- 5-point, 3-class planar training set: `(-2, 0)` (blue `0`), `(-1, 0), (0, 0), (1, 0)`
(red `1`), and `(2, 0)` (yellow `2`). The point `(0, 0)` is an interior non-border seed, and
the walls `x = -3/2` and `x = 3/2` form two disjoint class boundaries separated by the red
class region. -/
noncomputable def twoBoundarySet : Finset (Point 2) :=
  by
    classical
    exact {pt2 (-2) 0, pt2 (-1) 0, pt2 0 0, pt2 1 0, pt2 2 0}

/-- 3-class labeling for `twoBoundarySet`: `0` (blue) for `x < -3/2`, `2` (yellow) for
`x > 3/2`, and `1` (red) in between. -/
noncomputable def twoBoundaryLabel (p : Point 2) : Fin 3 :=
  by
    classical
    exact if p 0 < -3 / 2 then 0 else if 3 / 2 < p 0 then 2 else 1

/-- Joint non-vacuity witness for Lemma 1, Lemma 4 (`lemma_boundary_jump`), and Theorem 1
(`thm_main_correctness`): on `twoBoundarySet`, `(0, 0)` is a non-border interior seed, the two
bichromatic walls `((-2, 0), (-1, 0))` and `((1, 0), (2, 0))` are disjoint, a continuous path
inside the red open class region joins their strict wall points `(-3/2, 0)` and `(3/2, 0)`, and
Algorithm 2 seeded at `(0, 0)` recovers the exact 4-point border set. -/
theorem witness_two_disconnected_boundaries :
    let P := twoBoundarySet
    let l := twoBoundaryLabel
    let wA : Point 2 × Point 2 := (pt2 (-2) 0, pt2 (-1) 0)
    let wB : Point 2 × Point 2 := (pt2 1 0, pt2 2 0)
    pt2 0 0 ∈ P ∧
    ¬ IsBorderPoint P l (pt2 0 0) ∧
    IsBichromaticWallPair P l wA.1 wA.2 ∧
    IsBichromaticWallPair P l wB.1 wB.2 ∧
    ¬ WallsAdjacent P wA wB ∧
    (∃ γ : Path (pt2 (-3 / 2) 0) (pt2 (3 / 2) 0),
      ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ openClassRegion P l 1) ∧
    borderSearch P l (pt2 0 0) = {pt2 (-2) 0, pt2 (-1) 0, pt2 1 0, pt2 2 0} := by
  classical
  have hmem_iff : ∀ x : Point 2, x ∈ twoBoundarySet ↔
      x = pt2 (-2) 0 ∨ x = pt2 (-1) 0 ∨ x = pt2 0 0 ∨ x = pt2 1 0 ∨ x = pt2 2 0 := by
    intro x; simp [twoBoundarySet]
  have hl_m2 : twoBoundaryLabel (pt2 (-2) 0) = 0 := by
    simp [twoBoundaryLabel, pt2]; norm_num
  have hl_m1 : twoBoundaryLabel (pt2 (-1) 0) = 1 := by
    simp [twoBoundaryLabel, pt2]; norm_num
  have hl_0 : twoBoundaryLabel (pt2 0 0) = 1 := by
    simp [twoBoundaryLabel, pt2]; norm_num
  have hl_1 : twoBoundaryLabel (pt2 1 0) = 1 := by
    simp [twoBoundaryLabel, pt2]; norm_num
  have hl_2 : twoBoundaryLabel (pt2 2 0) = 2 := by
    simp [twoBoundaryLabel, pt2]; norm_num
  have h0P : pt2 0 0 ∈ twoBoundarySet := (hmem_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hm2P : pt2 (-2) 0 ∈ twoBoundarySet := (hmem_iff _).mpr (Or.inl rfl)
  have hm1P : pt2 (-1) 0 ∈ twoBoundarySet := (hmem_iff _).mpr (Or.inr (Or.inl rfl))
  have h1P : pt2 1 0 ∈ twoBoundarySet := (hmem_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have h2P : pt2 2 0 ∈ twoBoundarySet := (hmem_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hwA : IsBichromaticWallPair twoBoundarySet twoBoundaryLabel (pt2 (-2) 0) (pt2 (-1) 0) := by
    refine isBichromaticWallPair_iff.mpr ⟨isVoronoiWallPair_iff.mpr
      ⟨hm2P, hm1P, fun h ↦ by linarith [(pt2_inj h).1], pt2 (-3 / 2) 0, ?_, ?_⟩, ?_⟩
    · rw [dist_eq_dist_iff_sq, dist_sq_pt2_pt2, dist_sq_pt2_pt2]; norm_num
    · intro x hx h1 h2
      rw [dist_lt_dist_iff_sq, dist_sq_pt2_pt2]
      rcases (hmem_iff x).mp hx with rfl | rfl | rfl | rfl | rfl
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · rw [dist_sq_pt2_pt2]; norm_num
      · rw [dist_sq_pt2_pt2]; norm_num
      · rw [dist_sq_pt2_pt2]; norm_num
    · rw [hl_m2, hl_m1]; decide
  have hwB : IsBichromaticWallPair twoBoundarySet twoBoundaryLabel (pt2 1 0) (pt2 2 0) := by
    refine isBichromaticWallPair_iff.mpr ⟨isVoronoiWallPair_iff.mpr
      ⟨h1P, h2P, fun h ↦ by linarith [(pt2_inj h).1], pt2 (3 / 2) 0, ?_, ?_⟩, ?_⟩
    · rw [dist_eq_dist_iff_sq, dist_sq_pt2_pt2, dist_sq_pt2_pt2]; norm_num
    · intro x hx h1 h2
      rw [dist_lt_dist_iff_sq, dist_sq_pt2_pt2]
      rcases (hmem_iff x).mp hx with rfl | rfl | rfl | rfl | rfl
      · rw [dist_sq_pt2_pt2]; norm_num
      · rw [dist_sq_pt2_pt2]; norm_num
      · rw [dist_sq_pt2_pt2]; norm_num
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
    · rw [hl_1, hl_2]; decide
  have hnot_border_0 : ¬ IsBorderPoint twoBoundarySet twoBoundaryLabel (pt2 0 0) := by
    intro hb
    obtain ⟨y, hw⟩ := isBorderPoint_iff.mp hb
    obtain ⟨⟨_, hyP, _, q, hqdist, hqstr⟩, hcol⟩ :=
      isBichromaticWallPair_iff.mp hw |>.imp isVoronoiWallPair_iff.mp id
    rcases (hmem_iff y).mp hyP with rfl | rfl | rfl | rfl | rfl
    · have hlt := hqstr (pt2 (-1) 0) hm1P
        (fun h ↦ by linarith [(pt2_inj h).1]) (fun h ↦ by linarith [(pt2_inj h).1])
      have h1 : dist q (pt2 0 0) ^ 2 = dist q (pt2 (-2) 0) ^ 2 := by rw [hqdist]
      have h2 : dist q (pt2 0 0) ^ 2 < dist q (pt2 (-1) 0) ^ 2 := (dist_lt_dist_iff_sq _ _ _).mp hlt
      rw [dist_sq_pt2, dist_sq_pt2] at h1 h2
      nlinarith
    · exact hcol (by rw [hl_0, hl_m1])
    · exact hcol rfl
    · exact hcol (by rw [hl_0, hl_1])
    · have hlt := hqstr (pt2 1 0) h1P
        (fun h ↦ by linarith [(pt2_inj h).1]) (fun h ↦ by linarith [(pt2_inj h).1])
      have h1 : dist q (pt2 0 0) ^ 2 = dist q (pt2 2 0) ^ 2 := by rw [hqdist]
      have h2 : dist q (pt2 0 0) ^ 2 < dist q (pt2 1 0) ^ 2 := (dist_lt_dist_iff_sq _ _ _).mp hlt
      rw [dist_sq_pt2, dist_sq_pt2] at h1 h2
      nlinarith
  have hdisj_walls :
      ¬ WallsAdjacent twoBoundarySet (pt2 (-2) 0, pt2 (-1) 0) (pt2 1 0, pt2 2 0) := by
    intro hadj
    obtain ⟨q, hqA, hqB⟩ := wallsAdjacent_iff.mp hadj
    have hA := ((mem_voronoiWall_iff hm2P hm1P).mp hqA).1
    have hB := ((mem_voronoiWall_iff h1P h2P).mp hqB).1
    have hA_sq : dist q (pt2 (-2) 0) ^ 2 = dist q (pt2 (-1) 0) ^ 2 := by rw [hA]
    have hB_sq : dist q (pt2 1 0) ^ 2 = dist q (pt2 2 0) ^ 2 := by rw [hB]
    rw [dist_sq_pt2, dist_sq_pt2] at hA_sq hB_sq
    linarith
  have hpath : ∃ γ : Path (pt2 (-3 / 2) 0) (pt2 (3 / 2) 0),
      ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
        γ t ∈ openClassRegion twoBoundarySet twoBoundaryLabel 1 := by
    let γ : Path (pt2 (-3 / 2) 0) (pt2 (3 / 2) 0) :=
      { toFun := fun t ↦ (1 - (t : ℝ)) • pt2 (-3 / 2) 0 + (t : ℝ) • pt2 (3 / 2) 0
        continuous_toFun :=
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        source' := by simp
        target' := by simp }
    refine ⟨γ, fun t ht0 ht1 ↦ ?_⟩
    have hγ0 : (γ t) 0 = -3 / 2 + 3 * (t : ℝ) := by
      change ((1 - (t : ℝ)) • pt2 (-3 / 2) 0 + (t : ℝ) • pt2 (3 / 2) 0) 0 = -3 / 2 + 3 * (t : ℝ)
      simp only [pt2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      ring
    have hγ1 : (γ t) 1 = 0 := by
      change ((1 - (t : ℝ)) • pt2 (-3 / 2) 0 + (t : ℝ) • pt2 (3 / 2) 0) 1 = 0
      simp [pt2]
    rw [mem_openClassRegion_iff]
    by_cases hneg : (γ t) 0 ≤ 0
    · refine ⟨pt2 (-1) 0, hm1P, hl_m1, fun y hyP hyne ↦ ?_⟩
      rw [dist_lt_dist_iff_sq, dist_sq_pt2, hγ0, hγ1]
      rcases (hmem_iff y).mp hyP with rfl | rfl | rfl | rfl | rfl
      · rw [dist_sq_pt2, hγ0, hγ1]; nlinarith
      · exact (hyne hl_m1).elim
      · exact (hyne hl_0).elim
      · exact (hyne hl_1).elim
      · rw [dist_sq_pt2, hγ0, hγ1]; nlinarith
    · push Not at hneg
      refine ⟨pt2 1 0, h1P, hl_1, fun y hyP hyne ↦ ?_⟩
      rw [dist_lt_dist_iff_sq, dist_sq_pt2, hγ0, hγ1]
      rcases (hmem_iff y).mp hyP with rfl | rfl | rfl | rfl | rfl
      · rw [dist_sq_pt2, hγ0, hγ1]; nlinarith
      · exact (hyne hl_m1).elim
      · exact (hyne hl_0).elim
      · exact (hyne hl_1).elim
      · rw [dist_sq_pt2, hγ0, hγ1]; nlinarith
  have hborder_eq :
      borderPoints twoBoundarySet twoBoundaryLabel =
        {pt2 (-2) 0, pt2 (-1) 0, pt2 1 0, pt2 2 0} := by
    ext x
    rw [mem_borderPoints_iff]
    constructor
    · intro hx
      have hxP : x ∈ twoBoundarySet := borderPoints_subset (mem_borderPoints_iff.mpr hx)
      rcases (hmem_iff x).mp hxP with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact (hnot_border_0 hx).elim
      · simp
      · simp
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hwA.isBorderPoint_left
      · exact hwA.isBorderPoint_right
      · exact hwB.isBorderPoint_left
      · exact hwB.isBorderPoint_right
  refine ⟨h0P, hnot_border_0, hwA, hwB, hdisj_walls, hpath, ?_⟩
  rw [thm_main_correctness h0P, hborder_eq]

end DisconnectedBoundariesWitness

section AdjacentWallsWitness

/-- 3-point, 3-class non-collinear planar training set `{(1, 0), (-1, 0), (0, 1)}` witnessing
adjacent bichromatic Voronoi walls meeting at `(0, 0)`. -/
noncomputable def triangleSet : Finset (Point 2) :=
  by
    classical
    exact {pt2 1 0, pt2 (-1) 0, pt2 0 1}

/-- 3-class labeling assigning each vertex of `triangleSet` a distinct class. -/
noncomputable def triangleLabel (p : Point 2) : Fin 3 :=
  by
    classical
    exact if p 0 > 0 then 0 else if p 0 < 0 then 1 else 2

/-- Joint non-vacuity witness for Lemma 2 (`lemma_walls`) and Lemma 3 (`lemma_boundary`):
the walls `((1, 0), (-1, 0))` and `((-1, 0), (0, 1))` are adjacent bichromatic Voronoi walls
meeting at `(0, 0)`. -/
theorem witness_adjacent_walls :
    BichromaticWallsAdjacent triangleSet triangleLabel
      (pt2 1 0, pt2 (-1) 0) (pt2 (-1) 0, pt2 0 1) := by
  classical
  have hmem_iff : ∀ x : Point 2, x ∈ triangleSet ↔
      x = pt2 1 0 ∨ x = pt2 (-1) 0 ∨ x = pt2 0 1 := by
    intro x; simp [triangleSet]
  have h1P : pt2 1 0 ∈ triangleSet := (hmem_iff _).mpr (Or.inl rfl)
  have hm1P : pt2 (-1) 0 ∈ triangleSet := (hmem_iff _).mpr (Or.inr (Or.inl rfl))
  have h01P : pt2 0 1 ∈ triangleSet := (hmem_iff _).mpr (Or.inr (Or.inr rfl))
  have hl1 : triangleLabel (pt2 1 0) = 0 := by simp [triangleLabel, pt2]
  have hlm1 : triangleLabel (pt2 (-1) 0) = 1 := by simp [triangleLabel, pt2]
  have hl01 : triangleLabel (pt2 0 1) = 2 := by simp [triangleLabel, pt2]
  have hw1 : IsBichromaticWallPair triangleSet triangleLabel (pt2 1 0) (pt2 (-1) 0) := by
    refine isBichromaticWallPair_iff.mpr ⟨isVoronoiWallPair_iff.mpr
      ⟨h1P, hm1P, fun h ↦ by linarith [(pt2_inj h).1], pt2 0 (-1), ?_, ?_⟩, ?_⟩
    · rw [dist_eq_dist_iff_sq, dist_sq_pt2_pt2, dist_sq_pt2_pt2]; norm_num
    · intro x hx h1 h2
      rw [dist_lt_dist_iff_sq, dist_sq_pt2_pt2]
      rcases (hmem_iff x).mp hx with rfl | rfl | rfl
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
      · rw [dist_sq_pt2_pt2]; norm_num
    · rw [hl1, hlm1]; decide
  have hw2 : IsBichromaticWallPair triangleSet triangleLabel (pt2 (-1) 0) (pt2 0 1) := by
    refine isBichromaticWallPair_iff.mpr ⟨isVoronoiWallPair_iff.mpr
      ⟨hm1P, h01P, fun h ↦ by linarith [(pt2_inj h).1], pt2 (-1) 1, ?_, ?_⟩, ?_⟩
    · rw [dist_eq_dist_iff_sq, dist_sq_pt2_pt2, dist_sq_pt2_pt2]; norm_num
    · intro x hx h1 h2
      rw [dist_lt_dist_iff_sq, dist_sq_pt2_pt2]
      rcases (hmem_iff x).mp hx with rfl | rfl | rfl
      · rw [dist_sq_pt2_pt2]; norm_num
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
    · rw [hlm1, hl01]; decide
  refine bichromaticWallsAdjacent_iff.mpr ⟨hw1, hw2, wallsAdjacent_iff.mpr ⟨pt2 0 0, ?_, ?_⟩⟩
  · rw [mem_voronoiWall_iff h1P hm1P]
    refine ⟨by rw [dist_eq_dist_iff_sq, dist_sq_pt2_pt2, dist_sq_pt2_pt2]; norm_num, fun x hx ↦ ?_⟩
    rw [dist_le_dist_iff_sq, dist_sq_pt2_pt2]
    rcases (hmem_iff x).mp hx with rfl | rfl | rfl
    · rw [dist_sq_pt2_pt2]
    · rw [dist_sq_pt2_pt2]; norm_num
    · rw [dist_sq_pt2_pt2]; norm_num
  · rw [mem_voronoiWall_iff hm1P h01P]
    refine ⟨by rw [dist_eq_dist_iff_sq, dist_sq_pt2_pt2, dist_sq_pt2_pt2]; norm_num, fun x hx ↦ ?_⟩
    rw [dist_le_dist_iff_sq, dist_sq_pt2_pt2]
    rcases (hmem_iff x).mp hx with rfl | rfl | rfl
    · rw [dist_sq_pt2_pt2]; norm_num
    · rw [dist_sq_pt2_pt2]
    · rw [dist_sq_pt2_pt2]; norm_num

end AdjacentWallsWitness

section CocircularExample

/-- 4-point cocircular planar training set `{(1, 0), (0, 1), (-1, 0), (0, -1)}` on the unit
circle: the top three points are red (`true`) and `(0, -1)` is blue (`false`). -/
noncomputable def cocircularSet : Finset (Point 2) :=
  by
    classical
    exact {pt2 1 0, pt2 0 1, pt2 (-1) 0, pt2 0 (-1)}

/-- Labeling for `cocircularSet`: `false` at `(0, -1)` and `true` at the other three points. -/
noncomputable def cocircularLabel (p : Point 2) : Bool :=
  by
    classical
    exact decide (0 ≤ p 1)

/-- **Degenerate cocircular separation witness**: on `cocircularSet`, the point `(0, 1)` satisfies
the weak Voronoi-intersection condition `IsWeakBorderPoint` (via `(0, 0)`), yet fails the strict
Voronoi-wall definition `IsBorderPoint`, fails the query-misclassification definition
`IsRelevantPoint`, and is not returned by Algorithm 2 (which returns
`{(1, 0), (-1, 0), (0, -1)}`). -/
theorem cocircular_weak_not_strict_border :
    let P := cocircularSet
    let l := cocircularLabel
    IsWeakBorderPoint P l (pt2 0 1) ∧
    ¬ IsBorderPoint P l (pt2 0 1) ∧
    ¬ IsRelevantPoint P l (pt2 0 1) ∧
    pt2 0 1 ∉ borderSearch P l (pt2 0 (-1)) := by
  classical
  have hmem_iff : ∀ x : Point 2, x ∈ cocircularSet ↔
      x = pt2 1 0 ∨ x = pt2 0 1 ∨ x = pt2 (-1) 0 ∨ x = pt2 0 (-1) := by
    intro x; simp [cocircularSet]
  have h1P : pt2 1 0 ∈ cocircularSet := (hmem_iff _).mpr (Or.inl rfl)
  have h2P : pt2 0 1 ∈ cocircularSet := (hmem_iff _).mpr (Or.inr (Or.inl rfl))
  have h3P : pt2 (-1) 0 ∈ cocircularSet := (hmem_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h4P : pt2 0 (-1) ∈ cocircularSet := (hmem_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))
  have hl1 : cocircularLabel (pt2 1 0) = true := by simp [cocircularLabel, pt2]
  have hl2 : cocircularLabel (pt2 0 1) = true := by simp [cocircularLabel, pt2]
  have hl3 : cocircularLabel (pt2 (-1) 0) = true := by simp [cocircularLabel, pt2]
  have hl4 : cocircularLabel (pt2 0 (-1)) = false := by simp [cocircularLabel, pt2]
  have hweak : IsWeakBorderPoint cocircularSet cocircularLabel (pt2 0 1) := by
    refine isWeakBorderPoint_iff.mpr ⟨h2P, pt2 0 (-1), h4P, by rw [hl2, hl4]; decide, pt2 0 0, ?_⟩
    rw [mem_voronoiWall_iff h2P h4P]
    refine ⟨by rw [dist_eq_dist_iff_sq, dist_sq_pt2_pt2, dist_sq_pt2_pt2]; norm_num, fun x hx ↦ ?_⟩
    rw [dist_le_dist_iff_sq, dist_sq_pt2_pt2]
    rcases (hmem_iff x).mp hx with rfl | rfl | rfl | rfl
    · rw [dist_sq_pt2_pt2]; norm_num
    · rw [dist_sq_pt2_pt2]
    · rw [dist_sq_pt2_pt2]; norm_num
    · rw [dist_sq_pt2_pt2]; norm_num
  have hnot_strict : ¬ IsBorderPoint cocircularSet cocircularLabel (pt2 0 1) := by
    intro hb
    obtain ⟨y, hw⟩ := isBorderPoint_iff.mp hb
    obtain ⟨⟨_, hyP, _, q, hqdist, hqstr⟩, hcol⟩ :=
      isBichromaticWallPair_iff.mp hw |>.imp isVoronoiWallPair_iff.mp id
    rcases (hmem_iff y).mp hyP with rfl | rfl | rfl | rfl
    · exact hcol (by rw [hl2, hl1])
    · exact hcol rfl
    · exact hcol (by rw [hl2, hl3])
    · have hlt1 := hqstr (pt2 1 0) h1P
        (fun h ↦ by linarith [(pt2_inj h).1]) (fun h ↦ by linarith [(pt2_inj h).1])
      have hlt3 := hqstr (pt2 (-1) 0) h3P
        (fun h ↦ by linarith [(pt2_inj h).1]) (fun h ↦ by linarith [(pt2_inj h).1])
      have heq_sq : dist q (pt2 0 1) ^ 2 = dist q (pt2 0 (-1)) ^ 2 := by rw [hqdist]
      have hsq1 : dist q (pt2 0 1) ^ 2 < dist q (pt2 1 0) ^ 2 := (dist_lt_dist_iff_sq _ _ _).mp hlt1
      have hsq3 : dist q (pt2 0 1) ^ 2 < dist q (pt2 (-1) 0) ^ 2 :=
        (dist_lt_dist_iff_sq _ _ _).mp hlt3
      rw [dist_sq_pt2, dist_sq_pt2] at heq_sq hsq1 hsq3
      nlinarith
  have hnot_rel : ¬ IsRelevantPoint cocircularSet cocircularLabel (pt2 0 1) :=
    fun h ↦ hnot_strict (isBorderPoint_iff_isRelevantPoint.mpr h)
  have hnot_alg : pt2 0 1 ∉ borderSearch cocircularSet cocircularLabel (pt2 0 (-1)) := by
    rw [thm_main_correctness h4P, mem_borderPoints_iff]
    exact hnot_strict
  exact ⟨hweak, hnot_strict, hnot_rel, hnot_alg⟩

end CocircularExample

section HighDimWitnesses

private noncomputable def witnessAxisPt {d : ℕ} (hd : 0 < d) (x : ℝ) : Point d :=
  WithLp.toLp 2 fun i : Fin d ↦ if i = ⟨0, hd⟩ then x else 0

private noncomputable def witnessLineSet {d : ℕ} (hd : 0 < d) : Finset (Point d) :=
  by
    classical
    exact {witnessAxisPt hd (-1), witnessAxisPt hd 1, witnessAxisPt hd 2, witnessAxisPt hd 3}

private noncomputable def witnessLineLabel {d : ℕ} (hd : 0 < d) (p : Point d) : Bool :=
  by
    classical
    exact decide (0 < p ⟨0, hd⟩)

/-- Fair-coin probability measure on the two-point space `Bool`. -/
@[expose] noncomputable def fairCoinMeasure : MeasureTheory.Measure Bool :=
  (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac true +
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac false

private theorem isProbabilityMeasure_fairCoinMeasure :
    MeasureTheory.IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp only [fairCoinMeasure, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private theorem integrable_fairCoinMeasure (f : Bool → ℝ) :
    MeasureTheory.Integrable f fairCoinMeasure := by
  refine MeasureTheory.Integrable.add_measure ?_ ?_ <;>
    exact (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (by simp)

private theorem integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ ω, f ω ∂fairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : MeasureTheory.Integrable f ((1 / 2 : ENNReal) • MeasureTheory.Measure.dirac true) :=
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : MeasureTheory.Integrable f ((1 / 2 : ENNReal) • MeasureTheory.Measure.dirac false) :=
    (MeasureTheory.integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [fairCoinMeasure, MeasureTheory.integral_add_measure h1 h2,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num

/-- Concrete joint non-vacuity witness for **Theorem 2 (`d = 3`)** (`thm_main_best_dim3`) on a
non-monochromatic 4-point training set in `ℝ³` over the non-singleton fair-coin probability space
`(Bool, fairCoinMeasure)` with a non-constant positive runtime `T_ext`. -/
theorem witness_thm_main_best_dim3 :
    let μ := fairCoinMeasure
    MeasureTheory.IsProbabilityMeasure μ ∧
    ∃ (P : Finset (Point 3)) (l : Point 3 → Bool) (s : Point 3) (T_ext : Point 3 → Bool → ℝ),
      NonMonochromatic P l ∧ s ∈ P ∧
      (∀ p ∈ borderSearchVisited P l s,
        T_ext p true ≠ T_ext p false ∧ ∀ ω, 0 < T_ext p ω) ∧
      borderSearch P l s = borderPoints P l ∧
      ∫ ω, (∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + T_ext p ω)) ∂μ ≤
        8 * (P.card : ℝ) * ((borderPoints P l).card : ℝ) *
          Real.log ((borderPoints P l).card : ℝ) := by
  classical
  have : MeasureTheory.IsProbabilityMeasure fairCoinMeasure :=
    isProbabilityMeasure_fairCoinMeasure
  have hd : 0 < 3 := by norm_num
  let P := witnessLineSet hd
  let l := witnessLineLabel hd
  let s := witnessAxisPt hd (-1)
  have hsP : s ∈ P := by simp [P, witnessLineSet, s]
  have h1P : witnessAxisPt hd 1 ∈ P := by simp [P, witnessLineSet]
  have hnm : NonMonochromatic P l := by
    refine nonMonochromatic_iff.mpr ⟨s, hsP, witnessAxisPt hd 1, h1P, ?_⟩
    simp [l, witnessLineLabel, s, witnessAxisPt]
  let baseCost : Point 3 → ℝ := fun p ↦
    ((invertedSet P l p 1).card : ℝ) *
      Real.log (max ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) 2)
  have hbase_pos : ∀ p, 0 < baseCost p := fun p ↦ by
    have hm : (1 : ℝ) ≤ (invertedSet P l p 1).card := by
      exact_mod_cast one_le_card_invertedSet P l p 1
    have hlog : 0 < Real.log (max ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) 2) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    exact mul_pos (by linarith) hlog
  let T_ext : Point 3 → Bool → ℝ := fun p ω ↦
    (if ω then (3 / 2 : ℝ) else (1 / 2 : ℝ)) * baseCost p
  have hres := thm_main_best_dim3 fairCoinMeasure hnm hsP
    (T_ext := T_ext) (c₀ := 1) zero_le_one
    (fun p _ ↦ integrable_fairCoinMeasure (T_ext p))
    (fun p _ ↦ by
      rw [integral_fairCoinMeasure]
      simp only [T_ext, ↓reduceIte, Bool.false_eq_true, one_mul]
      linarith)
  have h8 : (4 : ℝ) * 1 + 4 = 8 := by norm_num
  refine ⟨isProbabilityMeasure_fairCoinMeasure, P, l, s, T_ext, hnm, hsP, fun p _ ↦ ⟨?_, ?_⟩,
    hres.1, by simpa only [h8] using hres.2⟩
  · intro heq
    have hb := hbase_pos p
    simp only [T_ext, ↓reduceIte, Bool.false_eq_true] at heq
    nlinarith
  · intro ω
    have hb := hbase_pos p
    cases ω <;> simp only [T_ext, ↓reduceIte, Bool.false_eq_true] <;> nlinarith

/-- Concrete joint non-vacuity witness for **Theorem 2 (`d > 3`)** (`thm_main_best_highDim` and
`thm_main_best_highDim_largeK`) in `ℝ⁴` with `n = 4`, `k ≥ 2`, satisfying `n ≤ k ^ ⌊4 / 2⌋` and the
exact paper upper bound over the non-singleton fair-coin probability space `(Bool, fairCoinMeasure)`
with a non-constant positive runtime `T_ext`. -/
theorem witness_thm_main_best_dim4 :
    let μ := fairCoinMeasure
    MeasureTheory.IsProbabilityMeasure μ ∧
    ∃ (P : Finset (Point 4)) (l : Point 4 → Bool) (s : Point 4) (T_ext : Point 4 → Bool → ℝ),
      NonMonochromatic P l ∧ s ∈ P ∧
      (P.card : ℝ) ≤ ((borderPoints P l).card : ℝ) ^ (4 / 2) ∧
      (∀ p ∈ borderSearchVisited P l s,
        T_ext p true ≠ T_ext p false ∧ ∀ ω, 0 < T_ext p ω) ∧
      borderSearch P l s = borderPoints P l ∧
      ∫ ω, (∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + T_ext p ω)) ∂μ ≤
        16 * ((borderPoints P l).card : ℝ) *
          ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent 4 *
          Real.log (P.card : ℝ) := by
  classical
  have : MeasureTheory.IsProbabilityMeasure fairCoinMeasure :=
    isProbabilityMeasure_fairCoinMeasure
  have hd : 0 < 4 := by norm_num
  let P := witnessLineSet hd
  let l := witnessLineLabel hd
  let s := witnessAxisPt hd (-1)
  have hsP : s ∈ P := by simp [P, witnessLineSet, s]
  have h1P : witnessAxisPt hd 1 ∈ P := by simp [P, witnessLineSet]
  have hnm : NonMonochromatic P l := by
    refine nonMonochromatic_iff.mpr ⟨s, hsP, witnessAxisPt hd 1, h1P, ?_⟩
    simp [l, witnessLineLabel, s, witnessAxisPt]
  have hP_le : P.card ≤ 4 := by
    have h1 := Finset.card_insert_le (witnessAxisPt hd (-1))
      ({witnessAxisPt hd 1, witnessAxisPt hd 2, witnessAxisPt hd 3} : Finset (Point 4))
    have h2 := Finset.card_insert_le (witnessAxisPt hd 1)
      ({witnessAxisPt hd 2, witnessAxisPt hd 3} : Finset (Point 4))
    have h3 := Finset.card_insert_le (witnessAxisPt hd 2)
      ({witnessAxisPt hd 3} : Finset (Point 4))
    have h4 : ({witnessAxisPt hd 3} : Finset (Point 4)).card = 1 := Finset.card_singleton _
    change (insert (witnessAxisPt hd (-1))
      ({witnessAxisPt hd 1, witnessAxisPt hd 2, witnessAxisPt hd 3} : Finset (Point 4))).card ≤ 4
    omega
  have hk2 : (2 : ℝ) ≤ (borderPoints P l).card := by
    exact_mod_cast two_le_card_borderPoints_of_nonMonochromatic hnm
  have hlarge : (P.card : ℝ) ≤ ((borderPoints P l).card : ℝ) ^ (4 / 2) := by
    have hP4 : (P.card : ℝ) ≤ 4 := by exact_mod_cast hP_le
    have hsq : (4 : ℝ) ≤ ((borderPoints P l).card : ℝ) ^ 2 := by nlinarith
    have hdiv : 4 / 2 = 2 := by norm_num
    simpa only [hdiv] using hP4.trans hsq
  let baseCost : Point 4 → ℝ := fun p ↦
    (((invertedSet P l p 1).card : ℝ) +
      (((invertedSet P l p 1).card : ℝ) *
        ((extremePointsFinset (invertedSet P l p 1)).card : ℝ)) ^ chanExponent 4) *
      Real.log (max ((invertedSet P l p 1).card : ℝ) 2)
  have hbase_pos : ∀ p, 0 < baseCost p := fun p ↦ by
    have hm : (1 : ℝ) ≤ (invertedSet P l p 1).card := by
      exact_mod_cast one_le_card_invertedSet P l p 1
    have hlog : 0 < Real.log (max ((invertedSet P l p 1).card : ℝ) 2) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hrp : 0 ≤ (((invertedSet P l p 1).card : ℝ) *
        ((extremePointsFinset (invertedSet P l p 1)).card : ℝ)) ^ chanExponent 4 :=
      Real.rpow_nonneg (by positivity) _
    exact mul_pos (by linarith) hlog
  let T_ext : Point 4 → Bool → ℝ := fun p ω ↦
    (if ω then (3 / 2 : ℝ) else (1 / 2 : ℝ)) * baseCost p
  have hres := thm_main_best_highDim_largeK fairCoinMeasure
    (by norm_num : 3 < 4) hnm hsP hlarge
    (T_ext := T_ext) (c₀ := 1) (c₁ := 1) zero_le_one zero_le_one
    (fun p _ ↦ integrable_fairCoinMeasure (T_ext p))
    (fun p _ ↦ by
      rw [integral_fairCoinMeasure]
      simp only [T_ext, ↓reduceIte, Bool.false_eq_true, one_mul, Real.rpow_one]
      linarith)
  have h16 : (4 : ℝ) * (2 * 1 + 2) = 16 := by norm_num
  have hbound := hres.2
  simp only [Real.rpow_one, h16] at hbound
  refine ⟨isProbabilityMeasure_fairCoinMeasure, P, l, s, T_ext, hnm, hsP, hlarge,
    fun p _ ↦ ⟨?_, ?_⟩, hres.1, hbound⟩
  · intro heq
    have hb := hbase_pos p
    simp only [T_ext, ↓reduceIte, Bool.false_eq_true] at heq
    nlinarith
  · intro ω
    have hb := hbase_pos p
    cases ω <;> simp only [T_ext, ↓reduceIte, Bool.false_eq_true] <;> nlinarith

end HighDimWitnesses

end Papers.arxiv_2203_03567
