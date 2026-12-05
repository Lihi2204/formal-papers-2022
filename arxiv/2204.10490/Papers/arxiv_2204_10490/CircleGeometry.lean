module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Piercing families of
   convex sets in the plane that avoid a certain subfamily with lines", arXiv:2204.10490v1,
   https://arxiv.org/abs/2204.10490v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_10490.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Unit-Circle, Chord, and Half-Plane Geometry

This module develops elementary Euclidean geometry of chords, arcs, open half-planes, and lines
intersecting the unit circle and open unit disk in `EuclideanSpace ℝ (Fin 2)`, supporting both
Section 2 (the circular chord family for the lower bound) and Section 3 (the KKM region
decomposition in the open unit disk) of Daniel McGinnis (`arXiv:2204.10490v1`).

## Main declarations

- `Papers.arxiv_2204_10490.circlePt`: counterclockwise unit-circle parametrization
  $t \mapsto (\cos(2\pi t), \sin(2\pi t))$.
- `Papers.arxiv_2204_10490.openLeftHalf`, `Papers.arxiv_2204_10490.openRightHalf`:
  oriented open half-planes bounded by the line through `a` and `b`.
- `Papers.arxiv_2204_10490.planarCross_circlePt_sub`,
  `Papers.arxiv_2204_10490.planarCross_circlePt_triple`: exact trigonometric formulas for
  chord orientation.
- `Papers.arxiv_2204_10490.lineThrough_inter_ball_eq_openSegment`,
  `Papers.arxiv_2204_10490.line_inter_sphere_subset_pair`,
  `Papers.arxiv_2204_10490.isLine_iff_exists_unit_inner_eq`,
  `Papers.arxiv_2204_10490.line_inter_circleArc_of_inter_segment`,
  `Papers.arxiv_2204_10490.connected_subset_half_of_disjoint_segment`,
  `Papers.arxiv_2204_10490.disjoint_segment_of_cyclic`,
  `Papers.arxiv_2204_10490.ray_to_sphere_of_mem_ball`,
  `Papers.arxiv_2204_10490.exists_mem_openSegment_inter_of_cyclic`.

## Source correspondence

- `main.tex:184, 231, 242`: `circlePt`, `disjoint_segment_of_cyclic`,
  `line_inter_sphere_subset_pair`, `line_inter_circleArc_of_inter_segment`.
- `main.tex:264-290`: `circlePt`, `openLeftHalf`, `openRightHalf`,
  `planarCross_circlePt_sub`, `planarCross_circlePt_triple`,
  `connected_subset_half_of_disjoint_segment`, `ray_to_sphere_of_mem_ball`,
  `exists_mem_openSegment_inter_of_cyclic`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_10490

open Metric Set
open scoped RealInnerProductSpace

/-! ### 1. Unit-circle parametrization -/

/-- Counterclockwise unit-circle parametrization $t \mapsto (\cos(2\pi t), \sin(2\pi t))$
in `EuclideanSpace ℝ (Fin 2)` (`main.tex:264`). -/
noncomputable def circlePt (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

/-- Definitional unfolding of `circlePt`. -/
lemma circlePt_def (t : ℝ) :
    circlePt t = WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
  rfl

/-- First coordinate of `circlePt t`. -/
@[simp, grind =]
lemma circlePt_zero_coord (t : ℝ) : circlePt t 0 = Real.cos (2 * Real.pi * t) := by
  rw [circlePt_def]
  rfl

/-- Second coordinate of `circlePt t`. -/
@[simp, grind =]
lemma circlePt_one_coord (t : ℝ) : circlePt t 1 = Real.sin (2 * Real.pi * t) := by
  rw [circlePt_def]
  rfl

/-- Continuity of `circlePt`. -/
lemma continuous_circlePt : Continuous circlePt := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hpi : Continuous (fun s : ℝ ↦ ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)]) :=
    continuous_pi fun i ↦ by
      fin_cases i
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcont : Continuous circlePt := by
    change Continuous (fun s : ℝ ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)])
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
  exact hcont.continuousAt

/-- Squared Euclidean norm formula in `EuclideanSpace ℝ (Fin 2)`. -/
lemma norm_sq_finTwo (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, sq]

/-- Inner product formula in `EuclideanSpace ℝ (Fin 2)`. -/
lemma inner_finTwo (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Every `circlePt t` has norm `1`. -/
@[simp, grind =]
lemma norm_circlePt (t : ℝ) : ‖circlePt t‖ = 1 := by
  have hsq : ‖circlePt t‖ ^ 2 = 1 := by
    rw [norm_sq_finTwo, circlePt_zero_coord, circlePt_one_coord, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (circlePt t)]

/-- Every `circlePt t` lies on the unit sphere `Metric.sphere 0 1`. -/
lemma circlePt_mem_sphere (t : ℝ) :
    circlePt t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_circlePt]

/-- `circlePt` is `1`-periodic. -/
@[simp, grind =]
lemma circlePt_add_one (t : ℝ) : circlePt (t + 1) = circlePt t := by
  ext i
  fin_cases i
  · simp [mul_add, Real.cos_add_two_pi]
  · simp [mul_add, Real.sin_add_two_pi]

/-- `circlePt` is `1`-periodic under integer shifts. -/
lemma circlePt_add_int (t : ℝ) (k : ℤ) : circlePt (t + k) = circlePt t := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, circlePt_zero_coord]
    rw [show 2 * Real.pi * (t + k) = 2 * Real.pi * t + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  · simp only [Fin.mk_one, circlePt_one_coord]
    rw [show 2 * Real.pi * (t + k) = 2 * Real.pi * t + k * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]

/-- Two points `circlePt a` and `circlePt b` agree iff `b - a` is an integer. -/
lemma circlePt_eq_iff {a b : ℝ} : circlePt a = circlePt b ↔ ∃ k : ℤ, b - a = k := by
  constructor
  · intro h
    have hc : Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * b) := by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    have hs : Real.sin (2 * Real.pi * a) = Real.sin (2 * Real.pi * b) := by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    have hexp : Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) := by
      apply Circle.ext
      apply Complex.ext
      · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_re, hc]
      · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
          Complex.exp_ofReal_mul_I_im, hs]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
    refine ⟨-m, ?_⟩
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hk' : 2 * Real.pi * (b - a) = (-m : ℤ) * (2 * Real.pi) := by
      push_cast
      linarith
    exact mul_left_cancel₀ h2pi (by linear_combination hk')
  · rintro ⟨k, hk⟩
    have hb : b = a + k := by linarith
    rw [hb, circlePt_add_int]

/-- `circlePt` is injective on any half-open unit interval `Ico a (a + 1)`. -/
lemma circlePt_injOn_Ico (a : ℝ) : InjOn circlePt (Ico a (a + 1)) := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := circlePt_eq_iff.mp hxy
  have hlt1 : (k : ℝ) < 1 := by linarith [hx.1, hy.2, hk]
  have hgt1 : (-1 : ℝ) < k := by linarith [hx.2, hy.1, hk]
  have hk0 : k = 0 := by
    have hk_lt : k < 1 := by exact_mod_cast hlt1
    have hk_gt : -1 < k := by exact_mod_cast hgt1
    omega
  subst hk0
  simp only [Int.cast_zero] at hk
  linarith

/-- If `a ≤ b` and `b - a < 1`, then `circlePt a = circlePt b ↔ a = b`. -/
lemma circlePt_eq_iff_of_sub_lt_one {a b : ℝ} (hab : a ≤ b) (hlt : b - a < 1) :
    circlePt a = circlePt b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  exact circlePt_injOn_Ico a ⟨le_rfl, by linarith⟩ ⟨hab, by linarith⟩ h

/-- Every point on the unit sphere is `circlePt t` for some `t ∈ Ico 0 1`. -/
lemma exists_circlePt_of_mem_sphere {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ t ∈ Ico (0 : ℝ) 1, circlePt t = z := by
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    rw [← norm_sq_finTwo, hn, one_pow]
  let c : Circle := ⟨⟨z 0, z 1⟩, by
    change (⟨z 0, z 1⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hsq,
      Real.sqrt_one]⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective c
  let s : ℝ := θ / (2 * Real.pi)
  let k : ℤ := ⌊s⌋
  refine ⟨s - k, ⟨sub_nonneg.mpr (Int.floor_le s), by linarith [Int.lt_floor_add_one s]⟩, ?_⟩
  rw [show s - (k : ℝ) = s + ((-k : ℤ) : ℝ) by push_cast; ring, circlePt_add_int]
  have h2pi : 2 * Real.pi * s = θ := by
    dsimp [s]
    field_simp [Real.two_pi_pos.ne']
  have hcoe : Complex.exp (↑θ * Complex.I) = (⟨z 0, z 1⟩ : ℂ) := by
    simpa [Circle.coe_exp] using congrArg Subtype.val hθ
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, circlePt_zero_coord, h2pi]
    have hre := congrArg Complex.re hcoe
    rwa [Complex.exp_ofReal_mul_I_re] at hre
  · simp only [Fin.mk_one, circlePt_one_coord, h2pi]
    have him := congrArg Complex.im hcoe
    rwa [Complex.exp_ofReal_mul_I_im] at him

/-! ### 2. Oriented half-planes and exact chord cross-product formulas -/

/-- The midpoint unit direction $e(\pi(\alpha + \beta))$ orthogonal to the chord
`[circlePt α, circlePt β]`. -/
noncomputable def chordMidDir (α β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (Real.pi * (α + β)), Real.sin (Real.pi * (α + β))]

@[simp]
private lemma chordMidDir_zero_coord (α β : ℝ) :
    chordMidDir α β 0 = Real.cos (Real.pi * (α + β)) :=
  rfl

@[simp]
private lemma chordMidDir_one_coord (α β : ℝ) :
    chordMidDir α β 1 = Real.sin (Real.pi * (α + β)) :=
  rfl

/-- Exact chord cross-product formula: for any `α, β : ℝ` and `p : EuclideanSpace ℝ (Fin 2)`,
`planarCross (circlePt β - circlePt α) (p - circlePt α) =
  2 * sin(π(β - α)) * (cos(π(β - α)) - ⟪p, chordMidDir α β⟫)`. -/
theorem planarCross_circlePt_sub (α β : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.planarCross (circlePt β - circlePt α) (p - circlePt α) =
      2 * Real.sin (Real.pi * (β - α)) *
        (Real.cos (Real.pi * (β - α)) - ⟪p, chordMidDir α β⟫) := by
  rw [EuclideanGeometry.planarCross_def, inner_finTwo]
  simp only [PiLp.sub_apply, circlePt_zero_coord, circlePt_one_coord, chordMidDir_zero_coord,
    chordMidDir_one_coord]
  have hα : 2 * Real.pi * α = Real.pi * (α + β) - Real.pi * (β - α) := by ring
  have hβ : 2 * Real.pi * β = Real.pi * (α + β) + Real.pi * (β - α) := by ring
  rw [hα, hβ, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
  have htrig : Real.cos (Real.pi * (α + β)) ^ 2 + Real.sin (Real.pi * (α + β)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  linear_combination 2 * Real.sin (Real.pi * (β - α)) * Real.cos (Real.pi * (β - α)) * htrig

/-- Triple chord orientation formula on the unit circle:
`planarCross (circlePt β - circlePt α) (circlePt γ - circlePt α) =
  4 * sin(π(β - α)) * sin(π(γ - α)) * sin(π(γ - β))`. -/
theorem planarCross_circlePt_triple (α β γ : ℝ) :
    EuclideanGeometry.planarCross (circlePt β - circlePt α) (circlePt γ - circlePt α) =
      4 * Real.sin (Real.pi * (β - α)) * Real.sin (Real.pi * (γ - α)) *
        Real.sin (Real.pi * (γ - β)) := by
  rw [planarCross_circlePt_sub]
  rw [inner_finTwo]
  simp only [circlePt_zero_coord, circlePt_one_coord, chordMidDir_zero_coord,
    chordMidDir_one_coord]
  have h1 : 2 * Real.pi * γ - Real.pi * (α + β) = Real.pi * (γ - α) + Real.pi * (γ - β) := by
    ring
  have h2 : Real.pi * (β - α) = Real.pi * (γ - α) - Real.pi * (γ - β) := by ring
  have hcos : Real.cos (2 * Real.pi * γ) * Real.cos (Real.pi * (α + β)) +
      Real.sin (2 * Real.pi * γ) * Real.sin (Real.pi * (α + β)) =
      Real.cos (2 * Real.pi * γ - Real.pi * (α + β)) := (Real.cos_sub _ _).symm
  rw [hcos, h1, h2, Real.cos_sub, Real.cos_add]
  ring

/-- The open half-plane to the left of the directed segment from `a` to `b`. -/
def openLeftHalf (a b : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < EuclideanGeometry.planarCross (b - a) (p - a)}

/-- The open half-plane to the right of the directed segment from `a` to `b`. -/
def openRightHalf (a b : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | EuclideanGeometry.planarCross (b - a) (p - a) < 0}

/-- Membership characterization for `openLeftHalf`. -/
@[simp, grind =]
lemma mem_openLeftHalf_iff {a b p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ openLeftHalf a b ↔ 0 < EuclideanGeometry.planarCross (b - a) (p - a) := by
  rfl

/-- Membership characterization for `openRightHalf`. -/
@[simp, grind =]
lemma mem_openRightHalf_iff {a b p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ openRightHalf a b ↔ EuclideanGeometry.planarCross (b - a) (p - a) < 0 := by
  rfl

/-- Reversing endpoints swaps `openLeftHalf` and `openRightHalf`. -/
lemma openLeftHalf_swap (a b : EuclideanSpace ℝ (Fin 2)) :
    openLeftHalf b a = openRightHalf a b := by
  ext p
  simp only [mem_openLeftHalf_iff, mem_openRightHalf_iff]
  have h : EuclideanGeometry.planarCross (a - b) (p - b) =
      -EuclideanGeometry.planarCross (b - a) (p - a) := by
    rw [EuclideanGeometry.planarCross_def, EuclideanGeometry.planarCross_def]
    simp only [PiLp.sub_apply]
    ring
  rw [h, neg_pos]

/-- Reversing endpoints swaps `openRightHalf` and `openLeftHalf`. -/
lemma openRightHalf_swap (a b : EuclideanSpace ℝ (Fin 2)) :
    openRightHalf b a = openLeftHalf a b :=
  (openLeftHalf_swap b a).symm

private lemma continuous_planarCross_right (u : EuclideanSpace ℝ (Fin 2))
    (a : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ EuclideanGeometry.planarCross u (p - a)) := by
  simp only [EuclideanGeometry.planarCross_def, PiLp.sub_apply]
  exact (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).sub continuous_const)).sub
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).sub continuous_const))

/-- `openLeftHalf a b` is open. -/
lemma isOpen_openLeftHalf (a b : EuclideanSpace ℝ (Fin 2)) : IsOpen (openLeftHalf a b) :=
  isOpen_lt continuous_const (continuous_planarCross_right (b - a) a)

/-- `openRightHalf a b` is open. -/
lemma isOpen_openRightHalf (a b : EuclideanSpace ℝ (Fin 2)) : IsOpen (openRightHalf a b) :=
  isOpen_lt (continuous_planarCross_right (b - a) a) continuous_const

/-- `openLeftHalf a b` is convex. -/
lemma convex_openLeftHalf (a b : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (openLeftHalf a b) := by
  intro p hp q hq r s hr hs hrs
  rw [mem_openLeftHalf_iff] at hp hq ⊢
  have hcomb : (r • p + s • q) - a = r • (p - a) + s • (q - a) := by
    calc
      (r • p + s • q) - a = (r • p + s • q) - (r + s) • a := by rw [hrs, one_smul]
      _ = r • (p - a) + s • (q - a) := by module
  rw [hcomb, EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_right,
    EuclideanGeometry.planarCross_smul_right]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hs1 : s = 1 := by linarith
    simpa [hs1] using hq
  · have h1 : 0 < r * EuclideanGeometry.planarCross (b - a) (p - a) := mul_pos hrpos hp
    have h2 : 0 ≤ s * EuclideanGeometry.planarCross (b - a) (q - a) := mul_nonneg hs hq.le
    linarith

/-- `openRightHalf a b` is convex. -/
lemma convex_openRightHalf (a b : EuclideanSpace ℝ (Fin 2)) : Convex ℝ (openRightHalf a b) := by
  rw [← openLeftHalf_swap]
  exact convex_openLeftHalf b a

/-- `openLeftHalf a b` and `openRightHalf a b` are disjoint. -/
lemma disjoint_openLeftHalf_openRightHalf (a b : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (openLeftHalf a b) (openRightHalf a b) :=
  Set.disjoint_left.mpr fun _ hp1 hp2 ↦ by
    rw [mem_openLeftHalf_iff] at hp1
    rw [mem_openRightHalf_iff] at hp2
    linarith

/-- Disjointness of convex hulls of pairs lying in opposite open half-planes. -/
lemma disjoint_convexHull_union_of_opposite_halves
    {H₁ H₂ : Set (EuclideanSpace ℝ (Fin 2))} (hH₁ : Convex ℝ H₁) (hH₂ : Convex ℝ H₂)
    (hdisj : Disjoint H₁ H₂) {A B C D : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A ⊆ H₁) (hB : B ⊆ H₁) (hC : C ⊆ H₂) (hD : D ⊆ H₂) :
    Disjoint (convexHull ℝ (A ∪ B)) (convexHull ℝ (C ∪ D)) :=
  hdisj.mono (convexHull_min (Set.union_subset hA hB) hH₁)
    (convexHull_min (Set.union_subset hC hD) hH₂)

/-- Positive orientation on the right half-plane for points on the open arc `(α, β)`. -/
lemma circlePt_mem_openRightHalf {α β γ : ℝ} (hαβ : 0 < β - α) (hβα : β - α < 1)
    (hαγ : α < γ) (hγβ : γ < β) :
    circlePt γ ∈ openRightHalf (circlePt α) (circlePt β) := by
  rw [mem_openRightHalf_iff, planarCross_circlePt_triple]
  have hs1 : 0 < Real.sin (Real.pi * (β - α)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hαβ) (by nlinarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (Real.pi * (γ - α)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
  have hβγ1 : β - γ < 1 := by linarith
  have hs3 : Real.sin (Real.pi * (γ - β)) < 0 := by
    rw [show Real.pi * (γ - β) = -(Real.pi * (β - γ)) by ring, Real.sin_neg]
    have hpos : 0 < Real.sin (Real.pi * (β - γ)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
        (by nlinarith [Real.pi_pos])
    linarith
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by positivity) hs1) hs2) hs3

/-- Positive orientation on the left half-plane for points on the complementary open arc
`(β, α + 1)`. -/
lemma circlePt_mem_openLeftHalf {α β γ : ℝ} (hαβ : 0 < β - α) (hβα : β - α < 1)
    (hβγ : β < γ) (hγα : γ < α + 1) :
    circlePt γ ∈ openLeftHalf (circlePt α) (circlePt β) := by
  rw [mem_openLeftHalf_iff, planarCross_circlePt_triple]
  have hγα1 : γ - α < 1 := by linarith
  have hγβ1 : γ - β < 1 := by linarith
  have hs1 : 0 < Real.sin (Real.pi * (β - α)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hαβ) (by nlinarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (Real.pi * (γ - α)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
  have hs3 : 0 < Real.sin (Real.pi * (γ - β)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
  positivity

/-- For a short chord `0 < β - α < 1` with `r < cos(π(β - α))`, the closed ball `closedBall 0 r`
lies in `openLeftHalf (circlePt α) (circlePt β)`. -/
lemma closedBall_subset_openLeftHalf_of_lt_cos {α β r : ℝ} (hαβ : 0 < β - α) (hβα : β - α < 1)
    (hr : r < Real.cos (Real.pi * (β - α))) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      openLeftHalf (circlePt α) (circlePt β) := by
  intro p hp
  rw [mem_closedBall_zero_iff] at hp
  rw [mem_openLeftHalf_iff, planarCross_circlePt_sub]
  have hs : 0 < Real.sin (Real.pi * (β - α)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hαβ) (by nlinarith [Real.pi_pos])
  have hdir : ‖chordMidDir α β‖ = 1 := by
    have hsq : ‖chordMidDir α β‖ ^ 2 = 1 := by
      rw [norm_sq_finTwo, chordMidDir_zero_coord, chordMidDir_one_coord, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (chordMidDir α β)]
  have hinner : ⟪p, chordMidDir α β⟫ ≤ r := by
    calc ⟪p, chordMidDir α β⟫ ≤ ‖p‖ * ‖chordMidDir α β‖ := real_inner_le_norm p _
      _ = ‖p‖ := by rw [hdir, mul_one]
      _ ≤ r := hp
  nlinarith

/-- For a long chord `0 < β - α < 1` with `cos(π(β - α)) < -r`, the closed ball `closedBall 0 r`
lies in `openRightHalf (circlePt α) (circlePt β)`. -/
lemma closedBall_subset_openRightHalf_of_cos_lt_neg {α β r : ℝ} (hαβ : 0 < β - α) (hβα : β - α < 1)
    (hr : Real.cos (Real.pi * (β - α)) < -r) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆
      openRightHalf (circlePt α) (circlePt β) := by
  intro p hp
  rw [mem_closedBall_zero_iff] at hp
  rw [mem_openRightHalf_iff, planarCross_circlePt_sub]
  have hs : 0 < Real.sin (Real.pi * (β - α)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hαβ) (by nlinarith [Real.pi_pos])
  have hdir : ‖chordMidDir α β‖ = 1 := by
    have hsq : ‖chordMidDir α β‖ ^ 2 = 1 := by
      rw [norm_sq_finTwo, chordMidDir_zero_coord, chordMidDir_one_coord, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (chordMidDir α β)]
  have hinner : -r ≤ ⟪p, chordMidDir α β⟫ := by
    have hle : |⟪p, chordMidDir α β⟫| ≤ r := by
      calc |⟪p, chordMidDir α β⟫| ≤ ‖p‖ * ‖chordMidDir α β‖ := abs_real_inner_le_norm p _
        _ = ‖p‖ := by rw [hdir, mul_one]
        _ ≤ r := hp
    linarith [(abs_le.mp hle).1]
  nlinarith

/-! ### 3. Lines, unit-circle intersections, chord crossings, and arc crossings -/

private lemma norm_sq_affineComb_sphere {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (t : ℝ) :
    ‖(1 - t) • a + t • b‖ ^ 2 = 1 - 2 * t * (1 - t) * (1 - ⟪a, b⟫) := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a]
  ring

/-- The intersection of `lineThrough a b` (`a, b ∈ sphere 0 1`, `a ≠ b`) with the open unit
ball `Metric.ball 0 1` is the open segment `openSegment ℝ a b`. -/
lemma lineThrough_inter_ball_eq_openSegment {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b) :
    (lineThrough a b : Set (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      openSegment ℝ a b := by
  rw [mem_sphere_zero_iff_norm] at ha hb
  have hsub_pos : 0 < 1 - ⟪a, b⟫ := by
    have hnorm : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
    have hsq : ‖a - b‖ ^ 2 = 2 * (1 - ⟪a, b⟫) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb, real_inner_comm b a]
      ring
    linarith
  ext p
  simp only [mem_inter_iff, SetLike.mem_coe, mem_lineThrough_iff, mem_ball_zero_iff]
  constructor
  · rintro ⟨⟨t, rfl⟩, hp⟩
    have hsq : ‖(1 - t) • a + t • b‖ ^ 2 < 1 := by
      have h0 : 0 ≤ ‖(1 - t) • a + t • b‖ := norm_nonneg _
      nlinarith
    rw [norm_sq_affineComb_sphere ha hb] at hsq
    have hprod : 0 < t * (1 - t) := by nlinarith
    have ht0 : 0 < t := by
      by_contra hle
      push Not at hle
      have hle' : 0 ≤ 1 - t := by linarith
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hle']
    have ht1 : t < 1 := by
      by_contra hge
      push Not at hge
      have hle' : 1 - t ≤ 0 := by linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0.le hle']
    exact ⟨1 - t, t, sub_pos.mpr ht1, ht0, by ring, rfl⟩
  · rintro ⟨r, s, hr, hs, hrs, rfl⟩
    have hr_eq : r = 1 - s := by linarith
    refine ⟨⟨s, by rw [hr_eq]⟩, ?_⟩
    rw [hr_eq]
    have hsq : ‖(1 - s) • a + s • b‖ ^ 2 < 1 := by
      rw [norm_sq_affineComb_sphere ha hb]
      have h1s : 0 < 1 - s := by linarith
      nlinarith [mul_pos hs h1s]
    have h0 : 0 ≤ ‖(1 - s) • a + s • b‖ := norm_nonneg _
    nlinarith

/-- Any line `L` in `EuclideanSpace ℝ (Fin 2)` meets the unit sphere `Metric.sphere 0 1` in at
most two points. -/
lemma line_inter_sphere_subset_pair {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsLine L) :
    ∃ a b : EuclideanSpace ℝ (Fin 2),
      (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
        {a, b} := by
  classical
  let S := (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  by_cases h0 : S = ∅
  · exact ⟨0, 0, by simp [S, h0]⟩
  · obtain ⟨a, haS⟩ := Set.nonempty_iff_ne_empty.mpr h0
    by_cases h1 : (S \ {a}) = ∅
    · refine ⟨a, a, fun x hx ↦ ?_⟩
      by_contra hxa
      have hdiff : x ∈ S \ {a} := ⟨hx, by simpa using hxa⟩
      rw [h1] at hdiff
      exact hdiff
    · obtain ⟨b, hbS, hba⟩ := Set.nonempty_iff_ne_empty.mpr h1
      have hba' : b ≠ a := by simpa using hba
      refine ⟨a, b, fun x hxS ↦ ?_⟩
      have hle : lineThrough a b ≤ L := by
        intro y hy
        rw [mem_lineThrough_iff] at hy
        rcases hy with ⟨t, rfl⟩
        have heq : (1 - t) • a + t • b = t • (b -ᵥ a) +ᵥ a := by
          rw [vsub_eq_sub, vadd_eq_add]
          module
        rw [heq]
        exact L.smul_vsub_vadd_mem t hbS.1 haS.1 haS.1
      have hdir : (lineThrough a b).direction = L.direction := by
        have hsub : (lineThrough a b).direction ≤ L.direction := AffineSubspace.direction_le hle
        have hfin : FiniteDimensional ℝ L.direction :=
          FiniteDimensional.of_finrank_eq_succ (isLine_iff.mp hL)
        exact Submodule.eq_of_le_of_finrank_eq hsub
          (by rw [isLine_iff.mp (isLine_lineThrough hba'.symm), isLine_iff.mp hL])
      have hL_eq : lineThrough a b = L :=
        AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
          ⟨a, left_mem_lineThrough a b⟩ hle
      have hx_line : x ∈ lineThrough a b := hL_eq ▸ hxS.1
      obtain ⟨t, rfl⟩ := mem_lineThrough_iff.mp hx_line
      have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp haS.2
      have hb1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hbS.2
      have hx1 : ‖(1 - t) • a + t • b‖ = 1 := mem_sphere_zero_iff_norm.mp hxS.2
      have hxsq : ‖(1 - t) • a + t • b‖ ^ 2 = 1 := by rw [hx1, one_pow]
      rw [norm_sq_affineComb_sphere ha1 hb1] at hxsq
      have hsub_pos : 0 < 1 - ⟪a, b⟫ := by
        have hnorm : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hba'.symm))
        have hsq : ‖a - b‖ ^ 2 = 2 * (1 - ⟪a, b⟫) := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha1, hb1, real_inner_comm b a]
          ring
        linarith
      have hprod : t * (1 - t) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with rfl | ht
      · simp
      · right
        have ht1 : t = 1 := by linarith
        simp [ht1]

/-- A subset of `EuclideanSpace ℝ (Fin 2)` is the carrier of a line (`IsLine L`) iff it is
defined by `⟪p, u⟫ = c` for a unit normal vector `u` (`‖u‖ = 1`). -/
lemma isLine_iff_exists_unit_inner_eq {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsLine L ↔
      ∃ (u : EuclideanSpace ℝ (Fin 2)) (c : ℝ), ‖u‖ = 1 ∧
        (L : Set (EuclideanSpace ℝ (Fin 2))) = {p | ⟪p, u⟫ = c} := by
  constructor
  · intro hL
    obtain ⟨p₀, hp₀⟩ := hL.nonempty
    have hne_bot : L.direction ≠ ⊥ := fun h ↦ by
      rw [isLine_def, h, finrank_bot ℝ (EuclideanSpace ℝ (Fin 2))] at hL
      omega
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let w : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
    have hw1 : ‖w‖ = 1 := norm_smul_inv_norm hv0
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.rot90 w
    have hu1 : ‖u‖ = 1 := by simp [u, hw1]
    have hvw_span : L.direction = ℝ ∙ w := by
      have hfin : FiniteDimensional ℝ L.direction :=
        FiniteDimensional.of_finrank_eq_succ (isLine_iff.mp hL)
      have hwL : w ∈ L.direction := Submodule.smul_mem _ _ hvL
      exact (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwL))
        (by rw [finrank_span_singleton (fun h0 ↦ by simp [h0] at hw1)];
            exact (isLine_iff.mp hL).symm)).symm
    refine ⟨u, ⟪p₀, u⟫, hu1, ?_⟩
    ext p
    rw [SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hp
      have hdir : p -ᵥ p₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hp hp₀
      rw [hvw_span, Submodule.mem_span_singleton] at hdir
      rcases hdir with ⟨t, ht⟩
      have hsub : p - p₀ = t • w := by simpa [vsub_eq_sub] using ht.symm
      have horth : ⟪w, u⟫ = 0 := by simp [u]
      calc ⟪p, u⟫ = ⟪p₀ + (p - p₀), u⟫ := by abel_nf
        _ = ⟪p₀, u⟫ + t * ⟪w, u⟫ := by rw [hsub, inner_add_left, real_inner_smul_left]
        _ = ⟪p₀, u⟫ := by simp [horth]
    · intro hpu
      have hdiff : ⟪p - p₀, u⟫ = 0 := by
        rw [inner_sub_left, hpu, sub_self]
      have hdecomp := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu1 (p - p₀)
      have hrot : EuclideanGeometry.rot90 u = -w := by simp [u]
      rw [hdiff, zero_smul, zero_add, hrot] at hdecomp
      have hp_mem : p - p₀ ∈ L.direction := by
        rw [hvw_span, Submodule.mem_span_singleton]
        refine ⟨-⟪p - p₀, EuclideanGeometry.rot90 u⟫, ?_⟩
        rw [hrot]
        calc -⟪p - p₀, -w⟫ • w = ⟪p - p₀, -w⟫ • (-w) := by module
          _ = p - p₀ := hdecomp.symm
      have := AffineSubspace.vadd_mem_of_mem_direction hp_mem hp₀
      simpa [vadd_eq_add] using this
  · rintro ⟨u, c, hu1, hL⟩
    let p₀ : EuclideanSpace ℝ (Fin 2) := c • u
    have hp₀ : p₀ ∈ L := by
      rw [← SetLike.mem_coe, hL, Set.mem_ofPred_eq, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu1, one_pow, mul_one]
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.rot90 u
    have hv1 : ‖v‖ = 1 := by simp [v, hu1]
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hdir : L.direction = ℝ ∙ v := by
      ext z
      rw [Submodule.mem_span_singleton]
      constructor
      · intro hz
        have hzp : z +ᵥ p₀ ∈ L := AffineSubspace.vadd_mem_of_mem_direction hz hp₀
        rw [← SetLike.mem_coe, hL, Set.mem_ofPred_eq, vadd_eq_add, inner_add_left] at hzp
        have hp₀_in : ⟪p₀, u⟫ = c := by
          rw [← SetLike.mem_coe, hL, Set.mem_ofPred_eq] at hp₀
          exact hp₀
        have hzu : ⟪z, u⟫ = 0 := by linarith
        have hdecomp := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one hu1 z
        rw [hzu, zero_smul, zero_add] at hdecomp
        exact ⟨⟪z, v⟫, by simpa [v] using hdecomp.symm⟩
      · rintro ⟨t, rfl⟩
        have hp₀_in : ⟪p₀, u⟫ = c := by
          rw [← SetLike.mem_coe, hL, Set.mem_ofPred_eq] at hp₀
          exact hp₀
        have hmem : (t • v +ᵥ p₀) ∈ L := by
          rw [← SetLike.mem_coe, hL, Set.mem_ofPred_eq, vadd_eq_add, inner_add_left,
            real_inner_smul_left]
          have horth : ⟪v, u⟫ = 0 := by simp [v]
          simp [horth, hp₀_in]
        simpa [vsub_eq_sub, vadd_eq_add] using AffineSubspace.vsub_mem_direction hmem hp₀
    rw [isLine_def, hdir, finrank_span_singleton hv0]

/-- If a line `L` intersects a chord `segment ℝ (circlePt α) (circlePt β)` (`α ≤ β`), then `L`
intersects the circular arc `circlePt '' Set.Icc α β`. -/
lemma line_inter_circleArc_of_inter_segment {α β : ℝ} (hαβ : α ≤ β)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : IsLine L)
    (hinter : (segment ℝ (circlePt α) (circlePt β) ∩
      (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ θ ∈ Set.Icc α β, circlePt θ ∈ L := by
  obtain ⟨u, c, _, hLu⟩ := isLine_iff_exists_unit_inner_eq.mp hL
  obtain ⟨p, hpSeg, hpL⟩ := hinter
  rw [segment_eq_image'] at hpSeg
  obtain ⟨t, ht, hp_eq⟩ := hpSeg
  rw [hLu, Set.mem_ofPred_eq] at hpL
  let g : ℝ → ℝ := fun θ ↦ ⟪circlePt θ, u⟫
  have hg_cont : Continuous g :=
    (Continuous.inner continuous_circlePt continuous_const)
  have hcomb : (1 - t) * g α + t * g β = c := by
    have hp_val : p = (1 - t) • circlePt α + t • circlePt β := by
      rw [← hp_eq]
      module
    rw [hp_val, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hpL
    exact hpL
  have hcases : (g α ≤ c ∧ c ≤ g β) ∨ (g β ≤ c ∧ c ≤ g α) := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rcases le_total (g α) c with hαle | hcα <;> rcases le_total (g β) c with hβle | hcβ
    · have h1 : (1 - t) * g α ≤ (1 - t) * c := mul_le_mul_of_nonneg_left hαle ht1
      have h2 : t * g β ≤ t * c := mul_le_mul_of_nonneg_left hβle ht0
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · exact Or.inr ⟨hβle, by linarith⟩
      · rcases eq_or_lt_of_le ht1 with h1t | ht1pos
        · have ht_eq : t = 1 := by linarith
          rw [ht_eq] at hcomb
          exact Or.inl ⟨hαle, by linarith⟩
        · rcases eq_or_lt_of_le hαle with hαeq | hαlt
          · exact Or.inr ⟨hβle, hαeq.ge⟩
          · exfalso
            have h1' : (1 - t) * g α < (1 - t) * c := mul_lt_mul_of_pos_left hαlt ht1pos
            linarith
    · exact Or.inl ⟨hαle, hcβ⟩
    · exact Or.inr ⟨hβle, hcα⟩
    · have h1 : (1 - t) * c ≤ (1 - t) * g α := mul_le_mul_of_nonneg_left hcα ht1
      have h2 : t * c ≤ t * g β := mul_le_mul_of_nonneg_left hcβ ht0
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · exact Or.inl ⟨by linarith, hcβ⟩
      · rcases eq_or_lt_of_le ht1 with h1t | ht1pos
        · have ht_eq : t = 1 := by linarith
          rw [ht_eq] at hcomb
          exact Or.inr ⟨by linarith, hcα⟩
        · rcases eq_or_lt_of_le hcα with hαeq | hαgt
          · exact Or.inl ⟨hαeq.ge, hcβ⟩
          · exfalso
            have h1' : (1 - t) * c < (1 - t) * g α := mul_lt_mul_of_pos_left hαgt ht1pos
            linarith
  rcases hcases with ⟨hαc, hcβ⟩ | ⟨hβc, hcα⟩
  · obtain ⟨θ, hθ, hgθ⟩ := intermediate_value_Icc hαβ hg_cont.continuousOn ⟨hαc, hcβ⟩
    exact ⟨θ, hθ, by rw [← SetLike.mem_coe, hLu, Set.mem_ofPred_eq]; exact hgθ⟩
  · obtain ⟨θ, hθ, hgθ⟩ := intermediate_value_Icc' hαβ hg_cont.continuousOn ⟨hβc, hcα⟩
    exact ⟨θ, hθ, by rw [← SetLike.mem_coe, hLu, Set.mem_ofPred_eq]; exact hgθ⟩

/-- A point `p` lies on `lineThrough a b` (`a ≠ b`) iff `planarCross (b - a) (p - a) = 0`. -/
lemma mem_lineThrough_iff_planarCross_eq_zero {a b p : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) :
    p ∈ lineThrough a b ↔ EuclideanGeometry.planarCross (b - a) (p - a) = 0 := by
  constructor
  · intro hp
    obtain ⟨t, rfl⟩ := mem_lineThrough_iff.mp hp
    have hdiff : (1 - t) • a + t • b - a = t • (b - a) := by module
    rw [hdiff, EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
      mul_zero]
  · intro hzero
    have hzero' : (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0) = 0 := by
      simpa [EuclideanGeometry.planarCross_def] using hzero
    have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hab
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp hboth.1).symm
      · exact (sub_eq_zero.mp hboth.2).symm
    rw [mem_lineThrough_iff]
    rcases hne with h0 | h1
    · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h0]
        ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h0]
        linarith [hzero']
    · refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1]
        linarith [hzero']
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1]
        ring

/-- Every point `p` in `Metric.ball 0 1` disjoint from `segment ℝ a b` (`a, b ∈ sphere 0 1`,
`a ≠ b`) belongs to `openLeftHalf a b ∪ openRightHalf a b`. -/
lemma mem_openLeftHalf_or_openRightHalf_of_mem_ball_notMem_segment
    {a b p : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b)
    (hpB : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hpS : p ∉ segment ℝ a b) :
    p ∈ openLeftHalf a b ∨ p ∈ openRightHalf a b := by
  have hpL : p ∉ lineThrough a b := by
    intro hmem
    have hinter : p ∈ (lineThrough a b : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.ball 0 1 :=
      ⟨hmem, hpB⟩
    rw [lineThrough_inter_ball_eq_openSegment ha hb hab] at hinter
    exact hpS (openSegment_subset_segment ℝ a b hinter)
  have hne : EuclideanGeometry.planarCross (b - a) (p - a) ≠ 0 :=
    (mem_lineThrough_iff_planarCross_eq_zero hab).not.mp hpL
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · right; exact hneg
  · left; exact hpos

/-- Any preconnected subset of `Metric.ball 0 1` disjoint from `segment ℝ a b` (`a, b ∈ sphere 0 1`,
`a ≠ b`) lies entirely in `openLeftHalf a b` or entirely in `openRightHalf a b`. -/
lemma connected_subset_half_of_disjoint_segment {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hb : b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hab : a ≠ b)
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hFconn : IsPreconnected F)
    (hFB : F ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hFdisj : Disjoint F (segment ℝ a b)) :
    F ⊆ openLeftHalf a b ∨ F ⊆ openRightHalf a b := by
  have hsub : F ⊆ openLeftHalf a b ∪ openRightHalf a b := fun p hp ↦
    mem_openLeftHalf_or_openRightHalf_of_mem_ball_notMem_segment ha hb hab (hFB hp)
      (Set.disjoint_left.mp hFdisj hp)
  exact hFconn.subset_or_subset (isOpen_openLeftHalf a b) (isOpen_openRightHalf a b)
    (disjoint_openLeftHalf_openRightHalf a b) hsub

/-- Two chords on non-overlapping cyclic arcs `α₁ ≤ β₁ < α₂ ≤ β₂ < α₁ + 1` are disjoint. -/
lemma disjoint_segment_of_cyclic {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : β₁ < α₂)
    (h3 : α₂ ≤ β₂) (h4 : β₂ < α₁ + 1) :
    Disjoint (segment ℝ (circlePt α₁) (circlePt β₁))
      (segment ℝ (circlePt α₂) (circlePt β₂)) := by
  let γ₁ : ℝ := (β₁ + α₂) / 2
  let γ₂ : ℝ := (β₂ + (α₁ + 1)) / 2
  have hγ1 : 0 < γ₂ - γ₁ := by dsimp [γ₁, γ₂]; linarith
  have hγ2 : γ₂ - γ₁ < 1 := by dsimp [γ₁, γ₂]; linarith
  have ha1 : circlePt α₁ ∈ openLeftHalf (circlePt γ₁) (circlePt γ₂) := by
    have hα1 : α₁ + 1 < γ₁ + 1 := by dsimp [γ₁]; linarith
    have hγ2' : γ₂ < α₁ + 1 := by dsimp [γ₂]; linarith
    have heq : circlePt α₁ = circlePt (α₁ + 1) := (circlePt_add_one α₁).symm
    rw [heq]
    exact circlePt_mem_openLeftHalf hγ1 hγ2 hγ2' hα1
  have hb1 : circlePt β₁ ∈ openLeftHalf (circlePt γ₁) (circlePt γ₂) := by
    have hβ1 : β₁ + 1 < γ₁ + 1 := by dsimp [γ₁]; linarith
    have hγ2' : γ₂ < β₁ + 1 := by dsimp [γ₂]; linarith
    have heq : circlePt β₁ = circlePt (β₁ + 1) := (circlePt_add_one β₁).symm
    rw [heq]
    exact circlePt_mem_openLeftHalf hγ1 hγ2 hγ2' hβ1
  have ha2 : circlePt α₂ ∈ openRightHalf (circlePt γ₁) (circlePt γ₂) :=
    circlePt_mem_openRightHalf hγ1 hγ2 (by dsimp [γ₁]; linarith) (by dsimp [γ₂]; linarith)
  have hb2 : circlePt β₂ ∈ openRightHalf (circlePt γ₁) (circlePt γ₂) :=
    circlePt_mem_openRightHalf hγ1 hγ2 (by dsimp [γ₁]; linarith) (by dsimp [γ₂]; linarith)
  have hs1 : segment ℝ (circlePt α₁) (circlePt β₁) ⊆
      openLeftHalf (circlePt γ₁) (circlePt γ₂) :=
    (convex_openLeftHalf (circlePt γ₁) (circlePt γ₂)).segment_subset ha1 hb1
  have hs2 : segment ℝ (circlePt α₂) (circlePt β₂) ⊆
      openRightHalf (circlePt γ₁) (circlePt γ₂) :=
    (convex_openRightHalf (circlePt γ₁) (circlePt γ₂)).segment_subset ha2 hb2
  exact (disjoint_openLeftHalf_openRightHalf (circlePt γ₁) (circlePt γ₂)).mono hs1 hs2

/-- Any ray from an interior point `O ∈ ball 0 1` through a distinct interior point `p ∈ ball 0 1`
hits the unit sphere `sphere 0 1` at a point `z` such that `p = (1 - lam) • O + lam • z` with
`0 < lam < 1`. -/
lemma ray_to_sphere_of_mem_ball {O p : EuclideanSpace ℝ (Fin 2)}
    (hO : O ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hOp : p ≠ O) :
    ∃ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ p = (1 - lam) • O + lam • z := by
  rw [mem_ball_zero_iff] at hO hp
  let u : EuclideanSpace ℝ (Fin 2) := p - O
  have hu0 : u ≠ 0 := sub_ne_zero.mpr hOp
  let a : ℝ := ‖u‖ ^ 2
  have ha_pos : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  let b : ℝ := ⟪O, u⟫
  let c : ℝ := ‖O‖ ^ 2 - 1
  have hc_neg : c < 0 := by nlinarith [norm_nonneg O]
  let disc : ℝ := b ^ 2 - a * c
  have hdisc_pos : 0 < disc := by
    have hmul : a * c < 0 := mul_neg_of_pos_of_neg ha_pos hc_neg
    nlinarith [sq_nonneg b]
  have hOu : a + 2 * b + c < 0 := by
    have hsq : ‖O + u‖ ^ 2 = ‖p‖ ^ 2 := by simp [u]
    have hexp : ‖O + u‖ ^ 2 = ‖O‖ ^ 2 + 2 * ⟪O, u⟫ + ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u O]
      ring
    nlinarith [norm_nonneg p]
  have hsq_lt : (a + b) ^ 2 < disc := by
    have hdiff : (a + b) ^ 2 - disc = a * (a + 2 * b + c) := by dsimp [disc]; ring
    nlinarith [mul_neg_of_pos_of_neg ha_pos hOu]
  have hsqrt_gt : a + b < Real.sqrt disc := by
    have h1 : |a + b| < Real.sqrt disc := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    linarith [(le_abs_self (a + b))]
  let t : ℝ := (-b + Real.sqrt disc) / a
  have ht_gt : 1 < t := by
    rw [one_lt_div ha_pos]
    linarith
  let z : EuclideanSpace ℝ (Fin 2) := O + t • u
  have hz_sq : ‖z‖ ^ 2 = 1 := by
    have hexp : ‖z‖ ^ 2 = ‖O‖ ^ 2 + 2 * t * b + t ^ 2 * a := by
      dsimp [z, b, a]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u O]
      ring
    have hquad : a * t ^ 2 + 2 * b * t + c = 0 := by
      have hsq : (a * t + b) ^ 2 = disc := by
        have hat : a * t + b = Real.sqrt disc := by
          dsimp [t]
          field_simp [ha_pos.ne']
          ring
        rw [hat, Real.sq_sqrt hdisc_pos.le]
      have hdiv : a * (a * t ^ 2 + 2 * b * t + c) = (a * t + b) ^ 2 - disc := by
        dsimp [disc]
        ring
      have hzero : a * (a * t ^ 2 + 2 * b * t + c) = 0 := by linarith
      exact (mul_eq_zero.mp hzero).resolve_left ha_pos.ne'
    linarith
  have hz_sphere : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg z]
  let lam : ℝ := 1 / t
  refine ⟨z, hz_sphere, lam, one_div_pos.mpr (by linarith),
    (div_lt_one (by linarith)).mpr ht_gt, ?_⟩
  have hlt_eq : lam * t = 1 := by
    dsimp [lam]
    field_simp [(by linarith : t ≠ 0)]
  calc p = O + u := by simp [u]
    _ = ((1 - lam) + lam) • O + (lam * t) • u := by rw [sub_add_cancel, one_smul, hlt_eq, one_smul]
    _ = (1 - lam) • O + lam • (O + t • u) := by module

/-- Two chords whose endpoints alternate strictly in cyclic order (`α₁ < α₂ < β₁ < β₂ < α₁ + 1`)
intersect inside the open unit ball `Metric.ball 0 1`. -/
lemma exists_mem_openSegment_inter_of_cyclic {α₁ α₂ β₁ β₂ : ℝ} (h1 : α₁ < α₂) (h2 : α₂ < β₁)
    (h3 : β₁ < β₂) (h4 : β₂ < α₁ + 1) :
    ∃ O ∈ openSegment ℝ (circlePt α₁) (circlePt β₁) ∩
      openSegment ℝ (circlePt α₂) (circlePt β₂),
      O ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  let a₁ := circlePt α₁
  let b₁ := circlePt β₁
  let a₂ := circlePt α₂
  let b₂ := circlePt β₂
  have h2_ne : a₂ ≠ b₂ := fun h ↦ by
    have := (circlePt_eq_iff_of_sub_lt_one (by linarith) (by linarith)).mp h
    linarith
  have h1_ne : a₁ ≠ b₁ := fun h ↦ by
    have := (circlePt_eq_iff_of_sub_lt_one (by linarith) (by linarith)).mp h
    linarith
  let φ : ℝ → ℝ := fun t ↦ EuclideanGeometry.planarCross (b₂ - a₂) (((1 - t) • a₁ + t • b₁) - a₂)
  have hφ_cont : Continuous φ := by
    have hline : Continuous (fun t : ℝ ↦ (1 - t) • a₁ + t • b₁) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (continuous_planarCross_right (b₂ - a₂) a₂).comp hline
  have hφ0 : 0 < φ 0 := by
    have hmem : a₁ ∈ openLeftHalf a₂ b₂ := by
      have ha1eq : a₁ = circlePt (α₁ + 1) := (circlePt_add_one α₁).symm
      rw [ha1eq]
      exact circlePt_mem_openLeftHalf (by linarith) (by linarith) (by linarith) (by linarith)
    simpa [φ] using mem_openLeftHalf_iff.mp hmem
  have hφ1 : φ 1 < 0 := by
    have hmem : b₁ ∈ openRightHalf a₂ b₂ :=
      circlePt_mem_openRightHalf (by linarith) (by linarith) h2 h3
    simpa [φ] using mem_openRightHalf_iff.mp hmem
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' zero_le_one hφ_cont.continuousOn ⟨hφ1.le, hφ0.le⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ by rw [← h] at hφt; linarith
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h ↦ by rw [h] at hφt; linarith
  let O := (1 - t) • a₁ + t • b₁
  have hO_seg1 : O ∈ openSegment ℝ a₁ b₁ :=
    ⟨1 - t, t, sub_pos.mpr ht1, ht0, by ring, rfl⟩
  have hO_ball : O ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← lineThrough_inter_ball_eq_openSegment (circlePt_mem_sphere α₁)
      (circlePt_mem_sphere β₁) h1_ne] at hO_seg1
    exact hO_seg1.2
  have hO_line2 : O ∈ lineThrough a₂ b₂ :=
    (mem_lineThrough_iff_planarCross_eq_zero h2_ne).mpr hφt
  have hO_seg2 : O ∈ openSegment ℝ a₂ b₂ := by
    rw [← lineThrough_inter_ball_eq_openSegment (circlePt_mem_sphere α₂)
      (circlePt_mem_sphere β₂) h2_ne]
    exact ⟨hO_line2, hO_ball⟩
  exact ⟨O, ⟨hO_seg1, hO_seg2⟩, hO_ball⟩

/-- Convex combination of a closed left-half point and a strict left-half point lies in
`openLeftHalf a b`. -/
lemma affineComb_mem_openLeftHalf_of_nonneg_of_pos {a b O z : EuclideanSpace ℝ (Fin 2)}
    {lam : ℝ} (hO : 0 ≤ EuclideanGeometry.planarCross (b - a) (O - a))
    (hz : z ∈ openLeftHalf a b) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (1 - lam) • O + lam • z ∈ openLeftHalf a b := by
  rw [mem_openLeftHalf_iff] at hz ⊢
  have hcomb : (1 - lam) • O + lam • z - a = (1 - lam) • (O - a) + lam • (z - a) := by module
  rw [hcomb, EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_right,
    EuclideanGeometry.planarCross_smul_right]
  nlinarith [sub_nonneg.mpr h1]

/-- Convex combination of a closed right-half point and a strict right-half point lies in
`openRightHalf a b`. -/
lemma affineComb_mem_openRightHalf_of_nonpos_of_pos {a b O z : EuclideanSpace ℝ (Fin 2)}
    {lam : ℝ} (hO : EuclideanGeometry.planarCross (b - a) (O - a) ≤ 0)
    (hz : z ∈ openRightHalf a b) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (1 - lam) • O + lam • z ∈ openRightHalf a b := by
  rw [mem_openRightHalf_iff] at hz ⊢
  have hcomb : (1 - lam) • O + lam • z - a = (1 - lam) • (O - a) + lam • (z - a) := by module
  rw [hcomb, EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_right,
    EuclideanGeometry.planarCross_smul_right]
  nlinarith [sub_nonneg.mpr h1]

end Papers.arxiv_2204_10490
