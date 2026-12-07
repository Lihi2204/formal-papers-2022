module

/- Source paper attribution (adapted work):
   Adapted from: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo), "Extended explanation of
   Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in C^2 and a
   discussion of their measure", arXiv:2211.05046 (v3), https://arxiv.org/abs/2211.05046
   (DOI: 10.48550/arXiv.2211.05046v2). Copyright (c) 2022 Giovanni Domenico Di Salvo, retained
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import PaperLib.Topology.Instances.BrouwerCantor
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Cantor Subsets, Stereographic Projection, and Spherical Distance

Preliminary topological and metric infrastructure for Orevkov's construction of proper holomorphic
embeddings of complements of Cantor sets in `ℂ²` (`arXiv:2211.05046v3`, Sections 2.1–2.3):

1. **Cantor sets and Brouwer's characterization** (Section 2.1): the predicate `IsCantorSet` for
   subsets homeomorphic to Mathlib's ternary Cantor set `cantorSet`, the first-stage check
   `preCantorSet_one_eq`, and Brouwer's topological characterization `isCantorSet_iff_brouwer` and
   `isCantorSet_of_brouwer`.
2. **Inverse stereographic projection and spherical distance** (Section 2.2): the explicit map
   `stereographicToSphere` from `OnePoint (EuclideanSpace ℝ (Fin n))` onto the unit sphere
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`, its bundled homeomorphism
   `stereographicSphereHomeomorph`, the geodesic distance `sphericalDistRn`, chordal bi-Lipschitz
   bounds, topology compatibility `isOpen_iff_sphericalDistRn`, and specializations `sphericalDistC`
   on `OnePoint ℂ` and `sphericalDistC2` on `OnePoint (EuclideanSpace ℂ (Fin 2))` with compatible
   `MetricSpace` structures and Hausdorff-dimension bridges.
3. **Connected-component diameter and boundedness** (Sections 2.2–2.3): the componentwise diameter
   `compDiam` with connected and disjoint-union formulas, and `IsOnePointBounded` on `OnePoint E`
   characterized by `Bornology.IsBounded` in proper normed spaces.

## Main declarations

* `Papers.arxiv_2211_05046.preCantorSet_one_eq`, `Papers.arxiv_2211_05046.IsCantorSet`,
  `Papers.arxiv_2211_05046.isCantorSet_iff_brouwer`,
  `Papers.arxiv_2211_05046.isCantorSet_of_brouwer`.
* `Papers.arxiv_2211_05046.stereographicToSphere`,
  `Papers.arxiv_2211_05046.stereographicSphereHomeomorph`,
  `Papers.arxiv_2211_05046.sphericalDistRn`,
  `Papers.arxiv_2211_05046.sphericalDistRn_eq_sphericalDist`,
  `Papers.arxiv_2211_05046.isOpen_iff_sphericalDistRn`.
* `Papers.arxiv_2211_05046.complexLinearIsometryReal2`,
  `Papers.arxiv_2211_05046.complex2LinearIsometryReal4`,
  `Papers.arxiv_2211_05046.sphericalDistC`, `Papers.arxiv_2211_05046.sphericalDistC2`,
  `Papers.arxiv_2211_05046.instMetricSpaceOnePointComplex`,
  `Papers.arxiv_2211_05046.instMetricSpaceOnePointComplex2`,
  `Papers.arxiv_2211_05046.sphericalDistC_coe_le_pi_mul_norm`,
  `Papers.arxiv_2211_05046.dimH_preimage_some_le`,
  `Papers.arxiv_2211_05046.dimH_preimage_some_eq`.
* `Papers.arxiv_2211_05046.compDiam`, `Papers.arxiv_2211_05046.compDiam_eq_diam_of_isConnected`,
  `Papers.arxiv_2211_05046.compDiam_iUnion_disjoint`,
  `Papers.arxiv_2211_05046.IsOnePointBounded`,
  `Papers.arxiv_2211_05046.isOnePointBounded_iff_isBounded`.

## Source correspondence

* Section 2 (`\label{prelim}`), Subsection 2.1 (Cantor sets, conditions `\label{ne}`,
  `\label{per}`, `\label{com}`, `\label{td}`, `\label{met}`): `preCantorSet_one_eq`,
  `IsCantorSet`, `isCantorSet_iff_brouwer`, `isCantorSet_of_brouwer`.
* Section 2, Subsection 2.2 (`\label{sph}`): `stereographicToSphere`,
  `stereographicSphereHomeomorph`, `sphericalDistRn`, `sphericalDistC`, `sphericalDistC2`,
  `instMetricSpaceOnePointComplex`, `instMetricSpaceOnePointComplex2`, `compDiam`,
  `compDiam_eq_diam_of_isConnected`, `compDiam_iUnion_disjoint`.
* Section 2, Subsection 2.3 (`\label{def}`, boundedness in `OnePoint ℂ` and
  `OnePoint (EuclideanSpace ℂ (Fin 2))`): `IsOnePointBounded`, `isOnePointBounded_iff_isBounded`.
-/

@[expose] public section

open Function Set Filter TopologicalSpace Topology
open scoped OnePoint InnerProductSpace NNReal

namespace Papers.arxiv_2211_05046

/-! ### Section 2.1: Cantor sets and Brouwer's characterization -/

/-- First-stage pre-Cantor set `E₁ = [0, 1 / 3] ∪ [2 / 3, 1]` obtained by removing the open middle
third `(1 / 3, 2 / 3)` from `[0, 1]`. -/
theorem preCantorSet_one_eq :
    preCantorSet 1 = Set.Icc 0 (1 / 3) ∪ Set.Icc (2 / 3) 1 := by
  ext x
  simp only [preCantorSet_succ, preCantorSet_zero, mem_union, mem_image, mem_Icc]
  constructor
  · rintro (⟨y, ⟨hy0, hy1⟩, rfl⟩ | ⟨y, ⟨hy0, hy1⟩, rfl⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨hx0, hx1⟩ | ⟨hx0, hx1⟩)
    · exact Or.inl ⟨3 * x, ⟨by linarith, by linarith⟩, by ring⟩
    · exact Or.inr ⟨3 * x - 2, ⟨by linarith, by linarith⟩, by ring⟩

/-- A subset `C` of a topological space `X` is a Cantor set if it is homeomorphic to the ternary
Cantor set `cantorSet`. -/
def IsCantorSet {X : Type*} [TopologicalSpace X] (C : Set X) : Prop :=
  Nonempty (C ≃ₜ cantorSet)

/-- Definitional unfolding of `IsCantorSet`. -/
theorem isCantorSet_def {X : Type*} [TopologicalSpace X] (C : Set X) :
    IsCantorSet C ↔ Nonempty (C ≃ₜ cantorSet) :=
  Iff.rfl

@[simp, grind =]
theorem isCantorSet_iff {X : Type*} [TopologicalSpace X] {C : Set X} :
    IsCantorSet C ↔ Nonempty (C ≃ₜ cantorSet) :=
  Iff.rfl

/-- Extract a homeomorphism `C ≃ₜ cantorSet` from `IsCantorSet C`. -/
noncomputable def IsCantorSet.homeomorph {X : Type*} [TopologicalSpace X] {C : Set X}
    (h : IsCantorSet C) : C ≃ₜ cantorSet :=
  Classical.choice h

/-- The ternary Cantor set `cantorSet ⊆ ℝ` is a Cantor set. -/
theorem isCantorSet_cantorSet : IsCantorSet cantorSet :=
  ⟨Homeomorph.refl cantorSet⟩

/-- Brouwer's topological characterization of Cantor subsets in a Hausdorff space: `C ⊆ X` is a
Cantor set if and only if `C` is nonempty, perfect (closed in `X` and without isolated points in
the subspace topology), compact, totally disconnected, and metrizable. -/
theorem isCantorSet_iff_brouwer {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) :
    IsCantorSet C ↔
      C.Nonempty ∧
      (IsClosed C ∧ ∀ x : C, ¬ IsOpen ({x} : Set C)) ∧
      IsCompact C ∧
      IsTotallyDisconnected C ∧
      MetrizableSpace C := by
  rw [isCantorSet_iff, TopologicalSpace.nonempty_homeomorph_cantorSet_iff_metrizable C,
    ← isCompact_iff_compactSpace, ← totallyDisconnectedSpace_subtype_iff, nonempty_coe_sort]
  refine ⟨fun ⟨hcomp, hmet, htd, hne, hno⟩ ↦ ⟨hne, ⟨hcomp.isClosed, hno⟩, hcomp, htd, hmet⟩,
    fun ⟨hne, ⟨_, hno⟩, hcomp, htd, hmet⟩ ↦ ⟨hcomp, hmet, htd, hne, hno⟩⟩

/-- In a metrizable space `X`, any nonempty, compact, totally disconnected subset `C` with no
isolated points is a Cantor set. -/
theorem isCantorSet_of_brouwer {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    {C : Set X} (hne : C.Nonempty) (hno : ∀ x : C, ¬ IsOpen ({x} : Set C))
    (hcomp : IsCompact C) (htd : IsTotallyDisconnected C) :
    IsCantorSet C :=
  (isCantorSet_iff_brouwer C).2
    ⟨hne, ⟨hcomp.isClosed, hno⟩, hcomp, htd, inferInstance⟩

/-! ### Section 2.2: Inverse stereographic projection onto the unit sphere -/

/-- The north pole `(0, …, 0, 1)` lies on the unit sphere in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem stereographic_infty_mem_sphere (n : ℕ) :
    WithLp.toLp 2 (Fin.snoc (0 : Fin n → ℝ) (1 : ℝ)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖(WithLp.toLp 2 (Fin.snoc (0 : Fin n → ℝ) (1 : ℝ)) :
      EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc (0 : Fin n → ℝ) (1 : ℝ)) :
    EuclideanSpace ℝ (Fin (n + 1)))]

/-- For any `x : EuclideanSpace ℝ (Fin n)`, the inverse stereographic image vector lies on the
unit sphere in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem stereographic_coe_mem_sphere (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ 2 * x i / (‖x‖ ^ 2 + 1))
      ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1))) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  set v : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.snoc (fun i : Fin n ↦ 2 * x i / (‖x‖ ^ 2 + 1))
      ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)))
  have hden : 0 < ‖x‖ ^ 2 + 1 := by positivity
  rw [mem_sphere_zero_iff_norm]
  have hsum : ∑ i : Fin n, (2 * x i / (‖x‖ ^ 2 + 1)) ^ 2 =
      4 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) ^ 2 := by
    calc ∑ i : Fin n, (2 * x i / (‖x‖ ^ 2 + 1)) ^ 2
        = ∑ i : Fin n, (4 / (‖x‖ ^ 2 + 1) ^ 2) * (x i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [div_pow]
          ring
      _ = (4 / (‖x‖ ^ 2 + 1) ^ 2) * ∑ i : Fin n, (x i) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = 4 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + 1) ^ 2 := by
          rw [← EuclideanSpace.real_norm_sq_eq x]
          ring
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum]
    field_simp [hden.ne']
    ring
  nlinarith [norm_nonneg v]

/-- Inverse stereographic projection `φ_n` from the one-point compactification
`OnePoint (EuclideanSpace ℝ (Fin n))` onto the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`. -/
noncomputable def stereographicToSphere (n : ℕ)
    (z : OnePoint (EuclideanSpace ℝ (Fin n))) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  OnePoint.elim z
    ⟨WithLp.toLp 2 (Fin.snoc 0 1), stereographic_infty_mem_sphere n⟩
    (fun x ↦ ⟨WithLp.toLp 2 (Fin.snoc (fun i ↦ 2 * x i / (‖x‖ ^ 2 + 1))
      ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1))), stereographic_coe_mem_sphere n x⟩)

/-- Definitional unfolding of `stereographicToSphere`. -/
theorem stereographicToSphere_def (n : ℕ) (z : OnePoint (EuclideanSpace ℝ (Fin n))) :
    stereographicToSphere n z =
      OnePoint.elim z
        ⟨WithLp.toLp 2 (Fin.snoc 0 1), stereographic_infty_mem_sphere n⟩
        (fun x ↦ ⟨WithLp.toLp 2 (Fin.snoc (fun i ↦ 2 * x i / (‖x‖ ^ 2 + 1))
          ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1))), stereographic_coe_mem_sphere n x⟩) :=
  rfl

@[simp, grind =]
theorem stereographicToSphere_coe_castSucc (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (stereographicToSphere n (x : OnePoint (EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i) = 2 * x i / (‖x‖ ^ 2 + 1) := by
  simp [stereographicToSphere]

@[simp, grind =]
theorem stereographicToSphere_coe_last (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (stereographicToSphere n (x : OnePoint (EuclideanSpace ℝ (Fin n))) :
      EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  simp [stereographicToSphere]

@[simp, grind =]
theorem stereographicToSphere_infty_castSucc (n : ℕ) (i : Fin n) :
    (stereographicToSphere n ∞ : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i) = 0 := by
  simp [stereographicToSphere]

@[simp, grind =]
theorem stereographicToSphere_infty_last (n : ℕ) :
    (stereographicToSphere n ∞ : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n) = 1 := by
  simp [stereographicToSphere]

/-- Exact inner product of `stereographicToSphere n x` and `stereographicToSphere n ∞` for finite
`x : EuclideanSpace ℝ (Fin n)`. -/
theorem inner_stereographicToSphere_coe_infty (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪(stereographicToSphere n x : EuclideanSpace ℝ (Fin (n + 1))),
      (stereographicToSphere n ∞ : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ =
      (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp

/-- Exact inner product of `stereographicToSphere n x` and `stereographicToSphere n y` for finite
`x, y : EuclideanSpace ℝ (Fin n)`. -/
theorem inner_stereographicToSphere_coe_coe (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪(stereographicToSphere n x : EuclideanSpace ℝ (Fin (n + 1))),
      (stereographicToSphere n y : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ =
      (4 * ⟪x, y⟫_ℝ + (‖x‖ ^ 2 - 1) * (‖y‖ ^ 2 - 1)) / ((‖x‖ ^ 2 + 1) * (‖y‖ ^ 2 + 1)) := by
  have hx : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hy : 0 < ‖y‖ ^ 2 + 1 := by positivity
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [stereographicToSphere_coe_castSucc, stereographicToSphere_coe_last,
    RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : Fin n, (2 * y i / (‖y‖ ^ 2 + 1)) * (2 * x i / (‖x‖ ^ 2 + 1)) =
      4 * ⟪x, y⟫_ℝ / ((‖x‖ ^ 2 + 1) * (‖y‖ ^ 2 + 1)) := by
    rw [PiLp.inner_apply]
    calc ∑ i : Fin n, (2 * y i / (‖y‖ ^ 2 + 1)) * (2 * x i / (‖x‖ ^ 2 + 1))
        = ∑ i : Fin n, (4 / ((‖x‖ ^ 2 + 1) * (‖y‖ ^ 2 + 1))) * (y i * x i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp [hx.ne', hy.ne']
          ring
      _ = (4 / ((‖x‖ ^ 2 + 1) * (‖y‖ ^ 2 + 1))) * ∑ i : Fin n, y i * x i :=
          (Finset.mul_sum _ _ _).symm
      _ = 4 * (∑ i : Fin n, RCLike.re (y i * star (x i))) / ((‖x‖ ^ 2 + 1) * (‖y‖ ^ 2 + 1)) := by
          simp only [RCLike.re_to_real, star_trivial]
          ring
  rw [hsum]
  field_simp [hx.ne', hy.ne']

/-- Chordal distance formula between `stereographicToSphere n x` and the north pole
`stereographicToSphere n ∞`. -/
theorem norm_sub_stereographicToSphere_coe_infty (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(stereographicToSphere n x : EuclideanSpace ℝ (Fin (n + 1))) -
      stereographicToSphere n ∞‖ = 2 / Real.sqrt (‖x‖ ^ 2 + 1) := by
  have hden : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hsqrt : 0 < Real.sqrt (‖x‖ ^ 2 + 1) := Real.sqrt_pos.2 hden
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
  have hdist := Metric.dist_sq_unitSphere_eq (stereographicToSphere n x)
    (stereographicToSphere n ∞)
  rw [Subtype.dist_eq, dist_eq_norm, inner_stereographicToSphere_coe_infty] at hdist
  rw [hdist, div_pow, Real.sq_sqrt hden.le]
  field_simp [hden.ne']
  ring

/-- Chordal distance formula between `stereographicToSphere n x` and `stereographicToSphere n y`
for finite points `x, y : EuclideanSpace ℝ (Fin n)`. -/
theorem norm_sub_stereographicToSphere_coe_coe (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖(stereographicToSphere n x : EuclideanSpace ℝ (Fin (n + 1))) -
      stereographicToSphere n y‖ =
      2 * ‖x - y‖ / (Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1)) := by
  have hx : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hy : 0 < ‖y‖ ^ 2 + 1 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
  have hdist := Metric.dist_sq_unitSphere_eq (stereographicToSphere n x)
    (stereographicToSphere n y)
  rw [Subtype.dist_eq, dist_eq_norm, inner_stereographicToSphere_coe_coe] at hdist
  rw [hdist, div_pow, mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le, norm_sub_sq_real]
  field_simp [hx.ne', hy.ne']
  ring

/-- Inverse stereographic projection `stereographicToSphere n` is continuous. -/
theorem continuous_stereographicToSphere (n : ℕ) :
    Continuous (stereographicToSphere n) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    rw [coclosedCompact_eq_cocompact]
    refine Filter.mem_of_superset
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 / ε)).compl_mem_cocompact) ?_
    intro x hx
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [mem_ofPred_eq, Subtype.dist_eq, dist_eq_norm, norm_sub_stereographicToSphere_coe_infty]
    have hlt : 2 / ε < Real.sqrt (‖x‖ ^ 2 + 1) := by
      refine hx.trans_le ?_
      nth_rw 1 [← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (‖x‖ ^ 2 + 1) := by positivity
    rw [div_lt_iff₀ hsqrt_pos]
    have hmul := (div_lt_iff₀ hε).1 hlt
    linarith
  · refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last]
      fun_prop (disch := intro x; positivity)
    · simp only [Fin.snoc_castSucc]
      have hcoord : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x i :=
        (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
      fun_prop (disch := intro x; positivity)

/-- Inverse stereographic projection `stereographicToSphere n` is injective. -/
theorem stereographicToSphere_injective (n : ℕ) :
    Function.Injective (stereographicToSphere n) := by
  intro z w hzw
  have hnorm : ‖(stereographicToSphere n z : EuclideanSpace ℝ (Fin (n + 1))) -
      stereographicToSphere n w‖ = 0 := by
    rw [hzw, sub_self, norm_zero]
  induction z using OnePoint.rec with
  | infty =>
    induction w using OnePoint.rec with
    | infty => rfl
    | coe y =>
      rw [norm_sub_rev, norm_sub_stereographicToSphere_coe_infty] at hnorm
      have hpos : 0 < 2 / Real.sqrt (‖y‖ ^ 2 + 1) := by positivity
      linarith
  | coe x =>
    induction w using OnePoint.rec with
    | infty =>
      rw [norm_sub_stereographicToSphere_coe_infty] at hnorm
      have hpos : 0 < 2 / Real.sqrt (‖x‖ ^ 2 + 1) := by positivity
      linarith
    | coe y =>
      rw [norm_sub_stereographicToSphere_coe_coe] at hnorm
      have hden : 0 < Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1) := by positivity
      rw [div_eq_zero_iff, or_iff_left hden.ne', mul_eq_zero, or_iff_right two_ne_zero,
        norm_sub_eq_zero_iff] at hnorm
      exact congrArg OnePoint.some hnorm

/-- Inverse stereographic projection `stereographicToSphere n` is surjective onto the unit
sphere. -/
theorem stereographicToSphere_surjective (n : ℕ) :
    Function.Surjective (stereographicToSphere n) := by
  intro p
  have hp_norm : ∑ i : Fin n, ((p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)) ^ 2 +
      ((p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ^ 2 = 1 := by
    have h1 : ‖(p : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
      simp [norm_eq_of_mem_sphere p]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc] at h1
  set t : ℝ := (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)
  by_cases ht1 : t = 1
  · refine ⟨∞, Subtype.ext ?_⟩
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [ht1, t]
    · have hsum0 : ∑ k : Fin n, ((p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc k)) ^ 2 = 0 :=
        by linarith [show t ^ 2 = 1 by rw [ht1]; ring]
      have hi0 : ((p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).1 hsum0 i (Finset.mem_univ i)
      simp [sq_eq_zero_iff.1 hi0]
  · have hsum_nonneg : 0 ≤ ∑ i : Fin n,
        ((p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ht_le : t ≤ 1 := by nlinarith
    have h1mt : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne ht_le ht1)
    let x : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ (p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i) / (1 - t)
    have hx_sq : ‖x‖ ^ 2 = (1 + t) / (1 - t) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin n, (x i) ^ 2
          = ∑ i : Fin n, (1 / (1 - t) ^ 2) *
              ((p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [x]
            rw [div_pow]
            ring
        _ = (1 / (1 - t) ^ 2) *
              ∑ i : Fin n, ((p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)) ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = (1 - t ^ 2) / (1 - t) ^ 2 := by
            rw [show ∑ i : Fin n, ((p : EuclideanSpace ℝ (Fin (n + 1))) (Fin.castSucc i)) ^ 2 =
              1 - t ^ 2 by linarith]
            ring
        _ = (1 + t) / (1 - t) := by
            field_simp [h1mt.ne']
            ring
    have hx_den : ‖x‖ ^ 2 + 1 = 2 / (1 - t) := by
      rw [hx_sq]
      field_simp [h1mt.ne']
      ring
    refine ⟨x, Subtype.ext ?_⟩
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [stereographicToSphere_coe_last, hx_den, hx_sq]
      field_simp [h1mt.ne']
      ring
    · rw [stereographicToSphere_coe_castSucc, hx_den]
      simp only [x]
      field_simp [h1mt.ne']

/-- Homeomorphism between `OnePoint (EuclideanSpace ℝ (Fin n))` and the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` induced by `stereographicToSphere n`. -/
noncomputable def stereographicSphereHomeomorph (n : ℕ) :
    OnePoint (EuclideanSpace ℝ (Fin n)) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (stereographicToSphere n)
      ⟨stereographicToSphere_injective n, stereographicToSphere_surjective n⟩)
    (continuous_stereographicToSphere n)

/-- Definitional characterization of `stereographicSphereHomeomorph`. -/
theorem stereographicSphereHomeomorph_def (n : ℕ) :
    stereographicSphereHomeomorph n =
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (stereographicToSphere n)
          ⟨stereographicToSphere_injective n, stereographicToSphere_surjective n⟩)
        (continuous_stereographicToSphere n) :=
  rfl

@[simp, grind =]
theorem stereographicSphereHomeomorph_apply (n : ℕ)
    (x : OnePoint (EuclideanSpace ℝ (Fin n))) :
    stereographicSphereHomeomorph n x = stereographicToSphere n x :=
  rfl

@[simp, grind =]
theorem stereographicToSphere_symm_apply (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    stereographicToSphere n ((stereographicSphereHomeomorph n).symm p) = p :=
  (stereographicSphereHomeomorph n).apply_symm_apply p

/-! ### Spherical distance on `OnePoint (EuclideanSpace ℝ (Fin n))` -/

/-- Spherical distance `d_n(x, y) := arccos ⟪φ_n(x), φ_n(y)⟫_ℝ` on the one-point compactification
`OnePoint (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def sphericalDistRn (n : ℕ)
    (x y : OnePoint (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Real.arccos ⟪(stereographicToSphere n x : EuclideanSpace ℝ (Fin (n + 1))),
    (stereographicToSphere n y : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ

/-- Definitional unfolding of `sphericalDistRn`. -/
theorem sphericalDistRn_def (n : ℕ) (x y : OnePoint (EuclideanSpace ℝ (Fin n))) :
    sphericalDistRn n x y =
      Real.arccos ⟪(stereographicToSphere n x : EuclideanSpace ℝ (Fin (n + 1))),
        (stereographicToSphere n y : EuclideanSpace ℝ (Fin (n + 1)))⟫_ℝ :=
  rfl

/-- `sphericalDistRn n` coincides with the intrinsic geodesic distance `Metric.sphericalDist 1`
pulled back along `stereographicToSphere n`. -/
theorem sphericalDistRn_eq_sphericalDist (n : ℕ)
    (x y : OnePoint (EuclideanSpace ℝ (Fin n))) :
    sphericalDistRn n x y =
      Metric.sphericalDist 1 (stereographicToSphere n x) (stereographicToSphere n y) := by
  rw [sphericalDistRn_def, Metric.sphericalDist_apply, one_mul, InnerProductGeometry.angle,
    norm_eq_of_mem_sphere (stereographicToSphere n x),
    norm_eq_of_mem_sphere (stereographicToSphere n y), mul_one, div_one]

@[simp, grind =]
theorem sphericalDistRn_self (n : ℕ) (x : OnePoint (EuclideanSpace ℝ (Fin n))) :
    sphericalDistRn n x x = 0 := by
  rw [sphericalDistRn_eq_sphericalDist]
  exact Metric.sphericalDist_self zero_le_one _

/-- Symmetry of `sphericalDistRn`. -/
theorem sphericalDistRn_comm (n : ℕ) (x y : OnePoint (EuclideanSpace ℝ (Fin n))) :
    sphericalDistRn n x y = sphericalDistRn n y x := by
  rw [sphericalDistRn_eq_sphericalDist, sphericalDistRn_eq_sphericalDist]
  exact Metric.sphericalDist_comm 1 _ _

/-- `sphericalDistRn` is nonnegative. -/
theorem sphericalDistRn_nonneg (n : ℕ) (x y : OnePoint (EuclideanSpace ℝ (Fin n))) :
    0 ≤ sphericalDistRn n x y := by
  rw [sphericalDistRn_eq_sphericalDist]
  exact Metric.sphericalDist_nonneg zero_le_one _ _

/-- `sphericalDistRn` is bounded above by `π`. -/
theorem sphericalDistRn_le_pi (n : ℕ) (x y : OnePoint (EuclideanSpace ℝ (Fin n))) :
    sphericalDistRn n x y ≤ Real.pi := by
  rw [sphericalDistRn_eq_sphericalDist]
  simpa using Metric.sphericalDist_le_mul_pi zero_le_one
    (stereographicToSphere n x) (stereographicToSphere n y)

@[simp, grind =]
theorem sphericalDistRn_eq_zero_iff (n : ℕ) {x y : OnePoint (EuclideanSpace ℝ (Fin n))} :
    sphericalDistRn n x y = 0 ↔ x = y := by
  rw [sphericalDistRn_eq_sphericalDist, Metric.sphericalDist_eq_zero_iff zero_lt_one,
    (stereographicToSphere_injective n).eq_iff]

/-- Triangle inequality for `sphericalDistRn`. -/
theorem sphericalDistRn_triangle (n : ℕ) (x y z : OnePoint (EuclideanSpace ℝ (Fin n))) :
    sphericalDistRn n x z ≤ sphericalDistRn n x y + sphericalDistRn n y z := by
  rw [sphericalDistRn_eq_sphericalDist, sphericalDistRn_eq_sphericalDist,
    sphericalDistRn_eq_sphericalDist]
  exact Metric.sphericalDist_triangle zero_le_one _ _ _

/-- The ambient chordal distance on the unit sphere is bounded above by `sphericalDistRn`. -/
theorem norm_sub_stereographicToSphere_le_sphericalDistRn (n : ℕ)
    (x y : OnePoint (EuclideanSpace ℝ (Fin n))) :
    ‖(stereographicToSphere n x : EuclideanSpace ℝ (Fin (n + 1))) -
      stereographicToSphere n y‖ ≤ sphericalDistRn n x y := by
  rw [sphericalDistRn_eq_sphericalDist, Metric.sphericalDist_one]
  exact InnerProductGeometry.norm_sub_le_angle
    (norm_eq_of_mem_sphere (stereographicToSphere n x))
    (norm_eq_of_mem_sphere (stereographicToSphere n y))

/-- `sphericalDistRn` is bounded above by `(π / 2)` times the ambient chordal distance on the unit
sphere. -/
theorem sphericalDistRn_le_pi_div_two_mul_norm_sub (n : ℕ)
    (x y : OnePoint (EuclideanSpace ℝ (Fin n))) :
    sphericalDistRn n x y ≤
      (Real.pi / 2) * ‖(stereographicToSphere n x : EuclideanSpace ℝ (Fin (n + 1))) -
        stereographicToSphere n y‖ := by
  set u : EuclideanSpace ℝ (Fin (n + 1)) :=
    (stereographicToSphere n x : EuclideanSpace ℝ (Fin (n + 1)))
  set v : EuclideanSpace ℝ (Fin (n + 1)) :=
    (stereographicToSphere n y : EuclideanSpace ℝ (Fin (n + 1)))
  have hu : ‖u‖ = 1 := norm_eq_of_mem_sphere (stereographicToSphere n x)
  have hv : ‖v‖ = 1 := norm_eq_of_mem_sphere (stereographicToSphere n y)
  rw [sphericalDistRn_eq_sphericalDist, Metric.sphericalDist_one,
    InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle hu hv]
  have h0 : 0 ≤ InnerProductGeometry.angle u v / 2 :=
    div_nonneg (InnerProductGeometry.angle_nonneg u v) zero_le_two
  have hpi : InnerProductGeometry.angle u v / 2 ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_right (InnerProductGeometry.angle_le_pi u v) zero_le_two
  have hjordan := Real.mul_le_sin h0 hpi
  have hmul := mul_le_mul_of_nonneg_left hjordan Real.pi_pos.le
  calc InnerProductGeometry.angle u v
      = Real.pi * (2 / Real.pi * (InnerProductGeometry.angle u v / 2)) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ Real.pi * Real.sin (InnerProductGeometry.angle u v / 2) := hmul
    _ = (Real.pi / 2) * (2 * Real.sin (InnerProductGeometry.angle u v / 2)) := by ring

/-- Open subsets of `OnePoint (EuclideanSpace ℝ (Fin n))` coincide with open subsets for the
spherical distance `sphericalDistRn n`. -/
theorem isOpen_iff_sphericalDistRn (n : ℕ)
    (s : Set (OnePoint (EuclideanSpace ℝ (Fin n)))) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, sphericalDistRn n x y < ε → y ∈ s := by
  let φ := stereographicSphereHomeomorph n
  have hs_iff : IsOpen s ↔ IsOpen (φ.symm ⁻¹' s) :=
    ⟨fun hs ↦ hs.preimage φ.symm.continuous, fun hs ↦ by
      simpa [preimage_preimage] using hs.preimage φ.continuous⟩
  rw [hs_iff, Metric.isOpen_iff]
  constructor
  · intro h x hx
    have hx' : φ x ∈ φ.symm ⁻¹' s := by
      rw [mem_preimage, φ.symm_apply_apply]
      exact hx
    obtain ⟨ε, hε, hball⟩ := h (φ x) hx'
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    have hdist : dist (φ y) (φ x) < ε := by
      rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
      exact (norm_sub_stereographicToSphere_le_sphericalDistRn n x y).trans_lt hy
    have hy' : φ y ∈ φ.symm ⁻¹' s := hball hdist
    rwa [mem_preimage, φ.symm_apply_apply] at hy'
  · intro h p hp
    obtain ⟨ε, hε, hball⟩ := h (φ.symm p) hp
    refine ⟨ε / (Real.pi / 2), div_pos hε Real.pi_div_two_pos, fun q hq ↦ ?_⟩
    have hsph : sphericalDistRn n (φ.symm p) (φ.symm q) < ε := by
      calc sphericalDistRn n (φ.symm p) (φ.symm q)
          ≤ (Real.pi / 2) *
              ‖(stereographicToSphere n (φ.symm p) : EuclideanSpace ℝ (Fin (n + 1))) -
                stereographicToSphere n (φ.symm q)‖ :=
            sphericalDistRn_le_pi_div_two_mul_norm_sub n (φ.symm p) (φ.symm q)
        _ = (Real.pi / 2) * dist q p := by
            rw [dist_comm, Subtype.dist_eq, dist_eq_norm]
            simp [φ]
        _ < (Real.pi / 2) * (ε / (Real.pi / 2)) :=
            mul_lt_mul_of_pos_left hq Real.pi_div_two_pos
        _ = ε := mul_div_cancel₀ ε Real.pi_div_two_pos.ne'
    exact hball (φ.symm q) hsph

/-! ### Specializations to `OnePoint ℂ` and `OnePoint (EuclideanSpace ℂ (Fin 2))` -/

/-- Canonical real linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending `z` to
`(z.re, z.im)`. -/
noncomputable def complexLinearIsometryReal2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- Definitional unfolding of `complexLinearIsometryReal2`. -/
theorem complexLinearIsometryReal2_def :
    complexLinearIsometryReal2 = Complex.orthonormalBasisOneI.repr :=
  rfl

@[simp, grind =]
theorem complexLinearIsometryReal2_apply_zero (z : ℂ) :
    complexLinearIsometryReal2 z 0 = z.re := by
  simp [complexLinearIsometryReal2, Complex.orthonormalBasisOneI_repr_apply]

@[simp, grind =]
theorem complexLinearIsometryReal2_apply_one (z : ℂ) :
    complexLinearIsometryReal2 z 1 = z.im := by
  simp [complexLinearIsometryReal2, Complex.orthonormalBasisOneI_repr_apply]

@[simp, grind =]
theorem complexLinearIsometryReal2_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    complexLinearIsometryReal2.symm x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply x

/-- Canonical real linear isometric equivalence
`EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)` sending `(z₀, z₁)` to
`(z₀.re, z₀.im, z₁.re, z₁.im)`. -/
noncomputable def complex2LinearIsometryReal4 :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Pi.orthonormalBasis (fun _ : Fin 2 ↦ Complex.orthonormalBasisOneI)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((Equiv.sigmaEquivProd (Fin 2) (Fin 2)).trans finProdFinEquiv))

/-- Definitional unfolding of `complex2LinearIsometryReal4`. -/
theorem complex2LinearIsometryReal4_def :
    complex2LinearIsometryReal4 =
      (Pi.orthonormalBasis (fun _ : Fin 2 ↦ Complex.orthonormalBasisOneI)).repr.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          ((Equiv.sigmaEquivProd (Fin 2) (Fin 2)).trans finProdFinEquiv)) :=
  rfl

@[simp, grind =]
theorem complex2LinearIsometryReal4_apply_zero (u : EuclideanSpace ℂ (Fin 2)) :
    complex2LinearIsometryReal4 u 0 = (u 0).re := by
  have h : finProdFinEquiv.symm (0 : Fin 4) = ((0 : Fin 2), (0 : Fin 2)) :=
    finProdFinEquiv.symm_apply_eq.2 rfl
  simpa [complex2LinearIsometryReal4, h, Complex.orthonormalBasisOneI_repr_apply] using
    (Pi.orthonormalBasis_repr (fun _ : Fin 2 ↦ Complex.orthonormalBasisOneI) u.ofLp ⟨0, 0⟩)

@[simp, grind =]
theorem complex2LinearIsometryReal4_apply_one (u : EuclideanSpace ℂ (Fin 2)) :
    complex2LinearIsometryReal4 u 1 = (u 0).im := by
  have h : finProdFinEquiv.symm (1 : Fin 4) = ((0 : Fin 2), (1 : Fin 2)) :=
    finProdFinEquiv.symm_apply_eq.2 rfl
  simpa [complex2LinearIsometryReal4, h, Complex.orthonormalBasisOneI_repr_apply] using
    (Pi.orthonormalBasis_repr (fun _ : Fin 2 ↦ Complex.orthonormalBasisOneI) u.ofLp ⟨0, 1⟩)

@[simp, grind =]
theorem complex2LinearIsometryReal4_apply_two (u : EuclideanSpace ℂ (Fin 2)) :
    complex2LinearIsometryReal4 u 2 = (u 1).re := by
  have h : finProdFinEquiv.symm (2 : Fin 4) = ((1 : Fin 2), (0 : Fin 2)) :=
    finProdFinEquiv.symm_apply_eq.2 rfl
  simpa [complex2LinearIsometryReal4, h, Complex.orthonormalBasisOneI_repr_apply] using
    (Pi.orthonormalBasis_repr (fun _ : Fin 2 ↦ Complex.orthonormalBasisOneI) u.ofLp ⟨1, 0⟩)

@[simp, grind =]
theorem complex2LinearIsometryReal4_apply_three (u : EuclideanSpace ℂ (Fin 2)) :
    complex2LinearIsometryReal4 u 3 = (u 1).im := by
  have h : finProdFinEquiv.symm (3 : Fin 4) = ((1 : Fin 2), (1 : Fin 2)) :=
    finProdFinEquiv.symm_apply_eq.2 rfl
  simpa [complex2LinearIsometryReal4, h, Complex.orthonormalBasisOneI_repr_apply] using
    (Pi.orthonormalBasis_repr (fun _ : Fin 2 ↦ Complex.orthonormalBasisOneI) u.ofLp ⟨1, 1⟩)

/-- Spherical distance `d_2` on the Riemann sphere `OnePoint ℂ`. -/
noncomputable def sphericalDistC (x y : OnePoint ℂ) : ℝ :=
  sphericalDistRn 2
    (OnePoint.map complexLinearIsometryReal2 x)
    (OnePoint.map complexLinearIsometryReal2 y)

/-- Definitional unfolding of `sphericalDistC`. -/
theorem sphericalDistC_def (x y : OnePoint ℂ) :
    sphericalDistC x y =
      sphericalDistRn 2
        (OnePoint.map complexLinearIsometryReal2 x)
        (OnePoint.map complexLinearIsometryReal2 y) :=
  rfl

@[simp, grind =]
theorem sphericalDistC_self (x : OnePoint ℂ) : sphericalDistC x x = 0 :=
  sphericalDistRn_self 2 _

/-- Symmetry of `sphericalDistC`. -/
theorem sphericalDistC_comm (x y : OnePoint ℂ) :
    sphericalDistC x y = sphericalDistC y x :=
  sphericalDistRn_comm 2 _ _

/-- Nonnegativity of `sphericalDistC`. -/
theorem sphericalDistC_nonneg (x y : OnePoint ℂ) : 0 ≤ sphericalDistC x y :=
  sphericalDistRn_nonneg 2 _ _

/-- `sphericalDistC` is bounded above by `π`. -/
theorem sphericalDistC_le_pi (x y : OnePoint ℂ) : sphericalDistC x y ≤ Real.pi :=
  sphericalDistRn_le_pi 2 _ _

@[simp, grind =]
theorem sphericalDistC_eq_zero_iff {x y : OnePoint ℂ} :
    sphericalDistC x y = 0 ↔ x = y := by
  rw [sphericalDistC_def, sphericalDistRn_eq_zero_iff]
  exact (complexLinearIsometryReal2.toHomeomorph.onePointCongr.injective).eq_iff

/-- Triangle inequality for `sphericalDistC`. -/
theorem sphericalDistC_triangle (x y z : OnePoint ℂ) :
    sphericalDistC x z ≤ sphericalDistC x y + sphericalDistC y z :=
  sphericalDistRn_triangle 2 _ _ _

/-- Open sets in `OnePoint ℂ` coincide with open sets for `sphericalDistC`. -/
theorem isOpen_iff_sphericalDistC (s : Set (OnePoint ℂ)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, sphericalDistC x y < ε → y ∈ s := by
  let e := complexLinearIsometryReal2.toHomeomorph.onePointCongr
  have hs : IsOpen s ↔ IsOpen (e.symm ⁻¹' s) :=
    ⟨fun h ↦ h.preimage e.symm.continuous, fun h ↦ by
      simpa [preimage_preimage] using h.preimage e.continuous⟩
  rw [hs, isOpen_iff_sphericalDistRn]
  constructor
  · intro h x hx
    have hx' : e x ∈ e.symm ⁻¹' s := by
      rw [mem_preimage, e.symm_apply_apply]
      exact hx
    obtain ⟨ε, hε, hball⟩ := h (e x) hx'
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    have hy' : e y ∈ e.symm ⁻¹' s := hball (e y) hy
    rwa [mem_preimage, e.symm_apply_apply] at hy'
  · intro h p hp
    obtain ⟨ε, hε, hball⟩ := h (e.symm p) hp
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    have hq' : sphericalDistC (e.symm p) (e.symm q) < ε := by
      change sphericalDistRn 2 (e (e.symm p)) (e (e.symm q)) < ε
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    exact hball (e.symm q) hq'

/-- Spherical distance `d_4` on the one-point compactification `OnePoint (EuclideanSpace ℂ (Fin 2))`
of `ℂ²`. -/
noncomputable def sphericalDistC2 (u v : OnePoint (EuclideanSpace ℂ (Fin 2))) : ℝ :=
  sphericalDistRn 4
    (OnePoint.map complex2LinearIsometryReal4 u)
    (OnePoint.map complex2LinearIsometryReal4 v)

/-- Definitional unfolding of `sphericalDistC2`. -/
theorem sphericalDistC2_def (u v : OnePoint (EuclideanSpace ℂ (Fin 2))) :
    sphericalDistC2 u v =
      sphericalDistRn 4
        (OnePoint.map complex2LinearIsometryReal4 u)
        (OnePoint.map complex2LinearIsometryReal4 v) :=
  rfl

@[simp, grind =]
theorem sphericalDistC2_self (u : OnePoint (EuclideanSpace ℂ (Fin 2))) :
    sphericalDistC2 u u = 0 :=
  sphericalDistRn_self 4 _

/-- Symmetry of `sphericalDistC2`. -/
theorem sphericalDistC2_comm (u v : OnePoint (EuclideanSpace ℂ (Fin 2))) :
    sphericalDistC2 u v = sphericalDistC2 v u :=
  sphericalDistRn_comm 4 _ _

/-- Nonnegativity of `sphericalDistC2`. -/
theorem sphericalDistC2_nonneg (u v : OnePoint (EuclideanSpace ℂ (Fin 2))) :
    0 ≤ sphericalDistC2 u v :=
  sphericalDistRn_nonneg 4 _ _

/-- `sphericalDistC2` is bounded above by `π`. -/
theorem sphericalDistC2_le_pi (u v : OnePoint (EuclideanSpace ℂ (Fin 2))) :
    sphericalDistC2 u v ≤ Real.pi :=
  sphericalDistRn_le_pi 4 _ _

@[simp, grind =]
theorem sphericalDistC2_eq_zero_iff {u v : OnePoint (EuclideanSpace ℂ (Fin 2))} :
    sphericalDistC2 u v = 0 ↔ u = v := by
  rw [sphericalDistC2_def, sphericalDistRn_eq_zero_iff]
  exact (complex2LinearIsometryReal4.toHomeomorph.onePointCongr.injective).eq_iff

/-- Triangle inequality for `sphericalDistC2`. -/
theorem sphericalDistC2_triangle (u v w : OnePoint (EuclideanSpace ℂ (Fin 2))) :
    sphericalDistC2 u w ≤ sphericalDistC2 u v + sphericalDistC2 v w :=
  sphericalDistRn_triangle 4 _ _ _

/-- Open sets in `OnePoint (EuclideanSpace ℂ (Fin 2))` coincide with open sets for
`sphericalDistC2`. -/
theorem isOpen_iff_sphericalDistC2 (s : Set (OnePoint (EuclideanSpace ℂ (Fin 2)))) :
    IsOpen s ↔ ∀ u ∈ s, ∃ ε > 0, ∀ v, sphericalDistC2 u v < ε → v ∈ s := by
  let e := complex2LinearIsometryReal4.toHomeomorph.onePointCongr
  have hs : IsOpen s ↔ IsOpen (e.symm ⁻¹' s) :=
    ⟨fun h ↦ h.preimage e.symm.continuous, fun h ↦ by
      simpa [preimage_preimage] using h.preimage e.continuous⟩
  rw [hs, isOpen_iff_sphericalDistRn]
  constructor
  · intro h u hu
    have hu' : e u ∈ e.symm ⁻¹' s := by
      rw [mem_preimage, e.symm_apply_apply]
      exact hu
    obtain ⟨ε, hε, hball⟩ := h (e u) hu'
    refine ⟨ε, hε, fun v hv ↦ ?_⟩
    have hv' : e v ∈ e.symm ⁻¹' s := hball (e v) hv
    rwa [mem_preimage, e.symm_apply_apply] at hv'
  · intro h p hp
    obtain ⟨ε, hε, hball⟩ := h (e.symm p) hp
    refine ⟨ε, hε, fun q hq ↦ ?_⟩
    have hq' : sphericalDistC2 (e.symm p) (e.symm q) < ε := by
      change sphericalDistRn 4 (e (e.symm p)) (e (e.symm q)) < ε
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    exact hball (e.symm q) hq'

/-- Spherical `MetricSpace` structure on `OnePoint ℂ` whose underlying topology is definitionally
`OnePoint.instTopologicalSpace`. -/
@[instance_reducible]
noncomputable def instMetricSpaceOnePointComplex : MetricSpace (OnePoint ℂ) :=
  MetricSpace.ofDistTopology sphericalDistC
    sphericalDistC_self
    sphericalDistC_comm
    sphericalDistC_triangle
    isOpen_iff_sphericalDistC
    (fun _ _ ↦ sphericalDistC_eq_zero_iff.1)

/-- Spherical `MetricSpace` structure on `OnePoint (EuclideanSpace ℂ (Fin 2))` whose underlying
topology is definitionally `OnePoint.instTopologicalSpace`. -/
@[instance_reducible]
noncomputable def instMetricSpaceOnePointComplex2 :
    MetricSpace (OnePoint (EuclideanSpace ℂ (Fin 2))) :=
  MetricSpace.ofDistTopology sphericalDistC2
    sphericalDistC2_self
    sphericalDistC2_comm
    sphericalDistC2_triangle
    isOpen_iff_sphericalDistC2
    (fun _ _ ↦ sphericalDistC2_eq_zero_iff.1)

scoped[Papers.arxiv_2211_05046] attribute [instance]
  instMetricSpaceOnePointComplex instMetricSpaceOnePointComplex2

/-- Definitional compatibility of `instMetricSpaceOnePointComplex` with the Alexandroff topology on
`OnePoint ℂ`. -/
theorem toTopologicalSpace_instMetricSpaceOnePointComplex :
    instMetricSpaceOnePointComplex.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (OnePoint ℂ)) :=
  rfl

/-- Definitional compatibility of `instMetricSpaceOnePointComplex2` with the Alexandroff topology
on `OnePoint (EuclideanSpace ℂ (Fin 2))`. -/
theorem toTopologicalSpace_instMetricSpaceOnePointComplex2 :
    instMetricSpaceOnePointComplex2.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (OnePoint (EuclideanSpace ℂ (Fin 2)))) :=
  rfl

section ScopedMetric

open scoped Papers.arxiv_2211_05046

@[simp, grind =]
theorem dist_onePoint_complex_eq (x y : OnePoint ℂ) :
    dist x y = sphericalDistC x y :=
  rfl

@[simp, grind =]
theorem dist_onePoint_complex2_eq (u v : OnePoint (EuclideanSpace ℂ (Fin 2))) :
    dist u v = sphericalDistC2 u v :=
  rfl

/-! ### Lipschitz estimates and Hausdorff dimension bridges on `OnePoint ℂ` -/

/-- The canonical inclusion `ℂ → OnePoint ℂ` is globally `π`-Lipschitz with respect to Euclidean
distance on `ℂ` and spherical distance `sphericalDistC` on `OnePoint ℂ`. -/
theorem sphericalDistC_coe_le_pi_mul_norm (z w : ℂ) :
    sphericalDistC (z : OnePoint ℂ) (w : OnePoint ℂ) ≤ Real.pi * ‖z - w‖ := by
  rw [sphericalDistC_def, OnePoint.map_some, OnePoint.map_some]
  set x := complexLinearIsometryReal2 z
  set y := complexLinearIsometryReal2 w
  have hden : 1 ≤ Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1) := by
    have hx1 : 1 ≤ Real.sqrt (‖x‖ ^ 2 + 1) := by
      nth_rw 1 [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
    have hy1 : 1 ≤ Real.sqrt (‖y‖ ^ 2 + 1) := by
      nth_rw 1 [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y‖])
    nlinarith
  have hchord :
      ‖(stereographicToSphere 2 x : EuclideanSpace ℝ (Fin 3)) - stereographicToSphere 2 y‖ ≤
        2 * ‖z - w‖ := by
    rw [norm_sub_stereographicToSphere_coe_coe]
    have hsub : ‖x - y‖ = ‖z - w‖ := by
      rw [← map_sub complexLinearIsometryReal2 z w, complexLinearIsometryReal2.norm_map]
    rw [hsub, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (z - w)]
  calc sphericalDistRn 2 x y
      ≤ (Real.pi / 2) *
          ‖(stereographicToSphere 2 x : EuclideanSpace ℝ (Fin 3)) - stereographicToSphere 2 y‖ :=
        sphericalDistRn_le_pi_div_two_mul_norm_sub 2 x y
    _ ≤ (Real.pi / 2) * (2 * ‖z - w‖) :=
        mul_le_mul_of_nonneg_left hchord Real.pi_div_two_pos.le
    _ = Real.pi * ‖z - w‖ := by ring

/-- `OnePoint.some : ℂ → OnePoint ℂ` is globally Lipschitz with constant `π`. -/
theorem lipschitzWith_onePoint_some_complex :
    LipschitzWith ⟨Real.pi, Real.pi_pos.le⟩ (OnePoint.some : ℂ → OnePoint ℂ) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  change dist (z : OnePoint ℂ) (w : OnePoint ℂ) ≤ Real.pi * dist z w
  simpa [dist_eq_norm] using sphericalDistC_coe_le_pi_mul_norm z w

/-- On any closed ball `Metric.closedBall (0 : ℂ) R`, the Euclidean distance `‖z - w‖` is bounded
by `((R ^ 2 + 1) / 2) * sphericalDistC z w`. -/
theorem norm_sub_le_sphericalDistC_of_mem_closedBall {R : ℝ} {z w : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) R) (hw : w ∈ Metric.closedBall (0 : ℂ) R) :
    ‖z - w‖ ≤ ((R ^ 2 + 1) / 2) * sphericalDistC (z : OnePoint ℂ) (w : OnePoint ℂ) := by
  have hzR : ‖z‖ ≤ R := by simpa [dist_zero_right] using hz
  have hwR : ‖w‖ ≤ R := by simpa [dist_zero_right] using hw
  have hR : 0 ≤ R := (norm_nonneg z).trans hzR
  set x := complexLinearIsometryReal2 z
  set y := complexLinearIsometryReal2 w
  have hx_norm : ‖x‖ = ‖z‖ := complexLinearIsometryReal2.norm_map z
  have hy_norm : ‖y‖ = ‖w‖ := complexLinearIsometryReal2.norm_map w
  have hsub : ‖x - y‖ = ‖z - w‖ := by
    rw [← map_sub complexLinearIsometryReal2 z w, complexLinearIsometryReal2.norm_map]
  have hsqrt_le :
      Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1) ≤ R ^ 2 + 1 := by
    have hx_le : Real.sqrt (‖x‖ ^ 2 + 1) ≤ Real.sqrt (R ^ 2 + 1) :=
      Real.sqrt_le_sqrt (by rw [hx_norm]; nlinarith [norm_nonneg z])
    have hy_le : Real.sqrt (‖y‖ ^ 2 + 1) ≤ Real.sqrt (R ^ 2 + 1) :=
      Real.sqrt_le_sqrt (by rw [hy_norm]; nlinarith [norm_nonneg w])
    calc Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1)
        ≤ Real.sqrt (R ^ 2 + 1) * Real.sqrt (R ^ 2 + 1) :=
          mul_le_mul hx_le hy_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = R ^ 2 + 1 := Real.mul_self_sqrt (by positivity)
  have hden_pos : 0 < Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1) := by positivity
  have hchord := norm_sub_stereographicToSphere_coe_coe 2 x y
  rw [hsub] at hchord
  have heq : 2 * ‖z - w‖ =
      (Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1)) *
        ‖(stereographicToSphere 2 x : EuclideanSpace ℝ (Fin 3)) - stereographicToSphere 2 y‖ := by
    rw [hchord]
    field_simp [hden_pos.ne']
  have hle1 : 2 * ‖z - w‖ ≤
      (R ^ 2 + 1) *
        ‖(stereographicToSphere 2 x : EuclideanSpace ℝ (Fin 3)) - stereographicToSphere 2 y‖ := by
    rw [heq]
    exact mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _)
  have hle2 :
      ‖(stereographicToSphere 2 x : EuclideanSpace ℝ (Fin 3)) - stereographicToSphere 2 y‖ ≤
        sphericalDistC (z : OnePoint ℂ) (w : OnePoint ℂ) := by
    rw [sphericalDistC_def, OnePoint.map_some, OnePoint.map_some]
    exact norm_sub_stereographicToSphere_le_sphericalDistRn 2 x y
  have hle3 : 2 * ‖z - w‖ ≤ (R ^ 2 + 1) * sphericalDistC (z : OnePoint ℂ) (w : OnePoint ℂ) :=
    hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity))
  linarith

/-- On the image in `OnePoint ℂ` of any closed ball `Metric.closedBall (0 : ℂ) R`, the inverse
map `OnePoint.elim · 0 id : OnePoint ℂ → ℂ` is Lipschitz with constant `(R ^ 2 + 1) / 2`. -/
theorem lipschitzOnWith_elim_image_closedBall (R : ℝ) :
    LipschitzOnWith ⟨(R ^ 2 + 1) / 2, by positivity⟩
      (fun p : OnePoint ℂ ↦ OnePoint.elim p 0 id)
      ((OnePoint.some : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) R) := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  change dist z w ≤ ((R ^ 2 + 1) / 2) * dist (z : OnePoint ℂ) (w : OnePoint ℂ)
  simpa [dist_eq_norm] using norm_sub_le_sphericalDistC_of_mem_closedBall hz hw

/-- For any subset `C` of `OnePoint ℂ`, the finite part `OnePoint.some ⁻¹' C ⊆ ℂ` has Hausdorff
dimension at most `dimH C`. -/
theorem dimH_preimage_some_le (C : Set (OnePoint ℂ)) :
    dimH (OnePoint.some ⁻¹' C) ≤ dimH C := by
  let S : Set ℂ := OnePoint.some ⁻¹' C
  have hcov : S = ⋃ n : ℕ, S ∩ Metric.closedBall (0 : ℂ) (n : ℝ) := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hz ↦ ⟨⌈‖z‖⌉₊, hz, Nat.le_ceil ‖z‖⟩, fun ⟨_, hz, _⟩ ↦ hz⟩
  rw [show OnePoint.some ⁻¹' C = S from rfl, hcov, dimH_iUnion]
  refine iSup_le fun n ↦ ?_
  let Tn : Set (OnePoint ℂ) := (OnePoint.some : ℂ → OnePoint ℂ) ''
    (S ∩ Metric.closedBall (0 : ℂ) (n : ℝ))
  have hlip : LipschitzOnWith ⟨((n : ℝ) ^ 2 + 1) / 2, by positivity⟩
      (fun p : OnePoint ℂ ↦ OnePoint.elim p 0 id) Tn :=
    (lipschitzOnWith_elim_image_closedBall (n : ℝ)).mono (image_mono inter_subset_right)
  have himg : (fun p : OnePoint ℂ ↦ OnePoint.elim p 0 id) '' Tn =
      S ∩ Metric.closedBall (0 : ℂ) (n : ℝ) := by
    ext z
    simp [Tn]
  have hsub : Tn ⊆ C := by
    rintro _ ⟨z, ⟨hzS, _⟩, rfl⟩
    exact hzS
  calc dimH (S ∩ Metric.closedBall (0 : ℂ) (n : ℝ))
      = dimH ((fun p : OnePoint ℂ ↦ OnePoint.elim p 0 id) '' Tn) := by rw [himg]
    _ ≤ dimH Tn := hlip.dimH_image_le
    _ ≤ dimH C := dimH_mono hsub

/-- Embedding a subset `S ⊆ ℂ` into `OnePoint ℂ` preserves its Hausdorff dimension. -/
theorem dimH_image_some_eq (S : Set ℂ) :
    dimH ((OnePoint.some : ℂ → OnePoint ℂ) '' S) = dimH S := by
  refine le_antisymm (lipschitzWith_onePoint_some_complex.dimH_image_le S) ?_
  have hpre : OnePoint.some ⁻¹' ((OnePoint.some : ℂ → OnePoint ℂ) '' S) = S :=
    preimage_image_eq S OnePoint.coe_injective
  simpa [hpre] using dimH_preimage_some_le ((OnePoint.some : ℂ → OnePoint ℂ) '' S)

/-- Adding or removing `∞` does not change Hausdorff dimension: for every `C : Set (OnePoint ℂ)`,
`dimH (OnePoint.some ⁻¹' C) = dimH C`. -/
theorem dimH_preimage_some_eq (C : Set (OnePoint ℂ)) :
    dimH (OnePoint.some ⁻¹' C) = dimH C := by
  refine le_antisymm (dimH_preimage_some_le C) ?_
  have hdecomp : C = (OnePoint.some : ℂ → OnePoint ℂ) '' (OnePoint.some ⁻¹' C) ∪ (C ∩ {∞}) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp
    | coe z => simp
  have hsub : (C ∩ {∞}).Subsingleton :=
    subsingleton_singleton.anti inter_subset_right
  have heq : dimH C = dimH (OnePoint.some ⁻¹' C) := by
    calc dimH C
        = max (dimH ((OnePoint.some : ℂ → OnePoint ℂ) '' (OnePoint.some ⁻¹' C)))
            (dimH (C ∩ {∞})) := by rw [← dimH_union, ← hdecomp]
      _ = dimH (OnePoint.some ⁻¹' C) := by
          simp [dimH_image_some_eq, hsub.dimH_zero]
  exact heq.le

end ScopedMetric

/-! ### Connected-component diameter `compDiam` and boundedness `IsOnePointBounded` -/

/-- Connected-component diameter `|Ω|` of a subset `Ω` of a pseudometric space, defined as the
supremum of the metric diameters of the connected components of `Ω`. -/
noncomputable def compDiam {X : Type*} [PseudoMetricSpace X] (Ω : Set X) : ℝ :=
  ENNReal.toReal (⨆ x ∈ Ω, Metric.ediam (connectedComponentIn Ω x))

/-- Definitional unfolding of `compDiam`. -/
theorem compDiam_def {X : Type*} [PseudoMetricSpace X] (Ω : Set X) :
    compDiam Ω = ENNReal.toReal (⨆ x ∈ Ω, Metric.ediam (connectedComponentIn Ω x)) :=
  rfl

@[simp, grind =]
theorem compDiam_empty {X : Type*} [PseudoMetricSpace X] :
    compDiam (∅ : Set X) = 0 := by
  simp [compDiam]

/-- `compDiam Ω` is always nonnegative. -/
theorem compDiam_nonneg {X : Type*} [PseudoMetricSpace X] (Ω : Set X) :
    0 ≤ compDiam Ω :=
  ENNReal.toReal_nonneg

/-- For a bounded subset `Ω`, `compDiam Ω ≤ Metric.diam Ω`. -/
theorem compDiam_le_diam {X : Type*} [PseudoMetricSpace X] {Ω : Set X}
    (hΩ : Bornology.IsBounded Ω) : compDiam Ω ≤ Metric.diam Ω := by
  rw [compDiam_def, Metric.diam]
  exact ENNReal.toReal_mono hΩ.ediam_ne_top
    (iSup₂_le fun x _ ↦ Metric.ediam_mono (connectedComponentIn_subset Ω x))

/-- For a preconnected subset `Ω`, `compDiam Ω` coincides with `Metric.diam Ω`. -/
theorem compDiam_eq_diam_of_isPreconnected {X : Type*} [PseudoMetricSpace X] {Ω : Set X}
    (hΩ : IsPreconnected Ω) : compDiam Ω = Metric.diam Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · rw [compDiam_def, Metric.diam]
    congr 1
    refine le_antisymm
      (iSup₂_le fun x _ ↦ Metric.ediam_mono (connectedComponentIn_subset Ω x)) ?_
    have heq : connectedComponentIn Ω x₀ = Ω :=
      subset_antisymm (connectedComponentIn_subset Ω x₀)
        (hΩ.subset_connectedComponentIn hx₀ Subset.rfl)
    exact le_iSup₂_of_le x₀ hx₀ (by rw [heq])

/-- For a connected subset `Ω`, `compDiam Ω` coincides with `Metric.diam Ω`. -/
theorem compDiam_eq_diam_of_isConnected {X : Type*} [PseudoMetricSpace X] {Ω : Set X}
    (hΩ : IsConnected Ω) : compDiam Ω = Metric.diam Ω :=
  compDiam_eq_diam_of_isPreconnected hΩ.isPreconnected

private lemma connectedComponentIn_iUnion_eq_of_isClopen {X : Type*} [TopologicalSpace X]
    {ι : Type*} {ω : ι → Set X}
    (hclopen : ∀ j, IsClopen ((Subtype.val : (⋃ i, ω i) → X) ⁻¹' ω j))
    (hconn : ∀ j, IsPreconnected (ω j)) {j : ι} {x : X} (hx : x ∈ ω j) :
    connectedComponentIn (⋃ i, ω i) x = ω j := by
  have hxU : x ∈ ⋃ i, ω i := mem_iUnion.2 ⟨j, hx⟩
  refine subset_antisymm ?_ ((hconn j).subset_connectedComponentIn hx (subset_iUnion ω j))
  rw [connectedComponentIn_eq_image hxU]
  rintro _ ⟨y, hy, rfl⟩
  have hsub : connectedComponent (⟨x, hxU⟩ : ⋃ i, ω i) ⊆
      (Subtype.val : (⋃ i, ω i) → X) ⁻¹' ω j :=
    (hclopen j).connectedComponent_subset hx
  exact hsub hy

private lemma toReal_iSup_ediam_eq {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    {ω : ι → Set X} (hbdd : Bornology.IsBounded (⋃ j, ω j)) :
    ENNReal.toReal (⨆ j, Metric.ediam (ω j)) = ⨆ j, Metric.diam (ω j) := by
  rcases isEmpty_or_nonempty ι with hI | hI
  · simp
  · set a : ENNReal := ⨆ j, Metric.ediam (ω j)
    have ha_le : a ≤ Metric.ediam (⋃ j, ω j) :=
      iSup_le fun j ↦ Metric.ediam_mono (subset_iUnion ω j)
    have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top hbdd.ediam_ne_top ha_le
    have hle_each : ∀ j, Metric.diam (ω j) ≤ a.toReal := fun j ↦
      ENNReal.toReal_mono ha_top (le_iSup (fun i ↦ Metric.ediam (ω i)) j)
    have hbdd_above : BddAbove (range fun j ↦ Metric.diam (ω j)) :=
      ⟨a.toReal, forall_mem_range.2 hle_each⟩
    refine le_antisymm ?_ (ciSup_le hle_each)
    have hb_nonneg : 0 ≤ ⨆ j, Metric.diam (ω j) := by
      obtain ⟨j₀⟩ := hI
      exact Metric.diam_nonneg.trans (le_ciSup hbdd_above j₀)
    refine ENNReal.toReal_le_of_le_ofReal hb_nonneg (iSup_le fun j ↦ ?_)
    have hj_top : Metric.ediam (ω j) ≠ ⊤ :=
      ne_top_of_le_ne_top ha_top (le_iSup (fun i ↦ Metric.ediam (ω i)) j)
    rw [← ENNReal.ofReal_toReal hj_top]
    exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd_above j)

/-- For a bounded union of pairwise disjoint open connected sets `ω j`, the connected-component
diameter `compDiam (⋃ j, ω j)` equals `⨆ j, compDiam (ω j)`. -/
theorem compDiam_iUnion_disjoint_of_isBounded {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    {ω : ι → Set X} (hbdd : Bornology.IsBounded (⋃ j, ω j))
    (hopen : ∀ j, IsOpen (ω j)) (hconn : ∀ j, IsConnected (ω j))
    (hdisj : Pairwise (Disjoint on ω)) :
    compDiam (⋃ j, ω j) = ⨆ j, compDiam (ω j) := by
  classical
  have hclopen : ∀ j, IsClopen ((Subtype.val : (⋃ i, ω i) → X) ⁻¹' ω j) := by
    intro j
    have ho : IsOpen ((Subtype.val : (⋃ i, ω i) → X) ⁻¹' ω j) :=
      (hopen j).preimage continuous_subtype_val
    have hcompl : ((Subtype.val : (⋃ i, ω i) → X) ⁻¹' ω j)ᶜ =
        ⋃ (i : ι) (_ : i ≠ j), (Subtype.val : (⋃ k, ω k) → X) ⁻¹' ω i := by
      ext ⟨z, hz⟩
      simp only [mem_compl_iff, mem_preimage, mem_iUnion]
      constructor
      · intro hzj
        obtain ⟨i, hzi⟩ := mem_iUnion.1 hz
        exact ⟨i, fun hij ↦ hzj (hij ▸ hzi), hzi⟩
      · rintro ⟨i, hij, hzi⟩ hzj
        exact (hdisj hij).le_bot ⟨hzi, hzj⟩
    refine ⟨isOpen_compl_iff.1 ?_, ho⟩
    rw [hcompl]
    exact isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (hopen i).preimage continuous_subtype_val
  have heq_ediam :
      (⨆ x ∈ ⋃ j, ω j, Metric.ediam (connectedComponentIn (⋃ i, ω i) x)) =
        ⨆ j, Metric.ediam (ω j) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun x hx ↦ ?_
      obtain ⟨j, hxj⟩ := mem_iUnion.1 hx
      rw [connectedComponentIn_iUnion_eq_of_isClopen hclopen
        (fun i ↦ (hconn i).isPreconnected) hxj]
      exact le_iSup (fun i ↦ Metric.ediam (ω i)) j
    · refine iSup_le fun j ↦ ?_
      obtain ⟨x, hx⟩ := (hconn j).nonempty
      refine le_iSup₂_of_le x (mem_iUnion.2 ⟨j, hx⟩) ?_
      rw [connectedComponentIn_iUnion_eq_of_isClopen hclopen
        (fun i ↦ (hconn i).isPreconnected) hx]
  rw [compDiam_def, heq_ediam, toReal_iSup_ediam_eq hbdd]
  congr 1
  ext j
  exact (compDiam_eq_diam_of_isConnected (hconn j)).symm

/-- In a compact pseudometric space (such as `OnePoint ℂ` or `OnePoint (EuclideanSpace ℂ (Fin 2))`),
the connected-component diameter of a pairwise disjoint union of open connected subsets equals the
supremum of their individual diameters. -/
theorem compDiam_iUnion_disjoint {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {ι : Type*}
    {ω : ι → Set X} (hopen : ∀ j, IsOpen (ω j)) (hconn : ∀ j, IsConnected (ω j))
    (hdisj : Pairwise (Disjoint on ω)) :
    compDiam (⋃ j, ω j) = ⨆ j, compDiam (ω j) :=
  compDiam_iUnion_disjoint_of_isBounded Metric.isBounded_of_compactSpace hopen hconn hdisj

/-- Equivalent `Metric.diam` form of `compDiam_iUnion_disjoint`. -/
theorem compDiam_iUnion_disjoint_eq_iSup_diam {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ι : Type*} {ω : ι → Set X} (hopen : ∀ j, IsOpen (ω j)) (hconn : ∀ j, IsConnected (ω j))
    (hdisj : Pairwise (Disjoint on ω)) :
    compDiam (⋃ j, ω j) = ⨆ j, Metric.diam (ω j) := by
  rw [compDiam_iUnion_disjoint hopen hconn hdisj]
  congr 1
  ext j
  exact compDiam_eq_diam_of_isConnected (hconn j)

/-- A subset `Ω` of `OnePoint X` is bounded in the one-point compactification sense if `Ω ∩ U = ∅`
for some open neighborhood `U` of `(∞ : OnePoint X)`. -/
def IsOnePointBounded {X : Type*} [TopologicalSpace X] (Ω : Set (OnePoint X)) : Prop :=
  ∃ U : Set (OnePoint X), IsOpen U ∧ (∞ : OnePoint X) ∈ U ∧ Ω ∩ U = ∅

/-- Definitional unfolding of `IsOnePointBounded`. -/
theorem isOnePointBounded_def {X : Type*} [TopologicalSpace X] (Ω : Set (OnePoint X)) :
    IsOnePointBounded Ω ↔
      ∃ U : Set (OnePoint X), IsOpen U ∧ (∞ : OnePoint X) ∈ U ∧ Ω ∩ U = ∅ :=
  Iff.rfl

@[simp, grind =]
theorem isOnePointBounded_iff {X : Type*} [TopologicalSpace X] {Ω : Set (OnePoint X)} :
    IsOnePointBounded Ω ↔
      ∃ U : Set (OnePoint X), IsOpen U ∧ (∞ : OnePoint X) ∈ U ∧ Ω ∩ U = ∅ :=
  Iff.rfl

/-- `Ω ⊆ OnePoint X` is bounded if and only if `∞` does not lie in `closure Ω`. -/
theorem isOnePointBounded_iff_infty_notMem_closure {X : Type*} [TopologicalSpace X]
    {Ω : Set (OnePoint X)} :
    IsOnePointBounded Ω ↔ (∞ : OnePoint X) ∉ closure Ω := by
  rw [isOnePointBounded_iff, mem_closure_iff]
  push Not
  refine ⟨fun ⟨U, hUo, hinf, hdisj⟩ ↦ ⟨U, hUo, hinf, by simpa [inter_comm] using hdisj⟩,
    fun ⟨U, hUo, hinf, hdisj⟩ ↦ ⟨U, hUo, hinf, by simpa [inter_comm] using hdisj⟩⟩

/-- In a proper normed space `E` (such as `ℂ` or `EuclideanSpace ℂ (Fin 2)`), a subset
`Ω ⊆ OnePoint E` is bounded in the one-point compactification sense if and only if `∞ ∉ Ω` and
its finite preimage `(↑) ⁻¹' Ω ⊆ E` is bounded in the metric bornology. -/
theorem isOnePointBounded_iff_isBounded {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {Ω : Set (OnePoint E)} :
    IsOnePointBounded Ω ↔
      (∞ : OnePoint E) ∉ Ω ∧ Bornology.IsBounded (((↑) : E → OnePoint E) ⁻¹' Ω) := by
  constructor
  · rintro ⟨U, hUo, hinfU, hdisj⟩
    have hinf_not : (∞ : OnePoint E) ∉ Ω := fun hinfΩ ↦
      eq_empty_iff_forall_notMem.1 hdisj ∞ ⟨hinfΩ, hinfU⟩
    have hUcomp : IsCompact (((↑) : E → OnePoint E) ⁻¹' U)ᶜ :=
      ((OnePoint.isOpen_iff_of_mem hinfU).1 hUo).2
    have hsub : ((↑) : E → OnePoint E) ⁻¹' Ω ⊆ (((↑) : E → OnePoint E) ⁻¹' U)ᶜ := by
      intro x hxΩ hxU
      exact eq_empty_iff_forall_notMem.1 hdisj (x : OnePoint E) ⟨hxΩ, hxU⟩
    exact ⟨hinf_not, hUcomp.isBounded.subset hsub⟩
  · rintro ⟨hinf_not, hbdd⟩
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.1 hbdd
    let K : Set E := Metric.closedBall (0 : E) R
    let U : Set (OnePoint E) := (((↑) : E → OnePoint E) '' K)ᶜ
    have hUo : IsOpen U :=
      OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩
    have hinfU : (∞ : OnePoint E) ∈ U := OnePoint.infty_notMem_image_coe
    refine ⟨U, hUo, hinfU, eq_empty_iff_forall_notMem.2 ?_⟩
    rintro z ⟨hzΩ, hzU⟩
    induction z using OnePoint.rec with
    | infty => exact hinf_not hzΩ
    | coe x => exact hzU ⟨x, hR hzΩ, rfl⟩

/-- The coerced image of a subset `s ⊆ E` in `OnePoint E` is bounded in the one-point
compactification sense if and only if `s` is bounded in `E`. -/
@[grind =]
theorem isOnePointBounded_image_coe_iff {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {s : Set E} :
    IsOnePointBounded (((↑) : E → OnePoint E) '' s) ↔ Bornology.IsBounded s := by
  rw [isOnePointBounded_iff_isBounded, preimage_image_eq s OnePoint.coe_injective]
  simp

end Papers.arxiv_2211_05046
