module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Connor Jackman, Serge Tabachnikov,
   "Bicycling geodesics are Kirchhoff rods", arXiv:2208.11242, https://arxiv.org/abs/2208.11242,
   DOI: https://doi.org/10.1088/1361-6544/acd613. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.Geometry.SubRiemannian.HorizontalDistribution
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Bicycling Geodesics and Kirchhoff Rods

Shared canonical definitions and `@[simp]`/`_def` API for the formalization of Gil Bor,
Connor Jackman, and Serge Tabachnikov, *"Bicycling geodesics are Kirchhoff rods"*
(`arXiv:2208.11242`, `DOI: 10.1088/1361-6544/acd613`):

* Ambient Euclidean spaces `BikeSpace n`, `EuclideanR3`, unit sphere `BikeSphere n`,
  configuration space `BikeConfig n = ℝ^n × S^{n-1}`, and back-wheel map `backTrack`.
* The no-skid distribution `noSkidSpace` (and its intrinsic manifold counterpart `noSkidDist`),
  canonical orthonormal frame `noSkidFrame`, sub-Riemannian metric `noSkidMetric`, front-track
  length `frontLength`, Carnot–Carathéodory distance `bikeCCDist`, bicycle paths
  `IsBicyclePathOn` / `IsBicyclePath`, and variational bicycle geodesics
  `IsCriticalBicyclePathOn` / `IsBicycleGeodesic`.
* Normal sub-Riemannian Hamiltonian equations `IsNormalBikeHamOn` / `IsNormalBikeHam`,
  Kirchhoff rod curvature–torsion ODEs `kirchhoffRodODE` / `bikeGeodesicODE` with parameters
  `kirchhoffRodParams`, Killing magnetic fields `killingMagField` and `IsKillingMagTrajectory`,
  and signed Frenet–Serret frames `IsSignedFrenetFrameOn` / `IsSignedFrenetFrame`.
* Planar curves `IsPlanarCurve`, non-linear curves `IsNonLinearCurve`, circular tracks
  `IsUnitCircleTrack`, the bicycle correspondence involution `bicycleFlip`, and elliptic
  invariants (`monodromyOmega`, `monodromyModulus`, `monodromyParamA`, `monodromyParamB`,
  `ellipticEInc`, `ellipticPiInc`).

## Source correspondence

* `arXiv:2208.11242` (`main.tex`):
  - §1 (`main.tex:149-268`): `BikeConfig`, `backTrack`, `IsBicyclePathOn`, `IsBicycleGeodesic`,
    `kirchhoffRodODE`, `bikeGeodesicODE`, `kirchhoffRodParams`, `killingMagField`,
    `IsKillingMagTrajectory`.
  - §2.1–2.2 (`main.tex:318-677`): `noSkidSpace`, `noSkidDist`, `noSkidFrame`, `noSkidMetric`,
    `IsNormalBikeHamOn`, `IsNormalBikeHam`, `IsSignedFrenetFrame`.
  - §3.1, §3.6, Appendix A (`main.tex:780-1499`): `IsNonLinearCurve`, `IsPlanarCurve`,
    `IsUnitCircleTrack`, `bicycleFlip`, `monodromyOmega`, `monodromyModulus`,
    `monodromyParamA`, `monodromyParamB`, `ellipticEInc`, `ellipticPiInc`.

-/

namespace Papers.arxiv_2208_11242

open MeasureTheory Set
open scoped EuclideanSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Configuration space and back-wheel projection -/

/-- The `n`-dimensional Euclidean ambient space $\mathbb{R}^n$. -/
public abbrev BikeSpace (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- Three-dimensional Euclidean ambient space $\mathbb{R}^3$. -/
public abbrev EuclideanR3 : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- The unit sphere $S^{n-1} \subset \mathbb{R}^n$ of bicycle frame directions. -/
public abbrev BikeSphere (n : ℕ) : Type :=
  Metric.sphere (0 : BikeSpace n) 1

/-- Bicycling configuration space $Q = \mathbb{R}^n \times S^{n-1}$, storing `(front, frame)`. -/
public abbrev BikeConfig (n : ℕ) : Type :=
  BikeSpace n × BikeSphere n

public section

/-- Intrinsic product manifold model with corners for `BikeConfig (m + 1)`. -/
noncomputable abbrev bikeModel (m : ℕ) :
    ModelWithCorners ℝ (BikeSpace (m + 1) × EuclideanSpace ℝ (Fin m))
      (ModelProd (BikeSpace (m + 1)) (EuclideanSpace ℝ (Fin m))) :=
  (𝓘(ℝ, BikeSpace (m + 1))).prod (𝓡 m)

/-- Back-wheel position $\mathbf{y} = \mathbf{x} - \mathbf{v}$ associated to `(x, v) ∈ Q`. -/
def backTrack {n : ℕ} (q : BikeConfig n) : BikeSpace n :=
  q.1 - (q.2 : BikeSpace n)

/-- Definitional unfolding of `backTrack`. -/
lemma backTrack_def {n : ℕ} (q : BikeConfig n) :
    backTrack q = q.1 - (q.2 : BikeSpace n) := by
  rfl

/-- Evaluation of `backTrack` on a pair `(x, v)`. -/
@[simp, grind =]
lemma backTrack_apply {n : ℕ} (x : BikeSpace n) (v : BikeSphere n) :
    backTrack (x, v) = x - (v : BikeSpace n) := by
  rfl

/-- Back-wheel trajectory $\mathbf{y}(t) = \mathbf{x}(t) - \mathbf{v}(t)$. -/
def backCurve {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n) (t : ℝ) : BikeSpace n :=
  x t - (v t : BikeSpace n)

/-- Definitional unfolding of `backCurve`. -/
lemma backCurve_def {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n) (t : ℝ) :
    backCurve x v t = x t - (v t : BikeSpace n) := by
  rfl

/-- Evaluation of `backCurve`. -/
@[simp, grind =]
lemma backCurve_apply {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n) (t : ℝ) :
    backCurve x v t = x t - (v t : BikeSpace n) := by
  rfl

/-- Every `v : BikeSphere n` has Euclidean norm `1`. -/
lemma norm_bikeSphere_coe {n : ℕ} (v : BikeSphere n) : ‖(v : BikeSpace n)‖ = 1 := by
  have hv := v.2
  simp only [Metric.mem_sphere, dist_zero_right] at hv
  exact hv

/-- Every `v : BikeSphere n` satisfies `⟪(v : BikeSpace n), (v : BikeSpace n)⟫ = 1`. -/
lemma inner_bikeSphere_self {n : ℕ} (v : BikeSphere n) :
    ⟪(v : BikeSpace n), (v : BikeSpace n)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_bikeSphere_coe, one_pow]

/-- Negation on `BikeSphere n` (`v ↦ -v`). -/
def negSphere {n : ℕ} (v : BikeSphere n) : BikeSphere n :=
  ⟨-(v : BikeSpace n), by simp [norm_bikeSphere_coe v]⟩

/-- Definitional unfolding of `negSphere`. -/
lemma negSphere_def {n : ℕ} (v : BikeSphere n) :
    (negSphere v : BikeSpace n) = -(v : BikeSpace n) := by
  rfl

/-- Coercion of `negSphere v` to `BikeSpace n`. -/
@[simp, grind =]
lemma coe_negSphere {n : ℕ} (v : BikeSphere n) :
    (negSphere v : BikeSpace n) = -(v : BikeSpace n) := by
  rfl

/-- `negSphere` is an involution on `BikeSphere n`. -/
@[simp]
lemma negSphere_negSphere {n : ℕ} (v : BikeSphere n) :
    negSphere (negSphere v) = v := by
  ext i
  simp

/-! ### 2. No-skid distribution, bicycle paths, and sub-Riemannian distance -/

/-- The no-skid horizontal subspace $\mathscr{D}_{(x,v)} \subset \mathbb{R}^n \times \mathbb{R}^n$
at frame direction `v ∈ S^{n-1}`, consisting of `(x', v')` satisfying
$\mathbf{v}' = \mathbf{x}' - \langle \mathbf{x}', \mathbf{v} \rangle \mathbf{v}$. -/
def noSkidSpace {n : ℕ} (v : BikeSphere n) : Submodule ℝ (BikeSpace n × BikeSpace n) where
  carrier := { w : BikeSpace n × BikeSpace n |
    w.2 = w.1 - ⟪w.1, (v : BikeSpace n)⟫ • (v : BikeSpace n) }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Prod.snd_add, Prod.fst_add, ha, hb, inner_add_left, add_smul]
    abel
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Prod.smul_snd, Prod.smul_fst, ha, real_inner_smul_left, smul_sub, smul_smul]

/-- Membership characterization for `noSkidSpace`. -/
@[simp, grind =]
lemma mem_noSkidSpace_iff {n : ℕ} {v : BikeSphere n} {w : BikeSpace n × BikeSpace n} :
    w ∈ noSkidSpace v ↔ w.2 = w.1 - ⟪w.1, (v : BikeSpace n)⟫ • (v : BikeSpace n) := by
  rfl

/-- Every vector `(x', v')` in `noSkidSpace v` is tangent to the sphere (`⟪v', v⟫ = 0`). -/
lemma inner_snd_bikeSphere_eq_zero_of_mem_noSkidSpace {n : ℕ} {v : BikeSphere n}
    {w : BikeSpace n × BikeSpace n} (hw : w ∈ noSkidSpace v) :
    ⟪w.2, (v : BikeSpace n)⟫ = 0 := by
  rw [(mem_noSkidSpace_iff.mp hw), inner_sub_left, real_inner_smul_left, inner_bikeSphere_self,
    mul_one, sub_self]

/-- The `i`-th canonical horizontal frame vector
$\xi_i = \partial_{x_i} + \partial_{v_i} - v_i \mathbf{n}$ of $\mathscr{D}$ at `v`. -/
noncomputable def noSkidFrame {n : ℕ} (v : BikeSphere n) (i : Fin n) :
    BikeSpace n × BikeSpace n :=
  (EuclideanSpace.single i (1 : ℝ),
    EuclideanSpace.single i (1 : ℝ) -
      ⟪EuclideanSpace.single i (1 : ℝ), (v : BikeSpace n)⟫ • (v : BikeSpace n))

/-- Definitional unfolding of `noSkidFrame`. -/
lemma noSkidFrame_def {n : ℕ} (v : BikeSphere n) (i : Fin n) :
    noSkidFrame v i =
      (EuclideanSpace.single i (1 : ℝ),
        EuclideanSpace.single i (1 : ℝ) -
          ⟪EuclideanSpace.single i (1 : ℝ), (v : BikeSpace n)⟫ • (v : BikeSpace n)) := by
  rfl

/-- Each `noSkidFrame v i` lies in `noSkidSpace v`. -/
lemma noSkidFrame_mem_noSkidSpace {n : ℕ} (v : BikeSphere n) (i : Fin n) :
    noSkidFrame v i ∈ noSkidSpace v := by
  simp [noSkidFrame_def]

/-- Sub-Riemannian metric $g$ on `noSkidSpace v`: inner product of front-wheel velocities
$g((x'_1, v'_1), (x'_2, v'_2)) = \langle x'_1, x'_2 \rangle$. -/
noncomputable def noSkidMetric {n : ℕ} {v : BikeSphere n} (w₁ w₂ : noSkidSpace v) : ℝ :=
  ⟪w₁.1.1, w₂.1.1⟫

/-- Evaluation formula for `noSkidMetric`. -/
@[simp, grind =]
lemma noSkidMetric_apply {n : ℕ} {v : BikeSphere n} (w₁ w₂ : noSkidSpace v) :
    noSkidMetric w₁ w₂ = ⟪w₁.1.1, w₂.1.1⟫ := by
  rfl

/-- Intrinsic no-skid horizontal distribution $\mathscr{D} \subset T Q$ on the smooth manifold
`BikeConfig (m + 1)`. -/
noncomputable def noSkidDist (m : ℕ)
    (q : BikeConfig (m + 1)) : Submodule ℝ (TangentSpace (bikeModel m) q) where
  carrier := { w : TangentSpace (bikeModel m) q |
    mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) q.2 w.2 =
      w.1 - ⟪w.1, (q.2 : BikeSpace (m + 1))⟫ • (q.2 : BikeSpace (m + 1)) }
  zero_mem' := by
    change mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) q.2 0 =
      (0 : BikeSpace (m + 1)) -
        ⟪(0 : BikeSpace (m + 1)), (q.2 : BikeSpace (m + 1))⟫ • (q.2 : BikeSpace (m + 1))
    simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    let f := mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) q.2
    have hadd : f (a + b).2 = f a.2 + f b.2 := f.map_add a.2 b.2
    change f (a + b).2 = _
    rw [hadd, ha, hb]
    have h1 : (a + b).1 = a.1 + b.1 := rfl
    rw [h1, inner_add_left, add_smul]
    abel
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    let f := mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) q.2
    have hsmul : f (c • a).2 = c • f a.2 := f.map_smul c a.2
    change f (c • a).2 = _
    rw [hsmul, ha]
    have h1 : (c • a).1 = c • a.1 := rfl
    rw [h1, real_inner_smul_left, smul_sub, smul_smul]

/-- Membership characterization for `noSkidDist`. -/
@[simp, grind =]
lemma mem_noSkidDist_iff {m : ℕ}
    {q : BikeConfig (m + 1)} {w : TangentSpace (bikeModel m) q} :
    w ∈ noSkidDist m q ↔
      mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) q.2 w.2 =
        w.1 - ⟪w.1, (q.2 : BikeSpace (m + 1))⟫ • (q.2 : BikeSpace (m + 1)) := by
  rfl

/-- A pair of curves `(x, v)` is a **bicycle path** on `s ⊆ ℝ` if both components are `C¹` on `s`
and satisfy the no-skid equation `v'(t) = x'(t) - ⟪x'(t), v(t)⟫ v(t)` on `s`. -/
def IsBicyclePathOn {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n)
    (s : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 x s ∧
    ContDiffOn ℝ 1 (fun t ↦ (v t : BikeSpace n)) s ∧
    ∀ t ∈ s,
      derivWithin (fun u ↦ (v u : BikeSpace n)) s t =
        derivWithin x s t - ⟪derivWithin x s t, (v t : BikeSpace n)⟫ • (v t : BikeSpace n)

/-- Pointwise characterization of `IsBicyclePathOn`. -/
lemma isBicyclePathOn_iff {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    {s : Set ℝ} :
    IsBicyclePathOn x v s ↔
      ContDiffOn ℝ 1 x s ∧
        ContDiffOn ℝ 1 (fun t ↦ (v t : BikeSpace n)) s ∧
        ∀ t ∈ s,
          derivWithin (fun u ↦ (v u : BikeSpace n)) s t =
            derivWithin x s t -
              ⟪derivWithin x s t, (v t : BikeSpace n)⟫ • (v t : BikeSpace n) := by
  rfl

/-- Global `C¹` bicycle path on `ℝ`. -/
def IsBicyclePath {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n) : Prop :=
  ContDiff ℝ 1 x ∧
    ContDiff ℝ 1 (fun t ↦ (v t : BikeSpace n)) ∧
    ∀ t : ℝ,
      deriv (fun u ↦ (v u : BikeSpace n)) t =
        deriv x t - ⟪deriv x t, (v t : BikeSpace n)⟫ • (v t : BikeSpace n)

/-- Pointwise characterization of `IsBicyclePath`. -/
@[simp, grind =]
lemma isBicyclePath_iff {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} :
    IsBicyclePath x v ↔
      ContDiff ℝ 1 x ∧
        ContDiff ℝ 1 (fun t ↦ (v t : BikeSpace n)) ∧
        ∀ t : ℝ,
          deriv (fun u ↦ (v u : BikeSpace n)) t =
            deriv x t - ⟪deriv x t, (v t : BikeSpace n)⟫ • (v t : BikeSpace n) := by
  rfl

/-- Global bicycle path equals `IsBicyclePathOn` on `Set.univ`. -/
lemma isBicyclePath_iff_on_univ {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} :
    IsBicyclePath x v ↔ IsBicyclePathOn x v Set.univ := by
  simp [IsBicyclePath, IsBicyclePathOn, contDiffOn_univ, derivWithin_univ]

/-- Unit-speed global bicycle path on `ℝ`: `‖x'(t)‖ = 1` everywhere. -/
def IsUnitSpeedBicyclePath {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n) : Prop :=
  IsBicyclePath x v ∧ ∀ t : ℝ, ‖deriv x t‖ = 1

/-- Characterization of `IsUnitSpeedBicyclePath`. -/
@[simp, grind =]
lemma isUnitSpeedBicyclePath_iff {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} :
    IsUnitSpeedBicyclePath x v ↔ IsBicyclePath x v ∧ ∀ t : ℝ, ‖deriv x t‖ = 1 := by
  rfl

/-- Sub-Riemannian (front-track) length $\int_a^b |\mathbf{x}'(t)|\,dt$ of a bicycle path. -/
noncomputable def frontLength {n : ℕ} (x : ℝ → BikeSpace n) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ‖deriv x t‖

/-- Definitional unfolding of `frontLength`. -/
lemma frontLength_def {n : ℕ} (x : ℝ → BikeSpace n) (a b : ℝ) :
    frontLength x a b = ∫ t in a..b, ‖deriv x t‖ := by
  rfl

/-- `frontLength` is nonnegative whenever `a ≤ b`. -/
lemma frontLength_nonneg {n : ℕ} (x : ℝ → BikeSpace n) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ frontLength x a b := by
  rw [frontLength_def]
  exact intervalIntegral.integral_nonneg hab fun t _ ↦ norm_nonneg _

/-- Sub-Riemannian Carnot–Carathéodory distance on `BikeConfig n`, defined as the infimum of
`frontLength` over all `C¹` bicycle paths on `[0, 1]` joining `q₀` to `q₁`. -/
noncomputable def bikeCCDist {n : ℕ} (q₀ q₁ : BikeConfig n) : ENNReal :=
  ⨅ (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n)
    (_ : IsBicyclePathOn x v (Set.Icc 0 1))
    (_ : x 0 = q₀.1) (_ : v 0 = q₀.2) (_ : x 1 = q₁.1) (_ : v 1 = q₁.2),
    ENNReal.ofReal (frontLength x 0 1)

/-- Definitional unfolding of `bikeCCDist`. -/
lemma bikeCCDist_def {n : ℕ} (q₀ q₁ : BikeConfig n) :
    bikeCCDist q₀ q₁ =
      ⨅ (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n)
        (_ : IsBicyclePathOn x v (Set.Icc 0 1))
        (_ : x 0 = q₀.1) (_ : v 0 = q₀.2) (_ : x 1 = q₁.1) (_ : v 1 = q₁.2),
        ENNReal.ofReal (frontLength x 0 1) := by
  rfl

/-- A bicycle path `(x, v)` is **critical for length** on `[a, b]` if every smooth (`C²`)
fixed-endpoint 1-parameter family of bicycle paths `(X ε, V ε)` through `(x, v)` on `[a, b]`
has zero first variation of `frontLength`. -/
def IsCriticalBicyclePathOn {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n)
    (a b : ℝ) : Prop :=
  ∀ (δ : ℝ) (_ : 0 < δ) (X : ℝ → ℝ → BikeSpace n) (V : ℝ → ℝ → BikeSphere n),
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) →
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (V p.1 p.2 : BikeSpace n))
      (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) →
    (∀ t ∈ Set.Icc a b, X 0 t = x t ∧ V 0 t = v t) →
    (∀ ε ∈ Set.Ioo (-δ) δ, IsBicyclePathOn (X ε) (V ε) (Set.Icc a b)) →
    (∀ ε ∈ Set.Ioo (-δ) δ, X ε a = x a ∧ X ε b = x b ∧ V ε a = v a ∧ V ε b = v b) →
    HasDerivAt (fun ε ↦ frontLength (X ε) a b) 0 0

/-- Definitional unfolding of `IsCriticalBicyclePathOn`. -/
lemma isCriticalBicyclePathOn_def {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n)
    (a b : ℝ) :
    IsCriticalBicyclePathOn x v a b =
      (∀ (δ : ℝ) (_ : 0 < δ) (X : ℝ → ℝ → BikeSpace n) (V : ℝ → ℝ → BikeSphere n),
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2) (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) →
        ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (V p.1 p.2 : BikeSpace n))
          (Set.Ioo (-δ) δ ×ˢ Set.Icc a b) →
        (∀ t ∈ Set.Icc a b, X 0 t = x t ∧ V 0 t = v t) →
        (∀ ε ∈ Set.Ioo (-δ) δ, IsBicyclePathOn (X ε) (V ε) (Set.Icc a b)) →
        (∀ ε ∈ Set.Ioo (-δ) δ, X ε a = x a ∧ X ε b = x b ∧ V ε a = v a ∧ V ε b = v b) →
        HasDerivAt (fun ε ↦ frontLength (X ε) a b) 0 0) := by
  rfl

/-- A global regular `C²` bicycle path `(x, v)` is a **bicycle geodesic** if it is critical for
`frontLength` on every bounded subinterval `[a, b]` (`a < b`). -/
def IsBicycleGeodesic {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n) : Prop :=
  ContDiff ℝ 2 x ∧ ContDiff ℝ 2 (fun t ↦ (v t : BikeSpace n)) ∧
    IsBicyclePath x v ∧ (∀ t : ℝ, deriv x t ≠ 0) ∧
    ∀ a b : ℝ, a < b → IsCriticalBicyclePathOn x v a b

/-- Characterization of `IsBicycleGeodesic`. -/
lemma isBicycleGeodesic_iff {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} :
    IsBicycleGeodesic x v ↔
      ContDiff ℝ 2 x ∧ ContDiff ℝ 2 (fun t ↦ (v t : BikeSpace n)) ∧
        IsBicyclePath x v ∧ (∀ t : ℝ, deriv x t ≠ 0) ∧
        ∀ a b : ℝ, a < b → IsCriticalBicyclePathOn x v a b := by
  rfl

/-- A bicycle path `(x, v)` is a **global minimizer** if on every `[a, b]` (`a ≤ b`), its
`frontLength` achieves `bikeCCDist (x a, v a) (x b, v b)`. -/
def IsGlobalMinimizer {n : ℕ} (x : ℝ → BikeSpace n) (v : ℝ → BikeSphere n) : Prop :=
  IsBicyclePath x v ∧
    ∀ a b : ℝ, a ≤ b → ENNReal.ofReal (frontLength x a b) = bikeCCDist (x a, v a) (x b, v b)

/-- Characterization of `IsGlobalMinimizer`. -/
lemma isGlobalMinimizer_iff {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} :
    IsGlobalMinimizer x v ↔
      IsBicyclePath x v ∧
        ∀ a b : ℝ, a ≤ b →
          ENNReal.ofReal (frontLength x a b) = bikeCCDist (x a, v a) (x b, v b) := by
  rfl

/-! ### 3. Normal Hamiltonian equations, Kirchhoff rods, and magnetic geodesics -/

/-- The normal bicycle geodesic Hamiltonian equations (`eq:ham`) on `s ⊆ ℝ`:
$\mathbf{x}' = \mathbf{p} + \mathbf{r}$,
$\mathbf{v}' = \mathbf{p} + \mathbf{r} - (\mathbf{v} \cdot \mathbf{p})\mathbf{v}$,
$\mathbf{p}' = 0$,
$\mathbf{r}' = (\mathbf{v}\cdot\mathbf{p})\mathbf{r} -
[\mathbf{r}\cdot(\mathbf{r}+\mathbf{p})]\mathbf{v}$,
together with $|\mathbf{v}| = 1$ and $\mathbf{r} \cdot \mathbf{v} = 0$. -/
def IsNormalBikeHamOn {n : ℕ} (x v p r : ℝ → BikeSpace n) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 x s ∧ ContDiffOn ℝ 1 v s ∧ ContDiffOn ℝ 1 p s ∧ ContDiffOn ℝ 1 r s ∧
    ∀ t ∈ s,
      ‖v t‖ = 1 ∧ ⟪r t, v t⟫ = 0 ∧
      HasDerivWithinAt x (p t + r t) s t ∧
      HasDerivWithinAt v (p t + r t - ⟪v t, p t⟫ • v t) s t ∧
      HasDerivWithinAt p 0 s t ∧
      HasDerivWithinAt r (⟪v t, p t⟫ • r t - ⟪r t, r t + p t⟫ • v t) s t

/-- Characterization of `IsNormalBikeHamOn`. -/
lemma isNormalBikeHamOn_iff {n : ℕ} {x v p r : ℝ → BikeSpace n} {s : Set ℝ} :
    IsNormalBikeHamOn x v p r s ↔
      ContDiffOn ℝ 1 x s ∧ ContDiffOn ℝ 1 v s ∧ ContDiffOn ℝ 1 p s ∧ ContDiffOn ℝ 1 r s ∧
        ∀ t ∈ s,
          ‖v t‖ = 1 ∧ ⟪r t, v t⟫ = 0 ∧
          HasDerivWithinAt x (p t + r t) s t ∧
          HasDerivWithinAt v (p t + r t - ⟪v t, p t⟫ • v t) s t ∧
          HasDerivWithinAt p 0 s t ∧
          HasDerivWithinAt r (⟪v t, p t⟫ • r t - ⟪r t, r t + p t⟫ • v t) s t := by
  rfl

/-- Global normal bicycle geodesic Hamiltonian equations (`eq:ham`) on all of `ℝ`. -/
def IsNormalBikeHam {n : ℕ} (x v p r : ℝ → BikeSpace n) : Prop :=
  ContDiff ℝ 1 x ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 r ∧
    ∀ t : ℝ,
      ‖v t‖ = 1 ∧ ⟪r t, v t⟫ = 0 ∧
      HasDerivAt x (p t + r t) t ∧
      HasDerivAt v (p t + r t - ⟪v t, p t⟫ • v t) t ∧
      HasDerivAt p 0 t ∧
      HasDerivAt r (⟪v t, p t⟫ • r t - ⟪r t, r t + p t⟫ • v t) t

/-- Characterization of `IsNormalBikeHam`. -/
@[simp, grind =]
lemma isNormalBikeHam_iff {n : ℕ} {x v p r : ℝ → BikeSpace n} :
    IsNormalBikeHam x v p r ↔
      ContDiff ℝ 1 x ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 r ∧
        ∀ t : ℝ,
          ‖v t‖ = 1 ∧ ⟪r t, v t⟫ = 0 ∧
          HasDerivAt x (p t + r t) t ∧
          HasDerivAt v (p t + r t - ⟪v t, p t⟫ • v t) t ∧
          HasDerivAt p 0 t ∧
          HasDerivAt r (⟪v t, p t⟫ • r t - ⟪r t, r t + p t⟫ • v t) t := by
  rfl

/-- Global `IsNormalBikeHam` equals `IsNormalBikeHamOn` on `Set.univ`. -/
lemma isNormalBikeHam_iff_on_univ {n : ℕ} {x v p r : ℝ → BikeSpace n} :
    IsNormalBikeHam x v p r ↔ IsNormalBikeHamOn x v p r Set.univ := by
  simp [IsNormalBikeHam, IsNormalBikeHamOn, contDiffOn_univ, hasDerivWithinAt_univ]

/-- The 4-parameter Kirchhoff rod equations (repaired from `eq:rods1` to agree with `eq:energy`,
`eq:rods2`, and `eq:geods1` under `eq:ab`: $\kappa'' = \kappa[a_1 + \tau(\tau - a_2) - \kappa^2/2]$)
for curvature `κ` and torsion `τ` on `s ⊆ ℝ`. -/
def kirchhoffRodODE (κ τ : ℝ → ℝ) (a₁ a₂ a₃ a₄ : ℝ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 κ s ∧ ContDiffOn ℝ 1 τ s ∧
    ∀ t ∈ s,
      deriv (deriv κ) t = κ t * (a₁ + τ t * (τ t - a₂) - (κ t) ^ 2 / 2) ∧
      (κ t) ^ 2 * (2 * τ t - a₂) = a₃ ∧
      (deriv κ t) ^ 2 + ((κ t) ^ 2 - 2 * a₁) ^ 2 / 4 + (κ t) ^ 2 * (τ t - a₂) ^ 2 = a₄ ^ 2

/-- Characterization of `kirchhoffRodODE`. -/
lemma kirchhoffRodODE_iff {κ τ : ℝ → ℝ} {a₁ a₂ a₃ a₄ : ℝ} {s : Set ℝ} :
    kirchhoffRodODE κ τ a₁ a₂ a₃ a₄ s ↔
      ContDiffOn ℝ 2 κ s ∧ ContDiffOn ℝ 1 τ s ∧
        ∀ t ∈ s,
          deriv (deriv κ) t = κ t * (a₁ + τ t * (τ t - a₂) - (κ t) ^ 2 / 2) ∧
          (κ t) ^ 2 * (2 * τ t - a₂) = a₃ ∧
          (deriv κ t) ^ 2 + ((κ t) ^ 2 - 2 * a₁) ^ 2 / 4 +
            (κ t) ^ 2 * (τ t - a₂) ^ 2 = a₄ ^ 2 := by
  rfl

/-- The 2-parameter bicycle geodesic curvature–torsion system (`eq:geods1`–`eq:geods3`) on
`s ⊆ ℝ` with parameters `(a, b)`. -/
def bikeGeodesicODE (κ τ : ℝ → ℝ) (a b : ℝ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 κ s ∧ ContDiffOn ℝ 1 τ s ∧
    ∀ t ∈ s,
      deriv (deriv κ) t = κ t * (τ t * (τ t - b) + (1 + a ^ 2 - (κ t) ^ 2) / 2) ∧
      (κ t) ^ 2 * (2 * τ t - b) = b * (a ^ 2 - 1) ∧
      (deriv κ t) ^ 2 + (1 + a ^ 2 - (κ t) ^ 2) ^ 2 / 4 + (κ t) ^ 2 * (τ t - b) ^ 2 =
        a ^ 2 + b ^ 2

/-- Characterization of `bikeGeodesicODE`. -/
lemma bikeGeodesicODE_iff {κ τ : ℝ → ℝ} {a b : ℝ} {s : Set ℝ} :
    bikeGeodesicODE κ τ a b s ↔
      ContDiffOn ℝ 2 κ s ∧ ContDiffOn ℝ 1 τ s ∧
        ∀ t ∈ s,
          deriv (deriv κ) t = κ t * (τ t * (τ t - b) + (1 + a ^ 2 - (κ t) ^ 2) / 2) ∧
          (κ t) ^ 2 * (2 * τ t - b) = b * (a ^ 2 - 1) ∧
          (deriv κ t) ^ 2 + (1 + a ^ 2 - (κ t) ^ 2) ^ 2 / 4 + (κ t) ^ 2 * (τ t - b) ^ 2 =
            a ^ 2 + b ^ 2 := by
  rfl

/-- Parameter specialization `eq:ab`:
$a_1 = (1 + a^2)/2$, $a_2 = b$, $a_3 = b(a^2 - 1)$, $a_4 = \sqrt{a^2 + b^2}$. -/
noncomputable def kirchhoffRodParams (a b : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((1 + a ^ 2) / 2, b, b * (a ^ 2 - 1), √(a ^ 2 + b ^ 2))

/-- Definitional unfolding of `kirchhoffRodParams`. -/
lemma kirchhoffRodParams_def (a b : ℝ) :
    kirchhoffRodParams a b = ((1 + a ^ 2) / 2, b, b * (a ^ 2 - 1), √(a ^ 2 + b ^ 2)) := by
  rfl

/-- Equivalence between `bikeGeodesicODE κ τ a b s` and `kirchhoffRodODE` at
`kirchhoffRodParams a b`. -/
lemma bikeGeodesicODE_iff_kirchhoffRodODE (κ τ : ℝ → ℝ) (a b : ℝ) (s : Set ℝ) :
    bikeGeodesicODE κ τ a b s ↔
      let q := kirchhoffRodParams a b
      kirchhoffRodODE κ τ q.1 q.2.1 q.2.2.1 q.2.2.2 s := by
  have hsq : (√(a ^ 2 + b ^ 2)) ^ 2 = a ^ 2 + b ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [bikeGeodesicODE_iff, kirchhoffRodODE_iff, kirchhoffRodParams_def]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun t ht ↦ ?_⟩
  · obtain ⟨e1, e2, e3⟩ := h3 t ht
    refine ⟨?_, e2, ?_⟩
    · rw [e1]; ring
    · rw [hsq, ← e3]; ring
  · obtain ⟨e1, e2, e3⟩ := h3 t ht
    refine ⟨?_, e2, ?_⟩
    · rw [e1]; ring
    · rw [hsq] at e3; rw [← e3]; ring

/-- The Killing magnetic field $\mathbf{K}(\mathbf{x}) = (\mathbf{x} - \mathbf{x}_1) \times
\mathbf{p} + \delta \mathbf{p}$ in $\mathbb{R}^3$. -/
noncomputable def killingMagField (x₁ p : EuclideanR3) (δ : ℝ) (x : EuclideanR3) :
    EuclideanR3 :=
  InnerProductGeometry.cross3 (x - x₁) p + δ • p

/-- Definitional unfolding of `killingMagField`. -/
lemma killingMagField_def (x₁ p : EuclideanR3) (δ : ℝ) (x : EuclideanR3) :
    killingMagField x₁ p δ x = InnerProductGeometry.cross3 (x - x₁) p + δ • p := by
  rfl

/-- Evaluation formula for `killingMagField`. -/
@[simp, grind =]
lemma killingMagField_apply (x₁ p : EuclideanR3) (δ : ℝ) (x : EuclideanR3) :
    killingMagField x₁ p δ x = InnerProductGeometry.cross3 (x - x₁) p + δ • p := by
  rfl

/-- Trajectory of a charged particle in the Killing magnetic field `killingMagField x₁ p δ`,
solving $\mathbf{x}'' = \mathbf{x}' \times \mathbf{K}(\mathbf{x})$. -/
def IsKillingMagTrajectory (x : ℝ → EuclideanR3) (x₁ p : EuclideanR3) (δ : ℝ) : Prop :=
  ContDiff ℝ 2 x ∧
    ∀ t : ℝ,
      deriv (deriv x) t = InnerProductGeometry.cross3 (deriv x t) (killingMagField x₁ p δ (x t))

/-- Characterization of `IsKillingMagTrajectory`. -/
@[simp, grind =]
lemma isKillingMagTrajectory_iff {x : ℝ → EuclideanR3} {x₁ p : EuclideanR3} {δ : ℝ} :
    IsKillingMagTrajectory x x₁ p δ ↔
      ContDiff ℝ 2 x ∧
        ∀ t : ℝ, deriv (deriv x) t =
          InnerProductGeometry.cross3 (deriv x t) (killingMagField x₁ p δ (x t)) := by
  rfl

/-- Signed Frenet–Serret frame along an arc-length curve `x : ℝ → ℝ³` on `s ⊆ ℝ`, allowing
inflection points (`κ` may vanish or change sign while `(T, N, B)` stays right-handed
orthonormal, `rmrk:FS`). -/
def IsSignedFrenetFrameOn (x T N B : ℝ → EuclideanR3) (κ τ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    InnerProductGeometry.IsRightHandedFrame3 (T t) (N t) (B t) ∧
    HasDerivWithinAt x (T t) s t ∧
    HasDerivWithinAt T (κ t • N t) s t ∧
    HasDerivWithinAt N (-(κ t) • T t + τ t • B t) s t ∧
    HasDerivWithinAt B (-(τ t) • N t) s t

/-- Characterization of `IsSignedFrenetFrameOn`. -/
lemma isSignedFrenetFrameOn_iff {x T N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {s : Set ℝ} :
    IsSignedFrenetFrameOn x T N B κ τ s ↔
      ∀ t ∈ s,
        InnerProductGeometry.IsRightHandedFrame3 (T t) (N t) (B t) ∧
        HasDerivWithinAt x (T t) s t ∧
        HasDerivWithinAt T (κ t • N t) s t ∧
        HasDerivWithinAt N (-(κ t) • T t + τ t • B t) s t ∧
        HasDerivWithinAt B (-(τ t) • N t) s t := by
  rfl

/-- Global signed Frenet–Serret frame along `x : ℝ → ℝ³` on all of `ℝ`. -/
def IsSignedFrenetFrame (x T N B : ℝ → EuclideanR3) (κ τ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    InnerProductGeometry.IsRightHandedFrame3 (T t) (N t) (B t) ∧
    HasDerivAt x (T t) t ∧
    HasDerivAt T (κ t • N t) t ∧
    HasDerivAt N (-(κ t) • T t + τ t • B t) t ∧
    HasDerivAt B (-(τ t) • N t) t

/-- Characterization of `IsSignedFrenetFrame`. -/
@[simp, grind =]
lemma isSignedFrenetFrame_iff {x T N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} :
    IsSignedFrenetFrame x T N B κ τ ↔
      ∀ t : ℝ,
        InnerProductGeometry.IsRightHandedFrame3 (T t) (N t) (B t) ∧
        HasDerivAt x (T t) t ∧
        HasDerivAt T (κ t • N t) t ∧
        HasDerivAt N (-(κ t) • T t + τ t • B t) t ∧
        HasDerivAt B (-(τ t) • N t) t := by
  rfl

/-- Global `IsSignedFrenetFrame` equals `IsSignedFrenetFrameOn` on `Set.univ`. -/
lemma isSignedFrenetFrame_iff_on_univ {x T N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} :
    IsSignedFrenetFrame x T N B κ τ ↔ IsSignedFrenetFrameOn x T N B κ τ Set.univ := by
  simp [IsSignedFrenetFrame, IsSignedFrenetFrameOn, hasDerivWithinAt_univ]

/-! ### 4. Curve classes, bicycle correspondence, and elliptic invariants -/

/-- A curve `x : ℝ → ℝ^n` is **non-linear** if its image does not lie on an affine line. -/
def IsNonLinearCurve {n : ℕ} (x : ℝ → BikeSpace n) : Prop :=
  ¬ ∃ x₀ u : BikeSpace n, ∀ t : ℝ, x t ∈ Set.range (fun s : ℝ ↦ x₀ + s • u)

/-- Characterization of `IsNonLinearCurve`. -/
lemma isNonLinearCurve_iff {n : ℕ} {x : ℝ → BikeSpace n} :
    IsNonLinearCurve x ↔ ¬ ∃ x₀ u : BikeSpace n, ∀ t : ℝ, ∃ s : ℝ, x t = x₀ + s • u := by
  simp [IsNonLinearCurve, Set.mem_range, eq_comm]

/-- A curve `x : ℝ → ℝ³` is **planar** if its image is contained in an affine plane. -/
def IsPlanarCurve (x : ℝ → EuclideanR3) : Prop :=
  ∃ x₀ n : EuclideanR3, n ≠ 0 ∧ ∀ t : ℝ, ⟪x t - x₀, n⟫ = 0

/-- Characterization of `IsPlanarCurve`. -/
lemma isPlanarCurve_iff {x : ℝ → EuclideanR3} :
    IsPlanarCurve x ↔ ∃ x₀ n : EuclideanR3, n ≠ 0 ∧ ∀ t : ℝ, ⟪x t - x₀, n⟫ = 0 := by
  rfl

/-- A curve `x : ℝ → ℝ³` traces a **unit circle** around center `y₀` in an oriented orthonormal
plane if `x(t) = y₀ + cos(s(t)) u₁ + sin(s(t)) u₂` with unit-speed parametrization `‖x'‖ = 1`
or simply `∀ t, ‖x t - y₀‖ = 1` along a fixed plane with unit speed. -/
def IsUnitCircleTrack (x : ℝ → EuclideanR3) (y₀ : EuclideanR3) : Prop :=
  ∃ u₁ u₂ : EuclideanR3,
    ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫ = 0 ∧
      ∀ t : ℝ, x t = y₀ + Real.cos t • u₁ + Real.sin t • u₂

/-- Characterization of `IsUnitCircleTrack`. -/
lemma isUnitCircleTrack_iff {x : ℝ → EuclideanR3} {y₀ : EuclideanR3} :
    IsUnitCircleTrack x y₀ ↔
      ∃ u₁ u₂ : EuclideanR3,
        ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫ = 0 ∧
          ∀ t : ℝ, x t = y₀ + Real.cos t • u₁ + Real.sin t • u₂ := by
  rfl

/-- Bicycle correspondence involution $\Phi : Q \to Q$, `(x, v) ↦ (x - 2 v, -v)`, fixing the
back wheel while flipping the front wheel across the back wheel. -/
def bicycleFlip {n : ℕ} (q : BikeConfig n) : BikeConfig n :=
  (q.1 - (2 : ℝ) • (q.2 : BikeSpace n), negSphere q.2)

/-- Definitional unfolding of `bicycleFlip`. -/
lemma bicycleFlip_def {n : ℕ} (q : BikeConfig n) :
    bicycleFlip q = (q.1 - (2 : ℝ) • (q.2 : BikeSpace n), negSphere q.2) := by
  rfl

/-- Componentwise evaluation of `bicycleFlip`. -/
@[simp, grind =]
lemma bicycleFlip_apply {n : ℕ} (x : BikeSpace n) (v : BikeSphere n) :
    bicycleFlip (x, v) = (x - (2 : ℝ) • (v : BikeSpace n), negSphere v) := by
  rfl

/-- `bicycleFlip` is an involution on `BikeConfig n`. -/
@[simp]
lemma bicycleFlip_bicycleFlip {n : ℕ} (q : BikeConfig n) :
    bicycleFlip (bicycleFlip q) = q := by
  rcases q with ⟨x, v⟩
  ext i
  · simp [two_smul]; abel
  · simp

/-- `bicycleFlip` preserves the back-wheel position `backTrack`. -/
@[simp]
lemma backTrack_bicycleFlip {n : ℕ} (q : BikeConfig n) :
    backTrack (bicycleFlip q) = backTrack q := by
  rcases q with ⟨x, v⟩
  simp [two_smul]
  abel

/-- Bundled equivalence `BikeConfig n ≃ BikeConfig n` for the bicycle correspondence involution. -/
def bicycleFlipEquiv (n : ℕ) : BikeConfig n ≃ BikeConfig n where
  toFun := bicycleFlip
  invFun := bicycleFlip
  left_inv := bicycleFlip_bicycleFlip
  right_inv := bicycleFlip_bicycleFlip

/-- Evaluation of `bicycleFlipEquiv`. -/
@[simp]
lemma bicycleFlipEquiv_apply {n : ℕ} (q : BikeConfig n) :
    bicycleFlipEquiv n q = bicycleFlip q := by
  rfl

/-- Inverse evaluation of `bicycleFlipEquiv`. -/
@[simp]
lemma bicycleFlipEquiv_symm_apply {n : ℕ} (q : BikeConfig n) :
    (bicycleFlipEquiv n).symm q = bicycleFlip q := by
  rfl

/-- Elliptic frequency $\omega = \frac{1}{2}\sqrt{(a+1)^2 + b^2}$ (`eq:params`). -/
noncomputable def monodromyOmega (a b : ℝ) : ℝ :=
  √((a + 1) ^ 2 + b ^ 2) / 2

/-- Definitional unfolding of `monodromyOmega`. -/
lemma monodromyOmega_def (a b : ℝ) :
    monodromyOmega a b = √((a + 1) ^ 2 + b ^ 2) / 2 := by
  rfl

/-- Squared elliptic modulus $k^2 = \frac{4a}{(a+1)^2 + b^2}$ (`eq:params`). -/
noncomputable def monodromyModulusSq (a b : ℝ) : ℝ :=
  4 * a / ((a + 1) ^ 2 + b ^ 2)

/-- Definitional unfolding of `monodromyModulusSq`. -/
lemma monodromyModulusSq_def (a b : ℝ) :
    monodromyModulusSq a b = 4 * a / ((a + 1) ^ 2 + b ^ 2) := by
  rfl

/-- Elliptic modulus $k = \sqrt{k^2} = \sqrt{4a / ((a+1)^2 + b^2)}$ (`eq:params`). -/
noncomputable def monodromyModulus (a b : ℝ) : ℝ :=
  √(monodromyModulusSq a b)

/-- Definitional unfolding of `monodromyModulus`. -/
lemma monodromyModulus_def (a b : ℝ) :
    monodromyModulus a b = √(monodromyModulusSq a b) := by
  rfl

/-- Whenever `0 ≤ a` and `(a, b) ≠ (1, 0)`, the squared elliptic modulus satisfies `k² < 1`. -/
lemma monodromyModulusSq_lt_one {a b : ℝ} (ha : 0 ≤ a) (hne : a ≠ 1 ∨ b ≠ 0) :
    monodromyModulusSq a b < 1 := by
  have hden : 0 < (a + 1) ^ 2 + b ^ 2 := by nlinarith
  rw [monodromyModulusSq_def, div_lt_one hden]
  have hdiff : 0 < (a - 1) ^ 2 + b ^ 2 := by
    rcases hne with ha1 | hb0
    · positivity
    · positivity
  nlinarith

/-- Cylindrical radial parameter $A = (|\mathbf{p}|^2 + a)^2 / |\mathbf{p}|^2$ (Appendix A). -/
noncomputable def monodromyParamA (pNormSq a : ℝ) : ℝ :=
  (pNormSq + a) ^ 2 / pNormSq

/-- Definitional unfolding of `monodromyParamA`. -/
lemma monodromyParamA_def (pNormSq a : ℝ) :
    monodromyParamA pNormSq a = (pNormSq + a) ^ 2 / pNormSq := by
  rfl

/-- Cylindrical angular parameter $B = (|\mathbf{p}|^2 - a) / (|\mathbf{p}|^2 + a)$ (Appendix A). -/
noncomputable def monodromyParamB (pNormSq a : ℝ) : ℝ :=
  (pNormSq - a) / (pNormSq + a)

/-- Definitional unfolding of `monodromyParamB`. -/
lemma monodromyParamB_def (pNormSq a : ℝ) :
    monodromyParamB pNormSq a = (pNormSq - a) / (pNormSq + a) := by
  rfl

/-- Incomplete elliptic integral of the second kind in Jacobi-argument form
$E(x, k) = x - k^2 \int_0^x \mathrm{sn}^2(s, k)\,ds$ (`eq:Exk`). -/
noncomputable def ellipticEInc (x k : ℝ) : ℝ :=
  x - k ^ 2 * ∫ s in (0 : ℝ)..x, TauCeti.Real.jacobiSn k s ^ 2

/-- Definitional unfolding of `ellipticEInc`. -/
lemma ellipticEInc_def (x k : ℝ) :
    ellipticEInc x k = x - k ^ 2 * ∫ s in (0 : ℝ)..x, TauCeti.Real.jacobiSn k s ^ 2 := by
  rfl

/-- Incomplete elliptic integral of the third kind in Jacobi-argument form
$\Pi(x, n, k) = \int_0^x \frac{ds}{1 - n\,\mathrm{sn}^2(s, k)}$ (`eq:Pxnk`). -/
noncomputable def ellipticPiInc (x n k : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, (1 - n * TauCeti.Real.jacobiSn k s ^ 2)⁻¹

/-- Definitional unfolding of `ellipticPiInc`. -/
lemma ellipticPiInc_def (x n k : ℝ) :
    ellipticPiInc x n k = ∫ s in (0 : ℝ)..x, (1 - n * TauCeti.Real.jacobiSn k s ^ 2)⁻¹ := by
  rfl

end

end Papers.arxiv_2208_11242
