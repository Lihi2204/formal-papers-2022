module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Manuilov,
"Inverse semigroups of metrics on doubles related to certain subsets",
arXiv:2212.01863 (v1), https://arxiv.org/abs/2212.01863. Original paper
copyright (c) 2022 V. Manuilov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Geometry.Horofunction.Visual
public import TauCeti.Topology.MetricSpace.Length
public import Papers.arxiv_2212_01863.AlmostIsometry

import Mathlib.Tactic

/-!
# Geodesic Rays, Visual Boundary, and the Inverse Semigroup $M(X)_r$

Formalization of Section 4 of V. Manuilov, *Inverse semigroups of metrics on doubles related to
certain subsets* (`arXiv:2212.01863v1`, standard Lean axioms): geodesic rays starting at a basepoint
$x_0 \in X$, the idempotent family $\Phi = \{[\rho_{r([0,\infty))}]\}$ and inverse subsemigroup
$M(X)_r$, asymptotic equivalence of geodesic rays, the $V_{R,\varepsilon}(r)$ neighborhood basis
and visual boundary $\partial X$, the asymptotic cross-distance $f_\rho(r)$, and Lemma 4.1 proving
that the active ray locus $\{r \mid f_\rho(r) < \infty\}$ is an $F_\sigma$ set.

## Main declarations

- `Papers.arxiv_2212_01863.rayRange`, `Papers.arxiv_2212_01863.raySubsetDoubleMetricClass`,
  `Papers.arxiv_2212_01863.rayIdempotentFamily`,
  `Papers.arxiv_2212_01863.isIdempotentFamily_rayIdempotentFamily`,
  `Papers.arxiv_2212_01863.rayDoubleMetricSemigroup`,
  `Papers.arxiv_2212_01863.rayDoubleMetricSubsemigroup`,
  `Papers.arxiv_2212_01863.RayDoubleMetricSubsemigroup`: ray idempotents and $M(X)_r$.
- `Papers.arxiv_2212_01863.RayEquiv`, `Papers.arxiv_2212_01863.rayEquivSetoid`,
  `Papers.arxiv_2212_01863.VisualBoundary`,
  `Papers.arxiv_2212_01863.rayEquiv_iff_hausdorffEDist_lt_top`,
  `Papers.arxiv_2212_01863.rayEquiv_iff_raySubsetDoubleMetricClass_eq`: ray equivalence,
  coincidence of ray idempotents in $M(X)$, and the visual boundary $\partial X$.
- `Papers.arxiv_2212_01863.rayBasisBall`, `Papers.arxiv_2212_01863.rayClosedBasisBall`,
  `Papers.arxiv_2212_01863.isOpen_rayClosedBasisBall`,
  `Papers.arxiv_2212_01863.mem_nhds_geodesicRay_iff`,
  `Papers.arxiv_2212_01863.visualBoundaryHomeomorphOfUnique`: neighborhood basis
  $V_{R,\varepsilon}(r)$ and homeomorphism with $\partial X$ when ray representatives are unique.
- `Papers.arxiv_2212_01863.crossToCopy`, `Papers.arxiv_2212_01863.rayLimsupCross`,
  `Papers.arxiv_2212_01863.raySupCross`, `Papers.arxiv_2212_01863.isClosed_raySupCross_le`,
  `rayLimsupCross_lt_top_iff_raySupCross_lt_top_of_mem_rayDoubleMetricSemigroup`,
  `Papers.arxiv_2212_01863.rayActiveSet_eq_iUnion_closed`,
  `Papers.arxiv_2212_01863.visualBoundaryActiveSet_eq_iUnion_closed`: asymptotic cross-distance
  $f_\rho$ and Lemma 4.1 ($F_\sigma$ property of the active set).

## Source correspondence

- `main.tex`, Section 4 (lines 294–335, including Lemma 4.1).
-/

@[expose] public section

namespace Papers.arxiv_2212_01863

open scoped ENNReal

/-! ### 1. Geodesic Rays, Geodesic Spaces, and $M(X)_r$ -/

section RaySemigroup

/-- The image $r([0, \infty)) \subseteq X$ of a unit-speed geodesic ray starting at $x_0$. -/
def rayRange {X : Type*} [MetricSpace X] {x₀ : X} (r : Metric.GeodesicRay x₀) : Set X := Set.range r

/-- Membership characterization for `rayRange r`. -/
@[simp, grind =]
theorem mem_rayRange_iff {X : Type*} [MetricSpace X] {x₀ : X}
    {r : Metric.GeodesicRay x₀} {x : X} : x ∈ rayRange r ↔ ∃ t : Set.Ici (0 : ℝ), r t = x := Iff.rfl

/-- The basepoint $x_0 = r(0)$ belongs to `rayRange r`. -/
theorem base_mem_rayRange {X : Type*} [MetricSpace X] {x₀ : X} (r : Metric.GeodesicRay x₀) :
    x₀ ∈ rayRange r := ⟨⟨0, le_rfl⟩, r.apply_zero⟩

/-- Every geodesic ray image `rayRange r` is nonempty. -/
theorem rayRange_nonempty {X : Type*} [MetricSpace X] {x₀ : X} (r : Metric.GeodesicRay x₀) :
    (rayRange r).Nonempty := ⟨x₀, base_mem_rayRange r⟩

/-- Every geodesic ray image `rayRange r` is unbounded in $X$. -/
theorem not_isBounded_rayRange {X : Type*} [MetricSpace X] {x₀ : X} (r : Metric.GeodesicRay x₀) :
    ¬ Bornology.IsBounded (rayRange r) := by
  intro hbdd; rcases hbdd.subset_closedBall x₀ with ⟨R, hR⟩
  let t : Set.Ici (0 : ℝ) := ⟨max R 0 + 1, add_nonneg (le_max_right R 0) zero_le_one⟩
  have hmem := Metric.mem_closedBall.mp (hR (mem_rayRange_iff.mpr ⟨t, rfl⟩))
  rw [r.dist_apply_base t] at hmem
  exact not_le_of_gt (lt_add_of_le_of_pos (le_max_left R 0) zero_lt_one) hmem

/-- Restricting a geodesic ray $r$ starting at $x_0$ to $[0, T]$ ($T \ge 0$) produces a
`TauCeti.IsGeodesicSegment` from $x_0$ to $r(T)$ whose rectifiable length equals $T$. -/
theorem isGeodesicSegment_ray_restrict {X : Type*} [MetricSpace X] {x₀ : X}
    (r : Metric.GeodesicRay x₀) {T : ℝ} (hT : 0 ≤ T) :
    TauCeti.IsGeodesicSegment
        (fun t : ℝ ↦ r ⟨max (t * T) (0 : ℝ), le_max_right _ _⟩) x₀ (r ⟨T, hT⟩) ∧
      eVariationOn (fun t : ℝ ↦ r ⟨max (t * T) (0 : ℝ), le_max_right _ _⟩) (Set.Icc 0 1) =
        ENNReal.ofReal T := by
  have hseg : TauCeti.IsGeodesicSegment
      (fun t : ℝ ↦ r ⟨max (t * T) (0 : ℝ), le_max_right _ _⟩) x₀ (r ⟨T, hT⟩) := by
    refine { source := by simp, target := by simp [max_eq_left hT], dist_eq := fun s hs t ht ↦ ?_ }
    rw [r.dist_apply, r.dist_base_apply]
    change |max (s * T) 0 - max (t * T) 0| = |s - t| * T
    rw [max_eq_left (mul_nonneg hs.1 hT), max_eq_left (mul_nonneg ht.1 hT),
      ← sub_mul, abs_mul, abs_of_nonneg hT]
  exact ⟨hseg, by rw [hseg.eVariationOn_eq, edist_dist, r.dist_base_apply]⟩

/-- In a geodesic metric space `TauCeti.IsGeodesicSpace X`, every pair of points is connected by a
geodesic segment attaining the inner metric infimum of rectifiable curve lengths. -/
theorem exists_isGeodesicSegment_and_isLengthSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] (x y : X) :
    TauCeti.IsLengthSpace X ∧
      ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y ∧ eVariationOn γ (Set.Icc 0 1) = edist x y := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  exact ⟨TauCeti.IsGeodesicSpace.toIsLengthSpace, γ, hγ, hγ.eVariationOn_eq⟩

/-- The subset double metric class $[\rho_{r([0,\infty))}] \in M(X)$ of a geodesic ray $r$. -/
noncomputable def raySubsetDoubleMetricClass {X : Type*} [MetricSpace X] (x₀ : X)
    (r : Metric.GeodesicRay x₀) : DoubleMetricSemigroup X :=
  subsetDoubleMetricClass (rayRange r) (rayRange_nonempty r)

/-- Every ray idempotent $[\rho_{r([0,\infty))}]$ is self-adjoint in $M(X)$. -/
@[simp]
theorem raySubsetDoubleMetricClass_star {X : Type*} [MetricSpace X] (x₀ : X)
    (r : Metric.GeodesicRay x₀) :
    star (raySubsetDoubleMetricClass x₀ r) = raySubsetDoubleMetricClass x₀ r :=
  subsetDoubleMetricClass_star (rayRange r) (rayRange_nonempty r)

/-- Every ray class $[\rho_{r([0,\infty))}]$ is an idempotent in $M(X)$. -/
theorem raySubsetDoubleMetricClass_mem_idempotents {X : Type*} [MetricSpace X] [Nonempty X]
    (x₀ : X) (r : Metric.GeodesicRay x₀) :
    raySubsetDoubleMetricClass x₀ r ∈ InverseSemigroup.idempotents (DoubleMetricSemigroup X) :=
  subsetDoubleMetricClass_mem_idempotents (rayRange r) (rayRange_nonempty r)

/-- Every ray idempotent $[\rho_{r([0,\infty))}]$ is non-zero in $M(X)$. -/
theorem raySubsetDoubleMetricClass_ne_zero {X : Type*} [MetricSpace X] [Nonempty X]
    (x₀ : X) (r : Metric.GeodesicRay x₀) : raySubsetDoubleMetricClass x₀ r ≠ 0 :=
  (subsetDoubleMetricClass_ne_zero_iff_unbounded (rayRange_nonempty r) x₀).mpr
    (not_isBounded_rayRange r)

/-- The family $\Phi = \{[\rho_{r([0,\infty))}] : r \in \mathrm{Ray}(X, x_0)\} \subseteq E(M(X))$
of subset idempotents determined by all geodesic rays starting at $x_0$. -/
noncomputable def rayIdempotentFamily (X : Type*) [MetricSpace X] (x₀ : X) :
    Set (DoubleMetricSemigroup X) :=
  Set.range (raySubsetDoubleMetricClass x₀)

/-- Membership characterization for `rayIdempotentFamily X x₀`. -/
@[simp, grind =]
theorem mem_rayIdempotentFamily_iff {X : Type*} [MetricSpace X] {x₀ : X}
    {e : DoubleMetricSemigroup X} :
    e ∈ rayIdempotentFamily X x₀ ↔
      ∃ r : Metric.GeodesicRay x₀, raySubsetDoubleMetricClass x₀ r = e := Iff.rfl

/-- Every ray idempotent belongs to `rayIdempotentFamily X x₀`. -/
theorem raySubsetDoubleMetricClass_mem_rayIdempotentFamily {X : Type*} [MetricSpace X]
    (x₀ : X) (r : Metric.GeodesicRay x₀) :
    raySubsetDoubleMetricClass x₀ r ∈ rayIdempotentFamily X x₀ := ⟨r, rfl⟩

private lemma rayIdempotentFamily_eq_subsetFamily (X : Type*) [MetricSpace X] (x₀ : X) :
    rayIdempotentFamily X x₀ =
      subsetFamily (Set.range fun r : Metric.GeodesicRay x₀ ↦ (r : Set.Ici (0 : ℝ) → X)) := by
  ext e; rw [mem_rayIdempotentFamily_iff, mem_subsetFamily_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨_, ⟨r, rfl⟩, Set.range_nonempty r, hr.symm⟩,
    fun ⟨_, ⟨r, rfl⟩, _, hr⟩ ↦ ⟨r, hr.symm⟩⟩

/-- The family $\Phi = \{[\rho_{r([0,\infty))}]\}$ of geodesic ray idempotents is an
`IsIdempotentFamily` in $M(X)$ (via `isIdempotentFamily_subsetFamily` on $Y = [0, \infty)$). -/
theorem isIdempotentFamily_rayIdempotentFamily (X : Type*) [MetricSpace X] [Nonempty X] (x₀ : X) :
    IsIdempotentFamily (rayIdempotentFamily X x₀) := by
  rw [rayIdempotentFamily_eq_subsetFamily]
  refine isIdempotentFamily_subsetFamily ?_ ?_
  · intro hbdd; rcases hbdd.subset_closedBall ⟨0, le_rfl⟩ with ⟨R, hR⟩
    let t : Set.Ici (0 : ℝ) := ⟨max R 0 + 1, add_nonneg (le_max_right R 0) zero_le_one⟩
    have hmem := Metric.mem_closedBall.mp (hR (Set.mem_univ t))
    rw [Subtype.dist_eq, Real.dist_eq] at hmem
    have h0 : (0 : ℝ) ≤ max R 0 + 1 := add_nonneg (le_max_right R 0) zero_le_one
    change |max R 0 + 1 - 0| ≤ R at hmem
    rw [sub_zero, abs_of_nonneg h0] at hmem
    exact not_le_of_gt (lt_add_of_le_of_pos (le_max_left R 0) zero_lt_one) hmem
  · rintro _ ⟨r, rfl⟩; rw [mem_almostIsometricMaps_iff, isAlmostIsometric_iff]
    refine ⟨1, zero_lt_one, fun s t ↦ ?_⟩
    rw [r.dist_apply, Subtype.dist_eq, Real.dist_eq, sub_self, abs_zero]; exact zero_lt_one

/-- Underlying set of the inverse subsemigroup $M(X)_r \subseteq M(X)$ generated by geodesic rays
starting at $x_0$. -/
noncomputable def rayDoubleMetricSemigroup (X : Type*) [MetricSpace X] [Nonempty X] (x₀ : X) :
    Set (DoubleMetricSemigroup X) :=
  idempotentSubsemigroupSet (rayIdempotentFamily X x₀)

/-- Membership characterization for `rayDoubleMetricSemigroup X x₀`. -/
@[simp, grind =]
theorem mem_rayDoubleMetricSemigroup_iff {X : Type*} [MetricSpace X] [Nonempty X] {x₀ : X}
    {s : DoubleMetricSemigroup X} :
    s ∈ rayDoubleMetricSemigroup X x₀ ↔
      s ∈ rightIdealizer (rayIdempotentFamily X x₀) ∧
        star s ∈ rightIdealizer (rayIdempotentFamily X x₀) :=
  mem_idempotentSubsemigroupSet_iff

/-- Bundled inverse subsemigroup $M(X)_r \le M(X)$ associated with geodesic rays from $x_0$. -/
noncomputable def rayDoubleMetricSubsemigroup (X : Type*) [MetricSpace X] [Nonempty X] (x₀ : X) :
    InverseSemigroup.InverseSubsemigroup (DoubleMetricSemigroup X) :=
  idempotentSubsemigroup (rayIdempotentFamily X x₀) (isIdempotentFamily_rayIdempotentFamily X x₀)

/-- Carrier type of $M(X)_r$ (with `InverseSemigroup`, `One`, `Zero`, `IsOneIdentity`, and
`IsZeroAbsorbing`). -/
abbrev RayDoubleMetricSubsemigroup (X : Type*) [MetricSpace X] [Nonempty X] (x₀ : X) : Type _ :=
  ↥(rayDoubleMetricSubsemigroup X x₀)

/-- Membership in `rayDoubleMetricSubsemigroup X x₀` coincides with `rayDoubleMetricSemigroup`. -/
@[simp, grind =]
theorem mem_rayDoubleMetricSubsemigroup_iff {X : Type*} [MetricSpace X] [Nonempty X] {x₀ : X}
    {s : DoubleMetricSemigroup X} :
    s ∈ rayDoubleMetricSubsemigroup X x₀ ↔ s ∈ rayDoubleMetricSemigroup X x₀ := Iff.rfl

end RaySemigroup

/-! ### 2. Ray Equivalence, Neighborhood Basis $V_{R,\varepsilon}$, and
Visual Boundary $\partial X$ -/

section VisualBoundarySection

/-- Two geodesic rays $r_1, r_2$ starting at $x_0$ are *equivalent* if there exists $C > 0$ such
that $d_X(r_1(t), r_2(t)) < C$ for all $t \in [0, \infty)$. -/
def RayEquiv {X : Type*} [MetricSpace X] {x₀ : X} (r₁ r₂ : Metric.GeodesicRay x₀) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : Set.Ici (0 : ℝ), dist (r₁ t) (r₂ t) < C

/-- Definitional characterization of `RayEquiv`. -/
@[simp, grind =]
theorem rayEquiv_iff {X : Type*} [MetricSpace X] {x₀ : X} {r₁ r₂ : Metric.GeodesicRay x₀} :
    RayEquiv r₁ r₂ ↔ ∃ C : ℝ, 0 < C ∧ ∀ t : Set.Ici (0 : ℝ), dist (r₁ t) (r₂ t) < C := Iff.rfl

/-- Reflexivity of `RayEquiv`. -/
theorem RayEquiv.refl {X : Type*} [MetricSpace X] {x₀ : X} (r : Metric.GeodesicRay x₀) :
    RayEquiv r r := ⟨1, zero_lt_one, fun t ↦ by simp⟩

/-- Symmetry of `RayEquiv`. -/
theorem RayEquiv.symm {X : Type*} [MetricSpace X] {x₀ : X}
    {r₁ r₂ : Metric.GeodesicRay x₀} (h : RayEquiv r₁ r₂) : RayEquiv r₂ r₁ :=
  let ⟨C, hC, h⟩ := h; ⟨C, hC, fun t ↦ by simpa [dist_comm] using h t⟩

/-- Transitivity of `RayEquiv`. -/
theorem RayEquiv.trans {X : Type*} [MetricSpace X] {x₀ : X}
    {r₁ r₂ r₃ : Metric.GeodesicRay x₀} (h₁₂ : RayEquiv r₁ r₂) (h₂₃ : RayEquiv r₂ r₃) :
    RayEquiv r₁ r₃ :=
  let ⟨C₁, hC₁, h₁⟩ := h₁₂; let ⟨C₂, hC₂, h₂⟩ := h₂₃
  ⟨C₁ + C₂, add_pos hC₁ hC₂, fun t ↦
    (dist_triangle (r₁ t) (r₂ t) (r₃ t)).trans_lt (add_lt_add (h₁ t) (h₂ t))⟩

/-- `RayEquiv` is an equivalence relation on `Metric.GeodesicRay x₀`. -/
theorem equivalence_rayEquiv (X : Type*) [MetricSpace X] (x₀ : X) :
    Equivalence (@RayEquiv X _ x₀) := ⟨RayEquiv.refl, RayEquiv.symm, RayEquiv.trans⟩

/-- The `Setoid` of asymptotic equivalence on geodesic rays starting at $x_0$. -/
def rayEquivSetoid (X : Type*) [MetricSpace X] (x₀ : X) : Setoid (Metric.GeodesicRay x₀) where
  r := RayEquiv; iseqv := equivalence_rayEquiv X x₀

/-- The visual boundary $\partial X$ of $X$ with respect to basepoint $x_0$. -/
def VisualBoundary (X : Type*) [MetricSpace X] (x₀ : X) : Type _ := Quotient (rayEquivSetoid X x₀)

/-- Quotient topology on `VisualBoundary X x₀` induced from `Metric.GeodesicRay x₀`. -/
instance instTopologicalSpaceVisualBoundary (X : Type*) [MetricSpace X] (x₀ : X) :
    TopologicalSpace (VisualBoundary X x₀) := instTopologicalSpaceQuotient

/-- Canonical quotient projection from geodesic rays starting at $x_0$ to $\partial X$. -/
def visualBoundaryMk {X : Type*} [MetricSpace X] (x₀ : X) (r : Metric.GeodesicRay x₀) :
    VisualBoundary X x₀ := Quotient.mk (rayEquivSetoid X x₀) r

/-- Two geodesic rays project to the same point of $\partial X$ iff they are `RayEquiv`. -/
@[simp]
theorem visualBoundaryMk_eq_iff {X : Type*} [MetricSpace X] {x₀ : X}
    {r₁ r₂ : Metric.GeodesicRay x₀} :
    visualBoundaryMk x₀ r₁ = visualBoundaryMk x₀ r₂ ↔ RayEquiv r₁ r₂ := Quotient.eq

/-- The quotient projection `visualBoundaryMk x₀` is continuous. -/
@[continuity, fun_prop]
theorem continuous_visualBoundaryMk (X : Type*) [MetricSpace X] (x₀ : X) :
    Continuous (visualBoundaryMk x₀) := continuous_quotient_mk'

/-- The quotient projection `visualBoundaryMk x₀` is a quotient map. -/
theorem isQuotientMap_visualBoundaryMk (X : Type*) [MetricSpace X] (x₀ : X) :
    Topology.IsQuotientMap (visualBoundaryMk x₀) := isQuotientMap_quotient_mk'

/-- Two geodesic rays starting at $x_0$ are equivalent iff their images have finite Hausdorff
distance. -/
theorem rayEquiv_iff_hausdorffEDist_lt_top {X : Type*} [MetricSpace X] {x₀ : X}
    {r₁ r₂ : Metric.GeodesicRay x₀} :
    RayEquiv r₁ r₂ ↔ Metric.hausdorffEDist (rayRange r₁) (rayRange r₂) < ⊤ := by
  constructor
  · rintro ⟨C, _, hbd⟩
    refine (Metric.hausdorffEDist_le_of_infEDist (r := ENNReal.ofReal C) ?_ ?_).trans_lt
      ENNReal.ofReal_lt_top
    · rintro _ ⟨t, rfl⟩
      exact (Metric.infEDist_le_edist_of_mem (mem_rayRange_iff.mpr ⟨t, rfl⟩)).trans
        (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hbd t).le)
    · rintro _ ⟨t, rfl⟩
      exact (Metric.infEDist_le_edist_of_mem (mem_rayRange_iff.mpr ⟨t, rfl⟩)).trans
        (by rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal (hbd t).le)
  · intro hfin
    let D : ℝ := Metric.hausdorffDist (rayRange r₁) (rayRange r₂) + 1
    have hD : 0 < D := by
      dsimp [D]; linarith [Metric.hausdorffDist_nonneg (s := rayRange r₁) (t := rayRange r₂)]
    refine ⟨2 * D + 1, by linarith, fun t ↦ ?_⟩
    have hinf : Metric.infDist (r₁ t) (rayRange r₂) < D := by
      have hle := Metric.infDist_le_hausdorffDist_of_mem (mem_rayRange_iff.mpr ⟨t, rfl⟩) hfin.ne
      dsimp [D]; linarith
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (Metric.infDist_lt_iff (rayRange_nonempty r₂)).mp hinf
    have hts_abs : |(t : ℝ) - (s : ℝ)| < D := by
      have h1 := abs_dist_sub_le (r₁ t) (r₂ s) x₀
      rw [r₁.dist_apply_base t, r₂.dist_apply_base s] at h1; linarith
    have hrs : dist (r₂ s) (r₂ t) < D := by rw [r₂.dist_apply, abs_sub_comm]; exact hts_abs
    linarith [dist_triangle (r₁ t) (r₂ s) (r₂ t)]

/-- Two geodesic rays starting at $x_0$ are equivalent iff they determine the same idempotent in
$M(X)$: $[\rho_{r_1([0,\infty))}] = [\rho_{r_2([0,\infty))}]$. -/
theorem rayEquiv_iff_raySubsetDoubleMetricClass_eq {X : Type*} [MetricSpace X] {x₀ : X}
    {r₁ r₂ : Metric.GeodesicRay x₀} :
    RayEquiv r₁ r₂ ↔ raySubsetDoubleMetricClass x₀ r₁ = raySubsetDoubleMetricClass x₀ r₂ :=
  rayEquiv_iff_hausdorffEDist_lt_top.trans
    (subsetDoubleMetricClass_eq_iff_hausdorffEDist_lt_top
      (rayRange_nonempty r₁) (rayRange_nonempty r₂)).symm

/-- Basic neighborhood
$V_{R,\varepsilon}(r) = \{s \mid \forall t \in [0, R),\, d_X(s(t), r(t)) < \varepsilon\}$. -/
def rayBasisBall {X : Type*} [MetricSpace X] (x₀ : X) (r : Metric.GeodesicRay x₀)
    (R ε : ℝ) : Set (Metric.GeodesicRay x₀) :=
  {s | ∀ t : Set.Ici (0 : ℝ), (t : ℝ) < R → dist (s t) (r t) < ε}

/-- Closed-interval open ball
$\{s \mid \forall t \in [0, R],\, d_X(s(t), r(t)) < \varepsilon\}$. -/
def rayClosedBasisBall {X : Type*} [MetricSpace X] (x₀ : X) (r : Metric.GeodesicRay x₀)
    (R ε : ℝ) : Set (Metric.GeodesicRay x₀) :=
  {s | ∀ t : Set.Ici (0 : ℝ), (t : ℝ) ≤ R → dist (s t) (r t) < ε}

/-- Membership characterization for `rayBasisBall`. -/
@[simp, grind =]
theorem mem_rayBasisBall_iff {X : Type*} [MetricSpace X] {x₀ : X}
    {r s : Metric.GeodesicRay x₀} {R ε : ℝ} :
    s ∈ rayBasisBall x₀ r R ε ↔ ∀ t : Set.Ici (0 : ℝ), (t : ℝ) < R → dist (s t) (r t) < ε := Iff.rfl

/-- Membership characterization for `rayClosedBasisBall`. -/
@[simp, grind =]
theorem mem_rayClosedBasisBall_iff {X : Type*} [MetricSpace X] {x₀ : X}
    {r s : Metric.GeodesicRay x₀} {R ε : ℝ} :
    s ∈ rayClosedBasisBall x₀ r R ε ↔
      ∀ t : Set.Ici (0 : ℝ), (t : ℝ) ≤ R → dist (s t) (r t) < ε := Iff.rfl

/-- `rayClosedBasisBall x₀ r R ε` is contained in `rayBasisBall x₀ r R ε`. -/
theorem rayClosedBasisBall_subset_rayBasisBall {X : Type*} [MetricSpace X] (x₀ : X)
    (r : Metric.GeodesicRay x₀) (R ε : ℝ) :
    rayClosedBasisBall x₀ r R ε ⊆ rayBasisBall x₀ r R ε := fun _ hs t ht ↦ hs t ht.le

/-- `rayClosedBasisBall x₀ r R ε` is open in `Metric.GeodesicRay x₀`. -/
theorem isOpen_rayClosedBasisBall {X : Type*} [MetricSpace X] (x₀ : X)
    (r : Metric.GeodesicRay x₀) (R ε : ℝ) : IsOpen (rayClosedBasisBall x₀ r R ε) := by
  by_cases hR : R < 0
  · have huniv : rayClosedBasisBall x₀ r R ε = Set.univ := by
      ext s; simp only [mem_rayClosedBasisBall_iff, Set.mem_univ, iff_true]
      intro t ht; have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2; linarith
    rw [huniv]; exact isOpen_univ
  push Not at hR
  by_cases hε : ε ≤ 0
  · have hemp : rayClosedBasisBall x₀ r R ε = ∅ := by
      ext s; simp only [mem_rayClosedBasisBall_iff, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨⟨0, le_rfl⟩, hR, ?_⟩
      linarith [dist_nonneg (x := s ⟨0, le_rfl⟩) (y := r ⟨0, le_rfl⟩)]
    rw [hemp]; exact isOpen_empty
  push Not at hε
  let K : Set (Set.Ici (0 : ℝ)) := {t | (t : ℝ) ≤ R}
  have hK_eq : K =
      (fun x : ℝ ↦ (⟨max x 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ))) '' Set.Icc 0 R := by
    ext t; constructor
    · intro ht; exact ⟨(t : ℝ), ⟨t.2, ht⟩, Subtype.ext (by simp [max_eq_left t.2])⟩
    · rintro ⟨_, hx, rfl⟩; exact max_le hx.2 hR
  have hK_comp : IsCompact K :=
    hK_eq ▸ isCompact_Icc.image (Continuous.subtype_mk (continuous_id.max continuous_const) _)
  rw [isOpen_iff_mem_nhds]; intro s hs
  obtain ⟨t₀, ht₀K, ht₀_max⟩ := hK_comp.exists_isMaxOn ⟨⟨0, le_rfl⟩, hR⟩
    (s.toContinuousMap.continuous.dist r.toContinuousMap.continuous).continuousOn
  have ht₀_lt : dist (s t₀) (r t₀) < ε := hs t₀ ht₀K
  let δ : ℝ := (ε - dist (s t₀) (r t₀)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hopen_tube : IsOpen
      {p : Metric.GeodesicRay x₀ × Set.Ici (0 : ℝ) | dist (p.1 p.2) (s p.2) < δ} :=
    isOpen_lt ((Metric.GeodesicRay.continuous_eval x₀).dist
      ((Metric.GeodesicRay.continuous_eval x₀).comp (continuous_const.prodMk continuous_snd)))
      continuous_const
  have hsub_tube : ({s} : Set (Metric.GeodesicRay x₀)) ×ˢ K ⊆
      {p : Metric.GeodesicRay x₀ × Set.Ici (0 : ℝ) | dist (p.1 p.2) (s p.2) < δ} := by
    rintro ⟨s', t⟩ ⟨hs', _⟩; obtain rfl := Set.mem_singleton_iff.mp hs'; simp [dist_self, hδ]
  obtain ⟨U, _, hU_open, _, hsU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK_comp hopen_tube hsub_tube
  refine Filter.mem_of_superset (hU_open.mem_nhds (Set.singleton_subset_iff.mp hsU)) ?_
  intro s' hs'U t htR
  have h1 : dist (s' t) (s t) < δ := hUV (Set.mk_mem_prod hs'U (hKV htR))
  have h2 : dist (s t) (r t) ≤ dist (s t₀) (r t₀) := ht₀_max htR
  have htri := dist_triangle (s' t) (s t) (r t)
  dsimp [δ] at h1; linarith

/-- For every $R \in \mathbb{R}$ and $\varepsilon > 0$, $V_{R,\varepsilon}(r)$ is a neighborhood
of $r$ in `Metric.GeodesicRay x₀`. -/
theorem rayBasisBall_mem_nhds {X : Type*} [MetricSpace X] (x₀ : X)
    (r : Metric.GeodesicRay x₀) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    rayBasisBall x₀ r R ε ∈ nhds r :=
  Filter.mem_of_superset
    ((isOpen_rayClosedBasisBall x₀ r R ε).mem_nhds fun t _ ↦ by simpa using hε)
    (rayClosedBasisBall_subset_rayBasisBall x₀ r R ε)

private lemma exists_radius_and_eps_of_isCompact_isOpen {X : Type*} [MetricSpace X] {x₀ : X}
    (r : Metric.GeodesicRay x₀) {K : Set (Set.Ici (0 : ℝ))} (hK : IsCompact K)
    {V : Set X} (hV : IsOpen V) (hmap : Set.MapsTo r.toContinuousMap K V) :
    ∃ R > 0, ∃ ε > 0, ∀ s : Metric.GeodesicRay x₀,
      (∀ t : Set.Ici (0 : ℝ), (t : ℝ) < R → dist (s t) (r t) < ε) →
      Set.MapsTo s.toContinuousMap K V := by
  obtain ⟨R₀, hR₀⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right R₀ 0]
  have hKR : ∀ t ∈ K, (t : ℝ) < R := fun t ht ↦ by
    have hmem := Metric.mem_closedBall.mp (hR₀ ⟨t, ht, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2] at hmem; dsimp [R]; linarith [le_max_left R₀ 0]
  by_cases hKne : K.Nonempty
  · obtain ⟨ε, hε_pos, hthick⟩ :=
      (hK.image r.toContinuousMap.continuous).exists_thickening_subset_open hV
        (Set.mapsTo_iff_image_subset.mp hmap)
    refine ⟨R, hR_pos, ε, hε_pos, fun s hs t htK ↦ hthick ?_⟩
    rw [Metric.mem_thickening_iff]
    exact ⟨r t, ⟨t, htK, rfl⟩, by simpa [dist_comm] using hs t (hKR t htK)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨R, hR_pos, 1, zero_lt_one, fun _ _ t htK ↦ ?_⟩; rw [hKne] at htK; exact False.elim htK

/-- The sets $V_{R,\varepsilon}(r)$ ($R > 0$, $\varepsilon > 0$) form a neighborhood basis at $r$
in `Metric.GeodesicRay x₀`. -/
theorem mem_nhds_geodesicRay_iff {X : Type*} [MetricSpace X] {x₀ : X}
    {r : Metric.GeodesicRay x₀} {U : Set (Metric.GeodesicRay x₀)} :
    U ∈ nhds r ↔ ∃ R > 0, ∃ ε > 0, rayBasisBall x₀ r R ε ⊆ U := by
  classical
  constructor
  · intro hU
    rw [(Metric.GeodesicRay.isEmbedding_toContinuousMap x₀).nhds_eq_comap,
      Filter.mem_comap] at hU
    obtain ⟨W, hW, hWU⟩ := hU
    obtain ⟨S, hS_fin, hS_prop, hS_sub⟩ := ContinuousMap.mem_nhds_iff.mp hW
    choose Rfun hRfun_pos εfun hεfun_pos hRε_sub using fun p : S ↦
      exists_radius_and_eps_of_isCompact_isOpen r
        (hS_prop p.1.1 p.1.2 p.2).1 (hS_prop p.1.1 p.1.2 p.2).2.1 (hS_prop p.1.1 p.1.2 p.2).2.2
    let _ : Fintype S := hS_fin.fintype
    let R : ℝ := 1 + ∑ p : S, Rfun p
    have hR_pos : 0 < R := by
      dsimp [R]; linarith [Finset.sum_nonneg (s := Finset.univ) fun p _ ↦ (hRfun_pos p).le]
    let ε : ℝ := if hS_ne : Nonempty S then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hS_ne) εfun else 1
    have hε_pos : 0 < ε := by
      dsimp [ε]; split_ifs with hS_ne
      · exact (Finset.lt_inf'_iff _).mpr fun p _ ↦ hεfun_pos p
      · exact zero_lt_one
    refine ⟨R, hR_pos, ε, hε_pos, fun s hs ↦ hWU (hS_sub fun K V hKV ↦ ?_)⟩
    let p : S := ⟨(K, V), hKV⟩
    have hRp : Rfun p ≤ R := by
      dsimp [R]; linarith [Finset.single_le_sum (f := Rfun)
        (fun q _ ↦ (hRfun_pos q).le) (Finset.mem_univ p)]
    have hεp : ε ≤ εfun p := by
      have hS_ne : Nonempty S := ⟨p⟩
      dsimp [ε]; split_ifs; exact Finset.inf'_le εfun (Finset.mem_univ p)
    exact hRε_sub p s (fun t ht ↦ lt_of_lt_of_le (hs t (lt_of_lt_of_le ht hRp)) hεp)
  · rintro ⟨R, _, ε, hε, hsub⟩
    exact Filter.mem_of_superset (rayBasisBall_mem_nhds x₀ r R hε) hsub

/-- Hypothesis that each class in $\partial X$ has a unique geodesic ray representative from
$x_0$. -/
def UniqueRayRepresentatives (X : Type*) [MetricSpace X] (x₀ : X) : Prop :=
  ∀ r₁ r₂ : Metric.GeodesicRay x₀, RayEquiv r₁ r₂ → r₁ = r₂

/-- Definitional characterization of `UniqueRayRepresentatives`. -/
@[simp, grind =]
theorem uniqueRayRepresentatives_iff (X : Type*) [MetricSpace X] (x₀ : X) :
    UniqueRayRepresentatives X x₀ ↔
      ∀ r₁ r₂ : Metric.GeodesicRay x₀, RayEquiv r₁ r₂ → r₁ = r₂ := Iff.rfl

/-- Homeomorphism `Metric.GeodesicRay x₀ ≃ₜ VisualBoundary X x₀` when ray representatives are
unique. -/
def visualBoundaryHomeomorphOfUnique (X : Type*) [MetricSpace X] (x₀ : X)
    (h : UniqueRayRepresentatives X x₀) : Metric.GeodesicRay x₀ ≃ₜ VisualBoundary X x₀ where
  toFun := visualBoundaryMk x₀
  invFun := Quotient.lift id fun r₁ r₂ hr ↦ h r₁ r₂ hr
  left_inv _ := rfl; right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  continuous_toFun := continuous_visualBoundaryMk X x₀
  continuous_invFun := (isQuotientMap_visualBoundaryMk X x₀).continuous_iff.mpr continuous_id

/-- Forward evaluation of `visualBoundaryHomeomorphOfUnique`. -/
@[simp]
theorem visualBoundaryHomeomorphOfUnique_apply {X : Type*} [MetricSpace X] {x₀ : X}
    (h : UniqueRayRepresentatives X x₀) (r : Metric.GeodesicRay x₀) :
    visualBoundaryHomeomorphOfUnique X x₀ h r = visualBoundaryMk x₀ r := rfl

/-- Inverse evaluation of `visualBoundaryHomeomorphOfUnique`. -/
@[simp]
theorem visualBoundaryHomeomorphOfUnique_symm_apply {X : Type*} [MetricSpace X] {x₀ : X}
    (h : UniqueRayRepresentatives X x₀) (r : Metric.GeodesicRay x₀) :
    (visualBoundaryHomeomorphOfUnique X x₀ h).symm (visualBoundaryMk x₀ r) = r := rfl

end VisualBoundarySection

/-! ### 3. Asymptotic Cross-Distance $f_\rho$ and Lemma 4.1 ($F_\sigma$ Active Set) -/

section Lemma41

/-- Distance $\rho(x, X') = \inf_{y \in X} \rho(x, y')$ to the second copy $X'$. -/
noncomputable def crossToCopy {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) (x : X) : ℝ :=
  sInf (Set.range fun y : X ↦ ρ.cross x y)

private lemma crossToCopy_bddBelow {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) (x : X) : BddBelow (Set.range fun y : X ↦ ρ.cross x y) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact (ρ.cross_pos x y).le⟩

/-- `crossToCopy ρ x` is non-negative for every $x \in X$. -/
theorem crossToCopy_nonneg {X : Type*} [MetricSpace X] (ρ : CompatibleDoubleMetric X) (x : X) :
    0 ≤ crossToCopy ρ x := by
  let _ : Nonempty X := ⟨x⟩
  exact le_csInf (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ (ρ.cross_pos x y).le

/-- `crossToCopy ρ x` is bounded above by $\rho(x, y')$ for every $y \in X$. -/
theorem crossToCopy_le_cross {X : Type*} [MetricSpace X] (ρ : CompatibleDoubleMetric X) (x y : X) :
    crossToCopy ρ x ≤ ρ.cross x y := csInf_le (crossToCopy_bddBelow ρ x) ⟨y, rfl⟩

/-- Triangle inequality $\rho(x, X') \le d_X(x, z) + \rho(z, X')$. -/
theorem crossToCopy_le_dist_add {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) (x z : X) :
    crossToCopy ρ x ≤ dist x z + crossToCopy ρ z := by
  let _ : Nonempty X := ⟨x⟩
  have hle' : crossToCopy ρ x - dist x z ≤ crossToCopy ρ z := by
    refine le_csInf (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ ?_
    rw [← hy]; linarith [crossToCopy_le_cross ρ x y, ρ.cross_le_dist_add_cross x z y]
  linarith

/-- The map $x \mapsto \rho(x, X')$ is $1$-Lipschitz on $X$. -/
theorem abs_crossToCopy_sub_le_dist {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) (x y : X) :
    |crossToCopy ρ x - crossToCopy ρ y| ≤ dist x y := by
  rw [abs_le]; have h2 := crossToCopy_le_dist_add ρ y x; rw [dist_comm y x] at h2
  constructor <;> linarith [crossToCopy_le_dist_add ρ x y]

/-- Asymptotic cross-distance $f_\rho(r) = \limsup_{t \to \infty} \rho(r(t), X') \in [0, \infty]$
along a geodesic ray $r$. -/
noncomputable def rayLimsupCross {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) {x₀ : X} (r : Metric.GeodesicRay x₀) : ℝ≥0∞ :=
  Filter.limsup (fun t : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal (crossToCopy ρ (r t))) Filter.atTop

/-- Supremum $\sup_{t \ge 0} \rho(r(t), X') \in [0, \infty]$ along a geodesic ray $r$. -/
noncomputable def raySupCross {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) {x₀ : X} (r : Metric.GeodesicRay x₀) : ℝ≥0∞ :=
  ⨆ t : Set.Ici (0 : ℝ), ENNReal.ofReal (crossToCopy ρ (r t))

/-- Always $f_\rho(r) \le \sup_{t \ge 0} \rho(r(t), X')$. -/
theorem rayLimsupCross_le_raySupCross {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) {x₀ : X} (r : Metric.GeodesicRay x₀) :
    rayLimsupCross ρ r ≤ raySupCross ρ r := Filter.limsup_le_iSup

/-- Finiteness of `rayLimsupCross ρ r` is invariant under asymptotic ray equivalence `RayEquiv`. -/
theorem rayLimsupCross_lt_top_iff_of_rayEquiv {X : Type*} [MetricSpace X] {x₀ : X}
    (ρ : CompatibleDoubleMetric X) {r₁ r₂ : Metric.GeodesicRay x₀} (hr : RayEquiv r₁ r₂) :
    rayLimsupCross ρ r₁ < ⊤ ↔ rayLimsupCross ρ r₂ < ⊤ := by
  suffices h : ∀ {s₁ s₂ : Metric.GeodesicRay x₀}, RayEquiv s₁ s₂ →
      rayLimsupCross ρ s₂ < ⊤ → rayLimsupCross ρ s₁ < ⊤ from
    ⟨fun h1 ↦ h hr.symm h1, fun h2 ↦ h hr h2⟩
  intro s₁ s₂ ⟨C, hC, hdist⟩ h2
  obtain ⟨M, hM⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h2
  have hev : ∀ᶠ t : Set.Ici (0 : ℝ) in Filter.atTop,
      ENNReal.ofReal (crossToCopy ρ (s₁ t)) ≤ (M : ℝ≥0∞) + ENNReal.ofReal C := by
    filter_upwards [Filter.eventually_lt_of_limsup_lt hM.1] with t ht
    have ht_real : crossToCopy ρ (s₂ t) < (M : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (crossToCopy_nonneg ρ (s₂ t))).mp (by simpa using ht)
    have hle_real : crossToCopy ρ (s₁ t) ≤ (M : ℝ) + C := by
      linarith [crossToCopy_le_dist_add ρ (s₁ t) (s₂ t), hdist t]
    calc ENNReal.ofReal (crossToCopy ρ (s₁ t))
        ≤ ENNReal.ofReal ((M : ℝ) + C) := ENNReal.ofReal_le_ofReal hle_real
      _ = (M : ℝ≥0∞) + ENNReal.ofReal C := by
            rw [ENNReal.ofReal_add (NNReal.coe_nonneg M) hC.le, ENNReal.ofReal_coe_nnreal]
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩)

/-- **Lemma 4.1 (closedness of sublevel sets of $\sup_{t \ge 0} \rho(r(t), X')$)**: for every
$n \in \mathbb{N}$, $\{r \in \mathrm{Ray}(X, x_0) \mid \sup_{t \ge 0} \rho(r(t), X') \le n\}$ is
closed in `Metric.GeodesicRay x₀`. -/
theorem isClosed_raySupCross_le {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) (x₀ : X) (n : ℕ) :
    IsClosed {r : Metric.GeodesicRay x₀ | raySupCross ρ r ≤ n} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro r₀ hr₀
  change ¬ raySupCross ρ r₀ ≤ (n : ℝ≥0∞) at hr₀; rw [not_le] at hr₀
  obtain ⟨t₀, ht₀⟩ := lt_iSup_iff.mp hr₀
  have ht₀_real : (n : ℝ) < crossToCopy ρ (r₀ t₀) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg n)).mp (by simpa using ht₀)
  let R : ℝ := (t₀ : ℝ) + 1
  let ε : ℝ := (crossToCopy ρ (r₀ t₀) - (n : ℝ)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine Filter.mem_of_superset (rayBasisBall_mem_nhds x₀ r₀ R hε) fun r hr hr_mem ↦ ?_
  have hdist : dist (r₀ t₀) (r t₀) < ε := by rw [dist_comm]; exact hr t₀ (by dsimp [R]; linarith)
  have hle_n : crossToCopy ρ (r t₀) ≤ (n : ℝ) := by
    have hsup_le : ENNReal.ofReal (crossToCopy ρ (r t₀)) ≤ ENNReal.ofReal (n : ℝ) := by
      rw [ENNReal.ofReal_natCast]
      exact (le_iSup (fun t : Set.Ici (0 : ℝ) ↦ ENNReal.ofReal (crossToCopy ρ (r t))) t₀).trans
        hr_mem
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).mp hsup_le
  have htri := crossToCopy_le_dist_add ρ (r₀ t₀) (r t₀)
  dsimp [ε] at hdist; linarith

/-- The set of rays with $\sup_{t \ge 0} \rho(r(t), X') < \infty$ is a countable union of
closed sets. -/
theorem raySupCross_lt_top_eq_iUnion_closed {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) (x₀ : X) :
    {r : Metric.GeodesicRay x₀ | raySupCross ρ r < ⊤} =
      ⋃ n : ℕ, {r : Metric.GeodesicRay x₀ | raySupCross ρ r ≤ n} := by
  ext r; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun h ↦ let ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne; ⟨n, hn.le⟩,
    fun ⟨n, hn⟩ ↦ hn.trans_lt (ENNReal.natCast_lt_top n)⟩

/-- For $[\rho] \in M(X)_r$ and any geodesic ray $r$ starting at $x_0$, finiteness of
$f_\rho(r) = \limsup_{t \to \infty} \rho(r(t), X')$, boundedness of
$\sup_{t \ge 0} \rho(r(t), X')$, and membership of $r$ in the active domain
($[\rho_{r([0,\infty))}] [\rho]^* [\rho] = [\rho_{r([0,\infty))}]$) are all equivalent. -/
theorem rayLimsupCross_lt_top_iff_raySupCross_lt_top_of_mem_rayDoubleMetricSemigroup
    {X : Type*} [MetricSpace X] [Nonempty X] {x₀ : X} {ρ : CompatibleDoubleMetric X}
    (hs : Quotient.mk (doubleCoarseSetoid X) ρ ∈ rayDoubleMetricSemigroup X x₀)
    (r : Metric.GeodesicRay x₀) :
    (rayLimsupCross ρ r < ⊤ ↔ raySupCross ρ r < ⊤) ∧
      (raySupCross ρ r < ⊤ ↔
        raySubsetDoubleMetricClass x₀ r * star (Quotient.mk (doubleCoarseSetoid X) ρ) *
          Quotient.mk (doubleCoarseSetoid X) ρ =
          raySubsetDoubleMetricClass x₀ r) := by
  let s : DoubleMetricSemigroup X := Quotient.mk (doubleCoarseSetoid X) ρ
  let e : DoubleMetricSemigroup X := raySubsetDoubleMetricClass x₀ r
  have h_sup_to_lim : raySupCross ρ r < ⊤ → rayLimsupCross ρ r < ⊤ :=
    fun h ↦ (rayLimsupCross_le_raySupCross ρ r).trans_lt h
  have h_lim_to_act : rayLimsupCross ρ r < ⊤ → e * star s * s = e := by
    intro hlim
    rcases (mem_rayDoubleMetricSemigroup_iff.mp hs).1 e
      (raySubsetDoubleMetricClass_mem_rayIdempotentFamily x₀ r) with hzero | ⟨hess, _⟩
    · exfalso
      obtain ⟨M, hM⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlim
      let C : ℝ := (M : ℝ) + 1
      have hC : 0 < C := by dsimp [C]; linarith [NNReal.coe_nonneg M]
      obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hM.1)
      let τ : CompatibleDoubleMetric X :=
        (subsetDoubleMetric (rayRange r) (rayRange_nonempty r)).comp ρ.inv
      have hmul0 :
          Quotient.mk (doubleCoarseSetoid X) τ * Quotient.mk (doubleCoarseSetoid X) ρ = 0 := by
        dsimp [e, s, raySubsetDoubleMetricClass] at hzero
        rwa [subsetDoubleMetricClass_def, doubleMetricSemigroup_star_mk] at hzero
      obtain ⟨φ, hφ_mono, hbd⟩ := (doubleMetricSemigroup_mul_eq_zero_iff τ ρ x₀).mp hmul0
      let T : ℝ := max (T₀ : ℝ) ((φ (2 * C + 2) + 1) / 2)
      let t : Set.Ici (0 : ℝ) := ⟨T, le_trans T₀.2 (le_max_left _ _)⟩
      have hcross_lt : crossToCopy ρ (r t) < C := by
        have hlt_real : crossToCopy ρ (r t) < (M : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (crossToCopy_nonneg ρ (r t))).mp
            (by simpa using hT₀ t (Subtype.coe_le_coe.mp (le_max_left _ _)))
        dsimp [C]; linarith
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
        (csInf_lt_iff (crossToCopy_bddBelow ρ (r t)) (Set.range_nonempty _)).mp hcross_lt
      have hτ_le : τ.cross y (r t) ≤ C + 2 := by
        dsimp [τ]; rw [CompatibleDoubleMetric.cross_comp]
        have hcs := csInf_le (CompatibleDoubleMetric.comp_bddBelow
          (subsetDoubleMetric (rayRange r) (rayRange_nonempty r)) ρ.inv y (r t)) ⟨r t, rfl⟩
        dsimp only at hcs
        rw [CompatibleDoubleMetric.cross_inv, cross_subsetDoubleMetric_self,
          Metric.infDist_zero_of_mem (mem_rayRange_iff.mpr ⟨t, rfl⟩), mul_zero, zero_add] at hcs
        linarith
      have hphi_le : φ (ρ.cross (r t) y + τ.cross y (r t)) ≤ φ (2 * C + 2) := hφ_mono (by linarith)
      have hdist_le := hbd (r t) (r t) y
      rw [r.dist_apply_base t, r.dist_base_apply t] at hdist_le; dsimp [t, T] at hdist_le
      linarith [le_max_right (T₀ : ℝ) ((φ (2 * C + 2) + 1) / 2)]
    · exact hess
  have h_act_to_sup : e * star s * s = e → raySupCross ρ r < ⊤ := by
    intro hact
    have hne : e * star s * s ≠ 0 := by rw [hact]; exact raySubsetDoubleMetricClass_ne_zero x₀ r
    let Ψ : Set (Set.Ici (0 : ℝ) → X) :=
      Set.range fun r' : Metric.GeodesicRay x₀ ↦ (r' : Set.Ici (0 : ℝ) → X)
    have hΦ : IsIdempotentFamily (subsetFamily Ψ) := by
      rw [← rayIdempotentFamily_eq_subsetFamily]; exact isIdempotentFamily_rayIdempotentFamily X x₀
    have hsΦ : s ∈ idempotentSubsemigroup (subsetFamily Ψ) hΦ := by
      rw [mem_idempotentSubsemigroup_iff, ← rayIdempotentFamily_eq_subsetFamily]
      exact mem_rayDoubleMetricSemigroup_iff.mp hs
    obtain ⟨_, ⟨r', rfl⟩, _, _, _, hex⟩ :=
      exists_almostIsometry_of_mul_star_ne_zero (hΦ := hΦ) ⟨r, rfl⟩ (Set.range_nonempty r)
        ⟨s, hsΦ⟩ hne
    obtain ⟨C, f, _, _, _, _, hcross, _⟩ := hex ρ rfl
    have hle_sup : raySupCross ρ r ≤ ENNReal.ofReal C := by
      refine iSup_le fun t ↦ ENNReal.ofReal_le_ofReal ?_
      have hx : r t ∈ Set.range r := ⟨t, rfl⟩
      linarith [crossToCopy_le_cross ρ (r t) (f ⟨r t, hx⟩).1, hcross ⟨r t, hx⟩]
    exact hle_sup.trans_lt ENNReal.ofReal_lt_top
  exact ⟨⟨fun h ↦ h_act_to_sup (h_lim_to_act h), h_sup_to_lim⟩,
    ⟨fun h ↦ h_lim_to_act (h_sup_to_lim h), h_act_to_sup⟩⟩

/-- Active set $\{r \in \mathrm{Ray}(X, x_0) \mid f_\rho(r) < \infty\}$ of geodesic rays. -/
def rayActiveSet {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) (x₀ : X) : Set (Metric.GeodesicRay x₀) :=
  {r | rayLimsupCross ρ r < ⊤}

/-- Active set $A([\rho]) \subseteq \partial X$ in the visual boundary. -/
def visualBoundaryActiveSet {X : Type*} [MetricSpace X]
    (ρ : CompatibleDoubleMetric X) (x₀ : X) : Set (VisualBoundary X x₀) :=
  visualBoundaryMk x₀ '' rayActiveSet ρ x₀

/-- Membership characterization for `rayActiveSet`. -/
@[simp, grind =]
theorem mem_rayActiveSet_iff {X : Type*} [MetricSpace X]
    {ρ : CompatibleDoubleMetric X} {x₀ : X} {r : Metric.GeodesicRay x₀} :
    r ∈ rayActiveSet ρ x₀ ↔ rayLimsupCross ρ r < ⊤ := Iff.rfl

/-- **Lemma 4.1 (in `Metric.GeodesicRay x₀`)**: for $[\rho] \in M(X)_r$, the active ray set
$\{r \mid f_\rho(r) < \infty\}$ is a countable union of closed sets ($F_\sigma$). -/
theorem rayActiveSet_eq_iUnion_closed {X : Type*} [MetricSpace X] [Nonempty X] {x₀ : X}
    {ρ : CompatibleDoubleMetric X}
    (hs : Quotient.mk (doubleCoarseSetoid X) ρ ∈ rayDoubleMetricSemigroup X x₀) :
    rayActiveSet ρ x₀ = ⋃ n : ℕ, {r : Metric.GeodesicRay x₀ | raySupCross ρ r ≤ n} ∧
      ∀ n : ℕ, IsClosed {r : Metric.GeodesicRay x₀ | raySupCross ρ r ≤ n} := by
  refine ⟨?_, fun n ↦ isClosed_raySupCross_le ρ x₀ n⟩
  rw [← raySupCross_lt_top_eq_iUnion_closed]; ext r
  exact (rayLimsupCross_lt_top_iff_raySupCross_lt_top_of_mem_rayDoubleMetricSemigroup hs r).1

/-- **Lemma 4.1 (in $\partial X$)**: when each class in $\partial X$ is represented by a unique
geodesic ray starting at $x_0$ and $[\rho] \in M(X)_r$, the active set $A([\rho]) \subseteq
\partial X$ is a countable union of closed sets ($F_\sigma$). -/
theorem visualBoundaryActiveSet_eq_iUnion_closed {X : Type*} [MetricSpace X] [Nonempty X] {x₀ : X}
    (huniq : UniqueRayRepresentatives X x₀) {ρ : CompatibleDoubleMetric X}
    (hs : Quotient.mk (doubleCoarseSetoid X) ρ ∈ rayDoubleMetricSemigroup X x₀) :
    visualBoundaryActiveSet ρ x₀ =
      ⋃ n : ℕ,
        (visualBoundaryHomeomorphOfUnique X x₀ huniq ''
          {r : Metric.GeodesicRay x₀ | raySupCross ρ r ≤ n}) ∧
      ∀ n : ℕ, IsClosed
        (visualBoundaryHomeomorphOfUnique X x₀ huniq ''
          {r : Metric.GeodesicRay x₀ | raySupCross ρ r ≤ n}) := by
  let e := visualBoundaryHomeomorphOfUnique X x₀ huniq
  refine ⟨?_, fun n ↦ e.isClosedMap _ (isClosed_raySupCross_le ρ x₀ n)⟩
  change e '' rayActiveSet ρ x₀ = _
  rw [(rayActiveSet_eq_iUnion_closed hs).1, Set.image_iUnion]

end Lemma41

end Papers.arxiv_2212_01863
