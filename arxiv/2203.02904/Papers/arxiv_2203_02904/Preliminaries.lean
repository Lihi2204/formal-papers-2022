module

/- Source paper attribution (adapted work):
Title: Isometric Embeddings of Bounded Metric Spaces into the Gromov-Hausdorff Class
Authors: Alexander O. Ivanov, Alexey A. Tuzhilin
Source: arXiv:2203.02904 (v1), https://arxiv.org/abs/2203.02904
Copyright: Copyright (c) 2022 Alexander O. Ivanov, Alexey A. Tuzhilin
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.EMetricSpace.Weak

/-!
# Preliminaries on Metrics, Topological Classes, Correspondences, and Scaling

This module formalizes Section 1 (Preliminaries) of Ivanov and Tuzhilin's paper on isometric
embeddings of bounded metric spaces into the Gromov–Hausdorff class:

1. **Linear combinations of metrics and pseudometrics**: non-trivial non-negative linear
   combinations of two metrics and positive linear combinations of a metric and a pseudometric,
   together with product-topology and subspace-topology compatibility on $X \times Y$ and
   subsets $R \subseteq X \times Y$.
2. **Cardinal-filtered Gromov–Hausdorff moduli sets and topological classes**: small nonempty
   metric space representatives `SmallMetricRep`, cardinal-bounded moduli types
   `GHLe` ($\mathcal{GH}_n$), exact-cardinality strata `GHCard`
   ($\mathcal{GH}_{[n]}$), bounded moduli sets `BoundedGHLe` ($\mathcal{B}_n$)
   and `BoundedGHCard` ($\mathcal{B}_{[n]}$), isometric transition maps
   `ghLeCastLE`, topological consistency (`IsInducing`), continuity and sequential
   convergence transfer across stages, and `TopologicalClass` instantiated on
   $\mathcal{GH}$ and $\mathcal{B}$.
3. **Correspondence distortion, diameter bounds, optimal realizations, geodesics, and scaling**:
   the correspondence formula for `Metric.realizationEGHDist`, diameter estimates relative to
   $\Delta_1$, existence of closed optimal correspondences and optimal realizations for nonempty
   compact metric spaces, geodesic segments `corrGeodesic` in
   `GromovHausdorff.GHSpace` constructed from closed optimal correspondences (yielding
   `TauCeti.IsGeodesicSpace GromovHausdorff.GHSpace`), metric rescaling `ghScale`
   ($\lambda X$), homogeneity and same-space scaling laws, and the unbounded real-line
   counterexample $\lambda \mathbb{R} \simeq_{\mathrm{isom}} \mathbb{R}$.

## Main declarations

- `linearCombPseudoMetricSpace`, `linearCombMetricSpace`,
  `linearCombMetricSpaceOfNeZero`, `posLinearCombMetricPseudo`,
  `posLinearCombPseudoMetric`, `prodLinearCombMetricSpace`,
  `subtypeProdLinearCombMetricSpace`: linear combinations of metrics and pseudometrics.
- `SmallMetricRep`, `IsomSetoid`, `GHLe`,
  `toGHLe`, `GHCard`, `BoundedGHLe`,
  `BoundedGHCard`, `ghLeCastLE`,
  `TopologicalClass`, `ghTopologicalClass`,
  `boundedGHTopologicalClass`: cardinal-filtered Gromov–Hausdorff moduli spaces and
  topological classes.
- `IsOptimalCorrespondence`, `optimalCorrespondences`,
  `optimalGHRealization`, `CorrInterp`,
  `corrGeodesic`, `isGeodesicSegment_corrGeodesic`,
  `instIsGeodesicSpaceGHSpace`: optimal correspondences, realizations, and
  correspondence geodesics in `GHSpace`.
- `ghScale`, `correspondenceEGHDist_ghScale_of_pos`,
  `correspondenceEGHDist_ghScale`,
  `two_mul_correspondenceEGHDist_ghScale_self`,
  `ghScaleRealIsometryEquiv`,
  `correspondenceEGHDist_ghScale_real`: metric scaling laws and the unbounded
  real-line counterexample.

## Source correspondence

- : `linearCombPseudoMetricSpace`, `linearCombMetricSpace`,
  `prodLinearCombMetricSpace`, `subtypeProdLinearCombMetricSpace`
- : `linearCombMetricSpace`, `linearCombMetricSpaceOfNeZero`
- : `posLinearCombMetricPseudo`, `posLinearCombPseudoMetric`,
  `prodLinearCombMetricSpace_toTopologicalSpace`,
  `subtypeProdLinearCombMetricSpace_toTopologicalSpace`
- Section 1 topological classes and cardinal filtration (lines 203–224):
  `SmallMetricRep`, `IsomSetoid`, `GHLe`,
  `toGHLe`, `toGHLe_eq_iff`, `edist_toGHLe`,
  `GHCard`, `mem_ghCard_toGHLe_iff`,
  `BoundedGHLe`, `mem_boundedGHLe_toGHLe_iff`,
  `BoundedGHCard`, `ghLeCastLE`,
  `isInducing_ghLeCastLE`, `continuous_ghLeCastLE_comp_iff`,
  `tendsto_ghLeCastLE_comp_iff`, `TopologicalClass`,
  `ghTopologicalClass`, `boundedGHTopologicalClass`
- :
  `realizationEGHDist_eq_half_iInf_edistortion`,
  `edist_ghLe_eq_half_iInf_edistortion`,
  `edist_toGHLe_eq_realizationEGHDist`
- :
  `two_mul_correspondenceEGHDist_punit_left`,
  `two_mul_toReal_correspondenceEGHDist_punit_left`,
  `two_mul_correspondenceEGHDist_le_max_ediam`,
  `two_mul_toReal_correspondenceEGHDist_le_max_diam`,
  `boundedSpace_of_correspondenceEGHDist_lt_top`,
  `edist_ediam_le_two_mul_correspondenceEGHDist`,
  `abs_diam_sub_le_two_mul_toReal_correspondenceEGHDist`
- :
  `IsOptimalCorrespondence`, `optimalCorrespondences`,
  `isClosed_optimalCorrespondence`,
  `isOptimalCorrespondence_optimalCorrespondence`,
  `optimalGHRealization`, `hausdorffEDist_optimalGHRealization`,
  `exists_isClosed_isOptimalCorrespondence_and_ghRealization`
- Section 1 correspondence geodesic assertion (lines 262–268):
  `CorrInterp`, `corrGeodesic`,
  `isGeodesicSegment_corrGeodesic`, `dist_corrGeodesic_eq`,
  `eVariationOn_corrGeodesic_eq`, `instIsGeodesicSpaceGHSpace`
- : `ghScale`,
  `correspondenceEGHDist_ghScale_of_pos`,
  `correspondenceEGHDist_ghScale`,
  `toReal_correspondenceEGHDist_ghScale`
-  and Section 1 unbounded scaling remark (lines 276–282):
  `two_mul_correspondenceEGHDist_ghScale_self`,
  `two_mul_toReal_correspondenceEGHDist_ghScale_self`,
  `scaledMetricRealIsometryEquiv`, `ghScaleRealIsometryEquiv`,
  `correspondenceEGHDist_ghScale_real`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_02904

@[expose] public section

open Metric GromovHausdorff

open scoped ENNReal NNReal Cardinal Topology

universe u v

/-! ### Linear Combinations of Metrics and Pseudometrics -/


section LinearCombinations

/-- A non-negative linear combination $a d_1 + b d_2$ ($a, b \ge 0$) of two pseudometrics on `X`
is a pseudometric on `X`. -/
@[instance_reducible]
noncomputable def linearCombPseudoMetricSpace {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : PseudoMetricSpace X where
  dist x y := a * @dist X m₁.toDist x y + b * @dist X m₂.toDist x y
  dist_self x := by rw [@dist_self X m₁ x, @dist_self X m₂ x]; simp
  dist_comm x y := by rw [@dist_comm X m₁ x y, @dist_comm X m₂ x y]
  dist_triangle x y z := by
    linarith [mul_le_mul_of_nonneg_left (@dist_triangle X m₁ x y z) ha,
      mul_le_mul_of_nonneg_left (@dist_triangle X m₂ x y z) hb]

@[simp] theorem linearCombPseudoMetricSpace_dist {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : X) :
    @dist X (linearCombPseudoMetricSpace m₁ m₂ ha hb).toDist x y =
      a * @dist X m₁.toDist x y + b * @dist X m₂.toDist x y := rfl

/-- A non-trivial non-negative linear combination $a d_1 + b d_2$ ($a, b \ge 0$, $a + b > 0$) of two
metrics on `X` is a metric on `X`. -/
@[instance_reducible]
noncomputable def linearCombMetricSpace {X : Type*} (m₁ m₂ : MetricSpace X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) : MetricSpace X :=
  { linearCombPseudoMetricSpace m₁.toPseudoMetricSpace m₂.toPseudoMetricSpace ha hb with
    eq_of_dist_eq_zero := @fun x y h ↦ by
      change a * @dist X m₁.toDist x y + b * @dist X m₂.toDist x y = 0 at h
      have hd₁ : 0 ≤ @dist X m₁.toDist x y := @dist_nonneg X m₁.toPseudoMetricSpace x y
      have hd₂ : 0 ≤ @dist X m₂.toDist x y := @dist_nonneg X m₂.toPseudoMetricSpace x y
      have h₁ : a * @dist X m₁.toDist x y = 0 :=
        le_antisymm (by linarith [mul_nonneg hb hd₂]) (mul_nonneg ha hd₁)
      have h₂ : b * @dist X m₂.toDist x y = 0 :=
        le_antisymm (by linarith [mul_nonneg ha hd₁]) (mul_nonneg hb hd₂)
      rcases mul_eq_zero.mp h₁ with rfl | hd₁0
      · exact @eq_of_dist_eq_zero X m₂ x y ((mul_eq_zero.mp h₂).resolve_left (by linarith))
      · exact @eq_of_dist_eq_zero X m₁ x y hd₁0 }

@[simp] theorem linearCombMetricSpace_dist {X : Type*} (m₁ m₂ : MetricSpace X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (x y : X) :
    @dist X (linearCombMetricSpace m₁ m₂ ha hb hab).toDist x y =
      a * @dist X m₁.toDist x y + b * @dist X m₂.toDist x y := rfl

/-- A non-trivial non-negative linear combination $a d_1 + b d_2$ ($a, b \ge 0$,
$a \ne 0 \lor b \ne 0$) of two metrics on `X` is a metric on `X`. -/
@[instance_reducible]
noncomputable def linearCombMetricSpaceOfNeZero {X : Type*} (m₁ m₂ : MetricSpace X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0) : MetricSpace X :=
  linearCombMetricSpace m₁ m₂ ha hb <| hab.elim
    (fun ha0 ↦ add_pos_of_pos_of_nonneg (lt_of_le_of_ne ha ha0.symm) hb)
    (fun hb0 ↦ add_pos_of_nonneg_of_pos ha (lt_of_le_of_ne hb hb0.symm))

@[simp] theorem linearCombMetricSpaceOfNeZero_dist {X : Type*} (m₁ m₂ : MetricSpace X)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0) (x y : X) :
    @dist X (linearCombMetricSpaceOfNeZero m₁ m₂ ha hb hab).toDist x y =
      a * @dist X m₁.toDist x y + b * @dist X m₂.toDist x y := rfl

/-- A positive linear combination $a d_1 + b d_2$ ($a, b > 0$) of a metric $d_1$ and a pseudometric
$d_2$ on `X` is a metric on `X`. -/
@[instance_reducible]
noncomputable def posLinearCombMetricPseudo {X : Type*} (m₁ : MetricSpace X)
    (m₂ : PseudoMetricSpace X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : MetricSpace X :=
  { linearCombPseudoMetricSpace m₁.toPseudoMetricSpace m₂ ha.le hb.le with
    eq_of_dist_eq_zero := @fun x y h ↦ by
      change a * @dist X m₁.toDist x y + b * @dist X m₂.toDist x y = 0 at h
      have hd₁ : 0 ≤ @dist X m₁.toDist x y := @dist_nonneg X m₁.toPseudoMetricSpace x y
      have hd₂ : 0 ≤ @dist X m₂.toDist x y := @dist_nonneg X m₂ x y
      have h₁ : a * @dist X m₁.toDist x y = 0 :=
        le_antisymm (by linarith [mul_nonneg hb.le hd₂]) (mul_nonneg ha.le hd₁)
      exact @eq_of_dist_eq_zero X m₁ x y ((mul_eq_zero.mp h₁).resolve_left ha.ne') }

@[simp] theorem posLinearCombMetricPseudo_dist {X : Type*} (m₁ : MetricSpace X)
    (m₂ : PseudoMetricSpace X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : X) :
    @dist X (posLinearCombMetricPseudo m₁ m₂ ha hb).toDist x y =
      a * @dist X m₁.toDist x y + b * @dist X m₂.toDist x y := rfl

/-- Symmetric form: a positive linear combination $a d_1 + b d_2$ ($a, b > 0$) of a pseudometric
$d_1$ and a metric $d_2$ on `X` is a metric on `X`. -/
@[instance_reducible]
noncomputable def posLinearCombPseudoMetric {X : Type*} (m₁ : PseudoMetricSpace X)
    (m₂ : MetricSpace X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : MetricSpace X :=
  { linearCombPseudoMetricSpace m₁ m₂.toPseudoMetricSpace ha.le hb.le with
    eq_of_dist_eq_zero := @fun x y h ↦ by
      change a * @dist X m₁.toDist x y + b * @dist X m₂.toDist x y = 0 at h
      have hd₁ : 0 ≤ @dist X m₁.toDist x y := @dist_nonneg X m₁ x y
      have hd₂ : 0 ≤ @dist X m₂.toDist x y := @dist_nonneg X m₂.toPseudoMetricSpace x y
      have h₂ : b * @dist X m₂.toDist x y = 0 :=
        le_antisymm (by linarith [mul_nonneg ha.le hd₁]) (mul_nonneg hb.le hd₂)
      exact @eq_of_dist_eq_zero X m₂ x y ((mul_eq_zero.mp h₂).resolve_left hb.ne') }

@[simp] theorem posLinearCombPseudoMetric_dist {X : Type*} (m₁ : PseudoMetricSpace X)
    (m₂ : MetricSpace X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : X) :
    @dist X (posLinearCombPseudoMetric m₁ m₂ ha hb).toDist x y =
      a * @dist X m₁.toDist x y + b * @dist X m₂.toDist x y := rfl

private lemma prodLinearComb_isOpen_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : Set (X × Y)) :
    IsOpen s ↔ ∀ p ∈ s, ∃ ε > 0, ∀ q : X × Y,
      a * dist p.1 q.1 + b * dist p.2 q.2 < ε → q ∈ s := by
  rw [Metric.isOpen_iff]
  refine forall₂_congr fun p _ ↦ ⟨fun ⟨δ, hδ, hsub⟩ ↦ ?_, fun ⟨ε, hε, hsub⟩ ↦ ?_⟩
  · have hc : 0 < min a b := lt_min ha hb
    refine ⟨min a b * δ, mul_pos hc hδ, fun q hq ↦ hsub ?_⟩
    rw [Metric.mem_ball, dist_comm, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_mul_lt_mul_left (((mul_le_mul_of_nonneg_right (min_le_left a b) dist_nonneg).trans
        (le_add_of_nonneg_right (mul_nonneg hb.le dist_nonneg))).trans_lt hq) hc.le,
      lt_of_mul_lt_mul_left (((mul_le_mul_of_nonneg_right (min_le_right a b) dist_nonneg).trans
        (le_add_of_nonneg_left (mul_nonneg ha.le dist_nonneg))).trans_lt hq) hc.le⟩
  · have hab : 0 < a + b := add_pos ha hb
    refine ⟨ε / (a + b), div_pos hε hab, fun q hq ↦ hsub q ?_⟩
    rw [Metric.mem_ball, dist_comm, Prod.dist_eq] at hq
    exact ((add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)).trans_eq (add_mul _ _ _).symm).trans_lt
      ((lt_div_iff₀' hab).mp hq)

/-- Positive linear combination metric $a \, \mathrm{dist}_X + b \, \mathrm{dist}_Y$ ($a, b > 0$) on
$X \times Y$ constructed via `MetricSpace.ofDistTopology` so its induced topology agrees
definitionally with the product topology. -/
@[instance_reducible]
noncomputable def prodLinearCombMetricSpace {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : MetricSpace (X × Y) :=
  MetricSpace.ofDistTopology (fun p q ↦ a * dist p.1 q.1 + b * dist p.2 q.2)
    (fun _ ↦ by simp) (fun _ _ ↦ by simp [dist_comm])
    (fun p q r ↦ by linarith [mul_le_mul_of_nonneg_left (dist_triangle p.1 q.1 r.1) ha.le,
      mul_le_mul_of_nonneg_left (dist_triangle p.2 q.2 r.2) hb.le])
    (by exact prodLinearComb_isOpen_iff ha hb)
    (fun p q h ↦ by
      have h₁ : a * dist p.1 q.1 = 0 :=
        le_antisymm (by linarith [mul_nonneg hb.le (dist_nonneg (x := p.2) (y := q.2))])
          (mul_nonneg ha.le dist_nonneg)
      have h₂ : b * dist p.2 q.2 = 0 :=
        le_antisymm (by linarith [mul_nonneg ha.le (dist_nonneg (x := p.1) (y := q.1))])
          (mul_nonneg hb.le dist_nonneg)
      exact Prod.ext (eq_of_dist_eq_zero ((mul_eq_zero.mp h₁).resolve_left ha.ne'))
        (eq_of_dist_eq_zero ((mul_eq_zero.mp h₂).resolve_left hb.ne')))

/-- `prodLinearCombMetricSpace` induces the exact product topology on $X \times Y$. -/
theorem prodLinearCombMetricSpace_toTopologicalSpace {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (prodLinearCombMetricSpace (X := X) (Y := Y) ha hb).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (X × Y)) := rfl

/-- Positive linear combination metric $a \, \mathrm{dist}_X + b \, \mathrm{dist}_Y$ ($a, b > 0$)
restricted to $R \subseteq X \times Y$, inducing the exact subspace topology on $R$. -/
@[instance_reducible]
noncomputable def subtypeProdLinearCombMetricSpace {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (R : Set (X × Y)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : MetricSpace R :=
  @Subtype.metricSpace (X × Y) (· ∈ R) (prodLinearCombMetricSpace ha hb)

@[simp] theorem subtypeProdLinearCombMetricSpace_dist {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (R : Set (X × Y)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : R) :
    @dist R (subtypeProdLinearCombMetricSpace R ha hb).toDist p q =
      a * dist p.1.1 q.1.1 + b * dist p.1.2 q.1.2 := rfl

/-- `subtypeProdLinearCombMetricSpace` induces the exact subspace topology on
$R \subseteq X \times Y$. -/
theorem subtypeProdLinearCombMetricSpace_toTopologicalSpace {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (R : Set (X × Y)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (subtypeProdLinearCombMetricSpace R ha hb).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace R) := rfl

end LinearCombinations

/-! ### Optimal Correspondences -/

section OptimalCorrespondence

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A relation $R \subseteq X \times Y$ is an optimal correspondence if it is a correspondence and
attains $\mathrm{edis}(R) = 2 \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y)$. -/
def IsOptimalCorrespondence (R : Set (X × Y)) : Prop :=
  IsCorrespondence R ∧ edistortion R = 2 * correspondenceEGHDist X Y

/-- Equational unfolding of `IsOptimalCorrespondence`. -/
theorem isOptimalCorrespondence_def (R : Set (X × Y)) :
    IsOptimalCorrespondence R =
      (IsCorrespondence R ∧ edistortion R = 2 * correspondenceEGHDist X Y) := rfl

@[simp, grind =] theorem isOptimalCorrespondence_iff {R : Set (X × Y)} :
    IsOptimalCorrespondence R ↔
      IsCorrespondence R ∧ edistortion R = 2 * correspondenceEGHDist X Y := Iff.rfl

/-- Underlying correspondence property of an optimal correspondence. -/
theorem IsOptimalCorrespondence.isCorrespondence {R : Set (X × Y)}
    (hR : IsOptimalCorrespondence R) : IsCorrespondence R := hR.1

variable (X Y) in
/-- The set $\mathcal{R}_{\mathrm{opt}}(X, Y)$ of optimal correspondences between $X$ and $Y$. -/
def optimalCorrespondences : Set (Set (X × Y)) := {R | IsOptimalCorrespondence R}

variable (X Y) in
/-- Equational unfolding of `optimalCorrespondences`. -/
theorem optimalCorrespondences_def :
    optimalCorrespondences X Y = {R | IsOptimalCorrespondence R} := rfl

@[simp, grind =] theorem mem_optimalCorrespondences_iff {R : Set (X × Y)} :
    R ∈ optimalCorrespondences X Y ↔ IsOptimalCorrespondence R := Iff.rfl

/-- A correspondence $R$ is optimal if and only if its extended distortion is minimal among all
correspondences between $X$ and $Y$. -/
theorem isOptimalCorrespondence_iff_forall_edistortion_le {R : Set (X × Y)} :
    IsOptimalCorrespondence R ↔ IsCorrespondence R ∧
      ∀ S : Set (X × Y), IsCorrespondence S → edistortion R ≤ edistortion S := by
  rw [isOptimalCorrespondence_iff, correspondenceEGHDist_def, mul_comm,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  exact and_congr_right fun hR ↦ ⟨fun heq S hS ↦ heq ▸ iInf₂_le S hS,
    fun hmin ↦ le_antisymm (le_iInf₂ hmin) (iInf₂_le R hR)⟩

end OptimalCorrespondence



/-! ### Cardinal-Filtered Gromov–Hausdorff Moduli Sets and Topological Classes -/

section CardinalFiltration

/-- Small representative of a nonempty metric space of cardinality at most `n : Cardinal.{u}`,
realized as a nonempty subset of `n.out` equipped with a metric space structure in `Type u`. -/
structure SmallMetricRep (n : Cardinal.{u}) : Type u where
  /-- Underlying subset of `n.out`. -/
  carrier : Set n.out
  /-- Nonemptiness of `carrier`. -/
  nonempty : carrier.Nonempty
  /-- Metric space structure on `carrier`. -/
  metric : MetricSpace carrier

/-- Underlying carrier type in `Type u` of a `SmallMetricRep`. -/
abbrev SmallMetricRep.Carrier {n : Cardinal.{u}} (r : SmallMetricRep.{u} n) : Type u := r.carrier

/-- `MetricSpace` instance on `r.Carrier`. -/
instance instMetricSpaceSmallMetricRepCarrier {n : Cardinal.{u}} (r : SmallMetricRep.{u} n) :
    MetricSpace r.Carrier := r.metric

/-- `Nonempty` instance on `r.Carrier`. -/
instance instNonemptySmallMetricRepCarrier {n : Cardinal.{u}} (r : SmallMetricRep.{u} n) :
    Nonempty r.Carrier := r.nonempty.to_subtype

/-- Every `SmallMetricRep n` has carrier cardinality at most `n`. -/
theorem SmallMetricRep.card_carrier_le {n : Cardinal.{u}} (r : SmallMetricRep.{u} n) :
    #r.Carrier ≤ n :=
  (Cardinal.mk_subtype_le (· ∈ r.carrier)).trans_eq (Cardinal.mk_out n)

/-- Every `SmallMetricRep n` has carrier cardinality at least $1$. -/
theorem SmallMetricRep.one_le_card_carrier {n : Cardinal.{u}} (r : SmallMetricRep.{u} n) :
    1 ≤ #r.Carrier :=
  Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero r.Carrier)

/-- `SmallMetricRep 0` is empty because every representative is nonempty. -/
instance instIsEmptySmallMetricRepZero : IsEmpty (SmallMetricRep.{u} 0) :=
  ⟨fun r ↦ zero_lt_one.not_ge (r.one_le_card_carrier.trans r.card_carrier_le)⟩

/-- Construct a `SmallMetricRep n` from any nonempty metric space `X : Type u` with `#X ≤ n`. -/
noncomputable def SmallMetricRep.ofMetricSpace {n : Cardinal.{u}} (X : Type u) [MetricSpace X]
    [Nonempty X] (hX : #X ≤ n) : SmallMetricRep.{u} n :=
  let f : X ↪ n.out :=
    Classical.choice ((Cardinal.le_def X n.out).mp (hX.trans_eq (Cardinal.mk_out n).symm))
  let e : X ≃ Set.range f := Equiv.ofInjective f f.injective
  { carrier := Set.range f
    nonempty := Set.range_nonempty f
    metric := MetricSpace.induced e.symm e.symm.injective ‹MetricSpace X› }

/-- Canonical isometric equivalence between `X` and `(SmallMetricRep.ofMetricSpace X hX).Carrier`.
-/
noncomputable def SmallMetricRep.ofMetricSpaceIsometryEquiv {n : Cardinal.{u}} (X : Type u)
    [MetricSpace X] [Nonempty X] (hX : #X ≤ n) :
    X ≃ᵢ (SmallMetricRep.ofMetricSpace X hX).Carrier :=
  let f : X ↪ n.out :=
    Classical.choice ((Cardinal.le_def X n.out).mp (hX.trans_eq (Cardinal.mk_out n).symm))
  let e : X ≃ Set.range f := Equiv.ofInjective f f.injective
  { toEquiv := e
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      change @dist X _ (e.symm (e x)) (e.symm (e y)) = dist x y; simp }

/-- Isometric-equivalence setoid on `SmallMetricRep.{u} n`. -/
def IsomSetoid (n : Cardinal.{u}) : Setoid (SmallMetricRep.{u} n) where
  r r₁ r₂ := Nonempty (r₁.Carrier ≃ᵢ r₂.Carrier)
  iseqv := ⟨fun _ ↦ ⟨IsometryEquiv.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Cardinal-filtered Gromov–Hausdorff moduli set $\mathcal{GH}_n$ in universe `u`: isometry
classes of nonempty metric spaces of cardinality at most `n`. -/
def GHLe (n : Cardinal.{u}) : Type u := Quotient (IsomSetoid.{u} n)

/-- `GHLe 0` is empty. -/
instance instIsEmptyGHLeZero : IsEmpty (GHLe.{u} 0) := ⟨Quotient.ind fun r ↦ IsEmpty.false r⟩

/-- Extended pseudometric space structure on `GHLe n` induced by `Metric.correspondenceEGHDist`,
endowing `GHLe n` with the open-ball metric topology $\tau_n$. -/
noncomputable instance instPseudoEMetricSpaceGHLe (n : Cardinal.{u}) :
    PseudoEMetricSpace (GHLe.{u} n) where
  edist := Quotient.lift₂ (s₁ := IsomSetoid.{u} n) (s₂ := IsomSetoid.{u} n)
    (fun r₁ r₂ : SmallMetricRep.{u} n ↦ Metric.correspondenceEGHDist r₁.Carrier r₂.Carrier)
    fun r₁ r₂ s₁ s₂ (h₁ : Nonempty (r₁.Carrier ≃ᵢ s₁.Carrier))
        (h₂ : Nonempty (r₂.Carrier ≃ᵢ s₂.Carrier)) ↦ by
      obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂
      rw [Metric.correspondenceEGHDist_isometryEquiv_left e₁,
        Metric.correspondenceEGHDist_isometryEquiv_right e₂]
  edist_self := Quotient.ind fun r : SmallMetricRep.{u} n ↦
    Metric.correspondenceEGHDist_self r.Carrier
  edist_comm := Quotient.ind₂ fun r₁ r₂ : SmallMetricRep.{u} n ↦
    Metric.correspondenceEGHDist_comm r₁.Carrier r₂.Carrier
  edist_triangle a b c := Quotient.inductionOn₃ a b c fun r₁ r₂ r₃ : SmallMetricRep.{u} n ↦
    Metric.correspondenceEGHDist_triangle r₁.Carrier r₂.Carrier r₃.Carrier

/-- Universal constructor mapping any nonempty metric space `X : Type u` with `#X ≤ n` to its
isometry class in `GHLe n`. -/
noncomputable def toGHLe {n : Cardinal.{u}} (X : Type u) [MetricSpace X] [Nonempty X]
    (hX : #X ≤ n) : GHLe.{u} n :=
  Quotient.mk (IsomSetoid.{u} n) (SmallMetricRep.ofMetricSpace X hX)

private lemma mk_smallMetricRep_eq_toGHLe {n : Cardinal.{u}} (r : SmallMetricRep.{u} n) :
    Quotient.mk (IsomSetoid.{u} n) r = toGHLe r.Carrier r.card_carrier_le :=
  Quotient.sound ⟨SmallMetricRep.ofMetricSpaceIsometryEquiv r.Carrier r.card_carrier_le⟩

/-- Universal property of `toGHLe`: two nonempty metric spaces of cardinality at most `n` define the
same point in `GHLe n` if and only if they are isometric. -/
@[simp, grind =] theorem toGHLe_eq_iff {n : Cardinal.{u}} {X Y : Type u} [MetricSpace X]
    [Nonempty X] [MetricSpace Y] [Nonempty Y] {hX : #X ≤ n} {hY : #Y ≤ n} :
    toGHLe X hX = toGHLe Y hY ↔ Nonempty (X ≃ᵢ Y) := by
  change Quotient.mk (IsomSetoid.{u} n) (SmallMetricRep.ofMetricSpace X hX) =
      Quotient.mk (IsomSetoid.{u} n) (SmallMetricRep.ofMetricSpace Y hY) ↔ Nonempty (X ≃ᵢ Y)
  rw [Quotient.eq]
  exact ⟨fun ⟨e⟩ ↦ ⟨((SmallMetricRep.ofMetricSpaceIsometryEquiv X hX).trans e).trans
      (SmallMetricRep.ofMetricSpaceIsometryEquiv Y hY).symm⟩,
    fun ⟨e⟩ ↦ ⟨((SmallMetricRep.ofMetricSpaceIsometryEquiv X hX).symm.trans e).trans
      (SmallMetricRep.ofMetricSpaceIsometryEquiv Y hY)⟩⟩

/-- The extended distance on `GHLe n` between `toGHLe X hX` and `toGHLe Y hY` equals
`Metric.correspondenceEGHDist X Y`. -/
@[simp, grind =] theorem edist_toGHLe {n : Cardinal.{u}} {X Y : Type u} [MetricSpace X] [Nonempty X]
    [MetricSpace Y] [Nonempty Y] (hX : #X ≤ n) (hY : #Y ≤ n) :
    edist (toGHLe X hX) (toGHLe Y hY) = Metric.correspondenceEGHDist X Y := by
  change Metric.correspondenceEGHDist (SmallMetricRep.ofMetricSpace X hX).Carrier
      (SmallMetricRep.ofMetricSpace Y hY).Carrier = Metric.correspondenceEGHDist X Y
  rw [← Metric.correspondenceEGHDist_isometryEquiv_left
      (SmallMetricRep.ofMetricSpaceIsometryEquiv X hX),
    ← Metric.correspondenceEGHDist_isometryEquiv_right
      (SmallMetricRep.ofMetricSpaceIsometryEquiv Y hY)]

/-- Canonical metric space representative `p.Rep : Type u` of an element `p : GHLe n`. -/
noncomputable abbrev GHLe.Rep {n : Cardinal.{u}} (p : GHLe.{u} n) : Type u :=
  (Quotient.out p).Carrier

/-- The canonical representative `p.Rep` has cardinality at most `n`. -/
theorem GHLe.card_rep_le {n : Cardinal.{u}} (p : GHLe.{u} n) : #p.Rep ≤ n :=
  (Quotient.out p).card_carrier_le

/-- The canonical representative `p.Rep` has cardinality at least $1$. -/
theorem GHLe.one_le_card_rep {n : Cardinal.{u}} (p : GHLe.{u} n) : 1 ≤ #p.Rep :=
  (Quotient.out p).one_le_card_carrier

/-- Surjectivity of `toGHLe`: every `p : GHLe n` is represented by `p.Rep`. -/
@[simp] theorem GHLe.toGHLe_rep {n : Cardinal.{u}} (p : GHLe.{u} n) :
    toGHLe p.Rep p.card_rep_le = p :=
  (mk_smallMetricRep_eq_toGHLe (Quotient.out p)).symm.trans (Quotient.out_eq p)

/-- Extended distance on `GHLe n` expressed via canonical representatives `p.Rep` and `q.Rep`. -/
theorem edist_ghLe {n : Cardinal.{u}} (p q : GHLe.{u} n) :
    edist p q = Metric.correspondenceEGHDist p.Rep q.Rep := by
  conv_lhs => rw [← p.toGHLe_rep, ← q.toGHLe_rep, edist_toGHLe]

/-- Isometric equivalence between `X` and the canonical representative `(toGHLe X hX).Rep`. -/
noncomputable def toGHLeRepIsometryEquiv {n : Cardinal.{u}} (X : Type u) [MetricSpace X]
    [Nonempty X] (hX : #X ≤ n) : X ≃ᵢ (toGHLe X hX).Rep :=
  Classical.choice (toGHLe_eq_iff.mp (toGHLe X hX).toGHLe_rep.symm)

/-- The canonical representative of `toGHLe X hX` has the same cardinality as `X`. -/
@[simp, grind =] theorem card_rep_toGHLe {n : Cardinal.{u}} (X : Type u) [MetricSpace X]
    [Nonempty X] (hX : #X ≤ n) : #(toGHLe X hX).Rep = #X :=
  (toGHLeRepIsometryEquiv X hX).toEquiv.symm.cardinal_eq

/-- One-point metric space class $\Delta_1 \in \mathcal{GH}_n$ for $n \ge 1$. -/
noncomputable def deltaOne {n : Cardinal.{u}} (hn : 1 ≤ n) : GHLe.{u} n :=
  toGHLe PUnit.{u + 1} ((Cardinal.mk_eq_one PUnit.{u + 1}).le.trans hn)

/-- Equational unfolding of `deltaOne`. -/
theorem deltaOne_def {n : Cardinal.{u}} (hn : 1 ≤ n) :
    deltaOne hn = toGHLe PUnit.{u + 1} ((Cardinal.mk_eq_one PUnit.{u + 1}).le.trans hn) := rfl

/-- `GHLe n` is nonempty if and only if $1 \le n$. -/
theorem nonempty_ghLe_iff {n : Cardinal.{u}} : Nonempty (GHLe.{u} n) ↔ 1 ≤ n :=
  ⟨fun ⟨p⟩ ↦ p.one_le_card_rep.trans p.card_rep_le, fun hn ↦ ⟨deltaOne hn⟩⟩

/-! ### Exact-Cardinality and Bounded Moduli Strata $\mathcal{GH}_{[n]}$, $\mathcal{B}_n$,
$\mathcal{B}_{[n]}$ -/

/-- Exact-cardinality Gromov–Hausdorff stratum $\mathcal{GH}_{[n]} \subseteq \mathcal{GH}_n$. -/
def GHCard (n : Cardinal.{u}) : Set (GHLe.{u} n) := {p : GHLe.{u} n | #p.Rep = n}
/-- Equational unfolding of `GHCard`. -/
theorem ghCard_def (n : Cardinal.{u}) : GHCard.{u} n = {p : GHLe.{u} n | #p.Rep = n} := rfl
@[simp, grind =] theorem mem_ghCard_iff {n : Cardinal.{u}} {p : GHLe.{u} n} :
    p ∈ GHCard n ↔ #p.Rep = n := Iff.rfl

/-- `toGHLe X hX` lies in `GHCard n` if and only if `#X = n`. -/
@[grind =] theorem mem_ghCard_toGHLe_iff {n : Cardinal.{u}} {X : Type u} [MetricSpace X]
    [Nonempty X] (hX : #X ≤ n) : toGHLe X hX ∈ GHCard n ↔ #X = n := by
  rw [mem_ghCard_iff, card_rep_toGHLe]

/-- Existential characterization of `GHCard n`. -/
theorem mem_ghCard_iff_exists {n : Cardinal.{u}} {p : GHLe.{u} n} :
    p ∈ GHCard n ↔
      ∃ (X : Type u) (_ : MetricSpace X) (_ : Nonempty X) (hX : #X = n), toGHLe X hX.le = p := by
  refine ⟨fun hp ↦ ⟨p.Rep, inferInstance, inferInstance, hp, p.toGHLe_rep⟩, ?_⟩
  rintro ⟨X, _, _, hX, rfl⟩
  exact (mem_ghCard_toGHLe_iff (X := X) hX.le).mpr hX

/-- Subtype carrier for $\mathcal{GH}_{[n]}$, inheriting `PseudoEMetricSpace` from `GHLe n`. -/
abbrev GHCardSpace (n : Cardinal.{u}) : Type u := ↥(GHCard.{u} n)

/-- Canonical constructor mapping a nonempty metric space `X` with `#X = n` into `GHCard n`. -/
noncomputable def toGHCard {n : Cardinal.{u}} (X : Type u) [MetricSpace X] [Nonempty X]
    (hX : #X = n) : GHCard.{u} n := ⟨toGHLe X hX.le, (mem_ghCard_toGHLe_iff hX.le).mpr hX⟩
/-- Equational unfolding of `toGHCard`. -/
theorem toGHCard_def {n : Cardinal.{u}} (X : Type u) [MetricSpace X] [Nonempty X] (hX : #X = n) :
    toGHCard X hX = ⟨toGHLe X hX.le, (mem_ghCard_toGHLe_iff hX.le).mpr hX⟩ := rfl
@[simp, grind =] theorem coe_toGHCard {n : Cardinal.{u}} (X : Type u) [MetricSpace X] [Nonempty X]
    (hX : #X = n) : (toGHCard X hX : GHLe.{u} n) = toGHLe X hX.le := rfl

@[simp, grind =] theorem toGHCard_eq_iff {n : Cardinal.{u}} {X Y : Type u} [MetricSpace X]
    [Nonempty X] [MetricSpace Y] [Nonempty Y] {hX : #X = n} {hY : #Y = n} :
    toGHCard X hX = toGHCard Y hY ↔ Nonempty (X ≃ᵢ Y) := by
  rw [Subtype.ext_iff, coe_toGHCard, coe_toGHCard, toGHLe_eq_iff]

@[simp, grind =] theorem edist_toGHCard {n : Cardinal.{u}} {X Y : Type u} [MetricSpace X]
    [Nonempty X] [MetricSpace Y] [Nonempty Y] (hX : #X = n) (hY : #Y = n) :
    edist (toGHCard X hX) (toGHCard Y hY) = Metric.correspondenceEGHDist X Y :=
  edist_toGHLe hX.le hY.le

private lemma boundedSpace_iff_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : BoundedSpace X ↔ BoundedSpace Y := by
  simp only [← Bornology.isBounded_univ, Metric.isBounded_iff_ediam_ne_top]
  rw [← e.surjective.range_eq, e.isometry.ediam_range]

/-- `(toGHLe X hX).Rep` is bounded if and only if `X` is bounded. -/
@[simp] theorem boundedSpace_rep_toGHLe_iff {n : Cardinal.{u}} {X : Type u} [MetricSpace X]
    [Nonempty X] (hX : #X ≤ n) : BoundedSpace (toGHLe X hX).Rep ↔ BoundedSpace X :=
  (boundedSpace_iff_of_isometryEquiv (toGHLeRepIsometryEquiv X hX)).symm

/-- Cardinal-filtered bounded Gromov–Hausdorff moduli set $\mathcal{B}_n \subseteq \mathcal{GH}_n$.
-/
def BoundedGHLe (n : Cardinal.{u}) : Set (GHLe.{u} n) := {p : GHLe.{u} n | BoundedSpace p.Rep}
/-- Equational unfolding of `BoundedGHLe`. -/
theorem boundedGHLe_def (n : Cardinal.{u}) :
    BoundedGHLe.{u} n = {p : GHLe.{u} n | BoundedSpace p.Rep} := rfl
@[simp, grind =] theorem mem_boundedGHLe_iff {n : Cardinal.{u}} {p : GHLe.{u} n} :
    p ∈ BoundedGHLe n ↔ BoundedSpace p.Rep := Iff.rfl

/-- `toGHLe X hX` lies in `BoundedGHLe n` if and only if `BoundedSpace X`. -/
@[grind =] theorem mem_boundedGHLe_toGHLe_iff {n : Cardinal.{u}} {X : Type u} [MetricSpace X]
    [Nonempty X] (hX : #X ≤ n) : toGHLe X hX ∈ BoundedGHLe n ↔ BoundedSpace X :=
  boundedSpace_rep_toGHLe_iff hX

/-- Cloud characterization of $\mathcal{B}_n$: for $1 \le n$, `p ∈ BoundedGHLe n` if and only if
`p` lies at finite Gromov–Hausdorff distance from `deltaOne hn`. -/
theorem mem_boundedGHLe_iff_edist_deltaOne_lt_top {n : Cardinal.{u}} (hn : 1 ≤ n)
    (p : GHLe.{u} n) : p ∈ BoundedGHLe n ↔ edist p (deltaOne hn) < ⊤ := by
  rw [mem_boundedGHLe_iff, deltaOne_def, ← p.toGHLe_rep, edist_toGHLe, p.toGHLe_rep,
    Metric.correspondenceEGHDist_punit_lt_top_iff]

/-- Any two elements of `BoundedGHLe n` lie at finite extended Gromov–Hausdorff distance. -/
theorem edist_lt_top_of_mem_boundedGHLe {n : Cardinal.{u}} {p q : GHLe.{u} n}
    (hp : p ∈ BoundedGHLe n) (hq : q ∈ BoundedGHLe n) : edist p q < ⊤ := by
  let _ : BoundedSpace p.Rep := hp
  let _ : BoundedSpace q.Rep := hq
  rw [edist_ghLe]
  exact Metric.correspondenceEGHDist_le_max_punit.{u, u, 0, 0}.trans_lt <| max_lt
    (Metric.correspondenceEGHDist_punit_lt_top_iff.{u, 0}.mpr hp)
    (Metric.correspondenceEGHDist_punit_lt_top_iff.{u, 0}.mpr hq)

/-- Finite `PseudoMetricSpace` structure on `↥(BoundedGHLe n)` compatible with `GHLe n`. -/
noncomputable instance instPseudoMetricSpaceBoundedGHLe (n : Cardinal.{u}) :
    PseudoMetricSpace ↥(BoundedGHLe.{u} n) :=
  PseudoEMetricSpace.toPseudoMetricSpace fun p q ↦ (edist_lt_top_of_mem_boundedGHLe p.2 q.2).ne

@[simp, grind =] theorem dist_boundedGHLe_eq {n : Cardinal.{u}} (p q : BoundedGHLe.{u} n) :
    dist p q = (edist p.1 q.1).toReal := rfl

/-- Exact-cardinality bounded Gromov–Hausdorff stratum
$\mathcal{B}_{[n]} = \mathcal{GH}_{[n]} \cap \mathcal{B}_n$. -/
def BoundedGHCard (n : Cardinal.{u}) : Set (GHLe.{u} n) := GHCard n ∩ BoundedGHLe n
/-- Equational unfolding of `BoundedGHCard`. -/
theorem boundedGHCard_def (n : Cardinal.{u}) :
    BoundedGHCard.{u} n = GHCard n ∩ BoundedGHLe n := rfl
@[simp, grind =] theorem mem_boundedGHCard_iff {n : Cardinal.{u}} {p : GHLe.{u} n} :
    p ∈ BoundedGHCard n ↔ p ∈ GHCard n ∧ p ∈ BoundedGHLe n := Iff.rfl

/-- `toGHLe X hX` lies in `BoundedGHCard n` if and only if `#X = n` and `BoundedSpace X`. -/
@[grind =] theorem mem_boundedGHCard_toGHLe_iff {n : Cardinal.{u}} {X : Type u}
    [MetricSpace X] [Nonempty X] (hX : #X ≤ n) :
    toGHLe X hX ∈ BoundedGHCard n ↔ #X = n ∧ BoundedSpace X := by
  rw [mem_boundedGHCard_iff, mem_ghCard_toGHLe_iff, mem_boundedGHLe_toGHLe_iff]

/-- Finite `PseudoMetricSpace` structure on `↥(BoundedGHCard n)` compatible with `GHLe n`. -/
noncomputable instance instPseudoMetricSpaceBoundedGHCard (n : Cardinal.{u}) :
    PseudoMetricSpace ↥(BoundedGHCard.{u} n) :=
  PseudoEMetricSpace.toPseudoMetricSpace fun p q ↦ (edist_lt_top_of_mem_boundedGHLe p.2.2 q.2.2).ne

@[simp, grind =] theorem dist_boundedGHCard_eq {n : Cardinal.{u}} (p q : BoundedGHCard.{u} n) :
    dist p q = (edist p.1 q.1).toReal := rfl

/-! ### Cardinal Transition Maps and Topological Classes -/

/-- Canonical isometric inclusion $\mathcal{GH}_n \hookrightarrow \mathcal{GH}_m$ for $n \le m$. -/
noncomputable def ghLeCastLE {n m : Cardinal.{u}} (h : n ≤ m) (p : GHLe.{u} n) : GHLe.{u} m :=
  toGHLe p.Rep (p.card_rep_le.trans h)
/-- Equational unfolding of `ghLeCastLE`. -/
theorem ghLeCastLE_def {n m : Cardinal.{u}} (h : n ≤ m) (p : GHLe.{u} n) :
    ghLeCastLE h p = toGHLe p.Rep (p.card_rep_le.trans h) := rfl

/-- `ghLeCastLE` commutes with `toGHLe`. -/
@[simp, grind =] theorem ghLeCastLE_toGHLe {n m : Cardinal.{u}} (h : n ≤ m) (X : Type u)
    [MetricSpace X] [Nonempty X] (hX : #X ≤ n) :
    ghLeCastLE h (toGHLe X hX) = toGHLe X (hX.trans h) :=
  toGHLe_eq_iff.mpr ⟨(toGHLeRepIsometryEquiv X hX).symm⟩

@[simp] theorem ghLeCastLE_refl (n : Cardinal.{u}) (p : GHLe.{u} n) :
    ghLeCastLE le_rfl p = p := p.toGHLe_rep

@[simp] theorem ghLeCastLE_trans {k n m : Cardinal.{u}} (h₁ : k ≤ n) (h₂ : n ≤ m) (p : GHLe.{u} k) :
    ghLeCastLE h₂ (ghLeCastLE h₁ p) = ghLeCastLE (h₁.trans h₂) p := by
  rw [← p.toGHLe_rep, ghLeCastLE_toGHLe, ghLeCastLE_toGHLe, ghLeCastLE_toGHLe]

/-- `ghLeCastLE h` is injective for all $n \le m$. -/
theorem ghLeCastLE_injective {n m : Cardinal.{u}} (h : n ≤ m) :
    Function.Injective (ghLeCastLE.{u} h) := fun p q hpq ↦ by
  rw [← p.toGHLe_rep, ← q.toGHLe_rep] at hpq ⊢
  rw [ghLeCastLE_toGHLe, ghLeCastLE_toGHLe, toGHLe_eq_iff] at hpq
  exact toGHLe_eq_iff.mpr hpq

/-- `ghLeCastLE h` preserves extended Gromov–Hausdorff distance. -/
@[simp, grind =] theorem edist_ghLeCastLE {n m : Cardinal.{u}} (h : n ≤ m) (p q : GHLe.{u} n) :
    edist (ghLeCastLE h p) (ghLeCastLE h q) = edist p q := by
  rw [ghLeCastLE_def, ghLeCastLE_def, edist_toGHLe, edist_ghLe]

/-- `ghLeCastLE h` is an isometry from `GHLe n` into `GHLe m`. -/
theorem isometry_ghLeCastLE {n m : Cardinal.{u}} (h : n ≤ m) : Isometry (ghLeCastLE.{u} h) :=
  fun p q ↦ edist_ghLeCastLE h p q

/-- Topological consistency condition: for $n \le m$, the topology $\tau_n$ on `GHLe n` is induced
from the topology $\tau_m$ on `GHLe m` along `ghLeCastLE h`. -/
theorem isInducing_ghLeCastLE {n m : Cardinal.{u}} (h : n ≤ m) :
    Topology.IsInducing (ghLeCastLE.{u} h) :=
  (isometry_ghLeCastLE h).isUniformInducing.isInducing

/-- `ghLeCastLE h` is a topological embedding of `GHLe n` into `GHLe m`. -/
theorem isEmbedding_ghLeCastLE {n m : Cardinal.{u}} (h : n ≤ m) :
    Topology.IsEmbedding (ghLeCastLE.{u} h) := ⟨isInducing_ghLeCastLE h, ghLeCastLE_injective h⟩

/-- Explicit equality of $\tau_n$ with the pullback of $\tau_m$ along `ghLeCastLE h`. -/
theorem topologicalSpace_ghLe_eq_induced {n m : Cardinal.{u}} (h : n ≤ m) :
    (inferInstance : TopologicalSpace (GHLe.{u} n)) =
      TopologicalSpace.induced (ghLeCastLE.{u} h) inferInstance :=
  (isInducing_ghLeCastLE h).eq_induced

/-- Continuity transfer across cardinal filtration stages: for $n \le m$, `f : Z → GHLe n` is
continuous if and only if `ghLeCastLE h ∘ f : Z → GHLe m` is continuous. -/
theorem continuous_ghLeCastLE_comp_iff {Z : Type*} [TopologicalSpace Z] {n m : Cardinal.{u}}
    (h : n ≤ m) {f : Z → GHLe.{u} n} : Continuous f ↔ Continuous (ghLeCastLE h ∘ f) :=
  (isInducing_ghLeCastLE h).continuous_iff

/-- Sequential convergence transfer across cardinal filtration stages: for $n \le m$,
`u : ℕ → GHLe n` tends to `L` if and only if `ghLeCastLE h ∘ u` tends to `ghLeCastLE h L`. -/
theorem tendsto_ghLeCastLE_comp_iff {n m : Cardinal.{u}} (h : n ≤ m) {u : ℕ → GHLe.{u} n}
    {L : GHLe.{u} n} :
    Filter.Tendsto u Filter.atTop (𝓝 L) ↔
      Filter.Tendsto (ghLeCastLE h ∘ u) Filter.atTop (𝓝 (ghLeCastLE h L)) :=
  (isInducing_ghLeCastLE h).tendsto_nhds_iff

/-- `ghLeCastLE h` restricts to `BoundedGHLe n → BoundedGHLe m`. -/
theorem mem_boundedGHLe_ghLeCastLE_iff {n m : Cardinal.{u}} (h : n ≤ m) {p : GHLe.{u} n} :
    ghLeCastLE h p ∈ BoundedGHLe m ↔ p ∈ BoundedGHLe n := by
  rw [ghLeCastLE_def, mem_boundedGHLe_toGHLe_iff, mem_boundedGHLe_iff]

/-- Isometric transition map $\mathcal{B}_n \hookrightarrow \mathcal{B}_m$ for $n \le m$. -/
noncomputable def boundedGHLeCastLE {n m : Cardinal.{u}} (h : n ≤ m) (p : BoundedGHLe.{u} n) :
    BoundedGHLe.{u} m := ⟨ghLeCastLE h p.1, (mem_boundedGHLe_ghLeCastLE_iff h).mpr p.2⟩

/-- `boundedGHLeCastLE h` is an isometry from `BoundedGHLe n` into `BoundedGHLe m`. -/
theorem isometry_boundedGHLeCastLE {n m : Cardinal.{u}} (h : n ≤ m) :
    Isometry (boundedGHLeCastLE.{u} h) := fun p q ↦ edist_ghLeCastLE h p.1 q.1

/-- Topological class filtered by cardinal-indexed stages `Stage n : Type u` with coherent
injective topology-inducing transition maps `castLE`. -/
structure TopologicalClass : Type (u + 1) where
  /-- Stage type $\mathcal{C}_n$ at cardinal level `n`. -/
  Stage : Cardinal.{u} → Type u
  /-- Topology $\tau_n$ on $\mathcal{C}_n$. -/
  [instTopologicalSpace : ∀ n, TopologicalSpace (Stage n)]
  /-- Inclusion map $\mathcal{C}_n \to \mathcal{C}_m$ for $n \le m$. -/
  castLE : ∀ {n m : Cardinal.{u}}, n ≤ m → Stage n → Stage m
  /-- Identity law for `castLE`. -/
  castLE_refl : ∀ (n : Cardinal.{u}) (x : Stage n), castLE le_rfl x = x
  /-- Functoriality law for `castLE`. -/
  castLE_trans : ∀ {k n m : Cardinal.{u}} (h₁ : k ≤ n) (h₂ : n ≤ m) (x : Stage k),
    castLE h₂ (castLE h₁ x) = castLE (h₁.trans h₂) x
  /-- Injectivity of `castLE`. -/
  injective_castLE : ∀ {n m : Cardinal.{u}} (h : n ≤ m), Function.Injective (castLE h)
  /-- Topological consistency condition: $\tau_n$ is induced from $\tau_m$ along `castLE`. -/
  isInducing_castLE : ∀ {n m : Cardinal.{u}} (h : n ≤ m), Topology.IsInducing (castLE h)

attribute [instance] TopologicalClass.instTopologicalSpace

/-- Continuity of $f : Z \to \mathcal{C}_n$ is preserved and reflected under `C.castLE h`. -/
theorem TopologicalClass.continuous_castLE_comp_iff (C : TopologicalClass.{u}) {Z : Type*}
    [TopologicalSpace Z] {n m : Cardinal.{u}} (h : n ≤ m) {f : Z → C.Stage n} :
    Continuous f ↔ Continuous (C.castLE h ∘ f) := (C.isInducing_castLE h).continuous_iff

/-- Sequential convergence in $\mathcal{C}_n$ is preserved and reflected under `C.castLE h`. -/
theorem TopologicalClass.tendsto_castLE_comp_iff (C : TopologicalClass.{u}) {n m : Cardinal.{u}}
    (h : n ≤ m) {u : ℕ → C.Stage n} {L : C.Stage n} :
    Filter.Tendsto u Filter.atTop (𝓝 L) ↔
      Filter.Tendsto (C.castLE h ∘ u) Filter.atTop (𝓝 (C.castLE h L)) :=
  (C.isInducing_castLE h).tendsto_nhds_iff

/-- The Gromov–Hausdorff class $\mathcal{GH}$ realized as a `TopologicalClass` via `GHLe`. -/
noncomputable def ghTopologicalClass : TopologicalClass.{u} where
  Stage := GHLe.{u}
  castLE h := ghLeCastLE h
  castLE_refl := ghLeCastLE_refl
  castLE_trans := ghLeCastLE_trans
  injective_castLE := ghLeCastLE_injective
  isInducing_castLE := isInducing_ghLeCastLE

/-- The bounded Gromov–Hausdorff class $\mathcal{B}$ realized as a `TopologicalClass` via
`BoundedGHLe`. -/
noncomputable def boundedGHTopologicalClass : TopologicalClass.{u} where
  Stage n := ↥(BoundedGHLe.{u} n)
  castLE h := boundedGHLeCastLE h
  castLE_refl n p := Subtype.ext (ghLeCastLE_refl n p.1)
  castLE_trans h₁ h₂ p := Subtype.ext (ghLeCastLE_trans h₁ h₂ p.1)
  injective_castLE h _ _ hpq := Subtype.ext (ghLeCastLE_injective h (congrArg Subtype.val hpq))
  isInducing_castLE h := (isometry_boundedGHLeCastLE h).isUniformInducing.isInducing

end CardinalFiltration

/-! ### Correspondence Formula and Diameter Estimates -/

section CorrespondenceAndDiameterEstimates

/-- Correspondence characterization of the realization Gromov–Hausdorff distance:
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{real}}(X, Y) =
\frac{1}{2}\inf_{R \in \mathcal{R}(X, Y)} \mathrm{edis}(R)$. -/
theorem realizationEGHDist_eq_half_iInf_edistortion (X : Type u) (Y : Type v)
    [MetricSpace X] [MetricSpace Y] :
    Metric.realizationEGHDist X Y =
      (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) / 2 := by
  rw [Metric.realizationEGHDist_eq_correspondenceEGHDist, Metric.correspondenceEGHDist_def]

/-- On `GHLe n`, `edist (toGHLe X hX) (toGHLe Y hY)` coincides with `Metric.realizationEGHDist X Y`.
-/
theorem edist_toGHLe_eq_realizationEGHDist {n : Cardinal.{u}} {X Y : Type u} [MetricSpace X]
    [Nonempty X] [MetricSpace Y] [Nonempty Y] (hX : #X ≤ n) (hY : #Y ≤ n) :
    edist (toGHLe X hX) (toGHLe Y hY) = Metric.realizationEGHDist X Y := by
  rw [edist_toGHLe, Metric.realizationEGHDist_eq_correspondenceEGHDist]

/-- On `GHLe n`, `edist p q` equals half the infimum of extended distortions over correspondences
between `p.Rep` and `q.Rep`. -/
theorem edist_ghLe_eq_half_iInf_edistortion {n : Cardinal.{u}} (p q : GHLe.{u} n) :
    edist p q =
      (⨅ (R : Set (p.Rep × q.Rep)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) / 2 := by
  rw [edist_ghLe, Metric.correspondenceEGHDist_def]

/-- Twice the extended Gromov–Hausdorff distance from `PUnit` to a nonempty pseudometric space `X`
equals `Metric.ediam (Set.univ : Set X)`. -/
theorem two_mul_correspondenceEGHDist_punit_left (X : Type*) [PseudoMetricSpace X] [Nonempty X] :
    2 * Metric.correspondenceEGHDist PUnit X = Metric.ediam (Set.univ : Set X) := by
  rw [Metric.correspondenceEGHDist_comm, Metric.correspondenceEGHDist_punit_eq_ediam_div_two,
    mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Real diameter identity: for a nonempty bounded pseudometric space `X`,
$2 \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\Delta_1, X).\mathrm{toReal} = \mathrm{diam}(X)$. -/
theorem two_mul_toReal_correspondenceEGHDist_punit_left (X : Type*) [PseudoMetricSpace X]
    [Nonempty X] [BoundedSpace X] :
    2 * (Metric.correspondenceEGHDist PUnit X).toReal = Metric.diam (Set.univ : Set X) := by
  rw [Metric.correspondenceEGHDist_comm, Metric.correspondenceEGHDist_punit_eq,
    ENNReal.toReal_ofReal (div_nonneg Metric.diam_nonneg zero_le_two),
    mul_div_cancel₀ _ two_ne_zero]

/-- On `GHLe n` ($1 \le n$), twice `edist (deltaOne hn) (toGHLe X hX)` equals `ediam Set.univ`. -/
theorem two_mul_edist_deltaOne_toGHLe {n : Cardinal.{u}} (hn : 1 ≤ n) (X : Type u)
    [MetricSpace X] [Nonempty X] (hX : #X ≤ n) :
    2 * edist (deltaOne hn) (toGHLe X hX) = Metric.ediam (Set.univ : Set X) := by
  rw [deltaOne_def, edist_toGHLe, two_mul_correspondenceEGHDist_punit_left]

/-- Twice the extended Gromov–Hausdorff distance between nonempty pseudometric spaces `X` and `Y`
is at most $\max\{\mathrm{ediam}(X), \mathrm{ediam}(Y)\}$. -/
theorem two_mul_correspondenceEGHDist_le_max_ediam (X : Type u) (Y : Type v) [PseudoMetricSpace X]
    [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y] :
    2 * Metric.correspondenceEGHDist X Y ≤
      max (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) := by
  have hle := mul_le_mul_of_nonneg_left
    (Metric.correspondenceEGHDist_le_max_punit.{u, v, 0, 0} (X := X) (Y := Y))
    (bot_le : (0 : ℝ≥0∞) ≤ 2)
  refine hle.trans_eq ?_
  rw [Monotone.map_max fun _ _ h ↦ mul_le_mul_of_nonneg_left h (bot_le : (0 : ℝ≥0∞) ≤ 2),
    Metric.correspondenceEGHDist_comm X PUnit.{1}, Metric.correspondenceEGHDist_comm Y PUnit.{1},
    two_mul_correspondenceEGHDist_punit_left, two_mul_correspondenceEGHDist_punit_left]

/-- Real diameter upper bound: for nonempty bounded pseudometric spaces `X` and `Y`,
$2 \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y).\mathrm{toReal} \le
\max\{\mathrm{diam}(X), \mathrm{diam}(Y)\}$. -/
theorem two_mul_toReal_correspondenceEGHDist_le_max_diam (X : Type u) (Y : Type v)
    [PseudoMetricSpace X] [Nonempty X] [BoundedSpace X] [PseudoMetricSpace Y] [Nonempty Y]
    [BoundedSpace Y] :
    2 * (Metric.correspondenceEGHDist X Y).toReal ≤
      max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) := by
  have hle := Metric.correspondenceEGHDist_le_max_punit.{u, v, 0, 0} (X := X) (Y := Y)
  rw [Metric.max_correspondenceEGHDist_punit_eq.{u, v, 0, 0} (X := X) (Y := Y)] at hle
  have hnn : 0 ≤ max (Metric.diam (Set.univ : Set X)) (Metric.diam (Set.univ : Set Y)) / 2 :=
    div_nonneg (le_trans Metric.diam_nonneg (le_max_left _ _)) zero_le_two
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hnn] at hreal
  linarith

/-- If `X` is bounded and `Metric.correspondenceEGHDist X Y < ⊤` for nonempty pseudometric spaces
`X` and `Y`, then `Y` is bounded. -/
theorem boundedSpace_of_correspondenceEGHDist_lt_top {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y] (hX : BoundedSpace X)
    (hfin : Metric.correspondenceEGHDist X Y < ⊤) : BoundedSpace Y := by
  rw [← Metric.correspondenceEGHDist_punit_lt_top_iff.{v, 0}]
  have hXP : Metric.correspondenceEGHDist X PUnit.{1} < ⊤ :=
    Metric.correspondenceEGHDist_punit_lt_top_iff.{u, 0}.mpr hX
  have hYX : Metric.correspondenceEGHDist Y X < ⊤ := by rwa [Metric.correspondenceEGHDist_comm]
  exact (Metric.correspondenceEGHDist_triangle Y X PUnit.{1}).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hYX, hXP⟩)

private lemma ennreal_edist_ofReal {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    edist (ENNReal.ofReal x) (ENNReal.ofReal y) = ENNReal.ofReal |x - y| := by
  rw [ENNReal.edist_eq_max, ← ENNReal.ofReal_sub x hy, ← ENNReal.ofReal_sub y hx,
    ← Monotone.map_max fun _ _ h ↦ ENNReal.ofReal_le_ofReal h, ← neg_sub x y, ← abs_eq_max_neg]

/-- Extended diameter-difference bound: if at least one of the nonempty pseudometric spaces `X` and
`Y` is bounded, then
$\mathrm{edist}(\mathrm{ediam}(X), \mathrm{ediam}(Y)) \le
2 \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y)$. -/
theorem edist_ediam_le_two_mul_correspondenceEGHDist {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y]
    (h : BoundedSpace X ∨ BoundedSpace Y) :
    edist (Metric.ediam (Set.univ : Set X)) (Metric.ediam (Set.univ : Set Y)) ≤
      2 * Metric.correspondenceEGHDist X Y := by
  by_cases htop : Metric.correspondenceEGHDist X Y = ⊤
  · rw [htop, ENNReal.mul_top two_ne_zero]; exact le_top
  · have hlt : Metric.correspondenceEGHDist X Y < ⊤ := lt_top_iff_ne_top.mpr htop
    obtain ⟨hX, hY⟩ : BoundedSpace X ∧ BoundedSpace Y :=
      h.elim (fun hX ↦ ⟨hX, boundedSpace_of_correspondenceEGHDist_lt_top hX hlt⟩)
        (fun hY ↦ ⟨boundedSpace_of_correspondenceEGHDist_lt_top hY
          (by rwa [Metric.correspondenceEGHDist_comm]), hY⟩)
    have hedX : Metric.ediam (Set.univ : Set X) = ENNReal.ofReal (Metric.diam (Set.univ : Set X)) :=
      (ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hX.bounded_univ)).symm
    have hedY : Metric.ediam (Set.univ : Set Y) = ENNReal.ofReal (Metric.diam (Set.univ : Set Y)) :=
      (ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hY.bounded_univ)).symm
    rw [hedX, hedY, ennreal_edist_ofReal Metric.diam_nonneg Metric.diam_nonneg]
    have hmul := mul_le_mul_of_nonneg_left
      (@Metric.ofReal_abs_diam_sub_div_two_le_correspondenceEGHDist X Y _ hX _ hY)
      (bot_le : (0 : ℝ≥0∞) ≤ 2)
    rwa [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, mul_comm,
      ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hmul

/-- Real diameter-difference bound: if at least one of `X` and `Y` is bounded and
`Metric.correspondenceEGHDist X Y < ⊤`, then
$|\mathrm{diam}(X) - \mathrm{diam}(Y)| \le
2 \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y).\mathrm{toReal}$. -/
theorem abs_diam_sub_le_two_mul_toReal_correspondenceEGHDist_of_lt_top {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y]
    (h : BoundedSpace X ∨ BoundedSpace Y) (hfin : Metric.correspondenceEGHDist X Y < ⊤) :
    |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| ≤
      2 * (Metric.correspondenceEGHDist X Y).toReal := by
  obtain ⟨hX, hY⟩ : BoundedSpace X ∧ BoundedSpace Y :=
    h.elim (fun hX ↦ ⟨hX, boundedSpace_of_correspondenceEGHDist_lt_top hX hfin⟩)
      (fun hY ↦ ⟨boundedSpace_of_correspondenceEGHDist_lt_top hY
        (by rwa [Metric.correspondenceEGHDist_comm]), hY⟩)
  have hreal := ENNReal.toReal_mono hfin.ne
    (@Metric.ofReal_abs_diam_sub_div_two_le_correspondenceEGHDist X Y _ hX _ hY)
  rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) zero_le_two)] at hreal
  linarith

/-- Real diameter-difference bound on bounded pseudometric spaces `X` and `Y`:
$|\mathrm{diam}(X) - \mathrm{diam}(Y)| \le
2 \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y).\mathrm{toReal}$. -/
theorem abs_diam_sub_le_two_mul_toReal_correspondenceEGHDist (X : Type u) (Y : Type v)
    [PseudoMetricSpace X] [Nonempty X] [BoundedSpace X] [PseudoMetricSpace Y] [Nonempty Y]
    [BoundedSpace Y] :
    |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| ≤
      2 * (Metric.correspondenceEGHDist X Y).toReal := by
  have hfin : Metric.correspondenceEGHDist X Y < ⊤ :=
    Metric.correspondenceEGHDist_le_max_punit.{u, v, 0, 0}.trans_lt <| max_lt
      (Metric.correspondenceEGHDist_punit_lt_top_iff.{u, 0}.mpr inferInstance)
      (Metric.correspondenceEGHDist_punit_lt_top_iff.{v, 0}.mpr inferInstance)
  exact abs_diam_sub_le_two_mul_toReal_correspondenceEGHDist_of_lt_top (Or.inl inferInstance) hfin

end CorrespondenceAndDiameterEstimates

/-! ### Optimal Correspondences, Optimal Realizations, and Geodesics in `GHSpace` -/

section CompactOptimalAndGeodesics

variable {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- On nonempty compact metric spaces `X` and `Y`, `R : Set (X × Y)` is an optimal correspondence
if and only if it is a correspondence and `Metric.distortion R = 2 * ghDist X Y`. -/
theorem isOptimalCorrespondence_iff_distortion {R : Set (X × Y)} :
    IsOptimalCorrespondence R ↔
      Metric.IsCorrespondence R ∧ Metric.distortion R = 2 * ghDist X Y := by
  rw [isOptimalCorrespondence_iff, correspondenceEGHDist_eq_ofReal_ghDist]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hgh : 0 ≤ ghDist X Y := dist_nonneg
    rw [Metric.distortion_def, h, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
      ENNReal.toReal_ofReal (by positivity)]
  · rw [← Metric.ofReal_distortion (Metric.edistortion_ne_top_of_compactSpace R), h,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

variable (X Y) in
/-- `GromovHausdorff.optimalCorrespondence X Y` is a closed subset of $X \times Y$. -/
theorem isClosed_optimalCorrespondence : IsClosed (optimalCorrespondence X Y) := by
  rw [optimalCorrespondence_def]
  exact isClosed_le
    (((isometry_optimalGHInjl X Y).continuous.comp continuous_fst).dist
      ((isometry_optimalGHInjr X Y).continuous.comp continuous_snd))
    continuous_const

variable (X Y) in
/-- `GromovHausdorff.optimalCorrespondence X Y` is an optimal correspondence between `X` and `Y`. -/
theorem isOptimalCorrespondence_optimalCorrespondence :
    IsOptimalCorrespondence (optimalCorrespondence X Y) :=
  isOptimalCorrespondence_iff_distortion.mpr
    ⟨isCorrespondence_optimalCorrespondence X Y, distortion_optimalCorrespondence X Y⟩

variable (X Y) in
/-- Optimal isometric realization $(X', Y', Z)$ of nonempty compact metric spaces `X` and `Y` inside
`OptimalGHCoupling X Y`. -/
noncomputable def optimalGHRealization : Metric.GHRealization X Y :=
  Metric.GHRealization.ofIsometry (isometry_optimalGHInjl X Y) (isometry_optimalGHInjr X Y)

variable (X Y) in
/-- `optimalGHRealization X Y` attains the real Gromov–Hausdorff distance `ghDist X Y`. -/
theorem hausdorffDist_optimalGHRealization :
    Metric.hausdorffDist (optimalGHRealization X Y).X' (optimalGHRealization X Y).Y' =
      ghDist X Y := hausdorffDist_optimal

variable (X Y) in
/-- `optimalGHRealization X Y` attains the extended Gromov–Hausdorff distance
`ENNReal.ofReal (ghDist X Y)`. -/
theorem hausdorffEDist_optimalGHRealization :
    Metric.hausdorffEDist (optimalGHRealization X Y).X' (optimalGHRealization X Y).Y' =
      ENNReal.ofReal (ghDist X Y) := by
  have hcompX : IsCompact (optimalGHRealization X Y).X' :=
    isCompact_range (isometry_optimalGHInjl X Y).continuous
  have hcompY : IsCompact (optimalGHRealization X Y).Y' :=
    isCompact_range (isometry_optimalGHInjr X Y).continuous
  have hfin : Metric.hausdorffEDist (optimalGHRealization X Y).X'
      (optimalGHRealization X Y).Y' ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (Set.range_nonempty _) (Set.range_nonempty _) hcompX.isBounded hcompY.isBounded
  rw [← hausdorffDist_optimalGHRealization X Y, Metric.hausdorffDist, ENNReal.ofReal_toReal hfin]

variable (X Y) in
/-- Existence of both a closed optimal correspondence in $X \times Y$ and an isometric realization
$(X', Y', Z)$ attaining the Gromov–Hausdorff distance between nonempty compact metric spaces `X`
and `Y`. -/
theorem exists_isClosed_isOptimalCorrespondence_and_ghRealization :
    (∃ R : Set (X × Y), IsClosed R ∧ IsOptimalCorrespondence R) ∧
      ∃ M : Metric.GHRealization X Y,
        Metric.hausdorffEDist M.X' M.Y' = ENNReal.ofReal (ghDist X Y) ∧
          Metric.hausdorffDist M.X' M.Y' = ghDist X Y :=
  ⟨⟨optimalCorrespondence X Y, isClosed_optimalCorrespondence X Y,
      isOptimalCorrespondence_optimalCorrespondence X Y⟩,
   ⟨optimalGHRealization X Y, hausdorffEDist_optimalGHRealization X Y,
      hausdorffDist_optimalGHRealization X Y⟩⟩

end CompactOptimalAndGeodesics

section CorrInterpAndGeodesic

/-- Intermediate space $R_t$ ($t \in (0, 1)$) associated to a relation $R \subseteq X \times Y$,
endowing $R$ with the metric $d_t((x, y), (x', y')) = (1 - t) d_X(x, x') + t d_Y(y, y')$. -/
@[ext]
structure CorrInterp {X : Type u} {Y : Type v} (R : Set (X × Y)) (t : Set.Ioo (0 : ℝ) 1) :
    Type (max u v) where
  /-- Underlying element of $R \subseteq X \times Y$. -/
  val : R

namespace CorrInterp

/-- Equivalence between `CorrInterp R t` and the subtype `R`. -/
def equivSubtype {X : Type u} {Y : Type v} (R : Set (X × Y)) (t : Set.Ioo (0 : ℝ) 1) :
    CorrInterp R t ≃ R := ⟨CorrInterp.val, CorrInterp.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equivSubtype_apply {X : Type u} {Y : Type v} {R : Set (X × Y)}
    {t : Set.Ioo (0 : ℝ) 1} (p : CorrInterp R t) : equivSubtype R t p = p.val := rfl
@[simp, grind =] theorem equivSubtype_symm_apply {X : Type u} {Y : Type v} {R : Set (X × Y)}
    {t : Set.Ioo (0 : ℝ) 1} (p : R) : (equivSubtype R t).symm p = ⟨p⟩ := rfl

/-- `CorrInterp R t` is nonempty whenever `R` is nonempty. -/
instance instNonempty {X : Type u} {Y : Type v} {R : Set (X × Y)} {t : Set.Ioo (0 : ℝ) 1}
    [Nonempty R] : Nonempty (CorrInterp R t) := let ⟨p⟩ := ‹Nonempty R›; ⟨⟨p⟩⟩

/-- Pseudometric space structure on `CorrInterp R t` with distance
$(1 - t) \, \mathrm{dist}_X + t \, \mathrm{dist}_Y$. -/
noncomputable instance instPseudoMetricSpace {X : Type u} {Y : Type v} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {R : Set (X × Y)} {t : Set.Ioo (0 : ℝ) 1} :
    PseudoMetricSpace (CorrInterp R t) where
  dist p q := (1 - (t : ℝ)) * dist p.val.1.1 q.val.1.1 + (t : ℝ) * dist p.val.1.2 q.val.1.2
  dist_self _ := by simp
  dist_comm _ _ := by simp [dist_comm]
  dist_triangle p q r := by
    linarith [mul_le_mul_of_nonneg_left (dist_triangle p.val.1.1 q.val.1.1 r.val.1.1)
      (sub_nonneg.mpr t.2.2.le),
      mul_le_mul_of_nonneg_left (dist_triangle p.val.1.2 q.val.1.2 r.val.1.2) t.2.1.le]

@[simp, grind =] theorem dist_eq {X : Type u} {Y : Type v} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {R : Set (X × Y)} {t : Set.Ioo (0 : ℝ) 1} (p q : CorrInterp R t) :
    dist p q = (1 - (t : ℝ)) * dist p.val.1.1 q.val.1.1 + (t : ℝ) * dist p.val.1.2 q.val.1.2 := rfl

/-- Metric space structure on `CorrInterp R t` when `X` and `Y` are metric spaces. -/
noncomputable instance instMetricSpace {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {R : Set (X × Y)} {t : Set.Ioo (0 : ℝ) 1} : MetricSpace (CorrInterp R t) where
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq] at h
    have ht0 : 0 < (t : ℝ) := t.2.1
    have ht1 : 0 < 1 - (t : ℝ) := sub_pos.mpr t.2.2
    have h₁ : (1 - (t : ℝ)) * dist p.val.1.1 q.val.1.1 = 0 :=
      le_antisymm (by linarith [mul_nonneg ht0.le (dist_nonneg (x := p.val.1.2) (y := q.val.1.2))])
        (mul_nonneg ht1.le dist_nonneg)
    have h₂ : (t : ℝ) * dist p.val.1.2 q.val.1.2 = 0 :=
      le_antisymm (by linarith [mul_nonneg ht1.le (dist_nonneg (x := p.val.1.1) (y := q.val.1.1))])
        (mul_nonneg ht0.le dist_nonneg)
    exact CorrInterp.ext <| Subtype.ext <| Prod.ext
      (eq_of_dist_eq_zero ((mul_eq_zero.mp h₁).resolve_left ht1.ne'))
      (eq_of_dist_eq_zero ((mul_eq_zero.mp h₂).resolve_left ht0.ne'))

/-- Homeomorphism between `CorrInterp R t` and `R` equipped with the subspace topology from
$X \times Y$. -/
noncomputable def homeomorphSubtype {X : Type u} {Y : Type v} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (R : Set (X × Y)) (t : Set.Ioo (0 : ℝ) 1) : CorrInterp R t ≃ₜ R where
  toEquiv := equivSubtype R t
  continuous_toFun := by
    let c : ℝ≥0 := ⟨min (1 - (t : ℝ)) (t : ℝ), le_min (sub_nonneg.mpr t.2.2.le) t.2.1.le⟩
    have hc : 0 < (c : ℝ) := lt_min (sub_pos.mpr t.2.2) t.2.1
    refine (LipschitzWith.of_dist_le_mul (K := c⁻¹) fun p q ↦ ?_).continuous
    change dist p.val q.val ≤ (c : ℝ)⁻¹ * dist p q
    rw [Subtype.dist_eq, Prod.dist_eq, le_inv_mul_iff₀ hc, mul_max_of_nonneg _ _ hc.le,
      dist_eq, max_le_iff]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left (1 - (t : ℝ)) (t : ℝ)) dist_nonneg).trans
        (le_add_of_nonneg_right (mul_nonneg t.2.1.le dist_nonneg)),
      (mul_le_mul_of_nonneg_right (min_le_right (1 - (t : ℝ)) (t : ℝ)) dist_nonneg).trans
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr t.2.2.le) dist_nonneg))⟩
  continuous_invFun := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ ?_).continuous
    change (1 - (t : ℝ)) * dist p.1.1 q.1.1 + (t : ℝ) * dist p.1.2 q.1.2 ≤ (1 : ℝ) * dist p q
    rw [one_mul, Subtype.dist_eq, Prod.dist_eq]
    calc
      (1 - (t : ℝ)) * dist p.1.1 q.1.1 + (t : ℝ) * dist p.1.2 q.1.2
        ≤ (1 - (t : ℝ)) * max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2) +
            (t : ℝ) * max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr t.2.2.le))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) t.2.1.le)
      _ = max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2) := by ring

/-- `CorrInterp R t` is compact whenever `R` is a compact subspace of $X \times Y$. -/
instance instCompactSpace {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {R : Set (X × Y)} {t : Set.Ioo (0 : ℝ) 1} [CompactSpace R] : CompactSpace (CorrInterp R t) :=
  (homeomorphSubtype R t).symm.compactSpace

end CorrInterp

/-- For any closed subset $R \subseteq X \times Y$ of compact metric spaces and $t \in (0, 1)$,
`CorrInterp R t` is compact. -/
theorem compactSpace_corrInterp {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {R : Set (X × Y)} (hclosed : IsClosed R)
    (t : Set.Ioo (0 : ℝ) 1) : CompactSpace (CorrInterp R t) := by
  let _ : CompactSpace R := isCompact_iff_compactSpace.mp hclosed.isCompact
  infer_instance

private lemma ghDist_left_corrInterp_le {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    [Nonempty R] [CompactSpace R] (t : Set.Ioo (0 : ℝ) 1) :
    ghDist X (CorrInterp R t) ≤ (t : ℝ) * (Metric.distortion R / 2) := by
  let S : Set (X × CorrInterp R t) := {q | q.2.val.1.1 = q.1}
  have hS : Metric.IsCorrespondence S :=
    ⟨fun x ↦ let ⟨y, hxy⟩ := hR.1 x; ⟨⟨⟨(x, y), hxy⟩⟩, rfl⟩, fun p ↦ ⟨p.val.1.1, rfl⟩⟩
  have hfinR : Metric.edistortion R ≠ ⊤ := Metric.edistortion_ne_top_of_compactSpace R
  have hedS : Metric.edistortion S ≤ ENNReal.ofReal ((t : ℝ) * Metric.distortion R) := by
    rw [Metric.edistortion_le_iff]
    rintro ⟨x, p⟩ (hx : p.val.1.1 = x) ⟨x', p'⟩ (hx' : p'.val.1.1 = x')
    subst hx hx'
    rw [edist_dist, Real.dist_eq, CorrInterp.dist_eq,
      show dist p.val.1.1 p'.val.1.1 - ((1 - (t : ℝ)) * dist p.val.1.1 p'.val.1.1 +
        (t : ℝ) * dist p.val.1.2 p'.val.1.2) =
        (t : ℝ) * (dist p.val.1.1 p'.val.1.1 - dist p.val.1.2 p'.val.1.2) by ring,
      abs_mul, abs_of_pos t.2.1]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Metric.abs_dist_sub_le_distortion hfinR p.val.2 p'.val.2) t.2.1.le)
  have hdisS : Metric.distortion S ≤ (t : ℝ) * Metric.distortion R := by
    rw [Metric.distortion_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hedS).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg t.2.1.le (Metric.distortion_nonneg R)))
  linarith [ghDist_le_half_distortion hS]

private lemma ghDist_corrInterp_right_le {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    [Nonempty R] [CompactSpace R] (t : Set.Ioo (0 : ℝ) 1) :
    ghDist (CorrInterp R t) Y ≤ (1 - (t : ℝ)) * (Metric.distortion R / 2) := by
  let S : Set (CorrInterp R t × Y) := {q | q.1.val.1.2 = q.2}
  have hS : Metric.IsCorrespondence S :=
    ⟨fun p ↦ ⟨p.val.1.2, rfl⟩, fun y ↦ let ⟨x, hxy⟩ := hR.2 y; ⟨⟨⟨(x, y), hxy⟩⟩, rfl⟩⟩
  have hfinR : Metric.edistortion R ≠ ⊤ := Metric.edistortion_ne_top_of_compactSpace R
  have ht1 : 0 < 1 - (t : ℝ) := sub_pos.mpr t.2.2
  have hedS : Metric.edistortion S ≤ ENNReal.ofReal ((1 - (t : ℝ)) * Metric.distortion R) := by
    rw [Metric.edistortion_le_iff]
    rintro ⟨p, y⟩ (hy : p.val.1.2 = y) ⟨p', y'⟩ (hy' : p'.val.1.2 = y')
    subst hy hy'
    rw [edist_dist, Real.dist_eq, CorrInterp.dist_eq,
      show (1 - (t : ℝ)) * dist p.val.1.1 p'.val.1.1 + (t : ℝ) * dist p.val.1.2 p'.val.1.2 -
        dist p.val.1.2 p'.val.1.2 =
        (1 - (t : ℝ)) * (dist p.val.1.1 p'.val.1.1 - dist p.val.1.2 p'.val.1.2) by ring,
      abs_mul, abs_of_pos ht1]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Metric.abs_dist_sub_le_distortion hfinR p.val.2 p'.val.2) ht1.le)
  have hdisS : Metric.distortion S ≤ (1 - (t : ℝ)) * Metric.distortion R := by
    rw [Metric.distortion_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hedS).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg ht1.le (Metric.distortion_nonneg R)))
  linarith [ghDist_le_half_distortion hS]

private lemma ghDist_corrInterp_corrInterp_le {X : Type u} {Y : Type v} [MetricSpace X]
    [CompactSpace X] [MetricSpace Y] [CompactSpace Y] {R : Set (X × Y)} [Nonempty R]
    [CompactSpace R] {s t : Set.Ioo (0 : ℝ) 1} (hst : (s : ℝ) ≤ (t : ℝ)) :
    ghDist (CorrInterp R s) (CorrInterp R t) ≤
      ((t : ℝ) - (s : ℝ)) * (Metric.distortion R / 2) := by
  let S : Set (CorrInterp R s × CorrInterp R t) := {q | q.1.val = q.2.val}
  have hS : Metric.IsCorrespondence S := ⟨fun p ↦ ⟨⟨p.val⟩, rfl⟩, fun q ↦ ⟨⟨q.val⟩, rfl⟩⟩
  have hfinR : Metric.edistortion R ≠ ⊤ := Metric.edistortion_ne_top_of_compactSpace R
  have hdiff : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hst
  have hedS : Metric.edistortion S ≤
      ENNReal.ofReal (((t : ℝ) - (s : ℝ)) * Metric.distortion R) := by
    rw [Metric.edistortion_le_iff]
    rintro ⟨p, q⟩ (hpq : p.val = q.val) ⟨p', q'⟩ (hpq' : p'.val = q'.val)
    rw [edist_dist, Real.dist_eq, CorrInterp.dist_eq, CorrInterp.dist_eq, ← hpq, ← hpq',
      show ((1 - (s : ℝ)) * dist p.val.1.1 p'.val.1.1 + (s : ℝ) * dist p.val.1.2 p'.val.1.2) -
        ((1 - (t : ℝ)) * dist p.val.1.1 p'.val.1.1 + (t : ℝ) * dist p.val.1.2 p'.val.1.2) =
        ((t : ℝ) - (s : ℝ)) * (dist p.val.1.1 p'.val.1.1 - dist p.val.1.2 p'.val.1.2) by ring,
      abs_mul, abs_of_nonneg hdiff]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Metric.abs_dist_sub_le_distortion hfinR p.val.2 p'.val.2) hdiff)
  have hdisS : Metric.distortion S ≤ ((t : ℝ) - (s : ℝ)) * Metric.distortion R := by
    rw [Metric.distortion_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hedS).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hdiff (Metric.distortion_nonneg R)))
  linarith [ghDist_le_half_distortion hS]

section GeodesicCurve

variable {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- Curve $t \mapsto R_t$ in `GHSpace` associated to a closed correspondence
$R \subseteq X \times Y$, sending $t \le 0$ to `toGHSpace X`, $t \ge 1$ to `toGHSpace Y`, and
$t \in (0, 1)$ to `toGHSpace (CorrInterp R ⟨t, ht⟩)`. -/
noncomputable def corrGeodesic {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (hclosed : IsClosed R) (t : ℝ) : GHSpace :=
  if ht0 : t ≤ 0 then toGHSpace X
  else if ht1 : 1 ≤ t then toGHSpace Y
  else
    let x₀ : X := Classical.arbitrary X
    let _ : Nonempty R := ⟨⟨(x₀, (hR.1 x₀).choose), (hR.1 x₀).choose_spec⟩⟩
    let _ : CompactSpace R := isCompact_iff_compactSpace.mp hclosed.isCompact
    toGHSpace (CorrInterp R ⟨t, ⟨not_le.mp ht0, not_le.mp ht1⟩⟩)

/-- Equational unfolding of `corrGeodesic`. -/
theorem corrGeodesic_def {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (hclosed : IsClosed R) (t : ℝ) :
    corrGeodesic hR hclosed t =
      if ht0 : t ≤ 0 then toGHSpace X
      else if ht1 : 1 ≤ t then toGHSpace Y
      else
        let x₀ : X := Classical.arbitrary X
        let _ : Nonempty R := ⟨⟨(x₀, (hR.1 x₀).choose), (hR.1 x₀).choose_spec⟩⟩
        let _ : CompactSpace R := isCompact_iff_compactSpace.mp hclosed.isCompact
        toGHSpace (CorrInterp R ⟨t, ⟨not_le.mp ht0, not_le.mp ht1⟩⟩) := rfl

theorem corrGeodesic_of_nonpos {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (hclosed : IsClosed R) {t : ℝ} (ht : t ≤ 0) : corrGeodesic hR hclosed t = toGHSpace X := by
  rw [corrGeodesic_def]; split_ifs; rfl

@[simp, grind =] theorem corrGeodesic_zero {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (hclosed : IsClosed R) : corrGeodesic hR hclosed 0 = toGHSpace X :=
  corrGeodesic_of_nonpos hR hclosed le_rfl

theorem corrGeodesic_of_one_le {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (hclosed : IsClosed R) {t : ℝ} (ht : 1 ≤ t) : corrGeodesic hR hclosed t = toGHSpace Y := by
  rw [corrGeodesic_def]; split_ifs with h0
  · linarith
  · rfl

@[simp, grind =] theorem corrGeodesic_one {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (hclosed : IsClosed R) : corrGeodesic hR hclosed 1 = toGHSpace Y :=
  corrGeodesic_of_one_le hR hclosed le_rfl

theorem corrGeodesic_of_mem_Ioo {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (hclosed : IsClosed R) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    corrGeodesic hR hclosed t =
      (let x₀ : X := Classical.arbitrary X
      let _ : Nonempty R := ⟨⟨(x₀, (hR.1 x₀).choose), (hR.1 x₀).choose_spec⟩⟩
      let _ : CompactSpace R := isCompact_iff_compactSpace.mp hclosed.isCompact
      toGHSpace (CorrInterp R ⟨t, ht⟩)) := by
  rw [corrGeodesic_def]; split_ifs with h0 h1
  · linarith [ht.1]
  · linarith [ht.2]
  · rfl

/-- Upper distance bound along `corrGeodesic` for any closed correspondence
$R \subseteq X \times Y$: for $0 \le s \le t \le 1$,
$\mathrm{dist}(\gamma(s), \gamma(t)) \le (t - s) \cdot \frac{\mathrm{dis}(R)}{2}$. -/
theorem dist_corrGeodesic_le {R : Set (X × Y)} (hR : Metric.IsCorrespondence R)
    (hclosed : IsClosed R) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hst : s ≤ t) :
    dist (corrGeodesic hR hclosed s) (corrGeodesic hR hclosed t) ≤
      (t - s) * (Metric.distortion R / 2) := by
  let x₀ : X := Classical.arbitrary X
  let _ : Nonempty R := ⟨⟨(x₀, (hR.1 x₀).choose), (hR.1 x₀).choose_spec⟩⟩
  let _ : CompactSpace R := isCompact_iff_compactSpace.mp hclosed.isCompact
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [corrGeodesic_zero, corrGeodesic_one]
        simpa [ghDist] using ghDist_le_half_distortion hR
      · rw [corrGeodesic_zero, corrGeodesic_of_mem_Ioo hR hclosed ⟨ht0, ht1⟩, sub_zero]
        exact ghDist_left_corrInterp_le hR ⟨t, ⟨ht0, ht1⟩⟩
  · rcases lt_or_eq_of_le hs.2 with hs1 | rfl
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [corrGeodesic_of_mem_Ioo hR hclosed ⟨hs0, hs1⟩, corrGeodesic_one]
        exact ghDist_corrInterp_right_le hR ⟨s, ⟨hs0, hs1⟩⟩
      · have ht0 : 0 < t := hs0.trans_le hst
        rw [corrGeodesic_of_mem_Ioo hR hclosed ⟨hs0, hs1⟩,
          corrGeodesic_of_mem_Ioo hR hclosed ⟨ht0, ht1⟩]
        exact ghDist_corrInterp_corrInterp_le (s := ⟨s, ⟨hs0, hs1⟩⟩) (t := ⟨t, ⟨ht0, ht1⟩⟩) hst
    · obtain rfl : t = 1 := le_antisymm ht.2 hst
      simp

/-- For any closed optimal correspondence $R \subseteq X \times Y$ between nonempty compact metric
spaces `X` and `Y`, `corrGeodesic hopt.1 hclosed` is a geodesic segment in `GHSpace` from
`toGHSpace X` to `toGHSpace Y`. -/
theorem isGeodesicSegment_corrGeodesic {R : Set (X × Y)} (hclosed : IsClosed R)
    (hopt : IsOptimalCorrespondence R) :
    TauCeti.IsGeodesicSegment (corrGeodesic hopt.1 hclosed) (toGHSpace X) (toGHSpace Y) := by
  have hdis : Metric.distortion R / 2 = dist (toGHSpace X) (toGHSpace Y) := by
    have h := (isOptimalCorrespondence_iff_distortion.mp hopt).2
    rw [← ghDist]; linarith
  refine TauCeti.isGeodesicSegment_of_dist_le
    (corrGeodesic_zero hopt.1 hclosed) (corrGeodesic_one hopt.1 hclosed)
    fun s hs t ht hst ↦ ?_
  rw [← hdis]
  exact dist_corrGeodesic_le hopt.1 hclosed hs ht hst

/-- Exact affine distance formula along `corrGeodesic` for a closed optimal correspondence $R$:
$\mathrm{dist}(\gamma(s), \gamma(t)) = |s - t| \, d_{\mathrm{GH}}(X, Y)$ for all
$s, t \in [0, 1]$. -/
theorem dist_corrGeodesic_eq {R : Set (X × Y)} (hclosed : IsClosed R)
    (hopt : IsOptimalCorrespondence R) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (corrGeodesic hopt.1 hclosed s) (corrGeodesic hopt.1 hclosed t) =
      |s - t| * ghDist X Y :=
  (isGeodesicSegment_corrGeodesic hclosed hopt).dist_eq s hs t ht

/-- For a closed optimal correspondence $R$, `corrGeodesic hopt.1 hclosed` is a continuous curve
joining `toGHSpace X` and `toGHSpace Y` in `GHSpace`. -/
theorem isCurveJoining_corrGeodesic {R : Set (X × Y)} (hclosed : IsClosed R)
    (hopt : IsOptimalCorrespondence R) :
    TauCeti.IsCurveJoining (corrGeodesic hopt.1 hclosed) (toGHSpace X) (toGHSpace Y) :=
  (isGeodesicSegment_corrGeodesic hclosed hopt).isCurveJoining

/-- For a closed optimal correspondence $R$, the curve length of `corrGeodesic hopt.1 hclosed` over
$[0, 1]$ equals `ENNReal.ofReal (ghDist X Y)`. -/
theorem eVariationOn_corrGeodesic_eq {R : Set (X × Y)} (hclosed : IsClosed R)
    (hopt : IsOptimalCorrespondence R) :
    eVariationOn (corrGeodesic hopt.1 hclosed) (Set.Icc (0 : ℝ) 1) =
      ENNReal.ofReal (ghDist X Y) := by
  rw [(isGeodesicSegment_corrGeodesic hclosed hopt).eVariationOn_eq, edist_dist]; rfl

/-- The Gromov–Hausdorff space `GHSpace` of nonempty compact metric spaces is a geodesic space. -/
instance instIsGeodesicSpaceGHSpace : TauCeti.IsGeodesicSpace GHSpace where
  exists_isGeodesicSegment p q := by
    refine ⟨corrGeodesic (isCorrespondence_optimalCorrespondence p.Rep q.Rep)
      (isClosed_optimalCorrespondence p.Rep q.Rep), ?_⟩
    simpa only [p.toGHSpace_rep, q.toGHSpace_rep] using
      isGeodesicSegment_corrGeodesic (isClosed_optimalCorrespondence p.Rep q.Rep)
        (isOptimalCorrespondence_optimalCorrespondence p.Rep q.Rep)

end GeodesicCurve

end CorrInterpAndGeodesic

/-! ### Metric Scaling $\lambda X$, Homogeneity, Same-Space Scaling, and Unbounded Counterexample -/

section Scaling

/-- Metric rescaling $\lambda X$ of a pseudometric space `X` by $\lambda \in \mathbb{R}_{\ge 0}$,
defined via `SeparationQuotient (Metric.ScaledMetric r X)` so that $\lambda X$ is a genuine
`MetricSpace` isometric to `Metric.ScaledMetric r X` for $\lambda > 0$ and isometric to $\Delta_1$
for $\lambda = 0$ when `X` is nonempty. -/
abbrev ghScale (r : ℝ≥0) (X : Type u) [PseudoMetricSpace X] : Type u :=
  SeparationQuotient (Metric.ScaledMetric r X)

/-- `ghScale r X` is nonempty whenever `X` is nonempty. -/
instance instNonemptyGhScale {r : ℝ≥0} {X : Type u} [PseudoMetricSpace X] [Nonempty X] :
    Nonempty (ghScale r X) := ⟨SeparationQuotient.mk ⟨Classical.arbitrary X⟩⟩

/-- At $\lambda = 0$, `ghScale 0 X` is isometric to `PUnit` ($\Delta_1$) for nonempty `X`. -/
noncomputable def ghScaleZeroIsometryEquiv (X : Type u) [PseudoMetricSpace X] [Nonempty X] :
    ghScale 0 X ≃ᵢ PUnit.{u + 1} := Metric.separationQuotientScaledMetricZeroIsometryEquiv X

/-- For $\lambda > 0$, `ghScale r X` is isometric to `Metric.ScaledMetric r X` for any metric space
`X`. -/
noncomputable def ghScalePosIsometryEquiv {r : ℝ≥0} (hr : 0 < r) (X : Type u) [MetricSpace X] :
    ghScale r X ≃ᵢ Metric.ScaledMetric r X := by
  let _ : NeZero r := ⟨hr.ne'⟩
  exact Metric.separationQuotientScaledMetricIsometryEquiv r X

/-- Positive homogeneity of Gromov–Hausdorff distance: for any nonempty metric spaces `X` and `Y`
and any $\lambda > 0$,
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\lambda X, \lambda Y) =
\lambda \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y)$. -/
theorem correspondenceEGHDist_ghScale_of_pos {X : Type u} {Y : Type v} [MetricSpace X]
    [Nonempty X] [MetricSpace Y] [Nonempty Y] {r : ℝ≥0} (hr : 0 < r) :
    Metric.correspondenceEGHDist (ghScale r X) (ghScale r Y) =
      (r : ℝ≥0∞) * Metric.correspondenceEGHDist X Y := by
  rw [Metric.correspondenceEGHDist_isometryEquiv_left (ghScalePosIsometryEquiv hr X),
    Metric.correspondenceEGHDist_isometryEquiv_right (ghScalePosIsometryEquiv hr Y),
    Metric.correspondenceEGHDist_scaledMetric]

/-- Non-negative homogeneity of extended Gromov–Hausdorff distance under `ghScale`: for all
$\lambda \ge 0$ (using $0 \cdot \infty = 0$ at $\lambda = 0$, and without indeterminacy whenever
`X` and `Y` are bounded),
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\lambda X, \lambda Y) =
\lambda \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y)$. -/
theorem correspondenceEGHDist_ghScale {X : Type u} {Y : Type v} [PseudoMetricSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [Nonempty Y] (r : ℝ≥0) :
    Metric.correspondenceEGHDist (ghScale r X) (ghScale r Y) =
      (r : ℝ≥0∞) * Metric.correspondenceEGHDist X Y := by
  rw [Metric.correspondenceEGHDist_eq_of_zero_left
      (Metric.correspondenceEGHDist_separationQuotient _),
    Metric.correspondenceEGHDist_eq_of_zero_right
      (Metric.correspondenceEGHDist_separationQuotient _),
    Metric.correspondenceEGHDist_scaledMetric]

/-- Real non-negative homogeneity of Gromov–Hausdorff distance on nonempty bounded spaces: for all
$\lambda \ge 0$, both `correspondenceEGHDist (ghScale r X) (ghScale r Y)` and
`correspondenceEGHDist X Y` are finite and
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\lambda X, \lambda Y).\mathrm{toReal} =
\lambda \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(X, Y).\mathrm{toReal}$. -/
theorem toReal_correspondenceEGHDist_ghScale {X : Type u} {Y : Type v} [PseudoMetricSpace X]
    [Nonempty X] [BoundedSpace X] [PseudoMetricSpace Y] [Nonempty Y] [BoundedSpace Y] (r : ℝ≥0) :
    Metric.correspondenceEGHDist X Y < ⊤ ∧
      (Metric.correspondenceEGHDist (ghScale r X) (ghScale r Y)).toReal =
        (r : ℝ) * (Metric.correspondenceEGHDist X Y).toReal := by
  refine ⟨Metric.correspondenceEGHDist_le_max_punit.{u, v, 0, 0}.trans_lt
      (max_lt (Metric.correspondenceEGHDist_punit_lt_top_iff.{u, 0}.mpr ‹BoundedSpace X›)
        (Metric.correspondenceEGHDist_punit_lt_top_iff.{v, 0}.mpr ‹BoundedSpace Y›)), ?_⟩
  rw [correspondenceEGHDist_ghScale, ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Same-space scaling law in extended form: for any bounded pseudometric space `X` and
$\lambda_1, \lambda_2 \ge 0$,
$2 \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\lambda_1 X, \lambda_2 X) =
\mathrm{ENNReal.ofReal}(|\lambda_1 - \lambda_2| \, \mathrm{diam}(X))$. -/
theorem two_mul_correspondenceEGHDist_ghScale_self {X : Type u} [PseudoMetricSpace X]
    [BoundedSpace X] (r₁ r₂ : ℝ≥0) :
    2 * Metric.correspondenceEGHDist (ghScale r₁ X) (ghScale r₂ X) =
      ENNReal.ofReal (|(r₁ : ℝ) - (r₂ : ℝ)| * Metric.diam (Set.univ : Set X)) := by
  rw [Metric.correspondenceEGHDist_eq_of_zero_left
      (Metric.correspondenceEGHDist_separationQuotient _),
    Metric.correspondenceEGHDist_eq_of_zero_right
      (Metric.correspondenceEGHDist_separationQuotient _),
    Metric.correspondenceEGHDist_scaledMetric_self, ENNReal.ofReal_div_of_pos zero_lt_two,
    ENNReal.ofReal_ofNat, mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Same-space scaling law in real form: for any bounded pseudometric space `X` and
$\lambda_1, \lambda_2 \ge 0$,
$2 \, \mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\lambda_1 X, \lambda_2 X).\mathrm{toReal} =
|\lambda_1 - \lambda_2| \, \mathrm{diam}(X)$. -/
theorem two_mul_toReal_correspondenceEGHDist_ghScale_self {X : Type u} [PseudoMetricSpace X]
    [BoundedSpace X] (r₁ r₂ : ℝ≥0) :
    2 * (Metric.correspondenceEGHDist (ghScale r₁ X) (ghScale r₂ X)).toReal =
      |(r₁ : ℝ) - (r₂ : ℝ)| * Metric.diam (Set.univ : Set X) := by
  rw [Metric.correspondenceEGHDist_eq_of_zero_left
      (Metric.correspondenceEGHDist_separationQuotient _),
    Metric.correspondenceEGHDist_eq_of_zero_right
      (Metric.correspondenceEGHDist_separationQuotient _),
    Metric.correspondenceEGHDist_scaledMetric_self,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (abs_nonneg _) Metric.diam_nonneg) zero_le_two),
    mul_div_cancel₀ _ two_ne_zero]

/-- For any $\lambda > 0$, `Metric.ScaledMetric r ℝ` is isometric to $\mathbb{R}$ via
$x \mapsto \lambda x$. -/
noncomputable def scaledMetricRealIsometryEquiv {r : ℝ≥0} (hr : 0 < r) :
    Metric.ScaledMetric r ℝ ≃ᵢ ℝ where
  toFun x := (r : ℝ) * x.val
  invFun y := ⟨(r : ℝ)⁻¹ * y⟩
  left_inv x := Metric.ScaledMetric.ext <| by
    dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hr.ne'), one_mul]
  right_inv y := by
    dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hr.ne'), one_mul]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (NNReal.coe_pos.mpr hr), ← Real.dist_eq,
      Metric.ScaledMetric.dist_eq]

@[simp, grind =]
theorem scaledMetricRealIsometryEquiv_apply {r : ℝ≥0} (hr : 0 < r) (x : Metric.ScaledMetric r ℝ) :
    scaledMetricRealIsometryEquiv hr x = (r : ℝ) * x.val := rfl

/-- For any $\lambda > 0$, `ghScale r ℝ` is isometric to $\mathbb{R}$. -/
noncomputable def ghScaleRealIsometryEquiv {r : ℝ≥0} (hr : 0 < r) : ghScale r ℝ ≃ᵢ ℝ :=
  (ghScalePosIsometryEquiv hr ℝ).trans (scaledMetricRealIsometryEquiv hr)

/-- Unbounded counterexample to the same-space scaling formula: for any $\lambda_1, \lambda_2 > 0$,
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(\lambda_1 \mathbb{R}, \lambda_2 \mathbb{R}) = 0$ even
when $\lambda_1 \ne \lambda_2$ and $\mathrm{ediam}(\mathbb{R}) = \infty$. -/
theorem correspondenceEGHDist_ghScale_real {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Metric.correspondenceEGHDist (ghScale r₁ ℝ) (ghScale r₂ ℝ) = 0 := by
  rw [Metric.correspondenceEGHDist_isometryEquiv_left (ghScaleRealIsometryEquiv hr₁),
    Metric.correspondenceEGHDist_isometryEquiv_right (ghScaleRealIsometryEquiv hr₂),
    Metric.correspondenceEGHDist_self]

/-- In `GHLe #ℝ`, `toGHLe (ghScale r₁ ℝ) ...` and `toGHLe (ghScale r₂ ℝ) ...` coincide for all
$\lambda_1, \lambda_2 > 0$. -/
theorem toGHLe_ghScale_real_eq {r₁ r₂ : ℝ≥0} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    toGHLe (ghScale r₁ ℝ) (ghScaleRealIsometryEquiv hr₁).toEquiv.cardinal_eq.le =
      toGHLe (ghScale r₂ ℝ) (ghScaleRealIsometryEquiv hr₂).toEquiv.cardinal_eq.le :=
  toGHLe_eq_iff.mpr ⟨(ghScaleRealIsometryEquiv hr₁).trans (ghScaleRealIsometryEquiv hr₂).symm⟩

end Scaling


end

end Papers.arxiv_2203_02904
