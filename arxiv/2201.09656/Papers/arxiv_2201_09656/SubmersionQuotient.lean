module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations",
   arXiv:2201.09656 (v1), https://arxiv.org/abs/2201.09656. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Geometry.Manifold.GodementQuotient
public import Papers.arxiv_2201_09656.ChainFramework
public import Papers.arxiv_2201_09656.QuotientGeometry
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid

import PaperLib.Geometry.Manifold.SubmersionDescent
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Distribution.Kernel
import TauCeti.Geometry.Manifold.Distribution.Submersion
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Quotient Manifolds, Vertical Distributions, and Integral Submanifolds

This module formalizes the second half of Section 4 (*General results*) and the
vertical/horizontal splitting results of Appendix A of Alessandro Benfenati and Alessio Marta,
*A singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations*
(`arXiv:2201.09656v1`), under standard Lean axioms. Lemma 1 fiber-bundle triviality and the
punctured-disk non-triviality counterexample live in
`Papers.«arxiv-2201.09656».FiberBundleAppendix`.

## Main declarations

* `godement_criterion`, `godement_criterion_tangent`, `godement_closed_graph_essential`:
  Godement's quotient manifold criterion and sharpness of the closed-graph / Hausdorff hypothesis.
* `ManifoldChain.tailDescentMetricQuotient`: unconditional 1-Lipschitz continuous factorization
  of $\mathcal{N}_i$ through $M_i / {\sim_i}$.
* `ManifoldChain.hasQuotientManifoldStructure_metricQuotient_of_isSubmersion`,
  `ManifoldChain.metricQuotientHomeomorphTailImage_of_isSubmersion`,
  `ManifoldChain.metricQuotientHomeomorph_of_isSubmersion`,
  `ManifoldChain.metricQuotientDiffeomorphTailImage`,
  `ManifoldChain.metricQuotientDiffeomorph`,
  `ManifoldChain.tailDescent_diffeomorph_of_quotientManifold`: smooth quotient manifold structure,
  homeomorphism, diffeomorphism, and uniqueness for $M_i / {\sim_i}$ when $\mathcal{N}_i$ is a
  smooth submersion with preconnected fibers.
* `ManifoldChain.verticalSubspace`, `ManifoldChain.horizontalSubspace`,
  `ManifoldChain.isCompl_horizontalSubspace_verticalSubspace`,
  `ManifoldChain.isContMDiffDistribution_verticalSubspace_of_isSubmersion`,
  `ManifoldChain.isInvolutiveDistribution_verticalSubspace_of_isSubmersion`: vertical and
  horizontal tangent splittings, Bel'ko rank formulas, and smoothness/involutivity of
  $\mathcal{V}M_i$.
* `ManifoldChain.isEmbeddedSubmanifold_equivClass_of_isSubmersion`,
  `ManifoldChain.isPathConnected_equivClass_of_isSubmersion`,
  `ManifoldChain.isIntegralManifold_equivClass_of_isSubmersion`,
  `ManifoldChain.range_subset_equivClass_of_isIntegralManifold`: equivalence classes $[p]_i$ as
  path-connected embedded integral submanifolds of $\mathcal{V}M_i$.

## Source correspondence

* `\label{prop:godement}` (Proposition 5): `godement_criterion`, `godement_criterion_tangent`,
  `godement_closed_graph_essential`.
* `\label{prop:characterization_of_quotient}` (Proposition 6):
  `ManifoldChain.indistinguishableSetoid_eq_ker_of_isSubmersion`,
  `ManifoldChain.hasQuotientManifoldStructure_metricQuotient_of_isSubmersion`,
  `ManifoldChain.metricQuotient_isManifold`, `ManifoldChain.isSubmersion_metricQuotientMk`.
* `\label{prop:vertical_integrable}` (Lemma 1, distribution half):
  `ManifoldChain.verticalSubspace_eq_ker_mfderiv_of_submersion`,
  `ManifoldChain.isContMDiffDistribution_verticalSubspace_of_isSubmersion`,
  `ManifoldChain.isInvolutiveDistribution_verticalSubspace_of_isSubmersion`.
* `\label{prop:equivalence_characterization}` (Proposition 7):
  `ManifoldChain.equivClass_eq_preimage_of_isSubmersion`,
  `ManifoldChain.isEmbeddedSubmanifold_equivClass_of_isSubmersion`,
  `ManifoldChain.isPathConnected_equivClass_of_isSubmersion`,
  `ManifoldChain.isIntegralManifold_equivClass_of_isSubmersion`,
  `ManifoldChain.range_subset_equivClass_of_isIntegralManifold`.
* `\label{prop:N_tilde_smooth_bijective}` (Proposition 8):
  `ManifoldChain.tailDescentMetricQuotient`, `ManifoldChain.contMDiff_tailDescentMetricQuotient`,
  `ManifoldChain.contMDiff_tailDescent_of_quotientManifold`,
  `ManifoldChain.metricQuotientDiffeomorphTailImage`,
  `ManifoldChain.tailDescent_diffeomorph_of_quotientManifold`.
* `\label{prop:homeo}` (Proposition 9):
  `ManifoldChain.metricQuotientHomeomorphTailImage_of_isSubmersion`,
  `ManifoldChain.metricQuotientHomeomorph_of_isSubmersion`,
  `ManifoldChain.metricQuotientDiffeomorph`.
* `\label{appendix}` (Appendix A):
  `ManifoldChain.verticalSubspace`, `ManifoldChain.horizontalSubspace`,
  `ManifoldChain.isCompl_horizontalSubspace_verticalSubspace`,
  `ManifoldChain.finrank_verticalSubspace_eq_of_isSubmersion`,
  `ManifoldChain.finrank_horizontalSubspace_eq_of_isSubmersion`,
  `ManifoldChain.isContMDiffDistribution_verticalSubspace_of_isSubmersion`,
  `ManifoldChain.isInvolutiveDistribution_verticalSubspace_of_isSubmersion`,
  `ManifoldChain.isIntegralManifold_equivClass_of_isSubmersion`.
-/

public noncomputable section

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2201_09656

/-! ### Proposition 5: Godement's Criterion and Closed-Graph Sharpness -/

/-- **Godement's criterion** (Proposition 5) on Euclidean-modelled smooth manifolds: a quotient
$X / R$ admits a $q$-dimensional Hausdorff $C^\infty$ quotient manifold structure if and only if
the graph of $R$ satisfies `Manifold.SatisfiesGodementCriterion`. -/
theorem godement_criterion {m q : ℕ} {X : Type*} [TopologicalSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (eucModel m) ∞ X]
    (s : Setoid X) :
    Manifold.HasQuotientManifoldStructure (eucModel m) ∞ s q ↔
      Manifold.SatisfiesGodementCriterion (eucModel m) ∞ s q :=
  Manifold.hasQuotientManifoldStructure_iff_godement (by simp)

/-- Intrinsic tangent-space formulation of Godement's criterion on Euclidean-modelled manifolds:
$X / R$ is a $q$-dimensional Hausdorff $C^\infty$ quotient manifold iff $q \le m$, the graph
$R \subseteq X \times X$ is closed and a $(2m - q)$-dimensional embedded $C^\infty$ submanifold,
and $d(\mathrm{pr}_2)_p$ restricts to a surjection on $T_p R$ for every $p \in R$. -/
theorem godement_criterion_tangent {m q : ℕ} {X : Type*} [TopologicalSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (eucModel m) ∞ X]
    (s : Setoid X) :
    Manifold.HasQuotientManifoldStructure (eucModel m) ∞ s q ↔
      q ≤ m ∧ IsClosed (Manifold.setoidGraph s) ∧
        Manifold.IsEmbeddedSubmanifold ((eucModel m).prod (eucModel m)) ∞ (2 * m - q)
          (Manifold.setoidGraph s) ∧
        ∀ p ∈ Manifold.setoidGraph s,
          (Manifold.submanifoldTangentSubspace ((eucModel m).prod (eucModel m))
            (Manifold.setoidGraph s) p).map
            (mfderiv ((eucModel m).prod (eucModel m)) (eucModel m) Prod.snd p).toLinearMap =
              ⊤ :=
  Manifold.hasQuotientManifoldStructure_euclidean_iff_godement

/-- Sharpness of the closed-graph / Hausdorff hypothesis in Godement's criterion: the branching
line quotient `Manifold.nonHausdorffQuotientSetoid` has an embedded $1$-dimensional $C^\infty$
graph whose second projection is a $C^\infty$ submersion, yet its graph is not closed, the
quotient fails to be Hausdorff, and no quotient manifold structure of any dimension exists. -/
theorem godement_closed_graph_essential :
    Manifold.IsEmbeddedSubmanifold (𝓘(ℝ).prod 𝓘(ℝ)) ∞ 1
      (Manifold.setoidGraph Manifold.nonHausdorffQuotientSetoid) ∧
    (∃ C : ChartedSpace (Fin 1 → ℝ) (Manifold.setoidGraph Manifold.nonHausdorffQuotientSetoid),
      let _ := C
      IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ (Manifold.setoidGraph Manifold.nonHausdorffQuotientSetoid) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
        (Subtype.val : Manifold.setoidGraph Manifold.nonHausdorffQuotientSetoid →
          Manifold.nonHausdorffQuotientDomain × Manifold.nonHausdorffQuotientDomain) ∧
      Manifold.IsSubmersion 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) ∞
        (fun p : Manifold.setoidGraph Manifold.nonHausdorffQuotientSetoid ↦ p.1.2)) ∧
    ¬ IsClosed (Manifold.setoidGraph Manifold.nonHausdorffQuotientSetoid) ∧
    ¬ T2Space (Quotient Manifold.nonHausdorffQuotientSetoid) ∧
    ∀ q : ℕ, ¬ Manifold.HasQuotientManifoldStructure 𝓘(ℝ) ∞
      Manifold.nonHausdorffQuotientSetoid q :=
  ⟨Manifold.isEmbeddedSubmanifold_setoidGraph_nonHausdorffQuotientSetoid,
   Manifold.isSubmersion_snd_setoidGraph_nonHausdorffQuotientSetoid,
   Manifold.not_isClosed_setoidGraph_nonHausdorffQuotientSetoid,
   Manifold.not_t2Space_quotient_nonHausdorffQuotientSetoid,
   Manifold.not_hasQuotientManifoldStructure_nonHausdorffQuotientSetoid⟩

namespace ManifoldChain

variable {n : ℕ} (C : ManifoldChain n)

/-! ### Unconditional Factorization of Tail Maps Through the Metric Quotient -/

/-- Canonical factorization $\widetilde{\mathcal{N}}_i : M_i / {\sim_i} \to M_n$ of the tail map
$\mathcal{N}_i$ through the metric quotient $M_i / {\sim_i}$. -/
def tailDescentMetricQuotient (i : Fin (n + 1)) :
    C.MetricQuotient i → C.manifold (Fin.last n) :=
  fun q ↦ C.tailMap i (C.surjective_metricQuotientMk i q).choose

theorem tailDescentMetricQuotient_def (i : Fin (n + 1)) :
    C.tailDescentMetricQuotient i =
      fun q ↦ C.tailMap i (C.surjective_metricQuotientMk i q).choose := by
  rfl

@[simp]
theorem tailDescentMetricQuotient_mk (i : Fin (n + 1)) (x : C.manifold i) :
    C.tailDescentMetricQuotient i (C.metricQuotientMk i x) = C.tailMap i x := by
  rw [tailDescentMetricQuotient_def]
  have hx : C.metricQuotientMk i (C.surjective_metricQuotientMk i (C.metricQuotientMk i x)).choose =
      C.metricQuotientMk i x :=
    (C.surjective_metricQuotientMk i (C.metricQuotientMk i x)).choose_spec
  exact C.tailMap_eq_of_indistinguishable i ((C.metricQuotientMk_eq_iff i _ x).mp hx)

theorem tailDescentMetricQuotient_unique (i : Fin (n + 1))
    {f : C.MetricQuotient i → C.manifold (Fin.last n)}
    (hf : ∀ x : C.manifold i, f (C.metricQuotientMk i x) = C.tailMap i x) :
    f = C.tailDescentMetricQuotient i := by
  ext q; obtain ⟨x, rfl⟩ := C.surjective_metricQuotientMk i q
  rw [hf x, C.tailDescentMetricQuotient_mk i x]

/-- $\widetilde{\mathcal{N}}_i : M_i / {\sim_i} \to (M_n, \delta_n)$ is $1$-Lipschitz. -/
theorem pseudoDist_tailDescentMetricQuotient_le (i : Fin (n + 1))
    (q₁ q₂ : C.MetricQuotient i) :
    C.pseudoDist (Fin.last n) (C.tailDescentMetricQuotient i q₁)
        (C.tailDescentMetricQuotient i q₂) ≤ dist q₁ q₂ := by
  obtain ⟨x₁, rfl⟩ := C.surjective_metricQuotientMk i q₁
  obtain ⟨x₂, rfl⟩ := C.surjective_metricQuotientMk i q₂
  rw [C.tailDescentMetricQuotient_mk, C.tailDescentMetricQuotient_mk, C.dist_metricQuotientMk]
  exact C.le_pseudoDist_tailMap i x₁ x₂

/-- Unconditional continuity of $\widetilde{\mathcal{N}}_i : M_i / {\sim_i} \to M_n$. -/
theorem continuous_tailDescentMetricQuotient (i : Fin (n + 1)) :
    Continuous (C.tailDescentMetricQuotient i) := by
  let _ : RiemannianBundle (fun x : C.manifold (Fin.last n) ↦
      TangentSpace (eucModel (C.dim (Fin.last n))) x) := ⟨C.outputMetric.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (C.dim (Fin.last n))))
      (fun x : C.manifold (Fin.last n) ↦
        TangentSpace (eucModel (C.dim (Fin.last n))) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := eucModel (C.dim (Fin.last n))) (n := ∞)
  let _ : MetricSpace (C.manifold (Fin.last n)) :=
    TauCeti.MetricSpace.ofRiemannianMetric (eucModel (C.dim (Fin.last n)))
      (C.manifold (Fin.last n))
  refine LipschitzWith.continuous (K := 1) fun q₁ q₂ ↦ ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg,
    TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist
      (I := eucModel (C.dim (Fin.last n))),
    ← Manifold.SingularRiemannianMetric.pseudoDist_ofRiemannianMetric_eq_toReal_riemannianEDist
      C.outputMetric]
  simpa only [pseudoDist_def, pullbackMetric_last, outputSingularMetric_def] using
    C.pseudoDist_tailDescentMetricQuotient_le i q₁ q₂

/-- The image of $\widetilde{\mathcal{N}}_i$ coincides with $\mathcal{N}_i(M_i)$. -/
theorem range_tailDescentMetricQuotient (i : Fin (n + 1)) :
    Set.range (C.tailDescentMetricQuotient i) = Set.range (C.tailMap i) := by
  ext y
  refine ⟨?_, fun ⟨x, hx⟩ ↦
    ⟨C.metricQuotientMk i x, (C.tailDescentMetricQuotient_mk i x).trans hx⟩⟩
  rintro ⟨q, rfl⟩
  obtain ⟨x, rfl⟩ := C.surjective_metricQuotientMk i q
  exact ⟨x, (C.tailDescentMetricQuotient_mk i x).symm⟩

/-! ### Propositions 6, 8, and 9: Quotient Manifold, Smooth Descent, and Homeomorphism -/

/-- Under a submersion $\mathcal{N}_i$ with preconnected fibers, $\sim_i$ agrees with the
fiber equivalence setoid $\mathrm{ker}(\mathcal{N}_i)$. -/
theorem indistinguishableSetoid_eq_ker_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    C.indistinguishableSetoid i = Setoid.ker (C.tailMap i) := by
  ext x y
  rw [C.indistinguishableSetoid_rel,
    C.indistinguishable_iff_tailMap_eq_of_isSubmersion i hsub hconn]
  rfl

/-- Canonical equivalence between the setoid quotient $M_i / {\sim_i}$ and the metric quotient
`C.MetricQuotient i`. -/
def quotientEquivMetricQuotient (i : Fin (n + 1)) :
    Quotient (C.indistinguishableSetoid i) ≃ C.MetricQuotient i where
  toFun := Quotient.lift (C.metricQuotientMk i) fun _ _ h ↦
    (C.metricQuotientMk_eq_iff i _ _).mpr ((C.indistinguishableSetoid_rel i _ _).mp h)
  invFun q := Quotient.mk (C.indistinguishableSetoid i)
    (C.surjective_metricQuotientMk i q).choose
  left_inv q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    apply Quotient.sound
    change C.indistinguishableSetoid i _ x
    rw [C.indistinguishableSetoid_rel, ← C.metricQuotientMk_eq_iff]
    exact (C.surjective_metricQuotientMk i (C.metricQuotientMk i x)).choose_spec
  right_inv q := (C.surjective_metricQuotientMk i q).choose_spec

@[simp]
theorem quotientEquivMetricQuotient_mk (i : Fin (n + 1)) (x : C.manifold i) :
    C.quotientEquivMetricQuotient i (Quotient.mk (C.indistinguishableSetoid i) x) =
      C.metricQuotientMk i x := by
  rfl

/-- Under a submersion $\mathcal{N}_i$ with preconnected fibers, `C.indistinguishableSetoid i`
admits a $C^\infty$ Hausdorff quotient manifold structure of dimension $\dim M_n$. -/
theorem hasQuotientManifoldStructure_metricQuotient_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    Manifold.HasQuotientManifoldStructure (eucModel (C.dim i)) ∞
      (C.indistinguishableSetoid i) (C.dim (Fin.last n)) := by
  have : Nonempty (C.manifold i) := C.nonempty i
  rw [C.indistinguishableSetoid_eq_ker_of_isSubmersion i hsub hconn]
  exact Manifold.hasQuotientManifoldStructure_ker_of_isSubmersion (by simp) hsub
    (finrank_euclideanSpace_fin)

/-- The image $\mathcal{N}_i(M_i)$ of a submersion tail map is open in $M_n$. -/
theorem isOpen_range_tailMap_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i)) :
    IsOpen (Set.range (C.tailMap i)) := by
  simpa only [Set.image_univ] using (isOpenMap_of_isSubmersion_eucModel hsub) Set.univ isOpen_univ

/-- The open submanifold $\mathcal{N}_i(M_i) \subseteq M_n$ for a submersion tail map. -/
def tailImageOpen (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i)) :
    TopologicalSpace.Opens (C.manifold (Fin.last n)) :=
  ⟨Set.range (C.tailMap i), C.isOpen_range_tailMap_of_isSubmersion i hsub⟩

@[simp]
theorem mem_tailImageOpen_iff (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (a : C.manifold (Fin.last n)) :
    a ∈ C.tailImageOpen i hsub ↔ a ∈ Set.range (C.tailMap i) := by
  rfl

/-- For a submersion tail map $\mathcal{N}_i$, $\widetilde{\mathcal{N}}_i : M_i / {\sim_i} \to
M_n$ is an open map. -/
theorem tailDescentMetricQuotient_isOpenMap_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i)) :
    IsOpenMap (C.tailDescentMetricQuotient i) := by
  intro U hU
  have hpre : IsOpen (C.metricQuotientMk i ⁻¹' U) :=
    hU.preimage (C.continuous_metricQuotientMk i)
  have himg : C.tailDescentMetricQuotient i '' U =
      C.tailMap i '' (C.metricQuotientMk i ⁻¹' U) := by
    ext y; constructor
    · rintro ⟨q, hqU, rfl⟩; obtain ⟨x, rfl⟩ := C.surjective_metricQuotientMk i q
      exact ⟨x, hqU, (C.tailDescentMetricQuotient_mk i x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨C.metricQuotientMk i x, hx, C.tailDescentMetricQuotient_mk i x⟩
  rw [himg]
  exact isOpenMap_of_isSubmersion_eucModel hsub _ hpre

/-- **Proposition 9 (open-image homeomorphism)**: when $\mathcal{N}_i$ is a smooth submersion
with preconnected fibers, $\widetilde{\mathcal{N}}_i$ induces a homeomorphism
$M_i / {\sim_i} \simeq_t \mathcal{N}_i(M_i)$. -/
def metricQuotientHomeomorphTailImage_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    C.MetricQuotient i ≃ₜ C.tailImageOpen i hsub :=
  let toFun : C.MetricQuotient i → C.tailImageOpen i hsub := fun q ↦
    ⟨C.tailDescentMetricQuotient i q, by
      rw [mem_tailImageOpen_iff, ← C.range_tailDescentMetricQuotient i]; exact ⟨q, rfl⟩⟩
  have hinj : Injective toFun := fun q₁ q₂ hq ↦ by
    obtain ⟨x₁, rfl⟩ := C.surjective_metricQuotientMk i q₁
    obtain ⟨x₂, rfl⟩ := C.surjective_metricQuotientMk i q₂
    have htail : C.tailMap i x₁ = C.tailMap i x₂ := by
      simpa only [toFun, Subtype.ext_iff, tailDescentMetricQuotient_mk] using hq
    exact (C.metricQuotientMk_eq_iff i x₁ x₂).mpr
      ((C.indistinguishable_iff_tailMap_eq_of_isSubmersion i hsub hconn x₁ x₂).mpr htail)
  have hsurj : Surjective toFun := fun ⟨y, x, hx⟩ ↦
    ⟨C.metricQuotientMk i x, Subtype.ext (by simp [toFun, hx])⟩
  have hopen : IsOpenMap toFun := fun U hU ↦ by
    have himg : toFun '' U = Subtype.val ⁻¹' (C.tailDescentMetricQuotient i '' U) := by
      ext ⟨y, hy⟩
      exact ⟨fun ⟨q, hqU, hqy⟩ ↦ ⟨q, hqU, congrArg Subtype.val hqy⟩,
        fun ⟨q, hqU, hqy⟩ ↦ ⟨q, hqU, Subtype.ext hqy⟩⟩
    rw [himg]
    exact (C.tailDescentMetricQuotient_isOpenMap_of_isSubmersion i hsub U hU).preimage
      continuous_subtype_val
  let e : C.MetricQuotient i ≃ C.tailImageOpen i hsub := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  { e with
    continuous_toFun := continuous_induced_rng.mpr (C.continuous_tailDescentMetricQuotient i)
    continuous_invFun := continuous_def.mpr fun U hU ↦ by
      change IsOpen (e.symm ⁻¹' U)
      rw [← Equiv.image_eq_preimage_symm]
      exact hopen U hU }

@[simp]
theorem metricQuotientHomeomorphTailImage_of_isSubmersion_apply_coe (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (q : C.MetricQuotient i) :
    (C.metricQuotientHomeomorphTailImage_of_isSubmersion i hsub hconn q :
      C.manifold (Fin.last n)) = C.tailDescentMetricQuotient i q := by
  rfl

/-- **Proposition 9**: when $\mathcal{N}_i : M_i \to M_n$ is a surjective smooth submersion
with preconnected fibers, $\widetilde{\mathcal{N}}_i : M_i / {\sim_i} \to M_n$ is a
homeomorphism. -/
def metricQuotientHomeomorph_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (hsurj : Surjective (C.tailMap i)) :
    C.MetricQuotient i ≃ₜ C.manifold (Fin.last n) :=
  (C.metricQuotientHomeomorphTailImage_of_isSubmersion i hsub hconn).trans
    { toFun := Subtype.val
      invFun y := ⟨y, hsurj y⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_induced_rng.mpr continuous_id }

@[simp]
theorem metricQuotientHomeomorph_of_isSubmersion_apply (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (hsurj : Surjective (C.tailMap i)) (q : C.MetricQuotient i) :
    C.metricQuotientHomeomorph_of_isSubmersion i hsub hconn hsurj q =
      C.tailDescentMetricQuotient i q := by
  rfl

private def tailMapToImage (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (x : C.manifold i) : C.tailImageOpen i hsub :=
  ⟨C.tailMap i x, ⟨x, rfl⟩⟩

private theorem isSubmersion_tailMapToImage (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i)) :
    Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMapToImage i hsub) := by
  have hcont : ContMDiff (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMapToImage i hsub) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff (C.tailImageOpen i hsub) _).mp (C.contMDiff_tailMap i)
  have hval : ContMDiff (eucModel (C.dim (Fin.last n))) (eucModel (C.dim (Fin.last n))) ∞
      (Subtype.val : C.tailImageOpen i hsub → C.manifold (Fin.last n)) := contMDiff_subtype_val
  rw [isSubmersion_eucModel_iff_surjective_mfderiv hcont]
  intro x
  have hinj : Injective (mfderiv (eucModel (C.dim (Fin.last n)))
      (eucModel (C.dim (Fin.last n))) (Subtype.val : C.tailImageOpen i hsub →
        C.manifold (Fin.last n)) (C.tailMapToImage i hsub x)) :=
    (Manifold.IsImmersion.of_opens (n := ∞) (C.tailImageOpen i hsub)).mfderiv_injective
      (by simp) _
  have hcomp : Function.Surjective
      ((mfderiv (eucModel (C.dim (Fin.last n))) (eucModel (C.dim (Fin.last n)))
        (Subtype.val : C.tailImageOpen i hsub → C.manifold (Fin.last n))
        (C.tailMapToImage i hsub x)).comp
        (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n)))
          (C.tailMapToImage i hsub) x)) := by
    rw [← mfderiv_comp x ((hval _).mdifferentiableAt (by simp))
      ((hcont x).mdifferentiableAt (by simp))]
    exact hsub.surjective_mfderiv (by simp) x
  intro u
  obtain ⟨v, hv⟩ := hcomp (mfderiv (eucModel (C.dim (Fin.last n)))
    (eucModel (C.dim (Fin.last n))) (Subtype.val : C.tailImageOpen i hsub →
      C.manifold (Fin.last n)) (C.tailMapToImage i hsub x) u)
  exact ⟨v, hinj hv⟩

private theorem surjective_tailMapToImage (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i)) :
    Surjective (C.tailMapToImage i hsub) := fun ⟨_, x, hx⟩ ↦
  ⟨x, Subtype.ext hx⟩

/-- Smooth $C^\infty$ charted-space structure on `C.MetricQuotient i` pulled back from the open
submanifold $\mathcal{N}_i(M_i) \subseteq M_n$ (Proposition 6). -/
@[instance_reducible]
def metricQuotientChartedSpace (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    ChartedSpace (EuclideanSpace ℝ (Fin (C.dim (Fin.last n)))) (C.MetricQuotient i) :=
  (C.metricQuotientHomeomorphTailImage_of_isSubmersion i hsub hconn).pullbackChartedSpace

/-- Under a submersion $\mathcal{N}_i$ with preconnected fibers, $M_i / {\sim_i}$ equipped with
`metricQuotientChartedSpace` is a $C^\infty$ manifold of dimension $\dim M_n$ (Proposition 6). -/
theorem metricQuotient_isManifold (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    let _ := C.metricQuotientChartedSpace i hsub hconn
    IsManifold (eucModel (C.dim (Fin.last n))) ∞ (C.MetricQuotient i) :=
  (C.metricQuotientHomeomorphTailImage_of_isSubmersion i hsub hconn).pullback_isManifold
    (eucModel (C.dim (Fin.last n))) ∞

/-- **Proposition 8 (pulled-back diffeomorphism)**: $M_i / {\sim_i}$ is $C^\infty$ diffeomorphic
to the open submanifold $\mathcal{N}_i(M_i) \subseteq M_n$ via $\widetilde{\mathcal{N}}_i$. -/
def metricQuotientDiffeomorphTailImage (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    let _ := C.metricQuotientChartedSpace i hsub hconn
    C.MetricQuotient i ≃ₘ^∞⟮eucModel (C.dim (Fin.last n)), eucModel (C.dim (Fin.last n))⟯
      C.tailImageOpen i hsub :=
  (C.metricQuotientHomeomorphTailImage_of_isSubmersion i hsub hconn).pullbackDiffeomorph
    (eucModel (C.dim (Fin.last n))) ∞

@[simp]
theorem metricQuotientDiffeomorphTailImage_apply_coe (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (q : C.MetricQuotient i) :
    ((C.metricQuotientDiffeomorphTailImage i hsub hconn q : C.tailImageOpen i hsub) :
      C.manifold (Fin.last n)) = C.tailDescentMetricQuotient i q := by
  rw [metricQuotientDiffeomorphTailImage, Homeomorph.coe_pullbackDiffeomorph]
  exact C.metricQuotientHomeomorphTailImage_of_isSubmersion_apply_coe i hsub hconn q

/-- **Proposition 8**: when $\mathcal{N}_i$ is surjective, $M_i / {\sim_i}$ is $C^\infty$
diffeomorphic to $M_n$ via $\widetilde{\mathcal{N}}_i$. -/
def metricQuotientDiffeomorph (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (hsurj : Surjective (C.tailMap i)) :
    let _ := C.metricQuotientChartedSpace i hsub hconn
    C.MetricQuotient i ≃ₘ^∞⟮eucModel (C.dim (Fin.last n)), eucModel (C.dim (Fin.last n))⟯
      C.manifold (Fin.last n) :=
  let _ := C.metricQuotientChartedSpace i hsub hconn
  (C.metricQuotientDiffeomorphTailImage i hsub hconn).trans
    (Diffeomorph.ofTop (I := eucModel (C.dim (Fin.last n))) (n := ∞) (C.tailImageOpen i hsub)
      (SetLike.coe_injective (Set.range_eq_univ.mpr hsurj)))

@[simp]
theorem metricQuotientDiffeomorph_apply (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (hsurj : Surjective (C.tailMap i)) (q : C.MetricQuotient i) :
    C.metricQuotientDiffeomorph i hsub hconn hsurj q = C.tailDescentMetricQuotient i q := by
  let _ := C.metricQuotientChartedSpace i hsub hconn
  dsimp only [metricQuotientDiffeomorph]
  rw [Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.ofTop_apply, C.metricQuotientDiffeomorphTailImage_apply_coe i hsub hconn q]

/-- Under `metricQuotientChartedSpace`, the quotient projection $\pi_i : M_i \to M_i / {\sim_i}$
is a surjective $C^\infty$ submersion. -/
theorem isSubmersion_metricQuotientMk (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    let _ := C.metricQuotientChartedSpace i hsub hconn
    Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.metricQuotientMk i) := by
  let _ := C.metricQuotientChartedSpace i hsub hconn
  let _ := C.metricQuotient_isManifold i hsub hconn
  let ψ := C.metricQuotientDiffeomorphTailImage i hsub hconn
  have heq : C.metricQuotientMk i = ψ.symm ∘ C.tailMapToImage i hsub := by
    ext x
    apply ψ.toEquiv.injective
    change ψ (C.metricQuotientMk i x) = ψ (ψ.symm (C.tailMapToImage i hsub x))
    rw [ψ.apply_symm_apply]
    apply Subtype.ext
    change (ψ (C.metricQuotientMk i x) : C.manifold (Fin.last n)) = C.tailMap i x
    rw [C.metricQuotientDiffeomorphTailImage_apply_coe i hsub hconn,
      C.tailDescentMetricQuotient_mk]
  have hsub_to := C.isSubmersion_tailMapToImage i hsub
  have hψs : ContMDiff (eucModel (C.dim (Fin.last n))) (eucModel (C.dim (Fin.last n))) ∞
      ψ.symm := ψ.symm.contMDiff
  rw [heq, isSubmersion_eucModel_iff_surjective_mfderiv (hψs.comp hsub_to.contMDiff)]
  intro x
  rw [mfderiv_comp x ((hψs _).mdifferentiableAt (by simp))
    ((hsub_to.contMDiff x).mdifferentiableAt (by simp))]
  exact (ψ.symm.isInvertible_mfderiv (by simp)).surjective.comp
    (hsub_to.surjective_mfderiv (by simp) x)

/-- Smoothness of $\widetilde{\mathcal{N}}_i : M_i / {\sim_i} \to M_n$ under
`metricQuotientChartedSpace`. -/
theorem contMDiff_tailDescentMetricQuotient (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    let _ := C.metricQuotientChartedSpace i hsub hconn
    ContMDiff (eucModel (C.dim (Fin.last n))) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailDescentMetricQuotient i) := by
  let _ := C.metricQuotientChartedSpace i hsub hconn
  have heq : C.tailDescentMetricQuotient i =
      Subtype.val ∘ C.metricQuotientDiffeomorphTailImage i hsub hconn :=
    funext fun q ↦ (C.metricQuotientDiffeomorphTailImage_apply_coe i hsub hconn q).symm
  rw [heq]
  exact contMDiff_subtype_val.comp (C.metricQuotientDiffeomorphTailImage i hsub hconn).contMDiff

/-- **Proposition 8 (general smooth descent)**: for ANY quotient manifold structure on
$M_i / {\sim_i}$ making $\pi_i$ a $C^\infty$ submersion, $\widetilde{\mathcal{N}}_i$ is
$C^\infty$. -/
theorem contMDiff_tailDescent_of_quotientManifold (i : Fin (n + 1)) {q : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin q)) (C.MetricQuotient i)]
    (hπ : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel q) ∞ (C.metricQuotientMk i)) :
    ContMDiff (eucModel q) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailDescentMetricQuotient i) := by
  rw [hπ.contMDiff_iff_comp (C.surjective_metricQuotientMk i) le_rfl]
  have heq : C.tailDescentMetricQuotient i ∘ C.metricQuotientMk i = C.tailMap i :=
    funext (C.tailDescentMetricQuotient_mk i)
  rw [heq]
  exact C.contMDiff_tailMap i

/-- **Uniqueness of the quotient manifold structure**: for ANY quotient manifold structure on
$M_i / {\sim_i}$ making $\pi_i$ a $C^\infty$ submersion, $\widetilde{\mathcal{N}}_i$ restricts
to a $C^\infty$ diffeomorphism $M_i / {\sim_i} \simeq \mathcal{N}_i(M_i)$. -/
theorem tailDescent_diffeomorph_of_quotientManifold (i : Fin (n + 1)) {q : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin q)) (C.MetricQuotient i)]
    (hπ : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel q) ∞ (C.metricQuotientMk i))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a})) :
    ∃ e : C.MetricQuotient i ≃ₘ^∞⟮eucModel q, eucModel (C.dim (Fin.last n))⟯
        C.tailImageOpen i hsub,
      ∀ r : C.MetricQuotient i, (e r : C.manifold (Fin.last n)) = C.tailDescentMetricQuotient i r :=
  by
  have hfib : ∀ x y : C.manifold i,
      C.metricQuotientMk i x = C.metricQuotientMk i y ↔
        C.tailMapToImage i hsub x = C.tailMapToImage i hsub y := fun x y ↦ by
    rw [C.metricQuotientMk_eq_iff, C.indistinguishable_iff_tailMap_eq_of_isSubmersion i hsub hconn]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  let e := hπ.quotientDiffeomorph (C.surjective_metricQuotientMk i)
    (C.isSubmersion_tailMapToImage i hsub) (C.surjective_tailMapToImage i hsub) hfib
  refine ⟨e, fun r ↦ ?_⟩
  obtain ⟨x, rfl⟩ := C.surjective_metricQuotientMk i r
  rw [Manifold.IsSubmersion.quotientDiffeomorph_apply, C.tailDescentMetricQuotient_mk]
  rfl

/-! ### Appendix A: Vertical and Horizontal Distributions and Bel'ko Splitting -/

/-- The vertical subspace $\mathcal{V}_p M_i = \ker g^{(i)}_p \subseteq T_p M_i$ (Appendix A). -/
def verticalSubspace (i : Fin (n + 1)) (p : C.manifold i) :
    Submodule ℝ (TangentSpace (eucModel (C.dim i)) p) :=
  (C.pullbackMetric i).nullSubspace p

theorem verticalSubspace_def (i : Fin (n + 1)) (p : C.manifold i) :
    C.verticalSubspace i p = (C.pullbackMetric i).nullSubspace p := by
  rfl

@[simp]
theorem mem_verticalSubspace_iff (i : Fin (n + 1)) (p : C.manifold i)
    (v : TangentSpace (eucModel (C.dim i)) p) :
    v ∈ C.verticalSubspace i p ↔ (C.pullbackMetric i).form p v v = 0 := by
  rw [verticalSubspace_def, Manifold.SingularRiemannianMetric.mem_nullSubspace_iff]

/-- $\mathcal{V}_p M_i = \ker d(\mathcal{N}_i)_p$ at every $p \in M_i$. -/
theorem verticalSubspace_eq_ker_mfderiv (i : Fin (n + 1)) (p : C.manifold i) :
    C.verticalSubspace i p =
      LinearMap.ker (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n)))
        (C.tailMap i) p).toLinearMap := by
  ext v
  rw [mem_verticalSubspace_iff, ← (C.pullbackMetric i).mem_nullSubspace_iff,
    C.mem_nullSubspace_pullbackMetric_iff]
  rfl

/-- Lemma 1 differential identity: for any $C^\infty$ submersion `piMap : M_i → Q` having the
same fibers as $\mathcal{N}_i$ (e.g. $\pi_i : M_i \to M_i / {\sim_i}$),
$\mathcal{V}_p M_i = \ker d(\mathrm{piMap})_p$. -/
theorem verticalSubspace_eq_ker_mfderiv_of_submersion (i : Fin (n + 1)) {q : ℕ}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin q)) Q]
    {piMap : C.manifold i → Q}
    (hpi : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel q) ∞ piMap)
    (hsurjpi : Surjective piMap)
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hfib : ∀ x y : C.manifold i, piMap x = piMap y ↔ C.tailMap i x = C.tailMap i y)
    (p : C.manifold i) :
    C.verticalSubspace i p =
      LinearMap.ker (mfderiv (eucModel (C.dim i)) (eucModel q) piMap p).toLinearMap := by
  have hfib' : ∀ x y : C.manifold i,
      piMap x = piMap y ↔ C.tailMapToImage i hsub x = C.tailMapToImage i hsub y := fun x y ↦
    (hfib x y).trans ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  let e := hpi.quotientDiffeomorph hsurjpi (C.isSubmersion_tailMapToImage i hsub)
    (C.surjective_tailMapToImage i hsub) hfib'
  have heq : C.tailMap i = (Subtype.val : C.tailImageOpen i hsub → C.manifold (Fin.last n)) ∘
      (e ∘ piMap) := by
    ext x
    change C.tailMap i x = (e (piMap x) : C.manifold (Fin.last n))
    rw [Manifold.IsSubmersion.quotientDiffeomorph_apply]
    rfl
  have hval : ContMDiff (eucModel (C.dim (Fin.last n))) (eucModel (C.dim (Fin.last n))) ∞
      (Subtype.val : C.tailImageOpen i hsub → C.manifold (Fin.last n)) := contMDiff_subtype_val
  have he : ContMDiff (eucModel q) (eucModel (C.dim (Fin.last n))) ∞ e := e.contMDiff
  have hpi' : ContMDiff (eucModel (C.dim i)) (eucModel q) ∞ piMap := hpi.contMDiff
  have h_val_inj : Injective (mfderiv (eucModel (C.dim (Fin.last n)))
      (eucModel (C.dim (Fin.last n)))
      (Subtype.val : C.tailImageOpen i hsub → C.manifold (Fin.last n)) (e (piMap p))) :=
    (Manifold.IsImmersion.of_opens (n := ∞) (C.tailImageOpen i hsub)).mfderiv_injective
      (by simp) _
  have h_e_inj : Injective (mfderiv (eucModel q) (eucModel (C.dim (Fin.last n))) e (piMap p)) :=
    (e.isInvertible_mfderiv (by simp)).injective
  rw [C.verticalSubspace_eq_ker_mfderiv, heq]
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [mfderiv_comp (I := eucModel (C.dim i)) (I' := eucModel (C.dim (Fin.last n)))
    (I'' := eucModel (C.dim (Fin.last n))) p ((hval _).mdifferentiableAt (by simp))
    (((he.comp hpi') p).mdifferentiableAt (by simp)),
    mfderiv_comp p ((he (piMap p)).mdifferentiableAt (by simp))
      ((hpi' p).mdifferentiableAt (by simp))]
  simp only [ContinuousLinearMap.coe_comp, comp_apply]
  refine ⟨fun hv ↦ h_e_inj (h_val_inj (by simpa only [map_zero] using hv)),
    fun hv ↦ by simp only [hv, map_zero]⟩

/-- The horizontal subspace $\mathcal{H}_p M_i = (\mathcal{V}_p M_i)^\perp \subseteq T_p M_i$
with respect to the canonical Euclidean inner product on chart coordinates (Appendix A). -/
def horizontalSubspace (i : Fin (n + 1)) (p : C.manifold i) :
    Submodule ℝ (TangentSpace (eucModel (C.dim i)) p) :=
  ((C.verticalSubspace i p).map (tangentSpaceCastModel (eucModel (C.dim i)) p).toLinearMap)ᗮ.comap
    (tangentSpaceCastModel (eucModel (C.dim i)) p).toLinearMap

theorem horizontalSubspace_def (i : Fin (n + 1)) (p : C.manifold i) :
    C.horizontalSubspace i p =
      ((C.verticalSubspace i p).map
        (tangentSpaceCastModel (eucModel (C.dim i)) p).toLinearMap)ᗮ.comap
        (tangentSpaceCastModel (eucModel (C.dim i)) p).toLinearMap := by
  rfl

/-- **Tangent bundle splitting**: $T_p M_i = \mathcal{H}_p M_i \oplus \mathcal{V}_p M_i$ for
every $p \in M_i$ (Appendix A). -/
theorem isCompl_horizontalSubspace_verticalSubspace (i : Fin (n + 1)) (p : C.manifold i) :
    IsCompl (C.horizontalSubspace i p) (C.verticalSubspace i p) := by
  let e : TangentSpace (eucModel (C.dim i)) p ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (C.dim i)) :=
    (tangentSpaceCastModel (eucModel (C.dim i)) p).toLinearEquiv
  have hcomp : IsCompl
      (((C.verticalSubspace i p).map e.toLinearMap)ᗮ)
      ((C.verticalSubspace i p).map e.toLinearMap) :=
    (Submodule.isCompl_orthogonal _).symm
  have hm : (C.verticalSubspace i p).map
        (tangentSpaceCastModel (eucModel (C.dim i)) p).toLinearMap =
      (C.verticalSubspace i p).map e.toLinearMap := rfl
  refine (Submodule.orderIsoMapComap e).isCompl_iff.mpr ?_
  rw [Submodule.orderIsoMapComap_apply, Submodule.orderIsoMapComap_apply, horizontalSubspace_def]
  change IsCompl (Submodule.map e.toLinearMap (Submodule.comap e.toLinearMap _))
    ((C.verticalSubspace i p).map e.toLinearMap)
  rw [Submodule.map_comap_eq_of_surjective e.surjective, hm]
  exact hcomp

/-- **Bel'ko constant-rank vertical dimension**: when $\mathcal{N}_i$ is a submersion,
$\dim \mathcal{V}_p M_i = d_i - d_n$ at every $p \in M_i$ (Appendix A). -/
theorem finrank_verticalSubspace_eq_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (p : C.manifold i) :
    Module.finrank ℝ (C.verticalSubspace i p) = C.dim i - C.dim (Fin.last n) := by
  rw [C.verticalSubspace_eq_ker_mfderiv]
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) (C.tailMap i) p).toLinearMap
  have htop : LinearMap.range
      (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) (C.tailMap i) p).toLinearMap =
      ⊤ := LinearMap.range_eq_top.mpr (hsub.surjective_mfderiv (by simp) p)
  rw [htop, finrank_top, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
  omega

/-- **Bel'ko constant-rank horizontal dimension**: when $\mathcal{N}_i$ is a submersion,
$\dim \mathcal{H}_p M_i = d_n$ at every $p \in M_i$ (Appendix A). -/
theorem finrank_horizontalSubspace_eq_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (p : C.manifold i) :
    Module.finrank ℝ (C.horizontalSubspace i p) = C.dim (Fin.last n) := by
  have hcomp := C.isCompl_horizontalSubspace_verticalSubspace i p
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (C.horizontalSubspace i p) (C.verticalSubspace i p)
  rw [hcomp.sup_eq_top, hcomp.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  have hsum' := (Submodule.finrank_add_eq_of_isCompl hcomp)
  rw [C.finrank_verticalSubspace_eq_of_isSubmersion i hsub p, TauCeti.finrank_tangentSpace,
    finrank_euclideanSpace_fin] at hsum'
  have hle : C.dim (Fin.last n) ≤ C.dim i := by
    have hr := LinearMap.finrank_range_le
      (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) (C.tailMap i) p).toLinearMap
    rw [LinearMap.range_eq_top.mpr (hsub.surjective_mfderiv (by simp) p), finrank_top,
      TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hr
    exact hr
  omega

/-- When $\mathcal{N}_i$ is a smooth submersion, the vertical distribution $\mathcal{V}M_i$ is a
$C^\infty$ distribution of rank $d_i - d_n$ (Lemma 1 / Appendix A). -/
theorem isContMDiffDistribution_verticalSubspace_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i)) :
    TauCeti.IsContMDiffDistribution (eucModel (C.dim i)) ∞ (C.dim i - C.dim (Fin.last n))
      (C.verticalSubspace i) := by
  have heq : C.verticalSubspace i = fun x ↦
      (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) (C.tailMap i) x).ker := by
    ext x v; rw [C.verticalSubspace_eq_ker_mfderiv]
  rw [heq]
  simpa only [finrank_euclideanSpace_fin] using
    hsub.isContMDiffDistribution_ker_mfderiv (m := ∞) (by simp)

/-- The vertical distribution $\mathcal{V}M_i$ is involutive (Lemma 1 / Appendix A). -/
theorem isInvolutiveDistribution_verticalSubspace_of_isSubmersion (i : Fin (n + 1)) :
    TauCeti.IsInvolutiveDistribution (eucModel (C.dim i)) (C.verticalSubspace i) := by
  have heq : C.verticalSubspace i = fun x ↦
      (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) (C.tailMap i) x).ker := by
    ext x v; rw [C.verticalSubspace_eq_ker_mfderiv]
  rw [heq]
  have _ : IsManifold (eucModel (C.dim i)) (minSmoothness ℝ 2) (C.manifold i) :=
    .of_le (n := ∞) (by simp)
  have _ : IsManifold (eucModel (C.dim (Fin.last n))) (minSmoothness ℝ 2)
      (C.manifold (Fin.last n)) := .of_le (n := ∞) (by simp)
  exact (C.contMDiff_tailMap i).isInvolutiveDistribution_ker_mfderiv (by simp)

/-! ### Proposition 7: Equivalence Classes as Embedded Integral Submanifolds -/

/-- Under a submersion $\mathcal{N}_i$ with preconnected fibers, $[p]_i = \mathcal{N}_i^{-1}(
\{\mathcal{N}_i(p)\})$. -/
theorem equivClass_eq_preimage_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (p : C.manifold i) :
    C.equivClass i p = C.tailMap i ⁻¹' {C.tailMap i p} := by
  ext y
  rw [C.mem_equivClass_iff, C.indistinguishable_iff_tailMap_eq_of_isSubmersion i hsub hconn,
    Set.mem_preimage, Set.mem_singleton_iff, eq_comm]

/-- **Proposition 7 (embedded submanifold)**: every equivalence class $[p]_i$ is a
$(d_i - d_n)$-dimensional $C^\infty$ embedded submanifold of $M_i$. -/
theorem isEmbeddedSubmanifold_equivClass_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (p : C.manifold i) :
    Manifold.IsEmbeddedSubmanifold (eucModel (C.dim i)) ∞ (C.dim i - C.dim (Fin.last n))
      (C.equivClass i p) := by
  rw [C.equivClass_eq_preimage_of_isSubmersion i hsub hconn p]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (C.dim (Fin.last n)))) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (C.dim i))) :=
    LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n)))
        (C.tailMap i) p).toLinearMap) (hsub.surjective_mfderiv (by simp) p)
  have hreg : TauCeti.IsRegularValue (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n)))
      (C.tailMap i) (C.tailMap i p) :=
    TauCeti.isRegularValue_iff.mpr fun z _ ↦
      TauCeti.isRegularPoint_iff.mpr (hsub.surjective_mfderiv (by simp) z)
  simpa only [finrank_euclideanSpace_fin] using
    Manifold.isEmbeddedSubmanifold_preimage_regularValue (r := ∞) (by simp)
      (C.contMDiff_tailMap i) BoundarylessManifold.isInteriorPoint hreg hdim

/-- At every $y \in [p]_i$, the tangent space to $[p]_i$ equals $\mathcal{V}_y M_i$. -/
theorem submanifoldTangentSubspace_equivClass_eq_verticalSubspace (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (p : C.manifold i) {y : C.manifold i} (hy : y ∈ C.equivClass i p) :
    Manifold.submanifoldTangentSubspace (eucModel (C.dim i)) (C.equivClass i p) y =
      C.verticalSubspace i y := by
  rw [C.equivClass_eq_preimage_of_isSubmersion i hsub hconn p] at hy ⊢
  have hreg : TauCeti.IsRegularValue (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n)))
      (C.tailMap i) (C.tailMap i p) :=
    TauCeti.isRegularValue_iff.mpr fun z _ ↦
      TauCeti.isRegularPoint_iff.mpr (hsub.surjective_mfderiv (by simp) z)
  rw [Manifold.submanifoldTangentSubspace_preimage_regularValue (r := ∞) (by simp)
    (C.contMDiff_tailMap i) BoundarylessManifold.isInteriorPoint hreg hy,
    C.verticalSubspace_eq_ker_mfderiv]

/-- **Proposition 7 (path-connectedness)**: every equivalence class $[p]_i$ is path-connected in
$M_i$. -/
theorem isPathConnected_equivClass_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (p : C.manifold i) :
    IsPathConnected (C.equivClass i p) := by
  have hemb := C.isEmbeddedSubmanifold_equivClass_of_isSubmersion i hsub hconn p
  obtain ⟨CS, _, _⟩ := hemb.exists_inducedManifold_isSmoothEmbedding_of_boundaryless
  let _ := CS
  have _ : ConnectedSpace (C.equivClass i p) :=
    Subtype.connectedSpace ⟨⟨p, C.self_mem_equivClass i p⟩, by
      rw [C.equivClass_eq_preimage_of_isSubmersion i hsub hconn p]
      exact hconn (C.tailMap i p)⟩
  have _ : LocallyPathConnectedSpace (C.equivClass i p) :=
    ChartedSpace.locallyPathConnectedSpace
      (Fin (C.dim i - C.dim (Fin.last n)) → ℝ) (C.equivClass i p)
  have _ : PathConnectedSpace (C.equivClass i p) :=
    pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  refine ⟨p, C.self_mem_equivClass i p, fun {y} hy ↦ ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨p, C.self_mem_equivClass i p⟩ : C.equivClass i p)
    ⟨y, hy⟩
  exact ⟨γ.map continuous_subtype_val, fun t ↦ (γ t).2⟩

/-- **Proposition 7 & Lemma 1 (integral manifold)**: every equivalence class $[p]_i$ carries an
induced $C^\infty$ embedded submanifold structure realizing it as an integral manifold of the
vertical distribution $\mathcal{V}M_i$. -/
theorem isIntegralManifold_equivClass_of_isSubmersion (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    (p : C.manifold i) :
    ∃ CS : ChartedSpace (Fin (C.dim i - C.dim (Fin.last n)) → ℝ) (C.equivClass i p),
      let _ := CS
      IsManifold 𝓘(ℝ, Fin (C.dim i - C.dim (Fin.last n)) → ℝ) ∞ (C.equivClass i p) ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (C.dim i - C.dim (Fin.last n)) → ℝ)
        (eucModel (C.dim i)) ∞ (Subtype.val : C.equivClass i p → C.manifold i) ∧
      TauCeti.IsIntegralManifold 𝓘(ℝ, Fin (C.dim i - C.dim (Fin.last n)) → ℝ) ∞
        (C.verticalSubspace i) (Subtype.val : C.equivClass i p → C.manifold i) := by
  have hemb := C.isEmbeddedSubmanifold_equivClass_of_isSubmersion i hsub hconn p
  obtain ⟨CS, hman, hι⟩ := hemb.exists_inducedManifold_isSmoothEmbedding_of_boundaryless
  let _ := CS
  refine ⟨CS, hman, hι, TauCeti.isIntegralManifold_iff.mpr
    ⟨⟨⟨p, C.self_mem_equivClass i p⟩⟩, hι.isImmersion, fun q ↦ ?_⟩⟩
  rw [hemb.range_mfderiv_subtypeVal (by simp) (Module.finrank_fin_fun _) hι q]
  exact C.submanifoldTangentSubspace_equivClass_eq_verticalSubspace i hsub hconn p q.2

/-- **Maximality of equivalence classes as integral manifolds**: any connected $C^r$ ($1 \le r$)
integral manifold $(N, \iota)$ of $\mathcal{V}M_i$ passing through $p$ has image contained in
$[p]_i$. -/
theorem range_subset_equivClass_of_isIntegralManifold (i : Fin (n + 1))
    (hsub : Manifold.IsSubmersion (eucModel (C.dim i)) (eucModel (C.dim (Fin.last n))) ∞
      (C.tailMap i))
    (hconn : ∀ a : C.manifold (Fin.last n), IsPreconnected (C.tailMap i ⁻¹' {a}))
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {r : ℕ∞ω} (hr : 1 ≤ r) [IsManifold J 1 N] [ConnectedSpace N]
    {ι : N → C.manifold i}
    (hι : TauCeti.IsIntegralManifold J r (C.verticalSubspace i) ι)
    {p : C.manifold i} {y₀ : N} (hy₀ : ι y₀ = p) :
    Set.range ι ⊆ C.equivClass i p := by
  rintro _ ⟨y, rfl⟩
  have hcomp_md : MDifferentiable J (eucModel (C.dim (Fin.last n))) (C.tailMap i ∘ ι) :=
    ((C.contMDiff_tailMap i).mdifferentiable (by simp)).comp
      (hι.contMDiff.mdifferentiable (ENat.one_le_iff_ne_zero_withTop.mp hr))
  have hzero : ∀ z : N, mfderiv J (eucModel (C.dim (Fin.last n))) (C.tailMap i ∘ ι) z = 0 := by
    intro z
    rw [mfderiv_comp z ((C.contMDiff_tailMap i (ι z)).mdifferentiableAt (by simp))
      ((hι.contMDiff z).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hr))]
    ext v
    have hmem : mfderiv J (eucModel (C.dim i)) ι z v ∈ C.verticalSubspace i (ι z) := by
      rw [← hι.range_mfderiv z]; exact ⟨v, rfl⟩
    rw [C.verticalSubspace_eq_ker_mfderiv] at hmem
    exact hmem
  have heq : C.tailMap i (ι y) = C.tailMap i p := by
    rw [← hy₀]; exact hcomp_md.apply_eq_of_mfderiv_eq_zero hzero y y₀
  rw [C.equivClass_eq_preimage_of_isSubmersion i hsub hconn p, Set.mem_preimage,
    Set.mem_singleton_iff]
  exact heq

end ManifoldChain

end Papers.arxiv_2201_09656
