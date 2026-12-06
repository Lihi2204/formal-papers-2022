module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Maullin-Sapey, Armin Schwartzman,
   Thomas E. Nichols, "Spatial Confidence Regions for Combinations of Excursion Sets in Image
   Analysis", arXiv:2201.02743 (v1), https://arxiv.org/abs/2201.02743. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Sets.RegularClosed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2201_02743.ExcursionSets
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Regularity Assumptions, Topological Consequences, and the Boundary Maximum Functional

This module formalizes Section 2.2 and the set/statistic definitions of
Section 2.3 of Thomas Maullin-Sapey, Armin Schwartzman, and Thomas E. Nichols,
*"Spatial Confidence Regions for Combinations of Excursion Sets in Image Analysis"*
(`arXiv:2201.02743v1`):

1. **Exterior test regions and Section 2.2 assumptions**: the exterior intersection sets
   $$\mathcal{J}_c^\alpha = \left(\bigcap_{i \in \alpha} (\mathcal{A}_c^i)^c\right) \cap
     \left(\bigcap_{j \in \mathcal{M} \setminus \alpha} (\mathcal{A}_c^j)^\circ\right),$$
   Assumption 2.2.1 (`ExcursionCLT`, `JASA-template.tex:167-172`), Assumption 2.2.2
   (`ExcursionContinuity`, `JASA-template.tex:179-185`), Assumption 2.2.3
   (`ExcursionBoundaryRegularity`, `JASA-template.tex:192-205`), and the
   resulting topological boundary and regular-closedness identities
   $\partial(\mathcal{F}_c) = \partial \mathcal{F}_c$,
   $\partial(\mathcal{A}_c^i) \cap U = \partial \mathcal{A}_c^i \cap U$, and
   $\overline{(\mathcal{F}_c)^\circ} = \mathcal{F}_c$ noted in Sections 2.1 and 2.2.
2. **Spatial confidence regions and the boundary maximum functional $H$**: the lower (inner) and
   upper (outer) confidence regions $\hat{\mathcal{F}}_c^+(a)$ and $\hat{\mathcal{F}}_c^-(a)$,
   their nesting $\hat{\mathcal{F}}_c^+(a) \subseteq \hat{\mathcal{F}}_c \subseteq
   \hat{\mathcal{F}}_c^-(a)$ for $a \geq 0$, and the boundary supremum functional
   $$H(G) = \max_{\alpha \in \mathcal{P}^+(\mathcal{M})}
     \left(\sup_{s \in \partial^\alpha \mathcal{F}_c}
       \left|\min_{i \in \alpha} G^i(s)\right|\right)$$
   together with its $1$-Lipschitz continuity on $C(S, \mathcal{M} \to \mathbb{R})$ and pointwise
   order characterizations.

## Main declarations

* `Papers.arxiv_2201_02743.exteriorRegion`: the region $\mathcal{J}_c^\alpha$ of
  Assumption 2.2.3(a).
* `Papers.arxiv_2201_02743.ExcursionCLT`, `Papers.arxiv_2201_02743.ExcursionContinuity`,
  `Papers.arxiv_2201_02743.ExcursionBoundaryRegularity`: Assumptions 2.2.1, 2.2.2, and 2.2.3.
* `Papers.arxiv_2201_02743.frontier_conjExcursionSet_eq_conjLevelSet`,
  `Papers.arxiv_2201_02743.closure_interior_conjExcursionSet`: equality of the topological
  boundary $\partial(\mathcal{F}_c)$ with the level set $\partial \mathcal{F}_c$ and regular
  closedness $\overline{(\mathcal{F}_c)^\circ} = \mathcal{F}_c$.
* `Papers.arxiv_2201_02743.lowerConfRegion`, `Papers.arxiv_2201_02743.upperConfRegion`:
  the confidence regions $\hat{\mathcal{F}}_c^+(a)$ and $\hat{\mathcal{F}}_c^-(a)$.
* `Papers.arxiv_2201_02743.segmentSup`, `Papers.arxiv_2201_02743.boundaryMaxStat`:
  segment supremum $\sup_{s \in \partial^\alpha \mathcal{F}_c} |\min_{i \in \alpha} G^i(s)|$ and
  limiting maximum variable $H$.

## Source correspondence

* Assumption 2.2.1 (`JASA-template.tex:167-172`): `ExcursionCLT`.
* Assumption 2.2.2 (`JASA-template.tex:179-185`): `ExcursionContinuity`.
* Assumption 2.2.3 & Remark (`JASA-template.tex:192-211`):
  `exteriorRegion`, `ExcursionBoundaryRegularity`, `frontier_conjExcursionSet_eq_conjLevelSet`,
  `closure_interior_conjExcursionSet`.
* Section 2.3 definitions (`JASA-template.tex:217-235`):
  `lowerConfRegion`, `upperConfRegion`, `segmentSup`, `boundaryMaxStat`,
  `continuous_boundaryMaxStat`.

## Formalization notes

* `BoundaryMaxStatProperties` assumes `[CompactSpace S]` (tightening the phrasing "closed
  spatial domain $S \subset \mathbb{R}^N$" at `JASA-template.tex:97` to compact $S$), which is
  required for the uniform sup-norm metric on $C(S, \mathcal{M} \to \mathbb{R})$ and boundedness
  of `segmentSup`; see `README.md` for details.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2201_02743

/-! ### Exterior test region $\mathcal{J}_c^\alpha$ -/

section ExteriorRegion

variable {ι S : Type*} [TopologicalSpace S]

/-- The exterior test set
$$\mathcal{J}_c^\alpha := \left(\bigcap_{i \in \alpha} (\mathcal{A}_c^i)^c\right) \cap
  \left(\bigcap_{j \in \mathcal{M} \setminus \alpha} (\mathcal{A}_c^j)^\circ\right)$$
of Assumption 2.2.3(a), where when $\mathcal{M} \setminus \alpha$ is empty the second intersection
is equal to the full space $S$. -/
def exteriorRegion (μ : ι → S → ℝ) (c : ℝ) (α : Finset ι) : Set S :=
  (⋂ i ∈ α, (excursionSet μ c i)ᶜ) ∩ (⋂ j ∉ α, interior (excursionSet μ c j))

/-- Definitional unfolding of `exteriorRegion`. -/
theorem exteriorRegion_def (μ : ι → S → ℝ) (c : ℝ) (α : Finset ι) :
    exteriorRegion μ c α =
      (⋂ i ∈ α, (excursionSet μ c i)ᶜ) ∩ (⋂ j ∉ α, interior (excursionSet μ c j)) := by rfl

@[simp, grind =]
theorem mem_exteriorRegion_iff {μ : ι → S → ℝ} {c : ℝ} {α : Finset ι} {s : S} :
    s ∈ exteriorRegion μ c α ↔
      (∀ i ∈ α, μ i s < c) ∧ (∀ j ∉ α, s ∈ interior (excursionSet μ c j)) := by
  simp [exteriorRegion, not_le]

/-- When $\alpha = \mathcal{M}$, the complement $\mathcal{M} \setminus \alpha$ is empty and the
second intersection in $\mathcal{J}_c^{\mathcal{M}}$ equals the full space $S$. -/
@[simp, grind =]
theorem exteriorRegion_univ [Fintype ι] (μ : ι → S → ℝ) (c : ℝ) :
    exteriorRegion μ c Finset.univ = ⋂ i : ι, (excursionSet μ c i)ᶜ := by
  ext s
  simp [exteriorRegion]

/-- For every non-empty $\alpha \subseteq \mathcal{M}$, the region $\mathcal{J}_c^\alpha$ is
disjoint from the conjunction excursion set $\mathcal{F}_c$. -/
theorem exteriorRegion_subset_compl_conjExcursionSet {μ : ι → S → ℝ} {c : ℝ} {α : Finset ι}
    (hα : α.Nonempty) :
    exteriorRegion μ c α ⊆ (conjExcursionSet μ c)ᶜ := by
  intro s hs hF
  obtain ⟨i₀, hi₀⟩ := hα
  exact ((mem_exteriorRegion_iff.1 hs).1 i₀ hi₀).not_ge ((mem_conjExcursionSet_iff.1 hF) i₀)

end ExteriorRegion

/-! ### Assumptions of Section 2.2 -/

section Assumptions

variable {N : ℕ} {ι : Type*}

/-- **Assumption 2.2.1.** For each $i \in \mathcal{M}$,
$\sigma^i : S \to \mathbb{R}^+$ is positive and bounded, $\tau_n > 0$ satisfies $\tau_n \to 0$, and
the standardized error fields $G_n^i(s) = (\hat{\mu}_n^i(s) - \mu^i(s)) / (\tau_n \sigma^i(s))$
(eventually continuous on $S$ by Assumption 2.2.2(b)) converge in distribution in
$C(S, \mathcal{M} \to \mathbb{R})$ to a continuous-path multivariate random field $G$. -/
structure ExcursionCLT (S : Type*) [TopologicalSpace S]
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (μ σ : ι → S → ℝ) (τ : ℕ → ℝ) (μHat : (n : ℕ) → Ω n → ι → S → ℝ)
    (𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)) (G : Ω' → C(S, ι → ℝ)) : Prop where
  /-- Positivity $\sigma^i(s) > 0$ on $S$. -/
  sigma_pos : ∀ i s, 0 < σ i s
  /-- Uniform upper bound on $\sigma^i$ across $S$. -/
  sigma_bdd : ∃ B : ℝ, ∀ i s, σ i s ≤ B
  /-- Positivity $\tau_n > 0$ of the scaling rate sequence. -/
  tau_pos : ∀ n : ℕ, 0 < τ n
  /-- Convergence $\tau_n \to 0$ as $n \to \infty$. -/
  tau_tendsto : Tendsto τ atTop (𝓝 0)
  /-- Eventual pointwise identification of $\mathcal{G}_n(\omega)$ with the standardized error
  field $(\hat{\mu}_n^i(s) - \mu^i(s)) / (\tau_n \sigma^i(s))$ (compatible with
  Assumption 2.2.2(b), where $\hat{g}_n^i$ is continuous for $n$ large enough). -/
  stdError_eq : ∀ᶠ n in atTop, ∀ ω i s, 𝒢 n ω s i = stdErrorField (μHat n ω) μ σ (τ n) i s
  /-- Functional Central Limit Theorem $\mathcal{G}_n \xrightarrow{d} G$ in
  $C(S, \mathcal{M} \to \mathbb{R})$. -/
  tendstoInDistribution :
    let _ : MeasurableSpace C(S, ι → ℝ) := borel C(S, ι → ℝ)
    have _ : BorelSpace C(S, ι → ℝ) := ⟨rfl⟩
    MeasureTheory.TendstoInDistribution 𝒢 atTop G P P'

/-- **Assumption 2.2.2.**
(a) The standardized target functions $g^i(s) = (\mu^i(s) - c) / \sigma^i(s)$ are continuous on $S$.
(b) For $n$ large enough, the standardized estimator functions
$\hat{g}_n^i(s) = (\hat{\mu}_n^i(s) - c) / \sigma^i(s)$ are continuous on $S$. -/
structure ExcursionContinuity (S : Type*) [TopologicalSpace S] {Ω : ℕ → Type*}
    (μ σ : ι → S → ℝ) (μHat : (n : ℕ) → Ω n → ι → S → ℝ) (c : ℝ) : Prop where
  /-- Continuity of $g^i$ on $S$ for all $i \in \mathcal{M}$. -/
  continuous_stdTarget : ∀ i : ι, Continuous (stdField μ σ c i)
  /-- Eventual continuity of $\hat{g}_n^i$ on $S$ for all $i \in \mathcal{M}$. -/
  eventually_continuous_stdEst :
    ∀ᶠ n in atTop, ∀ ω i, Continuous (stdField (μHat n ω) σ c i)

variable [Fintype ι]

/-- **Assumption 2.2.3.**
(a) Every open ball around a point in $\partial \mathcal{F}_c$ intersects $(\mathcal{F}_c)^\circ$,
and for all $\alpha \in \mathcal{P}^+(\mathcal{M})$ every open ball around a point in
$\partial^\alpha \mathcal{F}_c$ intersects $\mathcal{J}_c^\alpha$.
(b) There is an open neighborhood $U$ of $\partial \mathcal{F}_c$ in $\mathbb{R}^N$ over which
$\{g^i\}_{i \in \mathcal{M}}$ and, for $n$ large enough, $\{\hat{g}_n^i\}_{i \in \mathcal{M}}$ admit
$C^1$ representations with finite, non-zero gradients.
(c) For every $s \in \partial \mathcal{F}_c$ and $\alpha \in \mathcal{P}^+(\mathcal{M})$ with
$s \in \partial(\bigcap_{i \in \alpha} \mathcal{A}_c^i)$, every sufficiently small open ball
around $s$ is partitioned by $\partial(\bigcap_{i \in \alpha} \mathcal{A}_c^i)$ into two
path-connected components (its intersection with $(\bigcap_{i \in \alpha} \mathcal{A}_c^i)^\circ$
and its intersection with $(\bigcap_{i \in \alpha} \mathcal{A}_c^i)^c$). -/
structure ExcursionBoundaryRegularity (S : Set (EuclideanSpace ℝ (Fin N))) {Ω : ℕ → Type*}
    (μ σ : ι → S → ℝ) (μHat : (n : ℕ) → Ω n → ι → S → ℝ) (c : ℝ) : Prop where
  /-- Every open ball around $s \in \partial \mathcal{F}_c$ intersects $(\mathcal{F}_c)^\circ$. -/
  ball_inter_interior_nonempty :
    ∀ s ∈ conjLevelSet μ c, ∀ r > 0,
      (Metric.ball s r ∩ interior (conjExcursionSet μ c)).Nonempty
  /-- For every $\alpha \in \mathcal{P}^+(\mathcal{M})$, every open ball around
  $s \in \partial^\alpha \mathcal{F}_c$ intersects $\mathcal{J}_c^\alpha$. -/
  ball_inter_exteriorRegion_nonempty :
    ∀ α ∈ nonemptyPowerset ι, ∀ s ∈ boundarySegment μ c α, ∀ r > 0,
      (Metric.ball s r ∩ exteriorRegion μ c α).Nonempty
  /-- Open neighborhood $U \subseteq \mathbb{R}^N$ of $\partial \mathcal{F}_c$ on which $g^i$ and
  eventually $\hat{g}_n^i$ admit $C^1$ extensions with non-vanishing Fréchet derivatives. -/
  exists_c1_nhds :
    ∃ U : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen U ∧ Subtype.val '' conjLevelSet μ c ⊆ U ∧
      (∃ gExt : ι → EuclideanSpace ℝ (Fin N) → ℝ,
        ∀ i : ι, ContDiffOn ℝ 1 (gExt i) U ∧
          (∀ s : S, (s : EuclideanSpace ℝ (Fin N)) ∈ U → gExt i s = stdField μ σ c i s) ∧
          (∀ x ∈ U, fderiv ℝ (gExt i) x ≠ 0)) ∧
      (∀ᶠ n in atTop, ∀ ω, ∃ gHatExt : ι → EuclideanSpace ℝ (Fin N) → ℝ,
        ∀ i : ι, ContDiffOn ℝ 1 (gHatExt i) U ∧
          (∀ s : S, (s : EuclideanSpace ℝ (Fin N)) ∈ U →
            gHatExt i s = stdField (μHat n ω) σ c i s) ∧
          (∀ x ∈ U, fderiv ℝ (gHatExt i) x ≠ 0))
  /-- Local two-component path-connected partition of small open balls around
  $s \in \partial \mathcal{F}_c \cap \partial(\bigcap_{i \in \alpha} \mathcal{A}_c^i)$. -/
  local_two_component_partition :
    ∀ s ∈ conjLevelSet μ c, ∀ α ∈ nonemptyPowerset ι,
      s ∈ frontier (⋂ i ∈ α, excursionSet μ c i) →
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
        IsPathConnected (Metric.ball s r ∩ interior (⋂ i ∈ α, excursionSet μ c i)) ∧
        IsPathConnected (Metric.ball s r \ (⋂ i ∈ α, excursionSet μ c i))

end Assumptions

/-! ### Topological boundary and interior consequences of Section 2.2 -/

section TopologicalConsequences

variable {N : ℕ} {ι : Type*} {S : Set (EuclideanSpace ℝ (Fin N))}

/-- Under continuity of the standardized fields $g^i$ and positivity $\sigma^i > 0$, each
excursion set $\mathcal{A}_c^i$ is closed in $S$. -/
theorem isClosed_excursionSet {μ σ : ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ∀ i, Continuous (stdField μ σ c i)) (i : ι) :
    IsClosed (excursionSet μ c i) := by
  rw [excursionSet_eq_stdField_ge_zero μ σ c i (hσ i), excursionSet_def]
  exact isClosed_le continuous_const (hcont i)

/-- Under continuity of $g^i$ and positivity $\sigma^i > 0$, the conjunction excursion set
$\mathcal{F}_c$ is closed in $S$. -/
theorem isClosed_conjExcursionSet {μ σ : ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ∀ i, Continuous (stdField μ σ c i)) :
    IsClosed (conjExcursionSet μ c) := by
  rw [conjExcursionSet_def]
  exact isClosed_iInter (isClosed_excursionSet hσ hcont)

/-- Under continuity of $g^i$ and positivity $\sigma^i > 0$, the conjunction level set
$\partial \mathcal{F}_c$ is closed in $S$. -/
theorem isClosed_conjLevelSet [Finite ι] [Nonempty ι] {μ σ : ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ∀ i, Continuous (stdField μ σ c i)) :
    IsClosed (conjLevelSet μ c) := by
  let _ := Fintype.ofFinite ι
  rw [conjLevelSet_eq_stdField_eq_zero μ σ c hσ, conjLevelSet_eq_setOf_inf_eq]
  refine isClosed_eq ?_ continuous_const
  exact Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ hcont i

/-- Under continuity of $g^i$ and positivity $\sigma^i > 0$, every point where $\mu^i(s) > c$
for all $i \in \alpha$ lies in the interior of $\bigcap_{i \in \alpha} \mathcal{A}_c^i$. -/
theorem subset_interior_biInter_excursionSet {μ σ : ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ∀ i, Continuous (stdField μ σ c i)) (α : Finset ι) :
    {s : S | ∀ i ∈ α, c < μ i s} ⊆ interior (⋂ i ∈ α, excursionSet μ c i) := by
  refine interior_maximal
    (fun s hs ↦ mem_iInter₂.2 fun i hi ↦ mem_excursionSet_iff.2 (hs i hi).le) ?_
  have heq : {s : S | ∀ i ∈ α, c < μ i s} = ⋂ i ∈ α, {s : S | 0 < stdField μ σ c i s} := by
    ext s
    simp only [Set.mem_ofPred_eq, mem_iInter]
    refine forall₂_congr fun i _ ↦ ?_
    rw [stdField_def, div_pos_iff_of_pos_right (hσ i s), sub_pos]
  rw [heq]
  exact isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const (hcont i)

/-- Under continuity of $g^i$ and positivity $\sigma^i > 0$, the strict super-level set
$\{s \in S : \forall i,\ \mu^i(s) > c\}$ is contained in $(\mathcal{F}_c)^\circ$. -/
theorem strictSuperLevel_subset_interior_conjExcursionSet [Finite ι] {μ σ : ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ∀ i, Continuous (stdField μ σ c i)) :
    {s : S | ∀ i : ι, c < μ i s} ⊆ interior (conjExcursionSet μ c) := by
  let _ := Fintype.ofFinite ι
  have h1 := subset_interior_biInter_excursionSet hσ hcont (Finset.univ : Finset ι)
  simpa [conjExcursionSet_def] using h1

/-- If $g_{\mathrm{ext}}^i$ agrees with $g^i$ on an open set $U \subseteq S$ in $\mathbb{R}^N$ and
has non-vanishing Fréchet derivative at $(s : \mathbb{R}^N) \in U$ where $g^i(s) = 0$, then $s$
cannot lie in the interior $(\mathcal{A}_c^i)^\circ$. -/
theorem not_mem_interior_excursionSet_of_fderiv_ne_zero {μ σ : ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U)
    (hUS : U ⊆ S) {gExt : EuclideanSpace ℝ (Fin N) → ℝ} {i : ι}
    (hEq : ∀ z : S, (z : EuclideanSpace ℝ (Fin N)) ∈ U → gExt z = stdField μ σ c i z)
    {s : S} (hsU : (s : EuclideanSpace ℝ (Fin N)) ∈ U)
    (hgrad : fderiv ℝ gExt (s : EuclideanSpace ℝ (Fin N)) ≠ 0)
    (hs0 : stdField μ σ c i s = 0) :
    s ∉ interior (excursionSet μ c i) := by
  intro hs_int
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hs_int)
  have hloc : IsLocalMin gExt (s : EuclideanSpace ℝ (Fin N)) := by
    have hnhds : U ∩ Metric.ball (s : EuclideanSpace ℝ (Fin N)) r ∈
        𝓝 (s : EuclideanSpace ℝ (Fin N)) :=
      Filter.inter_mem (hU_open.mem_nhds hsU) (Metric.ball_mem_nhds _ hr)
    refine Filter.eventually_of_mem hnhds fun y hy ↦ ?_
    let z : S := ⟨y, hUS hy.1⟩
    have hz_ball : z ∈ Metric.ball s r := hy.2
    have hz_exc : z ∈ excursionSet (stdField μ σ c) 0 i := by
      rw [← excursionSet_eq_stdField_ge_zero μ σ c i (hσ i)]
      exact hball hz_ball
    rw [hEq s hsU, hs0, hEq z hy.1]
    exact mem_excursionSet_iff.1 hz_exc
  exact hgrad hloc.fderiv_eq_zero

/-- If $g_{\mathrm{ext}}^i$ agrees with $g^i$ on an open set $U \subseteq S$ in $\mathbb{R}^N$ and
has non-vanishing Fréchet derivative at $(s : \mathbb{R}^N) \in U$ where $g^i(s) = 0$, then every
open ball in $S$ around $s$ contains points where $g^i(z) > 0$ and points where $g^i(z) < 0$. -/
theorem exists_pos_and_neg_in_ball_of_fderiv_ne_zero {μ σ : ι → S → ℝ} {c : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U) (hUS : U ⊆ S)
    {gExt : EuclideanSpace ℝ (Fin N) → ℝ} {i : ι}
    (hEq : ∀ z : S, (z : EuclideanSpace ℝ (Fin N)) ∈ U → gExt z = stdField μ σ c i z)
    {s : S} (hsU : (s : EuclideanSpace ℝ (Fin N)) ∈ U)
    (hgrad : fderiv ℝ gExt (s : EuclideanSpace ℝ (Fin N)) ≠ 0)
    (hs0 : stdField μ σ c i s = 0) {r : ℝ} (hr : 0 < r) :
    (∃ z ∈ Metric.ball s r, 0 < stdField μ σ c i z) ∧
      (∃ z ∈ Metric.ball s r, stdField μ σ c i z < 0) := by
  have hnhds : U ∩ Metric.ball (s : EuclideanSpace ℝ (Fin N)) r ∈
      𝓝 (s : EuclideanSpace ℝ (Fin N)) :=
    Filter.inter_mem (hU_open.mem_nhds hsU) (Metric.ball_mem_nhds _ hr)
  constructor
  · by_contra! hle
    have hloc : IsLocalMax gExt (s : EuclideanSpace ℝ (Fin N)) := by
      refine Filter.eventually_of_mem hnhds fun y hy ↦ ?_
      let z : S := ⟨y, hUS hy.1⟩
      rw [hEq s hsU, hs0, hEq z hy.1]
      exact hle z hy.2
    exact hgrad hloc.fderiv_eq_zero
  · by_contra! hge
    have hloc : IsLocalMin gExt (s : EuclideanSpace ℝ (Fin N)) := by
      refine Filter.eventually_of_mem hnhds fun y hy ↦ ?_
      let z : S := ⟨y, hUS hy.1⟩
      rw [hEq s hsU, hs0, hEq z hy.1]
      exact hge z hy.2
    exact hgrad hloc.fderiv_eq_zero

/-- Local equality of the topological boundary $\partial(\mathcal{A}_c^i)$ and the level set
$\partial \mathcal{A}_c^i$ inside the $C^1$ regular neighborhood $U \subseteq S$
(Section 2.1, line 148). -/
theorem frontier_excursionSet_inter_eq_levelSet_inter {μ σ : ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ∀ i, Continuous (stdField μ σ c i))
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U) (hUS : U ⊆ S)
    {gExt : EuclideanSpace ℝ (Fin N) → ℝ} {i : ι}
    (hEq : ∀ z : S, (z : EuclideanSpace ℝ (Fin N)) ∈ U → gExt z = stdField μ σ c i z)
    (hgrad : ∀ x ∈ U, fderiv ℝ gExt x ≠ 0) :
    frontier (excursionSet μ c i) ∩ {s : S | (s : EuclideanSpace ℝ (Fin N)) ∈ U} =
      excursionLevelSet μ c i ∩ {s : S | (s : EuclideanSpace ℝ (Fin N)) ∈ U} := by
  have hclosed := isClosed_excursionSet hσ hcont i
  rw [hclosed.frontier_eq]
  ext s
  simp only [mem_inter_iff, Set.mem_sdiff, mem_excursionSet_iff, mem_excursionLevelSet_iff,
    Set.mem_ofPred_eq]
  refine and_congr_left fun hsU ↦ ⟨?_, ?_⟩
  · rintro ⟨hge, hnot_int⟩
    by_contra hne
    have hgt : c < μ i s := lt_of_le_of_ne hge (Ne.symm hne)
    have hsub := subset_interior_biInter_excursionSet hσ hcont ({i} : Finset ι)
    simp only [Finset.mem_singleton, forall_eq, iInter_iInter_eq_left] at hsub
    exact hnot_int (hsub hgt)
  · intro heq
    refine ⟨heq.symm.le, ?_⟩
    have hs0 : stdField μ σ c i s = 0 := by rw [stdField_def, heq, sub_self, zero_div]
    exact not_mem_interior_excursionSet_of_fderiv_ne_zero hσ hU_open hUS hEq hsU (hgrad _ hsU) hs0

variable [Fintype ι]

/-- **Equality of topological boundary and level set (Section 2.2 Remark).** Under
Assumptions 2.2.1–2.2.3, the topological boundary $\partial(\mathcal{F}_c)$ of $\mathcal{F}_c$ in
$S$ coincides with the conjunction level set $\partial \mathcal{F}_c$, and
$(\mathcal{F}_c)^\circ = \{s \in S : \forall i,\ \mu^i(s) > c\}$. -/
theorem frontier_conjExcursionSet_eq_conjLevelSet {Ω : ℕ → Type*}
    {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S μ σ μHat c) :
    frontier (conjExcursionSet μ c) = conjLevelSet μ c := by
  have hclosed := isClosed_conjExcursionSet hσ hcont.continuous_stdTarget
  rw [hclosed.frontier_eq]
  ext s
  simp only [Set.mem_sdiff, mem_conjExcursionSet_iff, mem_conjLevelSet_iff]
  constructor
  · rintro ⟨hge, hnot_int⟩
    refine ⟨hge, ?_⟩
    by_contra! hne
    have hgt : ∀ i : ι, c < μ i s := fun i ↦ lt_of_le_of_ne (hge i) (hne i).symm
    exact hnot_int (strictSuperLevel_subset_interior_conjExcursionSet hσ
      hcont.continuous_stdTarget hgt)
  · intro hs
    refine ⟨hs.1, fun hs_int ↦ ?_⟩
    have hα_mem := activeIndices_mem_nonemptyPowerset (mem_conjLevelSet_iff.2 hs)
    have hs_seg := mem_boundarySegment_activeIndices (mem_conjLevelSet_iff.2 hs)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hs_int)
    obtain ⟨z, hz_ball, hz_ext⟩ :=
      hreg.ball_inter_exteriorRegion_nonempty _ hα_mem s hs_seg r hr
    exact exteriorRegion_subset_compl_conjExcursionSet
      (mem_nonemptyPowerset_iff.1 hα_mem) hz_ext (hball hz_ball)

/-- **Regular closedness of $\mathcal{F}_c$ (Section 2.2 Remark).** Under
Assumptions 2.2.1–2.2.3, $\overline{(\mathcal{F}_c)^\circ} = \mathcal{F}_c$. -/
theorem closure_interior_conjExcursionSet {Ω : ℕ → Type*}
    {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S μ σ μHat c) :
    closure (interior (conjExcursionSet μ c)) = conjExcursionSet μ c := by
  have hclosed := isClosed_conjExcursionSet hσ hcont.continuous_stdTarget
  refine Subset.antisymm (hclosed.closure_subset_iff.2 interior_subset) fun s hs ↦ ?_
  by_cases hs_int : s ∈ interior (conjExcursionSet μ c)
  · exact subset_closure hs_int
  · have hs_fr : s ∈ frontier (conjExcursionSet μ c) := ⟨subset_closure hs, hs_int⟩
    rw [frontier_conjExcursionSet_eq_conjLevelSet hσ hcont hreg] at hs_fr
    exact Metric.mem_closure_iff.2 fun r hr ↦ by
      obtain ⟨z, hz_ball, hz_int⟩ := hreg.ball_inter_interior_nonempty s hs_fr r hr
      exact ⟨z, hz_int, Metric.mem_ball'.1 hz_ball⟩

/-- Under continuity and boundary regularity, the conjunction excursion set $\mathcal{F}_c$ is
regular closed in $S$. -/
theorem isRegularClosed_conjExcursionSet {Ω : ℕ → Type*}
    {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S μ σ μHat c) :
    TopologicalSpace.IsRegularClosed (conjExcursionSet μ c) :=
  TopologicalSpace.isRegularClosed_iff.2 (closure_interior_conjExcursionSet hσ hcont hreg)

end TopologicalConsequences

/-! ### Confidence regions $\hat{\mathcal{F}}_c^+(a)$ and $\hat{\mathcal{F}}_c^-(a)$ and $H$ -/

section ConfidenceRegionsAndStatistic

variable {ι S : Type*}

/-- The lower (inner / subset) confidence region
$$\hat{\mathcal{F}}_c^+(a) =
  \left\{s \in S : \tau_n^{-1} \min_{i \in \mathcal{M}} \hat{g}_n^i(s) \geq +a\right\} =
  \bigcap_{i \in \mathcal{M}} \left\{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq +a\right\}.$$ -/
def lowerConfRegion (μHat σ : ι → S → ℝ) (c τ a : ℝ) : Set S :=
  {s : S | ∀ i : ι, a ≤ τ⁻¹ * stdField μHat σ c i s}

/-- Definitional unfolding of `lowerConfRegion`. -/
theorem lowerConfRegion_def (μHat σ : ι → S → ℝ) (c τ a : ℝ) :
    lowerConfRegion μHat σ c τ a = {s : S | ∀ i : ι, a ≤ τ⁻¹ * stdField μHat σ c i s} := by rfl

@[simp, grind =]
theorem mem_lowerConfRegion_iff {μHat σ : ι → S → ℝ} {c τ a : ℝ} {s : S} :
    s ∈ lowerConfRegion μHat σ c τ a ↔ ∀ i : ι, a ≤ τ⁻¹ * stdField μHat σ c i s := by rfl

/-- The upper (outer / superset) confidence region
$$\hat{\mathcal{F}}_c^-(a) =
  \left\{s \in S : \tau_n^{-1} \min_{i \in \mathcal{M}} \hat{g}_n^i(s) \geq -a\right\} =
  \bigcap_{i \in \mathcal{M}} \left\{s \in S : \tau_n^{-1} \hat{g}_n^i(s) \geq -a\right\}.$$ -/
def upperConfRegion (μHat σ : ι → S → ℝ) (c τ a : ℝ) : Set S :=
  {s : S | ∀ i : ι, -a ≤ τ⁻¹ * stdField μHat σ c i s}

/-- Definitional unfolding of `upperConfRegion`. -/
theorem upperConfRegion_def (μHat σ : ι → S → ℝ) (c τ a : ℝ) :
    upperConfRegion μHat σ c τ a = {s : S | ∀ i : ι, -a ≤ τ⁻¹ * stdField μHat σ c i s} := by rfl

@[simp, grind =]
theorem mem_upperConfRegion_iff {μHat σ : ι → S → ℝ} {c τ a : ℝ} {s : S} :
    s ∈ upperConfRegion μHat σ c τ a ↔ ∀ i : ι, -a ≤ τ⁻¹ * stdField μHat σ c i s := by rfl

/-- Notice that $\hat{\mathcal{F}}_c^-(a) = \hat{\mathcal{F}}_c^+(-a)$. -/
theorem upperConfRegion_eq_lowerConfRegion_neg (μHat σ : ι → S → ℝ) (c τ a : ℝ) :
    upperConfRegion μHat σ c τ a = lowerConfRegion μHat σ c τ (-a) := by rfl

/-- For a finite non-empty index set $\mathcal{M}$, the lower confidence region
$\hat{\mathcal{F}}_c^+(a)$ equals
$\{s \in S : a \leq \min_{i \in \mathcal{M}} \tau^{-1} \hat{g}_n^i(s)\}$. -/
theorem lowerConfRegion_eq_setOf_inf_ge [Fintype ι] [Nonempty ι]
    (μHat σ : ι → S → ℝ) (c τ a : ℝ) :
    lowerConfRegion μHat σ c τ a =
      {s : S | a ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ τ⁻¹ * stdField μHat σ c i s)} := by
  ext s
  simp [mem_lowerConfRegion_iff, Finset.le_inf'_iff]

/-- For a finite non-empty index set $\mathcal{M}$, the upper confidence region
$\hat{\mathcal{F}}_c^-(a)$ equals
$\{s \in S : -a \leq \min_{i \in \mathcal{M}} \tau^{-1} \hat{g}_n^i(s)\}$. -/
theorem upperConfRegion_eq_setOf_inf_ge [Fintype ι] [Nonempty ι]
    (μHat σ : ι → S → ℝ) (c τ a : ℝ) :
    upperConfRegion μHat σ c τ a =
      {s : S | -a ≤ Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ τ⁻¹ * stdField μHat σ c i s)} := by
  ext s
  simp [mem_upperConfRegion_iff, Finset.le_inf'_iff]

/-- For $a \geq 0$ and $\tau > 0$ with $\sigma^i > 0$, the confidence regions sandwich the point
estimate $\hat{\mathcal{F}}_c$:
$\hat{\mathcal{F}}_c^+(a) \subseteq \hat{\mathcal{F}}_c \subseteq \hat{\mathcal{F}}_c^-(a)$. -/
theorem lowerConfRegion_subset_est_subset_upperConfRegion (μHat σ : ι → S → ℝ) (c τ a : ℝ)
    (hσ : ∀ i s, 0 < σ i s) (hτ : 0 < τ) (ha : 0 ≤ a) :
    lowerConfRegion μHat σ c τ a ⊆ conjExcursionSet μHat c ∧
      conjExcursionSet μHat c ⊆ upperConfRegion μHat σ c τ a := by
  rw [conjExcursionSet_eq_stdField_ge_zero μHat σ c hσ]
  constructor
  · intro s hs
    rw [mem_conjExcursionSet_iff]
    intro i
    have h1 : 0 ≤ τ⁻¹ * stdField μHat σ c i s := ha.trans (hs i)
    exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hτ)).1 h1
  · intro s hs i
    have h1 : 0 ≤ stdField μHat σ c i s := (mem_conjExcursionSet_iff.1 hs) i
    exact (neg_nonpos.2 ha).trans (mul_nonneg (inv_pos.2 hτ).le h1)

/-- Monotonicity of confidence regions in the threshold $a$: if $a \leq b$, then
$\hat{\mathcal{F}}_c^+(b) \subseteq \hat{\mathcal{F}}_c^+(a)$ and
$\hat{\mathcal{F}}_c^-(a) \subseteq \hat{\mathcal{F}}_c^-(b)$. -/
theorem confRegion_mono {μHat σ : ι → S → ℝ} {c τ a b : ℝ} (hab : a ≤ b) :
    lowerConfRegion μHat σ c τ b ⊆ lowerConfRegion μHat σ c τ a ∧
      upperConfRegion μHat σ c τ a ⊆ upperConfRegion μHat σ c τ b := by
  exact ⟨fun _ hs i ↦ hab.trans (hs i), fun _ hs i ↦ (neg_le_neg hab).trans (hs i)⟩

/-- Given a continuous field $f : S \to \mathcal{M} \to \mathbb{R}$ representing the CLT error
field $G_n$, the set $\{s \in S : \forall i,\ \tau^{-1} g^i(s) + f(s, i) \geq a\}$. -/
def fieldConfRegion (μ σ : ι → S → ℝ) (c τ a : ℝ) (f : S → ι → ℝ) : Set S :=
  {s : S | ∀ i : ι, a ≤ τ⁻¹ * stdField μ σ c i s + f s i}

/-- Definitional unfolding of `fieldConfRegion`. -/
theorem fieldConfRegion_def (μ σ : ι → S → ℝ) (c τ a : ℝ) (f : S → ι → ℝ) :
    fieldConfRegion μ σ c τ a f =
      {s : S | ∀ i : ι, a ≤ τ⁻¹ * stdField μ σ c i s + f s i} := by rfl

@[simp, grind =]
theorem mem_fieldConfRegion_iff {μ σ : ι → S → ℝ} {c τ a : ℝ} {f : S → ι → ℝ} {s : S} :
    s ∈ fieldConfRegion μ σ c τ a f ↔ ∀ i : ι, a ≤ τ⁻¹ * stdField μ σ c i s + f s i := by rfl

/-- When $f(s, i) = G_n^i(s)$, `lowerConfRegion` equals `fieldConfRegion` at $+a$ and
`upperConfRegion` equals `fieldConfRegion` at $-a$. -/
theorem confRegion_eq_fieldConfRegion (μHat μ σ : ι → S → ℝ) (c τ a : ℝ) (f : S → ι → ℝ)
    (hf : ∀ i s, f s i = stdErrorField μHat μ σ τ i s) :
    lowerConfRegion μHat σ c τ a = fieldConfRegion μ σ c τ a f ∧
      upperConfRegion μHat σ c τ a = fieldConfRegion μ σ c τ (-a) f := by
  constructor <;> ext s <;>
    simp [lowerConfRegion, upperConfRegion, fieldConfRegion, hf,
      inv_mul_stdField_eq_add_stdErrorField μHat μ σ c τ]

/-- The inclusion event set $\mathcal{E}(a) \subseteq C(S, \mathcal{M} \to \mathbb{R})$ consisting
of error fields $f$ for which
$\hat{\mathcal{F}}_c^+(a, f) \subseteq \mathcal{F}_c \subseteq \hat{\mathcal{F}}_c^-(a, f)$. -/
def confInclusionSet [TopologicalSpace S] (μ σ : ι → S → ℝ) (c τ a : ℝ) :
    Set C(S, ι → ℝ) :=
  {f : C(S, ι → ℝ) |
    fieldConfRegion μ σ c τ a f ⊆ conjExcursionSet μ c ∧
      conjExcursionSet μ c ⊆ fieldConfRegion μ σ c τ (-a) f}

/-- Definitional unfolding of `confInclusionSet`. -/
theorem confInclusionSet_def [TopologicalSpace S] (μ σ : ι → S → ℝ) (c τ a : ℝ) :
    confInclusionSet μ σ c τ a =
      {f : C(S, ι → ℝ) |
        fieldConfRegion μ σ c τ a f ⊆ conjExcursionSet μ c ∧
          conjExcursionSet μ c ⊆ fieldConfRegion μ σ c τ (-a) f} := by rfl

@[simp, grind =]
theorem mem_confInclusionSet_iff [TopologicalSpace S] {μ σ : ι → S → ℝ} {c τ a : ℝ}
    {f : C(S, ι → ℝ)} :
    f ∈ confInclusionSet μ σ c τ a ↔
      fieldConfRegion μ σ c τ a f ⊆ conjExcursionSet μ c ∧
        conjExcursionSet μ c ⊆ fieldConfRegion μ σ c τ (-a) f := by rfl

/-- For a non-empty subset $\alpha \subseteq \mathcal{M}$ with proof `hα : α.Nonempty`, the
statistic $\left|\min_{i \in \alpha} f^i(s)\right|$ at location $s \in S$. -/
def minAbsOn (α : Finset ι) (hα : α.Nonempty) (f : S → ι → ℝ) (s : S) : ℝ :=
  |α.inf' hα (fun i ↦ f s i)|

/-- Definitional unfolding of `minAbsOn`. -/
theorem minAbsOn_def (α : Finset ι) (hα : α.Nonempty) (f : S → ι → ℝ) (s : S) :
    minAbsOn α hα f s = |α.inf' hα (fun i ↦ f s i)| := by rfl

/-- The supremum
$\sup_{s \in \partial^\alpha \mathcal{F}_c} \left|\min_{i \in \alpha} G^i(s)\right|$ over the
boundary segment $\partial^\alpha \mathcal{F}_c$. -/
noncomputable def segmentSup (μ : ι → S → ℝ) (c : ℝ) (α : Finset ι) (hα : α.Nonempty)
    (f : S → ι → ℝ) : ℝ :=
  sSup (minAbsOn α hα f '' boundarySegment μ c α)

/-- Definitional unfolding of `segmentSup`. -/
theorem segmentSup_def (μ : ι → S → ℝ) (c : ℝ) (α : Finset ι) (hα : α.Nonempty)
    (f : S → ι → ℝ) :
    segmentSup μ c α hα f = sSup (minAbsOn α hα f '' boundarySegment μ c α) := by rfl

/-- The limiting boundary maximum random variable $H$ of Theorem 2.1:
$$H(G) = \max_{\alpha \in \mathcal{P}^+(\mathcal{M})}
  \left(\sup_{s \in \partial^\alpha \mathcal{F}_c}
    \left|\min_{i \in \alpha} G^i(s)\right|\right).$$ -/
noncomputable def boundaryMaxStat [Fintype ι] [Nonempty ι] (μ : ι → S → ℝ) (c : ℝ)
    (f : S → ι → ℝ) : ℝ :=
  (nonemptyPowerset ι).attach.sup' (nonemptyPowerset_nonempty.attach)
    (fun α ↦ segmentSup μ c α.1 (mem_nonemptyPowerset_iff.1 α.2) f)

/-- Definitional unfolding of `boundaryMaxStat`. -/
theorem boundaryMaxStat_def [Fintype ι] [Nonempty ι] (μ : ι → S → ℝ) (c : ℝ)
    (f : S → ι → ℝ) :
    boundaryMaxStat μ c f =
      (nonemptyPowerset ι).attach.sup' (nonemptyPowerset_nonempty.attach)
        (fun α ↦ segmentSup μ c α.1 (mem_nonemptyPowerset_iff.1 α.2) f) := by rfl

end ConfidenceRegionsAndStatistic

/-! ### Continuity and order properties of the boundary maximum functional $H$ -/

section BoundaryMaxStatProperties

variable {ι S : Type*} [TopologicalSpace S] [CompactSpace S]

private lemma bddAbove_minAbsOn_image (μ : ι → S → ℝ) (c : ℝ) (α : Finset ι) (hα : α.Nonempty)
    (f : C(S, ι → ℝ)) :
    BddAbove (minAbsOn α hα f '' boundarySegment μ c α) := by
  have hcont : Continuous (minAbsOn α hα f) := by
    unfold minAbsOn
    refine continuous_abs.comp ?_
    exact Continuous.finset_inf'_apply hα fun i _ ↦ (continuous_apply i).comp f.continuous
  exact (isCompact_univ.image hcont).bddAbove.mono (image_mono (subset_univ _))

/-- Every segment supremum `segmentSup` is non-negative. -/
theorem segmentSup_nonneg (μ : ι → S → ℝ) (c : ℝ) (α : Finset ι) (hα : α.Nonempty)
    (f : C(S, ι → ℝ)) :
    0 ≤ segmentSup μ c α hα f := by
  unfold segmentSup
  by_cases hne : (boundarySegment μ c α).Nonempty
  · obtain ⟨s, hs⟩ := hne
    exact (abs_nonneg _).trans (le_csSup (bddAbove_minAbsOn_image μ c α hα f) ⟨s, hs, rfl⟩)
  · rw [not_nonempty_iff_eq_empty.1 hne, image_empty, Real.sSup_empty]

variable [Fintype ι]

private lemma abs_inf'_sub_inf'_le (α : Finset ι) (hα : α.Nonempty) (f₁ f₂ : C(S, ι → ℝ))
    (s : S) :
    |minAbsOn α hα f₁ s - minAbsOn α hα f₂ s| ≤ dist f₁ f₂ := by
  unfold minAbsOn
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  have hpoint (g₁ g₂ : C(S, ι → ℝ)) (i : ι) : |g₁ s i - g₂ s i| ≤ dist g₁ g₂ := by
    have h1 : dist (g₁ s i) (g₂ s i) ≤ dist (g₁ s) (g₂ s) := dist_le_pi_dist (g₁ s) (g₂ s) i
    exact h1.trans (ContinuousMap.dist_apply_le_dist s)
  have hle (g₁ g₂ : C(S, ι → ℝ)) :
      α.inf' hα (fun i ↦ g₁ s i) - dist g₁ g₂ ≤ α.inf' hα (fun i ↦ g₂ s i) := by
    rw [Finset.le_inf'_iff]
    intro i hi
    have h1 := (abs_le.1 (hpoint g₁ g₂ i)).2
    have h2 := Finset.inf'_le (fun j ↦ g₁ s j) hi
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have := hle f₂ f₁
    rw [dist_comm] at this
    linarith
  · have := hle f₁ f₂
    linarith

variable [Nonempty ι]

/-- The boundary maximum statistic $H(f)$ is non-negative. -/
theorem boundaryMaxStat_nonneg (μ : ι → S → ℝ) (c : ℝ) (f : C(S, ι → ℝ)) :
    0 ≤ boundaryMaxStat μ c f := by
  have hα : Finset.univ ∈ nonemptyPowerset ι :=
    mem_nonemptyPowerset_iff.2 Finset.univ_nonempty
  refine (segmentSup_nonneg μ c Finset.univ Finset.univ_nonempty f).trans ?_
  exact Finset.le_sup' (fun α : {α // α ∈ nonemptyPowerset ι} ↦
    segmentSup μ c α.1 (mem_nonemptyPowerset_iff.1 α.2) f)
    (Finset.mem_attach _ ⟨Finset.univ, hα⟩)

/-- For $a \geq 0$ and $f \in C(S, \mathcal{M} \to \mathbb{R})$, $H(f) \leq a$ if and only if
$\left|\min_{i \in \alpha} f^i(s)\right| \leq a$ for all $\alpha \in \mathcal{P}^+(\mathcal{M})$
and all $s \in \partial^\alpha \mathcal{F}_c$. -/
theorem boundaryMaxStat_le_iff (μ : ι → S → ℝ) (c : ℝ) (f : C(S, ι → ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    boundaryMaxStat μ c f ≤ a ↔
      ∀ α : Finset ι, ∀ hα : α.Nonempty, ∀ s ∈ boundarySegment μ c α,
        minAbsOn α hα f s ≤ a := by
  rw [boundaryMaxStat, Finset.sup'_le_iff]
  constructor
  · intro h α hα s hs
    have hα_mem : α ∈ nonemptyPowerset ι := mem_nonemptyPowerset_iff.2 hα
    have hseg := h ⟨α, hα_mem⟩ (Finset.mem_attach _ _)
    exact (le_csSup (bddAbove_minAbsOn_image μ c α hα f) ⟨s, hs, rfl⟩).trans hseg
  · intro h ⟨α, hα_mem⟩ _
    have hα := mem_nonemptyPowerset_iff.1 hα_mem
    unfold segmentSup
    by_cases hne : (boundarySegment μ c α).Nonempty
    · rw [csSup_le_iff (bddAbove_minAbsOn_image μ c α hα f) (hne.image _)]
      rintro _ ⟨s, hs, rfl⟩
      exact h α hα s hs
    · rw [not_nonempty_iff_eq_empty.1 hne, image_empty, Real.sSup_empty]
      exact ha

/-- For $a \geq 0$ and $f \in C(S, \mathcal{M} \to \mathbb{R})$, $a < H(f)$ if and only if there
exist $\alpha \in \mathcal{P}^+(\mathcal{M})$ and $s \in \partial^\alpha \mathcal{F}_c$ such that
$a < \left|\min_{i \in \alpha} f^i(s)\right|$. -/
theorem lt_boundaryMaxStat_iff (μ : ι → S → ℝ) (c : ℝ) (f : C(S, ι → ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    a < boundaryMaxStat μ c f ↔
      ∃ α : Finset ι, ∃ hα : α.Nonempty, ∃ s ∈ boundarySegment μ c α,
        a < minAbsOn α hα f s := by
  rw [← not_le, boundaryMaxStat_le_iff μ c f ha]
  push Not
  rfl

/-- The boundary maximum functional $f \mapsto H(f)$ on $C(S, \mathcal{M} \to \mathbb{R})$ satisfies
$|H(f_1) - H(f_2)| \leq \mathrm{dist}(f_1, f_2)$. -/
theorem abs_boundaryMaxStat_sub_le (μ : ι → S → ℝ) (c : ℝ) (f₁ f₂ : C(S, ι → ℝ)) :
    |boundaryMaxStat μ c f₁ - boundaryMaxStat μ c f₂| ≤ dist f₁ f₂ := by
  have hle (g₁ g₂ : C(S, ι → ℝ)) :
      boundaryMaxStat μ c g₁ ≤ boundaryMaxStat μ c g₂ + dist g₁ g₂ := by
    have h0 : 0 ≤ boundaryMaxStat μ c g₂ + dist g₁ g₂ :=
      add_nonneg (boundaryMaxStat_nonneg μ c g₂) dist_nonneg
    rw [boundaryMaxStat_le_iff μ c g₁ h0]
    intro α hα s hs
    have h1 := (abs_le.1 (abs_inf'_sub_inf'_le α hα g₁ g₂ s)).2
    have h2 : minAbsOn α hα g₂ s ≤ boundaryMaxStat μ c g₂ :=
      (boundaryMaxStat_le_iff μ c g₂ (boundaryMaxStat_nonneg μ c g₂)).1 le_rfl α hα s hs
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have := hle f₂ f₁
    rw [dist_comm] at this
    linarith
  · have := hle f₁ f₂
    linarith

/-- The boundary maximum functional $f \mapsto H(f)$ is continuous on
$C(S, \mathcal{M} \to \mathbb{R})$. -/
theorem continuous_boundaryMaxStat (μ : ι → S → ℝ) (c : ℝ) :
    Continuous (fun f : C(S, ι → ℝ) ↦ boundaryMaxStat μ c f) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hgf ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_boundaryMaxStat_sub_le μ c g f).trans_lt hgf

end BoundaryMaxStatProperties

end Papers.arxiv_2201_02743
