module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Frolkina, "All projections of a
   typical Cantor set are Cantor sets", arXiv:2212.02982, https://arxiv.org/abs/2212.02982, DOI:
   https://doi.org/10.1016/j.topol.2020.107192. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.CantorEngelking
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Closeds

import PaperLib.Topology.Dimension.GeneralPosition
import PaperLib.Topology.Hyperspace.ConnectedLimits
import PaperLib.Topology.Hyperspace.Polish

/-!
# Hyperspace Foundations for Cantor Subsets and Cantor Embeddings

Foundational definitions and preliminary lemmas for Olga Frolkina,
*All projections of a typical Cantor set are Cantor sets* (`arXiv:2212.02982v1`),
formalized under standard Lean axioms.

We define orthogonal projections on `EuclideanSpace ℝ (Fin N)` and their induced action on the
Hausdorff hyperspace `TopologicalSpace.NonemptyCompacts`, establish that the hyperspace
`CantorSubsets N` of Cantor subsets of $\mathbb{R}^N$ is a dense $G_\delta$ (hence completely
metrizable and Baire) subspace of `NonemptyCompacts`, prove that the space `CantorEmbeddings N`
of topological embeddings of the ternary Cantor set `cantorSet` into $\mathbb{R}^N$ is a $G_\delta$
(hence completely metrizable and Baire) subspace of `C(cantorSet, EuclideanSpace ℝ (Fin N))`, and
define the $1$-Lipschitz image evaluation map `embeddingImage`.

## Main declarations

- **Orthogonal projections**: `orthProj`, `orthProj_top`, `orthProj_bot`, `range_orthProj`,
  `orthProj_mem`, `orthProj_eq_self_iff`, `lipschitzWith_one_orthProj`, `dist_orthProj_le`,
  `diam_orthProj_image_le`, `orthProjCompacts`, `orthProjCompacts_def`, `coe_orthProjCompacts`,
  `diam_orthProjCompacts_le`, `orthProj_image_ball`, `orthProj_image_closedBall`.
- **Hyperspace of Cantor subsets $\mathcal{C}(\mathbb{R}^N)$**: `CantorSubsets`,
  `instIsEmptyCantorSubsetsZero`, `isGδ_setOf_isCantorSet`,
  `instIsCompletelyMetrizableSpaceCantorSubsets`, `instBaireSpaceCantorSubsets`,
  `isCantorSet_biUnion_of_pairwiseDisjoint`, `exists_cantorSet_subset_ball_parallel`,
  `exists_cantorSet_subset_ball`, `dense_setOf_isCantorSet`, `nonempty_cantorSubsets`.
- **Space of Cantor embeddings $\mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$**:
  `instCompactSpaceCantorSet`, `isCantorSet_cantorSet`, `isCantorSet_range_of_injective`,
  `CantorEmbeddings`, `isEmbedding_cantorSet_iff_injective`, `isGδ_setOf_isEmbedding_cantorSet`,
  `instIsCompletelyMetrizableSpaceCantorEmbeddings`, `instBaireSpaceCantorEmbeddings`,
  `nonempty_cantorEmbeddings`, `embeddingImage`, `embeddingImage_def`, `coe_embeddingImage`,
  `lipschitzWith_one_embeddingImage`, `continuous_embeddingImage`.

## Source correspondence

- `main.tex` (`arXiv:2212.02982v1`):
  - Section 1, hyperspaces $\mathcal{C}(\mathbb{R}^N)$ and $\mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$
    (lines 258–304): `CantorSubsets`, `CantorEmbeddings`, `embeddingImage`,
    `lipschitzWith_one_embeddingImage`, `continuous_embeddingImage`.
  - Section 2 (, lines 393–553): `orthProj`, `orthProjCompacts`,
    `isGδ_setOf_isCantorSet`, `dense_setOf_isCantorSet`, `isGδ_setOf_isEmbedding_cantorSet`.
-/

public section

namespace Papers.arxiv_2212_02982

open Filter Function Metric Set TopologicalSpace Topology
open scoped NNReal

/-! ### 1. Orthogonal Projections on `EuclideanSpace ℝ (Fin N)` and `NonemptyCompacts` -/

section OrthProj

/-- Orthogonal projection $p_L : \mathbb{R}^N \to \mathbb{R}^N$ onto a linear subspace
$L \subseteq \mathbb{R}^N$ as a continuous linear endomorphism. -/
noncomputable abbrev orthProj {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  L.starProjection

/-- Orthogonal projection onto the full space $\top$ is the identity continuous linear map. -/
theorem orthProj_top {N : ℕ} :
    orthProj (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.starProjection_top

/-- Orthogonal projection onto the zero subspace $\bot$ is the zero continuous linear map. -/
theorem orthProj_bot {N : ℕ} :
    orthProj (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) = 0 :=
  Submodule.starProjection_bot

/-- The set-theoretic range of `orthProj L` equals the underlying set of $L$. -/
theorem range_orthProj {N : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Set.range (orthProj L) = (L : Set (EuclideanSpace ℝ (Fin N))) := by
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ L.starProjection_apply_mem y,
    fun hx ↦ ⟨x, L.starProjection_eq_self_iff.mpr hx⟩⟩

/-- For every vector $x \in \mathbb{R}^N$, its orthogonal projection `orthProj L x` belongs to $L$.
-/
theorem orthProj_mem {N : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    orthProj L x ∈ L :=
  L.starProjection_apply_mem x

/-- A vector $x \in \mathbb{R}^N$ is fixed by `orthProj L` if and only if $x \in L$. -/
theorem orthProj_eq_self_iff {N : ℕ} {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {x : EuclideanSpace ℝ (Fin N)} :
    orthProj L x = x ↔ x ∈ L :=
  L.starProjection_eq_self_iff

/-- Orthogonal projection onto $L$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_orthProj {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    LipschitzWith 1 (orthProj L) :=
  L.lipschitzWith_starProjection

/-- Orthogonal projection onto $L$ does not increase Euclidean distance. -/
theorem dist_orthProj_le {N : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (x y : EuclideanSpace ℝ (Fin N)) :
    dist (orthProj L x) (orthProj L y) ≤ dist x y := by
  simpa using (lipschitzWith_one_orthProj L).dist_le_mul x y

/-- Orthogonal projection onto $L$ does not increase the diameter of any bounded subset
$s \subseteq \mathbb{R}^N$. -/
theorem diam_orthProj_image_le {N : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    {s : Set (EuclideanSpace ℝ (Fin N))} (hs : Bornology.IsBounded s) :
    Metric.diam (orthProj L '' s) ≤ Metric.diam s := by
  simpa using (lipschitzWith_one_orthProj L).diam_image_le s hs

/-- Action of orthogonal projection onto $L$ on the hyperspace `NonemptyCompacts` of nonempty
compact subsets of $\mathbb{R}^N$. -/
noncomputable def orthProjCompacts {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :
    TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) :=
  K.map (orthProj L) (orthProj L).continuous

/-- Definitional unfolding of `orthProjCompacts`. -/
theorem orthProjCompacts_def {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :
    orthProjCompacts L K = K.map (orthProj L) (orthProj L).continuous := by
  unfold orthProjCompacts; rfl

/-- Underlying subset of `orthProjCompacts L K`. -/
@[simp, grind =]
theorem coe_orthProjCompacts {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :
    (orthProjCompacts L K : Set (EuclideanSpace ℝ (Fin N))) =
      orthProj L '' (K : Set (EuclideanSpace ℝ (Fin N))) := by
  unfold orthProjCompacts; rfl

/-- Orthogonal projection onto $L$ does not increase the diameter of a nonempty compact subset of
$\mathbb{R}^N$. -/
theorem diam_orthProjCompacts_le {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :
    Metric.diam (orthProjCompacts L K : Set (EuclideanSpace ℝ (Fin N))) ≤
      Metric.diam (K : Set (EuclideanSpace ℝ (Fin N))) := by
  rw [coe_orthProjCompacts]
  exact diam_orthProj_image_le L K.isCompact.isBounded

/-- For $r > 0$, the orthogonal projection onto $L$ maps the open Euclidean ball $O(a, r)$ onto
$O(p_L(a), r) \cap L$. -/
theorem orthProj_image_ball {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (a : EuclideanSpace ℝ (Fin N))
    {r : ℝ} (hr : 0 < r) :
    orthProj L '' Metric.ball a r =
      Metric.ball (orthProj L a) r ∩ (L : Set (EuclideanSpace ℝ (Fin N))) := by
  have hu : orthProj L '' Metric.ball 0 1 =
      Metric.ball 0 1 ∩ (L : Set (EuclideanSpace ℝ (Fin N))) := by
    ext y; simp only [mem_image, Metric.mem_ball, dist_zero_right, mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦
        hxy ▸ ⟨(L.norm_starProjection_apply_le x).trans_lt hx, orthProj_mem L x⟩,
      fun ⟨hy, hyL⟩ ↦ ⟨y, hy, orthProj_eq_self_iff.mpr hyL⟩⟩
  have hball : ∀ c : EuclideanSpace ℝ (Fin N),
      Metric.ball c r = (fun u ↦ c + r • u) '' Metric.ball 0 1 := fun c ↦ by
    ext x; simp only [mem_image, Metric.mem_ball, dist_zero_right]
    refine ⟨fun hx ↦ ⟨r⁻¹ • (x - c), ?_, by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, ← dist_eq_norm, inv_mul_lt_iff₀ hr]
      simpa using hx
    · rintro ⟨u, hu, rfl⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_lt_iff_lt_one_right hr).mpr hu
  have hcomp : (orthProj L ∘ fun u ↦ a + r • u) =
      (fun v ↦ orthProj L a + r • v) ∘ orthProj L := by ext u; simp [map_add, map_smul]
  rw [hball a, ← image_comp, hcomp, image_comp, hu, hball (orthProj L a)]
  ext y; simp only [mem_image, mem_inter_iff, Metric.mem_ball, dist_zero_right, SetLike.mem_coe]
  refine ⟨?_, fun ⟨⟨u, hu, hyu⟩, hyL⟩ ↦ ⟨u, ⟨hu, ?_⟩, hyu⟩⟩
  · rintro ⟨u, ⟨hu, huL⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, L.add_mem (orthProj_mem L a) (L.smul_mem r huL)⟩
  · subst hyu
    have hsmul : r • u ∈ L := by
      simpa using L.sub_mem hyL (orthProj_mem L a)
    simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using L.smul_mem r⁻¹ hsmul

/-- For $r \ge 0$, the orthogonal projection onto $L$ maps the closed Euclidean ball $B(a, r)$ onto
$B(p_L(a), r) \cap L$. -/
theorem orthProj_image_closedBall {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (a : EuclideanSpace ℝ (Fin N))
    {r : ℝ} (hr : 0 ≤ r) :
    orthProj L '' Metric.closedBall a r =
      Metric.closedBall (orthProj L a) r ∩ (L : Set (EuclideanSpace ℝ (Fin N))) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · ext y; simp [orthProj_mem L a]
  · have hu : orthProj L '' Metric.closedBall 0 1 =
        Metric.closedBall 0 1 ∩ (L : Set (EuclideanSpace ℝ (Fin N))) := by
      ext y
      simp only [mem_image, Metric.mem_closedBall, dist_zero_right, mem_inter_iff, SetLike.mem_coe]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦
          hxy ▸ ⟨(L.norm_starProjection_apply_le x).trans hx, orthProj_mem L x⟩,
        fun ⟨hy, hyL⟩ ↦ ⟨y, hy, orthProj_eq_self_iff.mpr hyL⟩⟩
    have hball : ∀ c : EuclideanSpace ℝ (Fin N),
        Metric.closedBall c r = (fun u ↦ c + r • u) '' Metric.closedBall 0 1 := fun c ↦ by
      ext x; simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
      refine ⟨fun hx ↦ ⟨r⁻¹ • (x - c), ?_, by rw [smul_inv_smul₀ hr_pos.ne', add_sub_cancel]⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, ← dist_eq_norm,
          inv_mul_le_iff₀ hr_pos]
        simpa using hx
      · rintro ⟨u, hu, rfl⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
        exact mul_le_of_le_one_right hr_pos.le hu
    have hcomp : (orthProj L ∘ fun u ↦ a + r • u) =
        (fun v ↦ orthProj L a + r • v) ∘ orthProj L := by ext u; simp [map_add, map_smul]
    rw [hball a, ← image_comp, hcomp, image_comp, hu, hball (orthProj L a)]
    ext y
    simp only [mem_image, mem_inter_iff, Metric.mem_closedBall, dist_zero_right, SetLike.mem_coe]
    refine ⟨?_, fun ⟨⟨u, hu, hyu⟩, hyL⟩ ↦ ⟨u, ⟨hu, ?_⟩, hyu⟩⟩
    · rintro ⟨u, ⟨hu, huL⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, L.add_mem (orthProj_mem L a) (L.smul_mem r huL)⟩
    · subst hyu
      have hsmul : r • u ∈ L := by
        simpa using L.sub_mem hyL (orthProj_mem L a)
      simpa [smul_smul, inv_mul_cancel₀ hr_pos.ne'] using L.smul_mem r⁻¹ hsmul

end OrthProj

/-! ### 2. Ternary Cantor Set Compactness and Hyperspace `CantorSubsets N` -/

section CantorSetInstances

/-- The standard middle-thirds Cantor set `cantorSet` is compact as a topological space. -/
scoped instance instCompactSpaceCantorSet : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

/-- The standard middle-thirds Cantor set `cantorSet` satisfies `Descriptive.IsCantorSet`. -/
theorem isCantorSet_cantorSet : Descriptive.IsCantorSet cantorSet :=
  Descriptive.isCantorSet_of_homeomorph_cantorSpace ⟨cantorSetHomeomorphNatToBool⟩

/-- Any continuous injective image of `cantorSet` in a Hausdorff space is a Cantor set. -/
theorem isCantorSet_range_of_injective {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : cantorSet → X} (hf : Continuous f) (hinj : Function.Injective f) :
    Descriptive.IsCantorSet (Set.range f) := by
  let e₀ : cantorSet ≃ Set.range f := Equiv.ofInjective f hinj
  let e : cantorSet ≃ₜ Set.range f :=
    Continuous.homeoOfEquivCompactToT2 (f := e₀) hf.rangeFactorization
  exact Descriptive.isCantorSet_of_homeomorph_cantorSpace
    ⟨e.symm.trans cantorSetHomeomorphNatToBool⟩

end CantorSetInstances

section CantorSubsets

/-- The hyperspace $\mathcal{C}(\mathbb{R}^N)$ of Cantor subsets of $\mathbb{R}^N$, equipped with
the subspace metric and topology inherited from the Hausdorff metric on `NonemptyCompacts`. -/
abbrev CantorSubsets (N : ℕ) : Type :=
  {K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) //
    Descriptive.IsCantorSet (K : Set (EuclideanSpace ℝ (Fin N)))}

/-- In dimension $N = 0$, $\mathbb{R}^0$ is a point and therefore admits no Cantor subsets. -/
scoped instance instIsEmptyCantorSubsetsZero : IsEmpty (CantorSubsets 0) :=
  ⟨fun K ↦ K.2.not_countable (Set.to_countable _)⟩

private lemma preperfect_coe_iff_forall_nat {X : Type*} [MetricSpace X]
    (K : TopologicalSpace.NonemptyCompacts X) :
    Preperfect (K : Set X) ↔
      ∀ m : ℕ, ∀ x ∈ (K : Set X), ∃ y ∈ (K : Set X),
        0 < dist x y ∧ dist x y < 1 / (m + 1 : ℝ) := by
  rw [preperfect_iff_nhds]
  refine ⟨fun h m x hx ↦ ?_, fun h x hx U hU ↦ ?_⟩
  · have hm : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    obtain ⟨y, ⟨hyB, hyK⟩, hyx⟩ :=
      h x hx (Metric.ball x (1 / (m + 1 : ℝ))) (Metric.ball_mem_nhds x hm)
    exact ⟨y, hyK, dist_pos.mpr hyx.symm, by simpa [Metric.mem_ball, dist_comm] using hyB⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨y, hyK, hpos, hlt⟩ := h m x hx
    have hyB : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_comm]
      exact hlt.trans hm
    exact ⟨y, ⟨hball hyB, hyK⟩, (dist_pos.mp hpos).symm⟩

private lemma isOpen_setOf_forall_exists_dist_lt {X : Type*} [MetricSpace X] (m : ℕ) :
    IsOpen {K : TopologicalSpace.NonemptyCompacts X |
      ∀ x ∈ (K : Set X), ∃ y ∈ (K : Set X),
        0 < dist x y ∧ dist x y < 1 / (m + 1 : ℝ)} := by
  rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed fun K K₀ hK_mem htend ↦ ?_
  by_contra hK₀_not
  rw [mem_compl_iff, not_not, mem_ofPred_eq] at hK₀_not
  have hex : ∀ n : ℕ, ∃ x ∈ (K n : Set X),
      ∀ y ∈ (K n : Set X), 0 < dist x y → 1 / (m + 1 : ℝ) ≤ dist x y := fun n ↦ by
    have hn := hK_mem n; rw [mem_compl_iff, mem_ofPred_eq] at hn; push Not at hn; exact hn
  choose x hx_mem hx_iso using hex
  have htend_c : Tendsto (fun n ↦ (K n).toCompacts) atTop (𝓝 K₀.toCompacts) :=
    NonemptyCompacts.continuous_toCompacts.continuousAt.tendsto.comp htend
  have hT_comp : IsCompact (K₀.toCompacts.tailUnion (fun n ↦ (K n).toCompacts) 0) :=
    Compacts.isCompact_tailUnion htend_c 0
  have hx_in_T : ∀ n, x n ∈ K₀.toCompacts.tailUnion (fun n ↦ (K n).toCompacts) 0 :=
    fun n ↦ Compacts.subset_tailUnion_of_le K₀.toCompacts (fun k ↦ (K k).toCompacts)
      (Nat.zero_le n) (hx_mem n)
  obtain ⟨x₀, -, φ, hφ, hx_sub⟩ := hT_comp.tendsto_subseq hx_in_T
  have htend_sub : Tendsto (K ∘ φ) atTop (𝓝 K₀) := htend.comp hφ.tendsto_atTop
  have hx₀_mem : x₀ ∈ (K₀ : Set X) :=
    NonemptyCompacts.mem_of_clusterPt_of_tendsto (.of_le_nhds htend_sub)
      (Eventually.of_forall fun k ↦ hx_mem (φ k)) hx_sub
  obtain ⟨y₀, hy₀_mem, hpos, hlt⟩ := hK₀_not x₀ hx₀_mem
  let δ : ℝ := min (dist x₀ y₀) (1 / (m + 1 : ℝ) - dist x₀ y₀) / 3
  have hδ_pos : 0 < δ := by
    have hsub : 0 < 1 / (m + 1 : ℝ) - dist x₀ y₀ := sub_pos.mpr hlt
    positivity
  have hhd_tend : Tendsto
      (fun k ↦ Metric.hausdorffDist (K (φ k) : Set X) (K₀ : Set X)) atTop (𝓝 0) :=
    NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist.mp htend_sub
  have hev₁ : ∀ᶠ k in atTop, dist (x (φ k)) x₀ < δ := (Metric.tendsto_nhds.mp hx_sub) δ hδ_pos
  have hev₂ : ∀ᶠ k in atTop, Metric.hausdorffDist (K (φ k) : Set X) (K₀ : Set X) < δ := by
    filter_upwards [(Metric.tendsto_nhds.mp hhd_tend) δ hδ_pos] with k hk
    simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hk
  obtain ⟨k, hxk, hhdk⟩ := (hev₁.and hev₂).exists
  have hfin : Metric.hausdorffEDist (K (φ k) : Set X) (K₀ : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (K (φ k)).nonempty K₀.nonempty
      (K (φ k)).isCompact.isBounded K₀.isCompact.isBounded
  obtain ⟨yk, hyk_mem, hyk_dist⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt' hy₀_mem hhdk hfin
  have hlow : 0 < dist (x (φ k)) yk := by
    have htri := dist_triangle4 x₀ (x (φ k)) yk y₀
    have h1 : dist x₀ (x (φ k)) < δ := by rwa [dist_comm]
    have h3 : 3 * δ ≤ dist x₀ y₀ := by
      dsimp [δ]; linarith [min_le_left (dist x₀ y₀) (1 / (m + 1 : ℝ) - dist x₀ y₀)]
    linarith
  have hhigh : dist (x (φ k)) yk < 1 / (m + 1 : ℝ) := by
    have htri := dist_triangle4 (x (φ k)) x₀ y₀ yk
    have h2 : dist y₀ yk < δ := by rwa [dist_comm]
    have h3 : 3 * δ ≤ 1 / (m + 1 : ℝ) - dist x₀ y₀ := by
      dsimp [δ]; linarith [min_le_right (dist x₀ y₀) (1 / (m + 1 : ℝ) - dist x₀ y₀)]
    linarith
  exact not_lt_of_ge (hx_iso (φ k) yk hyk_mem hlow) hhigh

private lemma isTotallyDisconnected_coe_iff_forall_nat {X : Type*} [MetricSpace X]
    (K : TopologicalSpace.NonemptyCompacts X) :
    IsTotallyDisconnected (K : Set X) ↔
      ∀ m : ℕ, ∀ C : TopologicalSpace.NonemptyCompacts X,
        (C : Set X) ⊆ (K : Set X) → IsConnected (C : Set X) →
          Metric.diam (C : Set X) < 1 / (m + 1 : ℝ) := by
  refine ⟨fun htd m C hCK hC ↦ ?_, fun h t htK ht_pre ↦ ?_⟩
  · rw [Metric.diam_subsingleton (htd (C : Set X) hCK hC.isPreconnected)]; positivity
  · rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · exact subsingleton_empty
    · have hcl_sub : closure t ⊆ (K : Set X) := closure_minimal htK K.isCompact.isClosed
      have hcl_comp : IsCompact (closure t) :=
        K.isCompact.of_isClosed_subset isClosed_closure hcl_sub
      let C : TopologicalSpace.NonemptyCompacts X := ⟨⟨closure t, hcl_comp⟩, ht_ne.closure⟩
      have hC_conn : IsConnected (C : Set X) := ⟨ht_ne.closure, ht_pre.closure⟩
      have hdiam_zero : Metric.diam (closure t) = 0 := by
        refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) Metric.diam_nonneg
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        have hlt_m : Metric.diam (closure t) < 1 / (m + 1 : ℝ) := h m C hcl_sub hC_conn
        linarith
      have hcl_ss : (closure t).Subsingleton := fun x hx y hy ↦ by
        have hle := Metric.dist_le_diam_of_mem hcl_comp.isBounded hx hy
        exact dist_le_zero.mp (hdiam_zero ▸ hle)
      exact hcl_ss.anti subset_closure

private lemma isOpen_setOf_connected_diam_lt {X : Type*} [MetricSpace X] (m : ℕ) :
    IsOpen {K : TopologicalSpace.NonemptyCompacts X |
      ∀ C : TopologicalSpace.NonemptyCompacts X,
        (C : Set X) ⊆ (K : Set X) → IsConnected (C : Set X) →
          Metric.diam (C : Set X) < 1 / (m + 1 : ℝ)} := by
  rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed fun K K₀ hK_mem htend ↦ ?_
  rw [mem_compl_iff, mem_ofPred_eq]; push Not
  have hex : ∀ n : ℕ, ∃ C : TopologicalSpace.NonemptyCompacts X,
      (C : Set X) ⊆ (K n : Set X) ∧ IsConnected (C : Set X) ∧
        1 / (m + 1 : ℝ) ≤ Metric.diam (C : Set X) := fun n ↦ by
    have hn := hK_mem n; rw [mem_compl_iff, mem_ofPred_eq] at hn; push Not at hn; exact hn
  choose C hCK hC_conn hC_diam using hex
  have htend_c : Tendsto (fun n ↦ (K n).toCompacts) atTop (𝓝 K₀.toCompacts) :=
    NonemptyCompacts.continuous_toCompacts.continuousAt.tendsto.comp htend
  have hT_comp : IsCompact (K₀.toCompacts.tailUnion (fun n ↦ (K n).toCompacts) 0) :=
    Compacts.isCompact_tailUnion htend_c 0
  have hC_in_T : ∀ n, (C n : Set X) ⊆ K₀.toCompacts.tailUnion (fun n ↦ (K n).toCompacts) 0 :=
    fun n ↦ (hCK n).trans
      (Compacts.subset_tailUnion_of_le K₀.toCompacts (fun k ↦ (K k).toCompacts) (Nat.zero_le n))
  obtain ⟨C₀, φ, -, hC₀_conn, hφ, hC_tend⟩ :=
    NonemptyCompacts.exists_isConnected_subseq_tendsto_hausdorffDist hT_comp hC_in_T
      (Eventually.of_forall hC_conn)
  have hK_sub_tend : Tendsto
      (fun k ↦ Metric.hausdorffDist (K (φ k) : Set X) (K₀ : Set X)) atTop (𝓝 0) :=
    NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist.mp (htend.comp hφ.tendsto_atTop)
  have hC₀_sub : (C₀ : Set X) ⊆ (K₀ : Set X) := by
    intro x hx
    rw [← K₀.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hev₁ : ∀ᶠ k in atTop, Metric.hausdorffDist (C (φ k) : Set X) (C₀ : Set X) < ε / 2 := by
      filter_upwards [(Metric.tendsto_nhds.mp hC_tend) (ε / 2) (half_pos hε)] with k hk
      simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hk
    have hev₂ : ∀ᶠ k in atTop, Metric.hausdorffDist (K (φ k) : Set X) (K₀ : Set X) < ε / 2 := by
      filter_upwards [(Metric.tendsto_nhds.mp hK_sub_tend) (ε / 2) (half_pos hε)] with k hk
      simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hk
    obtain ⟨k, hCk, hKk⟩ := (hev₁.and hev₂).exists
    have hfinC : Metric.hausdorffEDist (C (φ k) : Set X) (C₀ : Set X) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C (φ k)).nonempty C₀.nonempty
        (C (φ k)).isCompact.isBounded C₀.isCompact.isBounded
    have hfinK : Metric.hausdorffEDist (K (φ k) : Set X) (K₀ : Set X) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (K (φ k)).nonempty K₀.nonempty
        (K (φ k)).isCompact.isBounded K₀.isCompact.isBounded
    obtain ⟨y, hyC, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hx hCk hfinC
    obtain ⟨z, hzK₀, hyz⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt (hCK (φ k) hyC) hKk hfinK
    have hxy' : dist x y < ε / 2 := by rwa [dist_comm]
    exact ⟨z, hzK₀, by linarith [dist_triangle x y z]⟩
  have hdiam_le : 1 / (m + 1 : ℝ) ≤ Metric.diam (C₀ : Set X) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hCk⟩ : ∃ k, Metric.hausdorffDist (C (φ k) : Set X) (C₀ : Set X) < ε / 2 := by
      refine ((Metric.tendsto_nhds.mp hC_tend) (ε / 2) (half_pos hε)).exists.imp fun k hk ↦ ?_
      simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hk
    have hfinC : Metric.hausdorffEDist (C (φ k) : Set X) (C₀ : Set X) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C (φ k)).nonempty C₀.nonempty
        (C (φ k)).isCompact.isBounded C₀.isCompact.isBounded
    refine (hC_diam (φ k)).trans (Metric.diam_le_of_forall_dist_le
      (add_nonneg Metric.diam_nonneg hε.le) fun x hx y hy ↦ ?_)
    obtain ⟨x', hx', hxx'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hCk hfinC
    obtain ⟨y', hy', hyy'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hCk hfinC
    have hx'y' : dist x' y' ≤ Metric.diam (C₀ : Set X) :=
      Metric.dist_le_diam_of_mem C₀.isCompact.isBounded hx' hy'
    have hy'y : dist y' y < ε / 2 := by rwa [dist_comm]
    linarith [dist_triangle4 x x' y' y]
  exact ⟨C₀, hC₀_sub, hC₀_conn, hdiam_le⟩

/-- For every ambient dimension $N \in \mathbb{N}$, the Cantor subsets form a $G_\delta$ subset of
`NonemptyCompacts (EuclideanSpace ℝ (Fin N))`. -/
theorem isGδ_setOf_isCantorSet (N : ℕ) :
    IsGδ {K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      Descriptive.IsCantorSet (K : Set (EuclideanSpace ℝ (Fin N)))} := by
  let E := EuclideanSpace ℝ (Fin N)
  let U₁ : ℕ → Set (TopologicalSpace.NonemptyCompacts E) := fun m ↦
    {K | ∀ x ∈ (K : Set E), ∃ y ∈ (K : Set E), 0 < dist x y ∧ dist x y < 1 / (m + 1 : ℝ)}
  let U₂ : ℕ → Set (TopologicalSpace.NonemptyCompacts E) := fun m ↦
    {K | ∀ C : TopologicalSpace.NonemptyCompacts E,
      (C : Set E) ⊆ (K : Set E) → IsConnected (C : Set E) →
        Metric.diam (C : Set E) < 1 / (m + 1 : ℝ)}
  have heq : {K : TopologicalSpace.NonemptyCompacts E | Descriptive.IsCantorSet (K : Set E)} =
      (⋂ m : ℕ, U₁ m) ∩ (⋂ m : ℕ, U₂ m) := by
    ext K
    simp only [mem_ofPred_eq, Descriptive.isCantorSet_iff, mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨_, _, hperf, htd⟩ ↦
      ⟨(preperfect_coe_iff_forall_nat K).mp hperf.acc,
        (isTotallyDisconnected_coe_iff_forall_nat K).mp htd⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨K.nonempty, K.isCompact,
        ⟨K.isCompact.isClosed, (preperfect_coe_iff_forall_nat K).mpr h₁⟩,
        (isTotallyDisconnected_coe_iff_forall_nat K).mpr h₂⟩⟩
  rw [heq]
  exact (IsGδ.iInter_of_isOpen isOpen_setOf_forall_exists_dist_lt).inter
    (IsGδ.iInter_of_isOpen isOpen_setOf_connected_diam_lt)

/-- For every $N \in \mathbb{N}$, `CantorSubsets N` is completely metrizable as a $G_\delta$
subspace of the completely metrizable hyperspace `NonemptyCompacts (EuclideanSpace ℝ (Fin N))`. -/
scoped instance instIsCompletelyMetrizableSpaceCantorSubsets (N : ℕ) :
    IsCompletelyMetrizableSpace (CantorSubsets N) :=
  (isGδ_setOf_isCantorSet N).isCompletelyMetrizableSpace

/-- For every $N \in \mathbb{N}$, `CantorSubsets N` is a Baire space. -/
scoped instance instBaireSpaceCantorSubsets (N : ℕ) : BaireSpace (CantorSubsets N) :=
  inferInstance

/-- Any nonempty finite pairwise disjoint union of Cantor sets in a metric space is a Cantor set.
-/
theorem isCantorSet_biUnion_of_pairwiseDisjoint {X : Type*} [MetricSpace X]
    {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {C : ι → Set X}
    (hC : ∀ i ∈ I, Descriptive.IsCantorSet (C i))
    (hdisj : (I : Set ι).PairwiseDisjoint C) :
    Descriptive.IsCantorSet (⋃ i ∈ I, C i) := by
  classical
  rw [Descriptive.isCantorSet_iff]
  obtain ⟨i₀, hi₀⟩ := hI
  have hcomp : IsCompact (⋃ i ∈ I, C i) :=
    I.finite_toSet.isCompact_biUnion fun i hi ↦ (hC i hi).isCompact
  refine ⟨(hC i₀ hi₀).nonempty.mono (subset_biUnion_of_mem hi₀), hcomp,
    ⟨hcomp.isClosed, ?_⟩, ?_⟩
  · rw [preperfect_iff_nhds]
    intro x hx U hU
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, ⟨hyU, hyCi⟩, hyx⟩ :=
      (preperfect_iff_nhds.mp (hC i hi).preperfect) x hxi U hU
    exact ⟨y, ⟨hyU, mem_iUnion₂.mpr ⟨i, hi, hyCi⟩⟩, hyx⟩
  · intro t ht_sub ht_pre x hx y hy
    have heq_idx : ∀ {a b : ι}, a ∈ I → b ∈ I →
        ∀ {u v : X}, u ∈ t → u ∈ C a → v ∈ t → v ∈ C b → a = b := by
      intro a b ha hb u v hut hua hvt hvb
      by_contra hne
      let B : Set X := ⋃ k ∈ I.erase a, C k
      have hB_comp : IsCompact B :=
        (I.erase a).finite_toSet.isCompact_biUnion
          fun k hk ↦ (hC k (Finset.mem_of_mem_erase hk)).isCompact
      have hAB_disj : Disjoint (C a) B :=
        disjoint_iUnion₂_right.mpr fun k hk ↦
          hdisj ha (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
      obtain ⟨U, V, hU, hV, hCaU, hBV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hC a ha).isCompact hB_comp hAB_disj
      have ht_cov : t ⊆ U ∪ V := fun z hz ↦ by
        obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp (ht_sub hz)
        by_cases hka : k = a
        · exact Or.inl (hCaU (hka ▸ hzk))
        · exact Or.inr (hBV (mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hka, hk⟩, hzk⟩))
      have hvB : v ∈ B := mem_iUnion₂.mpr ⟨b, Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩, hvb⟩
      obtain ⟨z, _, hzU, hzV⟩ :=
        ht_pre U V hU hV ht_cov ⟨u, hut, hCaU hua⟩ ⟨v, hvt, hBV hvB⟩
      exact hUV.notMem_of_mem_left hzU hzV
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht_sub hx)
    have ht_in_Ci : t ⊆ C i := fun z hz ↦ by
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp (ht_sub hz)
      exact (heq_idx hi hk hx hxi hz hzk) ▸ hzk
    exact (hC i hi).isTotallyDisconnected t ht_in_Ci ht_pre hx hy

/-- Inside any open ball $O(a, r) \subseteq \mathbb{R}^N$ ($r > 0$), for every nonzero linear
subspace $L \subseteq \mathbb{R}^N$, there exists a Cantor set $C \subseteq O(a, r)$ whose
orthogonal projection $p_L(C)$ is also a Cantor set. -/
theorem exists_cantorSet_subset_ball_parallel {N : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL : L ≠ ⊥)
    (a : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    ∃ C : Set (EuclideanSpace ℝ (Fin N)),
      Descriptive.IsCantorSet C ∧ C ⊆ Metric.ball a r ∧
        Descriptive.IsCantorSet (orthProj L '' C) := by
  obtain ⟨v, hvL, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : EuclideanSpace ℝ (Fin N) := ‖v‖⁻¹ • v
  have huL : u ∈ L := L.smul_mem ‖v‖⁻¹ hvL
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_norm, inv_mul_cancel₀ hv_norm.ne']
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  let φ : cantorSet → EuclideanSpace ℝ (Fin N) := fun t ↦ a + (r / 2 * (t : ℝ)) • u
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_inj : Function.Injective φ := fun t₁ t₂ heq ↦ Subtype.ext <|
    mul_left_cancel₀ (half_pos hr).ne' (smul_left_injective ℝ hu_ne (add_left_cancel heq))
  refine ⟨Set.range φ, isCantorSet_range_of_injective hφ_cont hφ_inj, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    have ht := cantorSet_subset_unitInterval t.2
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (half_pos hr).le ht.1)]
    linarith [mul_le_mul_of_nonneg_left ht.2 (half_pos hr).le]
  · rw [← Set.range_comp]
    let ψ : cantorSet → EuclideanSpace ℝ (Fin N) := orthProj L ∘ φ
    have hψ_cont : Continuous ψ := (orthProj L).continuous.comp hφ_cont
    have hψ_inj : Function.Injective ψ := fun t₁ t₂ heq ↦ by
      have hcalc : ∀ t : cantorSet, ψ t = orthProj L a + (r / 2 * (t : ℝ)) • u := fun t ↦ by
        simp [ψ, φ, map_add, map_smul, orthProj_eq_self_iff.mpr huL]
      rw [hcalc t₁, hcalc t₂] at heq
      exact Subtype.ext <|
        mul_left_cancel₀ (half_pos hr).ne' (smul_left_injective ℝ hu_ne (add_left_cancel heq))
    exact isCantorSet_range_of_injective hψ_cont hψ_inj

/-- In dimension $N \ge 1$, every open ball $O(a, r) \subseteq \mathbb{R}^N$ ($r > 0$) contains a
Cantor set. -/
theorem exists_cantorSet_subset_ball {N : ℕ} (hN : 1 ≤ N)
    (a : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    ∃ C : Set (EuclideanSpace ℝ (Fin N)),
      Descriptive.IsCantorSet C ∧ C ⊆ Metric.ball a r := by
  have htop_ne : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) ≠ ⊥ := by
    intro hEq
    let i₀ : Fin N := ⟨0, hN⟩
    have hmem : EuclideanSpace.single i₀ (1 : ℝ) ∈
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) := trivial
    rw [hEq, Submodule.mem_bot] at hmem
    have h1 : (1 : ℝ) = 0 := by simpa using congr_fun (congr_arg WithLp.ofLp hmem) i₀
    exact one_ne_zero h1
  obtain ⟨C, hC, hsub, -⟩ := exists_cantorSet_subset_ball_parallel htop_ne a hr
  exact ⟨C, hC, hsub⟩

/-- For $N \ge 1$, the Cantor subsets form a dense subset of the Hausdorff hyperspace
`NonemptyCompacts (EuclideanSpace ℝ (Fin N))`. -/
theorem dense_setOf_isCantorSet {N : ℕ} (hN : 1 ≤ N) :
    Dense {K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      Descriptive.IsCantorSet (K : Set (EuclideanSpace ℝ (Fin N)))} := by
  classical
  rw [Metric.dense_iff]
  intro K ε hε
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨F, hFK, hF_fin, hcov⟩ := K.isCompact.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball (x := x) (ε := ε / 3))
    (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (by positivity)⟩)
  lift F to Finset E using hF_fin
  have hF_ne : F.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    obtain ⟨y, hyF, -⟩ := mem_iUnion₂.mp (hcov hx₀)
    exact ⟨y, hyF⟩
  let P : Finset (E × E) := (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2
  have hex_η : ∃ η : ℝ, 0 < η ∧ η ≤ ε / 3 ∧
      (F : Set E).PairwiseDisjoint (fun x ↦ Metric.ball x η) := by
    by_cases hP : P.Nonempty
    · let m : ℝ := P.inf' hP fun p ↦ dist p.1 p.2
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hP).mpr fun p hp ↦
        dist_pos.mpr (Finset.mem_filter.mp hp).2
      let η : ℝ := min (ε / 3) (m / 2)
      refine ⟨η, by positivity, min_le_left _ _, fun x hx y hy hxy ↦ Metric.ball_disjoint_ball ?_⟩
      have hmemP : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
      linarith [Finset.inf'_le (fun p : E × E ↦ dist p.1 p.2) hmemP, min_le_right (ε / 3) (m / 2)]
    · refine ⟨ε / 3, by positivity, le_rfl, fun x hx y hy hxy ↦ False.elim <|
        hP ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩⟩
  obtain ⟨η, hη_pos, hη_le, hball_disj⟩ := hex_η
  choose C hC_cantor hC_sub using fun x : E ↦ exists_cantorSet_subset_ball hN x hη_pos
  have hC_disj : (F : Set E).PairwiseDisjoint C :=
    fun x hx y hy hxy ↦ (hball_disj hx hy hxy).mono (hC_sub x) (hC_sub y)
  have hU_cantor : Descriptive.IsCantorSet (⋃ x ∈ F, C x) :=
    isCantorSet_biUnion_of_pairwiseDisjoint hF_ne (fun x _ ↦ hC_cantor x) hC_disj
  let K' : TopologicalSpace.NonemptyCompacts E :=
    ⟨⟨⋃ x ∈ F, C x, hU_cantor.isCompact⟩, hU_cantor.nonempty⟩
  refine ⟨K', ?_, hU_cantor⟩
  rw [Metric.mem_ball, TopologicalSpace.NonemptyCompacts.dist_eq]
  have hhd_le : Metric.hausdorffDist (K' : Set E) (K : Set E) ≤ 2 * ε / 3 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro u hu
      obtain ⟨x, hxF, hux⟩ := mem_iUnion₂.mp hu
      exact ⟨x, hFK hxF, by linarith [Metric.mem_ball.mp (hC_sub x hux)]⟩
    · intro z hz
      obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hcov hz)
      obtain ⟨u, hux⟩ := (hC_cantor x).nonempty
      have hxu_lt : dist x u < η := by
        rw [dist_comm]; exact Metric.mem_ball.mp (hC_sub x hux)
      exact ⟨u, mem_iUnion₂.mpr ⟨x, hxF, hux⟩,
        by linarith [Metric.mem_ball.mp hzx, dist_triangle z x u]⟩
  linarith

/-- For $N \ge 1$, the hyperspace `CantorSubsets N` is nonempty. -/
theorem nonempty_cantorSubsets {N : ℕ} (hN : 1 ≤ N) :
    Nonempty (CantorSubsets N) := by
  obtain ⟨C, hC, -⟩ := exists_cantorSet_subset_ball hN 0 zero_lt_one
  exact ⟨⟨⟨⟨C, hC.isCompact⟩, hC.nonempty⟩, hC⟩⟩

end CantorSubsets

/-! ### 3. Space of Cantor Embeddings `CantorEmbeddings N` -/

section CantorEmbeddings

/-- The space $\mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$ of topological embeddings of the ternary
Cantor set `cantorSet` into $\mathbb{R}^N$, equipped with the supremum metric from
`C(cantorSet, EuclideanSpace ℝ (Fin N))`. -/
abbrev CantorEmbeddings (N : ℕ) : Type :=
  {f : C(cantorSet, EuclideanSpace ℝ (Fin N)) // Topology.IsEmbedding f}

/-- Because `cantorSet` is compact and `EuclideanSpace ℝ (Fin N)` is Hausdorff, a continuous map
$f \in C(\mathcal{C}, \mathbb{R}^N)$ is a topological embedding if and only if it is injective. -/
theorem isEmbedding_cantorSet_iff_injective {N : ℕ}
    (f : C(cantorSet, EuclideanSpace ℝ (Fin N))) :
    Topology.IsEmbedding f ↔ Function.Injective f :=
  ⟨Topology.IsEmbedding.injective, fun hinj ↦ (f.continuous.isClosedEmbedding hinj).isEmbedding⟩

/-- For every $N \in \mathbb{N}$, the topological embeddings form a $G_\delta$ subset of
`C(cantorSet, EuclideanSpace ℝ (Fin N))`. -/
theorem isGδ_setOf_isEmbedding_cantorSet (N : ℕ) :
    IsGδ {f : C(cantorSet, EuclideanSpace ℝ (Fin N)) | Topology.IsEmbedding f} := by
  let E := EuclideanSpace ℝ (Fin N)
  let V : ℕ → Set C(cantorSet, E) := fun m ↦
    {f | ∀ x y : cantorSet, 1 / (m + 1 : ℝ) ≤ dist x y → f x ≠ f y}
  have hV_open : ∀ m : ℕ, IsOpen (V m) := fun m ↦ by
    rw [Metric.isOpen_iff]
    intro f₀ hf₀
    let D : Set (cantorSet × cantorSet) := {p | 1 / (m + 1 : ℝ) ≤ dist p.1 p.2}
    have hD_comp : IsCompact D := (isClosed_le continuous_const continuous_dist).isCompact
    rcases D.eq_empty_or_nonempty with hD_emp | hD_ne
    · refine ⟨1, zero_lt_one, fun f _ x y hxy ↦ ?_⟩
      have hmem : (x, y) ∈ D := hxy
      rw [hD_emp] at hmem; exact hmem.elim
    · have hcont_d : Continuous (fun p : cantorSet × cantorSet ↦ dist (f₀ p.1) (f₀ p.2)) :=
        (f₀.continuous.comp continuous_fst).dist (f₀.continuous.comp continuous_snd)
      obtain ⟨p₀, hp₀D, hmin⟩ := hD_comp.exists_isMinOn hD_ne hcont_d.continuousOn
      let δ : ℝ := dist (f₀ p₀.1) (f₀ p₀.2)
      have hδ_pos : 0 < δ := dist_pos.mpr (hf₀ p₀.1 p₀.2 hp₀D)
      refine ⟨δ / 2, half_pos hδ_pos, fun f hf x y hxy heq ↦ ?_⟩
      have hf_lt : dist f f₀ < δ / 2 := Metric.mem_ball.mp hf
      have hx_le : dist (f x) (f₀ x) ≤ dist f f₀ := ContinuousMap.dist_apply_le_dist x
      have hy_le : dist (f y) (f₀ y) ≤ dist f f₀ := ContinuousMap.dist_apply_le_dist y
      have hδ_le : δ ≤ dist (f₀ x) (f₀ y) := isMinOn_iff.mp hmin (x, y) hxy
      have hmid : dist (f x) (f y) = 0 := by rw [heq, dist_self]
      have h1 : dist (f₀ x) (f x) < δ / 2 := by rw [dist_comm]; exact hx_le.trans_lt hf_lt
      have h2 : dist (f y) (f₀ y) < δ / 2 := hy_le.trans_lt hf_lt
      linarith [dist_triangle4 (f₀ x) (f x) (f y) (f₀ y)]
  have heq : {f : C(cantorSet, E) | Topology.IsEmbedding f} = ⋂ m : ℕ, V m := by
    ext f
    rw [mem_ofPred_eq, isEmbedding_cantorSet_iff_injective, mem_iInter]
    refine ⟨fun hinj m x y hxy heq ↦ ?_, fun h x y heq ↦ ?_⟩
    · have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
      exact (dist_pos.mp (hpos.trans_le hxy)) (hinj heq)
    · refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) dist_nonneg)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      have hlt : dist x y < 1 / (m + 1 : ℝ) := by
        by_contra hge; exact h m x y (not_lt.mp hge) heq
      linarith
  rw [heq]
  exact IsGδ.iInter_of_isOpen hV_open

/-- For every $N \in \mathbb{N}$, `CantorEmbeddings N` is completely metrizable. -/
scoped instance instIsCompletelyMetrizableSpaceCantorEmbeddings (N : ℕ) :
    IsCompletelyMetrizableSpace (CantorEmbeddings N) := by
  have : CompleteSpace C(cantorSet, EuclideanSpace ℝ (Fin N)) :=
    (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact cantorSet
      (EuclideanSpace ℝ (Fin N))).completeSpace
      (by rw [Equiv.range_eq_univ]; exact isComplete_univ)
  exact (isGδ_setOf_isEmbedding_cantorSet N).isCompletelyMetrizableSpace

/-- For every $N \in \mathbb{N}$, `CantorEmbeddings N` is a Baire space. -/
scoped instance instBaireSpaceCantorEmbeddings (N : ℕ) : BaireSpace (CantorEmbeddings N) :=
  inferInstance

/-- For $N \ge 1$, the space `CantorEmbeddings N` of Cantor embeddings into $\mathbb{R}^N$ is
nonempty. -/
theorem nonempty_cantorEmbeddings {N : ℕ} (hN : 1 ≤ N) :
    Nonempty (CantorEmbeddings N) := by
  let f : C(cantorSet, EuclideanSpace ℝ (Fin N)) :=
    ⟨fun x ↦ EuclideanSpace.momentCurve N x.1,
      (EuclideanSpace.continuous_momentCurve N).comp continuous_subtype_val⟩
  have hinj : Function.Injective f :=
    (EuclideanSpace.momentCurve_injective hN).comp Subtype.val_injective
  exact ⟨⟨f, (isEmbedding_cantorSet_iff_injective f).mpr hinj⟩⟩

/-- Image evaluation map $\mathcal{E} : \mathrm{Emb}(\mathcal{C}, \mathbb{R}^N) \to
\mathcal{C}(\mathbb{R}^N)$ sending an embedding $f$ to its range $f(\mathcal{C})$. -/
noncomputable def embeddingImage {N : ℕ} (f : CantorEmbeddings N) : CantorSubsets N :=
  ⟨⟨⟨Set.range f.1, isCompact_range f.1.continuous⟩,
      ⟨f.1 ⟨0, zero_mem_cantorSet⟩, mem_range_self _⟩⟩,
    isCantorSet_range_of_injective f.1.continuous f.2.injective⟩

/-- Definitional unfolding of `embeddingImage`. -/
theorem embeddingImage_def {N : ℕ} (f : CantorEmbeddings N) :
    embeddingImage f =
      ⟨⟨⟨Set.range f.1, isCompact_range f.1.continuous⟩,
          ⟨f.1 ⟨0, zero_mem_cantorSet⟩, mem_range_self _⟩⟩,
        isCantorSet_range_of_injective f.1.continuous f.2.injective⟩ := by
  unfold embeddingImage; rfl

/-- Underlying subset in $\mathbb{R}^N$ of `embeddingImage f`. -/
@[simp, grind =]
theorem coe_embeddingImage {N : ℕ} (f : CantorEmbeddings N) :
    ((embeddingImage f :
      TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :
        Set (EuclideanSpace ℝ (Fin N))) = Set.range f.1 := by
  unfold embeddingImage; rfl

/-- The evaluation map `embeddingImage` from `CantorEmbeddings N` to `CantorSubsets N` is
$1$-Lipschitz. -/
theorem lipschitzWith_one_embeddingImage {N : ℕ} :
    LipschitzWith 1 (embeddingImage (N := N)) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul]
  change dist (embeddingImage f).1 (embeddingImage g).1 ≤ dist f.1 g.1
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, coe_embeddingImage, coe_embeddingImage]
  refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨g.1 x, mem_range_self x, ContinuousMap.dist_apply_le_dist x⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨f.1 x, mem_range_self x, ?_⟩
    rw [dist_comm]; exact ContinuousMap.dist_apply_le_dist x

/-- The evaluation map `embeddingImage` from `CantorEmbeddings N` to `CantorSubsets N` is
continuous. -/
@[fun_prop]
theorem continuous_embeddingImage {N : ℕ} :
    Continuous (embeddingImage (N := N)) :=
  lipschitzWith_one_embeddingImage.continuous

end CantorEmbeddings

end Papers.arxiv_2212_02982
