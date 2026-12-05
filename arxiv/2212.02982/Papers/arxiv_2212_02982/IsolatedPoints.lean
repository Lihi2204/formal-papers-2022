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

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2212_02982.Projections

import PaperLib.Topology.Hyperspace.ConnectedLimits
import Mathlib.Data.Nat.Nth

/-!
# One-Point and Isolated-Point Projections of Cantor Sets

Formalization of Statements 1.4 and 1.5 of Olga Frolkina,
*All projections of a typical Cantor set are Cantor sets* (`arXiv:2212.02982v1`),
under standard Lean axioms.

We prove that in the hyperspace `CantorSubsets N` of Cantor subsets of $\mathbb{R}^N$
($N \ge 1$):
1. The set `onePointProjSet N` of Cantor sets having a one-point orthogonal projection onto
   some nonzero linear subspace is closed and nowhere dense.
2. The set `isolatedPointProjSet N` of Cantor sets admitting a nonzero linear subspace onto
   which the projection has cardinality greater than $1$ and contains an isolated point is a
   meagre $F_\sigma$ subset (a countable union of closed nowhere dense layers
   `isolatedPointProjLayer N k`), hence its complement is a dense $G_\delta$ subset.

## Main declarations

- **One-point projections (Statement 1.4)**: `onePointProjSet`, `onePointProjSet_def`,
  `mem_onePointProjSet_iff`, `mem_onePointProjSet_iff_ncard_eq_one`,
  `isClosed_onePointProjSet`, `isNowhereDense_onePointProjSet`, `statement_one_point`.
- **Isolated-point projections (Statement 1.5)**: `isolatedPointProjSet`,
  `isolatedPointProjSet_def`, `mem_isolatedPointProjSet_iff`,
  `mem_isolatedPointProjSet_iff_exists_dist`, `mem_isolatedPointProjSet_iff_subspace_isOpen`,
  `isolatedPointProjLayer`, `isolatedPointProjLayer_def`, `mem_isolatedPointProjLayer_iff`,
  `isolatedPointProjSet_eq_iUnion`, `isClosed_isolatedPointProjLayer`,
  `isNowhereDense_isolatedPointProjLayer`, `isMeagre_isolatedPointProjSet`,
  `isGδ_compl_isolatedPointProjSet`, `statement_isolated_point`.

## Source correspondence

- `main.tex` (`arXiv:2212.02982v1`):
  - Section 1, Statement 1.4 (, lines 333–346; proof lines 731–805):
    `onePointProjSet`, `isClosed_onePointProjSet`, `isNowhereDense_onePointProjSet`,
    `statement_one_point`.
  - Section 1, Statement 1.5 (, lines 349–361; proof lines 807–1042):
    `isolatedPointProjSet`, `isolatedPointProjLayer`, `isolatedPointProjSet_eq_iUnion`,
    `isClosed_isolatedPointProjLayer`, `isNowhereDense_isolatedPointProjLayer`,
    `isMeagre_isolatedPointProjSet`, `isGδ_compl_isolatedPointProjSet`,
    `statement_isolated_point`.
-/

public section

namespace Papers.arxiv_2212_02982

open Filter Function Metric Set TopologicalSpace Topology
open scoped NNReal Papers.arxiv_2212_02982

/-! ### 1. Shared Metric, Hausdorff, and Grassmannian Compactness Helpers -/

section Helpers

private noncomputable def ofEuclideanSubmodule {N ℓ : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hL : Module.finrank ℝ L = ℓ) :
    TauCeti.finiteGrassmannian ℝ ℓ N :=
  ⟨L.map (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap, by
    rw [LinearEquiv.finrank_map_eq]
    exact hL⟩

private lemma toEuclidean_ofEuclideanSubmodule {N ℓ : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hL : Module.finrank ℝ L = ℓ) :
    (ofEuclideanSubmodule L hL).toEuclidean = L := by
  ext x
  rw [TauCeti.finiteGrassmannian.mem_toEuclidean]
  change WithLp.ofLp x ∈ L.map (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap ↔ x ∈ L
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have hxy : y = x := by
    apply (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).injective
    exact hyx
  exact hxy ▸ hy

private lemma toEuclidean_ne_bot_of_one_le {N ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (V : TauCeti.finiteGrassmannian ℝ ℓ N) : V.toEuclidean ≠ ⊥ := by
  intro hbot
  have hfin := V.finrank_toEuclidean
  rw [hbot, finrank_bot] at hfin
  omega

private lemma exists_subseq_tendsto_grassmannian {N : ℕ}
    {L : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL : ∀ n, L n ≠ ⊥) :
    ∃ (ℓ : ℕ) (_ : 1 ≤ ℓ) (V₀ : TauCeti.finiteGrassmannian ℝ ℓ N) (φ : ℕ → ℕ)
      (V : ℕ → TauCeti.finiteGrassmannian ℝ ℓ N),
      StrictMono φ ∧ (∀ k, (V k).toEuclidean = L (φ k)) ∧ Tendsto V atTop (𝓝 V₀) := by
  have hmem : ∀ n : ℕ, Module.finrank ℝ (L n) ∈ Finset.Icc 1 N := fun n ↦ by
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have hzero : Module.finrank ℝ (L n) = 0 := by omega
      exact hL n (Submodule.finrank_eq_zero.mp hzero)
    · simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (L n)
  let f : ℕ → Finset.Icc 1 N := fun n ↦ ⟨Module.finrank ℝ (L n), hmem n⟩
  obtain ⟨⟨ℓ, hℓ_mem⟩, hinf⟩ := Finite.exists_infinite_fiber f
  have hℓ : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem).1
  let S : Set ℕ := f ⁻¹' {⟨ℓ, hℓ_mem⟩}
  have hS_inf : S.Infinite := Set.infinite_coe_iff.mp hinf
  let ψ : ℕ → ℕ := Nat.nth (· ∈ S)
  have hψ_mono : StrictMono ψ := Nat.nth_strictMono hS_inf
  have hψ_dim : ∀ k : ℕ, Module.finrank ℝ (L (ψ k)) = ℓ := fun k ↦ by
    have hk : ψ k ∈ S := Nat.nth_mem_of_infinite hS_inf k
    exact congrArg Subtype.val hk
  let V₁ : ℕ → TauCeti.finiteGrassmannian ℝ ℓ N :=
    fun k ↦ ofEuclideanSubmodule (L (ψ k)) (hψ_dim k)
  let e := TauCeti.finiteGrassmannian.withGapHomeomorph (𝕜 := ℝ) (r := ℓ) (N := N)
  let W₁ : ℕ → TauCeti.finiteGrassmannian.WithGap ℝ ℓ N := fun k ↦ e.symm (V₁ k)
  obtain ⟨W₀, -, θ, hθ_mono, hW_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := W₁) (fun _ ↦ mem_univ _)
  have hV_tend : Tendsto (fun k ↦ V₁ (θ k)) atTop (𝓝 (e W₀)) := by
    have hcomp := e.continuous.continuousAt.tendsto.comp hW_tend
    simpa [Function.comp_def, W₁] using hcomp
  refine ⟨ℓ, hℓ, e W₀, ψ ∘ θ, fun k ↦ V₁ (θ k), hψ_mono.comp hθ_mono, fun k ↦ ?_, hV_tend⟩
  exact toEuclidean_ofEuclideanSubmodule (L (ψ (θ k))) (hψ_dim (θ k))

private lemma subsingleton_of_tendsto_hausdorffDist_subsingleton {X : Type*} [MetricSpace X]
    {A : ℕ → TopologicalSpace.NonemptyCompacts X}
    {B : TopologicalSpace.NonemptyCompacts X}
    (htend : Tendsto A atTop (𝓝 B))
    (hss : ∀ n, (A n : Set X).Subsingleton) :
    (B : Set X).Subsingleton := by
  have hhd : Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) (B : Set X)) atTop (𝓝 0) :=
    TopologicalSpace.NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist.mp htend
  intro x hx y hy
  refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) dist_nonneg)
  have hev : ∀ᶠ n in atTop, Metric.hausdorffDist (A n : Set X) (B : Set X) < ε / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hhd) (ε / 2) (half_pos hε)] with n hn
    simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hn
  obtain ⟨n, hn⟩ := hev.exists
  have hfin : Metric.hausdorffEDist (A n : Set X) (B : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (A n).nonempty B.nonempty
      (A n).isCompact.isBounded B.isCompact.isBounded
  obtain ⟨x', hx', hxx'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hx hn hfin
  obtain ⟨y', hy', hyy'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy hn hfin
  have hxy' : x' = y' := hss n hx' hy'
  subst hxy'
  have h1 : dist x x' < ε / 2 := by rwa [dist_comm]
  linarith [dist_triangle x x' y]

private lemma le_diam_of_tendsto_hausdorffDist {X : Type*} [MetricSpace X]
    {A : ℕ → TopologicalSpace.NonemptyCompacts X}
    {B : TopologicalSpace.NonemptyCompacts X}
    {c : ℝ}
    (htend : Tendsto A atTop (𝓝 B))
    (hc : ∀ n, c ≤ Metric.diam (A n : Set X)) :
    c ≤ Metric.diam (B : Set X) := by
  have hhd : Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set X) (B : Set X)) atTop (𝓝 0) :=
    TopologicalSpace.NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist.mp htend
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, Metric.hausdorffDist (A n : Set X) (B : Set X) < ε / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hhd) (ε / 2) (half_pos hε)] with n hn
    simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hn
  obtain ⟨n, hn⟩ := hev.exists
  have hfin : Metric.hausdorffEDist (A n : Set X) (B : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (A n).nonempty B.nonempty
      (A n).isCompact.isBounded B.isCompact.isBounded
  refine (hc n).trans (Metric.diam_le_of_forall_dist_le
    (add_nonneg Metric.diam_nonneg hε.le) fun x hx y hy ↦ ?_)
  obtain ⟨x', hx', hxx'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hn hfin
  obtain ⟨y', hy', hyy'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hn hfin
  have hx'y' : dist x' y' ≤ Metric.diam (B : Set X) :=
    Metric.dist_le_diam_of_mem B.isCompact.isBounded hx' hy'
  have hy'y : dist y' y < ε / 2 := by rwa [dist_comm]
  linarith [dist_triangle4 x x' y' y]

private lemma exists_pos_pairwiseDisjoint_ball {E : Type*} [MetricSpace E]
    (A : Finset E) :
    ∃ r > 0, (A : Set E).PairwiseDisjoint (fun a ↦ Metric.ball a r) := by
  classical
  let P : Finset (E × E) := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2
  by_cases hP : P.Nonempty
  · let m : ℝ := P.inf' hP fun p ↦ dist p.1 p.2
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hP).mpr fun p hp ↦
      dist_pos.mpr (Finset.mem_filter.mp hp).2
    refine ⟨m / 2, half_pos hm_pos, fun x hx y hy hxy ↦ Metric.ball_disjoint_ball ?_⟩
    have hmemP : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
    linarith [Finset.inf'_le (fun p : E × E ↦ dist p.1 p.2) hmemP]
  · refine ⟨1, zero_lt_one, fun x hx y hy hxy ↦ False.elim <|
      hP ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩⟩⟩

private lemma exists_pos_forall_ball_subset_ball {E : Type*} [MetricSpace E]
    {ι : Type*} {I : Finset ι} {c : ι → E} {r : ℝ} {K : ι → Set E}
    (hK_comp : ∀ i ∈ I, IsCompact (K i))
    (hK_ne : ∀ i ∈ I, (K i).Nonempty)
    (hK_sub : ∀ i ∈ I, K i ⊆ Metric.ball (c i) r) :
    ∃ δ > 0, ∀ i ∈ I, ∀ x ∈ K i, ∀ y : E, dist y x < δ → y ∈ Metric.ball (c i) r := by
  classical
  by_cases hI : I.Nonempty
  · have hex : ∀ i : I, ∃ m : ℝ, m < r ∧ ∀ x ∈ K i.1, dist x (c i.1) ≤ m := fun i ↦ by
      have hcont : Continuous (fun x : E ↦ dist x (c i.1)) :=
        continuous_dist.comp (continuous_id.prodMk continuous_const)
      obtain ⟨x₀, hx₀K, hmax⟩ :=
        (hK_comp i.1 i.2).exists_isMaxOn (hK_ne i.1 i.2) hcont.continuousOn
      exact ⟨dist x₀ (c i.1), Metric.mem_ball.mp (hK_sub i.1 i.2 hx₀K), fun x hx ↦ hmax hx⟩
    choose m hm_lt hm_ge using hex
    have hI_att : I.attach.Nonempty := Finset.attach_nonempty_iff.mpr hI
    let δ : ℝ := I.attach.inf' hI_att fun i ↦ r - m i
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hI_att).mpr fun i _ ↦ sub_pos.mpr (hm_lt i)
    refine ⟨δ, hδ_pos, fun i hi x hx y hyx ↦ ?_⟩
    have hδ_le : δ ≤ r - m ⟨i, hi⟩ :=
      Finset.inf'_le (fun j : I ↦ r - m j) (Finset.mem_attach I ⟨i, hi⟩)
    have hxc : dist x (c i) ≤ m ⟨i, hi⟩ := hm_ge ⟨i, hi⟩ x hx
    rw [Metric.mem_ball]
    linarith [dist_triangle y x (c i)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    subst hI
    exact ⟨1, zero_lt_one, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩

private lemma hausdorffDist_triangle_of_compact {E : Type*} [MetricSpace E]
    {A B C : Set E}
    (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty)
    (hC : IsCompact C) (hCne : C.Nonempty) :
    Metric.hausdorffDist A C ≤ Metric.hausdorffDist A B + Metric.hausdorffDist B C := by
  have hAB : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hA.isBounded hB.isBounded
  have hBC : Metric.hausdorffEDist B C ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hBne hCne hB.isBounded hC.isBounded
  rw [Metric.hausdorffDist, Metric.hausdorffDist, Metric.hausdorffDist,
    ← ENNReal.toReal_add hAB hBC]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAB, hBC⟩)
    (Metric.hausdorffEDist_triangle (s := A) (t := B) (u := C))

private lemma dist_orthProj_grassmannian_le {N ℓ : ℕ}
    (V W : TauCeti.finiteGrassmannian ℝ ℓ N)
    (x y : EuclideanSpace ℝ (Fin N)) :
    dist (orthProj V.toEuclidean x) (orthProj W.toEuclidean y) ≤
      dist x y + TauCeti.finiteGrassmannian.gapDist V W * ‖y‖ := by
  have h1 : dist (orthProj V.toEuclidean x) (orthProj V.toEuclidean y) ≤ dist x y :=
    dist_orthProj_le V.toEuclidean x y
  have h2 : dist (orthProj V.toEuclidean y) (orthProj W.toEuclidean y) ≤
      TauCeti.finiteGrassmannian.gapDist V W * ‖y‖ := by
    rw [dist_eq_norm]
    have hsub : orthProj V.toEuclidean y - orthProj W.toEuclidean y =
        (TauCeti.finiteGrassmannian.starProjectionMap V -
          TauCeti.finiteGrassmannian.starProjectionMap W) y := by
      rw [sub_apply,
        TauCeti.finiteGrassmannian.starProjectionMap_def,
        TauCeti.finiteGrassmannian.starProjectionMap_def]
    rw [hsub, TauCeti.finiteGrassmannian.gapDist_eq_norm_sub]
    exact ContinuousLinearMap.le_opNorm _ y
  linarith [dist_triangle (orthProj V.toEuclidean x) (orthProj V.toEuclidean y)
    (orthProj W.toEuclidean y)]

end Helpers

/-! ### 2. Statement 1.4: Cantor Sets with a One-Point Projection -/

section OnePointProjection

/-- The subset $\mathcal{D} \subseteq \mathcal{C}(\mathbb{R}^N)$ of Cantor sets $X$ whose
orthogonal projection $p_L(X)$ onto some nonzero linear subspace $L \subseteq \mathbb{R}^N$ is a
singleton. -/
def onePointProjSet (N : ℕ) : Set (CantorSubsets N) :=
  {X | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
    L ≠ ⊥ ∧ (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).Subsingleton}

/-- Definitional unfolding of `onePointProjSet`. -/
theorem onePointProjSet_def (N : ℕ) :
    onePointProjSet N =
      {X : CantorSubsets N | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧ (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).Subsingleton} := by
  unfold onePointProjSet; rfl

/-- Membership characterization for `onePointProjSet`. -/
@[simp, grind =]
theorem mem_onePointProjSet_iff {N : ℕ} {X : CantorSubsets N} :
    X ∈ onePointProjSet N ↔
      ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧ (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).Subsingleton := by
  unfold onePointProjSet; rfl

/-- Equivalent cardinality characterization of `onePointProjSet`: since every $X \in
\mathcal{C}(\mathbb{R}^N)$ is nonempty, `(orthProj L '' X).Subsingleton` is equivalent to
`(orthProj L '' X).ncard = 1`. -/
theorem mem_onePointProjSet_iff_ncard_eq_one {N : ℕ} {X : CantorSubsets N} :
    X ∈ onePointProjSet N ↔
      ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧ (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).ncard = 1 := by
  rw [mem_onePointProjSet_iff]
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ ?_
  rw [Set.ncard_eq_one]
  refine ⟨fun hss ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ Set.subsingleton_singleton⟩
  obtain ⟨x, hx⟩ := X.1.nonempty
  refine ⟨orthProj L x, Set.Subset.antisymm (fun z hz ↦ ?_) ?_⟩
  · exact Set.mem_singleton_iff.mpr (hss hz (Set.mem_image_of_mem _ hx))
  · exact Set.singleton_subset_iff.mpr (Set.mem_image_of_mem _ hx)

/-- The set `onePointProjSet N` of Cantor sets admitting a one-point projection onto some nonzero
linear subspace is closed in `CantorSubsets N`. -/
theorem isClosed_onePointProjSet (N : ℕ) : IsClosed (onePointProjSet N) := by
  refine IsSeqClosed.isClosed fun X X₀ hX htend ↦ ?_
  have hex : ∀ n : ℕ, ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      L ≠ ⊥ ∧ (orthProj L '' ((X n).1 : Set (EuclideanSpace ℝ (Fin N)))).Subsingleton :=
    fun n ↦ mem_onePointProjSet_iff.mp (hX n)
  choose L hL_ne hL_ss using hex
  obtain ⟨ℓ, hℓ, V₀, φ, V, hφ, hV_eq, hV_tend⟩ := exists_subseq_tendsto_grassmannian hL_ne
  have hX_tend : Tendsto (fun k ↦ (X (φ k)).1) atTop (𝓝 X₀.1) :=
    (continuous_subtype_val.continuousAt.tendsto.comp htend).comp hφ.tendsto_atTop
  have hproj_tend : Tendsto (fun k ↦ orthProjCompacts (V k).toEuclidean (X (φ k)).1) atTop
      (𝓝 (orthProjCompacts V₀.toEuclidean X₀.1)) :=
    (continuous_orthProjCompacts_grassmannian N ℓ).continuousAt.tendsto.comp
      (hX_tend.prodMk_nhds hV_tend)
  have hss_proj : (orthProjCompacts V₀.toEuclidean X₀.1 :
      Set (EuclideanSpace ℝ (Fin N))).Subsingleton :=
    subsingleton_of_tendsto_hausdorffDist_subsingleton hproj_tend fun k ↦ by
      rw [coe_orthProjCompacts, hV_eq k]
      exact hL_ss (φ k)
  rw [coe_orthProjCompacts] at hss_proj
  exact mem_onePointProjSet_iff.mpr ⟨V₀.toEuclidean, toEuclidean_ne_bot_of_one_le hℓ V₀, hss_proj⟩

private lemma exists_ball_disjoint_onePointProjSet {N : ℕ} (hN : 1 ≤ N)
    (X : CantorSubsets N) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : CantorSubsets N, ∃ δ > 0, dist K X < ε ∧
      ∀ Y : CantorSubsets N, dist Y K < δ → Y ∉ onePointProjSet N := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨A, hA_ne, hA_card, hA_gp, hXA⟩ :=
    exists_finset_inGeneralPosition_hausdorffDist_lt hN (half_pos hε) X.1
  obtain ⟨r₁, hr₁_pos, hr₁_gp⟩ :=
    exists_pos_forall_inGeneralPosition_of_dist_lt (setInGeneralPosition_iff.mp hA_gp)
  obtain ⟨r₂, hr₂_pos, hr₂_disj⟩ := exists_pos_pairwiseDisjoint_ball A
  let r : ℝ := min (ε / 2) (min r₁ r₂)
  have hr_pos : 0 < r := lt_min (half_pos hε) (lt_min hr₁_pos hr₂_pos)
  have hr_le_eps : r ≤ ε / 2 := min_le_left _ _
  have hr_le_r₁ : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_r₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  choose C hC_cantor hC_sub using fun a : E ↦ exists_cantorSet_subset_ball hN a hr_pos
  have hC_disj : (A : Set E).PairwiseDisjoint C := fun a ha b hb hab ↦
    (hr₂_disj ha hb hab).mono
      ((hC_sub a).trans (Metric.ball_subset_ball hr_le_r₂))
      ((hC_sub b).trans (Metric.ball_subset_ball hr_le_r₂))
  let K_set : Set E := ⋃ a ∈ A, C a
  have hK_cantor : Descriptive.IsCantorSet K_set :=
    isCantorSet_biUnion_of_pairwiseDisjoint hA_ne (fun a _ ↦ hC_cantor a) hC_disj
  let K : CantorSubsets N := ⟨⟨⟨K_set, hK_cantor.isCompact⟩, hK_cantor.nonempty⟩, hK_cantor⟩
  have hKA_le : Metric.hausdorffDist K_set (A : Set E) ≤ r := by
    refine Metric.hausdorffDist_le_of_mem_dist hr_pos.le ?_ ?_
    · intro x hx
      obtain ⟨a, haA, hxC⟩ := mem_iUnion₂.mp hx
      exact ⟨a, haA, (Metric.mem_ball.mp (hC_sub a hxC)).le⟩
    · intro a haA
      obtain ⟨x, hxC⟩ := (hC_cantor a).nonempty
      have hax : dist a x < r := by rw [dist_comm]; exact Metric.mem_ball.mp (hC_sub a hxC)
      exact ⟨x, mem_iUnion₂.mpr ⟨a, haA, hxC⟩, hax.le⟩
  have hKX_lt : dist K X < ε := by
    change dist K.1 X.1 < ε
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    change Metric.hausdorffDist K_set (X.1 : Set E) < ε
    have htri := hausdorffDist_triangle_of_compact hK_cantor.isCompact hK_cantor.nonempty
      A.finite_toSet.isCompact hA_ne.to_set X.1.isCompact X.1.nonempty
    rw [Metric.hausdorffDist_comm (s := (A : Set E)) (t := (X.1 : Set E))] at htri
    linarith
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := exists_pos_forall_ball_subset_ball
    (I := A) (c := id) (r := r) (K := C)
    (fun a _ ↦ (hC_cantor a).isCompact) (fun a _ ↦ (hC_cantor a).nonempty)
    (fun a _ ↦ hC_sub a)
  refine ⟨K, δ, hδ_pos, hKX_lt, fun Y hYK hY_mem ↦ ?_⟩
  rw [mem_onePointProjSet_iff] at hY_mem
  obtain ⟨L, hL_ne, hL_ss⟩ := hY_mem
  have hhd_YK : Metric.hausdorffDist (Y.1 : Set E) K_set < δ := by
    rw [Subtype.dist_eq, TopologicalSpace.NonemptyCompacts.dist_eq] at hYK
    exact hYK
  have hfin_YK : Metric.hausdorffEDist (Y.1 : Set E) K_set ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded Y.1.nonempty hK_cantor.nonempty
      Y.1.isCompact.isBounded hK_cantor.isCompact.isBounded
  have hex_b : ∀ a : A, ∃ b ∈ (Y.1 : Set E), b ∈ Metric.ball a.1 r := fun a ↦ by
    obtain ⟨x, hxC⟩ := (hC_cantor a.1).nonempty
    have hxK : x ∈ K_set := mem_iUnion₂.mpr ⟨a.1, a.2, hxC⟩
    obtain ⟨b, hbY, hbx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hxK hhd_YK hfin_YK
    exact ⟨b, hbY, hδ_sub a.1 a.2 x hxC b hbx⟩
  choose b hb_mem hb_ball using hex_b
  have hb_gp : EuclideanSpace.InGeneralPosition b :=
    hr₁_gp b fun a ↦ (Metric.mem_ball.mp (hb_ball a)).trans_le hr_le_r₁
  obtain ⟨a₀, ha₀A⟩ := hA_ne
  let y₀ : E := orthProj L (b ⟨a₀, ha₀A⟩)
  have hfilt_eq : (Finset.univ.filter fun a : A ↦ orthProj L (b a) = y₀) = Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hL_ss (Set.mem_image_of_mem _ (hb_mem a))
      (Set.mem_image_of_mem _ (hb_mem ⟨a₀, ha₀A⟩))
  have hcard_le : (Finset.univ.filter fun a : A ↦ orthProj L (b a) = y₀).card ≤ N :=
    card_filter_orthProj_eq_le hb_gp hL_ne y₀
  rw [hfilt_eq, Finset.card_univ, Fintype.card_coe] at hcard_le
  omega

/-- For $N \ge 1$, `onePointProjSet N` is nowhere dense in `CantorSubsets N`. -/
theorem isNowhereDense_onePointProjSet {N : ℕ} (hN : 1 ≤ N) :
    IsNowhereDense (onePointProjSet N) := by
  rw [(isClosed_onePointProjSet N).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro X hX_int
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX_int)
  obtain ⟨K, δ, hδ, hKX, havoid⟩ := exists_ball_disjoint_onePointProjSet hN X hε
  exact havoid K (by simpa using hδ) (hball (Metric.mem_ball.mpr hKX))

/-- For $N \ge 1$, the set `onePointProjSet N` of Cantor sets in $\mathbb{R}^N$ having a one-point
projection onto some nonzero linear subspace is closed and nowhere dense in `CantorSubsets N`. -/
theorem statement_one_point {N : ℕ} (hN : 1 ≤ N) :
    IsClosed (onePointProjSet N) ∧ IsNowhereDense (onePointProjSet N) :=
  ⟨isClosed_onePointProjSet N, isNowhereDense_onePointProjSet hN⟩

end OnePointProjection

/-! ### 3. Statement 1.5: Cantor Sets with an Isolated Point in a Nontrivial Projection -/

section IsolatedPointProjection

/-- The subset $\mathcal{I} \subseteq \mathcal{C}(\mathbb{R}^N)$ of Cantor sets $X$ admitting a
nonzero linear subspace $L \subseteq \mathbb{R}^N$ such that $p_L(X)$ has cardinality $> 1$ and
contains an isolated point. -/
def isolatedPointProjSet (N : ℕ) : Set (CantorSubsets N) :=
  {X | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
    L ≠ ⊥ ∧
    (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).Nontrivial ∧
    ∃ y ∈ orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N))),
      ∃ U : Set (EuclideanSpace ℝ (Fin N)),
        IsOpen U ∧ U ∩ (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) = {y}}

/-- Definitional unfolding of `isolatedPointProjSet`. -/
theorem isolatedPointProjSet_def (N : ℕ) :
    isolatedPointProjSet N =
      {X : CantorSubsets N | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧
        (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).Nontrivial ∧
        ∃ y ∈ orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N))),
          ∃ U : Set (EuclideanSpace ℝ (Fin N)),
            IsOpen U ∧ U ∩ (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) = {y}} := by
  unfold isolatedPointProjSet; rfl

/-- Membership characterization for `isolatedPointProjSet`. -/
@[simp, grind =]
theorem mem_isolatedPointProjSet_iff {N : ℕ} {X : CantorSubsets N} :
    X ∈ isolatedPointProjSet N ↔
      ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧
        (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).Nontrivial ∧
        ∃ y ∈ orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N))),
          ∃ U : Set (EuclideanSpace ℝ (Fin N)),
            IsOpen U ∧ U ∩ (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) = {y} := by
  unfold isolatedPointProjSet; rfl

/-- Metric separation characterization of `isolatedPointProjSet`. -/
theorem mem_isolatedPointProjSet_iff_exists_dist {N : ℕ} {X : CantorSubsets N} :
    X ∈ isolatedPointProjSet N ↔
      ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧
        (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).Nontrivial ∧
        ∃ x ∈ (X.1 : Set (EuclideanSpace ℝ (Fin N))), ∃ δ > 0,
          ∀ z ∈ (X.1 : Set (EuclideanSpace ℝ (Fin N))),
            orthProj L z ≠ orthProj L x → δ ≤ dist (orthProj L x) (orthProj L z) := by
  rw [mem_isolatedPointProjSet_iff]
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨_, ⟨x, hxX, rfl⟩, U, hU_open, hU_eq⟩
    have hxU : orthProj L x ∈ U := by
      have hmem : orthProj L x ∈ U ∩ (orthProj L '' (X.1 : Set _)) := by
        rw [hU_eq]; exact Set.mem_singleton _
      exact hmem.1
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open (orthProj L x) hxU
    refine ⟨x, hxX, δ, hδ_pos, fun z hzX hne ↦ ?_⟩
    by_contra hlt
    have hz_ball : orthProj L z ∈ Metric.ball (orthProj L x) δ := by
      rw [Metric.mem_ball, dist_comm]; exact lt_of_not_ge hlt
    have hz_inter : orthProj L z ∈ U ∩ (orthProj L '' (X.1 : Set _)) :=
      ⟨hball hz_ball, Set.mem_image_of_mem _ hzX⟩
    rw [hU_eq, Set.mem_singleton_iff] at hz_inter
    exact hne hz_inter
  · rintro ⟨x, hxX, δ, hδ_pos, hsep⟩
    refine ⟨orthProj L x, Set.mem_image_of_mem _ hxX, Metric.ball (orthProj L x) δ,
      Metric.isOpen_ball, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨hball, z, hzX, rfl⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hle := hsep z hzX hne
      rw [Metric.mem_ball, dist_comm] at hball
      linarith
    · rw [Set.singleton_subset_iff]
      exact ⟨Metric.mem_ball_self hδ_pos, Set.mem_image_of_mem _ hxX⟩

/-- Subspace-topology and extended-cardinality characterization of `isolatedPointProjSet`:
`(orthProj L '' X).Nontrivial` is equivalent to `1 < (orthProj L '' X).encard`, and the isolation
condition is equivalent to `{y}` being open in the subspace topology on `orthProj L '' X`. -/
theorem mem_isolatedPointProjSet_iff_subspace_isOpen {N : ℕ} {X : CantorSubsets N} :
    X ∈ isolatedPointProjSet N ↔
      ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧
        1 < (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).encard ∧
        ∃ y : (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))),
          IsOpen ({y} : Set (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N))))) := by
  rw [mem_isolatedPointProjSet_iff]
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ ?_
  rw [Set.one_lt_encard_iff_nontrivial]
  refine and_congr_right fun _ ↦ ?_
  let S : Set (EuclideanSpace ℝ (Fin N)) := orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))
  constructor
  · rintro ⟨y, hyS, U, hU_open, hU_eq⟩
    refine ⟨⟨y, hyS⟩, isOpen_induced_iff.mpr ⟨U, hU_open, ?_⟩⟩
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    constructor
    · intro hzU
      have hz_in : (z : EuclideanSpace ℝ (Fin N)) ∈ U ∩ S := ⟨hzU, z.2⟩
      rw [hU_eq, Set.mem_singleton_iff] at hz_in
      exact hz_in
    · intro hzy
      have hy_in : y ∈ U ∩ S := by rw [hU_eq]; exact Set.mem_singleton _
      exact hzy.symm ▸ hy_in.1
  · rintro ⟨⟨y, hyS⟩, hy_open⟩
    obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hy_open
    refine ⟨y, hyS, U, hU_open, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzU, hzS⟩
      have hmem : (⟨z, hzS⟩ : S) ∈ Subtype.val ⁻¹' U := hzU
      rw [hU_pre, Set.mem_singleton_iff] at hmem
      exact congrArg Subtype.val hmem
    · rintro hzy
      subst hzy
      have hmem : (⟨z, hyS⟩ : S) ∈ Subtype.val ⁻¹' U := by
        rw [hU_pre]; exact Set.mem_singleton _
      exact ⟨hmem, hyS⟩

/-- The $k$-th quantitative layer $\mathcal{I}_{k+1} \subseteq \mathcal{C}(\mathbb{R}^N)$ of Cantor
sets admitting a nonzero linear subspace $L$ with nontrivial projection $p_L(X)$ and a point
$x \in X$ whose image $p_L(x)$ lies at distance at least $\frac{1}{k+1}$ from
$p_L(X) \setminus \{p_L(x)\}$. -/
def isolatedPointProjLayer (N k : ℕ) : Set (CantorSubsets N) :=
  {X | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
    L ≠ ⊥ ∧
    (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).Nontrivial ∧
    ∃ x ∈ (X.1 : Set (EuclideanSpace ℝ (Fin N))),
      ∀ y ∈ (X.1 : Set (EuclideanSpace ℝ (Fin N))),
        orthProj L y ≠ orthProj L x →
          1 / (k + 1 : ℝ) ≤ dist (orthProj L x) (orthProj L y)}

/-- Definitional unfolding of `isolatedPointProjLayer`. -/
theorem isolatedPointProjLayer_def (N k : ℕ) :
    isolatedPointProjLayer N k =
      {X : CantorSubsets N | ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧
        (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).Nontrivial ∧
        ∃ x ∈ (X.1 : Set (EuclideanSpace ℝ (Fin N))),
          ∀ y ∈ (X.1 : Set (EuclideanSpace ℝ (Fin N))),
            orthProj L y ≠ orthProj L x →
              1 / (k + 1 : ℝ) ≤ dist (orthProj L x) (orthProj L y)} := by
  unfold isolatedPointProjLayer; rfl

/-- Membership characterization for `isolatedPointProjLayer`. -/
@[simp, grind =]
theorem mem_isolatedPointProjLayer_iff {N k : ℕ} {X : CantorSubsets N} :
    X ∈ isolatedPointProjLayer N k ↔
      ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
        L ≠ ⊥ ∧
        (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))).Nontrivial ∧
        ∃ x ∈ (X.1 : Set (EuclideanSpace ℝ (Fin N))),
          ∀ y ∈ (X.1 : Set (EuclideanSpace ℝ (Fin N))),
            orthProj L y ≠ orthProj L x →
              1 / (k + 1 : ℝ) ≤ dist (orthProj L x) (orthProj L y) := by
  unfold isolatedPointProjLayer; rfl

/-- The set `isolatedPointProjSet N` is the countable union of the layers
`isolatedPointProjLayer N k`. -/
theorem isolatedPointProjSet_eq_iUnion (N : ℕ) :
    isolatedPointProjSet N = ⋃ k : ℕ, isolatedPointProjLayer N k := by
  ext X
  rw [mem_isolatedPointProjSet_iff_exists_dist, Set.mem_iUnion]
  constructor
  · rintro ⟨L, hL_ne, hL_nt, x, hxX, δ, hδ_pos, hsep⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
    exact ⟨k, mem_isolatedPointProjLayer_iff.mpr
      ⟨L, hL_ne, hL_nt, x, hxX, fun y hyX hne ↦ hk.le.trans (hsep y hyX hne)⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨L, hL_ne, hL_nt, x, hxX, hsep⟩ := mem_isolatedPointProjLayer_iff.mp hk
    exact ⟨L, hL_ne, hL_nt, x, hxX, 1 / (k + 1 : ℝ), by positivity, hsep⟩

/-- Each quantitative layer `isolatedPointProjLayer N k` is closed in `CantorSubsets N`. -/
theorem isClosed_isolatedPointProjLayer (N k : ℕ) :
    IsClosed (isolatedPointProjLayer N k) := by
  refine IsSeqClosed.isClosed fun X X₀ hX htend ↦ ?_
  let E := EuclideanSpace ℝ (Fin N)
  have hex : ∀ n : ℕ, ∃ L : Submodule ℝ E,
      L ≠ ⊥ ∧
      (orthProj L '' ((X n).1 : Set E)).Nontrivial ∧
      ∃ x ∈ ((X n).1 : Set E),
        ∀ y ∈ ((X n).1 : Set E),
          orthProj L y ≠ orthProj L x →
            1 / (k + 1 : ℝ) ≤ dist (orthProj L x) (orthProj L y) :=
    fun n ↦ mem_isolatedPointProjLayer_iff.mp (hX n)
  choose L hL_ne hL_nt x hx_mem hx_iso using hex
  obtain ⟨ℓ, hℓ, V₀, φ₁, V, hφ₁, hV_eq, hV_tend⟩ := exists_subseq_tendsto_grassmannian hL_ne
  have hX₁_tend : Tendsto (fun m ↦ (X (φ₁ m)).1) atTop (𝓝 X₀.1) :=
    (continuous_subtype_val.continuousAt.tendsto.comp htend).comp hφ₁.tendsto_atTop
  have hX₁_comp_tend : Tendsto (fun m ↦ (X (φ₁ m)).1.toCompacts) atTop (𝓝 X₀.1.toCompacts) :=
    NonemptyCompacts.continuous_toCompacts.continuousAt.tendsto.comp hX₁_tend
  have hT_comp : IsCompact (X₀.1.toCompacts.tailUnion (fun m ↦ (X (φ₁ m)).1.toCompacts) 0) :=
    Compacts.isCompact_tailUnion hX₁_comp_tend 0
  have hx_in_T : ∀ m, x (φ₁ m) ∈ X₀.1.toCompacts.tailUnion (fun j ↦ (X (φ₁ j)).1.toCompacts) 0 :=
    fun m ↦ Compacts.subset_tailUnion_of_le X₀.1.toCompacts
      (fun j ↦ (X (φ₁ j)).1.toCompacts) (Nat.zero_le m) (hx_mem (φ₁ m))
  obtain ⟨x₀, -, φ₂, hφ₂, hx_tend⟩ := hT_comp.tendsto_subseq hx_in_T
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  let W : ℕ → TauCeti.finiteGrassmannian ℝ ℓ N := V ∘ φ₂
  have hX_sub : Tendsto (fun m ↦ (X (φ m)).1) atTop (𝓝 X₀.1) :=
    hX₁_tend.comp hφ₂.tendsto_atTop
  have hW_sub : Tendsto W atTop (𝓝 V₀) := hV_tend.comp hφ₂.tendsto_atTop
  have hx₀_mem : x₀ ∈ (X₀.1 : Set E) :=
    NonemptyCompacts.mem_of_clusterPt_of_tendsto (.of_le_nhds hX_sub)
      (Eventually.of_forall fun m ↦ hx_mem (φ m)) hx_tend
  have hproj_tend : Tendsto (fun m ↦ orthProjCompacts (W m).toEuclidean (X (φ m)).1) atTop
      (𝓝 (orthProjCompacts V₀.toEuclidean X₀.1)) :=
    (continuous_orthProjCompacts_grassmannian N ℓ).continuousAt.tendsto.comp
      (hX_sub.prodMk_nhds hW_sub)
  have hdiam_ge : ∀ m : ℕ, 1 / (k + 1 : ℝ) ≤
      Metric.diam (orthProjCompacts (W m).toEuclidean (X (φ m)).1 : Set E) := fun m ↦ by
    dsimp only [W, φ, Function.comp_apply]
    rw [coe_orthProjCompacts, hV_eq (φ₂ m)]
    obtain ⟨z, hz_mem, hz_ne⟩ := (hL_nt (φ₁ (φ₂ m))).exists_ne
      (orthProj (L (φ₁ (φ₂ m))) (x (φ₁ (φ₂ m))))
    obtain ⟨y, hyX, rfl⟩ := hz_mem
    have hsep := hx_iso (φ₁ (φ₂ m)) y hyX hz_ne
    have hle := Metric.dist_le_diam_of_mem
      ((X (φ₁ (φ₂ m))).1.isCompact.image (orthProj (L (φ₁ (φ₂ m)))).continuous).isBounded
      (Set.mem_image_of_mem _ (hx_mem (φ₁ (φ₂ m)))) (Set.mem_image_of_mem _ hyX)
    exact hsep.trans hle
  have hdiam_lim : 1 / (k + 1 : ℝ) ≤ Metric.diam (orthProj V₀.toEuclidean '' (X₀.1 : Set E)) := by
    simpa only [coe_orthProjCompacts] using le_diam_of_tendsto_hausdorffDist hproj_tend hdiam_ge
  have hnt_lim : (orthProj V₀.toEuclidean '' (X₀.1 : Set E)).Nontrivial := by
    by_contra hnot
    have hss : (orthProj V₀.toEuclidean '' (X₀.1 : Set E)).Subsingleton :=
      Set.not_nontrivial_iff.mp hnot
    have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    linarith [Metric.diam_subsingleton hss]
  refine mem_isolatedPointProjLayer_iff.mpr
    ⟨V₀.toEuclidean, toEuclidean_ne_bot_of_one_le hℓ V₀, hnt_lim, x₀, hx₀_mem, fun y hyX₀ hne ↦ ?_⟩
  by_contra hlt
  have hlt' : dist (orthProj V₀.toEuclidean x₀) (orthProj V₀.toEuclidean y) < 1 / (k + 1 : ℝ) :=
    lt_of_not_ge hlt
  have hd_pos : 0 < dist (orthProj V₀.toEuclidean x₀) (orthProj V₀.toEuclidean y) :=
    dist_pos.mpr hne.symm
  let d : ℝ := dist (orthProj V₀.toEuclidean x₀) (orthProj V₀.toEuclidean y)
  let ε : ℝ := min d (1 / (k + 1 : ℝ) - d) / 3
  have hε_pos : 0 < ε := by
    have hsub : 0 < 1 / (k + 1 : ℝ) - d := sub_pos.mpr hlt'
    positivity
  have hgap_tend : Tendsto (fun m ↦ TauCeti.finiteGrassmannian.gapDist (W m) V₀) atTop (𝓝 0) := by
    have hcont : Continuous (fun V : TauCeti.finiteGrassmannian ℝ ℓ N ↦
        TauCeti.finiteGrassmannian.gapDist V V₀) :=
      TauCeti.finiteGrassmannian.continuous_gapDist.comp (continuous_id.prodMk continuous_const)
    simpa [Function.comp_def, TauCeti.finiteGrassmannian.gapDist_self] using
      hcont.continuousAt.tendsto.comp hW_sub
  have hhd_X : Tendsto (fun m ↦ Metric.hausdorffDist ((X (φ m)).1 : Set E) (X₀.1 : Set E))
      atTop (𝓝 0) :=
    NonemptyCompacts.tendsto_iff_tendsto_hausdorffDist.mp hX_sub
  have hev_x : ∀ᶠ m in atTop, dist (x (φ m)) x₀ < ε / 2 :=
    (Metric.tendsto_nhds.mp hx_tend) (ε / 2) (half_pos hε_pos)
  have hev_hd : ∀ᶠ m in atTop,
      Metric.hausdorffDist ((X (φ m)).1 : Set E) (X₀.1 : Set E) < ε / 2 := by
    filter_upwards [(Metric.tendsto_nhds.mp hhd_X) (ε / 2) (half_pos hε_pos)] with m hm
    simpa [Real.dist_eq, abs_of_nonneg Metric.hausdorffDist_nonneg] using hm
  have hev_gx : ∀ᶠ m in atTop, TauCeti.finiteGrassmannian.gapDist (W m) V₀ * ‖x₀‖ < ε / 2 := by
    have ht : Tendsto (fun m ↦ TauCeti.finiteGrassmannian.gapDist (W m) V₀ * ‖x₀‖) atTop (𝓝 0) := by
      simpa using hgap_tend.mul_const ‖x₀‖
    filter_upwards [(Metric.tendsto_nhds.mp ht) (ε / 2) (half_pos hε_pos)] with m hm
    simpa [Real.dist_eq,
      abs_of_nonneg (TauCeti.finiteGrassmannian.gapDist_nonneg (W m) V₀)] using hm
  have hev_gy : ∀ᶠ m in atTop, TauCeti.finiteGrassmannian.gapDist (W m) V₀ * ‖y‖ < ε / 2 := by
    have ht : Tendsto (fun m ↦ TauCeti.finiteGrassmannian.gapDist (W m) V₀ * ‖y‖) atTop (𝓝 0) := by
      simpa using hgap_tend.mul_const ‖y‖
    filter_upwards [(Metric.tendsto_nhds.mp ht) (ε / 2) (half_pos hε_pos)] with m hm
    simpa [Real.dist_eq,
      abs_of_nonneg (TauCeti.finiteGrassmannian.gapDist_nonneg (W m) V₀)] using hm
  obtain ⟨m, ⟨⟨hxm, hhdm⟩, hgx⟩, hgy⟩ := (((hev_x.and hev_hd).and hev_gx).and hev_gy).exists
  have hfin_X : Metric.hausdorffEDist ((X (φ m)).1 : Set E) (X₀.1 : Set E) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (X (φ m)).1.nonempty X₀.1.nonempty
      (X (φ m)).1.isCompact.isBounded X₀.1.isCompact.isBounded
  obtain ⟨ym, hym_mem, hym_dist⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hyX₀ hhdm hfin_X
  have hpx_lt : dist (orthProj (W m).toEuclidean (x (φ m))) (orthProj V₀.toEuclidean x₀) < ε := by
    linarith [dist_orthProj_grassmannian_le (W m) V₀ (x (φ m)) x₀]
  have hpy_lt : dist (orthProj (W m).toEuclidean ym) (orthProj V₀.toEuclidean y) < ε := by
    linarith [dist_orthProj_grassmannian_le (W m) V₀ ym y]
  have hlow : 0 < dist (orthProj (W m).toEuclidean (x (φ m))) (orthProj (W m).toEuclidean ym) := by
    have htri := dist_triangle4 (orthProj V₀.toEuclidean x₀)
      (orthProj (W m).toEuclidean (x (φ m))) (orthProj (W m).toEuclidean ym)
      (orthProj V₀.toEuclidean y)
    have h1 : dist (orthProj V₀.toEuclidean x₀) (orthProj (W m).toEuclidean (x (φ m))) < ε := by
      rwa [dist_comm]
    have h3 : 3 * ε ≤ d := by
      dsimp [ε]; linarith [min_le_left d (1 / (k + 1 : ℝ) - d)]
    linarith
  have hhigh : dist (orthProj (W m).toEuclidean (x (φ m))) (orthProj (W m).toEuclidean ym) <
      1 / (k + 1 : ℝ) := by
    have htri := dist_triangle4 (orthProj (W m).toEuclidean (x (φ m)))
      (orthProj V₀.toEuclidean x₀) (orthProj V₀.toEuclidean y) (orthProj (W m).toEuclidean ym)
    have h2 : dist (orthProj V₀.toEuclidean y) (orthProj (W m).toEuclidean ym) < ε := by
      rwa [dist_comm]
    have h3 : 3 * ε ≤ 1 / (k + 1 : ℝ) - d := by
      dsimp [ε]; linarith [min_le_right d (1 / (k + 1 : ℝ) - d)]
    linarith
  have hWm_eq : (W m).toEuclidean = L (φ m) := hV_eq (φ₂ m)
  rw [hWm_eq] at hlow hhigh
  exact not_lt_of_ge (hx_iso (φ m) ym hym_mem (dist_pos.mp hlow).symm) hhigh

private lemma exists_ball_disjoint_isolatedPointProjLayer {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (X : CantorSubsets N) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : CantorSubsets N, ∃ δ > 0, dist K X < ε ∧
      ∀ Y : CantorSubsets N, dist Y K < δ → Y ∉ isolatedPointProjLayer N k := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨A, hA_ne, -, -, hXA⟩ :=
    exists_finset_inGeneralPosition_hausdorffDist_lt hN (half_pos hε) X.1
  obtain ⟨r_disj, hr_disj_pos, hr_disj⟩ := exists_pos_pairwiseDisjoint_ball A
  let r : ℝ := min (min (ε / 2) (1 / (2 * (k + 1 : ℝ)))) r_disj
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hε) (by positivity)) hr_disj_pos
  have hr_le_eps : r ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_k : 2 * r ≤ 1 / (k + 1 : ℝ) := by
    have h1 : r ≤ 1 / (2 * (k + 1 : ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    calc
      2 * r ≤ 2 * (1 / (2 * (k + 1 : ℝ))) := by linarith
      _ = 1 / (k + 1 : ℝ) := by field_simp
  have hr_le_disj : r ≤ r_disj := min_le_right _ _
  have hA_ball_disj : (A : Set E).PairwiseDisjoint (fun a ↦ Metric.ball a r) :=
    fun a ha b hb hab ↦ (hr_disj ha hb hab).mono
      (Metric.ball_subset_ball hr_le_disj) (Metric.ball_subset_ball hr_le_disj)
  choose p hp_gp hp_dist using fun a : A ↦
    EuclideanSpace.exists_inGeneralPosition_dist_lt (fun _ : Fin (N + 1) ↦ a.1) hr_pos
  let q : A × Fin (N + 1) → E := fun aj ↦ p aj.1 aj.2
  have hq_inj : Function.Injective q := by
    rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ hEq
    change p a₁ j₁ = p a₂ j₂ at hEq
    have h1 : p a₁ j₁ ∈ Metric.ball a₁.1 r := Metric.mem_ball.mpr (hp_dist a₁ j₁)
    have h2 : p a₂ j₂ ∈ Metric.ball a₂.1 r := Metric.mem_ball.mpr (hp_dist a₂ j₂)
    have ha_eq : a₁ = a₂ := by
      by_contra hne
      have hdisj := hA_ball_disj a₁.2 a₂.2 (fun h ↦ hne (Subtype.ext h))
      exact hdisj.notMem_of_mem_left h1 (hEq ▸ h2)
    subst ha_eq
    exact Prod.ext rfl ((hp_gp a₁).injective hN hEq)
  have hI_ne : (Finset.univ : Finset (A × Fin (N + 1))).Nonempty := by
    obtain ⟨a₀, ha₀A⟩ := hA_ne
    exact ⟨(⟨a₀, ha₀A⟩, ⟨0, Nat.succ_pos N⟩), Finset.mem_univ _⟩
  let ρ_in : ℝ := (Finset.univ : Finset (A × Fin (N + 1))).inf' hI_ne
    fun aj ↦ r - dist (p aj.1 aj.2) aj.1.1
  have hρ_in_pos : 0 < ρ_in := (Finset.lt_inf'_iff hI_ne).mpr fun aj _ ↦
    sub_pos.mpr (hp_dist aj.1 aj.2)
  obtain ⟨ρ_disj, hρ_disj_pos, hρ_disj⟩ :=
    exists_pos_pairwiseDisjoint_ball (Finset.univ.image q)
  choose ρ_gp hρ_gp_pos hρ_gp using fun a : A ↦
    exists_pos_forall_inGeneralPosition_of_dist_lt (hp_gp a)
  have hA_univ_ne : (Finset.univ : Finset A).Nonempty := by
    obtain ⟨a₀, ha₀A⟩ := hA_ne
    exact ⟨⟨a₀, ha₀A⟩, Finset.mem_univ _⟩
  let ρ_gp_min : ℝ := (Finset.univ : Finset A).inf' hA_univ_ne ρ_gp
  have hρ_gp_min_pos : 0 < ρ_gp_min :=
    (Finset.lt_inf'_iff hA_univ_ne).mpr fun a _ ↦ hρ_gp_pos a
  let ρ : ℝ := min (min ρ_in ρ_disj) ρ_gp_min
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ_in_pos hρ_disj_pos) hρ_gp_min_pos
  have hρ_le_in : ∀ aj : A × Fin (N + 1), ρ ≤ r - dist (p aj.1 aj.2) aj.1.1 := fun aj ↦
    ((min_le_left _ _).trans (min_le_left _ _)).trans
      (Finset.inf'_le (fun u : A × Fin (N + 1) ↦ r - dist (p u.1 u.2) u.1.1) (Finset.mem_univ aj))
  have hρ_le_disj : ρ ≤ ρ_disj := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_le_gp : ∀ a : A, ρ ≤ ρ_gp a := fun a ↦
    (min_le_right _ _).trans (Finset.inf'_le ρ_gp (Finset.mem_univ a))
  have hball_sub_r : ∀ aj : A × Fin (N + 1), Metric.ball (q aj) ρ ⊆ Metric.ball aj.1.1 r :=
    fun aj x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle x (q aj) aj.1.1, hρ_le_in aj]
  choose C hC_cantor hC_sub using fun aj : A × Fin (N + 1) ↦
    exists_cantorSet_subset_ball hN (q aj) hρ_pos
  have hC_disj : ((Finset.univ : Finset (A × Fin (N + 1))) : Set (A × Fin (N + 1))).PairwiseDisjoint
      C := fun u _ v _ huv ↦ by
    have hq_ne : q u ≠ q v := fun h ↦ huv (hq_inj h)
    have hdisj := hρ_disj (Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ u)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ v))) hq_ne
    exact hdisj.mono ((hC_sub u).trans (Metric.ball_subset_ball hρ_le_disj))
      ((hC_sub v).trans (Metric.ball_subset_ball hρ_le_disj))
  let K_set : Set E := ⋃ aj ∈ (Finset.univ : Finset (A × Fin (N + 1))), C aj
  have hK_cantor : Descriptive.IsCantorSet K_set :=
    isCantorSet_biUnion_of_pairwiseDisjoint hI_ne (fun aj _ ↦ hC_cantor aj) hC_disj
  let K : CantorSubsets N := ⟨⟨⟨K_set, hK_cantor.isCompact⟩, hK_cantor.nonempty⟩, hK_cantor⟩
  have hKA_le : Metric.hausdorffDist K_set (A : Set E) ≤ r := by
    refine Metric.hausdorffDist_le_of_mem_dist hr_pos.le ?_ ?_
    · intro x hx
      obtain ⟨aj, -, hxC⟩ := mem_iUnion₂.mp hx
      exact ⟨aj.1.1, aj.1.2, (Metric.mem_ball.mp (hball_sub_r aj (hC_sub aj hxC))).le⟩
    · intro a haA
      let aj : A × Fin (N + 1) := (⟨a, haA⟩, ⟨0, Nat.succ_pos N⟩)
      obtain ⟨x, hxC⟩ := (hC_cantor aj).nonempty
      have hax : dist a x < r := by
        rw [dist_comm]; exact Metric.mem_ball.mp (hball_sub_r aj (hC_sub aj hxC))
      exact ⟨x, mem_iUnion₂.mpr ⟨aj, Finset.mem_univ aj, hxC⟩, hax.le⟩
  have hKX_lt : dist K X < ε := by
    change dist K.1 X.1 < ε
    rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    change Metric.hausdorffDist K_set (X.1 : Set E) < ε
    have htri := hausdorffDist_triangle_of_compact hK_cantor.isCompact hK_cantor.nonempty
      A.finite_toSet.isCompact hA_ne.to_set X.1.isCompact X.1.nonempty
    rw [Metric.hausdorffDist_comm (s := (A : Set E)) (t := (X.1 : Set E))] at htri
    linarith
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := exists_pos_forall_ball_subset_ball
    (I := (Finset.univ : Finset (A × Fin (N + 1)))) (c := q) (r := ρ) (K := C)
    (fun aj _ ↦ (hC_cantor aj).isCompact) (fun aj _ ↦ (hC_cantor aj).nonempty)
    (fun aj _ ↦ hC_sub aj)
  refine ⟨K, δ, hδ_pos, hKX_lt, fun Y hYK hY_mem ↦ ?_⟩
  obtain ⟨L, hL_ne, -, y, hyY, hy_iso⟩ := mem_isolatedPointProjLayer_iff.mp hY_mem
  have hhd_YK : Metric.hausdorffDist (Y.1 : Set E) K_set < δ := by
    rw [Subtype.dist_eq, TopologicalSpace.NonemptyCompacts.dist_eq] at hYK
    exact hYK
  have hfin_YK : Metric.hausdorffEDist (Y.1 : Set E) K_set ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded Y.1.nonempty hK_cantor.nonempty
      Y.1.isCompact.isBounded hK_cantor.isCompact.isBounded
  obtain ⟨x, hxK, hyx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hyY hhd_YK hfin_YK
  obtain ⟨⟨a, j₀⟩, -, hxC⟩ := mem_iUnion₂.mp hxK
  have hy_ball : y ∈ Metric.ball a.1 r :=
    hball_sub_r (a, j₀) (hδ_sub (a, j₀) (Finset.mem_univ _) x hxC y hyx)
  have hex_b : ∀ j : Fin (N + 1), ∃ b ∈ (Y.1 : Set E), b ∈ Metric.ball (p a j) ρ := fun j ↦ by
    obtain ⟨xj, hxjC⟩ := (hC_cantor (a, j)).nonempty
    have hxjK : xj ∈ K_set := mem_iUnion₂.mpr ⟨(a, j), Finset.mem_univ _, hxjC⟩
    obtain ⟨b, hbY, hbx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hxjK hhd_YK hfin_YK
    exact ⟨b, hbY, hδ_sub (a, j) (Finset.mem_univ _) xj hxjC b hbx⟩
  choose b hb_mem hb_ball using hex_b
  have hb_gp : EuclideanSpace.InGeneralPosition b :=
    hρ_gp a b fun j ↦ (Metric.mem_ball.mp (hb_ball j)).trans_le (hρ_le_gp a)
  have hcard_le : (Finset.univ.filter fun j : Fin (N + 1) ↦
      orthProj L (b j) = orthProj L y).card ≤ N :=
    card_filter_orthProj_eq_le hb_gp hL_ne (orthProj L y)
  have hne_univ : (Finset.univ.filter fun j : Fin (N + 1) ↦
      orthProj L (b j) = orthProj L y) ≠ Finset.univ := fun heq ↦ by
    rw [heq, Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  have hex_j : ∃ j : Fin (N + 1), orthProj L (b j) ≠ orthProj L y := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext j
    simp [hall j]
  obtain ⟨j, hj_ne⟩ := hex_j
  have hsep : 1 / (k + 1 : ℝ) ≤ dist (orthProj L y) (orthProj L (b j)) :=
    hy_iso (b j) (hb_mem j) hj_ne
  have hbj_ball : b j ∈ Metric.ball a.1 r := hball_sub_r (a, j) (hb_ball j)
  have hproj_lt : dist (orthProj L y) (orthProj L (b j)) < 1 / (k + 1 : ℝ) := by
    have h1 : dist (orthProj L y) (orthProj L (b j)) ≤ dist y (b j) :=
      dist_orthProj_le L y (b j)
    have h2 : dist y a.1 < r := Metric.mem_ball.mp hy_ball
    have h3 : dist a.1 (b j) < r := by rw [dist_comm]; exact Metric.mem_ball.mp hbj_ball
    linarith [dist_triangle y a.1 (b j)]
  linarith

/-- For $N \ge 1$ and every $k \in \mathbb{N}$, `isolatedPointProjLayer N k` is nowhere dense in
`CantorSubsets N`. -/
theorem isNowhereDense_isolatedPointProjLayer {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    IsNowhereDense (isolatedPointProjLayer N k) := by
  rw [(isClosed_isolatedPointProjLayer N k).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro X hX_int
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX_int)
  obtain ⟨K, δ, hδ, hKX, havoid⟩ := exists_ball_disjoint_isolatedPointProjLayer hN k X hε
  exact havoid K (by simpa using hδ) (hball (Metric.mem_ball.mpr hKX))

/-- For $N \ge 1$, `isolatedPointProjSet N` is meagre in `CantorSubsets N`. -/
theorem isMeagre_isolatedPointProjSet {N : ℕ} (hN : 1 ≤ N) :
    IsMeagre (isolatedPointProjSet N) := by
  rw [isolatedPointProjSet_eq_iUnion]
  exact isMeagre_iUnion fun k ↦ (isNowhereDense_isolatedPointProjLayer hN k).isMeagre

/-- For every $N \in \mathbb{N}$, the complement `(isolatedPointProjSet N)ᶜ` is a $G_\delta$ subset
of `CantorSubsets N` (equivalently, `isolatedPointProjSet N` is an $F_\sigma$ subset). -/
theorem isGδ_compl_isolatedPointProjSet (N : ℕ) :
    IsGδ (isolatedPointProjSet N)ᶜ := by
  rw [isolatedPointProjSet_eq_iUnion, Set.compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun k ↦ (isClosed_isolatedPointProjLayer N k).isOpen_compl

/-- For $N \ge 1$, the set `isolatedPointProjSet N` of Cantor sets in $\mathbb{R}^N$ having a
nontrivial projection with an isolated point onto some nonzero linear subspace is a meagre
$F_\sigma$ subset of `CantorSubsets N` (its complement is $G_\delta$). -/
theorem statement_isolated_point {N : ℕ} (hN : 1 ≤ N) :
    IsMeagre (isolatedPointProjSet N) ∧ IsGδ (isolatedPointProjSet N)ᶜ :=
  ⟨isMeagre_isolatedPointProjSet hN, isGδ_compl_isolatedPointProjSet N⟩

end IsolatedPointProjection

end Papers.arxiv_2212_02982
