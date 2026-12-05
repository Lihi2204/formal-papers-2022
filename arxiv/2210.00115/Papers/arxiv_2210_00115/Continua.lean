module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Alejandro Maass, Samuel
   Petite, "A geometric framework for asymptoticity and expansivity in topological dynamics",
   arXiv:2210.00115v2, https://arxiv.org/abs/2210.00115v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.InductiveDimension
public import PaperLib.Topology.Hyperspace.ConnectedLimits
public import Papers.arxiv_2210_00115.RobinsonCrusoe

import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-!
# Positive-Dimension Continua Staying Small Along a Horoball

This module formalizes Section 4.2 (Corollary 4.7, `cor:lemIII`) of Sebastián Donoso,
Alejandro Maass, and Samuel Petite, *A geometric framework for asymptoticity and expansivity
in topological dynamics* (`arXiv:2210.00115`):

1. **Hyperspace of compact connected subsets**: `ConnectedCompacts X` equipped with
   the Hausdorff metric inherited from `TopologicalSpace.NonemptyCompacts X`, compactness, and
   jointly continuous induced $G$-action.
2. **Arbitrarily small nontrivial subcontinua**: `exists_nontrivial_subcontinuum_diam_lt` via
   boundary bumping in compact Hausdorff connected components.
3. **Corollary 4.7 (`cor:lemIII`)**: for any topological dynamical system $(X, T, G)$ with
   $\dim X > 0$ (`0 < smallInductiveDimension X`) and any non-compact group $G$ with a proper
   right-invariant metric, for every $\varepsilon > 0$ there exist $j \in \partial G$ and a
   connected subset $F \subseteq X$ such that $0 < \mathrm{diam}(g \cdot F) < \varepsilon$ for
   all $g \in H_j \cup \{1_G\}$.

## Main declarations

- `ConnectedCompacts`: compact metric hyperspace of nonempty compact connected
  subsets of $X$.
- `Papers.arxiv_2210_00115.exists_horoball_connected_diam_lt`: Corollary 4.7 (`cor:lemIII`).

## Source correspondence

In `main.tex` (`arXiv:2210.00115`):
- Corollary 4.7 (`\label{cor:lemIII}`): `exists_horoball_connected_diam_lt`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalGroup TopologicalSpace
open scoped Pointwise Topology

namespace Papers.arxiv_2210_00115

/-- The compact metric hyperspace $\mathcal{X}$ of nonempty compact connected subsets of $X$,
equipped with the Hausdorff metric induced from `TopologicalSpace.NonemptyCompacts X`. -/
abbrev ConnectedCompacts (X : Type*) [TopologicalSpace X] : Type _ :=
  {K : NonemptyCompacts X // IsConnected (K : Set X)}

section ConnectedContinua

variable {G X : Type*} [Group G] [MetricSpace G] [ProperSpace G]
  [MetricSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The subtype `ConnectedCompacts X` is compact when `X` is a compact metric space. -/
private lemma compactSpace_connectedCompacts : CompactSpace (ConnectedCompacts X) := by
  have hcl : IsClosed {K : NonemptyCompacts X | IsConnected (K : Set X)} :=
    NonemptyCompacts.isClosed_setOf_isConnected
  have hcomp_nc : CompactSpace (NonemptyCompacts X) := by
    rw [← isCompact_univ_iff]
    refine IsSeqCompact.isCompact fun K _ ↦ ?_
    obtain ⟨K₀, φ, -, hφ, hlim⟩ :=
      NonemptyCompacts.exists_subseq_tendsto_of_subset_isCompact (isCompact_univ (X := X))
        (K := K) (fun _ ↦ subset_univ _)
    exact ⟨K₀, mem_univ _, φ, hφ, hlim⟩
  exact isCompact_iff_compactSpace.mp hcl.isCompact

/-- Induced left action of $G$ on `ConnectedCompacts X` via $g \cdot K = (g \cdot -) '' K$. -/
@[instance_reducible]
private def connectedCompactsMulAction : MulAction G (ConnectedCompacts X) where
  smul g K := ⟨K.1.map (g • ·) (continuous_const_smul g),
    K.2.image (g • ·) (continuous_const_smul g).continuousOn⟩
  one_smul K := by
    apply Subtype.ext; apply NonemptyCompacts.ext
    change (fun x : X ↦ (1 : G) • x) '' (K.1 : Set X) = (K.1 : Set X)
    simp
  mul_smul g₁ g₂ K := by
    apply Subtype.ext; apply NonemptyCompacts.ext
    change (fun x : X ↦ (g₁ * g₂) • x) '' (K.1 : Set X) =
      (fun x : X ↦ g₁ • x) '' ((fun x : X ↦ g₂ • x) '' (K.1 : Set X))
    rw [← Set.image_comp]
    congr 1; funext x; exact mul_smul g₁ g₂ x

/-- Joint continuity of the induced $G$-action on `ConnectedCompacts X` in the Hausdorff metric. -/
private lemma continuousSMul_connectedCompacts :
    let _ : SMul G (ConnectedCompacts X) := (connectedCompactsMulAction (G := G) (X := X)).toSMul
    ContinuousSMul G (ConnectedCompacts X) := by
  intro _
  refine ⟨Metric.continuous_iff.mpr ?_⟩
  rintro ⟨g₀, K₀⟩ ε hε
  have hcomp : IsCompact (Metric.closedBall g₀ 1 ×ˢ (Set.univ : Set X)) :=
    (isCompact_closedBall g₀ 1).prod isCompact_univ
  have huc : UniformContinuousOn (fun q : G × X ↦ q.1 • q.2)
      (Metric.closedBall g₀ 1 ×ˢ (Set.univ : Set X)) :=
    hcomp.uniformContinuousOn_of_continuous continuous_smul.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hdist⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min δ₀ 1, lt_min hδ₀ one_pos, fun ⟨g, K⟩ hlt ↦ ?_⟩
  have hg_lt : dist g g₀ < min δ₀ 1 := (le_max_left _ _).trans_lt hlt
  have hK_lt : dist K K₀ < min δ₀ 1 := (le_max_right _ _).trans_lt hlt
  have hg_cb : g ∈ Metric.closedBall g₀ 1 :=
    Metric.mem_closedBall.mpr (hg_lt.le.trans (min_le_right _ _))
  have hg_δ₀ : dist g g₀ < δ₀ := hg_lt.trans_le (min_le_left _ _)
  have hK_δ₀ : dist K.1 K₀.1 < δ₀ := hK_lt.trans_le (min_le_left _ _)
  have hhd_lt : Metric.hausdorffDist (K.1 : Set X) (K₀.1 : Set X) < δ₀ := by
    rwa [← TopologicalSpace.NonemptyCompacts.dist_eq]
  have hed_ne : Metric.hausdorffEDist (K.1 : Set X) (K₀.1 : Set X) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.1.nonempty K₀.1.nonempty
      K.1.isCompact.isBounded K₀.1.isCompact.isBounded
  have hle_half : Metric.hausdorffDist ((g • K).1 : Set X) ((g₀ • K₀).1 : Set X) ≤ ε / 2 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro _ ⟨x, hxK, rfl⟩
      obtain ⟨y, hyK₀, hxy⟩ :=
        Metric.exists_dist_lt_of_hausdorffDist_lt hxK hhd_lt hed_ne
      refine ⟨g₀ • y, ⟨y, hyK₀, rfl⟩, (hdist (g, x) ⟨hg_cb, mem_univ x⟩ (g₀, y)
        ⟨Metric.mem_closedBall_self zero_le_one, mem_univ y⟩ ?_).le⟩
      rw [Prod.dist_eq]; exact max_lt hg_δ₀ hxy
    · rintro _ ⟨y, hyK₀, rfl⟩
      have hhd_symm : Metric.hausdorffDist (K₀.1 : Set X) (K.1 : Set X) < δ₀ := by
        rwa [Metric.hausdorffDist_comm]
      have hed_symm : Metric.hausdorffEDist (K₀.1 : Set X) (K.1 : Set X) ≠ ⊤ := by
        rwa [Metric.hausdorffEDist_comm]
      obtain ⟨x, hxK, hyx⟩ :=
        Metric.exists_dist_lt_of_hausdorffDist_lt hyK₀ hhd_symm hed_symm
      refine ⟨g • x, ⟨x, hxK, rfl⟩, ?_⟩
      rw [dist_comm]
      refine (hdist (g, x) ⟨hg_cb, mem_univ x⟩ (g₀, y)
        ⟨Metric.mem_closedBall_self zero_le_one, mem_univ y⟩ ?_).le
      rw [Prod.dist_eq]; rw [dist_comm] at hyx; exact max_lt hg_δ₀ hyx
  have hEq2 : dist (g • K) (g₀ • K₀) =
      Metric.hausdorffDist ((g • K).1 : Set X) ((g₀ • K₀).1 : Set X) :=
    TopologicalSpace.NonemptyCompacts.dist_eq
  rw [hEq2]
  linarith

/-- **Boundary-bumping existence of arbitrarily small nontrivial subcontinua**: if a compact
metric space $X$ is not totally disconnected, then for every $\delta > 0$ there exists a compact
connected subset $K \subseteq X$ with $0 < \mathrm{diam}(K) < \delta$. -/
private lemma exists_nontrivial_subcontinuum_diam_lt
    {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (hdim : ¬ TotallyDisconnectedSpace Y) :
    ∀ δ > 0, ∃ K : ConnectedCompacts Y,
      0 < Metric.diam (K.1 : Set Y) ∧ Metric.diam (K.1 : Set Y) < δ := by
  have hex_comp : ∃ x₀ x₁ : Y, x₀ ≠ x₁ ∧ x₁ ∈ connectedComponent x₀ := by
    by_contra h
    push Not at h
    apply hdim
    refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
    have hsub : s ⊆ connectedComponent x := hs.subset_connectedComponent hx
    by_contra hne
    exact h x y hne (hsub hy)
  obtain ⟨x₀, x₁, hne, hx₁⟩ := hex_comp
  intro δ hδ
  let r : ℝ := min (dist x₀ x₁ / 2) (δ / 3)
  have hr : 0 < r := lt_min (half_pos (dist_pos.mpr hne)) (by positivity)
  have hr_lt_dist : r < dist x₀ x₁ := by
    have h1 : r ≤ dist x₀ x₁ / 2 := min_le_left _ _
    linarith [dist_pos.mpr hne]
  have hr_diam : 2 * r < δ := by
    have h1 : r ≤ δ / 3 := min_le_right _ _
    linarith
  let C : Set Y := connectedComponent x₀
  have hC_conn : IsConnected C := isConnected_connectedComponent
  have hC_closed : IsClosed C := isClosed_connectedComponent
  let B : Set Y := C ∩ Metric.closedBall x₀ r
  have hB_closed : IsClosed B := hC_closed.inter Metric.isClosed_closedBall
  have hB_comp : IsCompact B := hB_closed.isCompact
  have hx₀B : x₀ ∈ B := ⟨mem_connectedComponent, Metric.mem_closedBall_self hr.le⟩
  let D_sub : Set B := connectedComponent (⟨x₀, hx₀B⟩ : B)
  let D : Set Y := Subtype.val '' D_sub
  have hD_sub_B : D ⊆ B := Subtype.coe_image_subset B D_sub
  have hD_conn : IsConnected D :=
    isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  have hD_closed : IsClosed D :=
    hB_closed.isClosedEmbedding_subtypeVal.isClosedMap D_sub isClosed_connectedComponent
  have hD_comp : IsCompact D := hD_closed.isCompact
  have hD_not_ball : ¬ D ⊆ Metric.ball x₀ r := by
    intro hDball
    have : CompactSpace B := isCompact_iff_compactSpace.mp hB_comp
    let U_sub : Set B := Subtype.val ⁻¹' Metric.ball x₀ r
    have hU_open : IsOpen U_sub := Metric.isOpen_ball.preimage continuous_subtype_val
    have hD_sub_U : D_sub ⊆ U_sub := fun w hw ↦ hDball ⟨w, hw, rfl⟩
    have hiInter :
        (⋂ (V : {V : Set B // IsClopen V ∧ (⟨x₀, hx₀B⟩ : B) ∈ V}), (V.1 : Set B)) ⊆ U_sub := by
      have hEq := connectedComponent_eq_iInter_isClopen (⟨x₀, hx₀B⟩ : B)
      simpa only [← hEq, Set.iInter_subtype] using hD_sub_U
    have hcover :
        U_subᶜ ⊆ ⋃ (V : {V : Set B // IsClopen V ∧ (⟨x₀, hx₀B⟩ : B) ∈ V}), (V.1 : Set B)ᶜ := by
      rw [← Set.compl_iInter]; exact Set.compl_subset_compl.mpr hiInter
    obtain ⟨F, hF⟩ := hU_open.isClosed_compl.isCompact.elim_finite_subcover
      (fun V : {V : Set B // IsClopen V ∧ (⟨x₀, hx₀B⟩ : B) ∈ V} ↦ (V.1 : Set B)ᶜ)
      (fun V ↦ V.2.1.isClosed.isOpen_compl) hcover
    let W_sub : Set B := ⋂ V ∈ F, (V.1 : Set B)
    have hW_clopen : IsClopen W_sub := isClopen_biInter_finset fun V _ ↦ V.2.1
    have hx₀W : (⟨x₀, hx₀B⟩ : B) ∈ W_sub := mem_iInter₂.mpr fun V _ ↦ V.2.2
    have hW_sub_U : W_sub ⊆ U_sub := by
      intro w hw
      by_contra hw_not
      have hw_in := hF hw_not
      simp only [mem_iUnion, mem_compl_iff] at hw_in
      rcases hw_in with ⟨V, hVF, hwV⟩
      exact hwV (mem_iInter₂.mp hw V hVF)
    let W : Set Y := Subtype.val '' W_sub
    have hW_closed_Y : IsClosed W :=
      hB_closed.isClosedEmbedding_subtypeVal.isClosedMap W_sub hW_clopen.isClosed
    have hW_open_C : IsOpen (Subtype.val ⁻¹' W : Set C) := by
      rcases isOpen_induced_iff.mp hW_clopen.isOpen with ⟨V, hVopen, hVeq⟩
      have hWeq : (Subtype.val ⁻¹' W : Set C) = Subtype.val ⁻¹' (Metric.ball x₀ r ∩ V) := by
        ext ⟨z, hzC⟩
        simp only [mem_preimage, mem_inter_iff]
        constructor
        · rintro ⟨⟨w, hwB⟩, hwW, rfl⟩
          exact ⟨hW_sub_U hwW,
            by have : (⟨w, hwB⟩ : B) ∈ Subtype.val ⁻¹' V := hVeq ▸ hwW; exact this⟩
        · rintro ⟨hzball, hzV⟩
          have hzB : z ∈ B := ⟨hzC, Metric.ball_subset_closedBall hzball⟩
          have hzW : (⟨z, hzB⟩ : B) ∈ W_sub := by rw [← hVeq]; exact hzV
          exact ⟨⟨z, hzB⟩, hzW, rfl⟩
      rw [hWeq]
      exact (Metric.isOpen_ball.inter hVopen).preimage continuous_subtype_val
    have hW_closed_C : IsClosed (Subtype.val ⁻¹' W : Set C) :=
      hW_closed_Y.preimage continuous_subtype_val
    have hW_clopen_C : IsClopen (Subtype.val ⁻¹' W : Set C) := ⟨hW_closed_C, hW_open_C⟩
    have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC_conn.isPreconnected
    have hW_ne : (Subtype.val ⁻¹' W : Set C).Nonempty :=
      ⟨⟨x₀, mem_connectedComponent⟩, ⟨⟨x₀, hx₀B⟩, hx₀W, rfl⟩⟩
    have hW_univ : (Subtype.val ⁻¹' W : Set C) = Set.univ :=
      (isClopen_iff.mp hW_clopen_C).resolve_left hW_ne.ne_empty
    have hx₁W : (⟨x₁, hx₁⟩ : C) ∈ (Subtype.val ⁻¹' W : Set C) := hW_univ.symm ▸ mem_univ _
    rcases hx₁W with ⟨w, hwW, hwx₁⟩
    have hx₁_ball : x₁ ∈ Metric.ball x₀ r := by
      have := hW_sub_U hwW
      change w.1 ∈ Metric.ball x₀ r at this
      rwa [hwx₁] at this
    rw [Metric.mem_ball, dist_comm] at hx₁_ball
    linarith
  rw [Set.not_subset] at hD_not_ball
  obtain ⟨z, hzD, hz_notball⟩ := hD_not_ball
  have hz_ge : r ≤ dist z x₀ := by simpa only [Metric.mem_ball, not_lt] using hz_notball
  have hx₀D : x₀ ∈ D := ⟨⟨x₀, hx₀B⟩, mem_connectedComponent, rfl⟩
  refine ⟨⟨⟨⟨D, hD_comp⟩, hD_conn.nonempty⟩, hD_conn⟩, ?_, ?_⟩
  · have hle := Metric.dist_le_diam_of_mem hD_comp.isBounded hzD hx₀D
    exact hr.trans_le (hz_ge.trans hle)
  · have hdiam_le : Metric.diam D ≤ 2 * r := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
      have ha' : dist a x₀ ≤ r := Metric.mem_closedBall.mp (hD_sub_B ha).2
      have hb' : dist b x₀ ≤ r := Metric.mem_closedBall.mp (hD_sub_B hb).2
      have htri := dist_triangle a x₀ b
      rw [dist_comm x₀ b] at htri
      linarith
    exact hdiam_le.trans_lt hr_diam

/-- **Corollary 4.7 (`cor:lemIII`)**: Let $(X, T, G)$ be a topological dynamical system with
$\dim X > 0$ (`0 < smallInductiveDimension X`) and let $G$ be a non-compact group with a proper
right-invariant metric. Then for every $\varepsilon > 0$ there exist a horofunction
$j \in \partial G$ and a connected subset $F \subseteq X$ such that
$0 < \mathrm{diam}(g \cdot F) < \varepsilon$ for every $g \in H_j \cup \{1_G\}$. -/
theorem exists_horoball_connected_diam_lt
    (hd : IsRightInvariantDist (dist : G → G → ℝ)) (hnc : ¬ CompactSpace G)
    (hdim : 0 < smallInductiveDimension X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j ∈ groupHoroboundary G, ∃ F : Set X, IsConnected F ∧
      ∀ g ∈ insert (1 : G) (horoball j),
        0 < Metric.diam ((g • ·) '' F) ∧ Metric.diam ((g • ·) '' F) < ε := by
  have hnotTD : ¬ TotallyDisconnectedSpace X := by
    intro hTD
    have hZD : ZeroDimensionalSpace X := (zeroDimensionalSpace_iff_totallyDisconnectedSpace).mpr hTD
    have hle : smallInductiveDimension X ≤ 0 :=
      (smallInductiveDimension_le_zero_iff_zeroDimensionalSpace).mpr hZD
    exact not_lt_of_ge hle hdim
  let _ : MulAction G (ConnectedCompacts X) := connectedCompactsMulAction
  have : ContinuousSMul G (ConnectedCompacts X) := continuousSMul_connectedCompacts
  have : CompactSpace (ConnectedCompacts X) := compactSpace_connectedCompacts
  let O : Set (ConnectedCompacts X) := {K : ConnectedCompacts X | 0 < Metric.diam (K.1 : Set X)}
  have hdiam_cont : Continuous (fun K : ConnectedCompacts X ↦ Metric.diam (K.1 : Set X)) := by
    rw [Metric.continuous_iff]
    intro K₀ η hη
    refine ⟨η / 4, by positivity, fun K hlt ↦ ?_⟩
    have hhd : Metric.hausdorffDist (K.1 : Set X) (K₀.1 : Set X) < η / 4 := by
      have : dist K K₀ = Metric.hausdorffDist (K.1 : Set X) (K₀.1 : Set X) :=
        TopologicalSpace.NonemptyCompacts.dist_eq
      rwa [← this]
    have hed_ne : Metric.hausdorffEDist (K.1 : Set X) (K₀.1 : Set X) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.1.nonempty K₀.1.nonempty
        K.1.isCompact.isBounded K₀.1.isCompact.isBounded
    have hle1 : Metric.diam (K.1 : Set X) ≤ Metric.diam (K₀.1 : Set X) + 2 * (η / 4) := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
      obtain ⟨x', hx', hxx'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hhd hed_ne
      obtain ⟨y', hy', hyy'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hhd hed_ne
      have hxy' := Metric.dist_le_diam_of_mem K₀.1.isCompact.isBounded hx' hy'
      have h1 := dist_triangle x x' y
      have h2 := dist_triangle x' y' y
      rw [dist_comm y' y] at h2
      linarith
    have hle2 : Metric.diam (K₀.1 : Set X) ≤ Metric.diam (K.1 : Set X) + 2 * (η / 4) := by
      have hhd' : Metric.hausdorffDist (K₀.1 : Set X) (K.1 : Set X) < η / 4 := by
        rwa [Metric.hausdorffDist_comm]
      have hed_ne' : Metric.hausdorffEDist (K₀.1 : Set X) (K.1 : Set X) ≠ ⊤ := by
        rwa [Metric.hausdorffEDist_comm]
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
      obtain ⟨x', hx', hxx'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx hhd' hed_ne'
      obtain ⟨y', hy', hyy'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hhd' hed_ne'
      have hxy' := Metric.dist_le_diam_of_mem K.1.isCompact.isBounded hx' hy'
      have h1 := dist_triangle x x' y
      have h2 := dist_triangle x' y' y
      rw [dist_comm y' y] at h2
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hOopen : IsOpen O := isOpen_lt continuous_const hdiam_cont
  have hOinv : ∀ g : G, g • O = O := by
    have hpos_iff : ∀ (g : G) (K : ConnectedCompacts X),
        0 < Metric.diam ((g • K).1 : Set X) ↔ 0 < Metric.diam (K.1 : Set X) := by
      intro g K
      constructor
      · intro hpos
        by_contra hle
        push Not at hle
        have hzero : Metric.diam (K.1 : Set X) = 0 := le_antisymm hle Metric.diam_nonneg
        have hsub : (K.1 : Set X).Subsingleton := fun a ha b hb ↦ by
          have := Metric.dist_le_diam_of_mem K.1.isCompact.isBounded ha hb
          exact dist_le_zero.mp (hzero ▸ this)
        have hsub_img : ((g • K).1 : Set X).Subsingleton := hsub.image (g • ·)
        have hz_img : Metric.diam ((g • K).1 : Set X) = 0 := Metric.diam_subsingleton hsub_img
        linarith
      · intro hpos
        by_contra hle
        push Not at hle
        have hzero : Metric.diam ((g • K).1 : Set X) = 0 := le_antisymm hle Metric.diam_nonneg
        have hsub : ((g • K).1 : Set X).Subsingleton := fun a ha b hb ↦ by
          have := Metric.dist_le_diam_of_mem (g • K).1.isCompact.isBounded ha hb
          exact dist_le_zero.mp (hzero ▸ this)
        have hsub_K : (K.1 : Set X).Subsingleton := fun x hx y hy ↦
          MulAction.injective g (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
        have hz_K : Metric.diam (K.1 : Set X) = 0 := Metric.diam_subsingleton hsub_K
        linarith
    intro g
    ext K
    simp only [Set.mem_smul_set, O, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨K', hK', rfl⟩; exact (hpos_iff g K').mpr hK'
    · intro hK
      refine ⟨g⁻¹ • K, (hpos_iff g⁻¹ K).mpr hK, smul_inv_smul g K⟩
  have hOnotcl : ¬ IsClosed O := by
    intro hcl
    have hstep : ∀ n : ℕ, ∃ K : ConnectedCompacts X,
        0 < Metric.diam (K.1 : Set X) ∧ Metric.diam (K.1 : Set X) < 1 / ((n : ℝ) + 1) :=
      fun n ↦ exists_nontrivial_subcontinuum_diam_lt hnotTD (1 / ((n : ℝ) + 1)) (by positivity)
    choose K hKpos hKlt using hstep
    obtain ⟨K₀, -, φ, hφ, hlim⟩ :=
      IsCompact.tendsto_subseq (isCompact_univ (X := ConnectedCompacts X)) (x := K)
        (fun _ ↦ mem_univ _)
    have hK₀O : K₀ ∈ O := hcl.mem_of_tendsto hlim (Eventually.of_forall fun m ↦ hKpos (φ m))
    have hK₀_pos : 0 < Metric.diam (K₀.1 : Set X) := hK₀O
    have hlim_diam : Tendsto (fun m ↦ Metric.diam ((K (φ m)).1 : Set X)) atTop
        (𝓝 (Metric.diam (K₀.1 : Set X))) :=
      (hdiam_cont.tendsto K₀).comp hlim
    have hzero : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
    have hle0 : Metric.diam (K₀.1 : Set X) ≤ 0 :=
      le_of_tendsto_of_tendsto hlim_diam hzero (Eventually.of_forall fun m ↦ (hKlt (φ m)).le)
    linarith
  let U : Set (ConnectedCompacts X) := {K : ConnectedCompacts X | Metric.diam (K.1 : Set X) < ε}
  have hU_open : IsOpen U := isOpen_lt hdiam_cont continuous_const
  have hU_nhds : U ∈ 𝓝ˢ (frontier O) := by
    refine hU_open.mem_nhdsSet.mpr fun K ⟨_, hnotint⟩ ↦ ?_
    rw [hOopen.interior_eq] at hnotint
    have hle : Metric.diam (K.1 : Set X) ≤ 0 := not_lt.mp hnotint
    exact hle.trans_lt hε
  obtain ⟨j, hjG, K, hKO, hKU⟩ := robinson_crusoe hd hnc hOopen hOnotcl hOinv hU_nhds
  have hK_notTD : ¬ TotallyDisconnectedSpace (K.1 : Set X) := by
    intro hTD
    have hK_sub : (K.1 : Set X).Subsingleton := by
      intro x hx y hy
      have : PreconnectedSpace (K.1 : Set X) :=
        isPreconnected_iff_preconnectedSpace.mp K.2.isPreconnected
      have hconn : IsPreconnected (Set.univ : Set (K.1 : Set X)) :=
        isPreconnected_univ
      have := hTD.isTotallyDisconnected_univ (Set.univ : Set (K.1 : Set X)) (subset_univ _) hconn
        (mem_univ ⟨x, hx⟩) (mem_univ ⟨y, hy⟩)
      exact congrArg Subtype.val this
    have hzero : Metric.diam (K.1 : Set X) = 0 := Metric.diam_subsingleton hK_sub
    have hpos : 0 < Metric.diam (K.1 : Set X) := hKO
    linarith
  have : CompactSpace (K.1 : Set X) := isCompact_iff_compactSpace.mp K.1.isCompact
  obtain ⟨F_sub, hF_pos, hF_lt⟩ := exists_nontrivial_subcontinuum_diam_lt hK_notTD ε hε
  let F : Set X := Subtype.val '' (F_sub.1 : Set (K.1 : Set X))
  have hF_conn : IsConnected F := F_sub.2.image Subtype.val continuous_subtype_val.continuousOn
  have hF_sub_K : F ⊆ (K.1 : Set X) := Subtype.coe_image_subset (K.1 : Set X) _
  have hF_diam_eq : Metric.diam F = Metric.diam (F_sub.1 : Set (K.1 : Set X)) :=
    (isometry_subtype_coe).diam_image (F_sub.1 : Set (K.1 : Set X))
  have hF_nontriv : F.Nontrivial := by
    by_contra hsub
    rw [Set.not_nontrivial_iff] at hsub
    have hzero : Metric.diam F = 0 := Metric.diam_subsingleton hsub
    linarith
  refine ⟨j, hjG, F, hF_conn, fun g hg ↦ ?_⟩
  have hpos_g : 0 < Metric.diam ((g • ·) '' F) := by
    rcases hF_nontriv with ⟨a, ha, b, hb, hab⟩
    have hne : g • a ≠ g • b := fun h ↦ hab (MulAction.injective g h)
    have hbd : Bornology.IsBounded ((g • ·) '' F) :=
      ((F_sub.1.isCompact.image continuous_subtype_val).image (continuous_const_smul g)).isBounded
    exact (dist_pos.mpr hne).trans_le
      (Metric.dist_le_diam_of_mem hbd ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  refine ⟨hpos_g, ?_⟩
  rcases mem_insert_iff.mp hg with rfl | hgH
  · have himg : ((1 : G) • ·) '' F = F := by ext x; simp
    rw [himg, hF_diam_eq]
    exact hF_lt
  · simp only [mem_iInter, mem_preimage] at hKU
    have hK_lt : Metric.diam ((g • ·) '' (K.1 : Set X)) < ε := hKU g hgH
    have hsub_img : (g • ·) '' F ⊆ (g • ·) '' (K.1 : Set X) := image_mono hF_sub_K
    have hbd_K : Bornology.IsBounded ((g • ·) '' (K.1 : Set X)) :=
      (K.1.isCompact.image (continuous_const_smul g)).isBounded
    exact (Metric.diam_mono hsub_img hbd_K).trans_lt hK_lt

end ConnectedContinua

end Papers.arxiv_2210_00115
