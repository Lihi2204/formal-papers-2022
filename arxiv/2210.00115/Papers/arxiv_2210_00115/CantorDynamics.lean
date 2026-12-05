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

public import Papers.arxiv_2210_00115.RelativeDistality
public import Papers.arxiv_2210_00115.RobinsonCrusoe

import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences

/-!
# Distality and Equicontinuity in Zero-Dimensional (Cantor) Dynamics

This module formalizes Section 6 of Sebastián Donoso, Alejandro Maass, and Samuel Petite,
*A geometric framework for asymptoticity and expansivity in topological dynamics*
(`arXiv:2210.00115`):

1. **Pointwise almost periodicity vs. closed orbit-closure relation**
   (`prop:EquivptwiseRecurrent`): for a continuous action of a countable discrete group $G$ on a
   zero-dimensional compact metric space $X$ admitting a proper right-invariant metric for which
   every horoball contains arbitrarily large balls (or when $G$ is finite), the action is
   pointwise almost periodic if and only if the orbit-closure relation
   $R = \{(x, y) \in X \times X \mid y \in \overline{G \cdot x}\}$ is closed in $X \times X$.
2. **Distal factors of zero-dimensional systems are equicontinuous**
   (`cor:factor_distals_are_equicontinuous`): for a factor map $\pi : (X, T, G) \to (Y, S, G)$
   with $X$ zero-dimensional, $Y$ pointwise almost periodic, and $G$ countable admitting a proper
   right-invariant metric with large horoballs (or finite), $\pi$ is distal if and only if $\pi$
   is equicontinuous.
3. **Distal zero-dimensional actions are equicontinuous** (`cor:NoDistalCantorAction`):
   specialization to the trivial factor ($Y = \mathrm{PUnit}$), recovering the Auslander–Glasner–
   Weiss rigidity theorem for finitely generated groups and any group with large horoballs.
4. **Meyerovitch–Salo finiteness theorem for subshift centralizers** (`cor:MeyerovitchSalo`):
   for a $G$-subshift $X \subseteq A^G$ over a finite discrete alphabet $A$, if
   $N \le \mathrm{Cent}_{\mathrm{Homeo}(X)}(\langle T \rangle)$ is a finitely generated subgroup
   whose orbits on $X$ are all finite, then $N$ is finite.

## Main declarations

- `forall_isAlmostPeriodicPt_iff_isClosed_orbitClosureRel` (Proposition 6.1).
- `Papers.arxiv_2210_00115.isDistalFactor_iff_isEquicontinuousFactor_of_zeroDim` (Corollary 6.2).
- `Papers.arxiv_2210_00115.isDistal_iff_isEquicontinuous_of_zeroDim` (Corollary 6.3).
- `Papers.arxiv_2210_00115.finite_of_fg_centralizer_subshift_finite_orbits` (Corollary 6.4).

## Source correspondence

In `main.tex` (`arXiv:2210.00115`):
- Proposition 6.1 (`\label{prop:EquivptwiseRecurrent}`):
  `forall_isAlmostPeriodicPt_iff_isClosed_orbitClosureRel`.
- Corollary 6.2 (`\label{cor:factor_distals_are_equicontinuous}`):
  `isDistalFactor_iff_isEquicontinuousFactor_of_zeroDim`.
- Corollary 6.3 (`\label{cor:NoDistalCantorAction}`):
  `isDistal_iff_isEquicontinuous_of_zeroDim`.
- Corollary 6.4 (`\label{cor:MeyerovitchSalo}`):
  `finite_of_fg_centralizer_subshift_finite_orbits`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalGroup
open scoped Pointwise Topology

namespace Papers.arxiv_2210_00115

/-! ### Proposition 6.1: Pointwise Almost Periodicity vs. Closed Orbit-Closure Relation -/

section PointwiseAlmostPeriodic

variable {G X : Type*} [Group G] [MetricSpace X] [CompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- In any compact metric $G$-system, if the orbit-closure relation $R = \{(x, y) \mid y \in
\overline{G \cdot x}\}$ is closed, then every point is almost periodic. -/
theorem forall_isAlmostPeriodicPt_of_isClosed_orbitClosureRel
    (hR : IsClosed (orbitClosureRel G X)) :
    ∀ x : X, MulAction.IsAlmostPeriodicPt G x := by
  intro x
  by_contra hnot
  -- By Birkhoff's theorem, closure (orbit G x) contains a minimal G-set K.
  have hcl_ne : (closure (MulAction.orbit G x)).Nonempty :=
    ⟨x, subset_closure (MulAction.mem_orbit_self x)⟩
  have hcl_inv : ∀ g : G, g • closure (MulAction.orbit G x) ⊆ closure (MulAction.orbit G x) := by
    intro g
    calc
      g • closure (MulAction.orbit G x) ⊆ closure (g • MulAction.orbit G x) :=
        image_closure_subset_closure_image (continuous_const_smul g)
      _ ⊆ closure (MulAction.orbit G x) :=
        closure_mono (by rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨g * h, mul_smul g h x⟩)
  obtain ⟨K, hKsub, hKmin⟩ :=
    MulAction.exists_isMinimalSet_of_isCompact_isClosed hcl_ne isClosed_closure.isCompact
      isClosed_closure hcl_inv
  obtain ⟨y, hyK⟩ := hKmin.nonempty
  have hy_cl : y ∈ closure (MulAction.orbit G x) := hKsub hyK
  have hcl_y_eq : closure (MulAction.orbit G y) = K := hKmin.closure_orbit_eq hyK
  have hx_not_K : x ∉ K := by
    intro hxK
    have hEq : closure (MulAction.orbit G x) = K := hKmin.closure_orbit_eq hxK
    exact hnot (MulAction.isAlmostPeriodicPt_iff_isMinimalSet_closure_orbit.mpr (hEq.symm ▸ hKmin))
  -- Pick sequence g_n ∈ G with g_n • x → y; then (g_n • x, x) ∈ R converges to (y, x) ∈ R.
  obtain ⟨s, hs_orb, hlim⟩ := mem_closure_iff_seq_limit.mp hy_cl
  choose g hg using hs_orb
  have hlim_g : Tendsto (fun n ↦ g n • x) atTop (𝓝 y) := by
    simpa only [hg] using hlim
  have hmem_R : ∀ n, (g n • x, x) ∈ orbitClosureRel G X := by
    intro n
    rw [mem_orbitClosureRel_iff]
    exact subset_closure ⟨(g n)⁻¹, inv_smul_smul (g n) x⟩
  have hlim_pair : Tendsto (fun n ↦ (g n • x, x)) atTop (𝓝 (y, x)) :=
    hlim_g.prodMk_nhds tendsto_const_nhds
  have hyx_R : (y, x) ∈ orbitClosureRel G X :=
    hR.mem_of_tendsto hlim_pair (Eventually.of_forall hmem_R)
  rw [mem_orbitClosureRel_iff, hcl_y_eq] at hyx_R
  exact hx_not_K hyx_R

omit [CompactSpace X] in
/-- In a finite group $G$, the orbit-closure relation is always closed. -/
private lemma isClosed_orbitClosureRel_of_finite [Finite G] :
    IsClosed (orbitClosureRel G X) := by
  have : Fintype G := Fintype.ofFinite G
  have hEq : orbitClosureRel G X = ⋃ g : G, {p : X × X | p.2 = g • p.1} := by
    ext ⟨x, y⟩
    simp only [mem_orbitClosureRel_iff, mem_iUnion, Set.mem_ofPred_eq]
    have hfin : (MulAction.orbit G x).Finite := Set.finite_range fun g : G ↦ g • x
    rw [hfin.isClosed.closure_eq]
    simp only [MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩, fun ⟨g, hg⟩ ↦ ⟨g, hg.symm⟩⟩
  rw [hEq]
  exact isClosed_iUnion_of_finite fun g ↦
    isClosed_eq continuous_snd ((continuous_const_smul g).comp continuous_fst)

/-- **Proposition 6.1 (`prop:EquivptwiseRecurrent`)**: Let $(X, T, G)$ be a topological dynamical
system with $X$ a zero-dimensional compact metric space and $G$ a group admitting a proper
right-invariant metric (with discrete topology, as for countable groups) for which every horoball
contains arbitrarily large balls. Then the action of $G$ is pointwise almost periodic if and only
if the orbit-closure relation $R = \{(x, y) \in X \times X \mid y \in \overline{G \cdot x}\}$ is
closed in $X \times X$. -/
theorem forall_isAlmostPeriodicPt_iff_isClosed_orbitClosureRel
    [ZeroDimensionalSpace X]
    (mG : MetricSpace G) (hprop : @ProperSpace G mG.toPseudoMetricSpace)
    (hdisc : @DiscreteTopology G mG.toUniformSpace.toTopologicalSpace)
    (hd : IsRightInvariantDist (@dist G mG.toDist))
    (hbig : ∀ H ∈ @groupHoroballs G _ mG, ∀ R : ℝ, 0 < R →
      ∃ g : G, @Metric.ball G mG.toPseudoMetricSpace g R ⊆ H) :
    (∀ x : X, MulAction.IsAlmostPeriodicPt G x) ↔ IsClosed (orbitClosureRel G X) := by
  let _ : MetricSpace G := mG
  have : ProperSpace G := hprop
  have : DiscreteTopology G := hdisc
  have : ContinuousSMul G X :=
    ⟨continuous_prod_of_discrete_left.mpr fun g ↦ continuous_const_smul g⟩
  constructor
  · intro hap
    by_cases hfin : Finite G
    · exact isClosed_orbitClosureRel_of_finite
    · have : Infinite G := not_finite_iff_infinite.mp hfin
      have hnc : ¬ CompactSpace G := fun _ ↦
        Set.infinite_univ (isCompact_univ (X := G)).finite_of_discrete
      by_contra hnotcl
      have hnot_sub : ¬ closure (orbitClosureRel G X) ⊆ orbitClosureRel G X :=
        fun h ↦ hnotcl (isClosed_of_closure_subset h)
      rw [Set.not_subset] at hnot_sub
      obtain ⟨⟨x, y⟩, hxy_cl, hxy_notR⟩ := hnot_sub
      obtain ⟨s, hs_R, hlim⟩ := mem_closure_iff_seq_limit.mp hxy_cl
      have hlim_x : Tendsto (fun n ↦ (s n).1) atTop (𝓝 x) :=
        (continuous_fst.tendsto (x, y)).comp hlim
      have hlim_y : Tendsto (fun n ↦ (s n).2) atTop (𝓝 y) :=
        (continuous_snd.tendsto (x, y)).comp hlim
      have hcl_x : IsClosed (closure (MulAction.orbit G x)) := isClosed_closure
      have hdisj : Disjoint (closure (MulAction.orbit G x)) {y} :=
        Set.disjoint_singleton_right.mpr hxy_notR
      have hultra : UltranormalSpace X := by
        have : ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B → Disjoint A B →
            ∃ V : Set X, IsClopen V ∧ A ⊆ V ∧ Disjoint V B := by
          intro A B hA hB hAB
          have hpick : ∀ a ∈ A, ∃ V : Set X, IsClopen V ∧ a ∈ V ∧ V ⊆ Bᶜ := fun a ha ↦
            zeroDimensionalSpace_iff_forall_isOpen.mp inferInstance a Bᶜ hB.isOpen_compl
              (Set.disjoint_left.mp hAB ha)
          choose V hVcl haV hVB using hpick
          obtain ⟨F, hF⟩ := hA.isCompact.elim_finite_subcover
            (fun a : A ↦ V a.1 a.2) (fun a ↦ (hVcl a.1 a.2).isOpen)
            (fun a ha ↦ mem_iUnion.mpr ⟨⟨a, ha⟩, haV a ha⟩)
          refine ⟨⋃ a ∈ F, V a.1 a.2, isClopen_biUnion_finset fun a _ ↦ hVcl a.1 a.2, hF, ?_⟩
          rw [Set.disjoint_left]
          intro z hz hzB
          simp only [mem_iUnion] at hz
          rcases hz with ⟨a, _, hza⟩
          exact hVB a.1 a.2 hza hzB
        exact ⟨this⟩
      obtain ⟨U, hUclopen, hGxU, hUdisj⟩ :=
        hultra.exists_isClopen_of_disjoint hcl_x isClosed_singleton hdisj
      have hy_notU : y ∉ U := Set.disjoint_singleton_right.mp hUdisj
      let O : Set X := {y' : X | ∃ g : G, g • y' ∈ Uᶜ}
      have hOopen : IsOpen O := by
        have hEq : O = ⋃ g : G, (fun z : X ↦ g • z) ⁻¹' Uᶜ := by
          ext z; simp [O]
        rw [hEq]
        exact isOpen_iUnion fun g ↦
          hUclopen.isClosed.isOpen_compl.preimage (continuous_const_smul g)
      have hOinv : ∀ g : G, g • O = O := by
        intro g
        ext z
        simp only [Set.mem_smul_set, O, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨w, ⟨h, hw⟩, rfl⟩
          exact ⟨h * g⁻¹, by simpa only [mul_smul, inv_smul_smul] using hw⟩
        · rintro ⟨h, hz⟩
          exact ⟨g⁻¹ • z, ⟨h * g, by simpa only [mul_smul, smul_inv_smul] using hz⟩,
            smul_inv_smul g z⟩
      have hOnotcl : ¬ IsClosed O := by
        intro hOcl
        have hev_y : ∀ᶠ n in atTop, (s n).2 ∈ Uᶜ :=
          hlim_y.eventually (hUclopen.isClosed.isOpen_compl.mem_nhds hy_notU)
        have hev_x : ∀ᶠ n in atTop, (s n).1 ∈ O := by
          filter_upwards [hev_y] with n hn
          have hmem_cl : (s n).2 ∈ closure (MulAction.orbit G (s n).1) := hs_R n
          obtain ⟨z, hzUc, hz_orb⟩ :=
            mem_closure_iff.mp hmem_cl Uᶜ hUclopen.isClosed.isOpen_compl hn
          rcases hz_orb with ⟨g, rfl⟩
          exact ⟨g, hzUc⟩
        have hxO : x ∈ O := hOcl.mem_of_tendsto hlim_x hev_x
        rcases hxO with ⟨g, hgxUc⟩
        have hgxU : g • x ∈ U := hGxU (subset_closure ⟨g, rfl⟩)
        exact hgxUc hgxU
      have hfr_sub_U : frontier O ⊆ U := by
        intro z hzfr
        by_contra hzUc
        have hzO : z ∈ O := ⟨1, by rw [one_smul]; exact hzUc⟩
        exact hzfr.2 (by rw [hOopen.interior_eq]; exact hzO)
      have hU_nhds : U ∈ 𝓝ˢ (frontier O) := hUclopen.isOpen.mem_nhdsSet.mpr hfr_sub_U
      obtain ⟨j, hjG, y', hy'O, hy'H⟩ := robinson_crusoe hd hnc hOopen hOnotcl hOinv hU_nhds
      rcases hy'O with ⟨g₀, hg₀Uc⟩
      let y'' : X := g₀ • y'
      have hsynd : Set.IsSyndeticSet (MulAction.returnTimes G y'' Uᶜ) :=
        (hap y'') Uᶜ (hUclopen.isClosed.isOpen_compl.mem_nhds hg₀Uc)
      obtain ⟨F, hFcov⟩ := Set.isSyndeticSet_iff_exists_finset_mul_eq_univ.mp hsynd
      have hFne : F.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hmem : (1 : G) ∈ (F : Set G) * MulAction.returnTimes G y'' Uᶜ :=
          hFcov.symm ▸ mem_univ (1 : G)
        rcases Set.mem_mul.mp hmem with ⟨f, hf, -, -, -⟩
        rw [hemp, Finset.coe_empty] at hf
        exact hf
      let distImg : Finset ℝ := F.image fun f : G ↦ dist f⁻¹ (1 : G)
      have hdistImg_ne : distImg.Nonempty := hFne.image _
      let R : ℝ := distImg.max' hdistImg_ne + dist g₀ (1 : G) + 1
      have hR : 0 < R := by
        obtain ⟨f₀, hf₀⟩ := hFne
        have h0 : 0 ≤ distImg.max' hdistImg_ne :=
          dist_nonneg.trans (Finset.le_max' distImg (dist f₀⁻¹ (1 : G))
            (Finset.mem_image_of_mem _ hf₀))
        have h1 : 0 ≤ dist g₀ (1 : G) := dist_nonneg
        change 0 < distImg.max' hdistImg_ne + dist g₀ (1 : G) + 1
        linarith
      obtain ⟨g_c, hg_c_sub⟩ := hbig (horoball j) ⟨j, hjG, rfl⟩ R hR
      have hcov_mem : g_c * g₀⁻¹ ∈ (F : Set G) * MulAction.returnTimes G y'' Uᶜ :=
        hFcov.symm ▸ mem_univ _
      rcases Set.mem_mul.mp hcov_mem with ⟨f, hfF, h, hh_ret, hEq_mul⟩
      have hhg₀_eq : h * g₀ = f⁻¹ * g_c := by
        have h1 : f⁻¹ * (f * h) = f⁻¹ * (g_c * g₀⁻¹) := congrArg (f⁻¹ * ·) hEq_mul
        simp only [inv_mul_cancel_left] at h1
        rw [h1, mul_assoc, inv_mul_cancel_right]
      have hhg₀_ball : h * g₀ ∈ Metric.ball g_c R := by
        rw [hhg₀_eq, Metric.mem_ball]
        have hd_eq : dist (f⁻¹ * g_c) g_c = dist f⁻¹ (1 : G) := by
          simpa only [one_mul] using hd f⁻¹ 1 g_c
        rw [hd_eq]
        have hle_sup : dist f⁻¹ (1 : G) ≤ distImg.max' hdistImg_ne :=
          Finset.le_max' distImg (dist f⁻¹ (1 : G)) (Finset.mem_image_of_mem _ hfF)
        have h1 : 0 ≤ dist g₀ (1 : G) := dist_nonneg
        change dist f⁻¹ (1 : G) < distImg.max' hdistImg_ne + dist g₀ (1 : G) + 1
        linarith
      have hhg₀_H : h * g₀ ∈ horoball j := hg_c_sub hhg₀_ball
      simp only [mem_iInter, mem_preimage] at hy'H
      have hinU : (h * g₀) • y' ∈ U := hy'H (h * g₀) hhg₀_H
      have hinUc : (h * g₀) • y' ∈ Uᶜ := by
        rw [mul_smul]
        exact hh_ret
      exact hinUc hinU
  · exact forall_isAlmostPeriodicPt_of_isClosed_orbitClosureRel

end PointwiseAlmostPeriodic

/-! ### Corollaries 6.2, 6.3, and 6.4: Distal Factors, Cantor Actions, and Subshift Centralizers -/

section CantorCorollaries

/-- **Corollary 6.2 (`cor:factor_distals_are_equicontinuous`)**: Let $\pi : (X, T, G) \to (Y, S, G)$
be a factor map between compact metric dynamical systems where $X$ is zero-dimensional, $Y$ is
pointwise almost periodic, and $G$ admits a discrete proper right-invariant metric for which every
horoball contains arbitrarily large balls. Then $\pi$ is distal if and only if $\pi$ is
equicontinuous. -/
theorem isDistalFactor_iff_isEquicontinuousFactor_of_zeroDim
    {G X Y : Type*} [Group G]
    [MetricSpace X] [CompactSpace X] [ZeroDimensionalSpace X] [MulAction G X]
    [ContinuousConstSMul G X]
    [MetricSpace Y] [CompactSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (mG : MetricSpace G) (hprop : @ProperSpace G mG.toPseudoMetricSpace)
    (hdisc : @DiscreteTopology G mG.toUniformSpace.toTopologicalSpace)
    (hd : IsRightInvariantDist (@dist G mG.toDist))
    (hbig : ∀ H ∈ @groupHoroballs G _ mG, ∀ R : ℝ, 0 < R →
      ∃ g : G, @Metric.ball G mG.toPseudoMetricSpace g R ⊆ H)
    {π : X → Y} (hπ : IsFactorMap G π)
    (hY : ∀ y : Y, MulAction.IsAlmostPeriodicPt G y) :
    IsDistalFactor G π ↔ IsEquicontinuousFactor G π := by
  constructor
  · intro hdist
    let _ : MulAction G (fiberRel π) := fiberRelMulAction hπ.2.2
    have : ContinuousConstSMul G (fiberRel π) := continuousConstSMul_fiberRel hπ.2.2
    have : CompactSpace (fiberRel π) := isCompact_iff_compactSpace.mp (isCompact_fiberRel hπ.1)
    have : ZeroDimensionalSpace (fiberRel π) := zeroDimensionalSpace_fiberRel π
    have hap : ∀ p : fiberRel π, MulAction.IsAlmostPeriodicPt G p :=
      isAlmostPeriodicPt_fiberRel_of_isDistalFactor hπ hY hdist
    have hRcl : IsClosed (orbitClosureRel G (fiberRel π)) :=
      (forall_isAlmostPeriodicPt_iff_isClosed_orbitClosureRel mG hprop hdisc hd hbig).mp hap
    have hRP_sub : relRegionallyProximal G π ⊆ Set.diagonal X :=
      relRegionallyProximal_subset_diagonal_of_isClosed_orbitClosureRel hπ.1 hπ.2.2 hRcl
    have hRP_eq : relRegionallyProximal G π = Set.diagonal X :=
      subset_antisymm hRP_sub (diagonal_subset_relRegionallyProximal π)
    exact (isEquicontinuousFactor_iff_relRegionallyProximal_eq_diagonal hπ.2.2).mpr hRP_eq
  · exact IsEquicontinuousFactor.isDistalFactor hπ.2.2

/-- **Corollary 6.3 (`cor:NoDistalCantorAction`)**: Let $(X, T, G)$ be a topological dynamical
system where $X$ is a zero-dimensional compact metric space and $G$ admits a discrete proper
right-invariant metric for which every horoball contains arbitrarily large balls. Then the action
of $G$ is distal if and only if it is equicontinuous. -/
theorem isDistal_iff_isEquicontinuous_of_zeroDim
    {G X : Type*} [Group G]
    [MetricSpace X] [CompactSpace X] [ZeroDimensionalSpace X] [MulAction G X]
    [ContinuousConstSMul G X]
    (mG : MetricSpace G) (hprop : @ProperSpace G mG.toPseudoMetricSpace)
    (hdisc : @DiscreteTopology G mG.toUniformSpace.toTopologicalSpace)
    (hd : IsRightInvariantDist (@dist G mG.toDist))
    (hbig : ∀ H ∈ @groupHoroballs G _ mG, ∀ R : ℝ, 0 < R →
      ∃ g : G, @Metric.ball G mG.toPseudoMetricSpace g R ⊆ H) :
    MulAction.IsDistal G X ↔ MulAction.IsEquicontinuous G X := by
  let _ : MulAction G Unit :=
    { smul := fun _ _ ↦ ()
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have : ContinuousConstSMul G Unit := ⟨fun _ ↦ continuous_const⟩
  by_cases hne : Nonempty X
  · let π : X → Unit := fun _ ↦ ()
    have hπ : IsFactorMap G π :=
      ⟨continuous_const, fun _ ↦ ⟨Classical.arbitrary X, rfl⟩, fun _ _ ↦ rfl⟩
    have hY : ∀ y : Unit, MulAction.IsAlmostPeriodicPt G y := fun y ↦ by
      rw [MulAction.isAlmostPeriodicPt_iff]
      intro U hU
      have huniv : MulAction.returnTimes G y U = Set.univ := by
        ext g
        simp only [MulAction.mem_returnTimes_iff, mem_univ, iff_true]
        have : g • y = y := Subsingleton.elim _ _
        rw [this]
        exact mem_of_mem_nhds hU
      rw [huniv, Set.isSyndeticSet_iff_exists_finset_mul_eq_univ]
      refine ⟨{1}, ?_⟩
      ext g; simp
    rw [← isDistalFactor_iff_isDistal π, ← isEquicontinuousFactor_iff_isEquicontinuous π]
    exact isDistalFactor_iff_isEquicontinuousFactor_of_zeroDim mG hprop hdisc hd hbig hπ hY
  · have : IsEmpty X := not_nonempty_iff.mp hne
    constructor
    · intro _; exact ⟨fun x ↦ isEmptyElim x⟩
    · intro _; exact MulAction.isDistal_iff.mpr fun x ↦ isEmptyElim x

/-- **Corollary 6.4 (`cor:MeyerovitchSalo`, Meyerovitch–Salo)**: Let $X \subseteq A^G$ be a
$G$-subshift over a finite discrete alphabet $A$ for a group $G$, equipped with a compatible
metric (which always exists when $G$ is countable). Let
$N \le \mathrm{Cent}_{\mathrm{Homeo}(X)}(\langle T \rangle)$ be a finitely generated subgroup
of the shift centralizer. If every $N$-orbit in $X$ is finite, then $N$ is finite. -/
theorem finite_of_fg_centralizer_subshift_finite_orbits
    {A G : Type*} [TopologicalSpace A] [Finite A] [DiscreteTopology A] [Group G]
    (X : SymbolicDynamics.FullShift.MulSubshift A G)
    (mX : MetricSpace X)
    (hmX : mX.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X))
    (N : Subgroup (X ≃ₜ X))
    (hN_cent : (N : Set (X ≃ₜ X)) ⊆ Subgroup.centralizer (subshiftShiftSubgroup X : Set (X ≃ₜ X)))
    (hN_fg : N.FG)
    (hN_fin : ∀ x : X, (MulAction.orbit N x).Finite) :
    Finite N := by
  have : Fintype A := Fintype.ofFinite A
  have hcomp_orig : @CompactSpace X inferInstance := inferInstance
  have hzd_orig : @ZeroDimensionalSpace X inferInstance := by
    have : ZeroDimensionalSpace (G → A) := Pi.instZeroDimensionalSpace
    rw [zeroDimensionalSpace_iff_forall_isOpen]
    intro x U hU hxU
    rcases isOpen_induced_iff.mp hU with ⟨W, hW, rfl⟩
    obtain ⟨V, hVcl, hxV, hVW⟩ :=
      zeroDimensionalSpace_iff_forall_isOpen.mp this x.1 W hW hxU
    exact ⟨Subtype.val ⁻¹' V, hVcl.preimage continuous_subtype_val, hxV, preimage_mono hVW⟩
  obtain ⟨S_gen, hS_gen⟩ := hN_fg
  let P : Group.Generators N S_gen :=
    { val := fun s ↦ s.1
      closure_eq_top := by
        rw [eq_top_iff]
        rintro f _
        have hf_cl : f ∈ Subsemigroup.closure (S_gen : Set N) := by
          have : f ∈ (⊤ : Subsemigroup N) := mem_univ _
          exact hS_gen.symm ▸ this
        have hsub : (Subsemigroup.closure (S_gen : Set N) : Set N) ⊆
            (Subgroup.closure (Set.range fun s : S_gen ↦ s.1) : Set N) := by
          intro g hg
          induction hg using Subsemigroup.closure_induction with
          | mem y hy => exact Subgroup.subset_closure ⟨⟨y, hy⟩, rfl⟩
          | mul a b _ _ iha ihb => exact Subgroup.mul_mem _ iha ihb
        exact hsub hf_cl }
  let mN : MetricSpace N := rightWordMetricSpace P
  have hN_prop : @ProperSpace N mN.toPseudoMetricSpace := properSpace_rightWordMetricSpace P
  have hN_disc : @DiscreteTopology N mN.toUniformSpace.toTopologicalSpace := by
    let _ : MetricSpace N := mN
    rw [discreteTopology_iff_forall_isOpen]
    intro s
    rw [Metric.isOpen_iff]
    intro x hx
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, rightWordMetricSpace_dist] at hy
    have h0 : P.wordLength (y * x⁻¹) = 0 := by
      have : (P.wordLength (y * x⁻¹) : ℝ) < 1 := by linarith
      exact Nat.lt_one_iff.mp (by exact_mod_cast this)
    have hyx : y = x := mul_inv_eq_one.mp (P.wordLength_eq_zero_iff.mp h0)
    rwa [hyx]
  have hN_right : IsRightInvariantDist (@dist N mN.toDist) :=
    isRightInvariantDist_rightWordMetricSpace P
  have hN_big : ∀ H ∈ @groupHoroballs N _ mN, ∀ R : ℝ, 0 < R →
      ∃ g : N, @Metric.ball N mN.toPseudoMetricSpace g R ⊆ H :=
    exists_ball_subset_horoball_rightWordMetric P
  obtain ⟨ε₀, hε₀, hsep_cent⟩ := exists_uniform_sep_centralizer_subshift X mX hmX
  have hsep_N : ∃ ε₀ > 0, ∀ f ∈ N, ∀ g ∈ N, f ≠ g →
      ∃ x : X, ε₀ ≤ @dist X mX.toDist (f x) (g x) :=
    ⟨ε₀, hε₀, fun f hf g hg hne ↦ hsep_cent f g (hN_cent hf) (hN_cent hg) hne⟩
  let _ : MetricSpace X := mX.replaceTopology hmX.symm
  have : ContinuousConstSMul N X := ⟨fun f ↦ f.1.continuous⟩
  have hdist : MulAction.IsDistal N X := isDistal_of_finite_orbits N hN_fin
  have hequi : MulAction.IsEquicontinuous N X :=
    (isDistal_iff_isEquicontinuous_of_zeroDim mN hN_prop hN_disc hN_right hN_big).mp hdist
  exact finite_of_isEquicontinuous_of_uniform_sep N hsep_N

end CantorCorollaries

end Papers.arxiv_2210_00115
