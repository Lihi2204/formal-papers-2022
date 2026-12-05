module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2204_09769.LevelSeparation

import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Boundary Local Extrema and Absence of Interior Critical Points

Connectedness of boundary local extremum sets `Max_u` and `Min_u` vs. interior critical points
`C(u)` for planar harmonic functions on bounded Jordan domains (repaired `Theorem \ref{cu}`,
verified under standard Lean axioms).

## Main declarations

* `Papers.«arxiv-2204.09769».criticalSet_eq_empty_of_isConnected_boundaryLocalMaxSet`,
  `Papers.«arxiv-2204.09769».criticalSet_eq_empty_of_isConnected_boundaryLocalMinSet`,
  `Papers.«arxiv-2204.09769».not_isConnected_boundaryLocalMaxMin_of_nonempty_criticalSet`,
  `Papers.«arxiv-2204.09769».criticalSet_eq_empty_of_isConnected_boundaryLocalMaxOrMin`: repaired
  `Theorem \ref{cu}` linking connected boundary local extremum sets to `criticalSet u Ω = ∅`.

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769v1`): amended Theorem 2.10 (`lines 514-517`).

## Formalization notes

* The literal statement of Theorem 2.10 omits non-constancy of `u`, boundedness of `Ω`, and
  continuity on `closure Ω`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_09769

open Complex Filter InnerProductSpace Metric Real Set TauCeti Topology

section BoundaryExtremaAndCriticalSet

private lemma exists_boundaryLocalMax_of_component {u : ℂ → ℝ} {Ω : Set ℂ} {c : ℝ}
    (hΩ : IsJordanDomain Ω) (huc : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω)
    {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ {z ∈ Ω | c < u z}) (hz₁ : z₁ ∈ Ω)
    (hdiff : z₁ ∉ connectedComponentIn {z ∈ Ω | c < u z} z₀) :
    ∃ m ∈ boundaryLocalMaxSet u Ω, c < u m ∧
      ∃ δ > 0, Ω ∩ ball m δ ⊆ connectedComponentIn {z ∈ Ω | c < u z} z₀ := by
  let Uplus : Set ℂ := {z ∈ Ω | c < u z}
  let C : Set ℂ := connectedComponentIn Uplus z₀
  have hU_open : IsOpen Uplus := isOpen_iff_mem_nhds.mpr fun z ⟨hzΩ, hzu⟩ ↦
    Filter.inter_mem (hΩ.isOpen.mem_nhds hzΩ)
      ((hu z hzΩ).1.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hzu))
  have hC_open : IsOpen C := hU_open.connectedComponentIn
  have hC_conn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hz₀
  have hC_sub : C ⊆ Ω := (connectedComponentIn_subset Uplus z₀).trans fun _ h ↦ h.1
  have hC_cl_sub : closure C ⊆ closure Ω := closure_mono hC_sub
  obtain ⟨m, hm_cl, hm_max⟩ := (hΩ.isCompact_closure.of_isClosed_subset isClosed_closure
    hC_cl_sub).exists_isMaxOn ⟨z₀, subset_closure (mem_connectedComponentIn hz₀)⟩
    (huc.mono hC_cl_sub)
  have hm_gt : c < u m :=
    lt_of_lt_of_le hz₀.2 (hm_max (subset_closure (mem_connectedComponentIn hz₀)))
  have hm_in_C_of_Ω : ∀ y ∈ closure C, y ∈ Ω → c < u y → y ∈ C := fun y hy_cl hyΩ hy_gt ↦ by
    obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.isOpen_iff.mp hU_open y ⟨hyΩ, hy_gt⟩
    obtain ⟨w, hwC, hw_ball⟩ := Metric.mem_closure_iff.mp hy_cl ρ hρ
    have hy_comp : y ∈ connectedComponentIn Uplus w :=
      (convex_ball y ρ).isPreconnected.subset_connectedComponentIn
        (by simpa [mem_ball, dist_comm] using hw_ball) hball_ρ (mem_ball_self hρ)
    have hCw : connectedComponentIn Uplus w = C := (connectedComponentIn_eq hwC).symm
    exact hCw ▸ hy_comp
  have hm_not_Ω : m ∉ Ω := fun hmΩ ↦ by
    have hmC : m ∈ C := hm_in_C_of_Ω m hm_cl hmΩ hm_gt
    have hconst_cl : ∀ y ∈ closure C, u y = u m :=
      (TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen hC_open hmC hC_conn.isPreconnected
        (hu.mono hC_sub) fun x hx ↦ hm_max (subset_closure hx)).of_subset_closure
        (huc.mono hC_cl_sub) continuousOn_const subset_closure Subset.rfl
    have hfr_ne : (frontier C ∩ Ω).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have hsplit : Ω ⊆ C ∪ (Ω \ closure C) := fun y hy ↦ by
        by_cases hyC : y ∈ C
        · exact Or.inl hyC
        · refine Or.inr ⟨hy, fun hy_cl ↦ (Set.eq_empty_iff_forall_notMem.mp h_empty) y
            ⟨⟨hy_cl, fun hy_int ↦ hyC (interior_subset hy_int)⟩, hy⟩⟩
      rcases hΩ.isConnected.isPreconnected C (Ω \ closure C) hC_open
        (hΩ.isOpen.sdiff isClosed_closure) hsplit ⟨z₀, hz₀.1, mem_connectedComponentIn hz₀⟩
        ⟨z₁, hz₁, hz₁, fun hz₁_cl ↦ hdiff (hm_in_C_of_Ω z₁ hz₁_cl hz₁
          (hconst_cl z₁ hz₁_cl ▸ hm_gt))⟩ with ⟨_, _, hwC, hw2⟩
      exact hw2.2 (subset_closure hwC)
    obtain ⟨b, hb_fr, hbΩ⟩ := hfr_ne
    exact (Set.eq_empty_iff_forall_notMem.mp hC_open.inter_frontier_eq) b
      ⟨hm_in_C_of_Ω b hb_fr.1 hbΩ (hconst_cl b hb_fr.1 ▸ hm_gt), hb_fr⟩
  have hm_fr : m ∈ frontier Ω := hΩ.isOpen.frontier_eq.symm ▸ ⟨hC_cl_sub hm_cl, hm_not_Ω⟩
  have hgt_ev : ∀ᶠ z in 𝓝[closure Ω] m, c < u z :=
    huc m (frontier_subset_closure hm_fr) (isOpen_Ioi.mem_nhds hm_gt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgt_ev
  obtain ⟨ε, hε, hball_ε⟩ := hgt_ev
  obtain ⟨δ, hδ, K, hK_sub, hK_pre, hδ_sub⟩ :=
    hΩ.exists_isPreconnected_inter_ball_subset (a := m) hε
  obtain ⟨w, hwC, hw_ball⟩ := Metric.mem_closure_iff.mp hm_cl δ hδ
  have hK_U : K ⊆ Uplus := fun z hz ↦
    ⟨(hK_sub hz).1, hball_ε (mem_ball.mp (hK_sub hz).2) (subset_closure (hK_sub hz).1)⟩
  have hK_C : K ⊆ C := (hK_pre.subset_connectedComponentIn
    (hδ_sub ⟨hC_sub hwC, by simpa [mem_ball, dist_comm] using hw_ball⟩) hK_U).trans
    (connectedComponentIn_eq hwC).symm.subset
  have hδ_C : Ω ∩ ball m δ ⊆ C := hδ_sub.trans hK_C
  have hm_loc : IsLocalMaxOn u (closure Ω) m := by
    rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun z hz_ball hz_cl ↦ hm_max (closure_mono hδ_C ?_)⟩
    simpa [inter_comm] using
      isOpen_ball.inter_closure ⟨by simpa [mem_ball, dist_comm] using hz_ball, hz_cl⟩
  exact ⟨m, mem_boundaryLocalMaxSet_iff.mpr ⟨hm_fr, hm_loc⟩, hm_gt, δ, hδ, hδ_C⟩

/-- **Repaired Theorem (`cu`), maximum form**: if `u : ℂ → ℝ` is continuous on `closure Ω`,
harmonic and non-constant on a bounded Jordan domain `Ω ⊆ ℂ`, and `boundaryLocalMaxSet u Ω` is
connected, then `criticalSet u Ω = ∅`. -/
theorem criticalSet_eq_empty_of_isConnected_boundaryLocalMaxSet {u : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsJordanDomain Ω) (huc : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) (hmax : IsConnected (boundaryLocalMaxSet u Ω)) :
    criticalSet u Ω = ∅ := by
  by_contra hne
  rw [Set.eq_empty_iff_forall_notMem] at hne; push Not at hne
  obtain ⟨a, ha⟩ := hne
  obtain ⟨n, _, r, _, e, _, _, _, _, _, hz₀U, hz₁U, hz₁_not⟩ :=
    not_mem_connectedComponentIn_levelGt_of_mem_criticalSet hΩ hu hnc ha
  let Uplus : Set ℂ := {z ∈ Ω | u a < u z}
  let C₀ : Set ℂ := connectedComponentIn Uplus (e.symm ((r / 2 : ℝ) : ℂ))
  let C₁ : Set ℂ := connectedComponentIn Uplus
    (e.symm (((r / 2 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I)))
  have hdisj_C : Disjoint C₀ C₁ := Set.disjoint_left.mpr fun z hz0 hz1 ↦ by
    have hcomp : C₀ = C₁ :=
      (connectedComponentIn_eq (F := Uplus) hz0).trans
        (connectedComponentIn_eq (F := Uplus) hz1).symm
    have hz₁_C₀ : e.symm (((r / 2 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi / n : ℝ) * Complex.I)) ∈
        C₀ := hcomp.symm ▸ mem_connectedComponentIn hz₁U
    exact hz₁_not hz₁_C₀
  have hz₀_not_C₁ : e.symm ((r / 2 : ℝ) : ℂ) ∉ C₁ := fun h ↦
    (Set.disjoint_left.mp hdisj_C) (mem_connectedComponentIn hz₀U) h
  obtain ⟨m₀, hm₀, hm₀_gt, δ₀, hδ₀, hδ₀_C⟩ :=
    exists_boundaryLocalMax_of_component hΩ huc hu hz₀U hz₁U.1 hz₁_not
  obtain ⟨m₁, hm₁, _, δ₁, hδ₁, hδ₁_C⟩ :=
    exists_boundaryLocalMax_of_component hΩ huc hu hz₁U hz₀U.1 hz₀_not_C₁
  have hconst_max : ∀ x ∈ boundaryLocalMaxSet u Ω, u x = u m₀ := fun x hx ↦
    eqOn_const_of_isConnected_of_isLocalMaxOn hΩ huc Subset.rfl hmax x hx m₀ hm₀
  let A₀ : Set ℂ := {x ∈ boundaryLocalMaxSet u Ω | ∃ δ > 0, Ω ∩ ball x δ ⊆ C₀}
  have hm₁_not_A₀ : m₁ ∉ A₀ := by
    rintro ⟨_, δ, hδ, hδ_C⟩
    obtain ⟨w, hwΩ, hw_ball⟩ := Metric.mem_closure_iff.mp
      (mem_boundaryLocalMaxSet_iff.mp hm₁).1.1 (min δ δ₁) (lt_min hδ hδ₁)
    have hwb : w ∈ ball m₁ (min δ δ₁) := by simpa [mem_ball, dist_comm] using hw_ball
    exact (Set.disjoint_left.mp hdisj_C)
      (hδ_C ⟨hwΩ, ball_subset_ball (min_le_left _ _) hwb⟩)
      (hδ₁_C ⟨hwΩ, ball_subset_ball (min_le_right _ _) hwb⟩)
  let B₀ : Set (boundaryLocalMaxSet u Ω) := (Subtype.val : boundaryLocalMaxSet u Ω → ℂ) ⁻¹' A₀
  have hB₀_open : IsOpen B₀ := isOpen_iff_mem_nhds.mpr fun ⟨x, _⟩ ⟨_, δ, hδ, hδ_C⟩ ↦
    Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun ⟨y, hy⟩ hy_ball ↦ by
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball y
        (by simpa [Subtype.dist_eq] using hy_ball)
      exact ⟨hy, ρ, hρ, (inter_subset_inter_right Ω hρ_sub).trans hδ_C⟩⟩
  have hB₀_closed : IsClosed B₀ := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    rintro ⟨x, hx⟩ hx_not
    have hx_fr : x ∈ frontier Ω := (mem_boundaryLocalMaxSet_iff.mp hx).1
    have hgt_ev : ∀ᶠ z in 𝓝[closure Ω] x, u a < u z :=
      huc x (frontier_subset_closure hx_fr)
        (isOpen_Ioi.mem_nhds ((hconst_max x hx).symm ▸ hm₀_gt))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgt_ev
    obtain ⟨ε, hε, hball_ε⟩ := hgt_ev
    obtain ⟨δ, hδ, K, hK_sub, hK_pre, hδ_sub⟩ :=
      hΩ.exists_isPreconnected_inter_ball_subset (a := x) hε
    obtain ⟨y₀, hy₀Ω, hy₀_ball⟩ := Metric.mem_closure_iff.mp hx_fr.1 δ hδ
    have hK_U : K ⊆ Uplus := fun z hz ↦
      ⟨(hK_sub hz).1, hball_ε (mem_ball.mp (hK_sub hz).2) (subset_closure (hK_sub hz).1)⟩
    have hK_Cx : K ⊆ connectedComponentIn Uplus y₀ := hK_pre.subset_connectedComponentIn
      (hδ_sub ⟨hy₀Ω, by simpa [mem_ball, dist_comm] using hy₀_ball⟩) hK_U
    have hCx_disj : Disjoint (connectedComponentIn Uplus y₀) C₀ :=
      Set.disjoint_left.mpr fun z hzCx hzC₀ ↦ by
        have heq : connectedComponentIn Uplus y₀ = C₀ :=
          (connectedComponentIn_eq (F := Uplus) hzCx).trans
            (connectedComponentIn_eq (F := Uplus) hzC₀).symm
        exact hx_not ⟨hx, δ, hδ, hδ_sub.trans (heq ▸ hK_Cx)⟩
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun ⟨y, hy⟩ hy_ball ⟨_, ρ, hρ, hρ_C⟩ ↦ ?_⟩
    obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball y
      (by simpa [Subtype.dist_eq] using hy_ball)
    obtain ⟨w, hwΩ, hw_ball⟩ := Metric.mem_closure_iff.mp
      (mem_boundaryLocalMaxSet_iff.mp hy).1.1 (min ρ ρ₁) (lt_min hρ hρ₁)
    have hwb : w ∈ ball y (min ρ ρ₁) := by simpa [mem_ball, dist_comm] using hw_ball
    exact (Set.disjoint_left.mp hCx_disj)
      (hK_Cx (hδ_sub ⟨hwΩ, hρ₁_sub (ball_subset_ball (min_le_right _ _) hwb)⟩))
      (hρ_C ⟨hwΩ, ball_subset_ball (min_le_left _ _) hwb⟩)
  have : ConnectedSpace (boundaryLocalMaxSet u Ω) := isConnected_iff_connectedSpace.mp hmax
  have hB₀_univ : B₀ = univ := (isClopen_iff.mp ⟨hB₀_closed, hB₀_open⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨⟨m₀, hm₀⟩, hm₀, δ₀, hδ₀, hδ₀_C⟩)
  exact hm₁_not_A₀ (show (⟨m₁, hm₁⟩ : boundaryLocalMaxSet u Ω) ∈ B₀ from hB₀_univ ▸ trivial)

/-- **Repaired Theorem (`cu`), minimum form**: if `u : ℂ → ℝ` is continuous on `closure Ω`,
harmonic and non-constant on a bounded Jordan domain `Ω ⊆ ℂ`, and `boundaryLocalMinSet u Ω` is
connected, then `criticalSet u Ω = ∅`. -/
theorem criticalSet_eq_empty_of_isConnected_boundaryLocalMinSet {u : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsJordanDomain Ω) (huc : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) (hmin : IsConnected (boundaryLocalMinSet u Ω)) :
    criticalSet u Ω = ∅ := by
  have hnc_neg : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, (-u) z = (-u) w := fun h ↦
    hnc fun z hz w hw ↦ neg_inj.mp (h z hz w hw)
  rw [← criticalSet_neg]
  exact criticalSet_eq_empty_of_isConnected_boundaryLocalMaxSet hΩ huc.neg hu.neg hnc_neg
    (boundaryLocalMinSet_eq_boundaryLocalMaxSet_neg u Ω ▸ hmin)

/-- **Repaired Theorem (`cu`), contrapositive form**: if a continuous-on-closure non-constant
harmonic function `u` on a bounded Jordan domain `Ω` has at least one interior critical point,
then neither `boundaryLocalMaxSet u Ω` nor `boundaryLocalMinSet u Ω` is connected. -/
theorem not_isConnected_boundaryLocalMaxMin_of_nonempty_criticalSet {u : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsJordanDomain Ω) (huc : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) (hc : (criticalSet u Ω).Nonempty) :
    ¬ IsConnected (boundaryLocalMaxSet u Ω) ∧ ¬ IsConnected (boundaryLocalMinSet u Ω) :=
  ⟨fun hmax ↦ hc.ne_empty
      (criticalSet_eq_empty_of_isConnected_boundaryLocalMaxSet hΩ huc hu hnc hmax),
   fun hmin ↦ hc.ne_empty
      (criticalSet_eq_empty_of_isConnected_boundaryLocalMinSet hΩ huc hu hnc hmin)⟩

/-- **Repaired Theorem (`cu`), disjunctive form**: if `u : ℂ → ℝ` is continuous on `closure Ω`,
harmonic and non-constant on a bounded Jordan domain `Ω ⊆ ℂ`, and either
`boundaryLocalMaxSet u Ω` or `boundaryLocalMinSet u Ω` is connected, then
`criticalSet u Ω = ∅`. -/
theorem criticalSet_eq_empty_of_isConnected_boundaryLocalMaxOrMin {u : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsJordanDomain Ω) (huc : ContinuousOn u (closure Ω)) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w)
    (hext : IsConnected (boundaryLocalMaxSet u Ω) ∨ IsConnected (boundaryLocalMinSet u Ω)) :
    criticalSet u Ω = ∅ :=
  hext.elim (criticalSet_eq_empty_of_isConnected_boundaryLocalMaxSet hΩ huc hu hnc)
    (criticalSet_eq_empty_of_isConnected_boundaryLocalMinSet hΩ huc hu hnc)

end BoundaryExtremaAndCriticalSet

end Papers.arxiv_2204_09769
