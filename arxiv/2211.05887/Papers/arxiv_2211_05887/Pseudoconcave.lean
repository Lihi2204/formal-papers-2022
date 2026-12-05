module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Slodkowski, "Compact pseudoconcave
   sets", arXiv:2211.05887, https://arxiv.org/abs/2211.05887v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05887.Defs

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Order.Zorn
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

/-!
# Pseudoconcave Sets, Liouville Sets, Boundary Maximum Principle, and Nucleus (`arXiv:2211.05887`)

Formalizes Section 1 (`Proposition 1.4`, `Proposition 1.5`, `Proposition 1.6`, `Corollary 1.7`)
and the supporting coordinate-ball boundary maximum principle (`[Sl86, Prop. 2.3(ii)]`),
singleton non-pseudoconcavity, and nucleus maximality from Zbigniew Slodkowski, *On compact
pseudoconcave sets* (`arXiv:2211.05887v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_05887.exists_mem_relBoundary_le_of_isLocalMaximumSet`,
  `Papers.arxiv_2211_05887.exists_mem_relBoundary_ge_of_isLocalMaximumSet`: coordinate-ball
  boundary maximum principles (`[Sl86, Prop. 2.3(ii)]`) for local maximum sets.
* `Papers.arxiv_2211_05887.not_isLocalMaximumSet_singleton`,
  `Papers.arxiv_2211_05887.IsLocalMaximumSet.nontrivial`,
  `Papers.arxiv_2211_05887.IsPseudoconcaveSet.nontrivial`: no singleton is a local maximum set;
  every nonempty local maximum or pseudoconcave set contains at least two points.
* `Papers.arxiv_2211_05887.isLocalMaximumSet_closure_of_forall_isPseudoconcaveSet`,
  `Papers.arxiv_2211_05887.isPseudoconcaveSet_closure_sUnion`,
  `Papers.arxiv_2211_05887.isPseudoconcaveSet_pshNucleus`,
  `Papers.arxiv_2211_05887.isGreatest_pshNucleus`: closure of a union of pseudoconcave sets is
  pseudoconcave, and the nucleus `n(K)` of a closed set `K` is its largest pseudoconcave subset.
* `Papers.arxiv_2211_05887.IsLiouvilleSet.isPseudoconcaveSet`,
  `Papers.arxiv_2211_05887.IsLiouvilleSet.subset_pshCore`,
  `Papers.arxiv_2211_05887.IsLiouvilleSet.pshCore_eq`: Proposition 1.4(a)-(b) and source
  errata witnesses (`exists_singleton_const_psh_not_pseudoconcave`,
  `exists_liouville_not_subset_pshCore_of_not_subset`).
* `Papers.arxiv_2211_05887.exists_minimalPseudoconcaveSet_subset`: Proposition 1.5 (every
  nonempty compact pseudoconcave set contains a minimal compact pseudoconcave subset).
* `Papers.arxiv_2211_05887.isPseudoconcaveSet_argmax_of_isManifoldPlurisubharmonicOn`,
  `Papers.arxiv_2211_05887.IsMinimalPseudoconcaveSet.eq_on_of_isManifoldPlurisubharmonicOn`,
  `Papers.arxiv_2211_05887.IsMinimalPseudoconcaveSet.isLiouvilleSet`: Proposition 1.6 and
  Corollary 1.7.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace Papers.arxiv_2211_05887

/-! ### Coordinate-ball helpers and boundary maximum principle (`[Sl86, Prop. 2.3(ii)]`) -/

section ManifoldHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma isSmoothPshOn_congr {k : ℕ∞} {u₁ u₂ : M → ℝ} {U : Set M}
    (hu : IsSmoothPshOn I k u₁ U) (heq : EqOn u₁ u₂ U) : IsSmoothPshOn I k u₂ U := by
  rw [isSmoothPshOn_iff] at hu ⊢
  refine ⟨hu.1, hu.2.1.congr heq.symm, hu.2.2.congr I fun z hz ↦ ?_⟩
  simp only [heq hz]

private lemma isSmoothPshOn_union_of_isOpen {k : ℕ∞} {u : M → ℝ} {U₁ U₂ : Set M}
    [IsManifold I ω M] [FiniteDimensional ℂ E]
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hu₁ : IsSmoothPshOn I k u U₁) (hu₂ : IsSmoothPshOn I k u U₂) :
    IsSmoothPshOn I k u (U₁ ∪ U₂) := by
  rw [isSmoothPshOn_iff]
  refine ⟨hU₁.union hU₂, fun z hz ↦ ?_, Complex.isManifoldPlurisubharmonicOn_of_locally_manifold
    I (hU₁.union hU₂) fun z hz ↦ ?_⟩
  · rcases hz with hz₁ | hz₂
    · exact ((hu₁.contMDiffOn I z hz₁).contMDiffAt (hU₁.mem_nhds hz₁)).contMDiffWithinAt
    · exact ((hu₂.contMDiffOn I z hz₂).contMDiffAt (hU₂.mem_nhds hz₂)).contMDiffWithinAt
  · rcases hz with hz₁ | hz₂
    · exact ⟨U₁, hU₁, hz₁, subset_union_left, hu₁.isManifoldPlurisubharmonicOn I⟩
    · exact ⟨U₂, hU₂, hz₂, subset_union_right, hu₂.isManifoldPlurisubharmonicOn I⟩

private lemma extChartAt_restrictScalars_eq (x : M) :
    extChartAt (I.restrictScalars ℝ) x = extChartAt I x := by
  ext y
  · simp [extChartAt, OpenPartialHomeomorph.extend]
  · simp [extChartAt, OpenPartialHomeomorph.extend]
  · simp [extChartAt]

omit [I.Boundaryless] in
private lemma isOpen_extChartAt_preimage (x : M) {s : Set E} (hs : IsOpen s) :
    IsOpen ((extChartAt I x).source ∩ extChartAt I x ⁻¹' s) :=
  (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hs

private lemma isOpen_extChartAt_target_inter (x : M) {U : Set M} (hU : IsOpen U) :
    IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) :=
  (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hU

private lemma exists_coordBall_subset {V : Set M} (hV : IsOpen V) {p : M} (hp : p ∈ V) :
    ∃ r : ℝ, 0 < r ∧ closedBall (extChartAt I p p) r ⊆ (extChartAt I p).target ∧
      (extChartAt I p).symm '' closedBall (extChartAt I p p) r ⊆ V := by
  let Ω := (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' V
  have hΩ_open : IsOpen Ω := isOpen_extChartAt_target_inter I p hV
  have hpΩ : extChartAt I p p ∈ Ω := by
    refine ⟨mem_extChartAt_target p, ?_⟩
    rw [Set.mem_preimage, (extChartAt I p).left_inv (mem_extChartAt_source p)]
    exact hp
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ_open (extChartAt I p p) hpΩ
  refine ⟨R / 2, half_pos hR, ?_, ?_⟩
  · exact (closedBall_subset_ball (half_lt_self hR)).trans (hball.trans inter_subset_left)
  · rintro _ ⟨w, hw, rfl⟩
    exact (hball (closedBall_subset_ball (half_lt_self hR) hw)).2

omit [I.Boundaryless] in
private lemma isCompact_coordBall_symm [FiniteDimensional ℂ E] (c₀ : M) {r : ℝ}
    (hr_tgt : closedBall (extChartAt I c₀ c₀) r ⊆ (extChartAt I c₀).target) :
    IsCompact ((extChartAt I c₀).symm '' closedBall (extChartAt I c₀ c₀) r) :=
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  (isCompact_closedBall _ r).image_of_continuousOn
    ((continuousOn_extChartAt_symm c₀).mono hr_tgt)

private lemma isLocalMaximumSet_nontrivial_model [FiniteDimensional ℂ E] [IsManifold I ω M]
    [T2Space M] {X : Set M} (hX : IsLocalMaximumSet I X) (hne : X.Nonempty) :
    Nontrivial E := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  obtain ⟨p, hp⟩ := hne
  let V₀ : Set M := (extChartAt I p).source
  have hV₀_open : IsOpen V₀ := isOpen_extChartAt_source p
  obtain ⟨v, W, hW_open, hpW, hWV₀, hv_sm, _, hW_strict⟩ :=
    Complex.exists_contMDiff_isStrictlyPlurisubharmonicOn_ball I hV₀_open
      (mem_extChartAt_source p)
  have hW_eq : W = {p} := by
    ext x
    constructor
    · intro hx
      have hx_src : x ∈ (extChartAt I p).source := hWV₀ hx
      have heq : extChartAt I p x = extChartAt I p p := Subsingleton.elim _ _
      exact (extChartAt I p).injOn hx_src (mem_extChartAt_source p) heq
    · rintro rfl
      exact hpW
  rw [isLocalMaximumSet_iff] at hX
  have hv_smooth : IsSmoothPshOn I ⊤ v W :=
    (isSmoothPshOn_iff I).2 ⟨hW_open, hv_sm.contMDiffOn, hW_strict.isManifoldPlurisubharmonicOn I⟩
  refine hX.2 ⟨p, W, v, hp, hW_open, hpW, hv_smooth, hW_strict, fun x hx hne' ↦ ?_⟩
  exfalso
  apply hne'
  have hxW : x ∈ W := hx.1
  rwa [hW_eq, mem_singleton_iff] at hxW

private lemma relBoundary_coordBall_eq [FiniteDimensional ℂ E] [T2Space M]
    (c₀ : M) {r : ℝ} (hr : 0 < r)
    (hr_tgt : closedBall (extChartAt I c₀ c₀) r ⊆ (extChartAt I c₀).target) :
    relBoundary ((extChartAt I c₀).source ∩
        extChartAt I c₀ ⁻¹' ball (extChartAt I c₀ c₀) r) =
      (extChartAt I c₀).symm '' sphere (extChartAt I c₀ c₀) r := by
  let e := extChartAt I c₀
  let w₀ := e c₀
  let B_M : Set M := e.source ∩ e ⁻¹' ball w₀ r
  let K_M : Set M := e.symm '' closedBall w₀ r
  have hK_comp : IsCompact K_M := isCompact_coordBall_symm I c₀ hr_tgt
  have hK_closed : IsClosed K_M := hK_comp.isClosed
  have hB_img : e.symm '' ball w₀ r = B_M := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw_tgt : w ∈ e.target := hr_tgt (ball_subset_closedBall hw)
      refine ⟨e.map_target hw_tgt, ?_⟩
      rw [Set.mem_preimage, e.right_inv hw_tgt]
      exact hw
    · intro hx
      exact ⟨e x, hx.2, e.left_inv hx.1⟩
  have hcl_eq : closure B_M = K_M := by
    refine Subset.antisymm (closure_minimal (fun x hx ↦ ?_) hK_closed) fun x hx ↦ ?_
    · exact ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩
    · obtain ⟨w, hw, rfl⟩ := hx
      have hw_cl : w ∈ closure (ball w₀ r) := by
        rw [closure_ball w₀ hr.ne']
        exact hw
      have hcont : ContinuousAt e.symm w :=
        (continuousOn_extChartAt_symm c₀).continuousAt
          ((isOpen_extChartAt_target c₀).mem_nhds (hr_tgt hw))
      rw [mem_closure_iff_nhds]
      intro U hU
      have hpre : e.symm ⁻¹' U ∈ 𝓝 w := hcont.preimage_mem_nhds hU
      obtain ⟨y, hy_pre, hy_ball⟩ := mem_closure_iff_nhds.1 hw_cl (e.symm ⁻¹' U) hpre
      exact ⟨e.symm y, hy_pre, hB_img.subset ⟨y, hy_ball, rfl⟩⟩
  rw [relBoundary_def, hcl_eq]
  ext x
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hx_nB⟩
    refine ⟨w, ?_, rfl⟩
    rw [← closedBall_sdiff_ball]
    exact ⟨hw, fun hw_ball ↦ hx_nB (hB_img.subset ⟨w, hw_ball, rfl⟩)⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨w, sphere_subset_closedBall hw, rfl⟩, fun hxB ↦ ?_⟩
    have hw_tgt : w ∈ e.target := hr_tgt (sphere_subset_closedBall hw)
    have hmem : e (e.symm w) ∈ ball w₀ r := hxB.2
    rw [e.right_inv hw_tgt] at hmem
    exact (mem_sphere.1 hw).not_lt (mem_ball.1 hmem)

end ManifoldHelpers

section BoundaryMaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [T2Space M]

private lemma exists_mem_relBoundary_le_of_isLocalMaximumSet_chart
    {X : Set M} (hX : IsLocalMaximumSet I X) (c₀ : M)
    {z₀ : M} (hz₀ : z₀ ∈ X) {r : ℝ} (hr : 0 < r)
    (hz₀_ball : z₀ ∈ (extChartAt I c₀).source ∩
      extChartAt I c₀ ⁻¹' ball (extChartAt I c₀ c₀) r)
    {V : Set M} (hV : IsOpen V)
    (hr_tgt : closedBall (extChartAt I c₀ c₀) r ⊆ (extChartAt I c₀).target)
    (hr_V : (extChartAt I c₀).symm '' closedBall (extChartAt I c₀ c₀) r ⊆ V)
    (hX_comp : IsCompact (X ∩ (extChartAt I c₀).symm '' closedBall (extChartAt I c₀ c₀) r))
    {ϕ : M → EReal} (hϕ : Complex.IsManifoldPlurisubharmonicOn I ϕ V)
    {c₀_val : ℝ} (hc₀ : (c₀_val : EReal) < ϕ z₀) :
    ∃ x ∈ X ∩ relBoundary ((extChartAt I c₀).source ∩
        extChartAt I c₀ ⁻¹' ball (extChartAt I c₀ c₀) r),
      (c₀_val : EReal) ≤ ϕ x := by
  classical
  have : Nontrivial E := isLocalMaximumSet_nontrivial_model I hX ⟨z₀, hz₀⟩
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let e := extChartAt I c₀
  let w_c : E := e c₀
  let w₀ : E := e z₀
  let B_E : Set E := ball w_c r
  let K_E : Set E := closedBall w_c r
  let S_E : Set E := sphere w_c r
  let B_M : Set M := e.source ∩ e ⁻¹' B_E
  let K_M : Set M := e.symm '' K_E
  have hrel_eq : relBoundary B_M = e.symm '' S_E :=
    relBoundary_coordBall_eq I c₀ hr hr_tgt
  by_contra hcontra
  push Not at hcontra
  have hbnd_lt : ∀ x ∈ X ∩ relBoundary B_M, ϕ x < (c₀_val : EReal) := hcontra
  let Ω_E : Set E := e.target ∩ e.symm ⁻¹' V
  have hΩ_E_open : IsOpen Ω_E := isOpen_extChartAt_target_inter I c₀ hV
  have hK_Ω : K_E ⊆ Ω_E := fun w hw ↦ ⟨hr_tgt hw, hr_V ⟨w, hw, rfl⟩⟩
  let ϕ_E : E → EReal := ϕ ∘ e.symm
  have hϕ_E_psh : Complex.IsPlurisubharmonicOn ϕ_E Ω_E :=
    (Complex.isManifoldPlurisubharmonicOn_iff I).1 hϕ c₀
  let v : E → ℝ := fun w ↦ (max (ϕ_E w) (((c₀_val - 1 : ℝ) : EReal))).toReal
  have hv_coe : ∀ w ∈ Ω_E, (v w : EReal) = max (ϕ_E w) (((c₀_val - 1 : ℝ) : EReal)) := by
    intro w hw
    have hlt_top : max (ϕ_E w) (((c₀_val - 1 : ℝ) : EReal)) ≠ ⊤ := by
      rw [ne_eq, max_eq_top]
      exact not_or.2 ⟨(hϕ_E_psh.lt_top hw).ne, EReal.coe_ne_top _⟩
    have hgt_bot : max (ϕ_E w) (((c₀_val - 1 : ℝ) : EReal)) ≠ ⊥ := by
      have h1 : ⊥ < (((c₀_val - 1 : ℝ) : EReal)) := EReal.bot_lt_coe _
      have h2 : (((c₀_val - 1 : ℝ) : EReal)) ≤ max (ϕ_E w) (((c₀_val - 1 : ℝ) : EReal)) :=
        le_max_right _ _
      exact (h1.trans_le h2).ne'
    exact EReal.coe_toReal hlt_top hgt_bot
  have hv_psh : Complex.IsPlurisubharmonicOn (fun w ↦ (v w : EReal)) Ω_E := by
    refine (hϕ_E_psh.max (Complex.isPlurisubharmonicOn_coe_const (c₀_val - 1) Ω_E)).congr ?_
    intro w hw
    exact (hv_coe w hw).symm
  have hv_bdd : ∀ w ∈ Ω_E, c₀_val - 1 ≤ v w := by
    intro w hw
    rw [← EReal.coe_le_coe_iff, hv_coe w hw]
    exact le_max_right _ _
  have hw₀_ball : w₀ ∈ B_E := hz₀_ball.2
  have hw₀_K : w₀ ∈ K_E := ball_subset_closedBall hw₀_ball
  have hw₀_Ω : w₀ ∈ Ω_E := hK_Ω hw₀_K
  have hϕ_w₀ : ϕ_E w₀ = ϕ z₀ := by
    dsimp only [ϕ_E, Function.comp_apply, w₀]
    rw [e.left_inv hz₀_ball.1]
  have hz₀_V : z₀ ∈ V := by
    simpa [w₀, e.left_inv hz₀_ball.1] using (hK_Ω hw₀_K).2
  have hϕ_z₀_lt_top : ϕ z₀ < ⊤ := hϕ.lt_top I hz₀_V
  let m₀ : ℝ := v w₀
  have hm₀_coe : (m₀ : EReal) = ϕ z₀ := by
    dsimp only [m₀]
    rw [hv_coe w₀ hw₀_Ω, hϕ_w₀, max_eq_left]
    exact le_trans (EReal.coe_le_coe_iff.2 (by linarith)) hc₀.le
  have hc₀_lt_m₀ : c₀_val < m₀ := by
    rwa [← EReal.coe_lt_coe_iff, hm₀_coe]
  let X_E : Set E := K_E ∩ e.symm ⁻¹' X
  have hX_E_eq : X_E = e '' (X ∩ K_M) := by
    ext w
    constructor
    · rintro ⟨hwK, hwX⟩
      refine ⟨e.symm w, ⟨hwX, ⟨w, hwK, rfl⟩⟩, e.right_inv (hr_tgt hwK)⟩
    · rintro ⟨x, ⟨hxX, ⟨w', hw'K, rfl⟩⟩, rfl⟩
      rw [e.right_inv (hr_tgt hw'K)]
      exact ⟨hw'K, by simpa [e.right_inv (hr_tgt hw'K)] using hxX⟩
  have hX_M_src : X ∩ K_M ⊆ e.source := fun _ ⟨_, ⟨w, hw, hw_eq⟩⟩ ↦
    hw_eq ▸ e.map_target (hr_tgt hw)
  have hX_E_comp : IsCompact X_E := by
    rw [hX_E_eq]
    exact hX_comp.image_of_continuousOn ((continuousOn_extChartAt c₀).mono hX_M_src)
  let X_S : Set E := S_E ∩ e.symm ⁻¹' X
  have hX_S_eq : X_S = S_E ∩ X_E := by
    ext w
    constructor
    · intro ⟨hwS, hwX⟩
      exact ⟨hwS, ⟨sphere_subset_closedBall hwS, hwX⟩⟩
    · intro ⟨hwS, ⟨_, hwX⟩⟩
      exact ⟨hwS, hwX⟩
  have hX_S_comp : IsCompact X_S := by
    rw [hX_S_eq]
    exact hX_E_comp.inter_left isClosed_sphere
  let U_lt : Set E := {w ∈ Ω_E | (v w : EReal) < (c₀_val : EReal)}
  have hU_lt_open : IsOpen U_lt :=
    Complex.isOpen_sublevel_of_upperSemicontinuousOn hΩ_E_open hv_psh.upperSemicontinuousOn _
  have hX_S_sub : X_S ⊆ U_lt := by
    intro w ⟨hwS, hwX⟩
    have hwK : w ∈ K_E := sphere_subset_closedBall hwS
    refine ⟨hK_Ω hwK, ?_⟩
    rw [hv_coe w (hK_Ω hwK), max_lt_iff]
    refine ⟨?_, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    refine hbnd_lt (e.symm w) ⟨hwX, ?_⟩
    rw [hrel_eq]
    exact ⟨w, hwS, rfl⟩
  obtain ⟨ρ₁, hρ₁_pos, hthick₁⟩ := hX_S_comp.exists_cthickening_subset_open hU_lt_open hX_S_sub
  obtain ⟨δ₀, hδ₀_pos, _, happrox⟩ :=
    Complex.exists_contDiff_isPlurisubharmonicOn_approx_of_bddBelow hΩ_E_open
      (isCompact_closedBall w_c r) hK_Ω hv_bdd hv_psh
  let ρ : ℝ := min (δ₀ / 2) ρ₁
  have hρ_mem : ρ ∈ Ioo 0 δ₀ :=
    ⟨lt_min (half_pos hδ₀_pos) hρ₁_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)⟩
  obtain ⟨W_sm, vSm, hW_sm_open, hK_Wsm, _, hvSm_sm, hvSm_psh, hv_le_vSm, hvSm_max⟩ :=
    happrox ρ hρ_mem
  have hvSm_w₀ : m₀ ≤ vSm w₀ := hv_le_vSm w₀ (hK_Wsm hw₀_K)
  have hvSm_S : ∀ w ∈ X_S, vSm w ≤ c₀_val := by
    intro w hw
    refine hvSm_max w (hK_Wsm (sphere_subset_closedBall hw.1)) c₀_val fun y hy ↦ ?_
    have hy_cthick : y ∈ cthickening ρ₁ X_S := by
      refine mem_cthickening_iff.2 ((infEDist_le_edist_of_mem hw).trans ?_)
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal ((mem_closedBall.1 hy).trans (min_le_right _ _))
    have hy_lt : (v y : EReal) < (c₀_val : EReal) := (hthick₁ hy_cthick).2
    exact (EReal.coe_lt_coe_iff.1 hy_lt).le
  let d : ℕ := Module.finrank ℂ E
  let L : E ≃L[ℂ] EuclideanSpace ℂ (Fin d) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin d) ℂ).symm
  let q : E → ℝ := fun w ↦ ‖L (w - w₀)‖ ^ 2
  have hq_sm : ContDiff ℝ ∞ q :=
    (contDiff_norm_sq ℂ).comp
      ((L.toContinuousLinearMap.contDiff.comp
        (contDiff_id.sub contDiff_const)).restrict_scalars ℝ)
  obtain ⟨M_q, hM_q⟩ := (isCompact_closedBall w_c r).exists_bound_of_continuousOn
    hq_sm.continuous.continuousOn
  let M_q' : ℝ := max M_q 0 + 1
  have hM_q'_pos : 0 < M_q' := by positivity
  let δ : ℝ := (m₀ - c₀_val) / (2 * M_q')
  have hδ_pos : 0 < δ := div_pos (sub_pos.2 hc₀_lt_m₀) (by positivity)
  have hδq_le : ∀ w ∈ K_E, δ * q w ≤ (m₀ - c₀_val) / 2 := fun w hw ↦ by
    have h1 := hM_q w hw
    rw [Real.norm_eq_abs] at h1
    have hq_le : q w ≤ M_q' :=
      (le_abs_self _).trans (h1.trans ((le_max_left M_q 0).trans (by linarith)))
    calc δ * q w ≤ δ * M_q' := mul_le_mul_of_nonneg_left hq_le hδ_pos.le
      _ = (m₀ - c₀_val) / 2 := by dsimp [δ]; field_simp [hM_q'_pos.ne']
  let f₀ : E → ℝ := fun w ↦ vSm w + δ * q w
  have hf₀_cont : Continuous f₀ := hvSm_sm.continuous.add (continuous_const.mul hq_sm.continuous)
  have hw₀_XE : w₀ ∈ X_E := ⟨hw₀_K, by
    dsimp [w₀]
    rwa [Set.mem_preimage, e.left_inv hz₀_ball.1]⟩
  obtain ⟨p₁, hp₁_XE, hp₁_max⟩ :=
    hX_E_comp.exists_isMaxOn ⟨w₀, hw₀_XE⟩ hf₀_cont.continuousOn
  have hf₀_w₀ : m₀ ≤ f₀ w₀ := by
    have hqw₀ : q w₀ = 0 := by simp [q]
    dsimp only [f₀]
    rw [hqw₀, mul_zero, add_zero]
    exact hvSm_w₀
  have hp₁_nS : p₁ ∉ X_S := by
    intro hp₁_S
    have h1 : f₀ p₁ ≤ c₀_val + (m₀ - c₀_val) / 2 :=
      add_le_add (hvSm_S p₁ hp₁_S) (hδq_le p₁ hp₁_XE.1)
    have h2 : f₀ w₀ ≤ f₀ p₁ := hp₁_max hw₀_XE
    linarith
  have hp₁_ball : p₁ ∈ B_E := by
    have hp₁_nSph : p₁ ∉ S_E := fun hp₁_S ↦ hp₁_nS ⟨hp₁_S, hp₁_XE.2⟩
    have hp₁_diff : p₁ ∈ K_E \ S_E := ⟨hp₁_XE.1, hp₁_nSph⟩
    rwa [closedBall_sdiff_sphere] at hp₁_diff
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ_pos
  let q_p₁ : E → ℝ := fun w ↦ ‖L (w - p₁)‖ ^ 2
  let q_diff : E → ℝ := fun w ↦ δ * q w - η * q_p₁ w
  let g : E → ℝ := fun w ↦ vSm w + q_diff w
  have hqp₁_sm : ContDiff ℝ ∞ q_p₁ :=
    (contDiff_norm_sq ℂ).comp
      ((L.toContinuousLinearMap.contDiff.comp
        (contDiff_id.sub contDiff_const)).restrict_scalars ℝ)
  have hqdiff_sm : ContDiff ℝ ∞ q_diff :=
    (contDiff_const.mul hq_sm).sub (contDiff_const.mul hqp₁_sm)
  have hg_sm : ContDiff ℝ ∞ g := hvSm_sm.add hqdiff_sm
  have hq_levi : ∀ (a w v : E),
      (TauCeti.leviForm (fun y ↦ ‖L (y - a)‖ ^ 2) w v v).re = ‖L v‖ ^ 2 := by
    intro a w v
    have heq : (fun y ↦ ‖L (y - a)‖ ^ 2) = fun y ↦ ‖L.toContinuousLinearMap y - L a‖ ^ 2 := by
      ext y; rw [map_sub]; rfl
    rw [heq, TauCeti.re_leviForm_norm_sq_sub_comp_apply_self
        L.toContinuousLinearMap.contDiff.contDiffAt,
      ContinuousLinearMap.fderiv]
    rfl
  have hqdiff_strict_at : ∀ w : E, TauCeti.IsStrictlyPlurisubharmonicAt q_diff w := fun w ↦ by
    refine TauCeti.isStrictlyPlurisubharmonicAt_iff.2 fun u hu ↦ ?_
    have heq : q_diff = δ • q + (-η) • q_p₁ := by
      ext y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q_diff]
      ring
    have h1 : ContDiffAt ℝ 2 (δ • q) w := (hq_sm.of_le (by simp)).contDiffAt.const_smul δ
    have h2 : ContDiffAt ℝ 2 ((-η) • q_p₁) w :=
      (hqp₁_sm.of_le (by simp)).contDiffAt.const_smul (-η)
    rw [heq, TauCeti.leviForm_add h1 h2, TauCeti.leviForm_smul, TauCeti.leviForm_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hq_levi w₀ w u, hq_levi p₁ w u]
    have hLu : 0 < ‖L u‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 ((map_ne_zero_iff L L.injective).2 hu))
    dsimp [η]
    nlinarith
  have hqdiff_strict : Complex.IsStrictlyPlurisubharmonicOn (fun w ↦ (q_diff w : EReal)) B_E :=
    Complex.isStrictlyPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt isOpen_ball
      (nonempty_ball.2 hr) (hqdiff_sm.of_le (by simp)).contDiffOn fun w _ ↦ hqdiff_strict_at w
  have hvSm_B_psh : Complex.IsPlurisubharmonicOn (fun w ↦ (vSm w : EReal)) B_E :=
    hvSm_psh.mono (ball_subset_closedBall.trans hK_Wsm)
  have hg_B_strict : Complex.IsStrictlyPlurisubharmonicOn (fun w ↦ (g w : EReal)) B_E := by
    have hadd := hqdiff_strict.add_coe_left hvSm_B_psh ⟨w₀, hw₀_ball, EReal.coe_ne_bot _⟩
    exact hadd.congr fun w _ ↦ by
      dsimp [g]
      exact add_comm _ _
  have hg_at_strict : ∀ w ∈ B_E, TauCeti.IsStrictlyPlurisubharmonicAt g w :=
    Complex.isStrictlyPlurisubharmonicAt_of_isStrictlyPlurisubharmonicOn_coe isOpen_ball
      (hg_sm.of_le (by simp)).contDiffOn hg_B_strict
  let g_M : M → ℝ := fun x ↦ g (e x)
  have hB_M_open : IsOpen B_M := isOpen_extChartAt_preimage I c₀ isOpen_ball
  have : IsManifold I ∞ M := IsManifold.of_le (n := ω) (by simp)
  have : IsManifold (I.restrictScalars ℝ) ∞ M :=
    TauCeti.ComplexManifold.isManifold_restrictScalars_real
  have hgM_sm : ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) ∞ g_M B_M := fun x hx ↦ by
    have hx_e : x ∈ (extChartAt I c₀).source := hx.1
    have hx_src_c : x ∈ (chartAt H c₀).source := by simpa [extChartAt_source] using hx_e
    have he_diff : ContMDiffAt (I.restrictScalars ℝ) 𝓘(ℝ, E) ∞
        (extChartAt (I.restrictScalars ℝ) c₀) x :=
      contMDiffAt_extChartAt' hx_src_c
    rw [extChartAt_restrictScalars_eq] at he_diff
    exact (hg_sm.contDiffAt.contMDiffAt.comp x he_diff).contMDiffWithinAt
  have hgM_near : ∀ x ∈ B_M,
      Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun y ↦ (g_M y : EReal)) B_M x := by
    intro x hx
    rw [Complex.isManifoldStrictlyPlurisubharmonicNear_coe_iff_chart I hB_M_open
      (hgM_sm.of_le (by simp)) hx]
    let Ψ : E → E := I.extendCoordChange (chartAt H x) (chartAt H c₀)
    let Φ : E → E := I.extendCoordChange (chartAt H c₀) (chartAt H x)
    let y₀ : E := extChartAt I x x
    have hx_src_x : x ∈ (chartAt H x).source := mem_chart_source H x
    have hx_e : x ∈ (extChartAt I c₀).source := hx.1
    have hx_src_c : x ∈ (chartAt H c₀).source := by simpa [extChartAt_source] using hx_e
    have hΨ_nhds : (I.extendCoordChange (chartAt H x) (chartAt H c₀)).source ∈ 𝓝 y₀ :=
      I.extendCoordChange_source_mem_nhds hx_src_x hx_src_c
    have hΨ_c2 : ContDiffAt ℂ 2 Ψ y₀ :=
      ((I.contDiffOn_extendCoordChange (n := ω) (IsManifold.chart_mem_maximalAtlas x)
        (IsManifold.chart_mem_maximalAtlas c₀)).contDiffAt hΨ_nhds).of_le (by simp)
    have hΦ_nhds : (I.extendCoordChange (chartAt H c₀) (chartAt H x)).source ∈ 𝓝 (Ψ y₀) := by
      have h1 : Ψ y₀ = I (chartAt H c₀ x) := I.extendCoordChange_apply hx_src_x
      rw [h1]
      exact I.extendCoordChange_source_mem_nhds hx_src_c hx_src_x
    have hΦ_diff : DifferentiableAt ℂ Φ (Ψ y₀) :=
      ((I.contDiffOn_extendCoordChange (n := ω) (IsManifold.chart_mem_maximalAtlas c₀)
        (IsManifold.chart_mem_maximalAtlas x)).differentiableOn (by simp)).differentiableAt
        hΦ_nhds
    have hΨ_diff : DifferentiableAt ℂ Ψ y₀ := hΨ_c2.differentiableAt (by norm_num)
    have hcomp_id : Φ ∘ Ψ =ᶠ[𝓝 y₀] id := by
      filter_upwards [hΨ_nhds] with w hw
      change (I.extendCoordChange (chartAt H x) (chartAt H c₀)).symm (Ψ w) = w
      exact (I.extendCoordChange (chartAt H x) (chartAt H c₀)).left_inv hw
    have hfderiv_comp :
        (fderiv ℂ Φ (Ψ y₀)).comp (fderiv ℂ Ψ y₀) = ContinuousLinearMap.id ℂ E := by
      have h1 :=
        (hΦ_diff.hasFDerivAt.comp y₀ hΨ_diff.hasFDerivAt).congr_of_eventuallyEq hcomp_id.symm
      have h2 := h1.fderiv
      rw [fderiv_id] at h2
      exact h2.symm
    have hΨ_inj : Function.Injective (fderiv ℂ Ψ y₀) := by
      intro u₁ u₂ hu
      have h1 := congrArg (fun f : E →L[ℂ] E ↦ f u₁) hfderiv_comp
      have h2 := congrArg (fun f : E →L[ℂ] E ↦ f u₂) hfderiv_comp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hu]
    have hΨ_y₀ : Ψ y₀ = e x := by
      change I.extendCoordChange (chartAt H x) (chartAt H c₀) (I (chartAt H x x)) = _
      rw [ModelWithCorners.extendCoordChange_apply (I := I) hx_src_x]
      rfl
    have hg_strict_y : TauCeti.IsStrictlyPlurisubharmonicAt g (Ψ y₀) :=
      hg_at_strict (Ψ y₀) (hΨ_y₀ ▸ hx.2)
    have hg_comp_strict : TauCeti.IsStrictlyPlurisubharmonicAt (g ∘ Ψ) y₀ :=
      hg_strict_y.comp (hg_sm.of_le (by simp)).contDiffAt hΨ_c2 hΨ_inj
    exact hg_comp_strict
  have hgM_strict :
      Complex.IsManifoldStrictlyPlurisubharmonicOn I (fun y ↦ (g_M y : EReal)) B_M :=
    Complex.isManifoldStrictlyPlurisubharmonicOn_of_forall_near I hB_M_open
      ⟨z₀, hz₀_ball⟩ hgM_near
  have hgM_smooth : IsSmoothPshOn I ⊤ g_M B_M :=
    (isSmoothPshOn_iff I).2 ⟨hB_M_open, hgM_sm, hgM_strict.isManifoldPlurisubharmonicOn I⟩
  let p_M : M := e.symm p₁
  have hp_M_mem : p_M ∈ B_M := by
    refine ⟨e.map_target (hr_tgt (ball_subset_closedBall hp₁_ball)), ?_⟩
    rw [Set.mem_preimage, e.right_inv (hr_tgt (ball_subset_closedBall hp₁_ball))]
    exact hp₁_ball
  have hp_M_X : p_M ∈ X := hp₁_XE.2
  rw [isLocalMaximumSet_iff] at hX
  refine hX.2 ⟨p_M, B_M, g_M, hp_M_X, hB_M_open, hp_M_mem, hgM_smooth, hgM_strict,
    fun x hx hne ↦ ?_⟩
  have hex_XE : e x ∈ X_E := ⟨ball_subset_closedBall hx.1.2, by
    rw [Set.mem_preimage, e.left_inv hx.1.1]
    exact hx.2⟩
  have hex_ne : e x ≠ p₁ := by
    intro heq
    apply hne
    have h1 := congrArg e.symm heq
    rw [e.left_inv hx.1.1] at h1
    exact h1
  have hqp₁_pos : 0 < q_p₁ (e x) :=
    sq_pos_of_pos (norm_pos_iff.2 ((map_ne_zero_iff L L.injective).2 (sub_ne_zero.2 hex_ne)))
  have hηqp₁_pos : 0 < η * q_p₁ (e x) := mul_pos hη_pos hqp₁_pos
  have hqp₁_self : q_p₁ p₁ = 0 := by simp [q_p₁]
  have h_ep : e p_M = p₁ := e.right_inv (hr_tgt (ball_subset_closedBall hp₁_ball))
  have hf₀_le : f₀ (e x) ≤ f₀ p₁ := hp₁_max hex_XE
  change g (e x) < g (e p_M)
  rw [h_ep]
  dsimp only [g, q_diff, f₀] at hf₀_le ⊢
  rw [hqp₁_self, mul_zero, sub_zero]
  linarith

/-- **Coordinate-ball boundary maximum principle (`[Sl86, Prop. 2.3(ii)]`).** If `X` is a local
maximum set, `z₀ ∈ X`, `ϕ` is manifold plurisubharmonic on an open neighborhood `V` of the closed
coordinate ball `K_B` centered at `z₀`, `X ∩ K_B` is compact, and `(c₀ : EReal) < ϕ z₀`, then
`ϕ` attains a value `≥ c₀` at some point of `X` on the relative boundary of the open ball. -/
theorem exists_mem_relBoundary_le_of_isLocalMaximumSet
    {X : Set M} (hX : IsLocalMaximumSet I X)
    {z₀ : M} (hz₀ : z₀ ∈ X) {r : ℝ} (hr : 0 < r)
    {V : Set M} (hV : IsOpen V)
    (hr_tgt : closedBall (extChartAt I z₀ z₀) r ⊆ (extChartAt I z₀).target)
    (hr_V : (extChartAt I z₀).symm '' closedBall (extChartAt I z₀ z₀) r ⊆ V)
    (hX_comp : IsCompact (X ∩ (extChartAt I z₀).symm '' closedBall (extChartAt I z₀ z₀) r))
    {ϕ : M → EReal} (hϕ : Complex.IsManifoldPlurisubharmonicOn I ϕ V)
    {c₀ : ℝ} (hc₀ : (c₀ : EReal) < ϕ z₀) :
    ∃ x ∈ X ∩ relBoundary ((extChartAt I z₀).source ∩
        extChartAt I z₀ ⁻¹' ball (extChartAt I z₀ z₀) r),
      (c₀ : EReal) ≤ ϕ x :=
  exists_mem_relBoundary_le_of_isLocalMaximumSet_chart I hX z₀ hz₀ hr
    ⟨mem_extChartAt_source z₀, mem_ball_self hr⟩ hV hr_tgt hr_V hX_comp hϕ hc₀

/-- **Stronger coordinate-ball boundary maximum principle (`[Sl86, Prop. 2.3(ii)]`).** Under the
same geometric assumptions as `exists_mem_relBoundary_le_of_isLocalMaximumSet`, there exists
`x ∈ X ∩ relBoundary B_M` such that `ϕ z₀ ≤ ϕ x`. -/
theorem exists_mem_relBoundary_ge_of_isLocalMaximumSet
    {X : Set M} (hX : IsLocalMaximumSet I X)
    {z₀ : M} (hz₀ : z₀ ∈ X) {r : ℝ} (hr : 0 < r)
    {V : Set M} (hV : IsOpen V)
    (hr_tgt : closedBall (extChartAt I z₀ z₀) r ⊆ (extChartAt I z₀).target)
    (hr_V : (extChartAt I z₀).symm '' closedBall (extChartAt I z₀ z₀) r ⊆ V)
    (hX_comp : IsCompact (X ∩ (extChartAt I z₀).symm '' closedBall (extChartAt I z₀ z₀) r))
    {ϕ : M → EReal} (hϕ : Complex.IsManifoldPlurisubharmonicOn I ϕ V) :
    ∃ x ∈ X ∩ relBoundary ((extChartAt I z₀).source ∩
        extChartAt I z₀ ⁻¹' ball (extChartAt I z₀ z₀) r),
      ϕ z₀ ≤ ϕ x := by
  have : Nontrivial E := isLocalMaximumSet_nontrivial_model I hX ⟨z₀, hz₀⟩
  obtain ⟨x₀, hx₀, _⟩ := exists_mem_relBoundary_le_of_isLocalMaximumSet I hX hz₀ hr hV hr_tgt hr_V
    hX_comp (Complex.isManifoldPlurisubharmonicOn_coe_const I 0 V)
    (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < 0))
  rcases eq_or_ne (ϕ z₀) ⊥ with hbot | hne
  · exact ⟨x₀, hx₀, hbot ▸ bot_le⟩
  · by_contra hcontra
    push Not at hcontra
    let B_M : Set M := (extChartAt I z₀).source ∩
      extChartAt I z₀ ⁻¹' ball (extChartAt I z₀ z₀) r
    let S : Set M := X ∩ relBoundary B_M
    have hrel_eq : relBoundary B_M =
        (extChartAt I z₀).symm '' sphere (extChartAt I z₀ z₀) r :=
      relBoundary_coordBall_eq I z₀ hr hr_tgt
    have hrel_comp : IsCompact (relBoundary B_M) := by
      have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
      rw [hrel_eq]
      exact (isCompact_sphere _ r).image_of_continuousOn
        ((continuousOn_extChartAt_symm z₀).mono (sphere_subset_closedBall.trans hr_tgt))
    have hS_eq : S = (X ∩ (extChartAt I z₀).symm '' closedBall (extChartAt I z₀ z₀) r) ∩
        relBoundary B_M := by
      ext x
      constructor
      · rintro ⟨hxX, hxb⟩
        refine ⟨⟨hxX, ?_⟩, hxb⟩
        rw [hrel_eq] at hxb
        obtain ⟨w, hw, rfl⟩ := hxb
        exact ⟨w, sphere_subset_closedBall hw, rfl⟩
      · rintro ⟨⟨hxX, _⟩, hxb⟩
        exact ⟨hxX, hxb⟩
    have hS_comp : IsCompact S := by
      rw [hS_eq]
      exact hX_comp.inter_right hrel_comp.isClosed
    have hS_V : S ⊆ V := by
      intro x hx
      rw [hS_eq] at hx
      exact hr_V hx.1.2
    obtain ⟨x₁, hx₁, hmax⟩ := (hϕ.upperSemicontinuousOn I hV).mono hS_V |>.exists_isMaxOn
      ⟨x₀, hx₀⟩ hS_comp
    have hx₁_lt : ϕ x₁ < ϕ z₀ := hcontra x₁ hx₁
    have hz₀_V : z₀ ∈ V :=
      hr_V ⟨extChartAt I z₀ z₀, mem_closedBall_self hr.le,
        (extChartAt I z₀).left_inv (mem_extChartAt_source z₀)⟩
    have hϕ_z₀_lt_top : ϕ z₀ < ⊤ := hϕ.lt_top I hz₀_V
    let m₀ : ℝ := (ϕ z₀).toReal
    have hm₀ : (m₀ : EReal) = ϕ z₀ := EReal.coe_toReal hϕ_z₀_lt_top.ne hne
    obtain ⟨c₀, hc₀_gt, hc₀_lt⟩ : ∃ c₀ : ℝ, ϕ x₁ < (c₀ : EReal) ∧ (c₀ : EReal) < ϕ z₀ := by
      rcases eq_or_ne (ϕ x₁) ⊥ with hx₁_bot | hx₁_ne
      · refine ⟨m₀ - 1, ?_, ?_⟩
        · rw [hx₁_bot]; exact EReal.bot_lt_coe _
        · rw [← hm₀, EReal.coe_lt_coe_iff]; linarith
      · have hx₁_lt_top : ϕ x₁ < ⊤ := hϕ.lt_top I (hS_V hx₁)
        let m₁ : ℝ := (ϕ x₁).toReal
        have hm₁ : (m₁ : EReal) = ϕ x₁ := EReal.coe_toReal hx₁_lt_top.ne hx₁_ne
        have hm₁_lt_m₀ : m₁ < m₀ := by rwa [← EReal.coe_lt_coe_iff, hm₁, hm₀]
        refine ⟨(m₁ + m₀) / 2, ?_, ?_⟩
        · rw [← hm₁, EReal.coe_lt_coe_iff]; linarith
        · rw [← hm₀, EReal.coe_lt_coe_iff]; linarith
    obtain ⟨x, hx, hle⟩ := exists_mem_relBoundary_le_of_isLocalMaximumSet I hX hz₀ hr
      hV hr_tgt hr_V hX_comp hϕ hc₀_lt
    exact (lt_of_le_of_lt (hle.trans (hmax hx)) hc₀_gt).false

end BoundaryMaximumPrinciple

/-! ### Singleton non-pseudoconcavity -/

section SingletonNonPseudoconcave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [T2Space M]

/-- No singleton `{p}` in a finite-dimensional boundaryless complex manifold is a local maximum
set. -/
theorem not_isLocalMaximumSet_singleton (p : M) : ¬ IsLocalMaximumSet I ({p} : Set M) := by
  rw [isLocalMaximumSet_iff]
  rintro ⟨_, hnot⟩
  obtain ⟨v, W, hW_open, hpW, _, hv_sm, _, hW_strict⟩ :=
    Complex.exists_contMDiff_isStrictlyPlurisubharmonicOn_ball I isOpen_univ (mem_univ p)
  have hv_smooth : IsSmoothPshOn I ⊤ v W :=
    (isSmoothPshOn_iff I).2 ⟨hW_open, hv_sm.contMDiffOn, hW_strict.isManifoldPlurisubharmonicOn I⟩
  refine hnot ⟨p, W, v, rfl, hW_open, hpW, hv_smooth, hW_strict, fun x hx hne ↦ absurd hx.2 hne⟩

/-- Every nonempty local maximum set has at least two points. -/
theorem IsLocalMaximumSet.nontrivial {X : Set M} (hX : IsLocalMaximumSet I X)
    (hne : X.Nonempty) : X.Nontrivial := by
  by_contra hnot
  simp only [Set.Nontrivial, not_exists, not_and, not_ne_iff] at hnot
  obtain ⟨p, hp⟩ := hne
  have hsing : X = {p} := Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun _ hx ↦ hnot _ hx _ hp⟩
  exact not_isLocalMaximumSet_singleton I p (hsing ▸ hX)

/-- Every nonempty pseudoconcave set has at least two points. -/
theorem IsPseudoconcaveSet.nontrivial {X : Set M} (hX : IsPseudoconcaveSet I X)
    (hne : X.Nonempty) : X.Nontrivial :=
  hX.isLocalMaximumSet.nontrivial I hne

end SingletonNonPseudoconcave

/-! ### Nucleus closure and maximality -/

section Nucleus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [T2Space M]

/-- The closure of any union of pseudoconcave subsets of `M` is a local maximum set. -/
theorem isLocalMaximumSet_closure_of_forall_isPseudoconcaveSet {ℱ : Set (Set M)}
    (hℱ : ∀ X ∈ ℱ, IsPseudoconcaveSet I X) :
    IsLocalMaximumSet I (closure (⋃₀ ℱ)) := by
  let S : Set M := ⋃₀ ℱ
  let K : Set M := closure S
  rw [isLocalMaximumSet_iff]
  refine ⟨isClosed_closure.isLocallyClosed, ?_⟩
  rintro ⟨p, V, v, hpK, hV_open, hpV, hv_sm, _, hmax⟩
  obtain ⟨r, hr, hr_tgt, hr_V⟩ := exists_coordBall_subset I hV_open hpV
  let e := extChartAt I p
  let B_M : Set M := e.source ∩ e ⁻¹' ball (e p) r
  let K_B : Set M := e.symm '' closedBall (e p) r
  have hK_B_comp : IsCompact K_B := isCompact_coordBall_symm I p hr_tgt
  have hB_M_open : IsOpen B_M := isOpen_extChartAt_preimage I p isOpen_ball
  have hp_BM : p ∈ B_M := ⟨mem_extChartAt_source p, mem_ball_self hr⟩
  have hK_rel_sub : K ∩ relBoundary B_M ⊆ K_B := by
    rintro x ⟨_, hxb⟩
    have hxcl : x ∈ closure B_M := (mem_relBoundary_iff.1 hxb).1
    have hBM_KB : B_M ⊆ K_B := fun y hy ↦ ⟨e y, ball_subset_closedBall hy.2, e.left_inv hy.1⟩
    exact closure_minimal hBM_KB hK_B_comp.isClosed hxcl
  have hK_rel_comp : IsCompact (K ∩ relBoundary B_M) := by
    have hcl_rel : IsClosed (relBoundary B_M) := by
      rw [relBoundary_def]
      exact isClosed_closure.sdiff hB_M_open
    exact hK_B_comp.of_isClosed_subset (isClosed_closure.inter hcl_rel) hK_rel_sub
  obtain ⟨δ, hδ_pos, hv_rel⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K ∩ relBoundary B_M, v x < v p - 2 * δ := by
    rcases (K ∩ relBoundary B_M).eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, one_pos, fun x hx ↦ by rw [hemp] at hx; exact hx.elim⟩
    · have hcont : ContinuousOn v (K ∩ relBoundary B_M) :=
        (hv_sm.continuousOn I).mono (hK_rel_sub.trans hr_V)
      obtain ⟨x₁, hx₁, hx₁_max⟩ := hK_rel_comp.exists_isMaxOn hne hcont
      have hx₁_ne : x₁ ≠ p := fun heq ↦ (mem_relBoundary_iff.1 hx₁.2).2 (heq ▸ hp_BM)
      have hx₁_lt : v x₁ < v p := hmax x₁ ⟨hr_V (hK_rel_sub hx₁), hx₁.1⟩ hx₁_ne
      refine ⟨(v p - v x₁) / 3, by linarith, fun x hx ↦ ?_⟩
      have hle : v x ≤ v x₁ := hx₁_max hx
      linarith
  let U_p : Set M := B_M ∩ {y ∈ V | v p - δ < v y}
  have hsub_open : IsOpen {y ∈ V | v p - δ < v y} :=
    (hv_sm.continuousOn I).isOpen_inter_preimage hV_open isOpen_Ioi
  have hU_p_open : IsOpen U_p := hB_M_open.inter hsub_open
  have hp_U : p ∈ U_p := ⟨hp_BM, hpV, by linarith⟩
  obtain ⟨q, hq_U, hq_S⟩ := mem_closure_iff.1 hpK U_p hU_p_open hp_U
  obtain ⟨X, hXℱ, hqX⟩ := mem_sUnion.1 hq_S
  have hX_psh := hℱ X hXℱ
  have hX_comp : IsCompact (X ∩ K_B) := hK_B_comp.inter_left hX_psh.isClosed
  have hv_psh : Complex.IsManifoldPlurisubharmonicOn I (fun z ↦ (v z : EReal)) V :=
    hv_sm.isManifoldPlurisubharmonicOn I
  obtain ⟨x, hx_rel, hle⟩ := exists_mem_relBoundary_le_of_isLocalMaximumSet_chart I
    hX_psh.isLocalMaximumSet p hqX hr hq_U.1 hV_open hr_tgt hr_V hX_comp hv_psh
    (EReal.coe_lt_coe_iff.2 hq_U.2.2)
  have hxK : x ∈ K := closure_mono (subset_sUnion_of_mem hXℱ) (subset_closure hx_rel.1)
  have hlt : v x < v p - 2 * δ := hv_rel x ⟨hxK, hx_rel.2⟩
  have hge : v p - δ ≤ v x := EReal.coe_le_coe_iff.1 hle
  linarith

/-- The closure of any union of pseudoconcave sets is pseudoconcave. -/
theorem isPseudoconcaveSet_closure_sUnion {ℱ : Set (Set M)}
    (hℱ : ∀ X ∈ ℱ, IsPseudoconcaveSet I X) :
    IsPseudoconcaveSet I (closure (⋃₀ ℱ)) :=
  (isPseudoconcaveSet_iff I).2
    ⟨isClosed_closure, isLocalMaximumSet_closure_of_forall_isPseudoconcaveSet I hℱ⟩

/-- The nucleus `n(K)` of a closed set `K ⊆ M` is pseudoconcave. -/
theorem isPseudoconcaveSet_pshNucleus {K : Set M} (hK : IsClosed K) :
    IsPseudoconcaveSet I (pshNucleus I K) := by
  let ℱ : Set (Set M) := {X : Set M | IsPseudoconcaveSet I X ∧ X ⊆ K}
  have hcl_psh : IsPseudoconcaveSet I (closure (⋃₀ ℱ)) :=
    isPseudoconcaveSet_closure_sUnion I fun _ hX ↦ hX.1
  have hcl_sub : closure (⋃₀ ℱ) ⊆ K :=
    closure_minimal (sUnion_subset fun _ hX ↦ hX.2) hK
  have hcl_eq : closure (⋃₀ ℱ) = pshNucleus I K := by
    refine Subset.antisymm (subset_pshNucleus_of_isPseudoconcaveSet I hcl_psh hcl_sub) ?_
    rw [pshNucleus_def]
    exact subset_closure
  rwa [← hcl_eq]

/-- For every closed set `K ⊆ M`, the nucleus `n(K)` is the greatest pseudoconcave subset of `K`.
-/
theorem isGreatest_pshNucleus {K : Set M} (hK : IsClosed K) :
    IsGreatest {X : Set M | IsPseudoconcaveSet I X ∧ X ⊆ K} (pshNucleus I K) :=
  ⟨⟨isPseudoconcaveSet_pshNucleus I hK, pshNucleus_subset I K⟩,
    fun _ hX ↦ subset_pshNucleus_of_isPseudoconcaveSet I hX.1 hX.2⟩

end Nucleus

/-! ### Proposition 1.4: Liouville sets, core inclusion, and errata witnesses -/

section LiouvilleAndCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [T2Space M]

/-- **Proposition 1.4(a).** Every `C^k`-Liouville set (`k : ℕ∞`) is pseudoconcave. -/
theorem IsLiouvilleSet.isPseudoconcaveSet {k : ℕ∞} {X : Set M}
    (hX : IsLiouvilleSet I k X) : IsPseudoconcaveSet I X := by
  classical
  rw [isPseudoconcaveSet_iff, isLocalMaximumSet_iff]
  refine ⟨hX.isClosed, hX.isClosed.isLocallyClosed, ?_⟩
  rintro ⟨p, V, v, hpX, hV_open, hpV, hv_sm, _, hmax⟩
  obtain ⟨q, hqX, hqp⟩ := hX.nontrivial.exists_ne p
  let V₀ : Set M := V \ {q}
  have hV₀_open : IsOpen V₀ := hV_open.sdiff isClosed_singleton
  have hpV₀ : p ∈ V₀ := ⟨hpV, hqp.symm⟩
  obtain ⟨r, hr, hr_tgt, hr_V₀⟩ := exists_coordBall_subset I hV₀_open hpV₀
  let e := extChartAt I p
  let B_M : Set M := e.source ∩ e ⁻¹' ball (e p) r
  let K_B : Set M := e.symm '' closedBall (e p) r
  have hB_M_open : IsOpen B_M := isOpen_extChartAt_preimage I p isOpen_ball
  have hK_B_comp : IsCompact K_B := isCompact_coordBall_symm I p hr_tgt
  have hK_B_closed : IsClosed K_B := hK_B_comp.isClosed
  have hp_BM : p ∈ B_M := ⟨mem_extChartAt_source p, mem_ball_self hr⟩
  have hB_M_KB : B_M ⊆ K_B := fun x hx ↦ ⟨e x, ball_subset_closedBall hx.2, e.left_inv hx.1⟩
  let F : Set M := X ∩ (K_B \ B_M)
  have hF_comp : IsCompact F := (hK_B_comp.diff hB_M_open).inter_left hX.isClosed
  have hF_V : F ⊆ V := fun x hx ↦ (hr_V₀ hx.2.1).1
  obtain ⟨M_F, hM_F_lt, hM_F_ge⟩ : ∃ M_F : ℝ, M_F < v p ∧ ∀ x ∈ F, v x ≤ M_F := by
    rcases F.eq_empty_or_nonempty with hemp | hne
    · exact ⟨v p - 2, by linarith, fun x hx ↦ by rw [hemp] at hx; exact hx.elim⟩
    · have hcont : ContinuousOn v F := (hv_sm.continuousOn I).mono hF_V
      obtain ⟨x₁, hx₁, hmax₁⟩ := hF_comp.exists_isMaxOn hne hcont
      have hx₁_ne : x₁ ≠ p := fun heq ↦ hx₁.2.2 (heq ▸ hp_BM)
      exact ⟨v x₁, hmax x₁ ⟨hF_V hx₁, hx₁.1⟩ hx₁_ne, fun x hx ↦ hmax₁ hx⟩
  let m : ℝ := (M_F + v p) / 2
  let δ : ℝ := (v p - M_F) / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hvp_ge : m + δ ≤ v p := by dsimp [m, δ]; linarith
  have hF_strict : ∀ x ∈ F, v x < m - δ := fun x hx ↦ by
    have hle := hM_F_ge x hx
    dsimp [m, δ]
    linarith
  let W : Set M := {x ∈ V₀ | v x < m - δ}
  have hW_open : IsOpen W :=
    ((hv_sm.continuousOn I).mono sdiff_subset).isOpen_inter_preimage hV₀_open isOpen_Iio
  let U₁ : Set M := B_M ∪ W
  let U₂ : Set M := (K_B \ W)ᶜ
  have hU₁_open : IsOpen U₁ := hB_M_open.union hW_open
  have hU₂_open : IsOpen U₂ := (hK_B_closed.sdiff hW_open).isOpen_compl
  have hU₁_V₀ : U₁ ⊆ V₀ := union_subset (hB_M_KB.trans hr_V₀) fun _ hx ↦ hx.1
  have hU₁_V : U₁ ⊆ V := hU₁_V₀.trans sdiff_subset
  have hX_sub : X ⊆ U₁ ∪ U₂ := by
    intro x hx
    by_cases hxKB : x ∈ K_B
    · by_cases hxBM : x ∈ B_M
      · exact Or.inl (Or.inl hxBM)
      · exact Or.inl (Or.inr ⟨hr_V₀ hxKB, hF_strict x ⟨hx, hxKB, hxBM⟩⟩)
    · exact Or.inr fun hx_mem ↦ hxKB hx_mem.1
  let χ : M → ℝ := fun x ↦ if x ∈ U₁ then Complex.regMaxTwo δ (v x, m) else m
  have hχ_U₁ : IsSmoothPshOn I ⊤ χ U₁ := by
    have hrm := (hv_sm.mono I hU₁_open hU₁_V).regMaxTwo I hδ_pos
      (isSmoothPshOn_const I m hU₁_open)
    exact isSmoothPshOn_congr I hrm fun x hx ↦ by
      dsimp [χ]
      exact (ite_eq_left hx).symm
  have hχ_U₂ : IsSmoothPshOn I ⊤ χ U₂ := by
    refine isSmoothPshOn_congr I (isSmoothPshOn_const I m hU₂_open) fun x hx ↦ ?_
    by_cases hx₁ : x ∈ U₁
    · have hxW : x ∈ W := by
        rcases hx₁ with hxBM | hxW
        · by_contra hxW
          exact hx ⟨hB_M_KB hxBM, hxW⟩
        · exact hxW
      dsimp [χ]
      rw [ite_eq_left hx₁]
      exact (Complex.regMaxTwo_eq_snd_of_le hδ_pos hxW.2.le).symm
    · dsimp [χ]
      exact (ite_eq_right hx₁).symm
  have hχ_sm : IsSmoothPshOn I k χ (U₁ ∪ U₂) :=
    (isSmoothPshOn_union_of_isOpen I hU₁_open hU₂_open hχ_U₁ hχ_U₂).of_le I le_top
  obtain ⟨M_v, hM_v⟩ : ∃ M_v : ℝ, ∀ x ∈ K_B, v x ≤ M_v := by
    have hcont : ContinuousOn v K_B := (hv_sm.continuousOn I).mono (hr_V₀.trans sdiff_subset)
    obtain ⟨M_v, hM_v⟩ := hK_B_comp.exists_bound_of_continuousOn hcont
    exact ⟨M_v, fun x hx ↦ (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM_v x hx))⟩
  have hbdd : BddAbove (χ '' X) := by
    refine ⟨max M_v m + δ, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    by_cases hx₁ : x ∈ U₁
    · dsimp [χ]
      rw [ite_eq_left hx₁]
      rcases hx₁ with hxBM | hxW
      · refine (Complex.regMaxTwo_le_max_add hδ_pos).trans ?_
        gcongr
        exact hM_v x (hB_M_KB hxBM)
      · rw [Complex.regMaxTwo_eq_snd_of_le hδ_pos hxW.2.le]
        linarith [le_max_right M_v m]
    · dsimp [χ]
      rw [ite_eq_right hx₁]
      linarith [le_max_right M_v m]
  have hχ_set : IsSmoothPshOnSet I k X χ :=
    (isSmoothPshOnSet_iff I).2 ⟨U₁ ∪ U₂, hU₁_open.union hU₂_open, hX_sub, hχ_sm⟩
  have heq : χ p = χ q := hX.eq_on I hχ_set hbdd p hpX q hqX
  have hp_U₁ : p ∈ U₁ := Or.inl hp_BM
  have hq_nU₁ : q ∉ U₁ := fun hq ↦ (hU₁_V₀ hq).2 rfl
  have hχ_p : χ p = v p := by
    dsimp [χ]
    rw [ite_eq_left hp_U₁, Complex.regMaxTwo_eq_fst_of_ge hδ_pos hvp_ge]
  have hχ_q : χ q = m := by
    dsimp [χ]
    exact ite_eq_right hq_nU₁
  rw [hχ_p, hχ_q] at heq
  linarith

/-- **Proposition 1.4(b) (repaired with `L ⊆ K`).** If `K` is compact, `L` is a `C^k`-Liouville
set, and `L ⊆ K`, then `L ⊆ pshCore I k K`. -/
theorem IsLiouvilleSet.subset_pshCore {k : ℕ∞} {K L : Set M} (hK : IsCompact K)
    (hL : IsLiouvilleSet I k L) (hLK : L ⊆ K) : L ⊆ pshCore I k K := by
  intro p hpL
  rw [mem_pshCore_iff]
  refine ⟨hLK hpL, fun u U hU_open hKU hu_sm hstrict ↦ ?_⟩
  obtain ⟨U₁, hU₁_open, _, hpU₁, hU₁U, hU₁_strict⟩ :=
    (Complex.isManifoldStrictlyPlurisubharmonicNear_iff I).1 hstrict
  obtain ⟨q, hqL, hqp⟩ := hL.nontrivial.exists_ne p
  let V₀ : Set M := (U \ {q}) ∩ U₁
  have hV₀_open : IsOpen V₀ := (hU_open.sdiff isClosed_singleton).inter hU₁_open
  have hpV₀ : p ∈ V₀ := ⟨⟨hKU (hLK hpL), hqp.symm⟩, hpU₁⟩
  obtain ⟨θ, W, _, hpW, _, hθ_sm, hθ_comp, hθ_supp, _, hθ_one⟩ :=
    Complex.exists_contMDiff_bump_mem_nhds I hV₀_open hpV₀
  have hθ_U₁ : tsupport θ ⊆ U₁ := hθ_supp.trans inter_subset_right
  have hθ_q : θ q = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (hθ_supp h).1.2 rfl
  have hθ_p : θ p = 1 := hθ_one p hpW
  obtain ⟨ε₀, hε₀_pos, hpert⟩ := hU₁_strict.exists_perturb I hθ_sm hθ_comp hθ_U₁
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hε_mem : ε ∈ Ioo (-ε₀) ε₀ := ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
  let v : M → ℝ := fun z ↦ u z + ε * θ z
  have hv_contMDiff : ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω) v U :=
    (hu_sm.contMDiffOn I).add
      ((((contMDiff_const :
          ContMDiff (I.restrictScalars ℝ) 𝓘(ℝ) ∞ (fun _ : M ↦ ε)).mul hθ_sm)).contMDiffOn.of_le
        (WithTop.coe_le_coe.mpr le_top))
  have hv_psh : Complex.IsManifoldPlurisubharmonicOn I (fun z ↦ (v z : EReal)) U := by
    refine Complex.isManifoldPlurisubharmonicOn_of_locally_manifold I hU_open fun z hz ↦ ?_
    by_cases hz_supp : z ∈ tsupport θ
    · refine ⟨U₁, hU₁_open, hθ_U₁ hz_supp, hU₁U, ?_⟩
      refine (hpert ε hε_mem).congr I fun w _ ↦ ?_
      dsimp only [v]
      rw [← EReal.coe_add]
    · refine ⟨U ∩ (tsupport θ)ᶜ, hU_open.inter (isClosed_tsupport θ).isOpen_compl,
        ⟨hz, hz_supp⟩, inter_subset_left, ?_⟩
      refine ((hu_sm.isManifoldPlurisubharmonicOn I).mono I inter_subset_left).congr I
        fun w hw ↦ ?_
      dsimp only [v]
      rw [image_eq_zero_of_notMem_tsupport hw.2, mul_zero, add_zero]
  have hv_sm : IsSmoothPshOn I k v U := (isSmoothPshOn_iff I).2 ⟨hU_open, hv_contMDiff, hv_psh⟩
  have hL_comp : IsCompact L := hK.of_isClosed_subset hL.isClosed hLK
  have hu_bdd : BddAbove (u '' L) :=
    (hL_comp.image_of_continuousOn ((hu_sm.continuousOn I).mono (hLK.trans hKU))).bddAbove
  have hv_bdd : BddAbove (v '' L) :=
    (hL_comp.image_of_continuousOn ((hv_sm.continuousOn I).mono (hLK.trans hKU))).bddAbove
  have hu_set : IsSmoothPshOnSet I k L u :=
    (isSmoothPshOnSet_iff I).2 ⟨U, hU_open, hLK.trans hKU, hu_sm⟩
  have hv_set : IsSmoothPshOnSet I k L v :=
    (isSmoothPshOnSet_iff I).2 ⟨U, hU_open, hLK.trans hKU, hv_sm⟩
  have hu_eq : u p = u q := hL.eq_on I hu_set hu_bdd p hpL q hqL
  have hv_eq : v p = v q := hL.eq_on I hv_set hv_bdd p hpL q hqL
  dsimp only [v] at hv_eq
  rw [hθ_p, hθ_q, hu_eq, mul_one, mul_zero, add_zero] at hv_eq
  linarith

/-- If `L` is a compact `C^k`-Liouville set, then `pshCore I k L = L` (Proposition 1.4(b), second
assertion). -/
theorem IsLiouvilleSet.pshCore_eq {k : ℕ∞} {L : Set M} (hL_comp : IsCompact L)
    (hL : IsLiouvilleSet I k L) : pshCore I k L = L :=
  Subset.antisymm (pshCore_subset I k L) (hL.subset_pshCore I hL_comp Subset.rfl)

end LiouvilleAndCore

section ErrataWitnesses

/-- **Erratum witness for Definition 1.3 and Proposition 1.4:** without `X.Nontrivial`, the
singleton `{0} ⊂ ℂ` trivially satisfies the Liouville constancy property for every `C^k`
plurisubharmonic function, yet it is neither pseudoconcave nor contained in `pshCore 𝓘(ℂ) k {0}`.
-/
theorem exists_singleton_const_psh_not_pseudoconcave (k : ℕ∞) :
    ∃ (X : Set ℂ), IsClosed X ∧ X.Nonempty ∧
      (∀ u : ℂ → ℝ, IsSmoothPshOnSet 𝓘(ℂ) k X u → BddAbove (u '' X) →
        ∀ x ∈ X, ∀ y ∈ X, u x = u y) ∧
      ¬ IsPseudoconcaveSet 𝓘(ℂ) X ∧ pshCore 𝓘(ℂ) k X ≠ X := by
  refine ⟨{(0 : ℂ)}, isClosed_singleton, singleton_nonempty 0, ?_, ?_, ?_⟩
  · rintro _ _ _ _ rfl _ rfl
    rfl
  · intro hpsh
    exact not_isLocalMaximumSet_singleton 𝓘(ℂ) (0 : ℂ) hpsh.isLocalMaximumSet
  · intro heq
    have h0 : (0 : ℂ) ∈ pshCore 𝓘(ℂ) k {(0 : ℂ)} := by rw [heq]; exact mem_singleton 0
    rw [mem_pshCore_iff] at h0
    let u : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2
    have hu_sm : IsSmoothPshOn 𝓘(ℂ) k u univ := by
      rw [isSmoothPshOn_iff]
      refine ⟨isOpen_univ, ?_, ?_⟩
      · have hcd : ContDiff ℝ (k : ℕ∞ω) u := (contDiff_norm_sq ℂ).of_le
          (WithTop.coe_le_coe.mpr le_top)
        rw [modelWithCornersSelf_restrictScalars]
        exact hcd.contMDiff.contMDiffOn
      · rw [Complex.isManifoldPlurisubharmonicOn_modelSpace_iff]
        exact (Complex.isStrictlyPlurisubharmonicOn_norm_sq isOpen_univ
          ⟨0, mem_univ 0⟩).isPlurisubharmonicOn
    have hstrict : Complex.IsManifoldStrictlyPlurisubharmonicNear 𝓘(ℂ)
        (fun z ↦ (u z : EReal)) univ (0 : ℂ) := by
      rw [Complex.isManifoldStrictlyPlurisubharmonicNear_iff_chart 𝓘(ℂ) isOpen_univ (mem_univ 0)]
      have hstr : Complex.IsStrictlyPlurisubharmonicOn (fun z : ℂ ↦ (u z : EReal)) univ :=
        Complex.isStrictlyPlurisubharmonicOn_norm_sq isOpen_univ ⟨0, mem_univ 0⟩
      exact (hstr.isStrictlyPlurisubharmonicNear_of_ne_bot isOpen_univ (mem_univ 0)
        (EReal.coe_ne_bot _)).mono (by simp)
    exact h0.2 u univ isOpen_univ (subset_univ _) hu_sm hstrict

private lemma isCompact_and_isLiouvilleSet_onePoint_prod_singleton (c : ℂ) (k : ℕ∞) :
    IsCompact ((univ : Set (OnePoint ℂ)) ×ˢ {c}) ∧
      IsLiouvilleSet (𝓘(ℂ).prod 𝓘(ℂ)) k ((univ : Set (OnePoint ℂ)) ×ˢ {c}) := by
  let S : Set (OnePoint ℂ × ℂ) := (univ : Set (OnePoint ℂ)) ×ˢ {c}
  have hS_comp : IsCompact S := isCompact_univ.prod isCompact_singleton
  refine ⟨hS_comp, ?_⟩
  rw [isLiouvilleSet_iff]
  refine ⟨hS_comp.isClosed, ?_, fun u hu_set _ x hx y hy ↦ ?_⟩
  · refine ⟨((0 : ℂ), c), ⟨mem_univ _, rfl⟩, (OnePoint.infty, c), ⟨mem_univ _, rfl⟩, ?_⟩
    intro heq
    exact OnePoint.coe_ne_infty (0 : ℂ) (congrArg Prod.fst heq)
  · obtain ⟨U, hU_open, hSU, hu_sm⟩ := (isSmoothPshOnSet_iff _).1 hu_set
    let f : OnePoint ℂ → OnePoint ℂ × ℂ := fun z ↦ (z, c)
    have hf_diff : MDifferentiable 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) f :=
      (mdifferentiable_id (I := 𝓘(ℂ))).prodMk (mdifferentiable_const (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)))
    have hf_maps : MapsTo f univ U := fun z _ ↦ hSU ⟨mem_univ z, rfl⟩
    have hcomp_psh : Complex.IsManifoldPlurisubharmonicOn 𝓘(ℂ)
        ((fun w ↦ (u w : EReal)) ∘ f) univ :=
      (hu_sm.isManifoldPlurisubharmonicOn (𝓘(ℂ).prod 𝓘(ℂ))).comp_mdifferentiableOn
        𝓘(ℂ) isOpen_univ hU_open hf_diff.mdifferentiableOn hf_maps
    have hconst := Complex.onePoint_eq_const_of_isManifoldPlurisubharmonicOn hcomp_psh x.1 y.1
    rw [Function.comp_apply, Function.comp_apply, EReal.coe_eq_coe_iff] at hconst
    rcases hx with ⟨_, hxc⟩
    rcases hy with ⟨_, hyc⟩
    rw [mem_singleton_iff] at hxc hyc
    have hx_eq : x = f x.1 := Prod.ext rfl hxc
    have hy_eq : y = f y.1 := Prod.ext rfl hyc
    rwa [hx_eq, hy_eq]

/-- **Erratum witness for Proposition 1.4(b):** without the inclusion `L ⊆ K`, the assertion
`L ⊆ pshCore I k K` is false; in `OnePoint ℂ × ℂ`, `K = OnePoint ℂ × {0}` and
`L = OnePoint ℂ × {1}` are disjoint compact `C^k`-Liouville sets, so `L ⊈ pshCore I k K`. -/
theorem exists_liouville_not_subset_pshCore_of_not_subset (k : ℕ∞) :
    ∃ (K L : Set (OnePoint ℂ × ℂ)),
      IsCompact K ∧ IsLiouvilleSet (𝓘(ℂ).prod 𝓘(ℂ)) k K ∧
      IsCompact L ∧ IsLiouvilleSet (𝓘(ℂ).prod 𝓘(ℂ)) k L ∧
      ¬ L ⊆ pshCore (𝓘(ℂ).prod 𝓘(ℂ)) k K := by
  obtain ⟨hK_comp, hK_liou⟩ := isCompact_and_isLiouvilleSet_onePoint_prod_singleton 0 k
  obtain ⟨hL_comp, hL_liou⟩ := isCompact_and_isLiouvilleSet_onePoint_prod_singleton 1 k
  refine ⟨(univ : Set (OnePoint ℂ)) ×ˢ {(0 : ℂ)}, (univ : Set (OnePoint ℂ)) ×ˢ {(1 : ℂ)},
    hK_comp, hK_liou, hL_comp, hL_liou, fun hsub ↦ ?_⟩
  have hp_mem : (((0 : ℂ) : OnePoint ℂ), (1 : ℂ)) ∈ (univ : Set (OnePoint ℂ)) ×ˢ {(1 : ℂ)} :=
    ⟨mem_univ _, mem_singleton _⟩
  have hmem := pshCore_subset (𝓘(ℂ).prod 𝓘(ℂ)) k ((univ : Set (OnePoint ℂ)) ×ˢ {(0 : ℂ)})
    (hsub hp_mem)
  exact one_ne_zero (mem_singleton_iff.1 hmem.2)

end ErrataWitnesses

/-! ### Proposition 1.5: Minimal compact pseudoconcave subsets -/

section MinimalPseudoconcave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [T2Space M]

/-- **Proposition 1.5.** Every nonempty compact pseudoconcave subset `K ⊆ M` contains a minimal
compact pseudoconcave subset. -/
theorem exists_minimalPseudoconcaveSet_subset {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (hK_psh : IsPseudoconcaveSet I K) :
    ∃ Z : Set M, IsMinimalPseudoconcaveSet I Z ∧ Z ⊆ K := by
  let S : Set (Set M) := {L : Set M | L.Nonempty ∧ IsPseudoconcaveSet I L ∧ L ⊆ K}
  have hK_mem : K ∈ S := ⟨hKne, hK_psh, Subset.rfl⟩
  have hzorn : ∃ Z, Z ⊆ K ∧ Minimal (· ∈ S) Z := by
    refine zorn_superset_nonempty S (fun c hcS hc_chain hc_ne ↦ ?_) K hK_mem
    let lb : Set M := ⋂₀ c
    have hc_nonempty : Nonempty c := hc_ne.to_subtype
    have hc_dir : DirectedOn (· ⊇ ·) c := fun A hA B hB ↦ by
      rcases hc_chain.total hA hB with hAB | hBA
      · exact ⟨A, hA, Subset.rfl, hAB⟩
      · exact ⟨B, hB, hBA, Subset.rfl⟩
    have hlb_ne : lb.Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hc_dir
        (fun L hL ↦ (hcS hL).1)
        (fun L hL ↦ hK.of_isClosed_subset (hcS hL).2.1.isClosed (hcS hL).2.2)
        (fun L hL ↦ (hcS hL).2.1.isClosed)
    have hlb_closed : IsClosed lb := isClosed_sInter fun L hL ↦ (hcS hL).2.1.isClosed
    have hlb_K : lb ⊆ K := by
      obtain ⟨L₀, hL₀⟩ := hc_ne
      exact (sInter_subset_of_mem hL₀).trans (hcS hL₀).2.2
    have hlb_loc : IsLocalMaximumSet I lb := by
      rw [isLocalMaximumSet_iff]
      refine ⟨hlb_closed.isLocallyClosed, ?_⟩
      rintro ⟨p, V, v, hp_lb, hV_open, hpV, hv_sm, _, hmax⟩
      obtain ⟨r, hr, hr_tgt, hr_V⟩ := exists_coordBall_subset I hV_open hpV
      let e := extChartAt I p
      let B_M : Set M := e.source ∩ e ⁻¹' ball (e p) r
      let K_B : Set M := e.symm '' closedBall (e p) r
      have hB_M_open : IsOpen B_M := isOpen_extChartAt_preimage I p isOpen_ball
      have hK_B_comp : IsCompact K_B := isCompact_coordBall_symm I p hr_tgt
      have hK_B_closed : IsClosed K_B := hK_B_comp.isClosed
      have hp_BM : p ∈ B_M := ⟨mem_extChartAt_source p, mem_ball_self hr⟩
      let F : Set M := K_B ∩ {x ∈ V | v p ≤ v x}
      have hF_closed : IsClosed F := by
        have hv_sub : IsClosed {x ∈ K_B | v p ≤ v x} :=
          ((hv_sm.continuousOn I).mono hr_V).preimage_isClosed_of_isClosed
            hK_B_closed isClosed_Ici
        have heq : F = {x ∈ K_B | v p ≤ v x} := by
          ext x
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hr_V h1, h2⟩⟩
        rwa [heq]
      have hF_comp : IsCompact F := hK_B_comp.of_isClosed_subset hF_closed inter_subset_left
      let F₁ : Set M := F \ B_M
      have hF₁_comp : IsCompact F₁ := hF_comp.diff hB_M_open
      have hF₁_cov : F₁ ⊆ ⋃ L ∈ c, Lᶜ := by
        intro x ⟨⟨_, hxV, hx_le⟩, hx_nBM⟩
        have hx_ne : x ≠ p := fun heq ↦ hx_nBM (heq ▸ hp_BM)
        have hx_nlb : x ∉ lb := fun hxlb ↦ not_lt_of_ge hx_le (hmax x ⟨hxV, hxlb⟩ hx_ne)
        rw [mem_sInter] at hx_nlb
        push Not at hx_nlb
        obtain ⟨L, hLc, hx_nL⟩ := hx_nlb
        exact mem_iUnion₂.2 ⟨L, hLc, hx_nL⟩
      obtain ⟨t, htc, ht_fin, ht_cov⟩ :=
        hF₁_comp.elim_finite_subcover_image (fun L hL ↦ (hcS hL).2.1.isClosed.isOpen_compl)
          hF₁_cov
      obtain ⟨L₀, hL₀c, hL₀_sub⟩ : ∃ L₀ ∈ c, F₁ ⊆ L₀ᶜ := by
        rcases t.eq_empty_or_nonempty with rfl | ht_ne
        · obtain ⟨L₀, hL₀c⟩ := hc_ne
          refine ⟨L₀, hL₀c, fun x hx ↦ ?_⟩
          have hx_mem := ht_cov hx
          simp at hx_mem
        · let ht_finset := ht_fin.toFinset
          have ht_ne' : ht_finset.Nonempty := ⟨ht_ne.some, ht_fin.mem_toFinset.2 ht_ne.some_mem⟩
          have hc_min_gen : ∀ s : Finset (Set M), s.Nonempty → (s : Set (Set M)) ⊆ c →
              ∃ L₀ ∈ s, ∀ L ∈ s, L₀ ⊆ L := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
            | @insert A s hAs ih =>
              intro _ hsub
              rcases s.eq_empty_or_nonempty with rfl | hs_ne
              · exact ⟨A, Finset.mem_insert_self _ _, fun L hL ↦ by
                  rcases Finset.mem_insert.1 hL with rfl | hL'
                  · exact Subset.rfl
                  · exact absurd hL' (Finset.notMem_empty _)⟩
              · have hs_sub : (s : Set (Set M)) ⊆ c := fun L hL ↦
                  hsub (Finset.mem_coe.2 (Finset.mem_insert_of_mem hL))
                obtain ⟨B, hBs, hB_min⟩ := ih hs_ne hs_sub
                have hAc : A ∈ c := hsub (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
                have hBc : B ∈ c := hsub (Finset.mem_coe.2 (Finset.mem_insert_of_mem hBs))
                rcases hc_chain.total hAc hBc with hAB | hBA
                · refine ⟨A, Finset.mem_insert_self _ _, fun L hL ↦ ?_⟩
                  rcases Finset.mem_insert.1 hL with rfl | hLs
                  · exact Subset.rfl
                  · exact hAB.trans (hB_min L hLs)
                · refine ⟨B, Finset.mem_insert_of_mem hBs, fun L hL ↦ ?_⟩
                  rcases Finset.mem_insert.1 hL with rfl | hLs
                  · exact hBA
                  · exact hB_min L hLs
          obtain ⟨L₀, hL₀t, hL₀_min⟩ := hc_min_gen ht_finset ht_ne' (by
            intro L hL; exact htc (ht_fin.mem_toFinset.1 hL))
          refine ⟨L₀, htc (ht_fin.mem_toFinset.1 hL₀t), fun x hx ↦ ?_⟩
          obtain ⟨L, hLt, hx_nL⟩ := mem_iUnion₂.1 (ht_cov hx)
          exact fun hxL₀ ↦ hx_nL (hL₀_min L (ht_fin.mem_toFinset.2 hLt) hxL₀)
      have hL₀_psh : IsPseudoconcaveSet I L₀ := (hcS hL₀c).2.1
      have hL₀_comp : IsCompact (L₀ ∩ K_B) := hK_B_comp.inter_left hL₀_psh.isClosed
      obtain ⟨x, hx_rel, hle⟩ := exists_mem_relBoundary_ge_of_isLocalMaximumSet I
        hL₀_psh.isLocalMaximumSet (hp_lb L₀ hL₀c) hr hV_open hr_tgt hr_V hL₀_comp
        (hv_sm.isManifoldPlurisubharmonicOn I)
      have hx_rel' := mem_relBoundary_iff.1 hx_rel.2
      have hBM_KB : B_M ⊆ K_B := fun y hy ↦ ⟨e y, ball_subset_closedBall hy.2, e.left_inv hy.1⟩
      have hx_KB : x ∈ K_B := closure_minimal hBM_KB hK_B_closed hx_rel'.1
      have hx_F₁ : x ∈ F₁ :=
        ⟨⟨hx_KB, hr_V hx_KB, EReal.coe_le_coe_iff.1 hle⟩, hx_rel'.2⟩
      exact hL₀_sub hx_F₁ hx_rel.1
    have hlb_psh : IsPseudoconcaveSet I lb := (isPseudoconcaveSet_iff I).2 ⟨hlb_closed, hlb_loc⟩
    exact ⟨lb, ⟨hlb_ne, hlb_psh, hlb_K⟩, fun L hL ↦ sInter_subset_of_mem hL⟩
  obtain ⟨Z, hZK, hZ_mem, hZ_min⟩ := hzorn
  refine ⟨Z, ?_, hZK⟩
  rw [isMinimalPseudoconcaveSet_iff]
  exact ⟨hZ_mem.1, hZ_mem.2.1, fun W hW_ne hW_psh hWZ ↦
    Subset.antisymm hWZ (hZ_min ⟨hW_ne, hW_psh, hWZ.trans hZK⟩ hWZ)⟩

end MinimalPseudoconcave

/-! ### Proposition 1.6 and Corollary 1.7 -/

section ArgmaxAndMinimality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [T2Space M]

/-- **Proposition 1.6.** If `Z ⊆ M` is pseudoconcave and `u` is manifold plurisubharmonic on an
open neighborhood `U` of `Z`, attaining a maximum on `Z` at `x₀ ∈ Z`, then the maximum locus
`{x ∈ Z | u x = u x₀}` is pseudoconcave. -/
theorem isPseudoconcaveSet_argmax_of_isManifoldPlurisubharmonicOn
    {Z U : Set M} (hZ : IsPseudoconcaveSet I Z) (hU : IsOpen U) (hZU : Z ⊆ U)
    {u : M → EReal} (hu : Complex.IsManifoldPlurisubharmonicOn I u U)
    {x₀ : M} (hx₀ : x₀ ∈ Z) (hmax : ∀ x ∈ Z, u x ≤ u x₀) :
    IsPseudoconcaveSet I {x ∈ Z | u x = u x₀} := by
  let Y : Set M := {x ∈ Z | u x = u x₀}
  have hY_closed : IsClosed Y := by
    have hsub_open : IsOpen {x ∈ U | u x < u x₀} :=
      Complex.isOpen_sublevel_of_upperSemicontinuousOn hU (hu.upperSemicontinuousOn I hU) (u x₀)
    have heq : Y = Z \ {x ∈ U | u x < u x₀} := by
      ext x
      constructor
      · rintro ⟨hxZ, hxeq⟩
        exact ⟨hxZ, fun hlt ↦ hlt.2.ne hxeq⟩
      · rintro ⟨hxZ, hnlt⟩
        refine ⟨hxZ, le_antisymm (hmax x hxZ) ?_⟩
        by_contra hlt
        rw [not_le] at hlt
        exact hnlt ⟨hZU hxZ, hlt⟩
    rw [heq]
    exact hZ.isClosed.sdiff hsub_open
  rw [isPseudoconcaveSet_iff, isLocalMaximumSet_iff]
  refine ⟨hY_closed, hY_closed.isLocallyClosed, ?_⟩
  rcases eq_or_ne (u x₀) ⊥ with hbot | hne
  · have hYZ : Y = Z := by
      ext x
      refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, le_antisymm (hmax x hx) (by rw [hbot]; exact bot_le)⟩⟩
    change ¬ ∃ (p : M) (V : Set M) (v : M → ℝ),
      p ∈ Y ∧ IsOpen V ∧ p ∈ V ∧ IsSmoothPshOn I ⊤ v V ∧
        Complex.IsManifoldStrictlyPlurisubharmonicOn I (fun z ↦ (v z : EReal)) V ∧
        ∀ x ∈ V ∩ Y, x ≠ p → v x < v p
    rw [hYZ]
    exact ((isLocalMaximumSet_iff I).1 hZ.isLocalMaximumSet).2
  · have hu_x₀_lt_top : u x₀ < ⊤ := hu.lt_top I (hZU hx₀)
    let c₀ : ℝ := (u x₀).toReal
    have hc₀ : (c₀ : EReal) = u x₀ := EReal.coe_toReal hu_x₀_lt_top.ne hne
    let u₀ : M → EReal := fun x ↦ u x + ((-c₀ : ℝ) : EReal)
    have hu₀ : Complex.IsManifoldPlurisubharmonicOn I u₀ U :=
      hu.add I (Complex.isManifoldPlurisubharmonicOn_coe_const I (-c₀) U)
    have hu₀_le : ∀ x ∈ Z, u₀ x ≤ 0 := fun x hx ↦ by
      dsimp only [u₀]
      rw [← EReal.add_le_add_iff_coe_right c₀, EReal.coe_neg, EReal.neg_coe_add_cancel_right,
        zero_add, hc₀]
      exact hmax x hx
    have hY_iff : ∀ x ∈ Z, x ∈ Y ↔ u₀ x = 0 := fun x hx ↦ by
      dsimp only [Y, u₀]
      rw [mem_ofPred_eq]
      constructor
      · rintro ⟨_, h⟩
        rw [h, ← hc₀, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
      · intro h
        refine ⟨hx, ?_⟩
        rw [← EReal.add_coe_eq_add_coe_iff (-c₀), h, ← hc₀, ← EReal.coe_add,
          add_neg_cancel, EReal.coe_zero]
    rintro ⟨p, V, v, hpY, hV_open, hpV, hv_sm, _, hmax_v⟩
    obtain ⟨r, hr, hr_tgt, hr_VU⟩ := exists_coordBall_subset I (hV_open.inter hU) ⟨hpV, hZU hpY.1⟩
    let e := extChartAt I p
    let B_M : Set M := e.source ∩ e ⁻¹' ball (e p) r
    let K_B : Set M := e.symm '' closedBall (e p) r
    let bB : Set M := relBoundary B_M
    have hB_M_open : IsOpen B_M := isOpen_extChartAt_preimage I p isOpen_ball
    have hK_B_comp : IsCompact K_B := isCompact_coordBall_symm I p hr_tgt
    have hp_BM : p ∈ B_M := ⟨mem_extChartAt_source p, mem_ball_self hr⟩
    have hbB_eq : bB = e.symm '' sphere (e p) r := by
      have : Nontrivial E := isLocalMaximumSet_nontrivial_model I hZ.isLocalMaximumSet ⟨x₀, hx₀⟩
      exact relBoundary_coordBall_eq I p hr hr_tgt
    have hbB_comp : IsCompact bB := by
      have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
      rw [hbB_eq]
      exact (isCompact_sphere _ r).image_of_continuousOn
        ((continuousOn_extChartAt_symm p).mono (sphere_subset_closedBall.trans hr_tgt))
    have hbB_VU : bB ⊆ V ∩ U := by
      intro x hx
      rw [hbB_eq] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      exact hr_VU ⟨w, sphere_subset_closedBall hw, rfl⟩
    let v₀ : M → ℝ := fun x ↦ v x - v p
    have hv₀_p : v₀ p = 0 := sub_self (v p)
    have hv₀_sm : IsSmoothPshOn I ⊤ v₀ V := by
      have h1 := hv_sm.add I (isSmoothPshOn_const I (-v p) hV_open)
      exact isSmoothPshOn_congr I h1 fun _ _ ↦ (sub_eq_add_neg _ _).symm
    obtain ⟨η₀, hη₀_pos, hv₀_rel⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ x ∈ Y ∩ bB, v₀ x < -2 * η₀ := by
      rcases (Y ∩ bB).eq_empty_or_nonempty with hemp | hne
      · exact ⟨1 / 2, by norm_num, fun x hx ↦ by rw [hemp] at hx; exact hx.elim⟩
      · have hY_bB_comp : IsCompact (Y ∩ bB) := hbB_comp.inter_left hY_closed
        have hcont : ContinuousOn v₀ (Y ∩ bB) :=
          (hv₀_sm.continuousOn I).mono fun x hx ↦ (hbB_VU hx.2).1
        obtain ⟨y₁, hy₁, hy₁_max⟩ := hY_bB_comp.exists_isMaxOn hne hcont
        have hy₁_ne : y₁ ≠ p := fun heq ↦ (mem_relBoundary_iff.1 hy₁.2).2 (heq ▸ hp_BM)
        have hy₁_lt : v₀ y₁ < 0 := sub_lt_zero.2 (hmax_v y₁ ⟨(hbB_VU hy₁.2).1, hy₁.1⟩ hy₁_ne)
        refine ⟨-v₀ y₁ / 3, by linarith, fun x hx ↦ ?_⟩
        have hle : v₀ x ≤ v₀ y₁ := hy₁_max hx
        linarith
    let W : Set M := {x ∈ V ∩ U | v₀ x < -η₀}
    have hW_open : IsOpen W :=
      ((hv₀_sm.continuousOn I).mono inter_subset_left).isOpen_inter_preimage
        (hV_open.inter hU) isOpen_Iio
    have hYbB_W : Y ∩ bB ⊆ W := fun x hx ↦
      ⟨hbB_VU hx.2, by linarith [hv₀_rel x hx]⟩
    let F : Set M := (Z ∩ bB) \ W
    have hF_comp : IsCompact F := (hbB_comp.inter_left hZ.isClosed).diff hW_open
    have hF_U : F ⊆ U := fun x hx ↦ (hbB_VU hx.1.2).2
    have hF_V : F ⊆ V := fun x hx ↦ (hbB_VU hx.1.2).1
    have hF_u₀_lt : ∀ x ∈ F, u₀ x < 0 := by
      intro x ⟨⟨hxZ, hxb⟩, hxW⟩
      have hx_nY : x ∉ Y := fun hxY ↦ hxW (hYbB_W ⟨hxY, hxb⟩)
      exact lt_of_le_of_ne (hu₀_le x hxZ) fun h0 ↦ hx_nY ((hY_iff x hxZ).2 h0)
    obtain ⟨n, hn_pos, hF_bound⟩ : ∃ n : ℕ, 0 < n ∧
        ∀ x ∈ F, (v₀ x : EReal) + ((n : ℝ) : EReal) * u₀ x < (-η₀ : EReal) := by
      rcases F.eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun x hx ↦ by rw [hemp] at hx; exact hx.elim⟩
      · obtain ⟨z₁, hz₁, hz₁_max⟩ :=
          ((hu₀.upperSemicontinuousOn I hU).mono hF_U).exists_isMaxOn hne hF_comp
        have hz₁_lt : u₀ z₁ < 0 := hF_u₀_lt z₁ hz₁
        rcases eq_or_ne (u₀ z₁) ⊥ with hz₁_bot | hz₁_ne
        · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
          have hbot_x : u₀ x = ⊥ := le_bot_iff.1 ((hz₁_max hx).trans hz₁_bot.le)
          rw [hbot_x, Nat.cast_one, EReal.coe_mul_bot_of_pos one_pos, EReal.add_bot]
          exact EReal.bot_lt_coe _
        · let c₁ : ℝ := (u₀ z₁).toReal
          have hc₁ : (c₁ : EReal) = u₀ z₁ :=
            EReal.coe_toReal (hz₁_lt.trans (EReal.coe_lt_top 0)).ne hz₁_ne
          have hc₁_neg : c₁ < 0 := by rwa [← EReal.coe_lt_coe_iff, hc₁]
          obtain ⟨C_v, hC_v⟩ : ∃ C_v : ℝ, ∀ x ∈ F, v₀ x ≤ C_v := by
            have hcont : ContinuousOn v₀ F := (hv₀_sm.continuousOn I).mono hF_V
            obtain ⟨C_v, hC_v⟩ := hF_comp.exists_bound_of_continuousOn hcont
            exact ⟨C_v, fun x hx ↦ (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC_v x hx)⟩
          obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((C_v + η₀) / (-c₁)))
          have hn_pos : 0 < n := by
            have : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
            exact Nat.cast_pos.1 this
          have hdiv : (C_v + η₀) / (-c₁) < n := (le_max_right _ _).trans_lt hn
          have hcalc : C_v + (n : ℝ) * c₁ < -η₀ := by
            have h1 : C_v + η₀ < (n : ℝ) * (-c₁) := (div_lt_iff₀ (neg_pos.2 hc₁_neg)).1 hdiv
            linarith
          refine ⟨n, hn_pos, fun x hx ↦ ?_⟩
          have hx_v : (v₀ x : EReal) ≤ (C_v : EReal) := EReal.coe_le_coe_iff.2 (hC_v x hx)
          have hx_u : u₀ x ≤ (c₁ : EReal) := hc₁.symm ▸ hz₁_max hx
          have hx_mul : ((n : ℝ) : EReal) * u₀ x ≤ ((n : ℝ) : EReal) * (c₁ : EReal) :=
            mul_le_mul_of_nonneg_left hx_u (EReal.coe_nonneg.2 (Nat.cast_nonneg n))
          calc (v₀ x : EReal) + ((n : ℝ) : EReal) * u₀ x
              ≤ (C_v : EReal) + ((n : ℝ) : EReal) * (c₁ : EReal) := add_le_add hx_v hx_mul
            _ = ((C_v + (n : ℝ) * c₁ : ℝ) : EReal) := by norm_cast
            _ < (-η₀ : EReal) := EReal.coe_lt_coe_iff.2 hcalc
    let ϕ : M → EReal := fun x ↦ (v₀ x : EReal) + ((n : ℝ) : EReal) * u₀ x
    have hϕ_psh : Complex.IsManifoldPlurisubharmonicOn I ϕ (V ∩ U) :=
      ((hv₀_sm.isManifoldPlurisubharmonicOn I).mono I inter_subset_left).add I
        ((hu₀.mono I inter_subset_right).const_mul I (Nat.cast_nonneg n))
    have hϕ_p : ϕ p = 0 := by
      have hp_u₀ : u₀ p = 0 := (hY_iff p hpY.1).1 hpY
      dsimp only [ϕ]
      rw [hv₀_p, hp_u₀, mul_zero, EReal.coe_zero, add_zero]
    have hZ_comp : IsCompact (Z ∩ K_B) := hK_B_comp.inter_left hZ.isClosed
    obtain ⟨x, hx_rel, hle⟩ := exists_mem_relBoundary_le_of_isLocalMaximumSet I
      hZ.isLocalMaximumSet hpY.1 hr (hV_open.inter hU) hr_tgt hr_VU hZ_comp hϕ_psh
      (c₀ := -η₀) (by rw [hϕ_p]; exact EReal.coe_lt_coe_iff.2 (by linarith))
    have hlt_bB : ϕ x < (-η₀ : EReal) := by
      by_cases hxW : x ∈ W
      · have h1 : (v₀ x : EReal) < (-η₀ : EReal) := EReal.coe_lt_coe_iff.2 hxW.2
        have h2 : ((n : ℝ) : EReal) * u₀ x ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (Nat.cast_nonneg n))
            (hu₀_le x hx_rel.1)
        exact add_lt_of_lt_of_nonpos h1 h2
      · exact hF_bound x ⟨hx_rel, hxW⟩
    exact (lt_of_le_of_lt hle hlt_bB).false

/-- **Corollary 1.7 (plurisubharmonic constancy).** Every manifold plurisubharmonic function on an
open neighborhood of a minimal compact pseudoconcave set `Z` is constant on `Z`. -/
theorem IsMinimalPseudoconcaveSet.eq_on_of_isManifoldPlurisubharmonicOn
    {Z U : Set M} (hZ_comp : IsCompact Z) (hZ : IsMinimalPseudoconcaveSet I Z)
    (hU : IsOpen U) (hZU : Z ⊆ U)
    {u : M → EReal} (hu : Complex.IsManifoldPlurisubharmonicOn I u U) :
    ∀ x ∈ Z, ∀ y ∈ Z, u x = u y := by
  obtain ⟨hZ_ne, hZ_psh, hZ_min⟩ := (isMinimalPseudoconcaveSet_iff I).1 hZ
  obtain ⟨x₀, hx₀, hmax⟩ :=
    ((hu.upperSemicontinuousOn I hU).mono hZU).exists_isMaxOn hZ_ne hZ_comp
  let Y : Set M := {x ∈ Z | u x = u x₀}
  have hY_psh : IsPseudoconcaveSet I Y :=
    isPseudoconcaveSet_argmax_of_isManifoldPlurisubharmonicOn I hZ_psh hU hZU hu hx₀ hmax
  have hY_eq : Y = Z := hZ_min Y ⟨x₀, hx₀, rfl⟩ hY_psh (fun _ hx ↦ hx.1)
  intro x hx y hy
  have hxY : x ∈ Y := hY_eq ▸ hx
  have hyY : y ∈ Y := hY_eq ▸ hy
  exact hxY.2.trans hyY.2.symm

/-- **Corollary 1.7 (Liouville property).** Every minimal compact pseudoconcave set `Z ⊆ M` is a
`C^k`-Liouville set for every `k : ℕ∞`. -/
theorem IsMinimalPseudoconcaveSet.isLiouvilleSet {Z : Set M} (hZ_comp : IsCompact Z)
    (hZ : IsMinimalPseudoconcaveSet I Z) (k : ℕ∞) : IsLiouvilleSet I k Z := by
  obtain ⟨hZ_ne, hZ_psh, _⟩ := (isMinimalPseudoconcaveSet_iff I).1 hZ
  rw [isLiouvilleSet_iff]
  refine ⟨hZ_psh.isClosed, hZ_psh.nontrivial I hZ_ne, ?_⟩
  intro u hu_set _ x hx y hy
  obtain ⟨U, hU_open, hZU, hu_sm⟩ := (isSmoothPshOnSet_iff I).1 hu_set
  have heq := hZ.eq_on_of_isManifoldPlurisubharmonicOn I hZ_comp hU_open hZU
    (hu_sm.isManifoldPlurisubharmonicOn I) x hx y hy
  exact EReal.coe_eq_coe_iff.1 heq

end ArgmaxAndMinimality

end Papers.arxiv_2211_05887
