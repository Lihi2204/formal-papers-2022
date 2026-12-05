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

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.HolomorphicPullback
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Plurisubharmonic Fibers, Closedness of the Core, and Theorem 2.1(a) (`arXiv:2211.05887`)

Formalizes the plurisubharmonic fiber `Y` of a point `p ∈ K`, closedness of the `C^k`-core
`c(K)` for closed `K`, the regularized-maximum fiber-extension lemma (Conclusion in the proof of
Theorem 2.1), Theorem 2.1(a), and an explicit counterexample showing that the paper's stated
condition `1 + ε * m₀ > 0` for convexity-monotonicity of the quadratic perturbation is
insufficient without the factor `2` (`1 + 2 * ε * m₀ ≥ 0`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_05887.pshFiber`: the set of points `x ∈ K` where every `C^k`
  plurisubharmonic function on `K` equals its value at `p`.
* `Papers.arxiv_2211_05887.isClosed_pshCore`: closedness of `pshCore I k K` when `K` is closed.
* `Papers.arxiv_2211_05887.thm_2_1_conclusion`: extension of `v` near `Y` via regularized
  maximum (`Conclusion` in the proof of Theorem 2.1).
* `Papers.arxiv_2211_05887.thm_2_1_a`: if `pshFiber I k K p = {p}` for compact `K`, then
  `p ∉ pshCore I k K` (Theorem 2.1(a)).
* `Papers.arxiv_2211_05887.quadratic_perturbation_not_monotone_of_one_plus_eps_m0`:
  counterexample showing `1 + ε * m₀ > 0` does not ensure monotonicity of `x ↦ x + ε * x ^ 2`
  on `[m₀, ∞)`.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace Papers.arxiv_2211_05887

/-! ### Plurisubharmonic fibers and closedness of the core -/

section FiberAndCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **plurisubharmonic fiber** of `p` in `K` (Section 2, Theorem 2.1): the set of points
`x ∈ K` where every `C^k` plurisubharmonic function on `K` agrees with its value at `p`. -/
def pshFiber (k : ℕ∞) (K : Set M) (p : M) : Set M :=
  {x ∈ K | ∀ u : M → ℝ, IsSmoothPshOnSet I k K u → u x = u p}

/-- Definitional unfolding of `pshFiber`. -/
theorem pshFiber_def (k : ℕ∞) (K : Set M) (p : M) :
    pshFiber I k K p = {x ∈ K | ∀ u : M → ℝ, IsSmoothPshOnSet I k K u → u x = u p} := by
  rfl

/-- Membership characterization of `pshFiber`. -/
theorem mem_pshFiber_iff {k : ℕ∞} {K : Set M} {p x : M} :
    x ∈ pshFiber I k K p ↔ x ∈ K ∧ ∀ u : M → ℝ, IsSmoothPshOnSet I k K u → u x = u p := by
  rfl

/-- Every plurisubharmonic fiber of `K` is a subset of `K`. -/
theorem pshFiber_subset (k : ℕ∞) (K : Set M) (p : M) : pshFiber I k K p ⊆ K :=
  fun _ hx ↦ hx.1

/-- Every point `p ∈ K` belongs to its own plurisubharmonic fiber. -/
theorem mem_pshFiber_self {k : ℕ∞} {K : Set M} {p : M} (hp : p ∈ K) :
    p ∈ pshFiber I k K p :=
  ⟨hp, fun _ _ ↦ rfl⟩

/-- If `K` is closed, every plurisubharmonic fiber `pshFiber I k K p` is closed. -/
theorem isClosed_pshFiber {k : ℕ∞} {K : Set M} (hK : IsClosed K) (p : M) :
    IsClosed (pshFiber I k K p) := by
  have hex : ∀ u : {u : M → ℝ // IsSmoothPshOnSet I k K u},
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ IsSmoothPshOn I k u.1 U :=
    fun u ↦ (isSmoothPshOnSet_iff I).1 u.2
  choose U_u hU_open hKU hU_sm using hex
  have heq : pshFiber I k K p =
      K ∩ ⋂ u : {u : M → ℝ // IsSmoothPshOnSet I k K u},
        (U_u u ∩ u.1 ⁻¹' {u.1 p}ᶜ)ᶜ := by
    ext x
    simp only [mem_pshFiber_iff, mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage,
      Subtype.forall]
    constructor
    · rintro ⟨hxK, hux⟩
      refine ⟨hxK, fun u hu ⟨_, hne⟩ ↦ hne (hux u hu)⟩
    · rintro ⟨hxK, hux⟩
      refine ⟨hxK, fun u hu ↦ ?_⟩
      by_contra hne
      exact hux u hu ⟨hKU ⟨u, hu⟩ hxK, hne⟩
  rw [heq]
  refine hK.inter (isClosed_iInter fun u ↦ ?_)
  exact (((hU_sm u).continuousOn I).isOpen_inter_preimage
    (hU_open u) isOpen_compl_singleton).isClosed_compl

/-- If `K` is compact, every plurisubharmonic fiber `pshFiber I k K p` is compact. -/
theorem isCompact_pshFiber {k : ℕ∞} {K : Set M} (hK : IsCompact K) (p : M) :
    IsCompact (pshFiber I k K p) := by
  have hex : ∀ u : {u : M → ℝ // IsSmoothPshOnSet I k K u},
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ IsSmoothPshOn I k u.1 U :=
    fun u ↦ (isSmoothPshOnSet_iff I).1 u.2
  choose _ _ hKU hU_sm using hex
  let F : Set K := ⋂ u : {u : M → ℝ // IsSmoothPshOnSet I k K u}, {y : K | u.1 y.1 = u.1 p}
  have hF_closed : IsClosed F := by
    refine isClosed_iInter fun u ↦ ?_
    have hcont_K : ContinuousOn u.1 K := ((hU_sm u).continuousOn I).mono (hKU u)
    exact isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.1 hcont_K)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hF_comp : IsCompact F := hF_closed.isCompact
  have himg : Subtype.val '' F = pshFiber I k K p := by
    ext x
    simp only [mem_image, Subtype.exists, mem_iInter, mem_pshFiber_iff, F]
    constructor
    · rintro ⟨y, hyK, hyF, rfl⟩
      exact ⟨hyK, fun u hu ↦ by simpa using hyF ⟨u, hu⟩⟩
    · rintro ⟨hxK, hx⟩
      exact ⟨x, hxK, fun u ↦ hx u.1 u.2, rfl⟩
  rw [← himg]
  exact hF_comp.image continuous_subtype_val

/-- Any two points in the same plurisubharmonic fiber determine the same fiber. -/
theorem pshFiber_eq_of_mem {k : ℕ∞} {K : Set M} {p q : M} (hq : q ∈ pshFiber I k K p) :
    pshFiber I k K q = pshFiber I k K p := by
  ext x
  simp only [mem_pshFiber_iff]
  exact ⟨fun ⟨hxK, hx⟩ ↦ ⟨hxK, fun u hu ↦ (hx u hu).trans (hq.2 u hu)⟩,
    fun ⟨hxK, hx⟩ ↦ ⟨hxK, fun u hu ↦ (hx u hu).trans (hq.2 u hu).symm⟩⟩

/-- Two plurisubharmonic fibers of `K` are either equal or disjoint. -/
theorem pshFiber_eq_or_disjoint {k : ℕ∞} {K : Set M} (p q : M) :
    pshFiber I k K p = pshFiber I k K q ∨ Disjoint (pshFiber I k K p) (pshFiber I k K q) := by
  by_cases h : (pshFiber I k K p ∩ pshFiber I k K q).Nonempty
  · obtain ⟨x, hxp, hxq⟩ := h
    exact Or.inl ((pshFiber_eq_of_mem I hxp).symm.trans (pshFiber_eq_of_mem I hxq))
  · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h))

/-- For a closed subset `K ⊆ M`, the `C^k`-core `pshCore I k K` is closed. -/
theorem isClosed_pshCore {k : ℕ∞} (K : Set M) (hK : IsClosed K) :
    IsClosed (pshCore I k K) := by
  rw [← closure_subset_iff_isClosed]
  intro p hp
  have hpK : p ∈ K := closure_minimal (pshCore_subset I k K) hK hp
  rw [mem_pshCore_iff]
  refine ⟨hpK, fun u U hU hKU hu hnear ↦ ?_⟩
  obtain ⟨W, hW_open, hW_conn, hpW, hWU, hW_strict⟩ :=
    (Complex.isManifoldStrictlyPlurisubharmonicNear_iff I).1 hnear
  obtain ⟨q, hqW, hq_core⟩ := mem_closure_iff.1 hp W hW_open hpW
  exact ((mem_pshCore_iff I).1 hq_core).2 u U hU hKU hu
    ((Complex.isManifoldStrictlyPlurisubharmonicNear_iff I).2
      ⟨W, hW_open, hW_conn, hqW, hWU, hW_strict⟩)

end FiberAndCore

/-! ### Theorem 2.1 Conclusion and Theorem 2.1(a) -/

section TheoremTwoOne

private lemma exists_open_compact_subset_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {K U₀ : Set M} (hK : IsCompact K) (hU₀ : IsOpen U₀) (hKU₀ : K ⊆ U₀) :
    ∃ U K_cl : Set M, IsOpen U ∧ K ⊆ U ∧ U ⊆ K_cl ∧ IsCompact K_cl ∧ K_cl ⊆ U₀ := by
  classical
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hcov : ∀ x : K, ∃ W C : Set M,
      IsOpen W ∧ x.1 ∈ W ∧ W ⊆ C ∧ IsCompact C ∧ C ⊆ U₀ := fun x ↦ by
    obtain ⟨ρ, hρ_tgt, hρ_U₀⟩ :=
      TauCeti.exists_contDiffBump_extChartAt_subset (I := I.restrictScalars ℝ) hU₀ (hKU₀ x.2)
    let c₀ := extChartAt (I.restrictScalars ℝ) x.1 x.1
    let W := (extChartAt (I.restrictScalars ℝ) x.1).source ∩
      extChartAt (I.restrictScalars ℝ) x.1 ⁻¹' ball c₀ ρ.rIn
    let C := (extChartAt (I.restrictScalars ℝ) x.1).symm '' closedBall c₀ ρ.rOut
    have hW_open : IsOpen W := isOpen_extChartAt_preimage' x.1 isOpen_ball
    have hxW : x.1 ∈ W := ⟨mem_extChartAt_source x.1, mem_ball_self ρ.rIn_pos⟩
    have hWC : W ⊆ C := fun w hw ↦ ⟨extChartAt (I.restrictScalars ℝ) x.1 w,
      closedBall_subset_closedBall ρ.rIn_lt_rOut.le (ball_subset_closedBall hw.2),
      (extChartAt (I.restrictScalars ℝ) x.1).left_inv hw.1⟩
    have hC_comp : IsCompact C := TauCeti.isCompact_extChartAt_symm_image_closedBall hρ_tgt
    exact ⟨W, C, hW_open, hxW, hWC, hC_comp, hρ_U₀⟩
  choose W C hW_open hxW hWC hC_comp hCU₀ using hcov
  have hK_cov : K ⊆ ⋃ x : K, W x := fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hxW ⟨z, hz⟩⟩
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover W hW_open hK_cov
  refine ⟨⋃ x ∈ t, W x, ⋃ x ∈ t, C x, isOpen_biUnion fun x _ ↦ hW_open x, ht_cov,
    iUnion₂_mono fun x _ ↦ hWC x, t.isCompact_biUnion fun x _ ↦ hC_comp x,
    iUnion₂_subset fun x _ ↦ hCU₀ x⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma isSmoothPshOn_congr {k : ℕ∞} {u₁ u₂ : M → ℝ} {U : Set M}
    (hu₁ : IsSmoothPshOn I k u₁ U) (heq : EqOn u₁ u₂ U) :
    IsSmoothPshOn I k u₂ U := by
  rw [isSmoothPshOn_iff I]
  refine ⟨hu₁.isOpen, (hu₁.contMDiffOn I).congr fun x hx ↦ (heq hx).symm, ?_⟩
  exact (hu₁.isManifoldPlurisubharmonicOn I).congr I fun x hx ↦ by dsimp only; rw [heq hx]

private lemma isSmoothPshOn_glue [FiniteDimensional ℂ E] [IsManifold I ω M]
    {k : ℕ∞} {u : M → ℝ} {U₁ U₂ : Set M}
    (hu₁ : IsSmoothPshOn I k u U₁) (hu₂ : IsSmoothPshOn I k u U₂) :
    IsSmoothPshOn I k u (U₁ ∪ U₂) := by
  have hopen : IsOpen (U₁ ∪ U₂) := hu₁.isOpen.union hu₂.isOpen
  rw [isSmoothPshOn_iff I]
  refine ⟨hopen, fun x hx ↦ ?_, ?_⟩
  · rcases hx with hx₁ | hx₂
    · exact ((hu₁.contMDiffOn I).contMDiffAt (hu₁.isOpen.mem_nhds hx₁)).contMDiffWithinAt
    · exact ((hu₂.contMDiffOn I).contMDiffAt (hu₂.isOpen.mem_nhds hx₂)).contMDiffWithinAt
  · refine Complex.isManifoldPlurisubharmonicOn_of_locally_manifold I hopen fun z hz ↦ ?_
    rcases hz with hz₁ | hz₂
    · exact ⟨U₁, hu₁.isOpen, hz₁, subset_union_left, hu₁.isManifoldPlurisubharmonicOn I⟩
    · exact ⟨U₂, hu₂.isOpen, hz₂, subset_union_right, hu₂.isManifoldPlurisubharmonicOn I⟩

private lemma contMDiffOn_finset_sum {ι : Type*} (s : Finset ι) {k : ℕ∞}
    {f : ι → M → ℝ} {U : Set M}
    (hf : ∀ i ∈ s, ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω) (f i) U) :
    ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω) (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contMDiffOn_const
  | @insert a s ha ih =>
    have hsum := (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine hsum.congr fun z _ ↦ ?_
    simp [Finset.sum_insert ha]

private lemma isSmoothPshOn_sum_add_mul_sum_sq {ι : Type*} [Fintype ι]
    {k : ℕ∞} {u : ι → M → ℝ} {U : Set M} (hU : IsOpen U) {ε m₀ : ℝ}
    (hε : 0 < ε) (hm₀ : 0 ≤ 1 + 2 * ε * m₀)
    (hu : ∀ i, IsSmoothPshOn I k (u i) U)
    (hlow : ∀ i, ∀ z ∈ U, m₀ ≤ u i z) :
    IsSmoothPshOn I k (fun z ↦ (∑ i, u i z) + ε * ∑ i, (u i z) ^ 2) U := by
  have hcm1 : ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω)
      (fun z ↦ ∑ i, u i z) U :=
    contMDiffOn_finset_sum I Finset.univ fun i _ ↦ (hu i).contMDiffOn I
  have hcm_sq : ∀ i : ι, ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω)
      (fun z ↦ (u i z) ^ 2) U := fun i ↦
    ((hu i).contMDiffOn I).mul ((hu i).contMDiffOn I) |>.congr fun z _ ↦ by
      rw [Pi.mul_apply, sq]
  have hcm2 : ContMDiffOn (I.restrictScalars ℝ) 𝓘(ℝ) (k : ℕ∞ω)
      (fun z ↦ ε * ∑ i, (u i z) ^ 2) U :=
    contMDiffOn_const.mul (contMDiffOn_finset_sum I Finset.univ fun i _ ↦ hcm_sq i)
  have hpsh := (Complex.isManifoldPlurisubharmonicOn_sum_add_mul_sum_sq I hε hm₀
    (fun i ↦ (hu i).continuousOn I)
    (fun i ↦ (hu i).isManifoldPlurisubharmonicOn I) hlow).2
  rw [isSmoothPshOn_iff I]
  exact ⟨hU, hcm1.add hcm2, hpsh⟩

/-- **Conclusion in the proof of Theorem 2.1.** Given compact `K`, `p ∈ K`, an open
neighborhood `V` of `Y := pshFiber I k K p`, and `v` `C^k`-plurisubharmonic on `V` with
`1 / 2 < v < 1` on `V`, there exist `Δ > 0`, `C^k`-plurisubharmonic functions `ϕ` and `χstar`
on an open neighborhood `W_nbd` of `K`, and an open neighborhood `O ⊆ V ∩ W_nbd` of `Y` such
that `ϕ = 0` on `Y`, `χstar = ϕ + (Δ / 2) * v` on `O`, and `χstar = (Δ / 2) * v` on `Y`. -/
theorem thm_2_1_conclusion
    [FiniteDimensional ℂ E] [IsManifold I ω M] [T2Space M]
    {k : ℕ∞} {K : Set M} (hK : IsCompact K) {p : M} (hp : p ∈ K)
    {V : Set M} (hV_open : IsOpen V) (hYV : pshFiber I k K p ⊆ V)
    {v : M → ℝ} (hv_sm : IsSmoothPshOn I k v V)
    (hv_bd : ∀ x ∈ V, 1 / 2 < v x ∧ v x < 1) :
    ∃ (Δ : ℝ) (ϕ χstar : M → ℝ) (W_nbd O : Set M),
      0 < Δ ∧ IsOpen W_nbd ∧ K ⊆ W_nbd ∧ IsOpen O ∧ pshFiber I k K p ⊆ O ∧
      O ⊆ V ∩ W_nbd ∧ IsSmoothPshOn I k ϕ W_nbd ∧ EqOn ϕ 0 (pshFiber I k K p) ∧
      IsSmoothPshOn I k χstar W_nbd ∧
      (∀ x ∈ O, χstar x = ϕ x + (Δ / 2) * v x) ∧
      (∀ x ∈ pshFiber I k K p, χstar x = (Δ / 2) * v x) := by
  classical
  let Y : Set M := pshFiber I k K p
  by_cases hKV : K ⊆ V
  · refine ⟨2, fun _ ↦ 0, v, V, V, by norm_num, hV_open, hKV, hV_open, hYV,
      subset_inter Subset.rfl Subset.rfl, isSmoothPshOn_const I 0 hV_open, fun _ _ ↦ rfl, hv_sm,
      fun x _ ↦ by ring, fun x _ ↦ by ring⟩
  · have hKV_ne : (K \ V).Nonempty := not_subset.1 hKV
    have hfun : ∀ q : ↥(K \ V), ∃ (U_q : Set M) (ϕ_q : M → ℝ),
        IsOpen U_q ∧ K ⊆ U_q ∧ IsSmoothPshOn I k ϕ_q U_q ∧
        ϕ_q q.1 ≠ 0 ∧ ∀ x ∈ Y, ϕ_q x = 0 := fun q ↦ by
      have hq_not_Y : q.1 ∉ Y := fun hqY ↦ q.2.2 (hYV hqY)
      have hqK : q.1 ∈ K := q.2.1
      have hne : ¬ ∀ u : M → ℝ, IsSmoothPshOnSet I k K u → u q.1 = u p := by
        intro hall
        exact hq_not_Y ⟨hqK, hall⟩
      simp only [not_forall] at hne
      obtain ⟨u, hu, hu_ne⟩ := hne
      obtain ⟨U_q, hU_q_open, hKU_q, hu_sm⟩ := (isSmoothPshOnSet_iff I).1 hu
      let ϕ_q : M → ℝ := fun x ↦ u x + (-u p)
      have hϕ_sm : IsSmoothPshOn I k ϕ_q U_q :=
        hu_sm.add I (isSmoothPshOn_const I (-u p) hU_q_open)
      have hϕ_q_ne : ϕ_q q.1 ≠ 0 := by
        intro hzero
        apply hu_ne
        dsimp only [ϕ_q] at hzero
        linarith
      have hϕ_Y : ∀ x ∈ Y, ϕ_q x = 0 := fun x hxY ↦ by
        dsimp only [ϕ_q]
        rw [hxY.2 u hu, add_neg_cancel]
      exact ⟨U_q, ϕ_q, hU_q_open, hKU_q, hϕ_sm, hϕ_q_ne, hϕ_Y⟩
    choose U_q ϕ_q hU_q_open hKU_q hϕ_q_sm hϕ_q_ne hϕ_q_Y using hfun
    let B : ↥(K \ V) → Set M := fun q ↦ U_q q ∩ ϕ_q q ⁻¹' {0}ᶜ
    have hB_open : ∀ q, IsOpen (B q) := fun q ↦
      ((hϕ_q_sm q).continuousOn I).isOpen_inter_preimage (hU_q_open q) isOpen_compl_singleton
    have hKV_cov : K \ V ⊆ ⋃ q : ↥(K \ V), B q := fun q hq ↦
      mem_iUnion.2 ⟨⟨q, hq⟩, hKU_q ⟨q, hq⟩ hq.1, hϕ_q_ne ⟨q, hq⟩⟩
    obtain ⟨s, hs_cov⟩ := (hK.diff hV_open).elim_finite_subcover B hB_open hKV_cov
    have hs_ne : s.Nonempty := by
      obtain ⟨q₀, hq₀⟩ := hKV_ne
      obtain ⟨q, hqs, _⟩ := mem_iUnion₂.1 (hs_cov hq₀)
      exact ⟨q, hqs⟩
    have : Nonempty ↥s := ⟨⟨hs_ne.choose, hs_ne.choose_spec⟩⟩
    let U₀ : Set M := ⋂ i : ↥s, U_q i.1
    have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite fun i ↦ hU_q_open i.1
    have hKU₀ : K ⊆ U₀ := subset_iInter fun i ↦ hKU_q i.1
    let ϕ_i : ↥s → M → ℝ := fun i x ↦ ϕ_q i.1 x
    have hϕ_i_sm : ∀ i : ↥s, IsSmoothPshOn I k (ϕ_i i) U₀ := fun i ↦
      (hϕ_q_sm i.1).mono I hU₀_open (iInter_subset _ i)
    obtain ⟨U, K_cl, hU_open, hKU, hUK_cl, hK_cl_comp, hK_cl_U₀⟩ :=
      exists_open_compact_subset_of_isCompact I hK hU₀_open hKU₀
    have hK_cl_closed : IsClosed K_cl := hK_cl_comp.isClosed
    have hK_cl_ne : K_cl.Nonempty := ⟨p, hUK_cl (hKU hp)⟩
    have hmin_each : ∀ i : ↥s, ∃ x ∈ K_cl, IsMinOn (ϕ_i i) K_cl x := fun i ↦
      hK_cl_comp.exists_isMinOn hK_cl_ne (((hϕ_i_sm i).continuousOn I).mono hK_cl_U₀)
    choose x_min _ hx_min using hmin_each
    let m₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : ↥s ↦ ϕ_i i (x_min i)
    have hm₀_low : ∀ i : ↥s, ∀ x ∈ K_cl, m₀ ≤ ϕ_i i x := fun i x hx ↦
      (Finset.inf'_le (fun j : ↥s ↦ ϕ_i j (x_min j)) (Finset.mem_univ i)).trans (hx_min i hx)
    let ε : ℝ := 1 / (4 * (|m₀| + 1))
    have hε_pos : 0 < ε := by positivity
    have hm₀_cond : 0 ≤ 1 + 2 * ε * m₀ := by
      have hstep1 : 2 * ε * (-m₀) ≤ 2 * ε * |m₀| :=
        mul_le_mul_of_nonneg_left (neg_le_abs m₀) (by positivity)
      have hstep2 : 2 * ε * |m₀| ≤ 1 / 2 := by
        have hpos : 0 < |m₀| + 1 := by positivity
        have hle : 2 * |m₀| ≤ 2 * (|m₀| + 1) := by linarith
        have h4pos : (0 : ℝ) < 4 * (|m₀| + 1) := by positivity
        calc 2 * ε * |m₀|
            = (2 * |m₀|) / (4 * (|m₀| + 1)) := by dsimp only [ε]; ring
          _ ≤ (2 * (|m₀| + 1)) / (4 * (|m₀| + 1)) :=
              div_le_div_of_nonneg_right hle h4pos.le
          _ = 1 / 2 := by field_simp [hpos.ne']; norm_num
      linarith
    let ϕ : M → ℝ := fun x ↦ ∑ i : ↥s, ϕ_i i x
    let μ : M → ℝ := fun x ↦ ϕ x + ε * ∑ i : ↥s, (ϕ_i i x) ^ 2
    have hϕ_sm_U₀ : IsSmoothPshOn I k ϕ U₀ :=
      isSmoothPshOn_finset_sum I Finset.univ hU₀_open fun i _ ↦ hϕ_i_sm i
    have hϕ_Y : EqOn ϕ 0 Y := fun x hxY ↦ by
      dsimp only [ϕ, Pi.zero_apply]
      exact Finset.sum_eq_zero fun i _ ↦ hϕ_q_Y i.1 x hxY
    have hμ_sm_U : IsSmoothPshOn I k μ U :=
      isSmoothPshOn_sum_add_mul_sum_sq I hU_open hε_pos hm₀_cond
        (fun i ↦ (hϕ_i_sm i).mono I hU_open (hUK_cl.trans hK_cl_U₀))
        fun i z hz ↦ hm₀_low i z (hUK_cl hz)
    let F : ℝ → Set M := fun c ↦ {x ∈ K_cl | ∀ i : ↥s, |ϕ_i i x| ≤ c}
    have hF_closed : ∀ c : ℝ, IsClosed (F c) := fun c ↦ by
      have hFeq : F c = ⋂ i : ↥s, (K_cl ∩ (fun x ↦ |ϕ_i i x|) ⁻¹' Iic c) := by
        ext x
        simp only [mem_iInter, mem_inter_iff, mem_preimage, mem_Iic, F]
        exact ⟨fun ⟨hxK, hx⟩ i ↦ ⟨hxK, hx i⟩,
          fun h ↦ ⟨(h (Classical.arbitrary ↥s)).1, fun i ↦ (h i).2⟩⟩
      rw [hFeq]
      refine isClosed_iInter fun i ↦ ?_
      have hcont : ContinuousOn (fun x ↦ |ϕ_i i x|) K_cl :=
        (((hϕ_i_sm i).continuousOn I).mono hK_cl_U₀).abs
      exact hcont.preimage_isClosed_of_isClosed hK_cl_closed isClosed_Iic
    let D : ℕ → Set M := fun n ↦ K ∩ F (1 / ((n : ℝ) + 1)) ∩ Vᶜ
    have hD_closed : ∀ n : ℕ, IsClosed (D n) := fun n ↦
      (hK.isClosed.inter (hF_closed _)).inter hV_open.isClosed_compl
    have hD_comp : ∀ n : ℕ, IsCompact (D n) := fun n ↦
      hK.of_isClosed_subset (hD_closed n) (inter_subset_left.trans inter_subset_left)
    have hD_anti : Antitone D := fun m n hmn x hx ↦ by
      refine ⟨⟨hx.1.1, hx.1.2.1, fun i ↦ (hx.1.2.2 i).trans ?_⟩, hx.2⟩
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      exact one_div_le_one_div_of_le hm1 hle
    have hD_inter_empty : ⋂ n : ℕ, D n = ∅ := by
      ext x
      simp only [mem_iInter, mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, D]
      intro hx
      have hxK : x ∈ K := (hx 0).1.1
      have hxV : x ∉ V := (hx 0).2
      have hxKV : x ∈ K \ V := ⟨hxK, hxV⟩
      obtain ⟨q₀, hq₀s, hxq₀⟩ := mem_iUnion₂.1 (hs_cov hxKV)
      have hne0 : |ϕ_i ⟨q₀, hq₀s⟩ x| ≠ 0 := abs_ne_zero.2 hxq₀.2
      have hpos : 0 < |ϕ_i ⟨q₀, hq₀s⟩ x| := abs_pos.2 hxq₀.2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hle : |ϕ_i ⟨q₀, hq₀s⟩ x| ≤ 1 / ((n : ℝ) + 1) := (hx n).1.2.2 ⟨q₀, hq₀s⟩
      linarith
    have hex_empty : ∃ n : ℕ, D n = ∅ := by
      by_contra hall
      have hne : ∀ n : ℕ, (D n).Nonempty := fun n ↦
        nonempty_iff_ne_empty.2 fun hemp ↦ hall ⟨n, hemp⟩
      have hinter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        D (fun n ↦ hD_anti (Nat.le_succ n)) hne (hD_comp 0) hD_closed
      rw [hD_inter_empty] at hinter
      exact not_nonempty_empty hinter
    obtain ⟨n₀, hn₀⟩ := hex_empty
    let c : ℝ := 1 / ((n₀ : ℝ) + 1)
    have hc_pos : 0 < c := by positivity
    have hKFV : K ∩ F c ⊆ V := fun x ⟨hxK, hxF⟩ ↦ by
      by_contra hxV
      have hxD : x ∈ D n₀ := ⟨⟨hxK, hxF⟩, hxV⟩
      rw [hn₀] at hxD
      exact hxD
    let W : Set M := U ∩ (F c \ V)ᶜ
    have hW_open : IsOpen W := hU_open.inter ((hF_closed c).sdiff hV_open).isOpen_compl
    have hKW : K ⊆ W := fun x hxK ↦ ⟨hKU hxK, fun hxFV ↦ hxFV.2 (hKFV ⟨hxK, hxFV.1⟩)⟩
    have hWU : W ⊆ U := inter_subset_left
    have hWFV : W ∩ F c ⊆ V := fun x ⟨hxW, hxF⟩ ↦ by
      by_contra hxV
      exact hxW.2 ⟨hxF, hxV⟩
    let H : Set M := {x ∈ U | ∀ i : ↥s, |ϕ_i i x| < c}
    have hHF : H ⊆ F c := fun x ⟨hxU, hxH⟩ ↦ ⟨hUK_cl hxU, fun i ↦ (hxH i).le⟩
    have hclHF : closure H ⊆ F c := closure_minimal hHF (hF_closed c)
    have hWclHV : W ∩ closure H ⊆ V := fun x ⟨hxW, hxcl⟩ ↦ hWFV ⟨hxW, hclHF hxcl⟩
    let Δ : ℝ := ε * c ^ 2
    have hΔ_pos : 0 < Δ := by positivity
    let δ : ℝ := Δ / 5
    have hδ_pos : 0 < δ := by positivity
    have hμ_ge : ∀ x ∈ W \ closure H, Δ ≤ μ x - ϕ x := fun x ⟨hxW, hxcl⟩ ↦ by
      have hxH : x ∉ H := fun hxH ↦ hxcl (subset_closure hxH)
      have hnot : ¬ ∀ i : ↥s, |ϕ_i i x| < c := fun hall ↦ hxH ⟨hWU hxW, hall⟩
      simp only [not_forall, not_lt] at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have hsq : c ^ 2 ≤ (ϕ_i i₀ x) ^ 2 := by
        rw [← sq_abs (ϕ_i i₀ x)]
        exact pow_le_pow_left₀ hc_pos.le hi₀ 2
      have hsum_ge : c ^ 2 ≤ ∑ i : ↥s, (ϕ_i i x) ^ 2 :=
        hsq.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (ϕ_i j x)) (Finset.mem_univ i₀))
      have hdiff : μ x - ϕ x = ε * ∑ i : ↥s, (ϕ_i i x) ^ 2 := by
        dsimp only [μ]; ring
      rw [hdiff]
      exact mul_le_mul_of_nonneg_left hsum_ge hε_pos.le
    let χstar : M → ℝ := fun x ↦
      if x ∈ V then Complex.regMaxTwo δ (ϕ x + (Δ / 2) * v x, μ x) else μ x
    have hWV_open : IsOpen (W ∩ V) := hW_open.inter hV_open
    have hWH_open : IsOpen (W \ closure H) := hW_open.sdiff isClosed_closure
    have hχ_WV : IsSmoothPshOn I k χstar (W ∩ V) := by
      have hϕ_WV : IsSmoothPshOn I k ϕ (W ∩ V) :=
        hϕ_sm_U₀.mono I hWV_open ((inter_subset_left.trans hWU).trans (hUK_cl.trans hK_cl_U₀))
      have hv_WV : IsSmoothPshOn I k v (W ∩ V) := hv_sm.mono I hWV_open inter_subset_right
      have hμ_WV : IsSmoothPshOn I k μ (W ∩ V) :=
        hμ_sm_U.mono I hWV_open (inter_subset_left.trans hWU)
      have hsum_WV : IsSmoothPshOn I k (fun x ↦ ϕ x + (Δ / 2) * v x) (W ∩ V) :=
        hϕ_WV.add I (hv_WV.const_mul I (by positivity))
      have hreg := hsum_WV.regMaxTwo I hδ_pos hμ_WV
      refine isSmoothPshOn_congr I hreg fun x hx ↦ ?_
      dsimp only [χstar]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hx.2).elim]
    have hχ_WH : IsSmoothPshOn I k χstar (W \ closure H) := by
      have hμ_WH : IsSmoothPshOn I k μ (W \ closure H) :=
        hμ_sm_U.mono I hWH_open (sdiff_subset.trans hWU)
      refine isSmoothPshOn_congr I hμ_WH fun x hx ↦ ?_
      dsimp only [χstar]
      by_cases hxV : x ∈ V
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hxV).elim]
        have hgap := hμ_ge x hx
        have hv_lt : v x < 1 := (hv_bd x hxV).2
        have hmul_lt : (Δ / 2) * v x < (Δ / 2) * 1 :=
          mul_lt_mul_of_pos_left hv_lt (by positivity)
        have hle_reg : ϕ x + (Δ / 2) * v x ≤ μ x - δ := by
          dsimp only [δ]
          linarith
        exact (Complex.regMaxTwo_eq_snd_of_le hδ_pos hle_reg).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ (hxV h).elim]
    have hW_union : W ∩ V ∪ W \ closure H = W := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hx.1
        · exact hx.1
      · intro hxW
        by_cases hxV : x ∈ V
        · exact Or.inl ⟨hxW, hxV⟩
        · refine Or.inr ⟨hxW, fun hxcl ↦ hxV (hWclHV ⟨hxW, hxcl⟩)⟩
    have hχ_W : IsSmoothPshOn I k χstar W := by
      rw [← hW_union]
      exact isSmoothPshOn_glue I hχ_WV hχ_WH
    have hϕ_W : IsSmoothPshOn I k ϕ W :=
      hϕ_sm_U₀.mono I hW_open (hWU.trans (hUK_cl.trans hK_cl_U₀))
    let O : Set M := (W ∩ V) ∩ (fun x ↦ μ x - ϕ x) ⁻¹' Iio (Δ / 40)
    have hO_open : IsOpen O := by
      have hcont : ContinuousOn (fun x ↦ μ x - ϕ x) (W ∩ V) :=
        ((hμ_sm_U.continuousOn I).mono (inter_subset_left.trans hWU)).sub
          ((hϕ_sm_U₀.continuousOn I).mono
            ((inter_subset_left.trans hWU).trans (hUK_cl.trans hK_cl_U₀)))
      exact hcont.isOpen_inter_preimage hWV_open isOpen_Iio
    have hYO : Y ⊆ O := fun x hxY ↦ by
      have hxW : x ∈ W := hKW hxY.1
      have hxV : x ∈ V := hYV hxY
      have hϕx : ϕ x = 0 := hϕ_Y hxY
      have hμx : μ x = 0 := by
        dsimp only [μ]
        rw [hϕx, zero_add]
        have hsum0 : ∑ i : ↥s, (ϕ_i i x) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            dsimp only [ϕ_i]
            rw [hϕ_q_Y i.1 x hxY, zero_pow two_ne_zero]
        rw [hsum0, mul_zero]
      refine ⟨⟨hxW, hxV⟩, ?_⟩
      change μ x - ϕ x < Δ / 40
      rw [hμx, hϕx, sub_zero]
      positivity
    have hO_sub : O ⊆ V ∩ W := fun x hx ↦ ⟨hx.1.2, hx.1.1⟩
    have hχ_O : ∀ x ∈ O, χstar x = ϕ x + (Δ / 2) * v x := fun x hxO ↦ by
      dsimp only [χstar]
      have hxV : x ∈ V := hxO.1.2
      rw [ite_eq_left_iff.mpr fun h ↦ (h hxV).elim]
      have hv_gt : 1 / 2 < v x := (hv_bd x hxV).1
      have hdiff_lt : μ x - ϕ x < Δ / 40 := hxO.2
      have hmul_gt : (Δ / 2) * (1 / 2) < (Δ / 2) * v x :=
        mul_lt_mul_of_pos_left hv_gt (by positivity)
      have hle : μ x + δ ≤ ϕ x + (Δ / 2) * v x := by
        dsimp only [δ]
        linarith
      exact Complex.regMaxTwo_eq_fst_of_ge hδ_pos hle
    have hχ_Y : ∀ x ∈ Y, χstar x = (Δ / 2) * v x := fun x hxY ↦ by
      rw [hχ_O x (hYO hxY), hϕ_Y hxY, Pi.zero_apply, zero_add]
    exact ⟨Δ, ϕ, χstar, W, O, hΔ_pos, hW_open, hKW, hO_open, hYO, hO_sub,
      hϕ_W, hϕ_Y, hχ_W, hχ_O, hχ_Y⟩

/-- **Theorem 2.1(a).** If `K ⊆ M` is compact, `p ∈ K`, and `pshFiber I k K p = {p}`, then
`p ∉ pshCore I k K`. -/
theorem thm_2_1_a
    [FiniteDimensional ℂ E] [IsManifold I ω M] [T2Space M]
    {k : ℕ∞} {K : Set M} (hK : IsCompact K) {p : M} (hp : p ∈ K)
    (hY : pshFiber I k K p = {p}) : p ∉ pshCore I k K := by
  obtain ⟨v, V₀, hV₀_open, hpV₀, _, hv_sm_inf, hv_bd, hv_strict⟩ :=
    Complex.exists_contMDiff_isStrictlyPlurisubharmonicOn_ball I isOpen_univ (mem_univ p)
  have hv_sm : IsSmoothPshOn I k v V₀ :=
    (isSmoothPshOn_iff I).2
      ⟨hV₀_open, (hv_sm_inf.of_le (WithTop.coe_le_coe.mpr le_top)).contMDiffOn,
        hv_strict.isManifoldPlurisubharmonicOn I⟩
  have hYV₀ : pshFiber I k K p ⊆ V₀ := by
    rw [hY]
    exact singleton_subset_iff.2 hpV₀
  obtain ⟨Δ, ϕ, χstar, W_nbd, O, hΔ_pos, hW_open, hKW, hO_open, hYO, hO_sub,
      hϕ_W, _, hχ_W, hχ_O, _⟩ :=
    thm_2_1_conclusion I hK hp hV₀_open hYV₀ hv_sm fun w _ ↦ hv_bd w
  have hpO : p ∈ O := hYO (mem_pshFiber_self I hp)
  have hOV₀ : O ⊆ V₀ := hO_sub.trans inter_subset_left
  have hOW : O ⊆ W_nbd := hO_sub.trans inter_subset_right
  have hΩ_open : IsOpen ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hO_open
  have hp_tgt : extChartAt I p p ∈ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' O := by
    refine ⟨mem_extChartAt_target p, ?_⟩
    rw [Set.mem_preimage, (extChartAt I p).left_inv (mem_extChartAt_source p)]
    exact hpO
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hΩ_open (extChartAt I p p) hp_tgt
  let B : Set E := ball (extChartAt I p p) r
  let U_conn : Set M := (extChartAt I p).source ∩ extChartAt I p ⁻¹' B
  have hU_open : IsOpen U_conn := isOpen_extChartAt_preimage' p isOpen_ball
  have hpU : p ∈ U_conn := ⟨mem_extChartAt_source p, mem_ball_self hr_pos⟩
  have hUO : U_conn ⊆ O := fun w hw ↦ by
    have hw' : (extChartAt I p).symm (extChartAt I p w) ∈ O := (hball hw.2).2
    rwa [(extChartAt I p).left_inv hw.1] at hw'
  have hU_img : U_conn = (extChartAt I p).symm '' B := by
    ext w
    constructor
    · intro hw
      exact ⟨extChartAt I p w, hw.2, (extChartAt I p).left_inv hw.1⟩
    · rintro ⟨z, hzB, rfl⟩
      have hz_tgt : z ∈ (extChartAt I p).target := (hball hzB).1
      refine ⟨(extChartAt I p).map_target hz_tgt, ?_⟩
      rw [Set.mem_preimage, (extChartAt I p).right_inv hz_tgt]
      exact hzB
  have hU_conn : IsConnected U_conn := by
    rw [hU_img]
    have hB_pre : IsPreconnected B := (convex_ball (extChartAt I p p) r).isPreconnected
    exact ⟨(nonempty_ball.2 hr_pos).image _,
      hB_pre.image _ ((continuousOn_extChartAt_symm p).mono fun z hz ↦ (hball hz).1)⟩
  have hU_strict_v : Complex.IsManifoldStrictlyPlurisubharmonicOn I
      (fun w ↦ (v w : EReal)) U_conn :=
    hv_strict.mono I (hUO.trans hOV₀) ⟨p, hpU, EReal.coe_ne_bot _⟩
  have hv_near : Complex.IsManifoldStrictlyPlurisubharmonicNear I (fun w ↦ (v w : EReal)) O p :=
    (Complex.isManifoldStrictlyPlurisubharmonicNear_iff I).2
      ⟨U_conn, hU_open, hU_conn, hpU, hUO, hU_strict_v⟩
  have hscaled_near : Complex.IsManifoldStrictlyPlurisubharmonicNear I
      (fun w ↦ (((Δ / 2) * v w : ℝ) : EReal)) O p := by
    have h1 := hv_near.const_mul I (c := Δ / 2) (by positivity)
    exact h1.congr I fun w _ ↦ (EReal.coe_mul (Δ / 2) (v w)).symm
  have hϕ_O : Complex.IsManifoldPlurisubharmonicOn I (fun w ↦ (ϕ w : EReal)) O :=
    (hϕ_W.mono I hO_open hOW).isManifoldPlurisubharmonicOn I
  have hχ_near_O : Complex.IsManifoldStrictlyPlurisubharmonicNear I
      (fun z ↦ (χstar z : EReal)) O p := by
    have hsum := hscaled_near.add_left I hϕ_O (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)
    refine hsum.congr I fun w hw ↦ ?_
    dsimp only [Pi.add_apply]
    rw [← EReal.coe_add, hχ_O w hw]
  have hχ_near_W : Complex.IsManifoldStrictlyPlurisubharmonicNear I
      (fun z ↦ (χstar z : EReal)) W_nbd p :=
    hχ_near_O.mono I hOW
  intro hp_core
  exact ((mem_pshCore_iff I).1 hp_core).2 χstar W_nbd hW_open hKW hχ_W hχ_near_W

end TheoremTwoOne

/-! ### Erratum counterexample for the `1 + ε * m₀ > 0` convexity-monotonicity condition -/

section ErratumCounterexample

/-- Explicit counterexample showing that the paper's condition `1 + ε * m₀ > 0` (omitting the
factor `2` in `∂_{tᵢ}(tᵢ + ε tᵢ²) = 1 + 2 ε tᵢ`) does not guarantee that `x ↦ x + ε * x ^ 2`
has positive derivative or is monotone on `(m₀, ∞)`: with `m₀ = -1`, `ε = 2 / 3`, `t₁ = -9 / 10`,
and `t₂ = -4 / 5`, we have `0 < 1 + ε * m₀` and `m₀ < t₁ < t₂`, yet the derivative at `t₁` is
`-1 / 5 < 0` and `t₂ + ε * t₂ ^ 2 < t₁ + ε * t₁ ^ 2`. -/
theorem quadratic_perturbation_not_monotone_of_one_plus_eps_m0 :
    ∃ (m₀ ε t₁ t₂ : ℝ),
      0 < ε ∧ 0 < 1 + ε * m₀ ∧ m₀ < t₁ ∧ t₁ < t₂ ∧
        deriv (fun x : ℝ ↦ x + ε * x ^ 2) t₁ < 0 ∧
        t₂ + ε * t₂ ^ 2 < t₁ + ε * t₁ ^ 2 := by
  refine ⟨-1, 2 / 3, -9 / 10, -4 / 5, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, by norm_num⟩
  have hd : HasDerivAt (fun x : ℝ ↦ x + (2 / 3 : ℝ) * x ^ 2)
      (1 + (2 / 3 : ℝ) * (↑2 * (-9 / 10 : ℝ) ^ (2 - 1))) (-9 / 10) :=
    (hasDerivAt_id (-9 / 10 : ℝ)).add ((hasDerivAt_pow 2 (-9 / 10 : ℝ)).const_mul (2 / 3 : ℝ))
  rw [hd.deriv]
  norm_num

end ErratumCounterexample

end Papers.arxiv_2211_05887
