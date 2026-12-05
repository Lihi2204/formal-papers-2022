module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Cant, "Contactomorphisms of the
   sphere without translated points", arXiv:2210.11002, https://arxiv.org/abs/2210.11002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2210_11002.StandardSphere
public import Papers.arxiv_2210_11002.TranslatedPoints

/-!
# Focal contactomorphisms and disappearance of translated points

This module formalizes Section 3 and the conjugation lemma of Section 4 of Dylan Cant,
*Contactomorphisms of the sphere without translated points*, `arXiv:2210.11002`.

## Main declarations

* `Papers.arxiv_2210_11002.IsFocalContactomorphism`: Definition 5 (`defn:focal`) — a
  coorientation-preserving contactomorphism fixing `(p, q)` with `g(p) > 0 > g(q)`, arbitrarily
  small invariant neighborhoods at `q`, and global attraction `φ^[n] z → q` for every `z ≠ p`.
* `Papers.arxiv_2210_11002.IsFocalContactomorphism.eventually_mapsTo_of_isCompact`: compact
  attraction away from `p` (Definition 5 remark).
* `Papers.arxiv_2210_11002.IsFocalContactomorphism.zeroScalingSet_nonempty`: for any focal
  contactomorphism on a boundaryless contact manifold, the zero-scaling locus `Σ_n` of every
  iterate `φ ^ n` is nonempty.
* `Papers.arxiv_2210_11002.IsFocalContactomorphism.eventually_zeroScalingSet_subset`,
  `Papers.arxiv_2210_11002.IsFocalContactomorphism.tendsto_sSup_dist_zeroScalingSet`,
  `Papers.arxiv_2210_11002.IsFocalContactomorphism.tendsto_infDist_zeroScalingSet`: Lemma 2
  (`lemma:technical_1`) — `Σ_n` enters arbitrarily small neighborhoods of `p`, `φ^n(Σ_n)` enters
  arbitrarily small neighborhoods of `q`, and the distances to `p` and `q` tend to `0`.
* `Papers.arxiv_2210_11002.image_zeroScalingSet_eq_zeroScalingSet_symm`: the Footnote 3
  duality `ψ '' Σ_ψ = Σ_{ψ⁻¹}`.
* `Papers.arxiv_2210_11002.IsFocalContactomorphism.eventually_no_isTranslatedPoint_stdSphere`:
  Corollary 3 (`cor:cor`) — if `φ` is focal for `(p, q)` on `(S^{2n-1}, α_{\mathrm{std}})` with
  `q` not on the Hopf circle through `p`, then all sufficiently high iterates `φ ^ k` have no
  translated points.
* `Papers.arxiv_2210_11002.IsFocalContactomorphism.conj`: Lemma 4 (Section 4) — conjugation
  invariance of the focal property.

## Source correspondence

* Section 3, Definition 5: `IsFocalContactomorphism`,
  `IsFocalContactomorphism.eventually_mapsTo_of_isCompact`.
* Section 3, Lemma 2 & Footnote 3:
  `IsFocalContactomorphism.eventually_zeroScalingSet_subset`,
  `IsFocalContactomorphism.tendsto_sSup_dist_zeroScalingSet`,
  `IsFocalContactomorphism.tendsto_infDist_zeroScalingSet`,
  `image_zeroScalingSet_eq_zeroScalingSet_symm`.
* Section 3, Corollary 3:
  `IsFocalContactomorphism.eventually_no_isTranslatedPoint_stdSphere`.
* Section 4, Lemma 4: `IsFocalContactomorphism.conj`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Papers.arxiv_2210_11002

namespace Papers.arxiv_2210_11002

section FocalDefinition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : TauCeti.SmoothForm I M ℝ 1} {φ σ : M ≃ₘ⟮I, I⟯ M}

/-- A coorientation-preserving contactomorphism `φ` has the **focal property** for `(p, q)` if:
1. `p` and `q` are fixed points of `φ`, `(φ^* α)_p > α_p` (i.e. `g(p) > 0`), and
   `(φ^* α)_q < α_q` (i.e. `g(q) < 0`);
2. `q` admits arbitrarily small `φ`-invariant neighborhoods `U` (`φ(U) ⊆ U`);
3. for every `z ≠ p`, the forward iterates `φ^[n] z` converge to `q` as `n → ∞`. -/
structure IsFocalContactomorphism (hα : α.IsContactForm)
    (hφ : φ.PreservesCoorientation α α) (p q : M) : Prop where
  /-- The repelling point `p` is fixed by `φ`. -/
  fix_source : φ p = p
  /-- The attracting point `q` is fixed by `φ`. -/
  fix_target : φ q = q
  /-- The scaling factor is strictly positive at `p`, equivalently `(φ^* α)_p > α_p`. -/
  scalingFactor_source_pos : 0 < scalingFactor hα hφ p
  /-- The scaling factor is strictly negative at `q`, equivalently `(φ^* α)_q < α_q`. -/
  scalingFactor_target_neg : scalingFactor hα hφ q < 0
  /-- `q` has arbitrarily small `φ`-invariant neighborhoods. -/
  attracting_target : ∀ V ∈ 𝓝 q, ∃ U ∈ 𝓝 q, U ⊆ V ∧ MapsTo φ U U
  /-- Every point other than `p` converges to `q` under forward iteration of `φ`. -/
  tendsto_target : ∀ z : M, z ≠ p → Tendsto (fun n : ℕ ↦ φ^[n] z) atTop (𝓝 q)

/-- The focal points `p` and `q` are necessarily distinct. -/
theorem IsFocalContactomorphism.source_ne_target {hα : α.IsContactForm}
    {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) : p ≠ q := by
  intro hpq
  have h1 := hfoc.scalingFactor_source_pos
  have h2 := hfoc.scalingFactor_target_neg
  rw [hpq] at h1
  linarith

/-- The exponential scaling multiplier at `p` is strictly greater than `1`. -/
theorem IsFocalContactomorphism.one_lt_exp_scalingFactor_source {hα : α.IsContactForm}
    {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) : 1 < Real.exp (scalingFactor hα hφ p) :=
  Real.one_lt_exp_iff.mpr hfoc.scalingFactor_source_pos

/-- The exponential scaling multiplier at `q` is strictly less than `1`. -/
theorem IsFocalContactomorphism.exp_scalingFactor_target_lt_one {hα : α.IsContactForm}
    {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) : Real.exp (scalingFactor hα hφ q) < 1 :=
  Real.exp_lt_one_iff.mpr hfoc.scalingFactor_target_neg

/-- Any neighborhood of the attracting focal point `q` contains an *open* `φ`-invariant
neighborhood of `q`. -/
theorem IsFocalContactomorphism.exists_isOpen_attracting_target {hα : α.IsContactForm}
    {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) {V : Set M} (hV : V ∈ 𝓝 q) :
    ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ U ⊆ V ∧ MapsTo φ U U := by
  obtain ⟨W, hW_nhds, hWV, hW_maps⟩ := hfoc.attracting_target V hV
  refine ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.mpr hW_nhds,
    interior_subset.trans hWV, ?_⟩
  have hopen_img : IsOpen (φ '' interior W) :=
    φ.toHomeomorph.isOpenMap (interior W) isOpen_interior
  have hsub_img : φ '' interior W ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hW_maps (interior_subset hx)
  intro x hx
  exact interior_maximal hsub_img hopen_img ⟨x, hx, rfl⟩

/-- **Compact attraction**: any compact subset `K` disjoint from `p` is mapped into any given
neighborhood `V` of `q` by all sufficiently high iterates of `φ`. -/
theorem IsFocalContactomorphism.eventually_mapsTo_of_isCompact {hα : α.IsContactForm}
    {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) {K : Set M} (hK : IsCompact K) (hpK : p ∉ K)
    {V : Set M} (hV : V ∈ 𝓝 q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → MapsTo (φ^[n]) K V := by
  obtain ⟨U, hU_open, hqU, hUV, hU_inv⟩ := hfoc.exists_isOpen_attracting_target hV
  let W : ℕ → Set M := fun n ↦ (φ^[n]) ⁻¹' U
  have hW_open : ∀ n : ℕ, IsOpen (W n) := fun n ↦
    hU_open.preimage (φ.continuous.iterate n)
  have hcover : K ⊆ ⋃ n : ℕ, W n := by
    intro z hz
    have hzp : z ≠ p := fun h ↦ hpK (h ▸ hz)
    have hev := (hfoc.tendsto_target z hzp).eventually (hU_open.mem_nhds hqU)
    obtain ⟨n, hn⟩ := hev.exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hW_open hcover
  refine ⟨s.sup id, fun m hm z hz ↦ ?_⟩
  obtain ⟨n, hn_mem, hzn⟩ := mem_iUnion₂.mp (hs hz)
  have hnm : n ≤ m := (Finset.le_sup (f := id) hn_mem).trans hm
  have hstep : φ^[m] z = φ^[m - n] (φ^[n] z) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hnm]
  rw [hstep]
  exact hUV ((hU_inv.iterate (m - n)) hzn)

/-- The scaling factor of `φ ^ n` at the fixed point `p` equals `n * g(p)`. -/
theorem IsFocalContactomorphism.scalingFactor_iterate_source {hα : α.IsContactForm}
    {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) (n : ℕ) :
    scalingFactor hα (preservesCoorientation_pow hφ n) p = n * scalingFactor hα hφ p := by
  rw [scalingFactor_iterate hα hφ n p]
  have hfix : ∀ k : ℕ, φ^[k] p = p := fun k ↦ Function.iterate_fixed hfoc.fix_source k
  simp [hfix]

/-- The scaling factor of `φ ^ n` at the fixed point `q` equals `n * g(q)`. -/
theorem IsFocalContactomorphism.scalingFactor_iterate_target {hα : α.IsContactForm}
    {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) (n : ℕ) :
    scalingFactor hα (preservesCoorientation_pow hφ n) q = n * scalingFactor hα hφ q := by
  rw [scalingFactor_iterate hα hφ n q]
  have hfix : ∀ k : ℕ, φ^[k] q = q := fun k ↦ Function.iterate_fixed hfoc.fix_target k
  simp [hfix]

/-- On a boundaryless contact manifold, both focal points lie in the same connected component and
every iterate `φ ^ n` has a nonempty zero-scaling locus `Σ_n`. -/
theorem IsFocalContactomorphism.zeroScalingSet_nonempty [I.Boundaryless]
    {hα : α.IsContactForm} {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) (n : ℕ) :
    (zeroScalingSet hα (preservesCoorientation_pow hφ n)).Nonempty := by
  cases n with
  | zero =>
      refine ⟨p, ?_⟩
      rw [mem_zeroScalingSet_iff, hfoc.scalingFactor_iterate_source 0]
      simp
  | succ m =>
      have hv_ex : ∃ v : E, v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hα.apply_ne_zero p
        ext w
        have hw : w = 0 := funext fun i ↦ hall (w i)
        rw [hw, ContinuousAlternatingMap.map_zero]
        rfl
      obtain ⟨v, hv⟩ := hv_ex
      have htarget : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
        extChartAt_target_mem_nhds (I := I) p
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp htarget
      let x₀ : E := extChartAt I p p
      let w : E := x₀ + (r / (2 * ‖v‖)) • v
      have hw_ball : w ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hv))),
          div_mul_eq_div_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
        exact half_lt_self hr_pos
      have hw_ne : w ≠ x₀ := by
        intro h
        have hsmul : (r / (2 * ‖v‖)) • v = 0 := by simpa [w] using h
        rcases smul_eq_zero.mp hsmul with hc | hv0
        · exact (div_pos hr_pos (mul_pos two_pos (norm_pos_iff.mpr hv))).ne' hc
        · exact hv hv0
      let z : M := (extChartAt I p).symm w
      have hz_ne : z ≠ p := by
        intro hzp
        apply hw_ne
        have h1 := congrArg (extChartAt I p) hzp
        rw [(extChartAt I p).right_inv (hr_ball hw_ball)] at h1
        exact h1
      have hconn_ball : IsPreconnected ((extChartAt I p).symm '' Metric.ball x₀ r) :=
        (convex_ball x₀ r).isPreconnected.image _
          ((continuousOn_extChartAt_symm (I := I) p).mono hr_ball)
      have hp_mem_img : p ∈ (extChartAt I p).symm '' Metric.ball x₀ r :=
        ⟨x₀, Metric.mem_ball_self hr_pos, (extChartAt I p).left_inv (mem_extChartAt_source p)⟩
      have hsub_comp : (extChartAt I p).symm '' Metric.ball x₀ r ⊆ connectedComponent p :=
        hconn_ball.subset_connectedComponent hp_mem_img
      have hz_comp : z ∈ connectedComponent p := hsub_comp ⟨w, hw_ball, rfl⟩
      have hφ_comp : MapsTo φ (connectedComponent p) (connectedComponent p) := by
        have hconn_img : IsPreconnected (φ '' connectedComponent p) :=
          isPreconnected_connectedComponent.image φ φ.continuous.continuousOn
        have hp_img : p ∈ φ '' connectedComponent p :=
          ⟨p, mem_connectedComponent, hfoc.fix_source⟩
        intro x hx
        exact hconn_img.subset_connectedComponent hp_img ⟨x, hx, rfl⟩
      have hiter_comp : ∀ k : ℕ, φ^[k] z ∈ connectedComponent p := fun k ↦
        (hφ_comp.iterate k) hz_comp
      have hq_comp : q ∈ connectedComponent p :=
        isClosed_connectedComponent.mem_of_tendsto (hfoc.tendsto_target z hz_ne)
          (Eventually.of_forall hiter_comp)
      let gn := scalingFactor hα (preservesCoorientation_pow hφ (m + 1))
      have hgp : 0 < gn p := by
        dsimp only [gn]
        rw [hfoc.scalingFactor_iterate_source]
        exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hfoc.scalingFactor_source_pos
      have hgq : gn q < 0 := by
        dsimp only [gn]
        rw [hfoc.scalingFactor_iterate_target]
        exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.succ_pos m))
          hfoc.scalingFactor_target_neg
      have h0_mem : (0 : ℝ) ∈ gn '' connectedComponent p :=
        isPreconnected_connectedComponent.intermediate_value hq_comp mem_connectedComponent
          (contMDiff_scalingFactor hα
            (preservesCoorientation_pow hφ (m + 1))).continuous.continuousOn
          ⟨hgq.le, hgp.le⟩
      obtain ⟨y, -, hy⟩ := h0_mem
      exact ⟨y, (mem_zeroScalingSet_iff hα (preservesCoorientation_pow hφ (m + 1))).mpr hy⟩

/-- For any coorientation-preserving contactomorphism `ψ`, the image of `Σ_ψ` under `ψ` is the
zero-scaling locus `Σ_{ψ⁻¹}` of its inverse. -/
theorem image_zeroScalingSet_eq_zeroScalingSet_symm (hα : α.IsContactForm)
    (hψ : φ.PreservesCoorientation α α) :
    φ '' zeroScalingSet hα hψ = zeroScalingSet hα hψ.symm := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_zeroScalingSet_iff] at hx ⊢
    rw [scalingFactor_symm hα hψ, φ.symm_apply_apply, hx, neg_zero]
  · intro hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    rw [mem_zeroScalingSet_iff] at hy ⊢
    rw [scalingFactor_symm hα hψ] at hy
    linarith

/-- For a focal contactomorphism `φ` on a compact contact manifold `M` and arbitrary open
neighborhoods `U_p` of `p` and `U_q` of `q`, eventually `Σ_n ⊆ U_p` and `φ^n(Σ_n) ⊆ U_q`. -/
theorem IsFocalContactomorphism.eventually_zeroScalingSet_subset [CompactSpace M]
    {hα : α.IsContactForm} {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q)
    {U_p U_q : Set M} (hUp : IsOpen U_p) (hUq : IsOpen U_q) (hp : p ∈ U_p) (hq : q ∈ U_q) :
    ∀ᶠ n : ℕ in atTop,
      zeroScalingSet hα (preservesCoorientation_pow hφ n) ⊆ U_p ∧
      (φ ^ n) '' zeroScalingSet hα (preservesCoorientation_pow hφ n) ⊆ U_q := by
  let g := scalingFactor hα hφ
  have hg_cont : Continuous g := (contMDiff_scalingFactor hα hφ).continuous
  -- Pick `M_bound > sup_z |g(z)|` using compactness of `M`.
  have hbdd : ∃ M_bound : ℝ, 0 < M_bound ∧ ∀ z : M, |g z| < M_bound := by
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ p⟩
      (continuous_abs.comp hg_cont).continuousOn
    refine ⟨|g z₀| + 1, by positivity, fun z ↦ ?_⟩
    exact lt_of_le_of_lt (hz₀ (mem_univ z)) (lt_add_one _)
  obtain ⟨M_bound, hM_pos, hM_gt⟩ := hbdd
  -- Pick `δ > 0` with `δ < g(p)` and `-δ > g(q)`.
  let δ : ℝ := min (g p) (-g q) / 2
  have hδ_pos : 0 < δ :=
    half_pos (lt_min hfoc.scalingFactor_source_pos (neg_pos.mpr hfoc.scalingFactor_target_neg))
  have hδ_lt_p : δ < g p :=
    (half_lt_self (lt_min hfoc.scalingFactor_source_pos
      (neg_pos.mpr hfoc.scalingFactor_target_neg))).trans_le (min_le_left _ _)
  have hδ_lt_q : g q < -δ := by
    have h : δ < -g q := (half_lt_self (lt_min hfoc.scalingFactor_source_pos
      (neg_pos.mpr hfoc.scalingFactor_target_neg))).trans_le (min_le_right _ _)
    linarith
  -- Shrink `U_p` and `U_q` to `U_p'` and `U_q'` satisfying (a) and (b).
  let U_p' : Set M := U_p ∩ {z | δ < g z}
  have hUp'_open : IsOpen U_p' := hUp.inter (isOpen_lt continuous_const hg_cont)
  have hp_Up' : p ∈ U_p' := ⟨hp, hδ_lt_p⟩
  have hUq_nhds : U_q ∩ {z | g z < -δ} ∈ 𝓝 q :=
    (hUq.inter (isOpen_lt hg_cont continuous_const)).mem_nhds ⟨hq, hδ_lt_q⟩
  obtain ⟨U_q', hUq'_open, hq_Uq', hUq'_sub, hUq'_inv⟩ :=
    hfoc.exists_isOpen_attracting_target hUq_nhds
  have hUq'_sub_Uq : U_q' ⊆ U_q := fun z hz ↦ (hUq'_sub hz).1
  have hUq'_neg : ∀ z ∈ U_q', g z < -δ := fun z hz ↦ (hUq'_sub hz).2
  -- Property (c): find `N` so that `φ^[m] (M \ U_p') ⊆ U_q'` for all `m ≥ N`.
  obtain ⟨N, hN⟩ := hfoc.eventually_mapsTo_of_isCompact
    hUp'_open.isClosed_compl.isCompact (fun h ↦ h hp_Up') (hUq'_open.mem_nhds hq_Uq')
  -- Choose threshold `N₀` sufficiently large for both estimates.
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((N : ℝ) * (M_bound + δ) / δ)
  let N₀ : ℕ := max (max N 1) N₁
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  have hn_ge_N : N ≤ n := ((le_max_left N 1).trans (le_max_left _ N₁)).trans hn
  have hn_pos : 0 < n := ((le_max_right N 1).trans (le_max_left _ N₁)).trans hn
  have hn_gt_ratio : (N : ℝ) * (M_bound + δ) < (n : ℝ) * δ := by
    have h1 : (N : ℝ) * (M_bound + δ) / δ < (n : ℝ) :=
      hN₁.trans_le (Nat.cast_le.mpr ((le_max_right _ N₁).trans hn))
    exact (div_lt_iff₀ hδ_pos).mp h1
  -- First inclusion: `Σ_n ⊆ U_p' ⊆ U_p`.
  have hzero_sub_Up' : zeroScalingSet hα (preservesCoorientation_pow hφ n) ⊆ U_p' := by
    intro z hz
    by_contra hz_not
    have htail : ∀ j : ℕ, N ≤ j → g (φ^[j] z) < -δ := fun j hj ↦
      hUq'_neg _ (hN j hj hz_not)
    have hzero : ∑ j ∈ Finset.range n, g (φ^[j] z) = 0 := by
      rw [← scalingFactor_iterate hα hφ n z]
      exact (mem_zeroScalingSet_iff hα (preservesCoorientation_pow hφ n)).mp hz
    have hsplit : ∑ j ∈ Finset.range n, g (φ^[j] z) =
        ∑ j ∈ Finset.range N, g (φ^[j] z) + ∑ j ∈ Finset.Ico N n, g (φ^[j] z) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive (f := fun j ↦ g (φ^[j] z)) (Nat.zero_le N) hn_ge_N]
    have hhead_le : ∑ j ∈ Finset.range N, g (φ^[j] z) ≤ (N : ℝ) * M_bound := by
      calc ∑ j ∈ Finset.range N, g (φ^[j] z)
          ≤ ∑ _j ∈ Finset.range N, M_bound :=
            Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hM_gt _).le
        _ = (N : ℝ) * M_bound := by simp
    have htail_le : ∑ j ∈ Finset.Ico N n, g (φ^[j] z) ≤ ((n - N : ℕ) : ℝ) * (-δ) := by
      calc ∑ j ∈ Finset.Ico N n, g (φ^[j] z)
          ≤ ∑ _j ∈ Finset.Ico N n, (-δ) :=
            Finset.sum_le_sum fun j hj ↦ (htail j (Finset.mem_Ico.mp hj).1).le
        _ = ((n - N : ℕ) : ℝ) * (-δ) := by simp
    have hcast_sub : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub hn_ge_N
    rw [hcast_sub] at htail_le
    linarith
  -- Second inclusion: `(φ ^ n) '' Σ_n ⊆ U_q' ⊆ U_q`.
  have hzero_img_Uq' : (φ ^ n) '' zeroScalingSet hα (preservesCoorientation_pow hφ n) ⊆ U_q' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Diffeomorph.coe_pow]
    by_contra hnot_Uq'
    have hzero : ∑ j ∈ Finset.range n, g (φ^[j] z) = 0 := by
      rw [← scalingFactor_iterate hα hφ n z]
      exact (mem_zeroScalingSet_iff hα (preservesCoorientation_pow hφ n)).mp hz
    have hex_exit : ∃ j : ℕ, j < n ∧ φ^[j] z ∉ U_p' := by
      by_contra hall
      push Not at hall
      have hpos_sum : (n : ℝ) * δ < ∑ j ∈ Finset.range n, g (φ^[j] z) := by
        calc (n : ℝ) * δ = ∑ _j ∈ Finset.range n, δ := by simp
          _ < ∑ j ∈ Finset.range n, g (φ^[j] z) :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn_pos.ne')
              fun j hj ↦ (hall j (Finset.mem_range.mp hj)).2
      have hnd_pos : 0 < (n : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hn_pos) hδ_pos
      linarith
    classical
    let k : ℕ := Nat.find hex_exit
    have hk_spec : k < n ∧ φ^[k] z ∉ U_p' := Nat.find_spec hex_exit
    have hk_lt_n : k < n := hk_spec.1
    have hk_not_Up' : φ^[k] z ∉ U_p' := hk_spec.2
    have hbefore : ∀ j < k, φ^[j] z ∈ U_p' := by
      intro j hj
      by_contra hnot
      exact Nat.find_min hex_exit hj ⟨hj.trans hk_lt_n, hnot⟩
    have hsplit : ∑ j ∈ Finset.range n, g (φ^[j] z) =
        ∑ j ∈ Finset.range k, g (φ^[j] z) + ∑ j ∈ Finset.Ico k n, g (φ^[j] z) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive (f := fun j ↦ g (φ^[j] z)) (Nat.zero_le k) hk_lt_n.le]
    have hhead_ge : (k : ℝ) * δ ≤ ∑ j ∈ Finset.range k, g (φ^[j] z) := by
      calc (k : ℝ) * δ = ∑ _j ∈ Finset.range k, δ := by simp
        _ ≤ ∑ j ∈ Finset.range k, g (φ^[j] z) :=
          Finset.sum_le_sum fun j hj ↦ (hbefore j (Finset.mem_range.mp hj)).2.le
    have htail_gt : ((n - k : ℕ) : ℝ) * (-M_bound) < ∑ j ∈ Finset.Ico k n, g (φ^[j] z) := by
      calc ((n - k : ℕ) : ℝ) * (-M_bound) = ∑ _j ∈ Finset.Ico k n, (-M_bound) := by simp
        _ < ∑ j ∈ Finset.Ico k n, g (φ^[j] z) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.mpr hk_lt_n) fun j _ ↦
            (abs_lt.mp (hM_gt (φ^[j] z))).1
    have hcast_nk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_lt_n.le
    rw [hcast_nk] at htail_gt
    have hk_bound : ((k : ℝ) + (N : ℝ)) * (M_bound + δ) < (n : ℝ) * (M_bound + δ) := by
      nlinarith
    have hkN_lt_n : k + N < n := by
      have h1 : (k : ℝ) + (N : ℝ) < (n : ℝ) :=
        lt_of_mul_lt_mul_right hk_bound (by positivity)
      exact_mod_cast h1
    have hstep : φ^[n] z = φ^[n - k] (φ^[k] z) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk_lt_n.le]
    rw [hstep] at hnot_Uq'
    exact hnot_Uq' (hN (n - k) (by omega) hk_not_Up')
  exact ⟨hzero_sub_Up'.trans inter_subset_left, hzero_img_Uq'.trans hUq'_sub_Uq⟩

/-- The focal property is preserved under conjugation by any coorientation-preserving
contactomorphism `σ`: if `φ` is focal for `(p, q)`, then `σ ∘ φ ∘ σ⁻¹` is focal for
`(σ p, σ q)`. -/
theorem IsFocalContactomorphism.conj {hα : α.IsContactForm}
    {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) (hσ : σ.PreservesCoorientation α α) :
    IsFocalContactomorphism hα ((hσ.symm.trans hφ).trans hσ) (σ p) (σ q) where
  fix_source := by
    simp [hfoc.fix_source]
  fix_target := by
    simp [hfoc.fix_target]
  scalingFactor_source_pos := by
    rw [scalingFactor_conj hα hφ hσ, σ.symm_apply_apply, hfoc.fix_source]
    linarith [hfoc.scalingFactor_source_pos]
  scalingFactor_target_neg := by
    rw [scalingFactor_conj hα hφ hσ, σ.symm_apply_apply, hfoc.fix_target]
    linarith [hfoc.scalingFactor_target_neg]
  attracting_target V hV := by
    have hpre : σ ⁻¹' V ∈ 𝓝 q := σ.continuous.continuousAt.preimage_mem_nhds hV
    obtain ⟨U, hU_nhds, hUV, hU_inv⟩ := hfoc.attracting_target (σ ⁻¹' V) hpre
    refine ⟨σ.symm ⁻¹' U, ?_, ?_, ?_⟩
    · have hcont : ContinuousAt σ.symm (σ q) := σ.symm.continuous.continuousAt
      have hU_nhds' : U ∈ 𝓝 (σ.symm (σ q)) := by rwa [σ.symm_apply_apply]
      exact hcont.preimage_mem_nhds hU_nhds'
    · intro y hy
      have hyV : σ (σ.symm y) ∈ V := hUV hy
      simpa only [σ.apply_symm_apply] using hyV
    · intro y hy
      simp only [mem_preimage, Diffeomorph.coe_trans, Function.comp_apply, σ.symm_apply_apply]
      exact hU_inv hy
  tendsto_target z hz := by
    have hiter : ∀ n : ℕ, (((σ.symm.trans φ).trans σ)^[n] z) = σ (φ^[n] (σ.symm z)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
          simp
    have hne : σ.symm z ≠ p := by
      intro h
      apply hz
      simpa only [σ.apply_symm_apply] using congrArg σ h
    simpa only [Function.comp_def, hiter] using
      (σ.continuous.tendsto q).comp (hfoc.tendsto_target (σ.symm z) hne)

end FocalDefinition

section MetricConvergence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : TauCeti.SmoothForm I M ℝ 1} {φ : M ≃ₘ⟮I, I⟯ M}

private theorem sSup_dist_image_le_of_subset_ball {A : Set M} {x : M} {r : ℝ} (hr : 0 ≤ r)
    (hA : A ⊆ Metric.ball x r) :
    0 ≤ sSup ((fun z : M ↦ dist z x) '' A) ∧ sSup ((fun z : M ↦ dist z x) '' A) ≤ r := by
  refine ⟨?_, ?_⟩
  · rcases A.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    · have hbdd : BddAbove ((fun z : M ↦ dist z x) '' A) :=
        ⟨r, by rintro _ ⟨w, hw, rfl⟩; exact (Metric.mem_ball.mp (hA hw)).le⟩
      exact dist_nonneg.trans (le_csSup hbdd ⟨z, hz, rfl⟩)
  · refine Real.sSup_le ?_ hr
    rintro _ ⟨w, hw, rfl⟩
    exact (Metric.mem_ball.mp (hA hw)).le

/-- For a focal contactomorphism on a compact metric contact manifold, the supremum distances
from `Σ_n` to `p` and from `φ^n(Σ_n)` to `q` tend to `0`:
`lim_{n → ∞} (sup_{z ∈ Σ_n} dist(z, p) + sup_{w ∈ φ^n(Σ_n)} dist(w, q)) = 0`. -/
theorem IsFocalContactomorphism.tendsto_sSup_dist_zeroScalingSet [CompactSpace M]
    {hα : α.IsContactForm} {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) :
    Tendsto
      (fun n : ℕ ↦
        sSup ((fun z : M ↦ dist z p) '' zeroScalingSet hα (preservesCoorientation_pow hφ n)) +
        sSup ((fun z : M ↦ dist z q) ''
          ((φ ^ n) '' zeroScalingSet hα (preservesCoorientation_pow hφ n))))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hr : 0 < ε / 4 := by linarith
  have hev := hfoc.eventually_zeroScalingSet_subset Metric.isOpen_ball Metric.isOpen_ball
    (Metric.mem_ball_self hr) (Metric.mem_ball_self hr)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hsub_p, hsub_q⟩ := hN n hn
  obtain ⟨hp0, hpr⟩ := sSup_dist_image_le_of_subset_ball hr.le hsub_p
  obtain ⟨hq0, hqr⟩ := sSup_dist_image_le_of_subset_ball hr.le hsub_q
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg hp0 hq0)]
  linarith

/-- For a focal contactomorphism on a compact metric contact manifold, the infimum distances
from `p` to `Σ_n` and from `q` to `φ^n(Σ_n)` tend to `0`:
`lim_{n → ∞} (infDist(p, Σ_n) + infDist(q, φ^n(Σ_n))) = 0`. -/
theorem IsFocalContactomorphism.tendsto_infDist_zeroScalingSet [CompactSpace M]
    {hα : α.IsContactForm} {hφ : φ.PreservesCoorientation α α} {p q : M}
    (hfoc : IsFocalContactomorphism hα hφ p q) :
    Tendsto
      (fun n : ℕ ↦
        Metric.infDist p (zeroScalingSet hα (preservesCoorientation_pow hφ n)) +
        Metric.infDist q ((φ ^ n) '' zeroScalingSet hα (preservesCoorientation_pow hφ n)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hr : 0 < ε / 4 := by linarith
  have hev := hfoc.eventually_zeroScalingSet_subset Metric.isOpen_ball Metric.isOpen_ball
    (Metric.mem_ball_self hr) (Metric.mem_ball_self hr)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hsub_p, hsub_q⟩ := hN n hn
  have hle_of_sub : ∀ (x : M) (A : Set M), A ⊆ Metric.ball x (ε / 4) →
      Metric.infDist x A ≤ ε / 4 := by
    intro x A hA
    rcases A.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · rw [Metric.infDist_empty]; exact hr.le
    · exact (Metric.infDist_le_dist_of_mem hz).trans (by
        rw [dist_comm]
        exact (Metric.mem_ball.mp (hA hz)).le)
  have hp_le := hle_of_sub p _ hsub_p
  have hq_le := hle_of_sub q _ hsub_q
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)]
  linarith

end MetricConvergence

section SphereCorollary

/-- If `φ` is a coorientation-preserving contactomorphism of `(S^{2n-1}, α_{\mathrm{std}})` with
the focal property for `(p, q)`, and `q` does not lie on the Hopf circle (Reeb flow line) through
`p`, then all sufficiently high iterates `φ ^ k` have no translated points. -/
theorem IsFocalContactomorphism.eventually_no_isTranslatedPoint_stdSphere
    (n : ℕ) [Fact (1 ≤ n)]
    {φ : StdSphere n ≃ₘ⟮𝓡 (2 * n - 1), 𝓡 (2 * n - 1)⟯ StdSphere n}
    {hφ : φ.PreservesCoorientation (stdSphereContactForm n) (stdSphereContactForm n)}
    {p q : StdSphere n}
    (hfoc : IsFocalContactomorphism (isContactForm_stdSphereContactForm n) hφ p q)
    (hpq : ∀ t : ℝ, stdSphereReebFlow n t p ≠ q) :
    ∀ᶠ k : ℕ in atTop, ∀ z : StdSphere n,
      ¬ IsTranslatedPoint (isContactForm_stdSphereContactForm n)
          (preservesCoorientation_pow hφ k) z := by
  obtain ⟨U_p, U_q, hUp, hUq, hp_Up, hq_Uq, hdisj⟩ :=
    exists_disjoint_reebOrbit_open_nhds n hpq
  have hev := hfoc.eventually_zeroScalingSet_subset hUp hUq hp_Up hq_Uq
  refine hev.mono fun k hk z ↦ ?_
  refine no_isTranslatedPoint_of_disjoint_reebOrbit (isContactForm_stdSphereContactForm n)
    (preservesCoorientation_pow hφ k) hk.1 hk.2 (fun x hx y hy horb ↦ ?_) z
  obtain ⟨t, -, hflow⟩ := (onSameReebOrbit_def _ _ _).mp horb
  rw [flowOf_reebVectorField_stdSphereContactForm] at hflow
  exact hdisj x hx y hy t hflow

end SphereCorollary

end Papers.arxiv_2210_11002
