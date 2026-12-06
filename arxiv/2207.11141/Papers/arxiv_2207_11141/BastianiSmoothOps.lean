module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.BastianiCalculus
public import PaperLib.Analysis.Calculus.CompactSmoothMap.Diffeomorph
public import PaperLib.Geometry.Lie.FrechetManifold
public import Papers.arxiv_2207_11141.BoundaryPerturbation
public import Papers.arxiv_2207_11141.CubeChart
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.UniformFilterBasis

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Fréchet Structures and Bastiani Smooth Composition on `CompactSmoothMap`

This module equips `CompactContDiffMap m Ω F`, `boundaryVanishingSubmodule m Ω E`, and
`cubeStratifiedSubmodule m e` with canonical Fréchet uniform structures (`IsFrechetSpace ℝ`) and
proves Michal–Bastiani $C^\infty$ smoothness (`BastianiDiff.ContDiffOn ⊤`) of the composition
operator $(f, g) \mapsto f \circ (\mathrm{id}_\Omega + g)$ on open sets of $\Omega$-preserving
displacements (`compShiftTotal`).

## Main declarations

* `compactContDiffUniformSpace`, `completeSpace_compactContDiff`,
  `isFrechetSpace_compactContDiffMap`, `isFrechetSpace_boundaryVanishingSubmodule`,
  `isFrechetSpace_cubeStratifiedSubmodule`: canonical uniformity, completeness, and Fréchet space
  structures matching `CompactContDiffMap.topology` definitionally.
* `compactSmoothDerivCLM`, `compactSmoothEvalBilin`, `contDiff_compactSmoothEvalBilin`:
  continuous linear differentiation $f \mapsto Df$ and $C^\infty$ bilinear evaluation
  $(A, k) \mapsto (x \mapsto A(x)(k(x)))$.
* `compShift`, `compShiftTotal`, `continuousOn_compShiftTotal`,
  `contDiffOn_compShiftTotal`: continuity and Bastiani $C^\infty$ smoothness of composition
  $(f, g) \mapsto f \circ (\mathrm{id}_\Omega + g)$.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`, Section 3.1 lines 432–449 and Section 3.2 lines 551–563).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function LocallyConvex MeasureTheory Real Set Topology UniformSpace
open scoped ContDiff Interval Manifold NNReal Uniformity

namespace Papers.arxiv_2207_11141

universe u

/-! ### 1. Fréchet Uniformity and Completeness on `CompactContDiffMap` -/

section FrechetSpaceStructure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical `UniformSpace` on `CompactContDiffMap m Ω F` induced by `derivSeminormFamily`,
whose underlying topology is definitionally `CompactContDiffMap.topology hΩ hΩu`. -/
@[expose, instance_reducible]
def compactContDiffUniformSpace {m : ℕ∞} {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) : UniformSpace (CompactContDiffMap m Ω F) :=
  ((CompactContDiffMap.derivSeminormFamily (m := m) (F := F) hΩ hΩu).moduleFilterBasis
    |>.toAddGroupFilterBasis).uniformSpace

theorem compactContDiffUniformSpace_toTopologicalSpace {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    (compactContDiffUniformSpace (m := m) (F := F) hΩ hΩu).toTopologicalSpace =
      CompactContDiffMap.topology hΩ hΩu :=
  rfl

theorem isUniformAddGroup_compactContDiff {m : ℕ∞} {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) :
    @IsUniformAddGroup (CompactContDiffMap m Ω F)
      (compactContDiffUniformSpace hΩ hΩu) _ :=
  (CompactContDiffMap.derivSeminormFamily (m := m) (F := F) hΩ hΩu).moduleFilterBasis
    |>.toAddGroupFilterBasis.isUniformAddGroup

theorem firstCountable_compactContDiff {m : ℕ∞} {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) :
    @FirstCountableTopology (CompactContDiffMap m Ω F)
      (CompactContDiffMap.topology hΩ hΩu) := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := CompactContDiffMap.topology hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := m) (F := F) hΩ hΩu
  exact (CompactContDiffMap.withSeminorms_derivSeminormFamily hΩ hΩu).firstCountableTopology

private theorem cauchySeq_derivNorm_of_cauchySeq {m : ℕ∞} {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) {u : ℕ → CompactContDiffMap m Ω F}
    (hu : @CauchySeq (CompactContDiffMap m Ω F) ℕ
      (compactContDiffUniformSpace hΩ hΩu) _ u)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      CompactContDiffMap.derivNorm k (u i - u j) < ε := by
  let _ : UniformSpace (CompactContDiffMap m Ω F) := compactContDiffUniformSpace hΩ hΩu
  have _ : IsUniformAddGroup (CompactContDiffMap m Ω F) :=
    isUniformAddGroup_compactContDiff hΩ hΩu
  intro ε hε
  have hU : {f : CompactContDiffMap m Ω F | CompactContDiffMap.derivNorm k f < ε} ∈
      𝓝 (0 : CompactContDiffMap m Ω F) :=
    (isOpen_Iio.preimage (CompactContDiffMap.continuous_derivNorm hΩ hΩu hkm)).mem_nhds
      (show CompactContDiffMap.derivNorm k (0 : CompactContDiffMap m Ω F) < ε by simpa using hε)
  have hV : {p : CompactContDiffMap m Ω F × CompactContDiffMap m Ω F |
      CompactContDiffMap.derivNorm k (p.2 - p.1) < ε} ∈ 𝓤 (CompactContDiffMap m Ω F) := by
    rw [uniformity_eq_comap_nhds_zero]; exact Filter.preimage_mem_comap hU
  obtain ⟨N, hN⟩ := cauchySeq_iff.mp hu _ hV
  exact ⟨N, fun i hi j hj ↦ hN j hj i hi⟩

private theorem hasFDerivWithinAt_of_uniform_limit {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Ω : Set G} (hΩv : Convex ℝ Ω) {g : ℕ → G → H} {g₀ : G → H}
    {g' : ℕ → G → G →L[ℝ] H} {g₀' : G → G →L[ℝ] H}
    (hlim : ∀ x ∈ Ω, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x)))
    (hd : ∀ n x, x ∈ Ω → HasFDerivWithinAt (g n) (g' n x) Ω x)
    (hunif : ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Ω, ‖g' n x - g₀' x‖ ≤ ε)
    (hcont : ContinuousOn g₀' Ω) {x₀ : G} (hx₀ : x₀ ∈ Ω) :
    HasFDerivWithinAt g₀ (g₀' x₀) Ω x₀ := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδ'⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont x₀ hx₀) (c / 2) (half_pos hc)
  obtain ⟨N, hN⟩ := hunif (c / 2) (half_pos hc)
  refine mem_nhdsWithin.mpr
    ⟨Metric.ball x₀ δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
  rintro y ⟨hy_ball, hyΩ⟩
  have hconv : Convex ℝ (Ω ∩ Metric.ball x₀ δ) := hΩv.inter (convex_ball x₀ δ)
  have hx_mem : x₀ ∈ Ω ∩ Metric.ball x₀ δ := ⟨hx₀, Metric.mem_ball_self hδ⟩
  have hy_mem : y ∈ Ω ∩ Metric.ball x₀ δ := ⟨hyΩ, hy_ball⟩
  have hbound : ∀ n ≥ N,
      ‖(g n y - g n x₀) - g₀' x₀ (y - x₀)‖ ≤ c * ‖y - x₀‖ := by
    intro n hn
    have hdiff : ∀ z ∈ Ω ∩ Metric.ball x₀ δ,
        HasFDerivWithinAt (fun w ↦ g n w - g₀' x₀ w) (g' n z - g₀' x₀)
          (Ω ∩ Metric.ball x₀ δ) z :=
      fun z hz ↦ ((hd n z hz.1).mono inter_subset_left).sub
        ((g₀' x₀).hasFDerivAt.hasFDerivWithinAt)
    have hnorm : ∀ z ∈ Ω ∩ Metric.ball x₀ δ, ‖g' n z - g₀' x₀‖ ≤ c := by
      intro z hz
      have h1 : ‖g' n z - g₀' z‖ ≤ c / 2 := hN n hn z hz.1
      have h2 : ‖g₀' z - g₀' x₀‖ ≤ c / 2 := by
        rw [← dist_eq_norm]
        exact (hδ' hz.1 (by simpa [dist_eq_norm] using hz.2)).le
      simpa [add_halves] using
        (norm_sub_le_norm_sub_add_norm_sub (g' n z) (g₀' z) (g₀' x₀)).trans (add_le_add h1 h2)
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hnorm hx_mem hy_mem
    simpa [sub_sub_sub_comm, map_sub] using hmvt
  have htend : Tendsto (fun n ↦ ‖(g n y - g n x₀) - g₀' x₀ (y - x₀)‖) atTop
      (𝓝 ‖g₀ y - g₀ x₀ - g₀' x₀ (y - x₀)‖) :=
    (((hlim y hyΩ).sub (hlim x₀ hx₀)).sub_const (g₀' x₀ (y - x₀))).norm
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, hbound⟩)

private theorem compactContDiff_iteratedFDerivWithin_sub_apply {m : ℕ∞} {Ω : Set E}
    (hΩu : UniqueDiffOn ℝ Ω) {k : ℕ} (hkm : (k : ℕ∞) ≤ m)
    (f g : CompactContDiffMap m Ω F) {x : E} (hx : x ∈ Ω) :
    iteratedFDerivWithin ℝ k (f - g).extend Ω x =
      iteratedFDerivWithin ℝ k f.extend Ω x - iteratedFDerivWithin ℝ k g.extend Ω x := by
  have hkm' : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hkm
  have hf := (f.contDiffOn_extend.of_le hkm').contDiffWithinAt hx
  have hg := (g.contDiffOn_extend.of_le hkm').contDiffWithinAt hx
  have heq : EqOn (f - g).extend (fun y ↦ f.extend y - g.extend y) Ω := fun y hy ↦ by
    simp [CompactContDiffMap.extend_apply_of_mem _ hy]
  rw [iteratedFDerivWithin_congr heq hx k]
  exact iteratedFDerivWithin_sub_apply hf hg hΩu hx

theorem completeSpace_compactContDiff [CompleteSpace F] {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) :
    @CompleteSpace (CompactContDiffMap m Ω F)
      (compactContDiffUniformSpace hΩ (uniqueDiffOn_convex hΩv hΩi)) := by
  classical
  let hΩu : UniqueDiffOn ℝ Ω := uniqueDiffOn_convex hΩv hΩi
  let _ : UniformSpace (CompactContDiffMap m Ω F) := compactContDiffUniformSpace hΩ hΩu
  have _ : IsUniformAddGroup (CompactContDiffMap m Ω F) :=
    isUniformAddGroup_compactContDiff hΩ hΩu
  have _ : FirstCountableTopology (CompactContDiffMap m Ω F) :=
    firstCountable_compactContDiff hΩ hΩu
  have _ : (𝓤 (CompactContDiffMap m Ω F)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]; infer_instance
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hD_cauchy : ∀ (k : ℕ), (k : ℕ∞) ≤ m → ∀ x ∈ Ω,
      CauchySeq (fun n ↦ iteratedFDerivWithin ℝ k (u n).extend Ω x) := by
    intro k hkm x hx
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := cauchySeq_derivNorm_of_cauchySeq hΩ hΩu hu hkm ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm, ← compactContDiff_iteratedFDerivWithin_sub_apply hΩu hkm (u i) (u j) hx]
    exact (CompactContDiffMap.norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hkm
      (u i - u j) hx).trans_lt (hN i hi j hj)
  let L : E → FormalMultilinearSeries ℝ E F := fun x k ↦
    if _ : (k : ℕ∞) ≤ m ∧ x ∈ Ω then
      limUnder atTop (fun n ↦ iteratedFDerivWithin ℝ k (u n).extend Ω x)
    else 0
  have hL_tend' : ∀ k : ℕ, (k : ℕ∞) ≤ m → ∀ x ∈ Ω,
      Tendsto (fun n ↦ iteratedFDerivWithin ℝ k (u n).extend Ω x) atTop (𝓝 (L x k)) := by
    intro k hkm x hx
    have hL_eq : L x k =
        limUnder atTop (fun n ↦ iteratedFDerivWithin ℝ k (u n).extend Ω x) := by
      simp [L, hkm, hx]
    rw [hL_eq]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hD_cauchy k hkm x hx))
  have hL_unif : ∀ k : ℕ, (k : ℕ∞) ≤ m → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Ω,
        ‖iteratedFDerivWithin ℝ k (u n).extend Ω x - L x k‖ ≤ ε := by
    intro k hkm ε hε
    obtain ⟨N, hN⟩ := cauchySeq_derivNorm_of_cauchySeq hΩ hΩu hu hkm ε hε
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    have ht : Tendsto (fun j ↦ ‖iteratedFDerivWithin ℝ k (u n).extend Ω x -
        iteratedFDerivWithin ℝ k (u j).extend Ω x‖) atTop
        (𝓝 ‖iteratedFDerivWithin ℝ k (u n).extend Ω x - L x k‖) :=
      ((tendsto_const_nhds.sub (hL_tend' k hkm x hx))).norm
    refine le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩)
    rw [← compactContDiff_iteratedFDerivWithin_sub_apply hΩu hkm (u n) (u j) hx]
    exact (CompactContDiffMap.norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hkm
      (u n - u j) hx).trans (hN n hn j hj).le
  have hL_cont : ∀ k : ℕ, (k : ℕ∞) ≤ m → ContinuousOn (fun x ↦ L x k) Ω := by
    intro k hkm
    have hunif : TendstoUniformlyOn (fun n x ↦ iteratedFDerivWithin ℝ k (u n).extend Ω x)
        (fun x ↦ L x k) atTop Ω := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨N, hN⟩ := hL_unif k hkm (ε / 2) (half_pos hε)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
      rw [dist_comm, dist_eq_norm]; exact (hN n hn x hx).trans_lt (half_lt_self hε)
    refine hunif.continuousOn (Filter.Eventually.of_forall fun n ↦ ?_).frequently
    exact (u n).contDiffOn_extend.continuousOn_iteratedFDerivWithin (mod_cast hkm) hΩu
  have hL_deriv : ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ m → ∀ x ∈ Ω,
      HasFDerivWithinAt (fun y ↦ L y k) (L x k.succ).curryLeft Ω x := by
    intro k hk1m x hx
    have hkm : (k : ℕ∞) ≤ m := le_trans (by exact_mod_cast Nat.le_succ k) hk1m
    have hd_n : ∀ n y, y ∈ Ω →
        HasFDerivWithinAt (fun z ↦ iteratedFDerivWithin ℝ k (u n).extend Ω z)
          ((iteratedFDerivWithin ℝ k.succ (u n).extend Ω y).curryLeft) Ω y := fun n y hy ↦ by
      have hk1m' : (((k + 1 : ℕ) : ℕ∞) : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hk1m
      exact (((u n).contDiffOn_extend.of_le hk1m').ftaylorSeriesWithin hΩu).fderivWithin k
        (by exact_mod_cast Nat.lt_succ_self k) y hy
    have hunif' : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ Ω,
        ‖(iteratedFDerivWithin ℝ k.succ (u n).extend Ω y).curryLeft -
          (L y k.succ).curryLeft‖ ≤ ε := by
      intro ε hε; obtain ⟨N, hN⟩ := hL_unif k.succ hk1m ε hε
      refine ⟨N, fun n hn y hy ↦ ?_⟩
      have hle : ‖(iteratedFDerivWithin ℝ k.succ (u n).extend Ω y -
          L y k.succ).curryLeft‖ ≤ ε := by
        rw [ContinuousMultilinearMap.curryLeft_norm]; exact hN n hn y hy
      exact hle
    have hcont' : ContinuousOn (fun y ↦ (L y k.succ).curryLeft) Ω :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F).continuous
        |>.comp_continuousOn (hL_cont k.succ hk1m)
    exact hasFDerivWithinAt_of_uniform_limit hΩv (hL_tend' k hkm) hd_n hunif' hcont' hx
  let g₀ : E → F := fun x ↦ (L x 0).curry0
  have htaylor : ∀ n : ℕ, (n : ℕ∞) ≤ m → HasFTaylorSeriesUpToOn n g₀ L Ω := by
    intro n hnm
    refine ⟨fun x _ ↦ rfl, fun k hk x hx ↦ ?_, fun k hk ↦ hL_cont k ?_⟩
    · exact hL_deriv k
        (le_trans (by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hk)) hnm) x hx
    · exact le_trans (by exact_mod_cast hk) hnm
  have hg₀_cd : ContDiffOn ℝ (m : ℕ∞ω) g₀ Ω := by
    rw [contDiffOn_iff_forall_nat_le]
    exact fun n hnm ↦ (htaylor n (by exact_mod_cast hnm)).contDiffOn
  let u₀ : CompactContDiffMap m Ω F := CompactContDiffMap.ofContDiffOn g₀ hg₀_cd
  refine ⟨u₀, ?_⟩
  rw [(CompactContDiffMap.withSeminorms_derivSeminormFamily (m := m) (F := F) hΩ hΩu
    ).tendsto_nhds_atTop]
  intro ⟨k, hkm⟩ ε hε
  obtain ⟨N, hN⟩ := hL_unif k hkm (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [CompactContDiffMap.derivSeminormFamily_apply, CompactContDiffMap.derivSeminorm_apply]
  refine (CompactContDiffMap.derivNorm_le_of_forall_le (u n - u₀) (half_pos hε).le
    fun x hx ↦ ?_).trans_lt (half_lt_self hε)
  rw [compactContDiff_iteratedFDerivWithin_sub_apply hΩu hkm (u n) u₀ hx]
  have hu₀_eq : iteratedFDerivWithin ℝ k u₀.extend Ω x = L x k := by
    have heq_u₀ : EqOn u₀.extend g₀ Ω :=
      CompactContDiffMap.extend_ofContDiffOn_eqOn g₀ hg₀_cd
    rw [iteratedFDerivWithin_congr heq_u₀ hx k]
    exact ((htaylor k hkm).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hΩu hx).symm
  rw [hu₀_eq]; exact hN n hn x hx

theorem isFrechetSpace_compactContDiffMap [CompleteSpace F] {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) :
    let hΩu := uniqueDiffOn_convex hΩv hΩi
    @IsFrechetSpace ℝ (CompactContDiffMap m Ω F) _ _ _
      (compactContDiffUniformSpace hΩ hΩu) := by
  intro hΩu
  let _ : UniformSpace (CompactContDiffMap m Ω F) := compactContDiffUniformSpace hΩ hΩu
  have _ : IsUniformAddGroup (CompactContDiffMap m Ω F) :=
    isUniformAddGroup_compactContDiff hΩ hΩu
  have _ : T2Space (CompactContDiffMap m Ω F) := CompactContDiffMap.t2Space hΩ hΩu
  have _ : CompleteSpace (CompactContDiffMap m Ω F) := completeSpace_compactContDiff hΩ hΩv hΩi
  exact IsFrechetSpace.of_withSeminorms
    (CompactContDiffMap.withSeminorms_derivSeminormFamily hΩ hΩu)

theorem isFrechetSpace_boundaryVanishingSubmodule [CompleteSpace E] {m : ℕ∞} {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) :
    let hΩu := uniqueDiffOn_convex hΩv hΩi
    let _ : UniformSpace (CompactContDiffMap m Ω E) := compactContDiffUniformSpace hΩ hΩu
    IsFrechetSpace ℝ (CompactContDiffMap.boundaryVanishingSubmodule m Ω E) := by
  intro hΩu _
  have _ : IsFrechetSpace ℝ (CompactContDiffMap m Ω E) :=
    isFrechetSpace_compactContDiffMap hΩ hΩv hΩi
  exact IsFrechetSpace.submodule_of_isClosed
    (CompactContDiffMap.isClosed_boundaryVanishingSubmodule hΩ hΩu)

theorem isFrechetSpace_cubeStratifiedSubmodule {m : ℕ∞} {d : ℕ}
    (e : E ≃L[ℝ] (Fin d → ℝ)) :
    let _ : UniformSpace (CompactContDiffMap m (cubeSet e) E) :=
      compactContDiffUniformSpace (isCompact_cubeSet e) (uniqueDiffOn_cubeSet e)
    IsFrechetSpace ℝ (cubeStratifiedSubmodule m e) := by
  intro _
  have _ := completeSpace_of_equiv_fin e
  have _ : IsFrechetSpace ℝ (CompactContDiffMap m (cubeSet e) E) :=
    isFrechetSpace_compactContDiffMap (isCompact_cubeSet e) (convex_cubeSet e)
      (interior_cubeSet_nonempty e)
  exact IsFrechetSpace.submodule_of_isClosed (isClosed_cubeStratifiedSubmodule m e)

end FrechetSpaceStructure

/-! ### 2. Smooth Linear/Bilinear Operators and Joint Evaluation Convergence -/

section SmoothHelpers

/-- Convergence in `CompactSmoothMap Ω F` is equivalent to convergence of all `derivNorm k`. -/
theorem tendsto_compactSmoothMap_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : Type*} {l : Filter α} {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {u : α → CompactSmoothMap Ω F} {u₀ : CompactSmoothMap Ω F} :
    Tendsto u l (@nhds _ (CompactContDiffMap.topology hΩ hΩu) u₀) ↔
      ∀ (k : ℕ) (ε : ℝ), 0 < ε →
        ∀ᶠ a in l, CompactContDiffMap.derivNorm k (u a - u₀) < ε := by
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  have hws := CompactContDiffMap.withSeminorms_derivSeminormFamily (m := ⊤) (F := F) hΩ hΩu
  rw [hws.tendsto_nhds u u₀]
  refine ⟨fun h k ε hε ↦ by
    simpa [CompactContDiffMap.derivSeminormFamily_apply, CompactContDiffMap.derivSeminorm_apply]
      using h ⟨k, le_top⟩ ε hε, fun h ⟨k, _⟩ ε hε ↦ by
    simpa [CompactContDiffMap.derivSeminormFamily_apply, CompactContDiffMap.derivSeminorm_apply]
      using h k ε hε⟩

private theorem tendsto_iteratedFDerivWithin_eval_gen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (k : ℕ)
    (f₀ : CompactSmoothMap Ω F) (x₀ : Ω) :
    Tendsto (fun p : CompactSmoothMap Ω F × Ω ↦ iteratedFDerivWithin ℝ k p.1.extend Ω p.2.1)
      (@nhds _ (@instTopologicalSpaceProd _ _ (CompactContDiffMap.topology hΩ hΩu) _)
        (f₀, x₀))
      (𝓝 (iteratedFDerivWithin ℝ k f₀.extend Ω x₀.1)) := by
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  rw [Metric.tendsto_nhds]; intro ε hε
  have hcont₀ : Continuous (fun x : Ω ↦ iteratedFDerivWithin ℝ k f₀.extend Ω x.1) :=
    (f₀.contDiffOn_extend.continuousOn_iteratedFDerivWithin (by simp) hΩu).comp_continuous
      continuous_subtype_val fun x ↦ x.2
  have hx_ev : ∀ᶠ x in 𝓝 x₀,
      dist (iteratedFDerivWithin ℝ k f₀.extend Ω x.1)
        (iteratedFDerivWithin ℝ k f₀.extend Ω x₀.1) < ε / 2 :=
    (Metric.tendsto_nhds.mp (hcont₀.tendsto x₀)) (ε / 2) (half_pos hε)
  have hf_ev : ∀ᶠ f in 𝓝 f₀, CompactContDiffMap.derivNorm k (f - f₀) < ε / 2 :=
    (tendsto_compactSmoothMap_iff hΩ hΩu).mp tendsto_id k (ε / 2) (half_pos hε)
  rw [nhds_prod_eq]
  filter_upwards [hf_ev.prod_mk hx_ev] with ⟨f, x⟩ ⟨hf, hx⟩
  have hdiff : iteratedFDerivWithin ℝ k f.extend Ω x.1 -
      iteratedFDerivWithin ℝ k f₀.extend Ω x.1 =
      iteratedFDerivWithin ℝ k (f - f₀).extend Ω x.1 :=
    (compactContDiff_iteratedFDerivWithin_sub_apply hΩu le_top f f₀ x.2).symm
  have h1 : dist (iteratedFDerivWithin ℝ k f.extend Ω x.1)
      (iteratedFDerivWithin ℝ k f₀.extend Ω x.1) < ε / 2 := by
    rw [dist_eq_norm, hdiff]
    exact (CompactContDiffMap.norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu le_top
      (f - f₀) x.2).trans_lt hf
  calc dist (iteratedFDerivWithin ℝ k f.extend Ω x.1)
        (iteratedFDerivWithin ℝ k f₀.extend Ω x₀.1)
      ≤ dist (iteratedFDerivWithin ℝ k f.extend Ω x.1)
          (iteratedFDerivWithin ℝ k f₀.extend Ω x.1) +
        dist (iteratedFDerivWithin ℝ k f₀.extend Ω x.1)
          (iteratedFDerivWithin ℝ k f₀.extend Ω x₀.1) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 hx
    _ = ε := add_halves ε

private theorem continuous_eval_joint {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @Continuous (CompactSmoothMap Ω F × Ω) F
      (@instTopologicalSpaceProd _ _ (CompactContDiffMap.topology hΩ hΩu) _) _
      (fun p ↦ p.1 p.2) := by
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  rw [continuous_iff_continuousAt]; intro ⟨f₀, x₀⟩
  have hcur := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto
    (iteratedFDerivWithin ℝ 0 f₀.extend Ω x₀.1)).comp
    (tendsto_iteratedFDerivWithin_eval_gen hΩ hΩu 0 f₀ x₀)
  have hlim_eq : (continuousMultilinearCurryFin0 ℝ E F)
      (iteratedFDerivWithin ℝ 0 f₀.extend Ω x₀.1) = f₀ x₀ := by simp
  rw [hlim_eq] at hcur
  exact hcur.congr fun (p : CompactSmoothMap Ω F × Ω) ↦ by simp

private theorem tendsto_derivNorm_of_joint_tendsto_gen {E F α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter α} {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (k : ℕ)
    {u : α → CompactSmoothMap Ω F} {u₀ : CompactSmoothMap Ω F}
    (hjoint : ∀ x₀ : Ω,
      Tendsto (fun p : α × Ω ↦ iteratedFDerivWithin ℝ k (u p.1).extend Ω p.2.1)
        (l ×ˢ 𝓝 x₀) (𝓝 (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.1))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, CompactContDiffMap.derivNorm k (u a - u₀) < ε := by
  intro ε hε
  have hcont₀ : Continuous (fun x : Ω ↦ iteratedFDerivWithin ℝ k u₀.extend Ω x.1) :=
    (u₀.contDiffOn_extend.continuousOn_iteratedFDerivWithin (by simp) hΩu).comp_continuous
      continuous_subtype_val fun x ↦ x.2
  have hball_pt : ∀ x₀ : Ω, ∀ᶠ p : α × Ω in l ×ˢ 𝓝 x₀,
      ‖iteratedFDerivWithin ℝ k (u p.1 - u₀).extend Ω p.2.1‖ < ε / 2 := by
    intro x₀
    have h1 := (Metric.tendsto_nhds.mp (hjoint x₀)) (ε / 4) (by linarith)
    have h2' : ∀ᶠ p : α × Ω in l ×ˢ 𝓝 x₀,
        dist (iteratedFDerivWithin ℝ k u₀.extend Ω p.2.1)
          (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.1) < ε / 4 :=
      Filter.tendsto_snd.eventually
        ((Metric.tendsto_nhds.mp (hcont₀.tendsto x₀)) (ε / 4) (by linarith))
    filter_upwards [h1, h2'] with ⟨a, x⟩ ha hx
    rw [compactContDiff_iteratedFDerivWithin_sub_apply hΩu le_top (u a) u₀ x.2, ← dist_eq_norm]
    calc dist (iteratedFDerivWithin ℝ k (u a).extend Ω x.1)
          (iteratedFDerivWithin ℝ k u₀.extend Ω x.1)
        ≤ dist (iteratedFDerivWithin ℝ k (u a).extend Ω x.1)
            (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.1) +
          dist (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.1)
            (iteratedFDerivWithin ℝ k u₀.extend Ω x.1) := dist_triangle _ _ _
      _ < ε / 4 + ε / 4 := by
            rw [dist_comm (iteratedFDerivWithin ℝ k u₀.extend Ω x₀.1)]; linarith
      _ = ε / 2 := by ring
  have _ : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  have huniv : ∀ᶠ a in l, ∀ x ∈ (Set.univ : Set Ω),
      ‖iteratedFDerivWithin ℝ k (u a - u₀).extend Ω x.1‖ < ε / 2 := by
    have hex : ∀ x₀ : Ω, ∃ U ∈ l, ∃ V ∈ 𝓝 x₀, ∀ a ∈ U, ∀ x ∈ V,
        ‖iteratedFDerivWithin ℝ k (u a - u₀).extend Ω x.1‖ < ε / 2 :=
      fun x₀ ↦ Filter.eventually_prod_iff.mp (hball_pt x₀) |> fun ⟨p, hp, q, hq, hpq⟩ ↦
        ⟨{a | p a}, hp, {x | q x}, hq, fun a ha x hx ↦ hpq ha hx⟩
    choose U hU V hV hUV using hex
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x₀ ↦ interior (V x₀))
      (fun _ ↦ isOpen_interior) fun x _ ↦
        Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hV x)⟩
    have hUt : (⋂ x₀ ∈ t, U x₀) ∈ l :=
      (Filter.biInter_finset_mem t).mpr fun x₀ _ ↦ hU x₀
    filter_upwards [hUt] with a ha x hx
    obtain ⟨x₀, hx₀t, hxV⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact hUV x₀ a (Set.mem_iInter₂.mp ha x₀ hx₀t) x (interior_subset hxV)
  filter_upwards [huniv] with a ha
  have hle : CompactContDiffMap.derivNorm k (u a - u₀) ≤ ε / 2 :=
    CompactContDiffMap.derivNorm_le_of_forall_le (u a - u₀) (by linarith) fun x hx ↦
      le_of_lt (ha ⟨x, hx⟩ (Set.mem_univ _))
  linarith

private def bilinearDerivCLM' {E₁ F₁ G₁ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [AddCommGroup G₁] [Module ℝ G₁] [TopologicalSpace G₁] [IsTopologicalAddGroup G₁]
    (B : E₁ →ₗ[ℝ] F₁ →ₗ[ℝ] G₁)
    (hB : Continuous (fun p : E₁ × F₁ ↦ B p.1 p.2)) (p : E₁ × F₁) :
    E₁ × F₁ →L[ℝ] G₁ where
  toLinearMap :=
    ((B.flip p.2).comp (LinearMap.fst ℝ E₁ F₁)) + ((B p.1).comp (LinearMap.snd ℝ E₁ F₁))
  cont :=
    (hB.comp (continuous_fst.prodMk continuous_const)).add
      (hB.comp (continuous_const.prodMk continuous_snd))

private theorem hasDirectionalDerivAt_continuous_bilinear' {E₁ F₁ G₁ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [AddCommGroup G₁] [Module ℝ G₁] [TopologicalSpace G₁] [IsTopologicalAddGroup G₁]
    [ContinuousSMul ℝ G₁] (B : E₁ →ₗ[ℝ] F₁ →ₗ[ℝ] G₁)
    (hB : Continuous (fun p : E₁ × F₁ ↦ B p.1 p.2)) (p : E₁ × F₁) :
    BastianiDiff.HasDirectionalDerivAt (fun q : E₁ × F₁ ↦ B q.1 q.2)
      (bilinearDerivCLM' B hB p) p := by
  rw [BastianiDiff.hasDirectionalDerivAt_iff_tendsto]; intro v
  have hrew : (fun t : ℝ ↦
      t⁻¹ • (B (p.1 + t • v.1) (p.2 + t • v.2) - B p.1 p.2)) =ᶠ[𝓝[≠] 0]
        (fun t : ℝ ↦ (B v.1 p.2 + B p.1 v.2) + t • B v.1 v.2) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hexp : B (p.1 + t • v.1) (p.2 + t • v.2) - B p.1 p.2 =
        t • (B v.1 p.2 + B p.1 v.2) + (t * t) • B v.1 v.2 := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add, smul_smul]
      abel
    rw [hexp, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul, ← mul_assoc,
      inv_mul_cancel₀ ht, one_mul]
  refine Filter.Tendsto.congr' hrew.symm ?_
  have h0 : B v.1 p.2 + B p.1 v.2 + (0 : ℝ) • B v.1 v.2 = bilinearDerivCLM' B hB p v := by
    rw [zero_smul, add_zero]; rfl
  rw [← h0]
  exact tendsto_const_nhds.add
    ((tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).smul tendsto_const_nhds)

private theorem contDiffOnNat_of_continuous_bilinear' {E₁ F₁ G₁ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [IsTopologicalAddGroup F₁] [ContinuousSMul ℝ F₁] [AddCommGroup G₁] [Module ℝ G₁]
    [TopologicalSpace G₁] [IsTopologicalAddGroup G₁] [ContinuousSMul ℝ G₁]
    (B : E₁ →ₗ[ℝ] F₁ →ₗ[ℝ] G₁)
    (hB : Continuous (fun p : E₁ × F₁ ↦ B p.1 p.2)) :
    ∀ m : ℕ, BastianiDiff.ContDiffOnNat m (fun p : E₁ × F₁ ↦ B p.1 p.2) Set.univ
  | 0 => by rw [BastianiDiff.contDiffOnNat_zero]; exact hB.continuousOn
  | m + 1 => by
    rw [BastianiDiff.contDiffOnNat_succ]
    refine ⟨hB.continuousOn, bilinearDerivCLM' B hB,
      fun p _ ↦ hasDirectionalDerivAt_continuous_bilinear' B hB p, ?_⟩
    let L₁ : ((E₁ × F₁) × (E₁ × F₁)) →L[ℝ] E₁ × F₁ :=
      { toLinearMap :=
          ((LinearMap.fst ℝ E₁ F₁).comp
            (LinearMap.snd ℝ (E₁ × F₁) (E₁ × F₁))).prod
            ((LinearMap.snd ℝ E₁ F₁).comp (LinearMap.fst ℝ (E₁ × F₁) (E₁ × F₁)))
        cont := (continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst) }
    let L₂ : ((E₁ × F₁) × (E₁ × F₁)) →L[ℝ] E₁ × F₁ :=
      { toLinearMap :=
          ((LinearMap.fst ℝ E₁ F₁).comp
            (LinearMap.fst ℝ (E₁ × F₁) (E₁ × F₁))).prod
            ((LinearMap.snd ℝ E₁ F₁).comp (LinearMap.snd ℝ (E₁ × F₁) (E₁ × F₁)))
        cont := (continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd) }
    have hm : BastianiDiff.ContDiffOn m (fun p : E₁ × F₁ ↦ B p.1 p.2) Set.univ :=
      BastianiDiff.contDiffOn_nat_iff.mpr (contDiffOnNat_of_continuous_bilinear' B hB m)
    have h₁ :
        BastianiDiff.ContDiffOn m (fun q : (E₁ × F₁) × (E₁ × F₁) ↦ B q.2.1 q.1.2)
          (Set.univ ×ˢ Set.univ) := hm.comp_clm L₁ (mapsTo_univ _ _)
    have h₂ :
        BastianiDiff.ContDiffOn m (fun q : (E₁ × F₁) × (E₁ × F₁) ↦ B q.1.1 q.2.2)
          (Set.univ ×ˢ Set.univ) := hm.comp_clm L₂ (mapsTo_univ _ _)
    exact BastianiDiff.contDiffOn_nat_iff.mp (h₁.add h₂)

private theorem bastiani_contDiff_of_continuous_bilinear {E₁ F₁ G₁ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [IsTopologicalAddGroup F₁] [ContinuousSMul ℝ F₁] [AddCommGroup G₁] [Module ℝ G₁]
    [TopologicalSpace G₁] [IsTopologicalAddGroup G₁] [ContinuousSMul ℝ G₁]
    (B : E₁ →ₗ[ℝ] F₁ →ₗ[ℝ] G₁) (hB : Continuous (fun p : E₁ × F₁ ↦ B p.1 p.2)) :
    BastianiDiff.ContDiff ⊤ (fun p : E₁ × F₁ ↦ B p.1 p.2) := by
  rw [BastianiDiff.contDiff_iff]; exact fun m _ ↦ contDiffOnNat_of_continuous_bilinear' B hB m

section DerivAndEval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compactSmoothDeriv_add {Ω : Set E} (hΩu : UniqueDiffOn ℝ Ω)
    (f g : CompactSmoothMap Ω F) :
    (CompactContDiffMap.ofContDiffOn (m := ⊤) (fderivWithin ℝ (f + g).extend Ω)
        ((f + g).contDiffOn_extend.fderivWithin hΩu (by simp)) :
        CompactSmoothMap Ω (E →L[ℝ] F)) =
      CompactContDiffMap.ofContDiffOn (m := ⊤) (fderivWithin ℝ f.extend Ω)
          (f.contDiffOn_extend.fderivWithin hΩu (by simp)) +
        CompactContDiffMap.ofContDiffOn (m := ⊤) (fderivWithin ℝ g.extend Ω)
          (g.contDiffOn_extend.fderivWithin hΩu (by simp)) := by
  ext x; simp only [CompactContDiffMap.ofContDiffOn_apply, add_apply]
  have heq : EqOn (f + g).extend (f.extend + g.extend) Ω := fun y hy ↦ by
    simp [CompactContDiffMap.extend_apply_of_mem _ hy]
  rw [fderivWithin_congr heq (heq x.2), fderivWithin_add (hΩu x.1 x.2)
    (f.contDiffOn_extend.differentiableOn (by simp) x.1 x.2)
    (g.contDiffOn_extend.differentiableOn (by simp) x.1 x.2)]; rfl

theorem compactSmoothDeriv_smul {Ω : Set E} (hΩu : UniqueDiffOn ℝ Ω)
    (c : ℝ) (f : CompactSmoothMap Ω F) :
    (CompactContDiffMap.ofContDiffOn (m := ⊤) (fderivWithin ℝ (c • f).extend Ω)
        ((c • f).contDiffOn_extend.fderivWithin hΩu (by simp)) :
        CompactSmoothMap Ω (E →L[ℝ] F)) =
      c • CompactContDiffMap.ofContDiffOn (m := ⊤) (fderivWithin ℝ f.extend Ω)
        (f.contDiffOn_extend.fderivWithin hΩu (by simp)) := by
  ext x; simp only [CompactContDiffMap.ofContDiffOn_apply, smul_apply]
  have heq : EqOn (c • f).extend (c • f.extend) Ω := fun y hy ↦ by
    simp [CompactContDiffMap.extend_apply_of_mem _ hy]
  rw [fderivWithin_congr heq (heq x.2), fderivWithin_const_smul (hΩu x.1 x.2)
    (f.contDiffOn_extend.differentiableOn (by simp) x.1 x.2)]; rfl

theorem continuous_compactSmoothDeriv {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) :
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] F)) :=
      CompactContDiffMap.topology hΩ hΩu
    Continuous (fun f : CompactSmoothMap Ω F ↦ (CompactContDiffMap.ofContDiffOn (m := ⊤)
      (fderivWithin ℝ f.extend Ω) (f.contDiffOn_extend.fderivWithin hΩu (by simp)) :
      CompactSmoothMap Ω (E →L[ℝ] F))) := by
  intro _ _
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := F) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω F) := CompactContDiffMap.continuousSMul hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E →L[ℝ] F) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω (E →L[ℝ] F)) :=
    CompactContDiffMap.continuousSMul hΩ hΩu
  let lm : CompactSmoothMap Ω F →ₗ[ℝ] CompactSmoothMap Ω (E →L[ℝ] F) :=
    { toFun f := CompactContDiffMap.ofContDiffOn (fderivWithin ℝ f.extend Ω)
        (f.contDiffOn_extend.fderivWithin hΩu (by simp))
      map_add' := compactSmoothDeriv_add hΩu
      map_smul' := compactSmoothDeriv_smul hΩu }
  refine WithSeminorms.continuous_of_isBounded
    (CompactContDiffMap.withSeminorms_derivSeminormFamily hΩ hΩu)
    (CompactContDiffMap.withSeminorms_derivSeminormFamily hΩ hΩu) lm fun ⟨k, _⟩ ↦ ?_
  refine ⟨{⟨k + 1, le_top⟩}, 1, fun f ↦ ?_⟩
  simp only [CompactContDiffMap.derivSeminormFamily_apply, CompactContDiffMap.derivSeminorm_apply,
    Finset.sup_singleton, one_smul, Seminorm.coe_comp, Function.comp_apply]
  refine CompactContDiffMap.derivNorm_le_of_forall_le (lm f)
    (CompactContDiffMap.derivNorm_nonneg (k + 1) f) fun x hx ↦ ?_
  have heq : EqOn (lm f).extend (fderivWithin ℝ f.extend Ω) Ω :=
    CompactContDiffMap.extend_ofContDiffOn_eqOn (fderivWithin ℝ f.extend Ω)
      (f.contDiffOn_extend.fderivWithin hΩu (by simp))
  rw [iteratedFDerivWithin_congr heq hx k, norm_iteratedFDerivWithin_fderivWithin hΩu hx]
  exact CompactContDiffMap.norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu le_top f hx

/-- Differentiation as a continuous linear map `CompactSmoothMap Ω F →L[ℝ] CompactSmoothMap Ω
(E →L[ℝ] F)`. -/
@[expose] def compactSmoothDerivCLM {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] F)) :=
      CompactContDiffMap.topology hΩ hΩu
    CompactSmoothMap Ω F →L[ℝ] CompactSmoothMap Ω (E →L[ℝ] F) :=
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] F)) :=
    CompactContDiffMap.topology hΩ hΩu
  { toFun f := CompactContDiffMap.ofContDiffOn (fderivWithin ℝ f.extend Ω)
      (f.contDiffOn_extend.fderivWithin hΩu (by simp))
    map_add' := compactSmoothDeriv_add hΩu
    map_smul' := compactSmoothDeriv_smul hΩu
    cont := continuous_compactSmoothDeriv hΩ hΩu }

@[simp, grind =]
theorem compactSmoothDerivCLM_apply {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (f : CompactSmoothMap Ω F) (x : Ω) :
    compactSmoothDerivCLM hΩ hΩu f x = fderivWithin ℝ f.extend Ω x.1 :=
  rfl

theorem extend_compactSmoothDerivCLM {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (f : CompactSmoothMap Ω F) :
    EqOn (compactSmoothDerivCLM hΩ hΩu f).extend (fderivWithin ℝ f.extend Ω) Ω :=
  CompactContDiffMap.extend_ofContDiffOn_eqOn (fderivWithin ℝ f.extend Ω)
    (f.contDiffOn_extend.fderivWithin hΩu (by simp))

theorem derivNorm_compactSmoothDerivCLM {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) (k : ℕ) (f : CompactSmoothMap Ω F) :
    CompactContDiffMap.derivNorm k (compactSmoothDerivCLM hΩ hΩu f) =
      CompactContDiffMap.derivNorm (k + 1) f := by
  have heq := extend_compactSmoothDerivCLM hΩ hΩu f
  simp only [CompactContDiffMap.derivNorm_def]; congr 1; ext r
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
    exact (by dsimp only; rw [iteratedFDerivWithin_congr heq hx k,
      norm_iteratedFDerivWithin_fderivWithin hΩu hx])

/-- Pointwise evaluation bilinear map `(A, v) ↦ (x ↦ A x (v x))` on `CompactSmoothMap`. -/
def compactSmoothEvalBilin {Ω : Set E} :
    CompactSmoothMap Ω (E →L[ℝ] F) →ₗ[ℝ]
      CompactSmoothMap Ω E →ₗ[ℝ] CompactSmoothMap Ω F where
  toFun A :=
    { toFun v := CompactContDiffMap.ofContDiffOn (fun x ↦ (A.extend x) (v.extend x))
        (isBoundedBilinearMap_apply.contDiff.comp₂_contDiffOn
          A.contDiffOn_extend v.contDiffOn_extend)
      map_add' u v := by ext x; simp
      map_smul' c v := by ext x; simp }
  map_add' A₁ A₂ := by ext v x; simp
  map_smul' c A := by ext v x; simp

@[simp, grind =]
theorem compactSmoothEvalBilin_apply {Ω : Set E} (A : CompactSmoothMap Ω (E →L[ℝ] F))
    (v : CompactSmoothMap Ω E) (x : Ω) :
    compactSmoothEvalBilin A v x = (A x) (v x) := by
  change (A.extend x.1) (v.extend x.1) = (A x) (v x)
  rw [A.extend_coe, v.extend_coe]

theorem extend_compactSmoothEvalBilin {Ω : Set E} (A : CompactSmoothMap Ω (E →L[ℝ] F))
    (v : CompactSmoothMap Ω E) :
    EqOn (compactSmoothEvalBilin A v).extend (fun x ↦ (A.extend x) (v.extend x)) Ω :=
  CompactContDiffMap.extend_ofContDiffOn_eqOn _ _

private theorem derivNorm_compactSmoothEvalBilin_le {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) (n : ℕ) (A : CompactSmoothMap Ω (E →L[ℝ] F))
    (v : CompactSmoothMap Ω E) :
    CompactContDiffMap.derivNorm n (compactSmoothEvalBilin A v) ≤
      (2 : ℝ) ^ n * CompactContDiffMap.ckNorm n A * CompactContDiffMap.ckNorm n v := by
  have hnonneg :
      0 ≤ (2 : ℝ) ^ n * CompactContDiffMap.ckNorm n A * CompactContDiffMap.ckNorm n v :=
    mul_nonneg (mul_nonneg (by positivity) (CompactContDiffMap.ckNorm_nonneg n A))
      (CompactContDiffMap.ckNorm_nonneg n v)
  refine CompactContDiffMap.derivNorm_le_of_forall_le _ hnonneg fun x hx ↦ ?_
  rw [iteratedFDerivWithin_congr (extend_compactSmoothEvalBilin A v) hx n]
  refine (norm_iteratedFDerivWithin_clm_apply A.contDiffOn_extend v.contDiffOn_extend hΩu hx
    (by simp)).trans ?_
  calc ∑ i ∈ Finset.range (n + 1),
        ↑(n.choose i) * ‖iteratedFDerivWithin ℝ i A.extend Ω x‖ *
          ‖iteratedFDerivWithin ℝ (n - i) v.extend Ω x‖
      ≤ ∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * CompactContDiffMap.ckNorm n A *
          CompactContDiffMap.ckNorm n v := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hA :
            ‖iteratedFDerivWithin ℝ i A.extend Ω x‖ ≤ CompactContDiffMap.ckNorm n A :=
          (CompactContDiffMap.norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu le_top A hx).trans
            (CompactContDiffMap.derivNorm_le_ckNorm hi_le A)
        have hv :
            ‖iteratedFDerivWithin ℝ (n - i) v.extend Ω x‖ ≤
              CompactContDiffMap.ckNorm n v :=
          (CompactContDiffMap.norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu le_top v hx).trans
            (CompactContDiffMap.derivNorm_le_ckNorm (Nat.sub_le n i) v)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)) hv (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (CompactContDiffMap.ckNorm_nonneg n A))
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * CompactContDiffMap.ckNorm n A *
          CompactContDiffMap.ckNorm n v := by simp only [← Finset.sum_mul]
    _ = (2 : ℝ) ^ n * CompactContDiffMap.ckNorm n A * CompactContDiffMap.ckNorm n v := by
          norm_cast; rw [Nat.sum_range_choose]

theorem continuous_compactSmoothEvalBilin {Ω : Set E} (hΩ : IsCompact Ω)
    (hΩu : UniqueDiffOn ℝ Ω) :
    @Continuous (CompactSmoothMap Ω (E →L[ℝ] F) × CompactSmoothMap Ω E)
      (CompactSmoothMap Ω F)
      (@instTopologicalSpaceProd _ _ (CompactContDiffMap.topology hΩ hΩu)
        (CompactContDiffMap.topology hΩ hΩu))
      (CompactContDiffMap.topology hΩ hΩu)
      (fun p ↦ compactSmoothEvalBilin p.1 p.2) := by
  let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] F)) :=
    CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E →L[ℝ] F) hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E) hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := F) hΩ hΩu
  rw [continuous_iff_continuousAt]; intro ⟨A₀, v₀⟩
  rw [ContinuousAt, tendsto_compactSmoothMap_iff hΩ hΩu]; intro k ε hε
  let M := CompactContDiffMap.ckNorm k A₀ + CompactContDiffMap.ckNorm k v₀ + 1
  have hM_pos' : 0 < M := by
    dsimp only [M]
    have _ := CompactContDiffMap.ckNorm_nonneg k A₀
    have _ := CompactContDiffMap.ckNorm_nonneg k v₀; positivity
  have hM_pos : 0 < (2 : ℝ) ^ k * M := mul_pos (by positivity) hM_pos'
  have hM0 : M ≠ 0 := hM_pos'.ne'
  have hM_nn : 0 ≤ M := hM_pos'.le
  have h20 : (2 : ℝ) ^ k ≠ 0 := by positivity
  obtain ⟨δ, hδpos, hδ1, hδε⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (2 : ℝ) ^ k * δ * M < ε := by
    refine ⟨min (1 : ℝ) (ε / (2 * ((2 : ℝ) ^ k * M))), by positivity, min_le_left _ _, ?_⟩
    have hle : (2 : ℝ) ^ k * min (1 : ℝ) (ε / (2 * ((2 : ℝ) ^ k * M))) * M ≤ ε / 2 := by
      calc (2 : ℝ) ^ k * min (1 : ℝ) (ε / (2 * ((2 : ℝ) ^ k * M))) * M
          ≤ (2 : ℝ) ^ k * (ε / (2 * ((2 : ℝ) ^ k * M))) * M := by
              gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp [h20, hM0]
    linarith
  have hA_nhds : {A : CompactSmoothMap Ω (E →L[ℝ] F) |
      CompactContDiffMap.ckNorm k (A - A₀) < δ} ∈ 𝓝 A₀ := by
    have hcont := (CompactContDiffMap.continuous_ckNorm (m := ⊤) (F := E →L[ℝ] F) hΩ hΩu
      (le_top : (k : ℕ∞) ≤ ⊤)).comp (continuous_sub_right A₀)
    exact (isOpen_Iio.preimage hcont).mem_nhds (by simpa using hδpos)
  have hv_nhds : {v : CompactSmoothMap Ω E | CompactContDiffMap.ckNorm k (v - v₀) < δ} ∈
      𝓝 v₀ := by
    have hcont := (CompactContDiffMap.continuous_ckNorm (m := ⊤) (F := E) hΩ hΩu
      (le_top : (k : ℕ∞) ≤ ⊤)).comp (continuous_sub_right v₀)
    exact (isOpen_Iio.preimage hcont).mem_nhds (by simpa using hδpos)
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hA_nhds hv_nhds] with ⟨A, v⟩ ⟨hA, hv⟩
  change CompactContDiffMap.ckNorm k (A - A₀) < δ at hA
  change CompactContDiffMap.ckNorm k (v - v₀) < δ at hv
  have hsplit : compactSmoothEvalBilin A v - compactSmoothEvalBilin A₀ v₀ =
      compactSmoothEvalBilin (A - A₀) (v - v₀) + compactSmoothEvalBilin (A - A₀) v₀ +
        compactSmoothEvalBilin A₀ (v - v₀) := by ext x; simp [map_sub]
  rw [hsplit]
  have h1 : (2 : ℝ) ^ k * CompactContDiffMap.ckNorm k (A - A₀) *
      CompactContDiffMap.ckNorm k (v - v₀) ≤ (2 : ℝ) ^ k * δ * 1 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA.le (by positivity)) (hv.le.trans hδ1)
      (CompactContDiffMap.ckNorm_nonneg k (v - v₀)) (mul_nonneg (by positivity) hδpos.le)
  have hnnv0 := CompactContDiffMap.ckNorm_nonneg k v₀
  have hnnA0 := CompactContDiffMap.ckNorm_nonneg k A₀
  have h2 :
      (2 : ℝ) ^ k * CompactContDiffMap.ckNorm k (A - A₀) * CompactContDiffMap.ckNorm k v₀ ≤
        (2 : ℝ) ^ k * δ * CompactContDiffMap.ckNorm k v₀ := by gcongr
  have h3 :
      (2 : ℝ) ^ k * CompactContDiffMap.ckNorm k A₀ * CompactContDiffMap.ckNorm k (v - v₀) ≤
        (2 : ℝ) ^ k * CompactContDiffMap.ckNorm k A₀ * δ := by gcongr
  have hda1 := CompactContDiffMap.derivNorm_add_le hΩ hΩu (le_top : (k : ℕ∞) ≤ ⊤)
    (compactSmoothEvalBilin (A - A₀) (v - v₀) + compactSmoothEvalBilin (A - A₀) v₀)
    (compactSmoothEvalBilin A₀ (v - v₀))
  have hda2 := CompactContDiffMap.derivNorm_add_le hΩ hΩu (le_top : (k : ℕ∞) ≤ ⊤)
    (compactSmoothEvalBilin (A - A₀) (v - v₀)) (compactSmoothEvalBilin (A - A₀) v₀)
  have he1 := derivNorm_compactSmoothEvalBilin_le hΩ hΩu k (A - A₀) (v - v₀)
  have he2 := derivNorm_compactSmoothEvalBilin_le hΩ hΩu k (A - A₀) v₀
  have he3 := derivNorm_compactSmoothEvalBilin_le hΩ hΩu k A₀ (v - v₀)
  have hsum : (2 : ℝ) ^ k * δ * 1 + (2 : ℝ) ^ k * δ * CompactContDiffMap.ckNorm k v₀ +
      (2 : ℝ) ^ k * CompactContDiffMap.ckNorm k A₀ * δ = (2 : ℝ) ^ k * δ * M := by
    simp only [M]; ring
  linarith

theorem contDiff_compactSmoothEvalBilin {Ω : Set E}
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] F)) :=
      CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    BastianiDiff.ContDiff ⊤
      (fun p : CompactSmoothMap Ω (E →L[ℝ] F) × CompactSmoothMap Ω E ↦
        compactSmoothEvalBilin p.1 p.2) := by
  intro _ _ _
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E →L[ℝ] F) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω (E →L[ℝ] F)) :=
    CompactContDiffMap.continuousSMul hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) := CompactContDiffMap.continuousSMul hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := F) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω F) := CompactContDiffMap.continuousSMul hΩ hΩu
  exact bastiani_contDiff_of_continuous_bilinear compactSmoothEvalBilin
    (continuous_compactSmoothEvalBilin hΩ hΩu)

end DerivAndEval

end SmoothHelpers

/-! ### 3. Bastiani $C^\infty$ Smoothness of Composition
$(f, g) \mapsto f \circ (\mathrm{id}_\Omega + g)$ -/

section CompositionSmoothness

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Composition `(f, g) ↦ f ∘ (id_Ω + g)` for `MapsTo (id + g.extend) Ω Ω`. -/
def compShift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E}
    (f : CompactSmoothMap Ω F) (g : CompactSmoothMap Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) : CompactSmoothMap Ω F :=
  CompactContDiffMap.ofContDiffOn (fun x ↦ f.extend (x + g.extend x))
    (f.contDiffOn_extend.comp (contDiff_id.contDiffOn.add g.contDiffOn_extend) hg)

@[simp, grind =]
theorem compShift_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E}
    (f : CompactSmoothMap Ω F) (g : CompactSmoothMap Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) (x : Ω) :
    compShift f g hg x =
      f ⟨x.1 + g x, by simpa [CompactContDiffMap.extend_coe] using hg x.2⟩ := by
  have hfx : f.extend (x.1 + g.extend x.1) = f.extend (x.1 + g x) := by rw [g.extend_coe]
  rw [compShift, CompactContDiffMap.ofContDiffOn_apply]
  exact hfx.trans (f.extend_apply_of_mem _)

/-- Totalized composition `(f, g) ↦ f ∘ (id_Ω + g)` returning `0` outside
`{g | MapsTo (id + g) Ω Ω}`. -/
noncomputable def compShiftTotal (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set E) (p : CompactSmoothMap Ω F × CompactSmoothMap Ω E) : CompactSmoothMap Ω F := by
  classical
  exact if h : MapsTo (fun x ↦ x + p.2.extend x) Ω Ω then compShift p.1 p.2 h else 0

theorem compShiftTotal_eq_compShift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (f : CompactSmoothMap Ω F) (g : CompactSmoothMap Ω E)
    (hg : MapsTo (fun x ↦ x + g.extend x) Ω Ω) : compShiftTotal F Ω (f, g) = compShift f g hg := by
  classical simp [compShiftTotal, hg]

theorem compShiftTotal_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (f : CompactSmoothMap Ω F) (g : CompactSmoothMap Ω E)
    (hg : ¬ MapsTo (fun x ↦ x + g.extend x) Ω Ω) : compShiftTotal F Ω (f, g) = 0 := by
  classical simp [compShiftTotal, hg]

theorem continuousOn_compShiftTotal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    ContinuousOn (compShiftTotal F Ω)
      (Set.univ ×ˢ {g : CompactSmoothMap Ω E | MapsTo (fun x ↦ x + g.extend x) Ω Ω}) := by
  intro _ _
  let D := (Set.univ : Set (CompactSmoothMap Ω F)) ×ˢ
    {g : CompactSmoothMap Ω E | MapsTo (fun x ↦ x + g.extend x) Ω Ω}
  rw [continuousOn_iff_continuous_domRestrict]
  rw [continuous_iff_continuousAt]
  intro ⟨⟨f₀, g₀⟩, ⟨_, hg₀⟩⟩
  rw [ContinuousAt]
  let l := 𝓝 (⟨⟨f₀, g₀⟩, ⟨trivial, hg₀⟩⟩ : D)
  have hu : Tendsto (fun q : D ↦ compShiftTotal F Ω q.1) l
      (𝓝 (compShiftTotal F Ω (f₀, g₀))) := by
    rw [tendsto_compactSmoothMap_iff hΩ hΩu]
    intro k ε hε
    refine tendsto_derivNorm_of_joint_tendsto_gen hΩ hΩu k (fun x₀ ↦ ?_) ε hε
    let idMap : CompactSmoothMap Ω E := CompactContDiffMap.ofContDiff id contDiff_id
    have hshift : ∀ g : CompactSmoothMap Ω E,
        EqOn (idMap + g).extend (fun y ↦ y + g.extend y) Ω :=
      fun g y hy ↦ by simp [idMap, CompactContDiffMap.extend_apply_of_mem _ hy]
    have hcomp_eq : ∀ (f : CompactSmoothMap Ω F) (g : CompactSmoothMap Ω E)
        (hg : MapsTo (fun y ↦ y + g.extend y) Ω Ω) (x : Ω),
        iteratedFDerivWithin ℝ k (compShiftTotal F Ω (f, g)).extend Ω x.1 =
          (ftaylorSeriesWithin ℝ f.extend Ω (x.1 + g x)).taylorComp
            (ftaylorSeriesWithin ℝ (idMap + g).extend Ω x.1) k := by
      intro f g hg x
      rw [compShiftTotal_eq_compShift f g hg]
      have hcongr : iteratedFDerivWithin ℝ k (compShift f g hg).extend Ω x.1 =
          iteratedFDerivWithin ℝ k (f.extend ∘ fun y ↦ y + g.extend y) Ω x.1 :=
        CompactContDiffMap.iteratedFDerivWithin_extend_eq_of_eqOn (compShift f g hg)
          (fun y ↦ by
            rw [compShift_apply, Function.comp_apply, g.extend_coe]
            exact f.extend_apply_of_mem (by simpa only [g.extend_coe] using hg y.2)) k x.2
      rw [hcongr]
      have hadd_cd :
          ContDiffWithinAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y ↦ y + g.extend y) Ω x.1 :=
        contDiffWithinAt_id.add (g.contDiffOn_extend.contDiffWithinAt x.2)
      have h := iteratedFDerivWithin_comp (𝕜 := ℝ) (n := ((⊤ : ℕ∞) : ℕ∞ω)) (i := k)
        (g := f.extend) (f := fun y ↦ y + g.extend y)
        (f.contDiffOn_extend.contDiffWithinAt (hg x.2)) hadd_cd hΩu hΩu x.2 hg (by simp)
      have hft : ftaylorSeriesWithin ℝ (fun y ↦ y + g.extend y) Ω x.1 =
          ftaylorSeriesWithin ℝ (idMap + g).extend Ω x.1 := by
        funext j; exact iteratedFDerivWithin_congr (𝕜 := ℝ) (hshift g).symm x.2 j
      simpa only [g.extend_coe, hft] using h
    have hq : ∀ j ≤ k, Tendsto
        (fun a : D × Ω ↦ ftaylorSeriesWithin ℝ a.1.1.1.extend Ω (a.2.1 + a.1.1.2 a.2) j)
        (l ×ˢ 𝓝 x₀)
        (𝓝 (ftaylorSeriesWithin ℝ f₀.extend Ω (x₀.1 + g₀ x₀) j)) := by
      intro j _
      have hev := tendsto_iteratedFDerivWithin_eval_gen hΩ hΩu j f₀ ⟨x₀.1 + g₀ x₀, by
        simpa only [CompactContDiffMap.extend_coe] using hg₀ x₀.2⟩
      have harg : Tendsto
          (fun a : D × Ω ↦ (a.1.1.1, (⟨a.2.1 + a.1.1.2 a.2, by
            simpa only [CompactContDiffMap.extend_coe] using a.1.2.2 a.2.2⟩ : Ω)))
          (l ×ˢ 𝓝 x₀) (𝓝 (f₀, (⟨x₀.1 + g₀ x₀, by
            simpa only [CompactContDiffMap.extend_coe] using hg₀ x₀.2⟩ : Ω))) := by
        rw [← nhds_prod_eq]
        have h1 : Continuous (fun a : D × Ω ↦ a.1.1.1) :=
          continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
        have hev_g : Continuous (fun a : D × Ω ↦ a.1.1.2 a.2) :=
          (continuous_eval_joint hΩ hΩu).comp
            ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
              continuous_snd)
        have h2 : Continuous (fun a : D × Ω ↦ (⟨a.2.1 + a.1.1.2 a.2, by
            simpa only [CompactContDiffMap.extend_coe] using a.1.2.2 a.2.2⟩ : Ω)) :=
          Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).add hev_g) _
        exact (h1.prodMk h2).tendsto (⟨⟨f₀, g₀⟩, ⟨trivial, hg₀⟩⟩, x₀)
      exact hev.comp harg
    have hp : ∀ j, 1 ≤ j → j ≤ k → Tendsto
        (fun a : D × Ω ↦ ftaylorSeriesWithin ℝ (idMap + a.1.1.2).extend Ω a.2.1 j)
        (l ×ˢ 𝓝 x₀) (𝓝 (ftaylorSeriesWithin ℝ (idMap + g₀).extend Ω x₀.1 j)) := by
      intro j _ _
      have _ : IsTopologicalAddGroup (CompactSmoothMap Ω E) :=
        CompactContDiffMap.isTopologicalAddGroup hΩ hΩu
      have hev := tendsto_iteratedFDerivWithin_eval_gen hΩ hΩu j (idMap + g₀) x₀
      have harg : Tendsto (fun a : D × Ω ↦ (idMap + a.1.1.2, a.2)) (l ×ˢ 𝓝 x₀)
          (𝓝 (idMap + g₀, x₀)) := by
        rw [← nhds_prod_eq]
        have h1 : Continuous (fun a : D × Ω ↦ idMap + a.1.1.2) := continuous_const.add
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
        exact (h1.prodMk continuous_snd).tendsto
          (⟨⟨f₀, g₀⟩, ⟨trivial, hg₀⟩⟩, x₀)
      exact hev.comp harg
    have ht := Filter.Tendsto.taylorComp hq hp
    rw [← hcomp_eq f₀ g₀ hg₀ x₀] at ht
    exact ht.congr fun a ↦ (hcomp_eq a.1.1.1 a.1.1.2 a.1.2.2 a.2).symm
  exact hu

private theorem norm_iteratedFDeriv_intervalIntegral_le
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    ∀ (m : ℕ) {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {q : ℝ → CompactSmoothMap Ω G} {ε : ℝ},
      @ContinuousOn ℝ (CompactSmoothMap Ω G) _ (CompactContDiffMap.topology hΩ hΩu)
        q (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, CompactContDiffMap.derivNorm m (q s) ≤ ε) →
      ∀ x ∈ interior Ω,
        ‖iteratedFDeriv ℝ m (fun z ↦ ∫ s in (0 : ℝ)..1, (q s).extend z) x‖ ≤ ε
  | 0, G, _, _, _, q, ε, _, hbound, x, hx => by
    rw [norm_iteratedFDeriv_zero]
    have hle : ∀ s ∈ Ι (0 : ℝ) 1, ‖(q s).extend x‖ ≤ ε := fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      have h0 : ‖(q s).extend x‖ = ‖iteratedFDerivWithin ℝ 0 (q s).extend Ω x‖ := by
        rw [norm_iteratedFDerivWithin_zero (𝕜 := ℝ)]
      rw [h0]
      exact (CompactContDiffMap.norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu le_top
        (q s) (interior_subset hx)).trans (hbound s (Ioc_subset_Icc_self hs))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hle
  | m + 1, G, _, _, _, q, ε, hq, hbound, x, hx => by
    let _ : TopologicalSpace (CompactSmoothMap Ω G) := CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] G)) :=
      CompactContDiffMap.topology hΩ hΩu
    let q' : ℝ → CompactSmoothMap Ω (E →L[ℝ] G) := fun s ↦ compactSmoothDerivCLM hΩ hΩu (q s)
    have hq' : ContinuousOn q' (Icc 0 1) :=
      (compactSmoothDerivCLM hΩ hΩu).continuous.comp_continuousOn hq
    have hcont1 : ContinuousOn (fun s ↦ CompactContDiffMap.derivNorm 1 (q s)) (Icc 0 1) :=
      (CompactContDiffMap.continuous_derivNorm hΩ hΩu le_top).comp_continuousOn hq
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hcont1).bddAbove
    have hderiv : ∀ y ∈ interior Ω,
        HasFDerivAt (fun z ↦ ∫ s in (0 : ℝ)..1, (q s).extend z)
          (∫ s in (0 : ℝ)..1, (q' s).extend y) y := fun y hy ↦ by
      have h_eval_cont : ∀ w ∈ interior Ω,
          ContinuousOn (fun s ↦ (q s).extend w) (Icc (0 : ℝ) 1) := fun w hw ↦
        ((CompactContDiffMap.continuous_eval hΩ hΩu ⟨w, interior_subset hw⟩).comp_continuousOn
          hq).congr fun s _ ↦ (q s).extend_coe ⟨w, interior_subset hw⟩
      have h_eval_cont' : ContinuousOn (fun s ↦ (q' s).extend y) (Icc (0 : ℝ) 1) :=
        ((CompactContDiffMap.continuous_eval hΩ hΩu ⟨y, interior_subset hy⟩).comp_continuousOn
          hq').congr fun s _ ↦ (q' s).extend_coe ⟨y, interior_subset hy⟩
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
        (H := E) (F := fun z s ↦ (q s).extend z) (F' := fun z s ↦ (q' s).extend z)
        (s := interior Ω) (bound := fun _ ↦ B) (isOpen_interior.mem_nhds hy) ?_ ?_ ?_ ?_ ?_ ?_
      · filter_upwards [isOpen_interior.mem_nhds hy] with w hw
        exact ((h_eval_cont w hw).mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
          ).aestronglyMeasurable measurableSet_uIoc
      · exact (h_eval_cont y hy).intervalIntegrable_of_Icc zero_le_one
      · exact (h_eval_cont'.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
          ).aestronglyMeasurable measurableSet_uIoc
      · refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs w hw ↦ ?_
        rw [uIoc_of_le zero_le_one] at hs
        rw [extend_compactSmoothDerivCLM hΩ hΩu (q s) (interior_subset hw)]
        exact (CompactContDiffMap.norm_fderivWithin_le_derivNorm_one hΩ hΩu le_top (q s)
          (interior_subset hw)).trans (hB ⟨s, Ioc_subset_Icc_self hs, rfl⟩)
      · exact intervalIntegrable_const
      · refine Filter.Eventually.of_forall fun s w hw ↦ ?_
        have hΩw : Ω ∈ 𝓝 w :=
          mem_nhds_iff.mpr ⟨interior Ω, interior_subset, isOpen_interior, hw⟩
        have hfd : HasFDerivAt (q s).extend (fderivWithin ℝ (q s).extend Ω w) w :=
          ((q s).contDiffOn_extend.differentiableOn (by simp) w
            (interior_subset hw)).hasFDerivWithinAt.hasFDerivAt hΩw
        rwa [extend_compactSmoothDerivCLM hΩ hΩu (q s) (interior_subset hw)]
    have heq_fd : fderiv ℝ (fun z ↦ ∫ s in (0 : ℝ)..1, (q s).extend z) =ᶠ[𝓝 x]
        fun z ↦ ∫ s in (0 : ℝ)..1, (q' s).extend z :=
      Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hx) fun z hz ↦ (hderiv z hz).fderiv
    rw [← norm_iteratedFDeriv_fderiv, (heq_fd.iteratedFDeriv ℝ m).eq_of_nhds]
    refine norm_iteratedFDeriv_intervalIntegral_le hΩ hΩu m hq' (fun s hs ↦ ?_) x hx
    rw [derivNorm_compactSmoothDerivCLM hΩ hΩu]; exact hbound s hs

theorem derivNorm_le_of_eq_intervalIntegral_interior
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    {R : CompactSmoothMap Ω F} {q : ℝ → CompactSmoothMap Ω F} {m : ℕ} {ε : ℝ}
    (hq : @ContinuousOn ℝ (CompactSmoothMap Ω F) _
      (CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi)) q (Icc 0 1))
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, CompactContDiffMap.derivNorm m (q s) ≤ ε)
    (heq : ∀ x ∈ interior Ω, R.extend x = ∫ s in (0 : ℝ)..1, (q s).extend x)
    (hε : 0 ≤ ε) :
    CompactContDiffMap.derivNorm m R ≤ ε := by
  let hΩu := uniqueDiffOn_convex hΩv hΩi
  refine CompactContDiffMap.derivNorm_le_of_forall_le R hε fun x hx ↦ ?_
  have hcl : closure (interior Ω) = Ω := Set.closure_interior_eq_of_isCompact_convex hΩ hΩv hΩi
  have _ : (𝓝[interior Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ hx)
  have hcont_norm : ContinuousOn (fun y ↦ ‖iteratedFDerivWithin ℝ m R.extend Ω y‖) Ω :=
    continuous_norm.comp_continuousOn
      (R.contDiffOn_extend.continuousOn_iteratedFDerivWithin (by simp) hΩu)
  refine le_of_tendsto (((hcont_norm x hx).mono interior_subset).tendsto)
    (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
  have h1 : iteratedFDerivWithin ℝ m R.extend Ω y = iteratedFDeriv ℝ m R.extend y := by
    rw [← iteratedFDerivWithin_inter_open isOpen_interior hy, inter_eq_right.mpr interior_subset,
      iteratedFDerivWithin_of_isOpen m isOpen_interior hy]
  have h2 : R.extend =ᶠ[𝓝 y] fun z ↦ ∫ s in (0 : ℝ)..1, (q s).extend z :=
    Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hy) fun z hz ↦ heq z hz
  rw [h1, (h2.iteratedFDeriv ℝ m).eq_of_nhds]
  exact norm_iteratedFDeriv_intervalIntegral_le hΩ hΩu m hq hbound y hy

private theorem continuous_compShiftDeriv_aux (F : Type u) [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) (p : CompactSmoothMap Ω F × S) :
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    Continuous (fun q : CompactSmoothMap Ω F × S ↦ compShiftTotal F Ω (q.1, p.2.1) +
      compactSmoothEvalBilin
        (compShiftTotal (E →L[ℝ] F) Ω (compactSmoothDerivCLM hΩ hΩu p.1, p.2.1)) q.2.1) := by
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := F) hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E) hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] F)) := CompactContDiffMap.topology hΩ hΩu
  have h1 : Continuous (fun h : CompactSmoothMap Ω F ↦ compShiftTotal F Ω (h, p.2.1)) := by
    by_cases hg : MapsTo (fun x ↦ x + p.2.1.extend x) Ω Ω
    · exact (continuousOn_compShiftTotal hΩ hΩu).comp_continuous
        ((continuous_id (X := CompactSmoothMap Ω F)).prodMk continuous_const) fun _ ↦ ⟨trivial, hg⟩
    · have hzero : (fun h : CompactSmoothMap Ω F ↦ compShiftTotal F Ω (h, p.2.1)) = fun _ ↦ 0 :=
        funext fun h ↦ compShiftTotal_eq_zero h p.2.1 hg
      rw [hzero]; exact continuous_const
  have h2 : Continuous (fun k : S ↦ compactSmoothEvalBilin
      (compShiftTotal (E →L[ℝ] F) Ω (compactSmoothDerivCLM hΩ hΩu p.1, p.2.1)) k.1) :=
    (continuous_compactSmoothEvalBilin hΩ hΩu).comp (continuous_const.prodMk continuous_subtype_val)
  exact (h1.comp continuous_fst).add (h2.comp continuous_snd)

private def compShiftDerivCLM (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) (p : CompactSmoothMap Ω F × S) :
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    (CompactSmoothMap Ω F × S) →L[ℝ] CompactSmoothMap Ω F :=
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  { toFun q := compShiftTotal F Ω (q.1, p.2.1) +
      compactSmoothEvalBilin
        (compShiftTotal (E →L[ℝ] F) Ω (compactSmoothDerivCLM hΩ hΩu p.1, p.2.1)) q.2.1
    map_add' q₁ q₂ := by
      have hL1 : compShiftTotal F Ω (q₁.1 + q₂.1, p.2.1) =
          compShiftTotal F Ω (q₁.1, p.2.1) + compShiftTotal F Ω (q₂.1, p.2.1) := by
        by_cases hg : MapsTo (fun x ↦ x + p.2.1.extend x) Ω Ω
        · simp only [compShiftTotal_eq_compShift _ _ hg]; ext x; simp
        · simp only [compShiftTotal_eq_zero _ _ hg, add_zero]
      rw [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, hL1]; abel
    map_smul' c q := by
      have hL1 : compShiftTotal F Ω (c • q.1, p.2.1) = c • compShiftTotal F Ω (q.1, p.2.1) := by
        by_cases hg : MapsTo (fun x ↦ x + p.2.1.extend x) Ω Ω
        · simp only [compShiftTotal_eq_compShift _ _ hg]; ext x; simp
        · simp only [compShiftTotal_eq_zero _ _ hg, smul_zero]
      rw [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul, hL1,
        RingHom.id_apply, smul_add]
    cont := continuous_compShiftDeriv_aux F hΩ hΩu S p }

private theorem compShiftDerivCLM_apply (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) (p q : CompactSmoothMap Ω F × S) :
    compShiftDerivCLM F hΩ hΩu S p q = compShiftTotal F Ω (q.1, p.2.1) +
      compactSmoothEvalBilin
        (compShiftTotal (E →L[ℝ] F) Ω (compactSmoothDerivCLM hΩ hΩu p.1, p.2.1)) q.2.1 :=
  rfl

/-- If `A t s - A₀` is continuous on `Metric.ball 0 δ ×ˢ Icc 0 1` and `A 0 s = A₀` on
`[0, 1]`, then for `t` close to `0`, `derivNorm m (A t s - A₀) ≤ ε` uniformly on `[0, 1]`. -/
theorem eventually_derivNorm_le_of_continuousOn_ball_Icc {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (m : ℕ) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) (A : ℝ → ℝ → CompactSmoothMap Ω F) (A₀ : CompactSmoothMap Ω F)
    (hA_cont :
      let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
      ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2 - A₀) (Metric.ball 0 δ ×ˢ Icc 0 1))
    (hA0 : ∀ s ∈ Icc (0 : ℝ) 1, A 0 s = A₀) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Metric.ball (0 : ℝ) δ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, CompactContDiffMap.derivNorm m (A t s - A₀) ≤ ε := by
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, CompactContDiffMap.derivNorm m (A 0 s - A₀) = 0 :=
    fun s hs ↦ by rw [hA0 s hs, sub_self, CompactContDiffMap.derivNorm_zero_map]
  have hcont_dn : ContinuousOn
      (fun p : ℝ × ℝ ↦ CompactContDiffMap.derivNorm m (A p.1 p.2 - A₀))
      (Metric.ball 0 δ ×ˢ Icc 0 1) :=
    (CompactContDiffMap.continuous_derivNorm hΩ hΩu le_top).comp_continuousOn hA_cont
  have hball : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ ∀ t s,
      t ∈ Metric.ball (0 : ℝ) r → s ∈ Metric.ball s₀ r ∩ Icc (0 : ℝ) 1 →
        CompactContDiffMap.derivNorm m (A t s - A₀) ≤ ε := by
    intro s₀ hs₀
    obtain ⟨r, hrpos, hr⟩ := Metric.continuousWithinAt_iff.mp
      (hcont_dn (0, s₀) ⟨Metric.mem_ball_self hδ, hs₀⟩) ε hε
    refine ⟨min r δ, lt_min hrpos hδ, fun t s ht hs ↦ ?_⟩
    have hdist : dist (t, s) (0, s₀) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (by simpa using ht) (min_le_left r δ),
        lt_of_lt_of_le hs.1 (min_le_left r δ)⟩
    have htδ : t ∈ Metric.ball (0 : ℝ) δ :=
      lt_of_lt_of_le (by simpa [Metric.mem_ball] using ht) (min_le_right r δ)
    have hsub := hr ⟨htδ, hs.2⟩ hdist
    rw [Real.dist_eq, hzero s₀ hs₀, sub_zero,
      abs_of_nonneg (CompactContDiffMap.derivNorm_nonneg m _)] at hsub
    exact hsub.le
  choose! r hrpos hr using hball
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ s₀ ∈ Icc (0 : ℝ) 1, Metric.ball s₀ (r s₀) := fun s hs ↦
    Set.mem_iUnion₂.mpr ⟨s, hs, Metric.mem_ball_self (hrpos s hs)⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun s₀ _ ↦ Metric.isOpen_ball) hcov
  have hUt : (⋂ s₀ ∈ t, Metric.ball (0 : ℝ) (r s₀)) ∈ 𝓝 (0 : ℝ) :=
    (Filter.biInter_mem ht_fin).mpr fun s₀ hs₀ ↦
      Metric.ball_mem_nhds 0 (hrpos s₀ (ht_sub hs₀))
  filter_upwards [Metric.ball_mem_nhds 0 hδ, hUt] with t₁ ht₁δ ht₁
  refine ⟨ht₁δ, fun s hs ↦ ?_⟩
  obtain ⟨s₀, hs₀t, hs₀⟩ := Set.mem_iUnion₂.mp (ht_cov hs)
  exact hr s₀ (ht_sub hs₀t) t₁ s (Set.mem_iInter₂.mp ht₁ s₀ hs₀t) ⟨hs₀, hs⟩

private theorem continuousOn_compShiftDerivIntegrand
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) {U : Set S}
    (hU_maps : ∀ g ∈ U, MapsTo (fun x ↦ x + g.1.extend x) Ω Ω ∧
      MapsTo (fun x ↦ x + g.1.extend x) (interior Ω) (interior Ω))
    {f h : CompactSmoothMap Ω F} {g k : S} {δ : ℝ}
    (hδU : ∀ r ∈ Metric.ball (0 : ℝ) δ, g + r • k ∈ U) (A₀ : CompactSmoothMap Ω F) :
    let hΩu := uniqueDiffOn_convex hΩv hΩi
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    let A : ℝ → ℝ → CompactSmoothMap Ω F := fun t s ↦ compactSmoothEvalBilin
      (compShiftTotal (E →L[ℝ] F) Ω
        (compactSmoothDerivCLM hΩ hΩu (f + t • h), (g + (s * t) • k).1)) k.1
    ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2 - A₀) (Metric.ball 0 δ ×ˢ Icc 0 1) := by
  intro hΩu _ A
  let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
  let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] F)) :=
    CompactContDiffMap.topology hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := F) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω F) := CompactContDiffMap.continuousSMul hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) := CompactContDiffMap.continuousSMul hΩ hΩu
  have hcomp_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ compShiftTotal (E →L[ℝ] F) Ω
        (compactSmoothDerivCLM hΩ hΩu (f + p.1 • h), (g + (p.2 * p.1) • k).1))
      (Metric.ball 0 δ ×ˢ Icc 0 1) := by
    refine (continuousOn_compShiftTotal (F := E →L[ℝ] F) hΩ hΩu).comp ?_ ?_
    · exact (((compactSmoothDerivCLM hΩ hΩu).continuous.comp
        (continuous_const.add (continuous_fst.smul continuous_const))).prodMk
        (continuous_subtype_val.comp (continuous_const.add
          ((continuous_snd.mul continuous_fst).smul continuous_const)))).continuousOn
    · intro ⟨t, s⟩ ⟨ht, hs⟩
      refine ⟨trivial, (hU_maps (g + (s * t) • k) (hδU (s * t) ?_)).1⟩
      rw [Metric.mem_ball, dist_zero_right] at ht ⊢
      calc ‖s * t‖ = |s| * |t| := by rw [Real.norm_eq_abs, abs_mul]
        _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
            (abs_nonneg t)
        _ = |t| := one_mul _
        _ < δ := by simpa [Real.norm_eq_abs] using ht
  exact ((continuous_compactSmoothEvalBilin hΩ hΩu).comp_continuousOn
    (hcomp_cont.prodMk continuousOn_const)).sub (continuousOn_const (c := A₀))

private theorem hasDirectionalDerivAt_compShiftTotal_eq
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) {U : Set S}
    (hU_maps : ∀ g ∈ U, MapsTo (fun x ↦ x + g.1.extend x) Ω Ω ∧
      MapsTo (fun x ↦ x + g.1.extend x) (interior Ω) (interior Ω))
    {f h : CompactSmoothMap Ω F} {g k : S} {t δ : ℝ} (ht0 : t ≠ 0)
    (htδ : t ∈ Metric.ball (0 : ℝ) δ) (hδU : ∀ r ∈ Metric.ball (0 : ℝ) δ, g + r • k ∈ U)
    (hg : g ∈ U) (A₀ : CompactSmoothMap Ω F)
    (hA0_def : A₀ = compactSmoothEvalBilin
      (compShiftTotal (E →L[ℝ] F) Ω
        (compactSmoothDerivCLM hΩ (uniqueDiffOn_convex hΩv hΩi) f, g.1)) k.1)
    (A : ℝ → CompactSmoothMap Ω F)
    (hA_def : ∀ s, A s = compactSmoothEvalBilin
      (compShiftTotal (E →L[ℝ] F) Ω
        (compactSmoothDerivCLM hΩ (uniqueDiffOn_convex hΩv hΩi) (f + t • h),
          (g + (s * t) • k).1)) k.1)
    (hA_cont :
      @ContinuousOn ℝ (CompactSmoothMap Ω F) _
        (CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi))
        (fun s : ℝ ↦ A s - A₀) (Icc (0 : ℝ) 1)) :
    let hΩu := uniqueDiffOn_convex hΩv hΩi
    let R : CompactSmoothMap Ω F :=
      t⁻¹ • (compShiftTotal F Ω (f + t • h, (g + t • k).1) -
        compShiftTotal F Ω (f, g.1)) - compShiftDerivCLM F hΩ hΩu S (f, g) (h, k)
    ∀ x ∈ interior Ω, R.extend x = ∫ s in (0 : ℝ)..1, (A s - A₀).extend x := by
  intro hΩu R x hx
  let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
  have hgt : g + t • k ∈ U := hδU t htδ
  have hmg := (hU_maps g hg).1
  have hmgt := (hU_maps (g + t • k) hgt).1
  have hxΩ : x ∈ Ω := interior_subset hx
  have hext : ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (u : CompactSmoothMap Ω G), u.extend x = u ⟨x, hxΩ⟩ :=
    fun u ↦ u.extend_apply_of_mem hxΩ
  have hcs : ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (u : CompactSmoothMap Ω G) (v : CompactSmoothMap Ω E)
      (hv : MapsTo (fun y ↦ y + v.extend y) Ω Ω),
      (compShift u v hv) ⟨x, hxΩ⟩ = u.extend (x + v.extend x) := fun u v hv ↦ by
    rw [compShift_apply, ← u.extend_coe]; congr 1; exact congrArg (x + ·) (hext v).symm
  have hgk_ext (r : ℝ) : (g + r • k).1.extend x = g.1.extend x + r • k.1.extend x := by
    rw [hext (g + r • k).1, hext g.1, hext k.1]
    simp only [Submodule.coe_add, Submodule.coe_smul, add_apply, smul_apply]
  have hRx : R.extend x =
      t⁻¹ • ((f + t • h).extend (x + (g + t • k).1.extend x) -
        f.extend (x + g.1.extend x)) - (h.extend (x + g.1.extend x) +
          (compactSmoothDerivCLM hΩ hΩu f).extend (x + g.1.extend x) (k.1.extend x)) := by
    rw [hext R]; dsimp only [R]
    simp only [sub_apply, smul_apply, compShiftDerivCLM_apply, add_apply]
    rw [compShiftTotal_eq_compShift (f + t • h) (g + t • k).1 hmgt,
      compShiftTotal_eq_compShift f g.1 hmg, compShiftTotal_eq_compShift h g.1 hmg,
      compactSmoothEvalBilin_apply,
      compShiftTotal_eq_compShift (compactSmoothDerivCLM hΩ hΩu f) g.1 hmg,
      hcs (f + t • h) (g + t • k).1 hmgt, hcs f g.1 hmg, hcs h g.1 hmg,
      hcs (compactSmoothDerivCLM hΩ hΩu f) g.1 hmg, hext k.1]
  let z : ℝ → E := fun s ↦ x + g.1.extend x + s • (t • k.1.extend x)
  have hz_int : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ interior Ω := fun s hs ↦ by
    have hconv : z s = (1 - s) • (x + g.1.extend x) + s • (x + (g + t • k).1.extend x) := by
      simp only [z, hgk_ext t, smul_add, sub_smul, one_smul]; abel
    rw [hconv]
    exact hΩv.interior ((hU_maps g hg).2 hx) ((hU_maps (g + t • k) hgt).2 hx)
      (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hz_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun r ↦ (f + t • h).extend (z r))
        ((compactSmoothDerivCLM hΩ hΩu (f + t • h)).extend (z s) (t • k.1.extend x)) s := by
    intro s hs; rw [uIcc_of_le zero_le_one] at hs; have hzs := hz_int s hs
    have hΩz : Ω ∈ 𝓝 (z s) :=
      mem_nhds_iff.mpr ⟨interior Ω, interior_subset, isOpen_interior, hzs⟩
    have hfd : HasFDerivAt (f + t • h).extend
        ((compactSmoothDerivCLM hΩ hΩu (f + t • h)).extend (z s)) (z s) := by
      have hw := ((f + t • h).contDiffOn_extend.differentiableOn (by simp) (z s)
        (interior_subset hzs)).hasFDerivWithinAt.hasFDerivAt hΩz
      rwa [extend_compactSmoothDerivCLM hΩ hΩu (f + t • h) (interior_subset hzs)]
    exact hfd.comp_hasDerivAt s (by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id s).smul_const (t • k.1.extend x)).const_add (x + g.1.extend x))
  have hint_A : IntervalIntegrable (fun s ↦ (A s).extend x) volume 0 1 := by
    have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := F) hΩ hΩu
    have hAt_cont : ContinuousOn A (Icc (0 : ℝ) 1) :=
      (hA_cont.add (continuousOn_const (c := A₀))).congr fun s _ ↦
        (sub_add_cancel (A s) A₀).symm
    have hev :=
      (CompactContDiffMap.continuous_eval hΩ hΩu ⟨x, hxΩ⟩).comp_continuousOn hAt_cont
    exact (hev.congr fun s _ ↦
      (A s).extend_coe ⟨x, hxΩ⟩).intervalIntegrable_of_Icc zero_le_one
  have hint_eq : (f + t • h).extend (z 1) - (f + t • h).extend (z 0) =
      t • ∫ s in (0 : ℝ)..1, (A s).extend x := by
    have hderiv_eq : ∀ s ∈ Icc (0 : ℝ) 1,
        (compactSmoothDerivCLM hΩ hΩu (f + t • h)).extend (z s) (t • k.1.extend x) =
          t • (A s).extend x := fun s hs ↦ by
      have hst : s * t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right] at htδ ⊢
        calc ‖s * t‖ = |s| * |t| := by rw [Real.norm_eq_abs, abs_mul]
          _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
              (abs_nonneg t)
          _ = |t| := one_mul _
          _ < δ := by simpa [Real.norm_eq_abs] using htδ
      have hmgst := (hU_maps (g + (s * t) • k) (hδU _ hst)).1
      have hzs_eq : z s = x + (g + (s * t) • k).1.extend x := by
        simp only [z, hgk_ext (s * t), smul_smul, add_assoc]
      have hAsx : (A s).extend x =
          (compactSmoothDerivCLM hΩ hΩu (f + t • h)).extend (z s) (k.1.extend x) := by
        rw [hext (A s), hA_def s, compactSmoothEvalBilin_apply,
          compShiftTotal_eq_compShift (compactSmoothDerivCLM hΩ hΩu (f + t • h))
            (g + (s * t) • k).1 hmgst,
          hcs (compactSmoothDerivCLM hΩ hΩu (f + t • h)) (g + (s * t) • k).1 hmgst,
          ← hzs_eq, ← hext k.1]
      rw [map_smul, hAsx]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hz_deriv
      ((hint_A.smul t).congr fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        exact (hderiv_eq s (Ioc_subset_Icc_self hs)).symm)
    have hcongr : (∫ s in (0 : ℝ)..1,
        (compactSmoothDerivCLM hΩ hΩu (f + t • h)).extend (z s) (t • k.1.extend x)) =
        ∫ s in (0 : ℝ)..1, t • (A s).extend x :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs; exact hderiv_eq s hs
    exact hftc.symm.trans (hcongr.trans (intervalIntegral.integral_smul t _))
  have hz1 : z 1 = x + (g + t • k).1.extend x := by simp only [z, hgk_ext t, one_smul, add_assoc]
  have hz0 : (f + t • h).extend (z 0) =
      f.extend (x + g.1.extend x) + t • h.extend (x + g.1.extend x) := by
    have hz0eq : z 0 = x + g.1.extend x := by simp only [z, zero_smul, add_zero]
    rw [hz0eq, (f + t • h).extend_apply_of_mem (hmg hxΩ)]
    simp only [add_apply, smul_apply]
    rw [← f.extend_apply_of_mem (hmg hxΩ), ← h.extend_apply_of_mem (hmg hxΩ)]
  have hA0x : A₀.extend x =
      (compactSmoothDerivCLM hΩ hΩu f).extend (x + g.1.extend x) (k.1.extend x) := by
    rw [hext A₀, hA0_def, compactSmoothEvalBilin_apply,
      compShiftTotal_eq_compShift (compactSmoothDerivCLM hΩ hΩu f) g.1 hmg,
      hcs (compactSmoothDerivCLM hΩ hΩu f) g.1 hmg, ← hext k.1]
  have hsplit : (f + t • h).extend (x + (g + t • k).1.extend x) -
      f.extend (x + g.1.extend x) =
      t • ((∫ s in (0 : ℝ)..1, (A s).extend x) + h.extend (x + g.1.extend x)) := by
    rw [← hz1, ← sub_add_sub_cancel _ ((f + t • h).extend (z 0)), hint_eq, hz0,
      add_sub_cancel_left, ← smul_add]
  rw [hRx, hsplit, smul_smul, inv_mul_cancel₀ ht0, one_smul, ← hA0x]
  have hq_ext (s : ℝ) : (A s - A₀).extend x = (A s).extend x - A₀.extend x := by
    rw [hext (A s - A₀), hext (A s), hext A₀]; simp only [sub_apply]
  simp_rw [hq_ext, intervalIntegral.integral_sub hint_A intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul]; abel

private theorem hasDirectionalDerivAt_compShiftTotal
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) {U : Set S}
    (hU : @IsOpen S (@instTopologicalSpaceSubtype _ _
      (CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi))) U)
    (hU_maps : ∀ g ∈ U, MapsTo (fun x ↦ x + g.1.extend x) Ω Ω ∧
      MapsTo (fun x ↦ x + g.1.extend x) (interior Ω) (interior Ω))
    {f : CompactSmoothMap Ω F} {g : S} (hg : g ∈ U) :
    let hΩu := uniqueDiffOn_convex hΩv hΩi
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    BastianiDiff.HasDirectionalDerivAt
      (fun p : CompactSmoothMap Ω F × S ↦ compShiftTotal F Ω (p.1, p.2.1))
      (compShiftDerivCLM F hΩ hΩu S (f, g)) (f, g) := by
  intro hΩu _ _
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := F) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω F) := CompactContDiffMap.continuousSMul hΩ hΩu
  have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E) hΩ hΩu
  have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) := CompactContDiffMap.continuousSMul hΩ hΩu
  rw [BastianiDiff.hasDirectionalDerivAt_iff_tendsto]
  intro ⟨h, k⟩
  have hcurve_cont : Continuous (fun r : ℝ ↦ g + r • k) :=
    continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨δ, hδpos, hδU_sub⟩ := (Metric.mem_nhds_iff (x := (0 : ℝ))).mp
    ((hU.preimage hcurve_cont).mem_nhds
      (by simpa only [Set.mem_preimage, zero_smul, add_zero] using hg))
  have hδU : ∀ r ∈ Metric.ball (0 : ℝ) δ, g + r • k ∈ U := fun _ hr ↦ hδU_sub hr
  rw [tendsto_compactSmoothMap_iff hΩ hΩu]
  intro m ε hε
  let A₀ : CompactSmoothMap Ω F :=
    compactSmoothEvalBilin
      (compShiftTotal (E →L[ℝ] F) Ω (compactSmoothDerivCLM hΩ hΩu f, g.1)) k.1
  let A : ℝ → ℝ → CompactSmoothMap Ω F := fun t s ↦
    compactSmoothEvalBilin (compShiftTotal (E →L[ℝ] F) Ω
      (compactSmoothDerivCLM hΩ hΩu (f + t • h), (g + (s * t) • k).1)) k.1
  have hA_cont : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 p.2 - A₀)
      (Metric.ball 0 δ ×ˢ Icc 0 1) :=
    continuousOn_compShiftDerivIntegrand hΩ hΩv hΩi S hU_maps (f := f) (h := h) hδU A₀
  have hA0 : ∀ s ∈ Icc (0 : ℝ) 1, A 0 s = A₀ := fun s _ ↦ by
    dsimp only [A, A₀]; rw [mul_zero, zero_smul, zero_smul, add_zero, add_zero]
  have hev0 := eventually_derivNorm_le_of_continuousOn_ball_Icc hΩ hΩu m hδpos
    (half_pos hε) A A₀ hA_cont hA0
  filter_upwards [nhdsWithin_le_nhds hev0, self_mem_nhdsWithin] with
      t ⟨htδ, hbound⟩ (ht0 : t ≠ 0)
  let R : CompactSmoothMap Ω F :=
    t⁻¹ • (compShiftTotal F Ω (f + t • h, (g + t • k).1) - compShiftTotal F Ω (f, g.1)) -
      compShiftDerivCLM F hΩ hΩu S (f, g) (h, k)
  let q : ℝ → CompactSmoothMap Ω F := fun s ↦ A t s - A₀
  have hts : ContinuousOn (fun s : ℝ ↦ (t, s)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.prodMk continuousOn_id
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) 1) := by
    change ContinuousOn ((fun p : ℝ × ℝ ↦ A p.1 p.2 - A₀) ∘ fun s : ℝ ↦ (t, s)) (Icc 0 1)
    exact hA_cont.comp hts fun s hs ↦ ⟨htδ, hs⟩
  have hR_eq := hasDirectionalDerivAt_compShiftTotal_eq hΩ hΩv hΩi S hU_maps ht0 htδ
    hδU hg A₀ rfl (A t) (fun _ ↦ rfl) hq_cont
  change CompactContDiffMap.derivNorm m R < ε
  exact (derivNorm_le_of_eq_intervalIntegral_interior (R := R) (q := q) hΩ hΩv hΩi hq_cont
    hbound hR_eq (half_pos hε).le).trans_lt (half_lt_self hε)

private theorem contDiffOnNat_compShiftTotal
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) {U : Set S}
    (hU : @IsOpen S (@instTopologicalSpaceSubtype _ _
      (CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi))) U)
    (hU_maps : ∀ g ∈ U, MapsTo (fun x ↦ x + g.1.extend x) Ω Ω ∧
      MapsTo (fun x ↦ x + g.1.extend x) (interior Ω) (interior Ω)) :
    ∀ (m : ℕ) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F],
      let hΩu := uniqueDiffOn_convex hΩv hΩi
      let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
      let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
      BastianiDiff.ContDiffOnNat m
        (fun p : CompactSmoothMap Ω F × S ↦ compShiftTotal F Ω (p.1, p.2.1))
        (Set.univ ×ˢ U)
  | 0, F, _, _, _ => by
    intro hΩu _ _; rw [BastianiDiff.contDiffOnNat_zero]
    exact (continuousOn_compShiftTotal hΩ hΩu).comp
      ((continuous_fst (X := CompactSmoothMap Ω F) (Y := S)).prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousOn
      fun p hp ↦ ⟨trivial, (hU_maps p.2 hp.2).1⟩
  | m + 1, F, _, _, _ => by
    intro hΩu _ _; rw [BastianiDiff.contDiffOnNat_succ]
    have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := F) hΩ hΩu
    have _ : ContinuousSMul ℝ (CompactSmoothMap Ω F) := CompactContDiffMap.continuousSMul hΩ hΩu
    have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E) hΩ hΩu
    have _ : ContinuousSMul ℝ (CompactSmoothMap Ω E) := CompactContDiffMap.continuousSMul hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω (E →L[ℝ] F)) :=
      CompactContDiffMap.topology hΩ hΩu
    have _ := CompactContDiffMap.isTopologicalAddGroup (m := ⊤) (F := E →L[ℝ] F) hΩ hΩu
    have _ : ContinuousSMul ℝ (CompactSmoothMap Ω (E →L[ℝ] F)) :=
      CompactContDiffMap.continuousSMul hΩ hΩu
    have _ : PolynormableSpace ℝ (CompactSmoothMap Ω F) :=
      (isFrechetSpace_compactContDiffMap hΩ hΩv hΩi).polynormableSpace
    have hcont : ContinuousOn (fun p : CompactSmoothMap Ω F × S ↦
        compShiftTotal F Ω (p.1, p.2.1)) (Set.univ ×ˢ U) :=
      (continuousOn_compShiftTotal hΩ hΩu).comp ((continuous_fst (X := CompactSmoothMap Ω F)
        (Y := S)).prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        fun p hp ↦ ⟨trivial, (hU_maps p.2 hp.2).1⟩
    refine ⟨hcont, compShiftDerivCLM F hΩ hΩu S,
      fun p hp ↦ hasDirectionalDerivAt_compShiftTotal hΩ hΩv hΩi S hU hU_maps hp.2, ?_⟩
    have ih₁ : BastianiDiff.ContDiffOn (m : ℕ∞)
        (fun p : CompactSmoothMap Ω F × S ↦ compShiftTotal F Ω (p.1, p.2.1))
        (Set.univ ×ˢ U) := BastianiDiff.contDiffOn_nat_iff.mpr
      (contDiffOnNat_compShiftTotal hΩ hΩv hΩi S hU hU_maps m F)
    have ih₂ : BastianiDiff.ContDiffOn (m : ℕ∞)
        (fun p : CompactSmoothMap Ω (E →L[ℝ] F) × S ↦
          compShiftTotal (E →L[ℝ] F) Ω (p.1, p.2.1)) (Set.univ ×ˢ U) :=
      BastianiDiff.contDiffOn_nat_iff.mpr
        (contDiffOnNat_compShiftTotal hΩ hΩv hΩi S hU hU_maps m (E →L[ℝ] F))
    let L₁ : ((CompactSmoothMap Ω F × S) × (CompactSmoothMap Ω F × S)) →L[ℝ]
        (CompactSmoothMap Ω F × S) :=
      { toLinearMap := (LinearMap.fst ℝ (CompactSmoothMap Ω F) S).comp
            (LinearMap.snd ℝ _ _) |>.prod
          ((LinearMap.snd ℝ (CompactSmoothMap Ω F) S).comp (LinearMap.fst ℝ _ _))
        cont := (continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst) }
    let L₂ : ((CompactSmoothMap Ω F × S) × (CompactSmoothMap Ω F × S)) →L[ℝ]
        (CompactSmoothMap Ω (E →L[ℝ] F) × S) :=
      { toLinearMap := ((compactSmoothDerivCLM hΩ hΩu).toLinearMap.comp
            ((LinearMap.fst ℝ (CompactSmoothMap Ω F) S).comp (LinearMap.fst ℝ _ _))) |>.prod
          ((LinearMap.snd ℝ (CompactSmoothMap Ω F) S).comp (LinearMap.fst ℝ _ _))
        cont := ((compactSmoothDerivCLM hΩ hΩu).continuous.comp
          (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst) }
    let L₃ : ((CompactSmoothMap Ω F × S) × (CompactSmoothMap Ω F × S)) →L[ℝ]
        CompactSmoothMap Ω E :=
      { toLinearMap := S.subtype.comp ((LinearMap.snd ℝ _ S).comp (LinearMap.snd ℝ _ _))
        cont := continuous_subtype_val.comp (continuous_snd.comp continuous_snd) }
    have h₁ : BastianiDiff.ContDiffOn (m : ℕ∞)
        (fun q : (CompactSmoothMap Ω F × S) × (CompactSmoothMap Ω F × S) ↦
          compShiftTotal F Ω (q.2.1, q.1.2.1)) ((Set.univ ×ˢ U) ×ˢ Set.univ) :=
      ih₁.comp_clm L₁ fun _ hq ↦ ⟨trivial, hq.1.2⟩
    have h₂_left : BastianiDiff.ContDiffOn (m : ℕ∞)
        (fun q : (CompactSmoothMap Ω F × S) × (CompactSmoothMap Ω F × S) ↦
          compShiftTotal (E →L[ℝ] F) Ω (compactSmoothDerivCLM hΩ hΩu q.1.1, q.1.2.1))
        ((Set.univ ×ˢ U) ×ˢ Set.univ) := ih₂.comp_clm L₂ fun _ hq ↦ ⟨trivial, hq.1.2⟩
    have h₂ := ((contDiff_compactSmoothEvalBilin hΩ hΩu).contDiffOn.of_le le_top).comp
      (h₂_left.prodMk (BastianiDiff.ContDiffOn.clm L₃))
      ((isOpen_univ.prod hU).prod isOpen_univ) isOpen_univ (mapsTo_univ _ _)
    exact BastianiDiff.contDiffOn_nat_iff.mp (h₁.add h₂)

/-- **Bastiani $C^\infty$ smoothness of composition** `(f, g) ↦ f ∘ (id_Ω + g)` on
`Set.univ ×ˢ U` for any submodule `S ≤ CompactSmoothMap Ω E` and open subset `U ⊆ S` whose
elements satisfy `MapsTo (id + g.extend) Ω Ω` and `MapsTo (id + g.extend) (interior Ω)
(interior Ω)`. -/
theorem contDiffOn_compShiftTotal_submodule
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ω : Set E} (hΩ : IsCompact Ω) (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty)
    (S : Submodule ℝ (CompactSmoothMap Ω E)) {U : Set S}
    (hU : @IsOpen S
      (@instTopologicalSpaceSubtype _ _
        (CompactContDiffMap.topology hΩ (uniqueDiffOn_convex hΩv hΩi))) U)
    (hU_maps : ∀ g ∈ U, MapsTo (fun x ↦ x + g.1.extend x) Ω Ω ∧
      MapsTo (fun x ↦ x + g.1.extend x) (interior Ω) (interior Ω)) :
    let hΩu := uniqueDiffOn_convex hΩv hΩi
    let _ : TopologicalSpace (CompactSmoothMap Ω F) := CompactContDiffMap.topology hΩ hΩu
    let _ : TopologicalSpace (CompactSmoothMap Ω E) := CompactContDiffMap.topology hΩ hΩu
    BastianiDiff.ContDiffOn ⊤
      (fun p : CompactSmoothMap Ω F × S ↦ compShiftTotal F Ω (p.1, p.2.1))
      (Set.univ ×ˢ U) := by
  intro hΩu _ _; rw [BastianiDiff.contDiffOn_iff]; intro m _
  exact contDiffOnNat_compShiftTotal hΩ hΩv hΩi S hU hU_maps m F

end CompositionSmoothness

end Papers.arxiv_2207_11141
