module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Hong, "On several properties of
   uniformly optimal search plans", arXiv:2206.06450 (v2), https://arxiv.org/abs/2206.06450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.OptimalSearch.Defs
public import PaperLib.Optimization.OptimalSearch.Stone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Properties of Uniformly Optimal Search Plans

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
main properties of uniformly optimal stationary search plans established in Section 3 of Liang
Hong (2022), *On several properties of uniformly optimal search plans* (`arXiv:2206.06450v2`),
together with the sharp repaired hypotheses needed for full mathematical validity:

1. **Asymptotic certainty of detection** (`Papers.«arxiv-2206.06450».theorem_3_1`,
   `Papers.«arxiv-2206.06450».theorem_3_1_expDetection`): under regular and exhaustive detection
   with unbounded cumulative effort `E T → ∞`, the detection probability of the Stone search plan
   converges to `1` as `T → ∞`.
2. **Spatial constancy and non-constancy of the posterior target density**
   (`Papers.«arxiv-2206.06450».theorem_3_2_i`, `Papers.«arxiv-2206.06450».theorem_3_2_i_one_sub`,
   `Papers.«arxiv-2206.06450».theorem_3_2_i_const`, `Papers.«arxiv-2206.06450».theorem_3_2_ii_iff`,
   `Papers.«arxiv-2206.06450».theorem_3_2_ii_of_nonconst_compl`,
   `Papers.«arxiv-2206.06450».theorem_3_2_ii_connected`): for homogeneous exponential detection,
   the normalized posterior density is spatially constant across the searched region `D_T`,
   while outside `D_T` it fails to be constant whenever the prior density is non-constant on
   `X \ D_T` (in particular, whenever `X` is preconnected of infinite Lebesgue measure and `π` is
   continuous and non-constant on `X`).
3. **Flattening, spreading, and pointwise vanishing of the posterior density**
   (`Papers.«arxiv-2206.06450».theorem_3_3_flattening_max`,
   `Papers.«arxiv-2206.06450».theorem_3_3_plateau_antitone`,
   `Papers.«arxiv-2206.06450».theorem_3_3_spreading`,
   `Papers.«arxiv-2206.06450».theorem_3_3_searchedRegion_tendsto_top`,
   `Papers.«arxiv-2206.06450».theorem_3_3_uniform_bound`,
   `Papers.«arxiv-2206.06450».theorem_3_3_vanishing`): under infinite positive-support measure
   `volume {x ∈ X | 0 < π x} = ⊤` and `E T → ∞`, the posterior plateau achieves the global
   maximum on `X`, decreases monotonically in `T`, the searched region `D_T` expands monotonically
   with measure tending to `⊤`, the posterior density is bounded above by `(volume D_T)⁻¹`, and
   `π_T x → 0` pointwise on `X`.
4. **Uniformity of additional effort on the searched region**
   (`Papers.«arxiv-2206.06450».theorem_3_4`, `Papers.«arxiv-2206.06450».theorem_3_4_const`,
   `Papers.«arxiv-2206.06450».theorem_3_4_pieces`): for homogeneous exponential detection,
   additional search effort over `[T, T + t]` is spatially uniform across `D_T` and admits an
   explicit three-piece decomposition across `D_T`, `D_{T + t} \ D_T`, and `X \ D_{T + t}`.

## Source correspondence

Read against `MOR2022-035_Rv1.tex` (Section 3):

- `\label{thm:3.1}`: `Papers.«arxiv-2206.06450».theorem_3_1`,
  `Papers.«arxiv-2206.06450».theorem_3_1_expDetection`.
- `\label{thm:3.2}`: `Papers.«arxiv-2206.06450».theorem_3_2_i`,
  `Papers.«arxiv-2206.06450».theorem_3_2_i_one_sub`,
  `Papers.«arxiv-2206.06450».theorem_3_2_i_const`,
  `Papers.«arxiv-2206.06450».theorem_3_2_ii_iff`,
  `Papers.«arxiv-2206.06450».theorem_3_2_ii_of_nonconst_compl`,
  `Papers.«arxiv-2206.06450».theorem_3_2_ii_connected`.
- `\label{thm:3.3}`: `Papers.«arxiv-2206.06450».theorem_3_3_flattening_max`,
  `Papers.«arxiv-2206.06450».theorem_3_3_plateau_antitone`,
  `Papers.«arxiv-2206.06450».theorem_3_3_spreading`,
  `Papers.«arxiv-2206.06450».theorem_3_3_searchedRegion_tendsto_top`,
  `Papers.«arxiv-2206.06450».theorem_3_3_uniform_bound`,
  `Papers.«arxiv-2206.06450».theorem_3_3_vanishing`.
- `\label{thm:3.4}`: `Papers.«arxiv-2206.06450».theorem_3_4`,
  `Papers.«arxiv-2206.06450».theorem_3_4_const`,
  `Papers.«arxiv-2206.06450».theorem_3_4_pieces`.

## Formalization notes

See `README.md#formalization-notes` (Items 1–4) for the missing or unnormalized hypotheses in
Theorems 3.1, 3.2(i)–(ii), and 3.3 repaired in `theorem_3_1`, `theorem_3_2_i`,
`theorem_3_2_ii_iff`, and `theorem_3_3_vanishing` and witnessed in `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2206_06450

open Filter MeasureTheory Set Optimization
open scoped Topology

/-! ### Private helpers -/

private theorem mem_searchedRegion_exp_iff {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (α : ℝ)
    (π : EuclideanSpace ℝ (Fin n) → ℝ) (E : ℝ → ℝ) (T : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ searchedRegion X volume (expDetectionDeriv α) π E T ↔
      x ∈ X ∧ invTotalEffort X volume (expDetectionDeriv α) π (E T) ≤ α * π x := by
  rw [mem_searchedRegion_iff, marginalAttractiveness_apply, expDetectionDeriv_apply]
  simp only [mul_zero, Real.exp_zero, mul_one, mul_comm (π x) α]

private theorem stoneSearchPlan_isAllocation {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)]
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ}
    (hπ : IsTargetPDF X μ π) (E : ℝ → ℝ) (T : ℝ) :
    IsAllocation X μ (fun x ↦ stoneSearchPlan X μ dy π E x T) := by
  rcases le_or_gt (E T) 0 with hET | hET
  · have hzero : (fun x ↦ stoneSearchPlan X μ dy π E x T) = 0 :=
      funext fun x ↦ stoneSearchPlan_apply_nonpos hET
    rw [hzero]
    exact isAllocation_zero X μ
  · have hfun : (fun x ↦ stoneSearchPlan X μ dy π E x T) =
        fun x ↦ invMarginalAttractiveness dy π x (invTotalEffort X μ dy π (E T)) :=
      funext fun x ↦ stoneSearchPlan_apply_pos hET
    rw [hfun, isAllocation_iff]
    have hlam : 0 < invTotalEffort X μ dy π (E T) := invTotalEffort_pos hX hd hπ hET
    exact ⟨aestronglyMeasurable_invMarginalAttractiveness hX hd hπ hlam,
      fun x _ ↦ invMarginalAttractiveness_nonneg dy π x _,
      integrableOn_invMarginalAttractiveness hX hd hπ hlam⟩

private theorem posteriorDenom_stoneSearchPlan_pos_of_pos {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π) {E : ℝ → ℝ} {T : ℝ}
    (hET : 0 < E T) :
    0 < posteriorDenom X volume (expDetection α) π
      (stoneSearchPlan X volume (expDetectionDeriv α) π E) T := by
  have hd := isRegularDetection_expDetection X hα
  have hlam : 0 < invTotalEffort X volume (expDetectionDeriv α) π (E T) :=
    invTotalEffort_pos hX hd hπ hET
  have halloc : IsAllocation X volume
      (fun x ↦ stoneSearchPlan X volume (expDetectionDeriv α) π E x T) := by
    have hfun : (fun x ↦ stoneSearchPlan X volume (expDetectionDeriv α) π E x T) =
        fun x ↦ invMarginalAttractiveness (expDetectionDeriv α) π x
          (invTotalEffort X volume (expDetectionDeriv α) π (E T)) :=
      funext fun x ↦ stoneSearchPlan_apply_pos hET
    rw [hfun, isAllocation_iff]
    exact ⟨aestronglyMeasurable_invMarginalAttractiveness hX hd hπ hlam,
      fun x _ ↦ invMarginalAttractiveness_nonneg (expDetectionDeriv α) π x _,
      integrableOn_invMarginalAttractiveness hX hd hπ hlam⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 - expDetection α x (stoneSearchPlan X volume (expDetectionDeriv α) π E x T)) * π x
  have hg_int : Integrable g (volume.restrict X) :=
    (hπ.integrableOn.sub (detectionProb_integrableOn hX hd hπ halloc)).congr_fun
      (fun x _ ↦ by dsimp [g]; ring) hX
  have hg_nn : 0 ≤ᵐ[volume.restrict X] g := by
    refine ae_restrict_of_forall_mem hX fun x hx ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr (hd.le_one hx (halloc.nonneg hx))) (hπ.nonneg hx)
  rw [posteriorDenom_def, integral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
  have hsub : {x | 0 < π x} ∩ X ⊆ Function.support g := by
    intro x ⟨hπ_pos, hx⟩
    have hlt : expDetection α x (stoneSearchPlan X volume (expDetectionDeriv α) π E x T) < 1 :=
      hd.lt_one hx (halloc.nonneg hx)
    exact (mul_pos (sub_pos.mpr hlt) hπ_pos).ne'
  have hae_eq : ({x | 0 < π x} : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume.restrict X]
      ({x | 0 < π x} ∩ X : Set (EuclideanSpace ℝ (Fin n))) := by
    filter_upwards [ae_restrict_mem hX] with x hx
    simp [hx]
  have hpos_inter : 0 < (volume.restrict X) ({x | 0 < π x} ∩ X) := by
    rw [← measure_congr hae_eq]
    exact hπ.measure_restrict_pos_of_pos
  exact hpos_inter.trans_le (measure_mono hsub)

private theorem integrableOn_min_one_div {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun x ↦ min 1 (α * π x / lam)) X volume := by
  simp_rw [div_eq_mul_inv]
  refine Integrable.mono' ((hπ.integrableOn.const_mul α).mul_const lam⁻¹)
    (aestronglyMeasurable_const.inf ((hπ.aestronglyMeasurable.const_mul α).mul_const lam⁻¹)) ?_
  refine ae_restrict_of_forall_mem hX fun x hx ↦ ?_
  have hdiv_nn : 0 ≤ α * π x * lam⁻¹ :=
    mul_nonneg (mul_nonneg hα.le (hπ.nonneg hx)) (inv_nonneg.mpr hlam.le)
  rw [Real.norm_of_nonneg (le_min zero_le_one hdiv_nn)]
  exact min_le_right 1 _

private theorem posteriorDenom_stoneSearchPlan_exp_eq {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π) {E : ℝ → ℝ} {T : ℝ}
    (hET : 0 < E T) :
    posteriorDenom X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T =
      (invTotalEffort X volume (expDetectionDeriv α) π (E T) / α) *
        ∫ x in X, min 1
          (α * π x / invTotalEffort X volume (expDetectionDeriv α) π (E T)) ∂volume := by
  let lam : ℝ := invTotalEffort X volume (expDetectionDeriv α) π (E T)
  have hd := isRegularDetection_expDetection X hα
  have hlam : 0 < lam := invTotalEffort_pos hX hd hπ hET
  rw [posteriorDenom_def, ← integral_const_mul]
  refine setIntegral_congr_fun hX fun x hx ↦ ?_
  rw [stoneSearchPlan_apply_pos hET, invMarginalAttractiveness_expDetection hα (hπ.nonneg hx) hlam]
  split_ifs with hle
  · have hπ_pos : 0 < π x := pos_of_mul_pos_left (by linarith) hα.le
    rw [expDetection_apply]
    have hexp_arg : -α * ((-Real.log lam + Real.log (α * π x)) / α) =
        Real.log (lam / (α * π x)) := by
      rw [Real.log_div hlam.ne' (by positivity)]
      field_simp
      ring
    rw [hexp_arg, Real.exp_log (div_pos hlam (by positivity))]
    have hmin : min 1 (α * π x / lam) = 1 := min_eq_left ((one_le_div hlam).mpr hle)
    rw [hmin]
    dsimp [lam]
    field_simp
    ring
  · have hlt : α * π x < lam := not_le.mp hle
    rw [expDetection_apply, mul_zero, Real.exp_zero, sub_self, sub_zero, one_mul]
    have hmin : min 1 (α * π x / lam) = α * π x / lam :=
      min_eq_right ((div_lt_one hlam).mpr hlt).le
    rw [hmin]
    dsimp [lam] at hlam ⊢
    field_simp

private theorem exists_measurable_searchedRegion {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π) {E : ℝ → ℝ} {T : ℝ}
    (hET : 0 < E T) :
    ∃ D' : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet D' ∧ D' ⊆ X ∧
      (searchedRegion X volume (expDetectionDeriv α) π E T :
        Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] D' ∧
      (∀ᵐ x ∂(volume.restrict D'),
        invTotalEffort X volume (expDetectionDeriv α) π (E T) ≤ α * π x) ∧
      volume D' < ⊤ := by
  let lam : ℝ := invTotalEffort X volume (expDetectionDeriv α) π (E T)
  have hd := isRegularDetection_expDetection X hα
  have hlam : 0 < lam := invTotalEffort_pos hX hd hπ hET
  let πt : EuclideanSpace ℝ (Fin n) → ℝ := hπ.aestronglyMeasurable.mk π
  have hπt_meas : Measurable πt := hπ.aestronglyMeasurable.measurable_mk
  have hπt_ae : π =ᵐ[volume.restrict X] πt := hπ.aestronglyMeasurable.ae_eq_mk
  have hπt_int : Integrable πt (volume.restrict X) :=
    hπ.integrableOn.congr hπt_ae
  let D' : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ X | lam ≤ α * πt x}
  have hD'_meas : MeasurableSet D' :=
    hX.inter (measurableSet_le measurable_const (measurable_const.mul hπt_meas))
  have hD'_sub : D' ⊆ X := fun _ hx ↦ hx.1
  have hae_X : ∀ᵐ x ∂volume, x ∈ X → π x = πt x := ae_imp_of_ae_restrict hπt_ae
  have hae_sets : (searchedRegion X volume (expDetectionDeriv α) π E T :
      Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume] D' := by
    filter_upwards [hae_X] with x hx_imp
    rw [mem_searchedRegion_exp_iff]
    simp only [mem_ofPred_eq, D']
    constructor
    · rintro ⟨hx, hle⟩
      exact ⟨hx, hx_imp hx ▸ hle⟩
    · rintro ⟨hx, hle⟩
      exact ⟨hx, (hx_imp hx).symm ▸ hle⟩
  have hae_D' : ∀ᵐ x ∂(volume.restrict D'), lam ≤ α * π x := by
    filter_upwards [ae_restrict_mem hD'_meas, ae_restrict_of_ae hae_X] with x hxD' hx_imp
    rw [hx_imp hxD'.1]
    exact hxD'.2
  have hc : 0 < lam / α := div_pos hlam hα
  have hsub : D' ⊆ {x | lam / α ≤ πt x} ∩ X := by
    intro x ⟨hx, hle⟩
    exact ⟨(div_le_iff₀ hα).mpr (by linarith), hx⟩
  have hlt_top : volume D' < ⊤ := by
    calc
      volume D' ≤ volume ({x | lam / α ≤ πt x} ∩ X) := measure_mono hsub
      _ = (volume.restrict X) {x | lam / α ≤ πt x} := (Measure.restrict_apply' hX).symm
      _ < ⊤ := hπt_int.measure_ge_lt_top hc
  exact ⟨D', hD'_meas, hD'_sub, hae_sets, hae_D', hlt_top⟩

private theorem measure_searchedRegion_lt_top {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π) {E : ℝ → ℝ} {T : ℝ}
    (hET : 0 < E T) :
    volume (searchedRegion X volume (expDetectionDeriv α) π E T) < ⊤ := by
  obtain ⟨D', _, _, hae_sets, _, hlt_top⟩ :=
    exists_measurable_searchedRegion hX hα hπ hET
  rwa [measure_congr hae_sets]

/-! ### 1. Asymptotic certainty of detection -/

/-- Under regular and exhaustive detection and unbounded cumulative effort `E T → ∞`, the
detection probability of the Stone search plan converges to `1` as `T → ∞`. -/
theorem theorem_3_1 {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X)
    {d dy : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hd : IsRegularDetection X d dy)
    (hd_exh : IsExhaustiveDetection X d) {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsTargetPDF X volume π) {E : ℝ → ℝ} (hE_tend : Tendsto E atTop atTop) :
    Tendsto
      (fun T ↦ detectionProb X volume d π (fun x ↦ stoneSearchPlan X volume dy π E x T))
      atTop (𝓝 1) := by
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun T x ↦ d x (stoneSearchPlan X volume dy π E x T) * π x
  have hmeas : ∀ᶠ T in atTop, AEStronglyMeasurable (F T) (volume.restrict X) := by
    refine Eventually.of_forall fun T ↦ ?_
    exact (detectionProb_integrableOn hX hd hπ
      (stoneSearchPlan_isAllocation hX hd hπ E T)).aestronglyMeasurable
  have hbound : ∀ᶠ T in atTop, ∀ᵐ x ∂(volume.restrict X), ‖F T x‖ ≤ π x := by
    refine Eventually.of_forall fun T ↦ ae_restrict_of_forall_mem hX fun x hx ↦ ?_
    have hf_nn : 0 ≤ stoneSearchPlan X volume dy π E x T :=
      stoneSearchPlan_nonneg X volume dy π E x T
    have hd_nn : 0 ≤ d x (stoneSearchPlan X volume dy π E x T) := hd.nonneg hx hf_nn
    have hd_le : d x (stoneSearchPlan X volume dy π E x T) ≤ 1 := hd.le_one hx hf_nn
    have hπ_nn : 0 ≤ π x := hπ.nonneg hx
    rw [Real.norm_of_nonneg (mul_nonneg hd_nn hπ_nn)]
    nlinarith
  have hlam_tend : Tendsto (fun T ↦ invTotalEffort X volume dy π (E T)) atTop (𝓝 0) :=
    (tendsto_invTotalEffort_atTop hX hd hπ).comp hE_tend
  have hlim : ∀ᵐ x ∂(volume.restrict X), Tendsto (fun T ↦ F T x) atTop (𝓝 (π x)) := by
    refine ae_restrict_of_forall_mem hX fun x hx ↦ ?_
    rcases eq_or_lt_of_le (hπ.nonneg hx) with hπ0 | hπ_pos
    · have hzero : (fun T ↦ F T x) = fun _ ↦ π x := by
        ext T
        simp [F, ← hπ0]
      rw [hzero]
      exact tendsto_const_nhds
    · have hlam_within :
          Tendsto (fun T ↦ invTotalEffort X volume dy π (E T)) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hlam_tend, ?_⟩
        filter_upwards [hE_tend (Ioi_mem_atTop (0 : ℝ))] with T hET
        exact invTotalEffort_pos hX hd hπ hET
      have hy_tend :
          Tendsto (fun T ↦ invMarginalAttractiveness dy π x (invTotalEffort X volume dy π (E T)))
            atTop atTop :=
        (tendsto_invMarginalAttractiveness_nhdsWithin_zero hd hx hπ_pos).comp hlam_within
      have hplan_tend :
          Tendsto (fun T ↦ stoneSearchPlan X volume dy π E x T) atTop atTop := by
        refine hy_tend.congr' ?_
        filter_upwards [hE_tend (Ioi_mem_atTop (0 : ℝ))] with T hET
        exact (stoneSearchPlan_apply_pos hET).symm
      have hd_tend :
          Tendsto (fun T ↦ d x (stoneSearchPlan X volume dy π E x T)) atTop (𝓝 1) :=
        (hd_exh.tendsto hx).comp hplan_tend
      simpa [F] using hd_tend.mul_const (π x)
  have htend := tendsto_integral_filter_of_dominated_convergence π
    hmeas hbound hπ.integrableOn hlim
  rw [hπ.integral_eq_one] at htend
  simp_rw [detectionProb_def]
  exact htend

/-- For homogeneous exponential detection `expDetection α` (`α > 0`), exhaustiveness holds
automatically, so the detection probability of the Stone search plan converges to `1` as
`T → ∞` whenever `E T → ∞`. -/
theorem theorem_3_1_expDetection {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} (hE_tend : Tendsto E atTop atTop) :
    Tendsto
      (fun T ↦ detectionProb X volume (expDetection α) π
        (fun x ↦ stoneSearchPlan X volume (expDetectionDeriv α) π E x T))
      atTop (𝓝 1) :=
  theorem_3_1 hX (isRegularDetection_expDetection X hα)
    (isExhaustiveDetection_expDetection X hα) hπ hE_tend

/-! ### 2. Spatial constancy and non-constancy of the posterior density -/

/-- For homogeneous exponential detection `expDetection α` (`α > 0`) and `E T > 0`, the
normalized posterior density at any `x ∈ searchedRegion X volume (expDetectionDeriv α) π E T`
equals `(invTotalEffort X volume (expDetectionDeriv α) π (E T) / α) / posteriorDenom ...`. -/
theorem theorem_3_2_i {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X)
    {α : ℝ} (hα : 0 < α) {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} {T : ℝ} (hET : 0 < E T) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ searchedRegion X volume (expDetectionDeriv α) π E T) :
    posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x =
      (invTotalEffort X volume (expDetectionDeriv α) π (E T) / α) /
        posteriorDenom X volume (expDetection α) π
          (stoneSearchPlan X volume (expDetectionDeriv α) π E) T :=
  posteriorDensity_stoneSearchPlan_eq_on_searched_expDetection hX hα hπ hET hx

/-- Normalized posterior density formula on the searched region expressed in terms of
`1 - detectionProb`. -/
theorem theorem_3_2_i_one_sub {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} {T : ℝ} (hET : 0 < E T) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ searchedRegion X volume (expDetectionDeriv α) π E T) :
    posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x =
      (invTotalEffort X volume (expDetectionDeriv α) π (E T) / α) /
        (1 - detectionProb X volume (expDetection α) π
          (fun y ↦ stoneSearchPlan X volume (expDetectionDeriv α) π E y T)) := by
  rw [theorem_3_2_i hX hα hπ hET hx, posteriorDenom_def,
    one_sub_detectionProb_eq hX (isRegularDetection_expDetection X hα) hπ
      (stoneSearchPlan_isAllocation hX (isRegularDetection_expDetection X hα) hπ E T)]

/-- For homogeneous exponential detection `expDetection α` (`α > 0`) and `E T > 0`, the posterior
density is spatially constant on `searchedRegion X volume (expDetectionDeriv α) π E T`. -/
theorem theorem_3_2_i_const {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} {T : ℝ} (hET : 0 < E T) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ searchedRegion X volume (expDetectionDeriv α) π E T)
    (hx₂ : x₂ ∈ searchedRegion X volume (expDetectionDeriv α) π E T) :
    posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x₁ =
      posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x₂ := by
  rw [theorem_3_2_i hX hα hπ hET hx₁, theorem_3_2_i hX hα hπ hET hx₂]

/-- For any regular detection pair `(d, dy)`, the posterior density is non-constant on
`X \ searchedRegion X volume dy π E T` if and only if `π` is non-constant on
`X \ searchedRegion X volume dy π E T`. -/
theorem theorem_3_2_ii_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X)
    {d dy : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hd : IsRegularDetection X d dy)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0)) (hE_nn : ∀ t ≥ 0, 0 ≤ E t)
    {T : ℝ} (hT : 0 ≤ T) :
    (∃ x₁ ∈ X \ searchedRegion X volume dy π E T,
      ∃ x₂ ∈ X \ searchedRegion X volume dy π E T,
        posteriorDensity X volume d π (stoneSearchPlan X volume dy π E) T x₁ ≠
          posteriorDensity X volume d π (stoneSearchPlan X volume dy π E) T x₂) ↔
    (∃ x₁ ∈ X \ searchedRegion X volume dy π E T,
      ∃ x₂ ∈ X \ searchedRegion X volume dy π E T, π x₁ ≠ π x₂) := by
  have hZ : 0 < posteriorDenom X volume d π (stoneSearchPlan X volume dy π E) T :=
    posteriorDenom_stoneSearchPlan_pos hX hd hπ hE_mono hE_nn hT
  constructor
  · rintro ⟨x₁, hx₁, x₂, hx₂, hne⟩
    rw [posteriorDensity_stoneSearchPlan_eq_on_compl hd hπ E T hx₁,
      posteriorDensity_stoneSearchPlan_eq_on_compl hd hπ E T hx₂] at hne
    exact ⟨x₁, hx₁, x₂, hx₂, (div_left_inj₀ hZ.ne').ne.mp hne⟩
  · rintro ⟨x₁, hx₁, x₂, hx₂, hne⟩
    refine ⟨x₁, hx₁, x₂, hx₂, ?_⟩
    rw [posteriorDensity_stoneSearchPlan_eq_on_compl hd hπ E T hx₁,
      posteriorDensity_stoneSearchPlan_eq_on_compl hd hπ E T hx₂]
    exact (div_left_inj₀ hZ.ne').ne.mpr hne

/-- If `π` is non-constant on `X \ searchedRegion X volume dy π E T`, then the posterior density is
non-constant on `X \ searchedRegion X volume dy π E T`. -/
theorem theorem_3_2_ii_of_nonconst_compl {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {d dy : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsTargetPDF X volume π) {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    (hE_nn : ∀ t ≥ 0, 0 ≤ E t) {T : ℝ} (hT : 0 ≤ T)
    (h_nonconst : ∃ x₁ ∈ X \ searchedRegion X volume dy π E T,
      ∃ x₂ ∈ X \ searchedRegion X volume dy π E T, π x₁ ≠ π x₂) :
    ∃ x₁ ∈ X \ searchedRegion X volume dy π E T,
      ∃ x₂ ∈ X \ searchedRegion X volume dy π E T,
        posteriorDensity X volume d π (stoneSearchPlan X volume dy π E) T x₁ ≠
          posteriorDensity X volume d π (stoneSearchPlan X volume dy π E) T x₂ :=
  (theorem_3_2_ii_iff hX hd hπ hE_mono hE_nn hT).mpr h_nonconst

/-- When `X` is preconnected with `volume X = ⊤` and `π` is continuous and non-constant on `X`,
the unsearched region `X \ D_T` is nonempty and the posterior density is non-constant on
`X \ D_T` under homogeneous exponential detection. -/
theorem theorem_3_2_ii_connected {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0)) (hE_nn : ∀ t ≥ 0, 0 ≤ E t)
    {T : ℝ} (hT : 0 ≤ T) (hET : 0 < E T)
    (hX_conn : IsPreconnected X) (hX_inf : volume X = ⊤) (hπ_cont : ContinuousOn π X)
    (hπ_nonconst : ∃ x₁ ∈ X, ∃ x₂ ∈ X, π x₁ ≠ π x₂) :
    (X \ searchedRegion X volume (expDetectionDeriv α) π E T).Nonempty ∧
      ∃ x₁ ∈ X \ searchedRegion X volume (expDetectionDeriv α) π E T,
        ∃ x₂ ∈ X \ searchedRegion X volume (expDetectionDeriv α) π E T,
          posteriorDensity X volume (expDetection α) π
              (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x₁ ≠
            posteriorDensity X volume (expDetection α) π
              (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x₂ := by
  have hd := isRegularDetection_expDetection X hα
  let D : Set (EuclideanSpace ℝ (Fin n)) := searchedRegion X volume (expDetectionDeriv α) π E T
  have hDT_lt : volume D < ⊤ := measure_searchedRegion_lt_top hX hα hπ hET
  have hcompl_ne : (X \ D).Nonempty := by
    by_contra! hempty
    have hsub : X ⊆ D := sdiff_eq_empty.mp hempty
    have hX_lt : volume X < ⊤ := (measure_mono hsub).trans_lt hDT_lt
    exact hX_lt.ne hX_inf
  refine ⟨hcompl_ne, theorem_3_2_ii_of_nonconst_compl hX hd hπ hE_mono hE_nn hT ?_⟩
  rcases eq_empty_or_nonempty D with hD_empty | ⟨z, hz⟩
  · simpa [D, hD_empty] using hπ_nonconst
  · obtain ⟨y₁, hy₁⟩ := hcompl_ne
    let lam : ℝ := invTotalEffort X volume (expDetectionDeriv α) π (E T)
    have hlam : 0 < lam := invTotalEffort_pos hX hd hπ hET
    have hy₁_lt : π y₁ < lam / α := by
      have hy₁_not : y₁ ∉ D := hy₁.2
      rw [mem_searchedRegion_exp_iff] at hy₁_not
      have hgt : α * π y₁ < lam := by
        by_contra! hle
        exact hy₁_not ⟨hy₁.1, hle⟩
      exact (lt_div_iff₀' hα).mpr hgt
    obtain ⟨hzX, hz_le⟩ := (mem_searchedRegion_exp_iff α π E T z).mp hz
    have hz_ge : lam / α ≤ π z := (div_le_iff₀' hα).mpr hz_le
    let w : ℝ := (π y₁ + lam / α) / 2
    have hw_gt : π y₁ < w := by dsimp [w]; linarith
    have hw_lt : w < lam / α := by dsimp [w]; linarith
    have himg_ord : (π '' X).OrdConnected := (hX_conn.image π hπ_cont).ordConnected
    have hw_mem : w ∈ π '' X :=
      himg_ord.out (mem_image_of_mem π hy₁.1) (mem_image_of_mem π hzX)
        ⟨hw_gt.le, hw_lt.le.trans hz_ge⟩
    obtain ⟨y₂, hy₂X, hy₂_eq⟩ := hw_mem
    have hy₂_compl : y₂ ∈ X \ D := by
      refine ⟨hy₂X, fun hy₂D ↦ ?_⟩
      obtain ⟨_, hy₂_le⟩ := (mem_searchedRegion_exp_iff α π E T y₂).mp hy₂D
      have hge : lam / α ≤ π y₂ := (div_le_iff₀' hα).mpr hy₂_le
      linarith [hy₂_eq]
    exact ⟨y₁, hy₁, y₂, hy₂_compl, by rw [hy₂_eq]; exact hw_gt.ne⟩

/-! ### 3. Flattening, spreading, and vanishing of the posterior density -/

/-- Under homogeneous exponential detection with `E T > 0`, the posterior density on `D_T`
strictly exceeds the posterior density everywhere on `X \ D_T` and attains the global maximum of
`π_T` on `X`. -/
theorem theorem_3_3_flattening_max {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} {T : ℝ} (hET : 0 < E T)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ searchedRegion X volume (expDetectionDeriv α) π E T)
    (hy : y ∈ X \ searchedRegion X volume (expDetectionDeriv α) π E T) :
    posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T y <
      posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x ∧
    ∀ z ∈ X,
      posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T z ≤
      posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x := by
  have hd := isRegularDetection_expDetection X hα
  have hZ : 0 < posteriorDenom X volume (expDetection α) π
      (stoneSearchPlan X volume (expDetectionDeriv α) π E) T :=
    posteriorDenom_stoneSearchPlan_pos_of_pos hX hα hπ hET
  have hlt_of_compl : ∀ w ∈ X \ searchedRegion X volume (expDetectionDeriv α) π E T,
      posteriorDensity X volume (expDetection α) π
          (stoneSearchPlan X volume (expDetectionDeriv α) π E) T w <
        posteriorDensity X volume (expDetection α) π
          (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x := by
    intro w hw
    rw [theorem_3_2_i hX hα hπ hET hx,
      posteriorDensity_stoneSearchPlan_eq_on_compl hd hπ E T hw]
    have hw_not := hw.2
    rw [mem_searchedRegion_exp_iff] at hw_not
    have hgt : α * π w < invTotalEffort X volume (expDetectionDeriv α) π (E T) := by
      by_contra! hle
      exact hw_not ⟨hw.1, hle⟩
    exact div_lt_div_of_pos_right ((lt_div_iff₀' hα).mpr hgt) hZ
  refine ⟨hlt_of_compl y hy, fun z hz ↦ ?_⟩
  by_cases hzD : z ∈ searchedRegion X volume (expDetectionDeriv α) π E T
  · exact (theorem_3_2_i_const hX hα hπ hET hzD hx).le
  · exact (hlt_of_compl z ⟨hz, hzD⟩).le

/-- Under homogeneous exponential detection, the plateau value of the posterior density on `D_T`
is antitone in `T` on `{T ≥ 0 | 0 < E T}`. -/
theorem theorem_3_3_plateau_antitone {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) (hET₁ : 0 < E T₁)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ searchedRegion X volume (expDetectionDeriv α) π E T₁)
    (hx₂ : x₂ ∈ searchedRegion X volume (expDetectionDeriv α) π E T₂) :
    posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T₂ x₂ ≤
      posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T₁ x₁ := by
  have hd := isRegularDetection_expDetection X hα
  have hT₂ : 0 ≤ T₂ := hT₁.trans hT
  have hET_le : E T₁ ≤ E T₂ := hE_mono hT₁ hT₂ hT
  have hET₂ : 0 < E T₂ := hET₁.trans_le hET_le
  let lam₁ : ℝ := invTotalEffort X volume (expDetectionDeriv α) π (E T₁)
  let lam₂ : ℝ := invTotalEffort X volume (expDetectionDeriv α) π (E T₂)
  have hlam₁ : 0 < lam₁ := invTotalEffort_pos hX hd hπ hET₁
  have hlam₂ : 0 < lam₂ := invTotalEffort_pos hX hd hπ hET₂
  have hlam_le : lam₂ ≤ lam₁ :=
    (invTotalEffort_strictAntiOn hX hd hπ).antitoneOn hET₁ hET₂ hET_le
  let I₁ : ℝ := ∫ x in X, min 1 (α * π x / lam₁) ∂volume
  let I₂ : ℝ := ∫ x in X, min 1 (α * π x / lam₂) ∂volume
  have hZ₁_pos : 0 < posteriorDenom X volume (expDetection α) π
      (stoneSearchPlan X volume (expDetectionDeriv α) π E) T₁ :=
    posteriorDenom_stoneSearchPlan_pos_of_pos hX hα hπ hET₁
  have hZ₁_eq := posteriorDenom_stoneSearchPlan_exp_eq hX hα hπ hET₁
  have hZ₂_eq := posteriorDenom_stoneSearchPlan_exp_eq hX hα hπ hET₂
  have hI₁_pos : 0 < I₁ := by
    have hmul_pos : 0 < (lam₁ / α) * I₁ := hZ₁_eq ▸ hZ₁_pos
    exact pos_of_mul_pos_right hmul_pos (div_pos hlam₁ hα).le
  have hI_le : I₁ ≤ I₂ := by
    refine setIntegral_mono_on (integrableOn_min_one_div hX hα hπ hlam₁)
      (integrableOn_min_one_div hX hα hπ hlam₂) hX fun x hx ↦ ?_
    exact min_le_min le_rfl
      (div_le_div_of_nonneg_left (mul_nonneg hα.le (hπ.nonneg hx)) hlam₂ hlam_le)
  have hc₁ : posteriorDensity X volume (expDetection α) π
      (stoneSearchPlan X volume (expDetectionDeriv α) π E) T₁ x₁ = I₁⁻¹ := by
    rw [theorem_3_2_i hX hα hπ hET₁ hx₁, hZ₁_eq]
    change (lam₁ / α) / ((lam₁ / α) * I₁) = I₁⁻¹
    have hne : lam₁ / α ≠ 0 := (div_pos hlam₁ hα).ne'
    field_simp
  have hc₂ : posteriorDensity X volume (expDetection α) π
      (stoneSearchPlan X volume (expDetectionDeriv α) π E) T₂ x₂ = I₂⁻¹ := by
    rw [theorem_3_2_i hX hα hπ hET₂ hx₂, hZ₂_eq]
    change (lam₂ / α) / ((lam₂ / α) * I₂) = I₂⁻¹
    have hne : lam₂ / α ≠ 0 := (div_pos hlam₂ hα).ne'
    field_simp
  rw [hc₁, hc₂]
  exact inv_anti₀ hI₁_pos hI_le

/-- Under homogeneous exponential detection and monotone effort budget `E`, the searched region
`D_T` is monotone in `T` on `{T ≥ 0 | 0 < E T}`. -/
theorem theorem_3_3_spreading {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) (hET₁ : 0 < E T₁) :
    searchedRegion X volume (expDetectionDeriv α) π E T₁ ⊆
      searchedRegion X volume (expDetectionDeriv α) π E T₂ := by
  have hd := isRegularDetection_expDetection X hα
  have hET_le : E T₁ ≤ E T₂ := hE_mono hT₁ (hT₁.trans hT) hT
  have hET₂ : 0 < E T₂ := hET₁.trans_le hET_le
  have hlam_le : invTotalEffort X volume (expDetectionDeriv α) π (E T₂) ≤
      invTotalEffort X volume (expDetectionDeriv α) π (E T₁) :=
    (invTotalEffort_strictAntiOn hX hd hπ).antitoneOn hET₁ hET₂ hET_le
  intro x hx
  rw [mem_searchedRegion_iff] at hx ⊢
  exact ⟨hx.1, hlam_le.trans hx.2⟩

/-- When the positive support `{x ∈ X | 0 < π x}` has infinite Lebesgue measure and `E T → ∞`,
the Lebesgue measure of the searched region `D_T` tends to `⊤` as `T → ∞`. -/
theorem theorem_3_3_searchedRegion_tendsto_top {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    (hPosSupp : volume {x ∈ X | 0 < π x} = ⊤)
    {E : ℝ → ℝ} (hE_tend : Tendsto E atTop atTop) :
    Tendsto (fun T ↦ volume (searchedRegion X volume (expDetectionDeriv α) π E T))
      atTop (𝓝 ⊤) := by
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦ {x ∈ X | 1 / (k + 1 : ℝ) ≤ α * π x}
  have hA_mono : Monotone A := by
    intro k₁ k₂ hk x ⟨hx, hle⟩
    refine ⟨hx, le_trans ?_ hle⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have hA_union : (⋃ k : ℕ, A k) = {x ∈ X | 0 < π x} := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, A]
    constructor
    · rintro ⟨k, hx, hle⟩
      have hpos : 0 < α * π x := lt_of_lt_of_le (by positivity) hle
      exact ⟨hx, pos_of_mul_pos_right hpos hα.le⟩
    · rintro ⟨hx, hpos⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (mul_pos hα hpos)
      exact ⟨k, hx, hk.le⟩
  have hA_tend : Tendsto (fun k ↦ volume (A k)) atTop (𝓝 ⊤) := by
    have h := tendsto_measure_iUnion_atTop (μ := volume) hA_mono
    rwa [hA_union, hPosSupp] at h
  rw [ENNReal.nhds_top_basis.tendsto_right_iff]
  intro a ha
  have hev_A : ∀ᶠ k : ℕ in atTop, a < volume (A k) := hA_tend (Ioi_mem_nhds ha)
  obtain ⟨k, hk⟩ := hev_A.exists
  have hd := isRegularDetection_expDetection X hα
  have hlam_tend :
      Tendsto (fun T ↦ invTotalEffort X volume (expDetectionDeriv α) π (E T)) atTop (𝓝 0) :=
    (tendsto_invTotalEffort_atTop hX hd hπ).comp hE_tend
  filter_upwards [hlam_tend (Iic_mem_nhds (show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity))]
    with T (hlam_le : invTotalEffort X volume (expDetectionDeriv α) π (E T) ≤ 1 / (k + 1 : ℝ))
  have hsub : A k ⊆ searchedRegion X volume (expDetectionDeriv α) π E T := by
    intro x ⟨hx, hle⟩
    rw [mem_searchedRegion_exp_iff]
    exact ⟨hx, hlam_le.trans hle⟩
  exact hk.trans_le (measure_mono hsub)

/-- Uniform upper bound `ENNReal.ofReal (π_T x) ≤ (volume D_T)⁻¹` on `X` whenever `0 < E T` and
`0 < volume D_T`. -/
theorem theorem_3_3_uniform_bound {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} {T : ℝ} (hET : 0 < E T)
    (hDT_pos : 0 < volume (searchedRegion X volume (expDetectionDeriv α) π E T)) :
    ∀ x ∈ X,
      ENNReal.ofReal (posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x) ≤
        (volume (searchedRegion X volume (expDetectionDeriv α) π E T))⁻¹ := by
  let D : Set (EuclideanSpace ℝ (Fin n)) := searchedRegion X volume (expDetectionDeriv α) π E T
  obtain ⟨D', hD'_meas, hD'_sub, hae_sets, hae_D', hD'_lt⟩ :=
    exists_measurable_searchedRegion hX hα hπ hET
  have hvol_eq : volume D = volume D' := measure_congr hae_sets
  have hDT_lt : volume D < ⊤ := hvol_eq ▸ hD'_lt
  have hDT_real_pos : 0 < (volume D).toReal := ENNReal.toReal_pos hDT_pos.ne' hDT_lt.ne
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hDT_pos.ne'
  have hd := isRegularDetection_expDetection X hα
  let lam : ℝ := invTotalEffort X volume (expDetectionDeriv α) π (E T)
  have hlam : 0 < lam := invTotalEffort_pos hX hd hπ hET
  have hI_int := integrableOn_min_one_div hX hα hπ hlam
  have hI_nn : 0 ≤ᵐ[volume.restrict X] fun x ↦ min 1 (α * π x / lam) :=
    ae_restrict_of_forall_mem hX fun x hx ↦
      le_min zero_le_one (div_nonneg (mul_nonneg hα.le (hπ.nonneg hx)) hlam.le)
  have hint_mono : ∫ x in D', min 1 (α * π x / lam) ∂volume ≤
      ∫ x in X, min 1 (α * π x / lam) ∂volume :=
    setIntegral_mono_set hI_int hI_nn (Eventually.of_forall hD'_sub)
  have hint_D' : ∫ x in D', min 1 (α * π x / lam) ∂volume = (volume D').toReal := by
    have hcongr : ∫ x in D', min 1 (α * π x / lam) ∂volume = ∫ _ in D', (1 : ℝ) ∂volume := by
      refine setIntegral_congr_ae hD'_meas ?_
      filter_upwards [ae_imp_of_ae_restrict hae_D'] with x himp hxD'
      exact min_eq_left ((one_le_div hlam).mpr (himp hxD'))
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, mul_one]
  have hvol_le_I : (volume D).toReal ≤ ∫ x in X, min 1 (α * π x / lam) ∂volume := by
    rw [hvol_eq, ← hint_D']
    exact hint_mono
  have hZ_eq := posteriorDenom_stoneSearchPlan_exp_eq hX hα hπ hET
  have hlam_α : 0 < lam / α := div_pos hlam hα
  have hZ_ge : (volume D).toReal * (lam / α) ≤
      posteriorDenom X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T := by
    rw [hZ_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left hvol_le_I hlam_α.le
  have hZ_pos : 0 < posteriorDenom X volume (expDetection α) π
      (stoneSearchPlan X volume (expDetectionDeriv α) π E) T :=
    lt_of_lt_of_le (mul_pos hDT_real_pos hlam_α) hZ_ge
  have hx₀_le : posteriorDensity X volume (expDetection α) π
      (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x₀ ≤ ((volume D).toReal)⁻¹ := by
    rw [theorem_3_2_i hX hα hπ hET hx₀]
    change (lam / α) / posteriorDenom X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T ≤ ((volume D).toReal)⁻¹
    rw [div_le_iff₀ hZ_pos, inv_mul_eq_div, le_div_iff₀ hDT_real_pos, mul_comm]
    exact hZ_ge
  intro x hx
  have hx_le : posteriorDensity X volume (expDetection α) π
      (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x ≤ ((volume D).toReal)⁻¹ := by
    by_cases hxD : x ∈ D
    · exact (theorem_3_2_i_const hX hα hπ hET hxD hx₀).le.trans hx₀_le
    · exact (theorem_3_3_flattening_max hX hα hπ hET hx₀ ⟨hx, hxD⟩).1.le.trans hx₀_le
  calc
    ENNReal.ofReal (posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x)
      ≤ ENNReal.ofReal (((volume D).toReal)⁻¹) := ENNReal.ofReal_le_ofReal hx_le
    _ = (ENNReal.ofReal (volume D).toReal)⁻¹ := ENNReal.ofReal_inv_of_pos hDT_real_pos
    _ = (volume D)⁻¹ := by rw [ENNReal.ofReal_toReal hDT_lt.ne]

/-- Under infinite positive-support measure `volume {x ∈ X | 0 < π x} = ⊤` and unbounded effort
budget `E T → ∞`, the posterior density `π_T x` converges pointwise to `0` for every `x ∈ X`. -/
theorem theorem_3_3_vanishing {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) {α : ℝ} (hα : 0 < α)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    (hPosSupp : volume {x ∈ X | 0 < π x} = ⊤)
    {E : ℝ → ℝ} (hE_tend : Tendsto E atTop atTop) :
    ∀ x ∈ X,
      Tendsto
        (fun T ↦ posteriorDensity X volume (expDetection α) π
          (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x)
        atTop (𝓝 0) := by
  intro x hx
  have hd := isRegularDetection_expDetection X hα
  have hvol_tend := theorem_3_3_searchedRegion_tendsto_top hX hα hπ hPosSupp hE_tend
  have hinv_tend : Tendsto
      (fun T ↦ (volume (searchedRegion X volume (expDetectionDeriv α) π E T))⁻¹)
      atTop (𝓝 0) := by
    rw [ENNReal.nhds_zero_basis.tendsto_right_iff]
    intro ε hε
    filter_upwards [hvol_tend (Ioi_mem_nhds (ENNReal.inv_lt_top.mpr hε))] with T hT
    exact ENNReal.inv_lt_iff_inv_lt.mp hT
  have hev_ET : ∀ᶠ T in atTop, 0 < E T := hE_tend (Ioi_mem_atTop (0 : ℝ))
  have hev_DT : ∀ᶠ T in atTop, 0 < volume (searchedRegion X volume (expDetectionDeriv α) π E T) :=
    hvol_tend (Ioi_mem_nhds (bot_lt_top : (0 : ENNReal) < ⊤))
  have hofReal_tend : Tendsto
      (fun T ↦ ENNReal.ofReal (posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hev_ET, hev_DT] with T hET hDT
    exact theorem_3_3_uniform_bound hX hα hπ hET hDT x hx
  have htoReal_tend : Tendsto
      (fun T ↦ (ENNReal.ofReal (posteriorDensity X volume (expDetection α) π
        (stoneSearchPlan X volume (expDetectionDeriv α) π E) T x)).toReal)
      atTop (𝓝 0) := by
    have hcont : ContinuousAt ENNReal.toReal (0 : ENNReal) :=
      ENNReal.continuousAt_toReal ENNReal.zero_ne_top
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcont.tendsto.comp hofReal_tend
  refine htoReal_tend.congr' ?_
  filter_upwards [hev_ET] with T hET
  have hZ_pos : 0 < posteriorDenom X volume (expDetection α) π
      (stoneSearchPlan X volume (expDetectionDeriv α) π E) T :=
    posteriorDenom_stoneSearchPlan_pos_of_pos hX hα hπ hET
  have hnum_nn : 0 ≤ (1 - expDetection α x
      (stoneSearchPlan X volume (expDetectionDeriv α) π E x T)) * π x :=
    mul_nonneg
      (sub_nonneg.mpr (hd.le_one hx (stoneSearchPlan_nonneg _ _ _ _ _ _ _)))
      (hπ.nonneg hx)
  rw [posteriorDensity_apply]
  exact ENNReal.toReal_ofReal (div_nonneg hnum_nn hZ_pos.le)

/-! ### 4. Uniformity of additional effort on the searched region -/

/-- Under homogeneous exponential detection, the additional effort density accumulated over
`[T, T + t]` at any `x ∈ searchedRegion X volume (expDetectionDeriv α) π E T` equals
`-(1 / α) * Real.log (invTotalEffort ... (E (T + t)) / invTotalEffort ... (E T))`. -/
theorem theorem_3_4 {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X)
    {α : ℝ} (hα : 0 < α) {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (hET : 0 < E T)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ searchedRegion X volume (expDetectionDeriv α) π E T) :
    additionalEffort (stoneSearchPlan X volume (expDetectionDeriv α) π E) T t x =
      -(1 / α) * Real.log
        (invTotalEffort X volume (expDetectionDeriv α) π (E (T + t)) /
          invTotalEffort X volume (expDetectionDeriv α) π (E T)) := by
  have hd := isRegularDetection_expDetection X hα
  have hET_le : E T ≤ E (T + t) := hE_mono hT (add_nonneg hT ht) (le_add_of_nonneg_right ht)
  have hETt : 0 < E (T + t) := hET.trans_le hET_le
  let lam₁ : ℝ := invTotalEffort X volume (expDetectionDeriv α) π (E T)
  let lam₂ : ℝ := invTotalEffort X volume (expDetectionDeriv α) π (E (T + t))
  have hlam₁ : 0 < lam₁ := invTotalEffort_pos hX hd hπ hET
  have hlam₂ : 0 < lam₂ := invTotalEffort_pos hX hd hπ hETt
  have hlam_le : lam₂ ≤ lam₁ :=
    (invTotalEffort_strictAntiOn hX hd hπ).antitoneOn hET hETt hET_le
  obtain ⟨hxX, hx_le⟩ := (mem_searchedRegion_exp_iff α π E T x).mp hx
  have hle₁ : lam₁ ≤ α * π x := hx_le
  have hle₂ : lam₂ ≤ α * π x := hlam_le.trans hle₁
  rw [additionalEffort_apply, stoneSearchPlan_apply_pos hETt, stoneSearchPlan_apply_pos hET,
    invMarginalAttractiveness_expDetection hα (hπ.nonneg hxX) hlam₂,
    invMarginalAttractiveness_expDetection hα (hπ.nonneg hxX) hlam₁]
  split_ifs
  rw [Real.log_div hlam₂.ne' hlam₁.ne']
  ring

/-- Under homogeneous exponential detection, the additional effort density accumulated over
`[T, T + t]` is spatially constant across `searchedRegion X volume (expDetectionDeriv α) π E T`. -/
theorem theorem_3_4_const {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X)
    {α : ℝ} (hα : 0 < α) {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 ≤ t) (hET : 0 < E T)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ searchedRegion X volume (expDetectionDeriv α) π E T)
    (hx₂ : x₂ ∈ searchedRegion X volume (expDetectionDeriv α) π E T) :
    additionalEffort (stoneSearchPlan X volume (expDetectionDeriv α) π E) T t x₁ =
      additionalEffort (stoneSearchPlan X volume (expDetectionDeriv α) π E) T t x₂ := by
  rw [theorem_3_4 hX hα hπ hE_mono hT ht hET hx₁, theorem_3_4 hX hα hπ hE_mono hT ht hET hx₂]

/-- Full three-piece decomposition of the additional effort density over `[T, T + t]` (`t > 0`)
on `D_T`, `D_{T + t} \ D_T`, and `X \ D_{T + t}` under homogeneous exponential detection. -/
theorem theorem_3_4_pieces {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : MeasurableSet X)
    {α : ℝ} (hα : 0 < α) {π : EuclideanSpace ℝ (Fin n) → ℝ} (hπ : IsTargetPDF X volume π)
    {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    {T t : ℝ} (hT : 0 ≤ T) (ht : 0 < t) (hET : 0 < E T) :
    (∀ x ∈ searchedRegion X volume (expDetectionDeriv α) π E T,
      additionalEffort (stoneSearchPlan X volume (expDetectionDeriv α) π E) T t x =
        -(1 / α) * Real.log
          (invTotalEffort X volume (expDetectionDeriv α) π (E (T + t)) /
            invTotalEffort X volume (expDetectionDeriv α) π (E T))) ∧
    (∀ x ∈ searchedRegion X volume (expDetectionDeriv α) π E (T + t) \
        searchedRegion X volume (expDetectionDeriv α) π E T,
      additionalEffort (stoneSearchPlan X volume (expDetectionDeriv α) π E) T t x =
        (1 / α) * (-Real.log (invTotalEffort X volume (expDetectionDeriv α) π (E (T + t))) +
          Real.log (α * π x))) ∧
    (∀ x ∈ X \ searchedRegion X volume (expDetectionDeriv α) π E (T + t),
      additionalEffort (stoneSearchPlan X volume (expDetectionDeriv α) π E) T t x = 0) := by
  have hd := isRegularDetection_expDetection X hα
  have hET_le : E T ≤ E (T + t) := hE_mono hT (add_nonneg hT ht.le) (le_add_of_nonneg_right ht.le)
  have hETt : 0 < E (T + t) := hET.trans_le hET_le
  let lam₁ : ℝ := invTotalEffort X volume (expDetectionDeriv α) π (E T)
  let lam₂ : ℝ := invTotalEffort X volume (expDetectionDeriv α) π (E (T + t))
  have hlam₁ : 0 < lam₁ := invTotalEffort_pos hX hd hπ hET
  have hlam₂ : 0 < lam₂ := invTotalEffort_pos hX hd hπ hETt
  have hlam_le : lam₂ ≤ lam₁ :=
    (invTotalEffort_strictAntiOn hX hd hπ).antitoneOn hET hETt hET_le
  refine ⟨fun x hx ↦ theorem_3_4 hX hα hπ hE_mono hT ht.le hET hx, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hxX, hle₂⟩ := (mem_searchedRegion_exp_iff α π E (T + t) x).mp hx.1
    have hx_not₁ := hx.2
    rw [mem_searchedRegion_exp_iff] at hx_not₁
    have hgt₁ : α * π x < lam₁ := by
      by_contra! hle
      exact hx_not₁ ⟨hxX, hle⟩
    rw [additionalEffort_apply, stoneSearchPlan_apply_pos hETt, stoneSearchPlan_apply_pos hET,
      invMarginalAttractiveness_expDetection hα (hπ.nonneg hxX) hlam₂,
      invMarginalAttractiveness_expDetection hα (hπ.nonneg hxX) hlam₁]
    split_ifs
    · linarith
    · ring
    · linarith
    · linarith
  · have hxX : x ∈ X := hx.1
    have hx_not₂ := hx.2
    rw [mem_searchedRegion_exp_iff] at hx_not₂
    have hgt₂ : α * π x < lam₂ := by
      by_contra! hle
      exact hx_not₂ ⟨hxX, hle⟩
    have hgt₁ : α * π x < lam₁ := hgt₂.trans_le hlam_le
    rw [additionalEffort_apply, stoneSearchPlan_apply_pos hETt, stoneSearchPlan_apply_pos hET,
      invMarginalAttractiveness_expDetection hα (hπ.nonneg hxX) hlam₂,
      invMarginalAttractiveness_expDetection hα (hπ.nonneg hxX) hlam₁]
    split_ifs
    · linarith
    · linarith
    · linarith
    · ring

end Papers.arxiv_2206_06450
