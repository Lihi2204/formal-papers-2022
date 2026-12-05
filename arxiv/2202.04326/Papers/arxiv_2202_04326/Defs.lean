module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, S. Esmaeili, A. Ebadian,
   "Essential norm of composition operators Harmonic Bloch spaces", arXiv:2202.04326,
   https://arxiv.org/abs/2202.04326. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Complex.HarmonicBloch.Basic
public import PaperLib.Analysis.Complex.HarmonicBloch.RadialWeight
public import PaperLib.Analysis.Complex.HarmonicBloch.WeakNull
public import PaperLib.Analysis.Fredholm.CalkinAlgebra

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Definitions and Radial-Weight Preliminaries for Composition Operators on Harmonic Bloch Spaces

Paper-facing definitions and foundational equivalences for composition operators `C_φ` on the
harmonic `α`-Bloch space `HarmonicBlochSpace α` (`HB(α)`) and little harmonic `α`-Bloch space
`LittleHarmonicBlochSpace α` (`HB₀(α)`), covering the introduction, Definition 1.1, Lemma 2.1,
and the boundedness-below predicates of arXiv:2202.04326v1
(`main.tex`, lines 70–186 and 408–413).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2202_04326.IsAnalyticSelfMap`, `Papers.arxiv_2202_04326.compFun`:
  analytic self-maps of `Metric.ball (0 : ℂ) 1` and normalized pointwise composition on the disc.
* `Papers.arxiv_2202_04326.bloWeightRatio`, `Papers.arxiv_2202_04326.tailSupWeightRatio`,
  `Papers.arxiv_2202_04326.asympTailWeightRatio`,
  `Papers.arxiv_2202_04326.boundaryLimsupWeightRatio`:
  weighted distortion ratio `(1 - ‖z‖^2)^α / (1 - ‖φ z‖^2)^α * ‖φ' z‖`, preimage tail suprema,
  their `s → 1⁻` limit, and the boundary `limsup_{|z| → 1⁻}`.
* `Papers.arxiv_2202_04326.HasBoundedCompOp`, `Papers.arxiv_2202_04326.compOpCLM`,
  `Papers.arxiv_2202_04326.HasBoundedLittleCompOp`,
  `Papers.arxiv_2202_04326.littleCompOpCLM`:
  boundedness predicates, unique continuous linear composition operators, Closed Graph
  characterizations, weight-ratio criterion (`α > 0`), and unconditional boundedness (`α ≥ 1`).
* `Papers.arxiv_2202_04326.harmonicBloch_seminorm_eq_iSup`,
  `Papers.arxiv_2202_04326.harmonicBloch_norm_eq`,
  `Papers.arxiv_2202_04326.IsSeminormBoundedBelow`,
  `Papers.arxiv_2202_04326.IsNormBoundedBelow`,
  `Papers.arxiv_2202_04326.IsZeroNormalizedSeminormBoundedBelow`:
  Definition 1.1 connections (`main.tex:113–122`) and bounded-below predicates
  (`main.tex:408–449`).
* `Papers.arxiv_2202_04326.radialWeight_isMaxOn_unitInterval`,
  `Papers.arxiv_2202_04326.radialWeight_peak_value`,
  `Papers.arxiv_2202_04326.radialPeak_value`,
  `Papers.arxiv_2202_04326.radialWeight_monotone_antitone`,
  `Papers.arxiv_2202_04326.radialWeight_annulus_min`,
  `Papers.arxiv_2202_04326.tendsto_rpow_mul_radialWeight_annulus_min`:
  all four parts of Lemma 2.1 (, `main.tex:152–185`), noting that `\lim_{n → α}` on
  `main.tex:184` is a misprint for `\lim_{n → ∞}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.04326v1`):

* Introduction (`main.tex:73–122`, Definition 1.1 at `main.tex:113–117`):
  `Papers.arxiv_2202_04326.IsAnalyticSelfMap`, `Papers.arxiv_2202_04326.compFun`,
  `Papers.arxiv_2202_04326.bloWeightRatio`, `Papers.arxiv_2202_04326.tailSupWeightRatio`,
  `Papers.arxiv_2202_04326.asympTailWeightRatio`,
  `Papers.arxiv_2202_04326.boundaryLimsupWeightRatio`,
  `Papers.arxiv_2202_04326.HasBoundedCompOp`, `Papers.arxiv_2202_04326.compOpCLM`,
  `Papers.arxiv_2202_04326.HasBoundedLittleCompOp`, `Papers.arxiv_2202_04326.littleCompOpCLM`,
  `Papers.arxiv_2202_04326.harmonicBloch_seminorm_eq_iSup`,
  `Papers.arxiv_2202_04326.harmonicBloch_norm_eq`,
  `Papers.arxiv_2202_04326.harmonicBloch_one_seminorm_eq`,
  `Papers.arxiv_2202_04326.mem_littleHarmonicBloch_iff`,
  `Papers.arxiv_2202_04326.harmonicBloch_banach_and_little_isClosed`.
* Lemma 2.1 (, `main.tex:152–185`):
  `Papers.arxiv_2202_04326.radialWeight_isMaxOn_unitInterval`,
  `Papers.arxiv_2202_04326.radialWeight_peak_value`,
  `Papers.arxiv_2202_04326.radialPeak_value`,
  `Papers.arxiv_2202_04326.radialWeight_monotone_antitone`,
  `Papers.arxiv_2202_04326.radialWeight_annulus_min`,
  `Papers.arxiv_2202_04326.tendsto_rpow_mul_radialWeight_annulus_min`.
* Boundedness-below definitions (`main.tex:408–413`):
  `Papers.arxiv_2202_04326.IsSeminormBoundedBelow`,
  `Papers.arxiv_2202_04326.IsNormBoundedBelow`,
  `Papers.arxiv_2202_04326.IsZeroNormalizedSeminormBoundedBelow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_04326

open Complex Complex.HarmonicBlochSpace InnerProductSpace Metric Set Filter Topology

/-! ### Private helpers -/

private lemma one_sub_norm_sq_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  nlinarith [norm_nonneg z]

private lemma eventuallyEq_on_ball_of_eqOn {f g : ℂ → ℂ} (h : EqOn f g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : f =ᶠ[𝓝 z] g :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, h⟩

private lemma harmonicBlochENorm_congr (α : ℝ) {f g : ℂ → ℂ}
    (heq : EqOn f g (ball (0 : ℂ) 1)) :
    harmonicBlochENorm α f = harmonicBlochENorm α g := by
  rw [harmonicBlochENorm_eq, harmonicBlochENorm_eq, heq (mem_ball_self one_pos)]
  congr 1
  exact iSup_congr fun z ↦ by rw [harmonicBlochWeight_congr α heq z.2]

private lemma neBot_comap_norm_nhdsLT_one :
    (Filter.comap (norm : ℂ → ℝ) (𝓝[<] (1 : ℝ))).NeBot := by
  rw [Filter.comap_neBot_iff]
  intro t ht
  obtain ⟨r, hr1, hrsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  have hr1' : r < 1 := hr1
  let s : ℝ := max (1 / 2) ((r + 1) / 2)
  have hs0 : 0 ≤ s := le_trans (by norm_num) (le_max_left _ _)
  have hsr : r < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hs1 : s < 1 := max_lt (by norm_num) (by linarith)
  have hnorm : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  exact ⟨(s : ℂ), hrsub (by rw [hnorm]; exact ⟨hsr, hs1⟩)⟩

private lemma ball_mem_comap_norm_nhdsLT_one :
    ball (0 : ℂ) 1 ∈ Filter.comap (norm : ℂ → ℝ) (𝓝[<] (1 : ℝ)) :=
  Filter.mem_comap.mpr ⟨Iio (1 : ℝ), self_mem_nhdsWithin, fun _ hz ↦ by
    rwa [Metric.mem_ball, dist_zero_right]⟩

/-! ### Section 1: Analytic Self-Maps and Pointwise Composition -/

section AnalyticSelfMap

/-- An analytic self-map of the open unit disc `Metric.ball (0 : ℂ) 1`. -/
def IsAnalyticSelfMap (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)

/-- Equivalence characterization of `IsAnalyticSelfMap`. -/
@[simp, grind =]
lemma isAnalyticSelfMap_iff (φ : ℂ → ℂ) :
    IsAnalyticSelfMap φ ↔
      DifferentiableOn ℂ φ (ball (0 : ℂ) 1) ∧ MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  Iff.rfl

/-- An analytic self-map is complex-differentiable on `Metric.ball (0 : ℂ) 1`. -/
lemma IsAnalyticSelfMap.differentiableOn {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := hφ.1

/-- An analytic self-map maps `Metric.ball (0 : ℂ) 1` into itself. -/
lemma IsAnalyticSelfMap.mapsTo {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hφ.2

/-- Image membership in `Metric.ball (0 : ℂ) 1` under an analytic self-map. -/
lemma IsAnalyticSelfMap.apply_mem_ball {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : φ z ∈ ball (0 : ℂ) 1 := hφ.2 hz

/-- Every analytic self-map sends `0` into `Metric.ball (0 : ℂ) 1`. -/
lemma IsAnalyticSelfMap.zero_mem_ball {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    φ 0 ∈ ball (0 : ℂ) 1 := hφ.2 (mem_ball_self one_pos)

/-- Pointwise complex differentiability of an analytic self-map on `Metric.ball (0 : ℂ) 1`. -/
lemma IsAnalyticSelfMap.differentiableAt {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : DifferentiableAt ℂ φ z :=
  hφ.1.differentiableAt (isOpen_ball.mem_nhds hz)

/-- Complex analyticity of an analytic self-map on `Metric.ball (0 : ℂ) 1`. -/
lemma IsAnalyticSelfMap.analyticOnNhd {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := hφ.1.analyticOnNhd isOpen_ball

/-- The identity map is an analytic self-map of `Metric.ball (0 : ℂ) 1`. -/
lemma isAnalyticSelfMap_id : IsAnalyticSelfMap (id : ℂ → ℂ) :=
  ⟨differentiableOn_id, mapsTo_id _⟩

/-- Every constant map taking a value in `Metric.ball (0 : ℂ) 1` is an analytic self-map. -/
lemma isAnalyticSelfMap_const {c : ℂ} (hc : c ∈ ball (0 : ℂ) 1) :
    IsAnalyticSelfMap (fun _ : ℂ ↦ c) :=
  ⟨differentiableOn_const c, fun _ _ ↦ hc⟩

/-- Every dilation or rotation `r • id` with `‖r‖ ≤ 1` is an analytic self-map of the unit disc. -/
lemma isAnalyticSelfMap_smul_id {r : ℂ} (hr : ‖r‖ ≤ 1) :
    IsAnalyticSelfMap (r • (id : ℂ → ℂ)) := by
  refine ⟨differentiableOn_id.const_smul r, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  rw [Pi.smul_apply, id_eq, smul_eq_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_right hr (norm_nonneg z)).trans_lt (by simpa using hz)

/-- Composition of analytic self-maps is an analytic self-map. -/
lemma IsAnalyticSelfMap.comp {ψ φ : ℂ → ℂ} (hψ : IsAnalyticSelfMap ψ)
    (hφ : IsAnalyticSelfMap φ) : IsAnalyticSelfMap (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1 hφ.2, hψ.2.comp hφ.2⟩

/-- Every positive integer power `z ↦ φ z ^ n` (`1 ≤ n`) of an analytic self-map is an analytic
self-map of `Metric.ball (0 : ℂ) 1`. -/
lemma IsAnalyticSelfMap.pow {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) {n : ℕ} (hn : 1 ≤ n) :
    IsAnalyticSelfMap (fun z ↦ φ z ^ n) := by
  refine ⟨hφ.1.pow n, fun z hz ↦ ?_⟩
  have hφz := hφ.2 hz
  rw [Metric.mem_ball, dist_zero_right] at hφz ⊢
  rw [norm_pow]
  calc
    ‖φ z‖ ^ n ≤ ‖φ z‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hφz.le hn
    _ = ‖φ z‖ := pow_one _
    _ < 1 := hφz

/-- Raw composition of `f` with `φ`, normalized to `0` outside `Metric.ball (0 : ℂ) 1`. -/
noncomputable def compFun (φ f : ℂ → ℂ) (z : ℂ) : ℂ :=
  by classical exact if z ∈ ball (0 : ℂ) 1 then f (φ z) else 0

/-- Definitional formula for `compFun`. -/
lemma compFun_def (φ f : ℂ → ℂ) :
    compFun φ f = fun z ↦ by classical exact if z ∈ ball (0 : ℂ) 1 then f (φ z) else 0 := by
  funext z; rw [compFun]

/-- Pointwise evaluation of `compFun` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma compFun_apply_of_mem (φ f : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compFun φ f z = f (φ z) := by
  classical simp [compFun_def, hz]

/-- Pointwise evaluation of `compFun` outside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma compFun_apply_of_notMem (φ f : ℂ → ℂ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    compFun φ f z = 0 := by
  classical simp [compFun_def, hz]

/-- Pullback of a harmonic Bloch function by an analytic self-map is harmonic on the unit disc. -/
lemma harmonicOnNhd_compFun {α : ℝ} {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (f : HarmonicBlochSpace α) : HarmonicOnNhd (compFun φ f) (ball (0 : ℂ) 1) := by
  have hcomp := harmonicOnNhd_comp_analyticOnNhd f.harmonicOnNhd hφ.differentiableOn hφ.mapsTo
  intro z hz
  exact (harmonicAt_congr_nhds
    (eventuallyEq_on_ball_of_eqOn (fun _ hw ↦ compFun_apply_of_mem φ f hw) hz)).mpr (hcomp z hz)

end AnalyticSelfMap

/-! ### Section 2: Weighted Distortion Ratio and Asymptotic Quantities -/

section WeightRatio

/-- Weighted hyperbolic distortion ratio `(1 - ‖z‖^2)^α / (1 - ‖φ z‖^2)^α * ‖φ' z‖`. -/
noncomputable def bloWeightRatio (α : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖

/-- Definitional formula for `bloWeightRatio`. -/
lemma bloWeightRatio_def (α : ℝ) (φ : ℂ → ℂ) :
    bloWeightRatio α φ = fun z ↦ (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ := by
  funext z; rw [bloWeightRatio]

/-- Pointwise evaluation of `bloWeightRatio`. -/
@[simp, grind =]
lemma bloWeightRatio_apply (α : ℝ) (φ : ℂ → ℂ) (z : ℂ) :
    bloWeightRatio α φ z = (1 - ‖z‖ ^ 2) ^ α / (1 - ‖φ z‖ ^ 2) ^ α * ‖deriv φ z‖ := by
  rw [bloWeightRatio_def]

/-- Nonnegativity of `bloWeightRatio` on `Metric.ball (0 : ℂ) 1` for a disc self-map. -/
lemma bloWeightRatio_nonneg (α : ℝ) {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 ≤ bloWeightRatio α φ z := by
  rw [bloWeightRatio_apply]
  exact mul_nonneg (div_nonneg
    (Real.rpow_nonneg (one_sub_norm_sq_pos_of_mem_ball hz).le α)
    (Real.rpow_nonneg (one_sub_norm_sq_pos_of_mem_ball (hφ hz)).le α)) (norm_nonneg _)

/-- Factorization of the harmonic Bloch weight of `f ∘ φ` via `bloWeightRatio`. -/
lemma harmonicBlochWeight_comp_eq_bloWeightRatio_mul (α : ℝ) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (fun w ↦ f (φ w)) z =
      bloWeightRatio α φ z * harmonicBlochWeight α f (φ z) := by
  have heq := harmonicBlochWeight_comp_eq_div_mul α
    (f.differentiableAt_real (hφ.apply_mem_ball hz)) (hφ.differentiableAt hz)
    (hφ.apply_mem_ball hz)
  simpa [bloWeightRatio_apply, Function.comp_def] using heq

/-- Uniform Schwarz–Pick upper bound for `bloWeightRatio α φ` when `1 ≤ α`. -/
lemma bloWeightRatio_le_of_one_le {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bloWeightRatio α φ z ≤ ((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) ^ (α - 1) := by
  rw [bloWeightRatio_apply]
  exact rpow_mul_norm_deriv_comp_le_of_one_le hα hφ.differentiableOn hφ.mapsTo hz

/-- Supremum of `bloWeightRatio α φ` over `{z ∈ Metric.ball (0 : ℂ) 1 | s < ‖φ z‖}`.
When the tail set is empty, `Real.sSup_empty` evaluates this to `0`. -/
noncomputable def tailSupWeightRatio (α : ℝ) (φ : ℂ → ℂ) (s : ℝ) : ℝ :=
  sSup (bloWeightRatio α φ '' {z ∈ ball (0 : ℂ) 1 | s < ‖φ z‖})

/-- Definitional formula for `tailSupWeightRatio`. -/
lemma tailSupWeightRatio_def (α : ℝ) (φ : ℂ → ℂ) :
    tailSupWeightRatio α φ =
      fun s ↦ sSup (bloWeightRatio α φ '' {z ∈ ball (0 : ℂ) 1 | s < ‖φ z‖}) := by
  funext s; rw [tailSupWeightRatio]

/-- Pointwise evaluation of `tailSupWeightRatio`. -/
@[simp, grind =]
lemma tailSupWeightRatio_apply (α : ℝ) (φ : ℂ → ℂ) (s : ℝ) :
    tailSupWeightRatio α φ s = sSup (bloWeightRatio α φ '' {z ∈ ball (0 : ℂ) 1 | s < ‖φ z‖}) := by
  rw [tailSupWeightRatio_def]

/-- Nonnegativity of `tailSupWeightRatio` for any disc self-map. -/
lemma tailSupWeightRatio_nonneg (α : ℝ) {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (s : ℝ) :
    0 ≤ tailSupWeightRatio α φ s := by
  rw [tailSupWeightRatio_apply]
  exact Real.sSup_nonneg fun _ ⟨_, ⟨hz, _⟩, h⟩ ↦ h ▸ bloWeightRatio_nonneg α hφ hz

/-- If `‖φ z‖ ≤ s` everywhere on the unit disc, `tailSupWeightRatio α φ s = 0`. -/
lemma tailSupWeightRatio_eq_zero_of_forall_le (α : ℝ) {φ : ℂ → ℂ} {s : ℝ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ s) : tailSupWeightRatio α φ s = 0 := by
  have hempty : {z ∈ ball (0 : ℂ) 1 | s < ‖φ z‖} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact h z
  rw [tailSupWeightRatio_apply, hempty, image_empty, Real.sSup_empty]

/-- Pointwise upper bound by `tailSupWeightRatio` under uniform boundedness of `bloWeightRatio`. -/
lemma bloWeightRatio_le_tailSupWeightRatio {α : ℝ} {φ : ℂ → ℂ} {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, bloWeightRatio α φ z ≤ M) {s : ℝ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hs : s < ‖φ z‖) :
    bloWeightRatio α φ z ≤ tailSupWeightRatio α φ s := by
  rw [tailSupWeightRatio_apply]
  exact le_csSup ⟨M, fun _ ⟨w, ⟨hw, _⟩, h⟩ ↦ h ▸ hM w hw⟩ ⟨z, ⟨hz, hs⟩, rfl⟩

/-- Upper-bound criterion for `tailSupWeightRatio α φ s` against any nonnegative real `c`. -/
lemma tailSupWeightRatio_le {α : ℝ} {φ : ℂ → ℂ} {s c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ ball (0 : ℂ) 1, s < ‖φ z‖ → bloWeightRatio α φ z ≤ c) :
    tailSupWeightRatio α φ s ≤ c := by
  rw [tailSupWeightRatio_apply]
  exact Real.sSup_le (fun _ ⟨z, ⟨hz, hs⟩, heq⟩ ↦ heq ▸ h z hz hs) hc

/-- Characterization of `tailSupWeightRatio α φ s ≤ c` when `bloWeightRatio α φ` is bounded. -/
lemma tailSupWeightRatio_le_iff {α : ℝ} {φ : ℂ → ℂ}
    (hM : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, bloWeightRatio α φ z ≤ M) {s c : ℝ} (hc : 0 ≤ c) :
    tailSupWeightRatio α φ s ≤ c ↔
      ∀ z ∈ ball (0 : ℂ) 1, s < ‖φ z‖ → bloWeightRatio α φ z ≤ c :=
  ⟨fun hle _ hz hs ↦ let ⟨_, hM⟩ := hM; (bloWeightRatio_le_tailSupWeightRatio hM hz hs).trans hle,
    tailSupWeightRatio_le hc⟩

/-- `tailSupWeightRatio α φ` is antitone when `bloWeightRatio α φ` is bounded above. -/
lemma antitone_tailSupWeightRatio {α : ℝ} {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hM : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, bloWeightRatio α φ z ≤ M) :
    Antitone (tailSupWeightRatio α φ) := by
  obtain ⟨_, hM⟩ := hM
  intro s₁ s₂ hs
  exact tailSupWeightRatio_le (tailSupWeightRatio_nonneg α hφ s₁) fun _ hz hs₂ ↦
    bloWeightRatio_le_tailSupWeightRatio hM hz (lt_of_le_of_lt hs hs₂)

/-- Asymptotic tail supremum `lim_{s → 1⁻} sup_{|φ z| > s} bloWeightRatio α φ z`. -/
noncomputable def asympTailWeightRatio (α : ℝ) (φ : ℂ → ℂ) : ℝ :=
  ⨅ s : Ioo (0 : ℝ) 1, tailSupWeightRatio α φ s

/-- Definitional equality for `asympTailWeightRatio`. -/
lemma asympTailWeightRatio_def (α : ℝ) (φ : ℂ → ℂ) :
    asympTailWeightRatio α φ = ⨅ s : Ioo (0 : ℝ) 1, tailSupWeightRatio α φ s := by
  rw [asympTailWeightRatio]

/-- Nonnegativity of `asympTailWeightRatio` for any disc self-map. -/
lemma asympTailWeightRatio_nonneg (α : ℝ) {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    0 ≤ asympTailWeightRatio α φ :=
  Real.iInf_nonneg fun s ↦ tailSupWeightRatio_nonneg α hφ s

/-- `asympTailWeightRatio` is bounded above by `tailSupWeightRatio` at every `s ∈ (0, 1)`. -/
lemma asympTailWeightRatio_le_tailSupWeightRatio (α : ℝ) {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    asympTailWeightRatio α φ ≤ tailSupWeightRatio α φ s := by
  rw [asympTailWeightRatio_def]
  exact ciInf_le (f := fun t : Ioo (0 : ℝ) 1 ↦ tailSupWeightRatio α φ t)
    ⟨(0 : ℝ), by rintro _ ⟨t, rfl⟩; exact tailSupWeightRatio_nonneg α hφ t⟩ ⟨s, hs⟩

/-- Lower-bound characterization of `asympTailWeightRatio`. -/
lemma le_asympTailWeightRatio_iff (α : ℝ) {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {c : ℝ} :
    c ≤ asympTailWeightRatio α φ ↔ ∀ s ∈ Ioo (0 : ℝ) 1, c ≤ tailSupWeightRatio α φ s := by
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  rw [asympTailWeightRatio_def,
    le_ciInf_iff (f := fun t : Ioo (0 : ℝ) 1 ↦ tailSupWeightRatio α φ t)
      ⟨(0 : ℝ), by rintro _ ⟨t, rfl⟩; exact tailSupWeightRatio_nonneg α hφ t⟩]
  exact ⟨fun h s hs ↦ h ⟨s, hs⟩, fun h s ↦ h s.1 s.2⟩

/-- If `‖φ z‖ ≤ r < 1` on the unit disc, then `asympTailWeightRatio α φ = 0`. -/
lemma asympTailWeightRatio_eq_zero_of_sup_lt_one (α : ℝ) {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {r : ℝ} (hr : r < 1)
    (h : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ r) : asympTailWeightRatio α φ = 0 := by
  let s : ℝ := max (1 / 2) ((r + 1) / 2)
  have hs : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hle : asympTailWeightRatio α φ ≤ 0 :=
    (asympTailWeightRatio_le_tailSupWeightRatio α hφ hs).trans_eq
      (tailSupWeightRatio_eq_zero_of_forall_le α fun z hz ↦
        (h z hz).trans (le_trans (by linarith) (le_max_right _ _)))
  exact le_antisymm hle (asympTailWeightRatio_nonneg α hφ)

/-- Whenever `bloWeightRatio α φ` is bounded above on the unit disc, `tailSupWeightRatio α φ s`
converges to `asympTailWeightRatio α φ` as `s → 1⁻`. -/
theorem tendsto_tailSupWeightRatio_nhdsLT_one {α : ℝ} {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hM : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, bloWeightRatio α φ z ≤ M) :
    Tendsto (tailSupWeightRatio α φ) (𝓝[<] (1 : ℝ)) (𝓝 (asympTailWeightRatio α φ)) := by
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hanti := antitone_tailSupWeightRatio hφ hM
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ hs ↦
      ha.trans_le (asympTailWeightRatio_le_tailSupWeightRatio α hφ hs)
  · rw [gt_iff_lt, asympTailWeightRatio_def,
      ciInf_lt_iff (f := fun t : Ioo (0 : ℝ) 1 ↦ tailSupWeightRatio α φ t)
        ⟨(0 : ℝ), by rintro _ ⟨t, rfl⟩; exact tailSupWeightRatio_nonneg α hφ t⟩] at hb
    obtain ⟨⟨_, hs₀⟩, hlt⟩ := hb
    exact Filter.mem_of_superset (Ioo_mem_nhdsLT hs₀.2) fun _ hs ↦ (hanti hs.1.le).trans_lt hlt

/-- Boundary `limsup` of `bloWeightRatio α φ z` as `‖z‖ → 1⁻`. -/
noncomputable def boundaryLimsupWeightRatio (α : ℝ) (φ : ℂ → ℂ) : ℝ :=
  Filter.limsup (bloWeightRatio α φ) (Filter.comap norm (𝓝[<] (1 : ℝ)))

/-- Definitional equality for `boundaryLimsupWeightRatio`. -/
lemma boundaryLimsupWeightRatio_def (α : ℝ) (φ : ℂ → ℂ) :
    boundaryLimsupWeightRatio α φ =
      Filter.limsup (bloWeightRatio α φ) (Filter.comap norm (𝓝[<] (1 : ℝ))) := by
  rw [boundaryLimsupWeightRatio]

/-- Concrete `⨅ r ∈ (0, 1), sup_{r < ‖z‖ < 1}` characterization of `boundaryLimsupWeightRatio`
under boundedness of `bloWeightRatio α φ` on the open unit disc. -/
theorem boundaryLimsupWeightRatio_eq_iInf_sSup {α : ℝ} {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hM : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, bloWeightRatio α φ z ≤ M) :
    boundaryLimsupWeightRatio α φ =
      ⨅ r : Ioo (0 : ℝ) 1, sSup (bloWeightRatio α φ '' {z ∈ ball (0 : ℂ) 1 | (r : ℝ) < ‖z‖}) := by
  have : (Filter.comap (norm : ℂ → ℝ) (𝓝[<] (1 : ℝ))).NeBot := neBot_comap_norm_nhdsLT_one
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨M, hM⟩ := hM
  have hleM : ∀ᶠ z in Filter.comap (norm : ℂ → ℝ) (𝓝[<] (1 : ℝ)), bloWeightRatio α φ z ≤ M :=
    Filter.mem_of_superset ball_mem_comap_norm_nhdsLT_one fun z hz ↦ hM z hz
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·)
      (Filter.comap (norm : ℂ → ℝ) (𝓝[<] (1 : ℝ))) (bloWeightRatio α φ) :=
    Filter.isCoboundedUnder_le_of_eventually_le _
      (Filter.mem_of_superset ball_mem_comap_norm_nhdsLT_one fun z hz ↦
        bloWeightRatio_nonneg α hφ hz)
  have hS_nn : ∀ r : Ioo (0 : ℝ) 1,
      0 ≤ sSup (bloWeightRatio α φ '' {z ∈ ball (0 : ℂ) 1 | (r : ℝ) < ‖z‖}) := fun _ ↦
    Real.sSup_nonneg fun _ ⟨_, ⟨hz, _⟩, h⟩ ↦ h ▸ bloWeightRatio_nonneg α hφ hz
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun r ↦ Filter.limsup_le_of_le hcobdd ?_
    have hmem : {z ∈ ball (0 : ℂ) 1 | (r : ℝ) < ‖z‖} ∈
        Filter.comap (norm : ℂ → ℝ) (𝓝[<] (1 : ℝ)) :=
      Filter.mem_comap.mpr ⟨Ioo (r : ℝ) 1, Ioo_mem_nhdsLT r.2.2, fun _ hz ↦
        ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hz.2, hz.1⟩⟩
    exact Filter.mem_of_superset hmem fun z hz ↦
      le_csSup ⟨M, fun _ ⟨w, ⟨hw, _⟩, h⟩ ↦ h ▸ hM w hw⟩ ⟨z, hz, rfl⟩
  · rw [boundaryLimsupWeightRatio_def, Filter.limsup_eq]
    refine le_csInf ⟨M, hleM⟩ fun a ha ↦ ?_
    obtain ⟨U, hU, hUa⟩ := Filter.mem_comap.mp ha
    obtain ⟨r, hr1, hrsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
    have hr1' : r < 1 := hr1
    let r' : ℝ := max (1 / 2) r
    have hr' : r' ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) hr1'⟩
    have hne : (bloWeightRatio α φ '' {z ∈ ball (0 : ℂ) 1 | r' < ‖z‖}).Nonempty := by
      have hs0 : 0 ≤ (r' + 1) / 2 := by linarith [hr'.1]
      have hnorm : ‖(((r' + 1) / 2 : ℝ) : ℂ)‖ = (r' + 1) / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hs0]
      refine ⟨_, (((r' + 1) / 2 : ℝ) : ℂ), ⟨?_, ?_⟩, rfl⟩
      · rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith [hr'.2]
      · rw [hnorm]; linarith [hr'.2]
    have hle : sSup (bloWeightRatio α φ '' {z ∈ ball (0 : ℂ) 1 | r' < ‖z‖}) ≤ a :=
      csSup_le hne fun _ ⟨z, ⟨hz, hz'⟩, heq⟩ ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact heq ▸ hUa (hrsub ⟨lt_of_le_of_lt (le_max_right _ _) hz', hz⟩)
    exact le_trans (ciInf_le ⟨(0 : ℝ), fun _ ⟨t, h⟩ ↦ h ▸ hS_nn t⟩ ⟨r', hr'⟩) hle

/-- Nonnegativity of `boundaryLimsupWeightRatio` when `bloWeightRatio α φ` is bounded above. -/
lemma boundaryLimsupWeightRatio_nonneg {α : ℝ} {φ : ℂ → ℂ}
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hM : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, bloWeightRatio α φ z ≤ M) :
    0 ≤ boundaryLimsupWeightRatio α φ := by
  rw [boundaryLimsupWeightRatio_eq_iInf_sSup hφ hM]
  exact Real.iInf_nonneg fun _ ↦
    Real.sSup_nonneg fun _ ⟨_, ⟨hz, _⟩, h⟩ ↦ h ▸ bloWeightRatio_nonneg α hφ hz

end WeightRatio

/-! ### Section 3: Bounded Composition Operators on `HB(α)` and `HB₀(α)` -/

section CompositionOperators

/-- `φ` induces a bounded linear composition operator `C_φ` on `HarmonicBlochSpace α`. -/
def HasBoundedCompOp (α : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α,
    ∀ f : HarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1, T f z = f (φ z)

/-- Equivalence characterization of `HasBoundedCompOp`. -/
@[simp, grind =]
lemma hasBoundedCompOp_iff (α : ℝ) (φ : ℂ → ℂ) :
    HasBoundedCompOp α φ ↔
      ∃ T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α,
        ∀ f : HarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1, T f z = f (φ z) :=
  Iff.rfl

/-- Uniqueness of the bounded composition operator `C_φ` on `HarmonicBlochSpace α`. -/
lemma compOpCLM_unique {α : ℝ} {φ : ℂ → ℂ}
    {S T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α}
    (hS : ∀ f : HarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1, S f z = f (φ z))
    (hT : ∀ f : HarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1, T f z = f (φ z)) : S = T := by
  ext1 f
  exact ext_on_ball fun z hz ↦ (hS f z hz).trans (hT f z hz).symm

/-- The unique continuous linear composition operator `C_φ` on `HarmonicBlochSpace α`. -/
noncomputable def compOpCLM {α : ℝ} {φ : ℂ → ℂ} (h : HasBoundedCompOp α φ) :
    HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α :=
  Classical.choose ((hasBoundedCompOp_iff α φ).mp h)

/-- Definitional equality for `compOpCLM`. -/
lemma compOpCLM_def {α : ℝ} {φ : ℂ → ℂ} (h : HasBoundedCompOp α φ) :
    compOpCLM h = Classical.choose ((hasBoundedCompOp_iff α φ).mp h) := by
  rw [compOpCLM]

/-- Pointwise evaluation of `compOpCLM` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma compOpCLM_apply_of_mem {α : ℝ} {φ : ℂ → ℂ} (h : HasBoundedCompOp α φ)
    (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compOpCLM h f z = f (φ z) := by
  rw [compOpCLM_def]
  exact Classical.choose_spec ((hasBoundedCompOp_iff α φ).mp h) f z hz

/-- Pointwise evaluation of `compOpCLM` everywhere on `ℂ` via `compFun`. -/
lemma compOpCLM_apply_eq_compFun {α : ℝ} {φ : ℂ → ℂ} (h : HasBoundedCompOp α φ)
    (f : HarmonicBlochSpace α) (z : ℂ) : compOpCLM h f z = compFun φ f z := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · rw [compOpCLM_apply_of_mem h f hz, compFun_apply_of_mem φ f hz]
  · rw [(compOpCLM h f).apply_eq_zero_of_notMem hz, compFun_apply_of_notMem φ f hz]

/-- Identification of `compOpCLM` with any bounded operator acting as `f ↦ f ∘ φ` on the disc. -/
lemma compOpCLM_eq_of_forall_apply {α : ℝ} {φ : ℂ → ℂ} (h : HasBoundedCompOp α φ)
    {T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α}
    (hT : ∀ f : HarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1, T f z = f (φ z)) :
    compOpCLM h = T :=
  compOpCLM_unique (fun f _ hz ↦ compOpCLM_apply_of_mem h f hz) hT

/-- `compOpCLM` fixes every constant function in `HarmonicBlochSpace α`. -/
lemma compOpCLM_const {α : ℝ} {φ : ℂ → ℂ} (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (h : HasBoundedCompOp α φ) (c : ℂ) : compOpCLM h (const α c) = const α c :=
  ext_on_ball fun _ hz ↦ by
    rw [compOpCLM_apply_of_mem h _ hz, const_apply_of_mem α c (hφ hz), const_apply_of_mem α c hz]

/-- Pointwise harmonic Bloch weight factorization for `compOpCLM`. -/
lemma harmonicBlochWeight_compOpCLM_eq {α : ℝ} {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (h : HasBoundedCompOp α φ) (f : HarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    harmonicBlochWeight α (compOpCLM h f) z =
      bloWeightRatio α φ z * harmonicBlochWeight α f (φ z) := by
  rw [harmonicBlochWeight_congr α (fun _ hw ↦ compOpCLM_apply_of_mem h f hw) hz]
  exact harmonicBlochWeight_comp_eq_bloWeightRatio_mul α hφ f hz

/-- For `α > 0` and an analytic self-map `φ`, `C_φ` is bounded on `HarmonicBlochSpace α` if and
only if `bloWeightRatio α φ` is uniformly bounded on `Metric.ball (0 : ℂ) 1`. -/
theorem hasBoundedCompOp_iff_bloWeightRatio_bdd {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) :
    HasBoundedCompOp α φ ↔ ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, bloWeightRatio α φ z ≤ M := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨M, _, hM⟩ := bloWeightRatio_le_of_compCLM hα hφ.differentiableOn hφ.mapsTo T hT
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩
    exact ⟨compCLMOfBound α hφ.differentiableOn hφ.mapsTo M hM, fun f _ hz ↦
      compCLMOfBound_apply_of_mem α hφ.differentiableOn hφ.mapsTo M hM f hz⟩

/-- Closed Graph characterization of `HasBoundedCompOp α φ`. -/
theorem hasBoundedCompOp_iff_forall_mem {α : ℝ} {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    HasBoundedCompOp α φ ↔
      ∀ f : HarmonicBlochSpace α, SatisfiesHarmonicBlochBound α (fun z ↦ f (φ z)) := by
  constructor
  · rintro ⟨T, hT⟩ f
    exact (T f).satisfiesBound.congr (hT f)
  · intro hmem
    let toComp : HarmonicBlochSpace α → HarmonicBlochSpace α := fun f ↦
      mkOfHarmonicOnNhd α (fun w ↦ f (φ w))
        (harmonicOnNhd_comp_analyticOnNhd f.harmonicOnNhd hφ.differentiableOn hφ.mapsTo) (hmem f)
    have htoComp : ∀ (f : HarmonicBlochSpace α) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        toComp f z = f (φ z) := fun f _ hz ↦ mkOfHarmonicOnNhd_of_mem α _ _ _ hz
    let L : HarmonicBlochSpace α →ₗ[ℂ] HarmonicBlochSpace α :=
      { toFun := toComp
        map_add' := fun f g ↦ ext_on_ball fun _ hz ↦ by
          rw [htoComp (f + g) hz, add_apply, add_apply, htoComp f hz, htoComp g hz]
        map_smul' := fun c f ↦ ext_on_ball fun _ hz ↦ by
          rw [htoComp (c • f) hz, smul_apply, smul_apply, htoComp f hz, RingHom.id_apply] }
    have hgraph : ∀ (u : ℕ → HarmonicBlochSpace α) (x y : HarmonicBlochSpace α),
        Tendsto u atTop (𝓝 x) → Tendsto (L ∘ u) atTop (𝓝 y) → y = L x := by
      intro u x y hu hLu
      refine ext_on_ball fun z hz ↦ ?_
      have h1 : Tendsto (fun n ↦ (L (u n)) z) atTop (𝓝 (y z)) :=
        ((evalCLM (α := α) hz).continuous.tendsto y).comp hLu
      have h2 : Tendsto (fun n ↦ (u n) (φ z)) atTop (𝓝 (x (φ z))) :=
        ((evalCLM (α := α) (hφ.apply_mem_ball hz)).continuous.tendsto x).comp hu
      rw [show (fun n ↦ (L (u n)) z) = fun n ↦ (u n) (φ z) from
        funext fun n ↦ htoComp (u n) hz] at h1
      exact (tendsto_nhds_unique h1 h2).trans (htoComp x hz).symm
    exact ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) hgraph, fun f _ hz ↦ htoComp f hz⟩

/-- Extended-norm operator-bound characterization of `HasBoundedCompOp α φ`. -/
theorem hasBoundedCompOp_iff_exists_enorm_bound {α : ℝ} {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    HasBoundedCompOp α φ ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : HarmonicBlochSpace α,
        harmonicBlochENorm α (fun z ↦ f (φ z)) ≤ ENNReal.ofReal (C * ‖f‖) := by
  constructor
  · intro h
    refine ⟨‖compOpCLM h‖, norm_nonneg _, fun f ↦ ?_⟩
    rw [harmonicBlochENorm_congr α (fun _ hz ↦ (compOpCLM_apply_of_mem h f hz).symm),
      ← ofReal_norm_eq_harmonicBlochENorm]
    exact ENNReal.ofReal_le_ofReal ((compOpCLM h).le_opNorm f)
  · rintro ⟨C, _, hC⟩
    refine (hasBoundedCompOp_iff_forall_mem hφ).mpr fun f ↦ ?_
    rw [satisfiesHarmonicBlochBound_iff_harmonicBlochESeminorm_lt_top]
    have hle : harmonicBlochESeminorm α (fun z ↦ f (φ z)) ≤
        harmonicBlochENorm α (fun z ↦ f (φ z)) := by
      rw [harmonicBlochENorm_def]; exact le_add_self
    exact lt_of_le_of_lt (hle.trans (hC f)) ENNReal.ofReal_lt_top

/-- For `1 ≤ α`, every analytic self-map induces a bounded composition operator on
`HarmonicBlochSpace α`. -/
theorem hasBoundedCompOp_of_one_le {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    HasBoundedCompOp α φ :=
  ⟨compCLMOfOneLe hα hφ.differentiableOn hφ.mapsTo, fun f _ hz ↦
    compCLMOfOneLe_apply_of_mem hα hφ.differentiableOn hφ.mapsTo f hz⟩

/-- For `1 ≤ α`, `compOpCLM` agrees with `HarmonicBlochSpace.compCLMOfOneLe`. -/
lemma compOpCLM_eq_compCLMOfOneLe {α : ℝ} (hα : 1 ≤ α) {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (h : HasBoundedCompOp α φ) :
    compOpCLM h = compCLMOfOneLe hα hφ.differentiableOn hφ.mapsTo :=
  compOpCLM_eq_of_forall_apply h fun f _ hz ↦
    compCLMOfOneLe_apply_of_mem hα hφ.differentiableOn hφ.mapsTo f hz

/-- Essential-norm compactness criterion for `compOpCLM`. -/
lemma essentialNorm_compOpCLM_eq_zero_iff {α : ℝ} {φ : ℂ → ℂ} (h : HasBoundedCompOp α φ) :
    (compOpCLM h).essentialNorm = 0 ↔ IsCompactOperator (compOpCLM h) :=
  ContinuousLinearMap.essentialNorm_eq_zero_iff

/-- `φ` induces a bounded linear composition operator `C_φ` on `LittleHarmonicBlochSpace α`. -/
def HasBoundedLittleCompOp (α : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ T : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α,
    ∀ f : LittleHarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1,
      (T f : HarmonicBlochSpace α) z = (f : HarmonicBlochSpace α) (φ z)

/-- Equivalence characterization of `HasBoundedLittleCompOp`. -/
@[simp, grind =]
lemma hasBoundedLittleCompOp_iff (α : ℝ) (φ : ℂ → ℂ) :
    HasBoundedLittleCompOp α φ ↔
      ∃ T : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α,
        ∀ f : LittleHarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1,
          (T f : HarmonicBlochSpace α) z = (f : HarmonicBlochSpace α) (φ z) :=
  Iff.rfl

/-- Uniqueness of the bounded composition operator `C_φ` on `LittleHarmonicBlochSpace α`. -/
lemma littleCompOpCLM_unique {α : ℝ} {φ : ℂ → ℂ}
    {S T : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α}
    (hS : ∀ f : LittleHarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1,
      (S f : HarmonicBlochSpace α) z = (f : HarmonicBlochSpace α) (φ z))
    (hT : ∀ f : LittleHarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1,
      (T f : HarmonicBlochSpace α) z = (f : HarmonicBlochSpace α) (φ z)) : S = T := by
  ext1 f
  exact Subtype.ext (ext_on_ball fun z hz ↦ (hS f z hz).trans (hT f z hz).symm)

/-- The unique continuous linear composition operator `C_φ` on `LittleHarmonicBlochSpace α`. -/
noncomputable def littleCompOpCLM {α : ℝ} {φ : ℂ → ℂ} (h : HasBoundedLittleCompOp α φ) :
    LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α :=
  Classical.choose ((hasBoundedLittleCompOp_iff α φ).mp h)

/-- Definitional equality for `littleCompOpCLM`. -/
lemma littleCompOpCLM_def {α : ℝ} {φ : ℂ → ℂ} (h : HasBoundedLittleCompOp α φ) :
    littleCompOpCLM h = Classical.choose ((hasBoundedLittleCompOp_iff α φ).mp h) := by
  rw [littleCompOpCLM]

/-- Pointwise evaluation of `littleCompOpCLM` inside `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
lemma coe_littleCompOpCLM_apply_of_mem {α : ℝ} {φ : ℂ → ℂ} (h : HasBoundedLittleCompOp α φ)
    (f : LittleHarmonicBlochSpace α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (littleCompOpCLM h f : HarmonicBlochSpace α) z = (f : HarmonicBlochSpace α) (φ z) := by
  rw [littleCompOpCLM_def]
  exact Classical.choose_spec ((hasBoundedLittleCompOp_iff α φ).mp h) f z hz

/-- Identification of `littleCompOpCLM` with any bounded operator on `LittleHarmonicBlochSpace α`
acting as `f ↦ f ∘ φ` on `Metric.ball (0 : ℂ) 1`. -/
lemma littleCompOpCLM_eq_of_forall_apply {α : ℝ} {φ : ℂ → ℂ} (h : HasBoundedLittleCompOp α φ)
    {T : LittleHarmonicBlochSpace α →L[ℂ] LittleHarmonicBlochSpace α}
    (hT : ∀ f : LittleHarmonicBlochSpace α, ∀ z ∈ ball (0 : ℂ) 1,
      (T f : HarmonicBlochSpace α) z = (f : HarmonicBlochSpace α) (φ z)) :
    littleCompOpCLM h = T :=
  littleCompOpCLM_unique (fun f _ hz ↦ coe_littleCompOpCLM_apply_of_mem h f hz) hT

/-- Closed Graph characterization of `HasBoundedLittleCompOp α φ`. -/
theorem hasBoundedLittleCompOp_iff_forall_mem {α : ℝ} {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ) :
    HasBoundedLittleCompOp α φ ↔
      ∀ f : LittleHarmonicBlochSpace α,
        SatisfiesLittleHarmonicBlochBound α (fun z ↦ (f : HarmonicBlochSpace α) (φ z)) := by
  constructor
  · rintro ⟨T, hT⟩ f
    exact ((mem_littleHarmonicBlochSubmodule_iff).mp (T f).2).congr (hT f)
  · intro hmem
    let toComp : LittleHarmonicBlochSpace α → LittleHarmonicBlochSpace α := fun f ↦
      let hharm := harmonicOnNhd_comp_analyticOnNhd
        (f : HarmonicBlochSpace α).harmonicOnNhd hφ.differentiableOn hφ.mapsTo
      let hbd := (hmem f).satisfiesHarmonicBlochBound hharm
      let g := mkOfHarmonicOnNhd α (fun w ↦ (f : HarmonicBlochSpace α) (φ w)) hharm hbd
      ⟨g, (mem_littleHarmonicBlochSubmodule_iff).mpr
        ((hmem f).congr fun _ hz ↦ (mkOfHarmonicOnNhd_of_mem α _ hharm hbd hz).symm)⟩
    have htoComp : ∀ (f : LittleHarmonicBlochSpace α) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        (toComp f : HarmonicBlochSpace α) z = (f : HarmonicBlochSpace α) (φ z) := fun f _ hz ↦ by
      dsimp only [toComp]
      exact mkOfHarmonicOnNhd_of_mem α _ _ _ hz
    let L : LittleHarmonicBlochSpace α →ₗ[ℂ] LittleHarmonicBlochSpace α :=
      { toFun := toComp
        map_add' := fun f g ↦ Subtype.ext <| ext_on_ball fun _ hz ↦ by
          rw [htoComp (f + g) hz, Submodule.coe_add, Submodule.coe_add, add_apply, add_apply,
            htoComp f hz, htoComp g hz]
        map_smul' := fun c f ↦ Subtype.ext <| ext_on_ball fun _ hz ↦ by
          rw [htoComp (c • f) hz, RingHom.id_apply, Submodule.coe_smul, Submodule.coe_smul,
            smul_apply, smul_apply, htoComp f hz] }
    have hgraph : ∀ (u : ℕ → LittleHarmonicBlochSpace α) (x y : LittleHarmonicBlochSpace α),
        Tendsto u atTop (𝓝 x) → Tendsto (L ∘ u) atTop (𝓝 y) → y = L x := by
      intro u x y hu hLu
      refine Subtype.ext <| ext_on_ball fun z hz ↦ ?_
      have h1 : Tendsto (fun n ↦ (L (u n) : HarmonicBlochSpace α) z) atTop
          (𝓝 ((y : HarmonicBlochSpace α) z)) :=
        (((evalCLM (α := α) hz).continuous.comp continuous_subtype_val).tendsto y).comp hLu
      have h2 : Tendsto (fun n ↦ (u n : HarmonicBlochSpace α) (φ z)) atTop
          (𝓝 ((x : HarmonicBlochSpace α) (φ z))) :=
        (((evalCLM (α := α) (hφ.apply_mem_ball hz)).continuous.comp
          continuous_subtype_val).tendsto x).comp hu
      rw [show (fun n ↦ (L (u n) : HarmonicBlochSpace α) z) =
        fun n ↦ (u n : HarmonicBlochSpace α) (φ z) from funext fun n ↦ htoComp (u n) hz] at h1
      exact (tendsto_nhds_unique h1 h2).trans (htoComp x hz).symm
    exact ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) hgraph, fun f _ hz ↦ htoComp f hz⟩

/-- Boundedness of `C_φ` on `LittleHarmonicBlochSpace α` (`α > 0`) implies uniform boundedness of
`bloWeightRatio α φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem bloWeightRatio_bdd_of_hasBoundedLittleCompOp {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedLittleCompOp α φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ ball (0 : ℂ) 1, bloWeightRatio α φ z ≤ M :=
  bloWeightRatio_le_of_littleCompCLM hα hφ.differentiableOn hφ.mapsTo (littleCompOpCLM h)
    fun f _ hz ↦ coe_littleCompOpCLM_apply_of_mem h f hz

/-- Every composition operator bounded on `LittleHarmonicBlochSpace α` (`α > 0`) is also bounded
on `HarmonicBlochSpace α`. -/
theorem hasBoundedCompOp_of_hasBoundedLittleCompOp {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ) (h : HasBoundedLittleCompOp α φ) : HasBoundedCompOp α φ := by
  obtain ⟨M, _, hM⟩ := bloWeightRatio_bdd_of_hasBoundedLittleCompOp hα hφ h
  exact (hasBoundedCompOp_iff_bloWeightRatio_bdd hα hφ).mpr ⟨M, hM⟩

/-- Essential-norm compactness criterion for `littleCompOpCLM`. -/
lemma essentialNorm_littleCompOpCLM_eq_zero_iff {α : ℝ} {φ : ℂ → ℂ}
    (h : HasBoundedLittleCompOp α φ) :
    (littleCompOpCLM h).essentialNorm = 0 ↔ IsCompactOperator (littleCompOpCLM h) :=
  ContinuousLinearMap.essentialNorm_eq_zero_iff

end CompositionOperators

/-! ### Section 4: Harmonic Bloch Space Structure and Bounded-Below Predicates -/

section BlochSpaceAndBoundedBelow

/-- Explicit supremum formula for the harmonic `α`-Bloch seminorm via Wirtinger derivatives. -/
theorem harmonicBloch_seminorm_eq_iSup (α : ℝ) (f : HarmonicBlochSpace α) :
    f.seminorm =
      ⨆ z : ball (0 : ℂ) 1,
        (1 - ‖(z : ℂ)‖ ^ 2) ^ α *
          (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) := by
  rw [HarmonicBlochSpace.seminorm_def]
  exact iSup_congr fun z ↦ harmonicBlochWeight_apply α f z

/-- Full Banach-space norm decomposition `‖f‖ = ‖f 0‖ + f.seminorm` on `HarmonicBlochSpace α`. -/
theorem harmonicBloch_norm_eq (α : ℝ) (f : HarmonicBlochSpace α) :
    ‖f‖ = ‖f 0‖ + f.seminorm := norm_eq_norm_zero_add_seminorm f

/-- Classical harmonic Bloch seminorm formula at `α = 1`, matching Colonna's expression. -/
theorem harmonicBloch_one_seminorm_eq (f : HarmonicBlochSpace 1) :
    f.seminorm =
      ⨆ z : ball (0 : ℂ) 1,
        (1 - ‖(z : ℂ)‖ ^ 2) *
          (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) := by
  rw [harmonicBloch_seminorm_eq_iSup]
  exact iSup_congr fun _ ↦ by rw [Real.rpow_one]

/-- Membership characterization for `littleHarmonicBlochSubmodule α` via boundary vanishing of the
weighted Wirtinger derivatives. -/
theorem mem_littleHarmonicBloch_iff (α : ℝ) (f : HarmonicBlochSpace α) :
    f ∈ littleHarmonicBlochSubmodule α ↔
      Tendsto
        (fun z : ℂ ↦
          (1 - ‖z‖ ^ 2) ^ α * (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖))
        (Filter.comap norm (𝓝[<] (1 : ℝ))) (𝓝 (0 : ℝ)) := by
  rw [mem_littleHarmonicBlochSubmodule_iff, satisfiesLittleHarmonicBlochBound_iff_tendsto,
    harmonicBlochWeight_def]

/-- `HarmonicBlochSpace α` is complete, and `littleHarmonicBlochSubmodule α` is a closed
subspace (hence `LittleHarmonicBlochSpace α` is also complete). -/
theorem harmonicBloch_banach_and_little_isClosed (α : ℝ) :
    CompleteSpace (HarmonicBlochSpace α) ∧
      IsClosed (littleHarmonicBlochSubmodule α : Set (HarmonicBlochSpace α)) ∧
      CompleteSpace (LittleHarmonicBlochSpace α) :=
  ⟨inferInstance, isClosed_littleHarmonicBlochSubmodule α, inferInstance⟩

/-- An operator `T` on `HarmonicBlochSpace α` is bounded below in the harmonic Bloch seminorm. -/
def IsSeminormBoundedBelow (α : ℝ) (T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) :
    Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ f : HarmonicBlochSpace α, ε * f.seminorm ≤ (T f).seminorm

/-- Equivalence characterization of `IsSeminormBoundedBelow`. -/
@[simp, grind =]
lemma isSeminormBoundedBelow_iff (α : ℝ) (T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) :
    IsSeminormBoundedBelow α T ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ f : HarmonicBlochSpace α, ε * f.seminorm ≤ (T f).seminorm :=
  Iff.rfl

/-- An operator `T` on `HarmonicBlochSpace α` is bounded below in the full Banach-space norm. -/
def IsNormBoundedBelow (α : ℝ) (T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ f : HarmonicBlochSpace α, ε * ‖f‖ ≤ ‖T f‖

/-- Equivalence characterization of `IsNormBoundedBelow`. -/
@[simp, grind =]
lemma isNormBoundedBelow_iff (α : ℝ) (T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) :
    IsNormBoundedBelow α T ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ f : HarmonicBlochSpace α, ε * ‖f‖ ≤ ‖T f‖ :=
  Iff.rfl

/-- An operator `T` on `HarmonicBlochSpace α` is seminorm bounded below on functions vanishing at
the origin. -/
def IsZeroNormalizedSeminormBoundedBelow (α : ℝ)
    (T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ f : HarmonicBlochSpace α, f 0 = 0 → ε * f.seminorm ≤ (T f).seminorm

/-- Equivalence characterization of `IsZeroNormalizedSeminormBoundedBelow`. -/
@[simp, grind =]
lemma isZeroNormalizedSeminormBoundedBelow_iff (α : ℝ)
    (T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α) :
    IsZeroNormalizedSeminormBoundedBelow α T ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ f : HarmonicBlochSpace α, f 0 = 0 → ε * f.seminorm ≤ (T f).seminorm :=
  Iff.rfl

/-- Seminorm boundedness below implies seminorm boundedness below on functions vanishing at `0`. -/
lemma IsSeminormBoundedBelow.toZeroNormalized {α : ℝ}
    {T : HarmonicBlochSpace α →L[ℂ] HarmonicBlochSpace α} (h : IsSeminormBoundedBelow α T) :
    IsZeroNormalizedSeminormBoundedBelow α T :=
  let ⟨ε, hε, hbd⟩ := h
  ⟨ε, hε, fun f _ ↦ hbd f⟩

end BlochSpaceAndBoundedBelow

/-! ### Section 5: Radial Weight Extremal Properties (`H_{n,α}` and `r_n`) -/

section RadialWeightProperties

/-- Maximum attainment of `harmonicBlochRadialWeight n α` on `[0, 1]` at `r_n`, with `sSup`. -/
theorem radialWeight_isMaxOn_unitInterval {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    IsMaxOn (harmonicBlochRadialWeight n α) (Icc 0 1) (harmonicBlochRadialPeak n α) ∧
      sSup (harmonicBlochRadialWeight n α '' Icc 0 1) =
        harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α) := by
  have hmax := isMaxOn_harmonicBlochRadialWeight_peak hn hα
  have hmem : harmonicBlochRadialPeak n α ∈ Icc (0 : ℝ) 1 :=
    ⟨harmonicBlochRadialPeak_nonneg n α, harmonicBlochRadialPeak_le_one n hα⟩
  refine ⟨hmax, le_antisymm ?_ ?_⟩
  · exact csSup_le ⟨_, _, hmem, rfl⟩ (by rintro _ ⟨_, hx, rfl⟩; exact hmax hx)
  · exact le_csSup ⟨_, by rintro _ ⟨_, hx, rfl⟩; exact hmax hx⟩ ⟨_, hmem, rfl⟩

/-- Exact piecewise evaluation of `harmonicBlochRadialWeight n α` at its peak `r_n`. -/
theorem radialWeight_peak_value {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    harmonicBlochRadialWeight n α (harmonicBlochRadialPeak n α) =
      if n = 1 then 1
      else (2 * α / ((n : ℝ) - 1 + 2 * α)) ^ α *
        (((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α)) ^ (((n : ℝ) - 1) / 2) := by
  split_ifs with h1
  · subst h1; exact harmonicBlochRadialWeight_peak_one
  · exact harmonicBlochRadialWeight_peak_of_two_le (by omega) hα

/-- Piecewise formula for the radial peak `r_n` (`0` for `n = 1`, half-power for `n ≥ 2`). -/
theorem radialPeak_value {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    harmonicBlochRadialPeak n α =
      if n = 1 then 0 else (((n : ℝ) - 1) / ((n : ℝ) - 1 + 2 * α)) ^ (1 / 2 : ℝ) := by
  split_ifs with h1
  · subst h1; exact harmonicBlochRadialPeak_one α
  · rw [harmonicBlochRadialPeak_of_two_le (by omega), Real.sqrt_eq_rpow]

/-- Monotonicity of `harmonicBlochRadialWeight n α`: increasing on `[0, r_n]` and decreasing on
`[r_n, 1]`. -/
theorem radialWeight_monotone_antitone {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    MonotoneOn (harmonicBlochRadialWeight n α) (Icc 0 (harmonicBlochRadialPeak n α)) ∧
      AntitoneOn (harmonicBlochRadialWeight n α) (Icc (harmonicBlochRadialPeak n α) 1) :=
  ⟨monotoneOn_harmonicBlochRadialWeight_left hn hα,
    antitoneOn_harmonicBlochRadialWeight_right hn hα⟩

/-- Antitonicity, minimum attainment, `sInf` identity, and closed form of
`harmonicBlochRadialWeight n α` on `[r_n, r_{n+1}]`. -/
theorem radialWeight_annulus_min {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    AntitoneOn (harmonicBlochRadialWeight n α)
        (Icc (harmonicBlochRadialPeak n α) (harmonicBlochRadialPeak (n + 1) α)) ∧
      IsMinOn (harmonicBlochRadialWeight n α)
        (Icc (harmonicBlochRadialPeak n α) (harmonicBlochRadialPeak (n + 1) α))
        (harmonicBlochRadialPeak (n + 1) α) ∧
      sInf (harmonicBlochRadialWeight n α ''
        Icc (harmonicBlochRadialPeak n α) (harmonicBlochRadialPeak (n + 1) α)) =
        harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) ∧
      harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) =
        (2 * α / ((n : ℝ) + 2 * α)) ^ α *
          ((n : ℝ) / ((n : ℝ) + 2 * α)) ^ (((n : ℝ) - 1) / 2) := by
  have hmin := isMinOn_harmonicBlochRadialWeight_peak_succ hn hα
  have hmem : harmonicBlochRadialPeak (n + 1) α ∈
      Icc (harmonicBlochRadialPeak n α) (harmonicBlochRadialPeak (n + 1) α) :=
    ⟨harmonicBlochRadialPeak_mono hn hα, le_rfl⟩
  have hinf : sInf (harmonicBlochRadialWeight n α ''
      Icc (harmonicBlochRadialPeak n α) (harmonicBlochRadialPeak (n + 1) α)) =
      harmonicBlochRadialWeight n α (harmonicBlochRadialPeak (n + 1) α) :=
    le_antisymm
      (csInf_le ⟨_, by rintro _ ⟨_, hx, rfl⟩; exact hmin hx⟩ ⟨_, hmem, rfl⟩)
      (le_csInf ⟨_, _, hmem, rfl⟩ (by rintro _ ⟨_, hx, rfl⟩; exact hmin hx))
  exact ⟨antitoneOn_harmonicBlochRadialWeight_peak_interval hn hα, hmin, hinf,
    harmonicBlochRadialWeight_peak_succ hn hα⟩

/-- Asymptotic limit `n^α * min_{x ∈ [r_n, r_{n+1}]} H_{n,α}(x) → (2α / e)^α` as `n → ∞`. -/
theorem tendsto_rpow_mul_radialWeight_annulus_min {α : ℝ} (hα : 0 < α) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ α *
        sInf (harmonicBlochRadialWeight n α ''
          Icc (harmonicBlochRadialPeak n α) (harmonicBlochRadialPeak (n + 1) α)))
      atTop (𝓝 ((2 * α / Real.exp 1) ^ α)) := by
  refine (tendsto_rpow_mul_harmonicBlochRadialWeight_peak_succ hα).congr' ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  dsimp only
  rw [(radialWeight_annulus_min hα hn).2.2.1]

end RadialWeightProperties

end Papers.arxiv_2202_04326

end
