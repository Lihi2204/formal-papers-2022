module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import Papers.arxiv_2203_12349.WeightedBergman

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Hardy Spaces $H^p(\mathbb{D})$ ($0 < p < \infty$), Möbius Action, and $H^2$ Reduction

Formalizes the Section 1 $H^p(\mathbb{D})$ infrastructure (`0 < p < ∞`) on the canonical carrier
`Complex.DiskHardySpace p` for Aleksei Kulikov, *Functionals with extrema at reproducing kernels*
(`arXiv:2203.12349`):

1. **Quasi-normed Hardy API (`0 < p < ∞`)**: `hardyConstOne`, `norm_hardyConstOne`,
   `hardy_norm_nonneg`, `hardy_norm_rpow_eq_iSup`, `hardy_radialMean_le_norm_rpow`,
   `tendsto_hardy_radialMean`, `hardy_norm_smul`, `hardy_norm_apply_le`, and `hardyRadDil`.
2. **Isometric Möbius action and normalized reproducing kernels**: `hardyMoebiusAct`,
   `norm_hardyMoebiusAct`, `hypMeasure_superlevel_hardyMoebiusAct`, `hardyReproKernel`, and
   `norm_hardyReproKernel`.
3. **Blaschke $H^2$ majorant reduction, `\eqref{pointb}`, and uniform boundary decay**:
   `exists_diskHardySpaceTwo_majorant` (every `f : Complex.DiskHardySpace p` admits
   `u : Complex.DiskHardySpace 2` with `‖f z‖ ^ p ≤ ‖u z‖ ^ 2` on `Metric.ball 0 1` and
   `‖u‖ ^ 2 ≤ ‖f‖ ^ p`), `hardy_point_bound` (`\eqref{pointb}`), and `tendsto_hardy_weight_zero`
   (`main.tex:215`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349»`:

* `hardyConstOne`, `norm_hardyConstOne`, `hardyRadDil`, `norm_hardyRadDil_le`
* `hardyMoebiusAct`, `norm_hardyMoebiusAct`, `hypMeasure_superlevel_hardyMoebiusAct`,
  `hardyReproKernel`, `norm_hardyReproKernel`
* `exists_diskHardySpaceTwo_majorant`, `hardy_point_bound`, `tendsto_hardy_weight_zero`

## Source correspondence

* `main.tex` (`arXiv:2203.12349`), Section 1:
  - Lines 192--195, 205: `hardyConstOne`, `norm_hardyConstOne`.
  - Lines 212--215 (`\eqref{pointb}` and boundary decay): `hardy_point_bound`,
    `tendsto_hardy_weight_zero`.
  - Lines 247--251: `hardyMoebiusAct`, `norm_hardyMoebiusAct`,
    `hypMeasure_superlevel_hardyMoebiusAct`, `hardyReproKernel`, `norm_hardyReproKernel`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2203_12349

/-! ### 1. General $0 < p < \infty$ API on `Complex.DiskHardySpace p` -/

section HardyZeroP

private lemma polydiscRadialMean_one_eq {p : ℝ} (f : (Fin 1 → ℂ) → ℂ) (r : Fin 1 → ℝ) :
    polydiscRadialMean p f r =
      Complex.DiskHardySpace.radialMean p (fun z ↦ f (fun _ ↦ z)) (r 0) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [polydiscRadialMean_def, Complex.DiskHardySpace.radialMean_def]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ)))
      (polydiscTorusMeasure 1) unitCircleMeasure := by
    rw [polydiscTorusMeasure_def, unitCircleMeasure_def]
    exact MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := 1)) (Fin 1)
  rw [← hmp.symm.integral_comp']
  congr 1; funext θ₀
  have hpt :
      polydiscRadialPoint r ((MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ))).symm θ₀) =
        fun _ : Fin 1 ↦ (r 0 : ℂ) * circleChar θ₀ := by
    ext i; fin_cases i; simp [polydiscRadialPoint_apply, circleChar_def]
  rw [hpt]

/-- Nonnegativity of `‖f‖` on `Complex.DiskHardySpace p` for all `p : ℝ`. -/
theorem hardy_norm_nonneg (p : ℝ) (f : Complex.DiskHardySpace p) : 0 ≤ ‖f‖ :=
  PolydiscHardy.norm_nonneg f.toPolydisc

/-- `‖f‖ ^ p = ⨆ r ∈ [0, 1), radialMean p f r` for all `0 < p` and
`f : Complex.DiskHardySpace p`. -/
theorem hardy_norm_rpow_eq_iSup {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    ‖f‖ ^ p =
      ⨆ r : {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1}, Complex.DiskHardySpace.radialMean p f r.1 := by
  let _ : Fact (0 < p) := ⟨hp⟩
  rw [Complex.DiskHardySpace.norm_eq_toPolydisc, PolydiscHardy.norm_rpow_eq_iSup]
  let e : {r : Fin 1 → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} ≃ {r : ℝ // r ∈ Set.Ico (0 : ℝ) 1} :=
    { toFun := fun r ↦ ⟨r.1 0, r.2 0⟩, invFun := fun r ↦ ⟨fun _ ↦ r.1, fun _ ↦ r.2⟩
      left_inv := fun r ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
      right_inv := fun _ ↦ rfl }
  rw [← e.iSup_comp]; congr 1; funext r
  exact polydiscRadialMean_one_eq f.toPolydisc r.1

/-- Every radial mean on `[0, 1)` is at most `‖f‖ ^ p` for `0 < p`. -/
theorem hardy_radialMean_le_norm_rpow {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.DiskHardySpace.radialMean p f r ≤ ‖f‖ ^ p := by
  let _ : Fact (0 < p) := ⟨hp⟩
  exact (polydiscRadialMean_one_eq f.toPolydisc (fun _ ↦ r)).symm.trans_le
    (PolydiscHardy.polydiscRadialMean_le_norm_rpow f.toPolydisc (r := fun _ ↦ r) (fun _ ↦ hr))

/-- Convergence `radialMean p f r → ‖f‖ ^ p` as `r → 1⁻` for all `0 < p`. -/
theorem tendsto_hardy_radialMean {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    Tendsto (Complex.DiskHardySpace.radialMean p f) (𝓝[<] (1 : ℝ)) (𝓝 (‖f‖ ^ p)) := by
  let _ : Fact (0 < p) := ⟨hp⟩
  have h := PolydiscHardy.tendsto_polydiscRadialMean_diag f.toPolydisc
  rwa [show (fun t : ℝ ↦ polydiscRadialMean p f.toPolydisc (fun _ ↦ t)) =
      Complex.DiskHardySpace.radialMean p f from funext fun r ↦
        polydiscRadialMean_one_eq f.toPolydisc (fun _ ↦ r),
    ← Complex.DiskHardySpace.norm_eq_toPolydisc] at h

/-- Bounding `‖f‖ ≤ M` from uniform radial mean bounds `radialMean p f r ≤ M ^ p` (`0 < p`). -/
theorem hardy_norm_le_of_forall_radialMean_le {p : ℝ} (hp : 0 < p)
    (f : Complex.DiskHardySpace p) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r : ℝ, r ∈ Set.Ico (0 : ℝ) 1 → Complex.DiskHardySpace.radialMean p f r ≤ M ^ p) :
    ‖f‖ ≤ M := by
  have hpow : ‖f‖ ^ p ≤ M ^ p := (hardy_norm_rpow_eq_iSup hp f) ▸ ciSup_le fun r ↦ h r.1 r.2
  calc ‖f‖ = (‖f‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (hardy_norm_nonneg p f), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hardy_norm_nonneg p f) p) hpow (by positivity)
    _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Homogeneity `‖c • f‖ = ‖c‖ * ‖f‖` on `Complex.DiskHardySpace p` for all `0 < p`. -/
@[simp]
theorem hardy_norm_smul {p : ℝ} (hp : 0 < p) (c : ℂ) (f : Complex.DiskHardySpace p) :
    ‖c • f‖ = ‖c‖ * ‖f‖ := by
  let _ : Fact (0 < p) := ⟨hp⟩
  exact PolydiscHardy.norm_smul c f.toPolydisc

/-- Negation invariance `‖-f‖ = ‖f‖` on `Complex.DiskHardySpace p` for all `0 < p`. -/
@[simp]
theorem hardy_norm_neg {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    ‖-f‖ = ‖f‖ := by
  let _ : Fact (0 < p) := ⟨hp⟩
  exact PolydiscHardy.norm_neg f.toPolydisc

/-- Definite vanishing characterization `‖f‖ = 0 ↔ ∀ z ∈ Metric.ball 0 1, f z = 0` for `0 < p`. -/
theorem hardy_norm_eq_zero_iff {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    ‖f‖ = 0 ↔ ∀ z ∈ ball (0 : ℂ) 1, f z = 0 := by
  let _ : Fact (0 < p) := ⟨hp⟩
  let _ : AddCommGroup (PolydiscHardy p 1) := PolydiscHardy.instAddCommGroup
  rw [Complex.DiskHardySpace.norm_eq_toPolydisc, PolydiscHardy.norm_eq_zero,
    PolydiscHardy.ext_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · simpa [Complex.DiskHardySpace.apply_eq_toPolydisc] using
      h (fun _ ↦ z) (Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz)
  · have hzeq : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hzeq] at hz ⊢
    have hz0 : z 0 ∈ ball (0 : ℂ) 1 :=
      Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mp hz
    simpa [Complex.DiskHardySpace.apply_eq_toPolydisc] using h (z 0) hz0

/-- Pointwise interior bound `‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖f‖` for `0 < p`. -/
theorem hardy_norm_apply_le {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ((1 + ‖z‖) / (1 - ‖z‖)) ^ (1 / p) * ‖f‖ := by
  let _ : Fact (0 < p) := ⟨hp⟩
  simpa only [Fin.prod_univ_one, Complex.DiskHardySpace.apply_eq_toPolydisc,
    Complex.DiskHardySpace.norm_eq_toPolydisc] using
    PolydiscHardy.norm_apply_le f.toPolydisc (z := fun _ ↦ z)
      (Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz)

/-- The constant function `1` in `Complex.DiskHardySpace p` (`0 < p`). -/
def hardyConstOne (p : ℝ) (hp : 0 < p) : Complex.DiskHardySpace p :=
  let _ : Fact (0 < p) := ⟨hp⟩
  ⟨PolydiscHardy.monomial p 1 0⟩

/-- On `Metric.ball (0 : ℂ) 1`, `hardyConstOne p hp` evaluates to `1`. -/
@[simp, grind =]
theorem hardyConstOne_apply_of_mem (p : ℝ) (hp : 0 < p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyConstOne p hp z = 1 := by
  let _ : Fact (0 < p) := ⟨hp⟩
  simpa [hardyConstOne, Complex.DiskHardySpace.apply_eq_toPolydisc] using
    PolydiscHardy.monomial_apply_of_mem (p := p) (d := 1) 0
      (Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz)

/-- Outside `Metric.ball (0 : ℂ) 1`, `hardyConstOne p hp` vanishes. -/
@[grind =]
theorem hardyConstOne_apply_of_notMem (p : ℝ) (hp : 0 < p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hardyConstOne p hp z = 0 :=
  (hardyConstOne p hp).eq_zero_of_notMem hz

/-- The constant function `1` has unit norm in `Complex.DiskHardySpace p` (`0 < p`). -/
@[simp]
theorem norm_hardyConstOne (p : ℝ) (hp : 0 < p) : ‖hardyConstOne p hp‖ = 1 := by
  let _ : Fact (0 < p) := ⟨hp⟩
  exact PolydiscHardy.norm_monomial p 1 0

/-- Radial dilation `f_r(z) = f(r z)` on `Complex.DiskHardySpace p` for all `0 < p` and
`0 ≤ r < 1`. -/
def hardyRadDil (p : ℝ) (hp : 0 < p) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : Complex.DiskHardySpace p) : Complex.DiskHardySpace p :=
  let _ : Fact (0 < p) := ⟨hp⟩
  ⟨PolydiscHardy.radDil hr0 hr1 f.toPolydisc⟩

/-- Evaluation of `hardyRadDil` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem hardyRadDil_apply_of_mem (p : ℝ) (hp : 0 < p) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyRadDil p hp r hr0 hr1 f z = f ((r : ℂ) * z) := by
  let _ : Fact (0 < p) := ⟨hp⟩
  exact PolydiscHardy.radDil_apply_of_mem hr0 hr1 f.toPolydisc
    (Complex.DiskHardySpace.mem_unitPolydisc_one_iff.mpr hz)

/-- `‖hardyRadDil p hp r hr0 hr1 f‖ ^ p = radialMean p f r` for `0 < p`. -/
theorem norm_hardyRadDil_rpow {p : ℝ} (hp : 0 < p) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : Complex.DiskHardySpace p) :
    ‖hardyRadDil p hp r hr0 hr1 f‖ ^ p = Complex.DiskHardySpace.radialMean p f r := by
  let _ : Fact (0 < p) := ⟨hp⟩
  have h := PolydiscHardy.norm_dilate_rpow hr0 hr1 f.toPolydisc
  rwa [polydiscRadialMean_one_eq] at h

/-- `hardyRadDil` is a contraction on `Complex.DiskHardySpace p` (`0 < p`). -/
theorem norm_hardyRadDil_le {p : ℝ} (hp : 0 < p) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : Complex.DiskHardySpace p) : ‖hardyRadDil p hp r hr0 hr1 f‖ ≤ ‖f‖ := by
  let _ : Fact (0 < p) := ⟨hp⟩
  exact PolydiscHardy.norm_radDil_le hr0 hr1 f.toPolydisc

end HardyZeroP

/-! ### 2. Isometric Möbius Action and Normalized Reproducing Kernels in $H^p$ -/

section HardyMoebius

private lemma one_sub_mul_mem_slitPlane_closed {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - w * z ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hmul : ‖w * z‖ < 1 := by
    rw [norm_mul]
    nlinarith [_root_.norm_nonneg w, _root_.norm_nonneg z]
  have hre := Complex.re_le_norm (w * z)
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma one_sub_mul_mem_slitPlane_open {w z : ℂ} (hwz : ‖w * z‖ < 1) :
    1 - w * z ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hre := Complex.re_le_norm (w * z)
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma norm_discMoebius_le_one {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖discMoebius w z‖ ≤ 1 := by
  have hden := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane_closed hw hz)
  have hid := one_sub_norm_sq_discMoebius w z hden
  have hnn : 0 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - w * z‖ ^ 2 := by
    refine div_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _) <;> nlinarith [_root_.norm_nonneg w,
      _root_.norm_nonneg z]
  have hsq : ‖discMoebius w z‖ ^ 2 ≤ 1 := by linarith
  nlinarith [_root_.norm_nonneg (discMoebius w z)]

private lemma norm_discMoebius_eq_one {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ = 1) :
    ‖discMoebius w z‖ = 1 := by
  have hden := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane_closed hw hz.le)
  have hid := one_sub_norm_sq_discMoebius w z hden
  rw [hz, one_pow, sub_self, mul_zero, zero_div] at hid
  have hsq : ‖discMoebius w z‖ ^ 2 = 1 := by linarith
  nlinarith [_root_.norm_nonneg (discMoebius w z)]

private lemma hardyMoebiusAct_raw_differentiableOn {p : ℝ} {w : ℂ} (hw : ‖w‖ < 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (f : Complex.DiskHardySpace p) :
    ∃ R : ℝ, 1 < R ∧ DifferentiableOn ℂ
      (fun z ↦ f ((s : ℂ) * discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
        (1 - w * z) ^ ((2 / p : ℝ) : ℂ)) (ball (0 : ℂ) R) := by
  let U : Set ℂ := {z : ℂ | ‖w * z‖ < 1 ∧ ‖(s : ℂ) * discMoebius w z‖ < 1}
  have hcont_m : ContinuousOn (discMoebius w) {z : ℂ | ‖w * z‖ < 1} := by
    refine (continuous_id.sub continuous_const).continuousOn.div
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn fun z hz ↦ ?_
    exact Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane_open hz)
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | ‖w * z‖ < 1} :=
      isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_id)) continuous_const
    have h2 : ContinuousOn (fun z : ℂ ↦ ‖(s : ℂ) * discMoebius w z‖) {z : ℂ | ‖w * z‖ < 1} :=
      (continuousOn_const.mul hcont_m).norm
    exact h2.isOpen_inter_preimage h1 (isOpen_Iio (a := (1 : ℝ)))
  have hsub : closedBall (0 : ℂ) 1 ⊆ U := fun z hz ↦ by
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hmul : ‖w * z‖ < 1 := by
      rw [norm_mul]; nlinarith [_root_.norm_nonneg w, _root_.norm_nonneg z]
    have hdm : ‖(s : ℂ) * discMoebius w z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
      exact (mul_le_of_le_one_right hs0 (norm_discMoebius_le_one hw hz1)).trans_lt hs1
    exact ⟨hmul, hdm⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    hU_open hsub
  refine ⟨1 + δ / 2, by linarith, fun z hz ↦ ?_⟩
  have hzU : z ∈ U := by
    by_cases hz1 : ‖z‖ ≤ 1
    · exact hsub (mem_closedBall_zero_iff.mpr hz1)
    · push Not at hz1
      have hzn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz1)
      refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨((‖z‖⁻¹ : ℝ) : ℂ) * z, ?_, ?_⟩)
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (zero_lt_one.trans hz1)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzn)]
      · have hdiff : z - ((‖z‖⁻¹ : ℝ) : ℂ) * z = (((1 - ‖z‖⁻¹) : ℝ) : ℂ) * z := by
          push_cast; ring
        rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hz1.le)), sub_mul, one_mul,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzn)]
        linarith [mem_ball_zero_iff.mp hz]
  have hden_slit : 1 - w * z ∈ Complex.slitPlane := one_sub_mul_mem_slitPlane_open hzU.1
  have hm_at : DifferentiableAt ℂ (discMoebius w) z :=
    (hasDerivAt_discMoebius w z (Complex.slitPlane_ne_zero hden_slit)).differentiableAt
  have hf_at : DifferentiableAt ℂ (fun ζ ↦ f ((s : ℂ) * ζ)) (discMoebius w z) :=
    (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (by simpa using hzU.2))).comp
      _ ((differentiableAt_const _).mul differentiableAt_id)
  have hnum : DifferentiableAt ℂ
      (fun ζ ↦ f ((s : ℂ) * discMoebius w ζ) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ)) z :=
    (hf_at.comp z hm_at).mul_const _
  have hden : DifferentiableAt ℂ (fun ζ ↦ (1 - w * ζ) ^ ((2 / p : ℝ) : ℂ)) z :=
    ((differentiableAt_const 1).sub ((differentiableAt_const w).mul differentiableAt_id)).cpow_const
      hden_slit
  have hden_ne : (1 - w * z) ^ ((2 / p : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; exact Or.inl (Complex.slitPlane_ne_zero hden_slit)
  exact (hnum.div hden hden_ne).differentiableWithinAt

private lemma integral_circle_changeVar_discMoebius {p : ℝ} (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (f : Complex.DiskHardySpace p) :
    Complex.DiskHardySpace.radialMean p
        (fun z ↦ f ((s : ℂ) * discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
          (1 - w * z) ^ ((2 / p : ℝ) : ℂ)) 1 =
      Complex.DiskHardySpace.radialMean p f s := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let u : ℝ → ℂ := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
  let φ : ℝ → ℂ := fun x ↦ discMoebius w (u x)
  let dens : ℝ → ℝ := fun x ↦ (1 - ‖w‖ ^ 2) / ‖1 - w * u x‖ ^ 2
  have hu_norm : ∀ x : ℝ, ‖u x‖ = 1 := fun x ↦ by
    dsimp [u]
    rw [show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [_root_.norm_nonneg w]
  have hden_ne : ∀ x : ℝ, 1 - w * u x ≠ 0 := fun x ↦
    Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane_closed hw (hu_norm x).le)
  have hdens_pos : ∀ x : ℝ, 0 < dens x := fun x ↦
    div_pos h1w_pos (sq_pos_of_pos (norm_pos_iff.mpr (hden_ne x)))
  have hdens_cont : Continuous dens := by
    refine continuous_const.div ?_ fun x ↦ (sq_pos_of_pos (norm_pos_iff.mpr (hden_ne x))).ne'
    exact ((continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).norm).pow 2
  have hdens_int_one : ∫ x in (0 : ℝ)..1, dens x = 1 := by
    let α₀ : ℝ := -(Complex.arg w) / (2 * Real.pi)
    have hpt : ∀ x : ℝ, dens x =
        poissonKernel ‖w‖ ((x - α₀ : ℝ) : AddCircle (1 : ℝ)) := fun x ↦ by
      rw [poissonKernel_def, circleChar_coe_real]
      have harg : (‖w‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((x - α₀ : ℝ) : ℂ)) =
          w * u x := by
        have hw_polar : (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w :=
          Complex.norm_mul_exp_arg_mul_I w
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        calc (‖w‖ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((x - α₀ : ℝ) : ℂ))
            = (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I +
                2 * Real.pi * Complex.I * (x : ℂ)) := by
              congr 2; dsimp [α₀]; push_cast; field_simp [hpi_ne]; ring
          _ = ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) * u x := by
              rw [Complex.exp_add]; dsimp [u]; ring
          _ = w * u x := by rw [hw_polar]
      rw [harg]
    simp_rw [hpt]
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun t : ℝ ↦ poissonKernel ‖w‖ (t : AddCircle (1 : ℝ))) α₀ (a := 0) (b := 1)
    rw [hcomp]
    have hper : Function.Periodic (fun t : ℝ ↦ poissonKernel ‖w‖ (t : AddCircle (1 : ℝ))) 1 :=
      fun t ↦ by
        change poissonKernel ‖w‖ ((t + 1 : ℝ) : AddCircle (1 : ℝ)) = _
        rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
    rw [show (1 : ℝ) - α₀ = (0 - α₀) + 1 by ring, hper.intervalIntegral_add_eq (0 - α₀) 0,
      zero_add]
    have hunit : ∫ t in (0 : ℝ)..1, poissonKernel ‖w‖ (t : AddCircle (1 : ℝ)) =
        ∫ θ, poissonKernel ‖w‖ θ ∂unitCircleMeasure := by
      rw [unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
        ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
      simp
    rw [hunit, integral_poissonKernel (_root_.norm_nonneg w) hw]
  let ψ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, dens t
  have hψ_deriv : ∀ x : ℝ, HasDerivAt ψ (dens x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hdens_cont.intervalIntegrable 0 x)
      (hdens_cont.stronglyMeasurableAtFilter _ _) hdens_cont.continuousAt
  have hψ0 : ψ 0 = 0 := intervalIntegral.integral_same
  have hψ1 : ψ 1 = 1 := hdens_int_one
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (2 * Real.pi * Complex.I * u x) x := fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (t : ℂ))
        (2 * Real.pi * Complex.I) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * Complex.I)
    simpa [u, mul_comm (2 * Real.pi * Complex.I)] using hd.cexp
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ
      (2 * Real.pi * Complex.I * ((dens x : ℝ) : ℂ) * φ x) x := fun x ↦ by
    have hd := (hasDerivAt_discMoebius w (u x) (hden_ne x)).comp x (hu_deriv x)
    refine hd.congr_deriv ?_
    have huu : u x * (starRingEnd ℂ) (u x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm x, one_pow, Complex.ofReal_one]
    have hnorm_sq : ((‖1 - w * u x‖ ^ 2 : ℝ) : ℂ) =
        (1 - w * u x) * (1 - (starRingEnd ℂ) w * (starRingEnd ℂ) (u x)) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one, map_mul]
    have hkey : u x * (1 - (starRingEnd ℂ) w * (starRingEnd ℂ) (u x)) =
        u x - (starRingEnd ℂ) w := by
      calc u x * (1 - (starRingEnd ℂ) w * (starRingEnd ℂ) (u x))
          = u x - (starRingEnd ℂ) w * (u x * (starRingEnd ℂ) (u x)) := by ring
        _ = u x - (starRingEnd ℂ) w := by rw [huu, mul_one]
    have hnorm_ne : ((‖1 - w * u x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_pos_iff.mpr (hden_ne x)).ne')
    dsimp only [dens, φ]
    rw [discMoebius_apply, Complex.star_def]
    push_cast at hnorm_sq hnorm_ne ⊢
    rw [hnorm_sq] at hnorm_ne ⊢
    have hc_ne : 1 - (starRingEnd ℂ) w * (starRingEnd ℂ) (u x) ≠ 0 :=
      (mul_ne_zero_iff.mp hnorm_ne).2
    field_simp [hden_ne x, hc_ne]
    linear_combination (1 - (‖w‖ : ℂ) ^ 2) * hkey
  let q : ℝ → ℂ := fun x ↦ φ x * Complex.exp (-2 * Real.pi * Complex.I * (ψ x : ℂ))
  have hq_const : ∀ x : ℝ, q x = q 0 := fun x ↦ is_const_of_deriv_eq_zero (fun y ↦ by
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ψ t : ℂ)))
        (-2 * Real.pi * Complex.I * ((dens y : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ψ y : ℂ))) y := by
      have hd_arg : HasDerivAt (fun t : ℝ ↦ -2 * Real.pi * Complex.I * (ψ t : ℂ))
          (-2 * Real.pi * Complex.I * ((dens y : ℝ) : ℂ)) y := by
        simpa using ((hψ_deriv y).ofReal_comp).const_mul (-2 * Real.pi * Complex.I)
      simpa [mul_comm] using hd_arg.cexp
    exact ((hφ_deriv y).mul hd_exp).differentiableAt) (fun y ↦ by
      have hd_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ψ t : ℂ)))
          (-2 * Real.pi * Complex.I * ((dens y : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ψ y : ℂ))) y := by
        have hd_arg : HasDerivAt (fun t : ℝ ↦ -2 * Real.pi * Complex.I * (ψ t : ℂ))
            (-2 * Real.pi * Complex.I * ((dens y : ℝ) : ℂ)) y := by
          simpa using ((hψ_deriv y).ofReal_comp).const_mul (-2 * Real.pi * Complex.I)
        simpa [mul_comm] using hd_arg.cexp
      have hdq : HasDerivAt q 0 y := ((hφ_deriv y).mul hd_exp).congr_deriv (by ring)
      exact hdq.deriv) x 0
  let η : ℂ := φ 0
  have hη_norm : ‖η‖ = 1 := norm_discMoebius_eq_one hw (hu_norm 0)
  have hφ_eq : ∀ x : ℝ, φ x = η * Complex.exp (2 * Real.pi * Complex.I * (ψ x : ℂ)) := fun x ↦ by
    have hq0 : q 0 = η := by simp [q, η, hψ0]
    have hx := hq_const x; rw [hq0] at hx
    calc φ x = q x * Complex.exp (2 * Real.pi * Complex.I * (ψ x : ℂ)) := by
          dsimp [q]; rw [mul_assoc, ← Complex.exp_add]
          simp
      _ = η * Complex.exp (2 * Real.pi * Complex.I * (ψ x : ℂ)) := by rw [hx]
  have hrhs_rot :
      ∫ y in (0 : ℝ)..1, ‖f ((s : ℂ) * (η * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))))‖ ^ p =
        Complex.DiskHardySpace.radialMean p f s := by
    let θ₀ : AddCircle (1 : ℝ) := ((Complex.arg η / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
    have hη_char : circleChar θ₀ = η := by
      rw [circleChar_coe_real]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [show 2 * Real.pi * Complex.I * ((Complex.arg η / (2 * Real.pi) : ℝ) : ℂ) =
          (Complex.arg η : ℂ) * Complex.I by push_cast; field_simp [hpi_ne]]
      simpa [hη_norm] using Complex.norm_mul_exp_arg_mul_I η
    have hsub : ∀ y : ℝ, η * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) =
        circleChar (θ₀ + (y : AddCircle (1 : ℝ))) := fun y ↦ by
      rw [circleChar_add, hη_char, circleChar_coe_real]
    simp_rw [hsub]
    rw [Complex.DiskHardySpace.radialMean_def, unitCircleMeasure_def]
    have hmp : MeasurePreserving (MeasurableEquiv.addLeft θ₀)
        (AddCircle.haarAddCircle (T := 1)) (AddCircle.haarAddCircle (T := 1)) :=
      MeasureTheory.measurePreserving_add_left _ θ₀
    have hrot := hmp.integral_comp' (g := fun θ ↦ ‖f ((s : ℂ) * circleChar θ)‖ ^ p)
    rw [← hrot, AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
    simp
  have hlhs_eq :
      Complex.DiskHardySpace.radialMean p
          (fun z ↦ f ((s : ℂ) * discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
            (1 - w * z) ^ ((2 / p : ℝ) : ℂ)) 1 =
        ∫ x in (0 : ℝ)..1,
          ‖f ((s : ℂ) * (η * Complex.exp (2 * Real.pi * Complex.I * (ψ x : ℂ))))‖ ^ p *
            dens x := by
    rw [Complex.DiskHardySpace.radialMean_def, unitCircleMeasure_def,
      AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0,
      zero_add]
    simp only [inv_one, one_smul, Complex.ofReal_one, one_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [circleChar_coe_real]
    change ‖f ((s : ℂ) * φ x) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
        (1 - w * u x) ^ ((2 / p : ℝ) : ℂ)‖ ^ p = _
    have hden_pos : 0 < ‖1 - w * u x‖ := norm_pos_iff.mpr (hden_ne x)
    have hc_pos : 0 < (1 - ‖w‖ ^ 2) ^ (1 / p) := Real.rpow_pos_of_pos h1w_pos _
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hc_pos.le, Complex.norm_cpow_real,
      Real.div_rpow (mul_nonneg (_root_.norm_nonneg _) hc_pos.le)
        (Real.rpow_nonneg hden_pos.le _),
      Real.mul_rpow (_root_.norm_nonneg _) hc_pos.le, ← Real.rpow_mul h1w_pos.le,
      ← Real.rpow_mul hden_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one,
      div_mul_cancel₀ _ hp.ne', Real.rpow_two, hφ_eq x]
    dsimp [dens]; rw [mul_div_assoc]
  rw [hlhs_eq, ← hrhs_rot]
  let g_int : ℝ → ℝ := fun y ↦
    ‖f ((s : ℂ) * (η * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))))‖ ^ p
  have hg_cont : Continuous g_int := by
    refine ((f.continuousOn.comp_continuous (f := fun y : ℝ ↦
        (s : ℂ) * (η * Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))))
      (continuous_const.mul (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
      fun y ↦ ?_).norm).rpow_const fun _ ↦ Or.inr hp.le
    rw [mem_ball_zero_iff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0,
      hη_norm, one_mul, show 2 * Real.pi * Complex.I * (y : ℂ) =
        ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hs1
  have hcv := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (fun x _ ↦ hψ_deriv x) (hdens_cont.continuousOn : ContinuousOn dens (uIcc 0 1))
    hg_cont.continuousOn
  simpa [g_int, hψ0, hψ1] using hcv

/-- Radial mean bound for the Möbius-transformed integrand before constructing
`hardyMoebiusAct`. -/
theorem hardyMoebiusAct_radialMean_le {p : ℝ} (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1)
    (f : Complex.DiskHardySpace p) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Complex.DiskHardySpace.radialMean p
        (fun z ↦ f (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
          (1 - w * z) ^ ((2 / p : ℝ) : ℂ)) r ≤ ‖f‖ ^ p := by
  let g_raw : (ℂ → ℂ) → ℂ → ℂ := fun F z ↦
    F (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
      (1 - w * z) ^ ((2 / p : ℝ) : ℂ)
  have h_dil_le : ∀ s : ℝ, s ∈ Set.Ico (0 : ℝ) 1 →
      Complex.DiskHardySpace.radialMean p (g_raw fun ζ ↦ f ((s : ℂ) * ζ)) r ≤ ‖f‖ ^ p :=
    fun s hs ↦ by
      obtain ⟨R, hR1, hdiff⟩ := hardyMoebiusAct_raw_differentiableOn hw hs.1 hs.2 f
      have hR0 : 0 < R := zero_lt_one.trans hR1
      let F : ℂ → ℂ := fun ζ ↦ g_raw (fun ξ ↦ f ((s : ℂ) * ξ)) ((R : ℂ) * ζ)
      have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
        hdiff.comp ((differentiable_const _).mul differentiable_id).differentiableOn
          fun ζ hζ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
            exact mul_lt_of_lt_one_right hR0 (mem_ball_zero_iff.mp hζ)
      have hmono := Complex.DiskHardySpace.radialMean_mono hp hF_diff
        (div_nonneg hr.1 hR0.le) (div_le_div_of_nonneg_right hr.2.le hR0.le)
        ((div_lt_one hR0).mpr hR1)
      have hrad_lhs : Complex.DiskHardySpace.radialMean p F (r / R) =
          Complex.DiskHardySpace.radialMean p (g_raw fun ζ ↦ f ((s : ℂ) * ζ)) r := by
        simp only [Complex.DiskHardySpace.radialMean_def, F]
        congr 1; funext θ
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hR0.ne']
      have hrad_rhs : Complex.DiskHardySpace.radialMean p F (1 / R) =
          Complex.DiskHardySpace.radialMean p (g_raw fun ζ ↦ f ((s : ℂ) * ζ)) 1 := by
        simp only [Complex.DiskHardySpace.radialMean_def, F]
        congr 1; funext θ
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hR0.ne', Complex.ofReal_one]
      rw [hrad_lhs, hrad_rhs, integral_circle_changeVar_discMoebius hp hw hs.1 hs.2 f] at hmono
      exact hmono.trans (hardy_radialMean_le_norm_rpow hp f hs)
  have hK_img : IsCompact (discMoebius w '' closedBall (0 : ℂ) r) :=
    (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      ((differentiableOn_discMoebius hw).continuousOn.mono (closedBall_subset_ball hr.2))
  have hK_sub : discMoebius w '' closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact mapsTo_ball_discMoebius hw (closedBall_subset_ball hr.2 hz)
  have hK_rad : ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ ∀ z ∈ closedBall (0 : ℂ) r,
      ‖discMoebius w z‖ ≤ ρ₀ := by
    rcases (hK_img.exists_bound_of_continuousOn continuous_norm.continuousOn) with ⟨_, _⟩
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hK_img.exists_isMaxOn
      ⟨discMoebius w 0, 0, mem_closedBall_self hr.1, rfl⟩ continuous_norm.continuousOn
    refine ⟨‖z₀‖, _root_.norm_nonneg z₀, mem_ball_zero_iff.mp (hK_sub hz₀_mem), fun z hz ↦ ?_⟩
    exact hz₀_max ⟨z, hz, rfl⟩
  obtain ⟨ρ₀, _, hρ₀_lt, hρ₀_le⟩ := hK_rad
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ₀).exists_bound_of_continuousOn
    (f.continuousOn.mono (closedBall_subset_ball hρ₀_lt))
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [_root_.norm_nonneg w]
  have h1w_sub : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  let B : ℝ := (max M 0 * (1 - ‖w‖ ^ 2) ^ (1 / p) / (1 - ‖w‖) ^ (2 / p)) ^ p
  let sSeq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hs_mem : ∀ n : ℕ, sSeq n ∈ Set.Ico (0 : ℝ) 1 := fun n ↦ by
    have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    exact ⟨by dsimp [sSeq]; linarith, by dsimp [sSeq]; linarith⟩
  have hs_lim : Tendsto sSeq atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [sSeq] using tendsto_const_nhds.sub h0
  have hdct : Tendsto (fun n : ℕ ↦
      Complex.DiskHardySpace.radialMean p (g_raw fun ζ ↦ f ((sSeq n : ℂ) * ζ)) r) atTop
      (𝓝 (Complex.DiskHardySpace.radialMean p (g_raw f) r)) := by
    simp only [Complex.DiskHardySpace.radialMean_def]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
    · intro n
      have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
          ‖g_raw (fun ζ ↦ f ((sSeq n : ℂ) * ζ)) ((r : ℂ) * circleChar θ)‖ ^ p := by
        refine (ContinuousOn.comp_continuous (g := fun z ↦
            g_raw (fun ζ ↦ f ((sSeq n : ℂ) * ζ)) z) (f := fun θ ↦ (r : ℂ) * circleChar θ) ?_
          (continuous_const.mul continuous_circleChar) fun θ ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
              norm_circleChar, mul_one]
            exact hr.2).norm.rpow_const fun _ ↦ Or.inr hp.le
        obtain ⟨R, hR1, hdiff⟩ :=
          hardyMoebiusAct_raw_differentiableOn hw (hs_mem n).1 (hs_mem n).2 f
        exact hdiff.continuousOn.mono (ball_subset_ball hR1.le)
      exact hcont.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun θ ↦ ?_
      have hzn : ‖(r : ℂ) * circleChar θ‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
      have hz_cb : (r : ℂ) * circleChar θ ∈ closedBall (0 : ℂ) r := by
        rw [mem_closedBall_zero_iff, hzn]
      have hdm_cb :
          (sSeq n : ℂ) * discMoebius w ((r : ℂ) * circleChar θ) ∈ closedBall (0 : ℂ) ρ₀ := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hs_mem n).1]
        exact (mul_le_of_le_one_left (_root_.norm_nonneg _) (hs_mem n).2.le).trans
          (hρ₀_le _ hz_cb)
      have hden_ge : 1 - ‖w‖ ≤ ‖1 - w * ((r : ℂ) * circleChar θ)‖ := by
        have hmul : ‖w * ((r : ℂ) * circleChar θ)‖ ≤ ‖w‖ := by
          rw [norm_mul, hzn]; exact mul_le_of_le_one_right (_root_.norm_nonneg w) hr.2.le
        linarith [norm_sub_norm_le (1 : ℂ) (w * ((r : ℂ) * circleChar θ)), norm_one (α := ℂ)]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
      refine Real.rpow_le_rpow (_root_.norm_nonneg _) ?_ hp.le
      dsimp [g_raw]
      rw [norm_div, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg h1w_pos.le _),
        Complex.norm_cpow_real]
      exact div_le_div₀ (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg h1w_pos.le _))
        (mul_le_mul_of_nonneg_right ((hM _ hdm_cb).trans (le_max_left _ _))
          (Real.rpow_nonneg h1w_pos.le _))
        (Real.rpow_pos_of_pos h1w_sub _)
        (Real.rpow_le_rpow h1w_sub.le hden_ge (by positivity))
    · refine Eventually.of_forall fun θ ↦ ?_
      have hzn : ‖(r : ℂ) * circleChar θ‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_circleChar, mul_one]
      have hz_ball : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hzn]; exact hr.2
      have hdm_ball : discMoebius w ((r : ℂ) * circleChar θ) ∈ ball (0 : ℂ) 1 :=
        mapsTo_ball_discMoebius hw hz_ball
      have hc : ContinuousAt (fun t : ℝ ↦ f ((t : ℂ) * discMoebius w ((r : ℂ) * circleChar θ))) 1 :=
        (f.analyticAt hdm_ball).continuousAt.comp_of_eq
          (Continuous.continuousAt (by fun_prop)) (one_mul _)
      have hf_lim : Tendsto
          (fun n : ℕ ↦ f ((sSeq n : ℂ) * discMoebius w ((r : ℂ) * circleChar θ))) atTop
          (𝓝 (f (discMoebius w ((r : ℂ) * circleChar θ)))) := by
        simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using hc.tendsto.comp hs_lim
      exact ((Real.continuous_rpow_const hp.le).tendsto _).comp
        (((hf_lim.mul tendsto_const_nhds).div tendsto_const_nhds
          (by rw [Complex.cpow_ne_zero_iff]
              exact Or.inl (Complex.slitPlane_ne_zero
                (one_sub_mul_mem_slitPlane_closed hw (mem_ball_zero_iff.mp hz_ball).le)))).norm)
  exact le_of_tendsto hdct (Eventually.of_forall fun n ↦ h_dil_le (sSeq n) (hs_mem n))

/-- The isometric Möbius action on `Complex.DiskHardySpace p` (`0 < p < ∞`). -/
def hardyMoebiusAct (p : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1)
    (f : Complex.DiskHardySpace p) : Complex.DiskHardySpace p :=
  Complex.DiskHardySpace.mkOfDifferentiableOn
    (fun z ↦ f (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
      (1 - w * z) ^ ((2 / p : ℝ) : ℂ))
    (by
      intro z hz
      have hden_slit := one_sub_mul_mem_slitPlane_closed hw (mem_ball_zero_iff.mp hz).le
      have hf_at := f.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mapsTo_ball_discMoebius hw hz))
      have hm_at :=
        (hasDerivAt_discMoebius w z (Complex.slitPlane_ne_zero hden_slit)).differentiableAt
      have hden : DifferentiableAt ℂ (fun ζ ↦ (1 - w * ζ) ^ ((2 / p : ℝ) : ℂ)) z :=
        ((differentiableAt_const 1).sub
          ((differentiableAt_const w).mul differentiableAt_id)).cpow_const hden_slit
      have hden_ne : (1 - w * z) ^ ((2 / p : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.cpow_ne_zero_iff]; exact Or.inl (Complex.slitPlane_ne_zero hden_slit)
      exact (((hf_at.comp z hm_at).mul_const _).div hden hden_ne).differentiableWithinAt)
    ((Complex.DiskHardySpace.satisfiesHardyBound_iff p _).mpr
      ⟨‖f‖ ^ p, fun r hr ↦ hardyMoebiusAct_radialMean_le hp hw f hr⟩)

/-- Evaluation of `hardyMoebiusAct` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem hardyMoebiusAct_apply_of_mem (p : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyMoebiusAct p hp w hw f z =
      f (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
        (1 - w * z) ^ ((2 / p : ℝ) : ℂ) :=
  Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `hardyMoebiusAct` vanishes. -/
@[grind =]
theorem hardyMoebiusAct_apply_of_notMem (p : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hardyMoebiusAct p hp w hw f z = 0 :=
  Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ hz

private lemma hardyMoebiusAct_involution (p : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1)
    (f : Complex.DiskHardySpace p) :
    hardyMoebiusAct p hp (-w) (by simpa using hw) (hardyMoebiusAct p hp w hw f) = f := by
  ext z hz
  have hmw : ‖-w‖ < 1 := by simpa using hw
  have hz_m : discMoebius (-w) z ∈ ball (0 : ℂ) 1 := mapsTo_ball_discMoebius hmw hz
  rw [hardyMoebiusAct_apply_of_mem p hp (-w) hmw _ hz,
    hardyMoebiusAct_apply_of_mem p hp w hw f hz_m,
    show discMoebius w (discMoebius (-w) z) = discMoebius (-(-w)) (discMoebius (-w) z) by
      rw [neg_neg],
    discMoebius_neg_comp hmw hz, norm_neg]
  have hden_pos_w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [_root_.norm_nonneg w]
  have h1wz_slit : 1 + w * z ∈ Complex.slitPlane := by
    simpa [neg_mul, sub_neg_eq_add] using
      one_sub_mul_mem_slitPlane_closed hmw (mem_ball_zero_iff.mp hz).le
  have h1wz_re : 0 < (1 + w * z).re := by
    have hre := neg_le_of_abs_le (Complex.abs_re_le_norm (w * z))
    have hmul : ‖w * z‖ < 1 := by
      rw [norm_mul]; nlinarith [_root_.norm_nonneg w, _root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
    simp only [Complex.add_re, Complex.one_re]; linarith
  have h1wz_ne : 1 + w * z ≠ 0 := Complex.slitPlane_ne_zero h1wz_slit
  have hfac_id : 1 - w * discMoebius (-w) z =
      (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 + w * z)⁻¹) := by
    rw [discMoebius_apply]; simp only [star_neg, sub_neg_eq_add, neg_mul]
    field_simp [h1wz_ne]
    rw [show 1 + w * z - w * (z + star w) = 1 - w * star w by ring,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hcpow_split : (1 - w * discMoebius (-w) z) ^ ((2 / p : ℝ) : ℂ) =
      (((1 - ‖w‖ ^ 2 : ℝ) ^ (2 / p) : ℝ) : ℂ) * (1 + w * z) ^ (-(2 / p : ℝ) : ℂ) := by
    rw [hfac_id, TauCeti.ofReal_mul_cpow hden_pos_w.le]
    congr 1
    · rw [← Complex.ofReal_cpow hden_pos_w.le]
    · rw [Complex.inv_cpow_eq_ite, ite_eq_right (fun h ↦ by
        rw [Complex.arg_eq_pi_iff] at h; linarith [h.1]), ← Complex.cpow_neg]
  have hnum_sq :
      (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) =
        (((1 - ‖w‖ ^ 2 : ℝ) ^ (2 / p) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hden_pos_w, show (1 / p + 1 / p : ℝ) = 2 / p by ring]
  have hden_cancel :
      (1 + w * z) ^ (-(2 / p : ℝ) : ℂ) * (1 + w * z) ^ ((2 / p : ℝ) : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ h1wz_ne]
    simp
  have h1wz_cpow_ne : (1 - (-w) * z) ^ ((2 / p : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; exact Or.inl (by simpa [neg_mul, sub_neg_eq_add] using h1wz_ne)
  have hnum_ne : (((1 - ‖w‖ ^ 2 : ℝ) ^ (2 / p) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hden_pos_w _).ne'
  rw [show 1 - (-w) * z = 1 + w * z by ring] at h1wz_cpow_ne ⊢
  rw [hcpow_split]
  calc f z * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
          ((((1 - ‖w‖ ^ 2 : ℝ) ^ (2 / p) : ℝ) : ℂ) * (1 + w * z) ^ (-(2 / p : ℝ) : ℂ)) *
          (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) / (1 + w * z) ^ ((2 / p : ℝ) : ℂ)
      = f z * ((((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) *
            (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ)) /
          ((((1 - ‖w‖ ^ 2 : ℝ) ^ (2 / p) : ℝ) : ℂ) *
            ((1 + w * z) ^ (-(2 / p : ℝ) : ℂ) * (1 + w * z) ^ ((2 / p : ℝ) : ℂ))) := by ring
    _ = f z * (((1 - ‖w‖ ^ 2 : ℝ) ^ (2 / p) : ℝ) : ℂ) /
          (((1 - ‖w‖ ^ 2 : ℝ) ^ (2 / p) : ℝ) : ℂ) := by rw [hnum_sq, hden_cancel, mul_one]
    _ = f z := mul_div_cancel_right₀ _ hnum_ne

/-- **Isometric invariance of `hardyMoebiusAct`**: `‖hardyMoebiusAct p hp w hw f‖ = ‖f‖`. -/
theorem norm_hardyMoebiusAct {p : ℝ} (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1)
    (f : Complex.DiskHardySpace p) :
    ‖hardyMoebiusAct p hp w hw f‖ = ‖f‖ := by
  have hle1 : ‖hardyMoebiusAct p hp w hw f‖ ≤ ‖f‖ :=
    hardy_norm_le_of_forall_radialMean_le hp _ (hardy_norm_nonneg p f) fun r hr ↦ by
      have heq : Complex.DiskHardySpace.radialMean p (hardyMoebiusAct p hp w hw f) r =
          Complex.DiskHardySpace.radialMean p
            (fun z ↦ f (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
              (1 - w * z) ^ ((2 / p : ℝ) : ℂ)) r := by
        simp only [Complex.DiskHardySpace.radialMean_def]
        congr 1; funext θ
        have hmem : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            norm_circleChar, mul_one]
          exact hr.2
        rw [hardyMoebiusAct_apply_of_mem p hp w hw f hmem]
      rw [heq]; exact hardyMoebiusAct_radialMean_le hp hw f hr
  have hle2 : ‖f‖ ≤ ‖hardyMoebiusAct p hp w hw f‖ := by
    have hmw : ‖-w‖ < 1 := by simpa using hw
    conv_lhs => rw [← hardyMoebiusAct_involution p hp w hw f]
    exact hardy_norm_le_of_forall_radialMean_le hp _ (hardy_norm_nonneg p _) fun r hr ↦ by
      have heq :
          Complex.DiskHardySpace.radialMean p
            (hardyMoebiusAct p hp (-w) hmw (hardyMoebiusAct p hp w hw f)) r =
          Complex.DiskHardySpace.radialMean p
            (fun z ↦ hardyMoebiusAct p hp w hw f (discMoebius (-w) z) *
              (((1 - ‖-w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) /
                (1 - (-w) * z) ^ ((2 / p : ℝ) : ℂ)) r := by
        simp only [Complex.DiskHardySpace.radialMean_def]
        congr 1; funext θ
        have hmem : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            norm_circleChar, mul_one]
          exact hr.2
        rw [hardyMoebiusAct_apply_of_mem p hp (-w) hmw _ hmem]
      rw [heq]; exact hardyMoebiusAct_radialMean_le hp hmw (hardyMoebiusAct p hp w hw f) hr
  exact le_antisymm hle1 hle2

/-- Weighted pointwise norm identity for `hardyMoebiusAct` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_hardyMoebiusAct_rpow_mul_weight {p : ℝ} (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖hardyMoebiusAct p hp w hw f z‖ ^ p * (1 - ‖z‖ ^ 2) =
      ‖f (discMoebius w z)‖ ^ p * (1 - ‖discMoebius w z‖ ^ 2) := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [_root_.norm_nonneg w]
  have hden_ne := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane_closed hw
    (mem_ball_zero_iff.mp hz).le)
  have hden_pos : 0 < ‖1 - w * z‖ := norm_pos_iff.mpr hden_ne
  have hc_pos : 0 < (1 - ‖w‖ ^ 2) ^ (1 / p) := Real.rpow_pos_of_pos h1w _
  rw [hardyMoebiusAct_apply_of_mem p hp w hw f hz, norm_div, norm_mul,
    Complex.norm_of_nonneg hc_pos.le, Complex.norm_cpow_real,
    Real.div_rpow (mul_nonneg (_root_.norm_nonneg _) hc_pos.le) (Real.rpow_nonneg hden_pos.le _),
    Real.mul_rpow (_root_.norm_nonneg _) hc_pos.le, ← Real.rpow_mul h1w.le,
    ← Real.rpow_mul hden_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one,
    div_mul_cancel₀ _ hp.ne', Real.rpow_two, one_sub_norm_sq_discMoebius w z hden_ne]
  ring

/-- **Equidistribution of Hardy superlevel sets under `hardyMoebiusAct`**. -/
theorem hypMeasure_superlevel_hardyMoebiusAct {p : ℝ} (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1)
    (f : Complex.DiskHardySpace p) (t : ℝ) :
    hypMeasure {z ∈ ball (0 : ℂ) 1 | t < ‖hardyMoebiusAct p hp w hw f z‖ ^ p * (1 - ‖z‖ ^ 2)} =
      hypMeasure {z ∈ ball (0 : ℂ) 1 | t < ‖f z‖ ^ p * (1 - ‖z‖ ^ 2)} := by
  let S : Set ℂ := {z ∈ ball (0 : ℂ) 1 | t < ‖f z‖ ^ p * (1 - ‖z‖ ^ 2)}
  have hS_open : IsOpen S := by
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2)) (ball (0 : ℂ) 1) :=
      (f.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mul
        (continuous_const.sub (continuous_norm.pow 2)).continuousOn
    exact hcont.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := t))
  have hpre :
      {z ∈ ball (0 : ℂ) 1 | t < ‖hardyMoebiusAct p hp w hw f z‖ ^ p * (1 - ‖z‖ ^ 2)} =
        (discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1 := by
    ext z; simp only [S, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    exact ⟨fun ⟨hz, hlt⟩ ↦ ⟨⟨mapsTo_ball_discMoebius hw hz, by
        rwa [← norm_hardyMoebiusAct_rpow_mul_weight hp hw f hz]⟩, hz⟩,
      fun ⟨⟨_, hlt⟩, hz⟩ ↦ ⟨hz, by rwa [norm_hardyMoebiusAct_rpow_mul_weight hp hw f hz]⟩⟩
  have hinter : hypMeasure ((discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1) =
      hypMeasure (discMoebius w ⁻¹' S) := by
    refine le_antisymm (measure_mono inter_subset_left) ?_
    have hsub : discMoebius w ⁻¹' S ⊆
        ((discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1) ∪ (ball (0 : ℂ) 1)ᶜ := fun z hz ↦ by
      by_cases hzb : z ∈ ball (0 : ℂ) 1 <;> [exact Or.inl ⟨hz, hzb⟩; exact Or.inr hzb]
    calc hypMeasure (discMoebius w ⁻¹' S)
        ≤ hypMeasure (((discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1) ∪ (ball (0 : ℂ) 1)ᶜ) :=
          measure_mono hsub
      _ ≤ hypMeasure ((discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1) + hypMeasure (ball (0 : ℂ) 1)ᶜ :=
          measure_union_le _ _
      _ = hypMeasure ((discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1) := by
          have h0 : hypMeasure (ball (0 : ℂ) 1)ᶜ = 0 := ae_iff.mp ae_mem_ball_hypMeasure
          rw [h0, add_zero]
  rw [hpre, hinter]
  exact (measurePreserving_discMoebius_hypMeasure hw).measure_preimage
    hS_open.measurableSet.nullMeasurableSet

/-- The normalized reproducing kernel at `w` (`‖w‖ < 1`) in `Complex.DiskHardySpace p`. -/
def hardyReproKernel (p : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1) :
    Complex.DiskHardySpace p :=
  hardyMoebiusAct p hp w hw (hardyConstOne p hp)

/-- Evaluation of `hardyReproKernel p hp w hw` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem hardyReproKernel_apply_of_mem (p : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    hardyReproKernel p hp w hw z =
      (((1 - ‖w‖ ^ 2 : ℝ) ^ (1 / p) : ℝ) : ℂ) / (1 - w * z) ^ ((2 / p : ℝ) : ℂ) := by
  rw [hardyReproKernel, hardyMoebiusAct_apply_of_mem p hp w hw (hardyConstOne p hp) hz,
    hardyConstOne_apply_of_mem p hp (mapsTo_ball_discMoebius hw hz), one_mul]

/-- Every normalized reproducing kernel has norm `1` in `Complex.DiskHardySpace p` (`0 < p`). -/
theorem norm_hardyReproKernel {p : ℝ} (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1) :
    ‖hardyReproKernel p hp w hw‖ = 1 := by
  rw [hardyReproKernel, norm_hardyMoebiusAct hp hw, norm_hardyConstOne p hp]

end HardyMoebius

/-! ### 3. Blaschke $H^2$ Majorant Reduction, `\eqref{pointb}`, and Boundary Decay -/

section MajorantAndPointBound

/-- **$H^2$ majorant reduction for general `0 < p < ∞`**: every `f : Complex.DiskHardySpace p`
is dominated pointwise on `Metric.ball 0 1` by some `u : Complex.DiskHardySpace 2` with
`‖f z‖ ^ p ≤ ‖u z‖ ^ 2` and `‖u‖ ^ 2 ≤ ‖f‖ ^ p`. -/
theorem exists_diskHardySpaceTwo_majorant {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    ∃ u : Complex.DiskHardySpace 2,
      (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ^ p ≤ ‖u z‖ ^ 2) ∧ ‖u‖ ^ 2 ≤ ‖f‖ ^ p := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  by_cases hf0 : ∀ z ∈ ball (0 : ℂ) 1, f z = 0
  · refine ⟨0, fun z hz ↦ by simp [hf0 z hz, Real.zero_rpow hp.ne'], ?_⟩
    simp [Real.rpow_nonneg (hardy_norm_nonneg p f) p]
  · push Not at hf0
    obtain ⟨z₀, hz₀, hfz₀⟩ := hf0
    set ρ : ℕ → ℝ := fun n ↦ 1 - (1 - ‖z₀‖) / ((n : ℝ) + 2)
    have hρ_mem : ∀ n : ℕ, ρ n ∈ Set.Ioo ‖z₀‖ 1 := fun n ↦ by
      have h1z : 0 < 1 - ‖z₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz₀)
      have hd : (1 - ‖z₀‖) / ((n : ℝ) + 2) < 1 - ‖z₀‖ :=
        div_lt_self h1z (by linarith)
      have hp' : 0 < (1 - ‖z₀‖) / ((n : ℝ) + 2) := div_pos h1z (by positivity)
      exact ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
    have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun n ↦ lt_of_le_of_lt (_root_.norm_nonneg z₀) (hρ_mem n).1
    have hρ_tend1 : Tendsto ρ atTop (𝓝[<] (1 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hρ_mem n).2⟩
      have hdiv0 : Tendsto (fun n : ℕ ↦ (1 - ‖z₀‖) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [ρ] using tendsto_const_nhds.sub hdiv0
    have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
      have : ContractibleSpace (ball (0 : ℂ) 1) :=
        Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
      exact SimplyConnectedSpace.ofContractible _
    have hstep : ∀ n : ℕ, ∃ h : Complex.DiskHardySpace 2,
        ‖h‖ ≤ ‖f‖ ^ (p / 2) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ‖f ((ρ n : ℂ) * z)‖ ^ p ≤ ‖h z‖ ^ 2 := fun n ↦ by
      have hFn_bh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
          (fun z : ℂ ↦ f ((ρ n : ℂ) * z)) :=
        Complex.isBoundedHolomorphicOn_iff.mpr ⟨f.differentiableOn.comp
          ((differentiable_const _).mul differentiable_id).differentiableOn
          (fun z hz ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hρ_pos n).le]
            exact (mul_le_of_le_one_right (hρ_pos n).le
              (mem_ball_zero_iff.mp hz).le).trans_lt (hρ_mem n).2),
          ((1 + ρ n) / (1 - ρ n)) ^ (1 / p) * ‖f‖,
          mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith [(hρ_pos n).le])
            (sub_pos.mpr (hρ_mem n).2).le) _) (hardy_norm_nonneg p f), fun z hz ↦ by
          have hmem : (ρ n : ℂ) * z ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
            exact (mul_le_of_le_one_right (hρ_pos n).le
              (mem_ball_zero_iff.mp hz).le).trans_lt (hρ_mem n).2
          have hnm : ‖(ρ n : ℂ) * z‖ ≤ ρ n := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
            exact mul_le_of_le_one_right (hρ_pos n).le (mem_ball_zero_iff.mp hz).le
          exact (hardy_norm_apply_le hp f hmem).trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow
              (div_nonneg (by linarith [_root_.norm_nonneg ((ρ n : ℂ) * z)])
                (sub_pos.mpr (mem_ball_zero_iff.mp hmem)).le)
              (div_le_div₀ (by linarith [(hρ_pos n).le]) (by linarith)
                (sub_pos.mpr (hρ_mem n).2) (by linarith)) (by positivity))
            (hardy_norm_nonneg p f))⟩
      let Fn : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg hFn_bh
      have hFn_ne : Fn ≠ 0 := fun h0 ↦ by
        have hw : z₀ / (ρ n : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
          exact (div_lt_one (hρ_pos n)).mpr (hρ_mem n).1
        have hev : Fn.1 ⟨z₀ / (ρ n : ℂ), hw⟩ = 0 := by rw [h0]; rfl
        rw [Complex.coe_toHInftyBanachAlg_apply,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hρ_pos n).ne')] at hev
        exact hfz₀ hev
      obtain ⟨Bn, Gn, hBn_bl, hFn_eq, hGn_nz, _, -⟩ :=
        Complex.exists_blaschke_mul_nonvanishing hFn_ne
      have hBn_diff := (Complex.isBoundedHolomorphicOn_bcfZeroExtend Bn).1
      have hGn_diff := (Complex.isBoundedHolomorphicOn_bcfZeroExtend Gn).1
      have hGn_mean : ∀ r ∈ Set.Ico (0 : ℝ) 1,
          Complex.DiskHardySpace.radialMean p (Complex.bcfZeroExtend Gn.1) r ≤ ‖f‖ ^ p :=
        fun r hr ↦ by
          have hvol_eq : (volume : Measure UnitAddCircle) = unitCircleMeasure := by
            rw [unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle]
            simp
          have hae_B := hBn_bl.isInnerElement.ae_tendsto_norm_radial_one
          have hae_G := Complex.fatouRadialLimitProperty_iff.mp Complex.fatouRadialLimitProperty Gn
          rw [hvol_eq] at hae_B hae_G
          let sSeq : ℕ → ℝ := fun k ↦ 1 - (1 - r) / ((k : ℝ) + 2)
          have hs_mem : ∀ k : ℕ, sSeq k ∈ Set.Ico r 1 := fun k ↦ by
            have h1r : 0 < 1 - r := sub_pos.mpr hr.2
            have hd : (1 - r) / ((k : ℝ) + 2) ≤ 1 - r := div_le_self h1r.le (by linarith)
            have hp' : 0 < (1 - r) / ((k : ℝ) + 2) := div_pos h1r (by positivity)
            exact ⟨by dsimp [sSeq]; linarith, by dsimp [sSeq]; linarith⟩
          have hs_tend : Tendsto sSeq atTop (𝓝[<] (1 : ℝ)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hs_mem k).2⟩
            have h0 : Tendsto (fun k : ℕ ↦ (1 - r) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
            simpa [sSeq] using tendsto_const_nhds.sub h0
          have hae_lim : ∀ᵐ t ∂unitCircleMeasure, Tendsto (fun k ↦
              ‖Complex.bcfZeroExtend Gn.1 ((sSeq k : ℂ) * circleChar t)‖ ^ p) atTop
              (𝓝 (‖f ((ρ n : ℂ) * circleChar t)‖ ^ p)) := by
            filter_upwards [hae_B, hae_G] with t htB ⟨LG, htG⟩
            have htG' := (continuous_norm.tendsto LG).comp (htG.comp hs_tend)
            have hprod_lim := (htB.comp hs_tend).mul htG'; rw [one_mul] at hprod_lim
            have hFn_cont : ContinuousAt (fun z : ℂ ↦ f ((ρ n : ℂ) * z))
                (AddCircle.toCircle t : ℂ) := by
              have hmb : (ρ n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
                exact (hρ_mem n).2
              exact (f.differentiableOn.analyticAt (isOpen_ball.mem_nhds hmb)).continuousAt.comp
                (continuous_const.mul continuous_id).continuousAt
            have htF := (continuous_norm.tendsto _).comp
              ((Complex.hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt hFn_bh
                hFn_cont).comp hs_tend)
            have hprod' : Tendsto (fun k ↦
                ‖Complex.bcfZeroExtend Fn.1 ((sSeq k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
                atTop (𝓝 ‖LG‖) := hprod_lim.congr fun k ↦ by
              have hm : (sSeq k : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (hr.1.trans (hs_mem k).1), Circle.norm_coe, mul_one]
                exact (hs_mem k).2
              dsimp only [Function.comp_def]
              rw [← norm_mul, Complex.bcfZeroExtend_of_mem Bn.1 hm,
                Complex.bcfZeroExtend_of_mem Gn.1 hm, Complex.bcfZeroExtend_of_mem Fn.1 hm, hFn_eq]
              rfl
            have hLG_eq : ‖LG‖ = ‖f ((ρ n : ℂ) * circleChar t)‖ := by
              rw [show circleChar t = (AddCircle.toCircle t : ℂ) from by
                rw [circleChar_def, fourier_apply, one_zsmul]]
              exact tendsto_nhds_unique hprod' htF
            simpa [Function.comp_def, show circleChar t = (AddCircle.toCircle t : ℂ) from by
              rw [circleChar_def, fourier_apply, one_zsmul], hLG_eq] using
              ((Real.continuous_rpow_const hp.le).tendsto ‖LG‖).comp htG'
          have hdct : Tendsto (fun k ↦
              Complex.DiskHardySpace.radialMean p (Complex.bcfZeroExtend Gn.1) (sSeq k)) atTop
              (𝓝 (Complex.DiskHardySpace.radialMean p f (ρ n))) := by
            simp only [Complex.DiskHardySpace.radialMean_def]
            refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖Gn‖ ^ p) ?_
              (integrable_const _) ?_ hae_lim
            · intro k
              have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
                  ‖Complex.bcfZeroExtend Gn.1 ((sSeq k : ℂ) * circleChar θ)‖ ^ p :=
                ((hGn_diff.continuousOn.comp_continuous (f := fun θ ↦ (sSeq k : ℂ) * circleChar θ)
                  (continuous_const.mul continuous_circleChar)
                  fun θ ↦ by
                    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                      Real.norm_of_nonneg (hr.1.trans (hs_mem k).1), norm_circleChar, mul_one]
                    exact (hs_mem k).2).norm).rpow_const fun _ ↦ Or.inr hp.le
              exact hcont.aestronglyMeasurable
            · intro k
              refine Eventually.of_forall fun t ↦ ?_
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
              exact Real.rpow_le_rpow (_root_.norm_nonneg _)
                (Complex.norm_bcfZeroExtend_le_norm Gn _) hp.le
          exact (ge_of_tendsto hdct (Eventually.of_forall fun k ↦
            Complex.DiskHardySpace.radialMean_mono hp hGn_diff hr.1 (hs_mem k).1
              (hs_mem k).2)).trans
            (hardy_radialMean_le_norm_rpow hp f ⟨(hρ_pos n).le, (hρ_mem n).2⟩)
      obtain ⟨Ln, hLn_diff, hLn_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
        hGn_diff (by
          rintro ⟨z, hz, hz0⟩; rw [Complex.bcfZeroExtend_of_mem Gn.1 hz] at hz0
          exact hGn_nz ⟨z, hz⟩ hz0)
      let gn : ℂ → ℂ := fun z ↦ Complex.exp (((p / 2 : ℝ) : ℂ) * Ln z)
      have hgn_diff : DifferentiableOn ℂ gn (ball (0 : ℂ) 1) := fun z hz ↦
        (((hLn_diff z hz).const_mul ((p / 2 : ℝ) : ℂ)).cexp)
      have hgn_norm : ∀ z ∈ ball (0 : ℂ) 1,
          ‖gn z‖ ^ 2 = ‖Complex.bcfZeroExtend Gn.1 z‖ ^ p := fun z hz ↦ by
        have hGn_eq : Complex.exp (Ln z) = Complex.bcfZeroExtend Gn.1 z := hLn_eq hz
        have hre : (((p / 2 : ℝ) : ℂ) * Ln z).re = (p / 2) * (Ln z).re := by simp
        rw [Complex.norm_exp, hre, ← Real.exp_nat_mul, Nat.cast_ofNat,
          show 2 * ((p / 2) * (Ln z).re) = p * (Ln z).re by ring,
          mul_comm p (Ln z).re, Real.exp_mul, ← Complex.norm_exp, hGn_eq]
      have hgn_mean : ∀ r ∈ Set.Ico (0 : ℝ) 1,
          Complex.DiskHardySpace.radialMean 2 gn r ≤ ‖f‖ ^ p := fun r hr ↦ by
        have heq : Complex.DiskHardySpace.radialMean 2 gn r =
            Complex.DiskHardySpace.radialMean p (Complex.bcfZeroExtend Gn.1) r := by
          simp only [Complex.DiskHardySpace.radialMean_def]
          congr 1; funext θ
          have hmem : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
              norm_circleChar, mul_one]; exact hr.2
          rw [Real.rpow_two, hgn_norm _ hmem]
        rw [heq]; exact hGn_mean r hr
      let hn : Complex.DiskHardySpace 2 :=
        Complex.DiskHardySpace.mkOfDifferentiableOn gn hgn_diff
          ((Complex.DiskHardySpace.satisfiesHardyBound_iff 2 _).mpr ⟨‖f‖ ^ p, hgn_mean⟩)
      have hhn_val : ∀ z ∈ ball (0 : ℂ) 1, hn z = gn z :=
        fun z hz ↦ Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz
      have hhn_norm : ‖hn‖ ≤ ‖f‖ ^ (p / 2) := by
        refine Complex.DiskHardySpace.norm_le_of_forall_radialMean_le hn
          (Real.rpow_nonneg (hardy_norm_nonneg p f) _) fun r hr ↦ ?_
        rw [← Real.rpow_mul (hardy_norm_nonneg p f), show (p / 2) * 2 = p by ring]
        have heq : Complex.DiskHardySpace.radialMean 2 hn r =
            Complex.DiskHardySpace.radialMean 2 gn r := by
          simp only [Complex.DiskHardySpace.radialMean_def]
          congr 1; funext θ
          have hmem : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
              norm_circleChar, mul_one]; exact hr.2
          rw [hhn_val _ hmem]
        rw [heq]; exact hgn_mean r hr
      refine ⟨hn, hhn_norm, fun z hz ↦ ?_⟩
      have hmul : f ((ρ n : ℂ) * z) =
          Complex.bcfZeroExtend Bn.1 z * Complex.bcfZeroExtend Gn.1 z := by
        rw [Complex.bcfZeroExtend_of_mem Bn.1 hz, Complex.bcfZeroExtend_of_mem Gn.1 hz]
        have h1 : (Fn.1 ⟨z, hz⟩ : ℂ) = Bn.1 ⟨z, hz⟩ * Gn.1 ⟨z, hz⟩ := by rw [hFn_eq]; rfl
        rw [← h1, Complex.coe_toHInftyBanachAlg_apply]
      rw [hhn_val z hz, hgn_norm z hz, hmul, norm_mul]
      refine Real.rpow_le_rpow (mul_nonneg (_root_.norm_nonneg _) (_root_.norm_nonneg _)) ?_ hp.le
      exact mul_le_of_le_one_left (_root_.norm_nonneg _)
        ((Complex.norm_bcfZeroExtend_le_norm Bn z).trans hBn_bl.isInnerElement.norm_le_one)
    choose H hH_norm hH_pt using hstep
    have hlb : TauCeti.IsLocallyBoundedOn (fun n z ↦ H n z) (ball (0 : ℂ) 1) := by
      rw [TauCeti.isLocallyBoundedOn_def]; intro K hK hKc
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, fun _ _ h ↦ h.elim⟩
      · obtain ⟨w₀, hw₀, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
        have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK hw₀)
        refine ⟨(1 - ‖w₀‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖f‖ ^ (p / 2), fun n z hz ↦ ?_⟩
        have hzw : ‖z‖ ≤ ‖w₀‖ := hmax hz
        have h1z : 0 < 1 - ‖z‖ ^ 2 := by
          nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp (hK hz)]
        have h1w : 0 < 1 - ‖w₀‖ ^ 2 := by nlinarith [_root_.norm_nonneg w₀]
        have hrpow_le : (1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - ‖w₀‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos h1w (by nlinarith [_root_.norm_nonneg z]) (by norm_num)
        exact (Complex.DiskHardySpace.norm_apply_le_two (H n) (hK hz)).trans
          (mul_le_mul hrpow_le (hH_norm n) (_root_.norm_nonneg _)
            (Real.rpow_nonneg h1w.le _))
    obtain ⟨φ, g_lim, hφ, hg_diff, hg_lim⟩ :=
      TauCeti.montel isOpen_ball (fun n ↦ (H n).differentiableOn) hlb
    have h_rad : ∀ r ∈ Set.Ico (0 : ℝ) 1,
        Complex.DiskHardySpace.radialMean 2 g_lim r ≤ ‖f‖ ^ p := fun r hr ↦ by
      let B : ℝ := ((1 - r ^ 2) ^ (-(1 / 2 : ℝ)) * ‖f‖ ^ (p / 2)) ^ 2
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have hdct : Tendsto (fun n ↦ Complex.DiskHardySpace.radialMean 2 (H (φ n)) r) atTop
          (𝓝 (Complex.DiskHardySpace.radialMean 2 g_lim r)) := by
        simp only [Complex.DiskHardySpace.radialMean_def]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
        · intro n
          have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
              ‖H (φ n) ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) :=
            (((H (φ n)).continuousOn.comp_continuous (f := fun θ ↦ (r : ℂ) * circleChar θ)
              (continuous_const.mul continuous_circleChar)
              fun θ ↦ by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
                  norm_circleChar, mul_one]; exact hr.2).norm).rpow_const fun _ ↦ Or.inr zero_le_two
          exact hcont.aestronglyMeasurable
        · intro n
          refine Eventually.of_forall fun θ ↦ ?_
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _), Real.rpow_two]
          have hmem : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
              norm_circleChar, mul_one]; exact hr.2
          have h1 := Complex.DiskHardySpace.norm_apply_le_two (H (φ n)) hmem
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_circleChar, mul_one] at h1
          exact pow_le_pow_left₀ (_root_.norm_nonneg _)
            (h1.trans (mul_le_mul_of_nonneg_left (hH_norm (φ n)) (Real.rpow_nonneg h1r.le _))) 2
        · refine Eventually.of_forall fun θ ↦ ?_
          have hmem : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
              norm_circleChar, mul_one]; exact hr.2
          exact ((Real.continuous_rpow_const zero_le_two).tendsto _).comp
            (hg_lim.tendsto_at hmem).norm
      exact le_of_tendsto hdct (Eventually.of_forall fun n ↦
        (Complex.DiskHardySpace.radialMean_le_norm_rpow (H (φ n)) hr).trans
          (by
            rw [Real.rpow_two]
            have hle := pow_le_pow_left₀ (_root_.norm_nonneg _) (hH_norm (φ n)) 2
            rwa [← Real.rpow_two (‖f‖ ^ (p / 2)), ← Real.rpow_mul (hardy_norm_nonneg p f),
              show p / 2 * 2 = p by ring] at hle))
    have h_bound : Complex.DiskHardySpace.SatisfiesHardyBound 2 g_lim :=
      (Complex.DiskHardySpace.satisfiesHardyBound_iff 2 g_lim).mpr ⟨‖f‖ ^ p, h_rad⟩
    let u : Complex.DiskHardySpace 2 :=
      Complex.DiskHardySpace.mkOfDifferentiableOn g_lim hg_diff h_bound
    refine ⟨u, fun z hz ↦ ?_, ?_⟩
    · rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
      have hc : ContinuousAt (fun t : ℝ ↦ f ((t : ℂ) * z)) 1 :=
        (f.analyticAt hz).continuousAt.comp_of_eq (Continuous.continuousAt (by fun_prop))
          (one_mul z)
      have hlim_z : Tendsto (fun n : ℕ ↦ f ((ρ (φ n) : ℂ) * z)) atTop (𝓝 (f z)) := by
        simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
          (hc.tendsto.comp (hρ_tend1.mono_right nhdsWithin_le_nhds)).comp hφ.tendsto_atTop
      have hlim_lhs : Tendsto (fun n : ℕ ↦ ‖f ((ρ (φ n) : ℂ) * z)‖ ^ p) atTop
          (𝓝 (‖f z‖ ^ p)) :=
        ((Real.continuous_rpow_const hp.le).tendsto _).comp
          ((continuous_norm.tendsto _).comp hlim_z)
      have hlim_rhs : Tendsto (fun n : ℕ ↦ ‖H (φ n) z‖ ^ 2) atTop (𝓝 (‖g_lim z‖ ^ 2)) :=
        ((continuous_pow 2).tendsto _).comp (hg_lim.tendsto_at hz).norm
      simpa only [← Real.rpow_two] using
        le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ hH_pt (φ n) z hz)
    · have hun : ‖u‖ ≤ ‖f‖ ^ (p / 2) :=
        Complex.DiskHardySpace.norm_le_of_forall_radialMean_le u
          (Real.rpow_nonneg (hardy_norm_nonneg p f) _) fun r hr ↦ by
            rw [← Real.rpow_mul (hardy_norm_nonneg p f), show p / 2 * 2 = p by ring]
            have hu_eq : Complex.DiskHardySpace.radialMean 2 u r =
                Complex.DiskHardySpace.radialMean 2 g_lim r := by
              simp only [Complex.DiskHardySpace.radialMean_def]
              congr 1; funext θ
              have hmem : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
                  norm_circleChar, mul_one]; exact hr.2
              rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hmem]
            rw [hu_eq]; exact h_rad r hr
      have hsq := pow_le_pow_left₀ (_root_.norm_nonneg u) hun 2
      rwa [← Real.rpow_two (‖f‖ ^ (p / 2)), ← Real.rpow_mul (hardy_norm_nonneg p f),
        show p / 2 * 2 = p by ring] at hsq

/-- **Sharp point evaluation bound (`\eqref{pointb}`)**: for `0 < p`,
`f : Complex.DiskHardySpace p`, and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ≤ ‖f‖ ^ p`. -/
theorem hardy_point_bound {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ≤ ‖f‖ ^ p := by
  obtain ⟨u, hpt, hnorm⟩ := exists_diskHardySpaceTwo_majorant hp f
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  have h2 := Complex.DiskHardySpace.norm_apply_le_two u hz
  have hsq : ‖u z‖ ^ 2 ≤ ((1 - ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖u‖) ^ 2 :=
    pow_le_pow_left₀ (_root_.norm_nonneg _) h2 2
  rw [mul_pow, ← Real.rpow_two ((1 - ‖z‖ ^ 2) ^ _), ← Real.rpow_mul h1z.le,
    show (-(1 / 2 : ℝ)) * 2 = -1 by ring, Real.rpow_neg_one] at hsq
  have hu_pt : ‖u z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    calc ‖u z‖ ^ 2 * (1 - ‖z‖ ^ 2)
        ≤ ((1 - ‖z‖ ^ 2)⁻¹ * ‖u‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hsq h1z.le
      _ = ‖u‖ ^ 2 := by field_simp [h1z.ne']
  exact (mul_le_mul_of_nonneg_right (hpt z hz) h1z.le).trans (hu_pt.trans hnorm)

/-- **Uniform boundary decay (`main.tex:215`)**: for every `0 < p` and
`f : Complex.DiskHardySpace p`, `‖f z‖ ^ p * (1 - ‖z‖ ^ 2) → 0` uniformly as `‖z‖ → 1⁻`. -/
theorem tendsto_hardy_weight_zero {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) < ε := by
  intro ε hε
  obtain ⟨u, hpt, _⟩ := exists_diskHardySpaceTwo_majorant hp f
  have hlim := Complex.DiskHardySpace.tendsto_radDil 2 u
  obtain ⟨s, hs_mem, hs_dist⟩ := Filter.nonempty_of_mem <| Filter.inter_mem
    (Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
    ((Metric.tendsto_nhds.mp hlim) (Real.sqrt (ε / 4)) (Real.sqrt_pos.mpr (by positivity)))
  change dist (if hr : s ∈ Set.Ico (0 : ℝ) 1 then
      Complex.DiskHardySpace.radDil 2 s hr.1 hr.2 u else u) u < Real.sqrt (ε / 4) at hs_dist
  rw [dite_eq_left hs_mem, dist_comm, dist_eq_norm] at hs_dist
  let u_s : Complex.DiskHardySpace 2 := Complex.DiskHardySpace.radDil 2 s hs_mem.1 hs_mem.2 u
  let M : ℝ := (1 - s ^ 2) ^ (-(1 / 2 : ℝ)) * ‖u‖
  have hM_nn : 0 ≤ M := by
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs_mem.1, hs_mem.2]
    exact mul_nonneg (Real.rpow_nonneg h1s.le _) (_root_.norm_nonneg u)
  let δ : ℝ := min (1 / 2) (ε / (8 * (M ^ 2 + 1)))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  refine ⟨1 - δ, by linarith, fun z hz hrz ↦ ?_⟩
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  have h1z_lt : 1 - ‖z‖ ^ 2 < 2 * δ := by
    have h1 : 1 - ‖z‖ ≤ δ := by linarith
    have h2 : 1 + ‖z‖ < 2 := by linarith [mem_ball_zero_iff.mp hz]
    calc 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
      _ ≤ δ * (1 + ‖z‖) := mul_le_mul_of_nonneg_right h1 (by linarith [_root_.norm_nonneg z])
      _ < δ * 2 := mul_lt_mul_of_pos_left h2 hδ_pos
      _ = 2 * δ := by ring
  have htri : ‖u z‖ ≤ ‖(u - u_s) z‖ + ‖u_s z‖ := by
    simpa [Complex.DiskHardySpace.sub_apply] using norm_add_le ((u - u_s) z) (u_s z)
  have hsq_sum : ‖u z‖ ^ 2 ≤ 2 * ‖(u - u_s) z‖ ^ 2 + 2 * ‖u_s z‖ ^ 2 := by
    calc ‖u z‖ ^ 2 ≤ (‖(u - u_s) z‖ + ‖u_s z‖) ^ 2 :=
          pow_le_pow_left₀ (_root_.norm_nonneg _) htri 2
      _ ≤ 2 * ‖(u - u_s) z‖ ^ 2 + 2 * ‖u_s z‖ ^ 2 := by
          nlinarith [sq_nonneg (‖(u - u_s) z‖ - ‖u_s z‖)]
  have hdiff_pt : ‖(u - u_s) z‖ ^ 2 * (1 - ‖z‖ ^ 2) ≤ ‖u - u_s‖ ^ 2 := by
    have h2 := Complex.DiskHardySpace.norm_apply_le_two (u - u_s) hz
    have hsq := pow_le_pow_left₀ (_root_.norm_nonneg _) h2 2
    rw [mul_pow, ← Real.rpow_two ((1 - ‖z‖ ^ 2) ^ _), ← Real.rpow_mul h1z_pos.le,
      show (-(1 / 2 : ℝ)) * 2 = -1 by ring, Real.rpow_neg_one] at hsq
    calc ‖(u - u_s) z‖ ^ 2 * (1 - ‖z‖ ^ 2)
        ≤ ((1 - ‖z‖ ^ 2)⁻¹ * ‖u - u_s‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hsq h1z_pos.le
      _ = ‖u - u_s‖ ^ 2 := by field_simp [h1z_pos.ne']
  have hdiff_small : 2 * (‖(u - u_s) z‖ ^ 2 * (1 - ‖z‖ ^ 2)) < ε / 2 := by
    have hsq_lt : ‖u - u_s‖ ^ 2 < ε / 4 := by
      have hpow := pow_lt_pow_left₀ hs_dist (_root_.norm_nonneg (u - u_s)) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ε / 4)] at hpow
    nlinarith
  have hus_bd : ‖u_s z‖ ≤ M := by
    have hsz_mem : (s : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_mem.1]
      exact (mul_le_of_le_one_right hs_mem.1 (mem_ball_zero_iff.mp hz).le).trans_lt hs_mem.2
    have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs_mem.1, hs_mem.2]
    have hsz_le : ‖(s : ℂ) * z‖ ≤ s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_mem.1]
      exact mul_le_of_le_one_right hs_mem.1 (mem_ball_zero_iff.mp hz).le
    rw [Complex.DiskHardySpace.radDil_apply_of_mem s hs_mem.1 hs_mem.2 u hz]
    exact (Complex.DiskHardySpace.norm_apply_le_two u hsz_mem).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos h1s (by nlinarith [_root_.norm_nonneg ((s : ℂ) * z)])
        (by norm_num)) (_root_.norm_nonneg u))
  have hus_small : 2 * (‖u_s z‖ ^ 2 * (1 - ‖z‖ ^ 2)) < ε / 2 := by
    have hsq_le : ‖u_s z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (_root_.norm_nonneg _) hus_bd 2
    have hδ_le : δ ≤ ε / (8 * (M ^ 2 + 1)) := min_le_right _ _
    calc 2 * (‖u_s z‖ ^ 2 * (1 - ‖z‖ ^ 2))
        ≤ 2 * (M ^ 2 * (1 - ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_le h1z_pos.le) zero_le_two
      _ ≤ 2 * ((M ^ 2 + 1) * (1 - ‖z‖ ^ 2)) := by nlinarith
      _ < 2 * ((M ^ 2 + 1) * (2 * δ)) := by nlinarith
      _ = 4 * (M ^ 2 + 1) * δ := by ring
      _ ≤ 4 * (M ^ 2 + 1) * (ε / (8 * (M ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = ε / 2 := by
          have hne : M ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
  calc ‖f z‖ ^ p * (1 - ‖z‖ ^ 2)
      ≤ ‖u z‖ ^ 2 * (1 - ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right (hpt z hz) h1z_pos.le
    _ ≤ (2 * ‖(u - u_s) z‖ ^ 2 + 2 * ‖u_s z‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hsq_sum h1z_pos.le
    _ = 2 * (‖(u - u_s) z‖ ^ 2 * (1 - ‖z‖ ^ 2)) + 2 * (‖u_s z‖ ^ 2 * (1 - ‖z‖ ^ 2)) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_small hus_small
    _ = ε := add_halves ε

end MajorantAndPointBound

end Papers.arxiv_2203_12349
