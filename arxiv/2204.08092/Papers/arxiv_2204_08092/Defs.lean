module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith, "The
   Existence and Uniqueness of Solutions for Kernel-Based System Identification",
   arXiv:2204.08092 (v1), https://arxiv.org/abs/2204.08092. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Foundations for Kernel-Based Impulse Response Identification

Core time-domain carriers, LTI convolution functionals, Mercer kernels, canonical reproducing
kernel Hilbert spaces (including existence and uniqueness on function spaces), BIBO stability and
integrability predicates, and the regularized impulse-response estimation objective and output
kernel matrix for `arXiv:2204.08092v1`.

## Main declarations

* `Papers.«arxiv-2204.08092».TimeCont`, `Papers.«arxiv-2204.08092».timeContMeasure`,
  `Papers.«arxiv-2204.08092».contInterval`, `Papers.«arxiv-2204.08092».discInterval`:
  continuous-time domain $\mathbb{R}_+ = [0, \infty)$, its canonical Lebesgue measure, and
  extended-endpoint intervals on $\mathbb{R}_+$ and $\mathbb{Z}_+$.
* `Papers.«arxiv-2204.08092».discConvApply`, `Papers.«arxiv-2204.08092».discConvCLM`,
  `Papers.«arxiv-2204.08092».contConvApply`, `Papers.«arxiv-2204.08092».contConvCLM`:
  discrete-time and continuous-time convolution functionals $\mathrm{L}_t^u$.
* `Papers.«arxiv-2204.08092».kernelSection`, `Papers.«arxiv-2204.08092».IsDiscMercerKernel`,
  `Papers.«arxiv-2204.08092».IsContMercerKernel`: Mercer kernels and kernel sections.
* `Papers.«arxiv-2204.08092».IsRKHSWithKernel`, `Papers.«arxiv-2204.08092».MercerRKHS`,
  `Papers.«arxiv-2204.08092».FunctionSpaceRKHSStructure`,
  `Papers.«arxiv-2204.08092».existsUnique_functionSpaceRKHS`: canonical reproducing kernel
  Hilbert space $\mathscr{H}_{\mathbb{k}}$ and Moore--Aronszajn existence and uniqueness.
* `Papers.«arxiv-2204.08092».IsDiscStableKernel`, `Papers.«arxiv-2204.08092».IsContStableKernel`,
  `Papers.«arxiv-2204.08092».IsDiscIntegrableKernel`,
  `Papers.«arxiv-2204.08092».IsContIntegrableKernel`: BIBO-stable and integrable Mercer kernels.
* `Papers.«arxiv-2204.08092».discIdentObjective`, `Papers.«arxiv-2204.08092».contIdentObjective`,
  `Papers.«arxiv-2204.08092».discOutputKernelMatrix`,
  `Papers.«arxiv-2204.08092».contOutputKernelMatrix`: regularized impulse-response estimation
  objective and output kernel matrix $\mathrm{O}$.

## Source correspondence

* `sec_02_Notation.tex` (lines 2--12): `TimeCont`, `timeContMeasure`, `discConvApply`,
  `discConvCLM`, `contConvApply`, `contConvCLM`.
* `sec_03_Problem.tex` `\label{def:kernel_and_section}` (lines 13--22): `kernelSection`,
  `IsDiscMercerKernel`, `IsContMercerKernel`.
* `sec_03_Problem.tex` `\label{thm:kernel_to_RKHS_def}` (lines 23--28): `IsRKHSWithKernel`,
  `MercerRKHS`, `FunctionSpaceRKHSStructure`, `rkhs_equiv_of_isRKHSWithKernel`,
  `existsUnique_functionSpaceRKHS`.
* `sec_03_Problem.tex` (lines 34--63): `IsDiscStableKernel`, `IsContStableKernel`,
  `discIdentObjective`, `contIdentObjective`, `discOutputKernelMatrix`,
  `contOutputKernelMatrix`, `discRepresenterWeights`, `contRepresenterWeights`,
  `discRepresenterFun`, `contRepresenterFun`.
* `sec_04_ConvolutionContinuity.tex` `\label{def:integrable_kernel}` (lines 3--16):
  `IsDiscIntegrableKernel`, `IsContIntegrableKernel`.
-/

public section

namespace Papers.arxiv_2204_08092

open MeasureTheory Set Filter ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix Topology

/-! ### Time domains and extended-endpoint intervals -/

/-- The continuous-time non-negative real half-line $\mathbb{R}_+ = [0, \infty)$. -/
abbrev TimeCont : Type := Set.Ici (0 : ℝ)

/-- Canonical Lebesgue measure restricted to $\mathbb{R}_+ = [0, \infty)$ as a measure on
`TimeCont` (`Measure.comap Subtype.val volume`). -/
noncomputable def timeContMeasure : Measure TimeCont :=
  Measure.comap Subtype.val (volume : Measure ℝ)

/-- Measurable embedding of `TimeCont` into `ℝ`. -/
theorem measurableEmbedding_timeCont_coe :
    MeasurableEmbedding (Subtype.val : TimeCont → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ici

/-- Pushing `timeContMeasure` forward along `Subtype.val : TimeCont → ℝ` yields
`(volume : Measure ℝ).restrict (Set.Ici 0)`. -/
theorem map_coe_timeContMeasure :
    timeContMeasure.map Subtype.val = (volume : Measure ℝ).restrict (Set.Ici (0 : ℝ)) := by
  rw [timeContMeasure, measurableEmbedding_timeCont_coe.map_comap, Subtype.range_coe]

/-- `SigmaFinite` instance for `timeContMeasure`. -/
instance instSigmaFiniteTimeContMeasure : SigmaFinite timeContMeasure :=
  SigmaFinite.of_map timeContMeasure measurable_subtype_coe.aemeasurable <| by
    rw [map_coe_timeContMeasure]
    infer_instance

/-- Integral over `timeContMeasure` equals the set integral over `Set.Ici (0 : ℝ)` in `ℝ`. -/
theorem integral_timeCont_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    (∫ t : TimeCont, f t.1 ∂timeContMeasure) = ∫ x in Set.Ici (0 : ℝ), f x := by
  rw [← map_coe_timeContMeasure, measurableEmbedding_timeCont_coe.integral_map]

/-- Integrability with respect to `timeContMeasure` equals `IntegrableOn` on `Set.Ici (0 : ℝ)`. -/
theorem integrable_timeCont_iff {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable (fun t : TimeCont ↦ f t.1) timeContMeasure ↔
      IntegrableOn f (Set.Ici (0 : ℝ)) volume := by
  change Integrable (f ∘ Subtype.val) timeContMeasure ↔
    Integrable f ((volume : Measure ℝ).restrict (Set.Ici 0))
  rw [← map_coe_timeContMeasure, measurableEmbedding_timeCont_coe.integrable_map_iff.symm]

/-- Extended-endpoint interval $\{t \in \mathbb{R}_+ \mid \underline{\tau} \le t \le \bar{\tau}\}$
on $\mathbb{R}_+$ for $\underline{\tau}, \bar{\tau} \in [-\infty, \infty]$. -/
def contInterval (utau otau : EReal) : Set TimeCont :=
  {t : TimeCont | utau ≤ (t.1 : EReal) ∧ (t.1 : EReal) ≤ otau}

theorem contInterval_def (utau otau : EReal) :
    contInterval utau otau = {t : TimeCont | utau ≤ (t.1 : EReal) ∧ (t.1 : EReal) ≤ otau} := by
  rfl

@[simp]
theorem mem_contInterval_iff {utau otau : EReal} {t : TimeCont} :
    t ∈ contInterval utau otau ↔ utau ≤ (t.1 : EReal) ∧ (t.1 : EReal) ≤ otau := by
  rfl

@[simp]
theorem contInterval_coe_coe {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    contInterval (a : EReal) (b : EReal) = Set.Icc ⟨a, ha⟩ ⟨b, hb⟩ := by
  ext t
  simp only [contInterval, mem_ofPred_eq, EReal.coe_le_coe_iff, mem_Icc]
  rfl

@[simp]
theorem contInterval_coe_top {a : ℝ} (ha : 0 ≤ a) :
    contInterval (a : EReal) ⊤ = Set.Ici ⟨a, ha⟩ := by
  ext t
  simp only [contInterval, mem_ofPred_eq, EReal.coe_le_coe_iff, le_top, and_true, mem_Ici]
  rfl

theorem measurableSet_contInterval (utau otau : EReal) :
    MeasurableSet (contInterval utau otau) := by
  have h1 : MeasurableSet {t : TimeCont | utau ≤ (t.1 : EReal)} :=
    measurableSet_le measurable_const (measurable_coe_real_ereal.comp measurable_subtype_coe)
  have h2 : MeasurableSet {t : TimeCont | (t.1 : EReal) ≤ otau} :=
    measurableSet_le (measurable_coe_real_ereal.comp measurable_subtype_coe) measurable_const
  exact h1.inter h2

/-- Extended-endpoint discrete interval
$\{t \in \mathbb{Z}_+ \mid \underline{\tau} \le t \le \bar{\tau}\}$ on $\mathbb{N}$ for
$\underline{\tau}, \bar{\tau} \in \mathbb{N}_\infty$. -/
def discInterval (utau otau : ℕ∞) : Set ℕ :=
  {t : ℕ | utau ≤ (t : ℕ∞) ∧ (t : ℕ∞) ≤ otau}

theorem discInterval_def (utau otau : ℕ∞) :
    discInterval utau otau = {t : ℕ | utau ≤ (t : ℕ∞) ∧ (t : ℕ∞) ≤ otau} := by
  rfl

@[simp]
theorem mem_discInterval_iff {utau otau : ℕ∞} {t : ℕ} :
    t ∈ discInterval utau otau ↔ utau ≤ (t : ℕ∞) ∧ (t : ℕ∞) ≤ otau := by
  rfl

@[simp]
theorem discInterval_coe_coe (a b : ℕ) :
    discInterval (a : ℕ∞) (b : ℕ∞) = Set.Icc a b := by
  ext t
  simp [discInterval]

@[simp]
theorem discInterval_coe_top (a : ℕ) :
    discInterval (a : ℕ∞) ⊤ = Set.Ici a := by
  ext t
  simp [discInterval]

/-! ### Discrete-time and continuous-time convolution operators -/

/-- Discrete-time LTI convolution evaluation
$\mathrm{L}_t^u(g) = \sum_{s \in \mathbb{Z}_+} g_s u_{t - s}$ for a bounded two-sided input signal
$u \in \ell^\infty(\mathbb{Z})$, time index $t \in \mathbb{Z}$, and sequence
$g : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def discConvApply (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : ℤ) (g : ℕ → ℝ) : ℝ :=
  ∑' s : ℕ, g s * u (t - (s : ℤ))

theorem discConvApply_def (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : ℤ) (g : ℕ → ℝ) :
    discConvApply u t g = ∑' s : ℕ, g s * u (t - (s : ℤ)) := by
  rfl

/-- Pointwise bound $|u_k| \le \|u\|_{\ell^\infty}$ for $u \in \ell^\infty(\iota)$. -/
private theorem abs_lp_top_apply_le {ι : Type*} (u : lp (fun _ : ι ↦ ℝ) ⊤) (k : ι) :
    |u k| ≤ ‖u‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) u k

/-- If $g : \mathbb{N} \to \mathbb{R}$ is summable and $u \in \ell^\infty(\mathbb{Z})$, then
$s \mapsto g_s u_{t - s}$ is absolutely summable. -/
theorem summable_mul_shift_of_summable (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : ℤ) {g : ℕ → ℝ}
    (hg : Summable g) :
    Summable (fun s : ℕ ↦ g s * u (t - (s : ℤ))) :=
  Summable.of_norm_bounded (hg.norm.mul_right ‖u‖) fun s ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_lp_top_apply_le u _) (abs_nonneg _)

/-- Bounded linear convolution functional $\mathrm{L}_t^u : \ell^1(\mathbb{Z}_+) \to \mathbb{R}$. -/
noncomputable def discConvCLM (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : ℤ) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ discConvApply u t g
      map_add' := fun g₁ g₂ ↦ by
        have h1 := summable_mul_shift_of_summable u t (lp.memℓp g₁).summable_of_one
        have h2 := summable_mul_shift_of_summable u t (lp.memℓp g₂).summable_of_one
        simp only [discConvApply_def, lp.coeFn_add, Pi.add_apply, add_mul, h1.tsum_add h2]
      map_smul' := fun c g ↦ by
        simp only [discConvApply_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          RingHom.id_apply, tsum_mul_left] }
    ‖u‖ fun g ↦ by
      have hg : Summable (g : ℕ → ℝ) := (lp.memℓp g).summable_of_one
      have hmul := summable_mul_shift_of_summable u t hg
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, discConvApply_def]
      calc |∑' s : ℕ, g s * u (t - (s : ℤ))|
          ≤ ∑' s : ℕ, |g s * u (t - (s : ℤ))| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hmul.norm
        _ ≤ ∑' s : ℕ, |g s| * ‖u‖ :=
            hmul.abs.tsum_le_tsum
              (fun s ↦ by
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left (abs_lp_top_apply_le u _) (abs_nonneg _))
              (hg.abs.mul_right ‖u‖)
        _ = ‖u‖ * ∑' s : ℕ, |g s| := by rw [tsum_mul_right, mul_comm]
        _ = ‖u‖ * ‖g‖ := by
            congr 1
            simpa [Real.norm_eq_abs] using (lp.norm_eq_tsum_rpow (p := 1) one_pos g).symm

@[simp]
theorem discConvCLM_apply (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : ℤ) (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    discConvCLM u t g = discConvApply u t g := by
  rfl

/-- Quasi-measure-preservation of the reflection-shift $s \mapsto t - s$ from
`(TimeCont, timeContMeasure)` to `(ℝ, volume)`. -/
theorem quasiMeasurePreserving_sub_timeCont (t : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (fun s : TimeCont ↦ t - s.1)
      timeContMeasure (volume : Measure ℝ) := by
  have hsub : MeasurePreserving (fun x : ℝ ↦ t - x) volume volume := by
    have hcomp : (fun x : ℝ ↦ t - x) = (fun y : ℝ ↦ t + y) ∘ (fun x : ℝ ↦ -x) := by
      ext x; simp [sub_eq_add_neg]
    rw [hcomp]
    exact (measurePreserving_add_left (volume : Measure ℝ) t).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hinc : MeasureTheory.QuasiMeasurePreserving (Subtype.val : TimeCont → ℝ)
      timeContMeasure (volume : Measure ℝ) :=
    { aemeasurable := measurable_subtype_coe.aemeasurable
      absolutelyContinuous := Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by
        rw [map_coe_timeContMeasure]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le (Set.Ici (0 : ℝ)) s).trans_eq h0) }
  exact hsub.quasiMeasurePreserving.comp hinc

/-- Almost-everywhere norm bound for any $u \in L^\infty(\mu)$: $\|u x\| \le \|u\|$ $\mu$-a.e. -/
theorem ae_norm_le_lp_top {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (u : Lp E ⊤ μ) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖u‖ := by
  have h := MeasureTheory.ae_le_eLpNormEssSup (f := (u : α → E)) (μ := μ)
  filter_upwards [h] with x hx
  have hle : ‖u x‖ₑ ≤ ‖u‖ₑ := by
    rw [Lp.eNorm_def]
    exact hx.trans eLpNormEssSup_le_eLpNorm_top
  exact eNorm_le_iff_norm_le.mp hle

/-- Almost-everywhere pointwise bound $|u(t - s)| \le \|u\|_{L^\infty(\mathbb{R})}$ on
`timeContMeasure` for $u \in L^\infty(\mathbb{R})$. -/
theorem ae_abs_lp_top_sub_le (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : ℝ) :
    ∀ᵐ s : TimeCont ∂timeContMeasure, |u (t - s.1)| ≤ ‖u‖ := by
  have hae : ∀ᵐ x : ℝ ∂volume, |u x| ≤ ‖u‖ := by
    simpa only [Real.norm_eq_abs] using ae_norm_le_lp_top u
  exact (quasiMeasurePreserving_sub_timeCont t).tendsto_ae.eventually hae

/-- Integrability of $s \mapsto g(s) u(t - s)$ on `timeContMeasure` for
$g \in \mathscr{L}^1(\mathbb{R}_+)$ and $u \in L^\infty(\mathbb{R})$. -/
theorem integrable_mul_shift_of_integrable (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : ℝ)
    {g : TimeCont → ℝ} (hg : Integrable g timeContMeasure) :
    Integrable (fun s : TimeCont ↦ g s * u (t - s.1)) timeContMeasure := by
  have hu_meas : AEStronglyMeasurable (fun s : TimeCont ↦ u (t - s.1)) timeContMeasure :=
    (Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_timeCont t)
  have hae : ∀ᵐ x : ℝ ∂volume, ‖u x‖ ≤ ‖u‖ := ae_norm_le_lp_top u
  have hu_bound : ∀ᵐ s : TimeCont ∂timeContMeasure, ‖u (t - s.1)‖ ≤ ‖u‖ :=
    (quasiMeasurePreserving_sub_timeCont t).tendsto_ae.eventually hae
  exact hg.mul_bdd hu_meas hu_bound

/-- Continuous-time LTI convolution evaluation
$\mathrm{L}_t^u(g) = \int_{\mathbb{R}_+} g_s u_{t - s}\,\mathrm{d}s$ for a bounded input signal
$u \in L^\infty(\mathbb{R})$, time instant $t \in \mathbb{R}$, and
$g : \mathbb{R}_+ \to \mathbb{R}$. -/
noncomputable def contConvApply (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : ℝ)
    (g : TimeCont → ℝ) : ℝ :=
  ∫ s : TimeCont, g s * u (t - s.1) ∂timeContMeasure

theorem contConvApply_def (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : ℝ) (g : TimeCont → ℝ) :
    contConvApply u t g = ∫ s : TimeCont, g s * u (t - s.1) ∂timeContMeasure := by
  rfl

/-- Representative-independence of `contConvApply`: evaluating at `hu₀.toLp` for any measurable
function $u_0 : \mathbb{R} \to \mathbb{R}$ with `MemLp u₀ ⊤ volume` integrates directly against
$u_0(t - s)$. -/
theorem contConvApply_toLp {u₀ : ℝ → ℝ} (hu₀ : MemLp u₀ ⊤ (volume : Measure ℝ)) (t : ℝ)
    (g : TimeCont → ℝ) :
    contConvApply (hu₀.toLp u₀) t g = ∫ s : TimeCont, g s * u₀ (t - s.1) ∂timeContMeasure := by
  rw [contConvApply_def]
  have hae : (fun s : TimeCont ↦ (hu₀.toLp u₀ : ℝ → ℝ) (t - s.1)) =ᵐ[timeContMeasure]
      fun s : TimeCont ↦ u₀ (t - s.1) :=
    (quasiMeasurePreserving_sub_timeCont t).tendsto_ae.eventually (MemLp.coeFn_toLp hu₀)
  refine integral_congr_ae ?_
  filter_upwards [hae] with s hs
  rw [hs]

/-- Bounded linear convolution functional $\mathrm{L}_t^u : L^1(\mathbb{R}_+) \to \mathbb{R}$. -/
noncomputable def contConvCLM (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : ℝ) :
    Lp ℝ 1 timeContMeasure →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ contConvApply u t g
      map_add' := fun g₁ g₂ ↦ by
        simp only [contConvApply_def]
        have h1 := integrable_mul_shift_of_integrable u t (L1.integrable_coeFn g₁)
        have h2 := integrable_mul_shift_of_integrable u t (L1.integrable_coeFn g₂)
        have hae : (fun s : TimeCont ↦ (g₁ + g₂ : Lp ℝ 1 timeContMeasure) s * u (t - s.1))
            =ᵐ[timeContMeasure] fun s ↦ g₁ s * u (t - s.1) + g₂ s * u (t - s.1) := by
          filter_upwards [Lp.coeFn_add g₁ g₂] with s hs
          rw [hs, Pi.add_apply, add_mul]
        rw [integral_congr_ae hae, integral_add h1 h2]
      map_smul' := fun c g ↦ by
        simp only [contConvApply_def, RingHom.id_apply, smul_eq_mul]
        have hae : (fun s : TimeCont ↦ (c • g : Lp ℝ 1 timeContMeasure) s * u (t - s.1))
            =ᵐ[timeContMeasure] fun s ↦ c * (g s * u (t - s.1)) := by
          filter_upwards [Lp.coeFn_smul c g] with s hs
          rw [hs, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hae, integral_const_mul] }
    ‖u‖ fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, contConvApply_def]
      have hg : Integrable (g : TimeCont → ℝ) timeContMeasure := L1.integrable_coeFn g
      have hbound : ∀ᵐ s : TimeCont ∂timeContMeasure, ‖g s * u (t - s.1)‖ ≤ ‖u‖ * ‖g s‖ := by
        filter_upwards [(quasiMeasurePreserving_sub_timeCont t).tendsto_ae.eventually
          (ae_norm_le_lp_top u)] with s hs
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      have hnorm_g : (∫ s : TimeCont, ‖g s‖ ∂timeContMeasure) = ‖g‖ := by
        have hL1 : ENNReal.ofReal ‖g‖ = ∫⁻ x : TimeCont, ‖g x‖ₑ ∂timeContMeasure :=
          L1.ofReal_norm_eq_lintegral g
        have hpos : 0 ≤ ∫ s : TimeCont, ‖g s‖ ∂timeContMeasure :=
          integral_nonneg fun _ ↦ norm_nonneg _
        have hlin : (∫⁻ s : TimeCont, ‖g s‖ₑ ∂timeContMeasure) =
            ENNReal.ofReal (∫ s : TimeCont, ‖g s‖ ∂timeContMeasure) :=
          (ofReal_integral_norm_eq_lintegral_eNorm hg).symm
        have heq : ENNReal.ofReal (∫ s : TimeCont, ‖g s‖ ∂timeContMeasure) = ENNReal.ofReal ‖g‖ :=
          hlin.symm.trans hL1.symm
        exact (ENNReal.ofReal_eq_ofReal_iff hpos (norm_nonneg g)).mp heq
      calc ‖∫ s : TimeCont, g s * u (t - s.1) ∂timeContMeasure‖
          ≤ ∫ s : TimeCont, ‖g s * u (t - s.1)‖ ∂timeContMeasure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s : TimeCont, ‖u‖ * ‖g s‖ ∂timeContMeasure :=
            integral_mono_ae (integrable_mul_shift_of_integrable u t hg).norm
              (hg.norm.const_mul ‖u‖) hbound
        _ = ‖u‖ * ∫ s : TimeCont, ‖g s‖ ∂timeContMeasure := integral_const_mul _ _
        _ = ‖u‖ * ‖g‖ := by rw [hnorm_g]

@[simp]
theorem contConvCLM_apply (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : ℝ)
    (g : Lp ℝ 1 timeContMeasure) :
    contConvCLM u t g = contConvApply u t g := by
  rfl

/-! ### Mercer kernels and kernel sections (`def:kernel_and_section`) -/

/-- The section $\mathbb{k}_t : \mathbb{T} \to \mathbb{R}$ of a kernel
$\mathbb{k} : \mathbb{T} \times \mathbb{T} \to \mathbb{R}$ at $t \in \mathbb{T}$, defined by
$\mathbb{k}_t(s) = \mathbb{k}(t, s)$. -/
def kernelSection {T : Type*} (k : T → T → ℝ) (t : T) : T → ℝ :=
  fun s ↦ k t s

theorem kernelSection_def {T : Type*} (k : T → T → ℝ) (t : T) :
    kernelSection k t = fun s ↦ k t s := by
  rfl

@[simp]
theorem kernelSection_apply {T : Type*} (k : T → T → ℝ) (t s : T) :
    kernelSection k t s = k t s := by
  rfl

/-- Equivalence between Mathlib's `Matrix.PosSemidef` on a real kernel $k : T \to T \to \mathbb{R}$
and symmetry together with nonnegativity of all finite quadratic forms
$\sum_{i=1}^n \sum_{j=1}^n a_i k(t_i, t_j) a_j \ge 0$. -/
theorem posSemidef_real_iff_sum_nonneg {T : Type*} (k : T → T → ℝ) :
    Matrix.PosSemidef k ↔
      (∀ s t : T, k s t = k t s) ∧
        ∀ (n : ℕ) (t : Fin n → T) (a : Fin n → ℝ),
          0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * k (t i) (t j) * a j := by
  classical
  constructor
  · rintro ⟨hHerm, hpsd⟩
    refine ⟨fun s t ↦ by simpa using hHerm.apply t s, fun n t a ↦ ?_⟩
    have hsub : (Matrix.submatrix k t t).PosSemidef := Matrix.PosSemidef.submatrix ⟨hHerm, hpsd⟩ t
    have hdot := hsub.dotProduct_mulVec_nonneg a
    have hrew : (star a ⬝ᵥ (Matrix.submatrix k t t *ᵥ a)) =
        ∑ i : Fin n, ∑ j : Fin n, a i * k (t i) (t j) * a j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change a i * (k (t i) (t j) * a j) = a i * k (t i) (t j) * a j
      ring
    rwa [hrew] at hdot
  · rintro ⟨hsymm, hsum⟩
    refine ⟨Matrix.IsHermitian.ext_iff.mpr fun s t ↦ by simpa using hsymm t s, fun x ↦ ?_⟩
    let e := x.support.equivFin
    let t : Fin x.support.card → T := fun i ↦ (e.symm i).1
    let a : Fin x.support.card → ℝ := fun i ↦ x (t i)
    have h := hsum x.support.card t a
    have hrew1 : (∑ i : Fin x.support.card, ∑ j : Fin x.support.card, a i * k (t i) (t j) * a j) =
        ∑ i : x.support, ∑ j : x.support, x i.1 * k i.1 j.1 * x j.1 := by
      refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
      refine Fintype.sum_equiv e.symm _ _ fun j ↦ rfl
    have hrew2 : (∑ i : x.support, ∑ j : x.support, x i.1 * k i.1 j.1 * x j.1) =
        ∑ i ∈ x.support, ∑ j ∈ x.support, x i * k i j * x j := by
      rw [← Finset.sum_coe_sort x.support]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort x.support]
    have hrew3 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * k i j * xj) =
        ∑ i ∈ x.support, ∑ j ∈ x.support, x i * k i j * x j := by
      simp [Finsupp.sum]
    change 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * k i j * xj
    rw [hrew3, ← hrew2, ← hrew1]
    exact h

/-- Discrete-time Mercer kernel $\mathbb{k} : \mathbb{Z}_+ \times \mathbb{Z}_+ \to \mathbb{R}$:
a symmetric function satisfying $\sum_{i=1}^n \sum_{j=1}^n a_i \mathbb{k}(t_i, t_j) a_j \ge 0$
for all finite node tuples and real weights. -/
structure IsDiscMercerKernel (k : ℕ → ℕ → ℝ) : Prop where
  /-- Symmetry $\mathbb{k}(s, t) = \mathbb{k}(t, s)$. -/
  symm : ∀ s t : ℕ, k s t = k t s
  /-- Finite-sample positive semidefiniteness
  $\sum_{i, j} a_i \mathbb{k}(t_i, t_j) a_j \ge 0$. -/
  posSemidef : ∀ (n : ℕ) (t : Fin n → ℕ) (a : Fin n → ℝ),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * k (t i) (t j) * a j

/-- Equivalence between `IsDiscMercerKernel k` and `Matrix.PosSemidef k`. -/
@[simp]
theorem isDiscMercerKernel_iff_posSemidef (k : ℕ → ℕ → ℝ) :
    IsDiscMercerKernel k ↔ Matrix.PosSemidef k := by
  rw [posSemidef_real_iff_sum_nonneg]
  exact ⟨fun h ↦ ⟨h.symm, h.posSemidef⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Canonical `Matrix.PosSemidef` witness associated with a discrete-time Mercer kernel. -/
theorem IsDiscMercerKernel.matrixPosSemidef {k : ℕ → ℕ → ℝ} (hk : IsDiscMercerKernel k) :
    Matrix.PosSemidef k :=
  (isDiscMercerKernel_iff_posSemidef k).mp hk

/-- Continuous-time Mercer kernel $\mathbb{k} : \mathbb{R}_+ \times \mathbb{R}_+ \to \mathbb{R}$:
a symmetric, jointly continuous function satisfying
$\sum_{i=1}^n \sum_{j=1}^n a_i \mathbb{k}(t_i, t_j) a_j \ge 0$ for all finite node tuples and
real weights. -/
structure IsContMercerKernel (k : TimeCont → TimeCont → ℝ) : Prop where
  /-- Symmetry $\mathbb{k}(s, t) = \mathbb{k}(t, s)$. -/
  symm : ∀ s t : TimeCont, k s t = k t s
  /-- Joint continuity of $\mathbb{k}$ on $\mathbb{R}_+ \times \mathbb{R}_+$. -/
  continuous : Continuous (Function.uncurry k)
  /-- Finite-sample positive semidefiniteness
  $\sum_{i, j} a_i \mathbb{k}(t_i, t_j) a_j \ge 0$. -/
  posSemidef : ∀ (n : ℕ) (t : Fin n → TimeCont) (a : Fin n → ℝ),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * k (t i) (t j) * a j

/-- Equivalence between `IsContMercerKernel k` and joint continuity together with
`Matrix.PosSemidef k`. -/
@[simp]
theorem isContMercerKernel_iff_posSemidef (k : TimeCont → TimeCont → ℝ) :
    IsContMercerKernel k ↔ Continuous (Function.uncurry k) ∧ Matrix.PosSemidef k := by
  rw [posSemidef_real_iff_sum_nonneg]
  exact ⟨fun h ↦ ⟨h.continuous, h.symm, h.posSemidef⟩, fun ⟨hc, hs, hp⟩ ↦ ⟨hs, hc, hp⟩⟩

/-- Canonical `Matrix.PosSemidef` witness associated with a continuous-time Mercer kernel. -/
theorem IsContMercerKernel.matrixPosSemidef {k : TimeCont → TimeCont → ℝ}
    (hk : IsContMercerKernel k) : Matrix.PosSemidef k :=
  ((isContMercerKernel_iff_posSemidef k).mp hk).2

/-! ### Reproducing kernel Hilbert spaces and Moore--Aronszajn theorem (`thm:kernel_to_RKHS_def`) -/

/-- A real reproducing kernel Hilbert space `H` over `T` (`RKHS ℝ H T ℝ`) is an *RKHS with kernel*
`k : T → T → ℝ` if, for every `t : T`, there is an element `kt : H` representing the section
`kernelSection k t` (`⇑kt = kernelSection k t`) and reproducing point evaluations via
`⟪g, kt⟫_ℝ = g t` for all `g : H`. -/
def IsRKHSWithKernel {T : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H T ℝ] (k : T → T → ℝ) : Prop :=
  ∀ t : T, ∃ kt : H, ⇑kt = kernelSection k t ∧ ∀ g : H, ⟪g, kt⟫_ℝ = g t

theorem isRKHSWithKernel_def {T : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H T ℝ] (k : T → T → ℝ) :
    IsRKHSWithKernel H k =
      ∀ t : T, ∃ kt : H, ⇑kt = kernelSection k t ∧ ∀ g : H, ⟪g, kt⟫_ℝ = g t := by
  rfl

section RKHSWithKernelAPI

variable {T H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H T ℝ] {k : T → T → ℝ}

/-- In a complete `RKHS ℝ H T ℝ` with kernel `k`, the unique section vector at `t` equals
`RKHS.kerFun H t 1`, so `(RKHS.kerFun H t 1) s = k t s`. -/
theorem IsRKHSWithKernel.kerFun_one_coe (hH : IsRKHSWithKernel H k) (t : T) :
    ⇑(RKHS.kerFun H t 1) = kernelSection k t := by
  obtain ⟨kt, hcoe, hrep⟩ := hH t
  have heq : kt = RKHS.kerFun H t 1 := by
    refine ext_inner_left ℝ fun g ↦ ?_
    simp [hrep g]
  rwa [← heq]

theorem IsRKHSWithKernel.kerFun_one_apply (hH : IsRKHSWithKernel H k) (t s : T) :
    RKHS.kerFun H t 1 s = k t s :=
  congrFun (hH.kerFun_one_coe t) s

/-- In a complete `RKHS ℝ H T ℝ` with kernel `k`, `RKHS.kernel H s t 1 = k t s`. -/
theorem IsRKHSWithKernel.kernel_one (hH : IsRKHSWithKernel H k) (s t : T) :
    RKHS.kernel H s t 1 = k t s := by
  rw [← RKHS.kerFun_apply, hH.kerFun_one_apply]

/-- Symmetry of `k` holds automatically whenever `IsRKHSWithKernel H k`. -/
theorem IsRKHSWithKernel.symm (hH : IsRKHSWithKernel H k) (s t : T) :
    k s t = k t s := by
  have hHerm : (RKHS.kernel H t s).adjoint 1 = RKHS.kernel H s t 1 :=
    congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) ((RKHS.isHermitian_kernel H).apply s t)
  have hadj : (RKHS.kernel H t s).adjoint 1 = RKHS.kernel H t s 1 := by
    have hin := ContinuousLinearMap.adjoint_inner_right (RKHS.kernel H t s) (1 : ℝ) 1
    simpa only [RCLike.inner_apply, conj_trivial, mul_one, one_mul] using hin
  rw [← hH.kernel_one t s, ← hH.kernel_one s t, ← hHerm, hadj]

/-- Positive semidefiniteness of `k` holds automatically whenever `IsRKHSWithKernel H k`. -/
theorem IsRKHSWithKernel.posSemidef (hH : IsRKHSWithKernel H k) :
    Matrix.PosSemidef k :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq fun s t ↦
    (hH.kernel_one s t).trans (hH.symm t s)).1

/-- Inner product of two kernel sections in `H`: `⟪kerFun H s 1, kerFun H t 1⟫_ℝ = k s t`. -/
theorem IsRKHSWithKernel.inner_kerFun_one (hH : IsRKHSWithKernel H k) (s t : T) :
    ⟪RKHS.kerFun H s 1, RKHS.kerFun H t 1⟫_ℝ = k s t := by
  simp [hH.kernel_one]

/-- Squared norm of a kernel section: `‖kerFun H t 1‖ ^ 2 = k t t`. -/
theorem IsRKHSWithKernel.norm_kerFun_one_sq (hH : IsRKHSWithKernel H k) (t : T) :
    ‖RKHS.kerFun H t 1‖ ^ 2 = k t t := by
  rw [← real_inner_self_eq_norm_sq, hH.inner_kerFun_one]

/-- Diagonal values `k t t` are nonnegative. -/
theorem IsRKHSWithKernel.diag_nonneg (hH : IsRKHSWithKernel H k) (t : T) :
    0 ≤ k t t := by
  rw [← hH.norm_kerFun_one_sq]
  exact sq_nonneg _

/-- Pointwise evaluation bound `|g t| ≤ √(k t t) * ‖g‖` in an RKHS with kernel `k`. -/
theorem IsRKHSWithKernel.abs_apply_le (hH : IsRKHSWithKernel H k) (g : H) (t : T) :
    |g t| ≤ Real.sqrt (k t t) * ‖g‖ := by
  have hrep : g t = ⟪g, RKHS.kerFun H t 1⟫_ℝ := by simp
  rw [hrep]
  calc |⟪g, RKHS.kerFun H t 1⟫_ℝ|
      ≤ ‖g‖ * ‖RKHS.kerFun H t 1‖ := abs_real_inner_le_norm g _
    _ = Real.sqrt (k t t) * ‖g‖ := by
        rw [mul_comm, ← Real.sqrt_sq (norm_nonneg (RKHS.kerFun H t 1)), hH.norm_kerFun_one_sq]

/-- Characterization of `IsRKHSWithKernel H k` via `RKHS.kernel H`. -/
theorem isRKHSWithKernel_iff_kernel_eq :
    IsRKHSWithKernel H k ↔ ∀ s t : T, RKHS.kernel H s t 1 = k t s := by
  refine ⟨fun hH ↦ hH.kernel_one, fun hk t ↦ ⟨RKHS.kerFun H t 1, ?_, fun g ↦ by simp⟩⟩
  ext s
  simp [hk s t]

end RKHSWithKernelAPI

/-- Canonical reproducing kernel Hilbert space $\mathscr{H}_{\mathbb{k}}$ associated with a real
positive-semidefinite kernel $k : T \to T \to \mathbb{R}$, wrapping `hk.KolmogorovSpace` so that
`NormedAddCommGroup`, `InnerProductSpace ℝ`, `CompleteSpace`, and `RKHS ℝ (MercerRKHS hk) T ℝ`
synthesize automatically. -/
noncomputable abbrev MercerRKHS {T : Type*} {k : T → T → ℝ} (hk : Matrix.PosSemidef k) :
    Type _ :=
  hk.KolmogorovSpace

section MercerRKHSAPI

variable {T : Type*} {k : T → T → ℝ} (hk : Matrix.PosSemidef k)

/-- `MercerRKHS hk` satisfies `IsRKHSWithKernel (MercerRKHS hk) k` under `hk.rkhs`. -/
theorem isRKHSWithKernel_mercerRKHS :
    let : RKHS ℝ (MercerRKHS hk) T ℝ := hk.rkhs
    IsRKHSWithKernel (MercerRKHS hk) k := by
  let : RKHS ℝ (MercerRKHS hk) T ℝ := hk.rkhs
  intro _ t
  refine ⟨hk.kolmogorovFeature t, ?_, fun g ↦ ?_⟩
  · ext s
    change (hk.kolmogorovFeature t) s = kernelSection k t s
    rw [Matrix.PosSemidef.rkhs_apply, kernelSection_apply, hk.inner_kolmogorovFeature]
    simpa [star_trivial] using hk.isHermitian.apply t s
  · rw [real_inner_comm]
    exact (hk.rkhs_apply g t).symm

end MercerRKHSAPI

/-- Canonical discrete-time RKHS $\mathscr{H}_{\mathbb{k}}$ of a discrete-time Mercer kernel. -/
noncomputable abbrev DiscMercerRKHS {k : ℕ → ℕ → ℝ} (hk : IsDiscMercerKernel k) : Type :=
  MercerRKHS hk.matrixPosSemidef

/-- Canonical continuous-time RKHS $\mathscr{H}_{\mathbb{k}}$ of a continuous-time Mercer kernel. -/
noncomputable abbrev ContMercerRKHS {k : TimeCont → TimeCont → ℝ} (hk : IsContMercerKernel k) :
    Type :=
  MercerRKHS hk.matrixPosSemidef

/-- **Existence and isometric uniqueness on `RKHS` (`thm:kernel_to_RKHS_def`)**:
for any positive-semidefinite real kernel `k : T → T → ℝ`, `MercerRKHS hk` (equipped with `hk.rkhs`)
is a complete real Hilbert space satisfying `IsRKHSWithKernel (MercerRKHS hk) k`, and any two
complete `RKHS`s satisfying `IsRKHSWithKernel` for `k` are linked by a unique function-preserving
linear isometric equivalence. -/
theorem rkhs_equiv_of_isRKHSWithKernel {T H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ T ℝ]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [RKHS ℝ H₂ T ℝ]
    {k : T → T → ℝ} (h₁ : IsRKHSWithKernel H₁ k) (h₂ : IsRKHSWithKernel H₂ k) :
    ∃! e : H₁ ≃ₗᵢ[ℝ] H₂, ∀ g : H₁, ⇑(e g) = ⇑g := by
  have hker : RKHS.kernel H₁ = RKHS.kernel H₂ := by
    funext s t
    refine ContinuousLinearMap.ext fun r ↦ ?_
    have hr : r = r * (1 : ℝ) := (mul_one r).symm
    have hs₁ : RKHS.kernel H₁ s t (r • (1 : ℝ)) = r • RKHS.kernel H₁ s t 1 :=
      (RKHS.kernel H₁ s t).map_smul r 1
    have hs₂ : RKHS.kernel H₂ s t (r • (1 : ℝ)) = r • RKHS.kernel H₂ s t 1 :=
      (RKHS.kernel H₂ s t).map_smul r 1
    rw [hr, ← smul_eq_mul, hs₁, hs₂, h₁.kernel_one s t, h₂.kernel_one s t]
  refine ⟨RKHS.equiv hker, fun g ↦ RKHS.coe_equiv hker g, fun e he ↦ ?_⟩
  ext g : 1
  refine RKHS.ext fun t ↦ ?_
  rw [congrFun (he g) t, congrFun (RKHS.coe_equiv hker g) t]

/-- Type wrapper around a subspace $S \subseteq \mathbb{R}^T$ carrying a Hilbert-space structure
without inheriting the subtype product topology from `T → ℝ`. -/
structure FunctionSpaceCarrier {T : Type*} (S : Submodule ℝ (T → ℝ)) where
  /-- Underlying function in $T \to \mathbb{R}$. -/
  val : T → ℝ
  /-- Membership proof in the subspace $S$. -/
  mem : val ∈ S

@[ext]
theorem FunctionSpaceCarrier.ext {T : Type*} {S : Submodule ℝ (T → ℝ)}
    {f g : FunctionSpaceCarrier S} (h : f.val = g.val) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

section FunctionSpaceCarrierInstances

variable {T : Type*} {S : Submodule ℝ (T → ℝ)}

instance instZeroFunctionSpaceCarrier : Zero (FunctionSpaceCarrier S) := ⟨⟨0, S.zero_mem⟩⟩
instance instAddFunctionSpaceCarrier : Add (FunctionSpaceCarrier S) :=
  ⟨fun f g ↦ ⟨f.val + g.val, S.add_mem f.mem g.mem⟩⟩
instance instNegFunctionSpaceCarrier : Neg (FunctionSpaceCarrier S) :=
  ⟨fun f ↦ ⟨-f.val, S.neg_mem f.mem⟩⟩
instance instSubFunctionSpaceCarrier : Sub (FunctionSpaceCarrier S) :=
  ⟨fun f g ↦ ⟨f.val - g.val, S.sub_mem f.mem g.mem⟩⟩
instance instSMulFunctionSpaceCarrier : SMul ℝ (FunctionSpaceCarrier S) :=
  ⟨fun c f ↦ ⟨c • f.val, S.smul_mem c f.mem⟩⟩
instance instNSMulFunctionSpaceCarrier : SMul ℕ (FunctionSpaceCarrier S) :=
  ⟨fun n f ↦ ⟨n • f.val, nsmul_mem f.mem n⟩⟩
instance instZSMulFunctionSpaceCarrier : SMul ℤ (FunctionSpaceCarrier S) :=
  ⟨fun n f ↦ ⟨n • f.val, zsmul_mem f.mem n⟩⟩

instance instAddCommGroupFunctionSpaceCarrier : AddCommGroup (FunctionSpaceCarrier S) where
  add := (· + ·)
  add_assoc f g h := FunctionSpaceCarrier.ext (add_assoc f.val g.val h.val)
  zero := 0
  zero_add f := FunctionSpaceCarrier.ext (zero_add f.val)
  add_zero f := FunctionSpaceCarrier.ext (add_zero f.val)
  nsmul n f := n • f
  nsmul_zero f := FunctionSpaceCarrier.ext (zero_nsmul f.val)
  nsmul_succ n f := FunctionSpaceCarrier.ext (succ_nsmul f.val n)
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg f g := FunctionSpaceCarrier.ext (sub_eq_add_neg f.val g.val)
  zsmul n f := n • f
  zsmul_zero' f := FunctionSpaceCarrier.ext (zero_zsmul f.val)
  zsmul_succ' n f := FunctionSpaceCarrier.ext (SubNegMonoid.zsmul_succ' n f.val)
  zsmul_neg' n f := FunctionSpaceCarrier.ext (SubNegMonoid.zsmul_neg' n f.val)
  neg_add_cancel f := FunctionSpaceCarrier.ext (neg_add_cancel f.val)
  add_comm f g := FunctionSpaceCarrier.ext (add_comm f.val g.val)

instance instModuleFunctionSpaceCarrier : Module ℝ (FunctionSpaceCarrier S) where
  smul := (· • ·)
  one_smul f := FunctionSpaceCarrier.ext (one_smul ℝ f.val)
  mul_smul a b f := FunctionSpaceCarrier.ext (mul_smul a b f.val)
  smul_zero a := FunctionSpaceCarrier.ext (smul_zero a)
  smul_add a f g := FunctionSpaceCarrier.ext (smul_add a f.val g.val)
  add_smul a b f := FunctionSpaceCarrier.ext (add_smul a b f.val)
  zero_smul f := FunctionSpaceCarrier.ext (zero_smul ℝ f.val)

end FunctionSpaceCarrierInstances

/-- Literal function-subspace RKHS structure on a linear subspace $S \subseteq \mathbb{R}^T$
endowed with an inner-product Hilbert space structure (`thm:kernel_to_RKHS_def`):
(i) every section $\mathbb{k}_t$ belongs to $S$, and
(ii) $\langle g, \mathbb{k}_t \rangle_S = g(t)$ for all $g \in S$ and $t \in T$. -/
structure FunctionSpaceRKHSStructure {T : Type*} (k : T → T → ℝ)
    (S : Submodule ℝ (T → ℝ)) where
  /-- Positive-definite real inner-product core on `FunctionSpaceCarrier S`. -/
  core : InnerProductSpace.Core ℝ (FunctionSpaceCarrier S)
  /-- Completeness of `FunctionSpaceCarrier S` as a Hilbert space under the induced norm. -/
  completeSpace : @CompleteSpace (FunctionSpaceCarrier S)
    core.toNormedAddCommGroup.toUniformSpace
  /-- Condition (i): every kernel section $\mathbb{k}_t$ lies in $S$. -/
  section_mem : ∀ t : T, kernelSection k t ∈ S
  /-- Condition (ii): reproducing property $\langle g, \mathbb{k}_t \rangle_S = g_t$. -/
  reproducing : ∀ (t : T) (g : FunctionSpaceCarrier S),
    core.inner g ⟨kernelSection k t, section_mem t⟩ = g.val t

private noncomputable def evalByFunctionSpaceInner {T : Type*} {k : T → T → ℝ}
    {S : Submodule ℝ (T → ℝ)} (st : FunctionSpaceRKHSStructure k S) (t : T) :
    let : NormedAddCommGroup (FunctionSpaceCarrier S) := st.core.toNormedAddCommGroup
    FunctionSpaceCarrier S →L[ℝ] ℝ :=
  let : NormedAddCommGroup (FunctionSpaceCarrier S) := st.core.toNormedAddCommGroup
  let : InnerProductSpace ℝ (FunctionSpaceCarrier S) :=
    InnerProductSpace.ofCore st.core.toCore
  let kt : FunctionSpaceCarrier S := ⟨kernelSection k t, st.section_mem t⟩
  LinearMap.mkContinuous
    { toFun := fun x ↦ st.core.inner x kt
      map_add' := fun x₁ x₂ ↦ st.core.add_left x₁ x₂ kt
      map_smul' := fun c x ↦ by simpa using st.core.smul_left x kt c }
    ‖kt‖ fun x ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, mul_comm]
      exact abs_real_inner_le_norm x kt

@[instance_reducible]
private noncomputable def rkhsOfFunctionSpaceStructure {T : Type*} {k : T → T → ℝ}
    {S : Submodule ℝ (T → ℝ)} (st : FunctionSpaceRKHSStructure k S) :
    let : NormedAddCommGroup (FunctionSpaceCarrier S) := st.core.toNormedAddCommGroup
    let : InnerProductSpace ℝ (FunctionSpaceCarrier S) :=
      InnerProductSpace.ofCore st.core.toCore
    RKHS ℝ (FunctionSpaceCarrier S) T ℝ :=
  let : NormedAddCommGroup (FunctionSpaceCarrier S) := st.core.toNormedAddCommGroup
  let : InnerProductSpace ℝ (FunctionSpaceCarrier S) :=
    InnerProductSpace.ofCore st.core.toCore
  { coeCLM := ContinuousLinearMap.pi fun t ↦ evalByFunctionSpaceInner st t
    coeCLM_injective := fun f g hfg ↦ by
      refine FunctionSpaceCarrier.ext (funext fun t ↦ ?_)
      have ht := congrFun hfg t
      change st.core.inner f ⟨kernelSection k t, st.section_mem t⟩ =
        st.core.inner g ⟨kernelSection k t, st.section_mem t⟩ at ht
      rwa [st.reproducing t f, st.reproducing t g] at ht }

/-- **Moore--Aronszajn Existence and Function-Space Uniqueness (`thm:kernel_to_RKHS_def`)**:
for every positive-semidefinite real kernel $k : T \to T \to \mathbb{R}$ (in particular every
discrete-time or continuous-time Mercer kernel), there exists a Hilbert subspace
$S \subseteq \mathbb{R}^T$ satisfying (i) $\mathbb{k}_t \in S$ and
(ii) $\langle g, \mathbb{k}_t \rangle_S = g_t$, and any two such Hilbert subspaces $S_1, S_2$ of
$\mathbb{R}^T$ coincide both as subsets ($S_1 = S_2$) and in every inner product
($\langle f, g \rangle_{S_1} = \langle f, g \rangle_{S_2}$). -/
theorem existsUnique_functionSpaceRKHS {T : Type*} {k : T → T → ℝ} (hk : Matrix.PosSemidef k) :
    (∃ S : Submodule ℝ (T → ℝ), Nonempty (FunctionSpaceRKHSStructure k S)) ∧
      ∀ (S₁ S₂ : Submodule ℝ (T → ℝ))
        (st₁ : FunctionSpaceRKHSStructure k S₁) (st₂ : FunctionSpaceRKHSStructure k S₂),
        S₁ = S₂ ∧ ∀ (f g : T → ℝ) (hf₁ : f ∈ S₁) (hg₁ : g ∈ S₁) (hf₂ : f ∈ S₂) (hg₂ : g ∈ S₂),
          st₁.core.inner ⟨f, hf₁⟩ ⟨g, hg₁⟩ = st₂.core.inner ⟨f, hf₂⟩ ⟨g, hg₂⟩ := by
  constructor
  · let : RKHS ℝ (MercerRKHS hk) T ℝ := hk.rkhs
    let L : MercerRKHS hk →ₗ[ℝ] (T → ℝ) :=
      (RKHS.coeCLM ℝ (H := MercerRKHS hk)).toLinearMap
    have hinj : Function.Injective L := RKHS.coeCLM_injective (𝕜 := ℝ) (H := MercerRKHS hk)
    let S : Submodule ℝ (T → ℝ) := LinearMap.range L
    let eLinSub : MercerRKHS hk ≃ₗ[ℝ] S := LinearEquiv.ofInjective L hinj
    let eLin : FunctionSpaceCarrier S ≃ₗ[ℝ] MercerRKHS hk :=
      { toFun := fun f ↦ eLinSub.symm ⟨f.val, f.mem⟩
        invFun := fun x ↦ ⟨L x, ⟨x, rfl⟩⟩
        left_inv := fun f ↦ FunctionSpaceCarrier.ext <|
          congrArg Subtype.val (eLinSub.apply_symm_apply ⟨f.val, f.mem⟩)
        right_inv := fun x ↦ eLinSub.left_inv x
        map_add' := fun f g ↦ by
          have : (⟨(f + g).val, (f + g).mem⟩ : S) = ⟨f.val, f.mem⟩ + ⟨g.val, g.mem⟩ := rfl
          rw [this, map_add]
        map_smul' := fun c f ↦ by
          have : (⟨(c • f).val, (c • f).mem⟩ : S) = c • ⟨f.val, f.mem⟩ := rfl
          rw [this, map_smul]; rfl }
    let core : InnerProductSpace.Core ℝ (FunctionSpaceCarrier S) :=
      { inner := fun f g ↦ ⟪eLin f, eLin g⟫_ℝ
        conj_inner_symm := fun f g ↦ by simpa using real_inner_comm (eLin f) (eLin g)
        re_inner_nonneg := fun f ↦ by simp
        add_left := fun f g h ↦ by simp [map_add, inner_add_left]
        smul_left := fun f g r ↦ by simp [map_smul, real_inner_smul_left]
        definite := fun f hf ↦ eLin.injective (by
          rw [map_zero]
          exact inner_self_eq_zero.mp hf) }
    let ngrp : NormedAddCommGroup (FunctionSpaceCarrier S) := core.toNormedAddCommGroup
    have hnorm : ∀ f : FunctionSpaceCarrier S, ‖f‖ = ‖eLin f‖ := fun f ↦ by
      change Real.sqrt (⟪eLin f, eLin f⟫_ℝ) = ‖eLin f‖
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    let eIso : FunctionSpaceCarrier S ≃ᵢ MercerRKHS hk :=
      { toEquiv := eLin.toEquiv
        isometry_toFun := isometry_iff_dist_eq.mpr fun f g ↦ by
          change dist (eLin f) (eLin g) = dist f g
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact (hnorm (f - g)).symm }
    have hcomp : CompleteSpace (FunctionSpaceCarrier S) :=
      (eIso.completeSpace_iff).mpr inferInstance
    have hmem : ∀ t : T, kernelSection k t ∈ S := fun t ↦ by
      obtain ⟨kt, hkt, _⟩ := isRKHSWithKernel_mercerRKHS hk t
      exact ⟨kt, hkt⟩
    refine ⟨S, ⟨{
      core := core
      completeSpace := hcomp
      section_mem := hmem
      reproducing := fun t g ↦ by
        obtain ⟨kt, hkt, hrep⟩ := isRKHSWithKernel_mercerRKHS hk t
        have hsym : eLin ⟨kernelSection k t, hmem t⟩ = kt := by
          apply eLinSub.injective
          apply Subtype.ext
          exact (congrArg Subtype.val (eLinSub.apply_symm_apply ⟨kernelSection k t, hmem t⟩)).trans
            hkt.symm
        have hgsym : (L (eLin g)) t = g.val t := by
          have h := congrArg Subtype.val (eLinSub.apply_symm_apply ⟨g.val, g.mem⟩)
          exact congrFun h t
        change ⟪eLin g, eLin ⟨kernelSection k t, hmem t⟩⟫_ℝ = g.val t
        rw [hsym, hrep (eLin g), ← hgsym]
        rfl }⟩⟩
  · intro S₁ S₂ st₁ st₂
    let n₁ : NormedAddCommGroup (FunctionSpaceCarrier S₁) := st₁.core.toNormedAddCommGroup
    let i₁ : InnerProductSpace ℝ (FunctionSpaceCarrier S₁) :=
      InnerProductSpace.ofCore st₁.core.toCore
    have hcomp₁ : CompleteSpace (FunctionSpaceCarrier S₁) := st₁.completeSpace
    let r₁ : RKHS ℝ (FunctionSpaceCarrier S₁) T ℝ := rkhsOfFunctionSpaceStructure st₁
    let n₂ : NormedAddCommGroup (FunctionSpaceCarrier S₂) := st₂.core.toNormedAddCommGroup
    let i₂ : InnerProductSpace ℝ (FunctionSpaceCarrier S₂) :=
      InnerProductSpace.ofCore st₂.core.toCore
    have hcomp₂ : CompleteSpace (FunctionSpaceCarrier S₂) := st₂.completeSpace
    let r₂ : RKHS ℝ (FunctionSpaceCarrier S₂) T ℝ := rkhsOfFunctionSpaceStructure st₂
    have hcoe₁ : ∀ u : FunctionSpaceCarrier S₁, ⇑u = u.val := fun u ↦
      funext fun t ↦ st₁.reproducing t u
    have hcoe₂ : ∀ u : FunctionSpaceCarrier S₂, ⇑u = u.val := fun u ↦
      funext fun t ↦ st₂.reproducing t u
    have hH₁ : IsRKHSWithKernel (FunctionSpaceCarrier S₁) k := fun t ↦
      ⟨⟨kernelSection k t, st₁.section_mem t⟩, hcoe₁ _, fun g ↦
        (st₁.reproducing t g).trans (congrFun (hcoe₁ g) t).symm⟩
    have hH₂ : IsRKHSWithKernel (FunctionSpaceCarrier S₂) k := fun t ↦
      ⟨⟨kernelSection k t, st₂.section_mem t⟩, hcoe₂ _, fun g ↦
        (st₂.reproducing t g).trans (congrFun (hcoe₂ g) t).symm⟩
    obtain ⟨e, he, _⟩ := rkhs_equiv_of_isRKHSWithKernel hH₁ hH₂
    have hS : S₁ = S₂ := by
      ext f
      constructor
      · intro hf₁
        have hf_eq : (e ⟨f, hf₁⟩).val = f :=
          (hcoe₂ (e ⟨f, hf₁⟩)).symm.trans ((he ⟨f, hf₁⟩).trans (hcoe₁ ⟨f, hf₁⟩))
        exact hf_eq ▸ (e ⟨f, hf₁⟩).mem
      · intro hf₂
        have hf_eq : (e.symm ⟨f, hf₂⟩).val = f := by
          have h := he (e.symm ⟨f, hf₂⟩)
          rw [e.apply_symm_apply] at h
          exact (hcoe₁ (e.symm ⟨f, hf₂⟩)).symm.trans (h.symm.trans (hcoe₂ ⟨f, hf₂⟩))
        exact hf_eq ▸ (e.symm ⟨f, hf₂⟩).mem
    refine ⟨hS, fun f g hf₁ hg₁ hf₂ hg₂ ↦ ?_⟩
    have hef : e ⟨f, hf₁⟩ = ⟨f, hf₂⟩ := FunctionSpaceCarrier.ext <|
      (hcoe₂ _).symm.trans ((he _).trans (hcoe₁ _))
    have heg : e ⟨g, hg₁⟩ = ⟨g, hg₂⟩ := FunctionSpaceCarrier.ext <|
      (hcoe₂ _).symm.trans ((he _).trans (hcoe₁ _))
    change ⟪(⟨f, hf₁⟩ : FunctionSpaceCarrier S₁), ⟨g, hg₁⟩⟫_ℝ =
      ⟪(⟨f, hf₂⟩ : FunctionSpaceCarrier S₂), ⟨g, hg₂⟩⟫_ℝ
    rw [← hef, ← heg, e.inner_map_map]

/-! ### Stable and integrable Mercer kernels (`sec_03_Problem.tex`, `def:integrable_kernel`) -/

/-- Discrete-time *stable* Mercer kernel (`sec_03_Problem.tex:34-46`): a discrete-time Mercer
kernel $\mathbb{k}$ such that for every $u \in \ell^\infty(\mathbb{Z}_+)$, each inner series
$\sum_{s \in \mathbb{Z}_+} u_s \mathbb{k}(t, s)$ converges and
$\sum_{t \in \mathbb{Z}_+} \lvert \sum_{s \in \mathbb{Z}_+} u_s \mathbb{k}(t, s) \rvert
< \infty$. -/
def IsDiscStableKernel (k : ℕ → ℕ → ℝ) : Prop :=
  IsDiscMercerKernel k ∧
    ∀ u : lp (fun _ : ℕ ↦ ℝ) ⊤,
      (∀ t : ℕ, Summable (fun s : ℕ ↦ u s * k t s)) ∧
        Summable (fun t : ℕ ↦ |∑' s : ℕ, u s * k t s|)

theorem isDiscStableKernel_def (k : ℕ → ℕ → ℝ) :
    IsDiscStableKernel k =
      (IsDiscMercerKernel k ∧
        ∀ u : lp (fun _ : ℕ ↦ ℝ) ⊤,
          (∀ t : ℕ, Summable (fun s : ℕ ↦ u s * k t s)) ∧
            Summable (fun t : ℕ ↦ |∑' s : ℕ, u s * k t s|)) := by
  rfl

@[simp]
theorem isDiscStableKernel_iff {k : ℕ → ℕ → ℝ} :
    IsDiscStableKernel k ↔
      IsDiscMercerKernel k ∧
        ∀ u : lp (fun _ : ℕ ↦ ℝ) ⊤,
          (∀ t : ℕ, Summable (fun s : ℕ ↦ u s * k t s)) ∧
            Summable (fun t : ℕ ↦ |∑' s : ℕ, u s * k t s|) := by
  rfl

/-- Continuous-time *stable* Mercer kernel (`sec_03_Problem.tex:34-46`): a continuous-time Mercer
kernel $\mathbb{k}$ such that for every $u \in L^\infty(\mathbb{R}_+)$, each inner integral
$\int_{\mathbb{R}_+} u_s \mathbb{k}(t, s)\,\mathrm{d}s$ is integrable and
$\int_{\mathbb{R}_+} \lvert \int_{\mathbb{R}_+} u_s \mathbb{k}(t, s)\,\mathrm{d}s \rvert
\,\mathrm{d}t < \infty$. -/
def IsContStableKernel (k : TimeCont → TimeCont → ℝ) : Prop :=
  IsContMercerKernel k ∧
    ∀ u : Lp ℝ ⊤ timeContMeasure,
      (∀ t : TimeCont, Integrable (fun s : TimeCont ↦ u s * k t s) timeContMeasure) ∧
        Integrable (fun t : TimeCont ↦ |∫ s : TimeCont, u s * k t s ∂timeContMeasure|)
          timeContMeasure

theorem isContStableKernel_def (k : TimeCont → TimeCont → ℝ) :
    IsContStableKernel k =
      (IsContMercerKernel k ∧
        ∀ u : Lp ℝ ⊤ timeContMeasure,
          (∀ t : TimeCont, Integrable (fun s : TimeCont ↦ u s * k t s) timeContMeasure) ∧
            Integrable (fun t : TimeCont ↦ |∫ s : TimeCont, u s * k t s ∂timeContMeasure|)
              timeContMeasure) := by
  rfl

@[simp]
theorem isContStableKernel_iff {k : TimeCont → TimeCont → ℝ} :
    IsContStableKernel k ↔
      IsContMercerKernel k ∧
        ∀ u : Lp ℝ ⊤ timeContMeasure,
          (∀ t : TimeCont, Integrable (fun s : TimeCont ↦ u s * k t s) timeContMeasure) ∧
            Integrable (fun t : TimeCont ↦ |∫ s : TimeCont, u s * k t s ∂timeContMeasure|)
              timeContMeasure := by
  rfl

/-- Discrete-time *integrable* (absolutely summable) Mercer kernel (`def:integrable_kernel`):
a discrete-time Mercer kernel $\mathbb{k}$ with
$\sum_{s \in \mathbb{Z}_+} \sum_{t \in \mathbb{Z}_+} |\mathbb{k}(s, t)| < \infty$. -/
def IsDiscIntegrableKernel (k : ℕ → ℕ → ℝ) : Prop :=
  IsDiscMercerKernel k ∧ Summable (Function.uncurry k)

theorem isDiscIntegrableKernel_def (k : ℕ → ℕ → ℝ) :
    IsDiscIntegrableKernel k = (IsDiscMercerKernel k ∧ Summable (Function.uncurry k)) := by
  rfl

@[simp]
theorem isDiscIntegrableKernel_iff {k : ℕ → ℕ → ℝ} :
    IsDiscIntegrableKernel k ↔ IsDiscMercerKernel k ∧ Summable (Function.uncurry k) := by
  rfl

/-- Iterated-series characterization of `IsDiscIntegrableKernel` matching equation
`eqn:abs_summable`. -/
theorem isDiscIntegrableKernel_iff_iterated (k : ℕ → ℕ → ℝ) :
    IsDiscIntegrableKernel k ↔
      IsDiscMercerKernel k ∧
        (∀ s : ℕ, Summable (fun t : ℕ ↦ |k s t|)) ∧
          Summable (fun s : ℕ ↦ ∑' t : ℕ, |k s t|) := by
  rw [isDiscIntegrableKernel_def, ← summable_abs_iff (f := Function.uncurry k)]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ ⟨fun s ↦ h.comp_injective (Prod.mk_right_injective s),
      ((summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mp h).2⟩,
    fun ⟨hrow, hsum⟩ ↦ (summable_prod_of_nonneg (fun _ ↦ abs_nonneg _)).mpr ⟨hrow, hsum⟩⟩

/-- Continuous-time *integrable* Mercer kernel (`def:integrable_kernel`): a continuous-time Mercer
kernel $\mathbb{k}$ with
$\int_{\mathbb{R}_+} \int_{\mathbb{R}_+} |\mathbb{k}(s, t)|\,\mathrm{d}s\,\mathrm{d}t < \infty$. -/
def IsContIntegrableKernel (k : TimeCont → TimeCont → ℝ) : Prop :=
  IsContMercerKernel k ∧ Integrable (Function.uncurry k) (timeContMeasure.prod timeContMeasure)

theorem isContIntegrableKernel_def (k : TimeCont → TimeCont → ℝ) :
    IsContIntegrableKernel k =
      (IsContMercerKernel k ∧
        Integrable (Function.uncurry k) (timeContMeasure.prod timeContMeasure)) := by
  rfl

@[simp]
theorem isContIntegrableKernel_iff {k : TimeCont → TimeCont → ℝ} :
    IsContIntegrableKernel k ↔
      IsContMercerKernel k ∧
        Integrable (Function.uncurry k) (timeContMeasure.prod timeContMeasure) := by
  rfl

/-- Iterated-lintegral characterization of `IsContIntegrableKernel` (`def:integrable_kernel`). -/
theorem isContIntegrableKernel_iff_lintegral (k : TimeCont → TimeCont → ℝ) :
    IsContIntegrableKernel k ↔
      IsContMercerKernel k ∧
        ∫⁻ t : TimeCont, ∫⁻ s : TimeCont, ENNReal.ofReal |k s t| ∂timeContMeasure
          ∂timeContMeasure < ⊤ := by
  rw [isContIntegrableKernel_def]
  refine and_congr_right fun hk ↦ ?_
  have hmeas : Measurable (Function.uncurry k) := hk.continuous.measurable
  rw [Integrable, and_iff_right hmeas.aestronglyMeasurable, hasFiniteIntegral_iff_norm]
  have hae : AEMeasurable (fun p : TimeCont × TimeCont ↦ ‖Function.uncurry k p‖ₑ)
      (timeContMeasure.prod timeContMeasure) :=
    hmeas.eNorm.aemeasurable
  have hswap : (∫⁻ p : TimeCont × TimeCont, ‖Function.uncurry k p‖ₑ
        ∂(timeContMeasure.prod timeContMeasure)) =
      ∫⁻ t : TimeCont, ∫⁻ s : TimeCont, ENNReal.ofReal |k s t|
        ∂timeContMeasure ∂timeContMeasure := by
    rw [MeasureTheory.lintegral_prod_symm _ hae]
    simp only [Function.uncurry_apply_pair, Real.eNorm_eq_ofReal_abs]
  simp only [Real.norm_eq_abs, ← hswap, Real.eNorm_eq_ofReal_abs]

/-! ### Regularized identification objective, output kernel matrix, and representer formula -/

/-- Discrete-time regularized impulse-response estimation objective
$\mathcal{J}(g) = \sum_{i=1}^{n_{\mathscr{D}}} (\mathrm{L}_{t_i}^u(g) - y_i)^2
+ \lambda \|g\|_{\mathscr{H}_{\mathbb{k}}}^2$
(`eqn:kernel_based_IR_identification`). -/
noncomputable def discIdentObjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ)
    (lam : ℝ) (g : H) : ℝ :=
  (∑ i : Fin nD, (discConvApply u (t i) g - y i) ^ 2) + lam * ‖g‖ ^ 2

@[simp]
theorem discIdentObjective_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H ℕ ℝ] {nD : ℕ} (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ)
    (lam : ℝ) (g : H) :
    discIdentObjective u t y lam g =
      (∑ i : Fin nD, (discConvApply u (t i) g - y i) ^ 2) + lam * ‖g‖ ^ 2 := by
  rfl

/-- Continuous-time regularized impulse-response estimation objective
$\mathcal{J}(g) = \sum_{i=1}^{n_{\mathscr{D}}} (\mathrm{L}_{t_i}^u(g) - y_i)^2
+ \lambda \|g\|_{\mathscr{H}_{\mathbb{k}}}^2$
(`eqn:kernel_based_IR_identification`). -/
noncomputable def contIdentObjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H TimeCont ℝ] {nD : ℕ} (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ)
    (y : Fin nD → ℝ) (lam : ℝ) (g : H) : ℝ :=
  (∑ i : Fin nD, (contConvApply u (t i) g - y i) ^ 2) + lam * ‖g‖ ^ 2

@[simp]
theorem contIdentObjective_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H TimeCont ℝ] {nD : ℕ} (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ)
    (y : Fin nD → ℝ) (lam : ℝ) (g : H) :
    contIdentObjective u t y lam g =
      (∑ i : Fin nD, (contConvApply u (t i) g - y i) ^ 2) + lam * ‖g‖ ^ 2 := by
  rfl

/-- Discrete-time output kernel matrix
$\mathrm{O} \in \mathbb{R}^{n_{\mathscr{D}} \times n_{\mathscr{D}}}$ with entries
$[\mathrm{O}]_{(i, j)} = \sum_{r \in \mathbb{Z}_+} \sum_{s \in \mathbb{Z}_+}
\mathbb{k}(s, r) u_{t_i - s} u_{t_j - r}$
(`sec_03_Problem.tex:60`). -/
noncomputable def discOutputKernelMatrix {nD : ℕ} (k : ℕ → ℕ → ℝ)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) : Matrix (Fin nD) (Fin nD) ℝ :=
  Matrix.of fun i j ↦ ∑' r : ℕ, ∑' s : ℕ, k s r * u (t i - (s : ℤ)) * u (t j - (r : ℤ))

@[simp]
theorem discOutputKernelMatrix_apply {nD : ℕ} (k : ℕ → ℕ → ℝ) (u : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (t : Fin nD → ℤ) (i j : Fin nD) :
    discOutputKernelMatrix k u t i j =
      ∑' r : ℕ, ∑' s : ℕ, k s r * u (t i - (s : ℤ)) * u (t j - (r : ℤ)) := by
  rfl

/-- Continuous-time output kernel matrix
$\mathrm{O} \in \mathbb{R}^{n_{\mathscr{D}} \times n_{\mathscr{D}}}$ with entries
$[\mathrm{O}]_{(i, j)} = \int_{\mathbb{R}_+} \int_{\mathbb{R}_+}
\mathbb{k}(s, r) u_{t_i - s} u_{t_j - r}\,\mathrm{d}s\,\mathrm{d}r$
(`sec_03_Problem.tex:59`). -/
noncomputable def contOutputKernelMatrix {nD : ℕ} (k : TimeCont → TimeCont → ℝ)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) : Matrix (Fin nD) (Fin nD) ℝ :=
  Matrix.of fun i j ↦
    ∫ r : TimeCont, ∫ s : TimeCont,
      k s r * u (t i - s.1) * u (t j - r.1) ∂timeContMeasure ∂timeContMeasure

@[simp]
theorem contOutputKernelMatrix_apply {nD : ℕ} (k : TimeCont → TimeCont → ℝ)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (i j : Fin nD) :
    contOutputKernelMatrix k u t i j =
      ∫ r : TimeCont, ∫ s : TimeCont,
        k s r * u (t i - s.1) * u (t j - r.1) ∂timeContMeasure ∂timeContMeasure := by
  rfl

/-- Discrete-time representer weight vector
$c^\star = (\mathrm{O} + \lambda \mathbb{I}_{n_{\mathscr{D}}})^{-1} y$
(`sec_03_Problem.tex:71`). -/
noncomputable def discRepresenterWeights {nD : ℕ} (k : ℕ → ℕ → ℝ)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ) (lam : ℝ) : Fin nD → ℝ :=
  (discOutputKernelMatrix k u t + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ))⁻¹ *ᵥ y

theorem discRepresenterWeights_def {nD : ℕ} (k : ℕ → ℕ → ℝ)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ) (lam : ℝ) :
    discRepresenterWeights k u t y lam =
      (discOutputKernelMatrix k u t + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ))⁻¹ *ᵥ y := by
  rfl

/-- Continuous-time representer weight vector
$c^\star = (\mathrm{O} + \lambda \mathbb{I}_{n_{\mathscr{D}}})^{-1} y$
(`sec_03_Problem.tex:71`). -/
noncomputable def contRepresenterWeights {nD : ℕ} (k : TimeCont → TimeCont → ℝ)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) (lam : ℝ) :
    Fin nD → ℝ :=
  (contOutputKernelMatrix k u t + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ))⁻¹ *ᵥ y

theorem contRepresenterWeights_def {nD : ℕ} (k : TimeCont → TimeCont → ℝ)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) (lam : ℝ) :
    contRepresenterWeights k u t y lam =
      (contOutputKernelMatrix k u t + lam • (1 : Matrix (Fin nD) (Fin nD) ℝ))⁻¹ *ᵥ y := by
  rfl

/-- Discrete-time representer impulse-response formula
$g^\star_s = \sum_{i=1}^{n_{\mathscr{D}}} c^\star_i \mathrm{L}_{t_i}^u(\mathbb{k}_s)$
(`eqn:solution_KRI`). -/
noncomputable def discRepresenterFun {nD : ℕ} (k : ℕ → ℕ → ℝ)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ) (lam : ℝ) : ℕ → ℝ :=
  fun s ↦ ∑ i : Fin nD, discRepresenterWeights k u t y lam i *
    discConvApply u (t i) (kernelSection k s)

@[simp]
theorem discRepresenterFun_apply {nD : ℕ} (k : ℕ → ℕ → ℝ)
    (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (t : Fin nD → ℤ) (y : Fin nD → ℝ) (lam : ℝ) (s : ℕ) :
    discRepresenterFun k u t y lam s =
      ∑ i : Fin nD, discRepresenterWeights k u t y lam i *
        discConvApply u (t i) (kernelSection k s) := by
  rfl

/-- Continuous-time representer impulse-response formula
$g^\star_s = \sum_{i=1}^{n_{\mathscr{D}}} c^\star_i \mathrm{L}_{t_i}^u(\mathbb{k}_s)$
(`eqn:solution_KRI`). -/
noncomputable def contRepresenterFun {nD : ℕ} (k : TimeCont → TimeCont → ℝ)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) (lam : ℝ) :
    TimeCont → ℝ :=
  fun s ↦ ∑ i : Fin nD, contRepresenterWeights k u t y lam i *
    contConvApply u (t i) (kernelSection k s)

@[simp]
theorem contRepresenterFun_apply {nD : ℕ} (k : TimeCont → TimeCont → ℝ)
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (t : Fin nD → ℝ) (y : Fin nD → ℝ) (lam : ℝ)
    (s : TimeCont) :
    contRepresenterFun k u t y lam s =
      ∑ i : Fin nD, contRepresenterWeights k u t y lam i *
        contConvApply u (t i) (kernelSection k s) := by
  rfl

end Papers.arxiv_2204_08092
