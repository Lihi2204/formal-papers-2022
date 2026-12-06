module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Douglas Wright, "A simple model of
   radiating solitary waves", arXiv:2202.06339, https://arxiv.org/abs/2202.06339. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.MeasureTheory.Integral.Cosh

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A Simple Model of Radiating Solitary Waves: Model Setup and Global Well-Posedness

This module formalizes the mathematical setup, Fourier transform normalization, conserved energy,
Banach-space ODE formulation on `L²(ℝ; ℂ) × ℝ`, and global well-posedness for J. Douglas Wright's
model of radiating solitary waves coupled to a field of high-frequency simple harmonic oscillators.

For a real-valued solitary-wave profile `q ∈ L²(ℝ; ℝ)` and natural frequency `ω : ℝ`, the coupled
system for the complex oscillator field `ψ(t) ∈ L²(ℝ; ℂ)` and real solitary-wave amplitude
`a(t) ∈ ℝ` is:
- `ψ'(t) = i ω ψ(t) + ω a(t) q(· - t)`,
- `a'(t) = -(1 / ω) ∫ ℝ, Re (ψ(x, t)) q(x - t) dx`,
with conserved energy `E(ω, ψ, a) = (1 / 2) a² + (1 / (2 ω²)) ∫ ℝ, ‖ψ(x)‖² dx`.

## Main declarations

- **Paper Fourier normalization**: `Papers.arxiv_2202_06339.paperFourier`,
  `Papers.arxiv_2202_06339.paperFourier_def`, `Papers.arxiv_2202_06339.paperFourierReal`,
  `Papers.arxiv_2202_06339.paperFourierReal_def`, `Papers.arxiv_2202_06339.paperFourier_zero`,
  `Papers.arxiv_2202_06339.paperFourier_const_mul`,
  `Papers.arxiv_2202_06339.paperFourier_eq_fourier`,
  `Papers.arxiv_2202_06339.paperFourierReal_neg`.
- **`L²` embedding and translation helpers**: `Papers.arxiv_2202_06339.toComplexLp`,
  `Papers.arxiv_2202_06339.toComplexLp_def`, `Papers.arxiv_2202_06339.toComplexLp_ae`,
  `Papers.arxiv_2202_06339.norm_toComplexLp`, `Papers.arxiv_2202_06339.toComplexLp_add`,
  `Papers.arxiv_2202_06339.toComplexLp_smul`, `Papers.arxiv_2202_06339.shiftRealLp`,
  `Papers.arxiv_2202_06339.shiftRealLp_def`, `Papers.arxiv_2202_06339.shiftRealLp_ae`,
  `Papers.arxiv_2202_06339.continuous_shiftRealLp`, `Papers.arxiv_2202_06339.norm_shiftRealLp`,
  `Papers.arxiv_2202_06339.shiftRealLp_zero`, `Papers.arxiv_2202_06339.shiftComplexLp`,
  `Papers.arxiv_2202_06339.shiftComplexLp_def`, `Papers.arxiv_2202_06339.shiftComplexLp_ae`,
  `Papers.arxiv_2202_06339.continuous_shiftComplexLp`,
  `Papers.arxiv_2202_06339.norm_shiftComplexLp`,
  `Papers.arxiv_2202_06339.shiftComplexLp_zero`, `Papers.arxiv_2202_06339.shiftRealLp_toLp_ae`,
  `Papers.arxiv_2202_06339.shiftComplexLp_toLp_ae`.
- **Conserved energy and ODE vector field**: `Papers.arxiv_2202_06339.modelEnergy`,
  `Papers.arxiv_2202_06339.modelEnergy_def`, `Papers.arxiv_2202_06339.modelEnergy_eq_norm_sq`,
  `Papers.arxiv_2202_06339.modelEnergy_nonneg`, `Papers.arxiv_2202_06339.waveFieldRHS`,
  `Papers.arxiv_2202_06339.waveFieldRHS_def`, `Papers.arxiv_2202_06339.ampRHS`,
  `Papers.arxiv_2202_06339.ampRHS_def`, `Papers.arxiv_2202_06339.ampRHS_eq_inner`,
  `Papers.arxiv_2202_06339.ampRHS_toLp`, `Papers.arxiv_2202_06339.modelRHS`,
  `Papers.arxiv_2202_06339.modelRHS_def`, `Papers.arxiv_2202_06339.continuous_uncurry_modelRHS`,
  `Papers.arxiv_2202_06339.lipschitz_modelRHS`, `Papers.arxiv_2202_06339.modelRHS_add`,
  `Papers.arxiv_2202_06339.modelRHS_smul`.
- **Global well-posedness and energy conservation**: `Papers.arxiv_2202_06339.IsModelSolution`,
  `Papers.arxiv_2202_06339.isModelSolution_def`, `Papers.arxiv_2202_06339.isModelSolution_iff`,
  `Papers.arxiv_2202_06339.IsModelSolution.hasDerivAt_pair`,
  `Papers.arxiv_2202_06339.modelFlowLp`, `Papers.arxiv_2202_06339.modelFlowLp_def`,
  `Papers.arxiv_2202_06339.modelField`, `Papers.arxiv_2202_06339.modelField_def`,
  `Papers.arxiv_2202_06339.modelAmp`, `Papers.arxiv_2202_06339.modelAmp_def`,
  `Papers.arxiv_2202_06339.isModelSolution_modelField_modelAmp`,
  `Papers.arxiv_2202_06339.eq_modelFlowLp_of_isModelSolution`,
  `Papers.arxiv_2202_06339.existsUnique_modelSolution`,
  `Papers.arxiv_2202_06339.dist_modelFlowLp_le`,
  `Papers.arxiv_2202_06339.continuousOn_compact_modelFlowLp`,
  `Papers.arxiv_2202_06339.modelEnergy_eq_initial_of_isModelSolution`,
  `Papers.arxiv_2202_06339.modelEnergy_modelField_modelAmp`,
  `Papers.arxiv_2202_06339.abs_modelAmp_le_sqrt_two_energy`,
  `Papers.arxiv_2202_06339.sech_modelSolution_witness`.

## Source correspondence

- Specification file: `simplestmodel.tex`:
  - Section 1 (`lines 199–238`), `\eqref{SHO}` (`line 210`), `\eqref{energy}` (`line 215`), and
    Footnote 1 (`line 221`): `paperFourier`, `paperFourierReal`, `modelEnergy`, `waveFieldRHS`.
  - Section 2.1 (`lines 243–285`), `\eqref{a eqn}` (`line 265`), and
    (`lines 269–281`): `ampRHS`, `modelRHS`, `IsModelSolution`, `modelFlowLp`, `modelField`,
    `modelAmp`, `existsUnique_modelSolution`, `continuousOn_compact_modelFlowLp`,
    `modelEnergy_eq_initial_of_isModelSolution`, `modelEnergy_modelField_modelAmp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped FourierTransform InnerProductSpace

namespace Papers.arxiv_2202_06339

/-! ### 1. Paper Fourier Normalization -/

/-- The paper's Fourier transform normalization:
`paperFourier f k = (2π)⁻¹ ∫_ℝ exp (-i k x) f(x) dx`. -/
def paperFourier (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * f x

/-- Defining formula for `Papers.arxiv_2202_06339.paperFourier`. -/
theorem paperFourier_def (f : ℝ → ℂ) (k : ℝ) :
    paperFourier f k =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * f x :=
  rfl

/-- The paper's Fourier transform applied to a real-valued function `f : ℝ → ℝ`. -/
def paperFourierReal (f : ℝ → ℝ) (k : ℝ) : ℂ :=
  paperFourier (fun x ↦ (f x : ℂ)) k

/-- Defining formula for `Papers.arxiv_2202_06339.paperFourierReal`. -/
theorem paperFourierReal_def (f : ℝ → ℝ) (k : ℝ) :
    paperFourierReal f k = paperFourier (fun x ↦ (f x : ℂ)) k :=
  rfl

@[simp]
theorem paperFourier_zero (k : ℝ) : paperFourier 0 k = 0 := by
  rw [paperFourier_def]
  simp

@[simp]
theorem paperFourierReal_zero (k : ℝ) : paperFourierReal 0 k = 0 := by
  rw [paperFourierReal_def, paperFourier_def]
  simp

/-- `paperFourier` commutes with multiplication by a complex constant. -/
theorem paperFourier_const_mul (c : ℂ) (f : ℝ → ℂ) (k : ℝ) :
    paperFourier (fun x ↦ c * f x) k = c * paperFourier f k := by
  rw [paperFourier_def, paperFourier_def]
  have hfun : (fun x : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (c * f x)) =
      fun x : ℝ ↦ c * (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * f x) := by
    ext x; ring
  rw [hfun, integral_const_mul, mul_left_comm]

/-- Relation between the paper's Fourier transform normalization and Mathlib's `𝓕`:
`paperFourier f k = (2π)⁻¹ * 𝓕 f (k / (2π))`. -/
theorem paperFourier_eq_fourier (f : ℝ → ℂ) (k : ℝ) :
    paperFourier f k = (2 * (Real.pi : ℂ))⁻¹ * 𝓕 f (k / (2 * Real.pi)) := by
  rw [paperFourier_def, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hreal : -2 * Real.pi * x * (k / (2 * Real.pi)) = -(k * x) := by
    field_simp
  have harg : (↑(-2 * Real.pi * x * (k / (2 * Real.pi))) : ℂ) * Complex.I =
      -Complex.I * (k : ℂ) * (x : ℂ) := by
    rw [hreal]
    push_cast
    ring
  dsimp only
  rw [smul_eq_mul, harg]

/-- Conjugation symmetry of the paper's Fourier transform on real-valued functions:
`paperFourierReal f (-k) = star (paperFourierReal f k)`. -/
theorem paperFourierReal_neg (f : ℝ → ℝ) (k : ℝ) :
    paperFourierReal f (-k) = star (paperFourierReal f k) := by
  rw [paperFourierReal_def, paperFourierReal_def, paperFourier_def, paperFourier_def]
  change _ = (starRingEnd ℂ) _
  rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  change _ = (starRingEnd ℂ) (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (f x : ℂ))
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, Complex.ofReal_neg]
  ring_nf

/-! ### 2. `L²` Embedding and Translation Helpers -/

/-- Isometric `ℝ`-linear embedding of `L²(ℝ; ℝ)` into `L²(ℝ; ℂ)`. -/
def toComplexLp (q : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) q

/-- Defining formula for `Papers.arxiv_2202_06339.toComplexLp`. -/
theorem toComplexLp_def (q : Lp ℝ 2 (volume : Measure ℝ)) :
    toComplexLp q = Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) q :=
  rfl

/-- Almost-everywhere representative of `toComplexLp q`. -/
theorem toComplexLp_ae (q : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(toComplexLp q) =ᵐ[volume] fun x ↦ (q x : ℂ) := by
  rw [toComplexLp_def]
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) q]
    with x hx
  simpa only [Complex.ofRealCLM_apply] using hx

@[simp]
theorem norm_toComplexLp (q : Lp ℝ 2 (volume : Measure ℝ)) : ‖toComplexLp q‖ = ‖q‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [toComplexLp_ae q] with x hx
  rw [hx, Complex.norm_real]

@[simp]
theorem toComplexLp_zero : toComplexLp (0 : Lp ℝ 2 (volume : Measure ℝ)) = 0 := by
  rw [toComplexLp_def, map_zero]

/-- Additivity of `Papers.arxiv_2202_06339.toComplexLp`. -/
theorem toComplexLp_add (q₁ q₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    toComplexLp (q₁ + q₂) = toComplexLp q₁ + toComplexLp q₂ := by
  rw [toComplexLp_def, toComplexLp_def, toComplexLp_def, map_add]

/-- Real homogeneity of `Papers.arxiv_2202_06339.toComplexLp`. -/
theorem toComplexLp_smul (c : ℝ) (q : Lp ℝ 2 (volume : Measure ℝ)) :
    toComplexLp (c • q) = c • toComplexLp q := by
  rw [toComplexLp_def, toComplexLp_def, map_smul]

/-- Right-shift by `t` on `L²(ℝ; ℝ)`, representing `x ↦ q (x - t)`. -/
def shiftRealLp (q : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  Measure.translateLp (volume : Measure ℝ) 2 (-t) q

/-- Defining formula for `Papers.arxiv_2202_06339.shiftRealLp`. -/
theorem shiftRealLp_def (q : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) :
    shiftRealLp q t = Measure.translateLp (volume : Measure ℝ) 2 (-t) q :=
  rfl

/-- Almost-everywhere representative of `shiftRealLp q t`. -/
theorem shiftRealLp_ae (q : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) :
    ⇑(shiftRealLp q t) =ᵐ[volume] fun x ↦ q (x - t) := by
  rw [shiftRealLp_def]
  filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) (p := 2) (-t) q]
    with x hx
  simpa only [Function.comp_apply, sub_eq_add_neg] using hx

/-- Strong continuity of `t ↦ shiftRealLp q t` in `L²(ℝ; ℝ)`. -/
theorem continuous_shiftRealLp (q : Lp ℝ 2 (volume : Measure ℝ)) :
    Continuous (shiftRealLp q) := by
  have h : shiftRealLp q = fun t : ℝ ↦ Measure.translateLp (volume : Measure ℝ) 2 (-t) q := by
    ext1 t; exact shiftRealLp_def q t
  rw [h]
  exact (Measure.continuous_translateLp (mu := (volume : Measure ℝ)) (p := 2) (by simp) q).comp
    continuous_neg

@[simp]
theorem norm_shiftRealLp (q : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) :
    ‖shiftRealLp q t‖ = ‖q‖ := by
  rw [shiftRealLp_def]
  exact (Measure.translateLp (volume : Measure ℝ) 2 (-t)).norm_map q

@[simp]
theorem shiftRealLp_zero (q : Lp ℝ 2 (volume : Measure ℝ)) : shiftRealLp q 0 = q := by
  rw [shiftRealLp_def, neg_zero, Measure.translateLp_zero]

/-- Right-shift by `t` on `L²(ℝ; ℂ)` applied to a real `L²` profile, representing
`x ↦ (q (x - t) : ℂ)`. -/
def shiftComplexLp (q : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  toComplexLp (shiftRealLp q t)

/-- Defining formula for `Papers.arxiv_2202_06339.shiftComplexLp`. -/
theorem shiftComplexLp_def (q : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) :
    shiftComplexLp q t = toComplexLp (shiftRealLp q t) :=
  rfl

/-- Almost-everywhere representative of `shiftComplexLp q t`. -/
theorem shiftComplexLp_ae (q : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) :
    ⇑(shiftComplexLp q t) =ᵐ[volume] fun x ↦ (q (x - t) : ℂ) := by
  rw [shiftComplexLp_def]
  filter_upwards [toComplexLp_ae (shiftRealLp q t), shiftRealLp_ae q t] with x hx₁ hx₂
  rw [hx₁, hx₂]

/-- Strong continuity of `t ↦ shiftComplexLp q t` in `L²(ℝ; ℂ)`. -/
theorem continuous_shiftComplexLp (q : Lp ℝ 2 (volume : Measure ℝ)) :
    Continuous (shiftComplexLp q) := by
  have h : shiftComplexLp q =
      fun t : ℝ ↦ Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) (shiftRealLp q t) := by
    ext1 t; rw [shiftComplexLp_def, toComplexLp_def]
  rw [h]
  exact (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).continuous.comp
    (continuous_shiftRealLp q)

@[simp]
theorem norm_shiftComplexLp (q : Lp ℝ 2 (volume : Measure ℝ)) (t : ℝ) :
    ‖shiftComplexLp q t‖ = ‖q‖ := by
  rw [shiftComplexLp_def, norm_toComplexLp, norm_shiftRealLp]

@[simp]
theorem shiftComplexLp_zero (q : Lp ℝ 2 (volume : Measure ℝ)) :
    shiftComplexLp q 0 = toComplexLp q := by
  rw [shiftComplexLp_def, shiftRealLp_zero]

private lemma coeFn_shift_toLp_ae {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (t : ℝ) :
    (fun x : ℝ ↦ (hq.toLp q) (x - t)) =ᵐ[volume] fun x : ℝ ↦ q (x - t) := by
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (measurePreserving_add_right (volume : Measure ℝ) (-t)).quasiMeasurePreserving.ae_eq_comp
      hq.coeFn_toLp

/-- Almost-everywhere representative of `shiftRealLp (hq.toLp q) t` using `q (x - t)`. -/
theorem shiftRealLp_toLp_ae {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (t : ℝ) :
    ⇑(shiftRealLp (hq.toLp q) t) =ᵐ[volume] fun x ↦ q (x - t) :=
  (shiftRealLp_ae (hq.toLp q) t).trans (coeFn_shift_toLp_ae hq t)

/-- Almost-everywhere representative of `shiftComplexLp (hq.toLp q) t` using `(q (x - t) : ℂ)`. -/
theorem shiftComplexLp_toLp_ae {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (t : ℝ) :
    ⇑(shiftComplexLp (hq.toLp q) t) =ᵐ[volume] fun x ↦ (q (x - t) : ℂ) := by
  filter_upwards [shiftComplexLp_ae (hq.toLp q) t, coeFn_shift_toLp_ae hq t] with x hx₁ hx₂
  rw [hx₁, hx₂]

/-! ### 3. Conserved Energy and Banach-Space ODE Vector Field -/

/-- Conserved energy functional
`E(ω, ψ, a) = (1 / 2) a² + (1 / (2 ω²)) ∫ ℝ, ‖ψ(x)‖² dx`. -/
def modelEnergy (ω : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) : ℝ :=
  (1 / 2) * a ^ 2 + (1 / (2 * ω ^ 2)) * ∫ x : ℝ, ‖ψ x‖ ^ 2

/-- Defining formula for `Papers.arxiv_2202_06339.modelEnergy`. -/
theorem modelEnergy_def (ω : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) :
    modelEnergy ω ψ a = (1 / 2) * a ^ 2 + (1 / (2 * ω ^ 2)) * ∫ x : ℝ, ‖ψ x‖ ^ 2 :=
  rfl

/-- Expressing `modelEnergy` via the squared `L²` norm `‖ψ‖²`. -/
theorem modelEnergy_eq_norm_sq (ω : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) :
    modelEnergy ω ψ a = (1 / 2) * a ^ 2 + (1 / (2 * ω ^ 2)) * ‖ψ‖ ^ 2 := by
  have hint : ∫ x : ℝ, ‖ψ x‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq ψ, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact (real_inner_self_eq_norm_sq (ψ x)).symm
  rw [modelEnergy_def, hint]

/-- Nonnegativity of `Papers.arxiv_2202_06339.modelEnergy`. -/
theorem modelEnergy_nonneg (ω : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ) :
    0 ≤ modelEnergy ω ψ a := by
  rw [modelEnergy_eq_norm_sq]
  positivity

/-- Oscillator-field component of the coupled Banach-space ODE right-hand side:
`i ω ψ + ω a q(· - t)`. -/
def waveFieldRHS (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t : ℝ)
    (st : Lp ℂ 2 (volume : Measure ℝ) × ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (Complex.I * (ω : ℂ)) • st.1 + ((ω * st.2 : ℝ) : ℂ) • shiftComplexLp q t

/-- Defining formula for `Papers.arxiv_2202_06339.waveFieldRHS`. -/
theorem waveFieldRHS_def (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t : ℝ)
    (st : Lp ℂ 2 (volume : Measure ℝ) × ℝ) :
    waveFieldRHS q ω t st =
      (Complex.I * (ω : ℂ)) • st.1 + ((ω * st.2 : ℝ) : ℂ) • shiftComplexLp q t :=
  rfl

/-- Solitary-wave amplitude component of the coupled Banach-space ODE right-hand side:
`-(1 / ω) ∫ ℝ, Re (ψ(x)) q(x - t) dx`. -/
def ampRHS (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t : ℝ)
    (st : Lp ℂ 2 (volume : Measure ℝ) × ℝ) : ℝ :=
  -(1 / ω) * ∫ x : ℝ, (st.1 x).re * q (x - t)

/-- Defining formula for `Papers.arxiv_2202_06339.ampRHS`. -/
theorem ampRHS_def (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t : ℝ)
    (st : Lp ℂ 2 (volume : Measure ℝ) × ℝ) :
    ampRHS q ω t st = -(1 / ω) * ∫ x : ℝ, (st.1 x).re * q (x - t) :=
  rfl

/-- Inner-product representation of `ampRHS` in `L²(ℝ; ℝ)`. -/
theorem ampRHS_eq_inner (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t : ℝ)
    (st : Lp ℂ 2 (volume : Measure ℝ) × ℝ) :
    ampRHS q ω t st =
      -(1 / ω) * ⟪Complex.reCLM.compLpL 2 (volume : Measure ℝ) st.1, shiftRealLp q t⟫_ℝ := by
  rw [ampRHS_def, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) st.1,
    shiftRealLp_ae q t] with x hx₁ hx₂
  rw [Real.inner_apply, hx₁, hx₂, Complex.reCLM_apply]

/-- For an `L²` function `q : ℝ → ℝ`, `ampRHS (hq.toLp q)` agrees with the pointwise integral
using `q (x - t)`. -/
theorem ampRHS_toLp {q : ℝ → ℝ} (hq : MemLp q 2 (volume : Measure ℝ)) (ω t : ℝ)
    (st : Lp ℂ 2 (volume : Measure ℝ) × ℝ) :
    ampRHS (hq.toLp q) ω t st = -(1 / ω) * ∫ x : ℝ, (st.1 x).re * q (x - t) := by
  rw [ampRHS_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shift_toLp_ae hq t] with x hx
  rw [hx]

/-- Full coupled vector field on `L²(ℝ; ℂ) × ℝ`. -/
def modelRHS (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t : ℝ)
    (st : Lp ℂ 2 (volume : Measure ℝ) × ℝ) : Lp ℂ 2 (volume : Measure ℝ) × ℝ :=
  (waveFieldRHS q ω t st, ampRHS q ω t st)

/-- Defining formula for `Papers.arxiv_2202_06339.modelRHS`. -/
theorem modelRHS_def (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t : ℝ)
    (st : Lp ℂ 2 (volume : Measure ℝ) × ℝ) :
    modelRHS q ω t st = (waveFieldRHS q ω t st, ampRHS q ω t st) :=
  rfl

/-- Joint continuity of `(t, st) ↦ modelRHS q ω t st` on `ℝ × (L²(ℝ; ℂ) × ℝ)`. -/
theorem continuous_uncurry_modelRHS (q : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℝ) :
    Continuous (Function.uncurry (modelRHS q ω)) := by
  have h1 : Continuous fun p : ℝ × (Lp ℂ 2 (volume : Measure ℝ) × ℝ) ↦
      waveFieldRHS q ω p.1 p.2 := by
    simp only [waveFieldRHS_def]
    have hψ : Continuous fun p : ℝ × (Lp ℂ 2 (volume : Measure ℝ) × ℝ) ↦
        (Complex.I * (ω : ℂ)) • p.2.1 :=
      ((continuous_fst (X := Lp ℂ 2 (volume : Measure ℝ)) (Y := ℝ)).comp
        continuous_snd).const_smul (Complex.I * (ω : ℂ))
    have ha : Continuous fun p : ℝ × (Lp ℂ 2 (volume : Measure ℝ) × ℝ) ↦
        ((ω * p.2.2 : ℝ) : ℂ) • shiftComplexLp q p.1 :=
      (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_snd.comp continuous_snd))).smul
        ((continuous_shiftComplexLp q).comp continuous_fst)
    exact hψ.add ha
  have h2 : Continuous fun p : ℝ × (Lp ℂ 2 (volume : Measure ℝ) × ℝ) ↦
      ampRHS q ω p.1 p.2 := by
    have heq : (fun p : ℝ × (Lp ℂ 2 (volume : Measure ℝ) × ℝ) ↦ ampRHS q ω p.1 p.2) =
        fun p ↦ -(1 / ω) *
          ⟪Complex.reCLM.compLpL 2 (volume : Measure ℝ) p.2.1, shiftRealLp q p.1⟫_ℝ := by
      ext1 p; exact ampRHS_eq_inner q ω p.1 p.2
    rw [heq]
    have hre : Continuous fun p : ℝ × (Lp ℂ 2 (volume : Measure ℝ) × ℝ) ↦
        Complex.reCLM.compLpL 2 (volume : Measure ℝ) p.2.1 :=
      (Complex.reCLM.compLpL 2 (volume : Measure ℝ)).continuous.comp
        (continuous_fst.comp continuous_snd)
    have hsh : Continuous fun p : ℝ × (Lp ℂ 2 (volume : Measure ℝ) × ℝ) ↦ shiftRealLp q p.1 :=
      (continuous_shiftRealLp q).comp continuous_fst
    exact continuous_const.mul (hre.inner hsh)
  exact h1.prodMk h2

/-- Additivity of `modelRHS q ω t` in the state variable `(ψ, a)`. -/
theorem modelRHS_add (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t : ℝ)
    (st₁ st₂ : Lp ℂ 2 (volume : Measure ℝ) × ℝ) :
    modelRHS q ω t (st₁ + st₂) = modelRHS q ω t st₁ + modelRHS q ω t st₂ := by
  ext1
  · simp only [Prod.fst_add, modelRHS_def, waveFieldRHS_def, Prod.fst_add, Prod.snd_add]
    push_cast
    simp only [mul_add, add_smul, smul_add]
    abel
  · simp only [Prod.snd_add, modelRHS_def, ampRHS_eq_inner, Prod.fst_add, map_add,
      inner_add_left, mul_add]

private lemma complex_coe_smul_lp (c : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    (c : ℂ) • v = c • v :=
  algebraMap_smul ℂ c v

/-- Real homogeneity of `modelRHS q ω t` in the state variable `(ψ, a)`. -/
theorem modelRHS_smul (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t r : ℝ)
    (st : Lp ℂ 2 (volume : Measure ℝ) × ℝ) :
    modelRHS q ω t (r • st) = r • modelRHS q ω t st := by
  ext1
  · simp only [Prod.smul_fst, modelRHS_def, waveFieldRHS_def, Prod.smul_snd, smul_eq_mul,
      smul_add]
    congr 1
    · exact (smul_comm r (Complex.I * (ω : ℂ)) st.1).symm
    · rw [complex_coe_smul_lp, complex_coe_smul_lp, smul_smul]
      congr 1
      ring
  · simp only [Prod.smul_snd, modelRHS_def, ampRHS_eq_inner, Prod.smul_fst,
      map_smul, real_inner_smul_left, smul_eq_mul]
    ring

@[simp]
theorem modelRHS_zero (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t : ℝ) : modelRHS q ω t 0 = 0 := by
  simpa only [zero_smul] using modelRHS_smul q ω t 0 0

/-- Global Lipschitz bound in `(ψ, a)` for `modelRHS q ω t`, uniform in `t : ℝ`. -/
theorem lipschitz_modelRHS (q : Lp ℝ 2 (volume : Measure ℝ)) (ω t : ℝ)
    (st₁ st₂ : Lp ℂ 2 (volume : Measure ℝ) × ℝ) :
    ‖modelRHS q ω t st₁ - modelRHS q ω t st₂‖ ≤
      max (|ω| * (1 + ‖q‖)) (|1 / ω| * ‖q‖) * ‖st₁ - st₂‖ := by
  have hlin : modelRHS q ω t st₁ - modelRHS q ω t st₂ = modelRHS q ω t (st₁ - st₂) := by
    have h := modelRHS_add q ω t (st₁ - st₂) st₂
    rw [sub_add_cancel] at h
    exact sub_eq_iff_eq_add.mpr h
  rw [hlin, modelRHS_def, Prod.norm_def]
  set d := st₁ - st₂
  have h1 : ‖waveFieldRHS q ω t d‖ ≤ max (|ω| * (1 + ‖q‖)) (|1 / ω| * ‖q‖) * ‖d‖ := by
    rw [waveFieldRHS_def]
    have hc1 : ‖(Complex.I * (ω : ℂ)) • d.1‖ = |ω| * ‖d.1‖ := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hc2 : ‖((ω * d.2 : ℝ) : ℂ) • shiftComplexLp q t‖ = |ω| * |d.2| * ‖q‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_shiftComplexLp]
    calc ‖(Complex.I * (ω : ℂ)) • d.1 + ((ω * d.2 : ℝ) : ℂ) • shiftComplexLp q t‖
        ≤ ‖(Complex.I * (ω : ℂ)) • d.1‖ + ‖((ω * d.2 : ℝ) : ℂ) • shiftComplexLp q t‖ :=
          norm_add_le _ _
      _ = |ω| * ‖d.1‖ + |ω| * |d.2| * ‖q‖ := by rw [hc1, hc2]
      _ ≤ |ω| * ‖d‖ + |ω| * ‖d‖ * ‖q‖ := by
          gcongr
          · exact norm_fst_le d
          · exact norm_snd_le d
      _ = (|ω| * (1 + ‖q‖)) * ‖d‖ := by ring
      _ ≤ max (|ω| * (1 + ‖q‖)) (|1 / ω| * ‖q‖) * ‖d‖ := by
          gcongr; exact le_max_left _ _
  have h2 : ‖ampRHS q ω t d‖ ≤ max (|ω| * (1 + ‖q‖)) (|1 / ω| * ‖q‖) * ‖d‖ := by
    rw [ampRHS_eq_inner, Real.norm_eq_abs, abs_mul, abs_neg]
    have hre : ‖Complex.reCLM.compLpL 2 (volume : Measure ℝ) d.1‖ ≤ ‖d.1‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have hn : ‖Complex.reCLM.compLpL 2 (volume : Measure ℝ)‖ ≤ 1 :=
        (ContinuousLinearMap.norm_compLpL_le _).trans_eq Complex.reCLM_norm
      exact mul_le_of_le_one_left (norm_nonneg _) hn
    calc |1 / ω| * |⟪Complex.reCLM.compLpL 2 (volume : Measure ℝ) d.1, shiftRealLp q t⟫_ℝ|
        ≤ |1 / ω| * (‖Complex.reCLM.compLpL 2 (volume : Measure ℝ) d.1‖ * ‖shiftRealLp q t‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ |1 / ω| * (‖d.1‖ * ‖q‖) := by
          rw [norm_shiftRealLp]; gcongr
      _ ≤ |1 / ω| * (‖d‖ * ‖q‖) := by
          gcongr; exact norm_fst_le d
      _ = (|1 / ω| * ‖q‖) * ‖d‖ := by ring
      _ ≤ max (|ω| * (1 + ‖q‖)) (|1 / ω| * ‖q‖) * ‖d‖ := by
          gcongr; exact le_max_right _ _
  exact max_le h1 h2

/-! ### 4. Global Well-Posedness and Energy Conservation -/

/-- A global `C¹(ℝ; L²(ℝ; ℂ) × ℝ)` solution `(ψ, a)` of the radiating solitary wave system
with real profile `q ∈ L²(ℝ; ℝ)` and frequency `ω : ℝ`. -/
def IsModelSolution (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 (fun t ↦ (ψ t, a t)) ∧
    (∀ t, HasDerivAt ψ (waveFieldRHS (hq.toLp q) ω t (ψ t, a t)) t) ∧
    (∀ t, HasDerivAt a (-(1 / ω) * ∫ x : ℝ, (ψ t x).re * q (x - t)) t)

/-- Defining formula for `Papers.arxiv_2202_06339.IsModelSolution`. -/
theorem isModelSolution_def (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ → ℝ) :
    IsModelSolution q hq ω ψ a =
      (ContDiff ℝ 1 (fun t ↦ (ψ t, a t)) ∧
        (∀ t, HasDerivAt ψ (waveFieldRHS (hq.toLp q) ω t (ψ t, a t)) t) ∧
        (∀ t, HasDerivAt a (-(1 / ω) * ∫ x : ℝ, (ψ t x).re * q (x - t)) t)) :=
  rfl

@[simp, grind =]
theorem isModelSolution_iff (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)) (a : ℝ → ℝ) :
    IsModelSolution q hq ω ψ a ↔
      ContDiff ℝ 1 (fun t ↦ (ψ t, a t)) ∧
        (∀ t, HasDerivAt ψ (waveFieldRHS (hq.toLp q) ω t (ψ t, a t)) t) ∧
        (∀ t, HasDerivAt a (-(1 / ω) * ∫ x : ℝ, (ψ t x).re * q (x - t)) t) :=
  Iff.rfl

/-- Any solution `(ψ, a)` satisfying `IsModelSolution` solves the product Banach-space ODE
`(ψ, a)'(t) = modelRHS (hq.toLp q) ω t (ψ t, a t)`. -/
theorem IsModelSolution.hasDerivAt_pair {q : ℝ → ℝ} {hq : MemLp q 2 (volume : Measure ℝ)}
    {ω : ℝ} {ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)} {a : ℝ → ℝ}
    (hsol : IsModelSolution q hq ω ψ a) (t : ℝ) :
    HasDerivAt (fun s ↦ (ψ s, a s)) (modelRHS (hq.toLp q) ω t (ψ t, a t)) t := by
  rcases (isModelSolution_iff q hq ω ψ a).mp hsol with ⟨_, hψ, ha⟩
  have hamp : -(1 / ω) * ∫ x : ℝ, (ψ t x).re * q (x - t) =
      ampRHS (hq.toLp q) ω t (ψ t, a t) := (ampRHS_toLp hq ω t (ψ t, a t)).symm
  rw [modelRHS_def, ← hamp]
  exact (hψ t).prodMk (ha t)

/-- Canonical global solution flow on `L²(ℝ; ℂ) × ℝ` starting at time `0` from `ic`. -/
def modelFlowLp (q : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℝ)
    (ic : Lp ℂ 2 (volume : Measure ℝ) × ℝ) (t : ℝ) : Lp ℂ 2 (volume : Measure ℝ) × ℝ :=
  ODE.nonautFlowGlobal (modelRHS q ω) 0 ic t

/-- Defining formula for `Papers.arxiv_2202_06339.modelFlowLp`. -/
theorem modelFlowLp_def (q : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℝ)
    (ic : Lp ℂ 2 (volume : Measure ℝ) × ℝ) (t : ℝ) :
    modelFlowLp q ω ic t = ODE.nonautFlowGlobal (modelRHS q ω) 0 ic t :=
  rfl

@[simp, grind =]
theorem modelFlowLp_zero (q : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℝ)
    (ic : Lp ℂ 2 (volume : Measure ℝ) × ℝ) :
    modelFlowLp q ω ic 0 = ic := by
  rw [modelFlowLp_def]
  exact ODE.nonautFlowGlobal_init (modelRHS q ω) 0 ic

/-- Every trajectory of `modelFlowLp` satisfies the coupled ODE on `ℝ`. -/
theorem hasDerivAt_modelFlowLp (q : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℝ)
    (ic : Lp ℂ 2 (volume : Measure ℝ) × ℝ) (t : ℝ) :
    HasDerivAt (modelFlowLp q ω ic) (modelRHS q ω t (modelFlowLp q ω ic t)) t := by
  have hfun : modelFlowLp q ω ic = ODE.nonautFlowGlobal (modelRHS q ω) 0 ic := by
    ext1 s; exact modelFlowLp_def q ω ic s
  rw [hfun, ← modelFlowLp_def]
  exact ODE.hasDerivAt_nonautFlowGlobal (continuous_uncurry_modelRHS q ω)
    (lipschitz_modelRHS q ω) 0 ic t

/-- Every trajectory of `modelFlowLp` is continuous on `ℝ`. -/
theorem continuous_modelFlowLp (q : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℝ)
    (ic : Lp ℂ 2 (volume : Measure ℝ) × ℝ) :
    Continuous (modelFlowLp q ω ic) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_modelFlowLp q ω ic t).continuousAt

/-- Canonical oscillator-field component `ψ(t)` starting from `(hψ₀.toLp ψ₀, a₀)`. -/
def modelField (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (modelFlowLp (hq.toLp q) ω (hψ₀.toLp ψ₀, a₀) t).1

/-- Defining formula for `Papers.arxiv_2202_06339.modelField`. -/
theorem modelField_def (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    modelField q hq ω ψ₀ hψ₀ a₀ t = (modelFlowLp (hq.toLp q) ω (hψ₀.toLp ψ₀, a₀) t).1 :=
  rfl

@[simp, grind =]
theorem modelField_zero (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ : ℝ) :
    modelField q hq ω ψ₀ hψ₀ a₀ 0 = hψ₀.toLp ψ₀ := by
  rw [modelField_def, modelFlowLp_zero]

/-- Canonical solitary-wave amplitude `a(t)` starting from `(hψ₀.toLp ψ₀, a₀)`. -/
def modelAmp (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) : ℝ :=
  (modelFlowLp (hq.toLp q) ω (hψ₀.toLp ψ₀, a₀) t).2

/-- Defining formula for `Papers.arxiv_2202_06339.modelAmp`. -/
theorem modelAmp_def (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    modelAmp q hq ω ψ₀ hψ₀ a₀ t = (modelFlowLp (hq.toLp q) ω (hψ₀.toLp ψ₀, a₀) t).2 :=
  rfl

@[simp, grind =]
theorem modelAmp_zero (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ : ℝ) :
    modelAmp q hq ω ψ₀ hψ₀ a₀ 0 = a₀ := by
  rw [modelAmp_def, modelFlowLp_zero]

/-- The pair `(modelField, modelAmp)` is a global `C¹` solution of the radiating solitary wave
model. -/
theorem isModelSolution_modelField_modelAmp (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    (ω : ℝ) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ : ℝ) :
    IsModelSolution q hq ω (modelField q hq ω ψ₀ hψ₀ a₀) (modelAmp q hq ω ψ₀ hψ₀ a₀) := by
  set ic : Lp ℂ 2 (volume : Measure ℝ) × ℝ := (hψ₀.toLp ψ₀, a₀)
  have hpair : (fun t ↦ (modelField q hq ω ψ₀ hψ₀ a₀ t, modelAmp q hq ω ψ₀ hψ₀ a₀ t)) =
      modelFlowLp (hq.toLp q) ω ic := by
    ext t <;> simp [modelField_def, modelAmp_def, ic]
  have hderiv : ∀ t, HasDerivAt (modelFlowLp (hq.toLp q) ω ic)
      (modelRHS (hq.toLp q) ω t (modelFlowLp (hq.toLp q) ω ic t)) t :=
    hasDerivAt_modelFlowLp (hq.toLp q) ω ic
  have hderiv_cont : Continuous fun t ↦
      modelRHS (hq.toLp q) ω t (modelFlowLp (hq.toLp q) ω ic t) :=
    (continuous_uncurry_modelRHS (hq.toLp q) ω).comp
      (continuous_id.prodMk (continuous_modelFlowLp (hq.toLp q) ω ic))
  have hderiv_eq : deriv (modelFlowLp (hq.toLp q) ω ic) =
      fun t ↦ modelRHS (hq.toLp q) ω t (modelFlowLp (hq.toLp q) ω ic t) :=
    funext fun t ↦ (hderiv t).deriv
  refine (isModelSolution_iff _ _ _ _ _).mpr ⟨?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hpair]
    refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
    rwa [hderiv_eq]
  · have h1 :=
      (ContinuousLinearMap.fst ℝ (Lp ℂ 2 (volume : Measure ℝ)) ℝ).hasFDerivAt.comp_hasDerivAt
        t (hderiv t)
    dsimp only [Function.comp_def, ContinuousLinearMap.coe_fst', ic] at h1
    rw [modelRHS_def] at h1
    dsimp only at h1
    have hw : waveFieldRHS (hq.toLp q) ω t (modelFlowLp (hq.toLp q) ω (hψ₀.toLp ψ₀, a₀) t) =
        waveFieldRHS (hq.toLp q) ω t
          (modelField q hq ω ψ₀ hψ₀ a₀ t, modelAmp q hq ω ψ₀ hψ₀ a₀ t) := by
      simp only [modelField_def, modelAmp_def]
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      modelField_def q hq ω ψ₀ hψ₀ a₀ s)).congr_deriv hw
  · have h2 :=
      (ContinuousLinearMap.snd ℝ (Lp ℂ 2 (volume : Measure ℝ)) ℝ).hasFDerivAt.comp_hasDerivAt
        t (hderiv t)
    dsimp only [Function.comp_def, ContinuousLinearMap.coe_snd', ic] at h2
    rw [modelRHS_def] at h2
    dsimp only at h2
    have hamp :
        ampRHS (hq.toLp q) ω t (modelFlowLp (hq.toLp q) ω (hψ₀.toLp ψ₀, a₀) t) =
          -(1 / ω) * ∫ x : ℝ, (modelField q hq ω ψ₀ hψ₀ a₀ t x).re * q (x - t) := by
      rw [ampRHS_toLp hq, modelField_def]
    exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      modelAmp_def q hq ω ψ₀ hψ₀ a₀ s)).congr_deriv hamp

/-- Any global solution of the radiating solitary wave equations coincides with `modelFlowLp`
started at `(ψ 0, a 0)`. -/
theorem eq_modelFlowLp_of_isModelSolution {q : ℝ → ℝ} {hq : MemLp q 2 (volume : Measure ℝ)}
    {ω : ℝ} {ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)} {a : ℝ → ℝ}
    (hsol : IsModelSolution q hq ω ψ a) (t : ℝ) :
    (ψ t, a t) = modelFlowLp (hq.toLp q) ω (ψ 0, a 0) t := by
  rw [modelFlowLp_def]
  exact ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_uncurry_modelRHS (hq.toLp q) ω)
    (lipschitz_modelRHS (hq.toLp q) ω) rfl hsol.hasDerivAt_pair t

/-- **Global well-posedness**: for any real profile `q ∈ L²(ℝ; ℝ)`, frequency `ω : ℝ`, and
initial state `(ψ₀, a₀) ∈ L²(ℝ; ℂ) × ℝ`, there exists a unique global `C¹(ℝ; L²(ℝ; ℂ) × ℝ)`
solution `(ψ, a)` with `ψ 0 = hψ₀.toLp ψ₀` and `a 0 = a₀`. -/
theorem existsUnique_modelSolution (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ)) (ω : ℝ)
    (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ : ℝ) :
    ∃! sol : (ℝ → Lp ℂ 2 (volume : Measure ℝ)) × (ℝ → ℝ),
      IsModelSolution q hq ω sol.1 sol.2 ∧ sol.1 0 = hψ₀.toLp ψ₀ ∧ sol.2 0 = a₀ := by
  refine ⟨(modelField q hq ω ψ₀ hψ₀ a₀, modelAmp q hq ω ψ₀ hψ₀ a₀),
    ⟨isModelSolution_modelField_modelAmp q hq ω ψ₀ hψ₀ a₀,
      modelField_zero q hq ω ψ₀ hψ₀ a₀, modelAmp_zero q hq ω ψ₀ hψ₀ a₀⟩, ?_⟩
  rintro ⟨ψ, a⟩ ⟨hsol, hψ0, ha0⟩
  dsimp only at hsol hψ0 ha0
  refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
  · have h := congrArg Prod.fst (eq_modelFlowLp_of_isModelSolution hsol t)
    dsimp only at h
    rw [hψ0, ha0] at h
    exact h.trans (modelField_def q hq ω ψ₀ hψ₀ a₀ t).symm
  · have h := congrArg Prod.snd (eq_modelFlowLp_of_isModelSolution hsol t)
    dsimp only at h
    rw [hψ0, ha0] at h
    exact h.trans (modelAmp_def q hq ω ψ₀ hψ₀ a₀ t).symm

/-- Grönwall Lipschitz estimate in the initial data for `modelFlowLp`. -/
theorem dist_modelFlowLp_le (q : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℝ)
    (ic₁ ic₂ : Lp ℂ 2 (volume : Measure ℝ) × ℝ) (t : ℝ) :
    dist (modelFlowLp q ω ic₁ t) (modelFlowLp q ω ic₂ t) ≤
      dist ic₁ ic₂ * Real.exp (max (|ω| * (1 + ‖q‖)) (|1 / ω| * ‖q‖) * |t|) := by
  let a : ℝ := min 0 t
  let b : ℝ := max 0 t
  have ha0 : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hat : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hcont : ContinuousOn (Function.uncurry (modelRHS q ω)) (Icc a b ×ˢ univ) :=
    (continuous_uncurry_modelRHS q ω).continuousOn
  have hlip : ∀ τ ∈ Icc a b, ∀ x y,
      ‖modelRHS q ω τ x - modelRHS q ω τ y‖ ≤
        max (|ω| * (1 + ‖q‖)) (|1 / ω| * ‖q‖) * ‖x - y‖ :=
    fun τ _ x y ↦ lipschitz_modelRHS q ω τ x y
  rw [modelFlowLp_def, modelFlowLp_def,
    ODE.nonautFlowGlobal_eq_nonautFlow ha0 hat hcont hlip ic₁,
    ODE.nonautFlowGlobal_eq_nonautFlow ha0 hat hcont hlip ic₂]
  simpa only [sub_zero] using ODE.dist_nonautFlow_self_le ha0 hat hcont hlip ic₁ ic₂

/-- Continuous dependence on initial data in `C(K, L²(ℝ; ℂ) × ℝ)` for every compact
time set `K : Set ℝ`. -/
theorem continuousOn_compact_modelFlowLp (q : Lp ℝ 2 (volume : Measure ℝ)) (ω : ℝ) {K : Set ℝ}
    (hK : IsCompact K) :
    Continuous fun ic : Lp ℂ 2 (volume : Measure ℝ) × ℝ ↦
      (⟨fun t : K ↦ modelFlowLp q ω ic t,
        (continuous_modelFlowLp q ω ic).comp continuous_subtype_val⟩ :
          C(K, Lp ℂ 2 (volume : Measure ℝ) × ℝ)) := by
  have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set L : ℝ := max (|ω| * (1 + ‖q‖)) (|1 / ω| * ‖q‖)
  have hL : 0 ≤ L := le_trans (by positivity) (le_max_left _ _)
  have hlip : LipschitzWith (Real.exp (L * max R 0)).toNNReal
      (fun ic : Lp ℂ 2 (volume : Measure ℝ) × ℝ ↦
        (⟨fun t : K ↦ modelFlowLp q ω ic t,
          (continuous_modelFlowLp q ω ic).comp continuous_subtype_val⟩ :
            C(K, Lp ℂ 2 (volume : Measure ℝ) × ℝ))) := by
    refine LipschitzWith.of_dist_le_mul fun ic₁ ic₂ ↦ ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    refine (ContinuousMap.dist_le (mul_nonneg (Real.exp_pos _).le dist_nonneg)).2 fun t ↦ ?_
    have htR : |t.1| ≤ max R 0 := by
      have hmem := hR t.2
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      exact hmem.trans (le_max_left _ _)
    calc dist (modelFlowLp q ω ic₁ t.1) (modelFlowLp q ω ic₂ t.1)
        ≤ dist ic₁ ic₂ * Real.exp (L * |t.1|) := dist_modelFlowLp_le q ω ic₁ ic₂ t.1
      _ ≤ dist ic₁ ic₂ * Real.exp (L * max R 0) := by
          gcongr
      _ = Real.exp (L * max R 0) * dist ic₁ ic₂ := mul_comm _ _
  exact hlip.continuous

/-- **Exact conservation of energy** along any global `C¹` solution `(ψ, a)`. -/
theorem modelEnergy_eq_initial_of_isModelSolution {q : ℝ → ℝ}
    {hq : MemLp q 2 (volume : Measure ℝ)} {ω : ℝ} {ψ : ℝ → Lp ℂ 2 (volume : Measure ℝ)}
    {a : ℝ → ℝ} (hsol : IsModelSolution q hq ω ψ a) (t : ℝ) :
    modelEnergy ω (ψ t) (a t) = modelEnergy ω (ψ 0) (a 0) := by
  have heq : (fun s : ℝ ↦ modelEnergy ω (ψ s) (a s)) =
      fun s : ℝ ↦ (1 / 2) * (a s) ^ 2 + (1 / (2 * ω ^ 2)) * ‖ψ s‖ ^ 2 := by
    ext1 s; exact modelEnergy_eq_norm_sq ω (ψ s) (a s)
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ modelEnergy ω (ψ r) (a r)) 0 s := by
    intro s
    rw [heq]
    rcases (isModelSolution_iff q hq ω ψ a).mp hsol with ⟨_, hψ, ha⟩
    have ha2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (a r) ^ 2)
        ((1 / 2 : ℝ) * (2 * (a s) ^ (2 - 1) * (-(1 / ω) * ∫ x : ℝ, (ψ s x).re * q (x - s))))
        s := ((ha s).pow 2).const_mul (1 / 2 : ℝ)
    have hψ2 : HasDerivAt (fun r : ℝ ↦ (1 / (2 * ω ^ 2)) * ‖ψ r‖ ^ 2)
        ((1 / (2 * ω ^ 2)) * (2 * ⟪ψ s, waveFieldRHS (hq.toLp q) ω s (ψ s, a s)⟫_ℝ)) s :=
      (hψ s).norm_sq.const_mul (1 / (2 * ω ^ 2))
    have hinner : ⟪ψ s, waveFieldRHS (hq.toLp q) ω s (ψ s, a s)⟫_ℝ =
        ω * a s * ∫ x : ℝ, (ψ s x).re * q (x - s) := by
      rw [waveFieldRHS_def, inner_add_right]
      have hrot : ⟪ψ s, (Complex.I * (ω : ℂ)) • ψ s⟫_ℝ = 0 := by
        rw [L2.inner_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_smul (Complex.I * (ω : ℂ)) (ψ s)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, Complex.inner]
        have him : ((Complex.I * (ω : ℂ) * ψ s x) * (starRingEnd ℂ) (ψ s x)).re = 0 := by
          rw [mul_assoc (Complex.I * (ω : ℂ)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
            mul_assoc Complex.I, ← Complex.ofReal_mul, Complex.mul_re, Complex.I_re,
            Complex.I_im, zero_mul, zero_sub, Complex.ofReal_im, mul_zero, neg_zero]
        exact him
      have hdrv : ⟪ψ s, ((ω * a s : ℝ) : ℂ) • shiftComplexLp (hq.toLp q) s⟫_ℝ =
          ω * a s * ∫ x : ℝ, (ψ s x).re * q (x - s) := by
        rw [complex_coe_smul_lp, real_inner_smul_right, L2.inner_def]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [shiftComplexLp_ae (hq.toLp q) s, coeFn_shift_toLp_ae hq s] with x hx₁ hx₂
        rw [hx₁, hx₂, Complex.inner]
        simp [Complex.mul_re, mul_comm (q (x - s))]
      rw [hrot, zero_add, hdrv]
    have hzero :
        (1 / 2 : ℝ) * (2 * (a s) ^ (2 - 1) * (-(1 / ω) * ∫ x : ℝ, (ψ s x).re * q (x - s))) +
          (1 / (2 * ω ^ 2)) * (2 * ⟪ψ s, waveFieldRHS (hq.toLp q) ω s (ψ s, a s)⟫_ℝ) = 0 := by
      rw [hinner]
      by_cases hω : ω = 0
      · simp [hω]
      · simp only [Nat.add_one_sub_one, pow_one]
        field_simp
        ring
    exact (ha2.add hψ2).congr_deriv hzero
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Exact conservation of `modelEnergy` along the canonical global solution
`(modelField, modelAmp)`. -/
theorem modelEnergy_modelField_modelAmp (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    (ω : ℝ) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    modelEnergy ω (modelField q hq ω ψ₀ hψ₀ a₀ t) (modelAmp q hq ω ψ₀ hψ₀ a₀ t) =
      modelEnergy ω (hψ₀.toLp ψ₀) a₀ := by
  have h := modelEnergy_eq_initial_of_isModelSolution
    (isModelSolution_modelField_modelAmp q hq ω ψ₀ hψ₀ a₀) t
  rwa [modelField_zero, modelAmp_zero] at h

/-- Uniform-in-time amplitude bound `|a(t)| ≤ √(2 E₀)` from conserved energy. -/
theorem abs_modelAmp_le_sqrt_two_energy (q : ℝ → ℝ) (hq : MemLp q 2 (volume : Measure ℝ))
    (ω : ℝ) (ψ₀ : ℝ → ℂ) (hψ₀ : MemLp ψ₀ 2 (volume : Measure ℝ)) (a₀ t : ℝ) :
    |modelAmp q hq ω ψ₀ hψ₀ a₀ t| ≤ Real.sqrt (2 * modelEnergy ω (hψ₀.toLp ψ₀) a₀) := by
  have he := modelEnergy_modelField_modelAmp q hq ω ψ₀ hψ₀ a₀ t
  have hsq : (modelAmp q hq ω ψ₀ hψ₀ a₀ t) ^ 2 ≤ 2 * modelEnergy ω (hψ₀.toLp ψ₀) a₀ := by
    rw [← he, modelEnergy_eq_norm_sq]
    have hnonneg : 0 ≤ (1 / (2 * ω ^ 2)) * ‖modelField q hq ω ψ₀ hψ₀ a₀ t‖ ^ 2 := by positivity
    linarith
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

/-- Positive global `C¹` solution witness for `q(x) = (cosh x)⁻¹`, `ω = 1`, `ψ₀ = 0`, and
`a₀ = 1`: the canonical solution exists globally, conserves `modelEnergy = 1 / 2`, and satisfies
`|a(t)| ≤ 1` for all `t : ℝ`. -/
theorem sech_modelSolution_witness :
    let q : ℝ → ℝ := fun x ↦ (Real.cosh x)⁻¹
    let ψ := modelField q TauCeti.memLp_inv_cosh 1 0 (MemLp.zero) 1
    let a := modelAmp q TauCeti.memLp_inv_cosh 1 0 (MemLp.zero) 1
    IsModelSolution q TauCeti.memLp_inv_cosh 1 ψ a ∧
      ψ 0 = 0 ∧ a 0 = 1 ∧
      (∀ t : ℝ, modelEnergy 1 (ψ t) (a t) = 1 / 2) ∧
      (∀ t : ℝ, |a t| ≤ 1) := by
  refine ⟨isModelSolution_modelField_modelAmp _ TauCeti.memLp_inv_cosh 1 0 MemLp.zero 1, ?_, ?_,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp [MemLp.toLp_zero]
  · simp
  · rw [modelEnergy_modelField_modelAmp, MemLp.toLp_zero, modelEnergy_eq_norm_sq]
    norm_num
  · have h := abs_modelAmp_le_sqrt_two_energy _ TauCeti.memLp_inv_cosh 1 0 MemLp.zero 1 t
    rw [MemLp.toLp_zero, modelEnergy_eq_norm_sq] at h
    norm_num at h
    exact h

end Papers.arxiv_2202_06339
