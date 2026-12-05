/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208,
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09208.EvolutionOperator

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Operator Conjugation and Kinetic Drift Integral `\eqref{De}`

This module formalizes the Wilson-line operator conjugation in Section II.B of *Gauge-Invariant
Semi-Discrete Wigner Theory* (`arXiv:2208.09208v1`, Phys. Rev. A 106, 052213 (2022)): passing
the full Weyl--Stratonovich phase past the minimal-coupling kinetic operator `\eqref{generic2}`,
canceling the mixed second derivatives and cross-term residuals via box Fubini vanishing and
integration by parts, and obtaining the kinetic drift integral `\eqref{De}` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2208_09208.wilsonLineFullPhase`,
  `Papers.arxiv_2208_09208.dressedRhoCom`: combined momentum-Wilson-line phase and dressed
  center-of-mass density matrix.
* `Papers.arxiv_2208_09208.posFieldResidual`,
  `Papers.arxiv_2208_09208.relFieldResidual`,
  `Papers.arxiv_2208_09208.partialReal_posFieldResidual_eq_partialReal_relFieldResidual`:
  magnetic field residuals from `∇_x Θ` and `∇_s Θ` and their exact cross-derivative cancellation.
* `Papers.arxiv_2208_09208.wilsonLineFullPhase_mul_minCouplingInnerOp`,
  `Papers.arxiv_2208_09208.wilsonLineFullPhase_mul_minCouplingOuterOp`,
  `Papers.arxiv_2208_09208.wilsonLineFullPhase_mul_minCouplingOuter_inner`,
  `Papers.arxiv_2208_09208.wilsonLineFullPhase_mul_minimalCouplingKineticLHS`: pointwise operator
  conjugation identities for `\eqref{generic2}`.
* `Papers.arxiv_2208_09208.integral_centeredBox_partialCoord_eq_zero`,
  `Papers.arxiv_2208_09208.integral_centeredBox_mul_partialCoord_eq_neg`: coherence-box
  Fubini vanishing and integration by parts in relative coordinates.
* `Papers.arxiv_2208_09208.kineticDriftIntegralDe`,
  `Papers.arxiv_2208_09208.kineticIntegral_eq_De`: exact derivation of `\eqref{De}`.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v1`):
* Section II.B (`\eqref{De}`, lines 348–387): `wilsonLineFullPhase`, `dressedRhoCom`,
  `posFieldResidual`, `relFieldResidual`, `kineticDriftIntegralDe`, `kineticIntegral_eq_De`.

## Formalization Notes

None for `\eqref{De}` in this module; see `README.md#formalization-notes`.
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff ENNReal Interval Matrix

namespace Papers.arxiv_2208_09208

section PhaseAndResiduals

/-- Full Weyl--Stratonovich phase factor
`exp (-i s · P_m / ℏ) * exp (-i e / (2 ℏ) s · ∫_{-1}^1 A(x + s τ / 2) dτ)` appearing in
`\eqref{WWSdis}` and `\eqref{De}`. -/
def wilsonLineFullPhase (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (m : Mode3) (x s : Vec3) : ℂ :=
  Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
    wilsonLinePhase ℏ e A x s

theorem wilsonLineFullPhase_def (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (m : Mode3)
    (x s : Vec3) :
    wilsonLineFullPhase ℏ e L A m x s =
      Complex.exp (-Complex.I *
          (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
        wilsonLinePhase ℏ e A x s := by
  rw [wilsonLineFullPhase]

@[simp] theorem norm_wilsonLineFullPhase (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (m : Mode3)
    (x s : Vec3) :
    ‖wilsonLineFullPhase ℏ e L A m x s‖ = 1 := by
  rw [wilsonLineFullPhase_def, norm_mul, norm_wilsonLinePhase, mul_one]
  rw [show -Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ) =
      (((-((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Exponential representation of `wilsonLineFullPhase` in terms of `wilsonLineIntegral`. -/
theorem wilsonLineFullPhase_eq_cexp (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (m : Mode3)
    (x s : Vec3) :
    wilsonLineFullPhase ℏ e L A m x s =
      Complex.exp (-Complex.I *
        (((∑ i : Fin 3, s i * discreteMomentum ℏ L m i) / ℏ +
          (e / ℏ) * wilsonLineIntegral A x s : ℝ) : ℂ)) := by
  rw [wilsonLineFullPhase_def, wilsonLinePhase_eq_cexp_wilsonLineIntegral, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Dressed center-of-mass density matrix `wilsonLineFullPhase ℏ e L A m x s * rhoCom ρ x s`. -/
def dressedRhoCom (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ)
    (m : Mode3) (x s : Vec3) : ℂ :=
  wilsonLineFullPhase ℏ e L A m x s * rhoCom ρ x s

theorem dressedRhoCom_def (ℏ e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ)
    (m : Mode3) (x s : Vec3) :
    dressedRhoCom ℏ e L A ρ m x s = wilsonLineFullPhase ℏ e L A m x s * rhoCom ρ x s := by
  rw [dressedRhoCom]

/-- Bridge expressing `discreteWigner` as the normalized box integral of `dressedRhoCom`. -/
theorem discreteWigner_eq_boxVolume_inv_mul_integral_dressedRhoCom (ℏ e : ℝ) (L : Vec3)
    (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ) (m : Mode3) (x : Vec3) :
    discreteWigner ℏ e L A ρ m x =
      (Fourier.boxVolume L : ℂ)⁻¹ *
        ∫ s in Fourier.centeredBox L, dressedRhoCom ℏ e L A ρ m x s := by
  rw [discreteWigner_def]
  refine congrArg ((Fourier.boxVolume L : ℂ)⁻¹ * ·)
    (setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_)
  rw [dressedRhoCom_def, wilsonLineFullPhase_def, rhoCom_def, mul_assoc]

/-- Magnetic residual `(1 / 2) ∫_{-1}^1 (s × (∇ × A)(x + τ s / 2))_l dτ` arising from
`∂_{x_l} Θ(A; x, s)`. -/
def posFieldResidual (A : Vec3 → Vec3) (x s : Vec3) (l : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l

theorem posFieldResidual_def (A : Vec3 → Vec3) (x s : Vec3) (l : Fin 3) :
    posFieldResidual A x s l =
      (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l := by
  rw [posFieldResidual]

/-- Magnetic residual `(1 / 2) ∫_{-1}^1 (τ / 2) (s × (∇ × A)(x + τ s / 2))_l dτ` arising from
`∂_{s_l} Θ(A; x, s)`. -/
def relFieldResidual (A : Vec3 → Vec3) (x s : Vec3) (l : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, (τ / 2) * (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l

theorem relFieldResidual_def (A : Vec3 → Vec3) (x s : Vec3) (l : Fin 3) :
    relFieldResidual A x s l =
      (1 / 2 : ℝ) *
        ∫ τ in (-1 : ℝ)..1, (τ / 2) * (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l := by
  rw [relFieldResidual]

end PhaseAndResiduals

section SmoothnessAndPartialHelpers

private lemma partialCoord_add {f g : Vec3 → ℂ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialCoord i (fun y ↦ f y + g y) x = partialCoord i f x + partialCoord i g x := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def, fderiv_fun_add hf hg]
  rfl

private lemma partialCoord_sub {f g : Vec3 → ℂ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialCoord i (fun y ↦ f y - g y) x = partialCoord i f x - partialCoord i g x := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def, fderiv_fun_sub hf hg]
  rfl

private lemma partialCoord_const_mul (c : ℂ) {f : Vec3 → ℂ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialCoord i (fun y ↦ c * f y) x = c * partialCoord i f x := by
  rw [partialCoord_def, partialCoord_def, fderiv_const_mul hf]
  simp [smul_eq_mul]

private lemma partialCoord_mul {f g : Vec3 → ℂ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialCoord i (fun y ↦ f y * g y) x =
      partialCoord i f x * g x + f x * partialCoord i g x := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def, fderiv_fun_mul hf hg]
  simp [smul_eq_mul]; ring

private lemma partialCoord_ofReal_mul {r : Vec3 → ℝ} {f : Vec3 → ℂ} {x : Vec3}
    (hr : DifferentiableAt ℝ r x) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialCoord i (fun y ↦ (r y : ℂ) * f y) x =
      (partialReal i r x : ℂ) * f x + (r x : ℂ) * partialCoord i f x := by
  have hrc : HasFDerivAt (fun y ↦ (r y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ r x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hr.hasFDerivAt
  rw [partialCoord_mul hrc.differentiableAt hf i, partialCoord_def, partialReal_def, hrc.fderiv]
  rfl

private lemma partialReal_proj_eq_zero {j l : Fin 3} (hjl : j ≠ l) (s : Vec3) :
    partialReal l (fun u : Vec3 ↦ u j) s = 0 := by
  rw [partialReal_def]
  change fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)) s
    (Pi.single l 1) = 0
  rw [((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    (x := s)).fderiv]
  simp [hjl]

private lemma partialReal_mul_of_ne {j l : Fin 3} (hjl : j ≠ l) {g : Vec3 → ℝ} {s : Vec3}
    (hg : DifferentiableAt ℝ g s) :
    partialReal l (fun u : Vec3 ↦ u j * g u) s = s j * partialReal l g s := by
  rw [partialReal_def, partialReal_def]
  have hp := fderiv_fun_mul (differentiableAt_apply j s) hg
  rw [hp, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have h0 := partialReal_proj_eq_zero hjl s
  rw [partialReal_def] at h0
  rw [h0, mul_zero, add_zero]

private lemma partialReal_comp_scale_add {g : Vec3 → ℝ} {c : ℝ} {x₀ s₀ : Vec3}
    (hg : DifferentiableAt ℝ g (fun j ↦ x₀ j + c * s₀ j)) (i : Fin 3) :
    partialReal i (fun s ↦ g (fun j ↦ x₀ j + c * s j)) s₀ =
      c * partialReal i g (fun j ↦ x₀ j + c * s₀ j) := by
  have hφ : HasFDerivAt (fun s : Vec3 ↦ fun j : Fin 3 ↦ x₀ j + c * s j)
      (c • ContinuousLinearMap.id ℝ Vec3) s₀ := by
    have hsmul : HasFDerivAt (fun s : Vec3 ↦ x₀ + c • s)
        (c • ContinuousLinearMap.id ℝ Vec3) s₀ :=
      ((hasFDerivAt_id s₀).const_smul c).const_add x₀
    simpa [Pi.add_def, Pi.smul_def, smul_eq_mul] using hsmul
  have hc : HasFDerivAt (fun s : Vec3 ↦ g (fun j ↦ x₀ j + c * s j)) _ s₀ :=
    hg.hasFDerivAt.comp s₀ hφ
  rw [partialReal_def, partialReal_def, hc.fderiv]
  simp [smul_eq_mul]

private lemma partialReal_comp_add_vec {g : Vec3 → ℝ} {x₀ v : Vec3}
    (hg : DifferentiableAt ℝ g (fun j ↦ x₀ j + v j)) (i : Fin 3) :
    partialReal i (fun y ↦ g (fun j ↦ y j + v j)) x₀ =
      partialReal i g (fun j ↦ x₀ j + v j) := by
  have hφ : HasFDerivAt (fun y : Vec3 ↦ fun j : Fin 3 ↦ y j + v j)
      (ContinuousLinearMap.id ℝ Vec3) x₀ :=
    (hasFDerivAt_id x₀).add_const v
  have hc : HasFDerivAt (fun y : Vec3 ↦ g (fun j ↦ y j + v j)) _ x₀ :=
    hg.hasFDerivAt.comp x₀ hφ
  rw [partialReal_def, partialReal_def, hc.fderiv]; rfl

private lemma partialReal_intervalIntegral_of_contDiff {f : Vec3 → ℝ → ℝ}
    (hf : ContDiff ℝ 1 f.uncurry) (l : Fin 3) (x₀ : Vec3) :
    partialReal l (fun x ↦ ∫ τ in (-1 : ℝ)..1, f x τ) x₀ =
      ∫ τ in (-1 : ℝ)..1, partialReal l (fun x ↦ f x τ) x₀ := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x₀)
    (u := Set.univ) Filter.univ_mem (a := (-1 : ℝ)) (b := 1) hf.contDiffOn
  rw [partialReal_def, hfd.fderiv, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle]
  have hcont : Continuous (fun τ : ℝ ↦ fderiv ℝ (fun y ↦ f y τ) x₀) := by
    have h1 := hf.contDiffOn.fderiv_left (s := Set.univ) (u := Set.univ) isOpen_univ (n := 0)
    have h2 : Continuous (fun p : Vec3 × ℝ ↦ fderiv ℝ (fun y ↦ f y p.2) p.1) :=
      continuousOn_univ.1 (by simpa [Set.univ_prod_univ] using h1.continuousOn)
    exact h2.comp (continuous_const.prodMk continuous_id)
  have heq : (fun τ : ℝ ↦ partialReal l (fun x ↦ f x τ) x₀) =
      fun τ ↦ fderiv ℝ (fun y ↦ f y τ) x₀ (Pi.single l 1) :=
    funext fun τ ↦ partialReal_def l (fun x ↦ f x τ) x₀
  rw [heq]
  exact ContinuousLinearMap.integral_apply
    (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (Pi.single l 1)

private lemma partialCoord_uncurry_fst {F : Vec3 × Vec3 → ℂ} {x y : Vec3}
    (hF : DifferentiableAt ℝ F (x, y)) (l : Fin 3) :
    partialCoord l (fun z ↦ F (z, y)) x = fderiv ℝ F (x, y) (Pi.single l 1, 0) := by
  rw [partialCoord_def]
  have h : HasFDerivAt (fun z : Vec3 ↦ F (z, y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ Vec3 Vec3)) x :=
    hF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  rw [h.fderiv]; rfl

private lemma partialCoord_uncurry_snd {F : Vec3 × Vec3 → ℂ} {x y : Vec3}
    (hF : DifferentiableAt ℝ F (x, y)) (l : Fin 3) :
    partialCoord l (fun z ↦ F (x, z)) y = fderiv ℝ F (x, y) (0, Pi.single l 1) := by
  rw [partialCoord_def]
  have h : HasFDerivAt (fun z : Vec3 ↦ F (x, z))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inr ℝ Vec3 Vec3)) y :=
    hF.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  rw [h.fderiv]; rfl

private lemma partialCoord_uncurry_comm {F : Vec3 × Vec3 → ℂ} (hF : ContDiff ℝ 2 F)
    (l : Fin 3) (x y : Vec3) :
    partialCoord l (fun z ↦ partialCoord l (fun w ↦ F (z, w)) y) x =
      partialCoord l (fun w ↦ partialCoord l (fun z ↦ F (z, w)) x) y := by
  have hF1 := hF.differentiable two_ne_zero
  have hdF : DifferentiableAt ℝ (fderiv ℝ F) (x, y) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (x, y)
  let e1 : (Vec3 × Vec3 →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ ((0 : Vec3), Pi.single l (1 : ℝ))
  let e2 : (Vec3 × Vec3 →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (Pi.single l (1 : ℝ), (0 : Vec3))
  have h1 : (fun z ↦ partialCoord l (fun w ↦ F (z, w)) y) = fun z ↦ e1 (fderiv ℝ F (z, y)) :=
    funext fun z ↦ partialCoord_uncurry_snd (hF1 (z, y)) l
  have h2 : (fun w ↦ partialCoord l (fun z ↦ F (z, w)) x) = fun w ↦ e2 (fderiv ℝ F (x, w)) :=
    funext fun w ↦ partialCoord_uncurry_fst (hF1 (x, w)) l
  have hin1 : HasFDerivAt (fun z : Vec3 ↦ (z, y)) (ContinuousLinearMap.inl ℝ Vec3 Vec3) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hin2 : HasFDerivAt (fun w : Vec3 ↦ (x, w)) (ContinuousLinearMap.inr ℝ Vec3 Vec3) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hfd1 : HasFDerivAt (fun z ↦ e1 (fderiv ℝ F (z, y))) _ x :=
    (e1.hasFDerivAt (x := fderiv ℝ F (x, y))).comp x (hdF.hasFDerivAt.comp x hin1)
  have hfd2 : HasFDerivAt (fun w ↦ e2 (fderiv ℝ F (x, w))) _ y :=
    (e2.hasFDerivAt (x := fderiv ℝ F (x, y))).comp y (hdF.hasFDerivAt.comp y hin2)
  rw [h1, h2, partialCoord_def, partialCoord_def, hfd1.fderiv, hfd2.fderiv]
  exact hF.contDiffAt.isSymmSndFDerivAt (by simp)
    (Pi.single l (1 : ℝ), (0 : Vec3)) ((0 : Vec3), Pi.single l (1 : ℝ))

private lemma continuous_partialCoord_of_contDiff {F : Vec3 → ℂ} (hF : ContDiff ℝ 1 F)
    (l : Fin 3) :
    Continuous (partialCoord l F) := by
  have heq : partialCoord l F =
      fun y ↦ ContinuousLinearMap.apply ℝ ℂ (Pi.single l (1 : ℝ)) (fderiv ℝ F y) :=
    funext fun y ↦ partialCoord_def l F y
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single l (1 : ℝ))).continuous.comp
    (hF.continuous_fderiv one_ne_zero)

private lemma contDiff_partialReal {n : ℕ∞} {g : Vec3 → ℝ} (hg : ContDiff ℝ (n + 1) g)
    (i : Fin 3) :
    ContDiff ℝ n (partialReal i g) := by
  have heq : partialReal i g =
      fun y ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)) (fderiv ℝ g y) :=
    funext fun y ↦ partialReal_def i g y
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp
    (hg.fderiv_right le_rfl)

private lemma contDiff_curl3D {n : ℕ∞} {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ (n + 1) fun y ↦ A y j) (k : Fin 3) :
    ContDiff ℝ n (fun y ↦ curl3D A y k) := by
  fin_cases k
  · simpa [curl3D_apply] using (contDiff_partialReal (hA 2) 1).sub (contDiff_partialReal (hA 1) 2)
  · simpa [curl3D_apply] using (contDiff_partialReal (hA 0) 2).sub (contDiff_partialReal (hA 2) 0)
  · simpa [curl3D_apply] using (contDiff_partialReal (hA 1) 0).sub (contDiff_partialReal (hA 0) 1)

private lemma contDiff_midpointSegment_prod (n : ℕ∞) :
    ContDiff ℝ n (fun p : (Vec3 × Vec3) × ℝ ↦ fun i : Fin 3 ↦ p.1.1 i + p.1.2 i * p.2 / 2) :=
  contDiff_pi.2 fun i ↦
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp (contDiff_fst.comp contDiff_fst)).add
      ((((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp
        (contDiff_snd.comp contDiff_fst)).mul contDiff_snd).div_const 2)

/-- Smoothness of the Wilson-line integral `(x, s) ↦ wilsonLineIntegral A x s` when `A` is `C^n`.
-/
theorem contDiff_wilsonLineIntegral {n : ℕ∞} {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ n fun y ↦ A y j) :
    ContDiff ℝ n (Function.uncurry (wilsonLineIntegral A)) := by
  have hint (j : Fin 3) : ContDiff ℝ n (fun p : Vec3 × Vec3 ↦
      ∫ τ in (-1 : ℝ)..1, A (fun i ↦ p.1 i + p.2 i * τ / 2) j) :=
    ((hA j).comp (contDiff_midpointSegment_prod n)).parametric_intervalIntegral
  have hsum : ContDiff ℝ n (fun p : Vec3 × Vec3 ↦
      ∑ j : Fin 3, p.2 j * ∫ τ in (-1 : ℝ)..1, A (fun i ↦ p.1 i + p.2 i * τ / 2) j) :=
    ContDiff.sum fun j _ ↦
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp contDiff_snd).mul (hint j)
  have hfun : Function.uncurry (wilsonLineIntegral A) = fun p : Vec3 × Vec3 ↦
      (1 / 2 : ℝ) * ∑ j : Fin 3, p.2 j * ∫ τ in (-1 : ℝ)..1, A (fun i ↦ p.1 i + p.2 i * τ / 2) j :=
    funext fun p ↦ wilsonLineIntegral_def A p.1 p.2
  rw [hfun]
  exact (contDiff_const (c := (1 / 2 : ℝ))).mul hsum

/-- Smoothness of `(x, s) ↦ wilsonLinePhase ℏ e A x s` when `A` is `C^n`. -/
theorem contDiff_wilsonLinePhase (ℏ e : ℝ) {n : ℕ∞} {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ n fun y ↦ A y j) :
    ContDiff ℝ n (Function.uncurry (wilsonLinePhase ℏ e A)) := by
  have hfun : Function.uncurry (wilsonLinePhase ℏ e A) = fun p : Vec3 × Vec3 ↦
      Complex.exp ((-Complex.I * ((e / ℏ : ℝ) : ℂ)) *
        ((Function.uncurry (wilsonLineIntegral A) p : ℝ) : ℂ)) :=
    funext fun p ↦ by
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
        wilsonLinePhase_eq_cexp_wilsonLineIntegral]
  rw [hfun]
  exact ((contDiff_const (c := -Complex.I * ((e / ℏ : ℝ) : ℂ))).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_wilsonLineIntegral hA))).cexp

/-- Smoothness of `(x, s) ↦ wilsonLineFullPhase ℏ e L A m x s` when `A` is `C^n`. -/
theorem contDiff_wilsonLineFullPhase (ℏ e : ℝ) (L : Vec3) {n : ℕ∞} {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ n fun y ↦ A y j) (m : Mode3) :
    ContDiff ℝ n (Function.uncurry (wilsonLineFullPhase ℏ e L A m)) := by
  have hexp : ContDiff ℝ n (fun p : Vec3 × Vec3 ↦
      Complex.exp (-Complex.I *
        (((∑ i : Fin 3, p.2 i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ))) := by
    have hr : ContDiff ℝ n (fun p : Vec3 × Vec3 ↦
        (∑ i : Fin 3, p.2 i * discreteMomentum ℏ L m i) / ℏ) :=
      (ContDiff.sum fun i _ ↦
        ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_snd).mul contDiff_const).div_const
        ℏ
    exact ((contDiff_const (c := -Complex.I)).mul (Complex.ofRealCLM.contDiff.comp hr)).cexp
  have hfun : Function.uncurry (wilsonLineFullPhase ℏ e L A m) = fun p : Vec3 × Vec3 ↦
      Complex.exp (-Complex.I *
        (((∑ i : Fin 3, p.2 i * discreteMomentum ℏ L m i) / ℏ : ℝ) : ℂ)) *
        Function.uncurry (wilsonLinePhase ℏ e A) p :=
    funext fun p ↦ wilsonLineFullPhase_def ℏ e L A m p.1 p.2
  rw [hfun]
  exact hexp.mul (contDiff_wilsonLinePhase ℏ e hA)

/-- Smoothness of `(x, s) ↦ rhoCom ρ x s` when `ρ` is `C^n`. -/
theorem contDiff_rhoCom {n : ℕ∞} {ρ : Vec3 → Vec3 → ℂ}
    (hρ : ContDiff ℝ n (Function.uncurry ρ)) :
    ContDiff ℝ n (Function.uncurry (rhoCom ρ)) := by
  have h1 : ContDiff ℝ n (fun p : Vec3 × Vec3 ↦ fun i : Fin 3 ↦ p.1 i + p.2 i / 2) :=
    contDiff_pi.2 fun i ↦
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_fst).add
        (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_snd).div_const 2)
  have h2 : ContDiff ℝ n (fun p : Vec3 × Vec3 ↦ fun i : Fin 3 ↦ p.1 i - p.2 i / 2) :=
    contDiff_pi.2 fun i ↦
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_fst).sub
        (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_snd).div_const 2)
  have hfun : Function.uncurry (rhoCom ρ) =
      fun p : Vec3 × Vec3 ↦ Function.uncurry ρ
        (fun i ↦ p.1 i + p.2 i / 2, fun i ↦ p.1 i - p.2 i / 2) :=
    funext fun p ↦ rhoCom_def ρ p.1 p.2
  rw [hfun]
  exact hρ.comp (h1.prodMk h2)

/-- Smoothness of `(x, s) ↦ dressedRhoCom ℏ e L A ρ m x s` when `A` and `ρ` are `C^n`. -/
theorem contDiff_dressedRhoCom (ℏ e : ℝ) (L : Vec3) {n : ℕ∞} {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ n fun y ↦ A y j) {ρ : Vec3 → Vec3 → ℂ}
    (hρ : ContDiff ℝ n (Function.uncurry ρ)) (m : Mode3) :
    ContDiff ℝ n (Function.uncurry (dressedRhoCom ℏ e L A ρ m)) := by
  have hfun : Function.uncurry (dressedRhoCom ℏ e L A ρ m) = fun p : Vec3 × Vec3 ↦
      Function.uncurry (wilsonLineFullPhase ℏ e L A m) p * Function.uncurry (rhoCom ρ) p :=
    funext fun p ↦ dressedRhoCom_def ℏ e L A ρ m p.1 p.2
  rw [hfun]
  exact (contDiff_wilsonLineFullPhase ℏ e L hA m).mul (contDiff_rhoCom hρ)

private lemma contDiff_cross_curl_prod {n : ℕ∞} {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ (n + 1) fun y ↦ A y j) (l : Fin 3) :
    ContDiff ℝ n (fun p : (Vec3 × Vec3) × ℝ ↦
      (p.1.2 ⨯₃ curl3D A (fun i ↦ p.1.1 i + p.1.2 i * p.2 / 2)) l) := by
  have hB := contDiff_curl3D hA
  let γ : (Vec3 × Vec3) × ℝ → Vec3 := fun p i ↦ p.1.1 i + p.1.2 i * p.2 / 2
  have hγ := contDiff_midpointSegment_prod n
  have hs (k : Fin 3) : ContDiff ℝ n (fun p : (Vec3 × Vec3) × ℝ ↦ p.1.2 k) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).comp (contDiff_snd.comp contDiff_fst)
  have hBk (k : Fin 3) : ContDiff ℝ n (fun p : (Vec3 × Vec3) × ℝ ↦ curl3D A (γ p) k) :=
    (hB k).comp hγ
  fin_cases l
  · simpa [cross_apply, γ] using ((hs 1).mul (hBk 2)).sub ((hs 2).mul (hBk 1))
  · simpa [cross_apply, γ] using ((hs 2).mul (hBk 0)).sub ((hs 0).mul (hBk 2))
  · simpa [cross_apply, γ] using ((hs 0).mul (hBk 1)).sub ((hs 1).mul (hBk 0))

private lemma contDiff_posFieldResidual {n : ℕ∞} {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ (n + 1) fun y ↦ A y j) (l : Fin 3) :
    ContDiff ℝ n (Function.uncurry (fun x s ↦ posFieldResidual A x s l)) := by
  have hfun : Function.uncurry (fun x s ↦ posFieldResidual A x s l) = fun p : Vec3 × Vec3 ↦
      (1 / 2 : ℝ) *
        ∫ τ in (-1 : ℝ)..1, (p.2 ⨯₃ curl3D A (fun i ↦ p.1 i + p.2 i * τ / 2)) l :=
    funext fun p ↦ posFieldResidual_def A p.1 p.2 l
  rw [hfun]
  exact (contDiff_const (c := (1 / 2 : ℝ))).mul
    (contDiff_cross_curl_prod hA l).parametric_intervalIntegral

private lemma contDiff_relFieldResidual {n : ℕ∞} {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ (n + 1) fun y ↦ A y j) (l : Fin 3) :
    ContDiff ℝ n (Function.uncurry (fun x s ↦ relFieldResidual A x s l)) := by
  have hcross : ContDiff ℝ n (fun p : (Vec3 × Vec3) × ℝ ↦
      (p.2 / 2) * (p.1.2 ⨯₃ curl3D A (fun i ↦ p.1.1 i + p.1.2 i * p.2 / 2)) l) :=
    (contDiff_snd.div_const 2).mul (contDiff_cross_curl_prod hA l)
  have hfun : Function.uncurry (fun x s ↦ relFieldResidual A x s l) = fun p : Vec3 × Vec3 ↦
      (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
        (τ / 2) * (p.2 ⨯₃ curl3D A (fun i ↦ p.1 i + p.2 i * τ / 2)) l :=
    funext fun p ↦ relFieldResidual_def A p.1 p.2 l
  rw [hfun]
  exact (contDiff_const (c := (1 / 2 : ℝ))).mul hcross.parametric_intervalIntegral

end SmoothnessAndPartialHelpers

section ResidualCancellation

/-- Exact cross-derivative cancellation between the spatial and relative magnetic residuals:
`∂_{s_l} posFieldResidual A x s l = ∂_{x_l} relFieldResidual A x s l`. -/
theorem partialReal_posFieldResidual_eq_partialReal_relFieldResidual {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ 2 fun y ↦ A y j) (l : Fin 3) (x s : Vec3) :
    partialReal l (fun u ↦ posFieldResidual A x u l) s =
      partialReal l (fun y ↦ relFieldResidual A y s l) x := by
  have hA11 : ∀ j, ContDiff ℝ (1 + 1) fun y ↦ A y j := fun j ↦
    (hA j).of_le (by norm_num)
  have hB : ∀ k, ContDiff ℝ 1 fun y ↦ curl3D A y k := contDiff_curl3D (n := 1) hA11
  have hBdiff : ∀ k, Differentiable ℝ fun y ↦ curl3D A y k :=
    fun k ↦ (hB k).differentiable one_ne_zero
  have hF_rel : ContDiff ℝ 1 (Function.uncurry fun (u : Vec3) (τ : ℝ) ↦
      (u ⨯₃ curl3D A (fun i ↦ x i + u i * τ / 2)) l) := by
    let γ : Vec3 × ℝ → Vec3 := fun p i ↦ x i + p.1 i * p.2 / 2
    have hγ : ContDiff ℝ 1 γ :=
      contDiff_pi.2 fun i ↦ contDiff_const.add
        ((((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_fst).mul
          contDiff_snd).div_const 2)
    have hp (k : Fin 3) : ContDiff ℝ 1 (fun p : Vec3 × ℝ ↦ p.1 k) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).comp contDiff_fst
    have hBk (k : Fin 3) : ContDiff ℝ 1 (fun p : Vec3 × ℝ ↦ curl3D A (γ p) k) :=
      (hB k).comp hγ
    change ContDiff ℝ 1 fun p : Vec3 × ℝ ↦
      (p.1 ⨯₃ curl3D A (fun i ↦ x i + p.1 i * p.2 / 2)) l
    fin_cases l
    · simpa [cross_apply, γ] using ((hp 1).mul (hBk 2)).sub ((hp 2).mul (hBk 1))
    · simpa [cross_apply, γ] using ((hp 2).mul (hBk 0)).sub ((hp 0).mul (hBk 2))
    · simpa [cross_apply, γ] using ((hp 0).mul (hBk 1)).sub ((hp 1).mul (hBk 0))
  have hF_pos : ContDiff ℝ 1 (Function.uncurry fun (y : Vec3) (τ : ℝ) ↦
      (τ / 2) * (s ⨯₃ curl3D A (fun i ↦ y i + s i * τ / 2)) l) := by
    let γ : Vec3 × ℝ → Vec3 := fun p i ↦ p.1 i + s i * p.2 / 2
    have hγ : ContDiff ℝ 1 γ :=
      contDiff_pi.2 fun i ↦
        ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_fst).add
          (((contDiff_const (c := s i)).mul contDiff_snd).div_const 2)
    have hBk (k : Fin 3) : ContDiff ℝ 1 (fun p : Vec3 × ℝ ↦ curl3D A (γ p) k) :=
      (hB k).comp hγ
    change ContDiff ℝ 1 fun p : Vec3 × ℝ ↦
      (p.2 / 2) * (s ⨯₃ curl3D A (fun i ↦ p.1 i + s i * p.2 / 2)) l
    fin_cases l
    · simpa [cross_apply, γ] using
        (contDiff_snd.div_const 2).mul
          (((contDiff_const (c := s 1)).mul (hBk 2)).sub
            ((contDiff_const (c := s 2)).mul (hBk 1)))
    · simpa [cross_apply, γ] using
        (contDiff_snd.div_const 2).mul
          (((contDiff_const (c := s 2)).mul (hBk 0)).sub
            ((contDiff_const (c := s 0)).mul (hBk 2)))
    · simpa [cross_apply, γ] using
        (contDiff_snd.div_const 2).mul
          (((contDiff_const (c := s 0)).mul (hBk 1)).sub
            ((contDiff_const (c := s 1)).mul (hBk 0)))
  have hI_rel : DifferentiableAt ℝ (fun u ↦ ∫ τ in (-1 : ℝ)..1,
      (u ⨯₃ curl3D A (fun i ↦ x i + u i * τ / 2)) l) s :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := s)
      (u := Set.univ) Filter.univ_mem hF_rel.contDiffOn).differentiableAt
  have hI_pos : DifferentiableAt ℝ (fun y ↦ ∫ τ in (-1 : ℝ)..1,
      (τ / 2) * (s ⨯₃ curl3D A (fun i ↦ y i + s i * τ / 2)) l) x :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x)
      (u := Set.univ) Filter.univ_mem hF_pos.contDiffOn).differentiableAt
  have hlhs : partialReal l (fun u ↦ posFieldResidual A x u l) s =
      (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
        partialReal l (fun u ↦ (u ⨯₃ curl3D A (fun i ↦ x i + u i * τ / 2)) l) s := by
    have hfun : (fun u ↦ posFieldResidual A x u l) =
        fun u ↦ (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
          (u ⨯₃ curl3D A (fun i ↦ x i + u i * τ / 2)) l :=
      funext fun u ↦ posFieldResidual_def A x u l
    rw [hfun, partialReal_def, fderiv_const_mul hI_rel, smul_apply, smul_eq_mul, ← partialReal_def]
    congr 1
    exact partialReal_intervalIntegral_of_contDiff hF_rel l s
  have hrhs : partialReal l (fun y ↦ relFieldResidual A y s l) x =
      (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
        partialReal l (fun y ↦ (τ / 2) * (s ⨯₃ curl3D A (fun i ↦ y i + s i * τ / 2)) l) x := by
    have hfun : (fun y ↦ relFieldResidual A y s l) =
        fun y ↦ (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
          (τ / 2) * (s ⨯₃ curl3D A (fun i ↦ y i + s i * τ / 2)) l :=
      funext fun y ↦ relFieldResidual_def A y s l
    rw [hfun, partialReal_def, fderiv_const_mul hI_pos, smul_apply, smul_eq_mul, ← partialReal_def]
    congr 1
    exact partialReal_intervalIntegral_of_contDiff hF_pos l x
  rw [hlhs, hrhs]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hcomp_s (k : Fin 3) :
      DifferentiableAt ℝ (fun u ↦ curl3D A (fun i ↦ x i + u i * τ / 2) k) s :=
    (hBdiff k _).comp s (differentiableAt_pi.2 fun i ↦ by fun_prop)
  have hcomp_x (k : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ curl3D A (fun i ↦ y i + s i * τ / 2) k) x :=
    (hBdiff k _).comp x (differentiableAt_pi.2 fun i ↦ by fun_prop)
  have hds (l' k : Fin 3) :
      partialReal l' (fun u : Vec3 ↦ curl3D A (fun i ↦ x i + u i * τ / 2) k) s =
        (τ / 2) * partialReal l' (fun z ↦ curl3D A z k) (fun i ↦ x i + s i * τ / 2) := by
    have hrew : (fun u : Vec3 ↦ curl3D A (fun i ↦ x i + u i * τ / 2) k) =
        fun u : Vec3 ↦ curl3D A (fun i ↦ x i + (τ / 2) * u i) k := by
      ext u; congr 1; ext i; ring
    rw [hrew, partialReal_comp_scale_add (hBdiff k _)]
    congr 2; ext i; ring
  have hdx (l' k : Fin 3) :
      partialReal l' (fun y : Vec3 ↦ curl3D A (fun i ↦ y i + s i * τ / 2) k) x =
        partialReal l' (fun z ↦ curl3D A z k) (fun i ↦ x i + s i * τ / 2) :=
    partialReal_comp_add_vec (hBdiff k _) l'
  have hsub (l' : Fin 3) {f g : Vec3 → ℝ} {z : Vec3} (hf : DifferentiableAt ℝ f z)
      (hg : DifferentiableAt ℝ g z) :
      partialReal l' (fun u ↦ f u - g u) z = partialReal l' f z - partialReal l' g z := by
    rw [partialReal_def, partialReal_def, partialReal_def, fderiv_fun_sub hf hg]; rfl
  have hcmul (l' : Fin 3) (c : ℝ) {f : Vec3 → ℝ} {z : Vec3} (hf : DifferentiableAt ℝ f z) :
      partialReal l' (fun u ↦ c * f u) z = c * partialReal l' f z := by
    rw [partialReal_def, partialReal_def, fderiv_const_mul hf]; simp [smul_eq_mul]
  have hprod (a b : Fin 3) :
      DifferentiableAt ℝ (fun u ↦ u a * curl3D A (fun i ↦ x i + u i * τ / 2) b) s := by fun_prop
  have hsprod (a b : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ s a * curl3D A (fun i ↦ y i + s i * τ / 2) b) x := by fun_prop
  have hsdiff (a1 b1 a2 b2 : Fin 3) :
      DifferentiableAt ℝ (fun y ↦
        s a1 * curl3D A (fun i ↦ y i + s i * τ / 2) b1 -
          s a2 * curl3D A (fun i ↦ y i + s i * τ / 2) b2) x :=
    (hsprod a1 b1).fun_sub (hsprod a2 b2)
  fin_cases l
  · have hmul1 : partialReal 0 (fun u ↦ u 1 * curl3D A (fun i ↦ x i + u i * τ / 2) 2) s =
        s 1 * partialReal 0 (fun u ↦ curl3D A (fun i ↦ x i + u i * τ / 2) 2) s :=
      partialReal_mul_of_ne (by decide) (hcomp_s 2)
    have hmul2 : partialReal 0 (fun u ↦ u 2 * curl3D A (fun i ↦ x i + u i * τ / 2) 1) s =
        s 2 * partialReal 0 (fun u ↦ curl3D A (fun i ↦ x i + u i * τ / 2) 1) s :=
      partialReal_mul_of_ne (by decide) (hcomp_s 1)
    simp only [cross_apply]
    dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    rw [hsub 0 (hprod 1 2) (hprod 2 1),
      hmul1, hmul2, hds 0 2, hds 0 1,
      hcmul 0 (τ / 2) (hsdiff 1 2 2 1),
      hsub 0 (hsprod 1 2) (hsprod 2 1),
      hcmul 0 (s 1) (hcomp_x 2), hcmul 0 (s 2) (hcomp_x 1), hdx 0 2, hdx 0 1]
    ring
  · have hmul1 : partialReal 1 (fun u ↦ u 2 * curl3D A (fun i ↦ x i + u i * τ / 2) 0) s =
        s 2 * partialReal 1 (fun u ↦ curl3D A (fun i ↦ x i + u i * τ / 2) 0) s :=
      partialReal_mul_of_ne (by decide) (hcomp_s 0)
    have hmul2 : partialReal 1 (fun u ↦ u 0 * curl3D A (fun i ↦ x i + u i * τ / 2) 2) s =
        s 0 * partialReal 1 (fun u ↦ curl3D A (fun i ↦ x i + u i * τ / 2) 2) s :=
      partialReal_mul_of_ne (by decide) (hcomp_s 2)
    simp only [cross_apply]
    dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    rw [hsub 1 (hprod 2 0) (hprod 0 2),
      hmul1, hmul2, hds 1 0, hds 1 2,
      hcmul 1 (τ / 2) (hsdiff 2 0 0 2),
      hsub 1 (hsprod 2 0) (hsprod 0 2),
      hcmul 1 (s 2) (hcomp_x 0), hcmul 1 (s 0) (hcomp_x 2), hdx 1 0, hdx 1 2]
    ring
  · have hmul1 : partialReal 2 (fun u ↦ u 0 * curl3D A (fun i ↦ x i + u i * τ / 2) 1) s =
        s 0 * partialReal 2 (fun u ↦ curl3D A (fun i ↦ x i + u i * τ / 2) 1) s :=
      partialReal_mul_of_ne (by decide) (hcomp_s 1)
    have hmul2 : partialReal 2 (fun u ↦ u 1 * curl3D A (fun i ↦ x i + u i * τ / 2) 0) s =
        s 1 * partialReal 2 (fun u ↦ curl3D A (fun i ↦ x i + u i * τ / 2) 0) s :=
      partialReal_mul_of_ne (by decide) (hcomp_s 0)
    simp only [cross_apply]
    dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    rw [hsub 2 (hprod 0 1) (hprod 1 0),
      hmul1, hmul2, hds 2 1, hds 2 0,
      hcmul 2 (τ / 2) (hsdiff 0 1 1 0),
      hsub 2 (hsprod 0 1) (hsprod 1 0),
      hcmul 2 (s 0) (hcomp_x 1), hcmul 2 (s 1) (hcomp_x 0), hdx 2 1, hdx 2 0]
    ring

end ResidualCancellation

section OperatorConjugation

private lemma partialCoord_wilsonLineFullPhase_rel (ℏ e : ℝ) (L : Vec3)
    {A : Vec3 → Vec3} (hA : ∀ j, ContDiff ℝ 1 fun y ↦ A y j) (l : Fin 3) (M : Mode3)
    (x s : Vec3) :
    partialCoord l (fun u ↦ wilsonLineFullPhase ℏ e L A M x u) s =
      -Complex.I * (((discreteMomentum ℏ L M l +
          e * partialReal l (fun u ↦ wilsonLineIntegral A x u) s) / ℏ : ℝ) : ℂ) *
        wilsonLineFullPhase ℏ e L A M x s := by
  have hθ : DifferentiableAt ℝ (fun u ↦ wilsonLineIntegral A x u) s :=
    ((contDiff_wilsonLineIntegral hA).comp
      ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable one_ne_zero s
  have hlin : DifferentiableAt ℝ (fun u : Vec3 ↦ ∑ i : Fin 3, u i * discreteMomentum ℏ L M i) s :=
    DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_apply i s).mul_const _
  have harg : DifferentiableAt ℝ (fun u : Vec3 ↦
      (∑ i : Fin 3, u i * discreteMomentum ℏ L M i) / ℏ +
        (e / ℏ) * wilsonLineIntegral A x u) s := by fun_prop
  have hfun : (fun u ↦ wilsonLineFullPhase ℏ e L A M x u) = fun u ↦
      Complex.exp (-Complex.I * (((∑ i : Fin 3, u i * discreteMomentum ℏ L M i) / ℏ +
        (e / ℏ) * wilsonLineIntegral A x u : ℝ) : ℂ)) :=
    funext fun u ↦ wilsonLineFullPhase_eq_cexp ℏ e L A M x u
  have hcexp := ((Complex.ofRealCLM.hasFDerivAt.comp s harg.hasFDerivAt).const_mul
    (-Complex.I)).cexp
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at hcexp
  have hlin_d : partialReal l (fun u : Vec3 ↦ ∑ i : Fin 3, u i * discreteMomentum ℏ L M i) s =
      discreteMomentum ℏ L M l := by
    rw [partialReal_def, fderiv_fun_sum fun i _ ↦ (differentiableAt_apply i s).mul_const _,
      sum_apply]
    have hterm (i : Fin 3) :
        fderiv ℝ (fun u : Vec3 ↦ u i * discreteMomentum ℏ L M i) s (Pi.single l 1) =
          if i = l then discreteMomentum ℏ L M i else 0 := by
      rw [fderiv_mul_const (differentiableAt_apply i s), smul_apply, smul_eq_mul]
      have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
        (x := s)).fderiv
      change fderiv ℝ (fun u : Vec3 ↦ u i) s = _ at hp
      rw [hp]
      simp [Pi.single_apply, eq_comm]
    simp_rw [hterm]
    simp
  rw [partialCoord_def, hfun, hcexp.fderiv, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, smul_eq_mul, ← wilsonLineFullPhase_eq_cexp]
  have harg_d : fderiv ℝ (fun u : Vec3 ↦
      (∑ i : Fin 3, u i * discreteMomentum ℏ L M i) / ℏ +
        (e / ℏ) * wilsonLineIntegral A x u) s (Pi.single l 1) =
      (discreteMomentum ℏ L M l + e * partialReal l (fun u ↦ wilsonLineIntegral A x u) s) / ℏ := by
    have hsum_eq : (fun u : Vec3 ↦
        (∑ i : Fin 3, u i * discreteMomentum ℏ L M i) / ℏ +
          (e / ℏ) * wilsonLineIntegral A x u) =
        fun u : Vec3 ↦ ℏ⁻¹ * (∑ i : Fin 3, u i * discreteMomentum ℏ L M i) +
          (e / ℏ) * wilsonLineIntegral A x u :=
      funext fun u ↦ by ring
    rw [hsum_eq, fderiv_fun_add (hlin.const_mul ℏ⁻¹) (hθ.const_mul (e / ℏ)),
      add_apply, fderiv_const_mul hlin, fderiv_const_mul hθ, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ← partialReal_def, ← partialReal_def, hlin_d]
    ring
  rw [harg_d]
  ring

private lemma partialCoord_wilsonLineFullPhase_pos (ℏ e : ℝ) (L : Vec3)
    {A : Vec3 → Vec3} (hA : ∀ j, ContDiff ℝ 1 fun y ↦ A y j) (l : Fin 3) (M : Mode3)
    (x s : Vec3) :
    partialCoord l (fun y ↦ wilsonLineFullPhase ℏ e L A M y s) x =
      -Complex.I *
          (((e * partialReal l (fun y ↦ wilsonLineIntegral A y s) x) / ℏ : ℝ) : ℂ) *
        wilsonLineFullPhase ℏ e L A M x s := by
  have hθ : DifferentiableAt ℝ (fun y ↦ wilsonLineIntegral A y s) x :=
    ((contDiff_wilsonLineIntegral hA).comp
      (contDiff_id.prodMk (contDiff_const (c := s)))).differentiable one_ne_zero x
  have harg : DifferentiableAt ℝ (fun y : Vec3 ↦
      (∑ i : Fin 3, s i * discreteMomentum ℏ L M i) / ℏ +
        (e / ℏ) * wilsonLineIntegral A y s) x := by fun_prop
  have hfun : (fun y ↦ wilsonLineFullPhase ℏ e L A M y s) = fun y ↦
      Complex.exp (-Complex.I * (((∑ i : Fin 3, s i * discreteMomentum ℏ L M i) / ℏ +
        (e / ℏ) * wilsonLineIntegral A y s : ℝ) : ℂ)) :=
    funext fun y ↦ wilsonLineFullPhase_eq_cexp ℏ e L A M y s
  have hcexp := ((Complex.ofRealCLM.hasFDerivAt.comp x harg.hasFDerivAt).const_mul
    (-Complex.I)).cexp
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at hcexp
  have harg_fd : HasFDerivAt (fun y : Vec3 ↦
      (∑ i : Fin 3, s i * discreteMomentum ℏ L M i) / ℏ +
        (e / ℏ) * wilsonLineIntegral A y s)
      ((e / ℏ) • fderiv ℝ (fun y ↦ wilsonLineIntegral A y s) x) x :=
    (hθ.hasFDerivAt.const_mul (e / ℏ)).const_add _
  rw [partialCoord_def, hfun, hcexp.fderiv, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, smul_eq_mul, ← wilsonLineFullPhase_eq_cexp,
    harg_fd.fderiv, smul_apply, smul_eq_mul, ← partialReal_def]
  push_cast
  ring

/-- Pointwise inner-operator conjugation identity:
`Φ * (i ℏ ∂_{s_l} f + (e/2)(A_l(x-s/2) + A_l(x+s/2)) f) =
  i ℏ ∂_{s_l}(Φ f) - (P_{M,l} + e relFieldResidual A x s l) (Φ f)`. -/
theorem wilsonLineFullPhase_mul_minCouplingInnerOp {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) (L : Vec3)
    {A : Vec3 → Vec3} (hA : ∀ j, ContDiff ℝ 1 fun y ↦ A y j) (l : Fin 3)
    {f : Vec3 → Vec3 → ℂ} {M : Mode3} {x s : Vec3}
    (hf : DifferentiableAt ℝ (fun u ↦ f x u) s) :
    wilsonLineFullPhase ℏ e L A M x s * minCouplingInnerOp ℏ e A l f x s =
      Complex.I * (ℏ : ℂ) *
          partialCoord l (fun u ↦ wilsonLineFullPhase ℏ e L A M x u * f x u) s -
        (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l) : ℝ) : ℂ) *
          (wilsonLineFullPhase ℏ e L A M x s * f x s) := by
  have hΦ : DifferentiableAt ℝ (fun u ↦ wilsonLineFullPhase ℏ e L A M x u) s :=
    ((contDiff_wilsonLineFullPhase ℏ e L hA M).comp
      ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable one_ne_zero s
  rw [partialCoord_mul hΦ hf l, partialCoord_wilsonLineFullPhase_rel ℏ e L hA l M x s,
    partialReal_wilsonLineIntegral_rel hA l x s, ← relFieldResidual_def, minCouplingInnerOp_def]
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  push_cast
  field_simp [hℏC]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Pointwise outer-operator conjugation identity:
`Φ * (i ℏ ∂_{x_l} g + e (A_l(x+s/2) - A_l(x-s/2)) g) =
  i ℏ ∂_{x_l}(Φ g) - e posFieldResidual A x s l (Φ g)`. -/
theorem wilsonLineFullPhase_mul_minCouplingOuterOp {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) (L : Vec3)
    {A : Vec3 → Vec3} (hA : ∀ j, ContDiff ℝ 1 fun y ↦ A y j) (l : Fin 3)
    {g : Vec3 → Vec3 → ℂ} {M : Mode3} {x s : Vec3}
    (hg : DifferentiableAt ℝ (fun y ↦ g y s) x) :
    wilsonLineFullPhase ℏ e L A M x s * minCouplingOuterOp ℏ e A l g x s =
      Complex.I * (ℏ : ℂ) *
          partialCoord l (fun y ↦ wilsonLineFullPhase ℏ e L A M y s * g y s) x -
        ((e * posFieldResidual A x s l : ℝ) : ℂ) *
          (wilsonLineFullPhase ℏ e L A M x s * g x s) := by
  have hΦ : DifferentiableAt ℝ (fun y ↦ wilsonLineFullPhase ℏ e L A M y s) x :=
    ((contDiff_wilsonLineFullPhase ℏ e L hA M).comp
      (contDiff_id.prodMk (contDiff_const (c := s)))).differentiable one_ne_zero x
  rw [partialCoord_mul hΦ hg l, partialCoord_wilsonLineFullPhase_pos ℏ e L hA l M x s,
    partialReal_wilsonLineIntegral_pos hA l x s, ← posFieldResidual_def, minCouplingOuterOp_def]
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  push_cast
  field_simp [hℏC, Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma contDiff_minCouplingInnerOp_rhoCom (ℏ e : ℝ) {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ 2 fun y ↦ A y j) (l : Fin 3) {ρ : Vec3 → Vec3 → ℂ}
    (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) :
    ContDiff ℝ 1 (Function.uncurry (minCouplingInnerOp ℏ e A l (rhoCom ρ))) := by
  have hf := contDiff_rhoCom hρ
  have hfd : ContDiff ℝ 1 (fun p : Vec3 × Vec3 ↦
      partialCoord l (fun u ↦ rhoCom ρ p.1 u) p.2) := by
    have h1 := hf.differentiable two_ne_zero
    rw [show (fun p : Vec3 × Vec3 ↦ partialCoord l (fun u ↦ rhoCom ρ p.1 u) p.2) =
        fun p ↦ ContinuousLinearMap.apply ℝ ℂ ((0 : Vec3), Pi.single l (1 : ℝ))
          (fderiv ℝ (Function.uncurry (rhoCom ρ)) p) from
        funext fun p ↦ partialCoord_uncurry_snd (h1 p) l]
    exact (ContinuousLinearMap.apply ℝ ℂ ((0 : Vec3), Pi.single l (1 : ℝ))).contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))
  have hA1 : ContDiff ℝ 1 fun y ↦ A y l := (hA l).of_le (by norm_num)
  have hminus : ContDiff ℝ 1 (fun p : Vec3 × Vec3 ↦ A (fun j ↦ p.1 j - p.2 j / 2) l) :=
    hA1.comp (contDiff_pi.2 fun j ↦
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp contDiff_fst).sub
        (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp contDiff_snd).div_const 2))
  have hplus : ContDiff ℝ 1 (fun p : Vec3 × Vec3 ↦ A (fun j ↦ p.1 j + p.2 j / 2) l) :=
    hA1.comp (contDiff_pi.2 fun j ↦
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp contDiff_fst).add
        (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp contDiff_snd).div_const 2))
  have hcoeff : ContDiff ℝ 1 (fun p : Vec3 × Vec3 ↦
      (((e / 2) * (A (fun j ↦ p.1 j - p.2 j / 2) l +
        A (fun j ↦ p.1 j + p.2 j / 2) l) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := e / 2)).mul (hminus.add hplus))
  have hfun : Function.uncurry (minCouplingInnerOp ℏ e A l (rhoCom ρ)) = fun p : Vec3 × Vec3 ↦
      (Complex.I * (ℏ : ℂ)) * partialCoord l (fun u ↦ rhoCom ρ p.1 u) p.2 +
        (((e / 2) * (A (fun j ↦ p.1 j - p.2 j / 2) l +
          A (fun j ↦ p.1 j + p.2 j / 2) l) : ℝ) : ℂ) * Function.uncurry (rhoCom ρ) p :=
    funext fun p ↦ minCouplingInnerOp_def ℏ e A l (rhoCom ρ) p.1 p.2
  rw [hfun]
  exact ((contDiff_const (c := Complex.I * (ℏ : ℂ))).mul hfd).add
    (hcoeff.mul (hf.of_le (by norm_num)))

/-- Full pointwise operator conjugation identity for each coordinate summand
`wilsonLineFullPhase * minCouplingOuterOp (minCouplingInnerOp (rhoCom ρ))`. -/
theorem wilsonLineFullPhase_mul_minCouplingOuter_inner {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ) (L : Vec3)
    {A : Vec3 → Vec3} (hA : ∀ j, ContDiff ℝ 2 fun y ↦ A y j) (l : Fin 3)
    {ρ : Vec3 → Vec3 → ℂ} (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) (M : Mode3) (x s : Vec3) :
    wilsonLineFullPhase ℏ e L A M x s *
        minCouplingOuterOp ℏ e A l (minCouplingInnerOp ℏ e A l (rhoCom ρ)) x s =
      (Complex.I * (ℏ : ℂ)) ^ 2 *
          partialCoord l (fun y ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s) x -
        Complex.I * (ℏ : ℂ) *
          ((e * partialReal l (fun y ↦ relFieldResidual A y s l) x : ℝ) : ℂ) *
          dressedRhoCom ℏ e L A ρ M x s -
        Complex.I * (ℏ : ℂ) *
          (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
            partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) -
        ((e * posFieldResidual A x s l : ℝ) : ℂ) *
          (Complex.I * (ℏ : ℂ) *
            partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M x u) s) +
        ((e * posFieldResidual A x s l : ℝ) : ℂ) *
          (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
            dressedRhoCom ℏ e L A ρ M x s) := by
  have hA1 : ∀ j, ContDiff ℝ 1 fun y ↦ A y j := fun j ↦ (hA j).of_le (by norm_num)
  have hA11 : ∀ j, ContDiff ℝ (1 + 1) fun y ↦ A y j := fun j ↦ (hA j).of_le (by norm_num)
  have hinner_diff : Differentiable ℝ (fun y ↦ minCouplingInnerOp ℏ e A l (rhoCom ρ) y s) :=
    ((contDiff_minCouplingInnerOp_rhoCom ℏ e hA l hρ).comp
      (contDiff_id.prodMk (contDiff_const (c := s)))).differentiable one_ne_zero
  have hΨ : ContDiff ℝ 2 (Function.uncurry (dressedRhoCom ℏ e L A ρ M)) :=
    contDiff_dressedRhoCom ℏ e L hA hρ M
  have hΨ1 := hΨ.differentiable two_ne_zero
  have hΨ_x : DifferentiableAt ℝ (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x :=
    hΨ1.comp (differentiable_id.prodMk (differentiable_const s)) x
  have hΨ_ds : ContDiff ℝ 1 (fun p : Vec3 × Vec3 ↦
      partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M p.1 u) p.2) := by
    rw [show (fun p : Vec3 × Vec3 ↦
        partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M p.1 u) p.2) =
        fun p ↦ ContinuousLinearMap.apply ℝ ℂ ((0 : Vec3), Pi.single l (1 : ℝ))
          (fderiv ℝ (Function.uncurry (dressedRhoCom ℏ e L A ρ M)) p) from
        funext fun p ↦ partialCoord_uncurry_snd (hΨ1 p) l]
    exact (ContinuousLinearMap.apply ℝ ℂ ((0 : Vec3), Pi.single l (1 : ℝ))).contDiff.comp
      (hΨ.fderiv_right (m := 1) (by norm_num))
  have hds_diff : DifferentiableAt ℝ
      (fun y ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s) x :=
    (hΨ_ds.comp (contDiff_id.prodMk (contDiff_const (c := s)))).differentiable one_ne_zero x
  have hrel_cd : ContDiff ℝ 1 (fun y ↦ relFieldResidual A y s l) :=
    (contDiff_relFieldResidual (n := 1) hA11 l).comp
      (contDiff_id.prodMk (contDiff_const (c := s)))
  have hrel_diff : DifferentiableAt ℝ (fun y ↦ relFieldResidual A y s l) x :=
    hrel_cd.differentiable one_ne_zero x
  have hcoef_diff : DifferentiableAt ℝ
      (fun y ↦ discreteMomentum ℏ L M l + e * relFieldResidual A y s l) x :=
    (differentiableAt_const _).add (hrel_diff.const_mul e)
  have hcoef_deriv : partialReal l
      (fun y ↦ discreteMomentum ℏ L M l + e * relFieldResidual A y s l) x =
      e * partialReal l (fun y ↦ relFieldResidual A y s l) x := by
    have hfd : HasFDerivAt (fun y ↦ discreteMomentum ℏ L M l + e * relFieldResidual A y s l)
        (e • fderiv ℝ (fun y ↦ relFieldResidual A y s l) x) x :=
      (hrel_diff.hasFDerivAt.const_mul e).const_add (discreteMomentum ℏ L M l)
    rw [partialReal_def, partialReal_def, hfd.fderiv]
    simp [smul_eq_mul]
  have hrho_cd := contDiff_rhoCom hρ
  have hrho_diff (y : Vec3) : DifferentiableAt ℝ (fun u ↦ rhoCom ρ y u) s :=
    (hrho_cd.differentiable two_ne_zero).comp
      ((differentiable_const y).prodMk differentiable_id) s
  have hrew : (fun y ↦ wilsonLineFullPhase ℏ e L A M y s *
      minCouplingInnerOp ℏ e A l (rhoCom ρ) y s) =
      fun y ↦ Complex.I * (ℏ : ℂ) *
          partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s -
        (((discreteMomentum ℏ L M l + e * relFieldResidual A y s l) : ℝ) : ℂ) *
          dressedRhoCom ℏ e L A ρ M y s :=
    funext fun y ↦ by
      simpa only [dressedRhoCom_def] using
        wilsonLineFullPhase_mul_minCouplingInnerOp hℏ e L hA1 l (hrho_diff y)
  have h1_diff : DifferentiableAt ℝ (fun y ↦ Complex.I * (ℏ : ℂ) *
      partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s) x :=
    hds_diff.const_mul _
  have h2_diff : DifferentiableAt ℝ (fun y ↦
      (((discreteMomentum ℏ L M l + e * relFieldResidual A y s l : ℝ) : ℂ) *
        dressedRhoCom ℏ e L A ρ M y s)) x := by
    have hof : DifferentiableAt ℝ (fun y ↦
        ((discreteMomentum ℏ L M l + e * relFieldResidual A y s l : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x hcoef_diff
    exact hof.mul hΨ_x
  rw [wilsonLineFullPhase_mul_minCouplingOuterOp hℏ e L hA1 l (hinner_diff x), hrew,
    congrFun hrew x]
  rw [partialCoord_sub h1_diff h2_diff l,
    partialCoord_const_mul _ hds_diff l,
    partialCoord_ofReal_mul hcoef_diff hΨ_x l, hcoef_deriv]
  ring

/-- Pointwise operator conjugation identity for `wilsonLineFullPhase * minimalCouplingKineticLHS`.
-/
theorem wilsonLineFullPhase_mul_minimalCouplingKineticLHS {ℏ m : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (e : ℝ) (L : Vec3) {A : Vec3 → Vec3} (hA : ∀ j, ContDiff ℝ 2 fun y ↦ A y j)
    {ρ : Vec3 → Vec3 → ℂ} (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) (M : Mode3) (x s : Vec3) :
    wilsonLineFullPhase ℏ e L A M x s * minimalCouplingKineticLHS ℏ m e A ρ x s =
      ((m : ℂ) * Complex.I * (ℏ : ℂ))⁻¹ *
        ∑ l : Fin 3,
          ((Complex.I * (ℏ : ℂ)) ^ 2 *
              partialCoord l (fun y ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s)
                x -
            Complex.I * (ℏ : ℂ) *
              ((e * partialReal l (fun y ↦ relFieldResidual A y s l) x : ℝ) : ℂ) *
              dressedRhoCom ℏ e L A ρ M x s -
            Complex.I * (ℏ : ℂ) *
              (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
                partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) -
            ((e * posFieldResidual A x s l : ℝ) : ℂ) *
              (Complex.I * (ℏ : ℂ) *
                partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M x u) s) +
            ((e * posFieldResidual A x s l : ℝ) : ℂ) *
              (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
                dressedRhoCom ℏ e L A ρ M x s)) := by
  rw [minimalCouplingKineticLHS_def, ← mul_assoc, mul_comm (wilsonLineFullPhase ℏ e L A M x s),
    mul_assoc, Finset.mul_sum]
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  have hsum : (∑ l : Fin 3,
      wilsonLineFullPhase ℏ e L A M x s * ((2 : ℂ) *
        minCouplingOuterOp ℏ e A l (minCouplingInnerOp ℏ e A l (rhoCom ρ)) x s)) =
      (2 : ℂ) * ∑ l : Fin 3, wilsonLineFullPhase ℏ e L A M x s *
        minCouplingOuterOp ℏ e A l (minCouplingInnerOp ℏ e A l (rhoCom ρ)) x s := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hcoeff : (2 * (m : ℂ) * Complex.I * (ℏ : ℂ))⁻¹ * (2 : ℂ) =
      ((m : ℂ) * Complex.I * (ℏ : ℂ))⁻¹ := by
    field_simp [hmC, hℏC, Complex.I_ne_zero]
  rw [hsum, ← mul_assoc, hcoeff]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦
    wilsonLineFullPhase_mul_minCouplingOuter_inner hℏ e L hA l hρ M x s

end OperatorConjugation

section BoxIntegrationByParts

private lemma hasDerivAt_insertNth (l : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ l.insertNth r y) (Pi.single (M := fun _ : Fin 3 ↦ ℝ) l (1 : ℝ)) t := by
  have heq : (fun r : ℝ ↦ l.insertNth r y) =
      fun r : ℝ ↦ l.insertNth 0 y + r • Pi.single (M := fun _ : Fin 3 ↦ ℝ) l (1 : ℝ) := by
    ext r i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne i l with rfl | hi
    · simp [Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const
    (Pi.single (M := fun _ : Fin 3 ↦ ℝ) l (1 : ℝ))).const_add (l.insertNth 0 y)

/-- Vanishing of the box integral of a pure relative-coordinate derivative `∂_{s_l} F(s)` when
`F` is `C¹` and vanishes outside `Fourier.centeredBox L`. -/
theorem integral_centeredBox_partialCoord_eq_zero {L : Vec3} (hL : ∀ i, 0 < L i)
    {F : Vec3 → ℂ} (hF : ContDiff ℝ 1 F) (hsupp : ∀ s, s ∉ Fourier.centeredBox L → F s = 0)
    (l : Fin 3) :
    ∫ s in Fourier.centeredBox L, partialCoord l F s = 0 := by
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ Vec3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) l).symm
  have hem : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) l).symm _
  let S₁ : Set ℝ := Set.Ioo (-(L l / 2)) (L l / 2)
  let S₂ : Set (Fin 2 → ℝ) := Fourier.centeredBox (L ∘ l.succAbove)
  have hpre : e ⁻¹' Fourier.centeredBox L = S₁ ×ˢ S₂ := by
    ext p
    simp only [Set.mem_preimage, Fourier.mem_centeredBox, Set.mem_prod, S₁, S₂]
    change (∀ i : Fin 3,
      Fin.insertNth (α := fun _ : Fin 3 ↦ ℝ) l p.1 p.2 i ∈ Set.Ioo (-(L i / 2)) (L i / 2)) ↔ _
    rw [l.forall_iff_succAbove]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hF_cont : Continuous (partialCoord l F) :=
    continuous_partialCoord_of_contDiff hF l
  have hbox_sub : Fourier.centeredBox L ⊆ Set.Icc (fun i ↦ -(L i / 2)) (fun i ↦ L i / 2) :=
    fun s hs ↦ ⟨fun i ↦ (Fourier.mem_centeredBox.1 hs i).1.le,
      fun i ↦ (Fourier.mem_centeredBox.1 hs i).2.le⟩
  have hint_box : IntegrableOn (partialCoord l F) (Fourier.centeredBox L) :=
    (hF_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set hbox_sub
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) ↦ partialCoord l F (e p)) (S₁ ×ˢ S₂) := by
    rw [← hpre]
    exact (hem.integrableOn_comp_preimage e.measurableEmbedding).2 hint_box
  rw [← hem.setIntegral_preimage_emb e.measurableEmbedding (partialCoord l F)
      (Fourier.centeredBox L), hpre]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict S₁ S₂] at hint_prod
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict S₁ S₂, integral_prod_symm _ hint_prod]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
  have hle : -(L l / 2) ≤ L l / 2 := by linarith [hL l]
  change ∫ t in S₁, partialCoord l F (l.insertNth t y) = 0
  dsimp only [S₁]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle]
  have hd : ∀ t ∈ [[-(L l / 2), L l / 2]],
      HasDerivAt (fun r : ℝ ↦ F (l.insertNth r y))
        (partialCoord l F (l.insertNth t y)) t := fun t _ ↦ by
    rw [partialCoord_def]
    exact ((hF.differentiable one_ne_zero (l.insertNth t y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_insertNth l y t))
  have hint_t : IntervalIntegrable (fun t : ℝ ↦ partialCoord l F (l.insertNth t y)) volume
      (-(L l / 2)) (L l / 2) :=
    (hF_cont.comp (continuous_iff_continuousAt.2 fun t ↦
      (hasDerivAt_insertNth l y t).continuousAt)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_t]
  have hnot1 : l.insertNth (L l / 2) y ∉ Fourier.centeredBox L := fun hmem ↦ by
    have hi := (Fourier.mem_centeredBox.1 hmem l).2
    simp at hi
  have hnot2 : l.insertNth (-(L l / 2)) y ∉ Fourier.centeredBox L := fun hmem ↦ by
    have hi := (Fourier.mem_centeredBox.1 hmem l).1
    simp at hi
  rw [hsupp _ hnot1, hsupp _ hnot2, sub_self]

/-- Corollary of `integral_centeredBox_partialCoord_eq_zero` when `tsupport F ⊆ centeredBox L`. -/
theorem integral_centeredBox_partialCoord_eq_zero_of_tsupport {L : Vec3} (hL : ∀ i, 0 < L i)
    {F : Vec3 → ℂ} (hF : ContDiff ℝ 1 F) (htsupp : tsupport F ⊆ Fourier.centeredBox L)
    (l : Fin 3) :
    ∫ s in Fourier.centeredBox L, partialCoord l F s = 0 :=
  integral_centeredBox_partialCoord_eq_zero hL hF
    (fun _ hs ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hs (htsupp h)) l

/-- Coherence-box integration by parts in relative coordinate `s_l`. -/
theorem integral_centeredBox_mul_partialCoord_eq_neg {L : Vec3} (hL : ∀ i, 0 < L i)
    {f g : Vec3 → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsupp : ∀ s, s ∉ Fourier.centeredBox L → g s = 0) (l : Fin 3) :
    ∫ s in Fourier.centeredBox L, f s * partialCoord l g s =
      -∫ s in Fourier.centeredBox L, partialCoord l f s * g s := by
  have hzero := integral_centeredBox_partialCoord_eq_zero hL (hf.mul hg)
    (fun s hs ↦ by simp [hsupp s hs]) l
  have hcongr : (∫ s in Fourier.centeredBox L, partialCoord l (fun u ↦ f u * g u) s) =
      ∫ s in Fourier.centeredBox L, (partialCoord l f s * g s + f s * partialCoord l g s) :=
    setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦
      partialCoord_mul (hf.differentiable one_ne_zero s) (hg.differentiable one_ne_zero s) l
  have hf_cont : Continuous (partialCoord l f) :=
    continuous_partialCoord_of_contDiff hf l
  have hg_cont : Continuous (partialCoord l g) :=
    continuous_partialCoord_of_contDiff hg l
  have hbox_sub : Fourier.centeredBox L ⊆ Set.Icc (fun i ↦ -(L i / 2)) (fun i ↦ L i / 2) :=
    fun s hs ↦ ⟨fun i ↦ (Fourier.mem_centeredBox.1 hs i).1.le,
      fun i ↦ (Fourier.mem_centeredBox.1 hs i).2.le⟩
  have hint1 : IntegrableOn (fun s ↦ partialCoord l f s * g s) (Fourier.centeredBox L) :=
    ((hf_cont.mul hg.continuous).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      hbox_sub
  have hint2 : IntegrableOn (fun s ↦ f s * partialCoord l g s) (Fourier.centeredBox L) :=
    ((hf.continuous.mul hg_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      hbox_sub
  rw [hcongr, integral_add hint1 hint2] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

end BoxIntegrationByParts

section KineticDriftDe

/-- Kinetic drift integral `\eqref{De}` (`main.tex` lines 353–387) obtained after operator
conjugation and box integration by parts:
`{\cal D} = |Q_L|⁻¹ ∫_{Q_L} { -(P_M/m)·∂_x - (e/2m) ∫_{-1}^1 (τ/2) (s × B(x+sτ/2))·∂_x
  + (e/2iℏ) ∫_{-1}^1 (s × B(x+sτ/2))·(P_M/m)
  + (e^2 / 4miℏ) ∫_{-1}^1 ∫_{-1}^1 (τ/2) ((s×B(x+sη/2))·(s×B(x+sτ/2))) } (Φ ρ_com)`. -/
def kineticDriftIntegralDe (ℏ m e : ℝ) (L : Vec3) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ)
    (M : Mode3) (x : Vec3) : ℂ :=
  (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
    (-(∑ l : Fin 3, ((discreteMomentum ℏ L M l / m : ℝ) : ℂ) *
        partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) -
      ((e / (2 * m) : ℝ) : ℂ) * ∑ l : Fin 3,
        ((∫ τ in (-1 : ℝ)..1, (τ / 2) *
          (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l : ℝ) : ℂ) *
          partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x +
      ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ∑ l : Fin 3,
        ((∫ τ in (-1 : ℝ)..1,
          (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l : ℝ) : ℂ) *
          ((discreteMomentum ℏ L M l / m : ℝ) : ℂ) * dressedRhoCom ℏ e L A ρ M x s +
      ((e : ℂ) ^ 2 / (4 * (m : ℂ) * Complex.I * (ℏ : ℂ))) *
        ((∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, (τ / 2) *
          ((s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) ⬝ᵥ
            (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2))) : ℝ) : ℂ) *
          dressedRhoCom ℏ e L A ρ M x s)

theorem kineticDriftIntegralDe_def (ℏ m e : ℝ) (L : Vec3) (A : Vec3 → Vec3)
    (ρ : Vec3 → Vec3 → ℂ) (M : Mode3) (x : Vec3) :
    kineticDriftIntegralDe ℏ m e L A ρ M x =
      (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        (-(∑ l : Fin 3, ((discreteMomentum ℏ L M l / m : ℝ) : ℂ) *
            partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) -
          ((e / (2 * m) : ℝ) : ℂ) * ∑ l : Fin 3,
            ((∫ τ in (-1 : ℝ)..1, (τ / 2) *
              (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l : ℝ) : ℂ) *
              partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x +
          ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ∑ l : Fin 3,
            ((∫ τ in (-1 : ℝ)..1,
              (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l : ℝ) : ℂ) *
              ((discreteMomentum ℏ L M l / m : ℝ) : ℂ) * dressedRhoCom ℏ e L A ρ M x s +
          ((e : ℂ) ^ 2 / (4 * (m : ℂ) * Complex.I * (ℏ : ℂ))) *
            ((∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, (τ / 2) *
              ((s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) ⬝ᵥ
                (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2))) : ℝ) : ℂ) *
              dressedRhoCom ℏ e L A ρ M x s) := by
  rw [kineticDriftIntegralDe]

private lemma doubleIntervalIntegral_dot_cross_eq_sum {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ 2 fun y ↦ A y j) (x s : Vec3) :
    (∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, (τ / 2) *
        ((s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) ⬝ᵥ
          (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)))) =
      ∑ l : Fin 3,
        (∫ η in (-1 : ℝ)..1, (s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) l) *
          (∫ τ in (-1 : ℝ)..1, (τ / 2) * (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l) := by
  have hA11 : ∀ j, ContDiff ℝ (1 + 1) fun y ↦ A y j := fun j ↦ (hA j).of_le (by norm_num)
  have hB : ∀ k, Continuous fun y ↦ curl3D A y k :=
    fun k ↦ (contDiff_curl3D (n := 1) hA11 k).continuous
  have hcont (l : Fin 3) : Continuous fun τ : ℝ ↦
      (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l := by
    let γ : ℝ → Vec3 := fun τ i ↦ x i + s i * τ / 2
    have hγ : Continuous γ := by fun_prop
    fin_cases l
    · have heq : (fun τ : ℝ ↦ (s ⨯₃ curl3D A (γ τ)) 0) =
          fun τ ↦ s 1 * curl3D A (γ τ) 2 - s 2 * curl3D A (γ τ) 1 := by
        ext τ; simp [cross_apply]
      change Continuous fun τ : ℝ ↦ (s ⨯₃ curl3D A (γ τ)) 0
      rw [heq]
      exact (continuous_const.mul ((hB 2).comp hγ)).sub (continuous_const.mul ((hB 1).comp hγ))
    · have heq : (fun τ : ℝ ↦ (s ⨯₃ curl3D A (γ τ)) 1) =
          fun τ ↦ s 2 * curl3D A (γ τ) 0 - s 0 * curl3D A (γ τ) 2 := by
        ext τ; simp [cross_apply]
      change Continuous fun τ : ℝ ↦ (s ⨯₃ curl3D A (γ τ)) 1
      rw [heq]
      exact (continuous_const.mul ((hB 0).comp hγ)).sub (continuous_const.mul ((hB 2).comp hγ))
    · have heq : (fun τ : ℝ ↦ (s ⨯₃ curl3D A (γ τ)) 2) =
          fun τ ↦ s 0 * curl3D A (γ τ) 1 - s 1 * curl3D A (γ τ) 0 := by
        ext τ; simp [cross_apply]
      change Continuous fun τ : ℝ ↦ (s ⨯₃ curl3D A (γ τ)) 2
      rw [heq]
      exact (continuous_const.mul ((hB 1).comp hγ)).sub (continuous_const.mul ((hB 0).comp hγ))
  have hint_l (l : Fin 3) : IntervalIntegrable
      (fun η : ℝ ↦ (s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) l) volume (-1) 1 :=
    (hcont l).intervalIntegrable (-1) 1
  have hint_τ (l : Fin 3) : IntervalIntegrable
      (fun τ : ℝ ↦ (τ / 2) * (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l *
        ∫ η in (-1 : ℝ)..1, (s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) l) volume (-1) 1 :=
    (((continuous_id.div_const 2).mul (hcont l)).mul_const _).intervalIntegrable (-1) 1
  have hinner (τ : ℝ) : (∫ η in (-1 : ℝ)..1, (τ / 2) *
        ((s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) ⬝ᵥ
          (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)))) =
      ∑ l : Fin 3, ((τ / 2) * (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l) *
        ∫ η in (-1 : ℝ)..1, (s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) l := by
    have heq : (fun η : ℝ ↦ (τ / 2) *
          ((s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) ⬝ᵥ
            (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)))) =
        fun η : ℝ ↦ ∑ l : Fin 3, ((τ / 2) * (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l) *
          (s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) l := by
      ext η; rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq]
    simp only [Fin.sum_univ_three]
    rw [intervalIntegral.integral_add
        (((hint_l 0).const_mul _).add ((hint_l 1).const_mul _)) ((hint_l 2).const_mul _),
      intervalIntegral.integral_add ((hint_l 0).const_mul _) ((hint_l 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  simp only [Fin.sum_univ_three]
  rw [intervalIntegral.integral_add ((hint_τ 0).add (hint_τ 1)) (hint_τ 2),
    intervalIntegral.integral_add (hint_τ 0) (hint_τ 1),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  ring

private lemma setIntegral_sum_three {S : Set Vec3} (f : Fin 3 → Vec3 → ℂ)
    (hf : ∀ l, IntegrableOn (f l) S) :
    (∫ s in S, ∑ l : Fin 3, f l s) = ∑ l : Fin 3, ∫ s in S, f l s := by
  simp_rw [Fin.sum_univ_three]
  have hf01 : IntegrableOn (fun s ↦ f 0 s + f 1 s) S := (hf 0).add (hf 1)
  rw [integral_add hf01 (hf 2), integral_add (hf 0) (hf 1)]

private lemma setIntegral_five_reduce {S : Set Vec3} (f1 f2 f3 f4 f5 : Vec3 → ℂ)
    (h1 : IntegrableOn f1 S) (h2 : IntegrableOn f2 S) (h3 : IntegrableOn f3 S)
    (h4 : IntegrableOn f4 S) (h5 : IntegrableOn f5 S)
    (hmix : ∫ s in S, f1 s = 0) (hibp : ∫ s in S, f4 s = -∫ s in S, f2 s) :
    (∫ s in S, f1 s - f2 s - f3 s - f4 s + f5 s) = ∫ s in S, -(f3 s) + f5 s := by
  have h12 : IntegrableOn (fun s ↦ f1 s - f2 s) S := h1.sub h2
  have h123 : IntegrableOn (fun s ↦ (f1 s - f2 s) - f3 s) S := h12.sub h3
  have h1234 : IntegrableOn (fun s ↦ ((f1 s - f2 s) - f3 s) - f4 s) S := h123.sub h4
  have h3n : IntegrableOn (fun s ↦ -(f3 s)) S := h3.neg
  rw [integral_add h1234 h5, integral_sub h123 h4, integral_sub h12 h3, integral_sub h1 h2,
    hmix, hibp, integral_add h3n h5, integral_neg]
  ring

/-- Derivation of `\eqref{De}`: multiplying the minimal-coupling kinetic operator
`minimalCouplingKineticLHS` by `wilsonLineFullPhase` and integrating over `Fourier.centeredBox L`
yields `kineticDriftIntegralDe`, whenever `L` is positive, `ℏ ≠ 0`, `m ≠ 0`, `A` and `ρ` are
`C²`, and `rhoCom ρ y` vanishes outside `Fourier.centeredBox L` for `y` in a neighborhood of `x`.
-/
theorem kineticIntegral_eq_De {ℏ m : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0) (e : ℝ) {L : Vec3}
    (hL : ∀ i, 0 < L i) {A : Vec3 → Vec3} (hA : ∀ j, ContDiff ℝ 2 fun y ↦ A y j)
    {ρ : Vec3 → Vec3 → ℂ} (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) (M : Mode3) (x : Vec3)
    (hsupp : ∀ᶠ y in 𝓝 x, ∀ s, s ∉ Fourier.centeredBox L → rhoCom ρ y s = 0) :
    (Fourier.boxVolume L : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        wilsonLineFullPhase ℏ e L A M x s * minimalCouplingKineticLHS ℏ m e A ρ x s =
      kineticDriftIntegralDe ℏ m e L A ρ M x := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  have hA11 : ∀ j, ContDiff ℝ (1 + 1) fun y ↦ A y j := fun j ↦ (hA j).of_le (by norm_num)
  have hΨ : ContDiff ℝ 2 (Function.uncurry (dressedRhoCom ℏ e L A ρ M)) :=
    contDiff_dressedRhoCom ℏ e L hA hρ M
  have hΨ1 := hΨ.differentiable two_ne_zero
  have hΨ_s : ContDiff ℝ 1 (fun s ↦ dressedRhoCom ℏ e L A ρ M x s) :=
    (hΨ.comp ((contDiff_const (c := x)).prodMk contDiff_id)).of_le (by norm_num)
  have hΨ_x_cont (l : Fin 3) : ContDiff ℝ 1 (fun s ↦
      partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) := by
    rw [show (fun s ↦ partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) =
        fun s ↦ ContinuousLinearMap.apply ℝ ℂ (Pi.single l (1 : ℝ), (0 : Vec3))
          (fderiv ℝ (Function.uncurry (dressedRhoCom ℏ e L A ρ M)) (x, s)) from
        funext fun s ↦ partialCoord_uncurry_fst (hΨ1 (x, s)) l]
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single l (1 : ℝ), (0 : Vec3))).contDiff.comp
      ((hΨ.fderiv_right (m := 1) (by norm_num)).comp ((contDiff_const (c := x)).prodMk contDiff_id))
  have hsupp_x : ∀ s, s ∉ Fourier.centeredBox L → dressedRhoCom ℏ e L A ρ M x s = 0 :=
    fun s hs ↦ by simp [dressedRhoCom_def, hsupp.self_of_nhds s hs]
  have hsupp_dx (l : Fin 3) : ∀ s, s ∉ Fourier.centeredBox L →
      partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x = 0 := by
    intro s hs
    have hzero : (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) =ᶠ[𝓝 x] 0 :=
      hsupp.mono fun y hy ↦ by simp [dressedRhoCom_def, hy s hs]
    rw [partialCoord_def, hzero.fderiv_eq]; simp
  have hpos_cd (l : Fin 3) : ContDiff ℝ 1 (fun s ↦ ((e * posFieldResidual A x s l : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := e)).mul
      ((contDiff_posFieldResidual (n := 1) hA11 l).comp
        ((contDiff_const (c := x)).prodMk contDiff_id)))
  have hrel_cd (l : Fin 3) : ContDiff ℝ 1 (fun s ↦ ((e * relFieldResidual A x s l : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := e)).mul
      ((contDiff_relFieldResidual (n := 1) hA11 l).comp
        ((contDiff_const (c := x)).prodMk contDiff_id)))
  have hbox_sub : Fourier.centeredBox L ⊆ Set.Icc (fun i ↦ -(L i / 2)) (fun i ↦ L i / 2) :=
    fun s hs ↦ ⟨fun i ↦ (Fourier.mem_centeredBox.1 hs i).1.le,
      fun i ↦ (Fourier.mem_centeredBox.1 hs i).2.le⟩
  have hΨ_ds_cont (l : Fin 3) : Continuous (fun s ↦
      partialCoord l (fun y ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s) x) := by
    have hcomm : (fun s ↦
        partialCoord l (fun y ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s) x) =
        fun s ↦ partialCoord l (fun u ↦
          partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y u) x) s :=
      funext fun s ↦ partialCoord_uncurry_comm hΨ l x s
    rw [hcomm]
    exact continuous_partialCoord_of_contDiff (hΨ_x_cont l) l
  have hterm_mixed (l : Fin 3) : (∫ s in Fourier.centeredBox L, (Complex.I * (ℏ : ℂ)) ^ 2 *
      partialCoord l (fun y ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s) x) = 0 := by
    have hcomm : (fun s ↦
        partialCoord l (fun y ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s) x) =
        fun s ↦ partialCoord l (fun u ↦
          partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y u) x) s :=
      funext fun s ↦ partialCoord_uncurry_comm hΨ l x s
    rw [integral_const_mul]
    rw [setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ congrFun hcomm s,
      integral_centeredBox_partialCoord_eq_zero hL (hΨ_x_cont l) (hsupp_dx l) l, mul_zero]
  have hterm_ibp (l : Fin 3) :
      (∫ s in Fourier.centeredBox L, ((e * posFieldResidual A x s l : ℝ) : ℂ) *
        (Complex.I * (ℏ : ℂ) * partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M x u) s)) =
      -∫ s in Fourier.centeredBox L, Complex.I * (ℏ : ℂ) *
        ((e * partialReal l (fun y ↦ relFieldResidual A y s l) x : ℝ) : ℂ) *
        dressedRhoCom ℏ e L A ρ M x s := by
    have heq1 : (fun s ↦ ((e * posFieldResidual A x s l : ℝ) : ℂ) *
          (Complex.I * (ℏ : ℂ) * partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M x u) s)) =
        fun s ↦ Complex.I * (ℏ : ℂ) *
          (((e * posFieldResidual A x s l : ℝ) : ℂ) *
            partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M x u) s) :=
      funext fun s ↦ by ring
    rw [heq1, integral_const_mul,
      integral_centeredBox_mul_partialCoord_eq_neg hL (hpos_cd l) hΨ_s hsupp_x l, mul_neg]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_
    have hpos_d : partialCoord l (fun u ↦ ((e * posFieldResidual A x u l : ℝ) : ℂ)) s =
        ((e * partialReal l (fun u ↦ posFieldResidual A x u l) s : ℝ) : ℂ) := by
      have hdiff_p : DifferentiableAt ℝ (fun u ↦ posFieldResidual A x u l) s :=
        ((contDiff_posFieldResidual (n := 1) hA11 l).comp
          ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable one_ne_zero s
      have hfd := Complex.ofRealCLM.hasFDerivAt.comp s (hdiff_p.const_mul e).hasFDerivAt
      simp only [Function.comp_def, Complex.ofRealCLM_apply] at hfd
      rw [partialCoord_def, partialReal_def, hfd.fderiv, ContinuousLinearMap.comp_apply,
        fderiv_const_mul hdiff_p, smul_apply, smul_eq_mul, Complex.ofRealCLM_apply]
    rw [hpos_d, partialReal_posFieldResidual_eq_partialReal_relFieldResidual hA l x s]
    ring
  have h1_int (l : Fin 3) : IntegrableOn (fun s ↦ (Complex.I * (ℏ : ℂ)) ^ 2 *
      partialCoord l (fun y ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s) x)
      (Fourier.centeredBox L) :=
    ((continuous_const.mul (hΨ_ds_cont l)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set hbox_sub
  have h2_int (l : Fin 3) : IntegrableOn (fun s ↦ Complex.I * (ℏ : ℂ) *
      ((e * partialReal l (fun y ↦ relFieldResidual A y s l) x : ℝ) : ℂ) *
      dressedRhoCom ℏ e L A ρ M x s) (Fourier.centeredBox L) := by
    have hcont_r : Continuous (fun s ↦ partialReal l (fun y ↦ relFieldResidual A y s l) x) := by
      have hcd := contDiff_relFieldResidual (n := 1) hA11 l
      have hd1 := hcd.differentiable one_ne_zero
      have heq : (fun s ↦ partialReal l (fun y ↦ relFieldResidual A y s l) x) =
          fun s ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ), (0 : Vec3))
            (fderiv ℝ (Function.uncurry (fun y u ↦ relFieldResidual A y u l)) (x, s)) :=
        funext fun s ↦ by
          rw [partialReal_def]
          have h := (hd1 (x, s)).hasFDerivAt.comp x
            ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const s x))
          change HasFDerivAt (fun y ↦ relFieldResidual A y s l) _ x at h
          rw [h.fderiv]; rfl
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ), (0 : Vec3))).continuous.comp
        ((hcd.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
    have hcont : Continuous (fun s ↦ Complex.I * (ℏ : ℂ) *
        ((e * partialReal l (fun y ↦ relFieldResidual A y s l) x : ℝ) : ℂ) *
        dressedRhoCom ℏ e L A ρ M x s) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul hcont_r))).mul hΨ_s.continuous
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set hbox_sub
  have hmom_cont (l : Fin 3) : Continuous (fun s ↦
      ((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
      ((contDiff_relFieldResidual (n := 1) hA11 l).comp
        ((contDiff_const (c := x)).prodMk contDiff_id)).continuous))
  have h3_int (l : Fin 3) : IntegrableOn (fun s ↦ Complex.I * (ℏ : ℂ) *
      (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
        partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x)) (Fourier.centeredBox L) :=
    ((continuous_const.mul ((hmom_cont l).mul
      (hΨ_x_cont l).continuous)).continuousOn.integrableOn_compact isCompact_Icc).mono_set hbox_sub
  have h4_int (l : Fin 3) : IntegrableOn (fun s ↦ ((e * posFieldResidual A x s l : ℝ) : ℂ) *
      (Complex.I * (ℏ : ℂ) * partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M x u) s))
      (Fourier.centeredBox L) := by
    have hΨ_u_cont : Continuous
        (fun s ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M x u) s) :=
      continuous_partialCoord_of_contDiff hΨ_s l
    exact (((hpos_cd l).continuous.mul
      (continuous_const.mul hΨ_u_cont)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set hbox_sub
  have h5_int (l : Fin 3) : IntegrableOn (fun s ↦ ((e * posFieldResidual A x s l : ℝ) : ℂ) *
      (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
        dressedRhoCom ℏ e L A ρ M x s)) (Fourier.centeredBox L) :=
    (((hpos_cd l).continuous.mul
      ((hmom_cont l).mul hΨ_s.continuous)).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set hbox_sub
  have hlhs_rw : (∫ s in Fourier.centeredBox L,
      wilsonLineFullPhase ℏ e L A M x s * minimalCouplingKineticLHS ℏ m e A ρ x s) =
      ((m : ℂ) * Complex.I * (ℏ : ℂ))⁻¹ * ∑ l : Fin 3,
        (∫ s in Fourier.centeredBox L,
          (-Complex.I * (ℏ : ℂ) *
            (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
              partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) +
            ((e * posFieldResidual A x s l : ℝ) : ℂ) *
              (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
                dressedRhoCom ℏ e L A ρ M x s))) := by
    have hconj : (∫ s in Fourier.centeredBox L,
        wilsonLineFullPhase ℏ e L A M x s * minimalCouplingKineticLHS ℏ m e A ρ x s) =
        ((m : ℂ) * Complex.I * (ℏ : ℂ))⁻¹ * ∫ s in Fourier.centeredBox L, ∑ l : Fin 3,
          ((Complex.I * (ℏ : ℂ)) ^ 2 *
              partialCoord l (fun y ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s)
                x -
            Complex.I * (ℏ : ℂ) *
              ((e * partialReal l (fun y ↦ relFieldResidual A y s l) x : ℝ) : ℂ) *
              dressedRhoCom ℏ e L A ρ M x s -
            Complex.I * (ℏ : ℂ) *
              (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
                partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) -
            ((e * posFieldResidual A x s l : ℝ) : ℂ) *
              (Complex.I * (ℏ : ℂ) *
                partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M x u) s) +
            ((e * posFieldResidual A x s l : ℝ) : ℂ) *
              (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
                dressedRhoCom ℏ e L A ρ M x s)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_
      exact wilsonLineFullPhase_mul_minimalCouplingKineticLHS hℏ hm e L hA hρ M x s
    rw [hconj]
    congr 1
    have hint_l (l : Fin 3) : IntegrableOn (fun s ↦
        (Complex.I * (ℏ : ℂ)) ^ 2 *
            partialCoord l (fun y ↦ partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M y u) s) x -
          Complex.I * (ℏ : ℂ) *
            ((e * partialReal l (fun y ↦ relFieldResidual A y s l) x : ℝ) : ℂ) *
            dressedRhoCom ℏ e L A ρ M x s -
          Complex.I * (ℏ : ℂ) *
            (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
              partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) -
          ((e * posFieldResidual A x s l : ℝ) : ℂ) *
            (Complex.I * (ℏ : ℂ) *
              partialCoord l (fun u ↦ dressedRhoCom ℏ e L A ρ M x u) s) +
          ((e * posFieldResidual A x s l : ℝ) : ℂ) *
            (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
              dressedRhoCom ℏ e L A ρ M x s)) (Fourier.centeredBox L) :=
      (((((h1_int l).sub (h2_int l)).sub (h3_int l)).sub (h4_int l)).add (h5_int l)).congr_fun
        (fun _ _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]) (Fourier.measurableSet_centeredBox L)
    rw [setIntegral_sum_three _ hint_l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hred := setIntegral_five_reduce _ _ _ _ _
      (h1_int l) (h2_int l) (h3_int l) (h4_int l) (h5_int l) (hterm_mixed l) (hterm_ibp l)
    refine hred.trans (setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_)
    ring
  rw [hlhs_rw, kineticDriftIntegralDe_def]
  congr 1
  have hint_l_rhs (l : Fin 3) : IntegrableOn (fun s ↦
      -Complex.I * (ℏ : ℂ) *
        (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
          partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) +
      ((e * posFieldResidual A x s l : ℝ) : ℂ) *
        (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
          dressedRhoCom ℏ e L A ρ M x s)) (Fourier.centeredBox L) :=
    ((h3_int l).neg.add (h5_int l)).congr_fun
      (fun s _ ↦ by simp only [Pi.add_apply, Pi.neg_apply]; ring)
      (Fourier.measurableSet_centeredBox L)
  have hsum_int :
      (∑ l : Fin 3, ∫ s in Fourier.centeredBox L,
        (-Complex.I * (ℏ : ℂ) *
          (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
            partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) +
          ((e * posFieldResidual A x s l : ℝ) : ℂ) *
            (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
              dressedRhoCom ℏ e L A ρ M x s))) =
      ∫ s in Fourier.centeredBox L, ∑ l : Fin 3,
        (-Complex.I * (ℏ : ℂ) *
          (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
            partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) +
          ((e * posFieldResidual A x s l : ℝ) : ℂ) *
            (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
              dressedRhoCom ℏ e L A ρ M x s)) :=
    (setIntegral_sum_three _ hint_l_rhs).symm
  rw [hsum_int, ← integral_const_mul]
  refine setIntegral_congr_fun (Fourier.measurableSet_centeredBox L) fun s _ ↦ ?_
  rw [Finset.mul_sum]
  have hdot := doubleIntervalIntegral_dot_cross_eq_sum hA x s
  have hde_exp :
      (-(∑ l : Fin 3, ((discreteMomentum ℏ L M l / m : ℝ) : ℂ) *
          partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) -
        ((e / (2 * m) : ℝ) : ℂ) * ∑ l : Fin 3,
          ((∫ τ in (-1 : ℝ)..1, (τ / 2) *
            (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l : ℝ) : ℂ) *
            partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x +
        ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ∑ l : Fin 3,
          ((∫ τ in (-1 : ℝ)..1,
            (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l : ℝ) : ℂ) *
            ((discreteMomentum ℏ L M l / m : ℝ) : ℂ) * dressedRhoCom ℏ e L A ρ M x s +
        ((e : ℂ) ^ 2 / (4 * (m : ℂ) * Complex.I * (ℏ : ℂ))) *
          ((∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, (τ / 2) *
            ((s ⨯₃ curl3D A (fun i ↦ x i + s i * η / 2)) ⬝ᵥ
              (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2))) : ℝ) : ℂ) *
            dressedRhoCom ℏ e L A ρ M x s) =
      ∑ l : Fin 3,
        (((m : ℂ) * Complex.I * (ℏ : ℂ))⁻¹ *
          (-Complex.I * (ℏ : ℂ) *
            (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
              partialCoord l (fun y ↦ dressedRhoCom ℏ e L A ρ M y s) x) +
            ((e * posFieldResidual A x s l : ℝ) : ℂ) *
              (((discreteMomentum ℏ L M l + e * relFieldResidual A x s l : ℝ) : ℂ) *
                dressedRhoCom ℏ e L A ρ M x s))) := by
    rw [hdot, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [posFieldResidual_def, relFieldResidual_def, Complex.ofReal_mul]
    push_cast
    field_simp [hmC, hℏC, Complex.I_ne_zero]
    ring
  exact hde_exp.symm

end KineticDriftDe

end Papers.arxiv_2208_09208
