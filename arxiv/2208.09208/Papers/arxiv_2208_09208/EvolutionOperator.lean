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

public import Papers.arxiv_2208_09208.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Center-of-Mass Minimal-Coupling Operator, Curl Identities, and Wilson-Line Gradients

This module formalizes the minimal-coupling center-of-mass operator `\eqref{generic2}`, its
exact equivalence with the two-point kinetic Hamiltonian commutator, curl gauge invariance, and
exact spatial and relative gradients of the straight-line Wilson-line integral from Section II.B
of *Gauge-Invariant Semi-Discrete Wigner Theory* (`arXiv:2208.09208v1`, Phys. Rev. A 106, 052213
(2022)) under standard Lean axioms. Downstream equations `\eqref{De}`, `\eqref{rhs}`,
`\eqref{phiV}`, and `\eqref{IWE}` are formalized in `EvolutionEquation.lean`.

## Main declarations

* `Papers.arxiv_2208_09208.partialCoord`, `Papers.arxiv_2208_09208.partialReal`,
  `Papers.arxiv_2208_09208.curl3D`, `Papers.arxiv_2208_09208.curl3D_add_grad_eq_self`:
  coordinate partial derivatives, 3D curl, and gauge invariance of `B = ∇ × A`.
* `Papers.arxiv_2208_09208.rhoCom`, `Papers.arxiv_2208_09208.minCouplingInnerOp`,
  `Papers.arxiv_2208_09208.minCouplingOuterOp`,
  `Papers.arxiv_2208_09208.minimalCouplingKineticLHS`,
  `Papers.arxiv_2208_09208.twoPointKineticCommutator`,
  `Papers.arxiv_2208_09208.minimalCouplingKineticLHS_eq_twoPoint_commutator`,
  `Papers.arxiv_2208_09208.minimalCouplingKineticLHS_zero_vecPot`,
  `Papers.arxiv_2208_09208.vonNeumannComEq`: center-of-mass density matrix, minimal-coupling
  kinetic operator (`\eqref{generic2}`), exact equivalence with the two-point minimal-coupling
  Hamiltonian commutator, and the electrostatic (`A = 0`) specialization.
* `Papers.arxiv_2208_09208.wilsonLineIntegral`,
  `Papers.arxiv_2208_09208.wilsonLinePhase_eq_cexp_wilsonLineIntegral`,
  `Papers.arxiv_2208_09208.partialReal_wilsonLineIntegral_pos`,
  `Papers.arxiv_2208_09208.partialReal_wilsonLineIntegral_rel`: exact spatial and relative
  gradients of the straight-line Wilson-line integral in terms of `B = ∇ × A`.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v1`):
* Section II.B (`\eqref{generic2}`): `rhoCom`, `minCouplingInnerOp`, `minCouplingOuterOp`,
  `minimalCouplingKineticLHS`, `twoPointKineticCommutator`,
  `minimalCouplingKineticLHS_eq_twoPoint_commutator`, `minimalCouplingKineticLHS_zero_vecPot`,
  `vonNeumannComEq`.
* Section II.B (operator conjugation preparation for `\eqref{De}`): `wilsonLineIntegral`,
  `wilsonLinePhase_eq_cexp_wilsonLineIntegral`, `partialReal_wilsonLineIntegral_pos`,
  `partialReal_wilsonLineIntegral_rel`.

## Formalization Notes

None for `\eqref{generic2}` and the Wilson-line gradient identities in this module; see
`README.md#formalization-notes` for downstream sign and index discrepancies.
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff ENNReal Interval Matrix

namespace Papers.arxiv_2208_09208

section DifferentialOperators

/-- Coordinate partial derivative `∂_{x_i} f(x)` for a complex-valued function `f : Vec3 → ℂ`. -/
def partialCoord (i : Fin 3) (f : Vec3 → ℂ) (x : Vec3) : ℂ :=
  fderiv ℝ f x (Pi.single i 1)

theorem partialCoord_def (i : Fin 3) (f : Vec3 → ℂ) (x : Vec3) :
    partialCoord i f x = fderiv ℝ f x (Pi.single i 1) := by rw [partialCoord]

/-- Coordinate partial derivative `∂_{x_i} g(x)` for a real-valued function `g : Vec3 → ℝ`. -/
def partialReal (i : Fin 3) (g : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

theorem partialReal_def (i : Fin 3) (g : Vec3 → ℝ) (x : Vec3) :
    partialReal i g x = fderiv ℝ g x (Pi.single i 1) := by rw [partialReal]

/-- Three-dimensional curl `∇ × A` of a vector field `A : Vec3 → Vec3`. -/
def curl3D (A : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ![partialReal 1 (fun y ↦ A y 2) x - partialReal 2 (fun y ↦ A y 1) x,
    partialReal 2 (fun y ↦ A y 0) x - partialReal 0 (fun y ↦ A y 2) x,
    partialReal 0 (fun y ↦ A y 1) x - partialReal 1 (fun y ↦ A y 0) x]

@[simp] theorem curl3D_apply (A : Vec3 → Vec3) (x : Vec3) :
    curl3D A x =
      ![partialReal 1 (fun y ↦ A y 2) x - partialReal 2 (fun y ↦ A y 1) x,
        partialReal 2 (fun y ↦ A y 0) x - partialReal 0 (fun y ↦ A y 2) x,
        partialReal 0 (fun y ↦ A y 1) x - partialReal 1 (fun y ↦ A y 0) x] := by
  rw [curl3D]

private lemma partialReal_comm {g : Vec3 → ℝ} (hg : ContDiff ℝ 2 g) (i j : Fin 3) (x : Vec3) :
    partialReal i (partialReal j g) x = partialReal j (partialReal i g) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h1 : partialReal i (partialReal j g) x =
      fderiv ℝ (fderiv ℝ g) x (Pi.single i 1) (Pi.single j 1) := by
    rw [partialReal_def]
    exact congrArg (· (Pi.single i 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have h2 : partialReal j (partialReal i g) x =
      fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single i 1) := by
    rw [partialReal_def]
    exact congrArg (· (Pi.single j 1))
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [h1, h2]
  exact hg.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1)

/-- Gauge invariance of the magnetic field `B = ∇ × A`: adding the gradient of a `C²` scalar
field `χ` leaves `curl3D A` unchanged. -/
theorem curl3D_add_grad_eq_self {A : Vec3 → Vec3} (hA : ∀ i, Differentiable ℝ fun y ↦ A y i)
    {χ : Vec3 → ℝ} (hχ : ContDiff ℝ 2 χ) (x : Vec3) :
    curl3D (fun y i ↦ A y i + partialReal i χ y) x = curl3D A x := by
  have hχd (i : Fin 3) : Differentiable ℝ (partialReal i χ) := by
    change Differentiable ℝ (fun y ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1) (fderiv ℝ χ y))
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).differentiable.comp
      ((hχ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
  have hadd (i j : Fin 3) :
      partialReal i (fun y ↦ A y j + partialReal j χ y) x =
        partialReal i (fun y ↦ A y j) x + partialReal i (partialReal j χ) x := by
    rw [partialReal_def, partialReal_def, partialReal_def,
      fderiv_fun_add (hA j x) (hχd j x), add_apply]
  ext k
  fin_cases k <;> simp only [curl3D_apply, hadd] <;>
    dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  · linarith [partialReal_comm hχ 1 2 x]
  · linarith [partialReal_comm hχ 2 0 x]
  · linarith [partialReal_comm hχ 0 1 x]

private lemma partialCoord_add {f g : Vec3 → ℂ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialCoord i (fun y ↦ f y + g y) x = partialCoord i f x + partialCoord i g x := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def, fderiv_fun_add hf hg, add_apply]

private lemma partialCoord_sub {f g : Vec3 → ℂ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialCoord i (fun y ↦ f y - g y) x = partialCoord i f x - partialCoord i g x := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def, fderiv_fun_sub hf hg, sub_apply]

private lemma partialCoord_const_mul (c : ℂ) {f : Vec3 → ℂ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialCoord i (fun y ↦ c * f y) x = c * partialCoord i f x := by
  rw [partialCoord_def, partialCoord_def, fderiv_const_mul hf, smul_apply, smul_eq_mul]

private lemma partialCoord_mul {f g : Vec3 → ℂ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialCoord i (fun y ↦ f y * g y) x =
      partialCoord i f x * g x + f x * partialCoord i g x := by
  rw [partialCoord_def, partialCoord_def, partialCoord_def, fderiv_fun_mul hf hg,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma partialCoord_ofReal {g : Vec3 → ℝ} {x : Vec3}
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialCoord i (fun y ↦ (g y : ℂ)) x = (partialReal i g x : ℂ) := by
  rw [partialCoord_def, partialReal_def]
  exact congrArg (· (Pi.single i 1))
    (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv

private lemma partialCoord_cexp_ofReal (c : ℂ) {g : Vec3 → ℝ} {x : Vec3}
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialCoord i (fun y ↦ Complex.exp (c * (g y : ℂ))) x =
      c * (partialReal i g x : ℂ) * Complex.exp (c * (g x : ℂ)) := by
  have h : HasFDerivAt (fun y ↦ Complex.exp (c * (g y : ℂ))) _ x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).const_mul c).cexp
  rw [partialCoord_def, partialReal_def, h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring

private lemma fderiv_apply_vec3_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Vec3 →L[ℝ] E) (v : Vec3) :
    L v = ∑ j : Fin 3, v j • L (Pi.single j 1) := by
  have hv : v = ∑ j : Fin 3, v j • Pi.single j (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul L (v j) (Pi.single j 1)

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

private lemma partialReal_uncurry_fst {F : Vec3 × Vec3 → ℝ} {x y : Vec3}
    (hF : DifferentiableAt ℝ F (x, y)) (l : Fin 3) :
    partialReal l (fun z ↦ F (z, y)) x = fderiv ℝ F (x, y) (Pi.single l 1, 0) := by
  rw [partialReal_def]
  have h : HasFDerivAt (fun z : Vec3 ↦ F (z, y))
      ((fderiv ℝ F (x, y)).comp (ContinuousLinearMap.inl ℝ Vec3 Vec3)) x :=
    hF.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  rw [h.fderiv]; rfl

private lemma partialReal_uncurry_snd {F : Vec3 × Vec3 → ℝ} {x y : Vec3}
    (hF : DifferentiableAt ℝ F (x, y)) (l : Fin 3) :
    partialReal l (fun z ↦ F (x, z)) y = fderiv ℝ F (x, y) (0, Pi.single l 1) := by
  rw [partialReal_def]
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

/-- Center-of-mass transformed density matrix `ρ_com(x, s) = ρ(x + s/2, x - s/2)`. -/
def rhoCom (ρ : Vec3 → Vec3 → ℂ) (x s : Vec3) : ℂ :=
  ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2)

theorem rhoCom_def (ρ : Vec3 → Vec3 → ℂ) (x s : Vec3) :
    rhoCom ρ x s = ρ (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2) := by rw [rhoCom]

/-- Inner minimal-coupling `s`-operator in `\eqref{generic2}`:
`L_s(l)(f)(x, s) = i ℏ ∂_{s_l} f(x, s) + (e/2) (A_l(x - s/2) + A_l(x + s/2)) f(x, s)`. -/
def minCouplingInnerOp (ℏ e : ℝ) (A : Vec3 → Vec3) (l : Fin 3) (f : Vec3 → Vec3 → ℂ)
    (x s : Vec3) : ℂ :=
  Complex.I * (ℏ : ℂ) * partialCoord l (fun u ↦ f x u) s +
    (((e / 2) * (A (fun j ↦ x j - s j / 2) l + A (fun j ↦ x j + s j / 2) l) : ℝ) : ℂ) * f x s

theorem minCouplingInnerOp_def (ℏ e : ℝ) (A : Vec3 → Vec3) (l : Fin 3) (f : Vec3 → Vec3 → ℂ)
    (x s : Vec3) :
    minCouplingInnerOp ℏ e A l f x s =
      Complex.I * (ℏ : ℂ) * partialCoord l (fun u ↦ f x u) s +
        (((e / 2) * (A (fun j ↦ x j - s j / 2) l + A (fun j ↦ x j + s j / 2) l) : ℝ) : ℂ) *
          f x s := by rw [minCouplingInnerOp]

/-- Outer minimal-coupling `x`-operator in `\eqref{generic2}`:
`L_x(l)(g)(x, s) = i ℏ ∂_{x_l} g(x, s) + e (A_l(x + s/2) - A_l(x - s/2)) g(x, s)`. -/
def minCouplingOuterOp (ℏ e : ℝ) (A : Vec3 → Vec3) (l : Fin 3) (g : Vec3 → Vec3 → ℂ)
    (x s : Vec3) : ℂ :=
  Complex.I * (ℏ : ℂ) * partialCoord l (fun y ↦ g y s) x +
    ((e * (A (fun j ↦ x j + s j / 2) l - A (fun j ↦ x j - s j / 2) l) : ℝ) : ℂ) * g x s

theorem minCouplingOuterOp_def (ℏ e : ℝ) (A : Vec3 → Vec3) (l : Fin 3) (g : Vec3 → Vec3 → ℂ)
    (x s : Vec3) :
    minCouplingOuterOp ℏ e A l g x s =
      Complex.I * (ℏ : ℂ) * partialCoord l (fun y ↦ g y s) x +
        ((e * (A (fun j ↦ x j + s j / 2) l - A (fun j ↦ x j - s j / 2) l) : ℝ) : ℂ) *
          g x s := by rw [minCouplingOuterOp]

/-- Exact left-hand side kinetic operator of the center-of-mass von Neumann equation
`\eqref{generic2}`:
`(2 m i ℏ)⁻¹ ∑_l 2 (i ℏ ∂_{x_l} + e (A_l(x+s/2) - A_l(x-s/2)))
  ((i ℏ ∂_{s_l} + (e/2)(A_l(x-s/2) + A_l(x+s/2))) (rhoCom ρ))`. -/
def minimalCouplingKineticLHS (ℏ m e : ℝ) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ)
    (x s : Vec3) : ℂ :=
  ((2 * (m : ℂ) * Complex.I * (ℏ : ℂ))⁻¹) *
    ∑ l : Fin 3, (2 : ℂ) *
      minCouplingOuterOp ℏ e A l (minCouplingInnerOp ℏ e A l (rhoCom ρ)) x s

theorem minimalCouplingKineticLHS_def (ℏ m e : ℝ) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ)
    (x s : Vec3) :
    minimalCouplingKineticLHS ℏ m e A ρ x s =
      ((2 * (m : ℂ) * Complex.I * (ℏ : ℂ))⁻¹) *
        ∑ l : Fin 3, (2 : ℂ) *
          minCouplingOuterOp ℏ e A l (minCouplingInnerOp ℏ e A l (rhoCom ρ)) x s := by
  rw [minimalCouplingKineticLHS]

/-- Standard two-point minimal-coupling kinetic Hamiltonian commutator
`(i ℏ)⁻¹ (H_kin(r₁) - H_kin(r₂)^*) ρ(r₁, r₂)`, where
`H_kin(r) = (2m)⁻¹ ∑_l (-i ℏ ∂_{r_l} - e A_l(r))²` and
`H_kin(r)^* = (2m)⁻¹ ∑_l (i ℏ ∂_{r_l} - e A_l(r))²`. -/
def twoPointKineticCommutator (ℏ m e : ℝ) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ)
    (r₁ r₂ : Vec3) : ℂ :=
  ((2 * (m : ℂ) * Complex.I * (ℏ : ℂ))⁻¹) *
    ∑ l : Fin 3,
      ((-Complex.I * (ℏ : ℂ) * partialCoord l
          (fun y ↦ -Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ ρ z r₂) y -
            ((e * A y l : ℝ) : ℂ) * ρ y r₂) r₁ -
          ((e * A r₁ l : ℝ) : ℂ) *
            (-Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ ρ z r₂) r₁ -
              ((e * A r₁ l : ℝ) : ℂ) * ρ r₁ r₂)) -
        (Complex.I * (ℏ : ℂ) * partialCoord l
          (fun y ↦ Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ ρ r₁ z) y -
            ((e * A y l : ℝ) : ℂ) * ρ r₁ y) r₂ -
          ((e * A r₂ l : ℝ) : ℂ) *
            (Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ ρ r₁ z) r₂ -
              ((e * A r₂ l : ℝ) : ℂ) * ρ r₁ r₂)))

theorem twoPointKineticCommutator_def (ℏ m e : ℝ) (A : Vec3 → Vec3) (ρ : Vec3 → Vec3 → ℂ)
    (r₁ r₂ : Vec3) :
    twoPointKineticCommutator ℏ m e A ρ r₁ r₂ =
      ((2 * (m : ℂ) * Complex.I * (ℏ : ℂ))⁻¹) *
        ∑ l : Fin 3,
          ((-Complex.I * (ℏ : ℂ) * partialCoord l
              (fun y ↦ -Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ ρ z r₂) y -
                ((e * A y l : ℝ) : ℂ) * ρ y r₂) r₁ -
              ((e * A r₁ l : ℝ) : ℂ) *
                (-Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ ρ z r₂) r₁ -
                  ((e * A r₁ l : ℝ) : ℂ) * ρ r₁ r₂)) -
            (Complex.I * (ℏ : ℂ) * partialCoord l
              (fun y ↦ Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ ρ r₁ z) y -
                ((e * A y l : ℝ) : ℂ) * ρ r₁ y) r₂ -
              ((e * A r₂ l : ℝ) : ℂ) *
                (Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ ρ r₁ z) r₂ -
                  ((e * A r₂ l : ℝ) : ℂ) * ρ r₁ r₂))) := by
  rw [twoPointKineticCommutator]

private lemma partialCoord_prod_com_x {F : Vec3 × Vec3 → ℂ} {x s : Vec3}
    (hF : DifferentiableAt ℝ F (fun i ↦ x i + s i / 2, fun i ↦ x i - s i / 2)) (l : Fin 3) :
    partialCoord l (fun y ↦ F (fun i ↦ y i + s i / 2, fun i ↦ y i - s i / 2)) x =
      partialCoord l (fun r₁ ↦ F (r₁, fun i ↦ x i - s i / 2)) (fun i ↦ x i + s i / 2) +
        partialCoord l (fun r₂ ↦ F (fun i ↦ x i + s i / 2, r₂)) (fun i ↦ x i - s i / 2) := by
  have hφ₁ : HasFDerivAt (fun y : Vec3 ↦ fun i : Fin 3 ↦ y i + s i / 2)
      (ContinuousLinearMap.id ℝ Vec3) x :=
    (hasFDerivAt_id x).add_const (fun i ↦ s i / 2)
  have hφ₂ : HasFDerivAt (fun y : Vec3 ↦ fun i : Fin 3 ↦ y i - s i / 2)
      (ContinuousLinearMap.id ℝ Vec3) x :=
    (hasFDerivAt_id x).sub_const (fun i ↦ s i / 2)
  have hcomp : HasFDerivAt (fun y : Vec3 ↦ F (fun i ↦ y i + s i / 2, fun i ↦ y i - s i / 2))
      _ x := hF.hasFDerivAt.comp x (hφ₁.prodMk hφ₂)
  rw [partialCoord_uncurry_fst hF l, partialCoord_uncurry_snd hF l, partialCoord_def, hcomp.fderiv]
  change fderiv ℝ F _ (Pi.single l 1, Pi.single l 1) = _
  rw [← map_add]; congr 1; ext <;> simp

private lemma partialCoord_prod_com_s {F : Vec3 × Vec3 → ℂ} {x s : Vec3}
    (hF : DifferentiableAt ℝ F (fun i ↦ x i + s i / 2, fun i ↦ x i - s i / 2)) (l : Fin 3) :
    partialCoord l (fun u ↦ F (fun i ↦ x i + u i / 2, fun i ↦ x i - u i / 2)) s =
      (1 / 2 : ℂ) *
          partialCoord l (fun r₁ ↦ F (r₁, fun i ↦ x i - s i / 2)) (fun i ↦ x i + s i / 2) -
        (1 / 2 : ℂ) *
          partialCoord l (fun r₂ ↦ F (fun i ↦ x i + s i / 2, r₂)) (fun i ↦ x i - s i / 2) := by
  have hφ₁ : HasFDerivAt (fun u : Vec3 ↦ fun i : Fin 3 ↦ x i + u i / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec3) s := by
    have hsmul : HasFDerivAt (fun u : Vec3 ↦ x + (1 / 2 : ℝ) • u)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec3) s :=
      ((hasFDerivAt_id s).const_smul (1 / 2 : ℝ)).const_add x
    simpa [Pi.add_def, Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using hsmul
  have hφ₂ : HasFDerivAt (fun u : Vec3 ↦ fun i : Fin 3 ↦ x i - u i / 2)
      ((-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ Vec3) s := by
    have hsmul : HasFDerivAt (fun u : Vec3 ↦ x - (1 / 2 : ℝ) • u)
        (-((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec3)) s :=
      ((hasFDerivAt_id s).const_smul (1 / 2 : ℝ)).const_sub x
    simpa [Pi.sub_def, Pi.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm, neg_smul] using hsmul
  have hcomp : HasFDerivAt (fun u : Vec3 ↦ F (fun i ↦ x i + u i / 2, fun i ↦ x i - u i / 2))
      _ s := hF.hasFDerivAt.comp s (hφ₁.prodMk hφ₂)
  rw [partialCoord_uncurry_fst hF l, partialCoord_uncurry_snd hF l, partialCoord_def, hcomp.fderiv]
  change fderiv ℝ F _ ((1 / 2 : ℝ) • Pi.single l 1, (-(1 / 2 : ℝ)) • Pi.single l 1) = _
  have hsplit : ((1 / 2 : ℝ) • Pi.single l (1 : ℝ), (-(1 / 2 : ℝ)) • Pi.single l (1 : ℝ)) =
      (1 / 2 : ℝ) • (Pi.single l (1 : ℝ), (0 : Vec3)) +
        (-(1 / 2 : ℝ)) • ((0 : Vec3), Pi.single l (1 : ℝ)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  push_cast; ring

/-- Exact equivalence between the center-of-mass minimal-coupling kinetic operator in
`\eqref{generic2}` and the two-point minimal-coupling Hamiltonian commutator
`(i ℏ)⁻¹ (H_kin(r₁) - H_kin(r₂)^*) ρ(r₁, r₂)` under `r₁ = x + s/2`, `r₂ = x - s/2`. -/
theorem minimalCouplingKineticLHS_eq_twoPoint_commutator (ℏ m e : ℝ)
    {A : Vec3 → Vec3} (hA : ∀ i, ContDiff ℝ 1 fun y ↦ A y i)
    {ρ : Vec3 → Vec3 → ℂ} (hρ : ContDiff ℝ 2 (Function.uncurry ρ)) (x s : Vec3) :
    minimalCouplingKineticLHS ℏ m e A ρ x s =
      twoPointKineticCommutator ℏ m e A ρ
        (fun i ↦ x i + s i / 2) (fun i ↦ x i - s i / 2) := by
  let F : Vec3 × Vec3 → ℂ := Function.uncurry ρ
  have hF1 : Differentiable ℝ F := hρ.differentiable two_ne_zero
  have hF_d1 (l : Fin 3) : ContDiff ℝ 1 (fun p : Vec3 × Vec3 ↦
      partialCoord l (fun r₁ ↦ F (r₁, p.2)) p.1) := by
    rw [show (fun p : Vec3 × Vec3 ↦ partialCoord l (fun r₁ ↦ F (r₁, p.2)) p.1) =
      fun p ↦ ContinuousLinearMap.apply ℝ ℂ (Pi.single l (1 : ℝ), (0 : Vec3)) (fderiv ℝ F p) from
      funext fun p ↦ partialCoord_uncurry_fst (hF1 p) l]
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single l (1 : ℝ), (0 : Vec3))).contDiff.comp
      (hρ.fderiv_right (m := 1) (by norm_num))
  have hF_d2 (l : Fin 3) : ContDiff ℝ 1 (fun p : Vec3 × Vec3 ↦
      partialCoord l (fun r₂ ↦ F (p.1, r₂)) p.2) := by
    rw [show (fun p : Vec3 × Vec3 ↦ partialCoord l (fun r₂ ↦ F (p.1, r₂)) p.2) =
      fun p ↦ ContinuousLinearMap.apply ℝ ℂ ((0 : Vec3), Pi.single l (1 : ℝ)) (fderiv ℝ F p) from
      funext fun p ↦ partialCoord_uncurry_snd (hF1 p) l]
    exact (ContinuousLinearMap.apply ℝ ℂ ((0 : Vec3), Pi.single l (1 : ℝ))).contDiff.comp
      (hρ.fderiv_right (m := 1) (by norm_num))
  have hAd (l : Fin 3) : Differentiable ℝ fun y ↦ A y l := (hA l).differentiable one_ne_zero
  rw [minimalCouplingKineticLHS_def, twoPointKineticCommutator_def]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  let r₁ : Vec3 := fun i ↦ x i + s i / 2
  let r₂ : Vec3 := fun i ↦ x i - s i / 2
  let D1 : Vec3 × Vec3 → ℂ := fun p ↦ partialCoord l (fun z ↦ ρ z p.2) p.1
  let D2 : Vec3 × Vec3 → ℂ := fun p ↦ partialCoord l (fun z ↦ ρ p.1 z) p.2
  let G : Vec3 × Vec3 → ℂ := fun p ↦
    Complex.I * (ℏ : ℂ) * ((1 / 2 : ℂ) * D1 p - (1 / 2 : ℂ) * D2 p) +
      (((e / 2) * (A p.2 l + A p.1 l) : ℝ) : ℂ) * F p
  have hG_eq : ∀ y u : Vec3, minCouplingInnerOp ℏ e A l (rhoCom ρ) y u =
      G (fun i ↦ y i + u i / 2, fun i ↦ y i - u i / 2) := fun y u ↦ by
    rw [minCouplingInnerOp_def]
    have hps := partialCoord_prod_com_s (F := F) (x := y) (s := u) (hF1 _) l
    change Complex.I * (ℏ : ℂ) *
        partialCoord l (fun u' ↦ F (fun i ↦ y i + u' i / 2, fun i ↦ y i - u' i / 2)) u + _ = _
    rw [hps]; rfl
  have hG_diff : Differentiable ℝ G := by
    have hD1 : Differentiable ℝ D1 := (hF_d1 l).differentiable one_ne_zero
    have hD2 : Differentiable ℝ D2 := (hF_d2 l).differentiable one_ne_zero
    have hcoeff : Differentiable ℝ (fun p : Vec3 × Vec3 ↦
        (((e / 2) * (A p.2 l + A p.1 l) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.differentiable.comp
        ((((hAd l).comp differentiable_snd).add ((hAd l).comp differentiable_fst)).const_mul _)
    exact (((hD1.const_mul _).sub (hD2.const_mul _)).const_mul _).add (hcoeff.mul hF1)
  rw [minCouplingOuterOp_def]
  have houter : partialCoord l (fun y ↦ minCouplingInnerOp ℏ e A l (rhoCom ρ) y s) x =
      partialCoord l (fun z ↦ G (z, r₂)) r₁ + partialCoord l (fun z ↦ G (r₁, z)) r₂ := by
    simp_rw [hG_eq]; exact partialCoord_prod_com_x (hG_diff (r₁, r₂)) l
  rw [houter, hG_eq x s]
  have hD1_1 : DifferentiableAt ℝ (fun z ↦ D1 (z, r₂)) r₁ :=
    ((hF_d1 l).differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const r₂)) r₁
  have hD2_1 : DifferentiableAt ℝ (fun z ↦ D2 (z, r₂)) r₁ :=
    ((hF_d2 l).differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const r₂)) r₁
  have hF_1 : DifferentiableAt ℝ (fun z ↦ F (z, r₂)) r₁ :=
    hF1.comp (differentiable_id.prodMk (differentiable_const r₂)) r₁
  have hD1_2 : DifferentiableAt ℝ (fun z ↦ D1 (r₁, z)) r₂ :=
    ((hF_d1 l).differentiable one_ne_zero).comp
      ((differentiable_const r₁).prodMk differentiable_id) r₂
  have hD2_2 : DifferentiableAt ℝ (fun z ↦ D2 (r₁, z)) r₂ :=
    ((hF_d2 l).differentiable one_ne_zero).comp
      ((differentiable_const r₁).prodMk differentiable_id) r₂
  have hF_2 : DifferentiableAt ℝ (fun z ↦ F (r₁, z)) r₂ :=
    hF1.comp ((differentiable_const r₁).prodMk differentiable_id) r₂
  have hA1r : DifferentiableAt ℝ (fun z ↦ (e / 2) * (A r₂ l + A z l)) r₁ :=
    ((differentiableAt_const _).add (hAd l r₁)).const_mul _
  have hA2r : DifferentiableAt ℝ (fun z ↦ (e / 2) * (A z l + A r₁ l)) r₂ :=
    ((hAd l r₂).add (differentiableAt_const _)).const_mul _
  have hA1c : DifferentiableAt ℝ (fun z ↦ (((e / 2) * (A r₂ l + A z l) : ℝ) : ℂ)) r₁ :=
    Complex.ofRealCLM.differentiableAt.comp r₁ hA1r
  have hA2c : DifferentiableAt ℝ (fun z ↦ (((e / 2) * (A z l + A r₁ l) : ℝ) : ℂ)) r₂ :=
    Complex.ofRealCLM.differentiableAt.comp r₂ hA2r
  have hAd1 : partialCoord l (fun z ↦ (((e / 2) * (A r₂ l + A z l) : ℝ) : ℂ)) r₁ =
      (((e / 2) * partialReal l (fun y ↦ A y l) r₁ : ℝ) : ℂ) := by
    rw [partialCoord_ofReal hA1r l, partialReal_def, partialReal_def]
    have hfd := congrArg (· (Pi.single l 1))
      (((hasFDerivAt_const (A r₂ l) r₁).add (hAd l r₁).hasFDerivAt).const_mul (e / 2)).fderiv
    change ((((fderiv ℝ (fun z ↦ e / 2 * (A r₂ l + A z l)) r₁) (Pi.single l 1) : ℝ) : ℂ)) = _
    simpa [smul_eq_mul] using congrArg ((↑) : ℝ → ℂ) hfd
  have hAd2 : partialCoord l (fun z ↦ (((e / 2) * (A z l + A r₁ l) : ℝ) : ℂ)) r₂ =
      (((e / 2) * partialReal l (fun y ↦ A y l) r₂ : ℝ) : ℂ) := by
    rw [partialCoord_ofReal hA2r l, partialReal_def, partialReal_def]
    have hfd := congrArg (· (Pi.single l 1))
      (((hAd l r₂).hasFDerivAt.add (hasFDerivAt_const (A r₁ l) r₂)).const_mul (e / 2)).fderiv
    change ((((fderiv ℝ (fun z ↦ e / 2 * (A z l + A r₁ l)) r₂) (Pi.single l 1) : ℝ) : ℂ)) = _
    simpa [smul_eq_mul] using congrArg ((↑) : ℝ → ℂ) hfd
  have hG1 : partialCoord l (fun z ↦ G (z, r₂)) r₁ =
      Complex.I * (ℏ : ℂ) * ((1 / 2 : ℂ) * partialCoord l (fun z ↦ D1 (z, r₂)) r₁ -
          (1 / 2 : ℂ) * partialCoord l (fun z ↦ D2 (z, r₂)) r₁) +
        (((e / 2) * partialReal l (fun y ↦ A y l) r₁ : ℝ) : ℂ) * F (r₁, r₂) +
        (((e / 2) * (A r₂ l + A r₁ l) : ℝ) : ℂ) * D1 (r₁, r₂) := by
    dsimp only [G]
    have hl1 : DifferentiableAt ℝ
        (fun z ↦ Complex.I * (ℏ : ℂ) * ((1 / 2 : ℂ) * D1 (z, r₂) - (1 / 2 : ℂ) * D2 (z, r₂))) r₁ :=
      ((hD1_1.const_mul _).sub (hD2_1.const_mul _)).const_mul _
    have hr1 : DifferentiableAt ℝ
        (fun z ↦ (((e / 2) * (A r₂ l + A z l) : ℝ) : ℂ) * F (z, r₂)) r₁ := hA1c.mul hF_1
    have hsub1 : DifferentiableAt ℝ
        (fun z ↦ (1 / 2 : ℂ) * D1 (z, r₂) - (1 / 2 : ℂ) * D2 (z, r₂)) r₁ :=
      (hD1_1.const_mul _).sub (hD2_1.const_mul _)
    rw [partialCoord_add hl1 hr1 l, partialCoord_const_mul _ hsub1 l,
      partialCoord_sub (hD1_1.const_mul _) (hD2_1.const_mul _) l,
      partialCoord_const_mul _ hD1_1 l, partialCoord_const_mul _ hD2_1 l,
      partialCoord_mul hA1c hF_1 l, hAd1]
    change _ = _ + _ * partialCoord l (fun z ↦ F (z, r₂)) r₁
    push_cast; ring
  have hG2 : partialCoord l (fun z ↦ G (r₁, z)) r₂ =
      Complex.I * (ℏ : ℂ) * ((1 / 2 : ℂ) * partialCoord l (fun z ↦ D1 (r₁, z)) r₂ -
          (1 / 2 : ℂ) * partialCoord l (fun z ↦ D2 (r₁, z)) r₂) +
        (((e / 2) * partialReal l (fun y ↦ A y l) r₂ : ℝ) : ℂ) * F (r₁, r₂) +
        (((e / 2) * (A r₂ l + A r₁ l) : ℝ) : ℂ) * D2 (r₁, r₂) := by
    dsimp only [G]
    have hl2 : DifferentiableAt ℝ
        (fun z ↦ Complex.I * (ℏ : ℂ) * ((1 / 2 : ℂ) * D1 (r₁, z) - (1 / 2 : ℂ) * D2 (r₁, z))) r₂ :=
      ((hD1_2.const_mul _).sub (hD2_2.const_mul _)).const_mul _
    have hr2 : DifferentiableAt ℝ
        (fun z ↦ (((e / 2) * (A z l + A r₁ l) : ℝ) : ℂ) * F (r₁, z)) r₂ := hA2c.mul hF_2
    have hsub2 : DifferentiableAt ℝ
        (fun z ↦ (1 / 2 : ℂ) * D1 (r₁, z) - (1 / 2 : ℂ) * D2 (r₁, z)) r₂ :=
      (hD1_2.const_mul _).sub (hD2_2.const_mul _)
    rw [partialCoord_add hl2 hr2 l, partialCoord_const_mul _ hsub2 l,
      partialCoord_sub (hD1_2.const_mul _) (hD2_2.const_mul _) l,
      partialCoord_const_mul _ hD1_2 l, partialCoord_const_mul _ hD2_2 l,
      partialCoord_mul hA2c hF_2 l, hAd2]
    change _ = _ + _ * partialCoord l (fun z ↦ F (r₁, z)) r₂
    push_cast; ring
  have hmixed : partialCoord l (fun z ↦ D2 (z, r₂)) r₁ =
      partialCoord l (fun z ↦ D1 (r₁, z)) r₂ := partialCoord_uncurry_comm hρ l r₁ r₂
  have heA1r : DifferentiableAt ℝ (fun y ↦ e * A y l) r₁ := (hAd l r₁).const_mul e
  have heA2r : DifferentiableAt ℝ (fun y ↦ e * A y l) r₂ := (hAd l r₂).const_mul e
  have heA1c : DifferentiableAt ℝ (fun y ↦ ((e * A y l : ℝ) : ℂ)) r₁ :=
    Complex.ofRealCLM.differentiableAt.comp r₁ heA1r
  have heA2c : DifferentiableAt ℝ (fun y ↦ ((e * A y l : ℝ) : ℂ)) r₂ :=
    Complex.ofRealCLM.differentiableAt.comp r₂ heA2r
  have hrhs1 : partialCoord l
      (fun y ↦ -Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ ρ z r₂) y -
        ((e * A y l : ℝ) : ℂ) * ρ y r₂) r₁ =
      -Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ D1 (z, r₂)) r₁ -
        ((e * partialReal l (fun y ↦ A y l) r₁ : ℝ) : ℂ) * F (r₁, r₂) -
        ((e * A r₁ l : ℝ) : ℂ) * D1 (r₁, r₂) := by
    change partialCoord l (fun y ↦ (-Complex.I * (ℏ : ℂ)) * D1 (y, r₂) -
      ((e * A y l : ℝ) : ℂ) * F (y, r₂)) r₁ = _
    have hp1 : DifferentiableAt ℝ (fun y ↦ ((e * A y l : ℝ) : ℂ) * F (y, r₂)) r₁ := heA1c.mul hF_1
    rw [partialCoord_sub (hD1_1.const_mul _) hp1 l,
      partialCoord_const_mul _ hD1_1 l, partialCoord_mul heA1c hF_1 l,
      partialCoord_ofReal heA1r l, partialReal_def, partialReal_def, fderiv_const_mul (hAd l r₁),
      smul_apply, smul_eq_mul]
    change _ = _ - _ - _ * partialCoord l (fun z ↦ F (z, r₂)) r₁
    push_cast; ring
  have hrhs2 : partialCoord l
      (fun y ↦ Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ ρ r₁ z) y -
        ((e * A y l : ℝ) : ℂ) * ρ r₁ y) r₂ =
      Complex.I * (ℏ : ℂ) * partialCoord l (fun z ↦ D2 (r₁, z)) r₂ -
        ((e * partialReal l (fun y ↦ A y l) r₂ : ℝ) : ℂ) * F (r₁, r₂) -
        ((e * A r₂ l : ℝ) : ℂ) * D2 (r₁, r₂) := by
    change partialCoord l (fun y ↦ (Complex.I * (ℏ : ℂ)) * D2 (r₁, y) -
      ((e * A y l : ℝ) : ℂ) * F (r₁, y)) r₂ = _
    have hp2 : DifferentiableAt ℝ (fun y ↦ ((e * A y l : ℝ) : ℂ) * F (r₁, y)) r₂ := heA2c.mul hF_2
    rw [partialCoord_sub (hD2_2.const_mul _) hp2 l,
      partialCoord_const_mul _ hD2_2 l, partialCoord_mul heA2c hF_2 l,
      partialCoord_ofReal heA2r l, partialReal_def, partialReal_def, fderiv_const_mul (hAd l r₂),
      smul_apply, smul_eq_mul]
    change _ = _ - _ - _ * partialCoord l (fun z ↦ F (r₁, z)) r₂
    push_cast; ring
  rw [hG1, hG2, hmixed, hrhs1, hrhs2]
  dsimp only [G, F, D1, D2, r₁, r₂, Function.uncurry]
  push_cast; ring

/-- Electrostatic (`A = 0`) specialization of the minimal-coupling kinetic operator in
`\eqref{generic2}`: `(i ℏ / m) ∑_l ∂_{x_l} ∂_{s_l} rhoCom ρ x s`. -/
theorem minimalCouplingKineticLHS_zero_vecPot {ℏ m : ℝ} (hℏ : ℏ ≠ 0) (e : ℝ)
    (ρ : Vec3 → Vec3 → ℂ) (x s : Vec3) :
    minimalCouplingKineticLHS ℏ m e (fun _ _ ↦ 0) ρ x s =
      (Complex.I * (ℏ : ℂ) / (m : ℂ)) *
        ∑ l : Fin 3, partialCoord l (fun y ↦ partialCoord l (fun u ↦ rhoCom ρ y u) s) x := by
  rw [minimalCouplingKineticLHS_def]
  have hterm (l : Fin 3) :
      (2 : ℂ) * minCouplingOuterOp ℏ e (fun _ _ ↦ 0) l
          (minCouplingInnerOp ℏ e (fun _ _ ↦ 0) l (rhoCom ρ)) x s =
        (2 : ℂ) * (Complex.I * (ℏ : ℂ)) * (Complex.I * (ℏ : ℂ)) *
          partialCoord l (fun y ↦ partialCoord l (fun u ↦ rhoCom ρ y u) s) x := by
    rw [minCouplingOuterOp_def]
    have hinner : (fun y ↦ minCouplingInnerOp ℏ e (fun _ _ ↦ 0) l (rhoCom ρ) y s) =
        fun y ↦ (Complex.I * (ℏ : ℂ)) * partialCoord l (fun u ↦ rhoCom ρ y u) s := by
      ext y; simp [minCouplingInnerOp_def]
    rw [hinner]
    have hsmul : partialCoord l (fun y ↦ (Complex.I * (ℏ : ℂ)) *
          partialCoord l (fun u ↦ rhoCom ρ y u) s) x =
        (Complex.I * (ℏ : ℂ)) *
          partialCoord l (fun y ↦ partialCoord l (fun u ↦ rhoCom ρ y u) s) x := by
      by_cases hd : DifferentiableAt ℝ (fun y ↦ partialCoord l (fun u ↦ rhoCom ρ y u) s) x
      · exact partialCoord_const_mul _ hd l
      · rw [partialCoord_def, partialCoord_def]
        have hnd : ¬DifferentiableAt ℝ (fun y ↦ (Complex.I * (ℏ : ℂ)) *
            partialCoord l (fun u ↦ rhoCom ρ y u) s) x := fun hmul ↦ hd (by
          have hnz : Complex.I * (ℏ : ℂ) ≠ 0 :=
            mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hℏ)
          have hinv : (fun y ↦ partialCoord l (fun u ↦ rhoCom ρ y u) s) =
              fun y ↦ (Complex.I * (ℏ : ℂ))⁻¹ *
                ((Complex.I * (ℏ : ℂ)) * partialCoord l (fun u ↦ rhoCom ρ y u) s) := by
            ext y; rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
          rw [hinv]; exact hmul.const_mul _)
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]; simp
    rw [hsmul]
    simp only [sub_self, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  by_cases hm : (m : ℂ) = 0
  · simp [hm]
  · field_simp [hm, hℏC, Complex.I_ne_zero]

/-- Center-of-mass minimal-coupling von Neumann PDE `\eqref{generic2}` at `(t, x, s)` for
time-dependent vector potential `A`, scalar potential energy `V = e φ`, and density matrix `ρ`. -/
def vonNeumannComEq (ℏ m e : ℝ) (A : ℝ → Vec3 → Vec3) (V : ℝ → Vec3 → ℝ)
    (ρ : ℝ → Vec3 → Vec3 → ℂ) (t : ℝ) (x s : Vec3) : Prop :=
  minimalCouplingKineticLHS ℏ m e (A t) (ρ t) x s =
    -(Complex.I * (ℏ : ℂ))⁻¹ *
        ((V t (fun i ↦ x i + s i / 2) - V t (fun i ↦ x i - s i / 2) : ℝ) : ℂ) *
        rhoCom (ρ t) x s +
      deriv (fun u ↦ rhoCom (ρ u) x s) t

theorem vonNeumannComEq_iff (ℏ m e : ℝ) (A : ℝ → Vec3 → Vec3) (V : ℝ → Vec3 → ℝ)
    (ρ : ℝ → Vec3 → Vec3 → ℂ) (t : ℝ) (x s : Vec3) :
    vonNeumannComEq ℏ m e A V ρ t x s ↔
      minimalCouplingKineticLHS ℏ m e (A t) (ρ t) x s =
        -(Complex.I * (ℏ : ℂ))⁻¹ *
            ((V t (fun i ↦ x i + s i / 2) - V t (fun i ↦ x i - s i / 2) : ℝ) : ℂ) *
            rhoCom (ρ t) x s +
          deriv (fun u ↦ rhoCom (ρ u) x s) t := by rw [vonNeumannComEq]

end DifferentialOperators

section WilsonLineGradients

private lemma intervalIntegral_fin3_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {f : Fin 3 → ℝ → E} (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    (∫ τ in a..b, ∑ i : Fin 3, f i τ) = ∑ i : Fin 3, ∫ τ in a..b, f i τ := by
  simp only [Fin.sum_univ_three]
  rw [intervalIntegral.integral_add ((hf 0).add (hf 1)) (hf 2),
    intervalIntegral.integral_add (hf 0) (hf 1)]

private lemma intervalIntegral_neg1_1_ofReal (f : ℝ → ℝ) :
    (∫ τ in (-1 : ℝ)..1, (f τ : ℂ)) = ((∫ τ in (-1 : ℝ)..1, f τ : ℝ) : ℂ) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  exact integral_ofReal

/-- Straight-line Wilson-line integral
`Θ(A; x, s) = (1/2) ∑_j s_j ∫_{-1}^1 A_j(x + τ s / 2) dτ`. -/
def wilsonLineIntegral (A : Vec3 → Vec3) (x s : Vec3) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1, A (fun i ↦ x i + s i * τ / 2) j

theorem wilsonLineIntegral_def (A : Vec3 → Vec3) (x s : Vec3) :
    wilsonLineIntegral A x s =
      (1 / 2 : ℝ) * ∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1, A (fun i ↦ x i + s i * τ / 2) j := by
  rw [wilsonLineIntegral]

theorem wilsonLinePhase_eq_cexp_wilsonLineIntegral (ℏ e : ℝ) (A : Vec3 → Vec3) (x s : Vec3) :
    wilsonLinePhase ℏ e A x s =
      Complex.exp (-Complex.I * ((e / ℏ : ℝ) : ℂ) * (wilsonLineIntegral A x s : ℂ)) := by
  rw [wilsonLinePhase_def, wilsonLineIntegral_def]
  congr 1; push_cast; ring

private lemma cross_curl3D_eq_sum (A : Vec3 → Vec3) (s y : Vec3) (l : Fin 3) :
    (s ⨯₃ curl3D A y) l =
      ∑ j : Fin 3, s j * (partialReal l (fun z ↦ A z j) y - partialReal j (fun z ↦ A z l) y) := by
  rw [Fin.sum_univ_three]
  fin_cases l <;> simp only [cross_apply, curl3D_apply] <;>
    dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail] <;> ring

private lemma hasFDerivAt_intervalIntegral_of_contDiff {H E : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} (hab : a ≤ b)
    {f : H → ℝ → E} (hf : ContDiff ℝ 1 f.uncurry) (x₀ : H) :
    HasFDerivAt (fun x ↦ ∫ τ in a..b, f x τ)
      (∫ τ in a..b, fderiv ℝ (fun y ↦ f y τ) x₀) x₀ := by
  have heq : (fun x ↦ ∫ τ in a..b, f x τ) = fun x ↦ ∫ τ in Set.Ioc a b, f x τ :=
    funext fun x ↦ intervalIntegral.integral_of_le hab
  rw [heq, intervalIntegral.integral_of_le hab]
  exact hasFDerivAt_integral_of_contDiffOn (u := Set.univ) (k := Set.Icc a b)
    Filter.univ_mem isCompact_Icc (by simp) Set.Ioc_subset_Icc_self hf.contDiffOn

private lemma partialReal_intervalIntegral_of_contDiff {f : Vec3 → ℝ → ℝ}
    (hf : ContDiff ℝ 1 f.uncurry) (l : Fin 3) (x₀ : Vec3) :
    partialReal l (fun x ↦ ∫ τ in (-1 : ℝ)..1, f x τ) x₀ =
      ∫ τ in (-1 : ℝ)..1, partialReal l (fun x ↦ f x τ) x₀ := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hfd := hasFDerivAt_intervalIntegral_of_contDiff hle hf x₀
  rw [partialReal_def, hfd.fderiv, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle]
  have hcont : Continuous (fun τ : ℝ ↦ fderiv ℝ (fun y ↦ f y τ) x₀) := by
    have h1 := hf.contDiffOn.fderiv_left (s := Set.univ) (u := Set.univ) isOpen_univ (n := 0)
    have h2 : Continuous (fun p : Vec3 × ℝ ↦ fderiv ℝ (fun y ↦ f y p.2) p.1) :=
      continuousOn_univ.1 (by simpa [Set.univ_prod_univ] using h1.continuousOn)
    exact h2.comp (continuous_const.prodMk continuous_id)
  exact ContinuousLinearMap.integral_apply
    (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) (Pi.single l 1)

private lemma contDiff_pos_seg {n : ℕ∞} {B : Vec3 → Vec3}
    (hB : ∀ j, ContDiff ℝ n fun y ↦ B y j) (s : Vec3) (j : Fin 3) :
    ContDiff ℝ n (Function.uncurry fun (y : Vec3) (τ : ℝ) ↦
      B (fun i ↦ y i + s i * τ / 2) j) := by
  have hγ : ContDiff ℝ n (fun p : Vec3 × ℝ ↦ (fun i : Fin 3 ↦ p.1 i + s i * p.2 / 2)) :=
    contDiff_pi.2 fun i ↦
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_fst).add
        ((contDiff_const.mul contDiff_snd).div_const 2)
  exact (hB j).comp hγ

private lemma contDiff_rel_seg {n : ℕ∞} {B : Vec3 → Vec3}
    (hB : ∀ j, ContDiff ℝ n fun y ↦ B y j) (x : Vec3) (j : Fin 3) :
    ContDiff ℝ n (Function.uncurry fun (u : Vec3) (τ : ℝ) ↦
      B (fun i ↦ x i + u i * τ / 2) j) := by
  have hγ : ContDiff ℝ n (fun p : Vec3 × ℝ ↦ (fun i : Fin 3 ↦ x i + p.1 i * p.2 / 2)) :=
    contDiff_pi.2 fun i ↦
      contDiff_const.add
        ((((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_fst).mul
          contDiff_snd).div_const 2)
  exact (hB j).comp hγ

/-- Exact spatial gradient identity for the Wilson-line integral (`∇_x Θ`):
`∂_{x_l} Θ(x, s) = (A_l(x + s/2) - A_l(x - s/2)) + (1/2) ∫_{-1}^1 (s × (∇ × A)(x + τ s / 2))_l dτ`.
-/
theorem partialReal_wilsonLineIntegral_pos {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ 1 fun y ↦ A y j) (l : Fin 3) (x s : Vec3) :
    partialReal l (fun y ↦ wilsonLineIntegral A y s) x =
      (A (fun i ↦ x i + s i / 2) l - A (fun i ↦ x i - s i / 2) l) +
        (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
          (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hcomp (j : Fin 3) := contDiff_pos_seg hA s j
  have hId (j : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ ∫ τ in (-1 : ℝ)..1, A (fun i ↦ y i + s i * τ / 2) j) x :=
    (hasFDerivAt_intervalIntegral_of_contDiff hle (hcomp j) x).differentiableAt
  have hdiff_j (j : Fin 3) :
      DifferentiableAt ℝ (fun y ↦ s j * ∫ τ in (-1 : ℝ)..1, A (fun i ↦ y i + s i * τ / 2) j) x :=
    (hId j).const_mul (s j)
  have hpd : partialReal l (fun y ↦ wilsonLineIntegral A y s) x =
      (1 / 2 : ℝ) * ∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1,
        partialReal l (fun y ↦ A y j) (fun i ↦ x i + s i * τ / 2) := by
    have hfun : (fun y ↦ wilsonLineIntegral A y s) =
        fun y ↦ (1 / 2 : ℝ) * ∑ j : Fin 3, s j *
          ∫ τ in (-1 : ℝ)..1, A (fun i ↦ y i + s i * τ / 2) j :=
      funext fun y ↦ wilsonLineIntegral_def A y s
    rw [hfun, partialReal_def,
      fderiv_const_mul (DifferentiableAt.fun_sum fun j _ ↦ hdiff_j j), smul_apply, smul_eq_mul,
      fderiv_fun_sum fun j _ ↦ hdiff_j j, sum_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_const_mul (hId j), smul_apply, smul_eq_mul]
    congr 1
    change partialReal l (fun y ↦ ∫ τ in (-1 : ℝ)..1, A (fun i ↦ y i + s i * τ / 2) j) x = _
    rw [partialReal_intervalIntegral_of_contDiff (hcomp j) l x]
    exact intervalIntegral.integral_congr fun τ _ ↦
      partialReal_comp_add_vec ((hA j).differentiable one_ne_zero _) l
  rw [hpd]
  have hcont_p (i j : Fin 3) : Continuous fun τ : ℝ ↦
      partialReal i (fun z ↦ A z j) (fun k ↦ x k + s k * τ / 2) :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
      (((hA j).continuous_fderiv one_ne_zero).comp
        (by fun_prop : Continuous fun τ : ℝ ↦ fun k : Fin 3 ↦ x k + s k * τ / 2))
  have hint_p (i j : Fin 3) : IntervalIntegrable
      (fun τ : ℝ ↦ s j * partialReal i (fun z ↦ A z j) (fun k ↦ x k + s k * τ / 2)) volume (-1) 1 :=
    (continuous_const.mul (hcont_p i j)).intervalIntegrable (-1) 1
  have hint_p_diag (j : Fin 3) : IntervalIntegrable
      (fun τ : ℝ ↦ s j * partialReal j (fun z ↦ A z l) (fun k ↦ x k + s k * τ / 2)) volume (-1) 1 :=
    (continuous_const.mul (hcont_p j l)).intervalIntegrable (-1) 1
  have hftc : (1 / 2 : ℝ) * ∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1,
        partialReal j (fun z ↦ A z l) (fun i ↦ x i + s i * τ / 2) =
      A (fun i ↦ x i + s i / 2) l - A (fun i ↦ x i - s i / 2) l := by
    have hline : (∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1,
          partialReal j (fun z ↦ A z l) (fun i ↦ x i + s i * τ / 2)) =
        2 * (A (fun i ↦ x i + s i / 2) l - A (fun i ↦ x i - s i / 2) l) := by
      simpa only [partialReal_def] using integral_line_grad_eq_sub (hA l) x s
    linarith
  have hcross : ∫ τ in (-1 : ℝ)..1, (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l =
      (∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1,
        partialReal l (fun z ↦ A z j) (fun i ↦ x i + s i * τ / 2)) -
      (∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1,
        partialReal j (fun z ↦ A z l) (fun i ↦ x i + s i * τ / 2)) := by
    simp_rw [cross_curl3D_eq_sum]
    have hrew : ∀ τ : ℝ, (∑ j : Fin 3,
          s j * (partialReal l (fun z ↦ A z j) (fun i ↦ x i + s i * τ / 2) -
            partialReal j (fun z ↦ A z l) (fun i ↦ x i + s i * τ / 2))) =
        ∑ j : Fin 3, (s j * partialReal l (fun z ↦ A z j) (fun i ↦ x i + s i * τ / 2) -
          s j * partialReal j (fun z ↦ A z l) (fun i ↦ x i + s i * τ / 2)) :=
      fun τ ↦ Finset.sum_congr rfl fun j _ ↦ mul_sub _ _ _
    simp_rw [hrew]
    rw [intervalIntegral_fin3_sum fun j ↦ (hint_p l j).sub (hint_p_diag j),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_sub (hint_p l j) (hint_p_diag j),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hcross]; linarith

/-- Exact relative-coordinate gradient identity for the Wilson-line integral (`∇_s Θ`):
`∂_{s_l} Θ(x, s) = (1/2) (A_l(x + s/2) + A_l(x - s/2))
  + (1/2) ∫_{-1}^1 (τ / 2) (s × (∇ × A)(x + τ s / 2))_l dτ`. -/
theorem partialReal_wilsonLineIntegral_rel {A : Vec3 → Vec3}
    (hA : ∀ j, ContDiff ℝ 1 fun y ↦ A y j) (l : Fin 3) (x s : Vec3) :
    partialReal l (fun u ↦ wilsonLineIntegral A x u) s =
      (1 / 2 : ℝ) * (A (fun i ↦ x i + s i / 2) l + A (fun i ↦ x i - s i / 2) l) +
        (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1,
          (τ / 2) * (s ⨯₃ curl3D A (fun i ↦ x i + s i * τ / 2)) l := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hcomp (j : Fin 3) := contDiff_rel_seg hA x j
  have hI_diff (j : Fin 3) :
      DifferentiableAt ℝ (fun u ↦ ∫ τ in (-1 : ℝ)..1, A (fun i ↦ x i + u i * τ / 2) j) s :=
    (hasFDerivAt_intervalIntegral_of_contDiff hle (hcomp j) s).differentiableAt
  have hu_diff (j : Fin 3) : DifferentiableAt ℝ (fun u : Vec3 ↦ u j) s :=
    differentiableAt_apply j s
  have hprod_diff (j : Fin 3) :
      DifferentiableAt ℝ
        (fun u ↦ u j * ∫ τ in (-1 : ℝ)..1, A (fun i ↦ x i + u i * τ / 2) j) s :=
    (hu_diff j).mul (hI_diff j)
  have hpd : partialReal l (fun u ↦ wilsonLineIntegral A x u) s =
      (1 / 2 : ℝ) * ((∫ τ in (-1 : ℝ)..1, A (fun i ↦ x i + s i * τ / 2) l) +
        ∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1,
          (τ / 2) * partialReal l (fun z ↦ A z j) (fun i ↦ x i + s i * τ / 2)) := by
    have hfun : (fun u ↦ wilsonLineIntegral A x u) =
        fun u ↦ (1 / 2 : ℝ) * ∑ j : Fin 3, u j *
          ∫ τ in (-1 : ℝ)..1, A (fun i ↦ x i + u i * τ / 2) j :=
      funext fun u ↦ wilsonLineIntegral_def A x u
    rw [hfun, partialReal_def,
      fderiv_const_mul (DifferentiableAt.fun_sum fun j _ ↦ hprod_diff j), smul_apply, smul_eq_mul,
      fderiv_fun_sum fun j _ ↦ hprod_diff j, sum_apply]
    congr 1
    have hterm (j : Fin 3) :
        fderiv ℝ (fun u ↦ u j * ∫ τ in (-1 : ℝ)..1, A (fun i ↦ x i + u i * τ / 2) j) s
          (Pi.single l 1) =
          (if j = l then ∫ τ in (-1 : ℝ)..1, A (fun i ↦ x i + s i * τ / 2) j else 0) +
            s j * ∫ τ in (-1 : ℝ)..1,
              (τ / 2) * partialReal l (fun z ↦ A z j) (fun i ↦ x i + s i * τ / 2) := by
      rw [fderiv_fun_mul (hu_diff j) (hI_diff j), add_apply, smul_apply,
        smul_apply, smul_eq_mul, smul_eq_mul]
      have hproj : fderiv ℝ (fun u : Vec3 ↦ u j) s (Pi.single l 1) = if j = l then 1 else 0 := by
        change fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)) s
          (Pi.single l 1) = if j = l then 1 else 0
        rw [((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
          (x := s)).fderiv]
        simp [Pi.single_apply, eq_comm]
      have hId : fderiv ℝ (fun u ↦ ∫ τ in (-1 : ℝ)..1, A (fun i ↦ x i + u i * τ / 2) j) s
            (Pi.single l 1) =
          ∫ τ in (-1 : ℝ)..1,
            (τ / 2) * partialReal l (fun z ↦ A z j) (fun i ↦ x i + s i * τ / 2) := by
        change partialReal l (fun u ↦ ∫ τ in (-1 : ℝ)..1, A (fun i ↦ x i + u i * τ / 2) j) s = _
        rw [partialReal_intervalIntegral_of_contDiff (hcomp j) l s]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        have hrew : (fun u : Vec3 ↦ A (fun i ↦ x i + u i * τ / 2) j) =
            fun u ↦ A (fun i ↦ x i + (τ / 2) * u i) j := by ext u; congr 1; ext i; ring
        rw [hrew, partialReal_comp_scale_add
          ((hA j).differentiable one_ne_zero (fun i ↦ x i + (τ / 2) * s i)) l]
        congr 2; ext i; ring
      rw [hproj, hId]; split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hpd]
  let γ : ℝ → Vec3 := fun τ i ↦ x i + s i * τ / 2
  have hγ : ∀ τ : ℝ, HasDerivAt γ (fun j ↦ s j / 2) τ := fun τ ↦ by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hc : HasFDerivAt γ (ContinuousLinearMap.pi fun j : Fin 3 ↦
        ContinuousLinearMap.toSpanSingleton ℝ (s j * 1 / 2)) τ :=
      hasFDerivAt_pi.2 fun j ↦
        (((hasDerivAt_id τ).const_mul (s j)).div_const (2 : ℝ) |>.const_add (x j)).hasFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (fun j : Fin 3 ↦ s j / 2) =
        ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (s j * 1 / 2) := by
      ext v; simp [mul_one]
    rwa [heq]
  have hAl_deriv : ∀ τ : ℝ, HasDerivAt (fun τ ↦ A (γ τ) l)
      (∑ j : Fin 3, (s j / 2) * partialReal j (fun z ↦ A z l) (γ τ)) τ := fun τ ↦ by
    have hd := ((hA l).differentiable one_ne_zero (γ τ)).hasFDerivAt.comp_hasDerivAt τ (hγ τ)
    have hexp : fderiv ℝ (fun z ↦ A z l) (γ τ) (fun j ↦ s j / 2) =
        ∑ j : Fin 3, (s j / 2) * partialReal j (fun z ↦ A z l) (γ τ) := by
      rw [fderiv_apply_vec3_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, partialReal_def]
    rwa [hexp] at hd
  have htauAl : ∀ τ ∈ [[(-1 : ℝ), 1]], HasDerivAt (fun τ ↦ τ * A (γ τ) l)
      (A (γ τ) l + τ * ∑ j : Fin 3, (s j / 2) * partialReal j (fun z ↦ A z l) (γ τ)) τ :=
    fun τ _ ↦ by
      have hm := (hasDerivAt_id' τ).mul (hAl_deriv τ)
      rw [one_mul] at hm
      exact hm
  have hcont_p (i j : Fin 3) : Continuous fun τ : ℝ ↦
      partialReal i (fun z ↦ A z j) (γ τ) :=
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
      (((hA j).continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous γ))
  have hint_Al : IntervalIntegrable (fun τ : ℝ ↦ A (γ τ) l) volume (-1) 1 :=
    (((hA l).continuous).comp (by fun_prop : Continuous γ)).intervalIntegrable (-1) 1
  have hint_tau_p (i j : Fin 3) : IntervalIntegrable
      (fun τ : ℝ ↦ (τ / 2) * (s j * partialReal i (fun z ↦ A z j) (γ τ))) volume (-1) 1 :=
    ((continuous_id.div_const 2).mul (continuous_const.mul (hcont_p i j))).intervalIntegrable
      (-1) 1
  have hint_tau_diag (j : Fin 3) : IntervalIntegrable
      (fun τ : ℝ ↦ (τ / 2) * (s j * partialReal j (fun z ↦ A z l) (γ τ))) volume (-1) 1 :=
    ((continuous_id.div_const 2).mul (continuous_const.mul (hcont_p j l))).intervalIntegrable
      (-1) 1
  have hrew_rhs : (fun τ : ℝ ↦ τ * ∑ j : Fin 3, (s j / 2) * partialReal j (fun z ↦ A z l) (γ τ)) =
      fun τ ↦ ∑ j : Fin 3, (τ / 2) * (s j * partialReal j (fun z ↦ A z l) (γ τ)) := by
    ext τ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_rhs : IntervalIntegrable
      (fun τ : ℝ ↦ τ * ∑ j : Fin 3, (s j / 2) * partialReal j (fun z ↦ A z l) (γ τ))
      volume (-1) 1 := by
    rw [hrew_rhs]
    simp only [Fin.sum_univ_three]
    exact ((hint_tau_diag 0).add (hint_tau_diag 1)).add (hint_tau_diag 2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt htauAl (hint_Al.add hint_rhs)
  have hγ1 : γ 1 = fun i ↦ x i + s i / 2 := by ext i; simp [γ]
  have hγm1 : γ (-1) = fun i ↦ x i - s i / 2 := by ext i; simp [γ]; ring
  rw [hγ1, hγm1, intervalIntegral.integral_add hint_Al hint_rhs, hrew_rhs,
    intervalIntegral_fin3_sum fun j ↦ hint_tau_diag j] at hftc
  have hftc' : (∫ τ in (-1 : ℝ)..1, A (γ τ) l) +
        ∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1, (τ / 2) * partialReal j (fun z ↦ A z l) (γ τ) =
      A (fun i ↦ x i + s i / 2) l + A (fun i ↦ x i - s i / 2) l := by
    have hsum_eq : (∑ j : Fin 3, ∫ τ in (-1 : ℝ)..1,
          (τ / 2) * (s j * partialReal j (fun z ↦ A z l) (γ τ))) =
        ∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1, (τ / 2) * partialReal j (fun z ↦ A z l) (γ τ) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show (fun τ : ℝ ↦ (τ / 2) * (s j * partialReal j (fun z ↦ A z l) (γ τ))) =
          fun τ ↦ s j * ((τ / 2) * partialReal j (fun z ↦ A z l) (γ τ)) by ext τ; ring,
          intervalIntegral.integral_const_mul]
    linarith [hftc, hsum_eq]
  have hcross : ∫ τ in (-1 : ℝ)..1, (τ / 2) * (s ⨯₃ curl3D A (γ τ)) l =
      (∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1, (τ / 2) * partialReal l (fun z ↦ A z j) (γ τ)) -
      (∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1, (τ / 2) * partialReal j (fun z ↦ A z l) (γ τ)) := by
    simp_rw [cross_curl3D_eq_sum]
    have hrew : ∀ τ : ℝ, (τ / 2) * ∑ j : Fin 3,
          s j * (partialReal l (fun z ↦ A z j) (γ τ) - partialReal j (fun z ↦ A z l) (γ τ)) =
        ∑ j : Fin 3, ((τ / 2) * (s j * partialReal l (fun z ↦ A z j) (γ τ)) -
          (τ / 2) * (s j * partialReal j (fun z ↦ A z l) (γ τ))) := fun τ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrew]
    rw [intervalIntegral_fin3_sum fun j ↦ (hint_tau_p l j).sub (hint_tau_diag j),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_sub (hint_tau_p l j) (hint_tau_diag j),
      show (fun τ : ℝ ↦ (τ / 2) * (s j * partialReal l (fun z ↦ A z j) (γ τ))) =
        fun τ ↦ s j * ((τ / 2) * partialReal l (fun z ↦ A z j) (γ τ)) by ext τ; ring,
      show (fun τ : ℝ ↦ (τ / 2) * (s j * partialReal j (fun z ↦ A z l) (γ τ))) =
        fun τ ↦ s j * ((τ / 2) * partialReal j (fun z ↦ A z l) (γ τ)) by ext τ; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change (1 / 2 : ℝ) * ((∫ τ in (-1 : ℝ)..1, A (γ τ) l) +
      ∑ j : Fin 3, s j * ∫ τ in (-1 : ℝ)..1, (τ / 2) * partialReal l (fun z ↦ A z j) (γ τ)) =
    (1 / 2 : ℝ) * (A (fun i ↦ x i + s i / 2) l + A (fun i ↦ x i - s i / 2) l) +
      (1 / 2 : ℝ) * ∫ τ in (-1 : ℝ)..1, (τ / 2) * (s ⨯₃ curl3D A (γ τ)) l
  rw [hcross]; linarith [hftc']

end WilsonLineGradients

end Papers.arxiv_2208_09208
