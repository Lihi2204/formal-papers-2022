module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime
   associated degeneracies", arXiv:2208.00171 (v1), https://arxiv.org/abs/2208.00171, DOI:
   https://doi.org/10.1088/1402-4896/aca72b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import PaperLib.Analysis.QDifference.HeunODE
public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Papers.arxiv_2208_00171.Metrics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Gauge-Covariant Klein-Gordon Particles in Som-Raychaudhuri Spacetime and Biconfluent Heun

Formalization of Section 3 of Omar Mustafa (`arXiv:2208.00171v1`, `Phys. Scr. 98 (2023) 015302`):
1. Reduction `(EM-KG eq)` → `(General-PDM-KG)` → `(PDM-KG1)` → `(Heun1)`–`(Heun2)`.
2. Exact gauge equivalence between complexified `(Heun1)` on `{z : ℂ | 0 < z.re}` and
   `ODE.IsBiconfluentHeunODESolOn` (with `δ_B = β̀ / √2`).
3. Exact `a = 0, b = 0` reduction to `Complex.kummerM` and `Real.laguerreFun` `(Heun4)`–`(Heun5)`.
4. Non-vacuity, standard-Lean-axioms disproofs of `(Heun6-1)` and `(Heun6)`, sharp repair,
   `(Heun6)` collapse (`heun6_collapse_at_zero_a_zero_Omega`), and `(Heun7)` Coulomb breakdown.
-/

public section
noncomputable section
open Filter MeasureTheory Polynomial Set
open scoped ContDiff Topology

namespace Papers.arxiv_2208_00171

/-! ### 1. Gauge-Covariant Klein-Gordon Reduction -/

private lemma somRaychaudhuriCovMatrix_eq (α Ω r : ℝ) :
    somRaychaudhuriCovMatrix α Ω r = ![![-1, 0, -(α * Ω * r ^ 2), 0], ![0, 1, 0, 0],
      ![-(α * Ω * r ^ 2), 0, α ^ 2 * r ^ 2 * (1 - Ω ^ 2 * r ^ 2), 0], ![0, 0, 0, 1]] := by
  have hs := somRaychaudhuriCovMatrix_isSymm α Ω r
  let f := Matrix.toBilin' (somRaychaudhuriCovMatrix α Ω r); ext i j
  have hp : 2 * somRaychaudhuriCovMatrix α Ω r i j = f (Pi.single i 1 + Pi.single j 1)
      (Pi.single i 1 + Pi.single j 1) - f (Pi.single i 1) (Pi.single i 1) -
      f (Pi.single j 1) (Pi.single j 1) := by
    simp only [f, Matrix.toBilin'_apply]; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four] <;> linarith [hs.apply 0 1, hs.apply 0 2, hs.apply 0 3,
        hs.apply 1 2, hs.apply 1 3, hs.apply 2 3]
  simp only [f, somRaychaudhuriCovMatrix_quadForm] at hp
  fin_cases i <;> fin_cases j <;> simp at hp ⊢ <;> linarith

private lemma somRaychaudhuriContraMatrix_eq {α Ω r : ℝ} (hα : α ≠ 0) (hr : r ≠ 0) :
    somRaychaudhuriContraMatrix α Ω r = ![![Ω ^ 2 * r ^ 2 - 1, 0, -(Ω / α), 0], ![0, 1, 0, 0],
      ![-(Ω / α), 0, 1 / (α ^ 2 * r ^ 2), 0], ![0, 0, 0, 1]] := by
  suffices h : somRaychaudhuriCovMatrix α Ω r * Matrix.of ![![Ω ^ 2 * r ^ 2 - 1, 0, -(Ω / α), 0],
      ![0, 1, 0, 0], ![-(Ω / α), 0, 1 / (α ^ 2 * r ^ 2), 0], ![0, 0, 0, 1]] = 1 by
    rw [← Matrix.mul_one (somRaychaudhuriContraMatrix α Ω r), ← h, ← Matrix.mul_assoc,
      somRaychaudhuriContraMatrix_mul_cov hα hr, Matrix.one_mul]; rfl
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; simp_rw [somRaychaudhuriCovMatrix_eq]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hα, hr] <;> ring

/-- Partial derivative along coordinate `μ : Fin 4` of `f : (Fin 4 → ℝ) → ℂ`. -/
def partialDeriv4 (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ f (Function.update x μ s)) (x μ)
theorem partialDeriv4_def (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    partialDeriv4 μ f x = deriv (fun s : ℝ ↦ f (Function.update x μ s)) (x μ) :=
  partialDeriv4.eq_1 _ _ _

/-- Cylindrical electromagnetic 4-potential `(V(r), 0, eA_φ(r), 0)` in `(t, r, φ, z)`. -/
def srGaugePotential (V eAφ : ℝ → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  if μ = 0 then V (x 1) else if μ = 2 then eAφ (x 1) else 0
theorem srGaugePotential_def (V eAφ : ℝ → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    srGaugePotential V eAφ μ x = if μ = 0 then V (x 1) else if μ = 2 then eAφ (x 1) else 0 :=
  srGaugePotential.eq_1 _ _ _ _
@[simp] theorem srGaugePotential_zero (V eAφ : ℝ → ℝ) (x : Fin 4 → ℝ) :
    srGaugePotential V eAφ 0 x = V (x 1) := by simp [srGaugePotential.eq_1]
@[simp] theorem srGaugePotential_one (V eAφ : ℝ → ℝ) (x : Fin 4 → ℝ) :
    srGaugePotential V eAφ 1 x = 0 := by simp [srGaugePotential.eq_1]
@[simp] theorem srGaugePotential_two (V eAφ : ℝ → ℝ) (x : Fin 4 → ℝ) :
    srGaugePotential V eAφ 2 x = eAφ (x 1) := by simp [srGaugePotential.eq_1]
@[simp] theorem srGaugePotential_three (V eAφ : ℝ → ℝ) (x : Fin 4 → ℝ) :
    srGaugePotential V eAφ 3 x = 0 := by simp [srGaugePotential.eq_1]

/-- Gauge-covariant derivative `D_μ = ∂_μ - i e A_μ` (`Eq. (covariant derivatives)`). -/
def covDeriv4 (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    ℂ := partialDeriv4 μ f x - Complex.I * ((A μ x : ℝ) : ℂ) * f x
theorem covDeriv4_def (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ)
    (x : Fin 4 → ℝ) : covDeriv4 A μ f x =
    partialDeriv4 μ f x - Complex.I * ((A μ x : ℝ) : ℂ) * f x := covDeriv4.eq_1 _ _ _ _

/-- Left-hand side minus `(m + S(r))² Ψ` of `(EM-KG eq)` in the Som-Raychaudhuri metric. -/
def kgCovariantOp (α Ω : ℝ) (V eAφ : ℝ → ℝ) (m : ℝ) (S : ℝ → ℝ) (Ψ : (Fin 4 → ℝ) → ℂ)
    (x : Fin 4 → ℝ) : ℂ :=
  let sqDet r := Real.sqrt (-(somRaychaudhuriCovMatrix α Ω r).det);
  (1 / ((sqDet (x 1) : ℝ) : ℂ)) * (∑ μ, covDeriv4 (srGaugePotential V eAφ) μ (fun y ↦
    ((sqDet (y 1) : ℝ) : ℂ) * (∑ ν, ((somRaychaudhuriContraMatrix α Ω (y 1) μ ν : ℝ) : ℂ) *
      covDeriv4 (srGaugePotential V eAφ) ν Ψ y)) x) - (((m + S (x 1) : ℝ) : ℂ) ^ 2) * Ψ x
theorem kgCovariantOp_def (α Ω : ℝ) (V eAφ : ℝ → ℝ) (m : ℝ) (S : ℝ → ℝ) (Ψ : (Fin 4 → ℝ) → ℂ)
    (x : Fin 4 → ℝ) : kgCovariantOp α Ω V eAφ m S Ψ x = (1 / ((Real.sqrt
      (-(somRaychaudhuriCovMatrix α Ω (x 1)).det) : ℝ) : ℂ)) * (∑ μ, covDeriv4 (srGaugePotential V
      eAφ) μ (fun y ↦ ((Real.sqrt (-(somRaychaudhuriCovMatrix α Ω (y 1)).det) : ℝ) : ℂ) * (∑ ν,
      ((somRaychaudhuriContraMatrix α Ω (y 1) μ ν : ℝ) : ℂ) * covDeriv4 (srGaugePotential V eAφ) ν
      Ψ y)) x) - (((m + S (x 1) : ℝ) : ℂ) ^ 2) * Ψ x := kgCovariantOp.eq_1 _ _ _ _ _ _ _ _

/-- Expanded gauge-covariant operator in `Eq. (General-PDM-KG)`. -/
def generalPDMKGOp (α Ω : ℝ) (V eAφ : ℝ → ℝ) (m : ℝ) (S : ℝ → ℝ) (Ψ : (Fin 4 → ℝ) → ℂ)
    (x : Fin 4 → ℝ) : ℂ :=
  let D := covDeriv4 (srGaugePotential V eAφ);
  let T := fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * D 0 Ψ y - (1 / ((α * y 1 : ℝ) : ℂ)) * D 2 Ψ y;
  -(D 0 (D 0 Ψ) x) + (1 / (x 1 : ℂ)) * D 1 (fun y ↦ (y 1 : ℂ) * D 1 Ψ y) x + ((Ω * x 1 : ℝ) : ℂ) *
    D 0 T x - (1 / ((α * x 1 : ℝ) : ℂ)) * D 2 T x + D 3 (D 3 Ψ) x -
    (((m + S (x 1) : ℝ) : ℂ) ^ 2) * Ψ x
theorem generalPDMKGOp_def (α Ω : ℝ) (V eAφ : ℝ → ℝ) (m : ℝ) (S : ℝ → ℝ) (Ψ : (Fin 4 → ℝ) → ℂ)
    (x : Fin 4 → ℝ) : generalPDMKGOp α Ω V eAφ m S Ψ x = -(covDeriv4 (srGaugePotential V eAφ) 0
      (covDeriv4 (srGaugePotential V eAφ) 0 Ψ) x) + (1 / (x 1 : ℂ)) * covDeriv4 (srGaugePotential
      V eAφ) 1 (fun y ↦ (y 1 : ℂ) * covDeriv4 (srGaugePotential V eAφ) 1 Ψ y) x + ((Ω * x 1 : ℝ) :
      ℂ) * covDeriv4 (srGaugePotential V eAφ) 0 (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * covDeriv4
      (srGaugePotential V eAφ) 0 Ψ y - (1 / ((α * y 1 : ℝ) : ℂ)) * covDeriv4 (srGaugePotential V
      eAφ) 2 Ψ y) x - (1 / ((α * x 1 : ℝ) : ℂ)) * covDeriv4 (srGaugePotential V eAφ) 2 (fun y ↦
      ((Ω * y 1 : ℝ) : ℂ) * covDeriv4 (srGaugePotential V eAφ) 0 Ψ y - (1 / ((α * y 1 : ℝ) : ℂ)) *
      covDeriv4 (srGaugePotential V eAφ) 2 Ψ y) x + covDeriv4 (srGaugePotential V eAφ) 3 (covDeriv4
      (srGaugePotential V eAφ) 3 Ψ) x - (((m + S (x 1) : ℝ) : ℂ) ^ 2) * Ψ x :=
  generalPDMKGOp.eq_1 _ _ _ _ _ _ _ _
private lemma covDeriv4_const_mul_radial {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {μ : Fin 4}
    (hμ : μ ≠ 1) (c : ℝ → ℂ) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    covDeriv4 A μ (fun y ↦ c (y 1) * f y) x = c (x 1) * covDeriv4 A μ f x := by
  simp only [covDeriv4_def, partialDeriv4_def, Function.update_of_ne hμ.symm, deriv_const_mul_field]
  ring
private lemma covDeriv4_radial_combo (V eAφ : ℝ → ℝ) {μ : Fin 4} (hμ : μ ≠ 1)
    {Ψ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ} (c : Fin 4 → ℝ → ℂ)
    (hΨ : ∀ ν, DifferentiableAt ℝ (fun s ↦ Ψ (Function.update x μ s)) (x μ) ∧
      DifferentiableAt ℝ (fun s ↦ partialDeriv4 ν Ψ (Function.update x μ s)) (x μ)) :
    covDeriv4 (srGaugePotential V eAφ) μ (fun y ↦ ∑ ν, c ν (y 1) *
      covDeriv4 (srGaugePotential V eAφ) ν Ψ y) x = ∑ ν, c ν (x 1) *
        covDeriv4 (srGaugePotential V eAφ) μ (covDeriv4 (srGaugePotential V eAφ) ν Ψ) x := by
  have hp ν s : srGaugePotential V eAφ ν (Function.update x μ s) = srGaugePotential V eAφ ν x := by
    fin_cases ν <;> simp [Function.update_of_ne hμ.symm]
  rw [covDeriv4_def, partialDeriv4_def, show (fun s ↦ ∑ ν, c ν ((Function.update x μ s) 1) *
      covDeriv4 (srGaugePotential V eAφ) ν Ψ (Function.update x μ s)) = fun s ↦ ∑ ν, c ν (x 1) *
      covDeriv4 (srGaugePotential V eAφ) ν Ψ (Function.update x μ s) by
    simp [Function.update_of_ne hμ.symm], (HasDerivAt.fun_sum fun ν _ ↦ by
    simp only [covDeriv4_def, hp]; exact ((hΨ ν).2.fun_sub ((differentiableAt_const _).fun_mul
      (hΨ ν).1)).hasDerivAt.const_mul _).deriv]
  simp only [covDeriv4_def, partialDeriv4_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ν _ ↦ by simp only [hp]; ring

/-- Exact equivalence between `Eq. (EM-KG eq)` and `Eq. (General-PDM-KG)` (`main.tex:430-440`). -/
theorem kgCovariantOp_eq_generalPDMKGOp {α Ω : ℝ} (hα : α ≠ 0) {V eAφ : ℝ → ℝ} (m : ℝ)
    (S : ℝ → ℝ) {Ψ : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ} (hx1 : 0 < x 1)
    (hΨ : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun s : ℝ ↦ Ψ (Function.update x μ s)) (x μ) ∧
      DifferentiableAt ℝ (fun s : ℝ ↦ partialDeriv4 ν Ψ (Function.update x μ s)) (x μ)) :
    kgCovariantOp α Ω V eAφ m S Ψ x = generalPDMKGOp α Ω V eAφ m S Ψ x := by
  have hsq r (hr : 0 < r) : Real.sqrt (-(somRaychaudhuriCovMatrix α Ω r).det) = |α| * r := by
    rw [somRaychaudhuriCovMatrix_det, neg_neg, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq hr.le]
  have hsqx := hsq (x 1) hx1; have hcon := somRaychaudhuriContraMatrix_eq (Ω := Ω) hα hx1.ne'
  rw [kgCovariantOp_def, generalPDMKGOp_def]
  let A := srGaugePotential V eAφ; let G := somRaychaudhuriContraMatrix α Ω
  have hsum {μ} (hμ : μ ≠ 1) : covDeriv4 A μ (fun y ↦ ((Real.sqrt (-(somRaychaudhuriCovMatrix α Ω
      (y 1)).det) : ℝ) : ℂ) * ∑ ν, ((G (y 1) μ ν : ℝ) : ℂ) * covDeriv4 A ν Ψ y) x =
      ∑ ν, (((|α| * x 1) * G (x 1) μ ν : ℝ) : ℂ) * covDeriv4 A μ (covDeriv4 A ν Ψ) x := by
    let c ν r := (((|α| * r) * G (x 1) μ ν : ℝ) : ℂ)
    rw [show covDeriv4 A μ (fun y ↦ _) x = covDeriv4 A μ (fun y ↦ ∑ ν, c ν (y 1) * covDeriv4 A ν Ψ
      y) x by simp [covDeriv4_def, partialDeriv4_def, Function.update_of_ne hμ.symm, hsqx,
      Finset.mul_sum, mul_assoc, c, G]]
    exact covDeriv4_radial_combo V eAφ hμ c (hΨ μ)
  have h1 : covDeriv4 A 1 (fun y ↦ ((Real.sqrt (-(somRaychaudhuriCovMatrix α Ω (y 1)).det) : ℝ) :
      ℂ) * ∑ ν, ((G (y 1) 1 ν : ℝ) : ℂ) * covDeriv4 A ν Ψ y) x =
      ((|α| : ℝ) : ℂ) * covDeriv4 A 1 (fun y ↦ (y 1 : ℂ) * covDeriv4 A 1 Ψ y) x := by
    have hev : (fun s : ℝ ↦ ((Real.sqrt (-(somRaychaudhuriCovMatrix α Ω (Function.update x 1 s
        1)).det) : ℝ) : ℂ) * ∑ ν, ((G (Function.update x 1 s 1) 1 ν : ℝ) : ℂ) * covDeriv4 A ν Ψ
        (Function.update x 1 s)) =ᶠ[𝓝 (x 1)]
        fun s ↦ ((|α| : ℝ) : ℂ) * ((s : ℂ) * covDeriv4 A 1 Ψ (Function.update x 1 s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx1] with s hs
      simp [Function.update_self, hsq s hs, G, somRaychaudhuriContraMatrix_eq hα hs.ne',
        Fin.sum_univ_four, mul_assoc]
    have hA1 f : covDeriv4 A 1 f x = partialDeriv4 1 f x := by
      simp [covDeriv4_def, A, srGaugePotential_one]
    rw [hA1, partialDeriv4_def, hev.deriv_eq, hA1, partialDeriv4_def]
    simp [Function.update_self, deriv_const_mul_field]
  let cT : Fin 4 → ℝ → ℂ := ![fun r ↦ ((Ω * r : ℝ) : ℂ), 0, fun r ↦ -(1 / ((α * r : ℝ) : ℂ)), 0]
  rw [show (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * covDeriv4 A 0 Ψ y - (1 / ((α * y 1 : ℝ) : ℂ)) *
      covDeriv4 A 2 Ψ y) = fun y ↦ ∑ ν, cT ν (y 1) * covDeriv4 A ν Ψ y from funext fun y ↦ by
      simp [cT, Fin.sum_univ_four]; ring, Fin.sum_univ_four, hsum (by decide), h1,
    hsum (by decide), hsum (by decide), hsqx,
    covDeriv4_radial_combo V eAφ (by decide : (0 : Fin 4) ≠ 1) cT (hΨ 0),
    covDeriv4_radial_combo V eAφ (by decide : (2 : Fin 4) ≠ 1) cT (hΨ 2)]
  simp [Fin.sum_univ_four, G, hcon, cT]; field_simp [Complex.ofReal_ne_zero.mpr hα,
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hα), Complex.ofReal_ne_zero.mpr hx1.ne']; ring

/-- Cylindrical separated wavefunction `Ψ(t, r, φ, z) = exp(i(ℓ φ + k_z z - E t)) R(r) / √r`
(`Eq. (Psi(r) 1)`). -/
def srSeparatedWavefunction (E ℓ k_z : ℝ) (R : ℝ → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ℓ * x 2 + k_z * x 3 - E * x 0 : ℝ) : ℂ)) *
    (R (x 1) / ((Real.sqrt (x 1) : ℝ) : ℂ))
theorem srSeparatedWavefunction_def (E ℓ k_z : ℝ) (R : ℝ → ℂ) (x : Fin 4 → ℝ) :
    srSeparatedWavefunction E ℓ k_z R x = Complex.exp (Complex.I * ((ℓ * x 2 + k_z * x 3 -
      E * x 0 : ℝ) : ℂ)) * (R (x 1) / ((Real.sqrt (x 1) : ℝ) : ℂ)) :=
  srSeparatedWavefunction.eq_1 _ _ _ _ _

/-- Radial second-order residual in `Eq. (PDM-KG1)`. -/
def pdmKG1Residual (α Ω : ℝ) (V eAφ : ℝ → ℝ) (m : ℝ) (S : ℝ → ℝ) (E ℓ k_z : ℝ) (R : ℝ → ℂ)
    (r : ℝ) : ℂ := deriv (deriv R) r + (((1 / (4 * r ^ 2) + (E + V r) ^ 2 -
  (Ω * r * (E + V r) + (ℓ - eAφ r) / (α * r)) ^ 2 - k_z ^ 2 - (m + S r) ^ 2 : ℝ) : ℂ)) * R r
theorem pdmKG1Residual_def (α Ω : ℝ) (V eAφ : ℝ → ℝ) (m : ℝ) (S : ℝ → ℝ) (E ℓ k_z : ℝ)
    (R : ℝ → ℂ) (r : ℝ) : pdmKG1Residual α Ω V eAφ m S E ℓ k_z R r = deriv (deriv R) r +
      (((1 / (4 * r ^ 2) + (E + V r) ^ 2 - (Ω * r * (E + V r) + (ℓ - eAφ r) / (α * r)) ^ 2 -
        k_z ^ 2 - (m + S r) ^ 2 : ℝ) : ℂ)) * R r := pdmKG1Residual.eq_1 _ _ _ _ _ _ _ _ _ _ _
private lemma covDeriv4_srSep_ne_one (V eAφ : ℝ → ℝ) (E ℓ k_z : ℝ) (R : ℝ → ℂ) (y : Fin 4 → ℝ) :
    covDeriv4 (srGaugePotential V eAφ) 0 (srSeparatedWavefunction E ℓ k_z R) y =
      (-Complex.I * ((E + V (y 1) : ℝ) : ℂ)) * srSeparatedWavefunction E ℓ k_z R y ∧
    covDeriv4 (srGaugePotential V eAφ) 2 (srSeparatedWavefunction E ℓ k_z R) y =
      (Complex.I * ((ℓ - eAφ (y 1) : ℝ) : ℂ)) * srSeparatedWavefunction E ℓ k_z R y ∧
    covDeriv4 (srGaugePotential V eAφ) 3 (srSeparatedWavefunction E ℓ k_z R) y =
      (Complex.I * (k_z : ℂ)) * srSeparatedWavefunction E ℓ k_z R y := by
  have hp μ (hμ : μ ≠ 1) c (hc : ∀ s, ℓ * Function.update y μ s 2 + k_z * Function.update y μ s 3
      - E * Function.update y μ s 0 = ℓ * y 2 + k_z * y 3 - E * y 0 + c * (s - y μ)) :
      partialDeriv4 μ (srSeparatedWavefunction E ℓ k_z R) y =
        (Complex.I * (c : ℂ)) * srSeparatedWavefunction E ℓ k_z R y := by
    have hd : HasDerivAt (fun s : ℝ ↦ ℓ * y 2 + k_z * y 3 - E * y 0 + c * (s - y μ)) c (y μ) :=
      (((hasDerivAt_id' (y μ)).sub_const (y μ)).const_mul c).congr_deriv
        (mul_one c) |>.const_add _
    rw [partialDeriv4_def, show (fun s ↦ srSeparatedWavefunction E ℓ k_z R (Function.update y μ s))
        = fun s ↦ Complex.exp (Complex.I * ((ℓ * y 2 + k_z * y 3 - E * y 0 + c * (s - y μ) : ℝ) :
        ℂ)) * (R (y 1) / ((Real.sqrt (y 1) : ℝ) : ℂ)) from funext fun s ↦ by
          rw [srSeparatedWavefunction_def, Function.update_of_ne hμ.symm, hc s],
      ((hd.ofReal_comp.const_mul Complex.I).cexp.mul_const _).deriv, srSeparatedWavefunction_def]
    simp; ring
  refine ⟨?_, ?_, ?_⟩ <;> simp only [covDeriv4_def, srGaugePotential_zero, srGaugePotential_two,
    srGaugePotential_three]
  · rw [hp 0 (by decide) (-E) (fun _ ↦ by simp; ring)]; push_cast; ring
  · rw [hp 2 (by decide) ℓ (fun _ ↦ by simp; ring)]; push_cast; ring
  · rw [hp 3 (by decide) k_z (fun _ ↦ by simp; ring)]; push_cast; ring
private lemma hasDerivAt_rpow_neg_half {r : ℝ} (hr : 0 < r) : HasDerivAt (fun s : ℝ ↦
    ((Real.sqrt s : ℝ) : ℂ)⁻¹) (-(((1 / (2 * r * Real.sqrt r) : ℝ)) : ℂ)) r := by
  refine ((Real.hasDerivAt_sqrt hr.ne').ofReal_comp.inv
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne')).congr_deriv ?_
  push_cast; field_simp [hr.ne', (Real.sqrt_pos.mpr hr).ne']; norm_cast
  linarith [Real.mul_self_sqrt hr.le]

/-- Radial separation `Eq. (Psi(r) 1) → Eq. (PDM-KG1)`: `Ψ` solves `(General-PDM-KG)` at `x`
(`0 < x 1`) if and only if `R` solves `(PDM-KG1)` at `x 1`. -/
theorem generalPDMKGOp_srSeparatedWavefunction_eq_zero_iff {α Ω : ℝ} (hα : α ≠ 0)
    (V eAφ : ℝ → ℝ) (m : ℝ) (S : ℝ → ℝ) (E ℓ k_z : ℝ) {R : ℝ → ℂ} {x : Fin 4 → ℝ}
    (hx1 : 0 < x 1)
    (hR : ∀ r ∈ Ioi (0 : ℝ), DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r) :
    generalPDMKGOp α Ω V eAφ m S (srSeparatedWavefunction E ℓ k_z R) x = 0 ↔
      pdmKG1Residual α Ω V eAφ m S E ℓ k_z R (x 1) = 0 := by
  let phase : ℂ := Complex.exp (Complex.I * ((ℓ * x 2 + k_z * x 3 - E * x 0 : ℝ) : ℂ))
  have hD := covDeriv4_srSep_ne_one V eAφ E ℓ k_z R
  have hsq0 : ((Real.sqrt (x 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx1).ne'
  have hD1_rad : (1 / (x 1 : ℂ)) * covDeriv4 (srGaugePotential V eAφ) 1
      (fun y ↦ (y 1 : ℂ) * covDeriv4 (srGaugePotential V eAφ) 1
        (srSeparatedWavefunction E ℓ k_z R) y) x = (phase / ((Real.sqrt (x 1) : ℝ) : ℂ)) *
          (deriv (deriv R) (x 1) + ((1 / (4 * x 1 ^ 2) : ℝ) : ℂ) * R (x 1)) := by
    have hev : (fun s : ℝ ↦ ((Function.update x 1 s 1 : ℝ) : ℂ) * covDeriv4
        (srGaugePotential V eAφ) 1 (srSeparatedWavefunction E ℓ k_z R) (Function.update x 1 s))
        =ᶠ[𝓝 (x 1)] fun s ↦ phase * (((Real.sqrt s : ℝ) : ℂ) * deriv R s - (1 / 2 : ℂ) *
          ((Real.sqrt s : ℝ) : ℂ)⁻¹ * R s) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx1] with s hs
      have hsq_s : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
      rw [Function.update_self, covDeriv4_def, srGaugePotential_one, Complex.ofReal_zero, mul_zero,
        zero_mul, sub_zero, partialDeriv4_def, Function.update_self, show (fun u : ℝ ↦
          srSeparatedWavefunction E ℓ k_z R (Function.update (Function.update x 1 s) 1 u)) =
            fun u ↦ phase * (R u * ((Real.sqrt u : ℝ) : ℂ)⁻¹) from funext fun u ↦ by
              simp [srSeparatedWavefunction_def, phase, div_eq_mul_inv],
        (((hR s hs).1.hasDerivAt.fun_mul (hasDerivAt_rpow_neg_half hs)).const_mul phase).deriv]
      push_cast; field_simp [hs.ne', hsq_s]; norm_cast; rw [Real.sq_sqrt hs.le]; ring
    have hd_sq := ((Real.hasDerivAt_sqrt hx1.ne').ofReal_comp.fun_mul (hR (x 1)
      hx1).2.hasDerivAt).fun_sub (((hasDerivAt_rpow_neg_half hx1).const_mul (1 / 2 : ℂ)).fun_mul
        (hR (x 1) hx1).1.hasDerivAt) |>.const_mul phase
    have hD1 f : covDeriv4 (srGaugePotential V eAφ) 1 f x = partialDeriv4 1 f x := by
      simp [covDeriv4_def, srGaugePotential_one]
    rw [hD1, partialDeriv4_def, hev.deriv_eq, hd_sq.deriv]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hx1.ne', hsq0]
    norm_cast; rw [Real.sq_sqrt hx1.le]; push_cast; ring
  let c0 : ℝ → ℂ := fun r ↦ -Complex.I * ((E + V r : ℝ) : ℂ)
  let c3 : ℝ → ℂ := fun _ ↦ Complex.I * (k_z : ℂ)
  let cT : ℝ → ℂ := fun r ↦ -Complex.I * ((Ω * r * (E + V r) + (ℓ - eAφ r) / (α * r) : ℝ) : ℂ)
  rw [generalPDMKGOp_def, show (fun y ↦ ((Ω * y 1 : ℝ) : ℂ) * covDeriv4 (srGaugePotential V eAφ)
      0 (srSeparatedWavefunction E ℓ k_z R) y - (1 / ((α * y 1 : ℝ) : ℂ)) * covDeriv4
      (srGaugePotential V eAφ) 2 (srSeparatedWavefunction E ℓ k_z R) y) = fun y ↦ cT (y 1) *
      srSeparatedWavefunction E ℓ k_z R y from funext fun y ↦ by
      rw [(hD y).1, (hD y).2.1]; dsimp [cT]; push_cast; ring, hD1_rad,
    covDeriv4_const_mul_radial (by decide) cT _ x, covDeriv4_const_mul_radial (by decide) cT _ x,
    show covDeriv4 (srGaugePotential V eAφ) 0 (srSeparatedWavefunction E ℓ k_z R) = fun y ↦
      c0 (y 1) * srSeparatedWavefunction E ℓ k_z R y from funext fun y ↦ (hD y).1,
    show covDeriv4 (srGaugePotential V eAφ) 3 (srSeparatedWavefunction E ℓ k_z R) = fun y ↦
      c3 (y 1) * srSeparatedWavefunction E ℓ k_z R y from funext fun y ↦ (hD y).2.2,
    covDeriv4_const_mul_radial (by decide) c0 _ x,
    covDeriv4_const_mul_radial (by decide) c3 _ x, (hD x).1, (hD x).2.1, (hD x).2.2]
  dsimp [c0, c3, cT]; rw [show srSeparatedWavefunction E ℓ k_z R x =
    (phase / ((Real.sqrt (x 1) : ℝ) : ℂ)) * R (x 1) by
      simp [srSeparatedWavefunction_def, phase, div_eq_mul_inv]; ring]
  refine (congrArg (· = 0) ?_).to_iff.trans ((mul_eq_zero (a := phase / ((Real.sqrt (x 1) : ℝ) :
    ℂ)) (b := pdmKG1Residual α Ω V eAφ m S E ℓ k_z R (x 1))).trans (or_iff_right (div_ne_zero
    (Complex.exp_ne_zero _) hsq0)))
  rw [pdmKG1Residual_def]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hα,
    Complex.ofReal_ne_zero.mpr hx1.ne', hsq0]; rw [Complex.I_sq]; ring

/-- Specialization of `(PDM-KG1)` to `V = 0` and `eA_φ = 0` (`Eq. (massless KG)`). -/
theorem pdmKG1Residual_zero_potential_eq {α : ℝ} (hα : α ≠ 0) (Ω m : ℝ) (S : ℝ → ℝ)
    (E ℓ k_z : ℝ) (R : ℝ → ℂ) {r : ℝ} (hr : r ≠ 0) :
    pdmKG1Residual α Ω (fun _ ↦ 0) (fun _ ↦ 0) m S E ℓ k_z R r =
      deriv (deriv R) r - (((((ℓ / α) ^ 2 - 1 / 4) / r ^ 2 + Ω ^ 2 * E ^ 2 * r ^ 2 +
        2 * m * S r + S r ^ 2 - (E ^ 2 - 2 * (ℓ / α) * Ω * E - k_z ^ 2 - m ^ 2) : ℝ) : ℂ)) *
        R r := by
  rw [pdmKG1Residual_def, show 1 / (4 * r ^ 2) + (E + 0) ^ 2 - (Ω * r * (E + 0) + (ℓ - 0) /
      (α * r)) ^ 2 - k_z ^ 2 - (m + S r) ^ 2 = -(((ℓ / α) ^ 2 - 1 / 4) / r ^ 2 + Ω ^ 2 * E ^ 2 *
        r ^ 2 + 2 * m * S r + S r ^ 2 - (E ^ 2 - 2 * (ℓ / α) * Ω * E - k_z ^ 2 - m ^ 2)) by
    field_simp [hα, hr]; ring]; push_cast; ring

/-- Effective Cornell frequency `Ω̃ = √(Ω² E² + a²)` (`Eq. (Heun2)`). -/
def heunOmegaTilde (Ω E a : ℝ) : ℝ := Real.sqrt (Ω ^ 2 * E ^ 2 + a ^ 2)
theorem heunOmegaTilde_def (Ω E a : ℝ) :
    heunOmegaTilde Ω E a = Real.sqrt (Ω ^ 2 * E ^ 2 + a ^ 2) := heunOmegaTilde.eq_1 _ _ _
/-- Effective angular index `|L| = √((ℓ / α)² + b²)` (`Eq. (Heun2)`). -/
def heunLAbs (α ℓ b : ℝ) : ℝ := Real.sqrt ((ℓ / α) ^ 2 + b ^ 2)
theorem heunLAbs_def (α ℓ b : ℝ) : heunLAbs α ℓ b = Real.sqrt ((ℓ / α) ^ 2 + b ^ 2) :=
  heunLAbs.eq_1 _ _ _
/-- Effective spectral parameter `Λ = E² - 2 (ℓ / α) Ω E - (k_z² + m² + 2 a b)` (`Eq. (Heun2)`).
-/
def heunLambda (α Ω m a b ℓ k_z E : ℝ) : ℝ :=
  E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + m ^ 2 + 2 * a * b)
theorem heunLambda_def (α Ω m a b ℓ k_z E : ℝ) : heunLambda α Ω m a b ℓ k_z E =
    E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + m ^ 2 + 2 * a * b) := heunLambda.eq_1 _ _ _ _ _ _ _ _
/-- Real radial ODE residual of `Eq. (Heun1)`. -/
def heun1Residual (α Ω m a b ℓ k_z E : ℝ) (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv R) r - ((heunLAbs α ℓ b ^ 2 - 1 / 4) / r ^ 2 + heunOmegaTilde Ω E a ^ 2 * r ^ 2 +
    2 * m * a * r + 2 * m * b / r - heunLambda α Ω m a b ℓ k_z E) * R r
theorem heun1Residual_def (α Ω m a b ℓ k_z E : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    heun1Residual α Ω m a b ℓ k_z E R r = deriv (deriv R) r - ((heunLAbs α ℓ b ^ 2 - 1 / 4) /
      r ^ 2 + heunOmegaTilde Ω E a ^ 2 * r ^ 2 + 2 * m * a * r + 2 * m * b / r -
      heunLambda α Ω m a b ℓ k_z E) * R r := heun1Residual.eq_1 _ _ _ _ _ _ _ _ _ _

/-- Specialization of `(PDM-KG1)` to the Cornell scalar potential `S(r) = a r + b / r`,
recovering `Eqs. (Heun1)`–`(Heun2)`. -/
theorem pdmKG1Residual_cornell_eq {α : ℝ} (hα : α ≠ 0) (Ω m a b ℓ k_z E : ℝ) {R : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) (hR : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ R t)
    (hR2 : DifferentiableAt ℝ (deriv R) r) :
    pdmKG1Residual α Ω (fun _ ↦ 0) (fun _ ↦ 0) m (fun t ↦ a * t + b / t) E ℓ k_z
        (fun t ↦ (R t : ℂ)) r = (heun1Residual α Ω m a b ℓ k_z E R r : ℂ) := by
  have hd1 : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (R s : ℂ)) t) =ᶠ[𝓝 r] fun t ↦
      ((deriv R t : ℝ) : ℂ) :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun t ht ↦ (hR t ht).hasDerivAt.ofReal_comp.deriv
  rw [pdmKG1Residual_zero_potential_eq hα Ω m (fun t ↦ a * t + b / t) E ℓ k_z _ hr.ne',
    heun1Residual_def, hd1.deriv_eq, hR2.hasDerivAt.ofReal_comp.deriv, heunOmegaTilde_def,
    Real.sq_sqrt (by positivity), heunLAbs_def, Real.sq_sqrt (by positivity), heunLambda_def,
    show ((ℓ / α) ^ 2 - 1 / 4) / r ^ 2 + Ω ^ 2 * E ^ 2 * r ^ 2 + 2 * m * (a * r + b / r) +
      (a * r + b / r) ^ 2 - (E ^ 2 - 2 * (ℓ / α) * Ω * E - k_z ^ 2 - m ^ 2) = (((ℓ / α) ^ 2 +
      b ^ 2 - 1 / 4) / r ^ 2 + (Ω ^ 2 * E ^ 2 + a ^ 2) * r ^ 2 + 2 * m * a * r + 2 * m * b / r -
      (E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + m ^ 2 + 2 * a * b))) by field_simp [hr.ne']; ring]
  push_cast; ring

/-! ### 2. Biconfluent Heun Gauge Transformation (`Eq. (Heun3)`) -/

/-- Biconfluent Heun parameter `ὰ = 2 |L|` (`main.tex:507`). -/
def bhePaperAlpha (L_abs : ℝ) : ℝ := 2 * L_abs
theorem bhePaperAlpha_def (L_abs : ℝ) : bhePaperAlpha L_abs = 2 * L_abs := bhePaperAlpha.eq_1 _
/-- Biconfluent Heun parameter `β̀ = 2 a m / ω₀^(3/2)` (`main.tex:508`). -/
def bhePaperBeta (m a ω₀ : ℝ) : ℝ := 2 * a * m / ω₀ ^ (3 / 2 : ℝ)
theorem bhePaperBeta_def (m a ω₀ : ℝ) :
    bhePaperBeta m a ω₀ = 2 * a * m / ω₀ ^ (3 / 2 : ℝ) := bhePaperBeta.eq_1 _ _ _
/-- Biconfluent Heun parameter `γ̀ = (a² m² + Λ ω₀²) / ω₀³` (`main.tex:509`). -/
def bhePaperGamma (m a ω₀ Λ : ℝ) : ℝ := (a ^ 2 * m ^ 2 + Λ * ω₀ ^ 2) / ω₀ ^ 3
theorem bhePaperGamma_def (m a ω₀ Λ : ℝ) :
    bhePaperGamma m a ω₀ Λ = (a ^ 2 * m ^ 2 + Λ * ω₀ ^ 2) / ω₀ ^ 3 := bhePaperGamma.eq_1 _ _ _ _
/-- Biconfluent Heun parameter `δ̀ = 4 m b / √ω₀` (line 510 wrote `δ`). -/
def bhePaperDelta (m b ω₀ : ℝ) : ℝ := 4 * m * b / Real.sqrt ω₀
theorem bhePaperDelta_def (m b ω₀ : ℝ) :
    bhePaperDelta m b ω₀ = 4 * m * b / Real.sqrt ω₀ := bhePaperDelta.eq_1 _ _ _
private lemma deriv_mul_second {𝕜 : Type*} [NontriviallyNormedField 𝕜] {S : Set 𝕜}
    (hS : IsOpen S) {u w : 𝕜 → 𝕜}
    (hu : ∀ z ∈ S, DifferentiableAt 𝕜 u z ∧ DifferentiableAt 𝕜 (deriv u) z)
    (hw : ∀ z ∈ S, DifferentiableAt 𝕜 w z ∧ DifferentiableAt 𝕜 (deriv w) z) {z : 𝕜} (hz : z ∈ S) :
    DifferentiableAt 𝕜 (fun t ↦ u t * w t) z ∧ DifferentiableAt 𝕜 (deriv (fun t ↦ u t * w t)) z ∧
    deriv (fun t ↦ u t * w t) z = deriv u z * w z + u z * deriv w z ∧
    deriv (deriv (fun t ↦ u t * w t)) z =
      deriv (deriv u) z * w z + 2 * deriv u z * deriv w z + u z * deriv (deriv w) z :=
  let hp := (hu z hz).1.hasDerivAt.fun_mul (hw z hz).1.hasDerivAt
  let hp2 := (((hu z hz).2.hasDerivAt.fun_mul (hw z hz).1.hasDerivAt).fun_add
    ((hu z hz).1.hasDerivAt.fun_mul (hw z hz).2.hasDerivAt)).congr_of_eventuallyEq
    (eventually_of_mem (hS.mem_nhds hz) fun t ht ↦
      ((hu t ht).1.hasDerivAt.fun_mul (hw t ht).1.hasDerivAt).deriv)
  ⟨hp.differentiableAt, hp2.differentiableAt, hp.deriv, by rw [hp2.deriv]; ring⟩
private lemma secondOrder_gauge_mul_iff {p₂ p₁ p₀ Φ g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hΦ0 : ∀ z ∈ S, Φ z ≠ 0) (hΦ1 : ∀ z ∈ S, DifferentiableAt ℂ Φ z)
    (hΦ2 : ∀ z ∈ S, DifferentiableAt ℂ (deriv Φ) z) :
    ODE.IsSecondOrderLinearODESolOn p₂ p₁ p₀ (fun z ↦ Φ z * g z) S ↔
      ODE.IsSecondOrderLinearODESolOn p₂ (fun z ↦ p₂ z * (2 * deriv Φ z / Φ z) + p₁ z)
        (fun z ↦ p₂ z * (deriv (deriv Φ) z / Φ z) + p₁ z * (deriv Φ z / Φ z) + p₀ z) g S := by
  have hΦ z hz := And.intro (hΦ1 z hz) (hΦ2 z hz)
  refine ⟨fun hfg z hz ↦ ?_, fun hg z hz ↦ ?_⟩
  · have hg_d z hz : DifferentiableAt ℂ g z ∧ DifferentiableAt ℂ (deriv g) z :=
      have hinv t ht : DifferentiableAt ℂ (fun s ↦ (Φ s)⁻¹) t ∧
          DifferentiableAt ℂ (deriv (fun s ↦ (Φ s)⁻¹)) t :=
        ⟨((hΦ1 t ht).hasDerivAt.fun_inv (hΦ0 t ht)).differentiableAt, ((hΦ2 t ht).fun_div
          ((hΦ1 t ht).fun_pow 2) (pow_ne_zero 2 (hΦ0 t ht))).fun_neg.congr_of_eventuallyEq
          (eventually_of_mem (hS.mem_nhds ht) fun s hs ↦ by
            rw [((hΦ1 s hs).hasDerivAt.fun_inv (hΦ0 s hs)).deriv]; field_simp [hΦ0 s hs])⟩
      have hp := deriv_mul_second hS hinv (fun t ht ↦ ⟨(hfg t ht).1, (hfg t ht).2.1⟩) hz
      have hev : (fun t ↦ (Φ t)⁻¹ * (Φ t * g t)) =ᶠ[𝓝 z] g :=
        eventually_of_mem (hS.mem_nhds hz) fun t ht ↦ by simp [inv_mul_cancel_left₀ (hΦ0 t ht)]
      ⟨hp.1.congr_of_eventuallyEq hev.symm, hp.2.1.congr_of_eventuallyEq hev.symm.deriv⟩
    obtain ⟨_, _, hd1, hd2⟩ := deriv_mul_second hS hΦ hg_d hz; obtain ⟨_, _, heq⟩ := hfg z hz
    rw [hd1, hd2] at heq; refine ⟨(hg_d z hz).1, (hg_d z hz).2, ?_⟩
    field_simp [hΦ0 z hz]; linear_combination heq
  · obtain ⟨hp1, hp2, hd1, hd2⟩ := deriv_mul_second hS hΦ
      (fun t ht ↦ ⟨(hg t ht).1, (hg t ht).2.1⟩) hz; obtain ⟨_, _, heq⟩ := hg z hz
    refine ⟨hp1, hp2, ?_⟩; rw [hd1, hd2]; field_simp [hΦ0 z hz] at heq; linear_combination heq
private lemma bhe_coeff_algebra {ω₀ : ℝ} (hω : 0 < ω₀) (L_abs m a b Λ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    let c : ℂ := ((Real.sqrt (2 * ω₀) : ℝ) : ℂ); let ρ : ℂ := ((L_abs + 1 / 2 : ℝ) : ℂ)
    let A : ℂ := -((ω₀ : ℂ) * z + ((a * m / ω₀ : ℝ) : ℂ))
    2 * (ρ / z + A) = c * (-(c * z) - ((bhePaperBeta m a ω₀ / Real.sqrt 2 : ℝ) : ℂ) +
        ((bhePaperAlpha L_abs + 1 : ℝ) : ℂ) / (c * z)) ∧
      -(ρ / z ^ 2) - (ω₀ : ℂ) + (ρ / z + A) ^ 2 + (-(((L_abs ^ 2 - 1 / 4 : ℝ) : ℂ) / z ^ 2 +
        ((ω₀ ^ 2 : ℝ) : ℂ) * z ^ 2 + ((2 * m * a : ℝ) : ℂ) * z + ((2 * m * b : ℝ) : ℂ) / z -
        (Λ : ℂ))) = c ^ 2 * (-(((1 / 2 : ℝ) * (bhePaperAlpha L_abs + 2 -
        bhePaperGamma m a ω₀ Λ) : ℝ) : ℂ) + ((-((bhePaperAlpha L_abs + 1) * bhePaperBeta m a ω₀ +
        bhePaperDelta m b ω₀) / (2 * Real.sqrt 2) : ℝ) : ℂ) / (c * z)) := by
  intro c ρ A
  have hc : c = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt ω₀ : ℝ) : ℂ) := by
    dsimp [c]; exact_mod_cast Real.sqrt_mul two_pos.le ω₀
  have h32 : ((ω₀ ^ (3 / 2 : ℝ) : ℝ) : ℂ) = (ω₀ : ℂ) * ((Real.sqrt ω₀ : ℝ) : ℂ) := by
    exact_mod_cast (by rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hω.le (by norm_num)]
                       norm_num : ω₀ ^ (3 / 2 : ℝ) = ω₀ * Real.sqrt ω₀)
  dsimp only [ρ, A]; rw [hc, bhePaperAlpha_def, bhePaperBeta_def, bhePaperGamma_def,
    bhePaperDelta_def]; push_cast; rw [h32]
  constructor <;> (
    field_simp [hz, Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 2 ≠ 0),
      Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt ω₀ ≠ 0),
      Complex.ofReal_ne_zero.mpr hω.ne']; ring_nf
    simp only [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 from by exact_mod_cast Real.sq_sqrt two_pos.le,
      show ((Real.sqrt ω₀ : ℝ) : ℂ) ^ 2 = (ω₀ : ℂ) from by exact_mod_cast Real.sq_sqrt hω.le]
    ring)

/-- Exact gauge equivalence between complexified `(Heun1)` on `S = {z : ℂ | 0 < z.re}` and
`ODE.IsBiconfluentHeunODESolOn`, `R(z) = z^(|L|+1/2) exp(-ω₀ z²/2 - am z/ω₀) y(√(2 ω₀) z)`. -/
theorem complexHeun1_iff_isBiconfluentHeunODESolOn {ω₀ L_abs : ℝ} (hω : 0 < ω₀)
    (m a b Λ : ℝ) (y : ℂ → ℂ) :
    let S : Set ℂ := {z : ℂ | 0 < z.re}
    let R : ℂ → ℂ := fun z ↦ z ^ ((L_abs + 1 / 2 : ℝ) : ℂ) *
      Complex.exp (-((ω₀ / 2 : ℝ) : ℂ) * z ^ 2 - ((a * m / ω₀ : ℝ) : ℂ) * z) *
        y (((Real.sqrt (2 * ω₀) : ℝ) : ℂ) * z)
    let γ_B : ℂ := ((bhePaperAlpha L_abs + 1 : ℝ) : ℂ)
    let δ_B : ℂ := ((bhePaperBeta m a ω₀ / Real.sqrt 2 : ℝ) : ℂ)
    let α_B : ℂ := (((1 / 2 : ℝ) * (bhePaperAlpha L_abs + 2 - bhePaperGamma m a ω₀ Λ) : ℝ) : ℂ)
    let B_B : ℂ := ((-((bhePaperAlpha L_abs + 1) * bhePaperBeta m a ω₀ + bhePaperDelta m b ω₀) /
      (2 * Real.sqrt 2) : ℝ) : ℂ)
    ODE.IsSecondOrderLinearODESolOn (fun _ ↦ 1) (fun _ ↦ 0)
        (fun z ↦ -(((L_abs ^ 2 - 1 / 4 : ℝ) : ℂ) / z ^ 2 + ((ω₀ ^ 2 : ℝ) : ℂ) * z ^ 2 +
          ((2 * m * a : ℝ) : ℂ) * z + ((2 * m * b : ℝ) : ℂ) / z - (Λ : ℂ))) R S ↔
      ODE.IsBiconfluentHeunODESolOn α_B γ_B δ_B B_B y
        ((fun z ↦ ((Real.sqrt (2 * ω₀) : ℝ) : ℂ) * z) '' S) := by
  intro S R γ_B δ_B α_B B_B
  let ρ : ℂ := ((L_abs + 1 / 2 : ℝ) : ℂ); let c : ℂ := ((Real.sqrt (2 * ω₀) : ℝ) : ℂ)
  let Φ : ℂ → ℂ := fun z ↦
    z ^ ρ * Complex.exp (-((ω₀ / 2 : ℝ) : ℂ) * z ^ 2 - ((a * m / ω₀ : ℝ) : ℂ) * z)
  let A : ℂ → ℂ := fun z ↦ -((ω₀ : ℂ) * z + ((a * m / ω₀ : ℝ) : ℂ))
  have hS_open : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hS_slit : S ⊆ Complex.slitPlane := fun _ hz ↦ Complex.slitPlane_eq_union ▸ Or.inl hz
  have hc_pos : 0 < Real.sqrt (2 * ω₀) := Real.sqrt_pos.mpr (by positivity)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hΦ_ne z (hz : z ∈ S) : Φ z ≠ 0 := mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.slitPlane_ne_zero (hS_slit hz)))) (Complex.exp_ne_zero _)
  have hΦ_d1 z (hz : z ∈ S) : HasDerivAt Φ ((ρ / z + A z) * Φ z) z := by
    refine ((Complex.hasStrictDerivAt_cpow_const (hS_slit hz)).hasDerivAt.mul
      ((((hasDerivAt_pow 2 z).const_mul (-((ω₀ / 2 : ℝ) : ℂ))).fun_sub ((hasDerivAt_id'
        z).const_mul ((a * m / ω₀ : ℝ) : ℂ))).cexp)).congr_deriv ?_
    dsimp [Φ, A]; push_cast; rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero (hS_slit hz)),
      Complex.cpow_one, div_eq_mul_inv]; ring
  have hΦ_d2 z (hz : z ∈ S) :
      HasDerivAt (deriv Φ) (((-(ρ / z ^ 2) - (ω₀ : ℂ)) + (ρ / z + A z) ^ 2) * Φ z) z := by
    have hA' : HasDerivAt (fun w ↦ ρ / w + A w) (-(ρ / z ^ 2) - (ω₀ : ℂ)) z :=
      (((hasDerivAt_const z ρ).fun_div (hasDerivAt_id' z) (Complex.slitPlane_ne_zero
        (hS_slit hz))).fun_sub (((hasDerivAt_id' z).const_mul (ω₀ : ℂ)).fun_add
        (hasDerivAt_const z ((a * m / ω₀ : ℝ) : ℂ)))).congr_deriv (by ring)
    exact ((hA'.fun_mul (hΦ_d1 z hz)).congr_of_eventuallyEq (eventually_of_mem (hS_open.mem_nhds hz)
      fun w hw ↦ (hΦ_d1 w hw).deriv)).congr_deriv (by ring)
  have hcoef z (hz : z ∈ S) : 2 * deriv Φ z / Φ z = c * (-(c * z) - δ_B + γ_B / (c * z)) ∧
      deriv (deriv Φ) z / Φ z + (-(((L_abs ^ 2 - 1 / 4 : ℝ) : ℂ) / z ^ 2 + ((ω₀ ^ 2 : ℝ) : ℂ) *
        z ^ 2 + ((2 * m * a : ℝ) : ℂ) * z + ((2 * m * b : ℝ) : ℂ) / z - (Λ : ℂ))) =
        c ^ 2 * (-α_B + B_B / (c * z)) := by
    rw [(hΦ_d1 z hz).deriv, (hΦ_d2 z hz).deriv, ← mul_assoc, mul_div_cancel_right₀ _ (hΦ_ne z hz),
      mul_div_cancel_right₀ _ (hΦ_ne z hz)]
    exact bhe_coeff_algebra hω L_abs m a b Λ (Complex.slitPlane_ne_zero (hS_slit hz))
  have hcS {k : ℝ} (hk : 0 < k) z (hz : z ∈ S) : ((k : ℝ) : ℂ) * z ∈ S := by
    simpa [S, Complex.re_ofReal_mul] using mul_pos hk hz
  have hcinvS u (hu : u ∈ S) : c⁻¹ * u ∈ S := by
    simpa [c, ← Complex.ofReal_inv] using hcS (inv_pos.mpr hc_pos) u hu
  have him_sdiff : ((fun z ↦ c * z) '' S) \ {0} = S := by
    rw [show (fun z ↦ c * z) '' S = S from Set.ext fun u ↦ ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hcS hc_pos z hz,
      fun hu ↦ ⟨c⁻¹ * u, hcinvS u hu, by simp [hc0]⟩⟩, Set.sdiff_singleton_eq_self]
    exact fun h0 ↦ by change (0 : ℝ) < (0 : ℂ).re at h0; simp at h0
  change ODE.IsSecondOrderLinearODESolOn _ _ _ (fun z ↦ Φ z * y (c * z)) S ↔ _
  rw [secondOrder_gauge_mul_iff hS_open hΦ_ne (fun z hz ↦ (hΦ_d1 z hz).differentiableAt)
    (fun z hz ↦ (hΦ_d2 z hz).differentiableAt), ODE.isBiconfluentHeunODESolOn_def, him_sdiff]
  refine ⟨fun hg ↦ (ODE.isSecondOrderLinearODESolOn_mul_left_iff (m := fun _ ↦ c ^ 2)
      (fun _ _ ↦ pow_ne_zero 2 hc0)).mp fun u hu ↦ ?_, fun hy z hz ↦ ?_⟩
  · obtain ⟨hy1, hy2, heq⟩ := ((ODE.isSecondOrderLinearODESolOn_comp_const_mul hS_open
      (inv_ne_zero hc0) (S := S) hcinvS hg).congr (y₂ := y) hS_open fun u _ ↦
        congrArg y (mul_inv_cancel_left₀ hc0 u)) u hu
    obtain ⟨h1, h0⟩ := hcoef (c⁻¹ * u) (hcinvS u hu)
    rw [mul_inv_cancel_left₀ hc0 u] at h1 h0; simp only [one_mul, zero_mul, add_zero] at heq ⊢
    rw [h1, h0] at heq; exact ⟨hy1, hy2, by
      rw [show c ^ 2 * 1 = 1 / c⁻¹ ^ 2 by field_simp [hc0], show c ^ 2 * (-u - δ_B + γ_B / u) =
        c * (-u - δ_B + γ_B / u) / c⁻¹ by field_simp [hc0]]; exact heq⟩
  · obtain ⟨hg1, hg2, heq⟩ := ODE.isSecondOrderLinearODESolOn_comp_const_mul hS_open hc0 (S := S)
      (hcS hc_pos) hy z hz
    obtain ⟨h1, h0⟩ := hcoef z hz; simp only [one_mul, zero_mul, add_zero] at heq ⊢
    exact ⟨hg1, hg2, by rw [h1, h0]; convert congrArg (c ^ 2 * ·) heq using 1 <;>
      [field_simp [hc0]; rw [mul_zero]]⟩

/-! ### 3. Exact `a = 0, b = 0` Reduction (`Eqs. (Heun4)`–`(Heun5)`) -/

/-- Normalized harmonic-oscillator radial wavefunction `R(r) = √r · φ_{n_r}^{(|L|)}(ω₀ r²)`
(`Eq. (Heun5)`). -/
def srHarmonicRadial (ω₀ L_abs : ℝ) (n_r : ℕ) (r : ℝ) : ℝ :=
  r ^ (1 / 2 : ℝ) * Real.laguerreFun L_abs n_r (ω₀ * r ^ 2)
theorem srHarmonicRadial_def (ω₀ L_abs : ℝ) (n_r : ℕ) (r : ℝ) :
    srHarmonicRadial ω₀ L_abs n_r r = r ^ (1 / 2 : ℝ) * Real.laguerreFun L_abs n_r (ω₀ * r ^ 2) :=
  srHarmonicRadial.eq_1 _ _ _ _

/-- Explicit expansion matching `Eq. (Heun5)` in terms of `Polynomial.unitLaguerrePoly`. -/
theorem srHarmonicRadial_eq_unitLaguerrePoly {ω₀ : ℝ} (hω : 0 < ω₀) (L_abs : ℝ) (n_r : ℕ)
    {r : ℝ} (hr : 0 < r) : srHarmonicRadial ω₀ L_abs n_r r =
      (Polynomial.unitLaguerrePoly L_abs n_r).eval (ω₀ * r ^ 2) * ω₀ ^ (L_abs / 2) *
        r ^ (L_abs + 1 / 2) * Real.exp (-ω₀ * r ^ 2 / 2) := by
  rw [srHarmonicRadial_def, Real.laguerreFun_def, Real.mul_rpow hω.le (sq_nonneg r),
    show (r ^ 2) ^ (L_abs / 2) = r ^ L_abs by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; ring_nf,
    show -(ω₀ * r ^ 2) / 2 = -ω₀ * r ^ 2 / 2 by ring]
  have hpow : r ^ (1 / 2 : ℝ) * r ^ L_abs = r ^ (L_abs + 1 / 2) := by
    rw [← Real.rpow_add hr, add_comm]
  linear_combination (Polynomial.unitLaguerrePoly L_abs n_r).eval (ω₀ * r ^ 2) *
    ω₀ ^ (L_abs / 2) * Real.exp (-ω₀ * r ^ 2 / 2) * hpow

/-- `srHarmonicRadial` is `C^∞` on `(0, ∞)`. -/
theorem contDiffOn_srHarmonicRadial {ω₀ : ℝ} (hω : 0 < ω₀) (L_abs : ℝ) (n_r : ℕ) :
    ContDiffOn ℝ ∞ (srHarmonicRadial ω₀ L_abs n_r) (Ioi 0) := fun r hr ↦ by
  have hp : ContDiff ℝ ∞ (fun t : ℝ ↦ (Polynomial.unitLaguerrePoly L_abs n_r).eval t) := by
    induction Polynomial.unitLaguerrePoly L_abs n_r using Polynomial.induction_on' with
    | add _ _ hp hq => simpa using hp.add hq
    | monomial n _ => simpa using contDiff_const.mul (contDiff_id.pow n)
  exact ((((hp.contDiffAt.comp r (contDiffAt_const.mul (contDiffAt_id.pow 2))).mul
    contDiffAt_const).mul (Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp hr).ne')).mul
    (Real.contDiff_exp.contDiffAt.comp r ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const
      2))).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun t ht ↦
      srHarmonicRadial_eq_unitLaguerrePoly hω L_abs n_r ht) |>.contDiffWithinAt
private lemma srHarmonicRadial_sq_eq_weight {ω₀ : ℝ} (hω : 0 < ω₀) (L_abs : ℝ) (n_r : ℕ)
    {r : ℝ} (hr : 0 < r) : srHarmonicRadial ω₀ L_abs n_r r ^ 2 = (1 / (2 * ω₀)) * ((2 * ω₀ * r) *
      (laguerreWeight L_abs (ω₀ * r ^ 2) *
        ((Polynomial.unitLaguerrePoly L_abs n_r).eval (ω₀ * r ^ 2) ^ 2))) := by
  rw [srHarmonicRadial_def, mul_pow, ← Real.rpow_natCast (r ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul hr.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one,
    Real.laguerreFun_eq_eval_mul_sqrt_laguerreWeight _ _ (by positivity), mul_pow,
    Real.sq_sqrt (laguerreWeight_nonneg L_abs (by positivity))]; field_simp [hω.ne']
private lemma srHarmonicRadial_map_props {ω₀ : ℝ} (hω : 0 < ω₀) :
    (fun r : ℝ ↦ ω₀ * r ^ 2) '' Ioi 0 = Ioi 0 ∧
    (∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun r : ℝ ↦ ω₀ * r ^ 2) (2 * ω₀ * r) (Ioi 0) r) ∧
    MonotoneOn (fun r : ℝ ↦ ω₀ * r ^ 2) (Ioi 0) :=
  ⟨ext fun t ↦ ⟨fun ⟨_, hr, h⟩ ↦ h ▸ mul_pos hω (sq_pos_of_pos hr), fun ht ↦ ⟨Real.sqrt (t / ω₀),
    Real.sqrt_pos.mpr (div_pos ht hω), by
      dsimp; rw [Real.sq_sqrt (div_pos ht hω).le]; field_simp [hω.ne']⟩⟩,
    fun r _ ↦ (((hasDerivAt_pow 2 r).const_mul ω₀).congr_deriv (by ring)).hasDerivWithinAt,
    fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [mem_Ioi.mp hx, mem_Ioi.mp hy]) hxy) hω.le⟩

/-- Square-integrability of `srHarmonicRadial` on `(0, ∞)` when `-1 < L_abs`. -/
theorem integrableOn_sq_srHarmonicRadial {ω₀ L_abs : ℝ} (hω : 0 < ω₀) (hL : -1 < L_abs)
    (n_r : ℕ) : IntegrableOn (fun r ↦ srHarmonicRadial ω₀ L_abs n_r r ^ 2) (Ioi 0) := by
  obtain ⟨him, hd, hm⟩ := srHarmonicRadial_map_props hω
  have hmem := (Polynomial.memLp_unitLaguerrePoly hL n_r).integrable_sq
  rw [MeasureTheory.integrable_laguerreMeasure_iff hL] at hmem
  exact ((integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm
    (fun t ↦ laguerreWeight L_abs t * (Polynomial.unitLaguerrePoly L_abs n_r).eval t ^ 2)).mp
    (by simpa [him, ← sq] using hmem) |>.smul (1 / (2 * ω₀))).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      (srHarmonicRadial_sq_eq_weight hω L_abs n_r hr).symm)

/-- Exact `L²((0, ∞))` norm of `srHarmonicRadial`: `∫_0^∞ R_{n_r}(r)² dr = 1 / (2 ω₀)`. -/
theorem integral_sq_srHarmonicRadial {ω₀ L_abs : ℝ} (hω : 0 < ω₀) (hL : -1 < L_abs)
    (n_r : ℕ) : ∫ r in Ioi (0 : ℝ), srHarmonicRadial ω₀ L_abs n_r r ^ 2 = 1 / (2 * ω₀) := by
  obtain ⟨him, hd, hm⟩ := srHarmonicRadial_map_props hω
  have hint := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm
    (fun t ↦ laguerreWeight L_abs t * (Polynomial.unitLaguerrePoly L_abs n_r).eval t ^ 2)
  have hnorm := Polynomial.integral_unitLaguerrePoly_mul_laguerreMeasure hL n_r n_r
  simp only [↓reduceIte, MeasureTheory.integral_laguerreMeasure_eq_setIntegral_Ioi hL,
    smul_eq_mul, ← sq] at hnorm; simp only [smul_eq_mul] at hint
  rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ srHarmonicRadial_sq_eq_weight hω L_abs
    n_r hr, integral_const_mul, ← hint, him, hnorm, mul_one]
private lemma srHarmonicRadial_ode_core {ω₀ : ℝ} (hω : 0 < ω₀) (L_abs : ℝ) (n_r : ℕ)
    {r : ℝ} (hr : 0 < r) : let R := srHarmonicRadial ω₀ L_abs n_r;
    deriv (deriv R) r - ((L_abs ^ 2 - 1 / 4) / r ^ 2 + ω₀ ^ 2 * r ^ 2 -
      2 * ω₀ * (2 * (n_r : ℝ) + L_abs + 1)) * R r = 0 := by
  intro R
  let φ' x := (L_abs / (2 * x) - 1 / 2) * Real.laguerreFun L_abs n_r x +
    (Polynomial.unitLaguerrePoly L_abs n_r).derivative.eval x *
      x ^ (L_abs / 2) * Real.exp (-x / 2)
  have harg s : HasDerivAt (fun x : ℝ ↦ ω₀ * x ^ 2) (2 * ω₀ * s) s :=
    ((hasDerivAt_pow 2 s).const_mul ω₀).congr_deriv (by ring)
  have hhalf (t : ℝ) (ht : 0 < t) : t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) / t := by
    rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub ht, Real.rpow_one]
  have hd1 s (hs : 0 < s) : HasDerivAt R (s ^ (-(1 / 2 : ℝ)) * ((1 / 2) *
      Real.laguerreFun L_abs n_r (ω₀ * s ^ 2) + 2 * (ω₀ * s ^ 2 * φ' (ω₀ * s ^ 2)))) s := by
    refine ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hs.ne')).mul
      ((Real.hasDerivAt_laguerreFun L_abs n_r (by positivity)).comp s (harg s))).congr_deriv ?_
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, hhalf s hs]
    dsimp [φ']; field_simp [hω.ne', hs.ne']
  rw [(((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hr.ne')).mul
    ((((Real.hasDerivAt_laguerreFun L_abs n_r (by positivity)).comp r (harg r)).const_mul
      (1 / 2)).fun_add (((Real.laguerreFun_sturmLiouville_ode L_abs n_r
      (by positivity)).comp r (harg r)).const_mul 2))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun s hs ↦ (hd1 s hs).deriv)).deriv,
    show r ^ (-(1 / 2 : ℝ) - 1) = r ^ (1 / 2 : ℝ) / r ^ 2 by
      rw [show -(1 / 2 : ℝ) - 1 = 1 / 2 - 2 by norm_num, Real.rpow_sub hr]; norm_cast, hhalf r hr]
  dsimp [R, srHarmonicRadial]; field_simp [hω.ne', hr.ne']; ring

/-- Exact eigenfunction check (`Eq. (Heun5)`): for `a = 0, b = 0` and quantized `Λ`,
`srHarmonicRadial` solves `Eq. (Heun1)` on `(0, ∞)`. -/
theorem srHarmonicRadial_solves_heun1 {α Ω : ℝ} (_ : α ≠ 0) (hΩ : Ω ≠ 0) (m ℓ k_z : ℝ)
    {E : ℝ} (hE : E ≠ 0) (n_r : ℕ)
    (hquant : heunLambda α Ω m 0 0 ℓ k_z E = 2 * |Ω * E| * (2 * (n_r : ℝ) + |ℓ / α| + 1))
    {r : ℝ} (hr : 0 < r) :
    heun1Residual α Ω m 0 0 ℓ k_z E (srHarmonicRadial (|Ω * E|) (|ℓ / α|) n_r) r = 0 := by
  rw [heun1Residual_def, show heunOmegaTilde Ω E 0 = |Ω * E| by
      rw [heunOmegaTilde_def]; simp [← mul_pow, Real.sqrt_sq_eq_abs],
    show heunLAbs α ℓ 0 = |ℓ / α| by rw [heunLAbs_def]; simp [Real.sqrt_sq_eq_abs], hquant]
  simp only [mul_zero, zero_mul, zero_div, add_zero]
  exact srHarmonicRadial_ode_core (abs_pos.mpr (mul_ne_zero hΩ hE)) (|ℓ / α|) n_r hr

/-- `Complex.kummerM` ODE bridge for `Eq. (Heun4)` (`a = 0, b = 0`): `y(u) = M(a_K, b_K, u²/2)`
satisfies the `a = 0, b = 0` biconfluent Heun equation on any set `S \ {0}`. -/
theorem kummerM_biconfluent_ode {ω₀ L_abs : ℝ} (hω : 0 < ω₀) (_ : 0 ≤ L_abs) (Λ : ℝ)
    (S : Set ℂ) :
    let a_K : ℂ := ((1 / 2 + L_abs / 2 - Λ / (4 * ω₀) : ℝ) : ℂ)
    let b_K : ℂ := ((1 + L_abs : ℝ) : ℂ)
    let y_K : ℂ → ℂ := fun u ↦ Complex.kummerM a_K b_K (u ^ 2 / 2)
    ODE.IsBiconfluentHeunODESolOn (((L_abs + 1 - Λ / (2 * ω₀) : ℝ) : ℂ))
      (((2 * L_abs + 1 : ℝ) : ℂ)) 0 0 y_K S := by
  intro a_K b_K y_K; rw [ODE.isBiconfluentHeunODESolOn_def]
  have hb (n : ℕ) : b_K + n ≠ 0 := by
    dsimp [b_K]; push_cast; exact_mod_cast (by linarith : (0 : ℝ) < 1 + L_abs + n).ne'
  have hsq z : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z :=
    ((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring)
  have hd1 z : HasDerivAt y_K (z * deriv (Complex.kummerM a_K b_K) (z ^ 2 / 2)) z :=
    (((Complex.analyticOnNhd_kummerM a_K hb _ (mem_univ _)).differentiableAt.hasDerivAt).comp z
      (hsq z)).congr_deriv (by ring)
  have hd2 (u : ℂ) : HasDerivAt (deriv y_K) (deriv (Complex.kummerM a_K b_K) (u ^ 2 / 2) +
      u ^ 2 * deriv (deriv (Complex.kummerM a_K b_K)) (u ^ 2 / 2)) u :=
    (((hasDerivAt_id' u).mul (((Complex.analyticOnNhd_kummerM a_K hb).deriv _
      (mem_univ _)).differentiableAt.hasDerivAt.comp u (hsq u))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (hd1 z).deriv)).congr_deriv (by simp; ring)
  intro u hu; refine ⟨(hd1 u).differentiableAt, (hd2 u).differentiableAt, ?_⟩
  rw [(hd1 u).deriv, (hd2 u).deriv]
  have hα : ((L_abs + 1 - Λ / (2 * ω₀) : ℝ) : ℂ) = 2 * a_K := by
    dsimp [a_K]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hω.ne']; ring
  dsimp [y_K]; rw [hα, show ((2 * L_abs + 1 : ℝ) : ℂ) = 2 * b_K - 1 by dsimp [b_K]; push_cast; ring]
  field_simp [(mem_sdiff_singleton.mp hu).2]
  linear_combination 2 * u * Complex.kummerM_ode a_K hb (u ^ 2 / 2)

/-- Polynomial Kummer-Laguerre identity (`Eqs. (Heun4)`–`(Heun5)`): `M(-n, α + 1, t)` equals
`(n! · Γ(α + 1) / Γ(n + α + 1)) * L_n^{(α)}(t)`. -/
theorem kummerM_neg_nat_eq_genLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) (t : ℝ) :
    Complex.kummerM (-(n : ℂ)) (((α + 1 : ℝ) : ℂ)) (t : ℂ) =
      (((Nat.factorial n : ℝ) * Real.Gamma (α + 1) / Real.Gamma (n + α + 1) *
        (Polynomial.genLaguerre ℝ α n).eval t : ℝ) : ℂ) := by
  have hb (m : ℕ) : ((α + 1 : ℝ) : ℂ) + m ≠ 0 := by
    push_cast; exact_mod_cast (by linarith : (0 : ℝ) < α + 1 + m).ne'
  have hpn0 (k m : ℕ) (h : k < m) : (ascPochhammer ℂ m).eval (-(k : ℂ)) = 0 := by
    induction m with | zero => omega | succ m ih =>
      rw [ascPochhammer_succ_eval]
      if hlt : k < m then rw [ih hlt, zero_mul] else rw [show k = m by omega]; simp
  have hpnl (m : ℕ) (hm : m ≤ n) : (ascPochhammer ℂ m).eval (-(n : ℂ)) * ((n - m).factorial : ℂ) =
      (-1 : ℂ) ^ m * (n.factorial : ℂ) := by
    induction m with | zero => simp | succ m ih =>
      have h0 := ih (by omega)
      rw [show n - m = n - (m + 1) + 1 by omega, Nat.factorial_succ] at h0
      rw [ascPochhammer_succ_eval, show -(n : ℂ) + m = -((n - m : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega)]; ring, show n - m = n - (m + 1) + 1 by omega]
      push_cast at h0 ⊢; linear_combination -h0
  have hpg (m : ℕ) : (ascPochhammer ℂ m).eval (((α + 1 : ℝ) : ℂ)) * (Real.Gamma (α + 1) : ℂ) =
      (Real.Gamma (m + α + 1) : ℂ) := by
    induction m with | zero => simp | succ m ih =>
      have hΓ := Real.Gamma_add_one (show (m : ℝ) + α + 1 ≠ 0 by linarith)
      rw [ascPochhammer_succ_eval, mul_assoc, mul_comm _ (Real.Gamma _ : ℂ), ← mul_assoc, ih]
      exact_mod_cast (show Real.Gamma (m + α + 1) * (α + 1 + m) = Real.Gamma ((m + 1 : ℕ) + α + 1)
        by rw [show ((m + 1 : ℕ) : ℝ) + α + 1 = (m + α + 1) + 1 by push_cast; ring, hΓ]; ring)
  rw [← (Complex.hasSum_kummerM (-(n : ℂ)) hb (t : ℂ)).tsum_eq, tsum_eq_sum (s := Finset.range
    (n + 1)) (fun m hm ↦ by rw [Finset.mem_range, not_lt] at hm; rw [hpn0 n m hm, zero_div,
    zero_mul]), Polynomial.genLaguerre_eval_eq_sum_gamma hα n t]
  push_cast [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hΓ x (hx : 0 < x) : (Real.Gamma x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
  have hp2 := hpg m; push_cast at hp2
  have hfnm : ((n - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [eq_div_of_mul_eq hfnm (hpnl m hmn), eq_div_of_mul_eq (hΓ (α + 1) (by linarith)) hp2]
  field_simp [hΓ (α + 1) (by linarith), hΓ (n + α + 1) (by linarith), hΓ (m + α + 1) (by linarith),
    hfnm, (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne' : (m.factorial : ℂ) ≠ 0)]; ring

/-!
### 4. Refutations of `(Heun6-1)` and `(Heun6)`, Non-Vacuity, Sharp Repair & `(Heun7)` Breakdown
-/

/-- Exact Section 3 standing + local polynomial-solution predicate (`Eqs. (Heun1)`–`(Heun6)`). -/
def IsHeun3PolynomialSolution (α Ω m a b ℓ k_z E : ℝ) (n_r : ℕ) (R : ℝ → ℝ) : Prop :=
  0 < α ∧ Ω ≠ 0 ∧ 0 < m ∧ E ≠ 0 ∧ 0 < heunOmegaTilde Ω E a ∧
  (∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree = 2 * n_r ∧ ∀ r ∈ Ioi (0 : ℝ),
    R r = r ^ (heunLAbs α ℓ b + 1 / 2) *
      Real.exp (-(heunOmegaTilde Ω E a / 2) * r ^ 2 - (a * m / heunOmegaTilde Ω E a) * r) *
      P.eval (Real.sqrt (heunOmegaTilde Ω E a) * r)) ∧
  ContDiffOn ℝ 2 R (Ioi 0) ∧ IntegrableOn (fun r ↦ R r ^ 2) (Ioi 0) ∧
  ∀ r ∈ Ioi (0 : ℝ), heun1Residual α Ω m a b ℓ k_z E R r = 0
theorem isHeun3PolynomialSolution_def (α Ω m a b ℓ k_z E : ℝ) (n_r : ℕ) (R : ℝ → ℝ) :
    IsHeun3PolynomialSolution α Ω m a b ℓ k_z E n_r R =
      (0 < α ∧ Ω ≠ 0 ∧ 0 < m ∧ E ≠ 0 ∧ 0 < heunOmegaTilde Ω E a ∧
      (∃ P : ℝ[X], P ≠ 0 ∧ P.natDegree = 2 * n_r ∧ ∀ r ∈ Ioi (0 : ℝ),
        R r = r ^ (heunLAbs α ℓ b + 1 / 2) *
          Real.exp (-(heunOmegaTilde Ω E a / 2) * r ^ 2 - (a * m / heunOmegaTilde Ω E a) * r) *
          P.eval (Real.sqrt (heunOmegaTilde Ω E a) * r)) ∧
      ContDiffOn ℝ 2 R (Ioi 0) ∧ IntegrableOn (fun r ↦ R r ^ 2) (Ioi 0) ∧
      ∀ r ∈ Ioi (0 : ℝ), heun1Residual α Ω m a b ℓ k_z E R r = 0) :=
  IsHeun3PolynomialSolution.eq_1 _ _ _ _ _ _ _ _ _ _

private lemma contDiffOn_rpow_exp_quad (p A B : ℝ) :
    ContDiffOn ℝ 2 (fun r : ℝ ↦ r ^ p * Real.exp (-A * r ^ 2 - B * r)) (Ioi 0) := fun r hr ↦
  ((Real.contDiffAt_rpow_const_of_ne (mem_Ioi.mp hr).ne').mul (Real.contDiff_exp.contDiffAt.comp r
    (((contDiffAt_const.mul (contDiffAt_id.pow 2))).sub
      (contDiffAt_const.mul contDiffAt_id)))).contDiffWithinAt
private lemma hasDeriv2_rpow_exp_quad (p A B : ℝ) :
    let Φ : ℝ → ℝ := fun s ↦ s ^ p * Real.exp (-A * s ^ 2 - B * s)
    (∀ s > 0, HasDerivAt Φ ((p / s - 2 * A * s - B) * Φ s) s) ∧ (∀ r > 0, HasDerivAt (deriv Φ)
      ((-(p / r ^ 2) - 2 * A + (p / r - 2 * A * r - B) ^ 2) * Φ r) r) := by
  intro Φ
  have h1 (s : ℝ) (hs : 0 < s) : HasDerivAt Φ ((p / s - 2 * A * s - B) * Φ s) s := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).fun_mul (((hasDerivAt_pow 2 s).const_mul
      (-A)).fun_sub ((hasDerivAt_id' s).const_mul B)).exp).congr_deriv ?_
    dsimp [Φ]; rw [Real.rpow_sub hs, Real.rpow_one]; field_simp [hs.ne']; ring
  refine ⟨h1, fun r hr ↦ ?_⟩
  have hpre : HasDerivAt (fun s ↦ p / s - 2 * A * s - B) (-(p / r ^ 2) - 2 * A) r :=
    (((hasDerivAt_const r p).div (hasDerivAt_id' r) hr.ne').fun_sub
      ((hasDerivAt_id' r).const_mul (2 * A))).fun_sub (hasDerivAt_const r B) |>.congr_deriv
      (by field_simp [hr.ne']; ring)
  exact ((hpre.fun_mul (h1 r hr)).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hr)
    fun s hs ↦ (h1 s hs).deriv)).congr_deriv (by ring)
private lemma heun3_witness_sol :
    IsHeun3PolynomialSolution (1 / 2) (2 / 3) (25 / 6) 4 (-2) 0 0 (9 / 2) 0
      (fun r ↦ r ^ (5 / 2 : ℝ) * Real.exp (-(5 / 2 : ℝ) * r ^ 2 - (10 / 3 : ℝ) * r)) := by
  have hOm : heunOmegaTilde (2 / 3) (9 / 2) 4 = 5 := by
    rw [heunOmegaTilde_def, show (2 / 3 : ℝ) ^ 2 * (9 / 2) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hL : heunLAbs (1 / 2) 0 (-2) = 2 := by
    rw [heunLAbs_def, show (0 / (1 / 2 : ℝ)) ^ 2 + (-2) ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by rw [hOm]; norm_num,
    ⟨1, one_ne_zero, by simp, fun r _ ↦ by rw [hOm, hL]; simp only [eval_one, mul_one]; norm_num⟩,
    contDiffOn_rpow_exp_quad (5 / 2) (5 / 2) (10 / 3), ?_, fun r hr ↦ ?_⟩
  · refine (integrableOn_rpow_mul_exp_neg_mul_sq (s := 5) (b := 5) (by norm_num)
      (by norm_num)).mono' (((contDiffOn_rpow_exp_quad _ _ _).continuousOn.pow 2)
        |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← Real.rpow_natCast (r ^ (5 / 2 : ℝ)) 2,
      ← Real.rpow_mul hr0.le, show (5 / 2 : ℝ) * (2 : ℕ) = 5 by norm_num, ← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith))
      (Real.rpow_nonneg hr0.le 5)
  · rw [heun1Residual_def, (hasDeriv2_rpow_exp_quad (5 / 2) (5 / 2) (10 / 3)).2 r hr |>.deriv,
      hOm, hL, show heunLambda (1 / 2) (2 / 3) (25 / 6) 4 (-2) 0 0 (9 / 2) = 170 / 9 by
        rw [heunLambda_def]; norm_num]; field_simp [hr.ne']; ring

/-- Non-vacuity witness for all standing and local hypotheses of Section 3 (`Eqs. (Heun1)`–
`(Heun6)`), with `0 < α < 1`, `a ≠ 0`, `b ≠ 0`, and `n_r = 0`. -/
theorem section3_standing_hypotheses_nonvacuous :
    ∃ α Ω m a b ℓ k_z E n_r R, IsHeun3PolynomialSolution α Ω m a b ℓ k_z E n_r R ∧
      0 < α ∧ α < 1 ∧ a ≠ 0 ∧ b ≠ 0 :=
  ⟨1 / 2, 2 / 3, 25 / 6, 4, -2, 0, 0, 9 / 2, 0, _, heun3_witness_sol,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Refutation of `Eq. (Heun6-1)` (`main.tex:549-551`) under standard Lean axioms only. -/
theorem heun6_1_false :
    ¬ (∀ α Ω m a b ℓ k_z E n_r R, IsHeun3PolynomialSolution α Ω m a b ℓ k_z E n_r R →
      heunLambda α Ω m a b ℓ k_z E =
        2 * |Ω * E| * Real.sqrt (1 + a ^ 2 / (Ω ^ 2 * E ^ 2)) *
          (2 * (n_r : ℝ) + heunLAbs α ℓ b + 1)) := by
  intro h; have h1 := h _ _ _ _ _ _ _ _ _ _ heun3_witness_sol
  rw [heunLambda_def, heunLAbs_def, show 1 + 4 ^ 2 / ((2 / 3 : ℝ) ^ 2 * (9 / 2) ^ 2) =
    (5 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (0 / (1 / 2 : ℝ)) ^ 2 + (-2) ^ 2 = (2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at h1; norm_num at h1

/-- Refutation of `Eq. (Heun6)` (`main.tex:555-558`) under standard Lean axioms only. -/
theorem heun6_false :
    ¬ (∀ α Ω m a b ℓ k_z E n_r R, IsHeun3PolynomialSolution α Ω m a b ℓ k_z E n_r R →
      E ^ 2 - 2 * (ℓ / α) * Ω * E - (k_z ^ 2 + m ^ 2 + 2 * a * b) =
        2 * |Ω * E| * Real.sqrt (1 + a ^ 2 / (Ω ^ 2 * E ^ 2)) *
          (2 * (n_r : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + b ^ 2) + 1)) :=
  fun h ↦ heun6_1_false fun α Ω m a b ℓ k_z E n_r R hs ↦ by
    rw [heunLambda_def, heunLAbs_def]; exact h α Ω m a b ℓ k_z E n_r R hs

/-- Sharp repair of `(Heun6-1)`–`(Heun6)`: any nonzero polynomial `Heun3` solution of `(Heun1)`
satisfies `Λ = 2 Ω̃ (deg P + |L| + 1) - a² m² / Ω̃²` (recovering the exact `-a² m² / Ω̃²` shift),
and `(2 |L| + 1) a m + 2 b m Ω̃ = 0` when `P = 1`. -/
theorem heun3_polynomial_necessary_condition {α Ω m a b ℓ k_z E : ℝ}
    (hω : 0 < heunOmegaTilde Ω E a) {P : ℝ[X]} (hP : P ≠ 0) {R : ℝ → ℝ}
    (hR : ∀ r ∈ Ioi (0 : ℝ), R r = r ^ (heunLAbs α ℓ b + 1 / 2) *
      Real.exp (-(heunOmegaTilde Ω E a / 2) * r ^ 2 - (a * m / heunOmegaTilde Ω E a) * r) *
      P.eval (Real.sqrt (heunOmegaTilde Ω E a) * r))
    (hODE : ∀ r ∈ Ioi (0 : ℝ), heun1Residual α Ω m a b ℓ k_z E R r = 0) :
    heunLambda α Ω m a b ℓ k_z E =
      2 * heunOmegaTilde Ω E a * ((P.natDegree : ℝ) + heunLAbs α ℓ b + 1) -
        a ^ 2 * m ^ 2 / heunOmegaTilde Ω E a ^ 2 ∧
    (P = 1 → (2 * heunLAbs α ℓ b + 1) * a * m + 2 * b * m * heunOmegaTilde Ω E a = 0) := by
  let ω₀ := heunOmegaTilde Ω E a; let L_abs := heunLAbs α ℓ b
  let Λ := heunLambda α Ω m a b ℓ k_z E; let sω := Real.sqrt ω₀
  have hsω_pos : 0 < sω := Real.sqrt_pos.mpr hω; have hsω2 : sω ^ 2 = ω₀ := Real.sq_sqrt hω.le
  let q : ℝ[X] := C ω₀ * X * P.derivative.derivative +
    (C ((2 * L_abs + 1) * ω₀) - C (2 * ω₀) * X ^ 2 - C (2 * a * m / sω) * X) * P.derivative +
    (C (Λ + a ^ 2 * m ^ 2 / ω₀ ^ 2 - 2 * (L_abs + 1) * ω₀) * X -
      C ((2 * L_abs + 1) * a * m / sω + 2 * b * m * sω)) * P
  have hroot_r r (hr : r ∈ Ioi (0 : ℝ)) : q.IsRoot (sω * r) := by
    have hr0 : 0 < r := mem_Ioi.mp hr
    let Φ : ℝ → ℝ := fun s ↦ s ^ (L_abs + 1 / 2) * Real.exp (-(ω₀ / 2) * s ^ 2 - (a * m / ω₀) * s)
    have hΦ := hasDeriv2_rpow_exp_quad (L_abs + 1 / 2) (ω₀ / 2) (a * m / ω₀)
    have hΦ1 : deriv Φ r =
        ((L_abs + 1 / 2) / r - 2 * (ω₀ / 2) * r - a * m / ω₀) * Φ r := (hΦ.1 r hr0).deriv
    have hΦ2 : deriv (deriv Φ) r = (-((L_abs + 1 / 2) / r ^ 2) - 2 * (ω₀ / 2) +
        ((L_abs + 1 / 2) / r - 2 * (ω₀ / 2) * r - a * m / ω₀) ^ 2) * Φ r := (hΦ.2 r hr0).deriv
    have hg1 s : HasDerivAt (fun t ↦ P.eval (sω * t)) (sω * P.derivative.eval (sω * s)) s :=
      ((P.hasDerivAt (sω * s)).comp s ((hasDerivAt_id' s).const_mul sω)).congr_deriv (by ring)
    have hg2 s : HasDerivAt (deriv fun t ↦ P.eval (sω * t))
        (sω ^ 2 * P.derivative.derivative.eval (sω * s)) s :=
      (((P.derivative.hasDerivAt (sω * s)).comp s ((hasDerivAt_id' s).const_mul sω)).const_mul sω
        |>.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hg1 t).deriv)).congr_deriv (by ring)
    obtain ⟨_, _, _, hd2⟩ := deriv_mul_second isOpen_Ioi
      (fun s hs ↦ ⟨(hΦ.1 s hs).differentiableAt, (hΦ.2 s hs).differentiableAt⟩)
      (fun s _ ↦ ⟨(hg1 s).differentiableAt, (hg2 s).differentiableAt⟩) hr
    have heqR : R =ᶠ[𝓝 r] fun s ↦ Φ s * P.eval (sω * s) :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hr) hR
    have hΦ_ne : Φ r ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos hr0 _).ne' (Real.exp_ne_zero _)
    have hR_r : R r = Φ r * P.eval (sω * r) := hR r hr
    have hd2' : deriv (deriv R) r = deriv (deriv Φ) r * P.eval (sω * r) +
        2 * deriv Φ r * (sω * P.derivative.eval (sω * r)) +
        Φ r * (sω ^ 2 * P.derivative.derivative.eval (sω * r)) := by
      rw [heqR.deriv.deriv_eq, hd2, (hg1 r).deriv, (hg2 r).deriv]
    rw [IsRoot, show q.eval (sω * r) = ((sω * r) / Φ r) * heun1Residual α Ω m a b ℓ k_z E R r by
      rw [heun1Residual_def, hd2', hΦ1, hΦ2, hR_r,
        show heunOmegaTilde Ω E a = ω₀ from rfl, show heunLAbs α ℓ b = L_abs from rfl,
        show heunLambda α Ω m a b ℓ k_z E = Λ from rfl]
      simp only [q, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_pow]
      rw [← hsω2]; field_simp [hsω_pos.ne', hr0.ne', hΦ_ne]; ring, hODE r hr0, mul_zero]
  have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q ((Set.Ioi_infinite 0).mono fun t ht ↦
    by have h := hroot_r (t / sω) (div_pos (mem_Ioi.mp ht) hsω_pos)
       rwa [mul_div_cancel₀ _ hsω_pos.ne'] at h)
  refine ⟨?_, fun hP1 ↦ ?_⟩
  · have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (P.natDegree + 1)) hq0
    have h2d : (X ^ 2 * P.derivative).coeff (P.natDegree + 1) =
        (P.natDegree : ℝ) * P.coeff P.natDegree := by
      rw [coeff_X_pow_mul']; rcases hn : P.natDegree with _ | d'
      · simp
      · simp [coeff_derivative, show d' + 1 + 1 - 2 = d' by omega]; ring
    simp only [q, coeff_zero, sub_mul, mul_assoc, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul,
      h2d, coeff_derivative, coeff_eq_zero_of_natDegree_lt (show P.natDegree < P.natDegree + 1 by
        omega), coeff_eq_zero_of_natDegree_lt (show P.natDegree < P.natDegree + 2 by omega),
      zero_mul, mul_zero, sub_zero, zero_sub, zero_add] at hc
    have hlin0 := (mul_eq_zero.mp (show (Λ + a ^ 2 * m ^ 2 / ω₀ ^ 2 - 2 * ω₀ * ((P.natDegree : ℝ) +
      L_abs + 1)) * P.coeff P.natDegree = 0 by linear_combination hc)).resolve_right
      (P.leadingCoeff_ne_zero.mpr hP)
    change heunLambda α Ω m a b ℓ k_z E = _; linarith
  · have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hq0; subst hP1
    simp only [q, derivative_one, derivative_zero, mul_zero, add_zero, zero_add, mul_one,
      coeff_sub, coeff_C_mul_X, coeff_C_zero, coeff_zero, Nat.zero_ne_one, ↓reduceIte] at hc0
    change (2 * L_abs + 1) * a * m + 2 * b * m * ω₀ = 0
    rw [← hsω2]; field_simp [hsω_pos.ne'] at hc0; linear_combination -hc0

/-- Desingularized collapse of `Eq. (Heun6)` at `a = 0, Ω = 0` via `heunOmegaTilde` to
`Eq. (Heun7)` (`E² - (k_z² + m²) = 0`, `main.tex:577-582`), together with the off-singularity
identity for `Ω ≠ 0, E ≠ 0` and the punctured `(Ω, a) → (0, 0)` and `Ω → 0` (`Ω ≠ 0`) limits of
the literal `(Heun6)` difference. `heun7_coulomb_counterexample` shows `Eq. (Heun7)` fails for the
2D Klein-Gordon Coulomb case (`a = 0, Ω = 0, b ≠ 0`). -/
theorem heun6_collapse_at_zero_a_zero_Omega {α : ℝ} (_hα : α ≠ 0) (m b ℓ k_z E : ℝ) (n_r : ℕ) :
    (heunLambda α 0 m 0 b ℓ k_z E =
        2 * heunOmegaTilde 0 E 0 * (2 * (n_r : ℝ) + heunLAbs α ℓ b + 1) ↔
      E ^ 2 - (k_z ^ 2 + m ^ 2) = 0) ∧
    (∀ {Ω a : ℝ}, Ω ≠ 0 → E ≠ 0 →
      2 * |Ω * E| * Real.sqrt (1 + a ^ 2 / (Ω ^ 2 * E ^ 2)) = 2 * heunOmegaTilde Ω E a) ∧
    (E ≠ 0 → Tendsto (fun p : ℝ × ℝ ↦
        (E ^ 2 - 2 * (ℓ / α) * p.1 * E - (k_z ^ 2 + m ^ 2 + 2 * p.2 * b)) -
          2 * |p.1 * E| * Real.sqrt (1 + p.2 ^ 2 / (p.1 ^ 2 * E ^ 2)) *
            (2 * (n_r : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + b ^ 2) + 1))
      ((𝓝[≠] 0) ×ˢ (𝓝 0)) (𝓝 (E ^ 2 - (k_z ^ 2 + m ^ 2)))) ∧
    (E ≠ 0 → Tendsto (fun w : ℝ ↦
        (E ^ 2 - 2 * (ℓ / α) * w * E - (k_z ^ 2 + m ^ 2)) -
          2 * |w * E| * Real.sqrt (1 + (0 : ℝ) ^ 2 / (w ^ 2 * E ^ 2)) *
            (2 * (n_r : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + b ^ 2) + 1))
      (𝓝[≠] 0) (𝓝 (E ^ 2 - (k_z ^ 2 + m ^ 2)))) := by
  have h_off : ∀ {Ω a : ℝ}, Ω ≠ 0 → E ≠ 0 →
      2 * |Ω * E| * Real.sqrt (1 + a ^ 2 / (Ω ^ 2 * E ^ 2)) = 2 * heunOmegaTilde Ω E a := by
    intro Ω a hΩ hE
    have hsq : (Ω * E) ^ 2 * (1 + a ^ 2 / (Ω ^ 2 * E ^ 2)) = Ω ^ 2 * E ^ 2 + a ^ 2 := by
      rw [mul_pow, mul_add, mul_one,
        mul_div_cancel₀ (a ^ 2) (mul_ne_zero (pow_ne_zero 2 hΩ) (pow_ne_zero 2 hE))]
    rw [heunOmegaTilde_def, mul_assoc 2, ← Real.sqrt_sq_eq_abs (Ω * E),
      ← Real.sqrt_mul (sq_nonneg (Ω * E)), hsq]
  have h_lim : E ≠ 0 → Tendsto (fun p : ℝ × ℝ ↦
      (E ^ 2 - 2 * (ℓ / α) * p.1 * E - (k_z ^ 2 + m ^ 2 + 2 * p.2 * b)) -
        2 * |p.1 * E| * Real.sqrt (1 + p.2 ^ 2 / (p.1 ^ 2 * E ^ 2)) *
          (2 * (n_r : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + b ^ 2) + 1))
    ((𝓝[≠] 0) ×ˢ (𝓝 0)) (𝓝 (E ^ 2 - (k_z ^ 2 + m ^ 2))) := by
    intro hE
    let g : ℝ × ℝ → ℝ := fun p ↦
      (E ^ 2 - 2 * (ℓ / α) * p.1 * E - (k_z ^ 2 + m ^ 2 + 2 * p.2 * b)) -
        2 * heunOmegaTilde p.1 E p.2 *
          (2 * (n_r : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + b ^ 2) + 1)
    have hOm_cont : Continuous (fun p : ℝ × ℝ ↦ heunOmegaTilde p.1 E p.2) := by
      simp_rw [heunOmegaTilde_def]
      exact (((continuous_fst.pow 2).mul (continuous_const (y := E ^ 2))).add
        (continuous_snd.pow 2)).sqrt
    have h1 : Continuous (fun p : ℝ × ℝ ↦ E ^ 2 - 2 * (ℓ / α) * p.1 * E) :=
      (continuous_const (y := E ^ 2)).sub
        (((continuous_const (y := 2 * (ℓ / α))).mul continuous_fst).mul
          (continuous_const (y := E)))
    have h2 : Continuous (fun p : ℝ × ℝ ↦ k_z ^ 2 + m ^ 2 + 2 * p.2 * b) :=
      (continuous_const (y := k_z ^ 2 + m ^ 2)).add
        (((continuous_const (y := 2)).mul continuous_snd).mul (continuous_const (y := b)))
    have h3 : Continuous (fun p : ℝ × ℝ ↦ 2 * heunOmegaTilde p.1 E p.2 *
        (2 * (n_r : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + b ^ 2) + 1)) :=
      ((continuous_const (y := 2)).mul hOm_cont).mul
        (continuous_const (y := 2 * (n_r : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + b ^ 2) + 1))
    have hg_cont : Continuous g := (h1.sub h2).sub h3
    have hg0 : g (0, 0) = E ^ 2 - (k_z ^ 2 + m ^ 2) := by
      change (E ^ 2 - 2 * (ℓ / α) * 0 * E - (k_z ^ 2 + m ^ 2 + 2 * 0 * b)) -
          2 * heunOmegaTilde 0 E 0 * (2 * (n_r : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + b ^ 2) + 1) =
        E ^ 2 - (k_z ^ 2 + m ^ 2)
      rw [heunOmegaTilde_def, show (0 : ℝ) ^ 2 * E ^ 2 + 0 ^ 2 = 0 by ring, Real.sqrt_zero]
      ring
    have h_le : (𝓝[≠] (0 : ℝ)) ×ˢ (𝓝 (0 : ℝ)) ≤ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
    have hne : ∀ᶠ p : ℝ × ℝ in (𝓝[≠] 0) ×ˢ (𝓝 0), p.1 ≠ 0 :=
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).prod_inl (𝓝 0)
    have h_ev : g =ᶠ[(𝓝[≠] 0) ×ˢ (𝓝 0)] fun p : ℝ × ℝ ↦
        (E ^ 2 - 2 * (ℓ / α) * p.1 * E - (k_z ^ 2 + m ^ 2 + 2 * p.2 * b)) -
          2 * |p.1 * E| * Real.sqrt (1 + p.2 ^ 2 / (p.1 ^ 2 * E ^ 2)) *
            (2 * (n_r : ℝ) + Real.sqrt ((ℓ / α) ^ 2 + b ^ 2) + 1) := by
      filter_upwards [hne] with p hp
      dsimp only [g]
      rw [← h_off hp hE]
    exact ((hg_cont.tendsto' (0, 0) (E ^ 2 - (k_z ^ 2 + m ^ 2)) hg0).mono_left h_le).congr' h_ev
  refine ⟨?_, h_off, h_lim, ?_⟩
  · rw [heunLambda_def, show E ^ 2 - 2 * (ℓ / α) * 0 * E - (k_z ^ 2 + m ^ 2 + 2 * 0 * b) =
        E ^ 2 - (k_z ^ 2 + m ^ 2) by ring,
      show 2 * heunOmegaTilde 0 E 0 * (2 * (n_r : ℝ) + heunLAbs α ℓ b + 1) = 0 by
        rw [heunOmegaTilde_def, show (0 : ℝ) ^ 2 * E ^ 2 + 0 ^ 2 = 0 by ring, Real.sqrt_zero]
        ring]
  · intro hE
    have hmap : Tendsto (fun w : ℝ ↦ (w, (0 : ℝ))) (𝓝[≠] 0) ((𝓝[≠] 0) ×ˢ (𝓝 0)) :=
      tendsto_id.prodMk tendsto_const_nhds
    refine ((h_lim hE).comp hmap).congr fun w ↦ ?_
    dsimp only [Function.comp_def]
    ring

/-- Breakdown of `Eq. (Heun7)`: for the pure 2D Klein-Gordon Coulomb case (`a = 0, Ω = 0, b = -1`),
`R(r) = r^(3/2) exp(-2r/3)` is smooth and `L²((0, ∞))`-integrable and solves `Eq. (Heun1)` with
`E = √(5/9)`, giving `E² - (k_z² + m²) = -4/9 ≠ 0` (`Eq. (Exact KG Coulomb energies)`). -/
theorem heun7_coulomb_counterexample :
    let E := Real.sqrt (5 / 9 : ℝ)
    let R : ℝ → ℝ := fun r ↦ r ^ (3 / 2 : ℝ) * Real.exp (-(2 / 3 : ℝ) * r)
    ContDiffOn ℝ 2 R (Ioi 0) ∧ IntegrableOn (fun r ↦ R r ^ 2) (Ioi 0) ∧
      (∀ r ∈ Ioi (0 : ℝ), heun1Residual 1 0 1 0 (-1) 0 0 E R r = 0) ∧
      E ^ 2 - ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ≠ 0 := by
  intro E R
  have hR_eq : R = fun t ↦ t ^ (3 / 2 : ℝ) * Real.exp (-0 * t ^ 2 - (2 / 3 : ℝ) * t) :=
    funext fun t ↦ by simp [R]
  refine ⟨by rw [hR_eq]; exact contDiffOn_rpow_exp_quad (3 / 2) 0 (2 / 3), ?_, fun r hr ↦ ?_,
    by dsimp [E]; rw [Real.sq_sqrt (by norm_num)]; norm_num⟩
  · refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 3) (b := 4 / 3)
      (by norm_num) one_pos (by norm_num)).congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    dsimp only; have hr0 : 0 < r := mem_Ioi.mp hr
    rw [mul_pow, ← Real.rpow_natCast (r ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hr0.le,
      show (3 / 2 : ℝ) * (2 : ℕ) = 3 by norm_num, ← Real.exp_nat_mul, Real.rpow_one]
    congr 2; push_cast; ring
  · rw [heun1Residual_def, hR_eq, (hasDeriv2_rpow_exp_quad (3 / 2) 0 (2 / 3)).2 r hr |>.deriv,
      show heunOmegaTilde 0 E 0 = 0 by rw [heunOmegaTilde_def]; simp,
      show heunLAbs 1 0 (-1) = 1 by rw [heunLAbs_def]; norm_num,
      show heunLambda 1 0 1 0 (-1) 0 0 E = -(4 / 9) by
        rw [heunLambda_def]; dsimp [E]; rw [Real.sq_sqrt (by norm_num)]; norm_num]
    field_simp [hr.ne']; ring

end Papers.arxiv_2208_00171
