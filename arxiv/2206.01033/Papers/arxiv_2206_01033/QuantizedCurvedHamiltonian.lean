module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   extensions of the Kepler-Coulomb potential on the sphere", arXiv:2206.01033,
   https://arxiv.org/abs/2206.01033, DOI: https://doi.org/10.1016/j.aop.2023.169265. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2206_01033.KeplerCoulombSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantized Curved-Space Hamiltonian and Hyperspherical Separation

Formalization under standard Lean axioms of the Euclidean coordinate quantization of the classical
nonlinear constant-curvature Hamiltonian, the ray radial derivative chain rules, the spherical
Casimir–Laplacian decomposition of the squared quantum angular momentum operator, the repaired
radial–angular form of the quantized curved-space Hamiltonian (together with a concrete smooth
counterexample refuting the omitted `1 / r` factor in the literal printed second line), and the
exact hyperspherical separation bridge to `kcRadialSphereOp` from C. Quesne, *Quasi-exactly
solvable extensions of the Kepler–Coulomb potential on the sphere*, Annals of Physics **451**
(2023), 169265 (`arXiv:2206.01033v3`).

## Main declarations

* **Coordinate, angular, and radial differential operators**: `coordPartialDeriv`,
  `coordPartialDeriv_def`, `deformedMomentumOp`, `deformedMomentumOp_def`,
  `quantumAngularMomentumOp`, `quantumAngularMomentumOp_def`, `quantumAngularMomentumSqOp`,
  `quantumAngularMomentumSqOp_def`, `euclideanLaplacianOp`, `euclideanLaplacianOp_def`,
  `radialFirstDerivOp`, `radialFirstDerivOp_def`, `radialSecondDerivOp`, `radialSecondDerivOp_def`,
  `quantizedCurvedHamiltonian`, `quantizedCurvedHamiltonian_def`.
* **Quantization ordering, chain rules, and Casimir–Laplacian decomposition**:
  `coordPartialDeriv_comm`, `sum_deformedMomentumOp_sq_eq`,
  `quantizedCurvedHamiltonian_eq_deformedMomentum_angular`, `mul_radialFirstDerivOp`,
  `sq_mul_radialSecondDerivOp`, `quantumAngularMomentumSqOp_eq_laplacian_radial`,
  `quantizedCurvedHamiltonian_eq_radialAngular`.
* **Counterexample to the omitted `1 / r` factor**:
  `quantizedCurvedHamiltonian_ne_unrepaired_radialAngular`.
* **Hyperspherical separation to `kcRadialSphereOp`**:
  `quantizedCurvedHamiltonian_mul_angularEigenfunction`,
  `quantizedCurvedHamiltonian_radial_sWave`.

## Source correspondence

- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 2:
  quantization prescription `√(1 + λ r²) p_i ↦ -i √(1 + λ r²) ∂/∂x_i` and
  `J_{ij} ↦ Ĵ_{ij} = -i (x_i ∂/∂x_j - x_j ∂/∂x_i)`, `\label{eq:NL-quant}` (`(2.4)`), and
  hyperspherical separation to `\label{eq:SE}` (`(2.5)`).

## Formalization Notes

- In `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 2, line 114
  (second line of `\label{eq:NL-quant}`, Eq. `(2.4)`), the radial first-derivative term is printed
  as `(d - 1 + d λ r²) ∂/∂r`, omitting the factor `1 / r` (which is restored in the radial
  Schrödinger equation `\label{eq:SE}`, Eq. `(2.5)`, on line 126). Theorem
  `quantizedCurvedHamiltonian_ne_unrepaired_radialAngular` exhibits a smooth radial quadratic test
  function at `d = 3`, `λ = -1`, `Q = 1`, and `x = ![1 / 2, 0, 0]` (`r = 1 / 2 ∈ (0, 1)`) for which
  the literal un-divided expression disagrees with `quantizedCurvedHamiltonian`, while
  `quantizedCurvedHamiltonian_eq_radialAngular` proves the exact identity with the `1 / r` factor.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace Papers.arxiv_2206_01033

/-! ### 1. Euclidean Coordinate, Angular Momentum, and Radial Differential Operators -/

/-- Partial derivative `∂u/∂x_i` of a complex-valued wavefunction `u : (Fin d → ℝ) → ℂ` at `x`. -/
noncomputable def coordPartialDeriv {d : ℕ} (i : Fin d) (u : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ u (Function.update x i s)) (x i)

/-- Definitional unfolding of `coordPartialDeriv`. -/
theorem coordPartialDeriv_def {d : ℕ} (i : Fin d) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    coordPartialDeriv i u x = deriv (fun s : ℝ ↦ u (Function.update x i s)) (x i) := by rfl

@[simp] lemma coordPartialDeriv_const {d : ℕ} (i : Fin d) (c : ℂ) (x : Fin d → ℝ) :
    coordPartialDeriv i (fun _ ↦ c) x = 0 := by
  simp [coordPartialDeriv_def]

/-- Quantized curved-space momentum operator `-i √(1 + λ r²) ∂/∂x_i` in units `ℏ = 2 m = 1`. -/
noncomputable def deformedMomentumOp {d : ℕ} (lam : ℝ) (i : Fin d) (u : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  -Complex.I * (√(1 + lam * ∑ k, x k ^ 2) : ℂ) * coordPartialDeriv i u x

/-- Definitional unfolding of `deformedMomentumOp`. -/
theorem deformedMomentumOp_def {d : ℕ} (lam : ℝ) (i : Fin d) (u : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    deformedMomentumOp lam i u x =
      -Complex.I * (√(1 + lam * ∑ k, x k ^ 2) : ℂ) * coordPartialDeriv i u x := by rfl

/-- Quantum angular momentum generator `Ĵ_{ij} = -i (x_i ∂/∂x_j - x_j ∂/∂x_i)`. -/
noncomputable def quantumAngularMomentumOp {d : ℕ} (i j : Fin d) (u : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  -Complex.I * ((x i : ℂ) * coordPartialDeriv j u x - (x j : ℂ) * coordPartialDeriv i u x)

/-- Definitional unfolding of `quantumAngularMomentumOp`. -/
theorem quantumAngularMomentumOp_def {d : ℕ} (i j : Fin d) (u : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    quantumAngularMomentumOp i j u x =
      -Complex.I * ((x i : ℂ) * coordPartialDeriv j u x - (x j : ℂ) * coordPartialDeriv i u x) := by
  rfl

@[simp] lemma quantumAngularMomentumOp_self {d : ℕ} (i : Fin d) (u : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : quantumAngularMomentumOp i i u x = 0 := by
  simp [quantumAngularMomentumOp_def]

/-- Skew-symmetry `Ĵ_{ji} = -Ĵ_{ij}` of the quantum angular momentum generators. -/
theorem quantumAngularMomentumOp_swap {d : ℕ} (i j : Fin d) (u : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    quantumAngularMomentumOp j i u x = -quantumAngularMomentumOp i j u x := by
  rw [quantumAngularMomentumOp_def, quantumAngularMomentumOp_def]; ring

/-- Squared quantum angular momentum Casimir operator `Ĵ² = ∑_{i < j} Ĵ_{ij}²`. -/
noncomputable def quantumAngularMomentumSqOp {d : ℕ} (u : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∑ i, ∑ j with i < j, quantumAngularMomentumOp i j (quantumAngularMomentumOp i j u) x

/-- Definitional unfolding of `quantumAngularMomentumSqOp`. -/
theorem quantumAngularMomentumSqOp_def {d : ℕ} (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    quantumAngularMomentumSqOp u x =
      ∑ i, ∑ j with i < j, quantumAngularMomentumOp i j (quantumAngularMomentumOp i j u) x := by
  rfl

@[simp] lemma quantumAngularMomentumSqOp_const {d : ℕ} (c : ℂ) (x : Fin d → ℝ) :
    quantumAngularMomentumSqOp (fun _ ↦ c) x = 0 := by
  have hzero : ∀ i j : Fin d, quantumAngularMomentumOp i j (fun _ ↦ c) = fun _ ↦ 0 := by
    intro i j; ext y; simp [quantumAngularMomentumOp_def]
  simp [quantumAngularMomentumSqOp_def, hzero, quantumAngularMomentumOp_def]

/-- Euclidean Laplacian `Δ̂ u(x) = ∑_i ∂²u/∂x_i²` on `(Fin d → ℝ) → ℂ`. -/
noncomputable def euclideanLaplacianOp {d : ℕ} (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ i, coordPartialDeriv i (coordPartialDeriv i u) x

/-- Definitional unfolding of `euclideanLaplacianOp`. -/
theorem euclideanLaplacianOp_def {d : ℕ} (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    euclideanLaplacianOp u x = ∑ i, coordPartialDeriv i (coordPartialDeriv i u) x := by rfl

/-- First ray radial derivative `∂u/∂r` at `x : Fin d → ℝ` (`r = √(∑_k x_k²)`). -/
noncomputable def radialFirstDerivOp {d : ℕ} (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ u (fun i ↦ (t / √(∑ k, x k ^ 2)) * x i)) √(∑ k, x k ^ 2)

/-- Definitional unfolding of `radialFirstDerivOp`. -/
theorem radialFirstDerivOp_def {d : ℕ} (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    radialFirstDerivOp u x =
      deriv (fun t : ℝ ↦ u (fun i ↦ (t / √(∑ k, x k ^ 2)) * x i)) √(∑ k, x k ^ 2) := by rfl

/-- Second ray radial derivative `∂²u/∂r²` at `x : Fin d → ℝ` (`r = √(∑_k x_k²)`). -/
noncomputable def radialSecondDerivOp {d : ℕ} (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  deriv (deriv (fun t : ℝ ↦ u (fun i ↦ (t / √(∑ k, x k ^ 2)) * x i))) √(∑ k, x k ^ 2)

/-- Definitional unfolding of `radialSecondDerivOp`. -/
theorem radialSecondDerivOp_def {d : ℕ} (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    radialSecondDerivOp u x =
      deriv (deriv (fun t : ℝ ↦ u (fun i ↦ (t / √(∑ k, x k ^ 2)) * x i))) √(∑ k, x k ^ 2) := by
  rfl

/-- Quantized curved-space Hamiltonian `Ĥ = -((1 + λ r²) Δ̂ + λ r ∂/∂r + λ Ĵ²) + V(r)` in units
`ℏ = 2 m = 1`. -/
noncomputable def quantizedCurvedHamiltonian {d : ℕ} (lam : ℝ) (V : ℝ → ℝ)
    (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  -(((1 + lam * ∑ i, x i ^ 2 : ℝ) : ℂ) * euclideanLaplacianOp u x +
      ((lam * √(∑ i, x i ^ 2) : ℝ) : ℂ) * radialFirstDerivOp u x +
      (lam : ℂ) * quantumAngularMomentumSqOp u x) +
    (V √(∑ i, x i ^ 2) : ℂ) * u x

/-- Definitional unfolding of `quantizedCurvedHamiltonian`. -/
theorem quantizedCurvedHamiltonian_def {d : ℕ} (lam : ℝ) (V : ℝ → ℝ)
    (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    quantizedCurvedHamiltonian lam V u x =
      -(((1 + lam * ∑ i, x i ^ 2 : ℝ) : ℂ) * euclideanLaplacianOp u x +
          ((lam * √(∑ i, x i ^ 2) : ℝ) : ℂ) * radialFirstDerivOp u x +
          (lam : ℂ) * quantumAngularMomentumSqOp u x) +
        (V √(∑ i, x i ^ 2) : ℂ) * u x := by rfl

/-! ### 2. Fréchet Calculus Plumbing, Chain Rules, and Casimir–Laplacian Identity -/

private lemma sum_sq_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, x i ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

private lemma sqrt_sum_sq_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < √(∑ i, x i ^ 2) :=
  Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero hx)

private lemma sq_sqrt_sum_sq {d : ℕ} (x : Fin d → ℝ) :
    √(∑ i, x i ^ 2) ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))

private lemma hasDerivAt_coord_update {d : ℕ} {u : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (i : Fin d) (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun s : ℝ ↦ u (Function.update x i s)) (fderiv ℝ u x (Pi.single i 1)) (x i) := by
  have hup : HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ)) (x i) :=
    hasDerivAt_update x i (x i)
  have hux : HasFDerivAt u (fderiv ℝ u x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hu.hasFDerivAt
  exact hux.comp_hasDerivAt (x i) hup

private lemma coordPartialDeriv_eq_fderiv {d : ℕ} {u : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (i : Fin d) (hu : DifferentiableAt ℝ u x) :
    coordPartialDeriv i u x = fderiv ℝ u x (Pi.single i 1) :=
  (hasDerivAt_coord_update i hu).deriv

private lemma coordPartialDeriv_congr {d : ℕ} {u₁ u₂ : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (i : Fin d) (h : u₁ =ᶠ[𝓝 x] u₂) :
    coordPartialDeriv i u₁ x = coordPartialDeriv i u₂ x := by
  rw [coordPartialDeriv_def, coordPartialDeriv_def]
  have hcont : ContinuousAt (Function.update x i) (x i) :=
    (hasDerivAt_update x i (x i)).continuousAt
  have h_nhds : u₁ =ᶠ[𝓝 (Function.update x i (x i))] u₂ := by rwa [Function.update_eq_self]
  exact Filter.EventuallyEq.deriv_eq (hcont.eventually h_nhds)

private lemma hasDerivAt_fderiv_apply_update {d : ℕ} {u : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (i : Fin d) (w : Fin d → ℝ) (hu : ContDiffAt ℝ 2 u x) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (Function.update x i s) w)
      (fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) w) (x i) := by
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heval : HasFDerivAt (fun y : Fin d → ℝ ↦ fderiv ℝ u y w)
      ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ u) x))
      (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp x hfderiv_diff.hasFDerivAt
  exact heval.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))

private lemma coordPartialDeriv_coordPartialDeriv_eq {d : ℕ} {u : (Fin d → ℝ) → ℂ}
    {x : Fin d → ℝ} (i j : Fin d) (hu : ContDiffAt ℝ 2 u x) :
    coordPartialDeriv i (coordPartialDeriv j u) x =
      fderiv ℝ (fderiv ℝ u) x (Pi.single i 1) (Pi.single j 1) := by
  have hev : coordPartialDeriv j u =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u y (Pi.single j 1) := by
    filter_upwards [(hu.eventually (by simp)).mono fun _ hy ↦
      hy.differentiableAt (by norm_num)] with y hy
    exact coordPartialDeriv_eq_fderiv j hy
  rw [coordPartialDeriv_congr i hev, coordPartialDeriv_def]
  exact (hasDerivAt_fderiv_apply_update i (Pi.single j 1) hu).deriv

/-- Symmetry of mixed coordinate partial derivatives `∂_i ∂_j u = ∂_j ∂_i u` for `C²` functions. -/
theorem coordPartialDeriv_comm {d : ℕ} {u : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (i j : Fin d) (hu : ContDiffAt ℝ 2 u x) :
    coordPartialDeriv i (coordPartialDeriv j u) x =
      coordPartialDeriv j (coordPartialDeriv i u) x := by
  rw [coordPartialDeriv_coordPartialDeriv_eq i j hu,
    coordPartialDeriv_coordPartialDeriv_eq j i hu]
  exact (hu.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma hasDerivAt_sum_sq_update {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s : ℝ ↦ ∑ k, Function.update x i s k ^ 2) (2 * x i) (x i) := by
  have hsplit : (fun s : ℝ ↦ ∑ k, Function.update x i s k ^ 2) =
      fun s : ℝ ↦ s ^ 2 + ∑ k ∈ Finset.univ.erase i, x k ^ 2 := by
    ext s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg (s ^ 2 + ·) (Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  rw [hsplit]
  exact ((hasDerivAt_pow 2 (x i)).add_const _).congr_deriv (by ring)

/-- Action of the summed squared deformed momentum operators `∑_i π̂_i² u` on `C²` wavefunctions,
producing the ordering term `-λ ∑_i x_i ∂_i u` alongside `-(1 + λ r²) Δ̂ u`. -/
theorem sum_deformedMomentumOp_sq_eq {d : ℕ} {lam : ℝ} {u : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hpos : 0 < 1 + lam * ∑ k, x k ^ 2) (hu : ContDiffAt ℝ 2 u x) :
    ∑ i, deformedMomentumOp lam i (deformedMomentumOp lam i u) x =
      -(((1 + lam * ∑ k, x k ^ 2 : ℝ) : ℂ) * euclideanLaplacianOp u x +
        (lam : ℂ) * ∑ i, (x i : ℂ) * coordPartialDeriv i u x) := by
  have hterm : ∀ i : Fin d, deformedMomentumOp lam i (deformedMomentumOp lam i u) x =
      -(((1 + lam * ∑ k, x k ^ 2 : ℝ) : ℂ) * coordPartialDeriv i (coordPartialDeriv i u) x +
        (lam : ℂ) * (x i : ℂ) * coordPartialDeriv i u x) := fun i ↦ by
    have hev : deformedMomentumOp lam i u =ᶠ[𝓝 x] fun y ↦
        -Complex.I * (√(1 + lam * ∑ k, y k ^ 2) : ℂ) * fderiv ℝ u y (Pi.single i 1) := by
      filter_upwards [(hu.eventually (by simp)).mono fun _ hy ↦
        hy.differentiableAt (by norm_num)] with y hy
      rw [deformedMomentumOp_def, coordPartialDeriv_eq_fderiv i hy]
    have hrad : HasDerivAt (fun s : ℝ ↦ 1 + lam * ∑ k, Function.update x i s k ^ 2)
        (2 * lam * x i) (x i) :=
      ((hasDerivAt_const (x i) (1 : ℝ)).fun_add
        ((hasDerivAt_sum_sq_update x i).const_mul lam)).congr_deriv (by ring)
    have hpos' : 1 + lam * ∑ k, Function.update x i (x i) k ^ 2 ≠ 0 := by
      rw [Function.update_eq_self]; exact hpos.ne'
    set S : ℝ := √(1 + lam * ∑ k, x k ^ 2)
    have hsqrt : HasDerivAt (fun s : ℝ ↦ (√(1 + lam * ∑ k, Function.update x i s k ^ 2) : ℂ))
        ((2 * lam * x i / (2 * S) : ℝ) : ℂ) (x i) := by
      have hs := (hrad.sqrt hpos').ofReal_comp
      rwa [Function.update_eq_self] at hs
    have hfd := hasDerivAt_fderiv_apply_update i (Pi.single i 1) hu
    have hprod := (hsqrt.const_mul (-Complex.I)).fun_mul hfd
    rw [deformedMomentumOp_def, coordPartialDeriv_congr i hev, coordPartialDeriv_def, hprod.deriv,
      Function.update_eq_self, ← coordPartialDeriv_eq_fderiv i (hu.differentiableAt (by norm_num)),
      ← coordPartialDeriv_coordPartialDeriv_eq i i hu,
      show √(1 + lam * ∑ k, x k ^ 2) = S from rfl]
    have hSne : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hSsq : (S : ℂ) ^ 2 = 1 + (lam : ℂ) * ∑ k, (x k : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]; push_cast; rfl
    push_cast
    field_simp [hSne]
    rw [Complex.I_sq, hSsq]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← euclideanLaplacianOp_def]
  simp_rw [mul_assoc, ← Finset.mul_sum]

private lemma hasDerivAt_ray {d : ℕ} (x : Fin d → ℝ) (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fun i ↦ (s / r) * x i) (fun i ↦ (1 / r) * x i) t := by
  have heq : (fun s : ℝ ↦ fun i ↦ (s / r) * x i) = fun s : ℝ ↦ s • (fun i ↦ (1 / r) * x i) := by
    ext s i; simp [Pi.smul_apply, div_eq_mul_inv, mul_assoc]
  rw [heq]
  exact ((hasDerivAt_id t).smul_const (fun i ↦ (1 / r) * x i)).congr_deriv (one_smul ℝ _)

/-- First-order ray radial chain rule `r ∂u/∂r = ∑_i x_i ∂u/∂x_i` at `x ≠ 0`. -/
theorem mul_radialFirstDerivOp {d : ℕ} {u : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    (√(∑ i, x i ^ 2) : ℂ) * radialFirstDerivOp u x = ∑ i, (x i : ℂ) * coordPartialDeriv i u x := by
  set r : ℝ := √(∑ i, x i ^ 2)
  have hr : 0 < r := sqrt_sum_sq_pos_of_ne_zero hx
  let e : Fin d → ℝ := fun i ↦ (1 / r) * x i
  have hray_r : (fun i ↦ (r / r) * x i) = x := by ext i; rw [div_self hr.ne', one_mul]
  have hu_diff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hu_fderiv : HasFDerivAt u (fderiv ℝ u x) (fun i ↦ (r / r) * x i) := by
    rw [hray_r]; exact hu_diff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ u (fun i ↦ (t / r) * x i)) (fderiv ℝ u x e) r :=
    hu_fderiv.comp_hasDerivAt r (hasDerivAt_ray x r r)
  have hre : r • e = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [e, Pi.single_apply, hr.ne']
  rw [radialFirstDerivOp_def, show √(∑ k, x k ^ 2) = r from rfl, hcomp.deriv,
    ← Complex.real_smul, ← (fderiv ℝ u x).map_smul r e, hre, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(fderiv ℝ u x).map_smul, Complex.real_smul, coordPartialDeriv_eq_fderiv i hu_diff]

/-- Exact operator quantization equivalence connecting `(∑_i π̂_i²) - λ Ĵ² + V(r)` to
`quantizedCurvedHamiltonian` for `x ≠ 0` and `0 < 1 + λ r²`. -/
theorem quantizedCurvedHamiltonian_eq_deformedMomentum_angular {d : ℕ} {lam : ℝ} (V : ℝ → ℝ)
    {u : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hx : x ≠ 0) (hpos : 0 < 1 + lam * ∑ k, x k ^ 2) (hu : ContDiffAt ℝ 2 u x) :
    quantizedCurvedHamiltonian lam V u x =
      (∑ i, deformedMomentumOp lam i (deformedMomentumOp lam i u) x) -
        (lam : ℂ) * quantumAngularMomentumSqOp u x + (V √(∑ i, x i ^ 2) : ℂ) * u x := by
  rw [sum_deformedMomentumOp_sq_eq hpos hu, ← mul_radialFirstDerivOp hx hu,
    quantizedCurvedHamiltonian_def]
  push_cast; ring

/-- Second-order ray radial chain rule `r² ∂²u/∂r² = ∑_{i, j} x_i x_j ∂_i ∂_j u` at `x ≠ 0`. -/
theorem sq_mul_radialSecondDerivOp {d : ℕ} {u : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    (√(∑ i, x i ^ 2) : ℂ) ^ 2 * radialSecondDerivOp u x =
      ∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) * coordPartialDeriv i (coordPartialDeriv j u) x := by
  set r : ℝ := √(∑ i, x i ^ 2)
  have hr : 0 < r := sqrt_sum_sq_pos_of_ne_zero hx
  let e : Fin d → ℝ := fun i ↦ (1 / r) * x i
  let γ : ℝ → (Fin d → ℝ) := fun t i ↦ (t / r) * x i
  have hγ_r : γ r = x := by ext i; dsimp [γ]; rw [div_self hr.ne', one_mul]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ e t := hasDerivAt_ray x r
  have hderiv1_ev : deriv (fun t ↦ u (γ t)) =ᶠ[𝓝 r] fun t ↦ fderiv ℝ u (γ t) e := by
    have hcont : ContinuousAt γ r := (hγ_deriv r).continuousAt
    have hu_ev : ∀ᶠ y in 𝓝 (γ r), DifferentiableAt ℝ u y := by
      rw [hγ_r]; exact (hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
    filter_upwards [hcont.eventually hu_ev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heval : HasFDerivAt (fun y : Fin d → ℝ ↦ fderiv ℝ u y e)
      ((ContinuousLinearMap.apply ℝ ℂ e).comp (fderiv ℝ (fderiv ℝ u) x)) (γ r) := by
    rw [hγ_r]
    exact (ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp x hfderiv_diff.hasFDerivAt
  have hderiv2 : HasDerivAt (fun t ↦ fderiv ℝ u (γ t) e) (fderiv ℝ (fderiv ℝ u) x e e) r :=
    heval.comp_hasDerivAt r (hγ_deriv r)
  have hre : r • e = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext j; simp [e, Pi.single_apply, hr.ne']
  let B := fderiv ℝ (fderiv ℝ u) x
  have hbilin : (r : ℂ) ^ 2 * B e e = B (r • e) (r • e) := by
    rw [B.map_smul, FunLike.coe_smul, Pi.smul_apply, (B e).map_smul, smul_smul,
      Complex.real_smul]; push_cast; ring
  rw [radialSecondDerivOp_def, show √(∑ k, x k ^ 2) = r from rfl, hderiv1_ev.deriv_eq,
    hderiv2.deriv, show fderiv ℝ (fderiv ℝ u) x e e = B e e from rfl, hbilin, hre,
    map_sum B, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [B.map_smul, FunLike.coe_smul, Pi.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_smul, Complex.real_smul,
    show B (Pi.single i 1) (Pi.single j 1) = coordPartialDeriv i (coordPartialDeriv j u) x from
      (coordPartialDeriv_coordPartialDeriv_eq i j hu).symm]
  push_cast; ring

private lemma quantumAngularMomentumOp_sq_ne {d : ℕ} {u : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    {i j : Fin d} (hij : i ≠ j) (hu : ContDiffAt ℝ 2 u x) :
    quantumAngularMomentumOp i j (quantumAngularMomentumOp i j u) x =
      -((x i : ℂ) ^ 2 * coordPartialDeriv j (coordPartialDeriv j u) x +
        (x j : ℂ) ^ 2 * coordPartialDeriv i (coordPartialDeriv i u) x -
        2 * (x i : ℂ) * (x j : ℂ) * coordPartialDeriv i (coordPartialDeriv j u) x -
        (x i : ℂ) * coordPartialDeriv i u x - (x j : ℂ) * coordPartialDeriv j u x) := by
  have hev : quantumAngularMomentumOp i j u =ᶠ[𝓝 x] fun y ↦
      -Complex.I * ((y i : ℂ) * fderiv ℝ u y (Pi.single j 1) -
        (y j : ℂ) * fderiv ℝ u y (Pi.single i 1)) := by
    filter_upwards [(hu.eventually (by simp)).mono fun _ hy ↦
      hy.differentiableAt (by norm_num)] with y hy
    rw [quantumAngularMomentumOp_def, coordPartialDeriv_eq_fderiv j hy,
      coordPartialDeriv_eq_fderiv i hy]
  have hu_diff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hd_j : coordPartialDeriv j (quantumAngularMomentumOp i j u) x =
      -Complex.I * ((x i : ℂ) * coordPartialDeriv j (coordPartialDeriv j u) x -
        (coordPartialDeriv i u x + (x j : ℂ) * coordPartialDeriv j (coordPartialDeriv i u) x)) := by
    rw [coordPartialDeriv_congr j hev, coordPartialDeriv_def]
    have hfun_j : (fun s : ℝ ↦ -Complex.I *
          ((Function.update x j s i : ℂ) * fderiv ℝ u (Function.update x j s) (Pi.single j 1) -
            (Function.update x j s j : ℂ) * fderiv ℝ u (Function.update x j s) (Pi.single i 1))) =
        fun s : ℝ ↦ -Complex.I *
          ((x i : ℂ) * fderiv ℝ u (Function.update x j s) (Pi.single j 1) -
            (s : ℂ) * fderiv ℝ u (Function.update x j s) (Pi.single i 1)) := by
      ext s; rw [Function.update_of_ne hij, Function.update_self]
    have h1 := (hasDerivAt_fderiv_apply_update j (Pi.single j 1) hu).const_mul (x i : ℂ)
    have h2 := ((hasDerivAt_id' (x j)).ofReal_comp).fun_mul
      (hasDerivAt_fderiv_apply_update j (Pi.single i 1) hu)
    have hcomb := (h1.fun_sub h2).const_mul (-Complex.I)
    rw [hfun_j, hcomb.deriv, Function.update_eq_self, ← coordPartialDeriv_eq_fderiv i hu_diff,
      ← coordPartialDeriv_coordPartialDeriv_eq j j hu,
      ← coordPartialDeriv_coordPartialDeriv_eq j i hu]
    push_cast; ring
  have hd_i : coordPartialDeriv i (quantumAngularMomentumOp i j u) x =
      -Complex.I * ((coordPartialDeriv j u x +
          (x i : ℂ) * coordPartialDeriv i (coordPartialDeriv j u) x) -
        (x j : ℂ) * coordPartialDeriv i (coordPartialDeriv i u) x) := by
    rw [coordPartialDeriv_congr i hev, coordPartialDeriv_def]
    have hfun_i : (fun s : ℝ ↦ -Complex.I *
          ((Function.update x i s i : ℂ) * fderiv ℝ u (Function.update x i s) (Pi.single j 1) -
            (Function.update x i s j : ℂ) * fderiv ℝ u (Function.update x i s) (Pi.single i 1))) =
        fun s : ℝ ↦ -Complex.I *
          ((s : ℂ) * fderiv ℝ u (Function.update x i s) (Pi.single j 1) -
            (x j : ℂ) * fderiv ℝ u (Function.update x i s) (Pi.single i 1)) := by
      ext s; rw [Function.update_self, Function.update_of_ne hij.symm]
    have h1 := ((hasDerivAt_id' (x i)).ofReal_comp).fun_mul
      (hasDerivAt_fderiv_apply_update i (Pi.single j 1) hu)
    have h2 := (hasDerivAt_fderiv_apply_update i (Pi.single i 1) hu).const_mul (x j : ℂ)
    have hcomb := (h1.fun_sub h2).const_mul (-Complex.I)
    rw [hfun_i, hcomb.deriv, Function.update_eq_self, ← coordPartialDeriv_eq_fderiv j hu_diff,
      ← coordPartialDeriv_coordPartialDeriv_eq i j hu,
      ← coordPartialDeriv_coordPartialDeriv_eq i i hu]
    push_cast; ring
  rw [quantumAngularMomentumOp_def, hd_j, hd_i, coordPartialDeriv_comm j i hu]
  linear_combination
    ((x i : ℂ) ^ 2 * coordPartialDeriv j (coordPartialDeriv j u) x +
      (x j : ℂ) ^ 2 * coordPartialDeriv i (coordPartialDeriv i u) x -
      2 * (x i : ℂ) * (x j : ℂ) * coordPartialDeriv i (coordPartialDeriv j u) x -
      (x i : ℂ) * coordPartialDeriv i u x - (x j : ℂ) * coordPartialDeriv j u x) * Complex.I_sq

/-- **Spherical Casimir–Laplacian decomposition**: at `x ≠ 0` (`r = √(∑_i x_i²)`),
`Ĵ² u = -r² Δ̂ u + r² ∂²u/∂r² + (d - 1) r ∂u/∂r`. -/
theorem quantumAngularMomentumSqOp_eq_laplacian_radial {d : ℕ} {u : (Fin d → ℝ) → ℂ}
    {x : Fin d → ℝ} (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    quantumAngularMomentumSqOp u x =
      -(√(∑ i, x i ^ 2) : ℂ) ^ 2 * euclideanLaplacianOp u x +
        (√(∑ i, x i ^ 2) : ℂ) ^ 2 * radialSecondDerivOp u x +
        (((d : ℝ) - 1) * √(∑ i, x i ^ 2) : ℂ) * radialFirstDerivOp u x := by
  let F : Fin d → Fin d → ℂ := fun i j ↦
    -((x i : ℂ) ^ 2 * coordPartialDeriv j (coordPartialDeriv j u) x +
      (x j : ℂ) ^ 2 * coordPartialDeriv i (coordPartialDeriv i u) x -
      2 * (x i : ℂ) * (x j : ℂ) * coordPartialDeriv i (coordPartialDeriv j u) x -
      (x i : ℂ) * coordPartialDeriv i u x - (x j : ℂ) * coordPartialDeriv j u x)
  have hF_symm : ∀ i j, F j i = F i j := fun i j ↦ by
    dsimp only [F]; rw [coordPartialDeriv_comm j i hu]; ring
  have hdouble : 2 * quantumAngularMomentumSqOp u x = (∑ i, ∑ j, F i j) - ∑ i, F i i := by
    rw [quantumAngularMomentumSqOp_def]
    have hlt : ∑ i, ∑ j with i < j,
          quantumAngularMomentumOp i j (quantumAngularMomentumOp i j u) x =
        ∑ i, ∑ j, if i < j then F i j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · exact quantumAngularMomentumOp_sq_ne hij.ne hu
      · rfl
    have hgt : ∑ i, ∑ j, (if j < i then F i j else 0) =
        ∑ i, ∑ j, if i < j then F i j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hF_symm]
    have hpoint : ∀ i j, F i j = (if i < j then F i j else 0) +
        (if j < i then F i j else 0) + (if i = j then F i j else 0) := fun i j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, lt_asymm hij, hij.ne]
      · simp
      · simp [hji, lt_asymm hji, hji.ne']
    have hdiag_ite : ∀ i : Fin d, (∑ j, if i = j then F i j else 0) = F i i := fun i ↦ by
      simp
    have hall : ∑ i, ∑ j, F i j =
        2 * (∑ i, ∑ j, if i < j then F i j else 0) + ∑ i, F i i := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpoint i j]
      simp_rw [Finset.sum_add_distrib, hdiag_ite]
      rw [hgt]; ring
    rw [hlt]; linear_combination -hall
  have hdiag : ∑ i, F i i = 2 * ∑ i, (x i : ℂ) * coordPartialDeriv i u x := by
    rw [Finset.sum_congr rfl fun i _ ↦ show F i i = 2 * ((x i : ℂ) * coordPartialDeriv i u x) by
      dsimp only [F]; ring, ← Finset.mul_sum]
  have htotal : ∑ i, ∑ j, F i j =
      -2 * (∑ i, (x i : ℂ) ^ 2) * euclideanLaplacianOp u x +
        2 * (∑ i, ∑ j, (x i : ℂ) * (x j : ℂ) * coordPartialDeriv i (coordPartialDeriv j u) x) +
        2 * (d : ℂ) * ∑ i, (x i : ℂ) * coordPartialDeriv i u x := by
    have hsplit : ∀ i, ∑ j, F i j =
        -(x i : ℂ) ^ 2 * euclideanLaplacianOp u x -
          (∑ j, (x j : ℂ) ^ 2) * coordPartialDeriv i (coordPartialDeriv i u) x +
          2 * (∑ j, (x i : ℂ) * (x j : ℂ) * coordPartialDeriv i (coordPartialDeriv j u) x) +
          (d : ℂ) * ((x i : ℂ) * coordPartialDeriv i u x) +
          ∑ j, (x j : ℂ) * coordPartialDeriv j u x := fun i ↦ by
      have hF_rw : ∀ j, F i j =
          -(x i : ℂ) ^ 2 * coordPartialDeriv j (coordPartialDeriv j u) x -
            (x j : ℂ) ^ 2 * coordPartialDeriv i (coordPartialDeriv i u) x +
            2 * ((x i : ℂ) * (x j : ℂ) * coordPartialDeriv i (coordPartialDeriv j u) x) +
            (x i : ℂ) * coordPartialDeriv i u x +
            (x j : ℂ) * coordPartialDeriv j u x := fun j ↦ by dsimp only [F]; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hF_rw j]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← euclideanLaplacianOp_def]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← euclideanLaplacianOp_def]
    ring
  have hr2 : (√(∑ i, x i ^ 2) : ℂ) ^ 2 = ∑ i, (x i : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sq_sqrt_sum_sq]; push_cast; rfl
  have h1 := mul_radialFirstDerivOp hx hu
  have h2 := sq_mul_radialSecondDerivOp hx hu
  have hdouble' : 2 * quantumAngularMomentumSqOp u x =
      2 * (-(√(∑ i, x i ^ 2) : ℂ) ^ 2 * euclideanLaplacianOp u x +
        (√(∑ i, x i ^ 2) : ℂ) ^ 2 * radialSecondDerivOp u x +
        (((d : ℝ) - 1) * √(∑ i, x i ^ 2) : ℂ) * radialFirstDerivOp u x) := by
    rw [hdouble, htotal, hdiag, ← hr2, ← h2,
      show (((d : ℝ) - 1) * √(∑ i, x i ^ 2) : ℂ) * radialFirstDerivOp u x =
        ((d : ℂ) - 1) * ((√(∑ i, x i ^ 2) : ℂ) * radialFirstDerivOp u x) by push_cast; ring, h1]
    ring
  exact mul_left_cancel₀ two_ne_zero hdouble'

/-- **Radial–angular decomposition of `quantizedCurvedHamiltonian`** (repaired second line with
the `1 / r` factor): for `x ≠ 0` (`r = √(∑_i x_i²)`),
`Ĥ u = -((1 + λ r²) ∂²u/∂r² + ((d - 1 + d λ r²) / r) ∂u/∂r - Ĵ² u / r²) + V(r) u`. -/
theorem quantizedCurvedHamiltonian_eq_radialAngular {d : ℕ} (lam : ℝ) (V : ℝ → ℝ)
    {u : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} (hx : x ≠ 0) (hu : ContDiffAt ℝ 2 u x) :
    let r := √(∑ i, x i ^ 2)
    quantizedCurvedHamiltonian lam V u x =
      -(((1 + lam * r ^ 2 : ℝ) : ℂ) * radialSecondDerivOp u x +
          (((d : ℝ) - 1 + (d : ℝ) * lam * r ^ 2) / r : ℂ) * radialFirstDerivOp u x -
          quantumAngularMomentumSqOp u x / (r : ℂ) ^ 2) +
        (V r : ℂ) * u x := by
  intro r
  have hr_pos : 0 < r := sqrt_sum_sq_pos_of_ne_zero hx
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr2 : ∑ i, x i ^ 2 = r ^ 2 := (sq_sqrt_sum_sq x).symm
  have hcas := quantumAngularMomentumSqOp_eq_laplacian_radial hx hu
  change quantumAngularMomentumSqOp u x =
    -(r : ℂ) ^ 2 * euclideanLaplacianOp u x + (r : ℂ) ^ 2 * radialSecondDerivOp u x +
      (((d : ℝ) - 1) * r : ℂ) * radialFirstDerivOp u x at hcas
  push_cast at hcas
  rw [quantizedCurvedHamiltonian_def]
  change -(((1 + lam * ∑ i, x i ^ 2 : ℝ) : ℂ) * euclideanLaplacianOp u x +
      ((lam * r : ℝ) : ℂ) * radialFirstDerivOp u x +
      (lam : ℂ) * quantumAngularMomentumSqOp u x) + (V r : ℂ) * u x = _
  rw [hr2]
  push_cast
  field_simp [hr_ne]
  linear_combination -((1 : ℂ) + (lam : ℂ) * (r : ℂ) ^ 2) * hcas

/-! ### 3. Smooth Counterexample to the Omitted `1 / r` Factor -/

/-- **Counterexample to the omitted `1 / r` factor**: for ambient dimension `d = 3`, curvature
parameter `λ = -1` (`κ = 1`), Kepler–Coulomb potential `V = curvedKCPotential (-1) 1`, smooth
wavefunction `u(y) = ∑_i (y_i : ℂ)²`, and evaluation point `x = ![1 / 2, 0, 0]` (`r = 1 / 2 ∈
(0, 1)`), `quantizedCurvedHamiltonian (-1) V u x` is strictly unequal to the un-divided radial
expression `-((1 + λ r²) ∂²u/∂r² + (d - 1 + d λ r²) ∂u/∂r - Ĵ² u / r²) + V(r) u`. -/
theorem quantizedCurvedHamiltonian_ne_unrepaired_radialAngular :
    let V := curvedKCPotential (-1) 1
    let u : (Fin 3 → ℝ) → ℂ := fun y ↦ ∑ i, (y i : ℂ) ^ 2
    let x : Fin 3 → ℝ := ![1 / 2, 0, 0]
    let r : ℝ := √(∑ i, x i ^ 2)
    ContDiff ℝ 2 u ∧ x ≠ 0 ∧ r ∈ Set.Ioo 0 (1 / √(1 : ℝ)) ∧
      quantizedCurvedHamiltonian (-1) V u x ≠
        -(((1 + (-1 : ℝ) * r ^ 2 : ℝ) : ℂ) * radialSecondDerivOp u x +
            (((3 : ℝ) - 1 + (3 : ℝ) * (-1 : ℝ) * r ^ 2 : ℝ) : ℂ) * radialFirstDerivOp u x -
            quantumAngularMomentumSqOp u x / (r : ℂ) ^ 2) +
          (V r : ℂ) * u x := by
  intro V u x r
  have hu_cd : ContDiff ℝ 2 u := by
    refine ContDiff.sum fun i _ ↦ ?_
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i)).pow 2
  have hx_ne : x ≠ 0 := by
    intro h0
    have h00 : x 0 = 0 := congrFun h0 0
    simp [x] at h00
  have hr_eq : r = 1 / 2 := by
    dsimp only [r, x]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [show (1 / 2 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 / 2 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hr_mem : r ∈ Set.Ioo 0 (1 / √(1 : ℝ)) := by rw [hr_eq]; simp; norm_num
  have hrad1 : radialFirstDerivOp u x = 1 := by
    rw [radialFirstDerivOp_def, show √(∑ k, x k ^ 2) = r from rfl]
    have hray : (fun t : ℝ ↦ u (fun i ↦ (t / r) * x i)) = fun t : ℝ ↦ (t : ℂ) ^ 2 := by
      ext t; dsimp only [u, x]
      rw [hr_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      push_cast; ring
    rw [hray, hr_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * ((1 / 2 : ℝ) : ℂ)) (1 / 2) := by
      simpa using (((hasDerivAt_id (1 / 2 : ℝ)).pow 2).ofReal_comp)
    rw [hd.deriv]; push_cast; ring
  refine ⟨hu_cd, hx_ne, hr_mem, ?_⟩
  rw [quantizedCurvedHamiltonian_eq_radialAngular (-1) V hx_ne hu_cd.contDiffAt,
    show √(∑ i, x i ^ 2) = r from rfl, hrad1, hr_eq]
  intro heq
  push_cast at heq
  have hsub : ((5 / 4 : ℂ)) = 0 := by linear_combination -heq
  norm_num at hsub

/-! ### 4. Hyperspherical Separation Bridge to `kcRadialSphereOp` -/

private lemma contDiffAt_norm_euclid {d : ℕ} {x : Fin d → ℝ} {n : WithTop ℕ∞} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : Fin d → ℝ ↦ √(∑ k, y k ^ 2)) x := by
  have hsum : ContDiffAt ℝ n (fun y : Fin d → ℝ ↦ ∑ k, y k ^ 2) x :=
    ContDiffAt.sum fun k _ ↦ (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) k).contDiffAt.pow 2
  exact hsum.sqrt (sum_sq_pos_of_ne_zero hx).ne'

private lemma coordPartialDeriv_radial_comp {d : ℕ} {R : ℝ → ℝ} {y : Fin d → ℝ}
    (i : Fin d) (hy : y ≠ 0) (hR : DifferentiableAt ℝ R √(∑ k, y k ^ 2)) :
    coordPartialDeriv i (fun z : Fin d → ℝ ↦ (R √(∑ k, z k ^ 2) : ℂ)) y =
      ((deriv R √(∑ k, y k ^ 2) * (y i / √(∑ k, y k ^ 2)) : ℝ) : ℂ) := by
  rw [coordPartialDeriv_def]
  have hpos : 0 < ∑ k, Function.update y i (y i) k ^ 2 := by
    rw [Function.update_eq_self]; exact sum_sq_pos_of_ne_zero hy
  have hrad : HasDerivAt (fun s : ℝ ↦ √(∑ k, Function.update y i s k ^ 2))
      (2 * y i / (2 * √(∑ k, y k ^ 2))) (y i) := by
    have hs := (hasDerivAt_sum_sq_update y i).sqrt hpos.ne'
    rwa [Function.update_eq_self] at hs
  have hR' : HasDerivAt R (deriv R √(∑ k, y k ^ 2)) √(∑ k, Function.update y i (y i) k ^ 2) := by
    rw [Function.update_eq_self]; exact hR.hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ (R √(∑ k, Function.update y i s k ^ 2) : ℂ))
      ((deriv R √(∑ k, y k ^ 2) * (2 * y i / (2 * √(∑ k, y k ^ 2))) : ℝ) : ℂ) (y i) := by
    simpa [Function.comp_def, mul_comm] using (hR'.scomp (y i) hrad).ofReal_comp
  rw [hcomp.deriv]; congr 1; ring

private lemma quantumAngularMomentumOp_radial_mul {d : ℕ} {R : ℝ → ℝ} {V : (Fin d → ℝ) → ℂ}
    {y : Fin d → ℝ} (i j : Fin d) (hy : y ≠ 0)
    (hR : DifferentiableAt ℝ R √(∑ k, y k ^ 2)) (hV : DifferentiableAt ℝ V y) :
    quantumAngularMomentumOp i j (fun z ↦ (R √(∑ k, z k ^ 2) : ℂ) * V z) y =
      (R √(∑ k, y k ^ 2) : ℂ) * quantumAngularMomentumOp i j V y := by
  let F : (Fin d → ℝ) → ℂ := fun z ↦ (R √(∑ k, z k ^ 2) : ℂ)
  have hF_diff : DifferentiableAt ℝ F y := by
    have hnorm : DifferentiableAt ℝ (fun z : Fin d → ℝ ↦ √(∑ k, z k ^ 2)) y :=
      (contDiffAt_norm_euclid (n := 1) hy).differentiableAt one_ne_zero
    exact Complex.ofRealCLM.differentiableAt.comp y (hR.comp y hnorm)
  have hprod : ∀ k : Fin d, coordPartialDeriv k (fun z ↦ F z * V z) y =
      coordPartialDeriv k F y * V y + F y * coordPartialDeriv k V y := fun k ↦ by
    rw [coordPartialDeriv_def]
    have hdF : HasDerivAt (fun s ↦ F (Function.update y k s)) (coordPartialDeriv k F y) (y k) := by
      rw [coordPartialDeriv_eq_fderiv k hF_diff]; exact hasDerivAt_coord_update k hF_diff
    have hdV : HasDerivAt (fun s ↦ V (Function.update y k s)) (coordPartialDeriv k V y) (y k) := by
      rw [coordPartialDeriv_eq_fderiv k hV]; exact hasDerivAt_coord_update k hV
    simpa [Function.update_eq_self] using (hdF.fun_mul hdV).deriv
  rw [quantumAngularMomentumOp_def, hprod j, hprod i, coordPartialDeriv_radial_comp j hy hR,
    coordPartialDeriv_radial_comp i hy hR, quantumAngularMomentumOp_def]
  dsimp only [F]; push_cast; ring

/-- **Hyperspherical separation from `quantizedCurvedHamiltonian` to `kcRadialSphereOp`**:
for `0 < κ`, `r = √(∑_i x_i²) ∈ (0, 1 / √κ)`, a `C²` radial factor `R` at `r`, and a `C²` angular
factor `Y` at `x` that is radially homogeneous of degree `0` along the ray through `x` and
satisfies `Ĵ² Y(x) = l (l + d - 2) Y(x)`, the separated wavefunction `u(y) = R(‖y‖) Y(y)` satisfies
both `Ĥ u(x) = kcRadialSphereOp κ d l Q R r * Y(x)` and the deformed-momentum operator identity
`(∑_i π̂_i² u) + κ Ĵ² u + V_KC(r) u = kcRadialSphereOp κ d l Q R r * Y(x)`. -/
theorem quantizedCurvedHamiltonian_mul_angularEigenfunction {d l : ℕ} {κ Q : ℝ}
    {R : ℝ → ℝ} {Y : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hκ : 0 < κ) (hr : √(∑ i, x i ^ 2) ∈ Set.Ioo 0 (1 / √κ))
    (hR : ContDiffAt ℝ 2 R √(∑ i, x i ^ 2)) (hY : ContDiffAt ℝ 2 Y x)
    (hY_hom : ∀ t > 0, Y (fun i ↦ t * x i) = Y x)
    (hY_eig : quantumAngularMomentumSqOp Y x =
      (((l : ℝ) * ((l : ℝ) + (d : ℝ) - 2) : ℝ) : ℂ) * Y x) :
    let u : (Fin d → ℝ) → ℂ := fun y ↦ (R √(∑ i, y i ^ 2) : ℂ) * Y y
    let r : ℝ := √(∑ i, x i ^ 2)
    quantizedCurvedHamiltonian (-κ) (curvedKCPotential (-κ) Q) u x =
        (kcRadialSphereOp κ d l Q R r : ℂ) * Y x ∧
      (∑ i, deformedMomentumOp (-κ) i (deformedMomentumOp (-κ) i u) x) +
          (κ : ℂ) * quantumAngularMomentumSqOp u x +
          (curvedKCPotential (-κ) Q r : ℂ) * u x =
        (kcRadialSphereOp κ d l Q R r : ℂ) * Y x := by
  intro u r
  have hx_ne : x ≠ 0 := by
    intro h0; have hr0 : r = 0 := by simp [r, h0]
    linarith [hr.1]
  let F : (Fin d → ℝ) → ℂ := fun y ↦ (R √(∑ i, y i ^ 2) : ℂ)
  have hnorm_cd : ContDiffAt ℝ 2 (fun y : Fin d → ℝ ↦ √(∑ k, y k ^ 2)) x :=
    contDiffAt_norm_euclid hx_ne
  have hF_cd : ContDiffAt ℝ 2 F x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hR.comp x hnorm_cd)
  have hu_cd : ContDiffAt ℝ 2 u x := hF_cd.mul hY
  have hray_ev : (fun t : ℝ ↦ u (fun i ↦ (t / r) * x i)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (R t : ℂ) * Y x := by
    filter_upwards [lt_mem_nhds hr.1] with t ht
    have htr : 0 < t / r := div_pos ht hr.1
    have hnorm_t : √(∑ i, ((t / r) * x i) ^ 2) = t := by
      have hr_ne_real : r ≠ 0 := hr.1.ne'
      have hsum_t : ∑ i, ((t / r) * x i) ^ 2 = t ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, show ∑ i, x i ^ 2 = r ^ 2 from (sq_sqrt_sum_sq x).symm]
        field_simp [hr_ne_real]
      rw [hsum_t, Real.sqrt_sq ht.le]
    dsimp only [u]
    rw [hnorm_t, hY_hom (t / r) htr]
  have hR_d1 : HasDerivAt R (deriv R r) r := (hR.differentiableAt (by norm_num)).hasDerivAt
  have hR_d2 : HasDerivAt (deriv R) (deriv (deriv R) r) r :=
    ((hR.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hrad1 : radialFirstDerivOp u x = ((deriv R r : ℝ) : ℂ) * Y x := by
    rw [radialFirstDerivOp_def, show √(∑ k, x k ^ 2) = r from rfl, hray_ev.deriv_eq,
      (hR_d1.ofReal_comp.mul_const (Y x)).deriv]
  have hrad2 : radialSecondDerivOp u x = ((deriv (deriv R) r : ℝ) : ℂ) * Y x := by
    have hd1_ev : deriv (fun t : ℝ ↦ u (fun i ↦ (t / r) * x i)) =ᶠ[𝓝 r]
        fun t : ℝ ↦ ((deriv R t : ℝ) : ℂ) * Y x := by
      refine Filter.EventuallyEq.trans hray_ev.deriv ?_
      filter_upwards [(hR.eventually (by simp)).mono fun _ hs ↦
        hs.differentiableAt (by norm_num)] with t hRt
      exact (hRt.hasDerivAt.ofReal_comp.mul_const (Y x)).deriv
    rw [radialSecondDerivOp_def, show √(∑ k, x k ^ 2) = r from rfl, hd1_ev.deriv_eq,
      (hR_d2.ofReal_comp.mul_const (Y x)).deriv]
  have hang : quantumAngularMomentumSqOp u x = (R r : ℂ) * quantumAngularMomentumSqOp Y x := by
    rw [quantumAngularMomentumSqOp_def, quantumAngularMomentumSqOp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hJY_cd : ContDiffAt ℝ 1 (quantumAngularMomentumOp i j Y) x := by
      have hev : quantumAngularMomentumOp i j Y =ᶠ[𝓝 x] fun y ↦
          -Complex.I * ((y i : ℂ) * fderiv ℝ Y y (Pi.single j 1) -
            (y j : ℂ) * fderiv ℝ Y y (Pi.single i 1)) := by
        filter_upwards [(hY.eventually (by simp)).mono fun _ hy ↦
          hy.differentiableAt (by norm_num)] with y hy
        rw [quantumAngularMomentumOp_def, coordPartialDeriv_eq_fderiv j hy,
          coordPartialDeriv_eq_fderiv i hy]
      have hfY : ContDiffAt ℝ 1 (fderiv ℝ Y) x := hY.fderiv_right (m := 1) (by norm_num)
      let ev_j : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)
      let ev_i : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single i 1)
      have hcj : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ Y y (Pi.single j 1)) x :=
        ev_j.contDiff.contDiffAt.comp x hfY
      have hci : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ Y y (Pi.single i 1)) x :=
        ev_i.contDiff.contDiffAt.comp x hfY
      have hxi : ContDiffAt ℝ 1 (fun y : Fin d → ℝ ↦ (y i : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp x
          (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).contDiffAt
      have hxj : ContDiffAt ℝ 1 (fun y : Fin d → ℝ ↦ (y j : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp x
          (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).contDiffAt
      exact (contDiffAt_const.mul ((hxi.mul hcj).sub (hxj.mul hci))).congr_of_eventuallyEq hev
    have hJu_ev : quantumAngularMomentumOp i j u =ᶠ[𝓝 x]
        fun y ↦ (R √(∑ k, y k ^ 2) : ℂ) * quantumAngularMomentumOp i j Y y := by
      have hne_ev : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_compl_singleton.mem_nhds hx_ne
      have hR_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ R √(∑ k, y k ^ 2) :=
        hnorm_cd.continuousAt.eventually
          ((hR.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num))
      have hY_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Y y :=
        (hY.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
      filter_upwards [hne_ev, hR_ev, hY_ev] with y hy_ne hRy hYy
      exact quantumAngularMomentumOp_radial_mul i j hy_ne hRy hYy
    have hcongr : quantumAngularMomentumOp i j (quantumAngularMomentumOp i j u) x =
        quantumAngularMomentumOp i j
          (fun y ↦ (R √(∑ k, y k ^ 2) : ℂ) * quantumAngularMomentumOp i j Y y) x := by
      rw [quantumAngularMomentumOp_def, quantumAngularMomentumOp_def,
        coordPartialDeriv_congr j hJu_ev, coordPartialDeriv_congr i hJu_ev]
    rw [hcongr]
    exact quantumAngularMomentumOp_radial_mul i j hx_ne
      (hR.differentiableAt (by norm_num)) (hJY_cd.differentiableAt one_ne_zero)
  have hmain : quantizedCurvedHamiltonian (-κ) (curvedKCPotential (-κ) Q) u x =
      (kcRadialSphereOp κ d l Q R r : ℂ) * Y x := by
    rw [quantizedCurvedHamiltonian_eq_radialAngular (-κ) (curvedKCPotential (-κ) Q) hx_ne hu_cd]
    dsimp only [u]
    rw [show √(∑ i, x i ^ 2) = r from rfl, hrad2, hrad1, hang, hY_eig, curvedKCPotential_neg,
      kcRadialSphereOp_def]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    push_cast
    field_simp [hr_ne]
    ring
  have hpos_rad : 0 < 1 + -κ * ∑ k, x k ^ 2 := by
    rw [show 1 + -κ * ∑ k, x k ^ 2 = 1 - κ * r ^ 2 by
      rw [show ∑ k, x k ^ 2 = r ^ 2 from (sq_sqrt_sum_sq x).symm]; ring]
    exact one_sub_mul_sq_pos_of_mem_Ioo hκ hr
  have hmom := quantizedCurvedHamiltonian_eq_deformedMomentum_angular (curvedKCPotential (-κ) Q)
    hx_ne hpos_rad hu_cd
  refine ⟨hmain, ?_⟩
  rw [hmain, show √(∑ i, x i ^ 2) = r from rfl] at hmom
  push_cast at hmom
  linear_combination -hmom

/-- Concrete non-vacuous `s`-wave (`l = 0`, `Y = 1`) specialization of
`quantizedCurvedHamiltonian_mul_angularEigenfunction`: on any pure radial wavefunction
`u(y) = R(‖y‖)`, `quantizedCurvedHamiltonian` reduces directly to `kcRadialSphereOp κ d 0 Q R r`. -/
theorem quantizedCurvedHamiltonian_radial_sWave {d : ℕ} {κ Q : ℝ} {R : ℝ → ℝ} {x : Fin d → ℝ}
    (hκ : 0 < κ) (hr : √(∑ i, x i ^ 2) ∈ Set.Ioo 0 (1 / √κ))
    (hR : ContDiffAt ℝ 2 R √(∑ i, x i ^ 2)) :
    quantizedCurvedHamiltonian (-κ) (curvedKCPotential (-κ) Q)
        (fun y ↦ (R √(∑ i, y i ^ 2) : ℂ)) x =
      (kcRadialSphereOp κ d 0 Q R √(∑ i, x i ^ 2) : ℂ) := by
  have h := (quantizedCurvedHamiltonian_mul_angularEigenfunction (d := d) (l := 0) (Q := Q)
    (Y := fun _ ↦ 1) hκ hr hR contDiffAt_const (fun _ _ ↦ rfl) (by simp)).1
  simpa using h

end Papers.arxiv_2206_01033
