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

public import PaperLib.Analysis.OrthogonalPolynomials.Romanovski
public import Papers.arxiv_2206_01033.DeformedSupersymmetry

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Classical-to-Quantum Reduction and Bound-State Spectrum of the Spherical Kepler–Coulomb Problem

Formalization under standard Lean axioms of the classical nonlinear Lagrangian and Hamiltonian in
constant-curvature coordinates, the quantized Euclidean curved-space Hamiltonian and its
hyperspherical separation, the radial Schrödinger operator and its formal self-adjointness and
gauge equivalence to the deformed/position-dependent-mass Schrödinger equation, and the complete
pure Kepler–Coulomb bound-state spectrum, Romanovski and complex Jacobi eigenfunctions, and `L²`
normalizability on `(0, 1 / √κ)` from Section 2 of C. Quesne, *Quasi-exactly solvable extensions
of the Kepler–Coulomb potential on the sphere*, Annals of Physics **451** (2023), 169265
(`arXiv:2206.01033v3`).

## Main declarations

* **Classical nonlinear mechanics**: `classicalAngularMomentum`, `classicalAngularMomentum_def`,
  `classicalAngularMomentum_self`, `classicalAngularMomentum_swap`, `curvedLagrangian`,
  `nonlinearOscillatorPotential`, `curvedKCPotential`, `curvedKCPotential_neg`,
  `curvedHamiltonian`, `sum_sq_mul_sum_sq_sub_sq_sum_mul`, `curvedHamiltonian_eq_angularMomentum`,
  `deriv_curvedLagrangian_update`, `curvedLagrangian_legendreTransform`.
* **Hyperspherical radial Schrödinger operator and gauge equivalence**:
  `kcRadialSphereOp`, `kcRadialSphereOp_def`, `kcRadialSphereOp_kinetic_eq_sturmLiouville`,
  `kcRadialSphereOp_lagrangeGreen_integral`, `kcRadialSphereOp_integral_symm_of_wronskian_eq`,
  `deformedSchrodingerOp_kcRadialGauge_sub`, `kcRadialSphereOp_eq_mul_iff_deformedSchrodingerOp`,
  `integrableOn_kcRadialGauge_sq_iff`.
* **Pure Kepler–Coulomb spectrum and Romanovski/Jacobi eigenstates**:
  `kcPrincipalQuantumNumber`, `kcBoundEnergyL`, `kcBoundEnergy`, `kcRomanovskiEigenstate`,
  `algebraMap_kcRomanovskiEigenstate_eq_jacobiPoly`,
  `algebraMap_kcRomanovskiEigenstate_kcEffectiveL_eq_jacobiPoly`,
  `deformedSchrodingerOp_kcRomanovskiEigenstate`,
  `deformedSchrodingerOp_kcRomanovskiEigenstate_kcEffectiveL`,
  `integrableOn_kcRomanovskiEigenstate_sq`, `integrableOn_kcRomanovskiEigenstate_kcEffectiveL_sq`,
  `exists_kcRomanovskiEigenstate_ne_zero`, `exists_kcRomanovskiEigenstate_kcEffectiveL_ne_zero`.

## Source correspondence

- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 2:
  `\label{eq:L}`, `\label{eq:KC-pot}` (`(2.1)`–`(2.3)`); `\label{eq:SE}`
  (`(2.5)`) and equivalence with `\label{eq:SE-def}`–`\label{eq:SE-def-1}` (`(2.6)`–`(2.7)`); and
  `(2.9)`–`(2.11)`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ContDiff Polynomial Topology

namespace Papers.arxiv_2206_01033

/-! ### 1. Classical Nonlinear Lagrangian, Hamiltonian, and Legendre Transform -/

/-- Classical angular momentum bivector component `J_{ij} = x_i p_j - x_j p_i` in `ℝ^d`. -/
noncomputable def classicalAngularMomentum {d : ℕ} (x p : Fin d → ℝ) (i j : Fin d) : ℝ :=
  x i * p j - x j * p i

lemma classicalAngularMomentum_def {d : ℕ} (x p : Fin d → ℝ) (i j : Fin d) :
    classicalAngularMomentum x p i j = x i * p j - x j * p i := rfl
@[simp, grind =] lemma classicalAngularMomentum_self {d : ℕ} (x p : Fin d → ℝ) (i : Fin d) :
    classicalAngularMomentum x p i i = 0 := sub_self _
@[simp] lemma classicalAngularMomentum_zero_left {d : ℕ} (p : Fin d → ℝ) (i j : Fin d) :
    classicalAngularMomentum 0 p i j = 0 := by simp [classicalAngularMomentum_def]
@[simp] lemma classicalAngularMomentum_zero_right {d : ℕ} (x : Fin d → ℝ) (i j : Fin d) :
    classicalAngularMomentum x 0 i j = 0 := by simp [classicalAngularMomentum_def]

/-- Skew-symmetry `J_{ji} = -J_{ij}` of the classical angular momentum components. -/
theorem classicalAngularMomentum_swap {d : ℕ} (x p : Fin d → ℝ) (i j : Fin d) :
    classicalAngularMomentum x p j i = -classicalAngularMomentum x p i j := by
  rw [classicalAngularMomentum_def, classicalAngularMomentum_def]; ring

/-- Classical Lagrangian in `d`-dimensional constant-curvature Darboux coordinates with
nonlinearity parameter `lam = -κ` and central potential `V(r)`. -/
noncomputable def curvedLagrangian {d : ℕ} (m lam : ℝ) (V : ℝ → ℝ) (x v : Fin d → ℝ) : ℝ :=
  (1 / 2) * m / (1 + lam * ∑ i, x i ^ 2) *
      ((∑ i, v i ^ 2) + lam * ∑ i, ∑ j with i < j, (x i * v j - x j * v i) ^ 2) -
    V √(∑ i, x i ^ 2)

lemma curvedLagrangian_def {d : ℕ} (m lam : ℝ) (V : ℝ → ℝ) (x v : Fin d → ℝ) :
    curvedLagrangian m lam V x v = (1 / 2) * m / (1 + lam * ∑ i, x i ^ 2) *
      ((∑ i, v i ^ 2) + lam * ∑ i, ∑ j with i < j, (x i * v j - x j * v i) ^ 2) -
        V √(∑ i, x i ^ 2) := rfl
@[simp, grind =] lemma curvedLagrangian_zero_lam {d : ℕ} (m : ℝ) (V : ℝ → ℝ) (x v : Fin d → ℝ) :
    curvedLagrangian m 0 V x v = (1 / 2) * m * (∑ i, v i ^ 2) - V √(∑ i, x i ^ 2) := by
  simp [curvedLagrangian_def]

/-- Mathews–Lakshmanan radial nonlinear oscillator potential `(1 / 2) m α² r² / (1 + λ r²)`. -/
noncomputable def nonlinearOscillatorPotential (m α lam r : ℝ) : ℝ :=
  (1 / 2) * m * α ^ 2 * r ^ 2 / (1 + lam * r ^ 2)

lemma nonlinearOscillatorPotential_def (m α lam r : ℝ) :
    nonlinearOscillatorPotential m α lam r = (1 / 2) * m * α ^ 2 * r ^ 2 / (1 + lam * r ^ 2) := rfl
@[simp, grind =] lemma nonlinearOscillatorPotential_zero_right (m α lam : ℝ) :
    nonlinearOscillatorPotential m α lam 0 = 0 := by simp [nonlinearOscillatorPotential_def]
@[simp, grind =] lemma nonlinearOscillatorPotential_zero_lam (m α r : ℝ) :
    nonlinearOscillatorPotential m α 0 r = (1 / 2) * m * α ^ 2 * r ^ 2 := by
  simp [nonlinearOscillatorPotential_def]

/-- Classical Kepler–Coulomb radial potential `-(Q / r) √(1 + λ r²)` with `lam = -κ`. -/
noncomputable def curvedKCPotential (lam Q r : ℝ) : ℝ := -Q / r * √(1 + lam * r ^ 2)

lemma curvedKCPotential_def (lam Q r : ℝ) :
    curvedKCPotential lam Q r = -Q / r * √(1 + lam * r ^ 2) := rfl
@[simp, grind =] lemma curvedKCPotential_zero_left (Q r : ℝ) :
    curvedKCPotential 0 Q r = -Q / r := by simp [curvedKCPotential_def]

/-- Spherical specialization `lam = -κ` of `curvedKCPotential`, recovering `-(Q / r) f(r)`. -/
@[simp, grind =] theorem curvedKCPotential_neg (κ Q r : ℝ) :
    curvedKCPotential (-κ) Q r = -Q / r * sphereFactor κ r := by
  rw [curvedKCPotential_def, sphereFactor_def]; congr 2; ring

/-- Decomposition of `kcSpherePotential` into `L (L + 1) / r²` and `curvedKCPotential (-κ) Q r`. -/
theorem kcSpherePotential_eq_add_curvedKCPotential (κ L Q r : ℝ) :
    kcSpherePotential κ L Q r = L * (L + 1) / r ^ 2 + curvedKCPotential (-κ) Q r := by
  rw [kcSpherePotential_def, curvedKCPotential_neg]; ring

/-- Classical Hamiltonian `H = (1 / (2 m)) (∑_i p_i² + λ (∑_i x_i p_i)²) + V(r)`. -/
noncomputable def curvedHamiltonian {d : ℕ} (m lam : ℝ) (V : ℝ → ℝ) (x p : Fin d → ℝ) : ℝ :=
  1 / (2 * m) * ((∑ i, p i ^ 2) + lam * (∑ i, x i * p i) ^ 2) + V √(∑ i, x i ^ 2)

lemma curvedHamiltonian_def {d : ℕ} (m lam : ℝ) (V : ℝ → ℝ) (x p : Fin d → ℝ) :
    curvedHamiltonian m lam V x p =
      1 / (2 * m) * ((∑ i, p i ^ 2) + lam * (∑ i, x i * p i) ^ 2) + V √(∑ i, x i ^ 2) := rfl
@[simp, grind =] lemma curvedHamiltonian_zero_lam {d : ℕ} (m : ℝ) (V : ℝ → ℝ) (x p : Fin d → ℝ) :
    curvedHamiltonian m 0 V x p = 1 / (2 * m) * (∑ i, p i ^ 2) + V √(∑ i, x i ^ 2) := by
  simp [curvedHamiltonian_def]

/-- **Binet–Cauchy / Lagrange identity** on `Fin d → ℝ`:
`(∑_i x_i²)(∑_i y_i²) - (∑_i x_i y_i)² = ∑_{i < j} (x_i y_j - x_j y_i)²`. -/
theorem sum_sq_mul_sum_sq_sub_sq_sum_mul {d : ℕ} (x y : Fin d → ℝ) :
    (∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2 =
      ∑ i, ∑ j with i < j, (x i * y j - x j * y i) ^ 2 := by
  let f : Fin d → Fin d → ℝ := fun i j ↦ (x i * y j - x j * y i) ^ 2
  have hdouble : ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j with i < j, f i j := by
    have hlt : ∑ i, ∑ j with i < j, f i j = ∑ i, ∑ j, if i < j then f i j else 0 := by
      simp_rw [Finset.sum_filter]
    have hgt : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [f]; congr 1; ring
    have hpoint : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
      intro i j; rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, lt_asymm hij]
      · simp [f]
      · simp [hji, lt_asymm hji]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpoint i j]
    simp_rw [Finset.sum_add_distrib]; rw [hgt, ← hlt]; ring
  have hexpand : ∑ i, ∑ j, f i j =
      2 * ((∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2) := by
    simp_rw [show ∀ i j, f i j = x i ^ 2 * y j ^ 2 + y i ^ 2 * x j ^ 2 -
        2 * ((x i * y i) * (x j * y j)) from fun i j ↦ by dsimp only [f]; ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  linarith

/-- **Angular-momentum decomposition of `curvedHamiltonian`**:
`H = (1 / (2 m)) ((1 + λ r²) ∑_i p_i² - λ ∑_{i < j} J_{ij}²) + V(r)`. -/
theorem curvedHamiltonian_eq_angularMomentum {d : ℕ} (m lam : ℝ) (V : ℝ → ℝ) (x p : Fin d → ℝ) :
    curvedHamiltonian m lam V x p =
      1 / (2 * m) * ((1 + lam * ∑ i, x i ^ 2) * (∑ i, p i ^ 2) -
        lam * ∑ i, ∑ j with i < j, classicalAngularMomentum x p i j ^ 2) + V √(∑ i, x i ^ 2) := by
  have hbc := sum_sq_mul_sum_sq_sub_sq_sum_mul x p
  simp_rw [← classicalAngularMomentum_def] at hbc; rw [curvedHamiltonian_def, ← hbc]; ring

/-- Radial-dot identity for `curvedLagrangian` whenever `1 + lam * ∑ i, x i ^ 2 ≠ 0`. -/
theorem curvedLagrangian_eq_radial_dot {d : ℕ} {lam : ℝ} {x : Fin d → ℝ}
    (m : ℝ) (V : ℝ → ℝ) (v : Fin d → ℝ) (hdenom : 1 + lam * ∑ i, x i ^ 2 ≠ 0) :
    curvedLagrangian m lam V x v = (1 / 2) * m * ((∑ i, v i ^ 2) -
      lam / (1 + lam * ∑ i, x i ^ 2) * (∑ i, x i * v i) ^ 2) - V √(∑ i, x i ^ 2) := by
  rw [curvedLagrangian_def, ← sum_sq_mul_sum_sq_sub_sq_sum_mul x v]; field_simp [hdenom]; ring

private lemma sum_update_eq_add_erase {d : ℕ} (F : Fin d → ℝ → ℝ) (v : Fin d → ℝ)
    (i : Fin d) (s : ℝ) :
    ∑ j, F j (Function.update v i s j) = F i s + ∑ j ∈ Finset.univ.erase i, F j (v j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg (F i s + ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

/-- Partial derivative `HasDerivAt` of `curvedLagrangian` with respect to velocity `v i`. -/
theorem hasDerivAt_curvedLagrangian_update {d : ℕ} {lam : ℝ} {x : Fin d → ℝ}
    (m : ℝ) (V : ℝ → ℝ) (v : Fin d → ℝ) (i : Fin d) (hdenom : 1 + lam * ∑ j, x j ^ 2 ≠ 0) :
    HasDerivAt (fun s ↦ curvedLagrangian m lam V x (Function.update v i s))
      (m * (v i - lam / (1 + lam * ∑ j, x j ^ 2) * (∑ j, x j * v j) * x i)) (v i) := by
  have hsq : HasDerivAt (fun s ↦ ∑ j, Function.update v i s j ^ 2) (2 * v i) (v i) := by
    rw [funext (sum_update_eq_add_erase (fun _ u ↦ u ^ 2) v i)]
    exact ((hasDerivAt_pow 2 (v i)).add_const _).congr_deriv (by ring)
  have hlin : HasDerivAt (fun s ↦ ∑ j, x j * Function.update v i s j) (x i) (v i) := by
    rw [funext (sum_update_eq_add_erase (fun j u ↦ x j * u) v i)]
    exact (((hasDerivAt_id (v i)).const_mul (x i)).add_const _).congr_deriv (by ring)
  rw [funext fun s ↦ curvedLagrangian_eq_radial_dot m V (Function.update v i s) hdenom]
  refine ((((hsq.fun_sub ((hlin.fun_pow 2).const_mul
      (lam / (1 + lam * ∑ j, x j ^ 2)))).const_mul ((1 / 2) * m))).sub_const _).congr_deriv ?_
  rw [Function.update_eq_self]; ring

/-- Conjugate momentum formula `∂L / ∂v_i = m (v_i - (λ / (1 + λ r²)) (∑_j x_j v_j) x_i)`. -/
theorem deriv_curvedLagrangian_update {d : ℕ} {lam : ℝ} {x : Fin d → ℝ}
    (m : ℝ) (V : ℝ → ℝ) (v : Fin d → ℝ) (i : Fin d) (hdenom : 1 + lam * ∑ j, x j ^ 2 ≠ 0) :
    deriv (fun s ↦ curvedLagrangian m lam V x (Function.update v i s)) (v i) =
      m * (v i - lam / (1 + lam * ∑ j, x j ^ 2) * (∑ j, x j * v j) * x i) :=
  (hasDerivAt_curvedLagrangian_update m V v i hdenom).deriv

/-- **Exact Legendre transform equivalence** between `curvedLagrangian` and `curvedHamiltonian`:
for `m ≠ 0` and `1 + lam * ∑ i, x i ^ 2 ≠ 0`, `p_i = ∂L / ∂v_i` satisfies
`∑_i p_i v_i - L(x, v) = H(x, p)`. -/
theorem curvedLagrangian_legendreTransform {d : ℕ} {m lam : ℝ} {x : Fin d → ℝ}
    (V : ℝ → ℝ) (v : Fin d → ℝ) (hm : m ≠ 0) (hdenom : 1 + lam * ∑ i, x i ^ 2 ≠ 0) :
    let p : Fin d → ℝ := fun i ↦
      deriv (fun s ↦ curvedLagrangian m lam V x (Function.update v i s)) (v i)
    (∀ i, p i = m * (v i - lam / (1 + lam * ∑ j, x j ^ 2) * (∑ j, x j * v j) * x i)) ∧
      (∑ i, p i * v i) - curvedLagrangian m lam V x v = curvedHamiltonian m lam V x p := by
  intro p
  have hp : ∀ i, p i = m * (v i - lam / (1 + lam * ∑ j, x j ^ 2) * (∑ j, x j * v j) * x i) :=
    fun i ↦ deriv_curvedLagrangian_update m V v i hdenom
  refine ⟨hp, ?_⟩
  set R2 : ℝ := ∑ i, x i ^ 2; set V2 : ℝ := ∑ i, v i ^ 2
  set XV : ℝ := ∑ i, x i * v i; set D : ℝ := 1 + lam * R2
  have hpv : ∑ i, p i * v i = m * (V2 - lam / D * XV ^ 2) := by
    rw [Finset.sum_congr rfl fun i _ ↦ show p i * v i =
        m * v i ^ 2 - m * (lam / D * XV) * (x i * v i) by rw [hp i]; dsimp only [R2, XV, D]; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hxp : ∑ i, x i * p i = m * XV / D := by
    rw [Finset.sum_congr rfl fun i _ ↦ show x i * p i =
        m * (x i * v i) - m * (lam / D * XV) * x i ^ 2 by rw [hp i]; dsimp only [R2, XV, D]; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hD : D = 1 + lam * R2 := rfl; field_simp [hdenom]; rw [hD]; ring
  have hp2 : ∑ i, p i ^ 2 =
      m ^ 2 * (V2 - 2 * (lam / D) * XV ^ 2 + (lam / D) ^ 2 * XV ^ 2 * R2) := by
    rw [Finset.sum_congr rfl fun i _ ↦ show p i ^ 2 =
        m ^ 2 * v i ^ 2 - 2 * m ^ 2 * (lam / D * XV) * (x i * v i) +
          m ^ 2 * (lam / D * XV) ^ 2 * x i ^ 2 by rw [hp i]; dsimp only [R2, XV, D]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]; ring
  rw [hpv, curvedLagrangian_eq_radial_dot m V v hdenom, curvedHamiltonian_def, hp2, hxp]
  change m * (V2 - lam / D * XV ^ 2) - ((1 / 2) * m * (V2 - lam / D * XV ^ 2) - V √R2) =
    1 / (2 * m) * (m ^ 2 * (V2 - 2 * (lam / D) * XV ^ 2 + (lam / D) ^ 2 * XV ^ 2 * R2) +
      lam * (m * XV / D) ^ 2) + V √R2
  have hD : D = 1 + lam * R2 := rfl; field_simp [hm, hdenom]; rw [hD]; ring

/-! ### 2. Hyperspherical Radial Schrödinger Operator and Gauge Equivalence -/

/-- Hyperspherical radial Schrödinger differential operator on the `d`-dimensional sphere:
`-(1 - κ r²) R'' - ((d - 1 - d κ r²) / r) R' + (l (l + d - 2) / r²) R - (Q / r) f(r) R`. -/
noncomputable def kcRadialSphereOp (κ : ℝ) (d l : ℕ) (Q : ℝ) (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 - κ * r ^ 2) * deriv (deriv R) r -
    ((d : ℝ) - 1 - (d : ℝ) * κ * r ^ 2) / r * deriv R r +
    (l : ℝ) * ((l : ℝ) + (d : ℝ) - 2) / r ^ 2 * R r -
    Q / r * sphereFactor κ r * R r

lemma kcRadialSphereOp_def (κ : ℝ) (d l : ℕ) (Q : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    kcRadialSphereOp κ d l Q R r = -(1 - κ * r ^ 2) * deriv (deriv R) r -
      ((d : ℝ) - 1 - (d : ℝ) * κ * r ^ 2) / r * deriv R r +
      (l : ℝ) * ((l : ℝ) + (d : ℝ) - 2) / r ^ 2 * R r - Q / r * sphereFactor κ r * R r := rfl
@[simp] lemma kcRadialSphereOp_zero_right (κ : ℝ) (d l : ℕ) (Q r : ℝ) :
    kcRadialSphereOp κ d l Q 0 r = 0 := by simp [kcRadialSphereOp_def]
lemma kcRadialSphereOp_const_mul (κ : ℝ) (d l : ℕ) (Q c : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    kcRadialSphereOp κ d l Q (fun s ↦ c * R s) r = c * kcRadialSphereOp κ d l Q R r := by
  have hd1 : deriv (fun s ↦ c * R s) = fun s ↦ c * deriv R s :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [kcRadialSphereOp_def, kcRadialSphereOp_def, hd1, deriv_const_mul_field]; ring
lemma kcRadialSphereOp_congr {κ : ℝ} {d l : ℕ} {Q : ℝ} {R₁ R₂ : ℝ → ℝ} {r : ℝ}
    (hR : R₁ =ᶠ[𝓝 r] R₂) :
    kcRadialSphereOp κ d l Q R₁ r = kcRadialSphereOp κ d l Q R₂ r := by
  have hd1 : deriv R₁ =ᶠ[𝓝 r] deriv R₂ := hR.deriv
  rw [kcRadialSphereOp_def, kcRadialSphereOp_def, hR.self_of_nhds, hd1.self_of_nhds, hd1.deriv_eq]

private lemma hasDerivAt_of_contDiffAt_two' {g : ℝ → ℝ} {r : ℝ} (hg : ContDiffAt ℝ 2 g r) :
    HasDerivAt g (deriv g r) r := (hg.differentiableAt (by norm_num)).hasDerivAt
private lemma hasDerivAt_deriv_of_contDiffAt_two' {g : ℝ → ℝ} {r : ℝ} (hg : ContDiffAt ℝ 2 g r) :
    HasDerivAt (deriv g) (deriv (deriv g) r) r :=
  ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
private lemma hasDerivAt_sphereFactor_mul_rpow_mul_deriv {κ r : ℝ} {d : ℕ} {R : ℝ → ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) (hR : ContDiffAt ℝ 2 R r) :
    HasDerivAt (fun s ↦ sphereFactor κ s * s ^ ((d : ℝ) - 1) * deriv R s)
      ((-κ * r / sphereFactor κ r * r ^ ((d : ℝ) - 1) +
          sphereFactor κ r * (((d : ℝ) - 1) * r ^ ((d : ℝ) - 2))) * deriv R r +
        sphereFactor κ r * r ^ ((d : ℝ) - 1) * deriv (deriv R) r) r :=
  (((hasDerivAt_sphereFactor hκ hr).fun_mul
    (Real.hasDerivAt_rpow_const (p := (d : ℝ) - 1) (Or.inl hr.1.ne'))).congr_deriv
      (by ring_nf)).fun_mul (hasDerivAt_deriv_of_contDiffAt_two' hR)

/-- **Sturm–Liouville divergence form** of the radial kinetic operator on `(0, 1 / √κ)`:
`-(1 - κ r²) R'' - ((d - 1 - d κ r²) / r) R' = -(f(r) / r^{d - 1}) (f(r) r^{d - 1} R')'`. -/
theorem kcRadialSphereOp_kinetic_eq_sturmLiouville {κ r : ℝ} {d : ℕ} {R : ℝ → ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) (hR : ContDiffAt ℝ 2 R r) :
    -(1 - κ * r ^ 2) * deriv (deriv R) r - ((d : ℝ) - 1 - (d : ℝ) * κ * r ^ 2) / r * deriv R r =
      -sphereFactor κ r / r ^ ((d : ℝ) - 1) *
        deriv (fun s ↦ sphereFactor κ s * s ^ ((d : ℝ) - 1) * deriv R s) r := by
  rw [(hasDerivAt_sphereFactor_mul_rpow_mul_deriv hκ hr hR).deriv]
  have hfne := sphereFactor_ne_zero hκ hr; have hrne := hr.1.ne'
  have hrp_ne : r ^ ((d : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hr.1 _).ne'
  have hrp_div : r ^ ((d : ℝ) - 2) / r ^ ((d : ℝ) - 1) = 1 / r := by
    rw [← Real.rpow_sub hr.1, show (d : ℝ) - 2 - ((d : ℝ) - 1) = -1 by ring, Real.rpow_neg_one,
      one_div]
  calc -(1 - κ * r ^ 2) * deriv (deriv R) r -
          ((d : ℝ) - 1 - (d : ℝ) * κ * r ^ 2) / r * deriv R r
      = -sphereFactor κ r ^ 2 * deriv (deriv R) r +
          (κ * r - sphereFactor κ r ^ 2 * ((d : ℝ) - 1) * (1 / r)) * deriv R r := by
        rw [sq_sphereFactor_of_mem_Ioo hκ hr]; field_simp [hrne]; ring
    _ = -sphereFactor κ r ^ 2 * deriv (deriv R) r +
          (κ * r - sphereFactor κ r ^ 2 * ((d : ℝ) - 1) *
            (r ^ ((d : ℝ) - 2) / r ^ ((d : ℝ) - 1))) * deriv R r := by rw [hrp_div]
    _ = _ := by field_simp [hfne, hrp_ne]; ring

/-- Pointwise Lagrange–Green differential identity for `kcRadialSphereOp` with respect to the
radial volume weight `(sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1)` on `(0, 1 / √κ)`. -/
theorem hasDerivAt_kcRadialSphereOp_wronskian {κ r : ℝ} {d l : ℕ} {Q : ℝ} {R₁ R₂ : ℝ → ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ))
    (hR₁ : ContDiffAt ℝ 2 R₁ r) (hR₂ : ContDiffAt ℝ 2 R₂ r) :
    HasDerivAt
      (fun s ↦ sphereFactor κ s * s ^ ((d : ℝ) - 1) * (deriv R₁ s * R₂ s - R₁ s * deriv R₂ s))
      ((sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1) *
        (R₁ r * kcRadialSphereOp κ d l Q R₂ r - kcRadialSphereOp κ d l Q R₁ r * R₂ r)) r := by
  have hd₁ := hasDerivAt_sphereFactor_mul_rpow_mul_deriv (d := d) hκ hr hR₁
  have hd₂ := hasDerivAt_sphereFactor_mul_rpow_mul_deriv (d := d) hκ hr hR₂
  rw [show (fun s ↦ sphereFactor κ s * s ^ ((d : ℝ) - 1) *
      (deriv R₁ s * R₂ s - R₁ s * deriv R₂ s)) =
      fun s ↦ (sphereFactor κ s * s ^ ((d : ℝ) - 1) * deriv R₁ s) * R₂ s -
        R₁ s * (sphereFactor κ s * s ^ ((d : ℝ) - 1) * deriv R₂ s) from funext fun _ ↦ by ring]
  refine ((hd₁.fun_mul (hasDerivAt_of_contDiffAt_two' hR₂)).fun_sub
    ((hasDerivAt_of_contDiffAt_two' hR₁).fun_mul hd₂)).congr_deriv ?_
  have hfne := sphereFactor_ne_zero hκ hr
  have hrp_ne : r ^ ((d : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hr.1 _).ne'
  have hkin : ∀ {R : ℝ → ℝ}, ContDiffAt ℝ 2 R r →
      (sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1) *
        (-(1 - κ * r ^ 2) * deriv (deriv R) r -
          ((d : ℝ) - 1 - (d : ℝ) * κ * r ^ 2) / r * deriv R r) =
      -((-κ * r / sphereFactor κ r * r ^ ((d : ℝ) - 1) +
          sphereFactor κ r * (((d : ℝ) - 1) * r ^ ((d : ℝ) - 2))) * deriv R r +
        sphereFactor κ r * r ^ ((d : ℝ) - 1) * deriv (deriv R) r) := fun hR ↦ by
    have hsl := kcRadialSphereOp_kinetic_eq_sturmLiouville (d := d) hκ hr hR
    rw [(hasDerivAt_sphereFactor_mul_rpow_mul_deriv (d := d) hκ hr hR).deriv] at hsl
    rw [hsl]; field_simp [hfne, hrp_ne]
  rw [kcRadialSphereOp_def, kcRadialSphereOp_def]
  linear_combination -R₁ r * hkin hR₂ + R₂ r * hkin hR₁

private lemma continuousAt_kcRadialSphereOp {r : ℝ} (κ : ℝ) (d l : ℕ) (Q : ℝ) {R : ℝ → ℝ}
    (hr : 0 < r) (hR : ContDiffAt ℝ 2 R r) :
    ContinuousAt (kcRadialSphereOp κ d l Q R) r := by
  have hd1_cd : ContDiffAt ℝ 1 (deriv R) r := by simpa using hR.derivWithin (m := 1) (by norm_num)
  have hd2_cd : ContDiffAt ℝ 0 (deriv (deriv R)) r := by
    simpa using hd1_cd.derivWithin (m := 0) (by norm_num)
  have hc1 : ContinuousAt (fun s ↦ -(1 - κ * s ^ 2) * deriv (deriv R) s) r :=
    ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).neg).mul
      hd2_cd.continuousAt
  have hc2 : ContinuousAt (fun s ↦ ((d : ℝ) - 1 - (d : ℝ) * κ * s ^ 2) / s * deriv R s) r :=
    (((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).div
      continuousAt_id hr.ne')).mul hd1_cd.continuousAt
  have hc3 : ContinuousAt (fun s ↦ (l : ℝ) * ((l : ℝ) + (d : ℝ) - 2) / s ^ 2 * R s) r :=
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hr.ne')).mul hR.continuousAt
  have hc4 : ContinuousAt (fun s ↦ Q / s * sphereFactor κ s * R s) r :=
    ((continuousAt_const.div continuousAt_id hr.ne').mul
      (continuous_sphereFactor κ).continuousAt).mul hR.continuousAt
  exact ((hc1.sub hc2).add hc3).sub hc4

private lemma intervalIntegrable_kcRadialWeight_mul {κ a b : ℝ} (d : ℕ) (F G : ℝ → ℝ)
    (hκ : 0 < κ) (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Ioo 0 (1 / √κ))
    (hF : ∀ r ∈ Set.Icc a b, ContinuousAt F r) (hG : ∀ r ∈ Set.Icc a b, ContinuousAt G r) :
    IntervalIntegrable (fun r ↦ (sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1) * (F r * G r))
      volume a b := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]; intro r hr
  have hr_oo := hsub hr
  exact (((continuous_sphereFactor κ).continuousAt.inv₀ (sphereFactor_ne_zero hκ hr_oo)).mul
    (continuousAt_id.rpow_const (p := (d : ℝ) - 1) (Or.inl hr_oo.1.ne')) |>.mul
      ((hF r hr).mul (hG r hr))).continuousWithinAt

/-- **Integral Lagrange–Green identity** for `kcRadialSphereOp` on any compact subinterval
`[a, b] ⊆ (0, 1 / √κ)` with respect to `(sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1)`. -/
theorem kcRadialSphereOp_lagrangeGreen_integral {κ a b : ℝ} {d l : ℕ} {Q : ℝ} {R₁ R₂ : ℝ → ℝ}
    (hκ : 0 < κ) (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Ioo 0 (1 / √κ))
    (hR₁ : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ 2 R₁ r)
    (hR₂ : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ 2 R₂ r) :
    ∫ r in a..b, (sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1) *
        (R₁ r * kcRadialSphereOp κ d l Q R₂ r - kcRadialSphereOp κ d l Q R₁ r * R₂ r) =
      sphereFactor κ b * b ^ ((d : ℝ) - 1) * (deriv R₁ b * R₂ b - R₁ b * deriv R₂ b) -
        sphereFactor κ a * a ^ ((d : ℝ) - 1) * (deriv R₁ a * R₂ a - R₁ a * deriv R₂ a) := by
  have huIcc : ∀ r ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ sphereFactor κ s * s ^ ((d : ℝ) - 1) *
        (deriv R₁ s * R₂ s - R₁ s * deriv R₂ s))
        ((sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1) *
          (R₁ r * kcRadialSphereOp κ d l Q R₂ r - kcRadialSphereOp κ d l Q R₁ r * R₂ r)) r := by
    rw [Set.uIcc_of_le hab]
    exact fun r hr ↦ hasDerivAt_kcRadialSphereOp_wronskian hκ (hsub hr) (hR₁ r hr) (hR₂ r hr)
  have hi₁ := intervalIntegrable_kcRadialWeight_mul d R₁ (kcRadialSphereOp κ d l Q R₂) hκ hab hsub
    (fun r hr ↦ (hR₁ r hr).continuousAt)
    (fun r hr ↦ continuousAt_kcRadialSphereOp κ d l Q (hsub hr).1 (hR₂ r hr))
  have hi₂ := intervalIntegrable_kcRadialWeight_mul d (kcRadialSphereOp κ d l Q R₁) R₂ hκ hab hsub
    (fun r hr ↦ continuousAt_kcRadialSphereOp κ d l Q (hsub hr).1 (hR₁ r hr))
    (fun r hr ↦ (hR₂ r hr).continuousAt)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt huIcc
    ((hi₁.sub hi₂).congr fun r _ ↦ (mul_sub _ _ _).symm)

/-- **Formal self-adjointness (symmetric integration by parts)** of `kcRadialSphereOp` on
`[a, b] ⊆ (0, 1 / √κ)` whenever the weighted Wronskian flux agrees at `a` and `b`. -/
theorem kcRadialSphereOp_integral_symm_of_wronskian_eq {κ a b : ℝ} {d l : ℕ} {Q : ℝ}
    {R₁ R₂ : ℝ → ℝ} (hκ : 0 < κ) (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Ioo 0 (1 / √κ))
    (hR₁ : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ 2 R₁ r)
    (hR₂ : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ 2 R₂ r)
    (hbc : sphereFactor κ b * b ^ ((d : ℝ) - 1) * (deriv R₁ b * R₂ b - R₁ b * deriv R₂ b) =
      sphereFactor κ a * a ^ ((d : ℝ) - 1) * (deriv R₁ a * R₂ a - R₁ a * deriv R₂ a)) :
    ∫ r in a..b, (sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1) *
        (R₁ r * kcRadialSphereOp κ d l Q R₂ r) =
      ∫ r in a..b, (sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1) *
        (kcRadialSphereOp κ d l Q R₁ r * R₂ r) := by
  have hi₁ := intervalIntegrable_kcRadialWeight_mul d R₁ (kcRadialSphereOp κ d l Q R₂) hκ hab hsub
    (fun r hr ↦ (hR₁ r hr).continuousAt)
    (fun r hr ↦ continuousAt_kcRadialSphereOp κ d l Q (hsub hr).1 (hR₂ r hr))
  have hi₂ := intervalIntegrable_kcRadialWeight_mul d (kcRadialSphereOp κ d l Q R₁) R₂ hκ hab hsub
    (fun r hr ↦ continuousAt_kcRadialSphereOp κ d l Q (hsub hr).1 (hR₁ r hr))
    (fun r hr ↦ (hR₂ r hr).continuousAt)
  have hlg := kcRadialSphereOp_lagrangeGreen_integral (d := d) (l := l) (Q := Q) hκ hab hsub hR₁ hR₂
  rw [hbc, sub_self, show (fun r ↦ (sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1) *
      (R₁ r * kcRadialSphereOp κ d l Q R₂ r - kcRadialSphereOp κ d l Q R₁ r * R₂ r)) =
      fun r ↦ (sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1) * (R₁ r * kcRadialSphereOp κ d l Q R₂ r) -
        (sphereFactor κ r)⁻¹ * r ^ ((d : ℝ) - 1) * (kcRadialSphereOp κ d l Q R₁ r * R₂ r) from
      funext fun _ ↦ mul_sub _ _ _,
    intervalIntegral.integral_sub hi₁ hi₂] at hlg
  exact sub_eq_zero.mp hlg

/-- **Exact radial-to-deformed Schrödinger gauge identity**: under
`ψ(s) = s^{(d - 1) / 2} f(s)^{-1/2} R(s)` and `E = ℰ + κ (d - 1)² / 4`, the deformed Schrödinger
residual equals `r^{(d - 1) / 2} f(r)^{-1/2}` times the hyperspherical radial residual. -/
theorem deformedSchrodingerOp_kcRadialGauge_sub {κ r : ℝ} {d l : ℕ} {Q : ℝ} {R : ℝ → ℝ} (ℰ : ℝ)
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) (hR : ContDiffAt ℝ 2 R r) :
    deformedSchrodingerOp (sphereFactor κ) (kcSpherePotential κ (kcEffectiveL l d) Q)
        (fun s ↦ s ^ (((d : ℝ) - 1) / 2) * (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) * R s) r -
      (ℰ + κ * ((d : ℝ) - 1) ^ 2 / 4) *
        (r ^ (((d : ℝ) - 1) / 2) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) * R r) =
      r ^ (((d : ℝ) - 1) / 2) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) *
        (kcRadialSphereOp κ d l Q R r - ℰ * R r) := by
  set α : ℝ := ((d : ℝ) - 1) / 2; let g : ℝ → ℝ := fun s ↦ s ^ α * R s
  have hmem : Set.Ioo 0 (1 / √κ) ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
  have hkin : deformedKineticOp (sphereFactor κ)
      (fun s ↦ s ^ α * (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) * R s) r =
      -√(sphereFactor κ r) * deriv (fun s ↦ sphereFactor κ s * deriv g s) r := by
    rw [show (fun s ↦ s ^ α * (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) * R s) =
      fun s ↦ (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) * g s from funext fun _ ↦ by dsimp only [g]; ring]
    exact deformedKineticOp_rpow_neg_half_mul
      (Filter.eventually_of_mem hmem fun _ hs ↦ sphereFactor_pos hκ hs) g
  have hfg_ev : (fun s ↦ sphereFactor κ s * deriv g s) =ᶠ[𝓝 r]
      fun s ↦ α * (sphereFactor κ s * s ^ (α - 1)) * R s +
        (sphereFactor κ s * s ^ α) * deriv R s := by
    filter_upwards [hmem,
      (hR.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)] with s hs hRs
    have hdg : HasDerivAt g (α * s ^ (α - 1) * R s + s ^ α * deriv R s) s :=
      ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.1.ne')).fun_mul hRs.hasDerivAt).congr_deriv
        (by ring)
    rw [hdg.deriv]; ring
  have hdf1 := hasDerivAt_sphereFactor hκ hr
  have hdr_α1 : HasDerivAt (fun s ↦ sphereFactor κ s * s ^ (α - 1))
      (-κ * r / sphereFactor κ r * r ^ (α - 1) +
        sphereFactor κ r * ((α - 1) * r ^ (α - 2))) r :=
    (hdf1.fun_mul (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hr.1.ne'))).congr_deriv
      (by ring_nf)
  have hdr_α : HasDerivAt (fun s ↦ sphereFactor κ s * s ^ α)
      (-κ * r / sphereFactor κ r * r ^ α + sphereFactor κ r * (α * r ^ (α - 1))) r :=
    (hdf1.fun_mul (Real.hasDerivAt_rpow_const (p := α) (Or.inl hr.1.ne'))).congr_deriv (by ring)
  have hd_total := ((hdr_α1.const_mul α).fun_mul (hasDerivAt_of_contDiffAt_two' hR)).fun_add
    (hdr_α.fun_mul (hasDerivAt_deriv_of_contDiffAt_two' hR))
  have hfpos := sphereFactor_pos hκ hr; have hfne := hfpos.ne'; have hrne := hr.1.ne'
  have hsqrt_f : √(sphereFactor κ r) = sphereFactor κ r * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, show sphereFactor κ r * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) =
      (sphereFactor κ r) ^ (1 : ℝ) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
      ← Real.rpow_add hfpos]; norm_num
  have hkin_exp : -√(sphereFactor κ r) * deriv (fun s ↦ sphereFactor κ s * deriv g s) r =
      r ^ α * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) *
        (-(1 - κ * r ^ 2) * deriv (deriv R) r +
          (κ * r - 2 * α * (1 - κ * r ^ 2) / r) * deriv R r +
          (α * κ - α * (α - 1) * (1 - κ * r ^ 2) / r ^ 2) * R r) := by
    rw [hfg_ev.deriv_eq, hd_total.deriv, hsqrt_f,
      show r ^ (α - 1) = r ^ α / r by rw [Real.rpow_sub hr.1, Real.rpow_one],
      show r ^ (α - 2) = r ^ α / r ^ 2 by rw [Real.rpow_sub hr.1, Real.rpow_ofNat]]
    trans r ^ α * sphereFactor κ r ^ (-(1 / 2 : ℝ)) *
      (-sphereFactor κ r ^ 2 * deriv (deriv R) r +
        (κ * r - 2 * α * sphereFactor κ r ^ 2 / r) * deriv R r +
        (α * κ - α * (α - 1) * sphereFactor κ r ^ 2 / r ^ 2) * R r)
    · field_simp [hfne, hrne]; ring
    · rw [sq_sphereFactor_of_mem_Ioo hκ hr]
  change deformedSchrodingerOp (sphereFactor κ) (kcSpherePotential κ (kcEffectiveL l d) Q)
      (fun s ↦ s ^ α * sphereFactor κ s ^ (-(1 / 2 : ℝ)) * R s) r -
    (ℰ + κ * ((d : ℝ) - 1) ^ 2 / 4) * (r ^ α * sphereFactor κ r ^ (-(1 / 2 : ℝ)) * R r) =
    r ^ α * sphereFactor κ r ^ (-(1 / 2 : ℝ)) * (kcRadialSphereOp κ d l Q R r - ℰ * R r)
  rw [deformedSchrodingerOp_def, hkin, hkin_exp, kcSpherePotential_def, kcEffectiveL_def,
    kcRadialSphereOp_def]
  dsimp only [α]; field_simp [hrne]; ring

/-- **Pointwise Schrödinger eigenvalue equivalence**: `R` solves
`kcRadialSphereOp κ d l Q R r = ℰ * R r` iff `ψ(s) = s^{(d - 1) / 2} f(s)^{-1/2} R(s)` solves the
deformed equation with energy `E = ℰ + κ (d - 1)² / 4`. -/
theorem kcRadialSphereOp_eq_mul_iff_deformedSchrodingerOp {κ r : ℝ} {d l : ℕ} {Q : ℝ}
    {R : ℝ → ℝ} (ℰ : ℝ) (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) (hR : ContDiffAt ℝ 2 R r) :
    kcRadialSphereOp κ d l Q R r = ℰ * R r ↔
      deformedSchrodingerOp (sphereFactor κ) (kcSpherePotential κ (kcEffectiveL l d) Q)
        (fun s ↦ s ^ (((d : ℝ) - 1) / 2) * (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) * R s) r =
        (ℰ + κ * ((d : ℝ) - 1) ^ 2 / 4) *
          (r ^ (((d : ℝ) - 1) / 2) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) * R r) := by
  have hsub := deformedSchrodingerOp_kcRadialGauge_sub (d := d) (l := l) (Q := Q) ℰ hκ hr hR
  have hfac_ne : r ^ (((d : ℝ) - 1) / 2) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hr.1 _).ne'
      (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr) _).ne'
  rw [← sub_eq_zero, ← sub_eq_zero (a := deformedSchrodingerOp _ _ _ _), hsub,
    mul_eq_zero_iff_left hfac_ne]

/-- **Measure-preserving `L²` normalizability equivalence** between Lebesgue normalizability of
`ψ(r) = r^{(d - 1) / 2} f(r)^{-1/2} R(r)` and `(f(r))⁻¹ r^{d - 1}`-weighted normalizability of `R`
on `(0, 1 / √κ)`. -/
theorem integrableOn_kcRadialGauge_sq_iff {κ : ℝ} (d : ℕ) (R : ℝ → ℝ) (hκ : 0 < κ) :
    IntegrableOn
        (fun r ↦ (r ^ (((d : ℝ) - 1) / 2) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) * R r) ^ 2)
        (Set.Ioo 0 (1 / √κ)) volume ↔
      IntegrableOn (fun r ↦ R r ^ 2 * r ^ ((d : ℝ) - 1) / sphereFactor κ r)
        (Set.Ioo 0 (1 / √κ)) volume := by
  refine integrableOn_congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  have hr2 : (r ^ (((d : ℝ) - 1) / 2)) ^ 2 = r ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.1.le]; push_cast; ring_nf
  have hf2 : ((sphereFactor κ r) ^ (-(1 / 2 : ℝ))) ^ 2 = (sphereFactor κ r)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (sphereFactor_pos hκ hr).le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by push_cast; ring, Real.rpow_neg_one]
  rw [show (r ^ (((d : ℝ) - 1) / 2) * sphereFactor κ r ^ (-(1 / 2 : ℝ)) * R r) ^ 2 =
    (r ^ (((d : ℝ) - 1) / 2)) ^ 2 * (sphereFactor κ r ^ (-(1 / 2 : ℝ))) ^ 2 * R r ^ 2 by ring,
    hr2, hf2, div_eq_mul_inv]; ring

/-! ### 3. Pure Kepler–Coulomb Bound-State Spectrum and Romanovski / Jacobi Eigenfunctions -/

/-- Principal quantum number `n = nr + l + (d - 1) / 2` for the spherical Kepler–Coulomb problem. -/
noncomputable def kcPrincipalQuantumNumber (nr l d : ℕ) : ℝ :=
  (nr : ℝ) + (l : ℝ) + ((d : ℝ) - 1) / 2

lemma kcPrincipalQuantumNumber_def (nr l d : ℕ) :
    kcPrincipalQuantumNumber nr l d = (nr : ℝ) + (l : ℝ) + ((d : ℝ) - 1) / 2 := rfl
@[simp, grind =] lemma kcPrincipalQuantumNumber_eq_add_kcEffectiveL (nr l d : ℕ) :
    kcPrincipalQuantumNumber nr l d = (nr : ℝ) + kcEffectiveL l d + 1 := by
  rw [kcPrincipalQuantumNumber_def, kcEffectiveL_def]; ring
lemma kcPrincipalQuantumNumber_zero (l d : ℕ) :
    kcPrincipalQuantumNumber 0 l d = kcEffectiveL l d + 1 := by simp

/-- Positivity `0 < kcPrincipalQuantumNumber nr l d` in ambient dimension `d ≥ 2`. -/
theorem kcPrincipalQuantumNumber_pos {d : ℕ} (nr l : ℕ) (hd : 2 ≤ d) :
    0 < kcPrincipalQuantumNumber nr l d := by
  rw [kcPrincipalQuantumNumber_eq_add_kcEffectiveL]
  linarith [kcEffectiveL_gt_neg_one (l := l) hd, Nat.cast_nonneg (α := ℝ) nr]
theorem kcPrincipalQuantumNumber_ne_zero {d : ℕ} (nr l : ℕ) (hd : 2 ≤ d) :
    kcPrincipalQuantumNumber nr l d ≠ 0 := (kcPrincipalQuantumNumber_pos nr l hd).ne'

/-- Pure Kepler–Coulomb bound-state energy `E_{n_r}(κ, L, Q) = -Q² / (4 n²) + κ n²`
(`n = n_r + L + 1`). -/
noncomputable def kcBoundEnergyL (κ L Q : ℝ) (nr : ℕ) : ℝ :=
  -Q ^ 2 / (4 * ((nr : ℝ) + L + 1) ^ 2) + κ * ((nr : ℝ) + L + 1) ^ 2

lemma kcBoundEnergyL_def (κ L Q : ℝ) (nr : ℕ) :
    kcBoundEnergyL κ L Q nr =
      -Q ^ 2 / (4 * ((nr : ℝ) + L + 1) ^ 2) + κ * ((nr : ℝ) + L + 1) ^ 2 := rfl
@[simp, grind =] lemma kcBoundEnergyL_zero (κ L Q : ℝ) :
    kcBoundEnergyL κ L Q 0 = kcGroundEnergy κ L Q := by
  simp [kcBoundEnergyL_def, kcGroundEnergy_def]

/-- Shape-invariance spectral shift `E_{n_r}(κ, L + 1, Q) = E_{n_r + 1}(κ, L, Q)`. -/
theorem kcBoundEnergyL_add_one_left (κ L Q : ℝ) (nr : ℕ) :
    kcBoundEnergyL κ (L + 1) Q nr = kcBoundEnergyL κ L Q (nr + 1) := by
  rw [kcBoundEnergyL_def, kcBoundEnergyL_def, Nat.cast_add, Nat.cast_one]; ring_nf

/-- Pure Kepler–Coulomb bound-state energy `E_{n_r}(l, Q)` on the `d`-dimensional sphere. -/
noncomputable def kcBoundEnergy (κ : ℝ) (nr l d : ℕ) (Q : ℝ) : ℝ :=
  kcBoundEnergyL κ (kcEffectiveL l d) Q nr

lemma kcBoundEnergy_def (κ : ℝ) (nr l d : ℕ) (Q : ℝ) :
    kcBoundEnergy κ nr l d Q = kcBoundEnergyL κ (kcEffectiveL l d) Q nr := rfl
@[simp, grind =] lemma kcBoundEnergy_zero (κ : ℝ) (l d : ℕ) (Q : ℝ) :
    kcBoundEnergy κ 0 l d Q = kcGroundEnergy κ (kcEffectiveL l d) Q := by simp [kcBoundEnergy_def]

/-- Expression of `kcBoundEnergy` in terms of `n = kcPrincipalQuantumNumber nr l d`. -/
theorem kcBoundEnergy_eq_principalQuantumNumber (κ : ℝ) (nr l d : ℕ) (Q : ℝ) :
    kcBoundEnergy κ nr l d Q = -Q ^ 2 / (4 * kcPrincipalQuantumNumber nr l d ^ 2) +
      κ * kcPrincipalQuantumNumber nr l d ^ 2 := by
  rw [kcBoundEnergy_def, kcBoundEnergyL_def, kcPrincipalQuantumNumber_eq_add_kcEffectiveL]

/-- Angular-momentum shift `E_{n_r}(l + 1, Q) = E_{n_r + 1}(l, Q)` on the `d`-sphere. -/
theorem kcBoundEnergy_succ_angular (κ : ℝ) (nr l d : ℕ) (Q : ℝ) :
    kcBoundEnergy κ nr (l + 1) d Q = kcBoundEnergy κ (nr + 1) l d Q := by
  rw [kcBoundEnergy_def, kcEffectiveL_succ_left, kcBoundEnergyL_add_one_left, kcBoundEnergy_def]

/-- Bound-state wavefunction of the pure Kepler–Coulomb problem on the sphere in terms of the
Romanovski polynomial `R_{n_r}^{(Q / (n √κ), -n + 1)}(f(r) / (√κ r))` with `n = n_r + L + 1`. -/
noncomputable def kcRomanovskiEigenstate (κ L Q : ℝ) (nr : ℕ) (r : ℝ) : ℝ :=
  r ^ ((nr : ℝ) + L + 1) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-Q / (2 * ((nr : ℝ) + L + 1) * √κ) * Real.arcsin (√κ * r)) *
    (Polynomial.romanovskiPoly (Q / (((nr : ℝ) + L + 1) * √κ)) (-((nr : ℝ) + L)) nr).eval
      (sphereFactor κ r / (√κ * r))

lemma kcRomanovskiEigenstate_def (κ L Q : ℝ) (nr : ℕ) (r : ℝ) :
    kcRomanovskiEigenstate κ L Q nr r =
      r ^ ((nr : ℝ) + L + 1) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-Q / (2 * ((nr : ℝ) + L + 1) * √κ) * Real.arcsin (√κ * r)) *
        (Polynomial.romanovskiPoly (Q / (((nr : ℝ) + L + 1) * √κ)) (-((nr : ℝ) + L)) nr).eval
          (sphereFactor κ r / (√κ * r)) := rfl
@[simp, grind =] lemma kcRomanovskiEigenstate_zero (κ L Q r : ℝ) :
    kcRomanovskiEigenstate κ L Q 0 r = r ^ (L + 1) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-Q / ((2 * L + 2) * √κ) * Real.arcsin (√κ * r)) := by
  rw [kcRomanovskiEigenstate_def, Polynomial.romanovskiPoly_zero, Polynomial.eval_one, mul_one,
    Nat.cast_zero, zero_add, show 2 * (L + 1) = 2 * L + 2 by ring]

/-- **Complex Jacobi wavefunction representation**: over `ℂ`, `kcRomanovskiEigenstate` equals
`(-i)^{n_r}` times the complex Jacobi wavefunction with conjugate indices
`-n ± i Q / (2 n √κ)` and imaginary argument `i f(r) / (√κ r)` (`n = n_r + L + 1`). -/
theorem algebraMap_kcRomanovskiEigenstate_eq_jacobiPoly (κ L Q : ℝ) (nr : ℕ) (r : ℝ) :
    (algebraMap ℝ ℂ) (kcRomanovskiEigenstate κ L Q nr r) = (-Complex.I) ^ nr *
      ((algebraMap ℝ ℂ) (r ^ ((nr : ℝ) + L + 1) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-Q / (2 * ((nr : ℝ) + L + 1) * √κ) * Real.arcsin (√κ * r))) *
        (Polynomial.jacobiPoly ℂ
          (-(((nr : ℝ) + L + 1 : ℝ) : ℂ) +
            Complex.I * (Q : ℂ) / (2 * (((nr : ℝ) + L + 1 : ℝ) : ℂ) * (√κ : ℂ)))
          (-(((nr : ℝ) + L + 1 : ℝ) : ℂ) -
            Complex.I * (Q : ℂ) / (2 * (((nr : ℝ) + L + 1 : ℝ) : ℂ) * (√κ : ℂ)))
          nr).eval (Complex.I * (sphereFactor κ r : ℂ) / ((√κ : ℂ) * (r : ℂ)))) := by
  rw [kcRomanovskiEigenstate_def, map_mul, Polynomial.algebraMap_eval_romanovskiPoly,
    show ((-((nr : ℝ) + L) - 1 : ℝ) : ℂ) = -(((nr : ℝ) + L + 1 : ℝ) : ℂ) by push_cast; ring,
    show Complex.I * ((Q / (((nr : ℝ) + L + 1) * √κ) : ℝ) : ℂ) / 2 =
      Complex.I * (Q : ℂ) / (2 * (((nr : ℝ) + L + 1 : ℝ) : ℂ) * (√κ : ℂ)) by
      push_cast; rw [mul_div_assoc', div_div]; ring_nf,
    show Complex.I * ((sphereFactor κ r / (√κ * r) : ℝ) : ℂ) =
      Complex.I * (sphereFactor κ r : ℂ) / ((√κ : ℂ) * (r : ℂ)) by push_cast; ring]; ring

/-- Specialization of `algebraMap_kcRomanovskiEigenstate_eq_jacobiPoly` to `L = kcEffectiveL l d`
in terms of `n = kcPrincipalQuantumNumber nr l d`. -/
theorem algebraMap_kcRomanovskiEigenstate_kcEffectiveL_eq_jacobiPoly
    (κ : ℝ) (nr l d : ℕ) (Q r : ℝ) :
    let n := kcPrincipalQuantumNumber nr l d
    (algebraMap ℝ ℂ) (kcRomanovskiEigenstate κ (kcEffectiveL l d) Q nr r) = (-Complex.I) ^ nr *
      ((algebraMap ℝ ℂ) (r ^ n * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-Q / (2 * n * √κ) * Real.arcsin (√κ * r))) *
        (Polynomial.jacobiPoly ℂ (-(n : ℂ) + Complex.I * (Q : ℂ) / (2 * (n : ℂ) * (√κ : ℂ)))
          (-(n : ℂ) - Complex.I * (Q : ℂ) / (2 * (n : ℂ) * (√κ : ℂ))) nr).eval
          (Complex.I * (sphereFactor κ r : ℂ) / ((√κ : ℂ) * (r : ℂ)))) := by
  intro n; simpa only [n, kcPrincipalQuantumNumber_eq_add_kcEffectiveL] using
    algebraMap_kcRomanovskiEigenstate_eq_jacobiPoly κ (kcEffectiveL l d) Q nr r

private lemma contDiff_range_sum {n : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) : ContDiff ℝ ∞ (fun x ↦ ∑ k ∈ Finset.range n, f k x) := by
  induction n with
  | zero => simp [contDiff_const]
  | succ m ih => simpa only [Finset.sum_range_succ] using ih.add (hf m)
private lemma contDiff_polynomial_eval (P : ℝ[X]) : ContDiff ℝ ∞ (fun x ↦ P.eval x) := by
  rw [funext P.eval_eq_sum_range]
  exact contDiff_range_sum fun k ↦ contDiff_const.mul (contDiff_id.pow k)
private noncomputable def cotDerivPolyOp (n α : ℝ) (S : ℝ[X]) : ℝ[X] :=
  (Polynomial.C n * Polynomial.X - Polynomial.C (α / 2)) * S - (1 + Polynomial.X ^ 2) * S.derivative

private lemma hasDerivAt_angularRomanovskiFactor {κ n α θ : ℝ}
    (hκ : 0 < κ) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (S : ℝ[X]) :
    HasDerivAt
      (fun t ↦ (Real.sin t / √κ) ^ n * Real.exp (-(α / 2) * t) * S.eval (Real.cos t / Real.sin t))
      ((Real.sin θ / √κ) ^ n * Real.exp (-(α / 2) * θ) *
        (cotDerivPolyOp n α S).eval (Real.cos θ / Real.sin θ)) θ := by
  have hsqrt : 0 < √κ := Real.sqrt_pos.mpr hκ
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hdiv_pos : 0 < Real.sin θ / √κ := div_pos hsin_pos hsqrt
  have hdrpow : HasDerivAt (fun t ↦ (Real.sin t / √κ) ^ n)
      (n * (Real.sin θ / √κ) ^ n * (Real.cos θ / Real.sin θ)) θ := by
    refine (((Real.hasDerivAt_sin θ).div_const √κ).rpow_const
      (p := n) (Or.inl hdiv_pos.ne')).congr_deriv ?_
    have hrp := Real.rpow_add hdiv_pos (n - 1) 1; rw [sub_add_cancel, Real.rpow_one] at hrp
    rw [hrp]; field_simp [hsin_pos.ne', hsqrt.ne']
  have hdexp : HasDerivAt (fun t ↦ Real.exp (-(α / 2) * t))
      (Real.exp (-(α / 2) * θ) * -(α / 2)) θ := by
    simpa [mul_one] using ((hasDerivAt_id θ).const_mul (-(α / 2))).exp
  have hdcot : HasDerivAt (fun t ↦ Real.cos t / Real.sin t)
      (-(1 + (Real.cos θ / Real.sin θ) ^ 2)) θ := by
    refine ((Real.hasDerivAt_cos θ).fun_div (Real.hasDerivAt_sin θ) hsin_pos.ne').congr_deriv ?_
    field_simp [hsin_pos.ne']; linarith [Real.sin_sq_add_cos_sq θ]
  have hdpoly : HasDerivAt (fun t ↦ S.eval (Real.cos t / Real.sin t))
      (S.derivative.eval (Real.cos θ / Real.sin θ) *
        -(1 + (Real.cos θ / Real.sin θ) ^ 2)) θ := by
    simpa only [Function.comp_def] using (S.hasDerivAt (Real.cos θ / Real.sin θ)).comp θ hdcot
  refine ((hdrpow.fun_mul hdexp).fun_mul hdpoly).congr_deriv ?_
  dsimp only [cotDerivPolyOp]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]; ring

private lemma eval_cotDerivPolyOp_twice_romanovskiPoly (L α x : ℝ) (nr : ℕ) :
    let n : ℝ := (nr : ℝ) + L + 1
    let P : ℝ[X] := Polynomial.romanovskiPoly α (-((nr : ℝ) + L)) nr
    (cotDerivPolyOp n α (cotDerivPolyOp n α P)).eval x =
      (L * (L + 1) * (1 + x ^ 2) - n * α * x + (α ^ 2 / 4 - n ^ 2)) * P.eval x := by
  intro n P
  have hode := congrArg (Polynomial.eval x)
    (Polynomial.romanovskiPoly_ode α (-((nr : ℝ) + L)) nr)
  change (cotDerivPolyOp n α (cotDerivPolyOp n α P)).eval x = _
  dsimp only [cotDerivPolyOp, n, P] at hode ⊢
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.derivative_one, zero_mul, sub_zero, zero_add, mul_one,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
    Nat.cast_ofNat] at hode ⊢
  linear_combination (1 + x ^ 2) * hode

/-- **Exact Schrödinger eigenvalue equation for all pure Kepler–Coulomb Romanovski eigenstates**
(`n_r ∈ ℕ`) on `(0, 1 / √κ)` whenever `0 < κ` and `(nr : ℝ) + L + 1 ≠ 0`. -/
theorem deformedSchrodingerOp_kcRomanovskiEigenstate {κ L Q r : ℝ} {nr : ℕ}
    (hκ : 0 < κ) (hn : (nr : ℝ) + L + 1 ≠ 0) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    deformedSchrodingerOp (sphereFactor κ) (kcSpherePotential κ L Q)
        (kcRomanovskiEigenstate κ L Q nr) r =
      kcBoundEnergyL κ L Q nr * kcRomanovskiEigenstate κ L Q nr r := by
  have hsqrt : 0 < √κ := Real.sqrt_pos.mpr hκ
  set n : ℝ := (nr : ℝ) + L + 1; set α : ℝ := Q / (n * √κ)
  set P : ℝ[X] := Polynomial.romanovskiPoly α (-((nr : ℝ) + L)) nr
  let G : ℝ → ℝ := fun θ ↦ (Real.sin θ / √κ) ^ n * Real.exp (-(α / 2) * θ) *
    P.eval (Real.cos θ / Real.sin θ)
  have hψ_gauge : ∀ s ∈ Set.Ioo 0 (1 / √κ), kcRomanovskiEigenstate κ L Q nr s =
      (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) * G (Real.arcsin (√κ * s)) := fun s hs ↦ by
    have hlt := abs_lt.mp (sqrt_kap_mul_lt_one hκ hs)
    have hsin : Real.sin (Real.arcsin (√κ * s)) = √κ * s := Real.sin_arcsin hlt.1.le hlt.2.le
    have hexp_arg : -(α / 2) * Real.arcsin (√κ * s) =
        -Q / (2 * n * √κ) * Real.arcsin (√κ * s) := by dsimp only [α]; rw [div_div]; ring_nf
    dsimp only [G]
    rw [show Real.sin (Real.arcsin (√κ * s)) / √κ = s by
        rw [hsin, mul_div_cancel_left₀ s hsqrt.ne'],
      Real.cos_arcsin, mul_pow, Real.sq_sqrt hκ.le, ← sphereFactor_def, hsin, hexp_arg,
      kcRomanovskiEigenstate_def]; dsimp only [n, α, P]; ring
  set θ₀ : ℝ := Real.arcsin (√κ * r)
  have hlt := abs_lt.mp (sqrt_kap_mul_lt_one hκ hr)
  have hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨Real.arcsin_pos.mpr (mul_pos hsqrt hr.1),
    by rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin (by linarith) hlt.2 le_rfl⟩
  have hG_cd : ContDiffAt ℝ 2 G θ₀ := by
    have hsin_pos : 0 < Real.sin θ₀ :=
      Real.sin_pos_of_pos_of_lt_pi hθ₀.1 (by linarith [hθ₀.2, Real.pi_pos])
    exact (((Real.contDiff_sin.contDiffAt.div_const √κ).rpow_const_of_ne
      (div_pos hsin_pos hsqrt).ne').mul (contDiffAt_const.mul contDiffAt_id).exp).mul
      (((contDiff_polynomial_eval P).contDiffAt.of_le (by simp)).comp θ₀
        (Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt hsin_pos.ne'))
  have hdG_ev : deriv G =ᶠ[𝓝 θ₀] fun θ ↦ (Real.sin θ / √κ) ^ n * Real.exp (-(α / 2) * θ) *
      (cotDerivPolyOp n α P).eval (Real.cos θ / Real.sin θ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ₀] with θ hθ
    exact (hasDerivAt_angularRomanovskiFactor hκ hθ P).deriv
  have hddG : deriv (deriv G) θ₀ = (Real.sin θ₀ / √κ) ^ n * Real.exp (-(α / 2) * θ₀) *
      (cotDerivPolyOp n α (cotDerivPolyOp n α P)).eval (Real.cos θ₀ / Real.sin θ₀) := by
    rw [hdG_ev.deriv_eq, (hasDerivAt_angularRomanovskiFactor hκ hθ₀ (cotDerivPolyOp n α P)).deriv]
  have hkin : deformedKineticOp (sphereFactor κ) (kcRomanovskiEigenstate κ L Q nr) r =
      -κ * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) * deriv (deriv G) θ₀ := by
    rw [deformedKineticOp_congr Filter.EventuallyEq.rfl
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hψ_gauge)]
    exact deformedKineticOp_sphereFactor_comp_arcsin hκ hr hG_cd
  have hcot₀ : Real.cos θ₀ / Real.sin θ₀ = sphereFactor κ r / (√κ * r) := by
    dsimp only [θ₀]; rw [Real.cos_arcsin, mul_pow, Real.sq_sqrt hκ.le, ← sphereFactor_def,
      Real.sin_arcsin hlt.1.le hlt.2.le]
  have hcot_sq : 1 + (sphereFactor κ r / (√κ * r)) ^ 2 = 1 / (κ * r ^ 2) := by
    field_simp [hsqrt.ne', hr.1.ne']
    rw [Real.sq_sqrt hκ.le, sq_sphereFactor_of_mem_Ioo hκ hr]; ring
  have hpoly_id := eval_cotDerivPolyOp_twice_romanovskiPoly L α (Real.cos θ₀ / Real.sin θ₀) nr
  dsimp only at hpoly_id
  set S : ℝ := L * (L + 1) * (1 + (Real.cos θ₀ / Real.sin θ₀) ^ 2) -
    n * α * (Real.cos θ₀ / Real.sin θ₀) + (α ^ 2 / 4 - n ^ 2)
  have hkin_eval : -κ * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) * deriv (deriv G) θ₀ =
      (-κ * (L * (L + 1) * (1 / (κ * r ^ 2)) - Q / √κ * (sphereFactor κ r / (√κ * r)) +
        (α ^ 2 / 4 - n ^ 2))) * kcRomanovskiEigenstate κ L Q nr r := by
    rw [hddG, hpoly_id, show -κ * sphereFactor κ r ^ (-(1 / 2 : ℝ)) *
        ((Real.sin θ₀ / √κ) ^ n * Real.exp (-(α / 2) * θ₀) * (S * P.eval _)) =
      (-κ * S) * (sphereFactor κ r ^ (-(1 / 2 : ℝ)) * G θ₀) by dsimp only [G]; ring,
      ← hψ_gauge r hr]; dsimp only [S]
    rw [hcot₀, hcot_sq, show n * α = Q / √κ by dsimp only [α]; field_simp [hn, hsqrt.ne']]
  rw [deformedSchrodingerOp_def, hkin, hkin_eval, kcSpherePotential_def,
    show kcBoundEnergyL κ L Q nr = -Q ^ 2 / (4 * n ^ 2) + κ * n ^ 2 from rfl]
  dsimp only [α]; field_simp [hκ.ne', hsqrt.ne', hn, hr.1.ne']; rw [Real.sq_sqrt hκ.le]; ring

/-- **Pure Kepler–Coulomb Schrödinger eigenvalue theorem on the `d`-sphere (`d ≥ 2`)**: for every
`nr l : ℕ`, `Q : ℝ`, and `0 < κ`, `kcRomanovskiEigenstate` solves the deformed radial Schrödinger
equation with energy `kcBoundEnergy κ nr l d Q` on `(0, 1 / √κ)`. -/
theorem deformedSchrodingerOp_kcRomanovskiEigenstate_kcEffectiveL {κ r : ℝ} {d : ℕ}
    (nr l : ℕ) (Q : ℝ) (hκ : 0 < κ) (hd : 2 ≤ d) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    deformedSchrodingerOp (sphereFactor κ) (kcSpherePotential κ (kcEffectiveL l d) Q)
        (kcRomanovskiEigenstate κ (kcEffectiveL l d) Q nr) r =
      kcBoundEnergy κ nr l d Q * kcRomanovskiEigenstate κ (kcEffectiveL l d) Q nr r := by
  rw [kcBoundEnergy_def]; refine deformedSchrodingerOp_kcRomanovskiEigenstate hκ ?_ hr
  simpa only [kcPrincipalQuantumNumber_eq_add_kcEffectiveL] using
    kcPrincipalQuantumNumber_ne_zero nr l hd

private lemma continuous_range_sum {n : ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ k, Continuous (f k)) : Continuous (fun x ↦ ∑ k ∈ Finset.range n, f k x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ m ih =>
    rw [funext fun x ↦ Finset.sum_range_succ (fun k ↦ f k x) m]; exact Continuous.add ih (hf m)

/-- **`L²(0, 1 / √κ)` normalizability** of `kcRomanovskiEigenstate κ L Q nr` for every `nr : ℕ`,
`Q : ℝ`, `0 < κ`, and `-1 < L`. -/
theorem integrableOn_kcRomanovskiEigenstate_sq {κ L : ℝ} (Q : ℝ) (nr : ℕ)
    (hκ : 0 < κ) (hL : -1 < L) :
    IntegrableOn (fun r ↦ (kcRomanovskiEigenstate κ L Q nr r) ^ 2) (Set.Ioo 0 (1 / √κ)) volume := by
  have hsqrt : 0 < √κ := Real.sqrt_pos.mpr hκ
  set P : ℝ[X] := Polynomial.romanovskiPoly (Q / (((nr : ℝ) + L + 1) * √κ)) (-((nr : ℝ) + L)) nr
  let g : ℝ → ℝ := fun r ↦ Real.exp (-Q / (2 * ((nr : ℝ) + L + 1) * √κ) * Real.arcsin (√κ * r)) *
    ∑ k ∈ Finset.range (nr + 1), P.coeff k * (sphereFactor κ r / √κ) ^ k * r ^ (nr - k)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul
      (Real.continuous_arcsin.comp (continuous_const.mul continuous_id)))).mul
      (continuous_range_sum fun k ↦ ((continuous_const.mul
        (((continuous_sphereFactor κ).div_const √κ).pow k)).mul (continuous_id.pow (nr - k))))
  have hsq_eq : ∀ r ∈ Set.Ioo 0 (1 / √κ),
      (r ^ (L + 1) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) * g r) ^ 2 =
        (kcRomanovskiEigenstate κ L Q nr r) ^ 2 := fun r hr ↦ by
    congr 1
    have hrpow : r ^ ((nr : ℝ) + L + 1) = r ^ (L + 1) * r ^ nr := by
      rw [show (nr : ℝ) + L + 1 = (L + 1) + (nr : ℝ) by ring, Real.rpow_add hr.1, Real.rpow_natCast]
    have hpoly : r ^ nr * P.eval (sphereFactor κ r / (√κ * r)) =
        ∑ k ∈ Finset.range (nr + 1), P.coeff k * (sphereFactor κ r / √κ) ^ k * r ^ (nr - k) := by
      rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le
        (Polynomial.natDegree_romanovskiPoly_le _ _ nr)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hrk : r ^ nr = r ^ (nr - k) * r ^ k := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      have hdivk : r ^ k * (sphereFactor κ r / (√κ * r)) ^ k = (sphereFactor κ r / √κ) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [hsqrt.ne', hr.1.ne']
      rw [hrk, show r ^ (nr - k) * r ^ k * (P.coeff k * (sphereFactor κ r / (√κ * r)) ^ k) =
        P.coeff k * (r ^ k * (sphereFactor κ r / (√κ * r)) ^ k) * r ^ (nr - k) by ring, hdivk]
    rw [kcRomanovskiEigenstate_def, hrpow]; dsimp only [g, P]; rw [← hpoly]; ring
  exact (integrableOn_sq_rpow_mul_sphereFactor_rpow hκ (by linarith : -(1 / 2 : ℝ) < L + 1)
    (by norm_num : -1 < -(1 / 2 : ℝ)) hg_cont.continuousOn).congr_fun hsq_eq measurableSet_Ioo

/-- **`L²(0, 1 / √κ)` normalizability** of all pure Kepler–Coulomb eigenstates on the `d`-sphere
(`d ≥ 2`). -/
theorem integrableOn_kcRomanovskiEigenstate_kcEffectiveL_sq {κ : ℝ} {d : ℕ}
    (nr l : ℕ) (Q : ℝ) (hκ : 0 < κ) (hd : 2 ≤ d) :
    IntegrableOn (fun r ↦ (kcRomanovskiEigenstate κ (kcEffectiveL l d) Q nr r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) volume :=
  integrableOn_kcRomanovskiEigenstate_sq Q nr hκ (kcEffectiveL_gt_neg_one hd)

private lemma exists_pos_eval_ne_zero {P : ℝ[X]} (hP : P ≠ 0) : ∃ y > 0, P.eval y ≠ 0 := by
  classical
  let S : Finset ℝ := (Finset.range (P.natDegree + 1)).map
    ⟨fun k : ℕ ↦ (k : ℝ) + 1, fun a b h ↦ by exact_mod_cast add_right_cancel h⟩
  have hcard : P.roots.toFinset.card < S.card :=
    (Multiset.toFinset_card_le _).trans_lt ((Polynomial.card_roots' P).trans_lt (by simp [S]))
  obtain ⟨y, hyS, hyR⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hyS
  exact ⟨(k : ℝ) + 1, by positivity,
    fun heval ↦ hyR (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr heval))⟩

private lemma sphereFactor_div_sqrt_mul_rightInv {κ y : ℝ} (hκ : 0 < κ) (hy : 0 < y) :
    let r := 1 / (√κ * √(1 + y ^ 2))
    r ∈ Set.Ioo 0 (1 / √κ) ∧ sphereFactor κ r / (√κ * r) = y := by
  intro r; have hsqrt : 0 < √κ := Real.sqrt_pos.mpr hκ; have h1y2 : 0 < 1 + y ^ 2 := by positivity
  have hsq1y : 1 < √(1 + y ^ 2) := calc
    (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ < √(1 + y ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  refine ⟨⟨by dsimp only [r]; positivity,
    by dsimp only [r]; rw [div_lt_div_iff₀ (mul_pos hsqrt (by linarith)) hsqrt]; nlinarith⟩, ?_⟩
  have hkr : √κ * r = 1 / √(1 + y ^ 2) := by
    dsimp only [r]; field_simp [hsqrt.ne', (Real.sqrt_pos.mpr h1y2).ne']
  have h1_sub : 1 - κ * r ^ 2 = y ^ 2 / (1 + y ^ 2) := by
    rw [show κ * r ^ 2 = (√κ * r) ^ 2 by rw [mul_pow, Real.sq_sqrt hκ.le], hkr, one_div, inv_pow,
      Real.sq_sqrt h1y2.le]; field_simp [h1y2.ne']; ring
  rw [sphereFactor_def, h1_sub, hkr, Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy.le]
  field_simp [(Real.sqrt_pos.mpr h1y2).ne']

/-- **Non-vanishing of `kcRomanovskiEigenstate`** on `(0, 1 / √κ)` for every `nr : ℕ`, `Q : ℝ`,
`0 < κ`, and `-1 < L`. -/
theorem exists_kcRomanovskiEigenstate_ne_zero {κ L : ℝ} (Q : ℝ) (nr : ℕ)
    (hκ : 0 < κ) (hL : -1 < L) :
    ∃ r ∈ Set.Ioo 0 (1 / √κ), kcRomanovskiEigenstate κ L Q nr r ≠ 0 := by
  set α : ℝ := Q / (((nr : ℝ) + L + 1) * √κ); set β : ℝ := -((nr : ℝ) + L)
  have hP_ne : Polynomial.romanovskiPoly α β nr ≠ 0 := fun h0 ↦ by
    have hcoeff : (Polynomial.romanovskiPoly α β nr).coeff nr ≠ 0 :=
      Polynomial.coeff_romanovskiPoly_self_ne_zero α β nr fun k hk ↦ by
        have hk1 : (k : ℝ) + 1 ≤ (nr : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
        dsimp only [β]; linarith
    rw [h0, Polynomial.coeff_zero] at hcoeff; exact hcoeff rfl
  obtain ⟨y, hy_pos, hy_eval⟩ := exists_pos_eval_ne_zero hP_ne
  obtain ⟨hr_mem, hr_cot⟩ := sphereFactor_div_sqrt_mul_rightInv hκ hy_pos
  refine ⟨1 / (√κ * √(1 + y ^ 2)), hr_mem, ?_⟩
  rw [kcRomanovskiEigenstate_def, hr_cot]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hr_mem.1 _).ne'
    (Real.rpow_pos_of_pos (sphereFactor_pos hκ hr_mem) _).ne') (Real.exp_pos _).ne') hy_eval

/-- **Non-vanishing of `kcRomanovskiEigenstate`** on `(0, 1 / √κ)` on the `d`-sphere (`d ≥ 2`). -/
theorem exists_kcRomanovskiEigenstate_kcEffectiveL_ne_zero {κ : ℝ} {d : ℕ}
    (nr l : ℕ) (Q : ℝ) (hκ : 0 < κ) (hd : 2 ≤ d) :
    ∃ r ∈ Set.Ioo 0 (1 / √κ), kcRomanovskiEigenstate κ (kcEffectiveL l d) Q nr r ≠ 0 :=
  exists_kcRomanovskiEigenstate_ne_zero Q nr hκ (kcEffectiveL_gt_neg_one hd)

end Papers.arxiv_2206_01033
