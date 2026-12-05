module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Daniel Turizo, Santiago
   Grijalva, Jorge Fernandez, Daniel K. Molzahn, "Conditions for Estimation of Sensitivities of
   Voltage Magnitudes to Complex Power Injections", arXiv:2212.01471 (v1),
   https://arxiv.org/abs/2212.01471, DOI: https://doi.org/10.1109/TPWRS.2023.3237505. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# AC Power Flow Equations and Newton-Raphson Power Flow Jacobian

Foundational AC power-system carriers, complex and polar active/reactive power balance equations,
and the partial-derivative Newton-Raphson power flow Jacobian blocks with closed analytic entry
formulas.

## Main declarations

- `polarPhasor`, `complexPower`, `apparentPower`, `powerFactor`: phasor representation, complex
  nodal power injection `v̄_i ℓ̄_i*`, apparent power `√(p_i² + q_i²)`, and bus power factor
  `p_i / √(p_i² + q_i²)` with polar-angle and `cos (arctan (q_i / p_i))` identities.
- `busCurrent`, `busComplexPower`, `activePowerBalance`, `reactivePowerBalance`, `pqActivePower`,
  `pqReactivePower`: complex and polar active/reactive AC power balance equations and their exact
  real/imaginary equivalence.
- `jacobianPTheta`, `jacobianPV`, `jacobianQTheta`, `jacobianQV`, `powerFlowJacobian`,
  `acPowerFlowJacobian`: partial-derivative Newton-Raphson power flow Jacobian blocks and closed
  analytic diagonal and off-diagonal entry formulas.

## Source correspondence

Corresponds to `main_final.tex` (`arXiv:2212.01471v1`), Sections I,
II.B, and III.A:
- `\label{eq:complex_power}`: `complexPower`, `apparentPower`, `complexPower_polar_eq`,
  `apparentPower_eq_norm_complexPower`.
- `\label{eq:pf_def}`: `powerFactor`, `powerFactor_eq_cos_sub`, `powerFactor_eq_cos_arctan`,
  `powerFactor_mem_Ioc`.
- `\label{AC_mismatch}`, `\label{eq:power_flow_equations}`:
  `activePowerBalance`, `reactivePowerBalance`, `busComplexPower`,
  `re_busComplexPower_eq_activePowerBalance`, `im_busComplexPower_eq_reactivePowerBalance`.
- `\label{eq:classical_NR_iteration}`: `jacobianPTheta`, `jacobianPV`, `jacobianQTheta`,
  `jacobianQV`, `powerFlowJacobian`, `acPowerFlowJacobian`, and `jacobian*_apply_*`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_01471

open Complex (I)
open scoped Matrix

/-! ### 1. Complex Power, Apparent Power, and Bus Power Factor -/

/-- Polar complex phasor `v * exp (θ * I)` with real magnitude `v` and phase angle `θ`. -/
def polarPhasor (v θ : ℝ) : ℂ :=
  (v : ℂ) * Complex.exp ((θ : ℂ) * I)

theorem polarPhasor_def (v θ : ℝ) :
    polarPhasor v θ = (v : ℂ) * Complex.exp ((θ : ℂ) * I) := rfl

@[simp]
theorem polarPhasor_zero_mag (θ : ℝ) : polarPhasor 0 θ = 0 := by
  simp [polarPhasor]

@[simp]
theorem polarPhasor_zero_angle (v : ℝ) : polarPhasor v 0 = (v : ℂ) := by
  simp [polarPhasor]

theorem polarPhasor_re (v θ : ℝ) : (polarPhasor v θ).re = v * Real.cos θ := by
  simp [polarPhasor, Complex.exp_ofReal_mul_I_re]

theorem polarPhasor_im (v θ : ℝ) : (polarPhasor v θ).im = v * Real.sin θ := by
  simp [polarPhasor, Complex.exp_ofReal_mul_I_im]

theorem star_polarPhasor (v θ : ℝ) :
    star (polarPhasor v θ) = (v : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I) := by
  simp only [polarPhasor, RCLike.star_def, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

theorem polarPhasor_mul_star_self (v θ : ℝ) :
    polarPhasor v θ * star (polarPhasor v θ) = ((v ^ 2 : ℝ) : ℂ) := by
  rw [star_polarPhasor, polarPhasor_def]
  calc
    (v : ℂ) * Complex.exp ((θ : ℂ) * I) * ((v : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * I))
        = ((v : ℂ) * (v : ℂ)) *
            (Complex.exp ((θ : ℂ) * I) * Complex.exp (((-θ : ℝ) : ℂ) * I)) := by ring
    _ = ((v ^ 2 : ℝ) : ℂ) * Complex.exp (((θ : ℂ) + ((-θ : ℝ) : ℂ)) * I) := by
        rw [← Complex.exp_add, ← add_mul]; push_cast; ring_nf
    _ = ((v ^ 2 : ℝ) : ℂ) := by simp

theorem norm_polarPhasor (v θ : ℝ) : ‖polarPhasor v θ‖ = |v| := by
  simp [polarPhasor, Complex.norm_exp_ofReal_mul_I]

/-- Complex nodal power injection `p + j q = v̄ ℓ̄*` from voltage phasor `vBar` and current phasor
`iBar`. -/
def complexPower (vBar iBar : ℂ) : ℂ :=
  vBar * star iBar

theorem complexPower_def (vBar iBar : ℂ) : complexPower vBar iBar = vBar * star iBar := rfl

/-- Apparent power `√(p² + q²)` associated with active power `p` and reactive power `q`. -/
def apparentPower (p q : ℝ) : ℝ :=
  √(p ^ 2 + q ^ 2)

theorem apparentPower_def (p q : ℝ) : apparentPower p q = √(p ^ 2 + q ^ 2) := rfl

@[simp]
theorem apparentPower_nonneg (p q : ℝ) : 0 ≤ apparentPower p q :=
  Real.sqrt_nonneg _

/-- Polar factorization of complex power `v̄ ℓ̄* = (v ℓ) exp(j (θ - φ))`. -/
theorem complexPower_polar_eq (v θ ℓ φ : ℝ) :
    complexPower (polarPhasor v θ) (polarPhasor ℓ φ) = polarPhasor (v * ℓ) (θ - φ) := by
  rw [complexPower, star_polarPhasor, polarPhasor_def, polarPhasor_def]
  calc
    (v : ℂ) * Complex.exp ((θ : ℂ) * I) * ((ℓ : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * I))
        = ((v : ℂ) * (ℓ : ℂ)) *
            (Complex.exp ((θ : ℂ) * I) * Complex.exp (((-φ : ℝ) : ℂ) * I)) := by ring
    _ = ((v * ℓ : ℝ) : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add]; push_cast; ring_nf

/-- Apparent power equals the Euclidean modulus `‖p + j q‖` of complex power. -/
theorem apparentPower_eq_norm (p q : ℝ) :
    apparentPower p q = ‖(p : ℂ) + (q : ℂ) * I‖ := by
  rw [apparentPower, Complex.norm_def, Complex.normSq_apply]
  simp [sq]

/-- For nonnegative voltage and current magnitudes `v, ℓ ≥ 0`, apparent power equals `v * ℓ` and
`p + j q = √(p² + q²) exp(j (θ - φ))`. -/
theorem apparentPower_eq_norm_complexPower {v ℓ : ℝ} (hv : 0 ≤ v) (hℓ : 0 ≤ ℓ) (θ φ : ℝ) :
    apparentPower (complexPower (polarPhasor v θ) (polarPhasor ℓ φ)).re
        (complexPower (polarPhasor v θ) (polarPhasor ℓ φ)).im = v * ℓ ∧
      complexPower (polarPhasor v θ) (polarPhasor ℓ φ) =
        polarPhasor
          (apparentPower (complexPower (polarPhasor v θ) (polarPhasor ℓ φ)).re
            (complexPower (polarPhasor v θ) (polarPhasor ℓ φ)).im)
          (θ - φ) := by
  have hnorm :
      apparentPower (complexPower (polarPhasor v θ) (polarPhasor ℓ φ)).re
          (complexPower (polarPhasor v θ) (polarPhasor ℓ φ)).im = v * ℓ := by
    rw [apparentPower_eq_norm, Complex.re_add_im, complexPower_polar_eq, norm_polarPhasor,
      abs_of_nonneg (mul_nonneg hv hℓ)]
  exact ⟨hnorm, by rw [hnorm, complexPower_polar_eq]⟩

/-- Bus power factor `α = p / √(p² + q²)`, the ratio of active power to apparent power. -/
def powerFactor (p q : ℝ) : ℝ :=
  p / √(p ^ 2 + q ^ 2)

theorem powerFactor_def (p q : ℝ) : powerFactor p q = p / √(p ^ 2 + q ^ 2) := rfl

/-- For strictly positive voltage and current magnitudes `v, ℓ > 0`, the active-to-apparent power
ratio `p / √(p² + q²)` coincides with `cos (θ - φ)`. -/
theorem powerFactor_eq_cos_sub {v ℓ : ℝ} (hv : 0 < v) (hℓ : 0 < ℓ) (θ φ : ℝ) :
    powerFactor (complexPower (polarPhasor v θ) (polarPhasor ℓ φ)).re
        (complexPower (polarPhasor v θ) (polarPhasor ℓ φ)).im =
      Real.cos (θ - φ) := by
  have hprod : 0 < v * ℓ := mul_pos hv hℓ
  have happ := (apparentPower_eq_norm_complexPower hv.le hℓ.le θ φ).1
  rw [powerFactor, ← apparentPower_def, happ, complexPower_polar_eq, polarPhasor_re]
  exact mul_div_cancel_left₀ (Real.cos (θ - φ)) hprod.ne'

/-- For strictly positive active power `0 < p`, the bus power factor satisfies
`p / √(p² + q²) = cos (arctan (q / p))`. -/
theorem powerFactor_eq_cos_arctan {p : ℝ} (hp : 0 < p) (q : ℝ) :
    powerFactor p q = Real.cos (Real.arctan (q / p)) := by
  rw [powerFactor, Real.cos_arctan]
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
  have hsq : √(1 + (q / p) ^ 2) = √(p ^ 2 + q ^ 2) / p := by
    rw [div_pow, one_add_div hp2.ne', Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]
  rw [hsq, one_div_div]

/-- For strictly positive active power `0 < p`, the bus power factor lies in `(0, 1]`. -/
theorem powerFactor_mem_Ioc {p : ℝ} (hp : 0 < p) (q : ℝ) :
    powerFactor p q ∈ Set.Ioc 0 1 := by
  have hden : 0 < √(p ^ 2 + q ^ 2) := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg q])
  have hle : p ≤ √(p ^ 2 + q ^ 2) :=
    calc
      p = √(p ^ 2) := (Real.sqrt_sq hp.le).symm
      _ ≤ √(p ^ 2 + q ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg q])
  exact ⟨div_pos hp hden, (div_le_one hden).mpr hle⟩

/-! ### 2. AC Power Flow Equations in Phasor and Polar Coordinates -/

section PowerBalance

variable {N S : Type*} [Fintype N] [Fintype S]

/-- Net complex current injection `∑_{k ∈ N ∪ S} Y_{ik} v̄_k` at PQ bus `i : N`. -/
def busCurrent (Y : Matrix N (N ⊕ S) ℂ) (vBar : N → ℂ) (vSlack : S → ℂ) (i : N) : ℂ :=
  ∑ k : N ⊕ S, Y i k * Sum.elim vBar vSlack k

theorem busCurrent_def (Y : Matrix N (N ⊕ S) ℂ) (vBar : N → ℂ) (vSlack : S → ℂ) (i : N) :
    busCurrent Y vBar vSlack i = ∑ k : N ⊕ S, Y i k * Sum.elim vBar vSlack k := rfl

/-- Net complex power injection `p_i + j q_i = v̄_i (∑_{k ∈ N ∪ S} Y_{ik} v̄_k)*` at PQ bus `i`. -/
def busComplexPower (Y : Matrix N (N ⊕ S) ℂ) (vBar : N → ℂ) (vSlack : S → ℂ) (i : N) : ℂ :=
  vBar i * star (busCurrent Y vBar vSlack i)

theorem busComplexPower_def (Y : Matrix N (N ⊕ S) ℂ) (vBar : N → ℂ) (vSlack : S → ℂ) (i : N) :
    busComplexPower Y vBar vSlack i = vBar i * star (busCurrent Y vBar vSlack i) := rfl

private lemma polar_admittance_term (y : ℂ) (vi θi vk θk : ℝ) :
    polarPhasor vi θi * star (y * polarPhasor vk θk) =
      ((vi * (vk * (y.re * Real.cos (θi - θk) + y.im * Real.sin (θi - θk))) : ℝ) : ℂ) +
        ((vi * (vk * (y.re * Real.sin (θi - θk) - y.im * Real.cos (θi - θk))) : ℝ) : ℂ) * I := by
  have hy : star y = (y.re : ℂ) - (y.im : ℂ) * I := by apply Complex.ext <;> simp
  have hexp :
      Complex.exp ((θi : ℂ) * I) * Complex.exp (((-θk : ℝ) : ℂ) * I) =
        (Real.cos (θi - θk) : ℂ) + (Real.sin (θi - θk) : ℂ) * I := by
    rw [← Complex.exp_add]
    have harg : (θi : ℂ) * I + ((-θk : ℝ) : ℂ) * I = ((θi - θk : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]; simp
  rw [star_mul', hy, star_polarPhasor, polarPhasor_def]
  calc
    (vi : ℂ) * Complex.exp ((θi : ℂ) * I) *
          (((y.re : ℂ) - (y.im : ℂ) * I) * ((vk : ℂ) * Complex.exp (((-θk : ℝ) : ℂ) * I)))
        = (vi : ℂ) * (vk : ℂ) * ((y.re : ℂ) - (y.im : ℂ) * I) *
            (Complex.exp ((θi : ℂ) * I) * Complex.exp (((-θk : ℝ) : ℂ) * I)) := by ring
    _ = (vi : ℂ) * (vk : ℂ) * ((y.re : ℂ) - (y.im : ℂ) * I) *
          ((Real.cos (θi - θk) : ℂ) + (Real.sin (θi - θk) : ℂ) * I) := by rw [hexp]
    _ = _ := by
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im] <;>
          ring

/-- Real part of `busComplexPower` in polar coordinates equals the trigonometric active power
balance sum. -/
theorem re_busComplexPower_polar (Y : Matrix N (N ⊕ S) ℂ) (θ v : N → ℝ) (θS vS : S → ℝ) (i : N) :
    (busComplexPower Y (fun k ↦ polarPhasor (v k) (θ k))
        (fun s ↦ polarPhasor (vS s) (θS s)) i).re =
      v i * ∑ k : N ⊕ S, Sum.elim v vS k *
        ((Y i k).re * Real.cos (θ i - Sum.elim θ θS k) +
          (Y i k).im * Real.sin (θ i - Sum.elim θ θS k)) := by
  rw [busComplexPower_def, busCurrent_def, star_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpol : Sum.elim (fun m ↦ polarPhasor (v m) (θ m)) (fun s ↦ polarPhasor (vS s) (θS s)) k =
      polarPhasor (Sum.elim v vS k) (Sum.elim θ θS k) := by cases k <;> rfl
  rw [hpol, polar_admittance_term]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero]
  ring

/-- Imaginary part of `busComplexPower` in polar coordinates equals the trigonometric reactive
power balance sum. -/
theorem im_busComplexPower_polar (Y : Matrix N (N ⊕ S) ℂ) (θ v : N → ℝ) (θS vS : S → ℝ) (i : N) :
    (busComplexPower Y (fun k ↦ polarPhasor (v k) (θ k))
        (fun s ↦ polarPhasor (vS s) (θS s)) i).im =
      v i * ∑ k : N ⊕ S, Sum.elim v vS k *
        ((Y i k).re * Real.sin (θ i - Sum.elim θ θS k) -
          (Y i k).im * Real.cos (θ i - Sum.elim θ θS k)) := by
  rw [busComplexPower_def, busCurrent_def, star_sum, Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpol : Sum.elim (fun m ↦ polarPhasor (v m) (θ m)) (fun s ↦ polarPhasor (vS s) (θS s)) k =
      polarPhasor (Sum.elim v vS k) (Sum.elim θ θS k) := by cases k <;> rfl
  rw [hpol, polar_admittance_term]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

/-- Polar active power map `(θ, v) ↦ p_i(θ, v)` at PQ bus `i : N` with fixed slack phasors. -/
def pqActivePower (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) (i : N) : ℝ :=
  (busComplexPower Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack i).re

theorem pqActivePower_def (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) (i : N) :
    pqActivePower Y vSlack θ v i =
      (busComplexPower Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack i).re := rfl

/-- Polar reactive power map `(θ, v) ↦ q_i(θ, v)` at PQ bus `i : N` with fixed slack phasors. -/
def pqReactivePower (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) (i : N) : ℝ :=
  (busComplexPower Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack i).im

theorem pqReactivePower_def (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) (i : N) :
    pqReactivePower Y vSlack θ v i =
      (busComplexPower Y (fun k ↦ polarPhasor (v k) (θ k)) vSlack i).im := rfl

end PowerBalance

section PolarMismatch

variable {B : Type*} [Fintype B]

/-- Polar active power balance `v_i ∑_k v_k (G_{ik} cos(θ_i - θ_k) + B_{ik} sin(θ_i - θ_k))`. -/
def activePowerBalance (G B_mat : Matrix B B ℝ) (θ v : B → ℝ) (i : B) : ℝ :=
  v i * ∑ k : B, v k * (G i k * Real.cos (θ i - θ k) + B_mat i k * Real.sin (θ i - θ k))

theorem activePowerBalance_def (G B_mat : Matrix B B ℝ) (θ v : B → ℝ) (i : B) :
    activePowerBalance G B_mat θ v i =
      v i * ∑ k : B, v k * (G i k * Real.cos (θ i - θ k) + B_mat i k * Real.sin (θ i - θ k)) :=
  rfl

/-- Polar reactive power balance `v_i ∑_k v_k (G_{ik} sin(θ_i - θ_k) - B_{ik} cos(θ_i - θ_k))`. -/
def reactivePowerBalance (G B_mat : Matrix B B ℝ) (θ v : B → ℝ) (i : B) : ℝ :=
  v i * ∑ k : B, v k * (G i k * Real.sin (θ i - θ k) - B_mat i k * Real.cos (θ i - θ k))

theorem reactivePowerBalance_def (G B_mat : Matrix B B ℝ) (θ v : B → ℝ) (i : B) :
    reactivePowerBalance G B_mat θ v i =
      v i * ∑ k : B, v k * (G i k * Real.sin (θ i - θ k) - B_mat i k * Real.cos (θ i - θ k)) :=
  rfl

/-- On an all-bus admittance matrix (`S = PEmpty`), the real part of `busComplexPower` equals
`activePowerBalance`. -/
theorem re_busComplexPower_eq_activePowerBalance (Y : Matrix B (B ⊕ PEmpty) ℂ) (θ v : B → ℝ)
    (i : B) :
    (busComplexPower Y (fun k ↦ polarPhasor (v k) (θ k)) PEmpty.elim i).re =
      activePowerBalance (Matrix.of fun a b ↦ (Y a (Sum.inl b)).re)
        (Matrix.of fun a b ↦ (Y a (Sum.inl b)).im) θ v i := by
  have hp : (PEmpty.elim : PEmpty → ℂ) = fun s ↦ polarPhasor s.elim s.elim :=
    funext fun s ↦ s.elim
  rw [hp, re_busComplexPower_polar Y θ v PEmpty.elim PEmpty.elim i, activePowerBalance_def,
    Fintype.sum_sum_type]
  simp

/-- On an all-bus admittance matrix (`S = PEmpty`), the imaginary part of `busComplexPower` equals
`reactivePowerBalance`. -/
theorem im_busComplexPower_eq_reactivePowerBalance (Y : Matrix B (B ⊕ PEmpty) ℂ) (θ v : B → ℝ)
    (i : B) :
    (busComplexPower Y (fun k ↦ polarPhasor (v k) (θ k)) PEmpty.elim i).im =
      reactivePowerBalance (Matrix.of fun a b ↦ (Y a (Sum.inl b)).re)
        (Matrix.of fun a b ↦ (Y a (Sum.inl b)).im) θ v i := by
  have hp : (PEmpty.elim : PEmpty → ℂ) = fun s ↦ polarPhasor s.elim s.elim :=
    funext fun s ↦ s.elim
  rw [hp, im_busComplexPower_polar Y θ v PEmpty.elim PEmpty.elim i, reactivePowerBalance_def,
    Fintype.sum_sum_type]
  simp

end PolarMismatch

/-! ### 3. Newton-Raphson Power Flow Jacobian and Analytic Partial Derivatives -/

/-- Block `2n × 2n` Newton-Raphson power flow Jacobian `J = [J_pθ  J_pv; J_qθ  J_qv]`. -/
def powerFlowJacobian {N : Type*} (J_pθ J_pv J_qθ J_qv : Matrix N N ℝ) :
    Matrix (N ⊕ N) (N ⊕ N) ℝ :=
  Matrix.fromBlocks J_pθ J_pv J_qθ J_qv

theorem powerFlowJacobian_def {N : Type*} (J_pθ J_pv J_qθ J_qv : Matrix N N ℝ) :
    powerFlowJacobian J_pθ J_pv J_qθ J_qv = Matrix.fromBlocks J_pθ J_pv J_qθ J_qv := rfl

section Jacobian

variable {N S : Type*} [Fintype N] [DecidableEq N] [Fintype S]

/-- Active-power-to-phase-angle Jacobian submatrix `∂p/∂θ : Matrix N N ℝ`. -/
def jacobianPTheta (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) : Matrix N N ℝ :=
  Matrix.of fun i k ↦ deriv (fun t ↦ pqActivePower Y vSlack (Function.update θ k t) v i) (θ k)

theorem jacobianPTheta_apply (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) (i k : N) :
    jacobianPTheta Y vSlack θ v i k =
      deriv (fun t ↦ pqActivePower Y vSlack (Function.update θ k t) v i) (θ k) := rfl

/-- Active-power-to-voltage-magnitude Jacobian submatrix `∂p/∂v : Matrix N N ℝ`. -/
def jacobianPV (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) : Matrix N N ℝ :=
  Matrix.of fun i k ↦ deriv (fun t ↦ pqActivePower Y vSlack θ (Function.update v k t) i) (v k)

theorem jacobianPV_apply (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) (i k : N) :
    jacobianPV Y vSlack θ v i k =
      deriv (fun t ↦ pqActivePower Y vSlack θ (Function.update v k t) i) (v k) := rfl

/-- Reactive-power-to-phase-angle Jacobian submatrix `∂q/∂θ : Matrix N N ℝ`. -/
def jacobianQTheta (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) : Matrix N N ℝ :=
  Matrix.of fun i k ↦ deriv (fun t ↦ pqReactivePower Y vSlack (Function.update θ k t) v i) (θ k)

theorem jacobianQTheta_apply (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) (i k : N) :
    jacobianQTheta Y vSlack θ v i k =
      deriv (fun t ↦ pqReactivePower Y vSlack (Function.update θ k t) v i) (θ k) := rfl

/-- Reactive-power-to-voltage-magnitude Jacobian submatrix `∂q/∂v : Matrix N N ℝ`. -/
def jacobianQV (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) : Matrix N N ℝ :=
  Matrix.of fun i k ↦ deriv (fun t ↦ pqReactivePower Y vSlack θ (Function.update v k t) i) (v k)

theorem jacobianQV_apply (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) (i k : N) :
    jacobianQV Y vSlack θ v i k =
      deriv (fun t ↦ pqReactivePower Y vSlack θ (Function.update v k t) i) (v k) := rfl

/-- Full AC Newton-Raphson power flow Jacobian evaluated at polar operating point `(θ, v)`. -/
def acPowerFlowJacobian (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) :
    Matrix (N ⊕ N) (N ⊕ N) ℝ :=
  powerFlowJacobian (jacobianPTheta Y vSlack θ v) (jacobianPV Y vSlack θ v)
    (jacobianQTheta Y vSlack θ v) (jacobianQV Y vSlack θ v)

theorem acPowerFlowJacobian_def (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) :
    acPowerFlowJacobian Y vSlack θ v =
      powerFlowJacobian (jacobianPTheta Y vSlack θ v) (jacobianPV Y vSlack θ v)
        (jacobianQTheta Y vSlack θ v) (jacobianQV Y vSlack θ v) := rfl

/-- Characterization of `HasDerivAt` for `ℝ → ℂ` curves via real and imaginary components. -/
theorem hasDerivAt_complex_iff {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} :
    HasDerivAt f f' x ↔
      HasDerivAt (fun t ↦ (f t).re) f'.re x ∧ HasDerivAt (fun t ↦ (f t).im) f'.im x := by
  constructor
  · intro hf
    exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf,
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf⟩
  · rintro ⟨hre, him⟩
    have hi0 :=
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) I).hasFDerivAt.comp_hasDerivAt x him
    have hr := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hre
    refine ((hr.add hi0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv
      ?_
    · simp [Complex.re_add_im]
    · simp [Complex.re_add_im]

/-- Complex conjugation rule for `HasDerivAt` on `ℝ → ℂ` curves. -/
theorem hasDerivAt_star_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ star (f t)) (star f') x := by
  rw [hasDerivAt_complex_iff] at hf ⊢
  exact ⟨hf.1, hf.2.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)⟩

/-- Product rule for `HasDerivAt` on `ℝ → ℂ` curves. -/
theorem hasDerivAt_mul_complex {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t * g t) (f' * g x + f x * g') x := by
  rw [hasDerivAt_complex_iff] at hf hg ⊢
  refine ⟨?_, ?_⟩
  · refine (((hf.1.mul hg.1).sub (hf.2.mul hg.2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ Complex.mul_re (f t) (g t))).congr_deriv ?_
    simp only [Complex.add_re, Complex.mul_re]; ring
  · refine (((hf.1.mul hg.2).add (hf.2.mul hg.1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ Complex.mul_im (f t) (g t))).congr_deriv ?_
    simp only [Complex.add_im, Complex.mul_im]; ring

private lemma hasDerivAt_const_mul_complex (c : ℂ) {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ c * f t) (c * f') x := by
  simpa using hasDerivAt_mul_complex (hasDerivAt_const x c) hf

private lemma hasDerivAt_polarPhasor_theta (v θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ polarPhasor v t) (I * polarPhasor v θ) θ := by
  rw [hasDerivAt_complex_iff]
  refine ⟨?_, ?_⟩
  · exact (((Real.hasDerivAt_cos θ).const_mul v).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ polarPhasor_re v t)).congr_deriv
        (by simp only [Complex.mul_re, Complex.I_re, Complex.I_im, polarPhasor_im]; ring)
  · exact (((Real.hasDerivAt_sin θ).const_mul v).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ polarPhasor_im v t)).congr_deriv
        (by simp only [Complex.mul_im, Complex.I_re, Complex.I_im, polarPhasor_re]; ring)

private lemma hasDerivAt_polarPhasor_mag (v θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ polarPhasor t θ) (Complex.exp ((θ : ℂ) * I)) v := by
  rw [hasDerivAt_complex_iff]
  refine ⟨?_, ?_⟩
  · exact (((hasDerivAt_id v).mul_const (Real.cos θ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ polarPhasor_re t θ)).congr_deriv
        (by simp only [Complex.exp_ofReal_mul_I_re, one_mul])
  · exact (((hasDerivAt_id v).mul_const (Real.sin θ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ polarPhasor_im t θ)).congr_deriv
        (by simp only [Complex.exp_ofReal_mul_I_im, one_mul])

private lemma hasDerivAt_busCurrent_theta (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ)
    (θ v : N → ℝ) (i k : N) :
    HasDerivAt
      (fun t : ℝ ↦ busCurrent Y (fun j ↦ polarPhasor (v j) (Function.update θ k t j)) vSlack i)
      (Y i (Sum.inl k) * (I * polarPhasor (v k) (θ k))) (θ k) := by
  classical
  have hterm : ∀ m ∈ (Finset.univ : Finset (N ⊕ S)), HasDerivAt
      (fun t : ℝ ↦
        Y i m * Sum.elim (fun j ↦ polarPhasor (v j) (Function.update θ k t j)) vSlack m)
      (if m = Sum.inl k then Y i (Sum.inl k) * (I * polarPhasor (v k) (θ k)) else 0) (θ k) := by
    intro m _
    cases m with
    | inl j =>
      by_cases hjk : j = k
      · subst hjk
        simp only [Sum.elim_inl, Function.update_self, ↓reduceIte]
        exact hasDerivAt_const_mul_complex (Y i (Sum.inl j))
          (hasDerivAt_polarPhasor_theta (v j) (θ j))
      · have hne : (Sum.inl j : N ⊕ S) ≠ Sum.inl k := fun h ↦ hjk (Sum.inl.inj h)
        simp only [Sum.elim_inl, Function.update_of_ne hjk, hne, ↓reduceIte]
        exact hasDerivAt_const (θ k) _
    | inr s =>
      simp only [Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact hasDerivAt_const (θ k) _
  have hsum := HasDerivAt.fun_sum hterm
  simpa [busCurrent] using hsum

private lemma hasDerivAt_busCurrent_mag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ)
    (θ v : N → ℝ) (i k : N) :
    HasDerivAt
      (fun t : ℝ ↦ busCurrent Y (fun j ↦ polarPhasor (Function.update v k t j) (θ j)) vSlack i)
      (Y i (Sum.inl k) * Complex.exp ((θ k : ℂ) * I)) (v k) := by
  classical
  have hterm : ∀ m ∈ (Finset.univ : Finset (N ⊕ S)), HasDerivAt
      (fun t : ℝ ↦
        Y i m * Sum.elim (fun j ↦ polarPhasor (Function.update v k t j) (θ j)) vSlack m)
      (if m = Sum.inl k then Y i (Sum.inl k) * Complex.exp ((θ k : ℂ) * I) else 0) (v k) := by
    intro m _
    cases m with
    | inl j =>
      by_cases hjk : j = k
      · subst hjk
        simp only [Sum.elim_inl, Function.update_self, ↓reduceIte]
        exact hasDerivAt_const_mul_complex (Y i (Sum.inl j))
          (hasDerivAt_polarPhasor_mag (v j) (θ j))
      · have hne : (Sum.inl j : N ⊕ S) ≠ Sum.inl k := fun h ↦ hjk (Sum.inl.inj h)
        simp only [Sum.elim_inl, Function.update_of_ne hjk, hne, ↓reduceIte]
        exact hasDerivAt_const (v k) _
    | inr s =>
      simp only [Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact hasDerivAt_const (v k) _
  have hsum := HasDerivAt.fun_sum hterm
  simpa [busCurrent] using hsum

/-- Exact complex derivative of `busComplexPower` with respect to diagonal phase angle `θ_i`. -/
theorem hasDerivAt_busComplexPower_theta_diag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ)
    (θ v : N → ℝ) (i : N) :
    HasDerivAt
      (fun t : ℝ ↦
        busComplexPower Y (fun j ↦ polarPhasor (v j) (Function.update θ i t j)) vSlack i)
      (I * (busComplexPower Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i -
        ((v i ^ 2 : ℝ) : ℂ) * star (Y i (Sum.inl i)))) (θ i) := by
  have hv : HasDerivAt
      (fun t : ℝ ↦ polarPhasor (v i) (Function.update θ i t i))
      (I * polarPhasor (v i) (θ i)) (θ i) := by
    simpa [Function.update_self] using hasDerivAt_polarPhasor_theta (v i) (θ i)
  have hcur := hasDerivAt_star_complex (hasDerivAt_busCurrent_theta Y vSlack θ v i i)
  have hprod : HasDerivAt
      (fun t : ℝ ↦
        busComplexPower Y (fun j ↦ polarPhasor (v j) (Function.update θ i t j)) vSlack i)
      (I * polarPhasor (v i) (θ i) *
          star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i) +
        polarPhasor (v i) (θ i) * star (Y i (Sum.inl i) * (I * polarPhasor (v i) (θ i))))
      (θ i) := by
    have hm := hasDerivAt_mul_complex hv hcur
    simpa only [busComplexPower_def, Function.update_eq_self] using hm
  refine hprod.congr_deriv ?_
  have hconjI : star (I : ℂ) = -I := by simp
  rw [busComplexPower_def, star_mul', star_mul', hconjI]
  calc
    I * polarPhasor (v i) (θ i) *
          star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i) +
        polarPhasor (v i) (θ i) *
          (star (Y i (Sum.inl i)) * (-I * star (polarPhasor (v i) (θ i))))
        = I * polarPhasor (v i) (θ i) *
            star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i) -
          I * ((polarPhasor (v i) (θ i) * star (polarPhasor (v i) (θ i))) *
            star (Y i (Sum.inl i))) := by ring
    _ = _ := by rw [polarPhasor_mul_star_self]; ring

/-- Exact complex derivative of `busComplexPower` with respect to off-diagonal phase angle `θ_k`
(`k ≠ i`). -/
theorem hasDerivAt_busComplexPower_theta_offDiag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ)
    (θ v : N → ℝ) {i k : N} (hik : i ≠ k) :
    HasDerivAt
      (fun t : ℝ ↦
        busComplexPower Y (fun j ↦ polarPhasor (v j) (Function.update θ k t j)) vSlack i)
      (-I * (polarPhasor (v i) (θ i) * star (Y i (Sum.inl k) * polarPhasor (v k) (θ k))))
      (θ k) := by
  have hv : HasDerivAt
      (fun t : ℝ ↦ polarPhasor (v i) (Function.update θ k t i)) 0 (θ k) := by
    simpa [Function.update_of_ne hik] using hasDerivAt_const (θ k) (polarPhasor (v i) (θ i))
  have hcur := hasDerivAt_star_complex (hasDerivAt_busCurrent_theta Y vSlack θ v i k)
  have hprod : HasDerivAt
      (fun t : ℝ ↦
        busComplexPower Y (fun j ↦ polarPhasor (v j) (Function.update θ k t j)) vSlack i)
      (polarPhasor (v i) (θ i) * star (Y i (Sum.inl k) * (I * polarPhasor (v k) (θ k))))
      (θ k) := by
    have hm := hasDerivAt_mul_complex hv hcur
    simpa only [busComplexPower_def, Function.update_of_ne hik, zero_mul, zero_add] using hm
  refine hprod.congr_deriv ?_
  have hconjI : star (I : ℂ) = -I := by simp
  rw [star_mul', star_mul', star_mul', hconjI]
  ring

/-- Exact complex derivative of `busComplexPower` with respect to diagonal voltage magnitude
`v_i`. -/
theorem hasDerivAt_busComplexPower_mag_diag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ)
    (θ v : N → ℝ) (i : N) :
    HasDerivAt
      (fun t : ℝ ↦
        busComplexPower Y (fun j ↦ polarPhasor (Function.update v i t j) (θ j)) vSlack i)
      (Complex.exp ((θ i : ℂ) * I) *
          star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i) +
        (v i : ℂ) * star (Y i (Sum.inl i))) (v i) := by
  have hv : HasDerivAt
      (fun t : ℝ ↦ polarPhasor (Function.update v i t i) (θ i))
      (Complex.exp ((θ i : ℂ) * I)) (v i) := by
    simpa [Function.update_self] using hasDerivAt_polarPhasor_mag (v i) (θ i)
  have hcur := hasDerivAt_star_complex (hasDerivAt_busCurrent_mag Y vSlack θ v i i)
  have hprod : HasDerivAt
      (fun t : ℝ ↦
        busComplexPower Y (fun j ↦ polarPhasor (Function.update v i t j) (θ j)) vSlack i)
      (Complex.exp ((θ i : ℂ) * I) *
          star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i) +
        polarPhasor (v i) (θ i) * star (Y i (Sum.inl i) * Complex.exp ((θ i : ℂ) * I)))
      (v i) := by
    have hm := hasDerivAt_mul_complex hv hcur
    simpa only [busComplexPower_def, Function.update_eq_self] using hm
  refine hprod.congr_deriv ?_
  have hexp_unit : polarPhasor (v i) (θ i) * star (Complex.exp ((θ i : ℂ) * I)) = (v i : ℂ) := by
    have h1 := polarPhasor_mul_star_self 1 (θ i)
    simp only [polarPhasor, Complex.ofReal_one, one_mul, one_pow] at h1
    calc
      (v i : ℂ) * Complex.exp ((θ i : ℂ) * I) * star (Complex.exp ((θ i : ℂ) * I))
          = (v i : ℂ) * (Complex.exp ((θ i : ℂ) * I) * star (Complex.exp ((θ i : ℂ) * I))) := by
          ring
      _ = (v i : ℂ) := by rw [h1, mul_one]
  rw [star_mul']
  calc
    Complex.exp ((θ i : ℂ) * I) *
          star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i) +
        polarPhasor (v i) (θ i) * (star (Y i (Sum.inl i)) * star (Complex.exp ((θ i : ℂ) * I)))
        = Complex.exp ((θ i : ℂ) * I) *
            star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i) +
          (polarPhasor (v i) (θ i) * star (Complex.exp ((θ i : ℂ) * I))) *
            star (Y i (Sum.inl i)) := by ring
    _ = _ := by rw [hexp_unit]

/-- Exact complex derivative of `busComplexPower` with respect to off-diagonal voltage magnitude
`v_k` (`k ≠ i`). -/
theorem hasDerivAt_busComplexPower_mag_offDiag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ)
    (θ v : N → ℝ) {i k : N} (hik : i ≠ k) :
    HasDerivAt
      (fun t : ℝ ↦
        busComplexPower Y (fun j ↦ polarPhasor (Function.update v k t j) (θ j)) vSlack i)
      (polarPhasor (v i) (θ i) * star (Y i (Sum.inl k) * Complex.exp ((θ k : ℂ) * I))) (v k) := by
  have hv : HasDerivAt
      (fun t : ℝ ↦ polarPhasor (Function.update v k t i) (θ i)) 0 (v k) := by
    simpa [Function.update_of_ne hik] using hasDerivAt_const (v k) (polarPhasor (v i) (θ i))
  have hcur := hasDerivAt_star_complex (hasDerivAt_busCurrent_mag Y vSlack θ v i k)
  have hm := hasDerivAt_mul_complex hv hcur
  simpa only [busComplexPower_def, Function.update_of_ne hik, zero_mul, zero_add] using hm

/-- Closed analytic formula for diagonal entries of `jacobianPTheta`:
`(∂p/∂θ)_{ii} = -q_i - v_i² Im(Y_{ii})`. -/
theorem jacobianPTheta_apply_diag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ)
    (i : N) :
    jacobianPTheta Y vSlack θ v i i =
      -pqReactivePower Y vSlack θ v i - v i ^ 2 * (Y i (Sum.inl i)).im := by
  have h : HasDerivAt (fun t ↦ pqActivePower Y vSlack (Function.update θ i t) v i)
      ((I * (busComplexPower Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i -
        ((v i ^ 2 : ℝ) : ℂ) * star (Y i (Sum.inl i)))).re) (θ i) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ i)
      (hasDerivAt_busComplexPower_theta_diag Y vSlack θ v i)
  have him : (((v i ^ 2 : ℝ) : ℂ) * star (Y i (Sum.inl i))).im =
      -(v i ^ 2 * (Y i (Sum.inl i)).im) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_im, zero_mul, add_zero, mul_neg]
  rw [jacobianPTheta_apply, h.deriv]
  simp only [pqReactivePower_def, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, Complex.sub_im, him]
  ring

/-- Closed analytic formula for off-diagonal entries of `jacobianPTheta` (`i ≠ k`). -/
theorem jacobianPTheta_apply_offDiag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ)
    {i k : N} (hik : i ≠ k) :
    jacobianPTheta Y vSlack θ v i k =
      (polarPhasor (v i) (θ i) * star (Y i (Sum.inl k) * polarPhasor (v k) (θ k))).im := by
  have h : HasDerivAt (fun t ↦ pqActivePower Y vSlack (Function.update θ k t) v i)
      ((-I * (polarPhasor (v i) (θ i) *
        star (Y i (Sum.inl k) * polarPhasor (v k) (θ k)))).re) (θ k) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ k)
      (hasDerivAt_busComplexPower_theta_offDiag Y vSlack θ v hik)
  rw [jacobianPTheta_apply, h.deriv]
  simp

/-- Closed analytic formula for diagonal entries of `jacobianQTheta`:
`(∂q/∂θ)_{ii} = p_i - v_i² Re(Y_{ii})`. -/
theorem jacobianQTheta_apply_diag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ)
    (i : N) :
    jacobianQTheta Y vSlack θ v i i =
      pqActivePower Y vSlack θ v i - v i ^ 2 * (Y i (Sum.inl i)).re := by
  have h : HasDerivAt (fun t ↦ pqReactivePower Y vSlack (Function.update θ i t) v i)
      ((I * (busComplexPower Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i -
        ((v i ^ 2 : ℝ) : ℂ) * star (Y i (Sum.inl i)))).im) (θ i) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (θ i)
      (hasDerivAt_busComplexPower_theta_diag Y vSlack θ v i)
  have hre : (((v i ^ 2 : ℝ) : ℂ) * star (Y i (Sum.inl i))).re =
      v i ^ 2 * (Y i (Sum.inl i)).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, zero_mul, sub_zero]
  rw [jacobianQTheta_apply, h.deriv]
  simp only [pqActivePower_def, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, Complex.sub_re, hre]

/-- Closed analytic formula for off-diagonal entries of `jacobianQTheta` (`i ≠ k`). -/
theorem jacobianQTheta_apply_offDiag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ)
    {i k : N} (hik : i ≠ k) :
    jacobianQTheta Y vSlack θ v i k =
      -(polarPhasor (v i) (θ i) * star (Y i (Sum.inl k) * polarPhasor (v k) (θ k))).re := by
  have h : HasDerivAt (fun t ↦ pqReactivePower Y vSlack (Function.update θ k t) v i)
      ((-I * (polarPhasor (v i) (θ i) *
        star (Y i (Sum.inl k) * polarPhasor (v k) (θ k)))).im) (θ k) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (θ k)
      (hasDerivAt_busComplexPower_theta_offDiag Y vSlack θ v hik)
  rw [jacobianQTheta_apply, h.deriv]
  simp

/-- Closed analytic formula for diagonal entries of `jacobianPV` when `v_i ≠ 0`:
`(∂p/∂v)_{ii} = (p_i + v_i² Re(Y_{ii})) / v_i`. -/
theorem jacobianPV_apply_diag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) {i : N}
    (hvi : v i ≠ 0) :
    jacobianPV Y vSlack θ v i i =
      (pqActivePower Y vSlack θ v i + v i ^ 2 * (Y i (Sum.inl i)).re) / v i := by
  have h : HasDerivAt (fun t ↦ pqActivePower Y vSlack θ (Function.update v i t) i)
      ((Complex.exp ((θ i : ℂ) * I) *
          star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i) +
        (v i : ℂ) * star (Y i (Sum.inl i))).re) (v i) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (v i)
      (hasDerivAt_busComplexPower_mag_diag Y vSlack θ v i)
  have hmul :
      (Complex.exp ((θ i : ℂ) * I) *
          star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i)).re * v i =
        pqActivePower Y vSlack θ v i := by
    simp [pqActivePower, busComplexPower, polarPhasor, mul_assoc, mul_comm (v i)]
  have h2 : ((v i : ℂ) * star (Y i (Sum.inl i))).re = v i * (Y i (Sum.inl i)).re := by simp
  rw [jacobianPV_apply, h.deriv, eq_comm, div_eq_iff hvi, Complex.add_re, h2]
  nlinarith [hmul]

/-- Closed analytic formula for off-diagonal entries of `jacobianPV` (`i ≠ k`, `v_k ≠ 0`). -/
theorem jacobianPV_apply_offDiag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ)
    {i k : N} (hik : i ≠ k) (hvk : v k ≠ 0) :
    jacobianPV Y vSlack θ v i k =
      (polarPhasor (v i) (θ i) * star (Y i (Sum.inl k) * polarPhasor (v k) (θ k))).re / v k := by
  have h : HasDerivAt (fun t ↦ pqActivePower Y vSlack θ (Function.update v k t) i)
      ((polarPhasor (v i) (θ i) *
        star (Y i (Sum.inl k) * Complex.exp ((θ k : ℂ) * I))).re) (v k) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (v k)
      (hasDerivAt_busComplexPower_mag_offDiag Y vSlack θ v hik)
  rw [jacobianPV_apply, h.deriv, eq_comm, div_eq_iff hvk]
  have hscale :
      polarPhasor (v i) (θ i) * star (Y i (Sum.inl k) * polarPhasor (v k) (θ k)) =
        (v k : ℂ) * (polarPhasor (v i) (θ i) *
          star (Y i (Sum.inl k) * Complex.exp ((θ k : ℂ) * I))) := by
    rw [polarPhasor_def (v k) (θ k), star_mul', star_mul', star_mul']
    simp only [RCLike.star_def, Complex.conj_ofReal]
    ring
  rw [hscale]; simp [mul_comm]

/-- Closed analytic formula for diagonal entries of `jacobianQV` when `v_i ≠ 0`:
`(∂q/∂v)_{ii} = (q_i - v_i² Im(Y_{ii})) / v_i`. -/
theorem jacobianQV_apply_diag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ) {i : N}
    (hvi : v i ≠ 0) :
    jacobianQV Y vSlack θ v i i =
      (pqReactivePower Y vSlack θ v i - v i ^ 2 * (Y i (Sum.inl i)).im) / v i := by
  have h : HasDerivAt (fun t ↦ pqReactivePower Y vSlack θ (Function.update v i t) i)
      ((Complex.exp ((θ i : ℂ) * I) *
          star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i) +
        (v i : ℂ) * star (Y i (Sum.inl i))).im) (v i) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (v i)
      (hasDerivAt_busComplexPower_mag_diag Y vSlack θ v i)
  have hmul :
      (Complex.exp ((θ i : ℂ) * I) *
          star (busCurrent Y (fun j ↦ polarPhasor (v j) (θ j)) vSlack i)).im * v i =
        pqReactivePower Y vSlack θ v i := by
    simp [pqReactivePower, busComplexPower, polarPhasor, mul_assoc, mul_comm (v i)]
  have h2 : ((v i : ℂ) * star (Y i (Sum.inl i))).im = -(v i * (Y i (Sum.inl i)).im) := by simp
  rw [jacobianQV_apply, h.deriv, eq_comm, div_eq_iff hvi, Complex.add_im, h2]
  nlinarith [hmul]

/-- Closed analytic formula for off-diagonal entries of `jacobianQV` (`i ≠ k`, `v_k ≠ 0`). -/
theorem jacobianQV_apply_offDiag (Y : Matrix N (N ⊕ S) ℂ) (vSlack : S → ℂ) (θ v : N → ℝ)
    {i k : N} (hik : i ≠ k) (hvk : v k ≠ 0) :
    jacobianQV Y vSlack θ v i k =
      (polarPhasor (v i) (θ i) * star (Y i (Sum.inl k) * polarPhasor (v k) (θ k))).im / v k := by
  have h : HasDerivAt (fun t ↦ pqReactivePower Y vSlack θ (Function.update v k t) i)
      ((polarPhasor (v i) (θ i) *
        star (Y i (Sum.inl k) * Complex.exp ((θ k : ℂ) * I))).im) (v k) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (v k)
      (hasDerivAt_busComplexPower_mag_offDiag Y vSlack θ v hik)
  rw [jacobianQV_apply, h.deriv, eq_comm, div_eq_iff hvk]
  have hscale :
      polarPhasor (v i) (θ i) * star (Y i (Sum.inl k) * polarPhasor (v k) (θ k)) =
        (v k : ℂ) * (polarPhasor (v i) (θ i) *
          star (Y i (Sum.inl k) * Complex.exp ((θ k : ℂ) * I))) := by
    rw [polarPhasor_def (v k) (θ k), star_mul', star_mul', star_mul']
    simp only [RCLike.star_def, Complex.conj_ofReal]
    ring
  rw [hscale]; simp [mul_comm]

end Jacobian

end Papers.arxiv_2212_01471
