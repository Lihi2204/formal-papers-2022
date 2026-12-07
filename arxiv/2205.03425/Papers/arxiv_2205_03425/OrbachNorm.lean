module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v3),
   https://arxiv.org/abs/2205.03425v3, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.ManyBodyScars
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

/-!
# Orbach Parameterization of Scattering Matrices and Free-Fermion Normalization

Formalization of Appendix A (`\label{sec:parametrization}`, `\eqref{eq:paravp}`–`\eqref{eq:paramu}`,
lines 550–598) and Appendix B (`\label{sec:norm}`, lines 600–617) of Zhang and Mussardo
(`arXiv:2205.03425v3`) under standard Lean axioms.

## Main declarations

- **Appendix A (Orbach rapidity parameterization)**: `orbachEta`, `orbachEta_def`, `orbachPhi`,
  `orbachPhi_def`, `orbachMu`, `orbachMu_def`, `sameColorPhase_orbachMu_gt_one`,
  `sameColorPhase_orbachMu_eq_one`, `sameColorPhase_orbachMu_lt_one`,
  `sameColorPhase_orbachMu_eq`, and concrete witnesses in all three anisotropy regimes.
- **Appendix B (Orthogonality, normalization, and $n = L$ Slater determinant)**:
  `freeBetheWeight`, `freeBetheWeight_def`, `rootsOfUnitySumEq`, `inner_freeBetheWeight_eq`,
  `sum_mul_conj_freeBetheWeight_eq_zero_of_ne_range`, `sum_normSq_freeBetheWeight_eq`,
  `normSq_scarState_freeBetheWeight`, `slaterMatrix`, `slaterMatrix_def`,
  `freeBetheWeight_eq_slaterMatrix_det`, `slaterMatrix_mul_conjTranspose`,
  `normSq_freeBetheWeight_full`.
-/

public section

namespace Papers.arxiv_2205_03425

open scoped Matrix ComplexOrder

/-! ### 1. Appendix A: Orbach Parameterization across All Anisotropy Regimes -/

/-- Orbach anisotropy parameter $\eta(\Delta)$ (`\eqref{eq:paravp}`):
$\mathrm{arcosh}(\Delta)$ for $\Delta > 1$, $1$ for $\Delta = 1$, and $\arccos(\Delta)$ for
$\Delta < 1$. -/
noncomputable def orbachEta (Δ : ℝ) : ℝ :=
  if 1 < Δ then Real.arcosh Δ else if Δ = 1 then 1 else Real.arccos Δ

/-- Unfolded formula for `orbachEta`. -/
theorem orbachEta_def (Δ : ℝ) : orbachEta Δ =
    if 1 < Δ then Real.arcosh Δ else if Δ = 1 then 1 else Real.arccos Δ := by rfl

/-- Orbach odd function $\varphi^\Delta(z)$ (`\eqref{eq:paravp}`): $\sin z$ ($\Delta > 1$),
$z$ ($\Delta = 1$), or $\sinh z$ ($\Delta < 1$). -/
noncomputable def orbachPhi (Δ : ℝ) (z : ℂ) : ℂ :=
  if 1 < Δ then Complex.sin z else if Δ = 1 then z else Complex.sinh z

/-- Unfolded formula for `orbachPhi`. -/
theorem orbachPhi_def (Δ : ℝ) (z : ℂ) : orbachPhi Δ z =
    if 1 < Δ then Complex.sin z else if Δ = 1 then z else Complex.sinh z := by rfl

/-- Orbach parameterization $\mu(\Delta, \lambda)$ (`\eqref{eq:paramu}`). -/
noncomputable def orbachMu (Δ : ℝ) (lam : ℂ) : ℂ :=
  let η : ℂ := orbachEta Δ
  if Δ = 1 then -(lam + Complex.I / 2) / (lam - Complex.I / 2)
  else -(orbachPhi Δ (lam + Complex.I * η / 2) / orbachPhi Δ (lam - Complex.I * η / 2))

/-- Unfolded formula for `orbachMu`. -/
theorem orbachMu_def (Δ : ℝ) (lam : ℂ) :
    orbachMu Δ lam =
      let η : ℂ := orbachEta Δ
      if Δ = 1 then -(lam + Complex.I / 2) / (lam - Complex.I / 2)
      else -(orbachPhi Δ (lam + Complex.I * η / 2) /
        orbachPhi Δ (lam - Complex.I * η / 2)) := by rfl

private lemma complex_sin_eq_exp (z : ℂ) :
    Complex.sin z = (Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I))) /
      (2 * Complex.I) := by
  refine eq_div_of_mul_eq (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
  calc Complex.sin z * (2 * Complex.I) = 2 * (Complex.sin z * Complex.I) := by ring
    _ = 2 * Complex.sinh (z * Complex.I) := by rw [← Complex.sinh_mul_I]
    _ = Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I)) := Complex.two_sinh _

private lemma complex_sinh_eq_exp (z : ℂ) :
    Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 :=
  eq_div_of_mul_eq two_ne_zero (by rw [mul_comm, Complex.two_sinh])

private lemma real_cosh_eq_exp (x : ℝ) :
    (Real.cosh x : ℂ) = (Complex.exp x + Complex.exp (-x)) / 2 := by
  rw [Real.cosh_eq]; push_cast; rfl

private lemma real_cos_eq_exp (x : ℝ) :
    (Real.cos x : ℂ) = (Complex.exp ((x : ℂ) * Complex.I) +
      Complex.exp (-((x : ℂ) * Complex.I))) / 2 := by
  rw [show -((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma orbach_num_eq (e₁ e₁' e₂ e₂' w w' : ℂ) (hw : w * w' = 1) :
    -((-(e₁ * w' - e₁' * w)) * (-(e₂ * w' - e₂' * w)) +
      (e₁ * w - e₁' * w') * (e₂ * w - e₂' * w') +
      2 * ((w ^ 2 + w' ^ 2) / 2) * (-(e₂ * w' - e₂' * w)) * (e₁ * w - e₁' * w')) =
      (w ^ 2 - w' ^ 2) * (e₂ * e₁' * w' ^ 2 - e₂' * e₁ * w ^ 2) := by
  linear_combination
    ((w ^ 2 + w' ^ 2) * (e₁ * e₂ + e₁' * e₂') - 2 * (e₁ * e₂' + e₁' * e₂) * (w * w')) * hw

private lemma orbach_den_eq (e₁ e₁' e₂ e₂' w w' : ℂ) (hw : w * w' = 1) :
    (-(e₁ * w' - e₁' * w)) * (-(e₂ * w' - e₂' * w)) +
      (e₁ * w - e₁' * w') * (e₂ * w - e₂' * w') +
      2 * ((w ^ 2 + w' ^ 2) / 2) * (-(e₁ * w' - e₁' * w)) * (e₂ * w - e₂' * w') =
      (w ^ 2 - w' ^ 2) * (e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2) := by
  linear_combination
    -((w ^ 2 + w' ^ 2) * (e₁ * e₂ + e₁' * e₂') - 2 * (e₁ * e₂' + e₁' * e₂) * (w * w')) * hw

private lemma orbach_ratio_eq (e₁ e₁' e₂ e₂' w w' : ℂ) (hw : w * w' = 1) :
    -((-(e₁ * w' - e₁' * w)) * (-(e₂ * w' - e₂' * w)) +
      (e₁ * w - e₁' * w') * (e₂ * w - e₂' * w') +
      2 * ((w ^ 2 + w' ^ 2) / 2) * (-(e₂ * w' - e₂' * w)) * (e₁ * w - e₁' * w')) *
      (e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2) =
      ((-(e₁ * w' - e₁' * w)) * (-(e₂ * w' - e₂' * w)) +
      (e₁ * w - e₁' * w') * (e₂ * w - e₂' * w') +
      2 * ((w ^ 2 + w' ^ 2) / 2) * (-(e₁ * w' - e₁' * w)) * (e₂ * w - e₂' * w')) *
      (e₂ * e₁' * w' ^ 2 - e₂' * e₁ * w ^ 2) := by
  rw [orbach_num_eq e₁ e₁' e₂ e₂' w w' hw, orbach_den_eq e₁ e₁' e₂ e₂' w w' hw]; ring

private lemma orbach_frac_den_ne_zero {e₁ e₁' e₂ e₂' w w' : ℂ} (hw : w * w' = 1)
    (hd₁ : e₁ * w - e₁' * w' ≠ 0) (hd₂ : e₂ * w - e₂' * w' ≠ 0)
    (hw_ne : w ^ 2 - w' ^ 2 ≠ 0) (hp : e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2 ≠ 0) :
    (-(e₁ * w' - e₁' * w) / (e₁ * w - e₁' * w')) *
        (-(e₂ * w' - e₂' * w) / (e₂ * w - e₂' * w')) + 1 +
      2 * ((w ^ 2 + w' ^ 2) / 2) * (-(e₁ * w' - e₁' * w) / (e₁ * w - e₁' * w')) ≠ 0 := by
  intro h0
  have hd12 : (e₁ * w - e₁' * w') * (e₂ * w - e₂' * w') ≠ 0 := mul_ne_zero hd₁ hd₂
  have hmul := congrArg (· * ((e₁ * w - e₁' * w') * (e₂ * w - e₂' * w'))) h0
  rw [zero_mul] at hmul
  have h3 : 2 * ((w ^ 2 + w' ^ 2) / 2) * (-(e₁ * w' - e₁' * w) / (e₁ * w - e₁' * w')) *
      ((e₁ * w - e₁' * w') * (e₂ * w - e₂' * w')) =
      2 * ((w ^ 2 + w' ^ 2) / 2) * (-(e₁ * w' - e₁' * w)) * (e₂ * w - e₂' * w') := by
    calc _ = 2 * ((w ^ 2 + w' ^ 2) / 2) *
          ((-(e₁ * w' - e₁' * w) / (e₁ * w - e₁' * w')) * (e₁ * w - e₁' * w')) *
          (e₂ * w - e₂' * w') := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hd₁]
  have hprod : (-(e₁ * w' - e₁' * w)) * (-(e₂ * w' - e₂' * w)) +
      (e₁ * w - e₁' * w') * (e₂ * w - e₂' * w') +
      2 * ((w ^ 2 + w' ^ 2) / 2) * (-(e₁ * w' - e₁' * w)) * (e₂ * w - e₂' * w') = 0 := by
    calc _ = ((-(e₁ * w' - e₁' * w) / (e₁ * w - e₁' * w')) *
          (-(e₂ * w' - e₂' * w) / (e₂ * w - e₂' * w')) + 1 +
          2 * ((w ^ 2 + w' ^ 2) / 2) * (-(e₁ * w' - e₁' * w) / (e₁ * w - e₁' * w'))) *
          ((e₁ * w - e₁' * w') * (e₂ * w - e₂' * w')) := by
            rw [add_mul, add_mul, div_mul_div_comm, div_mul_cancel₀ _ hd12, one_mul, h3]
      _ = 0 := hmul
  rw [orbach_den_eq e₁ e₁' e₂ e₂' w w' hw] at hprod
  exact (mul_ne_zero hw_ne hp) hprod

private lemma sameColorPhase_of_fraction {Δ n₁ d₁ n₂ d₂ num den : ℂ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hden : (n₁ / d₁) * (n₂ / d₂) + 1 + 2 * Δ * (n₁ / d₁) ≠ 0) (hden' : den ≠ 0)
    (hid : -(n₁ * n₂ + d₁ * d₂ + 2 * Δ * n₂ * d₁) * den =
      (n₁ * n₂ + d₁ * d₂ + 2 * Δ * n₁ * d₂) * num) :
    sameColorPhase Δ (n₁ / d₁) (n₂ / d₂) = num / den := by
  rw [sameColorPhase_def]
  have hd12 : d₁ * d₂ ≠ 0 := mul_ne_zero hd₁ hd₂
  have ha : 2 * Δ * (n₂ / d₂) = (2 * Δ * n₂ * d₁) / (d₁ * d₂) := by
    rw [eq_div_iff hd12]
    calc 2 * Δ * (n₂ / d₂) * (d₁ * d₂) = 2 * Δ * (n₂ / d₂ * d₂) * d₁ := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hd₂]
  have hb : 2 * Δ * (n₁ / d₁) = (2 * Δ * n₁ * d₂) / (d₁ * d₂) := by
    rw [eq_div_iff hd12]
    calc 2 * Δ * (n₁ / d₁) * (d₁ * d₂) = 2 * Δ * (n₁ / d₁ * d₁) * d₂ := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hd₁]
  have h1 : (n₁ / d₁) * (n₂ / d₂) + 1 + 2 * Δ * (n₂ / d₂) =
      (n₁ * n₂ + d₁ * d₂ + 2 * Δ * n₂ * d₁) / (d₁ * d₂) := by
    rw [div_mul_div_comm, ha, ← div_self hd12, ← add_div, ← add_div]
  have h2 : (n₁ / d₁) * (n₂ / d₂) + 1 + 2 * Δ * (n₁ / d₁) =
      (n₁ * n₂ + d₁ * d₂ + 2 * Δ * n₁ * d₂) / (d₁ * d₂) := by
    rw [div_mul_div_comm, hb, ← div_self hd12, ← add_div, ← add_div]
  have h2_ne : n₁ * n₂ + d₁ * d₂ + 2 * Δ * n₁ * d₂ ≠ 0 := by
    intro hz; rw [hz, zero_div] at h2; exact hden h2
  rw [h1, h2, ← neg_div, div_div_div_cancel_right₀ hd12, div_eq_div_iff h2_ne hden', hid,
    mul_comm num]

/-- Orbach parameterization identity in the regime $\Delta > 1$ (`\eqref{eq:paravp}`). -/
theorem sameColorPhase_orbachMu_gt_one {Δ : ℝ} (hΔ : 1 < Δ) (lam₁ lam₂ : ℂ)
    (hd₁ : orbachPhi Δ (lam₁ - Complex.I * (orbachEta Δ : ℂ) / 2) ≠ 0)
    (hd₂ : orbachPhi Δ (lam₂ - Complex.I * (orbachEta Δ : ℂ) / 2) ≠ 0)
    (hden : orbachMu Δ lam₁ * orbachMu Δ lam₂ + 1 + 2 * (Δ : ℂ) * orbachMu Δ lam₁ ≠ 0)
    (hphi : orbachPhi Δ (lam₂ - lam₁ - Complex.I * (orbachEta Δ : ℂ)) ≠ 0) :
    sameColorPhase (Δ : ℂ) (orbachMu Δ lam₁) (orbachMu Δ lam₂) =
      orbachPhi Δ (lam₂ - lam₁ + Complex.I * (orbachEta Δ : ℂ)) /
        orbachPhi Δ (lam₂ - lam₁ - Complex.I * (orbachEta Δ : ℂ)) := by
  have hne1 : Δ ≠ 1 := ne_of_gt hΔ
  let η : ℝ := Real.arcosh Δ
  have hη : (orbachEta Δ : ℂ) = η := by simp [orbachEta_def, hΔ, η]
  let e₁ := Complex.exp (lam₁ * Complex.I)
  let e₁' := Complex.exp (-(lam₁ * Complex.I))
  let e₂ := Complex.exp (lam₂ * Complex.I)
  let e₂' := Complex.exp (-(lam₂ * Complex.I))
  let w := Complex.exp ((η : ℂ) / 2)
  let w' := Complex.exp (-((η : ℂ) / 2))
  have hw : w * w' = 1 := by dsimp [w, w']; rw [← Complex.exp_add]; simp
  have hIsq : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  have hΔ_eq : (Δ : ℂ) = (w ^ 2 + w' ^ 2) / 2 := by
    have hc : (Δ : ℂ) = (Real.cosh η : ℂ) := by
      congr 1; exact (Real.cosh_arcosh (le_of_lt hΔ)).symm
    rw [hc, real_cosh_eq_exp]
    dsimp [w, w']; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2 <;> ring
  have hsin_p : ∀ lam : ℂ, Complex.sin (lam + Complex.I * (η : ℂ) / 2) =
      (Complex.exp (lam * Complex.I) * w' - Complex.exp (-(lam * Complex.I)) * w) /
        (2 * Complex.I) := fun lam ↦ by
    rw [complex_sin_eq_exp]; dsimp [w, w']; rw [← Complex.exp_add, ← Complex.exp_add]
    have ha : (lam + Complex.I * (η : ℂ) / 2) * Complex.I =
        lam * Complex.I + -((η : ℂ) / 2) := by linear_combination ((η : ℂ) / 2) * hIsq
    have hb : -((lam + Complex.I * (η : ℂ) / 2) * Complex.I) =
        -(lam * Complex.I) + (η : ℂ) / 2 := by rw [ha]; ring
    rw [hb, ha]
  have hsin_m : ∀ lam : ℂ, Complex.sin (lam - Complex.I * (η : ℂ) / 2) =
      (Complex.exp (lam * Complex.I) * w - Complex.exp (-(lam * Complex.I)) * w') /
        (2 * Complex.I) := fun lam ↦ by
    rw [complex_sin_eq_exp]; dsimp [w, w']; rw [← Complex.exp_add, ← Complex.exp_add]
    have ha : (lam - Complex.I * (η : ℂ) / 2) * Complex.I =
        lam * Complex.I + (η : ℂ) / 2 := by linear_combination -((η : ℂ) / 2) * hIsq
    have hb : -((lam - Complex.I * (η : ℂ) / 2) * Complex.I) =
        -(lam * Complex.I) + -((η : ℂ) / 2) := by rw [ha]; ring
    rw [hb, ha]
  have hphi_p : Complex.sin (lam₂ - lam₁ + Complex.I * (η : ℂ)) =
      (e₂ * e₁' * w' ^ 2 - e₂' * e₁ * w ^ 2) / (2 * Complex.I) := by
    rw [complex_sin_eq_exp]; dsimp [e₁, e₁', e₂, e₂', w, w']
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    have ha : (lam₂ - lam₁ + Complex.I * (η : ℂ)) * Complex.I =
        lam₂ * Complex.I + -(lam₁ * Complex.I) + (2 : ℕ) * -((η : ℂ) / 2) := by
      push_cast; linear_combination (η : ℂ) * hIsq
    have hb : -((lam₂ - lam₁ + Complex.I * (η : ℂ)) * Complex.I) =
        -(lam₂ * Complex.I) + lam₁ * Complex.I + (2 : ℕ) * ((η : ℂ) / 2) := by
      rw [ha]; push_cast; ring
    rw [hb, ha]
  have hphi_m : Complex.sin (lam₂ - lam₁ - Complex.I * (η : ℂ)) =
      (e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2) / (2 * Complex.I) := by
    rw [complex_sin_eq_exp]; dsimp [e₁, e₁', e₂, e₂', w, w']
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    have ha : (lam₂ - lam₁ - Complex.I * (η : ℂ)) * Complex.I =
        lam₂ * Complex.I + -(lam₁ * Complex.I) + (2 : ℕ) * ((η : ℂ) / 2) := by
      push_cast; linear_combination -(η : ℂ) * hIsq
    have hb : -((lam₂ - lam₁ - Complex.I * (η : ℂ)) * Complex.I) =
        -(lam₂ * Complex.I) + lam₁ * Complex.I + (2 : ℕ) * -((η : ℂ) / 2) := by
      rw [ha]; push_cast; ring
    rw [hb, ha]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  simp only [orbachPhi_def, orbachMu_def, hΔ, hne1, ↓reduceIte, hη] at hd₁ hd₂ hden hphi ⊢
  rw [hsin_p lam₁, hsin_m lam₁, div_div_div_cancel_right₀ h2I,
    neg_div' (e₁ * w - e₁' * w') (e₁ * w' - e₁' * w)] at hden ⊢
  rw [hsin_p lam₂, hsin_m lam₂, div_div_div_cancel_right₀ h2I,
    neg_div' (e₂ * w - e₂' * w') (e₂ * w' - e₂' * w)] at hden ⊢
  rw [hphi_p, hphi_m, div_div_div_cancel_right₀ h2I]
  have hd1' : e₁ * w - e₁' * w' ≠ 0 := fun h ↦ hd₁ (by rw [hsin_m lam₁, h, zero_div])
  have hd2' : e₂ * w - e₂' * w' ≠ 0 := fun h ↦ hd₂ (by rw [hsin_m lam₂, h, zero_div])
  have hp' : e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2 ≠ 0 := fun h ↦
    hphi (by rw [hphi_m, h, zero_div])
  rw [hΔ_eq] at hden ⊢
  exact sameColorPhase_of_fraction hd1' hd2' hden hp' (orbach_ratio_eq e₁ e₁' e₂ e₂' w w' hw)

/-- Orbach parameterization identity in the rational regime $\Delta = 1$ (`\eqref{eq:paravp}`). -/
theorem sameColorPhase_orbachMu_eq_one (lam₁ lam₂ : ℂ)
    (hd₁ : lam₁ - Complex.I / 2 ≠ 0) (hd₂ : lam₂ - Complex.I / 2 ≠ 0)
    (hden : orbachMu 1 lam₁ * orbachMu 1 lam₂ + 1 + 2 * (1 : ℂ) * orbachMu 1 lam₁ ≠ 0)
    (hphi : orbachPhi 1 (lam₂ - lam₁ - Complex.I * (orbachEta 1 : ℂ)) ≠ 0) :
    sameColorPhase (1 : ℂ) (orbachMu 1 lam₁) (orbachMu 1 lam₂) =
      orbachPhi 1 (lam₂ - lam₁ + Complex.I * (orbachEta 1 : ℂ)) /
        orbachPhi 1 (lam₂ - lam₁ - Complex.I * (orbachEta 1 : ℂ)) := by
  have h1lt : ¬ (1 : ℝ) < 1 := lt_irrefl _
  simp only [orbachPhi_def, orbachMu_def, orbachEta_def, h1lt, ↓reduceIte,
    Complex.ofReal_one, mul_one] at hden hphi ⊢
  have hid : -(-(lam₁ + Complex.I / 2) * -(lam₂ + Complex.I / 2) +
      (lam₁ - Complex.I / 2) * (lam₂ - Complex.I / 2) +
      2 * 1 * -(lam₂ + Complex.I / 2) * (lam₁ - Complex.I / 2)) *
      (lam₂ - lam₁ - Complex.I) =
      (-(lam₁ + Complex.I / 2) * -(lam₂ + Complex.I / 2) +
      (lam₁ - Complex.I / 2) * (lam₂ - Complex.I / 2) +
      2 * 1 * -(lam₁ + Complex.I / 2) * (lam₂ - Complex.I / 2)) *
      (lam₂ - lam₁ + Complex.I) := by
    ring
  exact sameColorPhase_of_fraction hd₁ hd₂ (by simpa only [mul_one] using hden) hphi hid

/-- Orbach parameterization identity in the regime $-1 \le \Delta < 1$ (covering $0 \le \Delta < 1$
in `\eqref{eq:paravp}`). -/
theorem sameColorPhase_orbachMu_lt_one {Δ : ℝ} (hΔ_ge : -1 ≤ Δ) (hΔ : Δ < 1) (lam₁ lam₂ : ℂ)
    (hd₁ : orbachPhi Δ (lam₁ - Complex.I * (orbachEta Δ : ℂ) / 2) ≠ 0)
    (hd₂ : orbachPhi Δ (lam₂ - Complex.I * (orbachEta Δ : ℂ) / 2) ≠ 0)
    (hden : orbachMu Δ lam₁ * orbachMu Δ lam₂ + 1 + 2 * (Δ : ℂ) * orbachMu Δ lam₁ ≠ 0)
    (hphi : orbachPhi Δ (lam₂ - lam₁ - Complex.I * (orbachEta Δ : ℂ)) ≠ 0) :
    sameColorPhase (Δ : ℂ) (orbachMu Δ lam₁) (orbachMu Δ lam₂) =
      orbachPhi Δ (lam₂ - lam₁ + Complex.I * (orbachEta Δ : ℂ)) /
        orbachPhi Δ (lam₂ - lam₁ - Complex.I * (orbachEta Δ : ℂ)) := by
  have hnot : ¬ 1 < Δ := not_lt.mpr (le_of_lt hΔ)
  have hne1 : Δ ≠ 1 := ne_of_lt hΔ
  let η : ℝ := Real.arccos Δ
  have hη : (orbachEta Δ : ℂ) = η := by simp [orbachEta_def, hnot, hne1, η]
  let e₁ := Complex.exp lam₁
  let e₁' := Complex.exp (-lam₁)
  let e₂ := Complex.exp lam₂
  let e₂' := Complex.exp (-lam₂)
  let w := Complex.exp (-(Complex.I * (η : ℂ) / 2))
  let w' := Complex.exp (Complex.I * (η : ℂ) / 2)
  have hw : w * w' = 1 := by dsimp [w, w']; rw [← Complex.exp_add]; simp
  have hΔ_eq : (Δ : ℂ) = (w ^ 2 + w' ^ 2) / 2 := by
    have hc : (Δ : ℂ) = (Real.cos η : ℂ) := by
      congr 1; exact (Real.cos_arccos hΔ_ge (le_of_lt hΔ)).symm
    rw [hc, real_cos_eq_exp, add_comm (w ^ 2)]
    dsimp [w, w']; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 3 <;> push_cast <;> ring
  have hsinh_p : ∀ lam : ℂ, Complex.sinh (lam + Complex.I * (η : ℂ) / 2) =
      (Complex.exp lam * w' - Complex.exp (-lam) * w) / 2 := fun lam ↦ by
    rw [complex_sinh_eq_exp]; dsimp [w, w']; rw [← Complex.exp_add, ← Complex.exp_add]
    congr 3; ring
  have hsinh_m : ∀ lam : ℂ, Complex.sinh (lam - Complex.I * (η : ℂ) / 2) =
      (Complex.exp lam * w - Complex.exp (-lam) * w') / 2 := fun lam ↦ by
    rw [complex_sinh_eq_exp]; dsimp [w, w']; rw [← Complex.exp_add, ← Complex.exp_add]
    congr 3; ring
  have hphi_p : Complex.sinh (lam₂ - lam₁ + Complex.I * (η : ℂ)) =
      (e₂ * e₁' * w' ^ 2 - e₂' * e₁ * w ^ 2) / 2 := by
    rw [complex_sinh_eq_exp]; dsimp [e₁, e₁', e₂, e₂', w, w']
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 3 <;> push_cast <;> ring
  have hphi_m : Complex.sinh (lam₂ - lam₁ - Complex.I * (η : ℂ)) =
      (e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2) / 2 := by
    rw [complex_sinh_eq_exp]; dsimp [e₁, e₁', e₂, e₂', w, w']
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 3 <;> push_cast <;> ring
  simp only [orbachPhi_def, orbachMu_def, hnot, hne1, ↓reduceIte, hη] at hd₁ hd₂ hden hphi ⊢
  rw [hsinh_p lam₁, hsinh_m lam₁, div_div_div_cancel_right₀ two_ne_zero,
    neg_div' (e₁ * w - e₁' * w') (e₁ * w' - e₁' * w)] at hden ⊢
  rw [hsinh_p lam₂, hsinh_m lam₂, div_div_div_cancel_right₀ two_ne_zero,
    neg_div' (e₂ * w - e₂' * w') (e₂ * w' - e₂' * w)] at hden ⊢
  rw [hphi_p, hphi_m, div_div_div_cancel_right₀ two_ne_zero]
  have hd1' : e₁ * w - e₁' * w' ≠ 0 := fun h ↦ hd₁ (by rw [hsinh_m lam₁, h, zero_div])
  have hd2' : e₂ * w - e₂' * w' ≠ 0 := fun h ↦ hd₂ (by rw [hsinh_m lam₂, h, zero_div])
  have hp' : e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2 ≠ 0 := fun h ↦
    hphi (by rw [hphi_m, h, zero_div])
  rw [hΔ_eq] at hden ⊢
  exact sameColorPhase_of_fraction hd1' hd2' hden hp' (orbach_ratio_eq e₁ e₁' e₂ e₂' w w' hw)

/-- Unified Orbach parameterization identity for all $-1 \le \Delta$ (`\eqref{eq:paravp}`). -/
theorem sameColorPhase_orbachMu_eq {Δ : ℝ} (hΔ : -1 ≤ Δ) (lam₁ lam₂ : ℂ)
    (hd₁ : orbachPhi Δ (lam₁ - Complex.I * (orbachEta Δ : ℂ) / 2) ≠ 0)
    (hd₂ : orbachPhi Δ (lam₂ - Complex.I * (orbachEta Δ : ℂ) / 2) ≠ 0)
    (hden : orbachMu Δ lam₁ * orbachMu Δ lam₂ + 1 + 2 * (Δ : ℂ) * orbachMu Δ lam₁ ≠ 0)
    (hphi : orbachPhi Δ (lam₂ - lam₁ - Complex.I * (orbachEta Δ : ℂ)) ≠ 0) :
    sameColorPhase (Δ : ℂ) (orbachMu Δ lam₁) (orbachMu Δ lam₂) =
      orbachPhi Δ (lam₂ - lam₁ + Complex.I * (orbachEta Δ : ℂ)) /
        orbachPhi Δ (lam₂ - lam₁ - Complex.I * (orbachEta Δ : ℂ)) := by
  rcases lt_trichotomy 1 Δ with hgt | heq | hlt
  · exact sameColorPhase_orbachMu_gt_one hgt lam₁ lam₂ hd₁ hd₂ hden hphi
  · subst heq
    have h1lt : ¬ (1 : ℝ) < 1 := lt_irrefl _
    simp only [orbachPhi_def, orbachEta_def, h1lt, ↓reduceIte,
      Complex.ofReal_one, mul_one] at hd₁ hd₂
    exact sameColorPhase_orbachMu_eq_one lam₁ lam₂ hd₁ hd₂ hden hphi
  · exact sameColorPhase_orbachMu_lt_one hΔ hlt lam₁ lam₂ hd₁ hd₂ hden hphi

private lemma complex_sin_of_real_add_I_im_ne_zero (x y : ℝ) (hy : y ≠ 0) :
    Complex.sin (x + Complex.I * y) ≠ 0 := by
  intro hz
  rw [complex_sin_eq_exp, div_eq_zero_iff] at hz
  rcases hz with hsub | h2I
  · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp hsub)
    have hIsq : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    have hk' : ((-y : ℝ) : ℂ) + Complex.I * x =
        ((y : ℝ) : ℂ) + Complex.I * ((-x + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      calc ((-y : ℝ) : ℂ) + Complex.I * x = ((x : ℂ) + Complex.I * y) * Complex.I := by
            push_cast; linear_combination -y * hIsq
        _ = -((x + Complex.I * y) * Complex.I) + k * (2 * Real.pi * Complex.I) := hk
        _ = _ := by push_cast; linear_combination (-y) * hIsq
    have hre := congrArg Complex.re hk'
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      zero_mul, Complex.I_im, mul_zero, sub_zero, add_zero] at hre
    exact hy (by linarith)
  · exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2I

private lemma complex_sinh_of_real_add_I_im_ne_zero (x y : ℝ) (hx : x ≠ 0) :
    Complex.sinh (x + Complex.I * y) ≠ 0 := by
  intro hz
  rw [complex_sinh_eq_exp, div_eq_zero_iff] at hz
  rcases hz with hsub | h2
  · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp hsub)
    have hk' : (x : ℂ) + Complex.I * y =
        ((-x : ℝ) : ℂ) + Complex.I * ((-y + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      calc (x : ℂ) + Complex.I * y = -((x : ℂ) + Complex.I * y) + k * (2 * Real.pi * Complex.I) :=
            hk
        _ = _ := by push_cast; ring
    have hre := congrArg Complex.re hk'
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      zero_mul, Complex.I_im, mul_zero, sub_zero, add_zero] at hre
    exact hx (by linarith)
  · exact two_ne_zero h2

/-- Concrete non-vacuity check in the regime $\Delta = 2 > 1$ at
$(\lambda_1, \lambda_2) = (1, 0)$. -/
theorem concrete_orbach_gt_one :
    let Δ : ℝ := 2
    sameColorPhase (Δ : ℂ) (orbachMu Δ 1) (orbachMu Δ 0) =
      orbachPhi Δ (0 - 1 + Complex.I * (orbachEta Δ : ℂ)) /
        orbachPhi Δ (0 - 1 - Complex.I * (orbachEta Δ : ℂ)) := by
  intro Δ
  let η : ℝ := Real.arcosh 2
  have hη_pos : 0 < η := Real.arcosh_pos (by norm_num)
  have hη : orbachEta Δ = η := by simp [orbachEta_def, Δ, η]
  have hd₁ : orbachPhi Δ (1 - Complex.I * (orbachEta Δ : ℂ) / 2) ≠ 0 := by
    simp only [orbachPhi_def, Δ, show (1 : ℝ) < 2 by norm_num, ↓reduceIte, hη]
    rw [show (1 : ℂ) - Complex.I * (η : ℂ) / 2 =
      ((1 : ℝ) : ℂ) + Complex.I * ((-(η / 2) : ℝ) : ℂ) by push_cast; ring]
    exact complex_sin_of_real_add_I_im_ne_zero 1 (-(η / 2)) (by linarith)
  have hd₂ : orbachPhi Δ (0 - Complex.I * (orbachEta Δ : ℂ) / 2) ≠ 0 := by
    simp only [orbachPhi_def, Δ, show (1 : ℝ) < 2 by norm_num, ↓reduceIte, hη]
    rw [show (0 : ℂ) - Complex.I * (η : ℂ) / 2 =
      ((0 : ℝ) : ℂ) + Complex.I * ((-(η / 2) : ℝ) : ℂ) by push_cast; ring]
    exact complex_sin_of_real_add_I_im_ne_zero 0 (-(η / 2)) (by linarith)
  have hphi : orbachPhi Δ (0 - 1 - Complex.I * (orbachEta Δ : ℂ)) ≠ 0 := by
    simp only [orbachPhi_def, Δ, show (1 : ℝ) < 2 by norm_num, ↓reduceIte, hη]
    rw [show (0 : ℂ) - 1 - Complex.I * (η : ℂ) =
      ((-1 : ℝ) : ℂ) + Complex.I * ((-η : ℝ) : ℂ) by push_cast; ring]
    exact complex_sin_of_real_add_I_im_ne_zero (-1) (-η) (by linarith)
  have hden : orbachMu Δ 1 * orbachMu Δ 0 + 1 + 2 * (Δ : ℂ) * orbachMu Δ 1 ≠ 0 := by
    let e₁ := Complex.exp ((1 : ℂ) * Complex.I)
    let e₁' := Complex.exp (-((1 : ℂ) * Complex.I))
    let e₂ := Complex.exp ((0 : ℂ) * Complex.I)
    let e₂' := Complex.exp (-((0 : ℂ) * Complex.I))
    let w := Complex.exp ((η : ℂ) / 2)
    let w' := Complex.exp (-((η : ℂ) / 2))
    have hw : w * w' = 1 := by dsimp [w, w']; rw [← Complex.exp_add]; simp
    have hIsq : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    have hΔ_eq : (Δ : ℂ) = (w ^ 2 + w' ^ 2) / 2 := by
      have hc : (Δ : ℂ) = (Real.cosh η : ℂ) := by
        congr 1; exact (Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 2)).symm
      rw [hc, real_cosh_eq_exp]
      dsimp [w, w']; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 2 <;> ring
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hsin_p : ∀ lam : ℂ, Complex.sin (lam + Complex.I * (η : ℂ) / 2) =
        (Complex.exp (lam * Complex.I) * w' - Complex.exp (-(lam * Complex.I)) * w) /
          (2 * Complex.I) := fun lam ↦ by
      rw [complex_sin_eq_exp]; dsimp [w, w']; rw [← Complex.exp_add, ← Complex.exp_add]
      have ha : (lam + Complex.I * (η : ℂ) / 2) * Complex.I =
          lam * Complex.I + -((η : ℂ) / 2) := by linear_combination ((η : ℂ) / 2) * hIsq
      have hb : -((lam + Complex.I * (η : ℂ) / 2) * Complex.I) =
          -(lam * Complex.I) + (η : ℂ) / 2 := by rw [ha]; ring
      rw [hb, ha]
    have hsin_m : ∀ lam : ℂ, Complex.sin (lam - Complex.I * (η : ℂ) / 2) =
        (Complex.exp (lam * Complex.I) * w - Complex.exp (-(lam * Complex.I)) * w') /
          (2 * Complex.I) := fun lam ↦ by
      rw [complex_sin_eq_exp]; dsimp [w, w']; rw [← Complex.exp_add, ← Complex.exp_add]
      have ha : (lam - Complex.I * (η : ℂ) / 2) * Complex.I =
          lam * Complex.I + (η : ℂ) / 2 := by linear_combination -((η : ℂ) / 2) * hIsq
      have hb : -((lam - Complex.I * (η : ℂ) / 2) * Complex.I) =
          -(lam * Complex.I) + -((η : ℂ) / 2) := by rw [ha]; ring
      rw [hb, ha]
    have hphi_m : Complex.sin (0 - 1 - Complex.I * (η : ℂ)) =
        (e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2) / (2 * Complex.I) := by
      rw [complex_sin_eq_exp]; dsimp [e₁, e₁', e₂, e₂', w, w']
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]
      have ha : ((0 : ℂ) - 1 - Complex.I * (η : ℂ)) * Complex.I =
          (0 : ℂ) * Complex.I + -((1 : ℂ) * Complex.I) + (2 : ℕ) * ((η : ℂ) / 2) := by
        push_cast; linear_combination -(η : ℂ) * hIsq
      have hb : -(((0 : ℂ) - 1 - Complex.I * (η : ℂ)) * Complex.I) =
          -((0 : ℂ) * Complex.I) + (1 : ℂ) * Complex.I + (2 : ℕ) * -((η : ℂ) / 2) := by
        rw [ha]; push_cast; ring
      rw [hb, ha]
    simp only [orbachMu_def, orbachPhi_def, Δ, show (1 : ℝ) < 2 by norm_num,
      show (2 : ℝ) ≠ 1 by norm_num, ↓reduceIte, hη] at hd₁ hd₂ hphi ⊢
    rw [hsin_p 1, hsin_m 1, div_div_div_cancel_right₀ h2I,
      neg_div' (e₁ * w - e₁' * w') (e₁ * w' - e₁' * w)]
    rw [hsin_p 0, hsin_m 0, div_div_div_cancel_right₀ h2I,
      neg_div' (e₂ * w - e₂' * w') (e₂ * w' - e₂' * w)]
    rw [hΔ_eq]
    have hd1' : e₁ * w - e₁' * w' ≠ 0 := fun h ↦ hd₁ (by rw [hsin_m 1, h, zero_div])
    have hd2' : e₂ * w - e₂' * w' ≠ 0 := fun h ↦ hd₂ (by rw [hsin_m 0, h, zero_div])
    have hp' : e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2 ≠ 0 := fun h ↦
      hphi (by rw [hphi_m, h, zero_div])
    have hw_ne : w ^ 2 - w' ^ 2 ≠ 0 := by
      intro hsub
      have h1 : (Real.exp η : ℂ) = Real.exp (-η) := by
        dsimp [w, w'] at hsub
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
          show ((2 : ℕ) : ℂ) * ((η : ℂ) / 2) = η by push_cast; ring,
          show ((2 : ℕ) : ℂ) * -((η : ℂ) / 2) = ((-η : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, ← Complex.ofReal_exp] at hsub
        exact sub_eq_zero.mp hsub
      have h2 : Real.exp η = Real.exp (-η) := Complex.ofReal_inj.mp h1
      linarith [Real.exp_lt_exp.mpr (by linarith : -η < η)]
    exact orbach_frac_den_ne_zero hw hd1' hd2' hw_ne hp'
  exact sameColorPhase_orbachMu_gt_one (by norm_num) 1 0 hd₁ hd₂ hden hphi

/-- Concrete non-vacuity check in the regime $\Delta = 1$ at $(\lambda_1, \lambda_2) = (1, 0)$. -/
theorem concrete_orbach_eq_one :
    sameColorPhase (1 : ℂ) (orbachMu 1 1) (orbachMu 1 0) =
      orbachPhi 1 (0 - 1 + Complex.I * (orbachEta 1 : ℂ)) /
        orbachPhi 1 (0 - 1 - Complex.I * (orbachEta 1 : ℂ)) := by
  have hd₁ : (1 : ℂ) - Complex.I / 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hd₂ : (0 : ℂ) - Complex.I / 2 ≠ 0 := by
    intro h; have := congrArg Complex.im h; norm_num at this
  have hphi : orbachPhi 1 (0 - 1 - Complex.I * (orbachEta 1 : ℂ)) ≠ 0 := by
    simp only [orbachPhi_def, orbachEta_def, show ¬ (1 : ℝ) < 1 from lt_irrefl _, ↓reduceIte,
      Complex.ofReal_one, mul_one]
    intro h; have := congrArg Complex.re h; norm_num at this
  have hden : orbachMu 1 1 * orbachMu 1 0 + 1 + 2 * (1 : ℂ) * orbachMu 1 1 ≠ 0 := by
    simp only [orbachMu_def, ↓reduceIte]
    have h0 : -((0 : ℂ) + Complex.I / 2) / ((0 : ℂ) - Complex.I / 2) = 1 := by
      rw [zero_add, zero_sub, neg_div_neg_eq, div_self (by
        intro h; have := congrArg Complex.im h; norm_num at this)]
    rw [h0, mul_one, mul_one]
    intro hz
    have hm := congrArg (· * ((1 : ℂ) - Complex.I / 2)) hz
    rw [zero_mul, add_mul, add_mul,
      show -(1 + Complex.I / 2) / ((1 : ℂ) - Complex.I / 2) * ((1 : ℂ) - Complex.I / 2) =
        -(1 + Complex.I / 2) from div_mul_cancel₀ _ hd₁,
      show 2 * (-(1 + Complex.I / 2) / ((1 : ℂ) - Complex.I / 2)) * ((1 : ℂ) - Complex.I / 2) =
        2 * -(1 + Complex.I / 2) by
          rw [mul_assoc, div_mul_cancel₀ _ hd₁]] at hm
    have hre := congrArg Complex.re hm; norm_num at hre
  exact sameColorPhase_orbachMu_eq_one 1 0 hd₁ hd₂ hden hphi

/-- Concrete non-vacuity check in the regime $0 \le \Delta = 1/2 < 1$ at
$(\lambda_1, \lambda_2) = (1, 0)$. -/
theorem concrete_orbach_lt_one :
    let Δ : ℝ := 1 / 2
    sameColorPhase (Δ : ℂ) (orbachMu Δ 1) (orbachMu Δ 0) =
      orbachPhi Δ (0 - 1 + Complex.I * (orbachEta Δ : ℂ)) /
        orbachPhi Δ (0 - 1 - Complex.I * (orbachEta Δ : ℂ)) := by
  intro Δ
  let η : ℝ := Real.arccos (1 / 2)
  have hη : orbachEta Δ = η := by simp [orbachEta_def, Δ, η]; norm_num
  have hη_bd : 0 < η ∧ η < Real.pi :=
    ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi.mpr (by norm_num)⟩
  have hd₁ : orbachPhi Δ (1 - Complex.I * (orbachEta Δ : ℂ) / 2) ≠ 0 := by
    simp only [orbachPhi_def, Δ, show ¬ (1 : ℝ) < 1 / 2 by norm_num,
      show (1 / 2 : ℝ) ≠ 1 by norm_num, ↓reduceIte, hη]
    rw [show (1 : ℂ) - Complex.I * (η : ℂ) / 2 =
      ((1 : ℝ) : ℂ) + Complex.I * ((-(η / 2) : ℝ) : ℂ) by push_cast; ring]
    exact complex_sinh_of_real_add_I_im_ne_zero 1 (-(η / 2)) one_ne_zero
  have hd₂ : orbachPhi Δ (0 - Complex.I * (orbachEta Δ : ℂ) / 2) ≠ 0 := by
    simp only [orbachPhi_def, Δ, show ¬ (1 : ℝ) < 1 / 2 by norm_num,
      show (1 / 2 : ℝ) ≠ 1 by norm_num, ↓reduceIte, hη]
    intro hz
    rw [complex_sinh_eq_exp, div_eq_zero_iff] at hz
    rcases hz with hsub | h2
    · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp hsub)
      have hk' : Complex.I * ((-(η / 2) : ℝ) : ℂ) =
          Complex.I * (((η / 2 + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
        calc Complex.I * ((-(η / 2) : ℝ) : ℂ) = 0 - Complex.I * (η : ℂ) / 2 := by push_cast; ring
          _ = -(0 - Complex.I * (η : ℂ) / 2) + k * (2 * Real.pi * Complex.I) := hk
          _ = _ := by push_cast; ring
      have hre := Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hk')
      have hk_eq : ((-k : ℤ) : ℝ) * (2 * Real.pi) = η := by push_cast; linarith
      rcases le_or_gt (-k) 0 with hk0 | hk1
      · have : ((-k : ℤ) : ℝ) * (2 * Real.pi) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk0) (by positivity)
        linarith [hη_bd.1]
      · have h1 : (1 : ℝ) ≤ ((-k : ℤ) : ℝ) := by exact_mod_cast hk1
        have : 2 * Real.pi ≤ ((-k : ℤ) : ℝ) * (2 * Real.pi) :=
          le_mul_of_one_le_left (by positivity) h1
        linarith [hη_bd.2, Real.pi_pos]
    · exact two_ne_zero h2
  have hphi : orbachPhi Δ (0 - 1 - Complex.I * (orbachEta Δ : ℂ)) ≠ 0 := by
    simp only [orbachPhi_def, Δ, show ¬ (1 : ℝ) < 1 / 2 by norm_num,
      show (1 / 2 : ℝ) ≠ 1 by norm_num, ↓reduceIte, hη]
    rw [show (0 : ℂ) - 1 - Complex.I * (η : ℂ) =
      ((-1 : ℝ) : ℂ) + Complex.I * ((-η : ℝ) : ℂ) by push_cast; ring]
    exact complex_sinh_of_real_add_I_im_ne_zero (-1) (-η) (by norm_num)
  have hden : orbachMu Δ 1 * orbachMu Δ 0 + 1 + 2 * (Δ : ℂ) * orbachMu Δ 1 ≠ 0 := by
    let e₁ := Complex.exp (1 : ℂ)
    let e₁' := Complex.exp (-1 : ℂ)
    let e₂ := Complex.exp (0 : ℂ)
    let e₂' := Complex.exp (-0 : ℂ)
    let w := Complex.exp (-(Complex.I * (η : ℂ) / 2))
    let w' := Complex.exp (Complex.I * (η : ℂ) / 2)
    have hw : w * w' = 1 := by dsimp [w, w']; rw [← Complex.exp_add]; simp
    have hΔ_eq : (Δ : ℂ) = (w ^ 2 + w' ^ 2) / 2 := by
      have hc : (Δ : ℂ) = (Real.cos η : ℂ) := by
        congr 1; exact (Real.cos_arccos (by norm_num) (by norm_num)).symm
      rw [hc, real_cos_eq_exp, add_comm (w ^ 2)]
      dsimp [w, w']; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 3 <;> push_cast <;> ring
    have hsinh_p : ∀ lam : ℂ, Complex.sinh (lam + Complex.I * (η : ℂ) / 2) =
        (Complex.exp lam * w' - Complex.exp (-lam) * w) / 2 := fun lam ↦ by
      rw [complex_sinh_eq_exp]; dsimp [w, w']; rw [← Complex.exp_add, ← Complex.exp_add]
      congr 3; ring
    have hsinh_m : ∀ lam : ℂ, Complex.sinh (lam - Complex.I * (η : ℂ) / 2) =
        (Complex.exp lam * w - Complex.exp (-lam) * w') / 2 := fun lam ↦ by
      rw [complex_sinh_eq_exp]; dsimp [w, w']; rw [← Complex.exp_add, ← Complex.exp_add]
      congr 3; ring
    have hphi_m : Complex.sinh (0 - 1 - Complex.I * (η : ℂ)) =
        (e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2) / 2 := by
      rw [complex_sinh_eq_exp]; dsimp [e₁, e₁', e₂, e₂', w, w']
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 3 <;> push_cast <;> ring
    simp only [orbachMu_def, orbachPhi_def, Δ, show ¬ (1 : ℝ) < 1 / 2 by norm_num,
      show (1 / 2 : ℝ) ≠ 1 by norm_num, ↓reduceIte, hη] at hd₁ hd₂ hphi ⊢
    rw [hsinh_p 1, hsinh_m 1, div_div_div_cancel_right₀ two_ne_zero,
      neg_div' (e₁ * w - e₁' * w') (e₁ * w' - e₁' * w)]
    rw [hsinh_p 0, hsinh_m 0, div_div_div_cancel_right₀ two_ne_zero,
      neg_div' (e₂ * w - e₂' * w') (e₂ * w' - e₂' * w)]
    rw [hΔ_eq]
    have hd1' : e₁ * w - e₁' * w' ≠ 0 := fun h ↦ hd₁ (by rw [hsinh_m 1, h, zero_div])
    have hd2' : e₂ * w - e₂' * w' ≠ 0 := fun h ↦ hd₂ (by rw [hsinh_m 0, h, zero_div])
    have hp' : e₂ * e₁' * w ^ 2 - e₂' * e₁ * w' ^ 2 ≠ 0 := fun h ↦
      hphi (by rw [hphi_m, h, zero_div])
    have hw_ne : w ^ 2 - w' ^ 2 ≠ 0 := by
      intro hsub
      have hsub' : Complex.exp ((η : ℂ) * Complex.I) - Complex.exp (-((η : ℂ) * Complex.I)) =
          0 := by
        dsimp [w, w'] at hsub
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at hsub
        have h1 : ((2 : ℕ) : ℂ) * -(Complex.I * (η : ℂ) / 2) = -((η : ℂ) * Complex.I) := by
          push_cast; ring
        have h2 : ((2 : ℕ) : ℂ) * (Complex.I * (η : ℂ) / 2) = (η : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, h2] at hsub; exact neg_eq_zero.mp (by linear_combination hsub)
      rw [show -((η : ℂ) * Complex.I) = ((-η : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg] at hsub'
      have him := congrArg Complex.im hsub'
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.mul_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
        Complex.zero_im] at him
      have hsin_pos : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη_bd.1 hη_bd.2
      linarith
    exact orbach_frac_den_ne_zero hw hd1' hd2' hw_ne hp'
  exact sameColorPhase_orbachMu_lt_one (by norm_num) (by norm_num) 1 0 hd₁ hd₂ hden hphi

/-! ### 2. Appendix B: Orthogonality, Normalization, and $n = L$ Slater Determinant -/

/-- Free-fermion Bethe Ansatz weight $w_I(\mu) = \sum_{\sigma \in S_n} \mathrm{sgn}(\sigma)
\prod_a \mu_{\sigma(a)}^{I_a}$ (Appendix B, line 604). -/
noncomputable def freeBetheWeight {n L : ℕ} (μ : Fin n → ℂ) (I : SiteConfig L n) : ℂ :=
  betheScarWeight μ (slaterBetheA n) I

/-- Unfolded formula for `freeBetheWeight`. -/
theorem freeBetheWeight_def {n L : ℕ} (μ : Fin n → ℂ) (I : SiteConfig L n) :
    freeBetheWeight μ I = betheScarWeight μ (slaterBetheA n) I := by rfl

/-- Geometric sum over $L$-th roots of unity: $\sum_{j=0}^{L-1} z^j = L$ if $z = 1$, else $0$. -/
theorem rootsOfUnitySumEq {L : ℕ} {z : ℂ} (hzL : z ^ L = 1) :
    (∑ j : Fin L, z ^ (j : ℕ)) = if z = 1 then (L : ℂ) else 0 := by
  split_ifs with hz1
  · subst hz1; simp
  · rw [Fin.sum_univ_eq_sum_range (fun j ↦ z ^ j) L]
    have hgs := geom_sum_mul z L
    rw [hzL, sub_self] at hgs
    exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hz1)

private lemma norm_eq_one_of_pow_eq_one {L : ℕ} (hL : 0 < L) {z : ℂ} (hzL : z ^ L = 1) :
    ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ L = 1 := by rw [← norm_pow, hzL, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.ne_of_gt hL)).mp hpow

private lemma star_eq_inv_of_pow_eq_one {L : ℕ} (hL : 0 < L) {z : ℂ} (hzL : z ^ L = 1) :
    star z = z⁻¹ := by
  have hnorm : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one hL hzL
  have hmul : z * star z = 1 := by
    change z * starRingEnd ℂ z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  exact eq_inv_of_mul_eq_one_right hmul

private noncomputable def slaterWeightSum {L n : ℕ} (μ : Fin n → ℂ) (i : Fin n → Fin L) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), slaterBetheA n σ * ∏ a : Fin n, (μ (σ a)) ^ (i a : ℕ)

private lemma slaterWeightSum_comp_perm {L n : ℕ} (μ : Fin n → ℂ) (i : Fin n → Fin L)
    (π : Equiv.Perm (Fin n)) :
    slaterWeightSum μ (i ∘ π) = slaterBetheA n π * slaterWeightSum μ i := by
  rw [slaterWeightSum, slaterWeightSum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun σ ↦ ?_
  have hprod : (∏ a : Fin n, (μ (σ a)) ^ ((i ∘ π) a : ℕ)) =
      ∏ b : Fin n, (μ ((σ * π⁻¹) b)) ^ (i b : ℕ) :=
    (Finset.prod_congr rfl fun a _ ↦ by simp).trans
      (Equiv.prod_comp π fun b ↦ (μ ((σ * π⁻¹) b)) ^ (i b : ℕ))
  simp only [Equiv.coe_mulRight, slaterBetheA_def, map_mul, Units.val_mul, Int.cast_mul,
    Equiv.Perm.sign_inv, hprod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]

private lemma slaterWeightSum_eq_zero_of_not_injective {L n : ℕ} (μ : Fin n → ℂ)
    {i : Fin n → Fin L} (hnot : ¬ Function.Injective i) : slaterWeightSum μ i = 0 := by
  obtain ⟨a, b, hab, hiab⟩ : ∃ a b : Fin n, a ≠ b ∧ i a = i b := by
    by_contra h; exact hnot fun a b e ↦ by_contra fun hne ↦ h ⟨a, b, hne, e⟩
  have hcomp : i ∘ Equiv.swap a b = i := funext fun c ↦ by
    by_cases hca : c = a
    · simp [hca, hiab]
    · by_cases hcb : c = b <;> simp [hca, hcb, hiab, Equiv.swap_apply_of_ne_of_ne]
  have h1 := slaterWeightSum_comp_perm μ i (Equiv.swap a b)
  rw [hcomp, slaterBetheA_def, Equiv.Perm.sign_swap hab] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
  exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * slaterWeightSum μ i = 0)).resolve_left
    two_ne_zero

private lemma sum_mul_conj_slaterWeightSum_eq {L n : ℕ} (μ ν : Fin n → ℂ) :
    (∑ i : Fin n → Fin L, star (slaterWeightSum μ i) * slaterWeightSum ν i) =
      (Nat.factorial n : ℂ) *
        ∑ I : SiteConfig L n, star (freeBetheWeight μ I) * freeBetheWeight ν I := by
  classical
  have hsub : (∑ i : Fin n → Fin L, star (slaterWeightSum μ i) * slaterWeightSum ν i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n → Fin L ↦ Function.Injective i),
        star (slaterWeightSum μ i) * slaterWeightSum ν i := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · rw [slaterWeightSum_eq_zero_of_not_injective μ hi, star_zero, zero_mul]
  have hbij : (∑ p : SiteConfig L n × Equiv.Perm (Fin n),
        star (slaterWeightSum μ (p.1 ∘ p.2)) * slaterWeightSum ν (p.1 ∘ p.2)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n → Fin L ↦ Function.Injective i),
        star (slaterWeightSum μ i) * slaterWeightSum ν i := by
    refine Finset.sum_bij (fun p _ ↦ p.1 ∘ p.2)
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩)
      (fun ⟨I₁, π₁⟩ _ ⟨I₂, π₂⟩ _ hf ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · have hr : Set.range I₁ = Set.range I₂ := by
        rw [← π₁.surjective.range_comp I₁, ← π₂.surjective.range_comp I₂, hf]
      have hI : I₁ = I₂ := (siteConfig_eq_iff_image_eq I₁ I₂).mpr (by
        ext x; simpa [← Set.mem_range] using congrArg (x ∈ ·) hr)
      subst hI; exact Prod.ext rfl (Equiv.ext fun a ↦ I₁.injective (congrFun hf a))
    · have hi' : Function.Injective i := (Finset.mem_filter.mp hi).2
      let S := Finset.univ.image i
      have hcard : S.card = n := by rw [Finset.card_image_of_injective _ hi', Finset.card_fin]
      let eI : Fin n ≃ S := (S.orderIsoOfFin hcard).toEquiv
      let ei : Fin n ≃ S := Equiv.ofBijective
        (fun a ↦ ⟨i a, Finset.mem_image_of_mem i (Finset.mem_univ a)⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ hi' (congrArg Subtype.val h), by simp [Fintype.card_coe, hcard]⟩)
      refine ⟨(S.orderEmbOfFin hcard, ei.trans eI.symm), Finset.mem_univ _, funext fun a ↦ ?_⟩
      change (S.orderEmbOfFin hcard) (eI.symm (ei a)) = i a
      rw [← Finset.coe_orderIsoOfFin_apply]
      exact congrArg Subtype.val (eI.apply_symm_apply (ei a))
  rw [hsub, ← hbij, Fintype.sum_prod_type]
  have hterm : ∀ I : SiteConfig L n, (∑ π : Equiv.Perm (Fin n),
      star (slaterWeightSum μ (I ∘ π)) * slaterWeightSum ν (I ∘ π)) = (Nat.factorial n : ℂ) *
      (star (freeBetheWeight μ I) * freeBetheWeight ν I) := fun I ↦ by
    have hp : ∀ π : Equiv.Perm (Fin n),
        star (slaterWeightSum μ (I ∘ π)) * slaterWeightSum ν (I ∘ π) =
        star (freeBetheWeight μ I) * freeBetheWeight ν I := fun π ↦ by
      have hs2 : star (slaterBetheA n π) * slaterBetheA n π = 1 := by
        rw [slaterBetheA_def]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
      rw [slaterWeightSum_comp_perm, slaterWeightSum_comp_perm, star_mul]
      calc _ = (star (slaterBetheA n π) * slaterBetheA n π) *
            (star (slaterWeightSum μ I) * slaterWeightSum ν I) := by ring
        _ = _ := by
          rw [hs2, one_mul]; simp only [freeBetheWeight_def, betheScarWeight_def, slaterWeightSum]
    rw [Finset.sum_congr rfl fun π _ ↦ hp π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun I _ ↦ hterm I, ← Finset.mul_sum]

private lemma sum_mul_conj_slaterWeightSum_roots {L n : ℕ} (hL : 0 < L)
    (μ ν : Fin n → ℂ) (hμL : ∀ a, (μ a) ^ L = 1) (hνL : ∀ a, (ν a) ^ L = 1) :
    (∑ i : Fin n → Fin L, star (slaterWeightSum μ i) * slaterWeightSum ν i) =
      ∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n),
        slaterBetheA n σ * slaterBetheA n ρ *
          ∏ a : Fin n, if μ (σ a) = ν (ρ a) then (L : ℂ) else 0 := by
  have hgeom : ∀ a b : Fin n, (∑ j : Fin L, (star (μ a) * ν b) ^ (j : ℕ)) =
      if μ a = ν b then (L : ℂ) else 0 := fun a b ↦ by
    have hstar : star (μ a) = (μ a)⁻¹ := star_eq_inv_of_pow_eq_one hL (hμL a)
    have hpow : (star (μ a) * ν b) ^ L = 1 := by
      rw [hstar, mul_pow, inv_pow, hμL a, hνL b, inv_one, one_mul]
    rw [rootsOfUnitySumEq hpow]
    have hμ0 : μ a ≠ 0 := by
      intro hz; have ha := hμL a; rw [hz, zero_pow (Nat.ne_of_gt hL)] at ha; norm_num at ha
    have heq_iff : star (μ a) * ν b = 1 ↔ μ a = ν b := by
      rw [hstar, inv_mul_eq_one₀ hμ0, eq_comm]
    by_cases h : μ a = ν b
    · rw [ite_eq_left (heq_iff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt heq_iff.mp h), ite_eq_right h]
  have hexp : ∀ i : Fin n → Fin L, star (slaterWeightSum μ i) * slaterWeightSum ν i =
      ∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n), slaterBetheA n σ * slaterBetheA n ρ *
        ∏ a : Fin n, (star (μ (σ a)) * ν (ρ a)) ^ (i a : ℕ) := fun i ↦ by
    rw [slaterWeightSum, slaterWeightSum, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hs : star (slaterBetheA n σ) = slaterBetheA n σ := by simp [slaterBetheA_def]
    rw [star_mul, hs, star_prod]; simp_rw [star_pow]
    rw [show (∏ x : Fin n, star (μ (σ x)) ^ (i x : ℕ)) * slaterBetheA n σ *
        (slaterBetheA n ρ * ∏ a : Fin n, ν (ρ a) ^ (i a : ℕ)) =
        slaterBetheA n σ * slaterBetheA n ρ *
        ((∏ x : Fin n, star (μ (σ x)) ^ (i x : ℕ)) *
          ∏ a : Fin n, ν (ρ a) ^ (i a : ℕ)) by ring, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun a _ ↦ (mul_pow _ _ _).symm
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [← Fintype.prod_sum (fun (a : Fin n) (j : Fin L) ↦
    (star (μ (σ a)) * ν (ρ a)) ^ (j : ℕ))]
  exact Finset.prod_congr rfl fun a _ ↦ hgeom (σ a) (ρ a)

/-- Appendix B general inner product identity (lines 605–615) for $L$-th roots of unity with
`μ` injective: $\sum_I w_I(\mu)^* w_I(\nu)$ equals $\mathrm{sgn}(\pi) L^n$ if $\nu = \mu \circ \pi$
for a permutation $\pi \in S_n$, and $0$ if $\mathrm{range}(\mu) \ne \mathrm{range}(\nu)$. -/
theorem inner_freeBetheWeight_eq {L n : ℕ} (hL : 0 < L)
    (μ ν : Fin n → ℂ) (hμL : ∀ a, (μ a) ^ L = 1) (hνL : ∀ a, (ν a) ^ L = 1)
    (hμ_inj : Function.Injective μ) :
    (∑ I : SiteConfig L n, star (freeBetheWeight μ I) * freeBetheWeight ν I) =
      if h : ∃ π : Equiv.Perm (Fin n), ν = μ ∘ π then slaterBetheA n h.choose * (L : ℂ) ^ n
      else 0 := by
  classical
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [← sum_mul_conj_slaterWeightSum_eq μ ν, sum_mul_conj_slaterWeightSum_roots hL μ ν hμL hνL]
  split_ifs with hperm
  · let π := hperm.choose
    have hπ : ν = μ ∘ π := hperm.choose_spec
    have hperm_eq : ∀ σ ρ : Equiv.Perm (Fin n),
        (∏ a : Fin n, if μ (σ a) = ν (ρ a) then (L : ℂ) else 0) =
          if ρ = π⁻¹ * σ then (L : ℂ) ^ n else 0 := fun σ ρ ↦ by
      split_ifs with hsr
      · subst hsr
        refine (Finset.prod_congr rfl fun a _ ↦ ?_).trans
          (by rw [Finset.prod_const, Finset.card_fin])
        have ha : ν ((π⁻¹ * σ) a) = μ (σ a) := by
          rw [hπ]; simp [Function.comp_apply, Equiv.Perm.mul_apply]
        rw [ha, ite_eq_left rfl]
      · have hne : ∃ a : Fin n, μ (σ a) ≠ ν (ρ a) := by
          by_contra hall; push Not at hall
          apply hsr; refine Equiv.ext fun a ↦ ?_
          have h1 : μ (σ a) = μ (π (ρ a)) := by
            have := congrFun hπ (ρ a); simpa [Function.comp_apply] using (hall a).trans this
          have h2 := hμ_inj h1
          rw [Equiv.Perm.mul_apply, eq_comm, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
          exact h2
        obtain ⟨a, ha⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)
    have hsingle : ∀ σ : Equiv.Perm (Fin n), (∑ ρ : Equiv.Perm (Fin n),
        slaterBetheA n σ * slaterBetheA n ρ *
          ∏ a : Fin n, if μ (σ a) = ν (ρ a) then (L : ℂ) else 0) =
        slaterBetheA n π * (L : ℂ) ^ n := fun σ ↦ by
      simp_rw [hperm_eq]; rw [Finset.sum_eq_single (π⁻¹ * σ)]
      · rw [ite_eq_left rfl]
        have hs : slaterBetheA n σ * slaterBetheA n (π⁻¹ * σ) = slaterBetheA n π := by
          rw [slaterBetheA_def, slaterBetheA_def, slaterBetheA_def, map_mul, Equiv.Perm.sign_inv]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
            rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ' | hπ' <;>
            simp [hσ, hπ']
        rw [hs]
      · intro ρ _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun σ _ ↦ hsingle σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · rw [mul_zero]
    have hex : ∃ x : Fin n, μ x ∉ Set.range ν := by
      by_contra h; push Not at h
      choose g hg using h
      have hg_inj : Function.Injective g := fun a b hab ↦
        hμ_inj ((hg a).symm.trans ((congrArg ν hab).trans (hg b)))
      let π' : Equiv.Perm (Fin n) := Equiv.ofBijective g (hg_inj.bijective_of_finite)
      refine hperm ⟨π'⁻¹, funext fun a ↦ ?_⟩
      change ν a = μ (π'⁻¹ a)
      have hp : ν (π' (π'⁻¹ a)) = μ (π'⁻¹ a) := hg (π'⁻¹ a)
      simpa using hp
    obtain ⟨x, hx⟩ := hex
    refine Finset.sum_eq_zero fun σ _ ↦
      Finset.sum_eq_zero fun ρ _ ↦ mul_eq_zero_of_right _ ?_
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm x)) ?_
    rw [Equiv.apply_symm_apply]
    exact ite_eq_right fun heq ↦ hx ⟨ρ (σ.symm x), heq.symm⟩

/-- Orthogonality of `freeBetheWeight` for root-of-unity tuples with `μ` injective and distinct
sets of rapidities. -/
theorem sum_mul_conj_freeBetheWeight_eq_zero_of_ne_range {L n : ℕ} (hL : 0 < L)
    (μ ν : Fin n → ℂ) (hμL : ∀ a, (μ a) ^ L = 1) (hνL : ∀ a, (ν a) ^ L = 1)
    (hμ_inj : Function.Injective μ) (hne : Set.range μ ≠ Set.range ν) :
    ∑ I : SiteConfig L n, star (freeBetheWeight μ I) * freeBetheWeight ν I = 0 := by
  rw [inner_freeBetheWeight_eq hL μ ν hμL hνL hμ_inj]
  have hno : ¬ ∃ π : Equiv.Perm (Fin n), ν = μ ∘ π := fun ⟨π, hπ⟩ ↦ hne (by
    rw [hπ, π.surjective.range_comp])
  simp only [hno, ↓reduceDIte]

/-- Exact Appendix B squared norm sum $\sum_I |w_I(\mu)|^2 = L^n$ (line 615). -/
theorem sum_normSq_freeBetheWeight_eq {L n : ℕ} (hL : 0 < L) (μ : Fin n → ℂ)
    (hμL : ∀ a, (μ a) ^ L = 1) (hμ_inj : Function.Injective μ) :
    ∑ I : SiteConfig L n, ‖freeBetheWeight μ I‖ ^ 2 = (L : ℝ) ^ n := by
  have h1 := inner_freeBetheWeight_eq hL μ μ hμL hμL hμ_inj
  have hex : ∃ π : Equiv.Perm (Fin n), μ = μ ∘ π := ⟨1, rfl⟩
  simp only [hex, ↓reduceDIte] at h1
  have hpi : hex.choose = 1 := Equiv.ext fun a ↦ hμ_inj ((congrFun hex.choose_spec a).symm)
  rw [hpi, show slaterBetheA n 1 = 1 by simp [slaterBetheA_def], one_mul] at h1
  have hnorm_sum : (∑ I : SiteConfig L n, ((‖freeBetheWeight μ I‖ ^ 2 : ℝ) : ℂ)) =
      ((L : ℝ) ^ n : ℂ) := by
    calc _ = ∑ I : SiteConfig L n, star (freeBetheWeight μ I) * freeBetheWeight μ I := by
          refine Finset.sum_congr rfl fun I _ ↦ ?_
          rw [mul_comm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
      _ = (L : ℂ) ^ n := h1
      _ = _ := by push_cast; rfl
  exact Complex.ofReal_inj.mp (by push_cast at hnorm_sum ⊢; exact hnorm_sum)

/-- Exact squared norm of the free-fermion Bethe scar state `scarState colors (freeBetheWeight μ)`
(`(L - n)! * L^n`). -/
theorem normSq_scarState_freeBetheWeight {L N n : ℕ} (hL : 0 < L)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (μ : Fin n → ℂ)
    (hμL : ∀ a, (μ a) ^ L = 1) (hμ_inj : Function.Injective μ) :
    ‖scarState colors (freeBetheWeight μ)‖ ^ 2 = ((L - n).factorial : ℝ) * (L : ℝ) ^ n := by
  rw [normSq_scarState, sum_normSq_freeBetheWeight_eq hL μ hμL hμ_inj]

/-- Vandermonde / Slater determinant matrix $M_{a,b} = \mu_a^b$ for $n = L$ (line 617). -/
def slaterMatrix {L : ℕ} (μ : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun a b : Fin L ↦ (μ a) ^ (b : ℕ)

/-- Unfolded entry formula for `slaterMatrix`. -/
theorem slaterMatrix_def {L : ℕ} (μ : Fin L → ℂ) (a b : Fin L) :
    slaterMatrix μ a b = (μ a) ^ (b : ℕ) := by rfl

/-- The unique strictly monotone map `Fin L → Fin L` is the identity. -/
theorem siteConfig_full_apply {L : ℕ} (I : SiteConfig L L) (a : Fin L) : I a = a := by
  have hge : ∀ k : ℕ, (hk : k < L) → k ≤ (I ⟨k, hk⟩ : ℕ) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.lt_of_succ_lt hk)
      have hlt := I.strictMono (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin L) < ⟨k + 1, hk⟩ from
        Fin.lt_def.mpr (Nat.lt_succ_self k))
      change (I ⟨k, Nat.lt_of_succ_lt hk⟩ : ℕ) < (I ⟨k + 1, hk⟩ : ℕ) at hlt
      omega
  have hle : ∀ t : ℕ, (ht : t < L) → (I ⟨L - 1 - t, by omega⟩ : ℕ) ≤ L - 1 - t := by
    intro t
    induction t with
    | zero => intro ht; have := (I ⟨L - 1 - 0, by omega⟩).2; omega
    | succ t ih =>
      intro ht
      have iht := ih (Nat.lt_of_succ_lt ht)
      have hlt := I.strictMono (show (⟨L - 1 - (t + 1), by omega⟩ : Fin L) <
        ⟨L - 1 - t, by omega⟩ from Fin.lt_def.mpr (by dsimp; omega))
      change (I ⟨L - 1 - (t + 1), by omega⟩ : ℕ) < (I ⟨L - 1 - t, by omega⟩ : ℕ) at hlt
      omega
  have h1 := hge a.1 a.2
  have ha1 : (⟨a.1, a.2⟩ : Fin L) = a := Fin.eta a a.2
  rw [ha1] at h1
  have h2 := hle (L - 1 - a.1) (by omega)
  have ha2 : (⟨L - 1 - (L - 1 - a.1), by omega⟩ : Fin L) = a := Fin.ext (by dsimp; omega)
  rw [ha2] at h2
  exact Fin.ext (by omega)

/-- For $n = L$, `freeBetheWeight μ I` equals the Slater determinant `(slaterMatrix μ).det`
(line 617). -/
theorem freeBetheWeight_eq_slaterMatrix_det {L : ℕ} (μ : Fin L → ℂ) (I : SiteConfig L L) :
    freeBetheWeight μ I = (slaterMatrix μ).det := by
  rw [freeBetheWeight_def, betheScarWeight_def, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [slaterBetheA_def, slaterMatrix_def, siteConfig_full_apply]

/-- Orthogonality of Slater rows: $M M^\dagger = L \cdot \mathbf{1}$ (line 617). -/
theorem slaterMatrix_mul_conjTranspose {L : ℕ} (hL : 0 < L) (μ : Fin L → ℂ)
    (hμL : ∀ a, (μ a) ^ L = 1) (hμ_inj : Function.Injective μ) :
    slaterMatrix μ * (slaterMatrix μ)ᴴ = (L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, slaterMatrix_def, star_pow, smul_eq_mul]
  have hsum : (∑ x : Fin L, (μ a) ^ (x : ℕ) * star (μ b) ^ (x : ℕ)) =
      ∑ x : Fin L, (μ a * star (μ b)) ^ (x : ℕ) :=
    Finset.sum_congr rfl fun x _ ↦ (mul_pow _ _ _).symm
  have hstar : star (μ b) = (μ b)⁻¹ := star_eq_inv_of_pow_eq_one hL (hμL b)
  have hpow : (μ a * star (μ b)) ^ L = 1 := by
    rw [hstar, mul_pow, inv_pow, hμL a, hμL b, inv_one, one_mul]
  rw [hsum, rootsOfUnitySumEq hpow]
  have hb0 : μ b ≠ 0 := by
    intro hz; have hb := hμL b; rw [hz, zero_pow (Nat.ne_of_gt hL)] at hb; norm_num at hb
  have hiff : μ a * star (μ b) = 1 ↔ a = b := by
    rw [hstar, mul_inv_eq_one₀ hb0]; exact hμ_inj.eq_iff
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rw [mul_zero]

/-- Appendix B $n = L$ Slater-determinant check (line 617):
$|w_I(\mu)|^2 = |\det M|^2 = \det(M M^\dagger) = L^L$. -/
theorem normSq_freeBetheWeight_full {L : ℕ} (hL : 0 < L) (μ : Fin L → ℂ)
    (hμL : ∀ a, (μ a) ^ L = 1) (hμ_inj : Function.Injective μ) (I : SiteConfig L L) :
    ‖freeBetheWeight μ I‖ ^ 2 = (L : ℝ) ^ L := by
  rw [freeBetheWeight_eq_slaterMatrix_det]
  have hdet_mul : (slaterMatrix μ).det * star (slaterMatrix μ).det = (L : ℂ) ^ L := by
    calc (slaterMatrix μ).det * star (slaterMatrix μ).det
        = (slaterMatrix μ).det * ((slaterMatrix μ)ᴴ).det := by rw [Matrix.det_conjTranspose]
      _ = (slaterMatrix μ * (slaterMatrix μ)ᴴ).det := (Matrix.det_mul _ _).symm
      _ = ((L : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).det := by
          rw [slaterMatrix_mul_conjTranspose hL μ hμL hμ_inj]
      _ = (L : ℂ) ^ L := by
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hc : ((‖(slaterMatrix μ).det‖ ^ 2 : ℝ) : ℂ) = (((L : ℝ) ^ L : ℝ) : ℂ) := by
    calc ((‖(slaterMatrix μ).det‖ ^ 2 : ℝ) : ℂ)
        = (Complex.normSq (slaterMatrix μ).det : ℝ) := by rw [Complex.normSq_eq_norm_sq]
      _ = (slaterMatrix μ).det * star (slaterMatrix μ).det := by
          rw [← Complex.mul_conj]; rfl
      _ = (L : ℂ) ^ L := hdet_mul
      _ = (((L : ℝ) ^ L : ℝ) : ℂ) := by push_cast; rfl
  exact Complex.ofReal_inj.mp hc

end Papers.arxiv_2205_03425

end
