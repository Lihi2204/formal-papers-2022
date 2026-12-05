module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Aramini, Nicolò Brizio, Stefano
   Negro, Roberto Tateo, "Deforming the ODE/IM correspondence with
   $\mathrm{T}\bar{\mathrm{T}}$", arXiv:2212.13957 (v1), https://arxiv.org/abs/2212.13957, DOI:
   https://doi.org/10.1007/JHEP03(2023)084. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13957.QuantumSineGordon
public import Papers.arxiv_2212_13957.TTBarCoordinates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Burgers' Equation and the Deformed ODE/IM Correspondence

Formalization of Section 4.2 (`\eqref{eqCC}`–`\eqref{eq:proff}`, Eqs. (4.26)–(4.33)) of
Aramini–Brizio–Negro–Tateo (`arXiv:2212.13957v1`) under standard Lean axioms:

* Momentum invariance `R * P = R₀ * P₀` (`\eqref{sinh:first}`), Lorentz boost and invariance of
  `E² - P²`, characteristic velocity `∂_τ R = -E` (`\eqref{constraint}`), and the classical
  inviscid Burgers' PDE (`\eqref{eq:class_Burg}`) including the quantized case `P(R) = 2 π p / R`.
* Explicit characteristic tuple `(ttbCharRadius, ttbCharRapidity, ttbCharEnergy, ttbCharMomentum)`
  and uniqueness on the sub-Hagedorn domain `|τ * P₀| < R₀ - τ * E₀`.
* Quantum NLIE characteristic bridges (`quantum_nlie_satisfies_ttb_characteristic`,
  `quantum_deformed_nlie_satisfies_ttb_characteristic`) on general contours `(C₁, C₂)`.
* Seed-level (`deformed_ode_im_correspondence_seed`, `deformed_ode_im_correspondence_at_seed`) and
  end-to-end (`deformed_ode_im_correspondence`) deformed ODE/IM correspondence (`\eqref{eq:proff}`).
* Nambu–Goto deformed CFT spectrum (`cft_nambu_goto_spectrum_eq`), CFT witness
  (`cft_ode_im_nonvacuous_witness`), and full joint quantum-classical witness
  (`deformed_ode_im_joint_nonvacuous_witness`).

## Formalization Notes
None.
-/

public section

open Complex Filter Matrix MeasureTheory Set intervalIntegral
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2212_13957

/-! ### Section 4.2: Momentum invariance, Burgers' equation, and deformed ODE/IM -/

section BurgersAndCorrespondence

/-- Hyperbolic rapidity identities `sinh θ₀ = τ P / R₀ = τ P₀ / R` and volume-momentum conservation
`R * P = R₀ * P₀` from the forward and inverse circumference systems. -/
theorem ttb_sinh_rapidity_and_volume_momentum {R τ E P R₀ θ₀ E₀ P₀ : ℝ}
    (h15_minus : R₀ * Real.exp (-θ₀) = R + τ * (E - P))
    (h15_plus : R₀ * Real.exp θ₀ = R + τ * (E + P))
    (h22_plus : R * Real.exp θ₀ = R₀ - τ * (E₀ - P₀))
    (h22_minus : R * Real.exp (-θ₀) = R₀ - τ * (E₀ + P₀)) :
    (R₀ ≠ 0 → Real.sinh θ₀ = τ * P / R₀) ∧
      (R ≠ 0 → Real.sinh θ₀ = τ * P₀ / R) ∧ (τ ≠ 0 → R * P = R₀ * P₀) := by
  have hs1 := (ttb_forward_radius_sq_and_hyperbolic h15_minus h15_plus).2.2
  have hs2 := (ttb_inverse_radius_sq_and_hyperbolic h22_plus h22_minus).2.2
  refine ⟨fun hR₀ ↦ (eq_div_iff hR₀).mpr (by linarith),
    fun hR ↦ (eq_div_iff hR).mpr (by linarith), fun hτ ↦ ?_⟩
  have hmul : τ * (R * P - R₀ * P₀) = 0 := by linear_combination -R * hs1 + R₀ * hs2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hτ)

/-- Light-cone boost relations `e^{± θ₀} (E ∓ P) = E₀ ∓ P₀`, Lorentz boost of `(E, P)`, and
invariance of `E² - P²` for `τ ≠ 0`. -/
theorem ttb_lightcone_boost_and_lorentz_sq {R τ E P R₀ θ₀ E₀ P₀ : ℝ} (hτ : τ ≠ 0)
    (h15_minus : R₀ * Real.exp (-θ₀) = R + τ * (E - P))
    (h15_plus : R₀ * Real.exp θ₀ = R + τ * (E + P))
    (h22_plus : R * Real.exp θ₀ = R₀ - τ * (E₀ - P₀))
    (h22_minus : R * Real.exp (-θ₀) = R₀ - τ * (E₀ + P₀)) :
    Real.exp θ₀ * (E - P) = E₀ - P₀ ∧ Real.exp (-θ₀) * (E + P) = E₀ + P₀ ∧
      E = Real.cosh θ₀ * E₀ + Real.sinh θ₀ * P₀ ∧
      P = Real.sinh θ₀ * E₀ + Real.cosh θ₀ * P₀ ∧ E ^ 2 - P ^ 2 = E₀ ^ 2 - P₀ ^ 2 := by
  have hexp1 : Real.exp (-θ₀) * Real.exp θ₀ = 1 := by simp [Real.exp_neg]
  have hlc1 : Real.exp θ₀ * (E - P) = E₀ - P₀ := sub_eq_zero.mp
    ((mul_eq_zero.mp (show τ * (Real.exp θ₀ * (E - P) - (E₀ - P₀)) = 0 by
      linear_combination R₀ * hexp1 - Real.exp θ₀ * h15_minus - h22_plus)).resolve_left hτ)
  have hlc2 : Real.exp (-θ₀) * (E + P) = E₀ + P₀ := sub_eq_zero.mp
    ((mul_eq_zero.mp (show τ * (Real.exp (-θ₀) * (E + P) - (E₀ + P₀)) = 0 by
      linear_combination R₀ * hexp1 - Real.exp (-θ₀) * h15_plus - h22_minus)).resolve_left hτ)
  have hEmP : E - P = Real.exp (-θ₀) * (E₀ - P₀) := by
    linear_combination Real.exp (-θ₀) * hlc1 - (E - P) * hexp1
  have hEpP : E + P = Real.exp θ₀ * (E₀ + P₀) := by
    linear_combination Real.exp θ₀ * hlc2 - (E + P) * hexp1
  have hE : E = Real.cosh θ₀ * E₀ + Real.sinh θ₀ * P₀ := by
    rw [Real.cosh_eq, Real.sinh_eq]; linear_combination (hEpP + hEmP) / 2
  have hP : P = Real.sinh θ₀ * E₀ + Real.cosh θ₀ * P₀ := by
    rw [Real.cosh_eq, Real.sinh_eq]; linear_combination (hEpP - hEmP) / 2
  exact ⟨hlc1, hlc2, hE, hP, by rw [hE, hP]; exact lorentz_invariant_sq_sub θ₀ E₀ P₀⟩

/-- For quantized undeformed momentum `P₀ = 2 π p / R₀`, conservation of `R * P = R₀ * P₀` forces
`P = 2 π p / R`, strictly independent of the deformation parameter `τ`. -/
theorem quantized_momentum_tau_independent {R R₀ P P₀ : ℝ} (p : ℤ)
    (hR : R ≠ 0) (hR₀ : R₀ ≠ 0) (hP₀ : P₀ = 2 * Real.pi * (p : ℝ) / R₀) (hinv : R * P = R₀ * P₀) :
    P = 2 * Real.pi * (p : ℝ) / R := by
  have hRP₀ : R₀ * P₀ = 2 * Real.pi * (p : ℝ) := by rw [hP₀]; field_simp [hR₀]
  exact (eq_div_iff hR).mpr (by linarith)

/-- Along any fixed-`R₀` characteristic satisfying the forward and inverse circumference systems,
`R` and `θ₀` are automatically differentiable with `∂_τ R = -E` and `∂_τ θ₀ = P / R`, and any
`ℝ`-differentiable energy profile `E_fn` satisfies the classical inviscid Burgers' PDE
`∂_τ E = E * ∂_R E + P² / R` (valid for all `τ`, including `τ = 0` and `E = 0`). -/
theorem ttb_characteristic_deriv_and_burgers {R₀ τ : ℝ} {R θ₀ : ℝ → ℝ} {E_fn P_fn : ℝ → ℝ → ℝ}
    (hR_pos : ∀ᶠ s in 𝓝 τ, 0 < R s)
    (h15_minus : ∀ᶠ s in 𝓝 τ, R₀ * Real.exp (-θ₀ s) = R s + s * (E_fn (R s) s - P_fn (R s) s))
    (h15_plus : ∀ᶠ s in 𝓝 τ, R₀ * Real.exp (θ₀ s) = R s + s * (E_fn (R s) s + P_fn (R s) s))
    (h22_plus : ∀ᶠ s in 𝓝 τ, R s * Real.exp (θ₀ s) = R₀ - s * (E_fn R₀ 0 - P_fn R₀ 0))
    (h22_minus : ∀ᶠ s in 𝓝 τ, R s * Real.exp (-θ₀ s) = R₀ - s * (E_fn R₀ 0 + P_fn R₀ 0))
    (hE_diff : DifferentiableAt ℝ (Function.uncurry E_fn) (R τ, τ)) :
    let E₀ := E_fn R₀ 0; let P₀ := P_fn R₀ 0
    R τ ^ 2 = (R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2 ∧
      HasDerivAt R (-E_fn (R τ) τ) τ ∧ deriv R τ = -E_fn (R τ) τ ∧
      HasDerivAt θ₀ (P_fn (R τ) τ / R τ) τ ∧ deriv θ₀ τ = P_fn (R τ) τ / R τ ∧
      deriv (fun s ↦ E_fn (R τ) s) τ =
        E_fn (R τ) τ * deriv (fun r ↦ E_fn r τ) (R τ) + (P_fn (R τ) τ) ^ 2 / R τ := by
  intro E₀ P₀
  have hboost : ∀ᶠ s in 𝓝 τ, R s ^ 2 = (R₀ - s * E₀) ^ 2 - s ^ 2 * P₀ ^ 2 ∧
      R s * Real.cosh (θ₀ s) = R₀ - s * E₀ ∧ R s * Real.sinh (θ₀ s) = s * P₀ ∧
      E_fn (R s) s = Real.cosh (θ₀ s) * E₀ + Real.sinh (θ₀ s) * P₀ ∧
      P_fn (R s) s = Real.sinh (θ₀ s) * E₀ + Real.cosh (θ₀ s) * P₀ := by
    filter_upwards [hR_pos, h15_minus, h15_plus, h22_plus, h22_minus] with s hs h15m h15p h22p h22m
    obtain ⟨hsq, hc, hsh⟩ := ttb_inverse_radius_sq_and_hyperbolic h22p h22m
    refine ⟨hsq, hc, hsh, ?_⟩
    by_cases hs0 : s = 0
    · subst hs0; simp only [zero_mul, sub_zero] at h22p h22m
      have hθ0 : θ₀ 0 = 0 := by
        linarith [Real.exp_injective (mul_left_cancel₀ hs.ne' (h22p.trans h22m.symm))]
      rw [hθ0, Real.exp_zero, mul_one] at h22p; simp [hθ0, h22p, E₀, P₀]
    · obtain ⟨_, _, hE_s, hP_s, _⟩ := ttb_lightcone_boost_and_lorentz_sq hs0 h15m h15p h22p h22m
      exact ⟨hE_s, hP_s⟩
  obtain ⟨hsq_τ, hc_τ, hs_τ, hE_τ, hP_τ⟩ := hboost.self_of_nhds
  have hRτ_pos : 0 < R τ := hR_pos.self_of_nhds
  have hquad_d : HasDerivAt (fun s : ℝ ↦ (R₀ - s * E₀) ^ 2 - s ^ 2 * P₀ ^ 2)
      (2 * (R₀ - τ * E₀) * (-E₀) - 2 * τ * P₀ ^ 2) τ :=
    ((((hasDerivAt_const τ R₀).fun_sub ((hasDerivAt_id' τ).mul_const E₀)).fun_pow 2).fun_sub
      (((hasDerivAt_id' τ).fun_pow 2).mul_const (P₀ ^ 2))).congr_deriv (by ring)
  have hRsq_ne : (R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2 ≠ 0 := hsq_τ ▸ (sq_pos_of_pos hRτ_pos).ne'
  have hR_d : HasDerivAt R (-E_fn (R τ) τ) τ := by
    refine ((hquad_d.sqrt hRsq_ne).congr_of_eventuallyEq ((hR_pos.and hboost).mono
      fun s ⟨hs, hb⟩ ↦ by dsimp only; rw [← hb.1, Real.sqrt_sq hs.le])).congr_deriv ?_
    rw [← hsq_τ, Real.sqrt_sq hRτ_pos.le, div_eq_iff (mul_ne_zero two_ne_zero hRτ_pos.ne'), hE_τ]
    linear_combination 2 * E₀ * hc_τ + 2 * P₀ * hs_τ
  have hθ_d : HasDerivAt θ₀ (P_fn (R τ) τ / R τ) τ := by
    have hd1 := ((hasDerivAt_const τ R₀).fun_sub ((hasDerivAt_id' τ).mul_const (E₀ - P₀))).log
      (by rw [← h22_plus.self_of_nhds]; positivity)
    have hd2 := ((hasDerivAt_const τ R₀).fun_sub ((hasDerivAt_id' τ).mul_const (E₀ + P₀))).log
      (by rw [← h22_minus.self_of_nhds]; positivity)
    refine (((hd1.fun_sub hd2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hR_pos, h22_plus, h22_minus] with s hs h22p h22m
      rw [← Real.log_div (by rw [← h22p]; positivity) (by rw [← h22m]; positivity), ← h22p,
        ← h22m, mul_div_mul_left _ _ hs.ne', ← Real.exp_sub, Real.log_exp]; ring
    · rw [← h22_plus.self_of_nhds, ← h22_minus.self_of_nhds, hP_τ, Real.sinh_eq, Real.cosh_eq,
        Real.exp_neg]; field_simp [hRτ_pos.ne', (Real.exp_pos (θ₀ τ)).ne']; ring
  have hE_along : HasDerivAt (fun s ↦ E_fn (R s) s) ((P_fn (R τ) τ) ^ 2 / R τ) τ :=
    ((((hθ_d.cosh).mul_const E₀).fun_add ((hθ_d.sinh).mul_const P₀)).congr_of_eventuallyEq
      (hboost.mono fun _ h ↦ h.2.2.2.1)).congr_deriv (by rw [hP_τ]; ring)
  set L := fderiv ℝ (Function.uncurry E_fn) (R τ, τ); have hF := hE_diff.hasFDerivAt
  have hd_R : HasDerivAt (fun r ↦ E_fn r τ) (L (1, 0)) (R τ) := by
    simpa [Function.comp_def] using
      hF.comp_hasDerivAt_of_eq (R τ) ((hasDerivAt_id (R τ)).prodMk (hasDerivAt_const _ τ)) rfl
  have hd_τ : HasDerivAt (fun s ↦ E_fn (R τ) s) (L (0, 1)) τ := by
    simpa [Function.comp_def] using
      hF.comp_hasDerivAt_of_eq τ ((hasDerivAt_const τ (R τ)).prodMk (hasDerivAt_id τ)) rfl
  have hd_comp : HasDerivAt (fun s ↦ E_fn (R s) s) (L (-E_fn (R τ) τ, 1)) τ := by
    simpa [Function.comp_def] using hF.comp_hasDerivAt_of_eq τ (hR_d.prodMk (hasDerivAt_id τ)) rfl
  have huniq : L (-E_fn (R τ) τ, 1) = (P_fn (R τ) τ) ^ 2 / R τ := hd_comp.unique hE_along
  rw [show (-E_fn (R τ) τ, (1 : ℝ)) = (-E_fn (R τ) τ) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))
      from by ext <;> simp, L.map_add, L.map_smul, smul_eq_mul] at huniq
  exact ⟨hsq_τ, hR_d, hR_d.deriv, hθ_d, hθ_d.deriv, by rw [hd_τ.deriv, hd_R.deriv]; linarith⟩

/-- Classical inviscid Burgers' equation specialized to `τ`-independent quantized momentum
`P(R) = 2 π p / R`. -/
theorem classical_burgers_equation_quantized {R₀ τ : ℝ} (p : ℤ) {R θ₀ : ℝ → ℝ}
    {E_fn : ℝ → ℝ → ℝ} (hR_pos : ∀ᶠ s in 𝓝 τ, 0 < R s)
    (h15_minus : ∀ᶠ s in 𝓝 τ,
      R₀ * Real.exp (-θ₀ s) = R s + s * (E_fn (R s) s - 2 * Real.pi * (p : ℝ) / R s))
    (h15_plus : ∀ᶠ s in 𝓝 τ,
      R₀ * Real.exp (θ₀ s) = R s + s * (E_fn (R s) s + 2 * Real.pi * (p : ℝ) / R s))
    (h22_plus : ∀ᶠ s in 𝓝 τ,
      R s * Real.exp (θ₀ s) = R₀ - s * (E_fn R₀ 0 - 2 * Real.pi * (p : ℝ) / R₀))
    (h22_minus : ∀ᶠ s in 𝓝 τ,
      R s * Real.exp (-θ₀ s) = R₀ - s * (E_fn R₀ 0 + 2 * Real.pi * (p : ℝ) / R₀))
    (hE_diff : DifferentiableAt ℝ (Function.uncurry E_fn) (R τ, τ)) :
    deriv (fun s ↦ E_fn (R τ) s) τ = E_fn (R τ) τ * deriv (fun r ↦ E_fn r τ) (R τ) +
      (2 * Real.pi * (p : ℝ) / R τ) ^ 2 / R τ :=
  (ttb_characteristic_deriv_and_burgers (P_fn := fun r _ ↦ 2 * Real.pi * (p : ℝ) / r)
    hR_pos h15_minus h15_plus h22_plus h22_minus hE_diff).2.2.2.2.2

/-- Characteristic deformed circumference `R(R₀, τ) = √((R₀ - τ E₀)² - τ² P₀²)`. -/
noncomputable def ttbCharRadius (τ R₀ E₀ P₀ : ℝ) : ℝ :=
  Real.sqrt ((R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2)
/-- Characteristic rapidity `θ₀(R₀, τ) = artanh(τ P₀ / (R₀ - τ E₀))`. -/
noncomputable def ttbCharRapidity (τ R₀ E₀ P₀ : ℝ) : ℝ := Real.artanh (τ * P₀ / (R₀ - τ * E₀))
/-- Characteristic deformed energy `E(R₀, τ) = (R₀ E₀ - τ (E₀² - P₀²)) / R(R₀, τ)`. -/
noncomputable def ttbCharEnergy (τ R₀ E₀ P₀ : ℝ) : ℝ :=
  (R₀ * E₀ - τ * (E₀ ^ 2 - P₀ ^ 2)) / ttbCharRadius τ R₀ E₀ P₀
/-- Characteristic deformed momentum `P(R₀, τ) = R₀ P₀ / R(R₀, τ)`. -/
noncomputable def ttbCharMomentum (τ R₀ E₀ P₀ : ℝ) : ℝ := R₀ * P₀ / ttbCharRadius τ R₀ E₀ P₀
lemma ttbCharRadius_def :
    ttbCharRadius = fun τ R₀ E₀ P₀ ↦ Real.sqrt ((R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2) := by rfl
lemma ttbCharRapidity_def :
    ttbCharRapidity = fun τ R₀ E₀ P₀ ↦ Real.artanh (τ * P₀ / (R₀ - τ * E₀)) := by rfl
lemma ttbCharEnergy_def : ttbCharEnergy = fun τ R₀ E₀ P₀ ↦
    (R₀ * E₀ - τ * (E₀ ^ 2 - P₀ ^ 2)) / ttbCharRadius τ R₀ E₀ P₀ := by rfl
lemma ttbCharMomentum_def :
    ttbCharMomentum = fun τ R₀ E₀ P₀ ↦ R₀ * P₀ / ttbCharRadius τ R₀ E₀ P₀ := by rfl
@[simp] lemma ttbCharRadius_apply (τ R₀ E₀ P₀ : ℝ) :
    ttbCharRadius τ R₀ E₀ P₀ = Real.sqrt ((R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2) := by rfl
@[simp] lemma ttbCharRapidity_apply (τ R₀ E₀ P₀ : ℝ) :
    ttbCharRapidity τ R₀ E₀ P₀ = Real.artanh (τ * P₀ / (R₀ - τ * E₀)) := by rfl
@[simp] lemma ttbCharEnergy_apply (τ R₀ E₀ P₀ : ℝ) : ttbCharEnergy τ R₀ E₀ P₀ =
    (R₀ * E₀ - τ * (E₀ ^ 2 - P₀ ^ 2)) / ttbCharRadius τ R₀ E₀ P₀ := by rfl
@[simp] lemma ttbCharMomentum_apply (τ R₀ E₀ P₀ : ℝ) :
    ttbCharMomentum τ R₀ E₀ P₀ = R₀ * P₀ / ttbCharRadius τ R₀ E₀ P₀ := by rfl

/-- In the sub-Hagedorn domain `|τ * P₀| < R₀ - τ * E₀`, the explicit characteristic tuple
`(ttbCharRadius, ttbCharRapidity, ttbCharEnergy, ttbCharMomentum)` satisfies both the forward and
inverse circumference systems as well as the Lorentz boost formulas. -/
theorem ttbChar_satisfies_system {τ R₀ E₀ P₀ : ℝ} (hdom : |τ * P₀| < R₀ - τ * E₀) :
    let R := ttbCharRadius τ R₀ E₀ P₀; let θ₀ := ttbCharRapidity τ R₀ E₀ P₀
    let E := ttbCharEnergy τ R₀ E₀ P₀; let P := ttbCharMomentum τ R₀ E₀ P₀
    0 < R ∧ R₀ * Real.exp (-θ₀) = R + τ * (E - P) ∧ R₀ * Real.exp θ₀ = R + τ * (E + P) ∧
      R * Real.exp θ₀ = R₀ - τ * (E₀ - P₀) ∧ R * Real.exp (-θ₀) = R₀ - τ * (E₀ + P₀) ∧
      E = Real.cosh θ₀ * E₀ + Real.sinh θ₀ * P₀ ∧ P = Real.sinh θ₀ * E₀ + Real.cosh θ₀ * P₀ := by
  intro R θ₀ E P
  have hden_pos : 0 < R₀ - τ * E₀ := lt_of_le_of_lt (abs_nonneg _) hdom
  have hsq_pos : 0 < (R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2 := by
    nlinarith [abs_lt.mp hdom, sq_abs (τ * P₀)]
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hsq_pos
  have hR_sq : R ^ 2 = (R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2 := Real.sq_sqrt hsq_pos.le
  have hx_mem : τ * P₀ / (R₀ - τ * E₀) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]; exact hdom
  have h1m : Real.sqrt (1 - (τ * P₀ / (R₀ - τ * E₀)) ^ 2) = R / (R₀ - τ * E₀) := by
    rw [show 1 - (τ * P₀ / (R₀ - τ * E₀)) ^ 2 = ((R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2) /
        (R₀ - τ * E₀) ^ 2 by field_simp [hden_pos.ne'],
      Real.sqrt_div hsq_pos.le, Real.sqrt_sq hden_pos.le, ← ttbCharRadius_apply]
  have hcosh : Real.cosh θ₀ = (R₀ - τ * E₀) / R := by
    simp only [θ₀, ttbCharRapidity_apply, Real.cosh_artanh hx_mem, h1m]
    field_simp [hden_pos.ne', hR_pos.ne']
  have hsinh : Real.sinh θ₀ = τ * P₀ / R := by
    simp only [θ₀, ttbCharRapidity_apply, Real.sinh_artanh hx_mem, h1m]
    field_simp [hden_pos.ne', hR_pos.ne']
  have hexp_p : Real.exp θ₀ = (R₀ - τ * (E₀ - P₀)) / R := by
    rw [← Real.cosh_add_sinh, hcosh, hsinh]; ring
  have hexp_m : Real.exp (-θ₀) = (R₀ - τ * (E₀ + P₀)) / R := by
    rw [← Real.cosh_sub_sinh, hcosh, hsinh]; ring
  have hER : E = (R₀ * E₀ - τ * (E₀ ^ 2 - P₀ ^ 2)) / R := ttbCharEnergy_apply τ R₀ E₀ P₀
  have hPR : P = R₀ * P₀ / R := ttbCharMomentum_apply τ R₀ E₀ P₀
  refine ⟨hR_pos,
    by rw [hexp_m, hER, hPR]; field_simp [hR_pos.ne']; linear_combination -hR_sq,
    by rw [hexp_p, hER, hPR]; field_simp [hR_pos.ne']; linear_combination -hR_sq,
    by rw [hexp_p]; field_simp [hR_pos.ne'], by rw [hexp_m]; field_simp [hR_pos.ne'],
    by rw [hcosh, hsinh, hER]; field_simp [hR_pos.ne']; ring,
    by rw [hcosh, hsinh, hPR]; field_simp [hR_pos.ne']; ring⟩

/-- Uniqueness of the solution to the TTbar characteristic system at a given seed `(R₀, E₀, P₀)`. -/
theorem eq_ttbChar_of_system {R τ E P R₀ θ₀ E₀ P₀ : ℝ} (hR : 0 < R)
    (h22_plus : R * Real.exp θ₀ = R₀ - τ * (E₀ - P₀))
    (h22_minus : R * Real.exp (-θ₀) = R₀ - τ * (E₀ + P₀))
    (hE : E = Real.cosh θ₀ * E₀ + Real.sinh θ₀ * P₀)
    (hP : P = Real.sinh θ₀ * E₀ + Real.cosh θ₀ * P₀) :
    |τ * P₀| < R₀ - τ * E₀ ∧ R = ttbCharRadius τ R₀ E₀ P₀ ∧
      E = ttbCharEnergy τ R₀ E₀ P₀ ∧ P = ttbCharMomentum τ R₀ E₀ P₀ := by
  obtain ⟨hsq, hc, hs⟩ := ttb_inverse_radius_sq_and_hyperbolic h22_plus h22_minus
  have hp1 : 0 < R₀ - τ * (E₀ - P₀) := by rw [← h22_plus]; positivity
  have hp2 : 0 < R₀ - τ * (E₀ + P₀) := by rw [← h22_minus]; positivity
  have hR_eq : R = ttbCharRadius τ R₀ E₀ P₀ := by
    rw [ttbCharRadius_apply, ← hsq, Real.sqrt_sq hR.le]
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, hR_eq, ?_, ?_⟩
  · rw [ttbCharEnergy_apply, ← hR_eq, eq_div_iff hR.ne', hE]; linear_combination E₀ * hc + P₀ * hs
  · rw [ttbCharMomentum_apply, ← hR_eq, eq_div_iff hR.ne', hP]; linear_combination E₀ * hs + P₀ * hc

/-- Bridge from the quantum NLIE contour-shift boost (`nlieEnergy_momentum_shiftContour`) on
general contours `C₀₁, C₀₂ : ℝ → ℂ` to the TTbar circumference characteristic system. -/
theorem quantum_nlie_satisfies_ttb_characteristic {m R τ E_q P_q E_q0 P_q0 : ℝ}
    {C₀₁ C₀₂ : ℝ → ℂ} {f₀ : ℂ → ℂ} (hR : 0 < R) (hdom : |τ * P_q| < R + τ * E_q)
    (hE0 : nlieEnergy m C₀₁ C₀₂ f₀ = E_q0) (hP0 : nlieMomentum m C₀₁ C₀₂ f₀ = P_q0)
    (hE : nlieEnergy m (fun y ↦ C₀₁ y + (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))
      (fun y ↦ C₀₂ y + (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))
      (fun θ ↦ f₀ (θ - (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))) = E_q)
    (hP : nlieMomentum m (fun y ↦ C₀₁ y + (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))
      (fun y ↦ C₀₂ y + (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))
      (fun θ ↦ f₀ (θ - (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))) = P_q)
    (hS1 : Integrable fun y ↦ deriv C₀₁ y * sinh (C₀₁ y) * log (1 + exp (-f₀ (C₀₁ y))))
    (hC1 : Integrable fun y ↦ deriv C₀₁ y * cosh (C₀₁ y) * log (1 + exp (-f₀ (C₀₁ y))))
    (hS2 : Integrable fun y ↦ deriv C₀₂ y * sinh (C₀₂ y) * log (1 + exp (f₀ (C₀₂ y))))
    (hC2 : Integrable fun y ↦ deriv C₀₂ y * cosh (C₀₂ y) * log (1 + exp (f₀ (C₀₂ y)))) :
    let R₀_q := Real.sqrt ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2)
    let θ₀_q := Real.artanh (τ * P_q / (R + τ * E_q))
    0 < R₀_q ∧ R₀_q * Real.exp (-θ₀_q) = R + τ * (E_q - P_q) ∧
      R₀_q * Real.exp θ₀_q = R + τ * (E_q + P_q) ∧
      R * Real.exp θ₀_q = R₀_q - τ * (E_q0 - P_q0) ∧
      R * Real.exp (-θ₀_q) = R₀_q - τ * (E_q0 + P_q0) ∧
      R = ttbCharRadius τ R₀_q E_q0 P_q0 ∧ E_q = ttbCharEnergy τ R₀_q E_q0 P_q0 ∧
      P_q = ttbCharMomentum τ R₀_q E_q0 P_q0 := by
  intro R₀_q θ₀_q
  have hR₀_pos : 0 < R₀_q := (drivingTerm_ttbShift_real m R 0 τ E_q P_q hdom 0).1
  have hRp_pos : 0 < R + τ * E_q := lt_of_le_of_lt (abs_nonneg _) hdom
  have hx_mem : τ * P_q / (R + τ * E_q) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos hRp_pos, div_lt_one hRp_pos]; exact hdom
  have h1m : Real.sqrt (1 - (τ * P_q / (R + τ * E_q)) ^ 2) = R₀_q / (R + τ * E_q) := by
    rw [show 1 - (τ * P_q / (R + τ * E_q)) ^ 2 = ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2) /
        (R + τ * E_q) ^ 2 by field_simp [hRp_pos.ne'],
      Real.sqrt_div (by nlinarith [abs_lt.mp hdom]), Real.sqrt_sq hRp_pos.le]
  have hC : R₀_q * Real.cosh θ₀_q = R + τ * E_q := by
    simp only [θ₀_q, Real.cosh_artanh hx_mem, h1m]; field_simp [hRp_pos.ne', hR₀_pos.ne']
  have hS : R₀_q * Real.sinh θ₀_q = τ * P_q := by
    simp only [θ₀_q, Real.sinh_artanh hx_mem, h1m]; field_simp [hRp_pos.ne', hR₀_pos.ne']
  have h15m : R₀_q * Real.exp (-θ₀_q) = R + τ * (E_q - P_q) := by
    rw [← Real.cosh_sub_sinh]; linarith
  have h15p : R₀_q * Real.exp θ₀_q = R + τ * (E_q + P_q) := by rw [← Real.cosh_add_sinh]; linarith
  obtain ⟨htrE, htrP⟩ := nlieEnergy_momentum_shiftContour m C₀₁ C₀₂ θ₀_q f₀ hS1 hC1 hS2 hC2
  rw [hE0, hP0] at htrE htrP
  have hE_b : E_q = Real.cosh θ₀_q * E_q0 + Real.sinh θ₀_q * P_q0 :=
    Complex.ofReal_inj.mp (by simpa [← hE] using htrE)
  have hP_b : P_q = Real.sinh θ₀_q * E_q0 + Real.cosh θ₀_q * P_q0 :=
    Complex.ofReal_inj.mp (by simpa [← hP] using htrP)
  have hexp1 : Real.exp (-θ₀_q) * Real.exp θ₀_q = 1 := by simp [Real.exp_neg]
  have h22p : R * Real.exp θ₀_q = R₀_q - τ * (E_q0 - P_q0) := by
    have hlc1 : Real.exp θ₀_q * (E_q - P_q) = E_q0 - P_q0 := by
      rw [hE_b, hP_b, Real.cosh_eq, Real.sinh_eq]; linear_combination (E_q0 - P_q0) * hexp1
    linear_combination R₀_q * hexp1 - Real.exp θ₀_q * h15m - τ * hlc1
  have h22m : R * Real.exp (-θ₀_q) = R₀_q - τ * (E_q0 + P_q0) := by
    have hlc2 : Real.exp (-θ₀_q) * (E_q + P_q) = E_q0 + P_q0 := by
      rw [hE_b, hP_b, Real.cosh_eq, Real.sinh_eq]; linear_combination (E_q0 + P_q0) * hexp1
    linear_combination R₀_q * hexp1 - Real.exp (-θ₀_q) * h15p - τ * hlc2
  obtain ⟨_, hR_c, hE_c, hP_c⟩ := eq_ttbChar_of_system hR h22p h22m hE_b hP_b
  exact ⟨hR₀_pos, h15m, h15p, h22p, h22m, hR_c, hE_c, hP_c⟩

private lemma integrable_shiftContour_of_shifted {C C₀ : ℝ → ℂ} {θ₀ : ℝ} {g : ℂ → ℂ}
    (hC_eq : C = fun y ↦ C₀ y + (θ₀ : ℂ))
    (hC : Integrable fun y ↦ deriv C y * cosh (C y) * g (C y - (θ₀ : ℂ)))
    (hS : Integrable fun y ↦ deriv C y * sinh (C y) * g (C y - (θ₀ : ℂ))) :
    Integrable (fun y ↦ deriv C₀ y * sinh (C₀ y) * g (C₀ y)) ∧
      Integrable (fun y ↦ deriv C₀ y * cosh (C₀ y) * g (C₀ y)) := by
  have hd : ∀ y, deriv C y = deriv C₀ y := fun y ↦ by rw [hC_eq, deriv_add_const]
  have hsub : ∀ y, C₀ y = C y - (θ₀ : ℂ) := fun y ↦ by rw [hC_eq, add_sub_cancel_right]
  refine ⟨((hS.const_mul (cosh (θ₀ : ℂ))).sub (hC.const_mul (sinh (θ₀ : ℂ)))).congr
    (.of_forall fun y ↦ by
      simp only [Pi.sub_apply]; rw [← hd y, hsub y, Complex.sinh_sub]; ring),
    ((hC.const_mul (cosh (θ₀ : ℂ))).sub (hS.const_mul (sinh (θ₀ : ℂ)))).congr
    (.of_forall fun y ↦ by
      simp only [Pi.sub_apply]; rw [← hd y, hsub y, Complex.cosh_sub]; ring)⟩

/-- Full quantum TTbar-deformed NLIE characteristic bridge: reduces any TTbar-deformed NLIE
solution on `(S, C₁, C₂, f)` shifted by `θ₀_q` from `(C₀₁, C₀₂, f₀)` to an undeformed NLIE
solution on `((· - θ₀_q) '' S, C₀₁, C₀₂, f₀)` at `(R₀_q, E_q0, P_q0)` and yields all eight TTbar
characteristic identities. -/
theorem quantum_deformed_nlie_satisfies_ttb_characteristic {S : Set ℂ} {K : ℂ → ℂ}
    {m R k τ E_q P_q E_q0 P_q0 : ℝ} {C₁ C₂ C₀₁ C₀₂ : ℝ → ℂ} {f f₀ : ℂ → ℂ}
    (hR : 0 < R) (hsol : IsNLIESolutionOn S (ttbDeformedKernel K m τ) (drivingTerm m R k) C₁ C₂ f)
    (hE : nlieEnergy m C₁ C₂ f = E_q) (hP : nlieMomentum m C₁ C₂ f = P_q)
    (hdom : |τ * P_q| < R + τ * E_q)
    (hK1 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₁ y * K (θ - C₁ y) * log (1 + exp (-f (C₁ y))))
    (hK2 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₂ y * K (θ - C₂ y) * log (1 + exp (f (C₂ y))))
    (hC1 : Integrable fun y ↦ deriv C₁ y * cosh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hS1 : Integrable fun y ↦ deriv C₁ y * sinh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hC2 : Integrable fun y ↦ deriv C₂ y * cosh (C₂ y) * log (1 + exp (f (C₂ y))))
    (hS2 : Integrable fun y ↦ deriv C₂ y * sinh (C₂ y) * log (1 + exp (f (C₂ y))))
    (hC₁_eq : ∀ y, C₁ y = C₀₁ y + (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))
    (hC₂_eq : ∀ y, C₂ y = C₀₂ y + (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))
    (hf_eq : ∀ θ, f θ = f₀ (θ - (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ)))
    (hE0 : nlieEnergy m C₀₁ C₀₂ f₀ = E_q0) (hP0 : nlieMomentum m C₀₁ C₀₂ f₀ = P_q0) :
    let R₀_q := Real.sqrt ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2)
    let θ₀_q := Real.artanh (τ * P_q / (R + τ * E_q))
    IsNLIESolutionOn ((fun θ ↦ θ - (θ₀_q : ℂ)) '' S) K (drivingTerm m R₀_q k) C₀₁ C₀₂ f₀ ∧
      0 < R₀_q ∧ R₀_q * Real.exp (-θ₀_q) = R + τ * (E_q - P_q) ∧
      R₀_q * Real.exp θ₀_q = R + τ * (E_q + P_q) ∧
      R * Real.exp θ₀_q = R₀_q - τ * (E_q0 - P_q0) ∧
      R * Real.exp (-θ₀_q) = R₀_q - τ * (E_q0 + P_q0) ∧
      R = ttbCharRadius τ R₀_q E_q0 P_q0 ∧ E_q = ttbCharEnergy τ R₀_q E_q0 P_q0 ∧
      P_q = ttbCharMomentum τ R₀_q E_q0 P_q0 := by
  intro R₀_q θ₀_q
  have h1 : C₁ = fun y ↦ C₀₁ y + (θ₀_q : ℂ) := funext hC₁_eq
  have h2 : C₂ = fun y ↦ C₀₂ y + (θ₀_q : ℂ) := funext hC₂_eq
  have hf' : f = fun θ ↦ f₀ (θ - (θ₀_q : ℂ)) := funext hf_eq
  have hsh := isNLIESolutionOn_ttbDeformed_to_shifted S K m R k τ C₁ C₂ E_q P_q f hsol hE hP hdom
    hK1 hK2 hC1 hS1 hC2 hS2; rw [h1, h2, hf'] at hsh hE hP
  obtain ⟨hS1_0, hC1_0⟩ := integrable_shiftContour_of_shifted (g := fun w ↦ log (1 + exp (-f₀ w)))
    h1 (by simpa [hf'] using hC1) (by simpa [hf'] using hS1)
  obtain ⟨hS2_0, hC2_0⟩ := integrable_shiftContour_of_shifted (g := fun w ↦ log (1 + exp (f₀ w)))
    h2 (by simpa [hf'] using hC2) (by simpa [hf'] using hS2)
  exact ⟨(isNLIESolutionOn_shiftContour_iff S K (drivingTerm m R₀_q k) C₀₁ C₀₂ θ₀_q f₀).mpr hsh,
    quantum_nlie_satisfies_ttb_characteristic hR hdom hE0 hP0 hE hP hS1_0 hC1_0 hS2_0 hC2_0⟩

/-- Strict monotonicity of `r ↦ ttbCharRadius τ r (E₀ r) (P₀ r)` via the mean value inequality on
any convex domain `D` where `(r - τ E₀(r)) (1 - τ E₀'(r)) - τ² P₀(r) P₀'(r) > 0`. -/
theorem strictMonoOn_ttbCharRadius_of_deriv_pos {D : Set ℝ} {τ : ℝ} {E₀ P₀ : ℝ → ℝ}
    (hD : Convex ℝ D) (hE₀ : ∀ r ∈ D, DifferentiableAt ℝ E₀ r)
    (hP₀ : ∀ r ∈ D, DifferentiableAt ℝ P₀ r) (hdom : ∀ r ∈ D, |τ * P₀ r| < r - τ * E₀ r)
    (hpos : ∀ r ∈ D, 0 < (r - τ * E₀ r) * (1 - τ * deriv E₀ r) - τ ^ 2 * P₀ r * deriv P₀ r) :
    StrictMonoOn (fun r ↦ ttbCharRadius τ r (E₀ r) (P₀ r)) D := by
  let Φ : ℝ → ℝ := fun r ↦ (r - τ * E₀ r) ^ 2 - τ ^ 2 * (P₀ r) ^ 2
  have hΦ_d : ∀ r ∈ D, HasDerivAt Φ
      (2 * ((r - τ * E₀ r) * (1 - τ * deriv E₀ r) - τ ^ 2 * P₀ r * deriv P₀ r)) r := fun r hr ↦
    ((((hasDerivAt_id' r).fun_sub (((hE₀ r hr).hasDerivAt).const_mul τ)).fun_pow 2).fun_sub
      ((((hP₀ r hr).hasDerivAt).fun_pow 2).const_mul (τ ^ 2))).congr_deriv (by ring)
  have hΦ_mono : StrictMonoOn Φ D :=
    strictMonoOn_of_deriv_pos hD (fun r hr ↦ (hΦ_d r hr).continuousAt.continuousWithinAt)
      fun r hr ↦ by rw [(hΦ_d r (interior_subset hr)).deriv]; linarith [hpos r (interior_subset hr)]
  intro r₁ hr₁ r₂ hr₂ hlt; dsimp only; rw [ttbCharRadius_apply, ttbCharRadius_apply]
  exact Real.sqrt_lt_sqrt (by nlinarith [abs_lt.mp (hdom r₁ hr₁)]) (hΦ_mono hr₁ hr₂ hlt)

/-- Explicit small-`|τ|` guarantee of strict monotonicity and injectivity of `ttbCharRadius` on
`[a, b]` (`0 < a ≤ b`). -/
theorem injOn_ttbCharRadius_of_small_tau {a b τ M₀ M₁ : ℝ} {E₀ P₀ : ℝ → ℝ}
    (ha : 0 < a) (hE₀ : ∀ r ∈ Set.Icc a b, DifferentiableAt ℝ E₀ r)
    (hP₀ : ∀ r ∈ Set.Icc a b, DifferentiableAt ℝ P₀ r)
    (hB₀ : ∀ r ∈ Set.Icc a b, |E₀ r| ≤ M₀ ∧ |P₀ r| ≤ M₀)
    (hB₁ : ∀ r ∈ Set.Icc a b, |deriv E₀ r| ≤ M₁ ∧ |deriv P₀ r| ≤ M₁)
    (hτ₀ : |τ| * M₀ < a / 2) (hτ₁ : |τ| * M₁ < 1 / 3) :
    StrictMonoOn (fun r ↦ ttbCharRadius τ r (E₀ r) (P₀ r)) (Set.Icc a b) ∧
      Set.InjOn (fun r ↦ ttbCharRadius τ r (E₀ r) (P₀ r)) (Set.Icc a b) := by
  have hm : StrictMonoOn (fun r ↦ ttbCharRadius τ r (E₀ r) (P₀ r)) (Set.Icc a b) := by
    refine strictMonoOn_ttbCharRadius_of_deriv_pos (convex_Icc a b) hE₀ hP₀
      (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have h1 : |τ * E₀ r| ≤ |τ| * M₀ := by rw [abs_mul]; gcongr; exact (hB₀ r hr).1
      have h2 : |τ * P₀ r| ≤ |τ| * M₀ := by rw [abs_mul]; gcongr; exact (hB₀ r hr).2
      linarith [hr.1, le_abs_self (τ * E₀ r)]
    · have h1 : |τ * E₀ r| ≤ |τ| * M₀ := by rw [abs_mul]; gcongr; exact (hB₀ r hr).1
      have h2 : |τ * deriv E₀ r| ≤ |τ| * M₁ := by rw [abs_mul]; gcongr; exact (hB₁ r hr).1
      have hp' := mul_le_mul_of_nonneg_left (hB₀ r hr).2 (abs_nonneg τ)
      have hdp' := mul_le_mul_of_nonneg_left (hB₁ r hr).2 (abs_nonneg τ)
      have h3 : |τ ^ 2 * P₀ r * deriv P₀ r| ≤ (|τ| * M₀) * (|τ| * M₁) := by
        rw [abs_mul, abs_mul, abs_pow,
          show |τ| ^ 2 * |P₀ r| * |deriv P₀ r| = (|τ| * |P₀ r|) * (|τ| * |deriv P₀ r|) by ring]
        exact mul_le_mul hp' hdp' (by positivity) (le_trans (by positivity) hp')
      have hle := h3.trans (mul_le_mul hτ₀.le hτ₁.le (le_trans (by positivity) hdp') (by linarith))
      have hprod : a / 3 < (r - τ * E₀ r) * (1 - τ * deriv E₀ r) := by
        nlinarith [hr.1, le_abs_self (τ * E₀ r), le_abs_self (τ * deriv E₀ r)]
      linarith [le_abs_self (τ ^ 2 * P₀ r * deriv P₀ r)]
  exact ⟨hm, hm.injOn⟩

/-- **Seed-level deformed ODE/IM correspondence**: for a fixed undeformed seed `R₀` with matching
undeformed energies and momenta `E_q0 = E_cl0` and `P_q0 = P_cl0`, the deformed quantum and
classical radii, energies, and momenta coincide identically. -/
theorem deformed_ode_im_correspondence_seed {τ R₀ R_q R_cl θ₀_q θ₀_cl E_q P_q E_cl P_cl
    E_q0 P_q0 E_cl0 P_cl0 : ℝ} (hR_q : 0 < R_q) (hR_cl : 0 < R_cl)
    (h_odeim_E : E_q0 = E_cl0) (h_odeim_P : P_q0 = P_cl0)
    (hq22p : R_q * Real.exp θ₀_q = R₀ - τ * (E_q0 - P_q0))
    (hq22m : R_q * Real.exp (-θ₀_q) = R₀ - τ * (E_q0 + P_q0))
    (hqE : E_q = Real.cosh θ₀_q * E_q0 + Real.sinh θ₀_q * P_q0)
    (hqP : P_q = Real.sinh θ₀_q * E_q0 + Real.cosh θ₀_q * P_q0)
    (hcl22p : R_cl * Real.exp θ₀_cl = R₀ - τ * (E_cl0 - P_cl0))
    (hcl22m : R_cl * Real.exp (-θ₀_cl) = R₀ - τ * (E_cl0 + P_cl0))
    (hclE : E_cl = Real.cosh θ₀_cl * E_cl0 + Real.sinh θ₀_cl * P_cl0)
    (hclP : P_cl = Real.sinh θ₀_cl * E_cl0 + Real.cosh θ₀_cl * P_cl0) :
    R_q = R_cl ∧ E_q = E_cl ∧ P_q = P_cl := by
  obtain ⟨_, hRq, hEq, hPq⟩ := eq_ttbChar_of_system hR_q hq22p hq22m hqE hqP
  obtain ⟨_, hRcl, hEcl, hPcl⟩ := eq_ttbChar_of_system hR_cl hcl22p hcl22m hclE hclP
  rw [h_odeim_E, h_odeim_P] at hRq hEq hPq
  exact ⟨hRq.trans hRcl.symm, hEq.trans hEcl.symm, hPq.trans hPcl.symm⟩

private lemma classical_ttbChar_of_boost {α M t R R₀ θ₀ E P E₀ P₀ : ℝ}
    (hα : 1 < α) (hM : M ≠ 0) (hR : 0 < R)
    (h15m : R₀ * Real.exp (-θ₀) = R + ttbScaleParam α M t * (E - P))
    (h15p : R₀ * Real.exp θ₀ = R + ttbScaleParam α M t * (E + P))
    (h22p : R * Real.exp θ₀ = R₀ - ttbScaleParam α M t * (E₀ - P₀))
    (h22m : R * Real.exp (-θ₀) = R₀ - ttbScaleParam α M t * (E₀ + P₀))
    (hcl_zero : t = 0 → E = E₀ ∧ P = P₀) :
    let τ := ttbScaleParam α M t
    |τ * P₀| < R₀ - τ * E₀ ∧ R = ttbCharRadius τ R₀ E₀ P₀ ∧
      E = ttbCharEnergy τ R₀ E₀ P₀ ∧ P = ttbCharMomentum τ R₀ E₀ P₀ := by
  intro τ
  have hboost : E = Real.cosh θ₀ * E₀ + Real.sinh θ₀ * P₀ ∧
      P = Real.sinh θ₀ * E₀ + Real.cosh θ₀ * P₀ := by
    by_cases ht : t = 0
    · obtain ⟨hEz, hPz⟩ := hcl_zero ht
      rw [ht, ttbScaleParam_def, mul_zero] at h22p h22m
      simp only [zero_mul, sub_zero] at h22p h22m
      have hθ : θ₀ = 0 := by
        linarith [Real.exp_injective (mul_left_cancel₀ hR.ne' (h22p.trans h22m.symm))]
      simp [hθ, hEz, hPz]
    · have htan : Real.tan (Real.pi / (2 * α)) ≠ 0 :=
        (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by gcongr; linarith)).ne'
      have hτ_ne : τ ≠ 0 := by
        rw [show τ = ttbScaleParam α M t from rfl, ttbScaleParam_def]
        exact mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hM) htan)) ht
      obtain ⟨_, _, hEb, hPb, _⟩ := ttb_lightcone_boost_and_lorentz_sq hτ_ne h15m h15p h22p h22m
      exact ⟨hEb, hPb⟩
  exact eq_ttbChar_of_system hR h22p h22m hboost.1 hboost.2

/-- **Deformed ODE/IM Correspondence**: if the undeformed (`τ = 0`) quantum and classical spectra
coincide on a seed domain `D` where `r ↦ ttbCharRadius τ r (E_cl0 r) (P_cl0 r)` is injective, then
any TTbar-deformed quantum NLIE solution shifted from `(C₀₁, C₀₂, f₀)` with seed `R₀_q ∈ D` and
any classical open-contour configuration with seed `R₀_cl ∈ D` satisfy `R₀_q = R₀_cl`,
`E_q = E_cl`, and `P_q = P_cl`, together with the reduced undeformed NLIE at `R₀_q`. -/
theorem deformed_ode_im_correspondence {D : Set ℝ} {S : Set ℂ} {K : ℂ → ℂ}
    {α M t m k R τ E_q P_q E_cl P_cl R₀_cl θ₀_cl a₁ b₁ a₂ b₂ : ℝ}
    {E_q0 P_q0 E_cl0 P_cl0 : ℝ → ℝ} {C₁ C₂ C₀₁ C₀₂ : ℝ → ℂ} {f f₀ : ℂ → ℂ}
    {T2 T2Bar Θ0 : ℂ × ℂ → ℂ} {wMap wBarMap xMap xBarMap : ℂ → ℂ}
    {γ₁ γ₁Bar γ₂ γ₂Bar c₁ c₁Bar c₂ c₂Bar : ℝ → ℂ}
    (hα : 1 < α) (hM : M ≠ 0) (hR : 0 < R) (hτ : τ = ttbScaleParam α M t)
    (h_odeim : ∀ r ∈ D, E_q0 r = E_cl0 r ∧ P_q0 r = P_cl0 r)
    (h_inj : Set.InjOn (fun r ↦ ttbCharRadius τ r (E_cl0 r) (P_cl0 r)) D)
    (hdom_q : |τ * P_q| < R + τ * E_q)
    (hR₀_q_mem : Real.sqrt ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2) ∈ D)
    (hq_sol : IsNLIESolutionOn S (ttbDeformedKernel K m τ) (drivingTerm m R k) C₁ C₂ f)
    (hqE : nlieEnergy m C₁ C₂ f = E_q) (hqP : nlieMomentum m C₁ C₂ f = P_q)
    (hK1 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₁ y * K (θ - C₁ y) * log (1 + exp (-f (C₁ y))))
    (hK2 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₂ y * K (θ - C₂ y) * log (1 + exp (f (C₂ y))))
    (hC1 : Integrable fun y ↦ deriv C₁ y * cosh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hS1 : Integrable fun y ↦ deriv C₁ y * sinh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hC2 : Integrable fun y ↦ deriv C₂ y * cosh (C₂ y) * log (1 + exp (f (C₂ y))))
    (hS2 : Integrable fun y ↦ deriv C₂ y * sinh (C₂ y) * log (1 + exp (f (C₂ y))))
    (hC₁_eq : ∀ y, C₁ y = C₀₁ y + (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))
    (hC₂_eq : ∀ y, C₂ y = C₀₂ y + (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))
    (hf_eq : ∀ θ, f θ = f₀ (θ - (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ)))
    (hqE0 : nlieEnergy m C₀₁ C₀₂ f₀ = E_q0 (Real.sqrt ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2)))
    (hqP0 : nlieMomentum m C₀₁ C₀₂ f₀ = P_q0 (Real.sqrt ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2)))
    (hR₀_cl_mem : R₀_cl ∈ D)
    (hΔ₁ : ∀ s ∈ Set.uIcc a₁ b₁, ttbDelta t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
      (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) ≠ 0)
    (hjac₁ : ∀ s ∈ Set.uIcc a₁ b₁, ![deriv (wMap ∘ γ₁) s, deriv (wBarMap ∘ γ₁Bar) s] =
      ttbJacobianT t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s))) (T2Bar (wMap (γ₁ s),
        wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *ᵥ ![deriv γ₁ s, deriv γ₁Bar s])
    (hi_dxB₁ : IntervalIntegrable (deriv γ₁Bar) volume a₁ b₁)
    (hi_ch₁ : IntervalIntegrable (fun s ↦ deformedT2 t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
        (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *
        deriv γ₁ s + deformedTheta0 t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s))) (T2Bar (wMap (γ₁ s),
        wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) * deriv γ₁Bar s) volume a₁ b₁)
    (hΔ₂ : ∀ s ∈ Set.uIcc a₂ b₂, ttbDelta t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
      (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) ≠ 0)
    (hjac₂ : ∀ s ∈ Set.uIcc a₂ b₂, ![deriv (wMap ∘ γ₂) s, deriv (wBarMap ∘ γ₂Bar) s] =
      ttbJacobianT t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s))) (T2Bar (wMap (γ₂ s),
        wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *ᵥ ![deriv γ₂ s, deriv γ₂Bar s])
    (hi_dx₂ : IntervalIntegrable (deriv γ₂) volume a₂ b₂)
    (hi_bar₂ : IntervalIntegrable (fun s ↦ deformedTheta0 t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
        (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *
        deriv γ₂ s + deformedT2Bar t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s))) (T2Bar (wMap (γ₂ s),
        wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) * deriv γ₂Bar s) volume a₂ b₂)
    (hcirc_x₂ :
      (∫ s in a₂..b₂, deriv γ₂ s) = ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R : ℝ) : ℂ))
    (hcirc_x₁ :
      (∫ s in a₁..b₁, deriv γ₁Bar s) = ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R : ℝ) : ℂ))
    (hcirc_w₂ : ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
      (∫ s in a₂..b₂, deriv (wMap ∘ γ₂) s) = ((M * R₀_cl * Real.exp (-θ₀_cl) : ℝ) : ℂ))
    (hcirc_w₁ : ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
      (∫ s in a₁..b₁, deriv (wBarMap ∘ γ₁Bar) s) = ((M * R₀_cl * Real.exp θ₀_cl : ℝ) : ℂ))
    (hE_cl : (E_cl : ℂ) = pairClassicalEnergy M T2 T2Bar Θ0
      (wMap ∘ γ₁) (wBarMap ∘ γ₁Bar) a₁ b₁ (wMap ∘ γ₂) (wBarMap ∘ γ₂Bar) a₂ b₂)
    (hP_cl : (P_cl : ℂ) = pairClassicalMomentum M T2 T2Bar Θ0
      (wMap ∘ γ₁) (wBarMap ∘ γ₁Bar) a₁ b₁ (wMap ∘ γ₂) (wBarMap ∘ γ₂Bar) a₂ b₂)
    (hinv₂ : ∀ s ∈ Set.uIcc a₂ b₂, deriv (xMap ∘ c₂) s = deriv c₂ s + 2 * (t : ℂ) *
      (Θ0 (c₂ s, c₂Bar s) * deriv c₂ s + T2Bar (c₂ s, c₂Bar s) * deriv c₂Bar s))
    (hi_dw₂ : IntervalIntegrable (deriv c₂) volume a₂ b₂)
    (hi_invBar₂ : IntervalIntegrable (fun s ↦
      Θ0 (c₂ s, c₂Bar s) * deriv c₂ s + T2Bar (c₂ s, c₂Bar s) * deriv c₂Bar s) volume a₂ b₂)
    (hinv₁ : ∀ s ∈ Set.uIcc a₁ b₁, deriv (xBarMap ∘ c₁Bar) s = deriv c₁Bar s + 2 * (t : ℂ) *
      (T2 (c₁ s, c₁Bar s) * deriv c₁ s + Θ0 (c₁ s, c₁Bar s) * deriv c₁Bar s))
    (hi_dwB₁ : IntervalIntegrable (deriv c₁Bar) volume a₁ b₁)
    (hi_invCh₁ : IntervalIntegrable (fun s ↦
      T2 (c₁ s, c₁Bar s) * deriv c₁ s + Θ0 (c₁ s, c₁Bar s) * deriv c₁Bar s) volume a₁ b₁)
    (hcirc_invW₂ : (∫ s in a₂..b₂, deriv c₂ s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀_cl : ℝ) : ℂ))
    (hcirc_invW₁ : (∫ s in a₁..b₁, deriv c₁Bar s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀_cl : ℝ) : ℂ))
    (hcirc_invX₂ : (∫ s in a₂..b₂, deriv (xMap ∘ c₂) s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R * Real.exp θ₀_cl : ℝ) : ℂ))
    (hcirc_invX₁ : (∫ s in a₁..b₁, deriv (xBarMap ∘ c₁Bar) s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R * Real.exp (-θ₀_cl) : ℝ) : ℂ))
    (hE_cl0 : (E_cl0 R₀_cl : ℂ) = pairClassicalEnergy M T2 T2Bar Θ0 c₁ c₁Bar a₁ b₁ c₂ c₂Bar a₂ b₂)
    (hP_cl0 :
      (P_cl0 R₀_cl : ℂ) = pairClassicalMomentum M T2 T2Bar Θ0 c₁ c₁Bar a₁ b₁ c₂ c₂Bar a₂ b₂)
    (hcl_zero : t = 0 → E_cl = E_cl0 R₀_cl ∧ P_cl = P_cl0 R₀_cl) :
    IsNLIESolutionOn ((fun θ ↦ θ - (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ)) '' S) K
        (drivingTerm m (Real.sqrt ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2)) k) C₀₁ C₀₂ f₀ ∧
      Real.sqrt ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2) = R₀_cl ∧ E_q = E_cl ∧ P_q = P_cl := by
  obtain ⟨hq_sol0, _, _, _, _, _, hRq_eq, hEq_eq, hPq_eq⟩ :=
    quantum_deformed_nlie_satisfies_ttb_characteristic hR hq_sol hqE hqP hdom_q hK1 hK2 hC1 hS1
      hC2 hS2 hC₁_eq hC₂_eq hf_eq hqE0 hqP0
  obtain ⟨hE0_m, hP0_m⟩ := h_odeim _ hR₀_q_mem; rw [hE0_m, hP0_m] at hRq_eq hEq_eq hPq_eq
  obtain ⟨h15m, h15p, h22p, h22m⟩ := classical_ttb_boost_from_contours hα hM hΔ₁ hjac₁ hi_dxB₁
    hi_ch₁ hΔ₂ hjac₂ hi_dx₂ hi_bar₂ hcirc_x₂ hcirc_x₁ hcirc_w₂ hcirc_w₁ hE_cl hP_cl hinv₂ hi_dw₂
    hi_invBar₂ hinv₁ hi_dwB₁ hi_invCh₁ hcirc_invW₂ hcirc_invW₁ hcirc_invX₂ hcirc_invX₁ hE_cl0 hP_cl0
  obtain ⟨_, hRcl_eq, hEcl_eq, hPcl_eq⟩ :=
    classical_ttbChar_of_boost hα hM hR h15m h15p h22p h22m hcl_zero
  rw [← hτ] at hRcl_eq hEcl_eq hPcl_eq
  have hseed := h_inj hR₀_q_mem hR₀_cl_mem (hRq_eq.symm.trans hRcl_eq)
  rw [hseed] at hEq_eq hPq_eq
  exact ⟨hq_sol0, hseed, hEq_eq.trans hEcl_eq.symm, hPq_eq.trans hPcl_eq.symm⟩

/-- **Fixed-seed deformed ODE/IM correspondence** combining the deformed quantum NLIE reduction
(`quantum_deformed_nlie_satisfies_ttb_characteristic`) and open-contour classical coordinate
boost (`classical_ttb_boost_from_contours`) at a shared undeformed seed `R₀`. -/
theorem deformed_ode_im_correspondence_at_seed {S : Set ℂ} {K : ℂ → ℂ}
    {α M t m k R τ R₀ E_q P_q E_cl P_cl E_q0 P_q0 E_cl0 P_cl0 θ₀_cl a₁ b₁ a₂ b₂ : ℝ}
    {C₁ C₂ C₀₁ C₀₂ : ℝ → ℂ} {f f₀ : ℂ → ℂ} {T2 T2Bar Θ0 : ℂ × ℂ → ℂ}
    {wMap wBarMap xMap xBarMap : ℂ → ℂ} {γ₁ γ₁Bar γ₂ γ₂Bar c₁ c₁Bar c₂ c₂Bar : ℝ → ℂ}
    (hα : 1 < α) (hM : M ≠ 0) (hR : 0 < R) (hτ : τ = ttbScaleParam α M t)
    (h_odeim_E : E_q0 = E_cl0) (h_odeim_P : P_q0 = P_cl0) (hdom_q : |τ * P_q| < R + τ * E_q)
    (hR₀_q : Real.sqrt ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2) = R₀)
    (hq_sol : IsNLIESolutionOn S (ttbDeformedKernel K m τ) (drivingTerm m R k) C₁ C₂ f)
    (hqE : nlieEnergy m C₁ C₂ f = E_q) (hqP : nlieMomentum m C₁ C₂ f = P_q)
    (hK1 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₁ y * K (θ - C₁ y) * log (1 + exp (-f (C₁ y))))
    (hK2 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₂ y * K (θ - C₂ y) * log (1 + exp (f (C₂ y))))
    (hC1 : Integrable fun y ↦ deriv C₁ y * cosh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hS1 : Integrable fun y ↦ deriv C₁ y * sinh (C₁ y) * log (1 + exp (-f (C₁ y))))
    (hC2 : Integrable fun y ↦ deriv C₂ y * cosh (C₂ y) * log (1 + exp (f (C₂ y))))
    (hS2 : Integrable fun y ↦ deriv C₂ y * sinh (C₂ y) * log (1 + exp (f (C₂ y))))
    (hC₁_eq : ∀ y, C₁ y = C₀₁ y + (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))
    (hC₂_eq : ∀ y, C₂ y = C₀₂ y + (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ))
    (hf_eq : ∀ θ, f θ = f₀ (θ - (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ)))
    (hqE0 : nlieEnergy m C₀₁ C₀₂ f₀ = E_q0) (hqP0 : nlieMomentum m C₀₁ C₀₂ f₀ = P_q0)
    (hΔ₁ : ∀ s ∈ Set.uIcc a₁ b₁, ttbDelta t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
      (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) ≠ 0)
    (hjac₁ : ∀ s ∈ Set.uIcc a₁ b₁, ![deriv (wMap ∘ γ₁) s, deriv (wBarMap ∘ γ₁Bar) s] =
      ttbJacobianT t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s))) (T2Bar (wMap (γ₁ s),
        wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *ᵥ ![deriv γ₁ s, deriv γ₁Bar s])
    (hi_dxB₁ : IntervalIntegrable (deriv γ₁Bar) volume a₁ b₁)
    (hi_ch₁ : IntervalIntegrable (fun s ↦ deformedT2 t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s)))
        (T2Bar (wMap (γ₁ s), wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) *
        deriv γ₁ s + deformedTheta0 t (T2 (wMap (γ₁ s), wBarMap (γ₁Bar s))) (T2Bar (wMap (γ₁ s),
        wBarMap (γ₁Bar s))) (Θ0 (wMap (γ₁ s), wBarMap (γ₁Bar s))) * deriv γ₁Bar s) volume a₁ b₁)
    (hΔ₂ : ∀ s ∈ Set.uIcc a₂ b₂, ttbDelta t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
      (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) ≠ 0)
    (hjac₂ : ∀ s ∈ Set.uIcc a₂ b₂, ![deriv (wMap ∘ γ₂) s, deriv (wBarMap ∘ γ₂Bar) s] =
      ttbJacobianT t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s))) (T2Bar (wMap (γ₂ s),
        wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *ᵥ ![deriv γ₂ s, deriv γ₂Bar s])
    (hi_dx₂ : IntervalIntegrable (deriv γ₂) volume a₂ b₂)
    (hi_bar₂ : IntervalIntegrable (fun s ↦ deformedTheta0 t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s)))
        (T2Bar (wMap (γ₂ s), wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) *
        deriv γ₂ s + deformedT2Bar t (T2 (wMap (γ₂ s), wBarMap (γ₂Bar s))) (T2Bar (wMap (γ₂ s),
        wBarMap (γ₂Bar s))) (Θ0 (wMap (γ₂ s), wBarMap (γ₂Bar s))) * deriv γ₂Bar s) volume a₂ b₂)
    (hcirc_x₂ :
      (∫ s in a₂..b₂, deriv γ₂ s) = ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R : ℝ) : ℂ))
    (hcirc_x₁ :
      (∫ s in a₁..b₁, deriv γ₁Bar s) = ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R : ℝ) : ℂ))
    (hcirc_w₂ : ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
      (∫ s in a₂..b₂, deriv (wMap ∘ γ₂) s) = ((M * R₀ * Real.exp (-θ₀_cl) : ℝ) : ℂ))
    (hcirc_w₁ : ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) *
      (∫ s in a₁..b₁, deriv (wBarMap ∘ γ₁Bar) s) = ((M * R₀ * Real.exp θ₀_cl : ℝ) : ℂ))
    (hE_cl : (E_cl : ℂ) = pairClassicalEnergy M T2 T2Bar Θ0
      (wMap ∘ γ₁) (wBarMap ∘ γ₁Bar) a₁ b₁ (wMap ∘ γ₂) (wBarMap ∘ γ₂Bar) a₂ b₂)
    (hP_cl : (P_cl : ℂ) = pairClassicalMomentum M T2 T2Bar Θ0
      (wMap ∘ γ₁) (wBarMap ∘ γ₁Bar) a₁ b₁ (wMap ∘ γ₂) (wBarMap ∘ γ₂Bar) a₂ b₂)
    (hinv₂ : ∀ s ∈ Set.uIcc a₂ b₂, deriv (xMap ∘ c₂) s = deriv c₂ s + 2 * (t : ℂ) *
      (Θ0 (c₂ s, c₂Bar s) * deriv c₂ s + T2Bar (c₂ s, c₂Bar s) * deriv c₂Bar s))
    (hi_dw₂ : IntervalIntegrable (deriv c₂) volume a₂ b₂)
    (hi_invBar₂ : IntervalIntegrable (fun s ↦
      Θ0 (c₂ s, c₂Bar s) * deriv c₂ s + T2Bar (c₂ s, c₂Bar s) * deriv c₂Bar s) volume a₂ b₂)
    (hinv₁ : ∀ s ∈ Set.uIcc a₁ b₁, deriv (xBarMap ∘ c₁Bar) s = deriv c₁Bar s + 2 * (t : ℂ) *
      (T2 (c₁ s, c₁Bar s) * deriv c₁ s + Θ0 (c₁ s, c₁Bar s) * deriv c₁Bar s))
    (hi_dwB₁ : IntervalIntegrable (deriv c₁Bar) volume a₁ b₁)
    (hi_invCh₁ : IntervalIntegrable (fun s ↦
      T2 (c₁ s, c₁Bar s) * deriv c₁ s + Θ0 (c₁ s, c₁Bar s) * deriv c₁Bar s) volume a₁ b₁)
    (hcirc_invW₂ :
      (∫ s in a₂..b₂, deriv c₂ s) = ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀ : ℝ) : ℂ))
    (hcirc_invW₁ :
      (∫ s in a₁..b₁, deriv c₁Bar s) = ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀ : ℝ) : ℂ))
    (hcirc_invX₂ : (∫ s in a₂..b₂, deriv (xMap ∘ c₂) s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R * Real.exp θ₀_cl : ℝ) : ℂ))
    (hcirc_invX₁ : (∫ s in a₁..b₁, deriv (xBarMap ∘ c₁Bar) s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R * Real.exp (-θ₀_cl) : ℝ) : ℂ))
    (hE_cl0 : (E_cl0 : ℂ) = pairClassicalEnergy M T2 T2Bar Θ0 c₁ c₁Bar a₁ b₁ c₂ c₂Bar a₂ b₂)
    (hP_cl0 : (P_cl0 : ℂ) = pairClassicalMomentum M T2 T2Bar Θ0 c₁ c₁Bar a₁ b₁ c₂ c₂Bar a₂ b₂)
    (hcl_zero : t = 0 → E_cl = E_cl0 ∧ P_cl = P_cl0) :
    IsNLIESolutionOn ((fun θ ↦ θ - (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ)) '' S) K
        (drivingTerm m R₀ k) C₀₁ C₀₂ f₀ ∧ E_q = E_cl ∧ P_q = P_cl := by
  obtain ⟨hsol, _, hE, hP⟩ := deformed_ode_im_correspondence (D := {R₀}) (E_q0 := fun _ ↦ E_q0)
    (P_q0 := fun _ ↦ P_q0) (E_cl0 := fun _ ↦ E_cl0) (P_cl0 := fun _ ↦ P_cl0) hα hM hR hτ
    (fun _ _ ↦ ⟨h_odeim_E, h_odeim_P⟩) (Set.injOn_singleton _ _) hdom_q
    (by rw [hR₀_q, Set.mem_singleton_iff]) hq_sol hqE hqP hK1 hK2 hC1 hS1 hC2 hS2 hC₁_eq hC₂_eq
    hf_eq hqE0 hqP0 (Set.mem_singleton R₀) hΔ₁ hjac₁ hi_dxB₁ hi_ch₁ hΔ₂ hjac₂ hi_dx₂ hi_bar₂
    hcirc_x₂ hcirc_x₁ hcirc_w₂ hcirc_w₁ hE_cl hP_cl hinv₂ hi_dw₂ hi_invBar₂ hinv₁ hi_dwB₁
    hi_invCh₁ hcirc_invW₂ hcirc_invW₁ hcirc_invX₂ hcirc_invX₁ hE_cl0 hP_cl0 hcl_zero
  rw [hR₀_q] at hsol; exact ⟨hsol, hE, hP⟩

/-- Exact Nambu–Goto deformed CFT energy spectrum (rationalized so `τ = 0` is smooth) for
undeformed seed `E₀(R₀) = -π c_eff / (6 R₀)` and `P₀(R₀) = 2 π p / R₀`. -/
noncomputable def cftDeformedEnergy (c_eff : ℝ) (p : ℤ) (R τ : ℝ) : ℝ :=
  2 * (-Real.pi * c_eff / 6 + τ * (2 * Real.pi * (p : ℝ) / R) ^ 2) /
    (R + Real.sqrt (R ^ 2 + 4 * τ * (-Real.pi * c_eff / 6) +
      4 * τ ^ 2 * (2 * Real.pi * (p : ℝ) / R) ^ 2))
lemma cftDeformedEnergy_def : cftDeformedEnergy = fun c_eff (p : ℤ) R τ ↦ 2 *
    (-Real.pi * c_eff / 6 + τ * (2 * Real.pi * (p : ℝ) / R) ^ 2) / (R + Real.sqrt (R ^ 2 +
      4 * τ * (-Real.pi * c_eff / 6) + 4 * τ ^ 2 * (2 * Real.pi * (p : ℝ) / R) ^ 2)) := by rfl
@[simp] lemma cftDeformedEnergy_apply (c_eff : ℝ) (p : ℤ) (R τ : ℝ) : cftDeformedEnergy c_eff
    p R τ = 2 * (-Real.pi * c_eff / 6 + τ * (2 * Real.pi * (p : ℝ) / R) ^ 2) / (R + Real.sqrt
      (R ^ 2 + 4 * τ * (-Real.pi * c_eff / 6) + 4 * τ ^ 2 * (2 * Real.pi * (p : ℝ) / R) ^ 2)) :=
  by rfl

private lemma cft_nambu_goto_algebra {R₀ τ A B E₀ P₀ R E : ℝ} (hR₀ : R₀ ≠ 0) (hR : 0 < R)
    (hA : R₀ * E₀ = A) (hB : R₀ * P₀ = B) (hR_sq : R ^ 2 = (R₀ - τ * E₀) ^ 2 - τ ^ 2 * P₀ ^ 2)
    (hRE : R * E = R₀ * E₀ - τ * (E₀ ^ 2 - P₀ ^ 2)) (hsub : τ ^ 2 * (A ^ 2 - B ^ 2) ≤ R₀ ^ 4) :
    τ * E ^ 2 + R * E = A + τ * (B / R) ^ 2 ∧
      Real.sqrt (R ^ 2 + 4 * τ * A + 4 * τ ^ 2 * (B / R) ^ 2) = R + 2 * τ * E ∧
      0 < R + (R + 2 * τ * E) := by
  have hquad : τ * E ^ 2 + R * E = A + τ * (B / R) ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hR.ne')
    (by rw [show R ^ 2 * (τ * E ^ 2 + R * E) = τ * (R * E) ^ 2 + R ^ 2 * (R * E) by ring,
      show R ^ 2 * (A + τ * (B / R) ^ 2) = A * R ^ 2 + τ * (R ^ 2 * (B / R) ^ 2) by ring,
      div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne'), ← hA, ← hB, hRE, hR_sq]; ring)
  have hdisc_sq : R ^ 2 + 4 * τ * A + 4 * τ ^ 2 * (B / R) ^ 2 = (R + 2 * τ * E) ^ 2 := by
    linear_combination -4 * τ * hquad
  have hprod : (R + 2 * τ * E) * (R₀ ^ 2 * R) = R₀ ^ 4 - τ ^ 2 * (A ^ 2 - B ^ 2) := by
    rw [show (R + 2 * τ * E) * (R₀ ^ 2 * R) = R₀ ^ 2 * (R ^ 2 + 2 * τ * (R * E)) by ring,
      hR_sq, hRE, ← hA, ← hB]; ring
  have hnn : 0 ≤ R + 2 * τ * E :=
    nonneg_of_mul_nonneg_right (by linarith) (mul_pos (sq_pos_of_ne_zero hR₀) hR)
  exact ⟨hquad, by rw [hdisc_sq, Real.sqrt_sq hnn], by linarith⟩

/-- For the CFT/WKB undeformed spectrum `E₀(R₀) = -π c_eff / (6 R₀)` and `P₀(R₀) = 2 π p / R₀`,
the TTbar characteristic energy `ttbCharEnergy` equals `cftDeformedEnergy` (and for `τ ≠ 0`
equals the Nambu–Goto square-root formula `(-R + √(R² + 4 τ A + 4 τ² (B/R)²)) / (2 τ)`). -/
theorem cft_nambu_goto_spectrum_eq {c_eff R₀ τ : ℝ} (p : ℤ) (hR₀ : 0 < R₀)
    (hdom : |τ * (2 * Real.pi * (p : ℝ) / R₀)| < R₀ - τ * (-Real.pi * c_eff / (6 * R₀)))
    (hsub : τ ^ 2 * ((-Real.pi * c_eff / 6) ^ 2 - (2 * Real.pi * (p : ℝ)) ^ 2) ≤ R₀ ^ 4) :
    let A := -Real.pi * c_eff / 6; let B := 2 * Real.pi * (p : ℝ)
    let E₀ := -Real.pi * c_eff / (6 * R₀); let P₀ := B / R₀
    let R := ttbCharRadius τ R₀ E₀ P₀
    ttbCharEnergy τ R₀ E₀ P₀ = cftDeformedEnergy c_eff p R τ ∧
      ttbCharMomentum τ R₀ E₀ P₀ = B / R ∧
      (τ ≠ 0 → ttbCharEnergy τ R₀ E₀ P₀ =
        (-R + Real.sqrt (R ^ 2 + 4 * τ * A + 4 * τ ^ 2 * (B / R) ^ 2)) / (2 * τ)) := by
  intro A B E₀ P₀ R
  change |τ * P₀| < R₀ - τ * E₀ at hdom; change τ ^ 2 * (A ^ 2 - B ^ 2) ≤ R₀ ^ 4 at hsub
  obtain ⟨hR_pos, _, _, h22p, h22m, _, _⟩ := ttbChar_satisfies_system hdom; change 0 < R at hR_pos
  have hR_sq := (ttb_inverse_radius_sq_and_hyperbolic h22p h22m).1
  set E := ttbCharEnergy τ R₀ E₀ P₀
  have hA : R₀ * E₀ = A := by dsimp only [E₀, A]; field_simp [hR₀.ne']
  have hB : R₀ * P₀ = B := by dsimp only [P₀]; field_simp [hR₀.ne']
  have hRE : R * E = R₀ * E₀ - τ * (E₀ ^ 2 - P₀ ^ 2) := by
    dsimp only [E]; rw [ttbCharEnergy_apply]; exact mul_div_cancel₀ _ hR_pos.ne'
  obtain ⟨hquad, hsqrt_eq, hden_pos⟩ := cft_nambu_goto_algebra hR₀.ne' hR_pos hA hB hR_sq hRE hsub
  refine ⟨?_, by rw [ttbCharMomentum_apply, hB], fun hτ ↦ by
    rw [hsqrt_eq]; exact (eq_div_iff (mul_ne_zero two_ne_zero hτ)).mpr (by ring)⟩
  rw [cftDeformedEnergy_apply]; change E = 2 * (A + τ * (B / R) ^ 2) /
    (R + Real.sqrt (R ^ 2 + 4 * τ * A + 4 * τ ^ 2 * (B / R) ^ 2))
  rw [hsqrt_eq, ← hquad]; exact (eq_div_iff hden_pos.ne').mpr (by ring)

private lemma ttbCharRapidity_ne_zero {τ R₀ E₀ P₀ : ℝ} (hdom : |τ * P₀| < R₀ - τ * E₀)
    (hτP : τ * P₀ ≠ 0) : ttbCharRapidity τ R₀ E₀ P₀ ≠ 0 := fun h0 ↦ by
  have hd : 0 < R₀ - τ * E₀ := lt_of_le_of_lt (abs_nonneg _) hdom
  have hx : τ * P₀ / (R₀ - τ * E₀) ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos hd, div_lt_one hd]; exact hdom
  have ht := congrArg Real.tanh h0
  rw [Real.tanh_zero, ttbCharRapidity_apply, Real.tanh_artanh hx] at ht
  exact div_ne_zero hτP hd.ne' ht

/-- Concrete non-vacuous intended-domain witness (`c_eff = 1`, `p = 1`, `τ = -1 / 100` on
`D = [1, 2]`): `ttbCharRadius` is strictly monotone and injective on `[1, 2]`, and at `R₀ = 3 / 2`
the deformed state has `R > 0`, nonzero rapidity `θ₀ ≠ 0`, and satisfies the Nambu–Goto formula. -/
theorem cft_ode_im_nonvacuous_witness :
    let E₀ : ℝ → ℝ := fun r ↦ -Real.pi * 1 / (6 * r)
    let P₀ : ℝ → ℝ := fun r ↦ 2 * Real.pi * ((1 : ℤ) : ℝ) / r; let τ : ℝ := -1 / 100
    StrictMonoOn (fun r ↦ ttbCharRadius τ r (E₀ r) (P₀ r)) (Set.Icc 1 2) ∧
      Set.InjOn (fun r ↦ ttbCharRadius τ r (E₀ r) (P₀ r)) (Set.Icc 1 2) ∧
      0 < ttbCharRadius τ (3 / 2) (E₀ (3 / 2)) (P₀ (3 / 2)) ∧
      ttbCharRapidity τ (3 / 2) (E₀ (3 / 2)) (P₀ (3 / 2)) ≠ 0 ∧
      ttbCharEnergy τ (3 / 2) (E₀ (3 / 2)) (P₀ (3 / 2)) =
        cftDeformedEnergy 1 1 (ttbCharRadius τ (3 / 2) (E₀ (3 / 2)) (P₀ (3 / 2))) τ := by
  intro E₀ P₀ τ; have hpi_lt := Real.pi_lt_four; have hpi_pos := Real.pi_pos
  have hinv_d : ∀ r ∈ Set.Icc (1 : ℝ) 2, HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(r ^ 2)⁻¹) r :=
    fun r hr ↦ hasDerivAt_inv (by linarith [hr.1])
  have hE₀_d : ∀ r ∈ Set.Icc (1 : ℝ) 2, HasDerivAt E₀ (Real.pi / (6 * r ^ 2)) r := fun r hr ↦
    (((hinv_d r hr).const_mul (-Real.pi * 1 / 6)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by dsimp [E₀]; ring)).congr_deriv
      (by field_simp [show r ≠ 0 by linarith [hr.1]])
  have hP₀_d : ∀ r ∈ Set.Icc (1 : ℝ) 2, HasDerivAt P₀ (-2 * Real.pi / r ^ 2) r := fun r hr ↦
    (((hinv_d r hr).const_mul (2 * Real.pi * ((1 : ℤ) : ℝ))).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by dsimp [P₀]; ring)).congr_deriv
      (by push_cast; field_simp [show r ≠ 0 by linarith [hr.1]])
  have hbd : ∀ {d C : ℝ}, 1 ≤ d → -8 ≤ C → C ≤ 8 → |C / d| ≤ 8 := fun hd hlo hhi ↦ abs_le.mpr
    (by rw [le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
        exact ⟨by nlinarith, by nlinarith⟩)
  obtain ⟨hmono, hinj⟩ := injOn_ttbCharRadius_of_small_tau (a := 1) (b := 2) (τ := τ)
    (M₀ := 8) (M₁ := 8) zero_lt_one (fun r hr ↦ (hE₀_d r hr).differentiableAt)
    (fun r hr ↦ (hP₀_d r hr).differentiableAt)
    (fun r hr ↦ ⟨by
      rw [show E₀ r = (-Real.pi / 6) / r by dsimp [E₀]; ring]
      exact hbd hr.1 (by linarith) (by linarith), by
      rw [show P₀ r = (2 * Real.pi) / r by dsimp [P₀]; push_cast; ring]
      exact hbd hr.1 (by linarith) (by linarith)⟩)
    (fun r hr ↦ ⟨by
      rw [(hE₀_d r hr).deriv, show Real.pi / (6 * r ^ 2) = (Real.pi / 6) / r ^ 2 by ring]
      exact hbd (by nlinarith [hr.1]) (by linarith) (by linarith), by
      rw [(hP₀_d r hr).deriv]; exact hbd (by nlinarith [hr.1]) (by linarith) (by linarith)⟩)
    (by dsimp only [τ]; norm_num) (by dsimp only [τ]; norm_num)
  have hdom32 : |τ * P₀ (3 / 2)| < 3 / 2 - τ * E₀ (3 / 2) := by
    dsimp only [τ, E₀, P₀]; push_cast; rw [abs_mul, show |(-1 : ℝ) / 100| = 1 / 100 by norm_num,
      abs_of_pos (by positivity : 0 < 2 * Real.pi * 1 / (3 / 2))]; linarith
  have hsub32 : τ ^ 2 * ((-Real.pi * 1 / 6) ^ 2 - (2 * Real.pi * ((1 : ℤ) : ℝ)) ^ 2) ≤
      (3 / 2 : ℝ) ^ 4 := by dsimp only [τ]; push_cast; nlinarith
  obtain ⟨hR_pos, _, _, _, _, _, _⟩ := ttbChar_satisfies_system hdom32
  obtain ⟨hE_ng, _, _⟩ := cft_nambu_goto_spectrum_eq (c_eff := 1) (R₀ := 3 / 2) (τ := τ) 1
    (by norm_num) hdom32 hsub32
  have hθ_ne : ttbCharRapidity τ (3 / 2) (E₀ (3 / 2)) (P₀ (3 / 2)) ≠ 0 :=
    ttbCharRapidity_ne_zero hdom32
      (by dsimp only [τ, P₀]; push_cast; exact mul_ne_zero (by norm_num) (by positivity))
  exact ⟨hmono, hinj, hR_pos, hθ_ne, hE_ng⟩

private lemma deriv_ofReal_mul_add (c d : ℂ) :
    deriv (fun u : ℝ ↦ c * (u : ℂ) + d) = fun _ ↦ c := funext fun s ↦ by
  simpa using (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c).add_const d).deriv
private lemma deriv_ofReal_mul (c : ℂ) : deriv (fun u : ℝ ↦ c * (u : ℂ)) = fun _ ↦ c := by
  simpa using deriv_ofReal_mul_add c 0
private lemma re_ofReal_mul' (b u : ℝ) : ((b : ℂ) * (u : ℂ)).re = b * u := by simp
private lemma re_ofReal_mul_I (b u : ℝ) : ((b : ℂ) * (u : ℂ) + I).re = b * u := by simp
private lemma deriv_scale_re_comp {a b c : ℝ} {g : ℝ → ℂ} (hre : ∀ u, (g u).re = b * u)
    (hc : a * b = c) :
    deriv ((fun z : ℂ ↦ ((a * z.re : ℝ) : ℂ)) ∘ g) = fun _ ↦ (c : ℂ) := by
  rw [show ((fun z : ℂ ↦ ((a * z.re : ℝ) : ℂ)) ∘ g) = fun u : ℝ ↦ (c : ℂ) * (u : ℂ) from
    funext fun u ↦ by dsimp; rw [hre u, ← hc]; push_cast; ring]; exact deriv_ofReal_mul _
private lemma deriv_mul_ofReal_comp {a b c : ℝ} {g : ℝ → ℂ}
    (hg : g = fun u : ℝ ↦ (b : ℂ) * (u : ℂ)) (hc : a * b = c) :
    deriv ((fun w : ℂ ↦ (a : ℂ) * w) ∘ g) = fun _ ↦ (c : ℂ) := by
  rw [show ((fun w : ℂ ↦ (a : ℂ) * w) ∘ g) = fun u : ℝ ↦ (c : ℂ) * (u : ℂ) from
    funext fun u ↦ by dsimp; rw [hg, ← hc]; push_cast; ring]; exact deriv_ofReal_mul _
private lemma witness_int_const {f : ℝ → ℂ} {c d : ℂ} (hf : deriv f = fun _ ↦ c) (h : c = d) :
    (∫ s in (0 : ℝ)..1, deriv f s) = d := by
  rw [hf, intervalIntegral.integral_const, sub_zero, one_smul, h]
private lemma witness_jac_eq_diag {t : ℝ} {T2c T2Barc dw dx1 dx2 : ℂ}
    (hΔ : ttbDelta t T2c T2Barc 0 ≠ 0)
    (h1 : (1 + 2 * (t : ℂ) * T2Barc) * dw = dx1) (h2 : (1 + 2 * (t : ℂ) * T2c) * dw = dx2) :
    ![dw, dw] = ttbJacobianT t T2c T2Barc 0 *ᵥ ![dx1, dx2] := by
  have hinv : ttbJacobianTInv t T2c T2Barc 0 *ᵥ ![dw, dw] = ![dx1, dx2] := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [ttbJacobianTInv_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  have hmul := congrArg (ttbJacobianT t T2c T2Barc 0 *ᵥ ·) hinv
  rwa [Matrix.mulVec_mulVec, ttbJacobianT_mul_inv hΔ, Matrix.one_mulVec] at hmul
private lemma pair_energy_const {M : ℝ} {c2 c2B d1 d2 : ℂ} {g1 g1B g2 g2B : ℝ → ℂ}
    (hg1 : deriv g1 = fun _ ↦ d1) (hg2B : deriv g2B = fun _ ↦ d2) :
    pairClassicalEnergy M (fun _ ↦ c2) (fun _ ↦ c2B) (fun _ ↦ 0) g1 g1B 0 1 g2 g2B 0 1 =
        ((M : ℂ) / 4) * (c2 * d1 + c2B * d2) ∧
      pairClassicalMomentum M (fun _ ↦ c2) (fun _ ↦ c2B) (fun _ ↦ 0) g1 g1B 0 1 g2 g2B 0 1 =
        ((M : ℂ) / 4) * (c2 * d1 - c2B * d2) := by
  simp only [pairClassicalEnergy_apply, pairClassicalMomentum_apply, pairChiralEnergy_apply,
    pairAntiChiralEnergy_apply, bivarFieldOneFormIntegral_apply, hg1, hg2B, zero_mul, add_zero,
    zero_add, intervalIntegral.integral_const, sub_zero, one_smul]; exact ⟨by ring, by ring⟩

/-- **Joint quantum–classical intended-domain non-vacuous witness** for
`deformed_ode_im_correspondence`: at `α = 3 / 2 > 1`, `M = 1`, `m = 1`, `k = 0`, `τ = -1 / 100`,
`D = [1, 3]`, and seed `R₀ = 2`, explicitly constructs a TTbar-deformed excited NLIE state
(shifted from `witnessCountingFun`) together with genuinely non-conjugate open contours in `(x, w)`
satisfying every hypothesis of `deformed_ode_im_correspondence` simultaneously, with `0 < P < E`,
nonzero rapidity `θ₀ ≠ 0`, and non-conjugate contours `γ₁Bar 1 ≠ conj (γ₁ 1)`. -/
theorem deformed_ode_im_joint_nonvacuous_witness :
    let α : ℝ := 3 / 2; let M : ℝ := 1; let m : ℝ := 1; let k : ℝ := 0; let τ : ℝ := -1 / 100
    let T : ℝ := Real.tan (Real.pi / (2 * α)); let t : ℝ := 1 / 800 * T
    let D : Set ℝ := Set.Icc 1 3; let R₀ : ℝ := 2
    let E₀_val : ℝ := Real.log 2 / (2 * Real.pi) * Real.sinh 1
    let P₀_val : ℝ := Real.log 2 / (2 * Real.pi) * (Real.cosh 1 - 1)
    let E₀ : ℝ → ℝ := fun _ ↦ E₀_val; let P₀ : ℝ → ℝ := fun _ ↦ P₀_val
    let R := ttbCharRadius τ R₀ E₀_val P₀_val; let θ₀ := ttbCharRapidity τ R₀ E₀_val P₀_val
    let E := ttbCharEnergy τ R₀ E₀_val P₀_val; let P := ttbCharMomentum τ R₀ E₀_val P₀_val
    let S : Set ℂ := {θ : ℂ | |θ.im| < Real.pi / 12}; let K : ℂ → ℂ := sgKernelComplex α
    let f₀ : ℂ → ℂ := witnessCountingFun α m R₀ k
    let C₁ : ℝ → ℂ := fun y ↦ witnessContour1 y + (θ₀ : ℂ)
    let C₂ : ℝ → ℂ := fun y ↦ witnessContour2 y + (θ₀ : ℂ)
    let f : ℂ → ℂ := fun θ ↦ f₀ (θ - (θ₀ : ℂ)); let L₀ : ℝ := 1 / 2 * M * T * R₀
    let L : ℝ := 1 / 2 * M * T * R
    let T2 : ℂ × ℂ → ℂ := fun _ ↦ ((2 * (E₀_val + P₀_val) / L₀ : ℝ) : ℂ)
    let T2Bar : ℂ × ℂ → ℂ := fun _ ↦ ((2 * (E₀_val - P₀_val) / L₀ : ℝ) : ℂ)
    let Θ0 : ℂ × ℂ → ℂ := fun _ ↦ 0
    let γ₁ : ℝ → ℂ := fun s ↦ ((L * Real.exp (2 * θ₀) : ℝ) : ℂ) * (s : ℂ) + I
    let γ₁Bar : ℝ → ℂ := fun s ↦ (L : ℂ) * (s : ℂ) + I; let γ₂ : ℝ → ℂ := fun s ↦ (L : ℂ) * (s : ℂ)
    let γ₂Bar : ℝ → ℂ := fun s ↦ ((L * Real.exp (-2 * θ₀) : ℝ) : ℂ) * (s : ℂ)
    let wMap : ℂ → ℂ := fun z ↦ (((L₀ / L * Real.exp (-θ₀)) * z.re : ℝ) : ℂ)
    let wBarMap : ℂ → ℂ := fun z ↦ (((L₀ / L * Real.exp θ₀) * z.re : ℝ) : ℂ)
    let E_q : ℝ := (nlieEnergy m C₁ C₂ f).re; let P_q : ℝ := (nlieMomentum m C₁ C₂ f).re
    let E_cl : ℝ := (pairClassicalEnergy M T2 T2Bar Θ0
      (wMap ∘ γ₁) (wBarMap ∘ γ₁Bar) 0 1 (wMap ∘ γ₂) (wBarMap ∘ γ₂Bar) 0 1).re
    let P_cl : ℝ := (pairClassicalMomentum M T2 T2Bar Θ0
      (wMap ∘ γ₁) (wBarMap ∘ γ₁Bar) 0 1 (wMap ∘ γ₂) (wBarMap ∘ γ₂Bar) 0 1).re
    1 < α ∧ M ≠ 0 ∧ 0 < R ∧ τ = ttbScaleParam α M t ∧ 0 < P ∧ P < E ∧ θ₀ ≠ 0 ∧
      γ₁Bar 1 ≠ conj (γ₁ 1) ∧ γ₂Bar 1 ≠ conj (γ₂ 1) ∧
      Set.InjOn (fun r ↦ ttbCharRadius τ r (E₀ r) (P₀ r)) D ∧
      IsNLIESolutionOn S (ttbDeformedKernel K m τ) (drivingTerm m R k) C₁ C₂ f ∧
      IsNLIESolutionOn ((fun θ ↦ θ - (Real.artanh (τ * P_q / (R + τ * E_q)) : ℂ)) '' S) K
        (drivingTerm m (Real.sqrt ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2)) k)
        witnessContour1 witnessContour2 f₀ ∧
      Real.sqrt ((R + τ * E_q) ^ 2 - (τ * P_q) ^ 2) = R₀ ∧ E_q = E_cl ∧ P_q = P_cl ∧
      E_q = E ∧ P_q = P := by
  intro α M m k τ T t D R₀ E₀_val P₀_val E₀ P₀ R θ₀ E P S K f₀ C₁ C₂ f L₀ L
    T2 T2Bar Θ0 γ₁ γ₁Bar γ₂ γ₂Bar wMap wBarMap E_q P_q E_cl P_cl
  have hτ_def : τ = -1 / 100 := rfl; have hT_def : T = Real.tan (Real.pi / (2 * (3 / 2 : ℝ))) := rfl
  have ht_def : t = 1 / 800 * T := rfl; have hR_def : R = ttbCharRadius τ 2 E₀_val P₀_val := rfl
  have hE₀_def : E₀_val = Real.log 2 / (2 * Real.pi) * Real.sinh 1 := rfl
  have hP₀_def : P₀_val = Real.log 2 / (2 * Real.pi) * (Real.cosh 1 - 1) := rfl
  have hθ_def : θ₀ = ttbCharRapidity τ 2 E₀_val P₀_val := rfl
  have hE_def : E = ttbCharEnergy τ 2 E₀_val P₀_val := rfl
  have hP_def : P = ttbCharMomentum τ 2 E₀_val P₀_val := rfl
  let c₀ : ℝ → ℂ := fun s ↦ (L₀ : ℂ) * (s : ℂ)
  let xMap : ℂ → ℂ := fun w ↦ ((R * Real.exp θ₀ / 2 : ℝ) : ℂ) * w
  let xBarMap : ℂ → ℂ := fun w ↦ ((R * Real.exp (-θ₀) / 2 : ℝ) : ℂ) * w
  have hT_pos : 0 < T := hT_def.symm ▸ Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
    (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num))
  have hT_eq : Real.tan (Real.pi / (2 * α)) = T := hT_def.symm
  have hτ : τ = ttbScaleParam α M t := by
    rw [ttbScaleParam_def, hT_eq, hτ_def, ht_def]; dsimp only [M]; field_simp [hT_pos.ne']; ring
  obtain ⟨_, hsol0, hK1_0, _, hC1_0, hS1_0, hC2_0, hS2_0, hE0, hP0, hP₀_pos', hP₀_lt'⟩ :=
    exists_nlie_excited_witness 1 2 0
  rw [one_mul] at hE0 hP0; rw [← hE₀_def] at hE0; rw [← hP₀_def] at hP0
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num)
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (2 : ℝ) < Real.exp 1)
  have hP₀_pos : 0 < P₀_val := hP₀_def.symm ▸ mul_pos (div_pos hlog2_pos (by positivity)) hP₀_pos'
  have hP₀_lt : P₀_val < E₀_val :=
    hP₀_def.symm ▸ hE₀_def.symm ▸ mul_lt_mul_of_pos_left hP₀_lt' (div_pos hlog2_pos (by positivity))
  have hE₀_lt1 : E₀_val < 1 := by
    have hsinh1 : Real.sinh 1 < 3 / 2 := by
      rw [Real.sinh_eq]; linarith [Real.exp_one_lt_d9, Real.exp_pos (-1 : ℝ)]
    rw [hE₀_def]; nlinarith [hsinh1, hP₀_pos'.trans hP₀_lt',
      (div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 6)).mpr
        (by linarith [Real.pi_gt_three] : Real.log 2 * 6 < 1 * (2 * Real.pi))]
  have hdom0 : |τ * P₀_val| < 2 - τ * E₀_val := by
    rw [hτ_def, abs_mul, show |(-1 : ℝ) / 100| = 1 / 100 by norm_num, abs_of_pos hP₀_pos]; nlinarith
  obtain ⟨hR_pos, h15m, h15p, h22p, h22m, hEb, hPb⟩ := ttbChar_satisfies_system hdom0
  rw [← hR_def] at hR_pos h15m h15p h22p h22m; rw [← hθ_def] at h15m h15p h22p h22m hEb hPb
  rw [← hE_def] at h15m h15p hEb; rw [← hP_def] at h15m h15p hPb
  have hex : Real.exp (-θ₀) * Real.exp θ₀ = 1 := by simp [Real.exp_neg]
  have hdom_q : |τ * P| < R + τ * E := abs_lt.mpr
    ⟨by linarith [mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos θ₀)],
      by linarith [mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos (-θ₀))]⟩
  have htanh : Real.tanh θ₀ = τ * P / (R + τ * E) := by
    rw [Real.tanh_eq_sinh_div_cosh,
      div_eq_div_iff (Real.cosh_pos θ₀).ne' (lt_of_le_of_lt (abs_nonneg _) hdom_q).ne',
      Real.sinh_eq, Real.cosh_eq]
    linear_combination (R + τ * E) * ((h15p - h15m) / 4) - (τ * P) * ((h15p + h15m) / 4)
  have hθ_eq : Real.artanh (τ * P / (R + τ * E)) = θ₀ := by rw [← htanh, Real.artanh_tanh]
  have hR₀_eq : Real.sqrt ((R + τ * E) ^ 2 - (τ * P) ^ 2) = 2 := by
    rw [show (R + τ * E) ^ 2 - (τ * P) ^ 2 = (2 : ℝ) ^ 2 by
      linear_combination -(R + τ * (E + P)) * h15m - (2 * Real.exp (-θ₀)) * h15p + 4 * hex,
      Real.sqrt_sq (by norm_num)]
  have hP_pos : 0 < P := by rw [hP_def, ttbCharMomentum_apply, ← hR_def]; positivity
  have hP_lt : P < E := by rw [hEb, hPb]; nlinarith [Real.cosh_sub_sinh θ₀, Real.exp_pos (-θ₀)]
  have hθ_ne : θ₀ ≠ 0 := hθ_def.symm ▸ ttbCharRapidity_ne_zero hdom0
    (mul_ne_zero (by rw [hτ_def]; norm_num) hP₀_pos.ne')
  have hinj : Set.InjOn (fun r ↦ ttbCharRadius τ r (E₀ r) (P₀ r)) D :=
    (injOn_ttbCharRadius_of_small_tau (a := 1) (b := 3) (τ := τ) (M₀ := 1) (M₁ := 0) zero_lt_one
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
      (fun _ _ ↦ ⟨(abs_of_pos (lt_trans hP₀_pos hP₀_lt)).trans_le hE₀_lt1.le,
        (abs_of_pos hP₀_pos).trans_le (hP₀_lt.trans hE₀_lt1).le⟩)
      (fun _ _ ↦ by simp) (by rw [hτ_def]; norm_num) (by norm_num)).2
  have hS_img : (fun θ ↦ θ - (θ₀ : ℂ)) '' S = S := by
    ext w; exact ⟨by rintro ⟨θ, hθ, rfl⟩; simpa [S] using hθ,
      fun hw ↦ ⟨w + (θ₀ : ℂ), by simpa [S] using hw, by ring⟩⟩
  have hqEP :=
    nlieEnergy_momentum_shiftContour 1 witnessContour1 witnessContour2 θ₀ f₀ hS1_0 hC1_0 hS2_0 hC2_0
  have hqE : nlieEnergy 1 C₁ C₂ f = ↑E := hqEP.1.trans (by rw [hE0, hP0, hEb]; push_cast; ring)
  have hqP : nlieMomentum 1 C₁ C₂ f = ↑P := hqEP.2.trans (by rw [hE0, hP0, hPb]; push_cast; ring)
  have hK1 : ∀ θ ∈ S, Integrable fun y ↦ deriv C₁ y * K (θ - C₁ y) * log (1 + exp (-f (C₁ y))) :=
    fun θ hθ ↦ by
      simpa only [C₁, f, deriv_add_const, add_sub_cancel_right, sub_add_eq_sub_sub_swap] using
        hK1_0 (θ - (θ₀ : ℂ)) (by simpa [S] using hθ)
  have hc2_z {g h : ℝ → ℂ} : Integrable fun y ↦ deriv C₂ y * g y * h y := by
    simp only [C₂, witnessContour2_def, deriv_const, zero_mul]; exact integrable_zero ℝ ℂ volume
  obtain ⟨hS1, hC1⟩ := integrable_shiftContour_of_shifted (C := witnessContour1) (C₀ := C₁)
    (θ₀ := -θ₀) (g := fun w ↦ log (1 + exp (-f₀ (w - (θ₀ : ℂ)))))
    (funext fun y ↦ by dsimp [C₁]; push_cast; ring)
    (by simpa only [Complex.ofReal_neg, sub_neg_eq_add, add_sub_cancel_right] using hC1_0)
    (by simpa only [Complex.ofReal_neg, sub_neg_eq_add, add_sub_cancel_right] using hS1_0)
  have hq_sol : IsNLIESolutionOn S (ttbDeformedKernel K 1 τ) (drivingTerm 1 R 0) C₁ C₂ f := by
    rw [isNLIESolutionOn_ttbDeformed_iff_shifted S K 1 R 0 τ C₁ C₂ E P f hqE hqP hdom_q hK1
      (fun _ _ ↦ hc2_z) hC1 hS1 hc2_z hc2_z, hR₀_eq, hθ_eq]
    exact (isNLIESolutionOn_shiftContour_iff S K (drivingTerm 1 2 0) witnessContour1
      witnessContour2 θ₀ f₀).mp (hS_img.symm ▸ hsol0)
  have hL₀_eq : L₀ = T := by dsimp [L₀, M, R₀]; ring
  have hL_eq : L = 1 / 2 * 1 * T * R := rfl; have hL_ne : L ≠ 0 := by dsimp [L, M]; positivity
  have hd_γ₁ : deriv γ₁ = fun _ ↦ ((L * Real.exp (2 * θ₀) : ℝ) : ℂ) := deriv_ofReal_mul_add _ _
  have hd_γ₁B : deriv γ₁Bar = fun _ ↦ (L : ℂ) := deriv_ofReal_mul_add _ _
  have hd_γ₂ : deriv γ₂ = fun _ ↦ (L : ℂ) := deriv_ofReal_mul _
  have hd_γ₂B : deriv γ₂Bar = fun _ ↦ ((L * Real.exp (-2 * θ₀) : ℝ) : ℂ) := deriv_ofReal_mul _
  have hd_wγ₁ : deriv (wMap ∘ γ₁) = fun _ ↦ ((L₀ * Real.exp θ₀ : ℝ) : ℂ) := deriv_scale_re_comp
    (re_ofReal_mul_I _) (by field_simp [hL_ne]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hd_wBγ₁B : deriv (wBarMap ∘ γ₁Bar) = fun _ ↦ ((L₀ * Real.exp θ₀ : ℝ) : ℂ) :=
    deriv_scale_re_comp (re_ofReal_mul_I _) (by field_simp [hL_ne])
  have hd_wγ₂ : deriv (wMap ∘ γ₂) = fun _ ↦ ((L₀ * Real.exp (-θ₀) : ℝ) : ℂ) :=
    deriv_scale_re_comp (re_ofReal_mul' _) (by field_simp [hL_ne])
  have hd_wBγ₂B : deriv (wBarMap ∘ γ₂Bar) = fun _ ↦ ((L₀ * Real.exp (-θ₀) : ℝ) : ℂ) :=
    deriv_scale_re_comp (re_ofReal_mul' _)
      (by field_simp [hL_ne]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hd_c₀ : deriv c₀ = fun _ ↦ (L₀ : ℂ) := deriv_ofReal_mul _
  have hd_xc₀ : deriv (xMap ∘ c₀) = fun _ ↦ ((L * Real.exp θ₀ : ℝ) : ℂ) :=
    deriv_mul_ofReal_comp rfl (by rw [hL₀_eq, hL_eq]; ring)
  have hd_xBc₀ : deriv (xBarMap ∘ c₀) = fun _ ↦ ((L * Real.exp (-θ₀) : ℝ) : ℂ) :=
    deriv_mul_ofReal_comp rfl (by rw [hL₀_eq, hL_eq]; ring)
  have hfac : 2 * t * (2 * (E₀_val + P₀_val) / L₀) = -τ * (E₀_val + P₀_val) / 2 := by
    rw [ht_def, hτ_def, hL₀_eq]; field_simp [hT_pos.ne']; ring
  have hfacB : 2 * t * (2 * (E₀_val - P₀_val) / L₀) = -τ * (E₀_val - P₀_val) / 2 := by
    rw [ht_def, hτ_def, hL₀_eq]; field_simp [hT_pos.ne']; ring
  have hΔ_ne : ttbDelta t (T2 (0, 0)) (T2Bar (0, 0)) (Θ0 (0, 0)) ≠ 0 := by
    rw [ttbDelta_apply]; dsimp only [T2, T2Bar, Θ0]; norm_cast
    simp only [mul_zero, add_zero, one_pow]
    rw [show 4 * t ^ 2 * (2 * (E₀_val + P₀_val) / L₀) * (2 * (E₀_val - P₀_val) / L₀) =
      (2 * t * (2 * (E₀_val + P₀_val) / L₀)) * (2 * t * (2 * (E₀_val - P₀_val) / L₀)) by ring,
      hfac, hfacB, hτ_def]; nlinarith only [hP₀_pos, hP₀_lt, hE₀_lt1]
  have h1p : (1 : ℝ) + 2 * t * (2 * (E₀_val - P₀_val) / L₀) = R * Real.exp θ₀ / 2 := by
    rw [hfacB, h22p]; ring
  have h1m : (1 : ℝ) + 2 * t * (2 * (E₀_val + P₀_val) / L₀) = R * Real.exp (-θ₀) / 2 := by
    rw [hfac, h22m]; ring
  have hjac₁ : ∀ s, ![deriv (wMap ∘ γ₁) s, deriv (wBarMap ∘ γ₁Bar) s] = ttbJacobianT t
      (T2 (0, 0)) (T2Bar (0, 0)) (Θ0 (0, 0)) *ᵥ ![deriv γ₁ s, deriv γ₁Bar s] := fun s ↦ by
    rw [hd_wγ₁, hd_wBγ₁B, hd_γ₁, hd_γ₁B]; refine witness_jac_eq_diag hΔ_ne ?_ ?_
    · dsimp only [T2Bar]; norm_cast; rw [h1p, hL₀_eq, hL_eq, two_mul, Real.exp_add]; ring
    · dsimp only [T2]; norm_cast; rw [h1m, hL₀_eq, hL_eq]
      linear_combination (1 / 2 : ℝ) * R * T * hex
  have hjac₂ : ∀ s, ![deriv (wMap ∘ γ₂) s, deriv (wBarMap ∘ γ₂Bar) s] = ttbJacobianT t
      (T2 (0, 0)) (T2Bar (0, 0)) (Θ0 (0, 0)) *ᵥ ![deriv γ₂ s, deriv γ₂Bar s] := fun s ↦ by
    rw [hd_wγ₂, hd_wBγ₂B, hd_γ₂, hd_γ₂B]; refine witness_jac_eq_diag hΔ_ne ?_ ?_
    · dsimp only [T2Bar]; norm_cast; rw [h1p, hL₀_eq, hL_eq]
      linear_combination (1 / 2 : ℝ) * R * T * hex
    · dsimp only [T2]; rw [show (-2 : ℝ) * θ₀ = -θ₀ + -θ₀ by ring, Real.exp_add]; norm_cast
      rw [h1m, hL₀_eq, hL_eq]; ring
  obtain ⟨hE_raw, hP_raw⟩ := pair_energy_const (M := M) hd_wγ₁ hd_wBγ₂B
  have hE_cl_c : pairClassicalEnergy M T2 T2Bar Θ0 (wMap ∘ γ₁) (wBarMap ∘ γ₁Bar) 0 1
      (wMap ∘ γ₂) (wBarMap ∘ γ₂Bar) 0 1 = (E : ℂ) := by
    rw [hE_raw, hEb, hL₀_eq]; dsimp only [M]; push_cast; field_simp [hT_pos.ne']
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.cosh_eq, Real.sinh_eq]; push_cast; ring
  have hP_cl_c : pairClassicalMomentum M T2 T2Bar Θ0 (wMap ∘ γ₁) (wBarMap ∘ γ₁Bar) 0 1
      (wMap ∘ γ₂) (wBarMap ∘ γ₂Bar) 0 1 = (P : ℂ) := by
    rw [hP_raw, hPb, hL₀_eq]; dsimp only [M]; push_cast; field_simp [hT_pos.ne']
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.cosh_eq, Real.sinh_eq]; push_cast; ring
  obtain ⟨hE0_raw, hP0_raw⟩ := pair_energy_const (M := M) hd_c₀ hd_c₀
  have hE_cl0 : (E₀_val : ℂ) = pairClassicalEnergy M T2 T2Bar Θ0 c₀ c₀ 0 1 c₀ c₀ 0 1 := by
    rw [hE0_raw, hL₀_eq]; dsimp only [M]; push_cast; field_simp [hT_pos.ne']; ring
  have hP_cl0 : (P₀_val : ℂ) = pairClassicalMomentum M T2 T2Bar Θ0 c₀ c₀ 0 1 c₀ c₀ 0 1 := by
    rw [hP0_raw, hL₀_eq]; dsimp only [M]; push_cast; field_simp [hT_pos.ne']; ring
  have hEq_re : E_q = E := by dsimp [E_q]; rw [hqE, Complex.ofReal_re]
  have hPq_re : P_q = P := by dsimp [P_q]; rw [hqP, Complex.ofReal_re]
  have hEcl_re : E_cl = E := by dsimp [E_cl]; rw [hE_cl_c, Complex.ofReal_re]
  have hPcl_re : P_cl = P := by dsimp [P_cl]; rw [hP_cl_c, Complex.ofReal_re]
  have hnc1 : γ₁Bar 1 ≠ conj (γ₁ 1) := fun heq ↦ by
    have him := congrArg Complex.im heq; dsimp only [γ₁, γ₁Bar] at him
    simp only [Complex.ofReal_one, mul_one, Complex.add_im, Complex.conj_im, Complex.ofReal_im,
      Complex.I_im] at him; linarith
  have hnc2 : γ₂Bar 1 ≠ conj (γ₂ 1) := fun heq ↦ by
    have hre := congrArg Complex.re heq; dsimp only [γ₂, γ₂Bar] at hre
    simp only [Complex.ofReal_one, mul_one, Complex.conj_ofReal, Complex.ofReal_re] at hre
    have hexp0 : -2 * θ₀ = 0 := Real.exp_injective
      ((mul_left_cancel₀ hL_ne (hre.trans (mul_one L).symm)).trans Real.exp_zero.symm)
    exact hθ_ne (by linarith)
  have hwc₀ : (∫ s in (0 : ℝ)..1, deriv c₀ s) =
      ((1 / 2 * M * Real.tan (Real.pi / (2 * α)) * R₀ : ℝ) : ℂ) := witness_int_const hd_c₀ rfl
  have hi_c₀ : IntervalIntegrable (deriv c₀) volume 0 1 := hd_c₀ ▸ intervalIntegrable_const
  have hθq : Real.artanh (τ * P_q / (R + τ * E_q)) = θ₀ := by rw [hEq_re, hPq_re, hθ_eq]
  have hwc : ∀ {g : ℝ → ℂ} {s : ℝ}, (deriv g = fun _ ↦ ((L₀ * s : ℝ) : ℂ)) →
      ((2 / Real.tan (Real.pi / (2 * α)) : ℝ) : ℂ) * (∫ u in (0 : ℝ)..1, deriv g u) =
        ((M * R₀ * s : ℝ) : ℂ) := fun hg ↦ by
    rw [witness_int_const hg rfl, hT_eq]; norm_cast; dsimp [L₀, M, R₀]; field_simp [hT_pos.ne']
  obtain ⟨hres_sol, hres_R, hres_E, hres_P⟩ := deformed_ode_im_correspondence (E_q0 := E₀)
    (P_q0 := P₀) (E_cl0 := E₀) (P_cl0 := P₀) (E_q := E_q) (P_q := P_q) (E_cl := E_cl)
    (P_cl := P_cl) (R₀_cl := R₀) (θ₀_cl := θ₀) (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1) (T2 := T2)
    (T2Bar := T2Bar) (Θ0 := Θ0) (wMap := wMap) (wBarMap := wBarMap) (γ₁ := γ₁) (γ₁Bar := γ₁Bar)
    (γ₂ := γ₂) (γ₂Bar := γ₂Bar) (c₁ := c₀) (c₁Bar := c₀) (c₂ := c₀) (c₂Bar := c₀)
    (by norm_num) (by norm_num) hR_pos hτ (fun _ _ ↦ ⟨rfl, rfl⟩) hinj
    (by rw [hEq_re, hPq_re]; exact hdom_q)
    (by rw [hEq_re, hPq_re, hR₀_eq]; exact ⟨by norm_num, by norm_num⟩) hq_sol (by rw [hEq_re, hqE])
    (by rw [hPq_re, hqP]) hK1 (fun _ _ ↦ hc2_z) hC1 hS1 hc2_z hc2_z
    (fun _ ↦ by dsimp [C₁]; rw [hθq]) (fun _ ↦ by dsimp [C₂]; rw [hθq])
    (fun _ ↦ by dsimp [f]; rw [hθq]) (by rw [hEq_re, hPq_re, hR₀_eq, hE0])
    (by rw [hEq_re, hPq_re, hR₀_eq, hP0]) ⟨by norm_num, by norm_num⟩
    (fun _ _ ↦ hΔ_ne) (fun s _ ↦ hjac₁ s)
    (hd_γ₁B ▸ intervalIntegrable_const)
    (by dsimp only [T2, T2Bar, Θ0]; rw [hd_γ₁, hd_γ₁B]; exact intervalIntegrable_const)
    (fun _ _ ↦ hΔ_ne) (fun s _ ↦ hjac₂ s) (hd_γ₂ ▸ intervalIntegrable_const)
    (by dsimp only [T2, T2Bar, Θ0]; rw [hd_γ₂, hd_γ₂B]; exact intervalIntegrable_const)
    (witness_int_const hd_γ₂ rfl) (witness_int_const hd_γ₁B rfl) (hwc hd_wγ₂) (hwc hd_wBγ₁B)
    (by rw [hEcl_re]; exact hE_cl_c.symm) (by rw [hPcl_re]; exact hP_cl_c.symm)
    (fun _ _ ↦ by rw [hd_xc₀, hd_c₀]; dsimp only [T2Bar, Θ0]; norm_cast; rw [show L₀ + 2 * t *
      (0 * L₀ + 2 * (E₀_val - P₀_val) / L₀ * L₀) = L₀ * (1 + 2 * t * (2 * (E₀_val - P₀_val) / L₀))
      by ring, h1p, hL₀_eq, hL_eq]; ring) hi_c₀
    (by dsimp only [T2Bar, Θ0]; rw [hd_c₀]; exact intervalIntegrable_const)
    (fun _ _ ↦ by rw [hd_xBc₀, hd_c₀]; dsimp only [T2, Θ0]; norm_cast; rw [show L₀ + 2 * t *
      (2 * (E₀_val + P₀_val) / L₀ * L₀ + 0 * L₀) = L₀ * (1 + 2 * t * (2 * (E₀_val + P₀_val) / L₀))
      by ring, h1m, hL₀_eq, hL_eq]; ring) hi_c₀
    (by dsimp only [T2, Θ0]; rw [hd_c₀]; exact intervalIntegrable_const) hwc₀ hwc₀
    (witness_int_const hd_xc₀ rfl) (witness_int_const hd_xBc₀ rfl) hE_cl0 hP_cl0
    (fun ht0 ↦ False.elim ((by rw [ht_def]; positivity : t ≠ 0) ht0))
  exact ⟨by norm_num, by norm_num, hR_pos, hτ, hP_pos, hP_lt, hθ_ne, hnc1, hnc2, hinj, hq_sol,
    hres_sol, hres_R, hres_E, hres_P, hEq_re, hPq_re⟩

end BurgersAndCorrespondence
end Papers.arxiv_2212_13957
