module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Me'meh, Ali Saraeb, "A New Proof For
   The Transformation Laws of Theta Functions", arXiv:2207.12806,
   https://arxiv.org/abs/2207.12806. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12806.ThetaFunctions
public import Papers.arxiv_2207_12806.Multipliers
public import Papers.arxiv_2207_12806.Theta1Transformation
public import Papers.arxiv_2207_12806.Theta3Transformation

import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Transformation Laws of $\theta_2$ and $\theta_4$ under $\Gamma(2)$ (Theorem 2)

This module completes the formalization of Theorem 2 of `arXiv:2207.12806` by proving the
$\Gamma(2)$ transformation laws for $\theta_2$ and $\theta_4$ from `theta3_gamma2_smul` via the
half-period shift bridges `theta2_eq_shift_theta3`, `theta4_eq_shift_theta3`, and lattice
quasi-periodicity `theta3_add_left_int_tau_add_int`, packaging the unified Theorem 2 conjunctions,
and verifying concrete non-vacuity examples for both Theorem 1 and Theorem 2.

## Main declarations

- `theta2Alpha`, `theta4Alpha`: phase factors for $\theta_2$ and $\theta_4$ in Theorem 2.
- `theta2_gamma2_smul`, `theta2_gamma2_smul_eq_div`: $\Gamma(2)$ transformation law for $\theta_2$.
- `theta4_gamma2_smul`, `theta4_gamma2_smul_eq_div`: $\Gamma(2)$ transformation law for $\theta_4$.
- `theorem2_gamma2_smul`, `theorem2_gamma2_smul_eq_div`: unified Theorem 2 for
  $\theta_2, \theta_3, \theta_4$.
- `theorem1_nonvacuity_example`, `theorem2_nonvacuity_example`: joint hypothesis satisfiability and
  concrete specializations of Theorems 1 and 2.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2207_12806

open scoped Real UpperHalfPlane MatrixGroups

/-! ### 1. Phase Factors `theta2Alpha` and `theta4Alpha` -/

/-- Phase factor $i^{(d - 1)(c/2 - 1) + c/2}$ in Theorem 2 for $\theta_2$. -/
noncomputable def theta2Alpha (A : SL(2, ℤ)) : ℂ :=
  Complex.I ^ ((A 1 1 - 1) * (A 1 0 / 2 - 1) + A 1 0 / 2)

/-- Definitional unfolding of `theta2Alpha`. -/
theorem theta2Alpha_def (A : SL(2, ℤ)) :
    theta2Alpha A =
      Complex.I ^ ((A 1 1 - 1) * (A 1 0 / 2 - 1) + A 1 0 / 2) := by
  rw [theta2Alpha]

/-- Phase factor $i^{(a - 1)(b/2 - 1) - b/2}$ in Theorem 2 for $\theta_4$. -/
noncomputable def theta4Alpha (A : SL(2, ℤ)) : ℂ :=
  Complex.I ^ ((A 0 0 - 1) * (A 0 1 / 2 - 1) - A 0 1 / 2)

/-- Definitional unfolding of `theta4Alpha`. -/
theorem theta4Alpha_def (A : SL(2, ℤ)) :
    theta4Alpha A =
      Complex.I ^ ((A 0 0 - 1) * (A 0 1 / 2 - 1) - A 0 1 / 2) := by
  rw [theta4Alpha]

/-! ### 2. Private Matrix, Exponential, and Phase-Factor Helpers -/

section PrivateHelpers

private lemma sl_det_eq_one (A : SL(2, ℤ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using A.det_coe

private lemma gamma2_entries {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2) :
    Odd (A 0 0) ∧ 2 ∣ A 0 1 ∧ 2 ∣ A 1 0 ∧ Odd (A 1 1) := by
  rw [CongruenceSubgroup.Gamma_mem] at hA
  have hodd : ∀ x : ℤ, (x : ZMod 2) = 1 → Odd x := fun x hx ↦ by
    have hz : ((x - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [hx, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 1) 2).mp hz
    exact ⟨k, by omega⟩
  refine ⟨hodd _ hA.1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hA.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hA.2.2.1, hodd _ hA.2.2.2⟩

private lemma coe_SL_smul (A : SL(2, ℤ)) (τ : ℍ) :
    ((A • τ : ℍ) : ℂ) =
      ((A 0 0 : ℂ) * (τ : ℂ) + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [algebraMap_int_eq, eq_intCast]

private lemma linear_im_pos {c d : ℤ} (hc : 0 < c) (τ : ℍ) :
    0 < ((c : ℂ) * (τ : ℂ) + (d : ℂ)).im := by
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, UpperHalfPlane.coe_im]
  exact mul_pos (Int.cast_pos.mpr hc) τ.im_pos

private lemma ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 :=
  fun h ↦ by simp [h] at hw

private lemma I_zpow_eq_exp (n : ℤ) :
    Complex.I ^ n = Complex.exp ((n : ℂ) * (Real.pi * Complex.I / 2)) := by
  have hI : Complex.I = Complex.exp (Real.pi * Complex.I / 2) := by
    rw [show Real.pi * Complex.I / 2 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  conv_lhs => rw [hI]
  rw [← Complex.exp_int_mul]

private lemma I_zpow_eq_of_four_dvd {m n : ℤ} (h : (4 : ℤ) ∣ m - n) :
    Complex.I ^ m = Complex.I ^ n := by
  obtain ⟨k, hk⟩ := h
  have hm : m = n + 4 * k := by omega
  rw [hm, zpow_add₀ Complex.I_ne_zero, zpow_mul]
  have h4 : Complex.I ^ (4 : ℤ) = 1 := by
    calc Complex.I ^ (4 : ℤ) = (Complex.I ^ 2) ^ (2 : ℤ) := by norm_num
      _ = (-1 : ℂ) ^ (2 : ℤ) := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  rw [h4, one_zpow, mul_one]

private lemma theta3Alpha_mul_I_zpow_theta2 {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma 2) :
    theta3Alpha A * Complex.I ^ (A 0 0 * (A 0 1 / 2)) = theta2Alpha A := by
  obtain ⟨_, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩ := gamma2_entries hA
  have hb_div : A 0 1 / 2 = b' := by rw [hb']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hc_div : A 1 0 / 2 = c' := by rw [hc']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [theta3Alpha_def, theta2Alpha_def, ← zpow_add₀ Complex.I_ne_zero]
  apply I_zpow_eq_of_four_dvd
  rw [hb_div, hc_div]
  refine ⟨d', ?_⟩
  rw [hd']
  ring

private lemma theta3Alpha_mul_I_zpow_theta4 {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma 2) :
    theta3Alpha A * Complex.I ^ ((A 1 0 / 2) * (A 1 1 - 2)) = theta4Alpha A := by
  obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩ := gamma2_entries hA
  have hdet := sl_det_eq_one A
  have had : a' + d' = 2 * (b' * c' - a' * d') := by
    rw [ha', hb', hc', hd'] at hdet
    ring_nf at hdet
    omega
  have hb_div : A 0 1 / 2 = b' := by rw [hb']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hc_div : A 1 0 / 2 = c' := by rw [hc']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [theta3Alpha_def, theta4Alpha_def, ← zpow_add₀ Complex.I_ne_zero]
  apply I_zpow_eq_of_four_dvd
  rw [hb_div, hc_div]
  refine ⟨c' * d' + b' * c' - a' * d' - a' * b', ?_⟩
  rw [ha', hd']
  linear_combination 2 * had

end PrivateHelpers

/-! ### 3. Theorem 2 for $\theta_2$ and $\theta_4$ -/

/-- **Theorem 2** (`arXiv:2207.12806`), transformation law for $\theta_2$ under
$A \in \Gamma(2)$ with $0 < A_{1,0}$ (in `UpperHalfPlane` action form). -/
theorem theta2_gamma2_smul {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2) (hc : 0 < A 1 0)
    (z : ℂ) (τ : ℍ) :
    theta2 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      theta2Alpha A * theta3Multiplier A * ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta2 z (τ : ℂ) := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩, _, _⟩ := gamma2_entries hA
  have hdet := sl_det_eq_one A
  have hn_div : A 0 1 / 2 = n := by rw [hn]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  let D : ℂ := (A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)
  have hD_im : 0 < D.im := linear_im_pos hc τ
  have hD0 : D ≠ 0 := ne_zero_of_im_pos hD_im
  let w : ℂ := z + ((A 0 0 : ℂ) * (τ : ℂ) + (A 0 1 : ℂ)) / 2
  have harg : z / D + ((A • τ : ℍ) : ℂ) / 2 = w / D := by
    rw [coe_SL_smul A τ]
    dsimp [w, D]
    ring
  have hw : w = z + (τ : ℂ) / 2 + (m : ℂ) * (τ : ℂ) + (n : ℂ) := by
    dsimp [w]
    rw [hm, hn]
    push_cast
    ring
  have hexp :
      (Real.pi * Complex.I * ((A • τ : ℍ) : ℂ) / 4 + Real.pi * Complex.I * (z / D)) +
          Real.pi * Complex.I * (A 1 0 : ℂ) * w ^ 2 / D +
          (-Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
            2 * Real.pi * Complex.I * (m : ℂ) * (z + (τ : ℂ) / 2)) =
        ((A 0 0 * (A 0 1 / 2) : ℤ) : ℂ) * (Real.pi * Complex.I / 2) +
          (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 / D +
            (Real.pi * Complex.I * (τ : ℂ) / 4 + Real.pi * Complex.I * z)) := by
    rw [coe_SL_smul A τ, hn_div]
    change (Real.pi * Complex.I * (((A 0 0 : ℂ) * (τ : ℂ) + (A 0 1 : ℂ)) / D) / 4 +
        Real.pi * Complex.I * (z / D)) +
        Real.pi * Complex.I * (A 1 0 : ℂ) * w ^ 2 / D +
        (-Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
          2 * Real.pi * Complex.I * (m : ℂ) * (z + (τ : ℂ) / 2)) = _
    have hdetC : (2 * (m : ℂ) + 1) * (A 1 1 : ℂ) - 2 * (n : ℂ) * (A 1 0 : ℂ) = 1 := by
      exact_mod_cast (by rw [← hm, ← hn]; exact hdet :
        (2 * m + 1) * A 1 1 - 2 * n * A 1 0 = 1)
    dsimp [w]
    field_simp [hD0]
    dsimp [D]
    rw [hm, hn]
    push_cast
    linear_combination
      -(4 * ((2 * (m : ℂ) + 1) * (τ : ℂ) + 2 * (n : ℂ) + 4 * z) * hdetC)
  have h3 : theta3 (w / D) ((A • τ : ℍ) : ℂ) =
      theta3Alpha A * theta3Multiplier A * D ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * w ^ 2 / D) *
        theta3 w (τ : ℂ) :=
    theta3_gamma2_smul hA hc w τ
  have hshift : theta3 w (τ : ℂ) =
      Complex.exp (-Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
          2 * Real.pi * Complex.I * (m : ℂ) * (z + (τ : ℂ) / 2)) *
        theta3 (z + (τ : ℂ) / 2) (τ : ℂ) := by
    rw [hw, theta3_add_left_int_tau_add_int]
  rw [theta2_eq_shift_theta3, harg]
  change Complex.exp (Real.pi * Complex.I * ((A • τ : ℍ) : ℂ) / 4 + Real.pi * Complex.I * (z / D)) *
      theta3 (w / D) ((A • τ : ℍ) : ℂ) = _
  rw [h3, hshift, theta2_eq_shift_theta3 z (τ : ℂ)]
  calc
    Complex.exp (Real.pi * Complex.I * ((A • τ : ℍ) : ℂ) / 4 + Real.pi * Complex.I * (z / D)) *
        (theta3Alpha A * theta3Multiplier A * D ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * w ^ 2 / D) *
          (Complex.exp (-Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
              2 * Real.pi * Complex.I * (m : ℂ) * (z + (τ : ℂ) / 2)) *
            theta3 (z + (τ : ℂ) / 2) (τ : ℂ)))
        = theta3Alpha A * theta3Multiplier A * D ^ (1 / 2 : ℂ) *
            (Complex.exp (Real.pi * Complex.I * ((A • τ : ℍ) : ℂ) / 4 +
                Real.pi * Complex.I * (z / D)) *
              Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * w ^ 2 / D) *
              Complex.exp (-Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
                2 * Real.pi * Complex.I * (m : ℂ) * (z + (τ : ℂ) / 2))) *
            theta3 (z + (τ : ℂ) / 2) (τ : ℂ) := by ring
    _ = (theta3Alpha A * Complex.I ^ (A 0 0 * (A 0 1 / 2))) * theta3Multiplier A *
          D ^ (1 / 2 : ℂ) * Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 / D) *
          (Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4 + Real.pi * Complex.I * z) *
            theta3 (z + (τ : ℂ) / 2) (τ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, hexp, Complex.exp_add, Complex.exp_add,
            ← I_zpow_eq_exp]
          ring
    _ = theta2Alpha A * theta3Multiplier A * D ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 / D) *
          (Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4 + Real.pi * Complex.I * z) *
            theta3 (z + (τ : ℂ) / 2) (τ : ℂ)) := by
          rw [theta3Alpha_mul_I_zpow_theta2 hA]

/-- **Theorem 2** (`arXiv:2207.12806`), explicit fractional-linear form for $\theta_2$ under
$A \in \Gamma(2)$ with $0 < A_{1,0}$. -/
theorem theta2_gamma2_smul_eq_div {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (hc : 0 < A 1 0) (z : ℂ) (τ : ℍ) :
    theta2 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)))
        (((A 0 0 : ℂ) * (τ : ℂ) + (A 0 1 : ℂ)) /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) =
      theta2Alpha A * theta3Multiplier A * ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta2 z (τ : ℂ) := by
  rw [← coe_SL_smul A τ]
  exact theta2_gamma2_smul hA hc z τ

/-- **Theorem 2** (`arXiv:2207.12806`), transformation law for $\theta_4$ under
$A \in \Gamma(2)$ with $0 < A_{1,0}$ (in `UpperHalfPlane` action form). -/
theorem theta4_gamma2_smul {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2) (hc : 0 < A 1 0)
    (z : ℂ) (τ : ℍ) :
    theta4 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      theta4Alpha A * theta3Multiplier A * ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta4 z (τ : ℂ) := by
  obtain ⟨_, _, ⟨m, hm⟩, ⟨n, hn⟩⟩ := gamma2_entries hA
  have hm_div : A 1 0 / 2 = m := by rw [hm]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  let D : ℂ := (A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)
  have hD_im : 0 < D.im := linear_im_pos hc τ
  have hD0 : D ≠ 0 := ne_zero_of_im_pos hD_im
  let w : ℂ := z + D / 2
  have harg : z / D + 1 / 2 = w / D := by
    dsimp [w]
    field_simp
  have hw : w = z + 1 / 2 + (m : ℂ) * (τ : ℂ) + (n : ℂ) := by
    dsimp [w, D]
    rw [hm, hn]
    push_cast
    ring
  have hexp :
      Real.pi * Complex.I * (A 1 0 : ℂ) * w ^ 2 / D +
          (-Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
            2 * Real.pi * Complex.I * (m : ℂ) * (z + 1 / 2)) =
        (((A 1 0 / 2) * (A 1 1 - 2) : ℤ) : ℂ) * (Real.pi * Complex.I / 2) +
          Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 / D := by
    rw [hm_div]
    dsimp [w]
    field_simp [hD0]
    dsimp [D]
    rw [hm]
    push_cast
    ring
  have h3 : theta3 (w / D) ((A • τ : ℍ) : ℂ) =
      theta3Alpha A * theta3Multiplier A * D ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * w ^ 2 / D) *
        theta3 w (τ : ℂ) :=
    theta3_gamma2_smul hA hc w τ
  have hshift : theta3 w (τ : ℂ) =
      Complex.exp (-Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
          2 * Real.pi * Complex.I * (m : ℂ) * (z + 1 / 2)) *
        theta3 (z + 1 / 2) (τ : ℂ) := by
    rw [hw, theta3_add_left_int_tau_add_int]
  rw [theta4_eq_shift_theta3, harg]
  change theta3 (w / D) ((A • τ : ℍ) : ℂ) = _
  rw [h3, hshift, theta4_eq_shift_theta3 z (τ : ℂ)]
  calc
    theta3Alpha A * theta3Multiplier A * D ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * w ^ 2 / D) *
        (Complex.exp (-Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
            2 * Real.pi * Complex.I * (m : ℂ) * (z + 1 / 2)) *
          theta3 (z + 1 / 2) (τ : ℂ))
        = theta3Alpha A * theta3Multiplier A * D ^ (1 / 2 : ℂ) *
            (Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * w ^ 2 / D) *
              Complex.exp (-Real.pi * Complex.I * (m : ℂ) ^ 2 * (τ : ℂ) -
                2 * Real.pi * Complex.I * (m : ℂ) * (z + 1 / 2))) *
            theta3 (z + 1 / 2) (τ : ℂ) := by ring
    _ = (theta3Alpha A * Complex.I ^ ((A 1 0 / 2) * (A 1 1 - 2))) * theta3Multiplier A *
          D ^ (1 / 2 : ℂ) * Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 / D) *
          theta3 (z + 1 / 2) (τ : ℂ) := by
          rw [← Complex.exp_add, hexp, Complex.exp_add, ← I_zpow_eq_exp]; ring
    _ = theta4Alpha A * theta3Multiplier A * D ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 / D) *
          theta3 (z + 1 / 2) (τ : ℂ) := by
          rw [theta3Alpha_mul_I_zpow_theta4 hA]

/-- **Theorem 2** (`arXiv:2207.12806`), explicit fractional-linear form for $\theta_4$ under
$A \in \Gamma(2)$ with $0 < A_{1,0}$. -/
theorem theta4_gamma2_smul_eq_div {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (hc : 0 < A 1 0) (z : ℂ) (τ : ℍ) :
    theta4 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)))
        (((A 0 0 : ℂ) * (τ : ℂ) + (A 0 1 : ℂ)) /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) =
      theta4Alpha A * theta3Multiplier A * ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta4 z (τ : ℂ) := by
  rw [← coe_SL_smul A τ]
  exact theta4_gamma2_smul hA hc z τ

/-! ### 4. Unified Theorem 2 and Non-Vacuity Examples -/

/-- **Theorem 2** (`arXiv:2207.12806`), unified statement for $\theta_2, \theta_3, \theta_4$
under $A \in \Gamma(2)$ with $0 < A_{1,0}$ (in `UpperHalfPlane` action form). -/
theorem theorem2_gamma2_smul {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (hc : 0 < A 1 0) (z : ℂ) (τ : ℍ) :
    (theta2 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      theta2Alpha A * theta3Multiplier A *
        ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta2 z (τ : ℂ)) ∧
    (theta3 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      theta3Alpha A * theta3Multiplier A *
        ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta3 z (τ : ℂ)) ∧
    (theta4 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      theta4Alpha A * theta3Multiplier A *
        ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta4 z (τ : ℂ)) :=
  ⟨theta2_gamma2_smul hA hc z τ, theta3_gamma2_smul hA hc z τ, theta4_gamma2_smul hA hc z τ⟩

/-- **Theorem 2** (`arXiv:2207.12806`), unified statement for $\theta_2, \theta_3, \theta_4$
under $A \in \Gamma(2)$ with $0 < A_{1,0}$ in explicit fractional-linear form. -/
theorem theorem2_gamma2_smul_eq_div {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (hc : 0 < A 1 0) (z : ℂ) (τ : ℍ) :
    (theta2 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)))
        (((A 0 0 : ℂ) * (τ : ℂ) + (A 0 1 : ℂ)) /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) =
      theta2Alpha A * theta3Multiplier A *
        ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta2 z (τ : ℂ)) ∧
    (theta3 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)))
        (((A 0 0 : ℂ) * (τ : ℂ) + (A 0 1 : ℂ)) /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) =
      theta3Alpha A * theta3Multiplier A *
        ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta3 z (τ : ℂ)) ∧
    (theta4 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)))
        (((A 0 0 : ℂ) * (τ : ℂ) + (A 0 1 : ℂ)) /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) =
      theta4Alpha A * theta3Multiplier A *
        ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta4 z (τ : ℂ)) :=
  ⟨theta2_gamma2_smul_eq_div hA hc z τ, theta3_gamma2_smul_eq_div hA hc z τ,
    theta4_gamma2_smul_eq_div hA hc z τ⟩

/-- Concrete non-vacuity check for Theorem 1: jointly verifies $0 < c$, $\mathrm{Odd}(c)$, and
$\mathrm{Odd}(d)$ at $A = S T = \begin{pmatrix} 0 & -1 \\ 1 & 1 \end{pmatrix}$ and specializes
both `theta1_SL_smul_of_odd_c` and `theta1_SL_smul_of_odd_d`. -/
theorem theorem1_nonvacuity_example (z : ℂ) (τ : ℍ) :
    let A : SL(2, ℤ) := ModularGroup.S * ModularGroup.T
    0 < A 1 0 ∧ Odd (A 1 0) ∧ Odd (A 1 1) ∧
      (theta1 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
        (jacobiSym (A 1 1) (A 1 0).natAbs : ℂ) * Complex.I ^ (((A 1 0) - 3) / 2) *
          Complex.exp (Real.pi * Complex.I / 4 * ((A 1 0 * (A 0 0 + A 1 1) : ℤ) : ℂ)) *
          (-Complex.I * ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
            ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
          theta1 z (τ : ℂ)) ∧
      (theta1 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
        (jacobiSym (A 1 0) (A 1 1).natAbs : ℂ) * Complex.exp (Real.pi * Complex.I / 4) *
          Complex.I ^ ((1 - (A 1 1)) / 2) *
          Complex.exp (Real.pi * Complex.I / 4 * ((A 1 1 * (A 0 1 - A 1 0) : ℤ) : ℂ)) *
          (-Complex.I * ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
            ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
          theta1 z (τ : ℂ)) := by
  dsimp only
  have h10 : (ModularGroup.S * ModularGroup.T) 1 0 = 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T,
      Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (ModularGroup.S * ModularGroup.T) 1 1 = 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T,
      Matrix.mul_apply, Fin.sum_univ_two]
  have hc : 0 < (ModularGroup.S * ModularGroup.T) 1 0 := by rw [h10]; norm_num
  have hoc : Odd ((ModularGroup.S * ModularGroup.T) 1 0) := by rw [h10]; exact odd_one
  have hod : Odd ((ModularGroup.S * ModularGroup.T) 1 1) := by rw [h11]; exact odd_one
  exact ⟨hc, hoc, hod, theta1_SL_smul_of_odd_c hc hoc z τ, theta1_SL_smul_of_odd_d hc hod z τ⟩

/-- Concrete non-vacuity check for Theorem 2: jointly verifies $A \in \Gamma(2)$ and $0 < A_{1,0}$
at both `ModularGroup.lowerShearTwo` and `lemma4CounterexampleMatrix`, and specializes
`theorem2_gamma2_smul` to both matrices. -/
theorem theorem2_nonvacuity_example (z : ℂ) (τ : ℍ) :
    let A₁ : SL(2, ℤ) := ModularGroup.lowerShearTwo
    let A₂ : SL(2, ℤ) := lemma4CounterexampleMatrix
    A₁ ∈ CongruenceSubgroup.Gamma 2 ∧ 0 < A₁ 1 0 ∧
      (theta2 (z / ((A₁ 1 0 : ℂ) * (τ : ℂ) + (A₁ 1 1 : ℂ))) ((A₁ • τ : ℍ) : ℂ) =
        theta2Alpha A₁ * theta3Multiplier A₁ *
          ((A₁ 1 0 : ℂ) * (τ : ℂ) + (A₁ 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A₁ 1 0 : ℂ) * z ^ 2 /
            ((A₁ 1 0 : ℂ) * (τ : ℂ) + (A₁ 1 1 : ℂ))) *
          theta2 z (τ : ℂ)) ∧
      (theta3 (z / ((A₁ 1 0 : ℂ) * (τ : ℂ) + (A₁ 1 1 : ℂ))) ((A₁ • τ : ℍ) : ℂ) =
        theta3Alpha A₁ * theta3Multiplier A₁ *
          ((A₁ 1 0 : ℂ) * (τ : ℂ) + (A₁ 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A₁ 1 0 : ℂ) * z ^ 2 /
            ((A₁ 1 0 : ℂ) * (τ : ℂ) + (A₁ 1 1 : ℂ))) *
          theta3 z (τ : ℂ)) ∧
      (theta4 (z / ((A₁ 1 0 : ℂ) * (τ : ℂ) + (A₁ 1 1 : ℂ))) ((A₁ • τ : ℍ) : ℂ) =
        theta4Alpha A₁ * theta3Multiplier A₁ *
          ((A₁ 1 0 : ℂ) * (τ : ℂ) + (A₁ 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A₁ 1 0 : ℂ) * z ^ 2 /
            ((A₁ 1 0 : ℂ) * (τ : ℂ) + (A₁ 1 1 : ℂ))) *
          theta4 z (τ : ℂ)) ∧
      A₂ ∈ CongruenceSubgroup.Gamma 2 ∧ 0 < A₂ 1 0 ∧
      (theta2 (z / ((A₂ 1 0 : ℂ) * (τ : ℂ) + (A₂ 1 1 : ℂ))) ((A₂ • τ : ℍ) : ℂ) =
        theta2Alpha A₂ * theta3Multiplier A₂ *
          ((A₂ 1 0 : ℂ) * (τ : ℂ) + (A₂ 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A₂ 1 0 : ℂ) * z ^ 2 /
            ((A₂ 1 0 : ℂ) * (τ : ℂ) + (A₂ 1 1 : ℂ))) *
          theta2 z (τ : ℂ)) ∧
      (theta3 (z / ((A₂ 1 0 : ℂ) * (τ : ℂ) + (A₂ 1 1 : ℂ))) ((A₂ • τ : ℍ) : ℂ) =
        theta3Alpha A₂ * theta3Multiplier A₂ *
          ((A₂ 1 0 : ℂ) * (τ : ℂ) + (A₂ 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A₂ 1 0 : ℂ) * z ^ 2 /
            ((A₂ 1 0 : ℂ) * (τ : ℂ) + (A₂ 1 1 : ℂ))) *
          theta3 z (τ : ℂ)) ∧
      (theta4 (z / ((A₂ 1 0 : ℂ) * (τ : ℂ) + (A₂ 1 1 : ℂ))) ((A₂ • τ : ℍ) : ℂ) =
        theta4Alpha A₂ * theta3Multiplier A₂ *
          ((A₂ 1 0 : ℂ) * (τ : ℂ) + (A₂ 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A₂ 1 0 : ℂ) * z ^ 2 /
            ((A₂ 1 0 : ℂ) * (τ : ℂ) + (A₂ 1 1 : ℂ))) *
          theta4 z (τ : ℂ)) := by
  dsimp only
  have h1_mem : ModularGroup.lowerShearTwo ∈ CongruenceSubgroup.Gamma 2 :=
    ModularGroup.lowerShearTwo_mem_Gamma_two
  have h1_c : 0 < ModularGroup.lowerShearTwo 1 0 := by
    simp [ModularGroup.coe_lowerShearTwo]
  have h2_mem : lemma4CounterexampleMatrix ∈ CongruenceSubgroup.Gamma 2 :=
    lemma4_counterexample.1
  have h2_c : 0 < lemma4CounterexampleMatrix 1 0 :=
    lemma4_counterexample.2.1
  obtain ⟨ht2_1, ht3_1, ht4_1⟩ := theorem2_gamma2_smul h1_mem h1_c z τ
  obtain ⟨ht2_2, ht3_2, ht4_2⟩ := theorem2_gamma2_smul h2_mem h2_c z τ
  exact ⟨h1_mem, h1_c, ht2_1, ht3_1, ht4_1, h2_mem, h2_c, ht2_2, ht3_2, ht4_2⟩

end Papers.arxiv_2207_12806
