module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lautzenheiser, "A Note on Fourier
   Eigenfunctions in Four Dimensions", arXiv:2208.14534, https://arxiv.org/abs/2208.14534.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.SlashInvariantForms
public import Papers.arxiv_2208_14534.ThetaAndDiscriminant

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Weakly Holomorphic Modular Form $\varphi \in M_0^!(\Gamma(2))$

This module formalizes the weakly holomorphic modular form
$$\varphi(z) = \frac{\Theta_4(z)^{12} (\Theta_3(z)^{12} + \Theta_2(z)^{12})}{\Delta(z)}$$
and its modular, conjugation, positivity, and asymptotic $q$-expansion properties from Section 2
of Daniel Lautzenheiser's *A Note on Fourier Eigenfunctions in Four Dimensions*
(`arXiv:2208.14534`).

## Main declarations

- `Papers.«arxiv-2208.14534».phi`, `phi_def`, `phiUHP`, `phiUHP_def`, `differentiableAt_phi`,
  `differentiableOn_phi`
- Functional equations and symmetries: `phi_add_one`, `phi_neg_one_div`, `phi_add_two`,
  `phi_sub_two`, `phi_add_one_sub_phi`, `phi_functional_eq_d4`, `phi_functional_eq_modified`,
  `functional_eq_modified_of_main`
- Conjugation symmetry and imaginary-axis positivity: `theta2_neg_conj`, `theta3_neg_conj`,
  `theta4_neg_conj`, `discriminantC_neg_conj`, `phi_neg_conj`, `phi_I_mul_pos`, `phi_I_mul_im`,
  `phi_I_mul_re_pos`
- $\Gamma(2)$ generation and weight-0 slash invariance: `gamma2T`, `gamma2L`,
  `gamma2T_mem_Gamma_two`, `gamma2L_mem_Gamma_two`, `neg_one_mem_Gamma_two`,
  `Gamma_two_eq_closure`, `phiUHP_smul_gamma2T`, `phiUHP_smul_gamma2L`, `phiUHP_smul_neg_one`,
  `phiUHP_smul_Gamma_two`, `phiSlashInvariantForm`, `phiSlashInvariantForm_apply`
- Quantitative and asymptotic $q$-expansions and analytic bounds:
  `norm_phi_sub_qExpansion_le`, `norm_phi_neg_one_div_sub_qExpansion_le`,
  `phi_qExpansion_isBigO`, `phi_neg_one_div_qExpansion_isBigO`,
  `norm_phi_sub_exp_add_24_le`, `norm_phi_neg_one_div_le`, `norm_phi_add_one_sub_phi_le`,
  `norm_phi_I_mul_le_of_le_one`, `norm_phi_le_exp_of_one_le_im`,
  `phi_I_mul_isBigO_exp_atTop`, `phi_I_mul_isBigO_exp_nhdsWithin_zero`

## Source correspondence

- `modularv4.tex`, Section 2, Eq. (1)–(3) and proof of Proposition
  (modular equations, $\Gamma(2)$ generation and invariance, $q$-expansions, and positivity).
-/

public section

open Complex Filter Set Topology
open scoped MatrixGroups ModularForm Real UpperHalfPlane

namespace Papers.arxiv_2208_14534

/-! ### 1. Definition and Holomorphy of $\varphi$ -/

/-- The weakly holomorphic weight-0 modular form for $\Gamma(2)$ defined by
$\varphi(z) = \Theta_4(z)^{12} (\Theta_3(z)^{12} + \Theta_2(z)^{12}) / \Delta(z)$. -/
noncomputable def phi (z : ℂ) : ℂ :=
  theta4 z ^ 12 * (theta3 z ^ 12 + theta2 z ^ 12) / discriminantC z

/-- Definitional unfolding of `phi`. -/
lemma phi_def (z : ℂ) :
    phi z = theta4 z ^ 12 * (theta3 z ^ 12 + theta2 z ^ 12) / discriminantC z := by
  rfl

attribute [irreducible] phi

/-- Restriction of `phi` to the upper half-plane `ℍ`. -/
noncomputable def phiUHP (z : ℍ) : ℂ := phi z

/-- Definitional unfolding of `phiUHP`. -/
lemma phiUHP_def (z : ℍ) : phiUHP z = phi z := by rfl

/-- Complex differentiability of `phi` at any point in the upper half-plane. -/
theorem differentiableAt_phi {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ phi z := by
  have hfun : phi = fun w : ℂ ↦
      theta4 w ^ 12 * (theta3 w ^ 12 + theta2 w ^ 12) / discriminantC w := funext phi_def
  rw [hfun]
  exact (((differentiableAt_theta4 hz).pow 12).mul
    (((differentiableAt_theta3 hz).pow 12).add ((differentiableAt_theta2 hz).pow 12))).div
    (differentiableAt_discriminantC hz) (discriminantC_ne_zero hz)

/-- `phi` is holomorphic on the upper half-plane $\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$. -/
theorem differentiableOn_phi : DifferentiableOn ℂ phi {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (differentiableAt_phi hz).differentiableWithinAt

/-! ### 2. Functional Equations, Conjugation Symmetry, and Positivity -/

private lemma im_neg_one_div_pos {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  let w : ℍ := ⟨z, hz⟩
  rw [show (-1 / z : ℂ) = (-(w : ℂ))⁻¹ by ring]
  exact w.im_inv_neg_coe_pos

private lemma ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ 0 := by
  intro h; rw [h, zero_im] at hz; exact lt_irrefl 0 hz

/-- Under $z \mapsto z + 1$,
$\varphi(z + 1) = \Theta_3(z)^{12} (\Theta_4(z)^{12} - \Theta_2(z)^{12}) / \Delta(z)$. -/
theorem phi_add_one {z : ℂ} (hz : 0 < z.im) :
    phi (z + 1) = theta3 z ^ 12 * (theta4 z ^ 12 - theta2 z ^ 12) / discriminantC z := by
  rw [phi_def, theta4_add_one_pow_twelve, theta3_add_one_pow_twelve,
    theta2_add_one_pow_twelve, discriminantC_add_one hz]
  ring

/-- Under $z \mapsto -1/z$,
$\varphi(-1/z) = \Theta_2(z)^{12} (\Theta_3(z)^{12} + \Theta_4(z)^{12}) / \Delta(z)$. -/
theorem phi_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    phi (-1 / z) = theta2 z ^ 12 * (theta3 z ^ 12 + theta4 z ^ 12) / discriminantC z := by
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  have hΔ : discriminantC z ≠ 0 := discriminantC_ne_zero hz
  rw [phi_def, theta4_neg_one_div_pow_twelve hz, theta3_neg_one_div_pow_twelve hz,
    theta2_neg_one_div_pow_twelve hz, discriminantC_neg_one_div hz]
  field_simp [hz0, hΔ]
  ring

/-- Periodicity $\varphi(z + 2) = \varphi(z)$ for $\mathrm{Im}(z) > 0$. -/
theorem phi_add_two {z : ℂ} (hz : 0 < z.im) : phi (z + 2) = phi z := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  rw [show z + 2 = (z + 1) + 1 by ring, phi_add_one hz1, theta3_add_one_pow_twelve,
    theta4_add_one_pow_twelve, theta2_add_one_pow_twelve, discriminantC_add_one hz, phi_def]
  ring

/-- Periodicity $\varphi(z - 2) = \varphi(z)$ for $\mathrm{Im}(z) > 0$. -/
theorem phi_sub_two {z : ℂ} (hz : 0 < z.im) : phi (z - 2) = phi z := by
  have hz2 : 0 < (z - 2).im := by simpa using hz
  have h := phi_add_two hz2
  rw [show z - 2 + 2 = z by ring] at h
  exact h.symm

/-- Main functional equation for $d = 4$:
$\varphi(z + 1) - \varphi(z) = -\varphi(-1/z)$ for $\mathrm{Im}(z) > 0$. -/
theorem phi_add_one_sub_phi {z : ℂ} (hz : 0 < z.im) :
    phi (z + 1) - phi z = -phi (-1 / z) := by
  rw [phi_add_one hz, phi_def, phi_neg_one_div hz]
  ring

/-- Functional equation for $\varphi$ in dimension $d = 4$:
$\varphi(z + 1) - \varphi(z) = \varphi(-1/z) i^{-2} z^0$. -/
theorem phi_functional_eq_d4 {z : ℂ} (hz : 0 < z.im) :
    phi (z + 1) - phi z = phi (-1 / z) * Complex.I ^ (-2 : ℤ) * z ^ (0 : ℤ) := by
  have hI : Complex.I ^ (-2 : ℤ) = (-1 : ℂ) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, Complex.I_sq, inv_neg,
      inv_one]
  rw [hI, zpow_zero, mul_one, mul_neg_one, phi_add_one_sub_phi hz]

/-- General algebraic deduction: for any even dimension $d$, the main functional equation
$f(z + 1) - f(z) = f(-1/z) i^{-d/2} z^{d/2 - 2}$ on the upper half-plane implies the modified
functional equation $f(z + 1) = f(-1/z + 1) i^{-d/2} z^{d/2 - 2}$. -/
theorem functional_eq_modified_of_main {f : ℂ → ℂ} {d : ℕ} (hd : Even d)
    (hmain : ∀ z : ℂ, 0 < z.im →
      f (z + 1) - f z =
        f (-1 / z) * (Complex.I : ℂ) ^ (-(d / 2 : ℤ)) * z ^ ((d / 2 : ℤ) - 2))
    {z : ℂ} (hz : 0 < z.im) :
    f (z + 1) =
      f (-1 / z + 1) * (Complex.I : ℂ) ^ (-(d / 2 : ℤ)) * z ^ ((d / 2 : ℤ) - 2) := by
  obtain ⟨k, rfl⟩ := hd
  have hk : ((k + k : ℕ) : ℤ) / 2 = (k : ℤ) := by omega
  have hz0 : z ≠ 0 := ne_zero_of_im_pos hz
  have hz' : 0 < (-1 / z).im := im_neg_one_div_pos hz
  have h1 := hmain z hz
  have h2 := hmain (-1 / z) hz'
  rw [hk] at h1 h2 ⊢
  have hinv : (-1 : ℂ) / (-1 / z) = z := by field_simp [hz0]
  rw [hinv] at h2
  have hfactor :
      ((Complex.I : ℂ) ^ (-(k : ℤ)) * (-1 / z) ^ ((k : ℤ) - 2)) *
        ((Complex.I : ℂ) ^ (-(k : ℤ)) * z ^ ((k : ℤ) - 2)) = 1 := by
    have hI2 : (Complex.I : ℂ) ^ (-(k : ℤ)) * (Complex.I : ℂ) ^ (-(k : ℤ)) =
        (-1 : ℂ) ^ (-(k : ℤ)) := by
      rw [← mul_zpow, ← sq, Complex.I_sq]
    have hzpow : (-1 / z) ^ ((k : ℤ) - 2) * z ^ ((k : ℤ) - 2) = (-1 : ℂ) ^ ((k : ℤ) - 2) := by
      rw [← mul_zpow, show (-1 / z) * z = -1 by field_simp [hz0]]
    calc ((Complex.I : ℂ) ^ (-(k : ℤ)) * (-1 / z) ^ ((k : ℤ) - 2)) *
          ((Complex.I : ℂ) ^ (-(k : ℤ)) * z ^ ((k : ℤ) - 2))
        = ((Complex.I : ℂ) ^ (-(k : ℤ)) * (Complex.I : ℂ) ^ (-(k : ℤ))) *
            ((-1 / z) ^ ((k : ℤ) - 2) * z ^ ((k : ℤ) - 2)) := by ring
      _ = (-1 : ℂ) ^ (-(k : ℤ)) * (-1 : ℂ) ^ ((k : ℤ) - 2) := by rw [hI2, hzpow]
      _ = (-1 : ℂ) ^ (-(k : ℤ) + ((k : ℤ) - 2)) := by
            rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      _ = (-1 : ℂ) ^ (-2 : ℤ) := by congr 1; ring
      _ = 1 := by norm_num
  have hfz : f z = (f (-1 / z + 1) - f (-1 / z)) *
      (Complex.I : ℂ) ^ (-(k : ℤ)) * z ^ ((k : ℤ) - 2) := by
    calc f z = f z * (((Complex.I : ℂ) ^ (-(k : ℤ)) * (-1 / z) ^ ((k : ℤ) - 2)) *
          ((Complex.I : ℂ) ^ (-(k : ℤ)) * z ^ ((k : ℤ) - 2))) := by rw [hfactor, mul_one]
      _ = (f z * (Complex.I : ℂ) ^ (-(k : ℤ)) * (-1 / z) ^ ((k : ℤ) - 2)) *
          (Complex.I : ℂ) ^ (-(k : ℤ)) * z ^ ((k : ℤ) - 2) := by ring
      _ = (f (-1 / z + 1) - f (-1 / z)) *
          (Complex.I : ℂ) ^ (-(k : ℤ)) * z ^ ((k : ℤ) - 2) := by rw [← h2]
  linear_combination h1 + hfz

/-- Modified functional equation for $d = 4$:
$\varphi(z + 1) = -\varphi(-1/z + 1)$ for $\mathrm{Im}(z) > 0$. -/
theorem phi_functional_eq_modified {z : ℂ} (hz : 0 < z.im) :
    phi (z + 1) = -phi (-1 / z + 1) := by
  have h := functional_eq_modified_of_main (d := 4) ⟨2, rfl⟩ (fun w hw ↦ by
    simpa using phi_functional_eq_d4 hw) hz
  have hI : Complex.I ^ (-2 : ℤ) = (-1 : ℂ) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, Complex.I_sq, inv_neg,
      inv_one]
  simpa [hI] using h

private lemma qParam_neg_conj (z : ℂ) : qParam (-starRingEnd ℂ z) = starRingEnd ℂ (qParam z) := by
  rw [qParam_def, qParam_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat, mul_assoc]

/-- Conjugation symmetry $\Theta_2(-\bar{z}) = \overline{\Theta_2(z)}$. -/
theorem theta2_neg_conj (z : ℂ) :
    theta2 (-starRingEnd ℂ z) = starRingEnd ℂ (theta2 z) := by
  rw [theta2_def, theta2_def, map_mul, ← Complex.exp_conj, jacobiTheta₂_conj]
  have h1 : (Real.pi : ℂ) * Complex.I * (-starRingEnd ℂ z) / 4 =
      starRingEnd ℂ ((Real.pi : ℂ) * Complex.I * z / 4) := by
    simp [map_ofNat, mul_assoc]
  have h2 : (-starRingEnd ℂ z) / 2 = -(starRingEnd ℂ (z / 2)) := by
    simp [map_ofNat, neg_div]
  rw [h1, h2, jacobiTheta₂_neg_left]

/-- Conjugation symmetry $\Theta_3(-\bar{z}) = \overline{\Theta_3(z)}$. -/
theorem theta3_neg_conj (z : ℂ) :
    theta3 (-starRingEnd ℂ z) = starRingEnd ℂ (theta3 z) := by
  rw [theta3_def, theta3_def, jacobiTheta₂_conj, map_zero]

/-- Conjugation symmetry $\Theta_4(-\bar{z}) = \overline{\Theta_4(z)}$. -/
theorem theta4_neg_conj (z : ℂ) :
    theta4 (-starRingEnd ℂ z) = starRingEnd ℂ (theta4 z) := by
  rw [theta4_def, theta4_def, jacobiTheta₂_conj]
  have hhalf : starRingEnd ℂ ((1 : ℂ) / 2) = 1 / 2 := by simp [map_ofNat]
  rw [hhalf]

/-- Conjugation symmetry $\Delta(-\bar{z}) = \overline{\Delta(z)}$ for $\mathrm{Im}(z) > 0$. -/
theorem discriminantC_neg_conj {z : ℂ} (hz : 0 < z.im) :
    discriminantC (-starRingEnd ℂ z) = starRingEnd ℂ (discriminantC z) := by
  have hz' : 0 < (-starRingEnd ℂ z).im := by simpa using hz
  rw [discriminantC_of_im_pos hz', discriminantC_of_im_pos hz]
  let w : ℍ := ⟨z, hz⟩
  let w' : ℍ := ⟨-starRingEnd ℂ z, hz'⟩
  have hsum : HasSum
      (fun n ↦ (ModularForm.ramanujanTau n : ℂ) * Function.Periodic.qParam 1 (w : ℂ) ^ n)
      (ModularForm.discriminant w) := discriminant_hasSum_ramanujanTau w
  have hsum' : HasSum
      (fun n ↦ (ModularForm.ramanujanTau n : ℂ) * Function.Periodic.qParam 1 (w' : ℂ) ^ n)
      (ModularForm.discriminant w') := discriminant_hasSum_ramanujanTau w'
  have hconj : HasSum
      (fun n ↦ starRingEnd ℂ
        ((ModularForm.ramanujanTau n : ℂ) * Function.Periodic.qParam 1 (w : ℂ) ^ n))
      (starRingEnd ℂ (ModularForm.discriminant w)) :=
    hsum.map (starRingEnd ℂ) Complex.continuous_conj
  refine hsum'.unique (hconj.congr_fun fun n ↦ ?_)
  have hq : Function.Periodic.qParam 1 (w' : ℂ) =
      starRingEnd ℂ (Function.Periodic.qParam 1 (w : ℂ)) := by
    rw [← qParam_eq_periodic_qParam, ← qParam_eq_periodic_qParam]
    exact qParam_neg_conj z
  rw [map_mul, map_pow, map_intCast, hq]

/-- Conjugation symmetry $\varphi(-\bar{z}) = \overline{\varphi(z)}$ for $\mathrm{Im}(z) > 0$. -/
theorem phi_neg_conj {z : ℂ} (hz : 0 < z.im) :
    phi (-starRingEnd ℂ z) = starRingEnd ℂ (phi z) := by
  rw [phi_def, phi_def, theta4_neg_conj, theta3_neg_conj, theta2_neg_conj,
    discriminantC_neg_conj hz]
  simp

/-- For every $t > 0$, $\varphi(i t)$ is a strictly positive real number. -/
theorem phi_I_mul_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ phi (Complex.I * t) = r := by
  obtain ⟨r2, hr2, h2⟩ := theta2_I_mul_pos ht
  obtain ⟨r3, hr3, h3⟩ := theta3_I_mul_pos ht
  obtain ⟨r4, hr4, h4⟩ := theta4_I_mul_pos ht
  obtain ⟨rΔ, hrΔ, hΔ⟩ := discriminantC_I_mul_pos ht
  refine ⟨r4 ^ 12 * (r3 ^ 12 + r2 ^ 12) / rΔ, by positivity, ?_⟩
  rw [phi_def, h2, h3, h4, hΔ]
  push_cast
  rfl

/-- For every $t > 0$, $\mathrm{Im}(\varphi(i t)) = 0$. -/
theorem phi_I_mul_im {t : ℝ} (ht : 0 < t) : (phi (Complex.I * t)).im = 0 := by
  obtain ⟨r, _, hr⟩ := phi_I_mul_pos ht
  rw [hr]
  rfl

/-- For every $t > 0$, $\mathrm{Re}(\varphi(i t)) > 0$. -/
theorem phi_I_mul_re_pos {t : ℝ} (ht : 0 < t) : 0 < (phi (Complex.I * t)).re := by
  obtain ⟨r, hr, h⟩ := phi_I_mul_pos ht
  rw [h]
  exact hr

/-! ### 3. Generators of $\Gamma(2)$ and Weight-0 Slash Invariance -/

/-- Upper-triangular shear generator $\begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ of
$\Gamma(2)$. -/
def gamma2T : SL(2, ℤ) := ⟨!![1, 2; 0, 1], by decide⟩

/-- Lower-triangular shear generator $\begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$ of
$\Gamma(2)$. -/
def gamma2L : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩

/-- Definitional matrix entries of `gamma2T`. -/
lemma gamma2T_def : (gamma2T : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 0, 1] := by rfl

/-- Definitional matrix entries of `gamma2L`. -/
lemma gamma2L_def : (gamma2L : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := by rfl

@[simp]
lemma gamma2T_apply_00 : gamma2T 0 0 = 1 := by rfl

@[simp]
lemma gamma2T_apply_01 : gamma2T 0 1 = 2 := by rfl

@[simp]
lemma gamma2T_apply_10 : gamma2T 1 0 = 0 := by rfl

@[simp]
lemma gamma2T_apply_11 : gamma2T 1 1 = 1 := by rfl

@[simp]
lemma gamma2L_apply_00 : gamma2L 0 0 = 1 := by rfl

@[simp]
lemma gamma2L_apply_01 : gamma2L 0 1 = 0 := by rfl

@[simp]
lemma gamma2L_apply_10 : gamma2L 1 0 = 2 := by rfl

@[simp]
lemma gamma2L_apply_11 : gamma2L 1 1 = 1 := by rfl

/-- `gamma2T ∈ Γ(2)`. -/
theorem gamma2T_mem_Gamma_two : gamma2T ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide

/-- `gamma2L ∈ Γ(2)`. -/
theorem gamma2L_mem_Gamma_two : gamma2L ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide

/-- `-1 ∈ Γ(2)`. -/
theorem neg_one_mem_Gamma_two : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  decide

private lemma gamma2T_zpow_coe (k : ℤ) :
    ((gamma2T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2 * k; 0, 1] := by
  have hnat (n : ℕ) :
      ((gamma2T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2 * (n : ℤ); 0, 1] := by
    induction n with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, gamma2T_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  cases k with
  | ofNat n =>
    simpa using hnat n
  | negSucc n =>
    have hinv : gamma2T ^ Int.negSucc n = (gamma2T ^ (n + 1))⁻¹ := zpow_negSucc _ _
    rw [hinv]
    let M : SL(2, ℤ) := ⟨!![1, -(2 * ((n + 1 : ℕ) : ℤ)); 0, 1], by
      rw [Matrix.det_fin_two]; norm_num⟩
    have hmul : (gamma2T ^ (n + 1) : SL(2, ℤ)) * M = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, hnat (n + 1), Matrix.SpecialLinearGroup.coe_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    have heq := eq_inv_of_mul_eq_one_right hmul
    rw [← heq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Int.negSucc_eq]
    ring

private lemma gamma2L_zpow_coe (k : ℤ) :
    ((gamma2L ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2 * k, 1] := by
  have hnat (n : ℕ) :
      ((gamma2L ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2 * (n : ℤ), 1] := by
    induction n with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, gamma2L_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  cases k with
  | ofNat n =>
    simpa using hnat n
  | negSucc n =>
    have hinv : gamma2L ^ Int.negSucc n = (gamma2L ^ (n + 1))⁻¹ := zpow_negSucc _ _
    rw [hinv]
    let M : SL(2, ℤ) := ⟨!![1, 0; -(2 * ((n + 1 : ℕ) : ℤ)), 1], by
      rw [Matrix.det_fin_two]; norm_num⟩
    have hmul : (gamma2L ^ (n + 1) : SL(2, ℤ)) * M = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, hnat (n + 1), Matrix.SpecialLinearGroup.coe_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    have heq := eq_inv_of_mul_eq_one_right hmul
    rw [← heq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Int.negSucc_eq]
    ring

private lemma exists_shift_lt_of_parity {x y : ℤ} (hy : y ≠ 0)
    (hodd : ¬ (2 : ℤ) ∣ (x - y)) :
    ∃ q : ℤ, (x - 2 * q * y).natAbs < y.natAbs := by
  let m : ℤ := 2 * |y|
  have hm_pos : 0 < m := by positivity
  let r : ℤ := x % m
  have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hm_pos)
  have hrm : r < m := Int.emod_lt_of_pos x hm_pos
  have hdiv : x = (x / m) * m + r := by
    have := Int.mul_ediv_add_emod x m
    linarith
  have hr_ne_y : r ≠ |y| := by
    intro hreq
    apply hodd
    have h1 : x - |y| = 2 * ((x / m) * |y|) := by
      calc x - |y| = (x / m) * (2 * |y|) + r - |y| := by rw [← hdiv]
        _ = 2 * ((x / m) * |y|) := by rw [hreq]; ring
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at h1
      exact ⟨(x / m) * y, h1⟩
    · rw [abs_of_neg hy0] at h1
      exact ⟨(x / m) * (-y) - y, by linarith⟩
  have hcases : ∃ k : ℤ, |x - k * m| < |y| := by
    by_cases hlt : r < |y|
    · refine ⟨x / m, ?_⟩
      rw [show x - (x / m) * m = r by linarith, abs_of_nonneg hr0]
      exact hlt
    · have hgt : |y| < r := lt_of_le_of_ne (not_lt.mp hlt) hr_ne_y.symm
      refine ⟨x / m + 1, ?_⟩
      have hsub : x - (x / m + 1) * m = r - m := by linarith
      rw [hsub, abs_of_neg (by linarith)]
      linarith
  obtain ⟨k, hk⟩ := hcases
  rcases le_or_gt 0 y with hy0 | hy0
  · refine ⟨k, ?_⟩
    have heq : x - 2 * k * y = x - k * m := by
      dsimp only [m]; rw [abs_of_nonneg hy0]; ring
    rw [heq]
    zify
    exact hk
  · refine ⟨-k, ?_⟩
    have heq : x - 2 * (-k) * y = x - k * m := by
      dsimp only [m]; rw [abs_of_neg hy0]; ring
    rw [heq]
    zify
    exact hk

private lemma Gamma_two_mem_parity {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 2) :
    (¬ (2 : ℤ) ∣ γ 0 0) ∧ ((2 : ℤ) ∣ γ 0 1) ∧ ((2 : ℤ) ∣ γ 1 0) ∧ (¬ (2 : ℤ) ∣ γ 1 1) := by
  rw [CongruenceSubgroup.Gamma_mem] at hγ
  rcases hγ with ⟨h00, h01, h10, h11⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hdvd
    have h0 : ((γ 0 0 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
    rw [h0] at h00
    exact zero_ne_one h00
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h01
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h10
  · intro hdvd
    have h0 : ((γ 1 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
    rw [h0] at h11
    exact zero_ne_one h11

/-- $\Gamma(2)$ is generated by `gamma2T`, `gamma2L`, and `-1`. -/
theorem Gamma_two_eq_closure :
    CongruenceSubgroup.Gamma 2 = Subgroup.closure {gamma2T, gamma2L, -1} := by
  let H : Subgroup SL(2, ℤ) := Subgroup.closure {gamma2T, gamma2L, -1}
  have hT : gamma2T ∈ H := Subgroup.subset_closure (by simp)
  have hL : gamma2L ∈ H := Subgroup.subset_closure (by simp)
  have hneg : (-1 : SL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  apply le_antisymm
  · intro γ hγ
    suffices ∀ n : ℕ, ∀ g ∈ CongruenceSubgroup.Gamma 2,
        (g 0 0).natAbs + (g 1 0).natAbs = n → g ∈ H by
      exact this _ γ hγ rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g hg hn
      obtain ⟨ha_odd, hb_even, hc_even, _⟩ := Gamma_two_mem_parity hg
      by_cases hc : g 1 0 = 0
      · have hdet : g 0 0 * g 1 1 = 1 := by
          have hd := g.det_coe
          rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
          exact hd
        obtain ⟨k, hk⟩ := hb_even
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
        · have hgeq : g = gamma2T ^ k := by
            ext i j
            rw [gamma2T_zpow_coe]
            fin_cases i <;> fin_cases j <;> simp [ha1, hd1, hc, hk]
          rw [hgeq]
          exact H.zpow_mem hT k
        · have hgeq : g = (-1 : SL(2, ℤ)) * gamma2T ^ (-k) := by
            ext i j
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
              Matrix.SpecialLinearGroup.coe_one, gamma2T_zpow_coe]
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hd1, hc, hk]
          rw [hgeq]
          exact H.mul_mem hneg (H.zpow_mem hT (-k))
      · have ha_ne : g 0 0 ≠ 0 := fun h0 ↦ ha_odd (h0 ▸ dvd_zero 2)
        have hdiff_odd : ¬ (2 : ℤ) ∣ (g 0 0 - g 1 0) := by
          intro h; apply ha_odd
          have := dvd_add h hc_even
          simpa using this
        have hdiff_odd' : ¬ (2 : ℤ) ∣ (g 1 0 - g 0 0) := by
          intro h; apply hdiff_odd
          simpa using dvd_neg.mpr h
        by_cases hcmp : (g 1 0).natAbs < (g 0 0).natAbs
        · obtain ⟨q, hq⟩ := exists_shift_lt_of_parity hc hdiff_odd
          let g' : SL(2, ℤ) := gamma2T ^ (-q) * g
          have hg' : g' ∈ CongruenceSubgroup.Gamma 2 :=
            (CongruenceSubgroup.Gamma 2).mul_mem
              ((CongruenceSubgroup.Gamma 2).zpow_mem gamma2T_mem_Gamma_two (-q)) hg
          have hg'00 : g' 0 0 = g 0 0 - 2 * q * g 1 0 := by
            change ((gamma2T ^ (-q) * g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = _
            rw [Matrix.SpecialLinearGroup.coe_mul, gamma2T_zpow_coe, Matrix.mul_apply,
              Fin.sum_univ_two]
            simp; ring
          have hg'10 : g' 1 0 = g 1 0 := by
            change ((gamma2T ^ (-q) * g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = _
            rw [Matrix.SpecialLinearGroup.coe_mul, gamma2T_zpow_coe, Matrix.mul_apply,
              Fin.sum_univ_two]
            simp
          have hlt : (g' 0 0).natAbs + (g' 1 0).natAbs < n := by
            rw [hg'00, hg'10, ← hn]; omega
          have hg'H : g' ∈ H := ih _ hlt g' hg' rfl
          have hgeq : g = gamma2T ^ q * g' := by
            simp [g', ← mul_assoc]
          rw [hgeq]
          exact H.mul_mem (H.zpow_mem hT q) hg'H
        · have hlt_ac : (g 0 0).natAbs < (g 1 0).natAbs := by
            have hne : (g 0 0).natAbs ≠ (g 1 0).natAbs := by
              intro heq
              have hpm : g 0 0 = g 1 0 ∨ g 0 0 = -g 1 0 := Int.natAbs_eq_natAbs_iff.mp heq
              rcases hpm with h1 | h1
              · exact ha_odd (h1 ▸ hc_even)
              · exact ha_odd (h1 ▸ dvd_neg.mpr hc_even)
            omega
          obtain ⟨q, hq⟩ := exists_shift_lt_of_parity ha_ne hdiff_odd'
          let g' : SL(2, ℤ) := gamma2L ^ (-q) * g
          have hg' : g' ∈ CongruenceSubgroup.Gamma 2 :=
            (CongruenceSubgroup.Gamma 2).mul_mem
              ((CongruenceSubgroup.Gamma 2).zpow_mem gamma2L_mem_Gamma_two (-q)) hg
          have hg'00 : g' 0 0 = g 0 0 := by
            change ((gamma2L ^ (-q) * g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = _
            rw [Matrix.SpecialLinearGroup.coe_mul, gamma2L_zpow_coe, Matrix.mul_apply,
              Fin.sum_univ_two]
            simp
          have hg'10 : g' 1 0 = g 1 0 - 2 * q * g 0 0 := by
            change ((gamma2L ^ (-q) * g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = _
            rw [Matrix.SpecialLinearGroup.coe_mul, gamma2L_zpow_coe, Matrix.mul_apply,
              Fin.sum_univ_two]
            simp; ring
          have hlt : (g' 0 0).natAbs + (g' 1 0).natAbs < n := by
            rw [hg'00, hg'10, ← hn]; omega
          have hg'H : g' ∈ H := ih _ hlt g' hg' rfl
          have hgeq : g = gamma2L ^ q * g' := by
            simp [g', ← mul_assoc]
          rw [hgeq]
          exact H.mul_mem (H.zpow_mem hL q) hg'H
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact gamma2T_mem_Gamma_two
    · exact gamma2L_mem_Gamma_two
    · exact neg_one_mem_Gamma_two

/-- Invariance of `phiUHP` under the upper shear generator `gamma2T`:
$\varphi(z + 2) = \varphi(z)$. -/
theorem phiUHP_smul_gamma2T (z : ℍ) : phiUHP (gamma2T • z) = phiUHP z := by
  have harg : ((gamma2T • z : ℍ) : ℂ) = (z : ℂ) + 2 := by
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp
  rw [phiUHP_def, phiUHP_def, harg]
  exact phi_add_two z.im_pos

/-- Invariance of `phiUHP` under the lower shear generator `gamma2L`:
$\varphi(z / (2z + 1)) = \varphi(z)$. -/
theorem phiUHP_smul_gamma2L (z : ℍ) : phiUHP (gamma2L • z) = phiUHP z := by
  have hz : 0 < (z : ℂ).im := z.im_pos
  have hz0 : (z : ℂ) ≠ 0 := ne_zero_of_im_pos hz
  have h2z1 : 2 * (z : ℂ) + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [add_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, one_im, zero_im] at him
    linarith
  have hdenom : -1 / (z : ℂ) - 2 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have hw : 0 < (-1 / (z : ℂ)).im := im_neg_one_div_pos hz
    simp only [sub_im, im_ofNat, sub_zero, zero_im] at him
    linarith
  have harg : ((gamma2L • z : ℍ) : ℂ) = -1 / (-1 / (z : ℂ) - 2) := by
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp only [gamma2L_apply_00, gamma2L_apply_01, gamma2L_apply_10, gamma2L_apply_11, map_one,
      map_zero, map_ofNat, ofReal_one, ofReal_zero, ofReal_ofNat, one_mul, add_zero]
    rw [div_eq_div_iff h2z1 hdenom]
    field_simp [hz0]
    ring
  have hw_im : 0 < (-1 / (z : ℂ)).im := im_neg_one_div_pos hz
  have hw2_im : 0 < (-1 / (z : ℂ) - 2).im := by simpa using hw_im
  rw [phiUHP_def, phiUHP_def, harg]
  have h1 : phi (-1 / (-1 / (z : ℂ) - 2)) =
      phi (-1 / (z : ℂ) - 2) - phi (-1 / (z : ℂ) - 2 + 1) := by
    linear_combination phi_add_one_sub_phi hw2_im
  have h2 : phi (-1 / (z : ℂ) - 2) = phi (-1 / (z : ℂ)) := phi_sub_two hw_im
  have h3 : phi (-1 / (z : ℂ) - 2 + 1) = phi (-1 / (z : ℂ) + 1) := by
    rw [show -1 / (z : ℂ) - 2 + 1 = (-1 / (z : ℂ) + 1) - 2 by ring]
    exact phi_sub_two (by simpa using hw_im)
  have h4 : phi (-1 / (z : ℂ) + 1) - phi (-1 / (z : ℂ)) = -phi (z : ℂ) := by
    have h := phi_add_one_sub_phi hw_im
    rw [show (-1 : ℂ) / (-1 / (z : ℂ)) = (z : ℂ) by field_simp [hz0]] at h
    exact h
  linear_combination h1 + h2 - h3 - h4

/-- Invariance of `phiUHP` under `-1 ∈ SL(2, ℤ)`. -/
theorem phiUHP_smul_neg_one (z : ℍ) : phiUHP ((-1 : SL(2, ℤ)) • z) = phiUHP z := by
  have harg : ((-1 : SL(2, ℤ)) • z : ℍ) = z := by
    ext
    rw [UpperHalfPlane.specialLinearGroup_apply]
    simp
  rw [harg]

/-- Invariance of `phiUHP` under every element of $\Gamma(2)$. -/
theorem phiUHP_smul_Gamma_two {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma 2) (z : ℍ) :
    phiUHP (γ • z) = phiUHP z := by
  let S : Subgroup SL(2, ℤ) :=
    { carrier := { g : SL(2, ℤ) | ∀ w : ℍ, phiUHP (g • w) = phiUHP w }
      one_mem' := fun w ↦ by simp
      mul_mem' := fun {a b} ha hb w ↦ by rw [mul_smul, ha, hb]
      inv_mem' := fun {a} ha w ↦ by
        have h := ha (a⁻¹ • w)
        rw [smul_inv_smul] at h
        exact h.symm }
  have hle : CongruenceSubgroup.Gamma 2 ≤ S := by
    rw [Gamma_two_eq_closure, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact phiUHP_smul_gamma2T
    · exact phiUHP_smul_gamma2L
    · exact phiUHP_smul_neg_one
  exact hle hγ z

/-- Bundled weight-0 slash-invariant form for $\Gamma(2)$ associated with $\varphi$. -/
noncomputable def phiSlashInvariantForm :
    SlashInvariantForm
      ((CongruenceSubgroup.Gamma 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 0 where
  toFun := phiUHP
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    ext z
    change (phiUHP ∣[(0 : ℤ)] γ) z = phiUHP z
    rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    exact phiUHP_smul_Gamma_two hγ z

/-- Evaluation of `phiSlashInvariantForm` at `z : ℍ`. -/
@[simp]
theorem phiSlashInvariantForm_apply (z : ℍ) : phiSlashInvariantForm z = phiUHP z := by rfl

/-! ### 4. Quantitative and Asymptotic $q$-Expansions and Analytic Bounds -/

private lemma norm_qHalf_le_quarter {z : ℂ} (hz : 1 ≤ z.im) : ‖qHalf z‖ ≤ 1 / 4 := by
  rw [norm_qHalf]
  have hexp3 : (4 : ℝ) < Real.exp 3 := by
    linarith [Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)]
  have hpi : 3 ≤ Real.pi * z.im := by nlinarith [Real.pi_gt_three]
  rw [show -Real.pi * z.im = -(Real.pi * z.im) by ring, Real.exp_neg]
  exact (inv_anti₀ (Real.exp_pos 3) (Real.exp_le_exp.mpr hpi)).trans
    (by rw [one_div]; exact inv_anti₀ (by norm_num) hexp3.le)

private lemma norm_discriminantC_div_qParam_sub_le {z : ℂ} (hz : 1 ≤ z.im) :
    ‖discriminantC z / qParam z - (1 - 24 * qParam z + 252 * qParam z ^ 2)‖ ≤
      132864 * ‖qParam z‖ ^ 3 := by
  have hzpos : 0 < z.im := by linarith
  let w : ℍ := ⟨z, hzpos⟩
  have h := norm_discriminant_div_qParam_sub_le (z := w) hz
  rw [discriminantC_of_im_pos hzpos]
  simpa only [w, qParam_eq_periodic_qParam] using h

private lemma norm_discriminantC_ge_of_one_le_im {z : ℂ} (hz : 1 ≤ z.im) :
    1 / 2 * ‖qParam z‖ ≤ ‖discriminantC z‖ := by
  have hzpos : 0 < z.im := by linarith
  let w : ℍ := ⟨z, hzpos⟩
  have h := norm_discriminant_ge_of_one_le_im (z := w) hz
  rw [discriminantC_of_im_pos hzpos, norm_qParam]
  exact h

private lemma norm_mul_sub_mul_le {Ma Mb Ca Cb r : ℝ} (hMa : 0 ≤ Ma)
    (hCa : 0 ≤ Ca) (hr : 0 ≤ r) {x y X Y : ℂ} (hx : ‖x‖ ≤ Ma) (hY : ‖Y‖ ≤ Mb)
    (hdx : ‖x - X‖ ≤ Ca * r) (hdy : ‖y - Y‖ ≤ Cb * r) :
    ‖x * y - X * Y‖ ≤ (Ma * Cb + Ca * Mb) * r := by
  rw [show x * y - X * Y = x * (y - Y) + (x - X) * Y by ring]
  grw [norm_add_le, norm_mul, norm_mul]
  have h1 : ‖x‖ * ‖y - Y‖ ≤ Ma * (Cb * r) :=
    mul_le_mul hx hdy (norm_nonneg _) hMa
  have h2 : ‖x - X‖ * ‖Y‖ ≤ (Ca * r) * Mb :=
    mul_le_mul hdx hY (norm_nonneg _) (mul_nonneg hCa hr)
  linarith

private lemma norm_theta_approx_bounds {z : ℂ} (hz : 1 ≤ z.im) :
    ‖1 + 24 * qHalf z + 264 * qParam z + 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2‖ ≤ 83 ∧
    ‖1 - 24 * qHalf z + 264 * qParam z - 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2‖ ≤ 83 ∧
    ‖4096 * qHalf z ^ 3‖ ≤ 64 ∧
    ‖theta2 z ^ 12‖ ≤ 633 ∧
    ‖theta3 z ^ 12‖ ≤ 840 ∧
    ‖theta4 z ^ 12‖ ≤ 840 := by
  have hw4 : ‖qHalf z‖ ≤ 1 / 4 := norm_qHalf_le_quarter hz
  have hwnn : 0 ≤ ‖qHalf z‖ := norm_nonneg _
  have hw5 : ‖qHalf z‖ ^ 5 ≤ (1 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ hwnn hw4 5
  have hq : ‖qParam z‖ = ‖qHalf z‖ ^ 2 := by rw [← qHalf_sq, norm_pow]
  have hA3 :
      ‖1 + 24 * qHalf z + 264 * qParam z + 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2‖ ≤ 83 := by
    grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
    simp only [norm_one, norm_mul, norm_ofNat, norm_pow, hq]
    calc 1 + 24 * ‖qHalf z‖ + 264 * ‖qHalf z‖ ^ 2 + 1760 * ‖qHalf z‖ ^ 3 +
          7944 * (‖qHalf z‖ ^ 2) ^ 2
        ≤ 1 + 24 * (1 / 4) + 264 * (1 / 4) ^ 2 + 1760 * (1 / 4) ^ 3 +
          7944 * ((1 / 4) ^ 2) ^ 2 := by gcongr
      _ ≤ 83 := by norm_num
  have hA4 :
      ‖1 - 24 * qHalf z + 264 * qParam z - 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2‖ ≤ 83 := by
    rw [show 1 - 24 * qHalf z + 264 * qParam z - 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2 =
      1 + (-(24 * qHalf z)) + 264 * qParam z + (-(1760 * qHalf z ^ 3)) +
        7944 * qParam z ^ 2 by ring]
    grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
    simp only [norm_one, norm_neg, norm_mul, norm_ofNat, norm_pow, hq]
    calc 1 + 24 * ‖qHalf z‖ + 264 * ‖qHalf z‖ ^ 2 + 1760 * ‖qHalf z‖ ^ 3 +
          7944 * (‖qHalf z‖ ^ 2) ^ 2
        ≤ 1 + 24 * (1 / 4) + 264 * (1 / 4) ^ 2 + 1760 * (1 / 4) ^ 3 +
          7944 * ((1 / 4) ^ 2) ^ 2 := by gcongr
      _ ≤ 83 := by norm_num
  have hA2 : ‖4096 * qHalf z ^ 3‖ ≤ 64 := by
    simp only [norm_mul, norm_ofNat, norm_pow]
    calc 4096 * ‖qHalf z‖ ^ 3 ≤ 4096 * (1 / 4) ^ 3 := by gcongr
      _ = 64 := by norm_num
  have ht2 : ‖theta2 z ^ 12‖ ≤ 633 := by
    have hd := norm_theta2_pow_twelve_sub_le hz
    have htri := norm_add_le (theta2 z ^ 12 - 4096 * qHalf z ^ 3) (4096 * qHalf z ^ 3)
    rw [sub_add_cancel] at htri
    linarith
  have ht3 : ‖theta3 z ^ 12‖ ≤ 840 := by
    have hd := norm_theta3_pow_twelve_sub_le hz
    have htri := norm_add_le
      (theta3 z ^ 12 -
        (1 + 24 * qHalf z + 264 * qParam z + 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2))
      (1 + 24 * qHalf z + 264 * qParam z + 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2)
    rw [sub_add_cancel] at htri
    linarith
  have ht4 : ‖theta4 z ^ 12‖ ≤ 840 := by
    have hd := norm_theta4_pow_twelve_sub_le hz
    have htri := norm_add_le
      (theta4 z ^ 12 -
        (1 - 24 * qHalf z + 264 * qParam z - 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2))
      (1 - 24 * qHalf z + 264 * qParam z - 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2)
    rw [sub_add_cancel] at htri
    linarith
  exact ⟨hA3, hA4, hA2, ht2, ht3, ht4⟩

/-- Quantitative $q$-expansion bound for $\varphi(z)$ when $\mathrm{Im}(z) \ge 1$:
$\|\varphi(z) - (q^{-1} - 24 + 4096 q^{1/2} - 98028 q)\| \le C \|q^{1/2}\|^3$. -/
theorem norm_phi_sub_qExpansion_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.im →
      ‖phi z - ((qParam z)⁻¹ - 24 + 4096 * qHalf z - 98028 * qParam z)‖ ≤
        C * ‖qHalf z‖ ^ 3 := by
  refine ⟨4 * 10 ^ 9, by positivity, fun z hz ↦ ?_⟩
  have hzpos : 0 < z.im := by linarith
  have hw4 : ‖qHalf z‖ ≤ 1 / 4 := norm_qHalf_le_quarter hz
  have hwnn : 0 ≤ ‖qHalf z‖ := norm_nonneg _
  have hq0 : qParam z ≠ 0 := by rw [qParam_def]; exact Complex.exp_ne_zero _
  have hΔ0 : discriminantC z ≠ 0 := discriminantC_ne_zero hzpos
  have hΔge : 1 / 2 * ‖qParam z‖ ≤ ‖discriminantC z‖ := norm_discriminantC_ge_of_one_le_im hz
  have hqnorm : ‖qParam z‖ = ‖qHalf z‖ ^ 2 := by rw [← qHalf_sq, norm_pow]
  obtain ⟨hA3, hA4, hA2, ht2, ht3, ht4⟩ := norm_theta_approx_bounds hz
  set w : ℂ := qHalf z
  set q : ℂ := qParam z
  set A2 : ℂ := 4096 * w ^ 3
  set A3 : ℂ := 1 + 24 * w + 264 * q + 1760 * w ^ 3 + 7944 * q ^ 2
  set A4 : ℂ := 1 - 24 * w + 264 * q - 1760 * w ^ 3 + 7944 * q ^ 2
  set D0 : ℂ := 1 - 24 * q + 252 * q ^ 2
  set P : ℂ := 1 - 24 * q + 4096 * w ^ 3 - 98028 * q ^ 2
  have hnum_err : ‖theta4 z ^ 12 * (theta3 z ^ 12 + theta2 z ^ 12) - A4 * (A3 + A2)‖ ≤
      (840 * (774356 + 582208) + 774356 * (83 + 64)) * ‖w‖ ^ 5 := by
    have hsum_err : ‖(theta3 z ^ 12 + theta2 z ^ 12) - (A3 + A2)‖ ≤
        (774356 + 582208) * ‖w‖ ^ 5 := by
      rw [show (theta3 z ^ 12 + theta2 z ^ 12) - (A3 + A2) =
        (theta3 z ^ 12 - A3) + (theta2 z ^ 12 - A2) by ring]
      grw [norm_add_le]
      linarith [norm_theta3_pow_twelve_sub_le hz, norm_theta2_pow_twelve_sub_le hz]
    have hA32 : ‖A3 + A2‖ ≤ 83 + 64 := (norm_add_le A3 A2).trans (add_le_add hA3 hA2)
    exact norm_mul_sub_mul_le (by norm_num) (by norm_num) (pow_nonneg hwnn 5)
      ht4 hA32 (norm_theta4_pow_twelve_sub_le hz) hsum_err
  have hP_bd : ‖P‖ ≤ 450 := by
    dsimp only [P]
    rw [show 1 - 24 * q + 4096 * w ^ 3 - 98028 * q ^ 2 =
      1 + (-(24 * q)) + 4096 * w ^ 3 + (-(98028 * q ^ 2)) by ring]
    grw [norm_add_le, norm_add_le, norm_add_le]
    simp only [norm_one, norm_neg, norm_mul, norm_ofNat, norm_pow, hqnorm]
    calc 1 + 24 * ‖w‖ ^ 2 + 4096 * ‖w‖ ^ 3 + 98028 * (‖w‖ ^ 2) ^ 2
        ≤ 1 + 24 * (1 / 4) ^ 2 + 4096 * (1 / 4) ^ 3 + 98028 * ((1 / 4) ^ 2) ^ 2 := by gcongr
      _ ≤ 450 := by norm_num
  have hpoly_err : ‖A4 * (A3 + A2) - P * D0‖ ≤ 6635523 * ‖w‖ ^ 5 := by
    have hpoly_eq : A4 * (A3 + A2) - P * D0 =
        w ^ 5 * (1179648 - 8458752 * w + 31506432 * w ^ 2 + 87810192 * w ^ 3) := by
      dsimp only [A2, A3, A4, D0, P, q, w]
      rw [← qHalf_sq]
      ring
    rw [hpoly_eq, norm_mul, norm_pow]
    have hfac : ‖1179648 - 8458752 * w + 31506432 * w ^ 2 + 87810192 * w ^ 3‖ ≤ 6635523 := by
      rw [show (1179648 : ℂ) - 8458752 * w + 31506432 * w ^ 2 + 87810192 * w ^ 3 =
        1179648 + (-(8458752 * w)) + 31506432 * w ^ 2 + 87810192 * w ^ 3 by ring]
      grw [norm_add_le, norm_add_le, norm_add_le]
      simp only [norm_neg, norm_mul, norm_ofNat, norm_pow]
      calc 1179648 + 8458752 * ‖w‖ + 31506432 * ‖w‖ ^ 2 + 87810192 * ‖w‖ ^ 3
          ≤ 1179648 + 8458752 * (1 / 4) + 31506432 * (1 / 4) ^ 2 +
            87810192 * (1 / 4) ^ 3 := by gcongr
        _ ≤ 6635523 := by norm_num
    exact (mul_le_mul_of_nonneg_left hfac (pow_nonneg hwnn 5)).trans_eq (by ring)
  have hden_err : ‖P * (D0 - discriminantC z / q)‖ ≤ 450 * 132864 * ‖w‖ ^ 5 := by
    rw [norm_mul, norm_sub_rev D0 (discriminantC z / q)]
    have hΔ := norm_discriminantC_div_qParam_sub_le hz
    have hq3 : ‖q‖ ^ 3 ≤ ‖w‖ ^ 5 := by
      rw [hqnorm, show (‖w‖ ^ 2) ^ 3 = ‖w‖ * ‖w‖ ^ 5 by ring]
      calc ‖w‖ * ‖w‖ ^ 5 ≤ 1 * ‖w‖ ^ 5 := by gcongr; linarith
        _ = ‖w‖ ^ 5 := one_mul _
    have hΔw : ‖discriminantC z / q - D0‖ ≤ 132864 * ‖w‖ ^ 5 := by
      have : 132864 * ‖q‖ ^ 3 ≤ 132864 * ‖w‖ ^ 5 := by gcongr
      exact hΔ.trans this
    have hmul : ‖P‖ * ‖discriminantC z / q - D0‖ ≤ 450 * (132864 * ‖w‖ ^ 5) :=
      mul_le_mul hP_bd hΔw (norm_nonneg _) (by norm_num)
    linarith
  have hmain_num :
      ‖theta4 z ^ 12 * (theta3 z ^ 12 + theta2 z ^ 12) - P * (discriminantC z / q)‖ ≤
        (2 * 10 ^ 9) * ‖w‖ ^ 5 := by
    rw [show theta4 z ^ 12 * (theta3 z ^ 12 + theta2 z ^ 12) - P * (discriminantC z / q) =
      (theta4 z ^ 12 * (theta3 z ^ 12 + theta2 z ^ 12) - A4 * (A3 + A2)) +
      (A4 * (A3 + A2) - P * D0) + P * (D0 - discriminantC z / q) by ring]
    grw [norm_add_le, norm_add_le]
    linarith [pow_nonneg hwnn 5]
  have hfrac : phi z - (q⁻¹ - 24 + 4096 * w - 98028 * q) =
      (theta4 z ^ 12 * (theta3 z ^ 12 + theta2 z ^ 12) - P * (discriminantC z / q)) /
        discriminantC z := by
    rw [phi_def]
    dsimp only [P, q, w]
    rw [← qHalf_sq]
    have hw0 : qHalf z ≠ 0 := by rw [qHalf_def]; exact Complex.exp_ne_zero _
    field_simp [hΔ0, hw0]
  rw [hfrac, norm_div]
  have hqpos : 0 < ‖w‖ ^ 2 := by
    rw [← hqnorm]; exact norm_pos_iff.mpr hq0
  calc ‖theta4 z ^ 12 * (theta3 z ^ 12 + theta2 z ^ 12) - P * (discriminantC z / q)‖ /
        ‖discriminantC z‖
      ≤ ((2 * 10 ^ 9) * ‖w‖ ^ 5) / (1 / 2 * ‖w‖ ^ 2) := by
        rw [hqnorm] at hΔge
        exact div_le_div₀ (by positivity) hmain_num (by positivity) hΔge
    _ = 4 * 10 ^ 9 * ‖w‖ ^ 3 := by field_simp [hqpos.ne']; ring

/-- Quantitative $q$-expansion bound for $\varphi(-1/z)$ when $\mathrm{Im}(z) \ge 1$:
$\|\varphi(-1/z) - 8192 q^{1/2}\| \le C \|q^{1/2}\|^3$. -/
theorem norm_phi_neg_one_div_sub_qExpansion_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.im →
      ‖phi (-1 / z) - 8192 * qHalf z‖ ≤ C * ‖qHalf z‖ ^ 3 := by
  refine ⟨4 * 10 ^ 9, by positivity, fun z hz ↦ ?_⟩
  have hzpos : 0 < z.im := by linarith
  have hw4 : ‖qHalf z‖ ≤ 1 / 4 := norm_qHalf_le_quarter hz
  have hwnn : 0 ≤ ‖qHalf z‖ := norm_nonneg _
  have hq0 : qParam z ≠ 0 := by rw [qParam_def]; exact Complex.exp_ne_zero _
  have hΔ0 : discriminantC z ≠ 0 := discriminantC_ne_zero hzpos
  have hΔge : 1 / 2 * ‖qParam z‖ ≤ ‖discriminantC z‖ := norm_discriminantC_ge_of_one_le_im hz
  have hqnorm : ‖qParam z‖ = ‖qHalf z‖ ^ 2 := by rw [← qHalf_sq, norm_pow]
  obtain ⟨hA3, hA4, _, ht2, _, _⟩ := norm_theta_approx_bounds hz
  set w : ℂ := qHalf z
  set q : ℂ := qParam z
  set A2 : ℂ := 4096 * w ^ 3
  set A3 : ℂ := 1 + 24 * w + 264 * q + 1760 * w ^ 3 + 7944 * q ^ 2
  set A4 : ℂ := 1 - 24 * w + 264 * q - 1760 * w ^ 3 + 7944 * q ^ 2
  set D0 : ℂ := 1 - 24 * q + 252 * q ^ 2
  set P2 : ℂ := 8192 * w ^ 3
  have hnum_err : ‖theta2 z ^ 12 * (theta3 z ^ 12 + theta4 z ^ 12) - A2 * (A3 + A4)‖ ≤
      (633 * (774356 + 774356) + 582208 * (83 + 83)) * ‖w‖ ^ 5 := by
    have hsum_err : ‖(theta3 z ^ 12 + theta4 z ^ 12) - (A3 + A4)‖ ≤
        (774356 + 774356) * ‖w‖ ^ 5 := by
      rw [show (theta3 z ^ 12 + theta4 z ^ 12) - (A3 + A4) =
        (theta3 z ^ 12 - A3) + (theta4 z ^ 12 - A4) by ring]
      grw [norm_add_le]
      linarith [norm_theta3_pow_twelve_sub_le hz, norm_theta4_pow_twelve_sub_le hz]
    have hA34 : ‖A3 + A4‖ ≤ 83 + 83 := (norm_add_le A3 A4).trans (add_le_add hA3 hA4)
    exact norm_mul_sub_mul_le (by norm_num) (by norm_num) (pow_nonneg hwnn 5)
      ht2 hA34 (norm_theta2_pow_twelve_sub_le hz) hsum_err
  have hP2_bd : ‖P2‖ ≤ 128 := by
    dsimp only [P2]
    simp only [norm_mul, norm_ofNat, norm_pow]
    calc 8192 * ‖w‖ ^ 3 ≤ 8192 * (1 / 4) ^ 3 := by gcongr
      _ = 128 := by norm_num
  have hpoly_err : ‖A2 * (A3 + A4) - P2 * D0‖ ≤ 6297600 * ‖w‖ ^ 5 := by
    have hpoly_eq : A2 * (A3 + A4) - P2 * D0 =
        w ^ 5 * (2359296 + 63012864 * w ^ 2) := by
      dsimp only [A2, A3, A4, D0, P2, q, w]
      rw [← qHalf_sq]
      ring
    rw [hpoly_eq, norm_mul, norm_pow]
    have hfac : ‖(2359296 : ℂ) + 63012864 * w ^ 2‖ ≤ 6297600 := by
      grw [norm_add_le]
      simp only [norm_mul, norm_ofNat, norm_pow]
      calc 2359296 + 63012864 * ‖w‖ ^ 2 ≤ 2359296 + 63012864 * (1 / 4) ^ 2 := by gcongr
        _ = 6297600 := by norm_num
    exact (mul_le_mul_of_nonneg_left hfac (pow_nonneg hwnn 5)).trans_eq (by ring)
  have hden_err : ‖P2 * (D0 - discriminantC z / q)‖ ≤ 128 * 132864 * ‖w‖ ^ 5 := by
    rw [norm_mul, norm_sub_rev D0 (discriminantC z / q)]
    have hΔ := norm_discriminantC_div_qParam_sub_le hz
    have hq3 : ‖q‖ ^ 3 ≤ ‖w‖ ^ 5 := by
      rw [hqnorm, show (‖w‖ ^ 2) ^ 3 = ‖w‖ * ‖w‖ ^ 5 by ring]
      calc ‖w‖ * ‖w‖ ^ 5 ≤ 1 * ‖w‖ ^ 5 := by gcongr; linarith
        _ = ‖w‖ ^ 5 := one_mul _
    have hΔw : ‖discriminantC z / q - D0‖ ≤ 132864 * ‖w‖ ^ 5 := by
      have : 132864 * ‖q‖ ^ 3 ≤ 132864 * ‖w‖ ^ 5 := by gcongr
      exact hΔ.trans this
    have hmul : ‖P2‖ * ‖discriminantC z / q - D0‖ ≤ 128 * (132864 * ‖w‖ ^ 5) :=
      mul_le_mul hP2_bd hΔw (norm_nonneg _) (by norm_num)
    linarith
  have hmain_num :
      ‖theta2 z ^ 12 * (theta3 z ^ 12 + theta4 z ^ 12) - P2 * (discriminantC z / q)‖ ≤
        (2 * 10 ^ 9) * ‖w‖ ^ 5 := by
    rw [show theta2 z ^ 12 * (theta3 z ^ 12 + theta4 z ^ 12) - P2 * (discriminantC z / q) =
      (theta2 z ^ 12 * (theta3 z ^ 12 + theta4 z ^ 12) - A2 * (A3 + A4)) +
      (A2 * (A3 + A4) - P2 * D0) + P2 * (D0 - discriminantC z / q) by ring]
    grw [norm_add_le, norm_add_le]
    linarith [pow_nonneg hwnn 5]
  have hfrac : phi (-1 / z) - 8192 * w =
      (theta2 z ^ 12 * (theta3 z ^ 12 + theta4 z ^ 12) - P2 * (discriminantC z / q)) /
        discriminantC z := by
    rw [phi_neg_one_div hzpos]
    dsimp only [P2, q, w]
    rw [← qHalf_sq]
    have hw0 : qHalf z ≠ 0 := by rw [qHalf_def]; exact Complex.exp_ne_zero _
    field_simp [hΔ0, hw0]
  rw [hfrac, norm_div]
  have hqpos : 0 < ‖w‖ ^ 2 := by
    rw [← hqnorm]; exact norm_pos_iff.mpr hq0
  calc ‖theta2 z ^ 12 * (theta3 z ^ 12 + theta4 z ^ 12) - P2 * (discriminantC z / q)‖ /
        ‖discriminantC z‖
      ≤ ((2 * 10 ^ 9) * ‖w‖ ^ 5) / (1 / 2 * ‖w‖ ^ 2) := by
        rw [hqnorm] at hΔge
        exact div_le_div₀ (by positivity) hmain_num (by positivity) hΔge
    _ = 4 * 10 ^ 9 * ‖w‖ ^ 3 := by field_simp [hqpos.ne']; ring

private lemma eventually_one_le_im_atImInfty :
    ∀ᶠ z : ℍ in UpperHalfPlane.atImInfty, 1 ≤ z.im :=
  (Filter.eventually_ge_atTop (1 : ℝ)).comap UpperHalfPlane.im

/-- Asymptotic $q$-expansion of $\varphi(z)$ at $i\infty$:
$\varphi(z) = q^{-1} - 24 + 4096 q^{1/2} - 98028 q + O(q^{3/2})$. -/
theorem phi_qExpansion_isBigO :
    (fun z : ℍ ↦ phiUHP z - ((qParam z)⁻¹ - 24 + 4096 * qHalf z - 98028 * qParam z))
      =O[UpperHalfPlane.atImInfty] (fun z : ℍ ↦ qHalf z ^ 3) := by
  obtain ⟨C, _, hC⟩ := norm_phi_sub_qExpansion_le
  refine Asymptotics.IsBigO.of_bound C (eventually_one_le_im_atImInfty.mono fun z hz ↦ ?_)
  rw [phiUHP_def, norm_pow]
  exact hC z hz

/-- Asymptotic $q$-expansion of $\varphi(-1/z)$ at $i\infty$:
$\varphi(-1/z) = 8192 q^{1/2} + O(q^{3/2})$. -/
theorem phi_neg_one_div_qExpansion_isBigO :
    (fun z : ℍ ↦ phiUHP (ModularGroup.S • z) - 8192 * qHalf z)
      =O[UpperHalfPlane.atImInfty] (fun z : ℍ ↦ qHalf z ^ 3) := by
  obtain ⟨C, _, hC⟩ := norm_phi_neg_one_div_sub_qExpansion_le
  refine Asymptotics.IsBigO.of_bound C (eventually_one_le_im_atImInfty.mono fun z hz ↦ ?_)
  have hS : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [neg_div, one_div]
  rw [phiUHP_def, hS, norm_pow]
  exact hC z hz

/-- Quantitative tail bound on the positive imaginary axis for $t \ge 1$:
$\|\varphi(i t) - e^{2\pi t} + 24\| \le C e^{-\pi t}$. -/
theorem norm_phi_sub_exp_add_24_le :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24‖ ≤
        C * Real.exp (-Real.pi * t) := by
  obtain ⟨C0, hC0, hphi⟩ := norm_phi_sub_qExpansion_le
  refine ⟨C0 + 4096 + 98028, by positivity, fun t ht ↦ ?_⟩
  have him : 1 ≤ (Complex.I * (t : ℂ)).im := by simpa using ht
  have hw4 : ‖qHalf (Complex.I * t)‖ ≤ 1 / 4 := norm_qHalf_le_quarter him
  have hwnorm : ‖qHalf (Complex.I * t)‖ = Real.exp (-Real.pi * t) := by
    rw [norm_qHalf]; simp
  have hqnorm : ‖qParam (Complex.I * t)‖ = Real.exp (-Real.pi * t) ^ 2 := by
    rw [← qHalf_sq, norm_pow, hwnorm]
  have hwnn : 0 ≤ Real.exp (-Real.pi * t) := (Real.exp_pos _).le
  have hw1 : Real.exp (-Real.pi * t) ≤ 1 := by linarith [hwnorm ▸ hw4]
  have hqinv : (qParam (Complex.I * t))⁻¹ = Complex.exp (2 * Real.pi * t) := by
    rw [qParam_I_mul, ← Complex.ofReal_inv, ← Real.exp_neg,
      show -(-2 * Real.pi * t) = 2 * Real.pi * t by ring, Complex.ofReal_exp]
    push_cast; rfl
  have hmain := hphi (Complex.I * t) him
  rw [hwnorm] at hmain
  rw [show phi (Complex.I * t) - Complex.exp (2 * Real.pi * t) + 24 =
    (phi (Complex.I * t) -
      ((qParam (Complex.I * t))⁻¹ - 24 + 4096 * qHalf (Complex.I * t) -
        98028 * qParam (Complex.I * t))) +
    4096 * qHalf (Complex.I * t) - 98028 * qParam (Complex.I * t) by rw [hqinv]; ring]
  grw [norm_sub_le, norm_add_le]
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat, hwnorm, hqnorm]
  have hpow2 : Real.exp (-Real.pi * t) ^ 2 ≤ Real.exp (-Real.pi * t) := by
    rw [sq]; nlinarith
  have hpow3 : Real.exp (-Real.pi * t) ^ 3 ≤ Real.exp (-Real.pi * t) := by
    rw [pow_succ]; nlinarith
  nlinarith

/-- Quantitative exponential decay bound for $\varphi(-1/z)$ when $\mathrm{Im}(z) \ge 1$:
$\|\varphi(-1/z)\| \le C e^{-\pi \mathrm{Im}(z)}$. -/
theorem norm_phi_neg_one_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.im →
      ‖phi (-1 / z)‖ ≤ C * Real.exp (-Real.pi * z.im) := by
  obtain ⟨C0, hC0, hphi⟩ := norm_phi_neg_one_div_sub_qExpansion_le
  refine ⟨C0 + 8192, by positivity, fun z hz ↦ ?_⟩
  have hw4 : ‖qHalf z‖ ≤ 1 / 4 := norm_qHalf_le_quarter hz
  have hwnorm : ‖qHalf z‖ = Real.exp (-Real.pi * z.im) := norm_qHalf z
  have hwnn : 0 ≤ Real.exp (-Real.pi * z.im) := (Real.exp_pos _).le
  have hw1 : Real.exp (-Real.pi * z.im) ≤ 1 := by linarith [hwnorm ▸ hw4]
  have hmain := hphi z hz
  rw [hwnorm] at hmain
  rw [show phi (-1 / z) = (phi (-1 / z) - 8192 * qHalf z) + 8192 * qHalf z by ring]
  grw [norm_add_le]
  rw [norm_mul, Complex.norm_ofNat, hwnorm]
  have hpow2 : Real.exp (-Real.pi * z.im) ^ 2 ≤ Real.exp (-Real.pi * z.im) := by
    rw [sq]; nlinarith
  have hpow3 : Real.exp (-Real.pi * z.im) ^ 3 ≤ Real.exp (-Real.pi * z.im) := by
    rw [pow_succ]; nlinarith
  nlinarith

/-- Quantitative exponential decay bound for $\varphi(z + 1) - \varphi(z)$ when
$\mathrm{Im}(z) \ge 1$: $\|\varphi(z + 1) - \varphi(z)\| \le C e^{-\pi \mathrm{Im}(z)}$. -/
theorem norm_phi_add_one_sub_phi_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.im →
      ‖phi (z + 1) - phi z‖ ≤ C * Real.exp (-Real.pi * z.im) := by
  obtain ⟨C, hC, hbd⟩ := norm_phi_neg_one_div_le
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  rw [phi_add_one_sub_phi (by linarith), norm_neg]
  exact hbd z hz

/-- Quantitative decay bound on the positive imaginary axis near $0$: for $0 < t \le 1$,
$\|\varphi(i t)\| \le C e^{-\pi / t}$. -/
theorem norm_phi_I_mul_le_of_le_one :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖phi (Complex.I * t)‖ ≤ C * Real.exp (-Real.pi / t) := by
  obtain ⟨C, hC, hbd⟩ := norm_phi_neg_one_div_le
  refine ⟨C, hC, fun t ht ht1 ↦ ?_⟩
  let z : ℂ := Complex.I * ((t⁻¹ : ℝ) : ℂ)
  have hz_im : 1 ≤ z.im := by
    have h1 : 1 ≤ t⁻¹ := one_le_inv₀ ht |>.mpr ht1
    simpa [z] using h1
  have harg : -1 / z = Complex.I * (t : ℂ) := by
    dsimp only [z]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [Complex.ofReal_inv]
    field_simp [ht0, Complex.I_ne_zero]
    rw [Complex.I_sq]
  have h := hbd z hz_im
  rw [harg] at h
  have him_eq : -Real.pi * z.im = -Real.pi / t := by
    have : z.im = t⁻¹ := by simp [z]
    rw [this, div_eq_mul_inv]
  rwa [him_eq] at h

/-- Quantitative growth bound $\|\varphi(z)\| \le C e^{2\pi \mathrm{Im}(z)}$ for
$\mathrm{Im}(z) \ge 1$. -/
theorem norm_phi_le_exp_of_one_le_im :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.im →
      ‖phi z‖ ≤ C * Real.exp (2 * Real.pi * z.im) := by
  obtain ⟨C0, hC0, hphi⟩ := norm_phi_sub_qExpansion_le
  refine ⟨1 + 24 + 4096 + 98028 + C0, by positivity, fun z hz ↦ ?_⟩
  have hw4 : ‖qHalf z‖ ≤ 1 / 4 := norm_qHalf_le_quarter hz
  have hwnorm : ‖qHalf z‖ = Real.exp (-Real.pi * z.im) := norm_qHalf z
  have hqnorm : ‖qParam z‖ = Real.exp (-2 * Real.pi * z.im) := norm_qParam z
  have hwnn : 0 ≤ ‖qHalf z‖ := norm_nonneg _
  have hw1 : ‖qHalf z‖ ≤ 1 := by linarith
  have hq1 : ‖qParam z‖ ≤ 1 := by rw [← qHalf_sq, norm_pow]; nlinarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (2 * Real.pi * z.im) :=
    Real.one_le_exp (by nlinarith [Real.pi_pos])
  have hqinv : ‖(qParam z)⁻¹‖ = Real.exp (2 * Real.pi * z.im) := by
    rw [norm_inv, hqnorm, ← Real.exp_neg]
    congr 1; ring
  have hmain := hphi z hz
  rw [show phi z =
    (phi z - ((qParam z)⁻¹ - 24 + 4096 * qHalf z - 98028 * qParam z)) +
      (qParam z)⁻¹ + (-24) + 4096 * qHalf z + (-(98028 * qParam z)) by ring]
  grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
  simp only [norm_neg, norm_mul, norm_ofNat, hqinv]
  have hpow3 : ‖qHalf z‖ ^ 3 ≤ 1 := pow_le_one₀ hwnn hw1
  nlinarith

/-- Asymptotic growth bound $|\varphi(i t)| = O(e^{2\pi t})$ as $t \to \infty$. -/
theorem phi_I_mul_isBigO_exp_atTop :
    (fun t : ℝ ↦ phi (Complex.I * t)) =O[Filter.atTop]
      (fun t : ℝ ↦ Real.exp (2 * Real.pi * t)) := by
  obtain ⟨C, _, hbd⟩ := norm_phi_le_exp_of_one_le_im
  refine Asymptotics.IsBigO.of_bound C ((Filter.eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  have him : 1 ≤ (Complex.I * (t : ℂ)).im := by simpa using ht
  have h := hbd (Complex.I * t) him
  simpa only [mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul, zero_add, ofReal_im,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h

/-- Asymptotic decay bound $|\varphi(i t)| = O(e^{-\pi / t})$ as $t \to 0^+$. -/
theorem phi_I_mul_isBigO_exp_nhdsWithin_zero :
    (fun t : ℝ ↦ phi (Complex.I * t)) =O[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ Real.exp (-Real.pi / t)) := by
  obtain ⟨C, _, hbd⟩ := norm_phi_I_mul_le_of_le_one
  refine Asymptotics.IsBigO.of_bound C ?_
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  refine hmem.mono fun t ⟨ht0, ht1⟩ ↦ ?_
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hbd t ht0 ht1.le

end Papers.arxiv_2208_14534
