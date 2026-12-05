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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Deformed Supersymmetry and the Kepler–Coulomb Problem on the Sphere

Formalization under standard Lean axioms of the deformed supersymmetric quantum mechanics (DSUSY)
framework, Mustafa–Mazharimousavi position-dependent-mass equivalence, pure Kepler–Coulomb deformed
shape invariance on the `d`-dimensional sphere, the two-step DSUSY and generating-function
eigenstate hierarchy, and reusable `L²` normalizability criteria on `(0, 1 / √κ)` from C. Quesne,
*Quasi-exactly solvable extensions of the Kepler–Coulomb potential on the sphere*, Annals of
Physics **451** (2023), 169265 (`arXiv:2206.01033v3`).

## Main declarations

* **Sphere metric factor and potentials**: `sphereFactor`, `hasDerivAt_sphereFactor`,
  `deriv_sphereFactor`, `contDiffAt_sphereFactor`, `hasDerivAt_arcsin_sqrt_mul`,
  `hasDerivAt_sphereFactor_div`, `hasDerivAt_div_sphereFactor`, `hasDerivAt_inv_pow_sphereFactor`,
  `hasDerivAt_div_pow_sphereFactor`, `hasDerivAt_rpow_sphereFactor`, `kcEffectiveL`,
  `kcReducedCharge`, `kcSpherePotential`, `extendedKCPotential`.
* **Deformed and PDM Schrödinger operators**: `deformedKineticOp`, `deformedSchrodingerOp`,
  `pdmKineticOp`, `pdmKineticOp_eq_deformedKineticOp`, `deformedKineticOp_eq_of_contDiffAt`,
  `deformedKineticOp_rpow_neg_half_mul`, `deformedKineticOp_sphereFactor_comp_arcsin`.
* **Deformed supersymmetry (DSUSY)**: `dsusyOpPos`, `dsusyOpNeg`, `dsusyPartnerPot₁`,
  `dsusyPartnerPot₁_def`, `dsusyPartnerPot₂`, `dsusyPartnerPot₂_def`, `dsusyHamiltonian₁`,
  `dsusyHamiltonian₁_def`, `dsusyHamiltonian₂`, `dsusyHamiltonian₂_def`,
  `dsusyOpPos_eq_of_differentiableAt`, `dsusyOpNeg_eq_of_differentiableAt`,
  `dsusyOpPos_add_dsusyOpNeg`, `dsusyOpPos_eq_of_dsusyOpNeg_eq_zero`,
  `dsusyOpPos_dsusyOpNeg_add_eq`, `dsusyOpNeg_dsusyOpPos_add_eq`,
  `dsusyOpPos_dsusyOpNeg_add_eq_of_isOpen`, `dsusyOpNeg_dsusyOpPos_add_eq_of_isOpen`,
  `dsusyOpNeg_dsusyHamiltonian₁`, `dsusyOpPos_dsusyHamiltonian₂`,
  `superpotential_eq_neg_mul_deriv_log_sub_iff`, `dsusyOpNeg_exp_groundState_eq_zero`,
  `dsusyHamiltonian₁_exp_groundState`, `contDiffOn_dsusy_excitedState`,
  `dsusyHamiltonian₁_excitedState`.
* **Pure KC shape invariance and generating-function method**: `kcSuperpotential`,
  `kcGroundEnergy`, `dsusyPartnerPot₁_kcSuperpotential`, `dsusyPartnerPot₂_kcSuperpotential`,
  `kcSpherePotential_groundState_eigenequation`, `genSuperpotential₁`, `genSuperpotential₁_def`,
  `genSuperpotential₂`, `genSuperpotential₂_def`, `add_div_two_add_sub_div_two`,
  `add_div_two_sub_sub_div_two`, `dsusyPartnerPot₂_sub_div_two_eq_iff`,
  `dsusyPartnerPot₂_eq_dsusyPartnerPot₁_add_sub_iff`, `mul_deriv_eq_mul_add_sub_iff_eq_div`,
  `generatingFunction_eigenstates`.
* **`L²` normalizability criteria on `(0, 1 / √κ)`**:
  `integrableOn_sq_rpow_mul_one_sub_mul_sq_rpow`, `integrableOn_sq_rpow_mul_sphereFactor_rpow`,
  `bddAbove_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg`,
  `integrableOn_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg`,
  `integrableOn_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg_of_tendsto`.

## Source correspondence

- `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 2:
  `\label{eq:SE-def}`, and `(2.8)` (`sphereFactor`, `kcEffectiveL`,
  `kcSpherePotential`, `deformedKineticOp`, `deformedSchrodingerOp`, `pdmKineticOp`,
  `pdmKineticOp_eq_deformedKineticOp`); `\label{eq:rescaled-V}`, `(2.13)`–`(2.24)`, and
  `\label{eq:ext-V}`.
- `QES-KC-3.tex`, Section 3 (`kcReducedCharge`) and Section 4:
  `\label{eq:W-W'}`, and
  `\label{eq:es-bis}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2206_01033

/-! ### 1. Sphere Geometry Factor and Kepler–Coulomb Potentials -/

/-- The radial curvature metric factor `f(r) = √(1 - κ r²)` on a constant-curvature sphere. -/
noncomputable def sphereFactor (κ r : ℝ) : ℝ := √(1 - κ * r ^ 2)

lemma sphereFactor_def (κ r : ℝ) : sphereFactor κ r = √(1 - κ * r ^ 2) := rfl
@[simp] lemma sphereFactor_zero_right (κ : ℝ) : sphereFactor κ 0 = 1 := by simp [sphereFactor_def]
@[simp] lemma sphereFactor_zero_left (r : ℝ) : sphereFactor 0 r = 1 := by simp [sphereFactor_def]
@[simp] lemma sphereFactor_neg (κ r : ℝ) : sphereFactor κ (-r) = sphereFactor κ r := by
  simp [sphereFactor_def]
lemma sphereFactor_nonneg (κ r : ℝ) : 0 ≤ sphereFactor κ r := Real.sqrt_nonneg _
lemma continuous_sphereFactor (κ : ℝ) : Continuous (sphereFactor κ) := by
  unfold sphereFactor; fun_prop
@[simp] lemma sq_sphereFactor {κ r : ℝ} (h : 0 ≤ 1 - κ * r ^ 2) :
    sphereFactor κ r ^ 2 = 1 - κ * r ^ 2 := Real.sq_sqrt h
lemma mul_self_sphereFactor {κ r : ℝ} (h : 0 ≤ 1 - κ * r ^ 2) :
    sphereFactor κ r * sphereFactor κ r = 1 - κ * r ^ 2 := Real.mul_self_sqrt h

/-- Bound `|√κ * r| < 1` for `0 < κ` and `r ∈ (0, 1 / √κ)`. -/
theorem sqrt_kap_mul_lt_one {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    |√κ * r| < 1 := by
  have hsqrt : 0 < √κ := Real.sqrt_pos.mpr hκ
  rw [abs_of_pos (mul_pos hsqrt hr.1)]
  have hlt := mul_lt_mul_of_pos_left hr.2 hsqrt
  rwa [mul_one_div_cancel hsqrt.ne'] at hlt

/-- On `(0, 1 / √κ)` for `0 < κ`, the radicand `1 - κ r²` is strictly positive. -/
theorem one_sub_mul_sq_pos_of_mem_Ioo {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    0 < 1 - κ * r ^ 2 := by
  have hsq : (√κ * r) ^ 2 < 1 ^ 2 :=
    sq_lt_sq.mpr (by simpa [abs_one] using sqrt_kap_mul_lt_one hκ hr)
  rw [mul_pow, Real.sq_sqrt hκ.le, one_pow] at hsq; linarith

/-- Positivity of `sphereFactor κ r` for `0 < κ` and `r ∈ (0, 1 / √κ)`. -/
theorem sphereFactor_pos {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    0 < sphereFactor κ r := Real.sqrt_pos.mpr (one_sub_mul_sq_pos_of_mem_Ioo hκ hr)

theorem sphereFactor_ne_zero {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    sphereFactor κ r ≠ 0 := (sphereFactor_pos hκ hr).ne'

lemma sq_sphereFactor_of_mem_Ioo {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    sphereFactor κ r ^ 2 = 1 - κ * r ^ 2 :=
  sq_sphereFactor (one_sub_mul_sq_pos_of_mem_Ioo hκ hr).le

/-- Derivative `f'(r) = -κ r / f(r)` of `sphereFactor κ` on `(0, 1 / √κ)`. -/
theorem hasDerivAt_sphereFactor {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (sphereFactor κ) (-κ * r / sphereFactor κ r) r := by
  have hinner := (hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 r).const_mul κ)
  refine (hinner.sqrt (one_sub_mul_sq_pos_of_mem_Ioo hκ hr).ne').congr_deriv ?_
  rw [← sphereFactor_def]; have hne := sphereFactor_ne_zero hκ hr; field_simp; ring

theorem deriv_sphereFactor {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    deriv (sphereFactor κ) r = -κ * r / sphereFactor κ r := (hasDerivAt_sphereFactor hκ hr).deriv

theorem differentiableAt_sphereFactor {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    DifferentiableAt ℝ (sphereFactor κ) r := (hasDerivAt_sphereFactor hκ hr).differentiableAt

/-- Smoothness of `sphereFactor κ` of any order `n` at every `r ∈ (0, 1 / √κ)`. -/
theorem contDiffAt_sphereFactor {κ r : ℝ} {n : WithTop ℕ∞}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) : ContDiffAt ℝ n (sphereFactor κ) r :=
  (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).sqrt
    (one_sub_mul_sq_pos_of_mem_Ioo hκ hr).ne'

theorem contDiffOn_sphereFactor {κ : ℝ} {n : WithTop ℕ∞} (hκ : 0 < κ) :
    ContDiffOn ℝ n (sphereFactor κ) (Set.Ioo 0 (1 / √κ)) :=
  fun _ hr ↦ (contDiffAt_sphereFactor hκ hr).contDiffWithinAt

/-- Derivative of `s ↦ arcsin (√κ * s)` on `(0, 1 / √κ)`. -/
theorem hasDerivAt_arcsin_sqrt_mul {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (fun s ↦ Real.arcsin (√κ * s)) (√κ / sphereFactor κ r) r := by
  have hlt := abs_lt.mp (sqrt_kap_mul_lt_one hκ hr)
  have hcomp : HasDerivAt (fun s ↦ Real.arcsin (√κ * s))
      (1 / √(1 - (√κ * r) ^ 2) * (√κ * 1)) r :=
    (Real.hasDerivAt_arcsin hlt.1.ne' hlt.2.ne).comp r ((hasDerivAt_id r).const_mul √κ)
  refine hcomp.congr_deriv ?_
  rw [mul_pow, Real.sq_sqrt hκ.le, ← sphereFactor_def]; ring

/-- Derivative of `s ↦ sphereFactor κ s / s` on `(0, 1 / √κ)`. -/
theorem hasDerivAt_sphereFactor_div {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (fun s ↦ sphereFactor κ s / s) (-1 / (r ^ 2 * sphereFactor κ r)) r := by
  refine ((hasDerivAt_sphereFactor hκ hr).fun_div (hasDerivAt_id r) hr.1.ne').congr_deriv ?_
  dsimp only [id]; have hne := sphereFactor_ne_zero hκ hr; have hrne := hr.1.ne'
  field_simp; rw [sq_sphereFactor_of_mem_Ioo hκ hr]; ring

/-- Derivative of `s ↦ s / sphereFactor κ s` on `(0, 1 / √κ)`. -/
theorem hasDerivAt_div_sphereFactor {κ r : ℝ} (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (fun s ↦ s / sphereFactor κ s) (1 / sphereFactor κ r ^ 3) r := by
  have hne := sphereFactor_ne_zero hκ hr
  refine ((hasDerivAt_id r).fun_div (hasDerivAt_sphereFactor hκ hr) hne).congr_deriv ?_
  dsimp only [id]; field_simp; rw [sq_sphereFactor_of_mem_Ioo hκ hr]; ring

/-- Derivative of `s ↦ 1 / sphereFactor κ s ^ m` on `(0, 1 / √κ)`. -/
theorem hasDerivAt_inv_pow_sphereFactor {κ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) (m : ℕ) :
    HasDerivAt (fun s ↦ 1 / sphereFactor κ s ^ m)
      ((m : ℝ) * κ * r / sphereFactor κ r ^ (m + 2)) r := by
  have hne := sphereFactor_ne_zero hκ hr
  have hpow := (hasDerivAt_sphereFactor hκ hr).fun_pow m
  refine ((hasDerivAt_const r (1 : ℝ)).fun_div hpow (pow_ne_zero m hne)).congr_deriv ?_
  rcases m with _ | m
  · simp
  · push_cast; field_simp; ring

/-- Derivative of `s ↦ s / sphereFactor κ s ^ m` on `(0, 1 / √κ)`. -/
theorem hasDerivAt_div_pow_sphereFactor {κ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) (m : ℕ) :
    HasDerivAt (fun s ↦ s / sphereFactor κ s ^ m)
      ((1 + ((m : ℝ) - 1) * κ * r ^ 2) / sphereFactor κ r ^ (m + 2)) r := by
  rw [show (fun s ↦ s / sphereFactor κ s ^ m) = fun s ↦ s * (1 / sphereFactor κ s ^ m) from
    funext fun _ ↦ div_eq_mul_one_div _ _]
  refine ((hasDerivAt_id r).fun_mul (hasDerivAt_inv_pow_sphereFactor hκ hr m)).congr_deriv ?_
  have hne := sphereFactor_ne_zero hκ hr
  have h1 : 1 * (1 / sphereFactor κ r ^ m) + r * ((m : ℝ) * κ * r / sphereFactor κ r ^ (m + 2)) =
      (sphereFactor κ r ^ 2 + (m : ℝ) * κ * r ^ 2) / sphereFactor κ r ^ (m + 2) := by
    field_simp; ring
  dsimp only [id]; rw [h1, sq_sphereFactor_of_mem_Ioo hκ hr]; ring

/-- Derivative of `s ↦ sphereFactor κ s ^ p` (`p : ℝ`) on `(0, 1 / √κ)`. -/
theorem hasDerivAt_rpow_sphereFactor {κ r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) (p : ℝ) :
    HasDerivAt (fun s ↦ sphereFactor κ s ^ p) (-p * κ * r * sphereFactor κ r ^ (p - 2)) r := by
  have hpos := sphereFactor_pos hκ hr
  refine ((hasDerivAt_sphereFactor hκ hr).rpow_const (p := p) (Or.inl hpos.ne')).congr_deriv ?_
  have hp2 : sphereFactor κ r ^ (p - 1) / sphereFactor κ r = sphereFactor κ r ^ (p - 2) := by
    rw [← Real.rpow_sub_one hpos.ne' (p - 1)]; ring_nf
  rw [show -κ * r / sphereFactor κ r * p * sphereFactor κ r ^ (p - 1) =
    -p * κ * r * (sphereFactor κ r ^ (p - 1) / sphereFactor κ r) by ring, hp2]

/-- Effective angular momentum parameter `L = l + (d - 3) / 2` on the `d`-sphere. -/
noncomputable def kcEffectiveL (l d : ℕ) : ℝ := (l : ℝ) + ((d : ℝ) - 3) / 2

lemma kcEffectiveL_def (l d : ℕ) : kcEffectiveL l d = (l : ℝ) + ((d : ℝ) - 3) / 2 := rfl
@[simp] lemma kcEffectiveL_succ_left (l d : ℕ) : kcEffectiveL (l + 1) d = kcEffectiveL l d + 1 := by
  rw [kcEffectiveL_def, kcEffectiveL_def, Nat.cast_add, Nat.cast_one]; ring

/-- For ambient dimension `d ≥ 2`, effective angular momentum satisfies `-1 < kcEffectiveL l d`. -/
theorem kcEffectiveL_gt_neg_one {l d : ℕ} (hd : 2 ≤ d) : -1 < kcEffectiveL l d := by
  rw [kcEffectiveL_def]; linarith [(Nat.ofNat_le_cast (α := ℝ)).mpr hd, Nat.cast_nonneg (α := ℝ) l]

/-- For ambient dimension `d ≥ 2`, `0 < 2 * kcEffectiveL l d + 3`. -/
theorem two_mul_kcEffectiveL_add_three_pos {l d : ℕ} (hd : 2 ≤ d) :
    0 < 2 * kcEffectiveL l d + 3 := by linarith [kcEffectiveL_gt_neg_one (l := l) hd]

/-- Reduced Kepler–Coulomb charge parameter `𝒬 = Q / (2 (L + 1) (L + 2))`. -/
noncomputable def kcReducedCharge (L Q : ℝ) : ℝ := Q / (2 * (L + 1) * (L + 2))

lemma kcReducedCharge_def (L Q : ℝ) : kcReducedCharge L Q = Q / (2 * (L + 1) * (L + 2)) := rfl

/-- Positivity of `kcReducedCharge L Q` for `-1 < L` and `0 < Q`. -/
theorem kcReducedCharge_pos {L Q : ℝ} (hL : -1 < L) (hQ : 0 < Q) : 0 < kcReducedCharge L Q := by
  rw [kcReducedCharge_def]
  have h1 : 0 < L + 1 := by linarith
  have h2 : 0 < L + 2 := by linarith
  positivity

/-- Exact inversion `2 (L + 1) (L + 2) 𝒬 = Q` for `L ≠ -1` and `L ≠ -2`. -/
theorem two_mul_add_one_mul_add_two_mul_kcReducedCharge {L Q : ℝ} (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    2 * (L + 1) * (L + 2) * kcReducedCharge L Q = Q := by
  rw [kcReducedCharge_def]
  exact mul_div_cancel₀ Q (mul_ne_zero (mul_ne_zero two_ne_zero (fun h ↦ hL₁ (by linarith)))
    (fun h ↦ hL₂ (by linarith)))

lemma div_two_mul_add_one_eq_kcReducedCharge {L Q : ℝ} (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    Q / (2 * (L + 1)) = (L + 2) * kcReducedCharge L Q := by
  rw [kcReducedCharge_def]
  have h1 : L + 1 ≠ 0 := fun h ↦ hL₁ (by linarith)
  have h2 : L + 2 ≠ 0 := fun h ↦ hL₂ (by linarith)
  field_simp

lemma div_two_mul_add_two_eq_kcReducedCharge {L Q : ℝ} (hL₁ : L ≠ -1) (hL₂ : L ≠ -2) :
    Q / (2 * (L + 2)) = (L + 1) * kcReducedCharge L Q := by
  rw [kcReducedCharge_def]
  have h1 : L + 1 ≠ 0 := fun h ↦ hL₁ (by linarith)
  have h2 : L + 2 ≠ 0 := fun h ↦ hL₂ (by linarith)
  field_simp

/-- Effective radial Kepler–Coulomb potential `L (L + 1) / r² - (Q / r) f(r)` on the sphere. -/
noncomputable def kcSpherePotential (κ L Q r : ℝ) : ℝ :=
  L * (L + 1) / r ^ 2 - Q / r * sphereFactor κ r

lemma kcSpherePotential_def (κ L Q r : ℝ) :
    kcSpherePotential κ L Q r = L * (L + 1) / r ^ 2 - Q / r * sphereFactor κ r := rfl

/-- The `m`-term extended Kepler–Coulomb potential on the sphere with parameters `B₁, …, B₂ₘ`. -/
noncomputable def extendedKCPotential (κ L Q : ℝ) (m : ℕ) (B : ℕ → ℝ) (r : ℝ) : ℝ :=
  L * (L + 1) / r ^ 2 - Q / r * sphereFactor κ r +
    κ * ∑ k ∈ Finset.Icc 1 m, (B (2 * k - 1) * r / sphereFactor κ r ^ (2 * k - 1) +
      B (2 * k) / sphereFactor κ r ^ (2 * k))

lemma extendedKCPotential_def (κ L Q : ℝ) (m : ℕ) (B : ℕ → ℝ) (r : ℝ) :
    extendedKCPotential κ L Q m B r = L * (L + 1) / r ^ 2 - Q / r * sphereFactor κ r +
      κ * ∑ k ∈ Finset.Icc 1 m, (B (2 * k - 1) * r / sphereFactor κ r ^ (2 * k - 1) +
        B (2 * k) / sphereFactor κ r ^ (2 * k)) := rfl

@[simp] lemma extendedKCPotential_zero (κ L Q : ℝ) (B : ℕ → ℝ) (r : ℝ) :
    extendedKCPotential κ L Q 0 B r = kcSpherePotential κ L Q r := by
  simp [extendedKCPotential_def, kcSpherePotential_def]

lemma extendedKCPotential_succ (κ L Q : ℝ) (m : ℕ) (B : ℕ → ℝ) (r : ℝ) :
    extendedKCPotential κ L Q (m + 1) B r = extendedKCPotential κ L Q m B r +
      κ * (B (2 * m + 1) * r / sphereFactor κ r ^ (2 * m + 1) +
        B (2 * m + 2) / sphereFactor κ r ^ (2 * m + 2)) := by
  rw [extendedKCPotential_def, extendedKCPotential_def, Finset.sum_Icc_succ_top (by omega)]
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]; ring

/-- Explicit expansion of `extendedKCPotential` for the first extension `m = 1`. -/
theorem extendedKCPotential_one (κ L Q : ℝ) (B : ℕ → ℝ) (r : ℝ) :
    extendedKCPotential κ L Q 1 B r = L * (L + 1) / r ^ 2 - Q / r * sphereFactor κ r +
      κ * B 1 * r / sphereFactor κ r + κ * B 2 / sphereFactor κ r ^ 2 := by
  rw [extendedKCPotential_succ, extendedKCPotential_zero, kcSpherePotential_def]
  simp only [mul_zero, zero_add, pow_one]; ring

/-- Explicit expansion of `extendedKCPotential` for the second extension `m = 2`. -/
theorem extendedKCPotential_two (κ L Q : ℝ) (B : ℕ → ℝ) (r : ℝ) :
    extendedKCPotential κ L Q 2 B r = L * (L + 1) / r ^ 2 - Q / r * sphereFactor κ r +
      κ * B 1 * r / sphereFactor κ r + κ * B 2 / sphereFactor κ r ^ 2 +
      κ * B 3 * r / sphereFactor κ r ^ 3 + κ * B 4 / sphereFactor κ r ^ 4 := by
  rw [extendedKCPotential_succ, extendedKCPotential_one]; ring

/-- Explicit expansion of `extendedKCPotential` for the third extension `m = 3`. -/
theorem extendedKCPotential_three (κ L Q : ℝ) (B : ℕ → ℝ) (r : ℝ) :
    extendedKCPotential κ L Q 3 B r = L * (L + 1) / r ^ 2 - Q / r * sphereFactor κ r +
      κ * B 1 * r / sphereFactor κ r + κ * B 2 / sphereFactor κ r ^ 2 +
      κ * B 3 * r / sphereFactor κ r ^ 3 + κ * B 4 / sphereFactor κ r ^ 4 +
      κ * B 5 * r / sphereFactor κ r ^ 5 + κ * B 6 / sphereFactor κ r ^ 6 := by
  rw [extendedKCPotential_succ, extendedKCPotential_two]; ring

/-! ### 2. Deformed and Position-Dependent-Mass Schrödinger Operators -/

/-- Deformed kinetic energy operator `π̂ᵣ² ψ(r) = -√f(r) d/dr (f(r) d/dr (√f(r) ψ(r)))`. -/
noncomputable def deformedKineticOp (f ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -√(f r) * deriv (fun s ↦ f s * deriv (fun t ↦ √(f t) * ψ t) s) r

lemma deformedKineticOp_def (f ψ : ℝ → ℝ) (r : ℝ) : deformedKineticOp f ψ r =
    -√(f r) * deriv (fun s ↦ f s * deriv (fun t ↦ √(f t) * ψ t) s) r := rfl
@[simp] lemma deformedKineticOp_zero_right (f : ℝ → ℝ) (r : ℝ) : deformedKineticOp f 0 r = 0 := by
  simp [deformedKineticOp_def]

lemma deformedKineticOp_const_mul (f : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    deformedKineticOp f (fun s ↦ c * ψ s) r = c * deformedKineticOp f ψ r := by
  rw [deformedKineticOp_def, deformedKineticOp_def]
  have h1 : (fun t ↦ √(f t) * (c * ψ t)) = fun t ↦ c * (√(f t) * ψ t) := funext fun _ ↦ by ring
  have h2 : (fun s ↦ f s * deriv (fun t ↦ √(f t) * (c * ψ t)) s) =
      fun s ↦ c * (f s * deriv (fun t ↦ √(f t) * ψ t) s) := by
    ext s; rw [h1, deriv_const_mul_field]; ring
  rw [h2, deriv_const_mul_field]; ring

lemma deformedKineticOp_congr {f₁ f₂ ψ₁ ψ₂ : ℝ → ℝ} {r : ℝ}
    (hf : f₁ =ᶠ[𝓝 r] f₂) (hψ : ψ₁ =ᶠ[𝓝 r] ψ₂) :
    deformedKineticOp f₁ ψ₁ r = deformedKineticOp f₂ ψ₂ r := by
  rw [deformedKineticOp_def, deformedKineticOp_def, hf.self_of_nhds]; congr 1
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hf, hf.eventually_nhds, hψ.eventually_nhds] with s hfs hfn hψn
  rw [hfs]; congr 1
  exact Filter.EventuallyEq.deriv_eq (by filter_upwards [hfn, hψn] with t hft hψt; rw [hft, hψt])

/-- Deformed Schrödinger operator `(π̂ᵣ² + V(r)) ψ(r)`. -/
noncomputable def deformedSchrodingerOp (f V ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deformedKineticOp f ψ r + V r * ψ r

lemma deformedSchrodingerOp_def (f V ψ : ℝ → ℝ) (r : ℝ) :
    deformedSchrodingerOp f V ψ r = deformedKineticOp f ψ r + V r * ψ r := rfl
@[simp] lemma deformedSchrodingerOp_zero_right (f V : ℝ → ℝ) (r : ℝ) :
    deformedSchrodingerOp f V 0 r = 0 := by simp [deformedSchrodingerOp_def]
lemma deformedSchrodingerOp_const_mul (f V : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    deformedSchrodingerOp f V (fun s ↦ c * ψ s) r = c * deformedSchrodingerOp f V ψ r := by
  rw [deformedSchrodingerOp_def, deformedSchrodingerOp_def, deformedKineticOp_const_mul]; ring
lemma deformedSchrodingerOp_congr {f₁ f₂ V₁ V₂ ψ₁ ψ₂ : ℝ → ℝ} {r : ℝ}
    (hf : f₁ =ᶠ[𝓝 r] f₂) (hV : V₁ r = V₂ r) (hψ : ψ₁ =ᶠ[𝓝 r] ψ₂) :
    deformedSchrodingerOp f₁ V₁ ψ₁ r = deformedSchrodingerOp f₂ V₂ ψ₂ r := by
  rw [deformedSchrodingerOp_def, deformedSchrodingerOp_def, deformedKineticOp_congr hf hψ,
    hV, hψ.self_of_nhds]

/-- Mustafa–Mazharimousavi position-dependent-mass kinetic operator
`-m(r)^{-1/4} d/dr (m(r)^{-1/2} d/dr (m(r)^{-1/4} ψ(r)))`. -/
noncomputable def pdmKineticOp (mass ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(mass r) ^ (-(1 / 4 : ℝ)) * deriv (fun s ↦ (mass s) ^ (-(1 / 2 : ℝ)) *
    deriv (fun t ↦ (mass t) ^ (-(1 / 4 : ℝ)) * ψ t) s) r

lemma pdmKineticOp_def (mass ψ : ℝ → ℝ) (r : ℝ) : pdmKineticOp mass ψ r =
    -(mass r) ^ (-(1 / 4 : ℝ)) * deriv (fun s ↦ (mass s) ^ (-(1 / 2 : ℝ)) *
      deriv (fun t ↦ (mass t) ^ (-(1 / 4 : ℝ)) * ψ t) s) r := rfl

private lemma inv_sq_rpow_neg_quarter {x : ℝ} (hx : 0 < x) : (1 / x ^ 2) ^ (-(1 / 4 : ℝ)) = √x := by
  have h1 : 1 / x ^ 2 = x ^ (-2 : ℝ) := by rw [one_div, Real.rpow_neg hx.le]; norm_cast
  rw [h1, ← Real.rpow_mul hx.le, show (-2 : ℝ) * -(1 / 4 : ℝ) = 1 / 2 by ring, Real.sqrt_eq_rpow]

private lemma inv_sq_rpow_neg_half {x : ℝ} (hx : 0 < x) : (1 / x ^ 2) ^ (-(1 / 2 : ℝ)) = x := by
  have h1 : 1 / x ^ 2 = x ^ (-2 : ℝ) := by rw [one_div, Real.rpow_neg hx.le]; norm_cast
  rw [h1, ← Real.rpow_mul hx.le, show (-2 : ℝ) * -(1 / 2 : ℝ) = 1 by ring, Real.rpow_one]

/-- **Mustafa–Mazharimousavi PDM equivalence**: for `mass(s) = 1 / f(s)²` with `f > 0` on an open
neighborhood `U` of `r`, `pdmKineticOp mass ψ r = deformedKineticOp f ψ r` for every `ψ`. -/
theorem pdmKineticOp_eq_deformedKineticOp {f : ℝ → ℝ} {U : Set ℝ} {r : ℝ}
    (hr : r ∈ U) (hU : IsOpen U) (hf : ∀ s ∈ U, 0 < f s) (ψ : ℝ → ℝ) :
    pdmKineticOp (fun s ↦ 1 / (f s) ^ 2) ψ r = deformedKineticOp f ψ r := by
  rw [pdmKineticOp_def, deformedKineticOp_def, inv_sq_rpow_neg_quarter (hf r hr)]; congr 1
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hU.mem_nhds hr] with s hs
  rw [inv_sq_rpow_neg_half (hf s hs)]; congr 1
  exact Filter.EventuallyEq.deriv_eq (by
    filter_upwards [hU.mem_nhds hs] with t ht; rw [inv_sq_rpow_neg_quarter (hf t ht)])

private lemma sqrt_mul_rpow_neg_half {x : ℝ} (hx : 0 < x) : √x * x ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
private lemma sqrt_div_self_eq_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    √x / x = x ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hx.ne']; ring_nf
private lemma hasDerivAt_of_contDiffAt_two {g : ℝ → ℝ} {r : ℝ} (hg : ContDiffAt ℝ 2 g r) :
    HasDerivAt g (deriv g r) r := (hg.differentiableAt (by norm_num)).hasDerivAt
private lemma hasDerivAt_deriv_of_contDiffAt_two {g : ℝ → ℝ} {r : ℝ} (hg : ContDiffAt ℝ 2 g r) :
    HasDerivAt (deriv g) (deriv (deriv g) r) r :=
  ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt

/-- Expanded second-order differential expression for `deformedKineticOp f ψ r` when `0 < f r` and
`f, ψ` are `C²` at `r`. -/
theorem deformedKineticOp_eq_of_contDiffAt {f ψ : ℝ → ℝ} {r : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 2 f r) (hψ : ContDiffAt ℝ 2 ψ r) :
    deformedKineticOp f ψ r = -f r ^ 2 * deriv (deriv ψ) r - 2 * f r * deriv f r * deriv ψ r -
      (f r * deriv (deriv f) r / 2 + deriv f r ^ 2 / 4) * ψ r := by
  have dinner : (fun s ↦ f s * deriv (fun t ↦ √(f t) * ψ t) s) =ᶠ[𝓝 r]
      fun s ↦ √(f s) * (deriv f s / 2 * ψ s + f s * deriv ψ s) := by
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hf_pos),
      (hf.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num),
      (hψ.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)]
      with s hs_pos hfs hψs
    rw [((hfs.hasDerivAt.sqrt hs_pos.ne').fun_mul hψs.hasDerivAt).deriv]
    have hne : √(f s) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    field_simp; rw [Real.sq_sqrt hs_pos.le]; ring
  have hdf1 := hasDerivAt_of_contDiffAt_two hf
  have hlin := (((hasDerivAt_deriv_of_contDiffAt_two hf).div_const 2).fun_mul
    (hasDerivAt_of_contDiffAt_two hψ)).fun_add
      (hdf1.fun_mul (hasDerivAt_deriv_of_contDiffAt_two hψ))
  rw [deformedKineticOp_def, dinner.deriv_eq, ((hdf1.sqrt hf_pos.ne').fun_mul hlin).deriv]
  have hne : √(f r) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
  field_simp; rw [Real.sq_sqrt hf_pos.le]; ring

/-- Gauge reduction of `deformedKineticOp`: when `0 < f` near `r`, pulling out `f(s)^{-1/2}`
eliminates the inner `√f` factor, yielding `-√(f r) * deriv (fun s ↦ f s * deriv g s) r`. -/
theorem deformedKineticOp_rpow_neg_half_mul {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ᶠ s in 𝓝 r, 0 < f s) (g : ℝ → ℝ) :
    deformedKineticOp f (fun s ↦ (f s) ^ (-(1 / 2 : ℝ)) * g s) r =
      -√(f r) * deriv (fun s ↦ f s * deriv g s) r := by
  rw [deformedKineticOp_def]; congr 1
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hf.eventually_nhds] with s hs; congr 1
  exact Filter.EventuallyEq.deriv_eq (by
    filter_upwards [hs] with t ht; rw [← mul_assoc, sqrt_mul_rpow_neg_half ht, one_mul])

/-- Coordinate-gauge reduction for `sphereFactor κ`: under `ψ(s) = f(s)^{-1/2} G(arcsin(√κ s))`,
`deformedKineticOp (sphereFactor κ)` becomes `-κ f(r)^{-1/2} G''(arcsin(√κ r))`. -/
theorem deformedKineticOp_sphereFactor_comp_arcsin {κ r : ℝ} {G : ℝ → ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ))
    (hG : ContDiffAt ℝ 2 G (Real.arcsin (√κ * r))) :
    deformedKineticOp (sphereFactor κ)
        (fun s ↦ (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) * G (Real.arcsin (√κ * s))) r =
      -κ * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) * deriv (deriv G) (Real.arcsin (√κ * r)) := by
  have hmem : Set.Ioo 0 (1 / √κ) ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
  rw [deformedKineticOp_rpow_neg_half_mul
    (Filter.eventually_of_mem hmem fun _ hs ↦ sphereFactor_pos hκ hs)]
  have hG_ev : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ G (Real.arcsin (√κ * s)) :=
    (hasDerivAt_arcsin_sqrt_mul hκ hr).continuousAt.eventually
      ((hG.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  have hsimp : (fun s ↦ sphereFactor κ s * deriv (fun t ↦ G (Real.arcsin (√κ * t))) s) =ᶠ[𝓝 r]
      fun s ↦ √κ * deriv G (Real.arcsin (√κ * s)) := by
    filter_upwards [hmem, hG_ev] with s hs hGs
    have hd : HasDerivAt (fun t ↦ G (Real.arcsin (√κ * t)))
        (deriv G (Real.arcsin (√κ * s)) * (√κ / sphereFactor κ s)) s :=
      hGs.hasDerivAt.comp s (hasDerivAt_arcsin_sqrt_mul hκ hs)
    rw [hd.deriv]; have hne := sphereFactor_ne_zero hκ hs; field_simp
  have hdG2 : HasDerivAt (fun s ↦ deriv G (Real.arcsin (√κ * s)))
      (deriv (deriv G) (Real.arcsin (√κ * r)) * (√κ / sphereFactor κ r)) r := by
    simpa [Function.comp_def, mul_comm] using
      (hasDerivAt_deriv_of_contDiffAt_two hG).scomp r (hasDerivAt_arcsin_sqrt_mul hκ hr)
  rw [hsimp.deriv_eq, (hdG2.const_mul √κ).deriv,
    show -√(sphereFactor κ r) * (√κ * (deriv (deriv G) (Real.arcsin (√κ * r)) *
      (√κ / sphereFactor κ r))) = -(√κ * √κ) * (√(sphereFactor κ r) / sphereFactor κ r) *
        deriv (deriv G) (Real.arcsin (√κ * r)) by ring,
    Real.mul_self_sqrt hκ.le, sqrt_div_self_eq_rpow_neg_half (sphereFactor_pos hκ hr)]

/-! ### 3. Deformed Supersymmetric Quantum Mechanics (DSUSY) -/

/-- First-order DSUSY intertwining operator `Â⁺ ψ(r) = -√f(r) d/dr (√f(r) ψ(r)) + W(r) ψ(r)`. -/
noncomputable def dsusyOpPos (f W ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -√(f r) * deriv (fun t ↦ √(f t) * ψ t) r + W r * ψ r

lemma dsusyOpPos_def (f W ψ : ℝ → ℝ) (r : ℝ) :
    dsusyOpPos f W ψ r = -√(f r) * deriv (fun t ↦ √(f t) * ψ t) r + W r * ψ r := rfl

/-- First-order DSUSY annihilation operator `Â⁻ ψ(r) = √f(r) d/dr (√f(r) ψ(r)) + W(r) ψ(r)`. -/
noncomputable def dsusyOpNeg (f W ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  √(f r) * deriv (fun t ↦ √(f t) * ψ t) r + W r * ψ r

lemma dsusyOpNeg_def (f W ψ : ℝ → ℝ) (r : ℝ) :
    dsusyOpNeg f W ψ r = √(f r) * deriv (fun t ↦ √(f t) * ψ t) r + W r * ψ r := rfl

/-- First DSUSY partner potential `V₁(r) = W(r)² - f(r) W'(r)`. -/
noncomputable def dsusyPartnerPot₁ (f W : ℝ → ℝ) (r : ℝ) : ℝ := W r ^ 2 - f r * deriv W r
lemma dsusyPartnerPot₁_def (f W : ℝ → ℝ) (r : ℝ) :
    dsusyPartnerPot₁ f W r = W r ^ 2 - f r * deriv W r := rfl

/-- Second DSUSY partner potential `V₂(r) = W(r)² + f(r) W'(r)`. -/
noncomputable def dsusyPartnerPot₂ (f W : ℝ → ℝ) (r : ℝ) : ℝ := W r ^ 2 + f r * deriv W r
lemma dsusyPartnerPot₂_def (f W : ℝ → ℝ) (r : ℝ) :
    dsusyPartnerPot₂ f W r = W r ^ 2 + f r * deriv W r := rfl

/-- First DSUSY partner Hamiltonian `Ĥ₁ = π̂ᵣ² + V₁(r) + E₀`. -/
noncomputable def dsusyHamiltonian₁ (f W : ℝ → ℝ) (E₀ : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deformedSchrodingerOp f (fun s ↦ dsusyPartnerPot₁ f W s + E₀) ψ r
lemma dsusyHamiltonian₁_def (f W : ℝ → ℝ) (E₀ : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    dsusyHamiltonian₁ f W E₀ ψ r =
      deformedSchrodingerOp f (fun s ↦ dsusyPartnerPot₁ f W s + E₀) ψ r := rfl

/-- Second DSUSY partner Hamiltonian `Ĥ₂ = π̂ᵣ² + V₂(r) + E₀`. -/
noncomputable def dsusyHamiltonian₂ (f W : ℝ → ℝ) (E₀ : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deformedSchrodingerOp f (fun s ↦ dsusyPartnerPot₂ f W s + E₀) ψ r
lemma dsusyHamiltonian₂_def (f W : ℝ → ℝ) (E₀ : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    dsusyHamiltonian₂ f W E₀ ψ r =
      deformedSchrodingerOp f (fun s ↦ dsusyPartnerPot₂ f W s + E₀) ψ r := rfl

@[simp] lemma dsusyOpPos_zero_right (f W : ℝ → ℝ) (r : ℝ) : dsusyOpPos f W 0 r = 0 := by
  simp [dsusyOpPos_def]
@[simp] lemma dsusyOpNeg_zero_right (f W : ℝ → ℝ) (r : ℝ) : dsusyOpNeg f W 0 r = 0 := by
  simp [dsusyOpNeg_def]
@[simp] lemma dsusyHamiltonian₁_zero_right (f W : ℝ → ℝ) (E₀ r : ℝ) :
    dsusyHamiltonian₁ f W E₀ 0 r = 0 := by simp [dsusyHamiltonian₁_def]
@[simp] lemma dsusyHamiltonian₂_zero_right (f W : ℝ → ℝ) (E₀ r : ℝ) :
    dsusyHamiltonian₂ f W E₀ 0 r = 0 := by simp [dsusyHamiltonian₂_def]

lemma dsusyOpPos_const_mul (f W : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    dsusyOpPos f W (fun s ↦ c * ψ s) r = c * dsusyOpPos f W ψ r := by
  rw [dsusyOpPos_def, dsusyOpPos_def,
    show (fun t ↦ √(f t) * (c * ψ t)) = fun t ↦ c * (√(f t) * ψ t) from funext fun _ ↦ by ring,
    deriv_const_mul_field]; ring

lemma dsusyOpNeg_const_mul (f W : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    dsusyOpNeg f W (fun s ↦ c * ψ s) r = c * dsusyOpNeg f W ψ r := by
  rw [dsusyOpNeg_def, dsusyOpNeg_def,
    show (fun t ↦ √(f t) * (c * ψ t)) = fun t ↦ c * (√(f t) * ψ t) from funext fun _ ↦ by ring,
    deriv_const_mul_field]; ring

lemma dsusyHamiltonian₁_const_mul (f W : ℝ → ℝ) (E₀ c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    dsusyHamiltonian₁ f W E₀ (fun s ↦ c * ψ s) r = c * dsusyHamiltonian₁ f W E₀ ψ r :=
  deformedSchrodingerOp_const_mul f _ c ψ r

lemma dsusyHamiltonian₂_const_mul (f W : ℝ → ℝ) (E₀ c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    dsusyHamiltonian₂ f W E₀ (fun s ↦ c * ψ s) r = c * dsusyHamiltonian₂ f W E₀ ψ r :=
  deformedSchrodingerOp_const_mul f _ c ψ r

lemma dsusyOpPos_congr {f W ψ₁ ψ₂ : ℝ → ℝ} {r : ℝ} (hψ : ψ₁ =ᶠ[𝓝 r] ψ₂) :
    dsusyOpPos f W ψ₁ r = dsusyOpPos f W ψ₂ r := by
  rw [dsusyOpPos_def, dsusyOpPos_def, hψ.self_of_nhds]
  congr 2; exact Filter.EventuallyEq.deriv_eq (hψ.mono fun _ ht ↦ by dsimp only; rw [ht])

lemma dsusyOpNeg_congr {f W ψ₁ ψ₂ : ℝ → ℝ} {r : ℝ} (hψ : ψ₁ =ᶠ[𝓝 r] ψ₂) :
    dsusyOpNeg f W ψ₁ r = dsusyOpNeg f W ψ₂ r := by
  rw [dsusyOpNeg_def, dsusyOpNeg_def, hψ.self_of_nhds]
  congr 2; exact Filter.EventuallyEq.deriv_eq (hψ.mono fun _ ht ↦ by dsimp only; rw [ht])

private lemma dsusyOpPos_neg_superpotential (f W ψ : ℝ → ℝ) (r : ℝ) :
    dsusyOpPos f (-W) ψ r = -dsusyOpNeg f W ψ r := by
  rw [dsusyOpPos_def, dsusyOpNeg_def, Pi.neg_apply]; ring
private lemma dsusyOpNeg_neg_superpotential (f W ψ : ℝ → ℝ) (r : ℝ) :
    dsusyOpNeg f (-W) ψ r = -dsusyOpPos f W ψ r := by
  rw [dsusyOpPos_def, dsusyOpNeg_def, Pi.neg_apply]; ring
private lemma dsusyPartnerPot₁_neg_superpotential (f W : ℝ → ℝ) (r : ℝ) :
    dsusyPartnerPot₁ f (-W) r = dsusyPartnerPot₂ f W r := by
  rw [dsusyPartnerPot₁_def, dsusyPartnerPot₂_def, Pi.neg_apply, deriv.neg]; ring
private lemma dsusyHamiltonian₁_neg_superpotential (f W : ℝ → ℝ) (E₀ : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    dsusyHamiltonian₁ f (-W) E₀ ψ r = dsusyHamiltonian₂ f W E₀ ψ r := by
  simp only [dsusyHamiltonian₁_def, dsusyHamiltonian₂_def, dsusyPartnerPot₁_neg_superpotential]

/-- Expanded first-order form of `dsusyOpPos` when `0 < f r` and `f, ψ` are differentiable
at `r`. -/
theorem dsusyOpPos_eq_of_differentiableAt {f W ψ : ℝ → ℝ} {r : ℝ}
    (hf_pos : 0 < f r) (hf : DifferentiableAt ℝ f r) (hψ : DifferentiableAt ℝ ψ r) :
    dsusyOpPos f W ψ r = -f r * deriv ψ r + (W r - deriv f r / 2) * ψ r := by
  rw [dsusyOpPos_def, ((hf.hasDerivAt.sqrt hf_pos.ne').fun_mul hψ.hasDerivAt).deriv]
  have hne : √(f r) ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
  field_simp; rw [Real.sq_sqrt hf_pos.le]; ring

/-- Expanded first-order form of `dsusyOpNeg` when `0 < f r` and `f, ψ` are differentiable
at `r`. -/
theorem dsusyOpNeg_eq_of_differentiableAt {f W ψ : ℝ → ℝ} {r : ℝ}
    (hf_pos : 0 < f r) (hf : DifferentiableAt ℝ f r) (hψ : DifferentiableAt ℝ ψ r) :
    dsusyOpNeg f W ψ r = f r * deriv ψ r + (W r + deriv f r / 2) * ψ r := by
  have h := dsusyOpPos_eq_of_differentiableAt (W := -W) hf_pos hf hψ
  rw [dsusyOpPos_neg_superpotential, Pi.neg_apply] at h; linarith

/-- Unconditional operator sum identity `Â⁺_W ψ + Â⁻_{W'} ψ = (W + W') ψ`, valid without any
positivity or differentiability assumptions. -/
@[simp] theorem dsusyOpPos_add_dsusyOpNeg (f W W' ψ : ℝ → ℝ) (r : ℝ) :
    dsusyOpPos f W ψ r + dsusyOpNeg f W' ψ r = (W r + W' r) * ψ r := by
  rw [dsusyOpPos_def, dsusyOpNeg_def]; ring

/-- **Algebraic excited-state reduction**: whenever `Â⁻_{W'} ψ'₀(r) = 0`, the action of `Â⁺_W`
collapses unconditionally to multiplication by `W'(r) + W(r)`. -/
theorem dsusyOpPos_eq_of_dsusyOpNeg_eq_zero {f W W' ψ'₀ : ℝ → ℝ} {r : ℝ}
    (h : dsusyOpNeg f W' ψ'₀ r = 0) : dsusyOpPos f W ψ'₀ r = (W' r + W r) * ψ'₀ r := by
  linarith [dsusyOpPos_add_dsusyOpNeg f W W' ψ'₀ r]

/-- Pointwise factorization `Â⁺ Â⁻ ψ + E₀ ψ = Ĥ₁ ψ` when `0 < f r`, `f, ψ` are `C²` at `r`, and
`W` is differentiable at `r`. -/
theorem dsusyOpPos_dsusyOpNeg_add_eq {f W ψ : ℝ → ℝ} {r : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 2 f r) (hW : DifferentiableAt ℝ W r)
    (hψ : ContDiffAt ℝ 2 ψ r) (E₀ : ℝ) :
    dsusyOpPos f W (dsusyOpNeg f W ψ) r + E₀ * ψ r = dsusyHamiltonian₁ f W E₀ ψ r := by
  let u : ℝ → ℝ := fun t ↦ √(f t) * ψ t
  have hu : ContDiffAt ℝ 2 u r := (hf.sqrt hf_pos.ne').mul hψ
  have hprod_ev : (fun s ↦ √(f s) * dsusyOpNeg f W ψ s) =ᶠ[𝓝 r]
      fun s ↦ f s * deriv u s + W s * u s := by
    filter_upwards [(hf.continuousAt.eventually (lt_mem_nhds hf_pos)).mono fun _ hs ↦ hs.le]
      with s hs
    rw [dsusyOpNeg_def, show √(f s) * (√(f s) * deriv u s + W s * ψ s) =
      (√(f s) * √(f s)) * deriv u s + W s * (√(f s) * ψ s) by ring, Real.mul_self_sqrt hs]
  have hfu_diff : DifferentiableAt ℝ (fun s ↦ f s * deriv u s) r :=
    (hasDerivAt_of_contDiffAt_two hf).differentiableAt.mul
      (hasDerivAt_deriv_of_contDiffAt_two hu).differentiableAt
  have hWu_deriv := hW.hasDerivAt.fun_mul (hasDerivAt_of_contDiffAt_two hu)
  rw [dsusyOpPos_def, hprod_ev.deriv_eq, (hfu_diff.hasDerivAt.fun_add hWu_deriv).deriv,
    dsusyOpNeg_def, dsusyHamiltonian₁_def, deformedSchrodingerOp_def, deformedKineticOp_def,
    dsusyPartnerPot₁_def]
  dsimp only [u]
  rw [show -√(f r) * (deriv (fun s ↦ f s * deriv (fun t ↦ √(f t) * ψ t) s) r +
      (deriv W r * (√(f r) * ψ r) + W r * deriv (fun t ↦ √(f t) * ψ t) r)) +
      W r * (√(f r) * deriv (fun t ↦ √(f t) * ψ t) r + W r * ψ r) + E₀ * ψ r =
    -√(f r) * deriv (fun s ↦ f s * deriv (fun t ↦ √(f t) * ψ t) s) r +
      (W r ^ 2 - (√(f r) * √(f r)) * deriv W r + E₀) * ψ r by ring, Real.mul_self_sqrt hf_pos.le]

/-- Pointwise factorization `Â⁻ Â⁺ ψ + E₀ ψ = Ĥ₂ ψ` when `0 < f r`, `f, ψ` are `C²` at `r`, and
`W` is differentiable at `r`. -/
theorem dsusyOpNeg_dsusyOpPos_add_eq {f W ψ : ℝ → ℝ} {r : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 2 f r) (hW : DifferentiableAt ℝ W r)
    (hψ : ContDiffAt ℝ 2 ψ r) (E₀ : ℝ) :
    dsusyOpNeg f W (dsusyOpPos f W ψ) r + E₀ * ψ r = dsusyHamiltonian₂ f W E₀ ψ r := by
  have h := dsusyOpPos_dsusyOpNeg_add_eq (W := -W) hf_pos hf hW.neg hψ E₀
  have hneg : dsusyOpNeg f (-W) ψ = fun s ↦ (-1 : ℝ) * dsusyOpPos f W ψ s :=
    funext fun s ↦ by rw [dsusyOpNeg_neg_superpotential]; ring
  rw [hneg, dsusyOpPos_const_mul, dsusyOpPos_neg_superpotential,
    dsusyHamiltonian₁_neg_superpotential] at h; linarith

/-- Partner Hamiltonian factorization `Â⁺ Â⁻ ψ + E₀ ψ = Ĥ₁ ψ` on an open set `U`. -/
theorem dsusyOpPos_dsusyOpNeg_add_eq_of_isOpen {f W ψ : ℝ → ℝ} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hr : r ∈ U) (hf_pos : ∀ s ∈ U, 0 < f s)
    (hf : ContDiffOn ℝ 2 f U) (hW : ContDiffOn ℝ 1 W U) (hψ : ContDiffOn ℝ 2 ψ U) (E₀ : ℝ) :
    dsusyOpPos f W (dsusyOpNeg f W ψ) r + E₀ * ψ r = dsusyHamiltonian₁ f W E₀ ψ r :=
  dsusyOpPos_dsusyOpNeg_add_eq (hf_pos r hr) (hf.contDiffAt (hU.mem_nhds hr))
    ((hW.contDiffAt (hU.mem_nhds hr)).differentiableAt one_ne_zero)
    (hψ.contDiffAt (hU.mem_nhds hr)) E₀

/-- Partner Hamiltonian factorization `Â⁻ Â⁺ ψ + E₀ ψ = Ĥ₂ ψ` on an open set `U`. -/
theorem dsusyOpNeg_dsusyOpPos_add_eq_of_isOpen {f W ψ : ℝ → ℝ} {U : Set ℝ} {r : ℝ}
    (hU : IsOpen U) (hr : r ∈ U) (hf_pos : ∀ s ∈ U, 0 < f s)
    (hf : ContDiffOn ℝ 2 f U) (hW : ContDiffOn ℝ 1 W U) (hψ : ContDiffOn ℝ 2 ψ U) (E₀ : ℝ) :
    dsusyOpNeg f W (dsusyOpPos f W ψ) r + E₀ * ψ r = dsusyHamiltonian₂ f W E₀ ψ r :=
  dsusyOpNeg_dsusyOpPos_add_eq (hf_pos r hr) (hf.contDiffAt (hU.mem_nhds hr))
    ((hW.contDiffAt (hU.mem_nhds hr)).differentiableAt one_ne_zero)
    (hψ.contDiffAt (hU.mem_nhds hr)) E₀

private lemma dsusyOpNeg_add_of_differentiableAt {f W φ₁ φ₂ : ℝ → ℝ} {r : ℝ}
    (hf_pos : 0 < f r) (hf : DifferentiableAt ℝ f r)
    (hφ₁ : DifferentiableAt ℝ φ₁ r) (hφ₂ : DifferentiableAt ℝ φ₂ r) :
    dsusyOpNeg f W (fun s ↦ φ₁ s + φ₂ s) r = dsusyOpNeg f W φ₁ r + dsusyOpNeg f W φ₂ r := by
  have hsq := (hf.hasDerivAt.sqrt hf_pos.ne').differentiableAt
  have hd : deriv (fun t ↦ √(f t) * (φ₁ t + φ₂ t)) r =
      deriv (fun t ↦ √(f t) * φ₁ t) r + deriv (fun t ↦ √(f t) * φ₂ t) r := by
    rw [show (fun t ↦ √(f t) * (φ₁ t + φ₂ t)) = fun t ↦ √(f t) * φ₁ t + √(f t) * φ₂ t from
      funext fun _ ↦ mul_add _ _ _]
    exact (((hsq.mul hφ₁).hasDerivAt).fun_add ((hsq.mul hφ₂).hasDerivAt)).deriv
  rw [dsusyOpNeg_def, dsusyOpNeg_def, dsusyOpNeg_def, hd]; ring

/-- **First DSUSY intertwining identity** `Â⁻ Ĥ₁ ψ = Ĥ₂ Â⁻ ψ` when `0 < f r`, `f, ψ` are `C³` at
`r`, and `W` is `C²` at `r`. -/
theorem dsusyOpNeg_dsusyHamiltonian₁ {f W ψ : ℝ → ℝ} {r : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 3 f r) (hW : ContDiffAt ℝ 2 W r)
    (hψ : ContDiffAt ℝ 3 ψ r) (E₀ : ℝ) :
    dsusyOpNeg f W (dsusyHamiltonian₁ f W E₀ ψ) r =
      dsusyHamiltonian₂ f W E₀ (dsusyOpNeg f W ψ) r := by
  have hf2 : ContDiffAt ℝ 2 f r := hf.of_le (by norm_num)
  have hf1 : ContDiffAt ℝ 1 f r := hf.of_le (by norm_num)
  have hW1 : ContDiffAt ℝ 1 W r := hW.of_le (by norm_num)
  have hψ2 : ContDiffAt ℝ 2 ψ r := hψ.of_le (by norm_num)
  have hfact_ev : dsusyHamiltonian₁ f W E₀ ψ =ᶠ[𝓝 r]
      fun s ↦ dsusyOpPos f W (dsusyOpNeg f W ψ) s + E₀ * ψ s := by
    filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hf_pos),
      hf.eventually (by simp), hW.eventually (by simp), hψ.eventually (by simp)]
      with s hs_pos hfs hWs hψs
    exact (dsusyOpPos_dsusyOpNeg_add_eq hs_pos (hfs.of_le (by norm_num))
      (hWs.differentiableAt (by norm_num)) (hψs.of_le (by norm_num)) E₀).symm
  have hφ_cd : ContDiffAt ℝ 2 (dsusyOpNeg f W ψ) r := by
    have hu : ContDiffAt ℝ 3 (fun t ↦ √(f t) * ψ t) r := (hf.sqrt hf_pos.ne').mul hψ
    have hdu : ContDiffAt ℝ 2 (deriv (fun t ↦ √(f t) * ψ t)) r := by
      simpa using hu.derivWithin (m := 2) (by norm_num)
    exact ((hf2.sqrt hf_pos.ne').mul hdu).add (hW.mul hψ2)
  have hpos_cd : ContDiffAt ℝ 1 (dsusyOpPos f W (dsusyOpNeg f W ψ)) r := by
    have hv : ContDiffAt ℝ 2 (fun t ↦ √(f t) * dsusyOpNeg f W ψ t) r :=
      (hf2.sqrt hf_pos.ne').mul hφ_cd
    have hdv : ContDiffAt ℝ 1 (deriv (fun t ↦ √(f t) * dsusyOpNeg f W ψ t)) r := by
      simpa using hv.derivWithin (m := 1) (by norm_num)
    exact (((hf1.sqrt hf_pos.ne').neg).mul hdv).add (hW1.mul (hφ_cd.of_le (by norm_num)))
  rw [dsusyOpNeg_congr hfact_ev,
    dsusyOpNeg_add_of_differentiableAt hf_pos (hf.differentiableAt (by norm_num))
      (hpos_cd.differentiableAt one_ne_zero) ((hψ.differentiableAt (by norm_num)).const_mul E₀),
    dsusyOpNeg_const_mul,
    ← dsusyOpNeg_dsusyOpPos_add_eq hf_pos hf2 (hW.differentiableAt (by norm_num)) hφ_cd E₀]

/-- **Second DSUSY intertwining identity** `Â⁺ Ĥ₂ ψ = Ĥ₁ Â⁺ ψ` when `0 < f r`, `f, ψ` are `C³` at
`r`, and `W` is `C²` at `r`. -/
theorem dsusyOpPos_dsusyHamiltonian₂ {f W ψ : ℝ → ℝ} {r : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 3 f r) (hW : ContDiffAt ℝ 2 W r)
    (hψ : ContDiffAt ℝ 3 ψ r) (E₀ : ℝ) :
    dsusyOpPos f W (dsusyHamiltonian₂ f W E₀ ψ) r =
      dsusyHamiltonian₁ f W E₀ (dsusyOpPos f W ψ) r := by
  have h := dsusyOpNeg_dsusyHamiltonian₁ (W := -W) hf_pos hf hW.neg hψ E₀
  have hneg : dsusyOpNeg f (-W) ψ = fun s ↦ (-1 : ℝ) * dsusyOpPos f W ψ s :=
    funext fun s ↦ by rw [dsusyOpNeg_neg_superpotential]; ring
  have hrhs : dsusyHamiltonian₂ f (-W) E₀ (dsusyOpNeg f (-W) ψ) r =
      -dsusyHamiltonian₁ f W E₀ (dsusyOpPos f W ψ) r := by
    rw [hneg, dsusyHamiltonian₂_const_mul, ← dsusyHamiltonian₁_neg_superpotential, neg_neg]; ring
  rw [show dsusyHamiltonian₁ f (-W) E₀ ψ = dsusyHamiltonian₂ f W E₀ ψ from
      funext (dsusyHamiltonian₁_neg_superpotential f W E₀ ψ),
    dsusyOpNeg_neg_superpotential, hrhs] at h; linarith

/-- **Logarithmic superpotential formula**: for `0 < f r` and `0 < ψ₀ r`, `W(r)` equals
`-f(r) (d/dr) log ψ₀(r) - f'(r) / 2` if and only if `Â⁻ ψ₀(r) = 0`. -/
theorem superpotential_eq_neg_mul_deriv_log_sub_iff {f W ψ₀ : ℝ → ℝ} {r : ℝ}
    (hf_pos : 0 < f r) (hψ₀_pos : 0 < ψ₀ r)
    (hf : DifferentiableAt ℝ f r) (hψ₀ : DifferentiableAt ℝ ψ₀ r) :
    W r = -f r * deriv (fun s ↦ Real.log (ψ₀ s)) r - deriv f r / 2 ↔ dsusyOpNeg f W ψ₀ r = 0 := by
  rw [dsusyOpNeg_eq_of_differentiableAt hf_pos hf hψ₀, (hψ₀.hasDerivAt.log hψ₀_pos.ne').deriv]
  have hne : ψ₀ r ≠ 0 := hψ₀_pos.ne'
  refine ⟨fun hW ↦ by rw [hW]; field_simp; ring, fun h0 ↦ ?_⟩
  have hdiv : (f r * deriv ψ₀ r + (W r + deriv f r / 2) * ψ₀ r) / ψ₀ r = 0 := by rw [h0, zero_div]
  have hsplit : (f r * deriv ψ₀ r + (W r + deriv f r / 2) * ψ₀ r) / ψ₀ r =
      f r * (deriv ψ₀ r / ψ₀ r) + W r + deriv f r / 2 := by field_simp; ring
  linarith

/-- Annihilation `Â⁻ ψ₀ = 0` on an open set `U` for the exponential ground state
`ψ₀(s) = c f(s)^{-1/2} exp(-Φ(s))` whenever `Φ' = W / f` on `U`. -/
theorem dsusyOpNeg_exp_groundState_eq_zero {f W Φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf_pos : ∀ s ∈ U, 0 < f s) (hΦ : ∀ s ∈ U, HasDerivAt Φ (W s / f s) s)
    (c : ℝ) :
    ∀ s ∈ U, dsusyOpNeg f W (fun t ↦ c * (f t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ t)) s = 0 := by
  intro s hs; rw [dsusyOpNeg_def]
  have hprod : (fun t ↦ √(f t) * (c * (f t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ t))) =ᶠ[𝓝 s]
      fun t ↦ c * Real.exp (-Φ t) := by
    filter_upwards [hU.mem_nhds hs] with t ht
    rw [show √(f t) * (c * (f t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ t)) =
      c * (√(f t) * (f t) ^ (-(1 / 2 : ℝ))) * Real.exp (-Φ t) by ring,
      sqrt_mul_rpow_neg_half (hf_pos t ht), mul_one]
  rw [hprod.deriv_eq, (((hΦ s hs).fun_neg.exp).const_mul c).deriv,
    show √(f s) * (c * (Real.exp (-Φ s) * -(W s / f s))) +
      W s * (c * f s ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ s)) =
      -c * W s * (√(f s) / f s) * Real.exp (-Φ s) +
        c * W s * f s ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ s) by ring,
    sqrt_div_self_eq_rpow_neg_half (hf_pos s hs)]; ring

/-- `C²` regularity on an open set `U` of the exponential ground state
`ψ₀(s) = c f(s)^{-1/2} exp(-Φ(s))` when `f` is `C²`, `W` is `C¹`, and `Φ' = W / f` on `U`. -/
theorem contDiffOn_exp_groundState {f W Φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf_pos : ∀ s ∈ U, 0 < f s)
    (hf : ContDiffOn ℝ 2 f U) (hW : ContDiffOn ℝ 1 W U)
    (hΦ : ∀ s ∈ U, HasDerivAt Φ (W s / f s) s) (c : ℝ) :
    ContDiffOn ℝ 2 (fun s ↦ c * (f s) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ s)) U := by
  have hdΦ_cd : ContDiffOn ℝ 1 (deriv Φ) U :=
    (hW.div (hf.of_le one_le_two) fun s hs ↦ (hf_pos s hs).ne').congr fun s hs ↦ (hΦ s hs).deriv
  have hΦ_cd : ContDiffOn ℝ 2 Φ U := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨fun s hs ↦ (hΦ s hs).differentiableAt.differentiableWithinAt, by simp, hdΦ_cd⟩
  exact (contDiffOn_const.mul fun s hs ↦ (hf s hs).rpow_const_of_ne (hf_pos s hs).ne').mul
    hΦ_cd.neg.exp

/-- **Exponential ground-state theorem**: on an open set `U` where `0 < f`, `f` is `C²`, `W` is
`C¹`, and `Φ' = W / f`, `ψ₀(s) = c f(s)^{-1/2} exp(-Φ(s))` satisfies `Ĥ₁ ψ₀ = E₀ ψ₀`. -/
theorem dsusyHamiltonian₁_exp_groundState {f W Φ : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf_pos : ∀ s ∈ U, 0 < f s)
    (hf : ContDiffOn ℝ 2 f U) (hW : ContDiffOn ℝ 1 W U)
    (hΦ : ∀ s ∈ U, HasDerivAt Φ (W s / f s) s) (E₀ c : ℝ) :
    ∀ s ∈ U, dsusyHamiltonian₁ f W E₀
      (fun t ↦ c * (f t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ t)) s =
        E₀ * (c * (f s) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ s)) := by
  let ψ₀ : ℝ → ℝ := fun t ↦ c * (f t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ t)
  have hψ₀_cd := contDiffOn_exp_groundState hU hf_pos hf hW hΦ c
  have hann := dsusyOpNeg_exp_groundState_eq_zero hU hf_pos hΦ c
  intro s hs
  rw [← dsusyOpPos_dsusyOpNeg_add_eq_of_isOpen hU hs hf_pos hf hW hψ₀_cd E₀,
    dsusyOpPos_congr (ψ₂ := 0) (Filter.eventually_of_mem (hU.mem_nhds hs) hann),
    dsusyOpPos_zero_right, zero_add]

/-- Ground-state eigenvalue equation for `deformedSchrodingerOp f V` when `V = V₁ + E₀` on `U`. -/
theorem deformedSchrodingerOp_exp_groundState {f V W Φ : ℝ → ℝ} {U : Set ℝ} {E₀ : ℝ}
    (hU : IsOpen U) (hf_pos : ∀ s ∈ U, 0 < f s)
    (hf : ContDiffOn ℝ 2 f U) (hW : ContDiffOn ℝ 1 W U)
    (hV : ∀ s ∈ U, V s = dsusyPartnerPot₁ f W s + E₀)
    (hΦ : ∀ s ∈ U, HasDerivAt Φ (W s / f s) s) (c : ℝ) :
    ∀ s ∈ U, deformedSchrodingerOp f V
      (fun t ↦ c * (f t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ t)) s =
        E₀ * (c * (f s) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ s)) := fun s hs ↦ by
  rw [deformedSchrodingerOp_congr (V₂ := fun t ↦ dsusyPartnerPot₁ f W t + E₀)
      Filter.EventuallyEq.rfl (hV s hs) Filter.EventuallyEq.rfl, ← dsusyHamiltonian₁_def]
  exact dsusyHamiltonian₁_exp_groundState hU hf_pos hf hW hΦ E₀ c s hs

/-- **Automatic `C²` regularity in the two-step DSUSY hierarchy**: when `V'₁ + E₁ = V₂ + E₀` on an
open set `U`, the singular `f W''` terms cancel in `W' + W`, upgrading `ψ₁ = Â⁺_W ψ'₀` to `C²`
on `U` under only `C²` regularity of `f` and `C¹` regularity of `W, W'`. -/
theorem contDiffOn_dsusy_excitedState {f W W' Φ' : ℝ → ℝ} {U : Set ℝ} {E₀ E₁ : ℝ}
    (hU : IsOpen U) (hf_pos : ∀ s ∈ U, 0 < f s)
    (hf : ContDiffOn ℝ 2 f U) (hW : ContDiffOn ℝ 1 W U) (hW' : ContDiffOn ℝ 1 W' U)
    (hpot : ∀ s ∈ U, dsusyPartnerPot₁ f W' s + E₁ = dsusyPartnerPot₂ f W s + E₀)
    (hΦ' : ∀ s ∈ U, HasDerivAt Φ' (W' s / f s) s) (c : ℝ) :
    ContDiffOn ℝ 2
      (dsusyOpPos f W (fun t ↦ c * (f t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ' t))) U := by
  have hψ'₀_cd := contDiffOn_exp_groundState hU hf_pos hf hW' hΦ' c
  have hann := dsusyOpNeg_exp_groundState_eq_zero hU hf_pos hΦ' c
  have hdsum_eq : Set.EqOn (deriv (fun t ↦ W' t + W t))
      (fun s ↦ (W' s ^ 2 - W s ^ 2 + E₁ - E₀) / f s) U := fun s hs ↦ by
    have hdW' := (hW'.contDiffAt (hU.mem_nhds hs)).differentiableAt one_ne_zero
    have hdW := (hW.contDiffAt (hU.mem_nhds hs)).differentiableAt one_ne_zero
    have hp := hpot s hs; rw [dsusyPartnerPot₁_def, dsusyPartnerPot₂_def] at hp
    rw [(hdW'.hasDerivAt.fun_add hdW.hasDerivAt).deriv, eq_div_iff (hf_pos s hs).ne']; linarith
  have hdsum_cd : ContDiffOn ℝ 1 (deriv (fun t ↦ W' t + W t)) U :=
    ((((hW'.pow 2).sub (hW.pow 2)).add contDiffOn_const).sub contDiffOn_const |>.div
      (hf.of_le one_le_two) fun s hs ↦ (hf_pos s hs).ne').congr hdsum_eq
  have hsum_cd : ContDiffOn ℝ 2 (fun t ↦ W' t + W t) U := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨(hW'.differentiableOn one_ne_zero).add (hW.differentiableOn one_ne_zero),
      by simp, hdsum_cd⟩
  exact (hsum_cd.mul hψ'₀_cd).congr fun s hs ↦ dsusyOpPos_eq_of_dsusyOpNeg_eq_zero (hann s hs)

/-- **Two-step DSUSY excited-state theorem**: under partner compatibility `V'₁ + E₁ = V₂ + E₀` on
an open set `U`, `ψ₁ = Â⁺_W ψ'₀` satisfies both `ψ₁ = (W' + W) ψ'₀` and `Ĥ₁ ψ₁ = E₁ ψ₁` on `U`. -/
theorem dsusyHamiltonian₁_excitedState {f W W' Φ' : ℝ → ℝ} {U : Set ℝ} {E₀ E₁ : ℝ}
    (hU : IsOpen U) (hf_pos : ∀ s ∈ U, 0 < f s)
    (hf : ContDiffOn ℝ 2 f U) (hW : ContDiffOn ℝ 1 W U) (hW' : ContDiffOn ℝ 1 W' U)
    (hpot : ∀ s ∈ U, dsusyPartnerPot₁ f W' s + E₁ = dsusyPartnerPot₂ f W s + E₀)
    (hΦ' : ∀ s ∈ U, HasDerivAt Φ' (W' s / f s) s) (c : ℝ) :
    let ψ'₀ := fun t ↦ c * (f t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ' t)
    let ψ₁ := dsusyOpPos f W ψ'₀
    (∀ s ∈ U, ψ₁ s = (W' s + W s) * ψ'₀ s) ∧ ContDiffOn ℝ 2 ψ₁ U ∧
      ∀ s ∈ U, dsusyHamiltonian₁ f W E₀ ψ₁ s = E₁ * ψ₁ s := by
  intro ψ'₀ ψ₁
  have hann := dsusyOpNeg_exp_groundState_eq_zero hU hf_pos hΦ' c
  have hψ₁_cd := contDiffOn_dsusy_excitedState hU hf_pos hf hW hW' hpot hΦ' c
  have hψ'₀_cd := contDiffOn_exp_groundState hU hf_pos hf hW' hΦ' c
  have hgs' := dsusyHamiltonian₁_exp_groundState hU hf_pos hf hW' hΦ' E₁ c
  have hneg_ψ₁ : ∀ t ∈ U, dsusyOpNeg f W ψ₁ t = (E₁ - E₀) * ψ'₀ t := fun t ht ↦ by
    have h2 := dsusyOpNeg_dsusyOpPos_add_eq_of_isOpen hU ht hf_pos hf hW hψ'₀_cd E₀
    have hH : dsusyHamiltonian₂ f W E₀ ψ'₀ t = E₁ * ψ'₀ t := by
      rw [dsusyHamiltonian₂_def, deformedSchrodingerOp_congr
        (V₂ := fun u ↦ dsusyPartnerPot₁ f W' u + E₁) Filter.EventuallyEq.rfl
        (hpot t ht).symm Filter.EventuallyEq.rfl, ← dsusyHamiltonian₁_def]
      exact hgs' t ht
    linarith
  refine ⟨fun s hs ↦ dsusyOpPos_eq_of_dsusyOpNeg_eq_zero (hann s hs), hψ₁_cd, fun s hs ↦ ?_⟩
  rw [← dsusyOpPos_dsusyOpNeg_add_eq_of_isOpen hU hs hf_pos hf hW hψ₁_cd E₀,
    dsusyOpPos_congr (Filter.eventually_of_mem (hU.mem_nhds hs) hneg_ψ₁), dsusyOpPos_const_mul]
  change (E₁ - E₀) * ψ₁ s + E₀ * ψ₁ s = E₁ * ψ₁ s; ring

/-! ### 4. Pure Kepler–Coulomb Shape Invariance and Generating-Function Method -/

/-- Superpotential `W(r; L, Q) = -((L + 1) / r) f(r) + Q / (2 L + 2)` of the pure Kepler–Coulomb
potential on the sphere. -/
noncomputable def kcSuperpotential (κ L Q r : ℝ) : ℝ :=
  -(L + 1) / r * sphereFactor κ r + Q / (2 * L + 2)

lemma kcSuperpotential_def (κ L Q r : ℝ) :
    kcSuperpotential κ L Q r = -(L + 1) / r * sphereFactor κ r + Q / (2 * L + 2) := rfl

/-- Ground-state energy `E₀(κ, L, Q) = -Q² / (4 (L + 1)²) + κ (L + 1)²` of the pure Kepler–Coulomb
potential on the sphere. -/
noncomputable def kcGroundEnergy (κ L Q : ℝ) : ℝ := -Q ^ 2 / (4 * (L + 1) ^ 2) + κ * (L + 1) ^ 2

lemma kcGroundEnergy_def (κ L Q : ℝ) :
    kcGroundEnergy κ L Q = -Q ^ 2 / (4 * (L + 1) ^ 2) + κ * (L + 1) ^ 2 := rfl

private lemma hasDerivAt_kcSuperpotential {κ L Q r : ℝ}
    (hκ : 0 < κ) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    HasDerivAt (kcSuperpotential κ L Q) ((L + 1) / (r ^ 2 * sphereFactor κ r)) r := by
  rw [show kcSuperpotential κ L Q =
    fun s ↦ -(L + 1) * (sphereFactor κ s / s) + Q / (2 * L + 2) from
      funext fun _ ↦ by rw [kcSuperpotential_def]; ring]
  exact (((hasDerivAt_sphereFactor_div hκ hr).const_mul (-(L + 1))).add_const
    (Q / (2 * L + 2))).congr_deriv (by ring)

/-- **First pure Kepler–Coulomb Riccati identity**: `V₁(r; L, Q) = V_KC(r; L, Q) - E₀(κ, L, Q)` on
`(0, 1 / √κ)` for `0 < κ` and `L ≠ -1`. -/
theorem dsusyPartnerPot₁_kcSuperpotential {κ L Q r : ℝ}
    (hκ : 0 < κ) (hL : L ≠ -1) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₁ (sphereFactor κ) (kcSuperpotential κ L Q) r =
      kcSpherePotential κ L Q r - kcGroundEnergy κ L Q := by
  rw [dsusyPartnerPot₁_def, (hasDerivAt_kcSuperpotential hκ hr).deriv, kcSuperpotential_def,
    kcSpherePotential_def, kcGroundEnergy_def, show 2 * L + 2 = 2 * (L + 1) by ring]
  have hL1 : L + 1 ≠ 0 := fun h ↦ hL (by linarith)
  have hrne := hr.1.ne'; have hfne := sphereFactor_ne_zero hκ hr
  field_simp; ring_nf; rw [sq_sphereFactor_of_mem_Ioo hκ hr]; ring

/-- **Deformed shape invariance of the pure Kepler–Coulomb potential on the sphere**:
`V₂(r; L, Q) = V_KC(r; L + 1, Q) - E₀(κ, L, Q)` on `(0, 1 / √κ)`, translating `L ↦ L + 1`. -/
theorem dsusyPartnerPot₂_kcSuperpotential {κ L Q r : ℝ}
    (hκ : 0 < κ) (hL : L ≠ -1) (hr : r ∈ Set.Ioo 0 (1 / √κ)) :
    dsusyPartnerPot₂ (sphereFactor κ) (kcSuperpotential κ L Q) r =
      kcSpherePotential κ (L + 1) Q r - kcGroundEnergy κ L Q := by
  rw [dsusyPartnerPot₂_def, (hasDerivAt_kcSuperpotential hκ hr).deriv, kcSuperpotential_def,
    kcSpherePotential_def, kcGroundEnergy_def, show 2 * L + 2 = 2 * (L + 1) by ring]
  have hL1 : L + 1 ≠ 0 := fun h ↦ hL (by linarith)
  have hrne := hr.1.ne'; have hfne := sphereFactor_ne_zero hκ hr
  field_simp; ring_nf; rw [sq_sphereFactor_of_mem_Ioo hκ hr]; ring

/-- Ground-state Schrödinger eigenvalue equation for the pure Kepler–Coulomb potential on
`(0, 1 / √κ)`. -/
theorem kcSpherePotential_groundState_eigenequation {κ L Q : ℝ}
    (hκ : 0 < κ) (hL : L ≠ -1) (c : ℝ) :
    ∀ r ∈ Set.Ioo 0 (1 / √κ),
      deformedSchrodingerOp (sphereFactor κ) (kcSpherePotential κ L Q)
        (fun s ↦ c * s ^ (L + 1) * (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-Q / ((2 * L + 2) * √κ) * Real.arcsin (√κ * s))) r =
      kcGroundEnergy κ L Q * (c * r ^ (L + 1) * (sphereFactor κ r) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-Q / ((2 * L + 2) * √κ) * Real.arcsin (√κ * r))) := by
  let Φ : ℝ → ℝ := fun s ↦ -(L + 1) * Real.log s + Q / ((2 * L + 2) * √κ) * Real.arcsin (√κ * s)
  have hW_cd : ContDiffOn ℝ 1 (kcSuperpotential κ L Q) (Set.Ioo 0 (1 / √κ)) := fun s hs ↦
    (((contDiffAt_const.div contDiffAt_id hs.1.ne').mul
      (contDiffAt_sphereFactor hκ hs)).add contDiffAt_const).contDiffWithinAt
  have hΦ : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      HasDerivAt Φ (kcSuperpotential κ L Q s / sphereFactor κ s) s := fun s hs ↦ by
    refine (((Real.hasDerivAt_log hs.1.ne').const_mul (-(L + 1))).fun_add
      ((hasDerivAt_arcsin_sqrt_mul hκ hs).const_mul (Q / ((2 * L + 2) * √κ)))).congr_deriv ?_
    rw [kcSuperpotential_def]
    have hsqrt := (Real.sqrt_pos.mpr hκ).ne'; have hfne := sphereFactor_ne_zero hκ hs
    have hsne := hs.1.ne'; field_simp
  have hV : ∀ s ∈ Set.Ioo 0 (1 / √κ), kcSpherePotential κ L Q s =
      dsusyPartnerPot₁ (sphereFactor κ) (kcSuperpotential κ L Q) s + kcGroundEnergy κ L Q :=
    fun s hs ↦ by rw [dsusyPartnerPot₁_kcSuperpotential hκ hL hs, sub_add_cancel]
  have hgs := deformedSchrodingerOp_exp_groundState isOpen_Ioo
    (fun _ hs ↦ sphereFactor_pos hκ hs) (contDiffOn_sphereFactor hκ) hW_cd hV hΦ c
  have hψ_eq : ∀ s ∈ Set.Ioo 0 (1 / √κ),
      c * (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ s) =
        c * s ^ (L + 1) * (sphereFactor κ s) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-Q / ((2 * L + 2) * √κ) * Real.arcsin (√κ * s)) := fun s hs ↦ by
    dsimp only [Φ]
    rw [show -(-(L + 1) * Real.log s + Q / ((2 * L + 2) * √κ) * Real.arcsin (√κ * s)) =
        Real.log s * (L + 1) + (-Q / ((2 * L + 2) * √κ) * Real.arcsin (√κ * s)) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos hs.1]; ring
  intro r hr
  rw [deformedSchrodingerOp_congr Filter.EventuallyEq.rfl rfl
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ (hψ_eq s hs).symm),
    hgs r hr, hψ_eq r hr]

/-- First superpotential `W = (Wpos - Wneg) / 2` reconstructed from `(Wpos, Wneg)`. -/
noncomputable def genSuperpotential₁ (Wpos Wneg : ℝ → ℝ) (r : ℝ) : ℝ := (Wpos r - Wneg r) / 2
lemma genSuperpotential₁_def (Wpos Wneg : ℝ → ℝ) (r : ℝ) :
    genSuperpotential₁ Wpos Wneg r = (Wpos r - Wneg r) / 2 := rfl

/-- Second superpotential `W' = (Wpos + Wneg) / 2` reconstructed from `(Wpos, Wneg)`. -/
noncomputable def genSuperpotential₂ (Wpos Wneg : ℝ → ℝ) (r : ℝ) : ℝ := (Wpos r + Wneg r) / 2
lemma genSuperpotential₂_def (Wpos Wneg : ℝ → ℝ) (r : ℝ) :
    genSuperpotential₂ Wpos Wneg r = (Wpos r + Wneg r) / 2 := rfl

@[simp] lemma genSuperpotential₂_add_genSuperpotential₁ (Wpos Wneg : ℝ → ℝ) (r : ℝ) :
    genSuperpotential₂ Wpos Wneg r + genSuperpotential₁ Wpos Wneg r = Wpos r := by
  rw [genSuperpotential₁_def, genSuperpotential₂_def]; ring
@[simp] lemma genSuperpotential₂_sub_genSuperpotential₁ (Wpos Wneg : ℝ → ℝ) (r : ℝ) :
    genSuperpotential₂ Wpos Wneg r - genSuperpotential₁ Wpos Wneg r = Wneg r := by
  rw [genSuperpotential₁_def, genSuperpotential₂_def]; ring

/-- Sum recovery `(Wpos + Wneg) / 2 + (Wpos - Wneg) / 2 = Wpos`. -/
theorem add_div_two_add_sub_div_two (Wpos Wneg : ℝ → ℝ) (r : ℝ) :
    (Wpos r + Wneg r) / 2 + (Wpos r - Wneg r) / 2 = Wpos r := by ring

/-- Difference recovery `(Wpos + Wneg) / 2 - (Wpos - Wneg) / 2 = Wneg`. -/
theorem add_div_two_sub_sub_div_two (Wpos Wneg : ℝ → ℝ) (r : ℝ) :
    (Wpos r + Wneg r) / 2 - (Wpos r - Wneg r) / 2 = Wneg r := by ring

/-- **Generating-function compatibility equivalence**: for `W = (Wpos - Wneg) / 2` and
`W' = (Wpos + Wneg) / 2`, the partner condition `V₂ = V'₁ + E₁ - E₀` is equivalent to the linear
first-order ODE `f Wpos' = Wpos Wneg + E₁ - E₀`. -/
theorem dsusyPartnerPot₂_sub_div_two_eq_iff {f Wpos Wneg : ℝ → ℝ} {E₀ E₁ r : ℝ}
    (hWpos : DifferentiableAt ℝ Wpos r) (hWneg : DifferentiableAt ℝ Wneg r) :
    dsusyPartnerPot₂ f (fun s ↦ (Wpos s - Wneg s) / 2) r =
        dsusyPartnerPot₁ f (fun s ↦ (Wpos s + Wneg s) / 2) r + E₁ - E₀ ↔
      f r * deriv Wpos r = Wpos r * Wneg r + E₁ - E₀ := by
  rw [dsusyPartnerPot₂_def, dsusyPartnerPot₁_def,
    ((hWpos.hasDerivAt.fun_sub hWneg.hasDerivAt).div_const 2).deriv,
    ((hWpos.hasDerivAt.fun_add hWneg.hasDerivAt).div_const 2).deriv]
  constructor <;> intro h <;> linarith [show ((Wpos r + Wneg r) / 2) ^ 2 -
    ((Wpos r - Wneg r) / 2) ^ 2 = Wpos r * Wneg r by ring]

/-- Generating-function compatibility in terms of `(W, W')` directly:
`V₂ = V'₁ + E₁ - E₀ ↔ f (W' + W)' = (W' + W)(W' - W) + E₁ - E₀`. -/
theorem dsusyPartnerPot₂_eq_dsusyPartnerPot₁_add_sub_iff {f W W' : ℝ → ℝ} {E₀ E₁ r : ℝ}
    (hW : DifferentiableAt ℝ W r) (hW' : DifferentiableAt ℝ W' r) :
    dsusyPartnerPot₂ f W r = dsusyPartnerPot₁ f W' r + E₁ - E₀ ↔
      f r * deriv (fun s ↦ W' s + W s) r = (W' r + W r) * (W' r - W r) + E₁ - E₀ := by
  rw [dsusyPartnerPot₂_def, dsusyPartnerPot₁_def, (hW'.hasDerivAt.fun_add hW.hasDerivAt).deriv]
  constructor <;> intro h <;> linarith [show (W' r + W r) * (W' r - W r) = W' r ^ 2 - W r ^ 2 by
    ring]

/-- Explicit resolution of the accompanying function `Wneg = (f Wpos' + E₀ - E₁) / Wpos` where
`Wpos r ≠ 0`. -/
theorem mul_deriv_eq_mul_add_sub_iff_eq_div {f Wpos : ℝ → ℝ} {Wnegr E₀ E₁ r : ℝ}
    (hWpos : Wpos r ≠ 0) :
    f r * deriv Wpos r = Wpos r * Wnegr + E₁ - E₀ ↔
      Wnegr = (f r * deriv Wpos r + E₀ - E₁) / Wpos r := by
  rw [eq_div_iff hWpos]; constructor <;> intro h <;> linarith

/-- **Master generating-function eigenstate theorem**: from a compatible `C¹` generating pair
`(Wpos, Wneg)` satisfying `f Wpos' = Wpos Wneg + E₁ - E₀` on an open set `U`, the reconstructed
superpotentials `W = (Wpos - Wneg) / 2` and `W' = (Wpos + Wneg) / 2` yield both the ground state
`ψ₀` of energy `E₀` and the `C²` first-excited state `ψ₁ = Wpos ψ'₀` of energy `E₁`. -/
theorem generatingFunction_eigenstates {f Wpos Wneg Φ Φ' : ℝ → ℝ} {U : Set ℝ} {E₀ E₁ : ℝ}
    (hU : IsOpen U) (hf_pos : ∀ s ∈ U, 0 < f s)
    (hf : ContDiffOn ℝ 2 f U) (hWpos : ContDiffOn ℝ 1 Wpos U) (hWneg : ContDiffOn ℝ 1 Wneg U)
    (hgen : ∀ s ∈ U, f s * deriv Wpos s = Wpos s * Wneg s + E₁ - E₀)
    (hΦ : ∀ s ∈ U, HasDerivAt Φ (genSuperpotential₁ Wpos Wneg s / f s) s)
    (hΦ' : ∀ s ∈ U, HasDerivAt Φ' (genSuperpotential₂ Wpos Wneg s / f s) s) (c₀ c₁ : ℝ) :
    let W := genSuperpotential₁ Wpos Wneg
    let ψ₀ := fun t ↦ c₀ * (f t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ t)
    let ψ'₀ := fun t ↦ c₁ * (f t) ^ (-(1 / 2 : ℝ)) * Real.exp (-Φ' t)
    let ψ₁ := dsusyOpPos f W ψ'₀
    (∀ s ∈ U, dsusyHamiltonian₁ f W E₀ ψ₀ s = E₀ * ψ₀ s) ∧ (∀ s ∈ U, ψ₁ s = Wpos s * ψ'₀ s) ∧
      ContDiffOn ℝ 2 ψ₁ U ∧ ∀ s ∈ U, dsusyHamiltonian₁ f W E₀ ψ₁ s = E₁ * ψ₁ s := by
  intro W ψ₀ ψ'₀ ψ₁
  have hW : ContDiffOn ℝ 1 W U := (hWpos.sub hWneg).div_const 2
  have hW' : ContDiffOn ℝ 1 (genSuperpotential₂ Wpos Wneg) U := (hWpos.add hWneg).div_const 2
  have hpot : ∀ s ∈ U,
      dsusyPartnerPot₁ f (genSuperpotential₂ Wpos Wneg) s + E₁ = dsusyPartnerPot₂ f W s + E₀ :=
    fun s hs ↦ by
      have hd₁ := (hWpos.contDiffAt (hU.mem_nhds hs)).differentiableAt one_ne_zero
      have hd₂ := (hWneg.contDiffAt (hU.mem_nhds hs)).differentiableAt one_ne_zero
      have heq := (dsusyPartnerPot₂_sub_div_two_eq_iff (f := f) (E₀ := E₀) (E₁ := E₁) hd₁ hd₂).mpr
        (hgen s hs)
      change dsusyPartnerPot₁ f (fun t ↦ (Wpos t + Wneg t) / 2) s + E₁ =
        dsusyPartnerPot₂ f (fun t ↦ (Wpos t - Wneg t) / 2) s + E₀; linarith
  obtain ⟨hψ₁_eq, hψ₁_cd, hψ₁_eig⟩ := dsusyHamiltonian₁_excitedState hU hf_pos hf hW hW' hpot hΦ' c₁
  refine ⟨dsusyHamiltonian₁_exp_groundState hU hf_pos hf hW hΦ E₀ c₀, fun s hs ↦ ?_,
    hψ₁_cd, hψ₁_eig⟩
  dsimp only [ψ₁, ψ'₀, W]; rw [hψ₁_eq s hs, genSuperpotential₂_add_genSuperpotential₁]

/-! ### 5. Reusable `L²` Normalizability Criteria on `(0, 1 / √κ)` -/

private lemma exists_nonneg_bound_Icc {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ M ≥ 0, ∀ r ∈ Set.Icc a b, |f r| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max M 0, le_max_right _ _, fun r hr ↦ ?_⟩
  have hm := hM r hr; rw [Real.norm_eq_abs] at hm; exact hm.trans (le_max_left _ _)

/-- **Power-weight `L²` integrability on `(0, 1 / √κ)`**: if `-1 / 2 < α`, `-1 < β`, and `g` is
continuous on `[0, 1 / √κ]`, then `(r^α (1 - κ r²)^{β / 2} g(r))²` is integrable on
`(0, 1 / √κ)`. -/
theorem integrableOn_sq_rpow_mul_one_sub_mul_sq_rpow {κ α β : ℝ} {g : ℝ → ℝ}
    (hκ : 0 < κ) (hα : -(1 / 2 : ℝ) < α) (hβ : -1 < β)
    (hg : ContinuousOn g (Set.Icc 0 (1 / √κ))) :
    MeasureTheory.IntegrableOn (fun r ↦ (r ^ α * (1 - κ * r ^ 2) ^ (β / 2) * g r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  let b : ℝ := 1 / √κ
  have hsqrt : 0 < √κ := Real.sqrt_pos.mpr hκ
  have hb : 0 < b := div_pos zero_lt_one hsqrt
  have hF_eq : ∀ r ∈ Set.Ioo 0 b, (r ^ α * (1 - κ * r ^ 2) ^ (β / 2) * g r) ^ 2 =
      r ^ (2 * α) * (1 - κ * r ^ 2) ^ β * g r ^ 2 := fun r hr ↦ by
    have h1 := (one_sub_mul_sq_pos_of_mem_Ioo hκ hr).le
    have hr2 : (r ^ α) ^ 2 = r ^ (2 * α) := by
      rw [← Real.rpow_natCast (r ^ α) 2, ← Real.rpow_mul hr.1.le]; push_cast; ring_nf
    have hf2 : ((1 - κ * r ^ 2) ^ (β / 2)) ^ 2 = (1 - κ * r ^ 2) ^ β := by
      rw [← Real.rpow_natCast ((1 - κ * r ^ 2) ^ (β / 2)) 2, ← Real.rpow_mul h1]
      push_cast; ring_nf
    rw [show (r ^ α * (1 - κ * r ^ 2) ^ (β / 2) * g r) ^ 2 =
      (r ^ α) ^ 2 * ((1 - κ * r ^ 2) ^ (β / 2)) ^ 2 * g r ^ 2 by ring, hr2, hf2]
  have hF_cont : ContinuousOn (fun r ↦ (r ^ α * (1 - κ * r ^ 2) ^ (β / 2) * g r) ^ 2)
      (Set.Ioo 0 b) := fun r hr ↦ by
    have hc1 : ContinuousWithinAt (fun s : ℝ ↦ s ^ α) (Set.Ioo 0 b) r :=
      (continuousAt_id.rpow_const (p := α) (Or.inl hr.1.ne')).continuousWithinAt
    have hc2 : ContinuousWithinAt (fun s : ℝ ↦ (1 - κ * s ^ 2) ^ (β / 2)) (Set.Ioo 0 b) r :=
      ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).rpow_const
        (p := β / 2) (Or.inl (one_sub_mul_sq_pos_of_mem_Ioo hκ hr).ne')).continuousWithinAt
    exact ((hc1.mul hc2).mul (hg.mono Set.Ioo_subset_Icc_self r hr)).pow 2
  obtain ⟨Cg, hCg_nn, hCg⟩ := exists_nonneg_bound_Icc hg
  have hsplit : Set.Ioo 0 b = Set.Ioc 0 (b / 2) ∪ Set.Ioo (b / 2) b := by
    ext r; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun ⟨h0, h1⟩ ↦ (le_or_gt r (b / 2)).imp (⟨h0, ·⟩) (⟨·, h1⟩),
      fun h ↦ h.elim (fun ⟨h0, hle⟩ ↦ ⟨h0, by linarith⟩) (fun ⟨hgt, h1⟩ ↦ ⟨by linarith, h1⟩)⟩
  rw [hsplit]; refine IntegrableOn.union ?_ ?_
  · have hsub_l : Set.Ioc 0 (b / 2) ⊆ Set.Ioo 0 b := fun _ ⟨h0, hle⟩ ↦ ⟨h0, by linarith⟩
    have h1_ne : ∀ r ∈ Set.Icc 0 (b / 2), 1 - κ * r ^ 2 ≠ 0 := fun r hr ↦ by
      have hmul : √κ * r ≤ 1 / 2 := by
        have hle := mul_le_mul_of_nonneg_left hr.2 hsqrt.le
        have hkb : √κ * (b / 2) = 1 / 2 := by dsimp only [b]; field_simp [hsqrt.ne']
        linarith
      have hsq : (√κ * r) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by
        rwa [abs_of_nonneg (mul_nonneg hsqrt.le hr.1), abs_of_pos (by norm_num)])
      rw [mul_pow, Real.sq_sqrt hκ.le] at hsq; intro h0; linarith
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := exists_nonneg_bound_Icc (a := 0) (b := b / 2)
      (f := fun r ↦ (1 - κ * r ^ 2) ^ β) fun r hr ↦
        ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).rpow_const
          (p := β) (Or.inl (h1_ne r hr))).continuousWithinAt
    have hint_l : IntegrableOn (fun r ↦ r ^ (2 * α)) (Set.Ioc 0 (b / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hb).le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine (hint_l.const_mul (M₁ * Cg ^ 2)).mono'
      ((hF_cont.mono hsub_l).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_oo := hsub_l hr
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hF_eq r hr_oo,
      show r ^ (2 * α) * (1 - κ * r ^ 2) ^ β * g r ^ 2 =
        ((1 - κ * r ^ 2) ^ β * g r ^ 2) * r ^ (2 * α) by ring]
    have hbg : g r ^ 2 ≤ Cg ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hCg_nn]; exact hCg r ⟨hr.1.le, hr_oo.2.le⟩)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((le_abs_self _).trans (hM₁ r ⟨hr.1.le, hr.2⟩)) hbg (sq_nonneg _) hM₁_nn)
      (Real.rpow_nonneg hr.1.le _)
  · have hsub_r : Set.Ioo (b / 2) b ⊆ Set.Ioo 0 b := fun _ ⟨hgt, h1⟩ ↦ ⟨by linarith, h1⟩
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_nonneg_bound_Icc (a := b / 2) (b := b)
      (f := fun r ↦ r ^ (2 * α) * (√κ * (1 + √κ * r)) ^ β) fun r hr ↦ by
        have hrpos : r ≠ 0 := by linarith [hr.1]
        have hfac_ne : √κ * (1 + √κ * r) ≠ 0 :=
          (mul_pos hsqrt (by nlinarith [mul_pos hsqrt (by linarith [hr.1] : 0 < r)])).ne'
        exact ((continuousAt_id.rpow_const (p := 2 * α) (Or.inl hrpos)).mul
          ((continuousAt_const.mul (continuousAt_const.add
            (continuousAt_const.mul continuousAt_id))).rpow_const
              (p := β) (Or.inl hfac_ne))).continuousWithinAt
    have hint_r : IntegrableOn (fun r ↦ (b - r) ^ β) (Set.Ioo (b / 2) b) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : b / 2 ≤ b)]
      simpa [show b - b / 2 = b / 2 by ring] using
        (intervalIntegral.intervalIntegrable_rpow' hβ (a := b / 2) (b := 0)).comp_sub_left b
          ENNReal.coe_ne_top
    refine (hint_r.const_mul (M₂ * Cg ^ 2)).mono'
      ((hF_cont.mono hsub_r).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr_oo := hsub_r hr
    have hfac : 1 - κ * r ^ 2 = (√κ * (1 + √κ * r)) * (b - r) := by
      dsimp only [b]; field_simp [hsqrt.ne']; ring_nf; rw [Real.sq_sqrt hκ.le]; ring
    have hpos_fac : 0 < √κ * (1 + √κ * r) := mul_pos hsqrt (by linarith [mul_pos hsqrt hr_oo.1])
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hF_eq r hr_oo, hfac,
      Real.mul_rpow hpos_fac.le (sub_pos.mpr hr.2).le,
      show r ^ (2 * α) * ((√κ * (1 + √κ * r)) ^ β * (b - r) ^ β) * g r ^ 2 =
        ((r ^ (2 * α) * (√κ * (1 + √κ * r)) ^ β) * g r ^ 2) * (b - r) ^ β by ring]
    have hbg : g r ^ 2 ≤ Cg ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hCg_nn]; exact hCg r ⟨hr_oo.1.le, hr.2.le⟩)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((le_abs_self _).trans (hM₂ r ⟨hr.1.le, hr.2.le⟩)) hbg (sq_nonneg _) hM₂_nn)
      (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)

/-- **Power-weight `L²` integrability in terms of `sphereFactor κ`**: if `-1 / 2 < α`, `-1 < β`,
and `g` is continuous on `[0, 1 / √κ]`, then `(r^α (sphereFactor κ r)^β g(r))²` is integrable on
`(0, 1 / √κ)`. -/
theorem integrableOn_sq_rpow_mul_sphereFactor_rpow {κ α β : ℝ} {g : ℝ → ℝ}
    (hκ : 0 < κ) (hα : -(1 / 2 : ℝ) < α) (hβ : -1 < β)
    (hg : ContinuousOn g (Set.Icc 0 (1 / √κ))) :
    MeasureTheory.IntegrableOn (fun r ↦ (r ^ α * sphereFactor κ r ^ β * g r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  refine (integrableOn_sq_rpow_mul_one_sub_mul_sq_rpow hκ hα hβ hg).congr_fun ?_ measurableSet_Ioo
  intro r hr; dsimp only; rw [sphereFactor_def, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (one_sub_mul_sq_pos_of_mem_Ioo hκ hr).le, show (1 / 2 : ℝ) * β = β / 2 by ring]

private lemma exists_bound_sphereFactor_rpow_mul_exp_neg (γ : ℝ) {κ c M C : ℝ} {p q : ℕ}
    {h g : ℝ → ℝ} (hκ : 0 < κ) (hp : 1 ≤ p) (hc : 0 < c)
    (hh_cont : ContinuousOn h (Set.Ioo 0 (1 / √κ)))
    (hh_zero : ∀ᶠ r in 𝓝[>] 0, -M ≤ h r)
    (hh_edge : ∀ᶠ r in 𝓝[<] (1 / √κ), c / sphereFactor κ r ^ p - M ≤ h r)
    (hg_cont : ContinuousOn g (Set.Ico 0 (1 / √κ)))
    (hg_poly : ∀ᶠ r in 𝓝[<] (1 / √κ), |g r| ≤ C / sphereFactor κ r ^ q) :
    ∃ B ≥ 0, ∀ r ∈ Set.Ioo 0 (1 / √κ), |sphereFactor κ r ^ γ * Real.exp (-h r) * g r| ≤ B := by
  let b : ℝ := 1 / √κ
  have hb : 0 < b := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
  obtain ⟨r₀', hr₀'_pos, hr₀'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh_zero
  let r₀ : ℝ := min (b / 2) (r₀' / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hb) (half_pos (show 0 < r₀' from hr₀'_pos))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((q : ℝ) - γ) c hc).eventually
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  have hf_lim : Filter.Tendsto (sphereFactor κ) (𝓝 b) (𝓝 0) := by
    have h0 : sphereFactor κ b = 0 := by
      dsimp only [b]; rw [sphereFactor_def, one_div, inv_pow, Real.sq_sqrt hκ.le,
        mul_inv_cancel₀ hκ.ne', sub_self, Real.sqrt_zero]
    have hc_at : ContinuousAt (sphereFactor κ) b := (continuous_sphereFactor κ).continuousAt
    rwa [ContinuousAt, h0] at hc_at
  have hinv_atTop : Filter.Tendsto (fun r ↦ 1 / sphereFactor κ r) (𝓝[<] b) Filter.atTop := by
    have htend : Filter.Tendsto (sphereFactor κ) (𝓝[<] b) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hf_lim.mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem (Ioo_mem_nhdsLT hb) fun _ hr ↦ sphereFactor_pos hκ hr⟩
    have hinv : Filter.Tendsto (fun r ↦ (sphereFactor κ r)⁻¹) (𝓝[<] b) Filter.atTop :=
      htend.inv_tendsto_nhdsGT_zero
    simpa only [one_div] using hinv
  obtain ⟨r₁', hr₁'_lt, hr₁'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hh_edge.and (hg_poly.and (hinv_atTop.eventually (Filter.eventually_ge_atTop (max 1 X₀)))))
  have hr₁'_lt' : r₁' < b := hr₁'_lt
  let r₁ : ℝ := max r₀ ((r₁' + b) / 2)
  have hr₀_b2 : r₀ ≤ b / 2 := min_le_left _ _
  have hr₁_lt_b : r₁ < b := max_lt (by linarith) (by linarith)
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_nonneg_bound_Icc (a := 0) (b := r₀)
    (f := fun r ↦ sphereFactor κ r ^ γ * g r) fun r hr ↦ by
      have hf0 : sphereFactor κ r ≠ 0 := (eq_or_lt_of_le hr.1).elim (fun h ↦ by simp [← h])
        fun hpos ↦ sphereFactor_ne_zero hκ ⟨hpos, by linarith [hr.2]⟩
      have hc1 : ContinuousWithinAt (fun s ↦ sphereFactor κ s ^ γ) (Set.Icc 0 r₀) r :=
        ((continuous_sphereFactor κ).continuousAt.rpow_const
          (p := γ) (Or.inl hf0)).continuousWithinAt
      exact hc1.mul (hg_cont.mono (fun s (hs : s ∈ Set.Icc 0 r₀) ↦ ⟨hs.1, by linarith [hs.2]⟩) r hr)
  have hmid_sub : Set.Icc r₀ r₁ ⊆ Set.Ioo 0 b :=
    fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨B₁, _, hB₁⟩ := exists_nonneg_bound_Icc (a := r₀) (b := r₁)
    (f := fun r ↦ sphereFactor κ r ^ γ * Real.exp (-h r) * g r) fun r hr ↦ by
      have hc1 : ContinuousWithinAt (fun s ↦ sphereFactor κ s ^ γ) (Set.Icc r₀ r₁) r :=
        ((continuous_sphereFactor κ).continuousAt.rpow_const (p := γ)
          (Or.inl (sphereFactor_ne_zero hκ (hmid_sub hr)))).continuousWithinAt
      have hc2 : ContinuousWithinAt (fun s ↦ Real.exp (-h s)) (Set.Icc r₀ r₁) r :=
        Real.continuous_exp.continuousAt.comp_continuousWithinAt (hh_cont.mono hmid_sub r hr).neg
      exact (hc1.mul hc2).mul (hg_cont.mono (hmid_sub.trans Set.Ioo_subset_Ico_self) r hr)
  let B₂ : ℝ := max C 0 * Real.exp M
  refine ⟨max (max (B₀ * Real.exp M) B₁) B₂, by positivity, fun r hr ↦ ?_⟩
  rcases le_or_gt r r₀ with hle₀ | hgt₀
  · have hh_r : -M ≤ h r := hr₀' ⟨hr.1, by linarith [min_le_right (b / 2) (r₀' / 2)]⟩
    rw [show sphereFactor κ r ^ γ * Real.exp (-h r) * g r =
      (sphereFactor κ r ^ γ * g r) * Real.exp (-h r) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hB₀ r ⟨hr.1.le, hle₀⟩) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le hB₀_nn).trans ((le_max_left _ _).trans (le_max_left _ _))
  · rcases le_or_gt r r₁ with hle₁ | hgt₁
    · exact (hB₁ r ⟨hgt₀.le, hle₁⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    · obtain ⟨hh_r, hg_r, hx_ge⟩ := hr₁' ⟨by linarith [le_max_right r₀ ((r₁' + b) / 2)], hr.2⟩
      let x : ℝ := 1 / sphereFactor κ r
      have hfpos := sphereFactor_pos hκ hr
      have hexp_bound : Real.exp (-h r) ≤ Real.exp M * Real.exp (-c * x) := by
        have hcp : c / sphereFactor κ r ^ p = c * x ^ p := by
          dsimp only [x]; rw [one_div, inv_pow]; ring
        have hcx : c * x ≤ c * x ^ p := mul_le_mul_of_nonneg_left
          (le_self_pow₀ ((le_max_left 1 X₀).trans hx_ge) (by omega)) hc.le
        exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_add M (-c * x))
      have hrpow_x : sphereFactor κ r ^ γ / sphereFactor κ r ^ q = x ^ ((q : ℝ) - γ) := by
        dsimp only [x]; rw [one_div, Real.inv_rpow hfpos.le,
          ← Real.rpow_natCast (sphereFactor κ r) q, ← Real.rpow_sub hfpos,
          ← Real.rpow_neg hfpos.le]; ring_nf
      have hg_le : |g r| ≤ max C 0 / sphereFactor κ r ^ q :=
        hg_r.trans (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hfpos.le q))
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hfpos γ), abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hexp_bound (Real.rpow_nonneg hfpos.le γ))
        hg_le (abs_nonneg _) (by positivity)).trans ?_
      rw [show sphereFactor κ r ^ γ * (Real.exp M * Real.exp (-c * x)) *
          (max C 0 / sphereFactor κ r ^ q) = B₂ * (x ^ ((q : ℝ) - γ) * Real.exp (-c * x)) by
        dsimp only [B₂]; rw [← hrpow_x]; ring]
      exact (mul_le_mul_of_nonneg_left (hX₀ x ((le_max_right 1 X₀).trans hx_ge)).le
        (by positivity)).trans (by rw [mul_one]; exact le_max_right _ _)

/-- **Uniform global boundedness under super-exponential damping**: when `0 ≤ α`, `1 ≤ p`, `0 < c`,
`h` is bounded below near `0` and grows at least as `c / (sphereFactor κ r)^p - M` near `1 / √κ`,
and `g` has at most polynomial growth in `1 / sphereFactor κ r` near `1 / √κ`, the squared
wavefunction `(r^α (sphereFactor κ r)^γ exp(-h(r)) g(r))²` is globally bounded on `(0, 1 / √κ)`. -/
theorem bddAbove_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg {κ α γ c M C : ℝ} {p q : ℕ}
    {h g : ℝ → ℝ} (hκ : 0 < κ) (hα : 0 ≤ α) (hp : 1 ≤ p) (hc : 0 < c)
    (hh_cont : ContinuousOn h (Set.Ioo 0 (1 / √κ))) (hh_zero : ∀ᶠ r in 𝓝[>] 0, -M ≤ h r)
    (hh_edge : ∀ᶠ r in 𝓝[<] (1 / √κ), c / sphereFactor κ r ^ p - M ≤ h r)
    (hg_cont : ContinuousOn g (Set.Ico 0 (1 / √κ)))
    (hg_poly : ∀ᶠ r in 𝓝[<] (1 / √κ), |g r| ≤ C / sphereFactor κ r ^ q) :
    ∃ B ≥ 0, ∀ r ∈ Set.Ioo 0 (1 / √κ),
      (r ^ α * sphereFactor κ r ^ γ * Real.exp (-h r) * g r) ^ 2 ≤ B := by
  obtain ⟨B₀, hB₀_nn, hB₀⟩ :=
    exists_bound_sphereFactor_rpow_mul_exp_neg γ hκ hp hc hh_cont hh_zero hh_edge hg_cont hg_poly
  refine ⟨((1 / √κ) ^ α * B₀) ^ 2, sq_nonneg _, fun r hr ↦ sq_le_sq.mpr ?_⟩
  rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg
      (div_nonneg zero_le_one (Real.sqrt_nonneg κ)) α) hB₀_nn),
    show r ^ α * sphereFactor κ r ^ γ * Real.exp (-h r) * g r =
      r ^ α * (sphereFactor κ r ^ γ * Real.exp (-h r) * g r) by ring,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 α)]
  exact mul_le_mul (Real.rpow_le_rpow hr.1.le hr.2.le hα) (hB₀ r hr) (abs_nonneg _)
    (Real.rpow_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg κ)) α)

/-- **Super-exponentially damped `L²` integrability on `(0, 1 / √κ)`**: when `-1 / 2 < α`,
`1 ≤ p`, `0 < c`, `h` is continuous on `(0, 1 / √κ)`, bounded below near `0`, and satisfies
`c / (sphereFactor κ r)^p - M ≤ h(r)` near `1 / √κ`, and `g` is continuous on `[0, 1 / √κ)` with at
most polynomial growth in `1 / sphereFactor κ r` near `1 / √κ`, the squared wavefunction
`(r^α (sphereFactor κ r)^γ exp(-h(r)) g(r))²` is integrable on `(0, 1 / √κ)` for every `γ : ℝ`. -/
theorem integrableOn_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg {κ α γ c M C : ℝ} {p q : ℕ}
    {h g : ℝ → ℝ} (hκ : 0 < κ) (hα : -(1 / 2 : ℝ) < α) (hp : 1 ≤ p) (hc : 0 < c)
    (hh_cont : ContinuousOn h (Set.Ioo 0 (1 / √κ))) (hh_zero : ∀ᶠ r in 𝓝[>] 0, -M ≤ h r)
    (hh_edge : ∀ᶠ r in 𝓝[<] (1 / √κ), c / sphereFactor κ r ^ p - M ≤ h r)
    (hg_cont : ContinuousOn g (Set.Ico 0 (1 / √κ)))
    (hg_poly : ∀ᶠ r in 𝓝[<] (1 / √κ), |g r| ≤ C / sphereFactor κ r ^ q) :
    MeasureTheory.IntegrableOn
      (fun r ↦ (r ^ α * sphereFactor κ r ^ γ * Real.exp (-h r) * g r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  obtain ⟨B₀, hB₀_nn, hB₀⟩ :=
    exists_bound_sphereFactor_rpow_mul_exp_neg γ hκ hp hc hh_cont hh_zero hh_edge hg_cont hg_poly
  have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
  have hint := ((intervalIntegral.integrableOn_Ioo_rpow_iff hb).mpr (by linarith : -1 < 2 * α))
  have hcont : ContinuousOn (fun r ↦ (r ^ α * sphereFactor κ r ^ γ * Real.exp (-h r) * g r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) := fun r hr ↦ by
    have hc1 : ContinuousWithinAt (fun s : ℝ ↦ s ^ α) (Set.Ioo 0 (1 / √κ)) r :=
      (continuousAt_id.rpow_const (p := α) (Or.inl hr.1.ne')).continuousWithinAt
    have hc2 : ContinuousWithinAt (fun s : ℝ ↦ sphereFactor κ s ^ γ) (Set.Ioo 0 (1 / √κ)) r :=
      ((continuous_sphereFactor κ).continuousAt.rpow_const (p := γ)
        (Or.inl (sphereFactor_ne_zero hκ hr))).continuousWithinAt
    have hc3 : ContinuousWithinAt (fun s : ℝ ↦ Real.exp (-h s)) (Set.Ioo 0 (1 / √κ)) r :=
      Real.continuous_exp.continuousAt.comp_continuousWithinAt (hh_cont r hr).neg
    exact (((hc1.mul hc2).mul hc3).mul (hg_cont.mono Set.Ioo_subset_Ico_self r hr)).pow 2
  refine (hint.const_mul (B₀ ^ 2)).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hsq_r : (r ^ α) ^ 2 = r ^ (2 * α) := by
    rw [← Real.rpow_natCast (r ^ α) 2, ← Real.rpow_mul hr.1.le]; push_cast; ring_nf
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), show
    (r ^ α * sphereFactor κ r ^ γ * Real.exp (-h r) * g r) ^ 2 =
      (sphereFactor κ r ^ γ * Real.exp (-h r) * g r) ^ 2 * (r ^ α) ^ 2 by ring, hsq_r]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (by rw [abs_of_nonneg hB₀_nn]; exact hB₀ r hr)) (Real.rpow_nonneg hr.1.le _)

/-- Asymptotic-limit specialization of `integrableOn_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg`:
when `h` is continuous on `[0, 1 / √κ)` with `h(r) (sphereFactor κ r)^p → c > 0` as
`r → (1 / √κ)⁻` (`1 ≤ p`), and `g(r) (sphereFactor κ r)^q` extends continuously to `[0, 1 / √κ]`,
`(r^α (sphereFactor κ r)^γ exp(-h(r)) g(r))²` is integrable on `(0, 1 / √κ)` for `-1 / 2 < α`. -/
theorem integrableOn_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg_of_tendsto
    {κ α γ c : ℝ} {p q : ℕ} {h g : ℝ → ℝ}
    (hκ : 0 < κ) (hα : -(1 / 2 : ℝ) < α) (hp : 1 ≤ p) (hc : 0 < c)
    (hh_cont : ContinuousOn h (Set.Ico 0 (1 / √κ)))
    (hh_lim : Filter.Tendsto (fun r ↦ h r * sphereFactor κ r ^ p) (𝓝[<] (1 / √κ)) (𝓝 c))
    (hg_reg : ContinuousOn (fun r ↦ g r * sphereFactor κ r ^ q) (Set.Icc 0 (1 / √κ))) :
    MeasureTheory.IntegrableOn
      (fun r ↦ (r ^ α * sphereFactor κ r ^ γ * Real.exp (-h r) * g r) ^ 2)
      (Set.Ioo 0 (1 / √κ)) MeasureTheory.volume := by
  have hb : 0 < 1 / √κ := div_pos zero_lt_one (Real.sqrt_pos.mpr hκ)
  have hh_zero : ∀ᶠ r in 𝓝[>] 0, -(‖h 0‖ + 1) ≤ h r := by
    have hc_gt : ContinuousWithinAt h (Set.Ioi 0) 0 :=
      ((hh_cont 0 ⟨le_rfl, hb⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hb)).mono
        Set.Ioi_subset_Ici_self
    filter_upwards [hc_gt.eventually (lt_mem_nhds (by linarith : h 0 - 1 < h 0))] with r hr
    linarith [neg_le_of_abs_le (le_of_eq (Real.norm_eq_abs (h 0)).symm)]
  have hh_edge : ∀ᶠ r in 𝓝[<] (1 / √κ),
      (c / 2) / sphereFactor κ r ^ p - (‖h 0‖ + 1) ≤ h r := by
    filter_upwards [hh_lim.eventually (lt_mem_nhds (half_lt_self hc)),
      Ioo_mem_nhdsLT hb] with r hlt hr
    linarith [(div_le_iff₀ (pow_pos (sphereFactor_pos hκ hr) p)).mpr hlt.le, norm_nonneg (h 0)]
  obtain ⟨Cg, _, hCg⟩ := exists_nonneg_bound_Icc hg_reg
  have hg_cont : ContinuousOn g (Set.Ico 0 (1 / √κ)) := fun r hr ↦ by
    have hf0 : sphereFactor κ r ^ q ≠ 0 := (eq_or_lt_of_le hr.1).elim (fun h ↦ by simp [← h])
      fun hpos ↦ pow_ne_zero q (sphereFactor_ne_zero hκ ⟨hpos, hr.2⟩)
    have hdiv : ContinuousWithinAt (fun s ↦ g s * sphereFactor κ s ^ q / sphereFactor κ s ^ q)
        (Set.Ico 0 (1 / √κ)) r :=
      (hg_reg.mono Set.Ico_subset_Icc_self r hr).div
        (((continuous_sphereFactor κ).continuousWithinAt).pow q) hf0
    refine hdiv.congr (fun s hs ↦ ?_) (mul_div_cancel_right₀ (g r) hf0).symm
    have hfs : sphereFactor κ s ^ q ≠ 0 := (eq_or_lt_of_le hs.1).elim (fun h ↦ by simp [← h])
      fun hpos ↦ pow_ne_zero q (sphereFactor_ne_zero hκ ⟨hpos, hs.2⟩)
    exact (mul_div_cancel_right₀ (g s) hfs).symm
  have hg_poly : ∀ᶠ r in 𝓝[<] (1 / √κ), |g r| ≤ Cg / sphereFactor κ r ^ q := by
    filter_upwards [Ioo_mem_nhdsLT hb] with r hr
    have hfpos : 0 < sphereFactor κ r ^ q := pow_pos (sphereFactor_pos hκ hr) q
    have hm := hCg r ⟨hr.1.le, hr.2.le⟩; rw [abs_mul, abs_of_pos hfpos] at hm
    rwa [le_div_iff₀ hfpos]
  exact integrableOn_sq_rpow_mul_sphereFactor_rpow_mul_exp_neg hκ hα hp (half_pos hc)
    (hh_cont.mono Set.Ioo_subset_Ico_self) hh_zero hh_edge hg_cont hg_poly

end Papers.arxiv_2206_01033
