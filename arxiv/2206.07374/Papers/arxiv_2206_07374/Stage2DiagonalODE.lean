module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.ChannelMatrixDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Stage-2 Effective Orbital Parameter and Diagonal Coulomb Wave ODEs

Formalization under standard Lean axioms of the effective orbital angular-momentum parameter
$L_K$, $C^2$ smoothness of the diagonal Stage-2 Coulomb wave matrices
$\check{\mathbb{U}}^\pm(R, P)$, and their exact diagonal radial differential equations (`Eq. Z`),
from Section 3 of S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with
Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* `effectiveOrbitalL_nonneg`, `effectiveOrbitalL_sq_add`, `effectiveOrbitalL_zero`,
  `effectiveOrbitalL_mul_add_one`.
* `diagCoulombWavePlus_contDiffAt`, `diagCoulombWaveMinus_contDiffAt`,
  `diagCoulombWavePlus_diagonal_ode_entry`, `diagCoulombWaveMinus_diagonal_ode_entry`,
  `diagCoulombWavePlus_diagonal_ode`, `diagCoulombWaveMinus_diagonal_ode`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 471–496, Eq. `Z`): `effectiveOrbitalL_nonneg`,
  `effectiveOrbitalL_sq_add`, `diagCoulombWavePlus_diagonal_ode`,
  `diagCoulombWaveMinus_diagonal_ode`.
-/

public section

noncomputable section

open Metric Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius Real Topology

namespace Papers.arxiv_2206_07374

/-- Nonnegativity of the effective orbital parameter
$L_K = -\frac{1}{2} + \sqrt{\frac{1}{4} + d^{(1)}_K} \ge 0$ whenever $d^{(1)}_K \ge 0$. -/
theorem effectiveOrbitalL_nonneg {d1 : ℝ} (hd1 : 0 ≤ d1) :
    0 ≤ effectiveOrbitalL d1 := by
  rw [effectiveOrbitalL_def]
  have hsq : (1 / 2 : ℝ) ≤ √(1 / 4 + d1) := by
    calc (1 / 2 : ℝ) = √(1 / 4 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
      _ ≤ √(1 / 4 + d1) := Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Quadratic centrifugal relation $L_K(L_K + 1) = d^{(1)}_K$ for $d^{(1)}_K \ge 0$. -/
theorem effectiveOrbitalL_sq_add {d1 : ℝ} (hd1 : 0 ≤ d1) :
    effectiveOrbitalL d1 * (effectiveOrbitalL d1 + 1) = d1 := by
  rw [effectiveOrbitalL_def]
  have hnn : 0 ≤ (1 / 4 : ℝ) + d1 := by linarith
  calc (-(1 / 2 : ℝ) + √(1 / 4 + d1)) * (-(1 / 2 : ℝ) + √(1 / 4 + d1) + 1)
      = (√(1 / 4 + d1)) ^ 2 - 1 / 4 := by ring
    _ = (1 / 4 + d1) - 1 / 4 := by rw [Real.sq_sqrt hnn]
    _ = d1 := by ring

/-- At $d^{(1)} = 0$, the effective orbital parameter vanishes: $L(0) = 0$. -/
@[simp]
theorem effectiveOrbitalL_zero : effectiveOrbitalL 0 = 0 := by
  rw [effectiveOrbitalL_def, add_zero, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by ring,
    Real.sqrt_sq (by norm_num)]
  ring

/-- Inverse relation $L(\ell(\ell + 1)) = \ell$ for every $\ell \ge 0$. -/
theorem effectiveOrbitalL_mul_add_one {L : ℝ} (hL : 0 ≤ L) :
    effectiveOrbitalL (L * (L + 1)) = L := by
  rw [effectiveOrbitalL_def]
  have hEq : (1 / 4 : ℝ) + L * (L + 1) = (L + 1 / 2) ^ 2 := by ring
  rw [hEq, Real.sqrt_sq (by linarith)]
  ring

private lemma contDiffAt_coulombWavePlus {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 2 (Complex.coulombWavePlus L η) z := by
  have hdiff0 : DifferentiableOn ℝ (Complex.coulombWavePlus L η) (Ioi (0 : ℝ)) := fun x hx ↦
    (Complex.hasDerivAt_coulombWavePlus hL η hx).choose_spec.differentiableAt
      |>.differentiableWithinAt
  have hdiff1 : DifferentiableOn ℝ (deriv (Complex.coulombWavePlus L η)) (Ioi (0 : ℝ)) :=
    fun x hx ↦ (Complex.hasDerivAt_deriv_coulombWavePlus hL η hx).choose_spec.differentiableAt
      |>.differentiableWithinAt
  have hcont2 : ContinuousOn (deriv (deriv (Complex.coulombWavePlus L η))) (Ioi (0 : ℝ)) := by
    have hcoeff : ContinuousOn (fun x : ℝ ↦
        ((2 * (η : ℂ)) / (x : ℂ) + ((L : ℂ) * ((L : ℂ) + 1)) / (x : ℂ) ^ 2 - 1) *
          Complex.coulombWavePlus L η x) (Ioi (0 : ℝ)) := by
      have hne : ∀ x ∈ Ioi (0 : ℝ), (x : ℂ) ≠ 0 := fun x hx ↦
        Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'
      have h1 : ContinuousOn (fun x : ℝ ↦ (2 * (η : ℂ)) / (x : ℂ)) (Ioi (0 : ℝ)) :=
        continuousOn_const.div Complex.continuous_ofReal.continuousOn hne
      have h2 : ContinuousOn (fun x : ℝ ↦ ((L : ℂ) * ((L : ℂ) + 1)) / (x : ℂ) ^ 2)
          (Ioi (0 : ℝ)) :=
        continuousOn_const.div (Complex.continuous_ofReal.continuousOn.pow 2)
          fun x hx ↦ pow_ne_zero 2 (hne x hx)
      exact ((h1.add h2).sub continuousOn_const).mul hdiff0.continuousOn
    refine hcoeff.congr fun x hx ↦ ?_
    have hode := Complex.coulombWavePlus_ode hL η (Set.mem_Ioi.mp hx)
    linear_combination -hode
  have hcd1 : ContDiffOn ℝ 1 (deriv (Complex.coulombWavePlus L η)) (Ioi (0 : ℝ)) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hdiff1, by simp, contDiffOn_zero.mpr hcont2⟩
  have hcd2 : ContDiffOn ℝ 2 (Complex.coulombWavePlus L η) (Ioi (0 : ℝ)) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hdiff0, by simp, hcd1⟩
  exact hcd2.contDiffAt (isOpen_Ioi.mem_nhds hz)

private lemma contDiffAt_coulombWaveMinus {L : ℝ} (hL : 0 ≤ L) (η : ℝ) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 2 (Complex.coulombWaveMinus L η) z := by
  have hdiff0 : DifferentiableOn ℝ (Complex.coulombWaveMinus L η) (Ioi (0 : ℝ)) := fun x hx ↦
    (Complex.hasDerivAt_coulombWaveMinus hL η hx).choose_spec.differentiableAt
      |>.differentiableWithinAt
  have hdiff1 : DifferentiableOn ℝ (deriv (Complex.coulombWaveMinus L η)) (Ioi (0 : ℝ)) :=
    fun x hx ↦ (Complex.hasDerivAt_deriv_coulombWaveMinus hL η hx).choose_spec.differentiableAt
      |>.differentiableWithinAt
  have hcont2 : ContinuousOn (deriv (deriv (Complex.coulombWaveMinus L η))) (Ioi (0 : ℝ)) := by
    have hcoeff : ContinuousOn (fun x : ℝ ↦
        ((2 * (η : ℂ)) / (x : ℂ) + ((L : ℂ) * ((L : ℂ) + 1)) / (x : ℂ) ^ 2 - 1) *
          Complex.coulombWaveMinus L η x) (Ioi (0 : ℝ)) := by
      have hne : ∀ x ∈ Ioi (0 : ℝ), (x : ℂ) ≠ 0 := fun x hx ↦
        Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'
      have h1 : ContinuousOn (fun x : ℝ ↦ (2 * (η : ℂ)) / (x : ℂ)) (Ioi (0 : ℝ)) :=
        continuousOn_const.div Complex.continuous_ofReal.continuousOn hne
      have h2 : ContinuousOn (fun x : ℝ ↦ ((L : ℂ) * ((L : ℂ) + 1)) / (x : ℂ) ^ 2)
          (Ioi (0 : ℝ)) :=
        continuousOn_const.div (Complex.continuous_ofReal.continuousOn.pow 2)
          fun x hx ↦ pow_ne_zero 2 (hne x hx)
      exact ((h1.add h2).sub continuousOn_const).mul hdiff0.continuousOn
    refine hcoeff.congr fun x hx ↦ ?_
    have hode := Complex.coulombWaveMinus_ode hL η (Set.mem_Ioi.mp hx)
    linear_combination -hode
  have hcd1 : ContDiffOn ℝ 1 (deriv (Complex.coulombWaveMinus L η)) (Ioi (0 : ℝ)) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hdiff1, by simp, contDiffOn_zero.mpr hcont2⟩
  have hcd2 : ContDiffOn ℝ 2 (Complex.coulombWaveMinus L η) (Ioi (0 : ℝ)) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨hdiff0, by simp, hcd1⟩
  exact hcd2.contDiffAt (isOpen_Ioi.mem_nhds hz)

private lemma contDiffAt_matrix_of_entries {ι : Type*} [Fintype ι] {F : ℝ → Matrix ι ι ℂ}
    {R : ℝ} (h : ∀ K N : ι, ContDiffAt ℝ 2 (fun r ↦ F r K N) R) : ContDiffAt ℝ 2 F R := by
  let lm : (ι → ι → ℂ) →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun f ↦ Matrix.of f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact lm.toContinuousLinearMap.contDiff.contDiffAt.comp R
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ h i j)

private lemma deriv2_matrix_apply {ι : Type*} [Fintype ι] {F : ℝ → Matrix ι ι ℂ} {R : ℝ}
    (hF : ContDiffAt ℝ 2 F R) (K N : ι) :
    deriv (deriv F) R K N = deriv (deriv fun r ↦ F r K N) R := by
  have hev : ∀ᶠ r in 𝓝 R, ContDiffAt ℝ 2 F r := hF.eventually (by norm_num)
  have hdiff_ev : ∀ᶠ r in 𝓝 R, ∀ i j : ι, DifferentiableAt ℝ (fun t ↦ F t i j) r := by
    refine hev.mono fun r hr i j ↦ ?_
    exact (hasDerivAt_matrix_iff.mp
      (hr.differentiableAt (by norm_num)).hasDerivAt i j).differentiableAt
  have hF'_diff : ∀ i j : ι, DifferentiableAt ℝ (fun t ↦ deriv F t i j) R := by
    have h1 : ContDiffAt ℝ 1 (deriv F) R := hF.derivWithin (by norm_num)
    intro i j
    exact (hasDerivAt_matrix_iff.mp
      (h1.differentiableAt (by norm_num)).hasDerivAt i j).differentiableAt
  rw [deriv_matrix_apply hF'_diff K N]
  have hcongr : (fun t ↦ deriv F t K N) =ᶠ[𝓝 R] deriv (fun t ↦ F t K N) :=
    hdiff_ev.mono fun r hr ↦ deriv_matrix_apply hr K N
  exact hcongr.deriv_eq

/-- Every entry of `diagCoulombWavePlus` is $C^2$ at every $R > 0$. -/
theorem diagCoulombWavePlus_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P R : ℝ}
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) (hR : 0 < R) :
    ContDiffAt ℝ 2 (diagCoulombWavePlus deg d d1 P) R := by
  refine contDiffAt_matrix_of_entries fun K N ↦ ?_
  by_cases hKN : K = N
  · subst hKN
    have hfn : (fun r ↦ diagCoulombWavePlus deg d d1 P r K K) =
        fun r ↦ partialWavePrefactor (deg K) * Complex.coulombWavePlus
          (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * r) := by
      ext r; simp [diagCoulombWavePlus_def]
    rw [hfn]
    exact contDiffAt_const.mul ((contDiffAt_coulombWavePlus (effectiveOrbitalL_nonneg (hd1 K))
      (sommerfeldParam (d K) P) (mul_pos hP hR)).comp R (contDiffAt_const.mul contDiffAt_id))
  · have hfn : (fun r ↦ diagCoulombWavePlus deg d d1 P r K N) = fun _ ↦ (0 : ℂ) := by
      ext r; simp [diagCoulombWavePlus_def, hKN]
    rw [hfn]
    exact contDiffAt_const

/-- Every entry of `diagCoulombWaveMinus` is $C^2$ at every $R > 0$. -/
theorem diagCoulombWaveMinus_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P R : ℝ}
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) (hR : 0 < R) :
    ContDiffAt ℝ 2 (diagCoulombWaveMinus deg d d1 P) R := by
  refine contDiffAt_matrix_of_entries fun K N ↦ ?_
  by_cases hKN : K = N
  · subst hKN
    have hfn : (fun r ↦ diagCoulombWaveMinus deg d d1 P r K K) =
        fun r ↦ partialWavePrefactor (deg K) * Complex.coulombWaveMinus
          (effectiveOrbitalL (d1 K)) (sommerfeldParam (d K) P) (P * r) := by
      ext r; simp [diagCoulombWaveMinus_def]
    rw [hfn]
    exact contDiffAt_const.mul ((contDiffAt_coulombWaveMinus (effectiveOrbitalL_nonneg (hd1 K))
      (sommerfeldParam (d K) P) (mul_pos hP hR)).comp R (contDiffAt_const.mul contDiffAt_id))
  · have hfn : (fun r ↦ diagCoulombWaveMinus deg d d1 P r K N) = fun _ ↦ (0 : ℂ) := by
      ext r; simp [diagCoulombWaveMinus_def, hKN]
    rw [hfn]
    exact contDiffAt_const

/-- Entrywise diagonal Stage-2 radial ODE for `diagCoulombWavePlus` (`Eq. Z`). -/
theorem diagCoulombWavePlus_diagonal_ode_entry {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P R : ℝ} (K : ι)
    (hd1 : 0 ≤ d1 K) (hP : 0 < P) (hR : 0 < R) :
    -deriv (deriv (fun r ↦ diagCoulombWavePlus deg d d1 P r K K)) R -
      (P : ℂ) ^ 2 * diagCoulombWavePlus deg d d1 P R K K +
      ((d K : ℂ) / (R : ℂ) + (d1 K : ℂ) / (R : ℂ) ^ 2) *
        diagCoulombWavePlus deg d d1 P R K K = 0 := by
  set c : ℂ := partialWavePrefactor (deg K)
  set L : ℝ := effectiveOrbitalL (d1 K)
  have hL : 0 ≤ L := effectiveOrbitalL_nonneg hd1
  have hfn : (fun r ↦ diagCoulombWavePlus deg d d1 P r K K) =
      fun r ↦ c * Complex.coulombWavePlus L (d K / (2 * P)) (P * r) := by
    ext r; simp [c, L, diagCoulombWavePlus_def, sommerfeldParam_def]
  have hval : diagCoulombWavePlus deg d d1 P R K K =
      c * Complex.coulombWavePlus L (d K / (2 * P)) (P * R) := congrFun hfn R
  rw [hfn, hval]
  have hd1_eq : deriv (fun r ↦ c * Complex.coulombWavePlus L (d K / (2 * P)) (P * r)) =
      fun r ↦ c * deriv (fun t ↦ Complex.coulombWavePlus L (d K / (2 * P)) (P * t)) r := by
    ext r; exact deriv_const_mul_field c
  rw [hd1_eq, deriv_const_mul_field c]
  have hLL : (L : ℂ) * ((L : ℂ) + 1) = (d1 K : ℂ) := by
    exact_mod_cast effectiveOrbitalL_sq_add hd1
  have hode := Complex.coulombWavePlus_rescaled_ode hL (d K) hP hR
  rw [hLL] at hode
  linear_combination c * hode

/-- Entrywise diagonal Stage-2 radial ODE for `diagCoulombWaveMinus` (`Eq. Z`). -/
theorem diagCoulombWaveMinus_diagonal_ode_entry {ι : Type*} [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P R : ℝ} (K : ι)
    (hd1 : 0 ≤ d1 K) (hP : 0 < P) (hR : 0 < R) :
    -deriv (deriv (fun r ↦ diagCoulombWaveMinus deg d d1 P r K K)) R -
      (P : ℂ) ^ 2 * diagCoulombWaveMinus deg d d1 P R K K +
      ((d K : ℂ) / (R : ℂ) + (d1 K : ℂ) / (R : ℂ) ^ 2) *
        diagCoulombWaveMinus deg d d1 P R K K = 0 := by
  set c : ℂ := partialWavePrefactor (deg K)
  set L : ℝ := effectiveOrbitalL (d1 K)
  have hL : 0 ≤ L := effectiveOrbitalL_nonneg hd1
  have hfn : (fun r ↦ diagCoulombWaveMinus deg d d1 P r K K) =
      fun r ↦ c * Complex.coulombWaveMinus L (d K / (2 * P)) (P * r) := by
    ext r; simp [c, L, diagCoulombWaveMinus_def, sommerfeldParam_def]
  have hval : diagCoulombWaveMinus deg d d1 P R K K =
      c * Complex.coulombWaveMinus L (d K / (2 * P)) (P * R) := congrFun hfn R
  rw [hfn, hval]
  have hd1_eq : deriv (fun r ↦ c * Complex.coulombWaveMinus L (d K / (2 * P)) (P * r)) =
      fun r ↦ c * deriv (fun t ↦ Complex.coulombWaveMinus L (d K / (2 * P)) (P * t)) r := by
    ext r; exact deriv_const_mul_field c
  rw [hd1_eq, deriv_const_mul_field c]
  have hLL : (L : ℂ) * ((L : ℂ) + 1) = (d1 K : ℂ) := by
    exact_mod_cast effectiveOrbitalL_sq_add hd1
  have hode := Complex.coulombWaveMinus_rescaled_ode hL (d K) hP hR
  rw [hLL] at hode
  linear_combination c * hode

/-- Matrix-form diagonal Stage-2 ODE (`Eq. Z`) for `diagCoulombWavePlus`:
$$\left(-\frac{d^2}{dR^2} - P^2 + \frac{1}{R}\mathbb{D}^{(0)} + \frac{1}{R^2}\mathbb{D}^{(1)}
\right)\check{\mathbb{U}}^+(R, P) = 0.$$ -/
theorem diagCoulombWavePlus_diagonal_ode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P R : ℝ}
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) (hR : 0 < R) :
    -deriv (deriv (diagCoulombWavePlus deg d d1 P)) R -
      ((P : ℂ) ^ 2) • diagCoulombWavePlus deg d d1 P R +
      ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ)) +
        (((R : ℂ) ^ 2)⁻¹) • Matrix.diagonal (fun K ↦ (d1 K : ℂ))) *
        diagCoulombWavePlus deg d d1 P R = 0 := by
  have hcd := diagCoulombWavePlus_contDiffAt deg d d1 hd1 hP hR
  ext K N
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.diagonal_mul, smul_eq_mul]
  rw [deriv2_matrix_apply hcd K N]
  by_cases hKN : K = N
  · subst hKN
    have hode := diagCoulombWavePlus_diagonal_ode_entry deg d d1 K (hd1 K) hP hR
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, add_mul] using hode
  · have hzero : (fun r ↦ diagCoulombWavePlus deg d d1 P r K N) = fun _ ↦ (0 : ℂ) := by
      ext r; simp [diagCoulombWavePlus_def, hKN]
    rw [hzero]
    simp [diagCoulombWavePlus_def, hKN]

/-- Matrix-form diagonal Stage-2 ODE (`Eq. Z`) for `diagCoulombWaveMinus`:
$$\left(-\frac{d^2}{dR^2} - P^2 + \frac{1}{R}\mathbb{D}^{(0)} + \frac{1}{R^2}\mathbb{D}^{(1)}
\right)\check{\mathbb{U}}^-(R, P) = 0.$$ -/
theorem diagCoulombWaveMinus_diagonal_ode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (d d1 : ι → ℝ) {P R : ℝ}
    (hd1 : ∀ K, 0 ≤ d1 K) (hP : 0 < P) (hR : 0 < R) :
    -deriv (deriv (diagCoulombWaveMinus deg d d1 P)) R -
      ((P : ℂ) ^ 2) • diagCoulombWaveMinus deg d d1 P R +
      ((R : ℂ)⁻¹ • Matrix.diagonal (fun K ↦ (d K : ℂ)) +
        (((R : ℂ) ^ 2)⁻¹) • Matrix.diagonal (fun K ↦ (d1 K : ℂ))) *
        diagCoulombWaveMinus deg d d1 P R = 0 := by
  have hcd := diagCoulombWaveMinus_contDiffAt deg d d1 hd1 hP hR
  ext K N
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.zero_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.diagonal_mul, smul_eq_mul]
  rw [deriv2_matrix_apply hcd K N]
  by_cases hKN : K = N
  · subst hKN
    have hode := diagCoulombWaveMinus_diagonal_ode_entry deg d d1 K (hd1 K) hP hR
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, add_mul] using hode
  · have hzero : (fun r ↦ diagCoulombWaveMinus deg d d1 P r K N) = fun _ ↦ (0 : ℂ) := by
      ext r; simp [diagCoulombWaveMinus_def, hKN]
    rw [hzero]
    simp [diagCoulombWaveMinus_def, hKN]

end Papers.arxiv_2206_07374
