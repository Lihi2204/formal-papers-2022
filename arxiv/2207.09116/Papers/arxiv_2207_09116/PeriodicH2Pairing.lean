module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.PerturbationRhs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Unified Periodic $H^2$ Energy Pairing and Uniform $H^1$ RHS Bound

Two-sided periodic $H^2$ energy pairing inequality and uniform $H^1$ right-hand-side bound for
$C^3$ $P$-periodic slices of the perturbation PDE `(4.1)` / `(4.3)`, shared between Proposition 4.1
and the spectral Galerkin approximations (`arXiv:2207.09116v1`).

## Main declarations

- `Papers.arxiv_2207_09116.exists_periodicH2_rhs_pairing_le`: two-sided periodic $H^2$ energy
  pairing bound and uniform $H^1$ RHS bound with constants independent of shift $c$ and slice data.

## Formalization notes

None for the theorem statement. In the informal proof of Proposition 4.1 (`Manuscript1.tex`,
lines 511–535), $\tilde{\Lambda}_{tt}$ swaps the $\lambda_1$ and $\lambda_2$ rows and omits
the $\alpha'(t)$ term in $\partial_t^2 u_\alpha(t) = (\alpha'(t) + \alpha(t)^2) u_\alpha(t)$;
our formal proof retains the exact second derivative.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open CompressibleEuler Filter MeasureTheory Set TauCeti intervalIntegral
open scoped ContDiff Real Topology

section PeriodicPairingBounds

private lemma contDiff_two_bgVelocity {P : ℝ} {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    (uBar : ℝ) :
    ContDiff ℝ 2 (bgVelocity uBar α) ∧
      deriv (bgVelocity uBar α) = (fun t ↦ α t * bgVelocity uBar α t) ∧
      iteratedDeriv 2 (bgVelocity uBar α) =
        (fun t ↦ (deriv α t + α t ^ 2) * bgVelocity uBar α t) := by
  have h1 : deriv (bgVelocity uBar α) = fun t ↦ α t * bgVelocity uBar α t :=
    funext fun t ↦ (hasDerivAt_bgVelocity hα.continuous uBar t).deriv
  have hcd1 : ContDiff ℝ 1 (bgVelocity uBar α) := contDiff_one_bgVelocity hα.continuous uBar
  have hcd2 : ContDiff ℝ 2 (bgVelocity uBar α) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_bgVelocity hα.continuous uBar t).differentiableAt, by simp, ?_⟩
    rw [h1]; exact (hα.contDiff.of_le one_le_two).mul hcd1
  refine ⟨hcd2, h1, funext fun t ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have hdα := ((hα.contDiff.of_le one_le_two).differentiable one_ne_zero t).hasDerivAt
  have hdu := hasDerivAt_bgVelocity hα.continuous uBar t
  have hd_prod := hdα.mul hdu
  change HasDerivAt (fun s ↦ α s * bgVelocity uBar α s) _ t at hd_prod
  rw [hd_prod.deriv]; ring

private lemma deriv_inv_comp_two {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hne : ∀ t, g t ≠ 0) :
    ContDiff ℝ 2 (fun t ↦ 1 / g t) ∧
      (∀ t, deriv (fun s ↦ 1 / g s) t = -(deriv g t / g t ^ 2)) ∧
      (∀ t, iteratedDeriv 2 (fun s ↦ 1 / g s) t =
        2 * deriv g t ^ 2 / g t ^ 3 - iteratedDeriv 2 g t / g t ^ 2) := by
  have hinv : ContDiff ℝ 2 (fun t ↦ 1 / g t) := contDiff_const.div hg hne
  have hd1 : ∀ t, deriv (fun s ↦ 1 / g s) t = -(deriv g t / g t ^ 2) := fun t ↦ by
    have h1 := (hasDerivAt_const t (1 : ℝ)).div
      (hg.differentiable (by norm_num) t).hasDerivAt (hne t)
    change HasDerivAt (fun s ↦ 1 / g s) _ t at h1
    rw [h1.deriv]; ring
  refine ⟨hinv, hd1, fun t ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun s ↦ 1 / g s) =
      fun s ↦ -(deriv g s / g s ^ 2) from funext hd1]
  have hdg : HasDerivAt (deriv g) (iteratedDeriv 2 g t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hg' : ContDiff ℝ ((1 : ℕ) + 1) g := hg
    exact (((contDiff_succ_iff_deriv.mp hg').2.2).differentiable one_ne_zero t).hasDerivAt
  have hg2 : HasDerivAt (fun s ↦ g s ^ 2) (2 * g t * deriv g t) t := by
    have hdg' := (hg.differentiable (by norm_num) t).hasDerivAt
    have hmul := hdg'.mul hdg'
    change HasDerivAt (fun s ↦ g s * g s) _ t at hmul
    rw [show (fun s ↦ g s * g s) = fun s ↦ g s ^ 2 from funext fun s ↦ (sq (g s)).symm] at hmul
    exact hmul.congr_deriv (by ring)
  have hq := (hdg.div hg2 (pow_ne_zero 2 (hne t))).neg
  change HasDerivAt (fun s ↦ -(deriv g s / g s ^ 2)) _ t at hq
  rw [hq.deriv]; field_simp [hne t]; ring

private lemma scalar_h2_ibp {P : ℝ} (c : ℝ) {μ g : ℝ → ℝ}
    (hμ_cd : ContDiff ℝ 2 μ) (hg_cd : ContDiff ℝ 1 g)
    (hμ_per : Function.Periodic μ P) (hg_per : Function.Periodic g P) :
    ∫ t in c..c + P, g t * (-μ t * deriv g t) =
      ∫ t in c..c + P, (1 / 2) * deriv μ t * g t ^ 2 := by
  have hμ1_cd : ContDiff ℝ 1 (deriv μ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) μ from hμ_cd)).2.2
  have h := integral_periodic_mul_deriv_self (P := P) c hμ_per hg_per
    hμ1_cd.continuous (hg_cd.continuous_deriv le_rfl)
    (fun t ↦ (hμ_cd.differentiable (by norm_num) t).hasDerivAt)
    (fun t ↦ (hg_cd.differentiable one_ne_zero t).hasDerivAt)
  have h1 : ∫ t in c..c + P, g t * (-μ t * deriv g t) =
      -(∫ t in c..c + P, μ t * (deriv g t * g t)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h1, h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

private lemma scalar_h2_R_derivs {P : ℝ} {μ q f h : ℝ → ℝ}
    (hμ_cd : ContDiff ℝ 2 μ) (hq_cd : ContDiff ℝ 2 q)
    (hf_cd : ContDiff ℝ 3 f) (hh_cd : ContDiff ℝ 2 h)
    (hμ_per : Function.Periodic μ P) (hq_per : Function.Periodic q P)
    (hf_per : Function.Periodic f P) (hh_per : Function.Periodic h P) :
    let R : ℝ → ℝ := fun t ↦ -μ t * deriv f t + q t * μ t * h t
    ContDiff ℝ 2 R ∧ Function.Periodic R P ∧
    (∀ t, deriv R t = -μ t * iteratedDeriv 2 f t - deriv μ t * deriv f t +
      (deriv q t * μ t * h t + q t * deriv μ t * h t + q t * μ t * deriv h t)) ∧
    (∀ t, iteratedDeriv 2 R t =
      -μ t * deriv (iteratedDeriv 2 f) t - 2 * deriv μ t * iteratedDeriv 2 f t -
        iteratedDeriv 2 μ t * deriv f t +
        (iteratedDeriv 2 q t * μ t * h t + 2 * deriv q t * deriv μ t * h t +
          2 * deriv q t * μ t * deriv h t + q t * iteratedDeriv 2 μ t * h t +
          2 * q t * deriv μ t * deriv h t + q t * μ t * iteratedDeriv 2 h t)) := by
  let R : ℝ → ℝ := fun t ↦ -μ t * deriv f t + q t * μ t * h t
  have hf1_cd : ContDiff ℝ 2 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f from hf_cd)).2.2
  have hf2_cd : ContDiff ℝ 1 (iteratedDeriv 2 f) := by
    rw [show iteratedDeriv 2 f = deriv (deriv f) from funext fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) (deriv f) from hf1_cd)).2.2
  have hR_cd : ContDiff ℝ 2 R := (hμ_cd.neg.mul hf1_cd).add ((hq_cd.mul hμ_cd).mul hh_cd)
  have hR_per : Function.Periodic R P := fun t ↦ by
    simp only [R, hμ_per t, hq_per t, hh_per t, hf_per.deriv t]
  have hμ1_cd : ContDiff ℝ 1 (deriv μ) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) μ from hμ_cd)).2.2
  have hq1_cd : ContDiff ℝ 1 (deriv q) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) q from hq_cd)).2.2
  have hh1_cd : ContDiff ℝ 1 (deriv h) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) h from hh_cd)).2.2
  have hdR1 : ∀ t, deriv R t = -μ t * iteratedDeriv 2 f t - deriv μ t * deriv f t +
      (deriv q t * μ t * h t + q t * deriv μ t * h t + q t * μ t * deriv h t) := fun t ↦ by
    have d1 := ((hμ_cd.differentiable (by norm_num) t).hasDerivAt.neg).mul
      (hf1_cd.differentiable (by norm_num) t).hasDerivAt
    have d2 := (((hq_cd.differentiable (by norm_num) t).hasDerivAt.mul
      (hμ_cd.differentiable (by norm_num) t).hasDerivAt).mul
      (hh_cd.differentiable (by norm_num) t).hasDerivAt)
    have hd_sum := d1.add d2
    change HasDerivAt R _ t at hd_sum
    rw [hd_sum.deriv, iteratedDeriv_succ, iteratedDeriv_one]
    dsimp only [Pi.neg_apply, Pi.mul_apply]; ring
  refine ⟨hR_cd, hR_per, hdR1, fun t ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv R = fun s ↦
      -μ s * iteratedDeriv 2 f s - deriv μ s * deriv f s +
      (deriv q s * μ s * h s + q s * deriv μ s * h s + q s * μ s * deriv h s) from funext hdR1]
  have dμ := (hμ_cd.differentiable (by norm_num) t).hasDerivAt
  have dμ1 := (hμ1_cd.differentiable one_ne_zero t).hasDerivAt
  have dq := (hq_cd.differentiable (by norm_num) t).hasDerivAt
  have dq1 := (hq1_cd.differentiable one_ne_zero t).hasDerivAt
  have df1 := (hf1_cd.differentiable (by norm_num) t).hasDerivAt
  have df2 := (hf2_cd.differentiable one_ne_zero t).hasDerivAt
  have dh := (hh_cd.differentiable (by norm_num) t).hasDerivAt
  have dh1 := (hh1_cd.differentiable one_ne_zero t).hasDerivAt
  have hda := (((dμ.neg.mul df2).sub (dμ1.mul df1)).add
    (((dq1.mul dμ).mul dh).add ((dq.mul dμ1).mul dh) |>.add ((dq.mul dμ).mul dh1)))
  change HasDerivAt (fun s ↦ -μ s * iteratedDeriv 2 f s - deriv μ s * deriv f s +
    (deriv q s * μ s * h s + q s * deriv μ s * h s + q s * μ s * deriv h s)) _ t at hda
  rw [hda.deriv]
  have h2eq : ∀ g : ℝ → ℝ, iteratedDeriv 2 g t = deriv (deriv g) t := fun g ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2eq f, h2eq μ, h2eq q, h2eq h]
  dsimp only [Pi.neg_apply, Pi.mul_apply]; ring

private lemma scalar_h2_pairing_eq {P c : ℝ} {μ q f h : ℝ → ℝ}
    (hμ_cd : ContDiff ℝ 2 μ) (hq_cd : ContDiff ℝ 2 q)
    (hf_cd : ContDiff ℝ 3 f) (hh_cd : ContDiff ℝ 2 h)
    (hμ_per : Function.Periodic μ P) (hf_per : Function.Periodic f P)
    {R : ℝ → ℝ} (hR_eq : ∀ t, R t = -μ t * deriv f t + q t * μ t * h t)
    (hR_cd : ContDiff ℝ 2 R)
    (hdR1 : ∀ t, deriv R t = -μ t * iteratedDeriv 2 f t - deriv μ t * deriv f t +
      (deriv q t * μ t * h t + q t * deriv μ t * h t + q t * μ t * deriv h t))
    (hdR2 : ∀ t, iteratedDeriv 2 R t =
      -μ t * deriv (iteratedDeriv 2 f) t - 2 * deriv μ t * iteratedDeriv 2 f t -
        iteratedDeriv 2 μ t * deriv f t +
        (iteratedDeriv 2 q t * μ t * h t + 2 * deriv q t * deriv μ t * h t +
          2 * deriv q t * μ t * deriv h t + q t * iteratedDeriv 2 μ t * h t +
          2 * q t * deriv μ t * deriv h t + q t * μ t * iteratedDeriv 2 h t)) :
    ∫ t in c..c + P, (f t * R t + deriv f t * deriv R t +
        iteratedDeriv 2 f t * iteratedDeriv 2 R t) =
      ∫ t in c..c + P,
        (((1 / 2) * deriv μ t * f t ^ 2 + q t * μ t * f t * h t) +
         (-(1 / 2) * deriv μ t * deriv f t ^ 2 +
           (deriv q t * μ t * h t + q t * deriv μ t * h t + q t * μ t * deriv h t) * deriv f t) +
         (-(3 / 2) * deriv μ t * iteratedDeriv 2 f t ^ 2 -
           iteratedDeriv 2 μ t * deriv f t * iteratedDeriv 2 f t +
           (iteratedDeriv 2 q t * μ t * h t + 2 * deriv q t * deriv μ t * h t +
             2 * deriv q t * μ t * deriv h t + q t * iteratedDeriv 2 μ t * h t +
             2 * q t * deriv μ t * deriv h t + q t * μ t * iteratedDeriv 2 h t) *
             iteratedDeriv 2 f t)) := by
  have hci : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume c (c + P) :=
    fun hg ↦ hg.intervalIntegrable c (c + P)
  have hf1_cd : ContDiff ℝ 2 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f from hf_cd)).2.2
  have hf2_cd : ContDiff ℝ 1 (iteratedDeriv 2 f) := by
    rw [show iteratedDeriv 2 f = deriv (deriv f) from funext fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) (deriv f) from hf1_cd)).2.2
  have hf2_per : Function.Periodic (iteratedDeriv 2 f) P := by
    rw [show iteratedDeriv 2 f = deriv (deriv f) from funext fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact hf_per.deriv.deriv
  have hf0c := hf_cd.continuous; have hf1c := hf1_cd.continuous
  have hf2c := hf2_cd.continuous; have hf3c := hf2_cd.continuous_deriv le_rfl
  have hμ0c := hμ_cd.continuous; have hμ1c := hμ_cd.continuous_deriv one_le_two
  have hμ2c := hμ_cd.continuous_iteratedDeriv 2 le_rfl
  have hq0c := hq_cd.continuous; have hq1c := hq_cd.continuous_deriv one_le_two
  have hq2c := hq_cd.continuous_iteratedDeriv 2 le_rfl
  have hh0c := hh_cd.continuous; have hh1c := hh_cd.continuous_deriv one_le_two
  have hh2c := hh_cd.continuous_iteratedDeriv 2 le_rfl
  have hR0c := hR_cd.continuous; have hR1c := hR_cd.continuous_deriv one_le_two
  have hR2c := hR_cd.continuous_iteratedDeriv 2 le_rfl
  have hibp0 := scalar_h2_ibp c hμ_cd (hf_cd.of_le (by norm_num)) hμ_per hf_per
  have hibp1 : ∫ t in c..c + P, deriv f t * (-μ t * iteratedDeriv 2 f t) =
      ∫ t in c..c + P, (1 / 2) * deriv μ t * deriv f t ^ 2 := by
    have h1 := scalar_h2_ibp c hμ_cd (hf1_cd.of_le one_le_two) hμ_per hf_per.deriv
    have heq : (fun t ↦ deriv f t * (-μ t * iteratedDeriv 2 f t)) =
        fun t ↦ deriv f t * (-μ t * deriv (deriv f) t) := funext fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [heq]
  have hibp2 := scalar_h2_ibp c hμ_cd hf2_cd hμ_per hf2_per
  have hP0 : ∫ t in c..c + P, f t * R t =
      ∫ t in c..c + P, ((1 / 2) * deriv μ t * f t ^ 2 + q t * μ t * f t * h t) := by
    have hsp : ∫ t in c..c + P, f t * R t =
        (∫ t in c..c + P, f t * (-μ t * deriv f t)) +
          ∫ t in c..c + P, q t * μ t * f t * h t := by
      rw [← intervalIntegral.integral_add
        (hci (by fun_prop : Continuous fun t ↦ f t * (-μ t * deriv f t)))
        (hci (by fun_prop : Continuous fun t ↦ q t * μ t * f t * h t))]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [hR_eq t]; ring
    rw [hsp, hibp0, ← intervalIntegral.integral_add
      (hci (by fun_prop : Continuous fun t ↦ (1 / 2) * deriv μ t * f t ^ 2))
      (hci (by fun_prop : Continuous fun t ↦ q t * μ t * f t * h t))]
  have hP1 : ∫ t in c..c + P, deriv f t * deriv R t =
      ∫ t in c..c + P, (-(1 / 2) * deriv μ t * deriv f t ^ 2 +
        (deriv q t * μ t * h t + q t * deriv μ t * h t + q t * μ t * deriv h t) * deriv f t) := by
    let rem1 : ℝ → ℝ := fun t ↦ -deriv μ t * deriv f t ^ 2 +
      (deriv q t * μ t * h t + q t * deriv μ t * h t + q t * μ t * deriv h t) * deriv f t
    have hrem1_c : Continuous rem1 := by dsimp only [rem1]; fun_prop
    have hsp : ∫ t in c..c + P, deriv f t * deriv R t =
        (∫ t in c..c + P, deriv f t * (-μ t * iteratedDeriv 2 f t)) +
          ∫ t in c..c + P, rem1 t := by
      rw [← intervalIntegral.integral_add
        (hci (by fun_prop : Continuous fun t ↦ deriv f t * (-μ t * iteratedDeriv 2 f t)))
        (hci hrem1_c)]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [hdR1 t]; dsimp only [rem1]; ring
    rw [hsp, hibp1, ← intervalIntegral.integral_add
      (hci (by fun_prop : Continuous fun t ↦ (1 / 2) * deriv μ t * deriv f t ^ 2)) (hci hrem1_c)]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [rem1]; ring
  have hP2 : ∫ t in c..c + P, iteratedDeriv 2 f t * iteratedDeriv 2 R t =
      ∫ t in c..c + P, (-(3 / 2) * deriv μ t * iteratedDeriv 2 f t ^ 2 -
        iteratedDeriv 2 μ t * deriv f t * iteratedDeriv 2 f t +
        (iteratedDeriv 2 q t * μ t * h t + 2 * deriv q t * deriv μ t * h t +
          2 * deriv q t * μ t * deriv h t + q t * iteratedDeriv 2 μ t * h t +
          2 * q t * deriv μ t * deriv h t + q t * μ t * iteratedDeriv 2 h t) *
          iteratedDeriv 2 f t) := by
    let rem2 : ℝ → ℝ := fun t ↦ -2 * deriv μ t * iteratedDeriv 2 f t ^ 2 -
      iteratedDeriv 2 μ t * deriv f t * iteratedDeriv 2 f t +
      (iteratedDeriv 2 q t * μ t * h t + 2 * deriv q t * deriv μ t * h t +
        2 * deriv q t * μ t * deriv h t + q t * iteratedDeriv 2 μ t * h t +
        2 * q t * deriv μ t * deriv h t + q t * μ t * iteratedDeriv 2 h t) *
        iteratedDeriv 2 f t
    have hrem2_c : Continuous rem2 := by dsimp only [rem2]; fun_prop
    have hsp : ∫ t in c..c + P, iteratedDeriv 2 f t * iteratedDeriv 2 R t =
        (∫ t in c..c + P, iteratedDeriv 2 f t * (-μ t * deriv (iteratedDeriv 2 f) t)) +
          ∫ t in c..c + P, rem2 t := by
      rw [← intervalIntegral.integral_add
        (hci (by fun_prop : Continuous fun t ↦
          iteratedDeriv 2 f t * (-μ t * deriv (iteratedDeriv 2 f) t)))
        (hci hrem2_c)]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [hdR2 t]; dsimp only [rem2]; ring
    rw [hsp, hibp2, ← intervalIntegral.integral_add
      (hci (by fun_prop : Continuous fun t ↦ (1 / 2) * deriv μ t * iteratedDeriv 2 f t ^ 2))
      (hci hrem2_c)]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [rem2]; ring
  have hI0c : Continuous fun t ↦ (1 / 2) * deriv μ t * f t ^ 2 + q t * μ t * f t * h t := by
    fun_prop
  have hI1c : Continuous fun t ↦ -(1 / 2) * deriv μ t * deriv f t ^ 2 +
      (deriv q t * μ t * h t + q t * deriv μ t * h t + q t * μ t * deriv h t) * deriv f t := by
    fun_prop
  have hI2c : Continuous fun t ↦ -(3 / 2) * deriv μ t * iteratedDeriv 2 f t ^ 2 -
      iteratedDeriv 2 μ t * deriv f t * iteratedDeriv 2 f t +
      (iteratedDeriv 2 q t * μ t * h t + 2 * deriv q t * deriv μ t * h t +
        2 * deriv q t * μ t * deriv h t + q t * iteratedDeriv 2 μ t * h t +
        2 * q t * deriv μ t * deriv h t + q t * μ t * iteratedDeriv 2 h t) *
        iteratedDeriv 2 f t := by fun_prop
  have h0R : Continuous fun t ↦ f t * R t := hf0c.mul hR0c
  have h1R : Continuous fun t ↦ deriv f t * deriv R t := hf1c.mul hR1c
  have h2R : Continuous fun t ↦ iteratedDeriv 2 f t * iteratedDeriv 2 R t := hf2c.mul hR2c
  have hI01c : Continuous fun t ↦ ((1 / 2) * deriv μ t * f t ^ 2 + q t * μ t * f t * h t) +
      (-(1 / 2) * deriv μ t * deriv f t ^ 2 +
        (deriv q t * μ t * h t + q t * deriv μ t * h t + q t * μ t * deriv h t) * deriv f t) :=
    hI0c.add hI1c
  rw [intervalIntegral.integral_add ((hci h0R).add (hci h1R)) (hci h2R),
    intervalIntegral.integral_add (hci h0R) (hci h1R),
    hP0, hP1, hP2, ← intervalIntegral.integral_add (hci hI0c) (hci hI1c),
    ← intervalIntegral.integral_add (hci hI01c) (hci hI2c)]

private lemma scalar_h2_I2_pointwise {K₀ CB Mf0 Mf1 Mq : ℝ} (hK₀ : 0 ≤ K₀) (hCB : 0 ≤ CB)
    (hMq : 0 ≤ Mq) {μ dμ A B q dq dq2 f1 f2 h dh dh2 g2 : ℝ}
    (hμK : |q * μ| ≤ K₀) (hdqμK : |dq * μ| ≤ K₀) (hqdμK : |q * dμ| ≤ K₀)
    (hdqdμK : |dq * dμ| ≤ K₀) (hdq2μK : |dq2 * μ| ≤ K₀) (hqAK : |q * A| ≤ K₀)
    (hdμK : |dμ| ≤ K₀) (hAK : |A| ≤ K₀) (hK7 : CB * Mf1 ≤ K₀) (hK8 : Mq * CB * Mf0 ≤ K₀)
    (hq : |q| ≤ Mq) (hf1 : |f1| ≤ Mf1) (hB : |B| ≤ CB * g2) (hg2 : 0 ≤ g2)
    (hh : |h| ≤ 2 * Mf0) :
    |(-(3 / 2) * dμ * f2 ^ 2 - (A + B) * f1 * f2 +
      (dq2 * μ * h + 2 * dq * dμ * h + 2 * dq * μ * dh + q * (A + B) * h +
        2 * q * dμ * dh + q * μ * dh2) * f2)| ≤
      K₀ * (f1 ^ 2 + 12 * f2 ^ 2 + 4 * h ^ 2 + 4 * dh ^ 2 + dh2 ^ 2 + 3 * g2 ^ 2) := by
  have hxy : ∀ a b : ℝ, |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := fun a b ↦ by
    rw [abs_mul]; linarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have habs_m : ∀ c a b : ℝ, |c| ≤ K₀ → |c * a * b| ≤ K₀ * (a ^ 2 + b ^ 2) / 2 := fun c a b hc ↦ by
    rw [mul_assoc, abs_mul]
    calc |c| * |a * b| ≤ K₀ * ((a ^ 2 + b ^ 2) / 2) := mul_le_mul hc (hxy a b) (abs_nonneg _) hK₀
      _ = K₀ * (a ^ 2 + b ^ 2) / 2 := by ring
  have h1 : |-(3 / 2) * dμ * f2 ^ 2| ≤ (3 / 2) * K₀ * f2 ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdμK (by norm_num)) (sq_nonneg f2)
  have h2a : |A * f1 * f2| ≤ K₀ * (f1 ^ 2 + f2 ^ 2) / 2 := habs_m _ _ _ hAK
  have h2b : |B * f1 * f2| ≤ K₀ * (g2 ^ 2 + f2 ^ 2) / 2 := by
    rw [abs_mul, abs_mul]
    calc |B| * |f1| * |f2| ≤ (CB * g2) * Mf1 * |f2| :=
          mul_le_mul_of_nonneg_right (mul_le_mul hB hf1 (abs_nonneg _) (by positivity))
            (abs_nonneg _)
      _ = (CB * Mf1) * |g2 * f2| := by rw [abs_mul, abs_of_nonneg hg2]; ring
      _ ≤ K₀ * ((g2 ^ 2 + f2 ^ 2) / 2) :=
          mul_le_mul hK7 (hxy g2 f2) (abs_nonneg _) hK₀
      _ = K₀ * (g2 ^ 2 + f2 ^ 2) / 2 := by ring
  have h3 : |dq2 * μ * h * f2| ≤ K₀ * (h ^ 2 + f2 ^ 2) / 2 := by
    rw [show dq2 * μ * h * f2 = (dq2 * μ) * h * f2 by ring]; exact habs_m _ _ _ hdq2μK
  have h4 : |2 * dq * dμ * h * f2| ≤ K₀ * (h ^ 2 + f2 ^ 2) := by
    rw [show 2 * dq * dμ * h * f2 = 2 * ((dq * dμ) * h * f2) by ring, abs_mul, abs_two]
    linarith [habs_m (dq * dμ) h f2 hdqdμK]
  have h5 : |2 * dq * μ * dh * f2| ≤ K₀ * (dh ^ 2 + f2 ^ 2) := by
    rw [show 2 * dq * μ * dh * f2 = 2 * ((dq * μ) * dh * f2) by ring, abs_mul, abs_two]
    linarith [habs_m (dq * μ) dh f2 hdqμK]
  have h6a : |q * A * h * f2| ≤ K₀ * (h ^ 2 + f2 ^ 2) / 2 := by
    rw [show q * A * h * f2 = (q * A) * h * f2 by ring]; exact habs_m _ _ _ hqAK
  have h6b : |q * B * h * f2| ≤ K₀ * (g2 ^ 2 + f2 ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul]
    calc |q| * |B| * |h| * |f2| ≤ Mq * (CB * g2) * (2 * Mf0) * |f2| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hq hB (abs_nonneg _) hMq) hh (abs_nonneg _) (by positivity))
            (abs_nonneg _)
      _ = 2 * ((Mq * CB * Mf0) * |g2 * f2|) := by rw [abs_mul, abs_of_nonneg hg2]; ring
      _ ≤ 2 * (K₀ * ((g2 ^ 2 + f2 ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hK8 (hxy g2 f2) (abs_nonneg _) hK₀) zero_le_two
      _ = K₀ * (g2 ^ 2 + f2 ^ 2) := by ring
  have h7 : |2 * q * dμ * dh * f2| ≤ K₀ * (dh ^ 2 + f2 ^ 2) := by
    rw [show 2 * q * dμ * dh * f2 = 2 * ((q * dμ) * dh * f2) by ring, abs_mul, abs_two]
    linarith [habs_m (q * dμ) dh f2 hqdμK]
  have h8 : |q * μ * dh2 * f2| ≤ K₀ * (dh2 ^ 2 + f2 ^ 2) / 2 := by
    rw [show q * μ * dh2 * f2 = (q * μ) * dh2 * f2 by ring]; exact habs_m _ _ _ hμK
  set s1 := -(3 / 2) * dμ * f2 ^ 2 - A * f1 * f2
  set s2 := -(B * f1 * f2) + dq2 * μ * h * f2
  set s3 := 2 * dq * dμ * h * f2 + 2 * dq * μ * dh * f2
  set s4 := q * A * h * f2 + q * B * h * f2
  set s5 := 2 * q * dμ * dh * f2 + q * μ * dh2 * f2
  have hs1 : |s1| ≤ (3 / 2) * K₀ * f2 ^ 2 + K₀ * (f1 ^ 2 + f2 ^ 2) / 2 :=
    (abs_sub _ _).trans (add_le_add h1 h2a)
  have hs2 : |s2| ≤ K₀ * (g2 ^ 2 + f2 ^ 2) / 2 + K₀ * (h ^ 2 + f2 ^ 2) / 2 :=
    (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact h2b) h3)
  have hs3 : |s3| ≤ K₀ * (h ^ 2 + f2 ^ 2) + K₀ * (dh ^ 2 + f2 ^ 2) :=
    (abs_add_le _ _).trans (add_le_add h4 h5)
  have hs4 : |s4| ≤ K₀ * (h ^ 2 + f2 ^ 2) / 2 + K₀ * (g2 ^ 2 + f2 ^ 2) :=
    (abs_add_le _ _).trans (add_le_add h6a h6b)
  have hs5 : |s5| ≤ K₀ * (dh ^ 2 + f2 ^ 2) + K₀ * (dh2 ^ 2 + f2 ^ 2) / 2 :=
    (abs_add_le _ _).trans (add_le_add h7 h8)
  have hcomb : |-(3 / 2) * dμ * f2 ^ 2 - (A + B) * f1 * f2 +
      (dq2 * μ * h + 2 * dq * dμ * h + 2 * dq * μ * dh + q * (A + B) * h +
        2 * q * dμ * dh + q * μ * dh2) * f2| ≤
      |s1| + |s2| + (|s3| + |s4| + |s5|) := by
    calc |-(3 / 2) * dμ * f2 ^ 2 - (A + B) * f1 * f2 +
          (dq2 * μ * h + 2 * dq * dμ * h + 2 * dq * μ * dh + q * (A + B) * h +
            2 * q * dμ * dh + q * μ * dh2) * f2|
        = |(s1 + s2) + ((s3 + s4) + s5)| := by congr 1; dsimp only [s1, s2, s3, s4, s5]; ring
      _ ≤ |s1 + s2| + |(s3 + s4) + s5| := abs_add_le (s1 + s2) ((s3 + s4) + s5)
      _ ≤ (|s1| + |s2|) + (|s3 + s4| + |s5|) :=
          add_le_add (abs_add_le s1 s2) (abs_add_le (s3 + s4) s5)
      _ ≤ (|s1| + |s2|) + ((|s3| + |s4|) + |s5|) :=
          add_le_add le_rfl (add_le_add (abs_add_le s3 s4) le_rfl)
      _ = |s1| + |s2| + (|s3| + |s4| + |s5|) := by ring
  have hk_h : 0 ≤ K₀ * h ^ 2 := mul_nonneg hK₀ (sq_nonneg h)
  have hk_dh : 0 ≤ K₀ * dh ^ 2 := mul_nonneg hK₀ (sq_nonneg dh)
  have hk_dh2 : 0 ≤ K₀ * dh2 ^ 2 := mul_nonneg hK₀ (sq_nonneg dh2)
  have hk_g2 : 0 ≤ K₀ * g2 ^ 2 := mul_nonneg hK₀ (sq_nonneg g2)
  have hk_f1 : 0 ≤ K₀ * f1 ^ 2 := mul_nonneg hK₀ (sq_nonneg f1)
  have hk_f2 : 0 ≤ K₀ * f2 ^ 2 := mul_nonneg hK₀ (sq_nonneg f2)
  linarith

private lemma scalar_h2_I_pointwise_bound {Mμ Mμ1 MA Mq Mf0 Mf1 CB : ℝ}
    (hMμ : 0 ≤ Mμ) (hMμ1 : 0 ≤ Mμ1) (hMA : 0 ≤ MA) (hMq : 0 ≤ Mq)
    (hMf0 : 0 ≤ Mf0) (hMf1 : 0 ≤ Mf1) (hCB : 0 ≤ CB)
    {μ dμ A B q dq dq2 f0 f1 f2 h dh dh2 g2 : ℝ}
    (hμ : |μ| ≤ Mμ) (hdμ : |dμ| ≤ Mμ1) (hA : |A| ≤ MA)
    (hq : |q| ≤ Mq) (hdq : |dq| ≤ Mq) (hdq2 : |dq2| ≤ Mq)
    (hf1 : |f1| ≤ Mf1) (hB : |B| ≤ CB * g2) (hg2 : 0 ≤ g2) (hh : |h| ≤ 2 * Mf0) :
    |((1 / 2) * dμ * f0 ^ 2 + q * μ * f0 * h) +
      (-(1 / 2) * dμ * f1 ^ 2 + (dq * μ * h + q * dμ * h + q * μ * dh) * f1) +
      (-(3 / 2) * dμ * f2 ^ 2 - (A + B) * f1 * f2 +
        (dq2 * μ * h + 2 * dq * dμ * h + 2 * dq * μ * dh + q * (A + B) * h +
          2 * q * dμ * dh + q * μ * dh2) * f2)| ≤
      (Mμ + Mμ1 + MA + 1) * (Mq + 1) * (Mf0 + Mf1 + 1) * (CB + 1) * 16 *
        (f0 ^ 2 + f1 ^ 2 + f2 ^ 2 + h ^ 2 + dh ^ 2 + dh2 ^ 2 + g2 ^ 2) := by
  set P₁ := Mμ + Mμ1 + MA + 1; set P₂ := Mq + 1
  set P₃ := Mf0 + Mf1 + 1; set P₄ := CB + 1
  set K₀ := P₁ * P₂ * P₃ * P₄
  have hP₁ : 1 ≤ P₁ := by dsimp only [P₁]; linarith
  have hP₂ : 1 ≤ P₂ := by dsimp only [P₂]; linarith
  have hP₃ : 1 ≤ P₃ := by dsimp only [P₃]; linarith
  have hP₄ : 1 ≤ P₄ := by dsimp only [P₄]; linarith
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hmul4 : ∀ {x y z w : ℝ}, 0 ≤ x → x ≤ P₁ → 0 ≤ y → y ≤ P₂ → 0 ≤ z → z ≤ P₃ →
      0 ≤ w → w ≤ P₄ → x * y * z * w ≤ K₀ := fun hx hx1 hy hy1 hz hz1 hw hw1 ↦
    mul_le_mul (mul_le_mul (mul_le_mul hx1 hy1 hy (by positivity)) hz1 hz (by positivity)) hw1
      hw (by positivity)
  have hdμK : |dμ| ≤ K₀ := hdμ.trans (by
    simpa using hmul4 hMμ1 (by dsimp [P₁]; linarith) zero_le_one hP₂ zero_le_one hP₃
      zero_le_one hP₄)
  have hAK : |A| ≤ K₀ := hA.trans (by
    simpa using hmul4 hMA (by dsimp [P₁]; linarith) zero_le_one hP₂ zero_le_one hP₃
      zero_le_one hP₄)
  have hK3 : Mq * Mμ ≤ K₀ := by
    simpa [mul_comm] using hmul4 hMμ (by dsimp [P₁]; linarith) hMq (by dsimp [P₂]; linarith)
      zero_le_one hP₃ zero_le_one hP₄
  have hK4 : Mq * Mμ1 ≤ K₀ := by
    simpa [mul_comm] using hmul4 hMμ1 (by dsimp [P₁]; linarith) hMq (by dsimp [P₂]; linarith)
      zero_le_one hP₃ zero_le_one hP₄
  have hK6 : Mq * MA ≤ K₀ := by
    simpa [mul_comm] using hmul4 hMA (by dsimp [P₁]; linarith) hMq (by dsimp [P₂]; linarith)
      zero_le_one hP₃ zero_le_one hP₄
  have hK7 : CB * Mf1 ≤ K₀ := by
    have h1 := hmul4 zero_le_one hP₁ zero_le_one hP₂ hMf1 (by dsimp [P₃]; linarith) hCB
      (by dsimp [P₄]; linarith)
    linarith
  have hK8 : Mq * CB * Mf0 ≤ K₀ := by
    have h1 := hmul4 zero_le_one hP₁ hMq (by dsimp [P₂]; linarith) hMf0 (by dsimp [P₃]; linarith)
      hCB (by dsimp [P₄]; linarith)
    linarith
  have hqμK : |q * μ| ≤ K₀ := by rw [abs_mul]; exact (mul_le_mul hq hμ (abs_nonneg _) hMq).trans hK3
  have hdqμK : |dq * μ| ≤ K₀ := by
    rw [abs_mul]; exact (mul_le_mul hdq hμ (abs_nonneg _) hMq).trans hK3
  have hqdμK : |q * dμ| ≤ K₀ := by
    rw [abs_mul]; exact (mul_le_mul hq hdμ (abs_nonneg _) hMq).trans hK4
  have hdqdμK : |dq * dμ| ≤ K₀ := by
    rw [abs_mul]; exact (mul_le_mul hdq hdμ (abs_nonneg _) hMq).trans hK4
  have hdq2μK : |dq2 * μ| ≤ K₀ := by
    rw [abs_mul]; exact (mul_le_mul hdq2 hμ (abs_nonneg _) hMq).trans hK3
  have hqAK : |q * A| ≤ K₀ := by
    rw [abs_mul]; exact (mul_le_mul hq hA (abs_nonneg _) hMq).trans hK6
  have hxy : ∀ a b : ℝ, |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := fun a b ↦ by
    rw [abs_mul]; linarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have habs_m : ∀ c a b : ℝ, |c| ≤ K₀ → |c * a * b| ≤ K₀ * (a ^ 2 + b ^ 2) / 2 := fun c a b hc ↦ by
    rw [mul_assoc, abs_mul]
    calc |c| * |a * b| ≤ K₀ * ((a ^ 2 + b ^ 2) / 2) := mul_le_mul hc (hxy a b) (abs_nonneg _) hK₀
      _ = K₀ * (a ^ 2 + b ^ 2) / 2 := by ring
  have ht_I0 : |(1 / 2) * dμ * f0 ^ 2 + q * μ * f0 * h| ≤ K₀ * (f0 ^ 2 + h ^ 2) := by
    have h1 : |(1 / 2) * dμ * f0 ^ 2| ≤ K₀ * f0 ^ 2 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
      calc (1 / 2) * |dμ| * f0 ^ 2 ≤ (1 / 2) * K₀ * f0 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdμK (by norm_num)) (sq_nonneg f0)
      _ = K₀ * f0 ^ 2 / 2 := by ring
    have h2 : |q * μ * f0 * h| ≤ K₀ * (f0 ^ 2 + h ^ 2) / 2 := by
      rw [show q * μ * f0 * h = (q * μ) * f0 * h by ring]; exact habs_m _ _ _ hqμK
    exact (abs_add_le _ _).trans (by linarith [mul_nonneg hK₀ (sq_nonneg h)])
  have ht_I1 : |-(1 / 2) * dμ * f1 ^ 2 + (dq * μ * h + q * dμ * h + q * μ * dh) * f1| ≤
      K₀ * (2 * f1 ^ 2 + 2 * h ^ 2 + dh ^ 2) := by
    have h1 : |-(1 / 2) * dμ * f1 ^ 2| ≤ K₀ * f1 ^ 2 / 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
      calc (1 / 2) * |dμ| * f1 ^ 2 ≤ (1 / 2) * K₀ * f1 ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdμK (by norm_num)) (sq_nonneg f1)
      _ = K₀ * f1 ^ 2 / 2 := by ring
    have h2 : |dq * μ * h * f1| ≤ K₀ * (h ^ 2 + f1 ^ 2) / 2 := by
      rw [show dq * μ * h * f1 = (dq * μ) * h * f1 by ring]; exact habs_m _ _ _ hdqμK
    have h3 : |q * dμ * h * f1| ≤ K₀ * (h ^ 2 + f1 ^ 2) / 2 := by
      rw [show q * dμ * h * f1 = (q * dμ) * h * f1 by ring]; exact habs_m _ _ _ hqdμK
    have h4 : |q * μ * dh * f1| ≤ K₀ * (dh ^ 2 + f1 ^ 2) / 2 := by
      rw [show q * μ * dh * f1 = (q * μ) * dh * f1 by ring]; exact habs_m _ _ _ hqμK
    have h12 := (abs_add_le (-(1 / 2) * dμ * f1 ^ 2) (dq * μ * h * f1)).trans (add_le_add h1 h2)
    have h34 := (abs_add_le (q * dμ * h * f1) (q * μ * dh * f1)).trans (add_le_add h3 h4)
    have h14 := (abs_add_le (-(1 / 2) * dμ * f1 ^ 2 + dq * μ * h * f1)
      (q * dμ * h * f1 + q * μ * dh * f1)).trans (add_le_add h12 h34)
    rw [show -(1 / 2) * dμ * f1 ^ 2 + (dq * μ * h + q * dμ * h + q * μ * dh) * f1 =
      (-(1 / 2) * dμ * f1 ^ 2 + dq * μ * h * f1) + (q * dμ * h * f1 + q * μ * dh * f1) by ring]
    linarith [mul_nonneg hK₀ (sq_nonneg f1), mul_nonneg hK₀ (sq_nonneg h),
      mul_nonneg hK₀ (sq_nonneg dh)]
  have ht_I2 := scalar_h2_I2_pointwise hK₀ hCB hMq hqμK hdqμK hqdμK hdqdμK
    hdq2μK hqAK hdμK hAK hK7 hK8 hq hf1 hB hg2 hh (f2 := f2) (dh := dh) (dh2 := dh2)
  have ha := (abs_add_le ((1 / 2) * dμ * f0 ^ 2 + q * μ * f0 * h +
      (-(1 / 2) * dμ * f1 ^ 2 + (dq * μ * h + q * dμ * h + q * μ * dh) * f1))
    (-(3 / 2) * dμ * f2 ^ 2 - (A + B) * f1 * f2 +
      (dq2 * μ * h + 2 * dq * dμ * h + 2 * dq * μ * dh + q * (A + B) * h +
        2 * q * dμ * dh + q * μ * dh2) * f2)).trans
    (add_le_add (abs_add_le ((1 / 2) * dμ * f0 ^ 2 + q * μ * f0 * h)
      (-(1 / 2) * dμ * f1 ^ 2 + (dq * μ * h + q * dμ * h + q * μ * dh) * f1)) le_rfl)
  have hk_f0 := mul_nonneg hK₀ (sq_nonneg f0); have hk_f1 := mul_nonneg hK₀ (sq_nonneg f1)
  have hk_f2 := mul_nonneg hK₀ (sq_nonneg f2); have hk_h := mul_nonneg hK₀ (sq_nonneg h)
  have hk_dh := mul_nonneg hK₀ (sq_nonneg dh); have hk_dh2 := mul_nonneg hK₀ (sq_nonneg dh2)
  have hk_g2 := mul_nonneg hK₀ (sq_nonneg g2)
  linarith

private lemma scalar_h2_h1_rhs_pointwise {Mμ Mμ1 Mq : ℝ} (hMq : 0 ≤ Mq)
    {μ dμ q dq f1 f2 h dh : ℝ} (hμ : |μ| ≤ Mμ) (hdμ : |dμ| ≤ Mμ1) (hq : |q| ≤ Mq)
    (hdq : |dq| ≤ Mq) :
    (-μ * f1 + q * μ * h) ^ 2 +
      (-μ * f2 - dμ * f1 + (dq * μ * h + q * dμ * h + q * μ * dh)) ^ 2 ≤
      (Mμ + Mμ1 + 1) ^ 2 * (Mq + 1) ^ 2 * 16 * (f1 ^ 2 + f2 ^ 2 + h ^ 2 + dh ^ 2) := by
  set L := (Mμ + Mμ1 + 1) * (Mq + 1)
  have hMμ : 0 ≤ Mμ := (abs_nonneg _).trans hμ
  have hMμ1 : 0 ≤ Mμ1 := (abs_nonneg _).trans hdμ
  have hL0 : 0 ≤ L := by positivity
  have h0_le : Mμ * Mq ≤ L ∧ Mμ1 * Mq ≤ L := by
    have ha := mul_nonneg hMμ hMq; have hb := mul_nonneg hMμ1 hMq
    dsimp only [L]; exact ⟨by linarith, by linarith⟩
  have h1 : |μ| ≤ L := hμ.trans (by
    have := mul_nonneg hMμ hMq; have := mul_nonneg hMμ1 hMq; dsimp only [L]; linarith)
  have h2 : |dμ| ≤ L := hdμ.trans (by
    have := mul_nonneg hMμ hMq; have := mul_nonneg hMμ1 hMq; dsimp only [L]; linarith)
  have h3 : |q * μ| ≤ L := by
    rw [abs_mul]; exact (mul_le_mul hq hμ (abs_nonneg _) hMq).trans (by linarith [h0_le.1])
  have h4 : |dq * μ| ≤ L := by
    rw [abs_mul]; exact (mul_le_mul hdq hμ (abs_nonneg _) hMq).trans (by linarith [h0_le.1])
  have h5 : |q * dμ| ≤ L := by
    rw [abs_mul]; exact (mul_le_mul hq hdμ (abs_nonneg _) hMq).trans (by linarith [h0_le.2])
  have hsq_le : ∀ x y : ℝ, |x| ≤ L → (x * y) ^ 2 ≤ L ^ 2 * y ^ 2 := fun x y hx ↦ by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2)
      (sq_nonneg _)
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have hl_f1 := mul_nonneg hL2 (sq_nonneg f1); have hl_f2 := mul_nonneg hL2 (sq_nonneg f2)
  have hl_h := mul_nonneg hL2 (sq_nonneg h); have hl_dh := mul_nonneg hL2 (sq_nonneg dh)
  have hR0 : (-μ * f1 + q * μ * h) ^ 2 ≤ 2 * L ^ 2 * (f1 ^ 2 + h ^ 2) := by
    have ha := hsq_le μ f1 h1; have hb := hsq_le (q * μ) h h3
    linarith [sq_nonneg (-μ * f1 - q * μ * h)]
  have hR1 : (-μ * f2 - dμ * f1 + (dq * μ * h + q * dμ * h + q * μ * dh)) ^ 2 ≤
      5 * L ^ 2 * (f2 ^ 2 + f1 ^ 2 + 2 * h ^ 2 + dh ^ 2) := by
    have ha := hsq_le μ f2 h1; have hb := hsq_le dμ f1 h2
    have hc := hsq_le (dq * μ) h h4; have hd := hsq_le (q * dμ) h h5
    have he := hsq_le (q * μ) dh h3
    set a1 := -μ * f2; set a2 := -dμ * f1; set a3 := dq * μ * h
    set a4 := q * dμ * h; set a5 := q * μ * dh
    have hsum5 : (a1 + a2 + (a3 + a4 + a5)) ^ 2 ≤
        5 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2) := by
      linarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 - a4),
        sq_nonneg (a1 - a5), sq_nonneg (a2 - a3), sq_nonneg (a2 - a4), sq_nonneg (a2 - a5),
        sq_nonneg (a3 - a4), sq_nonneg (a3 - a5), sq_nonneg (a4 - a5)]
    rw [show -μ * f2 - dμ * f1 + (dq * μ * h + q * dμ * h + q * μ * dh) =
      a1 + a2 + (a3 + a4 + a5) by dsimp only [a1, a2, a3, a4, a5]; ring]
    have ha' : a1 ^ 2 ≤ L ^ 2 * f2 ^ 2 := by dsimp only [a1]; linarith
    have hb' : a2 ^ 2 ≤ L ^ 2 * f1 ^ 2 := by dsimp only [a2]; linarith
    linarith
  rw [show (Mμ + Mμ1 + 1) ^ 2 * (Mq + 1) ^ 2 = L ^ 2 by dsimp only [L]; ring]
  linarith

private lemma scalar_h2_pairing_and_h1_bound {P c : ℝ} (hP : 0 < P)
    {μ q f h A B : ℝ → ℝ}
    (hμ_cd : ContDiff ℝ 2 μ) (hq_cd : ContDiff ℝ 2 q)
    (hf_cd : ContDiff ℝ 3 f) (hh_cd : ContDiff ℝ 2 h)
    (hμ_per : Function.Periodic μ P) (hq_per : Function.Periodic q P)
    (hf_per : Function.Periodic f P) (hh_per : Function.Periodic h P)
    (hμ2_split : ∀ t, iteratedDeriv 2 μ t = A t + B t)
    {Mμ Mμ1 MA Mq Mf0 Mf1 : ℝ} (hMμ : 0 ≤ Mμ) (hMμ1 : 0 ≤ Mμ1) (hMA : 0 ≤ MA)
    (hMq : 0 ≤ Mq) (hMf0 : 0 ≤ Mf0) (hMf1 : 0 ≤ Mf1)
    (hb_μ : ∀ t, |μ t| ≤ Mμ ∧ |deriv μ t| ≤ Mμ1 ∧ |A t| ≤ MA)
    (hb_q : ∀ t, |q t| ≤ Mq ∧ |deriv q t| ≤ Mq ∧ |iteratedDeriv 2 q t| ≤ Mq)
    (hb_f : ∀ t, |f t| ≤ Mf0 ∧ |deriv f t| ≤ Mf1)
    {CB : ℝ} (hCB : 0 ≤ CB) {g₂ : ℝ → ℝ} (hg₂_cont : Continuous g₂)
    (hg₂_nn : ∀ t, 0 ≤ g₂ t) (hb_B : ∀ t, |B t| ≤ CB * g₂ t)
    (hb_h : ∀ t, |h t| ≤ 2 * Mf0) :
    let R : ℝ → ℝ := fun t ↦ -μ t * deriv f t + q t * μ t * h t
    ContDiff ℝ 2 R ∧ Function.Periodic R P ∧
    |∫ t in c..c + P, (f t * R t + deriv f t * deriv R t +
        iteratedDeriv 2 f t * iteratedDeriv 2 R t)| ≤
      (Mμ + Mμ1 + MA + 1) * (Mq + 1) * (Mf0 + Mf1 + 1) * (CB + 1) * 16 *
        ∫ t in c..c + P, (f t ^ 2 + deriv f t ^ 2 + iteratedDeriv 2 f t ^ 2 +
          h t ^ 2 + deriv h t ^ 2 + iteratedDeriv 2 h t ^ 2 + g₂ t ^ 2) ∧
    ∫ t in c..c + P, (R t ^ 2 + deriv R t ^ 2) ≤
      (Mμ + Mμ1 + 1) ^ 2 * (Mq + 1) ^ 2 * 16 *
        ∫ t in c..c + P, (f t ^ 2 + deriv f t ^ 2 + iteratedDeriv 2 f t ^ 2 +
          h t ^ 2 + deriv h t ^ 2) := by
  dsimp only
  let R : ℝ → ℝ := fun t ↦ -μ t * deriv f t + q t * μ t * h t
  obtain ⟨hR_cd, hR_per, hdR1, hdR2⟩ :=
    scalar_h2_R_derivs hμ_cd hq_cd hf_cd hh_cd hμ_per hq_per hf_per hh_per
  have heq := scalar_h2_pairing_eq (c := c) hμ_cd hq_cd hf_cd hh_cd hμ_per hf_per (R := R)
    (fun _ ↦ rfl) hR_cd hdR1 hdR2
  have hci : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume c (c + P) :=
    fun hg ↦ hg.intervalIntegrable c (c + P)
  have hf0c := hf_cd.continuous; have hf1c := hf_cd.continuous_deriv (by norm_num)
  have hf2c := hf_cd.continuous_iteratedDeriv 2 (by norm_num)
  have hμ0c := hμ_cd.continuous; have hμ1c := hμ_cd.continuous_deriv one_le_two
  have hμ2c := hμ_cd.continuous_iteratedDeriv 2 le_rfl
  have hq0c := hq_cd.continuous; have hq1c := hq_cd.continuous_deriv one_le_two
  have hq2c := hq_cd.continuous_iteratedDeriv 2 le_rfl
  have hh0c := hh_cd.continuous; have hh1c := hh_cd.continuous_deriv one_le_two
  have hh2c := hh_cd.continuous_iteratedDeriv 2 le_rfl
  have hR0c := hR_cd.continuous; have hR1c := hR_cd.continuous_deriv one_le_two
  refine ⟨hR_cd, hR_per, ?_, ?_⟩
  · rw [heq]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (a := c) (b := c + P)
      (μ := volume) (f := fun t ↦ ((1 / 2) * deriv μ t * f t ^ 2 + q t * μ t * f t * h t) +
        (-(1 / 2) * deriv μ t * deriv f t ^ 2 +
          (deriv q t * μ t * h t + q t * deriv μ t * h t + q t * μ t * deriv h t) * deriv f t) +
        (-(3 / 2) * deriv μ t * iteratedDeriv 2 f t ^ 2 -
          iteratedDeriv 2 μ t * deriv f t * iteratedDeriv 2 f t +
          (iteratedDeriv 2 q t * μ t * h t + 2 * deriv q t * deriv μ t * h t +
            2 * deriv q t * μ t * deriv h t + q t * iteratedDeriv 2 μ t * h t +
            2 * q t * deriv μ t * deriv h t + q t * μ t * iteratedDeriv 2 h t) *
            iteratedDeriv 2 f t)) (le_add_of_nonneg_right hP.le)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    have hc1 : Continuous fun t ↦ ‖((1 / 2) * deriv μ t * f t ^ 2 + q t * μ t * f t * h t) +
        (-(1 / 2) * deriv μ t * deriv f t ^ 2 +
          (deriv q t * μ t * h t + q t * deriv μ t * h t + q t * μ t * deriv h t) * deriv f t) +
        (-(3 / 2) * deriv μ t * iteratedDeriv 2 f t ^ 2 -
          iteratedDeriv 2 μ t * deriv f t * iteratedDeriv 2 f t +
          (iteratedDeriv 2 q t * μ t * h t + 2 * deriv q t * deriv μ t * h t +
            2 * deriv q t * μ t * deriv h t + q t * iteratedDeriv 2 μ t * h t +
            2 * q t * deriv μ t * deriv h t + q t * μ t * iteratedDeriv 2 h t) *
            iteratedDeriv 2 f t)‖ := by fun_prop
    have hc2 : Continuous fun t ↦
        (Mμ + Mμ1 + MA + 1) * (Mq + 1) * (Mf0 + Mf1 + 1) * (CB + 1) * 16 *
          (f t ^ 2 + deriv f t ^ 2 + iteratedDeriv 2 f t ^ 2 +
            h t ^ 2 + deriv h t ^ 2 + iteratedDeriv 2 h t ^ 2 + g₂ t ^ 2) := by fun_prop
    refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right hP.le) (hci hc1) (hci hc2)
      fun t _ ↦ ?_
    rw [Real.norm_eq_abs, hμ2_split t]
    exact scalar_h2_I_pointwise_bound hMμ hMμ1 hMA hMq hMf0 hMf1 hCB (hb_μ t).1 (hb_μ t).2.1
      (hb_μ t).2.2 (hb_q t).1 (hb_q t).2.1 (hb_q t).2.2 (hb_f t).2 (hb_B t) (hg₂_nn t) (hb_h t)
  · rw [← intervalIntegral.integral_const_mul]
    have hc1 : Continuous fun t ↦ R t ^ 2 + deriv R t ^ 2 := by fun_prop
    have hc2 : Continuous fun t ↦ (Mμ + Mμ1 + 1) ^ 2 * (Mq + 1) ^ 2 * 16 *
        (f t ^ 2 + deriv f t ^ 2 + iteratedDeriv 2 f t ^ 2 + h t ^ 2 + deriv h t ^ 2) := by
      fun_prop
    refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right hP.le) (hci hc1) (hci hc2)
      fun t _ ↦ ?_
    rw [hdR1 t]
    have hpt := scalar_h2_h1_rhs_pointwise hMq (hb_μ t).1 (hb_μ t).2.1 (hb_q t).1 (hb_q t).2.1
      (f1 := deriv f t) (f2 := iteratedDeriv 2 f t) (h := h t) (dh := deriv h t)
    have hf0_nn : 0 ≤ (Mμ + Mμ1 + 1) ^ 2 * (Mq + 1) ^ 2 * 16 * f t ^ 2 := by positivity
    linarith

private lemma periodic_c1_slice_bound {P c δ : ℝ} (hP : 0 < P) (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f) (hfp : Function.Periodic f P)
    (hE : ∫ t in c..c + P, (f t ^ 2 + deriv f t ^ 2 + iteratedDeriv 2 f t ^ 2) ≤ δ ^ 2) :
    ∀ t : ℝ, |f t| ≤ sobolevIntervalConst P * δ ∧ |deriv f t| ≤ sobolevIntervalConst P * δ := by
  intro t
  have hK : 0 < sobolevIntervalConst P := sobolevIntervalConst_pos hP
  have hci : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume c (c + P) :=
    fun hg ↦ hg.intervalIntegrable c (c + P)
  let k : ℤ := Int.floor ((t - c) / P); let τ : ℝ := t - (k : ℝ) * P
  have hτ : τ ∈ Icc c (c + P) := ⟨by linarith [(le_div_iff₀ hP).mp (Int.floor_le ((t - c) / P))],
    by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one ((t - c) / P))]⟩
  have hft : f t = f τ := by
    rw [show t = τ + k • P by simp [τ, zsmul_eq_mul], hfp.zsmul k τ]
  have hdft : deriv f t = deriv f τ := by
    rw [show t = τ + k • P by simp [τ, zsmul_eq_mul], hfp.deriv.zsmul k τ]
  have hlt : c < c + P := lt_add_of_pos_right c hP
  have h0 := abs_le_sobolevIntervalConst_of_contDiffOn hlt (hf.of_le (by norm_num)).contDiffOn hτ
  have hf_d : ContDiff ℝ 2 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f from hf)).2.2
  have h1 := abs_le_sobolevIntervalConst_of_contDiffOn hlt (hf_d.of_le (by norm_num)).contDiffOn hτ
  rw [add_sub_cancel_left] at h0 h1
  have hf0c := hf.continuous; have hf1c := hf.continuous_deriv (by norm_num)
  have hf2c := hf.continuous_iteratedDeriv 2 (by norm_num)
  have hle0 : ∫ s in c..c + P, (f s ^ 2 + deriv f s ^ 2) ≤ δ ^ 2 :=
    (intervalIntegral.integral_mono_on hlt.le
      (hci (by fun_prop : Continuous fun s ↦ f s ^ 2 + deriv f s ^ 2))
      (hci (by fun_prop : Continuous fun s ↦
        f s ^ 2 + deriv f s ^ 2 + iteratedDeriv 2 f s ^ 2))
      fun s _ ↦ le_add_of_nonneg_right (sq_nonneg _)).trans hE
  have hle1 : ∫ s in c..c + P, (deriv f s ^ 2 + deriv (deriv f) s ^ 2) ≤ δ ^ 2 := by
    have h2d : Continuous fun s ↦ deriv (deriv f) s :=
      hf2c.congr fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (intervalIntegral.integral_mono_on hlt.le
      (hci (by fun_prop : Continuous fun s ↦ deriv f s ^ 2 + deriv (deriv f) s ^ 2))
      (hci (by fun_prop : Continuous fun s ↦
        f s ^ 2 + deriv f s ^ 2 + iteratedDeriv 2 f s ^ 2))
      fun s _ ↦ by
        rw [show deriv (deriv f) s = iteratedDeriv 2 f s by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
        linarith [sq_nonneg (f s)]).trans hE
  rw [hft, hdft]
  exact ⟨h0.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle0) hK.le).trans_eq
      (by rw [Real.sqrt_sq hδ.le])),
    h1.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle1) hK.le).trans_eq
      (by rw [Real.sqrt_sq hδ.le]))⟩

private lemma pertLambda_two_deriv_identities {a γ P ρBar uBar : ℝ}
    (hγ : 1 < γ) {α f₁ f₂ : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    (hf₁_cd : ContDiff ℝ 3 f₁) (hf₂_cd : ContDiff ℝ 3 f₂)
    (hf₁_per : Function.Periodic f₁ P) (hf₂_per : Function.Periodic f₂ P) :
    let l1 := pertLambda1 a γ ρBar uBar α f₁ f₂
    let l2 := pertLambda2 a γ ρBar uBar α f₁ f₂
    ContDiff ℝ 2 l1 ∧ ContDiff ℝ 2 l2 ∧ Function.Periodic l1 P ∧ Function.Periodic l2 P ∧
    (∀ t, deriv l1 t = deriv (bgVelocity uBar α) t +
      ((γ + 1) / 2) * deriv f₁ t - ((γ - 3) / 2) * deriv f₂ t) ∧
    (∀ t, deriv l2 t = deriv (bgVelocity uBar α) t +
      ((3 - γ) / 2) * deriv f₁ t + ((γ + 1) / 2) * deriv f₂ t) ∧
    (∀ t, iteratedDeriv 2 l1 t = iteratedDeriv 2 (bgVelocity uBar α) t +
      ((γ + 1) / 2) * iteratedDeriv 2 f₁ t - ((γ - 3) / 2) * iteratedDeriv 2 f₂ t) ∧
    (∀ t, iteratedDeriv 2 l2 t = iteratedDeriv 2 (bgVelocity uBar α) t +
      ((3 - γ) / 2) * iteratedDeriv 2 f₁ t + ((γ + 1) / 2) * iteratedDeriv 2 f₂ t) := by
  obtain ⟨hu_cd, -, -⟩ := contDiff_two_bgVelocity hα uBar
  let l1 := pertLambda1 a γ ρBar uBar α f₁ f₂
  let l2 := pertLambda2 a γ ρBar uBar α f₁ f₂
  have hl1_eq : l1 = fun t ↦ bgVelocity uBar α t - isenSoundSpeed a γ ρBar +
      ((γ + 1) / 2) * f₁ t - ((γ - 3) / 2) * f₂ t := funext (pertLambda1_eq hγ.ne' α f₁ f₂)
  have hl2_eq : l2 = fun t ↦ bgVelocity uBar α t + isenSoundSpeed a γ ρBar +
      ((3 - γ) / 2) * f₁ t + ((γ + 1) / 2) * f₂ t := funext (pertLambda2_eq hγ.ne' α f₁ f₂)
  have hl1_cd : ContDiff ℝ 2 l1 := by
    rw [hl1_eq]; exact ((hu_cd.sub contDiff_const).add
      (contDiff_const.mul (hf₁_cd.of_le (by norm_num)))).sub
      (contDiff_const.mul (hf₂_cd.of_le (by norm_num)))
  have hl2_cd : ContDiff ℝ 2 l2 := by
    rw [hl2_eq]; exact ((hu_cd.add contDiff_const).add
      (contDiff_const.mul (hf₁_cd.of_le (by norm_num)))).add
      (contDiff_const.mul (hf₂_cd.of_le (by norm_num)))
  have hdl1 : ∀ t, deriv l1 t = deriv (bgVelocity uBar α) t +
      ((γ + 1) / 2) * deriv f₁ t - ((γ - 3) / 2) * deriv f₂ t := fun t ↦ by
    rw [hl1_eq]
    have d1 := ((hu_cd.differentiable (by norm_num) t).hasDerivAt.sub_const
      (isenSoundSpeed a γ ρBar)).add
      ((hf₁_cd.differentiable (by norm_num) t).hasDerivAt.const_mul ((γ + 1) / 2))
    have d2 := d1.sub ((hf₂_cd.differentiable (by norm_num) t).hasDerivAt.const_mul ((γ - 3) / 2))
    change HasDerivAt (fun s ↦ bgVelocity uBar α s - isenSoundSpeed a γ ρBar +
      ((γ + 1) / 2) * f₁ s - ((γ - 3) / 2) * f₂ s) _ t at d2
    exact d2.deriv
  have hdl2 : ∀ t, deriv l2 t = deriv (bgVelocity uBar α) t +
      ((3 - γ) / 2) * deriv f₁ t + ((γ + 1) / 2) * deriv f₂ t := fun t ↦ by
    rw [hl2_eq]
    have d1 := ((hu_cd.differentiable (by norm_num) t).hasDerivAt.add_const
      (isenSoundSpeed a γ ρBar)).add
      ((hf₁_cd.differentiable (by norm_num) t).hasDerivAt.const_mul ((3 - γ) / 2))
    have d2 := d1.add ((hf₂_cd.differentiable (by norm_num) t).hasDerivAt.const_mul ((γ + 1) / 2))
    change HasDerivAt (fun s ↦ bgVelocity uBar α s + isenSoundSpeed a γ ρBar +
      ((3 - γ) / 2) * f₁ s + ((γ + 1) / 2) * f₂ s) _ t at d2
    exact d2.deriv
  have h2eq : ∀ (g : ℝ → ℝ) (t : ℝ), iteratedDeriv 2 g t = deriv (deriv g) t := fun g t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  refine ⟨hl1_cd, hl2_cd,
    fun t ↦ by
      simp only [pertLambda1_eq hγ.ne' α f₁ f₂, bgVelocity_periodic hα uBar t,
        hf₁_per t, hf₂_per t],
    fun t ↦ by
      simp only [pertLambda2_eq hγ.ne' α f₁ f₂, bgVelocity_periodic hα uBar t,
        hf₁_per t, hf₂_per t],
    hdl1, hdl2, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv l1 = fun s ↦ deriv (bgVelocity uBar α) s +
        ((γ + 1) / 2) * deriv f₁ s - ((γ - 3) / 2) * deriv f₂ s from funext hdl1]
    have d0 := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) (bgVelocity uBar α) from
      hu_cd)).2.2.differentiable one_ne_zero t).hasDerivAt
    have d1 := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f₁ from
      hf₁_cd)).2.2.differentiable (by norm_num) t).hasDerivAt
    have d2 := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f₂ from
      hf₂_cd)).2.2.differentiable (by norm_num) t).hasDerivAt
    have hd := (d0.add (d1.const_mul ((γ + 1) / 2))).sub (d2.const_mul ((γ - 3) / 2))
    change HasDerivAt (fun s ↦ deriv (bgVelocity uBar α) s +
      ((γ + 1) / 2) * deriv f₁ s - ((γ - 3) / 2) * deriv f₂ s) _ t at hd
    rw [hd.deriv]; simp only [h2eq]
  · rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv l2 = fun s ↦ deriv (bgVelocity uBar α) s +
        ((3 - γ) / 2) * deriv f₁ s + ((γ + 1) / 2) * deriv f₂ s from funext hdl2]
    have d0 := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) (bgVelocity uBar α) from
      hu_cd)).2.2.differentiable one_ne_zero t).hasDerivAt
    have d1 := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f₁ from
      hf₁_cd)).2.2.differentiable (by norm_num) t).hasDerivAt
    have d2 := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f₂ from
      hf₂_cd)).2.2.differentiable (by norm_num) t).hasDerivAt
    have hd := (d0.add (d1.const_mul ((3 - γ) / 2))).add (d2.const_mul ((γ + 1) / 2))
    change HasDerivAt (fun s ↦ deriv (bgVelocity uBar α) s +
      ((3 - γ) / 2) * deriv f₁ s + ((γ + 1) / 2) * deriv f₂ s) _ t at hd
    rw [hd.deriv]; simp only [h2eq]

private lemma abs_gamma_lin_sub_le {γ x y M : ℝ} (hγ : -1 ≤ γ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |((γ + 1) / 2) * x - ((γ - 3) / 2) * y| ≤ ((γ + 1 + |γ - 3|) / 2) * M := by
  have h1 : 0 ≤ (γ + 1) / 2 := by linarith
  have h2 : 0 ≤ |γ - 3| / 2 := by positivity
  have htr : |((γ + 1) / 2) * x - ((γ - 3) / 2) * y| ≤
      ((γ + 1) / 2) * |x| + (|γ - 3| / 2) * |y| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_nonneg (by linarith : 0 ≤ γ + 1)]
  calc |((γ + 1) / 2) * x - ((γ - 3) / 2) * y|
      ≤ ((γ + 1) / 2) * |x| + (|γ - 3| / 2) * |y| := htr
    _ ≤ ((γ + 1) / 2) * M + (|γ - 3| / 2) * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx h1) (mul_le_mul_of_nonneg_left hy h2)
    _ = ((γ + 1 + |γ - 3|) / 2) * M := by ring

private lemma abs_gamma_lin_add_le {γ x y M : ℝ} (hγ : -1 ≤ γ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |((3 - γ) / 2) * x + ((γ + 1) / 2) * y| ≤ ((γ + 1 + |γ - 3|) / 2) * M := by
  have h1 : 0 ≤ |γ - 3| / 2 := by positivity
  have h2 : 0 ≤ (γ + 1) / 2 := by linarith
  have htr : |((3 - γ) / 2) * x + ((γ + 1) / 2) * y| ≤
      (|γ - 3| / 2) * |x| + ((γ + 1) / 2) * |y| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_nonneg (by linarith : 0 ≤ γ + 1),
      abs_sub_comm]
  calc |((3 - γ) / 2) * x + ((γ + 1) / 2) * y|
      ≤ (|γ - 3| / 2) * |x| + ((γ + 1) / 2) * |y| := htr
    _ ≤ (|γ - 3| / 2) * M + ((γ + 1) / 2) * M :=
        add_le_add (mul_le_mul_of_nonneg_left hx h1) (mul_le_mul_of_nonneg_left hy h2)
    _ = ((γ + 1 + |γ - 3|) / 2) * M := by ring

private lemma sum_squares_le_twelve (a1 b1 c1 a2 b2 c2 : ℝ) :
    (a1 ^ 2 + b1 ^ 2 + c1 ^ 2 +
      (a1 + a2) ^ 2 + (b1 + b2) ^ 2 + (c1 + c2) ^ 2 + (|c1| + |c2|) ^ 2) +
    (a2 ^ 2 + b2 ^ 2 + c2 ^ 2 +
      (a1 + a2) ^ 2 + (b1 + b2) ^ 2 + (c1 + c2) ^ 2 + (|c1| + |c2|) ^ 2) ≤
      12 * (a1 ^ 2 + b1 ^ 2 + c1 ^ 2 + a2 ^ 2 + b2 ^ 2 + c2 ^ 2) := by
  have ha : (a1 + a2) ^ 2 ≤ 2 * (a1 ^ 2 + a2 ^ 2) := by linarith [sq_nonneg (a1 - a2)]
  have hb : (b1 + b2) ^ 2 ≤ 2 * (b1 ^ 2 + b2 ^ 2) := by linarith [sq_nonneg (b1 - b2)]
  have hc : (c1 + c2) ^ 2 ≤ 2 * (c1 ^ 2 + c2 ^ 2) := by linarith [sq_nonneg (c1 - c2)]
  have hca : (|c1| + |c2|) ^ 2 ≤ 2 * (c1 ^ 2 + c2 ^ 2) := by
    have := sq_nonneg (|c1| - |c2|)
    rw [← sq_abs c1, ← sq_abs c2]
    linarith
  linarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg b1, sq_nonneg b2, sq_nonneg c1, sq_nonneg c2]

private lemma sum_squares_le_six (a1 b1 c1 a2 b2 c2 : ℝ) :
    (a1 ^ 2 + b1 ^ 2 + c1 ^ 2 + (a1 + a2) ^ 2 + (b1 + b2) ^ 2) +
    (a2 ^ 2 + b2 ^ 2 + c2 ^ 2 + (a1 + a2) ^ 2 + (b1 + b2) ^ 2) ≤
      6 * (a1 ^ 2 + b1 ^ 2 + c1 ^ 2 + a2 ^ 2 + b2 ^ 2 + c2 ^ 2) := by
  have ha : (a1 + a2) ^ 2 ≤ 2 * (a1 ^ 2 + a2 ^ 2) := by linarith [sq_nonneg (a1 - a2)]
  have hb : (b1 + b2) ^ 2 ≤ 2 * (b1 ^ 2 + b2 ^ 2) := by linarith [sq_nonneg (b1 - b2)]
  linarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg b1, sq_nonneg b2, sq_nonneg c1, sq_nonneg c2]

/-- **Unified periodic $H^2$ energy pairing bound and uniform $H^1$ RHS bound**: for any $C^3$
$P$-periodic pair `(f₁, f₂)` satisfying `∫_c^{c+P} (f₁^2 + f₁'^2 + f₁''^2 + f₂^2 + f₂'^2 + f₂''^2)
≤ δ^2` (with `δ` small enough for uniform supersonic lower bounds), the perturbation RHS `(R₁, R₂)`
is $C^2$ and $P$-periodic, satisfies the two-sided $H^2$ pairing bound
`|P(f₁, f₂)| ≤ (C / 2) E(f₁, f₂)`
and the uniform $H^1$ energy bound `‖R‖_{H^1}^2 ≤ C_rhs E(f₁, f₂)` with constants independent of
`c`, `f₁`, and `f₂`. -/
theorem exists_periodicH2_rhs_pairing_le {a γ P ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hP : 0 < P) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ δ > 0, ∃ C > 0, ∃ C_rhs > 0, ∀ (c : ℝ) (f₁ f₂ : ℝ → ℝ),
      ContDiff ℝ 3 f₁ → ContDiff ℝ 3 f₂ →
      Function.Periodic f₁ P → Function.Periodic f₂ P →
      (∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
        f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2)) ≤ δ ^ 2 →
      let R₁ := pertRhs1 a γ ρBar uBar α f₁ f₂
      let R₂ := pertRhs2 a γ ρBar uBar α f₁ f₂
      (∀ t, (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
        (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t) ∧
      ContDiff ℝ 2 R₁ ∧ ContDiff ℝ 2 R₂ ∧
      Function.Periodic R₁ P ∧ Function.Periodic R₂ P ∧
      |∫ t in c..c + P, (f₁ t * R₁ t + deriv f₁ t * deriv R₁ t +
          iteratedDeriv 2 f₁ t * iteratedDeriv 2 R₁ t +
          f₂ t * R₂ t + deriv f₂ t * deriv R₂ t +
          iteratedDeriv 2 f₂ t * iteratedDeriv 2 R₂ t)| ≤
        (C / 2) * ∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
          f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) ∧
      (∫ t in c..c + P, (R₁ t ^ 2 + deriv R₁ t ^ 2 + R₂ t ^ 2 + deriv R₂ t ^ 2)) ≤
        C_rhs * ∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
          f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) := by
  let K := sobolevIntervalConst P; have hK : 0 < K := sobolevIntervalConst_pos hP
  let lamMin := (uBar - isenSoundSpeed a γ ρBar) / 2
  have hlamMin : 0 < lamMin := half_pos (sub_pos.mpr hsnc)
  have hc_pos : 0 < isenSoundSpeed a γ ρBar := isenSoundSpeed_pos ha (by linarith) hρBar
  let δ := lamMin / ((γ + 1 + |γ - 3|) * K); have hδ : 0 < δ := div_pos hlamMin (by positivity)
  obtain ⟨Mα, hMα_nn, hMα⟩ := exists_uniform_bound_of_isAdmissibleForcing hP hα
  let Mu : ℝ := Real.exp Mα * uBar
  let cγ : ℝ := (γ + 1 + |γ - 3|) / 2; have hcγ : 0 < cγ := by dsimp only [cγ]; positivity
  let Mf : ℝ := K * δ; have hMf : 0 ≤ Mf := by positivity
  let Mμ : ℝ := 1 / lamMin; let Mlam1 : ℝ := Mα * Mu + cγ * Mf
  let Mμ1 : ℝ := Mlam1 / lamMin ^ 2
  let MA : ℝ := 2 * Mlam1 ^ 2 / lamMin ^ 3 + (Mα + Mα ^ 2) * Mu / lamMin ^ 2
  let CB : ℝ := cγ / lamMin ^ 2; let Mq : ℝ := Mα / 2
  let Kpair : ℝ := (Mμ + Mμ1 + MA + 1) * (Mq + 1) * (Mf + Mf + 1) * (CB + 1) * 16
  let C : ℝ := 2 * (12 * Kpair)
  let C_rhs : ℝ := 6 * ((Mμ + Mμ1 + 1) ^ 2 * (Mq + 1) ^ 2 * 16)
  refine ⟨δ, hδ, C, by positivity, C_rhs, by positivity,
    fun c f₁ f₂ hf₁_cd hf₂_cd hf₁_per hf₂_per hEn ↦ ?_⟩
  have hci : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume c (c + P) :=
    fun hg ↦ hg.intervalIntegrable c (c + P)
  have hf1_0c := hf₁_cd.continuous; have hf1_1c := hf₁_cd.continuous_deriv (by norm_num)
  have hf1_2c := hf₁_cd.continuous_iteratedDeriv 2 (by norm_num)
  have hf2_0c := hf₂_cd.continuous; have hf2_1c := hf₂_cd.continuous_deriv (by norm_num)
  have hf2_2c := hf₂_cd.continuous_iteratedDeriv 2 (by norm_num)
  have hf_sum_c : Continuous fun t ↦
      f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
        f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2 := by fun_prop
  have hf1_bd := periodic_c1_slice_bound hP hδ hf₁_cd hf₁_per <|
    (intervalIntegral.integral_mono_on (le_add_of_nonneg_right hP.le)
      (hci (by fun_prop)) (hci hf_sum_c) fun t _ ↦ by
        linarith [sq_nonneg (f₂ t), sq_nonneg (deriv f₂ t),
          sq_nonneg (iteratedDeriv 2 f₂ t)]).trans hEn
  have hf2_bd := periodic_c1_slice_bound hP hδ hf₂_cd hf₂_per <|
    (intervalIntegral.integral_mono_on (le_add_of_nonneg_right hP.le)
      (hci (by fun_prop)) (hci hf_sum_c) fun t _ ↦ by
        linarith [sq_nonneg (f₁ t), sq_nonneg (deriv f₁ t),
          sq_nonneg (iteratedDeriv 2 f₁ t)]).trans hEn
  have hr_eq : (γ + 1 + |γ - 3|) * Mf ≤ (uBar - isenSoundSpeed a γ ρBar) / 2 := by
    dsimp only [Mf, δ, lamMin]
    field_simp [hK.ne', (show (0 : ℝ) < γ + 1 + |γ - 3| by positivity).ne']; exact le_rfl
  have hsup : ∀ t, (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
      (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t :=
    fun t ↦ pertLambda_ge_of_abs_le ha hγ hP hρBar huBar hα hr_eq (hf1_bd t).1 (hf2_bd t).1
  obtain ⟨_, hdu, hd2u⟩ := contDiff_two_bgVelocity hα uBar
  have hu_bd : ∀ t, |bgVelocity uBar α t| ≤ Mu := fun t ↦ by
    rw [bgVelocity_def, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos huBar]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hMα t).2.2.2) huBar.le
  obtain ⟨hl1_cd, hl2_cd, hl1_per, hl2_per, hdl1, hdl2, hd2l1, hd2l2⟩ :=
    pertLambda_two_deriv_identities hγ hα hf₁_cd hf₂_cd hf₁_per hf₂_per
  let l1 := pertLambda1 a γ ρBar uBar α f₁ f₂; let l2 := pertLambda2 a γ ρBar uBar α f₁ f₂
  have hl1_pos : ∀ t, lamMin ≤ l1 t := fun t ↦ (hsup t).1
  have hl2_pos : ∀ t, lamMin ≤ l2 t := fun t ↦ by
    have := (hsup t).2; dsimp only [lamMin]; linarith
  obtain ⟨hμ1_cd, hdμ1, hd2μ1⟩ :=
    deriv_inv_comp_two hl1_cd fun t ↦ (hlamMin.trans_le (hl1_pos t)).ne'
  obtain ⟨hμ2_cd, hdμ2, hd2μ2⟩ :=
    deriv_inv_comp_two hl2_cd fun t ↦ (hlamMin.trans_le (hl2_pos t)).ne'
  have hdl_bd : ∀ t, |deriv l1 t| ≤ Mlam1 ∧ |deriv l2 t| ≤ Mlam1 := fun t ↦ by
    have hdu_b : |deriv (bgVelocity uBar α) t| ≤ Mα * Mu := by
      rw [hdu, abs_mul]; exact mul_le_mul (hMα t).1 (hu_bd t) (abs_nonneg _) hMα_nn
    have h1 := abs_gamma_lin_sub_le (by linarith : -1 ≤ γ) (hf1_bd t).2 (hf2_bd t).2
    have h2 := abs_gamma_lin_add_le (by linarith : -1 ≤ γ) (hf1_bd t).2 (hf2_bd t).2
    exact ⟨by rw [hdl1 t, add_sub_assoc]; exact (abs_add_le _ _).trans (add_le_add hdu_b h1),
      by rw [hdl2 t, add_assoc]; exact (abs_add_le _ _).trans (add_le_add hdu_b h2)⟩
  have hd2u_bd : ∀ t, |iteratedDeriv 2 (bgVelocity uBar α) t| ≤ (Mα + Mα ^ 2) * Mu := fun t ↦ by
    rw [hd2u, abs_mul]
    have h1 : |deriv α t + α t ^ 2| ≤ Mα + Mα ^ 2 := by
      refine (abs_add_le _ _).trans (add_le_add (hMα t).2.1 ?_)
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMα t).1 2
    exact mul_le_mul h1 (hu_bd t) (abs_nonneg _) (by positivity)
  have hμ_bd : ∀ {l : ℝ → ℝ} {t : ℝ}, lamMin ≤ l t → |deriv l t| ≤ Mlam1 →
      |1 / l t| ≤ Mμ ∧ |-(deriv l t / l t ^ 2)| ≤ Mμ1 ∧
      |2 * deriv l t ^ 2 / l t ^ 3 - iteratedDeriv 2 (bgVelocity uBar α) t / l t ^ 2| ≤ MA :=
    fun {l t} hl hdl ↦ by
      have hlp := hlamMin.trans_le hl
      refine ⟨by rw [abs_of_pos (one_div_pos.mpr hlp)]; exact one_div_le_one_div_of_le hlamMin hl,
        by rw [abs_neg, abs_div, abs_pow, abs_of_pos hlp]
           exact div_le_div₀ (by positivity) hdl (by positivity) (pow_le_pow_left₀ hlamMin.le hl 2),
        (abs_sub _ _).trans (add_le_add (by
          rw [abs_div, abs_mul, abs_two, abs_pow (deriv l t) 2, abs_pow (l t) 3, abs_of_pos hlp]
          have hsq : |deriv l t| ^ 2 ≤ Mlam1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdl 2
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq zero_le_two)
            (by positivity) (pow_le_pow_left₀ hlamMin.le hl 3)) (by
          rw [abs_div, abs_pow, abs_of_pos hlp]
          exact div_le_div₀ (by positivity) (hd2u_bd t) (by positivity)
            (pow_le_pow_left₀ hlamMin.le hl 2)))⟩
  let g₂ : ℝ → ℝ := fun t ↦ |iteratedDeriv 2 f₁ t| + |iteratedDeriv 2 f₂ t|
  have hg₂c : Continuous g₂ := hf1_2c.abs.add hf2_2c.abs
  let q : ℝ → ℝ := fun t ↦ α t / 2
  have hq_cd : ContDiff ℝ 2 q := hα.contDiff.div_const 2
  have hq_per : Function.Periodic q P := fun t ↦ by simp [q, hα.periodic t]
  have hq_bd : ∀ t, |q t| ≤ Mq ∧ |deriv q t| ≤ Mq ∧ |iteratedDeriv 2 q t| ≤ Mq := fun t ↦ by
    have hdq : deriv q = fun s ↦ deriv α s / 2 := funext fun s ↦
      ((hα.contDiff.differentiable (by norm_num) s).hasDerivAt.div_const 2).deriv
    have hd2q : iteratedDeriv 2 q t = iteratedDeriv 2 α t / 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdq, iteratedDeriv_succ, iteratedDeriv_one]
      exact ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) α from
        hα.contDiff)).2.2.differentiable one_ne_zero t).hasDerivAt.div_const 2 |>.deriv
    exact ⟨by rw [show q t = α t / 2 from rfl, abs_div, abs_two]
              exact div_le_div_of_nonneg_right (hMα t).1 zero_le_two,
      by rw [hdq, abs_div, abs_two]; exact div_le_div_of_nonneg_right (hMα t).2.1 zero_le_two,
      by rw [hd2q, iteratedDeriv_succ, iteratedDeriv_one, abs_div, abs_two]
         exact div_le_div_of_nonneg_right (hMα t).2.2.1 zero_le_two⟩
  let h : ℝ → ℝ := fun t ↦ f₁ t + f₂ t
  have hh_cd : ContDiff ℝ 2 h := (hf₁_cd.of_le (by norm_num)).add (hf₂_cd.of_le (by norm_num))
  have hh_per : Function.Periodic h P := fun t ↦ by simp [h, hf₁_per t, hf₂_per t]
  have hsc1 := scalar_h2_pairing_and_h1_bound (c := c) hP hμ1_cd hq_cd hf₁_cd hh_cd
    (fun t ↦ by simp [hl1_per t]) hq_per hf₁_per hh_per
    (A := fun t ↦ 2 * deriv l1 t ^ 2 / l1 t ^ 3 - iteratedDeriv 2 (bgVelocity uBar α) t / l1 t ^ 2)
    (B := fun t ↦ -((((γ + 1) / 2) * iteratedDeriv 2 f₁ t -
      ((γ - 3) / 2) * iteratedDeriv 2 f₂ t) / l1 t ^ 2))
    (fun t ↦ by rw [hd2μ1 t, hd2l1 t]; ring)
    (Mμ := Mμ) (Mμ1 := Mμ1) (MA := MA) (Mq := Mq) (Mf0 := Mf) (Mf1 := Mf)
    (by positivity) (by positivity) (by positivity) (by positivity) hMf hMf
    (fun t ↦ by
      have hb := hμ_bd (hl1_pos t) (hdl_bd t).1
      exact ⟨hb.1, by rw [hdμ1 t]; exact hb.2.1, hb.2.2⟩)
    hq_bd hf1_bd (CB := CB) (by positivity) hg₂c
    (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun t ↦ by
      have hl := hl1_pos t; have hlp := hlamMin.trans_le hl
      rw [abs_neg, abs_div, abs_pow, abs_of_pos hlp]
      have hnum := abs_gamma_lin_sub_le (by linarith : -1 ≤ γ)
        (le_add_of_nonneg_right (abs_nonneg (iteratedDeriv 2 f₂ t)))
        (le_add_of_nonneg_left (abs_nonneg (iteratedDeriv 2 f₁ t)))
      exact (div_le_div₀ (by positivity) hnum (by positivity)
        (pow_le_pow_left₀ hlamMin.le hl 2)).trans_eq (by dsimp only [cγ, g₂, CB]; ring))
    (fun t ↦ (abs_add_le _ _).trans <|
      (add_le_add (hf1_bd t).1 (hf2_bd t).1).trans_eq (two_mul Mf).symm)
  have hsc2 := scalar_h2_pairing_and_h1_bound (c := c) hP hμ2_cd hq_cd hf₂_cd hh_cd
    (fun t ↦ by simp [hl2_per t]) hq_per hf₂_per hh_per
    (A := fun t ↦ 2 * deriv l2 t ^ 2 / l2 t ^ 3 - iteratedDeriv 2 (bgVelocity uBar α) t / l2 t ^ 2)
    (B := fun t ↦ -((((3 - γ) / 2) * iteratedDeriv 2 f₁ t +
      ((γ + 1) / 2) * iteratedDeriv 2 f₂ t) / l2 t ^ 2))
    (fun t ↦ by rw [hd2μ2 t, hd2l2 t]; ring)
    (Mμ := Mμ) (Mμ1 := Mμ1) (MA := MA) (Mq := Mq) (Mf0 := Mf) (Mf1 := Mf)
    (by positivity) (by positivity) (by positivity) (by positivity) hMf hMf
    (fun t ↦ by
      have hb := hμ_bd (hl2_pos t) (hdl_bd t).2
      exact ⟨hb.1, by rw [hdμ2 t]; exact hb.2.1, hb.2.2⟩)
    hq_bd hf2_bd (CB := CB) (by positivity) hg₂c
    (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun t ↦ by
      have hl := hl2_pos t; have hlp := hlamMin.trans_le hl
      rw [abs_neg, abs_div, abs_pow, abs_of_pos hlp]
      have hnum := abs_gamma_lin_add_le (by linarith : -1 ≤ γ)
        (le_add_of_nonneg_right (abs_nonneg (iteratedDeriv 2 f₂ t)))
        (le_add_of_nonneg_left (abs_nonneg (iteratedDeriv 2 f₁ t)))
      exact (div_le_div₀ (by positivity) hnum (by positivity)
        (pow_le_pow_left₀ hlamMin.le hl 2)).trans_eq (by dsimp only [cγ, g₂, CB]; ring))
    (fun t ↦ (abs_add_le _ _).trans <|
      (add_le_add (hf1_bd t).1 (hf2_bd t).1).trans_eq (two_mul Mf).symm)
  have hR1_eq : pertRhs1 a γ ρBar uBar α f₁ f₂ =
      fun t ↦ -(1 / l1 t) * deriv f₁ t + q t * (1 / l1 t) * h t :=
    funext fun t ↦ by rw [pertRhs1_def]
  have hR2_eq : pertRhs2 a γ ρBar uBar α f₁ f₂ =
      fun t ↦ -(1 / l2 t) * deriv f₂ t + q t * (1 / l2 t) * h t :=
    funext fun t ↦ by rw [pertRhs2_def]
  have hdh : ∀ t, deriv h t = deriv f₁ t + deriv f₂ t := fun t ↦
    ((hf₁_cd.differentiable (by norm_num) t).hasDerivAt.add
      (hf₂_cd.differentiable (by norm_num) t).hasDerivAt).deriv
  have hd2h : ∀ t, iteratedDeriv 2 h t = iteratedDeriv 2 f₁ t + iteratedDeriv 2 f₂ t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv h = fun s ↦ deriv f₁ s + deriv f₂ s from
      funext hdh]
    have d1 := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f₁ from
      hf₁_cd)).2.2.differentiable (by norm_num) t).hasDerivAt
    have d2 := ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((2 : ℕ) + 1) f₂ from
      hf₂_cd)).2.2.differentiable (by norm_num) t).hasDerivAt
    have d12 := d1.add d2
    change HasDerivAt (fun s ↦ deriv f₁ s + deriv f₂ s) _ t at d12
    rw [d12.deriv, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hR1_cd : ContDiff ℝ 2 (pertRhs1 a γ ρBar uBar α f₁ f₂) := by rw [hR1_eq]; exact hsc1.1
  have hR2_cd : ContDiff ℝ 2 (pertRhs2 a γ ρBar uBar α f₁ f₂) := by rw [hR2_eq]; exact hsc2.1
  have hR1_0c := hR1_cd.continuous; have hR1_1c := hR1_cd.continuous_deriv one_le_two
  have hR1_2c := hR1_cd.continuous_iteratedDeriv 2 le_rfl
  have hR2_0c := hR2_cd.continuous; have hR2_1c := hR2_cd.continuous_deriv one_le_two
  have hR2_2c := hR2_cd.continuous_iteratedDeriv 2 le_rfl
  have hh_0c := hh_cd.continuous; have hh_1c := hh_cd.continuous_deriv one_le_two
  have hh_2c := hh_cd.continuous_iteratedDeriv 2 le_rfl
  refine ⟨hsup, hR1_cd, hR2_cd, by rw [hR1_eq]; exact hsc1.2.1, by rw [hR2_eq]; exact hsc2.2.1,
    ?_, ?_⟩
  · have hcP1 : Continuous fun t ↦
        f₁ t * pertRhs1 a γ ρBar uBar α f₁ f₂ t +
        deriv f₁ t * deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
        iteratedDeriv 2 f₁ t * iteratedDeriv 2 (pertRhs1 a γ ρBar uBar α f₁ f₂) t := by fun_prop
    have hcP2 : Continuous fun t ↦
        f₂ t * pertRhs2 a γ ρBar uBar α f₁ f₂ t +
        deriv f₂ t * deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t +
        iteratedDeriv 2 f₂ t * iteratedDeriv 2 (pertRhs2 a γ ρBar uBar α f₁ f₂) t := by fun_prop
    have hsp : ∫ t in c..c + P, (f₁ t * pertRhs1 a γ ρBar uBar α f₁ f₂ t +
        deriv f₁ t * deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
        iteratedDeriv 2 f₁ t * iteratedDeriv 2 (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
        f₂ t * pertRhs2 a γ ρBar uBar α f₁ f₂ t +
        deriv f₂ t * deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t +
        iteratedDeriv 2 f₂ t * iteratedDeriv 2 (pertRhs2 a γ ρBar uBar α f₁ f₂) t) =
        (∫ t in c..c + P, (f₁ t * pertRhs1 a γ ρBar uBar α f₁ f₂ t +
          deriv f₁ t * deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
          iteratedDeriv 2 f₁ t * iteratedDeriv 2 (pertRhs1 a γ ρBar uBar α f₁ f₂) t)) +
        (∫ t in c..c + P, (f₂ t * pertRhs2 a γ ρBar uBar α f₁ f₂ t +
          deriv f₂ t * deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t +
          iteratedDeriv 2 f₂ t * iteratedDeriv 2 (pertRhs2 a γ ρBar uBar α f₁ f₂) t)) := by
      rw [← intervalIntegral.integral_add (hci hcP1) (hci hcP2)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsp]
    have h1 := hsc1.2.2.1; have h2 := hsc2.2.2.1
    rw [← hR1_eq] at h1; rw [← hR2_eq] at h2
    have hsum_le :
        (∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
          h t ^ 2 + deriv h t ^ 2 + iteratedDeriv 2 h t ^ 2 + g₂ t ^ 2)) +
        (∫ t in c..c + P, (f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2 +
          h t ^ 2 + deriv h t ^ 2 + iteratedDeriv 2 h t ^ 2 + g₂ t ^ 2)) ≤
        12 * ∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
          f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) := by
      have hcA : Continuous fun t ↦ f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
          h t ^ 2 + deriv h t ^ 2 + iteratedDeriv 2 h t ^ 2 + g₂ t ^ 2 := by fun_prop
      have hcB : Continuous fun t ↦ f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2 +
          h t ^ 2 + deriv h t ^ 2 + iteratedDeriv 2 h t ^ 2 + g₂ t ^ 2 := by fun_prop
      have hcAB : Continuous fun t ↦
          (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
            h t ^ 2 + deriv h t ^ 2 + iteratedDeriv 2 h t ^ 2 + g₂ t ^ 2) +
          (f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2 +
            h t ^ 2 + deriv h t ^ 2 + iteratedDeriv 2 h t ^ 2 + g₂ t ^ 2) := hcA.add hcB
      have hc12 : Continuous fun t ↦
          12 * (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
            f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) :=
        continuous_const.mul hf_sum_c
      rw [← intervalIntegral.integral_add (hci hcA) (hci hcB),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right hP.le)
        (hci hcAB) (hci hc12) fun t _ ↦ ?_
      dsimp only [h, g₂]; rw [hdh t, hd2h t]
      exact sum_squares_le_twelve (f₁ t) (deriv f₁ t) (iteratedDeriv 2 f₁ t)
        (f₂ t) (deriv f₂ t) (iteratedDeriv 2 f₂ t)
    have hKnn : 0 ≤ Kpair := by dsimp only [Kpair]; positivity
    let I₁ := ∫ t in c..c + P, (f₁ t * pertRhs1 a γ ρBar uBar α f₁ f₂ t +
      deriv f₁ t * deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t +
      iteratedDeriv 2 f₁ t * iteratedDeriv 2 (pertRhs1 a γ ρBar uBar α f₁ f₂) t)
    let I₂ := ∫ t in c..c + P, (f₂ t * pertRhs2 a γ ρBar uBar α f₁ f₂ t +
      deriv f₂ t * deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t +
      iteratedDeriv 2 f₂ t * iteratedDeriv 2 (pertRhs2 a γ ρBar uBar α f₁ f₂) t)
    let J₁ := ∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
      h t ^ 2 + deriv h t ^ 2 + iteratedDeriv 2 h t ^ 2 + g₂ t ^ 2)
    let J₂ := ∫ t in c..c + P, (f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2 +
      h t ^ 2 + deriv h t ^ 2 + iteratedDeriv 2 h t ^ 2 + g₂ t ^ 2)
    let E := ∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
      f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2)
    calc |I₁ + I₂|
        ≤ |I₁| + |I₂| := abs_add_le I₁ I₂
      _ ≤ Kpair * J₁ + Kpair * J₂ := add_le_add h1 h2
      _ = Kpair * (J₁ + J₂) := (mul_add Kpair J₁ J₂).symm
      _ ≤ Kpair * (12 * E) := mul_le_mul_of_nonneg_left hsum_le hKnn
      _ = (C / 2) * E := by dsimp only [C]; ring
  · have hcQ1 : Continuous fun t ↦
        pertRhs1 a γ ρBar uBar α f₁ f₂ t ^ 2 +
        deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t ^ 2 := by fun_prop
    have hcQ2 : Continuous fun t ↦
        pertRhs2 a γ ρBar uBar α f₁ f₂ t ^ 2 +
        deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t ^ 2 := by fun_prop
    have hsp : ∫ t in c..c + P, (pertRhs1 a γ ρBar uBar α f₁ f₂ t ^ 2 +
        deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t ^ 2 +
        pertRhs2 a γ ρBar uBar α f₁ f₂ t ^ 2 +
        deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t ^ 2) =
        (∫ t in c..c + P, (pertRhs1 a γ ρBar uBar α f₁ f₂ t ^ 2 +
          deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t ^ 2)) +
        (∫ t in c..c + P, (pertRhs2 a γ ρBar uBar α f₁ f₂ t ^ 2 +
          deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t ^ 2)) := by
      rw [← intervalIntegral.integral_add (hci hcQ1) (hci hcQ2)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsp]
    have h1 := hsc1.2.2.2; have h2 := hsc2.2.2.2
    rw [← hR1_eq] at h1; rw [← hR2_eq] at h2
    have hsum_le :
        (∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
          h t ^ 2 + deriv h t ^ 2)) +
        (∫ t in c..c + P, (f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2 +
          h t ^ 2 + deriv h t ^ 2)) ≤
        6 * ∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
          f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) := by
      have hcA : Continuous fun t ↦ f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
          h t ^ 2 + deriv h t ^ 2 := by fun_prop
      have hcB : Continuous fun t ↦ f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2 +
          h t ^ 2 + deriv h t ^ 2 := by fun_prop
      have hcAB : Continuous fun t ↦
          (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 + h t ^ 2 + deriv h t ^ 2) +
          (f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2 + h t ^ 2 + deriv h t ^ 2) :=
        hcA.add hcB
      have hc6 : Continuous fun t ↦
          6 * (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
            f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2) :=
        continuous_const.mul hf_sum_c
      rw [← intervalIntegral.integral_add (hci hcA) (hci hcB),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right hP.le)
        (hci hcAB) (hci hc6) fun t _ ↦ ?_
      dsimp only [h]; rw [hdh t]
      exact sum_squares_le_six (f₁ t) (deriv f₁ t) (iteratedDeriv 2 f₁ t)
        (f₂ t) (deriv f₂ t) (iteratedDeriv 2 f₂ t)
    let L₁ := ∫ t in c..c + P, (pertRhs1 a γ ρBar uBar α f₁ f₂ t ^ 2 +
      deriv (pertRhs1 a γ ρBar uBar α f₁ f₂) t ^ 2)
    let L₂ := ∫ t in c..c + P, (pertRhs2 a γ ρBar uBar α f₁ f₂ t ^ 2 +
      deriv (pertRhs2 a γ ρBar uBar α f₁ f₂) t ^ 2)
    let K₁ := ∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
      h t ^ 2 + deriv h t ^ 2)
    let K₂ := ∫ t in c..c + P, (f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2 +
      h t ^ 2 + deriv h t ^ 2)
    let E := ∫ t in c..c + P, (f₁ t ^ 2 + deriv f₁ t ^ 2 + iteratedDeriv 2 f₁ t ^ 2 +
      f₂ t ^ 2 + deriv f₂ t ^ 2 + iteratedDeriv 2 f₂ t ^ 2)
    let Lcoef : ℝ := (Mμ + Mμ1 + 1) ^ 2 * (Mq + 1) ^ 2 * 16
    have hLnn : 0 ≤ Lcoef := by dsimp only [Lcoef]; positivity
    calc L₁ + L₂
        ≤ Lcoef * K₁ + Lcoef * K₂ := add_le_add h1 h2
      _ = Lcoef * (K₁ + K₂) := (mul_add Lcoef K₁ K₂).symm
      _ ≤ Lcoef * (6 * E) := mul_le_mul_of_nonneg_left hsum_le hLnn
      _ = C_rhs * E := by dsimp only [Lcoef, C_rhs]; ring

end PeriodicPairingBounds

end Papers.arxiv_2207_09116

end
