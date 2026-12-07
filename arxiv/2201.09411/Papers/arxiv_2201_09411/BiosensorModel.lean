module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mathematical Biosensor Kinetic Model and Continuous Fredholm Forward Operator

Formalizes Section 4.2.1 (Eqs. (72)–(76), lines 990–1040) of Ye Zhang and Chuchu Chen,
*Stochastic asymptotical regularization for linear inverse problems* (`arXiv:2201.09411v1`,
`ChenZhang.tex`) under standard Lean axioms:
1. Single-complex kinetic ODE & literal sign-discrepancy refutation (`literalBiosensorResponse`,
   `not_hasDerivAt_literalBiosensorResponse`, `biosensorSingleResponse`,
   `hasDerivAt_biosensorSingleResponse`, `eq_biosensorSingleResponse_of_hasDerivAt`).
2. `m`-to-`n` kinetic kernel and finite-sum response (`biosensorKernel`,
   `biosensorPairResponse`, `biosensorFiniteSumResponse`, `continuousOn_biosensorKernel_rates`).
3. Continuous integral model (`biosensorResponse`, `biosensorEvalOp`, `biosensorForwardOp`).

Sign discrepancy (`ChenZhang.tex` line 1006, Eq. (73)): prints positive exponent
`(k_d + k_a C)(t - t_0)` instead of `-(k_d + k_a C)(t - t_0)`, contradicting Eq. (72)
at `t = t₀` (`not_hasDerivAt_literalBiosensorResponse`); lines 1015 and 1034 use the negative
exponent.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2201_09411

/-! ### 1. Single-Complex Kinetic ODE and Sign-Discrepancy Disproof
-/

section SingleComplexODE

/-- Literal positive-exponent formula from Eq. (73) (`ChenZhang.tex` line 1006). -/
noncomputable def literalBiosensorResponse (Rmax ka kd C t₀ t : ℝ) : ℝ :=
  Rmax * (ka * C / (kd + ka * C)) * (1 - Real.exp ((kd + ka * C) * (t - t₀)))

theorem literalBiosensorResponse_def (Rmax ka kd C t₀ t : ℝ) :
    literalBiosensorResponse Rmax ka kd C t₀ t =
      Rmax * (ka * C / (kd + ka * C)) * (1 - Real.exp ((kd + ka * C) * (t - t₀))) := by rfl

@[simp] theorem literalBiosensorResponse_apply (Rmax ka kd C t₀ t : ℝ) :
    literalBiosensorResponse Rmax ka kd C t₀ t =
      Rmax * (ka * C / (kd + ka * C)) * (1 - Real.exp ((kd + ka * C) * (t - t₀))) := by rfl

theorem literalBiosensorResponse_self (Rmax ka kd C t₀ : ℝ) :
    literalBiosensorResponse Rmax ka kd C t₀ t₀ = 0 := by simp [literalBiosensorResponse_apply]

/-- Derivative of `literalBiosensorResponse` at `t = t₀` is `-(ka * C * Rmax)` when
`kd + ka * C ≠ 0`. -/
theorem hasDerivAt_literalBiosensorResponse_self {Rmax ka kd C : ℝ} (hk : kd + ka * C ≠ 0)
    (t₀ : ℝ) :
    HasDerivAt (literalBiosensorResponse Rmax ka kd C t₀) (-(ka * C * Rmax)) t₀ := by
  let a : ℝ := kd + ka * C
  have hlin : HasDerivAt (fun t : ℝ ↦ a * (t - t₀)) a t₀ := by
    simpa [a] using ((hasDerivAt_id t₀).sub_const t₀).const_mul a
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (a * (t - t₀))) (-a) t₀ :=
    ((hasDerivAt_const t₀ (1 : ℝ)).sub hlin.exp).congr_deriv (by simp [a])
  refine (hexp.const_mul (Rmax * (ka * C / a))).congr_deriv ?_
  dsimp only [a]; field_simp [hk]

/-- **Literal sign-discrepancy disproof (Eq. (73), `ChenZhang.tex` line 1006)**: for positive
`Rmax, ka, kd, C`, `literalBiosensorResponse` fails ODE Eq. (72) at `t = t₀`. -/
theorem not_hasDerivAt_literalBiosensorResponse {Rmax ka kd C t₀ : ℝ} (hR : 0 < Rmax)
    (hka : 0 < ka) (hkd : 0 < kd) (hC : 0 < C) :
    ¬ HasDerivAt (literalBiosensorResponse Rmax ka kd C t₀)
      (ka * C * (Rmax - literalBiosensorResponse Rmax ka kd C t₀ t₀) -
        kd * literalBiosensorResponse Rmax ka kd C t₀ t₀) t₀ := by
  intro hderiv
  have heq := (hasDerivAt_literalBiosensorResponse_self (Rmax := Rmax)
    (by positivity) t₀).unique hderiv
  rw [literalBiosensorResponse_self, sub_zero, mul_zero, sub_zero] at heq
  have hpos : 0 < ka * C * Rmax := by positivity
  linarith

/-- Repaired single-complex biosensor kinetic response solving Eq. (72) with initial
value `R(t₀) = 0`. -/
noncomputable def biosensorSingleResponse (Rmax ka kd C t₀ t : ℝ) : ℝ :=
  Rmax * (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * (t - t₀)))

theorem biosensorSingleResponse_def (Rmax ka kd C t₀ t : ℝ) :
    biosensorSingleResponse Rmax ka kd C t₀ t =
      Rmax * (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * (t - t₀))) := by rfl

@[simp] theorem biosensorSingleResponse_apply (Rmax ka kd C t₀ t : ℝ) :
    biosensorSingleResponse Rmax ka kd C t₀ t =
      Rmax * (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * (t - t₀))) := by rfl

theorem biosensorSingleResponse_self (Rmax ka kd C t₀ : ℝ) :
    biosensorSingleResponse Rmax ka kd C t₀ t₀ = 0 := by simp [biosensorSingleResponse_apply]

/-- `biosensorSingleResponse` satisfies Eq. (72) everywhere for `kd + ka * C ≠ 0`. -/
theorem hasDerivAt_biosensorSingleResponse {Rmax ka kd C t₀ : ℝ} (hk : kd + ka * C ≠ 0)
    (t : ℝ) :
    HasDerivAt (biosensorSingleResponse Rmax ka kd C t₀)
      (ka * C * (Rmax - biosensorSingleResponse Rmax ka kd C t₀ t) -
        kd * biosensorSingleResponse Rmax ka kd C t₀ t) t := by
  let a : ℝ := kd + ka * C
  have hlin : HasDerivAt (fun s : ℝ ↦ -a * (s - t₀)) (-a) t := by
    simpa [a] using ((hasDerivAt_id t).sub_const t₀).const_mul (-a)
  have hexp : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-a * (s - t₀)))
      (a * Real.exp (-a * (t - t₀))) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).congr_deriv (by dsimp only [a]; ring)
  refine (hexp.const_mul (Rmax * (ka * C / a))).congr_deriv ?_
  rw [biosensorSingleResponse_apply]; dsimp only [a]; field_simp [hk]; ring

/-- Global uniqueness for Eq. (72) with initial data `R t₀ = 0`. -/
theorem eq_biosensorSingleResponse_of_hasDerivAt {Rmax ka kd C t₀ : ℝ} (hk : kd + ka * C ≠ 0)
    {R : ℝ → ℝ} (hR₀ : R t₀ = 0)
    (hderiv : ∀ t : ℝ, HasDerivAt R (ka * C * (Rmax - R t) - kd * R t) t) (t : ℝ) :
    R t = biosensorSingleResponse Rmax ka kd C t₀ t := by
  let d : ℝ → ℝ := fun s ↦ R s - biosensorSingleResponse Rmax ka kd C t₀ s
  let a : ℝ := kd + ka * C; let g : ℝ → ℝ := fun s ↦ Real.exp (a * s) * d s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hd_s : HasDerivAt d (-a * d s) s :=
      ((hderiv s).sub (hasDerivAt_biosensorSingleResponse hk s)).congr_deriv
        (by dsimp only [d, a]; ring)
    have hexp_s : HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (a * Real.exp (a * s)) s :=
      ((Real.hasDerivAt_exp (a * s)).comp s (by simpa using (hasDerivAt_id s).const_mul a))
        |>.congr_deriv (by ring)
    exact (hexp_s.mul hd_s).congr_deriv (by ring)
  have hg_const : g t = g t₀ := is_const_of_deriv_eq_zero
    (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv) t t₀
  rw [show g t₀ = 0 by simp [g, d, hR₀]] at hg_const
  exact sub_eq_zero.mp ((mul_eq_zero.mp hg_const).resolve_left (Real.exp_pos _).ne')

private lemma ratio_one_sub_exp_nonneg {ka kd C u : ℝ} (hka : 0 ≤ ka) (hkd : 0 ≤ kd)
    (hC : 0 ≤ C) (hu : 0 ≤ u) :
    0 ≤ (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * u)) :=
  mul_nonneg (div_nonneg (mul_nonneg hka hC) (by positivity)) (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hu)))

private lemma ratio_one_sub_exp_le_one {ka kd C u : ℝ} (hka : 0 ≤ ka) (hkd : 0 ≤ kd)
    (hC : 0 ≤ C) (hu : 0 ≤ u) :
    (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * u)) ≤ 1 := by
  by_cases hk : kd + ka * C = 0
  · simp [hk]
  · have hk_pos : 0 < kd + ka * C := lt_of_le_of_ne (by positivity) (Ne.symm hk)
    have hfrac_le : ka * C / (kd + ka * C) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
    have hfrac_nn : 0 ≤ ka * C / (kd + ka * C) := div_nonneg (mul_nonneg hka hC) hk_pos.le
    have hexp_le : 1 - Real.exp (-(kd + ka * C) * u) ≤ 1 := by
      linarith [Real.exp_pos (-(kd + ka * C) * u)]
    have hexp_nn : 0 ≤ 1 - Real.exp (-(kd + ka * C) * u) := sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk_pos.le) hu))
    nlinarith

theorem biosensorSingleResponse_nonneg {Rmax ka kd C t₀ t : ℝ} (hR : 0 ≤ Rmax) (hka : 0 ≤ ka)
    (hkd : 0 ≤ kd) (hC : 0 ≤ C) (ht : t₀ ≤ t) :
    0 ≤ biosensorSingleResponse Rmax ka kd C t₀ t := by
  rw [biosensorSingleResponse_apply, mul_assoc]
  exact mul_nonneg hR (ratio_one_sub_exp_nonneg hka hkd hC (sub_nonneg.mpr ht))

theorem biosensorSingleResponse_le {Rmax ka kd C t₀ t : ℝ} (hR : 0 ≤ Rmax) (hka : 0 ≤ ka)
    (hkd : 0 ≤ kd) (hC : 0 ≤ C) (ht : t₀ ≤ t) :
    biosensorSingleResponse Rmax ka kd C t₀ t ≤ Rmax := by
  rw [biosensorSingleResponse_apply, mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (ratio_one_sub_exp_le_one hka hkd hC (sub_nonneg.mpr ht)) hR).trans_eq (mul_one Rmax)

end SingleComplexODE

/-! ### 2. Kinetic Kernel, `m`-to-`n` Model, and Continuity -/

section KineticKernel

/-- Dimensionless biosensor binding kernel `K(t, C; k_a, k_d)` from Eq. (76)
(`ChenZhang.tex` lines 1031–1039). -/
noncomputable def biosensorKernel (t₀ dt tinj t C ka kd : ℝ) : ℝ :=
  if t ≤ t₀ + dt then 0
  else if t ≤ t₀ + tinj + dt then
    (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * (t - t₀)))
  else
    (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * tinj)) *
      Real.exp (-kd * (t - t₀ - tinj))

theorem biosensorKernel_def (t₀ dt tinj t C ka kd : ℝ) :
    biosensorKernel t₀ dt tinj t C ka kd =
      if t ≤ t₀ + dt then 0
      else if t ≤ t₀ + tinj + dt then
        (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * (t - t₀)))
      else
        (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * tinj)) *
          Real.exp (-kd * (t - t₀ - tinj)) := by rfl

@[simp] theorem biosensorKernel_apply (t₀ dt tinj t C ka kd : ℝ) :
    biosensorKernel t₀ dt tinj t C ka kd =
      if t ≤ t₀ + dt then 0
      else if t ≤ t₀ + tinj + dt then
        (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * (t - t₀)))
      else
        (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * tinj)) *
          Real.exp (-kd * (t - t₀ - tinj)) := by rfl

theorem biosensorKernel_of_le {t₀ dt tinj t C ka kd : ℝ} (ht : t ≤ t₀ + dt) :
    biosensorKernel t₀ dt tinj t C ka kd = 0 := by
  rw [biosensorKernel_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem biosensorKernel_of_mem_Ioc {t₀ dt tinj t C ka kd : ℝ} (ht1 : t₀ + dt < t)
    (ht2 : t ≤ t₀ + tinj + dt) :
    biosensorKernel t₀ dt tinj t C ka kd =
      (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * (t - t₀))) := by
  rw [biosensorKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1),
    ite_eq_left_iff.mpr fun h ↦ absurd ht2 h]

theorem biosensorKernel_of_gt {t₀ dt tinj t C ka kd : ℝ} (ht1 : t₀ + dt < t)
    (ht2 : t₀ + tinj + dt < t) :
    biosensorKernel t₀ dt tinj t C ka kd =
      (ka * C / (kd + ka * C)) * (1 - Real.exp (-(kd + ka * C) * tinj)) *
        Real.exp (-kd * (t - t₀ - tinj)) := by
  rw [biosensorKernel_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht1),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht2)]

/-- Single `(i, j)` analyte–ligand pair response `R_{i,j}(t)` (Eq. (74), line 1011). -/
noncomputable def biosensorPairResponse (Rmax t₀ dt tinj t C ka kd : ℝ) : ℝ :=
  Rmax * biosensorKernel t₀ dt tinj t C ka kd

theorem biosensorPairResponse_def (Rmax t₀ dt tinj t C ka kd : ℝ) :
    biosensorPairResponse Rmax t₀ dt tinj t C ka kd =
      Rmax * biosensorKernel t₀ dt tinj t C ka kd := by rfl

@[simp] theorem biosensorPairResponse_apply (Rmax t₀ dt tinj t C ka kd : ℝ) :
    biosensorPairResponse Rmax t₀ dt tinj t C ka kd =
      Rmax * biosensorKernel t₀ dt tinj t C ka kd := by rfl

/-- Discrete `m`-to-`n` superposition response `R_obs = ∑ i, ∑ j, R_{i,j}` (line 1024). -/
noncomputable def biosensorFiniteSumResponse {m n : ℕ} (Rmax : Fin m → Fin n → ℝ)
    (t₀ dt tinj t C : ℝ) (ka : Fin m → ℝ) (kd : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, biosensorPairResponse (Rmax i j) t₀ dt tinj t C (ka i) (kd j)

theorem biosensorFiniteSumResponse_def {m n : ℕ} (Rmax : Fin m → Fin n → ℝ)
    (t₀ dt tinj t C : ℝ) (ka : Fin m → ℝ) (kd : Fin n → ℝ) :
    biosensorFiniteSumResponse Rmax t₀ dt tinj t C ka kd =
      ∑ i : Fin m, ∑ j : Fin n,
        biosensorPairResponse (Rmax i j) t₀ dt tinj t C (ka i) (kd j) := by rfl

@[simp] theorem biosensorFiniteSumResponse_apply {m n : ℕ} (Rmax : Fin m → Fin n → ℝ)
    (t₀ dt tinj t C : ℝ) (ka : Fin m → ℝ) (kd : Fin n → ℝ) :
    biosensorFiniteSumResponse Rmax t₀ dt tinj t C ka kd =
      ∑ i : Fin m, ∑ j : Fin n,
        biosensorPairResponse (Rmax i j) t₀ dt tinj t C (ka i) (kd j) := by rfl

theorem biosensorKernel_nonneg {t₀ dt tinj t C ka kd : ℝ} (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj)
    (hC : 0 ≤ C) (hka : 0 ≤ ka) (hkd : 0 ≤ kd) :
    0 ≤ biosensorKernel t₀ dt tinj t C ka kd := by
  rw [biosensorKernel_apply]; split_ifs with h1 h2
  · exact le_rfl
  · exact ratio_one_sub_exp_nonneg hka hkd hC (by linarith)
  · exact mul_nonneg (ratio_one_sub_exp_nonneg hka hkd hC htinj) (Real.exp_pos _).le

theorem biosensorKernel_le_one {t₀ dt tinj t C ka kd : ℝ} (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj)
    (hC : 0 ≤ C) (hka : 0 ≤ ka) (hkd : 0 ≤ kd) :
    biosensorKernel t₀ dt tinj t C ka kd ≤ 1 := by
  rw [biosensorKernel_apply]; split_ifs with h1 h2
  · exact zero_le_one
  · exact ratio_one_sub_exp_le_one hka hkd hC (by linarith)
  · exact (mul_le_of_le_one_right (ratio_one_sub_exp_nonneg hka hkd hC htinj)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hkd)
        (by linarith)))).trans (ratio_one_sub_exp_le_one hka hkd hC htinj)

theorem measurable_biosensorKernel (t₀ dt tinj t C : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ biosensorKernel t₀ dt tinj t C p.1 p.2) := by
  simp_rw [biosensorKernel_apply]; split_ifs
  · exact measurable_const
  · fun_prop
  · fun_prop

theorem continuousOn_biosensorKernel_rates (t₀ dt tinj t : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ContinuousOn (fun p : ℝ × ℝ ↦ biosensorKernel t₀ dt tinj t C p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hfrac : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * C / (p.2 + p.1 * C))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    ContinuousOn.div (continuous_fst.mul continuous_const).continuousOn
      (continuous_snd.add (continuous_fst.mul continuous_const)).continuousOn fun p hp ↦ by
        have h1 : 0 < p.1 := hp.1; have h2 : 0 < p.2 := hp.2; positivity
  have hexp (u : ℝ) : ContinuousOn
      (fun p : ℝ × ℝ ↦ 1 - Real.exp (-(p.2 + p.1 * C) * u)) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (continuous_const.sub (Real.continuous_exp.comp
      (((continuous_snd.add (continuous_fst.mul continuous_const)).neg).mul
        continuous_const))).continuousOn
  simp_rw [biosensorKernel_apply]; split_ifs
  · exact continuousOn_const
  · exact hfrac.mul (hexp (t - t₀))
  · exact (hfrac.mul (hexp tinj)).mul
      (Real.continuous_exp.comp (continuous_snd.neg.mul continuous_const)).continuousOn

end KineticKernel

/-! ### 3. Continuous Biosensor Integral Map and `L²(Ω)` Forward Operator
-/

section ContinuousIntegralModel

/-- Continuous biosensor tomography integral forward model (Eq. (75), line 1026):
`R_obs(t; C) = ∫ p in Ω, K(t, C; p.1, p.2) * x p`. -/
noncomputable def biosensorResponse (Ω : Set (ℝ × ℝ)) (t₀ dt tinj t C : ℝ)
    (x : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in Ω, biosensorKernel t₀ dt tinj t C p.1 p.2 * x p

theorem biosensorResponse_def (Ω : Set (ℝ × ℝ)) (t₀ dt tinj t C : ℝ)
    (x : ℝ × ℝ → ℝ) :
    biosensorResponse Ω t₀ dt tinj t C x =
      ∫ p in Ω, biosensorKernel t₀ dt tinj t C p.1 p.2 * x p := by
  rfl

@[simp]
theorem biosensorResponse_apply (Ω : Set (ℝ × ℝ)) (t₀ dt tinj t C : ℝ)
    (x : ℝ × ℝ → ℝ) :
    biosensorResponse Ω t₀ dt tinj t C x =
      ∫ p in Ω, biosensorKernel t₀ dt tinj t C p.1 p.2 * x p := by
  rfl

/-- Compact rectangular positive rate-constant box `[ka_min, ka_max] × [kd_min, kd_max]`. -/
def biosensorRateBox (ka_min ka_max kd_min kd_max : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc ka_min ka_max ×ˢ Set.Icc kd_min kd_max

theorem biosensorRateBox_def (ka_min ka_max kd_min kd_max : ℝ) :
    biosensorRateBox ka_min ka_max kd_min kd_max =
      Set.Icc ka_min ka_max ×ˢ Set.Icc kd_min kd_max := by
  rfl

@[simp]
theorem biosensorRateBox_apply (ka_min ka_max kd_min kd_max : ℝ) :
    biosensorRateBox ka_min ka_max kd_min kd_max =
      Set.Icc ka_min ka_max ×ˢ Set.Icc kd_min kd_max := by
  rfl

/-- Lebesgue measure restricted to `[t_min, t_max]` as the observation sensorgram `L²` space. -/
noncomputable def biosensorTimeMeasure (t_min t_max : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc t_min t_max)

theorem biosensorTimeMeasure_def (t_min t_max : ℝ) :
    biosensorTimeMeasure t_min t_max = volume.restrict (Set.Icc t_min t_max) := by
  rfl

private lemma isFiniteMeasure_rateBox (ka_min ka_max kd_min kd_max : ℝ) :
    IsFiniteMeasure (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max)) :=
  ⟨by
    rw [biosensorRateBox_def, Measure.restrict_apply_univ, Measure.volume_eq_prod,
      Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top⟩

private lemma isFiniteMeasure_biosensorTimeMeasure (t_min t_max : ℝ) :
    IsFiniteMeasure (biosensorTimeMeasure t_min t_max) :=
  ⟨by
    rw [biosensorTimeMeasure_def, Measure.restrict_apply_univ]
    exact measure_Icc_lt_top⟩

private lemma integral_abs_le_sqrt_measure_mul_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (x : Lp ℝ 2 μ) :
    (∫ p, |x p| ∂μ) ≤ Real.sqrt (μ.real Set.univ) * ‖x‖ := by
  have hx_int : Integrable (fun p ↦ |x p|) μ := ((Lp.memLp x).integrable one_le_two).abs
  have hx2_int : Integrable (fun p ↦ (x p) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp x).integrable_norm_pow' (p := 2)
  set M : ℝ := ∫ p, |x p| ∂μ
  set V : ℝ := μ.real Set.univ
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hV_nn : 0 ≤ V := measureReal_nonneg
  have hsq_nn : 0 ≤ ∫ p, (V * |x p| - M) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun p ↦ (V * |x p| - M) ^ 2) =
      fun p ↦ (V ^ 2 * (x p) ^ 2 - 2 * V * M * |x p|) + M ^ 2 := by
    ext p
    rw [sub_sq, mul_pow, sq_abs]
    ring
  have hsub_int : Integrable (fun p ↦ V ^ 2 * (x p) ^ 2 - 2 * V * M * |x p|) μ :=
    (hx2_int.const_mul (V ^ 2)).sub (hx_int.const_mul (2 * V * M))
  rw [hexp, integral_add hsub_int (integrable_const _),
    integral_sub (hx2_int.const_mul (V ^ 2)) (hx_int.const_mul (2 * V * M)),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at hsq_nn
  have hnorm_sq : ∫ p, (x p) ^ 2 ∂μ = ‖x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  change 0 ≤ V ^ 2 * (∫ p, (x p) ^ 2 ∂μ) - 2 * V * M * M + V * M ^ 2 at hsq_nn
  rw [hnorm_sq] at hsq_nn
  have hV_M : V * M ^ 2 ≤ V * (V * ‖x‖ ^ 2) := by nlinarith
  have hM_sq : M ^ 2 ≤ V * ‖x‖ ^ 2 := by
    rcases eq_or_lt_of_le hV_nn with hV0 | hVpos
    · have hV0' : μ.real Set.univ = 0 := hV0.symm
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hV0'
      have hmeas0 : μ Set.univ = 0 := hV0'.resolve_right (measure_ne_top μ Set.univ)
      have hM0 : M = 0 := by
        dsimp only [M]
        exact integral_eq_zero_of_ae (ae_iff.mpr (measure_mono_null (Set.subset_univ _) hmeas0))
      rw [hM0, zero_pow (by norm_num)]
      exact mul_nonneg hV_nn (sq_nonneg _)
    · exact le_of_mul_le_mul_left hV_M hVpos
  have hrhs : V * ‖x‖ ^ 2 = (Real.sqrt V * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hV_nn]
  rw [hrhs] at hM_sq
  exact (sq_le_sq₀ hM_nn (mul_nonneg (Real.sqrt_nonneg V) (norm_nonneg x))).mp hM_sq

/-- Integrability of `p ↦ biosensorKernel t₀ dt tinj t C p.1 p.2 * x p` on any compact positive
rate box for every `x ∈ L²(Ω)`. -/
theorem integrableOn_biosensorKernel_mul {ka_min ka_max kd_min kd_max : ℝ}
    (hka_pos : 0 < ka_min) (hkd_pos : 0 < kd_min) {t₀ dt tinj t C : ℝ}
    (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj) (hC : 0 ≤ C)
    (x : Lp ℝ 2 (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max))) :
    IntegrableOn (fun p : ℝ × ℝ ↦ biosensorKernel t₀ dt tinj t C p.1 p.2 * x p)
      (biosensorRateBox ka_min ka_max kd_min kd_max) volume := by
  let Ω := biosensorRateBox ka_min ka_max kd_min kd_max
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_rateBox ka_min ka_max kd_min kd_max
  have hx_int : Integrable (fun p ↦ |x p|) (volume.restrict Ω) :=
    ((Lp.memLp x).integrable one_le_two).abs
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ biosensorKernel t₀ dt tinj t C p.1 p.2 * x p) (volume.restrict Ω) :=
    (measurable_biosensorKernel t₀ dt tinj t C).aestronglyMeasurable.mul
      (Lp.stronglyMeasurable x).aestronglyMeasurable
  refine hx_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  have hka : 0 ≤ p.1 := (hka_pos.trans_le hp.1.1).le
  have hkd : 0 ≤ p.2 := (hkd_pos.trans_le hp.2.1).le
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (biosensorKernel_nonneg hdt htinj hC hka hkd)]
  exact mul_le_of_le_one_left (abs_nonneg _) (biosensorKernel_le_one hdt htinj hC hka hkd)

private lemma abs_biosensorResponse_le {ka_min ka_max kd_min kd_max : ℝ}
    (hka_pos : 0 < ka_min) (hkd_pos : 0 < kd_min) {t₀ dt tinj t C : ℝ}
    (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj) (hC : 0 ≤ C)
    (x : Lp ℝ 2 (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max))) :
    |biosensorResponse (biosensorRateBox ka_min ka_max kd_min kd_max) t₀ dt tinj t C x| ≤
      Real.sqrt ((volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max)).real Set.univ) *
        ‖x‖ := by
  let Ω := biosensorRateBox ka_min ka_max kd_min kd_max
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_rateBox ka_min ka_max kd_min kd_max
  have hx_int : Integrable (fun p ↦ |x p|) (volume.restrict Ω) :=
    ((Lp.memLp x).integrable one_le_two).abs
  rw [biosensorResponse_apply, ← Real.norm_eq_abs]
  calc ‖∫ p, biosensorKernel t₀ dt tinj t C p.1 p.2 * x p ∂(volume.restrict Ω)‖
      ≤ ∫ p, ‖biosensorKernel t₀ dt tinj t C p.1 p.2 * x p‖ ∂(volume.restrict Ω) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p, |x p| ∂(volume.restrict Ω) := by
        refine integral_mono_ae
          (integrableOn_biosensorKernel_mul hka_pos hkd_pos hdt htinj hC x).norm hx_int ?_
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
        have hka : 0 ≤ p.1 := (hka_pos.trans_le hp.1.1).le
        have hkd : 0 ≤ p.2 := (hkd_pos.trans_le hp.2.1).le
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (biosensorKernel_nonneg hdt htinj hC hka hkd)]
        exact mul_le_of_le_one_left (abs_nonneg _) (biosensorKernel_le_one hdt htinj hC hka hkd)
    _ ≤ Real.sqrt ((volume.restrict Ω).real Set.univ) * ‖x‖ :=
        integral_abs_le_sqrt_measure_mul_norm x

private lemma biosensorResponse_congr_ae {Ω : Set (ℝ × ℝ)} {t₀ dt tinj t C : ℝ}
    {x y : ℝ × ℝ → ℝ} (hxy : x =ᵐ[volume.restrict Ω] y) :
    biosensorResponse Ω t₀ dt tinj t C x = biosensorResponse Ω t₀ dt tinj t C y := by
  rw [biosensorResponse_apply, biosensorResponse_apply]
  exact integral_congr_ae (hxy.mono fun p hp ↦ by dsimp only; rw [hp])

/-- Bounded linear evaluation functional `x ↦ biosensorResponse Ω t₀ dt tinj t C x` on `L²(Ω)`
at fixed time `t` over any compact positive rate box `Ω`. -/
noncomputable def biosensorEvalOp (ka_min ka_max kd_min kd_max : ℝ)
    (hka_pos : 0 < ka_min) (hkd_pos : 0 < kd_min) (t₀ dt tinj t C : ℝ)
    (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj) (hC : 0 ≤ C) :
    Lp ℝ 2 (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max)) →L[ℝ] ℝ :=
  let Ω := biosensorRateBox ka_min ka_max kd_min kd_max
  LinearMap.mkContinuous
    { toFun := fun x ↦ biosensorResponse Ω t₀ dt tinj t C x
      map_add' := fun x y ↦ by
        rw [biosensorResponse_congr_ae (Lp.coeFn_add x y), biosensorResponse_apply,
          biosensorResponse_apply, biosensorResponse_apply,
          ← integral_add
            (integrableOn_biosensorKernel_mul hka_pos hkd_pos hdt htinj hC x)
            (integrableOn_biosensorKernel_mul hka_pos hkd_pos hdt htinj hC y)]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [Pi.add_apply, mul_add])
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, smul_eq_mul, biosensorResponse_congr_ae (Lp.coeFn_smul c x),
          biosensorResponse_apply, biosensorResponse_apply, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring) }
    (Real.sqrt ((volume.restrict Ω).real Set.univ))
    (fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_biosensorResponse_le hka_pos hkd_pos hdt htinj hC x)

theorem biosensorEvalOp_def (ka_min ka_max kd_min kd_max : ℝ)
    (hka_pos : 0 < ka_min) (hkd_pos : 0 < kd_min) (t₀ dt tinj t C : ℝ)
    (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj) (hC : 0 ≤ C)
    (x : Lp ℝ 2 (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max))) :
    biosensorEvalOp ka_min ka_max kd_min kd_max hka_pos hkd_pos t₀ dt tinj t C hdt htinj hC x =
      biosensorResponse (biosensorRateBox ka_min ka_max kd_min kd_max) t₀ dt tinj t C x := by
  rfl

@[simp]
theorem biosensorEvalOp_apply (ka_min ka_max kd_min kd_max : ℝ)
    (hka_pos : 0 < ka_min) (hkd_pos : 0 < kd_min) (t₀ dt tinj t C : ℝ)
    (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj) (hC : 0 ≤ C)
    (x : Lp ℝ 2 (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max))) :
    biosensorEvalOp ka_min ka_max kd_min kd_max hka_pos hkd_pos t₀ dt tinj t C hdt htinj hC x =
      biosensorResponse (biosensorRateBox ka_min ka_max kd_min kd_max) t₀ dt tinj t C x := by
  rfl

private lemma measurable_biosensorResponse {ka_min ka_max kd_min kd_max : ℝ}
    (hka_pos : 0 < ka_min) (hkd_pos : 0 < kd_min) (t₀ dt tinj : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (x : Lp ℝ 2 (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max))) :
    Measurable (fun t : ℝ ↦
      biosensorResponse (biosensorRateBox ka_min ka_max kd_min kd_max) t₀ dt tinj t C x) := by
  let Ω := biosensorRateBox ka_min ka_max kd_min kd_max
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_rateBox ka_min ka_max kd_min kd_max
  let K_assoc : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    (p.1 * C / (p.2 + p.1 * C)) * (1 - Real.exp (-(p.2 + p.1 * C) * (t - t₀)))
  let K_dissoc : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    (p.1 * C / (p.2 + p.1 * C)) * (1 - Real.exp (-(p.2 + p.1 * C) * tinj)) *
      Real.exp (-p.2 * (t - t₀ - tinj))
  have hx_int : Integrable (fun p ↦ |x p|) (volume.restrict Ω) :=
    ((Lp.memLp x).integrable one_le_two).abs
  have hcont_assoc : Continuous (fun t : ℝ ↦ ∫ p in Ω, K_assoc t p * x p) := by
    rw [continuous_iff_continuousAt]
    intro t
    let M : ℝ := 1 + Real.exp ((|kd_max| + |ka_max| * C) * (|t - t₀| + 1))
    refine continuousAt_of_dominated (bound := fun p ↦ M * |x p|) ?_ ?_ (hx_int.const_mul M) ?_
    · refine Eventually.of_forall fun s ↦ ?_
      have hmK : Measurable (fun p : ℝ × ℝ ↦ K_assoc s p) := by dsimp [K_assoc]; fun_prop
      exact hmK.aestronglyMeasurable.mul (Lp.stronglyMeasurable x).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with s hs
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
      have hka_p : 0 < p.1 := hka_pos.trans_le hp.1.1
      have hkd_p : 0 < p.2 := hkd_pos.trans_le hp.2.1
      have hk_pos : 0 < p.2 + p.1 * C := by positivity
      have hfrac_le : |p.1 * C / (p.2 + p.1 * C)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg hka_p.le hC) hk_pos.le), div_le_one hk_pos]
        linarith
      have hrate_le : p.2 + p.1 * C ≤ |kd_max| + |ka_max| * C :=
        add_le_add (hp.2.2.trans (le_abs_self _))
          (mul_le_mul_of_nonneg_right (hp.1.2.trans (le_abs_self _)) hC)
      have htime_le : |s - t₀| ≤ |t - t₀| + 1 := by
        have hst : |s - t| < 1 := by simpa [Real.dist_eq] using hs
        calc |s - t₀| = |(s - t) + (t - t₀)| := by ring_nf
          _ ≤ |s - t| + |t - t₀| := abs_add_le _ _
          _ ≤ |t - t₀| + 1 := by linarith
      have hexp_le : Real.exp (-(p.2 + p.1 * C) * (s - t₀)) ≤
          Real.exp ((|kd_max| + |ka_max| * C) * (|t - t₀| + 1)) := by
        refine Real.exp_le_exp.mpr ?_
        calc -(p.2 + p.1 * C) * (s - t₀) ≤ |-(p.2 + p.1 * C) * (s - t₀)| := le_abs_self _
          _ = (p.2 + p.1 * C) * |s - t₀| := by
            rw [abs_mul, abs_neg, abs_of_pos hk_pos]
          _ ≤ (|kd_max| + |ka_max| * C) * (|t - t₀| + 1) :=
            mul_le_mul hrate_le htime_le (abs_nonneg _) (by positivity)
      have hfac_le : |1 - Real.exp (-(p.2 + p.1 * C) * (s - t₀))| ≤ M := by
        calc |1 - Real.exp (-(p.2 + p.1 * C) * (s - t₀))|
            ≤ |1| + |Real.exp (-(p.2 + p.1 * C) * (s - t₀))| := abs_sub _ _
          _ = 1 + Real.exp (-(p.2 + p.1 * C) * (s - t₀)) := by
            rw [abs_one, abs_of_pos (Real.exp_pos _)]
          _ ≤ M := by dsimp [M]; linarith
      rw [Real.norm_eq_abs, abs_mul]
      calc |K_assoc s p| * |x p|
          = (|p.1 * C / (p.2 + p.1 * C)| * |1 - Real.exp (-(p.2 + p.1 * C) * (s - t₀))|) *
              |x p| := by dsimp [K_assoc]; rw [abs_mul]
        _ ≤ (1 * M) * |x p| := by gcongr
        _ = M * |x p| := by rw [one_mul]
    · exact Eventually.of_forall fun p ↦ by
        have hm : Continuous (fun s : ℝ ↦ K_assoc s p * x p) := by dsimp [K_assoc]; fun_prop
        exact hm.continuousAt
  have hcont_dissoc : Continuous (fun t : ℝ ↦ ∫ p in Ω, K_dissoc t p * x p) := by
    rw [continuous_iff_continuousAt]
    intro t
    let M : ℝ := (1 + Real.exp ((|kd_max| + |ka_max| * C) * |tinj|)) *
      Real.exp (|kd_max| * (|t - t₀ - tinj| + 1))
    have hM_nn : 0 ≤ M := by positivity
    refine continuousAt_of_dominated (bound := fun p ↦ M * |x p|) ?_ ?_ (hx_int.const_mul M) ?_
    · refine Eventually.of_forall fun s ↦ ?_
      have hmK : Measurable (fun p : ℝ × ℝ ↦ K_dissoc s p) := by dsimp [K_dissoc]; fun_prop
      exact hmK.aestronglyMeasurable.mul (Lp.stronglyMeasurable x).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with s hs
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
      have hka_p : 0 < p.1 := hka_pos.trans_le hp.1.1
      have hkd_p : 0 < p.2 := hkd_pos.trans_le hp.2.1
      have hk_pos : 0 < p.2 + p.1 * C := by positivity
      have hfrac_le : |p.1 * C / (p.2 + p.1 * C)| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg hka_p.le hC) hk_pos.le), div_le_one hk_pos]
        linarith
      have hrate_le : p.2 + p.1 * C ≤ |kd_max| + |ka_max| * C :=
        add_le_add (hp.2.2.trans (le_abs_self _))
          (mul_le_mul_of_nonneg_right (hp.1.2.trans (le_abs_self _)) hC)
      have hexp1_le : |1 - Real.exp (-(p.2 + p.1 * C) * tinj)| ≤
          1 + Real.exp ((|kd_max| + |ka_max| * C) * |tinj|) := by
        calc |1 - Real.exp (-(p.2 + p.1 * C) * tinj)|
            ≤ |1| + |Real.exp (-(p.2 + p.1 * C) * tinj)| := abs_sub _ _
          _ = 1 + Real.exp (-(p.2 + p.1 * C) * tinj) := by
            rw [abs_one, abs_of_pos (Real.exp_pos _)]
          _ ≤ 1 + Real.exp ((|kd_max| + |ka_max| * C) * |tinj|) := by
            have hexp_le : Real.exp (-(p.2 + p.1 * C) * tinj) ≤
                Real.exp ((|kd_max| + |ka_max| * C) * |tinj|) := by
              refine Real.exp_le_exp.mpr ?_
              calc -(p.2 + p.1 * C) * tinj ≤ |-(p.2 + p.1 * C) * tinj| := le_abs_self _
                _ = (p.2 + p.1 * C) * |tinj| := by rw [abs_mul, abs_neg, abs_of_pos hk_pos]
                _ ≤ (|kd_max| + |ka_max| * C) * |tinj| :=
                  mul_le_mul_of_nonneg_right hrate_le (abs_nonneg _)
            linarith
      have htime_le : |s - t₀ - tinj| ≤ |t - t₀ - tinj| + 1 := by
        have hst : |s - t| < 1 := by simpa [Real.dist_eq] using hs
        calc |s - t₀ - tinj| = |(s - t) + (t - t₀ - tinj)| := by ring_nf
          _ ≤ |s - t| + |t - t₀ - tinj| := abs_add_le _ _
          _ ≤ |t - t₀ - tinj| + 1 := by linarith
      have hexp2_le : Real.exp (-p.2 * (s - t₀ - tinj)) ≤
          Real.exp (|kd_max| * (|t - t₀ - tinj| + 1)) := by
        refine Real.exp_le_exp.mpr ?_
        calc -p.2 * (s - t₀ - tinj) ≤ |-p.2 * (s - t₀ - tinj)| := le_abs_self _
          _ = p.2 * |s - t₀ - tinj| := by rw [abs_mul, abs_neg, abs_of_pos hkd_p]
          _ ≤ |kd_max| * (|t - t₀ - tinj| + 1) :=
            mul_le_mul (hp.2.2.trans (le_abs_self _)) htime_le (abs_nonneg _) (abs_nonneg _)
      rw [Real.norm_eq_abs, abs_mul]
      calc |K_dissoc s p| * |x p|
          = (|p.1 * C / (p.2 + p.1 * C)| * |1 - Real.exp (-(p.2 + p.1 * C) * tinj)| *
              Real.exp (-p.2 * (s - t₀ - tinj))) * |x p| := by
            dsimp [K_dissoc]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ (1 * (1 + Real.exp ((|kd_max| + |ka_max| * C) * |tinj|)) *
              Real.exp (|kd_max| * (|t - t₀ - tinj| + 1))) * |x p| := by
            gcongr
        _ = M * |x p| := by simp [M]
    · exact Eventually.of_forall fun p ↦ by
        have hm : Continuous (fun s : ℝ ↦ K_dissoc s p * x p) := by dsimp [K_dissoc]; fun_prop
        exact hm.continuousAt
  have hfn : (fun t : ℝ ↦ biosensorResponse Ω t₀ dt tinj t C x) = fun t : ℝ ↦
      if t ≤ t₀ + dt then 0
      else if t ≤ t₀ + tinj + dt then ∫ p in Ω, K_assoc t p * x p
      else ∫ p in Ω, K_dissoc t p * x p := by
    ext t
    rw [biosensorResponse_apply]
    split_ifs with h1 h2
    · have hzero : (fun p : ℝ × ℝ ↦ biosensorKernel t₀ dt tinj t C p.1 p.2 * x p) =
          fun _ ↦ 0 := funext fun p ↦ by rw [biosensorKernel_of_le h1, zero_mul]
      rw [hzero, integral_zero]
    · refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [biosensorKernel_of_mem_Ioc (lt_of_not_ge h1) h2]
    · refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [biosensorKernel_of_gt (lt_of_not_ge h1) (lt_of_not_ge h2)]
  rw [hfn]
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  exact Measurable.ite measurableSet_Iic hcont_assoc.measurable hcont_dissoc.measurable

/-- Every `x ∈ L²(Ω)` induces a square-integrable sensorgram response on `[t_min, t_max]`. -/
theorem memLp_biosensorResponse {ka_min ka_max kd_min kd_max : ℝ}
    (hka_pos : 0 < ka_min) (hkd_pos : 0 < kd_min) (t₀ dt tinj C : ℝ)
    (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj) (hC : 0 ≤ C) (t_min t_max : ℝ)
    (x : Lp ℝ 2 (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max))) :
    MemLp (fun t : ℝ ↦
      biosensorResponse (biosensorRateBox ka_min ka_max kd_min kd_max) t₀ dt tinj t C x) 2
      (biosensorTimeMeasure t_min t_max) := by
  let Ω := biosensorRateBox ka_min ka_max kd_min kd_max
  let _ : IsFiniteMeasure (biosensorTimeMeasure t_min t_max) :=
    isFiniteMeasure_biosensorTimeMeasure t_min t_max
  refine MemLp.of_bound
    (measurable_biosensorResponse hka_pos hkd_pos t₀ dt tinj hC x).aestronglyMeasurable
    (Real.sqrt ((volume.restrict Ω).real Set.univ) * ‖x‖) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact abs_biosensorResponse_le hka_pos hkd_pos hdt htinj hC x

/-- Bounded linear Fredholm integral forward operator mapping rate maps
`x ∈ L²(Ω)` on a compact positive rate box `Ω = [ka_min, ka_max] × [kd_min, kd_max]` into
sensorgrams in `L²([t_min, t_max])`. -/
noncomputable def biosensorForwardOp (ka_min ka_max kd_min kd_max : ℝ)
    (hka_pos : 0 < ka_min) (hkd_pos : 0 < kd_min) (t₀ dt tinj C : ℝ)
    (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj) (hC : 0 ≤ C) (t_min t_max : ℝ) :
    Lp ℝ 2 (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max)) →L[ℝ]
      Lp ℝ 2 (biosensorTimeMeasure t_min t_max) :=
  let Ω := biosensorRateBox ka_min ka_max kd_min kd_max
  let μT := biosensorTimeMeasure t_min t_max
  let B : ℝ := Real.sqrt ((volume.restrict Ω).real Set.univ)
  let _ : IsFiniteMeasure μT := isFiniteMeasure_biosensorTimeMeasure t_min t_max
  LinearMap.mkContinuous
    { toFun := fun x ↦
        (memLp_biosensorResponse hka_pos hkd_pos t₀ dt tinj C hdt htinj hC t_min t_max x).toLp
          (fun t ↦ biosensorResponse Ω t₀ dt tinj t C x)
      map_add' := fun x y ↦ by
        apply Lp.ext
        have hxy := memLp_biosensorResponse hka_pos hkd_pos t₀ dt tinj C hdt htinj hC
          t_min t_max (x + y)
        have hx := memLp_biosensorResponse hka_pos hkd_pos t₀ dt tinj C hdt htinj hC
          t_min t_max x
        have hy := memLp_biosensorResponse hka_pos hkd_pos t₀ dt tinj C hdt htinj hC
          t_min t_max y
        filter_upwards [hxy.coeFn_toLp,
          Lp.coeFn_add (hx.toLp _) (hy.toLp _), hx.coeFn_toLp, hy.coeFn_toLp]
          with t ht hadd htx hty
        rw [ht, hadd, Pi.add_apply, htx, hty,
          biosensorResponse_congr_ae (Lp.coeFn_add x y), biosensorResponse_apply,
          biosensorResponse_apply, biosensorResponse_apply,
          ← integral_add
            (integrableOn_biosensorKernel_mul hka_pos hkd_pos hdt htinj hC x)
            (integrableOn_biosensorKernel_mul hka_pos hkd_pos hdt htinj hC y)]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ by simp [Pi.add_apply, mul_add])
      map_smul' := fun c x ↦ by
        apply Lp.ext
        have hcx := memLp_biosensorResponse hka_pos hkd_pos t₀ dt tinj C hdt htinj hC
          t_min t_max (c • x)
        have hx := memLp_biosensorResponse hka_pos hkd_pos t₀ dt tinj C hdt htinj hC
          t_min t_max x
        filter_upwards [hcx.coeFn_toLp, Lp.coeFn_smul c (hx.toLp _), hx.coeFn_toLp]
          with t ht hsmul htx
        rw [RingHom.id_apply, ht, hsmul, Pi.smul_apply, smul_eq_mul, htx,
          biosensorResponse_congr_ae (Lp.coeFn_smul c x), biosensorResponse_apply,
          biosensorResponse_apply, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring) }
    (Real.sqrt (μT.real Set.univ) * B)
    (fun x ↦ by
      have hmem := memLp_biosensorResponse hka_pos hkd_pos t₀ dt tinj C hdt htinj hC
        t_min t_max x
      have hsq : ‖hmem.toLp (fun t ↦ biosensorResponse Ω t₀ dt tinj t C x)‖ ^ 2 ≤
          (Real.sqrt (μT.real Set.univ) * B * ‖x‖) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have hae : (fun t ↦ ‖(hmem.toLp (fun s ↦ biosensorResponse Ω t₀ dt tinj s C x)) t‖ ^ 2)
            ≤ᵐ[μT] fun _ ↦ (B * ‖x‖) ^ 2 := by
          filter_upwards [hmem.coeFn_toLp] with t ht
          rw [ht, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_biosensorResponse_le (t₀ := t₀) (t := t) hka_pos hkd_pos hdt htinj hC x) 2
        have hint_lhs : Integrable (fun t ↦
            ‖(hmem.toLp (fun s ↦ biosensorResponse Ω t₀ dt tinj s C x)) t‖ ^ 2) μT :=
          (Lp.memLp _).integrable_norm_pow (by norm_num)
        refine (integral_mono_ae hint_lhs (integrable_const _) hae).trans_eq ?_
        dsimp only [B]
        rw [integral_const, smul_eq_mul]
        simp only [mul_pow, Real.sq_sqrt measureReal_nonneg]
        ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq)

theorem biosensorForwardOp_def (ka_min ka_max kd_min kd_max : ℝ)
    (hka_pos : 0 < ka_min) (hkd_pos : 0 < kd_min) (t₀ dt tinj C : ℝ)
    (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj) (hC : 0 ≤ C) (t_min t_max : ℝ)
    (x : Lp ℝ 2 (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max))) :
    biosensorForwardOp ka_min ka_max kd_min kd_max hka_pos hkd_pos t₀ dt tinj C hdt htinj hC
        t_min t_max x =
      (memLp_biosensorResponse hka_pos hkd_pos t₀ dt tinj C hdt htinj hC t_min t_max x).toLp
        (fun t ↦ biosensorResponse (biosensorRateBox ka_min ka_max kd_min kd_max)
          t₀ dt tinj t C x) := by
  rfl

theorem coeFn_biosensorForwardOp (ka_min ka_max kd_min kd_max : ℝ)
    (hka_pos : 0 < ka_min) (hkd_pos : 0 < kd_min) (t₀ dt tinj C : ℝ)
    (hdt : 0 ≤ dt) (htinj : 0 ≤ tinj) (hC : 0 ≤ C) (t_min t_max : ℝ)
    (x : Lp ℝ 2 (volume.restrict (biosensorRateBox ka_min ka_max kd_min kd_max))) :
    ⇑(biosensorForwardOp ka_min ka_max kd_min kd_max hka_pos hkd_pos t₀ dt tinj C hdt htinj hC
        t_min t_max x)
      =ᵐ[biosensorTimeMeasure t_min t_max]
      fun t ↦ biosensorResponse (biosensorRateBox ka_min ka_max kd_min kd_max)
        t₀ dt tinj t C x := by
  rw [biosensorForwardOp_def]
  exact (memLp_biosensorResponse hka_pos hkd_pos t₀ dt tinj C hdt htinj hC
    t_min t_max x).coeFn_toLp

/-- Non-vacuity witness on a positive compact rate box (`[1000, 10^7] × [10^-4, 1]`): the literal
ODE refutation holds, the repaired single-complex response satisfies the ODE, and the forward
operator `biosensorForwardOp` is non-zero on the constant unit rate-constant map. -/
theorem nonvacuity_biosensorModel :
    (¬ HasDerivAt (literalBiosensorResponse 1 1 1 1 0)
        (1 * 1 * (1 - literalBiosensorResponse 1 1 1 1 0 0) -
          1 * literalBiosensorResponse 1 1 1 1 0 0) 0) ∧
    (HasDerivAt (biosensorSingleResponse 1 1 1 1 0)
        (1 * 1 * (1 - biosensorSingleResponse 1 1 1 1 0 1) -
          1 * biosensorSingleResponse 1 1 1 1 0 1) 1) ∧
    (∃ x : Lp ℝ 2 (volume.restrict (biosensorRateBox 1000 (10 ^ 7) (1 / 10000) 1)),
      (x : ℝ × ℝ → ℝ) =ᵐ[volume.restrict (biosensorRateBox 1000 (10 ^ 7) (1 / 10000) 1)]
        (fun _ ↦ 1) ∧
      0 < biosensorEvalOp 1000 (10 ^ 7) (1 / 10000) 1 (by norm_num) (by norm_num)
        0 0 2 1 1 le_rfl (by norm_num) (by norm_num) x ∧
      biosensorForwardOp 1000 (10 ^ 7) (1 / 10000) 1 (by norm_num) (by norm_num)
        0 0 2 1 le_rfl (by norm_num) (by norm_num) 0 2 x ≠ 0) := by
  let Ω := biosensorRateBox (1000 : ℝ) (10 ^ 7) (1 / 10000) 1
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_rateBox _ _ _ _
  let x₁ : Lp ℝ 2 (volume.restrict Ω) := Lp.const 2 (volume.restrict Ω) 1
  have hx₁_ae : (x₁ : ℝ × ℝ → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ 1 :=
    Lp.coeFn_const 2 (volume.restrict Ω) 1
  have hdis := not_hasDerivAt_literalBiosensorResponse (Rmax := 1) (ka := 1) (kd := 1) (C := 1)
    (t₀ := 0) zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  have hode := hasDerivAt_biosensorSingleResponse (Rmax := 1) (ka := 1) (kd := 1) (C := 1)
    (t₀ := 0) (by norm_num) 1
  have heval_pos : ∀ t ∈ Set.Icc (1 : ℝ) 2,
      (1 / 4 : ℝ) * ((10 ^ 7 - 1000 : ℝ) * (1 - 1 / 10000)) ≤
        biosensorResponse Ω 0 0 2 t 1 x₁ := by
    intro t ht
    rw [biosensorResponse_congr_ae hx₁_ae, biosensorResponse_apply]
    have hlow : ∀ p ∈ Ω, (1 / 4 : ℝ) ≤ biosensorKernel 0 0 2 t 1 p.1 p.2 := by
      intro p hp
      rw [biosensorKernel_of_mem_Ioc (by linarith [ht.1]) (by linarith [ht.2])]
      have hka : (1000 : ℝ) ≤ p.1 := hp.1.1
      have hkd : p.2 ≤ 1 := hp.2.2
      have hkd_pos_p : 0 < p.2 := lt_of_lt_of_le (by norm_num) hp.2.1
      have hfrac : (1 / 2 : ℝ) ≤ p.1 * 1 / (p.2 + p.1 * 1) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hexp : Real.exp (-(p.2 + p.1 * 1) * (t - 0)) ≤ 1 / 2 := by
        have h1 : 1 ≤ (p.2 + p.1 * 1) * (t - 0) := by nlinarith [ht.1]
        have h2 : Real.exp (-(p.2 + p.1 * 1) * (t - 0)) ≤ Real.exp (-1) :=
          Real.exp_le_exp.mpr (by linarith)
        have h3 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        exact h2.trans h3
      nlinarith
    have hint_k : Integrable (fun p : ℝ × ℝ ↦ biosensorKernel 0 0 2 t 1 p.1 p.2 * 1)
        (volume.restrict Ω) := by
      have hint_x := integrableOn_biosensorKernel_mul (ka_min := 1000) (ka_max := 10 ^ 7)
        (kd_min := 1 / 10000) (kd_max := 1) (by norm_num) (by norm_num)
        (t₀ := 0) (dt := 0) (tinj := 2) (t := t) (C := 1) le_rfl (by norm_num) (by norm_num) x₁
      refine hint_x.congr_fun_ae ?_
      filter_upwards [hx₁_ae] with p hp
      rw [hp]
    have hae_k : (fun _ : ℝ × ℝ ↦ (1 / 4 : ℝ)) ≤ᵐ[volume.restrict Ω]
        fun p ↦ biosensorKernel 0 0 2 t 1 p.1 p.2 * 1 := by
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
      simpa using hlow p hp
    refine (integral_mono_ae (integrable_const _) hint_k hae_k).trans_eq' ?_
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
    have hvol : (volume Ω).toReal = (10 ^ 7 - 1000 : ℝ) * (1 - 1 / 10000) := by
      rw [show Ω = Set.Icc (1000 : ℝ) (10 ^ 7) ×ˢ Set.Icc (1 / 10000 : ℝ) 1 from rfl,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by norm_num)]
    rw [hvol]
    ring
  have heval1 : 0 < biosensorEvalOp 1000 (10 ^ 7) (1 / 10000) 1 (by norm_num) (by norm_num)
      0 0 2 1 1 le_rfl (by norm_num) (by norm_num) x₁ := by
    rw [biosensorEvalOp_apply]
    have hpos_c : 0 < (1 / 4 : ℝ) * ((10 ^ 7 - 1000 : ℝ) * (1 - 1 / 10000)) := by norm_num
    exact hpos_c.trans_le (heval_pos 1 ⟨le_rfl, by norm_num⟩)
  have hfop_ne : biosensorForwardOp 1000 (10 ^ 7) (1 / 10000) 1 (by norm_num) (by norm_num)
      0 0 2 1 le_rfl (by norm_num) (by norm_num) 0 2 x₁ ≠ 0 := by
    intro h0
    let μT := biosensorTimeMeasure 0 2
    let _ : IsFiniteMeasure μT := isFiniteMeasure_biosensorTimeMeasure 0 2
    have hae0 : (fun t ↦ biosensorResponse Ω 0 0 2 t 1 x₁) =ᵐ[μT] 0 := by
      have h1 := coeFn_biosensorForwardOp 1000 (10 ^ 7) (1 / 10000) 1 (by norm_num) (by norm_num)
        0 0 2 1 le_rfl (by norm_num) (by norm_num) 0 2 x₁
      exact h1.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 μT)
    have hae0' : ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 2 →
        biosensorResponse Ω 0 0 2 t 1 x₁ = 0 := by
      dsimp only [μT] at hae0
      rw [biosensorTimeMeasure_def] at hae0
      exact (ae_restrict_iff' measurableSet_Icc).mp hae0
    have hfalse : ∀ᵐ t ∂volume, t ∉ Set.Icc (1 : ℝ) 2 := by
      filter_upwards [hae0'] with t ht0 hmem
      have hsub : t ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hmem.1], hmem.2⟩
      have ht_zero : biosensorResponse Ω 0 0 2 t 1 x₁ = 0 := ht0 hsub
      have hpos_c : (0 : ℝ) < (1 / 4 : ℝ) * ((10 ^ 7 - 1000 : ℝ) * (1 - 1 / 10000)) := by
        norm_num
      linarith [heval_pos t hmem]
    have hvol0 : volume (Set.Icc (1 : ℝ) 2) = 0 := by
      rw [ae_iff] at hfalse
      simpa only [not_not, Set.ofPred_mem_eq] using hfalse
    rw [Real.volume_Icc] at hvol0
    norm_num at hvol0
  exact ⟨hdis, hode, x₁, hx₁_ae, heval1, hfop_ne⟩

end ContinuousIntegralModel

end Papers.arxiv_2201_09411
