/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fábio Natali, Giovana Alves, "Monotonicity
   of the period map for the equation $-\varphi''+\varphi-\varphi^{k}=0$", arXiv:2212.07561,
   https://arxiv.org/abs/2212.07561, DOI: https://doi.org/10.1007/s00605-024-01969-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07561.LinearizedRange
public import PaperLib.Analysis.ODE.Hill.OscillationBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Converse Variational Minimization for Positive Periodic Waves (Lemma 3.6)

Formalization of the converse part of Lemma 3.6 (`lemamin`, Section 3, lines 440 & 464) of
Giovana Alves and Fábio Natali, *Monotonicity of the period map for the equation
$-\varphi''+\varphi-\varphi^{k}=0$* (`arXiv:2212.07561`), proved under standard Lean axioms.

Given any strictly positive, non-constant periodic solution `φ` of `-φ'' + φ - φ^k = 0` (`1 < k`)
with least positive period `L` (necessarily `L > 2π / √(k - 1)`), its `L^{k+1}`-normalized
rescaling `u_φ` attains `minEnergyValue L k` (Eq. (3.9)) and the linearized quadratic form
`linearizedHillForm` is nonnegative on `H¹_per([0, L])` perturbations orthogonal to `φ^k`.

## Main declarations

* `Papers.«arxiv-2212.07561».lemamin_converse`: converse variational characterization and
  nonnegative second variation for positive non-constant periodic solutions.
* `Papers.«arxiv-2212.07561».lemamin`: complete forward-and-converse Lemma 3.6 (`lemamin`).

## Source correspondence

* `monot-per-map3-ip.tex`, Section 3 (lines 431–465):
  Lemma 3.6 (`lemamin`), Eq. (3.9), and Eq. (3.10) (using exact scaling
  `ψ = (2ν)^{1/(k-1)} u₀` and sharp period threshold `2π / √(k - 1)` documented in
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2212_07561

open _root_.ODE AddCircle HillOperator Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Real Topology

private lemma periodic_deriv_of_periodic {f : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by
  rw [← deriv_comp_add_const f L x, show (fun t ↦ f (t + L)) = f from funext hper]

private lemma strictMonoOn_posPeriodMap {k : ℝ} (hk : 1 < k) :
    StrictMonoOn (posPeriodMap k) (Set.Ioo (powerWaveMinEnergy k) 0) := by
  have hS := strictMonoOn_posOrbitParamS hk
  have hT := ODE.strictMonoOn_positiveOrbitTimeMap (μ := -1) (ε := -1) (q := k)
    (by linarith) (by linarith) (by norm_num)
  rw [posPeriodMap_def]
  exact hT.comp hS fun B hB ↦ posOrbitParamS_mem_Ioo hk hB

private lemma periodic_deriv_toLower {L : ℝ} [hL : Fact (0 < L)]
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f L) :
    (PeriodicH.toLower L (by decide : 1 ≤ 2) (PeriodicH.ofContDiffTwo L hf hper)).deriv 1 =
      AddCircle.liftRealL2 L
        (by simpa [iteratedDeriv_one] using hf.continuous_iteratedDeriv 1 (by norm_num))
        (periodic_deriv_of_periodic hper) := by
  have hder : (PeriodicH.toLower L (by decide : 1 ≤ 2)
      (PeriodicH.ofContDiffTwo L hf hper)).deriv 1 =
      (PeriodicH.ofContDiffTwo L hf hper).deriv 1 := by
    apply realL2ToCircleSobolev0_injective L; ext n
    rw [PeriodicH.deriv_of_le le_rfl, PeriodicH.deriv_of_le (by decide : 1 ≤ 2),
      coeff_realL2ToCircleSobolev0_periodicIterDeriv,
      coeff_realL2ToCircleSobolev0_periodicIterDeriv, PeriodicH.val_toLower]
  rw [hder, PeriodicH.deriv_one_ofContDiffTwo]

private lemma intervalIntegral_mul_nat_of_periodic {T : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hper : Function.Periodic g T) (m : ℕ) :
    ∫ x in (0 : ℝ)..((m : ℝ) * T), g x = (m : ℝ) * ∫ x in (0 : ℝ)..T, g x := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hsplit : ∫ x in (0 : ℝ)..((n : ℝ) * T + T), g x =
        (∫ x in (0 : ℝ)..((n : ℝ) * T), g x) + ∫ x in ((n : ℝ) * T)..((n : ℝ) * T + T), g x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable 0 ((n : ℝ) * T))
        (hg.intervalIntegrable ((n : ℝ) * T) ((n : ℝ) * T + T))).symm
    have hshift : ∫ x in ((n : ℝ) * T)..((n : ℝ) * T + T), g x = ∫ x in (0 : ℝ)..T, g x := by
      simpa [zero_add] using hper.intervalIntegral_add_eq ((n : ℝ) * T) 0
    push_cast
    rw [add_mul, one_mul, hsplit, ih, hshift]
    ring

private lemma intervalIntegral_comp_div_nat_of_periodic {T : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hper : Function.Periodic g T) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..((m : ℝ) * T), g (x / (m : ℝ)) = ∫ x in (0 : ℝ)..((m : ℝ) * T), g x := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hm).ne'
  rw [intervalIntegral.integral_comp_div g hm_ne, smul_eq_mul, zero_div,
    mul_div_cancel_left₀ _ hm_ne, intervalIntegral_mul_nat_of_periodic hg hper m]

private lemma energy_and_constraint_shift {L : ℝ} [hL : Fact (0 < L)] (k : ℝ)
    {g : ℝ → ℝ} (hg_cd : ContDiff ℝ 2 g) (hg_per : Function.Periodic g L) (r : ℝ) :
    let u := PeriodicH.toLower L (by decide : 1 ≤ 2) (PeriodicH.ofContDiffTwo L hg_cd hg_per)
    let g_s : ℝ → ℝ := fun x ↦ g (x + r)
    let hg_s_cd : ContDiff ℝ 2 g_s := hg_cd.comp (contDiff_id.add contDiff_const)
    let hg_s_per : Function.Periodic g_s L := fun x ↦ by
      dsimp only [g_s]; rw [add_right_comm]; exact hg_per (x + r)
    let u_s := PeriodicH.toLower L (by decide : 1 ≤ 2)
      (PeriodicH.ofContDiffTwo L hg_s_cd hg_s_per)
    powerConstraintInt L k u_s = powerConstraintInt L k u ∧
      energyFunctionalD L u_s = energyFunctionalD L u := by
  intro u g_s hg_s_cd hg_s_per u_s
  have hcmap_u : ∀ x : ℝ, u.toContinuousMap L le_rfl (x : AddCircle L) = g x := fun x ↦ by
    dsimp [u]
    rw [PeriodicH.toContinuousMap_toLower, PeriodicH.toContinuousMap_ofContDiffTwo]
  have hcmap_us : ∀ x : ℝ, u_s.toContinuousMap L le_rfl (x : AddCircle L) = g (x + r) :=
    fun x ↦ by
      dsimp [u_s]
      rw [PeriodicH.toContinuousMap_toLower, PeriodicH.toContinuousMap_ofContDiffTwo]
  have hcon : powerConstraintInt L k u_s = powerConstraintInt L k u := by
    rw [powerConstraintInt_eq_intervalIntegral, powerConstraintInt_eq_intervalIntegral]
    simp_rw [hcmap_u, hcmap_us]
    have hp : Function.Periodic (fun x ↦ |g x| ^ (k + 1)) L := fun x ↦ by simp [hg_per x]
    rw [intervalIntegral.integral_comp_add_right (fun x ↦ |g x| ^ (k + 1)) r, zero_add,
      add_comm L r]
    simpa [zero_add] using hp.intervalIntegral_add_eq r 0
  have hd_u : Continuous (_root_.deriv g) := by
    simpa [iteratedDeriv_one] using hg_cd.continuous_iteratedDeriv 1 (by norm_num)
  have hd_s : Continuous (_root_.deriv g_s) := by
    simpa [iteratedDeriv_one] using hg_s_cd.continuous_iteratedDeriv 1 (by norm_num)
  have hd_s_eq : ∀ x : ℝ, _root_.deriv g_s x = _root_.deriv g (x + r) := fun x ↦ by
    simpa [g_s] using deriv_comp_add_const g r x
  have hu_en : energyFunctionalD L u =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (_root_.deriv g x ^ 2 + g x ^ 2) :=
    energyFunctionalD_eq_integral_of_lifts L u hg_cd.continuous hg_per hd_u
      (periodic_deriv_of_periodic hg_per)
      (by dsimp [u]; rw [PeriodicH.val_toLower, PeriodicH.val_ofContDiffTwo])
      (periodic_deriv_toLower hg_cd hg_per)
  have hus_en : energyFunctionalD L u_s =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (_root_.deriv g_s x ^ 2 + g_s x ^ 2) :=
    energyFunctionalD_eq_integral_of_lifts L u_s hg_s_cd.continuous hg_s_per hd_s
      (periodic_deriv_of_periodic hg_s_per)
      (by dsimp [u_s]; rw [PeriodicH.val_toLower, PeriodicH.val_ofContDiffTwo])
      (periodic_deriv_toLower hg_s_cd hg_s_per)
  have hen : energyFunctionalD L u_s = energyFunctionalD L u := by
    rw [hus_en, hu_en]
    congr 1
    have hp : Function.Periodic (fun x ↦ _root_.deriv g x ^ 2 + g x ^ 2) L := fun x ↦ by
      simp [periodic_deriv_of_periodic hg_per x, hg_per x]
    calc
      ∫ x in (0 : ℝ)..L, (_root_.deriv g_s x ^ 2 + g_s x ^ 2)
        = ∫ x in (0 : ℝ)..L, (_root_.deriv g (x + r) ^ 2 + g (x + r) ^ 2) :=
            intervalIntegral.integral_congr fun x _ ↦ by simp [g_s, hd_s_eq x]
      _ = ∫ x in (0 : ℝ)..L, (_root_.deriv g x ^ 2 + g x ^ 2) := by
            rw [intervalIntegral.integral_comp_add_right
              (fun x ↦ _root_.deriv g x ^ 2 + g x ^ 2) r, zero_add, add_comm L r]
            simpa [zero_add] using hp.intervalIntegral_add_eq r 0
  exact ⟨hcon, hen⟩

/-- **Converse of Lemma 3.6 (`lemamin`)**: if `φ` is a strictly positive, non-constant periodic
solution of `-φ'' + φ - φ^k = 0` (`1 < k`) with least positive period `L`, then its
`L^{k+1}`-normalized rescaling attains `minEnergyValue L k` and `linearizedHillForm` is nonnegative
on `H¹_per([0, L])` perturbations orthogonal to `φ^k`. -/
theorem lemamin_converse {k L : ℝ} [hL : Fact (0 < L)] {φ : ℝ → ℝ} (hk : 1 < k)
    (hsol : IsPowerWaveSol k φ) (hpos : ∀ x : ℝ, 0 < φ x) (hper : IsLeastPosPeriod L φ)
    (hne : ∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) :
    let φH1 := PeriodicH.toLower L (by decide : 1 ≤ 2)
      (PeriodicH.ofContDiffTwo L hsol.contDiff hper.periodic)
    let cScale : ℝ := (powerConstraintInt L k φH1) ^ (-(1 / (k + 1)))
    let uφ : PeriodicH L 1 := cScale • φH1
    let hQ : Continuous (linearizedPotential k φ) := by
      rw [linearizedPotential_def]
      exact continuous_const.sub (continuous_const.mul
        (hsol.contDiff.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne'))
    let hperQ : Function.Periodic (linearizedPotential k φ) L := fun x ↦ by
      simp only [linearizedPotential_apply]; rw [hper.periodic x]
    powerConstraintInt L k uφ = 1 ∧
      energyFunctionalD L uφ = minEnergyValue L k ∧
      (∀ v : PeriodicH L 1,
        (∫ x in (0 : ℝ)..L, φ x ^ k * v.toContinuousMap L le_rfl (x : AddCircle L) = 0) →
        0 ≤ linearizedHillForm L k φ hQ hperQ v v) := by
  intro φH1 cScale uφ hQ hperQ
  have hclass_φ := posPeriodic_classification hk hsol hpos hL.out hper.periodic hne
  set Bφ := powerWaveEnergy k (φ 0) (_root_.deriv φ 0)
  have hBφ : Bφ ∈ Set.Ioo (powerWaveMinEnergy k) 0 := hclass_φ.1
  obtain ⟨x₀φ, hx₀φ⟩ := hclass_φ.2.2.1
  have hL_eq_Bφ : L = posPeriodMap k Bφ := (hclass_φ.2.2.2 L hper).1
  have hL_gt : 2 * Real.pi / Real.sqrt (k - 1) < L := by
    have him : L ∈ Set.Ioi (2 * Real.pi / Real.sqrt (k - 1)) := by
      rw [← image_posPeriodMap hk]
      exact ⟨Bφ, hBφ, hL_eq_Bφ.symm⟩
    exact him
  obtain ⟨hν_pos, u₀, hu₀_int, hu₀_en, hu_pos, _, hψ_sol, _, hψ_per, hψ_pos, h2nd_ψ⟩ :=
    lemamin_forward L hk
  set ν := minEnergyValue L k
  set u_abs := u₀.abs L
  set u_fn : ℝ → ℝ := fun x ↦ u_abs.toContinuousMap L le_rfl (x : AddCircle L)
  set ψ : ℝ → ℝ := fun x ↦ (2 * ν) ^ (1 / (k - 1)) * u_fn x
  have hu_abs_int : powerConstraintInt L k u_abs = 1 := by
    rw [powerConstraintInt_abs]; exact hu₀_int
  have hu_abs_en : energyFunctionalD L u_abs = ν := by
    refine le_antisymm ?_ (minEnergyValue_le L hu_abs_int)
    rw [← hu₀_en, energyFunctionalD_apply, energyFunctionalD_apply, PeriodicH.norm_val_abs]
    gcongr; exact PeriodicH.norm_deriv_abs_le L u₀
  have hα_pos : 0 < (2 * ν) ^ (1 / (k - 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hu_cd : ContDiff ℝ 2 u_fn := by
    have heq : u_fn = fun x ↦ ((2 * ν) ^ (1 / (k - 1)))⁻¹ * ψ x := by
      ext x; dsimp [ψ]; rw [inv_mul_cancel_left₀ hα_pos.ne']
    rw [heq]; exact contDiff_const.mul hψ_sol.contDiff
  have hu_per : Function.Periodic u_fn L := PeriodicH.periodic_toContinuousMap_coe L u_abs le_rfl
  have hψ_ne : ∃ x₁ x₂ : ℝ, ψ x₁ ≠ ψ x₂ := by
    by_contra hcon; push Not at hcon
    have hψ_const : ∀ x : ℝ, ψ x = ψ 0 := fun x ↦ hcon x 0
    have hdd0 : iteratedDeriv 2 ψ 0 = 0 := by
      have hfn : ψ = fun _ ↦ ψ 0 := funext hψ_const
      rw [hfn, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      simp
    have hode0 := hψ_sol.ode 0
    rw [hdd0, neg_zero, zero_add, sub_eq_zero] at hode0
    have hψ0_eq1 : ψ 0 = 1 := by
      have hpow : ψ 0 ^ (k - 1) = 1 := by
        have h1 : ψ 0 * ψ 0 ^ (k - 1) = ψ 0 * 1 := by
          have := Real.rpow_add_one (hψ_pos 0).ne' (k - 1)
          rw [sub_add_cancel] at this; linarith
        exact mul_left_cancel₀ (hψ_pos 0).ne' h1
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · have : ψ 0 ^ (k - 1) < 1 := Real.rpow_lt_one (hψ_pos 0).le hlt1 (by linarith)
        linarith
      · have : 1 < ψ 0 ^ (k - 1) := Real.one_lt_rpow hgt1 (by linarith)
        linarith
    have hψ_one : ∀ x : ℝ, ψ x = 1 := fun x ↦ (hψ_const x).trans hψ0_eq1
    let ω₀ : ℝ := 2 * Real.pi / L
    let v_fn : ℝ → ℝ := fun x ↦ Real.cos (ω₀ * x)
    have hv_cd : ContDiff ℝ 2 v_fn := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hv_per : Function.Periodic v_fn L := fun x ↦ by
      have hmul : ω₀ * (x + L) = ω₀ * x + 2 * Real.pi := by dsimp [ω₀]; field_simp [hL.out.ne']
      change Real.cos (ω₀ * (x + L)) = Real.cos (ω₀ * x); rw [hmul, Real.cos_add_two_pi]
    let v : PeriodicH L 1 :=
      PeriodicH.toLower L (by decide : 1 ≤ 2) (PeriodicH.ofContDiffTwo L hv_cd hv_per)
    have hv_cmap : ∀ x : ℝ, v.toContinuousMap L le_rfl (x : AddCircle L) = v_fn x := fun x ↦ by
      dsimp [v]; rw [PeriodicH.toContinuousMap_toLower, PeriodicH.toContinuousMap_ofContDiffTwo]
    have hv_orth :
        ∫ x in (0 : ℝ)..L, ψ x ^ k * v.toContinuousMap L le_rfl (x : AddCircle L) = 0 := by
      have hfn : (fun x : ℝ ↦ ψ x ^ k * v.toContinuousMap L le_rfl (x : AddCircle L)) =
          fun x ↦ Real.cos (ω₀ * x) := by
        ext x; rw [hv_cmap x, hψ_one x, Real.one_rpow, one_mul]
      rw [hfn]
      have hprim : ∀ x ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun t ↦ Real.sin (ω₀ * t) / ω₀) (Real.cos (ω₀ * x)) x := fun x _ ↦ by
        have h1 := ((Real.hasDerivAt_sin (ω₀ * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul ω₀)).div_const ω₀
        have hω₀ : ω₀ ≠ 0 := (div_pos (mul_pos zero_lt_two Real.pi_pos) hL.out).ne'
        refine h1.congr_deriv ?_
        field_simp [hω₀]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L)]
      have hmulL : ω₀ * L = 2 * Real.pi := by dsimp [ω₀]; field_simp [hL.out.ne']
      simp [hmulL]
    have h2v := h2nd_ψ v hv_orth
    have hd_v : Continuous (_root_.deriv v_fn) := by
      simpa [iteratedDeriv_one] using hv_cd.continuous_iteratedDeriv 1 (by norm_num)
    have hd_v_eq : ∀ x : ℝ, _root_.deriv v_fn x = -ω₀ * Real.sin (ω₀ * x) := fun x ↦ by
      have h1 := ((Real.hasDerivAt_cos (ω₀ * x)).comp x ((hasDerivAt_id x).const_mul ω₀)).deriv
      simp [v_fn, mul_comm, mul_neg]
    have hdd_v_eq : ∀ x : ℝ, _root_.deriv (_root_.deriv v_fn) x = -ω₀ ^ 2 * v_fn x := fun x ↦ by
      have hfn : _root_.deriv v_fn = fun t ↦ -ω₀ * Real.sin (ω₀ * t) := funext hd_v_eq
      rw [hfn]
      have h1 := (((Real.hasDerivAt_sin (ω₀ * x)).comp x
        ((hasDerivAt_id x).const_mul ω₀)).const_mul (-ω₀)).deriv
      have hcomp : (fun t ↦ -ω₀ * Real.sin (ω₀ * t)) =
          fun y ↦ -ω₀ * (Real.sin ∘ HMul.hMul ω₀) y := rfl
      rw [hcomp, h1]
      dsimp [v_fn]
      ring
    have hderiv_sq_int :
        ∫ x in (0 : ℝ)..L, _root_.deriv v_fn x ^ 2 = ω₀ ^ 2 * ∫ x in (0 : ℝ)..L, v_fn x ^ 2 := by
      have hd_diff : Differentiable ℝ (_root_.deriv v_fn) :=
        ((contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := v_fn)).mp hv_cd).2.2.differentiable
          one_ne_zero
      have hv_diff : Differentiable ℝ v_fn := hv_cd.differentiable (by decide)
      have hprod : ∀ x ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun t ↦ v_fn t * _root_.deriv v_fn t)
            (_root_.deriv v_fn x ^ 2 - ω₀ ^ 2 * v_fn x ^ 2) x := fun x _ ↦ by
        convert (hv_diff x).hasDerivAt.mul (hd_diff x).hasDerivAt using 1
        rw [hdd_v_eq x]; ring
      have hint_p : IntervalIntegrable
          (fun x ↦ _root_.deriv v_fn x ^ 2 - ω₀ ^ 2 * v_fn x ^ 2) volume 0 L :=
        ((hd_v.pow 2).sub (continuous_const.mul (hv_cd.continuous.pow 2))).intervalIntegrable 0 L
      have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hint_p
      have hv_L : v_fn L = v_fn 0 := by simpa using hv_per 0
      have hdv_L : _root_.deriv v_fn L = _root_.deriv v_fn 0 := by
        simpa using periodic_deriv_of_periodic hv_per 0
      have hf_int : IntervalIntegrable (fun x ↦ _root_.deriv v_fn x ^ 2) volume 0 L :=
        (hd_v.pow 2).intervalIntegrable 0 L
      have hg_int : IntervalIntegrable (fun x ↦ ω₀ ^ 2 * v_fn x ^ 2) volume 0 L :=
        ((continuous_const.mul (hv_cd.continuous.pow 2)).intervalIntegrable 0 L :
          IntervalIntegrable (fun x ↦ ω₀ ^ 2 * v_fn x ^ 2) volume 0 L)
      rw [hv_L, hdv_L, sub_self,
        intervalIntegral.integral_sub hf_int hg_int,
        intervalIntegral.integral_const_mul] at h0
      linarith
    have hv_val_sq : ‖v.val‖ ^ 2 = ∫ x in (0 : ℝ)..L, v_fn x ^ 2 := by
      have hval : v.val = AddCircle.liftRealL2 L hv_cd.continuous hv_per := by
        dsimp [v]; rw [PeriodicH.val_toLower, PeriodicH.val_ofContDiffTwo]
      rw [hval, AddCircle.norm_sq_liftRealL2]
    have hv_deriv_sq : ‖v.deriv 1‖ ^ 2 = ∫ x in (0 : ℝ)..L, _root_.deriv v_fn x ^ 2 := by
      rw [periodic_deriv_toLower hv_cd hv_per, AddCircle.norm_sq_liftRealL2]
    have hv_pot : ∫ x in (0 : ℝ)..L,
        ψ x ^ (k - 1) * v.toContinuousMap L le_rfl (x : AddCircle L) ^ 2 =
        ∫ x in (0 : ℝ)..L, v_fn x ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [hv_cmap x, hψ_one x, Real.one_rpow, one_mul]
    have hv_int_pos : 0 < ∫ x in (0 : ℝ)..L, v_fn x ^ 2 :=
      intervalIntegral.integral_pos hL.out (hv_cd.continuous.pow 2).continuousOn
        (fun x _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, hL.out.le⟩, by simp [v_fn]⟩
    have hω₀_sq_lt : ω₀ ^ 2 < k - 1 := by
      have hsqrt_pos : 0 < Real.sqrt (k - 1) := Real.sqrt_pos.mpr (by linarith)
      have h1 : ω₀ < Real.sqrt (k - 1) := by
        dsimp [ω₀]; exact (div_lt_iff₀ hL.out).2 ((div_lt_iff₀ hsqrt_pos).1 hL_gt |>.trans_eq
          (mul_comm _ _))
      calc
        ω₀ ^ 2 < Real.sqrt (k - 1) ^ 2 :=
          pow_lt_pow_left₀ h1 (div_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hL.out.le)
            two_ne_zero
        _ = k - 1 := Real.sq_sqrt (by linarith)
    rw [hv_deriv_sq, hderiv_sq_int, hv_val_sq, hv_pot] at h2v
    nlinarith
  have hclass_ψ := posPeriodic_classification hk hψ_sol hψ_pos hL.out hψ_per hψ_ne
  set Bψ := powerWaveEnergy k (ψ 0) (_root_.deriv ψ 0)
  have hBψ : Bψ ∈ Set.Ioo (powerWaveMinEnergy k) 0 := hclass_ψ.1
  have hper_ψ : IsLeastPosPeriod (posPeriodMap k Bψ) ψ := hclass_ψ.2.1
  obtain ⟨x₀ψ, hx₀ψ⟩ := hclass_ψ.2.2.1
  obtain ⟨m, hm1, hm_eq⟩ :=
    ODE.exists_nat_mul_eq_of_isLeastPosPeriod_of_periodic hper_ψ hL.out hψ_per
  have hm_eq_1 : m = 1 := by
    by_contra hm_ne
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (zero_lt_one.trans_le hm1)
    let w_fn : ℝ → ℝ := fun x ↦ u_fn (x / (m : ℝ))
    have hw_cd : ContDiff ℝ 2 w_fn := hu_cd.comp (contDiff_id.div_const (m : ℝ))
    have hu_per_T : Function.Periodic u_fn (posPeriodMap k Bψ) := fun x ↦ by
      have hψp := hper_ψ.periodic x
      have hu_eq : ∀ t, u_fn t = ((2 * ν) ^ (1 / (k - 1)))⁻¹ * ψ t := fun t ↦ by
        dsimp [ψ]; rw [inv_mul_cancel_left₀ hα_pos.ne']
      rw [hu_eq, hu_eq, hψp]
    have hw_per : Function.Periodic w_fn L := fun x ↦ by
      dsimp only [w_fn]
      rw [hm_eq, add_div, mul_div_cancel_left₀ _ hm_pos.ne']
      exact hu_per_T (x / (m : ℝ))
    let w : PeriodicH L 1 :=
      PeriodicH.toLower L (by decide : 1 ≤ 2) (PeriodicH.ofContDiffTwo L hw_cd hw_per)
    have hw_cmap : ∀ x : ℝ, w.toContinuousMap L le_rfl (x : AddCircle L) = w_fn x := fun x ↦ by
      dsimp [w]; rw [PeriodicH.toContinuousMap_toLower, PeriodicH.toContinuousMap_ofContDiffTwo]
    have hw_int : powerConstraintInt L k w = 1 := by
      rw [powerConstraintInt_eq_intervalIntegral]
      have h1 : ∫ x in (0 : ℝ)..L, |w.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1) =
          ∫ x in (0 : ℝ)..((m : ℝ) * posPeriodMap k Bψ), |u_fn (x / (m : ℝ))| ^ (k + 1) := by
        have h1a : ∫ x in (0 : ℝ)..L, |w.toContinuousMap L le_rfl (x : AddCircle L)| ^ (k + 1) =
            ∫ x in (0 : ℝ)..L, |u_fn (x / (m : ℝ))| ^ (k + 1) :=
          intervalIntegral.integral_congr fun x _ ↦ by simp [hw_cmap x, w_fn]
        exact h1a.trans (by rw [hm_eq])
      have hg_cont : Continuous (fun x ↦ |u_fn x| ^ (k + 1)) :=
        (continuous_abs.comp hu_cd.continuous).rpow_const fun _ ↦ Or.inr (by linarith)
      have hg_per : Function.Periodic (fun x ↦ |u_fn x| ^ (k + 1)) (posPeriodMap k Bψ) :=
        fun x ↦ congrArg (fun t ↦ |t| ^ (k + 1)) (hu_per_T x)
      rw [h1, intervalIntegral_comp_div_nat_of_periodic hg_cont hg_per hm1, ← hm_eq,
        ← powerConstraintInt_eq_intervalIntegral]
      exact hu_abs_int
    have hw_val_sq : ‖w.val‖ ^ 2 = ‖u_abs.val‖ ^ 2 := by
      have hval_w : w.val = AddCircle.liftRealL2 L hw_cd.continuous hw_per := by
        dsimp [w]; rw [PeriodicH.val_toLower, PeriodicH.val_ofContDiffTwo]
      have hval_u : u_abs.val = AddCircle.liftRealL2 L hu_cd.continuous hu_per :=
        (PeriodicH.liftRealL2_toContinuousMap L le_rfl u_abs).symm
      rw [hval_w, hval_u, AddCircle.norm_sq_liftRealL2, AddCircle.norm_sq_liftRealL2, hm_eq]
      exact intervalIntegral_comp_div_nat_of_periodic (hu_cd.continuous.pow 2)
        (fun x ↦ congrArg (· ^ 2) (hu_per_T x)) hm1
    have hd_u_cont : Continuous (_root_.deriv u_fn) := by
      simpa [iteratedDeriv_one] using hu_cd.continuous_iteratedDeriv 1 (by norm_num)
    have hd_w_eq : ∀ x : ℝ, _root_.deriv w_fn x = (m : ℝ)⁻¹ * _root_.deriv u_fn (x / (m : ℝ)) :=
      fun x ↦ by
        have h1 := ((hu_cd.differentiable (by decide) (x / (m : ℝ))).hasDerivAt.comp x
          ((hasDerivAt_id x).div_const (m : ℝ))).deriv
        simpa [w_fn, Function.comp_def, one_div, mul_comm] using h1
    have hd_w_sq : ‖w.deriv 1‖ ^ 2 =
        (m : ℝ)⁻¹ ^ 2 * ∫ x in (0 : ℝ)..L, _root_.deriv u_fn x ^ 2 := by
      rw [periodic_deriv_toLower hw_cd hw_per, AddCircle.norm_sq_liftRealL2]
      have h1 : ∫ x in (0 : ℝ)..L, _root_.deriv w_fn x ^ 2 =
          (m : ℝ)⁻¹ ^ 2 * ∫ x in (0 : ℝ)..((m : ℝ) * posPeriodMap k Bψ),
            _root_.deriv u_fn (x / (m : ℝ)) ^ 2 := by
        have h1a : ∫ x in (0 : ℝ)..L, _root_.deriv w_fn x ^ 2 =
            (m : ℝ)⁻¹ ^ 2 * ∫ x in (0 : ℝ)..L, _root_.deriv u_fn (x / (m : ℝ)) ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun x _ ↦ by rw [hd_w_eq x]; ring
        exact h1a.trans (by rw [hm_eq])
      have hcomp := intervalIntegral_comp_div_nat_of_periodic
        (g := fun y ↦ _root_.deriv u_fn y ^ 2) (hd_u_cont.pow 2)
        (fun x ↦ congrArg (· ^ 2) (periodic_deriv_of_periodic hu_per_T x)) hm1
      rw [h1, hcomp, ← hm_eq]
    have hu_deriv_sq : ‖u_abs.deriv 1‖ ^ 2 = ∫ x in (0 : ℝ)..L, _root_.deriv u_fn x ^ 2 := by
      have hu2_eq : u_abs = PeriodicH.toLower L (by decide : 1 ≤ 2)
          (PeriodicH.ofContDiffTwo L hu_cd hu_per) := by
        apply PeriodicH.toContinuousMap_injective L le_rfl
        ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
        rw [PeriodicH.toContinuousMap_toLower, PeriodicH.toContinuousMap_ofContDiffTwo]
      rw [hu2_eq, periodic_deriv_toLower hu_cd hu_per, AddCircle.norm_sq_liftRealL2]
    have hu_deriv_pos : 0 < ∫ x in (0 : ℝ)..L, _root_.deriv u_fn x ^ 2 := by
      refine intervalIntegral.integral_pos hL.out (hd_u_cont.pow 2).continuousOn
        (fun x _ ↦ sq_nonneg _) ?_
      obtain ⟨x₁, x₂, hne12⟩ := hψ_ne
      have hu_ne : ∃ t : ℝ, _root_.deriv u_fn t ≠ 0 := by
        by_contra h0; push Not at h0
        have hc := is_const_of_deriv_eq_zero (hu_cd.differentiable (by decide)) h0 x₁ x₂
        apply hne12
        dsimp [ψ]; rw [show u_fn x₁ = u_fn x₂ from hc]
      obtain ⟨t, ht⟩ := hu_ne
      let k₀ : ℤ := ⌊t / L⌋
      let t₀ : ℝ := t - k₀ * L
      have ht₀_mem : t₀ ∈ Set.Icc 0 L :=
        ⟨by linarith [(le_div_iff₀ hL.out).1 (Int.floor_le (t / L))],
         by linarith [(div_lt_iff₀ hL.out).1 (Int.lt_floor_add_one (t / L))]⟩
      have hdt₀ : _root_.deriv u_fn t₀ = _root_.deriv u_fn t := by
        have hp := (periodic_deriv_of_periodic hu_per).int_mul k₀ t₀
        rw [show t₀ + (k₀ : ℝ) * L = t by dsimp [t₀]; ring] at hp
        exact hp.symm
      exact ⟨t₀, ht₀_mem, sq_pos_of_ne_zero (by rw [hdt₀]; exact ht)⟩
    have hm_inv_lt : (m : ℝ)⁻¹ ^ 2 < 1 := by
      have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le one_lt_two hm2)
      have hinv_lt : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm_gt1
      exact (pow_lt_one₀ (inv_nonneg.2 hm_pos.le) hinv_lt two_ne_zero)
    have hlt_en : energyFunctionalD L w < ν := by
      rw [← hu_abs_en, energyFunctionalD_apply, energyFunctionalD_apply, hw_val_sq, hd_w_sq,
        hu_deriv_sq]
      nlinarith
    exact absurd (minEnergyValue_le L hw_int) (not_le.2 hlt_en)
  have hper_eq : posPeriodMap k Bψ = posPeriodMap k Bφ := by
    rw [← hL_eq_Bφ, hm_eq, hm_eq_1, Nat.cast_one, one_mul]
  have hB_eq : Bψ = Bφ := (strictMonoOn_posPeriodMap hk).injOn hBψ hBφ hper_eq
  let r : ℝ := x₀φ - x₀ψ
  have hφ_shift : ∀ x : ℝ, φ x = ψ (x + r) := fun x ↦ by
    rw [hx₀φ x, ← hB_eq, hx₀ψ (x + r)]
    congr 1; dsimp [r]; ring
  have hu_shift_cd : ContDiff ℝ 2 (fun x ↦ u_fn (x + r)) :=
    hu_cd.comp (contDiff_id.add contDiff_const)
  have hu_shift_per : Function.Periodic (fun x ↦ u_fn (x + r)) L := fun x ↦ by
    dsimp only; rw [add_right_comm]; exact hu_per (x + r)
  let u_s := PeriodicH.toLower L (by decide : 1 ≤ 2)
    (PeriodicH.ofContDiffTwo L hu_shift_cd hu_shift_per)
  have hu_abs_eq_toLower : u_abs = PeriodicH.toLower L (by decide : 1 ≤ 2)
      (PeriodicH.ofContDiffTwo L hu_cd hu_per) := by
    apply PeriodicH.toContinuousMap_injective L le_rfl
    ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [PeriodicH.toContinuousMap_toLower, PeriodicH.toContinuousMap_ofContDiffTwo]
  have hshift_ec := energy_and_constraint_shift k hu_cd hu_per r
  rw [← hu_abs_eq_toLower] at hshift_ec
  have hu_s_int : powerConstraintInt L k u_s = 1 := hshift_ec.1.trans hu_abs_int
  have hu_s_en : energyFunctionalD L u_s = ν := hshift_ec.2.trans hu_abs_en
  have hφ_scale : φH1 = (2 * ν) ^ (1 / (k - 1)) • u_s := by
    apply PeriodicH.toContinuousMap_injective L le_rfl
    ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    dsimp [φH1, u_s]
    rw [PeriodicH.toContinuousMap_toLower, PeriodicH.toContinuousMap_ofContDiffTwo,
      PeriodicH.toContinuousMap_toLower, PeriodicH.toContinuousMap_ofContDiffTwo]
    exact hφ_shift x
  have hcNorm_eq : powerConstraintInt L k φH1 = ((2 * ν) ^ (1 / (k - 1))) ^ (k + 1) := by
    rw [hφ_scale, powerConstraintInt_smul, abs_of_pos hα_pos, hu_s_int, mul_one]
  have hcScale_eq : cScale = ((2 * ν) ^ (1 / (k - 1)))⁻¹ := by
    dsimp [cScale]
    rw [hcNorm_eq, ← Real.rpow_mul hα_pos.le, mul_neg, mul_one_div,
      div_self (by linarith : k + 1 ≠ 0), Real.rpow_neg_one]
  have huφ_eq : uφ = u_s := by
    dsimp [uφ]; rw [hcScale_eq, hφ_scale, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
  have huφ_int : powerConstraintInt L k uφ = 1 := huφ_eq ▸ hu_s_int
  have huφ_en : energyFunctionalD L uφ = minEnergyValue L k := huφ_eq ▸ hu_s_en
  obtain ⟨_, _, _, _, _, _, _, _, h2nd_res⟩ := minimizer_abs_smooth_sol L hk huφ_int huφ_en
  have hcScale_pos : 0 < cScale := by rw [hcScale_eq]; exact inv_pos.2 hα_pos
  have huφ_abs : uφ.abs L = uφ := by
    apply PeriodicH.toContinuousMap_injective L le_rfl
    ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [PeriodicH.toContinuousMap_abs]
    have hval : uφ.toContinuousMap L le_rfl (x : AddCircle L) = cScale * φ x := by
      dsimp [uφ, φH1]
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, PeriodicH.toContinuousMap_toLower,
        PeriodicH.toContinuousMap_ofContDiffTwo]
    rw [hval, abs_of_pos (mul_pos hcScale_pos (hpos x))]
  have hscale_back : ∀ x : ℝ,
      (2 * ν) ^ (1 / (k - 1)) * (uφ.abs L).toContinuousMap L le_rfl (x : AddCircle L) = φ x :=
    fun x ↦ by
      rw [huφ_abs]
      dsimp [uφ, φH1]
      rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, PeriodicH.toContinuousMap_toLower,
        PeriodicH.toContinuousMap_ofContDiffTwo, hcScale_eq, ← mul_assoc,
        mul_inv_cancel₀ hα_pos.ne', one_mul]
  refine ⟨huφ_int, huφ_en, fun v hv_orth ↦ ?_⟩
  have hv_orth' : ∫ x in (0 : ℝ)..L,
      ((2 * ν) ^ (1 / (k - 1)) * (uφ.abs L).toContinuousMap L le_rfl (x : AddCircle L)) ^ k *
        v.toContinuousMap L le_rfl (x : AddCircle L) = 0 := by
    convert hv_orth using 2
    ext x; rw [hscale_back x]
  have h2_v := h2nd_res v hv_orth'
  have heq_pot : ∫ x in (0 : ℝ)..L,
      ((2 * ν) ^ (1 / (k - 1)) * (uφ.abs L).toContinuousMap L le_rfl (x : AddCircle L)) ^ (k - 1) *
        (v.toContinuousMap L le_rfl (x : AddCircle L)) ^ 2 =
      ∫ x in (0 : ℝ)..L, φ x ^ (k - 1) * (v.toContinuousMap L le_rfl (x : AddCircle L)) ^ 2 :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [hscale_back x]
  rw [heq_pot] at h2_v
  have hform : linearizedHillForm L k φ hQ hperQ v v =
      ‖v.deriv 1‖ ^ 2 + ‖v.val‖ ^ 2 -
        k * ∫ x in (0 : ℝ)..L,
          φ x ^ (k - 1) * (v.toContinuousMap L le_rfl (x : AddCircle L)) ^ 2 := by
    let v_fn : ℝ → ℝ := fun x ↦ v.toContinuousMap L le_rfl (x : AddCircle L)
    have hv_cont : Continuous v_fn :=
      (v.toContinuousMap L le_rfl).continuous.comp (AddCircle.continuous_mk' L)
    have hv_per : Function.Periodic v_fn L := PeriodicH.periodic_toContinuousMap_coe L v le_rfl
    have hv_val : v.val = AddCircle.liftRealL2 L hv_cont hv_per :=
      (PeriodicH.liftRealL2_toContinuousMap L le_rfl v).symm
    have hmul_val :
        AddCircle.mulContL2 L (AddCircle.liftContinuous L hQ hperQ) v.val =
          AddCircle.liftRealL2 L (hQ.mul hv_cont)
            (fun x ↦ by
              change linearizedPotential k φ (x + L) * v_fn (x + L) =
                linearizedPotential k φ x * v_fn x
              rw [hperQ x, hv_per x]) := by
      rw [hv_val, AddCircle.mulContL2_liftRealL2]
      congr 1
      ext x
      simp [AddCircle.liftContinuous_coe]
    have hpot : ⟪AddCircle.mulContL2 L (AddCircle.liftContinuous L hQ hperQ) v.val, v.val⟫_ℝ =
        ∫ x in (0 : ℝ)..L, (linearizedPotential k φ x * v_fn x) * v_fn x := by
      conv_lhs => rw [hmul_val, hv_val]
      exact AddCircle.inner_liftRealL2 L (hQ.mul hv_cont) _ hv_cont hv_per
    have hnorm_v : ‖v.val‖ ^ 2 = ∫ x in (0 : ℝ)..L, v_fn x ^ 2 := by
      rw [hv_val, AddCircle.norm_sq_liftRealL2]
    have hk_cont : Continuous (fun x ↦ k * (φ x ^ (k - 1) * v_fn x ^ 2)) :=
      continuous_const.mul
        ((hsol.contDiff.continuous.rpow_const fun x ↦ Or.inl (hpos x).ne').mul (hv_cont.pow 2))
    have hfn : (fun x : ℝ ↦ (linearizedPotential k φ x * v_fn x) * v_fn x) =
        fun x : ℝ ↦ v_fn x ^ 2 - k * (φ x ^ (k - 1) * v_fn x ^ 2) := by
      ext x; simp only [linearizedPotential_apply]; ring
    rw [linearizedHillForm_apply, HillOperator.hillForm_apply, real_inner_self_eq_norm_sq, hpot,
      hfn, intervalIntegral.integral_sub (f := fun x ↦ v_fn x ^ 2)
        ((hv_cont.pow 2).intervalIntegrable 0 L)
        (hk_cont.intervalIntegrable 0 L),
      intervalIntegral.integral_const_mul, ← hnorm_v]
    dsimp only [v_fn]; ring
  rw [hform]
  exact h2_v

/-- **Full Lemma 3.6 (`lemamin`)**: combines constrained minimization existence, positivity,
and `C^∞` smoothness (`lemamin_forward`, `contDiff_infty_of_isPowerWaveSol_of_pos`) with the
converse attainment and second-variation nonnegativity for any positive non-constant periodic
solution of `-φ'' + φ - φ^k = 0` (`lemamin_converse`; note any positive `IsPowerWaveSol k φ` is
also automatically `C^∞` by `contDiff_infty_of_isPowerWaveSol_of_pos`). -/
theorem lemamin {k L : ℝ} [hL : Fact (0 < L)] (hk : 1 < k) :
    (0 < minEnergyValue L k ∧
      ∃ u₀ : PeriodicH L 1,
        powerConstraintInt L k u₀ = 1 ∧
        energyFunctionalD L u₀ = minEnergyValue L k ∧
        let u_abs := u₀.abs L
        let u_fn : ℝ → ℝ := fun x ↦ u_abs.toContinuousMap L le_rfl (x : AddCircle L)
        let ν : ℝ := minEnergyValue L k
        let ψ : ℝ → ℝ := fun x ↦ (2 * ν) ^ (1 / (k - 1)) * u_fn x
        (∀ x : ℝ, 0 < u_fn x) ∧
        ContDiff ℝ ∞ u_fn ∧
        IsPowerWaveSol k ψ ∧
        ContDiff ℝ ∞ ψ ∧
        Function.Periodic ψ L ∧
        (∀ x : ℝ, 0 < ψ x)) ∧
    (∀ {φ : ℝ → ℝ} (hsol : IsPowerWaveSol k φ), (∀ x : ℝ, 0 < φ x) →
      ∀ (hper : IsLeastPosPeriod L φ), (∃ x₁ x₂ : ℝ, φ x₁ ≠ φ x₂) →
      let φH1 := PeriodicH.toLower L (by decide : 1 ≤ 2)
        (PeriodicH.ofContDiffTwo L hsol.contDiff hper.periodic)
      let uφ : PeriodicH L 1 := (powerConstraintInt L k φH1) ^ (-(1 / (k + 1))) • φH1
      powerConstraintInt L k uφ = 1 ∧ energyFunctionalD L uφ = minEnergyValue L k) := by
  refine ⟨?_, fun hsol hpos hper hne ↦ ?_⟩
  · obtain ⟨hpos, u₀, hu_int, hu_en, h1, h2, h3, h4, h5, h6, _⟩ := lemamin_forward L hk
    exact ⟨hpos, u₀, hu_int, hu_en, h1, h2, h3, h4, h5, h6⟩
  · exact ⟨(lemamin_converse hk hsol hpos hper hne).1,
      (lemamin_converse hk hsol hpos hper hne).2.1⟩

end Papers.arxiv_2212_07561
