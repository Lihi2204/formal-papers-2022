module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Eriksson, Jonatan Werpers, David
   Niemelä, Niklas Wik, Valter Zethrin, Ken Mattsson, "Boundary and interface methods for energy
   stable finite difference discretizations of the dynamic beam equation", arXiv:2210.13131,
   https://arxiv.org/abs/2210.13131, DOI: https://doi.org/10.1016/j.jcp.2023.111907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2210_13131.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuous Dynamic Beam Energy Analysis and Standing-Wave Solutions

Continuous energy estimates, boundary and interface conservation theorems, and analytical
standing-wave solutions for the homogeneous and piecewise homogeneous Euler--Bernoulli
dynamic beam equations.

## Main declarations

- **Spacetime mixed-partial and parametric integral calculus**:
  `hasDerivAt_spaceDeriv_time`, `hasDerivAt_timeDeriv_time`, `hasDerivAt_spaceDeriv_space`,
  `hasDerivAt_mixedTimeSpaceDeriv_space`, `hasDerivAt_integral_of_continuousOn`,
  `integral_timeDeriv_mul_spaceDeriv4`.
- **Homogeneous continuous energy method**:
  `hasDerivAt_contHomogEnergy`, `hasDerivAt_contHomogEnergy_zero_clamped`,
  `contHomogEnergy_eq_of_clamped`, `hasDerivAt_contHomogEnergy_zero_free`,
  `contHomogEnergy_eq_of_free`, `hasDerivAt_contHomogEnergy_zero_mixed`,
  `contHomogEnergy_eq_of_mixed`.
- **Piecewise homogeneous continuous energy method**:
  `hasDerivAt_contPiecewiseEnergy`, `hasDerivAt_contPiecewiseEnergy_of_interface`,
  `hasDerivAt_contPiecewiseEnergy_zero`, `contPiecewiseEnergy_eq_of_bc_and_interface`,
  `hasDerivAt_contPiecewiseEnergy_zero_periodic`,
  `contPiecewiseEnergy_eq_of_periodic_and_interface`,
  `piecewiseEnergy_deriv_ne_singleFlux_counterexample`.
- **Standing-wave analytical solutions**:
  `standingWaveTime`, `standingWaveSpace`, `standingWave`,
  `isHomogBeamSol_standingWave`, `clamped_standingWave_freq_eq`,
  `free_standingWave_freq_eq`, `exists_clamped_root_Ioo`,
  `hasClampedBC_standingWave_of_freq_eq`, `hasFreeBC_standingWave_of_freq_eq`,
  `exists_clamped_standingWave`, `exists_free_standingWave`,
  `piecewise_ring_freq_matching`, `clampedStandingWave_printedSign_not_hasClampedBC`.

## Source correspondence

- `report.tex` (`arXiv:2210.13131v1`):
  - Section `\label{sec: hom_beam}` (`\label{eq: cont_en_est}`, `\label{eq: cont_BC}`):
    `hasDerivAt_contHomogEnergy`, `hasDerivAt_contHomogEnergy_zero_clamped`,
    `contHomogEnergy_eq_of_clamped`, `hasDerivAt_contHomogEnergy_zero_free`,
    `contHomogEnergy_eq_of_free`, `hasDerivAt_contHomogEnergy_zero_mixed`,
    `contHomogEnergy_eq_of_mixed`.
  - Section `\label{sec: p_hom_beam}` (`\label{eq: cont_piece_system}`,
    `\label{eq: cont_system_enest}`, `\label{eq: cont_distcont_energy}`,
    `\label{eq: cont_int_cond}`):
    `hasDerivAt_contPiecewiseEnergy`, `hasDerivAt_contPiecewiseEnergy_zero`,
    `contPiecewiseEnergy_eq_of_bc_and_interface`,
    `piecewiseEnergy_deriv_ne_singleFlux_counterexample`.
  - Section `\label{sec: num_exp}` (`\label{eq: an_sol_form}`) and Appendix
    `\label{appendix: an_sols}` (`\label{tbl: hom_params}`, `\label{tbl: inhom_params}`):
    `standingWaveTime`, `standingWaveSpace`, `standingWave`, `isHomogBeamSol_standingWave`,
    `clamped_standingWave_freq_eq`, `free_standingWave_freq_eq`, `exists_clamped_root_Ioo`,
    `piecewise_ring_freq_matching`, `clampedStandingWave_printedSign_not_hasClampedBC`.

## Formalization notes

1. Section `\label{sec: p_hom_beam}` displays the piecewise continuous energy time
   derivative (`\label{eq: cont_system_enest}`) without the factor of `2` required by the
   quadratic energy definition `\label{eq: cont_distcont_energy}`; formalized in
   `piecewiseEnergy_deriv_ne_singleFlux_counterexample` and corrected in
   `hasDerivAt_contPiecewiseEnergy`.
2. Appendix `\label{appendix: an_sols}` Table `\label{tbl: hom_params}` prints swapped signs
   for the clamped coefficients `A_3` and `A_4`, which do not vanish at the right endpoint;
   formalized in `clampedStandingWave_printedSign_not_hasClampedBC` and repaired in
   `hasClampedBC_standingWave_of_freq_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13131

open scoped Topology Interval

/-! ### Spacetime Mixed-Partial Calculus and Parametric Integrals -/

section SpacetimeCalculus

private noncomputable def iterDx : ℕ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | 0, G, p => G p
  | k + 1, G, p => fderiv ℝ (iterDx k G) p (1, 0)

private noncomputable def dtF (u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (Function.uncurry u) p (0, 1)

private lemma contDiffAt_iterDx {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {n k : ℕ}
    (hG : ContDiffAt ℝ n G p) (hk : k ≤ n) : ContDiffAt ℝ (n - k : ℕ) (iterDx k G) p := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    have hle : ((n - (k + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ (n - k : ℕ) := by norm_cast; omega
    exact ((ih (Nat.le_of_succ_le hk)).fderiv_right hle).clm_apply contDiffAt_const

private lemma contDiffAt_dtF {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) p) : ContDiffAt ℝ 3 (dtF u) p :=
  (hu.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const

private lemma diffAt_iterDx {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (n : ℕ) {k : ℕ}
    (hG : ContDiffAt ℝ n G p) (hk : k + 1 ≤ n) : DifferentiableAt ℝ (iterDx k G) p := by
  have hne : n - k ≠ 0 := by omega
  exact (contDiffAt_iterDx (n := n) hG (Nat.le_of_succ_le hk)).differentiableAt
    (by exact_mod_cast hne)

private lemma hasDerivAt_first_slice {G : ℝ × ℝ → ℝ} {x t : ℝ} (hG : DifferentiableAt ℝ G (x, t)) :
    HasDerivAt (fun y ↦ G (y, t)) (fderiv ℝ G (x, t) (1, 0)) x :=
  hG.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

private lemma hasDerivAt_second_slice {G : ℝ × ℝ → ℝ} {x t : ℝ}
    (hG : DifferentiableAt ℝ G (x, t)) :
    HasDerivAt (fun s ↦ G (x, s)) (fderiv ℝ G (x, t) (0, 1)) t :=
  hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

private lemma eventually_space {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (x, t)) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 4 (Function.uncurry u) (y, t) :=
  ((continuousAt_id.prodMk continuousAt_const).tendsto) (hu.eventually (by simp))

private lemma eventually_time {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (x, t)) :
    ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 4 (Function.uncurry u) (x, s) :=
  ((continuousAt_const.prodMk continuousAt_id).tendsto) (hu.eventually (by simp))

private lemma spaceDeriv_eq_iterDx {u : ℝ → ℝ → ℝ} {x t : ℝ} {k : ℕ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (x, t)) (hk : k ≤ 4) :
    spaceDeriv k u x t = iterDx k (Function.uncurry u) (x, t) := by
  induction k generalizing x with
  | zero => simp [spaceDeriv_apply, iterDx]
  | succ k ih =>
    have hev : (fun y ↦ spaceDeriv k u y t) =ᶠ[𝓝 x]
        (fun y ↦ iterDx k (Function.uncurry u) (y, t)) :=
      (eventually_space hu).mono fun y hy ↦ ih hy (Nat.le_of_succ_le hk)
    rw [spaceDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_first_slice (diffAt_iterDx 4 (k := k) hu (by omega))).deriv

private lemma mixedTimeSpaceDeriv_eq_iterDx {u : ℝ → ℝ → ℝ} {x t : ℝ} {k : ℕ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (x, t)) (hk : k ≤ 3) :
    mixedTimeSpaceDeriv k u x t = iterDx k (dtF u) (x, t) := by
  induction k generalizing x with
  | zero =>
    rw [mixedTimeSpaceDeriv_zero, timeDeriv_apply]
    exact (hasDerivAt_second_slice (hu.differentiableAt (by norm_num))).deriv
  | succ k ih =>
    have hev : (fun y ↦ mixedTimeSpaceDeriv k u y t) =ᶠ[𝓝 x]
        (fun y ↦ iterDx k (dtF u) (y, t)) :=
      (eventually_space hu).mono fun y hy ↦ ih hy (Nat.le_of_succ_le hk)
    rw [mixedTimeSpaceDeriv_succ, hev.deriv_eq]
    exact (hasDerivAt_first_slice (diffAt_iterDx 3 (k := k) (contDiffAt_dtF hu) (by omega))).deriv

private lemma fderiv_clm_apply_const {G : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {p v w : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G p) : fderiv ℝ (fun q ↦ G q v) p w = fderiv ℝ G p w v := by
  have h1 : HasFDerivAt (fun q ↦ G q v) ((fderiv ℝ G p).flip v) p := by
    simpa using (hG.hasFDerivAt.clm_apply (hasFDerivAt_const v p))
  exact congr_fun (congr_arg DFunLike.coe h1.fderiv) w

private lemma iterDx_dtF_eq_fderiv {u : ℝ → ℝ → ℝ} {p : ℝ × ℝ} {k : ℕ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) p) (hk : k ≤ 2) :
    iterDx k (dtF u) p = fderiv ℝ (iterDx k (Function.uncurry u)) p (0, 1) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have hev : iterDx k (dtF u) =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ (iterDx k (Function.uncurry u)) q (0, 1) :=
      (hu.eventually (by simp)).mono fun q hq ↦ ih hq (Nat.le_of_succ_le hk)
    have h2 : 2 ≤ 4 - k := by omega
    have hdxk2 : ContDiffAt ℝ 2 (iterDx k (Function.uncurry u)) p :=
      (contDiffAt_iterDx (n := 4) hu (by omega)).of_le (by exact_mod_cast h2)
    have hfdiff := (hdxk2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsym := (hdxk2.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
    dsimp only [iterDx]
    rw [hev.fderiv_eq, fderiv_clm_apply_const hfdiff, hsym, ← fderiv_clm_apply_const hfdiff]

private lemma hasDerivAt_timeDeriv_time_at {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (x, t)) :
    HasDerivAt (fun s ↦ timeDeriv u x s) (timeDeriv2 u x t) t := by
  have hus : ContDiffAt ℝ 4 (u x) t := hu.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hder : DifferentiableAt ℝ (deriv (u x)) t := by
    have hclm := (hus.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    have heq : (fun s ↦ fderiv ℝ (u x) s 1) = deriv (u x) := by
      ext s; rw [← toSpanSingleton_deriv]; simp
    exact heq ▸ hclm.differentiableAt (by norm_num)
  have hd : HasDerivAt (deriv (u x)) (iteratedDeriv 2 (u x) t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hder.hasDerivAt
  simpa only [timeDeriv_apply, timeDeriv2_apply] using hd

private lemma timeDeriv2_eq_fderiv_dtF {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 4 (Function.uncurry u) (x, t)) :
    timeDeriv2 u x t = fderiv ℝ (dtF u) (x, t) (0, 1) := by
  have hev : (fun s ↦ timeDeriv u x s) =ᶠ[𝓝 t] (fun s ↦ dtF u (x, s)) :=
    (eventually_time hu).mono fun s hs ↦ by
      dsimp only; rw [timeDeriv_apply]
      exact (hasDerivAt_second_slice (hs.differentiableAt (by norm_num))).deriv
  have hdiff := (contDiffAt_dtF hu).differentiableAt (by norm_num)
  exact (hasDerivAt_timeDeriv_time_at hu).unique
    ((hasDerivAt_second_slice hdiff).congr_of_eventuallyEq hev)

/-- Schwarz mixed-partial time derivative for `spaceDeriv k u` (`k ≤ 2`) under
`IsBeamSmoothOn`. -/
theorem hasDerivAt_spaceDeriv_time {xL xR : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBeamSmoothOn xL xR I u) {x t : ℝ} (hx : x ∈ Set.Icc xL xR) (ht : t ∈ I)
    {k : ℕ} (hk : k ≤ 2) :
    HasDerivAt (fun s ↦ spaceDeriv k u x s) (mixedTimeSpaceDeriv k u x t) t := by
  have hpt := (isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht
  have hev : (fun s ↦ iterDx k (Function.uncurry u) (x, s)) =ᶠ[𝓝 t]
      (fun s ↦ spaceDeriv k u x s) :=
    (eventually_time hpt).mono fun s hs ↦ (spaceDeriv_eq_iterDx hs (by omega)).symm
  rw [mixedTimeSpaceDeriv_eq_iterDx hpt (by omega), iterDx_dtF_eq_fderiv hpt hk]
  exact (hasDerivAt_second_slice (diffAt_iterDx 4 (k := k) hpt (by omega))).congr_of_eventuallyEq
    hev.symm

/-- Time derivative of `timeDeriv u x ·` is `timeDeriv2 u x t` under `IsBeamSmoothOn`. -/
theorem hasDerivAt_timeDeriv_time {xL xR : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBeamSmoothOn xL xR I u) {x t : ℝ} (hx : x ∈ Set.Icc xL xR) (ht : t ∈ I) :
    HasDerivAt (fun s ↦ timeDeriv u x s) (timeDeriv2 u x t) t :=
  hasDerivAt_timeDeriv_time_at ((isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht)

/-- Spatial derivative of `spaceDeriv k u · t` (`k ≤ 3`) is `spaceDeriv (k + 1) u x t`
under `IsBeamSmoothOn`. -/
theorem hasDerivAt_spaceDeriv_space {xL xR : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBeamSmoothOn xL xR I u) {x t : ℝ} (hx : x ∈ Set.Icc xL xR) (ht : t ∈ I)
    {k : ℕ} (hk : k ≤ 3) :
    HasDerivAt (fun y ↦ spaceDeriv k u y t) (spaceDeriv (k + 1) u x t) x := by
  have hpt := (isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht
  have hev : (fun y ↦ iterDx k (Function.uncurry u) (y, t)) =ᶠ[𝓝 x]
      (fun y ↦ spaceDeriv k u y t) :=
    (eventually_space hpt).mono fun y hy ↦ (spaceDeriv_eq_iterDx hy (by omega)).symm
  rw [spaceDeriv_eq_iterDx hpt (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk))]
  exact (hasDerivAt_first_slice (diffAt_iterDx 4 (k := k) hpt (by omega))).congr_of_eventuallyEq
    hev.symm

/-- Spatial derivative of `mixedTimeSpaceDeriv k u · t` (`k ≤ 2`) is
`mixedTimeSpaceDeriv (k + 1) u x t` under `IsBeamSmoothOn`. -/
theorem hasDerivAt_mixedTimeSpaceDeriv_space {xL xR : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBeamSmoothOn xL xR I u) {x t : ℝ} (hx : x ∈ Set.Icc xL xR) (ht : t ∈ I)
    {k : ℕ} (hk : k ≤ 2) :
    HasDerivAt (fun y ↦ mixedTimeSpaceDeriv k u y t) (mixedTimeSpaceDeriv (k + 1) u x t) x := by
  have hpt := (isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht
  have hev : (fun y ↦ iterDx k (dtF u) (y, t)) =ᶠ[𝓝 x]
      (fun y ↦ mixedTimeSpaceDeriv k u y t) :=
    (eventually_space hpt).mono fun y hy ↦ (mixedTimeSpaceDeriv_eq_iterDx hy (by omega)).symm
  rw [mixedTimeSpaceDeriv_eq_iterDx hpt (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk))]
  exact (hasDerivAt_first_slice
    (diffAt_iterDx 3 (k := k) (contDiffAt_dtF hpt) (by omega))).congr_of_eventuallyEq hev.symm

private lemma continuousOn_swapped_of_eq {xL xR : ℝ} {I : Set ℝ}
    {f : ℝ → ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (heq : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ I, f t x = g (x, t))
    (hgc : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ I, ContinuousAt g (x, t)) :
    ContinuousOn (Function.uncurry f) (I ×ˢ Set.Icc xL xR) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ g (p.2, p.1)) (I ×ˢ Set.Icc xL xR) :=
    fun p hp ↦ (hgc p.2 hp.2 p.1 hp.1).comp (f := Prod.swap)
      (continuous_swap.continuousAt (x := p)) |>.continuousWithinAt
  exact hcont.congr fun p hp ↦ heq p.2 hp.2 p.1 hp.1

private lemma continuousOn_timeDeriv_prod {xL xR : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBeamSmoothOn xL xR I u) :
    ContinuousOn (Function.uncurry fun t x ↦ timeDeriv u x t) (I ×ˢ Set.Icc xL xR) :=
  continuousOn_swapped_of_eq (g := dtF u)
    (fun x hx t ht ↦ timeDeriv_apply .. ▸ (hasDerivAt_second_slice
      (((isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht).differentiableAt (by norm_num))).deriv)
    fun x hx t ht ↦ (contDiffAt_dtF ((isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht)).continuousAt

private lemma continuousOn_timeDeriv2_prod {xL xR : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBeamSmoothOn xL xR I u) :
    ContinuousOn (Function.uncurry fun t x ↦ timeDeriv2 u x t) (I ×ˢ Set.Icc xL xR) :=
  continuousOn_swapped_of_eq (g := fun p ↦ fderiv ℝ (dtF u) p (0, 1))
    (fun x hx t ht ↦ timeDeriv2_eq_fderiv_dtF ((isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht))
    fun x hx t ht ↦ (((contDiffAt_dtF ((isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht)).fderiv_right
      (m := 2) (by norm_num)).clm_apply contDiffAt_const).continuousAt

private lemma continuousOn_spaceDeriv_prod {xL xR : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsBeamSmoothOn xL xR I u) {k : ℕ} (hk : k ≤ 4) :
    ContinuousOn (Function.uncurry fun t x ↦ spaceDeriv k u x t) (I ×ˢ Set.Icc xL xR) :=
  continuousOn_swapped_of_eq (g := iterDx k (Function.uncurry u))
    (fun x hx t ht ↦ spaceDeriv_eq_iterDx ((isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht) hk)
    fun x hx t ht ↦
      (contDiffAt_iterDx ((isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht) hk).continuousAt

private lemma continuousOn_mixedTimeSpaceDeriv_prod {xL xR : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsBeamSmoothOn xL xR I u) {k : ℕ} (hk : k ≤ 3) :
    ContinuousOn (Function.uncurry fun t x ↦ mixedTimeSpaceDeriv k u x t)
      (I ×ˢ Set.Icc xL xR) :=
  continuousOn_swapped_of_eq (g := iterDx k (dtF u))
    (fun x hx t ht ↦
      mixedTimeSpaceDeriv_eq_iterDx ((isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht) hk)
    fun x hx t ht ↦
      (contDiffAt_iterDx (contDiffAt_dtF ((isBeamSmoothOn_iff xL xR I u).mp hu x hx t ht))
        hk).continuousAt

/-- Leibniz differentiation under the interval integral for a continuously differentiable
family on `I ×ˢ [xL, xR]` via
`intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv`. -/
theorem hasDerivAt_integral_of_continuousOn {xL xR : ℝ} (hxLR : xL ≤ xR) {I : Set ℝ}
    (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {f f' : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (I ×ˢ Set.Icc xL xR))
    (hf' : ContinuousOn (Function.uncurry f') (I ×ˢ Set.Icc xL xR))
    (hdiff : ∀ x ∈ Set.Icc xL xR, ∀ t ∈ I, HasDerivAt (fun s ↦ f s x) (f' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in xL..xR, f t x) (∫ x in xL..xR, f' t₀ x) t₀ := by
  have huIcc : Set.uIcc xL xR = Set.Icc xL xR := Set.uIcc_of_le hxLR
  have hF₂ : ∀ x ∈ [[xL, xR]], DifferentiableOn ℝ (fun s ↦ f s x) I := fun x hx t ht ↦
    (hdiff x (huIcc ▸ hx) t ht).differentiableAt.differentiableWithinAt
  have heq : Set.EqOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ f s p.2) p.1)
      (fun p : ℝ × ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' p.1 p.2))
      (I ×ˢ Set.Icc xL xR) := fun p hp ↦ by
    dsimp only; rw [← toSpanSingleton_deriv, (hdiff p.2 hp.2 p.1 hp.1).deriv]
  have hF₃ : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ f s p.2) p.1) (I ×ˢ [[xL, xR]]) :=
    huIcc ▸ (ContinuousLinearMap.toSpanSingletonCLE.continuous.comp_continuousOn hf').congr heq
  have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := MeasureTheory.volume) (hI.mem_nhds ht₀) (huIcc ▸ hf) hF₂ hF₃
  have hint_slice : ContinuousOn (fun x ↦ fderiv ℝ (fun s ↦ f s x) t₀) (Set.Icc xL xR) :=
    (huIcc ▸ hF₃).comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨ht₀, hy⟩
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
    (hint_slice.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hxLR)
  have hval : (∫ x in xL..xR, fderiv ℝ (fun s ↦ f s x) t₀) 1 = ∫ x in xL..xR, f' t₀ x := by
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ x in xL..xR, fderiv ℝ (fun s ↦ f s x) t₀) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    simp [(hdiff x (huIcc ▸ hx) t₀ ht₀).deriv, ContinuousLinearMap.apply_apply,
      ← toSpanSingleton_deriv]
  simpa only [hval] using hfd.hasDerivAt

end SpacetimeCalculus

/-! ### Continuous Homogeneous Beam Energy Method -/

section HomogEnergy

private lemma slice_contOn {xL xR : ℝ} (hxLR : xL ≤ xR) {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (I ×ˢ Set.Icc xL xR)) :
    ContinuousOn (fun x ↦ g t x) [[xL, xR]] :=
  Set.uIcc_of_le hxLR ▸
    hg.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨ht, hx⟩

private lemma slice_integrable {xL xR : ℝ} (hxLR : xL ≤ xR) {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (Function.uncurry g) (I ×ˢ Set.Icc xL xR)) :
    IntervalIntegrable (fun x ↦ g t x) MeasureTheory.volume xL xR :=
  (Set.uIcc_of_le hxLR ▸ slice_contOn hxLR ht hg).intervalIntegrable_of_Icc hxLR

private lemma Ioo_min_max_sub {xL xR : ℝ} (hxLR : xL ≤ xR) :
    Set.Ioo (min xL xR) (max xL xR) ⊆ Set.Icc xL xR := by
  rw [min_eq_left hxLR, max_eq_right hxLR]; exact Set.Ioo_subset_Icc_self

/-- Twice-integrated by-parts identity for
`∫ x in xL..xR, timeDeriv u x t * spaceDeriv 4 u x t`. -/
theorem integral_timeDeriv_mul_spaceDeriv4 {xL xR : ℝ} (hxLR : xL ≤ xR) {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsBeamSmoothOn xL xR I u) {t : ℝ} (ht : t ∈ I) :
    ∫ x in xL..xR, timeDeriv u x t * spaceDeriv 4 u x t =
      (timeDeriv u xR t * spaceDeriv 3 u xR t - timeDeriv u xL t * spaceDeriv 3 u xL t) -
        (mixedTimeSpaceDeriv 1 u xR t * spaceDeriv 2 u xR t -
          mixedTimeSpaceDeriv 1 u xL t * spaceDeriv 2 u xL t) +
        ∫ x in xL..xR, mixedTimeSpaceDeriv 2 u x t * spaceDeriv 2 u x t := by
  have ibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (slice_contOn hxLR ht (continuousOn_timeDeriv_prod hu))
    (slice_contOn hxLR ht (continuousOn_spaceDeriv_prod hu (k := 3) (by omega)))
    (fun x hx ↦ by
      simpa only [mixedTimeSpaceDeriv_zero] using
        hasDerivAt_mixedTimeSpaceDeriv_space hu (Ioo_min_max_sub hxLR hx) ht (k := 0) (by omega))
    (fun x hx ↦ hasDerivAt_spaceDeriv_space hu (Ioo_min_max_sub hxLR hx) ht (k := 3) (by omega))
    (slice_integrable hxLR ht (continuousOn_mixedTimeSpaceDeriv_prod hu (k := 1) (by omega)))
    (slice_integrable hxLR ht (continuousOn_spaceDeriv_prod hu (k := 4) (by omega)))
  have ibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (slice_contOn hxLR ht (continuousOn_mixedTimeSpaceDeriv_prod hu (k := 1) (by omega)))
    (slice_contOn hxLR ht (continuousOn_spaceDeriv_prod hu (k := 2) (by omega)))
    (fun x hx ↦
      hasDerivAt_mixedTimeSpaceDeriv_space hu (Ioo_min_max_sub hxLR hx) ht (k := 1) (by omega))
    (fun x hx ↦ hasDerivAt_spaceDeriv_space hu (Ioo_min_max_sub hxLR hx) ht (k := 2) (by omega))
    (slice_integrable hxLR ht (continuousOn_mixedTimeSpaceDeriv_prod hu (k := 2) (by omega)))
    (slice_integrable hxLR ht (continuousOn_spaceDeriv_prod hu (k := 3) (by omega)))
  rw [ibp1, ibp2]; ring

private lemma hasDerivAt_l2NormSq {xL xR : ℝ} (hxLR : xL ≤ xR) {I : Set ℝ} (hI : IsOpen I)
    {t : ℝ} (ht : t ∈ I) {g g' : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry fun s x ↦ g x s) (I ×ˢ Set.Icc xL xR))
    (hg' : ContinuousOn (Function.uncurry fun s x ↦ g' x s) (I ×ˢ Set.Icc xL xR))
    (hdiff : ∀ x ∈ Set.Icc xL xR, ∀ s ∈ I, HasDerivAt (fun r ↦ g x r) (g' x s) s) :
    HasDerivAt (fun s ↦ l2NormSq xL xR (fun x ↦ g x s)) (2 * ∫ x in xL..xR, g x t * g' x t) t := by
  have hf : ContinuousOn (Function.uncurry fun s x ↦ g x s * g x s) (I ×ˢ Set.Icc xL xR) :=
    hg.mul hg
  have hf' : ContinuousOn (Function.uncurry fun s x ↦ 2 * (g x s * g' x s))
      (I ×ˢ Set.Icc xL xR) := continuousOn_const.mul (hg.mul hg')
  have hleib := hasDerivAt_integral_of_continuousOn hxLR hI ht hf hf' fun x hx s hs ↦ by
    have h1 := hdiff x hx s hs; convert h1.mul h1 using 1; ring
  rw [intervalIntegral.integral_const_mul] at hleib
  simpa only [l2NormSq_def, l2Inner_def] using hleib

/-- Time derivative of the continuous homogeneous beam energy:
$\frac{d}{dt} E(t) = 2a \big[(u_{tx} u_{xx} - u_t u_{xxx})(x_R, t) -
(u_{tx} u_{xx} - u_t u_{xxx})(x_L, t)\big]$. -/
theorem hasDerivAt_contHomogEnergy {a b xL xR : ℝ} (hxLR : xL ≤ xR) {I : Set ℝ}
    (hI : IsOpen I) {u : ℝ → ℝ → ℝ} (hsol : IsHomogBeamSol a b xL xR I u)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (contHomogEnergy a b xL xR u)
      (2 * a * ((mixedTimeSpaceDeriv 1 u xR t * spaceDeriv 2 u xR t -
            timeDeriv u xR t * spaceDeriv 3 u xR t) -
          (mixedTimeSpaceDeriv 1 u xL t * spaceDeriv 2 u xL t -
            timeDeriv u xL t * spaceDeriv 3 u xL t))) t := by
  obtain ⟨hu, hpde⟩ := (isHomogBeamSol_iff a b xL xR I u).mp hsol
  have huIcc : Set.uIcc xL xR = Set.Icc xL xR := Set.uIcc_of_le hxLR
  have hder_kin := (hasDerivAt_l2NormSq hxLR hI ht (continuousOn_timeDeriv_prod hu)
    (continuousOn_timeDeriv2_prod hu) fun _ hx _ hs ↦
      hasDerivAt_timeDeriv_time hu hx hs).const_mul b
  have hder_pot := (hasDerivAt_l2NormSq hxLR hI ht
    (continuousOn_spaceDeriv_prod hu (k := 2) (by omega))
    (continuousOn_mixedTimeSpaceDeriv_prod hu (k := 2) (by omega)) fun _ hx _ hs ↦
      hasDerivAt_spaceDeriv_time hu hx hs (k := 2) (by omega)).const_mul a
  have hpde_int : b * (2 * ∫ x in xL..xR, timeDeriv u x t * timeDeriv2 u x t) =
      (-2 * a) * ∫ x in xL..xR, timeDeriv u x t * spaceDeriv 4 u x t := by
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    calc
      b * 2 * (timeDeriv u x t * timeDeriv2 u x t)
        = 2 * timeDeriv u x t * (b * timeDeriv2 u x t) := by ring
      _ = 2 * timeDeriv u x t * (-a * spaceDeriv 4 u x t) := by rw [hpde x (huIcc ▸ hx) t ht]
      _ = (-2 * a) * (timeDeriv u x t * spaceDeriv 4 u x t) := by ring
  have hpot_int : a * (2 * ∫ x in xL..xR, spaceDeriv 2 u x t * mixedTimeSpaceDeriv 2 u x t) =
      (2 * a) * ∫ x in xL..xR, mixedTimeSpaceDeriv 2 u x t * spaceDeriv 2 u x t := by
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hval : b * (2 * ∫ x in xL..xR, timeDeriv u x t * timeDeriv2 u x t) +
      a * (2 * ∫ x in xL..xR, spaceDeriv 2 u x t * mixedTimeSpaceDeriv 2 u x t) =
      2 * a * ((mixedTimeSpaceDeriv 1 u xR t * spaceDeriv 2 u xR t -
          timeDeriv u xR t * spaceDeriv 3 u xR t) -
        (mixedTimeSpaceDeriv 1 u xL t * spaceDeriv 2 u xL t -
          timeDeriv u xL t * spaceDeriv 3 u xL t)) := by
    rw [hpde_int, hpot_int, integral_timeDeriv_mul_spaceDeriv4 hxLR hu ht]; ring
  simpa only [contHomogEnergy_def] using hval ▸ hder_kin.fun_add hder_pot

private lemma beamFlux_eq_zero_of_clampedAt {xL xR : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {u : ℝ → ℝ → ℝ} (hu : IsBeamSmoothOn xL xR I u) {x : ℝ} (hx : x ∈ Set.Icc xL xR)
    {t : ℝ} (ht : t ∈ I) (hbc : ∀ s ∈ I, u x s = 0 ∧ spaceDeriv 1 u x s = 0) :
    mixedTimeSpaceDeriv 1 u x t * spaceDeriv 2 u x t -
      timeDeriv u x t * spaceDeriv 3 u x t = 0 := by
  have hev0 : u x =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (hbc s hs).1
  have hev1 : (fun s ↦ spaceDeriv 1 u x s) =ᶠ[𝓝 t] 0 :=
    Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (hbc s hs).2
  have hut : timeDeriv u x t = 0 := by
    rw [timeDeriv_apply, hev0.deriv_eq, deriv_zero, Pi.zero_apply]
  have hutx : mixedTimeSpaceDeriv 1 u x t = 0 := by
    rw [← (hasDerivAt_spaceDeriv_time hu hx ht (k := 1) (by omega)).deriv,
      hev1.deriv_eq, deriv_zero, Pi.zero_apply]
  rw [hut, hutx]; ring

private lemma beamFlux_eq_zero_of_freeAt {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hbc : spaceDeriv 2 u x t = 0 ∧ spaceDeriv 3 u x t = 0) :
    mixedTimeSpaceDeriv 1 u x t * spaceDeriv 2 u x t -
      timeDeriv u x t * spaceDeriv 3 u x t = 0 := by
  rw [hbc.1, hbc.2]; ring

/-- Vanishing time derivative of `contHomogEnergy` under any combination of homogeneous clamped
or free boundary conditions at `xL` and `xR`. -/
theorem hasDerivAt_contHomogEnergy_zero_mixed {a b xL xR : ℝ} (hxLR : xL ≤ xR)
    {I : Set ℝ} (hI : IsOpen I) {u : ℝ → ℝ → ℝ} (hsol : IsHomogBeamSol a b xL xR I u)
    (hbcL : (∀ s ∈ I, u xL s = 0 ∧ spaceDeriv 1 u xL s = 0) ∨
      (∀ s ∈ I, spaceDeriv 2 u xL s = 0 ∧ spaceDeriv 3 u xL s = 0))
    (hbcR : (∀ s ∈ I, u xR s = 0 ∧ spaceDeriv 1 u xR s = 0) ∨
      (∀ s ∈ I, spaceDeriv 2 u xR s = 0 ∧ spaceDeriv 3 u xR s = 0))
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (contHomogEnergy a b xL xR u) 0 t := by
  have hu := ((isHomogBeamSol_iff a b xL xR I u).mp hsol).1
  have hL : mixedTimeSpaceDeriv 1 u xL t * spaceDeriv 2 u xL t -
      timeDeriv u xL t * spaceDeriv 3 u xL t = 0 := by
    rcases hbcL with hcl | hfr
    · exact beamFlux_eq_zero_of_clampedAt hI hu (Set.left_mem_Icc.mpr hxLR) ht hcl
    · exact beamFlux_eq_zero_of_freeAt (hfr t ht)
  have hR : mixedTimeSpaceDeriv 1 u xR t * spaceDeriv 2 u xR t -
      timeDeriv u xR t * spaceDeriv 3 u xR t = 0 := by
    rcases hbcR with hcl | hfr
    · exact beamFlux_eq_zero_of_clampedAt hI hu (Set.right_mem_Icc.mpr hxLR) ht hcl
    · exact beamFlux_eq_zero_of_freeAt (hfr t ht)
  have hder := hasDerivAt_contHomogEnergy hxLR hI hsol ht
  rwa [hL, hR, sub_zero, mul_zero] at hder

/-- Vanishing time derivative of `contHomogEnergy` under homogeneous clamped boundary
conditions. -/
theorem hasDerivAt_contHomogEnergy_zero_clamped {a b xL xR : ℝ} (hxLR : xL ≤ xR)
    {I : Set ℝ} (hI : IsOpen I) {u : ℝ → ℝ → ℝ} (hsol : IsHomogBeamSol a b xL xR I u)
    (hbc : HasClampedBC xL xR I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (contHomogEnergy a b xL xR u) 0 t := by
  have hbc' := (hasClampedBC_iff xL xR I u).mp hbc
  exact hasDerivAt_contHomogEnergy_zero_mixed hxLR hI hsol
    (Or.inl fun s hs ↦ ⟨(hbc' s hs).1, (hbc' s hs).2.1⟩)
    (Or.inl fun s hs ↦ ⟨(hbc' s hs).2.2.1, (hbc' s hs).2.2.2⟩) ht

private lemma eq_of_hasDerivAt_zero_on {f : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) (hf : ∀ t ∈ I, HasDerivAt f 0 t) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f t₁ = f t₂ :=
  hI.is_const_of_deriv_eq_zero hIc
    (fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hf t ht).deriv) ht₁ ht₂

/-- Energy conservation for a homogeneous beam under any combination of homogeneous clamped or
free boundary conditions at `xL` and `xR` on an open preconnected time domain `I`. -/
theorem contHomogEnergy_eq_of_mixed {a b xL xR : ℝ} (hxLR : xL ≤ xR) {I : Set ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) {u : ℝ → ℝ → ℝ}
    (hsol : IsHomogBeamSol a b xL xR I u)
    (hbcL : (∀ s ∈ I, u xL s = 0 ∧ spaceDeriv 1 u xL s = 0) ∨
      (∀ s ∈ I, spaceDeriv 2 u xL s = 0 ∧ spaceDeriv 3 u xL s = 0))
    (hbcR : (∀ s ∈ I, u xR s = 0 ∧ spaceDeriv 1 u xR s = 0) ∨
      (∀ s ∈ I, spaceDeriv 2 u xR s = 0 ∧ spaceDeriv 3 u xR s = 0))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    contHomogEnergy a b xL xR u t₁ = contHomogEnergy a b xL xR u t₂ :=
  eq_of_hasDerivAt_zero_on hI hIc
    (fun _ ht ↦ hasDerivAt_contHomogEnergy_zero_mixed hxLR hI hsol hbcL hbcR ht) ht₁ ht₂

/-- Energy conservation for a homogeneous beam with clamped boundary conditions on an open
preconnected time domain `I`. -/
theorem contHomogEnergy_eq_of_clamped {a b xL xR : ℝ} (hxLR : xL ≤ xR) {I : Set ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) {u : ℝ → ℝ → ℝ}
    (hsol : IsHomogBeamSol a b xL xR I u) (hbc : HasClampedBC xL xR I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    contHomogEnergy a b xL xR u t₁ = contHomogEnergy a b xL xR u t₂ :=
  eq_of_hasDerivAt_zero_on hI hIc
    (fun _ ht ↦ hasDerivAt_contHomogEnergy_zero_clamped hxLR hI hsol hbc ht) ht₁ ht₂

/-- Vanishing time derivative of `contHomogEnergy` under homogeneous free boundary
conditions. -/
theorem hasDerivAt_contHomogEnergy_zero_free {a b xL xR : ℝ} (hxLR : xL ≤ xR) {I : Set ℝ}
    (hI : IsOpen I) {u : ℝ → ℝ → ℝ} (hsol : IsHomogBeamSol a b xL xR I u)
    (hbc : HasFreeBC xL xR I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (contHomogEnergy a b xL xR u) 0 t := by
  have hbc' := (hasFreeBC_iff xL xR I u).mp hbc
  exact hasDerivAt_contHomogEnergy_zero_mixed hxLR hI hsol
    (Or.inr fun s hs ↦ ⟨(hbc' s hs).1, (hbc' s hs).2.1⟩)
    (Or.inr fun s hs ↦ ⟨(hbc' s hs).2.2.1, (hbc' s hs).2.2.2⟩) ht

/-- Energy conservation for a homogeneous beam with free boundary conditions on an open
preconnected time domain `I`. -/
theorem contHomogEnergy_eq_of_free {a b xL xR : ℝ} (hxLR : xL ≤ xR) {I : Set ℝ}
    (hI : IsOpen I) (hIc : IsPreconnected I) {u : ℝ → ℝ → ℝ}
    (hsol : IsHomogBeamSol a b xL xR I u) (hbc : HasFreeBC xL xR I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    contHomogEnergy a b xL xR u t₁ = contHomogEnergy a b xL xR u t₂ :=
  eq_of_hasDerivAt_zero_on hI hIc
    (fun _ ht ↦ hasDerivAt_contHomogEnergy_zero_free hxLR hI hsol hbc ht) ht₁ ht₂

end HomogEnergy

/-! ### Continuous Piecewise Homogeneous Beam Energy Method -/

section PiecewiseEnergy

/-- Time derivative of the continuous piecewise homogeneous beam energy
$E^{(a,b)}(t) = E_1(t) + E_2(t)$ on $[x_L, 0] \cup [0, x_R]$. -/
theorem hasDerivAt_contPiecewiseEnergy {a₁ a₂ b₁ b₂ xL xR : ℝ}
    (hxL : xL ≤ 0) (hxR : 0 ≤ xR) {I : Set ℝ} (hI : IsOpen I) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsHomogBeamSol a₁ b₁ xL 0 I u₁) (hsol₂ : IsHomogBeamSol a₂ b₂ 0 xR I u₂)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂)
      (2 * a₁ * ((mixedTimeSpaceDeriv 1 u₁ 0 t * spaceDeriv 2 u₁ 0 t -
            timeDeriv u₁ 0 t * spaceDeriv 3 u₁ 0 t) -
          (mixedTimeSpaceDeriv 1 u₁ xL t * spaceDeriv 2 u₁ xL t -
            timeDeriv u₁ xL t * spaceDeriv 3 u₁ xL t)) +
        2 * a₂ * ((mixedTimeSpaceDeriv 1 u₂ xR t * spaceDeriv 2 u₂ xR t -
            timeDeriv u₂ xR t * spaceDeriv 3 u₂ xR t) -
          (mixedTimeSpaceDeriv 1 u₂ 0 t * spaceDeriv 2 u₂ 0 t -
            timeDeriv u₂ 0 t * spaceDeriv 3 u₂ 0 t))) t := by
  have hfun : contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂ =
      fun s ↦ contHomogEnergy a₁ b₁ xL 0 u₁ s + contHomogEnergy a₂ b₂ 0 xR u₂ s :=
    funext (contPiecewiseEnergy_def a₁ a₂ b₁ b₂ xL xR u₁ u₂)
  rw [hfun]
  convert (hasDerivAt_contHomogEnergy hxL hI hsol₁ ht).fun_add
    (hasDerivAt_contHomogEnergy hxR hI hsol₂ ht)

private lemma interface_flux_match {xL₁ xR₁ xL₂ xR₂ a₁ a₂ : ℝ} {I : Set ℝ} (hI : IsOpen I)
    {u₁ u₂ : ℝ → ℝ → ℝ} (hu₁ : IsBeamSmoothOn xL₁ xR₁ I u₁)
    (hu₂ : IsBeamSmoothOn xL₂ xR₂ I u₂) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc xL₁ xR₁)
    (hx₂ : x₂ ∈ Set.Icc xL₂ xR₂) {t : ℝ} (ht : t ∈ I)
    (hmatch : ∀ s ∈ I, u₁ x₁ s = u₂ x₂ s ∧ spaceDeriv 1 u₁ x₁ s = spaceDeriv 1 u₂ x₂ s ∧
      a₁ * spaceDeriv 2 u₁ x₁ s = a₂ * spaceDeriv 2 u₂ x₂ s ∧
      a₁ * spaceDeriv 3 u₁ x₁ s = a₂ * spaceDeriv 3 u₂ x₂ s) :
    2 * a₁ * (mixedTimeSpaceDeriv 1 u₁ x₁ t * spaceDeriv 2 u₁ x₁ t -
        timeDeriv u₁ x₁ t * spaceDeriv 3 u₁ x₁ t) =
      2 * a₂ * (mixedTimeSpaceDeriv 1 u₂ x₂ t * spaceDeriv 2 u₂ x₂ t -
        timeDeriv u₂ x₂ t * spaceDeriv 3 u₂ x₂ t) := by
  have hev0 : u₁ x₁ =ᶠ[𝓝 t] u₂ x₂ :=
    Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (hmatch s hs).1
  have hev1 : (fun s ↦ spaceDeriv 1 u₁ x₁ s) =ᶠ[𝓝 t] (fun s ↦ spaceDeriv 1 u₂ x₂ s) :=
    Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (hmatch s hs).2.1
  have hut : timeDeriv u₁ x₁ t = timeDeriv u₂ x₂ t := by
    rw [timeDeriv_apply, timeDeriv_apply, hev0.deriv_eq]
  have hutx : mixedTimeSpaceDeriv 1 u₁ x₁ t = mixedTimeSpaceDeriv 1 u₂ x₂ t := by
    rw [← (hasDerivAt_spaceDeriv_time hu₁ hx₁ ht (k := 1) (by omega)).deriv,
      ← (hasDerivAt_spaceDeriv_time hu₂ hx₂ ht (k := 1) (by omega)).deriv, hev1.deriv_eq]
  calc
    2 * a₁ * (mixedTimeSpaceDeriv 1 u₁ x₁ t * spaceDeriv 2 u₁ x₁ t -
        timeDeriv u₁ x₁ t * spaceDeriv 3 u₁ x₁ t)
      = 2 * (mixedTimeSpaceDeriv 1 u₁ x₁ t * (a₁ * spaceDeriv 2 u₁ x₁ t) -
          timeDeriv u₁ x₁ t * (a₁ * spaceDeriv 3 u₁ x₁ t)) := by ring
    _ = 2 * (mixedTimeSpaceDeriv 1 u₂ x₂ t * (a₂ * spaceDeriv 2 u₂ x₂ t) -
          timeDeriv u₂ x₂ t * (a₂ * spaceDeriv 3 u₂ x₂ t)) := by
        rw [hut, hutx, (hmatch t ht).2.2.1, (hmatch t ht).2.2.2]
    _ = 2 * a₂ * (mixedTimeSpaceDeriv 1 u₂ x₂ t * spaceDeriv 2 u₂ x₂ t -
          timeDeriv u₂ x₂ t * spaceDeriv 3 u₂ x₂ t) := by ring

/-- Cancellation of interior interface terms at `x = 0` under `HasBeamInterfaceConds`. -/
theorem hasDerivAt_contPiecewiseEnergy_of_interface {a₁ a₂ b₁ b₂ xL xR : ℝ}
    (hxL : xL ≤ 0) (hxR : 0 ≤ xR) {I : Set ℝ} (hI : IsOpen I) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsHomogBeamSol a₁ b₁ xL 0 I u₁) (hsol₂ : IsHomogBeamSol a₂ b₂ 0 xR I u₂)
    (hint : HasBeamInterfaceConds a₁ a₂ I u₁ u₂) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂)
      (2 * a₂ * (mixedTimeSpaceDeriv 1 u₂ xR t * spaceDeriv 2 u₂ xR t -
          timeDeriv u₂ xR t * spaceDeriv 3 u₂ xR t) -
        2 * a₁ * (mixedTimeSpaceDeriv 1 u₁ xL t * spaceDeriv 2 u₁ xL t -
          timeDeriv u₁ xL t * spaceDeriv 3 u₁ xL t)) t := by
  have hint_match := interface_flux_match hI
    ((isHomogBeamSol_iff a₁ b₁ xL 0 I u₁).mp hsol₁).1
    ((isHomogBeamSol_iff a₂ b₂ 0 xR I u₂).mp hsol₂).1
    (Set.right_mem_Icc.mpr hxL) (Set.left_mem_Icc.mpr hxR) ht
    ((hasBeamInterfaceConds_iff a₁ a₂ I u₁ u₂).mp hint)
  convert hasDerivAt_contPiecewiseEnergy hxL hxR hI hsol₁ hsol₂ ht using 1; linarith

/-- Vanishing time derivative of `contPiecewiseEnergy` under interface conditions at `x = 0`
and clamped or free boundary conditions at the outer endpoints `xL` and `xR`. -/
theorem hasDerivAt_contPiecewiseEnergy_zero {a₁ a₂ b₁ b₂ xL xR : ℝ}
    (hxL : xL ≤ 0) (hxR : 0 ≤ xR) {I : Set ℝ} (hI : IsOpen I) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsHomogBeamSol a₁ b₁ xL 0 I u₁) (hsol₂ : IsHomogBeamSol a₂ b₂ 0 xR I u₂)
    (hint : HasBeamInterfaceConds a₁ a₂ I u₁ u₂)
    (hbcL : (∀ s ∈ I, u₁ xL s = 0 ∧ spaceDeriv 1 u₁ xL s = 0) ∨
      (∀ s ∈ I, spaceDeriv 2 u₁ xL s = 0 ∧ spaceDeriv 3 u₁ xL s = 0))
    (hbcR : (∀ s ∈ I, u₂ xR s = 0 ∧ spaceDeriv 1 u₂ xR s = 0) ∨
      (∀ s ∈ I, spaceDeriv 2 u₂ xR s = 0 ∧ spaceDeriv 3 u₂ xR s = 0))
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂) 0 t := by
  have hu₁ := ((isHomogBeamSol_iff a₁ b₁ xL 0 I u₁).mp hsol₁).1
  have hu₂ := ((isHomogBeamSol_iff a₂ b₂ 0 xR I u₂).mp hsol₂).1
  have hL : mixedTimeSpaceDeriv 1 u₁ xL t * spaceDeriv 2 u₁ xL t -
      timeDeriv u₁ xL t * spaceDeriv 3 u₁ xL t = 0 := by
    rcases hbcL with hcl | hfr
    · exact beamFlux_eq_zero_of_clampedAt hI hu₁ (Set.left_mem_Icc.mpr hxL) ht hcl
    · exact beamFlux_eq_zero_of_freeAt (hfr t ht)
  have hR : mixedTimeSpaceDeriv 1 u₂ xR t * spaceDeriv 2 u₂ xR t -
      timeDeriv u₂ xR t * spaceDeriv 3 u₂ xR t = 0 := by
    rcases hbcR with hcl | hfr
    · exact beamFlux_eq_zero_of_clampedAt hI hu₂ (Set.right_mem_Icc.mpr hxR) ht hcl
    · exact beamFlux_eq_zero_of_freeAt (hfr t ht)
  have hder := hasDerivAt_contPiecewiseEnergy_of_interface hxL hxR hI hsol₁ hsol₂ hint ht
  rwa [hL, hR, mul_zero, mul_zero, sub_self] at hder

/-- Conservation of `contPiecewiseEnergy` under interface conditions at `x = 0` and outer
clamped or free boundary conditions on an open preconnected time domain `I`. -/
theorem contPiecewiseEnergy_eq_of_bc_and_interface {a₁ a₂ b₁ b₂ xL xR : ℝ}
    (hxL : xL ≤ 0) (hxR : 0 ≤ xR) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsHomogBeamSol a₁ b₁ xL 0 I u₁) (hsol₂ : IsHomogBeamSol a₂ b₂ 0 xR I u₂)
    (hint : HasBeamInterfaceConds a₁ a₂ I u₁ u₂)
    (hbcL : (∀ s ∈ I, u₁ xL s = 0 ∧ spaceDeriv 1 u₁ xL s = 0) ∨
      (∀ s ∈ I, spaceDeriv 2 u₁ xL s = 0 ∧ spaceDeriv 3 u₁ xL s = 0))
    (hbcR : (∀ s ∈ I, u₂ xR s = 0 ∧ spaceDeriv 1 u₂ xR s = 0) ∨
      (∀ s ∈ I, spaceDeriv 2 u₂ xR s = 0 ∧ spaceDeriv 3 u₂ xR s = 0))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂ t₁ =
      contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂ t₂ :=
  eq_of_hasDerivAt_zero_on hI hIc
    (fun _ ht ↦ hasDerivAt_contPiecewiseEnergy_zero hxL hxR hI hsol₁ hsol₂ hint hbcL hbcR ht)
    ht₁ ht₂

/-- Vanishing time derivative of `contPiecewiseEnergy` under interface conditions at `x = 0`
and periodic outer matching between `xL` and `xR`. -/
theorem hasDerivAt_contPiecewiseEnergy_zero_periodic {a₁ a₂ b₁ b₂ xL xR : ℝ}
    (hxL : xL ≤ 0) (hxR : 0 ≤ xR) {I : Set ℝ} (hI : IsOpen I) {u₁ u₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsHomogBeamSol a₁ b₁ xL 0 I u₁) (hsol₂ : IsHomogBeamSol a₂ b₂ 0 xR I u₂)
    (hint : HasBeamInterfaceConds a₁ a₂ I u₁ u₂)
    (hper : ∀ s ∈ I, u₁ xL s = u₂ xR s ∧ spaceDeriv 1 u₁ xL s = spaceDeriv 1 u₂ xR s ∧
      a₁ * spaceDeriv 2 u₁ xL s = a₂ * spaceDeriv 2 u₂ xR s ∧
      a₁ * spaceDeriv 3 u₁ xL s = a₂ * spaceDeriv 3 u₂ xR s)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂) 0 t := by
  have hmatch := interface_flux_match hI
    ((isHomogBeamSol_iff a₁ b₁ xL 0 I u₁).mp hsol₁).1
    ((isHomogBeamSol_iff a₂ b₂ 0 xR I u₂).mp hsol₂).1
    (Set.left_mem_Icc.mpr hxL) (Set.right_mem_Icc.mpr hxR) ht hper
  have hder := hasDerivAt_contPiecewiseEnergy_of_interface hxL hxR hI hsol₁ hsol₂ hint ht
  rwa [hmatch, sub_self] at hder

/-- Conservation of `contPiecewiseEnergy` under interface conditions at `x = 0` and
periodic outer matching on an open preconnected time domain `I`. -/
theorem contPiecewiseEnergy_eq_of_periodic_and_interface {a₁ a₂ b₁ b₂ xL xR : ℝ}
    (hxL : xL ≤ 0) (hxR : 0 ≤ xR) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {u₁ u₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsHomogBeamSol a₁ b₁ xL 0 I u₁) (hsol₂ : IsHomogBeamSol a₂ b₂ 0 xR I u₂)
    (hint : HasBeamInterfaceConds a₁ a₂ I u₁ u₂)
    (hper : ∀ s ∈ I, u₁ xL s = u₂ xR s ∧ spaceDeriv 1 u₁ xL s = spaceDeriv 1 u₂ xR s ∧
      a₁ * spaceDeriv 2 u₁ xL s = a₂ * spaceDeriv 2 u₂ xR s ∧
      a₁ * spaceDeriv 3 u₁ xL s = a₂ * spaceDeriv 3 u₂ xR s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂ t₁ =
      contPiecewiseEnergy a₁ a₂ b₁ b₂ xL xR u₁ u₂ t₂ :=
  eq_of_hasDerivAt_zero_on hI hIc
    (fun _ ht ↦ hasDerivAt_contPiecewiseEnergy_zero_periodic hxL hxR hI hsol₁ hsol₂ hint hper ht)
    ht₁ ht₂

end PiecewiseEnergy

/-! ### Analytical Standing-Wave Solutions -/

section StandingWave

/-- Temporal factor $T(t) = \cos(\beta^2 \sqrt{a / b}\, t)$ for a standing-wave solution. -/
noncomputable def standingWaveTime (a b β t : ℝ) : ℝ :=
  Real.cos (β ^ 2 * Real.sqrt (a / b) * t)

theorem standingWaveTime_def (a b β : ℝ) :
    standingWaveTime a b β = fun t ↦ Real.cos (β ^ 2 * Real.sqrt (a / b) * t) := rfl

@[simp, grind =]
theorem standingWaveTime_apply (a b β t : ℝ) :
    standingWaveTime a b β t = Real.cos (β ^ 2 * Real.sqrt (a / b) * t) := rfl

/-- Spatial mode $X(x) = A_1 \cosh(\beta x) + A_2 \cos(\beta x) + A_3 \sin(\beta x) +
A_4 \sinh(\beta x)$ for a standing-wave solution. -/
noncomputable def standingWaveSpace (A₁ A₂ A₃ A₄ β x : ℝ) : ℝ :=
  A₁ * Real.cosh (β * x) + A₂ * Real.cos (β * x) + A₃ * Real.sin (β * x) + A₄ * Real.sinh (β * x)

theorem standingWaveSpace_def (A₁ A₂ A₃ A₄ β : ℝ) :
    standingWaveSpace A₁ A₂ A₃ A₄ β =
      fun x ↦ A₁ * Real.cosh (β * x) + A₂ * Real.cos (β * x) +
        A₃ * Real.sin (β * x) + A₄ * Real.sinh (β * x) := rfl

@[simp, grind =]
theorem standingWaveSpace_apply (A₁ A₂ A₃ A₄ β x : ℝ) :
    standingWaveSpace A₁ A₂ A₃ A₄ β x =
      A₁ * Real.cosh (β * x) + A₂ * Real.cos (β * x) +
        A₃ * Real.sin (β * x) + A₄ * Real.sinh (β * x) := rfl

/-- Separated standing-wave solution $u(x, t) = X(x) T(t)$. -/
noncomputable def standingWave (a b A₁ A₂ A₃ A₄ β x t : ℝ) : ℝ :=
  standingWaveSpace A₁ A₂ A₃ A₄ β x * standingWaveTime a b β t

theorem standingWave_def (a b A₁ A₂ A₃ A₄ β : ℝ) :
    standingWave a b A₁ A₂ A₃ A₄ β =
      fun x t ↦ standingWaveSpace A₁ A₂ A₃ A₄ β x * standingWaveTime a b β t := rfl

@[simp, grind =]
theorem standingWave_apply (a b A₁ A₂ A₃ A₄ β x t : ℝ) :
    standingWave a b A₁ A₂ A₃ A₄ β x t =
      standingWaveSpace A₁ A₂ A₃ A₄ β x * standingWaveTime a b β t := rfl

/-- Value of `standingWaveTime` at $t = 0$. -/
theorem standingWaveTime_zero (a b β : ℝ) : standingWaveTime a b β 0 = 1 := by
  simp [standingWaveTime_apply]

/-- First derivative of `standingWaveTime`. -/
theorem hasDerivAt_standingWaveTime (a b β t : ℝ) :
    HasDerivAt (standingWaveTime a b β)
      (-(β ^ 2 * Real.sqrt (a / b)) * Real.sin (β ^ 2 * Real.sqrt (a / b) * t)) t := by
  have hc := (Real.hasDerivAt_cos (β ^ 2 * Real.sqrt (a / b) * t)).comp t
    ((hasDerivAt_id' t).const_mul (β ^ 2 * Real.sqrt (a / b)))
  convert hc using 1
  · ext s; simp [standingWaveTime_apply]
  · ring

@[simp]
theorem deriv_standingWaveTime (a b β t : ℝ) :
    deriv (standingWaveTime a b β) t =
      -(β ^ 2 * Real.sqrt (a / b)) * Real.sin (β ^ 2 * Real.sqrt (a / b) * t) :=
  (hasDerivAt_standingWaveTime a b β t).deriv

@[simp]
theorem iteratedDeriv_two_standingWaveTime (a b β t : ℝ) :
    iteratedDeriv 2 (standingWaveTime a b β) t =
      -(β ^ 2 * Real.sqrt (a / b)) ^ 2 * standingWaveTime a b β t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_standingWaveTime a b β)]
  have hs := ((Real.hasDerivAt_sin (β ^ 2 * Real.sqrt (a / b) * t)).comp t
    ((hasDerivAt_id' t).const_mul (β ^ 2 * Real.sqrt (a / b)))).const_mul
    (-(β ^ 2 * Real.sqrt (a / b)))
  dsimp only [Function.comp_def] at hs
  convert hs.deriv using 1
  simp only [standingWaveTime_apply]; ring

/-- First spatial derivative of `standingWaveSpace`. -/
theorem hasDerivAt_standingWaveSpace (A₁ A₂ A₃ A₄ β x : ℝ) :
    HasDerivAt (standingWaveSpace A₁ A₂ A₃ A₄ β)
      (β * standingWaveSpace A₄ A₃ (-A₂) A₁ β x) x := by
  have hlin := (hasDerivAt_id' x).const_mul β
  have h1 := ((Real.hasDerivAt_cosh (β * x)).comp x hlin).const_mul A₁
  have h2 := ((Real.hasDerivAt_cos (β * x)).comp x hlin).const_mul A₂
  have h3 := ((Real.hasDerivAt_sin (β * x)).comp x hlin).const_mul A₃
  have h4 := ((Real.hasDerivAt_sinh (β * x)).comp x hlin).const_mul A₄
  convert ((h1.fun_add h2).fun_add h3).fun_add h4 using 1
  · ext y; simp [standingWaveSpace_apply]
  · simp only [standingWaveSpace_apply]; ring

@[simp]
theorem deriv_standingWaveSpace (A₁ A₂ A₃ A₄ β x : ℝ) :
    deriv (standingWaveSpace A₁ A₂ A₃ A₄ β) x =
      β * standingWaveSpace A₄ A₃ (-A₂) A₁ β x :=
  (hasDerivAt_standingWaveSpace A₁ A₂ A₃ A₄ β x).deriv

/-- First iterated spatial derivative of `standingWaveSpace`. -/
theorem iteratedDeriv_one_standingWaveSpace (A₁ A₂ A₃ A₄ β x : ℝ) :
    iteratedDeriv 1 (standingWaveSpace A₁ A₂ A₃ A₄ β) x =
      β * standingWaveSpace A₄ A₃ (-A₂) A₁ β x := by
  rw [iteratedDeriv_one, deriv_standingWaveSpace]

@[simp]
theorem iteratedDeriv_two_standingWaveSpace (A₁ A₂ A₃ A₄ β x : ℝ) :
    iteratedDeriv 2 (standingWaveSpace A₁ A₂ A₃ A₄ β) x =
      β ^ 2 * standingWaveSpace A₁ (-A₂) (-A₃) A₄ β x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_standingWaveSpace A₁ A₂ A₃ A₄ β),
    deriv_const_mul_field, deriv_standingWaveSpace]; ring

@[simp]
theorem iteratedDeriv_three_standingWaveSpace (A₁ A₂ A₃ A₄ β x : ℝ) :
    iteratedDeriv 3 (standingWaveSpace A₁ A₂ A₃ A₄ β) x =
      β ^ 3 * standingWaveSpace A₄ (-A₃) A₂ A₁ β x := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_two_standingWaveSpace A₁ A₂ A₃ A₄ β),
    deriv_const_mul_field, deriv_standingWaveSpace, neg_neg]; ring

@[simp]
theorem iteratedDeriv_four_standingWaveSpace (A₁ A₂ A₃ A₄ β x : ℝ) :
    iteratedDeriv 4 (standingWaveSpace A₁ A₂ A₃ A₄ β) x =
      β ^ 4 * standingWaveSpace A₁ A₂ A₃ A₄ β x := by
  rw [iteratedDeriv_succ, funext (iteratedDeriv_three_standingWaveSpace A₁ A₂ A₃ A₄ β),
    deriv_const_mul_field, deriv_standingWaveSpace, neg_neg]; ring

/-- First time derivative of `standingWave`. -/
theorem timeDeriv_standingWave (a b A₁ A₂ A₃ A₄ β x t : ℝ) :
    timeDeriv (standingWave a b A₁ A₂ A₃ A₄ β) x t =
      standingWaveSpace A₁ A₂ A₃ A₄ β x * deriv (standingWaveTime a b β) t := by
  rw [timeDeriv_apply, standingWave_def, deriv_const_mul_field]

/-- Second time derivative of `standingWave`. -/
theorem timeDeriv2_standingWave (a b A₁ A₂ A₃ A₄ β x t : ℝ) :
    timeDeriv2 (standingWave a b A₁ A₂ A₃ A₄ β) x t =
      standingWaveSpace A₁ A₂ A₃ A₄ β x * iteratedDeriv 2 (standingWaveTime a b β) t := by
  rw [timeDeriv2_apply, standingWave_def, iteratedDeriv_const_mul_field]

/-- $k$-th spatial derivative of `standingWave`. -/
theorem spaceDeriv_standingWave (k : ℕ) (a b A₁ A₂ A₃ A₄ β x t : ℝ) :
    spaceDeriv k (standingWave a b A₁ A₂ A₃ A₄ β) x t =
      iteratedDeriv k (standingWaveSpace A₁ A₂ A₃ A₄ β) x * standingWaveTime a b β t := by
  simp only [spaceDeriv_apply, standingWave_apply, iteratedDeriv_mul_const_field]

/-- Spacetime $C^4$ smoothness of `standingWave` on any interval `[xL, xR] × I`. -/
theorem isBeamSmoothOn_standingWave (a b A₁ A₂ A₃ A₄ β xL xR : ℝ) (I : Set ℝ) :
    IsBeamSmoothOn xL xR I (standingWave a b A₁ A₂ A₃ A₄ β) := by
  have hX : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ standingWaveSpace A₁ A₂ A₃ A₄ β p.1) := by
    simp only [standingWaveSpace_apply]
    exact (((contDiff_const.mul (contDiff_const.mul contDiff_fst).cosh).add
      (contDiff_const.mul (contDiff_const.mul contDiff_fst).cos)).add
      (contDiff_const.mul (contDiff_const.mul contDiff_fst).sin)).add
      (contDiff_const.mul (contDiff_const.mul contDiff_fst).sinh)
  have hT : ContDiff ℝ 4 (fun p : ℝ × ℝ ↦ standingWaveTime a b β p.2) := by
    simp only [standingWaveTime_apply]; exact (contDiff_const.mul contDiff_snd).cos
  have hcont : ContDiff ℝ 4 (Function.uncurry (standingWave a b A₁ A₂ A₃ A₄ β)) := hX.mul hT
  exact (isBeamSmoothOn_iff xL xR I _).mpr fun x _ t _ ↦ hcont.contDiffAt

/-- First mixed time-space derivative of `standingWave`. -/
theorem mixedTimeSpaceDeriv_one_standingWave (a b A₁ A₂ A₃ A₄ β x t : ℝ) :
    mixedTimeSpaceDeriv 1 (standingWave a b A₁ A₂ A₃ A₄ β) x t =
      deriv (standingWaveSpace A₁ A₂ A₃ A₄ β) x * deriv (standingWaveTime a b β) t := by
  have hd := hasDerivAt_spaceDeriv_time
    (isBeamSmoothOn_standingWave a b A₁ A₂ A₃ A₄ β x x Set.univ)
    (Set.left_mem_Icc.mpr le_rfl) (Set.mem_univ t) (k := 1) (by omega)
  have hfn : (fun s ↦ spaceDeriv 1 (standingWave a b A₁ A₂ A₃ A₄ β) x s) =
      fun s ↦ deriv (standingWaveSpace A₁ A₂ A₃ A₄ β) x * standingWaveTime a b β s := by
    ext s; rw [spaceDeriv_standingWave, iteratedDeriv_one]
  rw [hfn] at hd
  have hd2 := ((hasDerivAt_standingWaveTime a b β t).const_mul
    (deriv (standingWaveSpace A₁ A₂ A₃ A₄ β) x))
  rw [← (hasDerivAt_standingWaveTime a b β t).deriv] at hd2
  exact hd.unique hd2

/-- Every standing wave `standingWave a b A₁ A₂ A₃ A₄ β` solves the homogeneous dynamic
beam equation when `0 < a` and `0 < b`. -/
theorem isHomogBeamSol_standingWave {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (A₁ A₂ A₃ A₄ β xL xR : ℝ) (I : Set ℝ) :
    IsHomogBeamSol a b xL xR I (standingWave a b A₁ A₂ A₃ A₄ β) := by
  refine (isHomogBeamSol_iff a b xL xR I _).mpr
    ⟨isBeamSmoothOn_standingWave a b A₁ A₂ A₃ A₄ β xL xR I, fun x _ t _ ↦ ?_⟩
  rw [timeDeriv2_standingWave, spaceDeriv_standingWave,
    iteratedDeriv_two_standingWaveTime, iteratedDeriv_four_standingWaveSpace]
  have hsq : (Real.sqrt (a / b)) ^ 2 = a / b := Real.sq_sqrt (div_nonneg ha.le hb.le)
  calc
    b * (standingWaveSpace A₁ A₂ A₃ A₄ β x *
        (-(β ^ 2 * Real.sqrt (a / b)) ^ 2 * standingWaveTime a b β t))
      = -((b * (Real.sqrt (a / b)) ^ 2) * β ^ 4 *
          standingWaveSpace A₁ A₂ A₃ A₄ β x * standingWaveTime a b β t) := by ring
    _ = -((b * (a / b)) * β ^ 4 *
          standingWaveSpace A₁ A₂ A₃ A₄ β x * standingWaveTime a b β t) := by rw [hsq]
    _ = -a * (β ^ 4 * standingWaveSpace A₁ A₂ A₃ A₄ β x * standingWaveTime a b β t) := by
      rw [mul_div_cancel₀ a hb.ne']; ring

private lemma exists_standingWaveTime_ne_zero {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    {I : Set ℝ} (hI : (interior I).Nonempty) :
    ∃ t ∈ I, standingWaveTime a b β t ≠ 0 := by
  obtain ⟨t, ht⟩ := hI
  by_cases hβ : β = 0
  · exact ⟨t, interior_subset ht, by simp [standingWaveTime_apply, hβ]⟩
  · by_contra hzero; push Not at hzero
    have hev : standingWaveTime a b β =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds ht) fun s hs ↦
        hzero s (interior_subset hs)
    have hderiv0 : deriv (fun s ↦ standingWaveTime a b β s) t = 0 := by
      rw [hev.deriv_eq, deriv_zero, Pi.zero_apply]
    rw [deriv_standingWaveTime, neg_mul, neg_eq_zero, mul_eq_zero] at hderiv0
    have hω : β ^ 2 * Real.sqrt (a / b) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hβ) (Real.sqrt_pos.mpr (div_pos ha hb)).ne'
    rcases hderiv0 with hω0 | hsin0
    · exact hω hω0
    · have hcos0 : Real.cos (β ^ 2 * Real.sqrt (a / b) * t) = 0 := by
        simpa only [standingWaveTime_apply] using hzero t (interior_subset ht)
      have h1 := Real.sin_sq_add_cos_sq (β ^ 2 * Real.sqrt (a / b) * t)
      rw [hsin0, hcos0] at h1; norm_num at h1

private lemma cos_cosh_eq_one_of_system {β A₁ B : ℝ} (hAB : A₁ ≠ 0 ∨ B ≠ 0)
    (heq1 : (Real.cosh β - Real.cos β) * A₁ + (Real.sinh β - Real.sin β) * B = 0)
    (heq2 : (Real.sinh β + Real.sin β) * A₁ + (Real.cosh β - Real.cos β) * B = 0) :
    Real.cos β * Real.cosh β = 1 := by
  have htrig := Real.cosh_sq_sub_sinh_sq β
  have hcirc := Real.cos_sq_add_sin_sq β
  have hdet1 : 2 * (1 - Real.cos β * Real.cosh β) * A₁ = 0 := by
    linear_combination (Real.cosh β - Real.cos β) * heq1 - (Real.sinh β - Real.sin β) * heq2 -
      A₁ * htrig - A₁ * hcirc
  have hdetB : 2 * (1 - Real.cos β * Real.cosh β) * B = 0 := by
    linear_combination -(Real.sinh β + Real.sin β) * heq1 + (Real.cosh β - Real.cos β) * heq2 -
      B * htrig - B * hcirc
  rcases hAB with h1 | hB
  · have := (mul_eq_zero.mp hdet1).resolve_right h1; linarith
  · have := (mul_eq_zero.mp hdetB).resolve_right hB; linarith

/-- Frequency quantization equation $\cos \beta \cosh \beta = 1$ for a nontrivial
clamped standing wave on `[0, 1]`. -/
theorem clamped_standingWave_freq_eq {a b A₁ A₂ A₃ A₄ β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : β ≠ 0) (hA : (A₁, A₂, A₃, A₄) ≠ (0, 0, 0, 0)) {I : Set ℝ}
    (hI : (interior I).Nonempty)
    (hbc : HasClampedBC 0 1 I (standingWave a b A₁ A₂ A₃ A₄ β)) :
    Real.cos β * Real.cosh β = 1 := by
  obtain ⟨t, ht, hTt⟩ := exists_standingWaveTime_ne_zero ha hb (β := β) hI
  have hbc' := (hasClampedBC_iff 0 1 I _).mp hbc t ht
  have hx0 : standingWaveSpace A₁ A₂ A₃ A₄ β 0 = 0 :=
    (mul_eq_zero.mp (standingWave_apply .. ▸ hbc'.1)).resolve_right hTt
  have hdx0 : standingWaveSpace A₄ A₃ (-A₂) A₁ β 0 = 0 := by
    have h1 := hbc'.2.1; rw [spaceDeriv_standingWave, iteratedDeriv_one_standingWaveSpace] at h1
    exact ((mul_eq_zero.mp h1).resolve_right hTt |> mul_eq_zero.mp).resolve_left hβ
  have hx1 : standingWaveSpace A₁ A₂ A₃ A₄ β 1 = 0 :=
    (mul_eq_zero.mp (standingWave_apply .. ▸ hbc'.2.2.1)).resolve_right hTt
  have hdx1 : standingWaveSpace A₄ A₃ (-A₂) A₁ β 1 = 0 := by
    have h1 := hbc'.2.2.2; rw [spaceDeriv_standingWave, iteratedDeriv_one_standingWaveSpace] at h1
    exact ((mul_eq_zero.mp h1).resolve_right hTt |> mul_eq_zero.mp).resolve_left hβ
  simp only [standingWaveSpace_apply, mul_zero, Real.cosh_zero, Real.cos_zero, Real.sin_zero,
    Real.sinh_zero, mul_one, add_zero] at hx0 hdx0
  have hA2 : A₂ = -A₁ := by linarith
  have hA4 : A₄ = -A₃ := by linarith
  simp only [standingWaveSpace_apply, mul_one, hA2, hA4] at hx1 hdx1
  have hA13 : A₁ ≠ 0 ∨ -A₃ ≠ 0 := by
    by_contra h0; push Not at h0; apply hA
    have h3 : A₃ = 0 := neg_eq_zero.mp h0.2; simp [h0.1, h3, hA2, hA4]
  exact cos_cosh_eq_one_of_system hA13 (by linarith) (by linarith)

/-- Frequency quantization equation $\cos \beta \cosh \beta = 1$ for a nontrivial
free standing wave on `[0, 1]`. -/
theorem free_standingWave_freq_eq {a b A₁ A₂ A₃ A₄ β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hβ : β ≠ 0) (hA : (A₁, A₂, A₃, A₄) ≠ (0, 0, 0, 0)) {I : Set ℝ}
    (hI : (interior I).Nonempty)
    (hbc : HasFreeBC 0 1 I (standingWave a b A₁ A₂ A₃ A₄ β)) :
    Real.cos β * Real.cosh β = 1 := by
  obtain ⟨t, ht, hTt⟩ := exists_standingWaveTime_ne_zero ha hb (β := β) hI
  have hbc' := (hasFreeBC_iff 0 1 I _).mp hbc t ht
  have hd2_0 : standingWaveSpace A₁ (-A₂) (-A₃) A₄ β 0 = 0 := by
    have h1 := hbc'.1; rw [spaceDeriv_standingWave, iteratedDeriv_two_standingWaveSpace] at h1
    exact ((mul_eq_zero.mp h1).resolve_right hTt |> mul_eq_zero.mp).resolve_left
      (pow_ne_zero 2 hβ)
  have hd3_0 : standingWaveSpace A₄ (-A₃) A₂ A₁ β 0 = 0 := by
    have h1 := hbc'.2.1; rw [spaceDeriv_standingWave, iteratedDeriv_three_standingWaveSpace] at h1
    exact ((mul_eq_zero.mp h1).resolve_right hTt |> mul_eq_zero.mp).resolve_left
      (pow_ne_zero 3 hβ)
  have hd2_1 : standingWaveSpace A₁ (-A₂) (-A₃) A₄ β 1 = 0 := by
    have h1 := hbc'.2.2.1; rw [spaceDeriv_standingWave, iteratedDeriv_two_standingWaveSpace] at h1
    exact ((mul_eq_zero.mp h1).resolve_right hTt |> mul_eq_zero.mp).resolve_left
      (pow_ne_zero 2 hβ)
  have hd3_1 : standingWaveSpace A₄ (-A₃) A₂ A₁ β 1 = 0 := by
    have h1 := hbc'.2.2.2; rw [spaceDeriv_standingWave, iteratedDeriv_three_standingWaveSpace] at h1
    exact ((mul_eq_zero.mp h1).resolve_right hTt |> mul_eq_zero.mp).resolve_left
      (pow_ne_zero 3 hβ)
  simp only [standingWaveSpace_apply, mul_zero, Real.cosh_zero, Real.cos_zero, Real.sin_zero,
    Real.sinh_zero, mul_one, add_zero] at hd2_0 hd3_0
  have hA2 : A₂ = A₁ := by linarith
  have hA4 : A₄ = A₃ := by linarith
  simp only [standingWaveSpace_apply, mul_one, hA2, hA4] at hd2_1 hd3_1
  have hA13 : A₁ ≠ 0 ∨ A₃ ≠ 0 := by
    by_contra h0; push Not at h0; apply hA; simp [h0.1, h0.2, hA2, hA4]
  exact cos_cosh_eq_one_of_system hA13 (by linarith) (by linarith)

/-- Existence of the fundamental frequency root $\beta_0 \in (3\pi/2, 2\pi)$ of
$\cos \beta \cosh \beta = 1$ via the Intermediate Value Theorem. -/
theorem exists_clamped_root_Ioo :
    ∃ β₀ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi), Real.cos β₀ * Real.cosh β₀ = 1 := by
  let f : ℝ → ℝ := fun β ↦ Real.cos β * Real.cosh β - 1
  have hab : 3 * Real.pi / 2 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hf_cont : ContinuousOn f (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) :=
    ((Real.continuous_cos.mul Real.continuous_cosh).sub continuous_const).continuousOn
  have hfa : f (3 * Real.pi / 2) < 0 := by
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 from by ring, Real.cos_add]
      simp [Real.cos_pi_div_two]
    simp [f, hcos]
  have hfb : 0 < f (2 * Real.pi) := by
    have hcosh := Real.one_lt_cosh.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    simp only [f, Real.cos_two_pi, one_mul, sub_pos]; exact hcosh
  obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := intermediate_value_Ioo hab.le hf_cont ⟨hfa, hfb⟩
  exact ⟨β₀, hβ₀_mem, sub_eq_zero.mp hβ₀_eq⟩

private lemma sinh_gt_sin_of_one_lt {x : ℝ} (hx : 1 < x) : Real.sin x < Real.sinh x := by
  have h1 : 1 < Real.sinh 1 := by
    rw [Real.sinh_eq]; linarith [Real.exp_one_gt_d9, Real.exp_neg_one_lt_half]
  exact (Real.sin_le_one x).trans_lt (h1.trans (Real.sinh_strictMono hx))

/-- Exact clamped standing-wave boundary conditions on `[0, 1]` for any frequency `1 < β₀`
satisfying $\cos \beta_0 \cosh \beta_0 = 1$, with the repaired positive `A₃` and negative `A₄`
signs `A₁ = 1`, `A₂ = -1`, `A₃ = c`, `A₄ = -c`. -/
theorem hasClampedBC_standingWave_of_freq_eq {a b β₀ : ℝ} (hβ₀ : 1 < β₀)
    (hfreq : Real.cos β₀ * Real.cosh β₀ = 1) :
    let c := (Real.cosh β₀ - Real.cos β₀) / (Real.sinh β₀ - Real.sin β₀)
    HasClampedBC 0 1 Set.univ (standingWave a b 1 (-1) c (-c) β₀) := by
  intro c
  have hden : Real.sinh β₀ - Real.sin β₀ ≠ 0 := sub_ne_zero.mpr (sinh_gt_sin_of_one_lt hβ₀).ne'
  have htrig := Real.cosh_sq_sub_sinh_sq β₀
  have hcirc := Real.cos_sq_add_sin_sq β₀
  have hX0 : standingWaveSpace 1 (-1) c (-c) β₀ 0 = 0 := by simp [standingWaveSpace_apply]
  have hdX0 : standingWaveSpace (-c) c (-(-1)) 1 β₀ 0 = 0 := by simp [standingWaveSpace_apply]
  have hX1 : standingWaveSpace 1 (-1) c (-c) β₀ 1 = 0 := by
    simp only [standingWaveSpace_apply, mul_one, c]; field_simp [hden]; ring
  have hdX1 : standingWaveSpace (-c) c (-(-1)) 1 β₀ 1 = 0 := by
    simp only [standingWaveSpace_apply, mul_one, neg_neg, c]
    field_simp [hden]; linear_combination -htrig - hcirc + 2 * hfreq
  refine (hasClampedBC_iff 0 1 Set.univ _).mpr fun t _ ↦ ⟨?_, ?_, ?_, ?_⟩
  · rw [standingWave_apply, hX0, zero_mul]
  · rw [spaceDeriv_standingWave, iteratedDeriv_one_standingWaveSpace, hdX0, mul_zero, zero_mul]
  · rw [standingWave_apply, hX1, zero_mul]
  · rw [spaceDeriv_standingWave, iteratedDeriv_one_standingWaveSpace, hdX1, mul_zero, zero_mul]

/-- Exact free standing-wave boundary conditions on `[0, 1]` for any frequency `1 < β₀`
satisfying $\cos \beta_0 \cosh \beta_0 = 1$, with `A₁ = 1`, `A₂ = 1`, `A₃ = -c`, `A₄ = -c`. -/
theorem hasFreeBC_standingWave_of_freq_eq {a b β₀ : ℝ} (hβ₀ : 1 < β₀)
    (hfreq : Real.cos β₀ * Real.cosh β₀ = 1) :
    let c := (Real.cosh β₀ - Real.cos β₀) / (Real.sinh β₀ - Real.sin β₀)
    HasFreeBC 0 1 Set.univ (standingWave a b 1 1 (-c) (-c) β₀) := by
  intro c
  have hden : Real.sinh β₀ - Real.sin β₀ ≠ 0 := sub_ne_zero.mpr (sinh_gt_sin_of_one_lt hβ₀).ne'
  have htrig := Real.cosh_sq_sub_sinh_sq β₀
  have hcirc := Real.cos_sq_add_sin_sq β₀
  have hd2_0 : standingWaveSpace 1 (-1) (-(-c)) (-c) β₀ 0 = 0 := by simp [standingWaveSpace_apply]
  have hd3_0 : standingWaveSpace (-c) (-(-c)) 1 1 β₀ 0 = 0 := by simp [standingWaveSpace_apply]
  have hd2_1 : standingWaveSpace 1 (-1) (-(-c)) (-c) β₀ 1 = 0 := by
    simp only [standingWaveSpace_apply, mul_one, neg_neg, c]; field_simp [hden]; ring
  have hd3_1 : standingWaveSpace (-c) (-(-c)) 1 1 β₀ 1 = 0 := by
    simp only [standingWaveSpace_apply, mul_one, neg_neg, c]
    field_simp [hden]; linear_combination -htrig - hcirc + 2 * hfreq
  refine (hasFreeBC_iff 0 1 Set.univ _).mpr fun t _ ↦ ⟨?_, ?_, ?_, ?_⟩
  · rw [spaceDeriv_standingWave, iteratedDeriv_two_standingWaveSpace, hd2_0, mul_zero, zero_mul]
  · rw [spaceDeriv_standingWave, iteratedDeriv_three_standingWaveSpace, hd3_0, mul_zero, zero_mul]
  · rw [spaceDeriv_standingWave, iteratedDeriv_two_standingWaveSpace, hd2_1, mul_zero, zero_mul]
  · rw [spaceDeriv_standingWave, iteratedDeriv_three_standingWaveSpace, hd3_1, mul_zero, zero_mul]

private lemma standingWave_c_pos {β₀ : ℝ} (hβ₀ : 1 < β₀) :
    0 < (Real.cosh β₀ - Real.cos β₀) / (Real.sinh β₀ - Real.sin β₀) := by
  have hnum : 0 < Real.cosh β₀ - Real.cos β₀ := by
    linarith [Real.one_lt_cosh.mpr (by linarith : β₀ ≠ 0), Real.cos_le_one β₀]
  exact div_pos hnum (sub_pos.mpr (sinh_gt_sin_of_one_lt hβ₀))

/-- Existence of a nontrivial standing wave on `[0, 1]` solving the homogeneous beam PDE and
satisfying `HasClampedBC 0 1 Set.univ` with positive `c`. -/
theorem exists_clamped_standingWave {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ β₀ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
      let c := (Real.cosh β₀ - Real.cos β₀) / (Real.sinh β₀ - Real.sin β₀)
      0 < c ∧
      IsHomogBeamSol a b 0 1 Set.univ (standingWave a b 1 (-1) c (-c) β₀) ∧
      HasClampedBC 0 1 Set.univ (standingWave a b 1 (-1) c (-c) β₀) := by
  obtain ⟨β₀, hβ₀, hfreq⟩ := exists_clamped_root_Ioo
  have h1lt : 1 < β₀ := by linarith [hβ₀.1, Real.pi_gt_three]
  exact ⟨β₀, hβ₀, standingWave_c_pos h1lt,
    isHomogBeamSol_standingWave ha hb _ _ _ _ β₀ 0 1 Set.univ,
    hasClampedBC_standingWave_of_freq_eq h1lt hfreq⟩

/-- Existence of a nontrivial standing wave on `[0, 1]` solving the homogeneous beam PDE and
satisfying `HasFreeBC 0 1 Set.univ` with positive `c`. -/
theorem exists_free_standingWave {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ β₀ ∈ Set.Ioo (3 * Real.pi / 2) (2 * Real.pi),
      let c := (Real.cosh β₀ - Real.cos β₀) / (Real.sinh β₀ - Real.sin β₀)
      0 < c ∧
      IsHomogBeamSol a b 0 1 Set.univ (standingWave a b 1 1 (-c) (-c) β₀) ∧
      HasFreeBC 0 1 Set.univ (standingWave a b 1 1 (-c) (-c) β₀) := by
  obtain ⟨β₀, hβ₀, hfreq⟩ := exists_clamped_root_Ioo
  have h1lt : 1 < β₀ := by linarith [hβ₀.1, Real.pi_gt_three]
  exact ⟨β₀, hβ₀, standingWave_c_pos h1lt,
    isHomogBeamSol_standingWave ha hb _ _ _ _ β₀ 0 1 Set.univ,
    hasFreeBC_standingWave_of_freq_eq h1lt hfreq⟩

private lemma iteratedDeriv_two_const_mul_cos (c ω t : ℝ) :
    iteratedDeriv 2 (fun s ↦ c * Real.cos (ω * s)) t = -(c * ω ^ 2 * Real.cos (ω * t)) := by
  have h1 : ∀ s, deriv (fun r ↦ c * Real.cos (ω * r)) s = -(c * ω) * Real.sin (ω * s) := by
    intro s
    have hd := ((Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id' s).const_mul ω)).const_mul c
    dsimp only [Function.comp_def] at hd; rw [hd.deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext h1]
  have hd := ((Real.hasDerivAt_sin (ω * t)).comp t
    ((hasDerivAt_id' t).const_mul ω)).const_mul (-(c * ω))
  dsimp only [Function.comp_def] at hd; rw [hd.deriv]; ring

private lemma freq_match_of_cos_eq {c₁ c₂ ω₁ ω₂ : ℝ} (hc₁ : c₁ ≠ 0)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) {I : Set ℝ} (hI : (interior I).Nonempty)
    (heq : ∀ t ∈ I, c₁ * Real.cos (ω₁ * t) = c₂ * Real.cos (ω₂ * t)) : ω₁ = ω₂ := by
  have hcos_ne_ex : ∃ t₀ ∈ interior I, Real.cos (ω₁ * t₀) ≠ 0 := by
    by_contra hnone; push Not at hnone; obtain ⟨s, hs⟩ := hI
    have hev : (fun t ↦ Real.cos (ω₁ * t)) =ᶠ[𝓝 s] 0 :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hs) hnone
    have hderiv0 : deriv (fun t ↦ Real.cos (ω₁ * t)) s = 0 := by
      rw [hev.deriv_eq, deriv_zero, Pi.zero_apply]
    have hd := (Real.hasDerivAt_cos (ω₁ * s)).comp s ((hasDerivAt_id' s).const_mul ω₁)
    dsimp only [Function.comp_def] at hd
    rw [hd.deriv, neg_mul, mul_one, neg_eq_zero, mul_eq_zero] at hderiv0
    rcases hderiv0 with hsin0 | hω0
    · have h1 := Real.sin_sq_add_cos_sq (ω₁ * s); rw [hsin0, hnone s hs] at h1; norm_num at h1
    · have h0 := hnone s hs; rw [hω0, zero_mul, Real.cos_zero] at h0; norm_num at h0
  obtain ⟨t₀, ht₀, hcos_ne⟩ := hcos_ne_ex
  have hev : (fun t ↦ c₁ * Real.cos (ω₁ * t)) =ᶠ[𝓝 t₀] (fun t ↦ c₂ * Real.cos (ω₂ * t)) :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds ht₀) fun t ht ↦ heq t (interior_subset ht)
  have hder2 := hev.iteratedDeriv_eq 2
  rw [iteratedDeriv_two_const_mul_cos, iteratedDeriv_two_const_mul_cos] at hder2
  have hsq_zero : c₁ * (ω₁ ^ 2 - ω₂ ^ 2) * Real.cos (ω₁ * t₀) = 0 := by
    linear_combination -hder2 - ω₂ ^ 2 * (heq t₀ (interior_subset ht₀))
  have h2 := ((mul_eq_zero.mp ((mul_eq_zero.mp hsq_zero).resolve_right hcos_ne)).resolve_left hc₁)
  exact (sq_eq_sq₀ hω₁ hω₂).mp (by linarith)

private lemma exists_nonzero_interface_coeff {a A₁ A₂ A₃ A₄ β : ℝ} (ha : a ≠ 0) (hβ : β ≠ 0)
    (hA : (A₁, A₂, A₃, A₄) ≠ (0, 0, 0, 0)) :
    A₁ + A₂ ≠ 0 ∨ β * (A₃ + A₄) ≠ 0 ∨ a * β ^ 2 * (A₁ - A₂) ≠ 0 ∨
      a * β ^ 3 * (A₄ - A₃) ≠ 0 := by
  by_contra h0; push Not at h0
  have h34a : A₃ + A₄ = 0 := (mul_eq_zero.mp h0.2.1).resolve_left hβ
  have h12b : A₁ - A₂ = 0 :=
    (mul_eq_zero.mp h0.2.2.1).resolve_left (mul_ne_zero ha (pow_ne_zero 2 hβ))
  have h34b : A₄ - A₃ = 0 :=
    (mul_eq_zero.mp h0.2.2.2).resolve_left (mul_ne_zero ha (pow_ne_zero 3 hβ))
  apply hA; ext <;> dsimp only <;> linarith [h0.1]

/-- Frequency matching $\beta_1^2 \sqrt{a_1 / b_1} = \beta_2^2 \sqrt{a_2 / b_2}$ for two
coupled standing waves satisfying `HasBeamInterfaceConds` across $x = 0$ on a time domain
with nonempty interior. -/
theorem piecewise_ring_freq_matching
    {a₁ a₂ b₁ b₂ A₁₁ A₁₂ A₁₃ A₁₄ A₂₁ A₂₂ A₂₃ A₂₄ β₁ β₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hA : (A₁₁, A₁₂, A₁₃, A₁₄) ≠ (0, 0, 0, 0) ∨ (A₂₁, A₂₂, A₂₃, A₂₄) ≠ (0, 0, 0, 0))
    {I : Set ℝ} (hI : (interior I).Nonempty)
    (hint : HasBeamInterfaceConds a₁ a₂ I
      (standingWave a₁ b₁ A₁₁ A₁₂ A₁₃ A₁₄ β₁)
      (standingWave a₂ b₂ A₂₁ A₂₂ A₂₃ A₂₄ β₂)) :
    β₁ ^ 2 * Real.sqrt (a₁ / b₁) = β₂ ^ 2 * Real.sqrt (a₂ / b₂) := by
  let ω₁ := β₁ ^ 2 * Real.sqrt (a₁ / b₁)
  let ω₂ := β₂ ^ 2 * Real.sqrt (a₂ / b₂)
  have hω₁ : 0 ≤ ω₁ := mul_nonneg (sq_nonneg β₁) (Real.sqrt_pos.mpr (div_pos ha₁ hb₁)).le
  have hω₂ : 0 ≤ ω₂ := mul_nonneg (sq_nonneg β₂) (Real.sqrt_pos.mpr (div_pos ha₂ hb₂)).le
  have hint' := (hasBeamInterfaceConds_iff a₁ a₂ I _ _).mp hint
  have h0_eq : ∀ t ∈ I, (A₁₁ + A₁₂) * Real.cos (ω₁ * t) = (A₂₁ + A₂₂) * Real.cos (ω₂ * t) :=
    fun t ht ↦ by simpa [ω₁, ω₂, standingWave_apply, standingWaveSpace_apply,
      standingWaveTime_apply] using (hint' t ht).1
  have h1_eq : ∀ t ∈ I,
      (β₁ * (A₁₃ + A₁₄)) * Real.cos (ω₁ * t) = (β₂ * (A₂₃ + A₂₄)) * Real.cos (ω₂ * t) := by
    intro t ht; have h := (hint' t ht).2.1
    rw [spaceDeriv_standingWave, spaceDeriv_standingWave,
      iteratedDeriv_one_standingWaveSpace, iteratedDeriv_one_standingWaveSpace] at h
    simpa [ω₁, ω₂, standingWaveSpace_apply, standingWaveTime_apply, add_comm, mul_assoc] using h
  have h2_eq : ∀ t ∈ I, (a₁ * β₁ ^ 2 * (A₁₁ - A₁₂)) * Real.cos (ω₁ * t) =
      (a₂ * β₂ ^ 2 * (A₂₁ - A₂₂)) * Real.cos (ω₂ * t) := by
    intro t ht; have h := (hint' t ht).2.2.1
    rw [spaceDeriv_standingWave, spaceDeriv_standingWave,
      iteratedDeriv_two_standingWaveSpace, iteratedDeriv_two_standingWaveSpace] at h
    simpa [ω₁, ω₂, standingWaveSpace_apply, standingWaveTime_apply,
      sub_eq_add_neg, mul_assoc] using h
  have h3_eq : ∀ t ∈ I, (a₁ * β₁ ^ 3 * (A₁₄ - A₁₃)) * Real.cos (ω₁ * t) =
      (a₂ * β₂ ^ 3 * (A₂₄ - A₂₃)) * Real.cos (ω₂ * t) := by
    intro t ht; have h := (hint' t ht).2.2.2
    rw [spaceDeriv_standingWave, spaceDeriv_standingWave,
      iteratedDeriv_three_standingWaveSpace, iteratedDeriv_three_standingWaveSpace] at h
    simpa [ω₁, ω₂, standingWaveSpace_apply, standingWaveTime_apply,
      sub_eq_add_neg, mul_assoc] using h
  rcases hA with hA₁ | hA₂
  · rcases exists_nonzero_interface_coeff ha₁.ne' hβ₁ hA₁ with hc | hc | hc | hc
    · exact freq_match_of_cos_eq hc hω₁ hω₂ hI h0_eq
    · exact freq_match_of_cos_eq hc hω₁ hω₂ hI h1_eq
    · exact freq_match_of_cos_eq hc hω₁ hω₂ hI h2_eq
    · exact freq_match_of_cos_eq hc hω₁ hω₂ hI h3_eq
  · rcases exists_nonzero_interface_coeff ha₂.ne' hβ₂ hA₂ with hc | hc | hc | hc
    · exact (freq_match_of_cos_eq hc hω₂ hω₁ hI fun t ht ↦ (h0_eq t ht).symm).symm
    · exact (freq_match_of_cos_eq hc hω₂ hω₁ hI fun t ht ↦ (h1_eq t ht).symm).symm
    · exact (freq_match_of_cos_eq hc hω₂ hω₁ hI fun t ht ↦ (h2_eq t ht).symm).symm
    · exact (freq_match_of_cos_eq hc hω₂ hω₁ hI fun t ht ↦ (h3_eq t ht).symm).symm

/-- Smooth standing-wave counterexample on $[-1, 0] \cup [0, 1]$ with $a_1 = a_2 = b_1 = b_2 = 1$:
$u_1(x, t) = u_2(x, t) = \cos t (\cosh x + \cos x)$ solves `IsHomogBeamSol` on both blocks and
satisfies `HasBeamInterfaceConds` across $x = 0$, yet at $t_0 = \pi / 4$ the piecewise energy
derivative equals $2 \cdot \mathrm{singleFlux} \ne \mathrm{singleFlux}$. -/
theorem piecewiseEnergy_deriv_ne_singleFlux_counterexample :
    let u₁ : ℝ → ℝ → ℝ := fun x t ↦ Real.cos t * (Real.cosh x + Real.cos x)
    let u₂ : ℝ → ℝ → ℝ := u₁
    let t₀ : ℝ := Real.pi / 4
    let singleFlux : ℝ :=
      1 * ((mixedTimeSpaceDeriv 1 u₁ 0 t₀ * spaceDeriv 2 u₁ 0 t₀ -
              timeDeriv u₁ 0 t₀ * spaceDeriv 3 u₁ 0 t₀) -
            (mixedTimeSpaceDeriv 1 u₁ (-1) t₀ * spaceDeriv 2 u₁ (-1) t₀ -
              timeDeriv u₁ (-1) t₀ * spaceDeriv 3 u₁ (-1) t₀)) +
        1 * ((mixedTimeSpaceDeriv 1 u₂ 1 t₀ * spaceDeriv 2 u₂ 1 t₀ -
                timeDeriv u₂ 1 t₀ * spaceDeriv 3 u₂ 1 t₀) -
              (mixedTimeSpaceDeriv 1 u₂ 0 t₀ * spaceDeriv 2 u₂ 0 t₀ -
                timeDeriv u₂ 0 t₀ * spaceDeriv 3 u₂ 0 t₀))
    IsHomogBeamSol 1 1 (-1) 0 Set.univ u₁ ∧
      IsHomogBeamSol 1 1 0 1 Set.univ u₂ ∧
      HasBeamInterfaceConds 1 1 Set.univ u₁ u₂ ∧
      HasDerivAt (contPiecewiseEnergy 1 1 1 1 (-1) 1 u₁ u₂) (2 * singleFlux) t₀ ∧
      deriv (contPiecewiseEnergy 1 1 1 1 (-1) 1 u₁ u₂) t₀ ≠ singleFlux := by
  intro u₁ u₂ t₀ singleFlux
  have hu₁_eq : u₁ = standingWave 1 1 1 1 0 0 1 := by
    ext x t
    simp only [u₁, standingWave_apply, standingWaveSpace_apply, standingWaveTime_apply,
      div_self one_ne_zero, Real.sqrt_one, one_pow, one_mul, zero_mul, add_zero]
    ring
  have hsol₁ : IsHomogBeamSol 1 1 (-1) 0 Set.univ u₁ :=
    hu₁_eq ▸ isHomogBeamSol_standingWave zero_lt_one zero_lt_one _ _ _ _ _ (-1) 0 Set.univ
  have hsol₂ : IsHomogBeamSol 1 1 0 1 Set.univ u₂ :=
    show IsHomogBeamSol 1 1 0 1 Set.univ u₁ from
      hu₁_eq ▸ isHomogBeamSol_standingWave zero_lt_one zero_lt_one _ _ _ _ _ 0 1 Set.univ
  have hint : HasBeamInterfaceConds 1 1 Set.univ u₁ u₂ :=
    (hasBeamInterfaceConds_iff 1 1 Set.univ u₁ u₂).mpr fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  have hder := hasDerivAt_contPiecewiseEnergy (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one
    isOpen_univ hsol₁ hsol₂ (Set.mem_univ t₀)
  have hder' : HasDerivAt (contPiecewiseEnergy 1 1 1 1 (-1) 1 u₁ u₂) (2 * singleFlux) t₀ := by
    convert hder using 1; simp only [singleFlux]; ring
  have hutx_m1 : mixedTimeSpaceDeriv 1 u₁ (-1) t₀ = (Real.sinh 1 - Real.sin 1) * Real.sin t₀ := by
    rw [hu₁_eq, mixedTimeSpaceDeriv_one_standingWave, deriv_standingWaveSpace,
      deriv_standingWaveTime]
    simp only [standingWaveSpace_apply, div_self one_ne_zero, Real.sqrt_one, one_pow, one_mul,
      zero_mul, zero_add]
    rw [Real.sin_neg, Real.sinh_neg]; ring
  have hutx_p1 : mixedTimeSpaceDeriv 1 u₁ 1 t₀ = -(Real.sinh 1 - Real.sin 1) * Real.sin t₀ := by
    rw [hu₁_eq, mixedTimeSpaceDeriv_one_standingWave, deriv_standingWaveSpace,
      deriv_standingWaveTime]
    simp only [standingWaveSpace_apply, div_self one_ne_zero, Real.sqrt_one, one_pow, one_mul,
      zero_mul, zero_add]
    ring
  have hut_m1 : timeDeriv u₁ (-1) t₀ = -(Real.cosh 1 + Real.cos 1) * Real.sin t₀ := by
    rw [hu₁_eq, timeDeriv_standingWave, deriv_standingWaveTime]
    simp only [standingWaveSpace_apply, div_self one_ne_zero, Real.sqrt_one, one_pow, one_mul,
      zero_mul, add_zero]
    rw [Real.cosh_neg, Real.cos_neg]; ring
  have hut_p1 : timeDeriv u₁ 1 t₀ = -(Real.cosh 1 + Real.cos 1) * Real.sin t₀ := by
    rw [hu₁_eq, timeDeriv_standingWave, deriv_standingWaveTime]
    simp only [standingWaveSpace_apply, div_self one_ne_zero, Real.sqrt_one, one_pow, one_mul,
      zero_mul, add_zero]
    ring
  have huxx_m1 : spaceDeriv 2 u₁ (-1) t₀ = (Real.cosh 1 - Real.cos 1) * Real.cos t₀ := by
    rw [hu₁_eq, spaceDeriv_standingWave, iteratedDeriv_two_standingWaveSpace]
    simp only [standingWaveSpace_apply, standingWaveTime_apply, div_self one_ne_zero,
      Real.sqrt_one, one_pow, one_mul, neg_zero, zero_mul, add_zero]
    rw [Real.cosh_neg, Real.cos_neg]; ring
  have huxx_p1 : spaceDeriv 2 u₁ 1 t₀ = (Real.cosh 1 - Real.cos 1) * Real.cos t₀ := by
    rw [hu₁_eq, spaceDeriv_standingWave, iteratedDeriv_two_standingWaveSpace]
    simp only [standingWaveSpace_apply, standingWaveTime_apply, div_self one_ne_zero,
      Real.sqrt_one, one_pow, one_mul, neg_zero, zero_mul, add_zero]
    ring
  have huxxx_m1 : spaceDeriv 3 u₁ (-1) t₀ = -(Real.sinh 1 + Real.sin 1) * Real.cos t₀ := by
    rw [hu₁_eq, spaceDeriv_standingWave, iteratedDeriv_three_standingWaveSpace]
    simp only [standingWaveSpace_apply, standingWaveTime_apply, div_self one_ne_zero,
      Real.sqrt_one, one_pow, one_mul, neg_zero, zero_mul, zero_add]
    rw [Real.sin_neg, Real.sinh_neg]; ring
  have huxxx_p1 : spaceDeriv 3 u₁ 1 t₀ = (Real.sinh 1 + Real.sin 1) * Real.cos t₀ := by
    rw [hu₁_eq, spaceDeriv_standingWave, iteratedDeriv_three_standingWaveSpace]
    simp only [standingWaveSpace_apply, standingWaveTime_apply, div_self one_ne_zero,
      Real.sqrt_one, one_pow, one_mul, neg_zero, zero_mul, zero_add]
    ring
  have huxx_0 : spaceDeriv 2 u₁ 0 t₀ = 0 := by
    rw [hu₁_eq, spaceDeriv_standingWave, iteratedDeriv_two_standingWaveSpace]
    simp [standingWaveSpace_apply]
  have huxxx_0 : spaceDeriv 3 u₁ 0 t₀ = 0 := by
    rw [hu₁_eq, spaceDeriv_standingWave, iteratedDeriv_three_standingWaveSpace]
    simp [standingWaveSpace_apply]
  have hflux_eq : singleFlux = 2 * (Real.sinh 1 * Real.cos 1 + Real.cosh 1 * Real.sin 1) := by
    have htrig : 2 * (Real.sin t₀ * Real.cos t₀) = 1 := by
      simp only [t₀, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring_nf; norm_num
    calc
      singleFlux = 2 * (2 * (Real.sin t₀ * Real.cos t₀)) *
          (Real.sinh 1 * Real.cos 1 + Real.cosh 1 * Real.sin 1) := by
        simp only [singleFlux, u₂, huxx_0, huxxx_0, hutx_m1, hutx_p1, huxx_m1, huxx_p1,
          hut_m1, hut_p1, huxxx_m1, huxxx_p1]
        ring
      _ = 2 * (Real.sinh 1 * Real.cos 1 + Real.cosh 1 * Real.sin 1) := by rw [htrig, mul_one]
  have hflux_pos : 0 < singleFlux := by
    rw [hflux_eq]
    have hsin1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    have hcos1 := Real.cos_pos_of_mem_Ioo (x := 1)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    have hsinh1 := Real.sinh_pos_iff.mpr zero_lt_one
    have hcosh1 := Real.cosh_pos 1
    positivity
  refine ⟨hsol₁, hsol₂, hint, hder', ?_⟩
  rw [hder'.deriv]; linarith

/-- Standing-wave sign-swap witness on $[0, 1]$: for $a, b > 0$ and the coefficients
$A_1 = 1$, $A_2 = -1$, $A_3 = -0.982502214576238$, $A_4 = 0.982502214576238$,
$\beta = 4.730040744862704$, `standingWave` solves `IsHomogBeamSol a b 0 1 Set.univ`, yet the
right-endpoint spatial value $X(1)$ exceeds `100` rather than vanishing, refuting
`HasClampedBC 0 1 Set.univ`. -/
theorem clampedStandingWave_printedSign_not_hasClampedBC {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsHomogBeamSol a b 0 1 Set.univ
        (standingWave a b 1 (-1) (-0.982502214576238) 0.982502214576238 4.730040744862704) ∧
      100 < standingWaveSpace 1 (-1) (-0.982502214576238) 0.982502214576238
          4.730040744862704 1 ∧
      ¬ HasClampedBC 0 1 Set.univ
        (standingWave a b 1 (-1) (-0.982502214576238) 0.982502214576238
          4.730040744862704) := by
  let c : ℝ := 0.982502214576238
  let β : ℝ := 4.730040744862704
  have hexp_1 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 4 := by
    have h4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using h4
  have hexp_frac : (2.0135 : ℝ) ≤ Real.exp (7 / 10) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 6
    have hnum : (2.0135 : ℝ) ≤ ∑ i ∈ Finset.range 6, (7 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnum.trans hsum
  have hexp_β : (109.9 : ℝ) ≤ Real.exp β := by
    have h47 : (109.9 : ℝ) ≤ Real.exp (4 + 7 / 10) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos (4 : ℝ), Real.exp_pos (7 / 10 : ℝ)]
    exact h47.trans (Real.exp_le_exp.mpr (by norm_num [β]))
  have hc_pos : 0 < c := by norm_num [c]
  have hc_lt : c < 1 := by norm_num [c]
  have hcosh_sinh : (1 + c) * Real.exp β / 2 ≤ Real.cosh β + c * Real.sinh β := by
    have hdiff : Real.cosh β + c * Real.sinh β - (1 + c) * Real.exp β / 2 =
        (1 - c) * Real.exp (-β) / 2 := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp_neg : 0 < (1 - c) * Real.exp (-β) / 2 := by positivity
    linarith
  have hcos_le : -1 ≤ -Real.cos β := neg_le_neg (Real.cos_le_one β)
  have hsin_le : -(c * Real.sin β) ≥ -c := by nlinarith [Real.sin_le_one β]
  have hgt : 100 < standingWaveSpace 1 (-1) (-c) c β 1 := by
    simp only [standingWaveSpace_apply, one_mul, mul_one, neg_mul]
    have hlow : 100 < (1 + c) * Real.exp β / 2 - 1 - c := by
      have : (1 + c) * 109.9 / 2 - 1 - c ≤ (1 + c) * Real.exp β / 2 - 1 - c := by gcongr
      norm_num [c] at this; linarith
    calc
      (100 : ℝ) < (1 + c) * Real.exp β / 2 - 1 - c := hlow
      _ ≤ Real.cosh β + c * Real.sinh β - 1 - c := by gcongr
      _ ≤ Real.cosh β + -Real.cos β + -(c * Real.sin β) + c * Real.sinh β := by
        have hstep := add_le_add hcos_le hsin_le; linarith
  refine ⟨isHomogBeamSol_standingWave ha hb _ _ _ _ _ 0 1 Set.univ, hgt, fun hbc ↦ ?_⟩
  have h1 := ((hasClampedBC_iff 0 1 Set.univ _).mp hbc 0 (Set.mem_univ 0)).2.2.1
  simp only [standingWave_apply, standingWaveTime_zero, mul_one] at h1
  dsimp only [c, β] at hgt; linarith

end StandingWave

end Papers.arxiv_2210_13131
