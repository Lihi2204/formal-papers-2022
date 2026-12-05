module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06932.GaudinDefs
public import Papers.arxiv_2212_06932.GaudinSymmetry
public import Papers.arxiv_2212_06932.OscillatoryGaussian
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `λ`-Twisted Gaudin Intertwining and Closed-Form Four-Point Kernel

This module formalizes the `λ`-twisted generalization of the Gaiotto multiplication kernel from
Daniil Klyuev and Sanjay Raman, *Multiplication Kernels for the Analytic Langlands Program in
Genus Zero* (`arXiv:2212.06932`):

1. **Exact pointwise Wirtinger integration-by-parts identity for all `n`**:
   Computing the action of `twistedGaudinOpNoConst t μ r` on the oscillatory integrand
   `E(A(x, y, z; t), u) * M_μ(u)` (with `μ_i = n_i + 1 = -λ_i` and
   `M_μ(u) = ∏ i, |u_i|^{2 (μ_i - 1)}`), expressing the difference between the `y`- and `z`-actions
   (and likewise `x` vs `y`) as an exact total Wirtinger divergence in `u` plus a manifestly
   `y ↔ z`-symmetric polynomial `twistedReducedPoly`.
2. **Unconditional closed-form `n = 3` (four marked points) twisted kernel**:
   Defining the explicit power-product kernel `twistedKernelN3 μ x y z t`, showing it recovers
   `2 * |det A|⁻¹` at `μ = 1`, proving unconditionally that `twistedGaudinOp t μ r` intertwines
   the `x`, `y`, and `z` actions on `twistedKernelN3` for all `μ` and injective `x, y, z, t`, and
   giving explicit `n = 3` counterexamples showing that `paperL547TwistedGaudinOp` fails to
   intertwine `twistedKernelN3` for both `-μ` and `+μ`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2212_06932

open scoped ComplexConjugate Matrix

/-! ## Section 1: Private Wirtinger Calculus and Algebraic Helpers -/

section PrivateHelpers

private theorem diffAt_proj_C {n : ℕ} (i : Fin n) (y : Fin n → ℂ) :
    DifferentiableAt ℂ (fun z : Fin n → ℂ ↦ z i) y :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).differentiableAt

private theorem diffAt_proj_R {n : ℕ} (i : Fin n) (y : Fin n → ℂ) :
    DifferentiableAt ℝ (fun z : Fin n → ℂ ↦ z i) y :=
  (diffAt_proj_C i y).restrictScalars ℝ

private theorem holoPartial_conj_of_diffAt {n : ℕ} (r : Fin n) {f : (Fin n → ℂ) → ℂ}
    {y : Fin n → ℂ} (hf : DifferentiableAt ℂ f y) :
    holoPartial r (fun z ↦ conj (f z)) y = 0 := by
  have h1 := antiHoloPartial_conj r (fun z ↦ conj (f z)) y
  rw [show (fun z ↦ conj (conj (f z))) = f from funext fun z ↦ star_star (f z)] at h1
  have h3 : antiHoloPartial r f y = 0 := by
    rw [antiHoloPartial_apply, hf.conjWirtingerDeriv_eq_zero]; rfl
  simpa using congrArg conj (h1.symm.trans h3)

private theorem diffAt_conj_comp {n : ℕ} {f : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f y) : DifferentiableAt ℝ (fun z ↦ conj (f z)) y :=
  Complex.conjCLE.differentiableAt.comp y (hf.restrictScalars ℝ)

private theorem holoPartial_cexp_comp {n : ℕ} (r : Fin n) {φ : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hφ : DifferentiableAt ℝ φ y) :
    holoPartial r (fun z ↦ Complex.exp (φ z)) y = Complex.exp (φ y) * holoPartial r φ y := by
  have hcomp :=
    ((Complex.hasDerivAt_exp (φ y)).hasFDerivAt.restrictScalars ℝ).comp y hφ.hasFDerivAt
  rw [holoPartial_apply, holoPartial_apply, TauCeti.wirtingerDeriv_apply,
    TauCeti.wirtingerDeriv_apply,
    show fderiv ℝ (fun z ↦ Complex.exp (φ z)) y = _ from hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

private theorem diffAt_exp_sub_conj {n : ℕ} {φ : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hφ : DifferentiableAt ℂ φ y) :
    DifferentiableAt ℝ (fun z ↦ Complex.exp (φ z - conj (φ z))) y :=
  ((Complex.hasDerivAt_exp _).differentiableAt.restrictScalars ℝ).comp y
    ((hφ.restrictScalars ℝ).fun_sub (diffAt_conj_comp hφ))

private theorem holoPartial_exp_sub_conj {n : ℕ} (r : Fin n) {φ : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hφ : DifferentiableAt ℂ φ y) :
    holoPartial r (fun z ↦ Complex.exp (φ z - conj (φ z))) y =
      holoPartial r φ y * Complex.exp (φ y - conj (φ y)) := by
  rw [holoPartial_cexp_comp r ((hφ.restrictScalars ℝ).fun_sub (diffAt_conj_comp hφ)),
    holoPartial_sub r (hφ.restrictScalars ℝ) (diffAt_conj_comp hφ),
    holoPartial_conj_of_diffAt r hφ, sub_zero, mul_comm]

private theorem hasFDerivAt_real_log_norm {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (fun z : ℂ ↦ Real.log ‖z‖)
      ((Complex.normSq w)⁻¹ • (w.re • Complex.reCLM + w.im • Complex.imCLM)) w := by
  have hre : HasFDerivAt (fun z : ℂ ↦ z.re * z.re) ((2 * w.re) • Complex.reCLM) w :=
    (Complex.reCLM.hasFDerivAt.fun_mul Complex.reCLM.hasFDerivAt (x := w)).congr_fderiv
      (by ext v; simp [Complex.reCLM_apply]; ring)
  have him : HasFDerivAt (fun z : ℂ ↦ z.im * z.im) ((2 * w.im) • Complex.imCLM) w :=
    (Complex.imCLM.hasFDerivAt.fun_mul Complex.imCLM.hasFDerivAt (x := w)).congr_fderiv
      (by ext v; simp [Complex.imCLM_apply]; ring)
  have hsq : HasFDerivAt (fun z : ℂ ↦ Complex.normSq z)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
    simpa only [Complex.normSq_apply] using hre.fun_add him
  rw [show (fun z : ℂ ↦ Real.log ‖z‖) = fun z : ℂ ↦ (1 / 2 : ℝ) * Real.log (Complex.normSq z) by
    ext z; rw [Complex.normSq_eq_norm_sq, Real.log_pow]; push_cast; ring]
  refine (((Real.hasDerivAt_log (Complex.normSq_pos.mpr hw).ne').comp_hasFDerivAt w hsq
    ).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private theorem hasFDerivAt_ofReal_log_norm_comp {n : ℕ} {g : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (hg : DifferentiableAt ℂ g y) (hgy : g y ≠ 0) :
    HasFDerivAt (fun z ↦ (Real.log ‖g z‖ : ℂ))
      (Complex.ofRealCLM.comp (((Complex.normSq (g y))⁻¹ •
        ((g y).re • Complex.reCLM + (g y).im • Complex.imCLM)).comp
          ((fderiv ℂ g y).restrictScalars ℝ))) y :=
  (Complex.ofRealCLM.hasFDerivAt.comp (g y) (hasFDerivAt_real_log_norm hgy)).comp y
    (hg.hasFDerivAt.restrictScalars ℝ)

private theorem holoPartial_ofReal_log_norm_comp {n : ℕ} (r : Fin n) {g : (Fin n → ℂ) → ℂ}
    {y : Fin n → ℂ} (hg : DifferentiableAt ℂ g y) (hgy : g y ≠ 0) :
    holoPartial r (fun z ↦ (Real.log ‖g z‖ : ℂ)) y = (2 : ℂ)⁻¹ * (holoPartial r g y / g y) := by
  rw [holoPartial_apply, TauCeti.wirtingerDeriv_apply,
    (hasFDerivAt_ofReal_log_norm_comp hg hgy).fderiv, holoPartial_eq_fderiv r hg]
  set w : ℂ := g y; set a : ℂ := fderiv ℂ g y (Pi.single r 1)
  have hIa : fderiv ℂ g y (Complex.I • Pi.single r 1) = Complex.I * a := by rw [map_smul]; rfl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    smul_apply, add_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    smul_eq_mul, hIa]
  have hnum :
      (((Complex.normSq w)⁻¹ * (w.re * a.re + w.im * a.im) : ℝ) : ℂ) -
        Complex.I * (((Complex.normSq w)⁻¹ * (w.re * (Complex.I * a).re +
          w.im * (Complex.I * a).im) : ℝ) : ℂ) =
      ((Complex.normSq w : ℝ) : ℂ)⁻¹ * (conj w * a) := by
    apply Complex.ext <;> simp; ring
  rw [hnum, show ((Complex.normSq w : ℝ) : ℂ) = w * conj w from (Complex.mul_conj w).symm]
  have hcne : conj w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hgy
  field_simp [hgy, hcne]

private theorem diffAt_norm_cpow_comp {n : ℕ} {g : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (p : ℂ) (hg : DifferentiableAt ℂ g y) (hgy : g y ≠ 0) :
    DifferentiableAt ℝ (fun z ↦ ((‖g z‖ : ℝ) : ℂ) ^ p) y := by
  have hev : (fun z ↦ ((‖g z‖ : ℝ) : ℂ) ^ p) =ᶠ[nhds y]
      fun z ↦ Complex.exp ((Real.log ‖g z‖ : ℂ) * p) := by
    filter_upwards [hg.continuousAt.eventually_ne hgy] with z hz
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),
      Complex.ofReal_log (norm_nonneg _)]
  exact (((Complex.hasDerivAt_exp _).differentiableAt.restrictScalars ℝ).comp y
    ((hasFDerivAt_ofReal_log_norm_comp hg hgy).differentiableAt.fun_mul
      (differentiableAt_const p))).congr_of_eventuallyEq hev

private theorem holoPartial_norm_cpow_comp {n : ℕ} (r : Fin n) {g : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ}
    (p : ℂ) (hg : DifferentiableAt ℂ g y) (hgy : g y ≠ 0) :
    holoPartial r (fun z ↦ ((‖g z‖ : ℝ) : ℂ) ^ p) y =
      (p / 2) * (holoPartial r g y / g y) * ((‖g y‖ : ℝ) : ℂ) ^ p := by
  have hev : (fun z ↦ ((‖g z‖ : ℝ) : ℂ) ^ p) =ᶠ[nhds y]
      fun z ↦ Complex.exp ((Real.log ‖g z‖ : ℂ) * p) := by
    filter_upwards [hg.continuousAt.eventually_ne hgy] with z hz
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),
      Complex.ofReal_log (norm_nonneg _)]
  have hlog := (hasFDerivAt_ofReal_log_norm_comp hg hgy).differentiableAt
  rw [holoPartial_congr_of_eventuallyEq r hev,
    holoPartial_cexp_comp r (hlog.fun_mul (differentiableAt_const p)),
    holoPartial_mul r hlog (differentiableAt_const p), holoPartial_const, mul_zero, add_zero,
    holoPartial_ofReal_log_norm_comp r hg hgy, Complex.ofReal_log (norm_nonneg (g y)),
    ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hgy))]
  ring

private theorem diffAt_finset_prod {ι : Type*} {n : ℕ} (s : Finset ι)
    {f : ι → (Fin n → ℂ) → ℂ} {y : Fin n → ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    DifferentiableAt ℝ (fun z ↦ ∏ i ∈ s, f i z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [show (fun z ↦ ∏ i ∈ insert a t, f i z) = fun z ↦ f a z * ∏ i ∈ t, f i z from
      funext fun z ↦ Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).fun_mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem holoPartial_finset_sum {ι : Type*} {n : ℕ} (r : Fin n) (s : Finset ι)
    {f : ι → (Fin n → ℂ) → ℂ} {y : Fin n → ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) y) :
    holoPartial r (fun z ↦ ∑ i ∈ s, f i z) y = ∑ i ∈ s, holoPartial r (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hft : ∀ i ∈ t, DifferentiableAt ℝ (f i) y :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z from
        funext fun z ↦ Finset.sum_insert ha,
      holoPartial_add r (hf a (Finset.mem_insert_self a t)) (DifferentiableAt.fun_sum hft),
      Finset.sum_insert ha, ih hft]

private theorem holoPartial_finset_prod_eq_zero {ι : Type*} {n : ℕ} (k : Fin n) (s : Finset ι)
    {f : ι → (Fin n → ℂ) → ℂ} {u : Fin n → ℂ}
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (f i) u) (h0 : ∀ i ∈ s, holoPartial k (f i) u = 0) :
    holoPartial k (fun v ↦ ∏ i ∈ s, f i v) u = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hdt : ∀ i ∈ t, DifferentiableAt ℝ (f i) u :=
      fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have h0t : ∀ i ∈ t, holoPartial k (f i) u = 0 :=
      fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    rw [show (fun v ↦ ∏ i ∈ insert a t, f i v) = fun v ↦ f a v * ∏ i ∈ t, f i v from
        funext fun v ↦ Finset.prod_insert ha,
      holoPartial_mul k (hd a (Finset.mem_insert_self a t)) (diffAt_finset_prod t hdt),
      h0 a (Finset.mem_insert_self a t), ih hdt h0t]
    ring

private theorem holoPartial_coord_diff {n : ℕ} (r i j : Fin n) (y : Fin n → ℂ) :
    holoPartial r (fun z ↦ z i - z j) y =
      (if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0) := by
  rw [holoPartial_sub r (diffAt_proj_R i y) (diffAt_proj_R j y), holoPartial_coord,
    holoPartial_coord]

private theorem sum_erase_swap_c {α : Type*} [DecidableEq α] (U : Finset α) (f : α → α → ℂ) :
    ∑ s ∈ U, ∑ p ∈ U.erase s, f s p = ∑ s ∈ U, ∑ p ∈ U.erase s, f p s := by
  have hite (g : α → α → ℂ) :
      ∑ s ∈ U, ∑ p ∈ U.erase s, g s p = ∑ s ∈ U, ∑ p ∈ U, if s = p then 0 else g s p :=
    Finset.sum_congr rfl fun s hs ↦ by
      rw [← Finset.add_sum_erase U (fun p ↦ if s = p then 0 else g s p) hs]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.ne_of_mem_erase hp).symm]
  rw [hite f, hite (fun s p ↦ f p s), Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : s = p <;> simp [h, eq_comm]

private theorem sum_erase_symm_c {α : Type*} [DecidableEq α] (U : Finset α) (f : α → α → ℂ) :
    ∑ s ∈ U, ∑ p ∈ U.erase s, f s p =
      (1 / 2 : ℂ) * ∑ s ∈ U, ∑ p ∈ U.erase s, (f s p + f p s) := by
  simp_rw [Finset.sum_add_distrib, ← sum_erase_swap_c U f]; ring

private theorem sum_triple_cyc2_c {α : Type*} (U : Finset α) (f : α → α → α → ℂ) :
    ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, f m s p = ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, f p m s := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem sum_triple_cyc1_c {α : Type*} (U : Finset α) (f : α → α → α → ℂ) :
    ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, f m s p = ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, f s p m :=
  (sum_triple_cyc2_c U f).trans (sum_triple_cyc2_c U fun m s p ↦ f p m s)

private theorem inv_t_symm {tr ts tp : ℂ} (hts : tr - ts ≠ 0) (htp : tr - tp ≠ 0)
    (hsp : ts - tp ≠ 0) (hps : tp - ts ≠ 0) :
    ((tr - ts) * (ts - tp))⁻¹ + ((tr - tp) * (tp - ts))⁻¹ = ((tr - ts) * (tr - tp))⁻¹ := by
  field_simp [hts, htp, hsp, hps]; ring

private theorem inv_t_comb {tr ts tp : ℂ} (htp : tr - tp ≠ 0) (hsp : ts - tp ≠ 0) :
    2 * (ts - tp)⁻¹ - (tr - tp)⁻¹ = (2 * tr - ts - tp) / ((tr - tp) * (ts - tp)) := by
  field_simp [htp, hsp]; ring

private theorem rat_antisymm_sp {xs xp yr ys yp zs zp tr ts tp : ℂ}
    (hts : tr - ts ≠ 0) (htp : tr - tp ≠ 0) (hsp : ts - tp ≠ 0) (hps : tp - ts ≠ 0) :
    (xs - xp) * (yr - ys) * (zs - zp) * (2 * tr - ts - tp) /
        ((tr - ts) * (tr - tp) * (ts - tp)) +
      (xp - xs) * (yr - yp) * (zp - zs) * (2 * tr - tp - ts) /
        ((tr - tp) * (tr - ts) * (tp - ts)) =
      -((xs - xp) * (ys - yp) * (zs - zp) * (2 * tr - ts - tp) /
        ((tr - ts) * (tr - tp) * (ts - tp))) := by
  field_simp [hts, htp, hsp, hps]; ring

private theorem diffAt_gaiotto_term_y {n : ℕ} (x z t u y : Fin n → ℂ) (i j : Fin n) :
    DifferentiableAt ℂ (fun y' : Fin n → ℂ ↦ u i * gaiottoMatrix x y' z t i j * u j) y := by
  by_cases hij : i = j
  · subst hij; simpa only [gaiottoMatrix_diag, mul_zero, zero_mul] using differentiableAt_const 0
  · rw [show (fun y' : Fin n → ℂ ↦ u i * gaiottoMatrix x y' z t i j * u j) =
        fun y' ↦ (u i * u j * ((x i - x j) * (z i - z j) / (t i - t j))) * (y' i - y' j) by
      ext y'; rw [gaiottoMatrix_apply_of_ne hij]; ring]
    exact (differentiableAt_const _).fun_mul ((diffAt_proj_C i y).fun_sub (diffAt_proj_C j y))

private theorem quadForm_gaiotto_diffAt_y {n : ℕ} (x z t u y : Fin n → ℂ) :
    DifferentiableAt ℂ
      (fun y' : Fin n → ℂ ↦ ∑ i : Fin n, ∑ j : Fin n, u i * gaiottoMatrix x y' z t i j * u j)
      y :=
  DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    diffAt_gaiotto_term_y x z t u y i j

private theorem holoPartial_quadForm_y {n : ℕ} (x z t u : Fin n → ℂ) (r : Fin n) (y : Fin n → ℂ) :
    holoPartial r
      (fun y' : Fin n → ℂ ↦ ∑ i : Fin n, ∑ j : Fin n, u i * gaiottoMatrix x y' z t i j * u j)
      y =
      2 * ∑ m ∈ Finset.univ.erase r, ((x r - x m) * (z r - z m) / (t r - t m)) * u r * u m := by
  rw [holoPartial_finset_sum r Finset.univ (fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ (diffAt_gaiotto_term_y x z t u y i j).restrictScalars ℝ)]
  have hinner (i : Fin n) :
      holoPartial r (fun y' ↦ ∑ j : Fin n, u i * gaiottoMatrix x y' z t i j * u j) y =
        (∑ j : Fin n, if i = r ∧ j ≠ r then
            u r * u j * ((x r - x j) * (z r - z j) / (t r - t j)) else 0) +
        (∑ j : Fin n, if j = r ∧ i ≠ r then
            -(u i * u r * ((x i - x r) * (z i - z r) / (t i - t r))) else 0) := by
    rw [holoPartial_finset_sum r Finset.univ
      (fun j _ ↦ (diffAt_gaiotto_term_y x z t u y i j).restrictScalars ℝ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [gaiottoMatrix_diag, mul_zero, zero_mul, holoPartial_const]
      by_cases hir : i = r <;> simp [hir]
    · rw [show (fun y' : Fin n → ℂ ↦ u i * gaiottoMatrix x y' z t i j * u j) =
            fun y' ↦ (u i * u j * ((x i - x j) * (z i - z j) / (t i - t j))) * (y' i - y' j) by
          ext y'; rw [gaiottoMatrix_apply_of_ne hij]; ring,
        holoPartial_const_mul r _ ((diffAt_proj_R i y).fun_sub (diffAt_proj_R j y)),
        holoPartial_coord_diff]
      by_cases hir : i = r <;> by_cases hjr : j = r
      · exact absurd (hir.trans hjr.symm) hij
      · subst hir; simp [hjr]
      · subst hjr; simp [hir]
      · simp [hir, hjr]
  simp_rw [hinner, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      if i = r ∧ j ≠ r then u r * u j * ((x r - x j) * (z r - z j) / (t r - t j)) else 0) =
      ∑ m ∈ Finset.univ.erase r, ((x r - x m) * (z r - z m) / (t r - t m)) * u r * u m := by
    rw [Finset.sum_eq_single r _ (fun hr ↦ (hr (Finset.mem_univ r)).elim),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    · simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun m hm ↦ by simp [Finset.ne_of_mem_erase hm]; ring
    · exact fun i _ hir ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hir]
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      if j = r ∧ i ≠ r then -(u i * u r * ((x i - x r) * (z i - z r) / (t i - t r))) else 0) =
      ∑ m ∈ Finset.univ.erase r, ((x r - x m) * (z r - z m) / (t r - t m)) * u r * u m := by
    rw [Finset.sum_comm, Finset.sum_eq_single r _ (fun hr ↦ (hr (Finset.mem_univ r)).elim),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    · simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.ne_of_mem_erase hm, not_false_eq_true, and_self, ↓reduceIte]
      rw [show (x m - x r) * (z m - z r) / (t m - t r) =
          -((x r - x m) * (z r - z m) / (t r - t m)) by rw [← div_neg]; congr 1 <;> ring]
      ring
    · exact fun j _ hjr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hjr]
  rw [h1, h2]; ring

private theorem quadForm_u_diffAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    DifferentiableAt ℂ (fun v : Fin n → ℂ ↦ ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j) u :=
  DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
    ((diffAt_proj_C i u).fun_mul (differentiableAt_const _)).fun_mul (diffAt_proj_C j u)

private theorem holoPartial_quadForm_u {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hSymm : A.IsSymm)
    (hDiag : ∀ i, A i i = 0) (k : Fin n) (u : Fin n → ℂ) :
    holoPartial k (fun v : Fin n → ℂ ↦ ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j) u =
      2 * ∑ q ∈ Finset.univ.erase k, A k q * u q := by
  have hd (i j : Fin n) : DifferentiableAt ℝ (fun v : Fin n → ℂ ↦ v i * A i j * v j) u :=
    ((diffAt_proj_R i u).fun_mul (differentiableAt_const _)).fun_mul (diffAt_proj_R j u)
  rw [holoPartial_finset_sum k Finset.univ (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hd i j)]
  have hinner (i : Fin n) : holoPartial k (fun v ↦ ∑ j : Fin n, v i * A i j * v j) u =
      ∑ j : Fin n, ((if i = k then (1 : ℂ) else 0) * A i j * u j +
        u i * A i j * (if j = k then 1 else 0)) := by
    rw [holoPartial_finset_sum k Finset.univ (fun j _ ↦ hd i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [holoPartial_mul k ((diffAt_proj_R i u).fun_mul (differentiableAt_const _))
        (diffAt_proj_R j u),
      holoPartial_mul k (diffAt_proj_R i u) (differentiableAt_const _), holoPartial_const,
      mul_zero, add_zero, holoPartial_coord, holoPartial_coord]
  simp_rw [hinner, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, (if i = k then (1 : ℂ) else 0) * A i j * u j) =
      ∑ q ∈ Finset.univ.erase k, A k q * u q := by
    rw [Finset.sum_eq_single k _ (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    · simp only [↓reduceIte, one_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hDiag k, zero_mul, zero_add]
    · exact fun i _ hik ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hik]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, u i * A i j * (if j = k then (1 : ℂ) else 0)) =
      ∑ q ∈ Finset.univ.erase k, A k q * u q := by
    rw [Finset.sum_comm, Finset.sum_eq_single k _ (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    · simp only [↓reduceIte, mul_one]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hDiag k, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hSymm.apply q k, mul_comm]
    · exact fun j _ hjk ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hjk]
  rw [h1, h2]; ring

private theorem holoPartial_y_quadExpE {n : ℕ} (x y z t u : Fin n → ℂ) (r : Fin n) :
    holoPartial r (fun y' ↦ quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u)) y =
      (2 * ∑ m ∈ Finset.univ.erase r,
          ((x r - x m) * (z r - z m) / (t r - t m)) * u r * u m) *
        quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 u) := by
  simp_rw [quadExpE_apply]
  rw [holoPartial_exp_sub_conj r (quadForm_gaiotto_diffAt_y x z t u y), holoPartial_quadForm_y]

private theorem diffAt_y_quadExpE {n : ℕ} (x y z t u : Fin n → ℂ) :
    DifferentiableAt ℝ (fun y' ↦ quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u)) y := by
  simp_rw [quadExpE_apply]; exact diffAt_exp_sub_conj (quadForm_gaiotto_diffAt_y x z t u y)

private theorem holoPartial_u_quadExpE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hSymm : A.IsSymm)
    (hDiag : ∀ i, A i i = 0) (k : Fin n) (u : Fin n → ℂ) :
    holoPartial k (fun v ↦ quadExpE A (WithLp.toLp 2 v)) u =
      (2 * ∑ q ∈ Finset.univ.erase k, A k q * u q) * quadExpE A (WithLp.toLp 2 u) := by
  simp_rw [quadExpE_apply]
  rw [holoPartial_exp_sub_conj k (quadForm_u_diffAt A u), holoPartial_quadForm_u A hSymm hDiag k u]

private theorem diffAt_u_quadExpE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    DifferentiableAt ℝ (fun v ↦ quadExpE A (WithLp.toLp 2 v)) u := by
  simp_rw [quadExpE_apply]; exact diffAt_exp_sub_conj (quadForm_u_diffAt A u)

end PrivateHelpers

/-! ## Section 2: Exact Polynomials and Pointwise Wirtinger IBP Identity -/

public section

/-- The `λ`-twisted weight `M_μ(u) = ∏ i, |u_i|^{2 (μ_i - 1)}` where `μ_i = n_i + 1 = -λ_i`. -/
noncomputable def twistedWeight {n : ℕ} (μ u : Fin n → ℂ) : ℂ :=
  ∏ i : Fin n, ((‖u i‖ : ℝ) : ℂ) ^ (2 * (μ i - 1))

/-- Definitional equation for `twistedWeight`. -/
theorem twistedWeight_def {n : ℕ} (μ : Fin n → ℂ) :
    twistedWeight μ = fun u ↦ ∏ i : Fin n, ((‖u i‖ : ℝ) : ℂ) ^ (2 * (μ i - 1)) := by rfl

/-- Pointwise evaluation of `twistedWeight`. -/
theorem twistedWeight_apply {n : ℕ} (μ u : Fin n → ℂ) :
    twistedWeight μ u = ∏ i : Fin n, ((‖u i‖ : ℝ) : ℂ) ^ (2 * (μ i - 1)) := by rfl

/-- The exact polynomial factor in `u` produced by `twistedGaudinOpNoConst t μ r` acting on
`y' ↦ quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u)`. -/
noncomputable def twistedGaudinActionPoly {n : ℕ} (x y z t μ : Fin n → ℂ) (r : Fin n)
    (u : Fin n → ℂ) : ℂ :=
  (-4 : ℂ) * ∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
    ((y r - y s) ^ 2 * (x r - x m) * (x s - x p) * (z r - z m) * (z s - z p) /
      ((t r - t s) * (t r - t m) * (t s - t p))) * u r * u m * u s * u p +
  2 * ∑ s ∈ Finset.univ.erase r, μ s * ∑ m ∈ Finset.univ.erase r,
    ((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t s) * (t r - t m))) * u r * u m -
  2 * ∑ s ∈ Finset.univ.erase r, μ r * ∑ p ∈ Finset.univ.erase s,
    ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * u s * u p

/-- Definitional equation for `twistedGaudinActionPoly`. -/
theorem twistedGaudinActionPoly_def {n : ℕ} (x y z t μ : Fin n → ℂ) (r : Fin n)
    (u : Fin n → ℂ) :
    twistedGaudinActionPoly x y z t μ r u =
      (-4 : ℂ) * ∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
        ((y r - y s) ^ 2 * (x r - x m) * (x s - x p) * (z r - z m) * (z s - z p) /
          ((t r - t s) * (t r - t m) * (t s - t p))) * u r * u m * u s * u p +
      2 * ∑ s ∈ Finset.univ.erase r, μ s * ∑ m ∈ Finset.univ.erase r,
        ((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t s) * (t r - t m))) * u r * u m -
      2 * ∑ s ∈ Finset.univ.erase r, μ r * ∑ p ∈ Finset.univ.erase s,
        ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * u s * u p := by
  rfl

/-- Boundary-term polynomial `Q_{r, k}(u)` whose total Wirtinger divergence implements the two
integrations by parts in the twisted Gaudin computation. -/
noncomputable def twistedIBPPoly {n : ℕ} (x y z t : Fin n → ℂ) (r k : Fin n)
    (u : Fin n → ℂ) : ℂ :=
  if k = r then
    (-2 : ℂ) * u r * ∑ s ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
      ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * u s * u p
  else
    2 * u k * ∑ m ∈ Finset.univ.erase r,
      ((x r - x m) * (y r - y k) * (z r - z m) / ((t r - t k) * (t r - t m))) * u r * u m

/-- Definitional equation for `twistedIBPPoly`. -/
theorem twistedIBPPoly_def {n : ℕ} (x y z t : Fin n → ℂ) (r k : Fin n) (u : Fin n → ℂ) :
    twistedIBPPoly x y z t r k u =
      if k = r then
        (-2 : ℂ) * u r * ∑ s ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
          ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * u s * u p
      else
        2 * u k * ∑ m ∈ Finset.univ.erase r,
          ((x r - x m) * (y r - y k) * (z r - z m) / ((t r - t k) * (t r - t m))) * u r * u m := by
  rfl

/-- Diagonal evaluation `k = r` of `twistedIBPPoly`. -/
@[simp]
theorem twistedIBPPoly_self {n : ℕ} (x y z t : Fin n → ℂ) (r : Fin n) (u : Fin n → ℂ) :
    twistedIBPPoly x y z t r r u =
      (-2 : ℂ) * u r * ∑ s ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
        ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * u s * u p := by
  simp [twistedIBPPoly_def]

/-- Off-diagonal evaluation `k ≠ r` of `twistedIBPPoly`. -/
@[simp]
theorem twistedIBPPoly_of_ne {n : ℕ} (x y z t : Fin n → ℂ) {r k : Fin n} (hkr : k ≠ r)
    (u : Fin n → ℂ) :
    twistedIBPPoly x y z t r k u =
      2 * u k * ∑ m ∈ Finset.univ.erase r,
        ((x r - x m) * (y r - y k) * (z r - z m) / ((t r - t k) * (t r - t m))) * u r * u m := by
  simp [twistedIBPPoly_def, hkr]

/-- The manifestly `y ↔ z`-symmetric polynomial remaining after subtracting the total Wirtinger
divergence of `twistedIBPPoly` from `twistedGaudinActionPoly`. -/
noncomputable def twistedReducedPoly {n : ℕ} (x y z t : Fin n → ℂ) (r : Fin n)
    (u : Fin n → ℂ) : ℂ :=
  2 * (∑ m ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase r,
      coeffArmsp x y z t r m s p * (u r * u m * u s * u p)) -
  (∑ m ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r, ∑ p ∈ (Finset.univ.erase r).erase s,
      ((x r - x m) * (x s - x p) * (y s - y p) * (y r - y m) * (z r - z m) * (z s - z p) *
        (2 * t r - t s - t p) / ((t r - t s) * (t r - t p) * (t s - t p) * (t r - t m))) *
        (u r * u m * u s * u p)) -
  4 * (∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r,
      ((x r - x m) * (x r - x s) * (y r - y m) * (y r - y s) * (z r - z m) * (z r - z s) /
        ((t r - t m) * (t r - t s) ^ 2)) * (u r * u r * u m * u s)) -
  4 * (∑ s ∈ Finset.univ.erase r,
      ((x r - x s) * (y r - y s) * (z r - z s) / (t r - t s) ^ 2) * (u r * u s))

/-- Definitional equation for `twistedReducedPoly`. -/
theorem twistedReducedPoly_def {n : ℕ} (x y z t : Fin n → ℂ) (r : Fin n) (u : Fin n → ℂ) :
    twistedReducedPoly x y z t r u =
      2 * (∑ m ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase r,
          coeffArmsp x y z t r m s p * (u r * u m * u s * u p)) -
      (∑ m ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r, ∑ p ∈ (Finset.univ.erase r).erase s,
          ((x r - x m) * (x s - x p) * (y s - y p) * (y r - y m) * (z r - z m) * (z s - z p) *
            (2 * t r - t s - t p) / ((t r - t s) * (t r - t p) * (t s - t p) * (t r - t m))) *
            (u r * u m * u s * u p)) -
      4 * (∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r,
          ((x r - x m) * (x r - x s) * (y r - y m) * (y r - y s) * (z r - z m) * (z r - z s) /
            ((t r - t m) * (t r - t s) ^ 2)) * (u r * u r * u m * u s)) -
      4 * (∑ s ∈ Finset.univ.erase r,
          ((x r - x s) * (y r - y s) * (z r - z s) / (t r - t s) ^ 2) * (u r * u s)) := by
  rfl

/-- Exact action of `twistedGaudinOpNoConst t μ r` on `y' ↦ quadExpE (gaiottoMatrix x y' z t) u`. -/
theorem twistedGaudinOpNoConst_quadExpE {n : ℕ} (x y z t μ : Fin n → ℂ) (r : Fin n)
    (u : Fin n → ℂ) :
    twistedGaudinOpNoConst t μ r
      (fun y' ↦ quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u)) y =
      twistedGaudinActionPoly x y z t μ r u *
        quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 u) := by
  let S : Fin n → ℂ := fun a ↦
    ∑ m ∈ Finset.univ.erase a, ((x a - x m) * (z a - z m) / (t a - t m)) * u a * u m
  have h1 (a : Fin n) (y' : Fin n → ℂ) :
      holoPartial a (fun w ↦ quadExpE (gaiottoMatrix x w z t) (WithLp.toLp 2 u)) y' =
        (2 * S a) * quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u) :=
    holoPartial_y_quadExpE x y' z t u a
  have h2 (s : Fin n) :
      holoPartial r
        (holoPartial s (fun w ↦ quadExpE (gaiottoMatrix x w z t) (WithLp.toLp 2 u))) y =
        (4 * S r * S s) * quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 u) := by
    rw [show holoPartial s (fun w ↦ quadExpE (gaiottoMatrix x w z t) (WithLp.toLp 2 u)) =
        fun y' ↦ (2 * S s) * quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u) from funext (h1 s),
      holoPartial_const_mul r _ (diffAt_y_quadExpE x y z t u), h1 r y]
    ring
  rw [twistedGaudinOpNoConst_apply, twistedGaudinActionPoly_def]
  simp_rw [h2, h1]
  rw [show (∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
      (-(y r - y s) ^ 2 * ((4 * S r * S s) * quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 u)) +
        (y r - y s) * (μ s * ((2 * S r) * quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 u)) -
          μ r * ((2 * S s) * quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 u))))) =
      (∑ s ∈ Finset.univ.erase r,
        ((-4 : ℂ) * (S r * ((t r - t s)⁻¹ * (y r - y s) ^ 2 * S s)) +
          2 * (μ s * ((t r - t s)⁻¹ * (y r - y s) * S r)) -
          2 * (μ r * ((t r - t s)⁻¹ * (y r - y s) * S s)))) *
        quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 u) by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [S]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
    · rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
      dsimp only [S]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
  · rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
    dsimp only [S]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring

/-- `twistedReducedPoly` is symmetric under exchanging `y` and `z`. -/
theorem twistedReducedPoly_symm_yz {n : ℕ} (x y z t : Fin n → ℂ) (r : Fin n) (u : Fin n → ℂ) :
    twistedReducedPoly x y z t r u = twistedReducedPoly x z y t r u := by
  rw [twistedReducedPoly_def, twistedReducedPoly_def]
  let U : Finset (Fin n) := Finset.univ.erase r
  have h1 :
      (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x y z t r m s p * (u r * u m * u s * u p)) =
      ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x z y t r m s p * (u r * u m * u s * u p) := by
    have hcyc (a b : Fin n → ℂ) :
        (3 : ℂ) * (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U,
            coeffArmsp x a b t r m s p * (u r * u m * u s * u p)) =
          ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U,
            (coeffArmsp x a b t r m s p + coeffArmsp x a b t r s p m +
              coeffArmsp x a b t r p m s) * (u r * u m * u s * u p) := by
      have hc1 : ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x a b t r m s p * (u r * u m * u s * u p) =
          ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x a b t r s p m * (u r * u m * u s * u p) := by
        rw [sum_triple_cyc1_c U]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hc2 : ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x a b t r m s p * (u r * u m * u s * u p) =
          ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x a b t r p m s * (u r * u m * u s * u p) := by
        rw [sum_triple_cyc2_c U]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [add_mul, Finset.sum_add_distrib, ← hc1, ← hc2]; ring
    exact mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) (by
      rw [hcyc y z, hcyc z y]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by rw [coeffArmsp_cyclic_symm_yz])
  dsimp only [U] at h1
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ (by rw [h1]) ?_) ?_) ?_
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  · exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

end

section IBPProofHelpers

private theorem diffAt_twistedWeight {n : ℕ} (μ : Fin n → ℂ) {u : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) :
    DifferentiableAt ℝ (twistedWeight μ) u := by
  rw [twistedWeight_def]
  exact diffAt_finset_prod Finset.univ fun i _ ↦
    diffAt_norm_cpow_comp (2 * (μ i - 1)) (diffAt_proj_C i u) (hu i)

private theorem holoPartial_twistedWeight_mul_coord {n : ℕ} (μ : Fin n → ℂ) (k : Fin n)
    {u : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) :
    holoPartial k (fun v ↦ v k * twistedWeight μ v) u = μ k * twistedWeight μ u := by
  have hsplit : (fun v ↦ v k * twistedWeight μ v) =
      fun v ↦ (v k * ((‖v k‖ : ℝ) : ℂ) ^ (2 * (μ k - 1))) *
        ∏ i ∈ Finset.univ.erase k, ((‖v i‖ : ℝ) : ℂ) ^ (2 * (μ i - 1)) := by
    ext v
    rw [twistedWeight_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_assoc]
  have hfac (i : Fin n) :
      DifferentiableAt ℝ (fun v : Fin n → ℂ ↦ ((‖v i‖ : ℝ) : ℂ) ^ (2 * (μ i - 1))) u :=
    diffAt_norm_cpow_comp (2 * (μ i - 1)) (diffAt_proj_C i u) (hu i)
  have hrest_zero : holoPartial k
      (fun v : Fin n → ℂ ↦ ∏ i ∈ Finset.univ.erase k, ((‖v i‖ : ℝ) : ℂ) ^ (2 * (μ i - 1))) u =
      0 :=
    holoPartial_finset_prod_eq_zero k (Finset.univ.erase k) (fun i _ ↦ hfac i) fun i hi ↦ by
      rw [holoPartial_norm_cpow_comp k _ (diffAt_proj_C i u) (hu i), holoPartial_coord]
      simp [Finset.ne_of_mem_erase hi]
  have hfront :
      holoPartial k (fun v ↦ v k * ((‖v k‖ : ℝ) : ℂ) ^ (2 * (μ k - 1))) u =
        μ k * ((‖u k‖ : ℝ) : ℂ) ^ (2 * (μ k - 1)) := by
    rw [holoPartial_mul k (diffAt_proj_R k u) (hfac k), holoPartial_coord,
      holoPartial_norm_cpow_comp k (2 * (μ k - 1)) (diffAt_proj_C k u) (hu k), holoPartial_coord]
    simp only [↓reduceIte, one_mul]; have huk : u k ≠ 0 := hu k; field_simp [huk]; ring
  rw [hsplit, holoPartial_mul k ((diffAt_proj_R k u).fun_mul (hfac k))
      (diffAt_finset_prod _ fun i _ ↦ hfac i),
    hrest_zero, mul_zero, add_zero, hfront, mul_assoc, twistedWeight_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]

private theorem holoPartial_coord_mul_poly_quadExpE_weight {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hSymm : A.IsSymm) (hDiag : ∀ i, A i i = 0)
    (μ : Fin n → ℂ) (k : Fin n) {P : (Fin n → ℂ) → ℂ} {u : Fin n → ℂ}
    (hP : DifferentiableAt ℝ P u) (hu : ∀ i, u i ≠ 0) :
    holoPartial k (fun v ↦ (v k * P v) * quadExpE A (WithLp.toLp 2 v) * twistedWeight μ v) u =
      (μ k * P u + u k * holoPartial k P u +
          2 * u k * P u * ∑ q ∈ Finset.univ.erase k, A k q * u q) *
        (quadExpE A (WithLp.toLp 2 u) * twistedWeight μ u) := by
  rw [show (fun v ↦ (v k * P v) * quadExpE A (WithLp.toLp 2 v) * twistedWeight μ v) =
      fun v ↦ (v k * twistedWeight μ v) * (P v * quadExpE A (WithLp.toLp 2 v)) from
      funext fun _ ↦ by ring,
    holoPartial_mul k ((diffAt_proj_R k u).fun_mul (diffAt_twistedWeight μ hu))
      (hP.fun_mul (diffAt_u_quadExpE A u)),
    holoPartial_twistedWeight_mul_coord μ k hu, holoPartial_mul k hP (diffAt_u_quadExpE A u),
    holoPartial_u_quadExpE A hSymm hDiag k u]
  ring

private noncomputable def ibpDivTermK {n : ℕ} (x y z t μ : Fin n → ℂ) (r k : Fin n)
    (u : Fin n → ℂ) : ℂ :=
  let P : ℂ := 2 * ∑ m ∈ Finset.univ.erase r,
    ((x r - x m) * (y r - y k) * (z r - z m) / ((t r - t k) * (t r - t m))) * u r * u m
  μ k * P + u k * (2 * ((x r - x k) * (y r - y k) * (z r - z k) / ((t r - t k) ^ 2)) * u r) +
    2 * u k * P * ∑ q ∈ Finset.univ.erase k, gaiottoMatrix x y z t k q * u q

private noncomputable def ibpDivTermR {n : ℕ} (x y z t μ : Fin n → ℂ) (r : Fin n)
    (u : Fin n → ℂ) : ℂ :=
  let P : ℂ := (-2 : ℂ) * ∑ s ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
    ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * u s * u p
  μ r * P +
    u r * ((-2 : ℂ) * ∑ s ∈ Finset.univ.erase r,
      ((x s - x r) * (y r - y s) * (z s - z r) / ((t r - t s) * (t s - t r))) * u s) +
    2 * u r * P * ∑ q ∈ Finset.univ.erase r, gaiottoMatrix x y z t r q * u q

private theorem holoPartial_const_mul_pair {n : ℕ} (k a b : Fin n) (c : ℂ) (u : Fin n → ℂ) :
    holoPartial k (fun v ↦ c * v a * v b) u =
      c * ((if a = k then (1 : ℂ) else 0) * u b + u a * (if b = k then 1 else 0)) := by
  rw [holoPartial_mul k ((differentiableAt_const c).fun_mul (diffAt_proj_R a u))
      (diffAt_proj_R b u),
    holoPartial_const_mul k c (diffAt_proj_R a u), holoPartial_coord, holoPartial_coord]
  ring

private theorem twistedIBP_div_poly_eq {n : ℕ} {x y z t μ : Fin n → ℂ}
    (ht : Function.Injective t) (r : Fin n) (u : Fin n → ℂ) :
    twistedGaudinActionPoly x y z t μ r u =
      twistedReducedPoly x y z t r u +
        (∑ k ∈ Finset.univ.erase r, ibpDivTermK x y z t μ r k u) +
        ibpDivTermR x y z t μ r u := by
  let U : Finset (Fin n) := Finset.univ.erase r
  let C : Fin n → Fin n → Fin n → ℂ := fun m s p ↦
    (x r - x m) * (x s - x p) * (z r - z m) * (z s - z p) * (u r * u m * u s * u p)
  let f2 : Fin n → Fin n → ℂ := fun s m ↦
    ((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t s) * (t r - t m))) * u r * u m
  let f3 : Fin n → Fin n → ℂ := fun s p ↦
    ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * u s * u p
  let q3 : Fin n → Fin n → Fin n → ℂ → ℂ → ℂ := fun m s p num t3 ↦
    C m s p * num / ((t r - t s) * (t r - t m) * t3)
  rw [twistedGaudinActionPoly_def, twistedReducedPoly_def, ibpDivTermR]
  simp only [ibpDivTermK, Finset.sum_add_distrib]
  have hT2 : (∑ s ∈ U, μ s * (2 * ∑ m ∈ U, f2 s m)) = 2 * ∑ s ∈ U, μ s * ∑ m ∈ U, f2 s m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hT3 : μ r * ((-2 : ℂ) * ∑ s ∈ U, ∑ p ∈ Finset.univ.erase s, f3 s p) =
      -(2 * ∑ s ∈ U, μ r * ∑ p ∈ Finset.univ.erase s, f3 s p) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQuad :
      (∑ s ∈ U, u s * (2 * ((x r - x s) * (y r - y s) * (z r - z s) / (t r - t s) ^ 2) * u r)) +
      u r * ((-2 : ℂ) * ∑ s ∈ U,
        ((x s - x r) * (y r - y s) * (z s - z r) / ((t r - t s) * (t s - t r))) * u s) =
      4 * ∑ s ∈ U, ((x r - x s) * (y r - y s) * (z r - z s) / (t r - t s) ^ 2) * (u r * u s) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show (t r - t s) * (t s - t r) = -((t r - t s) ^ 2) by ring, div_neg]; ring
  have hDq1 :
      (∑ s ∈ U, 2 * u s * (2 * ∑ m ∈ U, f2 s m) *
          ∑ p ∈ Finset.univ.erase s, gaiottoMatrix x y z t s p * u p) =
      4 * ∑ s ∈ U, ∑ m ∈ U, ∑ p ∈ Finset.univ.erase s,
        q3 m s p ((y r - y s) * (y s - y p)) (t s - t p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show 2 * u s * (2 * ∑ m ∈ U, f2 s m) *
        ∑ p ∈ Finset.univ.erase s, gaiottoMatrix x y z t s p * u p =
      4 * ((∑ m ∈ U, f2 s m) * (u s * ∑ p ∈ Finset.univ.erase s, gaiottoMatrix x y z t s p * u p))
      by ring]
    congr 1; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [gaiottoMatrix_apply_of_ne (Finset.ne_of_mem_erase hp).symm]
    dsimp only [f2, q3, C]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hDq2 :
      2 * u r * ((-2 : ℂ) * ∑ s ∈ U, ∑ p ∈ Finset.univ.erase s, f3 s p) *
          ∑ m ∈ U, gaiottoMatrix x y z t r m * u m =
      (-4 : ℂ) * ∑ s ∈ U, ∑ m ∈ U, ∑ p ∈ Finset.univ.erase s,
        q3 m s p ((y r - y s) * (y r - y m)) (t s - t p) := by
    rw [show 2 * u r * ((-2 : ℂ) * ∑ s ∈ U, ∑ p ∈ Finset.univ.erase s, f3 s p) *
        ∑ m ∈ U, gaiottoMatrix x y z t r m * u m =
      (-4 : ℂ) * ((∑ s ∈ U, ∑ p ∈ Finset.univ.erase s, f3 s p) *
        (u r * ∑ m ∈ U, gaiottoMatrix x y z t r m * u m)) by ring]
    congr 1; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [gaiottoMatrix_apply_of_ne (Finset.ne_of_mem_erase hm).symm]
    dsimp only [f3, q3, C]; simp only [div_eq_mul_inv, mul_inv]; ring
  have hT1_sub_Dq1 :
      ((-4 : ℂ) * ∑ s ∈ U, ∑ m ∈ U, ∑ p ∈ Finset.univ.erase s,
        ((y r - y s) ^ 2 * (x r - x m) * (x s - x p) * (z r - z m) * (z s - z p) /
          ((t r - t s) * (t r - t m) * (t s - t p))) * u r * u m * u s * u p) -
      (4 * ∑ s ∈ U, ∑ m ∈ U, ∑ p ∈ Finset.univ.erase s,
        q3 m s p ((y r - y s) * (y s - y p)) (t s - t p)) =
      2 * (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x y z t r m s p * (u r * u m * u s * u p)) -
      2 * (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
        q3 m s p ((y r - y s) * (y r - y m)) (t r - t p)) := by
    calc _ = (-4 : ℂ) * ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
              q3 m s p ((y r - y s) * (y r - y p)) (t s - t p) := by
          rw [show ∀ a b : ℂ, (-4 : ℂ) * a - 4 * b = (-4 : ℂ) * (a + b) from fun _ _ ↦ by ring]
          congr 1; simp_rw [← Finset.sum_add_distrib]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
          have hr_mem : r ∈ Finset.univ.erase s :=
            Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hs).symm, Finset.mem_univ r⟩
          rw [← Finset.add_sum_erase _ _ hr_mem, Finset.erase_right_comm,
            show ((y r - y s) ^ 2 * (x r - x m) * (x s - x r) * (z r - z m) * (z s - z r) /
                ((t r - t s) * (t r - t m) * (t s - t r))) * u r * u m * u s * u r +
              q3 m s r ((y r - y s) * (y s - y r)) (t s - t r) = 0 by dsimp only [q3, C]; ring,
            zero_add]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            dsimp only [q3, C]; simp only [div_eq_mul_inv]; ring
      _ = (-2 : ℂ) * ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
            q3 m s p ((y r - y s) * (y r - y p)) (t r - t p) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [sum_erase_symm_c U, ← mul_assoc, show (-4 : ℂ) * (1 / 2 : ℂ) = -2 by norm_num]
          congr 1; refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun p hp ↦ ?_
          have hCsp : C m p s = C m s p := by dsimp only [C]; ring
          dsimp only [q3]; rw [hCsp]
          have hinv := inv_t_symm (sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hs).symm))
            (sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)).symm))
            (sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hp).symm))
            (sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hp)))
          simp only [div_eq_mul_inv, mul_inv] at hinv ⊢
          linear_combination (C m s p * (y r - y s) * (y r - y p) * (t r - t m)⁻¹) * hinv
      _ = 2 * (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
              coeffArmsp x y z t r m s p * (u r * u m * u s * u p)) -
          2 * (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
              q3 m s p ((y r - y s) * (y r - y m)) (t r - t p)) := by
          rw [show ∀ a b : ℂ, 2 * a - 2 * b = (-2 : ℂ) * (-a + b) from fun _ _ ↦ by ring]
          congr 1; simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [coeffArmsp_def, polyH_def, polyH_def, polyH_def]
          dsimp only [q3, C]; simp only [div_eq_mul_inv, mul_inv]; ring
      _ = _ := by
          congr 1; congr 1
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
          rw [← Finset.add_sum_erase U _ hs,
            show coeffArmsp x y z t r m s s * (u r * u m * u s * u s) = 0 by
              rw [coeffArmsp_def, polyH_def, polyH_def, polyH_def]; ring,
            zero_add]
  have hPiece23 :
      -(2 * ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
          q3 m s p ((y r - y s) * (y r - y m)) (t r - t p)) -
      ((-4 : ℂ) * ∑ s ∈ U, ∑ m ∈ U, ∑ p ∈ Finset.univ.erase s,
          q3 m s p ((y r - y s) * (y r - y m)) (t s - t p)) =
      -(∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
          ((x r - x m) * (x s - x p) * (y s - y p) * (y r - y m) * (z r - z m) * (z s - z p) *
            (2 * t r - t s - t p) / ((t r - t s) * (t r - t p) * (t s - t p) * (t r - t m))) *
            (u r * u m * u s * u p)) -
      4 * ∑ s ∈ U, ∑ m ∈ U,
        ((x r - x m) * (x r - x s) * (y r - y m) * (y r - y s) * (z r - z m) * (z r - z s) /
          ((t r - t m) * (t r - t s) ^ 2)) * (u r * u r * u m * u s) := by
    have hpeel :
        (∑ s ∈ U, ∑ m ∈ U, ∑ p ∈ Finset.univ.erase s,
          q3 m s p ((y r - y s) * (y r - y m)) (t s - t p)) =
        (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s, q3 m s p ((y r - y s) * (y r - y m)) (t s - t p)) -
        ∑ s ∈ U, ∑ m ∈ U,
          ((x r - x m) * (x r - x s) * (y r - y m) * (y r - y s) * (z r - z m) * (z r - z s) /
            ((t r - t m) * (t r - t s) ^ 2)) * (u r * u r * u m * u s) := by
      have hcomm :
          (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s, q3 m s p ((y r - y s) * (y r - y m)) (t s - t p)) =
          ∑ s ∈ U, ∑ m ∈ U, ∑ p ∈ U.erase s, q3 m s p ((y r - y s) * (y r - y m)) (t s - t p) :=
        Finset.sum_comm
      rw [hcomm, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hr_mem : r ∈ Finset.univ.erase s :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hs).symm, Finset.mem_univ r⟩
      rw [← Finset.add_sum_erase _ _ hr_mem, Finset.erase_right_comm, add_comm]
      congr 1; dsimp only [q3, C]
      rw [show (t r - t s) * (t r - t m) * (t s - t r) = -((t r - t m) * (t r - t s) ^ 2) by ring,
        div_neg]; ring
    rw [hpeel]
    have hmain :
        -(2 * ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
            q3 m s p ((y r - y s) * (y r - y m)) (t r - t p)) +
        4 * ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
            q3 m s p ((y r - y s) * (y r - y m)) (t s - t p) =
        -(∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
            ((x r - x m) * (x s - x p) * (y s - y p) * (y r - y m) * (z r - z m) * (z s - z p) *
              (2 * t r - t s - t p) / ((t r - t s) * (t r - t p) * (t s - t p) * (t r - t m))) *
              (u r * u m * u s * u p)) := by
      calc _ = 2 * ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U.erase s,
                ((x r - x m) * (y r - y m) * (z r - z m) * (u r * u m) / (t r - t m)) *
                  ((x s - x p) * (y r - y s) * (z s - z p) * (2 * t r - t s - t p) /
                    ((t r - t s) * (t r - t p) * (t s - t p))) * (u s * u p) := by
            rw [show ∀ a b : ℂ, -(2 * a) + 4 * b = 2 * (2 * b - a) from fun _ _ ↦ by ring]
            congr 1; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦
              Finset.sum_congr rfl fun p hp ↦ ?_
            have hc := inv_t_comb
              (sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)).symm))
              (sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hp).symm))
            dsimp only [q3, C]; simp only [div_eq_mul_inv, mul_inv] at hc ⊢
            linear_combination ((x r - x m) * (x s - x p) * (z r - z m) * (z s - z p) *
              (u r * u m * u s * u p) * (y r - y s) * (y r - y m) * (t r - t s)⁻¹ *
              (t r - t m)⁻¹) * hc
        _ = _ := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [sum_erase_symm_c U, ← mul_assoc, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
              one_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have ha := rat_antisymm_sp (xs := x s) (xp := x p) (yr := y r) (ys := y s) (yp := y p)
              (zs := z s) (zp := z p)
              (sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hs).symm))
              (sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)).symm))
              (sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hp).symm))
              (sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hp)))
            simp only [div_eq_mul_inv, mul_inv] at ha ⊢
            linear_combination ((x r - x m) * (y r - y m) * (z r - z m) * (u r * u m) *
              (t r - t m)⁻¹ * (u s * u p)) * ha
    linear_combination hmain
  dsimp only [U, f2, f3] at hT2 hT3 hQuad hDq1 hDq2 hT1_sub_Dq1 hPiece23
  linear_combination hT1_sub_Dq1 + hPiece23 - hT2 - hT3 - hQuad - hDq1 - hDq2

private theorem diffAt_twistedIBPPoly {n : ℕ} (a b c t : Fin n → ℂ) (r k : Fin n) (u : Fin n → ℂ) :
    DifferentiableAt ℝ (fun v ↦ twistedIBPPoly a b c t r k v) u := by
  by_cases hkr : k = r
  · subst hkr
    rw [show (fun v ↦ twistedIBPPoly a b c t k k v) =
        fun v ↦ (-2 : ℂ) * v k * ∑ s ∈ Finset.univ.erase k, ∑ p ∈ Finset.univ.erase s,
          ((a s - a p) * (b k - b s) * (c s - c p) / ((t k - t s) * (t s - t p))) *
            v s * v p from funext fun v ↦ twistedIBPPoly_self a b c t k v]
    exact ((differentiableAt_const _).fun_mul (diffAt_proj_R k u)).fun_mul
      (DifferentiableAt.fun_sum fun s _ ↦ DifferentiableAt.fun_sum fun p _ ↦
        ((differentiableAt_const _).fun_mul (diffAt_proj_R s u)).fun_mul (diffAt_proj_R p u))
  · rw [show (fun v ↦ twistedIBPPoly a b c t r k v) =
        fun v ↦ 2 * v k * ∑ m ∈ Finset.univ.erase r,
          ((a r - a m) * (b r - b k) * (c r - c m) / ((t r - t k) * (t r - t m))) *
            v r * v m from funext fun v ↦ twistedIBPPoly_of_ne a b c t hkr v]
    exact ((differentiableAt_const _).fun_mul (diffAt_proj_R k u)).fun_mul
      (DifferentiableAt.fun_sum fun m _ ↦
        ((differentiableAt_const _).fun_mul (diffAt_proj_R r u)).fun_mul (diffAt_proj_R m u))

end IBPProofHelpers

public section

/-- Exact pointwise Wirtinger integration-by-parts identity for the twisted Gaudin operator on
`E(A(x, y, z; t), u) * M_μ(u)` for all `n : ℕ`. -/
theorem twistedGaudin_pointwise_ibp_identity {n : ℕ} {x y z t μ : Fin n → ℂ}
    (ht : Function.Injective t) (r : Fin n) {u : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) :
    twistedGaudinOpNoConst t μ r
      (fun y' ↦ quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u) * twistedWeight μ u) y =
      twistedReducedPoly x y z t r u *
        (quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 u) * twistedWeight μ u) +
      ∑ k : Fin n, holoPartial k (fun v ↦ twistedIBPPoly x y z t r k v *
        quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 v) * twistedWeight μ v) u := by
  have hconst_mul :
      twistedGaudinOpNoConst t μ r
        (fun y' ↦ quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u) * twistedWeight μ u) y =
      twistedGaudinOpNoConst t μ r
        (fun y' ↦ quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u)) y * twistedWeight μ u := by
    rw [twistedGaudinOpNoConst_apply, twistedGaudinOpNoConst_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hd1 (a : Fin n) (y' : Fin n → ℂ) :
        holoPartial a
          (fun w ↦ quadExpE (gaiottoMatrix x w z t) (WithLp.toLp 2 u) * twistedWeight μ u) y' =
        holoPartial a (fun w ↦ quadExpE (gaiottoMatrix x w z t) (WithLp.toLp 2 u)) y' *
          twistedWeight μ u := by
      simp_rw [mul_comm _ (twistedWeight μ u)]
      rw [holoPartial_const_mul a _ (diffAt_y_quadExpE x y' z t u)]
    have hdiff_s : DifferentiableAt ℝ
        (holoPartial s (fun w ↦ quadExpE (gaiottoMatrix x w z t) (WithLp.toLp 2 u))) y := by
      simp_rw [funext fun y' ↦ holoPartial_y_quadExpE x y' z t u s]
      exact (differentiableAt_const _).fun_mul (diffAt_y_quadExpE x y z t u)
    have hd2 :
        holoPartial r (holoPartial s
          (fun w ↦ quadExpE (gaiottoMatrix x w z t) (WithLp.toLp 2 u) * twistedWeight μ u)) y =
        holoPartial r (holoPartial s
          (fun w ↦ quadExpE (gaiottoMatrix x w z t) (WithLp.toLp 2 u))) y * twistedWeight μ u := by
      rw [show holoPartial s
          (fun w ↦ quadExpE (gaiottoMatrix x w z t) (WithLp.toLp 2 u) * twistedWeight μ u) =
          fun y' ↦ twistedWeight μ u *
            holoPartial s (fun w ↦ quadExpE (gaiottoMatrix x w z t) (WithLp.toLp 2 u)) y' from
          funext fun y' ↦ by rw [hd1 s y', mul_comm],
        holoPartial_const_mul r _ hdiff_s, mul_comm]
    rw [hd2, hd1 r y, hd1 s y]; ring
  rw [hconst_mul, twistedGaudinOpNoConst_quadExpE, mul_assoc,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  set A := gaiottoMatrix x y z t
  have hSymm : A.IsSymm := gaiottoMatrix_isSymm x y z t
  have hDiag : ∀ i, A i i = 0 := gaiottoMatrix_diag x y z t
  have hdiv_r :
      holoPartial r (fun v ↦ twistedIBPPoly x y z t r r v *
        quadExpE A (WithLp.toLp 2 v) * twistedWeight μ v) u =
      ibpDivTermR x y z t μ r u * (quadExpE A (WithLp.toLp 2 u) * twistedWeight μ u) := by
    let Pr : (Fin n → ℂ) → ℂ := fun v ↦
      (-2 : ℂ) * ∑ s ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
        ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * v s * v p
    have hsp (s p : Fin n) : DifferentiableAt ℝ (fun v : Fin n → ℂ ↦
        ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * v s * v p) u :=
      ((differentiableAt_const _).fun_mul (diffAt_proj_R s u)).fun_mul (diffAt_proj_R p u)
    have hPr_diff : DifferentiableAt ℝ Pr u :=
      (differentiableAt_const _).fun_mul (DifferentiableAt.fun_sum fun s _ ↦
        DifferentiableAt.fun_sum fun p _ ↦ hsp s p)
    have hPr_deriv : holoPartial r Pr u =
        (-2 : ℂ) * ∑ s ∈ Finset.univ.erase r,
          ((x s - x r) * (y r - y s) * (z s - z r) / ((t r - t s) * (t s - t r))) * u s := by
      dsimp only [Pr]
      rw [holoPartial_const_mul r _ (DifferentiableAt.fun_sum fun s _ ↦
            DifferentiableAt.fun_sum fun p _ ↦ hsp s p),
        holoPartial_finset_sum r (Finset.univ.erase r)
            (fun s _ ↦ DifferentiableAt.fun_sum fun p _ ↦ hsp s p)]
      congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsr : s ≠ r := Finset.ne_of_mem_erase hs
      rw [holoPartial_finset_sum r (Finset.univ.erase s) (fun p _ ↦ hsp s p),
        Finset.sum_eq_single r _ (fun hr ↦
          (hr (Finset.mem_erase.mpr ⟨hsr.symm, Finset.mem_univ r⟩)).elim)]
      · rw [holoPartial_const_mul_pair]; simp [hsr]
      · intro p _ hpr; rw [holoPartial_const_mul_pair]; simp [hsr, hpr]
    rw [show (fun v ↦ twistedIBPPoly x y z t r r v *
          quadExpE A (WithLp.toLp 2 v) * twistedWeight μ v) =
        fun v ↦ (v r * Pr v) * quadExpE A (WithLp.toLp 2 v) * twistedWeight μ v by
        ext v; simp only [twistedIBPPoly_self, Pr]; ring,
      holoPartial_coord_mul_poly_quadExpE_weight A hSymm hDiag μ r hPr_diff hu, hPr_deriv]
    rfl
  have hdiv_k (k : Fin n) (hk : k ∈ Finset.univ.erase r) :
      holoPartial k (fun v ↦ twistedIBPPoly x y z t r k v *
        quadExpE A (WithLp.toLp 2 v) * twistedWeight μ v) u =
      ibpDivTermK x y z t μ r k u * (quadExpE A (WithLp.toLp 2 u) * twistedWeight μ u) := by
    have hkr : k ≠ r := Finset.ne_of_mem_erase hk
    let Pk : (Fin n → ℂ) → ℂ := fun v ↦
      2 * ∑ m ∈ Finset.univ.erase r,
        ((x r - x m) * (y r - y k) * (z r - z m) / ((t r - t k) * (t r - t m))) * v r * v m
    have hm (m : Fin n) : DifferentiableAt ℝ (fun v : Fin n → ℂ ↦
        ((x r - x m) * (y r - y k) * (z r - z m) / ((t r - t k) * (t r - t m))) * v r * v m) u :=
      ((differentiableAt_const _).fun_mul (diffAt_proj_R r u)).fun_mul (diffAt_proj_R m u)
    have hPk_diff : DifferentiableAt ℝ Pk u :=
      (differentiableAt_const _).fun_mul (DifferentiableAt.fun_sum fun m _ ↦ hm m)
    have hPk_deriv : holoPartial k Pk u =
        2 * ((x r - x k) * (y r - y k) * (z r - z k) / ((t r - t k) ^ 2)) * u r := by
      dsimp only [Pk]
      rw [holoPartial_const_mul k _ (DifferentiableAt.fun_sum fun m _ ↦ hm m),
        holoPartial_finset_sum k (Finset.univ.erase r) (fun m _ ↦ hm m),
        Finset.sum_eq_single k _ (fun hk' ↦ (hk' hk).elim)]
      · rw [holoPartial_const_mul_pair]; simp only [hkr.symm, ↓reduceIte, zero_mul, zero_add,
          mul_one]; ring
      · intro m _ hmk; rw [holoPartial_const_mul_pair]; simp [hkr.symm, hmk]
    rw [show (fun v ↦ twistedIBPPoly x y z t r k v *
          quadExpE A (WithLp.toLp 2 v) * twistedWeight μ v) =
        fun v ↦ (v k * Pk v) * quadExpE A (WithLp.toLp 2 v) * twistedWeight μ v by
        ext v; simp only [twistedIBPPoly_of_ne x y z t hkr, Pk]; ring,
      holoPartial_coord_mul_poly_quadExpE_weight A hSymm hDiag μ k hPk_diff hu, hPk_deriv]
    rfl
  rw [hdiv_r, Finset.sum_congr rfl hdiv_k, ← Finset.sum_mul, twistedIBP_div_poly_eq ht r u]
  ring

/-- The difference between the `y`-action and `z`-action of `twistedGaudinOp t μ r` on
`E(A(x, y, z; t), u) * M_μ(u)` is an exact total Wirtinger divergence in `u`. -/
theorem twistedGaudin_diff_eq_total_div {n : ℕ} {x y z t μ : Fin n → ℂ}
    (ht : Function.Injective t) (r : Fin n) {u : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) :
    twistedGaudinOp t μ r
      (fun y' ↦ quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u) * twistedWeight μ u) y -
    twistedGaudinOp t μ r
      (fun z' ↦ quadExpE (gaiottoMatrix x y z' t) (WithLp.toLp 2 u) * twistedWeight μ u) z =
      ∑ k : Fin n, holoPartial k (fun v ↦
        (twistedIBPPoly x y z t r k v - twistedIBPPoly x z y t r k v) *
          quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 v) * twistedWeight μ v) u := by
  have hconst (f : (Fin n → ℂ) → ℂ) (w : Fin n → ℂ) :
      twistedGaudinOp t μ r f w = twistedGaudinOpNoConst t μ r f w +
        (∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ * (μ r * μ s / 2)) * f w := by
    rw [twistedGaudinOp_apply, twistedGaudinOpNoConst_apply, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hconst, hconst,
    show (fun z' ↦ quadExpE (gaiottoMatrix x y z' t) (WithLp.toLp 2 u) * twistedWeight μ u) =
      fun z' ↦ quadExpE (gaiottoMatrix x z' y t) (WithLp.toLp 2 u) * twistedWeight μ u from
      funext fun z' ↦ by rw [gaiottoMatrix_swap_yz],
    twistedGaudin_pointwise_ibp_identity ht r hu,
    twistedGaudin_pointwise_ibp_identity ht r hu]
  simp_rw [gaiottoMatrix_swap_yz]
  rw [twistedReducedPoly_symm_yz x y z t r u]
  have hsub_sum :
      (∑ k : Fin n, holoPartial k (fun v ↦ twistedIBPPoly x y z t r k v *
          quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 v) * twistedWeight μ v) u) -
      (∑ k : Fin n, holoPartial k (fun v ↦ twistedIBPPoly x z y t r k v *
          quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 v) * twistedWeight μ v) u) =
      ∑ k : Fin n, holoPartial k (fun v ↦
        (twistedIBPPoly x y z t r k v - twistedIBPPoly x z y t r k v) *
          quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 v) * twistedWeight μ v) u := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd (a b c : Fin n → ℂ) :
        DifferentiableAt ℝ (fun v ↦ twistedIBPPoly a b c t r k v *
          quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 v) * twistedWeight μ v) u :=
      ((diffAt_twistedIBPPoly a b c t r k u).fun_mul
        (diffAt_u_quadExpE (gaiottoMatrix x y z t) u)).fun_mul (diffAt_twistedWeight μ hu)
    rw [← holoPartial_sub k (hd x y z) (hd x z y)]
    congr 1; ext v; ring
  linear_combination hsub_sum

/-- The difference between the `x`-action and `y`-action of `twistedGaudinOp t μ r` on
`E(A(x, y, z; t), u) * M_μ(u)` is an exact total Wirtinger divergence in `u`. -/
theorem twistedGaudin_diff_xy_eq_total_div {n : ℕ} {x y z t μ : Fin n → ℂ}
    (ht : Function.Injective t) (r : Fin n) {u : Fin n → ℂ} (hu : ∀ i, u i ≠ 0) :
    twistedGaudinOp t μ r
      (fun x' ↦ quadExpE (gaiottoMatrix x' y z t) (WithLp.toLp 2 u) * twistedWeight μ u) x -
    twistedGaudinOp t μ r
      (fun y' ↦ quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u) * twistedWeight μ u) y =
      ∑ k : Fin n, holoPartial k (fun v ↦
        (twistedIBPPoly z x y t r k v - twistedIBPPoly z y x t r k v) *
          quadExpE (gaiottoMatrix x y z t) (WithLp.toLp 2 v) * twistedWeight μ v) u := by
  have h1 : (fun x' ↦ quadExpE (gaiottoMatrix x' y z t) (WithLp.toLp 2 u) * twistedWeight μ u) =
      fun x' ↦ quadExpE (gaiottoMatrix z x' y t) (WithLp.toLp 2 u) * twistedWeight μ u :=
    funext fun x' ↦ by rw [gaiottoMatrix_swap_xz, gaiottoMatrix_swap_yz]
  have h2 : (fun y' ↦ quadExpE (gaiottoMatrix x y' z t) (WithLp.toLp 2 u) * twistedWeight μ u) =
      fun y' ↦ quadExpE (gaiottoMatrix z x y' t) (WithLp.toLp 2 u) * twistedWeight μ u :=
    funext fun y' ↦ by rw [gaiottoMatrix_swap_xz, gaiottoMatrix_swap_yz]
  rw [h1, h2, show gaiottoMatrix x y z t = gaiottoMatrix z x y t by
    rw [gaiottoMatrix_swap_xz, gaiottoMatrix_swap_yz]]
  exact twistedGaudin_diff_eq_total_div ht r hu

/-! ## Section 3: Unconditional Closed-Form `n = 3` Twisted Kernel & L547 Counterexample -/

/-- Closed-form `λ`-twisted Gaiotto kernel for `n = 3` (four marked points), up to a constant
depending only on `μ`. -/
noncomputable def twistedKernelN3 (μ x y z t : Fin 3 → ℂ) : ℂ :=
  ((‖gaiottoMatrix x y z t 0 1‖ : ℝ) : ℂ) ^ (-(μ 0 + μ 1 - μ 2)) *
  ((‖gaiottoMatrix x y z t 0 2‖ : ℝ) : ℂ) ^ (-(μ 0 + μ 2 - μ 1)) *
  ((‖gaiottoMatrix x y z t 1 2‖ : ℝ) : ℂ) ^ (-(μ 1 + μ 2 - μ 0))

/-- Definitional equation for `twistedKernelN3`. -/
theorem twistedKernelN3_def (μ x y z t : Fin 3 → ℂ) :
    twistedKernelN3 μ x y z t =
      ((‖gaiottoMatrix x y z t 0 1‖ : ℝ) : ℂ) ^ (-(μ 0 + μ 1 - μ 2)) *
      ((‖gaiottoMatrix x y z t 0 2‖ : ℝ) : ℂ) ^ (-(μ 0 + μ 2 - μ 1)) *
      ((‖gaiottoMatrix x y z t 1 2‖ : ℝ) : ℂ) ^ (-(μ 1 + μ 2 - μ 0)) := by rfl

/-- Symmetry of `twistedKernelN3` under swapping `x` and `y`. -/
theorem twistedKernelN3_swap_xy (μ x y z t : Fin 3 → ℂ) :
    twistedKernelN3 μ y x z t = twistedKernelN3 μ x y z t := by
  simp only [twistedKernelN3_def, gaiottoMatrix_swap_xy]

/-- Symmetry of `twistedKernelN3` under swapping `y` and `z`. -/
theorem twistedKernelN3_swap_yz (μ x y z t : Fin 3 → ℂ) :
    twistedKernelN3 μ x z y t = twistedKernelN3 μ x y z t := by
  simp only [twistedKernelN3_def, gaiottoMatrix_swap_yz]

/-- Symmetry of `twistedKernelN3` under swapping `x` and `z`. -/
theorem twistedKernelN3_swap_xz (μ x y z t : Fin 3 → ℂ) :
    twistedKernelN3 μ z y x t = twistedKernelN3 μ x y z t := by
  simp only [twistedKernelN3_def, gaiottoMatrix_swap_xz]

/-- At `μ = 1` (untwisted case `λ = -1`), `twistedKernelN3` recovers `2 * |det A|⁻¹`. -/
theorem twistedKernelN3_untwisted (x y z t : Fin 3 → ℂ) :
    twistedKernelN3 (fun _ ↦ 1) x y z t =
      2 * ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ)⁻¹ := by
  rw [twistedKernelN3_def, show -(1 + 1 - 1 : ℂ) = -1 by norm_num,
    Complex.cpow_neg_one, Complex.cpow_neg_one, Complex.cpow_neg_one]
  have hdet : (gaiottoMatrix x y z t).det =
      2 * gaiottoMatrix x y z t 0 1 * gaiottoMatrix x y z t 0 2 * gaiottoMatrix x y z t 1 2 := by
    rw [Matrix.det_fin_three, gaiottoMatrix_diag, gaiottoMatrix_diag, gaiottoMatrix_diag,
      (gaiottoMatrix_isSymm x y z t).apply 0 1, (gaiottoMatrix_isSymm x y z t).apply 0 2,
      (gaiottoMatrix_isSymm x y z t).apply 1 2]
    ring
  rw [hdet, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  push_cast; simp only [mul_inv]; ring

end

section KernelN3Helpers

private theorem gaiottoMatrix_ne_zero_of_inj {n : ℕ} {x y z t : Fin n → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (ht : Function.Injective t) {i j : Fin n} (hij : i ≠ j) :
    gaiottoMatrix x y z t i j ≠ 0 := by
  rw [gaiottoMatrix_apply_of_ne hij]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hx.ne hij)) (sub_ne_zero.mpr (hy.ne hij)))
      (sub_ne_zero.mpr (hz.ne hij)))
    (sub_ne_zero.mpr (ht.ne hij))

private theorem twistedKernelN3_ne_zero {μ x y z t : Fin 3 → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (ht : Function.Injective t) : twistedKernelN3 μ x y z t ≠ 0 := by
  rw [twistedKernelN3_def]
  have hne (i j : Fin 3) (hij : i ≠ j) (p : ℂ) :
      ((‖gaiottoMatrix x y z t i j‖ : ℝ) : ℂ) ^ p ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (gaiottoMatrix_ne_zero_of_inj hx hy hz ht hij)))]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero (mul_ne_zero (hne 0 1 (by decide) _) (hne 0 2 (by decide) _))
    (hne 1 2 (by decide) _)

/-- Half-exponent `-(μ_r + μ_j - μ_k) / 2` written symmetrically without `Fin 3` negation. -/
private noncomputable def halfExpN3 (μ : Fin 3 → ℂ) (r j : Fin 3) : ℂ :=
  ((μ 0 + μ 1 + μ 2) - 2 * (μ r + μ j)) / 2

/-- Logarithmic Wirtinger derivative coefficient `L_r(y)` of `twistedKernelN3` in `y`. -/
private noncomputable def logDerivN3 (μ y : Fin 3 → ℂ) (r : Fin 3) : ℂ :=
  ∑ j ∈ Finset.univ.erase r, halfExpN3 μ r j / (y r - y j)

private theorem diffAt_gaiotto_entry_y {x z t : Fin 3 → ℂ} (y : Fin 3 → ℂ)
    {i j : Fin 3} (hij : i ≠ j) :
    DifferentiableAt ℂ (fun y' : Fin 3 → ℂ ↦ gaiottoMatrix x y' z t i j) y := by
  rw [show (fun y' : Fin 3 → ℂ ↦ gaiottoMatrix x y' z t i j) =
      fun y' ↦ ((x i - x j) * (z i - z j) / (t i - t j)) * (y' i - y' j) from
    funext fun y' ↦ by rw [gaiottoMatrix_apply_of_ne hij]; ring]
  exact (differentiableAt_const _).fun_mul ((diffAt_proj_C i y).fun_sub (diffAt_proj_C j y))

private theorem holoPartial_norm_gaiotto_y {x y z t : Fin 3 → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (ht : Function.Injective t) (r : Fin 3) {i j : Fin 3} (hij : i ≠ j) (p : ℂ) :
    DifferentiableAt ℝ (fun y' ↦ ((‖gaiottoMatrix x y' z t i j‖ : ℝ) : ℂ) ^ p) y ∧
    holoPartial r (fun y' ↦ ((‖gaiottoMatrix x y' z t i j‖ : ℝ) : ℂ) ^ p) y =
      (p / 2) * (((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) / (y i - y j)) *
        ((‖gaiottoMatrix x y z t i j‖ : ℝ) : ℂ) ^ p := by
  have hdg := diffAt_gaiotto_entry_y (x := x) (z := z) (t := t) y hij
  have hne := gaiottoMatrix_ne_zero_of_inj hx hy hz ht hij
  refine ⟨diffAt_norm_cpow_comp p hdg hne, ?_⟩
  rw [holoPartial_norm_cpow_comp r p hdg hne]
  have hdiv : holoPartial r (fun y' ↦ gaiottoMatrix x y' z t i j) y / gaiottoMatrix x y z t i j =
      ((if i = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) / (y i - y j) := by
    rw [show (fun y' : Fin 3 → ℂ ↦ gaiottoMatrix x y' z t i j) =
          fun y' ↦ ((x i - x j) * (z i - z j) / (t i - t j)) * (y' i - y' j) from
        funext fun y' ↦ by rw [gaiottoMatrix_apply_of_ne hij]; ring,
      holoPartial_const_mul r _ ((diffAt_proj_R i y).fun_sub (diffAt_proj_R j y)),
      holoPartial_coord_diff, gaiottoMatrix_apply_of_ne hij]
    have hxij : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij)
    have hyij : y i - y j ≠ 0 := sub_ne_zero.mpr (hy.ne hij)
    have hzij : z i - z j ≠ 0 := sub_ne_zero.mpr (hz.ne hij)
    have htij : t i - t j ≠ 0 := sub_ne_zero.mpr (ht.ne hij)
    field_simp [hxij, hyij, hzij, htij]
  rw [hdiv]

private theorem diffAt_twistedKernelN3_y (μ : Fin 3 → ℂ) {x y z t : Fin 3 → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (ht : Function.Injective t) :
    DifferentiableAt ℝ (fun y' ↦ twistedKernelN3 μ x y' z t) y := by
  simp_rw [twistedKernelN3_def]
  exact ((holoPartial_norm_gaiotto_y hx hy hz ht 0 (i := 0) (j := 1) (by decide) _).1.fun_mul
    (holoPartial_norm_gaiotto_y hx hy hz ht 0 (i := 0) (j := 2) (by decide) _).1).fun_mul
    (holoPartial_norm_gaiotto_y hx hy hz ht 0 (i := 1) (j := 2) (by decide) _).1

private theorem holoPartial_twistedKernelN3_y (μ : Fin 3 → ℂ) {x y z t : Fin 3 → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (ht : Function.Injective t) (r : Fin 3) :
    holoPartial r (fun y' ↦ twistedKernelN3 μ x y' z t) y =
      logDerivN3 μ y r * twistedKernelN3 μ x y z t := by
  have h01 := holoPartial_norm_gaiotto_y hx hy hz ht r (i := 0) (j := 1) (by decide)
    (-(μ 0 + μ 1 - μ 2))
  have h02 := holoPartial_norm_gaiotto_y hx hy hz ht r (i := 0) (j := 2) (by decide)
    (-(μ 0 + μ 2 - μ 1))
  have h12 := holoPartial_norm_gaiotto_y hx hy hz ht r (i := 1) (j := 2) (by decide)
    (-(μ 1 + μ 2 - μ 0))
  simp_rw [twistedKernelN3_def]
  rw [holoPartial_mul r (h01.1.fun_mul h02.1) h12.1, holoPartial_mul r h01.1 h02.1,
    h01.2, h02.2, h12.2]
  have hsum : (-(μ 0 + μ 1 - μ 2) / 2) *
        (((if (0 : Fin 3) = r then (1 : ℂ) else 0) - if (1 : Fin 3) = r then 1 else 0) /
          (y 0 - y 1)) +
      (-(μ 0 + μ 2 - μ 1) / 2) *
        (((if (0 : Fin 3) = r then (1 : ℂ) else 0) - if (2 : Fin 3) = r then 1 else 0) /
          (y 0 - y 2)) +
      (-(μ 1 + μ 2 - μ 0) / 2) *
        (((if (1 : Fin 3) = r then (1 : ℂ) else 0) - if (2 : Fin 3) = r then 1 else 0) /
          (y 1 - y 2)) = logDerivN3 μ y r := by
    have hne (i j : Fin 3) (h : i ≠ j) : y i - y j ≠ 0 := sub_ne_zero.mpr (hy.ne h)
    fin_cases r <;> simp [logDerivN3, halfExpN3, Fin.sum_univ_three] <;>
      field_simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide),
        hne 1 0 (by decide), hne 2 0 (by decide), hne 2 1 (by decide)] <;> ring
  rw [← hsum]; ring

private theorem holoPartial_inv_diff {y : Fin 3 → ℂ} (hy : Function.Injective y)
    (r s j : Fin 3) (hsj : s ≠ j) :
    DifferentiableAt ℂ (fun y' : Fin 3 → ℂ ↦ (y' s - y' j)⁻¹) y ∧
    holoPartial r (fun y' : Fin 3 → ℂ ↦ (y' s - y' j)⁻¹) y =
      -(((if s = r then (1 : ℂ) else 0) - (if j = r then 1 else 0)) / (y s - y j) ^ 2) := by
  have hsub := (diffAt_proj_C s y).fun_sub (diffAt_proj_C j y)
  have hne : y s - y j ≠ 0 := sub_ne_zero.mpr (hy.ne hsj)
  have hdiff : DifferentiableAt ℂ (fun y' : Fin 3 → ℂ ↦ (y' s - y' j)⁻¹) y := hsub.fun_inv hne
  refine ⟨hdiff, ?_⟩
  have hhas : HasFDerivAt (fun y' : Fin 3 → ℂ ↦ (y' s - y' j)⁻¹)
      ((-((y s - y j) ^ 2)⁻¹) • fderiv ℂ (fun y' : Fin 3 → ℂ ↦ y' s - y' j) y) y :=
    (hasDerivAt_inv hne).comp_hasFDerivAt y hsub.hasFDerivAt
  rw [holoPartial_eq_fderiv r hdiff, hhas.fderiv, smul_apply, smul_eq_mul,
    ← holoPartial_eq_fderiv r hsub, holoPartial_coord_diff]
  field_simp [hne]

private theorem holoPartial_logDerivN3 (μ : Fin 3 → ℂ) {y : Fin 3 → ℂ}
    (hy : Function.Injective y) {r s : Fin 3} (hrs : r ≠ s) :
    DifferentiableAt ℝ (fun y' ↦ logDerivN3 μ y' s) y ∧
    holoPartial r (fun y' ↦ logDerivN3 μ y' s) y = halfExpN3 μ r s / (y r - y s) ^ 2 := by
  have hterm (j : Fin 3) (hj : j ∈ Finset.univ.erase s) :
      DifferentiableAt ℝ (fun y' : Fin 3 → ℂ ↦ halfExpN3 μ s j / (y' s - y' j)) y := by
    simp_rw [div_eq_mul_inv]
    exact (differentiableAt_const _).fun_mul
      ((holoPartial_inv_diff hy r s j (Finset.ne_of_mem_erase hj).symm).1.restrictScalars ℝ)
  refine ⟨DifferentiableAt.fun_sum hterm, ?_⟩
  change holoPartial r (fun y' ↦ ∑ j ∈ Finset.univ.erase s, halfExpN3 μ s j / (y' s - y' j)) y = _
  rw [holoPartial_finset_sum r (Finset.univ.erase s) hterm,
    Finset.sum_eq_single r _ (fun hr ↦ (hr (Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ r⟩)).elim)]
  · simp_rw [div_eq_mul_inv]
    have hinv := holoPartial_inv_diff hy r s r hrs.symm
    rw [holoPartial_const_mul r _ (hinv.1.restrictScalars ℝ), hinv.2]
    have hden : (y s - y r) ^ 2 = (y r - y s) ^ 2 := by ring
    have hexp : halfExpN3 μ s r = halfExpN3 μ r s := by simp only [halfExpN3]; ring
    simp only [hrs.symm, ↓reduceIte, zero_sub, neg_div, neg_neg, hden, hexp]; ring
  · intro j hj hjr
    simp_rw [div_eq_mul_inv]
    have hinv := holoPartial_inv_diff hy r s j (Finset.ne_of_mem_erase hj).symm
    rw [holoPartial_const_mul r _ (hinv.1.restrictScalars ℝ), hinv.2]
    simp [hrs.symm, hjr]

private theorem holoPartial_second_twistedKernelN3_y (μ : Fin 3 → ℂ) {x y z t : Fin 3 → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (ht : Function.Injective t) {r s : Fin 3} (hrs : r ≠ s) :
    holoPartial r (holoPartial s (fun y' ↦ twistedKernelN3 μ x y' z t)) y =
      (halfExpN3 μ r s / (y r - y s) ^ 2 + logDerivN3 μ y r * logDerivN3 μ y s) *
        twistedKernelN3 μ x y z t := by
  have hopen : ∀ᶠ y' in nhds y, Function.Injective y' := by
    have hpair (i j : Fin 3) (hij : i ≠ j) : ∀ᶠ y' : Fin 3 → ℂ in nhds y, y' i ≠ y' j := by
      have hc : Continuous (fun y' : Fin 3 → ℂ ↦ y' i - y' j) :=
        (continuous_apply i).sub (continuous_apply j)
      filter_upwards [hc.continuousAt.eventually_ne (sub_ne_zero.mpr (hy.ne hij))] with y' hy'
      exact sub_ne_zero.mp hy'
    filter_upwards [hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 1 2 (by decide)] with
      y' h01 h02 h12
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  have hev : holoPartial s (fun y' ↦ twistedKernelN3 μ x y' z t) =ᶠ[nhds y]
      fun y' ↦ logDerivN3 μ y' s * twistedKernelN3 μ x y' z t := by
    filter_upwards [hopen] with y' hy'; exact holoPartial_twistedKernelN3_y μ hx hy' hz ht s
  have hL := holoPartial_logDerivN3 μ hy hrs
  rw [holoPartial_congr_of_eventuallyEq r hev,
    holoPartial_mul r hL.1 (diffAt_twistedKernelN3_y μ hx hy hz ht), hL.2,
    holoPartial_twistedKernelN3_y μ hx hy hz ht r]
  ring

private noncomputable def paperL547FactorN3 (μ lam t y : Fin 3 → ℂ) (r : Fin 3) : ℂ :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
    (-(y r - y s) ^ 2 *
        (halfExpN3 μ r s / (y r - y s) ^ 2 + logDerivN3 μ y r * logDerivN3 μ y s) +
      (y r - y s) * (lam r * logDerivN3 μ y r - lam s * logDerivN3 μ y s) +
      lam r * lam s / 2)

private theorem paperL547_twistedKernelN3_y (μ lam : Fin 3 → ℂ) {x y z t : Fin 3 → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (ht : Function.Injective t) (r : Fin 3) :
    paperL547TwistedGaudinOp t lam r (fun y' ↦ twistedKernelN3 μ x y' z t) y =
      paperL547FactorN3 μ lam t y r * twistedKernelN3 μ x y z t := by
  rw [paperL547TwistedGaudinOp_apply, paperL547FactorN3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [holoPartial_second_twistedKernelN3_y μ hx hy hz ht (Finset.ne_of_mem_erase hs).symm,
    holoPartial_twistedKernelN3_y μ hx hy hz ht r,
    holoPartial_twistedKernelN3_y μ hx hy hz ht s]
  ring

private theorem paperL547_counterexample_core (lam : Fin 3 → ℂ)
    (hval : paperL547FactorN3 ![1, 2, 3] lam ![0, 1, 3] ![1, 2, 5] 0 ≠
      paperL547FactorN3 ![1, 2, 3] lam ![0, 1, 3] ![1, 4, 9] 0) :
    let μ : Fin 3 → ℂ := ![1, 2, 3]
    let t : Fin 3 → ℂ := ![0, 1, 3]
    let x : Fin 3 → ℂ := ![0, 1, 2]
    let y : Fin 3 → ℂ := ![1, 2, 5]
    let z : Fin 3 → ℂ := ![1, 4, 9]
    paperL547TwistedGaudinOp t lam 0 (fun y' ↦ twistedKernelN3 μ x y' z t) y ≠
      paperL547TwistedGaudinOp t lam 0 (fun z' ↦ twistedKernelN3 μ x y z' t) z := by
  intro μ t x y z
  have hinj (v : Fin 3 → ℂ) (h01 : v 0 ≠ v 1) (h02 : v 0 ≠ v 2) (h12 : v 1 ≠ v 2) :
      Function.Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  have hx := hinj x (by norm_num [x]) (by norm_num [x]) (by norm_num [x])
  have hy := hinj y (by norm_num [y]) (by norm_num [y]) (by norm_num [y])
  have hz := hinj z (by norm_num [z]) (by norm_num [z]) (by norm_num [z])
  have ht := hinj t (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
  rw [paperL547_twistedKernelN3_y μ lam hx hy hz ht 0,
    show (fun z' ↦ twistedKernelN3 μ x y z' t) = fun z' ↦ twistedKernelN3 μ x z' y t from
      funext fun z' ↦ (twistedKernelN3_swap_yz μ x y z' t).symm,
    paperL547_twistedKernelN3_y μ lam hx hz hy ht 0, twistedKernelN3_swap_yz μ x y z t]
  exact fun heq ↦ hval (mul_right_cancel₀ (twistedKernelN3_ne_zero hx hy hz ht) heq)

end KernelN3Helpers

public section

/-- Closed-form eigenvalue formula for `twistedGaudinOp t μ r` acting on the `y` variable of
`twistedKernelN3 μ x y z t`: the eigenvalue depends only on `(t, μ, r)` and is independent of
`(x, y, z)`. -/
theorem twistedGaudinOp_twistedKernelN3_y (μ : Fin 3 → ℂ) {x y z t : Fin 3 → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (ht : Function.Injective t) (r : Fin 3) :
    twistedGaudinOp t μ r (fun y' ↦ twistedKernelN3 μ x y' z t) y =
      (∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
        (((2 * (μ r + μ s) - (μ 0 + μ 1 + μ 2)) / 2) * (1 - (μ 0 + μ 1 + μ 2) / 2) +
          μ r * μ s / 2)) * twistedKernelN3 μ x y z t := by
  rw [twistedGaudinOp_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
  rw [holoPartial_second_twistedKernelN3_y μ hx hy hz ht hrs,
    holoPartial_twistedKernelN3_y μ hx hy hz ht r,
    holoPartial_twistedKernelN3_y μ hx hy hz ht s]
  suffices h : -(y r - y s) ^ 2 *
        (halfExpN3 μ r s / (y r - y s) ^ 2 + logDerivN3 μ y r * logDerivN3 μ y s) +
      (y r - y s) * (μ s * logDerivN3 μ y r - μ r * logDerivN3 μ y s) + μ r * μ s / 2 =
      ((2 * (μ r + μ s) - (μ 0 + μ 1 + μ 2)) / 2) * (1 - (μ 0 + μ 1 + μ 2) / 2) +
        μ r * μ s / 2 by
    linear_combination ((t r - t s)⁻¹ * twistedKernelN3 μ x y z t) * h
  have hne (i j : Fin 3) (h : i ≠ j) : y i - y j ≠ 0 := sub_ne_zero.mpr (hy.ne h)
  fin_cases r <;> fin_cases s
  all_goals first
    | exact absurd rfl hrs
    | (simp [logDerivN3, halfExpN3, Fin.sum_univ_three]
       field_simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide),
         hne 1 0 (by decide), hne 2 0 (by decide), hne 2 1 (by decide)]
       ring)

/-- Unconditional intertwining of the `λ`-twisted Gaudin operators for `n = 3` (four marked
points) on the closed-form kernel `twistedKernelN3`. -/
theorem twistedGaudin_intertwining_n3 (μ : Fin 3 → ℂ) {x y z t : Fin 3 → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) (hz : Function.Injective z)
    (ht : Function.Injective t) (r : Fin 3) :
    twistedGaudinOp t μ r (fun x' ↦ twistedKernelN3 μ x' y z t) x =
      twistedGaudinOp t μ r (fun y' ↦ twistedKernelN3 μ x y' z t) y ∧
    twistedGaudinOp t μ r (fun y' ↦ twistedKernelN3 μ x y' z t) y =
      twistedGaudinOp t μ r (fun z' ↦ twistedKernelN3 μ x y z' t) z := by
  have hy_eq := twistedGaudinOp_twistedKernelN3_y μ hx hy hz ht r
  have hx_eq := twistedGaudinOp_twistedKernelN3_y μ hy hx hz ht r
  have hz_eq := twistedGaudinOp_twistedKernelN3_y μ hx hz hy ht r
  rw [show (fun y' ↦ twistedKernelN3 μ y y' z t) = fun x' ↦ twistedKernelN3 μ x' y z t from
      funext fun x' ↦ twistedKernelN3_swap_xy μ x' y z t,
    twistedKernelN3_swap_xy μ x y z t] at hx_eq
  rw [show (fun y' ↦ twistedKernelN3 μ x y' y t) = fun z' ↦ twistedKernelN3 μ x y z' t from
      funext fun z' ↦ twistedKernelN3_swap_yz μ x y z' t,
    twistedKernelN3_swap_yz μ x y z t] at hz_eq
  exact ⟨hx_eq.trans hy_eq.symm, hy_eq.trans hz_eq.symm⟩

/-- Counterexample showing that the literal index-swapped twisted Gaudin formula
`paperL547TwistedGaudinOp` with `λ = -μ` does not intertwine `twistedKernelN3`. -/
theorem paperL547TwistedGaudinOp_not_intertwining_n3 :
    let μ : Fin 3 → ℂ := ![1, 2, 3]
    let t : Fin 3 → ℂ := ![0, 1, 3]
    let x : Fin 3 → ℂ := ![0, 1, 2]
    let y : Fin 3 → ℂ := ![1, 2, 5]
    let z : Fin 3 → ℂ := ![1, 4, 9]
    paperL547TwistedGaudinOp t (fun i ↦ -μ i) 0 (fun y' ↦ twistedKernelN3 μ x y' z t) y ≠
      paperL547TwistedGaudinOp t (fun i ↦ -μ i) 0 (fun z' ↦ twistedKernelN3 μ x y z' t) z :=
  paperL547_counterexample_core (fun i ↦ -(![1, 2, 3] : Fin 3 → ℂ) i) (by
    simp only [paperL547FactorN3, logDerivN3, halfExpN3, Fin.sum_univ_three,
      Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    norm_num)

/-- Counterexample showing that `paperL547TwistedGaudinOp` also fails to intertwine
`twistedKernelN3` when evaluated at `+μ` instead of `-μ`. -/
theorem paperL547TwistedGaudinOp_pos_not_intertwining_n3 :
    let μ : Fin 3 → ℂ := ![1, 2, 3]
    let t : Fin 3 → ℂ := ![0, 1, 3]
    let x : Fin 3 → ℂ := ![0, 1, 2]
    let y : Fin 3 → ℂ := ![1, 2, 5]
    let z : Fin 3 → ℂ := ![1, 4, 9]
    paperL547TwistedGaudinOp t μ 0 (fun y' ↦ twistedKernelN3 μ x y' z t) y ≠
      paperL547TwistedGaudinOp t μ 0 (fun z' ↦ twistedKernelN3 μ x y z' t) z :=
  paperL547_counterexample_core (![1, 2, 3] : Fin 3 → ℂ) (by
    simp only [paperL547FactorN3, logDerivN3, halfExpN3, Fin.sum_univ_three,
      Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    norm_num)

end

end Papers.arxiv_2212_06932
