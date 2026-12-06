module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.IterativeSchemes
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2207_08632.ReactionDiffusionPDE

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# VIM and BLUES Initial Profiles and Polynomial Temporal Sequences

This module formalizes the initial profiles, polynomial temporal step operators, and polynomial
temporal sequences for the four iterative procedures (Picard, Mann, Ishikawa, and Hybrid
Picard--Krasnoselskii) applied to the variational iteration method (VIM) and the Beyond Linear Use
of Equation Superposition (BLUES) function method for the nonlinear reaction-diffusion-advection
equation from Jonas Berx, *Convergence acceleration for the BLUES function method*
(`arXiv:2207.08632`).

## Main declarations

* **Initial profiles and polynomial temporal operators**: `vimInit`, `bluesInit`,
  `polyIntegral`, `vimPolyStep`, `bluesPolyStep`, `vimPolyStep_affine`, `bluesPolyStep_affine`,
  `vimOp_separable_poly`, `bluesOp_separable_poly`, and `bluesOp_congr_on_Icc`.
* **Polynomial temporal sequences**: `vimPicardPoly`, `vimMannPoly`, `vimIshikawaMidPoly`,
  `vimIshikawaPoly`, `vimHybridMidPoly`, `vimHybridPoly`, `bluesPicardPoly`, `bluesMannPoly`,
  `bluesIshikawaMidPoly`, `bluesIshikawaPoly`, `bluesHybridMidPoly`, `bluesHybridPoly`, their
  normalization at $t = 0$, two-step affine recurrences, and explicit Picard power-series sums.

## Source correspondence

`BLUES_convergence.tex`:
* Section 2: Eqs. (4a)--(4b) (`BLUES_convergence.tex:124--130`).
* Section 4: polynomial temporal representation of
  Mann, Ishikawa, and Hybrid Picard--Krasnoselskii VIM and BLUES approximants.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08632

open Filter MeasureTheory Set

/-! ### 1. Initial Profiles and Polynomial Temporal Operators -/

/-- Initial spatial-temporal profile $u_0(x, t) = f(x) = \mathrm{e}^{-x}$ for VIM. -/
@[expose] def vimInit (x _ : ℝ) : ℝ := initialProfile x

/-- Function-level defining formula for `vimInit`. -/
theorem vimInit_def : vimInit = fun x _ : ℝ ↦ initialProfile x := rfl

/-- Pointwise evaluation formula for `vimInit`. -/
@[simp, grind =]
theorem vimInit_apply (x t : ℝ) : vimInit x t = initialProfile x := rfl

/-- Separable polynomial representation of `vimInit`. -/
theorem vimInit_eq_separable_one (x t : ℝ) :
    vimInit x t = Real.exp (-x) * (1 : Polynomial ℝ).eval t := by
  simp [vimInit_apply, initialProfile_apply]

/-- Homogeneous initial profile $u^{(0)}(x, t) = \mathrm{e}^{-a t - x}$ for BLUES. -/
@[expose] def bluesInit (a x t : ℝ) : ℝ := Real.exp (-a * t - x)

/-- Function-level defining formula for `bluesInit`. -/
theorem bluesInit_def (a : ℝ) : bluesInit a = fun x t : ℝ ↦ Real.exp (-a * t - x) := rfl

/-- Pointwise evaluation formula for `bluesInit`. -/
@[simp, grind =]
theorem bluesInit_apply (a x t : ℝ) : bluesInit a x t = Real.exp (-a * t - x) := rfl

/-- Modulated polynomial representation of `bluesInit`. -/
theorem bluesInit_eq_separable_one (a x t : ℝ) :
    bluesInit a x t = Real.exp (-a * t - x) * (1 : Polynomial ℝ).eval t := by
  simp [bluesInit_apply]

/-- Formal polynomial antiderivative $\int_0^X P(s)\,\mathrm{d}s$ vanishing at $0$. -/
@[expose] def polyIntegral (P : Polynomial ℝ) : Polynomial ℝ :=
  P.sum fun i c ↦ Polynomial.C (c / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)

/-- Defining equation for `polyIntegral`. -/
theorem polyIntegral_def (P : Polynomial ℝ) :
    polyIntegral P =
      P.sum fun i c ↦ Polynomial.C (c / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1) := rfl

private lemma polyIntegral_eval_zero (P : Polynomial ℝ) : (polyIntegral P).eval 0 = 0 := by
  rw [polyIntegral, Polynomial.sum_def, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

private lemma polyIntegral_derivative (P : Polynomial ℝ) : (polyIntegral P).derivative = P := by
  rw [polyIntegral, Polynomial.sum_def, map_sum]
  conv_rhs => rw [P.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.derivative_C_mul_X_pow]
  have hpos : ((i : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  congr 1; field_simp [hpos]

private lemma polyIntegral_add (P Q : Polynomial ℝ) :
    polyIntegral (P + Q) = polyIntegral P + polyIntegral Q := by
  refine Polynomial.sum_add_index P Q _ (fun _ ↦ by simp) fun i c₁ c₂ ↦ ?_
  rw [← add_mul, ← Polynomial.C_add, add_div]

private lemma polyIntegral_smul (r : ℝ) (P : Polynomial ℝ) :
    polyIntegral (r • P) = r • polyIntegral P := by
  rw [polyIntegral, polyIntegral, Polynomial.sum_smul_index' _ _ _ (fun _ ↦ by simp),
    Polynomial.sum_def, Polynomial.sum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, smul_eq_mul, mul_div_assoc']

private lemma polyIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyIntegral (∑ i ∈ s, f i) = ∑ i ∈ s, polyIntegral (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyIntegral]
  | insert a s ha ih => rw [Finset.sum_insert ha, polyIntegral_add, ih, Finset.sum_insert ha]

private lemma polyIntegral_C_mul_X_pow (c : ℝ) (n : ℕ) :
    polyIntegral (Polynomial.C c * Polynomial.X ^ n) =
      Polynomial.C (c / ((n : ℝ) + 1)) * Polynomial.X ^ (n + 1) := by
  rw [polyIntegral, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.sum_monomial_index _ _ (by simp)]

private lemma contDiff_eval (P : Polynomial ℝ) : ContDiff ℝ 1 (fun s : ℝ ↦ P.eval s) := by
  have hfn : (fun s : ℝ ↦ P.eval s) = fun s : ℝ ↦ ∑ i ∈ P.support, P.coeff i * s ^ i := by
    ext s
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp
  rw [hfn]; fun_prop

private lemma intervalIntegral_eval_eq_polyIntegral (P : Polynomial ℝ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, P.eval s) = (polyIntegral P).eval t := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ (polyIntegral P).eval r) (P.eval s) s := fun s ↦ by
    simpa [polyIntegral_derivative] using (polyIntegral P).hasDerivAt s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    ((contDiff_eval P).continuous.intervalIntegrable 0 t)
  simpa [polyIntegral_eval_zero] using hftc

/-- Temporal polynomial step operator $P \mapsto 1 - (a - 1) \int_0^X P(s)\,\mathrm{d}s$ for VIM. -/
@[expose] def vimPolyStep (a : ℝ) (P : Polynomial ℝ) : Polynomial ℝ := 1 - (a - 1) • polyIntegral P

/-- Definitional equality for `vimPolyStep`. -/
theorem vimPolyStep_def (a : ℝ) (P : Polynomial ℝ) :
    vimPolyStep a P = 1 - (a - 1) • polyIntegral P := rfl

/-- Temporal polynomial step operator $Q \mapsto 1 + \int_0^X Q(s)\,\mathrm{d}s$ for BLUES. -/
@[expose] def bluesPolyStep (Q : Polynomial ℝ) : Polynomial ℝ := 1 + polyIntegral Q

/-- Definitional equality for `bluesPolyStep`. -/
theorem bluesPolyStep_def (Q : Polynomial ℝ) : bluesPolyStep Q = 1 + polyIntegral Q := rfl

/-- Pointwise evaluation formula for `vimPolyStep`. -/
@[simp, grind =]
theorem vimPolyStep_eval (a : ℝ) (P : Polynomial ℝ) (t : ℝ) :
    (vimPolyStep a P).eval t = 1 - (a - 1) * (polyIntegral P).eval t := by
  simp [vimPolyStep_def]

/-- Pointwise evaluation formula for `bluesPolyStep`. -/
@[simp, grind =]
theorem bluesPolyStep_eval (Q : Polynomial ℝ) (t : ℝ) :
    (bluesPolyStep Q).eval t = 1 + (polyIntegral Q).eval t := by
  simp [bluesPolyStep_def]

/-- Every polynomial produced by `vimPolyStep` evaluates to $1$ at $t = 0$. -/
theorem vimPolyStep_eval_zero (a : ℝ) (P : Polynomial ℝ) : (vimPolyStep a P).eval 0 = 1 := by
  simp [vimPolyStep_eval, polyIntegral_eval_zero]

/-- Every polynomial produced by `bluesPolyStep` evaluates to $1$ at $t = 0$. -/
theorem bluesPolyStep_eval_zero (Q : Polynomial ℝ) : (bluesPolyStep Q).eval 0 = 1 := by
  simp [bluesPolyStep_eval, polyIntegral_eval_zero]

/-- `vimPolyStep a` preserves affine combinations $(1 - c) P + c Q$ on $\mathbb{R}[X]$. -/
theorem vimPolyStep_affine (a : ℝ) (P Q : Polynomial ℝ) (c : ℝ) :
    vimPolyStep a ((1 - c) • P + c • Q) = (1 - c) • vimPolyStep a P + c • vimPolyStep a Q := by
  ext i
  simp only [vimPolyStep_def, polyIntegral_add, polyIntegral_smul, Polynomial.coeff_add,
    Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one, smul_eq_mul]
  ring

/-- `bluesPolyStep` preserves affine combinations $(1 - c) P + c Q$ on $\mathbb{R}[X]$. -/
theorem bluesPolyStep_affine (P Q : Polynomial ℝ) (c : ℝ) :
    bluesPolyStep ((1 - c) • P + c • Q) = (1 - c) • bluesPolyStep P + c • bluesPolyStep Q := by
  ext i
  simp only [bluesPolyStep_def, polyIntegral_add, polyIntegral_smul, Polynomial.coeff_add,
    AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one, smul_eq_mul]
  ring

/-- Action of `vimOp a` on separable polynomial profiles $(y, s) \mapsto \mathrm{e}^{-y} P(s)$. -/
theorem vimOp_separable_poly (a : ℝ) (P : Polynomial ℝ) (x t : ℝ) :
    vimOp a (fun y s ↦ Real.exp (-y) * P.eval s) x t =
      Real.exp (-x) * (P.eval 0 - 1 + (vimPolyStep a P).eval t) := by
  rw [vimOp_separable a (contDiff_eval P) x t, intervalIntegral_eval_eq_polyIntegral,
    vimPolyStep_eval]
  ring

/-- Simplified action of `vimOp a` on separable polynomial profiles normalized by $P(0) = 1$. -/
theorem vimOp_separable_poly_of_eval_zero (a : ℝ) {P : Polynomial ℝ} (hP : P.eval 0 = 1)
    (x t : ℝ) :
    vimOp a (fun y s ↦ Real.exp (-y) * P.eval s) x t =
      Real.exp (-x) * (vimPolyStep a P).eval t := by
  rw [vimOp_separable_poly, hP, sub_self, zero_add]

/-- Action of `bluesOp a` on modulated polynomial profiles
$(y, s) \mapsto \mathrm{e}^{-a s - y} Q(s)$ for $t \ge 0$. -/
theorem bluesOp_separable_poly (a : ℝ) (Q : Polynomial ℝ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bluesOp a (fun y s ↦ Real.exp (-a * s - y) * Q.eval s) x t =
      Real.exp (-a * t - x) * (bluesPolyStep Q).eval t := by
  rw [bluesOp_separable a (contDiff_eval Q).continuous x ht,
    intervalIntegral_eval_eq_polyIntegral, bluesPolyStep_eval]

/-- For $t \ge 0$, `bluesOp a u x t` depends only on the values of $u(y, s)$ for
$s \in [0, t]$. -/
theorem bluesOp_congr_on_Icc (a : ℝ) {u v : ℝ → ℝ → ℝ} (x : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (huv : ∀ y, ∀ s ∈ Set.Icc (0 : ℝ) t, u y s = v y s) :
    bluesOp a u x t = bluesOp a v x t := by
  simp only [bluesOp_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  have hslice : (fun y ↦ u y s) = fun y ↦ v y s := funext fun y ↦ huv y s hs
  simp only [residualPDEOp_apply, hslice, huv x s hs]

/-! ### 2. Polynomial Temporal Sequences -/

/-- Temporal polynomial sequence for Picard VIM iteration. -/
@[expose] def vimPicardPoly (a : ℝ) (n : ℕ) : Polynomial ℝ := picardIter (vimPolyStep a) 1 n

/-- Temporal polynomial sequence for Mann VIM iteration. -/
@[expose] def vimMannPoly (a : ℝ) (α : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  mannIter α (vimPolyStep a) 1 n

/-- Intermediate temporal polynomial sequence for Ishikawa VIM iteration. -/
@[expose] def vimIshikawaMidPoly (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ishikawaMid α β (vimPolyStep a) 1 n

/-- Temporal polynomial sequence for Ishikawa VIM iteration. -/
@[expose] def vimIshikawaPoly (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ishikawaIter α β (vimPolyStep a) 1 n

/-- Intermediate temporal polynomial sequence for Hybrid Picard--Krasnoselskii VIM iteration. -/
@[expose] def vimHybridMidPoly (a lam : ℝ) (n : ℕ) : Polynomial ℝ :=
  hybridPicardKrasnoselskiiMid lam (vimPolyStep a) 1 n

/-- Temporal polynomial sequence for Hybrid Picard--Krasnoselskii VIM iteration. -/
@[expose] def vimHybridPoly (a lam : ℝ) (n : ℕ) : Polynomial ℝ :=
  hybridPicardKrasnoselskiiIter lam (vimPolyStep a) 1 n

/-- Temporal polynomial sequence for Picard BLUES iteration. -/
@[expose] def bluesPicardPoly (n : ℕ) : Polynomial ℝ := picardIter bluesPolyStep 1 n

/-- Temporal polynomial sequence for Mann BLUES iteration. -/
@[expose] def bluesMannPoly (α : ℕ → ℝ) (n : ℕ) : Polynomial ℝ := mannIter α bluesPolyStep 1 n

/-- Intermediate temporal polynomial sequence for Ishikawa BLUES iteration. -/
@[expose] def bluesIshikawaMidPoly (α β : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ishikawaMid α β bluesPolyStep 1 n

/-- Temporal polynomial sequence for Ishikawa BLUES iteration. -/
@[expose] def bluesIshikawaPoly (α β : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ishikawaIter α β bluesPolyStep 1 n

/-- Intermediate temporal polynomial sequence for Hybrid Picard--Krasnoselskii BLUES
iteration. -/
@[expose] def bluesHybridMidPoly (lam : ℝ) (n : ℕ) : Polynomial ℝ :=
  hybridPicardKrasnoselskiiMid lam bluesPolyStep 1 n

/-- Temporal polynomial sequence for Hybrid Picard--Krasnoselskii BLUES iteration. -/
@[expose] def bluesHybridPoly (lam : ℝ) (n : ℕ) : Polynomial ℝ :=
  hybridPicardKrasnoselskiiIter lam bluesPolyStep 1 n

/-- Defining equation for `vimPicardPoly`. -/
theorem vimPicardPoly_def (a : ℝ) : vimPicardPoly a = picardIter (vimPolyStep a) 1 := rfl
/-- Defining equation for `vimMannPoly`. -/
theorem vimMannPoly_def (a : ℝ) (α : ℕ → ℝ) :
    vimMannPoly a α = mannIter α (vimPolyStep a) 1 := rfl
/-- Defining equation for `vimIshikawaMidPoly`. -/
theorem vimIshikawaMidPoly_def (a : ℝ) (α β : ℕ → ℝ) :
    vimIshikawaMidPoly a α β = ishikawaMid α β (vimPolyStep a) 1 := rfl
/-- Defining equation for `vimIshikawaPoly`. -/
theorem vimIshikawaPoly_def (a : ℝ) (α β : ℕ → ℝ) :
    vimIshikawaPoly a α β = ishikawaIter α β (vimPolyStep a) 1 := rfl
/-- Defining equation for `vimHybridMidPoly`. -/
theorem vimHybridMidPoly_def (a lam : ℝ) :
    vimHybridMidPoly a lam = hybridPicardKrasnoselskiiMid lam (vimPolyStep a) 1 := rfl
/-- Defining equation for `vimHybridPoly`. -/
theorem vimHybridPoly_def (a lam : ℝ) :
    vimHybridPoly a lam = hybridPicardKrasnoselskiiIter lam (vimPolyStep a) 1 := rfl
/-- Defining equation for `bluesPicardPoly`. -/
theorem bluesPicardPoly_def : bluesPicardPoly = picardIter bluesPolyStep 1 := rfl
/-- Defining equation for `bluesMannPoly`. -/
theorem bluesMannPoly_def (α : ℕ → ℝ) : bluesMannPoly α = mannIter α bluesPolyStep 1 := rfl
/-- Defining equation for `bluesIshikawaMidPoly`. -/
theorem bluesIshikawaMidPoly_def (α β : ℕ → ℝ) :
    bluesIshikawaMidPoly α β = ishikawaMid α β bluesPolyStep 1 := rfl
/-- Defining equation for `bluesIshikawaPoly`. -/
theorem bluesIshikawaPoly_def (α β : ℕ → ℝ) :
    bluesIshikawaPoly α β = ishikawaIter α β bluesPolyStep 1 := rfl
/-- Defining equation for `bluesHybridMidPoly`. -/
theorem bluesHybridMidPoly_def (lam : ℝ) :
    bluesHybridMidPoly lam = hybridPicardKrasnoselskiiMid lam bluesPolyStep 1 := rfl
/-- Defining equation for `bluesHybridPoly`. -/
theorem bluesHybridPoly_def (lam : ℝ) :
    bluesHybridPoly lam = hybridPicardKrasnoselskiiIter lam bluesPolyStep 1 := rfl

private lemma eval_zero_krasnoselskiiAvg {F : Polynomial ℝ → Polynomial ℝ}
    {P : Polynomial ℝ} (hP : P.eval 0 = 1) (hFP : (F P).eval 0 = 1) (c : ℝ) :
    (krasnoselskiiAvg c F P).eval 0 = 1 := by
  rw [krasnoselskiiAvg_apply, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_smul,
    smul_eq_mul, smul_eq_mul, hP, hFP]
  ring

private lemma eval_zero_schemes {F : Polynomial ℝ → Polynomial ℝ}
    (hF : ∀ P, (F P).eval 0 = 1) (α β : ℕ → ℝ) (lam : ℝ) (n : ℕ) :
    (picardIter F 1 n).eval 0 = 1 ∧ (mannIter α F 1 n).eval 0 = 1 ∧
      (ishikawaIter α β F 1 n).eval 0 = 1 ∧ (ishikawaMid α β F 1 n).eval 0 = 1 ∧
      (hybridPicardKrasnoselskiiIter lam F 1 n).eval 0 = 1 ∧
      (hybridPicardKrasnoselskiiMid lam F 1 n).eval 0 = 1 := by
  induction n with
  | zero =>
    refine ⟨by simp, by simp, by simp, ?_, by simp, ?_⟩
    · rw [ishikawaMid_eq_krasnoselskiiAvg, ishikawaIter_zero]
      exact eval_zero_krasnoselskiiAvg Polynomial.eval_one (hF 1) (β 0)
    · rw [hybridPicardKrasnoselskiiMid_eq_krasnoselskiiAvg, hybridPicardKrasnoselskiiIter_zero]
      exact eval_zero_krasnoselskiiAvg Polynomial.eval_one (hF 1) lam
  | succ k ih =>
    rcases ih with ⟨_, hm, hi, _, hh, _⟩
    have hm' : (mannIter α F 1 (k + 1)).eval 0 = 1 := by
      rw [mannIter_succ_eq_krasnoselskiiAvg]
      exact eval_zero_krasnoselskiiAvg hm (hF _) (α k)
    have hi' : (ishikawaIter α β F 1 (k + 1)).eval 0 = 1 := by
      rw [ishikawaIter_succ, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_smul,
        smul_eq_mul, smul_eq_mul, hi, hF]
      ring
    have hh' : (hybridPicardKrasnoselskiiIter lam F 1 (k + 1)).eval 0 = 1 := by
      rw [hybridPicardKrasnoselskiiIter_succ, hF]
    refine ⟨by rw [picardIter_succ, hF], hm', hi', ?_, hh', ?_⟩
    · rw [ishikawaMid_eq_krasnoselskiiAvg]
      exact eval_zero_krasnoselskiiAvg hi' (hF _) (β (k + 1))
    · rw [hybridPicardKrasnoselskiiMid_eq_krasnoselskiiAvg]
      exact eval_zero_krasnoselskiiAvg hh' (hF _) lam

/-- `vimPicardPoly a n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem vimPicardPoly_eval_zero (a : ℝ) (n : ℕ) : (vimPicardPoly a n).eval 0 = 1 :=
  (eval_zero_schemes (vimPolyStep_eval_zero a) (fun _ ↦ 0) (fun _ ↦ 0) 0 n).1
/-- `vimMannPoly a α n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem vimMannPoly_eval_zero (a : ℝ) (α : ℕ → ℝ) (n : ℕ) : (vimMannPoly a α n).eval 0 = 1 :=
  (eval_zero_schemes (vimPolyStep_eval_zero a) α (fun _ ↦ 0) 0 n).2.1
/-- `vimIshikawaPoly a α β n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem vimIshikawaPoly_eval_zero (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) :
    (vimIshikawaPoly a α β n).eval 0 = 1 :=
  (eval_zero_schemes (vimPolyStep_eval_zero a) α β 0 n).2.2.1
/-- `vimIshikawaMidPoly a α β n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem vimIshikawaMidPoly_eval_zero (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) :
    (vimIshikawaMidPoly a α β n).eval 0 = 1 :=
  (eval_zero_schemes (vimPolyStep_eval_zero a) α β 0 n).2.2.2.1
/-- `vimHybridPoly a lam n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem vimHybridPoly_eval_zero (a lam : ℝ) (n : ℕ) : (vimHybridPoly a lam n).eval 0 = 1 :=
  (eval_zero_schemes (vimPolyStep_eval_zero a) (fun _ ↦ 0) (fun _ ↦ 0) lam n).2.2.2.2.1
/-- `vimHybridMidPoly a lam n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem vimHybridMidPoly_eval_zero (a lam : ℝ) (n : ℕ) : (vimHybridMidPoly a lam n).eval 0 = 1 :=
  (eval_zero_schemes (vimPolyStep_eval_zero a) (fun _ ↦ 0) (fun _ ↦ 0) lam n).2.2.2.2.2
/-- `bluesPicardPoly n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem bluesPicardPoly_eval_zero (n : ℕ) : (bluesPicardPoly n).eval 0 = 1 :=
  (eval_zero_schemes bluesPolyStep_eval_zero (fun _ ↦ 0) (fun _ ↦ 0) 0 n).1
/-- `bluesMannPoly α n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem bluesMannPoly_eval_zero (α : ℕ → ℝ) (n : ℕ) : (bluesMannPoly α n).eval 0 = 1 :=
  (eval_zero_schemes bluesPolyStep_eval_zero α (fun _ ↦ 0) 0 n).2.1
/-- `bluesIshikawaPoly α β n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem bluesIshikawaPoly_eval_zero (α β : ℕ → ℝ) (n : ℕ) :
    (bluesIshikawaPoly α β n).eval 0 = 1 :=
  (eval_zero_schemes bluesPolyStep_eval_zero α β 0 n).2.2.1
/-- `bluesIshikawaMidPoly α β n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem bluesIshikawaMidPoly_eval_zero (α β : ℕ → ℝ) (n : ℕ) :
    (bluesIshikawaMidPoly α β n).eval 0 = 1 :=
  (eval_zero_schemes bluesPolyStep_eval_zero α β 0 n).2.2.2.1
/-- `bluesHybridPoly lam n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem bluesHybridPoly_eval_zero (lam : ℝ) (n : ℕ) : (bluesHybridPoly lam n).eval 0 = 1 :=
  (eval_zero_schemes bluesPolyStep_eval_zero (fun _ ↦ 0) (fun _ ↦ 0) lam n).2.2.2.2.1
/-- `bluesHybridMidPoly lam n` evaluates to $1$ at $t = 0$. -/
@[simp, grind =]
theorem bluesHybridMidPoly_eval_zero (lam : ℝ) (n : ℕ) : (bluesHybridMidPoly lam n).eval 0 = 1 :=
  (eval_zero_schemes bluesPolyStep_eval_zero (fun _ ↦ 0) (fun _ ↦ 0) lam n).2.2.2.2.2

/-- Base polynomial for `vimPicardPoly`. -/
@[simp, grind =]
theorem vimPicardPoly_zero (a : ℝ) : vimPicardPoly a 0 = 1 := picardIter_zero _ _
/-- Base polynomial for `vimMannPoly`. -/
@[simp, grind =]
theorem vimMannPoly_zero (a : ℝ) (α : ℕ → ℝ) : vimMannPoly a α 0 = 1 := mannIter_zero _ _ _
/-- Base polynomial for `vimIshikawaPoly`. -/
@[simp, grind =]
theorem vimIshikawaPoly_zero (a : ℝ) (α β : ℕ → ℝ) : vimIshikawaPoly a α β 0 = 1 :=
  ishikawaIter_zero _ _ _ _
/-- Base polynomial for `vimHybridPoly`. -/
@[simp, grind =]
theorem vimHybridPoly_zero (a lam : ℝ) : vimHybridPoly a lam 0 = 1 :=
  hybridPicardKrasnoselskiiIter_zero _ _ _
/-- Base polynomial for `bluesPicardPoly`. -/
@[simp, grind =]
theorem bluesPicardPoly_zero : bluesPicardPoly 0 = 1 := picardIter_zero _ _
/-- Base polynomial for `bluesMannPoly`. -/
@[simp, grind =]
theorem bluesMannPoly_zero (α : ℕ → ℝ) : bluesMannPoly α 0 = 1 := mannIter_zero _ _ _
/-- Base polynomial for `bluesIshikawaPoly`. -/
@[simp, grind =]
theorem bluesIshikawaPoly_zero (α β : ℕ → ℝ) : bluesIshikawaPoly α β 0 = 1 :=
  ishikawaIter_zero _ _ _ _
/-- Base polynomial for `bluesHybridPoly`. -/
@[simp, grind =]
theorem bluesHybridPoly_zero (lam : ℝ) : bluesHybridPoly lam 0 = 1 :=
  hybridPicardKrasnoselskiiIter_zero _ _ _

/-- One-step recurrence for `vimMannPoly`. -/
theorem vimMannPoly_succ (a : ℝ) (α : ℕ → ℝ) (n : ℕ) :
    vimMannPoly a α (n + 1) =
      (1 - α n) • vimMannPoly a α n + α n • vimPolyStep a (vimMannPoly a α n) :=
  mannIter_succ α (vimPolyStep a) 1 n

/-- One-step recurrence for `bluesMannPoly`. -/
theorem bluesMannPoly_succ (α : ℕ → ℝ) (n : ℕ) :
    bluesMannPoly α (n + 1) =
      (1 - α n) • bluesMannPoly α n + α n • bluesPolyStep (bluesMannPoly α n) :=
  mannIter_succ α bluesPolyStep 1 n

/-- Two-step affine recurrence for `vimIshikawaPoly`. -/
theorem vimIshikawaPoly_succ (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) :
    vimIshikawaPoly a α β (n + 1) =
      vimIshikawaPoly a α β n +
        α n • (vimPolyStep a (vimIshikawaPoly a α β n) - vimIshikawaPoly a α β n) +
        (α n * β n) •
          (vimPolyStep a (vimPolyStep a (vimIshikawaPoly a α β n)) -
            vimPolyStep a (vimIshikawaPoly a α β n)) :=
  ishikawaIter_succ_affine (vimPolyStep_affine a) α β 1 n

/-- Two-step affine recurrence for `vimHybridPoly`. -/
theorem vimHybridPoly_succ (a lam : ℝ) (n : ℕ) :
    vimHybridPoly a lam (n + 1) =
      (1 - lam) • vimPolyStep a (vimHybridPoly a lam n) +
        lam • vimPolyStep a (vimPolyStep a (vimHybridPoly a lam n)) :=
  hybridPicardKrasnoselskiiIter_succ_affine (vimPolyStep_affine a) lam 1 n

/-- Two-step affine recurrence for `bluesIshikawaPoly`. -/
theorem bluesIshikawaPoly_succ (α β : ℕ → ℝ) (n : ℕ) :
    bluesIshikawaPoly α β (n + 1) =
      bluesIshikawaPoly α β n +
        α n • (bluesPolyStep (bluesIshikawaPoly α β n) - bluesIshikawaPoly α β n) +
        (α n * β n) •
          (bluesPolyStep (bluesPolyStep (bluesIshikawaPoly α β n)) -
            bluesPolyStep (bluesIshikawaPoly α β n)) :=
  ishikawaIter_succ_affine bluesPolyStep_affine α β 1 n

/-- Two-step affine recurrence for `bluesHybridPoly`. -/
theorem bluesHybridPoly_succ (lam : ℝ) (n : ℕ) :
    bluesHybridPoly lam (n + 1) =
      (1 - lam) • bluesPolyStep (bluesHybridPoly lam n) +
        lam • bluesPolyStep (bluesPolyStep (bluesHybridPoly lam n)) :=
  hybridPicardKrasnoselskiiIter_succ_affine bluesPolyStep_affine lam 1 n

/-- Closed-form polynomial sum for `vimPicardPoly a n`. -/
theorem vimPicardPoly_eq_sum (a : ℝ) (n : ℕ) :
    vimPicardPoly a n =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C ((-(a - 1)) ^ i / (i.factorial : ℝ)) * Polynomial.X ^ i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [vimPicardPoly_def, picardIter_succ, ← vimPicardPoly_def, ih, vimPolyStep_def,
      polyIntegral_sum]
    simp_rw [polyIntegral_C_mul_X_pow]
    have hterm :
        (a - 1) •
            ∑ i ∈ Finset.range (k + 1),
              Polynomial.C ((-(a - 1)) ^ i / (i.factorial : ℝ) / ((i : ℝ) + 1)) *
                Polynomial.X ^ (i + 1) =
          -∑ i ∈ Finset.range (k + 1),
            Polynomial.C ((-(a - 1)) ^ (i + 1) / (((i + 1).factorial : ℕ) : ℝ)) *
              Polynomial.X ^ (i + 1) := by
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, ← neg_mul, ← Polynomial.C_neg]
      congr 2
      have hcast : ((i : ℝ) + 1) * (i.factorial : ℝ) = (((i + 1).factorial : ℕ) : ℝ) := by
        push_cast [Nat.factorial_succ]; ring
      rw [pow_succ']; field_simp; rw [← hcast]; ring
    rw [hterm, sub_neg_eq_add, Finset.sum_range_succ'
      (fun i ↦ Polynomial.C ((-(a - 1)) ^ i / (i.factorial : ℝ)) * Polynomial.X ^ i) (k + 1)]
    simp [add_comm]

/-- Pointwise evaluation formula for `vimPicardPoly a n`. -/
theorem vimPicardPoly_eval (a : ℝ) (n : ℕ) (t : ℝ) :
    (vimPicardPoly a n).eval t =
      ∑ i ∈ Finset.range (n + 1), (-(a - 1) * t) ^ i / (i.factorial : ℝ) := by
  rw [vimPicardPoly_eq_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
  ring

/-- Closed-form polynomial sum for `bluesPicardPoly n`. -/
theorem bluesPicardPoly_eq_sum (n : ℕ) :
    bluesPicardPoly n =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (1 / (i.factorial : ℝ)) * Polynomial.X ^ i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [bluesPicardPoly_def, picardIter_succ, ← bluesPicardPoly_def, ih, bluesPolyStep_def,
      polyIntegral_sum]
    simp_rw [polyIntegral_C_mul_X_pow]
    have hterm :
        ∑ i ∈ Finset.range (k + 1),
            Polynomial.C (1 / (i.factorial : ℝ) / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1) =
          ∑ i ∈ Finset.range (k + 1),
            Polynomial.C (1 / (((i + 1).factorial : ℕ) : ℝ)) * Polynomial.X ^ (i + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      have hcast : ((i : ℝ) + 1) * (i.factorial : ℝ) = (((i + 1).factorial : ℕ) : ℝ) := by
        push_cast [Nat.factorial_succ]; ring
      rw [div_div, mul_comm (i.factorial : ℝ), hcast]
    rw [hterm, Finset.sum_range_succ'
      (fun i ↦ Polynomial.C (1 / (i.factorial : ℝ)) * Polynomial.X ^ i) (k + 1)]
    simp [add_comm]

/-- Pointwise evaluation formula for `bluesPicardPoly n`. -/
theorem bluesPicardPoly_eval (n : ℕ) (t : ℝ) :
    (bluesPicardPoly n).eval t = ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ) := by
  rw [bluesPicardPoly_eq_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

end Papers.arxiv_2207_08632
