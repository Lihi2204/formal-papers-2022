module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Al-Zoubi, Alev Kelleci, Tareq
   Hamadneh, "Surfaces of coordinate finite type in the Lorentz-Minkowski 3-space",
   arXiv:2208.12578 (v1), https://arxiv.org/abs/2208.12578. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12578.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Type II Surfaces of Revolution: Fundamental Forms and `Δ^{III} x`

First, second, and third fundamental forms, Gaussian and mean curvatures, non-parabolicity
conditions, and coordinate Laplacians `Δ^{III} x` for Type II surfaces of revolution
`(ℝ³, dx² + dy² - dz²)` (`lorentzPPMSign`) on both the spacelike branch `f'² - g'² = 1` and the
timelike branch `f'² - g'² = -1` in `arXiv:2208.12578v1` (Section 3, Type II).

## Main declarations

- `typeIIParam_firstFundForm`, `typeIINormal_signedInner_self`,
  `typeIINormal_isUnitNormalAt_iff`, `typeIIParam_secondFundForm`
- `typeIIPlus_firstFundForm`, `typeIIPlus_isUnitNormalAt`, `typeIIPlus_nonparabolic_ne_zero`,
  `typeIIPlus_curvatures`, `typeIIPlus_angle_ne_zero`, `typeIIPlus_thirdFundForm`,
  `typeIIPlusR`, `typeIIPlusR_def`, `typeIIPlusR_hasDerivAt`, `typeIIPlus_thirdFundLaplacianVec`
- `typeIIMinus_firstFundForm`, `typeIIMinus_isUnitNormalAt`, `typeIIMinus_nonparabolic_ne_zero`,
  `typeIIMinus_curvatures`, `typeIIMinus_angle_ne_zero`, `typeIIMinus_thirdFundForm`,
  `typeIIMinusR`, `typeIIMinusR_def`, `typeIIMinusR_hasDerivAt`,
  `typeIIMinus_thirdFundLaplacianVec`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 479--536):
  - Eqs. (3.58)--(3.69) (`f'² - g'² = 1` branch): `typeIIPlus_*`
  - Analogous `f'² - g'² = -1` branch: `typeIIMinus_*`
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

/-! ### 1. Calculus Helpers -/

private lemma fin2_update_zero (s θ t : ℝ) :
    Function.update (![s, θ] : Fin 2 → ℝ) 0 t = ![t, θ] := by
  ext i; fin_cases i <;> simp

private lemma fin2_update_one (s θ u : ℝ) :
    Function.update (![s, θ] : Fin 2 → ℝ) 1 u = ![s, u] := by
  ext i; fin_cases i <;> simp

private lemma fin2_eta (y : Fin 2 → ℝ) : ![y 0, y 1] = y := by
  ext i; fin_cases i <;> rfl

private lemma contDiffOn_diffAt {n : WithTop ℕ∞} {a b s : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ n h (Set.Ioo a b)) (hn : n ≠ 0) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ h s :=
  (hh.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt hn

private lemma contDiffOn_deriv_diffAt {a b s : ℝ} {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ (deriv h) s :=
  contDiffOn_diffAt (hh.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)) (by norm_num) hs

private lemma cosh_comp_hasDerivAt {a b t : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b)) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun x ↦ Real.cosh (φ x)) (Real.sinh (φ t) * deriv φ t) t :=
  (Real.hasDerivAt_cosh (φ t)).comp t (contDiffOn_diffAt hφ (by norm_num) ht).hasDerivAt

private lemma sinh_comp_hasDerivAt {a b t : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b)) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun x ↦ Real.sinh (φ x)) (Real.cosh (φ t) * deriv φ t) t :=
  (Real.hasDerivAt_sinh (φ t)).comp t (contDiffOn_diffAt hφ (by norm_num) ht).hasDerivAt

/-! ### 2. General First and Second Fundamental Forms of `typeIIParam` -/

private lemma typeIIParam_coordPartial_zero {f g : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) (θ : ℝ) :
    coordPartial 0 (typeIIParam f g) ![s, θ] =
      ![deriv f s * Real.cos θ, deriv f s * Real.sin θ, deriv g s] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  match a with
  | 0 => simpa [fin2_update_zero, typeIIParam_zero] using hf.hasDerivAt.mul_const (Real.cos θ)
  | 1 => simpa [fin2_update_zero, typeIIParam_one] using hf.hasDerivAt.mul_const (Real.sin θ)
  | 2 => simpa [fin2_update_zero, typeIIParam_two] using hg.hasDerivAt

private lemma typeIIParam_coordPartial_one (f g : ℝ → ℝ) (s θ : ℝ) :
    coordPartial 1 (typeIIParam f g) ![s, θ] = ![-f s * Real.sin θ, f s * Real.cos θ, 0] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  match a with
  | 0 =>
    simpa [fin2_update_one, typeIIParam_zero, mul_neg, neg_mul] using
      (Real.hasDerivAt_cos θ).const_mul (f s)
  | 1 => simpa [fin2_update_one, typeIIParam_one] using (Real.hasDerivAt_sin θ).const_mul (f s)
  | 2 => simpa [fin2_update_one, typeIIParam_two] using hasDerivAt_const θ (g s)

/-- First fundamental form of `typeIIParam f g`: `I = diag(f'² - g'², f²)`. -/
theorem typeIIParam_firstFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    firstFundForm lorentzPPMSign (typeIIParam f g) ![s, θ] =
      Matrix.diagonal ![deriv f s ^ 2 - deriv g s ^ 2, f s ^ 2] := by
  have h0 := typeIIParam_coordPartial_zero
    (contDiffOn_diffAt hf (by norm_num) hs) (contDiffOn_diffAt hg (by norm_num) hs) θ
  have h1 := typeIIParam_coordPartial_one f g s θ
  ext i j; rw [firstFundForm_apply, signedInner_lorentzPPMSign]
  fin_cases i <;> fin_cases j <;>
    simp only [h0, h1, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · calc deriv f s * Real.cos θ * (deriv f s * Real.cos θ) +
          deriv f s * Real.sin θ * (deriv f s * Real.sin θ) - deriv g s * deriv g s
        = deriv f s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - deriv g s ^ 2 := by ring
      _ = deriv f s ^ 2 - deriv g s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  · ring
  · ring
  · calc -f s * Real.sin θ * (-f s * Real.sin θ) + f s * Real.cos θ * (f s * Real.cos θ) - 0 * 0
        = f s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = f s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Squared causal norm `⟨n, n⟩ = -(f'² - g'²)` of `typeIINormal f g`. -/
theorem typeIINormal_signedInner_self (f g : ℝ → ℝ) (s θ : ℝ) :
    signedInner lorentzPPMSign (typeIINormal f g ![s, θ]) (typeIINormal f g ![s, θ]) =
      -(deriv f s ^ 2 - deriv g s ^ 2) := by
  rw [signedInner_lorentzPPMSign]
  simp only [typeIINormal_zero, typeIINormal_one, typeIINormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc -deriv g s * Real.cos θ * (-deriv g s * Real.cos θ) +
        -deriv g s * Real.sin θ * (-deriv g s * Real.sin θ) - -deriv f s * -deriv f s
      = deriv g s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - deriv f s ^ 2 := by ring
    _ = -(deriv f s ^ 2 - deriv g s ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]; ring

/-- `typeIINormal f g` is a unit normal to `typeIIParam f g` iff `(f'² - g'²)² = 1`. -/
theorem typeIINormal_isUnitNormalAt_iff {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    IsUnitNormalAt lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] ↔
      (deriv f s ^ 2 - deriv g s ^ 2) ^ 2 = 1 := by
  rw [isUnitNormalAt_iff, typeIINormal_signedInner_self, neg_sq]
  refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, fun i ↦ ?_⟩⟩
  have h0 := typeIIParam_coordPartial_zero
    (contDiffOn_diffAt hf (by norm_num) hs) (contDiffOn_diffAt hg (by norm_num) hs) θ
  have h1' := typeIIParam_coordPartial_one f g s θ
  rw [signedInner_lorentzPPMSign]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, h0, typeIINormal_zero, typeIINormal_one,
      typeIINormal_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    calc deriv f s * Real.cos θ * (-deriv g s * Real.cos θ) +
          deriv f s * Real.sin θ * (-deriv g s * Real.sin θ) - deriv g s * -deriv f s
        = deriv f s * deriv g s * (1 - (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
      _ = 0 := by rw [Real.cos_sq_add_sin_sq, sub_self, mul_zero]
  · simp only [Fin.mk_one, Fin.isValue, h1', typeIINormal_zero, typeIINormal_one,
      typeIINormal_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

/-- Second fundamental form of `typeIIParam f g` relative to `typeIINormal f g`:
`II = diag(f' g'' - g' f'', f g')`. -/
theorem typeIIParam_secondFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    secondFundForm lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      Matrix.diagonal
        ![deriv f s * deriv (deriv g) s - deriv g s * deriv (deriv f) s, f s * deriv g s] := by
  have hf0 := contDiffOn_diffAt hf (by norm_num) hs
  have hg0 := contDiffOn_diffAt hg (by norm_num) hs
  have hf1 := contDiffOn_deriv_diffAt (hf.of_le (by norm_num)) hs
  have hg1 := contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs
  have h00 : secondPartial 0 0 (typeIIParam f g) ![s, θ] =
      ![deriv (deriv f) s * Real.cos θ, deriv (deriv f) s * Real.sin θ, deriv (deriv g) s] := by
    have hev : (fun t ↦ coordPartial 0 (typeIIParam f g) (Function.update ![s, θ] 0 t)) =ᶠ[nhds s]
        fun t ↦ ![deriv f t * Real.cos θ, deriv f t * Real.sin θ, deriv g t] := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [fin2_update_zero]
      exact typeIIParam_coordPartial_zero
        (contDiffOn_diffAt hf (by norm_num) ht) (contDiffOn_diffAt hg (by norm_num) ht) θ
    refine HasDerivAt.secondPartial_eq ((hasDerivAt_pi.mpr fun k ↦ ?_).congr_of_eventuallyEq hev)
    match k with
    | 0 => simpa using hf1.hasDerivAt.mul_const (Real.cos θ)
    | 1 => simpa using hf1.hasDerivAt.mul_const (Real.sin θ)
    | 2 => simpa using hg1.hasDerivAt
  have h01 : secondPartial 0 1 (typeIIParam f g) ![s, θ] =
      ![-deriv f s * Real.sin θ, deriv f s * Real.cos θ, 0] := by
    have heq : (fun t ↦ coordPartial 1 (typeIIParam f g) (Function.update ![s, θ] 0 t)) =
        fun t ↦ ![-f t * Real.sin θ, f t * Real.cos θ, 0] := by
      ext t k; rw [fin2_update_zero, typeIIParam_coordPartial_one]
    refine HasDerivAt.secondPartial_eq ?_; rw [heq]; refine hasDerivAt_pi.mpr fun k ↦ ?_
    match k with
    | 0 => simpa [mul_neg, neg_mul] using hf0.hasDerivAt.neg.mul_const (Real.sin θ)
    | 1 => simpa using hf0.hasDerivAt.mul_const (Real.cos θ)
    | 2 => simpa using hasDerivAt_const s (0 : ℝ)
  have h10 : secondPartial 1 0 (typeIIParam f g) ![s, θ] =
      ![-deriv f s * Real.sin θ, deriv f s * Real.cos θ, 0] := by
    have heq : (fun u ↦ coordPartial 0 (typeIIParam f g) (Function.update ![s, θ] 1 u)) =
        fun u ↦ ![deriv f s * Real.cos u, deriv f s * Real.sin u, deriv g s] := by
      ext u k; rw [fin2_update_one, typeIIParam_coordPartial_zero hf0 hg0]
    refine HasDerivAt.secondPartial_eq ?_; rw [heq]; refine hasDerivAt_pi.mpr fun k ↦ ?_
    match k with
    | 0 => simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul (deriv f s)
    | 1 => simpa using (Real.hasDerivAt_sin θ).const_mul (deriv f s)
    | 2 => simpa using hasDerivAt_const θ (deriv g s)
  have h11 : secondPartial 1 1 (typeIIParam f g) ![s, θ] =
      ![-f s * Real.cos θ, -f s * Real.sin θ, 0] := by
    have heq : (fun u ↦ coordPartial 1 (typeIIParam f g) (Function.update ![s, θ] 1 u)) =
        fun u ↦ ![-f s * Real.sin u, f s * Real.cos u, 0] := by
      ext u k; rw [fin2_update_one, typeIIParam_coordPartial_one]
    refine HasDerivAt.secondPartial_eq ?_; rw [heq]; refine hasDerivAt_pi.mpr fun k ↦ ?_
    match k with
    | 0 => simpa [mul_neg, neg_mul] using (Real.hasDerivAt_sin θ).const_mul (-f s)
    | 1 => simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul (f s)
    | 2 => simpa using hasDerivAt_const θ (0 : ℝ)
  ext i j; rw [secondFundForm_apply, signedInner_lorentzPPMSign]
  fin_cases i <;> fin_cases j <;>
    simp only [h00, h01, h10, h11, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      typeIINormal_zero, typeIINormal_one, typeIINormal_two, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · calc deriv (deriv f) s * Real.cos θ * (-deriv g s * Real.cos θ) +
          deriv (deriv f) s * Real.sin θ * (-deriv g s * Real.sin θ) -
          deriv (deriv g) s * -deriv f s
        = deriv f s * deriv (deriv g) s -
          deriv g s * deriv (deriv f) s * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = deriv f s * deriv (deriv g) s - deriv g s * deriv (deriv f) s := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
  · ring
  · ring
  · calc -f s * Real.cos θ * (-deriv g s * Real.cos θ) +
          -f s * Real.sin θ * (-deriv g s * Real.sin θ) - 0 * -deriv f s
        = f s * deriv g s * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = f s * deriv g s := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-! ### 3. Unified Hyperbolic-Angle Helpers for `f'² - g'² = σ` (`σ ∈ {±1}`) -/

private lemma typeII_hyp_curvatures {a b : ℝ} (σ : ℝ) {f g φ u v : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hσ2 : σ ^ 2 = 1) (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = u t)
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = v t)
    (hu_d : ∀ {t}, t ∈ Set.Ioo a b → HasDerivAt u (v t * deriv φ t) t)
    (hv_d : ∀ {t}, t ∈ Set.Ioo a b → HasDerivAt v (u t * deriv φ t) t)
    (huv : ∀ t ∈ Set.Ioo a b, u t ^ 2 - v t ^ 2 = σ)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hf0 : f s ≠ 0) (θ : ℝ) :
    secondFundForm lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      Matrix.diagonal ![σ * deriv φ s, f s * v s] ∧
    gaussCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      -σ * (deriv φ s * v s) / f s ∧
    meanCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      -σ * (deriv φ s + v s / f s) / 2 := by
  have hσ : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ2; norm_num at hσ2
  have hunit : ∀ t ∈ Set.Ioo a b, deriv f t ^ 2 - deriv g t ^ 2 = σ := fun t ht ↦ by
    rw [hf' t ht, hg' t ht]; exact huv t ht
  have hf'' : deriv (deriv f) s = v s * deriv φ s :=
    ((hu_d hs).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hf')).deriv
  have hg'' : deriv (deriv g) s = u s * deriv φ s :=
    ((hv_d hs).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hg')).deriv
  have hI : firstFundForm lorentzPPMSign (typeIIParam f g) ![s, θ] =
      Matrix.diagonal ![σ, f s ^ 2] := by
    rw [typeIIParam_firstFundForm hf hg hs θ, hunit s hs]
  have hII : secondFundForm lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      Matrix.diagonal ![σ * deriv φ s, f s * v s] := by
    rw [typeIIParam_secondFundForm hf hg hs θ, hf' s hs, hg' s hs, hf'', hg'']
    congr 1; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc u s * (u s * deriv φ s) - v s * (v s * deriv φ s)
          = (u s ^ 2 - v s ^ 2) * deriv φ s := by ring
        _ = σ * deriv φ s := by rw [huv s hs]
    · rfl
  have hnn : signedInner lorentzPPMSign (typeIINormal f g ![s, θ]) (typeIINormal f g ![s, θ]) =
      -σ := by rw [typeIINormal_signedInner_self, hunit s hs]
  have hdetI : (firstFundForm lorentzPPMSign (typeIIParam f g) ![s, θ]).det = σ * f s ^ 2 := by
    rw [hI, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hK : gaussCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      -σ * (deriv φ s * v s) / f s := by
    rw [gaussCurv_def, hnn, hII, hdetI, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hf0, hσ]
  have hS : shapeOp lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      Matrix.diagonal ![deriv φ s, v s / f s] := by
    refine shapeOp_eq_of_mul (by rw [hdetI]; exact mul_ne_zero hσ (pow_ne_zero 2 hf0)) ?_
    rw [hI, hII, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp; field_simp [hf0]
  have hH : meanCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      -σ * (deriv φ s + v s / f s) / 2 := by
    rw [meanCurv_def, hnn, hS, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  exact ⟨hII, hK, hH⟩

private lemma typeII_hyp_thirdFundForm {a b : ℝ} (σ : ℝ) {f g φ u v : ℝ → ℝ}
    (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = u t) (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = v t)
    (hu_d : ∀ {t}, t ∈ Set.Ioo a b → HasDerivAt u (v t * deriv φ t) t)
    (hv_d : ∀ {t}, t ∈ Set.Ioo a b → HasDerivAt v (u t * deriv φ t) t)
    (huv : ∀ t ∈ Set.Ioo a b, u t ^ 2 - v t ^ 2 = σ) {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    thirdFundForm lorentzPPMSign (typeIINormal f g) ![s, θ] =
      Matrix.diagonal ![σ * deriv φ s ^ 2, v s ^ 2] := by
  have hn0 : coordPartial 0 (typeIINormal f g) ![s, θ] =
      ![-u s * deriv φ s * Real.cos θ, -u s * deriv φ s * Real.sin θ, -v s * deriv φ s] := by
    have hev : (fun t ↦ typeIINormal f g (Function.update ![s, θ] 0 t)) =ᶠ[nhds s]
        fun t ↦ ![-v t * Real.cos θ, -v t * Real.sin θ, -u t] := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [fin2_update_zero, typeIINormal_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hf' t ht, hg' t ht]
    refine HasDerivAt.coordPartial_eq ((hasDerivAt_pi.mpr fun k ↦ ?_).congr_of_eventuallyEq hev)
    match k with
    | 0 => simpa [mul_assoc, neg_mul] using (hv_d hs).neg.mul_const (Real.cos θ)
    | 1 => simpa [mul_assoc, neg_mul] using (hv_d hs).neg.mul_const (Real.sin θ)
    | 2 => simpa [neg_mul] using (hu_d hs).fun_neg
  have hn1 : coordPartial 1 (typeIINormal f g) ![s, θ] =
      ![v s * Real.sin θ, -v s * Real.cos θ, 0] := by
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun k ↦ ?_)
    match k with
    | 0 =>
      simpa [fin2_update_one, typeIINormal_zero, hg' s hs] using
        (Real.hasDerivAt_cos θ).const_mul (-v s)
    | 1 =>
      simpa [fin2_update_one, typeIINormal_one, hg' s hs, mul_neg, neg_mul] using
        (Real.hasDerivAt_sin θ).const_mul (-v s)
    | 2 => simpa [fin2_update_one, typeIINormal_two] using hasDerivAt_const θ (-deriv f s)
  ext i j; rw [thirdFundForm_apply, signedInner_lorentzPPMSign]
  fin_cases i <;> fin_cases j <;>
    simp only [hn0, hn1, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · calc (-u s * deriv φ s * Real.cos θ) * (-u s * deriv φ s * Real.cos θ) +
          (-u s * deriv φ s * Real.sin θ) * (-u s * deriv φ s * Real.sin θ) -
          (-v s * deriv φ s) * (-v s * deriv φ s)
        = (u s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - v s ^ 2) * deriv φ s ^ 2 := by ring
      _ = σ * deriv φ s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one, huv s hs]
  · ring
  · ring
  · calc v s * Real.sin θ * (v s * Real.sin θ) + -v s * Real.cos θ * (-v s * Real.cos θ) - 0 * 0
        = v s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = v s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma typeII_hypR_hasDerivAt {a b s : ℝ} {f φ u v r : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = u t) (hv_d : HasDerivAt v (u s * deriv φ s) s)
    (hr_eq : ∀ t, r t = 1 / deriv φ t + f t / v t)
    (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (hv0 : v s ≠ 0) :
    HasDerivAt r
      (-deriv (deriv φ) s / deriv φ s ^ 2 + u s / v s -
        f s * deriv φ s * u s / v s ^ 2) s := by
  have hf_at : HasDerivAt f (u s) s := by
    rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
  have hd1 : HasDerivAt (fun t ↦ 1 / deriv φ t) (-deriv (deriv φ) s / deriv φ s ^ 2) s := by
    convert (hasDerivAt_const s (1 : ℝ)).div (contDiffOn_deriv_diffAt hφ hs).hasDerivAt
      hφ'0 using 1; ring
  have hd2 : HasDerivAt (fun t ↦ f t / v t)
      ((u s * v s - f s * (u s * deriv φ s)) / v s ^ 2) s := hf_at.div hv_d hv0
  rw [show r = fun t ↦ 1 / deriv φ t + f t / v t from funext hr_eq]
  convert hd1.add hd2 using 1; field_simp [hφ'0, hv0]; ring

private lemma typeII_diag2_thirdFundLaplacian {s θ u''s c : ℝ}
    {f g a₀ b₀ u u' k k' : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a₀ s) (hb : DifferentiableAt ℝ b₀ s) (ha0 : a₀ s ≠ 0) (hb0 : b₀ s ≠ 0)
    (hIII : thirdFundForm lorentzPPMSign (typeIINormal f g) =ᶠ[nhds ![s, θ]]
      fun y ↦ Matrix.diagonal ![a₀ (y 0), b₀ (y 0)])
    (hu_ev : ∀ᶠ t in nhds s, HasDerivAt u (u' t) t) (hu' : HasDerivAt u' u''s s)
    (hk : ∀ w, HasDerivAt k (k' w) w) (hk' : HasDerivAt k' (c * k θ) θ) :
    thirdFundLaplacian lorentzPPMSign (typeIINormal f g) (fun y ↦ u (y 0) * k (y 1)) ![s, θ] =
      (-(1 / a₀ s) * u''s - (c / b₀ s) * u s +
        (deriv a₀ s * b₀ s - a₀ s * deriv b₀ s) / (2 * a₀ s ^ 2 * b₀ s) * u' s) * k θ := by
  let p : (Fin 2 → ℝ) → ℝ := fun y ↦ u (y 0) * k (y 1)
  have hp0_ev : (fun t ↦ coordPartialScalar 0 p ![t, θ]) =ᶠ[nhds s] fun t ↦ u' t * k θ := by
    filter_upwards [hu_ev] with t ht
    exact HasDerivAt.coordPartialScalar_eq (by simpa [p, fin2_update_zero] using ht.mul_const (k θ))
  have hp0_at : coordPartialScalar 0 p ![s, θ] = u' s * k θ := hp0_ev.self_of_nhds
  have hp0_d : HasDerivAt (fun t ↦ coordPartialScalar 0 p ![t, θ]) (u''s * k θ) s :=
    (hu'.mul_const (k θ)).congr_of_eventuallyEq hp0_ev
  have hp00 : coordPartialScalar 0 (coordPartialScalar 0 p) ![s, θ] = u''s * k θ := by
    simpa [coordPartialScalar_def, fin2_update_zero] using hp0_d.deriv
  have hp1_eq : ∀ w, coordPartialScalar 1 p ![s, w] = u s * k' w := fun w ↦
    HasDerivAt.coordPartialScalar_eq <| by simpa [p, fin2_update_one] using (hk w).const_mul (u s)
  have hp1_d : HasDerivAt (fun w ↦ coordPartialScalar 1 p ![s, w]) (c * u s * k θ) θ := by
    have hfun : (fun w ↦ coordPartialScalar 1 p ![s, w]) = fun w ↦ u s * k' w := funext hp1_eq
    rw [hfun]; convert hk'.const_mul (u s) using 1; ring
  have hp11 : coordPartialScalar 1 (coordPartialScalar 1 p) ![s, θ] = c * u s * k θ := by
    simpa [coordPartialScalar_def, fin2_update_one] using hp1_d.deriv
  rw [thirdFundLaplacian_def,
    coordBeltramiLaplacian_diag2 ha hb ha0 hb0 hIII hp0_d.differentiableAt hp1_d.differentiableAt,
    hp0_at, hp00, hp11]
  ring

private lemma typeII_hyp_thirdFundLaplacianVec {a b : ℝ} (σ : ℝ) {f g φ u v r : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hσ2 : σ ^ 2 = 1) (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = u t)
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = v t)
    (hu_d : ∀ {t}, t ∈ Set.Ioo a b → HasDerivAt u (v t * deriv φ t) t)
    (hv_d : ∀ {t}, t ∈ Set.Ioo a b → HasDerivAt v (u t * deriv φ t) t)
    (huv : ∀ t ∈ Set.Ioo a b, u t ^ 2 - v t ^ 2 = σ)
    (hr_eq : ∀ t, r t = 1 / deriv φ t + f t / v t)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (hv0 : v s ≠ 0) (θ : ℝ)
    (hr' : deriv r s =
      -deriv (deriv φ) s / deriv φ s ^ 2 + u s / v s - f s * deriv φ s * u s / v s ^ 2) :
    thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 0 =
      (-σ * r s * v s - σ * deriv r s * u s / deriv φ s) * Real.cos θ ∧
    thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 1 =
      (-σ * r s * v s - σ * deriv r s * u s / deriv φ s) * Real.sin θ ∧
    thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 2 =
      -σ * r s * u s - σ * deriv r s * v s / deriv φ s := by
  have hσ : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ2; norm_num at hσ2
  have hφ1_at := contDiffOn_deriv_diffAt hφ hs
  let a₀ : ℝ → ℝ := fun t ↦ σ * deriv φ t ^ 2
  let b₀ : ℝ → ℝ := fun t ↦ v t ^ 2
  have ha_d : HasDerivAt a₀ (2 * σ * deriv φ s * deriv (deriv φ) s) s := by
    convert (hφ1_at.hasDerivAt.fun_pow 2).const_mul σ using 1; ring
  have hb_d : HasDerivAt b₀ (2 * v s * u s * deriv φ s) s := by
    convert (hv_d hs).fun_pow 2 using 1; ring
  have hIII : thirdFundForm lorentzPPMSign (typeIINormal f g) =ᶠ[nhds ![s, θ]]
      fun y ↦ Matrix.diagonal ![a₀ (y 0), b₀ (y 0)] := by
    filter_upwards [(isOpen_Ioo.preimage (continuous_apply 0)).mem_nhds hs] with y hy
    rw [← fin2_eta y]; exact typeII_hyp_thirdFundForm σ hf' hg' hu_d hv_d huv hy (y 1)
  have hf_ev : ∀ᶠ t in nhds s, HasDerivAt f (u t) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [← hf' t ht]; exact (contDiffOn_diffAt hf (by norm_num) ht).hasDerivAt
  have hg_ev : ∀ᶠ t in nhds s, HasDerivAt g (v t) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [← hg' t ht]; exact (contDiffOn_diffAt hg (by norm_num) ht).hasDerivAt
  have hv2 : v s ^ 2 = u s ^ 2 - σ := by linarith [huv s hs]
  have ha0 : a₀ s ≠ 0 := mul_ne_zero hσ (pow_ne_zero 2 hφ'0)
  have hb0 : b₀ s ≠ 0 := pow_ne_zero 2 hv0
  refine ⟨?_, ?_, ?_⟩
  · have hL := typeII_diag2_thirdFundLaplacian (c := -1) ha_d.differentiableAt
      hb_d.differentiableAt ha0 hb0 hIII hf_ev (hu_d hs)
      Real.hasDerivAt_cos (by simpa using (Real.hasDerivAt_sin θ).fun_neg)
    rw [thirdFundLaplacianVec_apply, show (fun y ↦ typeIIParam f g y 0) =
      fun y ↦ f (y 0) * Real.cos (y 1) by ext y; simp [typeIIParam_zero],
      hL, ha_d.deriv, hb_d.deriv, hr', hr_eq s]
    dsimp only [a₀, b₀]; field_simp [hσ, hφ'0, hv0]; ring_nf; rw [hv2, hσ2]; ring
  · have hL := typeII_diag2_thirdFundLaplacian (c := -1) ha_d.differentiableAt
      hb_d.differentiableAt ha0 hb0 hIII hf_ev (hu_d hs)
      Real.hasDerivAt_sin (by simpa using Real.hasDerivAt_cos θ)
    rw [thirdFundLaplacianVec_apply, show (fun y ↦ typeIIParam f g y 1) =
      fun y ↦ f (y 0) * Real.sin (y 1) by ext y; simp [typeIIParam_one],
      hL, ha_d.deriv, hb_d.deriv, hr', hr_eq s]
    dsimp only [a₀, b₀]; field_simp [hσ, hφ'0, hv0]; ring_nf; rw [hv2, hσ2]; ring
  · have hL := typeII_diag2_thirdFundLaplacian (c := 0) ha_d.differentiableAt
      hb_d.differentiableAt ha0 hb0 hIII hg_ev (hv_d hs)
      (fun w ↦ hasDerivAt_const w (1 : ℝ)) (by simpa using hasDerivAt_const θ (0 : ℝ))
    rw [thirdFundLaplacianVec_apply, show (fun y ↦ typeIIParam f g y 2) =
      fun y ↦ g (y 0) * (1 : ℝ) by ext y; simp [typeIIParam_two],
      hL, ha_d.deriv, hb_d.deriv, hr', hr_eq s]
    dsimp only [a₀, b₀]; field_simp [hσ, hφ'0, hv0]; ring_nf; rw [hσ2]; ring

/-! ### 4. Spacelike Branch `f'² - g'² = +1` (`f' = cosh φ, g' = sinh φ`) -/

/-- First fundamental form on the `+1` branch (`f'² - g'² = 1`): `I = diag(1, f²)`. -/
theorem typeIIPlus_firstFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    firstFundForm lorentzPPMSign (typeIIParam f g) ![s, θ] = Matrix.diagonal ![1, f s ^ 2] := by
  rw [typeIIParam_firstFundForm hf hg hs θ, hunit s hs]

/-- `typeIINormal f g` is a unit timelike normal (`⟨n, n⟩ = -1`) on the `+1` branch. -/
theorem typeIIPlus_isUnitNormalAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    IsUnitNormalAt lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] :=
  (typeIINormal_isUnitNormalAt_iff hf hg hs θ).mpr (by rw [hunit s hs, one_pow])

/-- Non-parabolicity on the `+1` branch forces `f ≠ 0`, `g' ≠ 0`, and `f' ≠ 0` on `(a, b)`. -/
theorem typeIIPlus_nonparabolic_ne_zero {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv g s ≠ 0 ∧ deriv f s ≠ 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hJne; intro s hs
  obtain ⟨hnd, _, hK⟩ := (isNonParabolicOn_iff.mp hnp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
  have hf0 : f s ≠ 0 := fun h0 ↦ isNonDegenerateAt_iff.mp hnd <| by
    rw [typeIIPlus_firstFundForm hf hg hunit hs θ₀, Matrix.det_diagonal, Fin.prod_univ_two, h0]
    simp
  have hg'0 : deriv g s ≠ 0 := fun h0 ↦ hK <| by
    rw [gaussCurv_def, typeIIParam_secondFundForm hf hg hs θ₀, Matrix.det_diagonal,
      Fin.prod_univ_two]; simp [h0]
  have hf'0 : deriv f s ≠ 0 := fun h0 ↦ by
    have h1 := hunit s hs; rw [h0] at h1; nlinarith [sq_nonneg (deriv g s)]
  exact ⟨hf0, hg'0, hf'0⟩

/-- Explicit `II`, `K`, and `H` on the `+1` branch (`f' = cosh φ, g' = sinh φ`). -/
theorem typeIIPlus_curvatures {a b : ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hf0 : f s ≠ 0) (θ : ℝ) :
    secondFundForm lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      Matrix.diagonal ![deriv φ s, f s * Real.sinh (φ s)] ∧
    gaussCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      -(deriv φ s * Real.sinh (φ s)) / f s ∧
    meanCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      -(deriv φ s + Real.sinh (φ s) / f s) / 2 := by
  simpa using typeII_hyp_curvatures 1 hf hg (by norm_num) hf' hg'
    (fun ht ↦ cosh_comp_hasDerivAt hφ ht) (fun ht ↦ sinh_comp_hasDerivAt hφ ht)
    (fun t _ ↦ Real.cosh_sq_sub_sinh_sq (φ t)) hs hf0 θ

/-- Under non-parabolicity on the `+1` branch, `f`, `g'`, `f'`, `sinh φ`, and `φ'` are all
nowhere vanishing on `(a, b)`. -/
theorem typeIIPlus_angle_ne_zero {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b,
      f s ≠ 0 ∧ deriv g s ≠ 0 ∧ deriv f s ≠ 0 ∧ Real.sinh (φ s) ≠ 0 ∧ deriv φ s ≠ 0 := by
  have hunit : ∀ t ∈ Set.Ioo a b, deriv f t ^ 2 - deriv g t ^ 2 = 1 := fun t ht ↦ by
    rw [hf' t ht, hg' t ht]; exact Real.cosh_sq_sub_sinh_sq (φ t)
  obtain ⟨θ₀, hθ₀⟩ := hJne; intro s hs
  obtain ⟨hf0, hg'0, hf'0⟩ := typeIIPlus_nonparabolic_ne_zero ⟨θ₀, hθ₀⟩ hf hg hunit hnp s hs
  have hsh0 : Real.sinh (φ s) ≠ 0 := by rwa [← hg' s hs]
  have hK0 := ((isNonParabolicOn_iff.mp hnp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
  have hKeq := (typeIIPlus_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.1
  exact ⟨hf0, hg'0, hf'0, hsh0, fun h0 ↦ hK0 (by rw [hKeq, h0]; simp)⟩

/-- Third fundamental form on the `+1` branch: `III = diag(φ'², sinh² φ)`. -/
theorem typeIIPlus_thirdFundForm {a b : ℝ} {f g φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    thirdFundForm lorentzPPMSign (typeIINormal f g) ![s, θ] =
      Matrix.diagonal ![deriv φ s ^ 2, Real.sinh (φ s) ^ 2] := by
  simpa using typeII_hyp_thirdFundForm 1 hf' hg'
    (fun ht ↦ cosh_comp_hasDerivAt hφ ht) (fun ht ↦ sinh_comp_hasDerivAt hφ ht)
    (fun t _ ↦ Real.cosh_sq_sub_sinh_sq (φ t)) hs θ

/-- Auxiliary curvature ratio `r(s) = 1 / φ'(s) + f(s) / sinh(φ(s))` on the `+1` branch. -/
noncomputable def typeIIPlusR (f φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / deriv φ s + f s / Real.sinh (φ s)

theorem typeIIPlusR_def (f φ : ℝ → ℝ) (s : ℝ) :
    typeIIPlusR f φ s = 1 / deriv φ s + f s / Real.sinh (φ s) := by rfl

/-- Derivative formula `(3.65)` for `typeIIPlusR` on the `+1` branch. -/
theorem typeIIPlusR_hasDerivAt {a b : ℝ} {f φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (hsh0 : Real.sinh (φ s) ≠ 0) :
    HasDerivAt (typeIIPlusR f φ)
      (-deriv (deriv φ) s / deriv φ s ^ 2 + Real.cosh (φ s) / Real.sinh (φ s) -
        f s * deriv φ s * Real.cosh (φ s) / Real.sinh (φ s) ^ 2) s :=
  typeII_hypR_hasDerivAt hf hφ hf' (sinh_comp_hasDerivAt hφ hs) (typeIIPlusR_def f φ) hs hφ'0 hsh0

/-- Coordinate Laplacian `Δ^{III} x` formulas `(3.67)-(3.69)` on the `+1` branch. -/
theorem typeIIPlus_thirdFundLaplacianVec {a b : ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (hsh0 : Real.sinh (φ s) ≠ 0) (θ : ℝ) :
    let r := typeIIPlusR f φ
    thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 0 =
      (-r s * Real.sinh (φ s) - deriv r s * Real.cosh (φ s) / deriv φ s) * Real.cos θ ∧
    thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 1 =
      (-r s * Real.sinh (φ s) - deriv r s * Real.cosh (φ s) / deriv φ s) * Real.sin θ ∧
    thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 2 =
      -r s * Real.cosh (φ s) - deriv r s * Real.sinh (φ s) / deriv φ s := by
  simpa using typeII_hyp_thirdFundLaplacianVec 1 hf hg hφ (by norm_num) hf' hg'
    (fun ht ↦ cosh_comp_hasDerivAt hφ ht) (fun ht ↦ sinh_comp_hasDerivAt hφ ht)
    (fun t _ ↦ Real.cosh_sq_sub_sinh_sq (φ t)) (typeIIPlusR_def f φ) hs hφ'0 hsh0 θ
    (typeIIPlusR_hasDerivAt hf hφ hf' hs hφ'0 hsh0).deriv

/-! ### 5. Timelike Branch `f'² - g'² = -1` (`g' = cosh φ, f' = sinh φ`) -/

/-- First fundamental form on the `-1` branch (`f'² - g'² = -1`): `I = diag(-1, f²)`. -/
theorem typeIIMinus_firstFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    firstFundForm lorentzPPMSign (typeIIParam f g) ![s, θ] = Matrix.diagonal ![-1, f s ^ 2] := by
  rw [typeIIParam_firstFundForm hf hg hs θ, hunit s hs]

/-- `typeIINormal f g` is a unit spacelike normal (`⟨n, n⟩ = +1`) on the `-1` branch. -/
theorem typeIIMinus_isUnitNormalAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    IsUnitNormalAt lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] :=
  (typeIINormal_isUnitNormalAt_iff hf hg hs θ).mpr (by rw [hunit s hs]; norm_num)

/-- Non-parabolicity on the `-1` branch forces `f ≠ 0` and `g' ≠ 0` on `(a, b)`. -/
theorem typeIIMinus_nonparabolic_ne_zero {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv g s ≠ 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hJne; intro s hs
  obtain ⟨hnd, _, _⟩ := (isNonParabolicOn_iff.mp hnp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
  have hf0 : f s ≠ 0 := fun h0 ↦ isNonDegenerateAt_iff.mp hnd <| by
    rw [typeIIMinus_firstFundForm hf hg hunit hs θ₀, Matrix.det_diagonal, Fin.prod_univ_two, h0]
    simp
  have hg'0 : deriv g s ≠ 0 := fun h0 ↦ by
    have h1 := hunit s hs; rw [h0] at h1; nlinarith [sq_nonneg (deriv f s)]
  exact ⟨hf0, hg'0⟩

/-- Explicit `II`, `K`, and `H` on the `-1` branch (`g' = cosh φ, f' = sinh φ`). -/
theorem typeIIMinus_curvatures {a b : ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hf0 : f s ≠ 0) (θ : ℝ) :
    secondFundForm lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      Matrix.diagonal ![-deriv φ s, f s * Real.cosh (φ s)] ∧
    gaussCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      deriv φ s * Real.cosh (φ s) / f s ∧
    meanCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, θ] =
      (deriv φ s + Real.cosh (φ s) / f s) / 2 := by
  have h := typeII_hyp_curvatures (-1) hf hg (by norm_num) hf' hg'
    (fun ht ↦ sinh_comp_hasDerivAt hφ ht) (fun ht ↦ cosh_comp_hasDerivAt hφ ht)
    (fun t _ ↦ by linarith [Real.cosh_sq_sub_sinh_sq (φ t)]) hs hf0 θ
  simpa [neg_mul, one_mul, neg_neg] using h

/-- Under non-parabolicity on the `-1` branch, `f`, `g'`, and `φ'` are nowhere vanishing
on `(a, b)`. -/
theorem typeIIMinus_angle_ne_zero {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv g s ≠ 0 ∧ deriv φ s ≠ 0 := by
  have hunit : ∀ t ∈ Set.Ioo a b, deriv f t ^ 2 - deriv g t ^ 2 = -1 := fun t ht ↦ by
    rw [hf' t ht, hg' t ht]; linarith [Real.cosh_sq_sub_sinh_sq (φ t)]
  obtain ⟨θ₀, hθ₀⟩ := hJne; intro s hs
  obtain ⟨hf0, hg'0⟩ := typeIIMinus_nonparabolic_ne_zero ⟨θ₀, hθ₀⟩ hf hg hunit hnp s hs
  have hK0 := ((isNonParabolicOn_iff.mp hnp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
  have hKeq := (typeIIMinus_curvatures hf hg hφ hg' hf' hs hf0 θ₀).2.1
  exact ⟨hf0, hg'0, fun h0 ↦ hK0 (by rw [hKeq, h0]; simp)⟩

/-- Third fundamental form on the `-1` branch: `III = diag(-φ'², cosh² φ)`. -/
theorem typeIIMinus_thirdFundForm {a b : ℝ} {f g φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    thirdFundForm lorentzPPMSign (typeIINormal f g) ![s, θ] =
      Matrix.diagonal ![-deriv φ s ^ 2, Real.cosh (φ s) ^ 2] := by
  have h := typeII_hyp_thirdFundForm (-1) hf' hg'
    (fun ht ↦ sinh_comp_hasDerivAt hφ ht) (fun ht ↦ cosh_comp_hasDerivAt hφ ht)
    (fun t _ ↦ by linarith [Real.cosh_sq_sub_sinh_sq (φ t)]) hs θ
  simpa [neg_mul, one_mul] using h

/-- Auxiliary curvature ratio `r(s) = 1 / φ'(s) + f(s) / cosh(φ(s))` on the `-1` branch. -/
noncomputable def typeIIMinusR (f φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / deriv φ s + f s / Real.cosh (φ s)

theorem typeIIMinusR_def (f φ : ℝ → ℝ) (s : ℝ) :
    typeIIMinusR f φ s = 1 / deriv φ s + f s / Real.cosh (φ s) := by rfl

/-- Derivative formula for `typeIIMinusR` on the `-1` branch. -/
theorem typeIIMinusR_hasDerivAt {a b : ℝ} {f φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) :
    HasDerivAt (typeIIMinusR f φ)
      (-deriv (deriv φ) s / deriv φ s ^ 2 + Real.sinh (φ s) / Real.cosh (φ s) -
        f s * deriv φ s * Real.sinh (φ s) / Real.cosh (φ s) ^ 2) s :=
  typeII_hypR_hasDerivAt hf hφ hf' (cosh_comp_hasDerivAt hφ hs) (typeIIMinusR_def f φ)
    hs hφ'0 (ne_of_gt (Real.cosh_pos (φ s)))

/-- Coordinate Laplacian `Δ^{III} x` formulas on the `-1` branch. -/
theorem typeIIMinus_thirdFundLaplacianVec {a b : ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (θ : ℝ) :
    let r := typeIIMinusR f φ
    thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 0 =
      (r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s) * Real.cos θ ∧
    thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 1 =
      (r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s) * Real.sin θ ∧
    thirdFundLaplacianVec lorentzPPMSign (typeIINormal f g) (typeIIParam f g) ![s, θ] 2 =
      r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s := by
  have h := typeII_hyp_thirdFundLaplacianVec (-1) hf hg hφ (by norm_num) hf' hg'
    (fun ht ↦ sinh_comp_hasDerivAt hφ ht) (fun ht ↦ cosh_comp_hasDerivAt hφ ht)
    (fun t _ ↦ by linarith [Real.cosh_sq_sub_sinh_sq (φ t)]) (typeIIMinusR_def f φ)
    hs hφ'0 (ne_of_gt (Real.cosh_pos (φ s))) θ (typeIIMinusR_hasDerivAt hf hφ hf' hs hφ'0).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]; ring
  · rw [h.2.1]; ring
  · rw [h.2.2]; ring

end Papers.arxiv_2208_12578
