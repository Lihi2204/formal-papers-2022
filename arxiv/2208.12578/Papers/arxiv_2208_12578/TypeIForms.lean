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
# Type I Surfaces of Revolution: Fundamental Forms and `Δ^{III} x`

Explicit computation of the first, second, and third fundamental forms, Gaussian and mean
curvatures, non-parabolicity conditions, and the coordinate Laplacian `Δ^{III} x` for Type I
surfaces of revolution `(ℝ³, dx² + dy² - dz²)` (`lorentzPPMSign`) in `arXiv:2208.12578v1`
(Section 3, Type I, eqs. (3.1)--(3.14)).

## Main declarations

- `typeIParam_firstFundForm`, `typeIParam_isUnitNormalAt`, `typeIParam_secondFundForm`
- `typeIParam_nonparabolic_ne_zero`, `typeIParam_curvatures`, `typeIParam_angle_ne_zero`
- `typeIParam_thirdFundForm`, `typeIR`, `typeIR_def`, `typeIR_hasDerivAt`,
  `typeIParam_thirdFundLaplacianVec`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 195--256):
  - Eqs. (3.1)--(3.8): `typeIParam_firstFundForm`, `typeIParam_isUnitNormalAt`,
    `typeIParam_secondFundForm`, `typeIParam_curvatures`
  - Eqs. (3.9)--(3.14): `typeIR`, `typeIR_hasDerivAt`, `typeIParam_thirdFundForm`,
    `typeIParam_thirdFundLaplacianVec`
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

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
    DifferentiableAt ℝ (deriv h) s := by
  have h1 : ContDiffOn ℝ 1 (deriv h) (Set.Ioo a b) :=
    hh.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact contDiffOn_diffAt h1 (by norm_num) hs

private lemma typeIParam_coordPartial_zero {f g : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) (θ : ℝ) :
    coordPartial 0 (typeIParam f g) ![s, θ] =
      ![deriv f s * Real.cosh θ, deriv g s, deriv f s * Real.sinh θ] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  match a with
  | 0 => simpa [fin2_update_zero, typeIParam_zero] using hf.hasDerivAt.mul_const (Real.cosh θ)
  | 1 => simpa [fin2_update_zero, typeIParam_one] using hg.hasDerivAt
  | 2 => simpa [fin2_update_zero, typeIParam_two] using hf.hasDerivAt.mul_const (Real.sinh θ)

private lemma typeIParam_coordPartial_one (f g : ℝ → ℝ) (s θ : ℝ) :
    coordPartial 1 (typeIParam f g) ![s, θ] =
      ![f s * Real.sinh θ, 0, f s * Real.cosh θ] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  match a with
  | 0 => simpa [fin2_update_one, typeIParam_zero] using (Real.hasDerivAt_cosh θ).const_mul (f s)
  | 1 => simpa [fin2_update_one, typeIParam_one] using hasDerivAt_const θ (g s)
  | 2 => simpa [fin2_update_one, typeIParam_two] using (Real.hasDerivAt_sinh θ).const_mul (f s)

private lemma typeINormal_signedInner_self {a b s : ℝ} {f g : ℝ → ℝ}
    (hunit : ∀ t ∈ Set.Ioo a b, deriv f t ^ 2 + deriv g t ^ 2 = 1)
    (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    signedInner lorentzPPMSign (typeINormal f g ![s, θ]) (typeINormal f g ![s, θ]) = 1 := by
  rw [signedInner_lorentzPPMSign]
  simp only [typeINormal_zero, typeINormal_one, typeINormal_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  calc deriv g s * Real.cosh θ * (deriv g s * Real.cosh θ) + -deriv f s * -deriv f s -
        deriv g s * Real.sinh θ * (deriv g s * Real.sinh θ)
      = deriv f s ^ 2 + deriv g s ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
    _ = deriv f s ^ 2 + deriv g s ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]
    _ = 1 := hunit s hs

/-- First fundamental form of the unit-speed Type I surface of revolution `typeIParam f g`:
`I = diag(1, -f(s)²)`. -/
theorem typeIParam_firstFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    firstFundForm lorentzPPMSign (typeIParam f g) ![s, θ] =
      Matrix.diagonal ![1, -f s ^ 2] := by
  have h0 := typeIParam_coordPartial_zero
    (contDiffOn_diffAt hf (by norm_num) hs) (contDiffOn_diffAt hg (by norm_num) hs) θ
  have h1 := typeIParam_coordPartial_one f g s θ
  ext i j
  rw [firstFundForm_apply, signedInner_lorentzPPMSign]
  fin_cases i <;> fin_cases j <;>
    simp only [h0, h1, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · calc deriv f s * Real.cosh θ * (deriv f s * Real.cosh θ) + deriv g s * deriv g s -
          deriv f s * Real.sinh θ * (deriv f s * Real.sinh θ)
        = deriv f s ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) + deriv g s ^ 2 := by ring
      _ = deriv f s ^ 2 + deriv g s ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]
      _ = 1 := hunit s hs
  · ring
  · ring
  · calc f s * Real.sinh θ * (f s * Real.sinh θ) + 0 * 0 -
          f s * Real.cosh θ * (f s * Real.cosh θ)
        = -f s ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
      _ = -f s ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]

/-- `typeINormal f g` is a unit spacelike normal (`⟨n, n⟩ = +1`) to `typeIParam f g` along a
unit-speed profile curve. -/
theorem typeIParam_isUnitNormalAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    IsUnitNormalAt lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, θ] := by
  refine ⟨by rw [typeINormal_signedInner_self hunit hs θ, one_pow], fun i ↦ ?_⟩
  have h0 := typeIParam_coordPartial_zero
    (contDiffOn_diffAt hf (by norm_num) hs) (contDiffOn_diffAt hg (by norm_num) hs) θ
  have h1 := typeIParam_coordPartial_one f g s θ
  rw [signedInner_lorentzPPMSign]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, h0, typeINormal_zero, typeINormal_one, typeINormal_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    calc deriv f s * Real.cosh θ * (deriv g s * Real.cosh θ) + deriv g s * -deriv f s -
          deriv f s * Real.sinh θ * (deriv g s * Real.sinh θ)
        = deriv f s * deriv g s * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2 - 1) := by ring
      _ = 0 := by rw [Real.cosh_sq_sub_sinh_sq θ, sub_self, mul_zero]
  · simp only [Fin.mk_one, Fin.isValue, h1, typeINormal_zero, typeINormal_one, typeINormal_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

private lemma typeIParam_secondPartial_00 {a b s : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    secondPartial 0 0 (typeIParam f g) ![s, θ] =
      ![deriv (deriv f) s * Real.cosh θ, deriv (deriv g) s,
        deriv (deriv f) s * Real.sinh θ] := by
  have hf1 : DifferentiableAt ℝ (deriv f) s :=
    contDiffOn_deriv_diffAt (hf.of_le (by norm_num)) hs
  have hg1 : DifferentiableAt ℝ (deriv g) s :=
    contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs
  have hev : (fun t ↦ coordPartial 0 (typeIParam f g) (Function.update ![s, θ] 0 t)) =ᶠ[nhds s]
      fun t ↦ ![deriv f t * Real.cosh θ, deriv g t, deriv f t * Real.sinh θ] := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [fin2_update_zero]
    exact typeIParam_coordPartial_zero
      (contDiffOn_diffAt hf (by norm_num) ht) (contDiffOn_diffAt hg (by norm_num) ht) θ
  refine HasDerivAt.secondPartial_eq ((hasDerivAt_pi.mpr fun a ↦ ?_).congr_of_eventuallyEq hev)
  match a with
  | 0 => simpa using hf1.hasDerivAt.mul_const (Real.cosh θ)
  | 1 => simpa using hg1.hasDerivAt
  | 2 => simpa using hf1.hasDerivAt.mul_const (Real.sinh θ)

private lemma typeIParam_secondPartial_01 {a b s : ℝ} {f : ℝ → ℝ} (g : ℝ → ℝ)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    secondPartial 0 1 (typeIParam f g) ![s, θ] =
      ![deriv f s * Real.sinh θ, 0, deriv f s * Real.cosh θ] := by
  have hf0 : DifferentiableAt ℝ f s := contDiffOn_diffAt hf (by norm_num) hs
  have heq : (fun t ↦ coordPartial 1 (typeIParam f g) (Function.update ![s, θ] 0 t)) =
      fun t ↦ ![f t * Real.sinh θ, 0, f t * Real.cosh θ] := by
    ext t a; rw [fin2_update_zero, typeIParam_coordPartial_one]
  refine HasDerivAt.secondPartial_eq ?_
  rw [heq]
  refine hasDerivAt_pi.mpr fun a ↦ ?_
  match a with
  | 0 => simpa using hf0.hasDerivAt.mul_const (Real.sinh θ)
  | 1 => simpa using hasDerivAt_const s (0 : ℝ)
  | 2 => simpa using hf0.hasDerivAt.mul_const (Real.cosh θ)

private lemma typeIParam_secondPartial_10 {a b s : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    secondPartial 1 0 (typeIParam f g) ![s, θ] =
      ![deriv f s * Real.sinh θ, 0, deriv f s * Real.cosh θ] := by
  have hf0 : DifferentiableAt ℝ f s := contDiffOn_diffAt hf (by norm_num) hs
  have hg0 : DifferentiableAt ℝ g s := contDiffOn_diffAt hg (by norm_num) hs
  have heq : (fun u ↦ coordPartial 0 (typeIParam f g) (Function.update ![s, θ] 1 u)) =
      fun u ↦ ![deriv f s * Real.cosh u, deriv g s, deriv f s * Real.sinh u] := by
    ext u a; rw [fin2_update_one, typeIParam_coordPartial_zero hf0 hg0]
  refine HasDerivAt.secondPartial_eq ?_
  rw [heq]
  refine hasDerivAt_pi.mpr fun a ↦ ?_
  match a with
  | 0 => simpa using (Real.hasDerivAt_cosh θ).const_mul (deriv f s)
  | 1 => simpa using hasDerivAt_const θ (deriv g s)
  | 2 => simpa using (Real.hasDerivAt_sinh θ).const_mul (deriv f s)

private lemma typeIParam_secondPartial_11 (f g : ℝ → ℝ) (s θ : ℝ) :
    secondPartial 1 1 (typeIParam f g) ![s, θ] =
      ![f s * Real.cosh θ, 0, f s * Real.sinh θ] := by
  have heq : (fun u ↦ coordPartial 1 (typeIParam f g) (Function.update ![s, θ] 1 u)) =
      fun u ↦ ![f s * Real.sinh u, 0, f s * Real.cosh u] := by
    ext u a; rw [fin2_update_one, typeIParam_coordPartial_one]
  refine HasDerivAt.secondPartial_eq ?_
  rw [heq]
  refine hasDerivAt_pi.mpr fun a ↦ ?_
  match a with
  | 0 => simpa using (Real.hasDerivAt_sinh θ).const_mul (f s)
  | 1 => simpa using hasDerivAt_const θ (0 : ℝ)
  | 2 => simpa using (Real.hasDerivAt_cosh θ).const_mul (f s)

/-- Second fundamental form of the Type I surface of revolution `typeIParam f g` relative to
`typeINormal f g`: `II = diag(-f' g'' + g' f'', f g')`. -/
theorem typeIParam_secondFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    secondFundForm lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, θ] =
      Matrix.diagonal
        ![-deriv f s * deriv (deriv g) s + deriv g s * deriv (deriv f) s,
          f s * deriv g s] := by
  have h00 := typeIParam_secondPartial_00 hf hg hs θ
  have h01 := typeIParam_secondPartial_01 g hf hs θ
  have h10 := typeIParam_secondPartial_10 hf hg hs θ
  have h11 := typeIParam_secondPartial_11 f g s θ
  ext i j
  rw [secondFundForm_apply, signedInner_lorentzPPMSign]
  fin_cases i <;> fin_cases j <;>
    simp only [h00, h01, h10, h11, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      typeINormal_zero, typeINormal_one, typeINormal_two,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · calc deriv (deriv f) s * Real.cosh θ * (deriv g s * Real.cosh θ) +
          deriv (deriv g) s * -deriv f s -
          deriv (deriv f) s * Real.sinh θ * (deriv g s * Real.sinh θ)
        = -deriv f s * deriv (deriv g) s +
          deriv g s * deriv (deriv f) s * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
      _ = -deriv f s * deriv (deriv g) s + deriv g s * deriv (deriv f) s := by
          rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]
  · ring
  · ring
  · calc f s * Real.cosh θ * (deriv g s * Real.cosh θ) + 0 * -deriv f s -
          f s * Real.sinh θ * (deriv g s * Real.sinh θ)
        = f s * deriv g s * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
      _ = f s * deriv g s := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]

private lemma deriv_cos_of_angle {a b s : ℝ} {f φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = Real.cos (φ t)) (hs : s ∈ Set.Ioo a b) :
    deriv (deriv f) s = -Real.sin (φ s) * deriv φ s := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hev : deriv f =ᶠ[nhds s] fun t ↦ Real.cos (φ t) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hf'
  exact (((Real.hasDerivAt_cos (φ s)).comp s hφ_at.hasDerivAt).congr_of_eventuallyEq hev).deriv

private lemma deriv_sin_of_angle {a b s : ℝ} {g φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = Real.sin (φ t)) (hs : s ∈ Set.Ioo a b) :
    deriv (deriv g) s = Real.cos (φ s) * deriv φ s := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hev : deriv g =ᶠ[nhds s] fun t ↦ Real.sin (φ t) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hg'
  exact (((Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt).congr_of_eventuallyEq hev).deriv

/-- Non-parabolicity of a Type I surface of revolution on `paramRect (Set.Ioo a b) J` forces
`f(s) ≠ 0` and `g'(s) ≠ 0` everywhere on `(a, b)`. -/
theorem typeIParam_nonparabolic_ne_zero {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv g s ≠ 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  intro s hs
  have hmem : (![s, θ₀] : Fin 2 → ℝ) ∈ paramRect (Set.Ioo a b) J :=
    mem_paramRect_iff.mpr ⟨hs, hθ₀⟩
  obtain ⟨hnd, _, hK⟩ := (isNonParabolicOn_iff.mp hnp) ![s, θ₀] hmem
  have hI := typeIParam_firstFundForm hf hg hunit hs θ₀
  have hII := typeIParam_secondFundForm hf hg hs θ₀
  have hdetI : (firstFundForm lorentzPPMSign (typeIParam f g) ![s, θ₀]).det = -f s ^ 2 := by
    rw [hI, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hf0 : f s ≠ 0 := by
    intro h0
    apply isNonDegenerateAt_iff.mp hnd
    rw [hdetI, h0]; ring
  have hg'0 : deriv g s ≠ 0 := by
    intro h0
    apply hK
    rw [gaussCurv_def, hII, Matrix.det_diagonal, Fin.prod_univ_two]
    simp [h0]
  exact ⟨hf0, hg'0⟩

/-- Explicit second fundamental form, Gaussian curvature, and mean curvature of `typeIParam f g`
in terms of a `C²` angle function `φ` satisfying `f' = cos φ`, `g' = sin φ`. -/
theorem typeIParam_curvatures {a b : ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sin (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hf0 : f s ≠ 0) (θ : ℝ) :
    secondFundForm lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, θ] =
      Matrix.diagonal ![-deriv φ s, f s * Real.sin (φ s)] ∧
    gaussCurv lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, θ] =
      deriv φ s * Real.sin (φ s) / f s ∧
    meanCurv lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, θ] =
      -(deriv φ s + Real.sin (φ s) / f s) / 2 := by
  have hunit : ∀ t ∈ Set.Ioo a b, deriv f t ^ 2 + deriv g t ^ 2 = 1 := fun t ht ↦ by
    rw [hf' t ht, hg' t ht]; exact Real.cos_sq_add_sin_sq (φ t)
  have hf'' := deriv_cos_of_angle hφ hf' hs
  have hg'' := deriv_sin_of_angle hφ hg' hs
  have hI := typeIParam_firstFundForm hf hg hunit hs θ
  have hII : secondFundForm lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, θ] =
      Matrix.diagonal ![-deriv φ s, f s * Real.sin (φ s)] := by
    rw [typeIParam_secondFundForm hf hg hs θ, hf' s hs, hg' s hs, hf'', hg'']
    congr 1; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc -Real.cos (φ s) * (Real.cos (φ s) * deriv φ s) +
            Real.sin (φ s) * (-Real.sin (φ s) * deriv φ s)
          = -(Real.sin (φ s) ^ 2 + Real.cos (φ s) ^ 2) * deriv φ s := by ring
        _ = -(1 : ℝ) * deriv φ s := by rw [Real.sin_sq_add_cos_sq]
        _ = -deriv φ s := by ring
    · rfl
  have hnn := typeINormal_signedInner_self hunit hs θ
  have hdetI : (firstFundForm lorentzPPMSign (typeIParam f g) ![s, θ]).det = -f s ^ 2 := by
    rw [hI, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hdetI0 : (firstFundForm lorentzPPMSign (typeIParam f g) ![s, θ]).det ≠ 0 := by
    rw [hdetI]; exact neg_ne_zero.mpr (pow_ne_zero 2 hf0)
  have hK : gaussCurv lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, θ] =
      deriv φ s * Real.sin (φ s) / f s := by
    rw [gaussCurv_def, hnn, hII, hdetI, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    field_simp [hf0]
  have hS : shapeOp lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, θ] =
      Matrix.diagonal ![-deriv φ s, -Real.sin (φ s) / f s] := by
    refine shapeOp_eq_of_mul hdetI0 ?_
    rw [hI, hII, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    field_simp [hf0]
  have hH : meanCurv lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, θ] =
      -(deriv φ s + Real.sin (φ s) / f s) / 2 := by
    rw [meanCurv_def, hnn, hS, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, one_mul]
    ring
  exact ⟨hII, hK, hH⟩

/-- Under non-parabolicity and an angle lift `f' = cos φ`, `g' = sin φ`, all of `f`, `g'`,
`sin φ`, and `φ'` are nowhere vanishing on `(a, b)`. -/
theorem typeIParam_angle_ne_zero {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sin (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv g s ≠ 0 ∧ Real.sin (φ s) ≠ 0 ∧ deriv φ s ≠ 0 := by
  have hunit : ∀ t ∈ Set.Ioo a b, deriv f t ^ 2 + deriv g t ^ 2 = 1 := fun t ht ↦ by
    rw [hf' t ht, hg' t ht]; exact Real.cos_sq_add_sin_sq (φ t)
  obtain ⟨θ₀, hθ₀⟩ := hJne
  intro s hs
  obtain ⟨hf0, hg'0⟩ := typeIParam_nonparabolic_ne_zero ⟨θ₀, hθ₀⟩ hf hg hunit hnp s hs
  have hsin0 : Real.sin (φ s) ≠ 0 := by rwa [← hg' s hs]
  have hK0 : gaussCurv lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, θ₀] ≠ 0 :=
    ((isNonParabolicOn_iff.mp hnp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
  have hKeq := (typeIParam_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.1
  have hφ'0 : deriv φ s ≠ 0 := fun h0 ↦ by apply hK0; rw [hKeq, h0]; simp
  exact ⟨hf0, hg'0, hsin0, hφ'0⟩

/-- Third fundamental form of the Type I surface of revolution in terms of the angle lift `φ`:
`III = diag(φ'(s)², -sin(φ(s))²)`. -/
theorem typeIParam_thirdFundForm {a b : ℝ} {f g φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sin (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    thirdFundForm lorentzPPMSign (typeINormal f g) ![s, θ] =
      Matrix.diagonal ![deriv φ s ^ 2, -Real.sin (φ s) ^ 2] := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hn0 : coordPartial 0 (typeINormal f g) ![s, θ] =
      ![Real.cos (φ s) * deriv φ s * Real.cosh θ, Real.sin (φ s) * deriv φ s,
        Real.cos (φ s) * deriv φ s * Real.sinh θ] := by
    have hev : (fun t ↦ typeINormal f g (Function.update ![s, θ] 0 t)) =ᶠ[nhds s]
        fun t ↦ ![Real.sin (φ t) * Real.cosh θ, -Real.cos (φ t),
          Real.sin (φ t) * Real.sinh θ] := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [fin2_update_zero, typeINormal_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hf' t ht, hg' t ht]
    refine HasDerivAt.coordPartial_eq ((hasDerivAt_pi.mpr fun a ↦ ?_).congr_of_eventuallyEq hev)
    match a with
    | 0 =>
      simpa using ((Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt).mul_const (Real.cosh θ)
    | 1 => simpa using ((Real.hasDerivAt_cos (φ s)).comp s hφ_at.hasDerivAt).fun_neg
    | 2 =>
      simpa using ((Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt).mul_const (Real.sinh θ)
  have hn1 : coordPartial 1 (typeINormal f g) ![s, θ] =
      ![Real.sin (φ s) * Real.sinh θ, 0, Real.sin (φ s) * Real.cosh θ] := by
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    match a with
    | 0 =>
      simpa [fin2_update_one, typeINormal_zero, hg' s hs] using
        (Real.hasDerivAt_cosh θ).const_mul (Real.sin (φ s))
    | 1 => simpa [fin2_update_one, typeINormal_one] using hasDerivAt_const θ (-deriv f s)
    | 2 =>
      simpa [fin2_update_one, typeINormal_two, hg' s hs] using
        (Real.hasDerivAt_sinh θ).const_mul (Real.sin (φ s))
  ext i j
  rw [thirdFundForm_apply, signedInner_lorentzPPMSign]
  fin_cases i <;> fin_cases j <;>
    simp only [hn0, hn1, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · calc Real.cos (φ s) * deriv φ s * Real.cosh θ * (Real.cos (φ s) * deriv φ s * Real.cosh θ) +
          Real.sin (φ s) * deriv φ s * (Real.sin (φ s) * deriv φ s) -
          Real.cos (φ s) * deriv φ s * Real.sinh θ * (Real.cos (φ s) * deriv φ s * Real.sinh θ)
        = (Real.sin (φ s) ^ 2 +
            Real.cos (φ s) ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2)) * deriv φ s ^ 2 := by ring
      _ = deriv φ s ^ 2 := by
          rw [Real.cosh_sq_sub_sinh_sq θ, mul_one, Real.sin_sq_add_cos_sq, one_mul]
  · ring
  · ring
  · calc Real.sin (φ s) * Real.sinh θ * (Real.sin (φ s) * Real.sinh θ) + 0 * 0 -
          Real.sin (φ s) * Real.cosh θ * (Real.sin (φ s) * Real.cosh θ)
        = -Real.sin (φ s) ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
      _ = -Real.sin (φ s) ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]

/-- Auxiliary curvature ratio `r(s) = -(1 / φ'(s) + f(s) / sin(φ(s)))` (equal to `2 H / K`)
for a Type I surface of revolution. -/
noncomputable def typeIR (f φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(1 / deriv φ s + f s / Real.sin (φ s))

theorem typeIR_def (f φ : ℝ → ℝ) (s : ℝ) :
    typeIR f φ s = -(1 / deriv φ s + f s / Real.sin (φ s)) := by rfl

/-- Derivative formula for `typeIR f φ` when `f' = cos φ`, `φ' ≠ 0`, and `sin φ ≠ 0`. -/
theorem typeIR_hasDerivAt {a b : ℝ} {f φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (hsin0 : Real.sin (φ s) ≠ 0) :
    HasDerivAt (typeIR f φ)
      (deriv (deriv φ) s / deriv φ s ^ 2 +
        f s * deriv φ s * Real.cos (φ s) / Real.sin (φ s) ^ 2 -
        Real.cos (φ s) / Real.sin (φ s)) s := by
  have hf_at : HasDerivAt f (Real.cos (φ s)) s := by
    rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
  have hd1 : HasDerivAt (fun t ↦ 1 / deriv φ t) (-deriv (deriv φ) s / deriv φ s ^ 2) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).div hφ1_at.hasDerivAt hφ'0
    convert h using 1; ring
  have hsin_d : HasDerivAt (fun t ↦ Real.sin (φ t)) (Real.cos (φ s) * deriv φ s) s :=
    (Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt
  have hd2 : HasDerivAt (fun t ↦ f t / Real.sin (φ t))
      ((Real.cos (φ s) * Real.sin (φ s) - f s * (Real.cos (φ s) * deriv φ s)) /
        Real.sin (φ s) ^ 2) s :=
    hf_at.div hsin_d hsin0
  have hsum := (hd1.add hd2).neg
  have heq : typeIR f φ = fun t ↦ -(1 / deriv φ t + f t / Real.sin (φ t)) :=
    funext (typeIR_def f φ)
  rw [heq]
  convert hsum using 1
  field_simp [hφ'0, hsin0]
  ring

private lemma typeIParam_thirdFundForm_eventually {a b s : ℝ} {f g φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = Real.cos (φ t))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = Real.sin (φ t))
    (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    thirdFundForm lorentzPPMSign (typeINormal f g) =ᶠ[nhds ![s, θ]]
      fun y ↦ Matrix.diagonal ![deriv φ (y 0) ^ 2, -Real.sin (φ (y 0)) ^ 2] := by
  have hopen : IsOpen {y : Fin 2 → ℝ | y 0 ∈ Set.Ioo a b} :=
    isOpen_Ioo.preimage (continuous_apply 0)
  filter_upwards [hopen.mem_nhds hs] with y hy
  rw [← fin2_eta y]
  exact typeIParam_thirdFundForm hφ hf' hg' hy (y 1)

private lemma hasDerivAt_neg_sin_sq {a b s : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) :
    HasDerivAt (fun t ↦ -Real.sin (φ t) ^ 2)
      (-2 * Real.sin (φ s) * Real.cos (φ s) * deriv φ s) s := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hsin_d : HasDerivAt (fun t ↦ Real.sin (φ t)) (Real.cos (φ s) * deriv φ s) s :=
    (Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt
  convert (hsin_d.fun_pow 2).fun_neg using 1; ring

private lemma typeIParam_thirdFundLaplacian_mul_hyp {a b s : ℝ} {f g φ k k' : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = Real.cos (φ t))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = Real.sin (φ t))
    (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (hsin0 : Real.sin (φ s) ≠ 0) (θ : ℝ)
    (hk : ∀ u, HasDerivAt k (k' u) u) (hk' : HasDerivAt k' (k θ) θ) :
    thirdFundLaplacian lorentzPPMSign (typeINormal f g)
        (fun y ↦ f (y 0) * k (y 1)) ![s, θ] =
      (-typeIR f φ s * Real.sin (φ s) +
        deriv (typeIR f φ) s * Real.cos (φ s) / deriv φ s) * k θ := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
  let a₀ : ℝ → ℝ := fun t ↦ deriv φ t ^ 2
  let b₀ : ℝ → ℝ := fun t ↦ -Real.sin (φ t) ^ 2
  have ha_d : HasDerivAt a₀ (2 * deriv φ s * deriv (deriv φ) s) s := by
    convert hφ1_at.hasDerivAt.fun_pow 2 using 1; ring
  have hb_d : HasDerivAt b₀ (-2 * Real.sin (φ s) * Real.cos (φ s) * deriv φ s) s :=
    hasDerivAt_neg_sin_sq hφ hs
  have ha0 : a₀ s ≠ 0 := pow_ne_zero 2 hφ'0
  have hb0 : b₀ s ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hsin0)
  have hIII_ev : thirdFundForm lorentzPPMSign (typeINormal f g) =ᶠ[nhds ![s, θ]]
      fun y ↦ Matrix.diagonal ![a₀ (y 0), b₀ (y 0)] :=
    typeIParam_thirdFundForm_eventually hφ hf' hg' hs θ
  let p : (Fin 2 → ℝ) → ℝ := fun y ↦ f (y 0) * k (y 1)
  have hp0_ev : (fun t ↦ coordPartialScalar 0 p ![t, θ]) =ᶠ[nhds s]
      fun t ↦ Real.cos (φ t) * k θ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    have hd : HasDerivAt (fun r ↦ p (Function.update ![t, θ] 0 r))
        (Real.cos (φ t) * k θ) t := by
      have hf_t : HasDerivAt f (Real.cos (φ t)) t := by
        rw [← hf' t ht]; exact (contDiffOn_diffAt hf (by norm_num) ht).hasDerivAt
      simpa [p, fin2_update_zero] using hf_t.mul_const (k θ)
    exact hd.coordPartialScalar_eq
  have hp0_at : coordPartialScalar 0 p ![s, θ] = Real.cos (φ s) * k θ := hp0_ev.self_of_nhds
  have hp0_d : HasDerivAt (fun t ↦ coordPartialScalar 0 p ![t, θ])
      (-Real.sin (φ s) * deriv φ s * k θ) s :=
    (((Real.hasDerivAt_cos (φ s)).comp s hφ_at.hasDerivAt).mul_const (k θ)).congr_of_eventuallyEq
      hp0_ev
  have hp00 : coordPartialScalar 0 (coordPartialScalar 0 p) ![s, θ] =
      -Real.sin (φ s) * deriv φ s * k θ := by
    simpa [coordPartialScalar_def, fin2_update_zero] using hp0_d.deriv
  have hp1_eq : ∀ u, coordPartialScalar 1 p ![s, u] = f s * k' u := fun u ↦
    HasDerivAt.coordPartialScalar_eq <| by
      simpa [p, fin2_update_one] using (hk u).const_mul (f s)
  have hp1_d : HasDerivAt (fun u ↦ coordPartialScalar 1 p ![s, u]) (f s * k θ) θ := by
    have hfun : (fun u ↦ coordPartialScalar 1 p ![s, u]) = fun u ↦ f s * k' u := funext hp1_eq
    rw [hfun]; exact hk'.const_mul (f s)
  have hp11 : coordPartialScalar 1 (coordPartialScalar 1 p) ![s, θ] = f s * k θ := by
    simpa [coordPartialScalar_def, fin2_update_one] using hp1_d.deriv
  have hr' := (typeIR_hasDerivAt hf hφ hf' hs hφ'0 hsin0).deriv
  rw [thirdFundLaplacian_def,
    coordBeltramiLaplacian_diag2 ha_d.differentiableAt hb_d.differentiableAt ha0 hb0 hIII_ev
      hp0_d.differentiableAt hp1_d.differentiableAt,
    ha_d.deriv, hb_d.deriv, hp0_at, hp00, hp11, hr', typeIR_def]
  dsimp only [a₀, b₀]
  field_simp [hφ'0, hsin0]
  ring_nf
  simp only [show Real.sin (φ s) ^ 3 = Real.sin (φ s) * (1 - Real.cos (φ s) ^ 2) by
      rw [← Real.sin_sq]; ring, Real.sin_sq]
  ring

/-- Explicit formulas for the three components of `Δ^{III} x` on a Type I surface of revolution
in terms of the angle lift `φ` and `r(s) = -(1 / φ'(s) + f(s) / sin(φ(s)))`. -/
theorem typeIParam_thirdFundLaplacianVec {a b : ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sin (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (hsin0 : Real.sin (φ s) ≠ 0) (θ : ℝ) :
    let r := typeIR f φ
    thirdFundLaplacianVec lorentzPPMSign (typeINormal f g) (typeIParam f g) ![s, θ] 0 =
      (-r s * Real.sin (φ s) + deriv r s * Real.cos (φ s) / deriv φ s) * Real.cosh θ ∧
    thirdFundLaplacianVec lorentzPPMSign (typeINormal f g) (typeIParam f g) ![s, θ] 1 =
      r s * Real.cos (φ s) + deriv r s * Real.sin (φ s) / deriv φ s ∧
    thirdFundLaplacianVec lorentzPPMSign (typeINormal f g) (typeIParam f g) ![s, θ] 2 =
      (-r s * Real.sin (φ s) + deriv r s * Real.cos (φ s) / deriv φ s) * Real.sinh θ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [thirdFundLaplacianVec_apply, typeIParam_zero] using
      typeIParam_thirdFundLaplacian_mul_hyp hf hφ hf' hg' hs hφ'0 hsin0 θ
        Real.hasDerivAt_cosh (Real.hasDerivAt_sinh θ)
  · have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
    let a₀ : ℝ → ℝ := fun t ↦ deriv φ t ^ 2
    let b₀ : ℝ → ℝ := fun t ↦ -Real.sin (φ t) ^ 2
    have ha_d : HasDerivAt a₀ (2 * deriv φ s * deriv (deriv φ) s) s := by
      convert hφ1_at.hasDerivAt.fun_pow 2 using 1; ring
    have hb_d : HasDerivAt b₀ (-2 * Real.sin (φ s) * Real.cos (φ s) * deriv φ s) s :=
      hasDerivAt_neg_sin_sq hφ hs
    have ha0 : a₀ s ≠ 0 := pow_ne_zero 2 hφ'0
    have hb0 : b₀ s ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hsin0)
    have hIII_ev : thirdFundForm lorentzPPMSign (typeINormal f g) =ᶠ[nhds ![s, θ]]
        fun y ↦ Matrix.diagonal ![a₀ (y 0), b₀ (y 0)] :=
      typeIParam_thirdFundForm_eventually hφ hf' hg' hs θ
    let p : (Fin 2 → ℝ) → ℝ := fun y ↦ g (y 0)
    have hp0_ev : (fun t ↦ coordPartialScalar 0 p ![t, θ]) =ᶠ[nhds s]
        fun t ↦ Real.sin (φ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      have hd : HasDerivAt (fun r ↦ p (Function.update ![t, θ] 0 r)) (Real.sin (φ t)) t := by
        have hg_t : HasDerivAt g (Real.sin (φ t)) t := by
          rw [← hg' t ht]; exact (contDiffOn_diffAt hg (by norm_num) ht).hasDerivAt
        simpa [p, fin2_update_zero] using hg_t
      exact hd.coordPartialScalar_eq
    have hp0_at : coordPartialScalar 0 p ![s, θ] = Real.sin (φ s) := hp0_ev.self_of_nhds
    have hp0_d : HasDerivAt (fun t ↦ coordPartialScalar 0 p ![t, θ])
        (Real.cos (φ s) * deriv φ s) s :=
      ((Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt).congr_of_eventuallyEq hp0_ev
    have hp00 : coordPartialScalar 0 (coordPartialScalar 0 p) ![s, θ] =
        Real.cos (φ s) * deriv φ s := by
      simpa [coordPartialScalar_def, fin2_update_zero] using hp0_d.deriv
    have hp1_eq : (fun u ↦ coordPartialScalar 1 p ![s, u]) = fun _ ↦ 0 := by
      ext u
      exact HasDerivAt.coordPartialScalar_eq <| by
        simpa [p, fin2_update_one] using hasDerivAt_const u (g s)
    have hp1_d : HasDerivAt (fun u ↦ coordPartialScalar 1 p ![s, u]) 0 θ := by
      rw [hp1_eq]; exact hasDerivAt_const θ 0
    have hp11 : coordPartialScalar 1 (coordPartialScalar 1 p) ![s, θ] = 0 := by
      simpa [coordPartialScalar_def, fin2_update_one] using hp1_d.deriv
    have hr' := (typeIR_hasDerivAt hf hφ hf' hs hφ'0 hsin0).deriv
    have hfun : (fun y ↦ typeIParam f g y 1) = p := funext fun y ↦ typeIParam_one f g y
    rw [thirdFundLaplacianVec_apply, thirdFundLaplacian_def, hfun,
      coordBeltramiLaplacian_diag2 ha_d.differentiableAt hb_d.differentiableAt ha0 hb0 hIII_ev
        hp0_d.differentiableAt hp1_d.differentiableAt,
      ha_d.deriv, hb_d.deriv, hp0_at, hp00, hp11, hr', typeIR_def]
    dsimp only [a₀, b₀]
    field_simp [hφ'0, hsin0]
    ring
  · simpa [thirdFundLaplacianVec_apply, typeIParam_two] using
      typeIParam_thirdFundLaplacian_mul_hyp hf hφ hf' hg' hs hφ'0 hsin0 θ
        Real.hasDerivAt_sinh (Real.hasDerivAt_cosh θ)

end Papers.arxiv_2208_12578
