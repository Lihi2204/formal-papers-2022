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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Type III Surfaces of Revolution: Fundamental Forms and `Δ^{III} x`

Explicit computation of the first, second, and third fundamental forms, Gaussian and mean
curvatures, non-parabolicity conditions, and the coordinate Laplacian `Δ^{III} x` for the
reparametrized Type III surface of revolution `(4.43)` under `lorentzMPPSign` (`-dx² + dy² + dz²`)
in `arXiv:2208.12578v1` (Section 3, Type III, lines 1902--1940), covering both the spacelike
branch (`k' > 0`, timelike unit normal) and the timelike branch (`k' < 0`, spacelike unit normal).

## Main declarations

- `typeIIIParam_signedInner_self`, `typeIIIParam_firstFundForm`
- `typeIIIParam_isUnitNormalAt_spacelike`, `typeIIIParam_isUnitNormalAt_timelike`,
  `typeIIIParam_isUnitNormalAt`
- `typeIIIParam_secondFundForm_spacelike`, `typeIIIParam_secondFundForm_timelike`,
  `typeIIIParam_secondFundForm`
- `typeIIIParam_nonparabolic_ne_zero`, `typeIIIParam_nonparabolic_sign`,
  `typeIIIParam_nonparabolic_sigma`, `typeIIIParam_curvatures`,
  `typeIIIParam_meanCurv_eq_zero_iff`
- `typeIIIParam_thirdFundForm_spacelike`, `typeIIIParam_thirdFundForm_timelike`,
  `typeIIIParam_thirdFundForm`
- `typeIIIW`, `typeIIIW_def`, `typeIIIParam_thirdFundLaplacianVec`,
  `typeIIIParam_thirdFundLaplacianVec_spacelike`, `typeIIIParam_thirdFundLaplacianVec_timelike`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 1902--1940):
  - Eq. (4.43) & first fundamental form: `typeIIIParam_firstFundForm`
  - Eq. (`case3N`) & second fundamental form: `typeIIIParam_isUnitNormalAt_spacelike`,
    `typeIIIParam_secondFundForm_spacelike`
  - Eqs. (4.44)--(4.8): `typeIIIW`, `typeIIIParam_thirdFundLaplacianVec_spacelike`
  - Timelike branch (`k' < 0`, opposite sign in `III` and `Δ^{III}`):
    `typeIIIParam_isUnitNormalAt_timelike`, `typeIIIParam_thirdFundForm_timelike`,
    `typeIIIParam_thirdFundLaplacianVec_timelike`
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

private lemma contDiffOn_deriv2_diffAt {a b s : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) :
    DifferentiableAt ℝ (deriv (deriv k)) s := by
  have hk1 : ContDiffOn ℝ 2 (deriv k) (Set.Ioo a b) :=
    hk.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact contDiffOn_deriv_diffAt hk1 hs

/-- Lorentz--Minkowski squared norm of `typeIIIParam k ![s, θ]` under `lorentzMPPSign`:
`⟨x(s, θ), x(s, θ)⟩ = 4 s k(s)`. -/
theorem typeIIIParam_signedInner_self (k : ℝ → ℝ) (s θ : ℝ) :
    signedInner lorentzMPPSign (typeIIIParam k ![s, θ]) (typeIIIParam k ![s, θ]) =
      4 * s * k s := by
  rw [signedInner_lorentzMPPSign]
  simp only [typeIIIParam_zero, typeIIIParam_one, typeIIIParam_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma typeIIIParam_coordPartial_zero {k : ℝ → ℝ} {s : ℝ}
    (hk : DifferentiableAt ℝ k s) (θ : ℝ) :
    coordPartial 0 (typeIIIParam k) ![s, θ] =
      ![deriv k s - 1 - θ ^ 2, deriv k s + 1 - θ ^ 2, -2 * θ] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  match a with
  | 0 =>
    rw [show (fun t ↦ typeIIIParam k (Function.update ![s, θ] 0 t) 0) =
        fun t ↦ k t - t - t * θ ^ 2 by ext t; simp [typeIIIParam_zero, mul_comm]]
    exact ((hk.hasDerivAt.fun_sub (hasDerivAt_id' s)).fun_sub
      ((hasDerivAt_id' s).mul_const (θ ^ 2))).congr_deriv (by simp)
  | 1 =>
    rw [show (fun t ↦ typeIIIParam k (Function.update ![s, θ] 0 t) 1) =
        fun t ↦ k t + t - t * θ ^ 2 by ext t; simp [typeIIIParam_one, mul_comm]]
    exact ((hk.hasDerivAt.fun_add (hasDerivAt_id' s)).fun_sub
      ((hasDerivAt_id' s).mul_const (θ ^ 2))).congr_deriv (by simp)
  | 2 =>
    rw [show (fun t ↦ typeIIIParam k (Function.update ![s, θ] 0 t) 2) =
        fun t ↦ t * (-2 * θ) by ext t; simp [typeIIIParam_two]; ring]
    exact ((hasDerivAt_id' s).mul_const (-2 * θ)).congr_deriv (by simp)

private lemma typeIIIParam_coordPartial_one (k : ℝ → ℝ) (s θ : ℝ) :
    coordPartial 1 (typeIIIParam k) ![s, θ] = ![-2 * s * θ, -2 * s * θ, -2 * s] := by
  refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
  match a with
  | 0 =>
    rw [show (fun u ↦ typeIIIParam k (Function.update ![s, θ] 1 u) 0) =
        fun u ↦ k s - s - u ^ 2 * s by ext u; simp [typeIIIParam_zero]]
    exact ((hasDerivAt_const θ (k s - s)).fun_sub
      ((hasDerivAt_pow 2 θ).mul_const s)).congr_deriv (by simp; ring)
  | 1 =>
    rw [show (fun u ↦ typeIIIParam k (Function.update ![s, θ] 1 u) 1) =
        fun u ↦ k s + s - u ^ 2 * s by ext u; simp [typeIIIParam_one]]
    exact ((hasDerivAt_const θ (k s + s)).fun_sub
      ((hasDerivAt_pow 2 θ).mul_const s)).congr_deriv (by simp; ring)
  | 2 =>
    rw [show (fun u ↦ typeIIIParam k (Function.update ![s, θ] 1 u) 2) =
        fun u ↦ u * (-2 * s) by ext u; simp [typeIIIParam_two]; ring]
    exact ((hasDerivAt_id' θ).mul_const (-2 * s)).congr_deriv (by simp)

private lemma typeIIIParam_secondPartial_00 {a b s : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    secondPartial 0 0 (typeIIIParam k) ![s, θ] =
      ![deriv (deriv k) s, deriv (deriv k) s, 0] := by
  have hk1 := contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs
  have hev : (fun t ↦ coordPartial 0 (typeIIIParam k) (Function.update ![s, θ] 0 t)) =ᶠ[nhds s]
      fun t ↦ ![deriv k t - 1 - θ ^ 2, deriv k t + 1 - θ ^ 2, -2 * θ] := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [fin2_update_zero]
    exact typeIIIParam_coordPartial_zero (contDiffOn_diffAt hk (by norm_num) ht) θ
  refine HasDerivAt.secondPartial_eq ((hasDerivAt_pi.mpr fun c ↦ ?_).congr_of_eventuallyEq hev)
  match c with
  | 0 => simpa using (hk1.hasDerivAt.sub_const 1).sub_const (θ ^ 2)
  | 1 => simpa using (hk1.hasDerivAt.add_const 1).sub_const (θ ^ 2)
  | 2 => simpa using hasDerivAt_const s (-2 * θ)

private lemma typeIIIParam_secondPartial_01 (k : ℝ → ℝ) (s θ : ℝ) :
    secondPartial 0 1 (typeIIIParam k) ![s, θ] = ![-2 * θ, -2 * θ, -2] := by
  have heq : (fun t ↦ coordPartial 1 (typeIIIParam k) (Function.update ![s, θ] 0 t)) =
      fun t ↦ ![t * (-2 * θ), t * (-2 * θ), t * (-2 : ℝ)] := by
    ext t c; rw [fin2_update_zero, typeIIIParam_coordPartial_one]; fin_cases c <;> simp <;> ring
  refine HasDerivAt.secondPartial_eq <| by
    rw [heq]; refine hasDerivAt_pi.mpr fun c ↦ ?_; match c with
    | 0 => simpa using ((hasDerivAt_id' s).mul_const (-2 * θ)).congr_deriv (by simp)
    | 1 => simpa using ((hasDerivAt_id' s).mul_const (-2 * θ)).congr_deriv (by simp)
    | 2 => simpa using ((hasDerivAt_id' s).mul_const (-2 : ℝ)).congr_deriv (by simp)

private lemma typeIIIParam_secondPartial_10 {a b s : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    secondPartial 1 0 (typeIIIParam k) ![s, θ] = ![-2 * θ, -2 * θ, -2] := by
  have hk0 := contDiffOn_diffAt hk (by norm_num) hs
  have heq : (fun u ↦ coordPartial 0 (typeIIIParam k) (Function.update ![s, θ] 1 u)) =
      fun u ↦ ![(deriv k s - 1) - u ^ 2, (deriv k s + 1) - u ^ 2, u * (-2 : ℝ)] := by
    ext u c; rw [fin2_update_one, typeIIIParam_coordPartial_zero hk0]; fin_cases c <;> simp; ring
  refine HasDerivAt.secondPartial_eq <| by
    rw [heq]; refine hasDerivAt_pi.mpr fun c ↦ ?_; match c with
    | 0 => simpa using (hasDerivAt_const θ (deriv k s - 1)).fun_sub (hasDerivAt_pow 2 θ)
    | 1 => simpa using (hasDerivAt_const θ (deriv k s + 1)).fun_sub (hasDerivAt_pow 2 θ)
    | 2 => simpa using ((hasDerivAt_id' θ).mul_const (-2 : ℝ)).congr_deriv (by simp)

private lemma typeIIIParam_secondPartial_11 (k : ℝ → ℝ) (s θ : ℝ) :
    secondPartial 1 1 (typeIIIParam k) ![s, θ] = ![-2 * s, -2 * s, 0] := by
  have heq : (fun u ↦ coordPartial 1 (typeIIIParam k) (Function.update ![s, θ] 1 u)) =
      fun u ↦ ![u * (-2 * s), u * (-2 * s), -2 * s] := by
    ext u c; rw [fin2_update_one, typeIIIParam_coordPartial_one]; fin_cases c <;> simp <;> ring
  refine HasDerivAt.secondPartial_eq <| by
    rw [heq]; refine hasDerivAt_pi.mpr fun c ↦ ?_; match c with
    | 0 => simpa using ((hasDerivAt_id' θ).mul_const (-2 * s)).congr_deriv (by simp)
    | 1 => simpa using ((hasDerivAt_id' θ).mul_const (-2 * s)).congr_deriv (by simp)
    | 2 => simpa using hasDerivAt_const θ (-2 * s)

/-- First fundamental form of `typeIIIParam k` under `lorentzMPPSign`:
`I = diag(4 k'(s), 4 s²)`. -/
theorem typeIIIParam_firstFundForm {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    firstFundForm lorentzMPPSign (typeIIIParam k) ![s, θ] =
      Matrix.diagonal ![4 * deriv k s, 4 * s ^ 2] := by
  have h0 := typeIIIParam_coordPartial_zero (contDiffOn_diffAt hk (by norm_num) hs) θ
  have h1 := typeIIIParam_coordPartial_one k s θ
  ext i j
  rw [firstFundForm_apply, signedInner_lorentzMPPSign]
  fin_cases i <;> fin_cases j <;> simp [h0, h1] <;> ring

private noncomputable def typeIIINormalVec (σ : ℝ) (r : ℝ → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(y 1 ^ 2 + 1) / (2 * r (y 0)) + σ * (r (y 0) / 2),
    (y 1 ^ 2 - 1) / (2 * r (y 0)) + σ * (r (y 0) / 2),
    y 1 / r (y 0)]

private lemma typeIIISpacelikeNormal_eq_vec (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIISpacelikeNormal k y =
      typeIIINormalVec 1 (fun t ↦ Real.sqrt (deriv k t)) y := by
  ext i; rw [typeIIISpacelikeNormal_def, typeIIINormalVec]; fin_cases i <;> simp [one_mul]

private lemma typeIIITimelikeNormal_eq_vec (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    typeIIITimelikeNormal k y =
      typeIIINormalVec (-1) (fun t ↦ Real.sqrt (-deriv k t)) y := by
  ext i; rw [typeIIITimelikeNormal_def, typeIIINormalVec]; fin_cases i <;> simp [sub_eq_add_neg]

private lemma typeIIINormal_signedInner_core (σ : ℝ) (r : ℝ → ℝ)
    (hσ : σ = 1 ∨ σ = -1) {s : ℝ} (hr0 : r s ≠ 0) (θ : ℝ) :
    signedInner lorentzMPPSign (typeIIINormalVec σ r ![s, θ]) (typeIIINormalVec σ r ![s, θ]) =
      -σ := by
  rw [signedInner_lorentzMPPSign]
  simp only [typeIIINormalVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rcases hσ with rfl | rfl <;> field_simp [hr0] <;> ring

private lemma typeIIINormal_signedInner {σ : ℝ} {k : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) {s : ℝ} (hk' : 0 < σ * deriv k s) (θ : ℝ) :
    signedInner lorentzMPPSign (typeIIINormal k ![s, θ]) (typeIIINormal k ![s, θ]) = -σ := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hk' ⊢
    rw [typeIIINormal_eq_spacelike (y := ![s, θ]) hk', typeIIISpacelikeNormal_eq_vec]
    exact typeIIINormal_signedInner_core 1 (fun t ↦ Real.sqrt (deriv k t)) (Or.inl rfl)
      (ne_of_gt (Real.sqrt_pos.mpr hk')) θ
  · have hneg : deriv k s < 0 := by linarith
    simp only [neg_one_mul] at hk' ⊢
    rw [typeIIINormal_eq_timelike (y := ![s, θ]) hneg, typeIIITimelikeNormal_eq_vec]
    exact typeIIINormal_signedInner_core (-1) (fun t ↦ Real.sqrt (-deriv k t)) (Or.inr rfl)
      (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hneg))) θ

private lemma typeIIIParam_isUnitNormalAt_core (σ : ℝ) (r k : ℝ → ℝ)
    (hσ : σ = 1 ∨ σ = -1) {a b s : ℝ} (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hs : s ∈ Set.Ioo a b) (hr0 : r s ≠ 0) (hrsq : r s ^ 2 = σ * deriv k s) (θ : ℝ) :
    IsUnitNormalAt lorentzMPPSign (typeIIIParam k) (typeIIINormalVec σ r) ![s, θ] := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [typeIIINormal_signedInner_core σ r hσ hr0 θ]; rcases hσ with rfl | rfl <;> norm_num
  · have h0 := typeIIIParam_coordPartial_zero (contDiffOn_diffAt hk (by norm_num) hs) θ
    have h1 := typeIIIParam_coordPartial_one k s θ
    rw [signedInner_lorentzMPPSign]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, h0, typeIIINormalVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rcases hσ with rfl | rfl
      · rw [show deriv k s = r s ^ 2 by linarith]; field_simp [hr0]; ring
      · rw [show deriv k s = -r s ^ 2 by linarith]; field_simp [hr0]; ring
    · simp only [Fin.mk_one, Fin.isValue, h1, typeIIINormalVec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hr0]; ring

private lemma typeIIIParam_secondFundForm_core (σ : ℝ) (r k : ℝ → ℝ)
    {a b s : ℝ} (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b)
    (hr0 : r s ≠ 0) (θ : ℝ) :
    secondFundForm lorentzMPPSign (typeIIIParam k) (typeIIINormalVec σ r) ![s, θ] =
      Matrix.diagonal ![-deriv (deriv k) s / r s, 2 * s / r s] := by
  have h00 := typeIIIParam_secondPartial_00 hk hs θ
  have h01 := typeIIIParam_secondPartial_01 k s θ
  have h10 := typeIIIParam_secondPartial_10 hk hs θ
  have h11 := typeIIIParam_secondPartial_11 k s θ
  ext i j
  rw [secondFundForm_apply, signedInner_lorentzMPPSign]
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, typeIIINormalVec] <;>
    field_simp [hr0] <;> ring

private lemma typeIIIParam_thirdFundForm_core (σ : ℝ) (r k : ℝ → ℝ)
    (hσ : σ = 1 ∨ σ = -1) {a b s : ℝ} (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hs : s ∈ Set.Ioo a b) (hr0 : r s ≠ 0) (hrsq : r s ^ 2 = σ * deriv k s)
    (hdr : HasDerivAt r (σ * deriv (deriv k) s / (2 * r s)) s) (θ : ℝ) :
    thirdFundForm lorentzMPPSign (typeIIINormalVec σ r) ![s, θ] =
      Matrix.diagonal
        ![σ * (deriv (deriv k) s ^ 2 / (4 * deriv k s ^ 2)), σ * (1 / deriv k s)] := by
  set r' := σ * deriv (deriv k) s / (2 * r s)
  have _ := hk; have _ := hs
  have hn0 : coordPartial 0 (typeIIINormalVec σ r) ![s, θ] =
      ![-(θ ^ 2 + 1) * r' / (2 * r s ^ 2) + σ * (r' / 2),
        -(θ ^ 2 - 1) * r' / (2 * r s ^ 2) + σ * (r' / 2), -θ * r' / r s ^ 2] := by
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun c ↦ ?_)
    match c with
    | 0 =>
      rw [show (fun t ↦ typeIIINormalVec σ r (Function.update ![s, θ] 0 t) 0) =
          fun t ↦ (θ ^ 2 + 1) / (2 * r t) + σ * (r t / 2) by ext t; simp [typeIIINormalVec]]
      exact (((hasDerivAt_const s (θ ^ 2 + 1)).fun_div (hdr.const_mul 2)
        (mul_ne_zero two_ne_zero hr0)).fun_add ((hdr.div_const 2).const_mul σ)).congr_deriv
        (by simp; ring)
    | 1 =>
      rw [show (fun t ↦ typeIIINormalVec σ r (Function.update ![s, θ] 0 t) 1) =
          fun t ↦ (θ ^ 2 - 1) / (2 * r t) + σ * (r t / 2) by ext t; simp [typeIIINormalVec]]
      exact (((hasDerivAt_const s (θ ^ 2 - 1)).fun_div (hdr.const_mul 2)
        (mul_ne_zero two_ne_zero hr0)).fun_add ((hdr.div_const 2).const_mul σ)).congr_deriv
        (by simp; ring)
    | 2 =>
      rw [show (fun t ↦ typeIIINormalVec σ r (Function.update ![s, θ] 0 t) 2) =
          fun t ↦ θ / r t by ext t; simp [typeIIINormalVec]]
      exact ((hasDerivAt_const s θ).fun_div hdr hr0).congr_deriv (by simp)
  have hn1 : coordPartial 1 (typeIIINormalVec σ r) ![s, θ] = ![θ / r s, θ / r s, 1 / r s] := by
    have heq : (fun u ↦ typeIIINormalVec σ r (Function.update ![s, θ] 1 u)) =
        fun u ↦ ![(u ^ 2 + 1) / (2 * r s) + σ * (r s / 2),
          (u ^ 2 - 1) / (2 * r s) + σ * (r s / 2), u / r s] := by
      ext u c; fin_cases c <;> simp [typeIIINormalVec]
    refine HasDerivAt.coordPartial_eq <| by
      rw [heq]; refine hasDerivAt_pi.mpr fun c ↦ ?_; match c with
      | 0 => simpa using ((((hasDerivAt_pow 2 θ).add_const 1).div_const (2 * r s)).add_const
          (σ * (r s / 2))).congr_deriv (by simp; ring)
      | 1 => simpa using ((((hasDerivAt_pow 2 θ).sub_const 1).div_const (2 * r s)).add_const
          (σ * (r s / 2))).congr_deriv (by simp; ring)
      | 2 => simpa using ((hasDerivAt_id' θ).div_const (r s)).congr_deriv (by simp)
  ext i j
  rw [thirdFundForm_apply, signedInner_lorentzMPPSign]
  fin_cases i <;> fin_cases j <;> simp only [hn0, hn1, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  · dsimp only [r']
    rcases hσ with rfl | rfl
    · rw [show deriv k s = r s ^ 2 by linarith]; field_simp [hr0]; ring
    · rw [show deriv k s = -r s ^ 2 by linarith]; field_simp [hr0]; ring
  · field_simp [hr0]; ring
  · field_simp [hr0]; ring
  · rcases hσ with rfl | rfl
    · rw [show deriv k s = r s ^ 2 by linarith]; field_simp [hr0]; ring
    · rw [show deriv k s = -r s ^ 2 by linarith]; field_simp [hr0]; ring

private lemma typeIIINormal_eventually_spacelike {a b s : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) (hkpos : 0 < deriv k s)
    (θ : ℝ) :
    typeIIINormal k =ᶠ[nhds ![s, θ]] typeIIISpacelikeNormal k := by
  have hk1_cont := (contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs).continuousAt
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (hk1_cont.eventually (lt_mem_nhds hkpos))] with y hy
  exact typeIIINormal_eq_spacelike hy

private lemma typeIIINormal_eventually_timelike {a b s : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b) (hkneg : deriv k s < 0)
    (θ : ℝ) :
    typeIIINormal k =ᶠ[nhds ![s, θ]] typeIIITimelikeNormal k := by
  have hk1_cont := (contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs).continuousAt
  filter_upwards [(continuous_apply 0).continuousAt.eventually
    (hk1_cont.eventually (gt_mem_nhds hkneg))] with y hy
  exact typeIIINormal_eq_timelike hy

/-- `typeIIISpacelikeNormal k` is a unit timelike normal (`⟨N, N⟩ = -1`) to `typeIIIParam k`
when `k'(s) > 0`. -/
theorem typeIIIParam_isUnitNormalAt_spacelike {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hkpos : 0 < deriv k s) (θ : ℝ) :
    IsUnitNormalAt lorentzMPPSign (typeIIIParam k) (typeIIISpacelikeNormal k) ![s, θ] := by
  rw [show typeIIISpacelikeNormal k = typeIIINormalVec 1 (fun t ↦ Real.sqrt (deriv k t)) from
    funext (typeIIISpacelikeNormal_eq_vec k)]
  exact typeIIIParam_isUnitNormalAt_core 1 (fun t ↦ Real.sqrt (deriv k t)) k (Or.inl rfl) hk hs
    (ne_of_gt (Real.sqrt_pos.mpr hkpos)) (by simp [Real.sq_sqrt (le_of_lt hkpos)]) θ

/-- `typeIIITimelikeNormal k` is a unit spacelike normal (`⟨N, N⟩ = +1`) to `typeIIIParam k`
when `k'(s) < 0`. -/
theorem typeIIIParam_isUnitNormalAt_timelike {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hkneg : deriv k s < 0) (θ : ℝ) :
    IsUnitNormalAt lorentzMPPSign (typeIIIParam k) (typeIIITimelikeNormal k) ![s, θ] := by
  rw [show typeIIITimelikeNormal k = typeIIINormalVec (-1) (fun t ↦ Real.sqrt (-deriv k t)) from
    funext (typeIIITimelikeNormal_eq_vec k)]
  exact typeIIIParam_isUnitNormalAt_core (-1) (fun t ↦ Real.sqrt (-deriv k t)) k (Or.inr rfl)
    hk hs (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hkneg)))
    (by simp [Real.sq_sqrt (neg_nonneg.mpr (le_of_lt hkneg))]) θ

/-- `typeIIINormal k` is a unit normal to `typeIIIParam k` whenever `k'(s) ≠ 0`. -/
theorem typeIIIParam_isUnitNormalAt {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hk'0 : deriv k s ≠ 0) (θ : ℝ) :
    IsUnitNormalAt lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![s, θ] := by
  rcases lt_or_gt_of_ne hk'0 with hneg | hpos
  · rw [isUnitNormalAt_iff, typeIIINormal_eq_timelike (y := ![s, θ]) hneg]
    exact isUnitNormalAt_iff.mp (typeIIIParam_isUnitNormalAt_timelike hk hs hneg θ)
  · rw [isUnitNormalAt_iff, typeIIINormal_eq_spacelike (y := ![s, θ]) hpos]
    exact isUnitNormalAt_iff.mp (typeIIIParam_isUnitNormalAt_spacelike hk hs hpos θ)

/-- Second fundamental form of `typeIIIParam k` relative to `typeIIISpacelikeNormal k` (`k' > 0`):
`II = diag(-k''(s) / √(k'(s)), 2 s / √(k'(s)))`. -/
theorem typeIIIParam_secondFundForm_spacelike {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hkpos : 0 < deriv k s) (θ : ℝ) :
    secondFundForm lorentzMPPSign (typeIIIParam k) (typeIIISpacelikeNormal k) ![s, θ] =
      Matrix.diagonal ![-deriv (deriv k) s / Real.sqrt (deriv k s),
        2 * s / Real.sqrt (deriv k s)] := by
  rw [show typeIIISpacelikeNormal k = typeIIINormalVec 1 (fun t ↦ Real.sqrt (deriv k t)) from
    funext (typeIIISpacelikeNormal_eq_vec k)]
  exact typeIIIParam_secondFundForm_core 1 (fun t ↦ Real.sqrt (deriv k t)) k hk hs
    (ne_of_gt (Real.sqrt_pos.mpr hkpos)) θ

/-- Second fundamental form of `typeIIIParam k` relative to `typeIIITimelikeNormal k` (`k' < 0`):
`II = diag(-k''(s) / √(-k'(s)), 2 s / √(-k'(s)))`. -/
theorem typeIIIParam_secondFundForm_timelike {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hkneg : deriv k s < 0) (θ : ℝ) :
    secondFundForm lorentzMPPSign (typeIIIParam k) (typeIIITimelikeNormal k) ![s, θ] =
      Matrix.diagonal ![-deriv (deriv k) s / Real.sqrt (-deriv k s),
        2 * s / Real.sqrt (-deriv k s)] := by
  rw [show typeIIITimelikeNormal k = typeIIINormalVec (-1) (fun t ↦ Real.sqrt (-deriv k t)) from
    funext (typeIIITimelikeNormal_eq_vec k)]
  exact typeIIIParam_secondFundForm_core (-1) (fun t ↦ Real.sqrt (-deriv k t)) k hk hs
    (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hkneg))) θ

/-- Unified second fundamental form of `typeIIIParam k` relative to `typeIIINormal k` for
`0 < σ * deriv k s` (`σ = 1` or `σ = -1`). -/
theorem typeIIIParam_secondFundForm {a b σ : ℝ} {k : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hk' : 0 < σ * deriv k s) (θ : ℝ) :
    secondFundForm lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![s, θ] =
      Matrix.diagonal ![-deriv (deriv k) s / Real.sqrt (σ * deriv k s),
        2 * s / Real.sqrt (σ * deriv k s)] := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hk' ⊢
    rw [secondFundForm_def, typeIIINormal_eq_spacelike (y := ![s, θ]) hk']
    exact typeIIIParam_secondFundForm_spacelike hk hs hk' θ
  · have hneg : deriv k s < 0 := by linarith
    simp only [neg_one_mul] at hk' ⊢
    rw [secondFundForm_def, typeIIINormal_eq_timelike (y := ![s, θ]) hneg]
    exact typeIIIParam_secondFundForm_timelike hk hs hneg θ

/-- Non-parabolicity of `typeIIIParam k` on `paramRect (Set.Ioo a b) J` forces
`s ≠ 0`, `k'(s) ≠ 0`, and `k''(s) ≠ 0` everywhere on `(a, b)`. -/
theorem typeIIIParam_nonparabolic_ne_zero {a b : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, s ≠ 0 ∧ deriv k s ≠ 0 ∧ deriv (deriv k) s ≠ 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  intro s hs
  obtain ⟨hnd, _, hK⟩ :=
    (isNonParabolicOn_iff.mp hnp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
  have hdetI : (firstFundForm lorentzMPPSign (typeIIIParam k) ![s, θ₀]).det =
      16 * deriv k s * s ^ 2 := by
    rw [typeIIIParam_firstFundForm hk hs θ₀, Matrix.det_diagonal, Fin.prod_univ_two]; simp; ring
  have hs0 : s ≠ 0 := fun h0 ↦ isNonDegenerateAt_iff.mp hnd (by rw [hdetI, h0]; ring)
  have hk'0 : deriv k s ≠ 0 := fun h0 ↦ isNonDegenerateAt_iff.mp hnd (by rw [hdetI, h0]; ring)
  have hk''0 : deriv (deriv k) s ≠ 0 := by
    intro h0; apply hK; rw [gaussCurv_def]
    rcases lt_or_gt_of_ne hk'0 with hneg | hpos
    · rw [typeIIIParam_secondFundForm (Or.inr rfl) hk hs (by linarith) θ₀,
        Matrix.det_diagonal, Fin.prod_univ_two]; simp [h0]
    · rw [typeIIIParam_secondFundForm (Or.inl rfl) hk hs (by linarith) θ₀,
        Matrix.det_diagonal, Fin.prod_univ_two]; simp [h0]
  exact ⟨hs0, hk'0, hk''0⟩

/-- On a connected interval `(a, b)`, a non-parabolic `typeIIIParam k` has either `k' > 0`
everywhere or `k' < 0` everywhere. -/
theorem typeIIIParam_nonparabolic_sign {a b : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J)) :
    (∀ s ∈ Set.Ioo a b, 0 < deriv k s) ∨ (∀ s ∈ Set.Ioo a b, deriv k s < 0) := by
  have hk1 : ContDiffOn ℝ 2 (deriv k) (Set.Ioo a b) :=
    hk.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hne := typeIIIParam_nonparabolic_ne_zero hJne hk hnp
  by_cases hI : (Set.Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hI
    have hconn : IsPreconnected (deriv k '' Set.Ioo a b) :=
      isPreconnected_Ioo.image (deriv k) hk1.continuousOn
    rcases lt_or_gt_of_ne (hne s₀ hs₀).2.1 with hneg | hpos
    · right; intro s hs; by_contra hge; push Not at hge
      rcases hconn.ordConnected.out ⟨s₀, hs₀, rfl⟩ ⟨s, hs, rfl⟩ ⟨le_of_lt hneg, hge⟩ with
        ⟨u, hu, hu0⟩
      exact (hne u hu).2.1 hu0
    · left; intro s hs; by_contra hle; push Not at hle
      rcases hconn.ordConnected.out ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩ ⟨hle, le_of_lt hpos⟩ with
        ⟨u, hu, hu0⟩
      exact (hne u hu).2.1 hu0
  · left; intro s hs; exact False.elim (hI ⟨s, hs⟩)

/-- Existence of a uniform causal sign `σ ∈ {1, -1}` with `0 < σ * k'(s)` on `(a, b)`. -/
theorem typeIIIParam_nonparabolic_sigma {a b : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hJne : J.Nonempty) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s ∈ Set.Ioo a b, 0 < σ * deriv k s := by
  rcases typeIIIParam_nonparabolic_sign hJne hk hnp with hpos | hneg
  · exact ⟨1, Or.inl rfl, fun s hs ↦ by simpa using hpos s hs⟩
  · exact ⟨-1, Or.inr rfl, fun s hs ↦ by linarith [hneg s hs]⟩

/-- Explicit Gaussian curvature `K` and mean curvature `H` of `typeIIIParam k` relative to
`typeIIINormal k` for `0 < σ * k'(s)` (`σ = 1` or `σ = -1`). -/
theorem typeIIIParam_curvatures {a b σ : ℝ} {k : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hs0 : s ≠ 0) (hk' : 0 < σ * deriv k s) (θ : ℝ) :
    gaussCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![s, θ] =
      deriv (deriv k) s / (8 * s * deriv k s ^ 2) ∧
    meanCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![s, θ] =
      (s * deriv (deriv k) s - 2 * deriv k s) /
        (8 * s * (σ * deriv k s) * Real.sqrt (σ * deriv k s)) := by
  have hk'0 : deriv k s ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk'; exact lt_irrefl 0 hk'
  set r := Real.sqrt (σ * deriv k s)
  have hr0 : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk')
  have hrsq : r ^ 2 = σ * deriv k s := Real.sq_sqrt (le_of_lt hk')
  have hI := typeIIIParam_firstFundForm hk hs θ
  have hII := typeIIIParam_secondFundForm hσ hk hs hk' θ
  have hdetI : (firstFundForm lorentzMPPSign (typeIIIParam k) ![s, θ]).det =
      16 * deriv k s * s ^ 2 := by
    rw [hI, Matrix.det_diagonal, Fin.prod_univ_two]; simp; ring
  have hdetI0 : (firstFundForm lorentzMPPSign (typeIIIParam k) ![s, θ]).det ≠ 0 := by
    rw [hdetI]; exact mul_ne_zero (mul_ne_zero (by norm_num) hk'0) (pow_ne_zero 2 hs0)
  have hnn := typeIIINormal_signedInner hσ hk' θ
  have hS : shapeOp lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![s, θ] =
      Matrix.diagonal ![-deriv (deriv k) s / (4 * deriv k s * r), 1 / (2 * s * r)] := by
    refine shapeOp_eq_of_mul hdetI0 ?_
    rw [hI, hII, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> dsimp only [r]
    · field_simp [hk'0, show Real.sqrt (σ * deriv k s) ≠ 0 from hr0]
    · field_simp [hs0, show Real.sqrt (σ * deriv k s) ≠ 0 from hr0]; ring
  refine ⟨?_, ?_⟩
  · rw [gaussCurv_def, hnn, hII, hdetI, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change -σ * ((-deriv (deriv k) s / r) * (2 * s / r)) / (16 * deriv k s * s ^ 2) = _
    field_simp [hr0, hs0, hk'0]; rw [hrsq]; rcases hσ with rfl | rfl <;> ring
  · rw [meanCurv_def, hnn, hS, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    change -σ * (-deriv (deriv k) s / (4 * deriv k s * r) + 1 / (2 * s * r)) / 2 =
      (s * deriv (deriv k) s - 2 * deriv k s) / (8 * s * (σ * deriv k s) * r)
    rcases hσ with rfl | rfl <;> field_simp [hk'0, hs0, hr0] <;> ring

/-- Characterization of minimality (`H = 0`) for non-degenerate `typeIIIParam k`:
`H = 0 ↔ s k''(s) - 2 k'(s) = 0`. -/
theorem typeIIIParam_meanCurv_eq_zero_iff {a b σ : ℝ} {k : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hs0 : s ≠ 0) (hk' : 0 < σ * deriv k s) (θ : ℝ) :
    meanCurv lorentzMPPSign (typeIIIParam k) (typeIIINormal k) ![s, θ] = 0 ↔
      s * deriv (deriv k) s - 2 * deriv k s = 0 := by
  rw [(typeIIIParam_curvatures hσ hk hs hs0 hk' θ).2, div_eq_zero_iff]
  have hden : 8 * s * (σ * deriv k s) * Real.sqrt (σ * deriv k s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (ne_of_gt hk'))
      (ne_of_gt (Real.sqrt_pos.mpr hk'))
  simp [hden]

/-- Third fundamental form of `typeIIIParam k` on the spacelike branch (`k' > 0`):
`III = diag(k''(s)² / (4 k'(s)²), 1 / k'(s))`. -/
theorem typeIIIParam_thirdFundForm_spacelike {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hkpos : 0 < deriv k s) (θ : ℝ) :
    thirdFundForm lorentzMPPSign (typeIIISpacelikeNormal k) ![s, θ] =
      Matrix.diagonal ![deriv (deriv k) s ^ 2 / (4 * deriv k s ^ 2), 1 / deriv k s] := by
  rw [show typeIIISpacelikeNormal k = typeIIINormalVec 1 (fun t ↦ Real.sqrt (deriv k t)) from
    funext (typeIIISpacelikeNormal_eq_vec k)]
  have hdr : HasDerivAt (fun t ↦ Real.sqrt (deriv k t))
      (1 * deriv (deriv k) s / (2 * Real.sqrt (deriv k s))) s := by
    simpa [one_mul] using
      (contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs).hasDerivAt.sqrt (ne_of_gt hkpos)
  simpa [one_mul] using typeIIIParam_thirdFundForm_core 1 (fun t ↦ Real.sqrt (deriv k t)) k
    (Or.inl rfl) hk hs (ne_of_gt (Real.sqrt_pos.mpr hkpos))
    (by simp [Real.sq_sqrt (le_of_lt hkpos)]) hdr θ

/-- Third fundamental form of `typeIIIParam k` on the timelike branch (`k' < 0`):
`III = -diag(k''(s)² / (4 k'(s)²), 1 / k'(s))`. -/
theorem typeIIIParam_thirdFundForm_timelike {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hkneg : deriv k s < 0) (θ : ℝ) :
    thirdFundForm lorentzMPPSign (typeIIITimelikeNormal k) ![s, θ] =
      Matrix.diagonal ![-(deriv (deriv k) s ^ 2 / (4 * deriv k s ^ 2)), -(1 / deriv k s)] := by
  rw [show typeIIITimelikeNormal k = typeIIINormalVec (-1) (fun t ↦ Real.sqrt (-deriv k t)) from
    funext (typeIIITimelikeNormal_eq_vec k)]
  have hdr : HasDerivAt (fun t ↦ Real.sqrt (-deriv k t))
      ((-1) * deriv (deriv k) s / (2 * Real.sqrt (-deriv k s))) s :=
    (((contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs).hasDerivAt.fun_neg).sqrt
      (neg_ne_zero.mpr (ne_of_lt hkneg))).congr_deriv (by ring)
  simpa [neg_one_mul] using typeIIIParam_thirdFundForm_core (-1)
    (fun t ↦ Real.sqrt (-deriv k t)) k (Or.inr rfl) hk hs
    (ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hkneg)))
    (by simp [Real.sq_sqrt (neg_nonneg.mpr (le_of_lt hkneg))]) hdr θ

/-- Unified third fundamental form of `typeIIIParam k` relative to `typeIIINormal k` for
`0 < σ * k'(s)` (`σ = 1` or `σ = -1`). -/
theorem typeIIIParam_thirdFundForm {a b σ : ℝ} {k : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hk' : 0 < σ * deriv k s) (θ : ℝ) :
    thirdFundForm lorentzMPPSign (typeIIINormal k) ![s, θ] =
      Matrix.diagonal
        ![σ * (deriv (deriv k) s ^ 2 / (4 * deriv k s ^ 2)), σ * (1 / deriv k s)] := by
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hk' ⊢
    rw [thirdFundForm_congr_of_nhds (typeIIINormal_eventually_spacelike hk hs hk' θ)]
    exact typeIIIParam_thirdFundForm_spacelike hk hs hk' θ
  · have hneg : deriv k s < 0 := by linarith
    rw [thirdFundForm_congr_of_nhds (typeIIINormal_eventually_timelike hk hs hneg θ),
      typeIIIParam_thirdFundForm_timelike hk hs hneg θ]
    congr 1; ext i; fin_cases i <;> simp

/-- Auxiliary coefficient `W(s) = 2 k'(s) (2 k'(s) k'''(s) - k''(s)²) / k''(s)³` appearing in the
third-fundamental-form Beltrami--Laplace operator `(4.44)` of `typeIIIParam k`. -/
noncomputable def typeIIIW (k : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * deriv k s * (2 * deriv k s * deriv (deriv (deriv k)) s - deriv (deriv k) s ^ 2) /
    deriv (deriv k) s ^ 3

theorem typeIIIW_def (k : ℝ → ℝ) (s : ℝ) :
    typeIIIW k s =
      2 * deriv k s * (2 * deriv k s * deriv (deriv (deriv k)) s - deriv (deriv k) s ^ 2) /
        deriv (deriv k) s ^ 3 := by rfl

private noncomputable def typeIIIMetricBase (k : ℝ → ℝ) (y : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![deriv (deriv k) (y 0) ^ 2 / (4 * deriv k (y 0) ^ 2), 1 / deriv k (y 0)]

private lemma typeIIIParam_thirdFundForm_eventually {a b σ s : ℝ} {k : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) (hs : s ∈ Set.Ioo a b)
    (hk' : 0 < σ * deriv k s) (θ : ℝ) :
    thirdFundForm lorentzMPPSign (typeIIINormal k) =ᶠ[nhds ![s, θ]]
      fun y ↦ σ • typeIIIMetricBase k y := by
  have hk1_cont := (contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs).continuousAt
  have hev_s : ∀ᶠ t in nhds s, t ∈ Set.Ioo a b ∧ 0 < σ * deriv k t :=
    Filter.inter_mem (isOpen_Ioo.mem_nhds hs) ((hk1_cont.const_mul σ).eventually (lt_mem_nhds hk'))
  filter_upwards [(continuous_apply 0).continuousAt.eventually hev_s] with y hy
  rw [← fin2_eta y, typeIIIParam_thirdFundForm hσ hk hy.1 hy.2 (y 1)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [typeIIIMetricBase]

private lemma typeIIIParam_thirdFundLaplacianVec_base {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hk'0 : deriv k s ≠ 0) (hk'' : deriv (deriv k) s ≠ 0) (θ : ℝ) :
    let W := typeIIIW k s
    coordBeltramiLaplacian (typeIIIMetricBase k) (fun y ↦ typeIIIParam k y 0) ![s, θ] =
      W * (deriv k s - 1 - θ ^ 2) - 4 * deriv k s ^ 2 / deriv (deriv k) s + 2 * s * deriv k s ∧
    coordBeltramiLaplacian (typeIIIMetricBase k) (fun y ↦ typeIIIParam k y 1) ![s, θ] =
      W * (deriv k s + 1 - θ ^ 2) - 4 * deriv k s ^ 2 / deriv (deriv k) s + 2 * s * deriv k s ∧
    coordBeltramiLaplacian (typeIIIMetricBase k) (fun y ↦ typeIIIParam k y 2) ![s, θ] =
      -2 * W * θ := by
  have hk1_at := contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs
  have hk2_at := contDiffOn_deriv2_diffAt hk hs
  let a₀ : ℝ → ℝ := fun t ↦ deriv (deriv k) t ^ 2 / (4 * deriv k t ^ 2)
  let b₀ : ℝ → ℝ := fun t ↦ 1 / deriv k t
  have ha_d : HasDerivAt a₀
      ((2 * deriv (deriv k) s * deriv (deriv (deriv k)) s * (4 * deriv k s ^ 2) -
        deriv (deriv k) s ^ 2 * (8 * deriv k s * deriv (deriv k) s)) /
        (4 * deriv k s ^ 2) ^ 2) s := by
    have hnum : HasDerivAt (fun t ↦ deriv (deriv k) t ^ 2)
        (2 * deriv (deriv k) s * deriv (deriv (deriv k)) s) s := by
      simpa using hk2_at.hasDerivAt.fun_pow 2
    have hden : HasDerivAt (fun t ↦ 4 * deriv k t ^ 2) (8 * deriv k s * deriv (deriv k) s) s :=
      ((hk1_at.hasDerivAt.fun_pow 2).const_mul 4).congr_deriv (by ring)
    exact hnum.fun_div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk'0))
  have hb_d : HasDerivAt b₀ (-deriv (deriv k) s / deriv k s ^ 2) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_div hk1_at.hasDerivAt hk'0).congr_deriv (by ring)
  have ha0 : a₀ s ≠ 0 := div_ne_zero (pow_ne_zero 2 hk'')
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk'0))
  have hb0 : b₀ s ≠ 0 := div_ne_zero one_ne_zero hk'0
  have hg_ev : typeIIIMetricBase k =ᶠ[nhds ![s, θ]]
      fun y ↦ Matrix.diagonal ![a₀ (y 0), b₀ (y 0)] := Filter.Eventually.of_forall fun _ ↦ rfl
  have h00_x : ∀ sgn : ℝ,
      let p : (Fin 2 → ℝ) → ℝ := fun y ↦ k (y 0) + sgn * y 0 - y 1 ^ 2 * y 0
      coordBeltramiLaplacian (typeIIIMetricBase k) p ![s, θ] =
        typeIIIW k s * (deriv k s + sgn - θ ^ 2) -
          4 * deriv k s ^ 2 / deriv (deriv k) s + 2 * s * deriv k s := by
    intro sgn p
    have hp0_ev : (fun t ↦ coordPartialScalar 0 p ![t, θ]) =ᶠ[nhds s]
        fun t ↦ deriv k t + sgn - θ ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      refine HasDerivAt.coordPartialScalar_eq ?_
      rw [show (fun r ↦ p (Function.update ![t, θ] 0 r)) = fun r ↦ k r + r * sgn - r * θ ^ 2 by
        ext r; simp [p]; ring]
      exact (((contDiffOn_diffAt hk (by norm_num) ht).hasDerivAt.fun_add
        ((hasDerivAt_id' t).mul_const sgn)).fun_sub
        ((hasDerivAt_id' t).mul_const (θ ^ 2))).congr_deriv (by simp)
    have hp0_at : coordPartialScalar 0 p ![s, θ] = deriv k s + sgn - θ ^ 2 := hp0_ev.self_of_nhds
    have hp0_d : HasDerivAt (fun t ↦ coordPartialScalar 0 p ![t, θ]) (deriv (deriv k) s) s :=
      ((hk1_at.hasDerivAt.add_const sgn).sub_const (θ ^ 2)).congr_of_eventuallyEq hp0_ev
    have hp00 : coordPartialScalar 0 (coordPartialScalar 0 p) ![s, θ] = deriv (deriv k) s := by
      simpa [coordPartialScalar_def, fin2_update_zero] using hp0_d.deriv
    have hp1_eq : (fun u ↦ coordPartialScalar 1 p ![s, u]) = fun u ↦ -2 * s * u := by
      ext u; refine HasDerivAt.coordPartialScalar_eq ?_
      rw [show (fun v ↦ p (Function.update ![s, u] 1 v)) = fun v ↦ k s + sgn * s - v ^ 2 * s by
        ext v; simp [p]]
      exact ((hasDerivAt_const u (k s + sgn * s)).fun_sub
        ((hasDerivAt_pow 2 u).mul_const s)).congr_deriv (by simp; ring)
    have hp1_d : HasDerivAt (fun u ↦ coordPartialScalar 1 p ![s, u]) (-2 * s) θ := by
      rw [hp1_eq]; simpa using (hasDerivAt_id' θ).const_mul (-2 * s)
    have hp11 : coordPartialScalar 1 (coordPartialScalar 1 p) ![s, θ] = -2 * s := by
      simpa [coordPartialScalar_def, fin2_update_one] using hp1_d.deriv
    rw [coordBeltramiLaplacian_diag2 ha_d.differentiableAt hb_d.differentiableAt ha0 hb0 hg_ev
        hp0_d.differentiableAt hp1_d.differentiableAt,
      ha_d.deriv, hb_d.deriv, hp0_at, hp00, hp11, typeIIIW_def]
    dsimp only [a₀, b₀]; field_simp [hk'0, hk'']; ring
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun y ↦ typeIIIParam k y 0) = fun y ↦ k (y 0) + (-1 : ℝ) * y 0 - y 1 ^ 2 * y 0 :=
      funext fun y ↦ by simp only [typeIIIParam_zero]; ring
    have h := h00_x (-1); dsimp only at h; rw [hfun, h]; ring
  · have hfun : (fun y ↦ typeIIIParam k y 1) = fun y ↦ k (y 0) + (1 : ℝ) * y 0 - y 1 ^ 2 * y 0 :=
      funext fun y ↦ by simp only [typeIIIParam_one]; ring
    have h := h00_x 1; dsimp only at h; rw [hfun, h]
  · let p : (Fin 2 → ℝ) → ℝ := fun y ↦ -2 * y 0 * y 1
    have hp0_eq : (fun t ↦ coordPartialScalar 0 p ![t, θ]) = fun _ ↦ -2 * θ := funext fun t ↦
      HasDerivAt.coordPartialScalar_eq <| by
        rw [show (fun r ↦ p (Function.update ![t, θ] 0 r)) = fun r ↦ r * (-2 * θ) by
          ext r; simp [p]; ring]
        exact ((hasDerivAt_id' t).mul_const (-2 * θ)).congr_deriv (by simp)
    have hp1_eq : (fun u ↦ coordPartialScalar 1 p ![s, u]) = fun _ ↦ -2 * s := funext fun u ↦
      HasDerivAt.coordPartialScalar_eq <| by
        rw [show (fun v ↦ p (Function.update ![s, u] 1 v)) = fun v ↦ v * (-2 * s) by
          ext v; simp [p]; ring]
        exact ((hasDerivAt_id' u).mul_const (-2 * s)).congr_deriv (by simp)
    have hp0_d : HasDerivAt (fun t ↦ coordPartialScalar 0 p ![t, θ]) 0 s :=
      hp0_eq ▸ hasDerivAt_const s (-2 * θ)
    have hp1_d : HasDerivAt (fun u ↦ coordPartialScalar 1 p ![s, u]) 0 θ :=
      hp1_eq ▸ hasDerivAt_const θ (-2 * s)
    have hp00 : coordPartialScalar 0 (coordPartialScalar 0 p) ![s, θ] = 0 := by
      simpa [coordPartialScalar_def, fin2_update_zero] using hp0_d.deriv
    have hp11 : coordPartialScalar 1 (coordPartialScalar 1 p) ![s, θ] = 0 := by
      simpa [coordPartialScalar_def, fin2_update_one] using hp1_d.deriv
    rw [show (fun y ↦ typeIIIParam k y 2) = p from funext (typeIIIParam_two k),
      coordBeltramiLaplacian_diag2 ha_d.differentiableAt hb_d.differentiableAt ha0 hb0 hg_ev
        hp0_d.differentiableAt hp1_d.differentiableAt,
      ha_d.deriv, hb_d.deriv, congr_fun hp0_eq s, hp00, hp11, typeIIIW_def]
    dsimp only [a₀, b₀]; field_simp [hk'0, hk'']; ring

/-- Explicit formulas for the three components of `Δ^{III} x` on `typeIIIParam k` for
`0 < σ * k'(s)` (`σ = 1` spacelike; `σ = -1` timelike, negating `(4.10)`--`(4.8)`). -/
theorem typeIIIParam_thirdFundLaplacianVec {a b σ : ℝ} {k : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hk' : 0 < σ * deriv k s) (hk'' : deriv (deriv k) s ≠ 0) (θ : ℝ) :
    let W := typeIIIW k s
    thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![s, θ] 0 =
      σ * (W * (deriv k s - 1 - θ ^ 2) - 4 * deriv k s ^ 2 / deriv (deriv k) s +
        2 * s * deriv k s) ∧
    thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![s, θ] 1 =
      σ * (W * (deriv k s + 1 - θ ^ 2) - 4 * deriv k s ^ 2 / deriv (deriv k) s +
        2 * s * deriv k s) ∧
    thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![s, θ] 2 =
      σ * (-2 * W * θ) := by
  have hk'0 : deriv k s ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk'; exact lt_irrefl 0 hk'
  have hbase := typeIIIParam_thirdFundLaplacianVec_base hk hs hk'0 hk'' θ
  have hev := typeIIIParam_thirdFundForm_eventually hσ hk hs hk' θ
  have hcongr : ∀ a : Fin 3,
      thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![s, θ] a =
        σ * coordBeltramiLaplacian (typeIIIMetricBase k)
          (fun y ↦ typeIIIParam k y a) ![s, θ] := by
    intro a
    rw [thirdFundLaplacianVec_apply, thirdFundLaplacian_def,
      coordBeltramiLaplacian_congr_of_nhds hev Filter.EventuallyEq.rfl]
    rcases hσ with rfl | rfl
    · simp [one_smul]
    · have hneg : (fun y ↦ (-1 : ℝ) • typeIIIMetricBase k y) = fun y ↦ -typeIIIMetricBase k y := by
        ext y i j; simp
      rw [hneg, coordBeltramiLaplacian_neg_metric]; simp
  exact ⟨by rw [hcongr 0, hbase.1], by rw [hcongr 1, hbase.2.1], by rw [hcongr 2, hbase.2.2]⟩

/-- Explicit `Δ^{III} x` formulas `(4.10)`--`(4.8)` for spacelike `typeIIIParam k` (`k' > 0`). -/
theorem typeIIIParam_thirdFundLaplacianVec_spacelike {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hkpos : 0 < deriv k s) (hk'' : deriv (deriv k) s ≠ 0) (θ : ℝ) :
    let W := typeIIIW k s
    thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![s, θ] 0 =
      W * (deriv k s - 1 - θ ^ 2) - 4 * deriv k s ^ 2 / deriv (deriv k) s + 2 * s * deriv k s ∧
    thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![s, θ] 1 =
      W * (deriv k s + 1 - θ ^ 2) - 4 * deriv k s ^ 2 / deriv (deriv k) s + 2 * s * deriv k s ∧
    thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![s, θ] 2 =
      -2 * W * θ := by
  simpa using typeIIIParam_thirdFundLaplacianVec (Or.inl rfl) hk hs (by simpa using hkpos) hk'' θ

/-- Explicit negated `Δ^{III} x` formulas for timelike `typeIIIParam k` (`k' < 0`). -/
theorem typeIIIParam_thirdFundLaplacianVec_timelike {a b : ℝ} {k : ℝ → ℝ}
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b)) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (hkneg : deriv k s < 0) (hk'' : deriv (deriv k) s ≠ 0) (θ : ℝ) :
    let W := typeIIIW k s
    thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![s, θ] 0 =
      -(W * (deriv k s - 1 - θ ^ 2) - 4 * deriv k s ^ 2 / deriv (deriv k) s +
        2 * s * deriv k s) ∧
    thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![s, θ] 1 =
      -(W * (deriv k s + 1 - θ ^ 2) - 4 * deriv k s ^ 2 / deriv (deriv k) s +
        2 * s * deriv k s) ∧
    thirdFundLaplacianVec lorentzMPPSign (typeIIINormal k) (typeIIIParam k) ![s, θ] 2 =
      2 * W * θ := by
  have h := typeIIIParam_thirdFundLaplacianVec (Or.inr rfl) hk hs (by linarith) hk'' θ
  exact ⟨by simpa using h.1, by simpa using h.2.1, by linarith [h.2.2]⟩

end Papers.arxiv_2208_12578
