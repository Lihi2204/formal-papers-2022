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

public import Papers.arxiv_2208_12578.TypeIIForms

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Type II+ Surfaces of Revolution (`f'² - g'² = +1`): Cases I--V and Minimal Catenoids

Matrix reduction, five-case ODE elimination (`Cases I--V`), explicit disproof of the pseudosphere
claim in Case II, and integration of minimal `II+` surfaces into catenoids of the 1st kind in
`arXiv:2208.12578v1` (Section 3, Type II, eqs. (3.70)--(3.105)).

## Main declarations

- `typeIIPlus_matrix_diag`
- `typeIIPlus_caseI_minimal`
- `typeIIPlus_caseII_hyperbolic`
- `typeIIPlus_no_pseudosphere`
- `typeIIPlus_casesIII_V_false`
- `typeIIPlus_minimal_isCatenoidFirstKind`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 537--717):
  - Eqs. (3.70)--(3.76): `typeIIPlus_matrix_diag`
  - Case I: `typeIIPlus_caseI_minimal`
  - Case II (lines 569--580): `typeIIPlus_caseII_hyperbolic` and disproof
    `typeIIPlus_no_pseudosphere`
  - Cases III--V (lines 582--717): `typeIIPlus_casesIII_V_false`
  - Minimal profile integration: `typeIIPlus_minimal_isCatenoidFirstKind`

## Formalization notes

Case II on the `f'² - g'² = +1` branch (lines 578--580) claims `g² - f² = ± c²`, including the
pseudosphere `S²₁(0, c)`. Theorem `typeIIPlus_no_pseudosphere` proves that no `C³` profile curve
with `f'² - g'² = 1` on `(a, b)` can lie on `S²₁(0, c)`; only `H²(0, c)` (`c > 0`) occurs. See
`Papers/arxiv_2208_12578/README.md` (`## Formalization Notes`).
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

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

private lemma cosh_comp_not_const_of_angle {a b : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hsh0 : ∀ s ∈ Set.Ioo a b, Real.sinh (φ s) ≠ 0)
    (hφ'0 : ∀ s ∈ Set.Ioo a b, deriv φ s ≠ 0)
    (hconst : ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, Real.cosh (φ s) = Real.cosh (φ t)) :
    False := by
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hd : HasDerivAt (fun t ↦ Real.cosh (φ t))
      (Real.sinh (φ ((a + b) / 2)) * deriv φ ((a + b) / 2)) ((a + b) / 2) :=
    (Real.hasDerivAt_cosh (φ ((a + b) / 2))).comp ((a + b) / 2)
      (contDiffOn_diffAt hφ (by norm_num) hs₀).hasDerivAt
  have hev : (fun t ↦ Real.cosh (φ t)) =ᶠ[nhds ((a + b) / 2)]
      fun _ ↦ Real.cosh (φ ((a + b) / 2)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) fun t ht ↦ hconst t ht ((a + b) / 2) hs₀
  have hzero : Real.sinh (φ ((a + b) / 2)) * deriv φ ((a + b) / 2) = 0 := by
    rw [← hd.deriv, hev.deriv_eq, deriv_const]
  exact mul_ne_zero (hsh0 _ hs₀) (hφ'0 _ hs₀) hzero

/-! ### 1. Matrix Reduction and Cases I--V on the `+1` Branch -/

/-- Matrix reduction on the `+1` branch: if `Δ^{III} x = A x`, then `A = diag(λ, λ, μ)` with
`λ = A 0 0`, `μ = A 2 2`, and `r = typeIIPlusR f φ` satisfies `(3.73)--(3.76)` on `(a, b)`. -/
theorem typeIIPlus_matrix_diag {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hA : SatisfiesMatrixLaplaceIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g) A
      (paramRect (Set.Ioo a b) J)) :
    let r := typeIIPlusR f φ
    let lam := A 0 0
    let mu := A 2 2
    A = Matrix.diagonal ![lam, lam, mu] ∧
    (∀ s ∈ Set.Ioo a b,
      -r s * Real.sinh (φ s) - deriv r s * Real.cosh (φ s) / deriv φ s = lam * f s) ∧
    (∀ s ∈ Set.Ioo a b,
      -r s * Real.cosh (φ s) - deriv r s * Real.sinh (φ s) / deriv φ s = mu * g s) ∧
    (∀ s ∈ Set.Ioo a b,
      r s = lam * f s * Real.sinh (φ s) - mu * g s * Real.cosh (φ s)) ∧
    (∀ s ∈ Set.Ioo a b,
      deriv r s = deriv φ s * (-lam * f s * Real.cosh (φ s) + mu * g s * Real.sinh (φ s))) ∧
    (∀ s ∈ Set.Ioo a b,
      deriv r s = (1 / 2) * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s)) := by
  have hne := typeIIPlus_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  let r := typeIIPlusR f φ
  let α : ℝ → ℝ := fun s ↦ -r s * Real.sinh (φ s) - deriv r s * Real.cosh (φ s) / deriv φ s
  let β : ℝ → ℝ := fun s ↦ -r s * Real.cosh (φ s) - deriv r s * Real.sinh (φ s) / deriv φ s
  have hrow0 : ∀ s ∈ Set.Ioo a b,
      A 0 2 * g s = 0 ∧ A 0 0 * f s - α s = 0 ∧ A 0 1 * f s = 0 := by
    intro s hs; obtain ⟨_, _, _, hsh0, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cos_sin_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 0
    have hL := (typeIIPlus_thirdFundLaplacianVec hf hg hφ hf' hg' hs hφ'0 hsh0 θ).1
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hrow1 : ∀ s ∈ Set.Ioo a b,
      A 1 2 * g s = 0 ∧ A 1 0 * f s = 0 ∧ A 1 1 * f s - α s = 0 := by
    intro s hs; obtain ⟨_, _, _, hsh0, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cos_sin_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 1
    have hL := (typeIIPlus_thirdFundLaplacianVec hf hg hφ hf' hg' hs hφ'0 hsh0 θ).2.1
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hrow2 : ∀ s ∈ Set.Ioo a b,
      A 2 2 * g s - β s = 0 ∧ A 2 0 * f s = 0 ∧ A 2 1 * f s = 0 := by
    intro s hs; obtain ⟨_, _, _, hsh0, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cos_sin_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 2
    have hL := (typeIIPlus_thirdFundLaplacianVec hf hg hφ hf' hg' hs hφ'0 hsh0 θ).2.2
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hf₀ : f ((a + b) / 2) ≠ 0 := (hne _ hs₀).1
  have hg_ex : ∃ s₁ ∈ Set.Ioo a b, g s₁ ≠ 0 := by
    by_contra hall; push Not at hall
    have hev : g =ᶠ[nhds ((a + b) / 2)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hall
    exact (hne _ hs₀).2.1 (by rw [hev.deriv_eq, deriv_const])
  obtain ⟨s₁, hs₁, hg₁⟩ := hg_ex
  have hA01 : A 0 1 = 0 := (mul_eq_zero.mp (hrow0 _ hs₀).2.2).resolve_right hf₀
  have hA02 : A 0 2 = 0 := (mul_eq_zero.mp (hrow0 s₁ hs₁).1).resolve_right hg₁
  have hA10 : A 1 0 = 0 := (mul_eq_zero.mp (hrow1 _ hs₀).2.1).resolve_right hf₀
  have hA12 : A 1 2 = 0 := (mul_eq_zero.mp (hrow1 s₁ hs₁).1).resolve_right hg₁
  have hA20 : A 2 0 = 0 := (mul_eq_zero.mp (hrow2 _ hs₀).2.1).resolve_right hf₀
  have hA21 : A 2 1 = 0 := (mul_eq_zero.mp (hrow2 _ hs₀).2.2).resolve_right hf₀
  have hA11 : A 1 1 = A 0 0 := by
    have hdiff : (A 1 1 - A 0 0) * f ((a + b) / 2) = 0 := by
      linarith [(hrow0 _ hs₀).2.1, (hrow1 _ hs₀).2.2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hf₀)
  have hAdiag : A = Matrix.diagonal ![A 0 0, A 0 0, A 2 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA01, hA02, hA10, hA11, hA12, hA20, hA21]
  have h373 : ∀ s ∈ Set.Ioo a b, α s = A 0 0 * f s := fun s hs ↦ by linarith [(hrow0 s hs).2.1]
  have h374 : ∀ s ∈ Set.Ioo a b, β s = A 2 2 * g s := fun s hs ↦ by linarith [(hrow2 s hs).1]
  have h376 : ∀ s ∈ Set.Ioo a b,
      r s = A 0 0 * f s * Real.sinh (φ s) - A 2 2 * g s * Real.cosh (φ s) := by
    intro s hs; have e1 := h373 s hs; have e2 := h374 s hs; dsimp only [α, β] at e1 e2
    calc r s = r s * (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by
          rw [Real.cosh_sq_sub_sinh_sq, mul_one]
      _ = Real.sinh (φ s) *
            (-r s * Real.sinh (φ s) - deriv r s * Real.cosh (φ s) / deriv φ s) -
          Real.cosh (φ s) *
            (-r s * Real.cosh (φ s) - deriv r s * Real.sinh (φ s) / deriv φ s) := by ring
      _ = A 0 0 * f s * Real.sinh (φ s) - A 2 2 * g s * Real.cosh (φ s) := by
          rw [e1, e2]; ring
  have h375 : ∀ s ∈ Set.Ioo a b,
      deriv r s = deriv φ s *
        (-A 0 0 * f s * Real.cosh (φ s) + A 2 2 * g s * Real.sinh (φ s)) := by
    intro s hs; obtain ⟨_, _, _, _, hφ'0⟩ := hne s hs
    have e1 := h373 s hs; have e2 := h374 s hs; dsimp only [α, β] at e1 e2
    have hmul : deriv r s / deriv φ s =
        -A 0 0 * f s * Real.cosh (φ s) + A 2 2 * g s * Real.sinh (φ s) := by
      calc deriv r s / deriv φ s
          = (deriv r s / deriv φ s) * (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by
            rw [Real.cosh_sq_sub_sinh_sq, mul_one]
        _ = Real.sinh (φ s) *
              (-r s * Real.cosh (φ s) - deriv r s * Real.sinh (φ s) / deriv φ s) -
            Real.cosh (φ s) *
              (-r s * Real.sinh (φ s) - deriv r s * Real.cosh (φ s) / deriv φ s) := by ring
        _ = -A 0 0 * f s * Real.cosh (φ s) + A 2 2 * g s * Real.sinh (φ s) := by
            rw [e1, e2]; ring
    field_simp [hφ'0] at hmul; linarith
  have hr'_sym : ∀ s ∈ Set.Ioo a b,
      deriv r s = (1 / 2) * (A 0 0 - A 2 2) * Real.cosh (φ s) * Real.sinh (φ s) := by
    intro s hs
    have hf_at : HasDerivAt f (Real.cosh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_at : HasDerivAt g (Real.sinh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hφ_at := contDiffOn_diffAt hφ (by norm_num) hs
    have hrhs_d := ((hf_at.const_mul (A 0 0)).fun_mul
      ((Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt)).fun_sub
        ((hg_at.const_mul (A 2 2)).fun_mul ((Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt))
    have hev : r =ᶠ[nhds s]
        fun t ↦ A 0 0 * f t * Real.sinh (φ t) - A 2 2 * g t * Real.cosh (φ t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) h376
    have hrd : deriv r s =
        (A 0 0 - A 2 2) * Real.cosh (φ s) * Real.sinh (φ s) -
          deriv φ s * (-A 0 0 * f s * Real.cosh (φ s) + A 2 2 * g s * Real.sinh (φ s)) := by
      rw [(hrhs_d.congr_of_eventuallyEq hev).deriv]; dsimp only [Function.comp_def]; ring
    linarith [hrd, h375 s hs]
  exact ⟨hAdiag, h373, h374, h376, h375, hr'_sym⟩

/-- Case I (`λ = μ = 0`): a non-parabolic `II+` surface with `r = 0` on `(a, b)` is minimal. -/
theorem typeIIPlus_caseI_minimal {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hr0 : ∀ s ∈ Set.Ioo a b, typeIIPlusR f φ s = 0) :
    IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  rw [isMinimalHypersurfaceOn_iff]; intro y hy
  obtain ⟨hnd, hunitN, _⟩ := (isNonParabolicOn_iff.mp hnp) y hy
  rw [mem_paramRect_iff] at hy; refine ⟨hnd, hunitN, ?_⟩
  obtain ⟨hf0, _, _, hsh0, hφ'0⟩ :=
    typeIIPlus_angle_ne_zero ⟨y 1, hy.2⟩ hf hg hφ hf' hg' hnp (y 0) hy.1
  rw [← fin2_eta y, (typeIIPlus_curvatures hf hg hφ hf' hg' hy.1 hf0 (y 1)).2.2]
  have hr := hr0 (y 0) hy.1; rw [typeIIPlusR_def] at hr
  have hsum : deriv φ (y 0) + Real.sinh (φ (y 0)) / f (y 0) = 0 := by
    field_simp [hφ'0, hsh0, hf0] at hr ⊢; linarith
  rw [hsum]; ring

/-- Case II (`λ = μ ≠ 0`): the profile satisfies `f f' - g g' = 0` and `g² - f² = c² > 0`, so
the surface lies on an origin-centered hyperbolic space `H²(0, c)` of positive radius `c`. -/
theorem typeIIPlus_caseII_hyperbolic {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ} {lam : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hlam : lam ≠ 0)
    (h375 : ∀ s ∈ Set.Ioo a b,
      deriv (typeIIPlusR f φ) s = deriv φ s *
        (-lam * f s * Real.cosh (φ s) + lam * g s * Real.sinh (φ s)))
    (hr'0 : ∀ s ∈ Set.Ioo a b, deriv (typeIIPlusR f φ) s = 0) :
    ∃ c : ℝ, 0 < c ∧
      IsOnHyperbolicSpace lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c := by
  have hne := typeIIPlus_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  let q : ℝ → ℝ := fun s ↦ g s ^ 2 - f s ^ 2
  have hq_diff : DifferentiableOn ℝ q (Set.Ioo a b) := fun s hs ↦
    (((contDiffOn_diffAt hg (by norm_num) hs).pow 2).sub
      ((contDiffOn_diffAt hf (by norm_num) hs).pow 2)).differentiableWithinAt
  have horth : ∀ s ∈ Set.Ioo a b, f s * Real.cosh (φ s) - g s * Real.sinh (φ s) = 0 := by
    intro s hs; obtain ⟨_, _, _, _, hφ'0⟩ := hne s hs
    have hprod : -deriv φ s * lam * (f s * Real.cosh (φ s) - g s * Real.sinh (φ s)) = 0 := by
      linarith [h375 s hs, hr'0 s hs]
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (neg_ne_zero.mpr hφ'0) hlam)
  have hq_deriv : ∀ s ∈ Set.Ioo a b, deriv q s = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.cosh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.sinh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hqd : HasDerivAt q (2 * (g s * Real.sinh (φ s) - f s * Real.cosh (φ s))) s := by
      convert (hg_d.fun_pow 2).fun_sub (hf_d.fun_pow 2) using 1; ring
    rw [hqd.deriv]; linarith [horth s hs]
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hq_pos : 0 < q ((a + b) / 2) := by
    obtain ⟨hf0, _, _, hsh0, _⟩ := hne _ hs₀
    have h1 : f ((a + b) / 2) * Real.cosh (φ ((a + b) / 2)) =
        g ((a + b) / 2) * Real.sinh (φ ((a + b) / 2)) := by linarith [horth _ hs₀]
    have hsq : f ((a + b) / 2) ^ 2 * Real.cosh (φ ((a + b) / 2)) ^ 2 =
        g ((a + b) / 2) ^ 2 * Real.sinh (φ ((a + b) / 2)) ^ 2 := by
      calc f ((a + b) / 2) ^ 2 * Real.cosh (φ ((a + b) / 2)) ^ 2
          = (f ((a + b) / 2) * Real.cosh (φ ((a + b) / 2))) ^ 2 := by ring
        _ = (g ((a + b) / 2) * Real.sinh (φ ((a + b) / 2))) ^ 2 := by rw [h1]
        _ = g ((a + b) / 2) ^ 2 * Real.sinh (φ ((a + b) / 2)) ^ 2 := by ring
    have hc2 : Real.cosh (φ ((a + b) / 2)) ^ 2 = 1 + Real.sinh (φ ((a + b) / 2)) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (φ ((a + b) / 2))]
    have hmul : q ((a + b) / 2) * Real.sinh (φ ((a + b) / 2)) ^ 2 = f ((a + b) / 2) ^ 2 := by
      dsimp only [q]; rw [hc2] at hsq; linarith
    nlinarith [sq_pos_of_ne_zero hf0, sq_pos_of_ne_zero hsh0]
  refine ⟨Real.sqrt (q ((a + b) / 2)), Real.sqrt_pos.mpr hq_pos,
    isOnHyperbolicSpace_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  rw [mem_pseudoHyperbolicSphere_iff, sub_zero, signedInner_lorentzPPMSign,
    Real.sq_sqrt (le_of_lt hq_pos)]
  simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two]
  have hq_eq : q (y 0) = q ((a + b) / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hq_diff hq_deriv hy.1 hs₀
  dsimp only [q] at hq_eq
  calc f (y 0) * Real.cos (y 1) * (f (y 0) * Real.cos (y 1)) +
        f (y 0) * Real.sin (y 1) * (f (y 0) * Real.sin (y 1)) - g (y 0) * g (y 0)
      = f (y 0) ^ 2 * (Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2) - g (y 0) ^ 2 := by ring
    _ = f (y 0) ^ 2 - g (y 0) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = -q ((a + b) / 2) := by linarith

/-- Disproof of the pseudosphere claim in lines 578--580 on the `+1` branch: no `C³` Type II
surface with `f'² - g'² = 1` on `(a, b)` (`a < b`, `J` nonempty) can lie on `S²₁(0, c)` for
any `c : ℝ`. -/
theorem typeIIPlus_no_pseudosphere {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1)
    (hsph : IsOnPseudosphere lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c) :
    False := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hsq : ∀ s ∈ Set.Ioo a b, f s ^ 2 - g s ^ 2 = c ^ 2 := by
    intro s hs
    have hmem := (isOnPseudosphere_iff.mp hsph) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoSphere_iff, sub_zero, signedInner_lorentzPPMSign] at hmem
    simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
    calc f s ^ 2 - g s ^ 2
        = f s ^ 2 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) - g s ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = f s * Real.cos θ₀ * (f s * Real.cos θ₀) +
          f s * Real.sin θ₀ * (f s * Real.sin θ₀) - g s * g s := by ring
      _ = c ^ 2 := hmem
  have horth : ∀ s ∈ Set.Ioo a b, f s * deriv f s = g s * deriv g s := by
    intro s hs
    have hf_d := (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d := (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hqd : HasDerivAt (fun t ↦ f t ^ 2 - g t ^ 2)
        (2 * (f s * deriv f s - g s * deriv g s)) s := by
      convert (hf_d.fun_pow 2).fun_sub (hg_d.fun_pow 2) using 1; ring
    have hev : (fun t ↦ f t ^ 2 - g t ^ 2) =ᶠ[nhds s] fun _ ↦ c ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hsq
    have h0 : 2 * (f s * deriv f s - g s * deriv g s) = 0 := by
      rw [← hqd.deriv, hev.deriv_eq, deriv_const]
    linarith
  have hsum0 : ∀ s ∈ Set.Ioo a b, c ^ 2 * deriv f s ^ 2 + g s ^ 2 = 0 := by
    intro s hs
    have hmul : (f s * deriv f s) ^ 2 = (g s * deriv g s) ^ 2 := by rw [horth s hs]
    nlinarith [hmul, hsq s hs, hunit s hs]
  have hg0 : ∀ s ∈ Set.Ioo a b, g s = 0 := fun s hs ↦ by
    have hs0 := hsum0 s hs
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c, sq_nonneg (deriv f s), sq_nonneg (g s)])
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hg'0 : deriv g ((a + b) / 2) = 0 := by
    have hev : g =ᶠ[nhds ((a + b) / 2)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hg0
    rw [hev.deriv_eq, deriv_const]
  have hf'1 : deriv f ((a + b) / 2) ^ 2 = 1 := by
    have hu := hunit _ hs₀; rw [hg'0] at hu; linarith
  have hc0 : c = 0 := by
    have hs0 := hsum0 _ hs₀; rw [hf'1, mul_one] at hs0
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c, sq_nonneg (g ((a + b) / 2))])
  have hf0 : ∀ s ∈ Set.Ioo a b, f s = 0 := fun s hs ↦ by
    have h := hsq s hs; rw [hg0 s hs, hc0] at h
    exact sq_eq_zero_iff.mp (by linarith)
  have hf'0 : deriv f ((a + b) / 2) = 0 := by
    have hev : f =ᶠ[nhds ((a + b) / 2)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hf0
    rw [hev.deriv_eq, deriv_const]
  rw [hf'0] at hf'1; norm_num at hf'1

/-- Cases III, IV, and V (`λ ≠ μ`): the reduced ODE system forces `cosh ∘ φ` to be a root of a
nonzero real polynomial on `(a, b)`, contradicting `φ' ≠ 0` and `sinh φ ≠ 0`. -/
theorem typeIIPlus_casesIII_V_false {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ} {lam mu : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hne_lm : lam ≠ mu)
    (h373 : ∀ s ∈ Set.Ioo a b,
      -typeIIPlusR f φ s * Real.sinh (φ s) -
        deriv (typeIIPlusR f φ) s * Real.cosh (φ s) / deriv φ s = lam * f s)
    (hr' : ∀ s ∈ Set.Ioo a b,
      deriv (typeIIPlusR f φ) s = (1 / 2) * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s)) :
    False := by
  have hne := typeIIPlus_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  have hcosh_cont : ContinuousOn (fun s ↦ Real.cosh (φ s)) (Set.Ioo a b) :=
    Real.continuous_cosh.comp_continuousOn hφ.continuousOn
  let H : ℝ → ℝ := fun s ↦
    ((lam - mu) * Real.cosh (φ s) ^ 2 + 2) / deriv φ s +
      2 * (1 + lam) * f s / Real.sinh (φ s)
  have hH0 : ∀ s ∈ Set.Ioo a b, H s = 0 := by
    intro s hs; obtain ⟨_, _, _, hsh0, hφ'0⟩ := hne s hs
    have e1 := h373 s hs; have e2 := hr' s hs; rw [typeIIPlusR_def, e2] at e1
    dsimp only [H]; field_simp [hφ'0, hsh0] at e1 ⊢; linarith
  by_cases hlam1 : lam = -1
  · let P : Polynomial ℝ := Polynomial.C (-1 - mu) * Polynomial.X ^ 2 + Polynomial.C 2
    have hPne : P ≠ 0 := by
      intro h0; have hev := congr_arg (Polynomial.eval 0) h0; simp [P] at hev
    have heval : ∀ s ∈ Set.Ioo a b, P.eval (Real.cosh (φ s)) = 0 := by
      intro s hs; have hHs := hH0 s hs; dsimp only [H] at hHs; rw [hlam1] at hHs
      have hφ'0 := (hne s hs).2.2.2.2
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      norm_num at hHs; linarith [hHs.resolve_right hφ'0]
    exact cosh_comp_not_const_of_angle hab hφ (fun s hs ↦ (hne s hs).2.2.2.1)
      (fun s hs ↦ (hne s hs).2.2.2.2)
      (isConst_of_poly_eval_eq_zero_on_Ioo hcosh_cont hPne heval)
  · have h1plam : 1 + lam ≠ 0 := fun h0 ↦ hlam1 (by linarith)
    let a₄ : ℝ := lam * (lam - mu) ^ 2
    let a₂ : ℝ := (lam - mu) * (-lam ^ 2 + lam * mu + 5 * lam + mu + 2)
    let a₀ : ℝ := -2 * lam ^ 2 + 6 * lam * mu + 2 * lam + 6 * mu
    let P : Polynomial ℝ :=
      Polynomial.C a₄ * Polynomial.X ^ 4 + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₀
    have hPne : P ≠ 0 := by
      intro h0
      have h00 : a₀ = 0 := by simpa [P] using congr_arg (Polynomial.eval 0) h0
      have h01 : a₄ + a₂ + a₀ = 0 := by simpa [P] using congr_arg (Polynomial.eval 1) h0
      have h02 : 16 * a₄ + 4 * a₂ + a₀ = 0 := by
        have hv' : a₄ * 2 ^ 4 + a₂ * 2 ^ 2 + a₀ = 0 := by
          simpa [P] using congr_arg (Polynomial.eval 2) h0
        linarith
      have hlam0 : lam = 0 :=
        (mul_eq_zero.mp (by linarith : a₄ = 0)).resolve_right
          (pow_ne_zero 2 (sub_ne_zero.mpr hne_lm))
      have hmu0 : mu = 0 := by dsimp only [a₀] at h00; rw [hlam0] at h00; linarith
      exact hne_lm (hlam0.trans hmu0.symm)
    have hPeval : ∀ s ∈ Set.Ioo a b, P.eval (Real.cosh (φ s)) = 0 := by
      intro s hs; obtain ⟨_, _, _, hsh0, hφ'0⟩ := hne s hs
      have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
      have hφ_at := contDiffOn_diffAt hφ (by norm_num) hs
      have hφ1_at := contDiffOn_deriv_diffAt hφ hs
      have hf_at : HasDerivAt f (Real.cosh (φ s)) s := by
        rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
      have hcosh_d : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt
      have hsinh_d : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
      have hnum1 : HasDerivAt (fun t ↦ (lam - mu) * Real.cosh (φ t) ^ 2 + 2)
          (2 * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s) * deriv φ s) s := by
        convert ((hcosh_d.fun_pow 2).const_mul (lam - mu)).add_const 2 using 1; ring
      have ht1 := hnum1.div hφ1_at.hasDerivAt hφ'0
      have ht2 := (hf_at.const_mul (2 * (1 + lam))).div hsinh_d hsh0
      have hHd : deriv H s =
          (2 * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s) * deriv φ s * deriv φ s -
            ((lam - mu) * Real.cosh (φ s) ^ 2 + 2) * deriv (deriv φ) s) / deriv φ s ^ 2 +
          (2 * (1 + lam) * Real.cosh (φ s) * Real.sinh (φ s) -
            2 * (1 + lam) * f s * (Real.cosh (φ s) * deriv φ s)) / Real.sinh (φ s) ^ 2 :=
        (ht1.add ht2).deriv
      have hHd0 : deriv H s = 0 := by
        have hev : H =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hH0
        rw [hev.deriv_eq, deriv_const]
      have hr'eq : -deriv (deriv φ) s / deriv φ s ^ 2 + Real.cosh (φ s) / Real.sinh (φ s) -
          f s * deriv φ s * Real.cosh (φ s) / Real.sinh (φ s) ^ 2 =
          (1 / 2) * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s) := by
        rw [← (typeIIPlusR_hasDerivAt hf hφ hf' hs hφ'0 hsh0).deriv, hr' s hs]
      have hq_eq : deriv (deriv φ) s =
          deriv φ s ^ 2 * (Real.cosh (φ s) / Real.sinh (φ s) -
            f s * deriv φ s * Real.cosh (φ s) / Real.sinh (φ s) ^ 2 -
            (1 / 2) * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s)) := by
        field_simp [hφ'0, hsh0] at hr'eq ⊢; linarith
      have hf_eq : f s =
          -((lam - mu) * Real.cosh (φ s) ^ 2 + 2) * Real.sinh (φ s) /
            (2 * (1 + lam) * deriv φ s) := by
        have hHs := hH0 s hs; dsimp only [H] at hHs
        field_simp [hφ'0, hsh0, h1plam] at hHs ⊢; linarith
      rw [hHd0] at hHd
      have hHd' := hHd.symm; rw [hq_eq, hf_eq] at hHd'
      have hmul : 2 * (1 + lam) * Real.sinh (φ s) *
          ((2 * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s) * deriv φ s * deriv φ s -
            ((lam - mu) * Real.cosh (φ s) ^ 2 + 2) *
              (deriv φ s ^ 2 * (Real.cosh (φ s) / Real.sinh (φ s) -
                -((lam - mu) * Real.cosh (φ s) ^ 2 + 2) * Real.sinh (φ s) /
                  (2 * (1 + lam) * deriv φ s) * deriv φ s * Real.cosh (φ s) /
                  Real.sinh (φ s) ^ 2 -
                (1 / 2) * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s)))) /
              deriv φ s ^ 2 +
            (2 * (1 + lam) * Real.cosh (φ s) * Real.sinh (φ s) -
              2 * (1 + lam) * (-((lam - mu) * Real.cosh (φ s) ^ 2 + 2) * Real.sinh (φ s) /
                (2 * (1 + lam) * deriv φ s)) * (Real.cosh (φ s) * deriv φ s)) /
              Real.sinh (φ s) ^ 2) = 0 := by rw [hHd', mul_zero]
      have hS2 : Real.sinh (φ s) ^ 2 = Real.cosh (φ s) ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (φ s)]
      field_simp [hφ'0, hsh0, h1plam] at hmul; rw [hS2] at hmul
      have hCmul : Real.cosh (φ s) * P.eval (Real.cosh (φ s)) = 0 := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, a₄, a₂, a₀]
        calc Real.cosh (φ s) *
              (lam * (lam - mu) ^ 2 * Real.cosh (φ s) ^ 4 +
                (lam - mu) * (-lam ^ 2 + lam * mu + 5 * lam + mu + 2) * Real.cosh (φ s) ^ 2 +
                (-2 * lam ^ 2 + 6 * lam * mu + 2 * lam + 6 * mu))
            = _ := by ring
          _ = 0 := hmul
      exact (mul_eq_zero.mp hCmul).resolve_left hcosh0
    exact cosh_comp_not_const_of_angle hab hφ (fun s hs ↦ (hne s hs).2.2.2.1)
      (fun s hs ↦ (hne s hs).2.2.2.2)
      (isConst_of_poly_eval_eq_zero_on_Ioo hcosh_cont hPne hPeval)

/-! ### 2. Minimal Integration on the `+1` Branch -/

/-- Every non-parabolic minimal `II+` surface of revolution is an open part of a catenoid of the
1st kind (`x² + y² = (a sinh((z - g₀)/a))²`). -/
theorem typeIIPlus_minimal_isCatenoidFirstKind {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1)
    (hf_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv f s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidFirstKind (typeIIParam f g) (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hg hunit hf_pos
  have hne := typeIIPlus_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hmin_eq : ∀ s ∈ Set.Ioo a b, f s * deriv φ s = -Real.sinh (φ s) := by
    intro s hs; have hf0 := (hne s hs).1
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rw [(typeIIPlus_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.2] at hH0
    field_simp [hf0] at hH0; linarith
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hfg'_diff : DifferentiableOn ℝ (fun s ↦ f s * deriv g s) (Set.Ioo a b) := fun s hs ↦
    ((contDiffOn_diffAt hf (by norm_num) hs).mul
      (contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs)).differentiableWithinAt
  have hfg'_deriv : ∀ s ∈ Set.Ioo a b, deriv (fun t ↦ f t * deriv g t) s = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.cosh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg1_d : HasDerivAt (deriv g) (Real.cosh (φ s) * deriv φ s) s :=
      ((Real.hasDerivAt_sinh (φ s)).comp s
        (contDiffOn_diffAt hφ (by norm_num) hs).hasDerivAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hg')
    rw [(hf_d.fun_mul hg1_d).deriv, hg' s hs]
    calc Real.cosh (φ s) * Real.sinh (φ s) + f s * (Real.cosh (φ s) * deriv φ s)
        = Real.cosh (φ s) * (Real.sinh (φ s) + f s * deriv φ s) := by ring
      _ = Real.cosh (φ s) * (Real.sinh (φ s) + -Real.sinh (φ s)) := by rw [hmin_eq s hs]
      _ = 0 := by ring
  let C : ℝ := f ((a + b) / 2) * deriv g ((a + b) / 2)
  have hCne : C ≠ 0 := mul_ne_zero (hne _ hs₀).1 (hne _ hs₀).2.1
  have hfg'_const : ∀ s ∈ Set.Ioo a b, f s * Real.sinh (φ s) = C := fun s hs ↦ by
    rw [← hg' s hs]
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hfg'_diff hfg'_deriv hs hs₀
  have hconn : IsPreconnected ((fun s ↦ Real.sinh (φ s)) '' Set.Ioo a b) :=
    isPreconnected_Ioo.image _ (Real.continuous_sinh.comp_continuousOn hφ.continuousOn)
  let ε : ℝ := if 0 < Real.sinh (φ ((a + b) / 2)) then 1 else -1
  have hε2 : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  have hsh_abs : ∀ s ∈ Set.Ioo a b, |Real.sinh (φ s)| = ε * Real.sinh (φ s) := by
    intro s hs; dsimp only [ε]; split_ifs with hpos0
    · have hpos : 0 < Real.sinh (φ s) := by
        by_contra hle; push Not at hle
        rcases hconn.ordConnected.out ⟨s, hs, rfl⟩ ⟨(a + b) / 2, hs₀, rfl⟩
          ⟨hle, le_of_lt hpos0⟩ with ⟨t, ht, ht0⟩
        exact (hne t ht).2.2.2.1 ht0
      rw [abs_of_pos hpos, one_mul]
    · have hneg0 : Real.sinh (φ ((a + b) / 2)) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos0) (hne _ hs₀).2.2.2.1
      have hneg : Real.sinh (φ s) < 0 := by
        by_contra hge; push Not at hge
        rcases hconn.ordConnected.out ⟨(a + b) / 2, hs₀, rfl⟩ ⟨s, hs, rfl⟩
          ⟨le_of_lt hneg0, hge⟩ with ⟨t, ht, ht0⟩
        exact (hne t ht).2.2.2.1 ht0
      rw [abs_of_neg hneg]; ring
  let h : ℝ → ℝ := fun s ↦ Real.arsinh (f s / C) - (ε / C) * g s
  have hh_d : ∀ s ∈ Set.Ioo a b, HasDerivAt h 0 s := by
    intro s hs
    have hf_d : HasDerivAt f (Real.cosh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.sinh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    refine ((hf_d.div_const C).arsinh.sub (hg_d.const_mul (ε / C))).congr_deriv ?_
    have hsh0 := (hne s hs).2.2.2.1
    have hfc : f s / C = 1 / Real.sinh (φ s) := by
      field_simp [hCne, hsh0]; linarith [hfg'_const s hs]
    have hsq : 1 + (f s / C) ^ 2 = (Real.cosh (φ s) / |Real.sinh (φ s)|) ^ 2 := by
      rw [hfc, one_div, inv_pow, div_pow, sq_abs]
      have hc2 : Real.sinh (φ s) ^ 2 + 1 = Real.cosh (φ s) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (φ s)]
      field_simp [hsh0]; rw [hc2]
    have hnonneg : 0 ≤ Real.cosh (φ s) / |Real.sinh (φ s)| :=
      div_nonneg (le_of_lt (Real.cosh_pos _)) (abs_nonneg _)
    rw [hsq, Real.sqrt_sq hnonneg, hsh_abs s hs]
    have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    simp only [smul_eq_mul, inv_div]
    field_simp [hCne, hcosh0]; ring
  let k₀ : ℝ := h ((a + b) / 2)
  have hh_eq : ∀ s ∈ Set.Ioo a b, h s = k₀ := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hh_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hh_d t ht).deriv) hs hs₀
  let a₀ : ℝ := |C|
  let g₀ : ℝ := -ε * C * k₀
  rw [isCatenoidFirstKind_def]
  refine ⟨a₀, g₀, abs_pos.mpr hCne, fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two]
  have hf_val : f (y 0) = C * Real.sinh (k₀ + (ε / C) * g (y 0)) := by
    have he := hh_eq (y 0) hy.1; dsimp only [h] at he
    have hsinh := congr_arg Real.sinh (show Real.arsinh (f (y 0) / C) = k₀ + (ε / C) * g (y 0)
      by linarith)
    rw [Real.sinh_arsinh] at hsinh
    field_simp [hCne] at hsinh ⊢; linarith
  have hf2 : f (y 0) ^ 2 = (a₀ * Real.sinh ((g (y 0) - g₀) / a₀)) ^ 2 := by
    have harg : (ε / C) * (g (y 0) - g₀) = k₀ + (ε / C) * g (y 0) := by
      dsimp only [g₀]
      calc (ε / C) * (g (y 0) - -ε * C * k₀)
          = ε ^ 2 * k₀ + (ε / C) * g (y 0) := by field_simp [hCne]; ring
        _ = k₀ + (ε / C) * g (y 0) := by rw [hε2, one_mul]
    have hε_cases : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
    have hC_cases : a₀ = C ∨ a₀ = -C := by
      dsimp only [a₀]
      rcases lt_or_gt_of_ne hCne with hneg | hpos
      · right; exact abs_of_neg hneg
      · left; exact abs_of_pos hpos
    have hsh_sq : Real.sinh ((g (y 0) - g₀) / a₀) ^ 2 =
        Real.sinh (k₀ + (ε / C) * g (y 0)) ^ 2 := by
      rcases hC_cases with hCa | hCa <;> rcases hε_cases with hεa | hεa
      · rw [hCa, show (g (y 0) - g₀) / C = k₀ + (ε / C) * g (y 0) by rw [← harg, hεa]; ring]
      · rw [hCa, show (g (y 0) - g₀) / C = -(k₀ + (ε / C) * g (y 0)) by rw [← harg, hεa]; ring,
          Real.sinh_neg, neg_sq]
      · rw [hCa, show (g (y 0) - g₀) / -C = -(k₀ + (ε / C) * g (y 0)) by
          rw [← harg, hεa]; field_simp [hCne]]
        rw [Real.sinh_neg, neg_sq]
      · rw [hCa, show (g (y 0) - g₀) / -C = k₀ + (ε / C) * g (y 0) by
          rw [← harg, hεa]; field_simp [hCne]]
    have hC2 : C ^ 2 = a₀ ^ 2 := (sq_abs C).symm
    calc f (y 0) ^ 2
        = (C * Real.sinh (k₀ + (ε / C) * g (y 0))) ^ 2 := by rw [hf_val]
      _ = C ^ 2 * Real.sinh (k₀ + (ε / C) * g (y 0)) ^ 2 := by ring
      _ = C ^ 2 * Real.sinh ((g (y 0) - g₀) / a₀) ^ 2 := by rw [← hsh_sq]
      _ = a₀ ^ 2 * Real.sinh ((g (y 0) - g₀) / a₀) ^ 2 := by rw [hC2]
      _ = (a₀ * Real.sinh ((g (y 0) - g₀) / a₀)) ^ 2 := by ring
  calc (f (y 0) * Real.cos (y 1)) ^ 2 + (f (y 0) * Real.sin (y 1)) ^ 2
      = f (y 0) ^ 2 * (Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2) := by ring
    _ = f (y 0) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = (a₀ * Real.sinh ((g (y 0) - g₀) / a₀)) ^ 2 := hf2

end Papers.arxiv_2208_12578
