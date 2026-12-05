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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Type II- Surfaces of Revolution (`f'² - g'² = -1`): Cases I--V and Minimal Catenoids

Matrix reduction, five-case ODE elimination (`Cases I--V`), hyperbolic-space exclusion, and
integration of minimal `II-` surfaces into catenoids of the 3rd kind on the timelike Type II
branch (`f'² - g'² = -1`, `g' > 0`) in `arXiv:2208.12578v1` (Section 3, Type II).

## Main declarations

- `typeIIMinus_matrix_diag`
- `typeIIMinus_caseI_minimal`
- `typeIIMinus_caseII_pseudosphere`
- `typeIIMinus_no_hyperbolic`
- `typeIIMinus_casesIII_V_false`
- `typeIIMinus_minimal_isCatenoidThirdKind`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 479--724):
  timelike Type II branch (`f'² - g'² = -1`), Case II pseudosphere `S²₁(0, c)`, and minimal
  catenoid of the 3rd kind.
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

private lemma sinh_angle_not_identically_zero {a b : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hφ'0 : ∀ s ∈ Set.Ioo a b, deriv φ s ≠ 0) :
    ∃ s₀ ∈ Set.Ioo a b, Real.sinh (φ s₀) ≠ 0 := by
  by_contra hall; push Not at hall
  have hφ0 : ∀ s ∈ Set.Ioo a b, φ s = 0 := fun s hs ↦ Real.sinh_eq_zero.mp (hall s hs)
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hev : φ =ᶠ[nhds ((a + b) / 2)] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hφ0
  exact hφ'0 _ hs₀ (by rw [hev.deriv_eq, deriv_const])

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

/-! ### 1. Matrix Reduction and Cases I--V on the `-1` Branch -/

/-- Matrix reduction on the `-1` branch: if `Δ^{III} x = A x`, then `A = diag(λ, λ, μ)` with
`λ = A 0 0`, `μ = A 2 2`, and `r = typeIIMinusR f φ` satisfies the reduced ODE system on
`(a, b)`. -/
theorem typeIIMinus_matrix_diag {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hA : SatisfiesMatrixLaplaceIII lorentzPPMSign (typeIIParam f g) (typeIINormal f g) A
      (paramRect (Set.Ioo a b) J)) :
    let r := typeIIMinusR f φ
    let lam := A 0 0
    let mu := A 2 2
    A = Matrix.diagonal ![lam, lam, mu] ∧
    (∀ s ∈ Set.Ioo a b,
      r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s = lam * f s) ∧
    (∀ s ∈ Set.Ioo a b,
      r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s = mu * g s) ∧
    (∀ s ∈ Set.Ioo a b,
      r s = lam * f s * Real.cosh (φ s) - mu * g s * Real.sinh (φ s)) ∧
    (∀ s ∈ Set.Ioo a b,
      deriv r s = deriv φ s * (-lam * f s * Real.sinh (φ s) + mu * g s * Real.cosh (φ s))) ∧
    (∀ s ∈ Set.Ioo a b,
      deriv r s = (1 / 2) * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s)) := by
  have hne := typeIIMinus_angle_ne_zero hJne hf hg hφ hg' hf' hnp
  let r := typeIIMinusR f φ
  let α : ℝ → ℝ := fun s ↦ r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s
  let β : ℝ → ℝ := fun s ↦ r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s
  have hrow0 : ∀ s ∈ Set.Ioo a b,
      A 0 2 * g s = 0 ∧ A 0 0 * f s - α s = 0 ∧ A 0 1 * f s = 0 := by
    intro s hs; obtain ⟨_, _, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cos_sin_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 0
    have hL := (typeIIMinus_thirdFundLaplacianVec hf hg hφ hg' hf' hs hφ'0 θ).1
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hrow1 : ∀ s ∈ Set.Ioo a b,
      A 1 2 * g s = 0 ∧ A 1 0 * f s = 0 ∧ A 1 1 * f s - α s = 0 := by
    intro s hs; obtain ⟨_, _, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cos_sin_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 1
    have hL := (typeIIMinus_thirdFundLaplacianVec hf hg hφ hg' hf' hs hφ'0 θ).2.1
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hrow2 : ∀ s ∈ Set.Ioo a b,
      A 2 2 * g s - β s = 0 ∧ A 2 0 * f s = 0 ∧ A 2 1 * f s = 0 := by
    intro s hs; obtain ⟨_, _, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cos_sin_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 2
    have hL := (typeIIMinus_thirdFundLaplacianVec hf hg hφ hg' hf' hs hφ'0 θ).2.2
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
  have h1 : ∀ s ∈ Set.Ioo a b, α s = A 0 0 * f s := fun s hs ↦ by linarith [(hrow0 s hs).2.1]
  have h2 : ∀ s ∈ Set.Ioo a b, β s = A 2 2 * g s := fun s hs ↦ by linarith [(hrow2 s hs).1]
  have hr_eq : ∀ s ∈ Set.Ioo a b,
      r s = A 0 0 * f s * Real.cosh (φ s) - A 2 2 * g s * Real.sinh (φ s) := by
    intro s hs; have e1 := h1 s hs; have e2 := h2 s hs; dsimp only [α, β] at e1 e2
    calc r s = r s * (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by
          rw [Real.cosh_sq_sub_sinh_sq, mul_one]
      _ = Real.cosh (φ s) *
            (r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s) -
          Real.sinh (φ s) *
            (r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s) := by ring
      _ = A 0 0 * f s * Real.cosh (φ s) - A 2 2 * g s * Real.sinh (φ s) := by
          rw [e1, e2]; ring
  have hr'1 : ∀ s ∈ Set.Ioo a b,
      deriv r s = deriv φ s *
        (-A 0 0 * f s * Real.sinh (φ s) + A 2 2 * g s * Real.cosh (φ s)) := by
    intro s hs; obtain ⟨_, _, hφ'0⟩ := hne s hs
    have e1 := h1 s hs; have e2 := h2 s hs; dsimp only [α, β] at e1 e2
    have hmul : deriv r s / deriv φ s =
        -A 0 0 * f s * Real.sinh (φ s) + A 2 2 * g s * Real.cosh (φ s) := by
      calc deriv r s / deriv φ s
          = (deriv r s / deriv φ s) * (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by
            rw [Real.cosh_sq_sub_sinh_sq, mul_one]
        _ = Real.cosh (φ s) *
              (r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s) -
            Real.sinh (φ s) *
              (r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s) := by ring
        _ = -A 0 0 * f s * Real.sinh (φ s) + A 2 2 * g s * Real.cosh (φ s) := by
            rw [e1, e2]; ring
    field_simp [hφ'0] at hmul; linarith
  have hr'2 : ∀ s ∈ Set.Ioo a b,
      deriv r s = (1 / 2) * (A 0 0 - A 2 2) * Real.cosh (φ s) * Real.sinh (φ s) := by
    intro s hs
    have hf_at : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_at : HasDerivAt g (Real.cosh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hφ_at := contDiffOn_diffAt hφ (by norm_num) hs
    have hrhs_d := ((hf_at.const_mul (A 0 0)).fun_mul
      ((Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt)).fun_sub
        ((hg_at.const_mul (A 2 2)).fun_mul ((Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt))
    have hev : r =ᶠ[nhds s]
        fun t ↦ A 0 0 * f t * Real.cosh (φ t) - A 2 2 * g t * Real.sinh (φ t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hr_eq
    have hrd : deriv r s =
        (A 0 0 - A 2 2) * Real.cosh (φ s) * Real.sinh (φ s) -
          deriv φ s * (-A 0 0 * f s * Real.sinh (φ s) + A 2 2 * g s * Real.cosh (φ s)) := by
      rw [(hrhs_d.congr_of_eventuallyEq hev).deriv]; dsimp only [Function.comp_def]; ring
    linarith [hrd, hr'1 s hs]
  exact ⟨hAdiag, h1, h2, hr_eq, hr'1, hr'2⟩

/-- Case I (`λ = μ = 0`): a non-parabolic `II-` surface with `r = 0` on `(a, b)` is minimal. -/
theorem typeIIMinus_caseI_minimal {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hr0 : ∀ s ∈ Set.Ioo a b, typeIIMinusR f φ s = 0) :
    IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  rw [isMinimalHypersurfaceOn_iff]; intro y hy
  obtain ⟨hnd, hunitN, _⟩ := (isNonParabolicOn_iff.mp hnp) y hy
  rw [mem_paramRect_iff] at hy; refine ⟨hnd, hunitN, ?_⟩
  obtain ⟨hf0, _, hφ'0⟩ :=
    typeIIMinus_angle_ne_zero ⟨y 1, hy.2⟩ hf hg hφ hg' hf' hnp (y 0) hy.1
  rw [← fin2_eta y, (typeIIMinus_curvatures hf hg hφ hg' hf' hy.1 hf0 (y 1)).2.2]
  have hr := hr0 (y 0) hy.1; rw [typeIIMinusR_def] at hr
  have hcosh0 : Real.cosh (φ (y 0)) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hsum : deriv φ (y 0) + Real.cosh (φ (y 0)) / f (y 0) = 0 := by
    field_simp [hφ'0, hcosh0, hf0] at hr ⊢; linarith
  rw [hsum]; ring

/-- Case II (`λ = μ ≠ 0`): the profile satisfies `f f' - g g' = 0` and `f² - g² = c² > 0`, so
the surface lies on an origin-centered pseudosphere `S²₁(0, c)` of positive radius `c`. -/
theorem typeIIMinus_caseII_pseudosphere {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ} {lam : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hlam : lam ≠ 0)
    (hr'1 : ∀ s ∈ Set.Ioo a b,
      deriv (typeIIMinusR f φ) s = deriv φ s *
        (-lam * f s * Real.sinh (φ s) + lam * g s * Real.cosh (φ s)))
    (hr'0 : ∀ s ∈ Set.Ioo a b, deriv (typeIIMinusR f φ) s = 0) :
    ∃ c : ℝ, 0 < c ∧
      IsOnPseudosphere lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c := by
  have hne := typeIIMinus_angle_ne_zero hJne hf hg hφ hg' hf' hnp
  let q : ℝ → ℝ := fun s ↦ f s ^ 2 - g s ^ 2
  have hq_diff : DifferentiableOn ℝ q (Set.Ioo a b) := fun s hs ↦
    (((contDiffOn_diffAt hf (by norm_num) hs).pow 2).sub
      ((contDiffOn_diffAt hg (by norm_num) hs).pow 2)).differentiableWithinAt
  have horth : ∀ s ∈ Set.Ioo a b, f s * Real.sinh (φ s) - g s * Real.cosh (φ s) = 0 := by
    intro s hs; obtain ⟨_, _, hφ'0⟩ := hne s hs
    have hprod : -deriv φ s * lam * (f s * Real.sinh (φ s) - g s * Real.cosh (φ s)) = 0 := by
      linarith [hr'1 s hs, hr'0 s hs]
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (neg_ne_zero.mpr hφ'0) hlam)
  have hq_deriv : ∀ s ∈ Set.Ioo a b, deriv q s = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.cosh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hqd : HasDerivAt q (2 * (f s * Real.sinh (φ s) - g s * Real.cosh (φ s))) s := by
      convert (hf_d.fun_pow 2).fun_sub (hg_d.fun_pow 2) using 1; ring
    rw [hqd.deriv]; linarith [horth s hs]
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hq_pos : 0 < q ((a + b) / 2) := by
    have hf0 := (hne _ hs₀).1
    have hcosh0 : Real.cosh (φ ((a + b) / 2)) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have h1 : f ((a + b) / 2) * Real.sinh (φ ((a + b) / 2)) =
        g ((a + b) / 2) * Real.cosh (φ ((a + b) / 2)) := by linarith [horth _ hs₀]
    have hmul : q ((a + b) / 2) * Real.cosh (φ ((a + b) / 2)) ^ 2 = f ((a + b) / 2) ^ 2 := by
      dsimp only [q]
      have hsq : g ((a + b) / 2) ^ 2 * Real.cosh (φ ((a + b) / 2)) ^ 2 =
          f ((a + b) / 2) ^ 2 * Real.sinh (φ ((a + b) / 2)) ^ 2 := by
        calc g ((a + b) / 2) ^ 2 * Real.cosh (φ ((a + b) / 2)) ^ 2
            = (g ((a + b) / 2) * Real.cosh (φ ((a + b) / 2))) ^ 2 := by ring
          _ = (f ((a + b) / 2) * Real.sinh (φ ((a + b) / 2))) ^ 2 := by rw [← h1]
          _ = f ((a + b) / 2) ^ 2 * Real.sinh (φ ((a + b) / 2)) ^ 2 := by ring
      have hc2 : Real.cosh (φ ((a + b) / 2)) ^ 2 - Real.sinh (φ ((a + b) / 2)) ^ 2 = 1 :=
        Real.cosh_sq_sub_sinh_sq _
      calc (f ((a + b) / 2) ^ 2 - g ((a + b) / 2) ^ 2) * Real.cosh (φ ((a + b) / 2)) ^ 2
          = f ((a + b) / 2) ^ 2 * Real.cosh (φ ((a + b) / 2)) ^ 2 -
            g ((a + b) / 2) ^ 2 * Real.cosh (φ ((a + b) / 2)) ^ 2 := by ring
        _ = f ((a + b) / 2) ^ 2 *
              (Real.cosh (φ ((a + b) / 2)) ^ 2 - Real.sinh (φ ((a + b) / 2)) ^ 2) := by
            rw [hsq]; ring
        _ = f ((a + b) / 2) ^ 2 := by rw [hc2, mul_one]
    nlinarith [sq_pos_of_ne_zero hf0, sq_pos_of_ne_zero hcosh0]
  refine ⟨Real.sqrt (q ((a + b) / 2)), Real.sqrt_pos.mpr hq_pos,
    isOnPseudosphere_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  rw [mem_pseudoSphere_iff, sub_zero, signedInner_lorentzPPMSign,
    Real.sq_sqrt (le_of_lt hq_pos)]
  simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two]
  have hq_eq : q (y 0) = q ((a + b) / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hq_diff hq_deriv hy.1 hs₀
  dsimp only [q] at hq_eq
  calc f (y 0) * Real.cos (y 1) * (f (y 0) * Real.cos (y 1)) +
        f (y 0) * Real.sin (y 1) * (f (y 0) * Real.sin (y 1)) - g (y 0) * g (y 0)
      = f (y 0) ^ 2 * (Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2) - g (y 0) ^ 2 := by ring
    _ = f (y 0) ^ 2 - g (y 0) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = q ((a + b) / 2) := hq_eq

/-- Hyperbolic-space exclusion on the `-1` branch: no `C³` Type II surface with `f'² - g'² = -1`
on `(a, b)` (`a < b`, `J` nonempty) can lie on `H²(0, c)` for any `c : ℝ`. -/
theorem typeIIMinus_no_hyperbolic {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hhyp : IsOnHyperbolicSpace lorentzPPMSign (typeIIParam f g) (paramRect (Set.Ioo a b) J) c) :
    False := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hsq : ∀ s ∈ Set.Ioo a b, f s ^ 2 - g s ^ 2 = -c ^ 2 := by
    intro s hs
    have hmem := (isOnHyperbolicSpace_iff.mp hhyp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoHyperbolicSphere_iff, sub_zero, signedInner_lorentzPPMSign] at hmem
    simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
    calc f s ^ 2 - g s ^ 2
        = f s ^ 2 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) - g s ^ 2 := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = f s * Real.cos θ₀ * (f s * Real.cos θ₀) +
          f s * Real.sin θ₀ * (f s * Real.sin θ₀) - g s * g s := by ring
      _ = -c ^ 2 := hmem
  have horth : ∀ s ∈ Set.Ioo a b, f s * deriv f s = g s * deriv g s := by
    intro s hs
    have hf_d := (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d := (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hqd : HasDerivAt (fun t ↦ f t ^ 2 - g t ^ 2)
        (2 * (f s * deriv f s - g s * deriv g s)) s := by
      convert (hf_d.fun_pow 2).fun_sub (hg_d.fun_pow 2) using 1; ring
    have hev : (fun t ↦ f t ^ 2 - g t ^ 2) =ᶠ[nhds s] fun _ ↦ -c ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hsq
    have h0 : 2 * (f s * deriv f s - g s * deriv g s) = 0 := by
      rw [← hqd.deriv, hev.deriv_eq, deriv_const]
    linarith
  have hsum0 : ∀ s ∈ Set.Ioo a b, f s ^ 2 + c ^ 2 * deriv f s ^ 2 + c ^ 2 = 0 := by
    intro s hs
    have hmul : (f s * deriv f s) ^ 2 = (g s * deriv g s) ^ 2 := by rw [horth s hs]
    nlinarith [hmul, hsq s hs, hunit s hs]
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hc0 : c = 0 := by
    have hs0 := hsum0 _ hs₀
    exact sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (f ((a + b) / 2)), sq_nonneg c, sq_nonneg (deriv f ((a + b) / 2))])
  have hf0 : ∀ s ∈ Set.Ioo a b, f s = 0 := fun s hs ↦ by
    have hs0 := hsum0 s hs
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c, sq_nonneg (deriv f s), sq_nonneg (f s)])
  have hg0 : ∀ s ∈ Set.Ioo a b, g s = 0 := fun s hs ↦ by
    have h := hsq s hs; rw [hf0 s hs, hc0] at h
    exact sq_eq_zero_iff.mp (by linarith)
  have hf'0 : deriv f ((a + b) / 2) = 0 := by
    have hev : f =ᶠ[nhds ((a + b) / 2)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hf0
    rw [hev.deriv_eq, deriv_const]
  have hg'0 : deriv g ((a + b) / 2) = 0 := by
    have hev : g =ᶠ[nhds ((a + b) / 2)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hg0
    rw [hev.deriv_eq, deriv_const]
  have hu := hunit _ hs₀; rw [hf'0, hg'0] at hu; norm_num at hu

/-- Cases III, IV, and V (`λ ≠ μ`): the reduced ODE system forces `cosh ∘ φ` to be constant on a
subinterval where `sinh ∘ φ ≠ 0`, contradicting `φ' ≠ 0`. -/
theorem typeIIMinus_casesIII_V_false {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ} {lam mu : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hne_lm : lam ≠ mu)
    (h1 : ∀ s ∈ Set.Ioo a b,
      typeIIMinusR f φ s * Real.cosh (φ s) +
        deriv (typeIIMinusR f φ) s * Real.sinh (φ s) / deriv φ s = lam * f s)
    (hr' : ∀ s ∈ Set.Ioo a b,
      deriv (typeIIMinusR f φ) s = (1 / 2) * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s)) :
    False := by
  have hne := typeIIMinus_angle_ne_zero hJne hf hg hφ hg' hf' hnp
  have hcosh_cont : ContinuousOn (fun s ↦ Real.cosh (φ s)) (Set.Ioo a b) :=
    Real.continuous_cosh.comp_continuousOn hφ.continuousOn
  have hsinh_cont : ContinuousOn (fun s ↦ Real.sinh (φ s)) (Set.Ioo a b) :=
    Real.continuous_sinh.comp_continuousOn hφ.continuousOn
  obtain ⟨s₀, hs₀, hsh₀⟩ := sinh_angle_not_identically_zero hab fun s hs ↦ (hne s hs).2.2
  obtain ⟨a', b', hab', hsub, hsh0_sub⟩ := exists_subinterval_ne_zero hsinh_cont hs₀ hsh₀
  have hφ_sub : ContDiffOn ℝ 2 φ (Set.Ioo a' b') := hφ.mono hsub
  let H : ℝ → ℝ := fun s ↦
    ((lam - mu) * Real.cosh (φ s) ^ 2 + (2 - lam + mu)) / deriv φ s +
      2 * (1 - lam) * f s / Real.cosh (φ s)
  have hH0 : ∀ s ∈ Set.Ioo a b, H s = 0 := by
    intro s hs; have hφ'0 := (hne s hs).2.2
    have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have e1 := h1 s hs; have e2 := hr' s hs; rw [typeIIMinusR_def, e2] at e1
    have hS2 : Real.sinh (φ s) ^ 2 = Real.cosh (φ s) ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (φ s)]
    dsimp only [H]; field_simp [hφ'0, hcosh0] at e1 ⊢; rw [hS2] at e1; linarith
  by_cases hlam1 : lam = 1
  · let P : Polynomial ℝ := Polynomial.C (1 - mu) * Polynomial.X ^ 2 + Polynomial.C (1 + mu)
    have hPne : P ≠ 0 := by
      intro h0
      have h00 : 1 + mu = 0 := by simpa [P] using congr_arg (Polynomial.eval 0) h0
      have h01 : (1 - mu) + (1 + mu) = 0 := by simpa [P] using congr_arg (Polynomial.eval 1) h0
      linarith
    have heval : ∀ s ∈ Set.Ioo a' b', P.eval (Real.cosh (φ s)) = 0 := by
      intro s hs; have hs' := hsub hs
      have hHs := hH0 s hs'; dsimp only [H] at hHs; rw [hlam1] at hHs
      have hφ'0 := (hne s hs').2.2
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      norm_num at hHs; linarith [hHs.resolve_right hφ'0]
    exact cosh_comp_not_const_of_angle hab' hφ_sub hsh0_sub (fun s hs ↦ (hne s (hsub hs)).2.2)
      (isConst_of_poly_eval_eq_zero_on_Ioo (hcosh_cont.mono hsub) hPne heval)
  · have h1mlam : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam1)
    let b₄ : ℝ := -lam * (lam - mu) ^ 2
    let b₂ : ℝ := (lam - mu) * (lam ^ 2 - lam * mu - 5 * lam - mu + 2)
    let b₀ : ℝ := 3 * lam ^ 2 - mu ^ 2 - 4 * lam - 4 * mu + 2 * lam * mu
    let P : Polynomial ℝ :=
      Polynomial.C b₄ * Polynomial.X ^ 4 + Polynomial.C b₂ * Polynomial.X ^ 2 + Polynomial.C b₀
    have hPne : P ≠ 0 := by
      intro h0
      have h00 : b₀ = 0 := by simpa [P] using congr_arg (Polynomial.eval 0) h0
      have h01 : b₄ + b₂ + b₀ = 0 := by simpa [P] using congr_arg (Polynomial.eval 1) h0
      have h02 : 16 * b₄ + 4 * b₂ + b₀ = 0 := by
        have hv' : b₄ * 2 ^ 4 + b₂ * 2 ^ 2 + b₀ = 0 := by
          simpa [P] using congr_arg (Polynomial.eval 2) h0
        linarith
      have hb4 : b₄ = 0 := by linarith
      have hb2 : b₂ = 0 := by linarith
      have hlam0 : lam = 0 :=
        neg_eq_zero.mp ((mul_eq_zero.mp hb4).resolve_right
          (pow_ne_zero 2 (sub_ne_zero.mpr hne_lm)))
      have hmu_fac : mu * (mu + 4) = 0 := by dsimp only [b₀] at h00; rw [hlam0] at h00; linarith
      have hmu4 : mu = -4 := by
        have hm := (mul_eq_zero.mp hmu_fac).resolve_left fun h ↦ hne_lm (hlam0.trans h.symm)
        linarith
      dsimp only [b₂] at hb2; rw [hlam0, hmu4] at hb2; norm_num at hb2
    have hPeval : ∀ s ∈ Set.Ioo a' b', P.eval (Real.cosh (φ s)) = 0 := by
      intro s hs; have hs' := hsub hs
      have hφ'0 := (hne s hs').2.2
      have hsh0 := hsh0_sub s hs
      have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
      have hφ_at := contDiffOn_diffAt hφ (by norm_num) hs'
      have hφ1_at := contDiffOn_deriv_diffAt hφ hs'
      have hf_at : HasDerivAt f (Real.sinh (φ s)) s := by
        rw [← hf' s hs']; exact (contDiffOn_diffAt hf (by norm_num) hs').hasDerivAt
      have hcosh_d : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt
      have hnum1 : HasDerivAt (fun t ↦ (lam - mu) * Real.cosh (φ t) ^ 2 + (2 - lam + mu))
          (2 * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s) * deriv φ s) s := by
        convert ((hcosh_d.fun_pow 2).const_mul (lam - mu)).add_const (2 - lam + mu) using 1
        ring
      have ht1 := hnum1.div hφ1_at.hasDerivAt hφ'0
      have ht2 := (hf_at.const_mul (2 * (1 - lam))).div hcosh_d hcosh0
      have hHd : deriv H s =
          (2 * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s) * deriv φ s * deriv φ s -
            ((lam - mu) * Real.cosh (φ s) ^ 2 + (2 - lam + mu)) * deriv (deriv φ) s) /
              deriv φ s ^ 2 +
          (2 * (1 - lam) * Real.sinh (φ s) * Real.cosh (φ s) -
            2 * (1 - lam) * f s * (Real.sinh (φ s) * deriv φ s)) / Real.cosh (φ s) ^ 2 :=
        (ht1.add ht2).deriv
      have hHd0 : deriv H s = 0 := by
        have hev : H =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs') hH0
        rw [hev.deriv_eq, deriv_const]
      have hr'eq : -deriv (deriv φ) s / deriv φ s ^ 2 + Real.sinh (φ s) / Real.cosh (φ s) -
          f s * deriv φ s * Real.sinh (φ s) / Real.cosh (φ s) ^ 2 =
          (1 / 2) * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s) := by
        rw [← (typeIIMinusR_hasDerivAt hf hφ hf' hs' hφ'0).deriv, hr' s hs']
      have hq_eq : deriv (deriv φ) s =
          deriv φ s ^ 2 * (Real.sinh (φ s) / Real.cosh (φ s) -
            f s * deriv φ s * Real.sinh (φ s) / Real.cosh (φ s) ^ 2 -
            (1 / 2) * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s)) := by
        field_simp [hφ'0, hcosh0] at hr'eq ⊢; linarith
      have hf_eq : f s =
          -((lam - mu) * Real.cosh (φ s) ^ 2 + (2 - lam + mu)) * Real.cosh (φ s) /
            (2 * (1 - lam) * deriv φ s) := by
        have hHs := hH0 s hs'; dsimp only [H] at hHs
        field_simp [hφ'0, hcosh0, h1mlam] at hHs ⊢; linarith
      rw [hHd0] at hHd
      have hHd' := hHd.symm; rw [hq_eq, hf_eq] at hHd'
      have hmul : 2 * (1 - lam) * Real.cosh (φ s) *
          ((2 * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s) * deriv φ s * deriv φ s -
            ((lam - mu) * Real.cosh (φ s) ^ 2 + (2 - lam + mu)) *
              (deriv φ s ^ 2 * (Real.sinh (φ s) / Real.cosh (φ s) -
                -((lam - mu) * Real.cosh (φ s) ^ 2 + (2 - lam + mu)) * Real.cosh (φ s) /
                  (2 * (1 - lam) * deriv φ s) * deriv φ s * Real.sinh (φ s) /
                  Real.cosh (φ s) ^ 2 -
                (1 / 2) * (lam - mu) * Real.cosh (φ s) * Real.sinh (φ s)))) /
              deriv φ s ^ 2 +
            (2 * (1 - lam) * Real.sinh (φ s) * Real.cosh (φ s) -
              2 * (1 - lam) *
                (-((lam - mu) * Real.cosh (φ s) ^ 2 + (2 - lam + mu)) * Real.cosh (φ s) /
                  (2 * (1 - lam) * deriv φ s)) *
                (Real.sinh (φ s) * deriv φ s)) / Real.cosh (φ s) ^ 2) = 0 := by
        rw [hHd', mul_zero]
      field_simp [hφ'0, hcosh0, h1mlam] at hmul
      have hSmul : Real.sinh (φ s) * P.eval (Real.cosh (φ s)) = 0 := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, b₄, b₂, b₀]
        calc Real.sinh (φ s) *
              (-lam * (lam - mu) ^ 2 * Real.cosh (φ s) ^ 4 +
                (lam - mu) * (lam ^ 2 - lam * mu - 5 * lam - mu + 2) * Real.cosh (φ s) ^ 2 +
                (3 * lam ^ 2 - mu ^ 2 - 4 * lam - 4 * mu + 2 * lam * mu))
            = _ := by ring
          _ = 0 := hmul
      exact (mul_eq_zero.mp hSmul).resolve_left hsh0
    exact cosh_comp_not_const_of_angle hab' hφ_sub hsh0_sub (fun s hs ↦ (hne s (hsub hs)).2.2)
      (isConst_of_poly_eval_eq_zero_on_Ioo (hcosh_cont.mono hsub) hPne hPeval)

/-! ### 2. Minimal Integration on the `-1` Branch -/

/-- Every non-parabolic minimal `II-` surface of revolution is an open part of a catenoid of the
3rd kind (`x² + y² = (a cos((z - g₀)/a))²`). -/
theorem typeIIMinus_minimal_isCatenoidThirdKind {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = -1)
    (hg_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv g s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidThirdKind (typeIIParam f g) (paramRect (Set.Ioo a b) J) := by
  have hunit' : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1 := fun s hs ↦ by
    linarith [hunit s hs]
  obtain ⟨φ, hφ, hg', hf'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hf hunit' hg_pos
  have hne := typeIIMinus_angle_ne_zero hJne hf hg hφ hg' hf' hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hmin_eq : ∀ s ∈ Set.Ioo a b, f s * deriv φ s = -Real.cosh (φ s) := by
    intro s hs; have hf0 := (hne s hs).1
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rw [(typeIIMinus_curvatures hf hg hφ hg' hf' hs hf0 θ₀).2.2] at hH0
    field_simp [hf0] at hH0; linarith
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hfg'_diff : DifferentiableOn ℝ (fun s ↦ f s * deriv g s) (Set.Ioo a b) := fun s hs ↦
    ((contDiffOn_diffAt hf (by norm_num) hs).mul
      (contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs)).differentiableWithinAt
  have hfg'_deriv : ∀ s ∈ Set.Ioo a b, deriv (fun t ↦ f t * deriv g t) s = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg1_d : HasDerivAt (deriv g) (Real.sinh (φ s) * deriv φ s) s :=
      ((Real.hasDerivAt_cosh (φ s)).comp s
        (contDiffOn_diffAt hφ (by norm_num) hs).hasDerivAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hg')
    rw [(hf_d.fun_mul hg1_d).deriv, hg' s hs]
    calc Real.sinh (φ s) * Real.cosh (φ s) + f s * (Real.sinh (φ s) * deriv φ s)
        = Real.sinh (φ s) * (Real.cosh (φ s) + f s * deriv φ s) := by ring
      _ = Real.sinh (φ s) * (Real.cosh (φ s) + -Real.cosh (φ s)) := by rw [hmin_eq s hs]
      _ = 0 := by ring
  let C : ℝ := f ((a + b) / 2) * deriv g ((a + b) / 2)
  have hCne : C ≠ 0 := mul_ne_zero (hne _ hs₀).1 (hne _ hs₀).2.1
  have hfg'_const : ∀ s ∈ Set.Ioo a b, f s * deriv g s = C := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hfg'_diff hfg'_deriv hs hs₀
  have hff'_diff : DifferentiableOn ℝ (fun s ↦ f s * deriv f s + s) (Set.Ioo a b) := fun s hs ↦
    (((contDiffOn_diffAt hf (by norm_num) hs).mul
      (contDiffOn_deriv_diffAt (hf.of_le (by norm_num)) hs)).add
        differentiableAt_id).differentiableWithinAt
  have hff'_deriv : ∀ s ∈ Set.Ioo a b, deriv (fun t ↦ f t * deriv f t + t) s = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hf1_d : HasDerivAt (deriv f) (Real.cosh (φ s) * deriv φ s) s :=
      ((Real.hasDerivAt_sinh (φ s)).comp s
        (contDiffOn_diffAt hφ (by norm_num) hs).hasDerivAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hf')
    rw [((hf_d.fun_mul hf1_d).fun_add (hasDerivAt_id' s)).deriv, hf' s hs]
    calc Real.sinh (φ s) * Real.sinh (φ s) + f s * (Real.cosh (φ s) * deriv φ s) + 1
        = Real.sinh (φ s) ^ 2 + (f s * deriv φ s) * Real.cosh (φ s) + 1 := by ring
      _ = 1 - (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by rw [hmin_eq s hs]; ring
      _ = 0 := by rw [Real.cosh_sq_sub_sinh_sq, sub_self]
  let s₀ : ℝ := f ((a + b) / 2) * deriv f ((a + b) / 2) + (a + b) / 2
  have hff'_eq : ∀ s ∈ Set.Ioo a b, f s * Real.sinh (φ s) = s₀ - s := fun s hs ↦ by
    have hconst : f s * deriv f s + s = s₀ :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hff'_diff hff'_deriv hs hs₀
    rw [← hf' s hs]; linarith
  let U : ℝ → ℝ := fun s ↦ (s - s₀) * Real.cos (g s / C) - f s * Real.sin (g s / C)
  let V : ℝ → ℝ := fun s ↦ (s - s₀) * Real.sin (g s / C) + f s * Real.cos (g s / C)
  have hU_d : ∀ s ∈ Set.Ioo a b, HasDerivAt U 0 s := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.cosh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hc_d := (Real.hasDerivAt_cos (g s / C)).comp s (hg_d.div_const C)
    have hs_d := (Real.hasDerivAt_sin (g s / C)).comp s (hg_d.div_const C)
    refine ((((hasDerivAt_id' s).sub_const s₀).fun_mul hc_d).fun_sub
      (hf_d.fun_mul hs_d)).congr_deriv ?_
    have hfC : f s * Real.cosh (φ s) = C := by rw [← hg' s hs]; exact hfg'_const s hs
    have hfs : s - s₀ = -(f s * Real.sinh (φ s)) := by linarith [hff'_eq s hs]
    dsimp only [Function.comp_def]
    rw [hfs]; field_simp [hCne]
    calc _ = (Real.cos (g s / C) - Real.sin (g s / C) * Real.sinh (φ s)) *
            (C - f s * Real.cosh (φ s)) := by ring
      _ = _ := by rw [hfC]; ring
  have hV_d : ∀ s ∈ Set.Ioo a b, HasDerivAt V 0 s := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.cosh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hc_d := (Real.hasDerivAt_cos (g s / C)).comp s (hg_d.div_const C)
    have hs_d := (Real.hasDerivAt_sin (g s / C)).comp s (hg_d.div_const C)
    refine ((((hasDerivAt_id' s).sub_const s₀).fun_mul hs_d).fun_add
      (hf_d.fun_mul hc_d)).congr_deriv ?_
    have hfC : f s * Real.cosh (φ s) = C := by rw [← hg' s hs]; exact hfg'_const s hs
    have hfs : s - s₀ = -(f s * Real.sinh (φ s)) := by linarith [hff'_eq s hs]
    dsimp only [Function.comp_def]
    rw [hfs]; field_simp [hCne]
    calc _ = (Real.sin (g s / C) + Real.cos (g s / C) * Real.sinh (φ s)) *
            (C - f s * Real.cosh (φ s)) := by ring
      _ = _ := by rw [hfC]; ring
  let U₀ : ℝ := U ((a + b) / 2)
  let V₀ : ℝ := V ((a + b) / 2)
  have hU_eq : ∀ s ∈ Set.Ioo a b, U s = U₀ := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hU_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hU_d t ht).deriv) hs hs₀
  have hV_eq : ∀ s ∈ Set.Ioo a b, V s = V₀ := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hV_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hV_d t ht).deriv) hs hs₀
  have hC_pos : 0 < |C| := abs_pos.mpr hCne
  have hUV_sq : U₀ ^ 2 + V₀ ^ 2 = |C| ^ 2 := by
    have hfC : f ((a + b) / 2) * Real.cosh (φ ((a + b) / 2)) = C := by
      rw [← hg' _ hs₀]
    have hfs : (a + b) / 2 - s₀ = -(f ((a + b) / 2) * Real.sinh (φ ((a + b) / 2))) := by
      linarith [hff'_eq _ hs₀]
    dsimp only [U₀, V₀, U, V]
    have hC2 : Real.sinh (φ ((a + b) / 2)) ^ 2 + 1 = Real.cosh (φ ((a + b) / 2)) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (φ ((a + b) / 2))]
    calc (((a + b) / 2 - s₀) * Real.cos (g ((a + b) / 2) / C) -
            f ((a + b) / 2) * Real.sin (g ((a + b) / 2) / C)) ^ 2 +
          (((a + b) / 2 - s₀) * Real.sin (g ((a + b) / 2) / C) +
            f ((a + b) / 2) * Real.cos (g ((a + b) / 2) / C)) ^ 2
        = ((a + b) / 2 - s₀) ^ 2 *
            (Real.sin (g ((a + b) / 2) / C) ^ 2 + Real.cos (g ((a + b) / 2) / C) ^ 2) +
          f ((a + b) / 2) ^ 2 *
            (Real.sin (g ((a + b) / 2) / C) ^ 2 + Real.cos (g ((a + b) / 2) / C) ^ 2) := by ring
      _ = ((a + b) / 2 - s₀) ^ 2 + f ((a + b) / 2) ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
      _ = f ((a + b) / 2) ^ 2 * (Real.sinh (φ ((a + b) / 2)) ^ 2 + 1) := by rw [hfs]; ring
      _ = (f ((a + b) / 2) * Real.cosh (φ ((a + b) / 2))) ^ 2 := by rw [hC2]; ring
      _ = |C| ^ 2 := by rw [hfC, sq_abs]
  let u : ℝ := V₀ / |C|
  let v : ℝ := U₀ / |C|
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]; rw [div_pow, div_pow, ← add_div, add_comm (V₀ ^ 2), hUV_sq,
      div_self (pow_ne_zero 2 hC_pos.ne')]
  have hu_bd : -1 ≤ u ∧ u ≤ 1 := by
    have hsq : u ^ 2 ≤ 1 := by linarith [sq_nonneg v]
    exact abs_le.mp (by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq)
  let α : ℝ := if 0 ≤ v then Real.arccos u else -Real.arccos u
  have hcos_α : Real.cos α = u := by
    dsimp only [α]; split_ifs <;> simp [Real.cos_arccos hu_bd.1 hu_bd.2]
  have hsin_α : Real.sin α = v := by
    have h1u : 1 - u ^ 2 = v ^ 2 := by linarith
    dsimp only [α]; split_ifs with hv
    · rw [Real.sin_arccos, h1u, Real.sqrt_sq hv]
    · rw [Real.sin_neg, Real.sin_arccos, h1u, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hv)]
      ring
  have hV₀ : V₀ = |C| * Real.cos α := by
    dsimp only [u] at hcos_α; rw [hcos_α]; field_simp [hC_pos.ne']
  have hU₀ : U₀ = |C| * Real.sin α := by
    dsimp only [v] at hsin_α; rw [hsin_α]; field_simp [hC_pos.ne']
  rw [isCatenoidThirdKind_def]
  refine ⟨|C|, -C * α, hC_pos, fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  simp only [typeIIParam_zero, typeIIParam_one, typeIIParam_two]
  have hf_rec : f (y 0) = V₀ * Real.cos (g (y 0) / C) - U₀ * Real.sin (g (y 0) / C) := by
    have h1 := hU_eq (y 0) hy.1; have h2 := hV_eq (y 0) hy.1; dsimp only [U, V] at h1 h2
    calc f (y 0) = f (y 0) * (Real.sin (g (y 0) / C) ^ 2 + Real.cos (g (y 0) / C) ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = ((y 0 - s₀) * Real.sin (g (y 0) / C) + f (y 0) * Real.cos (g (y 0) / C)) *
            Real.cos (g (y 0) / C) -
          ((y 0 - s₀) * Real.cos (g (y 0) / C) - f (y 0) * Real.sin (g (y 0) / C)) *
            Real.sin (g (y 0) / C) := by ring
      _ = V₀ * Real.cos (g (y 0) / C) - U₀ * Real.sin (g (y 0) / C) := by rw [h1, h2]
  have hf_cos : f (y 0) = |C| * Real.cos (g (y 0) / C + α) := by
    rw [hf_rec, hV₀, hU₀, Real.cos_add]; ring
  have hcos_sq : Real.cos (g (y 0) / C + α) ^ 2 = Real.cos ((g (y 0) - -C * α) / |C|) ^ 2 := by
    rcases lt_or_gt_of_ne hCne with hneg | hpos
    · rw [abs_of_neg hneg,
        show (g (y 0) - -C * α) / -C = -(g (y 0) / C + α) by field_simp [hCne]; ring,
        Real.cos_neg]
    · rw [abs_of_pos hpos,
        show (g (y 0) - -C * α) / C = g (y 0) / C + α by field_simp [hCne]; ring]
  have hf2 : f (y 0) ^ 2 = (|C| * Real.cos ((g (y 0) - -C * α) / |C|)) ^ 2 := by
    rw [hf_cos, mul_pow, mul_pow, hcos_sq]
  calc (f (y 0) * Real.cos (y 1)) ^ 2 + (f (y 0) * Real.sin (y 1)) ^ 2
      = f (y 0) ^ 2 * (Real.cos (y 1) ^ 2 + Real.sin (y 1) ^ 2) := by ring
    _ = f (y 0) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = (|C| * Real.cos ((g (y 0) - -C * α) / |C|)) ^ 2 := hf2

end Papers.arxiv_2208_12578
