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

public import Papers.arxiv_2208_12578.TypeIBForms

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Type IB+ Surfaces of Revolution (`g'^2 - f'^2 = +1`): Matrix Reduction and Cases I--V

Matrix reduction (`A = diag(λ, μ, λ)`) and the five-case ODE elimination (`Cases I--V`) for
non-parabolic spacelike Type IB surfaces (`IB+`: `f' = sinh φ`, `g' = cosh φ`) satisfying
`Δ^{III} x = A x` in `arXiv:2208.12578v1` (Section 2, line 141).

## Main declarations

- `typeIBPlus_matrix_diag`, `typeIBPlus_caseI_minimal`, `typeIBPlus_caseII_hyperbolic`,
  `typeIBPlus_casesIII_V_false`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 2, line 141):
  spacelike Type IB branch (`g'^2 - f'^2 = +1`), minimal case (`λ = μ = 0`), hyperbolic space
  `H^2(0, c)` (`λ = μ ≠ 0`), and `λ ≠ μ` polynomial elimination.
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
    DifferentiableAt ℝ (deriv h) s := by
  have h1 : ContDiffOn ℝ 1 (deriv h) (Set.Ioo a b) :=
    hh.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact contDiffOn_diffAt h1 (by norm_num) hs

private lemma cosh_comp_not_const_of_deriv_ne_zero {a b : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hφ'0 : ∀ s ∈ Set.Ioo a b, deriv φ s ≠ 0)
    (hconst : ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b,
      Real.cosh (φ s) = Real.cosh (φ t)) : False := by
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hφ_zero : ∀ s ∈ Set.Ioo a b, φ s = 0 := by
    intro s hs
    have hd : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_cosh (φ s)).comp s (contDiffOn_diffAt hφ (by norm_num) hs).hasDerivAt
    have hev : (fun t ↦ Real.cosh (φ t)) =ᶠ[nhds s] fun _ ↦ Real.cosh (φ ((a + b) / 2)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ hconst t ht _ hs₀
    have h0 : Real.sinh (φ s) * deriv φ s = 0 := by rw [← hd.deriv, hev.deriv_eq, deriv_const]
    exact Real.sinh_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (hφ'0 s hs))
  have hevφ : φ =ᶠ[nhds ((a + b) / 2)] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hφ_zero
  exact hφ'0 _ hs₀ (by rw [hevφ.deriv_eq, deriv_const])

/-- Matrix reduction on the `IB+` branch: `A = diag(λ, μ, λ)` and reduced profile ODEs. -/
theorem typeIBPlus_matrix_diag {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hA : SatisfiesMatrixLaplaceIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) A
      (paramRect (Set.Ioo a b) J)) :
    let r := typeIBPlusR f φ
    let lam := A 0 0
    let mu := A 1 1
    A = Matrix.diagonal ![lam, mu, lam] ∧
    (∀ s ∈ Set.Ioo a b,
      -(r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s) = lam * f s) ∧
    (∀ s ∈ Set.Ioo a b,
      -(r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s) = mu * g s) ∧
    (∀ s ∈ Set.Ioo a b,
      r s = mu * g s * Real.sinh (φ s) - lam * f s * Real.cosh (φ s)) ∧
    (∀ s ∈ Set.Ioo a b,
      deriv r s = deriv φ s * (lam * f s * Real.sinh (φ s) - mu * g s * Real.cosh (φ s))) ∧
    (∀ s ∈ Set.Ioo a b,
      deriv r s = (1 / 2) * (mu - lam) * Real.cosh (φ s) * Real.sinh (φ s)) := by
  have hne := typeIBPlus_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  let r := typeIBPlusR f φ
  let α : ℝ → ℝ := fun s ↦ -(r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s)
  let β : ℝ → ℝ := fun s ↦ -(r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s)
  have hrow0 : ∀ s ∈ Set.Ioo a b,
      A 0 1 * g s = 0 ∧ A 0 2 * f s = 0 ∧ A 0 0 * f s - α s = 0 := by
    intro s hs
    obtain ⟨_, _, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cosh_sinh_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 0
    have hL := (typeIBPlus_thirdFundLaplacianVec hf hg hφ hf' hg' hs hφ'0 θ).1
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIBParam_zero, typeIBParam_one, typeIBParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hrow1 : ∀ s ∈ Set.Ioo a b,
      A 1 1 * g s - β s = 0 ∧ A 1 2 * f s = 0 ∧ A 1 0 * f s = 0 := by
    intro s hs
    obtain ⟨_, _, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cosh_sinh_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 1
    have hL := (typeIBPlus_thirdFundLaplacianVec hf hg hφ hf' hg' hs hφ'0 θ).2.1
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIBParam_zero, typeIBParam_one, typeIBParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hrow2 : ∀ s ∈ Set.Ioo a b,
      A 2 1 * g s = 0 ∧ A 2 2 * f s - α s = 0 ∧ A 2 0 * f s = 0 := by
    intro s hs
    obtain ⟨_, _, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cosh_sinh_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 2
    have hL := (typeIBPlus_thirdFundLaplacianVec hf hg hφ hf' hg' hs hφ'0 θ).2.2
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIBParam_zero, typeIBParam_one, typeIBParam_two,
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
  have hA01 : A 0 1 = 0 := (mul_eq_zero.mp (hrow0 s₁ hs₁).1).resolve_right hg₁
  have hA02 : A 0 2 = 0 := (mul_eq_zero.mp (hrow0 _ hs₀).2.1).resolve_right hf₀
  have hA10 : A 1 0 = 0 := (mul_eq_zero.mp (hrow1 _ hs₀).2.2).resolve_right hf₀
  have hA12 : A 1 2 = 0 := (mul_eq_zero.mp (hrow1 _ hs₀).2.1).resolve_right hf₀
  have hA20 : A 2 0 = 0 := (mul_eq_zero.mp (hrow2 _ hs₀).2.2).resolve_right hf₀
  have hA21 : A 2 1 = 0 := (mul_eq_zero.mp (hrow2 s₁ hs₁).1).resolve_right hg₁
  have hA22 : A 2 2 = A 0 0 := by
    have hdiff : (A 2 2 - A 0 0) * f ((a + b) / 2) = 0 := by
      linarith [(hrow0 _ hs₀).2.2, (hrow2 _ hs₀).2.1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hf₀)
  have hAdiag : A = Matrix.diagonal ![A 0 0, A 1 1, A 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA01, hA02, hA10, hA12, hA20, hA21, hA22]
  have h1 : ∀ s ∈ Set.Ioo a b, α s = A 0 0 * f s := fun s hs ↦ by linarith [(hrow0 s hs).2.2]
  have h2 : ∀ s ∈ Set.Ioo a b, β s = A 1 1 * g s := fun s hs ↦ by linarith [(hrow1 s hs).1]
  have hr : ∀ s ∈ Set.Ioo a b,
      r s = A 1 1 * g s * Real.sinh (φ s) - A 0 0 * f s * Real.cosh (φ s) := by
    intro s hs
    have e1 := h1 s hs; have e2 := h2 s hs; dsimp only [α, β] at e1 e2
    calc r s = r s * (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by
          rw [Real.cosh_sq_sub_sinh_sq, mul_one]
      _ = Real.sinh (φ s) *
            -(r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s) -
          Real.cosh (φ s) *
            -(r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s) := by ring
      _ = Real.sinh (φ s) * (A 1 1 * g s) - Real.cosh (φ s) * (A 0 0 * f s) := by rw [e1, e2]
      _ = A 1 1 * g s * Real.sinh (φ s) - A 0 0 * f s * Real.cosh (φ s) := by ring
  have hr'1 : ∀ s ∈ Set.Ioo a b, deriv r s =
      deriv φ s * (A 0 0 * f s * Real.sinh (φ s) - A 1 1 * g s * Real.cosh (φ s)) := by
    intro s hs
    obtain ⟨_, _, hφ'0⟩ := hne s hs
    have e1 := h1 s hs; have e2 := h2 s hs; dsimp only [α, β] at e1 e2
    have hmul : deriv r s / deriv φ s =
        A 0 0 * f s * Real.sinh (φ s) - A 1 1 * g s * Real.cosh (φ s) := by
      calc deriv r s / deriv φ s
          = (deriv r s / deriv φ s) * (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by
            rw [Real.cosh_sq_sub_sinh_sq, mul_one]
        _ = Real.sinh (φ s) *
              -(r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s) -
            Real.cosh (φ s) *
              -(r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s) := by ring
        _ = Real.sinh (φ s) * (A 0 0 * f s) - Real.cosh (φ s) * (A 1 1 * g s) := by rw [e1, e2]
        _ = A 0 0 * f s * Real.sinh (φ s) - A 1 1 * g s * Real.cosh (φ s) := by ring
    field_simp [hφ'0] at hmul; linarith
  have hr'2 : ∀ s ∈ Set.Ioo a b,
      deriv r s = (1 / 2) * (A 1 1 - A 0 0) * Real.cosh (φ s) * Real.sinh (φ s) := by
    intro s hs
    have hf_at : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_at : HasDerivAt g (Real.cosh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hsinh_d : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
    have hcosh_d : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt
    have hrhs_d : HasDerivAt
        (fun t ↦ A 1 1 * g t * Real.sinh (φ t) - A 0 0 * f t * Real.cosh (φ t))
        ((A 1 1 * Real.cosh (φ s)) * Real.sinh (φ s) +
          (A 1 1 * g s) * (Real.cosh (φ s) * deriv φ s) -
          ((A 0 0 * Real.sinh (φ s)) * Real.cosh (φ s) +
            (A 0 0 * f s) * (Real.sinh (φ s) * deriv φ s))) s :=
      ((hg_at.const_mul (A 1 1)).fun_mul hsinh_d).fun_sub
        ((hf_at.const_mul (A 0 0)).fun_mul hcosh_d)
    have hev : r =ᶠ[nhds s]
        fun t ↦ A 1 1 * g t * Real.sinh (φ t) - A 0 0 * f t * Real.cosh (φ t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hr
    have hrd : deriv r s = (A 1 1 - A 0 0) * Real.cosh (φ s) * Real.sinh (φ s) -
        deriv φ s * (A 0 0 * f s * Real.sinh (φ s) - A 1 1 * g s * Real.cosh (φ s)) := by
      rw [(hrhs_d.congr_of_eventuallyEq hev).deriv]; ring
    linarith [hrd, hr'1 s hs]
  exact ⟨hAdiag, h1, h2, hr, hr'1, hr'2⟩

/-- Case I (`λ = μ = 0`) on `IB+`: `r = 0` implies the surface is minimal. -/
theorem typeIBPlus_caseI_minimal {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hr0 : ∀ s ∈ Set.Ioo a b, typeIBPlusR f φ s = 0) :
    IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J) := by
  rw [isMinimalHypersurfaceOn_iff]
  intro y hy
  obtain ⟨hnd, hunitN, _⟩ := (isNonParabolicOn_iff.mp hnp) y hy
  rw [mem_paramRect_iff] at hy
  refine ⟨hnd, hunitN, ?_⟩
  obtain ⟨hf0, _, hφ'0⟩ :=
    typeIBPlus_angle_ne_zero ⟨y 1, hy.2⟩ hf hg hφ hf' hg' hnp (y 0) hy.1
  rw [← fin2_eta y, (typeIBPlus_curvatures hf hg hφ hf' hg' hy.1 hf0 (y 1)).2.2]
  have hr := hr0 (y 0) hy.1
  rw [typeIBPlusR_def] at hr
  have hcosh0 : Real.cosh (φ (y 0)) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hsum : deriv φ (y 0) + Real.cosh (φ (y 0)) / f (y 0) = 0 := by
    field_simp [hφ'0, hcosh0, hf0] at hr ⊢; linarith
  rw [hsum]; ring

/-- Case II (`λ = μ ≠ 0`) on `IB+`: `f f' - g g' = 0` forces `g^2 - f^2 = -c^2 < 0`, so the
surface lies on the origin-centered hyperbolic space `H^2(0, c)` (`c > 0`). -/
theorem typeIBPlus_caseII_hyperbolic {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ} {lam : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hlam : lam ≠ 0)
    (hr'1 : ∀ s ∈ Set.Ioo a b, deriv (typeIBPlusR f φ) s =
      deriv φ s * (lam * f s * Real.sinh (φ s) - lam * g s * Real.cosh (φ s)))
    (hr'2 : ∀ s ∈ Set.Ioo a b, deriv (typeIBPlusR f φ) s = 0) :
    ∃ c : ℝ, 0 < c ∧
      IsOnHyperbolicSpace lorentzPPMSign (typeIBParam f g) (paramRect (Set.Ioo a b) J) c := by
  have hne := typeIBPlus_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  have horth : ∀ s ∈ Set.Ioo a b, f s * Real.sinh (φ s) - g s * Real.cosh (φ s) = 0 := by
    intro s hs
    obtain ⟨_, _, hφ'0⟩ := hne s hs
    have hprod : deriv φ s * lam * (f s * Real.sinh (φ s) - g s * Real.cosh (φ s)) = 0 := by
      linarith [hr'1 s hs, hr'2 s hs]
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hφ'0 hlam)
  let q : ℝ → ℝ := fun s ↦ f s ^ 2 - g s ^ 2
  have hq_diff : DifferentiableOn ℝ q (Set.Ioo a b) := fun s hs ↦
    (((contDiffOn_diffAt hf (by norm_num) hs).pow 2).sub
      ((contDiffOn_diffAt hg (by norm_num) hs).pow 2)).differentiableWithinAt
  have hq_deriv : ∀ s ∈ Set.Ioo a b, deriv q s = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.sinh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.cosh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hqd : HasDerivAt q (2 * (f s * Real.sinh (φ s) - g s * Real.cosh (φ s))) s := by
      have h := (hf_d.fun_pow 2).fun_sub (hg_d.fun_pow 2)
      convert h using 1; ring
    rw [hqd.deriv, horth s hs, mul_zero]
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hq_pos : 0 < q ((a + b) / 2) := by
    have hmul : Real.cosh (φ ((a + b) / 2)) ^ 2 * q ((a + b) / 2) = f ((a + b) / 2) ^ 2 := by
      have hg_eq : g ((a + b) / 2) * Real.cosh (φ ((a + b) / 2)) =
          f ((a + b) / 2) * Real.sinh (φ ((a + b) / 2)) := by linarith [horth _ hs₀]
      calc Real.cosh (φ ((a + b) / 2)) ^ 2 * (f ((a + b) / 2) ^ 2 - g ((a + b) / 2) ^ 2)
          = f ((a + b) / 2) ^ 2 * Real.cosh (φ ((a + b) / 2)) ^ 2 -
            (g ((a + b) / 2) * Real.cosh (φ ((a + b) / 2))) ^ 2 := by ring
        _ = f ((a + b) / 2) ^ 2 * (Real.cosh (φ ((a + b) / 2)) ^ 2 -
            Real.sinh (φ ((a + b) / 2)) ^ 2) := by rw [hg_eq]; ring
        _ = f ((a + b) / 2) ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
    have hpos : 0 < Real.cosh (φ ((a + b) / 2)) ^ 2 * q ((a + b) / 2) := by
      rw [hmul]; exact sq_pos_of_ne_zero (hne _ hs₀).1
    exact pos_of_mul_pos_right hpos (sq_nonneg _)
  refine ⟨Real.sqrt (q ((a + b) / 2)), Real.sqrt_pos.mpr hq_pos,
    isOnHyperbolicSpace_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  rw [mem_pseudoHyperbolicSphere_iff, sub_zero, signedInner_lorentzPPMSign,
    Real.sq_sqrt (le_of_lt hq_pos)]
  simp only [typeIBParam_zero, typeIBParam_one, typeIBParam_two]
  have hq_eq : q (y 0) = q ((a + b) / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hq_diff hq_deriv hy.1 hs₀
  dsimp only [q] at hq_eq
  calc f (y 0) * Real.sinh (y 1) * (f (y 0) * Real.sinh (y 1)) + g (y 0) * g (y 0) -
        f (y 0) * Real.cosh (y 1) * (f (y 0) * Real.cosh (y 1))
      = g (y 0) ^ 2 - f (y 0) ^ 2 * (Real.cosh (y 1) ^ 2 - Real.sinh (y 1) ^ 2) := by ring
    _ = -(f (y 0) ^ 2 - g (y 0) ^ 2) := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]; ring
    _ = -q ((a + b) / 2) := by rw [hq_eq]

/-- Cases III--V (`λ ≠ μ`) on `IB+`: the reduced ODE system forces `cosh ∘ φ` to be a root of a
nonzero real polynomial on `(a, b)`, contradicting `φ' ≠ 0`. -/
theorem typeIBPlus_casesIII_V_false {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ} {lam mu : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hne_lm : lam ≠ mu)
    (h1 : ∀ s ∈ Set.Ioo a b,
      -(typeIBPlusR f φ s * Real.cosh (φ s) +
        deriv (typeIBPlusR f φ) s * Real.sinh (φ s) / deriv φ s) = lam * f s)
    (h3 : ∀ s ∈ Set.Ioo a b,
      deriv (typeIBPlusR f φ) s = (1 / 2) * (mu - lam) * Real.cosh (φ s) * Real.sinh (φ s)) :
    False := by
  have hne := typeIBPlus_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  have hcosh_cont : ContinuousOn (fun s ↦ Real.cosh (φ s)) (Set.Ioo a b) :=
    Real.continuous_cosh.comp_continuousOn hφ.continuousOn
  let H : ℝ → ℝ := fun s ↦
    ((mu - lam) * Real.sinh (φ s) ^ 2 + 2) / deriv φ s +
      2 * (1 + lam) * f s / Real.cosh (φ s)
  have hH0 : ∀ s ∈ Set.Ioo a b, H s = 0 := by
    intro s hs
    obtain ⟨_, _, hφ'0⟩ := hne s hs
    have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have e1 := h1 s hs
    rw [typeIBPlusR_def, h3 s hs] at e1
    dsimp only [H]
    field_simp [hφ'0, hcosh0] at e1 ⊢
    linarith
  by_cases hlam1 : lam = -1
  · let P : Polynomial ℝ := Polynomial.C (mu + 1) * Polynomial.X ^ 2 + Polynomial.C (1 - mu)
    have hPne : P ≠ 0 := by
      intro h0
      have hev : (mu + 1) * 1 ^ 2 + (1 - mu) = 0 := by
        simpa [P] using congr_arg (Polynomial.eval 1) h0
      linarith
    have heval : ∀ s ∈ Set.Ioo a b, P.eval (Real.cosh (φ s)) = 0 := by
      intro s hs
      have hHs := hH0 s hs
      dsimp only [H] at hHs; rw [hlam1] at hHs
      have hφ'0 := (hne s hs).2.2
      simp only [show (1 + (-1 : ℝ)) = 0 by ring, mul_zero, zero_mul, zero_div, add_zero] at hHs
      have hS2 : Real.sinh (φ s) ^ 2 = Real.cosh (φ s) ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (φ s)]
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      field_simp [hφ'0] at hHs
      rw [hS2] at hHs
      linarith
    exact cosh_comp_not_const_of_deriv_ne_zero hab hφ (fun s hs ↦ (hne s hs).2.2)
      (isConst_of_poly_eval_eq_zero_on_Ioo hcosh_cont hPne heval)
  · have h1plam : 1 + lam ≠ 0 := fun h0 ↦ hlam1 (by linarith)
    let a₄ : ℝ := lam * (lam - mu) ^ 2
    let a₂ : ℝ := (mu - lam) * (lam ^ 2 - lam * mu + 5 * lam + mu + 2)
    let a₀ : ℝ := 3 * lam ^ 2 + 2 * lam * mu - mu ^ 2 + 4 * lam + 4 * mu
    let P : Polynomial ℝ :=
      Polynomial.C a₄ * Polynomial.X ^ 4 + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₀
    have hPne : P ≠ 0 := by
      intro h0
      have h00 : a₀ = 0 := by simpa [P] using congr_arg (Polynomial.eval 0) h0
      have h01 : a₄ + a₂ + a₀ = 0 := by simpa [P] using congr_arg (Polynomial.eval 1) h0
      have h02 : 16 * a₄ + 4 * a₂ + a₀ = 0 := by
        have hv : a₄ * 2 ^ 4 + a₂ * 2 ^ 2 + a₀ = 0 := by
          simpa [P] using congr_arg (Polynomial.eval 2) h0
        linarith
      have ha4 : a₄ = 0 := by linarith
      have ha2 : a₂ = 0 := by linarith
      have hlam0 : lam = 0 :=
        (mul_eq_zero.mp ha4).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hne_lm))
      have h2' : mu ^ 2 + 2 * mu = 0 := by
        dsimp only [a₂] at ha2; rw [hlam0] at ha2; linarith
      have h0' : -mu ^ 2 + 4 * mu = 0 := by
        dsimp only [a₀] at h00; rw [hlam0] at h00; linarith
      have hmu0 : mu = 0 := by linarith
      exact hne_lm (hlam0.trans hmu0.symm)
    let Q : Polynomial ℝ := (Polynomial.X ^ 2 - 1) * P
    have hQne : Q ≠ 0 :=
      mul_ne_zero (fun h0 ↦ by simpa using congr_arg (Polynomial.eval 0) h0) hPne
    have hQeval : ∀ s ∈ Set.Ioo a b, Q.eval (Real.cosh (φ s)) = 0 := by
      intro s hs
      obtain ⟨_, _, hφ'0⟩ := hne s hs
      have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
      have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
      have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
      have hf_at : HasDerivAt f (Real.sinh (φ s)) s := by
        rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
      have hsinh_d : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
      have hcosh_d : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt
      have hnum1 : HasDerivAt (fun t ↦ (mu - lam) * Real.sinh (φ t) ^ 2 + 2)
          (2 * (mu - lam) * Real.sinh (φ s) * Real.cosh (φ s) * deriv φ s) s := by
        have h := ((hsinh_d.fun_pow 2).const_mul (mu - lam)).add_const 2
        convert h using 1; ring
      have ht1 : HasDerivAt (fun t ↦ ((mu - lam) * Real.sinh (φ t) ^ 2 + 2) / deriv φ t)
          ((2 * (mu - lam) * Real.sinh (φ s) * Real.cosh (φ s) * deriv φ s * deriv φ s -
            ((mu - lam) * Real.sinh (φ s) ^ 2 + 2) * deriv (deriv φ) s) / deriv φ s ^ 2) s :=
        hnum1.div hφ1_at.hasDerivAt hφ'0
      have ht2 : HasDerivAt (fun t ↦ 2 * (1 + lam) * f t / Real.cosh (φ t))
          ((2 * (1 + lam) * Real.sinh (φ s) * Real.cosh (φ s) -
            2 * (1 + lam) * f s * (Real.sinh (φ s) * deriv φ s)) / Real.cosh (φ s) ^ 2) s :=
        (hf_at.const_mul (2 * (1 + lam))).div hcosh_d hcosh0
      have hHd : deriv H s =
          (2 * (mu - lam) * Real.sinh (φ s) * Real.cosh (φ s) * deriv φ s * deriv φ s -
            ((mu - lam) * Real.sinh (φ s) ^ 2 + 2) * deriv (deriv φ) s) / deriv φ s ^ 2 +
          (2 * (1 + lam) * Real.sinh (φ s) * Real.cosh (φ s) -
            2 * (1 + lam) * f s * (Real.sinh (φ s) * deriv φ s)) / Real.cosh (φ s) ^ 2 :=
        (ht1.add ht2).deriv
      have hHd0 : deriv H s = 0 := by
        have hev : H =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hH0
        rw [hev.deriv_eq, deriv_const]
      have hr' : -deriv (deriv φ) s / deriv φ s ^ 2 + Real.sinh (φ s) / Real.cosh (φ s) -
          f s * deriv φ s * Real.sinh (φ s) / Real.cosh (φ s) ^ 2 =
          (1 / 2) * (mu - lam) * Real.cosh (φ s) * Real.sinh (φ s) := by
        rw [← (typeIBPlusR_hasDerivAt hf hφ hf' hs hφ'0).deriv, h3 s hs]
      have hq_eq : deriv (deriv φ) s =
          deriv φ s ^ 2 * (Real.sinh (φ s) / Real.cosh (φ s) -
            f s * deriv φ s * Real.sinh (φ s) / Real.cosh (φ s) ^ 2 -
            (1 / 2) * (mu - lam) * Real.cosh (φ s) * Real.sinh (φ s)) := by
        field_simp [hφ'0, hcosh0] at hr' ⊢; linarith
      have hf_eq : f s =
          -((mu - lam) * Real.sinh (φ s) ^ 2 + 2) * Real.cosh (φ s) /
            (2 * (1 + lam) * deriv φ s) := by
        have hHs := hH0 s hs
        dsimp only [H] at hHs
        field_simp [hφ'0, hcosh0, h1plam] at hHs ⊢; linarith
      rw [hHd0] at hHd
      have hHd' := hHd.symm
      rw [hq_eq, hf_eq] at hHd'
      have hmul : 2 * (1 + lam) * Real.cosh (φ s) *
          ((2 * (mu - lam) * Real.sinh (φ s) * Real.cosh (φ s) * deriv φ s * deriv φ s -
            ((mu - lam) * Real.sinh (φ s) ^ 2 + 2) *
              (deriv φ s ^ 2 * (Real.sinh (φ s) / Real.cosh (φ s) -
                -((mu - lam) * Real.sinh (φ s) ^ 2 + 2) * Real.cosh (φ s) /
                  (2 * (1 + lam) * deriv φ s) * deriv φ s * Real.sinh (φ s) /
                  Real.cosh (φ s) ^ 2 -
                (1 / 2) * (mu - lam) * Real.cosh (φ s) * Real.sinh (φ s)))) / deriv φ s ^ 2 +
            (2 * (1 + lam) * Real.sinh (φ s) * Real.cosh (φ s) -
              2 * (1 + lam) * (-((mu - lam) * Real.sinh (φ s) ^ 2 + 2) * Real.cosh (φ s) /
                (2 * (1 + lam) * deriv φ s)) * (Real.sinh (φ s) * deriv φ s)) /
              Real.cosh (φ s) ^ 2) = 0 := by
        rw [hHd', mul_zero]
      have hS2 : Real.sinh (φ s) ^ 2 = Real.cosh (φ s) ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (φ s)]
      have hS3 : Real.sinh (φ s) ^ 3 = Real.sinh (φ s) * (Real.cosh (φ s) ^ 2 - 1) := by
        rw [← hS2]; ring
      have hS5 : Real.sinh (φ s) ^ 5 = Real.sinh (φ s) * (Real.cosh (φ s) ^ 2 - 1) ^ 2 := by
        rw [← hS2]; ring
      field_simp [hφ'0, hcosh0, h1plam] at hmul
      ring_nf at hmul
      simp only [hS3, hS5] at hmul
      have hzero : Real.sinh (φ s) * P.eval (Real.cosh (φ s)) = 0 := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, a₄, a₂, a₀]
        calc Real.sinh (φ s) *
              (lam * (lam - mu) ^ 2 * Real.cosh (φ s) ^ 4 +
                (mu - lam) * (lam ^ 2 - lam * mu + 5 * lam + mu + 2) * Real.cosh (φ s) ^ 2 +
                (3 * lam ^ 2 + 2 * lam * mu - mu ^ 2 + 4 * lam + 4 * mu))
            = _ := by ring
          _ = 0 := hmul
      rcases mul_eq_zero.mp hzero with hS0 | hP0
      · simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one]
        have hC1 : Real.cosh (φ s) ^ 2 - 1 = 0 := by rw [← hS2, hS0]; norm_num
        rw [hC1, zero_mul]
      · simp only [Q, Polynomial.eval_mul, hP0, mul_zero]
    exact cosh_comp_not_const_of_deriv_ne_zero hab hφ (fun s hs ↦ (hne s hs).2.2)
      (isConst_of_poly_eval_eq_zero_on_Ioo hcosh_cont hQne hQeval)

end Papers.arxiv_2208_12578
