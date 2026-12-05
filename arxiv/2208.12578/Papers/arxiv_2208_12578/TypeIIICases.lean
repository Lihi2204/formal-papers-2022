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

public import Papers.arxiv_2208_12578.TypeIIIForms

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Type III Surfaces of Revolution: Matrix Reduction and Cases I--V

Matrix reduction, corrected profile ODE `(4.46)`, Case I (minimal / Enneper surfaces of the
2nd and 3rd kinds), Case II (quadrics `H²(0, c)` for `k' > 0` and `S²₁(0, c)` for `k' < 0`),
public disproof of the paper's `S²₁(0, c)` claim for `k' > 0`, and differential elimination of
Cases III--V in `arXiv:2208.12578v1` (Section 3, Type III, lines 1941--2085).

## Main declarations

- `typeIII_matrix_reduce`
- `typeIII_caseI_minimal`, `typeIII_caseI_profile`
- `typeIII_caseII_quadric`
- `typeIII_pos_no_pseudosphere`
- `typeIII_casesIII_V_false`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 1941--2085):
  - Eqs. (4.45)--(4.46) & matrix entries: `typeIII_matrix_reduce` (with corrected `- 2 a₁₂ s`
    in `(4.46)`)
  - Case I (`λ = μ = 0`, Enneper 2nd/3rd kind): `typeIII_caseI_minimal`, `typeIII_caseI_profile`
  - Case II (`λ = μ ≠ 0`, `H²(0, c)` for `k' > 0` and `S²₁(0, c)` for `k' < 0`):
    `typeIII_caseII_quadric`
  - Disproof of `S²₁(0, c)` for `k' > 0`: `typeIII_pos_no_pseudosphere`
  - Cases III--V (`λ ≠ μ`): `typeIII_casesIII_V_false`

## Formalization notes

Eq. (4.46) in the source prints `+ 2 a₁₂ s` instead of `- 2 a₁₂ s`; lines 1916 and 2062/2081
claim `S²₁(0, c)` for the spacelike branch `k' > 0` (`H²(0, c)` is the true quadric on `k' > 0`,
while `S²₁(0, c)` occurs on the timelike branch `k' < 0`). See
`Papers/arxiv_2208_12578/README.md` (`## Formalization Notes`).
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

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

/-- Matrix reduction for a non-parabolic Type III surface `typeIIIParam k` satisfying
`Δ^{III} x = A x` on `paramRect (Set.Ioo a b) J` with uniform causal sign `0 < σ k'(s)`:
determines `A` in terms of `λ = A 0 0` and `μ = A 1 1`, yields `(4.45)`, corrected `(4.46)`
(with `- 2 a₁₂' s`), and the eliminated second-order ODE for `k`. -/
theorem typeIII_matrix_reduce {a b σ : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty) (hσ : σ = 1 ∨ σ = -1)
    (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hk' : ∀ s ∈ Set.Ioo a b, 0 < σ * deriv k s)
    (hA : SatisfiesMatrixLaplaceIII lorentzMPPSign (typeIIIParam k) (typeIIINormal k) A
      (paramRect (Set.Ioo a b) J)) :
    let lam := A 0 0
    let mu := A 1 1
    let lam' := σ * lam
    let mu' := σ * mu
    let a33' := (lam' + mu') / 2
    let a12' := (mu' - lam') / 2
    A = Matrix.of ![![lam, (mu - lam) / 2, 0], ![(lam - mu) / 2, mu, 0],
      ![0, 0, (lam + mu) / 2]] ∧
    (∀ s ∈ Set.Ioo a b, typeIIIW k s = a33' * s) ∧
    (∀ s ∈ Set.Ioo a b,
      (a33' + 2) * deriv k s * s - 2 * a12' * s - 4 * deriv k s ^ 2 / deriv (deriv k) s -
        a33' * k s = 0) ∧
    (∀ s ∈ Set.Ioo a b,
      (lam' + mu' + 2) * s * deriv (deriv k) s - 4 * deriv k s + (lam' - mu') = 0) := by
  have hne := typeIIIParam_nonparabolic_ne_zero hJne hk hnp
  have hrow0 : ∀ s ∈ Set.Ioo a b,
      (σ * (typeIIIW k s * (deriv k s - 1) - 4 * deriv k s ^ 2 / deriv (deriv k) s +
          2 * s * deriv k s) - A 0 0 * (k s - s) - A 0 1 * (k s + s) = 0) ∧
      2 * A 0 2 * s = 0 ∧ (A 0 0 + A 0 1) * s - σ * typeIIIW k s = 0 := by
    intro s hs
    have hk'' := (hne s hs).2.2
    refine eq_zero_of_quad_poly_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 0
    have hL := (typeIIIParam_thirdFundLaplacianVec hσ hk hs (hk' s hs) hk'' θ).1
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIIIParam_zero, typeIIIParam_one, typeIIIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hrow1 : ∀ s ∈ Set.Ioo a b,
      (σ * (typeIIIW k s * (deriv k s + 1) - 4 * deriv k s ^ 2 / deriv (deriv k) s +
          2 * s * deriv k s) - A 1 0 * (k s - s) - A 1 1 * (k s + s) = 0) ∧
      2 * A 1 2 * s = 0 ∧ (A 1 0 + A 1 1) * s - σ * typeIIIW k s = 0 := by
    intro s hs
    have hk'' := (hne s hs).2.2
    refine eq_zero_of_quad_poly_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 1
    have hL := (typeIIIParam_thirdFundLaplacianVec hσ hk hs (hk' s hs) hk'' θ).2.1
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIIIParam_zero, typeIIIParam_one, typeIIIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hrow2 : ∀ s ∈ Set.Ioo a b,
      (-A 2 0 * (k s - s) - A 2 1 * (k s + s) = 0) ∧
      (-2 * σ * typeIIIW k s + 2 * A 2 2 * s = 0) ∧ (A 2 0 + A 2 1) * s = 0 := by
    intro s hs
    have hk'' := (hne s hs).2.2
    refine eq_zero_of_quad_poly_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 2
    have hL := (typeIIIParam_thirdFundLaplacianVec hσ hk hs (hk' s hs) hk'' θ).2.2
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIIIParam_zero, typeIIIParam_one, typeIIIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hs₀_ne : (a + b) / 2 ≠ 0 := (hne _ hs₀).1
  have hA02 : A 0 2 = 0 := by
    have hmul : (2 * A 0 2) * ((a + b) / 2) = 0 := by linarith [(hrow0 _ hs₀).2.1]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs₀_ne)).resolve_left two_ne_zero
  have hA12 : A 1 2 = 0 := by
    have hmul : (2 * A 1 2) * ((a + b) / 2) = 0 := by linarith [(hrow1 _ hs₀).2.1]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs₀_ne)).resolve_left two_ne_zero
  have hA2021_sum : A 2 0 + A 2 1 = 0 := (mul_eq_zero.mp (hrow2 _ hs₀).2.2).resolve_right hs₀_ne
  have hA20 : A 2 0 = 0 := by
    have h1 := (hrow2 _ hs₀).1
    have hmul : 2 * A 2 0 * ((a + b) / 2) = 0 := by
      linear_combination h1 + hA2021_sum * (k ((a + b) / 2) + (a + b) / 2)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hs₀_ne)).resolve_left two_ne_zero
  have hA21 : A 2 1 = 0 := by linarith
  have hW_A22 : ∀ s ∈ Set.Ioo a b, σ * typeIIIW k s = A 2 2 * s := fun s hs ↦ by
    linarith [(hrow2 s hs).2.1]
  have hW_eq : ∀ s ∈ Set.Ioo a b, typeIIIW k s = σ * (A 2 2 * s) := fun s hs ↦ by
    have h := hW_A22 s hs
    rcases hσ with rfl | rfl <;> linarith
  have hA01_eq : A 0 1 = A 2 2 - A 0 0 := by
    have h1 := (hrow0 _ hs₀).2.2
    rw [hW_A22 _ hs₀] at h1
    have hmul : (A 0 0 + A 0 1 - A 2 2) * ((a + b) / 2) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_right hs₀_ne]
  have hA10_eq : A 1 0 = A 2 2 - A 1 1 := by
    have h1 := (hrow1 _ hs₀).2.2
    rw [hW_A22 _ hs₀] at h1
    have hmul : (A 1 0 + A 1 1 - A 2 2) * ((a + b) / 2) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_right hs₀_ne]
  have hA22 : A 2 2 = (A 0 0 + A 1 1) / 2 := by
    have e0 := (hrow0 _ hs₀).1
    have e1 := (hrow1 _ hs₀).1
    rw [hW_eq _ hs₀, hA01_eq] at e0
    rw [hW_eq _ hs₀, hA10_eq] at e1
    have hmul : (2 * A 2 2 - (A 0 0 + A 1 1)) * ((a + b) / 2) = 0 := by
      rcases hσ with rfl | rfl <;> linarith
    linarith [(mul_eq_zero.mp hmul).resolve_right hs₀_ne]
  have hA01 : A 0 1 = (A 1 1 - A 0 0) / 2 := by linarith
  have hA10 : A 1 0 = (A 0 0 - A 1 1) / 2 := by linarith
  have hAmat : A = Matrix.of ![![A 0 0, (A 1 1 - A 0 0) / 2, 0],
      ![(A 0 0 - A 1 1) / 2, A 1 1, 0], ![0, 0, (A 0 0 + A 1 1) / 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hA01, hA02, hA10, hA12, hA20, hA21, hA22]
  have h445 : ∀ s ∈ Set.Ioo a b, typeIIIW k s = ((σ * A 0 0 + σ * A 1 1) / 2) * s := by
    intro s hs
    have h := hW_A22 s hs
    rw [hA22] at h
    rcases hσ with rfl | rfl <;> linarith
  have h446 : ∀ s ∈ Set.Ioo a b,
      ((σ * A 0 0 + σ * A 1 1) / 2 + 2) * deriv k s * s -
        2 * ((σ * A 1 1 - σ * A 0 0) / 2) * s -
        4 * deriv k s ^ 2 / deriv (deriv k) s -
        ((σ * A 0 0 + σ * A 1 1) / 2) * k s = 0 := by
    intro s hs
    have e0 := (hrow0 s hs).1
    rw [hA01, hW_eq s hs, hA22] at e0
    rcases hσ with rfl | rfl <;> linarith
  have hd446 : ∀ s ∈ Set.Ioo a b,
      (σ * A 0 0 + σ * A 1 1 + 2) * s * deriv (deriv k) s - 4 * deriv k s +
        (σ * A 0 0 - σ * A 1 1) = 0 := by
    intro s hs
    have hk''0 := (hne s hs).2.2
    have hk0_d := (contDiffOn_diffAt hk (by norm_num) hs).hasDerivAt
    have hk1_d := (contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs).hasDerivAt
    have hk2_d := (contDiffOn_deriv2_diffAt hk hs).hasDerivAt
    set a33' := (σ * A 0 0 + σ * A 1 1) / 2
    set a12' := (σ * A 1 1 - σ * A 0 0) / 2
    let F : ℝ → ℝ := fun t ↦
      (a33' + 2) * deriv k t * t - 2 * a12' * t - 4 * deriv k t ^ 2 / deriv (deriv k) t -
        a33' * k t
    have hF_d : HasDerivAt F
        ((a33' + 2) * (deriv (deriv k) s * s + deriv k s) - 2 * a12' -
          (8 * deriv k s * deriv (deriv k) s ^ 2 -
            4 * deriv k s ^ 2 * deriv (deriv (deriv k)) s) / deriv (deriv k) s ^ 2 -
          a33' * deriv k s) s :=
      (((((hk1_d.const_mul (a33' + 2)).fun_mul (hasDerivAt_id' s)).fun_sub
        ((hasDerivAt_id' s).const_mul (2 * a12'))).fun_sub
        (((hk1_d.fun_pow 2).const_mul 4).fun_div hk2_d hk''0)).fun_sub
        (hk0_d.const_mul a33')).congr_deriv (by ring)
    have hev : F =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) h446
    have hF'0 := hF_d.deriv
    rw [hev.deriv_eq, deriv_const] at hF'0
    have hW := h445 s hs
    rw [typeIIIW_def] at hW
    have hW_cl : 2 * deriv k s * (2 * deriv k s * deriv (deriv (deriv k)) s -
        deriv (deriv k) s ^ 2) = a33' * s * deriv (deriv k) s ^ 3 := by
      field_simp [hk''0] at hW
      linarith
    have hF_cl : deriv (deriv k) s ^ 2 *
        ((a33' + 2) * (deriv (deriv k) s * s + deriv k s) - 2 * a12' - a33' * deriv k s) -
        (8 * deriv k s * deriv (deriv k) s ^ 2 - 4 * deriv k s ^ 2 * deriv (deriv (deriv k)) s) =
        0 := by
      have hsub := hF'0.symm
      field_simp [hk''0] at hsub
      linarith
    have hmul_zero : deriv (deriv k) s ^ 2 *
        ((2 * a33' + 2) * s * deriv (deriv k) s - 4 * deriv k s - 2 * a12') = 0 := by
      linear_combination hF_cl - hW_cl
    have hres := (mul_eq_zero.mp hmul_zero).resolve_left (pow_ne_zero 2 hk''0)
    dsimp only [a33', a12'] at hres
    linarith
  exact ⟨hAmat, h445, h446, hd446⟩

/-- Case I (`λ = μ = 0`): a non-parabolic Type III surface with `A 0 0 = A 1 1 = 0` is minimal. -/
theorem typeIII_caseI_minimal {a b σ : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hnp : IsNonParabolicOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J))
    (hk' : ∀ s ∈ Set.Ioo a b, 0 < σ * deriv k s)
    (hode : ∀ s ∈ Set.Ioo a b, 2 * s * deriv (deriv k) s - 4 * deriv k s = 0) :
    IsMinimalHypersurfaceOn lorentzMPPSign (typeIIIParam k) (typeIIINormal k)
      (paramRect (Set.Ioo a b) J) := by
  rw [isMinimalHypersurfaceOn_iff]
  intro y hy
  obtain ⟨hnd, hN, _⟩ := (isNonParabolicOn_iff.mp hnp) y hy
  rw [mem_paramRect_iff] at hy
  have hs0 : y 0 ≠ 0 := by
    intro h0
    have hdetI : (firstFundForm lorentzMPPSign (typeIIIParam k) ![y 0, y 1]).det =
        16 * deriv k (y 0) * y 0 ^ 2 := by
      rw [typeIIIParam_firstFundForm hk hy.1 (y 1), Matrix.det_diagonal, Fin.prod_univ_two]
      simp; ring
    have hnd' := hnd
    rw [show y = ![y 0, y 1] by ext i; fin_cases i <;> rfl] at hnd'
    exact isNonDegenerateAt_iff.mp hnd' (by rw [hdetI, h0]; ring)
  refine ⟨hnd, hN, ?_⟩
  rw [show y = ![y 0, y 1] by ext i; fin_cases i <;> rfl,
    typeIIIParam_meanCurv_eq_zero_iff hσ hk hy.1 hs0 (hk' (y 0) hy.1) (y 1)]
  linarith [hode (y 0) hy.1]

/-- Case I integration: on `(a, b)`, `s k''(s) - 2 k'(s) = 0` integrates to `k(s) = a₀ s³ + b₀`
with `0 < σ a₀` (`σ = 1` gives Enneper 2nd kind; `σ = -1` gives Enneper 3rd kind). -/
theorem typeIII_caseI_profile {a b σ : ℝ} {k : ℝ → ℝ}
    (hab : a < b) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hs0 : ∀ s ∈ Set.Ioo a b, s ≠ 0) (hk' : ∀ s ∈ Set.Ioo a b, 0 < σ * deriv k s)
    (hmin_ode : ∀ s ∈ Set.Ioo a b, s * deriv (deriv k) s - 2 * deriv k s = 0) :
    ∃ a₀ b₀ : ℝ, 0 < σ * a₀ ∧ ∀ s ∈ Set.Ioo a b, k s = a₀ * s ^ 3 + b₀ := by
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hq_diff : DifferentiableOn ℝ (fun t ↦ deriv k t / t ^ 2) (Set.Ioo a b) := fun s hs ↦
    ((contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs).div
      (differentiableAt_id.pow 2) (pow_ne_zero 2 (hs0 s hs))).differentiableWithinAt
  have hq_deriv : ∀ s ∈ Set.Ioo a b, deriv (fun t ↦ deriv k t / t ^ 2) s = 0 := by
    intro s hs
    have hk1_d := (contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs).hasDerivAt
    have hd := hk1_d.fun_div (hasDerivAt_pow 2 s) (pow_ne_zero 2 (hs0 s hs))
    rw [hd.deriv]
    have hs_ne := hs0 s hs
    calc (deriv (deriv k) s * s ^ 2 - deriv k s * (↑(2 : ℕ) * s ^ (2 - 1))) / (s ^ 2) ^ 2
        = s * (s * deriv (deriv k) s - 2 * deriv k s) / s ^ 4 := by norm_num; ring
      _ = 0 := by rw [hmin_ode s hs, mul_zero, zero_div]
  let C : ℝ := deriv k ((a + b) / 2) / ((a + b) / 2) ^ 2
  have hk'_eq : ∀ s ∈ Set.Ioo a b, deriv k s = C * s ^ 2 := by
    intro s hs
    have hconst : deriv k s / s ^ 2 = C :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hq_diff hq_deriv hs hs₀
    exact (div_eq_iff (pow_ne_zero 2 (hs0 s hs))).mp hconst
  have hCpos : 0 < σ * C := by
    have h0 : 0 < σ * deriv k ((a + b) / 2) := hk' _ hs₀
    rw [hk'_eq _ hs₀] at h0
    have hsq : 0 < ((a + b) / 2) ^ 2 := sq_pos_of_ne_zero (hs0 _ hs₀)
    have hmul : 0 < (σ * C) * ((a + b) / 2) ^ 2 := by linarith
    exact pos_of_mul_pos_left hmul (le_of_lt hsq)
  let a₀ : ℝ := C / 3
  have ha₀pos : 0 < σ * a₀ := by dsimp only [a₀]; linarith
  have hdiff_sub : DifferentiableOn ℝ (fun t ↦ k t - a₀ * t ^ 3) (Set.Ioo a b) := fun s hs ↦
    ((contDiffOn_diffAt hk (by norm_num) hs).sub
      ((differentiableAt_id.pow 3).const_mul a₀)).differentiableWithinAt
  have hderiv_sub : ∀ s ∈ Set.Ioo a b, deriv (fun t ↦ k t - a₀ * t ^ 3) s = 0 := by
    intro s hs
    have hd := (contDiffOn_diffAt hk (by norm_num) hs).hasDerivAt.fun_sub
      ((hasDerivAt_pow 3 s).const_mul a₀)
    rw [hd.deriv, hk'_eq s hs]
    dsimp only [a₀]; norm_num; ring
  let b₀ : ℝ := k ((a + b) / 2) - a₀ * ((a + b) / 2) ^ 3
  have hk_eq : ∀ s ∈ Set.Ioo a b, k s = a₀ * s ^ 3 + b₀ := by
    intro s hs
    have hconst : k s - a₀ * s ^ 3 = b₀ :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_sub hderiv_sub hs hs₀
    linarith
  exact ⟨a₀, b₀, ha₀pos, hk_eq⟩

/-- Case II (`λ = μ ≠ 0`): for `k' > 0` (`σ = 1`) the surface lies on `H²(0, c)` with
`λ = μ = -2`; for `k' < 0` (`σ = -1`) it lies on `S²₁(0, c)` with `λ = μ = +2`. -/
theorem typeIII_caseII_quadric {a b σ : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : a < b) (hσ : σ = 1 ∨ σ = -1) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hne : ∀ s ∈ Set.Ioo a b, s ≠ 0 ∧ deriv k s ≠ 0 ∧ deriv (deriv k) s ≠ 0)
    (hk' : ∀ s ∈ Set.Ioo a b, 0 < σ * deriv k s) (hlam0 : A 0 0 ≠ 0)
    (h446 : ∀ s ∈ Set.Ioo a b,
      (σ * A 0 0 + 2) * deriv k s * s - 4 * deriv k s ^ 2 / deriv (deriv k) s -
        σ * A 0 0 * k s = 0)
    (hd446 : ∀ s ∈ Set.Ioo a b,
      (2 * (σ * A 0 0) + 2) * s * deriv (deriv k) s - 4 * deriv k s = 0) :
    (σ = 1 ∧ σ * A 0 0 = -2 ∧ ∃ c : ℝ, 0 < c ∧
      IsOnHyperbolicSpace lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c) ∨
    (σ = -1 ∧ σ * A 0 0 = -2 ∧ ∃ c : ℝ, 0 < c ∧
      IsOnPseudosphere lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c) := by
  have hlam'_ne : σ * A 0 0 ≠ 0 := by rcases hσ with rfl | rfl <;> simpa using hlam0
  have hsk_deriv : ∀ s ∈ Set.Ioo a b, deriv (fun t ↦ t * k t) s = 0 := by
    intro s hs
    have hk''0 := (hne s hs).2.2
    have hd := (hasDerivAt_id' s).fun_mul (contDiffOn_diffAt hk (by norm_num) hs).hasDerivAt
    rw [hd.deriv]
    have e1 := h446 s hs
    have e2 := hd446 s hs
    have e1_cl : ((σ * A 0 0 + 2) * deriv k s * s - σ * A 0 0 * k s) * deriv (deriv k) s -
        4 * deriv k s ^ 2 = 0 := by
      field_simp [hk''0] at e1; linarith
    have hmul : -(σ * A 0 0) * deriv (deriv k) s * (1 * k s + s * deriv k s) = 0 := by
      linear_combination e1_cl - deriv k s * e2
    have hprod : -(σ * A 0 0) * deriv (deriv k) s ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hlam'_ne) hk''0
    exact (mul_eq_zero.mp hmul).resolve_left hprod
  have hsk_diff : DifferentiableOn ℝ (fun t ↦ t * k t) (Set.Ioo a b) := fun s hs ↦
    (differentiableAt_id.mul (contDiffOn_diffAt hk (by norm_num) hs)).differentiableWithinAt
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  let C : ℝ := ((a + b) / 2) * k ((a + b) / 2)
  have hsk_const : ∀ s ∈ Set.Ioo a b, s * k s = C := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hsk_diff hsk_deriv hs hs₀
  have hk_eq : ∀ s ∈ Set.Ioo a b, k s = C / s := fun s hs ↦
    eq_div_of_mul_eq (hne s hs).1 (by linarith [hsk_const s hs])
  have hk'_eq : ∀ s ∈ Set.Ioo a b, deriv k s = -C / s ^ 2 := by
    intro s hs
    have hs_ne := (hne s hs).1
    have hd := ((hasDerivAt_const s C).fun_div (hasDerivAt_id' s) hs_ne).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hk_eq)
    rw [hd.deriv]; simp
  have hk''_eq : ∀ s ∈ Set.Ioo a b, deriv (deriv k) s = 2 * C / s ^ 3 := by
    intro s hs
    have hs_ne := (hne s hs).1
    have hd := ((hasDerivAt_const s (-C)).fun_div (hasDerivAt_pow 2 s)
      (pow_ne_zero 2 hs_ne)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hk'_eq)
    rw [hd.deriv]; norm_num; field_simp [hs_ne]
  have hC0 : C ≠ 0 := by
    intro h0
    have h := hk'_eq _ hs₀
    rw [h0, neg_zero, zero_div] at h
    exact (hne _ hs₀).2.1 h
  have hlam'_eq : σ * A 0 0 = -2 := by
    set s₀ := (a + b) / 2
    have hs₀_ne : s₀ ≠ 0 := (hne s₀ hs₀).1
    have e2 := hd446 s₀ hs₀
    rw [hk'_eq s₀ hs₀, hk''_eq s₀ hs₀] at e2
    have hmul : ((2 * (σ * A 0 0) + 2) * s₀ * (2 * C / s₀ ^ 3) - 4 * (-C / s₀ ^ 2)) * s₀ ^ 2 =
        4 * C * (σ * A 0 0 + 2) := by
      field_simp [hs₀_ne]; ring
    rw [e2, zero_mul] at hmul
    have hnz : 4 * C ≠ 0 := mul_ne_zero (by norm_num) hC0
    linarith [(mul_eq_zero.mp hmul.symm).resolve_left hnz]
  have hsignC : 0 < -(σ * C) := by
    have h0 := hk' _ hs₀
    rw [hk'_eq _ hs₀] at h0
    have hsq : 0 < ((a + b) / 2) ^ 2 := sq_pos_of_ne_zero (hne _ hs₀).1
    have hthis : σ * (-C / ((a + b) / 2) ^ 2) = -(σ * C) / ((a + b) / 2) ^ 2 := by ring
    rw [hthis] at h0
    exact (div_pos_iff_of_pos_right hsq).mp h0
  rcases hσ with rfl | rfl
  · left
    have hCneg : 0 < -4 * C := by linarith
    let c : ℝ := Real.sqrt (-4 * C)
    refine ⟨rfl, hlam'_eq, c, Real.sqrt_pos.mpr hCneg, isOnHyperbolicSpace_iff.mpr fun y hy ↦ ?_⟩
    rw [mem_paramRect_iff] at hy
    rw [mem_pseudoHyperbolicSphere_iff, sub_zero,
      show y = ![y 0, y 1] by ext i; fin_cases i <;> rfl, typeIIIParam_signedInner_self]
    rw [show c ^ 2 = -4 * C from Real.sq_sqrt (le_of_lt hCneg)]
    linarith [hsk_const (y 0) hy.1]
  · right
    have hCpos : 0 < 4 * C := by linarith
    let c : ℝ := Real.sqrt (4 * C)
    refine ⟨rfl, hlam'_eq, c, Real.sqrt_pos.mpr hCpos, isOnPseudosphere_iff.mpr fun y hy ↦ ?_⟩
    rw [mem_paramRect_iff] at hy
    rw [mem_pseudoSphere_iff, sub_zero,
      show y = ![y 0, y 1] by ext i; fin_cases i <;> rfl, typeIIIParam_signedInner_self]
    rw [show c ^ 2 = 4 * C from Real.sq_sqrt (le_of_lt hCpos)]
    linarith [hsk_const (y 0) hy.1]

/-- Disproof of the source paper's `S²₁(0, c)` claim on the spacelike branch (`k' > 0`):
no `typeIIIParam k` with `0 < k'(s)` on `(a, b)` can lie on a pseudosphere `S²₁(0, c)` with
`c ≠ 0`. -/
theorem typeIII_pos_no_pseudosphere {a b c : ℝ} {J : Set ℝ} {k : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty) (hkpos : ∀ s ∈ Set.Ioo a b, 0 < deriv k s)
    (hc : c ≠ 0) :
    ¬ IsOnPseudosphere lorentzMPPSign (typeIIIParam k) (paramRect (Set.Ioo a b) J) c := by
  intro hsph
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hs_rel : ∀ s ∈ Set.Ioo a b, 4 * s * k s = c ^ 2 := by
    intro s hs
    have hmem := (isOnPseudosphere_iff.mp hsph) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoSphere_iff, sub_zero, typeIIIParam_signedInner_self] at hmem
    exact hmem
  have hs_ne : ∀ s ∈ Set.Ioo a b, s ≠ 0 := by
    intro s hs h0
    have h := hs_rel s hs
    rw [h0, mul_zero, zero_mul] at h
    exact hc (eq_zero_of_pow_eq_zero h.symm)
  have hk_eq : ∀ s ∈ Set.Ioo a b, k s = c ^ 2 / (4 * s) := fun s hs ↦
    eq_div_of_mul_eq (mul_ne_zero (by norm_num) (hs_ne s hs)) (by linarith [hs_rel s hs])
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hs₀_ne := hs_ne _ hs₀
  have hd : HasDerivAt (fun t ↦ c ^ 2 / (4 * t)) (-c ^ 2 / (4 * ((a + b) / 2) ^ 2))
      ((a + b) / 2) := by
    have h := (hasDerivAt_const ((a + b) / 2) (c ^ 2)).fun_div
      ((hasDerivAt_id' ((a + b) / 2)).const_mul 4) (mul_ne_zero (by norm_num) hs₀_ne)
    refine h.congr_deriv ?_
    field_simp [hs₀_ne]; ring
  have hk_deriv := (hd.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hk_eq)).deriv
  have hneg : deriv k ((a + b) / 2) < 0 := by
    rw [hk_deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hc))
      (mul_pos (by norm_num) (sq_pos_of_ne_zero hs₀_ne))
  exact lt_asymm (hkpos _ hs₀) hneg

/-- Differential elimination of Cases III--V (`λ ≠ μ`): no non-parabolic Type III surface of
revolution satisfies `Δ^{III} x = A x` with `A 0 0 ≠ A 1 1`. -/
theorem typeIII_casesIII_V_false {a b σ : ℝ} {k : ℝ → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : a < b) (hk : ContDiffOn ℝ 3 k (Set.Ioo a b))
    (hne : ∀ s ∈ Set.Ioo a b, s ≠ 0 ∧ deriv k s ≠ 0 ∧ deriv (deriv k) s ≠ 0)
    (hne_lam_mu : A 0 0 ≠ A 1 1) (hσ : σ = 1 ∨ σ = -1)
    (h445 : ∀ s ∈ Set.Ioo a b, typeIIIW k s = ((σ * A 0 0 + σ * A 1 1) / 2) * s)
    (hd446 : ∀ s ∈ Set.Ioo a b,
      (σ * A 0 0 + σ * A 1 1 + 2) * s * deriv (deriv k) s - 4 * deriv k s +
        (σ * A 0 0 - σ * A 1 1) = 0) :
    False := by
  have hk1 : ContDiffOn ℝ 2 (deriv k) (Set.Ioo a b) := hk.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  let α : ℝ := σ * A 0 0 + σ * A 1 1
  let δ : ℝ := σ * A 0 0 - σ * A 1 1
  have hδ : δ ≠ 0 := by
    dsimp only [δ]; rcases hσ with rfl | rfl <;> intro h0 <;> apply hne_lam_mu <;> linarith
  by_cases hα2 : α + 2 = 0
  · have hconst : ∀ s ∈ Set.Ioo a b, deriv k s = δ / 4 := fun s hs ↦ by
      have h := hd446 s hs
      have h' : (α + 2) * s * deriv (deriv k) s - 4 * deriv k s + δ = 0 := h
      rw [hα2] at h'
      linarith
    have hev : deriv k =ᶠ[nhds ((a + b) / 2)] fun _ ↦ δ / 4 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hconst
    have hd0 : deriv (deriv k) ((a + b) / 2) = 0 := by rw [hev.deriv_eq, deriv_const]
    exact (hne _ hs₀).2.2 hd0
  · have hdd_ode : ∀ s ∈ Set.Ioo a b,
        (α + 2) * s * deriv (deriv (deriv k)) s + (α - 2) * deriv (deriv k) s = 0 := by
      intro s hs
      have hk1_d := (contDiffOn_deriv_diffAt (hk.of_le (by norm_num)) hs).hasDerivAt
      have hk2_d := (contDiffOn_deriv2_diffAt hk hs).hasDerivAt
      have hd := ((((hasDerivAt_id' s).const_mul (α + 2)).fun_mul hk2_d).fun_sub
        (hk1_d.const_mul 4)).add_const δ
      have hev : (fun t ↦ (α + 2) * t * deriv (deriv k) t - 4 * deriv k t + δ) =ᶠ[nhds s]
          fun _ ↦ 0 := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hd446
      have h0 := hd.deriv
      rw [hev.deriv_eq, deriv_const] at h0
      linarith
    let P : Polynomial ℝ :=
      Polynomial.C (-8 * α * (α + 4)) * Polynomial.X ^ 2 +
        Polynomial.C (4 * (3 * α + 2) * δ) * Polynomial.X + Polynomial.C (-α * δ ^ 2)
    let Q : Polynomial ℝ := (Polynomial.C 4 * Polynomial.X - Polynomial.C δ) * P
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      by_cases hα0 : α = 0
      · have hev : Q.eval δ = 24 * δ ^ 3 := by
          simp only [Q, P, hα0, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          ring
        rw [hQ0, Polynomial.eval_zero] at hev
        have hδ3 : δ ^ 3 = 0 := (mul_eq_zero.mp hev.symm).resolve_left (by norm_num)
        exact hδ (eq_zero_of_pow_eq_zero hδ3)
      · have hev : Q.eval 0 = α * δ ^ 3 := by
          simp only [Q, P, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          ring
        rw [hQ0, Polynomial.eval_zero] at hev
        rcases mul_eq_zero.mp hev.symm with h0 | h3
        · exact hα0 h0
        · exact hδ (eq_zero_of_pow_eq_zero h3)
    have hQ_eval : ∀ s ∈ Set.Ioo a b, Q.eval (deriv k s) = 0 := by
      intro s hs
      have hk''0 := (hne s hs).2.2
      have hW := h445 s hs
      rw [typeIIIW_def] at hW
      have hW_cl : 4 * deriv k s * (2 * deriv k s * deriv (deriv (deriv k)) s -
          deriv (deriv k) s ^ 2) - α * s * deriv (deriv k) s ^ 3 = 0 := by
        field_simp [hk''0] at hW
        dsimp only [α]; linarith
      set r1 : ℝ := (α + 2) * s * deriv (deriv k) s - (4 * deriv k s - δ)
      set r2 : ℝ := (α + 2) * s * deriv (deriv (deriv k)) s - (2 - α) * deriv (deriv k) s
      have e1 : r1 = 0 := by dsimp only [r1]; linarith [hd446 s hs]
      have e2 : r2 = 0 := by dsimp only [r2]; linarith [hdd_ode s hs]
      have hQ_eq : Q.eval (deriv k s) =
          (4 * deriv k s - δ) * (-8 * α * (α + 4) * deriv k s ^ 2 +
            4 * (3 * α + 2) * δ * deriv k s - α * δ ^ 2) := by
        simp only [Q, P, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [hQ_eq]
      have helim : (α + 2) ^ 3 * s ^ 2 *
          (4 * deriv k s * (2 * deriv k s * deriv (deriv (deriv k)) s - deriv (deriv k) s ^ 2) -
            α * s * deriv (deriv k) s ^ 3) -
          (8 * deriv k s ^ 2 * (α + 2) ^ 2 * s * r2 +
            (8 * deriv k s ^ 2 * (α + 2) * (2 - α) -
              4 * deriv k s * (α + 2) *
                ((α + 2) * s * deriv (deriv k) s + (4 * deriv k s - δ)) -
              α * (((α + 2) * s * deriv (deriv k) s) ^ 2 +
                ((α + 2) * s * deriv (deriv k) s) * (4 * deriv k s - δ) +
                (4 * deriv k s - δ) ^ 2)) * r1) =
          (4 * deriv k s - δ) * (-8 * α * (α + 4) * deriv k s ^ 2 +
            4 * (3 * α + 2) * δ * deriv k s - α * δ ^ 2) := by
        dsimp only [r1, r2]; ring
      rw [← helim, hW_cl, e1, e2]; ring
    have hk'_const : ∀ s ∈ Set.Ioo a b, deriv k s = deriv k ((a + b) / 2) := fun s hs ↦
      isConst_of_poly_eval_eq_zero_on_Ioo hk1.continuousOn hQ_ne hQ_eval s hs _ hs₀
    have hev : deriv k =ᶠ[nhds ((a + b) / 2)] fun _ ↦ deriv k ((a + b) / 2) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hk'_const
    have hd0 : deriv (deriv k) ((a + b) / 2) = 0 := by rw [hev.deriv_eq, deriv_const]
    exact (hne _ hs₀).2.2 hd0

end Papers.arxiv_2208_12578
