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

public import Papers.arxiv_2208_12578.TypeIForms

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Type I Surfaces of Revolution: Matrix Reduction and Cases I--V

Matrix reduction (`A = diag(λ, μ, λ)`) and the five-case ODE elimination (`Cases I--V`) for
non-parabolic Type I surfaces of revolution satisfying `Δ^{III} x = A x` in `arXiv:2208.12578v1`
(Section 3, Type I, eqs. (3.15)--(3.57)).

## Main declarations

- `typeI_matrix_diag`, `typeI_caseI_minimal`, `typeI_caseII_pseudosphere`,
  `typeI_casesIII_V_false`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 257--470):
  - Eqs. (3.15)--(3.25): `typeI_matrix_diag`
  - Case I: `typeI_caseI_minimal`
  - Case II (eqs. (3.26)--(3.27)): `typeI_caseII_pseudosphere`
  - Cases III--V (eqs. (3.28)--(3.57)): `typeI_casesIII_V_false`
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

/-- Matrix reduction for a non-parabolic Type I surface satisfying `Δ^{III} x = A x`:
`A = diag(λ, μ, λ)` with `λ = A 0 0`, `μ = A 1 1`, and the reduced profile ODE system for
`r = typeIR f φ` holds on `(a, b)`. -/
theorem typeI_matrix_diag {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sin (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hA : SatisfiesMatrixLaplaceIII lorentzPPMSign (typeIParam f g) (typeINormal f g) A
      (paramRect (Set.Ioo a b) J)) :
    let r := typeIR f φ
    let lam := A 0 0
    let mu := A 1 1
    A = Matrix.diagonal ![lam, mu, lam] ∧
    (∀ s ∈ Set.Ioo a b,
      -r s * Real.sin (φ s) + deriv r s * Real.cos (φ s) / deriv φ s = lam * f s) ∧
    (∀ s ∈ Set.Ioo a b,
      r s * Real.cos (φ s) + deriv r s * Real.sin (φ s) / deriv φ s = mu * g s) ∧
    (∀ s ∈ Set.Ioo a b,
      r s = mu * g s * Real.cos (φ s) - lam * f s * Real.sin (φ s)) ∧
    (∀ s ∈ Set.Ioo a b,
      deriv r s = deriv φ s * (lam * f s * Real.cos (φ s) + mu * g s * Real.sin (φ s))) ∧
    (∀ s ∈ Set.Ioo a b,
      deriv r s = (1 / 2) * (mu - lam) * Real.cos (φ s) * Real.sin (φ s)) := by
  have hne := typeIParam_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  let r := typeIR f φ
  let α : ℝ → ℝ := fun s ↦ -r s * Real.sin (φ s) + deriv r s * Real.cos (φ s) / deriv φ s
  let β : ℝ → ℝ := fun s ↦ r s * Real.cos (φ s) + deriv r s * Real.sin (φ s) / deriv φ s
  have hrow0 : ∀ s ∈ Set.Ioo a b,
      A 0 1 * g s = 0 ∧ A 0 0 * f s - α s = 0 ∧ A 0 2 * f s = 0 := by
    intro s hs
    obtain ⟨_, _, hsin0, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cosh_sinh_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 0
    have hL := (typeIParam_thirdFundLaplacianVec hf hg hφ hf' hg' hs hφ'0 hsin0 θ).1
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIParam_zero, typeIParam_one, typeIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hrow1 : ∀ s ∈ Set.Ioo a b,
      A 1 1 * g s - β s = 0 ∧ A 1 0 * f s = 0 ∧ A 1 2 * f s = 0 := by
    intro s hs
    obtain ⟨_, _, hsin0, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cosh_sinh_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 1
    have hL := (typeIParam_thirdFundLaplacianVec hf hg hφ hf' hg' hs hφ'0 hsin0 θ).2.1
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIParam_zero, typeIParam_one, typeIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hrow2 : ∀ s ∈ Set.Ioo a b,
      A 2 1 * g s = 0 ∧ A 2 0 * f s = 0 ∧ A 2 2 * f s - α s = 0 := by
    intro s hs
    obtain ⟨_, _, hsin0, hφ'0⟩ := hne s hs
    refine eq_zero_of_one_cosh_sinh_of_isOpen hJ hJne fun θ hθ ↦ ?_
    have heq := congr_fun
      ((satisfiesMatrixLaplaceIII_iff.mp hA) ![s, θ] (mem_paramRect_iff.mpr ⟨hs, hθ⟩)) 2
    have hL := (typeIParam_thirdFundLaplacianVec hf hg hφ hf' hg' hs hφ'0 hsin0 θ).2.2
    rw [hL, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at heq
    simp only [typeIParam_zero, typeIParam_one, typeIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hf₀ : f ((a + b) / 2) ≠ 0 := (hne _ hs₀).1
  have hg_ex : ∃ s₁ ∈ Set.Ioo a b, g s₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hev : g =ᶠ[nhds ((a + b) / 2)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) hall
    have hd0 : deriv g ((a + b) / 2) = 0 := by rw [hev.deriv_eq, deriv_const]
    exact (hne _ hs₀).2.1 hd0
  obtain ⟨s₁, hs₁, hg₁⟩ := hg_ex
  have hA01 : A 0 1 = 0 := (mul_eq_zero.mp (hrow0 s₁ hs₁).1).resolve_right hg₁
  have hA02 : A 0 2 = 0 := (mul_eq_zero.mp (hrow0 _ hs₀).2.2).resolve_right hf₀
  have hA10 : A 1 0 = 0 := (mul_eq_zero.mp (hrow1 _ hs₀).2.1).resolve_right hf₀
  have hA12 : A 1 2 = 0 := (mul_eq_zero.mp (hrow1 _ hs₀).2.2).resolve_right hf₀
  have hA20 : A 2 0 = 0 := (mul_eq_zero.mp (hrow2 _ hs₀).2.1).resolve_right hf₀
  have hA21 : A 2 1 = 0 := (mul_eq_zero.mp (hrow2 s₁ hs₁).1).resolve_right hg₁
  have hA22 : A 2 2 = A 0 0 := by
    have hdiff : (A 2 2 - A 0 0) * f ((a + b) / 2) = 0 := by
      linarith [(hrow0 _ hs₀).2.1, (hrow2 _ hs₀).2.2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hf₀)
  have hAdiag : A = Matrix.diagonal ![A 0 0, A 1 1, A 0 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA01, hA02, hA10, hA12, hA20, hA21, hA22]
  have h321 : ∀ s ∈ Set.Ioo a b, α s = A 0 0 * f s := fun s hs ↦ by linarith [(hrow0 s hs).2.1]
  have h322 : ∀ s ∈ Set.Ioo a b, β s = A 1 1 * g s := fun s hs ↦ by linarith [(hrow1 s hs).1]
  have h324 : ∀ s ∈ Set.Ioo a b,
      r s = A 1 1 * g s * Real.cos (φ s) - A 0 0 * f s * Real.sin (φ s) := by
    intro s hs
    have e1 := h321 s hs
    have e2 := h322 s hs
    dsimp only [α, β] at e1 e2
    calc r s = r s * (Real.sin (φ s) ^ 2 + Real.cos (φ s) ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = Real.cos (φ s) * (r s * Real.cos (φ s) + deriv r s * Real.sin (φ s) / deriv φ s) -
          Real.sin (φ s) * (-r s * Real.sin (φ s) + deriv r s * Real.cos (φ s) / deriv φ s) := by
          ring
      _ = Real.cos (φ s) * (A 1 1 * g s) - Real.sin (φ s) * (A 0 0 * f s) := by rw [e1, e2]
      _ = A 1 1 * g s * Real.cos (φ s) - A 0 0 * f s * Real.sin (φ s) := by ring
  have h323 : ∀ s ∈ Set.Ioo a b,
      deriv r s = deriv φ s *
        (A 0 0 * f s * Real.cos (φ s) + A 1 1 * g s * Real.sin (φ s)) := by
    intro s hs
    obtain ⟨_, _, _, hφ'0⟩ := hne s hs
    have e1 := h321 s hs
    have e2 := h322 s hs
    dsimp only [α, β] at e1 e2
    have hmul : deriv r s / deriv φ s =
        A 0 0 * f s * Real.cos (φ s) + A 1 1 * g s * Real.sin (φ s) := by
      calc deriv r s / deriv φ s
          = (deriv r s / deriv φ s) * (Real.sin (φ s) ^ 2 + Real.cos (φ s) ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = Real.cos (φ s) *
              (-r s * Real.sin (φ s) + deriv r s * Real.cos (φ s) / deriv φ s) +
            Real.sin (φ s) *
              (r s * Real.cos (φ s) + deriv r s * Real.sin (φ s) / deriv φ s) := by ring
        _ = Real.cos (φ s) * (A 0 0 * f s) + Real.sin (φ s) * (A 1 1 * g s) := by rw [e1, e2]
        _ = A 0 0 * f s * Real.cos (φ s) + A 1 1 * g s * Real.sin (φ s) := by ring
    field_simp [hφ'0] at hmul
    linarith
  have h325 : ∀ s ∈ Set.Ioo a b,
      deriv r s = (1 / 2) * (A 1 1 - A 0 0) * Real.cos (φ s) * Real.sin (φ s) := by
    intro s hs
    have hf_at : HasDerivAt f (Real.cos (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_at : HasDerivAt g (Real.sin (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hcos_d : HasDerivAt (fun t ↦ Real.cos (φ t)) (-Real.sin (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_cos (φ s)).comp s hφ_at.hasDerivAt
    have hsin_d : HasDerivAt (fun t ↦ Real.sin (φ t)) (Real.cos (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt
    have hrhs_d : HasDerivAt
        (fun t ↦ A 1 1 * g t * Real.cos (φ t) - A 0 0 * f t * Real.sin (φ t))
        ((A 1 1 * Real.sin (φ s)) * Real.cos (φ s) +
          (A 1 1 * g s) * (-Real.sin (φ s) * deriv φ s) -
          ((A 0 0 * Real.cos (φ s)) * Real.sin (φ s) +
            (A 0 0 * f s) * (Real.cos (φ s) * deriv φ s))) s :=
      ((hg_at.const_mul (A 1 1)).fun_mul hcos_d).fun_sub
        ((hf_at.const_mul (A 0 0)).fun_mul hsin_d)
    have hev : r =ᶠ[nhds s]
        fun t ↦ A 1 1 * g t * Real.cos (φ t) - A 0 0 * f t * Real.sin (φ t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) h324
    have hrd : deriv r s =
        (A 1 1 - A 0 0) * Real.cos (φ s) * Real.sin (φ s) -
          deriv φ s * (A 0 0 * f s * Real.cos (φ s) + A 1 1 * g s * Real.sin (φ s)) := by
      rw [(hrhs_d.congr_of_eventuallyEq hev).deriv]; ring
    linarith [hrd, h323 s hs]
  exact ⟨hAdiag, h321, h322, h324, h323, h325⟩

/-- Case I (`λ = μ = 0`): a non-parabolic Type I surface with `r = 0` on `(a, b)` is minimal. -/
theorem typeI_caseI_minimal {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sin (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hr0 : ∀ s ∈ Set.Ioo a b, typeIR f φ s = 0) :
    IsMinimalHypersurfaceOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  rw [isMinimalHypersurfaceOn_iff]
  intro y hy
  obtain ⟨hnd, hunitN, _⟩ := (isNonParabolicOn_iff.mp hnp) y hy
  rw [mem_paramRect_iff] at hy
  refine ⟨hnd, hunitN, ?_⟩
  obtain ⟨hf0, _, hsin0, hφ'0⟩ :=
    typeIParam_angle_ne_zero ⟨y 1, hy.2⟩ hf hg hφ hf' hg' hnp (y 0) hy.1
  rw [← fin2_eta y, (typeIParam_curvatures hf hg hφ hf' hg' hy.1 hf0 (y 1)).2.2]
  have hr := hr0 (y 0) hy.1
  rw [typeIR_def] at hr
  have hsum : deriv φ (y 0) + Real.sin (φ (y 0)) / f (y 0) = 0 := by
    field_simp [hφ'0, hsin0, hf0] at hr ⊢; linarith
  rw [hsum]; ring

/-- Case II (`λ = μ ≠ 0`): the profile satisfies `f f' + g g' = 0`, so the surface lies on an
origin-centered pseudosphere `S²₁(0, c)` of positive radius `c`. -/
theorem typeI_caseII_pseudosphere {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ} {lam : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sin (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hlam : lam ≠ 0)
    (h323 : ∀ s ∈ Set.Ioo a b,
      deriv (typeIR f φ) s = deriv φ s *
        (lam * f s * Real.cos (φ s) + lam * g s * Real.sin (φ s)))
    (h325 : ∀ s ∈ Set.Ioo a b, deriv (typeIR f φ) s = 0) :
    ∃ c : ℝ, 0 < c ∧
      IsOnPseudosphere lorentzPPMSign (typeIParam f g) (paramRect (Set.Ioo a b) J) c := by
  have hne := typeIParam_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  let q : ℝ → ℝ := fun s ↦ f s ^ 2 + g s ^ 2
  have hq_diff : DifferentiableOn ℝ q (Set.Ioo a b) := fun s hs ↦
    (((contDiffOn_diffAt hf (by norm_num) hs).pow 2).add
      ((contDiffOn_diffAt hg (by norm_num) hs).pow 2)).differentiableWithinAt
  have hq_deriv : ∀ s ∈ Set.Ioo a b, deriv q s = 0 := by
    intro s hs
    obtain ⟨_, _, _, hφ'0⟩ := hne s hs
    have hprod : deriv φ s * lam * (f s * Real.cos (φ s) + g s * Real.sin (φ s)) = 0 := by
      linarith [h323 s hs, h325 s hs]
    have horth : f s * Real.cos (φ s) + g s * Real.sin (φ s) = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hφ'0 hlam)
    have hf_d : HasDerivAt f (Real.cos (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.sin (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hqd : HasDerivAt q (2 * (f s * Real.cos (φ s) + g s * Real.sin (φ s))) s := by
      have h := (hf_d.fun_pow 2).fun_add (hg_d.fun_pow 2)
      convert h using 1; ring
    rw [hqd.deriv, horth, mul_zero]
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hq_pos : 0 < q ((a + b) / 2) := by
    dsimp only [q]
    have hf0 : 0 < f ((a + b) / 2) ^ 2 := sq_pos_of_ne_zero (hne _ hs₀).1
    nlinarith [sq_nonneg (g ((a + b) / 2))]
  refine ⟨Real.sqrt (q ((a + b) / 2)), Real.sqrt_pos.mpr hq_pos,
    isOnPseudosphere_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  rw [mem_pseudoSphere_iff, sub_zero, signedInner_lorentzPPMSign,
    Real.sq_sqrt (le_of_lt hq_pos)]
  simp only [typeIParam_zero, typeIParam_one, typeIParam_two]
  have hq_eq : q (y 0) = q ((a + b) / 2) :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hq_diff hq_deriv hy.1 hs₀
  dsimp only [q] at hq_eq
  calc f (y 0) * Real.cosh (y 1) * (f (y 0) * Real.cosh (y 1)) + g (y 0) * g (y 0) -
        f (y 0) * Real.sinh (y 1) * (f (y 0) * Real.sinh (y 1))
      = f (y 0) ^ 2 * (Real.cosh (y 1) ^ 2 - Real.sinh (y 1) ^ 2) + g (y 0) ^ 2 := by ring
    _ = f (y 0) ^ 2 + g (y 0) ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
    _ = q ((a + b) / 2) := hq_eq

private lemma cos_comp_not_const_of_angle {a b : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hsin0 : ∀ s ∈ Set.Ioo a b, Real.sin (φ s) ≠ 0)
    (hφ'0 : ∀ s ∈ Set.Ioo a b, deriv φ s ≠ 0)
    (hconst : ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, Real.cos (φ s) = Real.cos (φ t)) : False := by
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hφ_at : DifferentiableAt ℝ φ ((a + b) / 2) := contDiffOn_diffAt hφ (by norm_num) hs₀
  have hd : HasDerivAt (fun t ↦ Real.cos (φ t))
      (-Real.sin (φ ((a + b) / 2)) * deriv φ ((a + b) / 2)) ((a + b) / 2) :=
    (Real.hasDerivAt_cos (φ ((a + b) / 2))).comp ((a + b) / 2) hφ_at.hasDerivAt
  have hev : (fun t ↦ Real.cos (φ t)) =ᶠ[nhds ((a + b) / 2)] fun _ ↦ Real.cos (φ ((a + b) / 2)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs₀) fun t ht ↦ hconst t ht ((a + b) / 2) hs₀
  have hzero : -Real.sin (φ ((a + b) / 2)) * deriv φ ((a + b) / 2) = 0 := by
    rw [← hd.deriv, hev.deriv_eq, deriv_const]
  exact mul_ne_zero (neg_ne_zero.mpr (hsin0 _ hs₀)) (hφ'0 _ hs₀) hzero

/-- Cases III, IV, and V (`λ ≠ μ`): the reduced ODE system forces `cos ∘ φ` to be a root of a
nonzero real polynomial on `(a, b)`, contradicting `φ' ≠ 0` and `sin φ ≠ 0`. -/
theorem typeI_casesIII_V_false {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ} {lam mu : ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sin (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hne_lm : lam ≠ mu)
    (h321 : ∀ s ∈ Set.Ioo a b,
      -typeIR f φ s * Real.sin (φ s) +
        deriv (typeIR f φ) s * Real.cos (φ s) / deriv φ s = lam * f s)
    (h325 : ∀ s ∈ Set.Ioo a b,
      deriv (typeIR f φ) s = (1 / 2) * (mu - lam) * Real.cos (φ s) * Real.sin (φ s)) : False := by
  have hne := typeIParam_angle_ne_zero hJne hf hg hφ hf' hg' hnp
  have hcos_cont : ContinuousOn (fun s ↦ Real.cos (φ s)) (Set.Ioo a b) :=
    Real.continuous_cos.comp_continuousOn hφ.continuousOn
  let H : ℝ → ℝ := fun s ↦
    ((mu - lam) * Real.cos (φ s) ^ 2 + 2) / deriv φ s +
      2 * (1 - lam) * f s / Real.sin (φ s)
  have hH0 : ∀ s ∈ Set.Ioo a b, H s = 0 := by
    intro s hs
    obtain ⟨_, _, hsin0, hφ'0⟩ := hne s hs
    have e1 := h321 s hs
    have e2 := h325 s hs
    rw [typeIR_def, e2] at e1
    dsimp only [H]
    field_simp [hφ'0, hsin0] at e1 ⊢
    linarith
  by_cases hlam1 : lam = 1
  · let P : Polynomial ℝ := Polynomial.C (mu - 1) * Polynomial.X ^ 2 + Polynomial.C 2
    have hPne : P ≠ 0 := by
      intro h0; have hev := congr_arg (Polynomial.eval 0) h0; simp [P] at hev
    have heval : ∀ s ∈ Set.Ioo a b, P.eval (Real.cos (φ s)) = 0 := by
      intro s hs
      have hHs := hH0 s hs
      dsimp only [H] at hHs; rw [hlam1] at hHs
      have hφ'0 := (hne s hs).2.2.2
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      simp only [sub_self, mul_zero, zero_mul, zero_div, add_zero] at hHs
      field_simp [hφ'0] at hHs
      linarith
    exact cos_comp_not_const_of_angle hab hφ (fun s hs ↦ (hne s hs).2.2.1)
      (fun s hs ↦ (hne s hs).2.2.2)
      (isConst_of_poly_eval_eq_zero_on_Ioo hcos_cont hPne heval)
  · have h1mlam : 1 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam1)
    let a₄ : ℝ := lam * (lam - mu) ^ 2
    let a₂ : ℝ := (lam - mu) * (-lam ^ 2 + lam * mu - 5 * lam - mu + 2)
    let a₀ : ℝ := 2 * lam ^ 2 - 6 * lam * mu + 2 * lam + 6 * mu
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
      have ha4 : a₄ = 0 := by linarith
      have hlam0 : lam = 0 :=
        (mul_eq_zero.mp ha4).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hne_lm))
      have hmu0 : mu = 0 := by dsimp only [a₀] at h00; rw [hlam0] at h00; linarith
      exact hne_lm (hlam0.trans hmu0.symm)
    let Q : Polynomial ℝ := Polynomial.X * P
    have hQne : Q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hPne
    have hQeval : ∀ s ∈ Set.Ioo a b, Q.eval (Real.cos (φ s)) = 0 := by
      intro s hs
      obtain ⟨_, _, hsin0, hφ'0⟩ := hne s hs
      have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
      have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
      have hf_at : HasDerivAt f (Real.cos (φ s)) s := by
        rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
      have hcos_d : HasDerivAt (fun t ↦ Real.cos (φ t)) (-Real.sin (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_cos (φ s)).comp s hφ_at.hasDerivAt
      have hsin_d : HasDerivAt (fun t ↦ Real.sin (φ t)) (Real.cos (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt
      have hnum1 : HasDerivAt (fun t ↦ (mu - lam) * Real.cos (φ t) ^ 2 + 2)
          (-2 * (mu - lam) * Real.cos (φ s) * Real.sin (φ s) * deriv φ s) s := by
        have h := ((hcos_d.fun_pow 2).const_mul (mu - lam)).add_const 2
        convert h using 1; ring
      have ht1 : HasDerivAt (fun t ↦ ((mu - lam) * Real.cos (φ t) ^ 2 + 2) / deriv φ t)
          ((-2 * (mu - lam) * Real.cos (φ s) * Real.sin (φ s) * deriv φ s * deriv φ s -
            ((mu - lam) * Real.cos (φ s) ^ 2 + 2) * deriv (deriv φ) s) / deriv φ s ^ 2) s :=
        hnum1.div hφ1_at.hasDerivAt hφ'0
      have ht2 : HasDerivAt (fun t ↦ 2 * (1 - lam) * f t / Real.sin (φ t))
          ((2 * (1 - lam) * Real.cos (φ s) * Real.sin (φ s) -
            2 * (1 - lam) * f s * (Real.cos (φ s) * deriv φ s)) / Real.sin (φ s) ^ 2) s :=
        (hf_at.const_mul (2 * (1 - lam))).div hsin_d hsin0
      have hHd : deriv H s =
          (-2 * (mu - lam) * Real.cos (φ s) * Real.sin (φ s) * deriv φ s * deriv φ s -
            ((mu - lam) * Real.cos (φ s) ^ 2 + 2) * deriv (deriv φ) s) / deriv φ s ^ 2 +
          (2 * (1 - lam) * Real.cos (φ s) * Real.sin (φ s) -
            2 * (1 - lam) * f s * (Real.cos (φ s) * deriv φ s)) / Real.sin (φ s) ^ 2 :=
        (ht1.add ht2).deriv
      have hHd0 : deriv H s = 0 := by
        have hev : H =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hH0
        rw [hev.deriv_eq, deriv_const]
      have hr' : deriv (deriv φ) s / deriv φ s ^ 2 +
          f s * deriv φ s * Real.cos (φ s) / Real.sin (φ s) ^ 2 -
          Real.cos (φ s) / Real.sin (φ s) =
          (1 / 2) * (mu - lam) * Real.cos (φ s) * Real.sin (φ s) := by
        rw [← (typeIR_hasDerivAt hf hφ hf' hs hφ'0 hsin0).deriv, h325 s hs]
      have hq_eq : deriv (deriv φ) s =
          deriv φ s ^ 2 * ((1 / 2) * (mu - lam) * Real.cos (φ s) * Real.sin (φ s) +
            Real.cos (φ s) / Real.sin (φ s) -
            f s * deriv φ s * Real.cos (φ s) / Real.sin (φ s) ^ 2) := by
        field_simp [hφ'0, hsin0] at hr' ⊢; linarith
      have hf_eq : f s =
          -((mu - lam) * Real.cos (φ s) ^ 2 + 2) * Real.sin (φ s) /
            (2 * (1 - lam) * deriv φ s) := by
        have hHs := hH0 s hs
        dsimp only [H] at hHs
        field_simp [hφ'0, hsin0, h1mlam] at hHs ⊢
        linarith
      rw [hHd0] at hHd
      have hHd' := hHd.symm
      rw [hq_eq, hf_eq] at hHd'
      simp only [Q, P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, a₄, a₂, a₀]
      have hmul : -2 * (1 - lam) * Real.sin (φ s) *
          ((-2 * (mu - lam) * Real.cos (φ s) * Real.sin (φ s) * deriv φ s * deriv φ s -
            ((mu - lam) * Real.cos (φ s) ^ 2 + 2) *
              (deriv φ s ^ 2 * ((1 / 2) * (mu - lam) * Real.cos (φ s) * Real.sin (φ s) +
                Real.cos (φ s) / Real.sin (φ s) -
                -((mu - lam) * Real.cos (φ s) ^ 2 + 2) * Real.sin (φ s) /
                  (2 * (1 - lam) * deriv φ s) * deriv φ s * Real.cos (φ s) /
                  Real.sin (φ s) ^ 2))) / deriv φ s ^ 2 +
            (2 * (1 - lam) * Real.cos (φ s) * Real.sin (φ s) -
              2 * (1 - lam) * (-((mu - lam) * Real.cos (φ s) ^ 2 + 2) * Real.sin (φ s) /
                (2 * (1 - lam) * deriv φ s)) * (Real.cos (φ s) * deriv φ s)) /
              Real.sin (φ s) ^ 2) = 0 := by
        rw [hHd', mul_zero]
      have hS2 : Real.sin (φ s) ^ 2 = 1 - Real.cos (φ s) ^ 2 := Real.sin_sq (φ s)
      field_simp [hφ'0, hsin0, h1mlam] at hmul
      rw [hS2] at hmul
      calc Real.cos (φ s) *
            (lam * (lam - mu) ^ 2 * Real.cos (φ s) ^ 4 +
              (lam - mu) * (-lam ^ 2 + lam * mu - 5 * lam - mu + 2) * Real.cos (φ s) ^ 2 +
              (2 * lam ^ 2 - 6 * lam * mu + 2 * lam + 6 * mu))
          = _ := by ring
        _ = 0 := hmul
    exact cos_comp_not_const_of_angle hab hφ (fun s hs ↦ (hne s hs).2.2.1)
      (fun s hs ↦ (hne s hs).2.2.2)
      (isConst_of_poly_eval_eq_zero_on_Ioo hcos_cont hQne hQeval)

end Papers.arxiv_2208_12578
