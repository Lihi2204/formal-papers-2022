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

public import Papers.arxiv_2208_12578.TypeICases

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Type I Surfaces of Revolution: Main Classification Theorem

Converse directions, Theorem 1, and integration of minimal Type I surfaces of
revolution into catenoids of the 5th kind in `arXiv:2208.12578v1` (Section 3, Type I).

## Main declarations

- `typeI_minimal_implies_coordFiniteTypeIII`
- `typeI_pseudosphere_implies_coordFiniteTypeIII`
- `typeI_coordFiniteTypeIII_iff` (Theorem 1)
- `typeI_minimal_isCatenoidFifthKind`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 3, lines 470--478):
  - Theorem 1: `typeI_coordFiniteTypeIII_iff`
  - Minimal Type I profile integration (catenoid of the 5th kind):
    `typeI_minimal_isCatenoidFifthKind`

## Formalization notes

Type I computations in Section 3 (lines 195--477) use the signature `dx² + dy² - dz²`
(`lorentzPPMSign`) from Section 2 rather than `-dx² + dy² + dz²` from Section 1; see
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
    DifferentiableAt ℝ (deriv h) s := by
  have h1 : ContDiffOn ℝ 1 (deriv h) (Set.Ioo a b) :=
    hh.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact contDiffOn_diffAt h1 (by norm_num) hs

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

private lemma exists_typeI_angle {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv f s = Real.cos (φ s)) ∧
      (∀ s ∈ Set.Ioo a b, deriv g s = Real.sin (φ s)) ∧
      (∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv g s ≠ 0 ∧ Real.sin (φ s) ≠ 0 ∧ deriv φ s ≠ 0) := by
  have hg'0 : ∀ s ∈ Set.Ioo a b, deriv g s ≠ 0 := fun s hs ↦
    (typeIParam_nonparabolic_ne_zero hJne hf hg hunit hnp s hs).2
  obtain ⟨φ, hφ, hf', hg'⟩ := exists_angle_of_sq_add_sq_eq_one hf hg hunit hg'0
  exact ⟨φ, hφ, hf', hg', typeIParam_angle_ne_zero hJne hf hg hφ hf' hg' hnp⟩

/-- Every non-parabolic minimal Type I surface of revolution satisfies `Δ^{III} x = 0`, hence is
of coordinate finite `III`-type. -/
theorem typeI_minimal_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg', hne⟩ := exists_typeI_angle hJne hf hg hunit hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hr0 : ∀ s ∈ Set.Ioo a b, typeIR f φ s = 0 := by
    intro s hs
    obtain ⟨hf0, _, hsin0, hφ'0⟩ := hne s hs
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rw [(typeIParam_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.2] at hH0
    rw [typeIR_def]
    field_simp [hφ'0, hsin0, hf0] at hH0 ⊢
    linarith
  refine isCoordFiniteTypeIII_iff.mpr ⟨0, satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  obtain ⟨_, _, hsin0, hφ'0⟩ := hne (y 0) hy.1
  have hr'0 : deriv (typeIR f φ) (y 0) = 0 := by
    have hev : typeIR f φ =ᶠ[nhds (y 0)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy.1) hr0
    rw [hev.deriv_eq, deriv_const]
  have hL := typeIParam_thirdFundLaplacianVec hf hg hφ hf' hg' hy.1 hφ'0 hsin0 (y 1)
  rw [← fin2_eta y]
  ext i
  fin_cases i
  · change thirdFundLaplacianVec lorentzPPMSign (typeINormal f g) (typeIParam f g)
        ![y 0, y 1] 0 = _
    rw [hL.1, hr0 (y 0) hy.1, hr'0]; simp
  · change thirdFundLaplacianVec lorentzPPMSign (typeINormal f g) (typeIParam f g)
        ![y 0, y 1] 1 = _
    rw [hL.2.1, hr0 (y 0) hy.1, hr'0]; simp
  · change thirdFundLaplacianVec lorentzPPMSign (typeINormal f g) (typeIParam f g)
        ![y 0, y 1] 2 = _
    rw [hL.2.2, hr0 (y 0) hy.1, hr'0]; simp

/-- Every non-parabolic Type I surface of revolution lying on an origin-centered pseudosphere
`S²₁(0, c)` satisfies `Δ^{III} x = 2 x`, hence is of coordinate finite `III`-type. -/
theorem typeI_pseudosphere_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hsph : IsOnPseudosphere lorentzPPMSign (typeIParam f g) (paramRect (Set.Ioo a b) J) c) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg', hne⟩ := exists_typeI_angle hJne hf hg hunit hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hsq : ∀ s ∈ Set.Ioo a b, f s ^ 2 + g s ^ 2 = c ^ 2 := by
    intro s hs
    have hmem :=
      (isOnPseudosphere_iff.mp hsph) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoSphere_iff, sub_zero, signedInner_lorentzPPMSign] at hmem
    simp only [typeIParam_zero, typeIParam_one, typeIParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
    calc f s ^ 2 + g s ^ 2
        = f s ^ 2 * (Real.cosh θ₀ ^ 2 - Real.sinh θ₀ ^ 2) + g s ^ 2 := by
          rw [Real.cosh_sq_sub_sinh_sq, mul_one]
      _ = f s * Real.cosh θ₀ * (f s * Real.cosh θ₀) + g s * g s -
          f s * Real.sinh θ₀ * (f s * Real.sinh θ₀) := by ring
      _ = c ^ 2 := hmem
  have horth : ∀ s ∈ Set.Ioo a b, f s * Real.cos (φ s) + g s * Real.sin (φ s) = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.cos (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.sin (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hqd : HasDerivAt (fun t ↦ f t ^ 2 + g t ^ 2)
        (2 * (f s * Real.cos (φ s) + g s * Real.sin (φ s))) s := by
      have h := (hf_d.fun_pow 2).fun_add (hg_d.fun_pow 2)
      convert h using 1; ring
    have hev : (fun t ↦ f t ^ 2 + g t ^ 2) =ᶠ[nhds s] fun _ ↦ c ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hsq
    have h0 : 2 * (f s * Real.cos (φ s) + g s * Real.sin (φ s)) = 0 := by
      rw [← hqd.deriv, hev.deriv_eq, deriv_const]
    linarith
  have hfφ : ∀ s ∈ Set.Ioo a b, f s * deriv φ s = Real.sin (φ s) := by
    intro s hs
    have hf_d : HasDerivAt f (Real.cos (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.sin (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hd : HasDerivAt (fun t ↦ f t * Real.cos (φ t) + g t * Real.sin (φ t))
        (Real.cos (φ s) * Real.cos (φ s) + f s * (-Real.sin (φ s) * deriv φ s) +
          (Real.sin (φ s) * Real.sin (φ s) + g s * (Real.cos (φ s) * deriv φ s))) s :=
      (hf_d.fun_mul ((Real.hasDerivAt_cos (φ s)).comp s hφ_at.hasDerivAt)).fun_add
        (hg_d.fun_mul ((Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt))
    have hev : (fun t ↦ f t * Real.cos (φ t) + g t * Real.sin (φ t)) =ᶠ[nhds s] fun _ ↦ 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) horth
    have h0 : 1 + deriv φ s * (g s * Real.cos (φ s) - f s * Real.sin (φ s)) = 0 := by
      have h := hd.deriv
      rw [hev.deriv_eq, deriv_const] at h
      calc 1 + deriv φ s * (g s * Real.cos (φ s) - f s * Real.sin (φ s))
          = (Real.sin (φ s) ^ 2 + Real.cos (φ s) ^ 2) +
            deriv φ s * (g s * Real.cos (φ s) - f s * Real.sin (φ s)) := by
            rw [Real.sin_sq_add_cos_sq]
        _ = Real.cos (φ s) * Real.cos (φ s) + f s * (-Real.sin (φ s) * deriv φ s) +
            (Real.sin (φ s) * Real.sin (φ s) + g s * (Real.cos (φ s) * deriv φ s)) := by ring
        _ = 0 := h.symm
    have hg_eq : g s * Real.sin (φ s) = -f s * Real.cos (φ s) := by linarith [horth s hs]
    have hgsin : (g s * Real.cos (φ s) - f s * Real.sin (φ s)) * Real.sin (φ s) = -f s := by
      calc (g s * Real.cos (φ s) - f s * Real.sin (φ s)) * Real.sin (φ s)
          = (g s * Real.sin (φ s)) * Real.cos (φ s) - f s * Real.sin (φ s) ^ 2 := by ring
        _ = (-f s * Real.cos (φ s)) * Real.cos (φ s) - f s * Real.sin (φ s) ^ 2 := by rw [hg_eq]
        _ = -f s * (Real.sin (φ s) ^ 2 + Real.cos (φ s) ^ 2) := by ring
        _ = -f s := by rw [Real.sin_sq_add_cos_sq, mul_one]
    have h0s := congr_arg (· * Real.sin (φ s)) h0
    rw [add_mul, one_mul, mul_assoc, hgsin, zero_mul] at h0s
    linarith
  have hr_eq : ∀ s ∈ Set.Ioo a b, typeIR f φ s = -2 * f s / Real.sin (φ s) := by
    intro s hs
    obtain ⟨_, _, hsin0, hφ'0⟩ := hne s hs
    rw [typeIR_def]
    field_simp [hφ'0, hsin0]
    linarith [hfφ s hs]
  have hr'0 : ∀ s ∈ Set.Ioo a b, deriv (typeIR f φ) s = 0 := by
    intro s hs
    obtain ⟨_, _, hsin0, _⟩ := hne s hs
    have hf_d : HasDerivAt f (Real.cos (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hd : HasDerivAt (fun t ↦ -2 * f t / Real.sin (φ t))
        ((-2 * Real.cos (φ s) * Real.sin (φ s) -
          (-2 * f s) * (Real.cos (φ s) * deriv φ s)) / Real.sin (φ s) ^ 2) s :=
      (hf_d.const_mul (-2)).div ((Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt) hsin0
    have hev : typeIR f φ =ᶠ[nhds s] fun t ↦ -2 * f t / Real.sin (φ t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hr_eq
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hnum : -2 * Real.cos (φ s) * Real.sin (φ s) -
        (-2 * f s) * (Real.cos (φ s) * deriv φ s) = 0 := by
      calc -2 * Real.cos (φ s) * Real.sin (φ s) - (-2 * f s) * (Real.cos (φ s) * deriv φ s)
          = -2 * Real.cos (φ s) * (Real.sin (φ s) - f s * deriv φ s) := by ring
        _ = 0 := by rw [hfφ s hs, sub_self, mul_zero]
    rw [hnum, zero_div]
  refine isCoordFiniteTypeIII_iff.mpr
    ⟨(2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ), satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  obtain ⟨_, _, hsin0, hφ'0⟩ := hne (y 0) hy.1
  have hL := typeIParam_thirdFundLaplacianVec hf hg hφ hf' hg' hy.1 hφ'0 hsin0 (y 1)
  rw [← fin2_eta y]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, typeIParam_zero, typeIParam_one,
    typeIParam_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i
  · change thirdFundLaplacianVec lorentzPPMSign (typeINormal f g) (typeIParam f g)
        ![y 0, y 1] 0 = _
    rw [hL.1, hr_eq (y 0) hy.1, hr'0 (y 0) hy.1]
    simp only [↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, add_zero, zero_mul, zero_div]
    field_simp [hsin0]
  · change thirdFundLaplacianVec lorentzPPMSign (typeINormal f g) (typeIParam f g)
        ![y 0, y 1] 1 = _
    rw [hL.2.1, hr_eq (y 0) hy.1, hr'0 (y 0) hy.1]
    simp only [↓reduceIte, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, add_zero, zero_add, zero_mul, zero_div]
    field_simp [hsin0]
    linarith [horth (y 0) hy.1]
  · change thirdFundLaplacianVec lorentzPPMSign (typeINormal f g) (typeIParam f g)
        ![y 0, y 1] 2 = _
    rw [hL.2.2, hr_eq (y 0) hy.1, hr'0 (y 0) hy.1]
    simp only [↓reduceIte, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, zero_add, zero_mul, zero_div]
    field_simp [hsin0]
    ring

/-- Classification of non-parabolic Type I surfaces of revolution of coordinate finite `III`-type:
such a surface satisfies `Δ^{III} x = A x` if and only if it is minimal or lies on an
origin-centered pseudosphere `S²₁(0, c)` (`c > 0`). -/
theorem typeI_coordFiniteTypeIII_iff {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIParam f g) (typeINormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      ∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIParam f g) (paramRect (Set.Ioo a b) J) c := by
  constructor
  · intro hft
    obtain ⟨A, hA⟩ := isCoordFiniteTypeIII_iff.mp hft
    have hg'0 : ∀ s ∈ Set.Ioo a b, deriv g s ≠ 0 := fun s hs ↦
      (typeIParam_nonparabolic_ne_zero hJne hf hg hunit hnp s hs).2
    obtain ⟨φ, hφ, hf', hg'⟩ := exists_angle_of_sq_add_sq_eq_one hf hg hunit hg'0
    obtain ⟨_, h321, _, h324, h323, h325⟩ :=
      typeI_matrix_diag hab hJ hJne hf hg hφ hf' hg' hnp hA
    by_cases heq : A 0 0 = A 1 1
    · by_cases hlam0 : A 0 0 = 0
      · left
        refine typeI_caseI_minimal hf hg hφ hf' hg' hnp fun s hs ↦ ?_
        have hr := h324 s hs
        rw [← heq, hlam0] at hr
        simpa using hr
      · right
        refine typeI_caseII_pseudosphere hab hJne hf hg hφ hf' hg' hnp hlam0 ?_ ?_
        · intro s hs; have h := h323 s hs; rwa [← heq] at h
        · intro s hs; have h := h325 s hs; rw [← heq] at h; simpa using h
    · exact False.elim (typeI_casesIII_V_false hab hJne hf hg hφ hf' hg' hnp heq h321 h325)
  · rintro (hmin | ⟨c, _, hsph⟩)
    · exact typeI_minimal_implies_coordFiniteTypeIII hJne hf hg hunit hnp hmin
    · exact typeI_pseudosphere_implies_coordFiniteTypeIII hJne hf hg hunit hnp hsph

/-- Every non-parabolic minimal Type I surface of revolution on `paramRect (Set.Ioo a b) J`
(`a < b`, `J` nonempty) is an open part of a catenoid of the 5th kind. -/
theorem typeI_minimal_isCatenoidFifthKind {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 + deriv g s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidFifthKind (typeIParam f g) (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg', hne⟩ := exists_typeI_angle hJne hf hg hunit hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hmin_eq : ∀ s ∈ Set.Ioo a b, f s * deriv φ s = -Real.sin (φ s) := by
    intro s hs
    have hf0 := (hne s hs).1
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rw [(typeIParam_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.2] at hH0
    field_simp [hf0] at hH0
    linarith
  have hff'' : ∀ s ∈ Set.Ioo a b, f s * deriv (deriv f) s = 1 - deriv f s ^ 2 := by
    intro s hs
    rw [deriv_cos_of_angle hφ hf' hs, hf' s hs]
    calc f s * (-Real.sin (φ s) * deriv φ s)
        = -(f s * deriv φ s) * Real.sin (φ s) := by ring
      _ = -(-Real.sin (φ s)) * Real.sin (φ s) := by rw [hmin_eq s hs]
      _ = Real.sin (φ s) ^ 2 := by ring
      _ = 1 - Real.cos (φ s) ^ 2 := Real.sin_sq (φ s)
  have hfg'_diff : DifferentiableOn ℝ (fun s ↦ f s * deriv g s) (Set.Ioo a b) := fun s hs ↦
    ((contDiffOn_diffAt hf (by norm_num) hs).mul
      (contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs)).differentiableWithinAt
  have hfg'_deriv : ∀ s ∈ Set.Ioo a b, deriv (fun t ↦ f t * deriv g t) s = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.cos (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg1_d : HasDerivAt (deriv g) (Real.cos (φ s) * deriv φ s) s := by
      rw [← deriv_sin_of_angle hφ hg' hs]
      exact (contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs).hasDerivAt
    have hprod := hf_d.fun_mul hg1_d
    rw [hprod.deriv, hg' s hs]
    calc Real.cos (φ s) * Real.sin (φ s) + f s * (Real.cos (φ s) * deriv φ s)
        = Real.cos (φ s) * (Real.sin (φ s) + f s * deriv φ s) := by ring
      _ = Real.cos (φ s) * (Real.sin (φ s) + -Real.sin (φ s)) := by rw [hmin_eq s hs]
      _ = 0 := by ring
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  let C : ℝ := f ((a + b) / 2) * deriv g ((a + b) / 2)
  have hCne : C ≠ 0 := mul_ne_zero (hne _ hs₀).1 (hne _ hs₀).2.1
  have hfg'_const : ∀ s ∈ Set.Ioo a b, f s * deriv g s = C := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hfg'_diff hfg'_deriv hs hs₀
  let Ap : ℝ → ℝ := fun s ↦ f s * (1 + deriv f s) * Real.exp (-g s / C)
  let Am : ℝ → ℝ := fun s ↦ f s * (1 - deriv f s) * Real.exp (g s / C)
  have hAp_d : ∀ s ∈ Set.Ioo a b, HasDerivAt Ap 0 s := by
    intro s hs
    have hf_d := (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hf1_d := (contDiffOn_deriv_diffAt (hf.of_le (by norm_num)) hs).hasDerivAt
    have hg_d := (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hexp_d : HasDerivAt (fun t ↦ Real.exp (-g t / C))
        (Real.exp (-g s / C) * (-deriv g s / C)) s :=
      (hg_d.neg.div_const C).exp
    have hprod := (hf_d.fun_mul (hf1_d.const_add 1)).fun_mul hexp_d
    have hdiv : f s * (-deriv g s / C) = -1 := by
      rw [mul_div_assoc', show f s * -deriv g s = -(f s * deriv g s) by ring,
        hfg'_const s hs, neg_div, div_self hCne]
    refine hprod.congr_deriv ?_
    calc (deriv f s * (1 + deriv f s) + f s * deriv (deriv f) s) * Real.exp (-g s / C) +
          f s * (1 + deriv f s) * (Real.exp (-g s / C) * (-deriv g s / C))
        = (deriv f s * (1 + deriv f s) + (1 - deriv f s ^ 2)) * Real.exp (-g s / C) +
            (1 + deriv f s) * Real.exp (-g s / C) * (f s * (-deriv g s / C)) := by
            rw [hff'' s hs]; ring
      _ = (deriv f s * (1 + deriv f s) + (1 - deriv f s ^ 2)) * Real.exp (-g s / C) +
            (1 + deriv f s) * Real.exp (-g s / C) * (-1) := by rw [hdiv]
      _ = 0 := by ring
  have hAm_d : ∀ s ∈ Set.Ioo a b, HasDerivAt Am 0 s := by
    intro s hs
    have hf_d := (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hf1_d := (contDiffOn_deriv_diffAt (hf.of_le (by norm_num)) hs).hasDerivAt
    have hg_d := (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hexp_d : HasDerivAt (fun t ↦ Real.exp (g t / C))
        (Real.exp (g s / C) * (deriv g s / C)) s :=
      (hg_d.div_const C).exp
    have hprod := (hf_d.fun_mul ((hasDerivAt_const s (1 : ℝ)).fun_sub hf1_d)).fun_mul hexp_d
    have hdiv : f s * (deriv g s / C) = 1 := by
      rw [← mul_div_assoc, hfg'_const s hs, div_self hCne]
    refine hprod.congr_deriv ?_
    calc (deriv f s * (1 - deriv f s) + f s * (0 - deriv (deriv f) s)) * Real.exp (g s / C) +
          f s * (1 - deriv f s) * (Real.exp (g s / C) * (deriv g s / C))
        = (deriv f s * (1 - deriv f s) - f s * deriv (deriv f) s) * Real.exp (g s / C) +
            (1 - deriv f s) * Real.exp (g s / C) * (f s * (deriv g s / C)) := by ring
      _ = (deriv f s * (1 - deriv f s) - (1 - deriv f s ^ 2)) * Real.exp (g s / C) +
            (1 - deriv f s) * Real.exp (g s / C) * 1 := by rw [hff'' s hs, hdiv]
      _ = 0 := by ring
  let cp : ℝ := Ap ((a + b) / 2)
  let cm : ℝ := Am ((a + b) / 2)
  have hAp_eq : ∀ s ∈ Set.Ioo a b, Ap s = cp := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hAp_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hAp_d t ht).deriv) hs hs₀
  have hAm_eq : ∀ s ∈ Set.Ioo a b, Am s = cm := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hAm_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hAm_d t ht).deriv) hs hs₀
  have hcpcm : cp * cm = C ^ 2 := by
    dsimp only [cp, cm, Ap, Am]
    have hexp : Real.exp (-g ((a + b) / 2) / C) * Real.exp (g ((a + b) / 2) / C) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hu : 1 - deriv f ((a + b) / 2) ^ 2 = deriv g ((a + b) / 2) ^ 2 := by
      linarith [hunit _ hs₀]
    calc f ((a + b) / 2) * (1 + deriv f ((a + b) / 2)) * Real.exp (-g ((a + b) / 2) / C) *
          (f ((a + b) / 2) * (1 - deriv f ((a + b) / 2)) * Real.exp (g ((a + b) / 2) / C))
        = f ((a + b) / 2) ^ 2 * (1 - deriv f ((a + b) / 2) ^ 2) *
          (Real.exp (-g ((a + b) / 2) / C) * Real.exp (g ((a + b) / 2) / C)) := by ring
      _ = f ((a + b) / 2) ^ 2 * deriv g ((a + b) / 2) ^ 2 * 1 := by rw [hu, hexp]
      _ = C ^ 2 := by dsimp only [C]; ring
  have ha0_pos : 0 < |C| := abs_pos.mpr hCne
  have hcp_ne : cp ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hcpcm; exact pow_ne_zero 2 hCne hcpcm.symm
  let a₀ : ℝ := |C|
  let g₀ : ℝ := -C * Real.log (|cp| / a₀)
  have hcp_abs : |cp| = a₀ * Real.exp (-g₀ / C) := by
    have hdiv : -g₀ / C = Real.log (|cp| / a₀) := by dsimp only [g₀]; field_simp [hCne]
    rw [hdiv, Real.exp_log (div_pos (abs_pos.mpr hcp_ne) ha0_pos)]
    dsimp only [a₀]
    field_simp [ne_of_gt ha0_pos]
  have hcm_abs : |cm| = a₀ * Real.exp (g₀ / C) := by
    have habs_prod : |cp| * |cm| = a₀ ^ 2 := by
      dsimp only [a₀]
      rw [← abs_mul, hcpcm, abs_of_nonneg (sq_nonneg C), sq_abs]
    have hmul : a₀ * Real.exp (-g₀ / C) * (a₀ * Real.exp (g₀ / C)) = a₀ ^ 2 := by
      have hexp : Real.exp (-g₀ / C) * Real.exp (g₀ / C) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc a₀ * Real.exp (-g₀ / C) * (a₀ * Real.exp (g₀ / C))
          = a₀ ^ 2 * (Real.exp (-g₀ / C) * Real.exp (g₀ / C)) := by ring
        _ = a₀ ^ 2 := by rw [hexp, mul_one]
    have hne_lhs : |cp| ≠ 0 := abs_ne_zero.mpr hcp_ne
    rw [hcp_abs] at habs_prod hne_lhs
    exact mul_left_cancel₀ hne_lhs (habs_prod.trans hmul.symm)
  rw [isCatenoidFifthKind_def]
  refine ⟨a₀, g₀, ha0_pos, fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  simp only [typeIParam_zero, typeIParam_one, typeIParam_two]
  have hs := hy.1
  have h2f : 2 * f (y 0) =
      cp * Real.exp (g (y 0) / C) + cm * Real.exp (-g (y 0) / C) := by
    have h1 := hAp_eq (y 0) hs
    have h2 := hAm_eq (y 0) hs
    dsimp only [Ap, Am] at h1 h2
    have hp1 : f (y 0) * (1 + deriv f (y 0)) = cp * Real.exp (g (y 0) / C) := by
      rw [← h1, mul_assoc, ← Real.exp_add,
        show -g (y 0) / C + g (y 0) / C = 0 by ring, Real.exp_zero, mul_one]
    have hm1 : f (y 0) * (1 - deriv f (y 0)) = cm * Real.exp (-g (y 0) / C) := by
      rw [← h2, mul_assoc, ← Real.exp_add,
        show g (y 0) / C + -g (y 0) / C = 0 by ring, Real.exp_zero, mul_one]
    linarith
  have hsq_abs : (2 * f (y 0)) ^ 2 =
      (|cp| * Real.exp (g (y 0) / C) + |cm| * Real.exp (-g (y 0) / C)) ^ 2 := by
    rw [h2f]
    have hprod_eq : |cp| * |cm| = cp * cm := by
      rw [← abs_mul, hcpcm, abs_of_nonneg (sq_nonneg C)]
    have hsqp : |cp| ^ 2 = cp ^ 2 := sq_abs cp
    have hsqm : |cm| ^ 2 = cm ^ 2 := sq_abs cm
    calc (cp * Real.exp (g (y 0) / C) + cm * Real.exp (-g (y 0) / C)) ^ 2
        = cp ^ 2 * Real.exp (g (y 0) / C) ^ 2 +
          2 * (cp * cm) * (Real.exp (g (y 0) / C) * Real.exp (-g (y 0) / C)) +
          cm ^ 2 * Real.exp (-g (y 0) / C) ^ 2 := by ring
      _ = |cp| ^ 2 * Real.exp (g (y 0) / C) ^ 2 +
          2 * (|cp| * |cm|) * (Real.exp (g (y 0) / C) * Real.exp (-g (y 0) / C)) +
          |cm| ^ 2 * Real.exp (-g (y 0) / C) ^ 2 := by rw [← hsqp, ← hsqm, ← hprod_eq]
      _ = (|cp| * Real.exp (g (y 0) / C) + |cm| * Real.exp (-g (y 0) / C)) ^ 2 := by ring
  have hcosh_eq : |cp| * Real.exp (g (y 0) / C) + |cm| * Real.exp (-g (y 0) / C) =
      2 * a₀ * Real.cosh ((g (y 0) - g₀) / a₀) := by
    rw [hcp_abs, hcm_abs]
    have h1 : Real.exp (-g₀ / C) * Real.exp (g (y 0) / C) = Real.exp ((g (y 0) - g₀) / C) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (g₀ / C) * Real.exp (-g (y 0) / C) =
        Real.exp (-((g (y 0) - g₀) / C)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcosh_C : Real.cosh ((g (y 0) - g₀) / C) = Real.cosh ((g (y 0) - g₀) / a₀) := by
      dsimp only [a₀]
      rcases lt_or_gt_of_ne hCne with hneg | hpos
      · rw [abs_of_neg hneg, div_neg, Real.cosh_neg]
      · rw [abs_of_pos hpos]
    rw [← hcosh_C, Real.cosh_eq]
    calc a₀ * Real.exp (-g₀ / C) * Real.exp (g (y 0) / C) +
          a₀ * Real.exp (g₀ / C) * Real.exp (-g (y 0) / C)
        = a₀ * (Real.exp (-g₀ / C) * Real.exp (g (y 0) / C) +
          Real.exp (g₀ / C) * Real.exp (-g (y 0) / C)) := by ring
      _ = a₀ * (Real.exp ((g (y 0) - g₀) / C) + Real.exp (-((g (y 0) - g₀) / C))) := by
          rw [h1, h2]
      _ = 2 * a₀ * ((Real.exp ((g (y 0) - g₀) / C) +
          Real.exp (-((g (y 0) - g₀) / C))) / 2) := by ring
  have hf2 : f (y 0) ^ 2 = (a₀ * Real.cosh ((g (y 0) - g₀) / a₀)) ^ 2 := by
    rw [hcosh_eq] at hsq_abs
    linarith [show (2 * f (y 0)) ^ 2 = 4 * f (y 0) ^ 2 by ring,
      show (2 * a₀ * Real.cosh ((g (y 0) - g₀) / a₀)) ^ 2 =
        4 * (a₀ * Real.cosh ((g (y 0) - g₀) / a₀)) ^ 2 by ring]
  calc (f (y 0) * Real.cosh (y 1)) ^ 2 - (f (y 0) * Real.sinh (y 1)) ^ 2
      = f (y 0) ^ 2 * (Real.cosh (y 1) ^ 2 - Real.sinh (y 1) ^ 2) := by ring
    _ = f (y 0) ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
    _ = (a₀ * Real.cosh ((g (y 0) - g₀) / a₀)) ^ 2 := hf2

end Papers.arxiv_2208_12578
