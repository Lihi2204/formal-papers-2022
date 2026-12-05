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

public import Papers.arxiv_2208_12578.TypeIBMinusCases

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Type IB- Surfaces of Revolution (`g'^2 - f'^2 = -1`): Classification and Minimal Integration

Converse finite-type proofs (`Δ^{III} x = 0`, `Δ^{III} x = 2 x`), branch classification
(`typeIBMinus_coordFiniteTypeIII_iff`), and minimal profile integration into catenoids of the 4th
kind (`typeIBMinus_minimal_isCatenoidFourthKind`) for the timelike Type IB branch (`IB-`:
`g'^2 - f'^2 = -1`, `f' > 0`) in `arXiv:2208.12578v1` (Section 2, line 141).

## Main declarations

- `typeIBMinus_minimal_isCatenoidFourthKind`
- `typeIBMinus_minimal_implies_coordFiniteTypeIII`
- `typeIBMinus_pseudosphere_implies_coordFiniteTypeIII`
- `typeIBMinus_coordFiniteTypeIII_iff`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 2, line 141):
  timelike Type IB branch (`g'^2 - f'^2 = -1`), minimal catenoid of the 4th kind, and
  pseudosphere `S^2_1(0, c)`.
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

private lemma deriv_cosh_of_hypAngle {a b s : ℝ} {u φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hu' : ∀ t ∈ Set.Ioo a b, deriv u t = Real.cosh (φ t)) (hs : s ∈ Set.Ioo a b) :
    deriv (deriv u) s = Real.sinh (φ s) * deriv φ s :=
  (((Real.hasDerivAt_cosh (φ s)).comp s
    (contDiffOn_diffAt hφ (by norm_num) hs).hasDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hu')).deriv

private lemma deriv_sinh_of_hypAngle {a b s : ℝ} {u φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hu' : ∀ t ∈ Set.Ioo a b, deriv u t = Real.sinh (φ t)) (hs : s ∈ Set.Ioo a b) :
    deriv (deriv u) s = Real.cosh (φ s) * deriv φ s :=
  (((Real.hasDerivAt_sinh (φ s)).comp s
    (contDiffOn_diffAt hφ (by norm_num) hs).hasDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hu')).deriv

private lemma exists_typeIBMinus_angle {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hf_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv f s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Ioo a b) ∧
      (∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s)) ∧
      (∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s)) ∧
      (∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv f s ≠ 0 ∧ deriv g s ≠ 0 ∧
        Real.sinh (φ s) ≠ 0 ∧ deriv φ s ≠ 0) := by
  have hunit' : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1 := fun s hs ↦ by
    linarith [hunit s hs]
  obtain ⟨φ, hφ, hf', hg'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hg hunit' hf_pos
  exact ⟨φ, hφ, hf', hg', typeIBMinus_angle_ne_zero hJne hf hg hφ hf' hg' hnp⟩

/-- Every non-parabolic minimal `IB-` surface of revolution is an open part of a catenoid of the
4th kind (`z^2 - x^2 = (a sinh((y - g₀)/a))^2`). -/
theorem typeIBMinus_minimal_isCatenoidFourthKind {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hf_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv f s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCatenoidFourthKind (typeIBParam f g) (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg', hne⟩ := exists_typeIBMinus_angle hJne hf hg hunit hf_pos hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hmin_eq : ∀ s ∈ Set.Ioo a b, f s * deriv φ s = -Real.sinh (φ s) := by
    intro s hs
    have hf0 := (hne s hs).1
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rw [(typeIBMinus_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.2] at hH0
    field_simp [hf0] at hH0; linarith
  have hs₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hfg'_diff : DifferentiableOn ℝ (fun s ↦ f s * deriv g s) (Set.Ioo a b) := fun s hs ↦
    ((contDiffOn_diffAt hf (by norm_num) hs).mul
      (contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs)).differentiableWithinAt
  have hfg'_deriv : ∀ s ∈ Set.Ioo a b, deriv (fun t ↦ f t * deriv g t) s = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.cosh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg1_d : HasDerivAt (deriv g) (Real.cosh (φ s) * deriv φ s) s := by
      rw [← deriv_sinh_of_hypAngle hφ hg' hs]
      exact (contDiffOn_deriv_diffAt (hg.of_le (by norm_num)) hs).hasDerivAt
    rw [(hf_d.fun_mul hg1_d).deriv, hg' s hs]
    calc Real.cosh (φ s) * Real.sinh (φ s) + f s * (Real.cosh (φ s) * deriv φ s)
        = Real.cosh (φ s) * (Real.sinh (φ s) + f s * deriv φ s) := by ring
      _ = Real.cosh (φ s) * (Real.sinh (φ s) + -Real.sinh (φ s)) := by rw [hmin_eq s hs]
      _ = 0 := by ring
  let C : ℝ := f ((a + b) / 2) * deriv g ((a + b) / 2)
  have hCne : C ≠ 0 := mul_ne_zero (hne _ hs₀).1 (hne _ hs₀).2.2.1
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
  rw [isCatenoidFourthKind_def]
  refine ⟨a₀, g₀, abs_pos.mpr hCne, fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  simp only [typeIBParam_zero, typeIBParam_one, typeIBParam_two]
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
  calc (f (y 0) * Real.cosh (y 1)) ^ 2 - (f (y 0) * Real.sinh (y 1)) ^ 2
      = f (y 0) ^ 2 * (Real.cosh (y 1) ^ 2 - Real.sinh (y 1) ^ 2) := by ring
    _ = f (y 0) ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]
    _ = (a₀ * Real.sinh ((g (y 0) - g₀) / a₀)) ^ 2 := hf2

/-- Every non-parabolic minimal `IB-` surface satisfies `Δ^{III} x = 0`. -/
theorem typeIBMinus_minimal_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hf_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv f s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg', hne⟩ := exists_typeIBMinus_angle hJne hf hg hunit hf_pos hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hr0 : ∀ s ∈ Set.Ioo a b, typeIBMinusR f φ s = 0 := by
    intro s hs
    obtain ⟨hf0, _, _, hsinh0, hφ'0⟩ := hne s hs
    have hH0 :=
      ((isMinimalHypersurfaceOn_iff.mp hmin) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
    rw [(typeIBMinus_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.2] at hH0
    rw [typeIBMinusR_def]
    field_simp [hφ'0, hsinh0, hf0] at hH0 ⊢; linarith
  refine isCoordFiniteTypeIII_iff.mpr ⟨0, satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  obtain ⟨_, _, _, hsinh0, hφ'0⟩ := hne (y 0) hy.1
  have hr'0 : deriv (typeIBMinusR f φ) (y 0) = 0 := by
    have hev : typeIBMinusR f φ =ᶠ[nhds (y 0)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy.1) hr0
    rw [hev.deriv_eq, deriv_const]
  have hL := typeIBMinus_thirdFundLaplacianVec hf hg hφ hf' hg' hy.1 hφ'0 hsinh0 (y 1)
  rw [← fin2_eta y]
  ext i
  fin_cases i
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 0 = _
    rw [hL.1, hr0 (y 0) hy.1, hr'0]; simp
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 1 = _
    rw [hL.2.1, hr0 (y 0) hy.1, hr'0]; simp
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 2 = _
    rw [hL.2.2, hr0 (y 0) hy.1, hr'0]; simp

/-- Every non-parabolic `IB-` surface lying on `S^2_1(0, c)` satisfies `Δ^{III} x = 2 x`. -/
theorem typeIBMinus_pseudosphere_implies_coordFiniteTypeIII {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    {c : ℝ} (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hf_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv f s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J))
    (hsph : IsOnPseudosphere lorentzPPMSign (typeIBParam f g)
      (paramRect (Set.Ioo a b) J) c) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J) := by
  obtain ⟨φ, hφ, hf', hg', hne⟩ := exists_typeIBMinus_angle hJne hf hg hunit hf_pos hnp
  obtain ⟨θ₀, hθ₀⟩ := hJne
  have hsq : ∀ s ∈ Set.Ioo a b, g s ^ 2 - f s ^ 2 = c ^ 2 := by
    intro s hs
    have hmem := (isOnPseudosphere_iff.mp hsph) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
    rw [mem_pseudoSphere_iff, sub_zero, signedInner_lorentzPPMSign] at hmem
    simp only [typeIBParam_zero, typeIBParam_one, typeIBParam_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
    calc g s ^ 2 - f s ^ 2
        = g s ^ 2 - f s ^ 2 * (Real.cosh θ₀ ^ 2 - Real.sinh θ₀ ^ 2) := by
          rw [Real.cosh_sq_sub_sinh_sq, mul_one]
      _ = f s * Real.sinh θ₀ * (f s * Real.sinh θ₀) + g s * g s -
          f s * Real.cosh θ₀ * (f s * Real.cosh θ₀) := by ring
      _ = c ^ 2 := hmem
  have horth : ∀ s ∈ Set.Ioo a b, g s * Real.sinh (φ s) - f s * Real.cosh (φ s) = 0 := by
    intro s hs
    have hf_d : HasDerivAt f (Real.cosh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.sinh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hqd : HasDerivAt (fun t ↦ g t ^ 2 - f t ^ 2)
        (2 * (g s * Real.sinh (φ s) - f s * Real.cosh (φ s))) s := by
      have h := (hg_d.fun_pow 2).fun_sub (hf_d.fun_pow 2)
      convert h using 1; ring
    have hev : (fun t ↦ g t ^ 2 - f t ^ 2) =ᶠ[nhds s] fun _ ↦ c ^ 2 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hsq
    have h0 : 2 * (g s * Real.sinh (φ s) - f s * Real.cosh (φ s)) = 0 := by
      rw [← hqd.deriv, hev.deriv_eq, deriv_const]
    linarith
  have hfφ : ∀ s ∈ Set.Ioo a b, f s * deriv φ s = Real.sinh (φ s) := by
    intro s hs
    have hf_d : HasDerivAt f (Real.cosh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hg_d : HasDerivAt g (Real.sinh (φ s)) s := by
      rw [← hg' s hs]; exact (contDiffOn_diffAt hg (by norm_num) hs).hasDerivAt
    have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hd : HasDerivAt (fun t ↦ g t * Real.sinh (φ t) - f t * Real.cosh (φ t))
        ((Real.sinh (φ s) * Real.sinh (φ s) + g s * (Real.cosh (φ s) * deriv φ s)) -
          (Real.cosh (φ s) * Real.cosh (φ s) + f s * (Real.sinh (φ s) * deriv φ s))) s :=
      (hg_d.fun_mul ((Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt)).fun_sub
        (hf_d.fun_mul ((Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt))
    have hev : (fun t ↦ g t * Real.sinh (φ t) - f t * Real.cosh (φ t)) =ᶠ[nhds s] fun _ ↦ 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) horth
    have h0 : deriv φ s * (g s * Real.cosh (φ s) - f s * Real.sinh (φ s)) = 1 := by
      have h := hd.deriv
      rw [hev.deriv_eq, deriv_const] at h
      calc deriv φ s * (g s * Real.cosh (φ s) - f s * Real.sinh (φ s))
          = ((Real.sinh (φ s) * Real.sinh (φ s) + g s * (Real.cosh (φ s) * deriv φ s)) -
              (Real.cosh (φ s) * Real.cosh (φ s) + f s * (Real.sinh (φ s) * deriv φ s))) +
            (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by ring
        _ = 0 + 1 := by rw [h, Real.cosh_sq_sub_sinh_sq]
        _ = 1 := by ring
    have hg_eq : g s * Real.sinh (φ s) = f s * Real.cosh (φ s) := by linarith [horth s hs]
    have hmul := congr_arg (· * Real.sinh (φ s)) h0
    calc f s * deriv φ s = f s * deriv φ s * (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) := by
          rw [Real.cosh_sq_sub_sinh_sq, mul_one]
      _ = deriv φ s * (f s * Real.cosh (φ s) * Real.cosh (φ s) -
          f s * Real.sinh (φ s) * Real.sinh (φ s)) := by ring
      _ = deriv φ s * (g s * Real.cosh (φ s) - f s * Real.sinh (φ s)) * Real.sinh (φ s) := by
          rw [← hg_eq]; ring
      _ = Real.sinh (φ s) := by rw [hmul, one_mul]
  have hr_eq : ∀ s ∈ Set.Ioo a b, typeIBMinusR f φ s = 2 * f s / Real.sinh (φ s) := by
    intro s hs
    obtain ⟨_, _, _, hsinh0, hφ'0⟩ := hne s hs
    rw [typeIBMinusR_def]
    field_simp [hφ'0, hsinh0]
    linarith [hfφ s hs]
  have hr'0 : ∀ s ∈ Set.Ioo a b, deriv (typeIBMinusR f φ) s = 0 := by
    intro s hs
    have hsinh0 := (hne s hs).2.2.2.1
    have hf_d : HasDerivAt f (Real.cosh (φ s)) s := by
      rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
    have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hd : HasDerivAt (fun t ↦ 2 * f t / Real.sinh (φ t))
        ((2 * Real.cosh (φ s) * Real.sinh (φ s) -
          2 * f s * (Real.cosh (φ s) * deriv φ s)) / Real.sinh (φ s) ^ 2) s :=
      (hf_d.const_mul 2).div ((Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt) hsinh0
    have hev : typeIBMinusR f φ =ᶠ[nhds s] fun t ↦ 2 * f t / Real.sinh (φ t) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hr_eq
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hnum : 2 * Real.cosh (φ s) * Real.sinh (φ s) -
        2 * f s * (Real.cosh (φ s) * deriv φ s) = 0 := by
      calc 2 * Real.cosh (φ s) * Real.sinh (φ s) - 2 * f s * (Real.cosh (φ s) * deriv φ s)
          = 2 * Real.cosh (φ s) * (Real.sinh (φ s) - f s * deriv φ s) := by ring
        _ = 0 := by rw [hfφ s hs, sub_self, mul_zero]
    rw [hnum, zero_div]
  refine isCoordFiniteTypeIII_iff.mpr
    ⟨(2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ), satisfiesMatrixLaplaceIII_iff.mpr fun y hy ↦ ?_⟩
  rw [mem_paramRect_iff] at hy
  obtain ⟨_, _, _, hsinh0, hφ'0⟩ := hne (y 0) hy.1
  have hL := typeIBMinus_thirdFundLaplacianVec hf hg hφ hf' hg' hy.1 hφ'0 hsinh0 (y 1)
  rw [← fin2_eta y]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, typeIBParam_zero, typeIBParam_one,
    typeIBParam_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 0 = _
    rw [hL.1, hr_eq (y 0) hy.1, hr'0 (y 0) hy.1]
    simp only [↓reduceIte, Fin.zero_eta, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, add_zero, zero_mul, zero_div]
    field_simp [hsinh0]
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 1 = _
    rw [hL.2.1, hr_eq (y 0) hy.1, hr'0 (y 0) hy.1]
    simp only [↓reduceIte, Fin.mk_one, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, add_zero, zero_add, zero_mul, zero_div]
    field_simp [hsinh0]
    linarith [horth (y 0) hy.1]
  · change thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g)
        ![y 0, y 1] 2 = _
    rw [hL.2.2, hr_eq (y 0) hy.1, hr'0 (y 0) hy.1]
    simp only [↓reduceIte, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, zero_add, zero_mul, zero_div]
    field_simp [hsinh0]; ring

/-- Classification of non-parabolic `IB-` surfaces of coordinate finite `III`-type: such a
surface satisfies `Δ^{III} x = A x` iff it is minimal or lies on `S^2_1(0, c)` (`c > 0`). -/
theorem typeIBMinus_coordFiniteTypeIII_iff {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hJ : IsOpen J) (hJne : J.Nonempty)
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hf_pos : ∀ s ∈ Set.Ioo a b, 0 < deriv f s)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    IsCoordFiniteTypeIII lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) ↔
      IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
        (paramRect (Set.Ioo a b) J) ∨
      ∃ c : ℝ, 0 < c ∧
        IsOnPseudosphere lorentzPPMSign (typeIBParam f g) (paramRect (Set.Ioo a b) J) c := by
  constructor
  · intro hft
    obtain ⟨A, hA⟩ := isCoordFiniteTypeIII_iff.mp hft
    have hunit' : ∀ s ∈ Set.Ioo a b, deriv f s ^ 2 - deriv g s ^ 2 = 1 := fun s hs ↦ by
      linarith [hunit s hs]
    obtain ⟨φ, hφ, hf', hg'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hg hunit' hf_pos
    obtain ⟨_, h1, _, hr, hr'1, hr'2⟩ :=
      typeIBMinus_matrix_diag hab hJ hJne hf hg hφ hf' hg' hnp hA
    by_cases heq : A 0 0 = A 1 1
    · by_cases hlam0 : A 0 0 = 0
      · left
        refine typeIBMinus_caseI_minimal hf hg hφ hf' hg' hnp fun s hs ↦ ?_
        have h := hr s hs
        rw [← heq, hlam0] at h
        simpa using h
      · right
        refine typeIBMinus_caseII_pseudosphere hab hJne hf hg hφ hf' hg' hnp hlam0 ?_ ?_
        · intro s hs; have h := hr'1 s hs; rwa [← heq] at h
        · intro s hs; have h := hr'2 s hs; rw [← heq] at h; simpa using h
    · exact False.elim (typeIBMinus_casesIII_V_false hab hJne hf hg hφ hf' hg' hnp heq h1 hr'2)
  · rintro (hmin | ⟨c, _, hsph⟩)
    · exact typeIBMinus_minimal_implies_coordFiniteTypeIII hJne hf hg hunit hf_pos hnp hmin
    · exact typeIBMinus_pseudosphere_implies_coordFiniteTypeIII hJne hf hg hunit hf_pos hnp hsph

end Papers.arxiv_2208_12578
