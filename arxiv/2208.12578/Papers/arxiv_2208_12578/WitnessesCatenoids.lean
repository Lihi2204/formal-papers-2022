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

public import Papers.arxiv_2208_12578.Classification
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Joint Non-Vacuity Witnesses for Catenoids of Kinds 1 through 5

Explicit non-parabolic surfaces of revolution witnessing `S.IsValid`,
`IsCoordFiniteTypeIII S.sign S.param S.normal S.domain`, and the five catenoid branches of
`classification_coordFiniteTypeIII` (`IsCatenoidFirstKind` through `IsCatenoidFifthKind`), proved
under standard Lean axioms.

## Main declarations

- `catenoidFirstKind_witness`, `catenoidSecondKind_witness`, `catenoidThirdKind_witness`,
  `catenoidFourthKind_witness`, `catenoidFifthKind_witness`
-/

public section

open scoped BigOperators Matrix
open PseudoEuclidean

namespace Papers.arxiv_2208_12578

private lemma fin2_eta (y : Fin 2 → ℝ) : ![y 0, y 1] = y := by
  ext i; fin_cases i <;> rfl

private lemma J01_nonempty : (Set.Ioo (0 : ℝ) 1).Nonempty :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-! ### 1. Analytic Profile Helpers -/

private lemma catenaryProfile_props :
    let f : ℝ → ℝ := fun s ↦ Real.sqrt (s ^ 2 - 1)
    let g : ℝ → ℝ := fun s ↦ Real.log (s + Real.sqrt (s ^ 2 - 1))
    ContDiffOn ℝ 3 f (Set.Ioo 2 3) ∧ ContDiffOn ℝ 3 g (Set.Ioo 2 3) ∧
      (∀ s ∈ Set.Ioo (2 : ℝ) 3, 0 < f s) ∧
      (∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv f s = s / Real.sqrt (s ^ 2 - 1)) ∧
      (∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv g s = 1 / Real.sqrt (s ^ 2 - 1)) ∧
      (∀ s ∈ Set.Ioo (2 : ℝ) 3, 0 < deriv f s) ∧
      (∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv f s ^ 2 - deriv g s ^ 2 = 1) ∧
      ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Ioo 2 3) ∧
        (∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv f s = Real.cosh (φ s)) ∧
        (∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv g s = Real.sinh (φ s)) ∧
        (∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv φ s = -1 / (s ^ 2 - 1)) := by
  intro f g
  have hsq_pos : ∀ s ∈ Set.Ioo (2 : ℝ) 3, 0 < s ^ 2 - 1 := fun s hs ↦ by nlinarith [hs.1]
  have hrt_pos : ∀ s ∈ Set.Ioo (2 : ℝ) 3, 0 < Real.sqrt (s ^ 2 - 1) :=
    fun s hs ↦ Real.sqrt_pos.mpr (hsq_pos s hs)
  have harg_pos : ∀ s ∈ Set.Ioo (2 : ℝ) 3, 0 < s + Real.sqrt (s ^ 2 - 1) :=
    fun s hs ↦ by linarith [hs.1, hrt_pos s hs]
  have hf : ContDiffOn ℝ 3 f (Set.Ioo 2 3) :=
    ((contDiffOn_id.pow 2).sub contDiffOn_const).sqrt fun s hs ↦ ne_of_gt (hsq_pos s hs)
  have hg : ContDiffOn ℝ 3 g (Set.Ioo 2 3) :=
    (contDiffOn_id.add hf).log fun s hs ↦ ne_of_gt (harg_pos s hs)
  have hf_hd : ∀ s ∈ Set.Ioo (2 : ℝ) 3, HasDerivAt f (s / Real.sqrt (s ^ 2 - 1)) s := by
    intro s hs
    have h1 := ((hasDerivAt_pow 2 s).sub_const 1).sqrt (ne_of_gt (hsq_pos s hs))
    convert h1 using 1
    have hrt0 : Real.sqrt (s ^ 2 - 1) ≠ 0 := ne_of_gt (hrt_pos s hs)
    field_simp [hrt0]
    ring
  have hf_deriv : ∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv f s = s / Real.sqrt (s ^ 2 - 1) :=
    fun s hs ↦ (hf_hd s hs).deriv
  have hg_deriv : ∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv g s = 1 / Real.sqrt (s ^ 2 - 1) := by
    intro s hs
    have hsum : HasDerivAt (fun t ↦ t + Real.sqrt (t ^ 2 - 1))
        (1 + s / Real.sqrt (s ^ 2 - 1)) s := (hasDerivAt_id' s).fun_add (hf_hd s hs)
    have hlog := hsum.log (ne_of_gt (harg_pos s hs))
    rw [hlog.deriv]
    have hrt0 : Real.sqrt (s ^ 2 - 1) ≠ 0 := ne_of_gt (hrt_pos s hs)
    have harg0 : s + Real.sqrt (s ^ 2 - 1) ≠ 0 := ne_of_gt (harg_pos s hs)
    field_simp [hrt0, harg0]
    ring
  have hf'_pos : ∀ s ∈ Set.Ioo (2 : ℝ) 3, 0 < deriv f s := fun s hs ↦ by
    rw [hf_deriv s hs]
    exact div_pos (by linarith [hs.1]) (hrt_pos s hs)
  have hunit : ∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv f s ^ 2 - deriv g s ^ 2 = 1 := fun s hs ↦ by
    rw [hf_deriv s hs, hg_deriv s hs]
    have hsq0 : s ^ 2 - 1 ≠ 0 := ne_of_gt (hsq_pos s hs)
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt (hsq_pos s hs))]
    field_simp [hsq0]
  obtain ⟨φ, hφ, hf', hg'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hg hunit hf'_pos
  have hφ_deriv : ∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv φ s = -1 / (s ^ 2 - 1) := by
    intro s hs
    have hφ_at : DifferentiableAt ℝ φ s :=
      (hφ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
    have hL : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
    have hrt0 : Real.sqrt (s ^ 2 - 1) ≠ 0 := ne_of_gt (hrt_pos s hs)
    have hR : HasDerivAt (fun t ↦ 1 / Real.sqrt (t ^ 2 - 1))
        (-s / ((s ^ 2 - 1) * Real.sqrt (s ^ 2 - 1))) s := by
      have hinv := (hf_hd s hs).inv hrt0
      convert hinv using 1
      · ext t; simp [f]
      · rw [Real.sq_sqrt (le_of_lt (hsq_pos s hs))]
        have hsq0 : s ^ 2 - 1 ≠ 0 := ne_of_gt (hsq_pos s hs)
        field_simp [hrt0, hsq0]
    have hev : (fun t ↦ Real.sinh (φ t)) =ᶠ[nhds s] fun t ↦ 1 / Real.sqrt (t ^ 2 - 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [← hg' t ht, hg_deriv t ht]
    have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
    rw [← hf' s hs, hf_deriv s hs] at heq
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hsq0 : s ^ 2 - 1 ≠ 0 := ne_of_gt (hsq_pos s hs)
    field_simp [hrt0, hs0, hsq0] at heq ⊢
    linarith
  exact ⟨hf, hg, hrt_pos, hf_deriv, hg_deriv, hf'_pos, hunit, φ, hφ, hf', hg', hφ_deriv⟩

private lemma circleProfile_props :
    let f : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s ^ 2)
    let g : ℝ → ℝ := Real.arcsin
    ContDiffOn ℝ 3 f (Set.Ioo (1 / 4) (3 / 4)) ∧
      ContDiffOn ℝ 3 g (Set.Ioo (1 / 4) (3 / 4)) ∧
      (∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), 0 < f s) ∧
      (∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv f s = -s / Real.sqrt (1 - s ^ 2)) ∧
      (∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv g s = 1 / Real.sqrt (1 - s ^ 2)) ∧
      (∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), 0 < deriv g s) ∧
      (∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv g s ^ 2 - deriv f s ^ 2 = 1) ∧
      ∃ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Set.Ioo (1 / 4) (3 / 4)) ∧
        (∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv g s = Real.cosh (φ s)) ∧
        (∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv f s = Real.sinh (φ s)) ∧
        (∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv φ s = -1 / (1 - s ^ 2)) := by
  intro f g
  have hsq_pos : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), 0 < 1 - s ^ 2 :=
    fun s hs ↦ by nlinarith [hs.1, hs.2]
  have hrt_pos : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), 0 < Real.sqrt (1 - s ^ 2) :=
    fun s hs ↦ Real.sqrt_pos.mpr (hsq_pos s hs)
  have hf : ContDiffOn ℝ 3 f (Set.Ioo (1 / 4) (3 / 4)) :=
    (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun s hs ↦ ne_of_gt (hsq_pos s hs)
  have hg : ContDiffOn ℝ 3 g (Set.Ioo (1 / 4) (3 / 4)) := fun s hs ↦
    (Real.contDiffAt_arcsin (by linarith [hs.1]) (by linarith [hs.2])).contDiffWithinAt
  have hf_hd : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4),
      HasDerivAt f (-s / Real.sqrt (1 - s ^ 2)) s := by
    intro s hs
    have h1 := ((hasDerivAt_const s 1).fun_sub (hasDerivAt_pow 2 s)).sqrt
      (ne_of_gt (hsq_pos s hs))
    convert h1 using 1
    have hrt0 : Real.sqrt (1 - s ^ 2) ≠ 0 := ne_of_gt (hrt_pos s hs)
    field_simp [hrt0]
    ring
  have hf_deriv : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv f s = -s / Real.sqrt (1 - s ^ 2) :=
    fun s hs ↦ (hf_hd s hs).deriv
  have hg_deriv : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv g s = 1 / Real.sqrt (1 - s ^ 2) :=
    fun s hs ↦ (Real.hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2])).deriv
  have hg'_pos : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), 0 < deriv g s := fun s hs ↦ by
    rw [hg_deriv s hs]
    exact div_pos zero_lt_one (hrt_pos s hs)
  have hunit : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv g s ^ 2 - deriv f s ^ 2 = 1 := by
    intro s hs
    rw [hg_deriv s hs, hf_deriv s hs]
    have hsq0 : 1 - s ^ 2 ≠ 0 := ne_of_gt (hsq_pos s hs)
    rw [div_pow, div_pow, one_pow, neg_sq, Real.sq_sqrt (le_of_lt (hsq_pos s hs))]
    field_simp [hsq0]
  obtain ⟨φ, hφ, hg', hf'⟩ := exists_hypAngle_of_sq_sub_sq_eq_one hf hunit hg'_pos
  have hφ_deriv : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv φ s = -1 / (1 - s ^ 2) := by
    intro s hs
    have hφ_at : DifferentiableAt ℝ φ s :=
      (hφ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
    have hL : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
    have hrt0 : Real.sqrt (1 - s ^ 2) ≠ 0 := ne_of_gt (hrt_pos s hs)
    have hR : HasDerivAt (fun t ↦ -t / Real.sqrt (1 - t ^ 2))
        (-1 / ((1 - s ^ 2) * Real.sqrt (1 - s ^ 2))) s := by
      have hdiv := ((hasDerivAt_id' s).fun_neg).fun_div (hf_hd s hs) hrt0
      convert hdiv using 1
      have hsq0 : 1 - s ^ 2 ≠ 0 := ne_of_gt (hsq_pos s hs)
      dsimp only [f]
      rw [Real.sq_sqrt (le_of_lt (hsq_pos s hs))]
      field_simp [hrt0, hsq0]
      rw [Real.sq_sqrt (le_of_lt (hsq_pos s hs))]
      ring
    have hev : (fun t ↦ Real.sinh (φ t)) =ᶠ[nhds s] fun t ↦ -t / Real.sqrt (1 - t ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [← hf' t ht, hf_deriv t ht]
    have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
    rw [← hg' s hs, hg_deriv s hs] at heq
    have hsq0 : 1 - s ^ 2 ≠ 0 := ne_of_gt (hsq_pos s hs)
    field_simp [hrt0, hsq0] at heq ⊢
    linarith
  exact ⟨hf, hg, hrt_pos, hf_deriv, hg_deriv, hg'_pos, hunit, φ, hφ, hg', hf', hφ_deriv⟩

/-! ### 2. Catenoid Witnesses (Kinds 1 through 5) -/

/-- Joint non-vacuity witness for the 1st-kind catenoid branch (`Type II+`). -/
theorem catenoidFirstKind_witness :
    let S := SurfaceOfRevolution.typeII 2 3 (Set.Ioo 0 1)
      (fun s ↦ Real.sqrt (s ^ 2 - 1)) (fun s ↦ Real.log (s + Real.sqrt (s ^ 2 - 1)))
    S.IsValid ∧ IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsCatenoidFirstKind S.ambientParam S.domain := by
  intro S
  dsimp only [S]
  simp only [SurfaceOfRevolution.isValid_typeII, SurfaceOfRevolution.sign_typeII,
    SurfaceOfRevolution.param_typeII, SurfaceOfRevolution.normal_typeII,
    SurfaceOfRevolution.ambientParam_typeII, SurfaceOfRevolution.domain_typeII]
  obtain ⟨hf, hg, hf_pos, _, hg_deriv, hf'_pos, hunit, φ, hφ, hf', hg', hφ'⟩ :=
    catenaryProfile_props
  set f : ℝ → ℝ := fun s ↦ Real.sqrt (s ^ 2 - 1)
  set g : ℝ → ℝ := fun s ↦ Real.log (s + Real.sqrt (s ^ 2 - 1))
  have hpt : ∀ y ∈ paramRect (Set.Ioo (2 : ℝ) 3) (Set.Ioo 0 1),
      IsNonDegenerateAt lorentzPPMSign (typeIIParam f g) y ∧
        IsUnitNormalAt lorentzPPMSign (typeIIParam f g) (typeIINormal f g) y ∧
        gaussCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) y ≠ 0 ∧
        meanCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) y = 0 := by
    intro y hy
    rw [mem_paramRect_iff] at hy
    set s := y 0
    have hs : s ∈ Set.Ioo (2 : ℝ) 3 := hy.1
    have hf0 : f s ≠ 0 := ne_of_gt (hf_pos s hs)
    rw [← fin2_eta y]
    have hI := typeIIPlus_firstFundForm hf hg hunit hs (y 1)
    have hnd : IsNonDegenerateAt lorentzPPMSign (typeIIParam f g) ![s, y 1] := by
      rw [isNonDegenerateAt_iff, hI, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      exact pow_ne_zero 2 hf0
    have hnu := typeIIPlus_isUnitNormalAt hf hg hunit hs (y 1)
    have hcurv := typeIIPlus_curvatures hf hg hφ hf' hg' hs hf0 (y 1)
    have hsh : Real.sinh (φ s) = 1 / Real.sqrt (s ^ 2 - 1) := by
      rw [← hg' s hs, hg_deriv s hs]
    have hsq0 : s ^ 2 - 1 ≠ 0 := by nlinarith [hs.1]
    have hrt0 : Real.sqrt (s ^ 2 - 1) ≠ 0 := hf0
    have hK0 : gaussCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, y 1] ≠ 0 := by
      rw [hcurv.2.1, hφ' s hs, hsh]
      change -(-1 / (s ^ 2 - 1) * (1 / Real.sqrt (s ^ 2 - 1))) / Real.sqrt (s ^ 2 - 1) ≠ 0
      field_simp [hsq0, hrt0]
      exact div_ne_zero one_ne_zero (mul_ne_zero hsq0 (pow_ne_zero 2 hrt0))
    have hH0 : meanCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, y 1] = 0 := by
      rw [hcurv.2.2, hφ' s hs, hsh]
      change -(-1 / (s ^ 2 - 1) + 1 / Real.sqrt (s ^ 2 - 1) / Real.sqrt (s ^ 2 - 1)) / 2 = 0
      rw [div_div, Real.mul_self_sqrt (by nlinarith [hs.1])]
      ring
    exact ⟨hnd, hnu, hK0, hH0⟩
  have hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo 2 3) (Set.Ioo 0 1)) :=
    isNonParabolicOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.1⟩
  have hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo 2 3) (Set.Ioo 0 1)) :=
    isMinimalHypersurfaceOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.2⟩
  have hunit_or : ∀ s ∈ Set.Ioo (2 : ℝ) 3,
      deriv f s ^ 2 - deriv g s ^ 2 = 1 ∨ deriv f s ^ 2 - deriv g s ^ 2 = -1 :=
    fun s hs ↦ Or.inl (hunit s hs)
  refine ⟨⟨by norm_num, isOpen_Ioo, J01_nonempty, hf, hg, hunit_or, hnp⟩, ?_, ?_⟩
  · exact typeIIPlus_minimal_implies_coordFiniteTypeIII J01_nonempty hf hg hunit hf'_pos hnp hmin
  · exact typeIIPlus_minimal_isCatenoidFirstKind_anySign (by norm_num) J01_nonempty hf hg hunit
      hnp hmin

/-- Joint non-vacuity witness for the 2nd-kind catenoid branch (`Type IB+`). -/
theorem catenoidSecondKind_witness :
    let S := SurfaceOfRevolution.typeIB (1 / 4) (3 / 4) (Set.Ioo 0 1)
      (fun s ↦ Real.sqrt (1 - s ^ 2)) Real.arcsin
    S.IsValid ∧ IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsCatenoidSecondKind S.ambientParam S.domain := by
  intro S
  dsimp only [S]
  simp only [SurfaceOfRevolution.isValid_typeIB, SurfaceOfRevolution.sign_typeIB,
    SurfaceOfRevolution.param_typeIB, SurfaceOfRevolution.normal_typeIB,
    SurfaceOfRevolution.ambientParam_typeIB, SurfaceOfRevolution.domain_typeIB]
  obtain ⟨hf, hg, hf_pos, _, hg_deriv, hg'_pos, hunit, φ, hφ, hg', hf', hφ'⟩ :=
    circleProfile_props
  set f : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s ^ 2)
  set g : ℝ → ℝ := Real.arcsin
  have hpt : ∀ y ∈ paramRect (Set.Ioo (1 / 4 : ℝ) (3 / 4)) (Set.Ioo 0 1),
      IsNonDegenerateAt lorentzPPMSign (typeIBParam f g) y ∧
        IsUnitNormalAt lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) y ∧
        gaussCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) y ≠ 0 ∧
        meanCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) y = 0 := by
    intro y hy
    rw [mem_paramRect_iff] at hy
    set s := y 0
    have hs : s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) := hy.1
    have hf0 : f s ≠ 0 := ne_of_gt (hf_pos s hs)
    rw [← fin2_eta y]
    have hI := typeIBPlus_firstFundForm hf hg hunit hs (y 1)
    have hnd : IsNonDegenerateAt lorentzPPMSign (typeIBParam f g) ![s, y 1] := by
      rw [isNonDegenerateAt_iff, hI, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      exact pow_ne_zero 2 hf0
    have hnu := typeIBPlus_isUnitNormalAt hf hg hunit hs (y 1)
    have hcurv := typeIBPlus_curvatures hf hg hφ hf' hg' hs hf0 (y 1)
    have hch : Real.cosh (φ s) = 1 / Real.sqrt (1 - s ^ 2) := by
      rw [← hg' s hs, hg_deriv s hs]
    have hsq0 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have hrt0 : Real.sqrt (1 - s ^ 2) ≠ 0 := hf0
    have hK0 : gaussCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, y 1] ≠ 0 := by
      rw [hcurv.2.1, hφ' s hs, hch]
      change -(-1 / (1 - s ^ 2)) * (1 / Real.sqrt (1 - s ^ 2)) / Real.sqrt (1 - s ^ 2) ≠ 0
      field_simp [hsq0, hrt0]
      exact div_ne_zero one_ne_zero (mul_ne_zero hsq0 (pow_ne_zero 2 hrt0))
    have hH0 : meanCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, y 1] = 0 := by
      rw [hcurv.2.2, hφ' s hs, hch]
      change (-1 / (1 - s ^ 2) + 1 / Real.sqrt (1 - s ^ 2) / Real.sqrt (1 - s ^ 2)) / 2 = 0
      rw [div_div, Real.mul_self_sqrt (by nlinarith [hs.1, hs.2])]
      ring
    exact ⟨hnd, hnu, hK0, hH0⟩
  have hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo (1 / 4) (3 / 4)) (Set.Ioo 0 1)) :=
    isNonParabolicOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.1⟩
  have hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo (1 / 4) (3 / 4)) (Set.Ioo 0 1)) :=
    isMinimalHypersurfaceOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.2⟩
  have hunit_or : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4),
      deriv g s ^ 2 - deriv f s ^ 2 = 1 ∨ deriv g s ^ 2 - deriv f s ^ 2 = -1 :=
    fun s hs ↦ Or.inl (hunit s hs)
  refine ⟨⟨by norm_num, isOpen_Ioo, J01_nonempty, hf, hg, hunit_or, hnp⟩, ?_, ?_⟩
  · exact (typeIBPlus_coordFiniteTypeIII_iff_anySign (by norm_num) isOpen_Ioo J01_nonempty hf hg
      hunit hnp).mpr (Or.inl hmin)
  · exact typeIBPlus_minimal_isCatenoidSecondKind_anySign (by norm_num) J01_nonempty hf hg hunit
      hnp hmin

/-- Joint non-vacuity witness for the 3rd-kind catenoid branch (`Type II-`). -/
theorem catenoidThirdKind_witness :
    let S := SurfaceOfRevolution.typeII (1 / 4) (3 / 4) (Set.Ioo 0 1)
      (fun s ↦ Real.sqrt (1 - s ^ 2)) Real.arcsin
    S.IsValid ∧ IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsCatenoidThirdKind S.ambientParam S.domain := by
  intro S
  dsimp only [S]
  simp only [SurfaceOfRevolution.isValid_typeII, SurfaceOfRevolution.sign_typeII,
    SurfaceOfRevolution.param_typeII, SurfaceOfRevolution.normal_typeII,
    SurfaceOfRevolution.ambientParam_typeII, SurfaceOfRevolution.domain_typeII]
  obtain ⟨hf, hg, hf_pos, _, hg_deriv, _, hunit', φ, hφ, hg', hf', hφ'⟩ := circleProfile_props
  set f : ℝ → ℝ := fun s ↦ Real.sqrt (1 - s ^ 2)
  set g : ℝ → ℝ := Real.arcsin
  have hunit : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4), deriv f s ^ 2 - deriv g s ^ 2 = -1 :=
    fun s hs ↦ by linarith [hunit' s hs]
  have hpt : ∀ y ∈ paramRect (Set.Ioo (1 / 4 : ℝ) (3 / 4)) (Set.Ioo 0 1),
      IsNonDegenerateAt lorentzPPMSign (typeIIParam f g) y ∧
        IsUnitNormalAt lorentzPPMSign (typeIIParam f g) (typeIINormal f g) y ∧
        gaussCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) y ≠ 0 ∧
        meanCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) y = 0 := by
    intro y hy
    rw [mem_paramRect_iff] at hy
    set s := y 0
    have hs : s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) := hy.1
    have hf0 : f s ≠ 0 := ne_of_gt (hf_pos s hs)
    rw [← fin2_eta y]
    have hI := typeIIMinus_firstFundForm hf hg hunit hs (y 1)
    have hnd : IsNonDegenerateAt lorentzPPMSign (typeIIParam f g) ![s, y 1] := by
      rw [isNonDegenerateAt_iff, hI, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_mul]
      exact neg_ne_zero.mpr (pow_ne_zero 2 hf0)
    have hnu := typeIIMinus_isUnitNormalAt hf hg hunit hs (y 1)
    have hcurv := typeIIMinus_curvatures hf hg hφ hg' hf' hs hf0 (y 1)
    have hch : Real.cosh (φ s) = 1 / Real.sqrt (1 - s ^ 2) := by
      rw [← hg' s hs, hg_deriv s hs]
    have hsq0 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have hrt0 : Real.sqrt (1 - s ^ 2) ≠ 0 := hf0
    have hK0 : gaussCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, y 1] ≠ 0 := by
      rw [hcurv.2.1, hφ' s hs, hch]
      change (-1 / (1 - s ^ 2)) * (1 / Real.sqrt (1 - s ^ 2)) / Real.sqrt (1 - s ^ 2) ≠ 0
      field_simp [hsq0, hrt0]
      exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero hsq0 (pow_ne_zero 2 hrt0)))
    have hH0 : meanCurv lorentzPPMSign (typeIIParam f g) (typeIINormal f g) ![s, y 1] = 0 := by
      rw [hcurv.2.2, hφ' s hs, hch]
      change (-1 / (1 - s ^ 2) + 1 / Real.sqrt (1 - s ^ 2) / Real.sqrt (1 - s ^ 2)) / 2 = 0
      rw [div_div, Real.mul_self_sqrt (by nlinarith [hs.1, hs.2])]
      ring
    exact ⟨hnd, hnu, hK0, hH0⟩
  have hnp : IsNonParabolicOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo (1 / 4) (3 / 4)) (Set.Ioo 0 1)) :=
    isNonParabolicOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.1⟩
  have hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIIParam f g) (typeIINormal f g)
      (paramRect (Set.Ioo (1 / 4) (3 / 4)) (Set.Ioo 0 1)) :=
    isMinimalHypersurfaceOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.2⟩
  have hunit_or : ∀ s ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4),
      deriv f s ^ 2 - deriv g s ^ 2 = 1 ∨ deriv f s ^ 2 - deriv g s ^ 2 = -1 :=
    fun s hs ↦ Or.inr (hunit s hs)
  refine ⟨⟨by norm_num, isOpen_Ioo, J01_nonempty, hf, hg, hunit_or, hnp⟩, ?_, ?_⟩
  · exact (typeIIMinus_coordFiniteTypeIII_iff_anySign (by norm_num) isOpen_Ioo J01_nonempty hf hg
      hunit hnp).mpr (Or.inl hmin)
  · exact typeIIMinus_minimal_isCatenoidThirdKind_anySign (by norm_num) J01_nonempty hf hg hunit
      hnp hmin

/-- Joint non-vacuity witness for the 4th-kind catenoid branch (`Type IB-`). -/
theorem catenoidFourthKind_witness :
    let S := SurfaceOfRevolution.typeIB 2 3 (Set.Ioo 0 1)
      (fun s ↦ Real.sqrt (s ^ 2 - 1)) (fun s ↦ Real.log (s + Real.sqrt (s ^ 2 - 1)))
    S.IsValid ∧ IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsCatenoidFourthKind S.ambientParam S.domain := by
  intro S
  dsimp only [S]
  simp only [SurfaceOfRevolution.isValid_typeIB, SurfaceOfRevolution.sign_typeIB,
    SurfaceOfRevolution.param_typeIB, SurfaceOfRevolution.normal_typeIB,
    SurfaceOfRevolution.ambientParam_typeIB, SurfaceOfRevolution.domain_typeIB]
  obtain ⟨hf, hg, hf_pos, _, hg_deriv, _, hunit', φ, hφ, hf', hg', hφ'⟩ := catenaryProfile_props
  set f : ℝ → ℝ := fun s ↦ Real.sqrt (s ^ 2 - 1)
  set g : ℝ → ℝ := fun s ↦ Real.log (s + Real.sqrt (s ^ 2 - 1))
  have hunit : ∀ s ∈ Set.Ioo (2 : ℝ) 3, deriv g s ^ 2 - deriv f s ^ 2 = -1 :=
    fun s hs ↦ by linarith [hunit' s hs]
  have hpt : ∀ y ∈ paramRect (Set.Ioo (2 : ℝ) 3) (Set.Ioo 0 1),
      IsNonDegenerateAt lorentzPPMSign (typeIBParam f g) y ∧
        IsUnitNormalAt lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) y ∧
        gaussCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) y ≠ 0 ∧
        meanCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) y = 0 := by
    intro y hy
    rw [mem_paramRect_iff] at hy
    set s := y 0
    have hs : s ∈ Set.Ioo (2 : ℝ) 3 := hy.1
    have hf0 : f s ≠ 0 := ne_of_gt (hf_pos s hs)
    rw [← fin2_eta y]
    have hI := typeIBMinus_firstFundForm hf hg hunit hs (y 1)
    have hnd : IsNonDegenerateAt lorentzPPMSign (typeIBParam f g) ![s, y 1] := by
      rw [isNonDegenerateAt_iff, hI, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_one_mul]
      exact neg_ne_zero.mpr (pow_ne_zero 2 hf0)
    have hnu := typeIBMinus_isUnitNormalAt hf hg hunit hs (y 1)
    have hcurv := typeIBMinus_curvatures hf hg hφ hf' hg' hs hf0 (y 1)
    have hsh : Real.sinh (φ s) = 1 / Real.sqrt (s ^ 2 - 1) := by
      rw [← hg' s hs, hg_deriv s hs]
    have hsq0 : s ^ 2 - 1 ≠ 0 := by nlinarith [hs.1]
    have hrt0 : Real.sqrt (s ^ 2 - 1) ≠ 0 := hf0
    have hK0 : gaussCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, y 1] ≠ 0 := by
      rw [hcurv.2.1, hφ' s hs, hsh]
      change (-1 / (s ^ 2 - 1)) * (1 / Real.sqrt (s ^ 2 - 1)) / Real.sqrt (s ^ 2 - 1) ≠ 0
      field_simp [hsq0, hrt0]
      exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero hsq0 (pow_ne_zero 2 hrt0)))
    have hH0 : meanCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, y 1] = 0 := by
      rw [hcurv.2.2, hφ' s hs, hsh]
      change -(-1 / (s ^ 2 - 1) + 1 / Real.sqrt (s ^ 2 - 1) / Real.sqrt (s ^ 2 - 1)) / 2 = 0
      rw [div_div, Real.mul_self_sqrt (by nlinarith [hs.1])]
      ring
    exact ⟨hnd, hnu, hK0, hH0⟩
  have hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo 2 3) (Set.Ioo 0 1)) :=
    isNonParabolicOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.1⟩
  have hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo 2 3) (Set.Ioo 0 1)) :=
    isMinimalHypersurfaceOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.2⟩
  have hunit_or : ∀ s ∈ Set.Ioo (2 : ℝ) 3,
      deriv g s ^ 2 - deriv f s ^ 2 = 1 ∨ deriv g s ^ 2 - deriv f s ^ 2 = -1 :=
    fun s hs ↦ Or.inr (hunit s hs)
  refine ⟨⟨by norm_num, isOpen_Ioo, J01_nonempty, hf, hg, hunit_or, hnp⟩, ?_, ?_⟩
  · exact (typeIBMinus_coordFiniteTypeIII_iff_anySign (by norm_num) isOpen_Ioo J01_nonempty hf hg
      hunit hnp).mpr (Or.inl hmin)
  · exact typeIBMinus_minimal_isCatenoidFourthKind_anySign (by norm_num) J01_nonempty hf hg hunit
      hnp hmin

/-- Joint non-vacuity witness for the 5th-kind catenoid branch (`Type I`). -/
theorem catenoidFifthKind_witness :
    let S := SurfaceOfRevolution.typeI (1 / 2) 2 (Set.Ioo 0 1)
      (fun s ↦ Real.sqrt (1 + s ^ 2)) Real.arsinh
    S.IsValid ∧ IsCoordFiniteTypeIII S.sign S.param S.normal S.domain ∧
      IsCatenoidFifthKind S.ambientParam S.domain := by
  intro S
  dsimp only [S]
  simp only [SurfaceOfRevolution.isValid_typeI, SurfaceOfRevolution.sign_typeI,
    SurfaceOfRevolution.param_typeI, SurfaceOfRevolution.normal_typeI,
    SurfaceOfRevolution.ambientParam_typeI, SurfaceOfRevolution.domain_typeI]
  set f : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s ^ 2)
  set g : ℝ → ℝ := Real.arsinh
  have hsq_pos : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 2, 0 < 1 + s ^ 2 := fun s _ ↦ by positivity
  have hrt_pos : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 2, 0 < Real.sqrt (1 + s ^ 2) :=
    fun s hs ↦ Real.sqrt_pos.mpr (hsq_pos s hs)
  have hf : ContDiffOn ℝ 3 f (Set.Ioo (1 / 2) 2) :=
    (contDiffOn_const.add (contDiffOn_id.pow 2)).sqrt fun s hs ↦ ne_of_gt (hsq_pos s hs)
  have hg : ContDiffOn ℝ 3 g (Set.Ioo (1 / 2) 2) := Real.contDiff_arsinh.contDiffOn
  have hf_hd : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 2,
      HasDerivAt f (s / Real.sqrt (1 + s ^ 2)) s := by
    intro s hs
    have h1 := ((hasDerivAt_const s 1).fun_add (hasDerivAt_pow 2 s)).sqrt
      (ne_of_gt (hsq_pos s hs))
    convert h1 using 1
    have hrt0 : Real.sqrt (1 + s ^ 2) ≠ 0 := ne_of_gt (hrt_pos s hs)
    field_simp [hrt0]
    ring
  have hf_deriv : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 2, deriv f s = s / Real.sqrt (1 + s ^ 2) :=
    fun s hs ↦ (hf_hd s hs).deriv
  have hg_deriv : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 2, deriv g s = 1 / Real.sqrt (1 + s ^ 2) :=
    fun s _ ↦ by simpa [one_div] using (Real.hasDerivAt_arsinh s).deriv
  have hunit : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 2, deriv f s ^ 2 + deriv g s ^ 2 = 1 := fun s hs ↦ by
    rw [hf_deriv s hs, hg_deriv s hs]
    have hsq0 : 1 + s ^ 2 ≠ 0 := ne_of_gt (hsq_pos s hs)
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt (hsq_pos s hs))]
    field_simp [hsq0]
    ring
  have hg'_ne : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 2, deriv g s ≠ 0 := fun s hs ↦ by
    rw [hg_deriv s hs]
    exact div_ne_zero one_ne_zero (ne_of_gt (hrt_pos s hs))
  obtain ⟨φ, hφ, hf', hg'⟩ := exists_angle_of_sq_add_sq_eq_one hf hg hunit hg'_ne
  have hφ_deriv : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 2, deriv φ s = -1 / (1 + s ^ 2) := by
    intro s hs
    have hφ_at : DifferentiableAt ℝ φ s :=
      (hφ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
    have hL : HasDerivAt (fun t ↦ Real.sin (φ t)) (Real.cos (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_sin (φ s)).comp s hφ_at.hasDerivAt
    have hrt0 : Real.sqrt (1 + s ^ 2) ≠ 0 := ne_of_gt (hrt_pos s hs)
    have hR : HasDerivAt (fun t ↦ 1 / Real.sqrt (1 + t ^ 2))
        (-s / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))) s := by
      have hinv := (hf_hd s hs).inv hrt0
      convert hinv using 1
      · ext t; simp [f]
      · have hsq0 : 1 + s ^ 2 ≠ 0 := ne_of_gt (hsq_pos s hs)
        rw [Real.sq_sqrt (le_of_lt (hsq_pos s hs))]
        field_simp [hrt0, hsq0]
    have hev : (fun t ↦ Real.sin (φ t)) =ᶠ[nhds s] fun t ↦ 1 / Real.sqrt (1 + t ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [← hg' t ht, hg_deriv t ht]
    have heq := (hL.congr_of_eventuallyEq hev.symm).unique hR
    rw [← hf' s hs, hf_deriv s hs] at heq
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have hsq0 : 1 + s ^ 2 ≠ 0 := ne_of_gt (hsq_pos s hs)
    field_simp [hrt0, hs0, hsq0] at heq ⊢
    linarith
  have hpt : ∀ y ∈ paramRect (Set.Ioo (1 / 2 : ℝ) 2) (Set.Ioo 0 1),
      IsNonDegenerateAt lorentzPPMSign (typeIParam f g) y ∧
        IsUnitNormalAt lorentzPPMSign (typeIParam f g) (typeINormal f g) y ∧
        gaussCurv lorentzPPMSign (typeIParam f g) (typeINormal f g) y ≠ 0 ∧
        meanCurv lorentzPPMSign (typeIParam f g) (typeINormal f g) y = 0 := by
    intro y hy
    rw [mem_paramRect_iff] at hy
    set s := y 0
    have hs : s ∈ Set.Ioo (1 / 2 : ℝ) 2 := hy.1
    have hf0 : f s ≠ 0 := ne_of_gt (hrt_pos s hs)
    rw [← fin2_eta y]
    have hI := typeIParam_firstFundForm hf hg hunit hs (y 1)
    have hnd : IsNonDegenerateAt lorentzPPMSign (typeIParam f g) ![s, y 1] := by
      rw [isNonDegenerateAt_iff, hI, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      exact neg_ne_zero.mpr (pow_ne_zero 2 hf0)
    have hnu := typeIParam_isUnitNormalAt hf hg hunit hs (y 1)
    have hcurv := typeIParam_curvatures hf hg hφ hf' hg' hs hf0 (y 1)
    have hsin : Real.sin (φ s) = 1 / Real.sqrt (1 + s ^ 2) := by
      rw [← hg' s hs, hg_deriv s hs]
    have hsq0 : 1 + s ^ 2 ≠ 0 := ne_of_gt (hsq_pos s hs)
    have hrt0 : Real.sqrt (1 + s ^ 2) ≠ 0 := hf0
    have hK0 : gaussCurv lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, y 1] ≠ 0 := by
      rw [hcurv.2.1, hφ_deriv s hs, hsin]
      change (-1 / (1 + s ^ 2)) * (1 / Real.sqrt (1 + s ^ 2)) / Real.sqrt (1 + s ^ 2) ≠ 0
      field_simp [hsq0, hrt0]
      exact neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero hsq0 (pow_ne_zero 2 hrt0)))
    have hH0 : meanCurv lorentzPPMSign (typeIParam f g) (typeINormal f g) ![s, y 1] = 0 := by
      rw [hcurv.2.2, hφ_deriv s hs, hsin]
      change -(-1 / (1 + s ^ 2) + 1 / Real.sqrt (1 + s ^ 2) / Real.sqrt (1 + s ^ 2)) / 2 = 0
      rw [div_div, Real.mul_self_sqrt (le_of_lt (hsq_pos s hs))]
      ring
    exact ⟨hnd, hnu, hK0, hH0⟩
  have hnp : IsNonParabolicOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo (1 / 2) 2) (Set.Ioo 0 1)) :=
    isNonParabolicOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.1⟩
  have hmin : IsMinimalHypersurfaceOn lorentzPPMSign (typeIParam f g) (typeINormal f g)
      (paramRect (Set.Ioo (1 / 2) 2) (Set.Ioo 0 1)) :=
    isMinimalHypersurfaceOn_iff.mpr fun y hy ↦ ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.2⟩
  refine ⟨⟨by norm_num, isOpen_Ioo, J01_nonempty, hf, hg, hunit, hnp⟩, ?_, ?_⟩
  · exact typeI_minimal_implies_coordFiniteTypeIII J01_nonempty hf hg hunit hnp hmin
  · exact typeI_minimal_isCatenoidFifthKind (by norm_num) J01_nonempty hf hg hunit hnp hmin

end Papers.arxiv_2208_12578
