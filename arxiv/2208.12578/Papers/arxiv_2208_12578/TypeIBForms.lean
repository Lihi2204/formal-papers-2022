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

public import Papers.arxiv_2208_12578.TypeIBSymm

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
# Type IB Surfaces of Revolution: Fundamental Forms and `Δ^{III} x`

First, second, and third fundamental forms, Gaussian and mean curvatures, non-parabolicity
conditions, and explicit coordinate Laplacians `Δ^{III} x` on both the spacelike (`IB+`:
`g'^2 - f'^2 = +1`) and timelike (`IB-`: `g'^2 - f'^2 = -1`) branches of `typeIBParam` under
`lorentzPPMSign` in `arXiv:2208.12578v1` (Section 2, line 141).

## Main declarations

- `typeIBPlus_firstFundForm`, `typeIBPlus_isUnitNormalAt`, `typeIBPlus_nonparabolic_ne_zero`,
  `typeIBPlus_curvatures`, `typeIBPlus_angle_ne_zero`, `typeIBPlus_thirdFundForm`,
  `typeIBPlusR`, `typeIBPlusR_def`, `typeIBPlusR_hasDerivAt`, `typeIBPlus_thirdFundLaplacianVec`
- `typeIBMinus_firstFundForm`, `typeIBMinus_isUnitNormalAt`, `typeIBMinus_nonparabolic_ne_zero`,
  `typeIBMinus_curvatures`, `typeIBMinus_angle_ne_zero`, `typeIBMinus_thirdFundForm`,
  `typeIBMinusR`, `typeIBMinusR_def`, `typeIBMinusR_hasDerivAt`,
  `typeIBMinus_thirdFundLaplacianVec`

## Source correspondence

- `main.tex` (`arXiv:2208.12578v1`, Section 2, line 141):
  companion spacelike-axis surface of revolution `typeIBParam`, covering both spacelike
  (`g'^2 - f'^2 = +1`) and timelike (`g'^2 - f'^2 = -1`) profile branches.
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

private lemma deriv_sinh_of_hypAngle {a b s : ℝ} {u φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hu' : ∀ t ∈ Set.Ioo a b, deriv u t = Real.sinh (φ t)) (hs : s ∈ Set.Ioo a b) :
    deriv (deriv u) s = Real.cosh (φ s) * deriv φ s := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hev : deriv u =ᶠ[nhds s] fun t ↦ Real.sinh (φ t) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hu'
  exact (((Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt).congr_of_eventuallyEq hev).deriv

private lemma deriv_cosh_of_hypAngle {a b s : ℝ} {u φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hu' : ∀ t ∈ Set.Ioo a b, deriv u t = Real.cosh (φ t)) (hs : s ∈ Set.Ioo a b) :
    deriv (deriv u) s = Real.sinh (φ s) * deriv φ s := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hev : deriv u =ᶠ[nhds s] fun t ↦ Real.cosh (φ t) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hu'
  exact (((Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt).congr_of_eventuallyEq hev).deriv

private lemma diag2_sep_laplacian {N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {a₀ b₀ u u' k k' : ℝ → ℝ} {s θ a₀' b₀' u'' c : ℝ}
    (ha_d : HasDerivAt a₀ a₀' s) (hb_d : HasDerivAt b₀ b₀' s)
    (ha0 : a₀ s ≠ 0) (hb0 : b₀ s ≠ 0)
    (hIII_ev : thirdFundForm lorentzPPMSign N =ᶠ[nhds ![s, θ]]
      fun y ↦ Matrix.diagonal ![a₀ (y 0), b₀ (y 0)])
    (hu_ev : ∀ᶠ t in nhds s, HasDerivAt u (u' t) t)
    (hu' : HasDerivAt u' u'' s)
    (hk : ∀ v, HasDerivAt k (k' v) v) (hk' : HasDerivAt k' (c * k θ) θ) :
    thirdFundLaplacian lorentzPPMSign N (fun y ↦ u (y 0) * k (y 1)) ![s, θ] =
      (-(1 / a₀ s) * u'' - (1 / b₀ s) * (c * u s) +
        (a₀' * b₀ s - a₀ s * b₀') / (2 * a₀ s ^ 2 * b₀ s) * u' s) * k θ := by
  let p : (Fin 2 → ℝ) → ℝ := fun y ↦ u (y 0) * k (y 1)
  have hp0_ev : (fun t ↦ coordPartialScalar 0 p ![t, θ]) =ᶠ[nhds s]
      fun t ↦ u' t * k θ := by
    filter_upwards [hu_ev] with t ht
    exact HasDerivAt.coordPartialScalar_eq <| by
      simpa [p, fin2_update_zero] using ht.mul_const (k θ)
  have hp0_at : coordPartialScalar 0 p ![s, θ] = u' s * k θ := hp0_ev.self_of_nhds
  have hp0_d : HasDerivAt (fun t ↦ coordPartialScalar 0 p ![t, θ]) (u'' * k θ) s :=
    (hu'.mul_const (k θ)).congr_of_eventuallyEq hp0_ev
  have hp00 : coordPartialScalar 0 (coordPartialScalar 0 p) ![s, θ] = u'' * k θ := by
    simpa [coordPartialScalar_def, fin2_update_zero] using hp0_d.deriv
  have hp1_eq : ∀ v, coordPartialScalar 1 p ![s, v] = u s * k' v := fun v ↦
    HasDerivAt.coordPartialScalar_eq <| by
      simpa [p, fin2_update_one] using (hk v).const_mul (u s)
  have hp1_d : HasDerivAt (fun v ↦ coordPartialScalar 1 p ![s, v]) (u s * (c * k θ)) θ := by
    have hfun : (fun v ↦ coordPartialScalar 1 p ![s, v]) = fun v ↦ u s * k' v := funext hp1_eq
    rw [hfun]; exact hk'.const_mul (u s)
  have hp11 : coordPartialScalar 1 (coordPartialScalar 1 p) ![s, θ] = u s * (c * k θ) := by
    simpa [coordPartialScalar_def, fin2_update_one] using hp1_d.deriv
  change thirdFundLaplacian lorentzPPMSign N p ![s, θ] = _
  rw [thirdFundLaplacian_def,
    coordBeltramiLaplacian_diag2 ha_d.differentiableAt hb_d.differentiableAt ha0 hb0 hIII_ev
      hp0_d.differentiableAt hp1_d.differentiableAt,
    ha_d.deriv, hb_d.deriv, hp0_at, hp00, hp11]
  ring

/-! ### 1. Spacelike Branch `IB+`: `g'^2 - f'^2 = +1`, `f' = sinh φ`, `g' = cosh φ` -/

/-- First fundamental form on the `IB+` branch (`g'^2 - f'^2 = 1`): `I = diag(1, f^2)`. -/
theorem typeIBPlus_firstFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    firstFundForm lorentzPPMSign (typeIBParam f g) ![s, θ] =
      Matrix.diagonal ![1, f s ^ 2] := by
  rw [typeIBParam_firstFundForm hf hg hs θ, hunit s hs]

/-- `typeIBNormal f g` is a unit timelike normal (`⟨n, n⟩ = -1`) on the `IB+` branch. -/
theorem typeIBPlus_isUnitNormalAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    IsUnitNormalAt lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] := by
  have hsq : (deriv f s ^ 2 - deriv g s ^ 2) ^ 2 = 1 := by
    rw [show deriv f s ^ 2 - deriv g s ^ 2 = -(deriv g s ^ 2 - deriv f s ^ 2) by ring,
      hunit s hs]; norm_num
  exact typeIBParam_isUnitNormalAt hf hg hsq hs θ

/-- Non-parabolicity on the `IB+` branch forces `f ≠ 0` and `g' ≠ 0` on `(a, b)`. -/
theorem typeIBPlus_nonparabolic_ne_zero {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = 1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv g s ≠ 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  intro s hs
  obtain ⟨hnd, _, _⟩ :=
    (isNonParabolicOn_iff.mp hnp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
  have hdetI : (firstFundForm lorentzPPMSign (typeIBParam f g) ![s, θ₀]).det = f s ^ 2 := by
    rw [typeIBPlus_firstFundForm hf hg hunit hs θ₀, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hf0 : f s ≠ 0 := fun h0 ↦ by
    apply isNonDegenerateAt_iff.mp hnd; rw [hdetI, h0]; ring
  have hg'0 : deriv g s ≠ 0 := fun h0 ↦ by
    have h1 := hunit s hs; rw [h0] at h1; nlinarith [sq_nonneg (deriv f s)]
  exact ⟨hf0, hg'0⟩

/-- Explicit `II`, `K`, and `H` on the `IB+` branch in terms of `φ`
(`f' = sinh φ, g' = cosh φ`). -/
theorem typeIBPlus_curvatures {a b : ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hf0 : f s ≠ 0) (θ : ℝ) :
    secondFundForm lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      Matrix.diagonal ![-deriv φ s, -f s * Real.cosh (φ s)] ∧
    gaussCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      -deriv φ s * Real.cosh (φ s) / f s ∧
    meanCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      (deriv φ s + Real.cosh (φ s) / f s) / 2 := by
  have hunit : ∀ t ∈ Set.Ioo a b, deriv g t ^ 2 - deriv f t ^ 2 = 1 := fun t ht ↦ by
    rw [hf' t ht, hg' t ht]; exact Real.cosh_sq_sub_sinh_sq (φ t)
  have hf'' := deriv_sinh_of_hypAngle hφ hf' hs
  have hg'' := deriv_cosh_of_hypAngle hφ hg' hs
  have hI := typeIBPlus_firstFundForm hf hg hunit hs θ
  have hII : secondFundForm lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      Matrix.diagonal ![-deriv φ s, -f s * Real.cosh (φ s)] := by
    rw [typeIBParam_secondFundForm hf hg hs θ, hf' s hs, hg' s hs, hf'', hg'']
    congr 1; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc -(Real.cosh (φ s) * deriv φ s) * Real.cosh (φ s) +
            Real.sinh (φ s) * deriv φ s * Real.sinh (φ s)
          = -(Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) * deriv φ s := by ring
        _ = -deriv φ s := by rw [Real.cosh_sq_sub_sinh_sq]; ring
    · rfl
  have hnn : signedInner lorentzPPMSign (typeIBNormal f g ![s, θ])
      (typeIBNormal f g ![s, θ]) = -1 := by
    rw [typeIBNormal_signedInner_self, hf' s hs, hg' s hs]
    linarith [Real.cosh_sq_sub_sinh_sq (φ s)]
  have hdetI : (firstFundForm lorentzPPMSign (typeIBParam f g) ![s, θ]).det = f s ^ 2 := by
    rw [hI, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hdetI0 : (firstFundForm lorentzPPMSign (typeIBParam f g) ![s, θ]).det ≠ 0 := by
    rw [hdetI]; exact pow_ne_zero 2 hf0
  have hK : gaussCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      -deriv φ s * Real.cosh (φ s) / f s := by
    rw [gaussCurv_def, hnn, hII, hdetI, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hf0]
  have hS : shapeOp lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      Matrix.diagonal ![-deriv φ s, -Real.cosh (φ s) / f s] := by
    refine shapeOp_eq_of_mul hdetI0 ?_
    rw [hI, hII, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    field_simp [hf0]
  have hH : meanCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      (deriv φ s + Real.cosh (φ s) / f s) / 2 := by
    rw [meanCurv_def, hnn, hS, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    ring
  exact ⟨hII, hK, hH⟩

/-- Non-parabolicity on the `IB+` branch forces `f ≠ 0`, `g' ≠ 0`, and `φ' ≠ 0` on `(a, b)`. -/
theorem typeIBPlus_angle_ne_zero {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv g s ≠ 0 ∧ deriv φ s ≠ 0 := by
  have hunit : ∀ t ∈ Set.Ioo a b, deriv g t ^ 2 - deriv f t ^ 2 = 1 := fun t ht ↦ by
    rw [hf' t ht, hg' t ht]; exact Real.cosh_sq_sub_sinh_sq (φ t)
  obtain ⟨θ₀, hθ₀⟩ := hJne
  intro s hs
  obtain ⟨hf0, hg'0⟩ := typeIBPlus_nonparabolic_ne_zero ⟨θ₀, hθ₀⟩ hf hg hunit hnp s hs
  have hK0 := ((isNonParabolicOn_iff.mp hnp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
  have hKeq := (typeIBPlus_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.1
  have hφ'0 : deriv φ s ≠ 0 := fun h0 ↦ by apply hK0; rw [hKeq, h0]; simp
  exact ⟨hf0, hg'0, hφ'0⟩

/-- Third fundamental form on the `IB+` branch: `III = diag(φ'^2, cosh^2 φ)`. -/
theorem typeIBPlus_thirdFundForm {a b : ℝ} {f g φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    thirdFundForm lorentzPPMSign (typeIBNormal f g) ![s, θ] =
      Matrix.diagonal ![deriv φ s ^ 2, Real.cosh (φ s) ^ 2] := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hn0 : coordPartial 0 (typeIBNormal f g) ![s, θ] =
      ![Real.sinh (φ s) * deriv φ s * Real.sinh θ, Real.cosh (φ s) * deriv φ s,
        Real.sinh (φ s) * deriv φ s * Real.cosh θ] := by
    have hev : (fun t ↦ typeIBNormal f g (Function.update ![s, θ] 0 t)) =ᶠ[nhds s]
        fun t ↦ ![Real.cosh (φ t) * Real.sinh θ, Real.sinh (φ t),
          Real.cosh (φ t) * Real.cosh θ] := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [fin2_update_zero, typeIBNormal_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hf' t ht, hg' t ht]
    refine HasDerivAt.coordPartial_eq ((hasDerivAt_pi.mpr fun a ↦ ?_).congr_of_eventuallyEq hev)
    match a with
    | 0 =>
      simpa using ((Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt).mul_const (Real.sinh θ)
    | 1 =>
      have hs_d : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
      simpa using hs_d
    | 2 =>
      simpa using ((Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt).mul_const (Real.cosh θ)
  have hn1 : coordPartial 1 (typeIBNormal f g) ![s, θ] =
      ![Real.cosh (φ s) * Real.cosh θ, 0, Real.cosh (φ s) * Real.sinh θ] := by
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    match a with
    | 0 =>
      simpa [fin2_update_one, typeIBNormal_zero, hg' s hs] using
        (Real.hasDerivAt_sinh θ).const_mul (Real.cosh (φ s))
    | 1 => simpa [fin2_update_one, typeIBNormal_one] using hasDerivAt_const θ (deriv f s)
    | 2 =>
      simpa [fin2_update_one, typeIBNormal_two, hg' s hs] using
        (Real.hasDerivAt_cosh θ).const_mul (Real.cosh (φ s))
  ext i j
  rw [thirdFundForm_apply, signedInner_lorentzPPMSign]
  fin_cases i <;> fin_cases j <;>
    simp only [hn0, hn1, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · calc Real.sinh (φ s) * deriv φ s * Real.sinh θ *
            (Real.sinh (φ s) * deriv φ s * Real.sinh θ) +
          Real.cosh (φ s) * deriv φ s * (Real.cosh (φ s) * deriv φ s) -
          Real.sinh (φ s) * deriv φ s * Real.cosh θ *
            (Real.sinh (φ s) * deriv φ s * Real.cosh θ)
        = (Real.cosh (φ s) ^ 2 -
            Real.sinh (φ s) ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2)) * deriv φ s ^ 2 := by ring
      _ = deriv φ s ^ 2 := by
          rw [Real.cosh_sq_sub_sinh_sq θ, mul_one, Real.cosh_sq_sub_sinh_sq, one_mul]
  · ring
  · ring
  · calc Real.cosh (φ s) * Real.cosh θ * (Real.cosh (φ s) * Real.cosh θ) + 0 * 0 -
          Real.cosh (φ s) * Real.sinh θ * (Real.cosh (φ s) * Real.sinh θ)
        = Real.cosh (φ s) ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
      _ = Real.cosh (φ s) ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]

/-- Auxiliary curvature ratio `r(s) = 1 / φ'(s) + f(s) / cosh(φ(s))` on the `IB+` branch. -/
noncomputable def typeIBPlusR (f φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / deriv φ s + f s / Real.cosh (φ s)

theorem typeIBPlusR_def (f φ : ℝ → ℝ) (s : ℝ) :
    typeIBPlusR f φ s = 1 / deriv φ s + f s / Real.cosh (φ s) := by rfl

/-- Derivative formula for `typeIBPlusR f φ` when `f' = sinh φ` and `φ' ≠ 0`. -/
theorem typeIBPlusR_hasDerivAt {a b : ℝ} {f φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) :
    HasDerivAt (typeIBPlusR f φ)
      (-deriv (deriv φ) s / deriv φ s ^ 2 + Real.sinh (φ s) / Real.cosh (φ s) -
        f s * deriv φ s * Real.sinh (φ s) / Real.cosh (φ s) ^ 2) s := by
  have hf_at : HasDerivAt f (Real.sinh (φ s)) s := by
    rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
  have hd1 : HasDerivAt (fun t ↦ 1 / deriv φ t) (-deriv (deriv φ) s / deriv φ s ^ 2) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).div hφ1_at.hasDerivAt hφ'0
    convert h using 1; ring
  have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hcosh_d : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
    (Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt
  have hd2 : HasDerivAt (fun t ↦ f t / Real.cosh (φ t))
      ((Real.sinh (φ s) * Real.cosh (φ s) - f s * (Real.sinh (φ s) * deriv φ s)) /
        Real.cosh (φ s) ^ 2) s :=
    hf_at.div hcosh_d hcosh0
  have heq : typeIBPlusR f φ = fun t ↦ 1 / deriv φ t + f t / Real.cosh (φ t) :=
    funext (typeIBPlusR_def f φ)
  rw [heq]
  convert hd1.add hd2 using 1
  field_simp [hφ'0, hcosh0]
  ring

private lemma typeIBPlus_thirdFundForm_ev {a b s : ℝ} {f g φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = Real.sinh (φ t))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = Real.cosh (φ t))
    (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    thirdFundForm lorentzPPMSign (typeIBNormal f g) =ᶠ[nhds ![s, θ]]
      fun y ↦ Matrix.diagonal ![deriv φ (y 0) ^ 2, Real.cosh (φ (y 0)) ^ 2] := by
  filter_upwards [(isOpen_Ioo.preimage (continuous_apply 0)).mem_nhds hs] with y hy
  rw [← fin2_eta y]
  exact typeIBPlus_thirdFundForm hφ hf' hg' hy (y 1)

private lemma typeIBPlus_lap_mul_hyp {a b s : ℝ} {f g φ k k' : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = Real.sinh (φ t))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = Real.cosh (φ t))
    (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (θ : ℝ)
    (hk : ∀ u, HasDerivAt k (k' u) u) (hk' : HasDerivAt k' (k θ) θ) :
    thirdFundLaplacian lorentzPPMSign (typeIBNormal f g)
        (fun y ↦ f (y 0) * k (y 1)) ![s, θ] =
      -(typeIBPlusR f φ s * Real.cosh (φ s) +
        deriv (typeIBPlusR f φ) s * Real.sinh (φ s) / deriv φ s) * k θ := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
  have ha_d : HasDerivAt (fun t ↦ deriv φ t ^ 2) (2 * deriv φ s * deriv (deriv φ) s) s := by
    convert hφ1_at.hasDerivAt.fun_pow 2 using 1; ring
  have hb_d : HasDerivAt (fun t ↦ Real.cosh (φ t) ^ 2)
      (2 * Real.cosh (φ s) * Real.sinh (φ s) * deriv φ s) s := by
    have hc : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt
    convert hc.fun_pow 2 using 1; ring
  have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hu_ev : ∀ᶠ t in nhds s, HasDerivAt f (Real.sinh (φ t)) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [← hf' t ht]; exact (contDiffOn_diffAt hf (by norm_num) ht).hasDerivAt
  have hu' : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
    (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
  have hlap := diag2_sep_laplacian ha_d hb_d (pow_ne_zero 2 hφ'0) (pow_ne_zero 2 hcosh0)
    (typeIBPlus_thirdFundForm_ev hφ hf' hg' hs θ) hu_ev hu' hk
    (by simpa using hk' : HasDerivAt k' (1 * k θ) θ)
  have hr' := (typeIBPlusR_hasDerivAt hf hφ hf' hs hφ'0).deriv
  rw [hlap, hr', typeIBPlusR_def]
  have hS2 : Real.sinh (φ s) ^ 2 = Real.cosh (φ s) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (φ s)]
  field_simp [hφ'0, hcosh0]
  ring_nf
  rw [hS2]; ring

/-- Explicit components of `Δ^{III} x` on the `IB+` branch. -/
theorem typeIBPlus_thirdFundLaplacianVec {a b : ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.sinh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.cosh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (θ : ℝ) :
    let r := typeIBPlusR f φ
    thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g) ![s, θ] 0 =
      -(r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s) * Real.sinh θ ∧
    thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g) ![s, θ] 1 =
      -(r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s) ∧
    thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g) ![s, θ] 2 =
      -(r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s) * Real.cosh θ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [thirdFundLaplacianVec_apply, typeIBParam_zero] using
      typeIBPlus_lap_mul_hyp hf hφ hf' hg' hs hφ'0 θ
        Real.hasDerivAt_sinh (Real.hasDerivAt_cosh θ)
  · have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
    have ha_d : HasDerivAt (fun t ↦ deriv φ t ^ 2) (2 * deriv φ s * deriv (deriv φ) s) s := by
      convert hφ1_at.hasDerivAt.fun_pow 2 using 1; ring
    have hb_d : HasDerivAt (fun t ↦ Real.cosh (φ t) ^ 2)
        (2 * Real.cosh (φ s) * Real.sinh (φ s) * deriv φ s) s := by
      have hc : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt
      convert hc.fun_pow 2 using 1; ring
    have hcosh0 : Real.cosh (φ s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have hu_ev : ∀ᶠ t in nhds s, HasDerivAt g (Real.cosh (φ t)) t := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [← hg' t ht]; exact (contDiffOn_diffAt hg (by norm_num) ht).hasDerivAt
    have hu' : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt
    have hlap := diag2_sep_laplacian ha_d hb_d (pow_ne_zero 2 hφ'0) (pow_ne_zero 2 hcosh0)
      (typeIBPlus_thirdFundForm_ev hφ hf' hg' hs θ) hu_ev hu'
      (fun v ↦ hasDerivAt_const v (1 : ℝ))
      (by simpa using hasDerivAt_const θ (0 : ℝ) :
        HasDerivAt (fun _ ↦ (0 : ℝ)) (0 * (1 : ℝ)) θ)
    have hfun : (fun y ↦ typeIBParam f g y 1) = fun y ↦ g (y 0) * (1 : ℝ) := by
      ext y; simp [typeIBParam_one]
    have hr' := (typeIBPlusR_hasDerivAt hf hφ hf' hs hφ'0).deriv
    rw [thirdFundLaplacianVec_apply, hfun, hlap, hr', typeIBPlusR_def]
    field_simp [hφ'0, hcosh0]
    ring
  · simpa [thirdFundLaplacianVec_apply, typeIBParam_two] using
      typeIBPlus_lap_mul_hyp hf hφ hf' hg' hs hφ'0 θ
        Real.hasDerivAt_cosh (Real.hasDerivAt_sinh θ)

/-! ### 2. Timelike Branch `IB-`: `g'^2 - f'^2 = -1`, `f' = cosh φ`, `g' = sinh φ` -/

/-- First fundamental form on the `IB-` branch (`g'^2 - f'^2 = -1`): `I = diag(-1, f^2)`. -/
theorem typeIBMinus_firstFundForm {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    firstFundForm lorentzPPMSign (typeIBParam f g) ![s, θ] =
      Matrix.diagonal ![-1, f s ^ 2] := by
  rw [typeIBParam_firstFundForm hf hg hs θ, hunit s hs]

/-- `typeIBNormal f g` is a unit spacelike normal (`⟨n, n⟩ = +1`) on the `IB-` branch. -/
theorem typeIBMinus_isUnitNormalAt {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    IsUnitNormalAt lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] := by
  have hsq : (deriv f s ^ 2 - deriv g s ^ 2) ^ 2 = 1 := by
    rw [show deriv f s ^ 2 - deriv g s ^ 2 = -(deriv g s ^ 2 - deriv f s ^ 2) by ring,
      hunit s hs]; norm_num
  exact typeIBParam_isUnitNormalAt hf hg hsq hs θ

/-- Non-parabolicity on the `IB-` branch forces `f ≠ 0`, `f' ≠ 0`, and `g' ≠ 0` on `(a, b)`. -/
theorem typeIBMinus_nonparabolic_ne_zero {a b : ℝ} {J : Set ℝ} {f g : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hunit : ∀ s ∈ Set.Ioo a b, deriv g s ^ 2 - deriv f s ^ 2 = -1)
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv f s ≠ 0 ∧ deriv g s ≠ 0 := by
  obtain ⟨θ₀, hθ₀⟩ := hJne
  intro s hs
  obtain ⟨hnd, _, hK⟩ :=
    (isNonParabolicOn_iff.mp hnp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)
  have hdetI : (firstFundForm lorentzPPMSign (typeIBParam f g) ![s, θ₀]).det = -f s ^ 2 := by
    rw [typeIBMinus_firstFundForm hf hg hunit hs θ₀, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hf0 : f s ≠ 0 := fun h0 ↦ by
    apply isNonDegenerateAt_iff.mp hnd; rw [hdetI, h0]; ring
  have hf'0 : deriv f s ≠ 0 := fun h0 ↦ by
    have h1 := hunit s hs; rw [h0] at h1; nlinarith [sq_nonneg (deriv g s)]
  have hg'0 : deriv g s ≠ 0 := fun h0 ↦ by
    apply hK
    rw [gaussCurv_def, typeIBParam_secondFundForm hf hg hs θ₀, Matrix.det_diagonal,
      Fin.prod_univ_two]
    simp [h0]
  exact ⟨hf0, hf'0, hg'0⟩

/-- Explicit `II`, `K`, and `H` on the `IB-` branch in terms of `φ`
(`f' = cosh φ, g' = sinh φ`). -/
theorem typeIBMinus_curvatures {a b : ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hf0 : f s ≠ 0) (θ : ℝ) :
    secondFundForm lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      Matrix.diagonal ![deriv φ s, -f s * Real.sinh (φ s)] ∧
    gaussCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      deriv φ s * Real.sinh (φ s) / f s ∧
    meanCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      -(deriv φ s + Real.sinh (φ s) / f s) / 2 := by
  have hunit : ∀ t ∈ Set.Ioo a b, deriv g t ^ 2 - deriv f t ^ 2 = -1 := fun t ht ↦ by
    rw [hf' t ht, hg' t ht]; linarith [Real.cosh_sq_sub_sinh_sq (φ t)]
  have hf'' := deriv_cosh_of_hypAngle hφ hf' hs
  have hg'' := deriv_sinh_of_hypAngle hφ hg' hs
  have hI := typeIBMinus_firstFundForm hf hg hunit hs θ
  have hII : secondFundForm lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      Matrix.diagonal ![deriv φ s, -f s * Real.sinh (φ s)] := by
    rw [typeIBParam_secondFundForm hf hg hs θ, hf' s hs, hg' s hs, hf'', hg'']
    congr 1; ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc -(Real.sinh (φ s) * deriv φ s) * Real.sinh (φ s) +
            Real.cosh (φ s) * deriv φ s * Real.cosh (φ s)
          = (Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) * deriv φ s := by ring
        _ = deriv φ s := by rw [Real.cosh_sq_sub_sinh_sq, one_mul]
    · rfl
  have hnn : signedInner lorentzPPMSign (typeIBNormal f g ![s, θ])
      (typeIBNormal f g ![s, θ]) = 1 := by
    rw [typeIBNormal_signedInner_self, hf' s hs, hg' s hs]
    exact Real.cosh_sq_sub_sinh_sq (φ s)
  have hdetI : (firstFundForm lorentzPPMSign (typeIBParam f g) ![s, θ]).det = -f s ^ 2 := by
    rw [hI, Matrix.det_diagonal, Fin.prod_univ_two]; simp
  have hdetI0 : (firstFundForm lorentzPPMSign (typeIBParam f g) ![s, θ]).det ≠ 0 := by
    rw [hdetI]; exact neg_ne_zero.mpr (pow_ne_zero 2 hf0)
  have hK : gaussCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      deriv φ s * Real.sinh (φ s) / f s := by
    rw [gaussCurv_def, hnn, hII, hdetI, Matrix.det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    field_simp [hf0]
  have hS : shapeOp lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      Matrix.diagonal ![-deriv φ s, -Real.sinh (φ s) / f s] := by
    refine shapeOp_eq_of_mul hdetI0 ?_
    rw [hI, hII, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    field_simp [hf0]
  have hH : meanCurv lorentzPPMSign (typeIBParam f g) (typeIBNormal f g) ![s, θ] =
      -(deriv φ s + Real.sinh (φ s) / f s) / 2 := by
    rw [meanCurv_def, hnn, hS, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, one_mul]
    ring
  exact ⟨hII, hK, hH⟩

/-- Non-parabolicity on the `IB-` branch forces `f, f', g', sinh φ, φ'` all nowhere vanishing. -/
theorem typeIBMinus_angle_ne_zero {a b : ℝ} {J : Set ℝ} {f g φ : ℝ → ℝ}
    (hJne : J.Nonempty) (hf : ContDiffOn ℝ 3 f (Set.Ioo a b))
    (hg : ContDiffOn ℝ 3 g (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    (hnp : IsNonParabolicOn lorentzPPMSign (typeIBParam f g) (typeIBNormal f g)
      (paramRect (Set.Ioo a b) J)) :
    ∀ s ∈ Set.Ioo a b, f s ≠ 0 ∧ deriv f s ≠ 0 ∧ deriv g s ≠ 0 ∧
      Real.sinh (φ s) ≠ 0 ∧ deriv φ s ≠ 0 := by
  have hunit : ∀ t ∈ Set.Ioo a b, deriv g t ^ 2 - deriv f t ^ 2 = -1 := fun t ht ↦ by
    rw [hf' t ht, hg' t ht]; linarith [Real.cosh_sq_sub_sinh_sq (φ t)]
  obtain ⟨θ₀, hθ₀⟩ := hJne
  intro s hs
  obtain ⟨hf0, hf'0, hg'0⟩ := typeIBMinus_nonparabolic_ne_zero ⟨θ₀, hθ₀⟩ hf hg hunit hnp s hs
  have hsinh0 : Real.sinh (φ s) ≠ 0 := by rwa [← hg' s hs]
  have hK0 := ((isNonParabolicOn_iff.mp hnp) ![s, θ₀] (mem_paramRect_iff.mpr ⟨hs, hθ₀⟩)).2.2
  have hKeq := (typeIBMinus_curvatures hf hg hφ hf' hg' hs hf0 θ₀).2.1
  have hφ'0 : deriv φ s ≠ 0 := fun h0 ↦ by apply hK0; rw [hKeq, h0]; simp
  exact ⟨hf0, hf'0, hg'0, hsinh0, hφ'0⟩

/-- Third fundamental form on the `IB-` branch: `III = diag(-φ'^2, sinh^2 φ)`. -/
theorem typeIBMinus_thirdFundForm {a b : ℝ} {f g φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    thirdFundForm lorentzPPMSign (typeIBNormal f g) ![s, θ] =
      Matrix.diagonal ![-deriv φ s ^ 2, Real.sinh (φ s) ^ 2] := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hn0 : coordPartial 0 (typeIBNormal f g) ![s, θ] =
      ![Real.cosh (φ s) * deriv φ s * Real.sinh θ, Real.sinh (φ s) * deriv φ s,
        Real.cosh (φ s) * deriv φ s * Real.cosh θ] := by
    have hev : (fun t ↦ typeIBNormal f g (Function.update ![s, θ] 0 t)) =ᶠ[nhds s]
        fun t ↦ ![Real.sinh (φ t) * Real.sinh θ, Real.cosh (φ t),
          Real.sinh (φ t) * Real.cosh θ] := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [fin2_update_zero, typeIBNormal_def]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hf' t ht, hg' t ht]
    refine HasDerivAt.coordPartial_eq ((hasDerivAt_pi.mpr fun a ↦ ?_).congr_of_eventuallyEq hev)
    match a with
    | 0 =>
      simpa using ((Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt).mul_const (Real.sinh θ)
    | 1 =>
      have hc_d : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt
      simpa using hc_d
    | 2 =>
      simpa using ((Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt).mul_const (Real.cosh θ)
  have hn1 : coordPartial 1 (typeIBNormal f g) ![s, θ] =
      ![Real.sinh (φ s) * Real.cosh θ, 0, Real.sinh (φ s) * Real.sinh θ] := by
    refine HasDerivAt.coordPartial_eq (hasDerivAt_pi.mpr fun a ↦ ?_)
    match a with
    | 0 =>
      simpa [fin2_update_one, typeIBNormal_zero, hg' s hs] using
        (Real.hasDerivAt_sinh θ).const_mul (Real.sinh (φ s))
    | 1 => simpa [fin2_update_one, typeIBNormal_one] using hasDerivAt_const θ (deriv f s)
    | 2 =>
      simpa [fin2_update_one, typeIBNormal_two, hg' s hs] using
        (Real.hasDerivAt_cosh θ).const_mul (Real.sinh (φ s))
  ext i j
  rw [thirdFundForm_apply, signedInner_lorentzPPMSign]
  fin_cases i <;> fin_cases j <;>
    simp only [hn0, hn1, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · calc Real.cosh (φ s) * deriv φ s * Real.sinh θ *
            (Real.cosh (φ s) * deriv φ s * Real.sinh θ) +
          Real.sinh (φ s) * deriv φ s * (Real.sinh (φ s) * deriv φ s) -
          Real.cosh (φ s) * deriv φ s * Real.cosh θ *
            (Real.cosh (φ s) * deriv φ s * Real.cosh θ)
        = (Real.sinh (φ s) ^ 2 -
            Real.cosh (φ s) ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2)) * deriv φ s ^ 2 := by ring
      _ = -deriv φ s ^ 2 := by
          rw [Real.cosh_sq_sub_sinh_sq θ, mul_one,
            show Real.sinh (φ s) ^ 2 - Real.cosh (φ s) ^ 2 =
              -(Real.cosh (φ s) ^ 2 - Real.sinh (φ s) ^ 2) by ring,
            Real.cosh_sq_sub_sinh_sq]
          ring
  · ring
  · ring
  · calc Real.sinh (φ s) * Real.cosh θ * (Real.sinh (φ s) * Real.cosh θ) + 0 * 0 -
          Real.sinh (φ s) * Real.sinh θ * (Real.sinh (φ s) * Real.sinh θ)
        = Real.sinh (φ s) ^ 2 * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2) := by ring
      _ = Real.sinh (φ s) ^ 2 := by rw [Real.cosh_sq_sub_sinh_sq θ, mul_one]

/-- Auxiliary curvature ratio `r(s) = 1 / φ'(s) + f(s) / sinh(φ(s))` on the `IB-` branch. -/
noncomputable def typeIBMinusR (f φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / deriv φ s + f s / Real.sinh (φ s)

theorem typeIBMinusR_def (f φ : ℝ → ℝ) (s : ℝ) :
    typeIBMinusR f φ s = 1 / deriv φ s + f s / Real.sinh (φ s) := by rfl

/-- Derivative formula for `typeIBMinusR f φ` when `f' = cosh φ`, `φ' ≠ 0`, and `sinh φ ≠ 0`. -/
theorem typeIBMinusR_hasDerivAt {a b : ℝ} {f φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (hsinh0 : Real.sinh (φ s) ≠ 0) :
    HasDerivAt (typeIBMinusR f φ)
      (-deriv (deriv φ) s / deriv φ s ^ 2 + Real.cosh (φ s) / Real.sinh (φ s) -
        f s * deriv φ s * Real.cosh (φ s) / Real.sinh (φ s) ^ 2) s := by
  have hf_at : HasDerivAt f (Real.cosh (φ s)) s := by
    rw [← hf' s hs]; exact (contDiffOn_diffAt hf (by norm_num) hs).hasDerivAt
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
  have hd1 : HasDerivAt (fun t ↦ 1 / deriv φ t) (-deriv (deriv φ) s / deriv φ s ^ 2) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).div hφ1_at.hasDerivAt hφ'0
    convert h using 1; ring
  have hsinh_d : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
    (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
  have hd2 : HasDerivAt (fun t ↦ f t / Real.sinh (φ t))
      ((Real.cosh (φ s) * Real.sinh (φ s) - f s * (Real.cosh (φ s) * deriv φ s)) /
        Real.sinh (φ s) ^ 2) s :=
    hf_at.div hsinh_d hsinh0
  have heq : typeIBMinusR f φ = fun t ↦ 1 / deriv φ t + f t / Real.sinh (φ t) :=
    funext (typeIBMinusR_def f φ)
  rw [heq]
  convert hd1.add hd2 using 1
  field_simp [hφ'0, hsinh0]
  ring

private lemma typeIBMinus_thirdFundForm_ev {a b s : ℝ} {f g φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = Real.cosh (φ t))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = Real.sinh (φ t))
    (hs : s ∈ Set.Ioo a b) (θ : ℝ) :
    thirdFundForm lorentzPPMSign (typeIBNormal f g) =ᶠ[nhds ![s, θ]]
      fun y ↦ Matrix.diagonal ![-deriv φ (y 0) ^ 2, Real.sinh (φ (y 0)) ^ 2] := by
  filter_upwards [(isOpen_Ioo.preimage (continuous_apply 0)).mem_nhds hs] with y hy
  rw [← fin2_eta y]
  exact typeIBMinus_thirdFundForm hφ hf' hg' hy (y 1)

private lemma typeIBMinus_lap_mul_hyp {a b s : ℝ} {f g φ k k' : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ t ∈ Set.Ioo a b, deriv f t = Real.cosh (φ t))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t = Real.sinh (φ t))
    (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (hsinh0 : Real.sinh (φ s) ≠ 0) (θ : ℝ)
    (hk : ∀ u, HasDerivAt k (k' u) u) (hk' : HasDerivAt k' (k θ) θ) :
    thirdFundLaplacian lorentzPPMSign (typeIBNormal f g)
        (fun y ↦ f (y 0) * k (y 1)) ![s, θ] =
      (typeIBMinusR f φ s * Real.sinh (φ s) +
        deriv (typeIBMinusR f φ) s * Real.cosh (φ s) / deriv φ s) * k θ := by
  have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
  have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
  have ha_d : HasDerivAt (fun t ↦ -deriv φ t ^ 2) (-2 * deriv φ s * deriv (deriv φ) s) s := by
    convert (hφ1_at.hasDerivAt.fun_pow 2).fun_neg using 1; ring
  have hb_d : HasDerivAt (fun t ↦ Real.sinh (φ t) ^ 2)
      (2 * Real.sinh (φ s) * Real.cosh (φ s) * deriv φ s) s := by
    have hs_d : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
    convert hs_d.fun_pow 2 using 1; ring
  have hu_ev : ∀ᶠ t in nhds s, HasDerivAt f (Real.cosh (φ t)) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [← hf' t ht]; exact (contDiffOn_diffAt hf (by norm_num) ht).hasDerivAt
  have hu' : HasDerivAt (fun t ↦ Real.cosh (φ t)) (Real.sinh (φ s) * deriv φ s) s :=
    (Real.hasDerivAt_cosh (φ s)).comp s hφ_at.hasDerivAt
  have hlap := diag2_sep_laplacian ha_d hb_d (neg_ne_zero.mpr (pow_ne_zero 2 hφ'0))
    (pow_ne_zero 2 hsinh0) (typeIBMinus_thirdFundForm_ev hφ hf' hg' hs θ)
    hu_ev hu' hk (by simpa using hk' : HasDerivAt k' (1 * k θ) θ)
  have hr' := (typeIBMinusR_hasDerivAt hf hφ hf' hs hφ'0 hsinh0).deriv
  rw [hlap, hr', typeIBMinusR_def]
  have hC2 : Real.cosh (φ s) ^ 2 = 1 + Real.sinh (φ s) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (φ s)]
  field_simp [hφ'0, hsinh0]
  ring_nf
  simp only [hC2]; ring

/-- Explicit components of `Δ^{III} x` on the `IB-` branch. -/
theorem typeIBMinus_thirdFundLaplacianVec {a b : ℝ} {f g φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f (Set.Ioo a b)) (hg : ContDiffOn ℝ 3 g (Set.Ioo a b))
    (hφ : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hf' : ∀ s ∈ Set.Ioo a b, deriv f s = Real.cosh (φ s))
    (hg' : ∀ s ∈ Set.Ioo a b, deriv g s = Real.sinh (φ s))
    {s : ℝ} (hs : s ∈ Set.Ioo a b) (hφ'0 : deriv φ s ≠ 0) (hsinh0 : Real.sinh (φ s) ≠ 0)
    (θ : ℝ) :
    let r := typeIBMinusR f φ
    thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g) ![s, θ] 0 =
      (r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s) * Real.sinh θ ∧
    thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g) ![s, θ] 1 =
      r s * Real.cosh (φ s) + deriv r s * Real.sinh (φ s) / deriv φ s ∧
    thirdFundLaplacianVec lorentzPPMSign (typeIBNormal f g) (typeIBParam f g) ![s, θ] 2 =
      (r s * Real.sinh (φ s) + deriv r s * Real.cosh (φ s) / deriv φ s) * Real.cosh θ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [thirdFundLaplacianVec_apply, typeIBParam_zero] using
      typeIBMinus_lap_mul_hyp hf hφ hf' hg' hs hφ'0 hsinh0 θ
        Real.hasDerivAt_sinh (Real.hasDerivAt_cosh θ)
  · have hφ_at : DifferentiableAt ℝ φ s := contDiffOn_diffAt hφ (by norm_num) hs
    have hφ1_at : DifferentiableAt ℝ (deriv φ) s := contDiffOn_deriv_diffAt hφ hs
    have ha_d : HasDerivAt (fun t ↦ -deriv φ t ^ 2) (-2 * deriv φ s * deriv (deriv φ) s) s := by
      convert (hφ1_at.hasDerivAt.fun_pow 2).fun_neg using 1; ring
    have hb_d : HasDerivAt (fun t ↦ Real.sinh (φ t) ^ 2)
        (2 * Real.sinh (φ s) * Real.cosh (φ s) * deriv φ s) s := by
      have hs_d : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
        (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
      convert hs_d.fun_pow 2 using 1; ring
    have hu_ev : ∀ᶠ t in nhds s, HasDerivAt g (Real.sinh (φ t)) t := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [← hg' t ht]; exact (contDiffOn_diffAt hg (by norm_num) ht).hasDerivAt
    have hu' : HasDerivAt (fun t ↦ Real.sinh (φ t)) (Real.cosh (φ s) * deriv φ s) s :=
      (Real.hasDerivAt_sinh (φ s)).comp s hφ_at.hasDerivAt
    have hlap := diag2_sep_laplacian ha_d hb_d (neg_ne_zero.mpr (pow_ne_zero 2 hφ'0))
      (pow_ne_zero 2 hsinh0) (typeIBMinus_thirdFundForm_ev hφ hf' hg' hs θ) hu_ev hu'
      (fun v ↦ hasDerivAt_const v (1 : ℝ))
      (by simpa using hasDerivAt_const θ (0 : ℝ) :
        HasDerivAt (fun _ ↦ (0 : ℝ)) (0 * (1 : ℝ)) θ)
    have hfun : (fun y ↦ typeIBParam f g y 1) = fun y ↦ g (y 0) * (1 : ℝ) := by
      ext y; simp [typeIBParam_one]
    have hr' := (typeIBMinusR_hasDerivAt hf hφ hf' hs hφ'0 hsinh0).deriv
    rw [thirdFundLaplacianVec_apply, hfun, hlap, hr', typeIBMinusR_def]
    field_simp [hφ'0, hsinh0]
    ring
  · simpa [thirdFundLaplacianVec_apply, typeIBParam_two] using
      typeIBMinus_lap_mul_hyp hf hφ hf' hg' hs hφ'0 hsinh0 θ
        Real.hasDerivAt_cosh (Real.hasDerivAt_sinh θ)

end Papers.arxiv_2208_12578
