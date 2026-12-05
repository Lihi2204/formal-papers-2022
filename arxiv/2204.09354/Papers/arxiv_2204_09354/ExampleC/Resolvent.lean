module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.ExitLaws
public import Papers.arxiv_2204_09354.Appendix
public import Papers.arxiv_2204_09354.ExampleC.Generator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example C Resolvents: Auxiliary `h_λ`, Repaired System, and Feller Generation

Formalizes Section 6.3.2 (`konkusarchiv.tex`, ll. 1090–1162) of Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354`:

* Inhomogeneous kernel `exaCHArm` (`\eqref{exa3:2a}`) and `exaCH` (`h_λ`, `\eqref{exa3:3b}`),
  with `C²` regularity, `h_λ'' = 2 λ h_λ - 2 g`, and `F h_λ = 0`.
* Normalized unit-boundary profile `exaCUnitEll` (`u_λ^j`) and exit law `exaCEll` (`ℓ_λ^j`,
  `\eqref{exa3:5a}`), satisfying `F_k ℓ_λ^j = d δ_{j,k}` and `F ℓ_λ^j = 0` (`\eqref{exa3:6a}`).
* Explicit resolvents `exaCResolvent` (`R_λ^A`) and `exaCConcatResolvent` (`R_λ^{co}`),
  `LinearPMap.IsResolventAt`, `IsFellerGeneratorC`, `IsFellerResolvent`, and unique Feller
  contraction semigroups.
* Exact solution of the repaired system `\eqref{exa3:3}`–`\eqref{exa3:5aa}` (omitting the spurious
  `(2 β / m_λ) g(0)` term) and a counterexample (`exa3_5aa_erratum_ne`) to the printed
  formula in `\eqref{exa3:5aa}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Semigroups
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2204_09354

section ResolventAndGeneration

private lemma abs_sinh_le_exp_abs (u : ℝ) : |Real.sinh u| ≤ Real.exp |u| := by
  rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
  have h3 : |Real.exp u - Real.exp (-u)| ≤ Real.exp u + Real.exp (-u) :=
    (abs_sub (Real.exp u) (Real.exp (-u))).trans (by
      rw [abs_of_pos (Real.exp_pos u), abs_of_pos (Real.exp_pos (-u))])
  linarith

private lemma abs_cosh_le_exp_abs (u : ℝ) : |Real.cosh u| ≤ Real.exp |u| := by
  rw [Real.cosh_eq, abs_of_pos (by positivity)]
  have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
  have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
  linarith

/-- Arm `j` component `h_{λ, j}(x)` of `\eqref{exa3:2a}`:
`2 β g(0) / (√(2λ)(β - 1)) * sinh(√(2λ) x) - √(2/λ) ∫_0^x sinh(√(2λ)(x - y)) g_j(y) dy`. -/
def exaCHArm {κ : ℕ} {r : ℝ} (hr : 0 < r) (β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) (x : ℝ) : ℝ :=
  (2 * β * g (starArm j (starIZero hr.le)) / (√(2 * lam) * (β - 1))) *
      Real.sinh (√(2 * lam) * x) -
    √(2 / lam) * ∫ y in (0 : ℝ)..x,
      Real.sinh (√(2 * lam) * (x - y)) * starIExtend hr.le (starRestrict κ r j g) y

/-- First derivative `h'_{λ, j}(x)` of `exaCHArm`. -/
def exaCHArmDeriv {κ : ℕ} {r : ℝ} (hr : 0 < r) (β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) (x : ℝ) : ℝ :=
  (2 * β * g (starArm j (starIZero hr.le)) / (β - 1)) * Real.cosh (√(2 * lam) * x) -
    2 * ∫ y in (0 : ℝ)..x,
      Real.cosh (√(2 * lam) * (x - y)) * starIExtend hr.le (starRestrict κ r j g) y

/-- Definitional unfolding of `exaCHArm`. -/
theorem exaCHArm_def {κ : ℕ} {r : ℝ} (hr : 0 < r) (β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) (x : ℝ) :
    exaCHArm hr β lam g j x =
      (2 * β * g (starArm j (starIZero hr.le)) / (√(2 * lam) * (β - 1))) *
          Real.sinh (√(2 * lam) * x) -
        √(2 / lam) * ∫ y in (0 : ℝ)..x,
          Real.sinh (√(2 * lam) * (x - y)) * starIExtend hr.le (starRestrict κ r j g) y := rfl

/-- Definitional unfolding of `exaCHArmDeriv`. -/
theorem exaCHArmDeriv_def {κ : ℕ} {r : ℝ} (hr : 0 < r) (β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) (x : ℝ) :
    exaCHArmDeriv hr β lam g j x =
      (2 * β * g (starArm j (starIZero hr.le)) / (β - 1)) * Real.cosh (√(2 * lam) * x) -
        2 * ∫ y in (0 : ℝ)..x,
          Real.cosh (√(2 * lam) * (x - y)) * starIExtend hr.le (starRestrict κ r j g) y := rfl

@[simp]
theorem exaCHArm_zero {κ : ℕ} {r : ℝ} (hr : 0 < r) (β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) : exaCHArm hr β lam g j 0 = 0 := by
  simp [exaCHArm_def]

@[simp]
theorem exaCHArmDeriv_zero {κ : ℕ} {r : ℝ} (hr : 0 < r) (β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) :
    exaCHArmDeriv hr β lam g j 0 = 2 * β * g (starArm j (starIZero hr.le)) / (β - 1) := by
  simp [exaCHArmDeriv_def]

private lemma exaCHArm_split {κ : ℕ} {r : ℝ} (hr : 0 < r) (_β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) (x : ℝ) :
    let s := √(2 * lam)
    let G := starIExtend hr.le (starRestrict κ r j g)
    (∫ y in (0 : ℝ)..x, Real.sinh (s * (x - y)) * G y) =
      (1 / 2 : ℝ) * (Real.exp (s * x) * (∫ y in (0 : ℝ)..x, Real.exp (-s * y) * G y) -
        Real.exp (-s * x) * (∫ y in (0 : ℝ)..x, Real.exp (s * y) * G y)) := by
  intro s G
  have hG : Continuous G := continuous_starIExtend hr.le _
  have hc1 : Continuous (fun y : ℝ ↦ Real.exp (s * x) * (Real.exp (-s * y) * G y)) :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hG)
  have hc2 : Continuous (fun y : ℝ ↦ Real.exp (-s * x) * (Real.exp (s * y) * G y)) :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hG)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 x) (hc2.intervalIntegrable 0 x),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [Real.sinh_eq]
  have h1 : Real.exp (s * (x - y)) = Real.exp (s * x) * Real.exp (-s * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(s * (x - y))) = Real.exp (-s * x) * Real.exp (s * y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]; ring

private lemma exaCHArmDeriv_split {κ : ℕ} {r : ℝ} (hr : 0 < r) (_β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) (x : ℝ) :
    let s := √(2 * lam)
    let G := starIExtend hr.le (starRestrict κ r j g)
    (∫ y in (0 : ℝ)..x, Real.cosh (s * (x - y)) * G y) =
      (1 / 2 : ℝ) * (Real.exp (s * x) * (∫ y in (0 : ℝ)..x, Real.exp (-s * y) * G y) +
        Real.exp (-s * x) * (∫ y in (0 : ℝ)..x, Real.exp (s * y) * G y)) := by
  intro s G
  have hG : Continuous G := continuous_starIExtend hr.le _
  have hc1 : Continuous (fun y : ℝ ↦ Real.exp (s * x) * (Real.exp (-s * y) * G y)) :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hG)
  have hc2 : Continuous (fun y : ℝ ↦ Real.exp (-s * x) * (Real.exp (s * y) * G y)) :=
    continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hG)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 x) (hc2.intervalIntegrable 0 x),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [Real.cosh_eq]
  have h1 : Real.exp (s * (x - y)) = Real.exp (s * x) * Real.exp (-s * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(s * (x - y))) = Real.exp (-s * x) * Real.exp (s * y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]; ring

private lemma exaCHArm_hasDerivAt {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) (x : ℝ) :
    HasDerivAt (exaCHArm hr β lam g j) (exaCHArmDeriv hr β lam g j x) x ∧
      HasDerivAt (exaCHArmDeriv hr β lam g j)
        (2 * lam * exaCHArm hr β lam g j x -
          2 * starIExtend hr.le (starRestrict κ r j g) x) x := by
  set s := √(2 * lam)
  set G := starIExtend hr.le (starRestrict κ r j g)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  have hsr : √(2 / lam) = 2 / s := by
    rw [eq_div_iff hs_pos.ne']
    have hmul : √(2 / lam) * s = √((2 / lam) * (2 * lam)) :=
      (Real.sqrt_mul (by positivity) (2 * lam)).symm
    rw [hmul, show (2 / lam) * (2 * lam) = 2 ^ 2 by field_simp [hlam.ne'],
      Real.sqrt_sq zero_le_two]
  have hG : Continuous G := continuous_starIExtend hr.le _
  have hc_neg : Continuous (fun y : ℝ ↦ Real.exp (-s * y) * G y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hG
  have hc_pos : Continuous (fun y : ℝ ↦ Real.exp (s * y) * G y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hG
  let P₁ : ℝ → ℝ := fun u ↦ Real.exp (s * u) * ∫ y in (0 : ℝ)..u, Real.exp (-s * y) * G y
  let P₂ : ℝ → ℝ := fun u ↦ Real.exp (-s * u) * ∫ y in (0 : ℝ)..u, Real.exp (s * y) * G y
  have hP₁ : ∀ u : ℝ, HasDerivAt P₁ (s * P₁ u + G u) u := fun u ↦ by
    have he := (((hasDerivAt_id u).const_mul s).exp).congr_deriv
      (show Real.exp (s * u) * (s * 1) = s * Real.exp (s * u) by ring)
    have hi := intervalIntegral.integral_hasDerivAt_right (hc_neg.intervalIntegrable 0 u)
      (hc_neg.stronglyMeasurableAtFilter volume (𝓝 u)) hc_neg.continuousAt
    refine (he.mul hi).congr_deriv ?_
    have hexp : Real.exp (s * u) * Real.exp (-s * u) = 1 := by
      rw [← Real.exp_add, show s * u + -s * u = 0 by ring, Real.exp_zero]
    dsimp only [P₁]; simp only [id_eq]; linear_combination (G u) * hexp
  have hP₂ : ∀ u : ℝ, HasDerivAt P₂ (-s * P₂ u + G u) u := fun u ↦ by
    have he := (((hasDerivAt_id u).const_mul (-s)).exp).congr_deriv
      (show Real.exp (-s * u) * (-s * 1) = -s * Real.exp (-s * u) by ring)
    have hi := intervalIntegral.integral_hasDerivAt_right (hc_pos.intervalIntegrable 0 u)
      (hc_pos.stronglyMeasurableAtFilter volume (𝓝 u)) hc_pos.continuousAt
    refine (he.mul hi).congr_deriv ?_
    have hexp : Real.exp (-s * u) * Real.exp (s * u) = 1 := by
      rw [← Real.exp_add, show -s * u + s * u = 0 by ring, Real.exp_zero]
    dsimp only [P₂]; simp only [id_eq]; linear_combination (G u) * hexp
  have heq1 : exaCHArm hr β lam g j = fun u ↦
      (2 * β * g (starArm j (starIZero hr.le)) / (s * (β - 1))) * Real.sinh (s * u) -
        (1 / s) * (P₁ u - P₂ u) := by
    ext u; rw [exaCHArm_def, exaCHArm_split hr β lam g j u, hsr]; dsimp only [P₁, P₂]; ring
  have heq2 : exaCHArmDeriv hr β lam g j = fun u ↦
      (2 * β * g (starArm j (starIZero hr.le)) / (β - 1)) * Real.cosh (s * u) -
        (P₁ u + P₂ u) := by
    ext u; rw [exaCHArmDeriv_def, exaCHArmDeriv_split hr β lam g j u]; dsimp only [P₁, P₂]; ring
  have hd_sinh : HasDerivAt (fun u ↦ Real.sinh (s * u)) (s * Real.cosh (s * x)) x := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sinh (s * x)).comp x ((hasDerivAt_id x).const_mul s)
  have hd_cosh : HasDerivAt (fun u ↦ Real.cosh (s * u)) (s * Real.sinh (s * x)) x := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cosh (s * x)).comp x ((hasDerivAt_id x).const_mul s)
  refine ⟨?_, ?_⟩
  · rw [heq1]
    have h1 := hd_sinh.const_mul (2 * β * g (starArm j (starIZero hr.le)) / (s * (β - 1)))
    have h2 := ((hP₁ x).sub (hP₂ x)).const_mul (1 / s)
    refine (h1.sub h2).congr_deriv ?_
    rw [heq2]; dsimp only; field_simp [hs_pos.ne']; ring
  · rw [heq2]
    have h1 := hd_cosh.const_mul (2 * β * g (starArm j (starIZero hr.le)) / (β - 1))
    have h2 := (hP₁ x).add (hP₂ x)
    refine (h1.sub h2).congr_deriv ?_
    rw [heq1]; field_simp [hs_pos.ne']
    linear_combination (2 * β * g (starArm j (starIZero hr.le)) * Real.sinh (s * x) / (β - 1) -
      (P₁ x - P₂ x)) * hsq

/-- Continuity of `exaCHArm hr β lam g j`. -/
lemma continuous_exaCHArm {κ : ℕ} {r : ℝ} (hr : 0 < r) (β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) : Continuous (exaCHArm hr β lam g j) := by
  by_cases hlam : 0 < lam
  · exact Differentiable.continuous fun x ↦
      (exaCHArm_hasDerivAt hr β hlam g j x).1.differentiableAt
  · push Not at hlam
    have hs0 : √(2 * lam) = 0 := Real.sqrt_eq_zero'.mpr (by linarith)
    have h0 : exaCHArm hr β lam g j = fun _ ↦ 0 := by
      ext x; simp [exaCHArm_def, hs0]
    rw [h0]; exact continuous_const

/-- Auxiliary continuous linear operator `h_λ : C(StarGraph κ r, ℝ) →L[ℝ] C(StarGraph κ r, ℝ)`
defined arm-wise by `\eqref{exa3:2a}` (`\eqref{exa3:3b}`). -/
def exaCH (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β lam : ℝ) :
    C(StarGraph κ r, ℝ) →L[ℝ] C(StarGraph κ r, ℝ) :=
  let C : ℝ := |2 * β / (√(2 * lam) * (β - 1))| * Real.exp (|√(2 * lam)| * r) +
    √(2 / lam) * Real.exp (|√(2 * lam)| * r) * r
  LinearMap.mkContinuous
    { toFun := fun g ↦
        starGlueMk hκ hr.le fun j ↦
          ⟨fun x ↦ exaCHArm hr β lam g j (x : ℝ),
            (continuous_exaCHArm hr β lam g j).comp continuous_subtype_val⟩
      map_add' := fun g₁ g₂ ↦ by
        have hglue (g : C(StarGraph κ r, ℝ)) :
            ∀ j k : Fin κ, exaCHArm hr β lam g j (starIZero hr.le : Set.Icc (0 : ℝ) r) =
              exaCHArm hr β lam g k (starIZero hr.le : Set.Icc (0 : ℝ) r) := fun j k ↦ by
          simp only [starIZero_coe, exaCHArm_zero]
        ext ⟨v, ⟨j, x⟩, hv⟩
        have hv' : (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x := Subtype.ext hv.symm
        rw [hv', ContinuousMap.add_apply,
          starGlueMk_starArm hκ hr.le _ (hglue (g₁ + g₂)),
          starGlueMk_starArm hκ hr.le _ (hglue g₁),
          starGlueMk_starArm hκ hr.le _ (hglue g₂)]
        dsimp only [ContinuousMap.coe_mk]
        rw [exaCHArm_def, exaCHArm_def, exaCHArm_def]
        have hint : ∀ u : ℝ,
            (∫ y in (0 : ℝ)..u, Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j (g₁ + g₂)) y) =
              (∫ y in (0 : ℝ)..u, Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j g₁) y) +
              (∫ y in (0 : ℝ)..u, Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j g₂) y) := fun u ↦ by
          have hc (g : C(StarGraph κ r, ℝ)) : IntervalIntegrable
              (fun y : ℝ ↦ Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j g) y) volume 0 u :=
            ((Real.continuous_sinh.comp (continuous_const.mul
              (continuous_const.sub continuous_id))).mul
              (continuous_starIExtend hr.le _)).intervalIntegrable 0 u
          rw [show (fun y : ℝ ↦ Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j (g₁ + g₂)) y) =
              fun y ↦ Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j g₁) y +
              Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j g₂) y by
              ext y; simp [starIExtend_def, mul_add],
            intervalIntegral.integral_add (hc g₁) (hc g₂)]
        rw [hint (x : ℝ), ContinuousMap.add_apply]; ring
      map_smul' := fun c g ↦ by
        have hglue (f : C(StarGraph κ r, ℝ)) :
            ∀ j k : Fin κ, exaCHArm hr β lam f j (starIZero hr.le : Set.Icc (0 : ℝ) r) =
              exaCHArm hr β lam f k (starIZero hr.le : Set.Icc (0 : ℝ) r) := fun j k ↦ by
          simp only [starIZero_coe, exaCHArm_zero]
        ext ⟨v, ⟨j, x⟩, hv⟩
        have hv' : (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x := Subtype.ext hv.symm
        rw [hv', RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul,
          starGlueMk_starArm hκ hr.le _ (hglue (c • g)),
          starGlueMk_starArm hκ hr.le _ (hglue g)]
        dsimp only [ContinuousMap.coe_mk]
        rw [exaCHArm_def, exaCHArm_def]
        have hint : ∀ u : ℝ,
            (∫ y in (0 : ℝ)..u, Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j (c • g)) y) =
              c * (∫ y in (0 : ℝ)..u, Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j g) y) := fun u ↦ by
          rw [show (fun y : ℝ ↦ Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j (c • g)) y) =
              fun y ↦ c * (Real.sinh (√(2 * lam) * (u - y)) *
                starIExtend hr.le (starRestrict κ r j g) y) by
              ext y; simp [starIExtend_def]; ring,
            intervalIntegral.integral_const_mul]
        rw [hint (x : ℝ), ContinuousMap.smul_apply, smul_eq_mul]; ring }
    C
    (fun g ↦ by
      have hC_nn : 0 ≤ C := by dsimp [C]; positivity
      rw [ContinuousMap.norm_le _ (mul_nonneg hC_nn (norm_nonneg g))]
      rintro ⟨v, ⟨j, x⟩, hv⟩
      have hv' : (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x := Subtype.ext hv.symm
      rw [hv', Real.norm_eq_abs, LinearMap.coe_mk, AddHom.coe_mk]
      rw [@starGlueMk_starArm κ r hκ hr.le
        (fun j ↦ ⟨fun x ↦ exaCHArm hr β lam g j (x : ℝ),
          (continuous_exaCHArm hr β lam g j).comp continuous_subtype_val⟩)
        (fun j₁ j₂ ↦ by simp only [starIZero_coe, ContinuousMap.coe_mk, exaCHArm_zero])]
      dsimp only [ContinuousMap.coe_mk]; rw [exaCHArm_def]
      have hg0 : |g (starArm j (starIZero hr.le))| ≤ ‖g‖ := g.norm_coe_le_norm _
      have hs_bd : |Real.sinh (√(2 * lam) * (x : ℝ))| ≤ Real.exp (|√(2 * lam)| * r) :=
        (abs_sinh_le_exp_abs _).trans (Real.exp_le_exp.mpr (by
          rw [abs_mul, abs_of_nonneg x.2.1]; exact mul_le_mul_of_nonneg_left x.2.2 (abs_nonneg _)))
      have hint_bd : |∫ y in (0 : ℝ)..(x : ℝ), Real.sinh (√(2 * lam) * ((x : ℝ) - y)) *
            starIExtend hr.le (starRestrict κ r j g) y| ≤
          Real.exp (|√(2 * lam)| * r) * ‖g‖ * r := by
        have hM := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (x : ℝ))
          (C := Real.exp (|√(2 * lam)| * r) * ‖g‖)
          (f := fun y : ℝ ↦ Real.sinh (√(2 * lam) * ((x : ℝ) - y)) *
            starIExtend hr.le (starRestrict κ r j g) y)
          fun y hy ↦ by
            rw [Set.uIoc_of_le x.2.1] at hy
            have hy_bd : |(x : ℝ) - y| ≤ r := by
              rw [abs_le]; constructor <;> linarith [hy.1, hy.2, x.2.2]
            rw [Real.norm_eq_abs, abs_mul]
            have hs1 : |Real.sinh (√(2 * lam) * ((x : ℝ) - y))| ≤ Real.exp (|√(2 * lam)| * r) :=
              (abs_sinh_le_exp_abs _).trans (Real.exp_le_exp.mpr (by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy_bd (abs_nonneg _)))
            have hg1 : |starIExtend hr.le (starRestrict κ r j g) y| ≤ ‖g‖ :=
              (abs_starIExtend_le hr.le _ y).trans (by
                rw [ContinuousMap.norm_le _ (norm_nonneg g)]; intro z; exact g.norm_coe_le_norm _)
            exact mul_le_mul hs1 hg1 (abs_nonneg _) (Real.exp_pos _).le
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg x.2.1] at hM
        exact hM.trans (mul_le_mul_of_nonneg_left x.2.2 (by positivity))
      have hterm1 : |(2 * β * g (starArm j (starIZero hr.le)) / (√(2 * lam) * (β - 1))) *
            Real.sinh (√(2 * lam) * (x : ℝ))| ≤
          |2 * β / (√(2 * lam) * (β - 1))| * Real.exp (|√(2 * lam)| * r) * ‖g‖ := by
        rw [show 2 * β * g (starArm j (starIZero hr.le)) / (√(2 * lam) * (β - 1)) =
            (2 * β / (√(2 * lam) * (β - 1))) * g (starArm j (starIZero hr.le)) by ring,
          abs_mul, abs_mul]
        calc |2 * β / (√(2 * lam) * (β - 1))| * |g (starArm j (starIZero hr.le))| *
              |Real.sinh (√(2 * lam) * (x : ℝ))|
            ≤ |2 * β / (√(2 * lam) * (β - 1))| * ‖g‖ * Real.exp (|√(2 * lam)| * r) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg0 (abs_nonneg _)) hs_bd (abs_nonneg _)
                (by positivity)
          _ = |2 * β / (√(2 * lam) * (β - 1))| * Real.exp (|√(2 * lam)| * r) * ‖g‖ := by ring
      have hterm2 : |√(2 / lam) * ∫ y in (0 : ℝ)..(x : ℝ), Real.sinh (√(2 * lam) * ((x : ℝ) - y)) *
            starIExtend hr.le (starRestrict κ r j g) y| ≤
          √(2 / lam) * Real.exp (|√(2 * lam)| * r) * r * ‖g‖ := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc √(2 / lam) * |∫ y in (0 : ℝ)..(x : ℝ), Real.sinh (√(2 * lam) * ((x : ℝ) - y)) *
              starIExtend hr.le (starRestrict κ r j g) y|
            ≤ √(2 / lam) * (Real.exp (|√(2 * lam)| * r) * ‖g‖ * r) :=
              mul_le_mul_of_nonneg_left hint_bd (Real.sqrt_nonneg _)
          _ = √(2 / lam) * Real.exp (|√(2 * lam)| * r) * r * ‖g‖ := by ring
      exact (abs_sub _ _).trans (by dsimp only [C]; linarith))

/-- Evaluation of `exaCH` along arm `j`. -/
@[simp]
theorem exaCH_apply_starArm (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) (j : Fin κ) (x : Set.Icc (0 : ℝ) r) :
    exaCH κ hκ hr β lam g (starArm j x) = exaCHArm hr β lam g j (x : ℝ) := by
  rw [exaCH, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact @starGlueMk_starArm κ r hκ hr.le
    (fun j ↦ ⟨fun x ↦ exaCHArm hr β lam g j (x : ℝ),
      (continuous_exaCHArm hr β lam g j).comp continuous_subtype_val⟩)
    (fun j₁ j₂ ↦ by simp only [starIZero_coe, ContinuousMap.coe_mk, exaCHArm_zero]) j x

private lemma norm_exaCH_le {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β lam : ℝ) :
    ‖exaCH κ hκ hr β lam‖ ≤
      |2 * β / (√(2 * lam) * (β - 1))| * Real.exp (|√(2 * lam)| * r) +
        √(2 / lam) * Real.exp (|√(2 * lam)| * r) * r := by
  unfold exaCH; exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Evaluation of `exaCH` at the center `starOrigin`. -/
@[simp]
theorem exaCH_apply_starOrigin (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β lam : ℝ)
    (g : C(StarGraph κ r, ℝ)) :
    exaCH κ hκ hr β lam g (starOrigin hκ hr.le) = 0 := by
  rw [← starArm_zero hκ hr.le ⟨0, hκ⟩, exaCH_apply_starArm, starIZero_coe, exaCHArm_zero]

/-- `C²` regularity, `h_λ'' = 2 λ h_λ - 2 g`, and center transmission identity `F h_λ = 0` for
`exaCH`. -/
theorem exaCH_calculus {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hβ_ne : β ≠ 1) (hα_sum : β + ∑ j : Fin κ, α j = 1) (g : C(StarGraph κ r, ℝ)) :
    ∃ h_mem : exaCH κ hκ hr β lam g ∈ exaC2Domain κ r hr,
      (∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
        starDeriv2 hr ⟨exaCH κ hκ hr β lam g, h_mem⟩ (starArm j x) =
          2 * lam * exaCH κ hκ hr β lam g (starArm j x) - 2 * g (starArm j x)) ∧
      exaCF_center hr β α ⟨exaCH κ hκ hr β lam g, h_mem⟩ = 0 ∧
      ∀ q d : ℝ, ∀ j : Fin κ,
        exaCF_arm hr q d j ⟨exaCH κ hκ hr β lam g, h_mem⟩ =
          q * (2 * lam * exaCHArm hr β lam g j r - 2 * g (starArm j (starIEnd hr.le))) +
            (1 - q) * exaCHArmDeriv hr β lam g j r + d * exaCHArm hr β lam g j r := by
  let F : Fin κ → ℝ → ℝ := exaCHArm hr β lam g
  let F' : Fin κ → ℝ → ℝ := exaCHArmDeriv hr β lam g
  let F'' : Fin κ → ℝ → ℝ := fun j x ↦
    2 * lam * F j x - 2 * starIExtend hr.le (starRestrict κ r j g) x
  obtain ⟨h_mem, hd2, hcent, harm⟩ := exaC2Domain_calculus_of_hasDerivAt hκ hr F F' F''
    (fun j x hx ↦ (exaCH_apply_starArm κ hκ hr β lam g j ⟨x, hx⟩).symm)
    (fun j x _ ↦ (exaCHArm_hasDerivAt hr β hlam g j x).1)
    (fun j x _ ↦ (exaCHArm_hasDerivAt hr β hlam g j x).2)
    (fun j ↦ ((continuous_const.mul (continuous_exaCHArm hr β lam g j)).sub
      (continuous_const.mul (continuous_starIExtend hr.le _))).continuousOn)
    (fun j k ↦ by
      dsimp only [F'', F]
      simp only [exaCHArm_zero, mul_zero, zero_sub,
        starIExtend_of_mem hr.le _ (left_mem_Icc.mpr hr.le), starRestrict_apply]
      have hz0 : (⟨0, left_mem_Icc.mpr hr.le⟩ : Set.Icc (0 : ℝ) r) = starIZero hr.le := rfl
      rw [hz0, starArm_zero hκ hr.le j, starArm_zero hκ hr.le k])
  refine ⟨h_mem, fun j x ↦ ?_, ?_, fun q d j ↦ ?_⟩
  · rw [hd2 j x]; dsimp only [F'', F]
    rw [exaCH_apply_starArm, starIExtend_coe, starRestrict_apply]
  · rw [hcent β α]
    have h0j : ∀ j : Fin κ, g (starArm j (starIZero hr.le)) = g (starOrigin hκ hr.le) := fun j ↦ by
      rw [starArm_zero hκ hr.le j]
    have hF''0 : F'' ⟨0, hκ⟩ 0 = -2 * g (starOrigin hκ hr.le) := by
      dsimp only [F'', F]
      rw [exaCHArm_zero, mul_zero, zero_sub,
        starIExtend_of_mem hr.le _ (left_mem_Icc.mpr hr.le), starRestrict_apply]
      have hz0 : (⟨0, left_mem_Icc.mpr hr.le⟩ : Set.Icc (0 : ℝ) r) = starIZero hr.le := rfl
      rw [hz0, starArm_zero hκ hr.le ⟨0, hκ⟩]; ring
    have hF'0 : ∀ j : Fin κ, F' j 0 = 2 * β * g (starOrigin hκ hr.le) / (β - 1) := fun j ↦ by
      dsimp only [F']; rw [exaCHArmDeriv_zero, h0j j]
    rw [hF''0]; simp_rw [hF'0, ← Finset.sum_mul]
    have hαs : ∑ j : Fin κ, α j = -(β - 1) := by linarith
    have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ_ne
    rw [hαs]; field_simp [hβ1]; ring
  · rw [harm q d j]; dsimp only [F'', F', F]
    rw [starIExtend_of_mem hr.le _ (right_mem_Icc.mpr hr.le), starRestrict_apply]; rfl

/-- Bounded linear functional `g ↦ F_j (h_λ g)` on `C(StarGraph κ r, ℝ)`. -/
def exaCF_arm_H (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β q d lam : ℝ) (j : Fin κ) :
    C(StarGraph κ r, ℝ) →L[ℝ] ℝ :=
  let CH := |2 * β / (√(2 * lam) * (β - 1))| * Real.exp (|√(2 * lam)| * r) +
    √(2 / lam) * Real.exp (|√(2 * lam)| * r) * r
  let CD := |2 * β / (β - 1)| * Real.exp (|√(2 * lam)| * r) +
    2 * Real.exp (|√(2 * lam)| * r) * r
  let C : ℝ := |q| * (2 * |lam| * CH + 2) + |1 - q| * CD + |d| * CH
  LinearMap.mkContinuous
    { toFun := fun g ↦
        q * (2 * lam * exaCHArm hr β lam g j r - 2 * g (starArm j (starIEnd hr.le))) +
          (1 - q) * exaCHArmDeriv hr β lam g j r + d * exaCHArm hr β lam g j r
      map_add' := fun g₁ g₂ ↦ by
        have hev (g : C(StarGraph κ r, ℝ)) :
            exaCHArm hr β lam g j r = exaCH κ hκ hr β lam g (starArm j (starIEnd hr.le)) := by
          rw [exaCH_apply_starArm, starIEnd_coe]
        have h1 : exaCHArm hr β lam (g₁ + g₂) j r =
            exaCHArm hr β lam g₁ j r + exaCHArm hr β lam g₂ j r := by
          rw [hev (g₁ + g₂), hev g₁, hev g₂, map_add, ContinuousMap.add_apply]
        have h2 : exaCHArmDeriv hr β lam (g₁ + g₂) j r =
            exaCHArmDeriv hr β lam g₁ j r + exaCHArmDeriv hr β lam g₂ j r := by
          dsimp only [exaCHArmDeriv]
          have hc (g : C(StarGraph κ r, ℝ)) : IntervalIntegrable
              (fun y : ℝ ↦ Real.cosh (√(2 * lam) * (r - y)) *
                starIExtend hr.le (starRestrict κ r j g) y) volume 0 r :=
            ((Real.continuous_cosh.comp (continuous_const.mul
              (continuous_const.sub continuous_id))).mul
              (continuous_starIExtend hr.le _)).intervalIntegrable 0 r
          rw [show (fun y : ℝ ↦ Real.cosh (√(2 * lam) * (r - y)) *
                starIExtend hr.le (starRestrict κ r j (g₁ + g₂)) y) =
              fun y ↦ Real.cosh (√(2 * lam) * (r - y)) *
                starIExtend hr.le (starRestrict κ r j g₁) y +
              Real.cosh (√(2 * lam) * (r - y)) *
                starIExtend hr.le (starRestrict κ r j g₂) y by
              ext y; simp [starIExtend_def, mul_add],
            intervalIntegral.integral_add (hc g₁) (hc g₂), ContinuousMap.add_apply]; ring
        rw [h1, h2, ContinuousMap.add_apply]; ring
      map_smul' := fun c g ↦ by
        have hev (f : C(StarGraph κ r, ℝ)) :
            exaCHArm hr β lam f j r = exaCH κ hκ hr β lam f (starArm j (starIEnd hr.le)) := by
          rw [exaCH_apply_starArm, starIEnd_coe]
        have h1 : exaCHArm hr β lam (c • g) j r = c * exaCHArm hr β lam g j r := by
          rw [hev (c • g), hev g, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
        have h2 : exaCHArmDeriv hr β lam (c • g) j r = c * exaCHArmDeriv hr β lam g j r := by
          dsimp only [exaCHArmDeriv]
          rw [show (fun y : ℝ ↦ Real.cosh (√(2 * lam) * (r - y)) *
                starIExtend hr.le (starRestrict κ r j (c • g)) y) =
              fun y ↦ c * (Real.cosh (√(2 * lam) * (r - y)) *
                starIExtend hr.le (starRestrict κ r j g) y) by
              ext y; simp [starIExtend_def]; ring,
            intervalIntegral.integral_const_mul, ContinuousMap.smul_apply, smul_eq_mul]; ring
        rw [h1, h2, RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring }
    C
    (fun g ↦ by
      have hH_bd : |exaCHArm hr β lam g j r| ≤ CH * ‖g‖ := by
        have hnorm := (exaCH κ hκ hr β lam).le_opNorm g
        have hval : |exaCH κ hκ hr β lam g (starArm j (starIEnd hr.le))| ≤
            ‖exaCH κ hκ hr β lam g‖ :=
          (exaCH κ hκ hr β lam g).norm_coe_le_norm _
        rw [exaCH_apply_starArm, starIEnd_coe] at hval
        exact hval.trans (hnorm.trans (mul_le_mul_of_nonneg_right
          (norm_exaCH_le hκ hr β lam) (norm_nonneg g)))
      have hD_bd : |exaCHArmDeriv hr β lam g j r| ≤ CD * ‖g‖ := by
        rw [exaCHArmDeriv_def]
        have hg0 : |g (starArm j (starIZero hr.le))| ≤ ‖g‖ := g.norm_coe_le_norm _
        have hcosh : |Real.cosh (√(2 * lam) * r)| ≤ Real.exp (|√(2 * lam)| * r) :=
          (abs_cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr (by
            rw [abs_mul, abs_of_pos hr]))
        have hint : |∫ y in (0 : ℝ)..r, Real.cosh (√(2 * lam) * (r - y)) *
              starIExtend hr.le (starRestrict κ r j g) y| ≤
            Real.exp (|√(2 * lam)| * r) * ‖g‖ * r := by
          have hM := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := r)
            (C := Real.exp (|√(2 * lam)| * r) * ‖g‖)
            (f := fun y : ℝ ↦ Real.cosh (√(2 * lam) * (r - y)) *
              starIExtend hr.le (starRestrict κ r j g) y)
            fun y hy ↦ by
              rw [Set.uIoc_of_le hr.le] at hy
              have hy_bd : |r - y| ≤ r := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
              rw [Real.norm_eq_abs, abs_mul]
              have hc1 : |Real.cosh (√(2 * lam) * (r - y))| ≤ Real.exp (|√(2 * lam)| * r) :=
                (abs_cosh_le_exp_abs _).trans (Real.exp_le_exp.mpr (by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy_bd (abs_nonneg _)))
              have hg1 : |starIExtend hr.le (starRestrict κ r j g) y| ≤ ‖g‖ :=
                (abs_starIExtend_le hr.le _ y).trans (by
                  rw [ContinuousMap.norm_le _ (norm_nonneg g)]; intro z; exact g.norm_coe_le_norm _)
              exact mul_le_mul hc1 hg1 (abs_nonneg _) (Real.exp_pos _).le
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos hr] at hM; exact hM
        have ht1 : |(2 * β * g (starArm j (starIZero hr.le)) / (β - 1)) *
              Real.cosh (√(2 * lam) * r)| ≤
            |2 * β / (β - 1)| * Real.exp (|√(2 * lam)| * r) * ‖g‖ := by
          rw [show 2 * β * g (starArm j (starIZero hr.le)) / (β - 1) =
              (2 * β / (β - 1)) * g (starArm j (starIZero hr.le)) by ring, abs_mul, abs_mul]
          calc |2 * β / (β - 1)| * |g (starArm j (starIZero hr.le))| * |Real.cosh (√(2 * lam) * r)|
              ≤ |2 * β / (β - 1)| * ‖g‖ * Real.exp (|√(2 * lam)| * r) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hg0 (abs_nonneg _)) hcosh (abs_nonneg _)
                  (by positivity)
            _ = |2 * β / (β - 1)| * Real.exp (|√(2 * lam)| * r) * ‖g‖ := by ring
        have ht2 : |2 * ∫ y in (0 : ℝ)..r, Real.cosh (√(2 * lam) * (r - y)) *
              starIExtend hr.le (starRestrict κ r j g) y| ≤
            2 * Real.exp (|√(2 * lam)| * r) * r * ‖g‖ := by
          rw [abs_mul, abs_of_pos two_pos]; nlinarith
        exact (abs_sub _ _).trans (by dsimp only [CD]; linarith)
      have hgr : |g (starArm j (starIEnd hr.le))| ≤ ‖g‖ := g.norm_coe_le_norm _
      rw [Real.norm_eq_abs, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : |q * (2 * lam * exaCHArm hr β lam g j r - 2 * g (starArm j (starIEnd hr.le)))| ≤
          |q| * (2 * |lam| * CH + 2) * ‖g‖ := by
        rw [abs_mul]
        have hin : |2 * lam * exaCHArm hr β lam g j r - 2 * g (starArm j (starIEnd hr.le))| ≤
            (2 * |lam| * CH + 2) * ‖g‖ := by
          have hlamH : |2 * lam * exaCHArm hr β lam g j r| ≤ 2 * |lam| * (CH * ‖g‖) := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
            exact mul_le_mul_of_nonneg_left hH_bd (by positivity)
          have h2g : |2 * g (starArm j (starIEnd hr.le))| ≤ 2 * ‖g‖ := by
            rw [abs_mul, abs_of_pos two_pos]; linarith
          exact (abs_sub _ _).trans (by linarith)
        calc |q| * |2 * lam * exaCHArm hr β lam g j r - 2 * g (starArm j (starIEnd hr.le))|
            ≤ |q| * ((2 * |lam| * CH + 2) * ‖g‖) := mul_le_mul_of_nonneg_left hin (abs_nonneg _)
          _ = |q| * (2 * |lam| * CH + 2) * ‖g‖ := by ring
      have h2 : |(1 - q) * exaCHArmDeriv hr β lam g j r| ≤ |1 - q| * CD * ‖g‖ := by
        rw [abs_mul]; calc |1 - q| * |exaCHArmDeriv hr β lam g j r|
            ≤ |1 - q| * (CD * ‖g‖) := mul_le_mul_of_nonneg_left hD_bd (abs_nonneg _)
          _ = |1 - q| * CD * ‖g‖ := by ring
      have h3 : |d * exaCHArm hr β lam g j r| ≤ |d| * CH * ‖g‖ := by
        rw [abs_mul]; calc |d| * |exaCHArm hr β lam g j r|
            ≤ |d| * (CH * ‖g‖) := mul_le_mul_of_nonneg_left hH_bd (abs_nonneg _)
          _ = |d| * CH * ‖g‖ := by ring
      have htri1 := abs_add_le
        (q * (2 * lam * exaCHArm hr β lam g j r - 2 * g (starArm j (starIEnd hr.le))) +
          (1 - q) * exaCHArmDeriv hr β lam g j r)
        (d * exaCHArm hr β lam g j r)
      have htri2 := abs_add_le
        (q * (2 * lam * exaCHArm hr β lam g j r - 2 * g (starArm j (starIEnd hr.le))))
        ((1 - q) * exaCHArmDeriv hr β lam g j r)
      dsimp only [C]; linarith)

/-- `exaCF_arm_H` computes `exaCF_arm hr q d j ⟨exaCH ..., _⟩`. -/
theorem exaCF_arm_H_eq {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) {lam : ℝ} (hlam : 0 < lam) (hβ_ne : β ≠ 1)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (g : C(StarGraph κ r, ℝ)) (j : Fin κ) :
    exaCF_arm_H κ hκ hr β q d lam j g =
      exaCF_arm hr q d j ⟨exaCH κ hκ hr β lam g,
        (exaCH_calculus hκ hr β α hlam hβ_ne hα_sum g).choose⟩ := by
  exact ((exaCH_calculus hκ hr β α hlam hβ_ne hα_sum g).choose_spec.2.2 q d j).symm

/-- Normalized unit-boundary exit-law profile `(u_λ^j)_k(x)` satisfying `F_k u_λ^j = δ_{j,k}` and
`d • u_λ^j = ℓ_λ^j` (`\eqref{exa3:5a}`). -/
def exaCUnitEllArm {κ : ℕ} (r β q d lam : ℝ) (α : Fin κ → ℝ) (j k : Fin κ) (x : ℝ) : ℝ :=
  let a₂₁ := exaCoefA21 q d r lam
  let a₂₂ := exaCoefA22 q d r lam
  let m := exaMLam β q d r lam
  (2 * Real.sinh (√(2 * lam) * x) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0) +
    (2 * √(2 * lam) * (a₂₁ * Real.exp (-√(2 * lam) * x) -
      a₂₂ * Real.exp (√(2 * lam) * x)) / (m * (a₂₁ - a₂₂) ^ 2)) * α j

/-- Normalized unit-boundary exit-law profile `u_λ^j : C(StarGraph κ r, ℝ)`. -/
def exaCUnitEll (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d lam : ℝ) (j : Fin κ) : C(StarGraph κ r, ℝ) :=
  starGlueMk hκ hr.le fun k ↦
    ⟨fun x ↦ exaCUnitEllArm r β q d lam α j k (x : ℝ), by
      dsimp only [exaCUnitEllArm]; fun_prop⟩

/-- Evaluation of `exaCUnitEll` along arm `k`. -/
@[simp]
theorem exaCUnitEll_apply_starArm (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d lam : ℝ) (j k : Fin κ) (x : Set.Icc (0 : ℝ) r) :
    exaCUnitEll κ hκ hr β α q d lam j (starArm k x) =
      exaCUnitEllArm r β q d lam α j k (x : ℝ) :=
  starGlueMk_starArm hκ hr.le _ (fun k₁ k₂ ↦ by
    simp [exaCUnitEllArm]) k x

/-- Exit law `ℓ_λ^j = d • u_λ^j : C(StarGraph κ r, ℝ)` from `\eqref{exa3:5a}`
(`konkusarchiv.tex`, l. 1162). -/
def exaCEll (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d lam : ℝ) (j : Fin κ) : C(StarGraph κ r, ℝ) :=
  d • exaCUnitEll κ hκ hr β α q d lam j

/-- Definitional unfolding of `exaCEll`. -/
theorem exaCEll_def (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d lam : ℝ) (j : Fin κ) :
    exaCEll κ hκ hr β α q d lam j = d • exaCUnitEll κ hκ hr β α q d lam j := rfl

/-- Evaluation of `exaCEll` along arm `k` (`\eqref{exa3:5a}`). -/
@[simp]
theorem exaCEll_apply_starArm (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d lam : ℝ) (j k : Fin κ) (x : Set.Icc (0 : ℝ) r) :
    exaCEll κ hκ hr β α q d lam j (starArm k x) =
      let a₂₁ := exaCoefA21 q d r lam
      let a₂₂ := exaCoefA22 q d r lam
      let m := exaMLam β q d r lam
      (2 * d * Real.sinh (√(2 * lam) * (x : ℝ)) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0) +
        (2 * d * √(2 * lam) * (a₂₁ * Real.exp (-√(2 * lam) * (x : ℝ)) -
          a₂₂ * Real.exp (√(2 * lam) * (x : ℝ))) / (m * (a₂₁ - a₂₂) ^ 2)) * α j := by
  dsimp only [exaCEll]
  rw [ContinuousMap.smul_apply, smul_eq_mul, exaCUnitEll_apply_starArm]
  dsimp only [exaCUnitEllArm]; ring

private lemma exaCUnitEll_calculus {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hα_sum : β + ∑ k : Fin κ, α k = 1) (j : Fin κ) :
    ∃ h_mem : exaCUnitEll κ hκ hr β α q d lam j ∈ exaC2Domain κ r hr,
      (∀ k : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
        starDeriv2 hr ⟨exaCUnitEll κ hκ hr β α q d lam j, h_mem⟩ (starArm k x) =
          2 * lam * exaCUnitEll κ hκ hr β α q d lam j (starArm k x)) ∧
      exaCF_center hr β α ⟨exaCUnitEll κ hκ hr β α q d lam j, h_mem⟩ = 0 ∧
      ∀ k : Fin κ, exaCF_arm hr q d k ⟨exaCUnitEll κ hκ hr β α q d lam j, h_mem⟩ =
        if k = j then 1 else 0 := by
  set s := √(2 * lam)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  set a₂₁ := exaCoefA21 q d r lam
  set a₂₂ := exaCoefA22 q d r lam
  set m := exaMLam β q d r lam
  have hdiff_ne : a₂₁ - a₂₂ ≠ 0 := (exaCoefA21_sub_exaCoefA22_pos hq hd hr hlam).ne'
  have hm_ne : m ≠ 0 := (exaMLam_pos hβ hq hd hr hlam).ne'
  let F : Fin κ → ℝ → ℝ := fun k x ↦ exaCUnitEllArm r β q d lam α j k x
  let F' : Fin κ → ℝ → ℝ := fun k x ↦
    (2 * s * Real.cosh (s * x) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0) +
      (2 * s * (-s * a₂₁ * Real.exp (-s * x) - s * a₂₂ * Real.exp (s * x)) /
        (m * (a₂₁ - a₂₂) ^ 2)) * α j
  let F'' : Fin κ → ℝ → ℝ := fun k x ↦ 2 * lam * F k x
  have h1 : ∀ k : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F k) (F' k x) x := fun k x _ ↦ by
    have hd_s : HasDerivAt (fun u : ℝ ↦ Real.sinh (s * u)) (s * Real.cosh (s * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sinh (s * x)).comp x ((hasDerivAt_id x).const_mul s)
    have hd_e1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-s * x)).comp x ((hasDerivAt_id x).const_mul (-s))
    have hd_e2 : HasDerivAt (fun u : ℝ ↦ Real.exp (s * u)) (s * Real.exp (s * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (s * x)).comp x ((hasDerivAt_id x).const_mul s)
    have ht1 : HasDerivAt (fun u : ℝ ↦ (2 * Real.sinh (s * u) / (a₂₁ - a₂₂)) *
          (if k = j then 1 else 0))
        ((2 * s * Real.cosh (s * x) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0)) x :=
      (((hd_s.const_mul 2).div_const (a₂₁ - a₂₂)).mul_const _).congr_deriv (by ring)
    have ht2 : HasDerivAt (fun u : ℝ ↦ (2 * s * (a₂₁ * Real.exp (-s * u) -
            a₂₂ * Real.exp (s * u)) / (m * (a₂₁ - a₂₂) ^ 2)) * α j)
        ((2 * s * (-s * a₂₁ * Real.exp (-s * x) - s * a₂₂ * Real.exp (s * x)) /
          (m * (a₂₁ - a₂₂) ^ 2)) * α j) x :=
      (((((hd_e1.const_mul a₂₁).sub (hd_e2.const_mul a₂₂)).const_mul (2 * s)).div_const
        (m * (a₂₁ - a₂₂) ^ 2)).mul_const _).congr_deriv (by ring)
    exact ht1.add ht2
  have h2 : ∀ k : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F' k) (F'' k x) x := fun k x _ ↦ by
    have hd_c : HasDerivAt (fun u : ℝ ↦ Real.cosh (s * u)) (s * Real.sinh (s * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_cosh (s * x)).comp x ((hasDerivAt_id x).const_mul s)
    have hd_e1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (-s * Real.exp (-s * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-s * x)).comp x ((hasDerivAt_id x).const_mul (-s))
    have hd_e2 : HasDerivAt (fun u : ℝ ↦ Real.exp (s * u)) (s * Real.exp (s * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (s * x)).comp x ((hasDerivAt_id x).const_mul s)
    have ht1 : HasDerivAt (fun u : ℝ ↦ (2 * s * Real.cosh (s * u) / (a₂₁ - a₂₂)) *
          (if k = j then 1 else 0))
        ((2 * s * (s * Real.sinh (s * x)) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0)) x :=
      (((hd_c.const_mul (2 * s)).div_const (a₂₁ - a₂₂)).mul_const _).congr_deriv (by ring)
    have ht2 : HasDerivAt (fun u : ℝ ↦ (2 * s * (-s * a₂₁ * Real.exp (-s * u) -
            s * a₂₂ * Real.exp (s * u)) / (m * (a₂₁ - a₂₂) ^ 2)) * α j)
        ((2 * s * (s ^ 2 * a₂₁ * Real.exp (-s * x) - s ^ 2 * a₂₂ * Real.exp (s * x)) /
          (m * (a₂₁ - a₂₂) ^ 2)) * α j) x :=
      (((((hd_e1.const_mul (-s * a₂₁)).sub (hd_e2.const_mul (s * a₂₂))).const_mul
        (2 * s)).div_const (m * (a₂₁ - a₂₂) ^ 2)).mul_const _).congr_deriv (by ring)
    refine (ht1.add ht2).congr_deriv ?_
    dsimp only [F'', F, exaCUnitEllArm]
    rw [show (2 * lam : ℝ) = s ^ 2 from hsq.symm, Real.sqrt_sq hs_pos.le]; ring
  obtain ⟨h_mem, hd2, hcent, harm⟩ := exaC2Domain_calculus_of_hasDerivAt hκ hr F F' F''
    (fun k x hx ↦ (exaCUnitEll_apply_starArm κ hκ hr β α q d lam j k ⟨x, hx⟩).symm)
    h1 h2 (fun k ↦ by dsimp only [F'', F, exaCUnitEllArm]; fun_prop)
    (fun k l ↦ by dsimp only [F'', F, exaCUnitEllArm]; simp)
  refine ⟨h_mem, fun k x ↦ ?_, ?_, fun k ↦ ?_⟩
  · rw [hd2 k x]; dsimp only [F'', F]; rw [exaCUnitEll_apply_starArm]
  · rw [hcent β α]
    have hsum : ∑ k : Fin κ, α k = 1 - β := by linarith
    have hF''0 : F'' ⟨0, hκ⟩ 0 =
        2 * lam * (2 * s * α j / (m * (a₂₁ - a₂₂))) := by
      dsimp only [F'', F, exaCUnitEllArm]
      simp only [mul_zero, Real.sinh_zero, zero_div, zero_mul, Real.exp_zero, mul_one, zero_add]
      change 2 * lam * (2 * s * (a₂₁ - a₂₂) / (m * (a₂₁ - a₂₂) ^ 2) * α j) =
        2 * lam * (2 * s * α j / (m * (a₂₁ - a₂₂)))
      field_simp [hm_ne, hdiff_ne]
    have hF'0 : ∀ k : Fin κ, F' k 0 =
        (2 * s / (a₂₁ - a₂₂)) * (if k = j then 1 else 0) -
          (4 * lam * (a₂₁ + a₂₂) / (m * (a₂₁ - a₂₂) ^ 2)) * α j := fun k ↦ by
      dsimp only [F']; simp only [mul_zero, Real.cosh_zero, mul_one, Real.exp_zero]
      rw [show (4 * lam : ℝ) = 2 * s ^ 2 from by rw [hsq]; ring]; ring
    rw [hF''0]; simp_rw [hF'0, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j) h),
      ← Finset.sum_mul, hsum]
    have hm_eq : m = 2 * β * lam + s * (1 - β) * ((a₂₁ + a₂₂) / (a₂₁ - a₂₂)) := rfl
    have hm_mul : 2 * β * lam * (a₂₁ - a₂₂) = m * (a₂₁ - a₂₂) - s * (1 - β) * (a₂₁ + a₂₂) := by
      rw [hm_eq]; field_simp [hdiff_ne]; ring
    field_simp [hm_ne, hdiff_ne]
    rw [mul_zero]
    linear_combination α j * (2 * s * hm_mul - 2 * (1 - β) * (a₂₁ + a₂₂) * hsq)
  · rw [harm q d k]
    dsimp only [F'', F', F, exaCUnitEllArm]
    have he2 : Real.exp (s * r) * Real.exp (-s * r) = 1 := by
      rw [← Real.exp_add, show s * r + -s * r = 0 by ring, Real.exp_zero]
    have ha₂₁_eq : (2 * lam * q + s * (1 - q) + d) * Real.exp (s * r) = a₂₁ := by
      dsimp only [s, a₂₁]; rw [exaCoefA21_def]; ring
    have ha₂₂_eq : (2 * lam * q - s * (1 - q) + d) * Real.exp (-s * r) = a₂₂ := by
      dsimp only [s, a₂₂]; rw [exaCoefA22_def]; ring
    have hbc_sinh : q * (2 * lam * (2 * Real.sinh (s * r))) +
        (1 - q) * (2 * s * Real.cosh (s * r)) + d * (2 * Real.sinh (s * r)) = a₂₁ - a₂₂ := by
      rw [Real.sinh_eq, Real.cosh_eq, ← neg_mul, ← ha₂₁_eq, ← ha₂₂_eq]; ring
    have hbc_exp : q * (2 * lam * (a₂₁ * Real.exp (-s * r) - a₂₂ * Real.exp (s * r))) +
        (1 - q) * (-s * a₂₁ * Real.exp (-s * r) - s * a₂₂ * Real.exp (s * r)) +
        d * (a₂₁ * Real.exp (-s * r) - a₂₂ * Real.exp (s * r)) = 0 := by
      calc _ = a₂₁ * ((2 * lam * q - s * (1 - q) + d) * Real.exp (-s * r)) -
            a₂₂ * ((2 * lam * q + s * (1 - q) + d) * Real.exp (s * r)) := by ring
        _ = a₂₁ * a₂₂ - a₂₂ * a₂₁ := by rw [ha₂₂_eq, ha₂₁_eq]
        _ = 0 := by ring
    have halg : q * (2 * lam * ((2 * Real.sinh (s * r) / (a₂₁ - a₂₂)) *
            (if k = j then (1 : ℝ) else 0) +
          (2 * s * (a₂₁ * Real.exp (-s * r) - a₂₂ * Real.exp (s * r)) /
            (m * (a₂₁ - a₂₂) ^ 2)) * α j)) +
        (1 - q) * ((2 * s * Real.cosh (s * r) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0) +
          (2 * s * (-s * a₂₁ * Real.exp (-s * r) - s * a₂₂ * Real.exp (s * r)) /
            (m * (a₂₁ - a₂₂) ^ 2)) * α j) +
        d * ((2 * Real.sinh (s * r) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0) +
          (2 * s * (a₂₁ * Real.exp (-s * r) - a₂₂ * Real.exp (s * r)) /
            (m * (a₂₁ - a₂₂) ^ 2)) * α j) =
        ((q * (2 * lam * (2 * Real.sinh (s * r))) + (1 - q) * (2 * s * Real.cosh (s * r)) +
          d * (2 * Real.sinh (s * r))) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0) +
        (2 * s / (m * (a₂₁ - a₂₂) ^ 2)) * α j *
          (q * (2 * lam * (a₂₁ * Real.exp (-s * r) - a₂₂ * Real.exp (s * r))) +
            (1 - q) * (-s * a₂₁ * Real.exp (-s * r) - s * a₂₂ * Real.exp (s * r)) +
            d * (a₂₁ * Real.exp (-s * r) - a₂₂ * Real.exp (s * r))) := by ring
    rw [halg, hbc_sinh, hbc_exp, div_self hdiff_ne, mul_zero, add_zero, one_mul]

/-- Calculus properties of the exit laws `exaCEll`: `exaCEll ∈ exaC2Domain`,
`(ℓ_λ^j)'' = 2 λ ℓ_λ^j`, `F ℓ_λ^j = 0` (`\eqref{exa3:6a}`), and `F_k ℓ_λ^j = d δ_{j,k}`. -/
theorem exaCEll_calculus {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hα_sum : β + ∑ k : Fin κ, α k = 1) (j : Fin κ) :
    ∃ h_mem : exaCEll κ hκ hr β α q d lam j ∈ exaC2Domain κ r hr,
      (∀ k : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
        starDeriv2 hr ⟨exaCEll κ hκ hr β α q d lam j, h_mem⟩ (starArm k x) =
          2 * lam * exaCEll κ hκ hr β α q d lam j (starArm k x)) ∧
      exaCF_center hr β α ⟨exaCEll κ hκ hr β α q d lam j, h_mem⟩ = 0 ∧
      ∀ k : Fin κ, exaCF_arm hr q d k ⟨exaCEll κ hκ hr β α q d lam j, h_mem⟩ =
        if k = j then d else 0 := by
  obtain ⟨h_u, hu2, huc, hua⟩ := exaCUnitEll_calculus hκ hr β α q d hlam hβ hq hd hα_sum j
  have h_mem : exaCEll κ hκ hr β α q d lam j ∈ exaC2Domain κ r hr :=
    (exaC2Domain κ r hr).smul_mem d h_u
  have heq : (⟨exaCEll κ hκ hr β α q d lam j, h_mem⟩ : exaC2Domain κ r hr) =
      d • ⟨exaCUnitEll κ hκ hr β α q d lam j, h_u⟩ := rfl
  refine ⟨h_mem, fun k x ↦ ?_, ?_, fun k ↦ ?_⟩
  · rw [heq, starDeriv2_smul hr d _, ContinuousMap.smul_apply, smul_eq_mul, hu2 k x]
    change d * (2 * lam * exaCUnitEll κ hκ hr β α q d lam j (starArm k x)) =
      2 * lam * (d • exaCUnitEll κ hκ hr β α q d lam j) (starArm k x)
    simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring
  · rw [heq, exaCF_center_smul, huc, mul_zero]
  · rw [heq, exaCF_arm_smul, hua k]; split_ifs <;> ring

/-- Explicit resolvent operator `exaCResolventOp` for `exaCGenerator` at `λ > 0`, implementing
`\eqref{exa3:7}` (`h_λ - ∑_j (F_j h_λ) u_λ^j`). -/
def exaCResolventOp (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d lam : ℝ) : C(StarGraph κ r, ℝ) →L[ℝ] C(StarGraph κ r, ℝ) :=
  exaCH κ hκ hr β lam -
    ∑ j : Fin κ, (exaCF_arm_H κ hκ hr β q d lam j).smulRight
      (exaCUnitEll κ hκ hr β α q d lam j)

/-- Pointwise evaluation of `exaCResolventOp`. -/
theorem exaCResolventOp_apply (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d lam : ℝ) (g : C(StarGraph κ r, ℝ)) (v : StarGraph κ r) :
    exaCResolventOp κ hκ hr β α q d lam g v =
      exaCH κ hκ hr β lam g v -
        ∑ j : Fin κ, exaCF_arm_H κ hκ hr β q d lam j g *
          exaCUnitEll κ hκ hr β α q d lam j v := by
  rw [exaCResolventOp]
  simp only [sub_apply, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousMap.sub_apply,
    ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]

/-- Global resolvent family `exaCResolvent` for `exaCGenerator` (extended by `0` for `λ ≤ 0`). -/
def exaCResolvent (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d lam : ℝ) : C(StarGraph κ r, ℝ) →L[ℝ] C(StarGraph κ r, ℝ) :=
  if 0 < lam then exaCResolventOp κ hκ hr β α q d lam else 0

@[simp]
theorem exaCResolvent_of_pos (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    exaCResolvent κ hκ hr β α q d lam = exaCResolventOp κ hκ hr β α q d lam :=
  ite_eq_left_iff.mpr fun h ↦ absurd hlam h

@[simp]
theorem exaCResolvent_of_nonpos (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    exaCResolvent κ hκ hr β α q d lam = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam)

/-- Zero extension of `f : C(StarGraph κ r, ℝ)` to `C(StarGraph κ r ⊕ Fin κ, ℝ)`. -/
def starSumExtendLeft (κ : ℕ) (r : ℝ) :
    C(StarGraph κ r, ℝ) →L[ℝ] C(StarGraph κ r ⊕ Fin κ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨Sum.elim f 0, f.continuous.sumElim continuous_const⟩
      map_add' := fun f₁ f₂ ↦ by ext z; cases z <;> simp
      map_smul' := fun c f ↦ by ext z; cases z <;> simp }
    1
    (fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      rintro (v | j)
      · exact f.norm_coe_le_norm v
      · simp [norm_nonneg])

@[simp]
theorem starSumExtendLeft_apply_inl (κ : ℕ) (r : ℝ) (f : C(StarGraph κ r, ℝ))
    (v : StarGraph κ r) : starSumExtendLeft κ r f (Sum.inl v) = f v := rfl

@[simp]
theorem starSumExtendLeft_apply_inr (κ : ℕ) (r : ℝ) (f : C(StarGraph κ r, ℝ)) (j : Fin κ) :
    starSumExtendLeft κ r f (Sum.inr j) = 0 := rfl

/-- Discrete boundary basis indicator on `StarGraph κ r ⊕ Fin κ`. -/
def starSumBasisRight (κ : ℕ) (r : ℝ) (j : Fin κ) :
    C(StarGraph κ r ⊕ Fin κ, ℝ) :=
  ⟨Sum.elim 0 (fun k ↦ if k = j then 1 else 0),
    continuous_const.sumElim continuous_of_discreteTopology⟩

@[simp]
private lemma starSumBasisRight_apply_inl (κ : ℕ) (r : ℝ) (j : Fin κ) (v : StarGraph κ r) :
    starSumBasisRight κ r j (Sum.inl v) = 0 := rfl

@[simp]
private lemma starSumBasisRight_apply_inr (κ : ℕ) (r : ℝ) (j k : Fin κ) :
    starSumBasisRight κ r j (Sum.inr k) = if k = j then 1 else 0 := rfl

/-- Explicit resolvent operator `exaCConcatResolventOp` for `exaCConcatGenerator` at `λ > 0`. -/
def exaCConcatResolventOp (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d : ℝ) (dtilde : Fin κ → ℝ) (lam : ℝ) :
    C(StarGraph κ r ⊕ Fin κ, ℝ) →L[ℝ] C(StarGraph κ r ⊕ Fin κ, ℝ) :=
  let resLeft : C(StarGraph κ r ⊕ Fin κ, ℝ) →L[ℝ] C(StarGraph κ r, ℝ) :=
    (exaCResolventOp κ hκ hr β α q d lam).comp (starSumRestrictLeft κ r) +
      ∑ j : Fin κ, ((dtilde j / lam) • ContinuousMap.evalCLM ℝ (Sum.inr j)).smulRight
        (exaCUnitEll κ hκ hr β α q d lam j)
  (starSumExtendLeft κ r).comp resLeft +
    ∑ j : Fin κ, (lam⁻¹ • ContinuousMap.evalCLM ℝ (Sum.inr j)).smulRight
      (starSumBasisRight κ r j)

/-- Evaluation of `exaCConcatResolventOp` on `Sum.inl v`. -/
theorem exaCConcatResolventOp_apply_inl (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) (dtilde : Fin κ → ℝ) (lam : ℝ)
    (g : C(StarGraph κ r ⊕ Fin κ, ℝ)) (v : StarGraph κ r) :
    exaCConcatResolventOp κ hκ hr β α q d dtilde lam g (Sum.inl v) =
      exaCResolventOp κ hκ hr β α q d lam (starSumRestrictLeft κ r g) v +
        ∑ j : Fin κ, dtilde j * (g (Sum.inr j) / lam) *
          exaCUnitEll κ hκ hr β α q d lam j v := by
  dsimp only [exaCConcatResolventOp]
  simp only [add_apply, ContinuousLinearMap.comp_apply, starSumExtendLeft_apply_inl,
    sum_apply, ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousMap.evalCLM_apply,
    ContinuousMap.smul_apply, smul_eq_mul, starSumBasisRight_apply_inl, mul_zero,
    Finset.sum_const_zero, add_zero]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Evaluation of `exaCConcatResolventOp` on `Sum.inr k`. -/
@[simp]
theorem exaCConcatResolventOp_apply_inr (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) (dtilde : Fin κ → ℝ) (lam : ℝ)
    (g : C(StarGraph κ r ⊕ Fin κ, ℝ)) (k : Fin κ) :
    exaCConcatResolventOp κ hκ hr β α q d dtilde lam g (Sum.inr k) = g (Sum.inr k) / lam := by
  dsimp only [exaCConcatResolventOp]
  simp only [add_apply, ContinuousMap.add_apply, ContinuousLinearMap.comp_apply,
    starSumExtendLeft_apply_inr, zero_add, sum_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousMap.evalCLM_apply,
    ContinuousMap.smul_apply, smul_eq_mul, starSumBasisRight_apply_inr]
  rw [Finset.sum_eq_single k]
  · simp [div_eq_mul_inv, mul_comm]
  · intro j _ hjk; simp [hjk.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Global resolvent family `exaCConcatResolvent` for `exaCConcatGenerator` (extended by `0` for
`λ ≤ 0`). -/
def exaCConcatResolvent (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (q d : ℝ) (dtilde : Fin κ → ℝ) (lam : ℝ) :
    C(StarGraph κ r ⊕ Fin κ, ℝ) →L[ℝ] C(StarGraph κ r ⊕ Fin κ, ℝ) :=
  if 0 < lam then exaCConcatResolventOp κ hκ hr β α q d dtilde lam else 0

@[simp]
theorem exaCConcatResolvent_of_pos (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) (dtilde : Fin κ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    exaCConcatResolvent κ hκ hr β α q d dtilde lam =
      exaCConcatResolventOp κ hκ hr β α q d dtilde lam :=
  ite_eq_left_iff.mpr fun h ↦ absurd hlam h

@[simp]
theorem exaCConcatResolvent_of_nonpos (κ : ℕ) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) (dtilde : Fin κ → ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    exaCConcatResolvent κ hκ hr β α q d dtilde lam = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam)

private lemma exaCResolvent_solve_aux {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r) (β : ℝ)
    (α : Fin κ → ℝ) (q d : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (g : C(StarGraph κ r, ℝ)) (t : Fin κ → ℝ) :
    let u : C(StarGraph κ r, ℝ) :=
      exaCResolventOp κ hκ hr β α q d lam g +
        ∑ j : Fin κ, t j • exaCUnitEll κ hκ hr β α q d lam j
    ∃ hu : u ∈ exaC2Domain κ r hr,
      exaCF_center hr β α ⟨u, hu⟩ = 0 ∧
      (∀ k : Fin κ, exaCF_arm hr q d k ⟨u, hu⟩ = t k) ∧
      (1 / 2 : ℝ) • starDeriv2 hr ⟨u, hu⟩ = lam • u - g := by
  intro u
  have hβ_ne : β ≠ 1 := hβ.2.ne
  obtain ⟨hH, hH2, hHc, _⟩ := exaCH_calculus hκ hr β α hlam hβ_ne hα_sum g
  have hu_ex : ∀ j : Fin κ, ∃ hj : exaCUnitEll κ hκ hr β α q d lam j ∈ exaC2Domain κ r hr,
      (∀ k : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
        starDeriv2 hr ⟨exaCUnitEll κ hκ hr β α q d lam j, hj⟩ (starArm k x) =
          2 * lam * exaCUnitEll κ hκ hr β α q d lam j (starArm k x)) ∧
      exaCF_center hr β α ⟨exaCUnitEll κ hκ hr β α q d lam j, hj⟩ = 0 ∧
      ∀ k : Fin κ, exaCF_arm hr q d k ⟨exaCUnitEll κ hκ hr β α q d lam j, hj⟩ =
        if k = j then 1 else 0 :=
    fun j ↦ exaCUnitEll_calculus hκ hr β α q d hlam hβ hq hd hα_sum j
  choose hU hU2 hUc hUa using hu_ex
  let c : Fin κ → ℝ := fun j ↦ t j - exaCF_arm_H κ hκ hr β q d lam j g
  have hu_eq : u = exaCH κ hκ hr β lam g +
      ∑ j : Fin κ, c j • exaCUnitEll κ hκ hr β α q d lam j := by
    ext v; dsimp only [u, c]
    simp only [ContinuousMap.add_apply, exaCResolventOp_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  let uDom : exaC2Domain κ r hr :=
    ⟨exaCH κ hκ hr β lam g, hH⟩ +
      ∑ j : Fin κ, c j • ⟨exaCUnitEll κ hκ hr β α q d lam j, hU j⟩
  have hu_mem : u ∈ exaC2Domain κ r hr := by
    rw [hu_eq]; simpa [uDom] using uDom.2
  have huDom_eq : (⟨u, hu_mem⟩ : exaC2Domain κ r hr) = uDom := by
    apply Subtype.ext
    change u = ((uDom : exaC2Domain κ r hr) : C(StarGraph κ r, ℝ))
    dsimp only [uDom]
    simp only [Submodule.coe_add, Submodule.coe_sum]
    exact hu_eq
  have hsum_add : ∀ (F : exaC2Domain κ r hr → ℝ)
      (_ : ∀ a b, F (a + b) = F a + F b) (_ : ∀ s a, F (s • a) = s * F a),
      F uDom = F ⟨exaCH κ hκ hr β lam g, hH⟩ +
        ∑ j : Fin κ, c j * F ⟨exaCUnitEll κ hκ hr β α q d lam j, hU j⟩ := by
    intro F hadd hsmul
    dsimp only [uDom]; rw [hadd]; congr 1
    induction (Finset.univ : Finset (Fin κ)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz : (0 : exaC2Domain κ r hr) = (0 : ℝ) • ⟨0, (exaC2Domain κ r hr).zero_mem⟩ := by
        simp
      rw [hz, hsmul, zero_mul]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, hadd, hsmul, Finset.sum_insert hj, ih]
  refine ⟨hu_mem, ?_, fun k ↦ ?_, ?_⟩
  · rw [huDom_eq, hsum_add (exaCF_center hr β α) (exaCF_center_add hr β α)
      (exaCF_center_smul hr β α), hHc, zero_add]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hUc j, mul_zero]
  · rw [huDom_eq, hsum_add (exaCF_arm hr q d k) (exaCF_arm_add hr q d k)
      (exaCF_arm_smul hr q d k), ← exaCF_arm_H_eq hκ hr β α q d hlam hβ_ne hα_sum g k]
    have hsum_k : ∑ j : Fin κ, c j *
        exaCF_arm hr q d k ⟨exaCUnitEll κ hκ hr β α q d lam j, hU j⟩ = c k := by
      rw [Finset.sum_eq_single k]
      · rw [hUa k k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      · intro j _ hjk; rw [hUa j k, ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hjk)),
          mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum_k]; dsimp only [c]; ring
  · have hder_sum : starDeriv2 hr uDom =
        starDeriv2 hr ⟨exaCH κ hκ hr β lam g, hH⟩ +
          ∑ j : Fin κ, c j • starDeriv2 hr ⟨exaCUnitEll κ hκ hr β α q d lam j, hU j⟩ := by
      dsimp only [uDom]; rw [starDeriv2_add]; congr 1
      induction (Finset.univ : Finset (Fin κ)) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have hz : (0 : exaC2Domain κ r hr) = (0 : ℝ) • ⟨0, (exaC2Domain κ r hr).zero_mem⟩ := by
          simp
        rw [hz, starDeriv2_smul, zero_smul]
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj, starDeriv2_add, starDeriv2_smul, Finset.sum_insert hj, ih]
    ext ⟨v, ⟨k, x⟩, hv⟩
    have hv' : (⟨v, ⟨k, x⟩, hv⟩ : StarGraph κ r) = starArm k x := Subtype.ext hv.symm
    rw [hv', ContinuousMap.smul_apply, smul_eq_mul, huDom_eq, hder_sum, ContinuousMap.add_apply,
      ContinuousMap.coe_sum, Finset.sum_apply, hH2 k x]
    have hsum_half : (∑ j : Fin κ, c j * (2 * lam *
          exaCUnitEll κ hκ hr β α q d lam j (starArm k x))) =
        2 * lam * ∑ j : Fin κ, c j * exaCUnitEll κ hκ hr β α q d lam j (starArm k x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at hsum_half ⊢
    simp_rw [hU2 _ k x]
    rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, hu_eq,
      ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply]
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [hsum_half]; ring

private lemma isResolventAt_of_right_inv {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hpmp : PositiveMaximumPrinciple A)
    {lam : ℝ} (hlam : 0 < lam) {R : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hmem : ∀ g, R g ∈ A.domain)
    (hright : ∀ g, lam • R g - A ⟨R g, hmem g⟩ = g) : LinearPMap.IsResolventAt A lam R :=
  ⟨hmem, hright, fun f ↦ by
    let lhs : A.domain := ⟨R (lam • (f : C(S, ℝ)) - A f), hmem _⟩
    have hsub : lam • (lhs : C(S, ℝ)) - A lhs = lam • (f : C(S, ℝ)) - A f := hright _
    exact congrArg Subtype.val ((hpmp.isDissipative.smul_sub_injective hlam) hsub)⟩

/-- `exaCResolventOp` satisfies `LinearPMap.IsResolventAt` for `exaCGenerator`. -/
theorem isResolventAt_exaCGenerator {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d lam : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) (hlam : 0 < lam) :
    LinearPMap.IsResolventAt (exaCGenerator κ r hr β α q d) lam
      (exaCResolventOp κ hκ hr β α q d lam) := by
  have hmem : ∀ g, exaCResolventOp κ hκ hr β α q d lam g ∈
      (exaCGenerator κ r hr β α q d).domain := fun g ↦ by
    have hu0 : exaCResolventOp κ hκ hr β α q d lam g +
        ∑ j : Fin κ, (0 : Fin κ → ℝ) j • exaCUnitEll κ hκ hr β α q d lam j =
        exaCResolventOp κ hκ hr β α q d lam g := by simp
    have h := exaCResolvent_solve_aux hκ hr β α q d hlam hβ hq hd hα_sum g 0
    rw [hu0] at h
    exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  refine isResolventAt_of_right_inv
    (positiveMaximumPrinciple_exaCGenerator hr β α q d hβ hα_nn hα_sum hq hd)
    hlam hmem fun g ↦ ?_
  have hu0 : exaCResolventOp κ hκ hr β α q d lam g +
      ∑ j : Fin κ, (0 : Fin κ → ℝ) j • exaCUnitEll κ hκ hr β α q d lam j =
      exaCResolventOp κ hκ hr β α q d lam g := by simp
  have h := exaCResolvent_solve_aux hκ hr β α q d hlam hβ hq hd hα_sum g 0
  rw [hu0] at h
  have hder := h.choose_spec.2.2
  rw [exaCGenerator_apply, show (⟨exaCResolventOp κ hκ hr β α q d lam g,
      (mem_exaCDomain_iff.mp (hmem g)).1⟩ : exaC2Domain κ r hr) =
    ⟨_, h.choose⟩ from rfl, hder]
  abel

private lemma starSumRestrictLeft_exaCConcatResolventOp {κ : ℕ} (hκ : 0 < κ) {r : ℝ}
    (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ) (q d : ℝ) (dtilde : Fin κ → ℝ) (lam : ℝ)
    (g : C(StarGraph κ r ⊕ Fin κ, ℝ)) :
    starSumRestrictLeft κ r (exaCConcatResolventOp κ hκ hr β α q d dtilde lam g) =
      exaCResolventOp κ hκ hr β α q d lam (starSumRestrictLeft κ r g) +
        ∑ j : Fin κ, (dtilde j * (g (Sum.inr j) / lam)) •
          exaCUnitEll κ hκ hr β α q d lam j := by
  ext v; rw [starSumRestrictLeft_apply, exaCConcatResolventOp_apply_inl, ContinuousMap.add_apply,
    ContinuousMap.coe_sum, Finset.sum_apply]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]

/-- `exaCConcatResolventOp` satisfies `LinearPMap.IsResolventAt` for `exaCConcatGenerator`. -/
theorem isResolventAt_exaCConcatGenerator {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} {dtilde : Fin κ → ℝ} {lam : ℝ}
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ j : Fin κ, 0 ≤ α j)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hdt : ∀ j : Fin κ, dtilde j ∈ Set.Icc (0 : ℝ) d) (hlam : 0 < lam) :
    LinearPMap.IsResolventAt (exaCConcatGenerator κ r hr β α q d dtilde) lam
      (exaCConcatResolventOp κ hκ hr β α q d dtilde lam) := by
  have hd : 0 ≤ d := (hdt ⟨0, hκ⟩).1.trans (hdt ⟨0, hκ⟩).2
  have hmem : ∀ g, exaCConcatResolventOp κ hκ hr β α q d dtilde lam g ∈
      (exaCConcatGenerator κ r hr β α q d dtilde).domain := fun g ↦ by
    have h := exaCResolvent_solve_aux hκ hr β α q d hlam hβ hq hd hα_sum
      (starSumRestrictLeft κ r g) (fun j ↦ dtilde j * (g (Sum.inr j) / lam))
    rw [exaCConcatGenerator_domain, mem_exaCConcatDomain_iff,
      starSumRestrictLeft_exaCConcatResolventOp]
    refine ⟨h.choose, h.choose_spec.1, fun j ↦ ?_⟩
    rw [exaCConcatResolventOp_apply_inr]; exact h.choose_spec.2.1 j
  refine isResolventAt_of_right_inv
    (positiveMaximumPrinciple_exaCConcatGenerator hr β α q d dtilde hβ hα_nn hα_sum hq hdt)
    hlam hmem fun g ↦ ?_
  have h := exaCResolvent_solve_aux hκ hr β α q d hlam hβ hq hd hα_sum
    (starSumRestrictLeft κ r g) (fun j ↦ dtilde j * (g (Sum.inr j) / lam))
  ext (v | k)
  · rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      exaCConcatGenerator_apply_inl]
    have hres_eq : starSumRestrictLeft κ r (exaCConcatResolventOp κ hκ hr β α q d dtilde lam g) =
        exaCResolventOp κ hκ hr β α q d lam (starSumRestrictLeft κ r g) +
          ∑ j : Fin κ, (dtilde j * (g (Sum.inr j) / lam)) •
            exaCUnitEll κ hκ hr β α q d lam j :=
      starSumRestrictLeft_exaCConcatResolventOp hκ hr β α q d dtilde lam g
    have hder := congrArg (fun f : C(StarGraph κ r, ℝ) ↦ f v) h.choose_spec.2.2
    rw [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul] at hder
    have hs_eq : (⟨starSumRestrictLeft κ r (exaCConcatResolventOp κ hκ hr β α q d dtilde lam g),
        (mem_exaCConcatDomain_iff.mp (hmem g)).1⟩ : exaC2Domain κ r hr) =
        ⟨_, h.choose⟩ := Subtype.ext hres_eq
    rw [hs_eq, hder, ← starSumRestrictLeft_apply κ r _ v, hres_eq,
      starSumRestrictLeft_apply]
    ring
  · simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      exaCConcatResolventOp_apply_inr, exaCConcatGenerator_apply_inr, sub_zero]
    exact mul_div_cancel₀ _ hlam.ne'

/-- `exaCGenerator` is a Feller generator on `C(StarGraph κ r, ℝ)`. -/
theorem isFellerGeneratorC_exaCGenerator {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) :
    IsFellerGeneratorC (exaCGenerator κ r hr β α q d) :=
  isFellerGeneratorC_of_one_range (dense_exaCDomain hr β α q d hβ hq hd hα_sum)
    (positiveMaximumPrinciple_exaCGenerator hr β α q d hβ hα_nn hα_sum hq hd) one_pos
    (isResolventAt_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd one_pos).smul_sub_surjective

/-- `exaCConcatGenerator` is a Feller generator on `C(StarGraph κ r ⊕ Fin κ, ℝ)`. -/
theorem isFellerGeneratorC_exaCConcatGenerator {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} {dtilde : Fin κ → ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hdt : ∀ j : Fin κ, dtilde j ∈ Set.Icc (0 : ℝ) d) :
    IsFellerGeneratorC (exaCConcatGenerator κ r hr β α q d dtilde) :=
  have hd : 0 ≤ d := (hdt ⟨0, hκ⟩).1.trans (hdt ⟨0, hκ⟩).2
  isFellerGeneratorC_of_one_range
    (dense_exaCConcatDomain hr β α q d dtilde hβ hq hd hα_sum)
    (positiveMaximumPrinciple_exaCConcatGenerator hr β α q d dtilde hβ hα_nn hα_sum hq hdt)
    one_pos
    (isResolventAt_exaCConcatGenerator hκ hr hβ hα_nn hα_sum hq hdt one_pos).smul_sub_surjective

private lemma existsUnique_fellerSemigroupC_of_generator_star {S : Type*} [TopologicalSpace S]
    [CompactSpace S] {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hgen : IsFellerGeneratorC A)
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hnonpos : ∀ lam ≤ 0, R lam = 0)
    (hresAt : ∀ lam : ℝ, 0 < lam → LinearPMap.IsResolventAt A lam (R lam)) :
    IsFellerResolvent R ∧ ∃! T : ContractionSemigroup C(S, ℝ),
      IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator = A ∧
      T.resolventFun = R := by
  obtain ⟨T, hT, hTgen⟩ := hgen.exists_isFellerSemigroupC
  have hTres : T.resolventFun = R := by
    ext lam f x; rcases le_or_gt lam 0 with hlam | hlam
    · rw [T.resolventFun_of_nonpos hlam, hnonpos lam hlam]
    · rw [T.resolventFun_of_pos hlam, ← T.generator_resolvent_eq hlam, hTgen,
        LinearPMap.resolvent_eq_of_isResolventAt (hresAt lam hlam)]
  have hR : IsFellerResolvent R := hTres ▸ IsFellerResolvent.of_semigroup hT
  refine ⟨hR, T, ⟨hT, hTgen, hTres⟩, fun T' ⟨hT', hT'gen, _⟩ ↦ ?_⟩
  obtain ⟨_, -, huniq⟩ := (IsFellerResolvent.existsUnique_isFellerSemigroupC hR)
  have h1 := huniq T' ⟨hT', fun lam hlam ↦ by
    rw [T'.resolventFun_of_pos hlam, ← T'.generator_resolvent_eq hlam, hT'gen, ← hTgen,
      T.generator_resolvent_eq hlam, ← T.resolventFun_of_pos hlam, hTres]⟩
  have h2 := huniq T ⟨hT, fun lam _ ↦ by rw [hTres]⟩
  exact h1.trans h2.symm

/-- Existence and uniqueness of the Feller contraction semigroup generated by `exaCGenerator`. -/
theorem existsUnique_fellerSemigroupC_exaCGenerator {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_nn : ∀ j : Fin κ, 0 ≤ α j) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) :
    IsFellerResolvent (exaCResolvent κ hκ hr β α q d) ∧
      ∃! T : ContractionSemigroup C(StarGraph κ r, ℝ),
        IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator =
          exaCGenerator κ r hr β α q d ∧ T.resolventFun = exaCResolvent κ hκ hr β α q d :=
  existsUnique_fellerSemigroupC_of_generator_star
    (isFellerGeneratorC_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd)
    (fun _ h ↦ exaCResolvent_of_nonpos κ hκ hr β α q d h)
    (fun _ h ↦ (exaCResolvent_of_pos κ hκ hr β α q d h).symm ▸
      isResolventAt_exaCGenerator hκ hr hβ hα_nn hα_sum hq hd h)

/-- Existence and uniqueness of the Feller contraction semigroup generated by
`exaCConcatGenerator`. -/
theorem existsUnique_fellerSemigroupC_exaCConcatGenerator {κ : ℕ} (hκ : 0 < κ) {r : ℝ}
    (hr : 0 < r) {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} {dtilde : Fin κ → ℝ}
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hα_nn : ∀ j : Fin κ, 0 ≤ α j)
    (hα_sum : β + ∑ j : Fin κ, α j = 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hdt : ∀ j : Fin κ, dtilde j ∈ Set.Icc (0 : ℝ) d) :
    IsFellerResolvent (exaCConcatResolvent κ hκ hr β α q d dtilde) ∧
      ∃! T : ContractionSemigroup C(StarGraph κ r ⊕ Fin κ, ℝ),
        IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator =
          exaCConcatGenerator κ r hr β α q d dtilde ∧
          T.resolventFun = exaCConcatResolvent κ hκ hr β α q d dtilde :=
  existsUnique_fellerSemigroupC_of_generator_star
    (isFellerGeneratorC_exaCConcatGenerator hκ hr hβ hα_nn hα_sum hq hdt)
    (fun _ h ↦ exaCConcatResolvent_of_nonpos κ hκ hr β α q d dtilde h)
    (fun _ h ↦ (exaCConcatResolvent_of_pos κ hκ hr β α q d dtilde h).symm ▸
      isResolventAt_exaCConcatGenerator hκ hr hβ hα_nn hα_sum hq hdt h)

/-- Repaired system solution `\eqref{exa3:2}`, `\eqref{exa3:3a}`, `\eqref{exa3:4}`, and
`\eqref{exa3:5aa}` (omitting the spurious `(2 β / m_λ) g(0)` term from the source) for
`f = exaCConcatResolventOp g`. -/
theorem exaCConcatResolventOp_eq_system {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d : ℝ} {dtilde : Fin κ → ℝ} {lam : ℝ}
    (hβ : β ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d)
    (hlam : 0 < lam) (g : C(StarGraph κ r ⊕ Fin κ, ℝ)) :
    let f := exaCConcatResolventOp κ hκ hr β α q d dtilde lam g
    let s := √(2 * lam)
    let a₂₁ := exaCoefA21 q d r lam
    let a₂₂ := exaCoefA22 q d r lam
    let m := exaMLam β q d r lam
    let f₀ := (2 * s / (m * (a₂₁ - a₂₂))) *
      ∑ j : Fin κ, α j * (dtilde j * f (Sum.inr j) -
        exaCF_arm_H κ hκ hr β q d lam j (starSumRestrictLeft κ r g))
    let D : Fin κ → ℝ := fun j ↦
      (dtilde j * f (Sum.inr j) -
        exaCF_arm_H κ hκ hr β q d lam j (starSumRestrictLeft κ r g) - a₂₁ * f₀) / (a₂₂ - a₂₁)
    let C : Fin κ → ℝ := fun j ↦ f₀ - D j
    f (Sum.inl (starOrigin hκ hr.le)) = f₀ ∧
      ∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
        f (Sum.inl (starArm j x)) = C j * Real.exp (s * (x : ℝ)) +
          D j * Real.exp (-s * (x : ℝ)) +
          exaCHArm hr β lam (starSumRestrictLeft κ r g) j (x : ℝ) := by
  intro f s a₂₁ a₂₂ m f₀ D C
  have hdiff_ne : a₂₁ - a₂₂ ≠ 0 := (exaCoefA21_sub_exaCoefA22_pos hq hd hr hlam).ne'
  have hdiff_neg : a₂₂ - a₂₁ ≠ 0 := fun h ↦ hdiff_ne (by linarith)
  have hm_ne : m ≠ 0 := (exaMLam_pos hβ hq hd hr hlam).ne'
  have hsum_val : ∀ k : Fin κ, ∀ x : ℝ,
      (∑ j : Fin κ, (dtilde j * (g (Sum.inr j) / lam) -
          exaCF_arm_H κ hκ hr β q d lam j (starSumRestrictLeft κ r g)) *
        exaCUnitEllArm r β q d lam α j k x) =
      C k * Real.exp (s * x) + D k * Real.exp (-s * x) := by
    intro k x
    set rhs : Fin κ → ℝ := fun j ↦
      dtilde j * f (Sum.inr j) - exaCF_arm_H κ hκ hr β q d lam j (starSumRestrictLeft κ r g)
    have hrhs : ∀ j : Fin κ, dtilde j * (g (Sum.inr j) / lam) -
        exaCF_arm_H κ hκ hr β q d lam j (starSumRestrictLeft κ r g) = rhs j := fun j ↦ by
      dsimp only [rhs, f]; rw [exaCConcatResolventOp_apply_inr]
    simp_rw [hrhs, exaCUnitEllArm, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ j : Fin κ, rhs j * ((2 * Real.sinh (s * x) / (a₂₁ - a₂₂)) *
          (if k = j then 1 else 0))) =
        rhs k * (2 * Real.sinh (s * x) / (a₂₁ - a₂₂)) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h2 : (∑ j : Fin κ, rhs j * ((2 * s * (a₂₁ * Real.exp (-s * x) -
          a₂₂ * Real.exp (s * x)) / (m * (a₂₁ - a₂₂) ^ 2)) * α j)) =
        (a₂₁ * Real.exp (-s * x) - a₂₂ * Real.exp (s * x)) / (a₂₁ - a₂₂) * f₀ := by
      have hfactor : (∑ j : Fin κ, rhs j * ((2 * s * (a₂₁ * Real.exp (-s * x) -
            a₂₂ * Real.exp (s * x)) / (m * (a₂₁ - a₂₂) ^ 2)) * α j)) =
          ((a₂₁ * Real.exp (-s * x) - a₂₂ * Real.exp (s * x)) / (a₂₁ - a₂₂)) *
            ((2 * s / (m * (a₂₁ - a₂₂))) * ∑ j : Fin κ, α j * rhs j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by field_simp [hdiff_ne, hm_ne]
      exact hfactor
    rw [h1, h2, Real.sinh_eq]
    dsimp only [C, D, rhs]; field_simp [hdiff_ne, hdiff_neg]; ring
  refine ⟨?_, fun j x ↦ ?_⟩
  · rw [← starArm_zero hκ hr.le ⟨0, hκ⟩]
    dsimp only [f]
    rw [exaCConcatResolventOp_apply_inl, exaCResolventOp_apply, exaCH_apply_starArm,
      starIZero_coe, exaCHArm_zero, zero_sub]
    simp_rw [exaCUnitEll_apply_starArm, starIZero_coe]
    have hlin : -∑ j : Fin κ, exaCF_arm_H κ hκ hr β q d lam j (starSumRestrictLeft κ r g) *
          exaCUnitEllArm r β q d lam α j ⟨0, hκ⟩ 0 +
        ∑ j : Fin κ, dtilde j * (g (Sum.inr j) / lam) *
          exaCUnitEllArm r β q d lam α j ⟨0, hκ⟩ 0 =
        ∑ j : Fin κ, (dtilde j * (g (Sum.inr j) / lam) -
          exaCF_arm_H κ hκ hr β q d lam j (starSumRestrictLeft κ r g)) *
          exaCUnitEllArm r β q d lam α j ⟨0, hκ⟩ 0 := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlin, hsum_val ⟨0, hκ⟩ 0]
    simp only [mul_zero, Real.exp_zero, mul_one]
    dsimp only [C]; ring
  · dsimp only [f]
    rw [exaCConcatResolventOp_apply_inl, exaCResolventOp_apply, exaCH_apply_starArm]
    simp_rw [exaCUnitEll_apply_starArm]
    have hlin : (exaCHArm hr β lam (starSumRestrictLeft κ r g) j (x : ℝ) -
          ∑ k : Fin κ, exaCF_arm_H κ hκ hr β q d lam k (starSumRestrictLeft κ r g) *
            exaCUnitEllArm r β q d lam α k j (x : ℝ)) +
        ∑ k : Fin κ, dtilde k * (g (Sum.inr k) / lam) *
          exaCUnitEllArm r β q d lam α k j (x : ℝ) =
        (∑ k : Fin κ, (dtilde k * (g (Sum.inr k) / lam) -
          exaCF_arm_H κ hκ hr β q d lam k (starSumRestrictLeft κ r g)) *
          exaCUnitEllArm r β q d lam α k j (x : ℝ)) +
        exaCHArm hr β lam (starSumRestrictLeft κ r g) j (x : ℝ) := by
      rw [sub_eq_add_neg, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      rw [add_comm (exaCHArm hr β lam (starSumRestrictLeft κ r g) j (x : ℝ))]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlin, hsum_val j (x : ℝ)]

/-- **Erratum counterexample for `\eqref{exa3:5}` and `\eqref{exa3:5aa}`** (`konkusarchiv.tex`,
ll. 1142, 1150): for any `β ∈ (0, 1)`, `q ∈ [0, 1]`, `d ≥ 0`, `r > 0`, `λ > 0`, and `g ≡ 1`,
inserting the source's extra `(2 β / m_λ) g(0)` term into `\eqref{exa3:5aa}` produces coefficients
`C_j^{src}, D_j^{src}` whose function `f^{src}` fails the center condition `F f^{src} = 0`
(specifically `exaCF_center hr β α f^{src} = 2 β ≠ 0`). -/
theorem exa3_5aa_erratum_ne {κ : ℕ} (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {β : ℝ} {α : Fin κ → ℝ} {q d lam : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 0 ≤ d) (hα_sum : β + ∑ j : Fin κ, α j = 1)
    (hlam : 0 < lam) :
    let g : C(StarGraph κ r, ℝ) := 1
    let s := √(2 * lam)
    let a₂₁ := exaCoefA21 q d r lam
    let a₂₂ := exaCoefA22 q d r lam
    let m := exaMLam β q d r lam
    let f₀_true := -(2 * s / (m * (a₂₁ - a₂₂))) *
      ∑ j : Fin κ, α j * exaCF_arm_H κ hκ hr β q d lam j g
    let f₀_src := 2 * β / m + f₀_true
    let D_src : Fin κ → ℝ := fun j ↦
      (-exaCF_arm_H κ hκ hr β q d lam j g - a₂₁ * f₀_src) / (a₂₂ - a₂₁)
    let C_src : Fin κ → ℝ := fun j ↦ f₀_src - D_src j
    let F_src : Fin κ → ℝ → ℝ := fun j x ↦
      C_src j * Real.exp (s * x) + D_src j * Real.exp (-s * x) + exaCHArm hr β lam g j x
    let f_src : C(StarGraph κ r, ℝ) := starGlueMk hκ hr.le fun j ↦
      ⟨fun x ↦ F_src j (x : ℝ),
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))) |>.add
          (continuous_exaCHArm hr β lam g j)).comp continuous_subtype_val⟩
    ∃ hf_mem : f_src ∈ exaC2Domain κ r hr,
      exaCF_center hr β α ⟨f_src, hf_mem⟩ = 2 * β ∧ exaCF_center hr β α ⟨f_src, hf_mem⟩ ≠ 0 := by
  intro g s a₂₁ a₂₂ m f₀_true f₀_src D_src C_src F_src f_src
  have hβ : β ∈ Set.Ico (0 : ℝ) 1 := ⟨hβ_pos.le, hβ_lt⟩
  have hdiff_ne : a₂₁ - a₂₂ ≠ 0 := (exaCoefA21_sub_exaCoefA22_pos hq hd hr hlam).ne'
  have hdiff_neg : a₂₂ - a₂₁ ≠ 0 := fun h ↦ hdiff_ne (by linarith)
  have hm_ne : m ≠ 0 := (exaMLam_pos hβ hq hd hr hlam).ne'
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hF0 : ∀ j : Fin κ, F_src j 0 = f₀_src := fun j ↦ by
    dsimp only [F_src, C_src]; simp only [mul_zero, Real.exp_zero, mul_one, exaCHArm_zero, add_zero]
    ring
  have hf_cont : ∀ j : Fin κ, Continuous (F_src j) := fun j ↦
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))) |>.add (continuous_exaCHArm hr β lam g j)
  let f_src' : C(StarGraph κ r, ℝ) := starGlueMk hκ hr.le fun j ↦
    ⟨fun x ↦ F_src j (x : ℝ), (hf_cont j).comp continuous_subtype_val⟩
  have hf_eq : f_src = f_src' := rfl
  let F_src' : Fin κ → ℝ → ℝ := fun j x ↦
    s * C_src j * Real.exp (s * x) - s * D_src j * Real.exp (-s * x) +
      exaCHArmDeriv hr β lam g j x
  let F_src'' : Fin κ → ℝ → ℝ := fun j x ↦
    2 * lam * F_src j x - 2 * starIExtend hr.le (starRestrict κ r j g) x
  have hsq : s ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  have h1 : ∀ j : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F_src j) (F_src' j x) x :=
    fun j x _ ↦ by
      have h1a := (((hasDerivAt_id x).const_mul s).exp.const_mul (C_src j)).congr_deriv
        (show C_src j * (Real.exp (s * x) * (s * 1)) = s * C_src j * Real.exp (s * x) by ring)
      have h1b := (((hasDerivAt_id x).const_mul (-s)).exp.const_mul (D_src j)).congr_deriv
        (show D_src j * (Real.exp (-s * x) * (-s * 1)) =
          -(s * D_src j * Real.exp (-s * x)) by ring)
      exact ((h1a.add h1b).add (exaCHArm_hasDerivAt hr β hlam g j x).1).congr_deriv (by ring)
  have h2 : ∀ j : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F_src' j) (F_src'' j x) x :=
    fun j x _ ↦ by
      have h2a := (((hasDerivAt_id x).const_mul s).exp.const_mul (s * C_src j)).congr_deriv
        (show s * C_src j * (Real.exp (s * x) * (s * 1)) =
          s ^ 2 * (C_src j * Real.exp (s * x)) by ring)
      have h2b := (((hasDerivAt_id x).const_mul (-s)).exp.const_mul (s * D_src j)).congr_deriv
        (show s * D_src j * (Real.exp (-s * x) * (-s * 1)) =
          -(s ^ 2 * (D_src j * Real.exp (-s * x))) by ring)
      refine ((h2a.sub h2b).add (exaCHArm_hasDerivAt hr β hlam g j x).2).congr_deriv ?_
      dsimp only [F_src'', F_src]; rw [← hsq]; ring
  obtain ⟨hf_mem, _, hcent, _⟩ := exaC2Domain_calculus_of_hasDerivAt hκ hr F_src F_src' F_src''
    (f := f_src)
    (fun j x hx ↦ by
      have hgl := @starGlueMk_starArm κ r hκ hr.le
        (fun j ↦ ⟨fun x ↦ F_src j (x : ℝ), (hf_cont j).comp continuous_subtype_val⟩)
        (fun j₁ j₂ ↦ by simp only [starIZero_coe, ContinuousMap.coe_mk, hF0]) j ⟨x, hx⟩
      exact hgl.symm)
    h1 h2
    (fun j ↦ ((continuous_const.mul (hf_cont j)).sub
      (continuous_const.mul (continuous_starIExtend hr.le _))).continuousOn)
    (fun j k ↦ by
      dsimp only [F_src'']; rw [hF0 j, hF0 k]
      simp [starIExtend_of_mem hr.le _ (left_mem_Icc.mpr hr.le), g])
  have hval : exaCF_center hr β α ⟨f_src, hf_mem⟩ = 2 * β := by
    rw [hcent β α]
    have hg0 : ∀ j : Fin κ, g (starArm j (starIZero hr.le)) = 1 := fun _ ↦ rfl
    have hF''0 : F_src'' ⟨0, hκ⟩ 0 = 2 * lam * f₀_src - 2 := by
      dsimp only [F_src'']; rw [hF0 ⟨0, hκ⟩]
      simp [starIExtend_of_mem hr.le _ (left_mem_Icc.mpr hr.le), g]
    have hF'0 : ∀ j : Fin κ, F_src' j 0 = s * (f₀_src - 2 * D_src j) + 2 * β / (β - 1) :=
      fun j ↦ by
        dsimp only [F_src']; rw [exaCHArmDeriv_zero, hg0 j]
        simp only [mul_zero, Real.exp_zero, mul_one]; dsimp only [C_src]; ring
    have hsum : ∑ j : Fin κ, α j = 1 - β := by linarith
    have hsum_D : ∑ j : Fin κ, α j * D_src j =
        (-∑ j : Fin κ, α j * exaCF_arm_H κ hκ hr β q d lam j g - a₂₁ * (1 - β) * f₀_src) /
          (a₂₂ - a₂₁) := by
      dsimp only [D_src]
      simp_rw [mul_div_assoc', ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_neg,
        Finset.sum_neg_distrib, ← Finset.sum_mul, hsum]; ring
    have hm_eq : m = 2 * β * lam + s * (1 - β) * ((a₂₁ + a₂₂) / (a₂₁ - a₂₂)) := rfl
    have hm_mul : 2 * β * lam - s * (1 - β) + 2 * s * a₂₁ * (1 - β) / (a₂₁ - a₂₂) = m := by
      rw [hm_eq]; field_simp [hdiff_ne]; ring
    have hsum_F'0 : ∑ j : Fin κ, α j * F_src' j 0 =
        s * (1 - β) * f₀_src - 2 * s * ∑ j : Fin κ, α j * D_src j +
          (1 - β) * (2 * β / (β - 1)) := by
      calc ∑ j : Fin κ, α j * F_src' j 0
          = ∑ j : Fin κ, (α j * (s * f₀_src) - α j * (2 * s) * D_src j +
              α j * (2 * β / (β - 1))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hF'0]; ring
        _ = (∑ j : Fin κ, α j) * (s * f₀_src) -
              (2 * s) * ∑ j : Fin κ, α j * D_src j +
              (∑ j : Fin κ, α j) * (2 * β / (β - 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
              ← Finset.sum_mul, Finset.mul_sum]
            congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = s * (1 - β) * f₀_src - 2 * s * ∑ j : Fin κ, α j * D_src j +
              (1 - β) * (2 * β / (β - 1)) := by
            rw [hsum]; ring
    rw [hF''0, hsum_F'0, hsum_D]
    have hβ1 : β - 1 ≠ 0 := sub_ne_zero.mpr hβ_lt.ne
    have hcent_H : (∑ j : Fin κ, α j * exaCF_arm_H κ hκ hr β q d lam j g) =
        -((m * (a₂₁ - a₂₂)) / (2 * s)) * f₀_true := by
      dsimp only [f₀_true]; field_simp [hm_ne, hdiff_ne, hs_pos.ne']
    rw [hcent_H, show a₂₂ - a₂₁ = -(a₂₁ - a₂₂) by ring]
    have hsplit : f₀_src = 2 * β / m + f₀_true := rfl
    calc β * (2 * lam * f₀_src - 2) - (s * (1 - β) * f₀_src -
          2 * s * ((-(-((m * (a₂₁ - a₂₂)) / (2 * s)) * f₀_true) - a₂₁ * (1 - β) * f₀_src) /
            -(a₂₁ - a₂₂)) + (1 - β) * (2 * β / (β - 1)))
        = (2 * β * lam - s * (1 - β) + 2 * s * a₂₁ * (1 - β) / (a₂₁ - a₂₂)) * f₀_src -
            m * f₀_true - 2 * β - 2 * β * (1 - β) / (β - 1) := by
          field_simp [hdiff_ne, hs_pos.ne']; ring
      _ = m * f₀_src - m * f₀_true - 2 * β + 2 * β := by
          rw [hm_mul, show 2 * β * (1 - β) / (β - 1) = -2 * β by field_simp [hβ1]; ring]; ring
      _ = 2 * β := by rw [hsplit]; field_simp [hm_ne]; ring
  exact ⟨hf_mem, hval, by linarith⟩

end ResolventAndGeneration

end Papers.arxiv_2204_09354

end
