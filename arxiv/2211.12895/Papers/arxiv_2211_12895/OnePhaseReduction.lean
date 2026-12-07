module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_12895.Equations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# One-Phase Reduction Differential Equations

Establishes the Section 3.1 and Section 3.3 ordinary differential equation reduction chain for
one-phase solutions of the vector Kundu–Eckhaus hierarchy in `arXiv:2211.12895v2`, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».isStationaryEquation_one_iff`: equivalence between the $n = 1$
  stationary Novikov system and the explicit four-component second-order ODE system.
* `Papers.«arxiv-2211.12895».isReducedLinearODE_of_stationary_one`,
  `Papers.«arxiv-2211.12895».stationary_one_of_isReducedLinearODE`: bidirectional gauge
  reduction between the $n = 1$ stationary ODEs and `IsReducedLinearODE`.
* `Papers.«arxiv-2211.12895».contDiff_three_of_isReducedLinearODE`,
  `Papers.«arxiv-2211.12895».isAppellSystem_of_isReducedLinearODE`,
  `Papers.«arxiv-2211.12895».isUVSystem_iff_isAppellSystem`: regularity bootstrap and equivalence
  between Appell's system and the coupled $(u, v)$ third-order system.
* `Papers.«arxiv-2211.12895».secondOrderWeierstrass_of_isUVSystem`,
  `Papers.«arxiv-2211.12895».isWeierstrassODE_of_secondOrderWeierstrass`,
  `Papers.«arxiv-2211.12895».isWeierstrassODE_of_isUVSystem`: integration to the Weierstrass
  cubic first-order ODE when $v = (c_3 - c_2) / 2$.
* `Papers.«arxiv-2211.12895».contDiff_five_of_isUVSystem`,
  `Papers.«arxiv-2211.12895».isTwoGapODE_of_isUVSystem`,
  `Papers.«arxiv-2211.12895».isTwoGapODE_expanded_iff`,
  `Papers.«arxiv-2211.12895».twoGapODE_printed_c3_cube_discrepancy`,
  `Papers.«arxiv-2211.12895».twoGapODE_printed_c3_cube_counterexample`,
  `Papers.«arxiv-2211.12895».u1_u2_eq_of_isTwoGapODE`,
  `Papers.«arxiv-2211.12895».whp_twoGap_equations`: reduction to the fourth-order two-gap ODE
  when $c_3 \ne c_2$, stationary Schrödinger equations, and counterexample to the printed $4c_3^3$
  coefficient.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`):
  * Section 3.1 (`\label{n1.stat.GH}`–`\label{eq.ut.n1}`): `isStationaryEquation_one_iff`,
    `isReducedLinearODE_of_stationary_one`, `stationary_one_of_isReducedLinearODE`,
    `isAppellSystem_of_isReducedLinearODE`, `isUVSystem_iff_isAppellSystem`,
    `secondOrderWeierstrass_of_isUVSystem`, `isWeierstrassODE_of_isUVSystem`.
  * Section 3.3 (`\label{v.u}`–`\label{eq.stat.g2}`, `\label{eq.uj.g2}`–`\label{eq.whp.g2}`):
    `isTwoGapODE_of_isUVSystem`, `isTwoGapODE_expanded_iff`, `u1_u2_eq_of_isTwoGapODE`,
    `whp_twoGap_equations`.

## Formalization notes

* In `manres.tex` (`arXiv:2211.12895v2`), equation `\eqref{u.t4}` prints $4c_3^3$ inside
  $8(4c_2^2 + 10c_2c_3 + 4c_3^3 - C_1c_2 + C_1c_3)u$; expanding `\eqref{eq.stat.g2}` gives
  $4c_3^2$, formalized in `isTwoGapODE_expanded_iff` with discrepancy and non-constant intended
  domain counterexample in `twoGapODE_printed_c3_cube_counterexample`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix

/-! ### Private calculus and coordinate helpers -/

private theorem hasDerivAt_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Fin 2 → E} {v : Fin 2 → E} {t : ℝ}
    (h : HasDerivAt f v t) (j : Fin 2) :
    HasDerivAt (fun τ ↦ f τ j) (v j) t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ E) j).hasFDerivAt.comp_hasDerivAt t h

private theorem deriv_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Fin 2 → E} {t : ℝ} (hf : DifferentiableAt ℝ f t) (j : Fin 2) :
    deriv (fun τ ↦ f τ j) t = deriv f t j :=
  (hasDerivAt_apply hf.hasDerivAt j).deriv

private theorem contDiff_succ_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

private theorem contDiff_of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {n : ℕ} (hf : Differentiable ℝ f) (hdf : ContDiff ℝ n (deriv f)) :
    ContDiff ℝ (n + 1) f :=
  contDiff_succ_iff_deriv.mpr ⟨hf, fun h ↦ absurd h WithTop.coe_ne_top, hdf⟩

private theorem second_deriv_apply_eq {f : ℝ → Fin 2 → ℂ}
    (hf : ContDiff ℝ 2 f) (j : Fin 2) (t : ℝ) :
    deriv (deriv (fun τ ↦ f τ j)) t = deriv (deriv f) t j := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    (contDiff_succ_deriv hf).differentiable (by norm_num)
  have heq : deriv (fun τ ↦ f τ j) = fun τ ↦ deriv f τ j :=
    funext fun τ ↦ deriv_apply_eq (hf1 τ) j
  rw [heq]
  exact deriv_apply_eq (hf2 t) j

private theorem integral_hasDerivAt_right_cont {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t))
    hf.continuousAt

private theorem contDiff_intervalIntegral_right (f : ℝ → ℂ) {n : ℕ}
    (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1) (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) (f t) t :=
    fun t ↦ integral_hasDerivAt_right_cont hf.continuous t
  have hdiff : Differentiable ℝ (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) :=
    fun t ↦ (hderiv t).differentiableAt
  have heq : deriv (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) = f :=
    funext fun t ↦ (hderiv t).deriv
  exact contDiff_of_deriv hdiff (by rw [heq]; exact hf)

private theorem hasDerivAt_cexp_comp {f : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hf : HasDerivAt f v t) :
    HasDerivAt (fun τ ↦ Complex.exp (f τ)) (Complex.exp (f t) * v) t :=
  (Complex.hasDerivAt_exp (f t)).comp t hf

private theorem dotProduct_fin2 (u v : Fin 2 → ℂ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 := by
  simp [dotProduct, Fin.sum_univ_two]

private theorem dotProduct_gauge {a₁ a₂ b₁ b₂ E₁p E₂p E₁m E₂m : ℂ}
    (h1 : E₁p * E₁m = 1) (h2 : E₂p * E₂m = 1) :
    dotProduct ![a₁ * E₁p, a₂ * E₂p] ![b₁ * E₁m, b₂ * E₂m] = a₁ * b₁ + a₂ * b₂ := by
  rw [dotProduct_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (a₁ * E₁p) * (b₁ * E₁m) + (a₂ * E₂p) * (b₂ * E₂m)
        = a₁ * b₁ * (E₁p * E₁m) + a₂ * b₂ * (E₂p * E₂m) := by ring
    _ = a₁ * b₁ + a₂ * b₂ := by rw [h1, h2, mul_one, mul_one]

/-! ### Stationary equations for `n = 1` and reduction to `IsReducedLinearODE` -/

/-- Equivalence between the $n = 1$ stationary Novikov system `\eqref{n1.stat.GH}` and the
explicit four-component second-order ODE system `\eqref{n1.stat}`. -/
theorem isStationaryEquation_one_iff
    (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    (H G : ℕ → ℝ → Fin 2 → ℂ) (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hrec : IsLaxRecurrence p q r H G F)
    (c : ℕ → ℂ) (α : ℂ)
    (hc4 : c 4 = 0) (hc5 : c 5 = 0)
    (hr : ∀ t, r t = α * dotProduct (p t) (q t))
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) :
    IsStationaryEquation p q H G 1 c ↔
      ∀ t,
        let pq := dotProduct (p t) (q t)
        let dpq := deriv (fun τ ↦ dotProduct (p τ) (q τ)) t
        deriv (deriv p) t 0 =
          Complex.I * (c 1 + 2 * α * pq) * deriv p t 0 +
            (2 * c 2 + c 3 + (2 + c 1 * α) * pq + α ^ 2 * pq ^ 2 +
              Complex.I * α * dpq) * p t 0 ∧
        deriv (deriv p) t 1 =
          Complex.I * (c 1 + 2 * α * pq) * deriv p t 1 +
            (c 2 + 2 * c 3 + (2 + c 1 * α) * pq + α ^ 2 * pq ^ 2 +
              Complex.I * α * dpq) * p t 1 ∧
        deriv (deriv q) t 0 =
          -Complex.I * (c 1 + 2 * α * pq) * deriv q t 0 +
            (2 * c 2 + c 3 + (2 + c 1 * α) * pq + α ^ 2 * pq ^ 2 -
              Complex.I * α * dpq) * q t 0 ∧
        deriv (deriv q) t 1 =
          -Complex.I * (c 1 + 2 * α * pq) * deriv q t 1 +
            (c 2 + 2 * c 3 + (2 + c 1 * α) * pq + α ^ 2 * pq ^ 2 -
              Complex.I * α * dpq) * q t 1 := by
  rw [isStationaryEquation_def]
  have hp_diff : Differentiable ℝ p := hp.differentiable (by norm_num)
  have hq_diff : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hdp_diff : Differentiable ℝ (deriv p) :=
    (contDiff_succ_deriv hp).differentiable (by norm_num)
  have hdq_diff : Differentiable ℝ (deriv q) :=
    (contDiff_succ_deriv hq).differentiable (by norm_num)
  have hpq_deriv : ∀ t,
      HasDerivAt (fun τ ↦ dotProduct (p τ) (q τ))
        (deriv p t 0 * q t 0 + p t 0 * deriv q t 0 +
          deriv p t 1 * q t 1 + p t 1 * deriv q t 1) t := by
    intro t
    have h0 := (hasDerivAt_apply (hp_diff t).hasDerivAt 0).mul
      (hasDerivAt_apply (hq_diff t).hasDerivAt 0)
    have h1 := (hasDerivAt_apply (hp_diff t).hasDerivAt 1).mul
      (hasDerivAt_apply (hq_diff t).hasDerivAt 1)
    have hsum : (fun τ ↦ dotProduct (p τ) (q τ)) =
        (fun τ ↦ p τ 0 * q τ 0 + p τ 1 * q τ 1) :=
      funext fun τ ↦ dotProduct_fin2 (p τ) (q τ)
    rw [hsum]
    convert h0.add h1 using 1
    ring
  have hr_deriv : ∀ t,
      HasDerivAt r (α * deriv (fun τ ↦ dotProduct (p τ) (q τ)) t) t := by
    intro t
    have hreq : r = fun τ ↦ α * dotProduct (p τ) (q τ) := funext hr
    rw [hreq, (hpq_deriv t).deriv]
    exact (hpq_deriv t).const_mul α
  have hH1_deriv : ∀ t,
      HasDerivAt (H 1)
        (Complex.I • deriv (deriv p) t + deriv r t • p t + r t • deriv p t) t := by
    intro t
    have hH1eq : H 1 = fun τ ↦ Complex.I • deriv p τ + r τ • p τ :=
      funext hrec.h_one
    rw [hH1eq]
    convert ((hdp_diff t).hasDerivAt.const_smul Complex.I).add
      ((hr_deriv t).smul (hp_diff t).hasDerivAt) using 1
    rw [(hr_deriv t).deriv]
    abel
  have hG1_deriv : ∀ t,
      HasDerivAt (G 1)
        (Complex.I • deriv (deriv q) t - (deriv r t • q t + r t • deriv q t)) t := by
    intro t
    have hG1eq : G 1 = fun τ ↦ Complex.I • deriv q τ - r τ • q τ :=
      funext hrec.g_one
    rw [hG1eq]
    convert ((hdq_diff t).hasDerivAt.const_smul Complex.I).sub
      ((hr_deriv t).smul (hq_diff t).hasDerivAt) using 1
    rw [(hr_deriv t).deriv]
    abel
  have hc00 : matrixCn 1 c 0 0 = 2 * c 2 + c 3 := by
    rw [matrixCn_apply]
    rfl
  have hc01 : matrixCn 1 c 0 1 = 0 := by
    rw [matrixCn_apply]
    exact hc4
  have hc10 : matrixCn 1 c 1 0 = 0 := by
    rw [matrixCn_apply]
    exact hc5
  have hc11 : matrixCn 1 c 1 1 = c 2 + 2 * c 3 := by
    rw [matrixCn_apply]
    rfl
  refine forall_congr' fun t ↦ ?_
  have hH2 := hrec.h_succ 1 (by norm_num) t
  have hG2 := hrec.g_succ 1 (by norm_num) t
  have hH1t := hrec.h_one t
  have hG1t := hrec.g_one t
  have hF1t := hrec.f_one t
  have htr : Matrix.trace (F 1 t) = dotProduct (p t) (q t) := by
    rw [hF1t, Matrix.trace]
    simp [Matrix.vecMulVec, mul_comm]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel]
  rw [hH2, hG2, (hH1_deriv t).deriv, (hG1_deriv t).deriv, hH1t, hG1t, htr, hF1t,
    (hr_deriv t).deriv, hr t]
  generalize deriv (fun τ ↦ dotProduct (p τ) (q τ)) t = dpq
  have hpqt : dotProduct (p t) (q t) = p t 0 * q t 0 + p t 1 * q t 1 :=
    dotProduct_fin2 (p t) (q t)
  rw [hpqt]
  rw [funext_iff, funext_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct_fin2, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, hc00, hc01, hc10, hc11,
    Fin.isValue, ite_true]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  simp only [h10, h01, ite_false]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -h1 + deriv (deriv p) t 0 * hI2
    · linear_combination -h2 + deriv (deriv p) t 1 * hI2
    · linear_combination h3 + deriv (deriv q) t 0 * hI2
    · linear_combination h4 + deriv (deriv q) t 1 * hI2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linear_combination -h1 + deriv (deriv p) t 0 * hI2
    · linear_combination -h2 + deriv (deriv p) t 1 * hI2
    · linear_combination h3 - deriv (deriv q) t 0 * hI2
    · linear_combination h4 - deriv (deriv q) t 1 * hI2

private theorem reducedLinear_component
    (c₁ ω α s : ℂ) {f θ pq : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hθ : ContDiff ℝ 2 θ)
    (hs : s ^ 2 = 1)
    (hdθ : ∀ t, deriv θ t = c₁ / 2 + α * pq t)
    (hpq_diff : Differentiable ℝ pq)
    (hode : ∀ t,
      deriv (deriv f) t =
        -s * Complex.I * (c₁ + 2 * α * pq t) * deriv f t +
          (ω + (2 + c₁ * α) * pq t + α ^ 2 * pq t ^ 2 -
            s * Complex.I * α * deriv pq t) * f t) :
    ContDiff ℝ 2 (fun t ↦ f t * Complex.exp (s * Complex.I * θ t)) ∧
      ∀ t,
        deriv (deriv (fun τ ↦ f τ * Complex.exp (s * Complex.I * θ τ))) t =
          (2 * pq t + ω - c₁ ^ 2 / 4) * (f t * Complex.exp (s * Complex.I * θ t)) := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf_diff : Differentiable ℝ (deriv f) :=
    (contDiff_succ_deriv hf).differentiable (by norm_num)
  have hθ_diff : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  refine ⟨hf.mul (Complex.contDiff_exp.comp (contDiff_const.mul hθ)), fun t ↦ ?_⟩
  let E : ℝ → ℂ := fun τ ↦ Complex.exp (s * Complex.I * θ τ)
  have hE_deriv : ∀ τ, HasDerivAt E (s * Complex.I * deriv θ τ * E τ) τ := fun τ ↦ by
    convert hasDerivAt_cexp_comp ((hθ_diff τ).hasDerivAt.const_mul (s * Complex.I)) using 1
    ring
  have h1_deriv : ∀ τ,
      HasDerivAt (fun x ↦ f x * E x)
        ((deriv f τ + s * Complex.I * deriv θ τ * f τ) * E τ) τ := fun τ ↦ by
    convert (hf_diff τ).hasDerivAt.mul (hE_deriv τ) using 1
    ring
  have hd_eq : deriv (fun x ↦ f x * E x) =
      fun τ ↦ (deriv f τ + s * Complex.I * deriv θ τ * f τ) * E τ :=
    funext fun τ ↦ (h1_deriv τ).deriv
  have hdθ_deriv : HasDerivAt (deriv θ) (α * deriv pq t) t := by
    have heq : deriv θ = fun τ ↦ c₁ / 2 + α * pq τ := funext hdθ
    rw [heq]
    exact ((hpq_diff t).hasDerivAt.const_mul α).const_add (c₁ / 2)
  have h2_deriv :
      HasDerivAt (fun τ ↦ (deriv f τ + s * Complex.I * deriv θ τ * f τ) * E τ)
        ((deriv (deriv f) t + 2 * s * Complex.I * deriv θ t * deriv f t +
          (s * Complex.I * (α * deriv pq t) - deriv θ t ^ 2) * f t) * E t) t := by
    have hadd : HasDerivAt (fun τ ↦ deriv f τ + s * Complex.I * deriv θ τ * f τ)
        (deriv (deriv f) t +
          ((s * Complex.I * (α * deriv pq t)) * f t +
            s * Complex.I * deriv θ t * deriv f t)) t := by
      convert (hdf_diff t).hasDerivAt.add
        ((hdθ_deriv.const_mul (s * Complex.I)).mul (hf_diff t).hasDerivAt) using 1
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    convert hadd.mul (hE_deriv t) using 1
    linear_combination
      -(s ^ 2 * deriv θ t ^ 2 * f t * E t * hI2 - deriv θ t ^ 2 * f t * E t * hs)
  rw [hd_eq, h2_deriv.deriv, hode t, hdθ t]
  ring

/-- Gauge transformation from solutions of the $n = 1$ stationary ODEs `\eqref{n1.stat}` to
solutions of the reduced linear second-order ODE system `\eqref{wwpq.tt}`. -/
theorem isReducedLinearODE_of_stationary_one
    (c₁ c₂ c₃ α : ℂ) (p q : ℝ → Fin 2 → ℂ)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hstat : ∀ t,
      let pq := dotProduct (p t) (q t)
      let dpq := deriv (fun τ ↦ dotProduct (p τ) (q τ)) t
      deriv (deriv p) t 0 =
        Complex.I * (c₁ + 2 * α * pq) * deriv p t 0 +
          (2 * c₂ + c₃ + (2 + c₁ * α) * pq + α ^ 2 * pq ^ 2 +
            Complex.I * α * dpq) * p t 0 ∧
      deriv (deriv p) t 1 =
        Complex.I * (c₁ + 2 * α * pq) * deriv p t 1 +
          (c₂ + 2 * c₃ + (2 + c₁ * α) * pq + α ^ 2 * pq ^ 2 +
            Complex.I * α * dpq) * p t 1 ∧
      deriv (deriv q) t 0 =
        -Complex.I * (c₁ + 2 * α * pq) * deriv q t 0 +
          (2 * c₂ + c₃ + (2 + c₁ * α) * pq + α ^ 2 * pq ^ 2 -
            Complex.I * α * dpq) * q t 0 ∧
      deriv (deriv q) t 1 =
        -Complex.I * (c₁ + 2 * α * pq) * deriv q t 1 +
          (c₂ + 2 * c₃ + (2 + c₁ * α) * pq + α ^ 2 * pq ^ 2 -
            Complex.I * α * dpq) * q t 1) :
    let θ : ℝ → ℂ := fun t ↦ ∫ τ in (0 : ℝ)..t, (c₁ / 2 + α * dotProduct (p τ) (q τ))
    let hp₁ : ℝ → ℂ := fun t ↦ p t 0 * Complex.exp (-Complex.I * θ t)
    let hp₂ : ℝ → ℂ := fun t ↦ p t 1 * Complex.exp (-Complex.I * θ t)
    let hq₁ : ℝ → ℂ := fun t ↦ q t 0 * Complex.exp (Complex.I * θ t)
    let hq₂ : ℝ → ℂ := fun t ↦ q t 1 * Complex.exp (Complex.I * θ t)
    IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂ := by
  rw [isReducedLinearODE_def]
  have hp0 : ContDiff ℝ 2 (fun t ↦ p t 0) := contDiff_pi.mp hp 0
  have hp1 : ContDiff ℝ 2 (fun t ↦ p t 1) := contDiff_pi.mp hp 1
  have hq0 : ContDiff ℝ 2 (fun t ↦ q t 0) := contDiff_pi.mp hq 0
  have hq1 : ContDiff ℝ 2 (fun t ↦ q t 1) := contDiff_pi.mp hq 1
  let pq : ℝ → ℂ := fun t ↦ dotProduct (p t) (q t)
  have hpq_eq : pq = fun t ↦ p t 0 * q t 0 + p t 1 * q t 1 :=
    funext fun t ↦ dotProduct_fin2 (p t) (q t)
  have hpq_cd : ContDiff ℝ 2 pq := by
    rw [hpq_eq]
    exact (hp0.mul hq0).add (hp1.mul hq1)
  have hpq_diff : Differentiable ℝ pq := hpq_cd.differentiable (by norm_num)
  have hω_cd : ContDiff ℝ 1 (fun τ ↦ c₁ / 2 + α * pq τ) :=
    (contDiff_const.add (contDiff_const.mul hpq_cd)).of_le (by norm_num)
  let θ : ℝ → ℂ := fun t ↦ ∫ τ in (0 : ℝ)..t, (c₁ / 2 + α * dotProduct (p τ) (q τ))
  have hθ_cd : ContDiff ℝ 2 θ := contDiff_intervalIntegral_right _ hω_cd
  have hdθ : ∀ t, deriv θ t = c₁ / 2 + α * pq t :=
    fun t ↦ (integral_hasDerivAt_right_cont hω_cd.continuous t).deriv
  have hp_diff : Differentiable ℝ p := hp.differentiable (by norm_num)
  have hq_diff : Differentiable ℝ q := hq.differentiable (by norm_num)
  have hm1_sq : (-1 : ℂ) ^ 2 = 1 := by norm_num
  have hp1_sq : (1 : ℂ) ^ 2 = 1 := by norm_num
  have rp1 := reducedLinear_component c₁ (2 * c₂ + c₃) α (-1) hp0 hθ_cd hm1_sq hdθ hpq_diff
    fun t ↦ by
      rw [second_deriv_apply_eq hp 0 t, deriv_apply_eq (hp_diff t) 0]
      linear_combination (hstat t).1
  have rp2 := reducedLinear_component c₁ (c₂ + 2 * c₃) α (-1) hp1 hθ_cd hm1_sq hdθ hpq_diff
    fun t ↦ by
      rw [second_deriv_apply_eq hp 1 t, deriv_apply_eq (hp_diff t) 1]
      linear_combination (hstat t).2.1
  have rq1 := reducedLinear_component c₁ (2 * c₂ + c₃) α 1 hq0 hθ_cd hp1_sq hdθ hpq_diff
    fun t ↦ by
      rw [second_deriv_apply_eq hq 0 t, deriv_apply_eq (hq_diff t) 0]
      linear_combination (hstat t).2.2.1
  have rq2 := reducedLinear_component c₁ (c₂ + 2 * c₃) α 1 hq1 hθ_cd hp1_sq hdθ hpq_diff
    fun t ↦ by
      rw [second_deriv_apply_eq hq 1 t, deriv_apply_eq (hq_diff t) 1]
      linear_combination (hstat t).2.2.2
  have hneg : ∀ z : ℂ, -1 * Complex.I * z = -Complex.I * z := fun z ↦ by ring
  have hpos : ∀ z : ℂ, 1 * Complex.I * z = Complex.I * z := fun z ↦ by ring
  refine ⟨?_, ?_, ?_, ?_, fun t ↦ ?_⟩
  · simpa only [hneg] using rp1.1
  · simpa only [hneg] using rp2.1
  · simpa only [hpos] using rq1.1
  · simpa only [hpos] using rq2.1
  · have harg : -Complex.I * θ t + Complex.I * θ t = 0 := by ring
    have hexp : Complex.exp (-Complex.I * θ t) * Complex.exp (Complex.I * θ t) = 1 := by
      rw [← Complex.exp_add, harg, Complex.exp_zero]
    have hSeq : (p t 0 * Complex.exp (-Complex.I * θ t)) *
          (q t 0 * Complex.exp (Complex.I * θ t)) +
        (p t 1 * Complex.exp (-Complex.I * θ t)) *
          (q t 1 * Complex.exp (Complex.I * θ t)) = pq t := by
      calc
        (p t 0 * Complex.exp (-Complex.I * θ t)) * (q t 0 * Complex.exp (Complex.I * θ t)) +
            (p t 1 * Complex.exp (-Complex.I * θ t)) * (q t 1 * Complex.exp (Complex.I * θ t))
            = (p t 0 * q t 0 + p t 1 * q t 1) *
                (Complex.exp (-Complex.I * θ t) * Complex.exp (Complex.I * θ t)) := by ring
        _ = pq t := by rw [hexp, mul_one, ← congrFun hpq_eq t]
    dsimp only
    rw [show (p t 0 * Complex.exp (-Complex.I * θ t)) *
        (q t 0 * Complex.exp (Complex.I * θ t)) +
      (p t 1 * Complex.exp (-Complex.I * θ t)) *
        (q t 1 * Complex.exp (Complex.I * θ t)) = pq t from hSeq]
    have e1 := rp1.2 t
    have e2 := rp2.2 t
    have e3 := rq1.2 t
    have e4 := rq2.2 t
    simp only [hneg, hpos] at e1 e2 e3 e4
    exact ⟨by linear_combination e1, by linear_combination e2,
      by linear_combination e3, by linear_combination e4⟩

private theorem stationary_component_of_reducedLinear
    (c₁ ω α s : ℂ) {a θ S : ℝ → ℂ}
    (ha : ContDiff ℝ 2 a) (hθ : ContDiff ℝ 2 θ)
    (hs : s ^ 2 = 1)
    (hdθ : ∀ t, deriv θ t = c₁ / 2 + α * S t)
    (hS_diff : Differentiable ℝ S)
    (ha2 : ∀ t, deriv (deriv a) t = (2 * S t + ω - c₁ ^ 2 / 4) * a t) :
    let g : ℝ → ℂ := fun t ↦ a t * Complex.exp (s * Complex.I * θ t)
    ContDiff ℝ 2 g ∧
      ∀ t,
        deriv (deriv g) t =
          s * Complex.I * (c₁ + 2 * α * S t) * deriv g t +
            (ω + (2 + c₁ * α) * S t + α ^ 2 * S t ^ 2 +
              s * Complex.I * α * deriv S t) * g t := by
  have ha_diff : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hda_diff : Differentiable ℝ (deriv a) :=
    (contDiff_succ_deriv ha).differentiable (by norm_num)
  have hθ_diff : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  let g : ℝ → ℂ := fun t ↦ a t * Complex.exp (s * Complex.I * θ t)
  refine ⟨ha.mul (Complex.contDiff_exp.comp (contDiff_const.mul hθ)), fun t ↦ ?_⟩
  let E : ℝ → ℂ := fun τ ↦ Complex.exp (s * Complex.I * θ τ)
  have hE_deriv : ∀ τ, HasDerivAt E (s * Complex.I * deriv θ τ * E τ) τ := fun τ ↦ by
    convert hasDerivAt_cexp_comp ((hθ_diff τ).hasDerivAt.const_mul (s * Complex.I)) using 1
    ring
  have h1_deriv : ∀ τ,
      HasDerivAt g ((deriv a τ + s * Complex.I * deriv θ τ * a τ) * E τ) τ := fun τ ↦ by
    convert (ha_diff τ).hasDerivAt.mul (hE_deriv τ) using 1
    ring
  have hd_eq : deriv g = fun τ ↦ (deriv a τ + s * Complex.I * deriv θ τ * a τ) * E τ :=
    funext fun τ ↦ (h1_deriv τ).deriv
  have hdθ_deriv : HasDerivAt (deriv θ) (α * deriv S t) t := by
    have heq : deriv θ = fun τ ↦ c₁ / 2 + α * S τ := funext hdθ
    rw [heq]
    exact ((hS_diff t).hasDerivAt.const_mul α).const_add (c₁ / 2)
  have h2_deriv :
      HasDerivAt (fun τ ↦ (deriv a τ + s * Complex.I * deriv θ τ * a τ) * E τ)
        ((deriv (deriv a) t + 2 * s * Complex.I * deriv θ t * deriv a t +
          (s * Complex.I * (α * deriv S t) - deriv θ t ^ 2) * a t) * E t) t := by
    have hadd : HasDerivAt (fun τ ↦ deriv a τ + s * Complex.I * deriv θ τ * a τ)
        (deriv (deriv a) t +
          ((s * Complex.I * (α * deriv S t)) * a t +
            s * Complex.I * deriv θ t * deriv a t)) t := by
      convert (hda_diff t).hasDerivAt.add
        ((hdθ_deriv.const_mul (s * Complex.I)).mul (ha_diff t).hasDerivAt) using 1
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    convert hadd.mul (hE_deriv t) using 1
    linear_combination
      -(s ^ 2 * deriv θ t ^ 2 * a t * E t * hI2 - deriv θ t ^ 2 * a t * E t * hs)
  have hdg_t : deriv g t = (deriv a t + s * Complex.I * deriv θ t * a t) * E t :=
    (h1_deriv t).deriv
  have hddg_t : deriv (deriv g) t =
      (deriv (deriv a) t + 2 * s * Complex.I * deriv θ t * deriv a t +
        (s * Complex.I * (α * deriv S t) - deriv θ t ^ 2) * a t) * E t := by
    rw [hd_eq]
    exact h2_deriv.deriv
  rw [hddg_t, hdg_t, ha2 t, hdθ t]
  dsimp only [g, E]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    -2 * (c₁ / 2 + α * S t) ^ 2 * a t * Complex.exp (s * Complex.I * θ t) *
      (s ^ 2 * hI2 - hs)

/-- Converse gauge reconstruction from `IsReducedLinearODE` `\eqref{wwpq.tt}` back to the
$n = 1$ stationary ODE system `\eqref{n1.stat}` via $p_j = \widehat p_j e^{i\theta}$ and
$q_j = \widehat q_j e^{-i\theta}$. -/
theorem stationary_one_of_isReducedLinearODE
    (c₁ c₂ c₃ α : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (h : IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂) :
    let S : ℝ → ℂ := fun t ↦ hp₁ t * hq₁ t + hp₂ t * hq₂ t
    let θ : ℝ → ℂ := fun t ↦ ∫ τ in (0 : ℝ)..t, (c₁ / 2 + α * S τ)
    let p : ℝ → Fin 2 → ℂ := fun t ↦
      ![hp₁ t * Complex.exp (Complex.I * θ t), hp₂ t * Complex.exp (Complex.I * θ t)]
    let q : ℝ → Fin 2 → ℂ := fun t ↦
      ![hq₁ t * Complex.exp (-Complex.I * θ t), hq₂ t * Complex.exp (-Complex.I * θ t)]
    ContDiff ℝ 2 p ∧ ContDiff ℝ 2 q ∧
    (∀ t, dotProduct (p t) (q t) = S t) ∧
    (∀ t,
      let pq := dotProduct (p t) (q t)
      let dpq := deriv (fun τ ↦ dotProduct (p τ) (q τ)) t
      deriv (deriv p) t 0 =
        Complex.I * (c₁ + 2 * α * pq) * deriv p t 0 +
          (2 * c₂ + c₃ + (2 + c₁ * α) * pq + α ^ 2 * pq ^ 2 +
            Complex.I * α * dpq) * p t 0 ∧
      deriv (deriv p) t 1 =
        Complex.I * (c₁ + 2 * α * pq) * deriv p t 1 +
          (c₂ + 2 * c₃ + (2 + c₁ * α) * pq + α ^ 2 * pq ^ 2 +
            Complex.I * α * dpq) * p t 1 ∧
      deriv (deriv q) t 0 =
        -Complex.I * (c₁ + 2 * α * pq) * deriv q t 0 +
          (2 * c₂ + c₃ + (2 + c₁ * α) * pq + α ^ 2 * pq ^ 2 -
            Complex.I * α * dpq) * q t 0 ∧
      deriv (deriv q) t 1 =
        -Complex.I * (c₁ + 2 * α * pq) * deriv q t 1 +
          (c₂ + 2 * c₃ + (2 + c₁ * α) * pq + α ^ 2 * pq ^ 2 -
            Complex.I * α * dpq) * q t 1) := by
  rw [isReducedLinearODE_def] at h
  rcases h with ⟨hp1, hp2, hq1, hq2, hode⟩
  intro S θ p q
  have hS_cd : ContDiff ℝ 2 S := (hp1.mul hq1).add (hp2.mul hq2)
  have hS_diff : Differentiable ℝ S := hS_cd.differentiable (by norm_num)
  have hω_cd : ContDiff ℝ 1 (fun τ ↦ c₁ / 2 + α * S τ) :=
    (contDiff_const.add (contDiff_const.mul hS_cd)).of_le (by norm_num)
  have hθ_cd : ContDiff ℝ 2 θ := contDiff_intervalIntegral_right _ hω_cd
  have hdθ : ∀ t, deriv θ t = c₁ / 2 + α * S t :=
    fun t ↦ (integral_hasDerivAt_right_cont hω_cd.continuous t).deriv
  have hp1_sq : (1 : ℂ) ^ 2 = 1 := by norm_num
  have hm1_sq : (-1 : ℂ) ^ 2 = 1 := by norm_num
  have sp1 := stationary_component_of_reducedLinear c₁ (2 * c₂ + c₃) α 1 hp1 hθ_cd hp1_sq
    hdθ hS_diff (fun t ↦ by linear_combination (hode t).1)
  have sp2 := stationary_component_of_reducedLinear c₁ (c₂ + 2 * c₃) α 1 hp2 hθ_cd hp1_sq
    hdθ hS_diff (fun t ↦ by linear_combination (hode t).2.1)
  have sq1 := stationary_component_of_reducedLinear c₁ (2 * c₂ + c₃) α (-1) hq1 hθ_cd hm1_sq
    hdθ hS_diff (fun t ↦ by linear_combination (hode t).2.2.1)
  have sq2 := stationary_component_of_reducedLinear c₁ (c₂ + 2 * c₃) α (-1) hq2 hθ_cd hm1_sq
    hdθ hS_diff (fun t ↦ by linear_combination (hode t).2.2.2)
  have hp0_eq : (fun τ ↦ p τ 0) = fun τ ↦ hp₁ τ * Complex.exp (1 * Complex.I * θ τ) := by
    ext τ; simp [p]
  have hp1_eq : (fun τ ↦ p τ 1) = fun τ ↦ hp₂ τ * Complex.exp (1 * Complex.I * θ τ) := by
    ext τ; simp [p]
  have hq0_eq : (fun τ ↦ q τ 0) = fun τ ↦ hq₁ τ * Complex.exp (-1 * Complex.I * θ τ) := by
    ext τ; simp [q]
  have hq1_eq : (fun τ ↦ q τ 1) = fun τ ↦ hq₂ τ * Complex.exp (-1 * Complex.I * θ τ) := by
    ext τ; simp [q]
  have hp_cd : ContDiff ℝ 2 p := by
    rw [contDiff_pi]
    intro j
    fin_cases j
    · simpa only [Fin.zero_eta, Fin.isValue, hp0_eq] using sp1.1
    · simpa only [Fin.mk_one, Fin.isValue, hp1_eq] using sp2.1
  have hq_cd : ContDiff ℝ 2 q := by
    rw [contDiff_pi]
    intro j
    fin_cases j
    · simpa only [Fin.zero_eta, Fin.isValue, hq0_eq] using sq1.1
    · simpa only [Fin.mk_one, Fin.isValue, hq1_eq] using sq2.1
  have hpq_S : ∀ t, dotProduct (p t) (q t) = S t := fun t ↦ by
    have harg : Complex.I * θ t + -Complex.I * θ t = 0 := by ring
    have hexp : Complex.exp (Complex.I * θ t) * Complex.exp (-Complex.I * θ t) = 1 := by
      rw [← Complex.exp_add, harg, Complex.exp_zero]
    exact dotProduct_gauge hexp hexp
  have hdpq_S : ∀ t, deriv (fun τ ↦ dotProduct (p τ) (q τ)) t = deriv S t :=
    fun t ↦ by rw [funext hpq_S]
  have hp_diff : Differentiable ℝ p := hp_cd.differentiable (by norm_num)
  have hq_diff : Differentiable ℝ q := hq_cd.differentiable (by norm_num)
  refine ⟨hp_cd, hq_cd, hpq_S, fun t ↦ ?_⟩
  dsimp only
  rw [hpq_S t, hdpq_S t]
  rw [← second_deriv_apply_eq hp_cd 0 t, ← second_deriv_apply_eq hp_cd 1 t,
    ← second_deriv_apply_eq hq_cd 0 t, ← second_deriv_apply_eq hq_cd 1 t,
    ← deriv_apply_eq (hp_diff t) 0, ← deriv_apply_eq (hp_diff t) 1,
    ← deriv_apply_eq (hq_diff t) 0, ← deriv_apply_eq (hq_diff t) 1]
  rw [congrFun hp0_eq t, congrFun hp1_eq t, congrFun hq0_eq t, congrFun hq1_eq t]
  rw [hp0_eq, hp1_eq, hq0_eq, hq1_eq]
  exact ⟨by linear_combination sp1.2 t, by linear_combination sp2.2 t,
    by linear_combination sq1.2 t, by linear_combination sq2.2 t⟩

/-! ### Regularity bootstrap, Appell system, `(u, v)` system, and Weierstrass ODE -/

private theorem contDiff_three_of_second_deriv {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (h2 : ∀ t, deriv (deriv f) t = g t) :
    ContDiff ℝ 3 f := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf_diff : Differentiable ℝ (deriv f) :=
    (contDiff_succ_deriv hf).differentiable (by norm_num)
  have hdd_eq : deriv (deriv f) = g := funext h2
  exact contDiff_of_deriv hf_diff (contDiff_of_deriv hdf_diff (by rw [hdd_eq]; exact hg))

/-- Bootstraps `ContDiff ℝ 2` regularity to `ContDiff ℝ 3` for any solution of
`IsReducedLinearODE`. -/
theorem contDiff_three_of_isReducedLinearODE
    (c₁ c₂ c₃ : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (h : IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂) :
    ContDiff ℝ 3 hp₁ ∧ ContDiff ℝ 3 hp₂ ∧ ContDiff ℝ 3 hq₁ ∧ ContDiff ℝ 3 hq₂ := by
  rw [isReducedLinearODE_def] at h
  rcases h with ⟨hp1, hp2, hq1, hq2, hode⟩
  let S : ℝ → ℂ := fun t ↦ hp₁ t * hq₁ t + hp₂ t * hq₂ t
  let κ₁ : ℝ → ℂ := fun t ↦ 2 * S t + 2 * c₂ + c₃ - c₁ ^ 2 / 4
  let κ₂ : ℝ → ℂ := fun t ↦ 2 * S t + c₂ + 2 * c₃ - c₁ ^ 2 / 4
  have hS : ContDiff ℝ 1 S := ((hp1.mul hq1).add (hp2.mul hq2)).of_le (by norm_num)
  have hκ1 : ContDiff ℝ 1 κ₁ :=
    (((contDiff_const.mul hS).add contDiff_const).add contDiff_const).sub contDiff_const
  have hκ2 : ContDiff ℝ 1 κ₂ :=
    (((contDiff_const.mul hS).add contDiff_const).add contDiff_const).sub contDiff_const
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact contDiff_three_of_second_deriv hp1 (hκ1.mul (hp1.of_le (by norm_num)))
      (fun t ↦ (hode t).1)
  · exact contDiff_three_of_second_deriv hp2 (hκ2.mul (hp2.of_le (by norm_num)))
      (fun t ↦ (hode t).2.1)
  · exact contDiff_three_of_second_deriv hq1 (hκ1.mul (hq1.of_le (by norm_num)))
      (fun t ↦ (hode t).2.2.1)
  · exact contDiff_three_of_second_deriv hq2 (hκ2.mul (hq2.of_le (by norm_num)))
      (fun t ↦ (hode t).2.2.2)

private theorem appell_third_deriv_formula {a b κ : ℝ → ℂ}
    (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 3 b) (hκ : ContDiff ℝ 1 κ)
    (ha2 : ∀ t, deriv (deriv a) t = κ t * a t)
    (hb2 : ∀ t, deriv (deriv b) t = κ t * b t) (t : ℝ) :
    deriv (deriv (deriv (fun τ ↦ a τ * b τ))) t =
      2 * deriv κ t * (a t * b t) + 4 * κ t * deriv (fun τ ↦ a τ * b τ) t := by
  have ha_diff : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hb_diff : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hda_diff : Differentiable ℝ (deriv a) :=
    (contDiff_succ_deriv ha).differentiable (by norm_num)
  have hdb_diff : Differentiable ℝ (deriv b) :=
    (contDiff_succ_deriv hb).differentiable (by norm_num)
  have hκ_diff : Differentiable ℝ κ := hκ.differentiable (by norm_num)
  have h1 : ∀ τ,
      HasDerivAt (fun x ↦ a x * b x) (deriv a τ * b τ + a τ * deriv b τ) τ :=
    fun τ ↦ (ha_diff τ).hasDerivAt.mul (hb_diff τ).hasDerivAt
  have hd_eq : deriv (fun x ↦ a x * b x) = fun τ ↦ deriv a τ * b τ + a τ * deriv b τ :=
    funext fun τ ↦ (h1 τ).deriv
  have h2 : ∀ τ,
      HasDerivAt (fun x ↦ deriv a x * b x + a x * deriv b x)
        (2 * κ τ * (a τ * b τ) + 2 * deriv a τ * deriv b τ) τ := by
    intro τ
    have hm1 : HasDerivAt (fun x ↦ deriv a x * b x)
        (κ τ * a τ * b τ + deriv a τ * deriv b τ) τ := by
      have h := (hda_diff τ).hasDerivAt.mul (hb_diff τ).hasDerivAt
      rw [ha2 τ] at h
      exact h
    have hm2 : HasDerivAt (fun x ↦ a x * deriv b x)
        (deriv a τ * deriv b τ + a τ * (κ τ * b τ)) τ := by
      have h := (ha_diff τ).hasDerivAt.mul (hdb_diff τ).hasDerivAt
      rw [hb2 τ] at h
      exact h
    convert hm1.add hm2 using 1
    ring
  have hdd_eq : deriv (deriv (fun x ↦ a x * b x)) =
      fun τ ↦ 2 * κ τ * (a τ * b τ) + 2 * deriv a τ * deriv b τ := by
    rw [hd_eq]
    exact funext fun τ ↦ (h2 τ).deriv
  have h3 :
      HasDerivAt (fun τ ↦ 2 * κ τ * (a τ * b τ) + 2 * deriv a τ * deriv b τ)
        (2 * deriv κ t * (a t * b t) + 4 * κ t * (deriv a t * b t + a t * deriv b t)) t := by
    have hp1 : HasDerivAt (fun τ ↦ 2 * κ τ * (a τ * b τ))
        (2 * deriv κ t * (a t * b t) + 2 * κ t * (deriv a t * b t + a t * deriv b t)) t := by
      convert ((hκ_diff t).hasDerivAt.const_mul 2).mul (h1 t) using 1
    have hp2 : HasDerivAt (fun τ ↦ 2 * deriv a τ * deriv b τ)
        (2 * (κ t * a t) * deriv b t + 2 * deriv a t * (κ t * b t)) t := by
      have h := ((hda_diff t).hasDerivAt.const_mul 2).mul (hdb_diff t).hasDerivAt
      rw [ha2 t, hb2 t] at h
      convert h using 1
    convert hp1.add hp2 using 1
    ring
  rw [hdd_eq, hd_eq]
  exact h3.deriv

/-- Products `u₁ = hp₁ * hq₁` and `u₂ = hp₂ * hq₂` of a solution to `IsReducedLinearODE`
satisfy Appell's coupled third-order ODE system `\eqref{eq.u12}`. -/
theorem isAppellSystem_of_isReducedLinearODE
    (c₁ c₂ c₃ : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (h : IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂) :
    IsAppellSystem c₁ c₂ c₃ (fun t ↦ hp₁ t * hq₁ t) (fun t ↦ hp₂ t * hq₂ t) := by
  rcases contDiff_three_of_isReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂ h with
    ⟨hp1, hp2, hq1, hq2⟩
  rw [isReducedLinearODE_def] at h
  rcases h with ⟨_, _, _, _, hode⟩
  rw [isAppellSystem_def]
  have hu1 : ContDiff ℝ 3 (fun t ↦ hp₁ t * hq₁ t) := hp1.mul hq1
  have hu2 : ContDiff ℝ 3 (fun t ↦ hp₂ t * hq₂ t) := hp2.mul hq2
  refine ⟨hu1, hu2, fun t ↦ ?_⟩
  let u₁ : ℝ → ℂ := fun τ ↦ hp₁ τ * hq₁ τ
  let u₂ : ℝ → ℂ := fun τ ↦ hp₂ τ * hq₂ τ
  let κ₁ : ℝ → ℂ := fun τ ↦ 2 * (u₁ τ + u₂ τ) + 2 * c₂ + c₃ - c₁ ^ 2 / 4
  let κ₂ : ℝ → ℂ := fun τ ↦ 2 * (u₁ τ + u₂ τ) + c₂ + 2 * c₃ - c₁ ^ 2 / 4
  have hκ1_cd : ContDiff ℝ 1 κ₁ :=
    ((((contDiff_const.mul ((hu1.add hu2).of_le (by norm_num))).add contDiff_const).add
      contDiff_const).sub contDiff_const)
  have hκ2_cd : ContDiff ℝ 1 κ₂ :=
    ((((contDiff_const.mul ((hu1.add hu2).of_le (by norm_num))).add contDiff_const).add
      contDiff_const).sub contDiff_const)
  have hsum : HasDerivAt (fun τ ↦ u₁ τ + u₂ τ) (deriv u₁ t + deriv u₂ t) t := by
    convert ((hu1.differentiable (by norm_num) t).hasDerivAt).add
      ((hu2.differentiable (by norm_num) t).hasDerivAt) using 1
  have hdκ1 : deriv κ₁ t = 2 * (deriv u₁ t + deriv u₂ t) :=
    ((((hsum.const_mul 2).add_const (2 * c₂)).add_const c₃).sub_const (c₁ ^ 2 / 4)).deriv
  have hdκ2 : deriv κ₂ t = 2 * (deriv u₁ t + deriv u₂ t) :=
    ((((hsum.const_mul 2).add_const c₂).add_const (2 * c₃)).sub_const (c₁ ^ 2 / 4)).deriv
  have h3_1 := appell_third_deriv_formula hp1 hq1 hκ1_cd
    (fun τ ↦ (hode τ).1) (fun τ ↦ (hode τ).2.2.1) t
  have h3_2 := appell_third_deriv_formula hp2 hq2 hκ2_cd
    (fun τ ↦ (hode τ).2.1) (fun τ ↦ (hode τ).2.2.2) t
  change deriv (deriv (deriv u₁)) t -
      (8 * u₁ t + 8 * u₂ t + 8 * c₂ + 4 * c₃ - c₁ ^ 2) * deriv u₁ t -
      4 * (deriv u₁ t + deriv u₂ t) * u₁ t = 0 ∧
    deriv (deriv (deriv u₂)) t -
      (8 * u₁ t + 8 * u₂ t + 4 * c₂ + 8 * c₃ - c₁ ^ 2) * deriv u₂ t -
      4 * (deriv u₁ t + deriv u₂ t) * u₂ t = 0
  rw [h3_1, h3_2, hdκ1, hdκ2]
  constructor <;> ring

private theorem deriv_linear_comb (a b : ℂ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (t : ℝ) :
    deriv (fun τ ↦ a * f τ + b * g τ) t = a * deriv f t + b * deriv g t ∧
    deriv (deriv (deriv (fun τ ↦ a * f τ + b * g τ))) t =
      a * deriv (deriv (deriv f)) t + b * deriv (deriv (deriv g)) t := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    (contDiff_succ_deriv hf).differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) :=
    (contDiff_succ_deriv hg).differentiable (by norm_num)
  have hf3 : Differentiable ℝ (deriv (deriv f)) :=
    (contDiff_succ_deriv (contDiff_succ_deriv hf)).differentiable (by norm_num)
  have hg3 : Differentiable ℝ (deriv (deriv g)) :=
    (contDiff_succ_deriv (contDiff_succ_deriv hg)).differentiable (by norm_num)
  have hd1 : deriv (fun τ ↦ a * f τ + b * g τ) = fun τ ↦ a * deriv f τ + b * deriv g τ :=
    funext fun τ ↦
      (((hf1 τ).hasDerivAt.const_mul a).add ((hg1 τ).hasDerivAt.const_mul b)).deriv
  have hd2 : deriv (deriv (fun τ ↦ a * f τ + b * g τ)) =
      fun τ ↦ a * deriv (deriv f) τ + b * deriv (deriv g) τ := by
    rw [hd1]
    exact funext fun τ ↦
      (((hf2 τ).hasDerivAt.const_mul a).add ((hg2 τ).hasDerivAt.const_mul b)).deriv
  have hd3 : deriv (deriv (deriv (fun τ ↦ a * f τ + b * g τ))) t =
      a * deriv (deriv (deriv f)) t + b * deriv (deriv (deriv g)) t := by
    rw [hd2]
    exact (((hf3 t).hasDerivAt.const_mul a).add ((hg3 t).hasDerivAt.const_mul b)).deriv
  exact ⟨congrFun hd1 t, hd3⟩

/-- Equivalence between Appell's system `\eqref{eq.u12}` for `(u₁, u₂)` and the coupled
`(u, v)` system `\eqref{eq.uv.t}` under `u = u₁ + u₂`, `v = u₁ - u₂`. -/
theorem isUVSystem_iff_isAppellSystem
    (c₁ c₂ c₃ : ℂ) (u₁ u₂ : ℝ → ℂ) :
    IsAppellSystem c₁ c₂ c₃ u₁ u₂ ↔
      IsUVSystem c₁ c₂ c₃ (fun t ↦ u₁ t + u₂ t) (fun t ↦ u₁ t - u₂ t) := by
  rw [isAppellSystem_def, isUVSystem_def]
  have hcd_iff : ContDiff ℝ 3 u₁ ∧ ContDiff ℝ 3 u₂ ↔
      ContDiff ℝ 3 (fun t ↦ u₁ t + u₂ t) ∧ ContDiff ℝ 3 (fun t ↦ u₁ t - u₂ t) := by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.add h2, h1.sub h2⟩
    · rintro ⟨hu, hv⟩
      have h1eq : u₁ = fun t ↦ (1 / 2 : ℂ) * ((u₁ t + u₂ t) + (u₁ t - u₂ t)) := by
        ext t; ring
      have h2eq : u₂ = fun t ↦ (1 / 2 : ℂ) * ((u₁ t + u₂ t) - (u₁ t - u₂ t)) := by
        ext t; ring
      exact ⟨h1eq ▸ contDiff_const.mul (hu.add hv), h2eq ▸ contDiff_const.mul (hu.sub hv)⟩
  have hderivs : ∀ (h1 : ContDiff ℝ 3 u₁) (h2 : ContDiff ℝ 3 u₂) (t : ℝ),
      (deriv (fun τ ↦ u₁ τ + u₂ τ) t = deriv u₁ t + deriv u₂ t ∧
       deriv (fun τ ↦ u₁ τ - u₂ τ) t = deriv u₁ t - deriv u₂ t) ∧
      (deriv (deriv (deriv (fun τ ↦ u₁ τ + u₂ τ))) t =
         deriv (deriv (deriv u₁)) t + deriv (deriv (deriv u₂)) t ∧
       deriv (deriv (deriv (fun τ ↦ u₁ τ - u₂ τ))) t =
         deriv (deriv (deriv u₁)) t - deriv (deriv (deriv u₂)) t) := by
    intro h1 h2 t
    have ha := deriv_linear_comb 1 1 h1 h2 t
    have hs := deriv_linear_comb 1 (-1) h1 h2 t
    have hadd : (fun τ ↦ (1 : ℂ) * u₁ τ + (1 : ℂ) * u₂ τ) = (fun τ ↦ u₁ τ + u₂ τ) := by
      ext τ; ring
    have hsub : (fun τ ↦ (1 : ℂ) * u₁ τ + (-1 : ℂ) * u₂ τ) = (fun τ ↦ u₁ τ - u₂ τ) := by
      ext τ; ring
    rw [hadd] at ha
    rw [hsub] at hs
    exact ⟨⟨by linear_combination ha.1, by linear_combination hs.1⟩,
      ⟨by linear_combination ha.2, by linear_combination hs.2⟩⟩
  constructor
  · rintro ⟨h1, h2, hode⟩
    obtain ⟨hu, hv⟩ := hcd_iff.mp ⟨h1, h2⟩
    refine ⟨hu, hv, fun t ↦ ?_⟩
    obtain ⟨⟨hd1, hd2⟩, ⟨hddd1, hddd2⟩⟩ := hderivs h1 h2 t
    obtain ⟨e1, e2⟩ := hode t
    change deriv (deriv (deriv (fun τ ↦ u₁ τ + u₂ τ))) t +
        (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 12 * (u₁ t + u₂ t)) *
          deriv (fun τ ↦ u₁ τ + u₂ τ) t =
        2 * (c₂ - c₃) * deriv (fun τ ↦ u₁ τ - u₂ τ) t ∧
      deriv (deriv (deriv (fun τ ↦ u₁ τ - u₂ τ))) t +
        (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 8 * (u₁ t + u₂ t)) *
          deriv (fun τ ↦ u₁ τ - u₂ τ) t =
        2 * (c₂ - c₃ + 2 * (u₁ t - u₂ t)) * deriv (fun τ ↦ u₁ τ + u₂ τ) t
    rw [hd1, hd2, hddd1, hddd2]
    constructor
    · linear_combination e1 + e2
    · linear_combination e1 - e2
  · rintro ⟨hu, hv, hode⟩
    obtain ⟨h1, h2⟩ := hcd_iff.mpr ⟨hu, hv⟩
    refine ⟨h1, h2, fun t ↦ ?_⟩
    obtain ⟨⟨hd1, hd2⟩, ⟨hddd1, hddd2⟩⟩ := hderivs h1 h2 t
    obtain ⟨f1, f2⟩ := hode t
    change deriv (deriv (deriv (fun τ ↦ u₁ τ + u₂ τ))) t +
        (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 12 * (u₁ t + u₂ t)) *
          deriv (fun τ ↦ u₁ τ + u₂ τ) t =
        2 * (c₂ - c₃) * deriv (fun τ ↦ u₁ τ - u₂ τ) t at f1
    change deriv (deriv (deriv (fun τ ↦ u₁ τ - u₂ τ))) t +
        (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 8 * (u₁ t + u₂ t)) *
          deriv (fun τ ↦ u₁ τ - u₂ τ) t =
        2 * (c₂ - c₃ + 2 * (u₁ t - u₂ t)) * deriv (fun τ ↦ u₁ τ + u₂ τ) t at f2
    rw [hd1, hd2, hddd1] at f1
    rw [hd1, hd2, hddd2] at f2
    dsimp only
    constructor
    · linear_combination (1 / 2 : ℂ) * (f1 + f2)
    · linear_combination (1 / 2 : ℂ) * (f1 - f2)

/-- When `v = (c₃ - c₂) / 2` is constant, the `(u, v)` system integrates once to the
second-order ODE `\eqref{u.dt2}`. -/
theorem secondOrderWeierstrass_of_isUVSystem
    (c₁ c₂ c₃ : ℂ) (u v : ℝ → ℂ)
    (huv : IsUVSystem c₁ c₂ c₃ u v)
    (hv : ∀ t, v t = (c₃ - c₂) / 2) :
    ∀ t,
      deriv (deriv u) t + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t - 6 * u t ^ 2 =
        deriv (deriv u) 0 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0 - 6 * u 0 ^ 2 := by
  rw [isUVSystem_def] at huv
  rcases huv with ⟨hu, _, hode⟩
  have hveq : v = fun _ ↦ (c₃ - c₂) / 2 := funext hv
  have hdv : ∀ t, deriv v t = 0 := fun t ↦ by rw [hveq]; exact deriv_const t _
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu3 : Differentiable ℝ (deriv (deriv u)) :=
    (contDiff_succ_deriv (contDiff_succ_deriv hu)).differentiable (by norm_num)
  let g : ℝ → ℂ := fun t ↦
    deriv (deriv u) t + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t - 6 * u t ^ 2
  have hg_deriv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hd := ((hu3 t).hasDerivAt.add
      ((hu1 t).hasDerivAt.const_mul (c₁ ^ 2 - 6 * c₂ - 6 * c₃))).sub
      (((hu1 t).hasDerivAt.pow 2).const_mul 6)
    have heq : deriv (deriv (deriv u)) t +
        (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * deriv u t -
        6 * (↑2 * u t ^ (2 - 1) * deriv u t) = 0 := by
      have h1 := (hode t).1
      rw [hdv t, mul_zero] at h1
      linear_combination h1
    exact heq ▸ hd
  exact fun t ↦ is_const_of_deriv_eq_zero
    (fun τ ↦ (hg_deriv τ).differentiableAt) (fun τ ↦ (hg_deriv τ).deriv) t 0

/-- Integrating the second-order ODE `u'' + A u - 6 u² = hc₁` once yields the first-order
Weierstrass cubic ODE `(u')² = 4 u³ - A u² + 2 hc₁ u + hc₂`. -/
theorem isWeierstrassODE_of_secondOrderWeierstrass
    (A hc₁ : ℂ) (u : ℝ → ℂ)
    (hu : ContDiff ℝ 2 u)
    (hode : ∀ t, deriv (deriv u) t + A * u t - 6 * u t ^ 2 = hc₁) :
    ∃ hc₂ : ℂ, ∀ t,
      deriv u t ^ 2 = 4 * u t ^ 3 - A * u t ^ 2 + 2 * hc₁ * u t + hc₂ := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu2 : Differentiable ℝ (deriv u) :=
    (contDiff_succ_deriv hu).differentiable (by norm_num)
  let h : ℝ → ℂ := fun t ↦
    deriv u t ^ 2 - (4 * u t ^ 3 - A * u t ^ 2 + 2 * hc₁ * u t)
  have hh_deriv : ∀ t, HasDerivAt h 0 t := by
    intro t
    have hd := ((hu2 t).hasDerivAt.pow 2).sub
      ((((((hu1 t).hasDerivAt.pow 3).const_mul 4).sub
        (((hu1 t).hasDerivAt.pow 2).const_mul A)).add
        ((hu1 t).hasDerivAt.const_mul (2 * hc₁))))
    have heq : ↑2 * deriv u t ^ (2 - 1) * deriv (deriv u) t -
        (4 * (↑3 * u t ^ (3 - 1) * deriv u t) -
          A * (↑2 * u t ^ (2 - 1) * deriv u t) +
          2 * hc₁ * deriv u t) = 0 := by
      have ht := hode t
      linear_combination 2 * deriv u t * ht
    exact heq ▸ hd
  have hh_const : ∀ t, h t = h 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun τ ↦ (hh_deriv τ).differentiableAt)
      (fun τ ↦ (hh_deriv τ).deriv) t 0
  refine ⟨h 0, fun t ↦ ?_⟩
  linear_combination hh_const t

/-- When `v = (c₃ - c₂) / 2`, any solution `u` of `IsUVSystem` satisfies
`IsWeierstrassODE c₁ c₂ c₃ hc₁ hc₂ u` for suitable integration constants `hc₁, hc₂`. -/
theorem isWeierstrassODE_of_isUVSystem
    (c₁ c₂ c₃ : ℂ) (u v : ℝ → ℂ)
    (huv : IsUVSystem c₁ c₂ c₃ u v)
    (hv : ∀ t, v t = (c₃ - c₂) / 2) :
    ∃ hc₁ hc₂ : ℂ, IsWeierstrassODE c₁ c₂ c₃ hc₁ hc₂ u := by
  have hu2 : ContDiff ℝ 2 u := (isUVSystem_def c₁ c₂ c₃ u v ▸ huv).1.of_le (by norm_num)
  have hu1 : Differentiable ℝ u := hu2.differentiable (by norm_num)
  let hc₁ := deriv (deriv u) 0 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0 - 6 * u 0 ^ 2
  have h2nd := secondOrderWeierstrass_of_isUVSystem c₁ c₂ c₃ u v huv hv
  obtain ⟨hc₂, h1st⟩ :=
    isWeierstrassODE_of_secondOrderWeierstrass (c₁ ^ 2 - 6 * c₂ - 6 * c₃) hc₁ u hu2 h2nd
  simp only [isWeierstrassODE_def]
  exact ⟨hc₁, hc₂, hu1, h1st⟩

/-! ### Two-gap one-phase ODEs (Section 3.3) -/

/-- Bootstraps `ContDiff ℝ 3` regularity of solutions `(u, v)` to `IsUVSystem` to
`ContDiff ℝ 5`. -/
theorem contDiff_five_of_isUVSystem
    (c₁ c₂ c₃ : ℂ) (u v : ℝ → ℂ) (huv : IsUVSystem c₁ c₂ c₃ u v) :
    ContDiff ℝ 5 u ∧ ContDiff ℝ 5 v := by
  rw [isUVSystem_def] at huv
  rcases huv with ⟨hu3, hv3, hode⟩
  have hu_diff : Differentiable ℝ u := hu3.differentiable (by norm_num)
  have hv_diff : Differentiable ℝ v := hv3.differentiable (by norm_num)
  have hdu2 : ContDiff ℝ 2 (deriv u) := contDiff_succ_deriv hu3
  have hdv2 : ContDiff ℝ 2 (deriv v) := contDiff_succ_deriv hv3
  have hdu_diff : Differentiable ℝ (deriv u) := hdu2.differentiable (by norm_num)
  have hdv_diff : Differentiable ℝ (deriv v) := hdv2.differentiable (by norm_num)
  have hddu_diff : Differentiable ℝ (deriv (deriv u)) :=
    (contDiff_succ_deriv hdu2).differentiable (by norm_num)
  have hddv_diff : Differentiable ℝ (deriv (deriv v)) :=
    (contDiff_succ_deriv hdv2).differentiable (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu3.of_le (by norm_num)
  have hv2 : ContDiff ℝ 2 v := hv3.of_le (by norm_num)
  have hdddu_eq : deriv (deriv (deriv u)) =
      fun t ↦ 2 * (c₂ - c₃) * deriv v t -
        (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 12 * u t) * deriv u t := by
    ext t
    linear_combination (hode t).1
  have hdddv_eq : deriv (deriv (deriv v)) =
      fun t ↦ 2 * (c₂ - c₃ + 2 * v t) * deriv u t -
        (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 8 * u t) * deriv v t := by
    ext t
    linear_combination (hode t).2
  have hdddu_cd : ContDiff ℝ 2 (deriv (deriv (deriv u))) := by
    rw [hdddu_eq]
    exact (contDiff_const.mul hdv2).sub
      ((contDiff_const.sub (contDiff_const.mul hu2)).mul hdu2)
  have hdddv_cd : ContDiff ℝ 2 (deriv (deriv (deriv v))) := by
    rw [hdddv_eq]
    exact ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul hv2))).mul hdu2).sub
      ((contDiff_const.sub (contDiff_const.mul hu2)).mul hdv2)
  exact ⟨contDiff_of_deriv hu_diff (contDiff_of_deriv hdu_diff
      (contDiff_of_deriv hddu_diff hdddu_cd)),
    contDiff_of_deriv hv_diff (contDiff_of_deriv hdv_diff
      (contDiff_of_deriv hddv_diff hdddv_cd))⟩

private theorem v_eq_of_isUVSystem_aux
    (c₁ c₂ c₃ : ℂ) (u v : ℝ → ℂ)
    (huv : IsUVSystem c₁ c₂ c₃ u v) (hc : c₃ ≠ c₂) :
    let C₁ := v 0 - (1 / (2 * (c₂ - c₃))) *
      (deriv (deriv u) 0 - 6 * u 0 ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0)
    ∀ t,
      v t = (1 / (2 * (c₂ - c₃))) *
        (deriv (deriv u) t - 6 * u t ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t) + C₁ := by
  rw [isUVSystem_def] at huv
  rcases huv with ⟨hu, hv, hode⟩
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu3 : Differentiable ℝ (deriv (deriv u)) :=
    (contDiff_succ_deriv (contDiff_succ_deriv hu)).differentiable (by norm_num)
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  let k := 1 / (2 * (c₂ - c₃))
  let g : ℝ → ℂ := fun t ↦
    v t - k * (deriv (deriv u) t - 6 * u t ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t)
  have hne : 2 * (c₂ - c₃) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hc.symm)
  have hg_deriv : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hd := (hv1 t).hasDerivAt.sub
      ((((hu3 t).hasDerivAt.sub (((hu1 t).hasDerivAt.pow 2).const_mul 6)).add
        ((hu1 t).hasDerivAt.const_mul (c₁ ^ 2 - 6 * c₂ - 6 * c₃))).const_mul k)
    have heq : deriv v t - k * (deriv (deriv (deriv u)) t -
        6 * (↑2 * u t ^ (2 - 1) * deriv u t) +
        (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * deriv u t) = 0 := by
      have h1 := (hode t).1
      dsimp only [k]
      field_simp
      linear_combination -h1
    exact heq ▸ hd
  have hg_const : ∀ t, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun τ ↦ (hg_deriv τ).differentiableAt)
      (fun τ ↦ (hg_deriv τ).deriv) t 0
  intro C₁ t
  linear_combination hg_const t

/-- When `c₃ ≠ c₂`, any solution `(u, v)` of `IsUVSystem` satisfies the explicit differential
relation `\eqref{v.u}` and the fourth-order two-gap ODE `\eqref{eq.stat.g2}`. -/
theorem isTwoGapODE_of_isUVSystem
    (c₁ c₂ c₃ : ℂ) (u v : ℝ → ℂ)
    (huv : IsUVSystem c₁ c₂ c₃ u v) (hc : c₃ ≠ c₂) :
    let A := c₁ ^ 2 - 6 * (c₃ + c₂)
    let B := c₃ - c₂
    let C₁ := v 0 - (1 / (2 * (c₂ - c₃))) *
      (deriv (deriv u) 0 - 6 * u 0 ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0)
    (∀ t,
      v t = (1 / (2 * (c₂ - c₃))) *
        (deriv (deriv u) t - 6 * u t ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t) + C₁) ∧
    ∃ C₂ : ℂ, IsTwoGapODE A B C₁ C₂ u := by
  have hu4 : ContDiff ℝ 4 u := (contDiff_five_of_isUVSystem c₁ c₂ c₃ u v huv).1.of_le (by norm_num)
  intro A B C₁
  have hv_eq := v_eq_of_isUVSystem_aux c₁ c₂ c₃ u v huv hc
  refine ⟨hv_eq, ?_⟩
  have hv_eq' : ∀ t,
      v t = (1 / (2 * (c₂ - c₃))) * (deriv (deriv u) t - 6 * u t ^ 2 + A * u t) + C₁ :=
    fun t ↦ by rw [hv_eq t]; dsimp only [A, C₁]; ring
  generalize C₁ = C1v at hv_eq' ⊢
  rw [isUVSystem_def] at huv
  rcases huv with ⟨_, hv3, hode⟩
  have hu1 : Differentiable ℝ u := hu4.differentiable (by norm_num)
  have hu2 : Differentiable ℝ (deriv u) :=
    (contDiff_succ_deriv hu4).differentiable (by norm_num)
  have hu3 : Differentiable ℝ (deriv (deriv u)) :=
    (contDiff_succ_deriv (contDiff_succ_deriv hu4)).differentiable (by norm_num)
  have hu4d : Differentiable ℝ (deriv (deriv (deriv u))) :=
    (contDiff_succ_deriv (contDiff_succ_deriv (contDiff_succ_deriv hu4))).differentiable
      (by norm_num)
  have hv1 : Differentiable ℝ v := hv3.differentiable (by norm_num)
  have hv3d : Differentiable ℝ (deriv (deriv v)) :=
    (contDiff_succ_deriv (contDiff_succ_deriv hv3)).differentiable (by norm_num)
  let k := 1 / (2 * (c₂ - c₃))
  let w : ℝ → ℂ := fun t ↦
    k * (deriv (deriv u) t - 6 * u t ^ 2 + A * u t) + C1v
  have hvw : v = w := funext hv_eq'
  have hw1 : ∀ t,
      HasDerivAt w
        (k * (deriv (deriv (deriv u)) t - 12 * u t * deriv u t + A * deriv u t)) t := by
    intro t
    convert ((((hu3 t).hasDerivAt.sub (((hu1 t).hasDerivAt.pow 2).const_mul 6)).add
      ((hu1 t).hasDerivAt.const_mul A)).const_mul k).add_const C1v using 1
    ring
  have hdw_eq : deriv w = fun t ↦
      k * (deriv (deriv (deriv u)) t - 12 * u t * deriv u t + A * deriv u t) :=
    funext fun t ↦ (hw1 t).deriv
  have hw2 : ∀ t,
      HasDerivAt (deriv w)
        (k * (deriv (deriv (deriv (deriv u))) t - 12 * deriv u t ^ 2 -
          12 * u t * deriv (deriv u) t + A * deriv (deriv u) t)) t := by
    intro t
    rw [hdw_eq]
    convert (((hu4d t).hasDerivAt.sub
      (((hu1 t).hasDerivAt.mul (hu2 t).hasDerivAt).const_mul 12)).add
      ((hu2 t).hasDerivAt.const_mul A)).const_mul k using 1
    · ext τ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring
    · ring
  have hddv_eq : ∀ t, deriv (deriv v) t =
      k * (deriv (deriv (deriv (deriv u))) t - 12 * deriv u t ^ 2 -
        12 * u t * deriv (deriv u) t + A * deriv (deriv u) t) := fun t ↦ by
    rw [hvw]
    exact (hw2 t).deriv
  let H : ℝ → ℂ := fun t ↦
    deriv (deriv v) t + A * v t +
      k * (-8 * u t * deriv (deriv u) t + 2 * deriv u t ^ 2 +
        40 * u t ^ 3 - 6 * A * u t ^ 2) +
      (2 * B - 4 * C1v) * u t
  have hne : 2 * (c₂ - c₃) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hc.symm)
  have hH_deriv : ∀ t, HasDerivAt H 0 t := by
    intro t
    have hpoly : HasDerivAt
        (fun τ ↦ -8 * u τ * deriv (deriv u) τ + 2 * deriv u τ ^ 2 +
          40 * u τ ^ 3 - 6 * A * u τ ^ 2)
        (-8 * deriv u t * deriv (deriv u) t - 8 * u t * deriv (deriv (deriv u)) t +
          4 * deriv u t * deriv (deriv u) t + 120 * u t ^ 2 * deriv u t -
          12 * A * u t * deriv u t) t := by
      have ht12 : HasDerivAt (fun τ ↦ -8 * u τ * deriv (deriv u) τ + 2 * deriv u τ ^ 2)
          (-8 * deriv u t * deriv (deriv u) t - 8 * u t * deriv (deriv (deriv u)) t +
            4 * deriv u t * deriv (deriv u) t) t := by
        convert (((hu1 t).hasDerivAt.const_mul (-8)).mul (hu3 t).hasDerivAt).add
          (((hu2 t).hasDerivAt.pow 2).const_mul 2) using 1
        ring
      have ht34 : HasDerivAt (fun τ ↦ 40 * u τ ^ 3 - 6 * A * u τ ^ 2)
          (120 * u t ^ 2 * deriv u t - 12 * A * u t * deriv u t) t := by
        convert (((hu1 t).hasDerivAt.pow 3).const_mul 40).sub
          (((hu1 t).hasDerivAt.pow 2).const_mul (6 * A)) using 1
        ring
      convert ht12.add ht34 using 1
      · ext τ
        simp only [Pi.add_apply]
        ring
      · ring
    have hfull : HasDerivAt H
        (deriv (deriv (deriv v)) t + A * deriv v t +
          k * (-8 * deriv u t * deriv (deriv u) t -
            8 * u t * deriv (deriv (deriv u)) t +
            4 * deriv u t * deriv (deriv u) t + 120 * u t ^ 2 * deriv u t -
            12 * A * u t * deriv u t) +
          (2 * B - 4 * C1v) * deriv u t) t := by
      convert (((hv3d t).hasDerivAt.add ((hv1 t).hasDerivAt.const_mul A)).add
        (hpoly.const_mul k)).add ((hu1 t).hasDerivAt.const_mul (2 * B - 4 * C1v)) using 1
    have hzero :
        deriv (deriv (deriv v)) t + A * deriv v t +
          k * (-8 * deriv u t * deriv (deriv u) t -
            8 * u t * deriv (deriv (deriv u)) t +
            4 * deriv u t * deriv (deriv u) t + 120 * u t ^ 2 * deriv u t -
            12 * A * u t * deriv u t) +
          (2 * B - 4 * C1v) * deriv u t = 0 := by
      have hdddv_t : deriv (deriv (deriv v)) t =
          2 * (c₂ - c₃ + 2 * v t) * deriv u t -
            (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 8 * u t) * deriv v t := by
        linear_combination (hode t).2
      have hvt : v t = w t := congrFun hvw t
      have hdvt : deriv v t = deriv w t := congrFun (congrArg deriv hvw) t
      rw [hdddv_t, hvt, hdvt, hdw_eq]
      dsimp only [w, k, A, B]
      field_simp
      ring
    exact hzero ▸ hfull
  have hH_const : ∀ t, H t = H 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun τ ↦ (hH_deriv τ).differentiableAt)
      (fun τ ↦ (hH_deriv τ).deriv) t 0
  have hH_eval : ∀ t,
      (-2 * B) * H t =
        (deriv (deriv (deriv (deriv u))) t - 20 * u t * deriv (deriv u) t -
          10 * deriv u t ^ 2 + 40 * u t ^ 3) +
        2 * A * (deriv (deriv u) t - 6 * u t ^ 2) +
        (A ^ 2 - 4 * B ^ 2 + 8 * C1v * B) * u t - 2 * A * B * C1v := by
    intro t
    have hvt : v t = w t := congrFun hvw t
    dsimp only [H]
    rw [hddv_eq t, hvt]
    dsimp only [w, k, A, B]
    field_simp
    ring
  let I₁0 := deriv (deriv u) 0 - 6 * u 0 ^ 2
  let I₂0 := deriv (deriv (deriv (deriv u))) 0 - 20 * u 0 * deriv (deriv u) 0 -
    10 * deriv u 0 ^ 2 + 40 * u 0 ^ 3
  let C₂ := -(I₂0 + 2 * A * I₁0 + (A ^ 2 - 4 * B ^ 2 + 8 * C1v * B) * u 0)
  refine ⟨C₂, ?_⟩
  rw [isTwoGapODE_def]
  refine ⟨hu4, fun t ↦ ?_⟩
  have ht := hH_eval t
  have h0 := hH_eval 0
  rw [hH_const t] at ht
  dsimp only [C₂, I₁0, I₂0]
  linear_combination h0 - ht

/-- Equivalence between `IsTwoGapODE` and the expanded fourth-order ODE `\eqref{u.t4}`
(with the repaired `4 * c₃ ^ 2` coefficient). -/
theorem isTwoGapODE_expanded_iff
    (c₁ c₂ c₃ C₁ C₂ : ℂ) (u : ℝ → ℂ) :
    IsTwoGapODE (c₁ ^ 2 - 6 * (c₃ + c₂)) (c₃ - c₂) C₁ C₂ u ↔
      ContDiff ℝ 4 u ∧
        ∀ t,
          let ut := deriv u t
          let utt := deriv (deriv u) t
          let utttt := deriv (deriv (deriv (deriv u))) t
          utttt + 2 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 10 * u t) * utt - 10 * ut ^ 2 +
            40 * u t ^ 3 - 12 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t ^ 2 +
            (c₁ ^ 4 - 12 * c₁ ^ 2 * (c₂ + c₃) +
              8 * (4 * c₂ ^ 2 + 10 * c₂ * c₃ + 4 * c₃ ^ 2 - C₁ * c₂ + C₁ * c₃)) * u t +
            C₂ = 0 := by
  rw [isTwoGapODE_def]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  dsimp only
  have hring :
      (deriv (deriv (deriv (deriv u))) t - 20 * u t * deriv (deriv u) t -
        10 * deriv u t ^ 2 + 40 * u t ^ 3) +
      2 * (c₁ ^ 2 - 6 * (c₃ + c₂)) * (deriv (deriv u) t - 6 * u t ^ 2) +
      ((c₁ ^ 2 - 6 * (c₃ + c₂)) ^ 2 - 4 * (c₃ - c₂) ^ 2 +
        8 * C₁ * (c₃ - c₂)) * u t + C₂ =
      deriv (deriv (deriv (deriv u))) t +
        2 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 10 * u t) * deriv (deriv u) t -
        10 * deriv u t ^ 2 + 40 * u t ^ 3 -
        12 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t ^ 2 +
        (c₁ ^ 4 - 12 * c₁ ^ 2 * (c₂ + c₃) +
          8 * (4 * c₂ ^ 2 + 10 * c₂ * c₃ + 4 * c₃ ^ 2 - C₁ * c₂ + C₁ * c₃)) * u t +
        C₂ := by
    ring
  rw [hring]

/-- Exact difference between the printed fourth-order polynomial in `\eqref{u.t4}` (with
`4 * c₃ ^ 3`) and the true expansion of `\eqref{eq.stat.g2}` (with `4 * c₃ ^ 2`). -/
theorem twoGapODE_printed_c3_cube_discrepancy
    (c₁ c₂ c₃ C₁ C₂ : ℂ) (u : ℝ → ℂ) (t : ℝ) :
    let ut := deriv u t
    let utt := deriv (deriv u) t
    let utttt := deriv (deriv (deriv (deriv u))) t
    (utttt + 2 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 10 * u t) * utt - 10 * ut ^ 2 +
        40 * u t ^ 3 - 12 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t ^ 2 +
        (c₁ ^ 4 - 12 * c₁ ^ 2 * (c₂ + c₃) +
          8 * (4 * c₂ ^ 2 + 10 * c₂ * c₃ + 4 * c₃ ^ 3 - C₁ * c₂ + C₁ * c₃)) * u t + C₂) -
      (utttt + 2 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 10 * u t) * utt - 10 * ut ^ 2 +
        40 * u t ^ 3 - 12 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t ^ 2 +
        (c₁ ^ 4 - 12 * c₁ ^ 2 * (c₂ + c₃) +
          8 * (4 * c₂ ^ 2 + 10 * c₂ * c₃ + 4 * c₃ ^ 2 - C₁ * c₂ + C₁ * c₃)) * u t + C₂) =
      32 * c₃ ^ 2 * (c₃ - 1) * u t := by
  dsimp only
  ring

private theorem sech_complex_second_deriv :
    let f : ℝ → ℂ := fun t ↦ (Real.cosh t : ℂ)⁻¹
    ContDiff ℝ 2 f ∧
      ∀ t, deriv (deriv f) t = (-2 * f t ^ 2 + 1) * f t := by
  let c : ℝ → ℂ := fun t ↦ (Real.cosh t : ℂ)
  let s : ℝ → ℂ := fun t ↦ (Real.sinh t : ℂ)
  let f : ℝ → ℂ := fun t ↦ (c t)⁻¹
  have hc_ne : ∀ t, c t ≠ 0 := fun t ↦
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos t).ne'
  have hc_cd : ContDiff ℝ 2 c :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cosh
  have hf_cd : ContDiff ℝ 2 f := hc_cd.inv hc_ne
  have hc_deriv : ∀ t, HasDerivAt c (s t) t := fun t ↦
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cosh t)
  have hs_deriv : ∀ t, HasDerivAt s (c t) t := fun t ↦
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sinh t)
  have hf_deriv : ∀ t, HasDerivAt f (-s t * (c t ^ 2)⁻¹) t := fun t ↦ by
    convert (hc_deriv t).inv (hc_ne t) using 1
    ring
  have hdf_eq : deriv f = fun t ↦ -s t * (c t ^ 2)⁻¹ :=
    funext fun t ↦ (hf_deriv t).deriv
  refine ⟨hf_cd, fun t ↦ ?_⟩
  have hc2_ne : c t ^ 2 ≠ 0 := pow_ne_zero 2 (hc_ne t)
  have hc2_inv_deriv :
      HasDerivAt (fun τ ↦ (c τ ^ 2)⁻¹) (-(↑2 * c t ^ (2 - 1) * s t) / (c t ^ 2) ^ 2) t :=
    ((hc_deriv t).pow 2).inv hc2_ne
  have h2 : HasDerivAt (fun τ ↦ -s τ * (c τ ^ 2)⁻¹)
      (-c t * (c t ^ 2)⁻¹ +
        (-s t) * (-(↑2 * c t ^ (2 - 1) * s t) / (c t ^ 2) ^ 2)) t :=
    (hs_deriv t).neg.mul hc2_inv_deriv
  change deriv (deriv f) t = (-2 * f t ^ 2 + 1) * f t
  rw [hdf_eq, h2.deriv]
  have hcs : c t ^ 2 - s t ^ 2 = 1 := by
    have hr := congrArg (fun x : ℝ ↦ (x : ℂ)) (Real.cosh_sq_sub_sinh_sq t)
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one] at hr
    exact hr
  dsimp only [f]
  have hc_ne_t : c t ≠ 0 := hc_ne t
  field_simp
  linear_combination -2 * c t * hcs

/-- Counterexample on a smooth non-constant solution `(u, v)` of `IsUVSystem` with `c₃ ≠ c₂`
demonstrating that the printed `4 * c₃ ^ 3` term in `\eqref{u.t4}` cannot hold for any
integration constants `(C₁, C₂)` compatible with `\eqref{v.u}`. -/
theorem twoGapODE_printed_c3_cube_counterexample :
    let c₁ : ℂ := 0
    let c₂ : ℂ := -1 / 2
    let c₃ : ℂ := 2
    let hp₁ : ℝ → ℂ := fun t ↦ (Real.cosh t : ℂ)⁻¹
    let hp₂ : ℝ → ℂ := fun _ ↦ 0
    let hq₁ : ℝ → ℂ := fun t ↦ -(Real.cosh t : ℂ)⁻¹
    let hq₂ : ℝ → ℂ := fun _ ↦ 0
    let u : ℝ → ℂ := fun t ↦ hp₁ t * hq₁ t + hp₂ t * hq₂ t
    let v : ℝ → ℂ := fun t ↦ hp₁ t * hq₁ t - hp₂ t * hq₂ t
    IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂ ∧
    IsUVSystem c₁ c₂ c₃ u v ∧
    v 0 ≠ v 1 ∧
    c₃ ≠ c₂ ∧
    ¬ ∃ C₁ C₂ : ℂ,
      (∀ t, v t = (1 / (2 * (c₂ - c₃))) *
        (deriv (deriv u) t - 6 * u t ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t) + C₁) ∧
      ∀ t,
        let ut := deriv u t
        let utt := deriv (deriv u) t
        let utttt := deriv (deriv (deriv (deriv u))) t
        utttt + 2 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃ - 10 * u t) * utt - 10 * ut ^ 2 +
          40 * u t ^ 3 - 12 * (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u t ^ 2 +
          (c₁ ^ 4 - 12 * c₁ ^ 2 * (c₂ + c₃) +
            8 * (4 * c₂ ^ 2 + 10 * c₂ * c₃ + 4 * c₃ ^ 3 - C₁ * c₂ + C₁ * c₃)) * u t +
          C₂ = 0 := by
  intro c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂ u v
  obtain ⟨hf_cd, hf_dd⟩ := sech_complex_second_deriv
  have hred : IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂ := by
    rw [isReducedLinearODE_def]
    refine ⟨hf_cd, contDiff_const, hf_cd.neg, contDiff_const, fun t ↦ ?_⟩
    have hq_eq : hq₁ = -hp₁ := rfl
    have hdd_q : deriv (deriv hq₁) t = -(deriv (deriv hp₁) t) := by
      have hd1 : deriv hq₁ = fun τ ↦ -(deriv hp₁ τ) :=
        funext fun τ ↦ deriv.neg
      rw [hd1]
      exact deriv.neg
    have hdd0 : deriv (deriv (fun _ : ℝ ↦ (0 : ℂ))) t = 0 := by
      have hd0 : deriv (fun _ : ℝ ↦ (0 : ℂ)) = fun _ ↦ 0 :=
        funext fun τ ↦ deriv_const τ 0
      change deriv (deriv (fun _ : ℝ ↦ (0 : ℂ))) t = 0
      rw [hd0, deriv_const]
    dsimp only [c₁, c₂, c₃, hp₂, hq₂]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hf_dd t
      change deriv (deriv hp₁) t = (-2 * hp₁ t ^ 2 + 1) * hp₁ t at h1
      rw [h1]
      dsimp only [hp₁, hq₁]
      ring
    · rw [hdd0]; ring
    · rw [hdd_q]
      have h1 := hf_dd t
      change deriv (deriv hp₁) t = (-2 * hp₁ t ^ 2 + 1) * hp₁ t at h1
      rw [h1]
      dsimp only [hp₁, hq₁]
      ring
    · rw [hdd0]; ring
  have huv : IsUVSystem c₁ c₂ c₃ u v :=
    (isUVSystem_iff_isAppellSystem c₁ c₂ c₃
      (fun t ↦ hp₁ t * hq₁ t) (fun t ↦ hp₂ t * hq₂ t)).mp
      (isAppellSystem_of_isReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂ hred)
  have hc : c₃ ≠ c₂ := by norm_num [c₂, c₃]
  have hu0_ne_u1 : u 0 ≠ u 1 := by
    intro heq
    have hu0 : u 0 = -1 := by simp [u, hp₁, hq₁, hp₂, hq₂]
    have hcosh1 : (1 : ℝ) < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
    have hpos1 : (0 : ℝ) < Real.cosh 1 := Real.cosh_pos 1
    have hsq : Real.cosh 1 ^ 2 ≠ 1 := by nlinarith
    have hcsq : (Real.cosh 1 : ℂ) ^ 2 ≠ 1 := by
      intro h1
      exact hsq (by exact_mod_cast h1)
    have hu1 : u 1 = -((Real.cosh 1 : ℂ) ^ 2)⁻¹ := by
      dsimp only [u, hp₁, hq₁, hp₂, hq₂]
      rw [← inv_pow]
      ring
    rw [hu0, hu1] at heq
    have hinv : ((Real.cosh 1 : ℂ) ^ 2)⁻¹ = 1 := neg_injective heq.symm
    exact hcsq (inv_eq_one.mp hinv)
  have hv0_ne_v1 : v 0 ≠ v 1 := by
    have huv_eq : v = u := by
      ext t; simp [u, v, hp₂, hq₂]
    rwa [huv_eq]
  refine ⟨hred, huv, hv0_ne_v1, hc, ?_⟩
  rintro ⟨C₁', C₂', hv_eq', hprint⟩
  obtain ⟨hv_eq, C₂, h2gap⟩ := isTwoGapODE_of_isUVSystem c₁ c₂ c₃ u v huv hc
  have hC₁_eq : C₁' = v 0 - (1 / (2 * (c₂ - c₃))) *
      (deriv (deriv u) 0 - 6 * u 0 ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0) := by
    have h0 := hv_eq 0
    have h0' := hv_eq' 0
    linear_combination h0 - h0'
  subst hC₁_eq
  have hexp := ((isTwoGapODE_expanded_iff c₁ c₂ c₃ _ C₂ u).mp h2gap).2
  have hdiff : ∀ t, 32 * c₃ ^ 2 * (c₃ - 1) * u t + (C₂' - C₂) = 0 := fun t ↦ by
    have hp := hprint t
    have ht := hexp t
    have hd := twoGapODE_printed_c3_cube_discrepancy c₁ c₂ c₃
      (v 0 - (1 / (2 * (c₂ - c₃))) *
        (deriv (deriv u) 0 - 6 * u 0 ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0))
      C₂ u t
    dsimp only at hp ht hd
    linear_combination hp - ht - hd
  have hd0 := hdiff 0
  have hd1 := hdiff 1
  have hsub : (128 : ℂ) * (u 0 - u 1) = 0 := by
    dsimp only [c₃] at hd0 hd1
    linear_combination hd0 - hd1
  exact hu0_ne_u1 (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (by norm_num)))

/-- Expresses `u₁ = hp₁ * hq₁` and `u₂ = hp₂ * hq₂` in terms of `u`, `I₁ = u'' - 6 u²`,
and `C₁` (`\eqref{eq.uj.g2}`) when `c₃ ≠ c₂`. -/
theorem u1_u2_eq_of_isTwoGapODE
    (c₁ c₂ c₃ : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (h : IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂)
    (hc : c₃ ≠ c₂) :
    let u₁ : ℝ → ℂ := fun t ↦ hp₁ t * hq₁ t
    let u₂ : ℝ → ℂ := fun t ↦ hp₂ t * hq₂ t
    let u : ℝ → ℂ := fun t ↦ u₁ t + u₂ t
    let v : ℝ → ℂ := fun t ↦ u₁ t - u₂ t
    let A := c₁ ^ 2 - 6 * (c₃ + c₂)
    let B := c₃ - c₂
    let I₁ : ℝ → ℂ := fun t ↦ deriv (deriv u) t - 6 * u t ^ 2
    let C₁ := v 0 - (1 / (2 * (c₂ - c₃))) * (I₁ 0 + A * u 0)
    ∀ t,
      u₁ t = -(1 / (4 * B)) * I₁ t + (1 / 2 - A / (4 * B)) * u t + (1 / 2) * C₁ ∧
      u₂ t = (1 / (4 * B)) * I₁ t + (1 / 2 + A / (4 * B)) * u t - (1 / 2) * C₁ := by
  have huv := (isUVSystem_iff_isAppellSystem c₁ c₂ c₃
    (fun t ↦ hp₁ t * hq₁ t) (fun t ↦ hp₂ t * hq₂ t)).mp
    (isAppellSystem_of_isReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂ h)
  have h2g := (isTwoGapODE_of_isUVSystem c₁ c₂ c₃ _ _ huv hc).1
  intro u₁ u₂ u v A B I₁ C₁ t
  have hvt := h2g t
  have hB : B ≠ 0 := sub_ne_zero.mpr hc
  have hC1 :
      v 0 - (1 / (2 * (c₂ - c₃))) *
        (deriv (deriv u) 0 - 6 * u 0 ^ 2 + (c₁ ^ 2 - 6 * c₂ - 6 * c₃) * u 0) = C₁ := by
    dsimp only [C₁, I₁, A]
    ring
  rw [hC1] at hvt
  have hv_def : v t = hp₁ t * hq₁ t - hp₂ t * hq₂ t := rfl
  have huv1 : u₁ t = (u t + v t) / 2 := by dsimp only [u, v]; ring
  have huv2 : u₂ t = (u t - v t) / 2 := by dsimp only [u, v]; ring
  rw [huv1, huv2, hv_def, hvt]
  dsimp only [u, u₁, u₂, I₁, A, B]
  constructor <;> · field_simp; ring

/-- Stationary Schrödinger equations `\eqref{eq.whp.g2}` satisfied by `hp₁, hp₂, hq₁, hq₂`
with potential `2 u`. -/
theorem whp_twoGap_equations
    (c₁ c₂ c₃ : ℂ) (hp₁ hp₂ hq₁ hq₂ : ℝ → ℂ)
    (h : IsReducedLinearODE c₁ c₂ c₃ hp₁ hp₂ hq₁ hq₂) :
    let u : ℝ → ℂ := fun t ↦ hp₁ t * hq₁ t + hp₂ t * hq₂ t
    let A := c₁ ^ 2 - 6 * (c₃ + c₂)
    let B := c₃ - c₂
    ∀ t,
      deriv (deriv hp₁) t - 2 * u t * hp₁ t = -((A + 2 * B) / 4) * hp₁ t ∧
      deriv (deriv hp₂) t - 2 * u t * hp₂ t = -((A - 2 * B) / 4) * hp₂ t ∧
      deriv (deriv hq₁) t - 2 * u t * hq₁ t = -((A + 2 * B) / 4) * hq₁ t ∧
      deriv (deriv hq₂) t - 2 * u t * hq₂ t = -((A - 2 * B) / 4) * hq₂ t := by
  rw [isReducedLinearODE_def] at h
  rcases h with ⟨_, _, _, _, hode⟩
  intro u A B t
  rcases hode t with ⟨h1, h2, h3, h4⟩
  change deriv (deriv hp₁) t = (2 * u t + 2 * c₂ + c₃ - c₁ ^ 2 / 4) * hp₁ t at h1
  change deriv (deriv hp₂) t = (2 * u t + c₂ + 2 * c₃ - c₁ ^ 2 / 4) * hp₂ t at h2
  change deriv (deriv hq₁) t = (2 * u t + 2 * c₂ + c₃ - c₁ ^ 2 / 4) * hq₁ t at h3
  change deriv (deriv hq₂) t = (2 * u t + c₂ + 2 * c₃ - c₁ ^ 2 / 4) * hq₂ t at h4
  rw [h1, h2, h3, h4]
  dsimp only [u, A, B]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end Papers.arxiv_2211_12895
