module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Smeenk, "Geometry of the discrete time
   Euler top and related 3-dimensional birational maps", arXiv:2206.12003 (v1),
   https://arxiv.org/abs/2206.12003. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12003.EllipticSolutions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition

/-!
# Pencil Quadric Rulings, Flow Factorization, and Coefficient Sign Analysis

This module formalizes the geometric factorization of the Hirota–Kimura discrete time Euler top
into two ruling involutions `τ_{ν_1}` and `τ_{ν_2}` acting on ruled quadrics
`H_i = C_1 + λ_i C_3` in the pencil spanned by the cylinders `C_1`, `C_2`, and `C_3`, together
with the tangent-plane bilinear form expansions, the classification of degenerate quadrics in the
pencil, the coefficient sign analysis under both standard and opposite signs of `δ`, the signed
discriminant square root `S_i`, and a concrete non-vacuity witness for Cases (a) and (b).

All results are proved under standard Lean axioms.

## Main declarations

* **Pencil parameters and ruling involutions**:
  `lambdaA`, `lambdaB`, `lambdaA_eq_div`, `lambdaB_eq_div`, `tauA`, `tauB`, `tauA_paramA`,
  `tauB_paramB`, `tauA_neg_comp_paramA`, `tauB_neg_comp_paramB`.
* **Tangent-plane orthogonality and flow factorization**:
  `quadricBilin_pencil_paramA_expand`, `quadricBilin_pencil_paramB_expand`,
  `quadricBilin_pencil_paramA_add`, `quadricBilin_pencil_paramA_sub`,
  `quadricBilin_pencil_paramB_add`, `quadricBilin_pencil_paramB_sub`,
  `line_paramA_mem_pencilQuadric`, `line_paramB_mem_pencilQuadric`, `thm_lamda_i_a`,
  `thm_lamda_i_b`.
* **Parameter ranges, degenerate cases, signs, and `S_i`**:
  `lambdaA_ge_and_gt_inv`, `lambdaB_bounds`, `pencil_degenerate_cases`, `HasOppositeSigns`,
  `hasOppositeSigns_iff_neg`, `pencil_signs_a`, `pencil_signs_b`, `pencilS`, `pencilS_sq`,
  `pencilS_spec_a`, `pencilS_spec_b`, `nonvacuity_case_a_and_b`.

## Source correspondence

Formalizes Section 2.2 (`\ref{Sec:geometric_maps}`) of `Masterarbeit.tex` (arXiv:2206.12003v1):
- Maps `τ^σ_{ν_1}`, `τ^σ_{ν_2}` (`\ref{tau1}`–`\ref{tau2}`) and tangent-plane equations
  (`\ref{lamdaeq_a}`–`\ref{lamdaeq_b}`).
- Theorem `\ref{Thm:lamda_i}` (`\ref{composition_tau}`) expressing the discrete flow as the
  composition of two ruling maps on pencil quadrics `H_i = C_1 + λ_i C_3`.
- Parameter ranges for `λ_i`, classification of degenerate pencil quadrics, Lemma
  `\ref{lemma:signs}`, and signed discriminant square root `S_i` (`\ref{S_i}`).

## Formalization Notes

- Section 2.2 (`\ref{lamdaeq_a}`, `\ref{lamdaeq_b}`, and line 453 of `Masterarbeit.tex`,
  `arXiv:2206.12003v1`): the `sn(u_0) sn(-u_0 - ν_i)` term in `\ref{lamdaeq_a}` and
  `\ref{lamdaeq_b}` carries the opposite sign (`printed_lamdaeq_sign_counterexample`), and the
  universal linear shift equivalence requires `c_s = c_c dn(v) + c_d k^2 cn(v)`
  (`printed_linear_shift_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_12003

open Matrix Real TauCeti.Real JacobiElliptic

/-! ### Pencil parameters `λ_i` and ruling involutions `τ_{ν_i}` -/

/-- Quadric pencil parameter `λ_i = -((1 - F_1) / (1 - F_3)) * (sn(ν_i / 2, k_a))⁻¹ ^ 2`
in Case (a). -/
def lambdaA (F1 F3 νi : ℝ) : ℝ :=
  -((1 - F1) / (1 - F3)) * (jacobiSn (modA F1 F3) (νi / 2))⁻¹ ^ 2

theorem lambdaA_def : lambdaA = fun F1 F3 νi ↦
    -((1 - F1) / (1 - F3)) * (jacobiSn (modA F1 F3) (νi / 2))⁻¹ ^ 2 := by rfl

@[simp] theorem lambdaA_apply (F1 F3 νi : ℝ) : lambdaA F1 F3 νi =
    -((1 - F1) / (1 - F3)) * (jacobiSn (modA F1 F3) (νi / 2))⁻¹ ^ 2 := by rfl

/-- Quadric pencil parameter `λ_i = -((1 - F_1) / (1 - F_3)) * sn(ν_i / 2, k_b) ^ 2`
in Case (b). -/
def lambdaB (F1 F3 νi : ℝ) : ℝ :=
  -((1 - F1) / (1 - F3)) * jacobiSn (modB F1 F3) (νi / 2) ^ 2

theorem lambdaB_def : lambdaB = fun F1 F3 νi ↦
    -((1 - F1) / (1 - F3)) * jacobiSn (modB F1 F3) (νi / 2) ^ 2 := by rfl

@[simp] theorem lambdaB_apply (F1 F3 νi : ℝ) : lambdaB F1 F3 νi =
    -((1 - F1) / (1 - F3)) * jacobiSn (modB F1 F3) (νi / 2) ^ 2 := by rfl

/-- Evenness `lambdaA F1 F3 (-νi) = lambdaA F1 F3 νi`. -/
theorem lambdaA_neg (F1 F3 νi : ℝ) : lambdaA F1 F3 (-νi) = lambdaA F1 F3 νi := by
  simp only [lambdaA_apply, neg_div, jacobiSn_neg, inv_neg, neg_sq]

/-- Evenness `lambdaB F1 F3 (-νi) = lambdaB F1 F3 νi`. -/
theorem lambdaB_neg (F1 F3 νi : ℝ) : lambdaB F1 F3 (-νi) = lambdaB F1 F3 νi := by
  simp only [lambdaB_apply, neg_div, jacobiSn_neg, neg_sq]

/-- Equivalence of the half-argument and full-argument formulas for `lambdaA`. -/
theorem lambdaA_eq_div {F1 F3 νi : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F1 < F3⁻¹)
    (hsn : jacobiSn (modA F1 F3) (νi / 2) ≠ 0) :
    lambdaA F1 F3 νi = (1 - F1) / (1 - F3) *
      ((jacobiDn (modA F1 F3) νi + 1) / (jacobiCn (modA F1 F3) νi - 1)) := by
  have hk := modA_sq_lt_one hF11 hF3 hcase
  rw [lambdaA_apply, inv_pow, inv_jacobiSn_sq_div_two hk hsn,
    show 1 - jacobiCn (modA F1 F3) νi = -(jacobiCn (modA F1 F3) νi - 1) by ring, div_neg]
  ring

/-- Equivalence of the half-argument and full-argument formulas for `lambdaB`. -/
theorem lambdaB_eq_div {F1 F3 νi : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F3⁻¹ < F1) :
    lambdaB F1 F3 νi = (1 - F1) / (1 - F3) *
      ((jacobiCn (modB F1 F3) νi - 1) / (jacobiDn (modB F1 F3) νi + 1)) := by
  have hk := modB_sq_lt_one hF11 hF3 hcase
  rw [lambdaB_apply, jacobiSn_sq_div_two hk νi,
    show 1 + jacobiDn (modB F1 F3) νi = jacobiDn (modB F1 F3) νi + 1 by ring,
    show 1 - jacobiCn (modB F1 F3) νi = -(jacobiCn (modB F1 F3) νi - 1) by ring, neg_div]
  ring

/-- Ruling involution `τ^a_{ν_i}` on `ℝ^3`, mapping `v^a_+ (u_0) ↦ v^a_- (-u_0 - ν_i)` and
`v^a_- (u_0) ↦ v^a_+ (-u_0 - ν_i)`. -/
def tauA (A1 A2 A3 k νi : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  @dite _ (∃ comp : Bool, ∃ u : ℝ, paramA A1 A2 A3 k comp u = X) (Classical.propDecidable _)
    (fun h ↦
      let comp := Classical.choose h
      let u := Classical.choose (Classical.choose_spec h)
      paramA A1 A2 A3 k (!comp) (-u - νi))
    (fun _ ↦ X)

theorem tauA_def : tauA = fun A1 A2 A3 k νi X ↦
    @dite _ (∃ comp : Bool, ∃ u : ℝ, paramA A1 A2 A3 k comp u = X) (Classical.propDecidable _)
      (fun h ↦
        let comp := Classical.choose h
        let u := Classical.choose (Classical.choose_spec h)
        paramA A1 A2 A3 k (!comp) (-u - νi))
      (fun _ ↦ X) := by rfl

/-- Ruling involution `τ^b_{ν_i}` on `ℝ^3`, mapping `v^b_+ (u_0) ↦ v^b_- (-u_0 - ν_i)` and
`v^b_- (u_0) ↦ v^b_+ (-u_0 - ν_i)`. -/
def tauB (B1 B2 B3 k νi : ℝ) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  @dite _ (∃ comp : Bool, ∃ u : ℝ, paramB B1 B2 B3 k comp u = X) (Classical.propDecidable _)
    (fun h ↦
      let comp := Classical.choose h
      let u := Classical.choose (Classical.choose_spec h)
      paramB B1 B2 B3 k (!comp) (-u - νi))
    (fun _ ↦ X)

theorem tauB_def : tauB = fun B1 B2 B3 k νi X ↦
    @dite _ (∃ comp : Bool, ∃ u : ℝ, paramB B1 B2 B3 k comp u = X) (Classical.propDecidable _)
      (fun h ↦
        let comp := Classical.choose h
        let u := Classical.choose (Classical.choose_spec h)
        paramB B1 B2 B3 k (!comp) (-u - νi))
      (fun _ ↦ X) := by rfl

/-- Well-defined action of `tauA` on both components of `paramA` regardless of period lift. -/
theorem tauA_paramA {A1 A2 A3 k : ℝ} (hk : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) (νi : ℝ) (comp : Bool) (u0 : ℝ) :
    tauA A1 A2 A3 k νi (paramA A1 A2 A3 k comp u0) =
      paramA A1 A2 A3 k (!comp) (-u0 - νi) := by
  have hex : ∃ c : Bool, ∃ u : ℝ, paramA A1 A2 A3 k c u = paramA A1 A2 A3 k comp u0 :=
    ⟨comp, u0, rfl⟩
  rw [tauA_def]
  simp only [hex, ↓reduceDIte]
  set c := Classical.choose hex
  set u := Classical.choose (Classical.choose_spec hex)
  change paramA A1 A2 A3 k (!c) (-u - νi) = paramA A1 A2 A3 k (!comp) (-u0 - νi)
  have hu : paramA A1 A2 A3 k c u = paramA A1 A2 A3 k comp u0 :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hc : c = comp := by
    rcases Bool.eq_false_or_eq_true c with hc0 | hc0 <;>
      rcases Bool.eq_false_or_eq_true comp with hcomp0 | hcomp0
    · rw [hc0, hcomp0]
    · exfalso; rw [hc0, hcomp0] at hu
      exact paramA_true_ne_false hk hA3 u u0 hu
    · exfalso; rw [hc0, hcomp0] at hu
      exact paramA_true_ne_false hk hA3 u0 u hu.symm
    · rw [hc0, hcomp0]
  obtain ⟨n, hn⟩ := (paramA_eq_iff hk hA1 hA2 comp).1 (hc ▸ hu)
  rw [hc, hn, show -(u0 + 4 * (n : ℝ) * legendreK k) - νi =
    (-u0 - νi) + (-n : ℤ) * (4 * legendreK k) by push_cast; ring]
  exact (paramA_periodic hk (!comp)).int_mul (-n) (-u0 - νi)

/-- Well-defined action of `tauB` on both components of `paramB` regardless of period lift. -/
theorem tauB_paramB {B1 B2 B3 k : ℝ} (hk : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (νi : ℝ) (comp : Bool) (u0 : ℝ) :
    tauB B1 B2 B3 k νi (paramB B1 B2 B3 k comp u0) =
      paramB B1 B2 B3 k (!comp) (-u0 - νi) := by
  have hex : ∃ c : Bool, ∃ u : ℝ, paramB B1 B2 B3 k c u = paramB B1 B2 B3 k comp u0 :=
    ⟨comp, u0, rfl⟩
  rw [tauB_def]
  simp only [hex, ↓reduceDIte]
  set c := Classical.choose hex
  set u := Classical.choose (Classical.choose_spec hex)
  change paramB B1 B2 B3 k (!c) (-u - νi) = paramB B1 B2 B3 k (!comp) (-u0 - νi)
  have hu : paramB B1 B2 B3 k c u = paramB B1 B2 B3 k comp u0 :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hc : c = comp := by
    rcases Bool.eq_false_or_eq_true c with hc0 | hc0 <;>
      rcases Bool.eq_false_or_eq_true comp with hcomp0 | hcomp0
    · rw [hc0, hcomp0]
    · exfalso; rw [hc0, hcomp0] at hu
      exact paramB_true_ne_false hk hB1 u u0 hu
    · exfalso; rw [hc0, hcomp0] at hu
      exact paramB_true_ne_false hk hB1 u0 u hu.symm
    · rw [hc0, hcomp0]
  obtain ⟨n, hn⟩ := (paramB_eq_iff hk hB2 hB3 comp).1 (hc ▸ hu)
  rw [hc, hn, show -(u0 + 4 * (n : ℝ) * legendreK k) - νi =
    (-u0 - νi) + (-n : ℤ) * (4 * legendreK k) by push_cast; ring]
  exact (paramB_periodic hk (!comp)).int_mul (-n) (-u0 - νi)

/-- `tauA` is an involution on the Case (a) intersection curve, and composing `tauA ... (-ν2)`
after `tauA ... ν1` shifts `u_0` by `ν1 + ν2` on both components. -/
theorem tauA_neg_comp_paramA {A1 A2 A3 k : ℝ} (hk : k ^ 2 < 1)
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hA3 : A3 ≠ 0) (ν1 ν2 : ℝ) (comp : Bool) (u0 : ℝ) :
    tauA A1 A2 A3 k ν1 (tauA A1 A2 A3 k ν1 (paramA A1 A2 A3 k comp u0)) =
      paramA A1 A2 A3 k comp u0 ∧
    tauA A1 A2 A3 k (-ν2) (tauA A1 A2 A3 k ν1 (paramA A1 A2 A3 k comp u0)) =
      paramA A1 A2 A3 k comp (u0 + (ν1 + ν2)) := by
  rw [tauA_paramA hk hA1 hA2 hA3, tauA_paramA hk hA1 hA2 hA3, tauA_paramA hk hA1 hA2 hA3,
    Bool.not_not]
  exact ⟨by congr 1; ring, by congr 1; ring⟩

/-- `tauB` is an involution on the Case (b) intersection curve, and composing `tauB ... (-ν2)`
after `tauB ... ν1` shifts `u_0` by `ν1 + ν2` on both components. -/
theorem tauB_neg_comp_paramB {B1 B2 B3 k : ℝ} (hk : k ^ 2 < 1)
    (hB1 : B1 ≠ 0) (hB2 : B2 ≠ 0) (hB3 : B3 ≠ 0) (ν1 ν2 : ℝ) (comp : Bool) (u0 : ℝ) :
    tauB B1 B2 B3 k ν1 (tauB B1 B2 B3 k ν1 (paramB B1 B2 B3 k comp u0)) =
      paramB B1 B2 B3 k comp u0 ∧
    tauB B1 B2 B3 k (-ν2) (tauB B1 B2 B3 k ν1 (paramB B1 B2 B3 k comp u0)) =
      paramB B1 B2 B3 k comp (u0 + (ν1 + ν2)) := by
  rw [tauB_paramB hk hB1 hB2 hB3, tauB_paramB hk hB1 hB2 hB3, tauB_paramB hk hB1 hB2 hB3,
    Bool.not_not]
  exact ⟨by congr 1; ring, by congr 1; ring⟩

/-! ### Tangent-plane bilinear form expansions and flow factorization -/

/-- Exact expansion of the tangent-plane bilinear form between `paramA ... comp u_0` and
`paramA ... (!comp) (-u_0 - ν_i)`, carrying the `-` sign on `sn(u_0) sn(-u_0 - ν_i)`. -/
theorem quadricBilin_pencil_paramA_expand {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 k : ℝ}
    (hP : IsParamASq δ F1 F3 A1 A2 A3 k) (hF1 : F1 ≠ 0) (hF3 : F3 ≠ 0) (lam : ℝ)
    (comp : Bool) (u0 νi : ℝ) :
    quadricBilin (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam)
      (homogLift (paramA A1 A2 A3 k comp u0))
      (homogLift (paramA A1 A2 A3 k (!comp) (-u0 - νi))) =
    lam * (1 - F3) * (jacobiCn k u0 * jacobiCn k (-u0 - νi)) -
      (1 - F3⁻¹ - lam * (F3 - 1)) * (jacobiSn k u0 * jacobiSn k (-u0 - νi)) -
      (1 - F1) * (jacobiDn k u0 * jacobiDn k (-u0 - νi)) - (1 - F1) - lam * (1 - F3) := by
  rcases (isParamASq_iff ..).1 hP with ⟨hA1sq, hA2sq, hA3sq, _⟩
  have hF1A3 : -F1 * δ 0 * δ 1 * A3 ^ 2 = 1 - F1 := by
    have h := congrArg (F1 * ·) hA3sq
    rw [mul_sub, mul_one, mul_inv_cancel₀ hF1] at h; linarith
  have hF3inv : F3 * F3⁻¹ = 1 := mul_inv_cancel₀ hF3
  cases comp <;>
    simp only [quadricBilin_apply, pencilA_apply, pencilB_apply, pencilC_apply, pencilD_apply,
      homogLift_zero, homogLift_one, homogLift_two, homogLift_three, paramA_zero, paramA_one,
      paramA_two, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    linear_combination lam * (jacobiCn k u0 * jacobiCn k (-u0 - νi)) * hA1sq -
      (1 - lam * F3) * (jacobiSn k u0 * jacobiSn k (-u0 - νi)) * hA2sq -
      (jacobiDn k u0 * jacobiDn k (-u0 - νi)) * hF1A3 -
      lam * (jacobiSn k u0 * jacobiSn k (-u0 - νi)) * hF3inv

/-- Exact expansion of the tangent-plane bilinear form between `paramB ... comp u_0` and
`paramB ... (!comp) (-u_0 - ν_i)`, carrying the `-` sign on `sn(u_0) sn(-u_0 - ν_i)`. -/
theorem quadricBilin_pencil_paramB_expand {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 k : ℝ}
    (hP : IsParamBSq δ F1 F3 B1 B2 B3 k) (hF1 : F1 ≠ 0) (lam : ℝ) (comp : Bool) (u0 νi : ℝ) :
    quadricBilin (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam)
      (homogLift (paramB B1 B2 B3 k comp u0))
      (homogLift (paramB B1 B2 B3 k (!comp) (-u0 - νi))) =
    (1 - F1) * (jacobiCn k u0 * jacobiCn k (-u0 - νi)) -
      ((1 - F1) - lam * F3 * (1 - F1)) * (jacobiSn k u0 * jacobiSn k (-u0 - νi)) -
      lam * (1 - F3) * (jacobiDn k u0 * jacobiDn k (-u0 - νi)) - (1 - F1) - lam * (1 - F3) := by
  rcases (isParamBSq_iff ..).1 hP with ⟨hB1sq, hB2sq, hB3sq, _⟩
  have hF1B3 : -F1 * δ 0 * δ 1 * B3 ^ 2 = 1 - F1 := by
    have h := congrArg (F1 * ·) hB3sq
    rw [mul_sub, mul_one, mul_inv_cancel₀ hF1] at h; linarith
  cases comp <;>
    simp only [quadricBilin_apply, pencilA_apply, pencilB_apply, pencilC_apply, pencilD_apply,
      homogLift_zero, homogLift_one, homogLift_two, homogLift_three, paramB_zero, paramB_one,
      paramB_two, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    linear_combination -lam * (jacobiDn k u0 * jacobiDn k (-u0 - νi)) * hB1sq -
      (1 - lam * F3) * (jacobiSn k u0 * jacobiSn k (-u0 - νi)) * hB2sq +
      (jacobiCn k u0 * jacobiCn k (-u0 - νi)) * hF1B3

/-- Tangent-plane orthogonality for the `+ ν_i` ruling in Case (a). -/
theorem quadricBilin_pencil_paramA_add {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 νi : ℝ}
    (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F1 < F3⁻¹)
    (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsn : jacobiSn (modA F1 F3) (νi / 2) ≠ 0) (comp : Bool) (u0 : ℝ) :
    let lam := lambdaA F1 F3 νi
    quadricBilin (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam)
      (homogLift (paramA A1 A2 A3 (modA F1 F3) comp u0))
      (homogLift (paramA A1 A2 A3 (modA F1 F3) (!comp) (-u0 + νi))) = 0 := by
  dsimp only
  have hk := modA_sq_lt_one hF11 hF3 hcase
  set k := modA F1 F3; set lam := lambdaA F1 F3 νi
  have hlam : lam = (1 - F1) / (1 - F3) * ((jacobiDn k νi + 1) / (jacobiCn k νi - 1)) :=
    lambdaA_eq_div hF11 hF3 hcase hsn
  have hcn1 : jacobiCn k νi - 1 ≠ 0 := by
    have h := jacobiSn_sq_div_two hk νi
    intro heq
    have h0 : jacobiSn k (νi / 2) ^ 2 = 0 := by
      rw [h, show 1 - jacobiCn k νi = 0 by linarith, zero_div]
    exact pow_ne_zero 2 hsn h0
  have h1F3_ne : 1 - F3 ≠ 0 := by linarith
  have h0 : lam * (1 - F3) * jacobiCn k νi + (-(1 - F1)) * jacobiDn k νi +
      (-(1 - F1) - lam * (1 - F3)) = 0 := by
    have hmul : lam * (1 - F3) * (jacobiCn k νi - 1) = (1 - F1) * (jacobiDn k νi + 1) := by
      rw [hlam]; field_simp [h1F3_ne, hcn1]
    linarith
  have hs : 1 - F3⁻¹ - lam * (F3 - 1) =
      lam * (1 - F3) * jacobiDn k νi + (-(1 - F1)) * k ^ 2 * jacobiCn k νi := by
    have hk2 : (1 - F1) * k ^ 2 = 1 - F3⁻¹ := ((isParamASq_iff ..).1 hP).2.2.2
    have hF3_ne : F3 ≠ 0 := by linarith
    have h1 : lam * (1 - F3) = (1 - F1) * (jacobiDn k νi + 1) / (jacobiCn k νi - 1) := by
      rw [hlam]; field_simp [h1F3_ne, hcn1]
    have h2 : lam * (F3 - 1) = -(lam * (1 - F3)) := by ring
    have hpyth : jacobiDn k νi ^ 2 - 1 = k ^ 2 * (jacobiCn k νi ^ 2 - 1) := by
      linear_combination jacobiDn_sq hk.le νi - k ^ 2 * jacobiSn_sq_add_jacobiCn_sq k νi
    have hpyth' : (1 - F1) * (jacobiDn k νi ^ 2 - 1) = (1 - F3⁻¹) * (jacobiCn k νi ^ 2 - 1) := by
      linear_combination (1 - F1) * hpyth + (jacobiCn k νi ^ 2 - 1) * hk2
    rw [h2, h1,
      show -(1 - F1) * k ^ 2 * jacobiCn k νi = -((1 - F1) * k ^ 2) * jacobiCn k νi by ring, hk2]
    apply mul_right_cancel₀ hcn1
    field_simp [hcn1]
    linear_combination -F3 * hpyth' + (jacobiCn k νi ^ 2 - 1) * mul_inv_cancel₀ hF3_ne
  have hshift := jacobi_linear_shift_of_eq hk h0 hs (-u0)
  have hexp := quadricBilin_pencil_paramA_expand hP hF10.ne' (by linarith) lam comp u0 (-νi)
  rw [show -u0 - -νi = -u0 + νi by ring] at hexp
  rw [hexp, show jacobiCn k u0 = jacobiCn k (-u0) by rw [jacobiCn_neg],
    show jacobiSn k u0 = -jacobiSn k (-u0) by rw [jacobiSn_neg, neg_neg],
    show jacobiDn k u0 = jacobiDn k (-u0) by rw [jacobiDn_neg]]
  linarith

/-- Tangent-plane orthogonality for the `- ν_i` ruling in Case (a). -/
theorem quadricBilin_pencil_paramA_sub {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 νi : ℝ}
    (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F1 < F3⁻¹)
    (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsn : jacobiSn (modA F1 F3) (νi / 2) ≠ 0) (comp : Bool) (u0 : ℝ) :
    let lam := lambdaA F1 F3 νi
    quadricBilin (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam)
      (homogLift (paramA A1 A2 A3 (modA F1 F3) comp u0))
      (homogLift (paramA A1 A2 A3 (modA F1 F3) (!comp) (-u0 - νi))) = 0 := by
  dsimp only
  have hsn' : jacobiSn (modA F1 F3) (-νi / 2) ≠ 0 := by
    rw [neg_div, jacobiSn_neg]; exact neg_ne_zero.2 hsn
  have h := quadricBilin_pencil_paramA_add hF10 hF11 hF3 hcase hP hsn' comp u0
  dsimp only at h
  rw [lambdaA_neg, ← sub_eq_add_neg] at h
  exact h

/-- Tangent-plane orthogonality for the `+ ν_i` ruling in Case (b). -/
theorem quadricBilin_pencil_paramB_add {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 νi : ℝ}
    (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F3⁻¹ < F1)
    (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3)) (comp : Bool) (u0 : ℝ) :
    let lam := lambdaB F1 F3 νi
    quadricBilin (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam)
      (homogLift (paramB B1 B2 B3 (modB F1 F3) comp u0))
      (homogLift (paramB B1 B2 B3 (modB F1 F3) (!comp) (-u0 + νi))) = 0 := by
  dsimp only
  have hk := modB_sq_lt_one hF11 hF3 hcase
  set k := modB F1 F3; set lam := lambdaB F1 F3 νi
  have hlam : lam = (1 - F1) / (1 - F3) * ((jacobiCn k νi - 1) / (jacobiDn k νi + 1)) :=
    lambdaB_eq_div hF11 hF3 hcase
  have hdn1 : jacobiDn k νi + 1 ≠ 0 := by linarith [jacobiDn_pos hk νi]
  have h1F3_ne : 1 - F3 ≠ 0 := by linarith
  have h0 : (1 - F1) * jacobiCn k νi + (-(lam * (1 - F3))) * jacobiDn k νi +
      (-(1 - F1) - lam * (1 - F3)) = 0 := by
    have hmul : lam * (1 - F3) * (jacobiDn k νi + 1) = (1 - F1) * (jacobiCn k νi - 1) := by
      rw [hlam]; field_simp [h1F3_ne, hdn1]
    linarith
  have hs : (1 - F1) - lam * F3 * (1 - F1) =
      (1 - F1) * jacobiDn k νi + (-(lam * (1 - F3))) * k ^ 2 * jacobiCn k νi := by
    have hF3k : (F3 - 1) * k ^ 2 = F3 * (1 - F1) := by
      have h1 : F3 * ((1 - F3⁻¹) * k ^ 2) = (F3 - 1) * k ^ 2 := by
        rw [← mul_assoc, mul_sub, mul_one, mul_inv_cancel₀ (by linarith)]
      linarith [congrArg (F3 * ·) ((isParamBSq_iff ..).1 hP).2.2.2]
    have hpyth : jacobiDn k νi ^ 2 - 1 = k ^ 2 * (jacobiCn k νi ^ 2 - 1) := by
      linear_combination jacobiDn_sq hk.le νi - k ^ 2 * jacobiSn_sq_add_jacobiCn_sq k νi
    have hpyth' : (F3 - 1) * (jacobiDn k νi ^ 2 - 1) =
        F3 * (1 - F1) * (jacobiCn k νi ^ 2 - 1) := by
      linear_combination (F3 - 1) * hpyth + (jacobiCn k νi ^ 2 - 1) * hF3k
    have h2 : -(lam * (1 - F3)) * k ^ 2 = lam * ((F3 - 1) * k ^ 2) := by ring
    rw [h2, hF3k, hlam]
    apply mul_right_cancel₀ (mul_ne_zero h1F3_ne hdn1)
    field_simp [h1F3_ne, hdn1]
    linear_combination hpyth'
  have hshift := jacobi_linear_shift_of_eq hk h0 hs (-u0)
  have hexp := quadricBilin_pencil_paramB_expand hP hF10.ne' lam comp u0 (-νi)
  rw [show -u0 - -νi = -u0 + νi by ring] at hexp
  rw [hexp, show jacobiCn k u0 = jacobiCn k (-u0) by rw [jacobiCn_neg],
    show jacobiSn k u0 = -jacobiSn k (-u0) by rw [jacobiSn_neg, neg_neg],
    show jacobiDn k u0 = jacobiDn k (-u0) by rw [jacobiDn_neg]]
  linarith

/-- Tangent-plane orthogonality for the `- ν_i` ruling in Case (b). -/
theorem quadricBilin_pencil_paramB_sub {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 νi : ℝ}
    (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F3⁻¹ < F1)
    (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3)) (comp : Bool) (u0 : ℝ) :
    let lam := lambdaB F1 F3 νi
    quadricBilin (pencilA δ lam) (pencilB δ F3 lam) (pencilC δ F1) (pencilD F1 F3 lam)
      (homogLift (paramB B1 B2 B3 (modB F1 F3) comp u0))
      (homogLift (paramB B1 B2 B3 (modB F1 F3) (!comp) (-u0 - νi))) = 0 := by
  dsimp only
  have h := quadricBilin_pencil_paramB_add hF10 hF11 hF3 hcase hP comp u0 (νi := -νi)
  dsimp only at h
  rw [lambdaB_neg, ← sub_eq_add_neg] at h
  exact h

private theorem line_mem_quadric_of_bilin_zero {A B C D : ℝ} {x y : Fin 3 → ℝ}
    (hx : x ∈ quadric A B C D) (hy : y ∈ quadric A B C D)
    (hxy : quadricBilin A B C D (homogLift x) (homogLift y) = 0) (t : ℝ) :
    (1 - t) • x + t • y ∈ quadric A B C D := by
  rw [mem_quadric_iff_quadricBilin] at hx hy ⊢
  have hlift : homogLift ((1 - t) • x + t • y) = (1 - t) • homogLift x + t • homogLift y := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, homogLift_zero,
        homogLift_one, homogLift_two, homogLift_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlift]
  simp only [quadricBilin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy hxy ⊢
  linear_combination (1 - t) ^ 2 * hx + t ^ 2 * hy + 2 * (1 - t) * t * hxy

/-- Both affine lines joining `paramA ... comp u_0` to `paramA ... (!comp) (-u_0 ± ν_i)` lie inside
`pencilQuadric δ F1 F3 (lambdaA F1 F3 νi)`. -/
theorem line_paramA_mem_pencilQuadric {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 νi : ℝ}
    (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F1 < F3⁻¹)
    (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsn : jacobiSn (modA F1 F3) (νi / 2) ≠ 0) (comp : Bool) (u0 t : ℝ) :
    let k := modA F1 F3
    let lam := lambdaA F1 F3 νi
    (1 - t) • paramA A1 A2 A3 k comp u0 + t • paramA A1 A2 A3 k (!comp) (-u0 - νi) ∈
      pencilQuadric δ F1 F3 lam ∧
    (1 - t) • paramA A1 A2 A3 k comp u0 + t • paramA A1 A2 A3 k (!comp) (-u0 + νi) ∈
      pencilQuadric δ F1 F3 lam := by
  dsimp only
  have hk := (modA_sq_lt_one hF11 hF3 hcase).le
  have hmem : ∀ c u, paramA A1 A2 A3 (modA F1 F3) c u ∈ pencilQuadric δ F1 F3 (lambdaA F1 F3 νi) :=
    fun c u ↦ cylinder1_inter_cylinder3_subset_pencilQuadric δ F1 F3 _
      ⟨paramA_mem_cylinder1 hP hk hF10.ne' c u, paramA_mem_cylinder3 hP (by linarith) c u⟩
  rw [pencilQuadric_eq_quadric] at hmem ⊢
  exact ⟨line_mem_quadric_of_bilin_zero (hmem comp u0) (hmem (!comp) (-u0 - νi))
      (quadricBilin_pencil_paramA_sub hF10 hF11 hF3 hcase hP hsn comp u0) t,
    line_mem_quadric_of_bilin_zero (hmem comp u0) (hmem (!comp) (-u0 + νi))
      (quadricBilin_pencil_paramA_add hF10 hF11 hF3 hcase hP hsn comp u0) t⟩

/-- Both affine lines joining `paramB ... comp u_0` to `paramB ... (!comp) (-u_0 ± ν_i)` lie inside
`pencilQuadric δ F1 F3 (lambdaB F1 F3 νi)`. -/
theorem line_paramB_mem_pencilQuadric {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 νi : ℝ}
    (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F3⁻¹ < F1)
    (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3)) (comp : Bool) (u0 t : ℝ) :
    let k := modB F1 F3
    let lam := lambdaB F1 F3 νi
    (1 - t) • paramB B1 B2 B3 k comp u0 + t • paramB B1 B2 B3 k (!comp) (-u0 - νi) ∈
      pencilQuadric δ F1 F3 lam ∧
    (1 - t) • paramB B1 B2 B3 k comp u0 + t • paramB B1 B2 B3 k (!comp) (-u0 + νi) ∈
      pencilQuadric δ F1 F3 lam := by
  dsimp only
  have hk := (modB_sq_lt_one hF11 hF3 hcase).le
  have hmem : ∀ c u, paramB B1 B2 B3 (modB F1 F3) c u ∈ pencilQuadric δ F1 F3 (lambdaB F1 F3 νi) :=
    fun c u ↦ cylinder1_inter_cylinder3_subset_pencilQuadric δ F1 F3 _
      ⟨paramB_mem_cylinder1 hP hF10.ne' c u, paramB_mem_cylinder3 hP hk (by linarith) c u⟩
  rw [pencilQuadric_eq_quadric] at hmem ⊢
  exact ⟨line_mem_quadric_of_bilin_zero (hmem comp u0) (hmem (!comp) (-u0 - νi))
      (quadricBilin_pencil_paramB_sub hF10 hF11 hF3 hcase hP comp u0) t,
    line_mem_quadric_of_bilin_zero (hmem comp u0) (hmem (!comp) (-u0 + νi))
      (quadricBilin_pencil_paramB_add hF10 hF11 hF3 hcase hP comp u0) t⟩

/-- Factorization of `discreteEulerTop` into `tauA ... (-ν2) ∘ tauA ... ν1` along rulings of
`pencilQuadric` in Case (a). -/
theorem thm_lamda_i_a {δ : Fin 3 → ℝ} {F1 F3 A1 A2 A3 ν1 ν2 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hP : IsParamASq δ F1 F3 A1 A2 A3 (modA F1 F3))
    (hsign : 0 < A1 * A2 * A3) (hsum : ν1 + ν2 = ellipticStepA F1 F3)
    (comp : Bool) (u0 : ℝ) :
    let k := modA F1 F3
    let X := paramA A1 A2 A3 k comp u0
    tauA A1 A2 A3 k (-ν2) (tauA A1 A2 A3 k ν1 X) = discreteEulerTop δ X ∧
    (jacobiSn k (ν1 / 2) ≠ 0 → ∀ t : ℝ,
      (1 - t) • X + t • tauA A1 A2 A3 k ν1 X ∈ pencilQuadric δ F1 F3 (lambdaA F1 F3 ν1)) ∧
    (jacobiSn k (ν2 / 2) ≠ 0 → ∀ t : ℝ,
      (1 - t) • tauA A1 A2 A3 k ν1 X + t • discreteEulerTop δ X ∈
        pencilQuadric δ F1 F3 (lambdaA F1 F3 ν2)) := by
  have hk := modA_sq_lt_one hF11 hF3 hcase
  have hA1 : A1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA2 : A2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hA3 : A3 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hcomp := (tauA_neg_comp_paramA hk hA1 hA2 hA3 ν1 ν2 comp u0).2
  rw [hsum, ← discreteEulerTop_paramA hδ hF10 hF11 hF3 hcase hP hsign comp u0] at hcomp
  refine ⟨hcomp, fun hsn1 t ↦ ?_, fun hsn2 t ↦ ?_⟩
  · rw [tauA_paramA hk hA1 hA2 hA3]
    exact (line_paramA_mem_pencilQuadric hF10 hF11 hF3 hcase hP hsn1 comp u0 t).1
  · rw [← hcomp, tauA_paramA hk hA1 hA2 hA3, tauA_paramA hk hA1 hA2 hA3]
    have hline := (line_paramA_mem_pencilQuadric hF10 hF11 hF3 hcase hP hsn2 (!comp)
      (-u0 - ν1) t).2
    simpa only [sub_neg_eq_add] using hline

/-- Factorization of `discreteEulerTop` into `tauB ... (-ν2) ∘ tauB ... ν1` along rulings of
`pencilQuadric` in Case (b). -/
theorem thm_lamda_i_b {δ : Fin 3 → ℝ} {F1 F3 B1 B2 B3 ν1 ν2 : ℝ}
    (hδ : HasStandardSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1) (hP : IsParamBSq δ F1 F3 B1 B2 B3 (modB F1 F3))
    (hsign : 0 < B1 * B2 * B3) (hsum : ν1 + ν2 = ellipticStepB F1 F3)
    (comp : Bool) (u0 : ℝ) :
    let k := modB F1 F3
    let X := paramB B1 B2 B3 k comp u0
    tauB B1 B2 B3 k (-ν2) (tauB B1 B2 B3 k ν1 X) = discreteEulerTop δ X ∧
    (∀ t : ℝ, (1 - t) • X + t • tauB B1 B2 B3 k ν1 X ∈
      pencilQuadric δ F1 F3 (lambdaB F1 F3 ν1)) ∧
    (∀ t : ℝ, (1 - t) • tauB B1 B2 B3 k ν1 X + t • discreteEulerTop δ X ∈
      pencilQuadric δ F1 F3 (lambdaB F1 F3 ν2)) := by
  have hk := modB_sq_lt_one hF11 hF3 hcase
  have hB1 : B1 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB2 : B2 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hB3 : B3 ≠ 0 := fun h ↦ by simp [h] at hsign
  have hcomp := (tauB_neg_comp_paramB hk hB1 hB2 hB3 ν1 ν2 comp u0).2
  rw [hsum, ← discreteEulerTop_paramB hδ hF10 hF11 hF3 hcase hP hsign comp u0] at hcomp
  refine ⟨hcomp, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [tauB_paramB hk hB1 hB2 hB3]
    exact (line_paramB_mem_pencilQuadric hF10 hF11 hF3 hcase hP comp u0 t).1
  · rw [← hcomp, tauB_paramB hk hB1 hB2 hB3, tauB_paramB hk hB1 hB2 hB3]
    have hline := (line_paramB_mem_pencilQuadric (νi := ν2) hF10 hF11 hF3 hcase hP (!comp)
      (-u0 - ν1) t).2
    simpa only [sub_neg_eq_add] using hline

/-! ### Printed formula counterexamples for Section 2.2 -/

/-- Counterexample on genuine Case (a) and Case (b) parameters showing that the `+` sign on
`sn(u_0) sn(-u_0 - ν_i)` in the printed tangent-plane equations fails to vanish. -/
theorem printed_lamdaeq_sign_counterexample :
    let δ : Fin 3 → ℝ := ![-1 / 5, 3 / 10, -1 / 4]
    (let F1 : ℝ := 1 / 4; let F3 : ℝ := 2
     let k := modA F1 F3; let K := legendreK k; let lam := lambdaA F1 F3 K
     HasStandardSigns δ ∧ 0 < F1 ∧ F1 < 1 ∧ 1 < F3 ∧ F1 < F3⁻¹ ∧
     lam * (1 - F3) * (jacobiCn k (-K / 2) * jacobiCn k (-(-K / 2) - K)) +
       (1 - F3⁻¹ - lam * (F3 - 1)) * (jacobiSn k (-K / 2) * jacobiSn k (-(-K / 2) - K)) -
       (1 - F1) * (jacobiDn k (-K / 2) * jacobiDn k (-(-K / 2) - K)) - (1 - F1) -
       lam * (1 - F3) ≠ 0) ∧
    (let F1 : ℝ := 3 / 4; let F3 : ℝ := 2
     let k := modB F1 F3; let K := legendreK k; let lam := lambdaB F1 F3 K
     HasStandardSigns δ ∧ 0 < F1 ∧ F1 < 1 ∧ 1 < F3 ∧ F3⁻¹ < F1 ∧
     (1 - F1) * (jacobiCn k (-K / 2) * jacobiCn k (-(-K / 2) - K)) +
       ((1 - F1) - lam * F3 * (1 - F1)) * (jacobiSn k (-K / 2) * jacobiSn k (-(-K / 2) - K)) -
       lam * (1 - F3) * (jacobiDn k (-K / 2) * jacobiDn k (-(-K / 2) - K)) - (1 - F1) -
       lam * (1 - F3) ≠ 0) := by
  have hδ : HasStandardSigns ![-1 / 5, 3 / 10, -1 / 4] :=
    (hasStandardSigns_iff _).2
      ⟨by norm_num [cons_val_zero], by norm_num [cons_val_one], by norm_num⟩
  refine ⟨?_, ?_⟩
  · have hk : modA (1 / 4) 2 ^ 2 < 1 := modA_sq_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hK0 : 0 < legendreK (modA (1 / 4) 2) := legendreK_pos hk
    have hsn_pos : 0 < jacobiSn (modA (1 / 4) 2) (legendreK (modA (1 / 4) 2) / 2) :=
      jacobiSn_pos_of_mem_Ioo hk (by linarith) (by linarith)
    have hP := isParamASq_of_signed_ampA hδ (F1 := 1 / 4) (F3 := 2) (s1 := 1) (s2 := 1) (s3 := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hbilin := quadricBilin_pencil_paramA_sub (F1 := 1 / 4) (F3 := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP hsn_pos.ne' true
      (-legendreK (modA (1 / 4) 2) / 2)
    dsimp only at hbilin
    rw [quadricBilin_pencil_paramA_expand hP (by norm_num) (by norm_num)] at hbilin
    refine ⟨hδ, by norm_num, by norm_num, by norm_num, by norm_num, fun hplus ↦ ?_⟩
    set K := legendreK (modA (1 / 4) 2)
    have hdiff : 2 * (1 - (2 : ℝ)⁻¹ - lambdaA (1 / 4) 2 K * (2 - 1)) *
        (jacobiSn (modA (1 / 4) 2) (-K / 2) * jacobiSn (modA (1 / 4) 2) (-(-K / 2) - K)) = 0 := by
      linarith
    have hsn_prod : jacobiSn (modA (1 / 4) 2) (-K / 2) *
        jacobiSn (modA (1 / 4) 2) (-(-K / 2) - K) = jacobiSn (modA (1 / 4) 2) (K / 2) ^ 2 := by
      rw [show -(-K / 2) - K = -(K / 2) by ring, show -K / 2 = -(K / 2) by ring, jacobiSn_neg]
      ring
    have hsn_le : jacobiSn (modA (1 / 4) 2) (K / 2) ^ 2 ≤ 1 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq (modA (1 / 4) 2) (K / 2),
        sq_nonneg (jacobiCn (modA (1 / 4) 2) (K / 2))]
    have hlam : 3 / 4 ≤ lambdaA (1 / 4) 2 K := by
      rw [lambdaA_apply, inv_pow, show -((1 - (1 / 4 : ℝ)) / (1 - 2)) = 3 / 4 by norm_num]
      calc (3 / 4 : ℝ) = (3 / 4) * 1 := by ring
        _ ≤ (3 / 4) * (jacobiSn (modA (1 / 4) 2) (K / 2) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left ((one_le_inv₀ (sq_pos_of_pos hsn_pos)).2 hsn_le) (by norm_num)
    nlinarith [sq_pos_of_pos hsn_pos]
  · have hk : modB (3 / 4) 2 ^ 2 < 1 := modB_sq_lt_one (by norm_num) (by norm_num) (by norm_num)
    have hK0 : 0 < legendreK (modB (3 / 4) 2) := legendreK_pos hk
    have hsn_pos : 0 < jacobiSn (modB (3 / 4) 2) (legendreK (modB (3 / 4) 2) / 2) :=
      jacobiSn_pos_of_mem_Ioo hk (by linarith) (by linarith)
    have hP := isParamBSq_of_signed_ampB hδ (F1 := 3 / 4) (F3 := 2) (s1 := 1) (s2 := 1) (s3 := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hbilin := quadricBilin_pencil_paramB_sub (F1 := 3 / 4) (F3 := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP true
      (-legendreK (modB (3 / 4) 2) / 2) (νi := legendreK (modB (3 / 4) 2))
    dsimp only at hbilin
    rw [quadricBilin_pencil_paramB_expand hP (by norm_num)] at hbilin
    refine ⟨hδ, by norm_num, by norm_num, by norm_num, by norm_num, fun hplus ↦ ?_⟩
    set K := legendreK (modB (3 / 4) 2)
    have hdiff : 2 * ((1 - (3 / 4 : ℝ)) - lambdaB (3 / 4) 2 K * 2 * (1 - 3 / 4)) *
        (jacobiSn (modB (3 / 4) 2) (-K / 2) * jacobiSn (modB (3 / 4) 2) (-(-K / 2) - K)) = 0 := by
      linarith
    have hsn_prod : jacobiSn (modB (3 / 4) 2) (-K / 2) *
        jacobiSn (modB (3 / 4) 2) (-(-K / 2) - K) = jacobiSn (modB (3 / 4) 2) (K / 2) ^ 2 := by
      rw [show -(-K / 2) - K = -(K / 2) by ring, show -K / 2 = -(K / 2) by ring, jacobiSn_neg]
      ring
    have hsn_le : jacobiSn (modB (3 / 4) 2) (K / 2) ^ 2 ≤ 1 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq (modB (3 / 4) 2) (K / 2),
        sq_nonneg (jacobiCn (modB (3 / 4) 2) (K / 2))]
    have hlam : lambdaB (3 / 4) 2 K ≤ 1 / 4 := by
      rw [lambdaB_apply]; nlinarith
    nlinarith [sq_pos_of_pos hsn_pos]

/-- Counterexample on a non-degenerate modulus `k = 1 / 2` and shift `v = K(1 / 2)` showing the
universal linear shift equivalence fails without `c_s = c_c dn(v) + c_d k^2 cn(v)`. -/
theorem printed_linear_shift_counterexample :
    let k : ℝ := 1 / 2
    let v : ℝ := legendreK k
    0 < k ∧ k ^ 2 < 1 ∧
    1 * jacobiCn k v + 0 * jacobiDn k v + 0 = 0 ∧
    ¬ (∀ u : ℝ, 1 * (jacobiCn k u * jacobiCn k (u + v)) +
        0 * (jacobiSn k u * jacobiSn k (u + v)) +
        0 * (jacobiDn k u * jacobiDn k (u + v)) + 0 = 0) := by
  have hk : ((1 / 2 : ℝ)) ^ 2 < 1 := by norm_num
  refine ⟨by norm_num, hk, by rw [jacobiCn_legendreK hk]; ring, fun hall ↦ ?_⟩
  have h := (jacobi_linear_shift_iff_of_all hk (legendreK (1 / 2)) 1 0 0 0).1 hall
  have hdn : 0 < jacobiDn (1 / 2) (legendreK (1 / 2)) := jacobiDn_pos hk _
  linarith [h.2]

/-! ### Parameter ranges, degenerate pencil quadrics, coefficient signs, and `pencilS` -/

private theorem jacobiSn_half_sq_lt_one {k νi : ℝ} (hk : k ^ 2 < 1)
    (hν : νi ∈ Set.Ioo (-(2 * legendreK k)) (2 * legendreK k)) :
    jacobiSn k (νi / 2) ^ 2 < 1 := by
  rcases hν with ⟨h1, h2⟩
  have hcn : 0 < jacobiCn k (νi / 2) := jacobiCn_pos_of_mem_Ioo hk (by linarith) (by linarith)
  linarith [jacobiSn_sq_add_jacobiCn_sq k (νi / 2), sq_pos_of_pos hcn]

private theorem jacobiSn_half_ne_zero {k νi : ℝ} (hk : k ^ 2 < 1)
    (hν : νi ∈ Set.Icc (-(2 * legendreK k)) (2 * legendreK k)) (hν0 : νi ≠ 0) :
    jacobiSn k (νi / 2) ≠ 0 := by
  rcases hν with ⟨h1, h2⟩
  intro hsn
  obtain ⟨n, hn⟩ := (jacobiSn_eq_zero_iff hk).1 hsn
  have hK : 0 < legendreK k := legendreK_pos hk
  have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by nlinarith)
  have hn2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by nlinarith)
  have hn0 : n = 0 := by omega
  subst hn0; simp at hn; exact hν0 (by linarith)

/-- Lower bounds on `lambdaA` in Case (a) whenever `sn(ν_i / 2, k_a) ≠ 0`. -/
theorem lambdaA_ge_and_gt_inv {F1 F3 νi : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹) (hsn : jacobiSn (modA F1 F3) (νi / 2) ≠ 0) :
    -((1 - F1) / (1 - F3)) ≤ lambdaA F1 F3 νi ∧ F3⁻¹ < lambdaA F1 F3 νi := by
  have hsn_pos : 0 < jacobiSn (modA F1 F3) (νi / 2) ^ 2 := sq_pos_of_ne_zero hsn
  have hsn_le : jacobiSn (modA F1 F3) (νi / 2) ^ 2 ≤ 1 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq (modA F1 F3) (νi / 2),
      sq_nonneg (jacobiCn (modA F1 F3) (νi / 2))]
  have hcoef : 0 < -((1 - F1) / (1 - F3)) :=
    neg_pos.2 (div_neg_of_pos_of_neg (by linarith) (by linarith))
  have hge : -((1 - F1) / (1 - F3)) ≤ lambdaA F1 F3 νi := by
    rw [lambdaA_apply, inv_pow]
    calc -((1 - F1) / (1 - F3)) = -((1 - F1) / (1 - F3)) * 1 := by ring
      _ ≤ -((1 - F1) / (1 - F3)) * (jacobiSn (modA F1 F3) (νi / 2) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left ((one_le_inv₀ hsn_pos).2 hsn_le) hcoef.le
  have hgt : F3⁻¹ < -((1 - F1) / (1 - F3)) := by
    have hF30 : 0 < F3 := by linarith
    have h1 : F3⁻¹ * (F3 - 1) < 1 - F1 := by
      have hmul : F3⁻¹ * F3 = 1 := inv_mul_cancel₀ hF30.ne'
      linarith
    have hrew : -((1 - F1) / (1 - F3)) = (1 - F1) / (F3 - 1) := by
      rw [← div_neg]; congr 1; ring
    rw [hrew, lt_div_iff₀ (by linarith)]
    exact h1
  exact ⟨hge, hgt.trans_le hge⟩

/-- Range `0 ≤ lambdaB ≤ -(1 - F_1) / (1 - F_3) < F_3⁻¹` in Case (b). -/
theorem lambdaB_bounds {F1 F3 νi : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F3⁻¹ < F1) :
    0 ≤ lambdaB F1 F3 νi ∧ lambdaB F1 F3 νi ≤ -((1 - F1) / (1 - F3)) ∧
    -((1 - F1) / (1 - F3)) < F3⁻¹ := by
  have hcoef : 0 < -((1 - F1) / (1 - F3)) :=
    neg_pos.2 (div_neg_of_pos_of_neg (by linarith) (by linarith))
  have hsn_le : jacobiSn (modB F1 F3) (νi / 2) ^ 2 ≤ 1 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq (modB F1 F3) (νi / 2),
      sq_nonneg (jacobiCn (modB F1 F3) (νi / 2))]
  have hlt : -((1 - F1) / (1 - F3)) < F3⁻¹ := by
    have hF30 : 0 < F3 := by linarith
    have hmul : F3⁻¹ * F3 = 1 := inv_mul_cancel₀ hF30.ne'
    have hrew : -((1 - F1) / (1 - F3)) = (1 - F1) / (F3 - 1) := by
      rw [← div_neg]; congr 1; ring
    rw [hrew, div_lt_iff₀ (by linarith)]
    linarith
  rw [lambdaB_apply]
  exact ⟨mul_nonneg hcoef.le (sq_nonneg _), by nlinarith, hlt⟩

/-- Classification of the four degenerate pencil parameter regimes (`λ = 0`, `λ ≠ F_3⁻¹`,
`λ = -(1 - F_1) / (1 - F_3)` at `ν_i = ±2 K_σ`, and `sn(0 / 2, k_a) = 0`). -/
theorem pencil_degenerate_cases (δ : Fin 3 → ℝ) {F1 F3 : ℝ} (hF11 : F1 < 1) (hF3 : 1 < F3) :
    (lambdaB F1 F3 0 = 0 ∧ pencilQuadric δ F1 F3 0 = cylinder1 δ F1) ∧
    ((F1 < F3⁻¹ → ∀ νi, jacobiSn (modA F1 F3) (νi / 2) ≠ 0 → lambdaA F1 F3 νi ≠ F3⁻¹) ∧
     (F3⁻¹ < F1 → ∀ νi, lambdaB F1 F3 νi ≠ F3⁻¹)) ∧
    (pencilD F1 F3 (-((1 - F1) / (1 - F3))) = 0 ∧
     (F1 < F3⁻¹ →
       lambdaA F1 F3 (2 * legendreK (modA F1 F3)) = -((1 - F1) / (1 - F3)) ∧
       lambdaA F1 F3 (-(2 * legendreK (modA F1 F3))) = -((1 - F1) / (1 - F3))) ∧
     (F3⁻¹ < F1 →
       lambdaB F1 F3 (2 * legendreK (modB F1 F3)) = -((1 - F1) / (1 - F3)) ∧
       lambdaB F1 F3 (-(2 * legendreK (modB F1 F3))) = -((1 - F1) / (1 - F3)))) ∧
    jacobiSn (modA F1 F3) ((0 : ℝ) / 2) = 0 := by
  have h1F3 : 1 - F3 ≠ 0 := by linarith
  refine ⟨⟨by simp [lambdaB_apply, jacobiSn_zero], ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    by simp [jacobiSn_zero]⟩
  · ext x; simp only [mem_pencilQuadric_iff, mem_cylinder1_iff]
    constructor <;> intro h <;> linarith
  · intro hcase νi hsn; exact (lambdaA_ge_and_gt_inv hF11 hF3 hcase hsn).2.ne'
  · intro hcase νi
    have hb := lambdaB_bounds hF11 hF3 hcase (νi := νi)
    exact (hb.2.1.trans_lt hb.2.2).ne
  · simp only [pencilD_apply]; field_simp [h1F3]; ring
  · intro hcase
    have hk := modA_sq_lt_one hF11 hF3 hcase
    have hpos : lambdaA F1 F3 (2 * legendreK (modA F1 F3)) = -((1 - F1) / (1 - F3)) := by
      rw [lambdaA_apply, mul_div_cancel_left₀ _ two_ne_zero, jacobiSn_legendreK hk]; ring
    exact ⟨hpos, by rw [lambdaA_neg, hpos]⟩
  · intro hcase
    have hk := modB_sq_lt_one hF11 hF3 hcase
    have hpos : lambdaB F1 F3 (2 * legendreK (modB F1 F3)) = -((1 - F1) / (1 - F3)) := by
      rw [lambdaB_apply, mul_div_cancel_left₀ _ two_ne_zero, jacobiSn_legendreK hk]; ring
    exact ⟨hpos, by rw [lambdaB_neg, hpos]⟩

/-- Reversed sign condition `0 < δ_1`, `δ_2 < 0`, `0 < δ_3` on the parameter vector `δ`. -/
def HasOppositeSigns (δ : Fin 3 → ℝ) : Prop := 0 < δ 0 ∧ δ 1 < 0 ∧ 0 < δ 2

theorem hasOppositeSigns_def : HasOppositeSigns = fun δ ↦ 0 < δ 0 ∧ δ 1 < 0 ∧ 0 < δ 2 := by rfl

@[simp] theorem hasOppositeSigns_iff (δ : Fin 3 → ℝ) :
    HasOppositeSigns δ ↔ 0 < δ 0 ∧ δ 1 < 0 ∧ 0 < δ 2 := Iff.rfl

/-- `HasOppositeSigns δ` is equivalent to `HasStandardSigns (-δ)`. -/
theorem hasOppositeSigns_iff_neg (δ : Fin 3 → ℝ) : HasOppositeSigns δ ↔ HasStandardSigns (-δ) := by
  simp only [hasOppositeSigns_iff, hasStandardSigns_iff, Pi.neg_apply]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

private theorem prod_signs_of_std_or_opp {δ : Fin 3 → ℝ}
    (hδ : HasStandardSigns δ ∨ HasOppositeSigns δ) :
    δ 1 * δ 2 < 0 ∧ 0 < δ 0 * δ 2 ∧ δ 0 * δ 1 < 0 := by
  rcases hδ with h | h
  · obtain ⟨h0, h1, h2⟩ := (hasStandardSigns_iff δ).1 h
    exact ⟨mul_neg_of_pos_of_neg h1 h2, mul_pos_of_neg_of_neg h0 h2, mul_neg_of_neg_of_pos h0 h1⟩
  · obtain ⟨h0, h1, h2⟩ := h
    exact ⟨mul_neg_of_neg_of_pos h1 h2, mul_pos h0 h2, mul_neg_of_pos_of_neg h0 h1⟩

/-- Signs of `pencilA`, `pencilB`, `pencilC`, `pencilD`, and their product in Case (a). -/
theorem pencil_signs_a {δ : Fin 3 → ℝ} {F1 F3 νi : ℝ}
    (hδ : HasStandardSigns δ ∨ HasOppositeSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F1 < F3⁻¹)
    (hν : νi ∈ Set.Icc (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)))
    (hν0 : νi ≠ 0) :
    let k := modA F1 F3; let lam := lambdaA F1 F3 νi
    pencilA δ lam < 0 ∧ pencilB δ F3 lam < 0 ∧ 0 < pencilC δ F1 ∧ 0 ≤ pencilD F1 F3 lam ∧
    (νi ∈ Set.Ioo (-(2 * legendreK k)) (2 * legendreK k) → 0 < pencilD F1 F3 lam) ∧
    0 ≤ pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam ∧
    (νi ∈ Set.Ioo (-(2 * legendreK k)) (2 * legendreK k) →
      0 < pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam) := by
  have hk := modA_sq_lt_one hF11 hF3 hcase
  obtain ⟨h12, h02, h01⟩ := prod_signs_of_std_or_opp hδ
  have hsn := jacobiSn_half_ne_zero hk hν hν0
  obtain ⟨hlam_ge, hlam_gt⟩ := lambdaA_ge_and_gt_inv hF11 hF3 hcase hsn
  set lam := lambdaA F1 F3 νi
  have hlam_pos : 0 < lam := (inv_pos.2 (by linarith : 0 < F3)).trans hlam_gt
  have hA : pencilA δ lam < 0 := by
    rw [pencilA_apply, mul_assoc]; exact mul_neg_of_pos_of_neg hlam_pos h12
  have h1lamF3 : 1 - lam * F3 < 0 := by
    have hmul : F3⁻¹ * F3 = 1 := inv_mul_cancel₀ (by linarith)
    nlinarith
  have hB : pencilB δ F3 lam < 0 := by
    rw [pencilB_apply, mul_assoc]; exact mul_neg_of_neg_of_pos h1lamF3 h02
  have hC : 0 < pencilC δ F1 := by
    rw [pencilC_apply, show -F1 * δ 0 * δ 1 = (-F1) * (δ 0 * δ 1) by ring]
    exact mul_pos_of_neg_of_neg (by linarith) h01
  have hD : 0 ≤ pencilD F1 F3 lam := by
    rw [pencilD_apply]
    have hmul : (F3 - 1) * (-((1 - F1) / (1 - F3))) ≤ (F3 - 1) * lam :=
      mul_le_mul_of_nonneg_left hlam_ge (by linarith)
    have h1 : (F3 - 1) * (-((1 - F1) / (1 - F3))) = 1 - F1 := by
      field_simp [show 1 - F3 ≠ 0 by linarith]; ring
    linarith
  have hD_pos : νi ∈ Set.Ioo (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)) →
      0 < pencilD F1 F3 lam := fun hIoo ↦ by
    have hlt1 := jacobiSn_half_sq_lt_one hk hIoo
    have hcoef : 0 < -((1 - F1) / (1 - F3)) :=
      neg_pos.2 (div_neg_of_pos_of_neg (by linarith) (by linarith))
    have hlam_strict : -((1 - F1) / (1 - F3)) < lam := by
      have hlam_eq : lam = -((1 - F1) / (1 - F3)) * (jacobiSn (modA F1 F3) (νi / 2) ^ 2)⁻¹ := by
        dsimp [lam]; rw [lambdaA_apply, inv_pow]
      rw [hlam_eq]
      calc -((1 - F1) / (1 - F3)) = -((1 - F1) / (1 - F3)) * 1 := by ring
        _ < -((1 - F1) / (1 - F3)) * (jacobiSn (modA F1 F3) (νi / 2) ^ 2)⁻¹ :=
          mul_lt_mul_of_pos_left ((one_lt_inv₀ (sq_pos_of_ne_zero hsn)).2 hlt1) hcoef
    rw [pencilD_apply]
    have hmul : (F3 - 1) * (-((1 - F1) / (1 - F3))) < (F3 - 1) * lam :=
      mul_lt_mul_of_pos_left hlam_strict (by linarith)
    have h1 : (F3 - 1) * (-((1 - F1) / (1 - F3))) = 1 - F1 := by
      field_simp [show 1 - F3 ≠ 0 by linarith]; ring
    linarith
  have hABC : 0 < pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 :=
    mul_pos (mul_pos_of_neg_of_neg hA hB) hC
  exact ⟨hA, hB, hC, hD, hD_pos, mul_nonneg hABC.le hD, fun hIoo ↦ mul_pos hABC (hD_pos hIoo)⟩

/-- Signs of `pencilA`, `pencilB`, `pencilC`, `pencilD`, and their product in Case (b). -/
theorem pencil_signs_b {δ : Fin 3 → ℝ} {F1 F3 νi : ℝ}
    (hδ : HasStandardSigns δ ∨ HasOppositeSigns δ) (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3)
    (hcase : F3⁻¹ < F1)
    (hν : νi ∈ Set.Icc (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3))) :
    let k := modB F1 F3; let lam := lambdaB F1 F3 νi
    pencilA δ lam ≤ 0 ∧ (νi ≠ 0 → pencilA δ lam < 0) ∧
    0 < pencilB δ F3 lam ∧ 0 < pencilC δ F1 ∧ pencilD F1 F3 lam ≤ 0 ∧
    (νi ∈ Set.Ioo (-(2 * legendreK k)) (2 * legendreK k) → pencilD F1 F3 lam < 0) ∧
    0 ≤ pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam ∧
    (νi ∈ Set.Ioo (-(2 * legendreK k)) (2 * legendreK k) → νi ≠ 0 →
      0 < pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam) := by
  have hk := modB_sq_lt_one hF11 hF3 hcase
  obtain ⟨h12, h02, h01⟩ := prod_signs_of_std_or_opp hδ
  obtain ⟨hlam0, hlam_le, hlt_inv⟩ := lambdaB_bounds hF11 hF3 hcase (νi := νi)
  set lam := lambdaB F1 F3 νi
  have hcoef : 0 < -((1 - F1) / (1 - F3)) :=
    neg_pos.2 (div_neg_of_pos_of_neg (by linarith) (by linarith))
  have hA_le : pencilA δ lam ≤ 0 := by
    rw [pencilA_apply, mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos hlam0 h12.le
  have hA_lt : νi ≠ 0 → pencilA δ lam < 0 := fun hν0 ↦ by
    have hsn := jacobiSn_half_ne_zero hk hν hν0
    have hpos : 0 < lam := by
      dsimp [lam]; rw [lambdaB_apply]; exact mul_pos hcoef (sq_pos_of_ne_zero hsn)
    rw [pencilA_apply, mul_assoc]; exact mul_neg_of_pos_of_neg hpos h12
  have h1lamF3 : 0 < 1 - lam * F3 := by
    have hlt : lam < F3⁻¹ := hlam_le.trans_lt hlt_inv
    have hmul : F3⁻¹ * F3 = 1 := inv_mul_cancel₀ (by linarith)
    nlinarith
  have hB : 0 < pencilB δ F3 lam := by rw [pencilB_apply, mul_assoc]; exact mul_pos h1lamF3 h02
  have hC : 0 < pencilC δ F1 := by
    rw [pencilC_apply, show -F1 * δ 0 * δ 1 = (-F1) * (δ 0 * δ 1) by ring]
    exact mul_pos_of_neg_of_neg (by linarith) h01
  have hD_le : pencilD F1 F3 lam ≤ 0 := by
    rw [pencilD_apply]
    have hmul : (F3 - 1) * lam ≤ (F3 - 1) * (-((1 - F1) / (1 - F3))) :=
      mul_le_mul_of_nonneg_left hlam_le (by linarith)
    have h1 : (F3 - 1) * (-((1 - F1) / (1 - F3))) = 1 - F1 := by
      field_simp [show 1 - F3 ≠ 0 by linarith]; ring
    linarith
  have hD_lt : νi ∈ Set.Ioo (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3)) →
      pencilD F1 F3 lam < 0 := fun hIoo ↦ by
    have hlt1 := jacobiSn_half_sq_lt_one hk hIoo
    have hlam_strict : lam < -((1 - F1) / (1 - F3)) := by
      rw [show lam = -((1 - F1) / (1 - F3)) * jacobiSn (modB F1 F3) (νi / 2) ^ 2 from rfl]
      nlinarith
    rw [pencilD_apply]
    have hmul : (F3 - 1) * lam < (F3 - 1) * (-((1 - F1) / (1 - F3))) :=
      mul_lt_mul_of_pos_left hlam_strict (by linarith)
    have h1 : (F3 - 1) * (-((1 - F1) / (1 - F3))) = 1 - F1 := by
      field_simp [show 1 - F3 ≠ 0 by linarith]; ring
    linarith
  have hBC : 0 < pencilB δ F3 lam * pencilC δ F1 := mul_pos hB hC
  refine ⟨hA_le, hA_lt, hB, hC, hD_le, hD_lt, ?_, fun hIoo hν0 ↦ ?_⟩
  · rw [show pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam =
      (pencilA δ lam * pencilD F1 F3 lam) * (pencilB δ F3 lam * pencilC δ F1) by ring]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hA_le hD_le) hBC.le
  · rw [show pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam =
      (pencilA δ lam * pencilD F1 F3 lam) * (pencilB δ F3 lam * pencilC δ F1) by ring]
    exact mul_pos (mul_pos_of_neg_of_neg (hA_lt hν0) (hD_lt hIoo)) hBC

/-- Signed square root `S_i = δ_1 δ_2 δ_3 √(λ (1 - λ F_3) (-F_1) (-(1 - F_1) - λ (1 - F_3)))`. -/
def pencilS (δ : Fin 3 → ℝ) (F1 F3 lam : ℝ) : ℝ :=
  δ 0 * δ 1 * δ 2 * √(lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3)))

theorem pencilS_def : pencilS = fun δ F1 F3 lam ↦
    δ 0 * δ 1 * δ 2 * √(lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3))) := by rfl

@[simp] theorem pencilS_apply (δ : Fin 3 → ℝ) (F1 F3 lam : ℝ) :
    pencilS δ F1 F3 lam =
      δ 0 * δ 1 * δ 2 * √(lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3))) := by rfl

/-- Negating `δ` negates `pencilS`. -/
theorem pencilS_neg_delta (δ : Fin 3 → ℝ) (F1 F3 lam : ℝ) :
    pencilS (-δ) F1 F3 lam = -pencilS δ F1 F3 lam := by
  simp only [pencilS_apply, Pi.neg_apply]; ring

/-- Whenever the discriminant radicand is nonnegative, `pencilS^2 = A_i B_i C_i D_i`. -/
theorem pencilS_sq (δ : Fin 3 → ℝ) {F1 F3 lam : ℝ}
    (hrad : 0 ≤ lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3))) :
    pencilS δ F1 F3 lam ^ 2 =
      pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam := by
  rw [pencilS_apply, mul_pow, Real.sq_sqrt hrad, pencilA_apply, pencilB_apply, pencilC_apply,
    pencilD_apply]
  ring

private theorem prod_delta_pos_of_std {δ : Fin 3 → ℝ} (hδ : HasStandardSigns δ) :
    0 < δ 0 * δ 1 * δ 2 := by
  obtain ⟨h0, h1, h2⟩ := (hasStandardSigns_iff δ).1 hδ
  rw [show δ 0 * δ 1 * δ 2 = (δ 0 * δ 2) * δ 1 by ring]
  exact mul_pos (mul_pos_of_neg_of_neg h0 h2) h1

private theorem prod_delta_neg_of_opp {δ : Fin 3 → ℝ} (hδ : HasOppositeSigns δ) :
    δ 0 * δ 1 * δ 2 < 0 := by
  obtain ⟨h0, h1, h2⟩ := hδ
  rw [show δ 0 * δ 1 * δ 2 = (δ 0 * δ 2) * δ 1 by ring]
  exact mul_neg_of_pos_of_neg (mul_pos h0 h2) h1

/-- Square and sign of `pencilS` in Case (a) under standard and opposite signs of `δ`. -/
theorem pencilS_spec_a {δ : Fin 3 → ℝ} {F1 F3 νi : ℝ}
    (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F1 < F3⁻¹)
    (hν : νi ∈ Set.Icc (-(2 * legendreK (modA F1 F3))) (2 * legendreK (modA F1 F3)))
    (hν0 : νi ≠ 0) :
    let k := modA F1 F3; let lam := lambdaA F1 F3 νi
    pencilS δ F1 F3 lam ^ 2 =
      pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam ∧
    (νi ∈ Set.Ioo (-(2 * legendreK k)) (2 * legendreK k) →
      (HasStandardSigns δ → 0 < pencilS δ F1 F3 lam) ∧
      (HasOppositeSigns δ → pencilS δ F1 F3 lam < 0)) := by
  set lam := lambdaA F1 F3 νi
  have hδ0 : HasStandardSigns ![-1, 1, -1] :=
    (hasStandardSigns_iff _).2
      ⟨by norm_num [cons_val_zero], by norm_num [cons_val_one], by norm_num⟩
  have hs0 := pencil_signs_a (Or.inl hδ0) hF10 hF11 hF3 hcase hν hν0
  have heq0 : pencilA ![-1, 1, -1] lam * pencilB ![-1, 1, -1] F3 lam * pencilC ![-1, 1, -1] F1 *
      pencilD F1 F3 lam = lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3)) := by
    simp only [pencilA_apply, pencilB_apply, pencilC_apply, pencilD_apply, cons_val_zero,
      cons_val_one, cons_val]; ring
  have hrad_ge : 0 ≤ lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3)) := by
    linarith [hs0.2.2.2.2.2.1]
  refine ⟨pencilS_sq δ hrad_ge, fun hIoo ↦ ⟨fun hstd ↦ ?_, fun hopp ↦ ?_⟩⟩
  · have hrad_pos : 0 < lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3)) := by
      linarith [hs0.2.2.2.2.2.2 hIoo]
    rw [pencilS_apply]; exact mul_pos (prod_delta_pos_of_std hstd) (Real.sqrt_pos.2 hrad_pos)
  · have hrad_pos : 0 < lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3)) := by
      linarith [hs0.2.2.2.2.2.2 hIoo]
    rw [pencilS_apply]
    exact mul_neg_of_neg_of_pos (prod_delta_neg_of_opp hopp) (Real.sqrt_pos.2 hrad_pos)

/-- Square and sign of `pencilS` in Case (b) under standard and opposite signs of `δ`. -/
theorem pencilS_spec_b {δ : Fin 3 → ℝ} {F1 F3 νi : ℝ}
    (hF10 : 0 < F1) (hF11 : F1 < 1) (hF3 : 1 < F3) (hcase : F3⁻¹ < F1)
    (hν : νi ∈ Set.Icc (-(2 * legendreK (modB F1 F3))) (2 * legendreK (modB F1 F3))) :
    let k := modB F1 F3; let lam := lambdaB F1 F3 νi
    pencilS δ F1 F3 lam ^ 2 =
      pencilA δ lam * pencilB δ F3 lam * pencilC δ F1 * pencilD F1 F3 lam ∧
    (νi ∈ Set.Ioo (-(2 * legendreK k)) (2 * legendreK k) → νi ≠ 0 →
      (HasStandardSigns δ → 0 < pencilS δ F1 F3 lam) ∧
      (HasOppositeSigns δ → pencilS δ F1 F3 lam < 0)) := by
  set lam := lambdaB F1 F3 νi
  have hδ0 : HasStandardSigns ![-1, 1, -1] :=
    (hasStandardSigns_iff _).2
      ⟨by norm_num [cons_val_zero], by norm_num [cons_val_one], by norm_num⟩
  have hs0 := pencil_signs_b (Or.inl hδ0) hF10 hF11 hF3 hcase hν
  have heq0 : pencilA ![-1, 1, -1] lam * pencilB ![-1, 1, -1] F3 lam * pencilC ![-1, 1, -1] F1 *
      pencilD F1 F3 lam = lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3)) := by
    simp only [pencilA_apply, pencilB_apply, pencilC_apply, pencilD_apply, cons_val_zero,
      cons_val_one, cons_val]; ring
  have hrad_ge : 0 ≤ lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3)) := by
    linarith [hs0.2.2.2.2.2.2.1]
  refine ⟨pencilS_sq δ hrad_ge, fun hIoo hν0 ↦ ⟨fun hstd ↦ ?_, fun hopp ↦ ?_⟩⟩
  · have hrad_pos : 0 < lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3)) := by
      linarith [hs0.2.2.2.2.2.2.2 hIoo hν0]
    rw [pencilS_apply]; exact mul_pos (prod_delta_pos_of_std hstd) (Real.sqrt_pos.2 hrad_pos)
  · have hrad_pos : 0 < lam * (1 - lam * F3) * (-F1) * (-(1 - F1) - lam * (1 - F3)) := by
      linarith [hs0.2.2.2.2.2.2.2 hIoo hν0]
    rw [pencilS_apply]
    exact mul_neg_of_neg_of_pos (prod_delta_neg_of_opp hopp) (Real.sqrt_pos.2 hrad_pos)

/-- Concrete non-vacuity witness showing both Case (a) and Case (b) hypotheses are jointly
satisfied on genuine non-degenerate points `(δ, X)` in `ℝ^3`. -/
theorem nonvacuity_case_a_and_b :
    let δ : Fin 3 → ℝ := ![-1 / 5, 3 / 10, -1 / 4]
    let Xa : Fin 3 → ℝ := ![1 / 2, 7 / 10, 2]
    let Xb : Fin 3 → ℝ := ![2, 7 / 10, 1 / 2]
    HasStandardSigns δ ∧
    (0 < conservedF1 δ Xa ∧ conservedF1 δ Xa < 1 ∧ 1 < conservedF3 δ Xa ∧
     conservedF1 δ Xa < (conservedF3 δ Xa)⁻¹ ∧ 1 < conservedF2 δ Xa ∧
     Xa ∈ cylinder1 δ (conservedF1 δ Xa) ∩ cylinder3 δ (conservedF3 δ Xa)) ∧
    (0 < conservedF1 δ Xb ∧ conservedF1 δ Xb < 1 ∧ 1 < conservedF3 δ Xb ∧
     (conservedF3 δ Xb)⁻¹ < conservedF1 δ Xb ∧ conservedF2 δ Xb < 1 ∧
     Xb ∈ cylinder1 δ (conservedF1 δ Xb) ∩ cylinder3 δ (conservedF3 δ Xb)) := by
  have hδ : HasStandardSigns ![-1 / 5, 3 / 10, -1 / 4] :=
    (hasStandardSigns_iff _).2
      ⟨by norm_num [cons_val_zero], by norm_num [cons_val_one], by norm_num⟩
  refine ⟨hδ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · norm_num [conservedF1_apply, cons_val_zero, cons_val_one, cons_val]
  · norm_num [conservedF1_apply, cons_val_zero, cons_val_one, cons_val]
  · norm_num [conservedF3_apply, cons_val_zero, cons_val_one, cons_val]
  · norm_num [conservedF1_apply, conservedF3_apply, cons_val_zero, cons_val_one, cons_val]
  · norm_num [conservedF2_apply, cons_val_zero, cons_val_one, cons_val]
  · exact mem_cylinder1_of_conserved (by norm_num [cons_val_zero, cons_val_one, cons_val])
  · exact mem_cylinder3_of_conserved (by norm_num [cons_val_zero, cons_val_one, cons_val])
  · norm_num [conservedF1_apply, cons_val_zero, cons_val_one, cons_val]
  · norm_num [conservedF1_apply, cons_val_zero, cons_val_one, cons_val]
  · norm_num [conservedF3_apply, cons_val_zero, cons_val_one, cons_val]
  · norm_num [conservedF1_apply, conservedF3_apply, cons_val_zero, cons_val_one, cons_val]
  · norm_num [conservedF2_apply, cons_val_zero, cons_val_one, cons_val]
  · exact mem_cylinder1_of_conserved (by norm_num [cons_val_zero, cons_val_one, cons_val])
  · exact mem_cylinder3_of_conserved (by norm_num [cons_val_zero, cons_val_one, cons_val])

end Papers.arxiv_2206_12003
