module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Dutta and A. K. Das,
"Solution of oligopoly market equilibrium problem using modified newton method",
arXiv:2209.07966 (2022-09-16), https://arxiv.org/abs/2209.07966.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07966.ModifiedNewtonMethod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Counterexamples and Sharpness Witnesses for Modified Newton (`arXiv:2209.07966`, Sec. 3.1)

Explicit counterexamples documenting statement discrepancies in Section 3.1 of Dutta and Das
(`arXiv:2209.07966`):

1. `exists_modifiedNewton_diag_singular_at_root`: for `n ≥ 1`, all four diagonal perturbation
   matrices `diag(t_i ψ_i(z^k))`, `diag(λ_i ψ_i(z^k)^2)`, `diag(μ_i ψ_i(x^k)^2)`, and
   `diag(η_i ψ_i(w^k)^2)` vanish at any root `z*` and are therefore singular.
2. `not_modifiedNewtonSignRules_of_apply_eq_zero` and
   `not_exists_sign_extension_modifiedNewtonSignRules`: because `Real.sign 0 = 0`, no parameter
   choice can satisfy `ModifiedNewtonSignRules` when `ψ_i(z) = 0` and `∂ψ_i/∂z_i(z) ≠ 0`, and no
   extension `s : ℝ → ℝ` of sign to `0` can rescue the Step-1 sign rule across `ψ(z) = ±z`.
3. `exists_punctured_nhd_modifiedNewton_hypotheses`,
   `not_seventhOrder_modifiedNewton_quadratic_1d`, and `not_seventhOrder_theorem3_2`: on
   `ψ(z) = z + z^2` at `z* = 0` with unit parameters, `ψ` is `C³`, `ψ'(0)` is invertible, all
   four diagonal and combined step matrices are invertible on the two-sided punctured ball
   `Metric.ball 0 (1 / 16) \ {0}` (and `ModifiedNewtonSignRules` holds with `t(u) = sgn(ψ_0(u))`),
   yet `(1 / 32) z_k^4 ≤ z_{k+1} ≤ (1 / 4) z_k^4` for every `z₀ ∈ (0, 1 / 10]`, refuting
   seventh-order convergence in Theorem 3.2.
4. `not_superlinear_modifiedNewton_singular_root_1d`: on `ψ(z) = z^2` at the singular root `z* = 0`
   with unit parameters and `z₀ = 1 / 10`, `(1 / 8) z_k ≤ z_{k+1}`, refuting Q-superlinear
   convergence when `ψ'(z*)` is singular.

## Main declarations

- `not_modifiedNewtonSignRules_of_apply_eq_zero`
- `not_exists_sign_extension_modifiedNewtonSignRules`
- `exists_modifiedNewton_diag_singular_at_root`
- `exists_punctured_nhd_modifiedNewton_hypotheses`
- `not_seventhOrder_modifiedNewton_quadratic_1d`
- `not_seventhOrder_theorem3_2`
- `not_superlinear_modifiedNewton_singular_root_1d`

## Source correspondence

- `main.tex`, Section 3.1 (lines 247–275) and Section 5 (line 329).

## Formalization notes

See `Papers/arxiv_2209_07966/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for full mathematical discussion of these items.
-/

@[expose] public section

namespace Papers.arxiv_2209_07966

open Optimization Filter Set
open scoped Topology Matrix

section Counterexamples

/-- At a zero coordinate `ψ z i = 0` where `∂ψ_i/∂z_i(z) ≠ 0`, no parameter choice can satisfy
`ModifiedNewtonSignRules` (since `Real.sign 0 = 0`). -/
theorem not_modifiedNewtonSignRules_of_apply_eq_zero {n : ℕ}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {t lam mu eta z : Fin n → ℝ} {i : Fin n}
    (hψi : ψ z i = 0) (hJii : Complementarity.jacobianMatrix ψ z i i ≠ 0) :
    ¬ ModifiedNewtonSignRules ψ t lam mu eta z := by
  intro hrules; have h1 := (hrules i).1
  rw [hψi, mul_zero, Real.sign_zero, eq_comm, Real.sign_eq_zero_iff] at h1; exact hJii h1

/-- **Impossibility of extending `Real.sign` at zero for Step 1**: no function `s : ℝ → ℝ`
extending `1` on `(0, ∞)` and `-1` on `(-∞, 0)` can satisfy the Step-1 sign identity
`s (t 0 * ψ z 0) = s (∂ψ_0/∂z_0(z))` whenever `ψ z 0 = 0` and `∂ψ_0/∂z_0(z) ≠ 0`. -/
theorem not_exists_sign_extension_modifiedNewtonSignRules :
    ¬ ∃ s : ℝ → ℝ, (∀ x : ℝ, 0 < x → s x = 1) ∧ (∀ x : ℝ, x < 0 → s x = -1) ∧
      ∀ (ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (t z : Fin 1 → ℝ),
        ψ z 0 = 0 → Complementarity.jacobianMatrix ψ z 0 0 ≠ 0 →
          s (t 0 * ψ z 0) = s (Complementarity.jacobianMatrix ψ z 0 0) := by
  rintro ⟨s, hs_pos, hs_neg, hs_eq⟩
  let ψPos : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ z 0
  let ψNeg : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ -z 0
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have hJPos : Complementarity.jacobianMatrix ψPos 0 0 0 = 1 := by
    have hpi : HasFDerivAt ψPos (ContinuousLinearMap.pi fun _ : Fin 1 ↦ proj0) 0 :=
      hasFDerivAt_pi.mpr fun _ ↦ proj0.hasFDerivAt
    rw [Complementarity.jacobianMatrix_of_hasFDerivAt hpi]; simp [proj0]
  have hJNeg : Complementarity.jacobianMatrix ψNeg 0 0 0 = -1 := by
    have hpi : HasFDerivAt ψNeg (ContinuousLinearMap.pi fun _ : Fin 1 ↦ -proj0) 0 :=
      hasFDerivAt_pi.mpr fun _ ↦ proj0.hasFDerivAt.neg
    rw [Complementarity.jacobianMatrix_of_hasFDerivAt hpi]; simp [proj0]
  have h1 : s 0 = 1 := by
    have h := hs_eq ψPos 0 0 rfl (by rw [hJPos]; norm_num)
    have h0 : (0 : Fin 1 → ℝ) 0 * ψPos 0 0 = 0 := zero_mul _
    rw [h0, hJPos, hs_pos 1 zero_lt_one] at h
    exact h
  have h2 : s 0 = -1 := by
    have h := hs_eq ψNeg 0 0 (by simp [ψNeg]) (by rw [hJNeg]; norm_num)
    have h0 : (0 : Fin 1 → ℝ) 0 * ψNeg 0 0 = 0 := zero_mul _
    rw [h0, hJNeg, hs_neg (-1) (by norm_num)] at h
    exact h
  linarith only [h1, h2]

/-- **Diagonal singularity at any root**: for `n ≥ 1` (`[NeZero n]`), whenever `ψ zStar = 0`, all
four diagonal perturbation matrices in Theorem 3.2 vanish at `zStar` and are therefore singular. -/
theorem exists_modifiedNewton_diag_singular_at_root {n : ℕ} [NeZero n]
    (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (t lam mu eta zStar : Fin n → ℝ) (hzStar : ψ zStar = 0) :
    ¬ IsUnit (Matrix.diagonal (fun i ↦ t i * ψ zStar i)) ∧
    ¬ IsUnit (Matrix.diagonal (fun i ↦ lam i * (ψ zStar i) ^ 2)) ∧
    ¬ IsUnit (Matrix.diagonal (fun i ↦ mu i * (ψ (modifiedNewtonX ψ t lam zStar) i) ^ 2)) ∧
    ¬ IsUnit (Matrix.diagonal (fun i ↦ eta i * (ψ (modifiedNewtonW ψ t lam mu zStar) i) ^ 2)) := by
  have hnot0 : ¬ IsUnit (0 : Matrix (Fin n) (Fin n) ℝ) := by
    intro h0; have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h0
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
    rw [Matrix.det_zero] at hdet; exact not_isUnit_zero hdet
  have hdiag0 : ∀ d : Fin n → ℝ, (∀ i, d i = 0) →
      Matrix.diagonal d = (0 : Matrix (Fin n) (Fin n) ℝ) := fun d hd ↦ by
    ext i j; by_cases hij : i = j <;> simp [hij, hd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdiag0 _ fun i ↦ by simp [hzStar]]; exact hnot0
  · rw [hdiag0 _ fun i ↦ by simp [hzStar]]; exact hnot0
  · rw [hdiag0 _ fun i ↦ by simp [modifiedNewtonX_fixed hzStar, hzStar]]; exact hnot0
  · rw [hdiag0 _ fun i ↦ by simp [modifiedNewtonW_fixed hzStar, hzStar]]; exact hnot0

private lemma fin_one_matrix_isUnit_iff (M : Matrix (Fin 1) (Fin 1) ℝ) : IsUnit M ↔ M 0 0 ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]

private lemma fin_one_matrix_inv_apply (M : Matrix (Fin 1) (Fin 1) ℝ) : M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  by_cases h0 : M 0 0 = 0
  · have hnot : ¬ IsUnit M.det := by rw [Matrix.det_fin_one, isUnit_iff_ne_zero]; simpa using h0
    rw [Matrix.nonsing_inv_apply_not_isUnit M hnot, h0, inv_zero]; rfl
  · have hdet : IsUnit M.det := by rw [Matrix.det_fin_one, isUnit_iff_ne_zero]; exact h0
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_right hmul

private lemma fin_one_mulVec_apply (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ) :
    (M *ᵥ v) 0 = M 0 0 * v 0 := by simp [Matrix.mulVec, dotProduct]

private lemma fin_one_matrix_pow_two_apply (M : Matrix (Fin 1) (Fin 1) ℝ) :
    (M ^ 2) 0 0 = (M 0 0) ^ 2 := by simp [sq, Matrix.mul_apply]

private lemma fin_one_norm_of_pos {z : Fin 1 → ℝ} (hz : 0 < z 0) : ‖z‖ = z 0 := by
  have heq : ‖z‖ = |z 0| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
      rw [Subsingleton.elim i 0, Real.norm_eq_abs])
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z 0)
  rw [heq, abs_of_pos hz]

private lemma fin_one_tendsto_zero {z : ℕ → Fin 1 → ℝ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hpos : ∀ k, 0 < z k 0) (hlin : ∀ k, z (k + 1) 0 ≤ r * z k 0) :
    Filter.Tendsto (fun k ↦ z k 0) Filter.atTop (𝓝 0) ∧ Filter.Tendsto z Filter.atTop (𝓝 0) := by
  have hlim0 : Filter.Tendsto (fun k ↦ z k 0) Filter.atTop (𝓝 0) :=
    ConvergesQLinearlyTo.tendsto (⟨hr0, hr1, Filter.Eventually.of_forall fun k ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hpos (k + 1)), Real.dist_eq, sub_zero,
        abs_of_pos (hpos k)]; exact hlin k⟩ : ConvergesQLinearlyTo (fun k ↦ z k 0) 0 r)
  have hnorm_eq : (fun k ↦ ‖z k - 0‖) = fun k ↦ z k 0 :=
    funext fun k ↦ by rw [sub_zero]; exact fin_one_norm_of_pos (hpos k)
  refine ⟨hlim0, ?_⟩; rw [tendsto_iff_norm_sub_tendsto_zero, hnorm_eq]; exact hlim0

private def FinOneStepUnits (ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (t p u : Fin 1 → ℝ) : Prop :=
  IsUnit (Matrix.diagonal (fun i ↦ t i * ψ u i)) ∧
  IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ u i) ^ 2)) ∧
  IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonX ψ t p u) i) ^ 2)) ∧
  IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonW ψ t p p u) i) ^ 2)) ∧
  IsUnit (modifiedNewtonMat1 ψ t u) ∧
  IsUnit (modifiedNewtonMat2 ψ p u (modifiedNewtonY ψ t u)) ∧
  IsUnit (modifiedNewtonMat3 ψ p (modifiedNewtonX ψ t p u) (modifiedNewtonY ψ t u)) ∧
  IsUnit (modifiedNewtonMat4 ψ p (modifiedNewtonW ψ t p p u))

private lemma fin_one_all_isUnit_and_signRules {ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ)} {z : Fin 1 → ℝ}
    (hψz : 0 < ψ z 0) (hψx : 0 < ψ (modifiedNewtonX ψ (fun _ ↦ 1) (fun _ ↦ 1) z) 0)
    (hψw : 0 < ψ (modifiedNewtonW ψ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) z) 0)
    (hm1 : 0 < modifiedNewtonMat1 ψ (fun _ ↦ 1) z 0 0)
    (hm2 : 0 < modifiedNewtonMat2 ψ (fun _ ↦ 1) z (modifiedNewtonY ψ (fun _ ↦ 1) z) 0 0)
    (hm3 : 0 < modifiedNewtonMat3 ψ (fun _ ↦ 1)
      (modifiedNewtonX ψ (fun _ ↦ 1) (fun _ ↦ 1) z) (modifiedNewtonY ψ (fun _ ↦ 1) z) 0 0)
    (hm4 : 0 < modifiedNewtonMat4 ψ (fun _ ↦ 1)
      (modifiedNewtonW ψ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) z) 0 0)
    (hJz : 0 < Complementarity.jacobianMatrix ψ z 0 0)
    (hJx : 0 < Complementarity.jacobianMatrix ψ (modifiedNewtonX ψ (fun _ ↦ 1) (fun _ ↦ 1) z) 0 0)
    (hJw : 0 < Complementarity.jacobianMatrix ψ
      (modifiedNewtonW ψ (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) z) 0 0) :
    let p : Fin 1 → ℝ := fun _ ↦ 1
    FinOneStepUnits ψ p p z ∧ ModifiedNewtonSignRules ψ p p p p z := by
  refine ⟨⟨(fin_one_matrix_isUnit_iff _).mpr (by simpa using hψz.ne'),
    (fin_one_matrix_isUnit_iff _).mpr (by simpa using (sq_pos_of_pos hψz).ne'),
    (fin_one_matrix_isUnit_iff _).mpr (by simpa using (sq_pos_of_pos hψx).ne'),
    (fin_one_matrix_isUnit_iff _).mpr (by simpa using (sq_pos_of_pos hψw).ne'),
    (fin_one_matrix_isUnit_iff _).mpr hm1.ne', (fin_one_matrix_isUnit_iff _).mpr hm2.ne',
    (fin_one_matrix_isUnit_iff _).mpr hm3.ne', (fin_one_matrix_isUnit_iff _).mpr hm4.ne'⟩,
    fun i ↦ ?_⟩
  rw [Subsingleton.elim i 0]
  exact ⟨by rw [one_mul, Real.sign_of_pos hψz, Real.sign_of_pos hJz],
    by rw [Real.sign_one, Real.sign_of_pos hJz], by rw [Real.sign_one, Real.sign_of_pos hJx],
    by rw [Real.sign_one, Real.sign_of_pos hJw]⟩

private lemma jacobianMatrix_quad1d (z : Fin 1 → ℝ) :
    Complementarity.jacobianMatrix (fun u : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ u 0 + (u 0) ^ 2) z =
      Matrix.of fun _ _ ↦ 1 + 2 * z 0 := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have h0 : HasFDerivAt (fun u : Fin 1 → ℝ ↦ u 0) proj0 z := proj0.hasFDerivAt
  have hpi : HasFDerivAt (fun u : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ u 0 + (u 0) ^ 2)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (1 + 2 * z 0) • proj0) z :=
    hasFDerivAt_pi.mpr fun _ ↦ by
      convert h0.add (by simpa [mul_comm] using h0.pow 2) using 1; ext v; simp [proj0]; ring
  rw [Complementarity.jacobianMatrix_of_hasFDerivAt hpi]; ext i j
  rw [Subsingleton.elim j 0]; simp [proj0]

private lemma quad1d_step_bounds (z : Fin 1 → ℝ) (hz_pos : 0 < z 0) :
    let ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ u 0 + (u 0) ^ 2
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let z₁ := modifiedNewtonStep ψ p p p p z
    FinOneStepUnits ψ p p z ∧ ModifiedNewtonSignRules ψ p p p p z ∧
    (z 0 ≤ 1 / 10 → (1 / 32 : ℝ) * (z 0) ^ 4 ≤ z₁ 0 ∧ z₁ 0 ≤ (1 / 4 : ℝ) * (z 0) ^ 4) := by
  intro ψ p z₁; let u : ℝ := z 0; have hu_pos : 0 < u := hz_pos
  let y := modifiedNewtonY ψ p z; let x := modifiedNewtonX ψ p p z
  let w := modifiedNewtonW ψ p p p z
  have hJ_z : Complementarity.jacobianMatrix ψ z 0 0 = 1 + 2 * u := by
    rw [jacobianMatrix_quad1d z]; rfl
  have hm1_val : modifiedNewtonMat1 ψ p z 0 0 = 1 + 3 * u + u ^ 2 := by
    rw [modifiedNewtonMat1_def, Matrix.add_apply, hJ_z, Matrix.diagonal_apply_eq, one_mul]
    dsimp [ψ, u]; ring
  have hy_eq : y 0 = u * (1 + 5 * u + 2 * u ^ 2) / (2 * (1 + 3 * u + u ^ 2)) := by
    simp only [y, modifiedNewtonY_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply, hm1_val]
    dsimp [ψ, u]; field_simp [show (1 : ℝ) + 3 * u + u ^ 2 ≠ 0 by positivity]; ring
  have hy_gt_half : u / 2 < y 0 := by
    rw [hy_eq, lt_div_iff₀ (by positivity)]; nlinarith only [hu_pos]
  have hy_pos : 0 < y 0 := by linarith only [hu_pos, hy_gt_half]
  have hy_lt_u : y 0 < u := by rw [hy_eq, div_lt_iff₀ (by positivity)]; nlinarith only [hu_pos]
  have hJy_val : Complementarity.jacobianMatrix ψ y 0 0 = 1 + 2 * y 0 := by
    rw [jacobianMatrix_quad1d y]; rfl
  have hm2_val : modifiedNewtonMat2 ψ p z y 0 0 =
      (1 + 2 * u) ^ 2 + (1 + 2 * y 0) ^ 2 + (u + u ^ 2) ^ 2 := by
    rw [modifiedNewtonMat2_def, Matrix.add_apply, Matrix.add_apply, fin_one_matrix_pow_two_apply,
      fin_one_matrix_pow_two_apply, hJ_z, hJy_val, Matrix.diagonal_apply_eq, one_mul]
  have hm2_ge : 2 ≤ modifiedNewtonMat2 ψ p z y 0 0 := by
    rw [hm2_val]; nlinarith only [hu_pos, hy_pos, sq_nonneg (u + u ^ 2)]
  have hm2_nz : (1 + 2 * u) ^ 2 + (1 + 2 * y 0) ^ 2 + (u + u ^ 2) ^ 2 ≠ 0 := by positivity
  have hx_eq : x 0 =
      u * (1 + 2 * u + 3 * y 0 + 3 * u ^ 2 + 4 * (y 0) ^ 2 - y 0 * u + (u + u ^ 2) ^ 2) /
        modifiedNewtonMat2 ψ p z y 0 0 := by
    simp only [x, modifiedNewtonX_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply,
      Matrix.add_apply]
    change z 0 - 2⁻¹ * ((modifiedNewtonMat2 ψ p z y 0 0)⁻¹ *
      ((Complementarity.jacobianMatrix ψ z 0 0 + Complementarity.jacobianMatrix ψ y 0 0) *
        ψ z 0)) = _
    rw [hJ_z, hJy_val, hm2_val]; dsimp [ψ, u]; field_simp [hm2_nz]; ring
  have hx_gt_half : u / 2 < x 0 := by
    have hdiff : x 0 - u / 2 = u * (2 * y 0 + 2 * u ^ 2 + 4 * (y 0) ^ 2 - 2 * y 0 * u +
        (u + u ^ 2) ^ 2) / (2 * modifiedNewtonMat2 ψ p z y 0 0) := by
      rw [hx_eq, hm2_val]; field_simp [hm2_nz]; ring
    have hquad : 0 < 2 * y 0 + 2 * u ^ 2 + 4 * (y 0) ^ 2 - 2 * y 0 * u + (u + u ^ 2) ^ 2 := by
      nlinarith only [sq_nonneg (u - y 0), hy_pos, hu_pos, sq_nonneg (u + u ^ 2)]
    linarith only [show 0 < x 0 - u / 2 by rw [hdiff]; positivity]
  have hx_pos : 0 < x 0 := by linarith only [hu_pos, hx_gt_half]
  have hJx_val : Complementarity.jacobianMatrix ψ x 0 0 = 1 + 2 * x 0 := by
    rw [jacobianMatrix_quad1d x]; rfl
  have hm3_val : modifiedNewtonMat3 ψ p x y 0 0 =
      (1 + 2 * x 0) ^ 2 + (1 + 2 * y 0) ^ 2 + (x 0 + (x 0) ^ 2) ^ 2 := by
    rw [modifiedNewtonMat3_def, Matrix.add_apply, Matrix.add_apply, fin_one_matrix_pow_two_apply,
      fin_one_matrix_pow_two_apply, hJx_val, hJy_val, Matrix.diagonal_apply_eq, one_mul]
  have hm3_ge : 2 ≤ modifiedNewtonMat3 ψ p x y 0 0 := by
    rw [hm3_val]; nlinarith only [hx_pos, hy_pos, sq_nonneg (x 0 + (x 0) ^ 2)]
  have hm3_pos : 0 < modifiedNewtonMat3 ψ p x y 0 0 := by linarith only [hm3_ge]
  have hw_eq : w 0 = x 0 * (2 * y 0 + 2 * (x 0) ^ 2 + 4 * (y 0) ^ 2 - 2 * x 0 * y 0 +
      (x 0 + (x 0) ^ 2) ^ 2) / modifiedNewtonMat3 ψ p x y 0 0 := by
    simp only [w, modifiedNewtonW_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply,
      Matrix.add_apply]
    change x 0 - (modifiedNewtonMat3 ψ p x y 0 0)⁻¹ *
      ((Complementarity.jacobianMatrix ψ x 0 0 + Complementarity.jacobianMatrix ψ y 0 0) *
        ψ x 0) = _
    rw [hJx_val, hJy_val, hm3_val]; dsimp [ψ]
    field_simp [show (1 + 2 * x 0) ^ 2 + (1 + 2 * y 0) ^ 2 + (x 0 + (x 0) ^ 2) ^ 2 ≠ 0 by
      positivity]; ring
  have hw_num_pos : 0 < 2 * y 0 + 2 * (x 0) ^ 2 + 4 * (y 0) ^ 2 - 2 * x 0 * y 0 +
      (x 0 + (x 0) ^ 2) ^ 2 := by
    nlinarith only [sq_nonneg (x 0 - y 0), hy_pos, hx_pos, sq_nonneg (x 0 + (x 0) ^ 2)]
  have hw_pos : 0 < w 0 := by rw [hw_eq]; exact div_pos (mul_pos hx_pos hw_num_pos) hm3_pos
  have hJw_val : Complementarity.jacobianMatrix ψ w 0 0 = 1 + 2 * w 0 := by
    rw [jacobianMatrix_quad1d w]; rfl
  have hm4_val : modifiedNewtonMat4 ψ p w 0 0 = 1 + 2 * w 0 + (w 0 + (w 0) ^ 2) ^ 2 := by
    rw [modifiedNewtonMat4_def, Matrix.add_apply, hJw_val, Matrix.diagonal_apply_eq, one_mul]
  have hm4_pos : 0 < modifiedNewtonMat4 ψ p w 0 0 := by rw [hm4_val]; positivity
  have hz1_eq : z₁ 0 = (w 0) ^ 2 * (1 + w 0 * (1 + w 0) ^ 2) / modifiedNewtonMat4 ψ p w 0 0 := by
    simp only [z₁, modifiedNewtonStep_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply]
    change w 0 - (modifiedNewtonMat4 ψ p w 0 0)⁻¹ * ψ w 0 = _
    rw [hm4_val]; dsimp [ψ]; field_simp [show 1 + 2 * w 0 + (w 0 + (w 0) ^ 2) ^ 2 ≠ 0 by
      positivity]; ring
  obtain ⟨hunits, hsign⟩ := fin_one_all_isUnit_and_signRules
    (by dsimp [ψ, u]; positivity) (by dsimp [ψ]; positivity) (by dsimp [ψ]; positivity)
    (by rw [hm1_val]; positivity) (by linarith only [hm2_ge]) hm3_pos hm4_pos
    (by rw [hJ_z]; positivity) (by rw [hJx_val]; positivity) (by rw [hJw_val]; positivity)
  refine ⟨hunits, hsign, fun hu_tenth ↦ ?_⟩
  have hy_le : y 0 ≤ (5 / 8 : ℝ) * u := by
    rw [hy_eq, div_le_iff₀ (by positivity)]; nlinarith only [hu_pos, hu_tenth]
  have hx_le : x 0 ≤ (3 / 5 : ℝ) * u := by
    have hdiff : x 0 - u / 2 = u * (2 * y 0 + 2 * u ^ 2 + 4 * (y 0) ^ 2 - 2 * y 0 * u +
        (u + u ^ 2) ^ 2) / (2 * modifiedNewtonMat2 ψ p z y 0 0) := by
      rw [hx_eq, hm2_val]; field_simp [hm2_nz]; ring
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ u + u ^ 2)
      (by nlinarith only [hu_pos, hu_tenth] : u + u ^ 2 ≤ 11 / 100) 2
    have hnum_le : 2 * y 0 + 2 * u ^ 2 + 4 * (y 0) ^ 2 - 2 * y 0 * u + (u + u ^ 2) ^ 2 ≤ 2 / 5 :=
      by nlinarith only [hu_pos, hy_pos, hy_lt_u, hu_tenth, hsq]
    linarith only [show x 0 - u / 2 ≤ u * (2 / 5) / 4 by
      rw [hdiff]; exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le hu_pos.le)
        (by norm_num) (by linarith only [hm2_ge])]
  have hw_le : w 0 ≤ (1 / 2 : ℝ) * u ^ 2 := by
    have hx_sq : (x 0) ^ 2 ≤ (1 / 25 : ℝ) * u := by nlinarith only [hx_pos, hx_le, hu_tenth]
    have hy_sq : (y 0) ^ 2 ≤ (1 / 25 : ℝ) * u := by nlinarith only [hy_pos, hy_le, hu_tenth]
    have hxx2 : (x 0 + (x 0) ^ 2) ^ 2 ≤ (1 / 10 : ℝ) * u :=
      (pow_le_pow_left₀ (by positivity) (by nlinarith only [hx_le, hx_sq, hu_pos] :
        x 0 + (x 0) ^ 2 ≤ u) 2).trans (by nlinarith only [hu_pos, hu_tenth])
    have hnum_le : 2 * y 0 + 2 * (x 0) ^ 2 + 4 * (y 0) ^ 2 - 2 * x 0 * y 0 +
        (x 0 + (x 0) ^ 2) ^ 2 ≤ (5 / 3 : ℝ) * u := by
      nlinarith only [hy_le, hx_sq, hy_sq, hxx2, hx_pos, hy_pos]
    rw [hw_eq]; exact (div_le_div₀ (by positivity) (mul_le_mul hx_le hnum_le hw_num_pos.le
      (by positivity)) (by norm_num) hm3_ge).trans_eq (by ring)
  have hw_ge : u ^ 2 / 5.2 ≤ w 0 := by
    have hx_tenth : x 0 ≤ 3 / 50 := by nlinarith only [hx_le, hu_tenth]
    have hy_tenth : y 0 ≤ 5 / 80 := by nlinarith only [hy_le, hu_tenth]
    have hm3_le : modifiedNewtonMat3 ψ p x y 0 0 ≤ 2.6 := by
      rw [hm3_val]; nlinarith only [pow_le_pow_left₀ (by positivity) (by linarith only [hx_tenth] :
        1 + 2 * x 0 ≤ 1.12) 2, pow_le_pow_left₀ (by positivity) (by linarith only [hy_tenth] :
        1 + 2 * y 0 ≤ 1.125) 2, pow_le_pow_left₀ (by positivity)
        (by nlinarith only [hx_pos, hx_tenth] : x 0 + (x 0) ^ 2 ≤ 0.07) 2]
    have hnum_ge : u ^ 2 / 2 ≤ x 0 * (2 * y 0 + 2 * (x 0) ^ 2 + 4 * (y 0) ^ 2 - 2 * x 0 * y 0 +
        (x 0 + (x 0) ^ 2) ^ 2) := by
      nlinarith only [sq_nonneg (x 0 - y 0), hx_gt_half, hy_gt_half, hu_pos, hx_pos, hy_pos,
        sq_nonneg (x 0 + (x 0) ^ 2)]
    rw [hw_eq]; exact (div_le_div₀ (by positivity) hnum_ge hm3_pos hm3_le).trans_eq' (by ring)
  have hz1_le : z₁ 0 ≤ (1 / 4 : ℝ) * u ^ 4 := by
    have hz1_le_w2 : z₁ 0 ≤ (w 0) ^ 2 := by
      rw [hz1_eq, div_le_iff₀ hm4_pos]; exact mul_le_mul_of_nonneg_left
        (by rw [hm4_val]; nlinarith only [hw_pos, hw_le, hu_pos, hu_tenth]) (sq_nonneg (w 0))
    exact hz1_le_w2.trans ((pow_le_pow_left₀ hw_pos.le hw_le 2).trans_eq (by ring))
  have hz1_ge : (1 / 32 : ℝ) * u ^ 4 ≤ z₁ 0 := by
    have hw_200 : w 0 ≤ 1 / 200 := hw_le.trans (by nlinarith only [hu_pos, hu_tenth])
    have hm4_le : modifiedNewtonMat4 ψ p w 0 0 ≤ 1.02 := by
      rw [hm4_val]; nlinarith only [hw_200, pow_le_pow_left₀ (by positivity)
        (by nlinarith only [hw_pos, hw_200] : w 0 + (w 0) ^ 2 ≤ 0.006) 2]
    have hnum_ge : (w 0) ^ 2 ≤ (w 0) ^ 2 * (1 + w 0 * (1 + w 0) ^ 2) :=
      (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left
        (by linarith only [show 0 ≤ w 0 * (1 + w 0) ^ 2 by positivity]) (sq_nonneg _))
    have h4_le : (1 / 32 : ℝ) * u ^ 4 ≤ (u ^ 2 / 5.2) ^ 2 / 1.02 :=
      (mul_le_mul_of_nonneg_right (by norm_num : (1 / 32 : ℝ) ≤ 1 / (5.2 ^ 2 * 1.02))
        (pow_nonneg hu_pos.le 4)).trans_eq (by ring)
    have hdiv : (w 0) ^ 2 / 1.02 ≤ z₁ 0 := by
      rw [hz1_eq]; exact div_le_div₀ (by positivity) hnum_ge hm4_pos hm4_le
    exact h4_le.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw_ge 2)
      (by norm_num)).trans hdiv)
  exact ⟨hz1_ge, hz1_le⟩

private lemma quad1d_neg_ball_bounds (z : Fin 1 → ℝ) (hz_gt : -1 / 16 < z 0) (hz_neg : z 0 < 0) :
    let ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ u 0 + (u 0) ^ 2
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let t : Fin 1 → ℝ := fun _ ↦ Real.sign (ψ z 0)
    IsUnit (Matrix.diagonal (fun i ↦ p i * ψ z i)) ∧
    IsUnit (Matrix.diagonal (fun i ↦ t i * ψ z i)) ∧
    IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ z i) ^ 2)) ∧
    IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonX ψ p p z) i) ^ 2)) ∧
    IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonW ψ p p p z) i) ^ 2)) ∧
    IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonX ψ t p z) i) ^ 2)) ∧
    IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonW ψ t p p z) i) ^ 2)) ∧
    IsUnit (modifiedNewtonMat1 ψ p z) ∧
    IsUnit (modifiedNewtonMat1 ψ t z) ∧
    IsUnit (modifiedNewtonMat2 ψ p z (modifiedNewtonY ψ p z)) ∧
    IsUnit (modifiedNewtonMat2 ψ p z (modifiedNewtonY ψ t z)) ∧
    IsUnit (modifiedNewtonMat3 ψ p (modifiedNewtonX ψ p p z) (modifiedNewtonY ψ p z)) ∧
    IsUnit (modifiedNewtonMat3 ψ p (modifiedNewtonX ψ t p z) (modifiedNewtonY ψ t z)) ∧
    IsUnit (modifiedNewtonMat4 ψ p (modifiedNewtonW ψ p p p z)) ∧
    IsUnit (modifiedNewtonMat4 ψ p (modifiedNewtonW ψ t p p z)) ∧
    ModifiedNewtonSignRules ψ t p p p z := by
  intro ψ p t
  let u : ℝ := z 0
  have hu_gt : -1 / 16 < u := hz_gt
  have hu_neg : u < 0 := hz_neg
  have hψu_neg : ψ z 0 < 0 := by dsimp [ψ, u]; nlinarith only [hu_gt, hu_neg]
  have ht0 : t 0 = -1 := Real.sign_of_neg hψu_neg
  have hJ_z : Complementarity.jacobianMatrix ψ z 0 0 = 1 + 2 * u := by
    rw [jacobianMatrix_quad1d z]; rfl
  have hJz_pos : 0 < Complementarity.jacobianMatrix ψ z 0 0 := by
    rw [hJ_z]; linarith only [hu_gt]
  have hm1p_val : modifiedNewtonMat1 ψ p z 0 0 = 1 + 3 * u + u ^ 2 := by
    rw [modifiedNewtonMat1_def, Matrix.add_apply, hJ_z, Matrix.diagonal_apply_eq, one_mul]
    dsimp [ψ, u]; ring
  have hm1p_gt : 13 / 16 < modifiedNewtonMat1 ψ p z 0 0 := by
    rw [hm1p_val]; nlinarith only [hu_gt, sq_nonneg u]
  have hm1t_val : modifiedNewtonMat1 ψ t z 0 0 = 1 + u - u ^ 2 := by
    rw [modifiedNewtonMat1_def, Matrix.add_apply, hJ_z, Matrix.diagonal_apply_eq, ht0]
    dsimp [ψ, u]; ring
  have hm1t_gt : 13 / 16 < modifiedNewtonMat1 ψ t z 0 0 := by
    rw [hm1t_val]; nlinarith only [hu_gt, hu_neg]
  have hy_step : ∀ (q : Fin 1 → ℝ), -1 / 16 < modifiedNewtonY ψ q z 0 ∧
      u < modifiedNewtonY ψ q z 0 ∧ modifiedNewtonY ψ q z 0 < u / 4 →
      IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonX ψ q p z) i) ^ 2)) ∧
      IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonW ψ q p p z) i) ^ 2)) ∧
      IsUnit (modifiedNewtonMat2 ψ p z (modifiedNewtonY ψ q z)) ∧
      IsUnit (modifiedNewtonMat3 ψ p (modifiedNewtonX ψ q p z) (modifiedNewtonY ψ q z)) ∧
      IsUnit (modifiedNewtonMat4 ψ p (modifiedNewtonW ψ q p p z)) ∧
      0 < Complementarity.jacobianMatrix ψ (modifiedNewtonX ψ q p z) 0 0 ∧
      0 < Complementarity.jacobianMatrix ψ (modifiedNewtonW ψ q p p z) 0 0 := by
    intro q ⟨hy_gt, hu_lt_y, hy_lt_qtr⟩
    let y := modifiedNewtonY ψ q z
    let x := modifiedNewtonX ψ q p z
    let w := modifiedNewtonW ψ q p p z
    have hy_neg : y 0 < 0 := by linarith only [hy_lt_qtr, hu_neg]
    have hJy_val : Complementarity.jacobianMatrix ψ y 0 0 = 1 + 2 * y 0 := by
      rw [jacobianMatrix_quad1d y]; rfl
    have hm2_val : modifiedNewtonMat2 ψ p z y 0 0 =
        (1 + 2 * u) ^ 2 + (1 + 2 * y 0) ^ 2 + (u + u ^ 2) ^ 2 := by
      rw [modifiedNewtonMat2_def, Matrix.add_apply, Matrix.add_apply, fin_one_matrix_pow_two_apply,
        fin_one_matrix_pow_two_apply, hJ_z, hJy_val, Matrix.diagonal_apply_eq, one_mul]
    have hm2_gt : 3 / 2 < modifiedNewtonMat2 ψ p z y 0 0 := by
      rw [hm2_val]
      nlinarith only [show 7 / 8 < 1 + 2 * u by linarith only [hu_gt],
        show 7 / 8 < 1 + 2 * y 0 by linarith only [hy_gt], sq_nonneg (u + u ^ 2)]
    have hx_eq : x 0 =
        u * (1 + 2 * u + 3 * y 0 + 3 * u ^ 2 + 4 * (y 0) ^ 2 - y 0 * u + (u + u ^ 2) ^ 2) /
          modifiedNewtonMat2 ψ p z y 0 0 := by
      have hm2_nz : modifiedNewtonMat2 ψ p z y 0 0 ≠ 0 := by linarith only [hm2_gt]
      simp only [x, modifiedNewtonX_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply,
        Matrix.add_apply]
      change z 0 - 2⁻¹ * ((modifiedNewtonMat2 ψ p z y 0 0)⁻¹ *
        ((Complementarity.jacobianMatrix ψ z 0 0 + Complementarity.jacobianMatrix ψ y 0 0) *
          ψ z 0)) = _
      apply mul_right_cancel₀ hm2_nz
      rw [div_mul_cancel₀ _ hm2_nz]
      calc (z 0 - 2⁻¹ * ((modifiedNewtonMat2 ψ p z y 0 0)⁻¹ *
            ((Complementarity.jacobianMatrix ψ z 0 0 + Complementarity.jacobianMatrix ψ y 0 0) *
              ψ z 0))) * modifiedNewtonMat2 ψ p z y 0 0
          = z 0 * modifiedNewtonMat2 ψ p z y 0 0 - 2⁻¹ *
              ((Complementarity.jacobianMatrix ψ z 0 0 + Complementarity.jacobianMatrix ψ y 0 0) *
                ψ z 0) * ((modifiedNewtonMat2 ψ p z y 0 0)⁻¹ *
                  modifiedNewtonMat2 ψ p z y 0 0) := by ring
        _ = u * (1 + 2 * u + 3 * y 0 + 3 * u ^ 2 + 4 * (y 0) ^ 2 - y 0 * u + (u + u ^ 2) ^ 2) := by
            rw [inv_mul_cancel₀ hm2_nz, mul_one, hJ_z, hJy_val, hm2_val]; dsimp [ψ, u]; ring
    have hN2_pos : 1 / 2 <
        1 + 2 * u + 3 * y 0 + 3 * u ^ 2 + 4 * (y 0) ^ 2 - y 0 * u + (u + u ^ 2) ^ 2 := by
      nlinarith only [hu_gt, hy_gt, sq_nonneg u, sq_nonneg (y 0), sq_nonneg (u + u ^ 2)]
    have hN2_lt :
        1 + 2 * u + 3 * y 0 + 3 * u ^ 2 + 4 * (y 0) ^ 2 - y 0 * u + (u + u ^ 2) ^ 2 < 3 / 2 := by
      have hsq_u : u ^ 2 < 1 / 256 := by nlinarith only [hu_gt, hu_neg]
      have hsq_y : (y 0) ^ 2 < 1 / 256 := by nlinarith only [hy_gt, hy_neg]
      have hsq_uy : (u + u ^ 2) ^ 2 < 1 / 256 := by nlinarith only [hu_gt, hu_neg, hsq_u]
      nlinarith only [hu_neg, hy_neg, hsq_u, hsq_y, hsq_uy]
    have hx_neg : x 0 < 0 := by
      rw [hx_eq]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hu_neg (by linarith only [hN2_pos]))
        (by linarith only [hm2_gt])
    have hu_lt_x : u < x 0 := by
      rw [hx_eq, lt_div_iff₀ (by linarith only [hm2_gt])]
      nlinarith only [hu_neg, hN2_lt, hm2_gt]
    have hx_gt : -1 / 16 < x 0 := by linarith only [hu_gt, hu_lt_x]
    have hψx_ne : ψ x 0 ≠ 0 := by
      have hlt : ψ x 0 < 0 := by dsimp [ψ]; nlinarith only [hx_gt, hx_neg]
      exact hlt.ne
    have hJx_val : Complementarity.jacobianMatrix ψ x 0 0 = 1 + 2 * x 0 := by
      rw [jacobianMatrix_quad1d x]; rfl
    have hm3_val : modifiedNewtonMat3 ψ p x y 0 0 =
        (1 + 2 * x 0) ^ 2 + (1 + 2 * y 0) ^ 2 + (x 0 + (x 0) ^ 2) ^ 2 := by
      rw [modifiedNewtonMat3_def, Matrix.add_apply, Matrix.add_apply, fin_one_matrix_pow_two_apply,
        fin_one_matrix_pow_two_apply, hJx_val, hJy_val, Matrix.diagonal_apply_eq, one_mul]
    have hm3_gt : 3 / 2 < modifiedNewtonMat3 ψ p x y 0 0 := by
      rw [hm3_val]
      nlinarith only [show 7 / 8 < 1 + 2 * x 0 by linarith only [hx_gt],
        show 7 / 8 < 1 + 2 * y 0 by linarith only [hy_gt], sq_nonneg (x 0 + (x 0) ^ 2)]
    have hw_eq : w 0 = x 0 * (2 * y 0 + 2 * (x 0) ^ 2 + 4 * (y 0) ^ 2 - 2 * x 0 * y 0 +
        (x 0 + (x 0) ^ 2) ^ 2) / modifiedNewtonMat3 ψ p x y 0 0 := by
      have hm3_nz : modifiedNewtonMat3 ψ p x y 0 0 ≠ 0 := by linarith only [hm3_gt]
      simp only [w, modifiedNewtonW_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply,
        Matrix.add_apply]
      change x 0 - (modifiedNewtonMat3 ψ p x y 0 0)⁻¹ *
        ((Complementarity.jacobianMatrix ψ x 0 0 + Complementarity.jacobianMatrix ψ y 0 0) *
          ψ x 0) = _
      apply mul_right_cancel₀ hm3_nz
      rw [div_mul_cancel₀ _ hm3_nz]
      calc (x 0 - (modifiedNewtonMat3 ψ p x y 0 0)⁻¹ *
            ((Complementarity.jacobianMatrix ψ x 0 0 + Complementarity.jacobianMatrix ψ y 0 0) *
              ψ x 0)) * modifiedNewtonMat3 ψ p x y 0 0
          = x 0 * modifiedNewtonMat3 ψ p x y 0 0 -
              ((Complementarity.jacobianMatrix ψ x 0 0 + Complementarity.jacobianMatrix ψ y 0 0) *
                ψ x 0) * ((modifiedNewtonMat3 ψ p x y 0 0)⁻¹ *
                  modifiedNewtonMat3 ψ p x y 0 0) := by ring
        _ = x 0 * (2 * y 0 + 2 * (x 0) ^ 2 + 4 * (y 0) ^ 2 - 2 * x 0 * y 0 +
              (x 0 + (x 0) ^ 2) ^ 2) := by
            rw [inv_mul_cancel₀ hm3_nz, mul_one, hJx_val, hJy_val, hm3_val]; dsimp [ψ]; ring
    have hN3_neg : 2 * y 0 + 2 * (x 0) ^ 2 + 4 * (y 0) ^ 2 - 2 * x 0 * y 0 +
        (x 0 + (x 0) ^ 2) ^ 2 < 0 := by
      have hx2 : (x 0) ^ 2 < -u / 16 := by nlinarith only [hu_gt, hu_lt_x, hx_neg]
      have hy2 : (y 0) ^ 2 < -u / 16 := by nlinarith only [hu_gt, hu_lt_y, hy_neg]
      have hxx2 : (x 0 + (x 0) ^ 2) ^ 2 < (x 0) ^ 2 := by
        have h1x : (1 + x 0) ^ 2 < 1 := by nlinarith only [hx_gt, hx_neg]
        nlinarith only [sq_pos_of_neg hx_neg, h1x]
      nlinarith only [hy_lt_qtr, hu_neg, hx_neg, hy_neg, hx2, hy2, hxx2]
    have hw_pos : 0 < w 0 := by
      rw [hw_eq]
      exact div_pos (mul_pos_of_neg_of_neg hx_neg hN3_neg) (by linarith only [hm3_gt])
    have hJw_val : Complementarity.jacobianMatrix ψ w 0 0 = 1 + 2 * w 0 := by
      rw [jacobianMatrix_quad1d w]; rfl
    have hm4_val : modifiedNewtonMat4 ψ p w 0 0 = 1 + 2 * w 0 + (w 0 + (w 0) ^ 2) ^ 2 := by
      rw [modifiedNewtonMat4_def, Matrix.add_apply, hJw_val, Matrix.diagonal_apply_eq, one_mul]
    have hψw_ne : ψ w 0 ≠ 0 := by dsimp [ψ]; positivity
    refine ⟨(fin_one_matrix_isUnit_iff _).mpr ?_, (fin_one_matrix_isUnit_iff _).mpr ?_,
      (fin_one_matrix_isUnit_iff _).mpr (by linarith only [hm2_gt]),
      (fin_one_matrix_isUnit_iff _).mpr (by linarith only [hm3_gt]),
      (fin_one_matrix_isUnit_iff _).mpr (by rw [hm4_val]; positivity),
      by rw [hJx_val]; linarith only [hx_gt], by rw [hJw_val]; linarith only [hw_pos]⟩
    · rw [Matrix.diagonal_apply_eq]; dsimp [p]; exact mul_ne_zero one_ne_zero (pow_ne_zero 2 hψx_ne)
    · rw [Matrix.diagonal_apply_eq]; dsimp [p]; exact mul_ne_zero one_ne_zero (pow_ne_zero 2 hψw_ne)
  have hyp_bounds : -1 / 16 < modifiedNewtonY ψ p z 0 ∧
      u < modifiedNewtonY ψ p z 0 ∧ modifiedNewtonY ψ p z 0 < u / 4 := by
    have hm1p_nz : modifiedNewtonMat1 ψ p z 0 0 ≠ 0 := by linarith only [hm1p_gt]
    have hy_eq : modifiedNewtonY ψ p z 0 =
        u * (1 + 5 * u + 2 * u ^ 2) / (2 * (1 + 3 * u + u ^ 2)) := by
      simp only [modifiedNewtonY_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply]
      have hden_nz : 2 * (1 + 3 * u + u ^ 2) ≠ 0 := by linarith only [hm1p_val, hm1p_gt]
      apply mul_right_cancel₀ hden_nz
      rw [div_mul_cancel₀ _ hden_nz, ← hm1p_val]
      calc (z 0 - 2⁻¹ * ((modifiedNewtonMat1 ψ p z 0 0)⁻¹ * ψ z 0)) *
            (2 * modifiedNewtonMat1 ψ p z 0 0)
          = 2 * z 0 * modifiedNewtonMat1 ψ p z 0 0 -
              ψ z 0 * ((modifiedNewtonMat1 ψ p z 0 0)⁻¹ * modifiedNewtonMat1 ψ p z 0 0) := by ring
        _ = u * (1 + 5 * u + 2 * u ^ 2) := by
            rw [inv_mul_cancel₀ hm1p_nz, mul_one, hm1p_val]; dsimp [ψ, u]; ring
    have hden : 26 / 16 < 2 * (1 + 3 * u + u ^ 2) := by linarith only [hm1p_val, hm1p_gt]
    have hnum_lt : 1 + 5 * u + 2 * u ^ 2 < 1 := by nlinarith only [hu_gt, hu_neg]
    have hu_lt : u < modifiedNewtonY ψ p z 0 := by
      rw [hy_eq, lt_div_iff₀ (by linarith only [hden])]
      nlinarith only [hu_neg, hnum_lt, hden]
    refine ⟨by linarith only [hu_gt, hu_lt], hu_lt, ?_⟩
    rw [hy_eq, div_lt_iff₀ (by linarith only [hden])]; nlinarith only [hu_gt, hu_neg]
  have hyt_bounds : -1 / 16 < modifiedNewtonY ψ t z 0 ∧
      u < modifiedNewtonY ψ t z 0 ∧ modifiedNewtonY ψ t z 0 < u / 4 := by
    have hm1t_nz : modifiedNewtonMat1 ψ t z 0 0 ≠ 0 := by linarith only [hm1t_gt]
    have hy_eq : modifiedNewtonY ψ t z 0 =
        u * (1 + u - 2 * u ^ 2) / (2 * (1 + u - u ^ 2)) := by
      simp only [modifiedNewtonY_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply]
      have hden_nz : 2 * (1 + u - u ^ 2) ≠ 0 := by linarith only [hm1t_val, hm1t_gt]
      apply mul_right_cancel₀ hden_nz
      rw [div_mul_cancel₀ _ hden_nz, ← hm1t_val]
      calc (z 0 - 2⁻¹ * ((modifiedNewtonMat1 ψ t z 0 0)⁻¹ * ψ z 0)) *
            (2 * modifiedNewtonMat1 ψ t z 0 0)
          = 2 * z 0 * modifiedNewtonMat1 ψ t z 0 0 -
              ψ z 0 * ((modifiedNewtonMat1 ψ t z 0 0)⁻¹ * modifiedNewtonMat1 ψ t z 0 0) := by ring
        _ = u * (1 + u - 2 * u ^ 2) := by
            rw [inv_mul_cancel₀ hm1t_nz, mul_one, hm1t_val]; dsimp [ψ, u]; ring
    have hden : 26 / 16 < 2 * (1 + u - u ^ 2) := by linarith only [hm1t_val, hm1t_gt]
    have hnum_lt : 1 + u - 2 * u ^ 2 < 1 := by nlinarith only [hu_neg, sq_nonneg u]
    have hu_lt : u < modifiedNewtonY ψ t z 0 := by
      rw [hy_eq, lt_div_iff₀ (by linarith only [hden])]
      nlinarith only [hu_neg, hnum_lt, hden]
    refine ⟨by linarith only [hu_gt, hu_lt], hu_lt, ?_⟩
    rw [hy_eq, div_lt_iff₀ (by linarith only [hden])]; nlinarith only [hu_gt, hu_neg]
  obtain ⟨hp_x, hp_w, hp_m2, hp_m3, hp_m4, _, _⟩ := hy_step p hyp_bounds
  obtain ⟨ht_x, ht_w, ht_m2, ht_m3, ht_m4, hJxt_pos, hJwt_pos⟩ := hy_step t hyt_bounds
  refine ⟨(fin_one_matrix_isUnit_iff _).mpr (by
      rw [Matrix.diagonal_apply_eq]; dsimp [p]; exact mul_ne_zero one_ne_zero hψu_neg.ne),
    (fin_one_matrix_isUnit_iff _).mpr (by
      rw [Matrix.diagonal_apply_eq]; exact mul_ne_zero (by rw [ht0]; norm_num) hψu_neg.ne),
    (fin_one_matrix_isUnit_iff _).mpr (by
      rw [Matrix.diagonal_apply_eq]; dsimp [p]
      exact mul_ne_zero one_ne_zero (pow_ne_zero 2 hψu_neg.ne)),
    hp_x, hp_w, ht_x, ht_w,
    (fin_one_matrix_isUnit_iff _).mpr (by linarith only [hm1p_gt]),
    (fin_one_matrix_isUnit_iff _).mpr (by linarith only [hm1t_gt]),
    hp_m2, ht_m2, hp_m3, ht_m3, hp_m4, ht_m4, fun i ↦ ?_⟩
  rw [Subsingleton.elim i 0]
  have htψ_pos : 0 < t 0 * ψ z 0 := by rw [ht0]; linarith only [hψu_neg]
  exact ⟨by rw [Real.sign_of_pos htψ_pos, Real.sign_of_pos hJz_pos],
    by rw [Real.sign_one, Real.sign_of_pos hJz_pos],
    by rw [Real.sign_one, Real.sign_of_pos hJxt_pos],
    by rw [Real.sign_one, Real.sign_of_pos hJwt_pos]⟩

private lemma quad1d_ball_punctured_bounds {u : Fin 1 → ℝ}
    (huN : u ∈ Metric.ball (0 : Fin 1 → ℝ) (1 / 16)) (hu0 : u ≠ 0) :
    let ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ z 0 + (z 0) ^ 2
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let t : Fin 1 → ℝ := fun _ ↦ Real.sign (ψ u 0)
    FinOneStepUnits ψ p p u ∧
    (FinOneStepUnits ψ t p u ∧ ModifiedNewtonSignRules ψ t p p p u) := by
  intro ψ p t
  have hnorm : |u 0| < 1 / 16 := by
    have h1 : ‖u‖ < 1 / 16 := by simpa [Metric.mem_ball, dist_eq_norm] using huN
    exact (Real.norm_eq_abs (u 0) ▸ norm_le_pi_norm u 0).trans_lt h1
  obtain ⟨hu_gt, hu_lt⟩ := abs_lt.mp hnorm
  have hu0_ne : u 0 ≠ 0 := fun h0 ↦ hu0 (by ext i; rw [Subsingleton.elim i 0]; exact h0)
  rcases lt_or_gt_of_ne hu0_ne with hu_neg | hu_pos
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
      quad1d_neg_ball_bounds u (by linarith only [hu_gt]) hu_neg
    exact ⟨⟨h1, h3, h4, h5, h8, h10, h12, h14⟩, ⟨⟨h2, h3, h6, h7, h9, h11, h13, h15⟩, h16⟩⟩
  · have hψ_pos : 0 < ψ u 0 := by dsimp [ψ]; positivity
    have htp : t = p := by ext i; rw [Subsingleton.elim i 0]; exact Real.sign_of_pos hψ_pos
    obtain ⟨hunits, hsign, _⟩ := quad1d_step_bounds u hu_pos
    refine ⟨hunits, ?_⟩
    rw [htp]
    exact ⟨hunits, hsign⟩

/-- **Two-sided punctured-neighborhood non-vacuity witness for Theorem 3.2**: on the open ball
`N = Metric.ball 0 (1 / 16)` around the nonsingular root `z* = 0` of `ψ(z) = z + z^2` (`C³` on `N`),
with `p = (1)` and `t(u) = (Real.sign (ψ u 0))` (`‖t(u)‖ ≤ 1`), all four diagonal perturbation
matrices, all four combined step matrices, and `ModifiedNewtonSignRules` hold at every point
`u ∈ N \ {0}` on both sides of `0`. -/
theorem exists_punctured_nhd_modifiedNewton_hypotheses :
    ∃ (ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ)) (N : Set (Fin 1 → ℝ))
      (zStar p : Fin 1 → ℝ) (t : (Fin 1 → ℝ) → Fin 1 → ℝ),
      IsOpen N ∧ Convex ℝ N ∧ zStar ∈ N ∧ ContDiffOn ℝ 3 ψ N ∧ ψ zStar = 0 ∧
      IsUnit (Complementarity.jacobianMatrix ψ zStar) ∧
      (∀ u, ‖t u‖ ≤ 1) ∧
      ∀ u ∈ N, u ≠ zStar →
        IsUnit (Matrix.diagonal (fun i ↦ t u i * ψ u i)) ∧
        IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ u i) ^ 2)) ∧
        IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonX ψ (t u) p u) i) ^ 2)) ∧
        IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonW ψ (t u) p p u) i) ^ 2)) ∧
        IsUnit (modifiedNewtonMat1 ψ (t u) u) ∧
        IsUnit (modifiedNewtonMat2 ψ p u (modifiedNewtonY ψ (t u) u)) ∧
        IsUnit (modifiedNewtonMat3 ψ p (modifiedNewtonX ψ (t u) p u) (modifiedNewtonY ψ (t u) u)) ∧
        IsUnit (modifiedNewtonMat4 ψ p (modifiedNewtonW ψ (t u) p p u)) ∧
        ModifiedNewtonSignRules ψ (t u) p p p u := by
  let ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ z 0 + (z 0) ^ 2
  let N : Set (Fin 1 → ℝ) := Metric.ball 0 (1 / 16)
  let zStar : Fin 1 → ℝ := 0
  let p : Fin 1 → ℝ := fun _ ↦ 1
  let t : (Fin 1 → ℝ) → Fin 1 → ℝ := fun u _ ↦ Real.sign (ψ u 0)
  refine ⟨ψ, N, zStar, p, t, Metric.isOpen_ball, convex_ball 0 (1 / 16),
    Metric.mem_ball_self (by norm_num),
    (by fun_prop : ContDiff ℝ 3 ψ).contDiffOn, by ext i; simp [ψ, zStar],
    by rw [jacobianMatrix_quad1d zStar, fin_one_matrix_isUnit_iff]; simp [zStar],
    fun u ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      rw [Subsingleton.elim i 0, Real.norm_eq_abs]
      rcases Real.sign_apply_eq (ψ u 0) with h | h | h <;> simp [t, h],
    fun u huN hu0 ↦ by
      obtain ⟨hunits, hsign⟩ := (quad1d_ball_punctured_bounds huN hu0).2
      exact ⟨hunits.1, hunits.2.1, hunits.2.2.1, hunits.2.2.2.1, hunits.2.2.2.2.1,
        hunits.2.2.2.2.2.1, hunits.2.2.2.2.2.2.1, hunits.2.2.2.2.2.2.2, hsign⟩⟩

private lemma quad1d_pos_le_seq_bounds {z₀ : Fin 1 → ℝ}
    (hz₀_pos : 0 < z₀ 0) (hz₀_le : z₀ 0 ≤ 1 / 10) :
    let ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ z 0 + (z 0) ^ 2
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let t : ℕ → Fin 1 → ℝ := fun _ ↦ p; let lam : ℕ → Fin 1 → ℝ := fun _ ↦ p
    let mu : ℕ → Fin 1 → ℝ := fun _ ↦ p; let eta : ℕ → Fin 1 → ℝ := fun _ ↦ p
    let z := modifiedNewtonSeq ψ t lam mu eta z₀
    (∀ k, 0 < z k 0 ∧ z k 0 ≤ 1 / 10 ∧
      (1 / 32 : ℝ) * (z k 0) ^ 4 ≤ z (k + 1) 0 ∧ z (k + 1) 0 ≤ (1 / 4 : ℝ) * (z k 0) ^ 4) ∧
    Filter.Tendsto z Filter.atTop (𝓝 0) ∧
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K, ‖z (k + 1) - 0‖ ≤ C * ‖z k - 0‖ ^ 7 := by
  intro ψ p t lam mu eta z
  have hseq_pos_le : ∀ k, 0 < z k 0 ∧ z k 0 ≤ 1 / 10 := fun k ↦ by
    induction k with
    | zero => exact ⟨hz₀_pos, hz₀_le⟩
    | succ k ih =>
      obtain ⟨hlo, hhi⟩ := (quad1d_step_bounds (z k) ih.1).2.2 ih.2
      have hlo' : (1 / 32 : ℝ) * (z k 0) ^ 4 ≤ z (k + 1) 0 := by
        simpa only [z, modifiedNewtonSeq_succ, ψ, p, t, lam, mu, eta] using hlo
      have hhi' : z (k + 1) 0 ≤ (1 / 4 : ℝ) * (z k 0) ^ 4 := by
        simpa only [z, modifiedNewtonSeq_succ, ψ, p, t, lam, mu, eta] using hhi
      exact ⟨lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos ih.1 4)) hlo',
        hhi'.trans (by nlinarith only [pow_le_pow_left₀ ih.1.le ih.2 4])⟩
  have hseq_quartic : ∀ k, 0 < z k 0 ∧ z k 0 ≤ 1 / 10 ∧
      (1 / 32 : ℝ) * (z k 0) ^ 4 ≤ z (k + 1) 0 ∧ z (k + 1) 0 ≤ (1 / 4 : ℝ) * (z k 0) ^ 4 :=
    fun k ↦ let ⟨hk_pos, hk_le⟩ := hseq_pos_le k
      let ⟨hlo, hhi⟩ := (quad1d_step_bounds (z k) hk_pos).2.2 hk_le
      ⟨hk_pos, hk_le, by simpa only [z, modifiedNewtonSeq_succ, ψ, p, t, lam, mu, eta] using hlo,
        by simpa only [z, modifiedNewtonSeq_succ, ψ, p, t, lam, mu, eta] using hhi⟩
  obtain ⟨hlim_zero, hlim⟩ := fin_one_tendsto_zero (r := 1 / 4000) (by norm_num) (by norm_num)
    (fun k ↦ (hseq_pos_le k).1) (fun k ↦ by
      obtain ⟨hk_pos, hk_le, _, hhi⟩ := hseq_quartic k
      have h3 : (z k 0) ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hk_pos.le hk_le 3
      exact hhi.trans (by nlinarith only [hk_pos, h3]))
  refine ⟨hseq_quartic, hlim, ?_⟩
  rintro ⟨C, _, K, hK⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (((by simpa using (hlim_zero.pow 3).const_mul C :
    Filter.Tendsto (fun k ↦ C * (z k 0) ^ 3) Filter.atTop (𝓝 0)))
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)))
  let k := max K N; have hk_bound := hK k (le_max_left K N)
  rw [sub_zero, sub_zero, fin_one_norm_of_pos (hseq_pos_le (k + 1)).1,
    fin_one_norm_of_pos (hseq_pos_le k).1] at hk_bound
  obtain ⟨hk_pos, _, hlo, _⟩ := hseq_quartic k
  have hk4_pos : 0 < (z k 0) ^ 4 := pow_pos hk_pos 4
  have hle : (1 / 32 : ℝ) * (z k 0) ^ 4 ≤ C * (z k 0) ^ 7 := hlo.trans hk_bound
  have hdiv : (1 / 32 : ℝ) ≤ C * (z k 0) ^ 3 := by
    nlinarith only [hk4_pos, hle, show C * (z k 0) ^ 7 = (C * (z k 0) ^ 3) * (z k 0) ^ 4 by ring]
  linarith only [hdiv, show C * (z k 0) ^ 3 < 1 / 32 from hN k (le_max_right K N)]

/-- **Theorem 3.2 quartic-not-seventh-order counterexample**: on `ψ(z) = z + z^2` at `z* = 0` with
all parameters equal to `1` and `z₀ = 1 / 10`, `ψ` is smooth (`ContDiff ℝ ⊤`), `ψ'(0)` is
invertible, all four diagonal and combined step matrices are invertible on `(0, 1 / 2)` where
`ModifiedNewtonSignRules` also holds, yet `(1 / 32) (z_k)^4 ≤ z_{k+1} ≤ (1 / 4) (z_k)^4`, so the
sequence converges to `0` at order `4` and not order `7`. -/
theorem not_seventhOrder_modifiedNewton_quadratic_1d :
    let ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ z 0 + (z 0) ^ 2
    let zStar : Fin 1 → ℝ := 0; let p : Fin 1 → ℝ := fun _ ↦ 1
    let t : ℕ → Fin 1 → ℝ := fun _ ↦ p; let lam : ℕ → Fin 1 → ℝ := fun _ ↦ p
    let mu : ℕ → Fin 1 → ℝ := fun _ ↦ p; let eta : ℕ → Fin 1 → ℝ := fun _ ↦ p
    let z₀ : Fin 1 → ℝ := fun _ ↦ (1 / 10 : ℝ); let z := modifiedNewtonSeq ψ t lam mu eta z₀
    ContDiff ℝ ⊤ ψ ∧ ψ zStar = 0 ∧ IsUnit (Complementarity.jacobianMatrix ψ zStar) ∧
    (∀ u : Fin 1 → ℝ, 0 < u 0 → u 0 < 1 / 2 →
      IsUnit (Matrix.diagonal (fun i ↦ p i * ψ u i)) ∧
      IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ u i) ^ 2)) ∧
      IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonX ψ p p u) i) ^ 2)) ∧
      IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonW ψ p p p u) i) ^ 2)) ∧
      IsUnit (modifiedNewtonMat1 ψ p u) ∧
      IsUnit (modifiedNewtonMat2 ψ p u (modifiedNewtonY ψ p u)) ∧
      IsUnit (modifiedNewtonMat3 ψ p (modifiedNewtonX ψ p p u) (modifiedNewtonY ψ p u)) ∧
      IsUnit (modifiedNewtonMat4 ψ p (modifiedNewtonW ψ p p p u)) ∧
      ModifiedNewtonSignRules ψ p p p p u) ∧
    (∀ k, 0 < z k 0 ∧ z k 0 ≤ 1 / 10 ∧
      (1 / 32 : ℝ) * (z k 0) ^ 4 ≤ z (k + 1) 0 ∧ z (k + 1) 0 ≤ (1 / 4 : ℝ) * (z k 0) ^ 4) ∧
    Filter.Tendsto z Filter.atTop (𝓝 zStar) ∧
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ k ≥ K, ‖z (k + 1) - zStar‖ ≤ C * ‖z k - zStar‖ ^ 7 := by
  intro ψ zStar p t lam mu eta z₀ z
  obtain ⟨hseq_quartic, hlim, hnot7⟩ :=
    quad1d_pos_le_seq_bounds (z₀ := z₀) (by simp [z₀]) (by simp [z₀])
  refine ⟨by fun_prop, by ext i; simp [ψ, zStar],
    by rw [jacobianMatrix_quad1d zStar, fin_one_matrix_isUnit_iff]; simp [zStar],
    fun u hu0 _ ↦
      let ⟨hunits, hsign, _⟩ := quad1d_step_bounds u hu0
      ⟨hunits.1, hunits.2.1, hunits.2.2.1, hunits.2.2.2.1, hunits.2.2.2.2.1, hunits.2.2.2.2.2.1,
        hunits.2.2.2.2.2.2.1, hunits.2.2.2.2.2.2.2, hsign⟩, hseq_quartic, hlim, hnot7⟩

/-- **Direct pure-negation disproof of seventh-order convergence in Theorem 3.2**: on
`ψ(z) = z + z^2` at `z* = 0` (`N = Metric.ball 0 (1 / 16)`) with all parameter vectors equal to
`(1)` (`B = 1`), `ψ` is `C³` on `N`, `ψ'(0)` is invertible, all four diagonal perturbation
matrices and all four combined step matrices are invertible on `N \ {0}`, and for every `δ > 0`
the starting point `z₀ = (min (δ / 2) (1 / 10)) ∈ Metric.ball 0 δ` satisfies
`ModifiedNewtonSignRules` at every iterate while violating
`‖z_{k+1} - z*‖ ≤ C ‖z_k - z*‖^7` for all `C > 0`. -/
theorem not_seventhOrder_theorem3_2 :
    ¬ ∀ (n : ℕ) [NeZero n] (ψ : (Fin n → ℝ) → (Fin n → ℝ)) (D N : Set (Fin n → ℝ))
        (zStar : Fin n → ℝ) (t lam mu eta : ℕ → Fin n → ℝ) (B : ℝ),
      IsOpen D → Convex ℝ D → zStar ∈ D →
      IsOpen N → Convex ℝ N → zStar ∈ N → ContDiffOn ℝ 3 ψ N → ψ zStar = 0 →
      IsUnit (Complementarity.jacobianMatrix ψ zStar) →
      (∀ k, ‖t k‖ ≤ B ∧ ‖lam k‖ ≤ B ∧ ‖mu k‖ ≤ B ∧ ‖eta k‖ ≤ B) →
      (∀ k, ∀ u ∈ N, u ≠ zStar →
        IsUnit (Matrix.diagonal (fun i ↦ t k i * ψ u i)) ∧
        IsUnit (Matrix.diagonal (fun i ↦ lam k i * (ψ u i) ^ 2)) ∧
        IsUnit (Matrix.diagonal (fun i ↦ mu k i * (ψ (modifiedNewtonX ψ (t k) (lam k) u) i) ^ 2)) ∧
        IsUnit (Matrix.diagonal
          (fun i ↦ eta k i * (ψ (modifiedNewtonW ψ (t k) (lam k) (mu k) u) i) ^ 2)) ∧
        IsUnit (modifiedNewtonMat1 ψ (t k) u) ∧
        IsUnit (modifiedNewtonMat2 ψ (lam k) u (modifiedNewtonY ψ (t k) u)) ∧
        IsUnit (modifiedNewtonMat3 ψ (mu k)
          (modifiedNewtonX ψ (t k) (lam k) u) (modifiedNewtonY ψ (t k) u)) ∧
        IsUnit (modifiedNewtonMat4 ψ (eta k) (modifiedNewtonW ψ (t k) (lam k) (mu k) u))) →
      ∃ δ > 0, ∃ C > 0, ∀ z₀ ∈ Metric.ball zStar δ,
        (∀ k, ModifiedNewtonSignRules ψ (t k) (lam k) (mu k) (eta k)
          (modifiedNewtonSeq ψ t lam mu eta z₀ k)) →
        ∃ K : ℕ, ∀ k ≥ K,
          ‖modifiedNewtonSeq ψ t lam mu eta z₀ (k + 1) - zStar‖ ≤
            C * ‖modifiedNewtonSeq ψ t lam mu eta z₀ k - zStar‖ ^ 7 := by
  intro hthm
  let ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ z 0 + (z 0) ^ 2
  let N : Set (Fin 1 → ℝ) := Metric.ball 0 (1 / 16)
  let zStar : Fin 1 → ℝ := 0
  let p : Fin 1 → ℝ := fun _ ↦ 1
  let t : ℕ → Fin 1 → ℝ := fun _ ↦ p
  have hp1 : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [p]
  obtain ⟨δ, hδ_pos, C, hC_pos, hconv⟩ := hthm 1 ψ N N zStar t t t t 1
    Metric.isOpen_ball (convex_ball 0 (1 / 16)) (Metric.mem_ball_self (by norm_num))
    Metric.isOpen_ball (convex_ball 0 (1 / 16)) (Metric.mem_ball_self (by norm_num))
    (by fun_prop : ContDiff ℝ 3 ψ).contDiffOn (by ext i; simp [ψ, zStar])
    (by rw [jacobianMatrix_quad1d zStar, fin_one_matrix_isUnit_iff]; simp [zStar])
    (fun _ ↦ ⟨hp1, hp1, hp1, hp1⟩)
    (fun _ u huN hu0 ↦ by
      have hunits := (quad1d_ball_punctured_bounds huN hu0).1
      exact ⟨hunits.1, hunits.2.1, hunits.2.2.1, hunits.2.2.2.1, hunits.2.2.2.2.1,
        hunits.2.2.2.2.2.1, hunits.2.2.2.2.2.2.1, hunits.2.2.2.2.2.2.2⟩)
  let z₀ : Fin 1 → ℝ := fun _ ↦ min (δ / 2) (1 / 10)
  have hz₀_pos : 0 < z₀ 0 := lt_min (half_pos hδ_pos) (by norm_num)
  have hz₀_le : z₀ 0 ≤ 1 / 10 := min_le_right _ _
  have hz₀_ball : z₀ ∈ Metric.ball zStar δ := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero, fin_one_norm_of_pos hz₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  obtain ⟨hseq, _, hnot7⟩ := quad1d_pos_le_seq_bounds (z₀ := z₀) hz₀_pos hz₀_le
  have hsign_seq : ∀ k, ModifiedNewtonSignRules ψ (t k) (t k) (t k) (t k)
      (modifiedNewtonSeq ψ t t t t z₀ k) :=
    fun k ↦ (quad1d_step_bounds _ (hseq k).1).2.1
  obtain ⟨K, hK⟩ := hconv z₀ hz₀_ball hsign_seq
  exact hnot7 ⟨C, hC_pos, K, hK⟩

private lemma jacobianMatrix_sing1d (z : Fin 1 → ℝ) :
    Complementarity.jacobianMatrix (fun u : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ (u 0) ^ 2) z =
      Matrix.of fun _ _ ↦ 2 * z 0 := by
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
  have h0 : HasFDerivAt (fun u : Fin 1 → ℝ ↦ u 0) proj0 z := proj0.hasFDerivAt
  have hpi : HasFDerivAt (fun u : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ (u 0) ^ 2)
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (2 * z 0) • proj0) z :=
    hasFDerivAt_pi.mpr fun _ ↦ by simpa [mul_comm] using h0.pow 2
  rw [Complementarity.jacobianMatrix_of_hasFDerivAt hpi]; ext i j
  rw [Subsingleton.elim j 0]; simp [proj0]

private lemma sing1d_step_bounds (z : Fin 1 → ℝ) (hz_pos : 0 < z 0) :
    let ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun u _ ↦ (u 0) ^ 2
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let z₁ := modifiedNewtonStep ψ p p p p z
    FinOneStepUnits ψ p p z ∧ ModifiedNewtonSignRules ψ p p p p z ∧
    (1 / 8 : ℝ) * z 0 ≤ z₁ 0 ∧ (z 0 ≤ 1 / 10 → z₁ 0 ≤ (3 / 4 : ℝ) * z 0) := by
  intro ψ p z₁; let u : ℝ := z 0; have hu_pos : 0 < u := hz_pos
  let y := modifiedNewtonY ψ p z; let x := modifiedNewtonX ψ p p z
  let w := modifiedNewtonW ψ p p p z
  have hJ_z : Complementarity.jacobianMatrix ψ z 0 0 = 2 * u := by
    rw [jacobianMatrix_sing1d z]; rfl
  have hm1_val : modifiedNewtonMat1 ψ p z 0 0 = 2 * u + u ^ 2 := by
    rw [modifiedNewtonMat1_def, Matrix.add_apply, hJ_z, Matrix.diagonal_apply_eq, one_mul]
  have hy_eq : y 0 = u * (3 + 2 * u) / (4 + 2 * u) := by
    simp only [y, modifiedNewtonY_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply, hm1_val]
    dsimp [ψ, u]; field_simp [hu_pos.ne', show (4 : ℝ) + 2 * u ≠ 0 by positivity,
      show 2 * u + u ^ 2 ≠ 0 by positivity]; ring
  have hy_ge : (3 / 4 : ℝ) * u ≤ y 0 := by
    rw [hy_eq, le_div_iff₀ (by positivity)]; nlinarith only [hu_pos]
  have hy_pos : 0 < y 0 := by linarith only [hu_pos, hy_ge]
  have hJy_val : Complementarity.jacobianMatrix ψ y 0 0 = 2 * y 0 := by
    rw [jacobianMatrix_sing1d y]; rfl
  have hm2_val : modifiedNewtonMat2 ψ p z y 0 0 = 4 * u ^ 2 + 4 * (y 0) ^ 2 + u ^ 4 := by
    rw [modifiedNewtonMat2_def, Matrix.add_apply, Matrix.add_apply, fin_one_matrix_pow_two_apply,
      fin_one_matrix_pow_two_apply, hJ_z, hJy_val, Matrix.diagonal_apply_eq, one_mul]
    dsimp [ψ, u]; ring
  have hm2_pos : 0 < modifiedNewtonMat2 ψ p z y 0 0 := by rw [hm2_val]; positivity
  have hx_eq : x 0 = u * (1 - u * (u + y 0) / modifiedNewtonMat2 ψ p z y 0 0) := by
    simp only [x, modifiedNewtonX_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply,
      Matrix.add_apply]
    change z 0 - 2⁻¹ * ((modifiedNewtonMat2 ψ p z y 0 0)⁻¹ *
      ((Complementarity.jacobianMatrix ψ z 0 0 + Complementarity.jacobianMatrix ψ y 0 0) *
        ψ z 0)) = _
    rw [hJ_z, hJy_val]; dsimp [ψ, u]; field_simp [hm2_pos.ne']
  have hx_ge : (18 / 25 : ℝ) * u ≤ x 0 := by
    have hratio : u * (u + y 0) / modifiedNewtonMat2 ψ p z y 0 0 ≤ 7 / 25 := by
      rw [div_le_iff₀ hm2_pos]
      nlinarith only [show 4 * (u ^ 2 + (y 0) ^ 2) ≤ modifiedNewtonMat2 ψ p z y 0 0 by
        rw [hm2_val]; linarith only [sq_nonneg (u ^ 2)],
        mul_nonneg (by linarith only [hy_ge] : 0 ≤ 4 * y 0 - 3 * u)
          (by linarith only [hy_ge, hu_pos] : 0 ≤ 7 * y 0 - u)]
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hratio] : 1 - (7 / 25 : ℝ) ≤
      1 - u * (u + y 0) / modifiedNewtonMat2 ψ p z y 0 0) hu_pos.le
    rw [← hx_eq] at hmul; linarith only [hmul]
  have hx_pos : 0 < x 0 := lt_of_lt_of_le (by positivity) hx_ge
  have hx_lt_u : x 0 < u := by
    have hpos : 0 < u * (u + y 0) / modifiedNewtonMat2 ψ p z y 0 0 := by positivity
    rw [hx_eq]; nlinarith only [hu_pos, hpos]
  have hJx_val : Complementarity.jacobianMatrix ψ x 0 0 = 2 * x 0 := by
    rw [jacobianMatrix_sing1d x]; rfl
  have hm3_val : modifiedNewtonMat3 ψ p x y 0 0 = 4 * (x 0) ^ 2 + 4 * (y 0) ^ 2 + (x 0) ^ 4 := by
    rw [modifiedNewtonMat3_def, Matrix.add_apply, Matrix.add_apply, fin_one_matrix_pow_two_apply,
      fin_one_matrix_pow_two_apply, hJx_val, hJy_val, Matrix.diagonal_apply_eq, one_mul]
    dsimp [ψ]; ring
  have hm3_pos : 0 < modifiedNewtonMat3 ψ p x y 0 0 := by rw [hm3_val]; positivity
  have hw_eq : w 0 = x 0 * (1 - 2 * x 0 * (x 0 + y 0) / modifiedNewtonMat3 ψ p x y 0 0) := by
    simp only [w, modifiedNewtonW_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply,
      Matrix.add_apply]
    change x 0 - (modifiedNewtonMat3 ψ p x y 0 0)⁻¹ *
      ((Complementarity.jacobianMatrix ψ x 0 0 + Complementarity.jacobianMatrix ψ y 0 0) *
        ψ x 0) = _
    rw [hJx_val, hJy_val]; dsimp [ψ]; field_simp [hm3_pos.ne']
  have hw_ge : (3 / 8 : ℝ) * x 0 ≤ w 0 := by
    have hratio : 2 * x 0 * (x 0 + y 0) / modifiedNewtonMat3 ψ p x y 0 0 ≤ 5 / 8 := by
      rw [div_le_iff₀ hm3_pos]
      nlinarith only [show 4 * ((x 0) ^ 2 + (y 0) ^ 2) ≤ modifiedNewtonMat3 ψ p x y 0 0 by
        rw [hm3_val]; linarith only [sq_nonneg ((x 0) ^ 2)],
        sq_nonneg (x 0 - 2 * y 0), sq_nonneg (y 0)]
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hratio] : 1 - (5 / 8 : ℝ) ≤
      1 - 2 * x 0 * (x 0 + y 0) / modifiedNewtonMat3 ψ p x y 0 0) hx_pos.le
    rw [← hw_eq] at hmul; linarith only [hmul]
  have hw_pos : 0 < w 0 := lt_of_lt_of_le (by positivity) hw_ge
  have hw_lt_u : w 0 < u := lt_trans (by
    have hpos : 0 < 2 * x 0 * (x 0 + y 0) / modifiedNewtonMat3 ψ p x y 0 0 := by positivity
    rw [hw_eq]; nlinarith only [hx_pos, hpos]) hx_lt_u
  have hJw_val : Complementarity.jacobianMatrix ψ w 0 0 = 2 * w 0 := by
    rw [jacobianMatrix_sing1d w]; rfl
  have hm4_val : modifiedNewtonMat4 ψ p w 0 0 = 2 * w 0 + (w 0) ^ 4 := by
    rw [modifiedNewtonMat4_def, Matrix.add_apply, hJw_val, Matrix.diagonal_apply_eq, one_mul]
    dsimp [ψ]; ring
  have hm4_pos : 0 < modifiedNewtonMat4 ψ p w 0 0 := by rw [hm4_val]; positivity
  have hz1_eq : z₁ 0 = w 0 * (1 + (w 0) ^ 3) / (2 + (w 0) ^ 3) := by
    simp only [z₁, modifiedNewtonStep_apply, fin_one_mulVec_apply, fin_one_matrix_inv_apply]
    change w 0 - (modifiedNewtonMat4 ψ p w 0 0)⁻¹ * ψ w 0 = _
    rw [hm4_val]; dsimp [ψ]; field_simp [hw_pos.ne',
      show (2 : ℝ) * w 0 + (w 0) ^ 4 ≠ 0 by positivity,
      show (2 : ℝ) + (w 0) ^ 3 ≠ 0 by positivity]; ring
  have hz1_ge_half_w : (1 / 2 : ℝ) * w 0 ≤ z₁ 0 := by
    rw [hz1_eq, le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg hw_pos.le (pow_nonneg hw_pos.le 3)]
  obtain ⟨hunits, hsign⟩ := fin_one_all_isUnit_and_signRules
    (by dsimp [ψ, u]; positivity) (by dsimp [ψ]; positivity) (by dsimp [ψ]; positivity)
    (by rw [hm1_val]; positivity) hm2_pos hm3_pos hm4_pos
    (by rw [hJ_z]; positivity) (by rw [hJx_val]; positivity) (by rw [hJw_val]; positivity)
  refine ⟨hunits, hsign, by linarith only [hx_ge, hw_ge, hz1_ge_half_w,
    hu_pos], fun hu_tenth ↦ ?_⟩
  have hz1_le : z₁ 0 ≤ (3 / 4 : ℝ) * w 0 := by
    rw [hz1_eq, div_le_iff₀ (by positivity)]
    nlinarith only [hw_pos, pow_le_pow_left₀ hw_pos.le (hw_lt_u.le.trans hu_tenth) 3]
  linarith only [hz1_le, hw_lt_u]

/-- **Section 5 singular-root counterexample**: on `ψ(z) = z^2` at `z* = 0` with all parameters
equal to `1` and `z₀ = 1 / 10`, `ψ` is smooth (`ContDiff ℝ ⊤`), `ψ'(0)` is singular, all four
diagonal and combined step matrices are invertible on `(0, 1)` where `ModifiedNewtonSignRules`
holds, yet `(1 / 8) z_k ≤ z_{k+1}`, so the sequence does not converge Q-superlinearly to `0`. -/
theorem not_superlinear_modifiedNewton_singular_root_1d :
    let ψ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z _ ↦ (z 0) ^ 2
    let zStar : Fin 1 → ℝ := 0; let p : Fin 1 → ℝ := fun _ ↦ 1
    let t : ℕ → Fin 1 → ℝ := fun _ ↦ p; let lam : ℕ → Fin 1 → ℝ := fun _ ↦ p
    let mu : ℕ → Fin 1 → ℝ := fun _ ↦ p; let eta : ℕ → Fin 1 → ℝ := fun _ ↦ p
    let z₀ : Fin 1 → ℝ := fun _ ↦ (1 / 10 : ℝ); let z := modifiedNewtonSeq ψ t lam mu eta z₀
    ContDiff ℝ ⊤ ψ ∧ ψ zStar = 0 ∧ ¬ IsUnit (Complementarity.jacobianMatrix ψ zStar) ∧
    (∀ u : Fin 1 → ℝ, 0 < u 0 → u 0 < 1 →
      IsUnit (Matrix.diagonal (fun i ↦ p i * ψ u i)) ∧
      IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ u i) ^ 2)) ∧
      IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonX ψ p p u) i) ^ 2)) ∧
      IsUnit (Matrix.diagonal (fun i ↦ p i * (ψ (modifiedNewtonW ψ p p p u) i) ^ 2)) ∧
      IsUnit (modifiedNewtonMat1 ψ p u) ∧
      IsUnit (modifiedNewtonMat2 ψ p u (modifiedNewtonY ψ p u)) ∧
      IsUnit (modifiedNewtonMat3 ψ p (modifiedNewtonX ψ p p u) (modifiedNewtonY ψ p u)) ∧
      IsUnit (modifiedNewtonMat4 ψ p (modifiedNewtonW ψ p p p u)) ∧
      ModifiedNewtonSignRules ψ p p p p u) ∧
    (∀ k, 0 < z k 0 ∧ z k 0 ≤ 1 / 10 ∧ (1 / 8 : ℝ) * z k 0 ≤ z (k + 1) 0) ∧
    Filter.Tendsto z Filter.atTop (𝓝 zStar) ∧ ¬ ConvergesQSuperlinearlyTo z 0 := by
  intro ψ zStar p t lam mu eta z₀ z
  have hseq_pos_le : ∀ k, 0 < z k 0 ∧ z k 0 ≤ 1 / 10 := fun k ↦ by
    induction k with
    | zero => simp only [z, modifiedNewtonSeq_zero, z₀]; norm_num
    | succ k ih =>
      obtain ⟨_, _, hge, hle⟩ := sing1d_step_bounds (z k) ih.1
      have hge' : (1 / 8 : ℝ) * z k 0 ≤ z (k + 1) 0 := by
        simpa only [z, modifiedNewtonSeq_succ, ψ, p, t, lam, mu, eta] using hge
      have hle' : z (k + 1) 0 ≤ (3 / 4 : ℝ) * z k 0 := by
        simpa only [z, modifiedNewtonSeq_succ, ψ, p, t, lam, mu, eta] using hle ih.2
      exact ⟨lt_of_lt_of_le (mul_pos (by norm_num) ih.1) hge', hle'.trans (by linarith only [ih.2])⟩
  have hseq_lower : ∀ k, 0 < z k 0 ∧ z k 0 ≤ 1 / 10 ∧ (1 / 8 : ℝ) * z k 0 ≤ z (k + 1) 0 :=
    fun k ↦ let ⟨hk_pos, hk_le⟩ := hseq_pos_le k
      ⟨hk_pos, hk_le, by simpa only [z, modifiedNewtonSeq_succ, ψ, p, t, lam, mu, eta] using
        (sing1d_step_bounds (z k) hk_pos).2.2.1⟩
  obtain ⟨_, hlim⟩ := fin_one_tendsto_zero (r := 3 / 4) (by norm_num) (by norm_num)
    (fun k ↦ (hseq_pos_le k).1) (fun k ↦ let ⟨hk_pos, hk_le⟩ := hseq_pos_le k
      by simpa only [z, modifiedNewtonSeq_succ, ψ, p, t, lam, mu, eta] using
        (sing1d_step_bounds (z k) hk_pos).2.2.2 hk_le)
  refine ⟨by fun_prop, by ext i; simp [ψ, zStar],
    by rw [jacobianMatrix_sing1d zStar, fin_one_matrix_isUnit_iff]; simp [zStar],
    fun u hu0 _ ↦
      let ⟨hunits, hsign, _⟩ := sing1d_step_bounds u hu0
      ⟨hunits.1, hunits.2.1, hunits.2.2.1, hunits.2.2.2.1, hunits.2.2.2.2.1, hunits.2.2.2.2.2.1,
        hunits.2.2.2.2.2.2.1, hunits.2.2.2.2.2.2.2, hsign⟩, hseq_lower, hlim, fun hsup ↦ ?_⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hsup (1 / 16 : ℝ) (by norm_num))
  have hstep := hK K le_rfl; rw [dist_eq_norm, dist_eq_norm, sub_zero, sub_zero,
    fin_one_norm_of_pos (hseq_pos_le (K + 1)).1, fin_one_norm_of_pos (hseq_pos_le K).1] at hstep
  obtain ⟨hK_pos, _, hge⟩ := hseq_lower K; linarith only [hK_pos, hge, hstep]

end Counterexamples

end Papers.arxiv_2209_07966

end
