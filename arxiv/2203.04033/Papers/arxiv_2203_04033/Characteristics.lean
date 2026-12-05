module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, Daniel J. Ratliff,
   "Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in shallow water",
   arXiv:2203.04033 (v1), https://arxiv.org/abs/2203.04033. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04033.CoupledShallowWater
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Coalescing Characteristics and the Benjamin–Feir Instability

Formalization of Section 6 (, lines 967–1106) and Figure
 (`BF-eigs.pdf`) of `r_W67_b_goode.tex`
(`arXiv:2203.04033v1`), proved under standard Lean axioms.

## Formalization Notes
1. At `(\ref{C-quartic})` (lines 998–1002), the quartic prints `(c^2 - gh)` in the `b` term
   instead of `(C^2 - g h₀)` and `charMatrix` has `(0, 1)` entry `h₀` instead of `h₀ + b`,
   giving discrepancy `g (C - c_g)^2 b` (`charPoly_C_typo_tex_erratum`).
2. Using the printed `stokesD0` (`9 T₁³` at `(\ref{D0-def})`), `upsilonSq` stays positive at
   `k h₀ = 1.363` (`BF_threshold_printed_D0_tex_erratum`), whereas classical `stokesD0Stokes`
   (`8 T₁³`) crosses zero in `(1.362, 1.363)` (`BF_threshold_classical`).
-/

public section

namespace Papers.arxiv_2203_04033

noncomputable section

open scoped Matrix

/-! ### 1. Characteristic Matrix and PDE Equivalence -/

/-- Characteristic matrix `M(U)` of the modulation system (`(\ref{M-def})`, line 986). -/
def charMatrix (u h₀ k g c_g B₀ kB₀_k V_k g' H b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![u, h₀, k, 0], ![g, u, k * B₀ / h₀, kB₀_k / (h₀ * V_k) * H],
    ![0, 0, c_g, H], ![k * B₀ / h₀ * V_k, k * V_k, g', c_g + kB₀_k / h₀ * b]]

theorem charMatrix_def :
    charMatrix = fun u h₀ k g c_g B₀ kB₀_k V_k g' H b ↦
      Matrix.of ![![u, h₀, k, 0], ![g, u, k * B₀ / h₀, kB₀_k / (h₀ * V_k) * H],
        ![0, 0, c_g, H], ![k * B₀ / h₀ * V_k, k * V_k, g', c_g + kB₀_k / h₀ * b]] := by
  funext u h₀ k g c_g B₀ kB₀_k V_k g' H b; exact charMatrix.eq_1 ..

@[simp] theorem charMatrix_apply (u h₀ k g c_g B₀ kB₀_k V_k g' H b : ℝ) :
    charMatrix u h₀ k g c_g B₀ kB₀_k V_k g' H b =
      Matrix.of ![![u, h₀, k, 0], ![g, u, k * B₀ / h₀, kB₀_k / (h₀ * V_k) * H],
        ![0, 0, c_g, H], ![k * B₀ / h₀ * V_k, k * V_k, g', c_g + kB₀_k / h₀ * b]] :=
  charMatrix.eq_1 ..

/-- Full-depth characteristic matrix retaining `(0, 1)` entry `h₀ + b` (`(\ref{wmes-summary})`). -/
def charMatrixFullDepth (u h₀ k g c_g B₀ kB₀_k V_k g' H b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![u, h₀ + b, k, 0], ![g, u, k * B₀ / h₀, kB₀_k / (h₀ * V_k) * H],
    ![0, 0, c_g, H], ![k * B₀ / h₀ * V_k, k * V_k, g', c_g + kB₀_k / h₀ * b]]

theorem charMatrixFullDepth_def :
    charMatrixFullDepth = fun u h₀ k g c_g B₀ kB₀_k V_k g' H b ↦
      Matrix.of ![![u, h₀ + b, k, 0], ![g, u, k * B₀ / h₀, kB₀_k / (h₀ * V_k) * H],
        ![0, 0, c_g, H], ![k * B₀ / h₀ * V_k, k * V_k, g', c_g + kB₀_k / h₀ * b]] := by
  funext u h₀ k g c_g B₀ kB₀_k V_k g' H b; exact charMatrixFullDepth.eq_1 ..

@[simp] theorem charMatrixFullDepth_apply (u h₀ k g c_g B₀ kB₀_k V_k g' H b : ℝ) :
    charMatrixFullDepth u h₀ k g c_g B₀ kB₀_k V_k g' H b =
      Matrix.of ![![u, h₀ + b, k, 0], ![g, u, k * B₀ / h₀, kB₀_k / (h₀ * V_k) * H],
        ![0, 0, c_g, H], ![k * B₀ / h₀ * V_k, k * V_k, g', c_g + kB₀_k / h₀ * b]] :=
  charMatrixFullDepth.eq_1 ..

/-- Equivalence between `U_t + M(U) U_x = 0` for `U = ![b, u, H, V]` and the four coupled scalar
modulation PDEs (`(\ref{U-vector-eqn})`–`(\ref{M-def})`). -/
theorem charMatrix_pde_eq
    (b_t u_t H_t V_t b_x u_x H_x V_x u h₀ k g c_g B₀ kB₀_k V_k g' H b : ℝ) :
    let U_t : Fin 4 → ℝ := ![b_t, u_t, H_t, V_t]
    let U_x : Fin 4 → ℝ := ![b_x, u_x, H_x, V_x]
    let M := charMatrix u h₀ k g c_g B₀ kB₀_k V_k g' H b
    (U_t + M *ᵥ U_x = 0) ↔
      (b_t + u * b_x + h₀ * u_x + k * H_x = 0 ∧
       u_t + g * b_x + u * u_x + (k * B₀ / h₀) * H_x +
         (kB₀_k / (h₀ * V_k) * H) * V_x = 0 ∧
       H_t + c_g * H_x + H * V_x = 0 ∧
       V_t + (k * B₀ / h₀ * V_k) * b_x + (k * V_k) * u_x + g' * H_x +
         (c_g + kB₀_k / h₀ * b) * V_x = 0) := by
  dsimp only
  have hfin4 : ∀ P : Fin 4 → Prop, (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
    fun P ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [funext_iff, hfin4]
  simp only [Pi.add_apply, Pi.zero_apply, charMatrix_apply, Matrix.mulVec_apply, dotProduct,
    Fin.sum_univ_four, Fin.isValue]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### 2. Exact Characteristic Polynomials and Zero-Amplitude Limit -/

/-- Repaired leading-order quartic characteristic polynomial `Δ(C, k, E, b)` (`(\ref{C-quartic})`,
lines 998–1002, with `(c^2 - gh)` repaired to `(C^2 - g h₀)`). -/
def charPolyQuarticApprox (C h₀ k g c_g B₀ kB₀_k V_k g' H b : ℝ) : ℝ :=
  (C ^ 2 - g * h₀) * ((C - c_g) ^ 2 - g' * H) -
    (g * h₀ + 2 * B₀ * C + B₀ ^ 2) * (k ^ 2 * V_k / h₀) * H -
    (C + B₀) * kB₀_k * (k / h₀) * (C - c_g) * H -
    (C - c_g) * ((C ^ 2 - g * h₀) * (kB₀_k / h₀) + g * (C - c_g)) * b

theorem charPolyQuarticApprox_def :
    charPolyQuarticApprox = fun C h₀ k g c_g B₀ kB₀_k V_k g' H b ↦
      (C ^ 2 - g * h₀) * ((C - c_g) ^ 2 - g' * H) -
        (g * h₀ + 2 * B₀ * C + B₀ ^ 2) * (k ^ 2 * V_k / h₀) * H -
        (C + B₀) * kB₀_k * (k / h₀) * (C - c_g) * H -
        (C - c_g) * ((C ^ 2 - g * h₀) * (kB₀_k / h₀) + g * (C - c_g)) * b := by
  funext C h₀ k g c_g B₀ kB₀_k V_k g' H b; exact charPolyQuarticApprox.eq_1 ..

@[simp] theorem charPolyQuarticApprox_apply (C h₀ k g c_g B₀ kB₀_k V_k g' H b : ℝ) :
    charPolyQuarticApprox C h₀ k g c_g B₀ kB₀_k V_k g' H b =
      (C ^ 2 - g * h₀) * ((C - c_g) ^ 2 - g' * H) -
        (g * h₀ + 2 * B₀ * C + B₀ ^ 2) * (k ^ 2 * V_k / h₀) * H -
        (C + B₀) * kB₀_k * (k / h₀) * (C - c_g) * H -
        (C - c_g) * ((C ^ 2 - g * h₀) * (kB₀_k / h₀) + g * (C - c_g)) * b :=
  charPolyQuarticApprox.eq_1 ..

/-- Exact determinant of `charMatrix 0 ... - C • 1` (`(\ref{M-def})` at `u = 0`). -/
theorem charMatrix_det_eq {C h₀ k g c_g B₀ kB₀_k V_k g' H b : ℝ}
    (hh₀ : h₀ ≠ 0) (hVk : V_k ≠ 0) :
    (charMatrix 0 h₀ k g c_g B₀ kB₀_k V_k g' H b - C • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      charPolyQuarticApprox C h₀ k g c_g B₀ kB₀_k V_k g' H b + g * (C - c_g) ^ 2 * b := by
  rw [charMatrix_apply, charPolyQuarticApprox_apply, Matrix.det_fin_four]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num; field_simp [hh₀, hVk]; ring

/-- Exact determinant of `charMatrixFullDepth 0 ... - C • 1`. -/
theorem charMatrixFullDepth_det_eq {C h₀ k g c_g B₀ kB₀_k V_k g' H b : ℝ}
    (hh₀ : h₀ ≠ 0) (hVk : V_k ≠ 0) :
    (charMatrixFullDepth 0 h₀ k g c_g B₀ kB₀_k V_k g' H b -
        C • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      charPolyQuarticApprox C h₀ k g c_g B₀ kB₀_k V_k g' H b +
        (g * kB₀_k * (C - c_g) / h₀) * b ^ 2 +
        ((-B₀ ^ 2 * V_k * k ^ 2 - B₀ * (C - c_g) * k * kB₀_k + g * g' * h₀ ^ 2) / h₀ ^ 2) *
          (H * b) := by
  rw [charMatrixFullDepth_apply, charPolyQuarticApprox_apply, Matrix.det_fin_four]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num; field_simp [hh₀, hVk]; ring

/-- Zero-amplitude limit `H = 0, b = 0`: the determinant factors as `(C^2 - g h₀)(C - c_g)^2`. -/
theorem charPoly_H_zero {C h₀ k g c_g B₀ kB₀_k V_k g' : ℝ}
    (hh₀ : h₀ ≠ 0) (hVk : V_k ≠ 0) :
    let P := fun C' ↦
      (charMatrix 0 h₀ k g c_g B₀ kB₀_k V_k g' 0 0 - C' • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det
    P C = (C ^ 2 - g * h₀) * (C - c_g) ^ 2 ∧
      (0 ≤ g * h₀ → P (Real.sqrt (g * h₀)) = 0 ∧ P (-Real.sqrt (g * h₀)) = 0) ∧
      P c_g = 0 ∧ deriv P c_g = 0 := by
  have hP : ∀ C',
      (charMatrix 0 h₀ k g c_g B₀ kB₀_k V_k g' 0 0 - C' • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
        (C' ^ 2 - g * h₀) * (C' - c_g) ^ 2 := fun C' ↦ by
    rw [charMatrix_det_eq hh₀ hVk, charPolyQuarticApprox_apply]; ring
  dsimp only; refine ⟨hP C, fun hgh ↦ ?_, ?_, ?_⟩
  · rw [hP _, hP _, neg_sq, Real.sq_sqrt hgh, sub_self, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩
  · rw [hP _, sub_self, zero_pow two_ne_zero, mul_zero]
  · rw [show (fun C' ↦ (charMatrix 0 h₀ k g c_g B₀ kB₀_k V_k g' 0 0 -
        C' • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det) = fun C' ↦ (C' ^ 2 - g * h₀) * (C' - c_g) ^ 2
      from funext hP]
    have hd1 : HasDerivAt (fun C' : ℝ ↦ C' ^ 2 - g * h₀) ((2 : ℕ) * c_g ^ (2 - 1) - 0) c_g :=
      (hasDerivAt_pow 2 c_g).sub (hasDerivAt_const c_g (g * h₀))
    have hd2 : HasDerivAt (fun C' : ℝ ↦ (C' - c_g) ^ 2)
        ((2 : ℕ) * (c_g - c_g) ^ (2 - 1) * (1 - 0)) c_g :=
      ((hasDerivAt_id c_g).sub (hasDerivAt_const c_g c_g)).pow 2
    rw [(hd1.fun_mul hd2).deriv]; simp only [sub_self, ne_eq, Nat.add_one_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]

/-- Source discrepancy in `(\ref{C-quartic})` (lines 998–1002): `(c^2 - gh)` vs `(C^2 - g h₀)`
and `(0, 1)` entry `h₀` vs `h₀ + b` in `charMatrix` vs `charMatrixFullDepth`. -/
theorem charPoly_C_typo_tex_erratum :
    let h₀ : ℝ := 1; let k : ℝ := 1; let g : ℝ := 1; let c_g : ℝ := 1 / 2
    let B₀ : ℝ := 1; let kB₀_k : ℝ := 1; let V_k : ℝ := 1; let g' : ℝ := 1
    let H : ℝ := 0; let b : ℝ := 1; let C : ℝ := 2
    let detM := (charMatrix 0 h₀ k g c_g B₀ kB₀_k V_k g' H b -
      C • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det
    let detMFull := (charMatrixFullDepth 0 h₀ k g c_g B₀ kB₀_k V_k g' H b -
      C • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det
    let P := charPolyQuarticApprox C h₀ k g c_g B₀ kB₀_k V_k g' H b
    detM - P = 9 / 4 ∧ detMFull - P = 3 / 2 ∧ detM ≠ detMFull ∧
      (let c : ℝ := 1; let h : ℝ := 2
       (C - c_g) * ((c ^ 2 - g * h) * (kB₀_k / h₀) + g * (C - c_g)) * b ≠
         (C - c_g) * ((C ^ 2 - g * h₀) * (kB₀_k / h₀) + g * (C - c_g)) * b) := by
  dsimp only
  rw [charMatrix_det_eq one_ne_zero one_ne_zero, charMatrixFullDepth_det_eq one_ne_zero one_ne_zero]
  norm_num

/-! ### 3. Global Physical Stokes Dispersion Inequalities -/

private theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private theorem hasDerivAt_tanh_real (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [show Real.tanh = fun s ↦ Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hcosh using 1
  have h1 := Real.cosh_sq_sub_sinh_sq x; field_simp [hcosh]

private theorem sinh_gt_self_of_pos {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.sinh t - t) _ hx
    (Real.continuous_sinh.sub continuous_id).continuousOn
    (fun t _ ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t))
  have h1 := Real.cosh_sq_sub_sinh_sq ξ
  have hcosh_gt : 1 < Real.cosh ξ := by
    nlinarith [sq_pos_of_pos (Real.sinh_pos_iff.mpr hξ.1), Real.cosh_pos ξ]
  have hpos : 0 < (Real.sinh x - x - (Real.sinh 0 - 0)) / (x - 0) := by rw [← hslope]; linarith
  simp only [Real.sinh_zero, sub_zero, div_pos_iff_of_pos_right hx] at hpos; linarith

private theorem tanh_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  have hcont : ContinuousOn (fun t ↦ t - Real.tanh t) (Set.Icc 0 x) := by
    rw [show (fun t ↦ t - Real.tanh t) = fun t ↦ t - Real.sinh t / Real.cosh t by
      ext t; rw [Real.tanh_eq_sinh_div_cosh]]
    exact (continuous_id.sub (Real.continuous_sinh.div Real.continuous_cosh
      (fun s ↦ (Real.cosh_pos s).ne'))).continuousOn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ t - Real.tanh t) _ hx hcont
    (fun t _ ↦ (hasDerivAt_id t).sub (hasDerivAt_tanh_real t))
  have hpos : 0 < (x - Real.tanh x - (0 - Real.tanh 0)) / (x - 0) := by
    rw [← hslope]; nlinarith [sq_pos_of_pos (tanh_pos_of_pos hξ.1)]
  simp only [Real.tanh_zero, sub_zero, div_pos_iff_of_pos_right hx] at hpos; linarith

/-- Strict positivity of the linear group velocity `c_g = ω₀'(k) > 0` for `g, k, h₀ > 0`. -/
theorem linearFreqDeriv_pos {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    0 < linearFreqDeriv g k h₀ := by
  have hT_pos := tanh_pos_of_pos (mul_pos hk hh₀); have hT_lt := Real.tanh_lt_one (k * h₀)
  have hS_pos : 0 < 1 - Real.tanh (k * h₀) ^ 2 := by nlinarith
  have hω := linearFreq_pos hg hk hh₀; rw [linearFreqDeriv_apply]; positivity

/-- Group velocity is strictly smaller than phase speed (`c_g < c₀`, from `2μ < sinh(2μ)`). -/
theorem linearFreqDeriv_lt_phaseSpeed {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    linearFreqDeriv g k h₀ < phaseSpeed g k h₀ := by
  set μ := k * h₀; have hμ : 0 < μ := mul_pos hk hh₀
  have hsinh2 := sinh_gt_self_of_pos (mul_pos two_pos hμ)
  have hcosh_pos := Real.cosh_pos μ; have hcosh2 := Real.cosh_sq_sub_sinh_sq μ
  have hsinh_eq := Real.sinh_two_mul μ
  have hS_lt_T : μ * (1 - Real.tanh μ ^ 2) < Real.tanh μ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have h1 : 1 - (Real.sinh μ / Real.cosh μ) ^ 2 = 1 / Real.cosh μ ^ 2 := by
      field_simp [hcosh_pos.ne']; linarith
    rw [h1, mul_one_div, div_lt_div_iff₀ (pow_pos hcosh_pos 2) hcosh_pos]; nlinarith
  have hω := linearFreq_pos hg hk hh₀
  have hsq : linearFreq g k h₀ ^ 2 = g * k * Real.tanh μ := linearFreq_sq hg.le hk.le hh₀.le
  rw [linearFreqDeriv_apply, phaseSpeed_apply, div_lt_div_iff₀ (mul_pos two_pos hω) hk]
  calc (g * Real.tanh μ + g * k * h₀ * (1 - Real.tanh μ ^ 2)) * k
      = g * k * (Real.tanh μ + μ * (1 - Real.tanh μ ^ 2)) := by simp only [μ]; ring
    _ < g * k * (2 * Real.tanh μ) := by gcongr; linarith
    _ = 2 * (g * k * Real.tanh μ) := by ring
    _ = linearFreq g k h₀ * (2 * linearFreq g k h₀) := by rw [← hsq]; ring

/-- Subcriticality of linear phase speed: `c₀^2 < g h₀` for `g, k, h₀ > 0`. -/
theorem phaseSpeed_sq_lt_gh {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    phaseSpeed g k h₀ ^ 2 < g * h₀ := by
  have hT_lt := tanh_lt_self_of_pos (mul_pos hk hh₀)
  rw [phaseSpeed_apply, div_pow, linearFreq_sq hg.le hk.le hh₀.le, div_lt_iff₀ (pow_pos hk 2)]
  nlinarith [mul_pos hg hk]

/-- Subcriticality of linear group velocity: `c_g^2 < g h₀` for `g, k, h₀ > 0`. -/
theorem linearFreqDeriv_sq_lt_gh {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    linearFreqDeriv g k h₀ ^ 2 < g * h₀ := by
  have hcg_pos := linearFreqDeriv_pos hg hk hh₀; have hphase_pos := phaseSpeed_pos hg hk hh₀
  exact (sq_lt_sq' (by linarith) (linearFreqDeriv_lt_phaseSpeed hg hk hh₀)).trans
    (phaseSpeed_sq_lt_gh hg hk hh₀)

/-- Closed-form second derivative `ω₀''(k)` of the linear dispersion frequency. -/
def linearFreq_secondDeriv (g k h₀ : ℝ) : ℝ :=
  let T := Real.tanh (k * h₀); let S := 1 - T ^ 2; let μ := k * h₀
  g ^ 2 * (-(T - μ * S) ^ 2 - 4 * μ ^ 2 * T ^ 2 * S) / (4 * linearFreq g k h₀ ^ 3)

theorem linearFreq_secondDeriv_def :
    linearFreq_secondDeriv = fun g k h₀ ↦
      let T := Real.tanh (k * h₀); let S := 1 - T ^ 2; let μ := k * h₀
      g ^ 2 * (-(T - μ * S) ^ 2 - 4 * μ ^ 2 * T ^ 2 * S) / (4 * linearFreq g k h₀ ^ 3) := by
  funext g k h₀; exact linearFreq_secondDeriv.eq_1 g k h₀

@[simp] theorem linearFreq_secondDeriv_apply (g k h₀ : ℝ) :
    linearFreq_secondDeriv g k h₀ =
      let T := Real.tanh (k * h₀); let S := 1 - T ^ 2; let μ := k * h₀
      g ^ 2 * (-(T - μ * S) ^ 2 - 4 * μ ^ 2 * T ^ 2 * S) / (4 * linearFreq g k h₀ ^ 3) :=
  linearFreq_secondDeriv.eq_1 g k h₀

/-- Exact `k`-derivative `HasDerivAt` of `k' ↦ linearFreqDeriv g k' h₀` for `g, k, h₀ > 0`. -/
theorem hasDerivAt_linearFreqDeriv {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    HasDerivAt (fun k' ↦ linearFreqDeriv g k' h₀) (linearFreq_secondDeriv g k h₀) k := by
  set ω := linearFreq g k h₀; set T := Real.tanh (k * h₀); set S := 1 - T ^ 2
  have hω_ne : ω ≠ 0 := (linearFreq_pos hg hk hh₀).ne'
  have hsq : ω ^ 2 = g * k * T := linearFreq_sq hg.le hk.le hh₀.le
  have htanh : HasDerivAt (fun k' : ℝ ↦ Real.tanh (k' * h₀)) (S * h₀) k := by
    change HasDerivAt (Real.tanh ∘ fun k' : ℝ ↦ k' * h₀) _ k
    exact (hasDerivAt_tanh_real (k * h₀)).comp k (by simpa using (hasDerivAt_id k).mul_const h₀)
  have hnum := (htanh.const_mul g).add
    ((by simpa using ((hasDerivAt_id k).const_mul g).mul_const h₀ :
      HasDerivAt (fun k' : ℝ ↦ g * k' * h₀) (g * 1 * h₀) k).mul
      ((hasDerivAt_const k 1).sub (htanh.pow 2)))
  have hquot := hnum.fun_div ((hasDerivAt_linearFreq hg hk hh₀).const_mul 2)
    (mul_ne_zero two_ne_zero hω_ne)
  rw [show (fun k' ↦ linearFreqDeriv g k' h₀) = fun k' ↦
      (g * Real.tanh (k' * h₀) + g * k' * h₀ * (1 - Real.tanh (k' * h₀) ^ 2)) /
        (2 * linearFreq g k' h₀) from funext (fun k' ↦ linearFreqDeriv_apply g k' h₀)]
  convert hquot using 1; rw [linearFreq_secondDeriv_apply, linearFreqDeriv_apply]
  change g ^ 2 * (-(T - k * h₀ * S) ^ 2 - 4 * (k * h₀) ^ 2 * T ^ 2 * S) / (4 * ω ^ 3) =
    ((g * (S * h₀) + (g * 1 * h₀ * S + g * k * h₀ * (0 - ↑2 * T ^ 1 * (S * h₀)))) * (2 * ω) -
      (g * T + g * k * h₀ * S) * (2 * ((g * T + g * k * h₀ * S) / (2 * ω)))) / (2 * ω) ^ 2
  have hsub_simp :
      ((g * (S * h₀) + (g * 1 * h₀ * S + g * k * h₀ * (0 - ↑2 * T ^ 1 * (S * h₀)))) * (2 * ω) -
        (g * T + g * k * h₀ * S) * (2 * ((g * T + g * k * h₀ * S) / (2 * ω)))) / (2 * ω) ^ 2 =
      (4 * ω ^ 2 * (g * h₀ * S - g * k * h₀ ^ 2 * T * S) - (g * T + g * k * h₀ * S) ^ 2) /
        (4 * ω ^ 3) := by field_simp [hω_ne]; norm_num; ring
  rw [hsub_simp, hsq]; congr 1; ring

/-- Strict concavity `ω₀''(k) < 0` for `g, k, h₀ > 0`. -/
theorem linearFreq_secondDeriv_neg {g k h₀ : ℝ} (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    linearFreq_secondDeriv g k h₀ < 0 := by
  set T := Real.tanh (k * h₀); set S := 1 - T ^ 2; set μ := k * h₀
  have hT_pos := tanh_pos_of_pos (mul_pos hk hh₀); have hT_lt := Real.tanh_lt_one (k * h₀)
  have hS_pos : 0 < S := by simp only [S]; nlinarith
  have hμ_pos := mul_pos hk hh₀; have hω_pos := linearFreq_pos hg hk hh₀
  have hnum_neg : -(T - μ * S) ^ 2 - 4 * μ ^ 2 * T ^ 2 * S < 0 := by
    have : 0 < 4 * μ ^ 2 * T ^ 2 * S := by positivity
    nlinarith [sq_nonneg (T - μ * S)]
  rw [linearFreq_secondDeriv_apply]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hg 2) hnum_neg)
    (mul_pos (by norm_num) (pow_pos hω_pos 3))

/-! ### 4. Unfolding `C = c_g + Υ √H` and `ω₂^eff` -/

/-- Effective nonlinear dispersion factor `ω₂^eff`
(`(\ref{Upsilon-def})`–`(\ref{char-splitting})`). -/
def omega2Eff (g h₀ k D₀ : ℝ) : ℝ :=
  let c_g := linearFreqDeriv g k h₀; let B₀ := stokesB0 g k h₀
  (k ^ 2 / h₀) * (k * h₀ * D₀ - (g * h₀ + 2 * B₀ * c_g + B₀ ^ 2) / (g * h₀ - c_g ^ 2))

theorem omega2Eff_def :
    omega2Eff = fun g h₀ k D₀ ↦
      let c_g := linearFreqDeriv g k h₀; let B₀ := stokesB0 g k h₀
      (k ^ 2 / h₀) * (k * h₀ * D₀ - (g * h₀ + 2 * B₀ * c_g + B₀ ^ 2) / (g * h₀ - c_g ^ 2)) := by
  funext g h₀ k D₀; exact omega2Eff.eq_1 g h₀ k D₀

@[simp] theorem omega2Eff_apply (g h₀ k D₀ : ℝ) :
    omega2Eff g h₀ k D₀ = (k ^ 2 / h₀) * (k * h₀ * D₀ -
      (g * h₀ + 2 * stokesB0 g k h₀ * linearFreqDeriv g k h₀ + stokesB0 g k h₀ ^ 2) /
        (g * h₀ - linearFreqDeriv g k h₀ ^ 2)) :=
  omega2Eff.eq_1 g h₀ k D₀

/-- Characteristic splitting parameter `Υ² = V_k ω₂^eff` (`(\ref{Upsilon-def})`, line 1042). -/
def upsilonSq (g h₀ k V_k D₀ : ℝ) : ℝ := V_k * omega2Eff g h₀ k D₀

theorem upsilonSq_def : upsilonSq = fun g h₀ k V_k D₀ ↦ V_k * omega2Eff g h₀ k D₀ := by
  funext g h₀ k V_k D₀; exact upsilonSq.eq_1 g h₀ k V_k D₀

@[simp] theorem upsilonSq_apply (g h₀ k V_k D₀ : ℝ) :
    upsilonSq g h₀ k V_k D₀ = V_k * omega2Eff g h₀ k D₀ :=
  upsilonSq.eq_1 g h₀ k V_k D₀

/-- Substituting `C = c_g + Υ √H` (`(\ref{C-H-def})`) at `b = 0` annihilates `O(1)` and `O(√H)`
terms in `charPolyQuarticApprox`, leaving `O(H)` plus `O(H^(3/2))` remainder. -/
theorem charPoly_unfolding_eq {h₀ k g c_g B₀ kB₀_k V_k g' Υ H : ℝ}
    (hh₀ : h₀ ≠ 0) (hH : 0 ≤ H) :
    let r := Real.sqrt H
    let C := c_g + Υ * r
    charPolyQuarticApprox C h₀ k g c_g B₀ kB₀_k V_k g' H 0 =
      H * ((c_g ^ 2 - g * h₀) * (Υ ^ 2 - g') -
          (g * h₀ + 2 * B₀ * c_g + B₀ ^ 2) * (k ^ 2 * V_k / h₀)) +
        (H * (Υ * r)) *
          ((-2 * B₀ * V_k * k ^ 2 - B₀ * k * kB₀_k + 2 * Υ ^ 2 * c_g * h₀ -
              2 * c_g * g' * h₀ - c_g * k * kB₀_k +
              (Υ ^ 3 * h₀ - Υ * g' * h₀ - Υ * k * kB₀_k) * r) / h₀) := by
  dsimp only; have hr : Real.sqrt H ^ 2 = H := Real.sq_sqrt hH
  have hsq2 : (Υ * Real.sqrt H) ^ 2 = Υ ^ 2 * H := by rw [mul_pow, hr]
  have hsq3 : (c_g + Υ * Real.sqrt H) ^ 2 = c_g ^ 2 + 2 * c_g * Υ * Real.sqrt H + Υ ^ 2 * H := by
    nlinarith [hsq2]
  rw [charPolyQuarticApprox_apply, show c_g + Υ * Real.sqrt H - c_g = Υ * Real.sqrt H by ring,
    hsq2, hsq3]
  field_simp [hh₀]; ring_nf; rw [hr]; ring

/-- Equating the `O(H)` coefficient to zero gives `Υ² = upsilonSq g h₀ k V_k D₀`. -/
theorem upsilonSq_iff_linear_order_zero {g h₀ k V_k D₀ g' Υ : ℝ}
    (hh₀ : h₀ ≠ 0) (hg' : g' = k ^ 3 * D₀ * V_k)
    (hsub : g * h₀ - linearFreqDeriv g k h₀ ^ 2 ≠ 0) :
    let c_g := linearFreqDeriv g k h₀
    let B₀ := stokesB0 g k h₀
    ((c_g ^ 2 - g * h₀) * (Υ ^ 2 - g') -
        (g * h₀ + 2 * B₀ * c_g + B₀ ^ 2) * (k ^ 2 * V_k / h₀) = 0) ↔
      Υ ^ 2 = upsilonSq g h₀ k V_k D₀ := by
  dsimp only; set c_g := linearFreqDeriv g k h₀; set B₀ := stokesB0 g k h₀
  have hden : c_g ^ 2 - g * h₀ ≠ 0 := fun heq ↦ hsub (by linarith)
  rw [upsilonSq_apply, omega2Eff_apply, hg']
  have hid : (c_g ^ 2 - g * h₀) * (Υ ^ 2 - k ^ 3 * D₀ * V_k) -
      (g * h₀ + 2 * B₀ * c_g + B₀ ^ 2) * (k ^ 2 * V_k / h₀) =
      (c_g ^ 2 - g * h₀) * (Υ ^ 2 - V_k * ((k ^ 2 / h₀) *
        (k * h₀ * D₀ - (g * h₀ + 2 * B₀ * c_g + B₀ ^ 2) / (g * h₀ - c_g ^ 2)))) := by
    field_simp [hh₀, hden, hsub]; ring
  rw [hid, mul_eq_zero, or_iff_right_of_imp (fun h ↦ False.elim (hden h))]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 5. Benjamin–Feir Instability Threshold `k h₀ ≈ 1.363` -/

private theorem tanh_bounds_via_exp_series {x s p_lo p_hi lo hi t_lo t_hi : ℝ}
    (hs : s = 2 * x - 2) (hs_nn : 0 ≤ s) (hs_le : s ≤ 1) (hp_nn : 0 ≤ p_lo) (hlo1 : 1 ≤ lo)
    (hp_lo : p_lo ≤ (∑ m ∈ Finset.range 8, s ^ m / m.factorial) -
      s ^ 8 * 9 / ((8 : ℕ).factorial * 8))
    (hp_hi : (∑ m ∈ Finset.range 8, s ^ m / m.factorial) +
      s ^ 8 * 9 / ((8 : ℕ).factorial * 8) ≤ p_hi)
    (hlo_eq : lo ≤ (2.7182818283 : ℝ) ^ 2 * p_lo) (hhi_eq : (2.7182818286 : ℝ) ^ 2 * p_hi ≤ hi)
    (ht_lo : t_lo ≤ (lo - 1) / (lo + 1)) (ht_hi : (hi - 1) / (hi + 1) ≤ t_hi) :
    t_lo ≤ Real.tanh x ∧ Real.tanh x ≤ t_hi := by
  have habs : |s| ≤ 1 := by rw [abs_of_nonneg hs_nn]; exact hs_le
  have hbd := Real.exp_bound habs (n := 8) (by norm_num); rw [abs_of_nonneg hs_nn] at hbd
  have hbd' : |Real.exp s - ∑ m ∈ Finset.range 8, s ^ m / m.factorial| ≤
      s ^ 8 * 9 / ((8 : ℕ).factorial * 8) := by
    simpa [Nat.succ_eq_add_one, mul_div_assoc] using hbd
  have hlow_s : p_lo ≤ Real.exp s := by have := (abs_sub_le_iff.1 hbd').2; linarith
  have hhigh_s : Real.exp s ≤ p_hi := by have := (abs_sub_le_iff.1 hbd').1; linarith
  have he1_lo := Real.exp_one_gt_d9; have he1_hi := Real.exp_one_lt_d9
  have hdecomp : Real.exp (2 * x) = Real.exp 1 ^ 2 * Real.exp s := by
    rw [hs, sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hexp_lo : lo ≤ Real.exp (2 * x) :=
    hlo_eq.trans (by rw [hdecomp]; exact mul_le_mul (by nlinarith) hlow_s hp_nn (by positivity))
  have hexp_hi : Real.exp (2 * x) ≤ hi := by
    rw [hdecomp]
    exact (mul_le_mul (by nlinarith) hhigh_s (Real.exp_pos s).le (by positivity)).trans hhi_eq
  have h2x : Real.exp x ^ 2 = Real.exp (2 * x) := by rw [sq, ← Real.exp_add, two_mul]
  have hT_eq : Real.tanh x = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
    rw [Real.tanh_eq]
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← h2x, div_eq_div_iff (by positivity) (by positivity)]
    calc (Real.exp x - Real.exp (-x)) * (Real.exp x ^ 2 + 1)
        = (Real.exp x - Real.exp (-x)) * (Real.exp x ^ 2 + Real.exp x * Real.exp (-x)) := by
            rw [hmul]
      _ = (Real.exp x ^ 2 - 1) * (Real.exp x + Real.exp (-x)) := by rw [← hmul]; ring
  have he_ge1 : 1 ≤ Real.exp (2 * x) := hlo1.trans hexp_lo; rw [hT_eq]
  exact ⟨ht_lo.trans ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)),
    ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)).trans ht_hi⟩

private theorem tanh_at_thresholds_bounds :
    ((876855 / 1000000 : ℝ) ≤ Real.tanh (1362 / 1000) ∧
      Real.tanh (1362 / 1000) ≤ (876857 / 1000000 : ℝ)) ∧
    ((877086 / 1000000 : ℝ) ≤ Real.tanh (1363 / 1000) ∧
      Real.tanh (1363 / 1000) ≤ (877088 / 1000000 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact tanh_bounds_via_exp_series (s := 724 / 1000) (p_lo := 2062660 / 1000000)
      (p_hi := 2062670 / 1000000) (lo := 152411 / 10000) (hi := 152412 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact tanh_bounds_via_exp_series (s := 726 / 1000) (p_lo := 2066792 / 1000000)
      (p_hi := 2066797 / 1000000) (lo := 152716 / 10000) (hi := 152717 / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem omega2Eff_reduced_eq {g h₀ k D₀ : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hh₀ : 0 < h₀) :
    let μ := k * h₀; let T := Real.tanh μ; let S := 1 - T ^ 2
    omega2Eff g h₀ k D₀ = (k ^ 2 / h₀) *
      (μ * D₀ - (4 * μ * T + 2 * μ * T * S + 3 * μ ^ 2 * S ^ 2) /
        (4 * μ * T - (T + μ * S) ^ 2)) := by
  dsimp only; rw [omega2Eff_apply, stokesB0_apply, linearFreqDeriv_apply]
  have hμ : 0 < k * h₀ := mul_pos hk hh₀
  have hT : 0 < Real.tanh (k * h₀) := tanh_pos_of_pos hμ
  have hω : 0 < linearFreq g k h₀ := linearFreq_pos hg hk hh₀
  have hsq : linearFreq g k h₀ ^ 2 = g * k * Real.tanh (k * h₀) := linearFreq_sq hg.le hk.le hh₀.le
  set ω := linearFreq g k h₀; set T := Real.tanh (k * h₀); set S := 1 - T ^ 2
  have hB0_cg : 2 * (ω * h₀ / 2 * (S / T)) * ((g * T + g * k * h₀ * S) / (2 * ω)) =
      g * h₀ * S * (T + k * h₀ * S) / (2 * T) := by field_simp [hω.ne', hT.ne']
  have hB0_sq : (ω * h₀ / 2 * (S / T)) ^ 2 = g * h₀ * (k * h₀) * S ^ 2 / (4 * T) := by
    rw [show (ω * h₀ / 2 * (S / T)) ^ 2 = ω ^ 2 * h₀ ^ 2 * S ^ 2 / (4 * T ^ 2) by ring, hsq]
    field_simp [hT.ne']
  have hcg_sq : ((g * T + g * k * h₀ * S) / (2 * ω)) ^ 2 =
      g * h₀ * (T + k * h₀ * S) ^ 2 / (4 * (k * h₀) * T) := by
    rw [show ((g * T + g * k * h₀ * S) / (2 * ω)) ^ 2 =
      g ^ 2 * (T + k * h₀ * S) ^ 2 / (4 * ω ^ 2) by ring, hsq]
    field_simp [hg.ne', hμ.ne', hT.ne']
  rw [hB0_cg, hB0_sq, hcg_sq]
  have hnum : g * h₀ + g * h₀ * S * (T + k * h₀ * S) / (2 * T) +
      g * h₀ * (k * h₀) * S ^ 2 / (4 * T) = (g * h₀ / (4 * (k * h₀) * T)) *
      (4 * (k * h₀) * T + 2 * (k * h₀) * T * S + 3 * (k * h₀) ^ 2 * S ^ 2) := by
    field_simp [hμ.ne', hT.ne']; ring
  have hden : g * h₀ - g * h₀ * (T + k * h₀ * S) ^ 2 / (4 * (k * h₀) * T) =
      (g * h₀ / (4 * (k * h₀) * T)) * (4 * (k * h₀) * T - (T + k * h₀ * S) ^ 2) := by
    field_simp [hμ.ne', hT.ne']
  rw [hnum, hden, mul_div_mul_left _ _ (by positivity : 0 < g * h₀ / (4 * (k * h₀) * T)).ne']

private theorem bf_dimless_interval_bounds {μ T t_lo t_hi : ℝ}
    (hμ_nn : 0 ≤ μ) (ht_lo_pos : 0 < t_lo) (ht_lo : t_lo ≤ T) (ht_hi : T ≤ t_hi)
    (ht_hi_le : t_hi ≤ 1) (hden_pos : 0 < 4 * μ * t_lo - (t_hi + μ * (1 - t_lo ^ 2)) ^ 2) :
    let S := 1 - T ^ 2
    let Q := (4 * μ * T + 2 * μ * T * S + 3 * μ ^ 2 * S ^ 2) / (4 * μ * T - (T + μ * S) ^ 2)
    (4 * μ * t_lo + 2 * μ * t_lo * (1 - t_hi ^ 2) + 3 * μ ^ 2 * (1 - t_hi ^ 2) ^ 2) /
        (4 * μ * t_hi - (t_lo + μ * (1 - t_hi ^ 2)) ^ 2) ≤ Q ∧
      Q ≤ (4 * μ * t_hi + 2 * μ * t_hi * (1 - t_lo ^ 2) + 3 * μ ^ 2 * (1 - t_lo ^ 2) ^ 2) /
        (4 * μ * t_lo - (t_hi + μ * (1 - t_lo ^ 2)) ^ 2) := by
  dsimp only; set S := 1 - T ^ 2; have hT_pos := ht_lo_pos.trans_le ht_lo
  have hs_lo : 1 - t_hi ^ 2 ≤ S := by simp only [S]; nlinarith
  have hs_hi : S ≤ 1 - t_lo ^ 2 := by simp only [S]; nlinarith
  have hs_lo_nn : 0 ≤ 1 - t_hi ^ 2 := by nlinarith
  have hS_nn := hs_lo_nn.trans hs_lo; have h1tlo : 0 ≤ 1 - t_lo ^ 2 := by nlinarith
  have ht_hi_nn : 0 ≤ t_hi := ht_lo_pos.le.trans (ht_lo.trans ht_hi)
  have hts_lo : t_lo + μ * (1 - t_hi ^ 2) ≤ T + μ * S := by
    nlinarith [mul_le_mul_of_nonneg_left hs_lo hμ_nn]
  have hts_hi : T + μ * S ≤ t_hi + μ * (1 - t_lo ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hs_hi hμ_nn]
  have hnum_lo : 4 * μ * t_lo + 2 * μ * t_lo * (1 - t_hi ^ 2) + 3 * μ ^ 2 * (1 - t_hi ^ 2) ^ 2 ≤
      4 * μ * T + 2 * μ * T * S + 3 * μ ^ 2 * S ^ 2 := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left ht_lo (by positivity)) hs_lo hs_lo_nn
      (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (1 - t_hi ^ 2) ^ 2 ≤ S ^ 2)
      (by positivity : 0 ≤ 3 * μ ^ 2)]
  have hnum_hi : 4 * μ * T + 2 * μ * T * S + 3 * μ ^ 2 * S ^ 2 ≤
      4 * μ * t_hi + 2 * μ * t_hi * (1 - t_lo ^ 2) + 3 * μ ^ 2 * (1 - t_lo ^ 2) ^ 2 := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left ht_hi (by positivity)) hs_hi hS_nn (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : S ^ 2 ≤ (1 - t_lo ^ 2) ^ 2)
      (by positivity : 0 ≤ 3 * μ ^ 2)]
  have hden_lo : 4 * μ * t_lo - (t_hi + μ * (1 - t_lo ^ 2)) ^ 2 ≤
      4 * μ * T - (T + μ * S) ^ 2 := by nlinarith [show 0 ≤ T + μ * S by positivity]
  have hden_hi : 4 * μ * T - (T + μ * S) ^ 2 ≤
      4 * μ * t_hi - (t_lo + μ * (1 - t_hi ^ 2)) ^ 2 := by
    nlinarith [show 0 ≤ t_lo + μ * (1 - t_hi ^ 2) by positivity]
  exact ⟨div_le_div₀ (by positivity) hnum_lo (lt_of_lt_of_le hden_pos hden_lo) hden_hi,
    div_le_div₀ (by positivity) hnum_hi hden_pos hden_lo⟩

private theorem bf_dimless_sign_bounds (μ T t_lo t_hi c : ℝ) (hc : 0 < c) (hμ_nn : 0 ≤ μ)
    (ht_lo_pos : 0 < t_lo) (ht_lo : t_lo ≤ T) (ht_hi : T ≤ t_hi) (ht_hi_le : t_hi ≤ 1)
    (hden_pos : 0 < 4 * μ * t_lo - (t_hi + μ * (1 - t_lo ^ 2)) ^ 2) :
    let S := 1 - T ^ 2
    let expr := μ * ((9 * T ^ 4 - 10 * T ^ 2 + 9) / (c * T ^ 3)) -
      (4 * μ * T + 2 * μ * T * S + 3 * μ ^ 2 * S ^ 2) / (4 * μ * T - (T + μ * S) ^ 2)
    expr ≤ μ * ((9 * t_hi ^ 4 - 10 * t_lo ^ 2 + 9) / (c * t_lo ^ 3)) -
      (4 * μ * t_lo + 2 * μ * t_lo * (1 - t_hi ^ 2) + 3 * μ ^ 2 * (1 - t_hi ^ 2) ^ 2) /
        (4 * μ * t_hi - (t_lo + μ * (1 - t_hi ^ 2)) ^ 2) ∧
      (0 ≤ 9 * t_lo ^ 4 - 10 * t_hi ^ 2 + 9 →
        μ * ((9 * t_lo ^ 4 - 10 * t_hi ^ 2 + 9) / (c * t_hi ^ 3)) -
          (4 * μ * t_hi + 2 * μ * t_hi * (1 - t_lo ^ 2) + 3 * μ ^ 2 * (1 - t_lo ^ 2) ^ 2) /
            (4 * μ * t_lo - (t_hi + μ * (1 - t_lo ^ 2)) ^ 2) ≤ expr) := by
  dsimp only
  have hT_pos := ht_lo_pos.trans_le ht_lo; have hsq_le : T ^ 2 ≤ t_hi ^ 2 := by nlinarith
  have hq_le : T ^ 4 ≤ t_hi ^ 4 := by nlinarith [sq_nonneg T]
  have hsq_ge : t_lo ^ 2 ≤ T ^ 2 := by nlinarith
  have hq_ge : t_lo ^ 4 ≤ T ^ 4 := by nlinarith [sq_nonneg t_lo]
  have hnum_pos : 0 ≤ 9 * T ^ 4 - 10 * T ^ 2 + 9 := by nlinarith [sq_nonneg (3 * T ^ 2 - 5 / 3)]
  have hD_hi : (9 * T ^ 4 - 10 * T ^ 2 + 9) / (c * T ^ 3) ≤
      (9 * t_hi ^ 4 - 10 * t_lo ^ 2 + 9) / (c * t_lo ^ 3) :=
    div_le_div₀ (by linarith) (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_lo_pos.le ht_lo 3) hc.le)
  obtain ⟨hQ_lo, hQ_hi⟩ := bf_dimless_interval_bounds hμ_nn ht_lo_pos ht_lo ht_hi ht_hi_le hden_pos
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left hD_hi hμ_nn], fun hnum_nn ↦ ?_⟩
  have hD_lo : (9 * t_lo ^ 4 - 10 * t_hi ^ 2 + 9) / (c * t_hi ^ 3) ≤
      (9 * T ^ 4 - 10 * T ^ 2 + 9) / (c * T ^ 3) :=
    div_le_div₀ (by linarith) (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT_pos.le ht_hi 3) hc.le)
  nlinarith [mul_le_mul_of_nonneg_left hD_lo hμ_nn]

private theorem continuousOn_omega2Eff_Icc {g h₀ : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) :
    ContinuousOn (fun μ ↦ omega2Eff g h₀ (μ / h₀) (stokesD0Stokes (Real.tanh μ)))
      (Set.Icc (1362 / 1000) (1363 / 1000)) := by
  simp_rw [omega2Eff_apply, stokesB0_apply, linearFreqDeriv_apply, linearFreq_apply,
    stokesD0Stokes_apply]
  have hc_tanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun s ↦ Real.sinh s / Real.cosh s from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun s ↦ (Real.cosh_pos s).ne')
  have hμ_pos : ∀ μ ∈ Set.Icc (1362 / 1000 : ℝ) (1363 / 1000), 0 < μ :=
    fun μ hμ ↦ by linarith [hμ.1]
  have hk_pos : ∀ μ ∈ Set.Icc (1362 / 1000 : ℝ) (1363 / 1000), 0 < μ / h₀ :=
    fun μ hμ ↦ div_pos (hμ_pos μ hμ) hh₀
  have hc_kh : Continuous (fun μ : ℝ ↦ Real.tanh ((μ / h₀) * h₀)) :=
    hc_tanh.comp ((continuous_id.div_const h₀).mul continuous_const)
  have hc_ω : Continuous (fun μ : ℝ ↦ Real.sqrt (g * (μ / h₀) * Real.tanh ((μ / h₀) * h₀))) :=
    ((continuous_const.mul (continuous_id.div_const h₀)).mul hc_kh).sqrt
  have hc_cg : ContinuousOn (fun μ : ℝ ↦
      (g * Real.tanh ((μ / h₀) * h₀) + g * (μ / h₀) * h₀ * (1 - Real.tanh ((μ / h₀) * h₀) ^ 2)) /
        (2 * Real.sqrt (g * (μ / h₀) * Real.tanh ((μ / h₀) * h₀))))
      (Set.Icc (1362 / 1000) (1363 / 1000)) :=
    ContinuousOn.div ((continuous_const.mul hc_kh).add
        (((continuous_const.mul (continuous_id.div_const h₀)).mul continuous_const).mul
          (continuous_const.sub (hc_kh.pow 2)))).continuousOn
      (continuousOn_const.mul hc_ω.continuousOn) fun μ hμ ↦ by
        change 2 * Real.sqrt (g * (μ / h₀) * Real.tanh ((μ / h₀) * h₀)) ≠ 0
        rw [← linearFreq_apply]; exact (mul_pos two_pos (linearFreq_pos hg (hk_pos μ hμ) hh₀)).ne'
  have hc_B0 : ContinuousOn (fun μ : ℝ ↦
      Real.sqrt (g * (μ / h₀) * Real.tanh ((μ / h₀) * h₀)) * h₀ / 2 *
        ((1 - Real.tanh ((μ / h₀) * h₀) ^ 2) / Real.tanh ((μ / h₀) * h₀)))
      (Set.Icc (1362 / 1000) (1363 / 1000)) :=
    ((hc_ω.continuousOn.mul continuousOn_const).div_const 2).mul
      (ContinuousOn.div (continuous_const.sub (hc_kh.pow 2)).continuousOn hc_kh.continuousOn
        (fun μ hμ ↦ by
          rw [div_mul_cancel₀ _ hh₀.ne']; exact (tanh_pos_of_pos (hμ_pos μ hμ)).ne'))
  have hc_D0 : ContinuousOn (fun μ : ℝ ↦
      (9 * Real.tanh μ ^ 4 - 10 * Real.tanh μ ^ 2 + 9) / (8 * Real.tanh μ ^ 3))
      (Set.Icc (1362 / 1000) (1363 / 1000)) :=
    ContinuousOn.div (((continuous_const.mul (hc_tanh.pow 4)).sub
        (continuous_const.mul (hc_tanh.pow 2))).add continuous_const).continuousOn
      (continuous_const.mul (hc_tanh.pow 3)).continuousOn
      (fun μ hμ ↦ (mul_pos (by norm_num) (pow_pos (tanh_pos_of_pos (hμ_pos μ hμ)) 3)).ne')
  exact (((continuous_id.div_const h₀).pow 2).div_const h₀).continuousOn.mul
    ((((continuous_id.div_const h₀).continuousOn.mul continuousOn_const).mul hc_D0).sub
      (ContinuousOn.div
        ((continuousOn_const.add ((continuousOn_const.mul hc_B0).mul hc_cg)).add (hc_B0.pow 2))
        (continuousOn_const.sub (hc_cg.pow 2)) fun μ hμ ↦ by
          have hlt := linearFreqDeriv_sq_lt_gh hg (hk_pos μ hμ) hh₀
          rw [linearFreqDeriv_apply, linearFreq_apply] at hlt; exact (sub_pos.mpr hlt).ne'))

/-- Classical Benjamin–Feir threshold (`lines 1047–1055`): with `stokesD0Stokes (tanh(k h₀))`,
`ω₂^eff < 0, Υ² > 0` at `k h₀ = 1.362`, `ω₂^eff > 0, Υ² < 0` at `k h₀ = 1.363`, and an IVT
root `μ ∈ (1.362, 1.363)` exists. -/
theorem BF_threshold_classical {g h₀ : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) :
    let k₁ := (1362 / 1000 : ℝ) / h₀
    let k₂ := (1363 / 1000 : ℝ) / h₀
    (omega2Eff g h₀ k₁ (stokesD0Stokes (Real.tanh (k₁ * h₀))) < 0 ∧
      0 < upsilonSq g h₀ k₁ (linearFreq_secondDeriv g k₁ h₀)
        (stokesD0Stokes (Real.tanh (k₁ * h₀)))) ∧
    (0 < omega2Eff g h₀ k₂ (stokesD0Stokes (Real.tanh (k₂ * h₀))) ∧
      upsilonSq g h₀ k₂ (linearFreq_secondDeriv g k₂ h₀)
        (stokesD0Stokes (Real.tanh (k₂ * h₀))) < 0) ∧
    (∃ μ ∈ Set.Ioo (1362 / 1000 : ℝ) (1363 / 1000),
      let k := μ / h₀
      omega2Eff g h₀ k (stokesD0Stokes (Real.tanh (k * h₀))) = 0 ∧
      upsilonSq g h₀ k (linearFreq_secondDeriv g k h₀)
        (stokesD0Stokes (Real.tanh (k * h₀))) = 0) := by
  dsimp only; set k₁ := (1362 / 1000 : ℝ) / h₀; set k₂ := (1363 / 1000 : ℝ) / h₀
  have hk₁ : 0 < k₁ := div_pos (by norm_num) hh₀; have hk₂ : 0 < k₂ := div_pos (by norm_num) hh₀
  have hkh₁ : k₁ * h₀ = 1362 / 1000 := div_mul_cancel₀ _ hh₀.ne'
  have hkh₂ : k₂ * h₀ = 1363 / 1000 := div_mul_cancel₀ _ hh₀.ne'
  obtain ⟨⟨ht_lo1, ht_hi1⟩, ⟨ht_lo2, ht_hi2⟩⟩ := tanh_at_thresholds_bounds
  have hω₂_neg : omega2Eff g h₀ k₁ (stokesD0Stokes (Real.tanh (k₁ * h₀))) < 0 := by
    rw [omega2Eff_reduced_eq hg hk₁ hh₀, hkh₁, stokesD0Stokes_apply]
    have hbd := (bf_dimless_sign_bounds (1362 / 1000) _ _ _ 8 (by norm_num) (by norm_num)
      (by norm_num) ht_lo1 ht_hi1 (by norm_num) (by norm_num)).1
    exact mul_neg_of_pos_of_neg (div_pos (pow_pos hk₁ 2) hh₀) (lt_of_le_of_lt hbd (by norm_num))
  have hω₂_pos : 0 < omega2Eff g h₀ k₂ (stokesD0Stokes (Real.tanh (k₂ * h₀))) := by
    rw [omega2Eff_reduced_eq hg hk₂ hh₀, hkh₂, stokesD0Stokes_apply]
    have hbd := (bf_dimless_sign_bounds (1363 / 1000) _ _ _ 8 (by norm_num) (by norm_num)
      (by norm_num) ht_lo2 ht_hi2 (by norm_num) (by norm_num)).2 (by norm_num)
    exact mul_pos (div_pos (pow_pos hk₂ 2) hh₀) (lt_of_lt_of_le (by norm_num) hbd)
  have hΥ₁ : 0 < upsilonSq g h₀ k₁ (linearFreq_secondDeriv g k₁ h₀)
      (stokesD0Stokes (Real.tanh (k₁ * h₀))) :=
    upsilonSq_apply .. ▸ mul_pos_of_neg_of_neg (linearFreq_secondDeriv_neg hg hk₁ hh₀) hω₂_neg
  have hΥ₂ : upsilonSq g h₀ k₂ (linearFreq_secondDeriv g k₂ h₀)
      (stokesD0Stokes (Real.tanh (k₂ * h₀))) < 0 :=
    upsilonSq_apply .. ▸ mul_neg_of_neg_of_pos (linearFreq_secondDeriv_neg hg hk₂ hh₀) hω₂_pos
  refine ⟨⟨hω₂_neg, hΥ₁⟩, ⟨hω₂_pos, hΥ₂⟩, ?_⟩
  let f : ℝ → ℝ := fun μ ↦ omega2Eff g h₀ (μ / h₀) (stokesD0Stokes (Real.tanh μ))
  have hfa : f (1362 / 1000) < 0 := by simpa [f, k₁, hkh₁] using hω₂_neg
  have hfb : 0 < f (1363 / 1000) := by simpa [f, k₂, hkh₂] using hω₂_pos
  obtain ⟨μ, hμ_mem, hμ_zero⟩ := intermediate_value_Icc (by norm_num)
    (continuousOn_omega2Eff_Icc hg hh₀) ⟨hfa.le, hfb.le⟩
  have hne1 : μ ≠ 1362 / 1000 := fun heq ↦ by rw [heq] at hμ_zero; linarith
  have hne2 : μ ≠ 1363 / 1000 := fun heq ↦ by rw [heq] at hμ_zero; linarith
  have hω_z : omega2Eff g h₀ (μ / h₀) (stokesD0Stokes (Real.tanh (μ / h₀ * h₀))) = 0 := by
    rw [div_mul_cancel₀ _ hh₀.ne']; exact hμ_zero
  exact ⟨μ, ⟨lt_of_le_of_ne hμ_mem.1 hne1.symm, lt_of_le_of_ne hμ_mem.2 hne2⟩,
    hω_z, by rw [upsilonSq_apply, hω_z, mul_zero]⟩

/-- Erratum witness for printed `stokesD0` (`9 T₁³` at `(\ref{D0-def})`): at `k h₀ = 1.363`,
`omega2Eff < 0` and `upsilonSq > 0`. -/
theorem BF_threshold_printed_D0_tex_erratum {g h₀ : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) :
    let k₂ := (1363 / 1000 : ℝ) / h₀
    omega2Eff g h₀ k₂ (stokesD0 (Real.tanh (k₂ * h₀))) < 0 ∧
      0 < upsilonSq g h₀ k₂ (linearFreq_secondDeriv g k₂ h₀)
        (stokesD0 (Real.tanh (k₂ * h₀))) := by
  dsimp only; set k₂ := (1363 / 1000 : ℝ) / h₀
  have hk₂ : 0 < k₂ := div_pos (by norm_num) hh₀
  have hkh₂ : k₂ * h₀ = 1363 / 1000 := div_mul_cancel₀ _ hh₀.ne'
  obtain ⟨_, ⟨ht_lo, ht_hi⟩⟩ := tanh_at_thresholds_bounds
  have hω₂_neg : omega2Eff g h₀ k₂ (stokesD0 (Real.tanh (k₂ * h₀))) < 0 := by
    rw [omega2Eff_reduced_eq hg hk₂ hh₀, hkh₂, stokesD0_apply]
    have hbd := (bf_dimless_sign_bounds (1363 / 1000) _ _ _ 9 (by norm_num) (by norm_num)
      (by norm_num) ht_lo ht_hi (by norm_num) (by norm_num)).1
    exact mul_neg_of_pos_of_neg (div_pos (pow_pos hk₂ 2) hh₀) (lt_of_le_of_lt hbd (by norm_num))
  exact ⟨hω₂_neg,
    upsilonSq_apply .. ▸ mul_pos_of_neg_of_neg (linearFreq_secondDeriv_neg hg hk₂ hh₀) hω₂_neg⟩

/-! ### 6. Linearized Eigenvalues and Figure `BF-eigs.pdf` -/

/-- Spectral eigenvalue `λ = -i C α` (`(\ref{lambda-def})`, line 1071). -/
def spectralEigenvalue (C α : ℂ) : ℂ := -Complex.I * C * α

theorem spectralEigenvalue_def : spectralEigenvalue = fun C α ↦ -Complex.I * C * α :=
  funext fun C ↦ funext fun α ↦ spectralEigenvalue.eq_1 C α

@[simp] theorem spectralEigenvalue_apply (C α : ℂ) :
    spectralEigenvalue C α = -Complex.I * C * α := spectralEigenvalue.eq_1 C α

/-- Equivalence between `(λ I + i α M) Uhat = 0` and `(M - C I) Uhat = 0` with `C = i λ / α`. -/
theorem spectral_matrix_det_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (l : ℂ) {α : ℂ} (hα : α ≠ 0) :
    (l • (1 : Matrix n n ℂ) + (Complex.I * α) • M.map Complex.ofReal).det =
      (Complex.I * α) ^ Fintype.card n *
        (M.map Complex.ofReal - (Complex.I * l / α) • (1 : Matrix n n ℂ)).det := by
  have hmat : l • (1 : Matrix n n ℂ) + (Complex.I * α) • M.map Complex.ofReal =
      (Complex.I * α) • (M.map Complex.ofReal - (Complex.I * l / α) • (1 : Matrix n n ℂ)) := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, mul_one, Matrix.map_apply]
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I; field_simp [hα]
      calc l + Complex.I * α * (M i i : ℂ)
          = Complex.I * (α * (M i i : ℂ)) - (Complex.I * Complex.I) * l := by rw [hII]; ring
        _ = Complex.I * (α * (M i i : ℂ) - l * Complex.I) := by ring
    · simp only [hij, ite_false, mul_zero, zero_add, sub_zero]
  rw [hmat, Matrix.det_smul]

/-- Classification of linearized eigenvalues `λ = -i C α` across the three panels of Figure
`\ref{fig_eigenvalues}` (`BF-eigs.pdf`): middle (`H = 0`), left (`Υ² > 0`), right (`Υ² < 0`). -/
theorem spectral_eigenvalues_fig_eigenvalues
    {g h₀ c_g ΥSq H α : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) (hH : 0 < H) (hα : α ≠ 0) :
    let outerP : ℂ := spectralEigenvalue (Real.sqrt (g * h₀) : ℂ) (α : ℂ)
    let outerM : ℂ := spectralEigenvalue (-Real.sqrt (g * h₀) : ℂ) (α : ℂ)
    let center : ℂ := spectralEigenvalue (c_g : ℂ) (α : ℂ)
    (outerP.re = 0 ∧ outerP.im = -Real.sqrt (g * h₀) * α ∧
      outerM.re = 0 ∧ outerM.im = Real.sqrt (g * h₀) * α ∧
      outerP ≠ outerM ∧
      center.re = 0 ∧ center.im = -c_g * α) ∧
    (0 < ΥSq →
      let innerP : ℂ := spectralEigenvalue ((c_g + Real.sqrt (ΥSq * H) : ℝ) : ℂ) (α : ℂ)
      let innerM : ℂ := spectralEigenvalue ((c_g - Real.sqrt (ΥSq * H) : ℝ) : ℂ) (α : ℂ)
      innerP.re = 0 ∧ innerM.re = 0 ∧ innerP ≠ innerM ∧
        innerP.im = -(c_g + Real.sqrt (ΥSq * H)) * α ∧
        innerM.im = -(c_g - Real.sqrt (ΥSq * H)) * α) ∧
    (ΥSq < 0 →
      let σ : ℝ := Real.sqrt (-ΥSq * H)
      let cPlus : ℂ := (c_g : ℂ) + Complex.I * (σ : ℂ)
      let cMinus : ℂ := (c_g : ℂ) - Complex.I * (σ : ℂ)
      let lamP : ℂ := spectralEigenvalue cPlus (α : ℂ)
      let lamM : ℂ := spectralEigenvalue cMinus (α : ℂ)
      lamP.re = α * σ ∧ lamM.re = -(α * σ) ∧ lamP.im = -c_g * α ∧ lamM.im = -c_g * α ∧
        lamP.re ≠ 0 ∧ lamM.re ≠ 0 ∧ lamP.re = -lamM.re) := by
  have hreal : ∀ r s : ℝ,
      (spectralEigenvalue ((r : ℂ) + Complex.I * (s : ℂ)) (α : ℂ)).re = α * s ∧
      (spectralEigenvalue ((r : ℂ) + Complex.I * (s : ℂ)) (α : ℂ)).im = -r * α := fun r s ↦ by
    simp only [spectralEigenvalue_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    constructor <;> ring
  have hr0 : ∀ r : ℝ,
      (spectralEigenvalue (r : ℂ) (α : ℂ)).re = 0 ∧
      (spectralEigenvalue (r : ℂ) (α : ℂ)).im = -r * α := fun r ↦ by
    have h := hreal r 0; simp only [Complex.ofReal_zero, mul_zero, add_zero] at h; exact h
  have houterM : (spectralEigenvalue (-↑√(g * h₀)) (α : ℂ)).re = 0 ∧
      (spectralEigenvalue (-↑√(g * h₀)) (α : ℂ)).im = Real.sqrt (g * h₀) * α := by
    have h := hr0 (-Real.sqrt (g * h₀)); simp only [Complex.ofReal_neg, neg_neg] at h; exact h
  have houter_ne :
      spectralEigenvalue (Real.sqrt (g * h₀) : ℂ) (α : ℂ) ≠
        spectralEigenvalue (-Real.sqrt (g * h₀) : ℂ) (α : ℂ) := by
    intro heq
    have him := congrArg Complex.im heq
    rw [(hr0 (Real.sqrt (g * h₀))).2, houterM.2] at him
    have hsq_pos : 0 < Real.sqrt (g * h₀) := Real.sqrt_pos.mpr (mul_pos hg hh₀)
    rcases mul_eq_zero.mp (by linarith : 2 * Real.sqrt (g * h₀) * α = 0) with h2s | hα0
    · linarith
    · exact hα hα0
  refine ⟨⟨(hr0 _).1, (hr0 _).2, houterM.1, houterM.2, houter_ne, (hr0 _).1, (hr0 _).2⟩, ?_, ?_⟩
  · intro hΥ
    have hsq_pos : 0 < Real.sqrt (ΥSq * H) := Real.sqrt_pos.mpr (mul_pos hΥ hH)
    refine ⟨(hr0 _).1, (hr0 _).1, fun heq ↦ ?_, (hr0 _).2, (hr0 _).2⟩
    have him := congrArg Complex.im heq
    rw [(hr0 (c_g + Real.sqrt (ΥSq * H))).2, (hr0 (c_g - Real.sqrt (ΥSq * H))).2] at him
    rcases mul_eq_zero.mp (by linarith : 2 * Real.sqrt (ΥSq * H) * α = 0) with h2s | hα0 <;>
      [linarith; exact hα hα0]
  · intro hΥ
    set σ : ℝ := Real.sqrt (-ΥSq * H)
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos (neg_pos.mpr hΥ) hH)
    have hsub : (c_g : ℂ) - Complex.I * (σ : ℂ) = (c_g : ℂ) + Complex.I * ((-σ : ℝ) : ℂ) := by
      push_cast; ring
    obtain ⟨hreP, himP⟩ := hreal c_g σ; obtain ⟨hreM, himM⟩ := hreal c_g (-σ)
    rw [← hsub] at hreM himM; have hne_re : α * σ ≠ 0 := mul_ne_zero hα hσ_pos.ne'; dsimp only
    exact ⟨hreP, by linarith, himP, himM, by rw [hreP]; exact hne_re,
      fun h0 ↦ hne_re (by linarith [h0, hreM]), by linarith⟩

/-- Unconditional non-vacuity witness at `g = 1, h₀ = 1` across `k = 1.362` and `k = 1.363`. -/
theorem characteristics_nonvacuity_witness :
    let g : ℝ := 1; let h₀ : ℝ := 1
    let k₁ : ℝ := 1362 / 1000; let k₂ : ℝ := 1363 / 1000
    0 < g ∧ 0 < h₀ ∧ 0 < k₁ ∧ 0 < k₂ ∧
      0 < linearFreqDeriv g k₁ h₀ ∧ linearFreqDeriv g k₁ h₀ ^ 2 < g * h₀ ∧
      linearFreq_secondDeriv g k₁ h₀ < 0 ∧ linearFreq_secondDeriv g k₂ h₀ < 0 ∧
      0 < upsilonSq g h₀ k₁ (linearFreq_secondDeriv g k₁ h₀)
        (stokesD0Stokes (Real.tanh (k₁ * h₀))) ∧
      upsilonSq g h₀ k₂ (linearFreq_secondDeriv g k₂ h₀)
        (stokesD0Stokes (Real.tanh (k₂ * h₀))) < 0 := by
  have hbf := BF_threshold_classical (g := 1) (h₀ := 1) one_pos one_pos
  simp only [div_one] at hbf
  exact ⟨one_pos, one_pos, by norm_num, by norm_num,
    linearFreqDeriv_pos one_pos (by norm_num) one_pos,
    linearFreqDeriv_sq_lt_gh one_pos (by norm_num) one_pos,
    linearFreq_secondDeriv_neg one_pos (by norm_num) one_pos,
    linearFreq_secondDeriv_neg one_pos (by norm_num) one_pos, hbf.1.2, hbf.2.1.2⟩

end

end Papers.arxiv_2203_04033
