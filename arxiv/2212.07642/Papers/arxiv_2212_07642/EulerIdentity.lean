module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Baranzini, Ivan Beschastnyi, "Morse
   index and determinant of block Jacobi matrices via optimal control", arXiv:2212.07642v1,
   https://arxiv.org/abs/2212.07642. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2212_07642.Defs
public import Papers.arxiv_2212_07642.DeterminantFormula
public import Papers.arxiv_2212_07642.Toeplitz
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generalized Euler--Agrachev Identity (`arXiv:2212.07642v1`, Section 5.2)

This module formalizes Section 5.2 and Equation `(2)` of Stefano Baranzini and Ivan Beschastnyi,
*Morse index and determinant of block Jacobi matrices via optimal control* (`arXiv:2212.07642v1`),
under standard Lean axioms:

- Discretized LQR and Toeplitz matrices `eulerLQR`, `eulerToeplitz`,
  `det_eulerLQR_jacobiMatrix_eq_eulerToeplitz`.
- Determinant ratio limit via Binet's formula `tendsto_eulerToeplitz_det_ratio_binet`.
- Eigenvalue product ratio `eulerToeplitz_det_ratio_eq_prod`, tail estimate `(26)`
  (`eulerToeplitz_sin_sq_upper_bound`, `eulerToeplitz_tail_estimate`), and infinite product limit
  `tendsto_eulerToeplitz_det_ratio_prod`.
- Generalized Euler--Agrachev identity `(2)` (`generalized_euler_identity`,
  `tprod_generalized_euler_identity`, `tendsto_generalized_euler_partial_prod`) and the classical
  Euler sine product (`classical_euler_sine_product`, `tprod_classical_euler_sine_product`).
-/

public section

namespace Papers.arxiv_2212_07642

open Matrix Finset Filter Topology

noncomputable section

private theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, f j = ∏ j ∈ Finset.range n, f (j + 1) := by
  symm
  exact Finset.prod_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

private theorem prod_Icc_reverse {M : Type*} [CommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 N, f j = ∏ j ∈ Finset.Icc 1 N, f (N + 1 - j) :=
  Finset.prod_bij (fun j _ ↦ N + 1 - j)
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      exact ⟨N + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; rw [show N + 1 - (N + 1 - j) = j by omega])

/-! ### 3. Discretized LQR and Toeplitz matrices $\hat{T}_\varepsilon(a, b, N)$ (Section 5.2) -/

/-- Off-diagonal parameter $r = -(a + N)$ of $\hat{T}_\varepsilon(a, b, N)$ (line 961). -/
def eulerToeplitzR (a : ℝ) (N : ℕ) : ℝ := -(a + (N : ℝ))

theorem eulerToeplitzR_def (a : ℝ) (N : ℕ) : eulerToeplitzR a N = -(a + (N : ℝ)) := by rfl

/-- Diagonal parameter $s_\varepsilon = N + N(1 + a/N)^2 - \varepsilon (a^2 + b^2)/N$ (line 961). -/
def eulerToeplitzS (eps a b : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) + (N : ℝ) * (1 + a / (N : ℝ)) ^ 2 - eps * (a ^ 2 + b ^ 2) / (N : ℝ)

theorem eulerToeplitzS_def (eps a b : ℝ) (N : ℕ) :
    eulerToeplitzS eps a b N =
      (N : ℝ) + (N : ℝ) * (1 + a / (N : ℝ)) ^ 2 - eps * (a ^ 2 + b ^ 2) / (N : ℝ) := by rfl

/-- Discretized Toeplitz matrix $\hat{T}_\varepsilon(a, b, N) = T_N(s_\varepsilon, r)$
(Section 5.2, line 963). -/
def eulerToeplitz (eps a b : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  tridiagonalToeplitz N (eulerToeplitzS eps a b N) (eulerToeplitzR a N)

theorem eulerToeplitz_def (eps a b : ℝ) (N : ℕ) :
    eulerToeplitz eps a b N =
      tridiagonalToeplitz N (eulerToeplitzS eps a b N) (eulerToeplitzR a N) := by rfl

/-- Discretized 1D LQR problem with $A_k = a/N$, $B_k = N^{-1/2}$, $Q_k = \varepsilon(a^2+b^2)/N$
(Section 5.2, lines 955--958). -/
def eulerLQR (eps a b : ℝ) (N : ℕ) : LQRSystem 1 where
  A _ := (a / (N : ℝ)) • 1
  B _ := (Real.sqrt (N : ℝ))⁻¹ • 1
  Q _ := (eps * (a ^ 2 + b ^ 2) / (N : ℝ)) • 1

theorem eulerLQR_GammaInv (eps a b : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (eulerLQR eps a b N).GammaInv k = (N : ℝ) • 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hBinv : ((eulerLQR eps a b N).B k)⁻¹ = (Real.sqrt (N : ℝ)) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [eulerLQR, hsqrt_ne]
  rw [LQRSystem.GammaInv_def, hBinv]
  ext i j; fin_cases i; fin_cases j; simp [Real.mul_self_sqrt (le_of_lt hNpos)]

theorem eulerLQR_jacobiS (eps a b : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    (eulerLQR eps a b N).jacobiS 1 k = (eulerToeplitzS eps a b N) • 1 := by
  rw [LQRSystem.jacobiS_def, LQRSystem.propagator_succ_right,
    eulerLQR_GammaInv eps a b hN, eulerLQR_GammaInv eps a b hN, eulerToeplitzS_def]
  ext i j; fin_cases i; fin_cases j; simp [eulerLQR, Matrix.mul_apply]; ring

theorem eulerLQR_jacobiR (eps a b : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    (eulerLQR eps a b N).jacobiR k = (eulerToeplitzR a N) • 1 := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  rw [LQRSystem.jacobiR_def, LQRSystem.propagator_succ_right,
    eulerLQR_GammaInv eps a b hN, eulerToeplitzR_def]
  ext i j; fin_cases i; fin_cases j; simp [eulerLQR]; field_simp [hNne]; ring

/-- Identification of the Jacobi matrix determinant of `eulerLQR` with $\det \hat{T}_\varepsilon$
for $N \ge 1$ (Section 5.2, lines 959--963). -/
theorem det_eulerLQR_jacobiMatrix_eq_eulerToeplitz (eps a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ((eulerLQR eps a b N).jacobiMatrix N 1).det = (eulerToeplitz eps a b N).det := by
  rw [eulerToeplitz_def, det_tridiagonalToeplitz_eq_det_blockJacobiMatrix,
    LQRSystem.jacobiMatrix_def]
  congr 1; ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blockJacobiMatrix_apply, eulerLQR_jacobiS eps a b hN, eulerLQR_jacobiR eps a b hN]

/-! ### 4. Determinant ratio limit via Binet formula `(25)` (Section 5.2, lines 971--1007) -/

private theorem tendsto_inv_natCast_complex :
    Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹) atTop (nhds 0) := by
  have h : Tendsto (fun N : ℕ ↦ ((((N : ℝ))⁻¹ : ℝ) : ℂ)) atTop (nhds ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa using h

private theorem tendsto_one_add_pow_succ_exp {w : ℕ → ℂ} {z : ℂ}
    (hw : Tendsto (fun N : ℕ ↦ (N : ℂ) * w N) atTop (nhds z)) :
    Tendsto (fun N : ℕ ↦ (1 + w N) ^ (N + 1)) atTop (nhds (Complex.exp z)) := by
  have hw0 : Tendsto w atTop (nhds 0) := by
    have hmul : Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ * ((N : ℂ) * w N)) atTop (nhds 0) := by
      simpa using tendsto_inv_natCast_complex.mul hw
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hNne]
  have hnorm0 : Tendsto (fun N : ℕ ↦ ‖w N‖) atTop (nhds 0) := by simpa using hw0.norm
  have hsmall : ∀ᶠ N in atTop, ‖w N‖ ≤ 1 / 2 :=
    hnorm0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hN1w : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) * w N) atTop (nhds z) := by
    have h : Tendsto (fun N : ℕ ↦ (N : ℂ) * w N + w N) atTop (nhds z) := by simpa using hw.add hw0
    exact h.congr fun N ↦ by push_cast; ring
  have hratio : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) / (N : ℝ))) atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) + ((N : ℝ))⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
  have hdiff0 : Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) * Complex.log (1 + w N) - ((N + 1 : ℕ) : ℂ) * w N)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) / (N : ℝ)) * ((N : ℝ) * ‖w N‖) * ‖w N‖)
        atTop (nhds 0) := by
      have h : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) / (N : ℝ)) * ‖(N : ℂ) * w N‖ * ‖w N‖)
          atTop (nhds 0) := by simpa using (hratio.mul hw.norm).mul hnorm0
      exact h.congr fun N ↦ by rw [norm_mul, Complex.norm_natCast]
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hsmall, eventually_ge_atTop 1] with N hle hN
    have hlog := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hle (by norm_num))
    have hinv2 : (1 - ‖w N‖)⁻¹ / 2 ≤ 1 := by
      have : (1 - ‖w N‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hlog2 : ‖Complex.log (1 + w N) - w N‖ ≤ ‖w N‖ ^ 2 := by
      calc ‖Complex.log (1 + w N) - w N‖
          ≤ ‖w N‖ ^ 2 * ((1 - ‖w N‖)⁻¹ / 2) := by simpa [mul_div_assoc] using hlog
        _ ≤ ‖w N‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hinv2 (sq_nonneg _)
        _ = ‖w N‖ ^ 2 := mul_one _
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [Real.norm_of_nonneg (norm_nonneg _), ← mul_sub, norm_mul, Complex.norm_natCast]
    calc ((N + 1 : ℕ) : ℝ) * ‖Complex.log (1 + w N) - w N‖
        ≤ ((N + 1 : ℕ) : ℝ) * ‖w N‖ ^ 2 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = ((N + 1 : ℝ) / (N : ℝ)) * ((N : ℝ) * ‖w N‖) * ‖w N‖ := by
          push_cast; field_simp [ne_of_gt hNpos]
  have harg : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) * Complex.log (1 + w N)) atTop (nhds z) := by
    have h : Tendsto (fun N : ℕ ↦
        (((N + 1 : ℕ) : ℂ) * Complex.log (1 + w N) - ((N + 1 : ℕ) : ℂ) * w N) +
        ((N + 1 : ℕ) : ℂ) * w N) atTop (nhds z) := by simpa using hdiff0.add hN1w
    exact h.congr fun N ↦ by ring
  refine (Complex.continuous_exp.continuousAt.tendsto.comp harg).congr' ?_
  filter_upwards [hsmall] with N hle
  have h1w : 1 + w N ≠ 0 := fun h0 ↦ by
    have : w N = -1 := eq_neg_of_add_eq_zero_right h0
    rw [this, norm_neg, norm_one] at hle; norm_num at hle
  change Complex.exp (((N + 1 : ℕ) : ℂ) * Complex.log (1 + w N)) = (1 + w N) ^ (N + 1)
  rw [Complex.exp_nat_mul, Complex.exp_log h1w]

private theorem eulerToeplitzS_zero_eq (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    eulerToeplitzS 0 a b N = 2 * ((N : ℝ) + a) + a ^ 2 / (N : ℝ) := by
  rw [eulerToeplitzS_def]; field_simp [show (N : ℝ) ≠ 0 by positivity]; ring

private theorem eulerToeplitzS_one_eq (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    eulerToeplitzS 1 a b N = 2 * ((N : ℝ) + a) - b ^ 2 / (N : ℝ) := by
  rw [eulerToeplitzS_def]; field_simp [show (N : ℝ) ≠ 0 by positivity]; ring

private theorem eulerToeplitz_disc_zero (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    eulerToeplitzS 0 a b N ^ 2 - 4 * eulerToeplitzR a N ^ 2 =
      4 * a ^ 2 + 4 * a ^ 3 / (N : ℝ) + a ^ 4 / (N : ℝ) ^ 2 := by
  rw [eulerToeplitzS_zero_eq a b hN, eulerToeplitzR_def]
  field_simp [show (N : ℝ) ≠ 0 by positivity]; ring

private theorem eulerToeplitz_disc_one (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    eulerToeplitzS 1 a b N ^ 2 - 4 * eulerToeplitzR a N ^ 2 =
      -(4 * b ^ 2 + 4 * a * b ^ 2 / (N : ℝ) - b ^ 4 / (N : ℝ) ^ 2) := by
  rw [eulerToeplitzS_one_eq a b hN, eulerToeplitzR_def]
  field_simp [show (N : ℝ) ≠ 0 by positivity]; ring

/-- **Determinant ratio limit via the Binet formula `(25)`** (Section 5.2, lines 971--1007):
for $a > 0$ and $b > 0$,
$\lim_{N \to \infty} \frac{\det \hat{T}_1(a, b, N)}{\det \hat{T}_0(a, b, N)} =
\frac{a \sin b}{b \sinh a}$. -/
theorem tendsto_eulerToeplitz_det_ratio_binet {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ (eulerToeplitz 1 a b N).det / (eulerToeplitz 0 a b N).det)
      atTop (nhds (a * Real.sin b / (b * Real.sinh a))) := by
  let Δ₀ : ℕ → ℝ := fun N ↦ eulerToeplitzS 0 a b N ^ 2 - 4 * eulerToeplitzR a N ^ 2
  let Δ₁ : ℕ → ℝ := fun N ↦ eulerToeplitzS 1 a b N ^ 2 - 4 * eulerToeplitzR a N ^ 2
  have hinvR : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hΔ₀_lim : Tendsto Δ₀ atTop (nhds (4 * a ^ 2)) := by
    have h : Tendsto (fun N : ℕ ↦ 4 * a ^ 2 + 4 * a ^ 3 * ((N : ℝ))⁻¹ +
        a ^ 4 * (((N : ℝ))⁻¹) ^ 2) atTop (nhds (4 * a ^ 2)) := by
      simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinvR)).add
        (tendsto_const_nhds.mul (hinvR.pow 2)))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp [Δ₀]; rw [eulerToeplitz_disc_zero a b hN, div_eq_mul_inv, div_eq_mul_inv, inv_pow]
  have hΔ₁_lim : Tendsto Δ₁ atTop (nhds (-(4 * b ^ 2))) := by
    have h : Tendsto (fun N : ℕ ↦ -(4 * b ^ 2 + 4 * a * b ^ 2 * ((N : ℝ))⁻¹ -
        b ^ 4 * (((N : ℝ))⁻¹) ^ 2)) atTop (nhds (-(4 * b ^ 2))) := by
      simpa using (((tendsto_const_nhds.add (tendsto_const_nhds.mul hinvR)).sub
        (tendsto_const_nhds.mul (hinvR.pow 2))).neg)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp [Δ₁]; rw [eulerToeplitz_disc_one a b hN, div_eq_mul_inv, div_eq_mul_inv, inv_pow]
  have hΔ₀_pos : ∀ᶠ N in atTop, 0 < Δ₀ N := hΔ₀_lim.eventually (lt_mem_nhds (by positivity))
  have hΔ₁_neg : ∀ᶠ N in atTop, Δ₁ N < 0 :=
    hΔ₁_lim.eventually (gt_mem_nhds (by nlinarith [sq_pos_of_pos hb]))
  have hcsqrt₀ : Tendsto (fun N : ℕ ↦ csqrt (Δ₀ N)) atTop (nhds ((2 * a : ℝ) : ℂ)) := by
    have hreal : Tendsto (fun N : ℕ ↦ Real.sqrt (Δ₀ N)) atTop (nhds (2 * a)) := by
      rw [← show Real.sqrt (4 * a ^ 2) = 2 * a by
        rw [show (4 * a ^ 2 : ℝ) = (2 * a) ^ 2 by ring, Real.sqrt_sq (by linarith)]]
      exact (Real.continuous_sqrt.tendsto _).comp hΔ₀_lim
    refine ((Complex.continuous_ofReal.tendsto _).comp hreal).congr' ?_
    filter_upwards [hΔ₀_pos] with N hpos; exact (csqrt_of_nonneg (le_of_lt hpos)).symm
  have hcsqrt₁ : Tendsto (fun N : ℕ ↦ csqrt (Δ₁ N)) atTop
      (nhds (Complex.I * ((2 * b : ℝ) : ℂ))) := by
    have hreal : Tendsto (fun N : ℕ ↦ Real.sqrt (-(Δ₁ N))) atTop (nhds (2 * b)) := by
      rw [← show Real.sqrt (4 * b ^ 2) = 2 * b by
        rw [show (4 * b ^ 2 : ℝ) = (2 * b) ^ 2 by ring, Real.sqrt_sq (by linarith)]]
      exact (Real.continuous_sqrt.tendsto _).comp (by simpa using hΔ₁_lim.neg)
    refine (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hreal)).congr' ?_
    filter_upwards [hΔ₁_neg] with N hneg; exact (csqrt_of_neg hneg).symm
  have hNa : Tendsto (fun N : ℕ ↦ ((N : ℂ) / ((N : ℂ) + (a : ℂ)))) atTop (nhds 1) := by
    have h1a : Tendsto (fun N : ℕ ↦ (1 : ℝ) + a * ((N : ℝ))⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := a)).mul hinvR)
    have hR : Tendsto (fun N : ℕ ↦ (1 + a * ((N : ℝ))⁻¹)⁻¹) atTop (nhds 1) := by
      simpa using h1a.inv₀ one_ne_zero
    refine ((Complex.continuous_ofReal.tendsto _).comp hR).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hNapos : (0 : ℝ) < (N : ℝ) + a := by linarith
    have heqR : (1 + a * ((N : ℝ))⁻¹)⁻¹ = (N : ℝ) / ((N : ℝ) + a) := by
      field_simp [ne_of_gt hNpos, ne_of_gt hNapos]
    change (((1 + a * ((N : ℝ))⁻¹)⁻¹ : ℝ) : ℂ) = _
    rw [heqR]; push_cast; rfl
  have hinvNa : Tendsto (fun N : ℕ ↦ (1 : ℂ) / ((N : ℂ) + (a : ℂ))) atTop (nhds 0) := by
    have hmul : Tendsto (fun N : ℕ ↦ ((N : ℂ))⁻¹ * ((N : ℂ) / ((N : ℂ) + (a : ℂ))))
        atTop (nhds 0) := by simpa using tendsto_inv_natCast_complex.mul hNa
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
  have hpow_root : ∀ (eps c : ℝ) (sgn L : ℂ),
      (∀ N, 1 ≤ N → eulerToeplitzS eps a b N = 2 * ((N : ℝ) + a) + c / (N : ℝ)) →
      Tendsto (fun N : ℕ ↦ sgn * csqrt (eulerToeplitzS eps a b N ^ 2 - 4 * eulerToeplitzR a N ^ 2))
        atTop (nhds (2 * L)) →
      Tendsto (fun N : ℕ ↦
        ((-(eulerToeplitzS eps a b N : ℂ) -
          sgn * csqrt (eulerToeplitzS eps a b N ^ 2 - 4 * eulerToeplitzR a N ^ 2)) /
          (2 * (eulerToeplitzR a N : ℂ))) ^ (N + 1))
        atTop (nhds (Complex.exp L)) := by
    intro eps c sgn L hs hlim
    let w : ℕ → ℂ := fun N ↦
      (-(eulerToeplitzS eps a b N : ℂ) -
        sgn * csqrt (eulerToeplitzS eps a b N ^ 2 - 4 * eulerToeplitzR a N ^ 2)) /
        (2 * (eulerToeplitzR a N : ℂ)) - 1
    have hNw : Tendsto (fun N : ℕ ↦ (N : ℂ) * w N) atTop (nhds L) := by
      have h1 : Tendsto (fun N : ℕ ↦
          ((c : ℂ) / 2) * (1 / ((N : ℂ) + (a : ℂ))) +
          ((N : ℂ) / ((N : ℂ) + (a : ℂ))) *
            (sgn * csqrt (eulerToeplitzS eps a b N ^ 2 - 4 * eulerToeplitzR a N ^ 2) / 2))
          atTop (nhds L) := by
        simpa [show ((c : ℂ) / 2) * 0 + 1 * (2 * L / 2) = L by ring] using
          (tendsto_const_nhds.mul hinvNa).add (hNa.mul (hlim.div_const 2))
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNane : (N : ℂ) + (a : ℂ) ≠ 0 := by
        have : (0 : ℝ) < (N : ℝ) + a := by positivity
        exact_mod_cast ne_of_gt this
      have hsC : (eulerToeplitzS eps a b N : ℂ) = 2 * ((N : ℂ) + (a : ℂ)) + (c : ℂ) / (N : ℂ) := by
        rw [hs N hN]; push_cast; rfl
      have hrC : (eulerToeplitzR a N : ℂ) = -((N : ℂ) + (a : ℂ)) := by
        rw [eulerToeplitzR_def]; push_cast; ring
      dsimp [w]; rw [hsC, hrC]; field_simp [hNne, hNane]; ring
    exact (tendsto_one_add_pow_succ_exp hNw).congr fun N ↦ by dsimp [w]; ring_nf
  have hμ₁_plus : Tendsto (fun N : ℕ ↦
      toeplitzMuPlus (eulerToeplitzS 1 a b N) (eulerToeplitzR a N) ^ (N + 1))
      atTop (nhds (Complex.exp (-Complex.I * (b : ℂ)))) :=
    (hpow_root 1 (-(b ^ 2)) (-1) (-Complex.I * (b : ℂ))
      (fun N hN ↦ by rw [eulerToeplitzS_one_eq a b hN]; ring)
      (by simpa [mul_assoc, neg_mul, mul_comm, mul_left_comm] using hcsqrt₁.neg)).congr
      fun N ↦ by rw [toeplitzMuPlus_def]; ring_nf
  have hμ₁_minus : Tendsto (fun N : ℕ ↦
      toeplitzMuMinus (eulerToeplitzS 1 a b N) (eulerToeplitzR a N) ^ (N + 1))
      atTop (nhds (Complex.exp (Complex.I * (b : ℂ)))) :=
    (hpow_root 1 (-(b ^ 2)) 1 (Complex.I * (b : ℂ))
      (fun N hN ↦ by rw [eulerToeplitzS_one_eq a b hN]; ring)
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hcsqrt₁)).congr
      fun N ↦ by rw [toeplitzMuMinus_def]; ring_nf
  have hμ₀_plus : Tendsto (fun N : ℕ ↦
      toeplitzMuPlus (eulerToeplitzS 0 a b N) (eulerToeplitzR a N) ^ (N + 1))
      atTop (nhds (Complex.exp (-(a : ℂ)))) :=
    (hpow_root 0 (a ^ 2) (-1) (-(a : ℂ)) (fun N hN ↦ eulerToeplitzS_zero_eq a b hN)
      (by simpa [neg_mul] using hcsqrt₀.neg)).congr fun N ↦ by rw [toeplitzMuPlus_def]; ring_nf
  have hμ₀_minus : Tendsto (fun N : ℕ ↦
      toeplitzMuMinus (eulerToeplitzS 0 a b N) (eulerToeplitzR a N) ^ (N + 1))
      atTop (nhds (Complex.exp (a : ℂ))) :=
    (hpow_root 0 (a ^ 2) 1 (a : ℂ) (fun N hN ↦ eulerToeplitzS_zero_eq a b hN)
      (by simpa using hcsqrt₀)).congr fun N ↦ by rw [toeplitzMuMinus_def]; ring_nf
  have hsinh_eq : Complex.exp (-(a : ℂ)) - Complex.exp (a : ℂ) = -2 * (Real.sinh a : ℂ) := by
    rw [Real.sinh_eq]; push_cast; ring
  have hden_ne : Complex.exp (-(a : ℂ)) - Complex.exp (a : ℂ) ≠ 0 := by
    rw [hsinh_eq]
    exact mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sinh_pos_iff.mpr ha)))
  have hlimC := (hcsqrt₀.div hcsqrt₁ (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (by linarith)))).mul
    ((hμ₁_plus.sub hμ₁_minus).div (hμ₀_plus.sub hμ₀_minus) hden_ne)
  have htarget :
      (((2 * a : ℝ) : ℂ) / (Complex.I * ((2 * b : ℝ) : ℂ))) *
        ((Complex.exp (-Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (b : ℂ))) /
         (Complex.exp (-(a : ℂ)) - Complex.exp (a : ℂ))) =
      ((a * Real.sin b / (b * Real.sinh a) : ℝ) : ℂ) := by
    have hsin : Complex.exp (-Complex.I * (b : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        -2 * Complex.I * (Real.sin b : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin,
        show -(b : ℂ) * Complex.I = -Complex.I * (b : ℂ) by ring,
        show (b : ℂ) * Complex.I = Complex.I * (b : ℂ) by ring]
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hsin, hsinh_eq]
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
    have hsinhC : (Real.sinh a : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sinh_pos_iff.mpr ha))
    push_cast; field_simp [Complex.I_ne_zero, hbC, hsinhC]
  rw [htarget] at hlimC
  have hlimC' : Tendsto
      (fun N : ℕ ↦ (((eulerToeplitz 1 a b N).det / (eulerToeplitz 0 a b N).det : ℝ) : ℂ))
      atTop (nhds ((a * Real.sin b / (b * Real.sinh a) : ℝ) : ℂ)) := by
    refine hlimC.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hΔ₀_pos, hΔ₁_neg] with N hN hpos₀ hneg₁
    have hr_ne : eulerToeplitzR a N ≠ 0 := by
      rw [eulerToeplitzR_def]; linarith [show (0 : ℝ) < (N : ℝ) by exact_mod_cast hN]
    have hrc : (eulerToeplitzR a N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    have hne₀ : toeplitzMuPlus (eulerToeplitzS 0 a b N) (eulerToeplitzR a N) ≠
        toeplitzMuMinus (eulerToeplitzS 0 a b N) (eulerToeplitzR a N) := by
      rw [ne_eq, toeplitzMuPlus_eq_toeplitzMuMinus_iff _ hr_ne]; dsimp [Δ₀] at hpos₀; linarith
    have hne₁ : toeplitzMuPlus (eulerToeplitzS 1 a b N) (eulerToeplitzR a N) ≠
        toeplitzMuMinus (eulerToeplitzS 1 a b N) (eulerToeplitzR a N) := by
      rw [ne_eq, toeplitzMuPlus_eq_toeplitzMuMinus_iff _ hr_ne]; dsimp [Δ₁] at hneg₁; linarith
    have hc₀_ne : csqrt (Δ₀ N) ≠ 0 := by rw [ne_eq, csqrt_eq_zero_iff]; exact ne_of_gt hpos₀
    have hc₁_ne : csqrt (Δ₁ N) ≠ 0 := by rw [ne_eq, csqrt_eq_zero_iff]; exact ne_of_lt hneg₁
    have hrpow_ne : (-(eulerToeplitzR a N : ℂ)) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr hrc)
    push_cast
    rw [eulerToeplitz_def, eulerToeplitz_def,
      det_tridiagonalToeplitz_binet N (eulerToeplitzS 1 a b N) hr_ne hne₁,
      det_tridiagonalToeplitz_binet N (eulerToeplitzS 0 a b N) hr_ne hne₀,
      toeplitzMuPlus_sub_toeplitzMuMinus _ hr_ne, toeplitzMuPlus_sub_toeplitzMuMinus _ hr_ne]
    dsimp [Δ₀, Δ₁]; field_simp [hrc, hc₀_ne, hc₁_ne, hrpow_ne]
  exact (Complex.continuous_re.tendsto _).comp hlimC'

/-! ### 5. Eigenvalue product ratio, tail estimate `(26)`, and infinite product limit -/

/-- Exact ratio identity (Section 5.2, line 1026): for $a > 0$ and $N \ge 1$,
$$\frac{\det \hat{T}_1(a, b, N)}{\det \hat{T}_0(a, b, N)} =
  \prod_{j=1}^N \left(1 -
    \frac{a^2 + b^2}{a^2 + 4(N^2 + aN)\sin^2 \frac{\pi j}{2(N+1)}}\right).$$ -/
theorem eulerToeplitz_det_ratio_eq_prod {a : ℝ} (ha : 0 < a) (b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (eulerToeplitz 1 a b N).det / (eulerToeplitz 0 a b N).det =
      ∏ j ∈ Finset.Icc 1 N,
        (1 - (a ^ 2 + b ^ 2) /
          (a ^ 2 + 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
            Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have habsR : |eulerToeplitzR a N| = a + (N : ℝ) := by
    rw [eulerToeplitzR_def, abs_neg, abs_of_pos (by linarith)]
  rw [eulerToeplitz_def, eulerToeplitz_def, det_tridiagonalToeplitz_eigenvalues,
    det_tridiagonalToeplitz_eigenvalues, habsR, ← Finset.prod_div_distrib]
  have hstep : ∀ j ∈ Finset.Icc 1 N,
      (eulerToeplitzS 1 a b N + 2 * (a + (N : ℝ)) *
        Real.cos (Real.pi * (j : ℝ) / ((N : ℝ) + 1))) /
      (eulerToeplitzS 0 a b N + 2 * (a + (N : ℝ)) *
        Real.cos (Real.pi * (j : ℝ) / ((N : ℝ) + 1))) =
      1 - (a ^ 2 + b ^ 2) /
        (a ^ 2 + 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
          Real.cos (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2) := by
    intro j _
    have hcos : Real.cos (Real.pi * (j : ℝ) / ((N : ℝ) + 1)) =
        2 * Real.cos (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 - 1 := by
      rw [show Real.pi * (j : ℝ) / ((N : ℝ) + 1) =
        2 * (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) by
          field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity], Real.cos_two_mul]
    have hden : eulerToeplitzS 0 a b N + 2 * (a + (N : ℝ)) *
        Real.cos (Real.pi * (j : ℝ) / ((N : ℝ) + 1)) =
        (a ^ 2 + 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
          Real.cos (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2) / (N : ℝ) := by
      rw [eulerToeplitzS_zero_eq a b hN, hcos]; field_simp [hNne]; ring
    have hnum : eulerToeplitzS 1 a b N + 2 * (a + (N : ℝ)) *
        Real.cos (Real.pi * (j : ℝ) / ((N : ℝ) + 1)) =
        (a ^ 2 + 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
          Real.cos (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 - (a ^ 2 + b ^ 2)) / (N : ℝ) := by
      rw [eulerToeplitzS_one_eq a b hN, hcos]; field_simp [hNne]; ring
    have hDpos : 0 < a ^ 2 + 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
        Real.cos (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 := by
      have : 0 ≤ 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
          Real.cos (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 := by positivity
      nlinarith [sq_pos_of_pos ha]
    rw [hnum, hden]; field_simp [hNne, ne_of_gt hDpos]
  rw [Finset.prod_congr rfl hstep, prod_Icc_reverse N]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  have hcast : ((N + 1 - j : ℕ) : ℝ) = (N : ℝ) + 1 - (j : ℝ) := by
    rw [Nat.cast_sub (by omega : j ≤ N + 1)]; push_cast; ring
  have harg : Real.pi * ((N + 1 - j : ℕ) : ℝ) / (2 * ((N : ℝ) + 1)) =
      Real.pi / 2 - Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1)) := by
    rw [hcast]; field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]
  rw [harg, Real.cos_pi_div_two_sub]

/-- Repaired upper inequality (repair of Section 5.2, line 1031): for $a \ge 0$, $N \ge 1$,
$j \ge 1$,
$\frac{4(N^2 + aN)}{(\pi j)^2} \sin^2 \frac{\pi j}{2(N+1)} \le 1 + \frac{(a - 2)N - 1}{(N+1)^2}$.
-/
theorem eulerToeplitz_sin_sq_upper_bound {a : ℝ} (ha : 0 ≤ a) {N j : ℕ}
    (hN : 1 ≤ N) (hj : 1 ≤ j) :
    4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) / (Real.pi * (j : ℝ)) ^ 2 *
      Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 ≤
      1 + ((a - 2) * (N : ℝ) - 1) / ((N : ℝ) + 1) ^ 2 := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hpij : (Real.pi * (j : ℝ)) ≠ 0 := mul_ne_zero Real.pi_ne_zero (ne_of_gt hjpos)
  have hsin_le : |Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1)))| ≤
      Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1)) := by
    have hnonneg : 0 ≤ Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1)) := by positivity
    simpa [abs_of_nonneg hnonneg] using
      Real.abs_sin_le_abs (x := Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1)))
  have hsq : Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 ≤
      (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))))])
      hsin_le
  have hmul := mul_le_mul_of_nonneg_left hsq
    (by positivity : 0 ≤ 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) / (Real.pi * (j : ℝ)) ^ 2)
  have hrhs : 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) / (Real.pi * (j : ℝ)) ^ 2 *
      (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 =
      1 + ((a - 2) * (N : ℝ) - 1) / ((N : ℝ) + 1) ^ 2 := by
    field_simp [hpij, show ((N : ℝ) + 1) ≠ 0 by positivity]; ring
  linarith

/-- Counterexample to the literal upper inequality printed in Section 5.2, line 1031 (which has an
extraneous factor of $4$ in the denominator of $\frac{(a - 2)N - 1}{4(N+1)^2}$): at $a = 20$,
$N = 1$, $j = 1$, the left-hand side is $\frac{42}{\pi^2} > \frac{42}{16} > \frac{33}{16}$. -/
theorem eulerToeplitz_sin_sq_printed_bound_counterexample :
    ¬ (4 * ((1 : ℝ) ^ 2 + 20 * (1 : ℝ)) / (Real.pi * (1 : ℝ)) ^ 2 *
        Real.sin (Real.pi * (1 : ℝ) / (2 * ((1 : ℝ) + 1))) ^ 2 ≤
        1 + ((20 - 2) * (1 : ℝ) - 1) / (4 * ((1 : ℝ) + 1) ^ 2)) := by
  have hsin : Real.sin (Real.pi * (1 : ℝ) / (2 * ((1 : ℝ) + 1))) ^ 2 = 1 / 2 := by
    rw [show Real.pi * (1 : ℝ) / (2 * ((1 : ℝ) + 1)) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hsin]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith
  have hgt : (42 / 16 : ℝ) <
      4 * ((1 : ℝ) ^ 2 + 20 * (1 : ℝ)) / (Real.pi * (1 : ℝ)) ^ 2 * (1 / 2) := by
    have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
    rw [show 4 * ((1 : ℝ) ^ 2 + 20 * (1 : ℝ)) / (Real.pi * (1 : ℝ)) ^ 2 * (1 / 2) =
        42 / Real.pi ^ 2 by ring, lt_div_iff₀ hpi2_pos]
    linarith
  linarith

private theorem tendsto_inv_natCast_add_one :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Equation `(26)`** (`\label{eq:estimate_tail}`, Section 5.2, line 1036):
for any $a > 0$, $b \in \mathbb{R}$, and $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such
that for all $N \ge N_0$ and all $j \ge 1$,
$$\frac{a^2 + b^2}{a^2 + 4(N^2 + aN)\sin^2 \frac{\pi j}{2(N+1)}} \ge
  \frac{a^2 + b^2}{a^2 + (1 + \varepsilon)(\pi j)^2}.$$ -/
theorem eulerToeplitz_tail_estimate {a : ℝ} (ha : 0 < a) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ j : ℕ, 1 ≤ j →
      (a ^ 2 + b ^ 2) / (a ^ 2 + (1 + ε) * (Real.pi * (j : ℝ)) ^ 2) ≤
        (a ^ 2 + b ^ 2) /
          (a ^ 2 + 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
            Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2) := by
  have hlim : Tendsto (fun N : ℕ ↦ ((a - 2) * (N : ℝ) - 1) / ((N : ℝ) + 1) ^ 2)
      atTop (nhds 0) := by
    have h : Tendsto (fun N : ℕ ↦
        (a - 2) * ((N : ℝ) + 1)⁻¹ - (a - 1) * (((N : ℝ) + 1)⁻¹) ^ 2) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul tendsto_inv_natCast_add_one).sub
        (tendsto_const_nhds.mul (tendsto_inv_natCast_add_one.pow 2))
    refine h.congr fun N ↦ ?_
    field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]; ring
  have hev : ∀ᶠ N : ℕ in atTop, ((a - 2) * (N : ℝ) - 1) / ((N : ℝ) + 1) ^ 2 ≤ ε :=
    hlim.eventually (ge_mem_nhds hε)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max N₁ 1, fun N hN j hj ↦ ?_⟩
  have hNge1 : 1 ≤ N := le_trans (le_max_right N₁ 1) hN
  have hbound : 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) / (Real.pi * (j : ℝ)) ^ 2 *
      Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 ≤ 1 + ε :=
    le_trans (eulerToeplitz_sin_sq_upper_bound (le_of_lt ha) hNge1 hj)
      (by linarith [hN₁ N (le_trans (le_max_left N₁ 1) hN)])
  have hpij2 : 0 < (Real.pi * (j : ℝ)) ^ 2 := by
    have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    positivity
  have hden_le : 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
      Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 ≤
      (1 + ε) * (Real.pi * (j : ℝ)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hpij2)
    have hcancel : 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) / (Real.pi * (j : ℝ)) ^ 2 *
        Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 * (Real.pi * (j : ℝ)) ^ 2 =
        4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
          Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 := by
      field_simp [ne_of_gt hpij2]
    linarith
  have hD1pos : 0 < a ^ 2 + 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
      Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 := by
    have : 0 ≤ 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
        Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 := by positivity
    nlinarith [sq_pos_of_pos ha]
  exact div_le_div_of_nonneg_left (by positivity) hD1pos (by linarith)

private theorem eulerToeplitz_sin_sq_lower_bound {a : ℝ} (ha : 0 ≤ a) {N j : ℕ}
    (hN : 1 ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    (j : ℝ) ^ 2 ≤
      4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
        Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 := by
  have harg_le : Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (j : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : j ≤ N + 1)
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin (by positivity) harg_le
  rw [show 2 / Real.pi * (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) =
    (j : ℝ) / ((N : ℝ) + 1) by field_simp [Real.pi_ne_zero, show ((N : ℝ) + 1) ≠ 0 by positivity]]
    at hsin
  have hsq := pow_le_pow_left₀ (by positivity) hsin 2
  have h4N : ((N : ℝ) + 1) ^ 2 ≤ 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  calc (j : ℝ) ^ 2
      = ((N : ℝ) + 1) ^ 2 * ((j : ℝ) / ((N : ℝ) + 1)) ^ 2 := by
          field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]
    _ ≤ (4 * ((N : ℝ) ^ 2 + a * (N : ℝ))) * ((j : ℝ) / ((N : ℝ) + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right h4N (by positivity)
    _ ≤ 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
          Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)

private theorem weierstrass_prod_one_sub_bounds {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) ∧ ∏ i ∈ s, (1 - x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hxa := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    obtain ⟨hlo, hhi⟩ := ih hxs
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - x i) :=
      Finset.prod_nonneg fun i hi ↦ by linarith [(hxs i hi).2]
    have hS0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi ↦ (hxs i hi).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨by nlinarith, by nlinarith⟩

private theorem abs_prod_one_sub_sub_one_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    |∏ i ∈ s, (1 - x i) - 1| ≤ ∑ i ∈ s, x i := by
  obtain ⟨hlo, hhi⟩ := weierstrass_prod_one_sub_bounds s x hx
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private theorem abs_mul_sub_lt {A Q T L tail ε : ℝ} (hε : 0 < ε) (hQ : |Q - L| < ε / 3)
    (hA : |A - Q| < ε / 3) (hT1 : |T| ≤ 1) (hT : |T - 1| ≤ tail)
    (htail : tail < ε / (3 * (|L| + ε / 3 + 1))) : |A * T - L| < ε := by
  have h1 : |A - Q| * |T| < ε / 3 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hT1) hA
  have hQb : |Q| ≤ |L| + ε / 3 + 1 := by linarith [abs_sub_abs_le_abs_sub Q L]
  have hpos : 0 < |L| + ε / 3 + 1 := by positivity
  have h2 : |Q| * |T - 1| < ε / 3 := by
    calc |Q| * |T - 1| ≤ (|L| + ε / 3 + 1) * |T - 1| :=
          mul_le_mul_of_nonneg_right hQb (abs_nonneg _)
      _ < (|L| + ε / 3 + 1) * (ε / (3 * (|L| + ε / 3 + 1))) :=
          mul_lt_mul_of_pos_left (lt_of_le_of_lt hT htail) hpos
      _ = ε / 3 := by field_simp [ne_of_gt hpos]
  rw [show A * T - L = (A - Q) * T + Q * (T - 1) + (Q - L) by ring]
  have htri1 := abs_add_le ((A - Q) * T + Q * (T - 1)) (Q - L)
  have htri2 := abs_add_le ((A - Q) * T) (Q * (T - 1))
  rw [abs_mul, abs_mul] at htri2
  linarith

private theorem tendsto_finset_prod_general {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem summable_euler_term (a b : ℝ) :
    Summable (fun j : ℕ ↦ (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * ((j : ℝ) + 1)) ^ 2)) := by
  have hbase : Summable (fun j : ℕ ↦ (a ^ 2 + b ^ 2) * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((Real.summable_nat_pow_inv.mpr (by norm_num)).comp_injective Nat.succ_injective).mul_left
      (a ^ 2 + b ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hbase
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
  have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  push_cast; rw [mul_pow]; nlinarith [sq_nonneg a, sq_nonneg ((j : ℝ) + 1)]

private theorem multipliable_generalized_euler (a b : ℝ) :
    Multipliable (fun j : ℕ ↦ 1 - (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * ((j : ℝ) + 1)) ^ 2)) := by
  simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable (summable_euler_term a b).neg

private theorem tendsto_euler_factor {a : ℝ} (ha : 0 < a) (b : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun N : ℕ ↦
      1 - (a ^ 2 + b ^ 2) /
        (a ^ 2 + 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
          Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2))
      atTop (nhds (1 - (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * (j : ℝ)) ^ 2))) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have harg0 : Tendsto (fun N : ℕ ↦ Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (Real.pi * (j : ℝ) / 2) * ((N : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := Real.pi * (j : ℝ) / 2)).mul tendsto_inv_natCast_add_one
    exact h1.congr fun N ↦ by field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]
  have hsinc : Tendsto (fun t : ℝ ↦ Real.sin t / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hsincN : Tendsto (fun N : ℕ ↦
      Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) /
        (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1)))) atTop (nhds 1) :=
    hsinc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg0
      (Filter.Eventually.of_forall fun N ↦
        div_ne_zero (mul_ne_zero Real.pi_ne_zero (ne_of_gt hjpos)) (by positivity)))
  have hcoef : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2 + a * (N : ℝ)) / ((N : ℝ) + 1) ^ 2)
      atTop (nhds 1) := by
    have h : Tendsto (fun N : ℕ ↦
        1 + (a - 2) * ((N : ℝ) + 1)⁻¹ - (a - 1) * (((N : ℝ) + 1)⁻¹) ^ 2) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_natCast_add_one)).sub
        (tendsto_const_nhds.mul (tendsto_inv_natCast_add_one.pow 2))
    exact h.congr fun N ↦ by field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity]; ring
  have hprod_sin : Tendsto (fun N : ℕ ↦
      4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
        Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2)
      atTop (nhds ((Real.pi * (j : ℝ)) ^ 2)) := by
    have h : Tendsto (fun N : ℕ ↦
        (((N : ℝ) ^ 2 + a * (N : ℝ)) / ((N : ℝ) + 1) ^ 2) * (Real.pi * (j : ℝ)) ^ 2 *
          (Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) /
            (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1)))) ^ 2)
        atTop (nhds ((Real.pi * (j : ℝ)) ^ 2)) := by
      simpa using (hcoef.mul tendsto_const_nhds).mul (hsincN.pow 2)
    exact h.congr fun N ↦ by
      field_simp [show ((N : ℝ) + 1) ≠ 0 by positivity,
        mul_ne_zero Real.pi_ne_zero (ne_of_gt hjpos)]; ring
  exact tendsto_const_nhds.sub
    (tendsto_const_nhds.div (tendsto_const_nhds.add hprod_sin) (by positivity))

/-- **Determinant ratio limit via eigenvalue product `(23)`** (Section 5.2, lines 1010--1052):
for $a > 0$ and any $b \in \mathbb{R}$,
$\lim_{N \to \infty} \frac{\det \hat{T}_1(a, b, N)}{\det \hat{T}_0(a, b, N)} =
\prod_{j=0}^\infty \left(1 - \frac{a^2 + b^2}{a^2 + (\pi (j + 1))^2}\right)$. -/
theorem tendsto_eulerToeplitz_det_ratio_prod {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun N : ℕ ↦ (eulerToeplitz 1 a b N).det / (eulerToeplitz 0 a b N).det)
      atTop (nhds (∏' j : ℕ, (1 - (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * ((j : ℝ) + 1)) ^ 2)))) := by
  let fInf : ℕ → ℝ := fun j ↦ 1 - (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * (j : ℝ)) ^ 2)
  let c : ℕ → ℕ → ℝ := fun N j ↦
    (a ^ 2 + b ^ 2) /
      (a ^ 2 + 4 * ((N : ℝ) ^ 2 + a * (N : ℝ)) *
        Real.sin (Real.pi * (j : ℝ) / (2 * ((N : ℝ) + 1))) ^ 2)
  let L : ℝ := ∏' j : ℕ, (1 - (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * ((j : ℝ) + 1)) ^ 2))
  have hQ_lim : Tendsto (fun M : ℕ ↦ ∏ j ∈ Finset.Icc 1 M, fInf j) atTop (nhds L) := by
    refine (multipliable_generalized_euler a b).hasProd.tendsto_prod_nat.congr fun M ↦ ?_
    rw [prod_Icc_one_eq_prod_range]
    exact Finset.prod_congr rfl fun _ _ ↦ by dsimp [fInf]; push_cast; rfl
  have hdom_sum : Summable (fun n : ℕ ↦ (a ^ 2 + b ^ 2) * ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num)).mul_left (a ^ 2 + b ^ 2)
  have htail_lim : Tendsto
      (fun M : ℕ ↦ ∑' k : ℕ, (a ^ 2 + b ^ 2) * (((M + 1 + k : ℕ) : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
    ((tendsto_sum_nat_add (fun n : ℕ ↦ (a ^ 2 + b ^ 2) * ((n : ℝ) ^ 2)⁻¹)).comp
      (tendsto_add_atTop_nat 1)).congr fun M ↦ tsum_congr fun k ↦ by congr 2; push_cast; ring
  rw [Metric.tendsto_atTop]; intro ε hε
  have hQ_ev : ∀ᶠ M in atTop, |∏ j ∈ Finset.Icc 1 M, fInf j - L| < ε / 3 := by
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hQ_lim) (ε / 3) (by linarith)
    exact Filter.eventually_atTop.mpr ⟨M₁, fun M hM ↦ by simpa [Real.dist_eq] using hM₁ M hM⟩
  have htail_ev : ∀ᶠ M in atTop,
      ∑' k : ℕ, (a ^ 2 + b ^ 2) * (((M + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ <
        ε / (3 * (|L| + ε / 3 + 1)) := htail_lim.eventually (gt_mem_nhds (by positivity))
  have hMsq_ev : ∀ᶠ M : ℕ in atTop, a ^ 2 + b ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (a ^ 2 + b ^ 2)
    exact Filter.eventually_atTop.mpr ⟨M₂, fun M hM ↦ by
      have : (M₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith⟩
  obtain ⟨M, hMQ, hMtail, hMsq, hM1⟩ :=
    (hQ_ev.and (htail_ev.and (hMsq_ev.and (eventually_ge_atTop 1)))).exists
  have hhead_lim : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.Icc 1 M, (1 - c N j))
      atTop (nhds (∏ j ∈ Finset.Icc 1 M, fInf j)) :=
    tendsto_finset_prod_general _ (fun j N ↦ 1 - c N j) fInf
      fun j hj ↦ tendsto_euler_factor ha b (Finset.mem_Icc.mp hj).1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hhead_lim) (ε / 3) (by linarith)
  refine ⟨max N₁ M, fun N hN ↦ ?_⟩
  have hNgeM : M ≤ N := le_trans (le_max_right N₁ M) hN
  have hNge1 : 1 ≤ N := le_trans hM1 hNgeM
  rw [Real.dist_eq, eulerToeplitz_det_ratio_eq_prod ha b hNge1]
  have hprod_split : ∏ j ∈ Finset.Icc 1 N, (1 - c N j) =
      (∏ j ∈ Finset.Icc 1 M, (1 - c N j)) * (∏ j ∈ Finset.Icc (M + 1) N, (1 - c N j)) := by
    rw [show Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega]
    exact Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [Finset.mem_Icc] at hj1 hj2; omega)
  have hc_bounds : ∀ j ∈ Finset.Icc (M + 1) N, 0 ≤ c N j ∧ c N j ≤ 1 := fun j hj ↦ by
    simp only [Finset.mem_Icc] at hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hlow := eulerToeplitz_sin_sq_lower_bound (le_of_lt ha) hNge1 (by omega) hj.2
    have hcle : c N j ≤ (a ^ 2 + b ^ 2) / (j : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg a])
    have hjM : ((M : ℝ) + 1) ^ 2 ≤ (j : ℝ) ^ 2 := by
      have : (M : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj.1
      nlinarith
    exact ⟨by dsimp [c]; positivity, le_trans hcle ((div_le_one (by positivity)).mpr (by linarith))⟩
  have htail_le_one : |∏ j ∈ Finset.Icc (M + 1) N, (1 - c N j)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j hj ↦ by linarith [(hc_bounds j hj).2])]
    exact (weierstrass_prod_one_sub_bounds _ _ hc_bounds).2
  have hsum_le : ∑ j ∈ Finset.Icc (M + 1) N, c N j ≤
      ∑' k : ℕ, (a ^ 2 + b ^ 2) * (((M + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ := by
    have h1 : ∑ j ∈ Finset.Icc (M + 1) N, c N j ≤
        ∑ j ∈ Finset.Icc (M + 1) N, (a ^ 2 + b ^ 2) * ((j : ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        have hlow := eulerToeplitz_sin_sq_lower_bound (le_of_lt ha) hNge1 (by omega) hj.2
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg a])
    have hshift : ∑ j ∈ Finset.Icc (M + 1) N, (a ^ 2 + b ^ 2) * ((j : ℝ) ^ 2)⁻¹ =
        ∑ k ∈ Finset.range (N - M), (a ^ 2 + b ^ 2) * (((M + 1 + k : ℕ) : ℝ) ^ 2)⁻¹ :=
      Finset.sum_bij (fun j _ ↦ j - (M + 1))
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun k hk ↦ by
          simp only [Finset.mem_range] at hk
          exact ⟨M + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ by
          simp only [Finset.mem_Icc] at hj; rw [show M + 1 + (j - (M + 1)) = j by omega])
    exact le_trans h1 (hshift ▸ (hdom_sum.comp_injective (fun _ _ h ↦ by omega)).sum_le_tsum _
      fun _ _ ↦ by positivity)
  change |∏ j ∈ Finset.Icc 1 N, (1 - c N j) - L| < ε
  rw [hprod_split]
  exact abs_mul_sub_lt hε hMQ
    (by simpa [Real.dist_eq] using hN₁ N (le_trans (le_max_left N₁ M) hN))
    htail_le_one (le_trans (abs_prod_one_sub_sub_one_le _ _ hc_bounds) hsum_le) hMtail

/-! ### 6. Generalized Euler--Agrachev identity `(2)` and classical Euler sine product -/

/-- **Equation `(2)` (`tprod` form)** (`\label{eq:euler_agrachev}`, Section 1 line 138 and
Section 5.2 line 1052): for all $a, b \in \mathbb{R}$ with $a \neq 0$ and $b \neq 0$,
$\prod_{j=1}^\infty \left(1 - \frac{a^2 + b^2}{a^2 + (\pi j)^2}\right) =
\frac{a \sin b}{b \sinh a}$. -/
theorem tprod_generalized_euler_identity {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∏' j : ℕ, (1 - (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * ((j : ℝ) + 1)) ^ 2)) =
      a * Real.sin b / (b * Real.sinh a) := by
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y →
      ∏' j : ℕ, (1 - (x ^ 2 + y ^ 2) / (x ^ 2 + (Real.pi * ((j : ℝ) + 1)) ^ 2)) =
        x * Real.sin y / (y * Real.sinh x) := fun {x y} hx hy ↦
    tendsto_nhds_unique (tendsto_eulerToeplitz_det_ratio_prod hx y)
      (tendsto_eulerToeplitz_det_ratio_binet hx hy)
  have hsin_abs : Real.sin |b| / |b| = Real.sin b / b := by
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [abs_of_neg hlt, Real.sin_neg, neg_div_neg_eq]
    · rw [abs_of_pos hgt]
  have hsinh_abs : |a| / Real.sinh |a| = a / Real.sinh a := by
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · rw [abs_of_neg hlt, Real.sinh_neg, neg_div_neg_eq]
    · rw [abs_of_pos hgt]
  have hrhs : |a| * Real.sin |b| / (|b| * Real.sinh |a|) = a * Real.sin b / (b * Real.sinh a) := by
    calc |a| * Real.sin |b| / (|b| * Real.sinh |a|)
        = (|a| / Real.sinh |a|) * (Real.sin |b| / |b|) := by ring
      _ = (a / Real.sinh a) * (Real.sin b / b) := by rw [hsinh_abs, hsin_abs]
      _ = a * Real.sin b / (b * Real.sinh a) := by ring
  simpa [sq_abs, hrhs] using hpos (abs_pos.mpr ha) (abs_pos.mpr hb)

/-- **Equation `(2)` (`HasProd` form)** (`\label{eq:euler_agrachev}`, Section 1 line 138 and
Section 5.2 line 1052): for all $a, b \in \mathbb{R}$ with $a \neq 0$ and $b \neq 0$,
$\prod_{j=1}^\infty \left(1 - \frac{a^2 + b^2}{a^2 + (\pi j)^2}\right) =
\frac{a \sin b}{b \sinh a}$. -/
theorem generalized_euler_identity {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    HasProd (fun j : ℕ ↦ 1 - (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * ((j : ℝ) + 1)) ^ 2))
      (a * Real.sin b / (b * Real.sinh a)) := by
  rw [← tprod_generalized_euler_identity ha hb]
  exact (multipliable_generalized_euler a b).hasProd

/-- Partial-product convergence form of Equation `(2)` (Section 5.2, line 1050). -/
theorem tendsto_generalized_euler_partial_prod {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Tendsto (fun M : ℕ ↦ ∏ j ∈ Finset.Icc 1 M,
      (1 - (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * (j : ℝ)) ^ 2)))
      atTop (nhds (a * Real.sin b / (b * Real.sinh a))) := by
  refine (generalized_euler_identity ha hb).tendsto_prod_nat.congr fun M ↦ ?_
  rw [prod_Icc_one_eq_prod_range]
  exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl

private theorem abs_tprod_one_sub_sub_one_le {x : ℕ → ℝ} (hx_sum : Summable x)
    (hx : ∀ k : ℕ, 0 ≤ x k ∧ x k ≤ 1) :
    |∏' k : ℕ, (1 - x k) - 1| ≤ ∑' k : ℕ, x k := by
  have hmult : Multipliable (fun k : ℕ ↦ 1 - x k) := by
    simpa [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hx_sum.neg
  refine le_of_tendsto ((hmult.hasProd.tendsto_prod_nat.sub tendsto_const_nhds).abs)
    (Filter.Eventually.of_forall fun N ↦ le_trans
      (abs_prod_one_sub_sub_one_le _ _ fun k _ ↦ hx k)
      (hx_sum.sum_le_tsum _ fun k _ ↦ (hx k).1))

private theorem tprod_split_range {f : ℕ → ℝ} (hf : Multipliable f) (M : ℕ)
    (htail : Multipliable (fun k : ℕ ↦ f (M + k))) :
    ∏' j : ℕ, f j = (∏ j ∈ Finset.range M, f j) * ∏' k : ℕ, f (M + k) :=
  tendsto_nhds_unique
    ((hf.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat M)).congr
      fun N ↦ by dsimp [Function.comp_def]; rw [add_comm, Finset.prod_range_add])
    (tendsto_const_nhds.mul htail.hasProd.tendsto_prod_nat)

/-- **Classical Euler sine product (`tprod` form)** (Section 5.2, line 939, $a = 0$):
for all $b \in \mathbb{R}$ with $b \neq 0$,
$\prod_{j=1}^\infty \left(1 - \frac{b^2}{(\pi j)^2}\right) = \frac{\sin b}{b}$. -/
theorem tprod_classical_euler_sine_product {b : ℝ} (hb : b ≠ 0) :
    ∏' j : ℕ, (1 - b ^ 2 / (Real.pi * ((j : ℝ) + 1)) ^ 2) = Real.sin b / b := by
  let f : ℝ → ℕ → ℝ := fun a j ↦
    1 - (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * ((j : ℝ) + 1)) ^ 2)
  let P : ℝ → ℝ := fun a ↦ ∏' j : ℕ, f a j
  have hP_eq : Tendsto P (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin b / b)) := by
    have hsinh0 : Tendsto (fun a : ℝ ↦ Real.sinh a / a) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      simpa [Real.sinh_zero, Real.cosh_zero, div_eq_inv_mul] using
        (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    have hsinh : Tendsto (fun a : ℝ ↦ Real.sinh a / a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
      hsinh0.mono_left (nhdsWithin_mono 0 fun _ ha ↦ ne_of_gt ha)
    have hmul : Tendsto (fun a : ℝ ↦ (Real.sin b / b) * (Real.sinh a / a)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sin b / b)) := by
      simpa using (tendsto_const_nhds (x := Real.sin b / b)).mul (hsinh.inv₀ one_ne_zero)
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hane : a ≠ 0 := ne_of_gt ha
    have hshne : Real.sinh a ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr ha)
    rw [show P a = a * Real.sin b / (b * Real.sinh a) from tprod_generalized_euler_identity hane hb]
    field_simp [hb, hane, hshne]
  have hP_cont : Tendsto P (nhdsWithin 0 (Set.Ioi 0)) (nhds (P 0)) := by
    have hdom_sum : Summable (fun j : ℕ ↦ (1 + b ^ 2) * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((Real.summable_nat_pow_inv.mpr (by norm_num)).comp_injective Nat.succ_injective).mul_left
        (1 + b ^ 2)
    have htail_lim : Tendsto
        (fun M : ℕ ↦ ∑' k : ℕ, (1 + b ^ 2) * (((M + k + 1 : ℕ) : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
      (tendsto_sum_nat_add (fun j : ℕ ↦ (1 + b ^ 2) * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹)).congr fun M ↦
        tsum_congr fun k ↦ by congr 2; push_cast; ring
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hQ0_ev : ∀ᶠ M in atTop, |∏ j ∈ Finset.range M, f 0 j - P 0| < ε / 3 := by
      obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp
        (multipliable_generalized_euler 0 b).hasProd.tendsto_prod_nat) (ε / 3) (by linarith)
      exact Filter.eventually_atTop.mpr ⟨M₁, fun M hM ↦ by
        simpa [Real.dist_eq, f, P] using hM₁ M hM⟩
    have htail_ev : ∀ᶠ M in atTop,
        ∑' k : ℕ, (1 + b ^ 2) * (((M + k + 1 : ℕ) : ℝ) ^ 2)⁻¹ <
          ε / (3 * (|P 0| + ε / 3 + 1)) := htail_lim.eventually (gt_mem_nhds (by positivity))
    have hMsq_ev : ∀ᶠ M : ℕ in atTop, 1 + b ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by
      obtain ⟨M₂, hM₂⟩ := exists_nat_gt (1 + b ^ 2)
      exact Filter.eventually_atTop.mpr ⟨M₂, fun M hM ↦ by
        have : (M₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        nlinarith⟩
    obtain ⟨M, hMQ, hMtail, hMsq⟩ := (hQ0_ev.and (htail_ev.and hMsq_ev)).exists
    have hhead_cont : ContinuousAt (fun a : ℝ ↦ ∏ j ∈ Finset.range M, f a j) 0 :=
      tendsto_finset_prod_general _ (fun j a ↦ f a j) (fun j ↦ f 0 j) fun j _ ↦
        continuousAt_const.sub (((continuousAt_id.pow 2).add continuousAt_const).div
          ((continuousAt_id.pow 2).add continuousAt_const) (by positivity))
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousAt_iff.mp hhead_cont (ε / 3) (by linarith)
    refine ⟨min δ₁ 1, lt_min hδ₁pos one_pos, fun a ha_pos ha_dist ↦ ?_⟩
    have ha_lt1 : a < 1 := by
      have h1 : |a| < 1 := by
        simpa [Real.dist_eq] using lt_of_lt_of_le ha_dist (min_le_right δ₁ 1)
      rwa [abs_of_pos ha_pos] at h1
    have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    let x : ℕ → ℝ := fun k ↦ (a ^ 2 + b ^ 2) / (a ^ 2 + (Real.pi * (((M + k : ℕ) : ℝ) + 1)) ^ 2)
    have hx_bounds : ∀ k : ℕ, 0 ≤ x k ∧ x k ≤ 1 := fun k ↦ by
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [le_of_lt ha_pos]
      have hMk : ((M : ℝ) + 1) ^ 2 ≤ (((M + k : ℕ) : ℝ) + 1) ^ 2 := by
        have : (M : ℝ) + 1 ≤ ((M + k : ℕ) : ℝ) + 1 := by push_cast; linarith
        nlinarith
      refine ⟨by dsimp [x]; positivity, (div_le_one (by positivity)).mpr ?_⟩
      rw [mul_pow]; nlinarith [sq_nonneg a, sq_nonneg (((M + k : ℕ) : ℝ) + 1)]
    have hx_sum : Summable x := (summable_euler_term a b).comp_injective (fun _ _ h ↦ by omega)
    have hmult_tail : Multipliable (fun k : ℕ ↦ f a (M + k)) := by
      simpa [f, x, sub_eq_add_neg] using Real.multipliable_one_add_of_summable hx_sum.neg
    have htail_abs : |∏' k : ℕ, f a (M + k) - 1| ≤
        ∑' k : ℕ, (1 + b ^ 2) * (((M + k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      refine le_trans (abs_tprod_one_sub_sub_one_le hx_sum hx_bounds)
        (hx_sum.tsum_le_tsum (fun k ↦ ?_) (hdom_sum.comp_injective (fun _ _ h ↦ by omega)))
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [le_of_lt ha_pos]
      rw [← div_eq_mul_inv]
      refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
      push_cast; rw [mul_pow]; nlinarith [sq_nonneg a, sq_nonneg ((M : ℝ) + (k : ℝ) + 1)]
    have htail_le_one : |∏' k : ℕ, f a (M + k)| ≤ 1 := by
      have hlim_t := hmult_tail.hasProd.tendsto_prod_nat
      rw [abs_of_nonneg (ge_of_tendsto hlim_t (Filter.Eventually.of_forall fun _ ↦
        Finset.prod_nonneg fun k _ ↦ by dsimp [f]; linarith [(hx_bounds k).2]))]
      exact le_of_tendsto hlim_t (Filter.Eventually.of_forall fun _ ↦
        (weierstrass_prod_one_sub_bounds _ _ fun k _ ↦ hx_bounds k).2)
    rw [Real.dist_eq, show P a = (∏ j ∈ Finset.range M, f a j) * ∏' k : ℕ, f a (M + k) from
      tprod_split_range (multipliable_generalized_euler a b) M hmult_tail]
    exact abs_mul_sub_lt hε hMQ
      (by simpa [Real.dist_eq] using hδ₁ (lt_of_lt_of_le ha_dist (min_le_left δ₁ 1)))
      htail_le_one htail_abs hMtail
  simpa [P, f] using tendsto_nhds_unique hP_cont hP_eq

/-- **Classical Euler sine product (`HasProd` form)** (Section 5.2, line 939, $a = 0$):
for all $b \in \mathbb{R}$ with $b \neq 0$,
$\prod_{j=1}^\infty \left(1 - \frac{b^2}{(\pi j)^2}\right) = \frac{\sin b}{b}$. -/
theorem classical_euler_sine_product {b : ℝ} (hb : b ≠ 0) :
    HasProd (fun j : ℕ ↦ 1 - b ^ 2 / (Real.pi * ((j : ℝ) + 1)) ^ 2) (Real.sin b / b) := by
  rw [← tprod_classical_euler_sine_product hb]
  simpa using (multipliable_generalized_euler 0 b).hasProd

end

end Papers.arxiv_2212_07642
