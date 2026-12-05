module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongmin Song, Xiaoran Zhang, Sascha
   Eisenträger, Ankit Ankit, "High-order implicit time integration scheme with controllable
   numerical dissipation based on mixed-order Padé expansions", arXiv:2206.04183,
   https://arxiv.org/abs/2206.04183, DOI: https://doi.org/10.1016/j.compstruc.2023.107071.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2206_04183.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.UniformSpace.Matrix

/-!
# Mixed-Order Matrix Padé Exponential Approximation and Pencil Invertibility

Matrix-level mixed-order Padé approximation theory inside `namespace Papers.arxiv_2206_04183`
for the exponential $e^{\mathbf{A}}$ of the first-order structural dynamics state-space operator
$\mathbf{A}$, establishing polynomial degree and zero-value consistency, commutation of
$\mathbf{P}(\mathbf{A})$, $\mathbf{Q}(\mathbf{A})$, $\mathbf{Q}(\mathbf{A})^{-1}$, and
$e^{\mathbf{A}}$, general Banach-algebra Padé truncation error estimates specialized to
`matrixMixedPadeNum` and `matrixMixedPadeDenom` (with sharpness of the order-$L + M$ drop for
$L < M$ and $\alpha \neq 1$), and unconditional invertibility of the dynamic quadratic pencils and
mixed-order Padé denominator $\mathbf{Q}(\mathbf{A})$ throughout the Ehle $A$-stability regime
$1 \le M$, $M - 2 \le L \le M$, and $\alpha \in [0, 1]$.

## Main declarations

* `natDegree_mixedPadeExpNum_zero`, `natDegree_mixedPadeExpNum_ne_zero`,
  `matrixMixedPadeNum_apply_zero_eq_denom`, `commute_matrixMixedPadeNum_exp`,
  `commute_matrixMixedPadeDenom_exp`, `commute_matrixMixedPadeDenom_inv_num`: degree at
  $\alpha = 0$ and $\alpha \ne 0$, matching constant term $p_0 = q_0$, and commutation of
  $\mathbf{P}(\mathbf{A})$, $\mathbf{Q}(\mathbf{A})$, $\mathbf{Q}(\mathbf{A})^{-1}$, and
  $e^{\mathbf{A}}$.
* `norm_aeval_mul_exp_sub_le_of_isExpRationalOrder`,
  `isBigO_aeval_mul_exp_sub_of_isExpRationalOrder`,
  `isBigO_exp_sub_inv_aeval_mul_of_isExpRationalOrder`: general Banach-algebra and matrix Padé
  truncation remainder bounds for `Polynomial.IsExpRationalOrder`.
* `isBigO_matrixMixedPadeDenom_mul_exp_sub`, `isBigO_matrixMixedPadeDenom_mul_exp_sub_one`,
  `isBigO_exp_sub_inv_matrixMixedPadeDenom_mul_num`,
  `isBigO_exp_sub_inv_matrixMixedPadeDenom_mul_num_one`, `not_isBigO_matrixMixedPade_succ`:
  $O(\|\mathbf{A}\|^{L+M+1})$ and diagonal $O(\|\mathbf{A}\|^{2M+1})$ error bounds for
  mixed-order Padé matrix exponentials and sharpness of the order drop when $L < M$ and
  $\alpha \neq 1$.
* `det_sub_stateSpaceMatrix`, `det_sub_stateSpaceMatrix_map`,
  `isUnit_quadraticPencil_complex_of_re_pos`, `isUnit_quadraticPencil_of_pos`,
  `isUnit_sub_stateSpaceMatrix_complex_of_re_pos`, `isUnit_sub_stateSpaceMatrix_of_pos`,
  `isUnit_matrixMixedPadeDenom_stateSpaceMatrix`, `isUnit_matrixMixedPadeDenom_coupledTwo`: dynamic
  pencil determinant identities, right-half-plane invertibility of $(r\mathbf{I} - \mathbf{A})$ and
  $r^2\mathbf{M} + r\Delta t\mathbf{C} + \Delta t^2\mathbf{K}$, unconditional invertibility of
  $\mathbf{Q}(\mathbf{A})$ for positive definite $\mathbf{M}$, positive semidefinite $\mathbf{C},
  \mathbf{K}$, and $\Delta t \ge 0$, and non-vacuity on the non-commuting `Fin 2` structural system.

## Source correspondence

`HighOrderTimeIntgNumDamping.tex` (`arXiv:2206.04183`):
* Section `\label{sec:Mixed-order-Pad=0000E9-expansion}` (`\label{eq:polyPQ}`, lines 364–368;
  lines 423–425): `natDegree_mixedPadeExpNum_zero`, `natDegree_mixedPadeExpNum_ne_zero`,
  `matrixMixedPadeNum_apply_zero_eq_denom`, `commute_matrixMixedPadeNum_exp`,
  `commute_matrixMixedPadeDenom_exp`, `commute_matrixMixedPadeDenom_inv_num`.
* Section `\label{sec:Mixed-order-Pad=0000E9-expansion}` (`\label{eq:Pade-MM-error}`, lines 385,
  401–435): `isBigO_matrixMixedPadeDenom_mul_exp_sub`,
  `isBigO_matrixMixedPadeDenom_mul_exp_sub_one`,
  `isBigO_exp_sub_inv_matrixMixedPadeDenom_mul_num`,
  `isBigO_exp_sub_inv_matrixMixedPadeDenom_mul_num_one`, `not_isBigO_matrixMixedPade_succ`.
* Section `\label{sec:Time-stepping-schemes}` (`\label{eq:Qfactor}`, lines 461–546):
  `det_sub_stateSpaceMatrix`,
  `det_sub_stateSpaceMatrix_map`, `isUnit_quadraticPencil_complex_of_re_pos`,
  `isUnit_quadraticPencil_of_pos`, `isUnit_sub_stateSpaceMatrix_complex_of_re_pos`,
  `isUnit_sub_stateSpaceMatrix_of_pos`, `isUnit_matrixMixedPadeDenom_stateSpaceMatrix`,
  `isUnit_matrixMixedPadeDenom_coupledTwo`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial
open scoped Nat Matrix Topology

namespace Papers.arxiv_2206_04183

/-! ### Degree, Zero-Value, and Commutation Properties -/

section DegreeAndCommutation

/-- At $\alpha = 0$, the mixed-order Padé numerator polynomial `Polynomial.mixedPadeExpNum L M 0`
has degree `L`. -/
theorem natDegree_mixedPadeExpNum_zero (L M : ℕ) :
    (Polynomial.mixedPadeExpNum L M 0).natDegree = L := by
  rw [Polynomial.mixedPadeExpNum_zero,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
    Polynomial.natDegree_scaledPadeExpNum]

/-- For $L \le M$ and $\alpha \neq 0$, the mixed-order Padé numerator polynomial
`Polynomial.mixedPadeExpNum L M α` has degree `M` (lines 424–425). -/
theorem natDegree_mixedPadeExpNum_ne_zero {L M : ℕ} (hLM : L ≤ M) {α : ℝ} (hα : α ≠ 0) :
    (Polynomial.mixedPadeExpNum L M α).natDegree = M := by
  rcases eq_or_lt_of_le hLM with rfl | hlt
  · rw [Polynomial.mixedPadeExpNum_diag,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
      Polynomial.natDegree_scaledPadeExpNum]
  · exact Polynomial.natDegree_mixedPadeExpNum_of_lt hlt hα

/-- At the zero matrix, the mixed-order Padé numerator and denominator agree ($p_0 = q_0$). -/
theorem matrixMixedPadeNum_apply_zero_eq_denom {m : Type*} [Fintype m] [DecidableEq m]
    (L M : ℕ) (α : ℝ) :
    matrixMixedPadeNum L M α (0 : Matrix m m ℝ) =
      matrixMixedPadeDenom L M α (0 : Matrix m m ℝ) := by
  rw [matrixMixedPadeNum_apply_zero, matrixMixedPadeDenom_apply_zero,
    Polynomial.eval_zero_mixedPadeExpNum, Polynomial.eval_zero_mixedPadeExpDenom]

private lemma commute_aeval_exp {m : Type*} [Fintype m] [DecidableEq m]
    (P : ℝ[X]) (A : Matrix m m ℝ) : Commute (aeval A P) (NormedSpace.exp A) := by
  have hA : Commute A (NormedSpace.exp A) := (Commute.refl A).exp_right
  rw [Polynomial.aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun i _ ↦ (hA.pow_left i).smul_left (P.coeff i)

/-- The mixed-order Padé matrix numerator $\mathbf{P}(\mathbf{A})$ commutes with
$e^{\mathbf{A}}$. -/
theorem commute_matrixMixedPadeNum_exp {m : Type*} [Fintype m] [DecidableEq m]
    (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) :
    Commute (matrixMixedPadeNum L M α A) (NormedSpace.exp A) := by
  rw [matrixMixedPadeNum_def]
  exact commute_aeval_exp _ A

/-- The mixed-order Padé matrix denominator $\mathbf{Q}(\mathbf{A})$ commutes with
$e^{\mathbf{A}}$. -/
theorem commute_matrixMixedPadeDenom_exp {m : Type*} [Fintype m] [DecidableEq m]
    (L M : ℕ) (α : ℝ) (A : Matrix m m ℝ) :
    Commute (matrixMixedPadeDenom L M α A) (NormedSpace.exp A) := by
  rw [matrixMixedPadeDenom_def]
  exact commute_aeval_exp _ A

/-- Whenever $\mathbf{Q}(\mathbf{A})$ is invertible, $\mathbf{P}(\mathbf{A})$ and
$\mathbf{Q}(\mathbf{A})^{-1}$ commute:
$\mathbf{P}(\mathbf{A})\mathbf{Q}(\mathbf{A})^{-1} =
\mathbf{Q}(\mathbf{A})^{-1}\mathbf{P}(\mathbf{A})$. -/
theorem commute_matrixMixedPadeDenom_inv_num {m : Type*} [Fintype m] [DecidableEq m]
    {L M : ℕ} {α : ℝ} {A : Matrix m m ℝ}
    (hQ : IsUnit (matrixMixedPadeDenom L M α A)) :
    matrixMixedPadeNum L M α A * (matrixMixedPadeDenom L M α A)⁻¹ =
      (matrixMixedPadeDenom L M α A)⁻¹ * matrixMixedPadeNum L M α A := by
  have hQdet : IsUnit (matrixMixedPadeDenom L M α A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hinv_mul : (matrixMixedPadeDenom L M α A)⁻¹ * matrixMixedPadeDenom L M α A = 1 :=
    Matrix.nonsing_inv_mul _ hQdet
  have hmul_inv : matrixMixedPadeDenom L M α A * (matrixMixedPadeDenom L M α A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hQdet
  have hcomm :
      matrixMixedPadeNum L M α A * matrixMixedPadeDenom L M α A =
        matrixMixedPadeDenom L M α A * matrixMixedPadeNum L M α A :=
    (commute_matrixMixedPadeNum_denom L M α A).eq
  calc
    matrixMixedPadeNum L M α A * (matrixMixedPadeDenom L M α A)⁻¹
        = 1 * (matrixMixedPadeNum L M α A * (matrixMixedPadeDenom L M α A)⁻¹) :=
          (Matrix.one_mul _).symm
    _ = ((matrixMixedPadeDenom L M α A)⁻¹ * matrixMixedPadeDenom L M α A) *
          (matrixMixedPadeNum L M α A * (matrixMixedPadeDenom L M α A)⁻¹) := by rw [hinv_mul]
    _ = (matrixMixedPadeDenom L M α A)⁻¹ *
          (matrixMixedPadeDenom L M α A * matrixMixedPadeNum L M α A) *
          (matrixMixedPadeDenom L M α A)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (matrixMixedPadeDenom L M α A)⁻¹ *
          (matrixMixedPadeNum L M α A * matrixMixedPadeDenom L M α A) *
          (matrixMixedPadeDenom L M α A)⁻¹ := by rw [← hcomm]
    _ = (matrixMixedPadeDenom L M α A)⁻¹ * matrixMixedPadeNum L M α A *
          (matrixMixedPadeDenom L M α A * (matrixMixedPadeDenom L M α A)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (matrixMixedPadeDenom L M α A)⁻¹ * matrixMixedPadeNum L M α A := by
          rw [hmul_inv, Matrix.mul_one]

end DegreeAndCommutation

/-! ### Banach-Algebra and Matrix Padé Truncation Error Bounds -/

section BanachError

private lemma norm_aeval_le_of_norm_le {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (P : ℝ[X]) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ A : 𝔸, ‖A‖ ≤ R → ‖aeval A P‖ ≤ C := by
  let M1 : ℝ := max 1 ‖(1 : 𝔸)‖
  have hM1 : 0 ≤ M1 := le_trans zero_le_one (le_max_left 1 ‖(1 : 𝔸)‖)
  let C : ℝ := M1 * ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * R ^ i
  have hC : 0 ≤ C := mul_nonneg hM1
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hR i))
  refine ⟨C, hC, fun A hA ↦ ?_⟩
  rw [Polynomial.aeval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  dsimp only [C]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hpow : ‖A ^ i‖ ≤ M1 * R ^ i := by
    cases i with
    | zero =>
      rw [pow_zero, pow_zero, mul_one]
      exact le_max_right 1 ‖(1 : 𝔸)‖
    | succ i =>
      calc
        ‖A ^ (i + 1)‖ ≤ ‖A‖ ^ (i + 1) := norm_pow_le' A (Nat.succ_pos i)
        _ ≤ R ^ (i + 1) := pow_le_pow_left₀ (norm_nonneg A) hA (i + 1)
        _ = 1 * R ^ (i + 1) := (one_mul _).symm
        _ ≤ M1 * R ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (le_max_left 1 ‖(1 : 𝔸)‖) (pow_nonneg hR (i + 1))
  calc
    |P.coeff i| * ‖A ^ i‖ ≤ |P.coeff i| * (M1 * R ^ i) :=
      mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = M1 * (|P.coeff i| * R ^ i) := by ring

private lemma norm_exp_sub_partialSum_le {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {N : ℕ} (hN : 0 < N)
    {R : ℝ} {A : 𝔸} (hA : ‖A‖ ≤ R) :
    ‖NormedSpace.exp A - ∑ j ∈ Finset.range N, ((j ! : ℝ)⁻¹) • A ^ j‖ ≤
      Real.exp R * ‖A‖ ^ N := by
  have hhas : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' A
  have hsum_norm : Summable (fun n : ℕ ↦ ‖((n ! : ℝ)⁻¹) • A ^ n‖) :=
    NormedSpace.norm_expSeries_summable' A
  have hsum : Summable (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • A ^ n) := hsum_norm.of_norm
  have hsplit : NormedSpace.exp A - ∑ j ∈ Finset.range N, ((j ! : ℝ)⁻¹) • A ^ j =
      ∑' k : ℕ, (((k + N)! : ℝ)⁻¹) • A ^ (k + N) := by
    rw [← hhas.tsum_eq, ← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  rw [hsplit]
  have hexpR : HasSum (fun k : ℕ ↦ ((k ! : ℝ)⁻¹) * R ^ k) (Real.exp R) := by
    have hRhas := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) R
    rw [← Real.exp_eq_exp_ℝ] at hRhas
    simpa only [smul_eq_mul] using hRhas
  have hbound : HasSum (fun k : ℕ ↦ (((k ! : ℝ)⁻¹) * R ^ k) * ‖A‖ ^ N)
      (Real.exp R * ‖A‖ ^ N) :=
    hexpR.mul_right (‖A‖ ^ N)
  refine tsum_of_norm_bounded hbound fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hpow_pos : 0 < k + N := Nat.add_pos_right k hN
  have hfac_le : (k ! : ℝ) ≤ ((k + N)! : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right k N)
  have hinv_le : (((k + N)! : ℝ)⁻¹) ≤ (k ! : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac_le
  have hpow_k : ‖A‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg A) hA k
  calc
    (((k + N)! : ℝ)⁻¹) * ‖A ^ (k + N)‖
        ≤ (((k + N)! : ℝ)⁻¹) * ‖A‖ ^ (k + N) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' A hpow_pos)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (((k + N)! : ℝ)⁻¹) * (‖A‖ ^ k * ‖A‖ ^ N) := by rw [pow_add]
    _ ≤ (k ! : ℝ)⁻¹ * (R ^ k * ‖A‖ ^ N) :=
          mul_le_mul hinv_le (mul_le_mul_of_nonneg_right hpow_k (pow_nonneg (norm_nonneg A) N))
            (mul_nonneg (pow_nonneg (norm_nonneg A) k) (pow_nonneg (norm_nonneg A) N))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((k ! : ℝ)⁻¹ * R ^ k) * ‖A‖ ^ N := by ring

private lemma coeff_mul_taylor_eq (P Q : ℝ[X]) {n N : ℕ} (hnN : n < N) :
    (Q * (∑ j ∈ Finset.range N, C ((j ! : ℝ)⁻¹) * X ^ j) - P).coeff n =
      PowerSeries.coeff n ((Q : PowerSeries ℝ) * PowerSeries.exp ℝ - (P : PowerSeries ℝ)) := by
  let E : ℝ[X] := ∑ j ∈ Finset.range N, C ((j ! : ℝ)⁻¹) * X ^ j
  rw [coeff_sub, map_sub, Polynomial.coeff_coe, coeff_mul, PowerSeries.coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hjN : ij.2 < N :=
    lt_of_le_of_lt ((Nat.le_add_left ij.2 ij.1).trans (Finset.mem_antidiagonal.mp hij).le) hnN
  have hEc : E.coeff ij.2 = ((ij.2 ! : ℝ)⁻¹) := by
    dsimp [E]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hjN)]
  rw [Polynomial.coeff_coe, hEc, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, one_div]

private lemma x_pow_dvd_mul_taylor_sub (P Q : ℝ[X]) {p N : ℕ} (hpN : p + 1 ≤ N)
    (hvan : ∀ n ≤ p,
      PowerSeries.coeff n ((Q : PowerSeries ℝ) * PowerSeries.exp ℝ - (P : PowerSeries ℝ)) = 0) :
    X ^ (p + 1) ∣ Q * (∑ j ∈ Finset.range N, C ((j ! : ℝ)⁻¹) * X ^ j) - P := by
  rw [Polynomial.X_pow_dvd_iff]
  intro n hn
  rw [coeff_mul_taylor_eq P Q (lt_of_lt_of_le hn hpN)]
  exact hvan n (Nat.lt_succ_iff.mp hn)

/-- Explicit normed-algebra truncation bound for any order-$p$ rational exponential approximation
`(P, Q)` (`Polynomial.IsExpRationalOrder P Q p`): on every norm ball `‖A‖ ≤ R` (`0 ≤ R`),
`‖aeval A Q * NormedSpace.exp A - aeval A P‖ ≤ C * ‖A‖ ^ (p + 1)` for a constant `C ≥ 0`. -/
theorem norm_aeval_mul_exp_sub_le_of_isExpRationalOrder {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {P Q : ℝ[X]} {p : ℕ} (h : Polynomial.IsExpRationalOrder P Q p) :
    ∀ R ≥ 0, ∃ C ≥ 0, ∀ A : 𝔸, ‖A‖ ≤ R →
      ‖aeval A Q * NormedSpace.exp A - aeval A P‖ ≤ C * ‖A‖ ^ (p + 1) := by
  intro R hR
  let E : ℝ[X] := ∑ j ∈ Finset.range (p + 1), C ((j ! : ℝ)⁻¹) * X ^ j
  have hdvd : X ^ (p + 1) ∣ Q * E - P :=
    x_pow_dvd_mul_taylor_sub P Q le_rfl ((Polynomial.isExpRationalOrder_iff P Q p).mp h).2
  obtain ⟨U, hU⟩ := hdvd
  obtain ⟨CQ, hCQnn, hCQ⟩ := norm_aeval_le_of_norm_le (𝔸 := 𝔸) Q hR
  obtain ⟨CU, hCUnn, hCU⟩ := norm_aeval_le_of_norm_le (𝔸 := 𝔸) U hR
  refine ⟨CQ * Real.exp R + CU, by positivity, fun A hA ↦ ?_⟩
  have hEeval : aeval A E = ∑ j ∈ Finset.range (p + 1), ((j ! : ℝ)⁻¹) • A ^ j := by
    dsimp [E]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]
  have hid : aeval A Q * NormedSpace.exp A - aeval A P =
      aeval A Q * (NormedSpace.exp A - aeval A E) + aeval A (Q * E - P) := by
    rw [map_sub, map_mul, mul_sub]
    abel
  have hrem1 : ‖aeval A Q * (NormedSpace.exp A - aeval A E)‖ ≤
      (CQ * Real.exp R) * ‖A‖ ^ (p + 1) := by
    have htail := norm_exp_sub_partialSum_le (Nat.succ_pos p) hA
    rw [← hEeval] at htail
    calc
      ‖aeval A Q * (NormedSpace.exp A - aeval A E)‖
          ≤ ‖aeval A Q‖ * ‖NormedSpace.exp A - aeval A E‖ := norm_mul_le _ _
      _ ≤ CQ * (Real.exp R * ‖A‖ ^ (p + 1)) :=
          mul_le_mul (hCQ A hA) htail (norm_nonneg _) hCQnn
      _ = (CQ * Real.exp R) * ‖A‖ ^ (p + 1) := by ring
  have hrem2 : ‖aeval A (Q * E - P)‖ ≤ CU * ‖A‖ ^ (p + 1) := by
    rw [hU, map_mul, map_pow, aeval_X]
    calc
      ‖A ^ (p + 1) * aeval A U‖ ≤ ‖A ^ (p + 1)‖ * ‖aeval A U‖ := norm_mul_le _ _
      _ ≤ ‖A‖ ^ (p + 1) * CU :=
          mul_le_mul (norm_pow_le' A (Nat.succ_pos p)) (hCU A hA) (norm_nonneg _)
            (pow_nonneg (norm_nonneg _) _)
      _ = CU * ‖A‖ ^ (p + 1) := by ring
  calc
    ‖aeval A Q * NormedSpace.exp A - aeval A P‖
        = ‖aeval A Q * (NormedSpace.exp A - aeval A E) + aeval A (Q * E - P)‖ := by rw [hid]
    _ ≤ ‖aeval A Q * (NormedSpace.exp A - aeval A E)‖ + ‖aeval A (Q * E - P)‖ :=
        norm_add_le _ _
    _ ≤ (CQ * Real.exp R) * ‖A‖ ^ (p + 1) + CU * ‖A‖ ^ (p + 1) := add_le_add hrem1 hrem2
    _ = (CQ * Real.exp R + CU) * ‖A‖ ^ (p + 1) := by ring

/-- Asymptotic $O(\|A\|^{p+1})$ Banach-algebra residual bound for any order-$p$ rational
exponential approximation `(P, Q)`:
`aeval A Q * NormedSpace.exp A - aeval A P = O(‖A‖ ^ (p + 1))` as `A → 0`. -/
theorem isBigO_aeval_mul_exp_sub_of_isExpRationalOrder {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {P Q : ℝ[X]} {p : ℕ} (h : Polynomial.IsExpRationalOrder P Q p) :
    (fun A : 𝔸 ↦ aeval A Q * NormedSpace.exp A - aeval A P) =O[𝓝 0]
      (fun A : 𝔸 ↦ ‖A‖ ^ (p + 1)) := by
  obtain ⟨C, _, hC⟩ := norm_aeval_mul_exp_sub_le_of_isExpRationalOrder (𝔸 := 𝔸) h 1 zero_le_one
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : 𝔸) one_pos] with A hA
  rw [Metric.mem_ball, dist_zero_right] at hA
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg A) _)]
  exact hC A hA.le

section MatrixOperatorNorm

open scoped Matrix.Norms.Operator

/-- Matrix rational approximation error bound under the $L^\infty$ operator norm: if
`Polynomial.IsExpRationalOrder P Q p`, then
`NormedSpace.exp A - (aeval A Q)⁻¹ * aeval A P = O(‖A‖ ^ (p + 1))` as `A → 0`. -/
theorem isBigO_exp_sub_inv_aeval_mul_of_isExpRationalOrder {m : Type*}
    [Fintype m] [DecidableEq m] {P Q : ℝ[X]} {p : ℕ}
    (h : Polynomial.IsExpRationalOrder P Q p) :
    (fun A : Matrix m m ℝ ↦ NormedSpace.exp A - (aeval A Q)⁻¹ * aeval A P) =O[𝓝 0]
      (fun A : Matrix m m ℝ ↦ ‖A‖ ^ (p + 1)) := by
  have hQ0_ne : Q.eval 0 ≠ 0 := ((Polynomial.isExpRationalOrder_iff P Q p).mp h).1
  let q0 : Matrix m m ℝ := aeval (0 : Matrix m m ℝ) Q
  have hq0_eq : q0 = algebraMap ℝ (Matrix m m ℝ) (Q.eval 0) := by
    dsimp [q0]
    rw [aeval_def, Polynomial.eval₂_at_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  have hq0_unit : IsUnit q0 := by
    rw [hq0_eq]
    exact RingHom.isUnit_map _ (Ne.isUnit hQ0_ne)
  have hcont : Continuous fun A : Matrix m m ℝ ↦ aeval A Q := Q.continuous_aeval
  have hev_unit : ∀ᶠ A : Matrix m m ℝ in 𝓝 0, IsUnit (aeval A Q) :=
    hcont.continuousAt.eventually (Units.isOpen.mem_nhds hq0_unit)
  have hq0_det_unit : IsUnit q0.det := (Matrix.isUnit_iff_isUnit_det _).mp hq0_unit
  have hcont_inv : ContinuousAt (fun A : Matrix m m ℝ ↦ (aeval A Q)⁻¹) 0 := by
    let g : Matrix m m ℝ → Matrix m m ℝ := fun A ↦ aeval A Q
    have hinv_at : ContinuousAt Inv.inv (g 0) :=
      continuousAt_matrix_inv q0 (NormedRing.inverse_continuousAt hq0_det_unit.unit)
    have hcont0 : ContinuousAt g 0 := Q.continuous_aeval.continuousAt
    exact hinv_at.comp hcont0
  have hinv_O : (fun A : Matrix m m ℝ ↦ (aeval A Q)⁻¹) =O[𝓝 0]
      (fun _ : Matrix m m ℝ ↦ (1 : ℝ)) :=
    hcont_inv.norm.isBoundedUnder_le.isBigO_const one_ne_zero
  obtain ⟨C1, hC1⟩ := hinv_O.bound
  obtain ⟨C2, hC2⟩ :=
    (isBigO_aeval_mul_exp_sub_of_isExpRationalOrder (𝔸 := Matrix m m ℝ) h).bound
  have hmul : (fun A : Matrix m m ℝ ↦
        (aeval A Q)⁻¹ * (aeval A Q * NormedSpace.exp A - aeval A P)) =O[𝓝 0]
      (fun A : Matrix m m ℝ ↦ ‖A‖ ^ (p + 1)) := by
    refine Asymptotics.IsBigO.of_bound (max C1 0 * max C2 0) ?_
    filter_upwards [hC1, hC2] with A hA1 hA2
    rw [norm_one, mul_one] at hA1
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg A) _)] at hA2 ⊢
    have h1 : ‖(aeval A Q)⁻¹‖ ≤ max C1 0 := hA1.trans (le_max_left _ _)
    have h2 : ‖aeval A Q * NormedSpace.exp A - aeval A P‖ ≤ max C2 0 * ‖A‖ ^ (p + 1) :=
      hA2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg A) _))
    calc
      ‖(aeval A Q)⁻¹ * (aeval A Q * NormedSpace.exp A - aeval A P)‖
          ≤ ‖(aeval A Q)⁻¹‖ * ‖aeval A Q * NormedSpace.exp A - aeval A P‖ := norm_mul_le _ _
      _ ≤ max C1 0 * (max C2 0 * ‖A‖ ^ (p + 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
      _ = max C1 0 * max C2 0 * ‖A‖ ^ (p + 1) := by ring
  refine hmul.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hev_unit] with A hA
  have hAdet : IsUnit (aeval A Q).det := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [mul_sub, ← mul_assoc, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mul]

/-- Mixed-order Padé matrix residual bound (`eq:Pade-mixed-error`): for `L ≤ M` and
$\alpha \in [0, 1]$,
$\mathbf{Q}(\mathbf{A}) e^{\mathbf{A}} - \mathbf{P}(\mathbf{A}) = O(\|\mathbf{A}\|^{L+M+1})$
as $\mathbf{A} \to \mathbf{0}$. -/
theorem isBigO_matrixMixedPadeDenom_mul_exp_sub {m : Type*} [Fintype m] [DecidableEq m]
    {L M : ℕ} (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (fun A : Matrix m m ℝ ↦
        matrixMixedPadeDenom L M α A * NormedSpace.exp A - matrixMixedPadeNum L M α A) =O[𝓝 0]
      (fun A : Matrix m m ℝ ↦ ‖A‖ ^ (L + M + 1)) := by
  simp_rw [matrixMixedPadeDenom_def, matrixMixedPadeNum_def]
  exact isBigO_aeval_mul_exp_sub_of_isExpRationalOrder
    (Polynomial.isExpRationalOrder_mixedPadeExp hLM
      (Polynomial.eval_zero_mixedPadeExpDenom_pos L M hα0 hα1).ne')

/-- Diagonal ($\alpha = 1$) Padé matrix residual bound (`eq:Pade-MM-error`):
$\mathbf{Q}(\mathbf{A}) e^{\mathbf{A}} - \mathbf{P}(\mathbf{A}) = O(\|\mathbf{A}\|^{2M+1})$
as $\mathbf{A} \to \mathbf{0}$. -/
theorem isBigO_matrixMixedPadeDenom_mul_exp_sub_one {m : Type*} [Fintype m] [DecidableEq m]
    (L M : ℕ) :
    (fun A : Matrix m m ℝ ↦
        matrixMixedPadeDenom L M 1 A * NormedSpace.exp A - matrixMixedPadeNum L M 1 A) =O[𝓝 0]
      (fun A : Matrix m m ℝ ↦ ‖A‖ ^ (2 * M + 1)) := by
  simp_rw [matrixMixedPadeDenom_def, matrixMixedPadeNum_def]
  exact isBigO_aeval_mul_exp_sub_of_isExpRationalOrder
    (Polynomial.isExpRationalOrder_mixedPadeExp_one L M)

/-- Mixed-order Padé matrix exponential approximation (`eq:Pade-mixed`): for `L ≤ M` and
$\alpha \in [0, 1]$,
$e^{\mathbf{A}} - \mathbf{Q}(\mathbf{A})^{-1} \mathbf{P}(\mathbf{A}) =
O(\|\mathbf{A}\|^{L+M+1})$ as $\mathbf{A} \to \mathbf{0}$. -/
theorem isBigO_exp_sub_inv_matrixMixedPadeDenom_mul_num {m : Type*} [Fintype m] [DecidableEq m]
    {L M : ℕ} (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (fun A : Matrix m m ℝ ↦
        NormedSpace.exp A - (matrixMixedPadeDenom L M α A)⁻¹ * matrixMixedPadeNum L M α A)
      =O[𝓝 0] (fun A : Matrix m m ℝ ↦ ‖A‖ ^ (L + M + 1)) := by
  simp_rw [matrixMixedPadeDenom_def, matrixMixedPadeNum_def]
  exact isBigO_exp_sub_inv_aeval_mul_of_isExpRationalOrder
    (Polynomial.isExpRationalOrder_mixedPadeExp hLM
      (Polynomial.eval_zero_mixedPadeExpDenom_pos L M hα0 hα1).ne')

/-- Diagonal ($\alpha = 1$) Padé matrix exponential approximation:
$e^{\mathbf{A}} - \mathbf{Q}(\mathbf{A})^{-1} \mathbf{P}(\mathbf{A}) =
O(\|\mathbf{A}\|^{2M+1})$ as $\mathbf{A} \to \mathbf{0}$. -/
theorem isBigO_exp_sub_inv_matrixMixedPadeDenom_mul_num_one {m : Type*}
    [Fintype m] [DecidableEq m] (L M : ℕ) :
    (fun A : Matrix m m ℝ ↦
        NormedSpace.exp A - (matrixMixedPadeDenom L M 1 A)⁻¹ * matrixMixedPadeNum L M 1 A)
      =O[𝓝 0] (fun A : Matrix m m ℝ ↦ ‖A‖ ^ (2 * M + 1)) := by
  simp_rw [matrixMixedPadeDenom_def, matrixMixedPadeNum_def]
  exact isBigO_exp_sub_inv_aeval_mul_of_isExpRationalOrder
    (Polynomial.isExpRationalOrder_mixedPadeExp_one L M)

private lemma eq_zero_of_poly_isBigO_pow_real_aux {T : ℝ[X]} {N : ℕ}
    (hdeg : T.natDegree < N) (hO : (fun x : ℝ ↦ T.eval x) =O[𝓝 0] (fun x : ℝ ↦ x ^ N)) :
    T = 0 := by
  by_contra hT0
  set k := T.rootMultiplicity 0
  have hk_le : k ≤ T.natDegree := by
    have hk_deg := Polynomial.natDegree_le_of_dvd (T.pow_rootMultiplicity_dvd 0) hT0
    rwa [map_zero C, sub_zero, Polynomial.natDegree_X_pow] at hk_deg
  have hkN : k < N := lt_of_le_of_lt hk_le hdeg
  obtain ⟨U, hU⟩ := T.pow_rootMultiplicity_dvd 0
  have hU0 : U.eval 0 ≠ 0 := by
    intro h0
    obtain ⟨V, rfl⟩ := Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero U ▸ h0)
    have hdvd : (X - C (0 : ℝ)) ^ (k + 1) ∣ T :=
      ⟨V, by rw [hU, map_zero, sub_zero, pow_succ]; ring⟩
    have hle := (Polynomial.le_rootMultiplicity_iff hT0).mpr hdvd
    omega
  obtain ⟨c, hc⟩ := hO.bound
  let C : ℝ := max c 0
  have hU_le : ∀ᶠ x : ℝ in 𝓝[≠] 0, ‖U.eval x‖ ≤ C * |x| ^ (N - k) := by
    filter_upwards [hc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
    have hx_pos : 0 < |x| ^ k := pow_pos (abs_pos.mpr hx0) k
    have h1 : ‖T.eval x‖ ≤ C * ‖x ^ N‖ :=
      hx.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg _))
    rw [hU, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero, norm_mul, norm_pow, norm_pow,
      Real.norm_eq_abs, show N = k + (N - k) by omega, pow_add] at h1
    exact le_of_mul_le_mul_left (by linarith) hx_pos
  have hlim1 : Filter.Tendsto (fun x : ℝ ↦ ‖U.eval x‖) (𝓝[≠] 0) (𝓝 ‖U.eval 0‖) :=
    U.continuous.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Filter.Tendsto (fun x : ℝ ↦ C * |x| ^ (N - k)) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ C * |x| ^ (N - k)) :=
      continuous_const.mul (continuous_abs.pow (N - k))
    have h0 : Filter.Tendsto (fun x : ℝ ↦ C * |x| ^ (N - k)) (𝓝 0) (𝓝 0) := by
      simpa [zero_pow (by omega : N - k ≠ 0)] using hcont.continuousAt (x := (0 : ℝ)).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  have hle0 : ‖U.eval 0‖ ≤ 0 := le_of_tendsto_of_tendsto hlim1 hlim2 hU_le
  exact hU0 (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))

private lemma not_isBigO_mixedPadeExp_real_succ {L M : ℕ} (hLM : L < M) {α : ℝ} (hα : α ≠ 1) :
    ¬ (fun t : ℝ ↦
        (Polynomial.mixedPadeExpDenom L M α).eval t * Real.exp t -
          (Polynomial.mixedPadeExpNum L M α).eval t) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (L + M + 2)) := by
  intro hreal_O
  let P := Polynomial.mixedPadeExpNum L M α
  let Q := Polynomial.mixedPadeExpDenom L M α
  set N := L + M + 2
  let E : ℝ[X] := ∑ j ∈ Finset.range N, C ((j ! : ℝ)⁻¹) * X ^ j
  have hE_eval : ∀ t : ℝ, E.eval t = ∑ j ∈ Finset.range N, ((j ! : ℝ)⁻¹) * t ^ j := fun t ↦ by
    dsimp [E]
    rw [eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hexp_tail : (fun t : ℝ ↦ Real.exp t - E.eval t) =O[𝓝 0] (fun t : ℝ ↦ t ^ N) := by
    refine Asymptotics.IsBigO.of_bound (Real.exp 1) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    have htail := norm_exp_sub_partialSum_le (𝔸 := ℝ) (Nat.succ_pos (L + M + 1)) ht.le
    rw [hE_eval, Real.exp_eq_exp_ℝ, norm_pow]
    simpa only [smul_eq_mul, ← Real.exp_eq_exp_ℝ] using htail
  have hQ_O : (fun t : ℝ ↦ Q.eval t) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    Q.continuous.continuousAt.norm.isBoundedUnder_le.isBigO_const one_ne_zero
  have htail_Q : (fun t : ℝ ↦ Q.eval t * (Real.exp t - E.eval t)) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ N) := by
    simpa only [one_mul] using hQ_O.mul hexp_tail
  have hpoly_O : (fun t : ℝ ↦ (Q * E - P).eval t) =O[𝓝 0] (fun t : ℝ ↦ t ^ N) := by
    refine (hreal_O.sub htail_Q).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp only
    rw [eval_sub, eval_mul]
    ring
  let F : ℝ[X] := Q * E - P
  let T : ℝ[X] := ∑ j ∈ Finset.range N, C (F.coeff j) * X ^ j
  have hT_deg : T.natDegree < N := by
    refine (natDegree_sum_le (Finset.range N) (fun j ↦ C (F.coeff j) * X ^ j)).trans_lt ?_
    rw [Finset.fold_max_lt]
    exact ⟨Nat.succ_pos _, fun j hj ↦
      (natDegree_C_mul_X_pow_le _ j).trans_lt (Finset.mem_range.mp hj)⟩
  have hrem_O : (fun t : ℝ ↦ (F - T).eval t) =O[𝓝 0] (fun t : ℝ ↦ t ^ N) := by
    have hdvd : X ^ N ∣ F - T := Polynomial.X_pow_dvd_iff.mpr fun j hj ↦ by
      rw [coeff_sub, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hj), sub_self]
    obtain ⟨U, hU⟩ := hdvd
    have hU_O : (fun t : ℝ ↦ U.eval t) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      U.continuous.continuousAt.norm.isBoundedUnder_le.isBigO_const one_ne_zero
    have hmul : (fun t : ℝ ↦ t ^ N * U.eval t) =O[𝓝 0] (fun t : ℝ ↦ t ^ N) := by
      simpa only [mul_one] using (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ N) (𝓝 0)).mul hU_O
    exact hmul.congr' (Filter.Eventually.of_forall fun t ↦ by
      dsimp only
      rw [hU, eval_mul, eval_pow, eval_X]) Filter.EventuallyEq.rfl
  have hT_O : (fun t : ℝ ↦ T.eval t) =O[𝓝 0] (fun t : ℝ ↦ t ^ N) := by
    refine (hpoly_O.sub hrem_O).congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      Filter.EventuallyEq.rfl
    dsimp only [F]
    simp only [eval_sub, eval_mul]
    ring
  have hT0 : T = 0 := eq_zero_of_poly_isBigO_pow_real_aux hT_deg hT_O
  have hFc : F.coeff (L + M + 1) = 0 := by
    have hcn := congrArg (fun R : ℝ[X] ↦ R.coeff (L + M + 1)) hT0
    rw [Polynomial.finsetSum_coeff] at hcn
    simp_rw [Polynomial.coeff_C_mul_X_pow] at hcn
    rwa [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega)), coeff_zero] at hcn
  have hps_coeff :
      PowerSeries.coeff (L + M + 1)
          ((Q : PowerSeries ℝ) * PowerSeries.exp ℝ - (P : PowerSeries ℝ)) = 0 := by
    rw [← coeff_mul_taylor_eq P Q (by omega : L + M + 1 < N)]
    exact hFc
  have hsplit :
      ((Q : PowerSeries ℝ) * PowerSeries.exp ℝ - (P : PowerSeries ℝ)) =
        (C α : PowerSeries ℝ) *
          (((Polynomial.mixedPadeExpDenom L M 1 : PowerSeries ℝ) * PowerSeries.exp ℝ -
            (Polynomial.mixedPadeExpNum L M 1 : PowerSeries ℝ))) +
        (C (1 - α) : PowerSeries ℝ) *
          (((Polynomial.mixedPadeExpDenom L M 0 : PowerSeries ℝ) * PowerSeries.exp ℝ -
            (Polynomial.mixedPadeExpNum L M 0 : PowerSeries ℝ))) := by
    dsimp [P, Q]
    rw [Polynomial.mixedPadeExpDenom_def, Polynomial.mixedPadeExpNum_def,
      Polynomial.mixedPadeExpDenom_one, Polynomial.mixedPadeExpNum_one,
      Polynomial.mixedPadeExpDenom_zero, Polynomial.mixedPadeExpNum_zero]
    simp only [Polynomial.coe_add, Polynomial.coe_mul]
    ring
  have hMM := ((Polynomial.isExpRationalOrder_iff _ _ _).mp
    (Polynomial.isExpRationalOrder_mixedPadeExp_one L M)).2 (L + M + 1) (by omega)
  have hterm1 :
      PowerSeries.coeff (L + M + 1) ((C α : PowerSeries ℝ) *
        ((Polynomial.mixedPadeExpDenom L M 1 : PowerSeries ℝ) * PowerSeries.exp ℝ -
          (Polynomial.mixedPadeExpNum L M 1 : PowerSeries ℝ))) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hij_eq := Finset.mem_antidiagonal.mp hij
    by_cases hi : ij.1 = 0
    · rw [hi, zero_add] at hij_eq
      rw [hij_eq, hMM, mul_zero]
    · rw [Polynomial.coeff_coe, coeff_C, ite_eq_right hi, zero_mul]
  have hterm2 :
      PowerSeries.coeff (L + M + 1) ((C (1 - α) : PowerSeries ℝ) *
        ((Polynomial.mixedPadeExpDenom L M 0 : PowerSeries ℝ) * PowerSeries.exp ℝ -
          (Polynomial.mixedPadeExpNum L M 0 : PowerSeries ℝ))) =
        (1 - α) * PowerSeries.coeff (L + M + 1)
          ((Polynomial.mixedPadeExpDenom L M 0 : PowerSeries ℝ) * PowerSeries.exp ℝ -
            (Polynomial.mixedPadeExpNum L M 0 : PowerSeries ℝ)) := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, L + M + 1)]
    · rw [Polynomial.coeff_coe, coeff_C_zero]
    · intro ij hij hne
      have hij_eq := Finset.mem_antidiagonal.mp hij
      have hi : ij.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
      rw [Polynomial.coeff_coe, coeff_C, ite_eq_right hi, zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_antidiagonal.mpr (zero_add _))).elim
  rw [hsplit, map_add, hterm1, zero_add, hterm2, mul_eq_zero] at hps_coeff
  have hLM_succ : PowerSeries.coeff (L + M + 1)
      ((Polynomial.mixedPadeExpDenom L M 0 : PowerSeries ℝ) * PowerSeries.exp ℝ -
        (Polynomial.mixedPadeExpNum L M 0 : PowerSeries ℝ)) = 0 :=
    hps_coeff.resolve_left (sub_ne_zero.mpr hα.symm)
  have hord0 := (Polynomial.isExpRationalOrder_iff _ _ _).mp
    (Polynomial.isExpRationalOrder_mixedPadeExp hLM.le
      (Polynomial.eval_zero_mixedPadeExpDenom_pos L M le_rfl zero_le_one).ne')
  have hord_succ : Polynomial.IsExpRationalOrder
      (Polynomial.mixedPadeExpNum L M 0) (Polynomial.mixedPadeExpDenom L M 0) (L + M + 1) := by
    refine (Polynomial.isExpRationalOrder_iff _ _ _).mpr ⟨hord0.1, fun n hn ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hn with rfl | hlt
    · exact hLM_succ
    · exact hord0.2 n (Nat.lt_succ_iff.mp hlt)
  exact Polynomial.not_isExpRationalOrder_mixedPadeExp_succ hLM zero_ne_one hord_succ

/-- Sharpness of the mixed-order accuracy drop: whenever `L < M`, `α ≠ 1`, and `[Nonempty m]`,
evaluating at scalar multiples `t • 1` fails order $L + M + 2$. -/
theorem not_isBigO_matrixMixedPade_succ {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {L M : ℕ} (hLM : L < M) {α : ℝ} (hα : α ≠ 1) :
    ¬ (fun t : ℝ ↦
        matrixMixedPadeDenom L M α (t • (1 : Matrix m m ℝ)) *
            NormedSpace.exp (t • (1 : Matrix m m ℝ)) -
          matrixMixedPadeNum L M α (t • (1 : Matrix m m ℝ))) =O[𝓝 0]
      (fun t : ℝ ↦ |t| ^ (L + M + 2)) := by
  intro hbig
  have hscalar : ∀ t : ℝ,
      matrixMixedPadeDenom L M α (t • (1 : Matrix m m ℝ)) *
          NormedSpace.exp (t • (1 : Matrix m m ℝ)) -
        matrixMixedPadeNum L M α (t • (1 : Matrix m m ℝ)) =
      ((Polynomial.mixedPadeExpDenom L M α).eval t * Real.exp t -
        (Polynomial.mixedPadeExpNum L M α).eval t) • (1 : Matrix m m ℝ) := by
    intro t
    have hsmul : t • (1 : Matrix m m ℝ) = algebraMap ℝ (Matrix m m ℝ) t :=
      (Algebra.algebraMap_eq_smul_one t).symm
    have hexp : NormedSpace.exp (algebraMap ℝ (Matrix m m ℝ) t) =
        algebraMap ℝ (Matrix m m ℝ) (Real.exp t) := by
      have h1 : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • (t ^ n)) (Real.exp t) := by
        simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.exp_series_hasSum_exp' t
      have hcont_alg : Continuous (algebraMap ℝ (Matrix m m ℝ) : ℝ → Matrix m m ℝ) := by
        have heq : (algebraMap ℝ (Matrix m m ℝ) : ℝ → Matrix m m ℝ) =
            fun r ↦ r • (1 : Matrix m m ℝ) :=
          funext fun r ↦ Algebra.algebraMap_eq_smul_one r
        rw [heq]
        exact continuous_id.smul continuous_const
      have h2 : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • (algebraMap ℝ (Matrix m m ℝ) t) ^ n)
          (algebraMap ℝ (Matrix m m ℝ) (Real.exp t)) := by
        have hmap := h1.map (algebraMap ℝ (Matrix m m ℝ)) hcont_alg
        simpa only [Function.comp_def, smul_eq_mul, map_mul, map_pow, Algebra.smul_def] using
          hmap
      have h3 : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹) • (algebraMap ℝ (Matrix m m ℝ) t) ^ n)
          (NormedSpace.exp (algebraMap ℝ (Matrix m m ℝ) t)) :=
        NormedSpace.exp_series_hasSum_exp' _
      exact h3.unique h2
    rw [matrixMixedPadeDenom_def, matrixMixedPadeNum_def, hsmul,
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply, hexp,
      ← map_mul, ← map_sub, Algebra.algebraMap_eq_smul_one]
    simp
  have hreal_O : (fun t : ℝ ↦
      (Polynomial.mixedPadeExpDenom L M α).eval t * Real.exp t -
        (Polynomial.mixedPadeExpNum L M α).eval t) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ (L + M + 2)) := by
    obtain ⟨C, hC⟩ := hbig.bound
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC] with t ht
    rw [hscalar t, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (pow_nonneg (abs_nonneg t) _),
      ← Real.norm_eq_abs, ← norm_pow] at ht
    exact ht
  exact not_isBigO_mixedPadeExp_real_succ hLM hα hreal_O

end MatrixOperatorNorm

end BanachError

/-! ### Dynamic Pencils and Unconditional Mixed-Order Padé Invertibility -/

section DynamicPencils

private lemma det_fromBlocks_stateSpace {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M Minv C K : Matrix n n R} (hMinv : Minv * M = 1) (dt r : R) :
    (Matrix.fromBlocks (r • (1 : Matrix n n R) + dt • (Minv * C))
        (dt ^ 2 • (Minv * K)) (-1) (r • (1 : Matrix n n R))).det =
      Minv.det * (r ^ 2 • M + (r * dt) • C + dt ^ 2 • K).det := by
  have hcomm : Commute (-1 : Matrix n n R) (r • (1 : Matrix n n R)) := by
    rw [← neg_one_smul R (1 : Matrix n n R)]
    exact ((Commute.one_left (1 : Matrix n n R)).smul_right r).smul_left (-1)
  rw [Matrix.det_fromBlocks_of_commute_bottom hcomm]
  have hquad :
      (r • (1 : Matrix n n R) + dt • (Minv * C)) * (r • (1 : Matrix n n R)) -
          (dt ^ 2 • (Minv * K)) * (-1) =
        Minv * (r ^ 2 • M + (r * dt) • C + dt ^ 2 • K) := by
    calc
      (r • (1 : Matrix n n R) + dt • (Minv * C)) * (r • (1 : Matrix n n R)) -
          (dt ^ 2 • (Minv * K)) * (-1)
          = r • (r • (1 : Matrix n n R) + dt • (Minv * C)) + dt ^ 2 • (Minv * K) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_one, sub_neg_eq_add]
      _ = (r * r) • (1 : Matrix n n R) + (r * dt) • (Minv * C) + dt ^ 2 • (Minv * K) := by
            rw [smul_add, smul_smul, smul_smul, mul_comm r dt]
      _ = r ^ 2 • (Minv * M) + (r * dt) • (Minv * C) + dt ^ 2 • (Minv * K) := by
            rw [hMinv, ← sq]
      _ = Minv * (r ^ 2 • M + (r * dt) • C + dt ^ 2 • K) := by
            simp only [Matrix.mul_add, Matrix.mul_smul]
  rw [hquad, Matrix.det_mul]

/-- Determinant factorization for the real state-space resolvent pencil (`eq:realRootEq5`):
for invertible `M`,
$\det(r\mathbf{I} - \mathbf{A}) = \det(\mathbf{M}^{-1})
\det(r^2\mathbf{M} + r\Delta t\mathbf{C} + \Delta t^2\mathbf{K})$. -/
theorem det_sub_stateSpaceMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : IsUnit M) (dt r : ℝ) :
    (r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - stateSpaceMatrix M C K dt).det =
      M⁻¹.det * (r ^ 2 • M + (r * dt) • C + dt ^ 2 • K).det := by
  have hMinv : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hblk :
      r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - stateSpaceMatrix M C K dt =
        Matrix.fromBlocks (r • (1 : Matrix n n ℝ) + dt • (M⁻¹ * C))
          (dt ^ 2 • (M⁻¹ * K)) (-1) (r • (1 : Matrix n n ℝ)) := by
    rw [stateSpaceMatrix_def]
    ext (i | i) (j | j) <;>
      by_cases hij : i = j <;> simp [sub_eq_add_neg, hij]
  rw [hblk]
  exact det_fromBlocks_stateSpace hMinv dt r

/-- Determinant factorization for the complexified state-space resolvent pencil
(`eq:ComplexRoot_sln_y1`): for invertible real `M` and `r : ℂ`,
$\det(r\mathbf{I} - \mathbf{A}_{\mathbb{C}}) = \det(\mathbf{M}_{\mathbb{C}}^{-1})
\det(r^2\mathbf{M}_{\mathbb{C}} + r\Delta t\mathbf{C}_{\mathbb{C}} +
\Delta t^2\mathbf{K}_{\mathbb{C}})$. -/
theorem det_sub_stateSpaceMatrix_map {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : IsUnit M) (dt : ℝ) (r : ℂ) :
    (r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) -
        (stateSpaceMatrix M C K dt).map (algebraMap ℝ ℂ)).det =
      (M.map (algebraMap ℝ ℂ))⁻¹.det *
        (r ^ 2 • M.map (algebraMap ℝ ℂ) + (r * (dt : ℂ)) • C.map (algebraMap ℝ ℂ) +
          (dt : ℂ) ^ 2 • K.map (algebraMap ℝ ℂ)).det := by
  let fC : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hMinv_real : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hMinv_map : (M⁻¹).map fC * M.map fC = 1 := by
    rw [← Matrix.map_mul, hMinv_real, Matrix.map_one fC (map_zero fC) (map_one fC)]
  have hinv_eq : (M.map fC)⁻¹ = (M⁻¹).map fC := Matrix.inv_eq_left_inv hMinv_map
  have hblk :
      r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - (stateSpaceMatrix M C K dt).map fC =
        Matrix.fromBlocks
          (r • (1 : Matrix n n ℂ) + (dt : ℂ) • ((M.map fC)⁻¹ * C.map fC))
          ((dt : ℂ) ^ 2 • ((M.map fC)⁻¹ * K.map fC)) (-1) (r • (1 : Matrix n n ℂ)) := by
    rw [stateSpaceMatrix_def, hinv_eq]
    ext (i | i) (j | j) <;>
      by_cases hij : i = j <;>
      simp [fC, sub_eq_add_neg, hij, Matrix.mul_apply, Finset.mul_sum]
  rw [hblk]
  exact det_fromBlocks_stateSpace (hinv_eq ▸ hMinv_map) (dt : ℂ) r

private lemma star_dotProduct_map_mulVec_of_isHermitian {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℂ) :
    star x ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ x) =
      (((fun i ↦ (x i).re) ⬝ᵥ (A *ᵥ fun i ↦ (x i).re) +
        (fun i ↦ (x i).im) ⬝ᵥ (A *ᵥ fun i ↦ (x i).im) : ℝ) : ℂ) := by
  have hsym : ∀ i j : n, A j i = A i j := fun i j ↦ by
    have hij := congrFun (congrFun hA.eq i) j
    simpa [Matrix.conjTranspose_apply] using hij
  apply Complex.ext
  · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      Complex.im_sum, Complex.mul_im, neg_mul, sub_neg_eq_add]
    rw [Finset.sum_add_distrib]
  · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.im_sum,
      Complex.re_sum, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero, neg_mul]
    have ha_sum : (∑ i : n, (x i).re * ∑ j : n, A i j * (x j).im) =
        ∑ i : n, ∑ j : n, A i j * (x i).re * (x j).im :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hb_sum : (∑ i : n, (x i).im * ∑ j : n, A i j * (x j).re) =
        ∑ i : n, ∑ j : n, A i j * (x i).im * (x j).re :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h1 :
        (∑ i : n, ((x i).re * ∑ j : n, A i j * (x j).im +
            -((x i).im * ∑ j : n, A i j * (x j).re))) =
          (∑ i : n, ∑ j : n, A i j * (x i).re * (x j).im) -
            (∑ i : n, ∑ j : n, A i j * (x i).im * (x j).re) := by
      simp_rw [← sub_eq_add_neg]
      rw [Finset.sum_sub_distrib, ha_sum, hb_sum]
    rw [h1, sub_eq_zero, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym i j]
    ring

/-- Invertibility of the complex quadratic structural pencil
$r^2\mathbf{M} + r\Delta t\mathbf{C} + \Delta t^2\mathbf{K}$ whenever $\mathbf{M}$ is positive
definite, $\mathbf{C}, \mathbf{K}$ are positive semidefinite, $\Delta t \ge 0$, and
$\mathrm{Re}\,r > 0$. -/
theorem isUnit_quadraticPencil_complex_of_re_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {dt : ℝ} (hdt : 0 ≤ dt) {r : ℂ} (hr : 0 < r.re) :
    IsUnit (r ^ 2 • M.map (algebraMap ℝ ℂ) + (r * (dt : ℂ)) • C.map (algebraMap ℝ ℂ) +
      (dt : ℂ) ^ 2 • K.map (algebraMap ℝ ℂ)) := by
  let P : Matrix n n ℂ :=
    r ^ 2 • M.map (algebraMap ℝ ℂ) + (r * (dt : ℂ)) • C.map (algebraMap ℝ ℂ) +
      (dt : ℂ) ^ 2 • K.map (algebraMap ℝ ℂ)
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : P *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  by_contra hne
  have hv0 : x - y ≠ 0 := sub_ne_zero.mpr hne
  let v : n → ℂ := x - y
  let vr : n → ℝ := fun i ↦ (v i).re
  let vi : n → ℝ := fun i ↦ (v i).im
  have hvr_or_vi : vr ≠ 0 ∨ vi ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  let a : ℝ := vr ⬝ᵥ (M *ᵥ vr) + vi ⬝ᵥ (M *ᵥ vi)
  let c0 : ℝ := vr ⬝ᵥ (C *ᵥ vr) + vi ⬝ᵥ (C *ᵥ vi)
  let k0 : ℝ := vr ⬝ᵥ (K *ᵥ vr) + vi ⬝ᵥ (K *ᵥ vi)
  have ha_pos : 0 < a := by
    rcases hvr_or_vi with hvr | hvi
    · exact add_pos_of_pos_of_nonneg (by simpa using hM.dotProduct_mulVec_pos hvr)
        (by simpa using hM.posSemidef.dotProduct_mulVec_nonneg vi)
    · exact add_pos_of_nonneg_of_pos (by simpa using hM.posSemidef.dotProduct_mulVec_nonneg vr)
        (by simpa using hM.dotProduct_mulVec_pos hvi)
  have hc_nn : 0 ≤ c0 := add_nonneg (by simpa using hC.dotProduct_mulVec_nonneg vr)
    (by simpa using hC.dotProduct_mulVec_nonneg vi)
  have hk_nn : 0 ≤ k0 := add_nonneg (by simpa using hK.dotProduct_mulVec_nonneg vr)
    (by simpa using hK.dotProduct_mulVec_nonneg vi)
  have hquad0 : r ^ 2 * (a : ℂ) + r * ((dt * c0 : ℝ) : ℂ) + ((dt ^ 2 * k0 : ℝ) : ℂ) = 0 := by
    have hdot : star v ⬝ᵥ (P *ᵥ v) = 0 := by rw [hsub, dotProduct_zero]
    dsimp [P] at hdot
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul] at hdot
    simp only [smul_eq_mul, ← Complex.coe_algebraMap] at hdot
    rw [star_dotProduct_map_mulVec_of_isHermitian hM.isHermitian v,
      star_dotProduct_map_mulVec_of_isHermitian hC.isHermitian v,
      star_dotProduct_map_mulVec_of_isHermitian hK.isHermitian v] at hdot
    simp only [Complex.coe_algebraMap] at hdot
    dsimp only [a, c0, k0, vr, vi]
    push_cast at hdot ⊢
    linear_combination hdot
  have him : r.im * (2 * a * r.re + dt * c0) = 0 := by
    have him0 := congrArg Complex.im hquad0
    simp only [Complex.add_im, Complex.mul_im, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, add_zero, Complex.zero_im] at him0
    linarith
  have hrim0 : r.im = 0 := by
    have hpos : 0 < 2 * a * r.re + dt * c0 :=
      add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hdt hc_nn)
    exact (mul_eq_zero.mp him).resolve_right hpos.ne'
  have hre0 := congrArg Complex.re hquad0
  simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, hrim0, Complex.zero_re] at hre0
  have hpos_re : 0 < a * r.re ^ 2 + dt * c0 * r.re + dt ^ 2 * k0 := by
    have h1 : 0 < a * r.re ^ 2 := mul_pos ha_pos (sq_pos_of_pos hr)
    have h2 : 0 ≤ dt * c0 * r.re := mul_nonneg (mul_nonneg hdt hc_nn) hr.le
    have h3 : 0 ≤ dt ^ 2 * k0 := mul_nonneg (sq_nonneg dt) hk_nn
    linarith
  linarith

/-- Invertibility of the real quadratic structural pencil
$r^2\mathbf{M} + r\Delta t\mathbf{C} + \Delta t^2\mathbf{K}$ whenever $\mathbf{M}$ is positive
definite, $\mathbf{C}, \mathbf{K}$ are positive semidefinite, $\Delta t \ge 0$, and $r > 0$. -/
theorem isUnit_quadraticPencil_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {dt r : ℝ} (hdt : 0 ≤ dt) (hr : 0 < r) :
    IsUnit (r ^ 2 • M + (r * dt) • C + dt ^ 2 • K) :=
  (((hM.smul (sq_pos_of_pos hr)).add_posSemidef (hC.smul (mul_nonneg hr.le hdt))).add_posSemidef
    (hK.smul (sq_nonneg dt))).isUnit

/-- Right-half-plane invertibility of the complexified state-space resolvent
$r\mathbf{I} - \mathbf{A}_{\mathbb{C}}$ for $\mathrm{Re}\,r > 0$ when $\mathbf{M}$ is positive
definite, $\mathbf{C}, \mathbf{K}$ are positive semidefinite, and $\Delta t \ge 0$. -/
theorem isUnit_sub_stateSpaceMatrix_complex_of_re_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {dt : ℝ} (hdt : 0 ≤ dt) {r : ℂ} (hr : 0 < r.re) :
    IsUnit (r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) -
      (stateSpaceMatrix M C K dt).map (algebraMap ℝ ℂ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_sub_stateSpaceMatrix_map hM.isUnit dt r, isUnit_iff_ne_zero]
  have hMmap : IsUnit (M.map (algebraMap ℝ ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change ((algebraMap ℝ ℂ).mapMatrix M).det ≠ 0
    rw [← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp
      hM.isUnit))
  have hMinv : (M.map (algebraMap ℝ ℂ))⁻¹.det ≠ 0 := by
    exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_nonsing_inv_iff.mpr hMmap))
  have hquad :
      (r ^ 2 • M.map (algebraMap ℝ ℂ) + (r * (dt : ℂ)) • C.map (algebraMap ℝ ℂ) +
        (dt : ℂ) ^ 2 • K.map (algebraMap ℝ ℂ)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_quadraticPencil_complex_of_re_pos hM hC hK hdt hr))
  exact mul_ne_zero hMinv hquad

/-- Invertibility of the real state-space resolvent $r\mathbf{I} - \mathbf{A}$ for every $r > 0$
when $\mathbf{M}$ is positive definite, $\mathbf{C}, \mathbf{K}$ are positive semidefinite, and
$\Delta t \ge 0$. -/
theorem isUnit_sub_stateSpaceMatrix_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : M.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef)
    {dt r : ℝ} (hdt : 0 ≤ dt) (hr : 0 < r) :
    IsUnit (r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) - stateSpaceMatrix M C K dt) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_sub_stateSpaceMatrix hM.isUnit dt r, isUnit_iff_ne_zero]
  have hMinv : M⁻¹.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_nonsing_inv_iff.mpr hM.isUnit))
  have hquad : (r ^ 2 • M + (r * dt) • C + dt ^ 2 • K).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_quadraticPencil_of_pos hM hC hK hdt hr))
  exact mul_ne_zero hMinv hquad

/-- **Unconditional Invertibility of the Mixed-Order Padé Denominator Matrix**: for all
$1 \le M$, $M - 2 \le L \le M$, $\alpha \in [0, 1]$, positive definite mass matrix `M₀`,
positive semidefinite damping and stiffness matrices `C`, `K`, and step size $\Delta t \ge 0$,
`matrixMixedPadeDenom L M α (stateSpaceMatrix M₀ C K dt)` is invertible. -/
theorem isUnit_matrixMixedPadeDenom_stateSpaceMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L) (hLM : L ≤ M) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {M₀ C K : Matrix n n ℝ}
    (hM₀ : M₀.PosDef) (hC : C.PosSemidef) (hK : K.PosSemidef) {dt : ℝ} (hdt : 0 ≤ dt) :
    IsUnit (matrixMixedPadeDenom L M α (stateSpaceMatrix M₀ C K dt)) := by
  rw [matrixMixedPadeDenom_def, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  let fC : ℝ →+* ℂ := algebraMap ℝ ℂ
  let A : Matrix (n ⊕ n) (n ⊕ n) ℝ := stateSpaceMatrix M₀ C K dt
  let Ac : Matrix (n ⊕ n) (n ⊕ n) ℂ := A.map fC
  let Q : ℝ[X] := Polynomial.mixedPadeExpDenom L M α
  let Qc : ℂ[X] := Q.map fC
  have haeval_map : (aeval A Q).map fC = aeval Ac Qc := by
    have hcomp : fC.mapMatrix.comp (algebraMap ℝ (Matrix (n ⊕ n) (n ⊕ n) ℝ)) =
        (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ)).comp fC := by
      ext r i j
      by_cases hij : i = j <;> simp [fC, Algebra.algebraMap_eq_smul_one, hij]
    change fC.mapMatrix (Q.eval₂ (algebraMap ℝ (Matrix (n ⊕ n) (n ⊕ n) ℝ)) A) =
      (Q.map fC).eval₂ (algebraMap ℂ (Matrix (n ⊕ n) (n ⊕ n) ℂ)) Ac
    rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map]
    rfl
  have hdet_c : (aeval Ac Qc).det = 0 := by
    rw [← haeval_map]
    change (fC.mapMatrix (aeval A Q)).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  have hsplit : Qc = Polynomial.C Qc.leadingCoeff *
      (Qc.roots.map fun r ↦ X - Polynomial.C r).prod :=
    (IsAlgClosed.splits Qc).eq_prod_roots
  let f : ℂ[X] →* ℂ := Matrix.detMonoidHom.comp (aeval Ac).toRingHom.toMonoidHom
  have hdet_prod : (aeval Ac Qc).det =
      f (Polynomial.C Qc.leadingCoeff) *
        (Qc.roots.map fun r ↦ f (X - Polynomial.C r)).prod := by
    change f Qc = _
    nth_rw 1 [hsplit]
    rw [map_mul, map_multiset_prod, Multiset.map_map]
    rfl
  have hQc_ne : Qc ≠ 0 := by
    intro h0
    have hlc : Qc.coeff M = 0 := by rw [h0, coeff_zero]
    dsimp [Qc, Q] at hlc
    rw [Polynomial.coeff_map, Polynomial.coeff_M_mixedPadeExpDenom, map_pow, map_neg,
      map_one] at hlc
    exact pow_ne_zero M (neg_ne_zero.mpr one_ne_zero) hlc
  have hlead_ne : Qc.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQc_ne
  have hf_lead : f (Polynomial.C Qc.leadingCoeff) ≠ 0 := by
    change (aeval Ac (Polynomial.C Qc.leadingCoeff)).det ≠ 0
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hlead_ne
  have hf_roots : ∀ r ∈ Qc.roots, f (X - Polynomial.C r) ≠ 0 := by
    intro r hr
    have hroot : aeval r Q = 0 := by
      have hQc_root : Qc.IsRoot r := (Polynomial.mem_roots hQc_ne).mp hr
      simpa [Qc, aeval_def, eval_map] using hQc_root
    have hr_pos : 0 < r.re := by
      by_contra! hle
      exact Polynomial.aeval_mixedPadeExpDenom_ne_zero hM hML hLM hα0 hα1 hle hroot
    have hunit := isUnit_sub_stateSpaceMatrix_complex_of_re_pos hM₀ hC hK hdt hr_pos
    have hdet_sub : (r • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - Ac).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    change (aeval Ac (X - Polynomial.C r)).det ≠ 0
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, ← neg_sub (r • 1) Ac,
      Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet_sub
  have hprod_ne : (Qc.roots.map fun r ↦ f (X - Polynomial.C r)).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨r, hr, hfr⟩ := Multiset.mem_map.mp h0
    exact hf_roots r hr hfr
  exact mul_ne_zero hf_lead hprod_ne (hdet_prod.symm.trans hdet_c)

/-- Non-vacuity witness for `isUnit_matrixMixedPadeDenom_stateSpaceMatrix` on the non-commuting
`Fin 2` coupled structural system `(coupledMassTwo, coupledDampTwo, coupledStiffTwo)`. -/
theorem isUnit_matrixMixedPadeDenom_coupledTwo {L M : ℕ} (hM : 1 ≤ M) (hML : M - 2 ≤ L)
    (hLM : L ≤ M) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {dt : ℝ} (hdt : 0 ≤ dt) :
    IsUnit (matrixMixedPadeDenom L M α
      (stateSpaceMatrix coupledMassTwo coupledDampTwo coupledStiffTwo dt)) :=
  isUnit_matrixMixedPadeDenom_stateSpaceMatrix hM hML hLM hα0 hα1
    posDef_coupledMassTwo posDef_coupledDampTwo.posSemidef posDef_coupledStiffTwo.posSemidef hdt

end DynamicPencils

end Papers.arxiv_2206_04183
