module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2211_16291.ClosedLoopCertificates
public import Papers.arxiv_2211_16291.UnstableSISOModalTruncation

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Counterexamples for `Erratum 2b` and `Erratum 2c` (`arxiv.tex` §5.2 & Appendix C.3)

This module formalizes compiling minimal SISO counterexamples for:

1. **`Erratum 2b` (`theorem_modal_truncation_SISO_erratum2b_counterexample`, `arxiv.tex:1041,
   1047, 1054`, Theorem 3)**: with `G = 1/(s + 2)`, `K_r = -1/(s + 1)`, and purely imaginary mode
   `Δ = (-1/2)s / (s² + 1)`, `(G, K, K_r, Δ)` are minimal, `K` internally stabilizes `G`,
   Algorithm 3 prefers truncating the imaginary modes `±i` (`1/4 < 1`), `Δ` has no mode at `0`,
   and `(1 - X Δ)⁻¹ ∈ RH_∞` holds, yet `Δ` has imaginary poles at `±i`, so `Δ ∉ RL_∞`, `Δ ∉ RL₂`,
   `ω ↦ σ_max(Δ(jω))` is unbounded on `ℝ`, and `(1 + X Δ)⁻¹ ∉ RL_∞`.
2. **`Erratum 2c` (`theorem_modal_truncation_SISO_erratum2c_counterexample`, `arxiv.tex:1062–1064,
   2203, 2215`, Theorem 3 & Appendix C.3)**: with `G = 20/(s + 1)`, `K_r = -1/(s + 10)`, and
   `Δ = (-1/20)/(s + 20)`, `(G, K, K_r)` are minimal, both `K` and `K_r` internally stabilize `G`,
   `(1 ± X Δ)⁻¹ ∈ RH_∞`, Algorithm 3 prefers truncating `Δ` (`1/400 < 1/10`), yet:
   - `Erratum 2c(i)`: `Y ∉ RH₂` and `ω ↦ ‖Y(jω)‖_F²` is not integrable (`‖Y‖_{H₂}` diverges);
   - `Erratum 2c(ii)`: the printed bound `arxiv.tex:2203` for `‖K_r (1 - G K_r)⁻¹ G‖_{H₂}` using
     `‖K Y‖_{H₂}` instead of `‖K X‖_{H₂}` is strictly violated under both signs `(1 ± X Δ)⁻¹`;
   while the repaired bound (`theorem_modal_truncation_SISO_lqg_bound`) holds.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

section Helpers

private lemma complex_firstOrder_entry (a b c : ℂ) :
    complexTransferMatrix !![a] !![b] !![c] 0 0 =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (b * c)) /
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a) := by
  rw [complexTransferMatrix_def]
  set P : Matrix (Fin 1) (Fin 1) (RatFunc ℂ) :=
    (RatFunc.X : RatFunc ℂ) • (1 : Matrix (Fin 1) (Fin 1) (RatFunc ℂ)) -
      (!![a] : Matrix (Fin 1) (Fin 1) ℂ).map (algebraMap ℂ (RatFunc ℂ))
  have hP0 : P 0 0 = RatFunc.X - RatFunc.C a := by simp [P, RatFunc.algebraMap_eq_C]
  have hP_ne : P 0 0 ≠ 0 := by
    rw [hP0, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)
  have hPinv : P⁻¹ 0 0 = (P 0 0)⁻¹ := by
    have hmul : P * Matrix.of (fun _ _ : Fin 1 ↦ (P 0 0)⁻¹) = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_unique]
      simp [mul_inv_cancel₀ hP_ne]
    rw [Matrix.inv_eq_right_inv hmul]; rfl
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply, Fintype.sum_unique]
  simp only [Fin.default_eq_zero, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero]
  change _ * P⁻¹ 0 0 * _ = _
  rw [hPinv, hP0]
  simp only [RatFunc.algebraMap_eq_C, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    map_mul]
  ring

private lemma evalComplexEntry_firstOrder {a b c s : ℂ} (hs : s ≠ a) :
    evalComplexEntry (complexTransferMatrix !![a] !![b] !![c] 0 0) s = (b * c) / (s - a) := by
  rw [complex_firstOrder_entry]
  set z : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (b * c)) /
    algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a)
  have hxa : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hmul : z.num * (Polynomial.X - Polynomial.C a) = Polynomial.C (b * c) * z.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hxa).mpr rfl
  have hev := congrArg (Polynomial.eval s) hmul
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
  have hdvd : z.denom ∣ Polynomial.X - Polynomial.C a := (RatFunc.denom_dvd hxa).2 ⟨_, rfl⟩
  have hz_ne : z.denom.eval s ≠ 0 := fun hz0 ↦ by
    obtain ⟨q, hq⟩ := hdvd
    have h0 := congrArg (Polynomial.eval s) hq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hz0, zero_mul] at h0
    exact hs (sub_eq_zero.mp h0)
  rw [evalComplexEntry_def, RatFunc.eval, Polynomial.eval₂_eq_eval_map,
    Polynomial.eval₂_eq_eval_map, Polynomial.map_id, Polynomial.map_id,
    div_eq_div_iff hz_ne (sub_ne_zero.mpr hs)]
  exact hev

private lemma complexHInfNorm_firstOrder_eq {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    complexHInfNorm (complexTransferMatrix !![(-a : ℂ)] !![(b : ℂ)] !![(c : ℂ)]) =
      |b * c| / a := by
  set F := complexTransferMatrix !![(-a : ℂ)] !![(b : ℂ)] !![(c : ℂ)]
  have hne : ∀ ω : ℝ, Complex.I * (ω : ℂ) ≠ (-a : ℂ) := fun ω h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_self, Complex.neg_re] at hre
    linarith
  have hpt : ∀ ω : ℝ, matrixOpNorm (evalComplexTransfer F (Complex.I * ω)) ≤ |b * c| / a := by
    intro ω
    rw [siso_matrixOpNorm_eq_norm, evalComplexTransfer_def, Matrix.map_apply]
    change ‖evalComplexEntry (F 0 0) (Complex.I * ω)‖ ≤ _
    rw [evalComplexEntry_firstOrder (hne ω), norm_div]
    have hnum : ‖(b : ℂ) * (c : ℂ)‖ = |b * c| := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    have hden : a ≤ ‖Complex.I * (ω : ℂ) - (-a : ℂ)‖ := by
      have hre : (Complex.I * (ω : ℂ) - (-a : ℂ)).re = a := by simp
      calc a = |(Complex.I * (ω : ℂ) - (-a : ℂ)).re| := by rw [hre, abs_of_pos ha]
        _ ≤ ‖Complex.I * (ω : ℂ) - (-a : ℂ)‖ := Complex.abs_re_le_norm _
    rw [hnum]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ha hden
  refine le_antisymm (ciSup_le hpt) ?_
  have hbdd :
      BddAbove (Set.range fun ω : ℝ ↦ matrixOpNorm (evalComplexTransfer F (Complex.I * ω))) :=
    ⟨|b * c| / a, Set.forall_mem_range.mpr hpt⟩
  have h0 := le_ciSup hbdd (0 : ℝ)
  have hval : matrixOpNorm (evalComplexTransfer F (Complex.I * ((0 : ℝ) : ℂ))) = |b * c| / a := by
    rw [siso_matrixOpNorm_eq_norm, evalComplexTransfer_def, Matrix.map_apply]
    change ‖evalComplexEntry (F 0 0) (Complex.I * ((0 : ℝ) : ℂ))‖ = _
    rw [evalComplexEntry_firstOrder (hne 0), Complex.ofReal_zero, mul_zero, zero_sub, neg_neg]
    rw [norm_div, ← Complex.ofReal_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha]
  rwa [← hval]

private lemma intPoly_two (a0 a1 : ℤ) :
    intPoly ![a0, a1] = (a0 : ℝ[X]) + (a1 : ℝ[X]) * Polynomial.X := by
  rw [intPoly_def, Fin.sum_univ_two]
  have h0 : (![a0, a1] : Fin 2 → ℤ) 0 = a0 := rfl
  have h1 : (![a0, a1] : Fin 2 → ℤ) 1 = a1 := rfl
  simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, h0, h1,
    map_intCast]

private lemma intPoly_three (a0 a1 a2 : ℤ) :
    intPoly ![a0, a1, a2] =
      (a0 : ℝ[X]) + (a1 : ℝ[X]) * Polynomial.X + (a2 : ℝ[X]) * Polynomial.X ^ 2 := by
  rw [intPoly_def, Fin.sum_univ_three]
  have h0 : (![a0, a1, a2] : Fin 3 → ℤ) 0 = a0 := rfl
  have h1 : (![a0, a1, a2] : Fin 3 → ℤ) 1 = a1 := rfl
  have h2 : (![a0, a1, a2] : Fin 3 → ℤ) 2 = a2 := rfl
  simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
    h0, h1, h2, map_intCast]

private lemma intPoly_four (a0 a1 a2 a3 : ℤ) :
    intPoly ![a0, a1, a2, a3] =
      (a0 : ℝ[X]) + (a1 : ℝ[X]) * Polynomial.X + (a2 : ℝ[X]) * Polynomial.X ^ 2 +
        (a3 : ℝ[X]) * Polynomial.X ^ 3 := by
  rw [intPoly_def, Fin.sum_univ_four]
  have h0 : (![a0, a1, a2, a3] : Fin 4 → ℤ) 0 = a0 := rfl
  have h1 : (![a0, a1, a2, a3] : Fin 4 → ℤ) 1 = a1 := rfl
  have h2 : (![a0, a1, a2, a3] : Fin 4 → ℤ) 2 = a2 := rfl
  have h3 : (![a0, a1, a2, a3] : Fin 4 → ℤ) 3 = a3 := rfl
  simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, h0, h1, h2, h3, map_intCast]

private lemma intPoly_five (a0 a1 a2 a3 a4 : ℤ) :
    intPoly ![a0, a1, a2, a3, a4] =
      (a0 : ℝ[X]) + (a1 : ℝ[X]) * Polynomial.X + (a2 : ℝ[X]) * Polynomial.X ^ 2 +
        (a3 : ℝ[X]) * Polynomial.X ^ 3 + (a4 : ℝ[X]) * Polynomial.X ^ 4 := by
  rw [intPoly_def, Fin.sum_univ_five]
  have h0 : (![a0, a1, a2, a3, a4] : Fin 5 → ℤ) 0 = a0 := rfl
  have h1 : (![a0, a1, a2, a3, a4] : Fin 5 → ℤ) 1 = a1 := rfl
  have h2 : (![a0, a1, a2, a3, a4] : Fin 5 → ℤ) 2 = a2 := rfl
  have h3 : (![a0, a1, a2, a3, a4] : Fin 5 → ℤ) 3 = a3 := rfl
  have h4 : (![a0, a1, a2, a3, a4] : Fin 5 → ℤ) 4 = a4 := rfl
  simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    h0, h1, h2, h3, h4, map_intCast]

end Helpers

/-! ### 1. Counterexample for `Erratum 2b` (`arxiv.tex` lines 1041, 1047, 1054, Theorem 3) -/

section Erratum2bCounterexample

/-- Integer plant state matrix `A` for the `Erratum 2b` counterexample. -/
def err2bA_z : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
/-- Integer plant input matrix `B` for the `Erratum 2b` counterexample. -/
def err2bB_z : Matrix (Fin 1) (Fin 1) ℤ := !![1]
/-- Integer plant output matrix `C` for the `Erratum 2b` counterexample. -/
def err2bC_z : Matrix (Fin 1) (Fin 1) ℤ := !![1]

/-- Integer controller state matrix `A_K` for the `Erratum 2b` counterexample. -/
def err2bAK_z : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 0; 0, 0, -1; 0, 1, 0]
/-- Integer controller input matrix `B_K` for the `Erratum 2b` counterexample. -/
def err2bBK_z : Matrix (Fin 3) (Fin 1) ℤ := !![1; 1; 0]
/-- Integer controller output matrix `C_K` (`2` scaled) for `Erratum 2b`. -/
def err2bCK_z : Matrix (Fin 1) (Fin 3) ℤ := !![-2, -1, 0]

/-- Integer reduced controller state matrix `A_{K,r}` for `Erratum 2b`. -/
def err2bAKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![-1]
/-- Integer reduced controller input matrix `B_{K,r}` for `Erratum 2b`. -/
def err2bBKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![1]
/-- Integer reduced controller output matrix `C_{K,r}` for `Erratum 2b`. -/
def err2bCKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![-1]

/-- Integer truncated mode state matrix `A_Δ` for `Erratum 2b`. -/
def err2bAd_z : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
/-- Integer truncated mode input matrix `B_Δ` for `Erratum 2b`. -/
def err2bBd_z : Matrix (Fin 2) (Fin 1) ℤ := !![1; 0]
/-- Integer truncated mode output matrix `C_Δ` (`2` scaled) for `Erratum 2b`. -/
def err2bCd_z : Matrix (Fin 1) (Fin 2) ℤ := !![-1, 0]

/-- Plant state matrix `A` for the `Erratum 2b` counterexample. -/
def err2bA : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2bA_z
/-- Plant input matrix `B` for the `Erratum 2b` counterexample. -/
def err2bB : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2bB_z
/-- Plant output matrix `C` for the `Erratum 2b` counterexample. -/
def err2bC : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2bC_z

/-- Controller state matrix `A_K` for the `Erratum 2b` counterexample. -/
def err2bAK : Matrix (Fin 3) (Fin 3) ℝ := matScaled 1 err2bAK_z
/-- Controller input matrix `B_K` for the `Erratum 2b` counterexample. -/
def err2bBK : Matrix (Fin 3) (Fin 1) ℝ := matScaled 1 err2bBK_z
/-- Controller output matrix `C_K` for the `Erratum 2b` counterexample. -/
def err2bCK : Matrix (Fin 1) (Fin 3) ℝ := matScaled 2 err2bCK_z

/-- Reduced controller state matrix `A_{K,r}` for the `Erratum 2b` counterexample. -/
def err2bAKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2bAKr_z
/-- Reduced controller input matrix `B_{K,r}` for the `Erratum 2b` counterexample. -/
def err2bBKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2bBKr_z
/-- Reduced controller output matrix `C_{K,r}` for the `Erratum 2b` counterexample. -/
def err2bCKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2bCKr_z

/-- Truncated mode state matrix `A_Δ` for the `Erratum 2b` counterexample. -/
def err2bAd : Matrix (Fin 2) (Fin 2) ℝ := matScaled 1 err2bAd_z
/-- Truncated mode input matrix `B_Δ` for the `Erratum 2b` counterexample. -/
def err2bBd : Matrix (Fin 2) (Fin 1) ℝ := matScaled 1 err2bBd_z
/-- Truncated mode output matrix `C_Δ` for the `Erratum 2b` counterexample. -/
def err2bCd : Matrix (Fin 1) (Fin 2) ℝ := matScaled 2 err2bCd_z

private def cert2b_Mz : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-4, -2, -1, 0; 2, -2, 0, 0; 2, 0, 0, -2; 0, 0, 2, 0]
private def cert2b_Lz : Matrix (Fin 4) (Fin 4) ℤ := !![
  5296050150, 0, 0, 0;
  -1688595700, 5296050150, 0, 0;
  9824556800, -1148403225, 5296050150, 0;
  -1151315250, 6900220800, 3313414776, 5296050150]
private def cert2b_dz : Fin 4 → ℤ :=
  ![182713730175, 124418801350, 309399105000, 583212898512]
private def cert2b_Sz : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private def cert2b_inv_Mz : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-3, -5, -4, -3; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]
private def cert2b_inv_Lz : Matrix (Fin 4) (Fin 4) ℤ := !![
  1778677615, 0, 0, 0;
  3940455024, 1778677615, 0, 0;
  3885726482, 2129809045, 1778677615, 0;
  465192607, 1251980470, 1341824055, 1778677615]
private def cert2b_inv_dz : Fin 4 → ℤ :=
  ![6800826175, 30968306457, 31953792195, 17692569180]
private def cert2b_inv_Sz : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private def cDK2b_z : Fin 4 → ℤ := ![1, 1, 1, 1]
private def cNK2b_z : Fin 3 → ℤ := ![-2, -1, -3]
private def QK2b_z : Matrix (Fin 3) (Fin 1) (Fin 3 → ℤ) :=
  Matrix.of fun i _ ↦ match i with
    | 0 => ![1, 0, 1]
    | 1 => ![0, 1, 1]
    | 2 => ![1, 1, 0]

private def cDd2b_z : Fin 3 → ℤ := ![1, 0, 1]
private def cNd2b_z : Fin 2 → ℤ := ![0, -1]
private def Qd2b_z : Matrix (Fin 2) (Fin 1) (Fin 2 → ℤ) :=
  Matrix.of fun i _ ↦ match i with
    | 0 => ![0, 1]
    | 1 => ![1, 0]

private def cN2b_inv_z : Fin 5 → ℤ := ![6, 7, 9, 6, 2]
private def cD2b_inv_z : Fin 5 → ℤ := ![3, 4, 5, 3, 1]

private lemma err2b_K_split :
    transferMatrix err2bAK err2bBK err2bCK =
      transferMatrix err2bAKr err2bBKr err2bCKr + transferMatrix err2bAd err2bBd err2bCd := by
  have hA : err2bAK.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks err2bAKr 0 0 err2bAd := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, err2bAK, err2bAKr, err2bAd, matScaled_def, err2bAK_z, err2bAKr_z,
        err2bAd_z]
  have hB : err2bBK.reindex finSumFinEquiv.symm (Equiv.refl (Fin 1)) =
      Matrix.fromRows err2bBKr err2bBd := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, err2bBK, err2bBKr, err2bBd, matScaled_def, err2bBK_z, err2bBKr_z,
        err2bBd_z]
  have hC : err2bCK.reindex (Equiv.refl (Fin 1)) finSumFinEquiv.symm =
      Matrix.fromCols err2bCKr err2bCd := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, err2bCK, err2bCKr, err2bCd, matScaled_def, err2bCK_z, err2bCKr_z,
        err2bCd_z]
  rw [← transferMatrix_reindex_eq (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3)
      err2bAK err2bBK err2bCK, hA, hB, hC]
  exact transferMatrix_fromBlocks_diag err2bAKr err2bAd err2bBKr err2bBd err2bCKr err2bCd

private lemma cert2b_inv_charpoly :
    (matScaled 1 cert2b_inv_Mz).charpoly = intPoly cD2b_inv_z := by
  have hM : matScaled 1 cert2b_inv_Mz =
      !![(-3 : ℝ), -5, -4, -3; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matScaled_def, cert2b_inv_Mz]
  set M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(-3 : ℝ), -5, -4, -3; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]
  have hc00 : M.charmatrix 0 0 = Polynomial.X + 3 := by
    rw [Matrix.charmatrix_apply_eq]; simp [M, map_ofNat]
  have hc01 : M.charmatrix 0 1 = 5 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M, map_ofNat]
  have hc02 : M.charmatrix 0 2 = 4 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M, map_ofNat]
  have hc03 : M.charmatrix 0 3 = 3 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M, map_ofNat]
  have hc10 : M.charmatrix 1 0 = -1 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
  have hc11 : M.charmatrix 1 1 = Polynomial.X := by
    rw [Matrix.charmatrix_apply_eq]; simp [M]
  have hc12 : M.charmatrix 1 2 = 0 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
  have hc13 : M.charmatrix 1 3 = 0 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
  have hc20 : M.charmatrix 2 0 = 0 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
  have hc21 : M.charmatrix 2 1 = -1 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
  have hc22 : M.charmatrix 2 2 = Polynomial.X := by
    rw [Matrix.charmatrix_apply_eq]; simp [M]
  have hc23 : M.charmatrix 2 3 = 0 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
  have hc30 : M.charmatrix 3 0 = 0 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
  have hc31 : M.charmatrix 3 1 = 0 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
  have hc32 : M.charmatrix 3 2 = -1 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide)]; simp [M]
  have hc33 : M.charmatrix 3 3 = Polynomial.X := by
    rw [Matrix.charmatrix_apply_eq]; simp [M]
  have hfs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hfs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hfs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have hsa00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hsa01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hsa02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hsa10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hsa11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hsa12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hsa20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hsa21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hsa22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hsa30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hsa31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hsa32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  rw [hM]
  change M.charpoly = _
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, even_two, Even.neg_one_pow, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    show (-1 : ℝ[X]) ^ 3 = -1 by norm_num, Matrix.det_fin_three, Matrix.submatrix_apply,
    hfs0, hfs1, hfs2,
    hsa00, hsa01, hsa02, hsa10, hsa11, hsa12, hsa20, hsa21, hsa22, hsa30, hsa31, hsa32,
    hc00, hc01, hc02, hc03, hc10, hc11, hc12, hc13, hc20, hc21, hc22, hc23,
    hc30, hc31, hc32, hc33]
  dsimp only [cD2b_inv_z]
  rw [intPoly_five]
  norm_num
  ring

/-- **Counterexample for `Erratum 2b` (`arxiv.tex:1041, 1047, 1054`, Theorem 3)**:
with `G = 1/(s + 2)`, `K = -1/(s + 1) + (-1/2)s / (s² + 1)`, and `K_r = -1/(s + 1)`, all objects
are minimal, `K` internally stabilizes `G`, `Δ = (-1/2)s / (s² + 1)` has no mode at `0`, the
imaginary modes `±i` have smaller importance (`1/4 < 1`) than `-1`, and `(1 - X Δ)⁻¹ ∈ RH_∞` holds,
yet `Δ` has imaginary poles at `±i`, so `Δ ∉ RL_∞`, `Δ ∉ RL₂`, `ω ↦ ‖Δ(jω)‖` is unbounded on
`ℝ`, and `(1 + X Δ)⁻¹ ∉ RL_∞` (`∉ RH_∞`). -/
theorem theorem_modal_truncation_SISO_erratum2b_counterexample :
    let G := transferMatrix err2bA err2bB err2bC
    let K := transferMatrix err2bAK err2bBK err2bCK
    let K_r := transferMatrix err2bAKr err2bBKr err2bCKr
    let X := (1 - G * K)⁻¹ * G
    let Δ := K - K_r
    err2bA.IsControllable err2bB ∧ err2bA.IsObservable err2bC ∧
    err2bAK.IsControllable err2bBK ∧ err2bAK.IsObservable err2bCK ∧
    err2bAKr.IsControllable err2bBKr ∧ err2bAKr.IsObservable err2bCKr ∧
    err2bAd.IsControllable err2bBd ∧ err2bAd.IsObservable err2bCd ∧
    IsInternallyStabilizing err2bA err2bB err2bC err2bAK err2bBK err2bCK ∧
    K = K_r + transferMatrix err2bAd err2bBd err2bCd ∧
    modalModeImportance 1 Complex.I !![(1 : ℂ)] !![(-1 / 4 : ℂ)] <
      modalModeImportance 1 (-1 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] ∧
    modalModeImportance 1 (-Complex.I) !![(1 : ℂ)] !![(-1 / 4 : ℂ)] <
      modalModeImportance 1 (-1 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] ∧
    (denomPolyℂ (Δ 0 0)).eval 0 ≠ 0 ∧
    MemRHInf (1 - X * Δ)⁻¹ ∧
    ¬ HasNoImagPole Δ ∧
    ¬ MemRLInf Δ ∧
    ¬ MemRL2 Δ ∧
    ¬ BddAbove (Set.range fun ω : ℝ ↦ matrixOpNorm (evalTransfer Δ (Complex.I * ω))) ∧
    ¬ MemRLInf (1 + X * Δ)⁻¹ ∧
    ¬ MemRHInf (1 + X * Δ)⁻¹ := by
  intro G K K_r X Δ
  have hGc : err2bA.IsControllable err2bB :=
    isControllable_of_int_det1 (by decide) (by decide) err2bA_z err2bB_z (by decide)
  have hGo : err2bA.IsObservable err2bC :=
    isObservable_of_int_det1 (by decide) (by decide) err2bA_z err2bC_z (by decide)
  have hKc : err2bAK.IsControllable err2bBK :=
    isControllable_of_int_det3 (by decide) (by decide) err2bAK_z err2bBK_z (by decide)
  have hKo : err2bAK.IsObservable err2bCK :=
    isObservable_of_int_det3 (by decide) (by decide) err2bAK_z err2bCK_z (by decide)
  have hKrc : err2bAKr.IsControllable err2bBKr :=
    isControllable_of_int_det1 (by decide) (by decide) err2bAKr_z err2bBKr_z (by decide)
  have hKro : err2bAKr.IsObservable err2bCKr :=
    isObservable_of_int_det1 (by decide) (by decide) err2bAKr_z err2bCKr_z (by decide)
  have hdc : err2bAd.IsControllable err2bBd :=
    isControllable_of_int_det2 (by decide) (by decide) err2bAd_z err2bBd_z (by decide)
  have hdo : err2bAd.IsObservable err2bCd :=
    isObservable_of_int_det2 (by decide) (by decide) err2bAd_z err2bCd_z (by decide)
  have hstab := isHurwitzStable_closedLoopA_of_int_lyapunov (kM := 2) (kA := 1) (kB := 1)
    (kC := 1) (kAK := 1) (kBK := 1) (kCK := 2) (kL := 5296050150) (kS := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    err2bA_z err2bB_z err2bC_z err2bAK_z err2bBK_z err2bCK_z
    cert2b_Mz cert2b_Lz cert2b_dz cert2b_Sz (by decide) (by decide)
  have hΔ_eq : Δ = transferMatrix err2bAd err2bBd err2bCd := by
    dsimp only [Δ, K, K_r]; rw [err2b_K_split]; abel
  have hΔ_rf : Δ 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (-Polynomial.X) /
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 2 * (Polynomial.X ^ 2 + 1)) := by
    have hd := transferMatrix_siso_eq_div_of_intPoly (kM := 1) (kB := 1) (kC := 2)
      (by decide) (by decide) (by decide) err2bAd_z err2bBd_z err2bCd_z
      cDd2b_z cNd2b_z Qd2b_z (intPoly_ne_zero_of_exists (2 : Fin 3) (by decide)) (by decide)
    have hd_num : intPoly cNd2b_z = -Polynomial.X := by
      dsimp only [cNd2b_z]; rw [intPoly_two]; norm_num
    have hd_den : intPoly cDd2b_z = Polynomial.X ^ 2 + 1 := by
      dsimp only [cDd2b_z]; rw [intPoly_three]; norm_num; ring
    have hc1 : Polynomial.C ((1 : ℤ) : ℝ) = 1 := by norm_num
    have hc2 : Polynomial.C (((1 * 2 : ℤ) : ℝ)) = Polynomial.C 2 := by norm_num
    rw [hΔ_eq]
    change transferMatrix (matScaled 1 err2bAd_z) (matScaled 1 err2bBd_z)
        (matScaled 2 err2bCd_z) 0 0 = _
    rw [hd, hd_num, hd_den, hc1, hc2, one_mul]
  have hΔ0 : (denomPolyℂ (Δ 0 0)).eval 0 ≠ 0 := by
    rw [hΔ_rf]
    have hden_ne : Polynomial.C (2 : ℝ) * (Polynomial.X ^ 2 + 1) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
      simp at hc
    have hdvd : (algebraMap ℝ[X] (RatFunc ℝ) (-Polynomial.X) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 2 * (Polynomial.X ^ 2 + 1))).denom ∣
        Polynomial.C 2 * (Polynomial.X ^ 2 + 1) :=
      (RatFunc.denom_dvd hden_ne).2 ⟨-Polynomial.X, rfl⟩
    refine evalEntry_denom_dvd hdvd ?_
    simp
  have hmod_stable : modalModeImportance 1 (-1 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] = 1 := by
    have hre : (-1 : ℂ).re < 0 := by norm_num
    rw [modalModeImportance_def, ite_eq_left_iff.mpr fun h ↦ absurd hre h]
    have hjb : Matrix.upperJordanBlock 1 (-1 : ℂ) = !![(-(1 : ℝ) : ℂ)] := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
    have hB_eq : !![(1 : ℂ)] = !![((1 : ℝ) : ℂ)] := by ext i j; simp
    have hC_eq : !![(-1 : ℂ)] = !![((-1 : ℝ) : ℂ)] := by ext i j; simp
    rw [hjb, hB_eq, hC_eq, complexHInfNorm_firstOrder_eq (a := 1) (by norm_num) 1 (-1)]
    norm_num
  have hmod_i : modalModeImportance 1 Complex.I !![(1 : ℂ)] !![(-1 / 4 : ℂ)] = 1 / 4 := by
    have hre : ¬ (Complex.I).re < 0 := by norm_num
    rw [modalModeImportance_def, ite_eq_right_iff.mpr fun h ↦ absurd h hre]
    have hinv : (Matrix.upperJordanBlock 1 Complex.I)⁻¹ = !![(-Complex.I)] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [Matrix.mul_apply]
    rw [hinv, siso_matrixOpNorm_eq_norm]
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Matrix.of_apply,
      Matrix.cons_val_zero]
    norm_num
  have hmod_ni : modalModeImportance 1 (-Complex.I) !![(1 : ℂ)] !![(-1 / 4 : ℂ)] = 1 / 4 := by
    have hre : ¬ (-Complex.I).re < 0 := by norm_num
    rw [modalModeImportance_def, ite_eq_right_iff.mpr fun h ↦ absurd h hre]
    have hinv : (Matrix.upperJordanBlock 1 (-Complex.I))⁻¹ = !![(Complex.I)] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [Matrix.mul_apply]
    rw [hinv, siso_matrixOpNorm_eq_norm]
    simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Matrix.of_apply,
      Matrix.cons_val_zero]
    norm_num
  have hmod_lt1 : modalModeImportance 1 Complex.I !![(1 : ℂ)] !![(-1 / 4 : ℂ)] <
      modalModeImportance 1 (-1 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] := by
    rw [hmod_i, hmod_stable]; norm_num
  have hmod_lt2 : modalModeImportance 1 (-Complex.I) !![(1 : ℂ)] !![(-1 / 4 : ℂ)] <
      modalModeImportance 1 (-1 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] := by
    rw [hmod_ni, hmod_stable]; norm_num
  have hG0 : G 0 0 = 1 / algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + 2) := by
    have hG_m : G = transferMatrix !![(-2 : ℝ)] !![1] !![1] := by
      dsimp only [G, err2bA, err2bB, err2bC, matScaled_def, err2bA_z, err2bB_z, err2bC_z]
      congr 1 <;> ext i j <;> simp
    have h1 : Polynomial.C ((1 : ℝ) * 1) = 1 := by norm_num
    have h2 : Polynomial.X - Polynomial.C (-2 : ℝ) = Polynomial.X + 2 := by
      rw [Polynomial.C_neg, map_ofNat, sub_neg_eq_add]
    rw [hG_m, firstOrder_transfer_entry, h1, h2, map_one]
  have hK0 : K 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (intPoly cNK2b_z) /
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 2 * intPoly cDK2b_z) := by
    have hk := transferMatrix_siso_eq_div_of_intPoly (kM := 1) (kB := 1) (kC := 2)
      (by decide) (by decide) (by decide) err2bAK_z err2bBK_z err2bCK_z
      cDK2b_z cNK2b_z QK2b_z (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)) (by decide)
    have hk1 : Polynomial.C ((1 : ℤ) : ℝ) = 1 := by norm_num
    have hk2 : Polynomial.C (((1 * 2 : ℤ) : ℝ)) = Polynomial.C 2 := by norm_num
    dsimp only [K, err2bAK, err2bBK, err2bCK]
    rw [hk, hk1, hk2, one_mul]
  have hX0 : X 0 0 = algebraMap ℝ[X] (RatFunc ℝ)
      (Polynomial.C 2 * (Polynomial.X + 1) * (Polynomial.X ^ 2 + 1)) /
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly cN2b_inv_z) := by
    have hG_sp := isStrictlyProper_transferMatrix err2bA err2bB err2bC
    have hK_sp := isStrictlyProper_transferMatrix err2bAK err2bBK err2bCK
    have h1GK := isUnit_one_sub_feedback hG_sp hK_sp.isProper
    have hY_d : (1 - G * K)⁻¹ 0 0 = (1 - G 0 0 * K 0 0)⁻¹ := by
      have h1X_d : (1 - G * K) 0 0 = 1 - G 0 0 * K 0 0 := by
        rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_unique]; rfl
      have hy := congrFun (congrFun (Matrix.mul_nonsing_inv (1 - G * K)
        ((Matrix.isUnit_iff_isUnit_det _).mp h1GK.1)) 0) 0
      rw [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Matrix.one_apply_eq,
        h1X_d, mul_comm] at hy
      exact eq_inv_of_mul_eq_one_left hy
    have hX_d : X 0 0 = G 0 0 / (1 - G 0 0 * K 0 0) := by
      change ((1 - G * K)⁻¹ * G) 0 0 = _
      rw [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, hY_d, div_eq_inv_mul]
    rw [hX_d, hG0, hK0]
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have hDK : intPoly cDK2b_z = (Polynomial.X + 1) * (Polynomial.X ^ 2 + 1) := by
      dsimp only [cDK2b_z]; rw [intPoly_four]; norm_num; ring
    have hNK : intPoly cNK2b_z = -3 * Polynomial.X ^ 2 - Polynomial.X - 2 := by
      dsimp only [cNK2b_z]; rw [intPoly_three]; norm_num; ring
    have hN2b : intPoly cN2b_inv_z =
        2 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 +
          7 * Polynomial.X + 6 := by
      dsimp only [cN2b_inv_z]; rw [intPoly_five]; norm_num; ring
    have hD_prod : Polynomial.X + 2 ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0; simp at hc
    have hDK_r0 : Polynomial.C (2 : ℝ) * intPoly cDK2b_z ≠ 0 := mul_ne_zero
      (Polynomial.C_ne_zero.mpr (by norm_num))
      (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide))
    have hx2_ne : φ (Polynomial.X + 2) ≠ 0 := RatFunc.algebraMap_ne_zero hD_prod
    have h2DK_ne : φ (Polynomial.C 2 * intPoly cDK2b_z) ≠ 0 := RatFunc.algebraMap_ne_zero hDK_r0
    have hN2b_ne : φ (intPoly cN2b_inv_z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (4 : Fin 5) (by decide))
    have halg : (Polynomial.X + 2) * (Polynomial.C 2 * intPoly cDK2b_z) - intPoly cNK2b_z =
        intPoly cN2b_inv_z := by
      have hC2 : Polynomial.C (2 : ℝ) = 2 := map_ofNat Polynomial.C 2
      rw [hDK, hNK, hN2b, hC2]; ring
    have hden_eq : (1 : RatFunc ℝ) - (1 / φ (Polynomial.X + 2)) *
        (φ (intPoly cNK2b_z) / φ (Polynomial.C 2 * intPoly cDK2b_z)) =
        φ (intPoly cN2b_inv_z) /
          (φ (Polynomial.X + 2) * φ (Polynomial.C 2 * intPoly cDK2b_z)) := by
      rw [eq_div_iff (mul_ne_zero hx2_ne h2DK_ne)]
      have hm := congrArg φ halg
      rw [map_sub, map_mul] at hm
      rw [← hm, sub_mul, one_mul]
      congr 1
      field_simp [hx2_ne, h2DK_ne]
    rw [hden_eq]
    field_simp [hx2_ne, h2DK_ne, hN2b_ne]
    rw [hDK, ← mul_assoc]
  have hXΔ0 : (X * Δ) 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (-Polynomial.X * (Polynomial.X + 1)) /
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly cN2b_inv_z) := by
    rw [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, hX0, hΔ_rf]
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have hN2b_ne : φ (intPoly cN2b_inv_z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (4 : Fin 5) (by decide))
    have h2ne : Polynomial.C (2 : ℝ) * (Polynomial.X ^ 2 + 1) ≠ 0 := mul_ne_zero
      (Polynomial.C_ne_zero.mpr (by norm_num)) fun h0 ↦ by
        have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0; simp at hc
    have hx21_ne : φ (Polynomial.C 2 * (Polynomial.X ^ 2 + 1)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero h2ne
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hN2b_ne hx21_ne) hN2b_ne,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    ring
  have hInv_sub_rf : (1 - X * Δ)⁻¹ 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (intPoly cN2b_inv_z) /
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 2 * intPoly cD2b_inv_z) := by
    have hinv_d : ((1 - X * Δ)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) 0 0 =
        (1 - (X * Δ) 0 0)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
      have hadj : (1 - X * Δ).adjugate = 1 := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.adjugate_fin_one]
      have hdet : (1 - X * Δ).det = 1 - (X * Δ) 0 0 := by
        rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq]; rfl
      rw [hadj, hdet, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hinv_d, hXΔ0]
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have hN2b_ne : φ (intPoly cN2b_inv_z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (4 : Fin 5) (by decide))
    have halg : intPoly cN2b_inv_z - (-Polynomial.X * (Polynomial.X + 1)) =
        Polynomial.C 2 * intPoly cD2b_inv_z := by
      have h1 : intPoly cN2b_inv_z =
          2 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 +
            7 * Polynomial.X + 6 := by
        dsimp only [cN2b_inv_z]; rw [intPoly_five]; norm_num; ring
      have h2 : intPoly cD2b_inv_z =
          Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 + 5 * Polynomial.X ^ 2 +
            4 * Polynomial.X + 3 := by
        dsimp only [cD2b_inv_z]; rw [intPoly_five]; norm_num; ring
      have hC2 : Polynomial.C (2 : ℝ) = 2 := map_ofNat Polynomial.C 2
      rw [h1, h2, hC2]; ring
    have hsub : (1 : RatFunc ℝ) - φ (-Polynomial.X * (Polynomial.X + 1)) /
          φ (intPoly cN2b_inv_z) =
        φ (Polynomial.C 2 * intPoly cD2b_inv_z) / φ (intPoly cN2b_inv_z) := by
      rw [eq_div_iff hN2b_ne, sub_mul, one_mul, div_mul_cancel₀ _ hN2b_ne, ← map_sub, halg]
    rw [hsub, inv_div]
  have hinv_hurw : (matScaled 1 cert2b_inv_Mz).IsHurwitzStable :=
    isHurwitzStable_of_int_lyapunov (kM := 1) (kL := 1778677615) (kS := 1) (by decide)
      cert2b_inv_Mz cert2b_inv_Lz cert2b_inv_dz cert2b_inv_Sz (by decide)
  have hInv_sub_rhinf : MemRHInf (1 - X * Δ)⁻¹ := by
    have hdeg : (intPoly cN2b_inv_z).degree ≤
        (Polynomial.C 2 * intPoly cD2b_inv_z).degree := by
      have hdn : (intPoly cN2b_inv_z).natDegree = 4 := by
        refine le_antisymm (Nat.lt_succ_iff.mp (natDegree_intPoly_lt (by decide) _))
          (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [coeff_intPoly]; norm_num [cN2b_inv_z]
      have hdd : (Polynomial.C (2 : ℝ) * intPoly cD2b_inv_z).natDegree = 4 := by
        rw [Polynomial.natDegree_C_mul (by norm_num)]
        refine le_antisymm (Nat.lt_succ_iff.mp (natDegree_intPoly_lt (by decide) _))
          (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [coeff_intPoly]; norm_num [cD2b_inv_z]
      have hden_ne : Polynomial.C (2 : ℝ) * intPoly cD2b_inv_z ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num))
          (intPoly_ne_zero_of_exists (4 : Fin 5) (by decide))
      rw [Polynomial.degree_eq_natDegree (intPoly_ne_zero_of_exists (4 : Fin 5) (by decide)),
        Polynomial.degree_eq_natDegree hden_ne, hdn, hdd]
    have hdvd : Polynomial.C 2 * intPoly cD2b_inv_z ∣ (matScaled 1 cert2b_inv_Mz).charpoly := by
      refine ⟨Polynomial.C (1 / 2 : ℝ), ?_⟩
      rw [cert2b_inv_charpoly, mul_comm, ← mul_assoc, ← Polynomial.C_mul]
      norm_num
    exact memRHInf_siso_of_rat_div_isHurwitz hinv_hurw hInv_sub_rf hdeg hdvd
  have hΔ_not_im : ¬ HasNoImagPole Δ := by
    intro him
    have him1 := him 0 0 1
    have hcop : IsCoprime (Polynomial.X ^ 2 + 1) (-Polynomial.X : ℝ[X]) :=
      ⟨1, Polynomial.X, by ring⟩
    set f := Δ 0 0
    have hden_ne : Polynomial.C (2 : ℝ) * (Polynomial.X ^ 2 + 1) ≠ 0 := by
      intro h0; have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0; simp at hc
    have hmul := (RatFunc.num_mul_eq_mul_denom_iff hden_ne).mpr hΔ_rf
    have hdvd : Polynomial.X ^ 2 + 1 ∣ (-Polynomial.X) * f.denom :=
      ⟨f.num * Polynomial.C 2, by rw [← hmul]; ring⟩
    have hdvd_den : Polynomial.X ^ 2 + 1 ∣ f.denom := hcop.dvd_of_dvd_mul_left hdvd
    obtain ⟨q, hq⟩ := hdvd_den
    apply him1
    rw [denomPolyℂ_def, hq, Polynomial.map_mul, Polynomial.eval_mul]
    simp
  have hΔ_not_rlinf : ¬ MemRLInf Δ := fun h ↦ hΔ_not_im h.2
  have hΔ_not_rl2 : ¬ MemRL2 Δ := fun h ↦ hΔ_not_im h.2
  have hΔ_not_bdd :
      ¬ BddAbove (Set.range fun ω : ℝ ↦ matrixOpNorm (evalTransfer Δ (Complex.I * ω))) := by
    rintro ⟨B, hB⟩
    set M : ℝ := max B 0 + 1
    set ε : ℝ := min (1 / 2) (1 / (16 * M))
    have hM_pos : 0 < M := by positivity
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_M : ε ≤ 1 / (16 * M) := min_le_right _ _
    set ω : ℝ := 1 - ε
    have hω_ge : 1 / 2 ≤ ω := by dsimp only [ω]; linarith
    have hω_lt : ω < 1 := by dsimp only [ω]; linarith
    have hden_pos : 0 < 1 - ω ^ 2 := by nlinarith
    have hden_eval :
        ((Polynomial.C (2 : ℝ) * (Polynomial.X ^ 2 + 1)).map Complex.ofRealHom).eval
          (Complex.I * ω) ≠ 0 := by
      have hre : (((Polynomial.C (2 : ℝ) * (Polynomial.X ^ 2 + 1)).map Complex.ofRealHom).eval
          (Complex.I * ω)).re = 2 * (1 - ω ^ 2) := by
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
          Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
          Complex.ofRealHom_eq_coe]
        rw [mul_pow, Complex.I_sq]
        simp [sq]; ring
      intro h0
      rw [h0, Complex.zero_re] at hre
      linarith
    have hpt := hB ⟨ω, rfl⟩
    dsimp only at hpt
    rw [siso_matrixOpNorm_eq_norm, evalTransfer_apply, Fin.default_eq_zero, hΔ_rf,
      evalEntry_algebraMap_div hden_eval, norm_div] at hpt
    have hnum_norm : ‖((-Polynomial.X : ℝ[X]).map Complex.ofRealHom).eval (Complex.I * ω)‖ =
        ω := by
      simp only [Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_neg, Polynomial.eval_X,
        norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ ω)]
    have hden_norm : ‖((Polynomial.C (2 : ℝ) * (Polynomial.X ^ 2 + 1)).map Complex.ofRealHom).eval
        (Complex.I * ω)‖ = 2 * (1 - ω ^ 2) := by
      have heq : ((Polynomial.C (2 : ℝ) * (Polynomial.X ^ 2 + 1)).map Complex.ofRealHom).eval
          (Complex.I * ω) = ((2 * (1 - ω ^ 2) : ℝ) : ℂ) := by
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
          Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
          Complex.ofRealHom_eq_coe]
        rw [mul_pow, Complex.I_sq]
        push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hnum_norm, hden_norm] at hpt
    have hlow : M < ω / (2 * (1 - ω ^ 2)) := by
      have h1ω2 : 1 - ω ^ 2 ≤ 2 * ε := by dsimp only [ω]; nlinarith [sq_nonneg ε]
      have h8 : 8 * M * ε ≤ 1 / 2 := by
        calc 8 * M * ε ≤ 8 * M * (1 / (16 * M)) := mul_le_mul_of_nonneg_left hε_le_M (by positivity)
          _ = 1 / 2 := by field_simp [hM_pos.ne']; norm_num
      have hlt : M * (2 * (1 - ω ^ 2)) < ω := by
        calc M * (2 * (1 - ω ^ 2)) ≤ M * (2 * (2 * ε)) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1ω2 zero_le_two)
                hM_pos.le
          _ = 4 * M * ε := by ring
          _ ≤ 1 / 4 := by linarith
          _ < ω := by linarith
      exact (lt_div_iff₀ (by linarith)).mpr hlt
    have hMB : B < M := by simp only [M]; linarith [le_max_left B 0]
    linarith
  have hInv_add_pole :
      (denomPolyℂ (((1 + X * Δ)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) 0 0)).eval
        (Complex.I * (1 : ℝ)) = 0 := by
    have hinv_add_rf : (1 + X * Δ)⁻¹ 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (intPoly cN2b_inv_z) /
        algebraMap ℝ[X] (RatFunc ℝ)
          (Polynomial.C 2 * (Polynomial.X ^ 2 + 1) *
            (Polynomial.X ^ 2 + 3 * Polynomial.X + 3)) := by
      have hinv_d : ((1 + X * Δ)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) 0 0 =
          (1 + (X * Δ) 0 0)⁻¹ := by
        rw [Matrix.inv_def, Ring.inverse_eq_inv]
        have hadj : (1 + X * Δ).adjugate = 1 := by
          ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.adjugate_fin_one]
        have hdet : (1 + X * Δ).det = 1 + (X * Δ) 0 0 := by
          rw [Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq]; rfl
        rw [hadj, hdet, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [hinv_d, hXΔ0]
      set φ := algebraMap ℝ[X] (RatFunc ℝ)
      have hN2b_ne : φ (intPoly cN2b_inv_z) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (4 : Fin 5) (by decide))
      have halg : intPoly cN2b_inv_z + (-Polynomial.X * (Polynomial.X + 1)) =
          Polynomial.C 2 * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + 3 * Polynomial.X + 3) := by
        have h1 : intPoly cN2b_inv_z =
            2 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 +
              7 * Polynomial.X + 6 := by
          dsimp only [cN2b_inv_z]; rw [intPoly_five]; norm_num; ring
        have hC2 : Polynomial.C (2 : ℝ) = 2 := map_ofNat Polynomial.C 2
        rw [h1, hC2]; ring
      have hadd : (1 : RatFunc ℝ) + φ (-Polynomial.X * (Polynomial.X + 1)) /
            φ (intPoly cN2b_inv_z) =
          φ (Polynomial.C 2 * (Polynomial.X ^ 2 + 1) *
              (Polynomial.X ^ 2 + 3 * Polynomial.X + 3)) / φ (intPoly cN2b_inv_z) := by
        rw [eq_div_iff hN2b_ne, add_mul, one_mul, div_mul_cancel₀ _ hN2b_ne, ← map_add, halg]
      rw [hadd, inv_div]
    have hden_ne : Polynomial.C (2 : ℝ) * (Polynomial.X ^ 2 + 1) *
        (Polynomial.X ^ 2 + 3 * Polynomial.X + 3) ≠ 0 := by
      intro h0; have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0; simp at hc
    set g := (1 + X * Δ)⁻¹ 0 0
    have hmul := (RatFunc.num_mul_eq_mul_denom_iff hden_ne).mpr hinv_add_rf
    have hN2b : intPoly cN2b_inv_z =
        2 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 +
          7 * Polynomial.X + 6 := by
      dsimp only [cN2b_inv_z]; rw [intPoly_five]; norm_num; ring
    have hcop : IsCoprime (Polynomial.X ^ 2 + 1) (intPoly cN2b_inv_z) := by
      refine ⟨Polynomial.C (1 / 2 : ℝ) *
          (2 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 + 13 * Polynomial.X + 8),
        -(Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)), ?_⟩
      rw [hN2b]
      have hcalc : Polynomial.C (1 / 2 : ℝ) *
            (2 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 + 13 * Polynomial.X + 8) *
            (Polynomial.X ^ 2 + 1) +
          -(Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)) *
            (2 * Polynomial.X ^ 4 + 6 * Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 +
              7 * Polynomial.X + 6) =
          Polynomial.C (1 / 2 : ℝ) * 2 := by ring
      rw [hcalc, ← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]
      norm_num
    have hdvd : Polynomial.X ^ 2 + 1 ∣ intPoly cN2b_inv_z * g.denom :=
      ⟨g.num * Polynomial.C 2 * (Polynomial.X ^ 2 + 3 * Polynomial.X + 3),
        by rw [← hmul]; ring⟩
    obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hdvd
    rw [denomPolyℂ_def, hq, Polynomial.map_mul, Polynomial.eval_mul]
    simp
  have hInv_add_not_rlinf : ¬ MemRLInf (1 + X * Δ)⁻¹ := fun h ↦ h.2 0 0 1 hInv_add_pole
  have hInv_add_not_rhinf : ¬ MemRHInf (1 + X * Δ)⁻¹ := fun h ↦
    h.2 0 0 (Complex.I * (1 : ℝ)) (by simp) hInv_add_pole
  exact ⟨hGc, hGo, hKc, hKo, hKrc, hKro, hdc, hdo, hstab, err2b_K_split, hmod_lt1, hmod_lt2,
    hΔ0, hInv_sub_rhinf, hΔ_not_im, hΔ_not_rlinf, hΔ_not_rl2, hΔ_not_bdd, hInv_add_not_rlinf,
    hInv_add_not_rhinf⟩

end Erratum2bCounterexample

/-! ### 2. Counterexample for `Erratum 2c(i)–(ii)` (`arxiv.tex:1062–1064, 2203, 2215`) -/

section Erratum2cCounterexample

/-- Integer plant state matrix `A` for the `Erratum 2c` counterexample. -/
def err2cA_z : Matrix (Fin 1) (Fin 1) ℤ := !![-1]
/-- Integer plant input matrix `B` for the `Erratum 2c` counterexample. -/
def err2cB_z : Matrix (Fin 1) (Fin 1) ℤ := !![1]
/-- Integer plant output matrix `C` for the `Erratum 2c` counterexample. -/
def err2cC_z : Matrix (Fin 1) (Fin 1) ℤ := !![20]

/-- Integer controller state matrix `A_K` for the `Erratum 2c` counterexample. -/
def err2cAK_z : Matrix (Fin 2) (Fin 2) ℤ := !![-10, 0; 0, -20]
/-- Integer controller input matrix `B_K` for the `Erratum 2c` counterexample. -/
def err2cBK_z : Matrix (Fin 2) (Fin 1) ℤ := !![1; 1]
/-- Integer controller output matrix `C_K` (`20` scaled) for `Erratum 2c`. -/
def err2cCK_z : Matrix (Fin 1) (Fin 2) ℤ := !![-20, -1]

/-- Integer reduced controller state matrix `A_{K,r}` for `Erratum 2c`. -/
def err2cAKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![-10]
/-- Integer reduced controller input matrix `B_{K,r}` for `Erratum 2c`. -/
def err2cBKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![1]
/-- Integer reduced controller output matrix `C_{K,r}` for `Erratum 2c`. -/
def err2cCKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![-1]

/-- Plant state matrix `A` for the `Erratum 2c` counterexample. -/
def err2cA : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2cA_z
/-- Plant input matrix `B` for the `Erratum 2c` counterexample. -/
def err2cB : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2cB_z
/-- Plant output matrix `C` for the `Erratum 2c` counterexample. -/
def err2cC : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2cC_z

/-- Controller state matrix `A_K` for the `Erratum 2c` counterexample. -/
def err2cAK : Matrix (Fin 2) (Fin 2) ℝ := matScaled 1 err2cAK_z
/-- Controller input matrix `B_K` for the `Erratum 2c` counterexample. -/
def err2cBK : Matrix (Fin 2) (Fin 1) ℝ := matScaled 1 err2cBK_z
/-- Controller output matrix `C_K` for the `Erratum 2c` counterexample. -/
def err2cCK : Matrix (Fin 1) (Fin 2) ℝ := matScaled 20 err2cCK_z

/-- Reduced controller state matrix `A_{K,r}` for the `Erratum 2c` counterexample. -/
def err2cAKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2cAKr_z
/-- Reduced controller input matrix `B_{K,r}` for the `Erratum 2c` counterexample. -/
def err2cBKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2cBKr_z
/-- Reduced controller output matrix `C_{K,r}` for the `Erratum 2c` counterexample. -/
def err2cCKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2cCKr_z

private def cert2c_Mz : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-20, -20, -1; 400, -200, 0; 400, 0, -400]
private def cert2c_Lz : Matrix (Fin 3) (Fin 3) ℤ := !![
  10042677230786082, 0, 0;
  22154434984700, 10042677230786082, 0;
  218059517100758, -149927504376861, 10042677230786082]
private def cert2c_dz : Fin 3 → ℤ :=
  ![1684379919037349402420400, 87479790676316308672840, 43024723573448478344841]
private def cert2c_Sz : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 0, 0, 1]

private def cert2cr_Mz : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -1; 20, -10]
private def cert2cr_Lz : Matrix (Fin 2) (Fin 2) ℤ := !![53, 0; 1, 53]
private def cert2cr_dz : Fin 2 → ℤ := ![14045, 843]
private def cert2cr_Sz : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]

private def cert2c_add_Mz : Matrix (Fin 3) (Fin 3) ℤ := !![-31, -250, -600; 1, 0, 0; 0, 1, 0]
private def cert2c_add_Lz : Matrix (Fin 3) (Fin 3) ℤ := !![
  834134214013, 0, 0;
  2101856964403, 834134214013, 0;
  39593839450, 1559159106503, 834134214013]
private def cert2c_add_dz : Fin 3 → ℤ :=
  ![9665113137768631, 3109432308877440600, 3863192891483970000]
private def cert2c_add_Sz : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 0, 0, 1]

private def cert2c_sub_Mz : Matrix (Fin 3) (Fin 3) ℤ := !![-31, -252, -620; 1, 0, 0; 0, 1, 0]
private def cert2c_sub_Lz : Matrix (Fin 3) (Fin 3) ℤ := !![
  2108093600109, 0, 0;
  5436223982419, 2108093600109, 0;
  96636576808, 4027006802595, 2108093600109]
private def cert2c_sub_dz : Fin 3 → ℤ :=
  ![10669061710151649, 3470060930874139220, 4518542010259519200]
private def cert2c_sub_Sz : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 0, 0, 1]

private def kP2c_1 : ℤ := 874862
private def P2c_1z : Matrix (Fin 3) (Fin 3) ℤ := !![
  169811, 260200, 148400;
  260200, 520400, 272400;
  148400, 272400, 148400]
private def kP2c_2 : ℤ := 349944800
private def P2c_2z : Matrix (Fin 3) (Fin 3) ℤ := !![
  548011, -546220, -35820;
  -546220, 16404800, 11276800;
  -35820, 11276800, 8712800]

private def kPr2c_1 : ℤ := 66
private def Pr2c_1z : Matrix (Fin 2) (Fin 2) ℤ := !![13, 20; 20, 40]
private def kPr2c_2 : ℤ := 660
private def Pr2c_2z : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, 31]

private def cDX2c_z : Fin 4 → ℤ := ![610, 251, 31, 1]
private def cD20X2c_z : Fin 4 → ℤ := ![12200, 5020, 620, 20]
private def cN20X2c_z : Fin 3 → ℤ := ![4000, 600, 20]
private def cN20KX2c_z : Fin 2 → ℤ := ![-8200, -420]
private def cNKX2c_z : Fin 2 → ℤ := ![-410, -21]
private def cDinv_add2c_z : Fin 4 → ℤ := ![600, 250, 31, 1]
private def cDinv_sub2c_z : Fin 4 → ℤ := ![620, 252, 31, 1]
private def Q2c_z : Matrix (Fin 3) (Fin 1) (Fin 3 → ℤ) :=
  Matrix.of fun i _ ↦ match i with
    | 0 => ![200, 30, 1]
    | 1 => ![400, 20, 0]
    | 2 => ![200, 20, 0]

private lemma err2c_K_split :
    transferMatrix err2cAK err2cBK err2cCK =
      transferMatrix err2cAKr err2cBKr err2cCKr +
        transferMatrix !![(-20 : ℝ)] !![1] !![(-1 / 20 : ℝ)] := by
  have hA : err2cAK.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks err2cAKr 0 0 !![(-20 : ℝ)] := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, err2cAK, err2cAKr, matScaled_def, err2cAK_z, err2cAKr_z]
  have hB : err2cBK.reindex finSumFinEquiv.symm (Equiv.refl (Fin 1)) =
      Matrix.fromRows err2cBKr !![(1 : ℝ)] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, err2cBK, err2cBKr, matScaled_def, err2cBK_z, err2cBKr_z]
  have hC : err2cCK.reindex (Equiv.refl (Fin 1)) finSumFinEquiv.symm =
      Matrix.fromCols err2cCKr !![(-1 / 20 : ℝ)] := by
    (ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, err2cCK, err2cCKr, matScaled_def, err2cCK_z, err2cCKr_z]);
      norm_num
  rw [← transferMatrix_reindex_eq (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
      err2cAK err2cBK err2cCK, hA, hB, hC]
  exact transferMatrix_fromBlocks_diag err2cAKr !![(-20 : ℝ)] err2cBKr !![1] err2cCKr !![-1 / 20]

private lemma charpoly_companion3 {a b c : ℤ} :
    (matScaled 1 (!![a, b, c; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ)).charpoly =
      intPoly ![-c, -b, -a, 1] := by
  have hM : matScaled 1 (!![a, b, c; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ) =
      !![(a : ℝ), (b : ℝ), (c : ℝ); 1, 0, 0; 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matScaled_def]
  rw [hM, Matrix.charpoly_fin_three]
  have htr : (!![(a : ℝ), (b : ℝ), (c : ℝ); 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).trace =
      (a : ℝ) := by
    simp [Matrix.trace, Fin.sum_univ_three]
  have hp2 :
      (!![(a : ℝ), (b : ℝ), (c : ℝ); 1, 0, 0; 0, 1, 0] :
        Matrix (Fin 3) (Fin 3) ℝ).principalMinorSum 2 = -(b : ℝ) := by
    rw [Matrix.principalMinorSum_two_fin_three]; simp
  have hdet :
      (!![(a : ℝ), (b : ℝ), (c : ℝ); 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).det =
      (c : ℝ) := by
    rw [Matrix.det_fin_three]; simp
  rw [htr, hp2, hdet, intPoly_four]
  simp only [Int.cast_neg, Int.cast_one, map_neg, map_intCast]
  ring

/-- **Counterexample for `Erratum 2c(i)–(ii)` (`arxiv.tex:1062–1064, 2203, 2215`, Theorem 3
and Appendix C.3)**: with `G = 20/(s + 1)`, `K = -1/(s + 10) + (-1/20)/(s + 20)`, and
`K_r = -1/(s + 10)`, `(G, K, K_r)` are minimal, both `K` and `K_r` internally stabilize `G`,
Algorithm 3 truncates `Δ = (-1/20)/(s + 20)` first (`1/400 < 1/10`), and `(1 ± X Δ)⁻¹ ∈ RH_∞`,
yet:
1. `Erratum 2c(i)`: `Y ∉ RH₂` and `ω ↦ ‖Y(jω)‖_F²` is non-integrable (`‖Y‖_{H₂}` diverges);
2. `Erratum 2c(ii)`: the printed sub-block inequality `arxiv.tex:2203` for
   `‖K_r (1 - G K_r)⁻¹ G‖_{H₂}` (which has `‖K Y‖_{H₂}` instead of `‖K X‖_{H₂}`) is strictly
   violated under **both** signs `(1 - X Δ)⁻¹` and `(1 + X Δ)⁻¹`;
whereas the repaired LQG bound (`theorem_modal_truncation_SISO_lqg_bound`) holds. -/
theorem theorem_modal_truncation_SISO_erratum2c_counterexample :
    let G := transferMatrix err2cA err2cB err2cC
    let K := transferMatrix err2cAK err2cBK err2cCK
    let K_r := transferMatrix err2cAKr err2cBKr err2cCKr
    let Y := (1 - G * K)⁻¹
    let X := Y * G
    let Δ := K - K_r
    err2cA.IsControllable err2cB ∧ err2cA.IsObservable err2cC ∧
    err2cAK.IsControllable err2cBK ∧ err2cAK.IsObservable err2cCK ∧
    err2cAKr.IsControllable err2cBKr ∧ err2cAKr.IsObservable err2cCKr ∧
    IsInternallyStabilizing err2cA err2cB err2cC err2cAK err2cBK err2cCK ∧
    IsInternallyStabilizing err2cA err2cB err2cC err2cAKr err2cBKr err2cCKr ∧
    modalModeImportance 1 (-20 : ℂ) !![(1 : ℂ)] !![(-1 / 20 : ℂ)] <
      modalModeImportance 1 (-10 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] ∧
    MemRHInf (1 + X * Δ)⁻¹ ∧
    MemRHInf (1 - X * Δ)⁻¹ ∧
    ¬ MemRH2 Y ∧
    ¬ MeasureTheory.Integrable (fun ω : ℝ ↦
      matrixFrobNormSq (evalTransfer Y (Complex.I * ω))) MeasureTheory.volume ∧
    h2Norm (K * Y) + hInfNorm (1 - X * Δ)⁻¹ * h2Norm X *
      (lInfNorm Δ * hInfNorm (K * X) + lInfNorm Δ) < h2Norm (K_r * (1 - G * K_r)⁻¹ * G) ∧
    h2Norm (K * Y) + hInfNorm (1 + X * Δ)⁻¹ * h2Norm X *
      (lInfNorm Δ * hInfNorm (K * X) + lInfNorm Δ) < h2Norm (K_r * (1 - G * K_r)⁻¹ * G) ∧
    lqgCost G K_r ≤ lInfNorm (1 + X * Δ)⁻¹ ^ 2 *
      (lqgCost G K + lqgModalS1 G K K_r + lqgModalS2 G K K_r) := by
  intro G K K_r Y X Δ
  have hGc : err2cA.IsControllable err2cB :=
    isControllable_of_int_det1 (by decide) (by decide) err2cA_z err2cB_z (by decide)
  have hGo : err2cA.IsObservable err2cC :=
    isObservable_of_int_det1 (by decide) (by decide) err2cA_z err2cC_z (by decide)
  have hKc : err2cAK.IsControllable err2cBK :=
    isControllable_of_int_det2 (by decide) (by decide) err2cAK_z err2cBK_z (by decide)
  have hKo : err2cAK.IsObservable err2cCK :=
    isObservable_of_int_det2 (by decide) (by decide) err2cAK_z err2cCK_z (by decide)
  have hKrc : err2cAKr.IsControllable err2cBKr :=
    isControllable_of_int_det1 (by decide) (by decide) err2cAKr_z err2cBKr_z (by decide)
  have hKro : err2cAKr.IsObservable err2cCKr :=
    isObservable_of_int_det1 (by decide) (by decide) err2cAKr_z err2cCKr_z (by decide)
  have hcl := lqgCost_eq_sum_traces_of_int_lyapunov (kM := 20) (kA := 1) (kB := 1)
    (kC := 1) (kAK := 1) (kBK := 1) (kCK := 20) (kL := 10042677230786082) (kS := 1)
    (kP₁ := kP2c_1) (kP₂ := kP2c_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) err2cA_z err2cB_z err2cC_z err2cAK_z err2cBK_z err2cCK_z
    cert2c_Mz cert2c_Lz cert2c_dz cert2c_Sz P2c_1z P2c_2z
    (by decide) (by decide) (by decide) (by decide)
  have hclr := lqgCost_eq_sum_traces_of_int_lyapunov (kM := 1) (kA := 1) (kB := 1)
    (kC := 1) (kAK := 1) (kBK := 1) (kCK := 1) (kL := 53) (kS := 1)
    (kP₁ := kPr2c_1) (kP₂ := kPr2c_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) err2cA_z err2cB_z err2cC_z err2cAKr_z err2cBKr_z err2cCKr_z
    cert2cr_Mz cert2cr_Lz cert2cr_dz cert2cr_Sz Pr2c_1z Pr2c_2z
    (by decide) (by decide) (by decide) (by decide)
  have hmod_lt : modalModeImportance 1 (-20 : ℂ) !![(1 : ℂ)] !![(-1 / 20 : ℂ)] <
      modalModeImportance 1 (-10 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] := by
    have h1 : modalModeImportance 1 (-20 : ℂ) !![(1 : ℂ)] !![(-1 / 20 : ℂ)] = 1 / 400 := by
      have hre : (-20 : ℂ).re < 0 := by norm_num
      rw [modalModeImportance_def, ite_eq_left_iff.mpr fun h ↦ absurd hre h]
      have hjb : Matrix.upperJordanBlock 1 (-20 : ℂ) = !![(-(20 : ℝ) : ℂ)] := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      have hB_eq : !![(1 : ℂ)] = !![((1 : ℝ) : ℂ)] := by ext i j; simp
      have hC_eq : !![(-1 / 20 : ℂ)] = !![((-1 / 20 : ℝ) : ℂ)] := by ext i j; simp
      rw [hjb, hB_eq, hC_eq, complexHInfNorm_firstOrder_eq (a := 20) (by norm_num) 1 (-1 / 20)]
      norm_num
    have h2 : modalModeImportance 1 (-10 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] = 1 / 10 := by
      have hre : (-10 : ℂ).re < 0 := by norm_num
      rw [modalModeImportance_def, ite_eq_left_iff.mpr fun h ↦ absurd hre h]
      have hjb : Matrix.upperJordanBlock 1 (-10 : ℂ) = !![(-(10 : ℝ) : ℂ)] := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      have hB_eq : !![(1 : ℂ)] = !![((1 : ℝ) : ℂ)] := by ext i j; simp
      have hC_eq : !![(-1 : ℂ)] = !![((-1 : ℝ) : ℂ)] := by ext i j; simp
      rw [hjb, hB_eq, hC_eq, complexHInfNorm_firstOrder_eq (a := 10) (by norm_num) 1 (-1)]
      norm_num
    rw [h1, h2]; norm_num
  have hΔ_eq : Δ = transferMatrix !![(-20 : ℝ)] !![1] !![(-1 / 20 : ℝ)] := by
    dsimp only [Δ, K, K_r]; rw [err2c_K_split]; abel
  have hΔ_norms := firstOrder_hInfNorm_eq (a := 20) (by norm_num) (1 : ℝ) (-1 / 20 : ℝ)
  have hΔ_inf_eq : lInfNorm Δ = 1 / 400 := by
    rw [hΔ_eq]
    change hInfNorm (transferMatrix !![(-20 : ℝ)] !![1] !![(-1 / 20 : ℝ)]) = _
    rw [hΔ_norms.2]; norm_num
  have hcl_blocks := closedLoop_blocks_matScaled (n := 1) (q := 2) (m := 1) (p := 1)
    (kM := 20) (kA := 1) (kB := 1) (kC := 1) (kAK := 1) (kBK := 1) (kCK := 20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    err2cA_z err2cB_z err2cC_z err2cAK_z err2cBK_z err2cCK_z cert2c_Mz (by decide)
  have hDX_im : ∀ ω : ℝ, ((intPoly cDX2c_z).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    eval_imag_intPoly_ne_zero (by decide) cDX2c_z (by decide)
  have hD20_eq : intPoly cD20X2c_z = Polynomial.C (20 : ℝ) * intPoly cDX2c_z := by
    dsimp only [cD20X2c_z, cDX2c_z]
    rw [intPoly_four, intPoly_four]
    have hC20 : Polynomial.C (20 : ℝ) = 20 := map_ofNat Polynomial.C 20
    rw [hC20]; norm_num; ring
  have hX_rf : X 0 0 =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 20 * (Polynomial.X + 10) * (Polynomial.X + 20)) /
        algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDX2c_z) := by
    have hx := congrFun (congrFun hcl_blocks.1 0) 0
    have htr := transferMatrix_siso_eq_div_of_intPoly (kM := 20) (kB := 1) (kC := 1)
      (by decide) (by decide) (by decide) cert2c_Mz (padTopZ (q := 2) err2cB_z)
      (padLeftZ (q := 2) err2cC_z) cD20X2c_z cN20X2c_z Q2c_z
      (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)) (by decide)
    change X 0 0 = _ at hx
    have hN20 : intPoly cN20X2c_z =
        Polynomial.C (20 : ℝ) * (Polynomial.X + 10) * (Polynomial.X + 20) := by
      dsimp only [cN20X2c_z]
      rw [intPoly_three]
      have hC20 : Polynomial.C (20 : ℝ) = 20 := map_ofNat Polynomial.C 20
      rw [hC20]; norm_num; ring
    have hc1 : Polynomial.C (((1 * 1 : ℤ) : ℝ)) = 1 := by norm_num
    have hc20 : Polynomial.C ((20 : ℤ) : ℝ) = Polynomial.C 20 := by norm_num
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have hc20_ne : φ (Polynomial.C (20 : ℝ)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num))
    rw [hx, htr, hD20_eq, hN20, hc1, hc20, one_mul]
    rw [map_mul φ (Polynomial.C 20) _, map_mul φ (Polynomial.C 20) (intPoly cDX2c_z),
      mul_div_mul_left _ _ hc20_ne]
  have hKX_rf : (K * X) 0 0 =
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly cNKX2c_z) /
        algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDX2c_z) := by
    have hkx := congrFun (congrFun hcl_blocks.2.2.1 0) 0
    have htr := transferMatrix_siso_eq_div_of_intPoly (kM := 20) (kB := 1) (kC := 20)
      (by decide) (by decide) (by decide) cert2c_Mz (padTopZ (q := 2) err2cB_z)
      (padRightZ (n := 1) err2cCK_z) cD20X2c_z cN20KX2c_z Q2c_z
      (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)) (by decide)
    have hmul_eq : (K * X) 0 0 =
        (transferMatrix (matScaled 1 err2cAK_z) (matScaled 1 err2cBK_z) (matScaled 20 err2cCK_z) *
          (1 - transferMatrix (matScaled 1 err2cA_z) (matScaled 1 err2cB_z) (matScaled 1 err2cC_z) *
            transferMatrix (matScaled 1 err2cAK_z) (matScaled 1 err2cBK_z)
              (matScaled 20 err2cCK_z))⁻¹ *
          transferMatrix (matScaled 1 err2cA_z) (matScaled 1 err2cB_z)
            (matScaled 1 err2cC_z)) 0 0 := by
      dsimp only [K, X, Y, G, err2cA, err2cB, err2cC, err2cAK, err2cBK, err2cCK]
      rw [Matrix.mul_assoc]
    have hN20K : intPoly cN20KX2c_z = Polynomial.C (20 : ℝ) * intPoly cNKX2c_z := by
      dsimp only [cN20KX2c_z, cNKX2c_z]
      rw [intPoly_two, intPoly_two]
      have hC20 : Polynomial.C (20 : ℝ) = 20 := map_ofNat Polynomial.C 20
      rw [hC20]; norm_num; ring
    have hc1 : Polynomial.C (((1 * 20 : ℤ) : ℝ)) = Polynomial.C 20 := by norm_num
    have hc20 : Polynomial.C ((20 : ℤ) : ℝ) = Polynomial.C 20 := by norm_num
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have hc20_ne : φ (Polynomial.C (20 : ℝ)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num))
    rw [hmul_eq, hkx, htr, hD20_eq, hN20K, hc1, hc20]
    simp only [map_mul, mul_div_mul_left _ _ hc20_ne]
  have hXΔ_rf : (X * Δ) 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (-(Polynomial.X + 10)) /
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDX2c_z) := by
    have hΔ0 : Δ 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (-1) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 20 * (Polynomial.X + 20)) := by
      rw [hΔ_eq, firstOrder_transfer_entry]
      set φ := algebraMap ℝ[X] (RatFunc ℝ)
      have hd1 : φ (Polynomial.X - Polynomial.C (-20 : ℝ)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
      have hd2 : φ (Polynomial.C 20 * (Polynomial.X + 20)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero fun h0 ↦ by
          have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0; simp at hc
      rw [div_eq_div_iff hd1 hd2, ← map_mul, ← map_mul]
      congr 1
      have h1 : Polynomial.C ((1 : ℝ) * (-1 / 20 : ℝ)) * (Polynomial.C 20 * (Polynomial.X + 20)) =
          -(Polynomial.X + 20) := by
        rw [← mul_assoc, ← Polynomial.C_mul]
        norm_num
      have h2 : (-1 : ℝ[X]) * (Polynomial.X - Polynomial.C (-20 : ℝ)) = -(Polynomial.X + 20) := by
        have h20 : Polynomial.C (-20 : ℝ) = -20 := by rw [Polynomial.C_neg, map_ofNat]
        rw [h20]; ring
      rw [h1, h2]
    rw [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, hX_rf, hΔ0]
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have h20_ne : Polynomial.C (20 : ℝ) * (Polynomial.X + 20) ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0; simp at hc
    have h20x : φ (Polynomial.C 20 * (Polynomial.X + 20)) ≠ 0 := RatFunc.algebraMap_ne_zero h20_ne
    have hDX_ne : φ (intPoly cDX2c_z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide))
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hDX_ne h20x) hDX_ne,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
    ring
  have hinv_add_rf : (1 + X * Δ)⁻¹ 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDX2c_z) /
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDinv_add2c_z) := by
    have hinv_d : ((1 + X * Δ)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) 0 0 =
        (1 + (X * Δ) 0 0)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
      have hadj : (1 + X * Δ).adjugate = 1 := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.adjugate_fin_one]
      have hdet : (1 + X * Δ).det = 1 + (X * Δ) 0 0 := by
        rw [Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq]; rfl
      rw [hadj, hdet, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hinv_d, hXΔ_rf]
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have hDX_ne : φ (intPoly cDX2c_z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide))
    have halg : intPoly cDX2c_z + -(Polynomial.X + 10) = intPoly cDinv_add2c_z := by
      dsimp only [cDX2c_z, cDinv_add2c_z]
      rw [intPoly_four, intPoly_four]; norm_num; ring
    have hadd : (1 : RatFunc ℝ) + φ (-(Polynomial.X + 10)) / φ (intPoly cDX2c_z) =
        φ (intPoly cDinv_add2c_z) / φ (intPoly cDX2c_z) := by
      rw [eq_div_iff hDX_ne, add_mul, one_mul, div_mul_cancel₀ _ hDX_ne, ← map_add, halg]
    rw [hadd, inv_div]
  have hinv_sub_rf : (1 - X * Δ)⁻¹ 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDX2c_z) /
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDinv_sub2c_z) := by
    have hinv_d : ((1 - X * Δ)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) 0 0 =
        (1 - (X * Δ) 0 0)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
      have hadj : (1 - X * Δ).adjugate = 1 := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.adjugate_fin_one]
      have hdet : (1 - X * Δ).det = 1 - (X * Δ) 0 0 := by
        rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq]; rfl
      rw [hadj, hdet, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hinv_d, hXΔ_rf]
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have hDX_ne : φ (intPoly cDX2c_z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide))
    have halg : intPoly cDX2c_z - -(Polynomial.X + 10) = intPoly cDinv_sub2c_z := by
      dsimp only [cDX2c_z, cDinv_sub2c_z]
      rw [intPoly_four, intPoly_four]; norm_num; ring
    have hsub : (1 : RatFunc ℝ) - φ (-(Polynomial.X + 10)) / φ (intPoly cDX2c_z) =
        φ (intPoly cDinv_sub2c_z) / φ (intPoly cDX2c_z) := by
      rw [eq_div_iff hDX_ne, sub_mul, one_mul, div_mul_cancel₀ _ hDX_ne, ← map_sub, halg]
    rw [hsub, inv_div]
  have hadd_hurw : (matScaled 1 cert2c_add_Mz).IsHurwitzStable :=
    isHurwitzStable_of_int_lyapunov (kM := 1) (kL := 834134214013) (kS := 1) (by decide)
      cert2c_add_Mz cert2c_add_Lz cert2c_add_dz cert2c_add_Sz (by decide)
  have hsub_hurw : (matScaled 1 cert2c_sub_Mz).IsHurwitzStable :=
    isHurwitzStable_of_int_lyapunov (kM := 1) (kL := 2108093600109) (kS := 1) (by decide)
      cert2c_sub_Mz cert2c_sub_Lz cert2c_sub_dz cert2c_sub_Sz (by decide)
  have hdeg_DX : (intPoly cDX2c_z).natDegree = 3 := by
    refine le_antisymm (Nat.lt_succ_iff.mp (natDegree_intPoly_lt (by decide) _))
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_intPoly]; norm_num [cDX2c_z]
  have hdeg_add : (intPoly cDinv_add2c_z).natDegree = 3 := by
    refine le_antisymm (Nat.lt_succ_iff.mp (natDegree_intPoly_lt (by decide) _))
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_intPoly]; norm_num [cDinv_add2c_z]
  have hdeg_sub : (intPoly cDinv_sub2c_z).natDegree = 3 := by
    refine le_antisymm (Nat.lt_succ_iff.mp (natDegree_intPoly_lt (by decide) _))
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_intPoly]; norm_num [cDinv_sub2c_z]
  have hinv_add_rhinf : MemRHInf (1 + X * Δ)⁻¹ := by
    have hdeg : (intPoly cDX2c_z).degree ≤ (intPoly cDinv_add2c_z).degree := by
      rw [Polynomial.degree_eq_natDegree (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)),
        Polynomial.degree_eq_natDegree (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)),
        hdeg_DX, hdeg_add]
    have hchar : intPoly cDinv_add2c_z ∣ (matScaled 1 cert2c_add_Mz).charpoly := by
      have hc : cert2c_add_Mz = !![-31, -250, -600; 1, 0, 0; 0, 1, 0] := rfl
      have hp : intPoly ![-(-600), -(-250), -(-31), 1] = intPoly cDinv_add2c_z := by
        dsimp only [cDinv_add2c_z]; rw [intPoly_four, intPoly_four]; norm_num
      rw [hc, charpoly_companion3, hp]
    exact memRHInf_siso_of_rat_div_isHurwitz hadd_hurw hinv_add_rf hdeg hchar
  have hinv_sub_rhinf : MemRHInf (1 - X * Δ)⁻¹ := by
    have hdeg : (intPoly cDX2c_z).degree ≤ (intPoly cDinv_sub2c_z).degree := by
      rw [Polynomial.degree_eq_natDegree (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)),
        Polynomial.degree_eq_natDegree (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)),
        hdeg_DX, hdeg_sub]
    have hchar : intPoly cDinv_sub2c_z ∣ (matScaled 1 cert2c_sub_Mz).charpoly := by
      have hc : cert2c_sub_Mz = !![-31, -252, -620; 1, 0, 0; 0, 1, 0] := rfl
      have hp : intPoly ![-(-620), -(-252), -(-31), 1] = intPoly cDinv_sub2c_z := by
        dsimp only [cDinv_sub2c_z]; rw [intPoly_four, intPoly_four]; norm_num
      rw [hc, charpoly_companion3, hp]
    exact memRHInf_siso_of_rat_div_isHurwitz hsub_hurw hinv_sub_rf hdeg hchar
  have hY_nrh2 := (not_isStrictlyProper_inv_one_sub
    (isStrictlyProper_transferMatrix err2cA err2cB err2cC)
    (isStrictlyProper_transferMatrix err2cAK err2cBK err2cCK).isProper).2.1
  have hY_nint := not_integrable_matrixFrobNormSq_evalTransfer_Y
    (isStrictlyProper_transferMatrix err2cA err2cB err2cC)
    (isStrictlyProper_transferMatrix err2cAK err2cBK err2cCK).isProper
  have hDadd_im : ∀ ω : ℝ,
      ((intPoly cDinv_add2c_z).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    eval_imag_intPoly_ne_zero (by decide) cDinv_add2c_z (by decide)
  have hDsub_im : ∀ ω : ℝ,
      ((intPoly cDinv_sub2c_z).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    eval_imag_intPoly_ne_zero (by decide) cDinv_sub2c_z (by decide)
  have hKX_inf_ub : hInfNorm (K * X) ≤ 1 :=
    lInfNorm_siso_le_of_intPoly (by decide) (by decide) cDX2c_z cNKX2c_z hKX_rf hDX_im
      (K_num := 1) (K_den := 1) (by decide) (by norm_num) (by norm_num) (by decide)
  have hadd_inf_ub : hInfNorm (1 + X * Δ)⁻¹ ≤ 2 :=
    lInfNorm_siso_le_of_intPoly (by decide) (by decide) cDinv_add2c_z cDX2c_z hinv_add_rf hDadd_im
      (K_num := 4) (K_den := 1) (by decide) (by norm_num) (by norm_num) (by decide)
  have hsub_inf_ub : hInfNorm (1 - X * Δ)⁻¹ ≤ 2 :=
    lInfNorm_siso_le_of_intPoly (by decide) (by decide) cDinv_sub2c_z cDX2c_z hinv_sub_rf hDsub_im
      (K_num := 4) (K_den := 1) (by decide) (by norm_num) (by norm_num) (by decide)
  have ht1 : intTraceProdZ (padLeftZ (q := 2) err2cC_z) P2c_1z = 67924400 := by decide
  have ht4 : intTraceProdZ (padRightZ (n := 1) err2cCK_z) P2c_2z = 7021704800 := by decide
  have htr3 : intTraceProdZ (padRightZ (n := 1) err2cCKr_z) Pr2c_1z = 40 := by decide
  have hstab_K : IsInternallyStabilizing err2cA err2cB err2cC err2cAK err2cBK err2cCK := by
    dsimp only [err2cA, err2cB, err2cC, err2cAK, err2cBK, err2cCK]
    exact hcl.1
  have hstab_Kr : IsInternallyStabilizing err2cA err2cB err2cC err2cAKr err2cBKr err2cCKr := by
    dsimp only [err2cA, err2cB, err2cC, err2cAKr, err2cBKr, err2cCKr]
    exact hclr.1
  have hX_h2_ub : h2Norm X ≤ 9 := by
    have h0 : h2Norm X ^ 2 = (intTraceProdZ (padLeftZ (q := 2) err2cC_z) P2c_1z : ℝ) /
        (((1 : ℤ) : ℝ) ^ 2 * (kP2c_1 : ℝ)) := by
      dsimp only [X, Y, G, K, err2cA, err2cB, err2cC, err2cAK, err2cBK, err2cCK]
      exact hcl.2.1
    have hsq : h2Norm X ^ 2 ≤ (9 : ℝ) ^ 2 := by rw [h0, ht1]; norm_num [kP2c_1]
    nlinarith [l2Norm_nonneg X]
  have hKY_h2_ub : h2Norm (K * Y) ≤ 1 / 4 := by
    have h0 : h2Norm (K * Y) ^ 2 = (intTraceProdZ (padRightZ (n := 1) err2cCK_z) P2c_2z : ℝ) /
        ((20 : ℝ) ^ 2 * (kP2c_2 : ℝ)) := by
      dsimp only [Y, G, K, err2cA, err2cB, err2cC, err2cAK, err2cBK, err2cCK]
      exact hcl.2.2.2.2.1
    have hsq : h2Norm (K * Y) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [h0, ht4]; norm_num [kP2c_2]
    nlinarith [l2Norm_nonneg (K * Y)]
  have hKrXr_h2_lb : 7 / 10 < h2Norm (K_r * (1 - G * K_r)⁻¹ * G) := by
    have h0 : h2Norm (K_r * (1 - G * K_r)⁻¹ * G) ^ 2 =
        (intTraceProdZ (padRightZ (n := 1) err2cCKr_z) Pr2c_1z : ℝ) /
          (((1 : ℤ) : ℝ) ^ 2 * (kPr2c_1 : ℝ)) := by
      dsimp only [G, K_r, err2cA, err2cB, err2cC, err2cAKr, err2cBKr, err2cCKr]
      exact hclr.2.2.2.1
    have hsq : (7 / 10 : ℝ) ^ 2 < h2Norm (K_r * (1 - G * K_r)⁻¹ * G) ^ 2 := by
      rw [h0, htr3]; norm_num [kPr2c_1]
    nlinarith [l2Norm_nonneg (K_r * (1 - G * K_r)⁻¹ * G)]
  have hKX_inf_nn : 0 ≤ hInfNorm (K * X) := by
    have hT := (lemma_stability_frequency_forward hstab_K).2
    have hKX_rh2 := (closedLoop_blocks_memRH_of_memRHInf
      (isStrictlyProper_transferMatrix _ _ _) (isStrictlyProper_transferMatrix _ _ _) hT).2.2.2.1
    have hKX_eq : K * X = K * (1 - G * K)⁻¹ * G := (Matrix.mul_assoc K Y G).symm
    rw [hKX_eq]
    exact hInfNorm_nonneg hKX_rh2.memRHInf.memRLInf
  have hX2_nn : 0 ≤ h2Norm X := l2Norm_nonneg X
  have hΔ_inf_nn : 0 ≤ lInfNorm Δ := by rw [hΔ_inf_eq]; norm_num
  have hbr : h2Norm X * (lInfNorm Δ * hInfNorm (K * X) + lInfNorm Δ) ≤
      9 * (1 / 400 * 1 + 1 / 400) := by
    rw [hΔ_inf_eq]
    have hin : 1 / 400 * hInfNorm (K * X) + 1 / 400 ≤ (1 / 400 : ℝ) * 1 + 1 / 400 := by linarith
    exact mul_le_mul hX_h2_ub hin (by positivity) (by norm_num)
  have hviol_sub : h2Norm (K * Y) + hInfNorm (1 - X * Δ)⁻¹ * h2Norm X *
      (lInfNorm Δ * hInfNorm (K * X) + lInfNorm Δ) < h2Norm (K_r * (1 - G * K_r)⁻¹ * G) := by
    have hprod : hInfNorm (1 - X * Δ)⁻¹ * h2Norm X * (lInfNorm Δ * hInfNorm (K * X) + lInfNorm Δ) ≤
        2 * (9 * ((1 / 400 : ℝ) * 1 + 1 / 400)) := by
      rw [mul_assoc]
      exact mul_le_mul hsub_inf_ub hbr (by positivity) (by norm_num)
    linarith
  have hviol_add : h2Norm (K * Y) + hInfNorm (1 + X * Δ)⁻¹ * h2Norm X *
      (lInfNorm Δ * hInfNorm (K * X) + lInfNorm Δ) < h2Norm (K_r * (1 - G * K_r)⁻¹ * G) := by
    have hprod : hInfNorm (1 + X * Δ)⁻¹ * h2Norm X * (lInfNorm Δ * hInfNorm (K * X) + lInfNorm Δ) ≤
        2 * (9 * ((1 / 400 : ℝ) * 1 + 1 / 400)) := by
      rw [mul_assoc]
      exact mul_le_mul hadd_inf_ub hbr (by positivity) (by norm_num)
    linarith
  have hΔ_im : HasNoImagPole (transferMatrix err2cAK err2cBK err2cCK -
      transferMatrix err2cAKr err2cBKr err2cCKr) := by
    have heq : transferMatrix err2cAK err2cBK err2cCK -
        transferMatrix err2cAKr err2cBKr err2cCKr =
        transferMatrix !![(-20 : ℝ)] !![1] !![(-1 / 20 : ℝ)] := hΔ_eq
    rw [heq]
    exact hΔ_norms.1.memRLInf.2
  have hrep : lqgCost G K_r ≤ lInfNorm (1 + X * Δ)⁻¹ ^ 2 *
      (lqgCost G K + lqgModalS1 G K K_r + lqgModalS2 G K K_r) :=
    (theorem_modal_truncation_SISO_lqg_bound hstab_K hstab_Kr hΔ_im).2
  exact ⟨hGc, hGo, hKc, hKo, hKrc, hKro, hstab_K, hstab_Kr, hmod_lt, hinv_add_rhinf,
    hinv_sub_rhinf, hY_nrh2, hY_nint, hviol_sub, hviol_add, hrep⟩

end Erratum2cCounterexample

end Papers.arxiv_2211_16291
