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
# Counterexamples for `Erratum 1` and `Erratum 2a` (`arxiv.tex` Sections 5.1–5.2)

This module formalizes compiling minimal SISO counterexamples for:

1. **`Erratum 1` (`corollary_modal_truncation_erratum1_counterexample`, `arxiv.tex:1017`,
   Corollary 2)**: with `G = (1/100)/(s + 1)`, `K = 2/(s + 1) - 1/(s + 2)`, and
   `K_r = 2/(s + 1)`, all hypotheses of Corollary 2 and Algorithm 3 hold (`‖Δ‖_{H_∞} = 1/2 < 50 ≤
   ‖X‖_{H_∞}⁻¹`), yet the printed Corollary 2 bound missing the factor `2` in front of `‖Δ‖_{H₂}`
   evaluates strictly below `lqgCost G K_r ≈ 2.02066`, while the repaired Corollary 2 bound holds.
2. **`Erratum 2a` (`theorem_modal_truncation_SISO_erratum2a_counterexample`, `arxiv.tex:1047, 1054`,
   Theorem 3)**: with `G = -2/(s + 4)`, `K = 6/(s - 2) - 1/(s + 1/5)`, and `K_r = -1/(s + 1/5)`,
   `K` is minimal and internally stabilizes `G`, Algorithm 3 strictly prefers truncating the
   unstable mode `6/(s - 2)`, and the printed condition `(1 - X Δ)⁻¹ ∈ RH_∞` holds, yet
   `(1 + X Δ)⁻¹ ∉ RH_∞` and `K_r` does NOT internally stabilize `G`.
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

end Helpers

/-! ### 1. Counterexample for `Erratum 1` (`arxiv.tex` line 1017, Corollary 2) -/

section Erratum1Counterexample

/-- Integer plant state matrix `A` for the `Erratum 1` counterexample. -/
def err1A_z : Matrix (Fin 1) (Fin 1) ℤ := !![-1]
/-- Integer plant input matrix `B` for the `Erratum 1` counterexample. -/
def err1B_z : Matrix (Fin 1) (Fin 1) ℤ := !![1]
/-- Integer plant output matrix `C` (`100` scaled) for the `Erratum 1` counterexample. -/
def err1C_z : Matrix (Fin 1) (Fin 1) ℤ := !![1]
/-- Integer controller state matrix `A_K` for the `Erratum 1` counterexample. -/
def err1AK_z : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, -2]
/-- Integer controller input matrix `B_K` for the `Erratum 1` counterexample. -/
def err1BK_z : Matrix (Fin 2) (Fin 1) ℤ := !![1; 1]
/-- Integer controller output matrix `C_K` for the `Erratum 1` counterexample. -/
def err1CK_z : Matrix (Fin 1) (Fin 2) ℤ := !![2, -1]
/-- Integer reduced controller state matrix `A_{K,r}` for `Erratum 1`. -/
def err1AKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![-1]
/-- Integer reduced controller input matrix `B_{K,r}` for `Erratum 1`. -/
def err1BKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![1]
/-- Integer reduced controller output matrix `C_{K,r}` for `Erratum 1`. -/
def err1CKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![2]

/-- Plant state matrix `A` for the `Erratum 1` counterexample. -/
def err1A : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err1A_z
/-- Plant input matrix `B` for the `Erratum 1` counterexample. -/
def err1B : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err1B_z
/-- Plant output matrix `C` for the `Erratum 1` counterexample. -/
def err1C : Matrix (Fin 1) (Fin 1) ℝ := matScaled 100 err1C_z
/-- Controller state matrix `A_K` for the `Erratum 1` counterexample. -/
def err1AK : Matrix (Fin 2) (Fin 2) ℝ := matScaled 1 err1AK_z
/-- Controller input matrix `B_K` for the `Erratum 1` counterexample. -/
def err1BK : Matrix (Fin 2) (Fin 1) ℝ := matScaled 1 err1BK_z
/-- Controller output matrix `C_K` for the `Erratum 1` counterexample. -/
def err1CK : Matrix (Fin 1) (Fin 2) ℝ := matScaled 1 err1CK_z
/-- Reduced controller state matrix `A_{K,r}` for the `Erratum 1` counterexample. -/
def err1AKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err1AKr_z
/-- Reduced controller input matrix `B_{K,r}` for the `Erratum 1` counterexample. -/
def err1BKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err1BKr_z
/-- Reduced controller output matrix `C_{K,r}` for the `Erratum 1` counterexample. -/
def err1CKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err1CKr_z

private def cert1_Mz : Matrix (Fin 3) (Fin 3) ℤ := !![-100, 200, -100; 1, -100, 0; 1, 0, -200]
private def cert1_Lz : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1024, 0, 0; 1037, 1024, 0; -341, -114, 1024]
private def cert1_dz : Fin 3 → ℤ := ![1942, 3870, 1024]
private def cert1_Sz : Matrix (Fin 3) (Fin 3) ℤ := !![1024, 0, 0; 0, 1024, -1; 0, 0, 1024]

private def cert1r_Mz : Matrix (Fin 2) (Fin 2) ℤ := !![-100, 200; 1, -100]
private def cert1r_Lz : Matrix (Fin 2) (Fin 2) ℤ := !![1024, 0; 1039, 1024]
private def cert1r_dz : Fin 2 → ℤ := ![1024, 2037]
private def cert1r_Sz : Matrix (Fin 2) (Fin 2) ℤ := !![1024, 0; 0, 1024]

private def kP1_1 : ℤ := 70880600
private def kP1_2 : ℤ := 708806
private def kPr1_1 : ℤ := 39200
private def kPr1_2 : ℤ := 196

private def P1_1z : Matrix (Fin 3) (Fin 3) ℤ :=
  !![35680300, 179700, 119400; 179700, 1797, 997; 119400, 997, 597]
private def P1_2z : Matrix (Fin 3) (Fin 3) ℤ :=
  !![379700, 240000, 100300; 240000, 356803, 237403; 100300, 237403, 177703]
private def Pr1_1z : Matrix (Fin 2) (Fin 2) ℤ := !![19800, 100; 100, 1]
private def Pr1_2z : Matrix (Fin 2) (Fin 2) ℤ := !![200, 100; 100, 99]

private def cDX1_z : Fin 4 → ℤ := ![1970000, 4990000, 4000000, 1000000]
private def cNX1_z : Fin 3 → ℤ := ![20000, 30000, 10000]
private def cNKX1_z : Fin 2 → ℤ := ![300, 100]
private def cQ1_z : Matrix (Fin 3) (Fin 1) (Fin 3 → ℤ) :=
  !![![20000, 30000, 10000]; ![200, 100, 0]; ![100, 100, 0]]

private lemma err1_K_split :
    transferMatrix err1AK err1BK err1CK =
      transferMatrix err1AKr err1BKr err1CKr + transferMatrix !![(-2 : ℝ)] !![1] !![-1] := by
  have hA : err1AK.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks err1AKr 0 0 !![(-2 : ℝ)] := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, err1AK, err1AKr, matScaled_def, err1AK_z, err1AKr_z]
  have hB : err1BK.reindex finSumFinEquiv.symm (Equiv.refl (Fin 1)) =
      Matrix.fromRows err1BKr !![(1 : ℝ)] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, err1BK, err1BKr, matScaled_def, err1BK_z, err1BKr_z]
  have hC : err1CK.reindex (Equiv.refl (Fin 1)) finSumFinEquiv.symm =
      Matrix.fromCols err1CKr !![(-1 : ℝ)] := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, err1CK, err1CKr, matScaled_def, err1CK_z, err1CKr_z]
  rw [← transferMatrix_reindex_eq (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
      err1AK err1BK err1CK, hA, hB, hC]
  exact transferMatrix_fromBlocks_diag err1AKr !![(-2 : ℝ)] err1BKr !![1] err1CKr !![-1]

/-- **Counterexample for `Erratum 1` (`arxiv.tex:1017`, Corollary 2)**:
with `G = (1/100)/(s + 1)`, `K = 2/(s + 1) - 1/(s + 2)`, and `K_r = 2/(s + 1)`, all hypotheses
of Corollary 2 and Algorithm 3 are satisfied (`K` and `K_r` minimal and internally stabilizing,
Algorithm 3 strictly prefers dropping `-1/(s + 2)` since `1/2 < 2`, and `‖Δ‖_{H_∞} ‖X‖_{H_∞} < 1`),
yet the printed Corollary 2 bound (missing the factor `2` before `‖Δ‖_{H₂}` in `S₁`) is strictly
violated (`rhs_printed < lqgCost G K_r`), whereas the repaired Corollary 2 bound holds. -/
theorem corollary_modal_truncation_erratum1_counterexample :
    let G := transferMatrix err1A err1B err1C
    let K := transferMatrix err1AK err1BK err1CK
    let K_r := transferMatrix err1AKr err1BKr err1CKr
    let Δ := K_r - K
    let Y := (1 - G * K)⁻¹
    let X := Y * G
    let S₁_printed := 2 * hInfNorm Δ * h2Norm X * h2Norm (X * K) +
      h2Norm Δ * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
        (1 + hInfNorm (K * X))
    let S₁_repaired := 2 * hInfNorm Δ * h2Norm X * h2Norm (X * K) +
      2 * h2Norm Δ * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
        (1 + hInfNorm (K * X))
    let S₂ := hInfNorm Δ ^ 2 * h2Norm X ^ 2 +
      h2Norm Δ ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2
    err1A.IsControllable err1B ∧ err1A.IsObservable err1C ∧
    err1AK.IsControllable err1BK ∧ err1AK.IsObservable err1CK ∧
    err1AKr.IsControllable err1BKr ∧ err1AKr.IsObservable err1CKr ∧
    IsInternallyStabilizing err1A err1B err1C err1AK err1BK err1CK ∧
    IsInternallyStabilizing err1A err1B err1C err1AKr err1BKr err1CKr ∧
    modalModeImportance 1 (-2 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] <
      modalModeImportance 1 (-1 : ℂ) !![(1 : ℂ)] !![(2 : ℂ)] ∧
    hInfNorm Δ < (hInfNorm X)⁻¹ ∧
    lqgCost G K = 6554146203 / 7088060000 ∧
    lqgCost G K_r = 3960499 / 1960000 ∧
    (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 * (lqgCost G K + S₁_printed + S₂) < lqgCost G K_r ∧
    lqgCost G K_r ≤ (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 * (lqgCost G K + S₁_repaired + S₂) := by
  intro G K K_r Δ Y X S₁_printed S₁_repaired S₂
  have hGc : err1A.IsControllable err1B :=
    isControllable_of_int_det1 (by decide) (by decide) err1A_z err1B_z (by decide)
  have hGo : err1A.IsObservable err1C :=
    isObservable_of_int_det1 (by decide) (by decide) err1A_z err1C_z (by decide)
  have hKc : err1AK.IsControllable err1BK :=
    isControllable_of_int_det2 (by decide) (by decide) err1AK_z err1BK_z (by decide)
  have hKo : err1AK.IsObservable err1CK :=
    isObservable_of_int_det2 (by decide) (by decide) err1AK_z err1CK_z (by decide)
  have hKrc : err1AKr.IsControllable err1BKr :=
    isControllable_of_int_det1 (by decide) (by decide) err1AKr_z err1BKr_z (by decide)
  have hKro : err1AKr.IsObservable err1CKr :=
    isObservable_of_int_det1 (by decide) (by decide) err1AKr_z err1CKr_z (by decide)
  have hcl := lqgCost_eq_sum_traces_of_int_lyapunov (kM := 100) (kA := 1) (kB := 1)
    (kC := 100) (kAK := 1) (kBK := 1) (kCK := 1) (kL := 1024) (kS := 1024)
    (kP₁ := kP1_1) (kP₂ := kP1_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) err1A_z err1B_z err1C_z err1AK_z err1BK_z err1CK_z
    cert1_Mz cert1_Lz cert1_dz cert1_Sz P1_1z P1_2z
    (by decide) (by decide) (by decide) (by decide)
  have hclr := lqgCost_eq_sum_traces_of_int_lyapunov (kM := 100) (kA := 1) (kB := 1)
    (kC := 100) (kAK := 1) (kBK := 1) (kCK := 1) (kL := 1024) (kS := 1024)
    (kP₁ := kPr1_1) (kP₂ := kPr1_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) err1A_z err1B_z err1C_z err1AKr_z err1BKr_z err1CKr_z
    cert1r_Mz cert1r_Lz cert1r_dz cert1r_Sz Pr1_1z Pr1_2z
    (by decide) (by decide) (by decide) (by decide)
  have ht1 : intTraceProdZ (padLeftZ (q := 2) err1C_z) P1_1z = 35680300 := by decide
  have ht2 : intTraceProdZ (padLeftZ (q := 2) err1C_z) P1_2z = 379700 := by decide
  have ht3 : intTraceProdZ (padRightZ (n := 1) err1CK_z) P1_1z = 3797 := by decide
  have ht4 : intTraceProdZ (padRightZ (n := 1) err1CK_z) P1_2z = 655303 := by decide
  have htr1 : intTraceProdZ (padLeftZ (q := 1) err1C_z) Pr1_1z = 19800 := by decide
  have htr2 : intTraceProdZ (padLeftZ (q := 1) err1C_z) Pr1_2z = 200 := by decide
  have htr3 : intTraceProdZ (padRightZ (n := 1) err1CKr_z) Pr1_1z = 4 := by decide
  have htr4 : intTraceProdZ (padRightZ (n := 1) err1CKr_z) Pr1_2z = 396 := by decide
  have hJK : lqgCost G K = 6554146203 / 7088060000 := by
    change lqgCost (transferMatrix (matScaled 1 err1A_z) (matScaled 1 err1B_z)
        (matScaled 100 err1C_z))
      (transferMatrix (matScaled 1 err1AK_z) (matScaled 1 err1BK_z) (matScaled 1 err1CK_z)) = _
    rw [hcl.2.2.2.2.2, ht1, ht2, ht3, ht4]
    norm_num [kP1_1, kP1_2]
  have hJKr : lqgCost G K_r = 3960499 / 1960000 := by
    change lqgCost (transferMatrix (matScaled 1 err1A_z) (matScaled 1 err1B_z)
        (matScaled 100 err1C_z))
      (transferMatrix (matScaled 1 err1AKr_z) (matScaled 1 err1BKr_z) (matScaled 1 err1CKr_z)) = _
    rw [hclr.2.2.2.2.2, htr1, htr2, htr3, htr4]
    norm_num [kPr1_1, kPr1_2]
  have hX_sq : h2Norm X ^ 2 = 356803 / 7088060000 := by
    have h0 : h2Norm X ^ 2 = (intTraceProdZ (padLeftZ (q := 2) err1C_z) P1_1z : ℝ) /
        ((100 : ℝ) ^ 2 * (kP1_1 : ℝ)) := hcl.2.1
    rw [h0, ht1]; norm_num [kP1_1]
  have hXK_sq : h2Norm (X * K) ^ 2 = 3797 / 70880600 := by
    have h0 : h2Norm (X * K) ^ 2 = (intTraceProdZ (padLeftZ (q := 2) err1C_z) P1_2z : ℝ) /
        ((100 : ℝ) ^ 2 * (kP1_2 : ℝ)) := hcl.2.2.1
    rw [h0, ht2]; norm_num [kP1_2]
  have hKX_sq : h2Norm (K * X) ^ 2 = 3797 / 70880600 := by
    have hmul : K * X = K * (1 - G * K)⁻¹ * G := (Matrix.mul_assoc K Y G).symm
    rw [hmul]
    change h2Norm (transferMatrix (matScaled 1 err1AK_z) (matScaled 1 err1BK_z)
        (matScaled 1 err1CK_z) *
      (1 - transferMatrix (matScaled 1 err1A_z) (matScaled 1 err1B_z) (matScaled 100 err1C_z) *
        transferMatrix (matScaled 1 err1AK_z) (matScaled 1 err1BK_z)
          (matScaled 1 err1CK_z))⁻¹ *
      transferMatrix (matScaled 1 err1A_z) (matScaled 1 err1B_z) (matScaled 100 err1C_z)) ^ 2 = _
    rw [hcl.2.2.2.1, ht3]
    norm_num [kP1_1]
  have hKY_sq : h2Norm (K * Y) ^ 2 = 655303 / 708806 := by
    change h2Norm (transferMatrix (matScaled 1 err1AK_z) (matScaled 1 err1BK_z)
        (matScaled 1 err1CK_z) *
      (1 - transferMatrix (matScaled 1 err1A_z) (matScaled 1 err1B_z) (matScaled 100 err1C_z) *
        transferMatrix (matScaled 1 err1AK_z) (matScaled 1 err1BK_z)
          (matScaled 1 err1CK_z))⁻¹) ^ 2 = _
    rw [hcl.2.2.2.2.1, ht4]
    norm_num [kP1_2]
  have hX_h2_ub : h2Norm X ≤ 1 / 100 := by
    have hsq : h2Norm X ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by rw [hX_sq]; norm_num
    nlinarith [l2Norm_nonneg X]
  have hXK_h2_ub : h2Norm (X * K) ≤ 1 / 100 := by
    have hsq : h2Norm (X * K) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by rw [hXK_sq]; norm_num
    nlinarith [l2Norm_nonneg (X * K)]
  have hKX_h2_ub : h2Norm (K * X) ≤ 1 / 100 := by
    have hsq : h2Norm (K * X) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by rw [hKX_sq]; norm_num
    nlinarith [l2Norm_nonneg (K * X)]
  have hKY_h2_ub : h2Norm (K * Y) ≤ 1 := by
    have hsq : h2Norm (K * Y) ^ 2 ≤ (1 : ℝ) ^ 2 := by rw [hKY_sq]; norm_num
    nlinarith [l2Norm_nonneg (K * Y)]
  have hΔ_eq : Δ = -transferMatrix !![(-2 : ℝ)] !![1] !![-1] := by
    dsimp only [Δ, K_r, K]
    rw [err1_K_split]; abel
  have hΔ_hinf_eq : hInfNorm Δ = 1 / 2 := by
    have h := firstOrder_hInfNorm_eq (a := 2) (by norm_num) (1 : ℝ) (-1 : ℝ)
    change lInfNorm Δ = 1 / 2
    rw [hΔ_eq, lInfNorm_neg]
    change hInfNorm (transferMatrix !![(-2 : ℝ)] !![1] !![-1]) = 1 / 2
    rw [h.2]
    norm_num
  have hΔ_h2_eq : h2Norm Δ = 1 / 2 := by
    have h := firstOrder_h2Norm_sq_eq (a := 2) (by norm_num) (1 : ℝ) (-1 : ℝ)
    have hsq : h2Norm Δ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      change l2Norm Δ ^ 2 = _
      rw [hΔ_eq, l2Norm_neg, h]; norm_num
    nlinarith [l2Norm_nonneg Δ]
  have hcl_blocks := closedLoop_blocks_matScaled (n := 1) (q := 2) (m := 1) (p := 1)
    (kM := 100) (kA := 1) (kB := 1) (kC := 100) (kAK := 1) (kBK := 1) (kCK := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    err1A_z err1B_z err1C_z err1AK_z err1BK_z err1CK_z cert1_Mz (by decide)
  have hDX1_ne0 : intPoly cDX1_z ≠ 0 := intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)
  have hDX1_im : ∀ ω : ℝ, ((intPoly cDX1_z).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := by
    have hchk : checkEvenRePosZ cDX1_z cDX1_z = true := by decide
    exact eval_imag_intPoly_ne_zero (by decide) cDX1_z hchk
  have hX_rf : X 0 0 =
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly cNX1_z) /
        algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDX1_z) := by
    have hx := congrFun (congrFun hcl_blocks.1 0) 0
    have htr := transferMatrix_siso_eq_div_of_intPoly (kM := 100) (kB := 1) (kC := 100)
      (by decide) (by decide) (by decide)
      cert1_Mz (padTopZ (q := 2) err1B_z) (padLeftZ (q := 2) err1C_z)
      cDX1_z cNX1_z cQ1_z hDX1_ne0 (by decide)
    change X 0 0 = _ at hx
    rw [hx, htr]
    have hc100 : Polynomial.C ((100 : ℤ) : ℝ) = Polynomial.C (100 : ℝ) := by norm_num
    have hbc : Polynomial.C (((1 * 100 : ℤ) : ℝ)) = Polynomial.C (100 : ℝ) := by norm_num
    rw [hc100, hbc, map_mul, map_mul, mul_div_mul_left _ _
      (RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (by norm_num)))]
  have hKX_rf : (K * X) 0 0 =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 100 * intPoly cNKX1_z) /
        algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDX1_z) := by
    have hkx := congrFun (congrFun hcl_blocks.2.2.1 0) 0
    have htr := transferMatrix_siso_eq_div_of_intPoly (kM := 100) (kB := 1) (kC := 1)
      (by decide) (by decide) (by decide)
      cert1_Mz (padTopZ (q := 2) err1B_z) (padRightZ (n := 1) err1CK_z)
      cDX1_z cNKX1_z cQ1_z hDX1_ne0 (by decide)
    have hmul_eq : (K * X) 0 0 =
        (transferMatrix (matScaled 1 err1AK_z) (matScaled 1 err1BK_z) (matScaled 1 err1CK_z) *
          (1 - transferMatrix (matScaled 1 err1A_z) (matScaled 1 err1B_z) (matScaled 100 err1C_z) *
            transferMatrix (matScaled 1 err1AK_z) (matScaled 1 err1BK_z)
              (matScaled 1 err1CK_z))⁻¹ *
          transferMatrix (matScaled 1 err1A_z) (matScaled 1 err1B_z)
            (matScaled 100 err1C_z)) 0 0 := by
      dsimp only [K, X, Y, G, err1A, err1B, err1C, err1AK, err1BK, err1CK]
      rw [Matrix.mul_assoc]
    rw [hmul_eq, hkx, htr]
    simp
  have hX_inf_ub : hInfNorm X ≤ 1 / 50 := by
    refine lInfNorm_siso_le_of_intPoly (by decide) (by decide) cDX1_z cNX1_z hX_rf hDX1_im
      (K_num := 1) (K_den := 2500) (by decide) (by norm_num) (by norm_num) (by decide)
  have hKX_inf_ub : hInfNorm (K * X) ≤ 1 / 50 := by
    let cN_scaled : Fin 2 → ℤ := fun i ↦ 100 * cNKX1_z i
    have hsc : Polynomial.C (100 : ℝ) * intPoly cNKX1_z = intPoly cN_scaled := by
      ext k
      rcases k with _ | _ | k <;> simp [coeff_intPoly, cN_scaled, cNKX1_z] <;> norm_num
    have hKX_rf' : (K * X) 0 0 =
        algebraMap ℝ[X] (RatFunc ℝ) (intPoly cN_scaled) /
          algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDX1_z) := by
      rw [hKX_rf, hsc]
    refine lInfNorm_siso_le_of_intPoly (by decide) (by decide) cDX1_z cN_scaled hKX_rf' hDX1_im
      (K_num := 1) (K_den := 2500) (by decide) (by norm_num) (by norm_num) (by decide)
  have hT_rhinf : MemRHInf (closedLoopTransfer G K) := (lemma_stability_frequency_forward hcl.1).2
  have hG_sp := isStrictlyProper_transferMatrix err1A err1B err1C
  have hK_sp := isStrictlyProper_transferMatrix err1AK err1BK err1CK
  have h1GK := isUnit_one_sub_feedback hG_sp hK_sp.isProper
  obtain ⟨hX_rh2, _, hY_rhinf, hKX_rh2, _⟩ :=
    closedLoop_blocks_memRH_of_memRHInf hG_sp hK_sp hT_rhinf
  have hKX_rhinf : MemRHInf (K * X) := by
    have heq : K * X = K * Y * G := (Matrix.mul_assoc K Y G).symm
    rw [heq]; exact hKX_rh2.memRHInf
  have hY_eq_add : Y = 1 + K * X := by
    have h1 := (closedLoop_transfer_identities h1GK.1).1
    have hcomm : X * K = K * X := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique,
        Fintype.sum_unique]
      exact mul_comm _ _
    change (1 - G * K)⁻¹ = 1 + K * X
    rw [h1]
    change X * K + 1 = 1 + K * X
    rw [hcomm, add_comm]
  have hY_inf_ub : hInfNorm Y ≤ 51 / 50 := by
    have h1_le : lInfNorm (1 : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) ≤ 1 :=
      ciSup_le fun ω ↦ by rw [evalTransfer_one]; exact matrixOpNorm_one_le
    calc hInfNorm Y = hInfNorm (1 + K * X) := by rw [hY_eq_add]
      _ ≤ lInfNorm (1 : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) + hInfNorm (K * X) :=
          lInfNorm_add_le memRHInf_one.memRLInf hKX_rhinf.memRLInf
      _ ≤ 1 + 1 / 50 := add_le_add h1_le hKX_inf_ub
      _ = 51 / 50 := by norm_num
  have hX_inf_nn : 0 ≤ hInfNorm X := hInfNorm_nonneg hX_rh2.memRHInf.memRLInf
  have hKX_inf_nn : 0 ≤ hInfNorm (K * X) := hInfNorm_nonneg hKX_rhinf.memRLInf
  have hY_inf_nn : 0 ≤ hInfNorm Y := hInfNorm_nonneg hY_rhinf.memRLInf
  have hXΔ_lt : hInfNorm X * hInfNorm Δ < 1 := by
    rw [hΔ_hinf_eq]
    nlinarith
  have hΔ_lt_inv : hInfNorm Δ < (hInfNorm X)⁻¹ := by
    by_cases hX0 : hInfNorm X = 0
    · rw [hX0, _root_.inv_zero, hΔ_hinf_eq]
      have hpos : 0 < hInfNorm X := by
        have hle : ‖evalEntry (X 0 0) (Complex.I * (0 : ℝ))‖ ≤ hInfNorm X :=
          le_lInfNorm_siso_eval_imag hX_rh2.memRHInf.memRLInf 0
        rw [hX_rf, evalEntry_algebraMap_div (hDX1_im 0)] at hle
        have hv : (0 : ℝ) <
            ‖((intPoly cNX1_z).map Complex.ofRealHom).eval (Complex.I * (0 : ℝ)) /
              ((intPoly cDX1_z).map Complex.ofRealHom).eval (Complex.I * (0 : ℝ))‖ := by
          simp [intPoly_def, cNX1_z, cDX1_z, Fin.sum_univ_three, Fin.sum_univ_four]
        linarith
      exact absurd hpos (by rw [hX0]; exact lt_irrefl 0)
    · have hX_pos : 0 < hInfNorm X := lt_of_le_of_ne hX_inf_nn (Ne.symm hX0)
      rw [← one_div, lt_div_iff₀ hX_pos, mul_comm]
      exact hXΔ_lt
  have hmod_lt : modalModeImportance 1 (-2 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] <
      modalModeImportance 1 (-1 : ℂ) !![(1 : ℂ)] !![(2 : ℂ)] := by
    have h1 : modalModeImportance 1 (-2 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] = 1 / 2 := by
      have hre : (-2 : ℂ).re < 0 := by norm_num
      rw [modalModeImportance_def, ite_eq_left_iff.mpr fun h ↦ absurd hre h]
      have hjb : Matrix.upperJordanBlock 1 (-2 : ℂ) = !![(-(2 : ℝ) : ℂ)] := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      have hB_eq : !![(1 : ℂ)] = !![((1 : ℝ) : ℂ)] := by ext i j; simp
      have hC_eq : !![(-1 : ℂ)] = !![((-1 : ℝ) : ℂ)] := by ext i j; simp
      rw [hjb, hB_eq, hC_eq, complexHInfNorm_firstOrder_eq (a := 2) (by norm_num) 1 (-1)]
      norm_num
    have h2 : modalModeImportance 1 (-1 : ℂ) !![(1 : ℂ)] !![(2 : ℂ)] = 2 := by
      have hre : (-1 : ℂ).re < 0 := by norm_num
      rw [modalModeImportance_def, ite_eq_left_iff.mpr fun h ↦ absurd hre h]
      have hjb : Matrix.upperJordanBlock 1 (-1 : ℂ) = !![(-(1 : ℝ) : ℂ)] := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      have hB_eq : !![(1 : ℂ)] = !![((1 : ℝ) : ℂ)] := by ext i j; simp
      have hC_eq : !![(2 : ℂ)] = !![((2 : ℝ) : ℂ)] := by ext i j; simp
      rw [hjb, hB_eq, hC_eq, complexHInfNorm_firstOrder_eq (a := 1) (by norm_num) 1 2]
      norm_num
    rw [h1, h2]; norm_num
  have hden_ge : (99 / 100 : ℝ) ≤ 1 - hInfNorm X * hInfNorm Δ := by
    rw [hΔ_hinf_eq]; nlinarith
  have hfac_ub : (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 ≤ (100 / 99 : ℝ) ^ 2 := by
    have hinv : (1 - hInfNorm X * hInfNorm Δ)⁻¹ ≤ 100 / 99 := by
      calc (1 - hInfNorm X * hInfNorm Δ)⁻¹ ≤ (99 / 100 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) hden_ge
        _ = 100 / 99 := by norm_num
    have hinv_nn : 0 ≤ (1 - hInfNorm X * hInfNorm Δ)⁻¹ :=
      inv_nonneg.mpr (by linarith)
    exact pow_le_pow_left₀ hinv_nn hinv 2
  have hS1_pr_ub : S₁_printed ≤
      2 * (1 / 2) * (1 / 100) * (1 / 100) +
        (1 / 2) * (1 * (51 / 50) + (1 / 100) * (1 / 50)) * (1 + 1 / 50) := by
    dsimp only [S₁_printed]
    rw [hΔ_hinf_eq, hΔ_h2_eq]
    have h1 : 2 * (1 / 2 : ℝ) * h2Norm X * h2Norm (X * K) ≤
        2 * (1 / 2) * (1 / 100) * (1 / 100) := by
      have hh : h2Norm X * h2Norm (X * K) ≤ (1 / 100) * (1 / 100) :=
        mul_le_mul hX_h2_ub hXK_h2_ub (l2Norm_nonneg _) (by norm_num)
      linarith
    have h2a : h2Norm (K * Y) * hInfNorm Y ≤ 1 * (51 / 50) :=
      mul_le_mul hKY_h2_ub hY_inf_ub hY_inf_nn (by norm_num)
    have h2b : h2Norm (K * X) * hInfNorm X ≤ (1 / 100) * (1 / 50) :=
      mul_le_mul hKX_h2_ub hX_inf_ub hX_inf_nn (by norm_num)
    have h2_in : (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
          (1 + hInfNorm (K * X)) ≤
        (1 * (51 / 50) + (1 / 100) * (1 / 50)) * (1 + 1 / 50) :=
      mul_le_mul (add_le_add h2a h2b) (by linarith) (by positivity) (by positivity)
    have h2 : (1 / 2 : ℝ) * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
          (1 + hInfNorm (K * X)) ≤
        (1 / 2) * (1 * (51 / 50) + (1 / 100) * (1 / 50)) * (1 + 1 / 50) := by
      calc (1 / 2 : ℝ) * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
            (1 + hInfNorm (K * X))
          = (1 / 2 : ℝ) * ((h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
              (1 + hInfNorm (K * X))) := by ring
        _ ≤ (1 / 2) * ((1 * (51 / 50) + (1 / 100) * (1 / 50)) * (1 + 1 / 50)) :=
            mul_le_mul_of_nonneg_left h2_in (by norm_num)
        _ = (1 / 2) * (1 * (51 / 50) + (1 / 100) * (1 / 50)) * (1 + 1 / 50) := by ring
    linarith
  have hS2_ub : S₂ ≤
      (1 / 2 : ℝ) ^ 2 * (1 / 100) ^ 2 +
        (1 / 2) ^ 2 * ((51 / 50) ^ 2 + (1 / 50) ^ 2) * (1 + 1 / 50) ^ 2 := by
    dsimp only [S₂]
    rw [hΔ_hinf_eq, hΔ_h2_eq]
    have h1 : (1 / 2 : ℝ) ^ 2 * h2Norm X ^ 2 ≤ (1 / 2) ^ 2 * (1 / 100) ^ 2 := by
      have hxsq : h2Norm X ^ 2 ≤ (1 / 100) ^ 2 := by rw [hX_sq]; norm_num
      linarith
    have hYsq : hInfNorm Y ^ 2 ≤ (51 / 50) ^ 2 := pow_le_pow_left₀ hY_inf_nn hY_inf_ub 2
    have hXsq : hInfNorm X ^ 2 ≤ (1 / 50) ^ 2 := pow_le_pow_left₀ hX_inf_nn hX_inf_ub 2
    have hKsq : (1 + hInfNorm (K * X)) ^ 2 ≤ (1 + 1 / 50) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2_in : (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2 ≤
        ((51 / 50) ^ 2 + (1 / 50) ^ 2) * (1 + 1 / 50) ^ 2 :=
      mul_le_mul (add_le_add hYsq hXsq) hKsq (sq_nonneg _) (by positivity)
    have h2 : (1 / 2 : ℝ) ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2 ≤
        (1 / 2) ^ 2 * ((51 / 50) ^ 2 + (1 / 50) ^ 2) * (1 + 1 / 50) ^ 2 := by
      calc (1 / 2 : ℝ) ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2
          = (1 / 2 : ℝ) ^ 2 * ((hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2) := by
            ring
        _ ≤ (1 / 2) ^ 2 * (((51 / 50) ^ 2 + (1 / 50) ^ 2) * (1 + 1 / 50) ^ 2) :=
            mul_le_mul_of_nonneg_left h2_in (by norm_num)
        _ = (1 / 2) ^ 2 * ((51 / 50) ^ 2 + (1 / 50) ^ 2) * (1 + 1 / 50) ^ 2 := by ring
    linarith
  have h_printed_lt :
      (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 * (lqgCost G K + S₁_printed + S₂) < lqgCost G K_r := by
    have hsum_nn : 0 ≤ lqgCost G K + S₁_printed + S₂ := by
      have hJ_nn : 0 ≤ lqgCost G K := by rw [hJK]; norm_num
      have hS1_nn : 0 ≤ S₁_printed := by
        dsimp only [S₁_printed]
        rw [hΔ_hinf_eq, hΔ_h2_eq]
        have hX0 : 0 ≤ h2Norm X := l2Norm_nonneg X
        have hXK0 : 0 ≤ h2Norm (X * K) := l2Norm_nonneg (X * K)
        have hKY0 : 0 ≤ h2Norm (K * Y) := l2Norm_nonneg (K * Y)
        have hKX0 : 0 ≤ h2Norm (K * X) := l2Norm_nonneg (K * X)
        positivity
      have hS2_nn : 0 ≤ S₂ := by
        dsimp only [S₂]
        rw [hΔ_hinf_eq, hΔ_h2_eq]
        have hX0 : 0 ≤ h2Norm X := l2Norm_nonneg X
        positivity
      linarith
    have hsum_ub : lqgCost G K + S₁_printed + S₂ ≤
        6554146203 / 7088060000 +
          (2 * (1 / 2) * (1 / 100) * (1 / 100) +
            (1 / 2) * (1 * (51 / 50) + (1 / 100) * (1 / 50)) * (1 + 1 / 50)) +
          ((1 / 2) ^ 2 * (1 / 100) ^ 2 +
            (1 / 2) ^ 2 * ((51 / 50) ^ 2 + (1 / 50) ^ 2) * (1 + 1 / 50) ^ 2) := by
      rw [hJK]; linarith
    have hprod_le := mul_le_mul hfac_ub hsum_ub hsum_nn (by positivity)
    rw [hJKr]
    linarith [hprod_le]
  have hKlt_hurw : err1AK.IsHurwitzStable := by
    have heq : err1AK = Matrix.diagonal ![-1, -2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [err1AK, matScaled_def, err1AK_z]
    rw [heq, Matrix.isHurwitzStable_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hKr_hurw : err1AKr.IsHurwitzStable := by
    have heq : err1AKr = !![(-1 : ℝ)] := by
      ext i j; simp [err1AKr, matScaled_def, err1AKr_z]
    rw [heq]
    exact firstOrder_isHurwitzStable zero_lt_one
  have hK_split0 : transferMatrix err1AK err1BK err1CK =
      transferMatrix err1AK err1BK err1CK +
        transferMatrix (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 0 := by
    have hz : transferMatrix (0 : Matrix (Fin 0) (Fin 0) ℝ)
        (0 : Matrix (Fin 0) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ) = 0 := by
      ext i j; simp [transferMatrix_def]
    rw [hz, add_zero]
  have hge_c : (0 : Matrix (Fin 0) (Fin 0) ℝ).IsControllable (0 : Matrix (Fin 0) (Fin 1) ℝ) := by
    rw [Matrix.isControllable_iff_isObservable_transpose_field,
      Matrix.isObservable_iff_forall_eq_zero]
    intro x _
    exact Subsingleton.elim x 0
  have hge_o : (0 : Matrix (Fin 0) (Fin 0) ℝ).IsObservable (0 : Matrix (Fin 1) (Fin 0) ℝ) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x _
    exact Subsingleton.elim x 0
  have hKr_diff_lt : hInfNorm (transferMatrix err1AK err1BK err1CK -
      transferMatrix err1AKr err1BKr err1CKr) < (hInfNorm X)⁻¹ := by
    have hdiff_eq : transferMatrix err1AK err1BK err1CK -
        transferMatrix err1AKr err1BKr err1CKr = -Δ := by
      dsimp only [Δ, K, K_r]; abel
    change lInfNorm _ < _
    rw [hdiff_eq, lInfNorm_neg]
    exact hΔ_lt_inv
  have hcor := corollary_modal_truncation_stable_unstable hcl.1 hK_split0 hKlt_hurw hge_c hge_o
    hKr_hurw hKr_diff_lt
  have hrep_le : lqgCost G K_r ≤ (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 *
      (lqgCost G K + S₁_repaired + S₂) := by
    have hfrom : transferMatrix (Matrix.fromBlocks err1AKr 0 0 (0 : Matrix (Fin 0) (Fin 0) ℝ))
        (Matrix.fromRows err1BKr (0 : Matrix (Fin 0) (Fin 1) ℝ))
        (Matrix.fromCols err1CKr (0 : Matrix (Fin 1) (Fin 0) ℝ)) = K_r := by
      rw [transferMatrix_fromBlocks_diag]
      have hz : transferMatrix (0 : Matrix (Fin 0) (Fin 0) ℝ)
          (0 : Matrix (Fin 0) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ) = 0 := by
        ext i j; simp [transferMatrix_def]
      rw [hz, add_zero]
    have h2 := hcor.2
    rw [hfrom] at h2
    exact h2
  exact ⟨hGc, hGo, hKc, hKo, hKrc, hKro, hcl.1, hclr.1, hmod_lt, hΔ_lt_inv, hJK, hJKr,
    h_printed_lt, hrep_le⟩

end Erratum1Counterexample

/-! ### 2. Counterexample for `Erratum 2a` (`arxiv.tex` lines 1047 & 1054, Theorem 3) -/

section Erratum2aCounterexample

/-- Integer plant state matrix `A` for the `Erratum 2a` counterexample. -/
def err2aA_z : Matrix (Fin 1) (Fin 1) ℤ := !![-4]
/-- Integer plant input matrix `B` for the `Erratum 2a` counterexample. -/
def err2aB_z : Matrix (Fin 1) (Fin 1) ℤ := !![1]
/-- Integer plant output matrix `C` for the `Erratum 2a` counterexample. -/
def err2aC_z : Matrix (Fin 1) (Fin 1) ℤ := !![-2]
/-- Integer controller state matrix `A_K` (`5` scaled) for `Erratum 2a`. -/
def err2aAK_z : Matrix (Fin 2) (Fin 2) ℤ := !![10, 0; 0, -1]
/-- Integer controller input matrix `B_K` for the `Erratum 2a` counterexample. -/
def err2aBK_z : Matrix (Fin 2) (Fin 1) ℤ := !![1; 1]
/-- Integer controller output matrix `C_K` for the `Erratum 2a` counterexample. -/
def err2aCK_z : Matrix (Fin 1) (Fin 2) ℤ := !![6, -1]
/-- Integer reduced controller state matrix `A_{K,r}` (`5` scaled) for `Erratum 2a`. -/
def err2aAKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![-1]
/-- Integer reduced controller input matrix `B_{K,r}` for `Erratum 2a`. -/
def err2aBKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![1]
/-- Integer reduced controller output matrix `C_{K,r}` for `Erratum 2a`. -/
def err2aCKr_z : Matrix (Fin 1) (Fin 1) ℤ := !![-1]

/-- Plant state matrix `A` for the `Erratum 2a` counterexample. -/
def err2aA : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2aA_z
/-- Plant input matrix `B` for the `Erratum 2a` counterexample. -/
def err2aB : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2aB_z
/-- Plant output matrix `C` for the `Erratum 2a` counterexample. -/
def err2aC : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2aC_z
/-- Controller state matrix `A_K` for the `Erratum 2a` counterexample. -/
def err2aAK : Matrix (Fin 2) (Fin 2) ℝ := matScaled 5 err2aAK_z
/-- Controller input matrix `B_K` for the `Erratum 2a` counterexample. -/
def err2aBK : Matrix (Fin 2) (Fin 1) ℝ := matScaled 1 err2aBK_z
/-- Controller output matrix `C_K` for the `Erratum 2a` counterexample. -/
def err2aCK : Matrix (Fin 1) (Fin 2) ℝ := matScaled 1 err2aCK_z
/-- Reduced controller state matrix `A_{K,r}` for the `Erratum 2a` counterexample. -/
def err2aAKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 5 err2aAKr_z
/-- Reduced controller input matrix `B_{K,r}` for the `Erratum 2a` counterexample. -/
def err2aBKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2aBKr_z
/-- Reduced controller output matrix `C_{K,r}` for the `Erratum 2a` counterexample. -/
def err2aCKr : Matrix (Fin 1) (Fin 1) ℝ := matScaled 1 err2aCKr_z

private def cert2a_Mz : Matrix (Fin 3) (Fin 3) ℤ := !![-20, 30, -5; -10, 10, 0; -10, 0, -1]
private def cert2a_Lz : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1024, 0, 0; -1962, 1024, 0; -75, -476, 1024]
private def cert2a_dz : Fin 3 → ℤ := ![46378, 95814, 1024]
private def cert2a_Sz : Matrix (Fin 3) (Fin 3) ℤ := !![1024, -49, -2; 0, 1024, 13; 0, 0, 1024]

private def cert2a_inv_Mz : Matrix (Fin 3) (Fin 3) ℤ := !![-11, -72, -36; 5, 0, 0; 0, 5, 0]
private def cert2a_inv_Lz : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1024, 0, 0; 657, 1024, 0; 222, 508, 1024]
private def cert2a_inv_dz : Fin 3 → ℤ := ![1024, 15548, 4041]
private def cert2a_inv_Sz : Matrix (Fin 3) (Fin 3) ℤ := !![1024, 0, -2; 0, 1024, -4; 0, 0, 1024]

private def cN2a_inv_z : Fin 4 → ℤ := ![24, 12, 11, 5]
private def cD2a_inv_z : Fin 4 → ℤ := ![36, 72, 11, 5]

/-- **Counterexample for `Erratum 2a` (`arxiv.tex:1047, 1054`, Theorem 3)**:
with `G = -2/(s + 4)`, `K = 6/(s - 2) - 1/(s + 1/5)`, and `K_r = -1/(s + 1/5)`, `(G, K, K_r)`
are minimal, `K` internally stabilizes `G`, `Δ = 6/(s - 2)` has no mode at `0`, Algorithm 3
strictly prefers truncating the unstable mode `6/(s - 2)` (`3 < 5`), and the printed condition
`(1 - X Δ)⁻¹ ∈ RH_∞` holds, yet `(1 + X Δ)⁻¹ ∉ RH_∞` (`Erratum 2d`) and `K_r` fails to
internally stabilize `G`. -/
theorem theorem_modal_truncation_SISO_erratum2a_counterexample :
    let G := transferMatrix err2aA err2aB err2aC
    let K := transferMatrix err2aAK err2aBK err2aCK
    let K_r := transferMatrix err2aAKr err2aBKr err2aCKr
    let X := (1 - G * K)⁻¹ * G
    let Δ := K - K_r
    err2aA.IsControllable err2aB ∧ err2aA.IsObservable err2aC ∧
    err2aAK.IsControllable err2aBK ∧ err2aAK.IsObservable err2aCK ∧
    err2aAKr.IsControllable err2aBKr ∧ err2aAKr.IsObservable err2aCKr ∧
    IsInternallyStabilizing err2aA err2aB err2aC err2aAK err2aBK err2aCK ∧
    (denomPolyℂ (Δ 0 0)).eval 0 ≠ 0 ∧
    modalModeImportance 1 (2 : ℂ) !![(1 : ℂ)] !![(6 : ℂ)] <
      modalModeImportance 1 (-1 / 5 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] ∧
    MemRHInf (1 - X * Δ)⁻¹ ∧
    ¬ MemRHInf (1 + X * Δ)⁻¹ ∧
    ¬ IsInternallyStabilizing err2aA err2aB err2aC err2aAKr err2aBKr err2aCKr := by
  intro G K K_r X Δ
  have hGc : err2aA.IsControllable err2aB :=
    isControllable_of_int_det1 (by decide) (by decide) err2aA_z err2aB_z (by decide)
  have hGo : err2aA.IsObservable err2aC :=
    isObservable_of_int_det1 (by decide) (by decide) err2aA_z err2aC_z (by decide)
  have hKc : err2aAK.IsControllable err2aBK :=
    isControllable_of_int_det2 (by decide) (by decide) err2aAK_z err2aBK_z (by decide)
  have hKo : err2aAK.IsObservable err2aCK :=
    isObservable_of_int_det2 (by decide) (by decide) err2aAK_z err2aCK_z (by decide)
  have hKrc : err2aAKr.IsControllable err2aBKr :=
    isControllable_of_int_det1 (by decide) (by decide) err2aAKr_z err2aBKr_z (by decide)
  have hKro : err2aAKr.IsObservable err2aCKr :=
    isObservable_of_int_det1 (by decide) (by decide) err2aAKr_z err2aCKr_z (by decide)
  have hstab := isHurwitzStable_closedLoopA_of_int_lyapunov (kM := 5) (kA := 1) (kB := 1)
    (kC := 1) (kAK := 5) (kBK := 1) (kCK := 1) (kL := 1024) (kS := 1024)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    err2aA_z err2aB_z err2aC_z err2aAK_z err2aBK_z err2aCK_z
    cert2a_Mz cert2a_Lz cert2a_dz cert2a_Sz (by decide) (by decide)
  have hK_split : transferMatrix err2aAK err2aBK err2aCK =
      transferMatrix err2aAKr err2aBKr err2aCKr + transferMatrix !![(2 : ℝ)] !![1] !![6] := by
    have hA : err2aAK.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks !![(2 : ℝ)] 0 0 err2aAKr := by
      (ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [finSumFinEquiv, err2aAK, err2aAKr, matScaled_def, err2aAK_z, err2aAKr_z]);
        norm_num
    have hB : err2aBK.reindex finSumFinEquiv.symm (Equiv.refl (Fin 1)) =
        Matrix.fromRows !![(1 : ℝ)] err2aBKr := by
      ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
        simp [finSumFinEquiv, err2aBK, err2aBKr, matScaled_def, err2aBK_z, err2aBKr_z]
    have hC : err2aCK.reindex (Equiv.refl (Fin 1)) finSumFinEquiv.symm =
        Matrix.fromCols !![(6 : ℝ)] err2aCKr := by
      ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [finSumFinEquiv, err2aCK, err2aCKr, matScaled_def, err2aCK_z, err2aCKr_z]
    rw [← transferMatrix_reindex_eq (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        err2aAK err2aBK err2aCK, hA, hB, hC,
      transferMatrix_fromBlocks_diag !![(2 : ℝ)] err2aAKr !![1] err2aBKr !![6] err2aCKr,
      add_comm]
  have hΔ_eq : Δ = transferMatrix !![(2 : ℝ)] !![1] !![6] := by
    dsimp only [Δ, K, K_r]; rw [hK_split]; abel
  have hΔ0 : (denomPolyℂ (Δ 0 0)).eval 0 ≠ 0 := by
    rw [hΔ_eq, firstOrder_transfer_entry]
    have hdvd : (algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (1 * 6 : ℝ)) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C 2)).denom ∣
        Polynomial.X - Polynomial.C 2 :=
      (RatFunc.denom_dvd (Polynomial.X_sub_C_ne_zero 2)).2 ⟨Polynomial.C (1 * 6 : ℝ), rfl⟩
    refine evalEntry_denom_dvd hdvd ?_
    simp
  have hmod_lt : modalModeImportance 1 (2 : ℂ) !![(1 : ℂ)] !![(6 : ℂ)] <
      modalModeImportance 1 (-1 / 5 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] := by
    have h1 : modalModeImportance 1 (2 : ℂ) !![(1 : ℂ)] !![(6 : ℂ)] = 3 := by
      have hre : ¬ (2 : ℂ).re < 0 := by norm_num
      rw [modalModeImportance_def, ite_eq_right_iff.mpr fun h ↦ absurd h hre]
      have hinv : (Matrix.upperJordanBlock 1 (2 : ℂ))⁻¹ = !![(1 / 2 : ℂ)] := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero,
          Matrix.upperJordanBlock_apply_diag, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.one_apply_eq]
        norm_num
      rw [hinv, siso_matrixOpNorm_eq_norm]
      simp only [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Matrix.of_apply,
        Matrix.cons_val_zero]
      norm_num
    have h2 : modalModeImportance 1 (-1 / 5 : ℂ) !![(1 : ℂ)] !![(-1 : ℂ)] = 5 := by
      have hre : (-1 / 5 : ℂ).re < 0 := by norm_num
      rw [modalModeImportance_def, ite_eq_left_iff.mpr fun h ↦ absurd hre h]
      have hjb : Matrix.upperJordanBlock 1 (-1 / 5 : ℂ) = !![(-(1 / 5 : ℝ) : ℂ)] := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.upperJordanBlock_apply_diag, Matrix.of_apply, Matrix.cons_val_zero]
        norm_num
      have hB_eq : !![(1 : ℂ)] = !![((1 : ℝ) : ℂ)] := by ext i j; simp
      have hC_eq : !![(-1 : ℂ)] = !![((-1 : ℝ) : ℂ)] := by ext i j; simp
      rw [hjb, hB_eq, hC_eq, complexHInfNorm_firstOrder_eq (a := 1 / 5) (by norm_num) 1 (-1)]
      norm_num
    rw [h1, h2]; norm_num
  have hG0 : G 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (-Polynomial.C 2) /
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 4) := by
    have h0 := firstOrder_transfer_entry (-4 : ℝ) 1 (-2 : ℝ)
    have hG_m : G = transferMatrix !![(-4 : ℝ)] !![1] !![-2] := by
      dsimp only [G, err2aA, err2aB, err2aC, matScaled_def, err2aA_z, err2aB_z, err2aC_z]
      congr 1 <;> ext i j <;> simp
    rw [hG_m, h0]
    simp [sub_eq_add_neg]
  have hKr0 : K_r 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (-Polynomial.C 5) /
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 5 * Polynomial.X + 1) := by
    have h0 := firstOrder_transfer_entry (-1 / 5 : ℝ) 1 (-1 : ℝ)
    have hKr_m : K_r = transferMatrix !![(-1 / 5 : ℝ)] !![1] !![-1] := by
      dsimp only [K_r, err2aAKr, err2aBKr, err2aCKr, matScaled_def, err2aAKr_z, err2aBKr_z,
        err2aCKr_z]
      (congr 1 <;> ext i j <;> simp); norm_num
    rw [hKr_m, h0]
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have hden1 : φ (Polynomial.X - Polynomial.C (-1 / 5 : ℝ)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
    have hden2 : φ (Polynomial.C 5 * Polynomial.X + 1) ≠ 0 := RatFunc.algebraMap_ne_zero fun h0 ↦ by
      have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
      simp at hc
    rw [div_eq_div_iff hden1 hden2, ← map_mul, ← map_mul]
    congr 1
    simp only [mul_add, mul_sub, ← Polynomial.C_mul, ← Polynomial.C_neg]
    norm_num
    ring
  have hΔ0_rf : Δ 0 0 = algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 6) /
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C 2) := by
    rw [hΔ_eq, firstOrder_transfer_entry]
    norm_num
  have hK0 : K 0 0 =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 25 * Polynomial.X + Polynomial.C 16) /
        algebraMap ℝ[X] (RatFunc ℝ) ((Polynomial.X - Polynomial.C 2) *
          (Polynomial.C 5 * Polynomial.X + 1)) := by
    have hk_eq : K 0 0 = K_r 0 0 + Δ 0 0 := by
      dsimp only [K, K_r, Δ]
      rw [Matrix.sub_apply, add_sub_cancel]
    rw [hk_eq, hKr0, hΔ0_rf]
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have hd1 : φ (Polynomial.C 5 * Polynomial.X + 1) ≠ 0 := RatFunc.algebraMap_ne_zero fun h0 ↦ by
      have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0; simp at hc
    have hd2 : φ (Polynomial.X - Polynomial.C 2) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
    rw [div_add_div _ _ hd1 hd2, ← map_mul, ← map_mul, ← map_add, ← map_mul]
    congr 1
    · simp only [map_ofNat]; ring
    · rw [mul_comm]
  have hinv_sub_rf : (1 - X * Δ)⁻¹ 0 0 =
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly cN2a_inv_z) /
        algebraMap ℝ[X] (RatFunc ℝ) (intPoly cD2a_inv_z) := by
    have hG_sp := isStrictlyProper_transferMatrix err2aA err2aB err2aC
    have hK_sp := isStrictlyProper_transferMatrix err2aAK err2aBK err2aCK
    have h1GK := isUnit_one_sub_feedback hG_sp hK_sp.isProper
    have hinv_d : ((1 - X * Δ)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) 0 0 =
        (1 - (X * Δ) 0 0)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
      have hadj : (1 - X * Δ).adjugate = 1 := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.adjugate_fin_one]
      have hdet : (1 - X * Δ).det = 1 - (X * Δ) 0 0 := by
        rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq]; rfl
      rw [hadj, hdet, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have h1X_d : (1 - G * K) 0 0 = 1 - G 0 0 * K 0 0 := by
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fintype.sum_unique]; rfl
    have hY_d : (1 - G * K)⁻¹ 0 0 = (1 - G 0 0 * K 0 0)⁻¹ := by
      have hy := congrFun (congrFun (Matrix.mul_nonsing_inv (1 - G * K)
        ((Matrix.isUnit_iff_isUnit_det _).mp h1GK.1)) 0) 0
      rw [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Matrix.one_apply_eq,
        h1X_d, mul_comm] at hy
      exact eq_inv_of_mul_eq_one_left hy
    have hX_d : X 0 0 = G 0 0 / (1 - G 0 0 * K 0 0) := by
      change ((1 - G * K)⁻¹ * G) 0 0 = _
      rw [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, hY_d, div_eq_inv_mul]
    have hXΔ_d : (X * Δ) 0 0 = X 0 0 * Δ 0 0 := by
      rw [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero]
    rw [hinv_d, hXΔ_d, hX_d, hG0, hK0, hΔ0_rf]
    set φ := algebraMap ℝ[X] (RatFunc ℝ)
    have h4 : φ (Polynomial.X + Polynomial.C 4) ≠ 0 := RatFunc.algebraMap_ne_zero fun h0 ↦ by
      have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0; simp at hc
    have h2 : φ (Polynomial.X - Polynomial.C 2) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 2)
    have h51 : φ (Polynomial.C 5 * Polynomial.X + 1) ≠ 0 := RatFunc.algebraMap_ne_zero fun h0 ↦ by
      have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0; simp at hc
    have h1GK_rf : φ ((Polynomial.X + Polynomial.C 4) * ((Polynomial.X - Polynomial.C 2) *
          (Polynomial.C 5 * Polynomial.X + 1)) -
          (-Polynomial.C 2) * (Polynomial.C 25 * Polynomial.X + Polynomial.C 16)) =
        φ (intPoly cN2a_inv_z) := by
      congr 1
      have hN0 : cN2a_inv_z 0 = 24 := rfl
      have hN1 : cN2a_inv_z 1 = 12 := rfl
      have hN2 : cN2a_inv_z 2 = 11 := rfl
      have hN3 : cN2a_inv_z 3 = 5 := rfl
      rw [intPoly_def, Fin.sum_univ_four]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl, hN0, hN1, hN2, hN3, Int.cast_ofNat, map_ofNat]
      ring
    have h1GKD_rf : φ ((Polynomial.X + Polynomial.C 4) * ((Polynomial.X - Polynomial.C 2) *
          (Polynomial.C 5 * Polynomial.X + 1)) -
          (-Polynomial.C 2) * (Polynomial.C 25 * Polynomial.X + Polynomial.C 16) -
          (-Polynomial.C 2) * Polynomial.C 6 * (Polynomial.C 5 * Polynomial.X + 1)) =
        φ (intPoly cD2a_inv_z) := by
      congr 1
      have hD0 : cD2a_inv_z 0 = 36 := rfl
      have hD1 : cD2a_inv_z 1 = 72 := rfl
      have hD2 : cD2a_inv_z 2 = 11 := rfl
      have hD3 : cD2a_inv_z 3 = 5 := rfl
      rw [intPoly_def, Fin.sum_univ_four]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl, hD0, hD1, hD2, hD3, Int.cast_ofNat, map_ofNat]
      ring
    have hN2a_ne : φ (intPoly cN2a_inv_z) ≠ 0 := RatFunc.algebraMap_ne_zero
      (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide))
    have h25 : (1 : RatFunc ℝ) - (φ (-Polynomial.C 2) / φ (Polynomial.X + Polynomial.C 4)) *
        (φ (Polynomial.C 25 * Polynomial.X + Polynomial.C 16) /
          φ ((Polynomial.X - Polynomial.C 2) * (Polynomial.C 5 * Polynomial.X + 1))) =
        φ (intPoly cN2a_inv_z) /
          (φ (Polynomial.X + Polynomial.C 4) *
            (φ (Polynomial.X - Polynomial.C 2) * φ (Polynomial.C 5 * Polynomial.X + 1))) := by
      rw [← h1GK_rf, map_mul φ (Polynomial.X - Polynomial.C 2)]
      simp only [map_sub, map_mul, map_neg]
      have h2' : φ Polynomial.X - φ (Polynomial.C 2) ≠ 0 := by rw [← map_sub]; exact h2
      field_simp [h4, h2', h51]
    have h25' : (1 : RatFunc ℝ) -
        (φ (-Polynomial.C 2) / φ (Polynomial.X + Polynomial.C 4)) /
          (φ (intPoly cN2a_inv_z) /
            (φ (Polynomial.X + Polynomial.C 4) *
              (φ (Polynomial.X - Polynomial.C 2) * φ (Polynomial.C 5 * Polynomial.X + 1)))) *
          (φ (Polynomial.C 6) / φ (Polynomial.X - Polynomial.C 2)) =
        φ (intPoly cD2a_inv_z) / φ (intPoly cN2a_inv_z) := by
      have hLHS : φ (intPoly cN2a_inv_z) -
          φ ((-Polynomial.C 2) * Polynomial.C 6 * (Polynomial.C 5 * Polynomial.X + 1)) =
          φ (intPoly cD2a_inv_z) := by
        rw [← h1GK_rf, ← map_sub]; exact h1GKD_rf
      field_simp [h4, h2, h51, hN2a_ne]
      rw [← hLHS, map_mul, map_mul, map_neg]
      ring
    rw [h25, h25', inv_div]
  have hinv_hurw : (matScaled 5 cert2a_inv_Mz).IsHurwitzStable :=
    isHurwitzStable_of_int_lyapunov (kM := 5) (kL := 1024) (kS := 1024) (by decide)
      cert2a_inv_Mz cert2a_inv_Lz cert2a_inv_dz cert2a_inv_Sz (by decide)
  have hdvd_char : intPoly cD2a_inv_z ∣ (matScaled 5 cert2a_inv_Mz).charpoly := by
    have hchar : (matScaled 5 cert2a_inv_Mz).charpoly =
        Polynomial.C (1 / 5 : ℝ) * intPoly cD2a_inv_z := by
      rw [Matrix.charpoly_fin_three]
      have htr : (matScaled 5 cert2a_inv_Mz).trace = -11 / 5 := by
        simp [Matrix.trace, Fin.sum_univ_three, matScaled_def, cert2a_inv_Mz]; norm_num
      have hp2 : (matScaled 5 cert2a_inv_Mz).principalMinorSum 2 = 72 / 5 := by
        rw [Matrix.principalMinorSum_two_fin_three]
        simp [matScaled_def, cert2a_inv_Mz]; norm_num
      have hdet : (matScaled 5 cert2a_inv_Mz).det = -36 / 5 := by
        rw [Matrix.det_fin_three]
        simp [matScaled_def, cert2a_inv_Mz]; norm_num
      rw [htr, hp2, hdet]
      ext k
      rcases k with _ | _ | _ | _ | k <;>
        simp [coeff_intPoly, cD2a_inv_z, Polynomial.coeff_X, Polynomial.coeff_C] <;> norm_num
    refine ⟨Polynomial.C (1 / 5 : ℝ), ?_⟩
    rw [hchar, mul_comm]
  have hinv_sub_rhinf : MemRHInf (1 - X * Δ)⁻¹ := by
    have hdeg : (intPoly cN2a_inv_z).degree ≤ (intPoly cD2a_inv_z).degree := by
      have hdn : (intPoly cN2a_inv_z).natDegree = 3 := by
        refine le_antisymm (Nat.lt_succ_iff.mp (natDegree_intPoly_lt (by decide) _))
          (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [coeff_intPoly]; norm_num [cN2a_inv_z]
      have hdd : (intPoly cD2a_inv_z).natDegree = 3 := by
        refine le_antisymm (Nat.lt_succ_iff.mp (natDegree_intPoly_lt (by decide) _))
          (Polynomial.le_natDegree_of_ne_zero ?_)
        rw [coeff_intPoly]; norm_num [cD2a_inv_z]
      rw [Polynomial.degree_eq_natDegree (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)),
        Polynomial.degree_eq_natDegree (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)),
        hdn, hdd]
    exact memRHInf_siso_of_rat_div_isHurwitz hinv_hurw hinv_sub_rf hdeg hdvd_char
  have hnot_rhinf : ¬ MemRHInf (1 + X * Δ)⁻¹ := by
    let r2 : Fin 2 → ℕ := fun _ ↦ 1
    let μ2 : Fin 2 → ℂ := ![2, -1 / 5]
    have hsum : ∑ i : Fin 2, r2 i = Fintype.card (Fin 2) := by simp [r2]
    let B_blk : ∀ i : Fin 2, Matrix (Fin (r2 i)) (Fin 1) ℂ := ![!![1], !![1]]
    let C_blk : ∀ i : Fin 2, Matrix (Fin 1) (Fin (r2 i)) ℂ := ![!![6], !![-1]]
    let σ : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := Fintype.equivFin (Fin 2)
    let τ : Fin (Fintype.card (Fin 2)) ≃ Fin (Fintype.card (Fin 2)) :=
      σ.symm.trans (finCongr (Fintype.card_fin 2)).symm
    let Pval : Matrix (Fin (Fintype.card (Fin 2))) (Fin (Fintype.card (Fin 2))) ℂ :=
      Matrix.of fun i j ↦ if τ.symm i = j then 1 else 0
    let Pinv : Matrix (Fin (Fintype.card (Fin 2))) (Fin (Fintype.card (Fin 2))) ℂ :=
      Matrix.of fun i j ↦ if τ i = j then 1 else 0
    have hPPi : Pval * Pinv = 1 := by
      ext i j
      simp only [Pval, Pinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (τ.symm i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPiP : Pinv * Pval = 1 := by
      ext i j
      simp only [Pval, Pinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (τ i)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    let P : (Matrix (Fin (Fintype.card (Fin 2))) (Fin (Fintype.card (Fin 2))) ℂ)ˣ :=
      ⟨Pval, Pinv, hPPi, hPiP⟩
    have hJ : P.val * (err2aAK.reindex (Fintype.equivFin (Fin 2))
          (Fintype.equivFin (Fin 2))).map Complex.ofRealHom * P.inv =
        Matrix.jordanNormalMatrix r2 μ2 hsum := by
      let M := (err2aAK.reindex σ σ).map Complex.ofRealHom
      have hconj : ∀ a b, (Pval * M * Pinv) a b = M (τ.symm a) (τ.symm b) := fun a b ↦ by
        simp only [Pval, Pinv, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
          ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (τ.symm b)]
        · simp only [↓reduceIte, τ.apply_symm_apply]
          rw [Finset.sum_eq_single (τ.symm a)]
          · simp
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hk
          have : τ k ≠ b := fun h ↦ hk (τ.injective (by simp [h]))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      let e := finSigmaFinEquiv.trans (finCongr hsum)
      ext a b
      change (Pval * M * Pinv) a b = _
      rw [hconj a b]
      have hM : M (τ.symm a) (τ.symm b) =
          Complex.ofRealHom (err2aAK (finCongr (Fintype.card_fin 2) a)
            (finCongr (Fintype.card_fin 2) b)) := by
        simp only [M, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, τ,
          Equiv.symm_trans_apply, Equiv.symm_symm, σ.symm_apply_apply]
      rw [hM]
      obtain ⟨⟨i, ai⟩, rfl⟩ := e.surjective a
      obtain ⟨⟨j, bj⟩, rfl⟩ := e.surjective b
      have hai : ai = 0 := Fin.eq_zero ai
      have hbj : bj = 0 := Fin.eq_zero bj
      subst hai; subst hbj
      have he_eq (k : Fin 2) : finCongr (Fintype.card_fin 2) (e ⟨k, 0⟩) = k := by
        ext; simp only [e, Equiv.trans_apply, finCongr_apply_coe, finSigmaFinEquiv_apply]
        fin_cases k <;> simp [r2]
      rw [he_eq i, he_eq j]
      change Complex.ofRealHom (err2aAK i j) =
        Matrix.jordanNormalMatrix r2 μ2 hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, 0⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨j, 0⟩))
      by_cases hij : i = j
      · subst hij; rw [Matrix.jordanNormalMatrix_apply_same]
        fin_cases i <;> simp [err2aAK, matScaled_def, err2aAK_z, r2, μ2] <;> norm_num
      · rw [Matrix.jordanNormalMatrix_apply_ne r2 μ2 hsum hij]
        fin_cases i <;> fin_cases j <;> simp [err2aAK, matScaled_def, err2aAK_z] at hij ⊢
    have hmin : ∀ i, (Matrix.upperJordanBlock (r2 i) (μ2 i)).IsControllable (B_blk i) ∧
        (Matrix.upperJordanBlock (r2 i) (μ2 i)).IsObservable (C_blk i) := fun i ↦ by
      refine ⟨Matrix.isControllable_iff_pbh.mpr fun _ v hv _ hBv ↦ ?_,
        Matrix.isObservable_iff_pbh.mpr fun _ v hv _ hCv ↦ ?_⟩
      · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun x ↦ by rw [Fin.eq_zero x]; exact h0)
        have hB := congrFun hBv 0
        rw [Matrix.mulVec, dotProduct, Fintype.sum_unique, Fin.default_eq_zero,
          Matrix.transpose_apply] at hB
        have hB_nz : B_blk i 0 0 ≠ 0 := by fin_cases i <;> norm_num [B_blk]
        exact h0 ((mul_eq_zero.mp hB).resolve_left hB_nz)
      · have h0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun x ↦ by rw [Fin.eq_zero x]; exact h0)
        have hC := congrFun hCv 0
        rw [Matrix.mulVec, dotProduct, Fintype.sum_unique, Fin.default_eq_zero] at hC
        have hC_nz : C_blk i 0 0 ≠ 0 := by fin_cases i <;> norm_num [C_blk]
        exact h0 ((mul_eq_zero.mp hC).resolve_left hC_nz)
    have hblk0 : ratFuncRealToComplexMat (transferMatrix !![(2 : ℝ)] !![1] !![6]) =
        complexTransferMatrix (Matrix.upperJordanBlock (r2 0) (μ2 0)) (B_blk 0) (C_blk 0) := by
      rw [ratFuncRealToComplex_transferMatrix_matrix]
      congr 1 <;> ext a b <;> rw [Fin.eq_zero a, Fin.eq_zero b] <;>
        simp [r2, μ2, B_blk, C_blk]
    have hblk1 : ratFuncRealToComplexMat (transferMatrix err2aAKr err2aBKr err2aCKr) =
        complexTransferMatrix (Matrix.upperJordanBlock (r2 1) (μ2 1)) (B_blk 1) (C_blk 1) := by
      rw [ratFuncRealToComplex_transferMatrix_matrix]
      (congr 1 <;> ext a b <;> rw [Fin.eq_zero a, Fin.eq_zero b] <;>
        simp [err2aAKr, err2aBKr, err2aCKr, matScaled_def, err2aAKr_z, err2aBKr_z, err2aCKr_z,
          r2, μ2, B_blk, C_blk]); norm_num
    have hmap_add (M N : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) :
        ratFuncRealToComplexMat (M + N) =
          ratFuncRealToComplexMat M + ratFuncRealToComplexMat N := by
      ext a b; simp [ratFuncRealToComplexMat_apply]
    have hK_sum : ratFuncRealToComplexMat K =
        ∑ i : Fin 2, complexTransferMatrix (Matrix.upperJordanBlock (r2 i) (μ2 i))
          (B_blk i) (C_blk i) := by
      dsimp only [K]
      rw [hK_split, add_comm, hmap_add, hblk0, hblk1, Fin.sum_univ_two]
    let S_drop : Finset (Fin 2) := {0}
    have hKr_sum : ratFuncRealToComplexMat K_r =
        ∑ i ∈ S_dropᶜ, complexTransferMatrix (Matrix.upperJordanBlock (r2 i) (μ2 i))
          (B_blk i) (C_blk i) := by
      have hcompl : (S_dropᶜ : Finset (Fin 2)) = {1} := by decide
      rw [hcompl, Finset.sum_singleton, hblk1]
    exact not_memRHInf_inv_one_add_of_truncated_nonneg_pole hstab hKo (fun _ ↦ zero_lt_one)
      hJ hmin hK_sum S_drop hKr_sum (Finset.mem_singleton_self 0) (by norm_num [μ2])
  have hnot_stab_r : ¬ IsInternallyStabilizing err2aA err2aB err2aC err2aAKr err2aBKr err2aCKr := by
    intro hr
    have hre : ((closedLoopA err2aA err2aB err2aC err2aAKr err2aBKr err2aCKr).reindex
        finSumFinEquiv finSumFinEquiv).IsHurwitzStable :=
      (Matrix.isHurwitzStable_reindex_iff _ _).mpr hr
    have hdet := hre.det_pos_of_even (by simp)
    rw [Matrix.det_fin_two] at hdet
    have hs0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl
    have hs1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl
    have h00 : (closedLoopA err2aA err2aB err2aC err2aAKr err2aBKr err2aCKr).reindex
        finSumFinEquiv finSumFinEquiv 0 0 = -4 := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, hs0, closedLoopA_def,
        Matrix.fromBlocks_apply₁₁]
      simp [err2aA, matScaled_def, err2aA_z]
    have h01 : (closedLoopA err2aA err2aB err2aC err2aAKr err2aBKr err2aCKr).reindex
        finSumFinEquiv finSumFinEquiv 0 1 = -1 := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, hs0, hs1, closedLoopA_def,
        Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Fintype.sum_unique]
      simp [err2aB, err2aCKr, matScaled_def, err2aB_z, err2aCKr_z]
    have h10 : (closedLoopA err2aA err2aB err2aC err2aAKr err2aBKr err2aCKr).reindex
        finSumFinEquiv finSumFinEquiv 1 0 = -2 := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, hs1, hs0, closedLoopA_def,
        Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Fintype.sum_unique]
      simp [err2aBKr, err2aC, matScaled_def, err2aBKr_z, err2aC_z]
    have h11 : (closedLoopA err2aA err2aB err2aC err2aAKr err2aBKr err2aCKr).reindex
        finSumFinEquiv finSumFinEquiv 1 1 = -1 / 5 := by
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, hs1, closedLoopA_def,
        Matrix.fromBlocks_apply₂₂]
      simp [err2aAKr, matScaled_def, err2aAKr_z]
      norm_num
    rw [h00, h01, h10, h11] at hdet
    norm_num at hdet
  exact ⟨hGc, hGo, hKc, hKo, hKrc, hKro, hstab, hΔ0, hmod_lt, hinv_sub_rhinf, hnot_rhinf,
    hnot_stab_r⟩

end Erratum2aCounterexample

end Papers.arxiv_2211_16291
