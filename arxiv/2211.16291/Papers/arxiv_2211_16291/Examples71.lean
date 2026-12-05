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

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Numerical Examples: Balanced vs. Modal Truncation (`arxiv.tex` Section 7.1 and Appendix D)

This module formalizes Section 7.1 (`arxiv.tex` lines 1324–1449) and Appendix D
(`arxiv.tex` lines 2251–2256):

1. **`example71_minimality_and_stability`**: minimality of `(G₁, K₁)`, stable/unstable separation
   `K₁ = K₁_< + K₁_≥` (`AK1_ge = !![0.2]` from Appendix D), internal stability of `(G₁, K₁)`,
   exact rational evaluation `lqgCost G₁ K₁` (`≈ 8.05545`), and `9/5 < hInfNorm X₁ ≤ 3`.
2. **`example71_balanced_truncation`**: exact rational Gramians `(W_c, W_o)` for `K₁_<`, balanced
   realization via `prop_balanced_realization`, `H_∞` Hankel truncation bound `≤ 4 * 10⁻⁶`, and
   `corollary_balanced_truncation_LQG_bound`.
3. **`example71_modal_truncation`**: explicit orthogonal diagonalization of `AK1_lt`, `H_∞` norm
   ordering showing mode 0 (`< 0.0585`) is truncated before mode 1 (`> 0.75`), internal stability,
   repaired `corollary_modal_truncation_stable_unstable` LQG bound, and strict norm comparison
   `hInfNorm (K₁ - K_{r,bt}) < hInfNorm (K₁ - K_{r,mt})`.
4. **`example71_scaling_family`** and **`example71_appendixD_unstable_mode`**: exact scaling
   formulas for `Δ_ε = transferMatrix !![-1] !![√ε] !![√ε]`, instability check for the printed
   matrix `AK_printed` at `arxiv.tex:1425`, and standalone Appendix D instability/minimality of
   `K₁_≥`.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Integer System Data and Certificates (`arxiv.tex` Section 7.1) -/

section Example71Data

/-- Integer plant state matrix `A₁` (`100` scaled) for Section 7.1. -/
def A1_z : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-600, -1384, -1195; 100, 0, 0; 0, 100, 0]
/-- Integer plant input matrix `B₁` for Section 7.1. -/
def B1_z : Matrix (Fin 3) (Fin 1) ℤ := !![1; 0; 0]
/-- Integer plant output matrix `C₁` (`100` scaled) for Section 7.1. -/
def C1_z : Matrix (Fin 1) (Fin 3) ℤ := !![-174, -763, -837]

/-- Integer controller state matrix `A_{K,1}` (`10000` scaled) for Section 7.1. -/
def AK1_z : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-21541, -104, 0; -104, -21731, 0; 0, 0, 2000]
/-- Integer controller input matrix `B_{K,1}` (`2000` scaled) for Section 7.1. -/
def BK1_z : Matrix (Fin 3) (Fin 1) ℤ := !![0; 2563; 1000]
/-- Integer controller output matrix `C_{K,1}` (`10000` scaled) for Section 7.1. -/
def CK1_z : Matrix (Fin 1) (Fin 3) ℤ := !![-8097, -12368, 5000]

/-- Integer stable controller block `A_{K,1,<}` (`10000` scaled) for Section 7.1. -/
def AK1lt_z : Matrix (Fin 2) (Fin 2) ℤ := !![-21541, -104; -104, -21731]
/-- Integer stable controller block `B_{K,1,<}` (`2000` scaled) for Section 7.1. -/
def BK1lt_z : Matrix (Fin 2) (Fin 1) ℤ := !![0; 2563]
/-- Integer stable controller block `C_{K,1,<}` (`10000` scaled) for Section 7.1. -/
def CK1lt_z : Matrix (Fin 1) (Fin 2) ℤ := !![-8097, -12368]

private def cert_Acl1_Mz : Matrix (Fin 6) (Fin 6) ℤ := !![
  -1200000, -2768000, -2390000, -161940, -247360, 100000;
  200000, 0, 0, 0, 0, 0;
  0, 200000, 0, 0, 0, 0;
  0, 0, 0, -430820, -2080, 0;
  -445962, -1955569, -2145231, -2080, -434620, 0;
  -174000, -763000, -837000, 0, 0, 40000]
private def cert_Acl1_Lz : Matrix (Fin 6) (Fin 6) ℤ := !![
  16, 0, 0, 0, 0, 0;
  55, 16, 0, 0, 0, 0;
  46, 13, 16, 0, 0, 0;
  -6, 0, 0, 16, 0, 0;
  -9, 0, 0, 1, 16, 0;
  -20, -3, -3, -1, -19, 16]
private def cert_Acl1_dz : Fin 6 → ℤ := ![41, 43, 24, 4, 3, 16]
private def cert_Acl1_Sz : Matrix (Fin 6) (Fin 6) ℤ := !![
  1, -1, 0, 0, 0, 0;
  0, 1, -1, 0, 0, 0;
  0, 0, 1, 0, 0, 0;
  0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 1]

private def cert_AK1lt_Mz : Matrix (Fin 2) (Fin 2) ℤ := !![-21541, -104; -104, -21731]
private def cert_AK1lt_Lz : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]
private def cert_AK1lt_dz : Fin 2 → ℤ := ![1, 1]
private def cert_AK1lt_Sz : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]

/-- Integer Lyapunov denominator `kP₁` for `(X₁, K₁ X₁)` in Section 7.1. -/
def kP1_1 : ℤ := 390405204972257475018592916174010547863806043663443525829263834
/-- Integer Lyapunov controllability Gramian `P₁` for `(X₁, K₁ X₁)` in Section 7.1. -/
def P1_1z : Matrix (Fin 6) (Fin 6) ℤ := !![
    37654467854316071877796042482972381518751400864063850817235000, 0,
    -4173797566797801663108749603196180639375143768185249494750000,
    -98395860916587598644230669538107991897644323950645779496000,
    20595767625697031064807605001396914206806960658225565833299000,
    12480995974823781851324102690474707980023483311676304922963750;
    0, 4173797566797801663108749603196180639375143768185249494750000, 0,
    -766566832658674576628455856751912177609627224353632540000,
    -9302365317534379590261087767026797872678406341025540350152500,
    17210208712549157467178885228593605795963450819752109497537500;
    -4173797566797801663108749603196180639375143768185249494750000, 0,
    5885762829333900694051470713962967939922758949583546037000000,
    139897815108320652394140732996331020348164184479123759400000,
    -29050043303605018451812212385014284914383663174118665640725000,
    18952524225495647452609537772803689381784601529669318034375000;
    -98395860916587598644230669538107991897644323950645779496000,
    -766566832658674576628455856751912177609627224353632540000,
    139897815108320652394140732996331020348164184479123759400000,
    3325422036545535334587025113135272692495726130761365307520,
    -688778039319494006176337576558143356433177274833947789320080,
    447695629160757316120085038659089373406431417187021272425600;
    20595767625697031064807605001396914206806960658225565833299000,
    -9302365317534379590261087767026797872678406341025540350152500,
    -29050043303605018451812212385014284914383663174118665640725000,
    -688778039319494006176337576558143356433177274833947789320080,
    164113417754157589800644164950806860740254368791723342113518945,
    -131902455164166706477828740388625900655965716795415410118677400;
    12480995974823781851324102690474707980023483311676304922963750,
    17210208712549157467178885228593605795963450819752109497537500,
    18952524225495647452609537772803689381784601529669318034375000,
    447695629160757316120085038659089373406431417187021272425600,
    -131902455164166706477828740388625900655965716795415410118677400,
    779158633100855052685551660334905210584947763800893894949717000]

/-- Integer Lyapunov denominator `kP₂` for `(X₁ K₁, K₁ Y₁)` in Section 7.1. -/
def kP1_2 : ℤ := 78081040994451495003718583234802109572761208732688705165852766800
/-- Integer Lyapunov controllability Gramian `P₂` for `(X₁ K₁, K₁ Y₁)` in Section 7.1. -/
def P1_2z : Matrix (Fin 6) (Fin 6) ℤ := !![
    642885000579456972027161323434062528935301833643228155557832240, 0,
    -296012087655723846376927031255238042127189692346368738942000000,
    -9248123645040072537400575312403074119958112702369950527163280,
    -81096742348878246823279087108720793802445650381235866869913755,
    424353798676720611108250192675523846604198628147282067807080000;
    0, 296012087655723846376927031255238042127189692346368738942000000, 0,
    2317396577876036289082628631250495740309236660320442555600000,
    -1369233424369504068049371696824977595592138403112136138094350000,
    3524661578649329314098632157816046420555150240770573356283250000;
    -296012087655723846376927031255238042127189692346368738942000000, 0,
    1582830278314192455428522643654851705344882841392420323634000000,
    40371862281363034647393004359697943207399022413959576540000000,
    -8139195381000776600467946351920658050264326684768257814347500000,
    14209763099175431827609042943437254348312647090576824476227500000;
    -9248123645040072537400575312403074119958112702369950527163280,
    2317396577876036289082628631250495740309236660320442555600000,
    40371862281363034647393004359697943207399022413959576540000000,
    1366422708384796503281768446103868910243351615600420561735160,
    -283020303474200975742236289399263848034154203381237108849395015,
    178659745791460839927558507751802909690368789473059604634840000;
    -81096742348878246823279087108720793802445650381235866869913755,
    -1369233424369504068049371696824977595592138403112136138094350000,
    -8139195381000776600467946351920658050264326684768257814347500000,
    -283020303474200975742236289399263848034154203381237108849395015,
    75922962304979445340909526183392225589854452683252210873247080252,
    -49891370506924052176643608745150377395560648088441080060367576000;
    424353798676720611108250192675523846604198628147282067807080000,
    3524661578649329314098632157816046420555150240770573356283250000,
    14209763099175431827609042943437254348312647090576824476227500000,
    178659745791460839927558507751802909690368789473059604634840000,
    -49891370506924052176643608745150377395560648088441080060367576000,
    317617500865693417940147405818152842960284139787528975202466250000]

private def cDG1_z : Fin 4 → ℤ := ![11950000, 13840000, 6000000, 1000000]
private def cNG1_z : Fin 3 → ℤ := ![-8370000, -7630000, -1740000]
private def QG1_z : Matrix (Fin 3) (Fin 1) (Fin 3 → ℤ) :=
  Matrix.of fun i _ ↦ match i with
    | 0 => ![0, 0, 10000]
    | 1 => ![0, 10000, 0]
    | 2 => ![10000, 0, 0]

private def cDK1_z : Fin 4 → ℤ :=
  ![-936193310000, 3815526550000, 4127200000000, 1000000000000]
private def cNK1_z : Fin 3 → ℤ :=
  ![3701830977000000, -4009154830000000, -2669918400000000]
private def QK1_z : Matrix (Fin 3) (Fin 1) (Fin 3 → ℤ) :=
  Matrix.of fun i _ ↦ match i with
    | 0 => ![533104000, -2665520000, 0]
    | 1 => ![-110419166000, 500835830000, 256300000000]
    | 2 => ![468096655000, 432720000000, 100000000000]

private def cNX1_z : Fin 6 → ℤ := ![
  1567187600940, -4958560453640, -12405631043420, -9299910439400, -2962265600000, -348000000000]
private def cDX1_z : Fin 7 → ℤ := ![
  860930516849, 5996559815161, 14652365272308, 15470742118380, 8019179508400, 2025440000000,
  200000000000]

private def kWc1 : ℤ := 155811372732000
private def Wc1_z : Matrix (Fin 2) (Fin 2) ℤ :=
  !![683172776, -141502161229; -141502161229, 58875100680121]
private def kWo1 : ℤ := 10127739227580000
private def Wo1_z : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1529963941025503, 2331629169283297; 2331629169283297, 3553367060684168]

/-- Plant state matrix `A₁` from `arxiv.tex` Section 7.1. -/
def ex71A : Matrix (Fin 3) (Fin 3) ℝ := matScaled 100 A1_z
/-- Plant input matrix `B₁` from `arxiv.tex` Section 7.1. -/
def ex71B : Matrix (Fin 3) (Fin 1) ℝ := matScaled 1 B1_z
/-- Plant output matrix `C₁` from `arxiv.tex` Section 7.1. -/
def ex71C : Matrix (Fin 1) (Fin 3) ℝ := matScaled 100 C1_z

/-- Controller state matrix `A_{K,1}` from `arxiv.tex` Section 7.1. -/
def ex71AK : Matrix (Fin 3) (Fin 3) ℝ := matScaled 10000 AK1_z
/-- Controller input matrix `B_{K,1}` from `arxiv.tex` Section 7.1. -/
def ex71BK : Matrix (Fin 3) (Fin 1) ℝ := matScaled 2000 BK1_z
/-- Controller output matrix `C_{K,1}` from `arxiv.tex` Section 7.1. -/
def ex71CK : Matrix (Fin 1) (Fin 3) ℝ := matScaled 10000 CK1_z

/-- Hurwitz-stable controller block `A_{K,1,<}` from `arxiv.tex` Section 7.1. -/
def ex71AK_lt : Matrix (Fin 2) (Fin 2) ℝ := matScaled 10000 AK1lt_z
/-- Hurwitz-stable controller block `B_{K,1,<}` from `arxiv.tex` Section 7.1. -/
def ex71BK_lt : Matrix (Fin 2) (Fin 1) ℝ := matScaled 2000 BK1lt_z
/-- Hurwitz-stable controller block `C_{K,1,<}` from `arxiv.tex` Section 7.1. -/
def ex71CK_lt : Matrix (Fin 1) (Fin 2) ℝ := matScaled 10000 CK1lt_z

/-- Unstable first-order mode `A_{K,1,≥}` from `arxiv.tex` Section 7.1 and Appendix D. -/
def ex71AK_ge : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 5 : ℝ)]
/-- Unstable first-order mode `B_{K,1,≥}` from `arxiv.tex` Section 7.1 and Appendix D. -/
def ex71BK_ge : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
/-- Unstable first-order mode `C_{K,1,≥}` from `arxiv.tex` Section 7.1 and Appendix D. -/
def ex71CK_ge : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]

private lemma ex71_K_split :
    transferMatrix ex71AK ex71BK ex71CK =
      transferMatrix ex71AK_lt ex71BK_lt ex71CK_lt +
        transferMatrix ex71AK_ge ex71BK_ge ex71CK_ge := by
  have hA : ex71AK.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks ex71AK_lt 0 0 ex71AK_ge := by
    (ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, ex71AK, ex71AK_lt, ex71AK_ge, matScaled_def, AK1_z, AK1lt_z]);
      norm_num
  have hB :
      ex71BK.reindex finSumFinEquiv.symm (Equiv.refl (Fin 1)) =
        Matrix.fromRows ex71BK_lt ex71BK_ge := by
    (ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, ex71BK, ex71BK_lt, ex71BK_ge, matScaled_def, BK1_z, BK1lt_z]);
      norm_num
  have hC :
      ex71CK.reindex (Equiv.refl (Fin 1)) finSumFinEquiv.symm =
        Matrix.fromCols ex71CK_lt ex71CK_ge := by
    (ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, ex71CK, ex71CK_lt, ex71CK_ge, matScaled_def, CK1_z, CK1lt_z]);
      norm_num
  rw [← transferMatrix_reindex_eq (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)
      ex71AK ex71BK ex71CK, hA, hB, hC]
  exact transferMatrix_fromBlocks_diag ex71AK_lt ex71AK_ge ex71BK_lt ex71BK_ge ex71CK_lt ex71CK_ge

private lemma siso_inv_apply_zero (M : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  by_cases h0 : M 0 0 = 0
  · have hM : M = 0 := Matrix.ext fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]; exact h0
    simp [hM]
  · have hmul : M * Matrix.of (fun _ _ : Fin 1 ↦ (M 0 0)⁻¹) = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_unique]
      simp [mul_inv_cancel₀ h0]
    rw [Matrix.inv_eq_right_inv hmul]; rfl

private lemma ex71_X1_eq_div :
    let G := transferMatrix ex71A ex71B ex71C
    let K := transferMatrix ex71AK ex71BK ex71CK
    ((1 - G * K)⁻¹ * G) 0 0 =
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly cNX1_z) /
        algebraMap ℝ[X] (RatFunc ℝ) (intPoly cDX1_z) := by
  intro G K
  have hG_rat := transferMatrix_siso_eq_div_of_intPoly (kM := 100) (kB := 1) (kC := 100)
    (by decide) (by decide) (by decide) A1_z B1_z C1_z cDG1_z cNG1_z QG1_z
    (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)) (by decide)
  have hK_rat := transferMatrix_siso_eq_div_of_intPoly (kM := 10000) (kB := 2000) (kC := 10000)
    (by decide) (by decide) (by decide) AK1_z BK1_z CK1_z cDK1_z cNK1_z QK1_z
    (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)) (by decide)
  set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  have hC_int (z : ℤ) : φ (Polynomial.C (z : ℝ)) = (z : RatFunc ℝ) := by
    dsimp only [φ]
    rw [map_intCast (Polynomial.C : ℝ →+* ℝ[X]), map_intCast]
  have hDG1_ne : φ (intPoly cDG1_z) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide))
  have hDK1_ne : φ (intPoly cDK1_z) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide))
  have hDX1_ne : φ (intPoly cDX1_z) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (6 : Fin 7) (by decide))
  have hG0 : G 0 0 = φ (intPoly cNG1_z) / φ (intPoly cDG1_z) := by
    change transferMatrix (matScaled 100 A1_z) (matScaled 1 B1_z) (matScaled 100 C1_z) 0 0 = _
    rw [hG_rat, map_mul, map_mul, hC_int 100, hC_int (1 * 100)]
    norm_num
    rw [mul_div_mul_left _ _ (by norm_num)]
  have hK0 : K 0 0 = φ (intPoly cNK1_z) / ((2000 : RatFunc ℝ) * φ (intPoly cDK1_z)) := by
    change transferMatrix (matScaled 10000 AK1_z) (matScaled 2000 BK1_z)
      (matScaled 10000 CK1_z) 0 0 = _
    rw [hK_rat, map_mul, map_mul, hC_int 10000, hC_int (2000 * 10000)]
    push_cast
    field_simp
    ring
  have hpoly_den : Polynomial.C ((2000 : ℤ) : ℝ) * intPoly cDG1_z * intPoly cDK1_z -
      intPoly cNG1_z * intPoly cNK1_z = Polynomial.C ((10 ^ 10 : ℤ) : ℝ) * intPoly cDX1_z := by
    have hchk : checkPolyEqMulSubMulZ (fun i ↦ 2000 * cDG1_z i) cDK1_z cNG1_z cNK1_z
        (fun i ↦ 10 ^ 10 * cDX1_z i) = true := by decide
    have hid := intPoly_mul_sub_mul_eq _ cDK1_z cNG1_z cNK1_z _ hchk
    rwa [← C_mul_intPoly, ← C_mul_intPoly] at hid
  have hpoly_num : Polynomial.C ((2000 : ℤ) : ℝ) * intPoly cNG1_z * intPoly cDK1_z =
      Polynomial.C ((10 ^ 10 : ℤ) : ℝ) * intPoly cNX1_z := by
    have hchk : checkPolyEqMulZ (fun i ↦ 2000 * cNG1_z i) cDK1_z
        (fun i ↦ 10 ^ 10 * cNX1_z i) = true := by decide
    have hid := intPoly_mul_eq _ cDK1_z _ hchk
    rwa [← C_mul_intPoly, ← C_mul_intPoly] at hid
  have h1GK_ne : (1 : RatFunc ℝ) - G 0 0 * K 0 0 ≠ 0 := by
    have h1 := (isUnit_one_sub_feedback (isStrictlyProper_transferMatrix ex71A ex71B ex71C)
      (isStrictlyProper_transferMatrix ex71AK ex71BK ex71CK).isProper).1
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h1
    rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq,
      siso_mul_default G K] at hdet
    exact isUnit_iff_ne_zero.mp hdet
  have hX0 : ((1 - G * K)⁻¹ * G) 0 0 = G 0 0 / (1 - G 0 0 * K 0 0) := by
    change ((1 - G * K)⁻¹ * G) default default = _
    rw [siso_mul_default (1 - G * K)⁻¹ G]
    change (1 - G * K)⁻¹ 0 0 * G 0 0 = _
    rw [siso_inv_apply_zero (1 - G * K), Matrix.sub_apply, Matrix.one_apply_eq]
    change (1 - (G * K) default default)⁻¹ * G 0 0 = _
    rw [siso_mul_default G K]
    change (1 - G 0 0 * K 0 0)⁻¹ * G 0 0 = _
    ring
  have hden_rf : φ (intPoly cDX1_z) * (10 : RatFunc ℝ) ^ 10 =
      (2000 : RatFunc ℝ) * φ (intPoly cDG1_z) * φ (intPoly cDK1_z) -
        φ (intPoly cNG1_z) * φ (intPoly cNK1_z) := by
    have hm := congrArg φ hpoly_den
    simp only [map_sub, map_mul, hC_int] at hm
    push_cast at hm
    linear_combination -hm
  have hnum_rf : φ (intPoly cNX1_z) * (10 : RatFunc ℝ) ^ 10 =
      (2000 : RatFunc ℝ) * φ (intPoly cNG1_z) * φ (intPoly cDK1_z) := by
    have hm := congrArg φ hpoly_num
    simp only [map_mul, hC_int] at hm
    push_cast at hm
    linear_combination -hm
  rw [hX0, div_eq_div_iff h1GK_ne hDX1_ne, hG0, hK0]
  field_simp [hDG1_ne, hDK1_ne]
  apply mul_right_cancel₀ (pow_ne_zero 10 (by norm_num : (10 : RatFunc ℝ) ≠ 0))
  linear_combination φ (intPoly cNG1_z) * 2000 * φ (intPoly cDK1_z) * hden_rf -
    (2000 * φ (intPoly cDG1_z) * φ (intPoly cDK1_z) -
      φ (intPoly cNG1_z) * φ (intPoly cNK1_z)) * hnum_rf

/-- Minimality, stable/unstable separation, closed-loop stability, exact rational `lqgCost`, and
`9/5 < ‖X₁‖_{H_∞} ≤ 3` for Section 7.1 (`arxiv.tex` lines 1332–1391). -/
theorem example71_minimality_and_stability :
    let G := transferMatrix ex71A ex71B ex71C
    let K := transferMatrix ex71AK ex71BK ex71CK
    let X := (1 - G * K)⁻¹ * G
    ex71A.IsControllable ex71B ∧ ex71A.IsObservable ex71C ∧
    ex71AK.IsControllable ex71BK ∧ ex71AK.IsObservable ex71CK ∧
    ex71AK_lt.IsControllable ex71BK_lt ∧ ex71AK_lt.IsObservable ex71CK_lt ∧
    ex71AK_ge.IsControllable ex71BK_ge ∧ ex71AK_ge.IsObservable ex71CK_ge ∧
    ex71AK_lt.IsHurwitzStable ∧ ¬ ex71AK_ge.IsHurwitzStable ∧
    K = transferMatrix ex71AK_lt ex71BK_lt ex71CK_lt +
      transferMatrix ex71AK_ge ex71BK_ge ex71CK_ge ∧
    IsInternallyStabilizing ex71A ex71B ex71C ex71AK ex71BK ex71CK ∧
    lqgCost G K =
      (intTraceProdZ (padLeftZ (q := 3) C1_z) P1_1z : ℝ) / ((100 : ℝ) ^ 2 * (kP1_1 : ℝ)) +
      (intTraceProdZ (padLeftZ (q := 3) C1_z) P1_2z : ℝ) / ((100 : ℝ) ^ 2 * (kP1_2 : ℝ)) +
      (intTraceProdZ (padRightZ (n := 3) CK1_z) P1_1z : ℝ) / ((10000 : ℝ) ^ 2 * (kP1_1 : ℝ)) +
      (intTraceProdZ (padRightZ (n := 3) CK1_z) P1_2z : ℝ) / ((10000 : ℝ) ^ 2 * (kP1_2 : ℝ)) ∧
    ((805 / 100 : ℝ) < lqgCost G K ∧ lqgCost G K < 806 / 100) ∧
    MemRHInf X ∧ (9 / 5 : ℝ) < hInfNorm X ∧ hInfNorm X ≤ 3 := by
  intro G K X
  have hG_c : ex71A.IsControllable ex71B :=
    isControllable_of_int_det3 (kA := 100) (kB := 1) (by decide) (by decide) A1_z B1_z (by decide)
  have hG_o : ex71A.IsObservable ex71C :=
    isObservable_of_int_det3 (kA := 100) (kC := 100) (by decide) (by decide) A1_z C1_z (by decide)
  have hK_c : ex71AK.IsControllable ex71BK :=
    isControllable_of_int_det3 (kA := 10000) (kB := 2000) (by decide) (by decide)
      AK1_z BK1_z (by decide)
  have hK_o : ex71AK.IsObservable ex71CK :=
    isObservable_of_int_det3 (kA := 10000) (kC := 10000) (by decide) (by decide)
      AK1_z CK1_z (by decide)
  have hKlt_c : ex71AK_lt.IsControllable ex71BK_lt :=
    isControllable_of_int_det2 (kA := 10000) (kB := 2000) (by decide) (by decide)
      AK1lt_z BK1lt_z (by decide)
  have hKlt_o : ex71AK_lt.IsObservable ex71CK_lt :=
    isObservable_of_int_det2 (kA := 10000) (kC := 10000) (by decide) (by decide)
      AK1lt_z CK1lt_z (by decide)
  have hKge_c : ex71AK_ge.IsControllable ex71BK_ge := by
    have heq : ex71AK_ge = matScaled 5 !![1] ∧ ex71BK_ge = matScaled 2 !![1] := by
      constructor <;> ext i j <;> simp [ex71AK_ge, ex71BK_ge, matScaled_def]
    rw [heq.1, heq.2]
    exact isControllable_of_int_det1 (by decide) (by decide) !![1] !![1] (by decide)
  have hKge_o : ex71AK_ge.IsObservable ex71CK_ge := by
    have heq : ex71AK_ge = matScaled 5 !![1] ∧ ex71CK_ge = matScaled 2 !![1] := by
      constructor <;> ext i j <;> simp [ex71AK_ge, ex71CK_ge, matScaled_def]
    rw [heq.1, heq.2]
    exact isObservable_of_int_det1 (by decide) (by decide) !![1] !![1] (by decide)
  have hKlt_hurw : ex71AK_lt.IsHurwitzStable :=
    isHurwitzStable_of_int_lyapunov (kL := 1) (kS := 1) (by decide) cert_AK1lt_Mz cert_AK1lt_Lz
      cert_AK1lt_dz cert_AK1lt_Sz (by decide)
  have hKge_nhurw : ¬ ex71AK_ge.IsHurwitzStable := by
    intro h
    have hdiag : ex71AK_ge = Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 5 : ℝ)) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [ex71AK_ge]
    rw [hdiag, Matrix.isHurwitzStable_diagonal_iff] at h
    linarith [h 0]
  have hcl := lqgCost_eq_sum_traces_of_int_lyapunov (kM := 200000) (kA := 100) (kB := 1)
    (kC := 100) (kAK := 10000) (kBK := 2000) (kCK := 10000) (kL := 16) (kS := 1)
    (kP₁ := kP1_1) (kP₂ := kP1_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) A1_z B1_z C1_z AK1_z BK1_z CK1_z cert_Acl1_Mz cert_Acl1_Lz
    cert_Acl1_dz cert_Acl1_Sz P1_1z P1_2z (by decide) (by decide) (by decide) (by decide)
  have hDX_im : ∀ ω : ℝ, ((intPoly cDX1_z).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    eval_imag_intPoly_ne_zero (by decide) cDX1_z (by decide)
  have hX_mem : MemRHInf X :=
    (closedLoop_blocks_memRH_of_memRHInf (isStrictlyProper_transferMatrix _ _ _)
      (isStrictlyProper_transferMatrix _ _ _)
      (lemma_stability_frequency_forward hcl.1).2).1.memRHInf
  have hX_le : hInfNorm X ≤ 3 :=
    lInfNorm_siso_le_of_intPoly (K_num := 9) (K_den := 1) (by decide) (by decide)
      cDX1_z cNX1_z ex71_X1_eq_div hDX_im (by decide) (by norm_num) (by norm_num) (by decide)
  have hX_lb : (9 / 5 : ℝ) < hInfNorm X := by
    have h0 := le_lInfNorm_siso_eval_imag hX_mem.memRLInf 0
    have h0mul : Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
    have hev0 : ((intPoly cDX1_z).map Complex.ofRealHom).eval 0 ≠ 0 := by
      simpa [h0mul] using hDX_im 0
    have hval : evalEntry (X default default) (Complex.I * (0 : ℝ)) =
        ((intPoly cNX1_z).coeff 0 / (intPoly cDX1_z).coeff 0 : ℝ) := by
      rw [h0mul]
      change evalEntry (((1 - transferMatrix ex71A ex71B ex71C *
          transferMatrix ex71AK ex71BK ex71CK)⁻¹ * transferMatrix ex71A ex71B ex71C) 0 0) 0 = _
      rw [ex71_X1_eq_div, evalEntry_algebraMap_div hev0]
      simp [Polynomial.eval_map]
    rw [hval, Complex.norm_real, Real.norm_eq_abs] at h0
    have hx0 : ((intPoly cNX1_z).coeff 0 / (intPoly cDX1_z).coeff 0 : ℝ) =
        (1567187600940 : ℝ) / 860930516849 := by
      rw [coeff_intPoly, coeff_intPoly]
      norm_num [cNX1_z, cDX1_z]
    rw [hx0] at h0
    change (9 / 5 : ℝ) < lInfNorm X
    linarith [le_abs_self ((1567187600940 : ℝ) / 860930516849), h0]
  have hJ_int : (805 / 100 : ℝ) < lqgCost G K ∧ lqgCost G K < 806 / 100 := by
    have ht1 : intTraceProdZ (padLeftZ (q := 3) C1_z) P1_1z =
        6477538143939407786689791267147340884295218423269904192213971610000 := by decide
    have ht2 : intTraceProdZ (padLeftZ (q := 3) C1_z) P1_2z =
        1214453655740275610436322451073855441276309016802541130922671880898240 := by decide
    have ht3 : intTraceProdZ (padRightZ (n := 3) CK1_z) P1_1z =
        60722682787013780521816122553692772063815450840127056546133594044912000 := by decide
    have ht4 : intTraceProdZ (padRightZ (n := 3) CK1_z) P1_2z =
        25653680298695930814907429955227219106162793227613697793013985916792000408 := by decide
    change (805 / 100 : ℝ) <
        lqgCost (transferMatrix (matScaled 100 A1_z) (matScaled 1 B1_z) (matScaled 100 C1_z))
          (transferMatrix (matScaled 10000 AK1_z) (matScaled 2000 BK1_z)
            (matScaled 10000 CK1_z)) ∧
      lqgCost (transferMatrix (matScaled 100 A1_z) (matScaled 1 B1_z) (matScaled 100 C1_z))
          (transferMatrix (matScaled 10000 AK1_z) (matScaled 2000 BK1_z)
            (matScaled 10000 CK1_z)) < 806 / 100
    rw [hcl.2.2.2.2.2, ht1, ht2, ht3, ht4]
    norm_num [kP1_1, kP1_2]
  exact ⟨hG_c, hG_o, hK_c, hK_o, hKlt_c, hKlt_o, hKge_c, hKge_o, hKlt_hurw, hKge_nhurw,
    ex71_K_split, hcl.1, hcl.2.2.2.2.2, hJ_int, hX_mem, hX_lb, hX_le⟩

end Example71Data

/-! ### 2. Balanced Truncation on `K₁_<` (`arxiv.tex` Section 7.1, Table 1) -/

section Example71Balanced

private lemma gramian_eq_matScaled_of_checkLyapEqZ {N m : ℕ} {kM kB kP : ℤ}
    (hkM : kM ≠ 0) (hkB : kB ≠ 0) (hkP : kP ≠ 0)
    (M_z : Matrix (Fin N) (Fin N) ℤ) (B_z : Matrix (Fin N) (Fin m) ℤ)
    (P_z : Matrix (Fin N) (Fin N) ℤ)
    (hM : (matScaled kM M_z).IsHurwitzStable)
    (hlyap : checkLyapEqZ kM kB kP M_z B_z P_z = true) :
    Matrix.infiniteControllabilityGramian (matScaled kM M_z) (matScaled kB B_z) =
      matScaled kP P_z := by
  rw [checkLyapEqZ_def] at hlyap
  have hlyap_r : matScaled kM M_z * matScaled kP P_z + matScaled kP P_z * (matScaled kM M_z)ᵀ =
      -(matScaled kB B_z * (matScaled kB B_z)ᵀ) := by
    have hMP : matScaled kM M_z * matScaled kP P_z =
        ((kM : ℝ)⁻¹ * (kP : ℝ)⁻¹) • (matMulZ M_z P_z).map (algebraMap ℤ ℝ) := by
      rw [matScaled_def, matScaled_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_matMulZ]
    have hPM : matScaled kP P_z * (matScaled kM M_z)ᵀ =
        ((kM : ℝ)⁻¹ * (kP : ℝ)⁻¹) • (matMulZ P_z M_zᵀ).map (algebraMap ℤ ℝ) := by
      have hMt : (M_z.map (algebraMap ℤ ℝ))ᵀ = M_zᵀ.map (algebraMap ℤ ℝ) := rfl
      rw [matScaled_def, matScaled_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hMt, map_matMulZ, mul_comm (kP : ℝ)⁻¹ (kM : ℝ)⁻¹]
    have hBB : matScaled kB B_z * (matScaled kB B_z)ᵀ =
        ((kB : ℝ)⁻¹ * (kB : ℝ)⁻¹) • (matMulZ B_z B_zᵀ).map (algebraMap ℤ ℝ) := by
      have hBt : (B_z.map (algebraMap ℤ ℝ))ᵀ = B_zᵀ.map (algebraMap ℤ ℝ) := rfl
      rw [matScaled_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hBt,
        map_matMulZ]
    rw [hMP, hPM, hBB]
    ext i j
    have hij := ((foldl_and_eq_true _).mp ((foldl_and_eq_true _).mp hlyap i)) j
    rw [beq_iff_eq] at hij
    have hij_r : (kB : ℝ) * (kB : ℝ) *
        ((matMulZ M_z P_z i j : ℝ) + (matMulZ P_z M_zᵀ i j : ℝ)) =
        -((kM : ℝ) * (kP : ℝ) * (matMulZ B_z B_zᵀ i j : ℝ)) := by exact_mod_cast hij
    have hkMr : (kM : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkM
    have hkBr : (kB : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkB
    have hkPr : (kP : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkP
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply,
      eq_intCast, smul_eq_mul]
    field_simp [hkMr, hkBr, hkPr]
    linear_combination hij_r
  exact (hM.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hlyap_r).symm

private lemma charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), map_add, map_sub, map_mul]
  ring

private lemma reindex_mul_eq {α β γ α' β' γ' R : Type*} [Fintype β] [Fintype β']
    [NonUnitalNonAssocSemiring R] (e₁ : α' ≃ α) (e₂ : β' ≃ β) (e₃ : γ' ≃ γ)
    (M : Matrix α β R) (N : Matrix β γ R) :
    (M * N).reindex e₁.symm e₃.symm =
      M.reindex e₁.symm e₂.symm * N.reindex e₂.symm e₃.symm := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.mul_apply, Equiv.symm_symm]
  exact (Equiv.sum_comp e₂ fun k ↦ M (e₁ i) k * N k (e₃ j)).symm

/-- Balanced truncation of `K₁_<` reduces order from 3 to 2, achieves Hankel truncation bound
`‖K₁ - K_{r,bt}‖_{H_∞} ≤ 2 σ₂ < 4 * 10⁻⁶`, preserves closed-loop internal stability, and
satisfies Corollary 1 (`arxiv.tex` Section 7.1, Table 1). -/
theorem example71_balanced_truncation :
    let G := transferMatrix ex71A ex71B ex71C
    let K := transferMatrix ex71AK ex71BK ex71CK
    ∃ (A_Kr : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (B_Kr : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ)
      (C_Kr : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (σ₁ σ₂ : Fin 1 → ℝ),
      (∀ i, 0 < σ₁ i) ∧ (∀ j, 0 < σ₂ j) ∧ σ₁ 0 ≠ σ₂ 0 ∧ σ₂ 0 < 2 / 10 ^ 6 ∧
      let K_r := transferMatrix A_Kr B_Kr C_Kr
      let Y := (1 - G * K)⁻¹
      let X := Y * G
      let Δ := K_r - K
      let S₁ := 2 * hInfNorm Δ * h2Norm X * h2Norm (X * K) +
        2 * h2Norm Δ * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
          (1 + hInfNorm (K * X))
      let S₂ := hInfNorm Δ ^ 2 * h2Norm X ^ 2 +
        h2Norm Δ ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2
      IsInternallyStabilizing ex71A ex71B ex71C A_Kr B_Kr C_Kr ∧
        MemRHInf Δ ∧ hInfNorm Δ ≤ 2 * σ₂ 0 ∧ hInfNorm Δ < 4 / 10 ^ 6 ∧
        lqgCost G K_r ≤ (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 * (lqgCost G K + S₁ + S₂) := by
  have hex := example71_minimality_and_stability
  have hKlt_hurw : ex71AK_lt.IsHurwitzStable := hex.2.2.2.2.2.2.2.2.1
  have hKlt_c : ex71AK_lt.IsControllable ex71BK_lt := hex.2.2.2.2.1
  have hKlt_o : ex71AK_lt.IsObservable ex71CK_lt := hex.2.2.2.2.2.1
  have hKge_c : ex71AK_ge.IsControllable ex71BK_ge := hex.2.2.2.2.2.2.1
  have hKge_o : ex71AK_ge.IsObservable ex71CK_ge := hex.2.2.2.2.2.2.2.1
  have hstab : IsInternallyStabilizing ex71A ex71B ex71C ex71AK ex71BK ex71CK :=
    hex.2.2.2.2.2.2.2.2.2.2.2.1
  have hX_le : hInfNorm ((1 - transferMatrix ex71A ex71B ex71C *
      transferMatrix ex71AK ex71BK ex71CK)⁻¹ * transferMatrix ex71A ex71B ex71C) ≤ 3 :=
    hex.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hX_lb : (9 / 5 : ℝ) < hInfNorm ((1 - transferMatrix ex71A ex71B ex71C *
      transferMatrix ex71AK ex71BK ex71CK)⁻¹ * transferMatrix ex71A ex71B ex71C) :=
    hex.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWc_eq : Matrix.infiniteControllabilityGramian ex71AK_lt ex71BK_lt =
      matScaled kWc1 Wc1_z :=
    gramian_eq_matScaled_of_checkLyapEqZ (by decide) (by decide) (by decide)
      AK1lt_z BK1lt_z Wc1_z hKlt_hurw (by decide)
  have hWo_eq : Matrix.infiniteControllabilityGramian ex71AK_ltᵀ ex71CK_ltᵀ =
      matScaled kWo1 Wo1_z := by
    have hsym : ex71AK_ltᵀ = matScaled 10000 AK1lt_z := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ex71AK_lt, matScaled_def, AK1lt_z]
    have hCt : ex71CK_ltᵀ = matScaled 10000 CK1lt_zᵀ := rfl
    rw [hsym, hCt]
    exact gramian_eq_matScaled_of_checkLyapEqZ (by decide) (by decide) (by decide)
      AK1lt_z CK1lt_zᵀ Wo1_z (by rw [← hsym]; exact hKlt_hurw.transpose) (by decide)
  obtain ⟨_, _, _, _, T, σ, hT_u, hσ_pos, htr_b, hAb_hurw, _, _, _, _, _, _, hLyapC, hLyapO,
      hchar⟩ :=
    prop_balanced_realization (0 : Matrix (Fin 1) (Fin 1) ℝ) hKlt_hurw hKlt_c hKlt_o
  have htr_prod : σ 0 ^ 2 + σ 1 ^ 2 = (matScaled kWc1 Wc1_z * matScaled kWo1 Wo1_z).trace := by
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hchar
    rw [charpoly_fin_two_eq, charpoly_fin_two_eq] at hcoeff
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hcoeff
    norm_num at hcoeff
    rw [hWc_eq, hWo_eq] at hcoeff
    rw [sq, sq]
    linarith
  have hdet_prod : σ 0 ^ 2 * σ 1 ^ 2 = (matScaled kWc1 Wc1_z * matScaled kWo1 Wo1_z).det := by
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hchar
    rw [charpoly_fin_two_eq, charpoly_fin_two_eq] at hcoeff
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at hcoeff
    norm_num at hcoeff
    rw [hWc_eq, hWo_eq] at hcoeff
    rw [Matrix.det_mul, ← hcoeff]
    ring
  have htr_gt : (13 / 100 : ℝ) < (matScaled kWc1 Wc1_z * matScaled kWo1 Wo1_z).trace := by
    rw [Matrix.trace_fin_two]
    norm_num [matScaled_def, kWc1, Wc1_z, kWo1, Wo1_z, Matrix.mul_apply]
  have hdet_lt : (matScaled kWc1 Wc1_z * matScaled kWo1 Wo1_z).det < (3 / 10 ^ 13 : ℝ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, matScaled_def, Matrix.smul_apply,
      Matrix.map_apply, eq_intCast, smul_eq_mul]
    norm_num [kWc1, Wc1_z, kWo1, Wo1_z]
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    if σ 0 ≤ σ 1 then (Equiv.sumComm (Fin 1) (Fin 1)).trans finSumFinEquiv else finSumFinEquiv
  let σ₁ : Fin 1 → ℝ := fun i ↦ σ (e (Sum.inl i))
  let σ₂ : Fin 1 → ℝ := fun j ↦ σ (e (Sum.inr j))
  have hσ₁_pos : ∀ i, 0 < σ₁ i := fun i ↦ hσ_pos _
  have hσ₂_pos : ∀ j, 0 < σ₂ j := fun j ↦ hσ_pos _
  have hlo_le_hi : σ₂ 0 ≤ σ₁ 0 := by
    dsimp only [σ₁, σ₂, e]
    split_ifs with h
    · exact h
    · exact le_of_not_ge h
  have hsum_ord :
      σ₁ 0 ^ 2 + σ₂ 0 ^ 2 = (matScaled kWc1 Wc1_z * matScaled kWo1 Wo1_z).trace := by
    dsimp only [σ₁, σ₂, e]
    split_ifs with h
    · simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
      change σ 1 ^ 2 + σ 0 ^ 2 = _
      linarith [htr_prod]
    · change σ 0 ^ 2 + σ 1 ^ 2 = _
      exact htr_prod
  have hmul_ord : σ₁ 0 ^ 2 * σ₂ 0 ^ 2 = (matScaled kWc1 Wc1_z * matScaled kWo1 Wo1_z).det := by
    dsimp only [σ₁, σ₂, e]
    split_ifs with h
    · simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
      change σ 1 ^ 2 * σ 0 ^ 2 = _
      rw [mul_comm]
      exact hdet_prod
    · change σ 0 ^ 2 * σ 1 ^ 2 = _
      exact hdet_prod
  have hσ₂_sq_lt_small : σ₂ 0 ^ 2 < 1 / 100 := by
    by_contra hge
    have hhi : (1 / 100 : ℝ) ≤ σ₁ 0 ^ 2 := by
      have : σ₂ 0 ^ 2 ≤ σ₁ 0 ^ 2 := sq_le_sq' (by linarith [hσ₂_pos 0, hσ₁_pos 0]) hlo_le_hi
      linarith
    have hprod_ge : (1 / 10000 : ℝ) ≤ σ₁ 0 ^ 2 * σ₂ 0 ^ 2 := by nlinarith
    linarith [hdet_lt, hmul_ord]
  have hσ₁_sq_gt : (12 / 100 : ℝ) < σ₁ 0 ^ 2 := by linarith [htr_gt, hsum_ord, hσ₂_sq_lt_small]
  have hσ₂_sq_lt : σ₂ 0 ^ 2 < 25 / 10 ^ 13 := by
    nlinarith [sq_nonneg (σ₂ 0), hmul_ord, hdet_lt, hσ₁_sq_gt]
  have hσ₂_lt : σ₂ 0 < 2 / 10 ^ 6 := by
    have hsq : σ₂ 0 ^ 2 < (2 / 10 ^ 6 : ℝ) ^ 2 := by norm_num at hσ₂_sq_lt ⊢; linarith
    nlinarith [hσ₂_pos 0]
  have hdisj : ∀ i j : Fin 1, σ₁ i ≠ σ₂ j := fun i j hij ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j] at hij
    have : σ₁ 0 ^ 2 = σ₂ 0 ^ 2 := by rw [hij]
    nlinarith [hσ₁_sq_gt, hσ₂_sq_lt]
  let A_b := T * ex71AK_lt * T⁻¹
  let B_b := T * ex71BK_lt
  let C_b := ex71CK_lt * T⁻¹
  let A_b' := A_b.reindex e.symm e.symm
  let B_b' := B_b.reindex e.symm (Equiv.refl (Fin 1))
  let C_b' := C_b.reindex (Equiv.refl (Fin 1)) e.symm
  let A11 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ A_b' (Sum.inl i) (Sum.inl j)
  let A12 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ A_b' (Sum.inl i) (Sum.inr j)
  let A21 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ A_b' (Sum.inr i) (Sum.inl j)
  let A22 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ A_b' (Sum.inr i) (Sum.inr j)
  let B1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ B_b' (Sum.inl i) j
  let B2 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ B_b' (Sum.inr i) j
  let C1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ C_b' i (Sum.inl j)
  let C2 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j ↦ C_b' i (Sum.inr j)
  have hAb_blk : A_b' = Matrix.fromBlocks A11 A12 A21 A22 := by ext (i | i) (j | j) <;> rfl
  have hBb_blk : B_b' = Matrix.fromRows B1 B2 := by ext (i | i) j <;> rfl
  have hCb_blk : C_b' = Matrix.fromCols C1 C2 := by ext i (j | j) <;> rfl
  have hAlt_eq : transferMatrix ex71AK_lt ex71BK_lt ex71CK_lt =
      transferMatrix (Matrix.fromBlocks A11 A12 A21 A22)
        (Matrix.fromRows B1 B2) (Matrix.fromCols C1 C2) := by
    have hm0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ (RatFunc ℝ)) = 0 := by
      ext i j; simp
    have htr0 := htr_b
    change transferMatrix A_b B_b C_b + _ =
      transferMatrix ex71AK_lt ex71BK_lt ex71CK_lt + _ at htr0
    rw [hm0, add_zero, add_zero] at htr0
    rw [← htr0, ← transferMatrix_reindex_eq e, ← hAb_blk, ← hBb_blk, ← hCb_blk]
  have hAb_hurw' : (Matrix.fromBlocks A11 A12 A21 A22).IsHurwitzStable := by
    rw [← hAb_blk, Matrix.isHurwitzStable_iff, Matrix.charpoly_reindex]
    exact Matrix.isHurwitzStable_iff.mp hAb_hurw
  have hS_reidx : (Matrix.diagonal σ).reindex e.symm e.symm =
      Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) := by
    ext (i | i) (j | j) <;> simp [σ₁, σ₂, Fin.eq_zero]
  have hLyapC' : Matrix.fromBlocks A11 A12 A21 A22 *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          (Matrix.fromBlocks A11 A12 A21 A22)ᵀ =
      -(Matrix.fromRows B1 B2 * (Matrix.fromRows B1 B2)ᵀ) := by
    rw [← hAb_blk, ← hBb_blk, ← hS_reidx]
    have hm := congrArg (Matrix.reindex e.symm e.symm) hLyapC
    change (A_b * Matrix.diagonal σ + Matrix.diagonal σ * A_bᵀ).reindex e.symm e.symm =
      (-(B_b * B_bᵀ)).reindex e.symm e.symm at hm
    have hre_add : (A_b * Matrix.diagonal σ + Matrix.diagonal σ * A_bᵀ).reindex e.symm e.symm =
        (A_b * Matrix.diagonal σ).reindex e.symm e.symm +
          (Matrix.diagonal σ * A_bᵀ).reindex e.symm e.symm := rfl
    have hre_neg : (-(B_b * B_bᵀ)).reindex e.symm e.symm =
        -((B_b * B_bᵀ).reindex e.symm e.symm) := rfl
    rw [hre_add, hre_neg, reindex_mul_eq e e e A_b (Matrix.diagonal σ),
      reindex_mul_eq e e e (Matrix.diagonal σ) A_bᵀ,
      reindex_mul_eq e (Equiv.refl (Fin 1)) e B_b B_bᵀ] at hm
    exact hm
  have hLyapO' : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
        Matrix.fromBlocks A11 A12 A21 A22 +
        (Matrix.fromBlocks A11 A12 A21 A22)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      -((Matrix.fromCols C1 C2)ᵀ * Matrix.fromCols C1 C2) := by
    rw [← hAb_blk, ← hCb_blk, ← hS_reidx]
    have hm := congrArg (Matrix.reindex e.symm e.symm) hLyapO
    change (Matrix.diagonal σ * A_b + A_bᵀ * Matrix.diagonal σ).reindex e.symm e.symm =
      (-(C_bᵀ * C_b)).reindex e.symm e.symm at hm
    have hre_add : (Matrix.diagonal σ * A_b + A_bᵀ * Matrix.diagonal σ).reindex e.symm e.symm =
        (Matrix.diagonal σ * A_b).reindex e.symm e.symm +
          (A_bᵀ * Matrix.diagonal σ).reindex e.symm e.symm := rfl
    have hre_neg : (-(C_bᵀ * C_b)).reindex e.symm e.symm =
        -((C_bᵀ * C_b).reindex e.symm e.symm) := rfl
    rw [hre_add, hre_neg, reindex_mul_eq e e e (Matrix.diagonal σ) A_b,
      reindex_mul_eq e e e A_bᵀ (Matrix.diagonal σ),
      reindex_mul_eq e (Equiv.refl (Fin 1)) e C_bᵀ C_b] at hm
    exact hm
  have htrace_lt : (Matrix.diagonal σ₂).trace <
      (2 * hInfNorm ((1 - transferMatrix ex71A ex71B ex71C *
        transferMatrix ex71AK ex71BK ex71CK)⁻¹ * transferMatrix ex71A ex71B ex71C))⁻¹ := by
    have htr_eq : (Matrix.diagonal σ₂).trace = σ₂ 0 := by simp
    rw [htr_eq]
    have hinv_ge : (1 / 6 : ℝ) ≤ (2 * hInfNorm ((1 - transferMatrix ex71A ex71B ex71C *
        transferMatrix ex71AK ex71BK ex71CK)⁻¹ * transferMatrix ex71A ex71B ex71C))⁻¹ :=
      le_inv_of_le_inv₀ (by linarith) (by linarith)
    linarith
  have hcor := corollary_balanced_truncation_LQG_bound hstab ex71_K_split hKge_c hKge_o hAlt_eq
    hAb_hurw' hσ₁_pos hσ₂_pos hdisj hLyapC' hLyapO' htrace_lt
  have hlem := lemma_truncated_distinct_evals_assumption (0 : Matrix (Fin 1) (Fin 1) ℝ)
    hAb_hurw' hσ₁_pos hσ₂_pos hdisj hLyapC' hLyapO'
  let A_Kr := Matrix.fromBlocks A11 0 0 ex71AK_ge
  let B_Kr := Matrix.fromRows B1 ex71BK_ge
  let C_Kr := Matrix.fromCols C1 ex71CK_ge
  have hΔ_eq : transferMatrix A_Kr B_Kr C_Kr - transferMatrix ex71AK ex71BK ex71CK =
      -(transferMatrix (Matrix.fromBlocks A11 A12 A21 A22)
          (Matrix.fromRows B1 B2) (Matrix.fromCols C1 C2) -
        transferMatrix A11 B1 C1) := by
    rw [transferMatrix_fromBlocks_diag A11 ex71AK_ge B1 ex71BK_ge C1 ex71CK_ge,
      ex71_K_split, hAlt_eq]
    abel
  have hΔ_rhinf : MemRHInf (transferMatrix A_Kr B_Kr C_Kr - transferMatrix ex71AK ex71BK ex71CK) :=
    hΔ_eq ▸ memRHInf_neg (memRH2_sub (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hAb_hurw')
      (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hlem.1)).memRHInf
  have hΔ_le : hInfNorm (transferMatrix A_Kr B_Kr C_Kr - transferMatrix ex71AK ex71BK ex71CK) ≤
      2 * σ₂ 0 := by
    have hm0 : (0 : Matrix (Fin 1) (Fin 1) ℝ).map (algebraMap ℝ (RatFunc ℝ)) = 0 := by
      ext i j; simp
    have h2 := hlem.2.2
    change hInfNorm ((transferMatrix (Matrix.fromBlocks A11 A12 A21 A22) (Matrix.fromRows B1 B2)
          (Matrix.fromCols C1 C2) + _) - (transferMatrix A11 B1 C1 + _)) ≤ _ at h2
    rw [hm0, add_zero, add_zero] at h2
    have htr2 : (Matrix.diagonal σ₂).trace = σ₂ 0 := by simp
    rw [htr2] at h2
    rwa [hΔ_eq, hInfNorm_neg]
  exact ⟨A_Kr, B_Kr, C_Kr, σ₁, σ₂, hσ₁_pos, hσ₂_pos, hdisj 0 0, hσ₂_lt, hcor.1, hΔ_rhinf,
    hΔ_le, lt_of_le_of_lt hΔ_le (by linarith), hcor.2⟩

end Example71Balanced

/-! ### 3. Modal Truncation on `K₁_<` and Comparison (`arxiv.tex` Section 7.1, Table 1) -/

section Example71Modal

/-- Square root `√19841` appearing in the orthogonal diagonalization of `ex71AK_lt`. -/
def r19841 : ℝ := Real.sqrt 19841

private lemma r19841_sq : r19841 ^ 2 = 19841 := Real.sq_sqrt (by norm_num)

private lemma r19841_bounds : (140 : ℝ) < r19841 ∧ r19841 < 141 := by
  have h0 : 0 ≤ r19841 := Real.sqrt_nonneg _
  constructor <;> nlinarith [r19841_sq]

/-- Unnormalized orthogonal modal transformation `T_mt` diagonalizing `ex71AK_lt`. -/
def T_mt : Matrix (Fin 2) (Fin 2) ℝ :=
  !![95 + r19841, -104; 104, 95 + r19841]

private lemma det_T_mt_eq : T_mt.det = 39682 + 190 * r19841 := by
  rw [T_mt, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [r19841_sq]

private lemma det_T_mt_pos : 0 < T_mt.det := by
  rw [det_T_mt_eq]
  linarith [r19841_bounds.1]

private lemma inv_T_mt_eq :
    T_mt⁻¹ = T_mt.det⁻¹ • !![95 + r19841, (104 : ℝ); -104, 95 + r19841] := by
  refine Matrix.inv_eq_right_inv ?_
  have hd : 39682 + 190 * r19841 ≠ 0 := by
    rw [← det_T_mt_eq]; exact det_T_mt_pos.ne'
  have hmul : T_mt * !![95 + r19841, (104 : ℝ); -104, 95 + r19841] =
      (39682 + 190 * r19841) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, T_mt] <;>
      nlinarith [r19841_sq]
  rw [Matrix.mul_smul, det_T_mt_eq, hmul, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Modal truncation of `K₁_<` computes exact `H_∞` mode norms showing mode 0 (`< 0.0585`) is
truncated before mode 1 (`> 0.75`), retains mode 1 internally stabilizing `G₁`, satisfies
repaired Corollary 2, and has larger truncation error than balanced truncation (`Table 1`). -/
theorem example71_modal_truncation :
    let G := transferMatrix ex71A ex71B ex71C
    let K := transferMatrix ex71AK ex71BK ex71CK
    let lam0 : ℝ := (-21636 + r19841) / 10000
    let lam1 : ℝ := (-21636 - r19841) / 10000
    let b0 : ℝ := (T_mt * ex71BK_lt) 0 0
    let b1 : ℝ := (T_mt * ex71BK_lt) 1 0
    let c0 : ℝ := (ex71CK_lt * T_mt⁻¹) 0 0
    let c1 : ℝ := (ex71CK_lt * T_mt⁻¹) 0 1
    let mode0 := transferMatrix !![lam0] !![b0] !![c0]
    let mode1 := transferMatrix !![lam1] !![b1] !![c1]
    let K_lt_r := mode1
    let A_Kr := Matrix.fromBlocks !![lam1] 0 0 ex71AK_ge
    let B_Kr := Matrix.fromRows !![b1] ex71BK_ge
    let C_Kr := Matrix.fromCols !![c1] ex71CK_ge
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    let Y := (1 - G * K)⁻¹
    let X := Y * G
    let Δ := K_r - K
    let S₁ := 2 * hInfNorm Δ * h2Norm X * h2Norm (X * K) +
      2 * h2Norm Δ * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
        (1 + hInfNorm (K * X))
    let S₂ := hInfNorm Δ ^ 2 * h2Norm X ^ 2 +
      h2Norm Δ ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2
    transferMatrix ex71AK_lt ex71BK_lt ex71CK_lt = mode0 + mode1 ∧
    lam0 < 0 ∧ lam1 < 0 ∧
    hInfNorm mode0 < 585 / 10000 ∧ (75 / 100 : ℝ) < hInfNorm mode1 ∧
    hInfNorm mode0 < hInfNorm mode1 ∧
    hInfNorm (transferMatrix ex71AK_lt ex71BK_lt ex71CK_lt - K_lt_r) < (hInfNorm X)⁻¹ ∧
    IsInternallyStabilizing ex71A ex71B ex71C A_Kr B_Kr C_Kr ∧
    lqgCost G K_r ≤ (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 * (lqgCost G K + S₁ + S₂) ∧
    (∃ (A_bt : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
       (B_bt : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ)
       (C_bt : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ),
       IsInternallyStabilizing ex71A ex71B ex71C A_bt B_bt C_bt ∧
       hInfNorm (transferMatrix A_bt B_bt C_bt - K) < hInfNorm (K_r - K)) := by
  intro G K lam0 lam1 b0 b1 c0 c1 mode0 mode1 K_lt_r A_Kr B_Kr C_Kr K_r
  have hex := example71_minimality_and_stability
  have hstab := hex.2.2.2.2.2.2.2.2.2.2.2.1
  have hKlt_hurw := hex.2.2.2.2.2.2.2.2.1
  have hKge_c := hex.2.2.2.2.2.2.1
  have hKge_o := hex.2.2.2.2.2.2.2.1
  have hX_le := hex.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hX_lb := hex.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hT_u : IsUnit T_mt :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det_T_mt_pos.ne')
  have hTA : T_mt * ex71AK_lt = Matrix.diagonal ![lam0, lam1] * T_mt := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, T_mt, ex71AK_lt, matScaled_def, AK1lt_z,
        lam0, lam1] <;>
      nlinarith [r19841_sq]
  have hT_conj : T_mt * ex71AK_lt * T_mt⁻¹ = Matrix.diagonal ![lam0, lam1] := by
    rw [hTA, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv T_mt ((Matrix.isUnit_iff_isUnit_det _).mp hT_u), Matrix.mul_one]
  have hB_blk : (T_mt * ex71BK_lt).reindex finSumFinEquiv.symm (Equiv.refl (Fin 1)) =
      Matrix.fromRows !![b0] !![b1] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;> simp [b0, b1, finSumFinEquiv]
  have hC_blk : (ex71CK_lt * T_mt⁻¹).reindex (Equiv.refl (Fin 1)) finSumFinEquiv.symm =
      Matrix.fromCols !![c0] !![c1] := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [c0, c1, finSumFinEquiv]
  have hA_blk : (T_mt * ex71AK_lt * T_mt⁻¹).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks !![lam0] 0 0 !![lam1] := by
    rw [hT_conj]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv]
  have hsplit : transferMatrix ex71AK_lt ex71BK_lt ex71CK_lt = mode0 + mode1 := by
    rw [← transferMatrix_conj_eq ex71AK_lt ex71BK_lt ex71CK_lt hT_u,
      ← transferMatrix_reindex_eq (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
        (T_mt * ex71AK_lt * T_mt⁻¹) (T_mt * ex71BK_lt) (ex71CK_lt * T_mt⁻¹),
      hA_blk, hB_blk, hC_blk]
    exact transferMatrix_fromBlocks_diag !![lam0] !![lam1] !![b0] !![b1] !![c0] !![c1]
  have hlam0_neg : lam0 < 0 := by dsimp only [lam0]; linarith [r19841_bounds.2]
  have hlam1_neg : lam1 < 0 := by dsimp only [lam1]; linarith [r19841_bounds.1]
  have hnlam0_eq : !![lam0] = !![-(-lam0)] := by simp
  have hnlam1_eq : !![lam1] = !![-(-lam1)] := by simp
  have hm0_norm : MemRHInf mode0 ∧ hInfNorm mode0 = |b0 * c0| / (-lam0) := by
    dsimp only [mode0]; rw [hnlam0_eq]; exact firstOrder_hInfNorm_eq (neg_pos.mpr hlam0_neg) b0 c0
  have hm1_norm : MemRHInf mode1 ∧ hInfNorm mode1 = |b1 * c1| / (-lam1) := by
    dsimp only [mode1]; rw [hnlam1_eq]; exact firstOrder_hInfNorm_eq (neg_pos.mpr hlam1_neg) b1 c1
  have hr_gt := r19841_bounds.1
  have hr_lt := r19841_bounds.2
  have hb0_eq : b0 = -33319 / 250 := by
    simp only [b0, Matrix.mul_apply, Fin.sum_univ_two, T_mt, ex71BK_lt, matScaled_def,
      Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul, BK1lt_z, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hc0_eq : c0 = (517057 - 8097 * r19841) / (10000 * T_mt.det) := by
    simp only [c0, inv_T_mt_eq, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, ex71CK_lt, matScaled_def, Matrix.map_apply, eq_intCast, smul_eq_mul,
      CK1lt_z, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hd : T_mt.det ≠ 0 := det_T_mt_pos.ne'
    field_simp [hd]; ring
  have hb1_eq : b1 = (95 + r19841) * (2563 / 2000) := by
    simp only [b1, Matrix.mul_apply, Fin.sum_univ_two, T_mt, ex71BK_lt, matScaled_def,
      Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul, BK1lt_z, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hc1_eq : c1 = (-2017048 - 12368 * r19841) / (10000 * T_mt.det) := by
    simp only [c1, inv_T_mt_eq, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, ex71CK_lt, matScaled_def, Matrix.map_apply, eq_intCast, smul_eq_mul,
      CK1lt_z, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hd : T_mt.det ≠ 0 := det_T_mt_pos.ne'
    field_simp [hd]; ring
  have hm0_lt : hInfNorm mode0 < 585 / 10000 := by
    rw [hm0_norm.2, hb0_eq, hc0_eq]
    have hnum_neg : 517057 - 8097 * r19841 < 0 := by linarith
    have hd_pos : 0 < T_mt.det := det_T_mt_pos
    have hmul_pos : 0 < (-33319 / 250 : ℝ) * ((517057 - 8097 * r19841) / (10000 * T_mt.det)) :=
      mul_pos_of_neg_of_neg (by norm_num) (div_neg_of_neg_of_pos hnum_neg (by positivity))
    rw [abs_of_pos hmul_pos, div_lt_iff₀ (neg_pos.mpr hlam0_neg)]
    have hd_lb : (39682 + 190 * 140 : ℝ) < T_mt.det := by rw [det_T_mt_eq]; linarith
    have hnum_ub : (8097 * r19841 - 517057 : ℝ) < 8097 * 141 - 517057 := by linarith
    have hnl : (-lam0) > 21495 / 10000 := by dsimp only [lam0]; linarith
    rw [show (-33319 / 250 : ℝ) * ((517057 - 8097 * r19841) / (10000 * T_mt.det)) =
        (33319 * (8097 * r19841 - 517057)) / (2500000 * T_mt.det) by ring]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hm1_gt : (75 / 100 : ℝ) < hInfNorm mode1 := by
    rw [hm1_norm.2, hb1_eq, hc1_eq]
    have hd_pos : 0 < T_mt.det := det_T_mt_pos
    have hb1_pos : 0 < (95 + r19841) * (2563 / 2000 : ℝ) := by nlinarith
    have hc1_neg : (-2017048 - 12368 * r19841) / (10000 * T_mt.det) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hmul_neg :
        (95 + r19841) * (2563 / 2000 : ℝ) *
          ((-2017048 - 12368 * r19841) / (10000 * T_mt.det)) < 0 :=
      mul_neg_of_pos_of_neg hb1_pos hc1_neg
    rw [abs_of_neg hmul_neg, lt_div_iff₀ (neg_pos.mpr hlam1_neg)]
    have hd_ub : T_mt.det < 39682 + 190 * 141 := by rw [det_T_mt_eq]; linarith
    have hnl : -lam1 < 21777 / 10000 := by dsimp only [lam1]; linarith
    rw [show -((95 + r19841) * (2563 / 2000 : ℝ) *
          ((-2017048 - 12368 * r19841) / (10000 * T_mt.det))) =
        ((95 + r19841) * 2563 * (2017048 + 12368 * r19841)) / (20000000 * T_mt.det) by ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hdiff_eq : transferMatrix ex71AK_lt ex71BK_lt ex71CK_lt - K_lt_r = mode0 := by
    rw [hsplit]; simp [K_lt_r]
  have hXinv_ge : (1 / 3 : ℝ) ≤ (hInfNorm ((1 - G * K)⁻¹ * G))⁻¹ :=
    le_inv_of_le_inv₀ (by linarith) (by linarith)
  have hlt_bound : hInfNorm (transferMatrix ex71AK_lt ex71BK_lt ex71CK_lt - K_lt_r) <
      (hInfNorm ((1 - G * K)⁻¹ * G))⁻¹ := by
    rw [hdiff_eq]; linarith
  have hlam1_hurw : (!![lam1] : Matrix (Fin 1) (Fin 1) ℝ).IsHurwitzStable := by
    rw [hnlam1_eq]; exact firstOrder_isHurwitzStable (neg_pos.mpr hlam1_neg)
  have hcor := corollary_modal_truncation_stable_unstable hstab ex71_K_split hKlt_hurw
    hKge_c hKge_o hlam1_hurw hlt_bound
  have hKdiff_mt : K_r - K = -mode0 := by
    dsimp only [K_r, K]
    rw [show transferMatrix A_Kr B_Kr C_Kr =
        K_lt_r + transferMatrix ex71AK_ge ex71BK_ge ex71CK_ge from
        transferMatrix_fromBlocks_diag !![lam1] ex71AK_ge !![b1] ex71BK_ge !![c1] ex71CK_ge,
      ex71_K_split, hsplit]
    abel
  have hKr_norm_mt : (1 / 20 : ℝ) < hInfNorm (K_r - K) := by
    rw [hKdiff_mt, hInfNorm_neg, hm0_norm.2, hb0_eq, hc0_eq]
    have hnum_neg : 517057 - 8097 * r19841 < 0 := by linarith
    have hd_pos : 0 < T_mt.det := det_T_mt_pos
    have hmul_pos : 0 < (-33319 / 250 : ℝ) * ((517057 - 8097 * r19841) / (10000 * T_mt.det)) :=
      mul_pos_of_neg_of_neg (by norm_num) (div_neg_of_neg_of_pos hnum_neg (by positivity))
    rw [abs_of_pos hmul_pos, lt_div_iff₀ (neg_pos.mpr hlam0_neg)]
    have hd_ub : T_mt.det < 39682 + 190 * 141 := by rw [det_T_mt_eq]; linarith
    have hnl : -lam0 < 21496 / 10000 := by dsimp only [lam0]; linarith
    rw [show (-33319 / 250 : ℝ) * ((517057 - 8097 * r19841) / (10000 * T_mt.det)) =
        (33319 * (8097 * r19841 - 517057)) / (2500000 * T_mt.det) by ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Abt, Bbt, Cbt, σ₁, σ₂, _, _, _, _, hbt_stab, _, _, hbt_norm, _⟩ :=
    example71_balanced_truncation
  exact ⟨hsplit, hlam0_neg, hlam1_neg, hm0_lt, hm1_gt, lt_trans hm0_lt (by linarith),
    hlt_bound, hcor.1, hcor.2, ⟨Abt, Bbt, Cbt, hbt_stab, lt_trans hbt_norm (by linarith)⟩⟩

end Example71Modal

/-! ### 4. Scaling Family `Δ_ε`, Printed Matrix Check, and Appendix D (`arxiv.tex` §7.1, App. D) -/

section Example71ScalingAndAppendixD

/-- Exact `H_∞` and `H₂²` norms for the scaling perturbation `Δ_ε = √ε / (s + 1) * √ε`
(`arxiv.tex` Section 7.1, lines 1440–1447): `MemRHInf Δ_ε`, `‖Δ_ε‖_{H_∞} = ε`, and
`‖Δ_ε‖_{H₂}² = ε² / 2` for every `0 < ε`. -/
theorem example71_scaling_family {ε : ℝ} (hε : 0 < ε) :
    let Δ := transferMatrix !![(-1 : ℝ)] !![Real.sqrt ε] !![Real.sqrt ε]
    MemRHInf Δ ∧ hInfNorm Δ = ε ∧ h2Norm Δ ^ 2 = ε ^ 2 / 2 := by
  intro Δ
  have h1 := firstOrder_hInfNorm_eq (a := 1) zero_lt_one (Real.sqrt ε) (Real.sqrt ε)
  have h2 := firstOrder_h2Norm_sq_eq (a := 1) zero_lt_one (Real.sqrt ε) (Real.sqrt ε)
  have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  rw [hsq, abs_of_pos hε, div_one] at h1
  rw [hsq, mul_one] at h2
  exact ⟨h1.1, h1.2, h2⟩

/-- Explicit Routh–Hurwitz check for the 3 × 3 matrix printed in `arxiv.tex` line 1425–1430:
its second principal minor sum is `-529/200 < 0`, so that printed matrix is not Hurwitz stable. -/
theorem example71_printed_scaling_matrix_not_hurwitz :
    let AK_printed : Matrix (Fin 3) (Fin 3) ℝ :=
      !![3 / 2, -1, -21 / 100; 3, -43 / 100, -1; 2, -7 / 100, -5]
    AK_printed.principalMinorSum 2 = -529 / 200 ∧ ¬ AK_printed.IsHurwitzStable := by
  intro AK_printed
  have hm2 : AK_printed.principalMinorSum 2 = -529 / 200 := by
    rw [Matrix.principalMinorSum_two_fin_three]
    norm_num [AK_printed]
  refine ⟨hm2, ?_⟩
  intro h
  have hpos := ((Matrix.isHurwitzStable_fin_three_iff AK_printed).mp h).2.1
  linarith

/-- Standalone Appendix D unstable mode (`arxiv.tex` line 2252): `K_≥ = 0.25 / (s - 0.2)` is
controllable and observable, and its state matrix `!![0.2]` is not Hurwitz stable. -/
theorem example71_appendixD_unstable_mode :
    ex71AK_ge.IsControllable ex71BK_ge ∧ ex71AK_ge.IsObservable ex71CK_ge ∧
      ¬ ex71AK_ge.IsHurwitzStable :=
  ⟨example71_minimality_and_stability.2.2.2.2.2.2.1,
    example71_minimality_and_stability.2.2.2.2.2.2.2.1,
    example71_minimality_and_stability.2.2.2.2.2.2.2.2.2.1⟩

end Example71ScalingAndAppendixD

end Papers.arxiv_2211_16291
