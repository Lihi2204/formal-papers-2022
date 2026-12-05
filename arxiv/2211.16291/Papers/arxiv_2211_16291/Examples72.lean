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

public import Papers.arxiv_2211_16291.ClosedLoopCertificates

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

/-!
# Numerical Examples: Truncating an Unstable SISO Mode (`arxiv.tex` Section 7.2)

This module formalizes Section 7.2 (`arxiv.tex` lines 1470–1553), instantiating the repaired
Theorem 3 (`theorem_modal_truncation_SISO_of_real_modal_split`) **without** assuming closed-loop
stability of `K_{r,2}` a priori:

1. **`example72_minimality_and_modal_ranking`**: minimality of `(G₂, K₂)`, `K₂ = K_{r,2} + Δ₂`,
   internal stability of `(G₂, K₂)`, `rhpRootCount AK2.charpoly = 2`,
   `rhpRootCount AKr2.charpoly = 1`, exact `L_∞`/`L₂` norms of the unstable mode `Δ₂`, and
   `modalModeImportance` ranking showing mode 2 (`λ = 0.34`, importance `157/850`) is truncated
   first by Algorithm 3.
2. **`example72_repaired_theorem3_winding`**: exact factorization of `1 + X₂ Δ₂`, positive-real-part
   Cayley winding proof `W(1 + X₂ Δ₂) = 1 = 2 - 1`, and instantiation of
   `theorem_modal_truncation_SISO_of_real_modal_split` yielding internal stability of `K_{r,2}`
   and the repaired Theorem 3 LQG bound.
3. **`example72_exact_costs_and_errata`**: exact rational LQG costs `lqgCost G₂ K₂` (`∈ (314, 316)`)
   and `lqgCost G₂ K_{r,2}` (`∈ (56, 57)`), demonstrating `lqgCost G₂ K_{r,2} < lqgCost G₂ K₂`,
   plus Erratum 2d (`¬ MemRHInf (1 + X₂ Δ₂)⁻¹`) and Erratum 2c(i) (`¬ MemRH2 Y₂`).
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Integer System Data and Closed-Loop Certificates (`arxiv.tex` Section 7.2) -/

section Example72Data

/-- Integer plant state matrix `A₂` (`100` scaled) for Section 7.2. -/
def A2_z : Matrix (Fin 3) (Fin 3) ℤ := !![-586, -950, 56; 100, 0, 0; 0, 100, 0]
/-- Integer plant input matrix `B₂` for Section 7.2. -/
def B2_z : Matrix (Fin 3) (Fin 1) ℤ := !![1; 0; 0]
/-- Integer plant output matrix `C₂` (`100` scaled) for Section 7.2. -/
def C2_z : Matrix (Fin 1) (Fin 3) ℤ := !![-718, -2561, -841]

/-- Integer controller state matrix `A_{K,2}` (`100` scaled) for Section 7.2. -/
def AK2_z : Matrix (Fin 3) (Fin 3) ℤ := !![137, 0, 0; 0, -37, 0; 0, 0, 34]
/-- Integer controller input matrix `B_{K,2}` (`100` scaled) for Section 7.2. -/
def BK2_z : Matrix (Fin 3) (Fin 1) ℤ := !![19; 4; 4]
/-- Integer controller output matrix `C_{K,2}` (`100` scaled) for Section 7.2. -/
def CK2_z : Matrix (Fin 1) (Fin 3) ℤ := !![379, 414, -157]

/-- Integer reduced controller state matrix `A_{K,r,2}` (`100` scaled) for Section 7.2. -/
def AKr2_z : Matrix (Fin 2) (Fin 2) ℤ := !![137, 0; 0, -37]
/-- Integer reduced controller input matrix `B_{K,r,2}` (`100` scaled) for Section 7.2. -/
def BKr2_z : Matrix (Fin 2) (Fin 1) ℤ := !![19; 4]
/-- Integer reduced controller output matrix `C_{K,r,2}` (`100` scaled) for Section 7.2. -/
def CKr2_z : Matrix (Fin 1) (Fin 2) ℤ := !![379, 414]

private def cert_Acl2_Mz : Matrix (Fin 6) (Fin 6) ℤ := !![
  -58600, -95000, 5600, 37900, 41400, -15700;
  10000, 0, 0, 0, 0, 0;
  0, 10000, 0, 0, 0, 0;
  -13642, -48659, -15979, 13700, 0, 0;
  -2872, -10244, -3364, 0, -3700, 0;
  -2872, -10244, -3364, 0, 0, 3400]
private def cert_Acl2_Lz : Matrix (Fin 6) (Fin 6) ℤ := !![
  128, 0, 0, 0, 0, 0;
  644, 128, 0, 0, 0, 0;
  902, 386, 128, 0, 0, 0;
  -323, 23, 29, 128, 0, 0;
  854, 419, 149, 10, 128, 0;
  334, -72, -45, -352, -85, 128]
private def cert_Acl2_dz : Fin 6 → ℤ := ![1269, 3270, 2183, 514, 467, 1046]
private def cert_Acl2_Sz : Matrix (Fin 6) (Fin 6) ℤ := !![
  1, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0;
  0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 1]

private def cert_Aclr2_Mz : Matrix (Fin 5) (Fin 5) ℤ := !![
  -58600, -95000, 5600, 37900, 41400;
  10000, 0, 0, 0, 0;
  0, 10000, 0, 0, 0;
  -13642, -48659, -15979, 13700, 0;
  -2872, -10244, -3364, 0, -3700]
private def cert_Aclr2_Lz : Matrix (Fin 5) (Fin 5) ℤ := !![
  16, 0, 0, 0, 0;
  63, 16, 0, 0, 0;
  61, 27, 16, 0, 0;
  -28, -2, 2, 16, 0;
  58, 27, 18, -10, 16]
private def cert_Aclr2_dz : Fin 5 → ℤ := ![14, 62, 144, 15, 49]
private def cert_Aclr2_Sz : Matrix (Fin 5) (Fin 5) ℤ := !![
  1, 0, 0, 0, 0;
  0, 1, 0, 0, 0;
  0, 0, 1, 0, 0;
  0, 0, 0, 1, 0;
  0, 0, 0, 0, 1]

private def kP2_1 : ℤ := 2464808565617726456524842481859773255700649
private def P2_1z : Matrix (Fin 6) (Fin 6) ℤ := !![
    559925603529547631118923391101819325702050, 0, -553575124332917083825133493828065750000000,
    157138025956168347236473725222069302499350, 506370566382499743713582598828690102505400,
    212207286431023896792307509727342828077200;
    0, 553575124332917083825133493828065750000000, 0,
    1851462169003921818210396600288989657245000, -164085921578758153937524735807514734580000,
    1043750208634165776112233062794493312420000;
    -553575124332917083825133493828065750000000, 0,
    4539563293444186814160889268995860050000000, 3392057542317940734586161496612589650000000,
    -4141103345364780572288296071541355600000000, 954035610506014357932093376083216250000000;
    157138025956168347236473725222069302499350, 1851462169003921818210396600288989657245000,
    3392057542317940734586161496612589650000000, 10688734459879872652792112210752845779119021,
    -3641847950491471704314170264679324555575364, 5833676530168265915522867268623059536644436;
    506370566382499743713582598828690102505400, -164085921578758153937524735807514734580000,
    -4141103345364780572288296071541355600000000, -3641847950491471704314170264679324555575364,
    3826289612921454354099573555254406271632976, -1179135632703820106654542086354514515420624;
    212207286431023896792307509727342828077200, 1043750208634165776112233062794493312420000,
    954035610506014357932093376083216250000000, 5833676530168265915522867268623059536644436,
    -1179135632703820106654542086354514515420624, 4267944781653096218283760229514016929314176]

private def kP2_2 : ℤ := 492961713123545291304968496371954651140129800
private def P2_2z : Matrix (Fin 6) (Fin 6) ℤ := !![
    9910954093402719641104143820892748000476050, 0,
    -13734812634261605025562947432637016600500000, 6460243720369427883011182399047870199675300,
    12727400669496581490774877782124942063729600, 7265016821267224928175058571770990841745400;
    0, 13734812634261605025562947432637016600500000, 0,
    44067139472032201467792382126584371442845000, -3628490251462180263275150183428156058980000,
    20014486003736362529445955230065791070020000;
    -13734812634261605025562947432637016600500000, 0,
    62072062910848815089272734148910235649000000, 26555312742739736195243464877632026317000000,
    -55580794665166996475580593103968130172000000, -9053183026725747343400841073605114604000000;
    6460243720369427883011182399047870199675300, 44067139472032201467792382126584371442845000,
    26555312742739736195243464877632026317000000,
    187426375000024302626612889333563818196344151,
    -36921244658174340227916225880110757074118684, 84805731048717563106898686171907393321613316;
    12727400669496581490774877782124942063729600, -3628490251462180263275150183428156058980000,
    -55580794665166996475580593103968130172000000,
    -36921244658174340227916225880110757074118684,
    51766120641025548932372446665270168694294256, 132416152445132326850321363875391623627056;
    7265016821267224928175058571770990841745400, 20014486003736362529445955230065791070020000,
    -9053183026725747343400841073605114604000000, 84805731048717563106898686171907393321613316,
    132416152445132326850321363875391623627056, 56322035742959115103447928309510884318176656]

private def kPr2_1 : ℤ := 111970082938754838455090915326409
private def Pr2_1z : Matrix (Fin 5) (Fin 5) ℤ := !![
    20673148362716028914809342137450, 0, -5251733202381550026142594000000,
    12708639949996614585670746414550, 4815177081880436944006041302200;
    0, 5251733202381550026142594000000, 0, 9376473459468445026668979365000,
    -1526211920646548385876843220000;
    -5251733202381550026142594000000, 0, 12482801086668017553635522000000,
    2485678804547058158117879200000, -11397644406696454928139675200000;
    12708639949996614585670746414550, 9376473459468445026668979365000,
    2485678804547058158117879200000, 48856916049634038324012538777053,
    -4978462851664879882784281487172;
    4815177081880436944006041302200, -1526211920646548385876843220000,
    -11397644406696454928139675200000, -4978462851664879882784281487172,
    10850541113532297605405107756368]

private def kPr2_2 : ℤ := 22394016587750967691018183065281800
private def Pr2_2z : Matrix (Fin 5) (Fin 5) ℤ := !![
    348108146208004823526292302138850, 0, -192504577488479910236276180500000,
    361942961397784453575996932735100, 187428134414215926701294487088800;
    0, 192504577488479910236276180500000, 0, 419536541754313826016568856905000,
    -26415012878332144174991438420000;
    -192504577488479910236276180500000, 0, 358414953748485536563256769000000,
    -79883234868170131887933453400000, -247833753147652022851385125600000;
    361942961397784453575996932735100, 419536541754313826016568856905000,
    -79883234868170131887933453400000, 1462283230698116187602766676594939,
    67799101258566811170147257957524;
    187428134414215926701294487088800, -26415012878332144174991438420000,
    -247833753147652022851385125600000, 67799101258566811170147257957524,
    201396396805058240498026906836784]

private def cDG2_z : Fin 4 → ℤ := ![-560000, 9500000, 5860000, 1000000]
private def cNG2_z : Fin 3 → ℤ := ![-8410000, -25610000, -7180000]
private def QG2_z : Matrix (Fin 3) (Fin 1) (Fin 3 → ℤ) :=
  Matrix.of fun i _ ↦ match i with
    | 0 => ![0, 0, 10000]
    | 1 => ![0, 10000, 0]
    | 2 => ![10000, 0, 0]

private def cDK2_z : Fin 4 → ℤ := ![172346, -166900, -1340000, 1000000]
private def cNK2_z : Fin 3 → ℤ := ![1838122, -19877300, 82290000]
private def QK2_z : Matrix (Fin 3) (Fin 1) (Fin 3 → ℤ) :=
  Matrix.of fun i _ ↦ match i with
    | 0 => ![-23902, 5700, 190000]
    | 1 => ![18632, -68400, 40000]
    | 2 => ![-20276, -40000, 40000]

private def cDKr2_z : Fin 3 → ℤ := ![-5069, -10000, 10000]
private def cNKr2_z : Fin 2 → ℤ := ![39565, 885700]
private def QKr2_z : Matrix (Fin 2) (Fin 1) (Fin 2 → ℤ) :=
  Matrix.of fun i _ ↦ match i with
    | 0 => ![703, 1900]
    | 1 => ![-548, 400]

private def c_pcl2_z : Fin 7 → ℤ := ![
  290361501, 2649065571, 10683935948, 27757954300, 36945610000, 22600000000, 5000000000]
private def c_pclr2_z : Fin 6 → ℤ := ![
  12332113, 84128933, 198728394, 189848520, 97200000, 20000000]
private def c_wind_num_z : Fin 7 → ℤ := ![
  12332113, 133457385, 535244126, 984762096, 856594080, 408800000, 80000000]

/-- Plant state matrix `A₂` from `arxiv.tex` Section 7.2. -/
def ex72A : Matrix (Fin 3) (Fin 3) ℝ := matScaled 100 A2_z
/-- Plant input matrix `B₂` from `arxiv.tex` Section 7.2. -/
def ex72B : Matrix (Fin 3) (Fin 1) ℝ := matScaled 1 B2_z
/-- Plant output matrix `C₂` from `arxiv.tex` Section 7.2. -/
def ex72C : Matrix (Fin 1) (Fin 3) ℝ := matScaled 100 C2_z

/-- Unstable controller state matrix `A_{K,2}` from `arxiv.tex` Section 7.2. -/
def ex72AK : Matrix (Fin 3) (Fin 3) ℝ := matScaled 100 AK2_z
/-- Unstable controller input matrix `B_{K,2}` from `arxiv.tex` Section 7.2. -/
def ex72BK : Matrix (Fin 3) (Fin 1) ℝ := matScaled 100 BK2_z
/-- Unstable controller output matrix `C_{K,2}` from `arxiv.tex` Section 7.2. -/
def ex72CK : Matrix (Fin 1) (Fin 3) ℝ := matScaled 100 CK2_z

/-- Reduced unstable controller state matrix `A_{K,r,2}` from `arxiv.tex` Section 7.2. -/
def ex72AKr : Matrix (Fin 2) (Fin 2) ℝ := matScaled 100 AKr2_z
/-- Reduced unstable controller input matrix `B_{K,r,2}` from `arxiv.tex` Section 7.2. -/
def ex72BKr : Matrix (Fin 2) (Fin 1) ℝ := matScaled 100 BKr2_z
/-- Reduced unstable controller output matrix `C_{K,r,2}` from `arxiv.tex` Section 7.2. -/
def ex72CKr : Matrix (Fin 1) (Fin 2) ℝ := matScaled 100 CKr2_z

/-- Truncated unstable mode state matrix `A_{Δ,2}` from `arxiv.tex` Section 7.2. -/
def ex72Ad : Matrix (Fin 1) (Fin 1) ℝ := !![(34 / 100 : ℝ)]
/-- Truncated unstable mode input matrix `B_{Δ,2}` from `arxiv.tex` Section 7.2. -/
def ex72Bd : Matrix (Fin 1) (Fin 1) ℝ := !![(4 / 100 : ℝ)]
/-- Truncated unstable mode output matrix `C_{Δ,2}` from `arxiv.tex` Section 7.2. -/
def ex72Cd : Matrix (Fin 1) (Fin 1) ℝ := !![(-157 / 100 : ℝ)]

private lemma ex72_K_split :
    transferMatrix ex72AK ex72BK ex72CK =
      transferMatrix ex72AKr ex72BKr ex72CKr + transferMatrix ex72Ad ex72Bd ex72Cd := by
  have hA : ex72AK.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks ex72AKr 0 0 ex72Ad := by
    (ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, ex72AK, ex72AKr, ex72Ad, matScaled_def, AK2_z, AKr2_z]);
      norm_num
  have hB :
      ex72BK.reindex finSumFinEquiv.symm (Equiv.refl (Fin 1)) =
        Matrix.fromRows ex72BKr ex72Bd := by
    (ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, ex72BK, ex72BKr, ex72Bd, matScaled_def, BK2_z, BKr2_z]);
      norm_num
  have hC :
      ex72CK.reindex (Equiv.refl (Fin 1)) finSumFinEquiv.symm =
        Matrix.fromCols ex72CKr ex72Cd := by
    (ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, ex72CK, ex72CKr, ex72Cd, matScaled_def, CK2_z, CKr2_z]);
      norm_num
  rw [← transferMatrix_reindex_eq (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)
      ex72AK ex72BK ex72CK, hA, hB, hC]
  exact transferMatrix_fromBlocks_diag ex72AKr ex72Ad ex72BKr ex72Bd ex72CKr ex72Cd

private lemma rhpRootCount_X_sub_C (a : ℝ) :
    rhpRootCount (Polynomial.X - Polynomial.C a) = if 0 < a then 1 else 0 := by
  rw [rhpRootCount_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.roots_X_sub_C, Multiset.filter_singleton, Complex.ofRealHom_eq_coe,
    Complex.ofReal_re]
  split_ifs <;> simp

private lemma firstOrder_lInf_l2_of_pos_pole {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    let F := transferMatrix !![a] !![b] !![c]
    HasNoImagPole F ∧ lInfNorm F = |b * c| / a ∧ l2Norm F ^ 2 = (b * c) ^ 2 / (2 * a) := by
  intro F
  let F_ref := transferMatrix !![-a] !![b] !![c]
  have href := firstOrder_hInfNorm_eq ha b c
  have href2 := firstOrder_h2Norm_sq_eq ha b c
  have hF_im : HasNoImagPole F := fun i j ω h0 ↦ by
    rw [Unique.eq_default i, Unique.eq_default j] at h0
    have hdvd : (F 0 0).denom ∣ Polynomial.X - Polynomial.C a := by
      dsimp only [F]
      rw [firstOrder_transfer_entry]
      exact (RatFunc.denom_dvd (Polynomial.X_sub_C_ne_zero a)).2 ⟨Polynomial.C (b * c), rfl⟩
    have hev := evalEntry_denom_dvd (s := Complex.I * ω) hdvd fun h1 ↦ by
      have hre := congrArg Complex.re h1
      simp at hre
      linarith
    exact hev h0
  have hpt : ∀ ω : ℝ, ‖evalEntry (F 0 0) (Complex.I * ω)‖ =
      ‖evalEntry (F_ref 0 0) (Complex.I * ω)‖ := fun ω ↦ by
    have hne1 : Complex.I * (ω : ℂ) ≠ (a : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_self] at hre
      linarith
    have hne2 : Complex.I * (ω : ℂ) ≠ ((-a : ℝ) : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h
      simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_self, Complex.ofReal_re] at hre
      linarith
    change ‖evalEntry (transferMatrix !![a] !![b] !![c] 0 0) (Complex.I * ω)‖ =
      ‖evalEntry (transferMatrix !![-a] !![b] !![c] 0 0) (Complex.I * ω)‖
    rw [evalEntry_firstOrder hne1, evalEntry_firstOrder hne2, norm_div, norm_div]
    congr 1
    have hconj :
        star (Complex.I * (ω : ℂ) - (a : ℂ)) = -(Complex.I * (ω : ℂ) - ((-a : ℝ) : ℂ)) := by
      simp; ring
    calc ‖Complex.I * (ω : ℂ) - (a : ℂ)‖
        = ‖star (Complex.I * (ω : ℂ) - (a : ℂ))‖ := (norm_star _).symm
      _ = ‖-(Complex.I * (ω : ℂ) - ((-a : ℝ) : ℂ))‖ := by rw [hconj]
      _ = ‖Complex.I * (ω : ℂ) - ((-a : ℝ) : ℂ)‖ := norm_neg _
  have hlinf : lInfNorm F = lInfNorm F_ref := by
    have heq : (fun ω : ℝ ↦ matrixOpNorm (evalTransfer F (Complex.I * ω))) =
        fun ω : ℝ ↦ matrixOpNorm (evalTransfer F_ref (Complex.I * ω)) := funext fun ω ↦ by
      rw [siso_matrixOpNorm_eq_norm, siso_matrixOpNorm_eq_norm, evalTransfer_apply,
        evalTransfer_apply]
      exact hpt ω
    rw [lInfNorm_def, lInfNorm_def, heq]
  have hl2 : l2Norm F ^ 2 = h2Norm F_ref ^ 2 := by
    have hfrob : ∀ ω : ℝ,
        matrixFrobNormSq (evalTransfer F (Complex.I * ω)) =
          matrixFrobNormSq (evalTransfer F_ref (Complex.I * ω)) := fun ω ↦ by
      simp only [matrixFrobNormSq_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, evalTransfer_apply, hpt ω]
    have hsq : l2NormSq F = l2NormSq F_ref := by
      rw [l2NormSq_def, l2NormSq_def]
      simp_rw [hfrob]
    rw [l2Norm_def, show h2Norm F_ref = Real.sqrt (l2NormSq F_ref) from l2Norm_def F_ref,
      Real.sq_sqrt (l2NormSq_nonneg _), Real.sq_sqrt (l2NormSq_nonneg _), hsq]
  exact ⟨hF_im, hlinf.trans href.2, hl2.trans href2⟩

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

/-- Minimality of `(G₂, K₂)`, modal decomposition `K₂ = K_{r,2} + Δ₂`, RHP pole counts
(`n_p(K₂) = 2`, `n_p(K_{r,2}) = 1`), and Algorithm 3 mode importance ranking (`Δ₂` has smallest
importance `157/850`). -/
theorem example72_minimality_and_modal_ranking :
    ex72A.IsControllable ex72B ∧ ex72A.IsObservable ex72C ∧
    ex72AK.IsControllable ex72BK ∧ ex72AK.IsObservable ex72CK ∧
    ex72AKr.IsControllable ex72BKr ∧ ex72AKr.IsObservable ex72CKr ∧
    IsInternallyStabilizing ex72A ex72B ex72C ex72AK ex72BK ex72CK ∧
    transferMatrix ex72AK ex72BK ex72CK =
      transferMatrix ex72AKr ex72BKr ex72CKr + transferMatrix ex72Ad ex72Bd ex72Cd ∧
    rhpRootCount ex72AK.charpoly = 2 ∧ rhpRootCount ex72AKr.charpoly = 1 ∧
    HasNoImagPole (transferMatrix ex72Ad ex72Bd ex72Cd) ∧
    lInfNorm (transferMatrix ex72Ad ex72Bd ex72Cd) = 157 / 850 ∧
    l2Norm (transferMatrix ex72Ad ex72Bd ex72Cd) ^ 2 = (157 / 2500) ^ 2 / (68 / 100) ∧
    modalModeImportance 1 (34 / 100 : ℂ) !![(4 / 100 : ℂ)] !![(-157 / 100 : ℂ)] <
      modalModeImportance 1 (137 / 100 : ℂ) !![(19 / 100 : ℂ)] !![(379 / 100 : ℂ)] ∧
    modalModeImportance 1 (34 / 100 : ℂ) !![(4 / 100 : ℂ)] !![(-157 / 100 : ℂ)] <
      modalModeImportance 1 (-37 / 100 : ℂ) !![(4 / 100 : ℂ)] !![(414 / 100 : ℂ)] := by
  have hG_c := isControllable_of_int_det3 (kA := 100) (kB := 1) (by decide) (by decide)
    A2_z B2_z (by decide)
  have hG_o := isObservable_of_int_det3 (kA := 100) (kC := 100) (by decide) (by decide)
    A2_z C2_z (by decide)
  have hK_c := isControllable_of_int_det3 (kA := 100) (kB := 100) (by decide) (by decide)
    AK2_z BK2_z (by decide)
  have hK_o := isObservable_of_int_det3 (kA := 100) (kC := 100) (by decide) (by decide)
    AK2_z CK2_z (by decide)
  have hKr_c := isControllable_of_int_det2 (kA := 100) (kB := 100) (by decide) (by decide)
    AKr2_z BKr2_z (by decide)
  have hKr_o := isObservable_of_int_det2 (kA := 100) (kC := 100) (by decide) (by decide)
    AKr2_z CKr2_z (by decide)
  have hstab := isHurwitzStable_closedLoopA_of_int_lyapunov (kM := 10000) (kA := 100) (kB := 1)
    (kC := 100) (kAK := 100) (kBK := 100) (kCK := 100) (kL := 128) (kS := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) A2_z B2_z C2_z
    AK2_z BK2_z CK2_z cert_Acl2_Mz cert_Acl2_Lz cert_Acl2_dz cert_Acl2_Sz (by decide) (by decide)
  have hAK_diag : ex72AK = Matrix.diagonal ![137 / 100, -37 / 100, 34 / 100] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex72AK, matScaled_def, AK2_z] <;> norm_num
  have hAKr_diag : ex72AKr = Matrix.diagonal ![137 / 100, -37 / 100] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex72AKr, matScaled_def, AKr2_z] <;> norm_num
  have hrhp_K : rhpRootCount ex72AK.charpoly = 2 := by
    rw [hAK_diag, Matrix.charpoly_diagonal, Fin.prod_univ_three]
    rw [rhpRootCount_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
        (Polynomial.X_sub_C_ne_zero _),
      rhpRootCount_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Matrix.cons_val_two,
      rhpRootCount_X_sub_C]
    norm_num
  have hrhp_Kr : rhpRootCount ex72AKr.charpoly = 1 := by
    rw [hAKr_diag, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    rw [rhpRootCount_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Matrix.cons_val_fin_one,
      rhpRootCount_X_sub_C]
    norm_num
  have hd_norms := firstOrder_lInf_l2_of_pos_pole (a := 34 / 100) (by norm_num)
    (4 / 100) (-157 / 100)
  have hm2_imp : modalModeImportance 1 (34 / 100 : ℂ) !![(4 / 100 : ℂ)] !![(-157 / 100 : ℂ)] =
      157 / 850 := by
    have hre : ¬ (34 / 100 : ℂ).re < 0 := by norm_num
    rw [modalModeImportance_def, ite_eq_right_iff.mpr fun h ↦ absurd h hre]
    have hinv : (Matrix.upperJordanBlock 1 (34 / 100 : ℂ))⁻¹ = !![(100 / 34 : ℂ)] := by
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
  have hm0_imp : modalModeImportance 1 (137 / 100 : ℂ) !![(19 / 100 : ℂ)] !![(379 / 100 : ℂ)] =
      7201 / 13700 := by
    have hre : ¬ (137 / 100 : ℂ).re < 0 := by norm_num
    rw [modalModeImportance_def, ite_eq_right_iff.mpr fun h ↦ absurd h hre]
    have hinv : (Matrix.upperJordanBlock 1 (137 / 100 : ℂ))⁻¹ = !![(100 / 137 : ℂ)] := by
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
  have hm1_imp : modalModeImportance 1 (-37 / 100 : ℂ) !![(4 / 100 : ℂ)] !![(414 / 100 : ℂ)] =
      1656 / 3700 := by
    have hre : (-37 / 100 : ℂ).re < 0 := by norm_num
    rw [modalModeImportance_def, ite_eq_left_iff.mpr fun h ↦ absurd hre h]
    have hjb : Matrix.upperJordanBlock 1 (-37 / 100 : ℂ) = !![(-(37 / 100 : ℝ) : ℂ)] := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.upperJordanBlock_apply_diag, Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
    have hB_eq : !![(4 / 100 : ℂ)] = !![((4 / 100 : ℝ) : ℂ)] := by
      ext i j; simp
    have hC_eq : !![(414 / 100 : ℂ)] = !![((414 / 100 : ℝ) : ℂ)] := by
      ext i j; simp
    rw [hjb, hB_eq, hC_eq]
    rw [complexHInfNorm_firstOrder_eq (a := 37 / 100) (by norm_num) (4 / 100) (414 / 100)]
    norm_num
  refine ⟨hG_c, hG_o, hK_c, hK_o, hKr_c, hKr_o, hstab, ex72_K_split, hrhp_K, hrhp_Kr,
    hd_norms.1, ?_, ?_, ?_, ?_⟩
  · rw [show ex72Ad = !![(34 / 100 : ℝ)] from rfl, show ex72Bd = !![(4 / 100 : ℝ)] from rfl,
      show ex72Cd = !![(-157 / 100 : ℝ)] from rfl, hd_norms.2.1]
    norm_num
  · rw [show ex72Ad = !![(34 / 100 : ℝ)] from rfl, show ex72Bd = !![(4 / 100 : ℝ)] from rfl,
      show ex72Cd = !![(-157 / 100 : ℝ)] from rfl, hd_norms.2.2]
    norm_num
  · rw [hm2_imp, hm0_imp]; norm_num
  · rw [hm2_imp, hm1_imp]; norm_num

end Example72Data

/-! ### 2. Nyquist Winding Criterion and Repaired Theorem 3 (`arxiv.tex` Section 7.2) -/

section Example72Theorem3

private lemma ex72_Kr_split :
    transferMatrix ex72AKr ex72BKr ex72CKr =
      transferMatrix !![(137 / 100 : ℝ)] !![(19 / 100 : ℝ)] !![(379 / 100 : ℝ)] +
        transferMatrix !![-(37 / 100 : ℝ)] !![(4 / 100 : ℝ)] !![(414 / 100 : ℝ)] := by
  have hA : ex72AKr.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks !![(137 / 100 : ℝ)] 0 0 !![-(37 / 100 : ℝ)] := by
    (ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, ex72AKr, matScaled_def, AKr2_z]) <;> norm_num
  have hB : ex72BKr.reindex finSumFinEquiv.symm (Equiv.refl (Fin 1)) =
      Matrix.fromRows !![(19 / 100 : ℝ)] !![(4 / 100 : ℝ)] := by
    (ext (i | i) j <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, ex72BKr, matScaled_def, BKr2_z]) <;> norm_num
  have hC : ex72CKr.reindex (Equiv.refl (Fin 1)) finSumFinEquiv.symm =
      Matrix.fromCols !![(379 / 100 : ℝ)] !![(414 / 100 : ℝ)] := by
    (ext i (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv, ex72CKr, matScaled_def, CKr2_z]) <;> norm_num
  rw [← transferMatrix_reindex_eq (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2)
      ex72AKr ex72BKr ex72CKr, hA, hB, hC]
  exact transferMatrix_fromBlocks_diag _ _ _ _ _ _

private lemma windingNumber_comp_circleMap_div {f g : ℂ → ℂ}
    (hf_an : ∀ w ∈ sphere (0 : ℂ) 1, AnalyticAt ℂ f w)
    (hg_an : ∀ w ∈ sphere (0 : ℂ) 1, AnalyticAt ℂ g w)
    (hf_ne : ∀ w ∈ sphere (0 : ℂ) 1, f w ≠ 0)
    (hg_ne : ∀ w ∈ sphere (0 : ℂ) 1, g w ≠ 0) :
    TauCeti.Contour.windingNumber ((fun w ↦ f w / g w) ∘ circleMap 0 1) 0 (2 * Real.pi) 0 =
      TauCeti.Contour.windingNumber (f ∘ circleMap 0 1) 0 (2 * Real.pi) 0 -
        TauCeti.Contour.windingNumber (g ∘ circleMap 0 1) 0 (2 * Real.pi) 0 := by
  have hdiv_an : ∀ w ∈ sphere (0 : ℂ) 1, AnalyticAt ℂ (fun z ↦ f z / g z) w :=
    fun w hw ↦ (hf_an w hw).div (hg_an w hw) (hg_ne w hw)
  have hdiv_ne : ∀ w ∈ sphere (0 : ℂ) 1, f w / g w ≠ 0 :=
    fun w hw ↦ div_ne_zero (hf_ne w hw) (hg_ne w hw)
  have hmul : ((fun w ↦ (f w / g w) * g w) ∘ circleMap 0 1) = (f ∘ circleMap 0 1) := by
    ext t
    exact div_mul_cancel₀ _ (hg_ne _ (circleMap_mem_sphere 0 zero_le_one t))
  have hadd := windingNumber_comp_circleMap_mul hdiv_an hg_an hdiv_ne hg_ne
  rw [hmul] at hadd
  exact eq_sub_iff_add_eq.mpr hadd.symm

private lemma siso_inv_apply_zero (M : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  by_cases h0 : M 0 0 = 0
  · have hM : M = 0 := Matrix.ext fun i j ↦ by rw [Fin.eq_zero i, Fin.eq_zero j]; exact h0
    simp [hM]
  · have hmul : M * Matrix.of (fun _ _ : Fin 1 ↦ (M 0 0)⁻¹) = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fintype.sum_unique]
      simp [mul_inv_cancel₀ h0]
    rw [Matrix.inv_eq_right_inv hmul]; rfl

private lemma one_sub_X2_Kr2_sub_K2_eq :
    let G := transferMatrix ex72A ex72B ex72C
    let K := transferMatrix ex72AK ex72BK ex72CK
    let K_r := transferMatrix ex72AKr ex72BKr ex72CKr
    let X := (1 - G * K)⁻¹ * G
    (1 - (X * (K_r - K)) 0 0) =
      algebraMap ℝ[X] (RatFunc ℝ)
          (Polynomial.C 5 * (Polynomial.C 50 * Polynomial.X - Polynomial.C 17) *
            intPoly c_wind_num_z) /
        algebraMap ℝ[X] (RatFunc ℝ) ((Polynomial.C 4 * Polynomial.X + 1) * intPoly c_pcl2_z) := by
  intro G K K_r X
  have hG_rat := transferMatrix_siso_eq_div_of_intPoly (kM := 100) (kB := 1) (kC := 100)
    (by decide) (by decide) (by decide) A2_z B2_z C2_z cDG2_z cNG2_z QG2_z
    (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)) (by decide)
  have hK_rat := transferMatrix_siso_eq_div_of_intPoly (kM := 100) (kB := 100) (kC := 100)
    (by decide) (by decide) (by decide) AK2_z BK2_z CK2_z cDK2_z cNK2_z QK2_z
    (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide)) (by decide)
  have hKr_rat := transferMatrix_siso_eq_div_of_intPoly (kM := 100) (kB := 100) (kC := 100)
    (by decide) (by decide) (by decide) AKr2_z BKr2_z CKr2_z cDKr2_z cNKr2_z QKr2_z
    (intPoly_ne_zero_of_exists (2 : Fin 3) (by decide)) (by decide)
  set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  have hC_int (z : ℤ) : φ (Polynomial.C (z : ℝ)) = (z : RatFunc ℝ) := by
    dsimp only [φ]
    rw [map_intCast (Polynomial.C : ℝ →+* ℝ[X]), map_intCast]
  have hC_ofNat (n : ℕ) [n.AtLeastTwo] :
      φ (Polynomial.C (OfNat.ofNat n : ℝ)) = (OfNat.ofNat n : RatFunc ℝ) := by
    dsimp only [φ]
    change algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C ((n : ℕ) : ℝ)) = ((n : ℕ) : RatFunc ℝ)
    rw [map_natCast (Polynomial.C : ℝ →+* ℝ[X]), map_natCast]
  have hDG2_ne : φ (intPoly cDG2_z) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide))
  have hDK2_ne : φ (intPoly cDK2_z) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (3 : Fin 4) (by decide))
  have hDKr2_ne : φ (intPoly cDKr2_z) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (2 : Fin 3) (by decide))
  have hpcl2_ne : φ (intPoly c_pcl2_z) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (intPoly_ne_zero_of_exists (6 : Fin 7) (by decide))
  have h4x1_ne : φ (Polynomial.C 4 * Polynomial.X + 1) ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero fun h0 ↦ ?_
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
    simp at hc
  have hG0 : G 0 0 = φ (intPoly cNG2_z) / φ (intPoly cDG2_z) := by
    change transferMatrix (matScaled 100 A2_z) (matScaled 1 B2_z) (matScaled 100 C2_z) 0 0 = _
    rw [hG_rat, map_mul, map_mul, hC_int 100, hC_int (1 * 100)]
    norm_num
    rw [mul_div_mul_left _ _ (by norm_num)]
  have hK0 : K 0 0 = φ (intPoly cNK2_z) / ((100 : RatFunc ℝ) * φ (intPoly cDK2_z)) := by
    change transferMatrix (matScaled 100 AK2_z) (matScaled 100 BK2_z)
      (matScaled 100 CK2_z) 0 0 = _
    rw [hK_rat, map_mul, map_mul, hC_int 100, hC_int (100 * 100)]
    push_cast
    field_simp
    ring
  have hKr0 : K_r 0 0 = φ (intPoly cNKr2_z) / ((100 : RatFunc ℝ) * φ (intPoly cDKr2_z)) := by
    change transferMatrix (matScaled 100 AKr2_z) (matScaled 100 BKr2_z)
      (matScaled 100 CKr2_z) 0 0 = _
    rw [hKr_rat, map_mul, map_mul, hC_int 100, hC_int (100 * 100)]
    push_cast
    field_simp
    ring
  have hp1 : Polynomial.C ((100 : ℤ) : ℝ) * intPoly cDG2_z * intPoly cDK2_z -
      intPoly cNG2_z * intPoly cNK2_z = Polynomial.C ((20000 : ℤ) : ℝ) * intPoly c_pcl2_z := by
    have hchk : checkPolyEqMulSubMulZ (fun i ↦ 100 * cDG2_z i) cDK2_z cNG2_z cNK2_z
        (fun i ↦ 20000 * c_pcl2_z i) = true := by decide
    have hid := intPoly_mul_sub_mul_eq _ cDK2_z cNG2_z cNK2_z _ hchk
    rwa [← C_mul_intPoly, ← C_mul_intPoly] at hid
  have hp2 : Polynomial.C ((100 : ℤ) : ℝ) * intPoly cDG2_z * intPoly cDKr2_z -
      intPoly cNG2_z * intPoly cNKr2_z = Polynomial.C ((50000 : ℤ) : ℝ) * intPoly c_pclr2_z := by
    have hchk : checkPolyEqMulSubMulZ (fun i ↦ 100 * cDG2_z i) cDKr2_z cNG2_z cNKr2_z
        (fun i ↦ 50000 * c_pclr2_z i) = true := by decide
    have hid := intPoly_mul_sub_mul_eq _ cDKr2_z cNG2_z cNKr2_z _ hchk
    rwa [← C_mul_intPoly, ← C_mul_intPoly] at hid
  have hp3 : (Polynomial.C 2 * (Polynomial.C 50 * Polynomial.X - Polynomial.C 17)) *
      intPoly cDKr2_z = intPoly cDK2_z := by
    have hchk : checkPolyEqMulZ ![-34, 100] cDKr2_z cDK2_z = true := by decide
    have hid := intPoly_mul_eq ![-34, 100] cDKr2_z cDK2_z hchk
    have heq : intPoly ![-34, 100] =
        Polynomial.C 2 * (Polynomial.C 50 * Polynomial.X - Polynomial.C 17) := by
      ext k; rcases k with _ | _ | k <;> simp [coeff_intPoly] <;> norm_num
    rwa [← heq]
  have hp4 : (Polynomial.C 4 * Polynomial.X + 1) * intPoly c_pclr2_z = intPoly c_wind_num_z := by
    have hchk : checkPolyEqMulZ ![1, 4] c_pclr2_z c_wind_num_z = true := by decide
    have hid := intPoly_mul_eq ![1, 4] c_pclr2_z c_wind_num_z hchk
    have heq : intPoly ![1, 4] = Polynomial.C 4 * Polynomial.X + 1 := by
      ext k
      rcases k with _ | _ | k
      · simp [coeff_intPoly]
      · simp [coeff_intPoly, Polynomial.coeff_one]
      · simp [coeff_intPoly, Polynomial.coeff_one]
    rwa [← heq]
  have h1GK_ne : (1 : RatFunc ℝ) - G 0 0 * K 0 0 ≠ 0 := by
    have h1 := (isUnit_one_sub_feedback (isStrictlyProper_transferMatrix ex72A ex72B ex72C)
      (isStrictlyProper_transferMatrix ex72AK ex72BK ex72CK).isProper).1
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h1
    rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq,
      siso_mul_default G K] at hdet
    exact isUnit_iff_ne_zero.mp hdet
  have hfac : 1 - (X * (K_r - K)) 0 0 = (1 - G 0 0 * K_r 0 0) / (1 - G 0 0 * K 0 0) := by
    change 1 - (X * (K_r - K)) default default = _
    rw [siso_mul_default X (K_r - K)]
    change 1 - X 0 0 * (K_r - K) 0 0 = _
    rw [Matrix.sub_apply]
    have hX0 : X 0 0 = (1 - G 0 0 * K 0 0)⁻¹ * G 0 0 := by
      change ((1 - G * K)⁻¹ * G) default default = _
      rw [siso_mul_default (1 - G * K)⁻¹ G]
      change (1 - G * K)⁻¹ 0 0 * G 0 0 = _
      rw [siso_inv_apply_zero (1 - G * K), Matrix.sub_apply, Matrix.one_apply_eq]
      change (1 - (G * K) default default)⁻¹ * G 0 0 = _
      rw [siso_mul_default G K]
      rfl
    rw [hX0]
    field_simp [h1GK_ne]
    ring
  rw [hfac, hG0, hK0, hKr0]
  have hsub1 : (1 : RatFunc ℝ) -
      (φ (intPoly cNG2_z) / φ (intPoly cDG2_z)) *
        (φ (intPoly cNKr2_z) / (100 * φ (intPoly cDKr2_z))) =
      ((50000 : RatFunc ℝ) * φ (intPoly c_pclr2_z)) /
        (100 * φ (intPoly cDG2_z) * φ (intPoly cDKr2_z)) := by
    have hm := congrArg φ hp2
    simp only [map_sub, map_mul, hC_int] at hm
    push_cast at hm
    have hden1 : φ (intPoly cDG2_z) * ((100 : RatFunc ℝ) * φ (intPoly cDKr2_z)) ≠ 0 :=
      mul_ne_zero hDG2_ne (mul_ne_zero (by norm_num) hDKr2_ne)
    have hden2 : (100 : RatFunc ℝ) * φ (intPoly cDG2_z) * φ (intPoly cDKr2_z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hDG2_ne) hDKr2_ne
    rw [div_mul_div_comm, one_sub_div hden1, div_eq_div_iff hden1 hden2]
    linear_combination (100 * φ (intPoly cDG2_z) * φ (intPoly cDKr2_z)) * hm
  have hsub2 : (1 : RatFunc ℝ) -
      (φ (intPoly cNG2_z) / φ (intPoly cDG2_z)) *
        (φ (intPoly cNK2_z) / (100 * φ (intPoly cDK2_z))) =
      ((20000 : RatFunc ℝ) * φ (intPoly c_pcl2_z)) /
        (100 * φ (intPoly cDG2_z) * φ (intPoly cDK2_z)) := by
    have hm := congrArg φ hp1
    simp only [map_sub, map_mul, hC_int] at hm
    push_cast at hm
    have hden1 : φ (intPoly cDG2_z) * ((100 : RatFunc ℝ) * φ (intPoly cDK2_z)) ≠ 0 :=
      mul_ne_zero hDG2_ne (mul_ne_zero (by norm_num) hDK2_ne)
    have hden2 : (100 : RatFunc ℝ) * φ (intPoly cDG2_z) * φ (intPoly cDK2_z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hDG2_ne) hDK2_ne
    rw [div_mul_div_comm, one_sub_div hden1, div_eq_div_iff hden1 hden2]
    linear_combination (100 * φ (intPoly cDG2_z) * φ (intPoly cDK2_z)) * hm
  rw [hsub1, hsub2]
  have hDK_rf : 2 * φ (Polynomial.C 50 * Polynomial.X - Polynomial.C 17) * φ (intPoly cDKr2_z) =
      φ (intPoly cDK2_z) := by
    have hm := congrArg φ hp3
    simp only [map_mul, hC_ofNat] at hm
    exact hm
  have hwn_rf : φ (Polynomial.C 4 * Polynomial.X + 1) * φ (intPoly c_pclr2_z) =
      φ (intPoly c_wind_num_z) := by
    have hm := congrArg φ hp4
    simp only [map_mul] at hm
    exact hm
  have hden_ne : φ ((Polynomial.C 4 * Polynomial.X + 1) * intPoly c_pcl2_z) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero h4x1_ne hpcl2_ne
  rw [div_div_div_eq]
  field_simp [hDG2_ne, hDKr2_ne, hDK2_ne, hpcl2_ne, h4x1_ne]
  have hr_num : φ ((Polynomial.C 5 * (Polynomial.C 50 * Polynomial.X - Polynomial.C 17) *
        intPoly c_wind_num_z)) =
      5 * φ (Polynomial.C 50 * Polynomial.X - Polynomial.C 17) *
        (φ (Polynomial.C 4 * Polynomial.X + 1) * φ (intPoly c_pclr2_z)) := by
    rw [map_mul, map_mul, hC_ofNat 5, hwn_rf]
  rw [map_mul, hr_num, ← hDK_rf]
  ring

/-- Full Section 7.2 instantiation of repaired Theorem 3
(`theorem_modal_truncation_SISO_of_real_modal_split`) via the Cayley–Nyquist winding criterion
`W(1 + X₂ Δ₂) = 1 = 2 - 1` (without assuming `A_clr2` is Hurwitz a priori). -/
theorem example72_repaired_theorem3_winding :
    let G := transferMatrix ex72A ex72B ex72C
    let K := transferMatrix ex72AK ex72BK ex72CK
    let K_r := transferMatrix ex72AKr ex72BKr ex72CKr
    let X := (1 - G * K)⁻¹ * G
    let Δ := K - K_r
    IsInternallyStabilizing ex72A ex72B ex72C ex72AKr ex72BKr ex72CKr ∧
      lqgCost G K_r ≤
        lInfNorm (1 + X * Δ)⁻¹ ^ 2 * (lqgCost G K + lqgModalS1 G K K_r + lqgModalS2 G K K_r) := by
  intro G K K_r X Δ
  have hex := example72_minimality_and_modal_ranking
  have hstab := hex.2.2.2.2.2.2.1
  have hKr_c := hex.2.2.2.2.1
  have hKr_o := hex.2.2.2.2.2.1
  have hd_im := hex.2.2.2.2.2.2.2.2.2.2.1
  have hKr_im : HasNoImagPole K_r := by
    rw [show K_r = transferMatrix ex72AKr ex72BKr ex72CKr from rfl, ex72_Kr_split]
    exact hasNoImagPole_add
      (firstOrder_lInf_l2_of_pos_pole (a := 137 / 100) (by norm_num) (19 / 100) (379 / 100)).1
      (memRH2_transferMatrix_of_isHurwitzStable !![-(37 / 100 : ℝ)] !![(4 / 100 : ℝ)]
        !![(414 / 100 : ℝ)] (firstOrder_isHurwitzStable (a := 37 / 100) (by norm_num))).memRL2.2
  have hX_im : HasNoImagPole X :=
    (closedLoop_blocks_memRH_of_memRHInf (isStrictlyProper_transferMatrix _ _ _)
      (isStrictlyProper_transferMatrix _ _ _)
      (lemma_stability_frequency_forward hstab).2).1.memRHInf.memRLInf.2
  have hKrK_eq : K_r - K = -transferMatrix ex72Ad ex72Bd ex72Cd := by
    dsimp only [K_r, K]
    rw [ex72_K_split]; abel
  have hXΔ_im : HasNoImagPole (X * (K_r - K)) := by
    rw [hKrK_eq, Matrix.mul_neg]
    exact fun i j ω h0 ↦ by
      rw [Matrix.neg_apply, denomPolyℂ_neg] at h0
      exact hasNoImagPole_mul hX_im hd_im i j ω h0
  have hre_pos : ∀ ω : ℝ,
      0 < (((intPoly c_wind_num_z).map Complex.ofRealHom).eval (Complex.I * ω) *
        star (((intPoly c_pcl2_z).map Complex.ofRealHom).eval (Complex.I * ω))).re :=
    re_intPoly_mul_conj_eval_imag_pos (by decide) (by decide) c_wind_num_z c_pcl2_z (by decide)
  have hwnum_im : ∀ ω : ℝ,
      ((intPoly c_wind_num_z).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := fun ω h0 ↦ by
    have h := hre_pos ω
    rw [h0, zero_mul, Complex.zero_re] at h
    exact lt_irrefl 0 h
  have hpcl2_im : ∀ ω : ℝ,
      ((intPoly c_pcl2_z).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := fun ω h0 ↦ by
    have h := hre_pos ω
    rw [h0, star_zero, mul_zero, Complex.zero_re] at h
    exact lt_irrefl 0 h
  have hfac_w : (Polynomial.C 4 * Polynomial.X + 1) * intPoly c_pclr2_z = intPoly c_wind_num_z := by
    have hchk : checkPolyEqMulZ ![1, 4] c_pclr2_z c_wind_num_z = true := by decide
    have hid := intPoly_mul_eq ![1, 4] c_pclr2_z c_wind_num_z hchk
    have heq : intPoly ![1, 4] = Polynomial.C 4 * Polynomial.X + 1 := by
      ext k
      rcases k with _ | _ | k
      · simp [coeff_intPoly]
      · simp [coeff_intPoly, Polynomial.coeff_one]
      · simp [coeff_intPoly, Polynomial.coeff_one]
    rwa [← heq]
  have hpclr2_im : ∀ ω : ℝ,
      ((intPoly c_pclr2_z).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := fun ω h0 ↦ by
    apply hwnum_im ω
    rw [← hfac_w, Polynomial.map_mul, Polynomial.eval_mul, h0, mul_zero]
  have h50x_im : ∀ ω : ℝ,
      ((Polynomial.C (50 : ℝ) * Polynomial.X - Polynomial.C 17).map Complex.ofRealHom).eval
        (Complex.I * ω) ≠ 0 := fun ω h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
  have h4x_im : ∀ ω : ℝ,
      ((Polynomial.C (4 : ℝ) * Polynomial.X + 1).map Complex.ofRealHom).eval
        (Complex.I * ω) ≠ 0 := fun ω h0 ↦ by
    have hre := congrArg Complex.re h0
    simp at hre
  have hInv_eq : ((1 + X * Δ)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) 0 0 =
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly c_pcl2_z) /
        algebraMap ℝ[X] (RatFunc ℝ)
          (Polynomial.C 5 * (Polynomial.C 50 * Polynomial.X - Polynomial.C 17) *
            intPoly c_pclr2_z) := by
    have hplus : ((1 : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) + X * Δ) 0 0 =
        1 - (X * (K_r - K)) 0 0 := by
      have hneg : Δ = -(K_r - K) := by simp [Δ]
      rw [hneg, Matrix.mul_neg, ← sub_eq_add_neg]
      rfl
    have hinv_d : ((1 + X * Δ)⁻¹ : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) 0 0 =
        (1 - (X * (K_r - K)) 0 0)⁻¹ := by
      have hu := (isUnit_one_sub_and_isProper_inv_of_isStrictlyProper
        (isStrictlyProper_mul_isProper (isProper_mul_isStrictlyProper
          (isUnit_one_sub_feedback (isStrictlyProper_transferMatrix ex72A ex72B ex72C)
            (isStrictlyProper_transferMatrix ex72AK ex72BK ex72CK).isProper).2.1
          (isStrictlyProper_transferMatrix ex72A ex72B ex72C))
          (isStrictlyProper_sub (isStrictlyProper_transferMatrix ex72AKr ex72BKr ex72CKr)
            (isStrictlyProper_transferMatrix ex72AK ex72BK ex72CK)).isProper)).1
      have heq_m : (1 : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) + X * Δ = 1 - X * (K_r - K) := by
        have hneg : Δ = -(K_r - K) := by simp [Δ]
        rw [hneg, Matrix.mul_neg, ← sub_eq_add_neg]
      rw [heq_m, Matrix.inv_def, Ring.inverse_eq_inv]
      have hadj : (1 - X * (K_r - K)).adjugate = 1 := by
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.adjugate_fin_one]
      have hdet : (1 - X * (K_r - K)).det = 1 - (X * (K_r - K)) 0 0 := by
        rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq]; rfl
      rw [hadj, hdet, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hinv_d, one_sub_X2_Kr2_sub_K2_eq]
    have hwn_rf : algebraMap ℝ[X] (RatFunc ℝ) (intPoly c_wind_num_z) =
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 4 * Polynomial.X + 1) *
          algebraMap ℝ[X] (RatFunc ℝ) (intPoly c_pclr2_z) := by
      rw [← hfac_w, map_mul]
    rw [inv_div]
    simp only [map_mul, hwn_rf]
    have h4x1_ne : algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C 4 * Polynomial.X + 1) ≠ 0 := by
      refine RatFunc.algebraMap_ne_zero fun h0 ↦ ?_
      have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
      simp at hc
    field_simp [h4x1_ne]
  have hden_ne0 :
      Polynomial.C (5 : ℝ) * (Polynomial.C 50 * Polynomial.X - Polynomial.C 17) *
        intPoly c_pclr2_z ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (Complex.I * 0))
      (congrArg (Polynomial.map Complex.ofRealHom) h0)
    simp only [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_zero, Polynomial.eval_zero,
      mul_eq_zero] at hev
    rcases hev with (h5 | h50) | hp
    · simp at h5
    · exact h50x_im 0 h50
    · exact hpclr2_im 0 hp
  have hdeg_pcl2 : (intPoly c_pcl2_z).natDegree = 6 := by
    refine le_antisymm (Nat.lt_succ_iff.mp (natDegree_intPoly_lt (by decide) c_pcl2_z)) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_intPoly]
    norm_num [c_pcl2_z]
  have hdeg_pclr2 : (intPoly c_pclr2_z).natDegree = 5 := by
    refine le_antisymm (Nat.lt_succ_iff.mp (natDegree_intPoly_lt (by decide) c_pclr2_z)) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_intPoly]
    norm_num [c_pclr2_z]
  have hdeg_50x : (Polynomial.C (50 : ℝ) * Polynomial.X - Polynomial.C 17).natDegree = 1 := by
    have h1 : (Polynomial.C (50 : ℝ) * Polynomial.X - Polynomial.C 17) =
        Polynomial.C 50 * (Polynomial.X - Polynomial.C (17 / 50)) := by
      simp only [mul_sub, ← Polynomial.C_mul]; norm_num
    rw [h1, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_sub_C]
  have hdeg_4x : (Polynomial.C (4 : ℝ) * Polynomial.X + 1).natDegree = 1 := by
    have h1 : (Polynomial.C (4 : ℝ) * Polynomial.X + 1) =
        Polynomial.C 4 * (Polynomial.X - Polynomial.C (-1 / 4)) := by
      simp only [mul_sub, ← Polynomial.C_mul]; norm_num
    rw [h1, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_sub_C]
  have hdeg_den : (Polynomial.C (5 : ℝ) * (Polynomial.C 50 * Polynomial.X - Polynomial.C 17) *
      intPoly c_pclr2_z).natDegree = 6 := by
    have hpclr2_ne : intPoly c_pclr2_z ≠ 0 := intPoly_ne_zero_of_exists (5 : Fin 6) (by decide)
    have h50_ne : Polynomial.C (50 : ℝ) * Polynomial.X - Polynomial.C 17 ≠ 0 := fun h0 ↦ by
      rw [h0] at hdeg_50x; norm_num at hdeg_50x
    rw [mul_assoc, Polynomial.natDegree_C_mul (by norm_num),
      Polynomial.natDegree_mul h50_ne hpclr2_ne, hdeg_50x, hdeg_pclr2]
  have hdeg_inv : (intPoly c_pcl2_z).degree ≤
      (Polynomial.C (5 : ℝ) * (Polynomial.C 50 * Polynomial.X - Polynomial.C 17) *
        intPoly c_pclr2_z).degree := by
    rw [Polynomial.degree_eq_natDegree (intPoly_ne_zero_of_exists (6 : Fin 7) (by decide)),
      Polynomial.degree_eq_natDegree hden_ne0, hdeg_pcl2, hdeg_den]
  have hInv_rlinf : MemRLInf (1 + X * Δ)⁻¹ :=
    memRLInf_siso_of_rat_div hden_ne0 hInv_eq hdeg_inv fun ω ↦ by
      simp only [Polynomial.map_mul, Polynomial.eval_mul, mul_ne_zero_iff]
      refine ⟨⟨by simp, h50x_im ω⟩, hpclr2_im ω⟩
  -- Nyquist winding computation via Cayley factorization and `windingNumber_eq_zero_of_pos_re`:
  let P50 : ℂ[X] := Polynomial.X - Polynomial.C (17 / 50 : ℂ)
  let P4 : ℂ[X] := Polynomial.X - Polynomial.C (-1 / 4 : ℂ)
  let Pwn : ℂ[X] := (intPoly c_wind_num_z).map Complex.ofRealHom
  let Ppcl : ℂ[X] := (intPoly c_pcl2_z).map Complex.ofRealHom
  have hdeg_Pwn : Pwn.natDegree = 6 := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]
    refine le_antisymm (Nat.lt_succ_iff.mp (natDegree_intPoly_lt (by decide) c_wind_num_z)) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_intPoly]; norm_num [c_wind_num_z]
  have hdeg_Ppcl : Ppcl.natDegree = 6 := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective]; exact hdeg_pcl2
  have hlc_Pwn : Pwn.leadingCoeff = (80000000 : ℂ) := by
    rw [Polynomial.leadingCoeff, hdeg_Pwn, Polynomial.coeff_map, coeff_intPoly]
    norm_num [c_wind_num_z]
  have hlc_Ppcl : Ppcl.leadingCoeff = (5000000000 : ℂ) := by
    rw [Polynomial.leadingCoeff, hdeg_Ppcl, Polynomial.coeff_map, coeff_intPoly]
    norm_num [c_pcl2_z]
  have hP50_sph : ∀ w ∈ sphere (0 : ℂ) 1, (cayleyPoly P50).eval w ≠ 0 := fun w hw ↦
    cayleyPoly_ne_zero_of_sphere (Polynomial.X_sub_C_ne_zero _) (fun ω h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre) hw
  have hP4_sph : ∀ w ∈ sphere (0 : ℂ) 1, (cayleyPoly P4).eval w ≠ 0 := fun w hw ↦
    cayleyPoly_ne_zero_of_sphere (Polynomial.X_sub_C_ne_zero _) (fun ω h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre) hw
  have hPwn_sph : ∀ w ∈ sphere (0 : ℂ) 1, (cayleyPoly Pwn).eval w ≠ 0 := fun w hw ↦
    cayleyPoly_ne_zero_of_sphere (Polynomial.map_ne_zero (intPoly_ne_zero_of_exists (6 : Fin 7)
      (by decide))) hwnum_im hw
  have hPpcl_sph : ∀ w ∈ sphere (0 : ℂ) 1, (cayleyPoly Ppcl).eval w ≠ 0 := fun w hw ↦
    cayleyPoly_ne_zero_of_sphere (Polynomial.map_ne_zero (intPoly_ne_zero_of_exists (6 : Fin 7)
      (by decide))) hpcl2_im hw
  have hG_sp := isStrictlyProper_transferMatrix ex72A ex72B ex72C
  have hK_sp := isStrictlyProper_transferMatrix ex72AK ex72BK ex72CK
  have hKr_sp := isStrictlyProper_transferMatrix ex72AKr ex72BKr ex72CKr
  have h1GK := isUnit_one_sub_feedback hG_sp hK_sp.isProper
  have hF_sp : IsStrictlyProper (X * (K_r - K)) :=
    isStrictlyProper_mul_isProper (isProper_mul_isStrictlyProper h1GK.2.1 hG_sp)
      (isStrictlyProper_sub hKr_sp hK_sp).isProper
  have hcay_eq : ∀ w ∈ sphere (0 : ℂ) 1,
      1 - cayleyMatrix (X * (K_r - K)) w default default =
        ((125 / 2 : ℂ) * ((cayleyPoly P50).eval w / (cayleyPoly P4).eval w)) *
          ((cayleyPoly Pwn).eval w / (cayleyPoly Ppcl).eval w) := by
    intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      rw [cayleyMatrix_one_of_isStrictlyProper hF_sp, Matrix.zero_apply, sub_zero,
        cayleyPoly_eval_one, cayleyPoly_eval_one, cayleyPoly_eval_one, cayleyPoly_eval_one,
        (Polynomial.monic_X_sub_C _).leadingCoeff, (Polynomial.monic_X_sub_C _).leadingCoeff,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
        hdeg_Pwn, hdeg_Ppcl, hlc_Pwn, hlc_Ppcl]
      norm_num
    · rw [cayleyMatrix_eq_evalTransfer_of_sphere hF_sp hXΔ_im hw hw1, evalTransfer_apply]
      let s : ℂ := (1 + w) / (1 - w)
      have hre0 := re_cayley_eq_zero_of_mem_sphere hw hw1
      have hs_im : s = Complex.I * (s.im : ℂ) := by apply Complex.ext <;> simp [s, hre0]
      have h1_den : (denomPolyℂ (1 : RatFunc ℝ)).eval s ≠ 0 := by simp
      have hF_den : (denomPolyℂ ((X * (K_r - K)) 0 0)).eval s ≠ 0 := by
        rw [hs_im]; exact hXΔ_im 0 0 _
      have hev1 :
          1 - evalEntry ((X * (K_r - K)) 0 0) s = evalEntry (1 - (X * (K_r - K)) 0 0) s := by
        rw [evalEntry_sub h1_den hF_den, evalEntry_one]
      have hden_ev : (((Polynomial.C 4 * Polynomial.X + 1) * intPoly c_pcl2_z).map
          Complex.ofRealHom).eval s ≠ 0 := by
        rw [hs_im, Polynomial.map_mul, Polynomial.eval_mul]
        exact mul_ne_zero (h4x_im _) (hpcl2_im _)
      change 1 - evalEntry ((X * (K_r - K)) 0 0) s = _
      rw [hev1, one_sub_X2_Kr2_sub_K2_eq, evalEntry_algebraMap_div hden_ev]
      have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
      have hs_def : (1 + w) / (1 - w) = s := rfl
      rw [cayleyPoly_eval_ne_one P50 hw1, cayleyPoly_eval_ne_one P4 hw1,
        cayleyPoly_eval_ne_one Pwn hw1, cayleyPoly_eval_ne_one Ppcl hw1,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, hdeg_Pwn, hdeg_Ppcl, hs_def]
      have hP50_s : P50.eval s = (50 * s - 17) / 50 := by
        simp only [P50, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
      have hP4_s : P4.eval s = (4 * s + 1) / 4 := by
        simp only [P4, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_one, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [show (intPoly c_wind_num_z).map Complex.ofRealHom = Pwn from rfl,
        show (intPoly c_pcl2_z).map Complex.ofRealHom = Ppcl from rfl, hP50_s, hP4_s]
      have h4_ne : (4 : ℂ) * s + 1 ≠ 0 := by
        intro h0
        apply h4x_im s.im
        rw [← hs_im]
        simpa using h0
      have hpcl_ne : Ppcl.eval s ≠ 0 := by rw [hs_im]; exact hpcl2_im _
      change _ / ((4 * s + 1) * Ppcl.eval s) = _
      simp only [Complex.ofRealHom_eq_coe]
      norm_cast
      field_simp [h1w, h4_ne, hpcl_ne]
      ring
  have hq_an : ∀ w ∈ sphere (0 : ℂ) 1,
      AnalyticAt ℂ (fun z ↦ (cayleyPoly Pwn).eval z / (cayleyPoly Ppcl).eval z) w :=
    fun w hw ↦ (analyticAt_poly_eval _ w).div (analyticAt_poly_eval _ w) (hPpcl_sph w hw)
  have hq_ne : ∀ w ∈ sphere (0 : ℂ) 1,
      (cayleyPoly Pwn).eval w / (cayleyPoly Ppcl).eval w ≠ 0 :=
    fun w hw ↦ div_ne_zero (hPwn_sph w hw) (hPpcl_sph w hw)
  have hq_pos : ∀ w ∈ sphere (0 : ℂ) 1,
      0 < ((cayleyPoly Pwn).eval w / (cayleyPoly Ppcl).eval w).re := by
    intro w hw
    by_cases hw1 : w = 1
    · subst hw1
      rw [cayleyPoly_eval_one, cayleyPoly_eval_one, hdeg_Pwn, hdeg_Ppcl, hlc_Pwn, hlc_Ppcl]
      norm_num
    · rw [cayleyPoly_eval_ne_one _ hw1, cayleyPoly_eval_ne_one _ hw1, hdeg_Pwn, hdeg_Ppcl]
      have h1w6 : (1 - w) ^ 6 ≠ 0 := pow_ne_zero 6 (sub_ne_zero.mpr (Ne.symm hw1))
      rw [mul_div_mul_left _ _ h1w6]
      have hre0 := re_cayley_eq_zero_of_mem_sphere hw hw1
      set ω : ℝ := ((1 + w) / (1 - w)).im
      have hcm : (1 + w) / (1 - w) = Complex.I * (ω : ℂ) := by apply Complex.ext <;> simp [hre0, ω]
      rw [hcm]
      have hpos := hre_pos ω
      set a := Pwn.eval (Complex.I * ω)
      set b := Ppcl.eval (Complex.I * ω)
      have hb0 : b ≠ 0 := hpcl2_im ω
      have hdiv_re : (a / b).re = (a * star b).re / Complex.normSq b := by
        have hb_sq : b * star b = (Complex.normSq b : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        have hsb0 : star b ≠ 0 := by simpa using hb0
        have hns0 : (Complex.normSq b : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hb0).ne'
        have hm : a / b = (a * star b) * (((Complex.normSq b)⁻¹ : ℝ) : ℂ) := by
          rw [Complex.ofReal_inv, ← hb_sq]; field_simp [hb0, hsb0]
        rw [hm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hdiv_re]
      exact div_pos hpos (Complex.normSq_pos.mpr hb0)
  have hwn_q : TauCeti.Contour.windingNumber
      ((fun w ↦ (cayleyPoly Pwn).eval w / (cayleyPoly Ppcl).eval w) ∘ circleMap 0 1)
      0 (2 * Real.pi) 0 = 0 :=
    windingNumber_eq_zero_of_pos_re hq_an hq_pos
  have hrat_an : ∀ w ∈ sphere (0 : ℂ) 1,
      AnalyticAt ℂ (fun z ↦ (125 / 2 : ℂ) * ((cayleyPoly P50).eval z / (cayleyPoly P4).eval z)) w :=
    fun w hw ↦ analyticAt_const.mul
      ((analyticAt_poly_eval _ w).div (analyticAt_poly_eval _ w) (hP4_sph w hw))
  have hrat_ne : ∀ w ∈ sphere (0 : ℂ) 1,
      (125 / 2 : ℂ) * ((cayleyPoly P50).eval w / (cayleyPoly P4).eval w) ≠ 0 :=
    fun w hw ↦ mul_ne_zero (by norm_num) (div_ne_zero (hP50_sph w hw) (hP4_sph w hw))
  have hwn_P50 : TauCeti.Contour.windingNumber
      ((fun w ↦ (cayleyPoly P50).eval w) ∘ circleMap 0 1) 0 (2 * Real.pi) 0 = 1 := by
    have hc := cayleyPoly_windingNumber_eq_rhpRootCount
      (p := Polynomial.X - Polynomial.C (17 / 50 : ℝ))
      (Polynomial.X_sub_C_ne_zero _) (fun ω h0 ↦ by
        have hre := congrArg Complex.re h0; simp at hre)
    rw [rhpRootCount_X_sub_C] at hc
    norm_num at hc
    simpa [P50] using hc
  have hwn_P4 : TauCeti.Contour.windingNumber
      ((fun w ↦ (cayleyPoly P4).eval w) ∘ circleMap 0 1) 0 (2 * Real.pi) 0 = 0 := by
    have hc := cayleyPoly_windingNumber_eq_rhpRootCount
      (p := Polynomial.X - Polynomial.C (-1 / 4 : ℝ))
      (Polynomial.X_sub_C_ne_zero _) (fun ω h0 ↦ by
        have hre := congrArg Complex.re h0; simp at hre)
    rw [rhpRootCount_X_sub_C] at hc
    have hc0 : (if (0 : ℝ) < -1 / 4 then (1 : ℕ) else 0) = 0 := by norm_num
    rw [hc0] at hc
    simpa [P4] using hc
  have hwn_rat : TauCeti.Contour.windingNumber
      ((fun w ↦ (125 / 2 : ℂ) * ((cayleyPoly P50).eval w / (cayleyPoly P4).eval w)) ∘
        circleMap 0 1) 0 (2 * Real.pi) 0 = 1 := by
    rw [windingNumber_comp_circleMap_mul (f := fun _ ↦ (125 / 2 : ℂ))
        (g := fun w ↦ (cayleyPoly P50).eval w / (cayleyPoly P4).eval w)
        (fun _ _ ↦ analyticAt_const)
        (fun w hw ↦ (analyticAt_poly_eval _ w).div (analyticAt_poly_eval _ w) (hP4_sph w hw))
        (fun _ _ ↦ by norm_num) (fun w hw ↦ div_ne_zero (hP50_sph w hw) (hP4_sph w hw)),
      windingNumber_comp_circleMap_div (f := fun w ↦ (cayleyPoly P50).eval w)
        (g := fun w ↦ (cayleyPoly P4).eval w) (fun w _ ↦ analyticAt_poly_eval _ w)
        (fun w _ ↦ analyticAt_poly_eval _ w) hP50_sph hP4_sph,
      hwn_P50, hwn_P4]
    have hwc : TauCeti.Contour.windingNumber ((fun _ : ℂ ↦ (125 / 2 : ℂ)) ∘ circleMap 0 1)
        0 (2 * Real.pi) 0 = 0 := by
      rw [Function.comp_def]
      simp [TauCeti.Contour.windingNumber_const]
    rw [hwc]; ring
  have hwind : TauCeti.Contour.windingNumber
      (fun t ↦ 1 - cayleyMatrix (X * (K_r - K)) (circleMap 0 1 t) default default)
      0 (2 * Real.pi) 0 =
      (rhpRootCount ex72AK.charpoly : ℂ) - (rhpRootCount ex72AKr.charpoly : ℂ) := by
    have hfun : (fun t ↦ 1 - cayleyMatrix (X * (K_r - K)) (circleMap 0 1 t) default default) =
        ((fun w ↦ ((125 / 2 : ℂ) * ((cayleyPoly P50).eval w / (cayleyPoly P4).eval w)) *
          ((cayleyPoly Pwn).eval w / (cayleyPoly Ppcl).eval w)) ∘ circleMap 0 1) :=
      funext fun t ↦ hcay_eq _ (circleMap_mem_sphere 0 zero_le_one t)
    rw [hfun, windingNumber_comp_circleMap_mul hrat_an hq_an hrat_ne hq_ne, hwn_rat, hwn_q,
      hex.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.1]
    norm_num
  exact theorem_modal_truncation_SISO_of_real_modal_split hstab ex72_K_split
    hKr_c.isContinuousStabilizable hKr_o.isContinuousDetectable hKr_im hd_im hXΔ_im
    hInv_rlinf hwind

end Example72Theorem3

/-! ### 3. Exact LQG Cost Improvement and `Erratum 2d` / `2c(i)` Witnesses (`arxiv.tex` §7.2) -/

section Example72CostsAndErrata

/-- Exact rational LQG costs `lqgCost G₂ K₂` (`∈ (314, 316)`) and `lqgCost G₂ K_{r,2}`
(`∈ (56, 57)`), demonstrating the Section 7.2 cost reduction `lqgCost G₂ K_{r,2} < lqgCost G₂ K₂`,
together with `Erratum 2d` (`(1 + X₂ Δ₂)⁻¹ ∉ RH_∞`) and `Erratum 2c(i)` (`Y₂ ∉ RH_2`). -/
theorem example72_exact_costs_and_errata :
    let G := transferMatrix ex72A ex72B ex72C
    let K := transferMatrix ex72AK ex72BK ex72CK
    let K_r := transferMatrix ex72AKr ex72BKr ex72CKr
    let Y := (1 - G * K)⁻¹
    let X := Y * G
    let Δ := K - K_r
    (314 < lqgCost G K ∧ lqgCost G K < 316) ∧
    (56 < lqgCost G K_r ∧ lqgCost G K_r < 57) ∧
    lqgCost G K_r < lqgCost G K ∧
    ¬ MemRHInf (1 + X * Δ)⁻¹ ∧
    ¬ MemRH2 Y ∧
    ¬ MeasureTheory.Integrable (fun ω : ℝ ↦
      matrixFrobNormSq (evalTransfer Y (Complex.I * ω))) MeasureTheory.volume := by
  intro G K K_r Y X Δ
  have hcl := lqgCost_eq_sum_traces_of_int_lyapunov (kM := 10000) (kA := 100) (kB := 1)
    (kC := 100) (kAK := 100) (kBK := 100) (kCK := 100) (kL := 128) (kS := 1)
    (kP₁ := kP2_1) (kP₂ := kP2_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) A2_z B2_z C2_z AK2_z BK2_z CK2_z cert_Acl2_Mz cert_Acl2_Lz
    cert_Acl2_dz cert_Acl2_Sz P2_1z P2_2z (by decide) (by decide) (by decide) (by decide)
  have hclr := lqgCost_eq_sum_traces_of_int_lyapunov (kM := 10000) (kA := 100) (kB := 1)
    (kC := 100) (kAK := 100) (kBK := 100) (kCK := 100) (kL := 16) (kS := 1)
    (kP₁ := kPr2_1) (kP₂ := kPr2_2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) A2_z B2_z C2_z AKr2_z BKr2_z CKr2_z cert_Aclr2_Mz cert_Aclr2_Lz
    cert_Aclr2_dz cert_Aclr2_Sz Pr2_1z Pr2_2z (by decide) (by decide) (by decide) (by decide)
  have hJ : 314 < lqgCost G K ∧ lqgCost G K < 316 := by
    have ht1 : intTraceProdZ (padLeftZ (q := 3) C2_z) P2_1z =
        6461607353770498703908541241820237289296023624200 := by decide
    have ht2 : intTraceProdZ (padLeftZ (q := 3) C2_z) P2_2z =
        122507325898197794689429963365372437895280306700200 := by decide
    have ht3 : intTraceProdZ (padRightZ (n := 3) CK2_z) P2_1z =
        612536629490988973447149816826862189476401533501 := by decide
    have ht4 : intTraceProdZ (padRightZ (n := 3) CK2_z) P2_2z =
        15486965775787959273923431791822546472546795369831 := by decide
    change 314 <
        lqgCost (transferMatrix (matScaled 100 A2_z) (matScaled 1 B2_z) (matScaled 100 C2_z))
          (transferMatrix (matScaled 100 AK2_z) (matScaled 100 BK2_z) (matScaled 100 CK2_z)) ∧
      lqgCost (transferMatrix (matScaled 100 A2_z) (matScaled 1 B2_z) (matScaled 100 C2_z))
          (transferMatrix (matScaled 100 AK2_z) (matScaled 100 BK2_z) (matScaled 100 CK2_z)) < 316
    rw [hcl.2.2.2.2.2, ht1, ht2, ht3, ht4]
    norm_num [kP2_1, kP2_2]
  have hJr : 56 < lqgCost G K_r ∧ lqgCost G K_r < 57 := by
    have ht1 : intTraceProdZ (padLeftZ (q := 2) C2_z) Pr2_1z =
        47588612865858241573271253842478773800 := by decide
    have ht2 : intTraceProdZ (padLeftZ (q := 2) C2_z) Pr2_2z =
        1463058847714761058699839597886540007400 := by decide
    have ht3 : intTraceProdZ (padRightZ (n := 3) CKr2_z) Pr2_1z =
        7315294238573805293499197989432700037 := by decide
    have ht4 : intTraceProdZ (padRightZ (n := 3) CKr2_z) Pr2_2z =
        265838533931661237638775079231137584851 := by decide
    change 56 <
        lqgCost (transferMatrix (matScaled 100 A2_z) (matScaled 1 B2_z) (matScaled 100 C2_z))
          (transferMatrix (matScaled 100 AKr2_z) (matScaled 100 BKr2_z)
            (matScaled 100 CKr2_z)) ∧
      lqgCost (transferMatrix (matScaled 100 A2_z) (matScaled 1 B2_z) (matScaled 100 C2_z))
          (transferMatrix (matScaled 100 AKr2_z) (matScaled 100 BKr2_z)
            (matScaled 100 CKr2_z)) < 57
    rw [hclr.2.2.2.2.2, ht1, ht2, ht3, ht4]
    norm_num [kPr2_1, kPr2_2]
  have hErr2d : ¬ MemRHInf (1 + X * Δ)⁻¹ := by
    let r3 : Fin 3 → ℕ := fun _ ↦ 1
    let μ3 : Fin 3 → ℂ := ![137 / 100, -37 / 100, 34 / 100]
    have hsum : ∑ i : Fin 3, r3 i = Fintype.card (Fin 3) := by simp [r3]
    let B_blk : ∀ i : Fin 3, Matrix (Fin (r3 i)) (Fin 1) ℂ :=
      fun i ↦ !![(ex72BK i 0 : ℂ)]
    let C_blk : ∀ i : Fin 3, Matrix (Fin 1) (Fin (r3 i)) ℂ :=
      fun i ↦ !![(ex72CK 0 i : ℂ)]
    let σ : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := Fintype.equivFin (Fin 3)
    let τ : Fin (Fintype.card (Fin 3)) ≃ Fin (Fintype.card (Fin 3)) :=
      σ.symm.trans (finCongr (Fintype.card_fin 3)).symm
    let Pval : Matrix (Fin (Fintype.card (Fin 3))) (Fin (Fintype.card (Fin 3))) ℂ :=
      Matrix.of fun i j ↦ if τ.symm i = j then 1 else 0
    let Pinv : Matrix (Fin (Fintype.card (Fin 3))) (Fin (Fintype.card (Fin 3))) ℂ :=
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
    let P : (Matrix (Fin (Fintype.card (Fin 3))) (Fin (Fintype.card (Fin 3))) ℂ)ˣ :=
      ⟨Pval, Pinv, hPPi, hPiP⟩
    have hJ : P.val * (ex72AK.reindex (Fintype.equivFin (Fin 3))
          (Fintype.equivFin (Fin 3))).map Complex.ofRealHom * P.inv =
        Matrix.jordanNormalMatrix r3 μ3 hsum := by
      let M := (ex72AK.reindex σ σ).map Complex.ofRealHom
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
          Complex.ofRealHom (ex72AK (finCongr (Fintype.card_fin 3) a)
            (finCongr (Fintype.card_fin 3) b)) := by
        simp only [M, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, τ,
          Equiv.symm_trans_apply, Equiv.symm_symm, σ.symm_apply_apply]
      rw [hM]
      obtain ⟨⟨i, ai⟩, rfl⟩ := e.surjective a
      obtain ⟨⟨j, bj⟩, rfl⟩ := e.surjective b
      have hai : ai = 0 := Fin.eq_zero ai
      have hbj : bj = 0 := Fin.eq_zero bj
      subst hai; subst hbj
      have he_eq (k : Fin 3) : finCongr (Fintype.card_fin 3) (e ⟨k, 0⟩) = k := by
        ext
        simp only [e, Equiv.trans_apply, finCongr_apply_coe, finSigmaFinEquiv_apply]
        fin_cases k <;> simp [r3]
      rw [he_eq i, he_eq j]
      change Complex.ofRealHom (ex72AK i j) =
        Matrix.jordanNormalMatrix r3 μ3 hsum
          (Fin.cast hsum (finSigmaFinEquiv ⟨i, 0⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨j, 0⟩))
      by_cases hij : i = j
      · subst hij
        rw [Matrix.jordanNormalMatrix_apply_same]
        fin_cases i <;> simp [ex72AK, matScaled_def, AK2_z, r3, μ3] <;> norm_num
      · rw [Matrix.jordanNormalMatrix_apply_ne r3 μ3 hsum hij]
        fin_cases i <;> fin_cases j <;> simp [ex72AK, matScaled_def, AK2_z] at hij ⊢
    have hmin : ∀ i, (Matrix.upperJordanBlock (r3 i) (μ3 i)).IsControllable (B_blk i) ∧
        (Matrix.upperJordanBlock (r3 i) (μ3 i)).IsObservable (C_blk i) := fun i ↦ by
      fin_cases i <;>
        exact ⟨Matrix.isControllable_iff_pbh.mpr fun lam v hv _ hBv ↦ by
            have h0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun x ↦ by rw [Fin.eq_zero x]; exact h0)
            have hB := congrFun hBv 0
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Fin.default_eq_zero,
              Matrix.transpose_apply, B_blk, Matrix.of_apply, Matrix.cons_val_zero, ex72BK,
              matScaled_def, Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul,
              BK2_z] at hB
            norm_num at hB
            exact h0 hB,
          Matrix.isObservable_iff_pbh.mpr fun lam v hv _ hCv ↦ by
            have h0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun x ↦ by rw [Fin.eq_zero x]; exact h0)
            have hC := congrFun hCv 0
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Fin.default_eq_zero,
              C_blk, Matrix.of_apply, Matrix.cons_val_zero, ex72CK, matScaled_def,
              Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul, CK2_z] at hC
            norm_num at hC
            exact h0 hC⟩
    have hblk0 : ratFuncRealToComplexMat
        (transferMatrix !![(137 / 100 : ℝ)] !![(19 / 100 : ℝ)] !![(379 / 100 : ℝ)]) =
        complexTransferMatrix (Matrix.upperJordanBlock (r3 0) (μ3 0)) (B_blk 0) (C_blk 0) := by
      rw [ratFuncRealToComplex_transferMatrix_matrix]
      have hA : !![(137 / 100 : ℝ)].map Complex.ofRealHom =
          Matrix.upperJordanBlock (r3 0) (μ3 0) := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp [r3, μ3]
      have hB : !![(19 / 100 : ℝ)].map Complex.ofRealHom = B_blk 0 := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
        simp [B_blk, ex72BK, matScaled_def, BK2_z]; norm_num
      have hC : !![(379 / 100 : ℝ)].map Complex.ofRealHom = C_blk 0 := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
        simp [C_blk, ex72CK, matScaled_def, CK2_z]; norm_num
      rw [hA, hB, hC]
    have hblk1 : ratFuncRealToComplexMat
        (transferMatrix !![-(37 / 100 : ℝ)] !![(4 / 100 : ℝ)] !![(414 / 100 : ℝ)]) =
        complexTransferMatrix (Matrix.upperJordanBlock (r3 1) (μ3 1)) (B_blk 1) (C_blk 1) := by
      rw [ratFuncRealToComplex_transferMatrix_matrix]
      have hA : !![-(37 / 100 : ℝ)].map Complex.ofRealHom =
          Matrix.upperJordanBlock (r3 1) (μ3 1) := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp [r3, μ3]; norm_num
      have hB : !![(4 / 100 : ℝ)].map Complex.ofRealHom = B_blk 1 := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
        simp [B_blk, ex72BK, matScaled_def, BK2_z]; norm_num
      have hC : !![(414 / 100 : ℝ)].map Complex.ofRealHom = C_blk 1 := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
        simp [C_blk, ex72CK, matScaled_def, CK2_z]; norm_num
      rw [hA, hB, hC]
    have hblk2 : ratFuncRealToComplexMat (transferMatrix ex72Ad ex72Bd ex72Cd) =
        complexTransferMatrix (Matrix.upperJordanBlock (r3 2) (μ3 2)) (B_blk 2) (C_blk 2) := by
      rw [ratFuncRealToComplex_transferMatrix_matrix]
      have hA : ex72Ad.map Complex.ofRealHom = Matrix.upperJordanBlock (r3 2) (μ3 2) := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]; simp [ex72Ad, r3, μ3]
      have hB : ex72Bd.map Complex.ofRealHom = B_blk 2 := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
        simp [B_blk, ex72Bd, ex72BK, matScaled_def, BK2_z]; norm_num
      have hC : ex72Cd.map Complex.ofRealHom = C_blk 2 := by
        ext a b; rw [Fin.eq_zero a, Fin.eq_zero b]
        simp [C_blk, ex72Cd, ex72CK, matScaled_def, CK2_z]; norm_num
      rw [hA, hB, hC]
    have hmap_add (M N : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) :
        ratFuncRealToComplexMat (M + N) =
          ratFuncRealToComplexMat M + ratFuncRealToComplexMat N := by
      ext a b; simp [ratFuncRealToComplexMat_apply]
    have hK_sum : ratFuncRealToComplexMat K =
        ∑ i : Fin 3, complexTransferMatrix (Matrix.upperJordanBlock (r3 i) (μ3 i))
          (B_blk i) (C_blk i) := by
      have h0 : K = transferMatrix !![(137 / 100 : ℝ)] !![(19 / 100 : ℝ)] !![(379 / 100 : ℝ)] +
          transferMatrix !![-(37 / 100 : ℝ)] !![(4 / 100 : ℝ)] !![(414 / 100 : ℝ)] +
          transferMatrix ex72Ad ex72Bd ex72Cd := by
        rw [show K = transferMatrix ex72AK ex72BK ex72CK from rfl, ex72_K_split, ex72_Kr_split]
      rw [h0, hmap_add, hmap_add, hblk0, hblk1, hblk2, Fin.sum_univ_three]
    let S_drop : Finset (Fin 3) := {2}
    have hKr_sum : ratFuncRealToComplexMat K_r =
        ∑ i ∈ S_dropᶜ, complexTransferMatrix (Matrix.upperJordanBlock (r3 i) (μ3 i))
          (B_blk i) (C_blk i) := by
      have hcompl : (S_dropᶜ : Finset (Fin 3)) = {0, 1} := by decide
      rw [hcompl, Finset.sum_pair (by decide),
        show K_r = transferMatrix ex72AKr ex72BKr ex72CKr from rfl, ex72_Kr_split,
        hmap_add, hblk0, hblk1]
    have hK_o := example72_minimality_and_modal_ranking.2.2.2.1
    exact not_memRHInf_inv_one_add_of_truncated_nonneg_pole hcl.1 hK_o
      (fun _ ↦ zero_lt_one) hJ hmin hK_sum S_drop hKr_sum
      (Finset.mem_singleton_self 2) (by norm_num [μ3])
  have hY_nrh2 :=
    (not_isStrictlyProper_inv_one_sub (isStrictlyProper_transferMatrix ex72A ex72B ex72C)
      (isStrictlyProper_transferMatrix ex72AK ex72BK ex72CK).isProper).2.1
  have hY_nint := not_integrable_matrixFrobNormSq_evalTransfer_Y
    (isStrictlyProper_transferMatrix ex72A ex72B ex72C)
    (isStrictlyProper_transferMatrix ex72AK ex72BK ex72CK).isProper
  exact ⟨hJ, hJr, by linarith, hErr2d, hY_nrh2, hY_nint⟩

end Example72CostsAndErrata

end Papers.arxiv_2211_16291
