module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanyukta Deshpande, Lavanya Marla, Alan
   Scheller-Wolf, Siddharth Prakash Singh, "Capacity Management in a Pandemic with Endogenous
   Patient Choices and Flows", arXiv:2207.05016 (v1), https://arxiv.org/abs/2207.05016. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05016.SinglePeriodDecomposition
public import Papers.arxiv_2207_05016.TractabilityExtremePoints

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear Regimes (Combinations 6–8) (`arXiv:2207.05016`)

Formalizes the Section 4.2 nonlinear analysis (`thm: 6to8space`, `lem: 6to8extremepts`) of
Deshpande, Marla, Scheller-Wolf, and Singh (`arXiv:2207.05016v1`): reduced capacity thresholds
`gamMin6`–`gamMin8`, the three candidate extreme points `extPt6`–`extPt8` (`extPts6to8`), the
`(mu, H)`-space conservation law and strict clinic-zeroing dominance, non-convexity witness
`comb6_nonconvex`, strict nonlinearity witness `extPt6_muN_nonlinear_in_gam`, and linear
input maps `extObj678Linear`, `extObj678AffineInCap`, and `extVec8Linear`.
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix Set

/-! ### 1. Reduced Coefficients and Minimum Capacity Thresholds (`c6`–`c8`) -/

/-- Proportionality ratio `H_1 / (H_2^C + H_2^N)` when `alpha_1^E = 1`. -/
noncomputable def c1Coeff (P : HospitalParams) : ℝ :=
  P.d21 / (P.sig1 + P.d12 + P.d10 + P.b1)

lemma c1Coeff_def (P : HospitalParams) :
    c1Coeff P = P.d21 / (P.sig1 + P.d12 + P.d10 + P.b1) := by rfl

/-- Proportionality ratio `H_3 / (H_2^C + H_2^N)` when `alpha_3^E = 1`. -/
noncomputable def c3Coeff (P : HospitalParams) : ℝ :=
  P.d23 / (P.d32 + P.d34 + P.sig3 + P.b3)

lemma c3Coeff_def (P : HospitalParams) :
    c3Coeff P = P.d23 / (P.d32 + P.d34 + P.sig3 + P.b3) := by rfl

/-- Net leaving coefficient multiplying `(H_2^C + H_2^N)` when `alpha_1^E = alpha_3^E = 1`. -/
noncomputable def D678 (P : HospitalParams) : ℝ :=
  (P.sig1 + P.d10) * c1Coeff P + P.sig2 + (P.d34 + P.sig3) * c3Coeff P

lemma D678_def (P : HospitalParams) :
    D678 P = (P.sig1 + P.d10) * c1Coeff P + P.sig2 + (P.d34 + P.sig3) * c3Coeff P := by rfl

/-- Objective weight coefficient multiplying `(H_2^C + H_2^N)` when `alpha_1^E = alpha_3^E = 1`. -/
noncomputable def K678 (P : HospitalParams) : ℝ :=
  (P.d10 + P.s1 * P.sig1) * c1Coeff P + P.s2 * P.sig2 + P.s3 * P.sig3 * c3Coeff P

lemma K678_def (P : HospitalParams) :
    K678 P = (P.d10 + P.s1 * P.sig1) * c1Coeff P + P.s2 * P.sig2 + P.s3 * P.sig3 * c3Coeff P := by
  rfl

/-- Severity-2 feedback ratio `rho_{678} ∈ [0, 1)`. -/
noncomputable def rho678 (P : HospitalParams) : ℝ :=
  (c1Coeff P * P.d12 + c3Coeff P * P.d32) / (P.sig2 + P.d23 + P.d21 + P.b2)

lemma rho678_def (P : HospitalParams) :
    rho678 P = (c1Coeff P * P.d12 + c3Coeff P * P.d32) / (P.sig2 + P.d23 + P.d21 + P.b2) := by
  rfl

/-- Combined re-entry and leaving weight `D678 + b1 * c1Coeff + b3 * c3Coeff + b2`. -/
noncomputable def Wrem678 (P : HospitalParams) : ℝ :=
  D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2

lemma Wrem678_def (P : HospitalParams) :
    Wrem678 P = D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 := by rfl

/-- Minimum capacity threshold for Combination `6` (`alpha_2^E = 0`). -/
noncomputable def gamMin6 (P : HospitalParams) : ℝ :=
  P.lam - D678 P * (P.lam2 * P.pc) /
    (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * (1 - P.pc) * rho678 P)

lemma gamMin6_def (P : HospitalParams) :
    gamMin6 P = P.lam - D678 P * (P.lam2 * P.pc) /
      (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * (1 - P.pc) * rho678 P) := by rfl

/-- Minimum capacity threshold for Combination `7` (`alpha_2^E = 0`). -/
noncomputable def gamMin7 (P : HospitalParams) : ℝ :=
  P.lam - D678 P * (P.lam2 * (1 - P.pc)) /
    (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * P.pc * rho678 P)

lemma gamMin7_def (P : HospitalParams) :
    gamMin7 P = P.lam - D678 P * (P.lam2 * (1 - P.pc)) /
      (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * P.pc * rho678 P) := by rfl

/-- Minimum capacity threshold for Combination `8` (`alpha_2^E = 0`). -/
noncomputable def gamMin8 (P : HospitalParams) : ℝ :=
  P.lam - D678 P * P.lam2 / (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P)

lemma gamMin8_def (P : HospitalParams) :
    gamMin8 P = P.lam - D678 P * P.lam2 / (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P) := by
  rfl

lemma den1_678_pos {P : HospitalParams} (hP : P.WellPosed) :
    0 < P.sig1 + P.d12 + P.d10 + P.b1 := by
  linarith [hP.sig1_pos, hP.d12_nonneg, hP.d10_nonneg, hP.b1_nonneg]

lemma den2_678_pos {P : HospitalParams} (hP : P.WellPosed) :
    0 < P.sig2 + P.d23 + P.d21 + P.b2 := by
  linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg, hP.b2_nonneg]

lemma den3_678_pos {P : HospitalParams} (hP : P.WellPosed) :
    0 < P.d32 + P.d34 + P.sig3 + P.b3 := by
  linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos, hP.b3_nonneg]

lemma c1Coeff_nonneg {P : HospitalParams} (hP : P.WellPosed) : 0 ≤ c1Coeff P :=
  div_nonneg hP.d21_nonneg (den1_678_pos hP).le

lemma c3Coeff_nonneg {P : HospitalParams} (hP : P.WellPosed) : 0 ≤ c3Coeff P :=
  div_nonneg hP.d23_nonneg (den3_678_pos hP).le

private lemma c1Coeff_mul_den1 {P : HospitalParams} (hP : P.WellPosed) :
    c1Coeff P * (P.sig1 + P.d12 + P.d10 + P.b1) = P.d21 :=
  div_mul_cancel₀ _ (den1_678_pos hP).ne'

private lemma c3Coeff_mul_den3 {P : HospitalParams} (hP : P.WellPosed) :
    c3Coeff P * (P.d32 + P.d34 + P.sig3 + P.b3) = P.d23 :=
  div_mul_cancel₀ _ (den3_678_pos hP).ne'

lemma D678_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < D678 P := by
  rw [D678_def]
  have h1 : 0 ≤ (P.sig1 + P.d10) * c1Coeff P :=
    mul_nonneg (by linarith [hP.sig1_pos, hP.d10_nonneg]) (c1Coeff_nonneg hP)
  have h3 : 0 ≤ (P.d34 + P.sig3) * c3Coeff P :=
    mul_nonneg (by linarith [hP.d34_nonneg, hP.sig3_pos]) (c3Coeff_nonneg hP)
  linarith [hP.sig2_pos]

lemma K678_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < K678 P := by
  rw [K678_def]
  have h1 := mul_nonneg (add_nonneg hP.d10_nonneg (mul_nonneg hP.s1_pos.le hP.sig1_pos.le))
    (c1Coeff_nonneg hP)
  have h2 := mul_pos hP.s2_pos hP.sig2_pos
  have h3 := mul_nonneg (mul_nonneg hP.s3_pos.le hP.sig3_pos.le) (c3Coeff_nonneg hP)
  linarith

lemma one_sub_rho678_mul {P : HospitalParams} (hP : P.WellPosed) :
    (1 - rho678 P) * (P.sig2 + P.d23 + P.d21 + P.b2) =
      D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 := by
  have hden2 := den2_678_pos hP
  have h1 := c1Coeff_mul_den1 hP
  have h3 := c3Coeff_mul_den3 hP
  rw [rho678_def, sub_mul, one_mul, div_mul_cancel₀ _ hden2.ne', D678_def]
  linarith

lemma Wrem678_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < Wrem678 P := by
  rw [Wrem678_def]
  linarith [D678_pos hP, mul_nonneg hP.b1_nonneg (c1Coeff_nonneg hP),
    mul_nonneg hP.b3_nonneg (c3Coeff_nonneg hP), hP.b2_nonneg]

lemma rho678_nonneg {P : HospitalParams} (hP : P.WellPosed) : 0 ≤ rho678 P := by
  rw [rho678_def]
  exact div_nonneg (add_nonneg (mul_nonneg (c1Coeff_nonneg hP) hP.d12_nonneg)
    (mul_nonneg (c3Coeff_nonneg hP) hP.d32_nonneg)) (den2_678_pos hP).le

lemma rho678_lt_one {P : HospitalParams} (hP : P.WellPosed) : rho678 P < 1 := by
  have hid := one_sub_rho678_mul hP
  rw [← Wrem678_def] at hid
  have hpos : 0 < (1 - rho678 P) * (P.sig2 + P.d23 + P.d21 + P.b2) := hid ▸ Wrem678_pos hP
  linarith [pos_of_mul_pos_left hpos (den2_678_pos hP).le]

private lemma denGam8_pos {P : HospitalParams} (hP : P.WellPosed) :
    0 < D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P := by
  linarith [D678_pos hP, mul_nonneg hP.b1_nonneg (c1Coeff_nonneg hP),
    mul_nonneg hP.b3_nonneg (c3Coeff_nonneg hP)]

private lemma denGam6_pos {P : HospitalParams} (hP : P.WellPosed) :
    0 < D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * (1 - P.pc) * rho678 P := by
  have h := mul_nonneg (mul_nonneg hP.b2_nonneg (sub_nonneg.mpr hP.pc_lt_one.le))
    (rho678_nonneg hP)
  linarith [denGam8_pos hP]

private lemma denGam7_pos {P : HospitalParams} (hP : P.WellPosed) :
    0 < D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * P.pc * rho678 P := by
  have h := mul_nonneg (mul_nonneg hP.b2_nonneg hP.pc_pos.le) (rho678_nonneg hP)
  linarith [denGam8_pos hP]

lemma gamMin8_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < gamMin8 P := by
  rw [gamMin8_def, HospitalParams.lam_def]
  have hA := denGam8_pos hP
  have hDA : D678 P ≤ D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P := by
    linarith [mul_nonneg hP.b1_nonneg (c1Coeff_nonneg hP),
      mul_nonneg hP.b3_nonneg (c3Coeff_nonneg hP)]
  have hle : D678 P * P.lam2 / (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P) ≤ P.lam2 := by
    rw [div_le_iff₀ hA]; nlinarith [hP.lam2_pos]
  linarith [hP.lam1_pos, hP.lam3_pos]

private lemma gamMin_lt_helper {lam D a b A B : ℝ} (hD : 0 < D) (ha : 0 ≤ a)
    (hab : a < b) (hB : 0 < B) (hBA : B ≤ A) :
    lam - D * b / B < lam - D * a / A := by
  have h1 : D * a / A ≤ D * a / B := div_le_div_of_nonneg_left (mul_nonneg hD.le ha) hB hBA
  have h2 : D * a / B < D * b / B := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hD) hB
  linarith

lemma gamMin8_lt_gamMin6 {P : HospitalParams} (hP : P.WellPosed) : gamMin8 P < gamMin6 P := by
  rw [gamMin8_def, gamMin6_def]
  have h := mul_nonneg (mul_nonneg hP.b2_nonneg (sub_nonneg.mpr hP.pc_lt_one.le)) (rho678_nonneg hP)
  exact gamMin_lt_helper (D678_pos hP) (mul_nonneg hP.lam2_pos.le hP.pc_pos.le)
    (mul_lt_of_lt_one_right hP.lam2_pos hP.pc_lt_one) (denGam8_pos hP) (by linarith)

lemma gamMin6_lt_lam {P : HospitalParams} (hP : P.WellPosed) : gamMin6 P < P.lam := by
  rw [gamMin6_def]
  have hpos := div_pos (mul_pos (D678_pos hP) (mul_pos hP.lam2_pos hP.pc_pos)) (denGam6_pos hP)
  linarith

lemma gamMin8_lt_gamMin7 {P : HospitalParams} (hP : P.WellPosed) : gamMin8 P < gamMin7 P := by
  rw [gamMin8_def, gamMin7_def]
  have h := mul_nonneg (mul_nonneg hP.b2_nonneg hP.pc_pos.le) (rho678_nonneg hP)
  exact gamMin_lt_helper (D678_pos hP)
    (mul_nonneg hP.lam2_pos.le (sub_nonneg.mpr hP.pc_lt_one.le))
    (mul_lt_of_lt_one_right hP.lam2_pos (by linarith [hP.pc_pos])) (denGam8_pos hP) (by linarith)

lemma gamMin7_lt_lam {P : HospitalParams} (hP : P.WellPosed) : gamMin7 P < P.lam := by
  rw [gamMin7_def]
  have hpos := div_pos (mul_pos (D678_pos hP) (mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one)))
    (denGam7_pos hP)
  linarith

lemma gamMin6_lt_gamMin7_of_half_lt_pc {P : HospitalParams} (hP : P.WellPosed)
    (hpc : 1 / 2 < P.pc) : gamMin6 P < gamMin7 P := by
  rw [gamMin6_def, gamMin7_def]
  have h := mul_nonneg hP.b2_nonneg (rho678_nonneg hP)
  exact gamMin_lt_helper (D678_pos hP)
    (mul_nonneg hP.lam2_pos.le (sub_nonneg.mpr hP.pc_lt_one.le))
    (mul_lt_mul_of_pos_left (by linarith) hP.lam2_pos) (denGam6_pos hP) (by nlinarith)

lemma gamMin7_lt_gamMin6_of_pc_lt_half {P : HospitalParams} (hP : P.WellPosed)
    (hpc : P.pc < 1 / 2) : gamMin7 P < gamMin6 P := by
  rw [gamMin6_def, gamMin7_def]
  have h := mul_nonneg hP.b2_nonneg (rho678_nonneg hP)
  exact gamMin_lt_helper (D678_pos hP) (mul_nonneg hP.lam2_pos.le hP.pc_pos.le)
    (mul_lt_mul_of_pos_left (by linarith) hP.lam2_pos) (denGam7_pos hP) (by nlinarith)

/-! ### 2. Extreme Points for Combinations 6–8 -/

/-- Candidate extreme-point `FluidState` for Combination `6` (`alpha^C = 0`). -/
noncomputable def extPt6 (P : HospitalParams) (Gam : ℝ) : FluidState :=
  let H := (P.lam - Gam) / D678 P
  let h1 := c1Coeff P * H
  let h3 := c3Coeff P * H
  let h2N := (1 - P.pc) * rho678 P * H
  let h2C := H - h2N
  let aE2 := 1 - Wrem678 P * H / (P.pc * P.lam2 + P.b2 * h2C)
  let muE1 := P.lam1 + P.b1 * h1
  let muN := (P.lam2 * (1 - P.pc) + P.b2 * h2N) * (P.p + (1 - P.p) * (1 - aE2))
  let muE23 := Gam - muE1 - muN
  { aE1 := 1, aE2 := aE2, aE3 := 1, aC := 0, aN := 1,
    muE1 := muE1, muE23 := muE23, muC := 0, muN := muN,
    qE1 := 0, qE23 := muE23 * P.tauE2, qC := 0, qN := 0,
    h1 := h1, h2C := h2C, h2N := h2N, h3 := h3 }

/-- Candidate extreme-point `FluidState` for Combination `7` (`alpha^N = 0`). -/
noncomputable def extPt7 (P : HospitalParams) (Gam : ℝ) : FluidState :=
  let H := (P.lam - Gam) / D678 P
  let h1 := c1Coeff P * H
  let h3 := c3Coeff P * H
  let h2C := P.pc * rho678 P * H
  let h2N := H - h2C
  let aE2 := 1 - Wrem678 P * H / ((1 - P.pc) * P.lam2 + P.b2 * h2N)
  let muE1 := P.lam1 + P.b1 * h1
  let muC := (P.lam2 * P.pc + P.b2 * h2C) * (P.p + (1 - P.p) * (1 - aE2))
  let muE23 := Gam - muE1 - muC
  { aE1 := 1, aE2 := aE2, aE3 := 1, aC := 1, aN := 0,
    muE1 := muE1, muE23 := muE23, muC := muC, muN := 0,
    qE1 := 0, qE23 := muE23 * P.tauE2, qC := 0, qN := 0,
    h1 := h1, h2C := h2C, h2N := h2N, h3 := h3 }

/-- Candidate extreme-point `FluidState` for Combination `8` (`alpha^C = alpha^N = 0`). -/
noncomputable def extPt8 (P : HospitalParams) (Gam : ℝ) : FluidState :=
  let H := (P.lam - Gam) / D678 P
  let h1 := c1Coeff P * H
  let h3 := c3Coeff P * H
  let h2C := P.pc * H
  let h2N := (1 - P.pc) * H
  let aE2 := 1 - Wrem678 P * H / (P.lam2 + P.b2 * H)
  let muE1 := P.lam1 + P.b1 * h1
  let muE23 := Gam - muE1
  { aE1 := 1, aE2 := aE2, aE3 := 1, aC := 0, aN := 0,
    muE1 := muE1, muE23 := muE23, muC := 0, muN := 0,
    qE1 := 0, qE23 := muE23 * P.tauE2, qC := 0, qN := 0,
    h1 := h1, h2C := h2C, h2N := h2N, h3 := h3 }

/-- List of the 3 enumerated extreme points for Combinations `6`–`8`. -/
noncomputable def extPts6to8 (P : HospitalParams) (Gam : ℝ) : List FluidState :=
  [extPt6 P Gam, extPt7 P Gam, extPt8 P Gam]

lemma extPt6_def (P : HospitalParams) (Gam : ℝ) :
    extPt6 P Gam =
      (let H := (P.lam - Gam) / D678 P
       let h1 := c1Coeff P * H
       let h3 := c3Coeff P * H
       let h2N := (1 - P.pc) * rho678 P * H
       let h2C := H - h2N
       let aE2 := 1 - Wrem678 P * H / (P.pc * P.lam2 + P.b2 * h2C)
       let muE1 := P.lam1 + P.b1 * h1
       let muN := (P.lam2 * (1 - P.pc) + P.b2 * h2N) * (P.p + (1 - P.p) * (1 - aE2))
       let muE23 := Gam - muE1 - muN
       { aE1 := 1, aE2 := aE2, aE3 := 1, aC := 0, aN := 1,
         muE1 := muE1, muE23 := muE23, muC := 0, muN := muN,
         qE1 := 0, qE23 := muE23 * P.tauE2, qC := 0, qN := 0,
         h1 := h1, h2C := h2C, h2N := h2N, h3 := h3 }) := by rfl

lemma extPt7_def (P : HospitalParams) (Gam : ℝ) :
    extPt7 P Gam =
      (let H := (P.lam - Gam) / D678 P
       let h1 := c1Coeff P * H
       let h3 := c3Coeff P * H
       let h2C := P.pc * rho678 P * H
       let h2N := H - h2C
       let aE2 := 1 - Wrem678 P * H / ((1 - P.pc) * P.lam2 + P.b2 * h2N)
       let muE1 := P.lam1 + P.b1 * h1
       let muC := (P.lam2 * P.pc + P.b2 * h2C) * (P.p + (1 - P.p) * (1 - aE2))
       let muE23 := Gam - muE1 - muC
       { aE1 := 1, aE2 := aE2, aE3 := 1, aC := 1, aN := 0,
         muE1 := muE1, muE23 := muE23, muC := muC, muN := 0,
         qE1 := 0, qE23 := muE23 * P.tauE2, qC := 0, qN := 0,
         h1 := h1, h2C := h2C, h2N := h2N, h3 := h3 }) := by rfl

lemma extPt8_def (P : HospitalParams) (Gam : ℝ) :
    extPt8 P Gam =
      (let H := (P.lam - Gam) / D678 P
       let h1 := c1Coeff P * H
       let h3 := c3Coeff P * H
       let h2C := P.pc * H
       let h2N := (1 - P.pc) * H
       let aE2 := 1 - Wrem678 P * H / (P.lam2 + P.b2 * H)
       let muE1 := P.lam1 + P.b1 * h1
       let muE23 := Gam - muE1
       { aE1 := 1, aE2 := aE2, aE3 := 1, aC := 0, aN := 0,
         muE1 := muE1, muE23 := muE23, muC := 0, muN := 0,
         qE1 := 0, qE23 := muE23 * P.tauE2, qC := 0, qN := 0,
         h1 := h1, h2C := h2C, h2N := h2N, h3 := h3 }) := by rfl

lemma extPts6to8_def (P : HospitalParams) (Gam : ℝ) :
    extPts6to8 P Gam = [extPt6 P Gam, extPt7 P Gam, extPt8 P Gam] := by rfl

lemma mem_extPts6to8_iff {P : HospitalParams} {Gam : ℝ} {x : FluidState} :
    x ∈ extPts6to8 P Gam ↔ x = extPt6 P Gam ∨ x = extPt7 P Gam ∨ x = extPt8 P Gam := by
  simp [extPts6to8]

lemma extPt6_totalCap_eq (P : HospitalParams) (Gam : ℝ) :
    (extPt6 P Gam).totalCap = Gam := by
  rw [FluidState.totalCap_def]; dsimp [extPt6]; ring

lemma extPt7_totalCap_eq (P : HospitalParams) (Gam : ℝ) :
    (extPt7 P Gam).totalCap = Gam := by
  rw [FluidState.totalCap_def]; dsimp [extPt7]; ring

lemma extPt8_totalCap_eq (P : HospitalParams) (Gam : ℝ) :
    (extPt8 P Gam).totalCap = Gam := by
  rw [FluidState.totalCap_def]; dsimp [extPt8]; ring

lemma extPt6_obj_eq {P : HospitalParams} (hP : P.WellPosed) (Gam : ℝ) :
    objective P (extPt6 P Gam) = (K678 P / D678 P) * (P.lam - Gam) := by
  rw [objective_def, K678_def]
  dsimp [extPt6]
  have hD := (D678_pos hP).ne'
  field_simp [hD]
  ring

lemma extPt7_obj_eq {P : HospitalParams} (hP : P.WellPosed) (Gam : ℝ) :
    objective P (extPt7 P Gam) = (K678 P / D678 P) * (P.lam - Gam) := by
  rw [objective_def, K678_def]
  dsimp [extPt7]
  have hD := (D678_pos hP).ne'
  field_simp [hD]
  ring

lemma extPt8_obj_eq {P : HospitalParams} (hP : P.WellPosed) (Gam : ℝ) :
    objective P (extPt8 P Gam) = (K678 P / D678 P) * (P.lam - Gam) := by
  rw [objective_def, K678_def]
  dsimp [extPt8]
  have hD := (D678_pos hP).ne'
  field_simp [hD]
  ring

private lemma one_sub_pc_rho678_pos {P : HospitalParams} (hP : P.WellPosed) :
    0 < 1 - (1 - P.pc) * rho678 P := by
  have h1 : (1 - P.pc) * rho678 P ≤ 1 * rho678 P :=
    mul_le_mul_of_nonneg_right (by linarith [hP.pc_pos]) (rho678_nonneg hP)
  linarith [rho678_lt_one hP]

private lemma one_sub_one_sub_pc_rho678_pos {P : HospitalParams} (hP : P.WellPosed) :
    0 < 1 - P.pc * rho678 P := by
  have h1 : P.pc * rho678 P ≤ 1 * rho678 P :=
    mul_le_mul_of_nonneg_right hP.pc_lt_one.le (rho678_nonneg hP)
  linarith [rho678_lt_one hP]

private lemma rho678_mul_den2 {P : HospitalParams} (hP : P.WellPosed) :
    rho678 P * (P.sig2 + P.d23 + P.d21 + P.b2) = c1Coeff P * P.d12 + c3Coeff P * P.d32 := by
  rw [rho678_def, div_mul_cancel₀ _ (den2_678_pos hP).ne']

private lemma aE2_nonneg_iff_aux {W H C D B lam Gam lp gMin : ℝ}
    (hD : 0 < D) (hB : 0 < B) (hH_eq : H = (lam - Gam) / D)
    (hden : 0 < lp + C) (hWsub : W * H - C = B * H) (hgMin : gMin = lam - D * lp / B) :
    0 ≤ 1 - W * H / (lp + C) ↔ gMin ≤ Gam := by
  have h1 : 0 ≤ 1 - W * H / (lp + C) ↔ W * H ≤ lp + C := by
    rw [sub_nonneg, div_le_one hden]
  have h2 : W * H ≤ lp + C ↔ B * ((lam - Gam) / D) ≤ lp := by
    rw [← hH_eq, ← hWsub]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h3 : B * ((lam - Gam) / D) ≤ lp ↔ lam - Gam ≤ D * lp / B := by
    rw [mul_div_assoc', div_le_iff₀ hD, le_div_iff₀' hB]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, h2, h3, hgMin]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma aE2_bounds_iff_aux {W H C D B lam Gam lp gMin : ℝ}
    (hW : 0 < W) (hD : 0 < D) (hB : 0 < B) (hH_eq : H = (lam - Gam) / D)
    (hden : 0 < lp + C) (hWsub : W * H - C = B * H) (hgMin : gMin = lam - D * lp / B) :
    (0 ≤ 1 - W * H / (lp + C) ∧ 1 - W * H / (lp + C) < 1) ↔ gMin ≤ Gam ∧ Gam < lam := by
  have hlt : 1 - W * H / (lp + C) < 1 ↔ Gam < lam := by
    have hpos : 0 < W * H / (lp + C) ↔ 0 < H := by
      rw [div_pos_iff]
      exact ⟨fun h ↦ h.elim (fun a ↦ pos_of_mul_pos_right a.1 hW.le)
          (fun a ↦ absurd a.2 (not_lt_of_gt hden)),
        fun hH ↦ Or.inl ⟨mul_pos hW hH, hden⟩⟩
    have hgam : 0 < H ↔ Gam < lam := by
      rw [hH_eq, div_pos_iff]
      exact ⟨fun h ↦ h.elim (fun a ↦ by linarith) (fun a ↦ absurd a.2 (not_lt_of_gt hD)),
        fun hG ↦ Or.inl ⟨sub_pos.mpr hG, hD⟩⟩
    rw [sub_lt_self_iff]; exact hpos.trans hgam
  exact and_congr (aE2_nonneg_iff_aux hD hB hH_eq hden hWsub hgMin) hlt

private lemma muE23_nonneg_of_flowLP {P : HospitalParams} (hP : P.WellPosed) {x : FluidState}
    (hLP : flowLPEq P x) (ha2 : 0 ≤ x.aE2) (ha3 : 0 ≤ x.aE3) (haC : x.aC ≤ 1)
    (haN : x.aN ≤ 1) (hh2C : 0 ≤ x.h2C) (hh2N : 0 ≤ x.h2N) (hh3 : 0 ≤ x.h3) :
    0 ≤ x.muE23 := by
  rw [flowLPEq_def] at hLP
  have := sub_nonneg.mpr hP.p_le_one; have := hP.p_nonneg; have := hP.lam2_pos.le
  have := hP.b2_nonneg; have := hP.pc_pos.le; have := sub_nonneg.mpr hP.pc_lt_one.le
  have := hP.lam3_pos.le; have := hP.b3_nonneg; have := sub_nonneg.mpr haC
  have := sub_nonneg.mpr haN
  have h1 : 0 ≤ (1 - P.p) * (P.lam2 + P.b2 * x.h2C + P.b2 * x.h2N) * x.aE2 := by positivity
  have h2 : 0 ≤ (P.lam3 + P.b3 * x.h3) * x.aE3 := by positivity
  have h3 : 0 ≤ (P.p * P.lam2 * P.pc + P.p * P.b2 * x.h2C) * (1 - x.aC) * x.aE2 := by positivity
  have h4 : 0 ≤ (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * x.h2N) * (1 - x.aN) * x.aE2 := by
    positivity
  linarith

private lemma isFeasible_6to8_mk {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (ha1 : x.aE1 = 1) (ha2 : 0 ≤ x.aE2 ∧ x.aE2 < 1) (ha3 : x.aE3 = 1)
    (haC : 0 ≤ x.aC ∧ x.aC ≤ 1) (haN : 0 ≤ x.aN ∧ x.aN ≤ 1)
    (hmu : 0 ≤ x.muE1 ∧ 0 ≤ x.muE23 ∧ 0 ≤ x.muC ∧ 0 ≤ x.muN)
    (hq : x.qE1 = 0 ∧ x.qE23 = x.muE23 * P.tauE2 ∧ x.qC = 0 ∧ x.qN = 0)
    (hqCc : x.aC < 1 → x.muC = 0) (hqNc : x.aN < 1 → x.muN = 0)
    (hh : 0 ≤ x.h1 ∧ 0 ≤ x.h2C ∧ 0 ≤ x.h2N ∧ 0 ≤ x.h3)
    (hHP : flowHPEq P x) (hLP : flowLPEq P x) (hC : flowCEq P x) (hN : flowNEq P x)
    (hH1 : flowH1Eq P x) (hH2C : flowH2CEq P x) (hH2N : flowH2NEq P x) (hH3 : flowH3Eq P x)
    (hcap : x.totalCap ≤ Gam) : IsFeasible P Gam x :=
  { aE1_mem := ⟨by linarith, by linarith⟩, aE2_mem := ⟨ha2.1, ha2.2.le⟩
    aE3_mem := ⟨by linarith, by linarith⟩, aC_mem := haC, aN_mem := haN
    aE_order := ⟨by linarith, by linarith⟩
    hped_prio_aE := fun h ↦ absurd h (ha1 ▸ lt_irrefl _)
    hped_prio_mu := fun h ↦ absurd h (ha1 ▸ lt_irrefl _)
    lped_prio_aE := fun h ↦ absurd h (ha3 ▸ lt_irrefl _)
    mu_nonneg := hmu
    q_nonneg := ⟨hq.1.ge, hq.2.1.symm ▸ mul_nonneg hmu.2.1 hP.tauE2_pos.le, hq.2.2.1.ge,
      hq.2.2.2.ge⟩
    h_nonneg := hh, flowHP := hHP, flowLP := hLP, flowC := hC, flowN := hN
    flowH1 := hH1, flowH2C := hH2C, flowH2N := hH2N, flowH3 := hH3
    qE1_full := fun _ ↦ hq.1, qE1_cong := fun h ↦ absurd h (ha1 ▸ lt_irrefl _)
    qE23_full := fun h ↦ absurd h ha2.2.ne
    qE23_hped_cong := fun h ↦ absurd h (ha1 ▸ lt_irrefl _)
    qE23_s2_cong := fun _ _ ↦ hq.2.1, qE23_s3_cong := fun _ h ↦ absurd h (ha3 ▸ lt_irrefl _)
    qC_full := fun _ ↦ hq.2.2.1, qC_cong := fun h ↦ by rw [hq.2.2.1, hqCc h, zero_mul]
    qN_full := fun _ ↦ hq.2.2.2, qN_cong := fun h ↦ by rw [hq.2.2.2, hqNc h, zero_mul]
    cap_le := hcap }

lemma extPt6_aE2_iff {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hH : 0 ≤ (P.lam - Gam) / D678 P) :
    ((0 ≤ (extPt6 P Gam).aE2 ∧ (extPt6 P Gam).aE2 ≤ 1) ↔ gamMin6 P ≤ Gam) ∧
    ((0 ≤ (extPt6 P Gam).aE2 ∧ (extPt6 P Gam).aE2 < 1) ↔ gamMin6 P ≤ Gam ∧ Gam < P.lam) := by
  set H := (P.lam - Gam) / D678 P
  have hh2C : 0 ≤ H - (1 - P.pc) * rho678 P * H := by
    have : H - (1 - P.pc) * rho678 P * H = (1 - (1 - P.pc) * rho678 P) * H := by ring
    rw [this]; exact mul_nonneg (one_sub_pc_rho678_pos hP).le hH
  have hden : 0 < P.lam2 * P.pc + P.b2 * (H - (1 - P.pc) * rho678 P * H) :=
    add_pos_of_pos_of_nonneg (mul_pos hP.lam2_pos hP.pc_pos) (mul_nonneg hP.b2_nonneg hh2C)
  have ha_eq : (extPt6 P Gam).aE2 =
      1 - Wrem678 P * H / (P.lam2 * P.pc + P.b2 * (H - (1 - P.pc) * rho678 P * H)) := by
    change 1 - Wrem678 P * H / (P.pc * P.lam2 + P.b2 * (H - (1 - P.pc) * rho678 P * H)) = _
    rw [mul_comm P.pc P.lam2]
  rw [ha_eq]
  refine ⟨⟨fun h ↦ (aE2_nonneg_iff_aux (D678_pos hP) (denGam6_pos hP) rfl hden
      (by rw [Wrem678_def]; ring) (gamMin6_def P)).mp h.1, fun hmin ↦ ⟨(aE2_nonneg_iff_aux
      (D678_pos hP) (denGam6_pos hP) rfl hden (by rw [Wrem678_def]; ring)
      (gamMin6_def P)).mpr hmin, sub_le_self _ (div_nonneg (mul_nonneg (Wrem678_pos hP).le hH)
      hden.le)⟩⟩,
    aE2_bounds_iff_aux (Wrem678_pos hP) (D678_pos hP) (denGam6_pos hP) rfl hden
      (by rw [Wrem678_def]; ring) (gamMin6_def P)⟩

lemma extPt7_aE2_iff {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hH : 0 ≤ (P.lam - Gam) / D678 P) :
    ((0 ≤ (extPt7 P Gam).aE2 ∧ (extPt7 P Gam).aE2 ≤ 1) ↔ gamMin7 P ≤ Gam) ∧
    ((0 ≤ (extPt7 P Gam).aE2 ∧ (extPt7 P Gam).aE2 < 1) ↔ gamMin7 P ≤ Gam ∧ Gam < P.lam) := by
  set H := (P.lam - Gam) / D678 P
  have hh2N : 0 ≤ H - P.pc * rho678 P * H := by
    have : H - P.pc * rho678 P * H = (1 - P.pc * rho678 P) * H := by ring
    rw [this]; exact mul_nonneg (one_sub_one_sub_pc_rho678_pos hP).le hH
  have hden : 0 < P.lam2 * (1 - P.pc) + P.b2 * (H - P.pc * rho678 P * H) :=
    add_pos_of_pos_of_nonneg (mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one))
      (mul_nonneg hP.b2_nonneg hh2N)
  have ha_eq : (extPt7 P Gam).aE2 =
      1 - Wrem678 P * H / (P.lam2 * (1 - P.pc) + P.b2 * (H - P.pc * rho678 P * H)) := by
    change 1 - Wrem678 P * H / ((1 - P.pc) * P.lam2 + P.b2 * (H - P.pc * rho678 P * H)) = _
    rw [mul_comm (1 - P.pc) P.lam2]
  rw [ha_eq]
  refine ⟨⟨fun h ↦ (aE2_nonneg_iff_aux (D678_pos hP) (denGam7_pos hP) rfl hden
      (by rw [Wrem678_def]; ring) (gamMin7_def P)).mp h.1, fun hmin ↦ ⟨(aE2_nonneg_iff_aux
      (D678_pos hP) (denGam7_pos hP) rfl hden (by rw [Wrem678_def]; ring)
      (gamMin7_def P)).mpr hmin, sub_le_self _ (div_nonneg (mul_nonneg (Wrem678_pos hP).le hH)
      hden.le)⟩⟩,
    aE2_bounds_iff_aux (Wrem678_pos hP) (D678_pos hP) (denGam7_pos hP) rfl hden
      (by rw [Wrem678_def]; ring) (gamMin7_def P)⟩

lemma extPt8_aE2_iff {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hH : 0 ≤ (P.lam - Gam) / D678 P) :
    ((0 ≤ (extPt8 P Gam).aE2 ∧ (extPt8 P Gam).aE2 ≤ 1) ↔ gamMin8 P ≤ Gam) ∧
    ((0 ≤ (extPt8 P Gam).aE2 ∧ (extPt8 P Gam).aE2 < 1) ↔ gamMin8 P ≤ Gam ∧ Gam < P.lam) := by
  set H := (P.lam - Gam) / D678 P
  have hden : 0 < P.lam2 + P.b2 * H :=
    add_pos_of_pos_of_nonneg hP.lam2_pos (mul_nonneg hP.b2_nonneg hH)
  refine ⟨⟨fun h ↦ (aE2_nonneg_iff_aux (D678_pos hP) (denGam8_pos hP) rfl hden
      (by rw [Wrem678_def]; ring) (gamMin8_def P)).mp h.1, fun hmin ↦ ⟨(aE2_nonneg_iff_aux
      (D678_pos hP) (denGam8_pos hP) rfl hden (by rw [Wrem678_def]; ring)
      (gamMin8_def P)).mpr hmin, sub_le_self _ (div_nonneg (mul_nonneg (Wrem678_pos hP).le hH)
      hden.le)⟩⟩,
    aE2_bounds_iff_aux (Wrem678_pos hP) (D678_pos hP) (denGam8_pos hP) rfl hden
      (by rw [Wrem678_def]; ring) (gamMin8_def P)⟩

private lemma flowLPEq_of_other_flows {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hcap : x.totalCap = Gam) (hqC : x.qC = 0) (hqN : x.qN = 0)
    (hh1 : x.h1 = c1Coeff P * ((P.lam - Gam) / D678 P))
    (hh3 : x.h3 = c3Coeff P * ((P.lam - Gam) / D678 P))
    (hh2 : x.h2C + x.h2N = (P.lam - Gam) / D678 P)
    (hHP : flowHPEq P x) (hC : flowCEq P x) (hN : flowNEq P x)
    (h1 : flowH1Eq P x) (h2C : flowH2CEq P x) (h2N : flowH2NEq P x) (h3 : flowH3Eq P x) :
    flowLPEq P x := by
  have hD : (P.sig1 + P.d10) * x.h1 + P.sig2 * (x.h2C + x.h2N) + (P.d34 + P.sig3) * x.h3 =
      P.lam - Gam := by
    rw [hh1, hh3, hh2]
    have hmul : ((P.sig1 + P.d10) * c1Coeff P + P.sig2 + (P.d34 + P.sig3) * c3Coeff P) *
        ((P.lam - Gam) / D678 P) = P.lam - Gam := by
      rw [← D678_def, mul_div_cancel₀ _ (D678_pos hP).ne']
    linarith
  rw [flowHPEq_def, hqC, hqN] at hHP; rw [flowCEq_def] at hC; rw [flowNEq_def] at hN
  rw [flowH1Eq_def, hqC, hqN] at h1; rw [flowH2CEq_def] at h2C; rw [flowH2NEq_def] at h2N
  rw [flowH3Eq_def] at h3; rw [FluidState.totalCap_def] at hcap
  rw [HospitalParams.lam_def] at hD; rw [flowLPEq_def]
  linear_combination -hHP - hC - hN - h1 - h2C - h2N - h3 - hcap - hD

private lemma extPt_flows_core {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hle : Gam ≤ P.lam) {x : FluidState} (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1)
    (ha2 : 0 ≤ x.aE2 ∧ x.aE2 ≤ 1) (haC : x.aC ≤ 1) (haN : x.aN ≤ 1)
    (hqC : x.qC = 0) (hqN : x.qN = 0) (hcap : x.totalCap = Gam)
    (hh1 : x.h1 = c1Coeff P * ((P.lam - Gam) / D678 P))
    (hh3 : x.h3 = c3Coeff P * ((P.lam - Gam) / D678 P))
    (hh2 : x.h2C + x.h2N = (P.lam - Gam) / D678 P)
    (hh2C : 0 ≤ x.h2C) (hh2N : 0 ≤ x.h2N) (hmuE1 : x.muE1 = P.lam1 + P.b1 * x.h1)
    (hC : flowCEq P x) (hN : flowNEq P x) (h2C : flowH2CEq P x) (h2N : flowH2NEq P x) :
    (0 ≤ x.h1 ∧ 0 ≤ x.h2C ∧ 0 ≤ x.h2N ∧ 0 ≤ x.h3) ∧
      (0 ≤ x.muE1 ∧ 0 ≤ x.muE23) ∧
      (flowHPEq P x ∧ flowLPEq P x ∧ flowCEq P x ∧ flowNEq P x ∧
        flowH1Eq P x ∧ flowH2CEq P x ∧ flowH2NEq P x ∧ flowH3Eq P x) := by
  set H := (P.lam - Gam) / D678 P
  have hH : 0 ≤ H := div_nonneg (sub_nonneg.mpr hle) (D678_pos hP).le
  have h01 : 0 ≤ x.h1 := hh1 ▸ mul_nonneg (c1Coeff_nonneg hP) hH
  have h03 : 0 ≤ x.h3 := hh3 ▸ mul_nonneg (c3Coeff_nonneg hP) hH
  have hm1 : 0 ≤ x.muE1 := by linarith [hP.lam1_pos, mul_nonneg hP.b1_nonneg h01]
  have hHP : flowHPEq P x := by rw [flowHPEq_def, ha1, hqC, hqN, hmuE1]; ring
  have h1 : flowH1Eq P x := by
    rw [flowH1Eq_def, ha1, hh1]; linear_combination P.d21 * hh2 - H * c1Coeff_mul_den1 hP
  have h3 : flowH3Eq P x := by
    rw [flowH3Eq_def, ha3, hh3]; linear_combination P.d23 * hh2 - H * c3Coeff_mul_den3 hP
  have hLP := flowLPEq_of_other_flows hP hcap hqC hqN hh1 hh3 hh2 hHP hC hN h1 h2C h2N h3
  have hm23 := muE23_nonneg_of_flowLP hP hLP ha2.1 (ha3 ▸ zero_le_one) haC haN hh2C hh2N h03
  exact ⟨⟨h01, hh2C, hh2N, h03⟩, ⟨hm1, hm23⟩, hHP, hLP, hC, hN, h1, h2C, h2N, h3⟩

/-- Flow-balance and nonnegativity bundle for Combination `6`–`8` candidate extreme points. -/
abbrev extPtFlowsProp (P : HospitalParams) (x : FluidState) : Prop :=
  (0 ≤ x.aE2 ∧ x.aE2 ≤ 1) ∧ (0 ≤ x.h1 ∧ 0 ≤ x.h2C ∧ 0 ≤ x.h2N ∧ 0 ≤ x.h3) ∧
    (0 ≤ x.muE1 ∧ 0 ≤ x.muE23 ∧ 0 ≤ x.muC ∧ 0 ≤ x.muN) ∧
    (flowHPEq P x ∧ flowLPEq P x ∧ flowCEq P x ∧ flowNEq P x ∧
      flowH1Eq P x ∧ flowH2CEq P x ∧ flowH2NEq P x ∧ flowH3Eq P x)

lemma extPt6_flows {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hmin : gamMin6 P ≤ Gam) (hle : Gam ≤ P.lam) :
    extPtFlowsProp P (extPt6 P Gam) := by
  set H := (P.lam - Gam) / D678 P
  have hH : 0 ≤ H := div_nonneg (sub_nonneg.mpr hle) (D678_pos hP).le
  have ha2 := (extPt6_aE2_iff hP hH).1.mpr hmin
  have hh2N : 0 ≤ (extPt6 P Gam).h2N :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hP.pc_lt_one.le) (rho678_nonneg hP)) hH
  have hh2C : 0 ≤ (extPt6 P Gam).h2C := by
    rw [show (extPt6 P Gam).h2C = (1 - (1 - P.pc) * rho678 P) * H by dsimp [extPt6]; ring]
    exact mul_nonneg (one_sub_pc_rho678_pos hP).le hH
  have hdenC : 0 < P.pc * P.lam2 + P.b2 * (extPt6 P Gam).h2C :=
    add_pos_of_pos_of_nonneg (mul_pos hP.pc_pos hP.lam2_pos) (mul_nonneg hP.b2_nonneg hh2C)
  have hmul : (P.pc * P.lam2 + P.b2 * (extPt6 P Gam).h2C) * (1 - (extPt6 P Gam).aE2) =
      Wrem678 P * H := by
    have : 1 - (extPt6 P Gam).aE2 =
        Wrem678 P * H / (P.pc * P.lam2 + P.b2 * (extPt6 P Gam).h2C) := by
      dsimp [extPt6]; ring
    rw [this, mul_div_cancel₀ _ hdenC.ne']
  have hWrho := one_sub_rho678_mul hP; rw [← Wrem678_def] at hWrho
  have h2C : flowH2CEq P (extPt6 P Gam) := by
    rw [flowH2CEq_def]; dsimp [extPt6] at hmul ⊢
    linear_combination hmul - H * hWrho - P.pc * H * rho678_mul_den2 hP
  have h2N : flowH2NEq P (extPt6 P Gam) := by
    rw [flowH2NEq_def]; dsimp [extPt6]
    linear_combination -((1 - P.pc) * H * rho678_mul_den2 hP)
  have hmuN : 0 ≤ (extPt6 P Gam).muN := mul_nonneg
    (add_nonneg (mul_nonneg hP.lam2_pos.le (sub_nonneg.mpr hP.pc_lt_one.le))
      (mul_nonneg hP.b2_nonneg hh2N))
    (add_nonneg hP.p_nonneg (mul_nonneg (sub_nonneg.mpr hP.p_le_one) (sub_nonneg.mpr ha2.2)))
  obtain ⟨hh, ⟨hm1, hm23⟩, hfl⟩ := extPt_flows_core hP hle rfl rfl ha2 zero_le_one le_rfl
    rfl rfl (extPt6_totalCap_eq P Gam) rfl rfl (by dsimp [extPt6]; ring) hh2C hh2N rfl
    (by rw [flowCEq_def]; dsimp [extPt6]; ring) (by rw [flowNEq_def]; dsimp [extPt6]; ring) h2C h2N
  exact ⟨ha2, hh, ⟨hm1, hm23, le_rfl, hmuN⟩, hfl⟩

lemma extPt7_flows {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hmin : gamMin7 P ≤ Gam) (hle : Gam ≤ P.lam) :
    extPtFlowsProp P (extPt7 P Gam) := by
  set H := (P.lam - Gam) / D678 P
  have hH : 0 ≤ H := div_nonneg (sub_nonneg.mpr hle) (D678_pos hP).le
  have ha2 := (extPt7_aE2_iff hP hH).1.mpr hmin
  have hh2C : 0 ≤ (extPt7 P Gam).h2C := mul_nonneg (mul_nonneg hP.pc_pos.le (rho678_nonneg hP)) hH
  have hh2N : 0 ≤ (extPt7 P Gam).h2N := by
    rw [show (extPt7 P Gam).h2N = (1 - P.pc * rho678 P) * H by dsimp [extPt7]; ring]
    exact mul_nonneg (one_sub_one_sub_pc_rho678_pos hP).le hH
  have hdenN : 0 < (1 - P.pc) * P.lam2 + P.b2 * (extPt7 P Gam).h2N :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hP.pc_lt_one) hP.lam2_pos)
      (mul_nonneg hP.b2_nonneg hh2N)
  have hmul : ((1 - P.pc) * P.lam2 + P.b2 * (extPt7 P Gam).h2N) * (1 - (extPt7 P Gam).aE2) =
      Wrem678 P * H := by
    have : 1 - (extPt7 P Gam).aE2 =
        Wrem678 P * H / ((1 - P.pc) * P.lam2 + P.b2 * (extPt7 P Gam).h2N) := by
      dsimp [extPt7]; ring
    rw [this, mul_div_cancel₀ _ hdenN.ne']
  have hWrho := one_sub_rho678_mul hP; rw [← Wrem678_def] at hWrho
  have h2C : flowH2CEq P (extPt7 P Gam) := by
    rw [flowH2CEq_def]; dsimp [extPt7]; linear_combination -(P.pc * H * rho678_mul_den2 hP)
  have h2N : flowH2NEq P (extPt7 P Gam) := by
    rw [flowH2NEq_def]; dsimp [extPt7] at hmul ⊢
    linear_combination hmul - H * hWrho - (1 - P.pc) * H * rho678_mul_den2 hP
  have hmuC : 0 ≤ (extPt7 P Gam).muC := mul_nonneg
    (add_nonneg (mul_nonneg hP.lam2_pos.le hP.pc_pos.le) (mul_nonneg hP.b2_nonneg hh2C))
    (add_nonneg hP.p_nonneg (mul_nonneg (sub_nonneg.mpr hP.p_le_one) (sub_nonneg.mpr ha2.2)))
  obtain ⟨hh, ⟨hm1, hm23⟩, hfl⟩ := extPt_flows_core hP hle rfl rfl ha2 le_rfl zero_le_one
    rfl rfl (extPt7_totalCap_eq P Gam) rfl rfl (by dsimp [extPt7]; ring) hh2C hh2N rfl
    (by rw [flowCEq_def]; dsimp [extPt7]; ring) (by rw [flowNEq_def]; dsimp [extPt7]; ring) h2C h2N
  exact ⟨ha2, hh, ⟨hm1, hm23, hmuC, le_rfl⟩, hfl⟩

lemma extPt8_flows {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hmin : gamMin8 P ≤ Gam) (hle : Gam ≤ P.lam) :
    extPtFlowsProp P (extPt8 P Gam) := by
  set H := (P.lam - Gam) / D678 P
  have hH : 0 ≤ H := div_nonneg (sub_nonneg.mpr hle) (D678_pos hP).le
  have ha2 := (extPt8_aE2_iff hP hH).1.mpr hmin
  have hh2C : 0 ≤ (extPt8 P Gam).h2C := mul_nonneg hP.pc_pos.le hH
  have hh2N : 0 ≤ (extPt8 P Gam).h2N := mul_nonneg (sub_nonneg.mpr hP.pc_lt_one.le) hH
  have hden : 0 < P.lam2 + P.b2 * H :=
    add_pos_of_pos_of_nonneg hP.lam2_pos (mul_nonneg hP.b2_nonneg hH)
  have hmul : (P.lam2 + P.b2 * H) * (1 - (extPt8 P Gam).aE2) = Wrem678 P * H := by
    have : 1 - (extPt8 P Gam).aE2 = Wrem678 P * H / (P.lam2 + P.b2 * H) := by dsimp [extPt8]; ring
    rw [this, mul_div_cancel₀ _ hden.ne']
  have hWrho := one_sub_rho678_mul hP; rw [← Wrem678_def] at hWrho
  have h2C : flowH2CEq P (extPt8 P Gam) := by
    rw [flowH2CEq_def]; dsimp [extPt8] at hmul ⊢
    linear_combination P.pc * hmul - P.pc * H * hWrho - P.pc * H * rho678_mul_den2 hP
  have h2N : flowH2NEq P (extPt8 P Gam) := by
    rw [flowH2NEq_def]; dsimp [extPt8] at hmul ⊢
    linear_combination (1 - P.pc) * hmul - (1 - P.pc) * H * hWrho -
      (1 - P.pc) * H * rho678_mul_den2 hP
  obtain ⟨hh, ⟨hm1, hm23⟩, hfl⟩ := extPt_flows_core hP hle rfl rfl ha2 zero_le_one zero_le_one
    rfl rfl (extPt8_totalCap_eq P Gam) rfl rfl (by dsimp [extPt8]; ring) hh2C hh2N rfl
    (by rw [flowCEq_def]; dsimp [extPt8]; ring) (by rw [flowNEq_def]; dsimp [extPt8]; ring) h2C h2N
  exact ⟨ha2, hh, ⟨hm1, hm23, le_rfl, le_rfl⟩, hfl⟩

/-- Exact feasibility characterization of `extPt6 P Gam` in Combination `6`. -/
theorem isFeasibleIn_extPt6_iff {P : HospitalParams} (hP : P.WellPosed) (Gam : ℝ) :
    Combination.IsFeasibleIn P Gam .c6 (extPt6 P Gam) ↔ gamMin6 P ≤ Gam ∧ Gam < P.lam := by
  refine ⟨fun hx ↦ (extPt6_aE2_iff hP (by
      have : (extPt6 P Gam).h2C + (extPt6 P Gam).h2N = (P.lam - Gam) / D678 P := by
        dsimp [extPt6]; ring
      linarith [hx.1.h_nonneg.2.1, hx.1.h_nonneg.2.2.1])).2.mp hx.2.1.2.1, ?_⟩
  rintro ⟨hmin, hlt⟩
  have ha2 := (extPt6_aE2_iff hP (div_nonneg (sub_nonneg.mpr hlt.le) (D678_pos hP).le)).2.mpr
    ⟨hmin, hlt⟩
  obtain ⟨_, hh, hmu, h1, h2, h3, h4, h5, h6, h7, h8⟩ := extPt6_flows hP hmin hlt.le
  exact ⟨isFeasible_6to8_mk hP rfl ha2 rfl ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    hmu ⟨rfl, rfl, rfl, rfl⟩ (fun _ ↦ rfl) (fun h ↦ absurd h (by norm_num [extPt6]))
    hh h1 h2 h3 h4 h5 h6 h7 h8 (extPt6_totalCap_eq P Gam).le,
    ⟨⟨rfl, ha2, rfl⟩, ⟨⟨le_rfl, zero_lt_one⟩, rfl⟩⟩⟩

/-- Exact feasibility characterization of `extPt7 P Gam` in Combination `7`. -/
theorem isFeasibleIn_extPt7_iff {P : HospitalParams} (hP : P.WellPosed) (Gam : ℝ) :
    Combination.IsFeasibleIn P Gam .c7 (extPt7 P Gam) ↔ gamMin7 P ≤ Gam ∧ Gam < P.lam := by
  refine ⟨fun hx ↦ (extPt7_aE2_iff hP (by
      have : (extPt7 P Gam).h2C + (extPt7 P Gam).h2N = (P.lam - Gam) / D678 P := by
        dsimp [extPt7]; ring
      linarith [hx.1.h_nonneg.2.1, hx.1.h_nonneg.2.2.1])).2.mp hx.2.1.2.1, ?_⟩
  rintro ⟨hmin, hlt⟩
  have ha2 := (extPt7_aE2_iff hP (div_nonneg (sub_nonneg.mpr hlt.le) (D678_pos hP).le)).2.mpr
    ⟨hmin, hlt⟩
  obtain ⟨_, hh, hmu, h1, h2, h3, h4, h5, h6, h7, h8⟩ := extPt7_flows hP hmin hlt.le
  exact ⟨isFeasible_6to8_mk hP rfl ha2 rfl ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    hmu ⟨rfl, rfl, rfl, rfl⟩ (fun h ↦ absurd h (by norm_num [extPt7])) (fun _ ↦ rfl)
    hh h1 h2 h3 h4 h5 h6 h7 h8 (extPt7_totalCap_eq P Gam).le,
    ⟨⟨rfl, ha2, rfl⟩, ⟨rfl, ⟨le_rfl, zero_lt_one⟩⟩⟩⟩

/-- Exact feasibility characterization of `extPt8 P Gam` in Combination `8`. -/
theorem isFeasibleIn_extPt8_iff {P : HospitalParams} (hP : P.WellPosed) (Gam : ℝ) :
    Combination.IsFeasibleIn P Gam .c8 (extPt8 P Gam) ↔ gamMin8 P ≤ Gam ∧ Gam < P.lam := by
  refine ⟨fun hx ↦ (extPt8_aE2_iff hP (by
      have : (extPt8 P Gam).h2C + (extPt8 P Gam).h2N = (P.lam - Gam) / D678 P := by
        dsimp [extPt8]; ring
      linarith [hx.1.h_nonneg.2.1, hx.1.h_nonneg.2.2.1])).2.mp hx.2.1.2.1, ?_⟩
  rintro ⟨hmin, hlt⟩
  have ha2 := (extPt8_aE2_iff hP (div_nonneg (sub_nonneg.mpr hlt.le) (D678_pos hP).le)).2.mpr
    ⟨hmin, hlt⟩
  obtain ⟨_, hh, hmu, h1, h2, h3, h4, h5, h6, h7, h8⟩ := extPt8_flows hP hmin hlt.le
  exact ⟨isFeasible_6to8_mk hP rfl ha2 rfl ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
    hmu ⟨rfl, rfl, rfl, rfl⟩ (fun _ ↦ rfl) (fun _ ↦ rfl)
    hh h1 h2 h3 h4 h5 h6 h7 h8 (extPt8_totalCap_eq P Gam).le,
    ⟨⟨rfl, ha2, rfl⟩, ⟨⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_lt_one⟩⟩⟩⟩

/-! ### 3. Reduced Optimality, Nonconvexity, and Linear Frontier (`lem: 6to8extremepts`) -/

/-- When `alpha_1^E = 1`, `H_1` is strictly proportional to `H_2^C + H_2^N`. -/
lemma h1_eq_c1Coeff_of_aE1_eq_one {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) (ha1 : x.aE1 = 1) :
    x.h1 = c1Coeff P * (x.h2C + x.h2N) := by
  have h1 := hx.flowH1; rw [flowH1Eq_def, ha1] at h1
  rw [c1Coeff_def, div_mul_eq_mul_div, eq_div_iff (den1_678_pos hP).ne']; linarith

/-- When `alpha_3^E = 1`, `H_3` is strictly proportional to `H_2^C + H_2^N`. -/
lemma h3_eq_c3Coeff_of_aE3_eq_one {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) (ha3 : x.aE3 = 1) :
    x.h3 = c3Coeff P * (x.h2C + x.h2N) := by
  have h3 := hx.flowH3; rw [flowH3Eq_def, ha3] at h3
  rw [c3Coeff_def, div_mul_eq_mul_div, eq_div_iff (den3_678_pos hP).ne']; linarith

/-- Exact conservation identity for `H_2^C + H_2^N` when `alpha_1^E = alpha_3^E = 1`. -/
lemma h2_sum_eq_of_aE1_aE3_eq_one {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1) :
    x.h2C + x.h2N = (P.lam + (x.qC + x.qN) * P.d21 - x.totalCap) / D678 P := by
  have hcons := weighted_repo_conservation hx
  rw [h1_eq_c1Coeff_of_aE1_eq_one hP hx ha1, h3_eq_c3Coeff_of_aE3_eq_one hP hx ha3] at hcons
  rw [eq_div_iff (D678_pos hP).ne', D678_def]; linarith

/-- Exact objective formula for all feasible states with `alpha_1^E = alpha_3^E = 1`. -/
theorem objective_eq_of_aE1_aE3_eq_one {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1) :
    objective P x = (K678 P / D678 P) * (P.lam + (x.qC + x.qN) * P.d21 - x.totalCap) := by
  rw [objective_def, h1_eq_c1Coeff_of_aE1_eq_one hP hx ha1,
    h3_eq_c3Coeff_of_aE3_eq_one hP hx ha3]
  have hK : (P.d10 + P.s1 * P.sig1) * (c1Coeff P * (x.h2C + x.h2N)) +
      P.s2 * P.sig2 * x.h2C + P.s2 * P.sig2 * x.h2N +
      P.s3 * P.sig3 * (c3Coeff P * (x.h2C + x.h2N)) = K678 P * (x.h2C + x.h2N) := by
    rw [K678_def]; ring
  rw [hK, h2_sum_eq_of_aE1_aE3_eq_one hP hx ha1 ha3]; ring

/-- Lower bound `(K678 / D678) * (lam - Gam) <= objective P x` for `alpha_1^E = alpha_3^E = 1`. -/
theorem objective_ge_extObj678_of_aE1_aE3_eq_one {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {x : FluidState} (hx : IsFeasible P Gam x) (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1) :
    (K678 P / D678 P) * (P.lam - Gam) ≤ objective P x := by
  rw [objective_eq_of_aE1_aE3_eq_one hP hx ha1 ha3]
  have hq := mul_nonneg (add_nonneg hx.q_nonneg.2.2.1 hx.q_nonneg.2.2.2) hP.d21_nonneg
  exact mul_le_mul_of_nonneg_left (by linarith [hx.cap_le])
    (div_pos (K678_pos hP) (D678_pos hP)).le

lemma h2N_eq_of_aE1_aE3_aN_eq_one {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1)
    (haN : x.aN = 1) : x.h2N = (1 - P.pc) * rho678 P * (x.h2C + x.h2N) := by
  have h2N := hx.flowH2N; rw [flowH2NEq_def, haN, sub_self, mul_zero, zero_add] at h2N
  rw [h1_eq_c1Coeff_of_aE1_eq_one hP hx ha1, h3_eq_c3Coeff_of_aE3_eq_one hP hx ha3] at h2N
  have hmul : x.h2N * (P.sig2 + P.d23 + P.d21 + P.b2) =
      (1 - P.pc) * (rho678 P * (P.sig2 + P.d23 + P.d21 + P.b2)) * (x.h2C + x.h2N) := by
    rw [rho678_mul_den2 hP]; linarith
  exact mul_right_cancel₀ (den2_678_pos hP).ne' (by linarith)

lemma h2C_eq_of_aE1_aE3_aC_eq_one {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1)
    (haC : x.aC = 1) : x.h2C = P.pc * rho678 P * (x.h2C + x.h2N) := by
  have h2C := hx.flowH2C; rw [flowH2CEq_def, haC, sub_self, mul_zero, zero_add] at h2C
  rw [h1_eq_c1Coeff_of_aE1_eq_one hP hx ha1, h3_eq_c3Coeff_of_aE3_eq_one hP hx ha3] at h2C
  have hmul : x.h2C * (P.sig2 + P.d23 + P.d21 + P.b2) =
      P.pc * (rho678 P * (P.sig2 + P.d23 + P.d21 + P.b2)) * (x.h2C + x.h2N) := by
    rw [rho678_mul_den2 hP]; linarith
  exact mul_right_cancel₀ (den2_678_pos hP).ne' (by linarith)

lemma h2C_h2N_rel_of_zero_clinics {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) (haC : x.aC = 0) (haN : x.aN = 0) :
    (1 - P.pc) * x.h2C = P.pc * x.h2N := by
  have h2C := hx.flowH2C; rw [flowH2CEq_def, haC, sub_zero, mul_one] at h2C
  have h2N := hx.flowH2N; rw [flowH2NEq_def, haN, sub_zero, mul_one] at h2N
  have hpos : 0 < P.sig2 + P.d23 + P.d21 + P.b2 - P.b2 * (1 - x.aE2) := by
    have := mul_le_of_le_one_right hP.b2_nonneg (by linarith [hx.aE2_mem.1] : 1 - x.aE2 ≤ 1)
    linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
  have hmul : (P.sig2 + P.d23 + P.d21 + P.b2 - P.b2 * (1 - x.aE2)) *
      ((1 - P.pc) * x.h2C - P.pc * x.h2N) = 0 := by
    linear_combination -((1 - P.pc) * h2C - P.pc * h2N)
  linarith [(mul_eq_zero.mp hmul).resolve_left hpos.ne']

private lemma sum_flowH2_eq_Wrem {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1) :
    (P.pc * P.lam2 + x.h2C * P.b2) * (1 - x.aE2) * (1 - x.aC) +
      ((1 - P.pc) * P.lam2 + x.h2N * P.b2) * (1 - x.aE2) * (1 - x.aN) =
      Wrem678 P * (x.h2C + x.h2N) := by
  have h2C := hx.flowH2C; rw [flowH2CEq_def] at h2C
  have h2N := hx.flowH2N; rw [flowH2NEq_def] at h2N
  have h1 := h1_eq_c1Coeff_of_aE1_eq_one hP hx ha1
  have h3 := h3_eq_c3Coeff_of_aE3_eq_one hP hx ha3
  have hWrho := one_sub_rho678_mul hP; rw [← Wrem678_def] at hWrho
  rw [h1, h3] at h2C h2N
  linear_combination h2C + h2N + (x.h2C + x.h2N) * rho678_mul_den2 hP + (x.h2C + x.h2N) * hWrho

private lemma gamMin_le_of_mul_sum_le {P : HospitalParams} (hP : P.WellPosed)
    {Gam B lp gMin : ℝ} {x : FluidState} (hx : IsFeasible P Gam x) (ha1 : x.aE1 = 1)
    (ha3 : x.aE3 = 1) (hB : 0 < B) (hBle : B * (x.h2C + x.h2N) ≤ lp)
    (hg : gMin = P.lam - D678 P * lp / B) : gMin ≤ Gam := by
  have hD := D678_pos hP
  have hcons := h2_sum_eq_of_aE1_aE3_eq_one hP hx ha1 ha3
  have hH : (P.lam - Gam) / D678 P ≤ x.h2C + x.h2N := by
    rw [hcons]; refine div_le_div_of_nonneg_right ?_ hD.le
    linarith [hx.cap_le, mul_nonneg (add_nonneg hx.q_nonneg.2.2.1 hx.q_nonneg.2.2.2) hP.d21_nonneg]
  have hBmul := (mul_le_mul_of_nonneg_left hH hB.le).trans hBle
  rw [mul_div_assoc', div_le_iff₀ hD] at hBmul
  have hdiv : P.lam - Gam ≤ D678 P * lp / B := (le_div_iff₀' hB).mpr (by linarith)
  rw [hg]; linarith

/-- Necessary minimum capacity threshold for Combination `6`. -/
theorem gamMin6_le_of_isFeasibleIn_c6 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c6 x) : gamMin6 P ≤ Gam := by
  rcases hx with ⟨hxF, ⟨ha1, ha2, ha3⟩, haC, haN⟩
  have hsum := sum_flowH2_eq_Wrem hP hxF ha1 ha3
  rw [haN, sub_self, mul_zero, add_zero] at hsum
  have hh2N := h2N_eq_of_aE1_aE3_aN_eq_one hP hxF ha1 ha3 haN
  have h1a : (1 - x.aE2) * (1 - x.aC) ≤ 1 := by
    have := sub_nonneg.mpr ha2.2.le; have := sub_nonneg.mpr haC.2.le; nlinarith [ha2.1, haC.1]
  have hp : 0 ≤ P.pc * P.lam2 + x.h2C * P.b2 :=
    add_nonneg (mul_nonneg hP.pc_pos.le hP.lam2_pos.le) (mul_nonneg hxF.h_nonneg.2.1 hP.b2_nonneg)
  have hWle : Wrem678 P * (x.h2C + x.h2N) ≤ P.pc * P.lam2 + x.h2C * P.b2 := by
    rw [← hsum, mul_assoc]; exact mul_le_of_le_one_right hp h1a
  have hBle : (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * (1 - P.pc) * rho678 P) *
      (x.h2C + x.h2N) ≤ P.lam2 * P.pc := by
    rw [Wrem678_def] at hWle; linear_combination hWle - P.b2 * hh2N
  exact gamMin_le_of_mul_sum_le hP hxF ha1 ha3 (denGam6_pos hP) hBle (gamMin6_def P)

/-- Necessary minimum capacity threshold for Combination `7`. -/
theorem gamMin7_le_of_isFeasibleIn_c7 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c7 x) : gamMin7 P ≤ Gam := by
  rcases hx with ⟨hxF, ⟨ha1, ha2, ha3⟩, haC, haN⟩
  have hsum := sum_flowH2_eq_Wrem hP hxF ha1 ha3
  rw [haC, sub_self, mul_zero, zero_add] at hsum
  have hh2C := h2C_eq_of_aE1_aE3_aC_eq_one hP hxF ha1 ha3 haC
  have h1a : (1 - x.aE2) * (1 - x.aN) ≤ 1 := by
    have := sub_nonneg.mpr ha2.2.le; have := sub_nonneg.mpr haN.2.le; nlinarith [ha2.1, haN.1]
  have hp : 0 ≤ (1 - P.pc) * P.lam2 + x.h2N * P.b2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hP.pc_lt_one.le) hP.lam2_pos.le)
      (mul_nonneg hxF.h_nonneg.2.2.1 hP.b2_nonneg)
  have hWle : Wrem678 P * (x.h2C + x.h2N) ≤ (1 - P.pc) * P.lam2 + x.h2N * P.b2 := by
    rw [← hsum, mul_assoc]; exact mul_le_of_le_one_right hp h1a
  have hBle : (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * P.pc * rho678 P) *
      (x.h2C + x.h2N) ≤ P.lam2 * (1 - P.pc) := by
    rw [Wrem678_def] at hWle; linear_combination hWle - P.b2 * hh2C
  exact gamMin_le_of_mul_sum_le hP hxF ha1 ha3 (denGam7_pos hP) hBle (gamMin7_def P)

/-- Necessary minimum capacity threshold for Combination `8`. -/
theorem gamMin8_le_of_isFeasibleIn_c8 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c8 x) : gamMin8 P ≤ Gam := by
  rcases hx with ⟨hxF, ⟨ha1, ha2, ha3⟩, haC, haN⟩
  have hsum := sum_flowH2_eq_Wrem hP hxF ha1 ha3
  have h1C : (1 - x.aE2) * (1 - x.aC) ≤ 1 := by
    have := sub_nonneg.mpr ha2.2.le; have := sub_nonneg.mpr haC.2.le; nlinarith [ha2.1, haC.1]
  have h1N : (1 - x.aE2) * (1 - x.aN) ≤ 1 := by
    have := sub_nonneg.mpr ha2.2.le; have := sub_nonneg.mpr haN.2.le; nlinarith [ha2.1, haN.1]
  have hpC : 0 ≤ P.pc * P.lam2 + x.h2C * P.b2 :=
    add_nonneg (mul_nonneg hP.pc_pos.le hP.lam2_pos.le) (mul_nonneg hxF.h_nonneg.2.1 hP.b2_nonneg)
  have hpN : 0 ≤ (1 - P.pc) * P.lam2 + x.h2N * P.b2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hP.pc_lt_one.le) hP.lam2_pos.le)
      (mul_nonneg hxF.h_nonneg.2.2.1 hP.b2_nonneg)
  have hWle : Wrem678 P * (x.h2C + x.h2N) ≤
      (P.pc * P.lam2 + x.h2C * P.b2) + ((1 - P.pc) * P.lam2 + x.h2N * P.b2) := by
    rw [← hsum]; exact add_le_add (by rw [mul_assoc]; exact mul_le_of_le_one_right hpC h1C)
      (by rw [mul_assoc]; exact mul_le_of_le_one_right hpN h1N)
  have hBle : (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P) * (x.h2C + x.h2N) ≤ P.lam2 := by
    rw [Wrem678_def] at hWle; linarith
  exact gamMin_le_of_mul_sum_le hP hxF ha1 ha3 (denGam8_pos hP) hBle (gamMin8_def P)

/-- `extPt6 P Gam` is candidate-optimal in Combination `6` (`lem: 6to8extremepts`). -/
theorem isCandidateOpt_extPt6 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hmin : gamMin6 P ≤ Gam) (hlt : Gam < P.lam) :
    Combination.IsCandidateOpt P Gam .c6 (extPt6 P Gam) :=
  ⟨(isFeasibleIn_extPt6_iff hP Gam).mpr ⟨hmin, hlt⟩, fun _ hy ↦
    (extPt6_obj_eq hP Gam).symm ▸
      objective_ge_extObj678_of_aE1_aE3_eq_one hP hy.1 hy.2.1.1 hy.2.1.2.2⟩

/-- `extPt7 P Gam` is candidate-optimal in Combination `7` (`lem: 6to8extremepts`). -/
theorem isCandidateOpt_extPt7 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hmin : gamMin7 P ≤ Gam) (hlt : Gam < P.lam) :
    Combination.IsCandidateOpt P Gam .c7 (extPt7 P Gam) :=
  ⟨(isFeasibleIn_extPt7_iff hP Gam).mpr ⟨hmin, hlt⟩, fun _ hy ↦
    (extPt7_obj_eq hP Gam).symm ▸
      objective_ge_extObj678_of_aE1_aE3_eq_one hP hy.1 hy.2.1.1 hy.2.1.2.2⟩

/-- `extPt8 P Gam` is candidate-optimal in Combination `8` (`lem: 6to8extremepts`). -/
theorem isCandidateOpt_extPt8 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hmin : gamMin8 P ≤ Gam) (hlt : Gam < P.lam) :
    Combination.IsCandidateOpt P Gam .c8 (extPt8 P Gam) :=
  ⟨(isFeasibleIn_extPt8_iff hP Gam).mpr ⟨hmin, hlt⟩, fun _ hy ↦
    (extPt8_obj_eq hP Gam).symm ▸
      objective_ge_extObj678_of_aE1_aE3_eq_one hP hy.1 hy.2.1.1 hy.2.1.2.2⟩

private lemma mu_pos_of_a_pos {p lam b h a2 a mu : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hl : 0 < lam) (hb : 0 ≤ b) (hh : 0 ≤ h) (ha2 : a2 < 1) (ha : 0 < a)
    (hflow : a * (p * lam + p * b * h + ((1 - p) * lam + (1 - p) * b * h) * (1 - a2)) - mu = 0) :
    0 < mu := by
  have h1 : 0 < p + (1 - p) * (1 - a2) := by
    rcases eq_or_lt_of_le hp1 with rfl | hplt
    · norm_num
    · have := mul_pos (sub_pos.mpr hplt) (sub_pos.mpr ha2); linarith
  have h2 : 0 < lam + b * h := by nlinarith
  have hfac : p * lam + p * b * h + ((1 - p) * lam + (1 - p) * b * h) * (1 - a2) =
      (p + (1 - p) * (1 - a2)) * (lam + b * h) := by ring
  rw [hfac] at hflow; linarith [mul_pos ha (mul_pos h1 h2)]

/-- Reducing `alpha^C` to `0` dominates every Combination-`6` feasible state when `Gam < lam`. -/
theorem comb6_reduce_aC_zero {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c6 x) :
    Combination.IsCandidateOpt P Gam .c6 (extPt6 P Gam) ∧
      objective P (extPt6 P Gam) ≤ objective P x ∧
      (0 < P.d21 → 0 < x.aC → objective P (extPt6 P Gam) < objective P x) := by
  have hopt := isCandidateOpt_extPt6 hP (gamMin6_le_of_isFeasibleIn_c6 hP hx) hlt
  refine ⟨hopt, hopt.2 x hx, fun hd21 haC ↦ ?_⟩
  have hmuC : 0 < x.muC := mu_pos_of_a_pos hP.p_nonneg hP.p_le_one (mul_pos hP.lam2_pos hP.pc_pos)
    hP.b2_nonneg hx.1.h_nonneg.2.1 hx.2.1.2.1.2 haC
    (by simpa [mul_assoc, flowCEq_def] using hx.1.flowC)
  have hqC : 0 < x.qC := by rw [hx.1.qC_cong hx.2.2.1.2]; exact mul_pos hmuC hP.tauC_pos
  rw [extPt6_obj_eq hP Gam, objective_eq_of_aE1_aE3_eq_one hP hx.1 hx.2.1.1 hx.2.1.2.2]
  exact mul_lt_mul_of_pos_left
    (by nlinarith [hx.1.cap_le, hx.1.q_nonneg.2.2.2, mul_pos hqC hd21])
    (div_pos (K678_pos hP) (D678_pos hP))

/-- Reducing `alpha^N` to `0` dominates every Combination-`7` feasible state when `Gam < lam`. -/
theorem comb7_reduce_aN_zero {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c7 x) :
    Combination.IsCandidateOpt P Gam .c7 (extPt7 P Gam) ∧
      objective P (extPt7 P Gam) ≤ objective P x ∧
      (0 < P.d21 → 0 < x.aN → objective P (extPt7 P Gam) < objective P x) := by
  have hopt := isCandidateOpt_extPt7 hP (gamMin7_le_of_isFeasibleIn_c7 hP hx) hlt
  refine ⟨hopt, hopt.2 x hx, fun hd21 haN ↦ ?_⟩
  have hmuN : 0 < x.muN := mu_pos_of_a_pos hP.p_nonneg hP.p_le_one
    (mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one)) hP.b2_nonneg hx.1.h_nonneg.2.2.1
    hx.2.1.2.1.2 haN (by simpa [mul_assoc, flowNEq_def] using hx.1.flowN)
  have hqN : 0 < x.qN := by rw [hx.1.qN_cong hx.2.2.2.2]; exact mul_pos hmuN (tauN_pos hP)
  rw [extPt7_obj_eq hP Gam, objective_eq_of_aE1_aE3_eq_one hP hx.1 hx.2.1.1 hx.2.1.2.2]
  exact mul_lt_mul_of_pos_left
    (by nlinarith [hx.1.cap_le, hx.1.q_nonneg.2.2.1, mul_pos hqN hd21])
    (div_pos (K678_pos hP) (D678_pos hP))

/-- Reducing `(alpha^C, alpha^N)` to `(0, 0)` dominates Combination `8` when `Gam < lam`. -/
theorem comb8_reduce_aC_aN_zero {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c8 x) :
    Combination.IsCandidateOpt P Gam .c8 (extPt8 P Gam) ∧
      objective P (extPt8 P Gam) ≤ objective P x ∧
      (0 < P.d21 → (0 < x.aC ∨ 0 < x.aN) → objective P (extPt8 P Gam) < objective P x) := by
  have hopt := isCandidateOpt_extPt8 hP (gamMin8_le_of_isFeasibleIn_c8 hP hx) hlt
  refine ⟨hopt, hopt.2 x hx, fun hd21 ha ↦ ?_⟩
  have hq : 0 < x.qC + x.qN := by
    rcases ha with haC | haN
    · have hmuC : 0 < x.muC := mu_pos_of_a_pos hP.p_nonneg hP.p_le_one
        (mul_pos hP.lam2_pos hP.pc_pos) hP.b2_nonneg hx.1.h_nonneg.2.1 hx.2.1.2.1.2 haC
        (by simpa [mul_assoc, flowCEq_def] using hx.1.flowC)
      linarith [hx.1.q_nonneg.2.2.2,
        show x.qC = x.muC * P.tauC from hx.1.qC_cong hx.2.2.1.2, mul_pos hmuC hP.tauC_pos]
    · have hmuN : 0 < x.muN := mu_pos_of_a_pos hP.p_nonneg hP.p_le_one
        (mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one)) hP.b2_nonneg hx.1.h_nonneg.2.2.1
        hx.2.1.2.1.2 haN (by simpa [mul_assoc, flowNEq_def] using hx.1.flowN)
      linarith [hx.1.q_nonneg.2.2.1,
        show x.qN = x.muN * P.tauN from hx.1.qN_cong hx.2.2.2.2, mul_pos hmuN (tauN_pos hP)]
  rw [extPt8_obj_eq hP Gam, objective_eq_of_aE1_aE3_eq_one hP hx.1 hx.2.1.1 hx.2.1.2.2]
  exact mul_lt_mul_of_pos_left (by nlinarith [hx.1.cap_le, mul_pos hq hd21])
    (div_pos (K678_pos hP) (D678_pos hP))

private lemma totalCap_eq_of_obj_eq {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1)
    (hqC : x.qC = 0) (hqN : x.qN = 0)
    (hobj : objective P x = (K678 P / D678 P) * (P.lam - Gam)) : x.totalCap = Gam := by
  rw [objective_eq_of_aE1_aE3_eq_one hP hx ha1 ha3, hqC, hqN, add_zero, zero_mul, add_zero] at hobj
  linarith [mul_left_cancel₀ (div_pos (K678_pos hP) (D678_pos hP)).ne' hobj]

private lemma eq_extPt_common {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x y : FluidState}
    (hx : IsFeasible P Gam x) (ha1 : x.aE1 = 1) (ha3 : x.aE3 = 1) (ha2lt : x.aE2 < 1)
    (hqC : x.qC = 0) (hqN : x.qN = 0) (hcap : x.totalCap = Gam)
    (hy1 : y.aE1 = 1) (hy3 : y.aE3 = 1) (hyh1 : y.h1 = c1Coeff P * ((P.lam - Gam) / D678 P))
    (hyh3 : y.h3 = c3Coeff P * ((P.lam - Gam) / D678 P)) (hymu1 : y.muE1 = P.lam1 + P.b1 * y.h1)
    (hycap : y.totalCap = Gam) (hyq : y.qE1 = 0 ∧ y.qE23 = y.muE23 * P.tauE2 ∧ y.qC = 0 ∧ y.qN = 0)
    (ha2 : x.aE2 = y.aE2) (haC : x.aC = y.aC) (haN : x.aN = y.aN)
    (hmuC : x.muC = y.muC) (hmuN : x.muN = y.muN) (hh2C : x.h2C = y.h2C) (hh2N : x.h2N = y.h2N) :
    x = y := by
  have hsum := h2_sum_eq_of_aE1_aE3_eq_one hP hx ha1 ha3
  rw [hqC, hqN, hcap, add_zero, zero_mul, add_zero] at hsum
  have hh1 : x.h1 = y.h1 := by rw [h1_eq_c1Coeff_of_aE1_eq_one hP hx ha1, hsum, hyh1]
  have hh3 : x.h3 = y.h3 := by rw [h3_eq_c3Coeff_of_aE3_eq_one hP hx ha3, hsum, hyh3]
  have hmuE1 : x.muE1 = y.muE1 := by
    have h := hx.flowHP; rw [flowHPEq_def, ha1, hqC, hqN] at h; rw [hymu1, ← hh1]; linarith
  have hmuE23 : x.muE23 = y.muE23 := by
    rw [FluidState.totalCap_def] at hcap hycap; linarith
  have hqE1 : x.qE1 = y.qE1 := (hx.qE1_full ha1).trans hyq.1.symm
  have hqE23 : x.qE23 = y.qE23 :=
    (hx.qE23_s2_cong ha3 ha2lt).trans (hyq.2.1 ▸ congrArg (· * P.tauE2) hmuE23)
  ext <;> simp only [*]

/-- Uniqueness of the Combination-`6` candidate optimal extreme point (`lem: 6to8extremepts`). -/
theorem eq_extPt6_of_isCandidateOpt {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsCandidateOpt P Gam .c6 x)
    (hcond : 0 < P.d21 ∨ (x.aC = 0 ∧ x.totalCap = Gam)) : x = extPt6 P Gam := by
  have hxF := hx.1.1; obtain ⟨ha1, ha2, ha3⟩ := hx.1.2.1; obtain ⟨haC, haN⟩ := hx.1.2.2
  have haC_cap : x.aC = 0 ∧ x.totalCap = Gam := by
    rcases hcond with hd21 | h
    · have hred := comb6_reduce_aC_zero hP hlt hx.1
      have hopt : objective P (extPt6 P Gam) = objective P x :=
        le_antisymm hred.2.1 (hx.2 _ hred.1.1)
      have haC0 : x.aC = 0 := by_contra fun hne ↦
        absurd (hred.2.2 hd21 (lt_of_le_of_ne haC.1 (Ne.symm hne))) hopt.symm.not_gt
      have hmuC : x.muC = 0 := by have h := hxF.flowC; rw [flowCEq_def, haC0] at h; linarith
      exact ⟨haC0, totalCap_eq_of_obj_eq hP hxF ha1 ha3 (by rw [hxF.qC_cong haC.2, hmuC, zero_mul])
        (hxF.qN_full haN) (hopt.symm.trans (extPt6_obj_eq hP Gam))⟩
    · exact h
  have hmuC : x.muC = 0 := by have h := hxF.flowC; rw [flowCEq_def, haC_cap.1] at h; linarith
  have hqC : x.qC = 0 := by rw [hxF.qC_cong haC.2, hmuC, zero_mul]
  have hqN : x.qN = 0 := hxF.qN_full haN
  have hsum := h2_sum_eq_of_aE1_aE3_eq_one hP hxF ha1 ha3
  rw [hqC, hqN, haC_cap.2, add_zero, zero_mul, add_zero] at hsum
  have hh2N : x.h2N = (extPt6 P Gam).h2N := by
    rw [h2N_eq_of_aE1_aE3_aN_eq_one hP hxF ha1 ha3 haN, hsum]; rfl
  have hh2C : x.h2C = (extPt6 P Gam).h2C := by dsimp [extPt6] at hh2N ⊢; linarith
  have hW := sum_flowH2_eq_Wrem hP hxF ha1 ha3
  rw [haC_cap.1, haN, sub_zero, sub_self, mul_one, mul_zero, add_zero] at hW
  have hdenC : 0 < P.pc * P.lam2 + x.h2C * P.b2 :=
    add_pos_of_pos_of_nonneg (mul_pos hP.pc_pos hP.lam2_pos)
      (mul_nonneg hxF.h_nonneg.2.1 hP.b2_nonneg)
  have ha2_eq : x.aE2 = (extPt6 P Gam).aE2 := by
    have h1a : 1 - x.aE2 = Wrem678 P * (x.h2C + x.h2N) / (P.pc * P.lam2 + x.h2C * P.b2) :=
      eq_div_of_mul_eq hdenC.ne' (by linarith)
    change _ = 1 - Wrem678 P * ((P.lam - Gam) / D678 P) /
      (P.pc * P.lam2 + P.b2 * (extPt6 P Gam).h2C)
    rw [← hh2C, ← hsum, mul_comm P.b2 x.h2C]; linarith
  have hmuN : x.muN = (extPt6 P Gam).muN := by
    have h := hxF.flowN; rw [flowNEq_def, haN] at h
    change x.muN = (P.lam2 * (1 - P.pc) + P.b2 * (extPt6 P Gam).h2N) *
      (P.p + (1 - P.p) * (1 - (extPt6 P Gam).aE2))
    rw [← ha2_eq, ← hh2N]; linarith
  exact eq_extPt_common hP hxF ha1 ha3 ha2.2 hqC hqN haC_cap.2 rfl rfl rfl rfl rfl
    (extPt6_totalCap_eq P Gam) ⟨rfl, rfl, rfl, rfl⟩ ha2_eq haC_cap.1 haN hmuC hmuN hh2C hh2N

/-- Uniqueness of the Combination-`7` candidate optimal extreme point (`lem: 6to8extremepts`). -/
theorem eq_extPt7_of_isCandidateOpt {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsCandidateOpt P Gam .c7 x)
    (hcond : 0 < P.d21 ∨ (x.aN = 0 ∧ x.totalCap = Gam)) : x = extPt7 P Gam := by
  have hxF := hx.1.1; obtain ⟨ha1, ha2, ha3⟩ := hx.1.2.1; obtain ⟨haC, haN⟩ := hx.1.2.2
  have haN_cap : x.aN = 0 ∧ x.totalCap = Gam := by
    rcases hcond with hd21 | h
    · have hred := comb7_reduce_aN_zero hP hlt hx.1
      have hopt : objective P (extPt7 P Gam) = objective P x :=
        le_antisymm hred.2.1 (hx.2 _ hred.1.1)
      have haN0 : x.aN = 0 := by_contra fun hne ↦
        absurd (hred.2.2 hd21 (lt_of_le_of_ne haN.1 (Ne.symm hne))) hopt.symm.not_gt
      have hmuN : x.muN = 0 := by have h := hxF.flowN; rw [flowNEq_def, haN0] at h; linarith
      exact ⟨haN0, totalCap_eq_of_obj_eq hP hxF ha1 ha3 (hxF.qC_full haC)
        (by rw [hxF.qN_cong haN.2, hmuN, zero_mul]) (hopt.symm.trans (extPt7_obj_eq hP Gam))⟩
    · exact h
  have hmuN : x.muN = 0 := by have h := hxF.flowN; rw [flowNEq_def, haN_cap.1] at h; linarith
  have hqC : x.qC = 0 := hxF.qC_full haC
  have hqN : x.qN = 0 := by rw [hxF.qN_cong haN.2, hmuN, zero_mul]
  have hsum := h2_sum_eq_of_aE1_aE3_eq_one hP hxF ha1 ha3
  rw [hqC, hqN, haN_cap.2, add_zero, zero_mul, add_zero] at hsum
  have hh2C : x.h2C = (extPt7 P Gam).h2C := by
    rw [h2C_eq_of_aE1_aE3_aC_eq_one hP hxF ha1 ha3 haC, hsum]; rfl
  have hh2N : x.h2N = (extPt7 P Gam).h2N := by dsimp [extPt7] at hh2C ⊢; linarith
  have hW := sum_flowH2_eq_Wrem hP hxF ha1 ha3
  rw [haC, haN_cap.1, sub_self, mul_zero, zero_add, sub_zero, mul_one] at hW
  have hdenN : 0 < (1 - P.pc) * P.lam2 + x.h2N * P.b2 :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hP.pc_lt_one) hP.lam2_pos)
      (mul_nonneg hxF.h_nonneg.2.2.1 hP.b2_nonneg)
  have ha2_eq : x.aE2 = (extPt7 P Gam).aE2 := by
    have h1a : 1 - x.aE2 = Wrem678 P * (x.h2C + x.h2N) / ((1 - P.pc) * P.lam2 + x.h2N * P.b2) :=
      eq_div_of_mul_eq hdenN.ne' (by linarith)
    change _ = 1 - Wrem678 P * ((P.lam - Gam) / D678 P) /
      ((1 - P.pc) * P.lam2 + P.b2 * (extPt7 P Gam).h2N)
    rw [← hh2N, ← hsum, mul_comm P.b2 x.h2N]; linarith
  have hmuC : x.muC = (extPt7 P Gam).muC := by
    have h := hxF.flowC; rw [flowCEq_def, haC] at h
    change x.muC = (P.lam2 * P.pc + P.b2 * (extPt7 P Gam).h2C) *
      (P.p + (1 - P.p) * (1 - (extPt7 P Gam).aE2))
    rw [← ha2_eq, ← hh2C]; linarith
  exact eq_extPt_common hP hxF ha1 ha3 ha2.2 hqC hqN haN_cap.2 rfl rfl rfl rfl rfl
    (extPt7_totalCap_eq P Gam) ⟨rfl, rfl, rfl, rfl⟩ ha2_eq haC haN_cap.1 hmuC hmuN hh2C hh2N

/-- Uniqueness of the Combination-`8` candidate optimal extreme point (`lem: 6to8extremepts`). -/
theorem eq_extPt8_of_isCandidateOpt {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsCandidateOpt P Gam .c8 x)
    (hcond : 0 < P.d21 ∨ (x.aC = 0 ∧ x.aN = 0 ∧ x.totalCap = Gam)) : x = extPt8 P Gam := by
  have hxF := hx.1.1; obtain ⟨ha1, ha2, ha3⟩ := hx.1.2.1; obtain ⟨haC, haN⟩ := hx.1.2.2
  have ha_cap : x.aC = 0 ∧ x.aN = 0 ∧ x.totalCap = Gam := by
    rcases hcond with hd21 | h
    · have hred := comb8_reduce_aC_aN_zero hP hlt hx.1
      have hopt : objective P (extPt8 P Gam) = objective P x :=
        le_antisymm hred.2.1 (hx.2 _ hred.1.1)
      have haC0 : x.aC = 0 := by_contra fun hne ↦
        absurd (hred.2.2 hd21 (.inl (lt_of_le_of_ne haC.1 (Ne.symm hne)))) hopt.symm.not_gt
      have haN0 : x.aN = 0 := by_contra fun hne ↦
        absurd (hred.2.2 hd21 (.inr (lt_of_le_of_ne haN.1 (Ne.symm hne)))) hopt.symm.not_gt
      have hmuC : x.muC = 0 := by have h := hxF.flowC; rw [flowCEq_def, haC0] at h; linarith
      have hmuN : x.muN = 0 := by have h := hxF.flowN; rw [flowNEq_def, haN0] at h; linarith
      exact ⟨haC0, haN0, totalCap_eq_of_obj_eq hP hxF ha1 ha3
        (by rw [hxF.qC_cong haC.2, hmuC, zero_mul]) (by rw [hxF.qN_cong haN.2, hmuN, zero_mul])
        (hopt.symm.trans (extPt8_obj_eq hP Gam))⟩
    · exact h
  have hmuC : x.muC = 0 := by have h := hxF.flowC; rw [flowCEq_def, ha_cap.1] at h; linarith
  have hmuN : x.muN = 0 := by have h := hxF.flowN; rw [flowNEq_def, ha_cap.2.1] at h; linarith
  have hqC : x.qC = 0 := by rw [hxF.qC_cong haC.2, hmuC, zero_mul]
  have hqN : x.qN = 0 := by rw [hxF.qN_cong haN.2, hmuN, zero_mul]
  have hsum := h2_sum_eq_of_aE1_aE3_eq_one hP hxF ha1 ha3
  rw [hqC, hqN, ha_cap.2.2, add_zero, zero_mul, add_zero] at hsum
  have hrel := h2C_h2N_rel_of_zero_clinics hP hxF ha_cap.1 ha_cap.2.1
  have hh2C : x.h2C = (extPt8 P Gam).h2C := by
    change x.h2C = P.pc * ((P.lam - Gam) / D678 P); linear_combination hrel + P.pc * hsum
  have hh2N : x.h2N = (extPt8 P Gam).h2N := by
    change x.h2N = (1 - P.pc) * ((P.lam - Gam) / D678 P)
    linear_combination -hrel + (1 - P.pc) * hsum
  have hW := sum_flowH2_eq_Wrem hP hxF ha1 ha3
  rw [ha_cap.1, ha_cap.2.1, sub_zero, mul_one, mul_one] at hW
  have hden : 0 < P.lam2 + P.b2 * (x.h2C + x.h2N) :=
    add_pos_of_pos_of_nonneg hP.lam2_pos
      (mul_nonneg hP.b2_nonneg (add_nonneg hxF.h_nonneg.2.1 hxF.h_nonneg.2.2.1))
  have ha2_eq : x.aE2 = (extPt8 P Gam).aE2 := by
    have hsum_coef : (P.pc * P.lam2 + x.h2C * P.b2) * (1 - x.aE2) +
        ((1 - P.pc) * P.lam2 + x.h2N * P.b2) * (1 - x.aE2) =
        (P.lam2 + P.b2 * (x.h2C + x.h2N)) * (1 - x.aE2) := by ring
    have h1a : 1 - x.aE2 = Wrem678 P * (x.h2C + x.h2N) / (P.lam2 + P.b2 * (x.h2C + x.h2N)) :=
      eq_div_of_mul_eq hden.ne' (by linarith)
    change _ = 1 - Wrem678 P * ((P.lam - Gam) / D678 P) /
      (P.lam2 + P.b2 * ((P.lam - Gam) / D678 P))
    rw [← hsum]; linarith
  exact eq_extPt_common hP hxF ha1 ha3 ha2.2 hqC hqN ha_cap.2.2 rfl rfl rfl rfl rfl
    (extPt8_totalCap_eq P Gam) ⟨rfl, rfl, rfl, rfl⟩ ha2_eq ha_cap.1 ha_cap.2.1 hmuC hmuN hh2C hh2N

private noncomputable def nonconvParams6 : HospitalParams where
  lam1 := 1; lam2 := 2; lam3 := 1; s1 := 1 / 2; s2 := 1 / 4; s3 := 1 / 8
  p := 1 / 2; pc := 1 / 2; r := 1 / 4; B := 1; phi := 1
  d10 := 0; d12 := 0; d21 := 1 / 4; d23 := 0; d32 := 0; d34 := 0
  b1 := 0; b2 := 1; b3 := 0; sig1 := 1; sig2 := 1; sig3 := 1

private lemma nonconvParams6_wellPosed : nonconvParams6.WellPosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [nonconvParams6]

private noncomputable def nonconvState6 (h : ℝ) : FluidState where
  aE1 := 1; aE2 := (4 - 5 * h) / (4 * (1 + h)); aE3 := 1; aC := 0; aN := 1
  muE1 := 1; muE23 := (4 - 5 * h) / 4 + (1 / 2) * ((4 - 5 * h) / (4 * (1 + h))) + 1
  muC := 0; muN := 1 - (1 / 2) * ((4 - 5 * h) / (4 * (1 + h)))
  qE1 := 0; qE23 := 2 * ((4 - 5 * h) / 4 + (1 / 2) * ((4 - 5 * h) / (4 * (1 + h))) + 1)
  qC := 0; qN := 0; h1 := (1 / 4) * h; h2C := h; h2N := 0; h3 := 0

private lemma nonconvState6_feasible {h : ℝ} (hh0 : 0 < h) (hh1 : h < 4 / 5) :
    Combination.IsFeasibleIn nonconvParams6 4 .c6 (nonconvState6 h) := by
  have h1p : 0 < 1 + h := by linarith
  have ha2p : 0 < (4 - 5 * h) / (4 * (1 + h)) := div_pos (by linarith) (by linarith)
  have ha2l : (4 - 5 * h) / (4 * (1 + h)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htau2 : nonconvParams6.tauE2 = 2 := by
    rw [HospitalParams.tauE2_def]; norm_num [nonconvParams6]
  refine ⟨isFeasible_6to8_mk nonconvParams6_wellPosed rfl ⟨ha2p.le, ha2l⟩ rfl
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    ⟨zero_le_one, by dsimp [nonconvState6]; linarith, le_rfl, by dsimp [nonconvState6]; linarith⟩
    ⟨rfl, by dsimp [nonconvState6]; rw [htau2]; ring, rfl, rfl⟩
    (fun _ ↦ rfl) (fun hlt ↦ by norm_num [nonconvState6] at hlt)
    ⟨by dsimp [nonconvState6]; linarith, hh0.le, le_rfl, le_rfl⟩
    (by rw [flowHPEq_def]; dsimp [nonconvParams6, nonconvState6]; ring)
    (by rw [flowLPEq_def]; dsimp [nonconvParams6, nonconvState6]; field_simp [h1p.ne']; ring)
    (by rw [flowCEq_def]; dsimp [nonconvParams6, nonconvState6]; ring)
    (by rw [flowNEq_def]; dsimp [nonconvParams6, nonconvState6]; ring)
    (by rw [flowH1Eq_def]; dsimp [nonconvParams6, nonconvState6]; ring)
    (by rw [flowH2CEq_def]; dsimp [nonconvParams6, nonconvState6]; field_simp [h1p.ne']; ring)
    (by rw [flowH2NEq_def]; dsimp [nonconvParams6, nonconvState6]; ring)
    (by rw [flowH3Eq_def]; dsimp [nonconvParams6, nonconvState6]; ring)
    (by rw [FluidState.totalCap_def]; dsimp [nonconvState6]; linarith),
    ⟨⟨rfl, ⟨ha2p.le, ha2l⟩, rfl⟩, ⟨⟨le_rfl, zero_lt_one⟩, rfl⟩⟩⟩

/-- Combination `6`'s feasible region in `(mu, H)`-space is non-convex (`thm: 6to8space`). -/
theorem comb6_nonconvex :
    ∃ P : HospitalParams, ∃ Gam : ℝ, P.WellPosed ∧
      ¬ Convex ℝ (stateToVec '' {x : FluidState | Combination.IsFeasibleIn P Gam .c6 x}) := by
  refine ⟨nonconvParams6, 4, nonconvParams6_wellPosed, fun hconv ↦ ?_⟩
  have hx1 : stateToVec (nonconvState6 (1 / 4)) ∈
      stateToVec '' {x : FluidState | Combination.IsFeasibleIn nonconvParams6 4 .c6 x} :=
    ⟨nonconvState6 (1 / 4), nonconvState6_feasible (by norm_num) (by norm_num), rfl⟩
  have hx2 : stateToVec (nonconvState6 (3 / 4)) ∈
      stateToVec '' {x : FluidState | Combination.IsFeasibleIn nonconvParams6 4 .c6 x} :=
    ⟨nonconvState6 (3 / 4), nonconvState6_feasible (by norm_num) (by norm_num), rfl⟩
  obtain ⟨y, hy, hyvec⟩ :=
    hconv hx1 hx2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hc (i : Fin 8) :
      stateToVec y i = (1 / 2 : ℝ) * stateToVec (nonconvState6 (1 / 4)) i +
        (1 / 2 : ℝ) * stateToVec (nonconvState6 (3 / 4)) i := by
    have h := congrFun hyvec i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have hy2 : y.muC = 0 := by
    have h := hc 2; simp only [stateToVec_2] at h; norm_num [nonconvState6] at h; exact h
  have hy5 : y.h2C = 1 / 2 := by
    have h := hc 5; simp only [stateToVec_5] at h; norm_num [nonconvState6] at h; exact h
  have hy6 : y.h2N = 0 := by
    have h := hc 6; simp only [stateToVec_6] at h; norm_num [nonconvState6] at h; exact h
  have hy7 : y.h3 = 0 := by
    have h := hc 7; simp only [stateToVec_7] at h; norm_num [nonconvState6] at h; exact h
  have hy1 : y.muE23 = 213 / 140 := by
    have h := hc 1; simp only [stateToVec_1] at h; norm_num [nonconvState6] at h; exact h
  have haC : y.aC = 0 := by_contra fun hne ↦ absurd
    (mu_pos_of_a_pos nonconvParams6_wellPosed.p_nonneg nonconvParams6_wellPosed.p_le_one
      (mul_pos nonconvParams6_wellPosed.lam2_pos nonconvParams6_wellPosed.pc_pos)
      nonconvParams6_wellPosed.b2_nonneg hy.1.h_nonneg.2.1 hy.2.1.2.1.2
      (lt_of_le_of_ne hy.2.2.1.1 (Ne.symm hne))
      (by simpa [mul_assoc, flowCEq_def] using hy.1.flowC))
    hy2.not_gt
  have haE2 : y.aE2 = 1 / 4 := by
    have h := hy.1.flowH2C; rw [flowH2CEq_def, hy5, hy7, haC] at h
    dsimp [nonconvParams6] at h; linarith
  have hLP := hy.1.flowLP
  rw [flowLPEq_def, hy.2.1.2.2, hy.2.2.2, haC, haE2, hy5, hy6, hy7, hy1] at hLP
  dsimp [nonconvParams6] at hLP; linarith

/-- When `beta_2 > 0` and `p < 1`, `(extPt6 P Gam).muN` is strictly nonlinear in `Gam`
even on the reduced optimal frontier `[gamMin6 P, P.lam]`. -/
theorem extPt6_muN_nonlinear_in_gam {P : HospitalParams} (hP : P.WellPosed) (hb2 : 0 < P.b2)
    (hp : P.p < 1) :
    ¬ ∃ L : ℝ →ᵃ[ℝ] ℝ, ∀ Gam ∈ Set.Icc (gamMin6 P) P.lam, (extPt6 P Gam).muN = L Gam := by
  rintro ⟨L, hL⟩
  set G1 := gamMin6 P; set G2 := P.lam; set Gm := (G1 + G2) / 2
  have h1 : G1 ∈ Set.Icc (gamMin6 P) P.lam := ⟨le_rfl, (gamMin6_lt_lam hP).le⟩
  have h2 : G2 ∈ Set.Icc (gamMin6 P) P.lam := ⟨(gamMin6_lt_lam hP).le, le_rfl⟩
  have hm : Gm ∈ Set.Icc (gamMin6 P) P.lam := by
    refine ⟨?_, ?_⟩ <;> dsimp [Gm, G1, G2] <;> linarith [gamMin6_lt_lam hP]
  have hmid : L Gm + L Gm = L G1 + L G2 := by
    have hpt : Gm = AffineMap.lineMap G1 G2 (1 / 2 : ℝ) := by
      rw [AffineMap.lineMap_apply_module]; dsimp [Gm]
      exact (by ring : (G1 + G2) / 2 = (1 - (1 / 2 : ℝ)) * G1 + (1 / 2 : ℝ) * G2)
    have heq : L Gm = AffineMap.lineMap (L G1) (L G2) (1 / 2 : ℝ) := by
      rw [hpt, AffineMap.apply_lineMap]
    rw [AffineMap.lineMap_apply_module] at heq
    have heq' : L Gm = (1 - (1 / 2 : ℝ)) * L G1 + (1 / 2 : ℝ) * L G2 := heq
    linarith
  have heq : 2 * (extPt6 P Gm).muN = (extPt6 P G1).muN + (extPt6 P G2).muN := by
    rw [hL Gm hm, hL G1 h1, hL G2 h2]; linarith
  have hD := D678_pos hP
  set H1 := (P.lam - G1) / D678 P; set H2 := (P.lam - G2) / D678 P
  set Hm := (P.lam - Gm) / D678 P
  have hH1 : 0 < H1 := div_pos (sub_pos.mpr (gamMin6_lt_lam hP)) hD
  have hH2 : H2 = 0 := by dsimp [H2, G2]; simp
  have hHm : Hm = (H1 + H2) / 2 := by dsimp [Hm, H1, H2, Gm, G1, G2]; ring
  set A0 := P.lam2 * (1 - P.pc); set A1 := P.b2 * (1 - P.pc) * rho678 P
  set B0 := P.pc * P.lam2; set B1 := P.b2 * (1 - (1 - P.pc) * rho678 P)
  have hB0 : 0 < B0 := mul_pos hP.pc_pos hP.lam2_pos
  have hB1 : 0 < B1 := mul_pos hb2 (one_sub_pc_rho678_pos hP)
  have hden1 : 0 < B0 + B1 * H1 := by positivity
  have hden2 : 0 < B0 + B1 * H2 := by rw [hH2, mul_zero, add_zero]; exact hB0
  have hdenm : 0 < 2 * B0 + B1 * (H1 + H2) := by positivity
  have hmu_eq (G H : ℝ) (hHG : H = (P.lam - G) / D678 P) :
      (extPt6 P G).muN =
        P.p * (A0 + A1 * H) + (1 - P.p) * Wrem678 P * ((A0 + A1 * H) * H / (B0 + B1 * H)) := by
    dsimp [extPt6]; rw [← hHG]
    have hB : P.pc * P.lam2 + P.b2 * (H - (1 - P.pc) * rho678 P * H) = B0 + B1 * H := by
      dsimp [B0, B1]; ring
    have hA : P.lam2 * (1 - P.pc) + P.b2 * ((1 - P.pc) * rho678 P * H) = A0 + A1 * H := by
      dsimp [A0, A1]; ring
    rw [hB, hA]; ring
  have hrat : (A0 + A1 * H1) * H1 / (B0 + B1 * H1) + (A0 + A1 * H2) * H2 / (B0 + B1 * H2) -
      2 * ((A0 + A1 * Hm) * Hm / (B0 + B1 * Hm)) =
      -(B0 * (A0 * B1 - A1 * B0) * (H1 - H2) ^ 2) /
        ((B0 + B1 * H1) * (B0 + B1 * H2) * (2 * B0 + B1 * (H1 + H2))) := by
    have hbm : B0 + B1 * Hm = (2 * B0 + B1 * (H1 + H2)) / 2 := by rw [hHm]; ring
    rw [hbm]; have hdenm' : 0 < (2 * B0 + B1 * (H1 + H2)) / 2 := by positivity
    field_simp [hden1.ne', hden2.ne', hdenm.ne', hdenm'.ne']; rw [hHm]; ring
  have hAB_pos : 0 < A0 * B1 - A1 * B0 := by
    rw [show A0 * B1 - A1 * B0 = P.lam2 * (1 - P.pc) * P.b2 * (1 - rho678 P) by
      dsimp [A0, A1, B0, B1]; ring]
    exact mul_pos (mul_pos (mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one)) hb2)
      (sub_pos.mpr (rho678_lt_one hP))
  have hdiff_neg : (A0 + A1 * H1) * H1 / (B0 + B1 * H1) +
      (A0 + A1 * H2) * H2 / (B0 + B1 * H2) -
      2 * ((A0 + A1 * Hm) * Hm / (B0 + B1 * Hm)) < 0 := by
    rw [hrat, neg_div, neg_lt_zero]
    exact div_pos (mul_pos (mul_pos hB0 hAB_pos) (sq_pos_of_ne_zero (by linarith)))
      (mul_pos (mul_pos hden1 hden2) hdenm)
  rw [hmu_eq Gm Hm rfl, hmu_eq G1 H1 rfl, hmu_eq G2 H2 rfl] at heq
  have hlin : 2 * (A0 + A1 * Hm) = (A0 + A1 * H1) + (A0 + A1 * H2) := by rw [hHm]; ring
  have hmul : (1 - P.p) * Wrem678 P *
      ((A0 + A1 * H1) * H1 / (B0 + B1 * H1) + (A0 + A1 * H2) * H2 / (B0 + B1 * H2) -
        2 * ((A0 + A1 * Hm) * Hm / (B0 + B1 * Hm))) = 0 := by
    linear_combination -heq + P.p * hlin
  exact (mul_pos (mul_pos (sub_pos.mpr hp) (Wrem678_pos hP)) (neg_pos.mpr hdiff_neg)).ne'
    (by linarith)

private def inputProjector : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
  (LinearMap.pi fun j : Fin 5 ↦ LinearMap.proj (j.castAdd 3)).comp (basisRhsMap .b9)

private lemma inputProjector_modelInputs (P : HospitalParams) (Gam : ℝ) :
    inputProjector (modelInputs P Gam) =
      ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3, Gam] := by
  ext j; fin_cases j <;> simp [inputProjector]

/-- Linear objective functional for Combinations `6`–`8` in
`(lam1, lam2*pc, lam2*(1-pc), lam3, Gam)`. -/
noncomputable def extObj678Linear (P : HospitalParams) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
  ({ toFun := fun y ↦ (K678 P / D678 P) * (y 0 + y 1 + y 2 + y 3 - y 4)
     map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
     map_smul' := fun _ _ ↦ by
       simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
    (Fin 5 → ℝ) →ₗ[ℝ] ℝ).comp inputProjector

@[simp] lemma extObj678Linear_apply (P : HospitalParams) (Gam : ℝ) :
    extObj678Linear P (modelInputs P Gam) = (K678 P / D678 P) * (P.lam - Gam) := by
  rw [extObj678Linear, LinearMap.comp_apply, inputProjector_modelInputs]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, HospitalParams.lam_def]
  ring_nf

/-- Affine objective map in `Gam` for Combinations `6`–`8` (`thm: 6to8space`). -/
noncomputable def extObj678AffineInCap (P : HospitalParams) : ℝ →ᵃ[ℝ] ℝ where
  toFun Gam := (K678 P / D678 P) * (P.lam - Gam)
  linear := LinearMap.smulRight (1 : ℝ →ₗ[ℝ] ℝ) (-(K678 P / D678 P))
  map_vadd' p v := by
    change (K678 P / D678 P) * (P.lam - (v + p)) = _; simp [smul_eq_mul]; ring

@[simp] lemma extObj678AffineInCap_apply (P : HospitalParams) (Gam : ℝ) :
    extObj678AffineInCap P Gam = (K678 P / D678 P) * (P.lam - Gam) := by rfl

/-- Linear map expressing `(extPt8 P Gam).stateToVec` in
`(lam1, lam2*pc, lam2*(1-pc), lam3, Gam)`. -/
noncomputable def extVec8Linear (P : HospitalParams) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
  ({ toFun := fun y ↦
       let H := (y 0 + y 1 + y 2 + y 3 - y 4) / D678 P
       let h1 := c1Coeff P * H
       let h3 := c3Coeff P * H
       let muE1 := y 0 + P.b1 * h1
       ![muE1, y 4 - muE1, 0, 0, h1, P.pc * H, (1 - P.pc) * H, h3]
     map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring } :
    (Fin 5 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)).comp inputProjector

@[simp] lemma extVec8Linear_apply (P : HospitalParams) (Gam : ℝ) :
    extVec8Linear P (modelInputs P Gam) = stateToVec (extPt8 P Gam) := by
  rw [extVec8Linear, LinearMap.comp_apply, inputProjector_modelInputs, stateToVec_def]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  ext i
  fin_cases i <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    (try rfl) <;> dsimp only [extPt8] <;> rw [HospitalParams.lam_def] <;> ring

end

end Papers.arxiv_2207_05016
