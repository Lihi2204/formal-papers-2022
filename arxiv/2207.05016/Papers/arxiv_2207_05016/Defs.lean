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

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.LinearAlgebra.Matrix.PMatrix

/-!
# Core Definitions and Fluid Model Equations for arXiv:2207.05016

This module formalizes the hospital pandemic capacity management model from Section 2 and
Section 3 of Deshpande, Marla, Scheller-Wolf, and Singh (`arXiv:2207.05016v1`):

- Exogenous parameters (`HospitalParams`) and well-posedness (`HospitalParams.WellPosed`).
- Wait-time threshold ratios (`tauE1`, `tauE2`, `tauE3`, `tauC`, `tauN`).
- Equilibrium fluid decision/state variables (`FluidState`), total served flows, and the
  stationary fluid balance equations for HPED, LPED, Clinics, and repositories.
- The 4x4 repository flow-balance matrices (`repoMatrixFree`, `repoMatrixAlpha`), verified to
  be nonsingular M-matrices with entrywise nonnegative inverses and strict diagonal positivity.
- The enumeration of the 16 combinatorial congestion regimes (`Combination`), single-period
  optimality, and a concrete non-vacuity witness for all standing hypotheses.

## Source correspondence

Corresponds to `arxivsubmission.tex` (`arXiv:2207.05016v1`),
Sections 2–3, Table 1, Table 2, and Problem `(16)` (`subsection: optprogram`).
-/

namespace Papers.arxiv_2207_05016

@[expose] public section

open Matrix

/-- Exogenous parameters of a single period in the hospital fluid model (Table 1 and
Section 2-3 of arXiv:2207.05016v1). -/
@[ext]
structure HospitalParams where
  /-- Severity-1 (high) incoming patient rate `lambda_1`. -/
  lam1 : ℝ
  /-- Severity-2 (medium) incoming patient rate `lambda_2`. -/
  lam2 : ℝ
  /-- Severity-3 (low) incoming patient rate `lambda_3`. -/
  lam3 : ℝ
  /-- High-severity waiting disutility `s_1` (`s_1 > s_2 > s_3 > 0`). -/
  s1 : ℝ
  /-- Medium-severity waiting disutility `s_2` (`s_1 > s_2 > s_3 > 0`). -/
  s2 : ℝ
  /-- Low-severity waiting disutility `s_3` (`s_1 > s_2 > s_3 > 0`). -/
  s3 : ℝ
  /-- Fraction `p` of patients calling into the callbank. -/
  p : ℝ
  /-- Fraction `P(covid)` of COVID patients. -/
  pc : ℝ
  /-- ED contagion risk parameter `r`. -/
  r : ℝ
  /-- Service reward `B`. -/
  B : ℝ
  /-- Clinic wait-time indifference factor `phi`. -/
  phi : ℝ
  /-- Mortality transition rate `delta_{10}` from severity `s_1`. -/
  d10 : ℝ
  /-- Severity improvement rate `delta_{12}` from `s_1` to `s_2`. -/
  d12 : ℝ
  /-- Severity worsening rate `delta_{21}` from `s_2` to `s_1`. -/
  d21 : ℝ
  /-- Severity improvement rate `delta_{23}` from `s_2` to `s_3`. -/
  d23 : ℝ
  /-- Severity worsening rate `delta_{32}` from `s_3` to `s_2`. -/
  d32 : ℝ
  /-- Recovery transition rate `delta_{34}` from severity `s_3`. -/
  d34 : ℝ
  /-- Repository re-entry rate `beta_1` from `H_1`. -/
  b1 : ℝ
  /-- Repository re-entry rate `beta_2` from `H_2^C` and `H_2^N`. -/
  b2 : ℝ
  /-- Repository re-entry rate `beta_3` from `H_3`. -/
  b3 : ℝ
  /-- Repository permanent leaving rate `sigma_1` from `H_1`. -/
  sig1 : ℝ
  /-- Repository permanent leaving rate `sigma_2` from `H_2^C` and `H_2^N`. -/
  sig2 : ℝ
  /-- Repository permanent leaving rate `sigma_3` from `H_3`. -/
  sig3 : ℝ

namespace HospitalParams

/-- Total incoming patient arrival rate `lambda = lambda_1 + lambda_2 + lambda_3`. -/
def lam (P : HospitalParams) : ℝ := P.lam1 + P.lam2 + P.lam3

lemma lam_def (P : HospitalParams) : P.lam = P.lam1 + P.lam2 + P.lam3 := rfl

/-- ED queue-length threshold for unit capacity at severity `s_1`: `tau_1^E = B / (r + s_1)`. -/
noncomputable def tauE1 (P : HospitalParams) : ℝ := P.B / (P.r + P.s1)

lemma tauE1_def (P : HospitalParams) : P.tauE1 = P.B / (P.r + P.s1) := rfl

/-- ED queue-length threshold for unit capacity at severity `s_2`: `tau_2^E = B / (r + s_2)`. -/
noncomputable def tauE2 (P : HospitalParams) : ℝ := P.B / (P.r + P.s2)

lemma tauE2_def (P : HospitalParams) : P.tauE2 = P.B / (P.r + P.s2) := rfl

/-- ED queue-length threshold for unit capacity at severity `s_3`: `tau_3^E = B / (r + s_3)`. -/
noncomputable def tauE3 (P : HospitalParams) : ℝ := P.B / (P.r + P.s3)

lemma tauE3_def (P : HospitalParams) : P.tauE3 = P.B / (P.r + P.s3) := rfl

/-- COVID Clinic queue-length threshold for unit capacity: `tau^C = B / (phi * s_2)`. -/
noncomputable def tauC (P : HospitalParams) : ℝ := P.B / (P.phi * P.s2)

lemma tauC_def (P : HospitalParams) : P.tauC = P.B / (P.phi * P.s2) := rfl

/-- Non-COVID Clinic queue-length threshold for unit capacity: `tau^N = B / (phi * s_2)`. -/
noncomputable def tauN (P : HospitalParams) : ℝ := P.B / (P.phi * P.s2)

lemma tauN_def (P : HospitalParams) : P.tauN = P.B / (P.phi * P.s2) := rfl

/-- Standing admissibility conditions on the model parameters (Section 2, Table 1, and
transition matrix `(5)`). -/
structure WellPosed (P : HospitalParams) : Prop where
  lam1_pos : 0 < P.lam1
  lam2_pos : 0 < P.lam2
  lam3_pos : 0 < P.lam3
  s3_pos : 0 < P.s3
  s3_lt_s2 : P.s3 < P.s2
  s2_lt_s1 : P.s2 < P.s1
  s1_lt_one : P.s1 < 1
  p_nonneg : 0 ≤ P.p
  p_le_one : P.p ≤ 1
  pc_pos : 0 < P.pc
  pc_lt_one : P.pc < 1
  r_pos : 0 < P.r
  B_pos : 0 < P.B
  phi_pos : 0 < P.phi
  phi_le_one : P.phi ≤ 1
  d10_nonneg : 0 ≤ P.d10
  d12_nonneg : 0 ≤ P.d12
  d21_nonneg : 0 ≤ P.d21
  d23_nonneg : 0 ≤ P.d23
  d32_nonneg : 0 ≤ P.d32
  d34_nonneg : 0 ≤ P.d34
  row1_le_one : P.d10 + P.d12 ≤ 1
  row2_le_one : P.d21 + P.d23 ≤ 1
  row3_le_one : P.d32 + P.d34 ≤ 1
  b1_nonneg : 0 ≤ P.b1
  b2_nonneg : 0 ≤ P.b2
  b3_nonneg : 0 ≤ P.b3
  sig1_pos : 0 < P.sig1
  sig2_pos : 0 < P.sig2
  sig3_pos : 0 < P.sig3

lemma WellPosed.lam_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < P.lam := by
  rw [lam_def]
  linarith [hP.lam1_pos, hP.lam2_pos, hP.lam3_pos]

lemma WellPosed.s2_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < P.s2 :=
  hP.s3_pos.trans hP.s3_lt_s2

lemma WellPosed.s1_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < P.s1 :=
  hP.s2_pos.trans hP.s2_lt_s1

lemma WellPosed.tauE1_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < P.tauE1 := by
  rw [tauE1_def]
  exact div_pos hP.B_pos (add_pos hP.r_pos hP.s1_pos)

lemma WellPosed.tauE2_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < P.tauE2 := by
  rw [tauE2_def]
  exact div_pos hP.B_pos (add_pos hP.r_pos hP.s2_pos)

lemma WellPosed.tauE3_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < P.tauE3 := by
  rw [tauE3_def]
  exact div_pos hP.B_pos (add_pos hP.r_pos hP.s3_pos)

lemma WellPosed.tauC_pos {P : HospitalParams} (hP : P.WellPosed) : 0 < P.tauC := by
  rw [tauC_def]
  exact div_pos hP.B_pos (mul_pos hP.phi_pos hP.s2_pos)

lemma WellPosed.tauE1_lt_tauE2 {P : HospitalParams} (hP : P.WellPosed) :
    P.tauE1 < P.tauE2 := by
  rw [tauE1_def, tauE2_def]
  exact div_lt_div_of_pos_left hP.B_pos (add_pos hP.r_pos hP.s2_pos) (by linarith [hP.s2_lt_s1])

lemma WellPosed.tauE2_lt_tauE3 {P : HospitalParams} (hP : P.WellPosed) :
    P.tauE2 < P.tauE3 := by
  rw [tauE2_def, tauE3_def]
  exact div_lt_div_of_pos_left hP.B_pos (add_pos hP.r_pos hP.s3_pos) (by linarith [hP.s3_lt_s2])

lemma WellPosed.tauE2_lt_tauC {P : HospitalParams} (hP : P.WellPosed) :
    P.tauE2 < P.tauC := by
  rw [tauE2_def, tauC_def]
  refine div_lt_div_of_pos_left hP.B_pos (mul_pos hP.phi_pos hP.s2_pos) ?_
  have hmul : P.phi * P.s2 ≤ 1 * P.s2 := mul_le_mul_of_nonneg_right hP.phi_le_one hP.s2_pos.le
  linarith [hP.r_pos]

end HospitalParams

/-- Stationary fluid decision, efficiency, queue, and repository variables (`17` variables). -/
@[ext]
structure FluidState where
  /-- Service efficiency `alpha_1^E` at HPED. -/
  aE1 : ℝ
  /-- Service efficiency `alpha_2^E` at LPED for severity `s_2`. -/
  aE2 : ℝ
  /-- Service efficiency `alpha_3^E` at LPED for severity `s_3`. -/
  aE3 : ℝ
  /-- Service efficiency `alpha^C` at COVID Clinic. -/
  aC : ℝ
  /-- Service efficiency `alpha^N` at Non-COVID Clinic. -/
  aN : ℝ
  /-- Allocated HPED service rate `mu_1^E`. -/
  muE1 : ℝ
  /-- Allocated LPED service rate `mu_{2,3}^E`. -/
  muE23 : ℝ
  /-- Allocated COVID Clinic service rate `mu^C`. -/
  muC : ℝ
  /-- Allocated Non-COVID Clinic service rate `mu^N`. -/
  muN : ℝ
  /-- HPED queue length `Q_1^E`. -/
  qE1 : ℝ
  /-- LPED queue length `Q_{2,3}^E`. -/
  qE23 : ℝ
  /-- COVID Clinic queue length `Q^C`. -/
  qC : ℝ
  /-- Non-COVID Clinic queue length `Q^N`. -/
  qN : ℝ
  /-- Severity-1 repository queue length `H_1`. -/
  h1 : ℝ
  /-- Severity-2 COVID repository queue length `H_2^C`. -/
  h2C : ℝ
  /-- Severity-2 non-COVID repository queue length `H_2^N`. -/
  h2N : ℝ
  /-- Severity-3 repository queue length `H_3`. -/
  h3 : ℝ

namespace FluidState

/-- Total ED service capacity `mu^E = mu_1^E + mu_{2,3}^E`. -/
def muE (x : FluidState) : ℝ := x.muE1 + x.muE23

lemma muE_def (x : FluidState) : x.muE = x.muE1 + x.muE23 := rfl

/-- Total allocated capacity across all facilities `mu_1^E + mu_{2,3}^E + mu^C + mu^N`. -/
def totalCap (x : FluidState) : ℝ := x.muE1 + x.muE23 + x.muC + x.muN

lemma totalCap_def (x : FluidState) :
    x.totalCap = x.muE1 + x.muE23 + x.muC + x.muN := rfl

/-- Repository vector `(H_1, H_2^C, H_2^N, H_3)` indexed by `Fin 4`. -/
def repoVec (x : FluidState) : Fin 4 → ℝ := ![x.h1, x.h2C, x.h2N, x.h3]

@[simp]
lemma repoVec_zero (x : FluidState) : x.repoVec 0 = x.h1 := rfl
@[simp]
lemma repoVec_one (x : FluidState) : x.repoVec 1 = x.h2C := rfl
@[simp]
lemma repoVec_two (x : FluidState) : x.repoVec 2 = x.h2N := rfl
@[simp]
lemma repoVec_three (x : FluidState) : x.repoVec 3 = x.h3 := rfl

end FluidState

/-- Single-period objective function `(16)` minimizing weighted mortality and permanent leaving
rates: `H_1 * delta_{10} + s_1 * sigma_1 * H_1 + s_2 * sigma_2 * (H_2^C + H_2^N) +
s_3 * sigma_3 * H_3`. -/
def objective (P : HospitalParams) (x : FluidState) : ℝ :=
  (P.d10 + P.s1 * P.sig1) * x.h1 + P.s2 * P.sig2 * x.h2C +
    P.s2 * P.sig2 * x.h2N + P.s3 * P.sig3 * x.h3

lemma objective_def (P : HospitalParams) (x : FluidState) :
    objective P x = (P.d10 + P.s1 * P.sig1) * x.h1 + P.s2 * P.sig2 * x.h2C +
      P.s2 * P.sig2 * x.h2N + P.s3 * P.sig3 * x.h3 := rfl

/-- Objective cost weight vector `(d10 + s1*sig1, s2*sig2, s2*sig2, s3*sig3)` on `Fin 4`. -/
def costWeights (P : HospitalParams) : Fin 4 → ℝ :=
  ![P.d10 + P.s1 * P.sig1, P.s2 * P.sig2, P.s2 * P.sig2, P.s3 * P.sig3]

@[simp]
lemma costWeights_zero (P : HospitalParams) : costWeights P 0 = P.d10 + P.s1 * P.sig1 := rfl
@[simp]
lemma costWeights_one (P : HospitalParams) : costWeights P 1 = P.s2 * P.sig2 := rfl
@[simp]
lemma costWeights_two (P : HospitalParams) : costWeights P 2 = P.s2 * P.sig2 := rfl
@[simp]
lemma costWeights_three (P : HospitalParams) : costWeights P 3 = P.s3 * P.sig3 := rfl

lemma objective_eq_dotProduct (P : HospitalParams) (x : FluidState) :
    objective P x = costWeights P ⬝ᵥ x.repoVec := by
  rw [objective_def, dotProduct, Fin.sum_univ_four]
  simp only [costWeights_zero, costWeights_one, costWeights_two, costWeights_three,
    FluidState.repoVec_zero, FluidState.repoVec_one, FluidState.repoVec_two,
    FluidState.repoVec_three]

/-- HPED fluid balance equation `(6)`:
`[lambda_1 + beta_1 * H_1 + (Q^C + Q^N) * delta_{21}] * alpha_1^E - mu_1^E = 0`. -/
def flowHPEq (P : HospitalParams) (x : FluidState) : Prop :=
  (P.lam1 + P.b1 * x.h1 + (x.qC + x.qN) * P.d21) * x.aE1 - x.muE1 = 0

lemma flowHPEq_def (P : HospitalParams) (x : FluidState) :
    flowHPEq P x ↔
      (P.lam1 + P.b1 * x.h1 + (x.qC + x.qN) * P.d21) * x.aE1 - x.muE1 = 0 := Iff.rfl

/-- LPED fluid balance equation `(9)`. -/
def flowLPEq (P : HospitalParams) (x : FluidState) : Prop :=
  (1 - P.p) * (P.lam2 + P.b2 * x.h2C + P.b2 * x.h2N) * x.aE2 +
    (P.lam3 + P.b3 * x.h3) * x.aE3 +
    (P.p * P.lam2 * P.pc + P.p * P.b2 * x.h2C) * (1 - x.aC) * x.aE2 +
    (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * x.h2N) * (1 - x.aN) * x.aE2 - x.muE23 = 0

lemma flowLPEq_def (P : HospitalParams) (x : FluidState) :
    flowLPEq P x ↔
      (1 - P.p) * (P.lam2 + P.b2 * x.h2C + P.b2 * x.h2N) * x.aE2 +
        (P.lam3 + P.b3 * x.h3) * x.aE3 +
        (P.p * P.lam2 * P.pc + P.p * P.b2 * x.h2C) * (1 - x.aC) * x.aE2 +
        (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * x.h2N) * (1 - x.aN) * x.aE2 - x.muE23 = 0 :=
  Iff.rfl

/-- COVID Clinic fluid balance equation `(12)`. -/
def flowCEq (P : HospitalParams) (x : FluidState) : Prop :=
  x.aC * (P.p * P.lam2 * P.pc + P.p * P.b2 * x.h2C +
    ((1 - P.p) * P.lam2 * P.pc + (1 - P.p) * P.b2 * x.h2C) * (1 - x.aE2)) - x.muC = 0

lemma flowCEq_def (P : HospitalParams) (x : FluidState) :
    flowCEq P x ↔
      x.aC * (P.p * P.lam2 * P.pc + P.p * P.b2 * x.h2C +
        ((1 - P.p) * P.lam2 * P.pc + (1 - P.p) * P.b2 * x.h2C) * (1 - x.aE2)) -
        x.muC = 0 := Iff.rfl

/-- Non-COVID Clinic fluid balance equation `(13)`. -/
def flowNEq (P : HospitalParams) (x : FluidState) : Prop :=
  x.aN * (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * x.h2N +
    ((1 - P.p) * P.lam2 * (1 - P.pc) + (1 - P.p) * P.b2 * x.h2N) * (1 - x.aE2)) -
    x.muN = 0

lemma flowNEq_def (P : HospitalParams) (x : FluidState) :
    flowNEq P x ↔
      x.aN * (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * x.h2N +
        ((1 - P.p) * P.lam2 * (1 - P.pc) + (1 - P.p) * P.b2 * x.h2N) * (1 - x.aE2)) -
        x.muN = 0 := Iff.rfl

/-- Repository `H_1` fluid balance equation `(16a)`. -/
def flowH1Eq (P : HospitalParams) (x : FluidState) : Prop :=
  (P.lam1 + x.h1 * P.b1 + (x.qC + x.qN) * P.d21) * (1 - x.aE1) +
    x.h2C * P.d21 + x.h2N * P.d21 - x.h1 * (P.sig1 + P.d12 + P.d10 + P.b1) = 0

lemma flowH1Eq_def (P : HospitalParams) (x : FluidState) :
    flowH1Eq P x ↔
      (P.lam1 + x.h1 * P.b1 + (x.qC + x.qN) * P.d21) * (1 - x.aE1) +
        x.h2C * P.d21 + x.h2N * P.d21 - x.h1 * (P.sig1 + P.d12 + P.d10 + P.b1) = 0 :=
  Iff.rfl

/-- Repository `H_2^C` fluid balance equation `(16b)`. -/
def flowH2CEq (P : HospitalParams) (x : FluidState) : Prop :=
  (P.pc * P.lam2 + x.h2C * P.b2) * (1 - x.aE2) * (1 - x.aC) +
    (x.h3 * P.d32 + x.h1 * P.d12) * P.pc -
    x.h2C * (P.sig2 + P.d23 + P.d21 + P.b2) = 0

lemma flowH2CEq_def (P : HospitalParams) (x : FluidState) :
    flowH2CEq P x ↔
      (P.pc * P.lam2 + x.h2C * P.b2) * (1 - x.aE2) * (1 - x.aC) +
        (x.h3 * P.d32 + x.h1 * P.d12) * P.pc -
        x.h2C * (P.sig2 + P.d23 + P.d21 + P.b2) = 0 := Iff.rfl

/-- Repository `H_2^N` fluid balance equation `(16c)`. -/
def flowH2NEq (P : HospitalParams) (x : FluidState) : Prop :=
  ((1 - P.pc) * P.lam2 + x.h2N * P.b2) * (1 - x.aE2) * (1 - x.aN) +
    (x.h3 * P.d32 + x.h1 * P.d12) * (1 - P.pc) -
    x.h2N * (P.sig2 + P.d23 + P.d21 + P.b2) = 0

lemma flowH2NEq_def (P : HospitalParams) (x : FluidState) :
    flowH2NEq P x ↔
      ((1 - P.pc) * P.lam2 + x.h2N * P.b2) * (1 - x.aE2) * (1 - x.aN) +
        (x.h3 * P.d32 + x.h1 * P.d12) * (1 - P.pc) -
        x.h2N * (P.sig2 + P.d23 + P.d21 + P.b2) = 0 := Iff.rfl

/-- Repository `H_3` fluid balance equation `(16d)`. -/
def flowH3Eq (P : HospitalParams) (x : FluidState) : Prop :=
  (P.lam3 + x.h3 * P.b3) * (1 - x.aE3) + P.d23 * x.h2C + P.d23 * x.h2N -
    x.h3 * (P.d32 + P.d34 + P.sig3 + P.b3) = 0

lemma flowH3Eq_def (P : HospitalParams) (x : FluidState) :
    flowH3Eq P x ↔
      (P.lam3 + x.h3 * P.b3) * (1 - x.aE3) + P.d23 * x.h2C + P.d23 * x.h2N -
        x.h3 * (P.d32 + P.d34 + P.sig3 + P.b3) = 0 := Iff.rfl

/-- Stationary feasible region of Optimization Problem `P` (Section 3.2), incorporating
the queue-threshold and prioritization rules (`0 <= alpha_2^E <= alpha_3^E <= alpha_1^E <= 1`,
HPED priority `alpha_1^E < 1 -> alpha_3^E = 0` and `mu_{2,3}^E = 0`, `alpha_3^E < 1 ->
alpha_2^E = 0`, stationary zero queues when `alpha = 1`, and threshold queues when `alpha < 1`)
and total capacity `sum_f mu^f <= Gamma`. -/
structure IsFeasible (P : HospitalParams) (Gam : ℝ) (x : FluidState) : Prop where
  aE1_mem : 0 ≤ x.aE1 ∧ x.aE1 ≤ 1
  aE2_mem : 0 ≤ x.aE2 ∧ x.aE2 ≤ 1
  aE3_mem : 0 ≤ x.aE3 ∧ x.aE3 ≤ 1
  aC_mem : 0 ≤ x.aC ∧ x.aC ≤ 1
  aN_mem : 0 ≤ x.aN ∧ x.aN ≤ 1
  aE_order : x.aE2 ≤ x.aE3 ∧ x.aE3 ≤ x.aE1
  hped_prio_aE : x.aE1 < 1 → x.aE3 = 0
  hped_prio_mu : x.aE1 < 1 → x.muE23 = 0
  lped_prio_aE : x.aE3 < 1 → x.aE2 = 0
  mu_nonneg : 0 ≤ x.muE1 ∧ 0 ≤ x.muE23 ∧ 0 ≤ x.muC ∧ 0 ≤ x.muN
  q_nonneg : 0 ≤ x.qE1 ∧ 0 ≤ x.qE23 ∧ 0 ≤ x.qC ∧ 0 ≤ x.qN
  h_nonneg : 0 ≤ x.h1 ∧ 0 ≤ x.h2C ∧ 0 ≤ x.h2N ∧ 0 ≤ x.h3
  flowHP : flowHPEq P x
  flowLP : flowLPEq P x
  flowC : flowCEq P x
  flowN : flowNEq P x
  flowH1 : flowH1Eq P x
  flowH2C : flowH2CEq P x
  flowH2N : flowH2NEq P x
  flowH3 : flowH3Eq P x
  qE1_full : x.aE1 = 1 → x.qE1 = 0
  qE1_cong : x.aE1 < 1 → x.qE1 = x.muE1 * P.tauE1
  qE23_full : x.aE2 = 1 → x.qE23 = 0
  qE23_hped_cong : x.aE1 < 1 → x.qE23 = 0
  qE23_s2_cong : x.aE3 = 1 → x.aE2 < 1 → x.qE23 = x.muE23 * P.tauE2
  qE23_s3_cong : x.aE1 = 1 → x.aE3 < 1 → x.qE23 = x.muE23 * P.tauE3
  qC_full : x.aC = 1 → x.qC = 0
  qC_cong : x.aC < 1 → x.qC = x.muC * P.tauC
  qN_full : x.aN = 1 → x.qN = 0
  qN_cong : x.aN < 1 → x.qN = x.muN * P.tauN
  cap_le : x.totalCap ≤ Gam

lemma IsFeasible.indHP {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) :
    (1 - x.aE1) * (x.qE1 - x.muE1 * P.tauE1) = 0 := by
  rcases eq_or_lt_of_le hx.aE1_mem.2 with h1 | hlt
  · rw [h1]; ring
  · rw [hx.qE1_cong hlt]; ring

lemma IsFeasible.indLP1 {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : x.qE1 * x.muE23 = 0 := by
  rcases eq_or_lt_of_le hx.aE1_mem.2 with h1 | hlt
  · rw [hx.qE1_full h1, zero_mul]
  · rw [hx.hped_prio_mu hlt, mul_zero]

lemma IsFeasible.indLP2_repaired {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) :
    x.aE2 * (1 - x.aE2) * (x.qE23 - x.muE23 * P.tauE2) = 0 := by
  rcases eq_or_lt_of_le hx.aE1_mem.2 with ha1 | ha1lt
  · rcases eq_or_lt_of_le hx.aE3_mem.2 with ha3 | ha3lt
    · rcases eq_or_lt_of_le hx.aE2_mem.2 with ha2 | ha2lt
      · rw [ha2]; ring
      · rw [hx.qE23_s2_cong ha3 ha2lt]; ring
    · rw [hx.lped_prio_aE ha3lt]; ring
  · have ha3 : x.aE3 = 0 := hx.hped_prio_aE ha1lt
    have ha2 : x.aE2 = 0 := le_antisymm (hx.aE_order.1.trans ha3.le) hx.aE2_mem.1
    rw [ha2]; ring

lemma IsFeasible.indLP3_repaired {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) :
    x.aE3 * (1 - x.aE3) * (x.qE23 - x.muE23 * P.tauE3) = 0 := by
  rcases eq_or_lt_of_le hx.aE1_mem.2 with ha1 | ha1lt
  · rcases eq_or_lt_of_le hx.aE3_mem.2 with ha3 | ha3lt
    · rw [ha3]; ring
    · rw [hx.qE23_s3_cong ha1 ha3lt]; ring
  · rw [hx.hped_prio_aE ha1lt]; ring

lemma IsFeasible.indC {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) :
    (1 - x.aC) * (x.qC - x.muC * P.tauC) = 0 := by
  rcases eq_or_lt_of_le hx.aC_mem.2 with hC | hClt
  · rw [hC]; ring
  · rw [hx.qC_cong hClt]; ring

lemma IsFeasible.indN {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) :
    (1 - x.aN) * (x.qN - x.muN * P.tauN) = 0 := by
  rcases eq_or_lt_of_le hx.aN_mem.2 with hN | hNlt
  · rw [hN]; ring
  · rw [hx.qN_cong hNlt]; ring

/-- Optimality in single-period Problem `P` at capacity `Gam`. -/
def IsOptimal (P : HospitalParams) (Gam : ℝ) (x : FluidState) : Prop :=
  IsFeasible P Gam x ∧ ∀ y : FluidState, IsFeasible P Gam y → objective P x ≤ objective P y

lemma isOptimal_def (P : HospitalParams) (Gam : ℝ) (x : FluidState) :
    IsOptimal P Gam x ↔
      IsFeasible P Gam x ∧ ∀ y : FluidState, IsFeasible P Gam y → objective P x ≤ objective P y :=
  Iff.rfl

/-- Total served rate of severity-2 COVID patients across Clinic and LPED. -/
def served2C (P : HospitalParams) (x : FluidState) : ℝ :=
  (1 - (1 - x.aE2) * (1 - x.aC)) * (P.lam2 * P.pc + P.b2 * x.h2C)

lemma served2C_def (P : HospitalParams) (x : FluidState) :
    served2C P x = (1 - (1 - x.aE2) * (1 - x.aC)) * (P.lam2 * P.pc + P.b2 * x.h2C) := rfl

/-- Total served rate of severity-2 non-COVID patients across NClinic and LPED. -/
def served2N (P : HospitalParams) (x : FluidState) : ℝ :=
  (1 - (1 - x.aE2) * (1 - x.aN)) * (P.lam2 * (1 - P.pc) + P.b2 * x.h2N)

lemma served2N_def (P : HospitalParams) (x : FluidState) :
    served2N P x = (1 - (1 - x.aE2) * (1 - x.aN)) * (P.lam2 * (1 - P.pc) + P.b2 * x.h2N) := rfl

/-- Total served rate of severity-3 patients at LPED. -/
def served3 (P : HospitalParams) (x : FluidState) : ℝ :=
  (P.lam3 + P.b3 * x.h3) * x.aE3

lemma served3_def (P : HospitalParams) (x : FluidState) :
    served3 P x = (P.lam3 + P.b3 * x.h3) * x.aE3 := rfl

/-- Flow-partition identity: the sum of LPED and Clinic served flows equals total `s_2`
capacity minus spillage, so `mu_1^E + mu_{2,3}^E + mu^C + mu^N = mu_1^E + served2C + served2N +
served3`. -/
lemma totalCap_eq_sum_served {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) :
    x.totalCap = x.muE1 + served2C P x + served2N P x + served3 P x := by
  have hLP := hx.flowLP
  have hC := hx.flowC
  have hN := hx.flowN
  rw [flowLPEq_def] at hLP
  rw [flowCEq_def] at hC
  rw [flowNEq_def] at hN
  rw [FluidState.totalCap_def, served2C_def, served2N_def, served3_def]
  linarith

/-- The 4x4 free repository conservation matrix `M_free(P)` (independent of `alpha` and
`beta`) such that `M_free *ᵥ H = [lam1 + (qC+qN)*d21 - muE1, lam2*pc - served2C,
lam2*(1-pc) - served2N, lam3 - served3]`. -/
def repoMatrixFree (P : HospitalParams) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => P.sig1 + P.d12 + P.d10
    | 0, 1 => -P.d21
    | 0, 2 => -P.d21
    | 0, 3 => 0
    | 1, 0 => -P.d12 * P.pc
    | 1, 1 => P.sig2 + P.d23 + P.d21
    | 1, 2 => 0
    | 1, 3 => -P.d32 * P.pc
    | 2, 0 => -P.d12 * (1 - P.pc)
    | 2, 1 => 0
    | 2, 2 => P.sig2 + P.d23 + P.d21
    | 2, 3 => -P.d32 * (1 - P.pc)
    | 3, 0 => 0
    | 3, 1 => -P.d23
    | 3, 2 => -P.d23
    | 3, 3 => P.d32 + P.d34 + P.sig3

@[simp]
lemma repoMatrixFree_apply_00 (P : HospitalParams) :
    repoMatrixFree P 0 0 = P.sig1 + P.d12 + P.d10 := rfl
@[simp]
lemma repoMatrixFree_apply_01 (P : HospitalParams) : repoMatrixFree P 0 1 = -P.d21 := rfl
@[simp]
lemma repoMatrixFree_apply_02 (P : HospitalParams) : repoMatrixFree P 0 2 = -P.d21 := rfl
@[simp]
lemma repoMatrixFree_apply_03 (P : HospitalParams) : repoMatrixFree P 0 3 = 0 := rfl
@[simp]
lemma repoMatrixFree_apply_10 (P : HospitalParams) : repoMatrixFree P 1 0 = -P.d12 * P.pc := rfl
@[simp]
lemma repoMatrixFree_apply_11 (P : HospitalParams) :
    repoMatrixFree P 1 1 = P.sig2 + P.d23 + P.d21 := rfl
@[simp]
lemma repoMatrixFree_apply_12 (P : HospitalParams) : repoMatrixFree P 1 2 = 0 := rfl
@[simp]
lemma repoMatrixFree_apply_13 (P : HospitalParams) : repoMatrixFree P 1 3 = -P.d32 * P.pc := rfl
@[simp]
lemma repoMatrixFree_apply_20 (P : HospitalParams) :
    repoMatrixFree P 2 0 = -P.d12 * (1 - P.pc) := rfl
@[simp]
lemma repoMatrixFree_apply_21 (P : HospitalParams) : repoMatrixFree P 2 1 = 0 := rfl
@[simp]
lemma repoMatrixFree_apply_22 (P : HospitalParams) :
    repoMatrixFree P 2 2 = P.sig2 + P.d23 + P.d21 := rfl
@[simp]
lemma repoMatrixFree_apply_23 (P : HospitalParams) :
    repoMatrixFree P 2 3 = -P.d32 * (1 - P.pc) := rfl
@[simp]
lemma repoMatrixFree_apply_30 (P : HospitalParams) : repoMatrixFree P 3 0 = 0 := rfl
@[simp]
lemma repoMatrixFree_apply_31 (P : HospitalParams) : repoMatrixFree P 3 1 = -P.d23 := rfl
@[simp]
lemma repoMatrixFree_apply_32 (P : HospitalParams) : repoMatrixFree P 3 2 = -P.d23 := rfl
@[simp]
lemma repoMatrixFree_apply_33 (P : HospitalParams) :
    repoMatrixFree P 3 3 = P.d32 + P.d34 + P.sig3 := rfl

lemma repoMatrixFree_def (P : HospitalParams) :
    repoMatrixFree P =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => P.sig1 + P.d12 + P.d10
        | 0, 1 => -P.d21
        | 0, 2 => -P.d21
        | 0, 3 => 0
        | 1, 0 => -P.d12 * P.pc
        | 1, 1 => P.sig2 + P.d23 + P.d21
        | 1, 2 => 0
        | 1, 3 => -P.d32 * P.pc
        | 2, 0 => -P.d12 * (1 - P.pc)
        | 2, 1 => 0
        | 2, 2 => P.sig2 + P.d23 + P.d21
        | 2, 3 => -P.d32 * (1 - P.pc)
        | 3, 0 => 0
        | 3, 1 => -P.d23
        | 3, 2 => -P.d23
        | 3, 3 => P.d32 + P.d34 + P.sig3 := rfl

lemma repoMatrixFree_isZMatrix {P : HospitalParams} (hP : P.WellPosed) :
    (repoMatrixFree P).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  have hpc1 : 0 ≤ 1 - P.pc := sub_nonneg.mpr hP.pc_lt_one.le
  fin_cases i <;> fin_cases j <;> simp only [repoMatrixFree, of_apply] at hij ⊢
  all_goals first
    | exact False.elim (hij rfl)
    | exact le_rfl
    | exact neg_nonpos.mpr hP.d21_nonneg
    | exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.d12_nonneg) hP.pc_pos.le
    | exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.d32_nonneg) hP.pc_pos.le
    | exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.d12_nonneg) hpc1
    | exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.d32_nonneg) hpc1
    | exact neg_nonpos.mpr hP.d23_nonneg

lemma repoMatrixFree_diag_pos {P : HospitalParams} (hP : P.WellPosed) (i : Fin 4) :
    0 < repoMatrixFree P i i := by
  fin_cases i
  · dsimp [repoMatrixFree]; linarith [hP.sig1_pos, hP.d12_nonneg, hP.d10_nonneg]
  · dsimp [repoMatrixFree]; linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
  · dsimp [repoMatrixFree]; linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
  · dsimp [repoMatrixFree]; linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos]

lemma repoMatrixFree_isStrictlyColDiagDominant {P : HospitalParams} (hP : P.WellPosed) :
    (repoMatrixFree P).IsStrictlyColDiagDominant := by
  rw [Matrix.isStrictlyColDiagDominant_iff]
  intro j
  rw [Matrix.offDiagColSum_def]
  have hpc1 : 0 ≤ 1 - P.pc := sub_nonneg.mpr hP.pc_lt_one.le
  fin_cases j
  · have h0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    change ∑ i ∈ Finset.univ.erase (0 : Fin 4), ‖repoMatrixFree P i 0‖ <
      ‖repoMatrixFree P 0 0‖
    rw [h0]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, repoMatrixFree_apply_10,
      repoMatrixFree_apply_20, repoMatrixFree_apply_30, repoMatrixFree_apply_00,
      Real.norm_eq_abs]
    have h12 : -P.d12 * P.pc ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.d12_nonneg) hP.pc_pos.le
    have h12' : -P.d12 * (1 - P.pc) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.d12_nonneg) hpc1
    have hdiag : 0 ≤ P.sig1 + P.d12 + P.d10 := by
      linarith [hP.sig1_pos, hP.d12_nonneg, hP.d10_nonneg]
    rw [abs_of_nonpos h12, abs_of_nonpos h12', abs_zero, abs_of_nonneg hdiag]
    linarith [hP.sig1_pos, hP.d10_nonneg]
  · have h1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
    change ∑ i ∈ Finset.univ.erase (1 : Fin 4), ‖repoMatrixFree P i 1‖ <
      ‖repoMatrixFree P 1 1‖
    rw [h1]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, repoMatrixFree_apply_01,
      repoMatrixFree_apply_21, repoMatrixFree_apply_31, repoMatrixFree_apply_11,
      Real.norm_eq_abs]
    have hdiag : 0 ≤ P.sig2 + P.d23 + P.d21 := by
      linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
    rw [abs_neg, abs_zero, abs_neg, abs_of_nonneg hP.d21_nonneg, abs_of_nonneg hP.d23_nonneg,
      abs_of_nonneg hdiag]
    linarith [hP.sig2_pos]
  · have h2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
    change ∑ i ∈ Finset.univ.erase (2 : Fin 4), ‖repoMatrixFree P i 2‖ <
      ‖repoMatrixFree P 2 2‖
    rw [h2]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, repoMatrixFree_apply_02,
      repoMatrixFree_apply_12, repoMatrixFree_apply_32, repoMatrixFree_apply_22,
      Real.norm_eq_abs]
    have hdiag : 0 ≤ P.sig2 + P.d23 + P.d21 := by
      linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
    rw [abs_neg, abs_zero, abs_neg, abs_of_nonneg hP.d21_nonneg, abs_of_nonneg hP.d23_nonneg,
      abs_of_nonneg hdiag]
    linarith [hP.sig2_pos]
  · have h3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
    change ∑ i ∈ Finset.univ.erase (3 : Fin 4), ‖repoMatrixFree P i 3‖ <
      ‖repoMatrixFree P 3 3‖
    rw [h3]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, repoMatrixFree_apply_03,
      repoMatrixFree_apply_13, repoMatrixFree_apply_23, repoMatrixFree_apply_33,
      Real.norm_eq_abs]
    have h32 : -P.d32 * P.pc ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.d32_nonneg) hP.pc_pos.le
    have h32' : -P.d32 * (1 - P.pc) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.d32_nonneg) hpc1
    have hdiag : 0 ≤ P.d32 + P.d34 + P.sig3 := by
      linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos]
    rw [abs_zero, abs_of_nonpos h32, abs_of_nonpos h32', abs_of_nonneg hdiag]
    linarith [hP.sig3_pos, hP.d34_nonneg]

/-- Any Z-matrix with strictly diagonally dominant rows and positive diagonal has entrywise
nonnegative inverse solutions `(A⁻¹ *ᵥ b) ≥ 0` whenever `b ≥ 0`. -/
lemma mulVec_nonneg_of_isRowDiagDominant_isZMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (hdom : A.IsStrictlyRowDiagDominant)
    (hdiag : ∀ i, 0 < A i i) {x b : ι → ℝ} (hAx : A *ᵥ x = b) (hb : ∀ i, 0 ≤ b i) :
    ∀ i, 0 ≤ x i := by
  by_contra hneg
  push Not at hneg
  obtain ⟨i₀, -, hi₀_min⟩ := Finset.univ.exists_min_image x Finset.univ_nonempty
  have hx₀ : x i₀ < 0 := lt_of_le_of_lt (hi₀_min _ (Finset.mem_univ _)) hneg.choose_spec
  have hrow : A.offDiagRowSum i₀ < ‖A i₀ i₀‖ := (Matrix.isStrictlyRowDiagDominant_iff.mp hdom) i₀
  rw [Matrix.offDiagRowSum_def, Real.norm_of_nonneg (hdiag i₀).le] at hrow
  have hZ' := Matrix.isZMatrix_iff.mp hZ
  have hsum_nonneg : ∀ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ = -A i₀ j := fun j hj ↦ by
    have hne : i₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact Real.norm_of_nonpos (hZ' hne)
  have hrow_pos : 0 < A i₀ i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j := by
    have hs : ∑ j ∈ Finset.univ.erase i₀, ‖A i₀ j‖ = -∑ j ∈ Finset.univ.erase i₀, A i₀ j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hsum_nonneg
    linarith
  have hAx_le : (A *ᵥ x) i₀ ≤ (A i₀ i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j) * x i₀ := by
    rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ (fun j ↦ A i₀ j * x j)
      (Finset.mem_univ i₀), add_mul, Finset.sum_mul]
    refine add_le_add_right ?_ _
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hne : i₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
    exact mul_le_mul_of_nonpos_left (hi₀_min j (Finset.mem_univ j)) (hZ' hne)
  have hneg_prod : (A i₀ i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j) * x i₀ < 0 :=
    mul_neg_of_pos_of_neg hrow_pos hx₀
  have hbi₀ : 0 ≤ (A *ᵥ x) i₀ := by rw [hAx]; exact hb i₀
  linarith

/-- Any Z-matrix with strictly diagonally dominant columns and positive diagonal is a
nonsingular M-matrix whose inverse is entrywise nonnegative. -/
lemma inv_isEntrywiseNonneg_of_colDiagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (hdom : A.IsStrictlyColDiagDominant)
    (hdiag : ∀ i, 0 < A i i) :
    A.IsNonsingularMMatrix ∧ (A⁻¹).IsEntrywiseNonneg := by
  have hP : A.IsPMatrix := Matrix.isPMatrix_of_isStrictlyColDiagDominant_of_diag_pos hdom hdiag
  have hM : A.IsNonsingularMMatrix := Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨hZ, hP⟩
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hM.isUnit
  have hZ_T : Aᵀ.IsZMatrix := Matrix.isZMatrix_transpose_iff.mpr hZ
  have hdom_T : Aᵀ.IsStrictlyRowDiagDominant :=
    Matrix.isStrictlyColDiagDominant_iff_transpose.mp hdom
  refine ⟨hM, fun i k ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hEmp | hNe
  · exact hEmp.elim i
  have heq : Aᵀ *ᵥ (fun j ↦ (A⁻¹) i j) = fun j ↦ (1 : Matrix ι ι ℝ) i j := by
    ext j
    have hrow : (A⁻¹ * A) i j = (1 : Matrix ι ι ℝ) i j := by
      rw [Matrix.nonsing_inv_mul A hdet]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hrow
  have hnonneg : ∀ j, 0 ≤ (1 : Matrix ι ι ℝ) i j := fun j ↦ by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  exact mulVec_nonneg_of_isRowDiagDominant_isZMatrix hZ_T hdom_T (fun j ↦ hdiag j) heq hnonneg k

/-- `repoMatrixFree P` is a nonsingular M-matrix with entrywise nonnegative inverse. -/
lemma repoMatrixFree_isNonsingularMMatrix_and_inv_nonneg {P : HospitalParams} (hP : P.WellPosed) :
    (repoMatrixFree P).IsNonsingularMMatrix ∧ ((repoMatrixFree P)⁻¹).IsEntrywiseNonneg :=
  inv_isEntrywiseNonneg_of_colDiagDom (repoMatrixFree_isZMatrix hP)
    (repoMatrixFree_isStrictlyColDiagDominant hP) (repoMatrixFree_diag_pos hP)

lemma repoMatrixFree_isUnit {P : HospitalParams} (hP : P.WellPosed) :
    IsUnit (repoMatrixFree P) :=
  (repoMatrixFree_isNonsingularMMatrix_and_inv_nonneg hP).1.isUnit

lemma repoMatrixFree_det_ne_zero {P : HospitalParams} (hP : P.WellPosed) :
    (repoMatrixFree P).det ≠ 0 :=
  (repoMatrixFree_isNonsingularMMatrix_and_inv_nonneg hP).1.det_ne_zero

lemma repoMatrixFree_isUnit_det {P : HospitalParams} (hP : P.WellPosed) :
    IsUnit (repoMatrixFree P).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (repoMatrixFree_isUnit hP)

lemma repoMatrixFree_inv_diag_pos {P : HospitalParams} (hP : P.WellPosed) (i : Fin 4) :
    0 < (repoMatrixFree P)⁻¹ i i := by
  have hM := repoMatrixFree_isNonsingularMMatrix_and_inv_nonneg hP
  have hinv : (repoMatrixFree P)⁻¹ * repoMatrixFree P = 1 :=
    Matrix.nonsing_inv_mul _ (repoMatrixFree_isUnit_det hP)
  have hrow := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i i) hinv
  rw [Matrix.mul_apply, Matrix.one_apply_eq, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ i)] at hrow
  have hZ' := Matrix.isZMatrix_iff.mp (repoMatrixFree_isZMatrix hP)
  have hsum_le : ∑ k ∈ Finset.univ.erase i, (repoMatrixFree P)⁻¹ i k * repoMatrixFree P k i ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos
      (hM.2 i k) (hZ' (Finset.mem_erase.mp hk).1)
  have hprod : 0 < (repoMatrixFree P)⁻¹ i i * repoMatrixFree P i i := by linarith
  exact pos_of_mul_pos_left hprod (repoMatrixFree_diag_pos hP i).le

/-- Net incoming flow vector `[lam1 + (qC+qN)*d21 - muE1, lam2*pc - served2C,
lam2*(1-pc) - served2N, lam3 - served3]` on `Fin 4`. -/
def repoNetRhs (P : HospitalParams) (x : FluidState) : Fin 4 → ℝ :=
  ![P.lam1 + (x.qC + x.qN) * P.d21 - x.muE1,
    P.lam2 * P.pc - served2C P x,
    P.lam2 * (1 - P.pc) - served2N P x,
    P.lam3 - served3 P x]

@[simp]
lemma repoNetRhs_zero (P : HospitalParams) (x : FluidState) :
    repoNetRhs P x 0 = P.lam1 + (x.qC + x.qN) * P.d21 - x.muE1 := rfl
@[simp]
lemma repoNetRhs_one (P : HospitalParams) (x : FluidState) :
    repoNetRhs P x 1 = P.lam2 * P.pc - served2C P x := rfl
@[simp]
lemma repoNetRhs_two (P : HospitalParams) (x : FluidState) :
    repoNetRhs P x 2 = P.lam2 * (1 - P.pc) - served2N P x := rfl
@[simp]
lemma repoNetRhs_three (P : HospitalParams) (x : FluidState) :
    repoNetRhs P x 3 = P.lam3 - served3 P x := rfl

/-- Fundamental linear conservation identity relating repositories `H`, served flows,
and Clinic queues: `repoMatrixFree P *ᵥ x.repoVec = repoNetRhs P x`. -/
lemma repoMatrixFree_mulVec_repoVec {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) :
    repoMatrixFree P *ᵥ x.repoVec = repoNetRhs P x := by
  have hHP := hx.flowHP
  have hLP := hx.flowLP
  have hC := hx.flowC
  have hN := hx.flowN
  have h1 := hx.flowH1
  have h2C := hx.flowH2C
  have h2N := hx.flowH2N
  have h3 := hx.flowH3
  rw [flowHPEq_def] at hHP
  rw [flowLPEq_def] at hLP
  rw [flowCEq_def] at hC
  rw [flowNEq_def] at hN
  rw [flowH1Eq_def] at h1
  rw [flowH2CEq_def] at h2C
  rw [flowH2NEq_def] at h2N
  rw [flowH3Eq_def] at h3
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i
  · change repoMatrixFree P 0 0 * x.repoVec 0 + repoMatrixFree P 0 1 * x.repoVec 1 +
      repoMatrixFree P 0 2 * x.repoVec 2 + repoMatrixFree P 0 3 * x.repoVec 3 =
      repoNetRhs P x 0
    simp only [repoMatrixFree_apply_00, repoMatrixFree_apply_01, repoMatrixFree_apply_02,
      repoMatrixFree_apply_03, FluidState.repoVec_zero, FluidState.repoVec_one,
      FluidState.repoVec_two, FluidState.repoVec_three, repoNetRhs_zero]
    linarith
  · change repoMatrixFree P 1 0 * x.repoVec 0 + repoMatrixFree P 1 1 * x.repoVec 1 +
      repoMatrixFree P 1 2 * x.repoVec 2 + repoMatrixFree P 1 3 * x.repoVec 3 =
      repoNetRhs P x 1
    simp only [repoMatrixFree_apply_10, repoMatrixFree_apply_11, repoMatrixFree_apply_12,
      repoMatrixFree_apply_13, FluidState.repoVec_zero, FluidState.repoVec_one,
      FluidState.repoVec_two, FluidState.repoVec_three, repoNetRhs_one, served2C_def]
    linarith
  · change repoMatrixFree P 2 0 * x.repoVec 0 + repoMatrixFree P 2 1 * x.repoVec 1 +
      repoMatrixFree P 2 2 * x.repoVec 2 + repoMatrixFree P 2 3 * x.repoVec 3 =
      repoNetRhs P x 2
    simp only [repoMatrixFree_apply_20, repoMatrixFree_apply_21, repoMatrixFree_apply_22,
      repoMatrixFree_apply_23, FluidState.repoVec_zero, FluidState.repoVec_one,
      FluidState.repoVec_two, FluidState.repoVec_three, repoNetRhs_two, served2N_def]
    linarith
  · change repoMatrixFree P 3 0 * x.repoVec 0 + repoMatrixFree P 3 1 * x.repoVec 1 +
      repoMatrixFree P 3 2 * x.repoVec 2 + repoMatrixFree P 3 3 * x.repoVec 3 =
      repoNetRhs P x 3
    simp only [repoMatrixFree_apply_30, repoMatrixFree_apply_31, repoMatrixFree_apply_32,
      repoMatrixFree_apply_33, FluidState.repoVec_zero, FluidState.repoVec_one,
      FluidState.repoVec_two, FluidState.repoVec_three, repoNetRhs_three, served3_def]
    linarith

/-- Total leaving/mortality conservation law obtained by summing all four rows of
`repoMatrixFree`: `(sig1+d10)*H1 + sig2*(H2C+H2N) + (d34+sig3)*H3 =
lam + (qC+qN)*d21 - totalCap`. -/
lemma weighted_repo_conservation {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) :
    (P.sig1 + P.d10) * x.h1 + P.sig2 * (x.h2C + x.h2N) + (P.d34 + P.sig3) * x.h3 =
      P.lam + (x.qC + x.qN) * P.d21 - x.totalCap := by
  have hM := repoMatrixFree_mulVec_repoVec hx
  have h0 : (repoMatrixFree P *ᵥ x.repoVec) 0 = repoNetRhs P x 0 := congrFun hM 0
  have h1 : (repoMatrixFree P *ᵥ x.repoVec) 1 = repoNetRhs P x 1 := congrFun hM 1
  have h2 : (repoMatrixFree P *ᵥ x.repoVec) 2 = repoNetRhs P x 2 := congrFun hM 2
  have h3 : (repoMatrixFree P *ᵥ x.repoVec) 3 = repoNetRhs P x 3 := congrFun hM 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    repoMatrixFree_apply_00, repoMatrixFree_apply_01, repoMatrixFree_apply_02,
    repoMatrixFree_apply_03, repoMatrixFree_apply_10, repoMatrixFree_apply_11,
    repoMatrixFree_apply_12, repoMatrixFree_apply_13, repoMatrixFree_apply_20,
    repoMatrixFree_apply_21, repoMatrixFree_apply_22, repoMatrixFree_apply_23,
    repoMatrixFree_apply_30, repoMatrixFree_apply_31, repoMatrixFree_apply_32,
    repoMatrixFree_apply_33, FluidState.repoVec_zero, FluidState.repoVec_one,
    FluidState.repoVec_two, FluidState.repoVec_three, repoNetRhs_zero,
    repoNetRhs_one, repoNetRhs_two, repoNetRhs_three] at h0 h1 h2 h3
  rw [totalCap_eq_sum_served hx, HospitalParams.lam_def]
  linarith

/-- Expressing `repoVec` explicitly via `(repoMatrixFree P)⁻¹ *ᵥ repoNetRhs P x`. -/
lemma repoVec_eq_inv_mulVec {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) :
    x.repoVec = (repoMatrixFree P)⁻¹ *ᵥ repoNetRhs P x := by
  rw [← repoMatrixFree_mulVec_repoVec hx, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (repoMatrixFree_isUnit_det hP), Matrix.one_mulVec]

/-- The 4x4 efficiency-dependent repository matrix `M(alpha)` governing `(16a)-(16d)`. -/
def repoMatrixAlpha (P : HospitalParams) (aE1 aE2 aE3 aC aN : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  repoMatrixFree P + diagonal ![aE1 * P.b1, (1 - (1 - aE2) * (1 - aC)) * P.b2,
    (1 - (1 - aE2) * (1 - aN)) * P.b2, aE3 * P.b3]

lemma repoMatrixAlpha_def (P : HospitalParams) (aE1 aE2 aE3 aC aN : ℝ) :
    repoMatrixAlpha P aE1 aE2 aE3 aC aN =
      repoMatrixFree P + diagonal ![aE1 * P.b1, (1 - (1 - aE2) * (1 - aC)) * P.b2,
        (1 - (1 - aE2) * (1 - aN)) * P.b2, aE3 * P.b3] := rfl

lemma repoMatrixAlpha_isStrictlyColDiagDominant {P : HospitalParams} (hP : P.WellPosed)
    {aE1 aE2 aE3 aC aN : ℝ} (ha1 : 0 ≤ aE1) (ha2 : 0 ≤ aE2 ∧ aE2 ≤ 1)
    (ha3 : 0 ≤ aE3) (haC : 0 ≤ aC ∧ aC ≤ 1) (haN : 0 ≤ aN ∧ aN ≤ 1) :
    (repoMatrixAlpha P aE1 aE2 aE3 aC aN).IsZMatrix ∧
      (repoMatrixAlpha P aE1 aE2 aE3 aC aN).IsStrictlyColDiagDominant ∧
      ∀ i, 0 < repoMatrixAlpha P aE1 aE2 aE3 aC aN i i := by
  have hd0 : 0 ≤ aE1 * P.b1 := mul_nonneg ha1 hP.b1_nonneg
  have h1c : (1 - aE2) * (1 - aC) ≤ 1 := by
    have h1 : 1 - aE2 ≤ 1 := by linarith [ha2.1]
    have h2 : 0 ≤ 1 - aC := sub_nonneg.mpr haC.2
    have h3 : 1 - aC ≤ 1 := by linarith [haC.1]
    nlinarith
  have h1n : (1 - aE2) * (1 - aN) ≤ 1 := by
    have h1 : 1 - aE2 ≤ 1 := by linarith [ha2.1]
    have h2 : 0 ≤ 1 - aN := sub_nonneg.mpr haN.2
    have h3 : 1 - aN ≤ 1 := by linarith [haN.1]
    nlinarith
  have hd1 : 0 ≤ (1 - (1 - aE2) * (1 - aC)) * P.b2 :=
    mul_nonneg (sub_nonneg.mpr h1c) hP.b2_nonneg
  have hd2 : 0 ≤ (1 - (1 - aE2) * (1 - aN)) * P.b2 :=
    mul_nonneg (sub_nonneg.mpr h1n) hP.b2_nonneg
  have hd3 : 0 ≤ aE3 * P.b3 := mul_nonneg ha3 hP.b3_nonneg
  set d : Fin 4 → ℝ := ![aE1 * P.b1, (1 - (1 - aE2) * (1 - aC)) * P.b2,
    (1 - (1 - aE2) * (1 - aN)) * P.b2, aE3 * P.b3]
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ by fin_cases i <;> assumption
  have hZ : (repoMatrixAlpha P aE1 aE2 aE3 aC aN).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    change repoMatrixFree P i j + diagonal d i j ≤ 0
    rw [diagonal_apply_ne _ hij, add_zero]
    exact (Matrix.isZMatrix_iff.mp (repoMatrixFree_isZMatrix hP)) hij
  have hdiag : ∀ i, 0 < repoMatrixAlpha P aE1 aE2 aE3 aC aN i i := fun i ↦ by
    change 0 < repoMatrixFree P i i + diagonal d i i
    rw [diagonal_apply_eq]
    exact add_pos_of_pos_of_nonneg (repoMatrixFree_diag_pos hP i) (hd_nn i)
  refine ⟨hZ, ?_, hdiag⟩
  rw [Matrix.isStrictlyColDiagDominant_iff]
  intro j
  have hdom0 := (Matrix.isStrictlyColDiagDominant_iff.mp
    (repoMatrixFree_isStrictlyColDiagDominant hP)) j
  have hoff : (repoMatrixAlpha P aE1 aE2 aE3 aC aN).offDiagColSum j =
      (repoMatrixFree P).offDiagColSum j := by
    rw [Matrix.offDiagColSum_def, Matrix.offDiagColSum_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    change ‖repoMatrixFree P i j + diagonal d i j‖ = ‖repoMatrixFree P i j‖
    rw [diagonal_apply_ne _ hij, add_zero]
  rw [hoff, Real.norm_of_nonneg (hdiag j).le]
  rw [Real.norm_of_nonneg (repoMatrixFree_diag_pos hP j).le] at hdom0
  change (repoMatrixFree P).offDiagColSum j < repoMatrixFree P j j + diagonal d j j
  rw [diagonal_apply_eq]
  linarith [hd_nn j]

/-- The 16 combinatorial congestion regimes (Table 2, `c1` through `c16`). -/
inductive Combination : Type
  | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8
  | c9 | c10 | c11 | c12 | c13 | c14 | c15 | c16
  deriving DecidableEq, Repr

namespace Combination

/-- 1-based paper numbering (`1..16`) of a `Combination`. -/
def toNat : Combination → ℕ
  | c1 => 1 | c2 => 2 | c3 => 3 | c4 => 4 | c5 => 5 | c6 => 6 | c7 => 7 | c8 => 8
  | c9 => 9 | c10 => 10 | c11 => 11 | c12 => 12 | c13 => 13 | c14 => 14 | c15 => 15 | c16 => 16

@[simp] lemma toNat_c1 : toNat c1 = 1 := rfl
@[simp] lemma toNat_c2 : toNat c2 = 2 := rfl
@[simp] lemma toNat_c3 : toNat c3 = 3 := rfl
@[simp] lemma toNat_c4 : toNat c4 = 4 := rfl
@[simp] lemma toNat_c5 : toNat c5 = 5 := rfl
@[simp] lemma toNat_c6 : toNat c6 = 6 := rfl
@[simp] lemma toNat_c7 : toNat c7 = 7 := rfl
@[simp] lemma toNat_c8 : toNat c8 = 8 := rfl
@[simp] lemma toNat_c9 : toNat c9 = 9 := rfl
@[simp] lemma toNat_c10 : toNat c10 = 10 := rfl
@[simp] lemma toNat_c11 : toNat c11 = 11 := rfl
@[simp] lemma toNat_c12 : toNat c12 = 12 := rfl
@[simp] lemma toNat_c13 : toNat c13 = 13 := rfl
@[simp] lemma toNat_c14 : toNat c14 = 14 := rfl
@[simp] lemma toNat_c15 : toNat c15 = 15 := rfl
@[simp] lemma toNat_c16 : toNat c16 = 16 := rfl

lemma toNat_injective : Function.Injective toNat := by
  intro a b h
  cases a <;> cases b <;> first | rfl | simp [toNat] at h

instance : Fintype Combination where
  elems := {c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16}
  complete x := by cases x <;> simp

@[simp]
lemma card_combination : Fintype.card Combination = 16 := by decide

/-- Exact efficiency-tuple specification `(alpha_1^E, alpha_2^E, alpha_3^E, alpha^C, alpha^N)`
of each of the 16 combinations in Table 2. -/
def InComb (c : Combination) (x : FluidState) : Prop :=
  (match c with
    | c1 | c2 | c3 | c4 => x.aE1 = 1 ∧ x.aE2 = 1 ∧ x.aE3 = 1
    | c5 | c6 | c7 | c8 => x.aE1 = 1 ∧ (0 ≤ x.aE2 ∧ x.aE2 < 1) ∧ x.aE3 = 1
    | c9 | c10 | c11 | c12 => x.aE1 = 1 ∧ x.aE2 = 0 ∧ (0 ≤ x.aE3 ∧ x.aE3 < 1)
    | c13 | c14 | c15 | c16 => (0 ≤ x.aE1 ∧ x.aE1 < 1) ∧ x.aE2 = 0 ∧ x.aE3 = 0) ∧
  (match c with
    | c1 | c5 | c9 | c13 => x.aC = 1 ∧ x.aN = 1
    | c2 | c6 | c10 | c14 => (0 ≤ x.aC ∧ x.aC < 1) ∧ x.aN = 1
    | c3 | c7 | c11 | c15 => x.aC = 1 ∧ (0 ≤ x.aN ∧ x.aN < 1)
    | c4 | c8 | c12 | c16 => (0 ≤ x.aC ∧ x.aC < 1) ∧ (0 ≤ x.aN ∧ x.aN < 1))

lemma inComb_def (c : Combination) (x : FluidState) :
    InComb c x ↔
      ((match c with
        | c1 | c2 | c3 | c4 => x.aE1 = 1 ∧ x.aE2 = 1 ∧ x.aE3 = 1
        | c5 | c6 | c7 | c8 => x.aE1 = 1 ∧ (0 ≤ x.aE2 ∧ x.aE2 < 1) ∧ x.aE3 = 1
        | c9 | c10 | c11 | c12 => x.aE1 = 1 ∧ x.aE2 = 0 ∧ (0 ≤ x.aE3 ∧ x.aE3 < 1)
        | c13 | c14 | c15 | c16 => (0 ≤ x.aE1 ∧ x.aE1 < 1) ∧ x.aE2 = 0 ∧ x.aE3 = 0) ∧
      (match c with
        | c1 | c5 | c9 | c13 => x.aC = 1 ∧ x.aN = 1
        | c2 | c6 | c10 | c14 => (0 ≤ x.aC ∧ x.aC < 1) ∧ x.aN = 1
        | c3 | c7 | c11 | c15 => x.aC = 1 ∧ (0 ≤ x.aN ∧ x.aN < 1)
        | c4 | c8 | c12 | c16 => (0 ≤ x.aC ∧ x.aC < 1) ∧ (0 ≤ x.aN ∧ x.aN < 1))) :=
  Iff.rfl

/-- Feasibility restricted to combination `c`. -/
def IsFeasibleIn (P : HospitalParams) (Gam : ℝ) (c : Combination) (x : FluidState) : Prop :=
  IsFeasible P Gam x ∧ InComb c x

lemma isFeasibleIn_def (P : HospitalParams) (Gam : ℝ) (c : Combination) (x : FluidState) :
    IsFeasibleIn P Gam c x ↔ IsFeasible P Gam x ∧ InComb c x := Iff.rfl

/-- Candidate optimality inside combination `c`. -/
def IsCandidateOpt (P : HospitalParams) (Gam : ℝ) (c : Combination) (x : FluidState) : Prop :=
  IsFeasibleIn P Gam c x ∧ ∀ y : FluidState, IsFeasibleIn P Gam c y → objective P x ≤ objective P y

lemma isCandidateOpt_def (P : HospitalParams) (Gam : ℝ) (c : Combination) (x : FluidState) :
    IsCandidateOpt P Gam c x ↔
      IsFeasibleIn P Gam c x ∧
        ∀ y : FluidState, IsFeasibleIn P Gam c y → objective P x ≤ objective P y :=
  Iff.rfl

end Combination

/-- Canonical non-degenerate witness parameters (adapted from Example 1 in Table 4)
satisfying all standing well-posedness hypotheses. -/
noncomputable def ex1Params : HospitalParams where
  lam1 := 3 / 5
  lam2 := 6 / 5
  lam3 := 1 / 5
  s1 := 1 / 2
  s2 := 1 / 4
  s3 := 1 / 8
  p := 7 / 10
  pc := 17 / 20
  r := 1 / 5
  B := 1 / 10
  phi := 1 / 2
  d10 := 3 / 10
  d12 := 3 / 10
  d21 := 3 / 10
  d23 := 3 / 10
  d32 := 1 / 5
  d34 := 1 / 5
  b1 := 1 / 4
  b2 := 1 / 4
  b3 := 1 / 4
  sig1 := 1 / 5
  sig2 := 1 / 5
  sig3 := 1 / 5

lemma ex1Params_lam1 : ex1Params.lam1 = 3 / 5 := rfl
lemma ex1Params_lam2 : ex1Params.lam2 = 6 / 5 := rfl
lemma ex1Params_lam3 : ex1Params.lam3 = 1 / 5 := rfl
lemma ex1Params_s2 : ex1Params.s2 = 1 / 4 := rfl
lemma ex1Params_p : ex1Params.p = 7 / 10 := rfl
lemma ex1Params_pc : ex1Params.pc = 17 / 20 := rfl
lemma ex1Params_B : ex1Params.B = 1 / 10 := rfl
lemma ex1Params_phi : ex1Params.phi = 1 / 2 := rfl
lemma ex1Params_d21 : ex1Params.d21 = 3 / 10 := rfl
lemma ex1Params_lam : ex1Params.lam = 2 := by
  rw [HospitalParams.lam_def, ex1Params_lam1, ex1Params_lam2, ex1Params_lam3]; norm_num

lemma ex1Params_wellPosed : ex1Params.WellPosed := by
  refine ⟨by norm_num [ex1Params], by norm_num [ex1Params], by norm_num [ex1Params],
    by norm_num [ex1Params], by norm_num [ex1Params], by norm_num [ex1Params],
    by norm_num [ex1Params], by norm_num [ex1Params], by norm_num [ex1Params],
    by norm_num [ex1Params], by norm_num [ex1Params], by norm_num [ex1Params],
    by norm_num [ex1Params], by norm_num [ex1Params], by norm_num [ex1Params],
    by norm_num [ex1Params], by norm_num [ex1Params], by norm_num [ex1Params],
    by norm_num [ex1Params], by norm_num [ex1Params], by norm_num [ex1Params],
    by norm_num [ex1Params], by norm_num [ex1Params], by norm_num [ex1Params],
    by norm_num [ex1Params], by norm_num [ex1Params], by norm_num [ex1Params],
    by norm_num [ex1Params], by norm_num [ex1Params], by norm_num [ex1Params]⟩

/-- Standing-hypothesis non-vacuity witness: there exist non-degenerate well-posed parameters
with distinct `P(covid) > 1/2`, distinct `s_1 > s_2 > s_3 > 0`, and positive capacity. -/
theorem nonvacuity_standing_hypotheses :
    ∃ P : HospitalParams, P.WellPosed ∧ P.pc > 1 / 2 ∧ P.lam = 2 := by
  refine ⟨ex1Params, ex1Params_wellPosed, by norm_num [ex1Params], ?_⟩
  rw [HospitalParams.lam_def]
  norm_num [ex1Params]

end

end Papers.arxiv_2207_05016

