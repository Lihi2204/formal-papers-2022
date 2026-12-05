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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Papers.arxiv_2207_05016.Defs
import Mathlib.Analysis.Convex.Combination

/-!
# Multi-Period Carryover Model, Linearity Regimes, and Switching Points for arXiv:2207.05016

Formalizes Section 5.1 and Section 5.2 (through `lem: candidateoptsolnspd1`) of Deshpande, Marla,
Scheller-Wolf, and Singh (`arXiv:2207.05016v1`): carryover buffers `(22)-(25)`, effective
parameters `(26a)-(26d)`, two-period and `n`-period formulations `(26)`, `lem: 2periodlemma`
(plus Combination-6 counterexample), `lem: linearperiod1` (plus `10_a` counterexample), and
`lem: candidateoptsolnspd1` (polytope-halfspace convex-hull representation via `E^1 ∪ S^1`).
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix

/-! ## Section 1: Carryover Buffers, Effective Parameters, and Multi-Period Objective -/

/-- Severity-2 COVID, non-COVID, and total patient flows entering LPED. -/
def s2CovidLPFlow (P : HospitalParams) (x : FluidState) : ℝ :=
  (1 - P.p) * (P.lam2 * P.pc + P.b2 * x.h2C) * x.aE2 +
    (P.p * P.lam2 * P.pc + P.p * P.b2 * x.h2C) * (1 - x.aC) * x.aE2
lemma s2CovidLPFlow_def (P : HospitalParams) (x : FluidState) : s2CovidLPFlow P x =
    (1 - P.p) * (P.lam2 * P.pc + P.b2 * x.h2C) * x.aE2 +
      (P.p * P.lam2 * P.pc + P.p * P.b2 * x.h2C) * (1 - x.aC) * x.aE2 := by rfl
lemma s2CovidLPFlow_eq (P : HospitalParams) (x : FluidState) :
    s2CovidLPFlow P x = (1 - P.p * x.aC) * (P.lam2 * P.pc + P.b2 * x.h2C) * x.aE2 := by
  rw [s2CovidLPFlow_def]; ring
/-- Severity-2 non-COVID patient flow entering LPED. -/
def s2NonCovidLPFlow (P : HospitalParams) (x : FluidState) : ℝ :=
  (1 - P.p) * (P.lam2 * (1 - P.pc) + P.b2 * x.h2N) * x.aE2 +
    (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * x.h2N) * (1 - x.aN) * x.aE2
lemma s2NonCovidLPFlow_def (P : HospitalParams) (x : FluidState) : s2NonCovidLPFlow P x =
    (1 - P.p) * (P.lam2 * (1 - P.pc) + P.b2 * x.h2N) * x.aE2 +
      (P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * x.h2N) * (1 - x.aN) * x.aE2 := by rfl
lemma s2NonCovidLPFlow_eq (P : HospitalParams) (x : FluidState) : s2NonCovidLPFlow P x =
    (1 - P.p * x.aN) * (P.lam2 * (1 - P.pc) + P.b2 * x.h2N) * x.aE2 := by
  rw [s2NonCovidLPFlow_def]; ring
/-- Total severity-2 patient flow entering LPED (COVID plus non-COVID). -/
def s2LPFlow (P : HospitalParams) (x : FluidState) : ℝ := s2CovidLPFlow P x + s2NonCovidLPFlow P x
lemma s2LPFlow_def (P : HospitalParams) (x : FluidState) :
    s2LPFlow P x = s2CovidLPFlow P x + s2NonCovidLPFlow P x := by rfl
lemma s2LPFlow_add_served3 {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : s2LPFlow P x + served3 P x = x.muE23 := by
  have hLP := hx.flowLP; rw [flowLPEq_def] at hLP
  rw [s2LPFlow_def, s2CovidLPFlow_def, s2NonCovidLPFlow_def, served3_def]; linarith

lemma s2CovidLPFlow_nonneg {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : 0 ≤ s2CovidLPFlow P x := by
  rw [s2CovidLPFlow_eq]; exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (by nlinarith [hP.p_le_one,
    hx.aC_mem])) (by nlinarith [hP.lam2_pos, hP.pc_pos, hP.b2_nonneg, hx.h_nonneg])) hx.aE2_mem.1
lemma s2NonCovidLPFlow_nonneg {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : 0 ≤ s2NonCovidLPFlow P x := by
  rw [s2NonCovidLPFlow_eq]; exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (by nlinarith [hP.p_le_one,
    hx.aN_mem])) (by nlinarith [hP.lam2_pos, hP.pc_lt_one, hP.b2_nonneg, hx.h_nonneg])) hx.aE2_mem.1
lemma s2LPFlow_nonneg {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : 0 ≤ s2LPFlow P x := by
  rw [s2LPFlow_def]; exact add_nonneg (s2CovidLPFlow_nonneg hP hx) (s2NonCovidLPFlow_nonneg hP hx)
lemma s2CovidLPFlow_pos {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) (ha2 : 0 < x.aE2) (hp : P.p < 1 ∨ x.aC < 1) :
    0 < s2CovidLPFlow P x := by
  rw [s2CovidLPFlow_eq]
  exact mul_pos (mul_pos (by rcases hp with h | h <;> nlinarith [hP.p_nonneg, hP.p_le_one,
    hx.aC_mem]) (by nlinarith [mul_pos hP.lam2_pos hP.pc_pos, hP.b2_nonneg, hx.h_nonneg])) ha2
lemma s2NonCovidLPFlow_pos {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) (ha2 : 0 < x.aE2) (hp : P.p < 1 ∨ x.aN < 1) :
    0 < s2NonCovidLPFlow P x := by
  rw [s2NonCovidLPFlow_eq]
  exact mul_pos (mul_pos (by rcases hp with h | h <;> nlinarith [hP.p_nonneg, hP.p_le_one,
    hx.aN_mem]) (by nlinarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one), hP.b2_nonneg,
    hx.h_nonneg])) ha2
lemma s2LPFlow_pos {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) (ha2 : 0 < x.aE2) (hp : P.p < 1 ∨ x.aC < 1 ∨ x.aN < 1) :
    0 < s2LPFlow P x := by
  rw [s2LPFlow_def]; rcases hp with h | h | h
  · linarith [s2CovidLPFlow_pos hP hx ha2 (Or.inl h), s2NonCovidLPFlow_nonneg hP hx]
  · linarith [s2CovidLPFlow_pos hP hx ha2 (Or.inr h), s2NonCovidLPFlow_nonneg hP hx]
  · linarith [s2CovidLPFlow_nonneg hP hx, s2NonCovidLPFlow_pos hP hx ha2 (Or.inr h)]

/-- Carryover buffers `(22)-(25)` for severities `1`, `2` (COVID/non-COVID), and `3`. -/
def bufferS1 (x : FluidState) : ℝ := x.h1 + x.qE1
lemma bufferS1_def (x : FluidState) : bufferS1 x = x.h1 + x.qE1 := by rfl
/-- Severity-2 COVID carryover buffer `(23)`. -/
noncomputable def bufferS2C (P : HospitalParams) (x : FluidState) : ℝ := x.h2C + (if x.aE3 = 1
  then if s2LPFlow P x = 0 then 0 else x.qE23 * (s2CovidLPFlow P x / s2LPFlow P x) else 0) + x.qC
lemma bufferS2C_def (P : HospitalParams) (x : FluidState) : bufferS2C P x = x.h2C + (if x.aE3 = 1
  then if s2LPFlow P x = 0 then 0 else x.qE23 * (s2CovidLPFlow P x / s2LPFlow P x) else 0) +
  x.qC := by rfl

/-- Severity-2 non-COVID carryover buffer `(24)`. -/
noncomputable def bufferS2N (P : HospitalParams) (x : FluidState) : ℝ := x.h2N + (if x.aE3 = 1
  then if s2LPFlow P x = 0 then 0 else x.qE23 * (s2NonCovidLPFlow P x / s2LPFlow P x) else 0) +
  x.qN
lemma bufferS2N_def (P : HospitalParams) (x : FluidState) : bufferS2N P x = x.h2N + (if x.aE3 = 1
  then if s2LPFlow P x = 0 then 0 else x.qE23 * (s2NonCovidLPFlow P x / s2LPFlow P x) else 0) +
  x.qN := by rfl

/-- Severity-3 carryover buffer `(25)`. -/
noncomputable def bufferS3 (x : FluidState) : ℝ := x.h3 + (if x.aE3 < 1 then x.qE23 else 0)
lemma bufferS3_def (x : FluidState) :
    bufferS3 x = x.h3 + (if x.aE3 < 1 then x.qE23 else 0) := by rfl
lemma bufferS2C_eq_of_aE3_ne_one {P : HospitalParams} {x : FluidState} (h : x.aE3 ≠ 1) :
    bufferS2C P x = x.h2C + x.qC := by simp [bufferS2C_def, h]
lemma bufferS2N_eq_of_aE3_ne_one {P : HospitalParams} {x : FluidState} (h : x.aE3 ≠ 1) :
    bufferS2N P x = x.h2N + x.qN := by simp [bufferS2N_def, h]
lemma bufferS2C_eq_of_qE23_eq_zero {P : HospitalParams} {x : FluidState} (h : x.qE23 = 0) :
    bufferS2C P x = x.h2C + x.qC := by rw [bufferS2C_def, h]; split_ifs <;> simp
lemma bufferS2N_eq_of_qE23_eq_zero {P : HospitalParams} {x : FluidState} (h : x.qE23 = 0) :
    bufferS2N P x = x.h2N + x.qN := by rw [bufferS2N_def, h]; split_ifs <;> simp
lemma bufferS3_eq_of_aE3_lt_one {x : FluidState} (h : x.aE3 < 1) :
    bufferS3 x = x.h3 + x.qE23 := by simp [bufferS3_def, h]
lemma bufferS3_eq_of_one_le_aE3 {x : FluidState} (h : 1 ≤ x.aE3) :
    bufferS3 x = x.h3 := by simp [bufferS3_def, not_lt.mpr h]
lemma bufferS2C_add_bufferS2N_eq {P : HospitalParams} {x : FluidState}
    (h : x.aE3 ≠ 1 ∨ s2LPFlow P x ≠ 0) : bufferS2C P x + bufferS2N P x =
      x.h2C + x.h2N + (if x.aE3 = 1 then x.qE23 else 0) + x.qC + x.qN := by
  rw [bufferS2C_def, bufferS2N_def]
  by_cases ha : x.aE3 = 1
  · have hf : s2LPFlow P x ≠ 0 := h.resolve_left (not_not.mpr ha)
    simp only [ha, ↓reduceIte, hf]; rw [s2LPFlow_def] at hf ⊢
    have hs : x.qE23 * (s2CovidLPFlow P x / (s2CovidLPFlow P x + s2NonCovidLPFlow P x)) +
        x.qE23 * (s2NonCovidLPFlow P x / (s2CovidLPFlow P x + s2NonCovidLPFlow P x)) = x.qE23 := by
      field_simp [hf]
    linarith
  · simp only [ha, ↓reduceIte]; ring
lemma bufferS1_nonneg {P : HospitalParams} {Gam : ℝ} {x : FluidState} (hx : IsFeasible P Gam x) :
    0 ≤ bufferS1 x := by rw [bufferS1_def]; linarith [hx.h_nonneg, hx.q_nonneg]
lemma bufferS2C_nonneg {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : 0 ≤ bufferS2C P x := by
  rw [bufferS2C_def]; split_ifs
  · linarith [hx.h_nonneg, hx.q_nonneg]
  · have := mul_nonneg hx.q_nonneg.2.1 (div_nonneg (s2CovidLPFlow_nonneg hP hx)
      (s2LPFlow_nonneg hP hx)); linarith [hx.h_nonneg, hx.q_nonneg]
  · linarith [hx.h_nonneg, hx.q_nonneg]
lemma bufferS2N_nonneg {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : 0 ≤ bufferS2N P x := by
  rw [bufferS2N_def]; split_ifs
  · linarith [hx.h_nonneg, hx.q_nonneg]
  · have := mul_nonneg hx.q_nonneg.2.1 (div_nonneg (s2NonCovidLPFlow_nonneg hP hx)
      (s2LPFlow_nonneg hP hx)); linarith [hx.h_nonneg, hx.q_nonneg]
  · linarith [hx.h_nonneg, hx.q_nonneg]
lemma bufferS3_nonneg {P : HospitalParams} {Gam : ℝ} {x : FluidState} (hx : IsFeasible P Gam x) :
    0 ≤ bufferS3 x := by rw [bufferS3_def]; split_ifs <;> linarith [hx.h_nonneg, hx.q_nonneg]

/-- Effective parameters for a period of length `t` with buffers `(b1, b2C, b2N, b3)` `(26a-d)`. -/
noncomputable def effectiveParams (P : HospitalParams) (t b1 b2C b2N b3 : ℝ) : HospitalParams where
  lam1 := P.lam1 + b1 / t; lam2 := P.lam2 + (b2C + b2N) / t; lam3 := P.lam3 + b3 / t
  s1 := P.s1; s2 := P.s2; s3 := P.s3; p := P.p
  pc := (P.lam2 * P.pc + b2C / t) / (P.lam2 + (b2C + b2N) / t)
  r := P.r; B := P.B; phi := P.phi; d10 := P.d10; d12 := P.d12; d21 := P.d21; d23 := P.d23
  d32 := P.d32; d34 := P.d34; b1 := P.b1; b2 := P.b2; b3 := P.b3
  sig1 := P.sig1; sig2 := P.sig2; sig3 := P.sig3
section EffectiveParamsSimp
variable (P : HospitalParams) (t b1 b2C b2N b3 : ℝ)
@[simp] lemma effectiveParams_lam1 :
    (effectiveParams P t b1 b2C b2N b3).lam1 = P.lam1 + b1 / t := by rfl
@[simp] lemma effectiveParams_lam2 :
    (effectiveParams P t b1 b2C b2N b3).lam2 = P.lam2 + (b2C + b2N) / t := by rfl
@[simp] lemma effectiveParams_lam3 :
    (effectiveParams P t b1 b2C b2N b3).lam3 = P.lam3 + b3 / t := by rfl
@[simp] lemma effectiveParams_s1 : (effectiveParams P t b1 b2C b2N b3).s1 = P.s1 := by rfl
@[simp] lemma effectiveParams_s2 : (effectiveParams P t b1 b2C b2N b3).s2 = P.s2 := by rfl
@[simp] lemma effectiveParams_s3 : (effectiveParams P t b1 b2C b2N b3).s3 = P.s3 := by rfl
@[simp] lemma effectiveParams_p : (effectiveParams P t b1 b2C b2N b3).p = P.p := by rfl
@[simp] lemma effectiveParams_pc : (effectiveParams P t b1 b2C b2N b3).pc =
    (P.lam2 * P.pc + b2C / t) / (P.lam2 + (b2C + b2N) / t) := by rfl
@[simp] lemma effectiveParams_r : (effectiveParams P t b1 b2C b2N b3).r = P.r := by rfl
@[simp] lemma effectiveParams_B : (effectiveParams P t b1 b2C b2N b3).B = P.B := by rfl
@[simp] lemma effectiveParams_phi : (effectiveParams P t b1 b2C b2N b3).phi = P.phi := by rfl
@[simp] lemma effectiveParams_d10 : (effectiveParams P t b1 b2C b2N b3).d10 = P.d10 := by rfl
@[simp] lemma effectiveParams_d12 : (effectiveParams P t b1 b2C b2N b3).d12 = P.d12 := by rfl
@[simp] lemma effectiveParams_d21 : (effectiveParams P t b1 b2C b2N b3).d21 = P.d21 := by rfl
@[simp] lemma effectiveParams_d23 : (effectiveParams P t b1 b2C b2N b3).d23 = P.d23 := by rfl
@[simp] lemma effectiveParams_d32 : (effectiveParams P t b1 b2C b2N b3).d32 = P.d32 := by rfl
@[simp] lemma effectiveParams_d34 : (effectiveParams P t b1 b2C b2N b3).d34 = P.d34 := by rfl
@[simp] lemma effectiveParams_b1 : (effectiveParams P t b1 b2C b2N b3).b1 = P.b1 := by rfl
@[simp] lemma effectiveParams_b2 : (effectiveParams P t b1 b2C b2N b3).b2 = P.b2 := by rfl
@[simp] lemma effectiveParams_b3 : (effectiveParams P t b1 b2C b2N b3).b3 = P.b3 := by rfl
@[simp] lemma effectiveParams_sig1 : (effectiveParams P t b1 b2C b2N b3).sig1 = P.sig1 := by rfl
@[simp] lemma effectiveParams_sig2 : (effectiveParams P t b1 b2C b2N b3).sig2 = P.sig2 := by rfl
@[simp] lemma effectiveParams_sig3 : (effectiveParams P t b1 b2C b2N b3).sig3 = P.sig3 := by rfl
@[simp] lemma effectiveParams_tauE1 :
    (effectiveParams P t b1 b2C b2N b3).tauE1 = P.tauE1 := by rfl
@[simp] lemma effectiveParams_tauE2 :
    (effectiveParams P t b1 b2C b2N b3).tauE2 = P.tauE2 := by rfl
@[simp] lemma effectiveParams_tauE3 :
    (effectiveParams P t b1 b2C b2N b3).tauE3 = P.tauE3 := by rfl
@[simp] lemma effectiveParams_tauC : (effectiveParams P t b1 b2C b2N b3).tauC = P.tauC := by rfl
@[simp] lemma effectiveParams_tauN : (effectiveParams P t b1 b2C b2N b3).tauN = P.tauN := by rfl
end EffectiveParamsSimp
lemma effectiveParams_lam2_mul_pc {P : HospitalParams} {t b1 b2C b2N b3 : ℝ}
    (h : P.lam2 + (b2C + b2N) / t ≠ 0) :
    (effectiveParams P t b1 b2C b2N b3).lam2 * (effectiveParams P t b1 b2C b2N b3).pc =
      P.lam2 * P.pc + b2C / t := by
  simp only [effectiveParams_lam2, effectiveParams_pc]; exact mul_div_cancel₀ _ h
lemma effectiveParams_lam2_mul_one_sub_pc {P : HospitalParams} {t b1 b2C b2N b3 : ℝ}
    (h : P.lam2 + (b2C + b2N) / t ≠ 0) :
    (effectiveParams P t b1 b2C b2N b3).lam2 * (1 - (effectiveParams P t b1 b2C b2N b3).pc) =
      P.lam2 * (1 - P.pc) + b2N / t := by
  rw [mul_sub, mul_one, effectiveParams_lam2_mul_pc h, effectiveParams_lam2]; ring
theorem effectiveParams_wellPosed {P : HospitalParams} (hP : P.WellPosed) {t b1 b2C b2N b3 : ℝ}
    (ht : 0 < t) (hb1 : 0 ≤ b1) (hb2C : 0 ≤ b2C) (hb2N : 0 ≤ b2N) (hb3 : 0 ≤ b3) :
    (effectiveParams P t b1 b2C b2N b3).WellPosed := by
  have hlam2 : 0 < P.lam2 + (b2C + b2N) / t :=
    add_pos_of_pos_of_nonneg hP.lam2_pos (div_nonneg (add_nonneg hb2C hb2N) ht.le)
  have hnum : 0 < P.lam2 * P.pc + b2C / t :=
    add_pos_of_pos_of_nonneg (mul_pos hP.lam2_pos hP.pc_pos) (div_nonneg hb2C ht.le)
  have hdiff : 0 < P.lam2 * (1 - P.pc) + b2N / t :=
    add_pos_of_pos_of_nonneg (mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one))
      (div_nonneg hb2N ht.le)
  refine ⟨add_pos_of_pos_of_nonneg hP.lam1_pos (div_nonneg hb1 ht.le), hlam2,
    add_pos_of_pos_of_nonneg hP.lam3_pos (div_nonneg hb3 ht.le), hP.s3_pos, hP.s3_lt_s2,
    hP.s2_lt_s1, hP.s1_lt_one, hP.p_nonneg, hP.p_le_one, div_pos hnum hlam2, ?_, hP.r_pos,
    hP.B_pos, hP.phi_pos, hP.phi_le_one, hP.d10_nonneg, hP.d12_nonneg, hP.d21_nonneg,
    hP.d23_nonneg, hP.d32_nonneg, hP.d34_nonneg, hP.row1_le_one, hP.row2_le_one,
    hP.row3_le_one, hP.b1_nonneg, hP.b2_nonneg, hP.b3_nonneg, hP.sig1_pos, hP.sig2_pos,
    hP.sig3_pos⟩
  rw [effectiveParams_pc, div_lt_one hlam2]
  linarith [show (b2C + b2N) / t = b2C / t + b2N / t by ring,
    show P.lam2 * P.pc + P.lam2 * (1 - P.pc) = P.lam2 by ring]
@[simp] lemma objective_effectiveParams (P : HospitalParams) (t b1 b2C b2N b3 : ℝ)
    (x : FluidState) : objective (effectiveParams P t b1 b2C b2N b3) x = objective P x := by
  simp [objective_def]

/-- Effective Period-2 parameters, terminal penalty, and two-period objective `(26)`. -/
noncomputable def carryoverParams (P1 P2 : HospitalParams) (t2 : ℝ) (x1 : FluidState) :
    HospitalParams :=
  effectiveParams P2 t2 (bufferS1 x1) (bufferS2C P1 x1) (bufferS2N P1 x1) (bufferS3 x1)
lemma carryoverParams_def (P1 P2 : HospitalParams) (t2 : ℝ) (x1 : FluidState) :
    carryoverParams P1 P2 t2 x1 = effectiveParams P2 t2 (bufferS1 x1) (bufferS2C P1 x1)
      (bufferS2N P1 x1) (bufferS3 x1) := by rfl
lemma carryoverParams_wellPosed {P1 P2 : HospitalParams} (hP1 : P1.WellPosed)
    (hP2 : P2.WellPosed) {Gam1 t2 : ℝ} {x1 : FluidState} (hx1 : IsFeasible P1 Gam1 x1)
    (ht2 : 0 < t2) : (carryoverParams P1 P2 t2 x1).WellPosed :=
  effectiveParams_wellPosed hP2 ht2 (bufferS1_nonneg hx1) (bufferS2C_nonneg hP1 hx1)
    (bufferS2N_nonneg hP1 hx1) (bufferS3_nonneg hx1)
/-- End-of-horizon weighted queue and repository penalty in `(eqn: 2periodobjective)`. -/
noncomputable def terminalPenalty (P : HospitalParams) (x : FluidState) : ℝ := P.s1 * bufferS1 x +
  P.s2 * (x.h2C + x.h2N + (if x.aE3 = 1 then x.qE23 else 0) + x.qC + x.qN) + P.s3 * bufferS3 x
lemma terminalPenalty_def (P : HospitalParams) (x : FluidState) : terminalPenalty P x =
    P.s1 * bufferS1 x + P.s2 * (x.h2C + x.h2N + (if x.aE3 = 1 then x.qE23 else 0) +
      x.qC + x.qN) + P.s3 * bufferS3 x := by rfl

/-- Unnormalized two-period objective numerator before dividing by `t1 + t2`. -/
noncomputable def twoPeriodUnnormObj (P1 P2 : HospitalParams) (t1 t2 : ℝ) (x1 x2 : FluidState) :
    ℝ := objective P1 x1 * t1 + objective (carryoverParams P1 P2 t2 x1) x2 * t2 +
  terminalPenalty P2 x2
lemma twoPeriodUnnormObj_def (P1 P2 : HospitalParams) (t1 t2 : ℝ) (x1 x2 : FluidState) :
    twoPeriodUnnormObj P1 P2 t1 t2 x1 x2 = objective P1 x1 * t1 +
      objective (carryoverParams P1 P2 t2 x1) x2 * t2 + terminalPenalty P2 x2 := by rfl
lemma twoPeriodUnnormObj_eq (P1 P2 : HospitalParams) (t1 t2 : ℝ) (x1 x2 : FluidState) :
    twoPeriodUnnormObj P1 P2 t1 t2 x1 x2 =
      objective P1 x1 * t1 + objective P2 x2 * t2 + terminalPenalty P2 x2 := by
  rw [twoPeriodUnnormObj_def, carryoverParams_def, objective_effectiveParams]

/-- Time-averaged two-period objective `(eqn: 2periodobjective)`. -/
noncomputable def twoPeriodObj (P1 P2 : HospitalParams) (t1 t2 : ℝ) (x1 x2 : FluidState) : ℝ :=
  if t1 + t2 = 0 then 0 else twoPeriodUnnormObj P1 P2 t1 t2 x1 x2 / (t1 + t2)
lemma twoPeriodObj_def (P1 P2 : HospitalParams) (t1 t2 : ℝ) (x1 x2 : FluidState) :
    twoPeriodObj P1 P2 t1 t2 x1 x2 =
      if t1 + t2 = 0 then 0 else twoPeriodUnnormObj P1 P2 t1 t2 x1 x2 / (t1 + t2) := by rfl
lemma twoPeriodObj_eq_of_pos {P1 P2 : HospitalParams} {t1 t2 : ℝ} (hT : 0 < t1 + t2)
    (x1 x2 : FluidState) : twoPeriodObj P1 P2 t1 t2 x1 x2 =
      twoPeriodUnnormObj P1 P2 t1 t2 x1 x2 / (t1 + t2) := by simp [twoPeriodObj_def, hT.ne']

/-- Feasibility of a two-period fluid state pair `(x1, x2)` with carryover into Period 2. -/
def TwoPeriodFeasible (P1 P2 : HospitalParams) (Gam1 Gam2 t2 : ℝ) (x1 x2 : FluidState) : Prop :=
  IsFeasible P1 Gam1 x1 ∧ IsFeasible (carryoverParams P1 P2 t2 x1) Gam2 x2
lemma twoPeriodFeasible_iff (P1 P2 : HospitalParams) (Gam1 Gam2 t2 : ℝ) (x1 x2 : FluidState) :
    TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 x1 x2 ↔
      IsFeasible P1 Gam1 x1 ∧ IsFeasible (carryoverParams P1 P2 t2 x1) Gam2 x2 := by rfl

/-- Global optimality of a two-period fluid state pair `(x1, x2)` under `twoPeriodObj`. -/
def TwoPeriodOptimal (P1 P2 : HospitalParams) (Gam1 Gam2 t1 t2 : ℝ) (x1 x2 : FluidState) : Prop :=
  TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 x1 x2 ∧ ∀ y1 y2 : FluidState,
    TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 y1 y2 →
      twoPeriodObj P1 P2 t1 t2 x1 x2 ≤ twoPeriodObj P1 P2 t1 t2 y1 y2
lemma twoPeriodOptimal_iff (P1 P2 : HospitalParams) (Gam1 Gam2 t1 t2 : ℝ) (x1 x2 : FluidState) :
    TwoPeriodOptimal P1 P2 Gam1 Gam2 t1 t2 x1 x2 ↔ TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 x1 x2 ∧
      ∀ y1 y2 : FluidState, TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 y1 y2 →
        twoPeriodObj P1 P2 t1 t2 x1 x2 ≤ twoPeriodObj P1 P2 t1 t2 y1 y2 := by rfl
lemma twoPeriodOptimal_iff_unnorm {P1 P2 : HospitalParams} {Gam1 Gam2 t1 t2 : ℝ}
    (hT : 0 < t1 + t2) (x1 x2 : FluidState) :
    TwoPeriodOptimal P1 P2 Gam1 Gam2 t1 t2 x1 x2 ↔ TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 x1 x2 ∧
      ∀ y1 y2 : FluidState, TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 y1 y2 →
        twoPeriodUnnormObj P1 P2 t1 t2 x1 x2 ≤ twoPeriodUnnormObj P1 P2 t1 t2 y1 y2 := by
  simp only [twoPeriodOptimal_iff, twoPeriodObj_eq_of_pos hT, div_le_div_iff_of_pos_right hT]

/-- Specification and trajectory definitions for an `n`-period horizon. -/
@[ext] structure PeriodSpec where
  /-- Exogenous parameters for this period. -/
  params : HospitalParams
  /-- Total capacity `Gamma_k` available in this period. -/
  cap : ℝ
  /-- Duration `t_k` of this period. -/
  len : ℝ
private noncomputable def periodEffParamsAux {n : ℕ} (spec : Fin n → PeriodSpec)
    (x : Fin n → FluidState) : (k : ℕ) → k < n → HospitalParams
  | 0, hk => (spec ⟨0, hk⟩).params
  | k + 1, hk => carryoverParams (periodEffParamsAux spec x k (Nat.lt_of_succ_lt hk))
      (spec ⟨k + 1, hk⟩).params (spec ⟨k + 1, hk⟩).len (x ⟨k, Nat.lt_of_succ_lt hk⟩)

/-- Effective hospital parameters for period `k` after sequential buffer carryover. -/
noncomputable def periodEffParams {n : ℕ} (spec : Fin n → PeriodSpec) (x : Fin n → FluidState)
    (k : Fin n) : HospitalParams := periodEffParamsAux spec x k.val k.isLt
@[simp] lemma periodEffParams_zero {n : ℕ} (spec : Fin (n + 1) → PeriodSpec)
    (x : Fin (n + 1) → FluidState) : periodEffParams spec x 0 = (spec 0).params := by rfl
@[simp] lemma periodEffParams_succ {n : ℕ} (spec : Fin (n + 1) → PeriodSpec)
    (x : Fin (n + 1) → FluidState) (k : Fin n) :
    periodEffParams spec x k.succ = carryoverParams (periodEffParams spec x k.castSucc)
      (spec k.succ).params (spec k.succ).len (x k.castSucc) := by rfl

/-- Feasibility of an `n`-period trajectory `x` under sequential buffer carryover. -/
def MultiPeriodFeasible {n : ℕ} (spec : Fin n → PeriodSpec) (x : Fin n → FluidState) : Prop :=
  ∀ k : Fin n, IsFeasible (periodEffParams spec x k) (spec k).cap (x k)
lemma multiPeriodFeasible_iff {n : ℕ} (spec : Fin n → PeriodSpec) (x : Fin n → FluidState) :
    MultiPeriodFeasible spec x ↔
      ∀ k : Fin n, IsFeasible (periodEffParams spec x k) (spec k).cap (x k) := by rfl
lemma periodEffParams_wellPosed {n : ℕ} {spec : Fin n → PeriodSpec}
    (hspec : ∀ k : Fin n, (spec k).params.WellPosed ∧ 0 < (spec k).len)
    {x : Fin n → FluidState} (hx : MultiPeriodFeasible spec x) (k : Fin n) :
    (periodEffParams spec x k).WellPosed := by
  cases n with | zero => exact Fin.elim0 k | succ m =>
    induction k using Fin.inductionOn with
    | zero => rw [periodEffParams_zero]; exact (hspec 0).1
    | succ k ih =>
      rw [periodEffParams_succ]
      exact carryoverParams_wellPosed ih (hspec k.succ).1 (hx k.castSucc) (hspec k.succ).2

/-- Unnormalized `n`-period objective including the final-period terminal penalty. -/
noncomputable def multiPeriodUnnormObj : {n : ℕ} → (Fin n → PeriodSpec) → (Fin n → FluidState) → ℝ
  | 0, _, _ => 0
  | m + 1, spec, x => (∑ k : Fin (m + 1), objective (periodEffParams spec x k) (x k) *
      (spec k).len) + terminalPenalty (spec (Fin.last m)).params (x (Fin.last m))
lemma multiPeriodUnnormObj_zero (spec : Fin 0 → PeriodSpec) (x : Fin 0 → FluidState) :
    multiPeriodUnnormObj spec x = 0 := by rfl
lemma multiPeriodUnnormObj_succ {m : ℕ} (spec : Fin (m + 1) → PeriodSpec)
    (x : Fin (m + 1) → FluidState) : multiPeriodUnnormObj spec x =
    (∑ k : Fin (m + 1), objective (periodEffParams spec x k) (x k) * (spec k).len) +
      terminalPenalty (spec (Fin.last m)).params (x (Fin.last m)) := by rfl

/-- Time-averaged `n`-period objective. -/
noncomputable def multiPeriodObj {n : ℕ} (spec : Fin n → PeriodSpec) (x : Fin n → FluidState) :
    ℝ := let T := ∑ k : Fin n, (spec k).len; if T = 0 then 0 else multiPeriodUnnormObj spec x / T
lemma multiPeriodObj_def {n : ℕ} (spec : Fin n → PeriodSpec) (x : Fin n → FluidState) :
    multiPeriodObj spec x = if (∑ k : Fin n, (spec k).len) = 0 then 0
      else multiPeriodUnnormObj spec x / (∑ k : Fin n, (spec k).len) := by rfl

/-- Global optimality of an `n`-period trajectory `x` under `multiPeriodObj`. -/
def MultiPeriodOptimal {n : ℕ} (spec : Fin n → PeriodSpec) (x : Fin n → FluidState) : Prop :=
  MultiPeriodFeasible spec x ∧ ∀ y : Fin n → FluidState, MultiPeriodFeasible spec y →
    multiPeriodObj spec x ≤ multiPeriodObj spec y
lemma multiPeriodOptimal_iff {n : ℕ} (spec : Fin n → PeriodSpec) (x : Fin n → FluidState) :
    MultiPeriodOptimal spec x ↔ MultiPeriodFeasible spec x ∧ ∀ y : Fin n → FluidState,
      MultiPeriodFeasible spec y → multiPeriodObj spec x ≤ multiPeriodObj spec y := by rfl
lemma twoPeriodObj_eq_multiPeriodObj (P1 P2 : HospitalParams) (Gam1 Gam2 t1 t2 : ℝ)
    (x1 x2 : FluidState) : twoPeriodObj P1 P2 t1 t2 x1 x2 =
      multiPeriodObj ![PeriodSpec.mk P1 Gam1 t1, PeriodSpec.mk P2 Gam2 t2] ![x1, x2] := by
  rw [twoPeriodObj_def, multiPeriodObj_def, twoPeriodUnnormObj_eq]
  have hs : (∑ k : Fin 2, (![PeriodSpec.mk P1 Gam1 t1, PeriodSpec.mk P2 Gam2 t2] k).len) =
      t1 + t2 := by rw [Fin.sum_univ_two]; rfl
  have ho : multiPeriodUnnormObj ![PeriodSpec.mk P1 Gam1 t1, PeriodSpec.mk P2 Gam2 t2] ![x1, x2] =
      objective P1 x1 * t1 + objective P2 x2 * t2 + terminalPenalty P2 x2 := by
    rw [multiPeriodUnnormObj_succ, Fin.sum_univ_two, show (1 : Fin 2) = Fin.succ 0 by rfl,
      periodEffParams_zero, periodEffParams_succ, carryoverParams_def, objective_effectiveParams]
    rfl
  rw [hs, ho]

/-! ## Section 2: Buffer Linearity and Non-Linearity (`lem: 2periodlemma`) -/

/-- Decision and repository vector `(muE1, muE23, muC, muN, h1, h2C, h2N, h3)` on `Fin 8`. -/
def decisionVec (x : FluidState) : Fin 8 → ℝ :=
  ![x.muE1, x.muE23, x.muC, x.muN, x.h1, x.h2C, x.h2N, x.h3]
lemma decisionVec_def (x : FluidState) :
    decisionVec x = ![x.muE1, x.muE23, x.muC, x.muN, x.h1, x.h2C, x.h2N, x.h3] := by rfl
@[simp] lemma decisionVec_0 (x : FluidState) : decisionVec x 0 = x.muE1 := by rfl
@[simp] lemma decisionVec_1 (x : FluidState) : decisionVec x 1 = x.muE23 := by rfl
@[simp] lemma decisionVec_2 (x : FluidState) : decisionVec x 2 = x.muC := by rfl
@[simp] lemma decisionVec_3 (x : FluidState) : decisionVec x 3 = x.muN := by rfl
@[simp] lemma decisionVec_4 (x : FluidState) : decisionVec x 4 = x.h1 := by rfl
@[simp] lemma decisionVec_5 (x : FluidState) : decisionVec x 5 = x.h2C := by rfl
@[simp] lemma decisionVec_6 (x : FluidState) : decisionVec x 6 = x.h2N := by rfl
@[simp] lemma decisionVec_7 (x : FluidState) : decisionVec x 7 = x.h3 := by rfl

lemma buffers_eq_of_aE3_lt_one_or_qE23_eq_zero (P : HospitalParams) {x : FluidState}
    (h : x.aE3 < 1 ∨ x.qE23 = 0) :
    bufferS2C P x = x.h2C + x.qC ∧ bufferS2N P x = x.h2N + x.qN := by
  rcases h with ha | hq
  · exact ⟨bufferS2C_eq_of_aE3_ne_one ha.ne, bufferS2N_eq_of_aE3_ne_one ha.ne⟩
  · exact ⟨bufferS2C_eq_of_qE23_eq_zero hq, bufferS2N_eq_of_qE23_eq_zero hq⟩

/-- Linear map computing `(bufferS1, bufferS2C, bufferS2N, bufferS3)` on Comms `1-4, 9-16`. -/
noncomputable def combBufferMap (P : HospitalParams) (c : Combination) :
    (Fin 8 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v :=
    ![v 4 + (match c with | .c13 | .c14 | .c15 | .c16 => P.tauE1 * v 0 | _ => 0),
      v 5 + (match c with
        | .c2 | .c4 | .c6 | .c8 | .c10 | .c12 | .c14 | .c16 => P.tauC * v 2 | _ => 0),
      v 6 + (match c with
        | .c3 | .c4 | .c7 | .c8 | .c11 | .c12 | .c15 | .c16 => P.tauN * v 3 | _ => 0),
      v 7 + (match c with | .c9 | .c10 | .c11 | .c12 => P.tauE3 * v 1 | _ => 0)]
  map_add' u v := by ext i; fin_cases i <;> cases c <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> cases c <;> simp <;> ring
@[simp] lemma combBufferMap_apply (P : HospitalParams) (c : Combination) (v : Fin 8 → ℝ) :
    combBufferMap P c v =
      ![v 4 + (match c with | .c13 | .c14 | .c15 | .c16 => P.tauE1 * v 0 | _ => 0),
        v 5 + (match c with
          | .c2 | .c4 | .c6 | .c8 | .c10 | .c12 | .c14 | .c16 => P.tauC * v 2 | _ => 0),
        v 6 + (match c with
          | .c3 | .c4 | .c7 | .c8 | .c11 | .c12 | .c15 | .c16 => P.tauN * v 3 | _ => 0),
        v 7 + (match c with | .c9 | .c10 | .c11 | .c12 => P.tauE3 * v 1 | _ => 0)] := by rfl

/-- On Combinations `1-4` and `9-16`, all four carryover buffers are linear in `decisionVec x`. -/
theorem buffers_eq_linear_of_comb_one_to_four_or_nine_to_sixteen
    {P : HospitalParams} {Gam : ℝ} {c : Combination} (hc : c.toNat ≤ 4 ∨ 9 ≤ c.toNat)
    {x : FluidState} (hx : Combination.IsFeasibleIn P Gam c x) :
    ![bufferS1 x, bufferS2C P x, bufferS2N P x, bufferS3 x] =
      combBufferMap P c (decisionVec x) := by
  rw [Combination.isFeasibleIn_def] at hx; rcases hx with ⟨hf, hcomb⟩
  rw [Combination.inComb_def] at hcomb; rw [combBufferMap_apply]
  cases c <;> simp only [Combination.toNat_c1, Combination.toNat_c2, Combination.toNat_c3,
    Combination.toNat_c4, Combination.toNat_c5, Combination.toNat_c6, Combination.toNat_c7,
    Combination.toNat_c8, Combination.toNat_c9, Combination.toNat_c10, Combination.toNat_c11,
    Combination.toNat_c12, Combination.toNat_c13, Combination.toNat_c14, Combination.toNat_c15,
    Combination.toNat_c16] at hc
  all_goals try exact False.elim (by omega)
  all_goals
    dsimp only at hcomb; rcases hcomb with ⟨⟨ha1, ha2, ha3⟩, ⟨haC, haN⟩⟩
    have h2 := buffers_eq_of_aE3_lt_one_or_qE23_eq_zero P (by
      first | exact Or.inl (by linarith) | exact Or.inr (hf.qE23_full (by linarith)))
    ext i; fin_cases i <;> dsimp
    · rw [bufferS1_def]; first
      | (rw [hf.qE1_full (by linarith)]; simp only [add_zero]; rfl)
      | (rw [hf.qE1_cong (by linarith), mul_comm]; rfl)
    · rw [h2.1]; first
      | (rw [hf.qC_full (by linarith)]; simp only [add_zero]; rfl)
      | (rw [hf.qC_cong (by linarith), mul_comm]; rfl)
    · rw [h2.2]; first
      | (rw [hf.qN_full (by linarith)]; simp only [add_zero]; rfl)
      | (rw [hf.qN_cong (by linarith), mul_comm]; rfl)
    · first
      | (rw [bufferS3_eq_of_one_le_aE3 (by linarith)]; simp only [add_zero]; rfl)
      | (rw [bufferS3_eq_of_aE3_lt_one (by linarith),
          hf.qE23_s3_cong (by linarith) (by linarith), mul_comm]; rfl)
      | (rw [bufferS3_eq_of_aE3_lt_one (by linarith),
          hf.qE23_hped_cong (by linarith)]; simp only [add_zero]; rfl)

/-- Constant LPED severity-2 COVID ratio when `beta_2 = 0` and `(aC, aN)` are fixed. -/
noncomputable def lpedRatioConst (p pc aC aN : ℝ) : ℝ :=
  ((1 - p * aC) * pc) / ((1 - p * aC) * pc + (1 - p * aN) * (1 - pc))
lemma lpedRatioConst_def (p pc aC aN : ℝ) : lpedRatioConst p pc aC aN =
    ((1 - p * aC) * pc) / ((1 - p * aC) * pc + (1 - p * aN) * (1 - pc)) := by rfl
lemma lpedRatio_const_of_b2_eq_zero {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : IsFeasible P Gam x) (hb2 : P.b2 = 0) (ha2 : 0 < x.aE2)
    (hp : P.p < 1 ∨ x.aC < 1 ∨ x.aN < 1) :
    s2CovidLPFlow P x / s2LPFlow P x = lpedRatioConst P.p P.pc x.aC x.aN ∧
      s2NonCovidLPFlow P x / s2LPFlow P x = 1 - lpedRatioConst P.p P.pc x.aC x.aN := by
  have hpos := s2LPFlow_pos hP hx ha2 hp
  have hC : s2CovidLPFlow P x = (1 - P.p * x.aC) * P.pc * (P.lam2 * x.aE2) := by
    rw [s2CovidLPFlow_eq, hb2]; ring
  have hN : s2NonCovidLPFlow P x = (1 - P.p * x.aN) * (1 - P.pc) * (P.lam2 * x.aE2) := by
    rw [s2NonCovidLPFlow_eq, hb2]; ring
  have hden : (1 - P.p * x.aC) * P.pc + (1 - P.p * x.aN) * (1 - P.pc) ≠ 0 := fun hz ↦
    hpos.ne' (by rw [s2LPFlow_def, hC, hN]; linear_combination (P.lam2 * x.aE2) * hz)
  have hrC : s2CovidLPFlow P x / s2LPFlow P x = lpedRatioConst P.p P.pc x.aC x.aN := by
    rw [lpedRatioConst_def, s2LPFlow_def, hC, hN]
    field_simp [hden, hP.lam2_pos.ne', ha2.ne']
  exact ⟨hrC, by rw [← hrC, eq_sub_iff_add_eq, ← add_div, add_comm, ← s2LPFlow_def,
    div_self hpos.ne']⟩

/-- On Combinations `6-8` with `(aC, aN) ∈ {0, 1}^2`, `aE2 > 0`, and `beta_2 = 0`, all four
buffers are exact linear maps of `decisionVec x`. -/
theorem buffers_eq_linear_six_to_eight_of_b2_eq_zero {P : HospitalParams} (hP : P.WellPosed)
    (hb2 : P.b2 = 0) (aC0 aN0 : ℝ) (haC : aC0 = 0 ∨ aC0 = 1) (haN : aN0 = 0 ∨ aN0 = 1)
    (hp : P.p < 1 ∨ aC0 = 0 ∨ aN0 = 0) :
    ∃ L : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ),
      ∀ (Gam : ℝ) (x : FluidState), IsFeasible P Gam x →
        x.aE1 = 1 → x.aE3 = 1 → 0 < x.aE2 → x.aE2 < 1 → x.aC = aC0 → x.aN = aN0 →
        ![bufferS1 x, bufferS2C P x, bufferS2N P x, bufferS3 x] = L (decisionVec x) := by
  let rC := lpedRatioConst P.p P.pc aC0 aN0
  let cC := if aC0 = 1 then 0 else P.tauC; let cN := if aN0 = 1 then 0 else P.tauN
  let L : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v ↦ ![v 4, v 5 + rC * P.tauE2 * v 1 + cC * v 2,
        v 6 + (1 - rC) * P.tauE2 * v 1 + cN * v 3, v 7]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨L, fun Gam x hx ha1 ha3 ha2p ha2l hxC hxN ↦ ?_⟩
  have hp' : P.p < 1 ∨ x.aC < 1 ∨ x.aN < 1 := by
    rcases hp with h | h | h <;> first | exact Or.inl h |
      exact Or.inr (Or.inl (by linarith)) | exact Or.inr (Or.inr (by linarith))
  have hflowpos := s2LPFlow_pos hP hx ha2p hp'
  have hrat := lpedRatio_const_of_b2_eq_zero hP hx hb2 ha2p hp'
  rw [hxC, hxN] at hrat
  have hqC : x.qC = cC * x.muC := by
    rcases haC with h0 | h1
    · simp [cC, h0, hx.qC_cong (by linarith), mul_comm]
    · simp [cC, h1, hx.qC_full (by linarith)]
  have hqN : x.qN = cN * x.muN := by
    rcases haN with h0 | h1
    · simp [cN, h0, hx.qN_cong (by linarith), mul_comm]
    · simp [cN, h1, hx.qN_full (by linarith)]
  ext i; fin_cases i
  · simp [L, bufferS1_def, hx.qE1_full ha1]
  · simp [L, bufferS2C_def, ha3, hflowpos.ne', hrat.1, hx.qE23_s2_cong ha3 ha2l, hqC, rC]; ring
  · simp [L, bufferS2N_def, ha3, hflowpos.ne', hrat.2, hx.qE23_s2_cong ha3 ha2l, hqN, rC]; ring
  · simp [L, bufferS3_def, ha3]

/-- Well-posed parameter instance and parametric state in Combination `6` (`beta_2 > 0`). -/
noncomputable def c6CounterParams : HospitalParams where
  lam1 := 1; lam2 := 2; lam3 := 1; s1 := 1 / 2; s2 := 1 / 4; s3 := 1 / 8
  p := 1 / 2; pc := 1 / 2; r := 1 / 4; B := 1; phi := 1
  d10 := 0; d12 := 0; d21 := 1 / 4; d23 := 0; d32 := 0; d34 := 0
  b1 := 0; b2 := 1; b3 := 0; sig1 := 1; sig2 := 1; sig3 := 1
lemma c6CounterParams_wellPosed : c6CounterParams.WellPosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [c6CounterParams]
/-- Parametric Combination-`6` candidate-optimal fluid state for `c6CounterParams`. -/
noncomputable def c6CounterState (h : ℝ) : FluidState where
  aE1 := 1; aE2 := (4 - 5 * h) / (4 * (1 + h)); aE3 := 1; aC := 0; aN := 1
  muE1 := 1; muE23 := (4 - 5 * h) / 4 + (1 / 2) * ((4 - 5 * h) / (4 * (1 + h))) + 1
  muC := 0; muN := 1 - (1 / 2) * ((4 - 5 * h) / (4 * (1 + h)))
  qE1 := 0; qE23 := 2 * ((4 - 5 * h) / 4 + (1 / 2) * ((4 - 5 * h) / (4 * (1 + h))) + 1)
  qC := 0; qN := 0; h1 := (1 / 4) * h; h2C := h; h2N := 0; h3 := 0

lemma c6CounterState_candidateOpt {h : ℝ} (hh0 : 0 < h) (hh1 : h < 4 / 5) :
    Combination.IsCandidateOpt c6CounterParams (4 - (5 / 4) * h) Combination.c6
      (c6CounterState h) := by
  have h1p : 0 < 1 + h := by linarith
  have ha2p : 0 < (4 - 5 * h) / (4 * (1 + h)) := div_pos (by linarith) (by linarith)
  have ha2l : (4 - 5 * h) / (4 * (1 + h)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hmu23 : 0 ≤ (4 - 5 * h) / 4 + (1 / 2) * ((4 - 5 * h) / (4 * (1 + h))) + 1 := by linarith
  have hmuN : 0 ≤ 1 - (1 / 2) * ((4 - 5 * h) / (4 * (1 + h))) := by linarith
  have htau2 : c6CounterParams.tauE2 = 2 := by
    rw [HospitalParams.tauE2_def]; norm_num [c6CounterParams]
  have htauC : c6CounterParams.tauC = 4 := by
    rw [HospitalParams.tauC_def]; norm_num [c6CounterParams]
  have hfeas : Combination.IsFeasibleIn c6CounterParams (4 - (5 / 4) * h)
      Combination.c6 (c6CounterState h) := by
    rw [Combination.isFeasibleIn_def, Combination.inComb_def]
    refine ⟨⟨by norm_num [c6CounterState], ⟨ha2p.le, ha2l.le⟩, by norm_num [c6CounterState],
      by norm_num [c6CounterState], by norm_num [c6CounterState],
      ⟨ha2l.le, by norm_num [c6CounterState]⟩, fun hlt ↦ by norm_num [c6CounterState] at hlt,
      fun hlt ↦ by norm_num [c6CounterState] at hlt, fun hlt ↦ by norm_num [c6CounterState] at hlt,
      ⟨zero_le_one, hmu23, le_rfl, hmuN⟩,
      ⟨le_rfl, by dsimp [c6CounterState]; linarith, le_rfl, le_rfl⟩,
      ⟨by dsimp [c6CounterState]; linarith, hh0.le, le_rfl, le_rfl⟩,
      by rw [flowHPEq_def]; dsimp [c6CounterParams, c6CounterState]; ring,
      by rw [flowLPEq_def]; dsimp [c6CounterParams, c6CounterState]; field_simp [h1p.ne']; ring,
      by rw [flowCEq_def]; dsimp [c6CounterParams, c6CounterState]; ring,
      by rw [flowNEq_def]; dsimp [c6CounterParams, c6CounterState]; ring,
      by rw [flowH1Eq_def]; dsimp [c6CounterParams, c6CounterState]; ring,
      by rw [flowH2CEq_def]; dsimp [c6CounterParams, c6CounterState]; field_simp [h1p.ne']; ring,
      by rw [flowH2NEq_def]; dsimp [c6CounterParams, c6CounterState]; ring,
      by rw [flowH3Eq_def]; dsimp [c6CounterParams, c6CounterState]; ring,
      fun _ ↦ rfl, fun hlt ↦ by norm_num [c6CounterState] at hlt,
      fun h1 ↦ absurd h1 ha2l.ne, fun hlt ↦ by norm_num [c6CounterState] at hlt,
      fun _ _ ↦ by dsimp [c6CounterState]; rw [htau2]; ring,
      fun _ hlt ↦ by norm_num [c6CounterState] at hlt, fun h1 ↦ by norm_num [c6CounterState] at h1,
      fun _ ↦ by dsimp [c6CounterState]; rw [htauC]; ring, fun _ ↦ rfl,
      fun hlt ↦ by norm_num [c6CounterState] at hlt,
      le_of_eq (by rw [FluidState.totalCap_def]; dsimp [c6CounterState]; ring)⟩,
      ⟨⟨rfl, ⟨ha2p.le, ha2l⟩, rfl⟩, ⟨⟨le_rfl, zero_lt_one⟩, rfl⟩⟩⟩
  refine ⟨hfeas, fun y hy ↦ ?_⟩
  rw [Combination.isFeasibleIn_def, Combination.inComb_def] at hy
  rcases hy with ⟨hyf, ⟨⟨haE1, -, haE3⟩, ⟨-, haN⟩⟩⟩
  have hyh3 : y.h3 = 0 := by
    have h3 := hyf.flowH3; rw [flowH3Eq_def] at h3; dsimp [c6CounterParams] at h3; rw [haE3] at h3
    linarith
  have hyh2N : y.h2N = 0 := by
    have h2N := hyf.flowH2N; rw [flowH2NEq_def] at h2N; dsimp [c6CounterParams] at h2N
    rw [haN] at h2N; linarith
  have hyh1 : y.h1 = (1 / 4) * y.h2C := by
    have h1 := hyf.flowH1; rw [flowH1Eq_def] at h1; dsimp [c6CounterParams] at h1
    rw [haE1, hyh2N] at h1; linarith
  have hcons := weighted_repo_conservation hyf
  rw [HospitalParams.lam_def] at hcons; dsimp [c6CounterParams] at hcons
  rw [hyh1, hyh2N, hyh3, hyf.qN_full haN] at hcons
  rw [objective_def, objective_def]; dsimp [c6CounterParams, c6CounterState]
  have hyh2C_ge : h ≤ y.h2C := by linarith [hyf.cap_le, hyf.q_nonneg.2.2.1]
  rw [hyh1, hyh2N, hyh3]; linarith

/-- Nonlinearity counterexample for `lem: 2periodlemma`: in Combination `6` with
`beta_2 > 0`, `s_2` ratio varies with `H_2^C` and `bufferS2C` is nonlinear in `Gamma`. -/
theorem c6_bufferS2C_nonlinear_in_gam :
    c6CounterParams.WellPosed ∧ 0 < c6CounterParams.b2 ∧
      (∀ h ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ),
        Combination.IsCandidateOpt c6CounterParams (4 - (5 / 4) * h) Combination.c6
          (c6CounterState h)) ∧
      s2CovidLPFlow c6CounterParams (c6CounterState (1 / 4)) /
        s2LPFlow c6CounterParams (c6CounterState (1 / 4)) ≠
        s2CovidLPFlow c6CounterParams (c6CounterState (1 / 2)) /
          s2LPFlow c6CounterParams (c6CounterState (1 / 2)) ∧
      bufferS2C c6CounterParams (c6CounterState (1 / 4)) +
        bufferS2C c6CounterParams (c6CounterState (3 / 4)) ≠
        2 * bufferS2C c6CounterParams (c6CounterState (1 / 2)) := by
  refine ⟨c6CounterParams_wellPosed, by norm_num [c6CounterParams], fun h hh ↦ ?_, ?_, ?_⟩
  · rcases hh with rfl | rfl | rfl <;> exact c6CounterState_candidateOpt (by norm_num) (by norm_num)
  · norm_num [s2CovidLPFlow_def, s2LPFlow_def, s2NonCovidLPFlow_def,
      c6CounterParams, c6CounterState]
  · rw [bufferS2C_def, bufferS2C_def, bufferS2C_def]
    norm_num [s2LPFlow_def, s2CovidLPFlow_def, s2NonCovidLPFlow_def,
      c6CounterParams, c6CounterState]

end

end Papers.arxiv_2207_05016
