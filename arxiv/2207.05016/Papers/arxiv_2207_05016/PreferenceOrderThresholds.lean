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

public import Papers.arxiv_2207_05016.PreferenceOrderDominance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preference Orders, Clinic-Swap Symmetry, and Group I Saturation Thresholds (`arXiv:2207.05016`)

Establishes the preference-order definitions, Covid/Non-Covid clinic-swap symmetry, Group I
capacity-direction derivatives, exact `aE1 = 1` saturation thresholds `gamMaxGroupI`, strict
threshold ordering `0 < gamMax16 < gamMax14 < gamMax15 < gamMax13 < P.lam`, convexity of
`basisDomain`, and Group I / Group II coincidences at each threshold.

## Source correspondence

Corresponds to `arxivsubmission.tex` (`arXiv:2207.05016v1`),
Section 4.3 (`sec: preferenceorder`, `thm: preference order`, `tab: preforder`, Footnote 3).
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix Set

/-! ### 1. Preference Orders and Covid/Non-Covid Clinic-Swap Symmetry -/

/-- Covid-majority preference rank (`P(covid) > 1/2`, left panel of Table `tab: preforder`):
`16 < 12 < 8 < 14 < 10 < 6 < 15 < 11 < 7 < 13 < 9 < 1`. Combinations `2–5` are only feasible at
full capacity `Gam ≥ P.lam`, where Combination `1` also attains objective `0` (rank `11`). -/
def prefRankCovid : Combination → ℕ
  | .c16 => 0
  | .c12 => 1
  | .c8 => 2
  | .c14 => 3
  | .c10 => 4
  | .c6 => 5
  | .c15 => 6
  | .c11 => 7
  | .c7 => 8
  | .c13 => 9
  | .c9 => 10
  | .c1 | .c2 | .c3 | .c4 | .c5 => 11

lemma prefRankCovid_def (c : Combination) :
    prefRankCovid c = match c with
      | .c16 => 0 | .c12 => 1 | .c8 => 2 | .c14 => 3 | .c10 => 4 | .c6 => 5
      | .c15 => 6 | .c11 => 7 | .c7 => 8 | .c13 => 9 | .c9 => 10
      | .c1 | .c2 | .c3 | .c4 | .c5 => 11 := by rfl

/-- Non-Covid-majority preference rank (`P(covid) < 1/2`, right panel of Table `tab: preforder`):
`16 < 12 < 8 < 15 < 11 < 7 < 14 < 10 < 6 < 13 < 9 < 1`. -/
def prefRankNonCovid : Combination → ℕ
  | .c16 => 0
  | .c12 => 1
  | .c8 => 2
  | .c15 => 3
  | .c11 => 4
  | .c7 => 5
  | .c14 => 6
  | .c10 => 7
  | .c6 => 8
  | .c13 => 9
  | .c9 => 10
  | .c1 | .c2 | .c3 | .c4 | .c5 => 11

lemma prefRankNonCovid_def (c : Combination) :
    prefRankNonCovid c = match c with
      | .c16 => 0 | .c12 => 1 | .c8 => 2 | .c15 => 3 | .c11 => 4 | .c7 => 5
      | .c14 => 6 | .c10 => 7 | .c6 => 8 | .c13 => 9 | .c9 => 10
      | .c1 | .c2 | .c3 | .c4 | .c5 => 11 := by rfl

/-- Predicate: combination `c` admits an optimal fluid state at capacity `Gam`. -/
def IsOptimalComb (P : HospitalParams) (Gam : ℝ) (c : Combination) : Prop :=
  ∃ x : FluidState, Combination.IsFeasibleIn P Gam c x ∧ IsOptimal P Gam x

lemma isOptimalComb_iff (P : HospitalParams) (Gam : ℝ) (c : Combination) :
    IsOptimalComb P Gam c ↔
      ∃ x : FluidState, Combination.IsFeasibleIn P Gam c x ∧ IsOptimal P Gam x := Iff.rfl

/-- Footnote 3 tie-breaking predicate: `c` is the highest-ranked optimal combination in the
preference order `rank` at capacity `Gam`. -/
def IsPrefOptimalComb (rank : Combination → ℕ) (P : HospitalParams) (Gam : ℝ)
    (c : Combination) : Prop :=
  IsOptimalComb P Gam c ∧ ∀ c' : Combination, IsOptimalComb P Gam c' → rank c' ≤ rank c

lemma isPrefOptimalComb_iff (rank : Combination → ℕ) (P : HospitalParams) (Gam : ℝ)
    (c : Combination) :
    IsPrefOptimalComb rank P Gam c ↔
      IsOptimalComb P Gam c ∧ ∀ c' : Combination, IsOptimalComb P Gam c' → rank c' ≤ rank c :=
  Iff.rfl

/-- Swap Covid and Non-Covid proportions in `HospitalParams` (`pc ↦ 1 - pc`). -/
def HospitalParams.swapClinics (P : HospitalParams) : HospitalParams :=
  { P with pc := 1 - P.pc }

/-- Swap Covid Clinic and Non-Covid Clinic state components in `FluidState`. -/
def FluidState.swapClinics (x : FluidState) : FluidState :=
  { x with aC := x.aN, aN := x.aC, muC := x.muN, muN := x.muC,
           qC := x.qN, qN := x.qC, h2C := x.h2N, h2N := x.h2C }

/-- Swap Covid Clinic and Non-Covid Clinic roles in `Combination`. -/
def Combination.swapClinics : Combination → Combination
  | .c2 => .c3 | .c3 => .c2
  | .c6 => .c7 | .c7 => .c6
  | .c10 => .c11 | .c11 => .c10
  | .c14 => .c15 | .c15 => .c14
  | c => c

lemma HospitalParams.swapClinics_swapClinics (P : HospitalParams) :
    P.swapClinics.swapClinics = P := by
  cases P; simp [HospitalParams.swapClinics]

lemma HospitalParams.swapClinics_pc (P : HospitalParams) :
    P.swapClinics.pc = 1 - P.pc := by rfl

lemma FluidState.swapClinics_swapClinics (x : FluidState) :
    x.swapClinics.swapClinics = x := by
  cases x; simp [FluidState.swapClinics]

lemma Combination.swapClinics_swapClinics (c : Combination) :
    c.swapClinics.swapClinics = c := by
  cases c <;> rfl

lemma prefRankCovid_swapClinics (c : Combination) :
    prefRankCovid c.swapClinics = prefRankNonCovid c := by
  cases c <;> rfl

lemma prefRankNonCovid_swapClinics (c : Combination) :
    prefRankNonCovid c.swapClinics = prefRankCovid c := by
  cases c <;> rfl

lemma HospitalParams.WellPosed.swapClinics {P : HospitalParams} (hP : P.WellPosed) :
    P.swapClinics.WellPosed :=
  { lam1_pos := hP.lam1_pos, lam2_pos := hP.lam2_pos, lam3_pos := hP.lam3_pos,
    s3_pos := hP.s3_pos, s3_lt_s2 := hP.s3_lt_s2, s2_lt_s1 := hP.s2_lt_s1,
    s1_lt_one := hP.s1_lt_one, p_nonneg := hP.p_nonneg, p_le_one := hP.p_le_one,
    pc_pos := sub_pos.mpr hP.pc_lt_one,
    pc_lt_one := by dsimp [HospitalParams.swapClinics]; linarith [hP.pc_pos],
    r_pos := hP.r_pos, B_pos := hP.B_pos, phi_pos := hP.phi_pos, phi_le_one := hP.phi_le_one,
    d10_nonneg := hP.d10_nonneg, d12_nonneg := hP.d12_nonneg, d21_nonneg := hP.d21_nonneg,
    d23_nonneg := hP.d23_nonneg, d32_nonneg := hP.d32_nonneg, d34_nonneg := hP.d34_nonneg,
    row1_le_one := hP.row1_le_one, row2_le_one := hP.row2_le_one,
    row3_le_one := hP.row3_le_one, b1_nonneg := hP.b1_nonneg, b2_nonneg := hP.b2_nonneg,
    b3_nonneg := hP.b3_nonneg, sig1_pos := hP.sig1_pos, sig2_pos := hP.sig2_pos,
    sig3_pos := hP.sig3_pos }

lemma objective_swapClinics (P : HospitalParams) (x : FluidState) :
    objective P.swapClinics x.swapClinics = objective P x := by
  simp only [objective_def, HospitalParams.swapClinics, FluidState.swapClinics]; ring

lemma isFeasible_swapClinics {P : HospitalParams} {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) : IsFeasible P.swapClinics Gam x.swapClinics := by
  have h1pc : 1 - (1 - P.pc) = P.pc := by ring
  refine
    { aE1_mem := hx.aE1_mem, aE2_mem := hx.aE2_mem, aE3_mem := hx.aE3_mem,
      aC_mem := hx.aN_mem, aN_mem := hx.aC_mem, aE_order := hx.aE_order,
      hped_prio_aE := hx.hped_prio_aE, hped_prio_mu := hx.hped_prio_mu,
      lped_prio_aE := hx.lped_prio_aE,
      mu_nonneg := ⟨hx.mu_nonneg.1, hx.mu_nonneg.2.1, hx.mu_nonneg.2.2.2, hx.mu_nonneg.2.2.1⟩,
      q_nonneg := ⟨hx.q_nonneg.1, hx.q_nonneg.2.1, hx.q_nonneg.2.2.2, hx.q_nonneg.2.2.1⟩,
      h_nonneg := ⟨hx.h_nonneg.1, hx.h_nonneg.2.2.1, hx.h_nonneg.2.1, hx.h_nonneg.2.2.2⟩,
      flowHP := by
        have h := hx.flowHP; rw [flowHPEq_def] at h ⊢
        simp only [HospitalParams.swapClinics, FluidState.swapClinics]; linarith,
      flowLP := by
        have h := hx.flowLP; rw [flowLPEq_def] at h ⊢
        simp only [HospitalParams.swapClinics, FluidState.swapClinics, h1pc]; linarith,
      flowC := by
        have h := hx.flowN; rw [flowNEq_def] at h; rw [flowCEq_def]
        simp only [HospitalParams.swapClinics, FluidState.swapClinics]; linarith,
      flowN := by
        have h := hx.flowC; rw [flowCEq_def] at h; rw [flowNEq_def]
        simp only [HospitalParams.swapClinics, FluidState.swapClinics, h1pc]; linarith,
      flowH1 := by
        have h := hx.flowH1; rw [flowH1Eq_def] at h ⊢
        simp only [HospitalParams.swapClinics, FluidState.swapClinics]; linarith,
      flowH2C := by
        have h := hx.flowH2N; rw [flowH2NEq_def] at h; rw [flowH2CEq_def]
        simp only [HospitalParams.swapClinics, FluidState.swapClinics]; linarith,
      flowH2N := by
        have h := hx.flowH2C; rw [flowH2CEq_def] at h; rw [flowH2NEq_def]
        simp only [HospitalParams.swapClinics, FluidState.swapClinics, h1pc]; linarith,
      flowH3 := by
        have h := hx.flowH3; rw [flowH3Eq_def] at h ⊢
        simp only [HospitalParams.swapClinics, FluidState.swapClinics]; linarith,
      qE1_full := hx.qE1_full, qE1_cong := hx.qE1_cong,
      qE23_full := hx.qE23_full, qE23_hped_cong := hx.qE23_hped_cong,
      qE23_s2_cong := hx.qE23_s2_cong, qE23_s3_cong := hx.qE23_s3_cong,
      qC_full := hx.qN_full,
      qC_cong := fun h ↦ by
        simpa [HospitalParams.tauC_def, HospitalParams.tauN_def, HospitalParams.swapClinics,
          FluidState.swapClinics] using hx.qN_cong h,
      qN_full := hx.qC_full,
      qN_cong := fun h ↦ by
        simpa [HospitalParams.tauC_def, HospitalParams.tauN_def, HospitalParams.swapClinics,
          FluidState.swapClinics] using hx.qC_cong h,
      cap_le := by
        have h := hx.cap_le; rw [FluidState.totalCap_def] at h ⊢
        simp only [FluidState.swapClinics]; linarith }

lemma inComb_swapClinics {c : Combination} {x : FluidState} (h : c.InComb x) :
    c.swapClinics.InComb x.swapClinics := by
  rw [Combination.inComb_def] at h ⊢
  cases c <;> simp only [Combination.swapClinics, FluidState.swapClinics] at h ⊢ <;> tauto

lemma isOptimalComb_swapClinics_iff {P : HospitalParams} {Gam : ℝ} {c : Combination} :
    IsOptimalComb P.swapClinics Gam c.swapClinics ↔ IsOptimalComb P Gam c := by
  have fwd : ∀ (Q : HospitalParams) (k : Combination),
      IsOptimalComb Q Gam k → IsOptimalComb Q.swapClinics Gam k.swapClinics := by
    rintro Q k ⟨x, ⟨hxF, hxC⟩, _, hxMin⟩
    refine ⟨x.swapClinics, ⟨isFeasible_swapClinics hxF, inComb_swapClinics hxC⟩,
      isFeasible_swapClinics hxF, fun y hy ↦ ?_⟩
    have hy' : IsFeasible Q Gam y.swapClinics := by
      simpa [HospitalParams.swapClinics_swapClinics] using isFeasible_swapClinics hy
    rw [objective_swapClinics, ← objective_swapClinics Q.swapClinics y,
      HospitalParams.swapClinics_swapClinics]
    exact hxMin y.swapClinics hy'
  refine ⟨fun h ↦ ?_, fwd P c⟩
  simpa [HospitalParams.swapClinics_swapClinics, Combination.swapClinics_swapClinics] using
    fwd P.swapClinics c.swapClinics h

/-! ### 2. Capacity-Direction Derivatives and Group I Thresholds -/

/-- Capacity-direction derivative vector `d_Gam(b) = basisVecLinear P b ![0,0,0,0,1]`. -/
noncomputable def basisDir (P : HospitalParams) (b : LinBasis) : Fin 8 → ℝ :=
  basisVecLinear P b ![0, 0, 0, 0, 1]

lemma basisDir_def (P : HospitalParams) (b : LinBasis) :
    basisDir P b = basisVecLinear P b ![0, 0, 0, 0, 1] := by rfl

lemma basisVec_sub_eq_smul_dir (P : HospitalParams) (b : LinBasis) (Gam1 Gam2 : ℝ) :
    basisVec P Gam2 b - basisVec P Gam1 b = (Gam2 - Gam1) • basisDir P b := by
  rw [← basisVecLinear_apply, ← basisVecLinear_apply, ← map_sub, basisDir, ← map_smul]
  congr 1; ext i; fin_cases i <;>
    simp [modelInputs_def, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma basisVec_apply_sub (P : HospitalParams) (b : LinBasis) (Gam1 Gam2 : ℝ) (i : Fin 8) :
    basisVec P Gam2 b i - basisVec P Gam1 b i = (Gam2 - Gam1) * basisDir P b i := by
  simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun (basisVec_sub_eq_smul_dir P b Gam1 Gam2) i

lemma objDual_basisVec_sub (P : HospitalParams) (b : LinBasis) (Gam1 Gam2 : ℝ) :
    objDual P (basisVec P Gam2 b) - objDual P (basisVec P Gam1 b) =
      (Gam2 - Gam1) * objDual P (basisDir P b) := by
  have h := basisVec_apply_sub P b Gam1 Gam2
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp only [objDual_apply]; linear_combination
    (P.d10 + P.s1 * P.sig1) * h4 + P.s2 * P.sig2 * (h5 + h6) + P.s3 * P.sig3 * h7

lemma basisDir_eqs {P : HospitalParams} (hP : P.WellPosed) (b : LinBasis) :
    let d := basisDir P b
    (d 0 + (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * d 2 +
      (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * d 3 +
      (repoMatrixFree P *ᵥ ![d 4, d 5, d 6, d 7]) 0 = 0) ∧
    (d 2 + (repoMatrixFree P *ᵥ ![d 4, d 5, d 6, d 7]) 1 = 0) ∧
    (d 3 + (repoMatrixFree P *ᵥ ![d 4, d 5, d 6, d 7]) 2 = 0) ∧
    (d 1 + (repoMatrixFree P *ᵥ ![d 4, d 5, d 6, d 7]) 3 = 0) ∧
    (d 0 + d 1 + d 2 + d 3 = 1) ∧
    ((if b.comb.isHpedFull then d 0 + (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * d 2 +
        (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * d 3 - P.b1 * d 4 else d 1) = 0) ∧
    (∀ k : Fin 4, b.row6Coord = some k → d (k.castAdd 4) = 0) ∧
    (b.comb.isCFull = true → d 2 - P.b2 * d 5 = 0) ∧
    (∀ k : Fin 4, b.row7Coord = some k → d (k.castAdd 4) = 0) ∧
    (b.comb.isNFull = true → d 3 - P.b2 * d 6 = 0) := by
  intro d
  have h := basisSysMap_basisVecLinear hP b ![0, 0, 0, 0, 1]
  have hrow (i : Fin 8) := congrFun h i
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
  have h4 := hrow 4; have h5 := hrow 5; have h6 := hrow 6; have h7 := hrow 7
  simp only [basisSysMap_apply, basisRhsMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4,
    combEqLin_5] at h0 h1 h2 h3 h4 h5 h6 h7
  have hif0 : (if b.comb.isHpedFull = true then (0 : ℝ) else 0) = 0 := by split_ifs <;> rfl
  rw [hif0] at h5
  refine ⟨h0, h1, h2, h3, h4, h5, fun k hk ↦ ?_, fun hC ↦ ?_, fun k hk ↦ ?_, fun hN ↦ ?_⟩
  · have hCf : b.comb.isCFull = false := by
      cases b <;> simp [LinBasis.row6Coord_def, LinBasis.comb_def, Combination.isCFull_def] at hk ⊢
    dsimp only [d, basisDir]; simpa [hk, hCf] using h6
  · have hr6 : b.row6Coord = none := by
      cases b <;> simp [LinBasis.row6Coord_def, LinBasis.comb_def, Combination.isCFull_def] at hC ⊢
    dsimp only [d, basisDir]; simpa [hr6, combEqLin_6, hC] using h6
  · have hNf : b.comb.isNFull = false := by
      cases b <;> simp [LinBasis.row7Coord_def, LinBasis.comb_def, Combination.isNFull_def] at hk ⊢
    dsimp only [d, basisDir]; simpa [hk, hNf] using h7
  · have hr7 : b.row7Coord = none := by
      cases b <;> simp [LinBasis.row7Coord_def, LinBasis.comb_def, Combination.isNFull_def] at hN ⊢
    dsimp only [d, basisDir]; simpa [hr7, combEqLin_7, hN] using h7

/-- For every Group I basis `b ∈ {b16a, b14a, b15a, b13}`, increasing `Gam` strictly decreases `h1`,
non-increases `(h2C, h2N, h3)`, increases `muE1` at rate `≥ 1`, and decreases the objective at
rate `≤ -kappa_0`. -/
lemma groupI_dir_props {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis}
    (hb : b = .b16a ∨ b = .b14a ∨ b = .b15a ∨ b = .b13) :
    let d := basisDir P b
    d 1 = 0 ∧ d 4 < 0 ∧ d 5 ≤ 0 ∧ d 6 ≤ 0 ∧ d 7 ≤ 0 ∧ 1 ≤ d 0 ∧
      objDual P d ≤ -kappaVec P 0 ∧ P.b1 * d 4 - d 0 ≤ -1 := by
  intro d
  obtain ⟨h0, h1, h2, h3, h4, h5, hr6, hC, hr7, hN⟩ := basisDir_eqs hP b
  have hd1 : d 1 = 0 := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [LinBasis.comb_def, Combination.isHpedFull_def, Bool.false_eq_true, ↓reduceIte]
        at h5 <;> exact h5
  have hq : (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * d 2 +
      (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * d 3 = 0 := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def,
        Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_zero]
    · have h2z : d 2 = 0 := hr6 2 (by rw [LinBasis.row6Coord_def])
      have h3z : d 3 = 0 := hr7 3 (by rw [LinBasis.row7Coord_def])
      rw [h2z, h3z]; ring
    · have h2z : d 2 = 0 := hr6 2 (by rw [LinBasis.row6Coord_def]); rw [h2z]; ring
    · have h3z : d 3 = 0 := hr7 3 (by rw [LinBasis.row7Coord_def]); rw [h3z]; ring
  let cC : ℝ := if b.comb.isCFull then P.b2 else 0
  let cN : ℝ := if b.comb.isNFull then P.b2 else 0
  have hd2 : d 2 = cC * d 5 := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [cC, LinBasis.comb_def, Combination.isCFull_def, Bool.false_eq_true, ↓reduceIte,
        zero_mul]
    · exact hr6 2 (by rw [LinBasis.row6Coord_def])
    · exact hr6 2 (by rw [LinBasis.row6Coord_def])
    · linarith [hC (by rw [LinBasis.comb_def, Combination.isCFull_def])]
    · linarith [hC (by rw [LinBasis.comb_def, Combination.isCFull_def])]
  have hd3 : d 3 = cN * d 6 := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [cN, LinBasis.comb_def, Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte,
        zero_mul]
    · exact hr7 3 (by rw [LinBasis.row7Coord_def])
    · linarith [hN (by rw [LinBasis.comb_def, Combination.isNFull_def])]
    · exact hr7 3 (by rw [LinBasis.row7Coord_def])
    · linarith [hN (by rw [LinBasis.comb_def, Combination.isNFull_def])]
  have hcC_nn : 0 ≤ cC := by dsimp [cC]; split_ifs <;> [exact hP.b2_nonneg; exact le_rfl]
  have hcN_nn : 0 ≤ cN := by dsimp [cN]; split_ifs <;> [exact hP.b2_nonneg; exact le_rfl]
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => P.sig1 + P.d12 + P.d10 | 0, 1 => -(P.d21 + cC) | 0, 2 => -(P.d21 + cN) | 0, 3 => 0
    | 1, 0 => -(P.d12 * P.pc) | 1, 1 => P.sig2 + P.d23 + P.d21 + cC | 1, 2 => 0
    | 1, 3 => -(P.d32 * P.pc)
    | 2, 0 => -(P.d12 * (1 - P.pc)) | 2, 1 => 0 | 2, 2 => P.sig2 + P.d23 + P.d21 + cN
    | 2, 3 => -(P.d32 * (1 - P.pc))
    | 3, 0 => 0 | 3, 1 => -P.d23 | 3, 2 => -P.d23 | 3, 3 => P.d32 + P.d34 + P.sig3
  have := hP.d12_nonneg; have := hP.d21_nonneg; have := hP.d23_nonneg; have := hP.d32_nonneg
  have := hP.pc_pos; have := sub_pos.mpr hP.pc_lt_one
  have hZ : A.IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [A, Matrix.of_apply] at hij ⊢ <;>
      first | exact False.elim (hij rfl) | exact le_rfl | (refine neg_nonpos.mpr ?_; positivity)
  obtain ⟨hdet, hinv, hdiag⟩ := inv_nonneg_of_isZMatrix_colSum_pos hZ fun j ↦ by
    fin_cases j <;> simp only [A, Matrix.of_apply] <;>
      linarith [hP.sig1_pos, hP.d10_nonneg, hP.sig2_pos, hP.sig3_pos, hP.d34_nonneg]
  rw [repoMulVec_vec_0] at h0; rw [repoMulVec_vec_1] at h1
  rw [repoMulVec_vec_2] at h2; rw [repoMulVec_vec_3] at h3
  have hAv : A *ᵥ ![-d 4, -d 5, -d 6, -d 7] = ![1, 0, 0, 0] := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, A, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      linarith [h0, h1, h2, h3, h4, hd1, hq, hd2, hd3]
  have hv_eq : ![-d 4, -d 5, -d 6, -d 7] = A⁻¹ *ᵥ ![1, 0, 0, 0] := by
    rw [← hAv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hcol (i : Fin 4) : (![-d 4, -d 5, -d 6, -d 7] : Fin 4 → ℝ) i = A⁻¹ i 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv_eq i
  have hd4 : d 4 < 0 := by have := hcol 0; simp at this; linarith [hdiag 0]
  have hd5 : d 5 ≤ 0 := by have := hcol 1; simp at this; linarith [hinv 1 0]
  have hd6 : d 6 ≤ 0 := by have := hcol 2; simp at this; linarith [hinv 2 0]
  have hd7 : d 7 ≤ 0 := by have := hcol 3; simp at this; linarith [hinv 3 0]
  have hd0 : 1 ≤ d 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos hcC_nn hd5
    have := mul_nonpos_of_nonneg_of_nonpos hcN_nn hd6
    linarith [h4, hd1, hd2, hd3]
  have hobj : objDual P d ≤ -kappaVec P 0 := by
    have hk_eq : (repoMatrixFree P)ᵀ *ᵥ kappaVec P = costWeights P := by
      have hd' : IsUnit (repoMatrixFree P)ᵀ.det := by
        rw [Matrix.det_transpose]; exact repoMatrixFree_isUnit_det hP
      rw [kappaVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd', Matrix.one_mulVec]
    have hdot : objDual P d = kappaVec P ⬝ᵥ (repoMatrixFree P *ᵥ ![d 4, d 5, d 6, d 7]) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hk_eq, objDual_apply]
      simp only [dotProduct, Fin.sum_univ_four, costWeights_zero, costWeights_one, costWeights_two,
        costWeights_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hM0 : (repoMatrixFree P *ᵥ ![d 4, d 5, d 6, d 7]) 0 = -d 0 := by
      rw [repoMulVec_vec_0]; linarith [h0, hq]
    have hM1 : (repoMatrixFree P *ᵥ ![d 4, d 5, d 6, d 7]) 1 = -d 2 := by
      rw [repoMulVec_vec_1]; linarith [h1]
    have hM2 : (repoMatrixFree P *ᵥ ![d 4, d 5, d 6, d 7]) 2 = -d 3 := by
      rw [repoMulVec_vec_2]; linarith [h2]
    have hM3 : (repoMatrixFree P *ᵥ ![d 4, d 5, d 6, d 7]) 3 = 0 := by
      rw [repoMulVec_vec_3]; linarith [h3, hd1]
    rw [hdot, dotProduct, Fin.sum_univ_four, hM0, hM1, hM2, hM3, kappaVec_one_eq_two hP]
    obtain ⟨_, _, hk20, _⟩ := kappaVec_ordering hP
    nlinarith [h4, hd1, hd0, hk20]
  exact ⟨hd1, hd4, hd5, hd6, hd7, hd0, hobj,
    by linarith [mul_nonpos_of_nonneg_of_nonpos hP.b1_nonneg hd4.le]⟩

/-- Group I `aE1 = 1` saturation threshold for `b ∈ {b16a, b14a, b15a, b13}`: the unique capacity
where `combSlackLin P b.comb 0 (basisVec P Gam b) = combSlackRhs P b.comb 0`. -/
noncomputable def gamMaxGroupI (P : HospitalParams) (b : LinBasis) : ℝ :=
  (P.lam1 + P.b1 * basisVec P 0 b 4 - basisVec P 0 b 0) /
    (basisDir P b 0 - P.b1 * basisDir P b 4)

lemma gamMaxGroupI_def (P : HospitalParams) (b : LinBasis) :
    gamMaxGroupI P b = (P.lam1 + P.b1 * basisVec P 0 b 4 - basisVec P 0 b 0) /
      (basisDir P b 0 - P.b1 * basisDir P b 4) := by rfl

/-- Exact `aE1` slack formula for Group I bases in terms of `gamMaxGroupI P b - Gam`. -/
lemma groupI_aE1_slack_eq {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis}
    (hb : b = .b16a ∨ b = .b14a ∨ b = .b15a ∨ b = .b13) (Gam : ℝ) :
    let v := basisVec P Gam b
    let s := basisDir P b 0 - P.b1 * basisDir P b 4
    1 ≤ s ∧ (P.lam1 + P.b1 * v 4 - v 0 = s * (gamMaxGroupI P b - Gam)) := by
  intro v s
  obtain ⟨_, _, _, _, _, _, _, hsl⟩ := groupI_dir_props hP hb
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hs0 : s ≠ 0 := by linarith
  have hv0 : v 0 = basisVec P 0 b 0 + Gam * basisDir P b 0 := by
    have := basisVec_apply_sub P b 0 Gam 0; linarith
  have hv4 : v 4 = basisVec P 0 b 4 + Gam * basisDir P b 4 := by
    have := basisVec_apply_sub P b 0 Gam 4; linarith
  refine ⟨hs, ?_⟩
  rw [gamMaxGroupI_def, mul_sub, mul_div_cancel₀ _ hs0]; dsimp [s]; rw [hv0, hv4]; ring

/-! ### 3. Threshold Ordering, Convexity of Basis Domains, and Group I/II Coincidences -/

/-- Exact feasibility and positivity properties of Group I bases at `gamMaxGroupI P b`. -/
lemma groupI_at_gamMax {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis}
    (hb : b = .b16a ∨ b = .b14a ∨ b = .b15a ∨ b = .b13) :
    let G := gamMaxGroupI P b
    let v := basisVec P G b
    v 1 = 0 ∧ v 0 = P.lam1 + P.b1 * v 4 ∧ 0 ≤ v 4 ∧ 0 ≤ v 5 ∧ 0 ≤ v 6 ∧ 0 < v 7 ∧
      0 < v 0 ∧ 0 ≤ v 2 ∧ 0 ≤ v 3 ∧ 0 < G ∧ G < P.lam ∧ G ∈ basisDomain P b := by
  intro G v
  have he (i : Fin 8) := basisVec_combEqLin hP G b i
  have h0 := he 0; rw [combEqLin_0, repoMulVec_vec_0, combEqRhs_0] at h0
  have h1 := he 1; rw [combEqLin_1, repoMulVec_vec_1, combEqRhs_1] at h1
  have h2 := he 2; rw [combEqLin_2, repoMulVec_vec_2, combEqRhs_2] at h2
  have h3 := he 3; rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3] at h3
  have h4 := he 4; rw [combEqLin_4, combEqRhs_4] at h4
  have h5 := he 5; rw [combEqLin_5, combEqRhs_5] at h5
  have h6 := he 6; rw [combEqLin_6, combEqRhs_6] at h6
  have h7 := he 7; rw [combEqLin_7, combEqRhs_7] at h7
  have hv1 : v 1 = 0 := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [LinBasis.comb_def, Combination.isHpedFull_def, Bool.false_eq_true, ↓reduceIte]
        at h5 <;> exact h5
  have hv0_eq : v 0 = P.lam1 + P.b1 * v 4 := by
    have hs := (groupI_aE1_slack_eq hP hb G).2; rw [sub_self, mul_zero] at hs; linarith
  have hq : (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * v 2 +
      (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * v 3 = 0 := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def,
        Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_zero]
    · have h2z : v 2 = 0 := basisVec_row6_eq_zero hP G (b := .b16a) (k := 2)
        (by rw [LinBasis.row6Coord_def])
      have h3z : v 3 = 0 := basisVec_row7_eq_zero hP G (b := .b16a) (k := 3)
        (by rw [LinBasis.row7Coord_def])
      rw [h2z, h3z]; ring
    · have h2z : v 2 = 0 := basisVec_row6_eq_zero hP G (b := .b14a) (k := 2)
        (by rw [LinBasis.row6Coord_def])
      rw [h2z]; ring
    · have h3z : v 3 = 0 := basisVec_row7_eq_zero hP G (b := .b15a) (k := 3)
        (by rw [LinBasis.row7Coord_def])
      rw [h3z]; ring
  let cC : ℝ := if b.comb.isCFull then P.b2 else 0
  let cN : ℝ := if b.comb.isNFull then P.b2 else 0
  let rC : ℝ := if b.comb.isCFull then 0 else P.lam2 * P.pc
  let rN : ℝ := if b.comb.isNFull then 0 else P.lam2 * (1 - P.pc)
  have hv2_eq : v 2 = (if b.comb.isCFull then P.lam2 * P.pc + P.b2 * v 5 else 0) := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [LinBasis.comb_def, Combination.isCFull_def, Bool.false_eq_true, ↓reduceIte] at h6 ⊢
    · exact basisVec_row6_eq_zero hP G (b := .b16a) (k := 2) (by rw [LinBasis.row6Coord_def])
    · exact basisVec_row6_eq_zero hP G (b := .b14a) (k := 2) (by rw [LinBasis.row6Coord_def])
    · linarith
    · linarith
  have hv3_eq : v 3 = (if b.comb.isNFull then P.lam2 * (1 - P.pc) + P.b2 * v 6 else 0) := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [LinBasis.comb_def, Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte] at h7 ⊢
    · exact basisVec_row7_eq_zero hP G (b := .b16a) (k := 3) (by rw [LinBasis.row7Coord_def])
    · linarith
    · exact basisVec_row7_eq_zero hP G (b := .b15a) (k := 3) (by rw [LinBasis.row7Coord_def])
    · linarith
  have hcC_nn : 0 ≤ cC := by dsimp [cC]; split_ifs <;> [exact hP.b2_nonneg; exact le_rfl]
  have hcN_nn : 0 ≤ cN := by dsimp [cN]; split_ifs <;> [exact hP.b2_nonneg; exact le_rfl]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => P.sig1 + P.d12 + P.d10 + P.b1 | 0, 1 => -P.d21 | 0, 2 => -P.d21 | 0, 3 => 0
    | 1, 0 => -(P.d12 * P.pc) | 1, 1 => P.sig2 + P.d23 + P.d21 + cC | 1, 2 => 0
    | 1, 3 => -(P.d32 * P.pc)
    | 2, 0 => -(P.d12 * (1 - P.pc)) | 2, 1 => 0 | 2, 2 => P.sig2 + P.d23 + P.d21 + cN
    | 2, 3 => -(P.d32 * (1 - P.pc))
    | 3, 0 => 0 | 3, 1 => -P.d23 | 3, 2 => -P.d23 | 3, 3 => P.d32 + P.d34 + P.sig3
  have := hP.d12_nonneg; have := hP.d21_nonneg; have := hP.d23_nonneg; have := hP.d32_nonneg
  have := hP.pc_pos; have := sub_pos.mpr hP.pc_lt_one
  have hZ : M.IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [M, Matrix.of_apply] at hij ⊢ <;>
      first | exact False.elim (hij rfl) | exact le_rfl | (refine neg_nonpos.mpr ?_; positivity)
  obtain ⟨hdet, hinv, hdiag⟩ := inv_nonneg_of_isZMatrix_colSum_pos hZ fun j ↦ by
    fin_cases j <;> simp only [M, Matrix.of_apply] <;>
      linarith [hP.sig1_pos, hP.d10_nonneg, hP.sig2_pos, hP.sig3_pos, hP.d34_nonneg,
        hP.b1_nonneg, hcC_nn, hcN_nn]
  have hMv : M *ᵥ ![v 4, v 5, v 6, v 7] = ![0, rC, rN, P.lam3] := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, M, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    · linarith [h0, hv0_eq, hq]
    · cases hcf : b.comb.isCFull <;>
        simp only [cC, rC, hcf, Bool.false_eq_true, ↓reduceIte] at hv2_eq ⊢ <;>
        linarith [h1, hv2_eq]
    · cases hnf : b.comb.isNFull <;>
        simp only [cN, rN, hnf, Bool.false_eq_true, ↓reduceIte] at hv3_eq ⊢ <;>
        linarith [h2, hv3_eq]
    · linarith [h3, hv1]
  have hv_eq : ![v 4, v 5, v 6, v 7] = M⁻¹ *ᵥ ![0, rC, rN, P.lam3] := by
    rw [← hMv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hrC_nn : 0 ≤ rC := by
    dsimp [rC]; split_ifs <;> [exact le_rfl; exact mul_nonneg hP.lam2_pos.le hP.pc_pos.le]
  have hrN_nn : 0 ≤ rN := by
    dsimp [rN]; split_ifs <;>
      [exact le_rfl; exact mul_nonneg hP.lam2_pos.le (sub_pos.mpr hP.pc_lt_one).le]
  have hnn (i : Fin 4) : 0 ≤ (![v 4, v 5, v 6, v 7] : Fin 4 → ℝ) i := by
    rw [hv_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_add]
    exact add_nonneg (add_nonneg (mul_nonneg (hinv i 1) hrC_nn) (mul_nonneg (hinv i 2) hrN_nn))
      (mul_nonneg (hinv i 3) hP.lam3_pos.le)
  have hv4 : 0 ≤ v 4 := hnn 0; have hv5 : 0 ≤ v 5 := hnn 1; have hv6 : 0 ≤ v 6 := hnn 2
  have hv7 : 0 < v 7 := by
    have h := congrFun hv_eq 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h
    have : 0 ≤ M⁻¹ 3 1 * rC + M⁻¹ 3 2 * rN :=
      add_nonneg (mul_nonneg (hinv 3 1) hrC_nn) (mul_nonneg (hinv 3 2) hrN_nn)
    linarith [mul_pos (hdiag 3) hP.lam3_pos]
  have hv0 : 0 < v 0 := by linarith [hP.lam1_pos, mul_nonneg hP.b1_nonneg hv4]
  have hv2 : 0 ≤ v 2 := by
    rw [hv2_eq]; split_ifs
    · linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hv5]
    · exact le_rfl
  have hv3 : 0 ≤ v 3 := by
    rw [hv3_eq]; split_ifs
    · linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one), mul_nonneg hP.b2_nonneg hv6]
    · exact le_rfl
  have hG_pos : 0 < G := by linarith [h4, hv1]
  have hG_lt : G < P.lam := by
    rw [HospitalParams.lam_def]
    have hcons : (P.sig1 + P.d10) * v 4 + P.sig2 * (v 5 + v 6) + (P.d34 + P.sig3) * v 7 =
        P.lam1 + P.lam2 + P.lam3 - G := by linear_combination h0 + h1 + h2 + h3 - h4 - hq
    have := mul_nonneg (by linarith [hP.sig1_pos, hP.d10_nonneg] : 0 ≤ P.sig1 + P.d10) hv4
    have := mul_nonneg hP.sig2_pos.le (add_nonneg hv5 hv6)
    have := mul_pos (by linarith [hP.d34_nonneg, hP.sig3_pos] : 0 < P.d34 + P.sig3) hv7
    linarith
  have hdom : G ∈ basisDomain P b := by
    rw [mem_basisDomain_iff]
    refine ⟨hG_pos.le, fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;>
        first | exact hv0.le | exact hv1.symm.le | exact hv2 | exact hv3 |
          exact hv4 | exact hv5 | exact hv6 | exact hv7.le
    · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0,
        combSlackRhs_0, combSlackLin_1, combSlackRhs_1, combSlackLin_2, combSlackRhs_2]
      · have hhf : b.comb.isHpedFull = false := by
          rcases hb with rfl | rfl | rfl | rfl <;>
            simp [LinBasis.comb_def, Combination.isHpedFull_def]
        simp only [hhf, Bool.false_eq_true, ↓reduceIte]
        cases hcf : b.comb.isCFull <;> cases hnf : b.comb.isNFull <;>
          simp only [hcf, hnf, Bool.false_eq_true, ↓reduceIte] at hq ⊢ <;> linarith
      · cases hcf : b.comb.isCFull <;>
          simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hv2_eq ⊢
        · linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hv5]
        · linarith
      · cases hnf : b.comb.isNFull <;>
          simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hv3_eq ⊢
        · linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one), mul_nonneg hP.b2_nonneg hv6]
        · linarith
  exact ⟨hv1, hv0_eq, hv4, hv5, hv6, hv7, hv0, hv2, hv3, hG_pos, hG_lt, hdom⟩

private lemma groupI_h1_anti_of_mu0_lt {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {bu bw : LinBasis} (hbu : bu = .b16a ∨ bu = .b14a ∨ bu = .b15a ∨ bu = .b13)
    (hbw : bw = .b16a ∨ bw = .b14a ∨ bw = .b15a ∨ bw = .b13)
    (hlt : basisVec P Gam bu 0 < basisVec P Gam bw 0) :
    basisVec P Gam bw 4 ≤ basisVec P Gam bu 4 ∧
      P.lam1 + P.b1 * basisVec P Gam bw 4 - basisVec P Gam bw 0 <
        P.lam1 + P.b1 * basisVec P Gam bu 4 - basisVec P Gam bu 0 := by
  have eqs : ∀ b, (b = .b16a ∨ b = .b14a ∨ b = .b15a ∨ b = .b13) →
      let v := basisVec P Gam b
      (P.sig1 + P.d12 + P.d10) * v 4 - P.d21 * (v 5 + v 6) = P.lam1 - v 0 ∧
      -P.d23 * (v 5 + v 6) + (P.d32 + P.d34 + P.sig3) * v 7 = P.lam3 ∧
      (P.sig1 + P.d10) * v 4 + P.sig2 * (v 5 + v 6) + (P.d34 + P.sig3) * v 7 = P.lam - Gam := by
    intro b hb v
    have he (i : Fin 8) := basisVec_combEqLin hP Gam b i
    have h0 := he 0; rw [combEqLin_0, repoMulVec_vec_0, combEqRhs_0] at h0
    have h1 := he 1; rw [combEqLin_1, repoMulVec_vec_1, combEqRhs_1] at h1
    have h2 := he 2; rw [combEqLin_2, repoMulVec_vec_2, combEqRhs_2] at h2
    have h3 := he 3; rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3] at h3
    have h4 := he 4; rw [combEqLin_4, combEqRhs_4] at h4
    have h5 := he 5; rw [combEqLin_5, combEqRhs_5] at h5
    have hv1 : v 1 = 0 := by
      rcases hb with rfl | rfl | rfl | rfl <;>
        simp only [LinBasis.comb_def, Combination.isHpedFull_def, Bool.false_eq_true, ↓reduceIte]
          at h5 <;> exact h5
    have hq : (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * v 2 +
        (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * v 3 = 0 := by
      rcases hb with rfl | rfl | rfl | rfl <;>
        simp only [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def,
          Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_zero]
      · have h2z : v 2 = 0 := basisVec_row6_eq_zero hP Gam (b := .b16a) (k := 2)
          (by rw [LinBasis.row6Coord_def])
        have h3z : v 3 = 0 := basisVec_row7_eq_zero hP Gam (b := .b16a) (k := 3)
          (by rw [LinBasis.row7Coord_def])
        rw [h2z, h3z]; ring
      · have h2z : v 2 = 0 := basisVec_row6_eq_zero hP Gam (b := .b14a) (k := 2)
          (by rw [LinBasis.row6Coord_def])
        rw [h2z]; ring
      · have h3z : v 3 = 0 := basisVec_row7_eq_zero hP Gam (b := .b15a) (k := 3)
          (by rw [LinBasis.row7Coord_def])
        rw [h3z]; ring
    rw [HospitalParams.lam_def]
    exact ⟨by linarith [h0, hq], by linarith [h3, hv1],
      by linear_combination h0 + h1 + h2 + h3 - h4 - hq⟩
  obtain ⟨hu0, hu3, hcu⟩ := eqs bu hbu; obtain ⟨hw0, hw3, hcw⟩ := eqs bw hbw
  set u := basisVec P Gam bu; set w := basisVec P Gam bw
  have h4le : w 4 ≤ u 4 := by
    by_contra hlt4; push Not at hlt4
    have h1pos : 0 < P.sig1 + P.d12 + P.d10 := by
      linarith [hP.sig1_pos, hP.d12_nonneg, hP.d10_nonneg]
    have h2lt : u 5 + u 6 < w 5 + w 6 := by
      by_contra hge; push Not at hge
      have := mul_nonneg hP.d21_nonneg (sub_nonneg.mpr hge)
      nlinarith [hu0, hw0, h1pos, hlt4, hlt]
    have h7le : u 7 ≤ w 7 := by
      have h3pos : 0 < P.d32 + P.d34 + P.sig3 := by
        linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos]
      have := mul_nonneg hP.d23_nonneg (sub_pos.mpr h2lt).le
      nlinarith [hu3, hw3, h3pos]
    have := mul_pos (by linarith [hP.sig1_pos, hP.d10_nonneg] : 0 < P.sig1 + P.d10)
      (sub_pos.mpr hlt4)
    have := mul_pos hP.sig2_pos (sub_pos.mpr h2lt)
    have := mul_nonneg (by linarith [hP.d34_nonneg, hP.sig3_pos] : 0 ≤ P.d34 + P.sig3)
      (sub_nonneg.mpr h7le)
    linarith [hcu, hcw]
  exact ⟨h4le, by linarith [mul_le_mul_of_nonneg_left h4le hP.b1_nonneg]⟩

/-- Strict ordering of the four Group I HPED-saturation thresholds when `1/2 < P.pc`:
`0 < gamMax16 < gamMax14 < gamMax15 < gamMax13 < P.lam`. -/
theorem gamMaxGroupI_ordering {P : HospitalParams} (hP : P.WellPosed) (hpc : 1 / 2 < P.pc) :
    0 < gamMaxGroupI P .b16a ∧ gamMaxGroupI P .b16a < gamMaxGroupI P .b14a ∧
      gamMaxGroupI P .b14a < gamMaxGroupI P .b15a ∧
      gamMaxGroupI P .b15a < gamMaxGroupI P .b13 ∧ gamMaxGroupI P .b13 < P.lam := by
  have h16 := groupI_at_gamMax hP (.inl rfl)
  have h14 := groupI_at_gamMax hP (.inr (.inl rfl))
  have h15 := groupI_at_gamMax hP (.inr (.inr (.inl rfl)))
  have h13 := groupI_at_gamMax hP (.inr (.inr (.inr rfl)))
  refine ⟨h16.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, h13.2.2.2.2.2.2.2.2.2.2.1⟩
  · set G14 := gamMaxGroupI P .b14a
    have hv16_0 : basisVec P G14 .b16a 0 = G14 := by
      have h4 := basisVec_combEqLin hP G14 .b16a 4; rw [combEqLin_4, combEqRhs_4] at h4
      have h5 := basisVec_combEqLin hP G14 .b16a 5; rw [combEqLin_5, combEqRhs_5] at h5
      simp only [LinBasis.comb_def, Combination.isHpedFull_def, Bool.false_eq_true, ↓reduceIte]
        at h5
      have h2 : basisVec P G14 .b16a 2 = 0 :=
        basisVec_row6_eq_zero hP G14 (b := .b16a) (k := 2) (by rw [LinBasis.row6Coord_def])
      have h3 : basisVec P G14 .b16a 3 = 0 :=
        basisVec_row7_eq_zero hP G14 (b := .b16a) (k := 3) (by rw [LinBasis.row7Coord_def])
      linarith
    have hv14_3_pos : 0 < basisVec P G14 .b14a 3 := by
      have h7 := basisVec_combEqLin hP G14 .b14a 7; rw [combEqLin_7, combEqRhs_7] at h7
      simp only [LinBasis.comb_def, Combination.isNFull_def, ↓reduceIte] at h7
      linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
        mul_nonneg hP.b2_nonneg h14.2.2.2.2.1]
    have hv14_0_lt : basisVec P G14 .b14a 0 < basisVec P G14 .b16a 0 := by
      have h4 := basisVec_combEqLin hP G14 .b14a 4; rw [combEqLin_4, combEqRhs_4] at h4
      have h2 : basisVec P G14 .b14a 2 = 0 :=
        basisVec_row6_eq_zero hP G14 (b := .b14a) (k := 2) (by rw [LinBasis.row6Coord_def])
      linarith [h14.1, hv16_0, hv14_3_pos]
    have hlt := (groupI_h1_anti_of_mu0_lt hP (.inr (.inl rfl)) (.inl rfl) hv14_0_lt).2
    have hsl16 := groupI_aE1_slack_eq hP (.inl rfl) G14
    dsimp only at hsl16; nlinarith [h14.2.1, hlt, hsl16.1, hsl16.2]
  · set G15 := gamMaxGroupI P .b15a
    have hlt0 := (b14a_le_b15a hP hpc (.inr (add_nonneg h15.2.2.2.1 h15.2.2.2.2.1))).1
    have hlt := (groupI_h1_anti_of_mu0_lt hP (.inr (.inr (.inl rfl))) (.inr (.inl rfl)) hlt0).2
    have hsl14 := groupI_aE1_slack_eq hP (.inr (.inl rfl)) G15
    dsimp only at hsl14; nlinarith [h15.2.1, hlt, hsl14.1, hsl14.2]
  · set G13 := gamMaxGroupI P .b13
    have hlt0 := (b15a_le_b13 hP (.inr (add_nonneg h13.2.2.2.1 h13.2.2.2.2.1))).1
    have hlt := (groupI_h1_anti_of_mu0_lt hP (.inr (.inr (.inr rfl))) (.inr (.inr (.inl rfl)))
      hlt0).2
    have hsl15 := groupI_aE1_slack_eq hP (.inr (.inr (.inl rfl))) G13
    dsimp only at hsl15; nlinarith [h13.2.1, hlt, hsl15.1, hsl15.2]

/-- Affine combination formula for `basisVec` in `Gam`. -/
lemma basisVec_combo (P : HospitalParams) (b : LinBasis) {a b0 : ℝ} (hab : a + b0 = 1)
    (v1 v2 : ℝ) :
    basisVec P (a * v1 + b0 * v2) b = a • basisVec P v1 b + b0 • basisVec P v2 b := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := basisVec_apply_sub P b 0 v1 i
  have h2 := basisVec_apply_sub P b 0 v2 i
  have h3 := basisVec_apply_sub P b 0 (a * v1 + b0 * v2) i
  linear_combination h3 - a * h1 - b0 * h2 - (basisVec P 0 b i) * hab

/-- `basisDomain P b` is a convex subset of `ℝ` (an interval). -/
lemma convex_basisDomain (P : HospitalParams) (b : LinBasis) : Convex ℝ (basisDomain P b) := by
  intro x hx y hy a b0 ha hb0 hab
  rw [mem_basisDomain_iff] at hx hy ⊢
  simp only [smul_eq_mul]
  have hv := basisVec_combo P b hab x y
  refine ⟨by nlinarith [hx.1, hy.1], fun i ↦ ?_, fun k ↦ ?_⟩
  · have hi := congrFun hv i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]; exact add_nonneg (mul_nonneg ha (hx.2.1 i)) (mul_nonneg hb0 (hy.2.1 i))
  · rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx.2.2 k) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2.2 k) hb0
    have h3 : (a + b0) * combSlackRhs P b.comb k = combSlackRhs P b.comb k := by rw [hab, one_mul]
    linarith

/-- Coincidence of Group I and Group II bases at each `aE1 = 1` saturation threshold. -/
lemma groupI_groupII_coinc {P : HospitalParams} (hP : P.WellPosed) {bI bII : LinBasis}
    (hpair : (bI = .b16a ∧ (bII = .b12a ∨ bII = .b12b ∨ bII = .b12c)) ∨
      (bI = .b14a ∧ (bII = .b10a ∨ bII = .b10b)) ∨
      (bI = .b15a ∧ (bII = .b11a ∨ bII = .b11b)) ∨ (bI = .b13 ∧ bII = .b9)) :
    let G := gamMaxGroupI P bI
    basisVec P G bI = basisVec P G bII ∧ G ∈ basisDomain P bII := by
  intro G
  have hbI : bI = .b16a ∨ bI = .b14a ∨ bI = .b15a ∨ bI = .b13 := by
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
  obtain ⟨hv1, hv0_eq, hv4, hv5, hv6, hv7, hv0, hv2, hv3, hG_pos, _, hdomI⟩ :=
    groupI_at_gamMax hP hbI
  rw [mem_basisDomain_iff] at hdomI
  set v := basisVec P G bI
  have heI (i : Fin 8) := basisVec_combEqLin hP G bI i
  have h2z : bI.comb.isCFull = false → v 2 = 0 := fun hf ↦ by
    rcases hbI with rfl | rfl | rfl | rfl
    · exact basisVec_row6_eq_zero hP G (b := .b16a) (k := 2) (by rw [LinBasis.row6Coord_def])
    · exact basisVec_row6_eq_zero hP G (b := .b14a) (k := 2) (by rw [LinBasis.row6Coord_def])
    · simp [LinBasis.comb_def, Combination.isCFull_def] at hf
    · simp [LinBasis.comb_def, Combination.isCFull_def] at hf
  have h3z : bI.comb.isNFull = false → v 3 = 0 := fun hf ↦ by
    rcases hbI with rfl | rfl | rfl | rfl
    · exact basisVec_row7_eq_zero hP G (b := .b16a) (k := 3) (by rw [LinBasis.row7Coord_def])
    · simp [LinBasis.comb_def, Combination.isNFull_def] at hf
    · exact basisVec_row7_eq_zero hP G (b := .b15a) (k := 3) (by rw [LinBasis.row7Coord_def])
    · simp [LinBasis.comb_def, Combination.isNFull_def] at hf
  have hCeq : bII.comb.isCFull = bI.comb.isCFull := by
    rcases hpair with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [LinBasis.comb_def, Combination.isCFull_def]
  have hNeq : bII.comb.isNFull = bI.comb.isNFull := by
    rcases hpair with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [LinBasis.comb_def, Combination.isNFull_def]
  have hHII : bII.comb.isHpedFull = true := by
    rcases hpair with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [LinBasis.comb_def, Combination.isHpedFull_def]
  have hq : (if bII.comb.isCFull then 0 else -(P.tauC * P.d21)) * v 2 +
      (if bII.comb.isNFull then 0 else -(P.tauN * P.d21)) * v 3 = 0 := by
    rw [hCeq, hNeq]
    cases hcf : bI.comb.isCFull <;> cases hnf : bI.comb.isNFull <;> simp [h2z, h3z, hcf, hnf]
  have heII : ∀ i : Fin 8, combEqLin P bII.comb i v = combEqRhs P G bII.comb i := by
    intro i; fin_cases i
    · have := heI 0; simpa only [Fin.zero_eta, combEqLin_0, combEqRhs_0, hCeq, hNeq] using this
    · have := heI 1; simpa only [Fin.mk_one, combEqLin_1, combEqRhs_1] using this
    · have := heI 2; simpa only [Fin.reduceFinMk, combEqLin_2, combEqRhs_2] using this
    · have := heI 3; simpa only [Fin.reduceFinMk, combEqLin_3, combEqRhs_3] using this
    · have := heI 4; simpa only [Fin.reduceFinMk, combEqLin_4, combEqRhs_4] using this
    · simp only [Fin.reduceFinMk, combEqLin_5, combEqRhs_5, hHII, ↓reduceIte]; linarith [hv0_eq, hq]
    · have := heI 6; simpa only [Fin.reduceFinMk, combEqLin_6, combEqRhs_6, hCeq] using this
    · have := heI 7; simpa only [Fin.reduceFinMk, combEqLin_7, combEqRhs_7, hNeq] using this
  have hveq : v = basisVec P G bII := basisVec_unique hP heII
    (fun k hk ↦ by
      rcases hpair with
        ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [LinBasis.row6Coord_def, Option.some.injEq, reduceCtorEq] at hk
      · subst hk; exact h2z (by simp [LinBasis.comb_def, Combination.isCFull_def])
      · subst hk; exact hv1
      · subst hk; exact hv1
      · subst hk; exact h2z (by simp [LinBasis.comb_def, Combination.isCFull_def])
      · subst hk; exact hv1)
    (fun k hk ↦ by
      rcases hpair with
        ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [LinBasis.row7Coord_def, Option.some.injEq, reduceCtorEq] at hk
      · subst hk; exact h3z (by simp [LinBasis.comb_def, Combination.isNFull_def])
      · subst hk; exact h3z (by simp [LinBasis.comb_def, Combination.isNFull_def])
      · subst hk; exact h2z (by simp [LinBasis.comb_def, Combination.isCFull_def])
      · subst hk; exact h3z (by simp [LinBasis.comb_def, Combination.isNFull_def])
      · subst hk; exact hv1)
  refine ⟨hveq, ?_⟩
  rw [mem_basisDomain_iff, ← hveq]
  refine ⟨hG_pos.le, hdomI.2.1, fun k ↦ ?_⟩
  fin_cases k
  · simp only [Fin.zero_eta, combSlackLin_0, combSlackRhs_0, hHII, ↓reduceIte]
    linarith [hv1, hP.lam3_pos, mul_nonneg hP.b3_nonneg hv7.le]
  · have := hdomI.2.2 1
    simpa only [Fin.mk_one, combSlackLin_1, combSlackRhs_1, hCeq] using this
  · have := hdomI.2.2 2
    simpa only [Fin.reduceFinMk, combSlackLin_2, combSlackRhs_2, hNeq] using this

end

end Papers.arxiv_2207_05016
