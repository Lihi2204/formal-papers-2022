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

public import Papers.arxiv_2207_05016.PreferenceOrderThresholds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Slope Chain and Group II / III Basis Domains (`arXiv:2207.05016`)

Establishes the derivative signs, endpoint coincidences, slope bounds (`-K678/D678 < slope(a-base)`,
`-K678/D678 ≤ slope(b/c-base)`, and `-kappa_0 < slope(b/c-base)`), and explicit feasibility
intervals of Group II/III bases needed to complete Theorem `thm: preference order`.

## Source correspondence

Corresponds to `arxivsubmission.tex` (`arXiv:2207.05016v1`),
Section 4.3 (`sec: preferenceorder`, `thm: preference order`).
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix Set

/-- Derivative signs for `a`-bases `b ∈ {b12a, b10a, b11a, b9}`: `d 1 ≥ 1`, `d 7 < 0`. -/
lemma aBasis_dir_props {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis}
    (hb : b = .b12a ∨ b = .b10a ∨ b = .b11a ∨ b = .b9) :
    let d := basisDir P b
    1 ≤ d 1 ∧ d 7 < 0 ∧ P.b3 * d 7 - d 1 ≤ -1 := by
  intro d
  obtain ⟨h0, h1, h2, h3, h4, h5, hr6, hC, hr7, hN⟩ := basisDir_eqs hP b
  have hH : b.comb.isHpedFull = true := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp [LinBasis.comb_def, Combination.isHpedFull_def]
  have hq : (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * d 2 +
      (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * d 3 = 0 := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def,
        Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_zero]
    · have h2z : d 2 = 0 := hr6 2 (by rw [LinBasis.row6Coord_def])
      have h3z : d 3 = 0 := hr7 3 (by rw [LinBasis.row7Coord_def]); rw [h2z, h3z]; ring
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
  rw [repoMulVec_vec_0] at h0; rw [repoMulVec_vec_1] at h1
  rw [repoMulVec_vec_2] at h2; rw [repoMulVec_vec_3] at h3
  simp only [hH, ↓reduceIte] at h5
  have hd0 : d 0 = P.b1 * d 4 := by linarith [h5, hq]
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => P.sig1 + P.d12 + P.d10 + P.b1 | 0, 1 => -P.d21 | 0, 2 => -P.d21 | 0, 3 => 0
    | 1, 0 => -(P.d12 * P.pc) | 1, 1 => P.sig2 + P.d23 + P.d21 + cC | 1, 2 => 0
    | 1, 3 => -(P.d32 * P.pc)
    | 2, 0 => -(P.d12 * (1 - P.pc)) | 2, 1 => 0 | 2, 2 => P.sig2 + P.d23 + P.d21 + cN
    | 2, 3 => -(P.d32 * (1 - P.pc))
    | 3, 0 => -P.b1 | 3, 1 => -(P.d23 + cC) | 3, 2 => -(P.d23 + cN)
    | 3, 3 => P.d32 + P.d34 + P.sig3
  have := hP.d12_nonneg; have := hP.d21_nonneg; have := hP.d23_nonneg; have := hP.d32_nonneg
  have := hP.pc_pos; have := sub_pos.mpr hP.pc_lt_one; have := hP.b1_nonneg
  have hZ : A.IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [A, Matrix.of_apply] at hij ⊢ <;>
      first | exact False.elim (hij rfl) | exact le_rfl | (refine neg_nonpos.mpr ?_; positivity)
  obtain ⟨hdet, hinv, hdiag⟩ := inv_nonneg_of_isZMatrix_colSum_pos hZ fun j ↦ by
    fin_cases j <;> simp only [A, Matrix.of_apply] <;>
      linarith [hP.sig1_pos, hP.d10_nonneg, hP.sig2_pos, hP.sig3_pos, hP.d34_nonneg]
  have hAv : A *ᵥ ![-d 4, -d 5, -d 6, -d 7] = ![0, 0, 0, 1] := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, A, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> linarith [h0, h1, h2, h3, h4, hq, hd0, hd2, hd3]
  have hv_eq : ![-d 4, -d 5, -d 6, -d 7] = A⁻¹ *ᵥ ![0, 0, 0, 1] := by
    rw [← hAv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hcol (i : Fin 4) : (![-d 4, -d 5, -d 6, -d 7] : Fin 4 → ℝ) i = A⁻¹ i 3 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv_eq i
  have hd4 : d 4 ≤ 0 := by have := hcol 0; simp at this; linarith [hinv 0 3]
  have hd5 : d 5 ≤ 0 := by have := hcol 1; simp at this; linarith [hinv 1 3]
  have hd6 : d 6 ≤ 0 := by have := hcol 2; simp at this; linarith [hinv 2 3]
  have hd7 : d 7 < 0 := by have := hcol 3; simp at this; linarith [hdiag 3]
  have hd1 : 1 ≤ d 1 := by
    have := mul_nonpos_of_nonneg_of_nonpos hP.b1_nonneg hd4
    have := mul_nonpos_of_nonneg_of_nonpos hcC_nn hd5
    have := mul_nonpos_of_nonneg_of_nonpos hcN_nn hd6
    linarith [h4, hd0, hd2, hd3]
  exact ⟨hd1, hd7, by linarith [mul_nonpos_of_nonneg_of_nonpos hP.b3_nonneg hd7.le]⟩

private lemma aBasis_ext_aux {P : HospitalParams} (hP : P.WellPosed)
    (b bI : LinBasis) (Gmin : ℝ) (x : FluidState)
    (hpair : b = .b12a ∧ bI = .b16a ∨ b = .b10a ∧ bI = .b14a ∨ b = .b11a ∧ bI = .b15a)
    (hGlt : Gmin < P.lam) (hxF : IsFeasible P Gmin x)
    (ha1 : x.aE1 = 1) (ha2 : x.aE2 = 0) (ha3 : x.aE3 = 1) (hcap : x.totalCap = Gmin)
    (hCf : b.comb.isCFull = true → x.aC = 1)
    (hC0 : b.comb.isCFull = false → x.muC = 0 ∧ x.qC = 0)
    (hNf : b.comb.isNFull = true → x.aN = 1)
    (hN0 : b.comb.isNFull = false → x.muN = 0 ∧ x.qN = 0)
    (hobjx : objective P x = extObj678AffineInCap P Gmin) :
    basisVec P Gmin b = stateToVec x ∧ gamMaxGroupI P bI < Gmin ∧
      -K678 P / D678 P < objDual P (basisDir P b) := by
    have hH : b.comb.isHpedFull = true := by
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        simp [LinBasis.comb_def, Combination.isHpedFull_def]
    have hb_a : b = .b12a ∨ b = .b10a ∨ b = .b11a ∨ b = .b9 := by
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
    have hb_pair : (bI = .b16a ∧ (b = .b12a ∨ b = .b12b ∨ b = .b12c)) ∨
        (bI = .b14a ∧ (b = .b10a ∨ b = .b10b)) ∨
        (bI = .b15a ∧ (b = .b11a ∨ b = .b11b)) ∨ (bI = .b13 ∧ b = .b9) := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have hqC : x.qC = 0 := by cases hc : b.comb.isCFull with
      | true => exact hxF.qC_full (hCf hc)
      | false => exact (hC0 hc).2
    have hqN : x.qN = 0 := by cases hn : b.comb.isNFull with
      | true => exact hxF.qN_full (hNf hn)
      | false => exact (hN0 hn).2
    have hqif : (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * x.muC +
        (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * x.muN = 0 := by
      cases hc : b.comb.isCFull <;> cases hn : b.comb.isNFull <;>
        simp [hc, hn, hC0, hN0]
    have hHP := hxF.flowHP; rw [flowHPEq_def, ha1, hqC, hqN] at hHP
    have hLP := hxF.flowLP; rw [flowLPEq_def, ha2, ha3] at hLP
    have hFC := hxF.flowC; rw [flowCEq_def, ha2] at hFC
    have hFN := hxF.flowN; rw [flowNEq_def, ha2] at hFN
    have hH1 := hxF.flowH1; rw [flowH1Eq_def, ha1] at hH1
    have hH2C := hxF.flowH2C; rw [flowH2CEq_def, ha2] at hH2C
    have hH2N := hxF.flowH2N; rw [flowH2NEq_def, ha2] at hH2N
    have hH3 := hxF.flowH3; rw [flowH3Eq_def, ha3] at hH3
    have hveq : stateToVec x = basisVec P Gmin b := by
      refine basisVec_unique hP (fun i ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
      · fin_cases i
        · simp only [Fin.zero_eta, combEqLin_0, repoMulVec_vec_0, combEqRhs_0, stateToVec_0,
            stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6]; linarith
        · simp only [Fin.mk_one, combEqLin_1, repoMulVec_vec_1, combEqRhs_1, stateToVec_2,
            stateToVec_4, stateToVec_5, stateToVec_7]; linarith
        · simp only [Fin.reduceFinMk, combEqLin_2, repoMulVec_vec_2, combEqRhs_2, stateToVec_3,
            stateToVec_4, stateToVec_6, stateToVec_7]; linarith
        · simp only [Fin.reduceFinMk, combEqLin_3, repoMulVec_vec_3, combEqRhs_3, stateToVec_1,
            stateToVec_5, stateToVec_6, stateToVec_7]; linarith
        · simp only [Fin.reduceFinMk, combEqLin_4, combEqRhs_4, stateToVec_0, stateToVec_1,
            stateToVec_2, stateToVec_3]; rw [FluidState.totalCap_def] at hcap; linarith
        · simp only [Fin.reduceFinMk, combEqLin_5, combEqRhs_5, hH, ↓reduceIte, stateToVec_0,
            stateToVec_2, stateToVec_3, stateToVec_4]; linarith
        · simp only [Fin.reduceFinMk, combEqLin_6, combEqRhs_6, stateToVec_2, stateToVec_5]
          cases hc : b.comb.isCFull <;> simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hCf hc] at hFC; linear_combination -hFC
        · simp only [Fin.reduceFinMk, combEqLin_7, combEqRhs_7, stateToVec_3, stateToVec_6]
          cases hn : b.comb.isNFull <;> simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hNf hn] at hFN; linear_combination -hFN
      · rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          simp only [LinBasis.row6Coord_def, Option.some.injEq, reduceCtorEq] at hk
        · subst hk; simpa [stateToVec_2] using
            (hC0 (by simp [LinBasis.comb_def, Combination.isCFull_def])).1
        · subst hk; simpa [stateToVec_2] using
            (hC0 (by simp [LinBasis.comb_def, Combination.isCFull_def])).1
      · rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          simp only [LinBasis.row7Coord_def, Option.some.injEq, reduceCtorEq] at hk
        · subst hk; simpa [stateToVec_3] using
            (hN0 (by simp [LinBasis.comb_def, Combination.isNFull_def])).1
        · subst hk; simpa [stateToVec_3] using
            (hN0 (by simp [LinBasis.comb_def, Combination.isNFull_def])).1
    have hcoinc := (groupI_groupII_coinc hP hb_pair).1
    have hdir := aBasis_dir_props hP hb_a
    have hmu1_min : 0 < basisVec P Gmin b 1 := by
      rw [← hveq, stateToVec_1]
      linarith only [hLP, hP.lam3_pos, mul_nonneg hP.b3_nonneg hxF.h_nonneg.2.2.2]
    have hmu1_max : basisVec P (gamMaxGroupI P bI) b 1 = 0 := by
      rw [← hcoinc]
      have hbI : bI = .b16a ∨ bI = .b14a ∨ bI = .b15a ∨ bI = .b13 := by
        rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
      exact (groupI_at_gamMax hP hbI).1
    have hsub1 := basisVec_apply_sub P b (gamMaxGroupI P bI) Gmin 1
    have hGmax_lt : gamMaxGroupI P bI < Gmin := by
      nlinarith only [hdir.1, hmu1_min, hmu1_max, hsub1]
    have hobj_lam_pos : 0 < objDual P (basisVec P P.lam b) := by
      set w := basisVec P P.lam b
      have hew (i : Fin 8) := basisVec_combEqLin hP P.lam b i
      have hw0 := hew 0; rw [combEqLin_0, repoMulVec_vec_0, combEqRhs_0] at hw0
      have hw1 := hew 1; rw [combEqLin_1, repoMulVec_vec_1, combEqRhs_1] at hw1
      have hw2 := hew 2; rw [combEqLin_2, repoMulVec_vec_2, combEqRhs_2] at hw2
      have hw3 := hew 3; rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3] at hw3
      have hw4 := hew 4; rw [combEqLin_4, combEqRhs_4] at hw4
      have hw5 := hew 5; rw [combEqLin_5, combEqRhs_5] at hw5; simp only [hH, ↓reduceIte] at hw5
      have hw6 := hew 6; rw [combEqLin_6, combEqRhs_6] at hw6
      have hw7 := hew 7; rw [combEqLin_7, combEqRhs_7] at hw7
      have hwq : (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * w 2 +
          (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * w 3 = 0 := by
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          simp only [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def,
            Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_zero]
        · have h2z : w 2 = 0 := basisVec_row6_eq_zero hP P.lam (b := .b12a) (k := 2)
            (by rw [LinBasis.row6Coord_def])
          have h3z : w 3 = 0 := basisVec_row7_eq_zero hP P.lam (b := .b12a) (k := 3)
            (by rw [LinBasis.row7Coord_def])
          rw [h2z, h3z]; ring
        · have h2z : w 2 = 0 := basisVec_row6_eq_zero hP P.lam (b := .b10a) (k := 2)
            (by rw [LinBasis.row6Coord_def])
          rw [h2z]; ring
        · have h3z : w 3 = 0 := basisVec_row7_eq_zero hP P.lam (b := .b11a) (k := 3)
            (by rw [LinBasis.row7Coord_def])
          rw [h3z]; ring
      have hR : 0 < P.d34 + P.sig3 := by linarith only [hP.d34_nonneg, hP.sig3_pos]
      have hD1 : 0 < P.sig1 + P.d12 + P.d10 + P.b1 := den1_678_pos hP
      have hw4_eq : w 4 = c1Coeff P * (w 5 + w 6) := by
        rw [c1Coeff_def, div_mul_eq_mul_div, eq_div_iff hD1.ne']; linarith only [hw0, hw5, hwq]
      have hw7_eq : w 7 = -(((P.sig1 + P.d10) * c1Coeff P + P.sig2) / (P.d34 + P.sig3)) *
          (w 5 + w 6) := by
        have hcons : (P.sig1 + P.d10) * w 4 + P.sig2 * (w 5 + w 6) +
            (P.d34 + P.sig3) * w 7 = 0 := by
          have hlam : P.lam = P.lam1 + P.lam2 + P.lam3 := P.lam_def
          linear_combination hw0 + hw1 + hw2 + hw3 - hw4 - hwq - hlam
        rw [hw4_eq] at hcons; field_simp [hR.ne']; linarith only [hcons]
      set D12 := (P.sig1 + P.d10) * c1Coeff P + P.sig2
      have hD12_pos : 0 < D12 := by
        dsimp [D12]
        linarith only [hP.sig2_pos,
          mul_nonneg (by linarith only [hP.sig1_pos, hP.d10_nonneg] : 0 ≤ P.sig1 + P.d10)
            (c1Coeff_nonneg hP)]
      have hcH2 : 0 < (P.d10 + P.s1 * P.sig1) * c1Coeff P + P.s2 * P.sig2 -
          P.s3 * P.sig3 * D12 / (P.d34 + P.sig3) := by
        have hr3 : P.s3 * P.sig3 / (P.d34 + P.sig3) < P.s2 := by
          rw [div_lt_iff₀ hR]
          nlinarith only [hP.s3_lt_s2, hP.sig3_pos, hP.d34_nonneg, hP.s2_pos]
        have h1 : P.s2 * (P.sig1 + P.d10) ≤ P.d10 + P.s1 * P.sig1 := by
          nlinarith only [hP.s2_lt_s1, hP.s1_lt_one, hP.sig1_pos, hP.d10_nonneg]
        have h2 : P.s3 * P.sig3 * D12 / (P.d34 + P.sig3) =
            (P.s3 * P.sig3 / (P.d34 + P.sig3)) * D12 := by ring
        rw [h2]
        nlinarith only [mul_lt_mul_of_pos_right hr3 hD12_pos,
          mul_le_mul_of_nonneg_right h1 (c1Coeff_nonneg hP)]
      have hobj_w : objDual P w = ((P.d10 + P.s1 * P.sig1) * c1Coeff P + P.s2 * P.sig2 -
          P.s3 * P.sig3 * D12 / (P.d34 + P.sig3)) * (w 5 + w 6) := by
        rw [objDual_apply, hw4_eq, hw7_eq]; dsimp [D12]; field_simp [hR.ne']; ring
      have hwS_pos : 0 < w 5 + w 6 := by
        have hD2 : 0 < P.sig2 + P.d23 + P.d21 := by
          linarith only [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
        have hd12c : P.d12 * c1Coeff P ≤ P.d21 := by
          rw [c1Coeff_def, mul_div_assoc', mul_comm P.d12 P.d21, ← mul_div_assoc']
          exact mul_le_of_le_one_right hP.d21_nonneg ((div_le_one hD1).mpr
            (by linarith only [hP.sig1_pos, hP.d10_nonneg, hP.b1_nonneg]))
        have hA9 : 0 < P.sig2 + P.d23 + P.d21 - P.d12 * c1Coeff P +
            P.d32 * D12 / (P.d34 + P.sig3) := by
          have := div_nonneg (mul_nonneg hP.d32_nonneg hD12_pos.le) hR.le
          linarith only [hP.sig2_pos, hP.d23_nonneg, hd12c, this]
        have hsum : (P.sig2 + P.d23 + P.d21 - P.d12 * c1Coeff P +
            P.d32 * D12 / (P.d34 + P.sig3)) * (w 5 + w 6) = P.lam2 - (w 2 + w 3) := by
          have h12 : (P.sig2 + P.d23 + P.d21) * (w 5 + w 6) - P.d12 * w 4 - P.d32 * w 7 =
              P.lam2 - (w 2 + w 3) := by linear_combination hw1 + hw2
          rw [hw4_eq, hw7_eq] at h12; dsimp [D12]; field_simp [hR.ne'] at h12 ⊢; linarith only [h12]
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · have hw2z : w 2 = 0 := basisVec_row6_eq_zero hP P.lam (b := .b12a) (k := 2)
            (by rw [LinBasis.row6Coord_def])
          have hw3z : w 3 = 0 := basisVec_row7_eq_zero hP P.lam (b := .b12a) (k := 3)
            (by rw [LinBasis.row7Coord_def])
          rw [hw2z, hw3z, add_zero, sub_zero] at hsum; nlinarith only [hsum, hP.lam2_pos, hA9]
        · have hw2z : w 2 = 0 := basisVec_row6_eq_zero hP P.lam (b := .b10a) (k := 2)
            (by rw [LinBasis.row6Coord_def])
          simp only [LinBasis.comb_def, Combination.isNFull_def, ↓reduceIte] at hw7
          have h56 : (P.sig2 + P.d23 + P.d21) * (1 - P.pc) * w 5 -
              (P.sig2 + P.d23 + P.d21 + P.b2) * P.pc * w 6 =
              P.lam2 * P.pc * (1 - P.pc) := by
            dsimp only [w] at hw2z ⊢
            linear_combination (1 - P.pc) * (hw1 - hw2z) - P.pc * (hw2 - hw7)
          by_contra hle; push Not at hle
          have hw3_ge : P.lam2 ≤ w 3 := by nlinarith only [hsum, hA9, hw2z, hle]
          have hw6_pos : 0 < w 6 := by
            have : 0 < P.b2 * w 6 := by linarith only [hw7, hw3_ge, mul_pos hP.lam2_pos hP.pc_pos]
            exact pos_of_mul_pos_right this hP.b2_nonneg
          have hw5_neg : w 5 < 0 := by linarith only [hle, hw6_pos]
          have hneg1 : (P.sig2 + P.d23 + P.d21) * (1 - P.pc) * w 5 < 0 :=
            mul_neg_of_pos_of_neg (mul_pos hD2 (sub_pos.mpr hP.pc_lt_one)) hw5_neg
          have hneg2 : 0 < (P.sig2 + P.d23 + P.d21 + P.b2) * P.pc * w 6 :=
            mul_pos (mul_pos (by linarith only [hD2, hP.b2_nonneg]) hP.pc_pos) hw6_pos
          linarith only [h56, hneg1, hneg2,
            mul_pos (mul_pos hP.lam2_pos hP.pc_pos) (sub_pos.mpr hP.pc_lt_one)]
        · have hw3z : w 3 = 0 := basisVec_row7_eq_zero hP P.lam (b := .b11a) (k := 3)
            (by rw [LinBasis.row7Coord_def])
          simp only [LinBasis.comb_def, Combination.isCFull_def, ↓reduceIte] at hw6
          have h56 : (P.sig2 + P.d23 + P.d21) * P.pc * w 6 -
              (P.sig2 + P.d23 + P.d21 + P.b2) * (1 - P.pc) * w 5 =
              P.lam2 * P.pc * (1 - P.pc) := by
            dsimp only [w] at hw3z ⊢
            linear_combination P.pc * (hw2 - hw3z) - (1 - P.pc) * (hw1 - hw6)
          by_contra hle; push Not at hle
          have hw2_ge : P.lam2 ≤ w 2 := by nlinarith only [hsum, hA9, hw3z, hle]
          have hw5_pos : 0 < w 5 := by
            have : 0 < P.b2 * w 5 := by
              linarith only [hw6, hw2_ge, mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one)]
            exact pos_of_mul_pos_right this hP.b2_nonneg
          have hw6_neg : w 6 < 0 := by linarith only [hle, hw5_pos]
          have hneg1 : (P.sig2 + P.d23 + P.d21) * P.pc * w 6 < 0 :=
            mul_neg_of_pos_of_neg (mul_pos hD2 hP.pc_pos) hw6_neg
          have hneg2 : 0 < (P.sig2 + P.d23 + P.d21 + P.b2) * (1 - P.pc) * w 5 :=
            mul_pos (mul_pos (by linarith only [hD2, hP.b2_nonneg]) (sub_pos.mpr hP.pc_lt_one))
              hw5_pos
          linarith only [h56, hneg1, hneg2,
            mul_pos (mul_pos hP.lam2_pos hP.pc_pos) (sub_pos.mpr hP.pc_lt_one)]
      rw [hobj_w]; exact mul_pos hcH2 hwS_pos
    have hobj_sub := objDual_basisVec_sub P b Gmin P.lam
    have hobj_min : objDual P (basisVec P Gmin b) = K678 P / D678 P * (P.lam - Gmin) := by
      rw [← hveq, objDual_stateToVec, hobjx, extObj678AffineInCap_apply]
    have hslope : -K678 P / D678 P < objDual P (basisDir P b) := by
      have hpos : 0 < P.lam - Gmin := sub_pos.mpr hGlt
      have h1 : (P.lam - Gmin) * (-K678 P / D678 P) <
          (P.lam - Gmin) * objDual P (basisDir P b) := by
        rw [← hobj_sub, hobj_min]; ring_nf at hobj_lam_pos ⊢; linarith only [hobj_lam_pos]
      exact lt_of_mul_lt_mul_left h1 hpos.le
    exact ⟨hveq.symm, hGmax_lt, hslope⟩

private lemma basisVec_b9_lam_and_slope {P : HospitalParams} (hP : P.WellPosed) :
    basisVec P P.lam .b9 =
        ![P.lam1, P.lam3, P.lam2 * P.pc, P.lam2 * (1 - P.pc), 0, 0, 0, 0] ∧
      gamMaxGroupI P .b13 < P.lam ∧ -K678 P / D678 P < objDual P (basisDir P .b9) := by
  have hb9 : basisVec P P.lam .b9 =
      ![P.lam1, P.lam3, P.lam2 * P.pc, P.lam2 * (1 - P.pc), 0, 0, 0, 0] := by
    symm; refine basisVec_unique hP (fun i ↦ ?_)
      (fun _ hk ↦ by simp [LinBasis.row6Coord_def] at hk)
      (fun _ hk ↦ by simp [LinBasis.row7Coord_def] at hk)
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combEqLin_0, combEqLin_1, combEqLin_2,
        combEqLin_3, combEqLin_4, combEqLin_5, combEqLin_6, combEqLin_7, combEqRhs_0, combEqRhs_1,
        combEqRhs_2, combEqRhs_3, combEqRhs_4, combEqRhs_5, combEqRhs_6, combEqRhs_7,
        repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2, repoMulVec_vec_3,
        LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, HospitalParams.lam_def] <;> ring
  have h13lt : gamMaxGroupI P .b13 < P.lam :=
    (groupI_at_gamMax hP (.inr (.inr (.inr rfl)))).2.2.2.2.2.2.2.2.2.2.1
  have hslope9 : -K678 P / D678 P < objDual P (basisDir P .b9) := by
    set d := basisDir P .b9
    obtain ⟨h0, h1, h2, h3, h4, h5, _, hC, _, hN⟩ := basisDir_eqs hP .b9
    rw [repoMulVec_vec_0] at h0; rw [repoMulVec_vec_1] at h1
    rw [repoMulVec_vec_2] at h2; rw [repoMulVec_vec_3] at h3
    simp only [LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
      Combination.isNFull_def, ↓reduceIte, zero_mul, add_zero] at h0 h5
    have hC' : d 2 - P.b2 * d 5 = 0 := hC (by rw [LinBasis.comb_def, Combination.isCFull_def])
    have hN' : d 3 - P.b2 * d 6 = 0 := hN (by rw [LinBasis.comb_def, Combination.isNFull_def])
    have hD1 := den1_678_pos hP
    have hd4 : d 4 = c1Coeff P * (d 5 + d 6) := by
      rw [c1Coeff_def, div_mul_eq_mul_div, eq_div_iff hD1.ne']; linarith only [h0, h5]
    have hd7_neg : d 7 < 0 := (aBasis_dir_props hP (.inr (.inr (.inr rfl)))).2.1
    set S := -(d 5 + d 6); set H3 := -d 7
    have hH3_pos : 0 < H3 := by dsimp [H3]; linarith only [hd7_neg]
    have hS_rel : (P.sig2 + P.d23 + P.d21 + P.b2 - P.d12 * c1Coeff P) * S = P.d32 * H3 := by
      dsimp [S, H3]; linear_combination -(h1 + h2 - hC' - hN') - P.d12 * hd4
    have hd12c : P.d12 * c1Coeff P ≤ P.d21 := by
      rw [c1Coeff_def, mul_div_assoc', mul_comm P.d12 P.d21, ← mul_div_assoc']
      exact mul_le_of_le_one_right hP.d21_nonneg ((div_le_one hD1).mpr
        (by linarith only [hP.sig1_pos, hP.d10_nonneg, hP.b1_nonneg]))
    have hS_nn : 0 ≤ S := by
      have hpos : 0 < P.sig2 + P.d23 + P.d21 + P.b2 - P.d12 * c1Coeff P := by
        linarith only [hP.sig2_pos, hP.d23_nonneg, hP.b2_nonneg, hd12c]
      nlinarith only [hS_rel, hpos, mul_nonneg hP.d32_nonneg hH3_pos.le]
    have hc3S_lt : c3Coeff P * S < H3 := by
      have hD3b : 0 < P.d32 + P.d34 + P.sig3 + P.b3 := den3_678_pos hP
      rw [c3Coeff_def, div_mul_eq_mul_div, div_lt_iff₀ hD3b]
      have h1_le : P.d23 * S ≤ P.d32 * H3 := by
        have hgap : 0 ≤ (P.sig2 + P.d21 + P.b2 - P.d12 * c1Coeff P) * S :=
          mul_nonneg (by linarith only [hP.sig2_pos, hP.b2_nonneg, hd12c]) hS_nn
        linarith only [hS_rel, hgap]
      have h2_pos : 0 < (P.d34 + P.sig3 + P.b3) * H3 :=
        mul_pos (by linarith only [hP.d34_nonneg, hP.sig3_pos, hP.b3_nonneg]) hH3_pos
      linarith only [h1_le, h2_pos]
    set A0 := (P.d10 + P.s1 * P.sig1) * c1Coeff P + P.s2 * P.sig2
    set B0 := (P.sig1 + P.d10) * c1Coeff P + P.sig2
    have hcons : B0 * S + (P.d34 + P.sig3) * H3 = 1 := by
      dsimp [B0, S, H3]
      linear_combination -(h0 + h1 + h2 + h3 - h4) + (P.sig1 + P.d10) * hd4
    have hobj : objDual P d = -(A0 * S + P.s3 * P.sig3 * H3) := by
      rw [objDual_apply, hd4]; dsimp [A0, S, H3]; ring
    have hB0_pos : 0 < B0 := by
      dsimp [B0]
      linarith only [hP.sig2_pos, mul_nonneg (by linarith only [hP.sig1_pos, hP.d10_nonneg] :
        0 ≤ P.sig1 + P.d10) (c1Coeff_nonneg hP)]
    have hAB_pos : 0 < A0 * (P.d34 + P.sig3) - B0 * (P.s3 * P.sig3) := by
      have hA_ge : P.s2 * B0 ≤ A0 := by
        dsimp [A0, B0]
        nlinarith only [mul_nonneg (by nlinarith only [hP.d10_nonneg, hP.sig1_pos, hP.s2_lt_s1,
          hP.s1_lt_one] : 0 ≤ P.d10 + P.s1 * P.sig1 - P.s2 * (P.sig1 + P.d10)) (c1Coeff_nonneg hP)]
      have hs32 : P.s3 * P.sig3 < P.s2 * (P.d34 + P.sig3) := by
        nlinarith only [hP.s3_lt_s2, hP.s2_pos, hP.sig3_pos, hP.d34_nonneg]
      nlinarith only [hA_ge, hs32, hB0_pos, hP.d34_nonneg, hP.sig3_pos]
    have hnum : 0 < D678 P * objDual P d + K678 P := by
      have hid : D678 P * objDual P d + K678 P =
          (H3 - c3Coeff P * S) * (A0 * (P.d34 + P.sig3) - B0 * (P.s3 * P.sig3)) := by
        have hK : K678 P = A0 + P.s3 * P.sig3 * c3Coeff P := K678_def P
        have hD : D678 P = B0 + (P.d34 + P.sig3) * c3Coeff P := D678_def P
        rw [hobj, hK, hD]
        linear_combination -(A0 + P.s3 * P.sig3 * c3Coeff P) * hcons
      rw [hid]; exact mul_pos (sub_pos.mpr hc3S_lt) hAB_pos
    rw [div_lt_iff₀ (D678_pos hP)]
    linarith only [hnum]
  exact ⟨hb9, h13lt, hslope9⟩

/-- Coincidence of `b12a, b10a, b11a` with `extPt8, extPt6, extPt7` at `gamMin8, gamMin6, gamMin7`,
plus `b9` at `P.lam`, exact `aE3` thresholds, and strict slope inequality `slope(ext678) < slope`.
-/
lemma aBasis_ext_and_domains {P : HospitalParams} (hP : P.WellPosed) :
    (basisVec P (gamMin8 P) .b12a = stateToVec (extPt8 P (gamMin8 P)) ∧
      gamMaxGroupI P .b16a < gamMin8 P ∧ -K678 P / D678 P < objDual P (basisDir P .b12a)) ∧
    (basisVec P (gamMin6 P) .b10a = stateToVec (extPt6 P (gamMin6 P)) ∧
      gamMaxGroupI P .b14a < gamMin6 P ∧ -K678 P / D678 P < objDual P (basisDir P .b10a)) ∧
    (basisVec P (gamMin7 P) .b11a = stateToVec (extPt7 P (gamMin7 P)) ∧
      gamMaxGroupI P .b15a < gamMin7 P ∧ -K678 P / D678 P < objDual P (basisDir P .b11a)) ∧
    (basisVec P P.lam .b9 =
        ![P.lam1, P.lam3, P.lam2 * P.pc, P.lam2 * (1 - P.pc), 0, 0, 0, 0] ∧
      gamMaxGroupI P .b13 < P.lam ∧ -K678 P / D678 P < objDual P (basisDir P .b9)) := by
  have h8lt : gamMin8 P < P.lam := (gamMin8_lt_gamMin6 hP).trans (gamMin6_lt_lam hP)
  have h6lt : gamMin6 P < P.lam := gamMin6_lt_lam hP
  have h7lt : gamMin7 P < P.lam := gamMin7_lt_lam hP
  have hA8 : 0 < D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P := by
    linarith [D678_pos hP, mul_nonneg hP.b1_nonneg (c1Coeff_nonneg hP),
      mul_nonneg hP.b3_nonneg (c3Coeff_nonneg hP)]
  have hA6 : 0 < D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P +
      P.b2 * (1 - P.pc) * rho678 P := by
    have := mul_nonneg (mul_nonneg hP.b2_nonneg (sub_pos.mpr hP.pc_lt_one).le) (rho678_nonneg hP)
    linarith
  have hA7 : 0 < D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * P.pc * rho678 P := by
    have := mul_nonneg (mul_nonneg hP.b2_nonneg hP.pc_pos.le) (rho678_nonneg hP)
    linarith
  have h8 := aBasis_ext_aux hP .b12a .b16a (gamMin8 P) (extPt8 P (gamMin8 P)) (.inl ⟨rfl, rfl⟩) h8lt
    ((isFeasibleIn_extPt8_iff hP (gamMin8 P)).mpr ⟨le_rfl, h8lt⟩).1 (by rw [extPt8_def])
    (by
      rw [extPt8_def]; dsimp only; rw [gamMin8_def, Wrem678_def]
      have hD := (D678_pos hP).ne'
      have hH : (P.lam - (P.lam - D678 P * P.lam2 /
          (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P))) / D678 P =
          P.lam2 / (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P) := by
        field_simp [hD, hA8.ne']; ring
      rw [hH]
      set H8 := P.lam2 / (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P)
      have hden : 0 < P.lam2 + P.b2 * H8 :=
        add_pos_of_pos_of_nonneg hP.lam2_pos
          (mul_nonneg hP.b2_nonneg (div_nonneg hP.lam2_pos.le hA8.le))
      have hnum : (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2) * H8 =
          P.lam2 + P.b2 * H8 := by
        dsimp [H8]; field_simp [hA8.ne']
      rw [hnum, div_self hden.ne', sub_self])
    (by rw [extPt8_def]) (extPt8_totalCap_eq P _)
    (by simp [LinBasis.comb_def, Combination.isCFull_def])
    (fun _ ↦ by rw [extPt8_def]; exact ⟨rfl, rfl⟩)
    (by simp [LinBasis.comb_def, Combination.isNFull_def])
    (fun _ ↦ by rw [extPt8_def]; exact ⟨rfl, rfl⟩)
    (by rw [extPt8_obj_eq hP, extObj678AffineInCap_apply])
  have h6 := aBasis_ext_aux hP .b10a .b14a (gamMin6 P) (extPt6 P (gamMin6 P))
    (.inr (.inl ⟨rfl, rfl⟩)) h6lt
    ((isFeasibleIn_extPt6_iff hP (gamMin6 P)).mpr ⟨le_rfl, h6lt⟩).1 (by rw [extPt6_def])
    (by
      rw [extPt6_def]; dsimp only; rw [gamMin6_def, Wrem678_def]
      have hD := (D678_pos hP).ne'
      have hH : (P.lam - (P.lam - D678 P * (P.lam2 * P.pc) /
          (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * (1 - P.pc) * rho678 P))) /
          D678 P = P.lam2 * P.pc /
          (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * (1 - P.pc) * rho678 P) := by
        field_simp [hD, hA6.ne']; ring
      rw [hH]
      set H6 := P.lam2 * P.pc /
        (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * (1 - P.pc) * rho678 P)
      have hH6_nn : 0 ≤ H6 := div_nonneg (mul_nonneg hP.lam2_pos.le hP.pc_pos.le) hA6.le
      have h1r : 0 ≤ 1 - (1 - P.pc) * rho678 P := by
        have := mul_le_mul_of_nonneg_right (by linarith [hP.pc_pos] : 1 - P.pc ≤ 1)
          (rho678_nonneg hP)
        linarith [rho678_lt_one hP]
      have hden : 0 < P.pc * P.lam2 + P.b2 * (H6 - (1 - P.pc) * rho678 P * H6) := by
        have : 0 ≤ P.b2 * (H6 - (1 - P.pc) * rho678 P * H6) := by
          have : H6 - (1 - P.pc) * rho678 P * H6 = (1 - (1 - P.pc) * rho678 P) * H6 := by ring
          rw [this]; exact mul_nonneg hP.b2_nonneg (mul_nonneg h1r hH6_nn)
        linarith [mul_pos hP.pc_pos hP.lam2_pos]
      have hnum : (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2) * H6 =
          P.pc * P.lam2 + P.b2 * (H6 - (1 - P.pc) * rho678 P * H6) := by
        dsimp [H6]; field_simp [hA6.ne']; ring
      rw [hnum, div_self hden.ne', sub_self])
    (by rw [extPt6_def]) (extPt6_totalCap_eq P _)
    (by simp [LinBasis.comb_def, Combination.isCFull_def])
    (fun _ ↦ by rw [extPt6_def]; exact ⟨rfl, rfl⟩)
    (fun _ ↦ by rw [extPt6_def]) (by simp [LinBasis.comb_def, Combination.isNFull_def])
    (by rw [extPt6_obj_eq hP, extObj678AffineInCap_apply])
  have h7 := aBasis_ext_aux hP .b11a .b15a (gamMin7 P) (extPt7 P (gamMin7 P))
    (.inr (.inr ⟨rfl, rfl⟩)) h7lt
    ((isFeasibleIn_extPt7_iff hP (gamMin7 P)).mpr ⟨le_rfl, h7lt⟩).1 (by rw [extPt7_def])
    (by
      rw [extPt7_def]; dsimp only; rw [gamMin7_def, Wrem678_def]
      have hD := (D678_pos hP).ne'
      have hH : (P.lam - (P.lam - D678 P * (P.lam2 * (1 - P.pc)) /
          (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * P.pc * rho678 P))) / D678 P =
          P.lam2 * (1 - P.pc) /
          (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * P.pc * rho678 P) := by
        field_simp [hD, hA7.ne']; ring
      rw [hH]
      set H7 := P.lam2 * (1 - P.pc) /
        (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2 * P.pc * rho678 P)
      have hH7_nn : 0 ≤ H7 :=
        div_nonneg (mul_nonneg hP.lam2_pos.le (sub_pos.mpr hP.pc_lt_one).le) hA7.le
      have h1r : 0 ≤ 1 - P.pc * rho678 P := by
        have := mul_le_mul_of_nonneg_right hP.pc_lt_one.le (rho678_nonneg hP)
        linarith [rho678_lt_one hP]
      have hden : 0 < (1 - P.pc) * P.lam2 + P.b2 * (H7 - P.pc * rho678 P * H7) := by
        have : 0 ≤ P.b2 * (H7 - P.pc * rho678 P * H7) := by
          have : H7 - P.pc * rho678 P * H7 = (1 - P.pc * rho678 P) * H7 := by ring
          rw [this]; exact mul_nonneg hP.b2_nonneg (mul_nonneg h1r hH7_nn)
        linarith [mul_pos (sub_pos.mpr hP.pc_lt_one) hP.lam2_pos]
      have hnum : (D678 P + P.b1 * c1Coeff P + P.b3 * c3Coeff P + P.b2) * H7 =
          (1 - P.pc) * P.lam2 + P.b2 * (H7 - P.pc * rho678 P * H7) := by
        dsimp [H7]; field_simp [hA7.ne']; ring
      rw [hnum, div_self hden.ne', sub_self])
    (by rw [extPt7_def]) (extPt7_totalCap_eq P _) (fun _ ↦ by rw [extPt7_def])
    (by simp [LinBasis.comb_def, Combination.isCFull_def])
    (by simp [LinBasis.comb_def, Combination.isNFull_def])
    (fun _ ↦ by rw [extPt7_def]; exact ⟨rfl, rfl⟩)
    (by rw [extPt7_obj_eq hP, extObj678AffineInCap_apply])
  exact ⟨h8, h6, h7, basisVec_b9_lam_and_slope hP⟩

/-- Universal slope bounds and congested-clinic monotonicity for `b ∈ {b12b, b12c, b10b, b11b}`:
both `-K678 P / D678 P ≤ objDual P (basisDir P b)` and `-kappaVec P 0 < objDual P (basisDir P b)`,
and `basisDir P b` has strictly positive congested-clinic derivative. -/
lemma bcBasis_dir_props {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis}
    (hb : b = .b12b ∨ b = .b12c ∨ b = .b10b ∨ b = .b11b) :
    -K678 P / D678 P ≤ objDual P (basisDir P b) ∧
      -kappaVec P 0 < objDual P (basisDir P b) ∧
      ((b = .b12b ∨ b = .b10b) → 0 < basisDir P b 2) ∧
      ((b = .b12c ∨ b = .b11b) → 0 < basisDir P b 3) := by
  set d := basisDir P b
  obtain ⟨h0, h1, h2, h3, h4, h5, hr6, hC, hr7, hN⟩ := basisDir_eqs hP b
  have hH : b.comb.isHpedFull = true := by
    rcases hb with rfl | rfl | rfl | rfl <;> simp [LinBasis.comb_def, Combination.isHpedFull_def]
  have hd1 : d 1 = 0 := by
    rcases hb with rfl | rfl | rfl | rfl
    · exact hr6 1 (by rw [LinBasis.row6Coord_def])
    · exact hr6 1 (by rw [LinBasis.row6Coord_def])
    · exact hr6 1 (by rw [LinBasis.row6Coord_def])
    · exact hr7 1 (by rw [LinBasis.row7Coord_def])
  have htau_eq : P.tauN = P.tauC := by rw [HospitalParams.tauN_def, HospitalParams.tauC_def]
  rw [repoMulVec_vec_0] at h0; rw [repoMulVec_vec_1] at h1
  rw [repoMulVec_vec_2] at h2; rw [repoMulVec_vec_3] at h3
  simp only [hH, ↓reduceIte] at h5
  have hD1 := den1_678_pos hP
  have hD3 : 0 < P.d32 + P.d34 + P.sig3 := by linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos]
  have hd4 : d 4 = c1Coeff P * (d 5 + d 6) := by
    rw [c1Coeff_def, div_mul_eq_mul_div, eq_div_iff hD1.ne']; linarith [h0, h5]
  have hd7 : d 7 = P.d23 / (P.d32 + P.d34 + P.sig3) * (d 5 + d 6) := by
    rw [div_mul_eq_mul_div, eq_div_iff hD3.ne']; linarith [h3, hd1]
  set Deff := (P.sig1 + P.d10) * c1Coeff P + P.sig2 +
    (P.d34 + P.sig3) * P.d23 / (P.d32 + P.d34 + P.sig3)
  set Keff := (P.d10 + P.s1 * P.sig1) * c1Coeff P + P.s2 * P.sig2 +
    P.s3 * P.sig3 * P.d23 / (P.d32 + P.d34 + P.sig3)
  set Blin := (1 + P.tauC * P.d21) * Deff + P.tauC * P.d21 * P.b1 * c1Coeff P
  have := hP.sig1_pos; have := hP.sig2_pos; have := hP.sig3_pos; have := hP.s1_lt_one
  have := hP.s2_lt_s1; have := hP.s3_lt_s2; have := hP.s3_pos; have := hP.s2_pos; have := hP.s1_pos
  have := hP.d10_nonneg; have := hP.d21_nonneg; have := hP.d23_nonneg; have := hP.d32_nonneg
  have := hP.d34_nonneg; have := hP.b1_nonneg; have := hP.b2_nonneg; have := hP.b3_nonneg
  have := hP.tauC_pos; have := c1Coeff_nonneg hP; have := c3Coeff_nonneg hP
  have hDeff : 0 < Deff := by dsimp [Deff]; positivity
  have hKeff : 0 < Keff := by dsimp [Keff]; positivity
  have hBlin : 0 < Blin := by dsimp [Blin]; positivity
  have hobj_d : objDual P d = Keff * (d 5 + d 6) := by
    rw [objDual_apply, hd4, hd7]; dsimp [Keff]; ring
  have hcons_eq : Deff * (d 5 + d 6) = -1 + P.tauC * P.d21 *
      ((if b.comb.isCFull then 0 else d 2) + (if b.comb.isNFull then 0 else d 3)) := by
    have hc : (P.sig1 + P.d10) * d 4 + P.sig2 * (d 5 + d 6) + (P.d34 + P.sig3) * d 7 =
        -1 + ((if b.comb.isCFull then 0 else P.tauC * P.d21) * d 2 +
          (if b.comb.isNFull then 0 else P.tauN * P.d21) * d 3) := by
      cases hcf : b.comb.isCFull <;> cases hnf : b.comb.isNFull <;>
        simp only [hcf, hnf, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_zero]
          at h0 ⊢ <;> linarith [h0, h1, h2, h3, h4]
    rw [hd4, hd7, htau_eq] at hc
    cases hcf : b.comb.isCFull <;> cases hnf : b.comb.isNFull <;>
      simp only [hcf, hnf, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_zero] at hc ⊢ <;>
      (dsimp [Deff]; field_simp [hD3.ne'] at hc ⊢; linarith)
  have hcap_eq : (1 + P.tauC * P.d21) *
      ((if b.comb.isCFull then 0 else d 2) + (if b.comb.isNFull then 0 else d 3)) =
      1 - P.b1 * c1Coeff P * (d 5 + d 6) -
        ((if b.comb.isCFull then d 2 else 0) + (if b.comb.isNFull then d 3 else 0)) := by
    have h5' : d 0 + (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * d 2 +
        (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * d 3 - P.b1 * d 4 = 0 := h5
    rw [hd4, htau_eq] at h5'
    cases hcf : b.comb.isCFull <;> cases hnf : b.comb.isNFull <;>
      simp only [hcf, hnf, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_zero]
        at h5' ⊢ <;> linarith [h4, h5', hd1]
  have hBlin_eq : Blin * (d 5 + d 6) = -1 -
      P.tauC * P.d21 *
        ((if b.comb.isCFull then d 2 else 0) + (if b.comb.isNFull then d 3 else 0)) := by
    dsimp [Blin]; linear_combination (1 + P.tauC * P.d21) * hcons_eq + P.tauC * P.d21 * hcap_eq
  have hfull_rel : ∃ C : ℝ, 0 ≤ C ∧
      (if b.comb.isCFull then d 2 else 0) + (if b.comb.isNFull then d 3 else 0) =
        C * (d 5 + d 6) := by
    have hD2b : 0 < P.sig2 + P.d23 + P.d21 + P.b2 := by linarith
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨0, le_rfl,
        by simp [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def]⟩
    · exact ⟨0, le_rfl,
        by simp [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def]⟩
    · have hd3 : d 3 = P.b2 * d 6 := by
        linarith [hN (by rw [LinBasis.comb_def, Combination.isNFull_def])]
      have hd6 : d 6 = (1 - P.pc) *
          (P.d12 * c1Coeff P + P.d32 * P.d23 / (P.d32 + P.d34 + P.sig3)) /
          (P.sig2 + P.d23 + P.d21 + P.b2) * (d 5 + d 6) := by
        dsimp only [d] at hd3 hd4 hd7 ⊢
        rw [hd4, hd7] at h2; rw [div_mul_eq_mul_div, eq_div_iff hD2b.ne']
        linear_combination h2 - hd3
      refine ⟨P.b2 * ((1 - P.pc) *
          (P.d12 * c1Coeff P + P.d32 * P.d23 / (P.d32 + P.d34 + P.sig3)) /
          (P.sig2 + P.d23 + P.d21 + P.b2)), ?_, ?_⟩
      · have := sub_pos.mpr hP.pc_lt_one; have := hP.d12_nonneg; positivity
      · simp only [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def,
          Bool.false_eq_true, ↓reduceIte, zero_add]
        conv_lhs => rw [hd3, hd6]
        ring
    · have hd2 : d 2 = P.b2 * d 5 := by
        linarith [hC (by rw [LinBasis.comb_def, Combination.isCFull_def])]
      have hd5 : d 5 = P.pc *
          (P.d12 * c1Coeff P + P.d32 * P.d23 / (P.d32 + P.d34 + P.sig3)) /
          (P.sig2 + P.d23 + P.d21 + P.b2) * (d 5 + d 6) := by
        dsimp only [d] at hd2 hd4 hd7 ⊢
        rw [hd4, hd7] at h1; rw [div_mul_eq_mul_div, eq_div_iff hD2b.ne']
        linear_combination h1 - hd2
      refine ⟨P.b2 * (P.pc * (P.d12 * c1Coeff P + P.d32 * P.d23 / (P.d32 + P.d34 + P.sig3)) /
          (P.sig2 + P.d23 + P.d21 + P.b2)), ?_, ?_⟩
      · have := hP.pc_pos; have := hP.d12_nonneg; positivity
      · simp only [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def,
          Bool.false_eq_true, ↓reduceIte, add_zero]
        conv_lhs => rw [hd2, hd5]
        ring
  obtain ⟨C, hC_nn, hC_eq⟩ := hfull_rel
  have hS_eq : (Blin + P.tauC * P.d21 * C) * (d 5 + d 6) = -1 := by
    linear_combination hBlin_eq - P.tauC * P.d21 * hC_eq
  have hdenS : 0 < Blin + P.tauC * P.d21 * C := by positivity
  have hS_neg : d 5 + d 6 < 0 := by nlinarith only [hS_eq, hdenS]
  have hS_ge : -1 / Blin ≤ d 5 + d 6 := by
    rw [div_le_iff₀ hBlin]
    have hmul : P.tauC * P.d21 * C * (d 5 + d 6) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hS_neg.le
    linarith only [hS_eq, hmul]
  have hKeff_Deff : Keff / Deff ≤ K678 P / D678 P := by
    rw [div_le_div_iff₀ hDeff (D678_pos hP)]
    set A0 := (P.d10 + P.s1 * P.sig1) * c1Coeff P + P.s2 * P.sig2
    set B0 := (P.sig1 + P.d10) * c1Coeff P + P.sig2
    have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
    have hu_ge : c3Coeff P ≤ P.d23 / (P.d32 + P.d34 + P.sig3) := by
      rw [c3Coeff_def]; exact div_le_div_of_nonneg_left hP.d23_nonneg hD3 (by linarith)
    have hA_ge : P.s2 * B0 ≤ A0 := by
      dsimp [A0, B0]
      nlinarith only [mul_nonneg (by nlinarith only [hP.d10_nonneg, hP.sig1_pos, hP.s2_lt_s1,
        hP.s1_lt_one] : 0 ≤ P.d10 + P.s1 * P.sig1 - P.s2 * (P.sig1 + P.d10)) (c1Coeff_nonneg hP)]
    have hcross : 0 ≤ (P.d23 / (P.d32 + P.d34 + P.sig3) - c3Coeff P) *
        (A0 * (P.d34 + P.sig3) - B0 * (P.s3 * P.sig3)) := by
      refine mul_nonneg (sub_nonneg.mpr hu_ge) ?_
      have hs32 : P.s3 * P.sig3 ≤ P.s2 * (P.d34 + P.sig3) := by
        nlinarith only [hP.s3_lt_s2, hP.s2_pos, hP.sig3_pos, hP.d34_nonneg]
      have : B0 * (P.s3 * P.sig3) ≤ P.s2 * B0 * (P.d34 + P.sig3) := by
        nlinarith only [hB0_pos, hs32]
      nlinarith only [hA_ge, this, hP.d34_nonneg, hP.sig3_pos]
    have hid : K678 P * Deff - Keff * D678 P =
        (P.d23 / (P.d32 + P.d34 + P.sig3) - c3Coeff P) *
          (A0 * (P.d34 + P.sig3) - B0 * (P.s3 * P.sig3)) := by
      rw [K678_def, D678_def]; dsimp [Deff, Keff, A0, B0]; ring
    linarith only [hcross, hid]
  have hKeff_lt_k0 : Keff / Deff < kappaVec P 0 := by
    have hk_eq : (repoMatrixFree P)ᵀ *ᵥ kappaVec P = costWeights P := by
      have hd : IsUnit (repoMatrixFree P)ᵀ.det := by
        rw [Matrix.det_transpose]; exact repoMatrixFree_isUnit_det hP
      rw [kappaVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
    have hkrow (i : Fin 4) := congrFun hk_eq i
    have hk0 := hkrow 0; have hk1 := hkrow 1; have hk3 := hkrow 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply,
      repoMatrixFree_def, Matrix.of_apply, costWeights_zero, costWeights_one,
      costWeights_three] at hk0 hk1 hk3
    rw [kappaVec_one_eq_two hP] at hk0 hk1 hk3
    obtain ⟨_, _, hk20, _⟩ := kappaVec_ordering hP
    have hd12c : P.d12 * c1Coeff P ≤ P.d21 := by
      rw [c1Coeff_def, mul_div_assoc', mul_comm P.d12 P.d21, ← mul_div_assoc']
      exact mul_le_of_le_one_right hP.d21_nonneg ((div_le_one hD1).mpr
        (by linarith only [hP.sig1_pos, hP.d10_nonneg, hP.b1_nonneg]))
    set c3e := P.d23 / (P.d32 + P.d34 + P.sig3)
    have hc3e_nn : 0 ≤ c3e := div_nonneg hP.d23_nonneg hD3.le
    have hc3e_mul : (P.d32 + P.d34 + P.sig3) * c3e = P.d23 := mul_div_cancel₀ _ hD3.ne'
    have hid : kappaVec P 0 * Deff - Keff =
        (P.sig2 + P.d21 - P.d12 * c1Coeff P + (P.d34 + P.sig3) * c3e) *
          (kappaVec P 0 - kappaVec P 2) := by
      have hDe : Deff = (P.sig1 + P.d10) * c1Coeff P + P.sig2 + (P.d34 + P.sig3) * c3e := by
        dsimp [Deff, c3e]; ring
      have hKe : Keff = (P.d10 + P.s1 * P.sig1) * c1Coeff P + P.s2 * P.sig2 +
          P.s3 * P.sig3 * c3e := by dsimp [Keff, c3e]; ring
      rw [hDe, hKe]
      linear_combination c1Coeff P * hk0 + hk1 + c3e * hk3 +
        (kappaVec P 2 - kappaVec P 3) * hc3e_mul
    have hfac : 0 < P.sig2 + P.d21 - P.d12 * c1Coeff P + (P.d34 + P.sig3) * c3e := by
      have hterm : 0 ≤ (P.d34 + P.sig3) * c3e :=
        mul_nonneg (by linarith only [hP.d34_nonneg, hP.sig3_pos]) hc3e_nn
      linarith only [hP.sig2_pos, hd12c, hterm]
    have hpos : 0 < (P.sig2 + P.d21 - P.d12 * c1Coeff P + (P.d34 + P.sig3) * c3e) *
        (kappaVec P 0 - kappaVec P 2) := mul_pos hfac (sub_pos.mpr hk20)
    exact (div_lt_iff₀ hDeff).mpr (by linarith only [hid, hpos])
  have hBlin_ge : Deff ≤ Blin := by
    dsimp [Blin]
    have : 0 ≤ P.tauC * P.d21 * Deff + P.tauC * P.d21 * P.b1 * c1Coeff P := by positivity
    linarith only [this]
  have h1s : -(Keff / Blin) ≤ objDual P d := by
    rw [hobj_d]
    have := mul_le_mul_of_nonneg_left hS_ge hKeff.le
    linarith only [this, show Keff * (-1 / Blin) = -(Keff / Blin) by ring]
  have h2s : -(Keff / Deff) ≤ -(Keff / Blin) := by
    rw [neg_le_neg_iff, div_le_div_iff₀ hBlin hDeff]
    nlinarith only [hBlin_ge, hKeff]
  have hslope : -K678 P / D678 P ≤ objDual P d := by
    rw [neg_div]; linarith only [h1s, h2s, hKeff_Deff]
  have hslope_k0 : -kappaVec P 0 < objDual P d := by
    linarith only [h1s, h2s, hKeff_lt_k0]
  have hcong_pos : 0 <
      (if b.comb.isCFull then 0 else d 2) + (if b.comb.isNFull then 0 else d 3) := by
    have h1 : 1 ≤ (1 + P.tauC * P.d21) *
        ((if b.comb.isCFull then 0 else d 2) + (if b.comb.isNFull then 0 else d 3)) := by
      rw [hcap_eq, hC_eq]
      have hmul : (P.b1 * c1Coeff P + C) * (d 5 + d 6) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hS_neg.le
      linarith only [hmul]
    nlinarith only [h1, mul_nonneg hP.tauC_pos.le hP.d21_nonneg]
  refine ⟨hslope, hslope_k0, fun h2b ↦ ?_, fun h3b ↦ ?_⟩
  · rcases h2b with rfl | rfl
    · have hd3 : d 3 = 0 := hr7 3 (by rw [LinBasis.row7Coord_def])
      simpa [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def, hd3]
        using hcong_pos
    · simpa [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def] using hcong_pos
  · rcases h3b with rfl | rfl
    · have hd2 : d 2 = 0 := hr7 2 (by rw [LinBasis.row7Coord_def])
      simpa [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def, hd2]
        using hcong_pos
    · simpa [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def] using hcong_pos

/-- Explicit feasibility of `b10b` in `.c10` on `[gamMax14, gamMax13)` and `b11b` in `.c11` on
`[gamMax15, gamMax13)`. -/
lemma b10b_b11b_feasible_on_interval {P : HospitalParams} (hP : P.WellPosed)
    (hpc : 1 / 2 < P.pc) {Gam : ℝ} :
    (gamMaxGroupI P .b14a ≤ Gam → Gam < gamMaxGroupI P .b13 →
      Combination.IsFeasibleIn P Gam .c10 (basisState P Gam .b10b)) ∧
    (gamMaxGroupI P .b15a ≤ Gam → Gam < gamMaxGroupI P .b13 →
      Combination.IsFeasibleIn P Gam .c11 (basisState P Gam .b11b)) := by
  obtain ⟨_, _, h14_15, h15_13, _⟩ := gamMaxGroupI_ordering hP hpc
  have h13 := groupI_at_gamMax hP (.inr (.inr (.inr rfl)))
  have htauN_pos : 0 < P.tauN := by
    rw [HospitalParams.tauN_def, ← HospitalParams.tauC_def]; exact hP.tauC_pos
  set G13 := gamMaxGroupI P .b13; set u := basisVec P G13 .b13
  have huEq (i : Fin 8) := basisVec_combEqLin hP G13 .b13 i
  have hu0 := huEq 0; rw [combEqLin_0, repoMulVec_vec_0, combEqRhs_0] at hu0
  have hu1 := huEq 1; rw [combEqLin_1, repoMulVec_vec_1, combEqRhs_1] at hu1
  have hu2 := huEq 2; rw [combEqLin_2, repoMulVec_vec_2, combEqRhs_2] at hu2
  have hu3 := huEq 3; rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3] at hu3
  have hu4 := huEq 4; rw [combEqLin_4, combEqRhs_4] at hu4
  have hu6 := huEq 6; rw [combEqLin_6, combEqRhs_6] at hu6
  have hu7 := huEq 7; rw [combEqLin_7, combEqRhs_7] at hu7
  simp only [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def, ↓reduceIte]
    at hu0 hu6 hu7
  constructor
  · intro hlo hhi
    set G' := G13 + P.tauC * P.d21 * u 2
    have hG13_le : G13 ≤ G' := by
      dsimp [G']
      linarith [mul_nonneg (mul_nonneg hP.tauC_pos.le hP.d21_nonneg) h13.2.2.2.2.2.2.2.1]
    let u' : Fin 8 → ℝ := ![u 0 + P.tauC * P.d21 * u 2, 0, u 2, u 3, u 4, u 5, u 6, u 7]
    have hu'_eq : u' = basisVec P G' .b10b := basisVec_unique hP (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combEqLin_0, combEqLin_1, combEqLin_2,
          combEqLin_3, combEqLin_4, combEqLin_5, combEqLin_6, combEqLin_7, combEqRhs_0,
          combEqRhs_1, combEqRhs_2, combEqRhs_3, combEqRhs_4, combEqRhs_5, combEqRhs_6,
          combEqRhs_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2, repoMulVec_vec_3,
          LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte, u', G',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        linarith [hu0, hu1, hu2, hu3, hu4, hu6, hu7, h13.1, h13.2.1])
      (fun k hk ↦ by
        simp only [LinBasis.row6Coord_def, Option.some.injEq] at hk; subst hk; rfl)
      (fun _ hk ↦ by simp [LinBasis.row7Coord_def] at hk)
    have hG'_dom : G' ∈ basisDomain P .b10b := by
      rw [mem_basisDomain_iff, ← hu'_eq]
      refine ⟨by linarith [h13.2.2.2.2.2.2.2.2.2.1], fun i ↦ ?_, fun k ↦ ?_⟩
      · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, u',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · linarith [h13.2.2.2.2.2.2.1,
            mul_nonneg (mul_nonneg hP.tauC_pos.le hP.d21_nonneg) h13.2.2.2.2.2.2.2.1]
        · exact le_rfl
        · exact h13.2.2.2.2.2.2.2.1
        · exact h13.2.2.2.2.2.2.2.2.1
        · exact h13.2.2.1
        · exact h13.2.2.2.1
        · exact h13.2.2.2.2.1
        · exact h13.2.2.2.2.2.1.le
      · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0,
          combSlackRhs_0, combSlackLin_1, combSlackRhs_1, combSlackLin_2, combSlackRhs_2,
          LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte, u',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          linarith [hP.lam3_pos, mul_nonneg hP.b3_nonneg h13.2.2.2.2.2.1.le, hu6]
    have h14_coinc := groupI_groupII_coinc hP (.inr (.inl ⟨rfl, .inr rfl⟩))
    have hG14_lt : gamMaxGroupI P .b14a < G' := lt_of_lt_of_le (h14_15.trans h15_13) hG13_le
    set t : ℝ := (Gam - gamMaxGroupI P .b14a) / (G' - gamMaxGroupI P .b14a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hG14_lt).le
    have ht1 : t < 1 := (div_lt_one (sub_pos.mpr hG14_lt)).mpr (by linarith)
    have hcomb : Gam = (1 - t) * gamMaxGroupI P .b14a + t * G' := by
      dsimp [t]; field_simp [(sub_pos.mpr hG14_lt).ne']; ring
    have hGam_dom : Gam ∈ basisDomain P .b10b := by
      rw [hcomb]
      exact convex_basisDomain P .b10b h14_coinc.2 hG'_dom (sub_pos.mpr ht1).le ht0 (by ring)
    rw [mem_basisDomain_iff] at hGam_dom hG'_dom
    have hcb10 : LinBasis.b10b.comb = .c10 := by rw [LinBasis.comb_def]
    have hpoly : basisVec P Gam .b10b ∈ combPolytope P Gam .c10 := by
      refine mem_combPolytope_iff.mpr ⟨hcb10 ▸ basisVec_combEqLin hP Gam .b10b, hGam_dom.2.1,
        fun k ↦ ?_⟩
      fin_cases k
      · simp only [Fin.zero_eta, combSlackLin_0, combSlackRhs_0, Combination.isHpedFull_def,
          ↓reduceIte]
        have hv1 : basisVec P Gam .b10b 1 = 0 :=
          basisVec_row6_eq_zero hP Gam (b := .b10b) (k := 1) (by rw [LinBasis.row6Coord_def])
        linarith [hv1, hP.lam3_pos, mul_nonneg hP.b3_nonneg (hGam_dom.2.1 7)]
      · simp only [Fin.mk_one]
        have haff : basisVec P Gam .b10b =
            (1 - t) • basisVec P (gamMaxGroupI P .b14a) .b10b + t • basisVec P G' .b10b := by
          rw [hcomb]; exact basisVec_combo P .b10b (by ring) (gamMaxGroupI P .b14a) G'
        rw [haff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hs_lo : combSlackRhs P .c10 1 <
            combSlackLin P .c10 1 (basisVec P (gamMaxGroupI P .b14a) .b10b) := by
          rw [← h14_coinc.1]
          have hv2z : basisVec P (gamMaxGroupI P .b14a) .b14a 2 = 0 :=
            basisVec_row6_eq_zero hP (gamMaxGroupI P .b14a) (b := .b14a) (k := 2)
              (by rw [LinBasis.row6Coord_def])
          have h14 := groupI_at_gamMax hP (.inr (.inl rfl))
          simp only [combSlackLin_1, combSlackRhs_1, Combination.isCFull_def, Bool.false_eq_true,
            ↓reduceIte, hv2z]
          linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg h14.2.2.2.1]
        have hs_hi : combSlackRhs P .c10 1 ≤ combSlackLin P .c10 1 (basisVec P G' .b10b) := by
          simpa [hcb10] using hG'_dom.2.2 1
        nlinarith only [sub_pos.mpr ht1, ht0, hs_lo, hs_hi]
      · simp [combSlackLin_2, combSlackRhs_2, Combination.isNFull_def]
    have hfeas := (vecToState_isFeasibleIn hP (by simp [Combination.isLinComb_iff]) hpoly).1
    simpa [basisState_def, LinBasis.comb_def] using hfeas
  · intro hlo hhi
    set G' := G13 + P.tauN * P.d21 * u 3
    have hG13_le : G13 ≤ G' := by
      dsimp [G']
      linarith [mul_nonneg (mul_nonneg htauN_pos.le hP.d21_nonneg) h13.2.2.2.2.2.2.2.2.1]
    let u' : Fin 8 → ℝ := ![u 0 + P.tauN * P.d21 * u 3, 0, u 2, u 3, u 4, u 5, u 6, u 7]
    have hu'_eq : u' = basisVec P G' .b11b := basisVec_unique hP (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combEqLin_0, combEqLin_1, combEqLin_2,
          combEqLin_3, combEqLin_4, combEqLin_5, combEqLin_6, combEqLin_7, combEqRhs_0,
          combEqRhs_1, combEqRhs_2, combEqRhs_3, combEqRhs_4, combEqRhs_5, combEqRhs_6,
          combEqRhs_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2, repoMulVec_vec_3,
          LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte, u', G',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        linarith [hu0, hu1, hu2, hu3, hu4, hu6, hu7, h13.1, h13.2.1])
      (fun _ hk ↦ by simp [LinBasis.row6Coord_def] at hk)
      (fun k hk ↦ by
        simp only [LinBasis.row7Coord_def, Option.some.injEq] at hk; subst hk; rfl)
    have hG'_dom : G' ∈ basisDomain P .b11b := by
      rw [mem_basisDomain_iff, ← hu'_eq]
      refine ⟨by linarith [h13.2.2.2.2.2.2.2.2.2.1], fun i ↦ ?_, fun k ↦ ?_⟩
      · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, u',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · linarith [h13.2.2.2.2.2.2.1,
            mul_nonneg (mul_nonneg htauN_pos.le hP.d21_nonneg) h13.2.2.2.2.2.2.2.2.1]
        · exact le_rfl
        · exact h13.2.2.2.2.2.2.2.1
        · exact h13.2.2.2.2.2.2.2.2.1
        · exact h13.2.2.1
        · exact h13.2.2.2.1
        · exact h13.2.2.2.2.1
        · exact h13.2.2.2.2.2.1.le
      · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0,
          combSlackRhs_0, combSlackLin_1, combSlackRhs_1, combSlackLin_2, combSlackRhs_2,
          LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte, u',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          linarith [hP.lam3_pos, mul_nonneg hP.b3_nonneg h13.2.2.2.2.2.1.le, hu7]
    have h15_coinc := groupI_groupII_coinc hP (.inr (.inr (.inl ⟨rfl, .inr rfl⟩)))
    have hG15_lt : gamMaxGroupI P .b15a < G' := lt_of_lt_of_le h15_13 hG13_le
    set t : ℝ := (Gam - gamMaxGroupI P .b15a) / (G' - gamMaxGroupI P .b15a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hG15_lt).le
    have ht1 : t < 1 := (div_lt_one (sub_pos.mpr hG15_lt)).mpr (by linarith)
    have hcomb : Gam = (1 - t) * gamMaxGroupI P .b15a + t * G' := by
      dsimp [t]; field_simp [(sub_pos.mpr hG15_lt).ne']; ring
    have hGam_dom : Gam ∈ basisDomain P .b11b := by
      rw [hcomb]
      exact convex_basisDomain P .b11b h15_coinc.2 hG'_dom (sub_pos.mpr ht1).le ht0 (by ring)
    rw [mem_basisDomain_iff] at hGam_dom hG'_dom
    have hcb11 : LinBasis.b11b.comb = .c11 := by rw [LinBasis.comb_def]
    have hpoly : basisVec P Gam .b11b ∈ combPolytope P Gam .c11 := by
      refine mem_combPolytope_iff.mpr ⟨hcb11 ▸ basisVec_combEqLin hP Gam .b11b, hGam_dom.2.1,
        fun k ↦ ?_⟩
      fin_cases k
      · simp only [Fin.zero_eta, combSlackLin_0, combSlackRhs_0, Combination.isHpedFull_def,
          ↓reduceIte]
        have hv1 : basisVec P Gam .b11b 1 = 0 :=
          basisVec_row7_eq_zero hP Gam (b := .b11b) (k := 1) (by rw [LinBasis.row7Coord_def])
        linarith [hv1, hP.lam3_pos, mul_nonneg hP.b3_nonneg (hGam_dom.2.1 7)]
      · simp [combSlackLin_1, combSlackRhs_1, Combination.isCFull_def]
      · simp only [Fin.reduceFinMk]
        have haff : basisVec P Gam .b11b =
            (1 - t) • basisVec P (gamMaxGroupI P .b15a) .b11b + t • basisVec P G' .b11b := by
          rw [hcomb]; exact basisVec_combo P .b11b (by ring) (gamMaxGroupI P .b15a) G'
        rw [haff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hs_lo : combSlackRhs P .c11 2 <
            combSlackLin P .c11 2 (basisVec P (gamMaxGroupI P .b15a) .b11b) := by
          rw [← h15_coinc.1]
          have hv3z : basisVec P (gamMaxGroupI P .b15a) .b15a 3 = 0 :=
            basisVec_row7_eq_zero hP (gamMaxGroupI P .b15a) (b := .b15a) (k := 3)
              (by rw [LinBasis.row7Coord_def])
          have h15 := groupI_at_gamMax hP (.inr (.inr (.inl rfl)))
          simp only [combSlackLin_2, combSlackRhs_2, Combination.isNFull_def, Bool.false_eq_true,
            ↓reduceIte, hv3z]
          linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
            mul_nonneg hP.b2_nonneg h15.2.2.2.2.1]
        have hs_hi : combSlackRhs P .c11 2 ≤ combSlackLin P .c11 2 (basisVec P G' .b11b) := by
          simpa [hcb11] using hG'_dom.2.2 2
        nlinarith only [sub_pos.mpr ht1, ht0, hs_lo, hs_hi]
    have hfeas := (vecToState_isFeasibleIn hP (by simp [Combination.isLinComb_iff]) hpoly).1
    simpa [basisState_def, LinBasis.comb_def] using hfeas

/-- Every vector in `combClosedPolytope P Gam c` maps via `vecToState` to a relaxed-feasible
`FluidState`. -/
lemma vecToState_isRelaxedFeasible_of_closed {P : HospitalParams} (hP : P.WellPosed)
    {Gam : ℝ} {c : Combination} {v : Fin 8 → ℝ} (hv : v ∈ combClosedPolytope P Gam c) :
    IsRelaxedFeasible P Gam (vecToState P c v) := by
  have htauN : 0 < P.tauN := by
    rw [HospitalParams.tauN_def, ← HospitalParams.tauC_def]; exact hP.tauC_pos
  rw [mem_combClosedPolytope_iff] at hv; rcases hv with ⟨heq, hnn, hsl⟩
  set x := vecToState P c v
  have h0 := heq 0; rw [combEqLin_0, repoMulVec_vec_0, combEqRhs_0] at h0
  have h1 := heq 1; rw [combEqLin_1, repoMulVec_vec_1, combEqRhs_1] at h1
  have h2 := heq 2; rw [combEqLin_2, repoMulVec_vec_2, combEqRhs_2] at h2
  have h3 := heq 3; rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3] at h3
  have h4 := heq 4; have h5 := heq 5; have h6 := heq 6; have h7 := heq 7
  rw [combEqLin_4, combEqRhs_4] at h4; rw [combEqLin_5, combEqRhs_5] at h5
  rw [combEqLin_6, combEqRhs_6] at h6; rw [combEqLin_7, combEqRhs_7] at h7
  have hs0 := hsl 0; have hs1 := hsl 1; have hs2 := hsl 2
  rw [combSlackLin_0, combSlackRhs_0] at hs0
  rw [combSlackLin_1, combSlackRhs_1] at hs1; rw [combSlackLin_2, combSlackRhs_2] at hs2
  have hqC_nn : 0 ≤ x.qC := by
    rw [vecToState_qC]; split_ifs <;> [exact le_rfl; exact mul_nonneg (hnn 2) hP.tauC_pos.le]
  have hqN_nn : 0 ≤ x.qN := by
    rw [vecToState_qN]; split_ifs <;> [exact le_rfl; exact mul_nonneg (hnn 3) htauN.le]
  have hden1 : 0 < P.lam1 + P.b1 * v 4 + (x.qC + x.qN) * P.d21 := by
    linarith [hP.lam1_pos, mul_nonneg hP.b1_nonneg (hnn 4),
      mul_nonneg (add_nonneg hqC_nn hqN_nn) hP.d21_nonneg]
  have hden2C : 0 < P.lam2 * P.pc + P.b2 * v 5 := by
    linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg (hnn 5)]
  have hden2N : 0 < P.lam2 * (1 - P.pc) + P.b2 * v 6 := by
    linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one), mul_nonneg hP.b2_nonneg (hnn 6)]
  have hden3 : 0 < P.lam3 + P.b3 * v 7 := by
    linarith [hP.lam3_pos, mul_nonneg hP.b3_nonneg (hnn 7)]
  have haE1 : 0 ≤ x.aE1 ∧ x.aE1 ≤ 1 := by
    rw [vecToState_aE1]; cases h : c.isHpedFull
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨div_nonneg (hnn 0) hden1.le, (div_le_one hden1).mpr ?_⟩
      dsimp only [x]
      cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
        simp only [vecToState_qC, vecToState_qN, h, hcf, hnf, Bool.false_eq_true,
          ↓reduceIte] at hs0 ⊢ <;> linarith
    · simp
  have haE3 : 0 ≤ x.aE3 ∧ x.aE3 ≤ 1 := by
    rw [vecToState_aE3]; cases h : c.isHpedFull <;>
      [simp; (simp only [↓reduceIte]; exact ⟨div_nonneg (hnn 1) hden3.le,
        (div_le_one hden3).mpr (by simp only [h, ↓reduceIte] at hs0; linarith)⟩)]
  have haC : 0 ≤ x.aC ∧ x.aC ≤ 1 := by
    rw [vecToState_aC]; cases h : c.isCFull
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨div_nonneg (hnn 2) hden2C.le,
        (div_le_one hden2C).mpr (by simp only [h, Bool.false_eq_true, ↓reduceIte] at hs1; linarith)⟩
    · simp
  have haN : 0 ≤ x.aN ∧ x.aN ≤ 1 := by
    rw [vecToState_aN]; cases h : c.isNFull
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨div_nonneg (hnn 3) hden2N.le,
        (div_le_one hden2N).mpr (by simp only [h, Bool.false_eq_true, ↓reduceIte] at hs2; linarith)⟩
    · simp
  have hv1z : c.isHpedFull = false → v 1 = 0 := fun h ↦ by
    simp only [h, Bool.false_eq_true, ↓reduceIte] at h5; exact h5
  have hflowHP : flowHPEq P x := by
    rw [flowHPEq_def, vecToState_aE1, vecToState_h1, vecToState_muE1]; cases hhf : c.isHpedFull
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [mul_div_cancel₀ _ hden1.ne', sub_self]
    · simp only [↓reduceIte, mul_one, x, vecToState_qC, vecToState_qN]
      cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
        simp only [hhf, hcf, hnf, Bool.false_eq_true, ↓reduceIte] at h5 ⊢ <;> linarith
  have hflowLP : flowLPEq P x := by
    rw [flowLPEq_def, vecToState_aE2, vecToState_aE3, vecToState_h3, vecToState_muE23]
    cases hhf : c.isHpedFull <;>
      [simp [hv1z hhf]; (simp only [↓reduceIte]; rw [mul_div_cancel₀ _ hden3.ne']; ring)]
  have hflowC : flowCEq P x := by
    rw [flowCEq_def, vecToState_aE2, vecToState_aC, vecToState_h2C, vecToState_muC]
    cases hcf : c.isCFull
    · have hd : P.p * P.lam2 * P.pc + P.p * P.b2 * v 5 + ((1 - P.p) * P.lam2 * P.pc +
          (1 - P.p) * P.b2 * v 5) * (1 - 0) = P.lam2 * P.pc + P.b2 * v 5 := by ring
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hd, div_mul_cancel₀ _ hden2C.ne', sub_self]
    · simp only [hcf, ↓reduceIte] at h6 ⊢; linarith
  have hflowN : flowNEq P x := by
    rw [flowNEq_def, vecToState_aE2, vecToState_aN, vecToState_h2N, vecToState_muN]
    cases hnf : c.isNFull
    · have hd : P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * v 6 + ((1 - P.p) * P.lam2 * (1 - P.pc) +
          (1 - P.p) * P.b2 * v 6) * (1 - 0) = P.lam2 * (1 - P.pc) + P.b2 * v 6 := by ring
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hd, div_mul_cancel₀ _ hden2N.ne', sub_self]
    · simp only [hnf, ↓reduceIte] at h7 ⊢; linarith
  exact
    { aE1_mem := haE1, aE2_mem := by simp [x], aE3_mem := haE3, aC_mem := haC, aN_mem := haN,
      aE_order := ⟨by rw [vecToState_aE2]; exact haE3.1, by
        cases h : c.isHpedFull <;> [rw [vecToState_aE3, h]; rw [vecToState_aE1, h]] <;>
          simp [haE1.1, haE3.2]⟩,
      prio := ⟨by cases h : c.isHpedFull <;> simp [x, vecToState_aE1, vecToState_aE3, h],
        by cases h : c.isHpedFull <;> simp [x, vecToState_aE1, h, hv1z],
        by simp [x, vecToState_aE2]⟩,
      mu_nonneg := ⟨by simp [x, hnn 0], by simp [x, hnn 1], by simp [x, hnn 2], by simp [x, hnn 3]⟩,
      q_nonneg := ⟨by rw [vecToState_qE1]; split_ifs <;>
          [exact le_rfl; exact mul_nonneg (hnn 0) hP.tauE1_pos.le],
        by rw [vecToState_qE23]; split_ifs <;>
          [exact mul_nonneg (hnn 1) hP.tauE3_pos.le; exact le_rfl], hqC_nn, hqN_nn⟩,
      h_nonneg := ⟨by simp [x, hnn 4], by simp [x, hnn 5], by simp [x, hnn 6], by simp [x, hnn 7]⟩,
      flows := ⟨hflowHP, hflowLP, hflowC, hflowN,
        by rw [flowH1Eq_def, vecToState_h1, vecToState_h2C, vecToState_h2N]
           rw [flowHPEq_def, vecToState_h1, vecToState_muE1] at hflowHP
           simp only [x, vecToState_qC, vecToState_qN] at hflowHP ⊢
           cases hcf : c.isCFull <;> cases hnf : c.isNFull <;>
             simp only [hcf, hnf, Bool.false_eq_true, ↓reduceIte] at h0 hflowHP ⊢ <;> linarith,
        by rw [flowH2CEq_def, vecToState_aE2, vecToState_h1, vecToState_h2C, vecToState_h3]
           rw [flowCEq_def, vecToState_aE2, vecToState_h2C, vecToState_muC] at hflowC; linarith,
        by rw [flowH2NEq_def, vecToState_aE2, vecToState_h1, vecToState_h2N, vecToState_h3]
           rw [flowNEq_def, vecToState_aE2, vecToState_h2N, vecToState_muN] at hflowN; linarith,
        by rw [flowH3Eq_def, vecToState_h2C, vecToState_h2N, vecToState_h3]
           rw [flowLPEq_def, vecToState_aE2, vecToState_h3, vecToState_muE23] at hflowLP; linarith⟩,
      q_le := ⟨by rw [vecToState_qE1, vecToState_muE1]; split_ifs <;>
          [exact mul_nonneg (hnn 0) hP.tauE1_pos.le; exact le_rfl],
        by rw [vecToState_qE23, vecToState_muE23]; split_ifs <;>
          [exact le_rfl; exact mul_nonneg (hnn 1) hP.tauE3_pos.le],
        by rw [vecToState_qC, vecToState_muC]; split_ifs <;>
          [exact mul_nonneg (hnn 2) hP.tauC_pos.le; exact le_rfl],
        by rw [vecToState_qN, vecToState_muN]; split_ifs <;>
          [exact mul_nonneg (hnn 3) htauN.le; exact le_rfl]⟩,
      inds := ⟨by cases h : c.isHpedFull <;> simp [x, vecToState_aE1, vecToState_qE1, h],
        by cases h : c.isHpedFull <;> simp [x, vecToState_qE1, h, hv1z],
        by simp [x, vecToState_aE2],
        by cases h : c.isHpedFull <;> simp [x, vecToState_aE3, vecToState_qE23, h],
        by cases h : c.isCFull <;> simp [x, vecToState_aC, vecToState_qC, h],
        by cases h : c.isNFull <;> simp [x, vecToState_aN, vecToState_qN, h]⟩,
      cap_le := by rw [FluidState.totalCap_def]; simpa [x] using h4.le }

/-- Whenever `Gam ∈ basisDomain P b`, the basis vector objective upper-bounds `globalOptObj`. -/
lemma globalOptObj_le_basisVec {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {b : LinBasis} (hdom : Gam ∈ basisDomain P b) :
    globalOptObj P Gam ≤ objDual P (basisVec P Gam b) := by
  rw [mem_basisDomain_iff] at hdom
  have hcl : basisVec P Gam b ∈ combClosedPolytope P Gam b.comb :=
    mem_combClosedPolytope_iff.mpr ⟨basisVec_combEqLin hP Gam b, hdom.2.1, hdom.2.2⟩
  obtain ⟨z, hzF, _, _, _, _, _, hzle⟩ :=
    (vecToState_isRelaxedFeasible_of_closed hP hcl).exists_isFeasible_le hP
  exact (globalOptObj_le_of_isFeasible hP hzF).trans
    (hzle.trans_eq (objDual_vecToState P b.comb (basisVec P Gam b)).symm)

end

end Papers.arxiv_2207_05016
