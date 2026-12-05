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

public import Papers.arxiv_2207_05016.PreferenceOrderSlopes

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preference Order of Combinations (`arXiv:2207.05016`, Theorem `thm: preference order`)

Establishes the complete monotonic preference order of optimal congestion combinations as hospital
capacity `Gam` increases, for both Covid-majority (`P(covid) > 1/2`) and Non-Covid-majority
(`P(covid) < 1/2`) regimes, under the tie-breaking rule of Footnote 3.

## Main Results

* `exists_isPrefOptimalComb`: existence of a Footnote-3 preference-optimal combination at every
  `0 ≤ Gam`.
* `thm_preference_order_covid`: monotonicity of `prefRankCovid` when `1/2 < P.pc`.
* `thm_preference_order_nonCovid`: monotonicity of `prefRankNonCovid` when `P.pc < 1/2` (via
  exact Covid/Non-Covid clinic-swap symmetry).
* `thm_preference_order`: combined statement of Theorem `thm: preference order` (`tab: preforder`).

## Source correspondence

Corresponds to `arxivsubmission.tex` (`arXiv:2207.05016v1`),
Section 4.3 (`sec: preferenceorder`, `thm: preference order`, `tab: preforder`, Footnote 3).
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix Set

/-! ### 1. Existence of Preference-Optimal Combinations -/

private def allCombinations : Finset Combination :=
  {.c1, .c2, .c3, .c4, .c5, .c6, .c7, .c8, .c9, .c10, .c11, .c12, .c13, .c14, .c15, .c16}

private lemma mem_allCombinations (c : Combination) : c ∈ allCombinations := by
  cases c <;> simp [allCombinations]

/-- Every nonnegative capacity admits a highest-ranked optimal combination under any preference
order `rank`. -/
theorem exists_isPrefOptimalComb {P : HospitalParams} (hP : P.WellPosed) (rank : Combination → ℕ)
    {Gam : ℝ} (hGam : 0 ≤ Gam) : ∃ c : Combination, IsPrefOptimalComb rank P Gam c := by
  classical
  obtain ⟨_, _, c0, hc0F, hc0O⟩ := isFeasibleIn_mem_extremeSet hP hGam
  let S : Finset Combination := allCombinations.filter (IsOptimalComb P Gam)
  have hne : S.Nonempty := ⟨c0, Finset.mem_filter.mpr
    ⟨mem_allCombinations c0, (isOptimalComb_iff ..).mpr ⟨_, hc0F, hc0O⟩⟩⟩
  obtain ⟨c, hcS, hcmax⟩ := S.exists_max_image rank hne
  exact ⟨c, (isPrefOptimalComb_iff ..).mpr ⟨(Finset.mem_filter.mp hcS).2, fun c' hc' ↦
    hcmax c' (Finset.mem_filter.mpr ⟨mem_allCombinations c', hc'⟩)⟩⟩

/-! ### 2. Basis-Domain Lower Bounds and Feasibility Intervals -/

private lemma prefRankCovid_lt_of_strict_slack {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {c c' : Combination} (hc : c.IsLinComb) {v : Fin 8 → ℝ}
    (hv : v ∈ combClosedPolytope P Gam c)
    (hnsl : ¬ ∀ k : Fin 3, combSlackRhs P c k < combSlackLin P c k v)
    {x' : FluidState} (hx'F : c'.IsFeasibleIn P Gam x')
    (ha1 : x'.aE1 = (vecToState P c v).aE1)
    (ha3 : x'.aE3 = (vecToState P c v).aE3) (haC : x'.aC = (vecToState P c v).aC)
    (haN : x'.aN = (vecToState P c v).aN) : prefRankCovid c < prefRankCovid c' := by
  have hnot15 : ¬ (c' = .c1 ∨ c' = .c2 ∨ c' = .c3 ∨ c' = .c4 ∨ c' = .c5) := fun h15 ↦
    not_isFeasibleIn_one_to_five_of_lt_lam hP hlt h15 x' hx'F
  rw [mem_combClosedPolytope_iff] at hv
  push Not at hnsl; obtain ⟨k, hk⟩ := hnsl
  have heq_k : combSlackLin P c k v = combSlackRhs P c k := le_antisymm hk (hv.2.2 k)
  have hrel := vecToState_isRelaxedFeasible_of_closed hP (mem_combClosedPolytope_iff.mpr hv)
  have hqC_nn : 0 ≤ (vecToState P c v).qC := hrel.q_nonneg.2.2.1
  have hqN_nn : 0 ≤ (vecToState P c v).qN := hrel.q_nonneg.2.2.2
  have hden1 :
      0 < P.lam1 + P.b1 * v 4 + ((vecToState P c v).qC + (vecToState P c v).qN) * P.d21 := by
    linarith [hP.lam1_pos, mul_nonneg hP.b1_nonneg (hv.2.1 4),
      mul_nonneg (add_nonneg hqC_nn hqN_nn) hP.d21_nonneg]
  have hden2C : 0 < P.lam2 * P.pc + P.b2 * v 5 := by
    linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg (hv.2.1 5)]
  have hden2N : 0 < P.lam2 * (1 - P.pc) + P.b2 * v 6 := by
    linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one), mul_nonneg hP.b2_nonneg (hv.2.1 6)]
  have hden3 : 0 < P.lam3 + P.b3 * v 7 := by
    linarith [hP.lam3_pos, mul_nonneg hP.b3_nonneg (hv.2.1 7)]
  have hit : (c.isHpedFull = true → x'.aE1 = 1) ∧ (c.isCFull = true → x'.aC = 1) ∧
      (c.isNFull = true → x'.aN = 1) :=
    ⟨fun h ↦ by rw [ha1, vecToState_aE1, h]; rfl, fun h ↦ by rw [haC, vecToState_aC, h]; rfl,
     fun h ↦ by rw [haN, vecToState_aN, h]; rfl⟩
  have hnew : (c.isHpedFull = false ∧ x'.aE1 = 1) ∨ (c.isHpedFull = true ∧ x'.aE3 = 1) ∨
      (c.isCFull = false ∧ x'.aC = 1) ∨ (c.isNFull = false ∧ x'.aN = 1) := by
    fin_cases k
    · simp only [Fin.zero_eta, combSlackLin_0, combSlackRhs_0] at heq_k
      cases hhp : c.isHpedFull
      · left; refine ⟨rfl, ?_⟩
        rw [ha1, vecToState_aE1, hhp]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [div_eq_one_iff_eq hden1.ne', vecToState_qC, vecToState_qN]
        simp only [hhp, Bool.false_eq_true, ↓reduceIte] at heq_k
        cases hcF : c.isCFull <;> cases hnF : c.isNFull <;>
          simp only [hcF, hnF, Bool.false_eq_true, ↓reduceIte] at heq_k ⊢ <;> linarith
      · right; left; refine ⟨rfl, ?_⟩
        rw [ha3, vecToState_aE3, hhp]; simp only [↓reduceIte, div_eq_one_iff_eq hden3.ne']
        simp only [hhp, ↓reduceIte] at heq_k; linarith
    · simp only [Fin.mk_one, combSlackLin_1, combSlackRhs_1] at heq_k
      cases hcF : c.isCFull
      · right; right; left; refine ⟨rfl, ?_⟩
        rw [haC, vecToState_aC, hcF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [div_eq_one_iff_eq hden2C.ne']; simp only [hcF, Bool.false_eq_true, ↓reduceIte] at heq_k
        linarith
      · simp [hcF] at heq_k
    · simp only [Fin.reduceFinMk, combSlackLin_2, combSlackRhs_2] at heq_k
      cases hnF : c.isNFull
      · right; right; right; refine ⟨rfl, ?_⟩
        rw [haN, vecToState_aN, hnF]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [div_eq_one_iff_eq hden2N.ne']; simp only [hnF, Bool.false_eq_true, ↓reduceIte] at heq_k
        linarith
      · simp [hnF] at heq_k
  have hin := hx'F.2; rw [Combination.inComb_def] at hin
  rcases hnew with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    cases c <;> simp [Combination.isLinComb_iff, Combination.isHpedFull_def,
      Combination.isCFull_def, Combination.isNFull_def] at hc hit h0 <;>
    cases c' <;> simp [prefRankCovid_def] at hnot15 hin ⊢ <;> linarith

private lemma opt_linComb_basis {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {c : Combination} (hc : c.IsLinComb)
    (hopt : IsPrefOptimalComb prefRankCovid P Gam c) :
    ∃ b : LinBasis, b.comb = c ∧ Gam ∈ basisDomain P b ∧
      objDual P (basisVec P Gam b) = globalOptObj P Gam := by
  rw [isPrefOptimalComb_iff] at hopt
  obtain ⟨x, hxF, hxO⟩ := (isOptimalComb_iff ..).mp hopt.1
  have hmem : stateToVec x ∈ combClosedPolytope P Gam c :=
    combPolytope_subset_closed P Gam c
      (stateToVec_mem_combPolytope hP hc hxF (hxO.totalCap_eq_of_lt_lam hP hlt))
  obtain ⟨v, hv_ext, hv_min⟩ := exists_min_extremePoint_objective hP ⟨_, hmem⟩
  have hv_cl : v ∈ combClosedPolytope P Gam c := extremePoints_subset hv_ext
  have hsl : ∀ k : Fin 3, combSlackRhs P c k < combSlackLin P c k v := by
    by_contra hnsl
    obtain ⟨x', hx'F, ha1, _, ha3, haC, haN, hobj'⟩ :=
      (vecToState_isRelaxedFeasible_of_closed hP hv_cl).exists_isFeasible_le hP
    obtain ⟨c', hc'F⟩ := Combination.exhaustive hx'F
    have hopt' : IsOptimalComb P Gam c' := (isOptimalComb_iff ..).mpr ⟨x', hc'F, hx'F, fun z hz ↦
      (hobj'.trans ((objDual_vecToState P c v).symm ▸
        ((hv_min (stateToVec x) hmem).trans_eq (objDual_stateToVec P x)))).trans (hxO.2 z hz)⟩
    have hrk := prefRankCovid_lt_of_strict_slack hP hlt hc hv_cl hnsl hc'F ha1 ha3 haC haN
    linarith [hopt.2 c' hopt']
  obtain ⟨b, hb_mem, rfl⟩ := mem_extremePoints_eq_basisVec hP hc hv_ext hsl
  have hbc : b.comb = c := LinBasis.mem_ofComb_iff.mp hb_mem
  have hdom : Gam ∈ basisDomain P b := by
    rw [mem_basisDomain_iff, hbc]
    exact ⟨by linarith [hxF.1.cap_le, hxF.1.mu_nonneg.1, hxF.1.mu_nonneg.2.1,
        hxF.1.mu_nonneg.2.2.1, hxF.1.mu_nonneg.2.2.2, FluidState.totalCap_def x],
      (mem_combClosedPolytope_iff.mp hv_cl).2.1, (mem_combClosedPolytope_iff.mp hv_cl).2.2⟩
  have hle : objDual P (basisVec P Gam b) ≤ globalOptObj P Gam := by
    rw [globalOptObj_eq_objective_of_isOptimal hxO, ← objDual_stateToVec P x]
    exact hv_min (stateToVec x) hmem
  exact ⟨b, hbc, hdom, le_antisymm hle (globalOptObj_le_basisVec hP hdom)⟩

private lemma groupI_feasible_of_mu0_nonneg {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis}
    (hb : b = .b16a ∨ b = .b14a ∨ b = .b15a ∨ b = .b13) {Gam : ℝ}
    (hGam : Gam < gamMaxGroupI P b) (h0 : 0 ≤ basisVec P Gam b 0) :
    Combination.IsFeasibleIn P Gam b.comb (basisState P Gam b) := by
  obtain ⟨hd1, hd4, hd5, hd6, hd7, _, _, _⟩ := groupI_dir_props hP hb
  obtain ⟨hv1m, _, hv4m, hv5m, hv6m, hv7m, _, _, _, _, _, _⟩ := groupI_at_gamMax hP hb
  set G := gamMaxGroupI P b; set v := basisVec P Gam b
  have hsub (i : Fin 8) := basisVec_apply_sub P b G Gam i
  have hv1 : v 1 = 0 := by have h1 := hsub 1; rw [hd1, hv1m] at h1; dsimp [v]; linarith
  have hv4 : 0 ≤ v 4 := by nlinarith only [hsub 4, hd4, hv4m, hGam]
  have hv5 : 0 ≤ v 5 := by nlinarith only [hsub 5, hd5, hv5m, hGam]
  have hv6 : 0 ≤ v 6 := by nlinarith only [hsub 6, hd6, hv6m, hGam]
  have hv7 : 0 < v 7 := by nlinarith only [hsub 7, hd7, hv7m, hGam]
  have he6 := basisVec_combEqLin hP Gam b 6; rw [combEqLin_6, combEqRhs_6] at he6
  have he7 := basisVec_combEqLin hP Gam b 7; rw [combEqLin_7, combEqRhs_7] at he7
  have hv2 : 0 ≤ v 2 := by
    rcases hb with rfl | rfl | rfl | rfl
    · exact (basisVec_row6_eq_zero hP Gam (b := .b16a) (k := 2) (by rw [LinBasis.row6Coord_def])).ge
    · exact (basisVec_row6_eq_zero hP Gam (b := .b14a) (k := 2) (by rw [LinBasis.row6Coord_def])).ge
    · simp only [LinBasis.comb_def, Combination.isCFull_def, ↓reduceIte] at he6
      linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hv5]
    · simp only [LinBasis.comb_def, Combination.isCFull_def, ↓reduceIte] at he6
      linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hv5]
  have hv3 : 0 ≤ v 3 := by
    rcases hb with rfl | rfl | rfl | rfl
    · exact (basisVec_row7_eq_zero hP Gam (b := .b16a) (k := 3) (by rw [LinBasis.row7Coord_def])).ge
    · simp only [LinBasis.comb_def, Combination.isNFull_def, ↓reduceIte] at he7
      linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one), mul_nonneg hP.b2_nonneg hv6]
    · exact (basisVec_row7_eq_zero hP Gam (b := .b15a) (k := 3) (by rw [LinBasis.row7Coord_def])).ge
    · simp only [LinBasis.comb_def, Combination.isNFull_def, ↓reduceIte] at he7
      linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one), mul_nonneg hP.b2_nonneg hv6]
  have hpoly : v ∈ combPolytope P Gam b.comb := by
    refine mem_combPolytope_iff.mpr ⟨basisVec_combEqLin hP Gam b, fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i
      · exact h0
      · exact hv1.ge
      · exact hv2
      · exact hv3
      · exact hv4
      · exact hv5
      · exact hv6
      · exact hv7.le
    · fin_cases k
      · obtain ⟨hs, hsl⟩ := groupI_aE1_slack_eq hP hb Gam
        have hpos : 0 < P.lam1 + P.b1 * v 4 - v 0 := by nlinarith only [hs, hsl, hGam]
        rcases hb with rfl | rfl | rfl | rfl <;>
          simp only [Fin.zero_eta, combSlackLin_0, combSlackRhs_0, LinBasis.comb_def,
            Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
            Bool.false_eq_true, ↓reduceIte]
        · have hz2 : v 2 = 0 := basisVec_row6_eq_zero hP Gam (b := .b16a) (k := 2)
            (by rw [LinBasis.row6Coord_def])
          have hz3 : v 3 = 0 := basisVec_row7_eq_zero hP Gam (b := .b16a) (k := 3)
            (by rw [LinBasis.row7Coord_def])
          rw [hz2, hz3]; linarith
        · have hz2 : v 2 = 0 := basisVec_row6_eq_zero hP Gam (b := .b14a) (k := 2)
            (by rw [LinBasis.row6Coord_def])
          rw [hz2]; linarith
        · have hz3 : v 3 = 0 := basisVec_row7_eq_zero hP Gam (b := .b15a) (k := 3)
            (by rw [LinBasis.row7Coord_def])
          rw [hz3]; linarith
        · linarith
      · rcases hb with rfl | rfl | rfl | rfl <;>
          simp only [Fin.mk_one, combSlackLin_1, combSlackRhs_1, LinBasis.comb_def,
            Combination.isCFull_def, Bool.false_eq_true, ↓reduceIte]
        · have hz2 : v 2 = 0 := basisVec_row6_eq_zero hP Gam (b := .b16a) (k := 2)
            (by rw [LinBasis.row6Coord_def])
          linarith [hz2, mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hv5]
        · have hz2 : v 2 = 0 := basisVec_row6_eq_zero hP Gam (b := .b14a) (k := 2)
            (by rw [LinBasis.row6Coord_def])
          linarith [hz2, mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hv5]
        · norm_num
        · norm_num
      · rcases hb with rfl | rfl | rfl | rfl <;>
          simp only [Fin.reduceFinMk, combSlackLin_2, combSlackRhs_2, LinBasis.comb_def,
            Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte]
        · have hz3 : v 3 = 0 := basisVec_row7_eq_zero hP Gam (b := .b16a) (k := 3)
            (by rw [LinBasis.row7Coord_def])
          linarith [hz3, mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
            mul_nonneg hP.b2_nonneg hv6]
        · norm_num
        · have hz3 : v 3 = 0 := basisVec_row7_eq_zero hP Gam (b := .b15a) (k := 3)
            (by rw [LinBasis.row7Coord_def])
          linarith [hz3, mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
            mul_nonneg hP.b2_nonneg hv6]
        · norm_num
  have hfeas := (vecToState_isFeasibleIn hP b.comb_isLinComb hpoly).1
  simpa [basisState_def] using hfeas

private lemma aBasis_feasible_on_interval {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} :
    (gamMaxGroupI P .b16a ≤ Gam → Gam < gamMin8 P →
      Combination.IsFeasibleIn P Gam .c12 (basisState P Gam .b12a)) ∧
    (gamMaxGroupI P .b14a ≤ Gam → Gam < gamMin6 P →
      Combination.IsFeasibleIn P Gam .c10 (basisState P Gam .b10a)) ∧
    (gamMaxGroupI P .b15a ≤ Gam → Gam < gamMin7 P →
      Combination.IsFeasibleIn P Gam .c11 (basisState P Gam .b11a)) ∧
    (gamMaxGroupI P .b13 ≤ Gam → Gam < P.lam →
      Combination.IsFeasibleIn P Gam .c9 (basisState P Gam .b9)) := by
  have haux : ∀ (b bI : LinBasis) (Ghi : ℝ),
      ((b = .b12a ∧ bI = .b16a ∧ Ghi = gamMin8 P) ∨
        (b = .b10a ∧ bI = .b14a ∧ Ghi = gamMin6 P) ∨
        (b = .b11a ∧ bI = .b15a ∧ Ghi = gamMin7 P) ∨
        (b = .b9 ∧ bI = .b13 ∧ Ghi = P.lam)) →
      gamMaxGroupI P bI ≤ Gam → Gam < Ghi →
      Combination.IsFeasibleIn P Gam b.comb (basisState P Gam b) := by
    intro b bI Ghi hcase hlo hhi
    have hcoinc := groupI_groupII_coinc hP (bI := bI) (bII := b) (by
      rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> tauto)
    have hI := groupI_at_gamMax hP (b := bI) (by
      rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> tauto)
    obtain ⟨h12, h10, h11, h9⟩ := aBasis_ext_and_domains hP
    have hhi_dom : Ghi ∈ basisDomain P b ∧
        combSlackRhs P b.comb 0 ≤ combSlackLin P b.comb 0 (basisVec P Ghi b) := by
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hx := (isFeasibleIn_extPt8_iff hP (gamMin8 P)).mpr
          ⟨le_rfl, (gamMin8_lt_gamMin6 hP).trans (gamMin6_lt_lam hP)⟩
        have hdom : gamMin8 P ∈ basisDomain P .b12a := by
          rw [mem_basisDomain_iff, h12.1]
          refine ⟨(gamMin8_pos hP).le, fun i ↦ ?_, fun k ↦ ?_⟩
          · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stateToVec_0,
              stateToVec_1, stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6,
              stateToVec_7]
            · exact hx.1.mu_nonneg.1
            · exact hx.1.mu_nonneg.2.1
            · exact hx.1.mu_nonneg.2.2.1
            · exact hx.1.mu_nonneg.2.2.2
            · exact hx.1.h_nonneg.1
            · exact hx.1.h_nonneg.2.1
            · exact hx.1.h_nonneg.2.2.1
            · exact hx.1.h_nonneg.2.2.2
          · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0,
              combSlackRhs_0, combSlackLin_1, combSlackRhs_1, combSlackLin_2, combSlackRhs_2,
              LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
              Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte, stateToVec_1, stateToVec_2,
              stateToVec_3, stateToVec_5, stateToVec_6, stateToVec_7]
            · have h3 := basisVec_combEqLin hP (gamMin8 P) .b12a 3
              rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3, h12.1, stateToVec_1, stateToVec_5,
                stateToVec_6, stateToVec_7] at h3
              have hH3 := hx.1.flowH3; rw [flowH3Eq_def, hx.2.1.2.2] at hH3; linarith
            · have hz : (extPt8 P (gamMin8 P)).muC = 0 := by rw [extPt8_def]
              linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hx.1.h_nonneg.2.1]
            · have hz : (extPt8 P (gamMin8 P)).muN = 0 := by rw [extPt8_def]
              linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
                mul_nonneg hP.b2_nonneg hx.1.h_nonneg.2.2.1]
        exact ⟨hdom, ((mem_basisDomain_iff ..).mp hdom).2.2 0⟩
      · have hx := (isFeasibleIn_extPt6_iff hP (gamMin6 P)).mpr ⟨le_rfl, gamMin6_lt_lam hP⟩
        have hdom : gamMin6 P ∈ basisDomain P .b10a := by
          rw [mem_basisDomain_iff, h10.1]
          refine ⟨((gamMin8_pos hP).trans (gamMin8_lt_gamMin6 hP)).le, fun i ↦ ?_, fun k ↦ ?_⟩
          · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stateToVec_0,
              stateToVec_1, stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6,
              stateToVec_7]
            · exact hx.1.mu_nonneg.1
            · exact hx.1.mu_nonneg.2.1
            · exact hx.1.mu_nonneg.2.2.1
            · exact hx.1.mu_nonneg.2.2.2
            · exact hx.1.h_nonneg.1
            · exact hx.1.h_nonneg.2.1
            · exact hx.1.h_nonneg.2.2.1
            · exact hx.1.h_nonneg.2.2.2
          · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0,
              combSlackRhs_0, combSlackLin_1, combSlackRhs_1, combSlackLin_2, combSlackRhs_2,
              LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
              Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte, stateToVec_1, stateToVec_2,
              stateToVec_5, stateToVec_7]
            · have h3 := basisVec_combEqLin hP (gamMin6 P) .b10a 3
              rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3, h10.1, stateToVec_1, stateToVec_5,
                stateToVec_6, stateToVec_7] at h3
              have hH3 := hx.1.flowH3; rw [flowH3Eq_def, hx.2.1.2.2] at hH3; linarith
            · have hz : (extPt6 P (gamMin6 P)).muC = 0 := by rw [extPt6_def]
              linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hx.1.h_nonneg.2.1]
            · norm_num
        exact ⟨hdom, ((mem_basisDomain_iff ..).mp hdom).2.2 0⟩
      · have hx := (isFeasibleIn_extPt7_iff hP (gamMin7 P)).mpr ⟨le_rfl, gamMin7_lt_lam hP⟩
        have hdom : gamMin7 P ∈ basisDomain P .b11a := by
          rw [mem_basisDomain_iff, h11.1]
          refine ⟨((gamMin8_pos hP).trans (gamMin8_lt_gamMin7 hP)).le, fun i ↦ ?_, fun k ↦ ?_⟩
          · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stateToVec_0,
              stateToVec_1, stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6,
              stateToVec_7]
            · exact hx.1.mu_nonneg.1
            · exact hx.1.mu_nonneg.2.1
            · exact hx.1.mu_nonneg.2.2.1
            · exact hx.1.mu_nonneg.2.2.2
            · exact hx.1.h_nonneg.1
            · exact hx.1.h_nonneg.2.1
            · exact hx.1.h_nonneg.2.2.1
            · exact hx.1.h_nonneg.2.2.2
          · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0,
              combSlackRhs_0, combSlackLin_1, combSlackRhs_1, combSlackLin_2, combSlackRhs_2,
              LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
              Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte, stateToVec_1, stateToVec_3,
              stateToVec_6, stateToVec_7]
            · have h3 := basisVec_combEqLin hP (gamMin7 P) .b11a 3
              rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3, h11.1, stateToVec_1, stateToVec_5,
                stateToVec_6, stateToVec_7] at h3
              have hH3 := hx.1.flowH3; rw [flowH3Eq_def, hx.2.1.2.2] at hH3; linarith
            · norm_num
            · have hz : (extPt7 P (gamMin7 P)).muN = 0 := by rw [extPt7_def]
              linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
                mul_nonneg hP.b2_nonneg hx.1.h_nonneg.2.2.1]
        exact ⟨hdom, ((mem_basisDomain_iff ..).mp hdom).2.2 0⟩
      · have hdom : P.lam ∈ basisDomain P .b9 := by
          rw [mem_basisDomain_iff, h9.1]
          refine ⟨hP.lam_pos.le, fun i ↦ ?_, fun k ↦ ?_⟩
          · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            · exact hP.lam1_pos.le
            · exact hP.lam3_pos.le
            · exact (mul_pos hP.lam2_pos hP.pc_pos).le
            · exact (mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one)).le
            · exact le_rfl
            · exact le_rfl
            · exact le_rfl
            · exact le_rfl
          · fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0,
              combSlackRhs_0, combSlackLin_1, combSlackRhs_1, combSlackLin_2, combSlackRhs_2,
              LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
              Combination.isNFull_def, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val] <;>
              norm_num
        exact ⟨hdom, ((mem_basisDomain_iff ..).mp hdom).2.2 0⟩
    have hlt_ends : gamMaxGroupI P bI < Ghi := lt_of_le_of_lt hlo hhi
    set t : ℝ := (Gam - gamMaxGroupI P bI) / (Ghi - gamMaxGroupI P bI)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hlt_ends).le
    have ht1 : t < 1 := (div_lt_one (sub_pos.mpr hlt_ends)).mpr (by linarith)
    have hcomb : Gam = (1 - t) * gamMaxGroupI P bI + t * Ghi := by
      dsimp [t]; field_simp [(sub_pos.mpr hlt_ends).ne']; ring
    have hGam_dom : Gam ∈ basisDomain P b := by
      rw [hcomb]; exact convex_basisDomain P b hcoinc.2 hhi_dom.1 (sub_pos.mpr ht1).le ht0 (by ring)
    rw [mem_basisDomain_iff] at hGam_dom
    have hpoly : basisVec P Gam b ∈ combPolytope P Gam b.comb := by
      refine mem_combPolytope_iff.mpr ⟨basisVec_combEqLin hP Gam b, hGam_dom.2.1, fun k ↦ ?_⟩
      have haff : basisVec P Gam b =
          (1 - t) • basisVec P (gamMaxGroupI P bI) b + t • basisVec P Ghi b := by
        rw [hcomb]; exact basisVec_combo P b (by ring) (gamMaxGroupI P bI) Ghi
      have hlo_sl : ∀ j : Fin 3,
          combSlackRhs P b.comb j < combSlackLin P b.comb j (basisVec P (gamMaxGroupI P bI) b) := by
        intro j; rw [← hcoinc.1]
        rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combSlackLin_0, combSlackRhs_0,
            combSlackLin_1, combSlackRhs_1, combSlackLin_2, combSlackRhs_2, LinBasis.comb_def,
            Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
            Bool.false_eq_true, ↓reduceIte]
        · linarith [hI.1, hP.lam3_pos, mul_nonneg hP.b3_nonneg hI.2.2.2.2.2.1.le]
        · have hz2 : basisVec P (gamMaxGroupI P .b16a) .b16a 2 = 0 :=
            basisVec_row6_eq_zero hP _ (b := .b16a) (k := 2) (by rw [LinBasis.row6Coord_def])
          linarith [hz2, mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hI.2.2.2.1]
        · have hz3 : basisVec P (gamMaxGroupI P .b16a) .b16a 3 = 0 :=
            basisVec_row7_eq_zero hP _ (b := .b16a) (k := 3) (by rw [LinBasis.row7Coord_def])
          linarith [hz3, mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
            mul_nonneg hP.b2_nonneg hI.2.2.2.2.1]
        · linarith [hI.1, hP.lam3_pos, mul_nonneg hP.b3_nonneg hI.2.2.2.2.2.1.le]
        · have hz2 : basisVec P (gamMaxGroupI P .b14a) .b14a 2 = 0 :=
            basisVec_row6_eq_zero hP _ (b := .b14a) (k := 2) (by rw [LinBasis.row6Coord_def])
          linarith [hz2, mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hI.2.2.2.1]
        · norm_num
        · linarith [hI.1, hP.lam3_pos, mul_nonneg hP.b3_nonneg hI.2.2.2.2.2.1.le]
        · norm_num
        · have hz3 : basisVec P (gamMaxGroupI P .b15a) .b15a 3 = 0 :=
            basisVec_row7_eq_zero hP _ (b := .b15a) (k := 3) (by rw [LinBasis.row7Coord_def])
          linarith [hz3, mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
            mul_nonneg hP.b2_nonneg hI.2.2.2.2.1]
        · linarith [hI.1, hP.lam3_pos, mul_nonneg hP.b3_nonneg hI.2.2.2.2.2.1.le]
        · norm_num
        · norm_num
      rw [haff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 := hlo_sl k
      have h2 := ((mem_basisDomain_iff ..).mp hhi_dom.1).2.2 k
      nlinarith only [sub_pos.mpr ht1, ht0, h1, h2]
    have hfeas := (vecToState_isFeasibleIn hP b.comb_isLinComb hpoly).1
    simpa [basisState_def] using hfeas
  refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
  · simpa [LinBasis.comb_def] using haux .b12a .b16a (gamMin8 P) (.inl ⟨rfl, rfl, rfl⟩) h1 h2
  · simpa [LinBasis.comb_def] using haux .b10a .b14a (gamMin6 P) (.inr (.inl ⟨rfl, rfl, rfl⟩)) h1 h2
  · simpa [LinBasis.comb_def] using
      haux .b11a .b15a (gamMin7 P) (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))) h1 h2
  · simpa [LinBasis.comb_def] using
      haux .b9 .b13 P.lam (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))) h1 h2

/-! ### 3. Disjoint Interval Partition of Optimal Combinations (`1/2 < P.pc`) -/

private lemma groupI_opt_lt_gamMax {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {b : LinBasis} (hb : b = .b16a ∨ b = .b14a ∨ b = .b15a ∨ b = .b13)
    (hopt : IsOptimalComb P Gam b.comb) : Gam < gamMaxGroupI P b ∧ 0 ≤ basisVec P Gam b 0 := by
  obtain ⟨x, hxF, hxO⟩ := (isOptimalComb_iff ..).mp hopt
  have hxeq : x = basisState P Gam b := by
    rcases hb with rfl | rfl | rfl | rfl
    · exact isOptimal_c16_eq_b16a hP hlt (by simpa [LinBasis.comb_def] using hxF) hxO
    · exact isOptimal_c14_eq_b14a hP hlt (by simpa [LinBasis.comb_def] using hxF) hxO
    · exact isOptimal_c15_eq_b15a hP hlt (by simpa [LinBasis.comb_def] using hxF) hxO
    · exact isOptimal_c13_eq_b13 hP hlt (by simpa [LinBasis.comb_def] using hxF) hxO
  have hvmem :=
    stateToVec_mem_combPolytope hP b.comb_isLinComb hxF (hxO.totalCap_eq_of_lt_lam hP hlt)
  have hst : stateToVec x = basisVec P Gam b := by
    rw [hxeq, basisState_def]
    exact stateToVec_vecToState P b.comb (basisVec P Gam b)
  rw [hst, mem_combPolytope_iff] at hvmem
  have hsl0 := hvmem.2.2 0
  obtain ⟨hs, hsl⟩ := groupI_aE1_slack_eq hP hb Gam
  have hpos : 0 < P.lam1 + P.b1 * basisVec P Gam b 4 - basisVec P Gam b 0 := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [combSlackLin_0, combSlackRhs_0, LinBasis.comb_def, Combination.isHpedFull_def,
        Combination.isCFull_def, Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte] at hsl0
    · have hz2 : basisVec P Gam .b16a 2 = 0 :=
        basisVec_row6_eq_zero hP Gam (b := .b16a) (k := 2) (by rw [LinBasis.row6Coord_def])
      have hz3 : basisVec P Gam .b16a 3 = 0 :=
        basisVec_row7_eq_zero hP Gam (b := .b16a) (k := 3) (by rw [LinBasis.row7Coord_def])
      rw [hz2, hz3] at hsl0; linarith
    · have hz2 : basisVec P Gam .b14a 2 = 0 :=
        basisVec_row6_eq_zero hP Gam (b := .b14a) (k := 2) (by rw [LinBasis.row6Coord_def])
      rw [hz2] at hsl0; linarith
    · have hz3 : basisVec P Gam .b15a 3 = 0 :=
        basisVec_row7_eq_zero hP Gam (b := .b15a) (k := 3) (by rw [LinBasis.row7Coord_def])
      rw [hz3] at hsl0; linarith
    · linarith
  exact ⟨by nlinarith only [hs, hsl, hpos], hvmem.2.1 0⟩

private lemma c16_unique_opt_of_lt_gamMax16 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hGam : 0 ≤ Gam) (hlt : Gam < gamMaxGroupI P .b16a) {c : Combination}
    (hopt : IsOptimalComb P Gam c) : c = .c16 := by
  have h16_lt : gamMaxGroupI P .b16a < P.lam :=
    (groupI_at_gamMax hP (.inl rfl)).2.2.2.2.2.2.2.2.2.2.1
  have hlt_lam : Gam < P.lam := hlt.trans h16_lt
  have hv0 : basisVec P Gam .b16a 0 = Gam := by
    have h4 := basisVec_combEqLin hP Gam .b16a 4; rw [combEqLin_4, combEqRhs_4] at h4
    have h5 := basisVec_combEqLin hP Gam .b16a 5; rw [combEqLin_5, combEqRhs_5] at h5
    simp only [LinBasis.comb_def, Combination.isHpedFull_def, Bool.false_eq_true, ↓reduceIte] at h5
    have h2 : basisVec P Gam .b16a 2 = 0 :=
      basisVec_row6_eq_zero hP Gam (b := .b16a) (k := 2) (by rw [LinBasis.row6Coord_def])
    have h3 : basisVec P Gam .b16a 3 = 0 :=
      basisVec_row7_eq_zero hP Gam (b := .b16a) (k := 3) (by rw [LinBasis.row7Coord_def])
    linarith
  have hb16F : Combination.IsFeasibleIn P Gam .c16 (basisState P Gam .b16a) := by
    simpa [LinBasis.comb_def] using
      groupI_feasible_of_mu0_nonneg hP (.inl rfl) hlt (hv0.symm ▸ hGam)
  obtain ⟨x, hxF, hxO⟩ := (isOptimalComb_iff ..).mp hopt
  have hnot15 : ¬ (c = .c1 ∨ c = .c2 ∨ c = .c3 ∨ c = .c4 ∨ c = .c5) := fun h15 ↦
    not_isFeasibleIn_one_to_five_of_lt_lam hP hlt_lam h15 x hxF
  have ha2 : x.aE2 = 0 := by
    have hlt1 : x.aE2 < 1 := lt_of_le_of_ne hxF.1.aE2_mem.2 fun ha21 ↦ by
      apply hnot15; have hcin := hxF.2; rw [Combination.inComb_def] at hcin
      cases c <;> simp at hcin ⊢ <;> linarith
    by_contra hne
    have hpos : 0 < x.aE2 := lt_of_le_of_ne hxF.1.aE2_mem.1 (Ne.symm hne)
    have ha3 : x.aE3 = 1 := by
      by_contra h3
      linarith [hxF.1.lped_prio_aE (lt_of_le_of_ne hxF.1.aE3_mem.2 h3)]
    have ha1 : x.aE1 = 1 := le_antisymm hxF.1.aE1_mem.2 (ha3 ▸ hxF.1.aE_order.2)
    have hlt8 : Gam < gamMin8 P := hlt.trans (aBasis_ext_and_domains hP).1.2.1
    have hcin := hxF.2; rw [Combination.inComb_def] at hcin
    cases c <;> simp at hnot15 hcin <;> try linarith
    · have h6 := ((isFeasibleIn_extPt6_iff hP Gam).mp (comb6_reduce_aC_zero hP hlt_lam hxF).1.1).1
      linarith [gamMin8_lt_gamMin6 hP]
    · have h7 := ((isFeasibleIn_extPt7_iff hP Gam).mp (comb7_reduce_aN_zero hP hlt_lam hxF).1.1).1
      linarith [gamMin8_lt_gamMin7 hP]
    · have h8 := ((isFeasibleIn_extPt8_iff hP Gam).mp
        (comb8_reduce_aC_aN_zero hP hlt_lam hxF).1.1).1
      linarith
  have hk_eq : (repoMatrixFree P)ᵀ *ᵥ kappaVec P = costWeights P := by
    have hd' : IsUnit (repoMatrixFree P)ᵀ.det := by
      rw [Matrix.det_transpose]; exact repoMatrixFree_isUnit_det hP
    rw [kappaVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd', Matrix.one_mulVec]
  have obj_kappa : ∀ z : FluidState, IsFeasible P Gam z → z.aE2 = 0 →
      objective P z = kappaVec P ⬝ᵥ ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3] -
        kappaVec P 0 * Gam + (kappaVec P 0 - kappaVec P 2) * (z.muC + z.muN) +
        (kappaVec P 0 - kappaVec P 3) * z.muE23 + kappaVec P 0 * (Gam - z.totalCap) +
        kappaVec P 0 * (z.qC + z.qN) * P.d21 := by
    intro z hz ha2z
    have hHP := hz.flowHP; rw [flowHPEq_def] at hHP
    have hLP := hz.flowLP; rw [flowLPEq_def, ha2z] at hLP
    have hFC := hz.flowC; rw [flowCEq_def, ha2z] at hFC
    have hFN := hz.flowN; rw [flowNEq_def, ha2z] at hFN
    have hH1 := hz.flowH1; rw [flowH1Eq_def] at hH1
    have hH2C := hz.flowH2C; rw [flowH2CEq_def, ha2z] at hH2C
    have hH2N := hz.flowH2N; rw [flowH2NEq_def, ha2z] at hH2N
    have hH3 := hz.flowH3; rw [flowH3Eq_def] at hH3
    have hvec : repoMatrixFree P *ᵥ ![z.h1, z.h2C, z.h2N, z.h3] =
        ![P.lam1 + (z.qC + z.qN) * P.d21 - z.muE1, P.lam2 * P.pc - z.muC,
          P.lam2 * (1 - P.pc) - z.muN, P.lam3 - z.muE23] := by
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, repoMulVec_vec_0, repoMulVec_vec_1,
          repoMulVec_vec_2, repoMulVec_vec_3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;> linarith
    have hdot :
        objective P z = kappaVec P ⬝ᵥ (repoMatrixFree P *ᵥ ![z.h1, z.h2C, z.h2N, z.h3]) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hk_eq, objective_def]
      simp only [dotProduct, Fin.sum_univ_four, costWeights_zero, costWeights_one, costWeights_two,
        costWeights_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hdot, hvec, FluidState.totalCap_def]
    simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, kappaVec_one_eq_two hP]
    ring
  have hb16_obj : objective P (basisState P Gam .b16a) =
      kappaVec P ⬝ᵥ ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3] -
        kappaVec P 0 * Gam := by
    have ha2b : (basisState P Gam .b16a).aE2 = 0 := by rw [basisState_def, vecToState_aE2]
    have hmu1 : (basisState P Gam .b16a).muE23 = 0 := by
      rw [basisState_def, vecToState_muE23]
      have h5 := basisVec_combEqLin hP Gam .b16a 5; rw [combEqLin_5, combEqRhs_5] at h5
      simpa [LinBasis.comb_def, Combination.isHpedFull_def] using h5
    have hmuC : (basisState P Gam .b16a).muC = 0 := by
      rw [basisState_def, vecToState_muC]
      exact basisVec_row6_eq_zero hP Gam (b := .b16a) (k := 2) (by rw [LinBasis.row6Coord_def])
    have hmuN : (basisState P Gam .b16a).muN = 0 := by
      rw [basisState_def, vecToState_muN]
      exact basisVec_row7_eq_zero hP Gam (b := .b16a) (k := 3) (by rw [LinBasis.row7Coord_def])
    have hqC : (basisState P Gam .b16a).qC = 0 := by
      rw [basisState_def, vecToState_qC]
      have hz : basisVec P Gam .b16a 2 = 0 := by simpa [basisState_def, vecToState_muC] using hmuC
      simp [LinBasis.comb_def, Combination.isCFull_def, hz]
    have hqN : (basisState P Gam .b16a).qN = 0 := by
      rw [basisState_def, vecToState_qN]
      have hz : basisVec P Gam .b16a 3 = 0 := by simpa [basisState_def, vecToState_muN] using hmuN
      simp [LinBasis.comb_def, Combination.isNFull_def, hz]
    have hcap : (basisState P Gam .b16a).totalCap = Gam := by
      rw [FluidState.totalCap_def, basisState_def, vecToState_muE1, vecToState_muE23,
        vecToState_muC, vecToState_muN]
      have h4 := basisVec_combEqLin hP Gam .b16a 4; rw [combEqLin_4, combEqRhs_4] at h4; linarith
    rw [obj_kappa _ hb16F.1 ha2b, hmu1, hmuC, hmuN, hqC, hqN, hcap]; ring
  have hx_le := hxO.2 _ hb16F.1
  rw [obj_kappa x hxF.1 ha2, hb16_obj] at hx_le
  obtain ⟨hk3, hk32, hk20, _⟩ := kappaVec_ordering hP
  have hk0 : 0 < kappaVec P 0 := by linarith
  have hmuC0 : x.muC = 0 := by
    have := mul_nonneg (sub_pos.mpr hk20).le
      (add_nonneg hxF.1.mu_nonneg.2.2.1 hxF.1.mu_nonneg.2.2.2)
    have := mul_nonneg (sub_pos.mpr (hk32.trans hk20)).le hxF.1.mu_nonneg.2.1
    have := mul_nonneg hk0.le (sub_nonneg.mpr hxF.1.cap_le)
    have := mul_nonneg (mul_nonneg hk0.le (add_nonneg hxF.1.q_nonneg.2.2.1 hxF.1.q_nonneg.2.2.2))
      hP.d21_nonneg
    nlinarith only [hx_le, hk20, hxF.1.mu_nonneg.2.2.1, hxF.1.mu_nonneg.2.2.2, this,
      ‹0 ≤ (kappaVec P 0 - kappaVec P 3) * x.muE23›, ‹0 ≤ kappaVec P 0 * (Gam - x.totalCap)›]
  have hmuN0 : x.muN = 0 := by
    have := mul_nonneg (sub_pos.mpr (hk32.trans hk20)).le hxF.1.mu_nonneg.2.1
    have := mul_nonneg hk0.le (sub_nonneg.mpr hxF.1.cap_le)
    have := mul_nonneg (mul_nonneg hk0.le (add_nonneg hxF.1.q_nonneg.2.2.1 hxF.1.q_nonneg.2.2.2))
      hP.d21_nonneg
    nlinarith only [hx_le, hk20, hmuC0, hxF.1.mu_nonneg.2.2.2, this,
      ‹0 ≤ (kappaVec P 0 - kappaVec P 3) * x.muE23›, ‹0 ≤ kappaVec P 0 * (Gam - x.totalCap)›]
  have hmu30 : x.muE23 = 0 := by
    have := mul_nonneg hk0.le (sub_nonneg.mpr hxF.1.cap_le)
    have := mul_nonneg (mul_nonneg hk0.le (add_nonneg hxF.1.q_nonneg.2.2.1 hxF.1.q_nonneg.2.2.2))
      hP.d21_nonneg
    nlinarith only [hx_le, hk32, hk20, hmuC0, hmuN0, hxF.1.mu_nonneg.2.1, this,
      ‹0 ≤ kappaVec P 0 * (Gam - x.totalCap)›]
  have haC_lt : x.aC < 1 := lt_of_le_of_ne hxF.1.aC_mem.2 fun h1 ↦ by
    have hFC := hxF.1.flowC; rw [flowCEq_def, ha2, h1, hmuC0] at hFC
    linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hxF.1.h_nonneg.2.1]
  have haN_lt : x.aN < 1 := lt_of_le_of_ne hxF.1.aN_mem.2 fun h1 ↦ by
    have hFN := hxF.1.flowN; rw [flowNEq_def, ha2, h1, hmuN0] at hFN
    linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
      mul_nonneg hP.b2_nonneg hxF.1.h_nonneg.2.2.1]
  have ha3_lt : x.aE3 < 1 := lt_of_le_of_ne hxF.1.aE3_mem.2 fun h1 ↦ by
    have hLP := hxF.1.flowLP; rw [flowLPEq_def, ha2, h1, hmu30] at hLP
    linarith [hP.lam3_pos, mul_nonneg hP.b3_nonneg hxF.1.h_nonneg.2.2.2]
  have ha1_lt : x.aE1 < 1 := lt_of_le_of_ne hxF.1.aE1_mem.2 fun h1 ↦ by
    have hqC0 : x.qC = 0 := by rw [hxF.1.qC_cong haC_lt, hmuC0, zero_mul]
    have hqN0 : x.qN = 0 := by rw [hxF.1.qN_cong haN_lt, hmuN0, zero_mul]
    have hcap : x.totalCap = Gam := hxO.totalCap_eq_of_lt_lam hP hlt_lam
    have hHP := hxF.1.flowHP; rw [flowHPEq_def, h1, hqC0, hqN0] at hHP
    have hH1 := hxF.1.flowH1; rw [flowH1Eq_def, h1] at hH1
    have hH2C := hxF.1.flowH2C; rw [flowH2CEq_def, ha2] at hH2C
    have hH2N := hxF.1.flowH2N; rw [flowH2NEq_def, ha2] at hH2N
    have hH3 := hxF.1.flowH3; rw [flowH3Eq_def] at hH3
    have hFC := hxF.1.flowC; rw [flowCEq_def, ha2, hmuC0] at hFC
    have hFN := hxF.1.flowN; rw [flowNEq_def, ha2, hmuN0] at hFN
    have hLP := hxF.1.flowLP; rw [flowLPEq_def, ha2, hmu30] at hLP
    have hv_eq : stateToVec x = basisVec P Gam .b16a := basisVec_unique hP (fun i ↦ by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combEqLin_0, combEqLin_1, combEqLin_2,
          combEqLin_3, combEqLin_4, combEqLin_5, combEqLin_6, combEqLin_7, combEqRhs_0,
          combEqRhs_1, combEqRhs_2, combEqRhs_3, combEqRhs_4, combEqRhs_5, combEqRhs_6,
          combEqRhs_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2, repoMulVec_vec_3,
          LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte, stateToVec_0, stateToVec_1,
          stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6, stateToVec_7]
      · rw [hmuC0, hmuN0]; linarith
      · linarith
      · linarith
      · linarith
      · rw [FluidState.totalCap_def] at hcap; linarith
      · exact hmu30)
      (fun k hk ↦ by
        simp only [LinBasis.row6Coord_def, Option.some.injEq] at hk; subst hk
        simpa [stateToVec_2] using hmuC0)
      (fun k hk ↦ by
        simp only [LinBasis.row7Coord_def, Option.some.injEq] at hk; subst hk
        simpa [stateToVec_3] using hmuN0)
    obtain ⟨hs, hsl⟩ := groupI_aE1_slack_eq hP (.inl rfl) Gam
    have h0eq : basisVec P Gam .b16a 0 = x.muE1 := by rw [← hv_eq, stateToVec_0]
    have h4eq : basisVec P Gam .b16a 4 = x.h1 := by rw [← hv_eq, stateToVec_4]
    rw [h0eq, h4eq] at hsl
    nlinarith only [hs, hsl, hlt, hHP]
  exact Combination.mutuallyExclusive hxF.2
    ⟨⟨⟨hxF.1.aE1_mem.1, ha1_lt⟩, ha2, hxF.1.hped_prio_aE ha1_lt⟩,
      ⟨hxF.1.aC_mem.1, haC_lt⟩, ⟨hxF.1.aN_mem.1, haN_lt⟩⟩

private lemma groupII_domain_ge_gamMax {P : HospitalParams} (hP : P.WellPosed) {bI bII : LinBasis}
    (hpair : (bI = .b16a ∧ (bII = .b12a ∨ bII = .b12b ∨ bII = .b12c)) ∨
      (bI = .b14a ∧ (bII = .b10a ∨ bII = .b10b)) ∨
      (bI = .b15a ∧ (bII = .b11a ∨ bII = .b11b)) ∨ (bI = .b13 ∧ bII = .b9))
    {Gam : ℝ} (hdom : Gam ∈ basisDomain P bII) : gamMaxGroupI P bI ≤ Gam := by
  have hcoinc := (groupI_groupII_coinc hP hpair).1
  have hI := groupI_at_gamMax hP (b := bI) (by
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto)
  rw [mem_basisDomain_iff] at hdom
  rcases hpair with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · have hd := (aBasis_dir_props hP (.inl rfl)).1
    have hz1 : basisVec P (gamMaxGroupI P .b16a) .b12a 1 = 0 := by rw [← hcoinc]; exact hI.1
    have hsub := basisVec_apply_sub P .b12a (gamMaxGroupI P .b16a) Gam 1
    nlinarith only [hd, hsub, hdom.2.1 1, hz1]
  · have hd := (bcBasis_dir_props hP (.inl rfl)).2.2.1 (.inl rfl)
    have hz2 : basisVec P (gamMaxGroupI P .b16a) .b12b 2 = 0 := by
      rw [← hcoinc]
      exact basisVec_row6_eq_zero hP _ (b := .b16a) (k := 2) (by rw [LinBasis.row6Coord_def])
    have hsub := basisVec_apply_sub P .b12b (gamMaxGroupI P .b16a) Gam 2
    nlinarith only [hd, hsub, hdom.2.1 2, hz2]
  · have hd := (bcBasis_dir_props hP (.inr (.inl rfl))).2.2.2 (.inl rfl)
    have hz3 : basisVec P (gamMaxGroupI P .b16a) .b12c 3 = 0 := by
      rw [← hcoinc]
      exact basisVec_row7_eq_zero hP _ (b := .b16a) (k := 3) (by rw [LinBasis.row7Coord_def])
    have hsub := basisVec_apply_sub P .b12c (gamMaxGroupI P .b16a) Gam 3
    nlinarith only [hd, hsub, hdom.2.1 3, hz3]
  · have hd := (aBasis_dir_props hP (.inr (.inl rfl))).1
    have hz1 : basisVec P (gamMaxGroupI P .b14a) .b10a 1 = 0 := by rw [← hcoinc]; exact hI.1
    have hsub := basisVec_apply_sub P .b10a (gamMaxGroupI P .b14a) Gam 1
    nlinarith only [hd, hsub, hdom.2.1 1, hz1]
  · have hd := (bcBasis_dir_props hP (.inr (.inr (.inl rfl)))).2.2.1 (.inr rfl)
    have hz2 : basisVec P (gamMaxGroupI P .b14a) .b10b 2 = 0 := by
      rw [← hcoinc]
      exact basisVec_row6_eq_zero hP _ (b := .b14a) (k := 2) (by rw [LinBasis.row6Coord_def])
    have hsub := basisVec_apply_sub P .b10b (gamMaxGroupI P .b14a) Gam 2
    nlinarith only [hd, hsub, hdom.2.1 2, hz2]
  · have hd := (aBasis_dir_props hP (.inr (.inr (.inl rfl)))).1
    have hz1 : basisVec P (gamMaxGroupI P .b15a) .b11a 1 = 0 := by rw [← hcoinc]; exact hI.1
    have hsub := basisVec_apply_sub P .b11a (gamMaxGroupI P .b15a) Gam 1
    nlinarith only [hd, hsub, hdom.2.1 1, hz1]
  · have hd := (bcBasis_dir_props hP (.inr (.inr (.inr rfl)))).2.2.2 (.inr rfl)
    have hz3 : basisVec P (gamMaxGroupI P .b15a) .b11b 3 = 0 := by
      rw [← hcoinc]
      exact basisVec_row7_eq_zero hP _ (b := .b15a) (k := 3) (by rw [LinBasis.row7Coord_def])
    have hsub := basisVec_apply_sub P .b11b (gamMaxGroupI P .b15a) Gam 3
    nlinarith only [hd, hsub, hdom.2.1 3, hz3]
  · have hd := (aBasis_dir_props hP (.inr (.inr (.inr rfl)))).1
    have hz1 : basisVec P (gamMaxGroupI P .b13) .b9 1 = 0 := by rw [← hcoinc]; exact hI.1
    have hsub := basisVec_apply_sub P .b9 (gamMaxGroupI P .b13) Gam 1
    nlinarith only [hd, hsub, hdom.2.1 1, hz1]

private lemma aBasis_domain_le_gamMin {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis}
    {Gmin : ℝ} (hcase : (b = .b12a ∧ Gmin = gamMin8 P) ∨ (b = .b10a ∧ Gmin = gamMin6 P) ∨
      (b = .b11a ∧ Gmin = gamMin7 P))
    {Gam : ℝ} (hdom : Gam ∈ basisDomain P b) : Gam ≤ Gmin := by
  obtain ⟨h12, h10, h11, _⟩ := aBasis_ext_and_domains hP
  have hdir := (aBasis_dir_props hP (b := b) (by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto)).2.2
  rw [mem_basisDomain_iff] at hdom
  have hsl := hdom.2.2 0
  have hzero : P.lam3 + P.b3 * basisVec P Gmin b 7 - basisVec P Gmin b 1 = 0 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx := (isFeasibleIn_extPt8_iff hP (gamMin8 P)).mpr
        ⟨le_rfl, (gamMin8_lt_gamMin6 hP).trans (gamMin6_lt_lam hP)⟩
      have h3 := basisVec_combEqLin hP (gamMin8 P) .b12a 3
      rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3, h12.1, stateToVec_1, stateToVec_5,
        stateToVec_6, stateToVec_7] at h3
      have hH3 := hx.1.flowH3; rw [flowH3Eq_def, hx.2.1.2.2] at hH3
      rw [h12.1, stateToVec_7, stateToVec_1]; linarith
    · have hx := (isFeasibleIn_extPt6_iff hP (gamMin6 P)).mpr ⟨le_rfl, gamMin6_lt_lam hP⟩
      have h3 := basisVec_combEqLin hP (gamMin6 P) .b10a 3
      rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3, h10.1, stateToVec_1, stateToVec_5,
        stateToVec_6, stateToVec_7] at h3
      have hH3 := hx.1.flowH3; rw [flowH3Eq_def, hx.2.1.2.2] at hH3
      rw [h10.1, stateToVec_7, stateToVec_1]; linarith
    · have hx := (isFeasibleIn_extPt7_iff hP (gamMin7 P)).mpr ⟨le_rfl, gamMin7_lt_lam hP⟩
      have h3 := basisVec_combEqLin hP (gamMin7 P) .b11a 3
      rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3, h11.1, stateToVec_1, stateToVec_5,
        stateToVec_6, stateToVec_7] at h3
      have hH3 := hx.1.flowH3; rw [flowH3Eq_def, hx.2.1.2.2] at hH3
      rw [h11.1, stateToVec_7, stateToVec_1]; linarith
  have hge0 : 0 ≤ P.lam3 + P.b3 * basisVec P Gam b 7 - basisVec P Gam b 1 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [combSlackLin_0, combSlackRhs_0, LinBasis.comb_def, Combination.isHpedFull_def,
        ↓reduceIte] at hsl <;> linarith
  have hsub1 := basisVec_apply_sub P b Gmin Gam 1
  have hsub7 := basisVec_apply_sub P b Gmin Gam 7
  have hdiff : (P.lam3 + P.b3 * basisVec P Gam b 7 - basisVec P Gam b 1) -
      (P.lam3 + P.b3 * basisVec P Gmin b 7 - basisVec P Gmin b 1) =
      (Gam - Gmin) * (P.b3 * basisDir P b 7 - basisDir P b 1) := by
    linear_combination P.b3 * hsub7 - hsub1
  nlinarith only [hzero, hge0, hdiff, hdir]

private lemma extObj678_sub_eq (P : HospitalParams) (G1 G2 : ℝ) :
    extObj678AffineInCap P G2 - extObj678AffineInCap P G1 = (-K678 P / D678 P) * (G2 - G1) := by
  simp only [extObj678AffineInCap_apply]; ring

private lemma aBasis_vs_extObj {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis} {Gmin : ℝ}
    (hcase : (b = .b12a ∧ Gmin = gamMin8 P) ∨ (b = .b10a ∧ Gmin = gamMin6 P) ∨
      (b = .b11a ∧ Gmin = gamMin7 P))
    {Gam : ℝ} (hle : Gam ≤ Gmin) :
    (Gam < Gmin → objDual P (basisVec P Gam b) < extObj678AffineInCap P Gam) ∧
    (Gam = Gmin → objDual P (basisVec P Gam b) = extObj678AffineInCap P Gam) := by
  obtain ⟨h12, h10, h11, _⟩ := aBasis_ext_and_domains hP
  have ⟨hval, hsl⟩ : objDual P (basisVec P Gmin b) = extObj678AffineInCap P Gmin ∧
      -K678 P / D678 P < objDual P (basisDir P b) := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by rw [h12.1, objDual_stateToVec, extPt8_obj_eq hP, extObj678AffineInCap_apply],
        h12.2.2⟩
    · exact ⟨by rw [h10.1, objDual_stateToVec, extPt6_obj_eq hP, extObj678AffineInCap_apply],
        h10.2.2⟩
    · exact ⟨by rw [h11.1, objDual_stateToVec, extPt7_obj_eq hP, extObj678AffineInCap_apply],
        h11.2.2⟩
  have hsub_b := objDual_basisVec_sub P b Gam Gmin
  have hsub_e := extObj678_sub_eq P Gam Gmin
  exact ⟨fun hlt ↦ by nlinarith only [hval, hsl, hsub_b, hsub_e, hlt],
    fun heq ↦ heq ▸ hval⟩

private lemma prefOpt_ge14_ne_c12_c8 {P : HospitalParams} (hP : P.WellPosed) (hpc : 1 / 2 < P.pc)
    {Gam : ℝ} (hlt : Gam < P.lam) {c : Combination}
    (hoptP : IsPrefOptimalComb prefRankCovid P Gam c)
    (hge14 : gamMaxGroupI P .b14a ≤ Gam) (hlt13 : Gam < gamMaxGroupI P .b13) :
    c ≠ .c12 ∧ c ≠ .c8 := by
  have hopt := (isPrefOptimalComb_iff ..).mp hoptP
  have h10bF := (b10b_b11b_feasible_on_interval hP hpc).1 hge14 hlt13
  constructor
  · rintro rfl
    obtain ⟨b, hbc, hdom, hobj⟩ := opt_linComb_basis hP hlt (by simp [Combination.isLinComb_iff])
      hoptP
    have hb : b = .b12a ∨ b = .b12b ∨ b = .b12c := by
      cases b <;> simp [LinBasis.comb_def] at hbc <;> tauto
    rcases hb with rfl | rfl | rfl
    · by_cases h6 : Gam < gamMin6 P
      · have h10aF := (aBasis_feasible_on_interval hP).2.1 hge14 h6
        have hv3 : 0 ≤ basisVec P Gam .b10a 3 := by
          have := h10aF.1.mu_nonneg.2.2.2; rwa [basisState_def, vecToState_muN] at this
        have hcmp := ((b11a_le_b10a_le_b12a hP hpc).2 hv3).1
        have hopt10 : IsOptimalComb P Gam .c10 := (isOptimalComb_iff ..).mpr
          ⟨_, h10aF, h10aF.1, fun z hz ↦ by
            rw [basisState_def, ← objDual_vecToState]
            exact (hcmp.trans_eq hobj).trans (globalOptObj_le_of_isFeasible hP hz)⟩
        have hrk := hopt.2 .c10 hopt10; simp [prefRankCovid_def] at hrk
      · push Not at h6
        have hle8 := aBasis_domain_le_gamMin hP (.inl ⟨rfl, rfl⟩) hdom
        linarith [gamMin8_lt_gamMin6 hP, h6, hle8]
    · have hv3 : 0 ≤ basisVec P Gam .b10b 3 := by
        have := h10bF.1.mu_nonneg.2.2.2; rwa [basisState_def, vecToState_muN] at this
      have hcmp := ((b11b_le_b10b_le_b12bc hP hpc).2.1 hv3).1
      have hopt10 : IsOptimalComb P Gam .c10 := (isOptimalComb_iff ..).mpr
        ⟨_, h10bF, h10bF.1, fun z hz ↦ by
          rw [basisState_def, ← objDual_vecToState]
          exact (hcmp.trans_eq hobj).trans (globalOptObj_le_of_isFeasible hP hz)⟩
      have hrk := hopt.2 .c10 hopt10; simp [prefRankCovid_def] at hrk
    · have hv3 : 0 ≤ basisVec P Gam .b10b 3 := by
        have := h10bF.1.mu_nonneg.2.2.2; rwa [basisState_def, vecToState_muN] at this
      have hcmp := ((b11b_le_b10b_le_b12bc hP hpc).2.1 hv3).1
      rw [(b11b_le_b10b_le_b12bc hP hpc).1] at hcmp
      have hopt10 : IsOptimalComb P Gam .c10 := (isOptimalComb_iff ..).mpr
        ⟨_, h10bF, h10bF.1, fun z hz ↦ by
          rw [basisState_def, ← objDual_vecToState]
          exact (hcmp.trans_eq hobj).trans (globalOptObj_le_of_isFeasible hP hz)⟩
      have hrk := hopt.2 .c10 hopt10; simp [prefRankCovid_def] at hrk
  · rintro rfl; obtain ⟨x, hxF, hxO⟩ := (isOptimalComb_iff ..).mp hopt.1
    have h8 := comb8_reduce_aC_aN_zero hP hlt hxF
    have hopt_val : globalOptObj P Gam = extObj678AffineInCap P Gam := by
      rw [globalOptObj_eq_objective_of_isOptimal hxO]
      exact (le_antisymm (hxO.2 _ h8.1.1.1) h8.2.1).trans
        ((extPt8_obj_eq hP Gam).trans (extObj678AffineInCap_apply P Gam).symm)
    by_cases h6 : Gam < gamMin6 P
    · have h10aF := (aBasis_feasible_on_interval hP).2.1 hge14 h6
      have hlt_obj := (aBasis_vs_extObj hP (.inr (.inl ⟨rfl, rfl⟩)) h6.le).1 h6
      have hle := globalOptObj_le_of_isFeasible hP h10aF.1
      rw [basisState_def, ← objDual_vecToState, hopt_val] at hle; linarith
    · push Not at h6
      have h6F := (isFeasibleIn_extPt6_iff hP Gam).mpr ⟨h6, hlt⟩
      have hopt6 : IsOptimalComb P Gam .c6 := (isOptimalComb_iff ..).mpr
        ⟨_, h6F, h6F.1, fun z hz ↦ by
          rw [extPt6_obj_eq hP Gam, ← extObj678AffineInCap_apply P Gam, ← hopt_val]
          exact globalOptObj_le_of_isFeasible hP hz⟩
      have hrk := hopt.2 .c6 hopt6; simp [prefRankCovid_def] at hrk

private lemma prefOpt_ge15_ne_c10_c6 {P : HospitalParams} (hP : P.WellPosed) (hpc : 1 / 2 < P.pc)
    {Gam : ℝ} (hlt : Gam < P.lam) {c : Combination}
    (hoptP : IsPrefOptimalComb prefRankCovid P Gam c)
    (hge15 : gamMaxGroupI P .b15a ≤ Gam) (hlt13 : Gam < gamMaxGroupI P .b13) :
    c ≠ .c10 ∧ c ≠ .c6 := by
  have hopt := (isPrefOptimalComb_iff ..).mp hoptP
  have h11bF := (b10b_b11b_feasible_on_interval hP hpc).2 hge15 hlt13
  constructor
  · rintro rfl
    obtain ⟨b, hbc, hdom, hobj⟩ := opt_linComb_basis hP hlt (by simp [Combination.isLinComb_iff])
      hoptP
    have hb : b = .b10a ∨ b = .b10b := by cases b <;> simp [LinBasis.comb_def] at hbc <;> tauto
    rcases hb with rfl | rfl
    · by_cases h7 : Gam < gamMin7 P
      · have h11aF := (aBasis_feasible_on_interval hP).2.2.1 hge15 h7
        have hS : 0 ≤ basisVec P Gam .b11a 5 + basisVec P Gam .b11a 6 := by
          have h5 := h11aF.1.h_nonneg.2.1; have h6 := h11aF.1.h_nonneg.2.2.1
          rw [basisState_def, vecToState_h2C] at h5; rw [basisState_def, vecToState_h2N] at h6
          exact add_nonneg h5 h6
        have hcmp := ((b11a_le_b10a_le_b12a hP hpc).1 (.inl hS)).2
        have hle := globalOptObj_le_of_isFeasible hP h11aF.1
        rw [basisState_def, ← objDual_vecToState, ← hobj] at hle; linarith
      · push Not at h7
        have hle6 := aBasis_domain_le_gamMin hP (.inr (.inl ⟨rfl, rfl⟩)) hdom
        linarith [gamMin6_lt_gamMin7_of_half_lt_pc hP hpc, h7, hle6]
    · have hS : 0 ≤ basisVec P Gam .b11b 2 ∧ 0 ≤ basisVec P Gam .b11b 3 ∧
          0 ≤ basisVec P Gam .b11b 5 + basisVec P Gam .b11b 6 := by
        have h2 := h11bF.1.mu_nonneg.2.2.1; have h3 := h11bF.1.mu_nonneg.2.2.2
        have h5 := h11bF.1.h_nonneg.2.1; have h6 := h11bF.1.h_nonneg.2.2.1
        rw [basisState_def, vecToState_muC] at h2; rw [basisState_def, vecToState_muN] at h3
        rw [basisState_def, vecToState_h2C] at h5; rw [basisState_def, vecToState_h2N] at h6
        exact ⟨h2, h3, add_nonneg h5 h6⟩
      have hcmp := ((b11b_le_b10b_le_b12bc hP hpc).2.2 (.inl hS)).2.1
      have hopt11 : IsOptimalComb P Gam .c11 := (isOptimalComb_iff ..).mpr
        ⟨_, h11bF, h11bF.1, fun z hz ↦ by
          rw [basisState_def, ← objDual_vecToState]
          exact (hcmp.trans_eq hobj).trans (globalOptObj_le_of_isFeasible hP hz)⟩
      have hrk := hopt.2 .c11 hopt11; simp [prefRankCovid_def] at hrk
  · rintro rfl; obtain ⟨x, hxF, hxO⟩ := (isOptimalComb_iff ..).mp hopt.1
    have h6 := comb6_reduce_aC_zero hP hlt hxF
    have hopt_val : globalOptObj P Gam = extObj678AffineInCap P Gam := by
      rw [globalOptObj_eq_objective_of_isOptimal hxO]
      exact (le_antisymm (hxO.2 _ h6.1.1.1) h6.2.1).trans
        ((extPt6_obj_eq hP Gam).trans (extObj678AffineInCap_apply P Gam).symm)
    by_cases h7 : Gam < gamMin7 P
    · have h11aF := (aBasis_feasible_on_interval hP).2.2.1 hge15 h7
      have hlt_obj := (aBasis_vs_extObj hP (.inr (.inr ⟨rfl, rfl⟩)) h7.le).1 h7
      have hle := globalOptObj_le_of_isFeasible hP h11aF.1
      rw [basisState_def, ← objDual_vecToState, hopt_val] at hle; linarith
    · push Not at h7
      have h7F := (isFeasibleIn_extPt7_iff hP Gam).mpr ⟨h7, hlt⟩
      have hopt7 : IsOptimalComb P Gam .c7 := (isOptimalComb_iff ..).mpr
        ⟨_, h7F, h7F.1, fun z hz ↦ by
          rw [extPt7_obj_eq hP Gam, ← extObj678AffineInCap_apply P Gam, ← hopt_val]
          exact globalOptObj_le_of_isFeasible hP hz⟩
      have hrk := hopt.2 .c7 hopt7; simp [prefRankCovid_def] at hrk

private lemma prefOpt_interval_bounds {P : HospitalParams} (hP : P.WellPosed) (hpc : 1 / 2 < P.pc)
    {Gam : ℝ} (hGam : 0 ≤ Gam) (hlt : Gam < P.lam) {c : Combination}
    (hoptP : IsPrefOptimalComb prefRankCovid P Gam c) :
    (Gam < gamMaxGroupI P .b16a → prefRankCovid c = 0) ∧
    (gamMaxGroupI P .b16a ≤ Gam → Gam < gamMaxGroupI P .b14a →
      1 ≤ prefRankCovid c ∧ prefRankCovid c ≤ 3) ∧
    (gamMaxGroupI P .b14a ≤ Gam → Gam < gamMaxGroupI P .b15a →
      4 ≤ prefRankCovid c ∧ prefRankCovid c ≤ 6) ∧
    (gamMaxGroupI P .b15a ≤ Gam → Gam < gamMaxGroupI P .b13 →
      7 ≤ prefRankCovid c ∧ prefRankCovid c ≤ 9) ∧
    (gamMaxGroupI P .b13 ≤ Gam → prefRankCovid c = 10) := by
  have hopt := (isPrefOptimalComb_iff ..).mp hoptP
  obtain ⟨h16_0, h16_14, h14_15, h15_13, h13_lam⟩ := gamMaxGroupI_ordering hP hpc
  obtain ⟨h12_ext, h10_ext, h11_ext, _⟩ := aBasis_ext_and_domains hP
  have hnot15 : ¬ (c = .c1 ∨ c = .c2 ∨ c = .c3 ∨ c = .c4 ∨ c = .c5) := fun h15 ↦
    let ⟨x, hxF, _⟩ := (isOptimalComb_iff ..).mp hopt.1
    not_isFeasibleIn_one_to_five_of_lt_lam hP hlt h15 x hxF
  have hnot_c16 : gamMaxGroupI P .b16a ≤ Gam → c ≠ .c16 := fun hge hc ↦ by
    subst hc
    have := (groupI_opt_lt_gamMax hP hlt (.inl rfl) (by simpa [LinBasis.comb_def] using hopt.1)).1
    linarith
  have hnot_c14 : gamMaxGroupI P .b14a ≤ Gam → c ≠ .c14 := fun hge hc ↦ by
    subst hc
    have := (groupI_opt_lt_gamMax hP hlt (.inr (.inl rfl))
      (by simpa [LinBasis.comb_def] using hopt.1)).1
    linarith
  have hnot_c15 : gamMaxGroupI P .b15a ≤ Gam → c ≠ .c15 := fun hge hc ↦ by
    subst hc
    have := (groupI_opt_lt_gamMax hP hlt (.inr (.inr (.inl rfl)))
      (by simpa [LinBasis.comb_def] using hopt.1)).1
    linarith
  have hnot_c9 : Gam < gamMaxGroupI P .b13 → c ≠ .c9 := fun hlt13 hc ↦ by
    subst hc
    obtain ⟨b, hbc, hdom, _⟩ := opt_linComb_basis hP hlt (by simp [Combination.isLinComb_iff]) hoptP
    have hb9 : b = .b9 := by cases b <;> simp [LinBasis.comb_def] at hbc ⊢
    subst hb9
    linarith [groupII_domain_ge_gamMax hP (.inr (.inr (.inr ⟨rfl, rfl⟩))) hdom]
  have hnot_c10 : Gam < gamMaxGroupI P .b14a → c ≠ .c10 := fun hlt14 hc ↦ by
    subst hc
    obtain ⟨b, hbc, hdom, _⟩ := opt_linComb_basis hP hlt (by simp [Combination.isLinComb_iff]) hoptP
    have hb : b = .b10a ∨ b = .b10b := by cases b <;> simp [LinBasis.comb_def] at hbc ⊢
    linarith [groupII_domain_ge_gamMax hP (.inr (.inl ⟨rfl, hb⟩)) hdom]
  have hnot_c6 : Gam < gamMaxGroupI P .b14a → c ≠ .c6 := fun hlt14 hc ↦ by
    subst hc; obtain ⟨x, hxF, _⟩ := (isOptimalComb_iff ..).mp hopt.1
    have h6 := ((isFeasibleIn_extPt6_iff hP Gam).mp (comb6_reduce_aC_zero hP hlt hxF).1.1).1
    linarith [h10_ext.2.1]
  have hnot_c11 : Gam < gamMaxGroupI P .b15a → c ≠ .c11 := fun hlt15 hc ↦ by
    subst hc
    obtain ⟨b, hbc, hdom, _⟩ := opt_linComb_basis hP hlt (by simp [Combination.isLinComb_iff]) hoptP
    have hb : b = .b11a ∨ b = .b11b := by cases b <;> simp [LinBasis.comb_def] at hbc ⊢
    linarith [groupII_domain_ge_gamMax hP (.inr (.inr (.inl ⟨rfl, hb⟩))) hdom]
  have hnot_c7 : Gam < gamMaxGroupI P .b15a → c ≠ .c7 := fun hlt15 hc ↦ by
    subst hc; obtain ⟨x, hxF, _⟩ := (isOptimalComb_iff ..).mp hopt.1
    have h7 := ((isFeasibleIn_extPt7_iff hP Gam).mp (comb7_reduce_aN_zero hP hlt hxF).1.1).1
    linarith [h11_ext.2.1]
  have hnot_c15_lt : Gam < gamMaxGroupI P .b14a → c ≠ .c15 := fun hlt14 hc ↦ by
    subst hc; obtain ⟨x, hxF, hxO⟩ := (isOptimalComb_iff ..).mp hopt.1
    have hx_eq := isOptimal_c15_eq_b15a hP hlt hxF hxO
    have h0 := (groupI_opt_lt_gamMax hP hlt (.inr (.inr (.inl rfl)))
      (by simpa [LinBasis.comb_def] using hopt.1)).2
    have hS : 0 ≤ basisVec P Gam .b15a 5 + basisVec P Gam .b15a 6 := by
      have hv := stateToVec_mem_combPolytope hP (by simp [Combination.isLinComb_iff]) hxF
        (hxO.totalCap_eq_of_lt_lam hP hlt)
      rw [hx_eq, basisState_def, stateToVec_vecToState, mem_combPolytope_iff] at hv
      exact add_nonneg (hv.2.1 5) (hv.2.1 6)
    obtain ⟨h0lt, hobjlt⟩ := b14a_le_b15a hP hpc (.inr hS)
    have h14F : Combination.IsFeasibleIn P Gam .c14 (basisState P Gam .b14a) := by
      simpa [LinBasis.comb_def] using
        groupI_feasible_of_mu0_nonneg hP (.inr (.inl rfl)) hlt14 (h0.trans_lt h0lt).le
    have hle := hxO.2 _ h14F.1
    rw [hx_eq, basisState_def, basisState_def, ← objDual_vecToState, ← objDual_vecToState] at hle
    linarith
  have hnot_c13_lt : Gam < gamMaxGroupI P .b15a → c ≠ .c13 := fun hlt15 hc ↦ by
    subst hc; obtain ⟨x, hxF, hxO⟩ := (isOptimalComb_iff ..).mp hopt.1
    have hx_eq := isOptimal_c13_eq_b13 hP hlt hxF hxO
    have h0 := (groupI_opt_lt_gamMax hP hlt (.inr (.inr (.inr rfl)))
      (by simpa [LinBasis.comb_def] using hopt.1)).2
    have hS : 0 ≤ basisVec P Gam .b13 5 + basisVec P Gam .b13 6 := by
      have hv := stateToVec_mem_combPolytope hP (by simp [Combination.isLinComb_iff]) hxF
        (hxO.totalCap_eq_of_lt_lam hP hlt)
      rw [hx_eq, basisState_def, stateToVec_vecToState, mem_combPolytope_iff] at hv
      exact add_nonneg (hv.2.1 5) (hv.2.1 6)
    obtain ⟨h0lt, hobjlt⟩ := b15a_le_b13 hP (.inr hS)
    have h15F : Combination.IsFeasibleIn P Gam .c15 (basisState P Gam .b15a) := by
      simpa [LinBasis.comb_def] using
        groupI_feasible_of_mu0_nonneg hP (.inr (.inr (.inl rfl))) hlt15 (h0.trans_lt h0lt).le
    have hle := hxO.2 _ h15F.1
    rw [hx_eq, basisState_def, basisState_def, ← objDual_vecToState, ← objDual_vecToState] at hle
    linarith
  refine ⟨fun hlt16 ↦ ?_, fun hlo hhi ↦ ?_, fun hlo hhi ↦ ?_, fun hlo hhi ↦ ?_, fun hge13 ↦ ?_⟩
  · rw [c16_unique_opt_of_lt_gamMax16 hP hGam hlt16 hopt.1, prefRankCovid_def]
  · have h1 := hnot_c16 hlo; have h2 := hnot_c10 hhi; have h3 := hnot_c6 hhi
    have h4 := hnot_c15_lt hhi; have h5 := hnot_c11 (hhi.trans h14_15)
    have h6 := hnot_c7 (hhi.trans h14_15); have h7 := hnot_c13_lt (hhi.trans h14_15)
    have h8 := hnot_c9 (hhi.trans (h14_15.trans h15_13))
    cases c <;> simp [prefRankCovid_def] at hnot15 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  · have hlt13 : Gam < gamMaxGroupI P .b13 := hhi.trans h15_13
    have h1 := hnot_c16 (h16_14.le.trans hlo)
    have hge14 := prefOpt_ge14_ne_c12_c8 hP hpc hlt hoptP hlo hlt13
    have h2 := hge14.1; have h3 := hge14.2; have h4 := hnot_c14 hlo
    have h5 := hnot_c11 hhi; have h6 := hnot_c7 hhi; have h7 := hnot_c13_lt hhi
    have h8 := hnot_c9 hlt13
    cases c <;> simp [prefRankCovid_def] at hnot15 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  · have hge14 : gamMaxGroupI P .b14a ≤ Gam := h14_15.le.trans hlo
    have h1 := hnot_c16 (h16_14.le.trans hge14)
    have hge14' := prefOpt_ge14_ne_c12_c8 hP hpc hlt hoptP hge14 hhi
    have hge15' := prefOpt_ge15_ne_c10_c6 hP hpc hlt hoptP hlo hhi
    have h2 := hge14'.1; have h3 := hge14'.2; have h4 := hnot_c14 hge14
    have h5 := hge15'.1; have h6 := hge15'.2; have h7 := hnot_c15 hlo; have h8 := hnot_c9 hhi
    cases c <;> simp [prefRankCovid_def] at hnot15 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  · have h9F := (aBasis_feasible_on_interval hP).2.2.2 hge13 hlt
    have h9cap : (basisState P Gam .b9).totalCap = Gam := by
      rw [FluidState.totalCap_def, basisState_def, vecToState_muE1, vecToState_muE23,
        vecToState_muC, vecToState_muN]
      have h4 := basisVec_combEqLin hP Gam .b9 4; rw [combEqLin_4, combEqRhs_4] at h4; linarith
    obtain ⟨x, hxF, hxO⟩ := (isOptimalComb_iff ..).mp hopt.1
    have hdom := c9_permanent_dominance_of_isFeasible hP hxF.1 h9F h9cap
    have hc9 : c = .c9 := by_contra fun hne ↦ by
      linarith [hdom.2 c hne hxF.2 hlt, hxO.2 _ h9F.1]
    rw [hc9, prefRankCovid_def]

/-! ### 4. Within-Block Monotonicity and Main Preference-Order Theorems -/

private lemma within_block_monotone {P : HospitalParams} (hP : P.WellPosed) (hpc : 1 / 2 < P.pc)
    {cII cIII cI : Combination} {bI ba : LinBasis} {Glo Gmin : ℝ}
    (hblk : (cII = .c12 ∧ cIII = .c8 ∧ cI = .c14 ∧ bI = .b14a ∧ ba = .b12a ∧
        Glo = gamMaxGroupI P .b16a ∧ Gmin = gamMin8 P) ∨
      (cII = .c10 ∧ cIII = .c6 ∧ cI = .c15 ∧ bI = .b15a ∧ ba = .b10a ∧
        Glo = gamMaxGroupI P .b14a ∧ Gmin = gamMin6 P) ∨
      (cII = .c11 ∧ cIII = .c7 ∧ cI = .c13 ∧ bI = .b13 ∧ ba = .b11a ∧
        Glo = gamMaxGroupI P .b15a ∧ Gmin = gamMin7 P))
    {Gam1 Gam2 : ℝ} (hle : Gam1 ≤ Gam2) (hlt2 : Gam2 < P.lam) (hlo1 : Glo ≤ Gam1)
    (hhi2 : Gam2 < gamMaxGroupI P bI)
    {k1 k2 : Combination} (hopt1 : IsPrefOptimalComb prefRankCovid P Gam1 k1)
    (hopt2 : IsPrefOptimalComb prefRankCovid P Gam2 k2)
    (hk1 : k1 = cIII ∨ k1 = cI) (hk2 : k2 = cII ∨ k2 = cIII) (hne : k1 ≠ k2) : False := by
  rw [isPrefOptimalComb_iff] at hopt1 hopt2
  have hlt1 : Gam1 < P.lam := lt_of_le_of_lt hle hlt2
  have haffine_le : ∀ {f g : ℝ → ℝ} {sf sg a b c : ℝ},
      (∀ u v, f v - f u = (v - u) * sf) → (∀ u v, g v - g u = (v - u) * sg) →
      a ≤ b → b ≤ c → f a ≤ g a → f c ≤ g c → f b ≤ g b := by
    intro f g sf sg a b c hf hg hab hbc ha hc
    rcases eq_or_lt_of_le (hab.trans hbc) with heq | hlt
    · have : b = a := le_antisymm (hbc.trans_eq heq.symm) hab
      exact this ▸ ha
    · have h1 := hf a b; have h2 := hf a c; have h3 := hg a b; have h4 := hg a c
      have hpos : 0 < c - a := sub_pos.mpr hlt
      have hbc0 : 0 ≤ c - b := sub_nonneg.mpr hbc
      have hab0 : 0 ≤ b - a := sub_nonneg.mpr hab
      have hmul : (c - a) * (f b - g b) =
          (c - b) * (f a - g a) + (b - a) * (f c - g c) := by
        linear_combination (c - a) * (h1 - h3) - (b - a) * (h2 - h4)
      nlinarith only [hmul, hpos, hbc0, hab0, ha, hc]
  have hext_sub : ∀ u v, extObj678AffineInCap P v - extObj678AffineInCap P u =
      (v - u) * (-K678 P / D678 P) := fun u v ↦ by rw [extObj678_sub_eq]; ring
  have hbI_mem : bI = .b16a ∨ bI = .b14a ∨ bI = .b15a ∨ bI = .b13 := by
    rcases hblk with ⟨_, _, _, rfl, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _⟩ <;>
      tauto
  have hba_case : (ba = .b12a ∧ Gmin = gamMin8 P) ∨ (ba = .b10a ∧ Gmin = gamMin6 P) ∨
      (ba = .b11a ∧ Gmin = gamMin7 P) := by
    rcases hblk with ⟨_, _, _, _, rfl, _, rfl⟩ | ⟨_, _, _, _, rfl, _, rfl⟩ |
      ⟨_, _, _, _, rfl, _, rfl⟩ <;> tauto
  have hIII_feas : ∀ G, Gmin ≤ G → G < P.lam →
      ∃ x, Combination.IsFeasibleIn P G cIII x ∧ objective P x = extObj678AffineInCap P G := by
    intro G hG hGl
    rcases hblk with ⟨_, rfl, _, _, _, _, rfl⟩ | ⟨_, rfl, _, _, _, _, rfl⟩ |
      ⟨_, rfl, _, _, _, _, rfl⟩
    · exact ⟨extPt8 P G, (isFeasibleIn_extPt8_iff hP G).mpr ⟨hG, hGl⟩,
        (extPt8_obj_eq hP G).trans (extObj678AffineInCap_apply P G).symm⟩
    · exact ⟨extPt6 P G, (isFeasibleIn_extPt6_iff hP G).mpr ⟨hG, hGl⟩,
        (extPt6_obj_eq hP G).trans (extObj678AffineInCap_apply P G).symm⟩
    · exact ⟨extPt7 P G, (isFeasibleIn_extPt7_iff hP G).mpr ⟨hG, hGl⟩,
        (extPt7_obj_eq hP G).trans (extObj678AffineInCap_apply P G).symm⟩
  have hIII_opt_info : ∀ G, G < P.lam → IsOptimalComb P G cIII →
      Gmin ≤ G ∧ globalOptObj P G = extObj678AffineInCap P G := by
    intro G hGl hoptIII
    obtain ⟨x, hxF, hxO⟩ := (isOptimalComb_iff ..).mp hoptIII
    rcases hblk with ⟨_, rfl, _, _, _, _, rfl⟩ | ⟨_, rfl, _, _, _, _, rfl⟩ |
      ⟨_, rfl, _, _, _, _, rfl⟩
    · have h8 := comb8_reduce_aC_aN_zero hP hGl hxF
      exact ⟨((isFeasibleIn_extPt8_iff hP G).mp h8.1.1).1, by
        rw [globalOptObj_eq_objective_of_isOptimal hxO]
        exact (le_antisymm (hxO.2 _ h8.1.1.1) h8.2.1).trans
          ((extPt8_obj_eq hP G).trans (extObj678AffineInCap_apply P G).symm)⟩
    · have h6 := comb6_reduce_aC_zero hP hGl hxF
      exact ⟨((isFeasibleIn_extPt6_iff hP G).mp h6.1.1).1, by
        rw [globalOptObj_eq_objective_of_isOptimal hxO]
        exact (le_antisymm (hxO.2 _ h6.1.1.1) h6.2.1).trans
          ((extPt6_obj_eq hP G).trans (extObj678AffineInCap_apply P G).symm)⟩
    · have h7 := comb7_reduce_aN_zero hP hGl hxF
      exact ⟨((isFeasibleIn_extPt7_iff hP G).mp h7.1.1).1, by
        rw [globalOptObj_eq_objective_of_isOptimal hxO]
        exact (le_antisymm (hxO.2 _ h7.1.1.1) h7.2.1).trans
          ((extPt7_obj_eq hP G).trans (extObj678AffineInCap_apply P G).symm)⟩
  have hII_info : IsPrefOptimalComb prefRankCovid P Gam2 cII → ∃ b : LinBasis,
      b.comb = cII ∧ Gam2 ∈ basisDomain P b ∧ Gam1 ∈ basisDomain P b ∧
      objDual P (basisVec P Gam2 b) = globalOptObj P Gam2 ∧
      -K678 P / D678 P ≤ objDual P (basisDir P b) := by
    intro hoptII
    have hlin : cII.IsLinComb := by
      rcases hblk with ⟨rfl, _, _, _, _, _, _⟩ | ⟨rfl, _, _, _, _, _, _⟩ |
        ⟨rfl, _, _, _, _, _, _⟩ <;> simp [Combination.isLinComb_iff]
    obtain ⟨b, hbc, hdom2, hobj2⟩ := opt_linComb_basis hP hlt2 hlin hoptII
    have hslope : -K678 P / D678 P ≤ objDual P (basisDir P b) := by
      rcases hblk with ⟨rfl, _, _, _, _, _, _⟩ | ⟨rfl, _, _, _, _, _, _⟩ |
        ⟨rfl, _, _, _, _, _, _⟩ <;> cases b <;> simp [LinBasis.comb_def] at hbc
      · exact (aBasis_ext_and_domains hP).1.2.2.le
      · exact (bcBasis_dir_props hP (.inl rfl)).1
      · exact (bcBasis_dir_props hP (.inr (.inl rfl))).1
      · exact (aBasis_ext_and_domains hP).2.1.2.2.le
      · exact (bcBasis_dir_props hP (.inr (.inr (.inl rfl)))).1
      · exact (aBasis_ext_and_domains hP).2.2.1.2.2.le
      · exact (bcBasis_dir_props hP (.inr (.inr (.inr rfl)))).1
    have hdom1 : Gam1 ∈ basisDomain P b := by
      have hGlo_dom : Glo ∈ basisDomain P b := by
        rcases hblk with ⟨rfl, _, _, rfl, _, rfl, _⟩ | ⟨rfl, _, _, rfl, _, rfl, _⟩ |
          ⟨rfl, _, _, rfl, _, rfl, _⟩ <;> cases b <;> simp [LinBasis.comb_def] at hbc
        · exact (groupI_groupII_coinc hP (.inl ⟨rfl, .inl rfl⟩)).2
        · exact (groupI_groupII_coinc hP (.inl ⟨rfl, .inr (.inl rfl)⟩)).2
        · exact (groupI_groupII_coinc hP (.inl ⟨rfl, .inr (.inr rfl)⟩)).2
        · exact (groupI_groupII_coinc hP (.inr (.inl ⟨rfl, .inl rfl⟩))).2
        · exact (groupI_groupII_coinc hP (.inr (.inl ⟨rfl, .inr rfl⟩))).2
        · exact (groupI_groupII_coinc hP (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))).2
        · exact (groupI_groupII_coinc hP (.inr (.inr (.inl ⟨rfl, .inr rfl⟩)))).2
      rcases eq_or_lt_of_le (hlo1.trans hle) with heq | hlt_e
      · have : Gam1 = Glo := le_antisymm (hle.trans_eq heq.symm) hlo1
        exact this ▸ hGlo_dom
      · set t := (Gam1 - Glo) / (Gam2 - Glo)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo1) (sub_pos.mpr hlt_e).le
        have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt_e)).mpr (by linarith)
        have hcomb : Gam1 = (1 - t) * Glo + t * Gam2 := by
          dsimp [t]; field_simp [(sub_pos.mpr hlt_e).ne']; ring
        rw [hcomb]
        exact convex_basisDomain P b hGlo_dom hdom2 (sub_nonneg.mpr ht1) ht0 (by ring)
    exact ⟨b, hbc, hdom2, hdom1, hobj2, hslope⟩
  have hrk_II_III : prefRankCovid cII < prefRankCovid cIII := by
    rcases hblk with ⟨rfl, rfl, _, _, _, _, _⟩ | ⟨rfl, rfl, _, _, _, _, _⟩ |
      ⟨rfl, rfl, _, _, _, _, _⟩ <;> simp [prefRankCovid_def]
  have hrk_II_I : prefRankCovid cII < prefRankCovid cI := by
    rcases hblk with ⟨rfl, _, rfl, _, _, _, _⟩ | ⟨rfl, _, rfl, _, _, _, _⟩ |
      ⟨rfl, _, rfl, _, _, _, _⟩ <;> simp [prefRankCovid_def]
  have hrk_III_I : prefRankCovid cIII < prefRankCovid cI := by
    rcases hblk with ⟨_, rfl, rfl, _, _, _, _⟩ | ⟨_, rfl, rfl, _, _, _, _⟩ |
      ⟨_, rfl, rfl, _, _, _, _⟩ <;> simp [prefRankCovid_def]
  rcases hk1 with h1eq | h1eq
  · subst k1
    rcases hk2 with h2eq | h2eq
    · subst k2
      obtain ⟨hGmin1, hval1⟩ := hIII_opt_info Gam1 hlt1 hopt1.1
      obtain ⟨b, _, _, hdom1, hobj2, hslope⟩ := hII_info ((isPrefOptimalComb_iff ..).mpr hopt2)
      have hle1 : extObj678AffineInCap P Gam1 ≤ objDual P (basisVec P Gam1 b) :=
        hval1 ▸ globalOptObj_le_basisVec hP hdom1
      have hsub_b := objDual_basisVec_sub P b Gam1 Gam2
      have hsub_e := extObj678_sub_eq P Gam1 Gam2
      have hle2 : extObj678AffineInCap P Gam2 ≤ globalOptObj P Gam2 := by
        rw [← hobj2]; nlinarith only [hle1, hsub_b, hsub_e, hslope, hle]
      obtain ⟨y, hyF, hyObj⟩ := hIII_feas Gam2 (hGmin1.trans hle) hlt2
      have hoptIII2 : IsOptimalComb P Gam2 cIII := (isOptimalComb_iff ..).mpr ⟨y, hyF, hyF.1,
        fun z hz ↦ hyObj.symm ▸ hle2.trans (globalOptObj_le_of_isFeasible hP hz)⟩
      have := hopt2.2 cIII hoptIII2; omega
    · exact hne h2eq.symm
  · subst k1
    have hcbI : bI.comb = cI := by
      rcases hblk with ⟨_, _, rfl, rfl, _, _, _⟩ | ⟨_, _, rfl, rfl, _, _, _⟩ |
        ⟨_, _, rfl, rfl, _, _, _⟩ <;> rw [LinBasis.comb_def]
    have hI1 := groupI_opt_lt_gamMax hP hlt1 hbI_mem (hcbI.symm ▸ hopt1.1)
    have hdirI := groupI_dir_props hP hbI_mem
    have h0_2 : 0 ≤ basisVec P Gam2 bI 0 := by
      have hsub := basisVec_apply_sub P bI Gam1 Gam2 0
      nlinarith only [hI1.2, hdirI.2.2.2.2.2.1, hsub, hle]
    have hIF2 : Combination.IsFeasibleIn P Gam2 cI (basisState P Gam2 bI) :=
      hcbI ▸ groupI_feasible_of_mu0_nonneg hP hbI_mem hhi2 h0_2
    have hval1 : objDual P (basisVec P Gam1 bI) = globalOptObj P Gam1 := by
      obtain ⟨x1, hx1F, hx1O⟩ := (isOptimalComb_iff ..).mp hopt1.1
      have hxeq : x1 = basisState P Gam1 bI := by
        rcases hblk with ⟨_, _, rfl, rfl, _, _, _⟩ | ⟨_, _, rfl, rfl, _, _, _⟩ |
          ⟨_, _, rfl, rfl, _, _, _⟩
        · exact isOptimal_c14_eq_b14a hP hlt1 hx1F hx1O
        · exact isOptimal_c15_eq_b15a hP hlt1 hx1F hx1O
        · exact isOptimal_c13_eq_b13 hP hlt1 hx1F hx1O
      rw [globalOptObj_eq_objective_of_isOptimal hx1O, hxeq, basisState_def, ← objDual_vecToState]
    have hI_at_Gmax_lt_ext :
        objDual P (basisVec P (gamMaxGroupI P bI) bI) <
          extObj678AffineInCap P (gamMaxGroupI P bI) := by
      obtain ⟨_, h10, h11, h9⟩ := aBasis_ext_and_domains hP
      rcases hblk with ⟨_, _, _, rfl, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _⟩ | ⟨_, _, _, rfl, _, _, _⟩
      · rw [(groupI_groupII_coinc hP (.inr (.inl ⟨rfl, .inl rfl⟩))).1]
        exact (aBasis_vs_extObj hP (.inr (.inl ⟨rfl, rfl⟩)) h10.2.1.le).1 h10.2.1
      · rw [(groupI_groupII_coinc hP (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))).1]
        exact (aBasis_vs_extObj hP (.inr (.inr ⟨rfl, rfl⟩)) h11.2.1.le).1 h11.2.1
      · rw [(groupI_groupII_coinc hP (.inr (.inr (.inr ⟨rfl, rfl⟩)))).1]
        have hsub9 := objDual_basisVec_sub P .b9 (gamMaxGroupI P .b13) P.lam
        have hsubE := extObj678_sub_eq P (gamMaxGroupI P .b13) P.lam
        have hlam9 : objDual P (basisVec P P.lam .b9) = 0 := by
          rw [h9.1, objDual_apply]; simp only [Matrix.cons_val]; ring
        have hlamE : extObj678AffineInCap P P.lam = 0 := by
          rw [extObj678AffineInCap_apply]; ring
        nlinarith only [hsub9, hsubE, hlam9, hlamE, h9.2.1, h9.2.2]
    have hI_le_ext_1 : objDual P (basisVec P Gam1 bI) ≤ extObj678AffineInCap P Gam1 := by
      by_cases hG1 : Gmin ≤ Gam1
      · obtain ⟨y1, hy1F, hy1Obj⟩ := hIII_feas Gam1 hG1 hlt1
        rw [hval1, ← hy1Obj]; exact globalOptObj_le_of_isFeasible hP hy1F.1
      · push Not at hG1
        have hbaF : Combination.IsFeasibleIn P Gam1 ba.comb (basisState P Gam1 ba) := by
          rcases hblk with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩ |
            ⟨_, _, _, rfl, rfl, rfl, rfl⟩
          · simpa [LinBasis.comb_def] using (aBasis_feasible_on_interval hP).1 hlo1 hG1
          · simpa [LinBasis.comb_def] using (aBasis_feasible_on_interval hP).2.1 hlo1 hG1
          · simpa [LinBasis.comb_def] using (aBasis_feasible_on_interval hP).2.2.1 hlo1 hG1
        have hle1 : objDual P (basisVec P Gam1 bI) ≤ objDual P (basisVec P Gam1 ba) := by
          rw [hval1]
          have := globalOptObj_le_of_isFeasible hP hbaF.1
          rwa [basisState_def, ← objDual_vecToState] at this
        exact hle1.trans ((aBasis_vs_extObj hP hba_case hG1.le).1 hG1).le
    rcases hk2 with h2eq | h2eq
    · subst k2
      obtain ⟨b, hbc, hdom2, hdom1, hobj2, _⟩ := hII_info ((isPrefOptimalComb_iff ..).mpr hopt2)
      have hle1 : objDual P (basisVec P Gam1 bI) ≤ objDual P (basisVec P Gam1 b) :=
        hval1 ▸ globalOptObj_le_basisVec hP hdom1
      have hle2 : objDual P (basisVec P Gam2 bI) ≤ globalOptObj P Gam2 := by
        rw [← hobj2]
        by_cases hba_eq : b = ba
        · subst hba_eq
          have hGam2_le_Gmin : Gam2 ≤ Gmin := aBasis_domain_le_gamMin hP hba_case hdom2
          by_cases hGmin_lt : Gmin < gamMaxGroupI P bI
          · have hI_at_Gmin : objDual P (basisVec P Gmin bI) ≤ objDual P (basisVec P Gmin b) := by
              rw [(aBasis_vs_extObj hP hba_case le_rfl).2 rfl]
              exact haffine_le (objDual_basisVec_sub P bI) hext_sub
                (hle.trans hGam2_le_Gmin) hGmin_lt.le hI_le_ext_1 hI_at_Gmax_lt_ext.le
            exact haffine_le (objDual_basisVec_sub P bI) (objDual_basisVec_sub P b)
              hle hGam2_le_Gmin hle1 hI_at_Gmin
          · push Not at hGmin_lt
            have hI_at_Gmax_le_ba :
                objDual P (basisVec P (gamMaxGroupI P bI) bI) ≤
                  objDual P (basisVec P (gamMaxGroupI P bI) b) := by
              obtain ⟨_, h10, h11, h9⟩ := aBasis_ext_and_domains hP
              rcases hblk with ⟨_, _, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl, rfl, rfl⟩ |
                ⟨_, _, _, rfl, rfl, rfl, rfl⟩
              · rw [(groupI_groupII_coinc hP (.inr (.inl ⟨rfl, .inl rfl⟩))).1]
                have h10aF := (aBasis_feasible_on_interval hP).2.1 le_rfl h10.2.1
                have hv3 : 0 ≤ basisVec P (gamMaxGroupI P .b14a) .b10a 3 := by
                  have := h10aF.1.mu_nonneg.2.2.2; rwa [basisState_def, vecToState_muN] at this
                exact ((b11a_le_b10a_le_b12a hP hpc).2 hv3).1
              · rw [(groupI_groupII_coinc hP (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))).1]
                have h11aF := (aBasis_feasible_on_interval hP).2.2.1 le_rfl h11.2.1
                have hS : 0 ≤ basisVec P (gamMaxGroupI P .b15a) .b11a 5 +
                    basisVec P (gamMaxGroupI P .b15a) .b11a 6 := by
                  have h5 := h11aF.1.h_nonneg.2.1; have h6 := h11aF.1.h_nonneg.2.2.1
                  rw [basisState_def, vecToState_h2C] at h5
                  rw [basisState_def, vecToState_h2N] at h6
                  exact add_nonneg h5 h6
                exact ((b11a_le_b10a_le_b12a hP hpc).1 (.inl hS)).2.le
              · rw [(groupI_groupII_coinc hP (.inr (.inr (.inr ⟨rfl, rfl⟩)))).1]
                have h9F := (aBasis_feasible_on_interval hP).2.2.2 le_rfl h9.2.1
                have h9cap : (basisState P (gamMaxGroupI P .b13) .b9).totalCap =
                    gamMaxGroupI P .b13 := by
                  rw [FluidState.totalCap_def, basisState_def, vecToState_muE1, vecToState_muE23,
                    vecToState_muC, vecToState_muN]
                  have h4 := basisVec_combEqLin hP (gamMaxGroupI P .b13) .b9 4
                  rw [combEqLin_4, combEqRhs_4] at h4; linarith
                rcases eq_or_lt_of_le hGmin_lt with heq | hlt7
                · have h7 := (aBasis_vs_extObj hP (.inr (.inr ⟨rfl, rfl⟩)) le_rfl).2 rfl
                  rw [← heq] at h7; rw [h7]
                  rw [← (groupI_groupII_coinc hP (.inr (.inr (.inr ⟨rfl, rfl⟩)))).1]
                  exact hI_at_Gmax_lt_ext.le
                · have h11aF := (aBasis_feasible_on_interval hP).2.2.1
                    (gamMaxGroupI_ordering hP hpc).2.2.2.1.le hlt7
                  have hdom := c9_permanent_dominance_of_isFeasible hP h11aF.1 h9F h9cap
                  have hlt_obj := hdom.2 .c11 (by decide) h11aF.2 h9.2.1
                  rw [basisState_def, basisState_def, ← objDual_vecToState, ← objDual_vecToState]
                    at hlt_obj
                  exact hlt_obj.le
            exact haffine_le (objDual_basisVec_sub P bI) (objDual_basisVec_sub P b)
              hle hhi2.le hle1 hI_at_Gmax_le_ba
        · have hsl_bc : -kappaVec P 0 < objDual P (basisDir P b) := by
            rcases hblk with ⟨rfl, _, _, _, rfl, _, _⟩ | ⟨rfl, _, _, _, rfl, _, _⟩ |
              ⟨rfl, _, _, _, rfl, _, _⟩ <;> cases b <;> simp [LinBasis.comb_def] at hbc
            · exact absurd rfl hba_eq
            · exact (bcBasis_dir_props hP (.inl rfl)).2.1
            · exact (bcBasis_dir_props hP (.inr (.inl rfl))).2.1
            · exact absurd rfl hba_eq
            · exact (bcBasis_dir_props hP (.inr (.inr (.inl rfl)))).2.1
            · exact absurd rfl hba_eq
            · exact (bcBasis_dir_props hP (.inr (.inr (.inr rfl)))).2.1
          have hsubI := objDual_basisVec_sub P bI Gam1 Gam2
          have hsubb := objDual_basisVec_sub P b Gam1 Gam2
          nlinarith only [hle1, hsubI, hsubb, hdirI.2.2.2.2.2.2.1, hsl_bc, hle]
      have hoptI2 : IsOptimalComb P Gam2 cI := (isOptimalComb_iff ..).mpr ⟨_, hIF2, hIF2.1,
        fun z hz ↦ by
          rw [basisState_def, ← objDual_vecToState]
          exact hle2.trans (globalOptObj_le_of_isFeasible hP hz)⟩
      have := hopt2.2 cI hoptI2; omega
    · subst k2
      obtain ⟨_, hval2⟩ := hIII_opt_info Gam2 hlt2 hopt2.1
      have hle2 : objDual P (basisVec P Gam2 bI) ≤ extObj678AffineInCap P Gam2 :=
        haffine_le (objDual_basisVec_sub P bI) hext_sub
          hle hhi2.le hI_le_ext_1 hI_at_Gmax_lt_ext.le
      have hoptI2 : IsOptimalComb P Gam2 cI := (isOptimalComb_iff ..).mpr ⟨_, hIF2, hIF2.1,
        fun z hz ↦ by
          rw [basisState_def, ← objDual_vecToState]
          exact (hle2.trans_eq hval2.symm).trans (globalOptObj_le_of_isFeasible hP hz)⟩
      have := hopt2.2 cI hoptI2; omega

/-- Theorem `thm: preference order` (`P(covid) > 1/2`, left panel of Table `tab: preforder`):
under Footnote 3 tie-breaking, the optimal congestion combination moves monotonically along
`16 → 12 → 8 → 14 → 10 → 6 → 15 → 11 → 7 → 13 → 9 → 1` as total capacity `Gam` increases. -/
theorem thm_preference_order_covid {P : HospitalParams} (hP : P.WellPosed) (hpc : 1 / 2 < P.pc)
    {Gam1 Gam2 : ℝ} (hGam1 : 0 ≤ Gam1) (hle : Gam1 ≤ Gam2) {k1 k2 : Combination}
    (hopt1 : IsPrefOptimalComb prefRankCovid P Gam1 k1)
    (hopt2 : IsPrefOptimalComb prefRankCovid P Gam2 k2) :
    prefRankCovid k1 ≤ prefRankCovid k2 := by
  by_cases h2lam : P.lam ≤ Gam2
  · have hopt1_lam : IsOptimalComb P Gam2 .c1 := (isOptimalComb_iff ..).mpr
      ⟨fullCapOptState P, fullCapOptState_isFeasibleIn_c1 hP h2lam,
        fullCapOptState_isOptimal hP h2lam⟩
    have h11 : 11 ≤ prefRankCovid k2 := by
      simpa [prefRankCovid_def] using (isPrefOptimalComb_iff ..).mp hopt2 |>.2 .c1 hopt1_lam
    have hle11 : prefRankCovid k1 ≤ 11 := by cases k1 <;> simp [prefRankCovid_def]
    omega
  · push Not at h2lam
    have h1lam : Gam1 < P.lam := lt_of_le_of_lt hle h2lam
    have hGam2 : 0 ≤ Gam2 := hGam1.trans hle
    have hb1 := prefOpt_interval_bounds hP hpc hGam1 h1lam hopt1
    have hb2 := prefOpt_interval_bounds hP hpc hGam2 h2lam hopt2
    by_contra hlt; push Not at hlt
    by_cases h2_16 : Gam2 < gamMaxGroupI P .b16a
    · have := hb1.1 (lt_of_le_of_lt hle h2_16); have := hb2.1 h2_16; omega
    push Not at h2_16
    by_cases h2_14 : Gam2 < gamMaxGroupI P .b14a
    · have h2r := hb2.2.1 h2_16 h2_14
      by_cases h1_16 : Gam1 < gamMaxGroupI P .b16a
      · have := hb1.1 h1_16; omega
      push Not at h1_16
      have h1r := hb1.2.1 h1_16 (lt_of_le_of_lt hle h2_14)
      have hk1 : k1 = .c8 ∨ k1 = .c14 := by
        cases k1 <;> simp [prefRankCovid_def] at h1r h2r hlt ⊢; omega
      have hk2 : k2 = .c12 ∨ k2 = .c8 := by
        cases k2 <;> simp [prefRankCovid_def] at h1r h2r hlt ⊢; omega
      exact within_block_monotone hP hpc (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hle h2lam h1_16
        h2_14 hopt1 hopt2 hk1 hk2 (fun h ↦ by subst h; omega)
    push Not at h2_14
    by_cases h2_15 : Gam2 < gamMaxGroupI P .b15a
    · have h2r := hb2.2.2.1 h2_14 h2_15
      by_cases h1_14 : Gam1 < gamMaxGroupI P .b14a
      · by_cases h1_16 : Gam1 < gamMaxGroupI P .b16a
        · have := hb1.1 h1_16; omega
        · have := hb1.2.1 (not_lt.mp h1_16) h1_14; omega
      push Not at h1_14
      have h1r := hb1.2.2.1 h1_14 (lt_of_le_of_lt hle h2_15)
      have hk1 : k1 = .c6 ∨ k1 = .c15 := by
        cases k1 <;> simp [prefRankCovid_def] at h1r h2r hlt ⊢; omega
      have hk2 : k2 = .c10 ∨ k2 = .c6 := by
        cases k2 <;> simp [prefRankCovid_def] at h1r h2r hlt ⊢; omega
      exact within_block_monotone hP hpc (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) hle h2lam
        h1_14 h2_15 hopt1 hopt2 hk1 hk2 (fun h ↦ by subst h; omega)
    push Not at h2_15
    by_cases h2_13 : Gam2 < gamMaxGroupI P .b13
    · have h2r := hb2.2.2.2.1 h2_15 h2_13
      by_cases h1_15 : Gam1 < gamMaxGroupI P .b15a
      · by_cases h1_14 : Gam1 < gamMaxGroupI P .b14a
        · by_cases h1_16 : Gam1 < gamMaxGroupI P .b16a
          · have := hb1.1 h1_16; omega
          · have := hb1.2.1 (not_lt.mp h1_16) h1_14; omega
        · have := hb1.2.2.1 (not_lt.mp h1_14) h1_15; omega
      push Not at h1_15
      have h1r := hb1.2.2.2.1 h1_15 (lt_of_le_of_lt hle h2_13)
      have hk1 : k1 = .c7 ∨ k1 = .c13 := by
        cases k1 <;> simp [prefRankCovid_def] at h1r h2r hlt ⊢; omega
      have hk2 : k2 = .c11 ∨ k2 = .c7 := by
        cases k2 <;> simp [prefRankCovid_def] at h1r h2r hlt ⊢; omega
      exact within_block_monotone hP hpc (.inr (.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) hle h2lam
        h1_15 h2_13 hopt1 hopt2 hk1 hk2 (fun h ↦ by subst h; omega)
    · push Not at h2_13
      have h2r := hb2.2.2.2.2 h2_13
      have h1le10 : prefRankCovid k1 ≤ 10 := by
        by_cases h1_13 : Gam1 < gamMaxGroupI P .b13
        · by_cases h1_15 : Gam1 < gamMaxGroupI P .b15a
          · by_cases h1_14 : Gam1 < gamMaxGroupI P .b14a
            · by_cases h1_16 : Gam1 < gamMaxGroupI P .b16a
              · have := hb1.1 h1_16; omega
              · have := hb1.2.1 (not_lt.mp h1_16) h1_14; omega
            · have := hb1.2.2.1 (not_lt.mp h1_14) h1_15; omega
          · have := hb1.2.2.2.1 (not_lt.mp h1_15) h1_13; omega
        · have := hb1.2.2.2.2 (not_lt.mp h1_13); omega
      omega

/-- Theorem `thm: preference order` (`P(covid) < 1/2`, right panel of Table `tab: preforder`):
derived from `thm_preference_order_covid` by exact Covid/Non-Covid clinic-swap symmetry. -/
theorem thm_preference_order_nonCovid {P : HospitalParams} (hP : P.WellPosed) (hpc : P.pc < 1 / 2)
    {Gam1 Gam2 : ℝ} (hGam1 : 0 ≤ Gam1) (hle : Gam1 ≤ Gam2) {k1 k2 : Combination}
    (hopt1 : IsPrefOptimalComb prefRankNonCovid P Gam1 k1)
    (hopt2 : IsPrefOptimalComb prefRankNonCovid P Gam2 k2) :
    prefRankNonCovid k1 ≤ prefRankNonCovid k2 := by
  have hP' : P.swapClinics.WellPosed := hP.swapClinics
  have hpc' : 1 / 2 < P.swapClinics.pc := by rw [HospitalParams.swapClinics_pc]; linarith
  have hconv : ∀ (G : ℝ) (c : Combination), IsPrefOptimalComb prefRankNonCovid P G c →
      IsPrefOptimalComb prefRankCovid P.swapClinics G c.swapClinics := by
    intro G c hc
    rw [isPrefOptimalComb_iff] at hc ⊢
    refine ⟨isOptimalComb_swapClinics_iff.mpr hc.1, fun c' hc' ↦ ?_⟩
    have hc'' : IsOptimalComb P G c'.swapClinics := by
      simpa [Combination.swapClinics_swapClinics] using
        isOptimalComb_swapClinics_iff.mp (by simpa [Combination.swapClinics_swapClinics] using hc')
    simpa [prefRankCovid_swapClinics, prefRankNonCovid_swapClinics] using hc.2 c'.swapClinics hc''
  simpa [prefRankCovid_swapClinics] using
    thm_preference_order_covid hP' hpc' hGam1 hle (hconv Gam1 k1 hopt1) (hconv Gam2 k2 hopt2)

/-- Combined statement of Theorem `thm: preference order` (`tab: preforder`) covering both
`P(covid) > 1/2` and `P(covid) < 1/2`. -/
theorem thm_preference_order {P : HospitalParams} (hP : P.WellPosed) :
    (1 / 2 < P.pc → ∀ {Gam1 Gam2 : ℝ}, 0 ≤ Gam1 → Gam1 ≤ Gam2 → ∀ {k1 k2 : Combination},
      IsPrefOptimalComb prefRankCovid P Gam1 k1 → IsPrefOptimalComb prefRankCovid P Gam2 k2 →
      prefRankCovid k1 ≤ prefRankCovid k2) ∧
    (P.pc < 1 / 2 → ∀ {Gam1 Gam2 : ℝ}, 0 ≤ Gam1 → Gam1 ≤ Gam2 → ∀ {k1 k2 : Combination},
      IsPrefOptimalComb prefRankNonCovid P Gam1 k1 → IsPrefOptimalComb prefRankNonCovid P Gam2 k2 →
      prefRankNonCovid k1 ≤ prefRankNonCovid k2) :=
  ⟨fun hpc _ _ h1 hle _ _ ho1 ho2 ↦ thm_preference_order_covid hP hpc h1 hle ho1 ho2,
   fun hpc _ _ h1 hle _ _ ho1 ho2 ↦ thm_preference_order_nonCovid hP hpc h1 hle ho1 ho2⟩

end

end Papers.arxiv_2207_05016
