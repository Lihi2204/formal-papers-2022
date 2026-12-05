module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.ReductionCompleteness
public import Papers.arxiv_2204_13143.ReductionPropagation
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of the 3-SAT Reduction and NP-Hardness (Theorem 5, `arXiv:2204.13143`)

Completes the soundness (NO) direction of the polynomial-time reduction `reduceThreeSAT` and
proves Theorem 5 of Hillberg–Krohn–Pahlow (`arXiv:2204.13143`, Section 3):

1. Proves (`forced_clause_sat`) that whichever guard sees the clause target `c₃(r)` must be a
   literal-consistent gadget guard in round `r`, yielding `ψ.eval (forcedAssign fc) = true`.
2. Proves `reduceThreeSAT_soundness`, `reduceThreeSAT_mem_iff`, and **Theorem 5**
   (`monotoneHalfGuardProblem_npHard`).

## Main results

* `Papers.arxiv_2204_13143.forced_clause_sat`: every clause target `c₃(r)` forces a satisfied
  literal under `forcedAssign fc`.
* `Papers.arxiv_2204_13143.reduceThreeSAT_soundness`: soundness of `reduceThreeSAT`.
* `Papers.arxiv_2204_13143.reduceThreeSAT_mem_iff`: exact many-one reduction equivalence.
* `Papers.arxiv_2204_13143.monotoneHalfGuardProblem_npHard`: **Theorem 5** — half-guarding
  an `x`-monotone polygon with point guards is NP-hard (`Cslib.Complexity.NPHard`).

## References

* Hannah Miller Hillberg, Erik Krohn, Alex Pahlow, *On the Complexity of Half-Guarding Monotone
  Polygons*, arXiv:2204.13143, Section 3, Theorem 5.
-/

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL Cslib.Complexity

public section

/-! ### Clause Satisfaction from `c₃(r)` Visibility -/

/-- The clause target `c₃(r)` in round `r` can only be seen by a literal-consistent gadget guard
in round `r`, witnessing that clause `r` evaluates to `true` under `forcedAssign fc`. -/
theorem forced_clause_sat {n : ℕ} {ψ : CNF ℕ} {hn : 1 ≤ n} {hm : 1 ≤ ψ.length}
    {G : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcov : IsHalfGuardCover (redChains n ψ hn hm).toSimplePolygon G)
    (fc : ForcedCover hn hm G) (r : Fin ψ.length) :
    ∃ k : Fin n,
      (forcedAssign fc (redVarAt n r.1 k.1) = true ∧
        redLitInClause ψ r.1 (redVarAt n r.1 k.1) true = true) ∨
      (forcedAssign fc (redVarAt n r.1 k.1) = false ∧
        redLitInClause ψ r.1 (redVarAt n r.1 k.1) false = true) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hH := redH_cast n
  have hSP := redSPin_cast hn
  have hη0 := redEta_pos hn
  have hη1 := redEta_le hn
  have hα0 := redAlpha_pos hn
  have hα2 := redAlpha_mul_sq hn
  have hδ0 := redDeltaH_pos hn
  have hC3 := xC3R_eq (n := n) (r := r.1) hn
  have hst_all := forced_gadget_states hcov fc
  have hηH1 : (redEta n : ℝ) * (redH n : ℝ) ≤ 1 := by
    rw [redEta_mul_H hn, div_le_one (by positivity)]; nlinarith only [h1]
  have hsH_eta : gadSH n * (redEta n : ℝ) ≤ 1 := by
    have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
      have := redDeltaH_mul_sq hn; nlinarith only [this, hδ0, h1]
    have hm' := mul_le_mul_of_nonneg_right
      (by simp only [gadSH_eq]; nlinarith only [hδ1, h1] : gadSH n ≤ 501 * (n : ℝ) ^ 2) hη0.le
    nlinarith only [hm', hηH1, hH, hη0]
  set c3 : EuclideanSpace ℝ (Fin 2) := mkPlane (xC3R n r.1) (yLoc r.1 (-(redH n : ℝ)))
  have hc3_mem : (xC3R n r.1, yLoc r.1 (-(redH n : ℝ))) ∈ (roundMainQ n ψ r.1).map qToR := by
    have h0 : clauseMainQ n r.1 ∈ roundMainQ n ψ r.1 := by simp [roundMainQ_eq]
    convert List.mem_map_of_mem h0 using 1
    simp [clauseMainQ_eq, qToR_redPtQ, xC3R_val]
  have hc3_reg : c3 ∈ (redChains n ψ hn hm).region := mem_region_of_mem_roundMain hn hm r.2 hc3_mem
  obtain ⟨g, hgG, hsees⟩ :=
    ((isHalfGuardCover_iff _ _).mp hcov).2 c3
      ((redChains n ψ hn hm).polygonRegion_toSimplePolygon ▸ hc3_reg)
  obtain ⟨s, rfl⟩ := fc.surj g hgG
  have hgb := fc.x_bounds s
  have hle_C3 : (fc.guardOf s) 0 ≤ xC3R n r.1 := by
    have := ((halfSees_iff _ _ _).mp hsees).2.2.1; simpa [c3] using this
  -- Step 1: `s` cannot be in round `> r`
  have hnot_gt : ¬ (∃ r' : Fin ψ.length, r.1 < r'.1 ∧
      (s = .anc r' ∨ (∃ k, s = .g1 r' k) ∨ (∃ k, s = .g2 r' k))) := by
    rintro ⟨r', hr', hs'⟩
    have hstep : (redPOf n r.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n r'.1 : ℝ) := by
      rw [redPOf_cast, redPOf_cast]
      have : (r.1 : ℝ) + 1 ≤ (r'.1 : ℝ) := by exact_mod_cast hr'
      nlinarith only [this, hSP, h1]
    rcases hs' with rfl | ⟨k', rfl⟩ | ⟨k', rfl⟩
    · simp only [slotLo_eq] at hgb; nlinarith only [hle_C3, hgb.1, hstep, hC3, hSP, h1]
    · have hbx' := gadBx_eq (n := n) (r := r'.1) k'.2
      have hk0 : (0 : ℝ) ≤ (k'.1 : ℝ) := Nat.cast_nonneg _
      simp only [slotLo_eq] at hgb; nlinarith only [hle_C3, hgb.1, hstep, hbx', hk0, hC3, hSP, h1]
    · have hbx' := gadBx_eq (n := n) (r := r'.1) k'.2
      have hk0 : (0 : ℝ) ≤ (k'.1 : ℝ) := Nat.cast_nonneg _
      simp only [slotLo_eq] at hgb; nlinarith only [hle_C3, hgb.1, hstep, hbx', hk0, hC3, hSP, h1]
  -- Step 2: `s` cannot be `.anc r` (blocked by `bx(r, 0)` on `mainCh(r)`)
  have hnot_anc : s ≠ .anc r := by
    rintro rfl
    have hyA_hi := forced_anc_bounds hcov fc r
    have hyA := yAncR_eq hn
    have hbx0 := gadBx_eq (n := n) (r := r.1) (k := 0) (by omega)
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at hbx0
    have hby0 : gadBy0 n 0 = -(redH n : ℝ) + 1 / 100 := by
      simp only [gadBy0_eq]; simp only [Nat.sub_zero]; nlinarith only [hα2]
    have hdt0 := gadDT_bounds (ψ := ψ) (r := r.1) hn (by omega : 0 < n)
    have hv0 := (gadgetMain_vertices_mem_roundMain (n := n) (ψ := ψ) (r := r.1)
      (by omega : 0 < n)).1
    simp only [slotLo_eq, slotHi_eq] at hgb
    have hblk := halfSees_main_blocker hn hm r.2 hv0 hsees
      (by nlinarith only [hgb.2, hbx0, hη1, h1])
      (by simp only [c3, mkPlane_zero]; nlinarith only [hbx0, hC3, h1])
    simp only [c3, mkPlane_zero, mkPlane_one, yLoc_yLoc] at hblk
    have hden : 0 < xC3R n r.1 - (fc.guardOf (.anc r)) 0 := by nlinarith only [hgb.2, hC3, hη1, h1]
    -- Now check ray from `gAnc(r)` to `c3(r)` at `bx(r, 0)`!
    have hmul := mul_le_mul_of_nonneg_right hblk hden.le
    have hsimp : (yLoc r.1 ((fc.guardOf (.anc r)) 1) +
        (-(redH n : ℝ) - yLoc r.1 ((fc.guardOf (.anc r)) 1)) *
          ((gadBx n r.1 0 - (fc.guardOf (.anc r)) 0) /
            (xC3R n r.1 - (fc.guardOf (.anc r)) 0))) *
        (xC3R n r.1 - (fc.guardOf (.anc r)) 0) =
        yLoc r.1 ((fc.guardOf (.anc r)) 1) * (xC3R n r.1 - gadBx n r.1 0) +
          (-(redH n : ℝ)) * (gadBx n r.1 0 - (fc.guardOf (.anc r)) 0) := by
      field_simp [hden.ne']; ring
    have hdx_rem : xC3R n r.1 - gadBx n r.1 0 = 2000 * (n : ℝ) ^ 2 := by
      linarith only [hC3, hbx0]
    have h1' : yLoc r.1 ((fc.guardOf (.anc r)) 1) * (xC3R n r.1 - gadBx n r.1 0) ≤
        (-(redH n : ℝ) + 21 / 1000) * (2000 * (n : ℝ) ^ 2) := by
      rw [hdx_rem]
      exact mul_le_mul_of_nonneg_right (by linarith only [hyA_hi, hyA]) (by positivity)
    simp only [gadYT_eq] at hmul
    have hlow : (-(redH n : ℝ) + 1 / 100) * (xC3R n r.1 - (fc.guardOf (.anc r)) 0) ≤
        (gadBy0 n 0 + gadDT n ψ r.1 0) * (xC3R n r.1 - (fc.guardOf (.anc r)) 0) :=
      mul_le_mul_of_nonneg_right (by linarith only [hby0, hdt0.1]) hden.le
    have hsplit : (-(redH n : ℝ) + 1 / 100) * (xC3R n r.1 - (fc.guardOf (.anc r)) 0) =
        (-(redH n : ℝ)) * (xC3R n r.1 - gadBx n r.1 0) +
          (-(redH n : ℝ)) * (gadBx n r.1 0 - (fc.guardOf (.anc r)) 0) +
          (1 / 100) * (xC3R n r.1 - (fc.guardOf (.anc r)) 0) := by ring
    rw [hdx_rem] at hsplit
    nlinarith only [hmul, hsimp, h1', hlow, hsplit, hdx_rem, hgb.1, hgb.2, hbx0, hC3, hη1, h1]
  -- Step 3: `s` cannot be before round `r` (`no_skip_round`, `g1_false_blocked_next_round`,
  -- or `pinhole_blocks_cross` at `(P_r, 30 * n)`!)
  have hs_cur_round : ∃ k : Fin n, s = .g1 r k ∨ s = .g2 r k := by
    by_cases hr0 : r.1 = 0
    · have hP0 : (redPOf n r.1 : ℝ) = 0 := by rw [hr0]; simp [redPOf_cast]
      cases s with
      | left =>
        have hX0 := redX0_cast n
        have hg0 : (fc.guardOf .left) 0 = -(redX0 n : ℝ) - 1000 := le_antisymm hgb.2 hgb.1
        have hreg := (redChains n ψ hn hm).mem_region_iff.mp (fc.guardOf_mem_region .left)
        have hg1_eq : (fc.guardOf .left) 1 = -(redH n : ℝ) := by
          have hL : (redChains n ψ hn hm).xL = -(redX0 n : ℝ) - 1000 := redChains_xL n ψ hn hm
          have hpt : (redChains n ψ hn hm).leftPt.2 = -(redH n : ℝ) := by
            rw [← (redChains n ψ hn hm).floor_getElem_zero_eq_leftPt]
            simp [redChains_floor, redFloorQ_eq, redLeftPtQ_eq, qToR_eq]
          rw [hg0, ← hL, (redChains n ψ hn hm).floorFun_xL, (redChains n ψ hn hm).ceilFun_xL,
            hpt] at hreg
          linarith only [hreg.2.2.1, hreg.2.2.2]
        have hv0 : ((0 : ℝ), yLoc r.1 (yAncR n)) ∈ (roundMainQ n ψ r.1).map qToR := by
          have h0 : redPtQ r.1 (redPOf n r.1)
              (-redH n + 2 * redAlpha n * (n : ℚ) * (n : ℚ)) ∈ roundMainQ n ψ r.1 := by
            simp [roundMainQ_eq, anchorMainQ_eq]
          convert List.mem_map_of_mem h0 using 1
          simp only [qToR_redPtQ, hP0, yAncR_val, Rat.cast_add, Rat.cast_neg, Rat.cast_mul,
            Rat.cast_ofNat, Rat.cast_natCast]
          exact Prod.ext rfl (congrArg (yLoc r.1) (by ring))
        have hblk := halfSees_main_blocker hn hm r.2 hv0 hsees
          (by nlinarith only [hg0, hX0, h1])
          (by simp only [c3, mkPlane_zero]; nlinarith only [hC3, hP0, h1])
        simp only [c3, mkPlane_zero, mkPlane_one, yLoc_eq, hr0, ↓reduceIte, hg1_eq] at hblk
        have hyA := yAncR_eq hn; linarith only [hblk, hyA]
      | start v =>
        have hsb := forced_start_bounds hcov fc v; dsimp only at hsb
        have hXv := redXOf_bounds v.2
        have hg_ltP : (fc.guardOf (.start v)) 0 < (redPOf n r.1 : ℝ) := by
          rw [hP0]; nlinarith only [hsb.2.1, hXv.1, hη1, h1]
        have h1n : 1 / (1000 * (n : ℝ)) ≤ 1 := by
          rw [div_le_one (by linarith only [h1])]; linarith only [h1]
        have hPg_le : (redPOf n r.1 : ℝ) - (fc.guardOf (.start v)) 0 ≤ 20000 * (n : ℝ) ^ 2 + 1 := by
          rw [hP0]; linarith only [hsb.1, hXv.2, h1n]
        have hgy_ge : (redH n : ℝ) - 1 ≤ yLoc r.1 ((fc.guardOf (.start v)) 1) := by
          simp only [yLoc_eq, hr0, ↓reduceIte]; exact hsb.2.2.1
        have hqP : c3 0 - (redPOf n r.1 : ℝ) = 20000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) := by
          simp only [c3, mkPlane_zero]; linarith only [hC3]
        have h1' : ((redH n : ℝ) - 1) * (20000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ)) ≤
            yLoc r.1 ((fc.guardOf (.start v)) 1) * (c3 0 - (redPOf n r.1 : ℝ)) := by
          rw [hqP]; exact mul_le_mul_of_nonneg_right hgy_ge (by positivity)
        have h2' : (-(redH n : ℝ)) * (20000 * (n : ℝ) ^ 2 + 1) ≤
            yLoc r.1 (c3 1) * ((redPOf n r.1 : ℝ) - (fc.guardOf (.start v)) 0) := by
          simp only [c3, mkPlane_one, yLoc_yLoc]
          exact mul_le_mul_of_nonpos_left hPg_le (by nlinarith only [hH, h1])
        have hdx_le : c3 0 - (fc.guardOf (.start v)) 0 ≤ 40000 * (n : ℝ) ^ 2 + 1401 * (n : ℝ) := by
          linarith only [hqP, hPg_le, h1]
        exact absurd hsees (fun h ↦ pinhole_blocks_cross hn hm r.2 hg_ltP
          (by nlinarith only [hqP, h1]) (by nlinarith only [h1', h2', hH, hdx_le, h1]) h)
      | anc r' =>
        rcases eq_or_lt_of_le (Nat.zero_le r'.1) with h0 | hgt
        · exact absurd (congrArg RedSlot.anc (Fin.ext (h0.symm.trans hr0.symm))) hnot_anc
        · exact absurd ⟨r', by omega, Or.inl rfl⟩ hnot_gt
      | g1 r' k' =>
        rcases eq_or_lt_of_le (Nat.zero_le r'.1) with h0 | hgt
        · have hrr : r' = r := Fin.ext (h0.symm.trans hr0.symm); subst hrr
          exact ⟨k', Or.inl rfl⟩
        · exact absurd ⟨r', by omega, Or.inr (Or.inl ⟨k', rfl⟩)⟩ hnot_gt
      | g2 r' k' =>
        rcases eq_or_lt_of_le (Nat.zero_le r'.1) with h0 | hgt
        · have hrr : r' = r := Fin.ext (h0.symm.trans hr0.symm); subst hrr
          exact ⟨k', Or.inr rfl⟩
        · exact absurd ⟨r', by omega, Or.inr (Or.inr ⟨k', rfl⟩)⟩ hnot_gt
    · have hr1 : 1 ≤ r.1 := by omega
      set rp : Fin ψ.length := ⟨r.1 - 1, by omega⟩
      have hreq : r.1 = rp.1 + 1 := by dsimp only [rp]; omega
      have hPr_diff : (redPOf n r.1 : ℝ) - (redPOf n rp.1 : ℝ) = (redSPin n : ℝ) := by
        conv_lhs => rw [hreq]
        rw [redPOf_cast, redPOf_cast]; push_cast; ring
      have hc3_geP : (redPOf n r.1 : ℝ) ≤ c3 0 := by
        simp only [c3, mkPlane_zero]; nlinarith only [hC3, h1]
      by_cases hskip : (fc.guardOf s) 0 ≤ (redPOf n rp.1 : ℝ) + 100 * (n : ℝ)
      · exact absurd hsees (no_skip_round hn hm hr1 r.2 hskip hc3_geP)
      push Not at hskip
      cases s with
      | left =>
        have hX0 := redX0_cast n
        have hPp : 0 ≤ (redPOf n rp.1 : ℝ) := by rw [redPOf_cast, hSP]; positivity
        simp only [slotHi_eq] at hgb; exfalso; nlinarith only [hskip, hgb.2, hPp, hX0, h1]
      | start v' =>
        have hXv' := redXOf_bounds v'.2
        have hPp : 0 ≤ (redPOf n rp.1 : ℝ) := by rw [redPOf_cast, hSP]; positivity
        simp only [slotHi_eq] at hgb; exfalso; nlinarith only [hskip, hgb.2, hPp, hXv'.1, hη1, h1]
      | anc r' =>
        rcases lt_trichotomy r'.1 r.1 with hlt | heq | hgt
        · have hP' : (redPOf n r'.1 : ℝ) ≤ (redPOf n rp.1 : ℝ) := by
            rw [redPOf_cast, redPOf_cast]
            have : (r'.1 : ℝ) ≤ (rp.1 : ℝ) := by
              exact_mod_cast (by dsimp only [rp]; omega : r'.1 ≤ rp.1)
            nlinarith only [this, hSP, h1]
          simp only [slotHi_eq] at hgb; exfalso; linarith only [hskip, hgb.2, hP', hη1, h1]
        · exact absurd (congrArg RedSlot.anc (Fin.ext heq)) hnot_anc
        · exact absurd ⟨r', hgt, Or.inl rfl⟩ hnot_gt
      | g1 r' jp =>
        rcases lt_trichotomy r'.1 r.1 with hlt | heq | hgt
        · rcases lt_or_eq_of_le (by dsimp only [rp]; omega : r'.1 ≤ rp.1) with hltp | heqp
          · have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n rp.1 : ℝ) := by
              rw [redPOf_cast, redPOf_cast]
              have : (r'.1 : ℝ) + 1 ≤ (rp.1 : ℝ) := by exact_mod_cast hltp
              nlinarith only [this, hSP, h1]
            have hbx' := gadBx_eq (n := n) (r := r'.1) jp.2
            have hjp_le : (jp.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast jp.2
            simp only [slotHi_eq] at hgb
            exfalso; nlinarith only [hskip, hgb.2, hstep, hbx', hjp_le, hSP, hη1, h1]
          · have hrr : r' = rp := Fin.ext heqp; subst hrr
            have hst := hst_all rp jp
            by_cases hbt : forcedAssign fc (redVarAt n rp.1 jp.1) = true
            · simp only [hbt, ↓reduceIte] at hst
              have hbyp := gadBy0_bounds hn jp.2
              have hdtp := gadDT_bounds (ψ := ψ) (r := rp.1) hn jp.2
              have hbxp := gadBx_eq (n := n) (r := rp.1) jp.2
              have hjp0 : (0 : ℝ) ≤ (jp.1 : ℝ) := Nat.cast_nonneg _
              have hjp_le : (jp.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast jp.2
              have hsG_eta : gadSG n ψ rp.1 jp.1 * (redEta n : ℝ) ≤ 1 := by
                have hm' := mul_le_mul_of_nonneg_right
                  (gad_internal_slope_bounds (ψ := ψ) (r := rp.1) hn jp.2).2.2.2.2.2 hη0.le
                nlinarith only [hm', hηH1, hH, h1]
              have hy_flip : yLoc r.1 ((fc.guardOf (.g1 rp jp)) 1) =
                  -yLoc rp.1 ((fc.guardOf (.g1 rp jp)) 1) := by
                conv_lhs => rw [hreq]
                exact yLoc_succ rp.1 _
              have hgy_ge : (redH n : ℝ) - 2 ≤ yLoc r.1 ((fc.guardOf (.g1 rp jp)) 1) := by
                rw [hy_flip]; simp only [gadgetInTrueState_iff, gadYT_eq] at hst
                linarith only [hst.2.2.2.1, hbyp.2, hdtp.2, hsG_eta]
              have hg_ltP : (fc.guardOf (.g1 rp jp)) 0 < (redPOf n r.1 : ℝ) := by
                nlinarith only [hst.2.1, hPr_diff, hSP, hbxp, hjp_le, hη1, h1]
              have hPg_le :
                  (redPOf n r.1 : ℝ) - (fc.guardOf (.g1 rp jp)) 0 ≤ 20000 * (n : ℝ) ^ 2 := by
                nlinarith only [hst.1, hPr_diff, hSP, hbxp, hjp0, h1]
              have hqP : c3 0 - (redPOf n r.1 : ℝ) = 20000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) := by
                simp only [c3, mkPlane_zero]; linarith only [hC3]
              have h1' : ((redH n : ℝ) - 2) * (20000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ)) ≤
                  yLoc r.1 ((fc.guardOf (.g1 rp jp)) 1) * (c3 0 - (redPOf n r.1 : ℝ)) := by
                rw [hqP]; exact mul_le_mul_of_nonneg_right hgy_ge (by positivity)
              have h2' : (-(redH n : ℝ)) * (20000 * (n : ℝ) ^ 2) ≤
                  yLoc r.1 (c3 1) * ((redPOf n r.1 : ℝ) - (fc.guardOf (.g1 rp jp)) 0) := by
                simp only [c3, mkPlane_one, yLoc_yLoc]
                exact mul_le_mul_of_nonpos_left hPg_le (by nlinarith only [hH, h1])
              have hdx_le : c3 0 - (fc.guardOf (.g1 rp jp)) 0 ≤
                  40000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) := by linarith only [hqP, hPg_le]
              exact absurd hsees (fun h ↦ pinhole_blocks_cross hn hm r.2 hg_ltP
                (by nlinarith only [hqP, h1]) (by nlinarith only [h1', h2', hH, hdx_le, h1]) h)
            · simp only [hbt] at hst
              exact absurd hsees (fun h ↦ g1_false_blocked_next_round fc r hr1 jp hst hc3_geP
                (by simp only [c3, mkPlane_one, yLoc_yLoc]; nlinarith only [hH, h1]) h)
        · have hrr : r' = r := Fin.ext heq; subst hrr; exact ⟨jp, Or.inl rfl⟩
        · exact absurd ⟨r', hgt, Or.inr (Or.inl ⟨jp, rfl⟩)⟩ hnot_gt
      | g2 r' jp =>
        rcases lt_trichotomy r'.1 r.1 with hlt | heq | hgt
        · rcases lt_or_eq_of_le (by dsimp only [rp]; omega : r'.1 ≤ rp.1) with hltp | heqp
          · have hstep : (redPOf n r'.1 : ℝ) + (redSPin n : ℝ) ≤ (redPOf n rp.1 : ℝ) := by
              rw [redPOf_cast, redPOf_cast]
              have : (r'.1 : ℝ) + 1 ≤ (rp.1 : ℝ) := by exact_mod_cast hltp
              nlinarith only [this, hSP, h1]
            have hbx' := gadBx_eq (n := n) (r := r'.1) jp.2
            have hjp_le : (jp.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast jp.2
            simp only [slotHi_eq] at hgb
            exfalso; nlinarith only [hskip, hgb.2, hstep, hbx', hjp_le, hSP, hη1, h1]
          · have hrr : r' = rp := Fin.ext heqp; subst hrr
            have hst := hst_all rp jp
            have hbyp := gadBy0_bounds hn jp.2
            have hbxp := gadBx_eq (n := n) (r := rp.1) jp.2
            have hjp0 : (0 : ℝ) ≤ (jp.1 : ℝ) := Nat.cast_nonneg _
            have hjp_le : (jp.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast jp.2
            have hy_flip : yLoc r.1 ((fc.guardOf (.g2 rp jp)) 1) =
                -yLoc rp.1 ((fc.guardOf (.g2 rp jp)) 1) := by
              conv_lhs => rw [hreq]
              exact yLoc_succ rp.1 _
            have hg_box2 : gadBx n rp.1 jp.1 ≤ (fc.guardOf (.g2 rp jp)) 0 ∧
                (fc.guardOf (.g2 rp jp)) 0 ≤ gadBx n rp.1 jp.1 + 600 * (n : ℝ) + (redEta n : ℝ) ∧
                (redH n : ℝ) - 3 ≤ yLoc r.1 ((fc.guardOf (.g2 rp jp)) 1) := by
              by_cases hbt : forcedAssign fc (redVarAt n rp.1 jp.1) = true
              · simp only [hbt, ↓reduceIte] at hst
                refine ⟨by linarith only [hst.2.2.2.2.1, h1],
                  by linarith only [hst.2.2.2.2.2.1], ?_⟩
                rw [hy_flip]; simp only [gadgetInTrueState_iff, gadYv11_eq] at hst
                linarith only [hst.2.2.2.2.2.2, hbyp.2, hsH_eta, h1]
              · simp only [hbt] at hst
                have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
                  have := redDeltaH_mul_sq hn; nlinarith only [this, hδ0, h1]
                have hδ_div : (redDeltaH n : ℝ) / (486 * (n : ℝ)) ≤ 1 := by
                  rw [div_le_one (by linarith only [h1])]; linarith only [hδ1, h1]
                refine ⟨by linarith only [hst.2.2.2.1, hδ_div, h1], hst.2.2.2.2.1, ?_⟩
                rw [hy_flip]; simp only [gadgetInFalseState_iff] at hst
                linarith only [hst.2.2.2.2.2.2, hbyp.2, hδ1, hsH_eta]
            have hg_ltP : (fc.guardOf (.g2 rp jp)) 0 < (redPOf n r.1 : ℝ) := by
              nlinarith only [hg_box2.2.1, hPr_diff, hSP, hbxp, hjp_le, hη1, h1]
            have hPg_le : (redPOf n r.1 : ℝ) - (fc.guardOf (.g2 rp jp)) 0 ≤
                20000 * (n : ℝ) ^ 2 := by
              nlinarith only [hg_box2.1, hPr_diff, hSP, hbxp, hjp0, h1]
            have hqP : c3 0 - (redPOf n r.1 : ℝ) = 20000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) := by
              simp only [c3, mkPlane_zero]; linarith only [hC3]
            have h1' : ((redH n : ℝ) - 3) * (20000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ)) ≤
                yLoc r.1 ((fc.guardOf (.g2 rp jp)) 1) * (c3 0 - (redPOf n r.1 : ℝ)) := by
              rw [hqP]; exact mul_le_mul_of_nonneg_right hg_box2.2.2 (by positivity)
            have h2' : (-(redH n : ℝ)) * (20000 * (n : ℝ) ^ 2) ≤
                yLoc r.1 (c3 1) * ((redPOf n r.1 : ℝ) - (fc.guardOf (.g2 rp jp)) 0) := by
              simp only [c3, mkPlane_one, yLoc_yLoc]
              exact mul_le_mul_of_nonpos_left hPg_le (by nlinarith only [hH, h1])
            have hdx_le : c3 0 - (fc.guardOf (.g2 rp jp)) 0 ≤
                40000 * (n : ℝ) ^ 2 + 1400 * (n : ℝ) := by linarith only [hqP, hPg_le]
            exact absurd hsees (fun h ↦ pinhole_blocks_cross hn hm r.2 hg_ltP
              (by nlinarith only [hqP, h1]) (by nlinarith only [h1', h2', hH, hdx_le, h1]) h)
        · have hrr : r' = r := Fin.ext heq; subst hrr; exact ⟨jp, Or.inr rfl⟩
        · exact absurd ⟨r', hgt, Or.inr (Or.inr ⟨jp, rfl⟩)⟩ hnot_gt
  -- Step 4: `s` is `.g1 r k` or `.g2 r k`! Check literal satisfaction!
  rcases hs_cur_round with ⟨k, hs_k⟩
  refine ⟨k, ?_⟩
  have hst := hst_all r k
  have hbx := gadBx_eq (n := n) (r := r.1) k.2
  have hby := gadBy0_bounds hn k.2
  have hvertsM := gadgetMain_vertices_mem_roundMain (n := n) (ψ := ψ) (r := r.1) k.2
  have hnk_ge : (1 : ℝ) ≤ ((n - k.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - k.1)
  have hnk_le : ((n - k.1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - k.1 ≤ n)
  have hC3_sub_bx : xC3R n r.1 - gadBx n r.1 k.1 = 2000 * (n : ℝ) * ((n - k.1 : ℕ) : ℝ) := by
    have hsub : ((n - k.1 : ℕ) : ℝ) = (n : ℝ) - (k.1 : ℝ) := by
      rw [Nat.cast_sub (by omega : k.1 ≤ n)]
    rw [hC3, hbx, hsub]; ring
  by_cases hbt : forcedAssign fc (redVarAt n r.1 k.1) = true
  · simp only [hbt, ↓reduceIte] at hst
    rcases hs_k with rfl | rfl
    · -- `g1(r, k) ∈ R_T`: if `pos_in_c = false`, blocked by `xF = (bx + 600*n, by0)`!
      left; refine ⟨hbt, ?_⟩
      by_contra hpos_ne
      have hpos_f : redLitInClause ψ r.1 (redVarAt n r.1 k.1) true = false :=
        Bool.eq_false_iff.mpr hpos_ne
      have hblk := halfSees_main_blocker hn hm r.2 hvertsM.2.2.2.2.1 hsees
        (by linarith only [hst.2.1, hη1, h1])
        (by simp only [c3, mkPlane_zero]; nlinarith only [hC3_sub_bx, hnk_ge, h1])
      simp only [c3, mkPlane_zero, mkPlane_one, yLoc_yLoc] at hblk
      have hyT_eq : gadYT n ψ r.1 k.1 = gadBy0 n k.1 := by
        simp only [gadYT_eq, gadDT_eq]; simp [hpos_f]
      have hsG_eta : gadSG n ψ r.1 k.1 * (redEta n : ℝ) ≤ (redAlpha n : ℝ) / 100000 := by
        have hsl := (gad_internal_slope_bounds (ψ := ψ) (r := r.1) hn k.2).2.2.2.2.2
        have hm1 := mul_le_mul_of_nonneg_right hsl hη0.le
        have h1' : 4 * (n : ℝ) * (redEta n : ℝ) ≤ (redAlpha n : ℝ) / 100000 := by
          rw [redEta_cast, redAlpha_cast]
          have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
          have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1]
          have heq : 4 * (n : ℝ) * (1 / (10000000000 * (n : ℝ) ^ 4)) =
              4 / (10000000000 * (n : ℝ) ^ 3) := by field_simp [hn0]
          rw [heq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [h1, hsq]
        linarith only [hm1, h1']
      have hg1_hi : yLoc r.1 ((fc.guardOf (.g1 r k)) 1) ≤
          gadBy0 n k.1 + (redAlpha n : ℝ) / 100000 := by
        linarith only [hst.2.2.2.1, hyT_eq, hsG_eta]
      have hden_pos : 0 < xC3R n r.1 - (fc.guardOf (.g1 r k)) 0 := by
        nlinarith only [hC3_sub_bx, hst.2.1, hnk_ge, hη1, h1]
      have hden_le : xC3R n r.1 - (fc.guardOf (.g1 r k)) 0 ≤
          2000 * (n : ℝ) * ((n - k.1 : ℕ) : ℝ) := by linarith only [hC3_sub_bx, hst.1]
      have hdx_ge : 599 * (n : ℝ) ≤ gadBx n r.1 k.1 + 600 * (n : ℝ) - (fc.guardOf (.g1 r k)) 0 := by
        linarith only [hst.2.1, hη1, h1]
      have hfrac : 599 / (2000 * ((n - k.1 : ℕ) : ℝ)) ≤
          (gadBx n r.1 k.1 + 600 * (n : ℝ) - (fc.guardOf (.g1 r k)) 0) /
            (xC3R n r.1 - (fc.guardOf (.g1 r k)) 0) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith only [hdx_ge, hden_le, hnk_ge, h1]
      -- Even cleaner: write `hblk` as `(1 - t) * g1.y + t * (-H)`!
      set t := (gadBx n r.1 k.1 + 600 * (n : ℝ) - (fc.guardOf (.g1 r k)) 0) /
        (xC3R n r.1 - (fc.guardOf (.g1 r k)) 0)
      have ht_le1 : t ≤ 1 := (div_le_one hden_pos).mpr (by nlinarith only [hC3_sub_bx, hnk_ge, h1])
      have hconv : yLoc r.1 ((fc.guardOf (.g1 r k)) 1) +
          (-(redH n : ℝ) - yLoc r.1 ((fc.guardOf (.g1 r k)) 1)) * t =
          (1 - t) * yLoc r.1 ((fc.guardOf (.g1 r k)) 1) + t * (-(redH n : ℝ)) := by ring
      have h1' := mul_le_mul_of_nonneg_left hg1_hi (sub_nonneg.mpr ht_le1)
      have h2' : (1 - t) * (gadBy0 n k.1 + (redAlpha n : ℝ) / 100000) + t * (-(redH n : ℝ)) =
          gadBy0 n k.1 + (1 - t) * ((redAlpha n : ℝ) / 100000) -
            t * ((redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) ^ 2) := by
        simp only [gadBy0_eq]; ring
      have h3' : (redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) * (599 / 2000) ≤
          t * ((redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) ^ 2) := by
        have hm1 := mul_le_mul_of_nonneg_right hfrac (by positivity :
          0 ≤ (redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) ^ 2)
        have hnk0 : ((n - k.1 : ℕ) : ℝ) ≠ 0 := by linarith only [hnk_ge]
        have heq : 599 / (2000 * ((n - k.1 : ℕ) : ℝ)) *
            ((redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) ^ 2) =
            (redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) * (599 / 2000) := by
          field_simp [hnk0]
        linarith only [hm1, heq]
      have ht_nn : 0 ≤ t := div_nonneg (by linarith only [hdx_ge, h1]) hden_pos.le
      have h4' : (1 - t) * ((redAlpha n : ℝ) / 100000) ≤ (redAlpha n : ℝ) / 100000 := by
        nlinarith only [ht_nn, hα0]
      simp only [gadYF_eq] at hblk
      nlinarith only [hblk, hconv, h1', h2', h3', h4', hnk_ge, hα0]
    · -- `g2(r, k) ∈ R_AT`: both `g2` (`≤ by0 - 499*n`) and `c3` (`-H < by0`) lie below `xF`!
      exfalso
      have hblk := halfSees_main_blocker hn hm r.2 hvertsM.2.2.2.2.1 hsees
        (by linarith only [hst.2.2.2.2.2.1, hη1])
        (by simp only [c3, mkPlane_zero]; nlinarith only [hC3_sub_bx, hnk_ge, h1])
      simp only [c3, mkPlane_zero, mkPlane_one, yLoc_yLoc] at hblk
      have hg2_lt : yLoc r.1 ((fc.guardOf (.g2 r k)) 1) < gadBy0 n k.1 := by
        simp only [gadgetInTrueState_iff, gadYv11_eq] at hst
        linarith only [hst.2.2.2.2.2.2, hsH_eta, h1]
      have hc3_lt : yLoc r.1 (c3 1) < gadBy0 n k.1 := by
        simp only [c3, mkPlane_one, yLoc_yLoc]; simp only [gadBy0_eq]
        have : 0 < (redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) ^ 2 := by positivity
        linarith only [this]
      have hden_pos : 0 < c3 0 - (fc.guardOf (.g2 r k)) 0 := by
        simp only [c3, mkPlane_zero]; nlinarith only [hst.2.2.2.2.2.1, hC3_sub_bx, hnk_ge, hη1, h1]
      set t := (gadBx n r.1 k.1 + 600 * (n : ℝ) - (fc.guardOf (.g2 r k)) 0) /
        (c3 0 - (fc.guardOf (.g2 r k)) 0)
      have ht0 : 0 ≤ t := div_nonneg (by linarith only [hst.2.2.2.2.2.1, hη1]) hden_pos.le
      have ht1 : t < 1 := (div_lt_one hden_pos).mpr
        (by simp only [c3, mkPlane_zero]; nlinarith only [hC3_sub_bx, hnk_ge, h1])
      have ht_eq : t = (gadBx n r.1 k.1 + 600 * (n : ℝ) - (fc.guardOf (.g2 r k)) 0) /
          (xC3R n r.1 - (fc.guardOf (.g2 r k)) 0) := by simp only [t, c3, mkPlane_zero]
      have hconv : yLoc r.1 ((fc.guardOf (.g2 r k)) 1) +
          (-(redH n : ℝ) - yLoc r.1 ((fc.guardOf (.g2 r k)) 1)) * t =
          (1 - t) * yLoc r.1 ((fc.guardOf (.g2 r k)) 1) + t * yLoc r.1 (c3 1) := by
        have hc3y : yLoc r.1 (c3 1) = -(redH n : ℝ) := by simp only [c3, mkPlane_one, yLoc_yLoc]
        rw [hc3y]; ring
      have h1' := mul_lt_mul_of_pos_left hg2_lt (sub_pos.mpr ht1)
      have h2' := mul_le_mul_of_nonneg_left hc3_lt.le ht0
      simp only [gadYF_eq] at hblk; rw [← ht_eq] at hblk
      linarith only [hblk, hconv, h1', h2']
  · have hbf : forcedAssign fc (redVarAt n r.1 k.1) = false := Bool.eq_false_iff.mpr hbt
    simp only [hbt] at hst
    rcases hs_k with rfl | rfl
    · -- `g1(r, k) ∈ R_AF`: blocked by `xv3(r, k)`!
      exfalso
      exact g1_false_blocked_same_round fc r k hst
        (by simp only [c3, mkPlane_zero]; nlinarith only [hC3_sub_bx, hnk_ge, h1])
        (by simp only [c3, mkPlane_one, yLoc_yLoc]; linarith) hsees
    · -- `g2(r, k) ∈ R_F`: if `neg_in_c = false`, blocked by `xv14 = (bx + 605*n, by0)`!
      right; refine ⟨hbf, ?_⟩
      by_contra hneg_ne
      have hneg_f : redLitInClause ψ r.1 (redVarAt n r.1 k.1) false = false :=
        Bool.eq_false_iff.mpr hneg_ne
      have hblk := halfSees_main_blocker hn hm r.2 hvertsM.2.2.2.2.2.2 hsees
        (by linarith only [hst.2.2.2.2.1, hη1, h1])
        (by simp only [c3, mkPlane_zero]; nlinarith only [hC3_sub_bx, hnk_ge, h1])
      simp only [c3, mkPlane_zero, mkPlane_one, yLoc_yLoc] at hblk
      have hv14_eq : gadYv14 n ψ r.1 k.1 = gadBy0 n k.1 := by
        simp only [gadYv14_eq, gadYF_eq]; simp [hneg_f]
      have hsH_tight : gadSH n * (redEta n : ℝ) ≤ (redAlpha n : ℝ) / 10000 := by
        have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
          have := redDeltaH_mul_sq hn; nlinarith only [this, hδ0, h1]
        have hm1 := mul_le_mul_of_nonneg_right
          (by simp only [gadSH_eq]; linarith only [hδ1, h1] : gadSH n ≤ 501 * (n : ℝ)) hη0.le
        have h1' : 501 * (n : ℝ) * (redEta n : ℝ) ≤ (redAlpha n : ℝ) / 10000 := by
          rw [redEta_cast, redAlpha_cast]
          have hn0 : (n : ℝ) ≠ 0 := by linarith only [h1]
          have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h1]
          have heq : 501 * (n : ℝ) * (1 / (10000000000 * (n : ℝ) ^ 4)) =
              501 / (10000000000 * (n : ℝ) ^ 3) := by field_simp [hn0]
          rw [heq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [h1, hsq]
        linarith only [hm1, h1']
      have hδ_eq : (redDeltaH n : ℝ) = (redAlpha n : ℝ) / 10000 := by
        rw [redDeltaH_cast, redAlpha_cast]; ring
      have hg2_hi : yLoc r.1 ((fc.guardOf (.g2 r k)) 1) ≤
          gadBy0 n k.1 + (redAlpha n : ℝ) / 5000 := by
        linarith only [hst.2.2.2.2.2.2, hδ_eq, hsH_tight]
      have hden_pos : 0 < xC3R n r.1 - (fc.guardOf (.g2 r k)) 0 := by
        nlinarith only [hC3_sub_bx, hst.2.2.2.2.1, hnk_ge, hη1, h1]
      have hδ_div : (redDeltaH n : ℝ) / (486 * (n : ℝ)) ≤ 1 := by
        have hδ1 : (redDeltaH n : ℝ) ≤ 1 := by
          have := redDeltaH_mul_sq hn; nlinarith only [this, hδ0, h1]
        rw [div_le_one (by linarith only [h1])]; linarith only [hδ1, h1]
      have hden_le : xC3R n r.1 - (fc.guardOf (.g2 r k)) 0 ≤
          2000 * (n : ℝ) * ((n - k.1 : ℕ) : ℝ) := by
        linarith only [hC3_sub_bx, hst.2.2.2.1, hδ_div, h1]
      have hdx_ge : 4 * (n : ℝ) ≤ gadBx n r.1 k.1 + 605 * (n : ℝ) - (fc.guardOf (.g2 r k)) 0 := by
        linarith only [hst.2.2.2.2.1, hη1, h1]
      set t := (gadBx n r.1 k.1 + 605 * (n : ℝ) - (fc.guardOf (.g2 r k)) 0) /
        (xC3R n r.1 - (fc.guardOf (.g2 r k)) 0)
      have ht_ge : 4 / (2000 * ((n - k.1 : ℕ) : ℝ)) ≤ t := by
        dsimp only [t]; rw [div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith only [hdx_ge, hden_le, hnk_ge, h1]
      have ht_le1 : t ≤ 1 := (div_le_one hden_pos).mpr (by nlinarith only [hC3_sub_bx, hnk_ge, h1])
      have ht_nn : 0 ≤ t := div_nonneg (by linarith only [hdx_ge, h1]) hden_pos.le
      have hconv : yLoc r.1 ((fc.guardOf (.g2 r k)) 1) +
          (-(redH n : ℝ) - yLoc r.1 ((fc.guardOf (.g2 r k)) 1)) * t =
          (1 - t) * yLoc r.1 ((fc.guardOf (.g2 r k)) 1) + t * (-(redH n : ℝ)) := by ring
      have h1' := mul_le_mul_of_nonneg_left hg2_hi (sub_nonneg.mpr ht_le1)
      have h2' : (1 - t) * (gadBy0 n k.1 + (redAlpha n : ℝ) / 5000) + t * (-(redH n : ℝ)) =
          gadBy0 n k.1 + (1 - t) * ((redAlpha n : ℝ) / 5000) -
            t * ((redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) ^ 2) := by
        simp only [gadBy0_eq]; ring
      have h3' : (redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) / 500 ≤
          t * ((redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) ^ 2) := by
        have hm1 := mul_le_mul_of_nonneg_right ht_ge (by positivity :
          0 ≤ (redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) ^ 2)
        have hnk0 : ((n - k.1 : ℕ) : ℝ) ≠ 0 := by linarith only [hnk_ge]
        have heq : 4 / (2000 * ((n - k.1 : ℕ) : ℝ)) *
            ((redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) ^ 2) =
            (redAlpha n : ℝ) * ((n - k.1 : ℕ) : ℝ) / 500 := by
          field_simp [hnk0]; ring
        linarith only [hm1, heq]
      have h4' : (1 - t) * ((redAlpha n : ℝ) / 5000) ≤ (redAlpha n : ℝ) / 5000 := by
        nlinarith only [ht_nn, hα0]
      rw [hv14_eq] at hblk
      nlinarith only [hblk, hconv, h1', h2', h3', h4', hnk_ge, hα0]

/-! ### Soundness of `reduceThreeSAT` and Theorem 5 (`NP-Hardness`) -/

/-- Soundness of `reduceThreeSAT`: if `reduceThreeSAT φ ∈ MonotoneHalfGuardProblem`, then
`φ ∈ Cslib.Complexity.ThreeSAT`. -/
theorem reduceThreeSAT_soundness {φ : CNF ℕ}
    (hmem : reduceThreeSAT φ ∈ MonotoneHalfGuardProblem) : φ ∈ ThreeSAT := by
  by_cases hbad : !(φ.all fun c ↦ decide (c.length ≤ 3)) || φ.any List.isEmpty
  · have hno : reduceThreeSAT φ = noInstanceQ := by rw [reduceThreeSAT_eq]; simp [hbad]
    rw [hno] at hmem; exact absurd hmem noInstanceQ_not_mem
  have hwidth : ∀ c ∈ φ, c.length ≤ 3 := by
    have h1 : (φ.all fun c ↦ decide (c.length ≤ 3)) = true := by
      revert hbad; cases (φ.all fun c ↦ decide (c.length ≤ 3)) <;> simp
    intro c hc; exact of_decide_eq_true (List.all_eq_true.mp h1 c hc)
  by_cases hemp : φ.isEmpty
  · have hnil : φ = [] := List.isEmpty_iff.mp hemp
    refine ⟨hwidth, fun _ ↦ true, ?_⟩; simp [hnil, CNF.eval]
  · set ψ := (CNF.compact φ).relabel (· + 1)
    set n := (CNF.vars φ).length + 2
    have hn : 1 ≤ n := by omega
    have hm : 1 ≤ ψ.length := by
      have hne : φ ≠ [] := fun h ↦ by simp [h] at hemp
      have hlen : ψ.length = φ.length := by simp [ψ, CNF.relabel, CNF.length_compact]
      have : 0 < φ.length := List.length_pos_iff.mpr hne
      omega
    have hred_eq : reduceThreeSAT φ = (redVertsQ n ψ, redBudget n ψ.length) := by
      rw [reduceThreeSAT_eq]; simp [hbad, hemp, n, ψ]
    rw [hred_eq, mem_monotoneHalfGuardProblem_of_chains (redChains_vertList n ψ hn hm)] at hmem
    rcases hmem with ⟨G, hcard, hcov⟩
    obtain ⟨fc⟩ := forced_guard_decomposition hn hm hcov hcard
    -- Show `ψ.eval (forcedAssign fc) = true`
    have hψ_eval : ψ.eval (forcedAssign fc) = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨k, hk_sat⟩ := forced_clause_sat hcov fc ⟨r, hr⟩
      have hgetD : ψ.getD r [] = ψ[r] := by simp [List.getD_eq_getElem?_getD, hr]
      rw [Clause.eval_eq_true_iff]
      rcases hk_sat with ⟨hval, hlit⟩ | ⟨hval, hlit⟩
      · simp only [redLitInClause_eq, hgetD, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hlit
        rcases hlit with ⟨l, hl_mem, hl1, hl2⟩
        exact ⟨l, hl_mem, by simp [hl1, hl2, hval]⟩
      · simp only [redLitInClause_eq, hgetD, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hlit
        rcases hlit with ⟨l, hl_mem, hl1, hl2⟩
        exact ⟨l, hl_mem, by simp [hl1, hl2, hval]⟩
    have hcomp_sat : (CNF.compact φ).Satisfiable :=
      ⟨forcedAssign fc ∘ (· + 1), by simpa [ψ, CNF.eval_relabel] using hψ_eval⟩
    exact ⟨hwidth, (CNF.satisfiable_compact φ).mp hcomp_sat⟩

/-- Exact many-one equivalence of `reduceThreeSAT` between `ThreeSAT` and
`MonotoneHalfGuardProblem`. -/
theorem reduceThreeSAT_mem_iff (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔ reduceThreeSAT φ ∈ MonotoneHalfGuardProblem :=
  ⟨reduceThreeSAT_completeness, reduceThreeSAT_soundness⟩

/-- **Theorem 5** (`arXiv:2204.13143`, Section 3):
Deciding whether an `x`-monotone polygon admits a half-guarding point-guard set of size at most
`k` is NP-hard (under polynomial-time many-one reductions from `Cslib.Complexity.ThreeSAT`). -/
theorem monotoneHalfGuardProblem_npHard :
    NPHard encMonotoneHalfGuardInstance MonotoneHalfGuardProblem := by
  refine ThreeSAT_npHard.trans ?_
  rw [polyTimeReducible_iff_manyOneReducibleBy]
  exact ⟨reduceThreeSAT, computableInPolyTime_reduceThreeSAT, reduceThreeSAT_mem_iff⟩

end

end Papers.arxiv_2204_13143
