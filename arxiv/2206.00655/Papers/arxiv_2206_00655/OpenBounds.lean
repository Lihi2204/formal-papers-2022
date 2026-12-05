module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Gouleakis, Konstantinos Lakis,
   Golnoosh Shahkarami, "Learning-Augmented Algorithms for Online TSP on the Line",
   arXiv:2206.00655, https://arxiv.org/abs/2206.00655. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00655.ClosedLowerBound
public import Papers.arxiv_2206_00655.OpenCore

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open Online TSP Upper and Lower Bounds (Theorems 3, 4, 5, and 6)

This module proves all four main theorems of Section 4 (*Open Variant*) of Gouleakis, Lakis,
and Shahkarami, *"Learning-Augmented Algorithms for Online TSP on the Line"*
(`arXiv:2206.00655`):

* **Theorem 3 (`the:NearFirstBound`, `main.tex:173-185, 489`)**: `NEARFIRST` is
  `min { f(η), 3 }`-competitive where `f(η) = 1 + 2(1 + η)/(3 - 2η)` for `η < 2/3` and `3`
  otherwise (`5/3`-consistent, smooth, and `3`-robust).
* **Theorem 4 (`the:CompetitiveRatioOpen`, `main.tex:190-194, 524`)**: no open `LOCATIONS`
  algorithm is `(13/9 - ε)`-competitive (`1.444... - ε`), even under perfect predictions
  (`η = 0`), proved via an exact 5-request attack achieving ratio `≥ 13/9`.
* **Theorem 5 (`the:PivotBound`, `main.tex:203-215, 570`)**: `PIVOT` is
  `min { f(η, δ), 3 }`-competitive where
  `f(η, δ) = 1 + (1 + 2(δ + 3η))/(3 - 2(δ + 2η))` when `3 - 2(δ + 2η) > 0` and `3`
  otherwise (`4/3`-consistent, smooth, and `3`-robust).
* **Theorem 6 (`the:LFAttack`, `main.tex:221-225, 580`)**: no open `LF` algorithm is
  `(5/4 - ε)`-competitive (`1.25 - ε`), even under perfect predictions (`η = 0, δ = 0`).

## Main definitions

* `nearFirstBound`, `pivotBound`: the exact smoothness functions from Theorems 3 and 5.
* `openFourInst`, `openFourPred`: the 5-request `13/9` lower-bound instance family.
* `lfBaseInst`, `lfAttackInst`, `lfPred`: the `(2k + 1)`-request open `LF` attack family.

## Main results

* `theorem_NearFirstBound`: Theorem 3 (`the:NearFirstBound`).
* `theorem_CompetitiveRatioOpen`: Theorem 4 (`the:CompetitiveRatioOpen`).
* `theorem_PivotBound`: Theorem 5 (`the:PivotBound`).
* `theorem_LFAttack`: Theorem 6 (`the:LFAttack`).
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Theorem 3 (`the:NearFirstBound`) -/

/-- Smoothness function `f(η)` from Theorem 3 (`the:NearFirstBound`, `main.tex:179-182`). -/
@[expose] public noncomputable def nearFirstBound (η : ℝ) : ℝ :=
  if η < 2 / 3 then 1 + 2 * (1 + η) / (3 - 2 * η) else 3

private theorem nearFirst_LR_smooth {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (hspan : 0 < span Q) (hside : |predLeftExt P| ≤ |predRightExt P|)
    (heta_lt : eta Q P < 2 / 3) :
    openMakespan Q (runPlanTraj Q (openLRPlanner P)) ≤
      (1 + 2 * (1 + eta Q P) / (3 - 2 * eta Q P)) * openOpt Q := by
  set S := span Q
  set M := maxPredErr Q P
  set η := eta Q P
  have hM_eq : M = η * S := by
    dsimp only [η]; rw [eta_eq_div]; exact (div_mul_cancel₀ M (ne_of_gt hspan)).symm
  have hη_nn : 0 ≤ η := div_nonneg (maxPredErr_nonneg Q P) (le_of_lt hspan)
  have hden_pos : 0 < 3 - 2 * η := by linarith
  have hloc : |rightExt Q| ≥ |leftExt Q| - 2 * M := (lemma_LOCATIONS Q P).2 hside
  have h2R : (1 - 2 * η) * S ≤ 2 * |rightExt Q| := by
    have hS : S = |leftExt Q| + |rightExt Q| := rfl
    nlinarith
  obtain ⟨f, hf⟩ := exists_optFinalReq Q
  set d := |(Q.req f).pos - rightExt Q|
  have hdelay := openLR_delay Q P hf
  have hL0 : leftExt Q ≤ 0 := leftExt_nonpos Q
  have hR0 : 0 ≤ rightExt Q := rightExt_nonneg Q
  have hfL : leftExt Q ≤ (Q.req f).pos := leftExt_le Q f
  have hfR : (Q.req f).pos ≤ rightExt Q := le_rightExt Q f
  have hd_eq : d = rightExt Q - (Q.req f).pos := by
    unfold d; rw [abs_of_nonpos (sub_nonpos.mpr hfR)]; ring
  have hd_nn : 0 ≤ d := abs_nonneg _
  have hd_le_S : d ≤ S := by
    have hS := span_eq_right_sub_left Q
    linarith
  -- It suffices to prove `(3 - 2η)(M + d) ≤ 2(1 + η) openOpt Q`.
  have hkey : (3 - 2 * η) * (M + d) ≤ 2 * (1 + η) * openOpt Q := by
    rcases openOpt_final_decomp hf with hB2 | hB1
    · -- Branch 2: `openOpt Q ≥ 2|R| + |L| + (q_f - L) = 2S + |R| - d`
      have hopt_lb : 2 * S + |rightExt Q| - d ≤ openOpt Q := by
        have hS_eq : S = |leftExt Q| + |rightExt Q| := rfl
        rw [abs_of_nonpos hL0, abs_of_nonneg hR0] at hB2 hS_eq
        rw [abs_of_nonneg hR0]
        linarith
      have hdiff :
          2 * (1 + η) * (2 * S + |rightExt Q| - d) - (3 - 2 * η) * (η * S + d) =
            (1 + η) * (2 * |rightExt Q| - (1 - 2 * η) * S) + 5 * (S - d) := by ring
      have h1 : 0 ≤ (1 + η) * (2 * |rightExt Q| - (1 - 2 * η) * S) := by nlinarith
      have h2 : 0 ≤ 5 * (S - d) := by linarith
      nlinarith
    · -- Branch 1: `openOpt Q ≥ 2|L| + |R| + (R - q_f) ≥ S + d`
      have hopt_lb : S + d ≤ openOpt Q := by
        have hS_eq : S = |leftExt Q| + |rightExt Q| := rfl
        have hL_nn : 0 ≤ |leftExt Q| := abs_nonneg _
        linarith
      have hdiff :
          2 * (1 + η) * (S + d) - (3 - 2 * η) * (η * S + d) =
            (2 - η + 2 * η ^ 2) * S + (4 * η - 1) * d := by ring
      have hpos_val : 0 ≤ (2 - η + 2 * η ^ 2) * S + (4 * η - 1) * d := by
        rcases le_total 0 (4 * η - 1) with hc | hc
        · have hq : 0 ≤ 2 - η + 2 * η ^ 2 := by nlinarith [sq_nonneg (η - 1 / 4)]
          nlinarith
        · have hge : (2 - η + 2 * η ^ 2) * S + (4 * η - 1) * S ≤
              (2 - η + 2 * η ^ 2) * S + (4 * η - 1) * d := by nlinarith
          have hfac : (2 - η + 2 * η ^ 2) * S + (4 * η - 1) * S =
              (1 + 3 * η + 2 * η ^ 2) * S := by ring
          nlinarith
      nlinarith
  have hdiv : M + d ≤ 2 * (1 + η) / (3 - 2 * η) * openOpt Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  linarith

/-- **Theorem 3 (`the:NearFirstBound`, `main.tex:173-185, 489`)**:
On every instance `Q` with `span Q > 0`, `NEARFIRST` is `min { f(η), 3 }`-competitive. -/
public theorem theorem_NearFirstBound {n : ℕ} (Q : Instance n) (P : LocationsPred n)
    (hspan : 0 < span Q) :
    openMakespan Q (NEARFIRST.traj Q P) ≤ min (nearFirstBound (eta Q P)) 3 * openOpt Q := by
  have hrob := lemma_OpenRobustness_nearFirst Q P
  have hopt_nn : 0 ≤ openOpt Q := (le_of_lt hspan).trans (span_le_openOpt Q)
  by_cases hη : eta Q P < 2 / 3
  · rw [min_mul_of_nonneg _ _ hopt_nn]
    refine le_min ?_ hrob
    unfold nearFirstBound
    simp only [hη, ↓reduceIte]
    rw [NEARFIRST_traj_eq]
    split_ifs with hside
    · exact nearFirst_LR_smooth Q P hspan (le_of_lt hside) hη
    · push Not at hside
      have hspan' : 0 < span (reflectInst Q) := by rwa [span_reflect]
      have hside' : |predLeftExt (reflectPred P)| ≤ |predRightExt (reflectPred P)| := by
        rw [predLeftExt_reflect, predRightExt_reflect, abs_neg, abs_neg]; exact hside
      have hη' : eta (reflectInst Q) (reflectPred P) < 2 / 3 := by rwa [eta_reflect]
      have h := nearFirst_LR_smooth (reflectInst Q) (reflectPred P) hspan' hside' hη'
      have hrr :
          (runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P))).reflect.reflect =
          runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P)) := by
        ext t; simp [Trajectory.reflect_pos]
      rw [← openMakespan_reflect Q, hrr]
      rwa [openOpt_reflect, eta_reflect] at h
  · unfold nearFirstBound
    simp only [hη, ↓reduceIte, min_self]
    exact hrob

/-! ### Theorem 5 (`the:PivotBound`) -/

/-- Smoothness function `f(η, δ)` from Theorem 5 (`the:PivotBound`, `main.tex:208-211`). -/
@[expose] public noncomputable def pivotBound (η δ : ℝ) : ℝ :=
  if 3 - 2 * (δ + 2 * η) > 0 then
    1 + (1 + 2 * (δ + 3 * η)) / (3 - 2 * (δ + 2 * η))
  else 3

private theorem pivot_LR_smooth {n : ℕ} (Q : Instance n) (P : LFPred n)
    (hspan : 0 < span Q)
    (hpivot : (predRightExt P.toLocationsPred + predLeftExt P.toLocationsPred) / 2 ≤
      P.pred P.finalIdx)
    (hden : 3 - 2 * (delta Q P.finalIdx + 2 * eta Q P.toLocationsPred) > 0) :
    openMakespan Q (runPlanTraj Q (openLRPlanner P.toLocationsPred)) ≤
      (1 + (1 + 2 * (delta Q P.finalIdx + 3 * eta Q P.toLocationsPred)) /
        (3 - 2 * (delta Q P.finalIdx + 2 * eta Q P.toLocationsPred))) * openOpt Q := by
  set S := span Q
  set M := maxPredErr Q P.toLocationsPred
  set Δ := finalErr Q P.finalIdx
  set η := eta Q P.toLocationsPred
  set δ := delta Q P.finalIdx
  set A := δ + 2 * η
  have hM_eq : M = η * S := by
    dsimp only [η]; rw [eta_eq_div]; exact (div_mul_cancel₀ M (ne_of_gt hspan)).symm
  have hΔ_eq : Δ = δ * S := by
    dsimp only [δ]; rw [delta_eq_div]; exact (div_mul_cancel₀ Δ (ne_of_gt hspan)).symm
  have hη_nn : 0 ≤ η := div_nonneg (maxPredErr_nonneg Q P.toLocationsPred) (le_of_lt hspan)
  obtain ⟨f, hf, hf_eq⟩ := exists_optFinalReq_eq_finalErr Q P.finalIdx
  have hΔ_eq_abs : Δ = |(Q.req P.finalIdx).pos - (Q.req f).pos| := hf_eq.symm
  have hΔ_nn : 0 ≤ Δ := by rw [hΔ_eq_abs]; exact abs_nonneg _
  have hδ_nn : 0 ≤ δ := div_nonneg hΔ_nn (le_of_lt hspan)
  have hA_nn : 0 ≤ A := by unfold A; linarith
  set d := |(Q.req f).pos - rightExt Q|
  have hdelay := openLR_delay Q P.toLocationsPred hf
  have hL0 : leftExt Q ≤ 0 := leftExt_nonpos Q
  have hR0 : 0 ≤ rightExt Q := rightExt_nonneg Q
  have hfR : (Q.req f).pos ≤ rightExt Q := le_rightExt Q f
  have hd_eq : d = rightExt Q - (Q.req f).pos := by
    unfold d; rw [abs_of_nonpos (sub_nonpos.mpr hfR)]; ring
  have hd_nn : 0 ≤ d := abs_nonneg _
  -- Bound `d ≤ (1/2 + A) * S` using the pivot condition
  have hLP_ge : leftExt Q - M ≤ predLeftExt P.toLocationsPred := by
    obtain ⟨i₀, hi₀⟩ := exists_eq_predLeftExt P.toLocationsPred
    have hL_le : leftExt Q ≤ (Q.req i₀).pos := leftExt_le Q i₀
    have herr := abs_sub_pred_le_maxPredErr Q P.toLocationsPred i₀
    rw [← hi₀]
    linarith [(abs_le.mp herr).2]
  have hRP_ge : rightExt Q - M ≤ predRightExt P.toLocationsPred := by
    obtain ⟨iR, hiR⟩ := exists_eq_rightExt Q
    have hRP := le_predRightExt P.toLocationsPred iR
    have herr := abs_sub_pred_le_maxPredErr Q P.toLocationsPred iR
    rw [hiR] at herr
    linarith [(abs_le.mp herr).2]
  have hPf'_le : P.pred P.finalIdx ≤ (Q.req f).pos + Δ + M := by
    have herr := abs_sub_pred_le_maxPredErr Q P.toLocationsPred P.finalIdx
    have h1 : P.pred P.finalIdx - (Q.req P.finalIdx).pos ≤ M := by linarith [(abs_le.mp herr).1]
    have h2 : (Q.req P.finalIdx).pos - (Q.req f).pos ≤ Δ := by
      rw [hΔ_eq_abs]; exact le_abs_self _
    linarith
  have hd_le_A : d ≤ (1 / 2 + A) * S := by
    have hS_eq := span_eq_right_sub_left Q
    have hA_S : A * S = Δ + 2 * M := by unfold A; linarith
    linarith
  -- Key inequality: `(3 - 2A)(M + d) ≤ (1 + 2A + 2η) openOpt Q`
  have hkey : (3 - 2 * A) * (M + d) ≤ (1 + 2 * A + 2 * η) * openOpt Q := by
    rcases openOpt_final_decomp hf with hB2 | hB1
    · -- Branch 2: `openOpt Q ≥ 2S - d`
      have hopt_lb : 2 * S - d ≤ openOpt Q := by
        have hS_eq : S = |leftExt Q| + |rightExt Q| := rfl
        rw [abs_of_nonpos hL0, abs_of_nonneg hR0] at hB2 hS_eq
        linarith
      have hdiff :
          (1 + 2 * A + 2 * η) * (2 * S - d) - (3 - 2 * A) * (η * S + d) =
            (4 + 2 * η) * ((1 / 2 + A) * S - d) := by ring
      nlinarith
    · -- Branch 1: `openOpt Q ≥ S + d`
      have hopt_lb : S + d ≤ openOpt Q := by
        have hS_eq : S = |leftExt Q| + |rightExt Q| := rfl
        have hL_nn : 0 ≤ |leftExt Q| := abs_nonneg _
        linarith
      have hdiff :
          (1 + 2 * A + 2 * η) * (S + d) - (3 - 2 * A) * (η * S + d) =
            (1 + 2 * A - η + 2 * A * η) * S + (4 * A + 2 * η - 2) * d := by ring
      have hpos_val : 0 ≤ (1 + 2 * A - η + 2 * A * η) * S + (4 * A + 2 * η - 2) * d := by
        rcases le_total 0 (4 * A + 2 * η - 2) with hc | hc
        · have h1 : 0 ≤ 1 + 2 * A - η + 2 * A * η := by unfold A; nlinarith
          nlinarith
        · have hge : (1 + 2 * A - η + 2 * A * η) * S + (4 * A + 2 * η - 2) * ((1 / 2 + A) * S) ≤
              (1 + 2 * A - η + 2 * A * η) * S + (4 * A + 2 * η - 2) * d := by nlinarith
          have hfac :
              (1 + 2 * A - η + 2 * A * η) * S + (4 * A + 2 * η - 2) * ((1 / 2 + A) * S) =
                (2 * A + 4 * A ^ 2 + 4 * A * η) * S := by ring
          nlinarith
      nlinarith
  have hnum_eq : 1 + 2 * (δ + 3 * η) = 1 + 2 * A + 2 * η := by unfold A; ring
  have hden_eq : 3 - 2 * (δ + 2 * η) = 3 - 2 * A := by unfold A; ring
  have hdiv : M + d ≤ (1 + 2 * (δ + 3 * η)) / (3 - 2 * (δ + 2 * η)) * openOpt Q := by
    rw [hnum_eq, hden_eq, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  linarith

/-- **Theorem 5 (`the:PivotBound`, `main.tex:203-215, 570`)**:
On every instance `Q` with `span Q > 0`, `PIVOT` is `min { f(η, δ), 3 }`-competitive. -/
public theorem theorem_PivotBound {n : ℕ} (Q : Instance n) (P : LFPred n)
    (hspan : 0 < span Q) :
    openMakespan Q (PIVOT.traj Q P) ≤
      min (pivotBound (eta Q P.toLocationsPred) (delta Q P.finalIdx)) 3 * openOpt Q := by
  have hrob := lemma_OpenRobustness_pivot Q P
  have hopt_nn : 0 ≤ openOpt Q := (le_of_lt hspan).trans (span_le_openOpt Q)
  by_cases hden : 3 - 2 * (delta Q P.finalIdx + 2 * eta Q P.toLocationsPred) > 0
  · rw [min_mul_of_nonneg _ _ hopt_nn]
    refine le_min ?_ hrob
    unfold pivotBound
    simp only [hden, ↓reduceIte]
    rw [PIVOT_traj_eq]
    split_ifs with hside
    · exact pivot_LR_smooth Q P hspan (le_of_lt hside) hden
    · push Not at hside
      have hspan' : 0 < span (reflectInst Q) := by rwa [span_reflect]
      let Pr : LFPred n := reflectLFPred P
      have hPr_loc : Pr.toLocationsPred = reflectPred P.toLocationsPred := rfl
      have hside' : (predRightExt Pr.toLocationsPred + predLeftExt Pr.toLocationsPred) / 2 ≤
          Pr.pred Pr.finalIdx := by
        rw [hPr_loc, predRightExt_reflect, predLeftExt_reflect]
        change (-predLeftExt P.toLocationsPred + -predRightExt P.toLocationsPred) / 2 ≤
          -P.pred P.finalIdx
        linarith
      have hden' : 3 - 2 * (delta (reflectInst Q) Pr.finalIdx +
          2 * eta (reflectInst Q) Pr.toLocationsPred) > 0 := by
        change 3 - 2 * (delta (reflectInst Q) P.finalIdx +
          2 * eta (reflectInst Q) (reflectPred P.toLocationsPred)) > 0
        rwa [delta_reflect, eta_reflect]
      have h := pivot_LR_smooth (reflectInst Q) Pr hspan' hside' hden'
      have hrr :
          (runPlanTraj (reflectInst Q)
            (openLRPlanner (reflectPred P.toLocationsPred))).reflect.reflect =
          runPlanTraj (reflectInst Q) (openLRPlanner (reflectPred P.toLocationsPred)) := by
        ext t; simp [Trajectory.reflect_pos]
      rw [← openMakespan_reflect Q, hrr]
      rw [hPr_loc, openOpt_reflect, eta_reflect] at h
      simpa only [Pr, reflectLFPred_finalIdx, delta_reflect] using h
  · unfold pivotBound
    simp only [hden, ↓reduceIte, min_self]
    exact hrob

/-! ### Theorem 4 (`the:CompetitiveRatioOpen`, `13/9 - ε` lower bound) -/

/-- Positions of the 5-request `13/9` lower-bound instance: `0, -1, 1, -2/3, 2/3`. -/
@[expose] public noncomputable def openFourPos : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -(2 / 3)
  | ⟨4, _⟩ => 2 / 3

/-- Perfect `LOCATIONS` predictions for the 5-request `13/9` lower-bound instance. -/
@[expose] public noncomputable def openFourPred : LocationsPred 4 where
  pred := openFourPos
  pred_zero := rfl

/-- Base 5-request instance: `(0,0), (-1,1), (1,1), (-2/3, 4/3), (2/3, 4/3)`. -/
@[expose] public noncomputable def openFourBaseInst : Instance 4 where
  req
    | ⟨0, _⟩ => Request.origin
    | ⟨1, _⟩ => ⟨-1, 1, by norm_num⟩
    | ⟨2, _⟩ => ⟨1, 1, by norm_num⟩
    | ⟨3, _⟩ => ⟨-(2 / 3), 4 / 3, by norm_num⟩
    | ⟨4, _⟩ => ⟨2 / 3, 4 / 3, by norm_num⟩
  req_zero := rfl

/-- Attack 5-request instance freezing `s * (2/3)` to release time `8/3` (`s = -1` freezes
index `3`, `s = 1` freezes index `4`). -/
@[expose] public noncomputable def openFourAttackInst (s : ℝ) : Instance 4 where
  req
    | ⟨0, _⟩ => Request.origin
    | ⟨1, _⟩ => ⟨-1, 1, by norm_num⟩
    | ⟨2, _⟩ => ⟨1, 1, by norm_num⟩
    | ⟨3, _⟩ => ⟨-(2 / 3), if s < 0 then 8 / 3 else 4 / 3, by split_ifs <;> norm_num⟩
    | ⟨4, _⟩ => ⟨2 / 3, if s < 0 then 4 / 3 else 8 / 3, by split_ifs <;> norm_num⟩
  req_zero := rfl

private def openFourOptWaypoints (s : ℝ) (hs : s = -1 ∨ s = 1) : Waypoints where
  pts := [(0, 0), (1, -s), (3, s)]
  nonempty := by simp
  head_zero := rfl
  chain := by
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine List.IsChain.cons_cons ⟨by norm_num, ?_⟩
      (List.IsChain.cons_cons ⟨by norm_num, ?_⟩ (List.IsChain.singleton _))
    · simp only [sub_zero, abs_neg, habs]; norm_num
    · have : s - -s = 2 * s := by ring
      rw [this, abs_mul, habs]; norm_num

private theorem openFourAttackInst_opt_le_three (s : ℝ) (hs : s = -1 ∨ s = 1) :
    openOpt (openFourAttackInst s) ≤ 3 := by
  let W := openFourOptWaypoints s hs
  have hseg : ∀ t : ℝ, 1 ≤ t → t ≤ 3 → W.toTrajectory.pos t = s * (t - 2) := by
    intro t ht1 ht3
    have h := W.pos_of_adj [(0, 0)] [] (a := (1, -s)) (b := (3, s)) rfl ht1 ht3
    rw [h, linInterp_of_ne (by norm_num)]
    ring
  apply openOpt_le (γ := W.toTrajectory)
  refine ⟨by norm_num, fun i => ?_⟩
  rcases hs with rfl | rfl
  · fin_cases i
    · exact ⟨0, le_rfl, by norm_num, W.toTrajectory.pos_zero⟩
    · refine ⟨3, by change (1 : ℝ) ≤ 3; norm_num, le_rfl, ?_⟩
      rw [hseg 3 (by norm_num) le_rfl]; norm_num; rfl
    · refine ⟨1, by change (1 : ℝ) ≤ 1; norm_num, by norm_num, ?_⟩
      rw [hseg 1 le_rfl (by norm_num)]; norm_num; rfl
    · refine ⟨8 / 3, ?_, by norm_num, ?_⟩
      · change (if (-1 : ℝ) < 0 then 8 / 3 else 4 / 3) ≤ 8 / 3; norm_num
      · rw [hseg (8 / 3) (by norm_num) (by norm_num)]; norm_num; rfl
    · refine ⟨4 / 3, ?_, by norm_num, ?_⟩
      · change (if (-1 : ℝ) < 0 then 4 / 3 else 8 / 3) ≤ 4 / 3; norm_num
      · rw [hseg (4 / 3) (by norm_num) (by norm_num)]; norm_num; rfl
  · fin_cases i
    · exact ⟨0, le_rfl, by norm_num, W.toTrajectory.pos_zero⟩
    · refine ⟨1, by change (1 : ℝ) ≤ 1; norm_num, by norm_num, ?_⟩
      rw [hseg 1 le_rfl (by norm_num)]; norm_num; rfl
    · refine ⟨3, by change (1 : ℝ) ≤ 3; norm_num, le_rfl, ?_⟩
      rw [hseg 3 (by norm_num) le_rfl]; norm_num; rfl
    · refine ⟨4 / 3, ?_, by norm_num, ?_⟩
      · change (if (1 : ℝ) < 0 then 8 / 3 else 4 / 3) ≤ 4 / 3; norm_num
      · rw [hseg (4 / 3) (by norm_num) (by norm_num)]; norm_num; rfl
    · refine ⟨8 / 3, ?_, by norm_num, ?_⟩
      · change (if (1 : ℝ) < 0 then 4 / 3 else 8 / 3) ≤ 8 / 3; norm_num
      · rw [hseg (8 / 3) (by norm_num) (by norm_num)]; norm_num; rfl

/-- **Theorem 4 (`the:CompetitiveRatioOpen`, `main.tex:190-194, 524`)**:
For any `ε > 0`, no open online TSP algorithm under the `LOCATIONS` prediction model is
`(13/9 - ε)`-competitive (`1.444... - ε`), even with perfect predictions (`η = 0`) and
`span Q > 0`. In fact, every feasible algorithm incurs makespan `≥ (13/9) * openOpt Q` on
the 5-request attack instance. -/
public theorem theorem_CompetitiveRatioOpen (A : LocationsAlg) (hF : A.FeasibleOpen)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (Q : Instance n) (P : LocationsPred n),
      0 < span Q ∧ eta Q P = 0 ∧
      (13 / 9 - ε) * openOpt Q < openMakespan Q (A.traj Q P) := by
  let γ_base := A.traj openFourBaseInst openFourPred
  set x := γ_base.pos (4 / 3)
  set s : ℝ := if x ≤ 0 then -1 else 1
  have hs : s = -1 ∨ s = 1 := by
    unfold s; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsx_nn : 0 ≤ s * x := by
    unfold s; split_ifs with hle <;> nlinarith
  have hs_abs : |s| = 1 := by rcases hs with hs1 | hs1 <;> rw [hs1] <;> norm_num
  have hs2 : s * s = 1 := by rcases hs with hs1 | hs1 <;> rw [hs1] <;> norm_num
  let Qatk := openFourAttackInst s
  let γ_atk := A.traj Qatk openFourPred
  have hagree : γ_atk.pos (4 / 3) = x := by
    refine A.causal_strict Qatk openFourBaseInst openFourPred (t := 4 / 3)
      (fun i hi => ?_) (4 / 3) (by norm_num) le_rfl
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exfalso; dsimp [Qatk, openFourAttackInst, openFourBaseInst] at hi
      split_ifs at hi <;> rcases hi with h1 | h2 <;> linarith
    · exfalso; dsimp [Qatk, openFourAttackInst, openFourBaseInst] at hi
      split_ifs at hi <;> rcases hi with h1 | h2 <;> linarith
  have hvalid : IsOpenValid Qatk γ_atk (openMakespan Qatk γ_atk) :=
    openMakespan_valid (hF Qatk openFourPred)
  set T := openMakespan Qatk γ_atk
  -- Extract serving times of `-s`, `+s`, and frozen `s * (2/3)`
  have hex_pts :
      (∃ tOpp, 1 ≤ tOpp ∧ tOpp ≤ T ∧ γ_atk.pos tOpp = -s) ∧
      (∃ tSame, 1 ≤ tSame ∧ tSame ≤ T ∧ γ_atk.pos tSame = s) ∧
      (∃ tFroz, 8 / 3 ≤ tFroz ∧ tFroz ≤ T ∧ γ_atk.pos tFroz = s * (2 / 3)) := by
    rcases hs with hs1 | hs1
    · refine ⟨?_, ?_, ?_⟩
      · rcases hvalid.2 ⟨2, by omega⟩ with ⟨t, h1, h2, h3⟩
        exact ⟨t, h1, h2, by rw [hs1]; simpa [Qatk, openFourAttackInst] using h3⟩
      · rcases hvalid.2 ⟨1, by omega⟩ with ⟨t, h1, h2, h3⟩
        exact ⟨t, h1, h2, by rw [hs1]; simpa [Qatk, openFourAttackInst] using h3⟩
      · rcases hvalid.2 ⟨3, by omega⟩ with ⟨t, h1, h2, h3⟩
        refine ⟨t, ?_, h2, ?_⟩
        · simpa [Qatk, openFourAttackInst, hs1] using h1
        · rw [hs1]; simpa [Qatk, openFourAttackInst] using h3
    · refine ⟨?_, ?_, ?_⟩
      · rcases hvalid.2 ⟨1, by omega⟩ with ⟨t, h1, h2, h3⟩
        exact ⟨t, h1, h2, by rw [hs1]; simpa [Qatk, openFourAttackInst] using h3⟩
      · rcases hvalid.2 ⟨2, by omega⟩ with ⟨t, h1, h2, h3⟩
        exact ⟨t, h1, h2, by rw [hs1]; simpa [Qatk, openFourAttackInst] using h3⟩
      · rcases hvalid.2 ⟨4, by omega⟩ with ⟨t, h1, h2, h3⟩
        refine ⟨t, ?_, h2, ?_⟩
        · dsimp [Qatk, openFourAttackInst] at h1; rw [hs1] at h1; norm_num at h1; exact h1
        · rw [hs1]; simpa [Qatk, openFourAttackInst] using h3
  rcases hex_pts with ⟨⟨tOpp, htOpp1, htOppT, hposOpp⟩,
    ⟨tSame, htSame1, htSameT, hposSame⟩,
    ⟨tFroz, htFroz1, htFrozT, hposFroz⟩⟩
  have hdist_x_opp : |-s - x| ≥ 1 := by
    have hmul : |s * (-s - x)| = |-s - x| := by rw [abs_mul, hs_abs, one_mul]
    have hcalc : s * (-s - x) = -(1 + s * x) := by
      calc s * (-s - x) = -(s * s + s * x) := by ring
        _ = -(1 + s * x) := by rw [hs2]
    rw [← hmul, hcalc, abs_neg, abs_of_nonneg (by linarith)]
    linarith
  have hdist_opp_same : |s - (-s)| = 2 := by
    have : s - (-s) = 2 * s := by ring
    rw [this, abs_mul, hs_abs]; norm_num
  have hdist_same_opp : |-s - s| = 2 := by
    have : -s - s = -(s - (-s)) := by ring
    rw [this, abs_neg, hdist_opp_same]
  have hdist_froz_opp : |-s - s * (2 / 3)| = 5 / 3 := by
    have : -s - s * (2 / 3) = (-s) * (5 / 3) := by ring
    rw [this, abs_mul, abs_neg, hs_abs]; norm_num
  have hdist_opp_froz : |s * (2 / 3) - (-s)| = 5 / 3 := by
    have : s * (2 / 3) - (-s) = -(-s - s * (2 / 3)) := by ring
    rw [this, abs_neg, hdist_froz_opp]
  -- Prove `4/3 < tOpp`
  have htOpp_gt : 4 / 3 < tOpp := by
    by_contra hle; push Not at hle
    have d := traj_dist_le_time_diff γ_atk (by linarith) hle
    rw [hagree, hposOpp, abs_sub_comm] at d
    linarith
  -- Prove `13/3 ≤ T` in all 3 orderings
  have hT_ge : 13 / 3 ≤ T := by
    by_cases hfo : tFroz ≤ tOpp
    · have d := traj_dist_le_time_diff γ_atk (by linarith) hfo
      rw [hposFroz, hposOpp, hdist_froz_opp] at d
      linarith
    · push Not at hfo
      by_cases hso : tSame ≤ tOpp
      · have d1 := traj_dist_le_time_diff γ_atk (by linarith) hso
        have d2 := traj_dist_le_time_diff γ_atk (by linarith) (le_of_lt hfo)
        rw [hposSame, hposOpp, hdist_same_opp] at d1
        rw [hposOpp, hposFroz, hdist_opp_froz] at d2
        linarith
      · push Not at hso
        have d1 := traj_dist_le_time_diff γ_atk (by norm_num) (le_of_lt htOpp_gt)
        have d2 := traj_dist_le_time_diff γ_atk (by linarith) (le_of_lt hso)
        rw [hagree, hposOpp] at d1
        rw [hposOpp, hposSame, hdist_opp_same] at d2
        linarith
  -- Verify `span Qatk = 2`, `eta = 0`, and `openOpt Qatk = 3`
  have hL_eq : leftExt Qatk = -1 := by
    apply le_antisymm
    · calc leftExt Qatk ≤ (Qatk.req ⟨1, by omega⟩).pos := leftExt_le _ _
        _ = -1 := rfl
    · refine le_leftExt_of_forall _ fun i => ?_
      fin_cases i <;> dsimp [Qatk, openFourAttackInst] <;> norm_num [Request.origin_pos]
  have hR_eq : rightExt Qatk = 1 := by
    apply le_antisymm
    · refine rightExt_le_of_forall _ fun i => ?_
      fin_cases i <;> dsimp [Qatk, openFourAttackInst] <;> norm_num [Request.origin_pos]
    · calc (1 : ℝ) = (Qatk.req ⟨2, by omega⟩).pos := rfl
        _ ≤ rightExt Qatk := le_rightExt _ _
  have hspan : span Qatk = 2 := by rw [span_eq_right_sub_left, hL_eq, hR_eq]; norm_num
  have hM0 : maxPredErr Qatk openFourPred = 0 := by
    apply le_antisymm _ (maxPredErr_nonneg _ _)
    refine maxPredErr_le_of_forall _ _ fun i => ?_
    fin_cases i <;>
      dsimp [Qatk, openFourAttackInst, openFourPred, openFourPos] <;> simp
  have heta : eta Qatk openFourPred = 0 := by rw [eta_eq_div, hM0, zero_div]
  have hopt_le : openOpt Qatk ≤ 3 := openFourAttackInst_opt_le_three s hs
  have hopt_ge : 3 ≤ openOpt Qatk := by
    have h := min_sweep_le_openOpt Qatk
    rw [hL_eq, hR_eq] at h
    norm_num at h
    exact h
  have hopt_eq : openOpt Qatk = 3 := le_antisymm hopt_le hopt_ge
  refine ⟨4, Qatk, openFourPred, by linarith, heta, ?_⟩
  rw [hopt_eq]
  change (13 / 9 - ε) * 3 < T
  linarith

/-! ### Theorem 6 (`the:LFAttack`, `1.25 - ε` lower bound) -/

/-- Lift a `2k`-grid `LocationsPred` to an `LF` prediction with extra final request `(0, 4)`
at index `Fin.last (2 * k + 1)`. -/
@[expose] public noncomputable def lfPred (k : ℕ) : LFPred (2 * k + 1) where
  pred i := if h : i.1 < 2 * k + 1 then gridPos k ⟨i.1, h⟩ else 0
  pred_zero := by simp [gridPos_zero]
  finalIdx := Fin.last (2 * k + 1)

/-- Base `(2k + 1)`-request instance for the `1.25 - ε` open `LF` attack: `gridBaseInst k`
plus `(0, 4)` at `Fin.last (2 * k + 1)`. -/
@[expose] public noncomputable def lfBaseInst (k : ℕ) (hk : 0 < k) : Instance (2 * k + 1) where
  req i :=
    if h : i.1 < 2 * k + 1 then (gridBaseInst k hk).req ⟨i.1, h⟩
    else ⟨0, 4, by norm_num⟩
  req_zero := by simp [(gridBaseInst k hk).req_zero]

/-- Attack `(2k + 1)`-request instance for the `1.25 - ε` open `LF` attack:
`gridAttackInst k hk s r` plus `(0, 4)` at `Fin.last (2 * k + 1)`. -/
@[expose] public noncomputable def lfAttackInst (k : ℕ) (hk : 0 < k) (s r : ℝ) :
    Instance (2 * k + 1) where
  req i :=
    if h : i.1 < 2 * k + 1 then (gridAttackInst k hk s r).req ⟨i.1, h⟩
    else ⟨0, 4, by norm_num⟩
  req_zero := by simp [(gridAttackInst k hk s r).req_zero]

private theorem lfAttackInst_opt_and_final (k : ℕ) (hk : 0 < k) (s r : ℝ)
    (hs : s = -1 ∨ s = 1) :
    openOpt (lfAttackInst k hk s r) = 4 ∧
    IsOptFinalReq (lfAttackInst k hk s r) (Fin.last (2 * k + 1)) := by
  have hvalid4 : IsOpenValid (lfAttackInst k hk s r) (attackOptTraj s hs) 4 := by
    refine ⟨by norm_num, fun i => ?_⟩
    unfold lfAttackInst; dsimp only
    split_ifs with hi
    · exact attackOptTraj_serves_grid k hk s r hs ⟨i.1, hi⟩
    · exact ⟨4, le_rfl, le_rfl, attackOptTraj_pos_four s hs⟩
  have hopt_le : openOpt (lfAttackInst k hk s r) ≤ 4 := openOpt_le hvalid4
  have hlast_req : (lfAttackInst k hk s r).req (Fin.last (2 * k + 1)) = ⟨0, 4, by norm_num⟩ := by
    unfold lfAttackInst; dsimp only
    have hnot : ¬ ((Fin.last (2 * k + 1)).1 < 2 * k + 1) := by simp
    simp only [hnot, ↓reduceDIte]
  have hopt_ge : 4 ≤ openOpt (lfAttackInst k hk s r) := by
    have h := rel_le_openOpt (lfAttackInst k hk s r) (Fin.last (2 * k + 1))
    rw [hlast_req] at h; exact h
  have hopt_eq : openOpt (lfAttackInst k hk s r) = 4 := le_antisymm hopt_le hopt_ge
  refine ⟨hopt_eq, attackOptTraj s hs, ?_, ?_, ?_⟩
  · rwa [hopt_eq]
  · rw [hopt_eq, hlast_req]; exact attackOptTraj_pos_four s hs
  · rw [hopt_eq, hlast_req]

private theorem lfAttack_open_makespan_gt (k : ℕ) (hk : 0 < k)
    (γ_base γ_atk : Trajectory) (tStar s r T : ℝ)
    (hs : s = -1 ∨ s = 1)
    (htStar_ge1 : 1 ≤ tStar) (htStar_le2 : tStar ≤ 2)
    (hr_eq : r = 2 - tStar)
    (hpos_tStar : γ_base.pos tStar = s * r)
    (hlt2 : ∀ t : ℝ, 0 ≤ t → t < tStar → t + |γ_base.pos t| < 2)
    (hagree : ∀ t : ℝ, 0 ≤ t → t ≤ tStar → γ_atk.pos t = γ_base.pos t)
    (hvalid : IsOpenValid (lfAttackInst k hk s r) γ_atk T) :
    5 - 2 / (k : ℝ) < T := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hs_abs : |s| = 1 := by rcases hs with hs1 | hs1 <;> rw [hs1] <;> norm_num
  have hs2 : s * s = 1 := by rcases hs with hs1 | hs1 <;> rw [hs1] <;> norm_num
  have hr_nn : 0 ≤ r := by linarith
  have hr_le1 : r ≤ 1 := by linarith
  have htStar_nn : 0 ≤ tStar := by linarith
  have h2div : 2 * (1 / (k : ℝ)) = 2 / (k : ℝ) := by ring
  have h1k_le_2k : 1 / (k : ℝ) ≤ 2 / (k : ℝ) := by
    have : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    linarith
  have hpos_atk_tStar : γ_atk.pos tStar = s * r := by
    rw [hagree tStar htStar_nn le_rfl, hpos_tStar]
  -- Embed `Fin (2 * k + 1)` into `Fin (2 * k + 2)`
  let emb : Fin (2 * k + 1) → Fin (2 * k + 2) := fun i => ⟨i.1, by omega⟩
  have hemb_req : ∀ i : Fin (2 * k + 1),
      (lfAttackInst k hk s r).req (emb i) = (gridAttackInst k hk s r).req i := by
    intro i; unfold lfAttackInst emb; dsimp only
    simp only [i.2, ↓reduceDIte]
  -- Serving time of `q_end = (0, 4)`
  have hlast_req : (lfAttackInst k hk s r).req (Fin.last (2 * k + 1)) = ⟨0, 4, by norm_num⟩ := by
    unfold lfAttackInst; dsimp only
    have hnot : ¬ ((Fin.last (2 * k + 1)).1 < 2 * k + 1) := by simp
    simp only [hnot, ↓reduceDIte]
  rcases hvalid.2 (Fin.last (2 * k + 1)) with ⟨tEnd, hrelEnd, htEnd_le, hposEnd⟩
  rw [hlast_req] at hrelEnd hposEnd
  have htEnd_nn : 0 ≤ tEnd := by linarith
  -- Serving time of `+s`
  let iSame := gridSideIdx k s k hk le_rfl
  rcases hvalid.2 (emb iSame) with ⟨tSame, hrelSame, htSame_le, hposSame⟩
  rw [hemb_req] at hrelSame hposSame
  have htSame_gt : tStar < tSame :=
    gridAttack_no_serve_le_tStar k hk γ_base γ_atk tStar s r hs htStar_le2 hr_eq
      hpos_tStar hlt2 hagree (gridSideIdx_ne_zero k s k hk le_rfl) hrelSame hposSame
  have htSame_nn : 0 ≤ tSame := htStar_nn.trans (le_of_lt htSame_gt)
  have hposSame_eq : γ_atk.pos tSame = s := by
    rw [hposSame, gridAttackInst_pos, gridPos_sideIdx k s hs k hk le_rfl, div_self hk_ne, mul_one]
  -- Serving time of `-s`
  have hns : -s = -1 ∨ -s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let iOpp := gridSideIdx k (-s) k hk le_rfl
  rcases hvalid.2 (emb iOpp) with ⟨tOpp, hrelOpp, htOpp_le, hposOpp⟩
  rw [hemb_req] at hrelOpp hposOpp
  have htOpp_gt : tStar < tOpp :=
    gridAttack_no_serve_le_tStar k hk γ_base γ_atk tStar s r hs htStar_le2 hr_eq
      hpos_tStar hlt2 hagree (gridSideIdx_ne_zero k (-s) k hk le_rfl) hrelOpp hposOpp
  have htOpp_nn : 0 ≤ tOpp := htStar_nn.trans (le_of_lt htOpp_gt)
  have hposOpp_eq : γ_atk.pos tOpp = -s := by
    rw [hposOpp, gridAttackInst_pos, gridPos_sideIdx k (-s) hns k hk le_rfl,
      div_self hk_ne, mul_one]
  -- Distances
  have hdist_opp_same : |s - (-s)| = 2 := by
    have : s - (-s) = 2 * s := by ring
    rw [this, abs_mul, hs_abs]; norm_num
  have hdist_same_opp : |-s - s| = 2 := by
    have : -s - s = -(s - (-s)) := by ring
    rw [this, abs_neg, hdist_opp_same]
  have hdist_tStar_opp : |-s - s * r| = 1 + r := by
    have : -s - s * r = (-s) * (1 + r) := by ring
    rw [this, abs_mul, abs_neg, hs_abs, one_mul, abs_of_nonneg (by linarith)]
  have hdist_tStar_same : |s - s * r| = 1 - r := by
    have : s - s * r = s * (1 - r) := by ring
    rw [this, abs_mul, hs_abs, one_mul, abs_of_nonneg (by linarith)]
  have h2k_pos : (0 : ℝ) < 2 / (k : ℝ) := by positivity
  by_cases hord : tOpp ≤ tSame
  · -- Case 1: `tStar < tOpp ≤ tSame ≤ T` gives `T ≥ 5`.
    have d1 := traj_dist_le_time_diff γ_atk htStar_nn (le_of_lt htOpp_gt)
    have d2 := traj_dist_le_time_diff γ_atk htOpp_nn hord
    rw [hpos_atk_tStar, hposOpp_eq, hdist_tStar_opp] at d1
    rw [hposOpp_eq, hposSame_eq, hdist_opp_same] at d2
    linarith
  · push Not at hord
    by_cases heo : tEnd ≤ tOpp
    · -- Case 2a: `4 ≤ tEnd ≤ tOpp ≤ T` gives `T ≥ 4 + 1 = 5`.
      have d := traj_dist_le_time_diff γ_atk htEnd_nn heo
      rw [hposEnd, hposOpp_eq, sub_zero, abs_neg, hs_abs] at d
      linarith
    · push Not at heo
      -- Case 2b: `tStar < tSame < tOpp < tEnd ≤ T`.
      by_cases hr_small : r < 1 / (k : ℝ)
      · have d1 := traj_dist_le_time_diff γ_atk htStar_nn (le_of_lt htSame_gt)
        have d2 := traj_dist_le_time_diff γ_atk htSame_nn (le_of_lt hord)
        have d3 := traj_dist_le_time_diff γ_atk htOpp_nn (le_of_lt heo)
        rw [hpos_atk_tStar, hposSame_eq, hdist_tStar_same] at d1
        rw [hposSame_eq, hposOpp_eq, hdist_same_opp] at d2
        rw [hposOpp_eq, hposEnd, zero_sub, abs_neg, abs_neg, hs_abs] at d3
        linarith
      · push Not at hr_small
        let j₀ : ℕ := Nat.floor (r * (k : ℝ))
        have hrk_ge1 : ((1 : ℕ) : ℝ) ≤ r * (k : ℝ) := by
          have := mul_le_mul_of_nonneg_right hr_small (le_of_lt hk_pos)
          rw [div_mul_cancel₀ _ hk_ne] at this
          simpa using this
        have hj1 : 1 ≤ j₀ := Nat.le_floor hrk_ge1
        have hjk : j₀ ≤ k := Nat.floor_le_of_le (by nlinarith)
        set q : ℝ := (j₀ : ℝ) / (k : ℝ)
        have hq_le_r : q ≤ r := by
          rw [div_le_iff₀ hk_pos]; exact Nat.floor_le (by positivity)
        have hr_lt_q : r - 1 / (k : ℝ) < q := by
          have hlt : r * (k : ℝ) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one (r * (k : ℝ))
          have hdiv : (r * (k : ℝ)) / (k : ℝ) < ((j₀ : ℝ) + 1) / (k : ℝ) :=
            div_lt_div_of_pos_right hlt hk_pos
          rw [mul_div_cancel_right₀ _ hk_ne, add_div] at hdiv
          linarith
        have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr (by omega)) hk_pos
        let iFroz := gridSideIdx k s j₀ hj1 hjk
        have hiFroz_ne0 : iFroz ≠ 0 := gridSideIdx_ne_zero k s j₀ hj1 hjk
        have hiFroz_pos : gridPos k iFroz = s * q := gridPos_sideIdx k s hs j₀ hj1 hjk
        have hiFroz_frz : 0 < s * gridPos k iFroz ∧ |gridPos k iFroz| ≤ r := by
          rw [hiFroz_pos, ← mul_assoc, hs2, one_mul, abs_mul, hs_abs, one_mul, abs_of_pos hq_pos]
          exact ⟨hq_pos, hq_le_r⟩
        have hiFroz_rel : ((gridAttackInst k hk s r).req iFroz).rel = 4 - q := by
          have h0 : iFroz.1 ≠ 0 := fun h => hiFroz_ne0 (Fin.ext h)
          rw [gridAttackInst_rel_frz k hk s r h0 hiFroz_frz, hiFroz_pos, abs_mul, hs_abs, one_mul,
            abs_of_pos hq_pos]
        rcases hvalid.2 (emb iFroz) with ⟨tFroz, hrelFroz, htFroz_le, hposFroz⟩
        rw [hemb_req, hiFroz_rel] at hrelFroz
        rw [hemb_req] at hposFroz
        have htFroz_nn : 0 ≤ tFroz := by linarith
        have hposFroz_eq : γ_atk.pos tFroz = s * q := by
          rw [hposFroz, gridAttackInst_pos, hiFroz_pos]
        have hdist_froz_opp : |-s - s * q| = 1 + q := by
          have : -s - s * q = (-s) * (1 + q) := by ring
          rw [this, abs_mul, abs_neg, hs_abs, one_mul, abs_of_nonneg (by linarith)]
        have hdist_opp_froz : |s * q - (-s)| = 1 + q := by
          have : s * q - (-s) = -(-s - s * q) := by ring
          rw [this, abs_neg, hdist_froz_opp]
        by_cases hfo : tFroz ≤ tOpp
        · have d := traj_dist_le_time_diff γ_atk htFroz_nn hfo
          rw [hposFroz_eq, hposOpp_eq, hdist_froz_opp] at d
          linarith
        · push Not at hfo
          have d1 := traj_dist_le_time_diff γ_atk htStar_nn (le_of_lt htSame_gt)
          have d2 := traj_dist_le_time_diff γ_atk htSame_nn (le_of_lt hord)
          have d3 := traj_dist_le_time_diff γ_atk htOpp_nn (le_of_lt hfo)
          rw [hpos_atk_tStar, hposSame_eq, hdist_tStar_same] at d1
          rw [hposSame_eq, hposOpp_eq, hdist_same_opp] at d2
          rw [hposOpp_eq, hposFroz_eq, hdist_opp_froz] at d3
          linarith

/-- **Theorem 6 (`the:LFAttack`, `main.tex:221-225, 580`)**:
For any `ε > 0`, no open online TSP algorithm under the `LF` prediction model is
`(1.25 - ε)`-competitive — even when predictions are perfect (`η = 0`, `δ = 0`) and
`span Q > 0`. -/
public theorem theorem_LFAttack (A : LFAlg) (hF : A.FeasibleOpen) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (Q : Instance n) (P : LFPred n),
      0 < span Q ∧ eta Q P.toLocationsPred = 0 ∧ delta Q P.finalIdx = 0 ∧
      (5 / 4 - ε) * openOpt Q < openMakespan Q (A.traj Q P) := by
  let k : ℕ := Nat.ceil (1 / (2 * ε)) + 1
  have hk : 0 < k := Nat.succ_pos _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_gt : 1 / (2 * ε) < (k : ℝ) := by
    have h1 : 1 / (2 * ε) ≤ (Nat.ceil (1 / (2 * ε)) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (1 / (2 * ε)) : ℝ) + 1) = (k : ℝ) := by simp [k]
    linarith
  have h2k_lt : 2 / (k : ℝ) < 4 * ε := by
    rw [div_lt_iff₀ hk_pos]
    have hmul := mul_lt_mul_of_pos_right hk_gt (show (0 : ℝ) < 4 * ε by linarith)
    have hsimp : 1 / (2 * ε) * (4 * ε) = 2 := by field_simp; ring
    linarith
  let Qbase := lfBaseInst k hk
  let P := lfPred k
  let γ_base := A.traj Qbase P
  rcases exists_attack_stopping_time γ_base with
    ⟨tStar, htStar_ge1, htStar_le2, hsum_eq, hlt2⟩
  set xStar := γ_base.pos tStar
  set r := |xStar|
  set s : ℝ := if xStar ≤ 0 then -1 else 1
  have hs : s = -1 ∨ s = 1 := by
    unfold s; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hr_eq : r = 2 - tStar := by linarith
  have hpos_tStar : γ_base.pos tStar = s * r := by
    unfold s r xStar
    split_ifs with hle
    · rw [abs_of_nonpos hle]; ring
    · push Not at hle; rw [abs_of_pos hle]; ring
  let Qatk := lfAttackInst k hk s r
  let γ_atk := A.traj Qatk P
  have hagree : ∀ t : ℝ, 0 ≤ t → t ≤ tStar → γ_atk.pos t = γ_base.pos t := by
    refine A.causal_strict Qatk Qbase P (t := tStar) fun i hi => ?_
    unfold Qatk Qbase lfAttackInst lfBaseInst at hi ⊢
    dsimp only at hi ⊢
    split_ifs with hlt
    · simp only [hlt, ↓reduceDIte] at hi
      have hlt_r : ((gridBaseInst k hk).req ⟨i.1, hlt⟩).rel < 2 - r ∨
          ((gridAttackInst k hk s r).req ⟨i.1, hlt⟩).rel < 2 - r := by
        rcases hi with h1 | h2
        · right; linarith
        · left; linarith
      exact (gridBase_attack_agree_lt k hk s r ⟨i.1, hlt⟩ hlt_r).symm
    · rfl
  have hvalid : IsOpenValid Qatk γ_atk (openMakespan Qatk γ_atk) :=
    openMakespan_valid (hF Qatk P)
  have hgt : 5 - 2 / (k : ℝ) < openMakespan Qatk γ_atk :=
    lfAttack_open_makespan_gt k hk γ_base γ_atk tStar s r (openMakespan Qatk γ_atk)
      hs htStar_ge1 htStar_le2 hr_eq hpos_tStar hlt2 hagree hvalid
  rcases lfAttackInst_opt_and_final k hk s r hs with ⟨hopt, hfin⟩
  have hspan_pos : 0 < span Qatk := by
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hR : (1 : ℝ) ≤ rightExt Qatk := by
      calc (1 : ℝ) = (Qatk.req ⟨k + k, by omega⟩).pos := by
            unfold Qatk lfAttackInst; dsimp only
            simp only [show k + k < 2 * k + 1 by omega, ↓reduceDIte]
            rw [gridAttackInst_pos, gridPos_pos_idx k k hk le_rfl, div_self hk_ne]
        _ ≤ rightExt Qatk := le_rightExt _ _
    have hL : leftExt Qatk ≤ 0 := leftExt_nonpos Qatk
    rw [span_eq_right_sub_left]; linarith
  have hM0 : maxPredErr Qatk P.toLocationsPred = 0 := by
    apply le_antisymm _ (maxPredErr_nonneg _ _)
    refine maxPredErr_le_of_forall _ _ fun i => ?_
    unfold Qatk lfAttackInst P lfPred; dsimp only
    split_ifs with hi
    · rw [gridAttackInst_pos, sub_self, abs_zero]
    · simp
  have heta : eta Qatk P.toLocationsPred = 0 := by rw [eta_eq_div, hM0, zero_div]
  have hΔ0 : finalErr Qatk P.finalIdx = 0 := by
    apply le_antisymm
    · refine csInf_le ⟨0, fun _ hd => by rcases hd with ⟨_, _, rfl⟩; exact abs_nonneg _⟩ ?_
      exact ⟨Fin.last (2 * k + 1), hfin, by simp [P, lfPred]⟩
    · refine le_csInf ⟨0, ⟨Fin.last (2 * k + 1), hfin, by simp [P, lfPred]⟩⟩ ?_
      rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _
  have hdelta : delta Qatk P.finalIdx = 0 := by rw [delta_eq_div, hΔ0, zero_div]
  refine ⟨2 * k + 1, Qatk, P, hspan_pos, heta, hdelta, ?_⟩
  rw [hopt]
  linarith

end

end Papers.arxiv_2206_00655
