module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammed Olawale Fatoyinbo, David J. W.
   Simpson, "A synopsis of the non-invertible, two-dimensional, border-collision normal form
   with applications to power converters", arXiv:2210.14445 (v1),
   https://arxiv.org/abs/2210.14445, DOI: https://doi.org/10.1142/S0218127423300197. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14445.BifurcationRegimes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A (`\S A.1`): Cubic Elimination, `ζ_3` Partition, and `LRR`-Cycle Regions

This module formalizes Appendix A (`\S\ref{sec:A1}`) and the `(i)` vs `(vii)` `LRR`-cycle
distinction in Section 3.2 (`NoninvertibleBCNF1.tex`, lines 581–584 and 1060–1144):

- Left and right stability/border-collision boundaries `\eqref{eq:tauL1}` and `\eqref{eq:tauL2}`
  for the upper `LRR`-cycle region and cubic elimination `\eqref{eq:cubic}`.
- Sign of the cubic discriminant `ζ_3` on `γ_3(δ_L) < δ_R ≤ -1` (`0 < δ_L < 1`), completing the
  exhaustive seven-subset partition `(i)`–`(vii)` of `Q_4` off the dividing curves.
- Non-emptiness of the upper `LRR`-cycle region (and existence of strictly admissible
  Schur-stable `LRR`-cycles) throughout subset `(i)` (`ζ_3 > 0`), emptiness of the upper region
  throughout subset `(vii)` (`ζ_3 < 0`), constructive lower-region `LRR`-cycle existence for all
  `0 < δ_L` above `γ_3`, and complete iff characterization across all seven `Q_4` subsets.

## Source correspondence

- `NoninvertibleBCNF1.tex`: Section 3.2 (`lines 532–584`) and Appendix A (`\S\ref{sec:A1}`,
  `\eqref{eq:tauL1}`–`\eqref{eq:cubic}`, lines 1060–1144).
-/

noncomputable section

public section

namespace Papers.arxiv_2210_14445

open Matrix Polynomial Real

/-! ### `LRR`-Cycle Boundaries `\eqref{eq:tauL1}`, `\eqref{eq:tauL2}` and Cubic `\eqref{eq:cubic}`
-/

/-- Left stability boundary `\eqref{eq:tauL1}` where `A_L A_R^2` attains an eigenvalue `-1`. -/
def lrrLeftBoundary (τR δL δR : ℝ) : ℝ :=
  (τR * (δR + δL) - δR ^ 2 * δL - 1) / (τR ^ 2 - δR)

lemma lrrLeftBoundary_def (τR δL δR : ℝ) :
    lrrLeftBoundary τR δL δR = (τR * (δR + δL) - δR ^ 2 * δL - 1) / (τR ^ 2 - δR) := by
  delta lrrLeftBoundary; rfl

/-- For `δ_R < 0`, `A_L A_R^2` has eigenvalue `-1` iff `τ_L` lies on `\eqref{eq:tauL1}`. -/
theorem lrr_eig_neg_one_iff {τL δL τR δR : ℝ} (hδR : δR < 0) :
    ((leftPieceMatrix τL δL * rightPieceMatrix τR δR ^ 2).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot (-1) ↔ τL = lrrLeftBoundary τR δL δR := by
  have hden : 0 < τR ^ 2 - δR := by nlinarith [sq_nonneg τR]
  rw [hasEigenvalue_neg_one_iff_trace_det, trace_leftPiece_mul_rightPiece_sq,
    det_leftPiece_mul_rightPiece_sq, lrrLeftBoundary_def, eq_div_iff (ne_of_gt hden)]
  constructor <;> intro h <;> linarith

/-- Right border-collision boundary `\eqref{eq:tauL2}` where `det(I + A_R + A_R A_L) = 0`. -/
def lrrRightBoundary (τR δL δR : ℝ) : ℝ :=
  (δL * (1 - δR) - τR - 1) / (τR + δR)

lemma lrrRightBoundary_def (τR δL δR : ℝ) :
    lrrRightBoundary τR δL δR = (δL * (1 - δR) - τR - 1) / (τR + δR) := by
  delta lrrRightBoundary; rfl

/-- Determinant of `I + A_R + A_R A_L` governing the `LRR` border-collision boundary. -/
theorem det_one_add_right_add_right_left (τL δL τR δR : ℝ) :
    Matrix.det (1 + rightPieceMatrix τR δR + rightPieceMatrix τR δR * leftPieceMatrix τL δL) =
      τL * (τR + δR) - (δL * (1 - δR) - τR - 1) := by
  simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- For `τ_R + δ_R ≠ 0`, `det(I + A_R + A_R A_L) = 0` iff `τ_L` lies on `\eqref{eq:tauL2}`. -/
theorem lrr_border_collision_iff {τL δL τR δR : ℝ} (hne : τR + δR ≠ 0) :
    Matrix.det (1 + rightPieceMatrix τR δR + rightPieceMatrix τR δR * leftPieceMatrix τL δL) = 0 ↔
      τL = lrrRightBoundary τR δL δR := by
  rw [det_one_add_right_add_right_left, lrrRightBoundary_def, eq_div_iff hne]
  constructor <;> intro h <;> linarith

/-- Eliminating `τ_L` between `\eqref{eq:tauL1}` and `\eqref{eq:tauL2}` produces the cubic
polynomial `\eqref{eq:cubic}` (`zetaThreeCubicPoly δ_L δ_R`). -/
theorem lrr_boundary_elimination (τR δL δR : ℝ) :
    (τR * (δR + δL) - δR ^ 2 * δL - 1) * (τR + δR) -
      (δL * (1 - δR) - τR - 1) * (τR ^ 2 - δR) =
      Polynomial.eval τR (zetaThreeCubicPoly δL δR) := by
  rw [zetaThreeCubicPoly_def, zetaThreeCubicCoeffs_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]; ring

private lemma lrr_boundary_diff_eq {τR δL δR : ℝ} (hδR : δR < 0) (hτR : -δR < τR) :
    lrrRightBoundary τR δL δR - lrrLeftBoundary τR δL δR =
      -Polynomial.eval τR (zetaThreeCubicPoly δL δR) / ((τR + δR) * (τR ^ 2 - δR)) := by
  have h1 : τR + δR ≠ 0 := by linarith
  have h2 : τR ^ 2 - δR ≠ 0 := by nlinarith [sq_nonneg τR]
  rw [lrrRightBoundary_def, lrrLeftBoundary_def, ← lrr_boundary_elimination]
  field_simp [h1, h2]
  ring

/-! ### Discriminant Curve `ζ_3` and Exhaustive Seven-Subset Partition of `Q_4` -/

/-- The cubic discriminant `ζ_3` vanishes at the junction point `(δ_L, δ_R) = (1, -1)`. -/
theorem zetaThreeDiscriminant_one_neg_one : zetaThreeDiscriminant 1 (-1) = 0 := by
  rw [zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def]; norm_num

/-- At `δ_L = 0`, `zetaThreeDiscriminant 0 (-0.0824) < 0`. -/
theorem zetaThreeDiscriminant_zero_neg_0824 : zetaThreeDiscriminant 0 (-0.0824) < 0 := by
  rw [zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def]; norm_num

/-- At `δ_L = 0`, `0 < zetaThreeDiscriminant 0 (-0.0823)`. -/
theorem zetaThreeDiscriminant_zero_neg_0823 : 0 < zetaThreeDiscriminant 0 (-0.0823) := by
  rw [zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def]; norm_num

/-- On the vertical axis `δ_L = 0`, the curve `ζ_3` has an intercept `δ_R ∈ (-0.0824, -0.0823)`
(Appendix A, line 1143). -/
theorem exists_zetaThree_root_at_zero :
    ∃ δR ∈ Set.Ioo (-0.0824 : ℝ) (-0.0823 : ℝ), zetaThreeDiscriminant 0 δR = 0 := by
  have hcont : Continuous (fun δR : ℝ ↦ zetaThreeDiscriminant 0 δR) := by
    simp only [zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def]; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (zetaThreeDiscriminant 0 (-0.0824))
      (zetaThreeDiscriminant 0 (-0.0823)) :=
    ⟨le_of_lt zetaThreeDiscriminant_zero_neg_0824, le_of_lt zetaThreeDiscriminant_zero_neg_0823⟩
  obtain ⟨δR, hIcc, hzero⟩ :=
    intermediate_value_Icc (by norm_num : (-0.0824 : ℝ) ≤ -0.0823) hcont.continuousOn hmem
  refine ⟨δR, ⟨?_, ?_⟩, hzero⟩
  · rcases eq_or_lt_of_le hIcc.1 with rfl | hlt
    · linarith [zetaThreeDiscriminant_zero_neg_0824]
    · exact hlt
  · rcases eq_or_lt_of_le hIcc.2 with rfl | hlt
    · linarith [zetaThreeDiscriminant_zero_neg_0823]
    · exact hlt

/-- For `0 < δ_L` and `γ_3(δ_L) < δ_R ≤ -1` (forcing `δ_L < 1`), the cubic discriminant is
strictly negative (`ζ_3` lies strictly inside `-1 < δ_R < 0` on `(0, 1)`), ensuring subset `(vii)`
absorbs the entire region `γ_3(δ_L) < δ_R ≤ -1`. -/
theorem zetaThreeDiscriminant_neg_of_gammaThree_lt_le_neg_one {δL δR : ℝ}
    (h0 : 0 < δL) (hγ3 : gammaThreeCurve δL < δR) (hR1 : δR ≤ -1) :
    zetaThreeDiscriminant δL δR < 0 := by
  let t : ℝ := -(1 + δR)
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : 0 < 1 + t := by dsimp only [t]; linarith
  rw [gammaThreeCurve_def] at hγ3
  have hs0 : 0 < Real.sqrt δL := Real.sqrt_pos.mpr h0
  have hlt_inv : 1 + t < 1 / Real.sqrt δL := by
    have : -δR < 1 / Real.sqrt δL := by
      linarith [show -1 / Real.sqrt δL = -(1 / Real.sqrt δL) by ring]
    dsimp only [t]; linarith
  have hsq_lt : (1 + t) ^ 2 < 1 / δL := by
    have h1 : (1 + t) ^ 2 < (1 / Real.sqrt δL) ^ 2 := by nlinarith
    have h2 : (1 / Real.sqrt δL) ^ 2 = 1 / δL := by
      rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt h0)]
    linarith
  have hmul_lt : (1 + t) ^ 2 * δL < 1 := by
    have := (lt_div_iff₀ h0).mp hsq_lt
    linarith
  let w : ℝ := 1 / ((1 + t) ^ 2 * δL) - 1
  have hw : 0 < w := by
    have hden : 0 < (1 + t) ^ 2 * δL := mul_pos (pow_pos ht1 2) h0
    dsimp only [w]
    linarith [(one_lt_div hden).mpr hmul_lt]
  have hw1 : 0 < 1 + w := by linarith
  have hdL_eq : δL = 1 / ((1 + t) ^ 2 * (1 + w)) := by
    have hden : (1 + t) ^ 2 * δL ≠ 0 := (mul_pos (pow_pos ht1 2) h0).ne'
    dsimp only [w]
    field_simp [hden, hw1.ne']
    ring
  have hdR_eq : δR = -(1 + t) := by dsimp only [t]; ring
  have hpoly_id : -(1 + t) ^ 8 * (1 + w) ^ 4 * zetaThreeDiscriminant δL δR =
      (3 * t ^ 14 + 54 * t ^ 13 + 463 * t ^ 12 + 2398 * t ^ 11 + 8296 * t ^ 10 + 20498 * t ^ 9 +
        37891 * t ^ 8 + 53686 * t ^ 7 + 58287 * t ^ 6 + 47388 * t ^ 5 + 27628 * t ^ 4 +
        10784 * t ^ 3 + 2496 * t ^ 2 + 256 * t) +
      (12 * t ^ 14 + 216 * t ^ 13 + 1850 * t ^ 12 + 9608 * t ^ 11 + 33436 * t ^ 10 + 83042 * t ^ 9 +
        153722 * t ^ 8 + 217580 * t ^ 7 + 237004 * t ^ 6 + 196194 * t ^ 5 + 119720 * t ^ 4 +
        51216 * t ^ 3 + 14160 * t ^ 2 + 2176 * t + 128) * w +
      (18 * t ^ 14 + 324 * t ^ 13 + 2772 * t ^ 12 + 14436 * t ^ 11 + 50561 * t ^ 10 +
        126466 * t ^ 9 + 235255 * t ^ 8 + 333816 * t ^ 7 + 364969 * t ^ 6 + 305654 * t ^ 5 +
        191733 * t ^ 4 + 86456 * t ^ 3 + 26164 * t ^ 2 + 4688 * t + 368) * w ^ 2 +
      (12 * t ^ 14 + 216 * t ^ 13 + 1846 * t ^ 12 + 9640 * t ^ 11 + 33998 * t ^ 10 + 85798 * t ^ 9 +
        160942 * t ^ 8 + 229894 * t ^ 7 + 252930 * t ^ 6 + 213890 * t ^ 5 + 136676 * t ^ 4 +
        63706 * t ^ 3 + 20348 * t ^ 2 + 3960 * t + 352) * w ^ 3 +
      (3 * t ^ 14 + 54 * t ^ 13 + 461 * t ^ 12 + 2414 * t ^ 11 + 8577 * t ^ 10 + 21876 * t ^ 9 +
        41518 * t ^ 8 + 59972 * t ^ 7 + 66673 * t ^ 6 + 57014 * t ^ 5 + 36973 * t ^ 4 +
        17614 * t ^ 3 + 5811 * t ^ 2 + 1184 * t + 112) * w ^ 4 := by
    rw [zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def, hdL_eq, hdR_eq]
    field_simp [ht1.ne', hw1.ne']
    ring
  have hpos_rhs : 0 < -(1 + t) ^ 8 * (1 + w) ^ 4 * zetaThreeDiscriminant δL δR := by
    rw [hpoly_id]
    have h128 : 0 < 128 * w := by positivity
    have hrest : 0 ≤ (3 * t ^ 14 + 54 * t ^ 13 + 463 * t ^ 12 + 2398 * t ^ 11 + 8296 * t ^ 10 +
        20498 * t ^ 9 + 37891 * t ^ 8 + 53686 * t ^ 7 + 58287 * t ^ 6 + 47388 * t ^ 5 +
        27628 * t ^ 4 + 10784 * t ^ 3 + 2496 * t ^ 2 + 256 * t) +
      (12 * t ^ 14 + 216 * t ^ 13 + 1850 * t ^ 12 + 9608 * t ^ 11 + 33436 * t ^ 10 + 83042 * t ^ 9 +
        153722 * t ^ 8 + 217580 * t ^ 7 + 237004 * t ^ 6 + 196194 * t ^ 5 + 119720 * t ^ 4 +
        51216 * t ^ 3 + 14160 * t ^ 2 + 2176 * t) * w +
      (18 * t ^ 14 + 324 * t ^ 13 + 2772 * t ^ 12 + 14436 * t ^ 11 + 50561 * t ^ 10 +
        126466 * t ^ 9 + 235255 * t ^ 8 + 333816 * t ^ 7 + 364969 * t ^ 6 + 305654 * t ^ 5 +
        191733 * t ^ 4 + 86456 * t ^ 3 + 26164 * t ^ 2 + 4688 * t + 368) * w ^ 2 +
      (12 * t ^ 14 + 216 * t ^ 13 + 1846 * t ^ 12 + 9640 * t ^ 11 + 33998 * t ^ 10 + 85798 * t ^ 9 +
        160942 * t ^ 8 + 229894 * t ^ 7 + 252930 * t ^ 6 + 213890 * t ^ 5 + 136676 * t ^ 4 +
        63706 * t ^ 3 + 20348 * t ^ 2 + 3960 * t + 352) * w ^ 3 +
      (3 * t ^ 14 + 54 * t ^ 13 + 461 * t ^ 12 + 2414 * t ^ 11 + 8577 * t ^ 10 + 21876 * t ^ 9 +
        41518 * t ^ 8 + 59972 * t ^ 7 + 66673 * t ^ 6 + 57014 * t ^ 5 + 36973 * t ^ 4 +
        17614 * t ^ 3 + 5811 * t ^ 2 + 1184 * t + 112) * w ^ 4 := by
      positivity
    linarith
  have hden_pos : 0 < (1 + t) ^ 8 * (1 + w) ^ 4 := by positivity
  nlinarith

/-- The seven subsets `(i)`–`(vii)` form an exhaustive, mutually disjoint partition of the
fourth quadrant `Q_4` off the boundary curves `δ_L = 1`, `γ_2`, `γ_3`, and `ζ_3`. -/
theorem Q4Subset_exhaustive_off_boundaries {p : ℝ × ℝ} (hp : p ∈ fourthQuadrant)
    (h1 : p.1 ≠ 1) (h2 : p.2 ≠ gammaTwoCurve p.1) (h3 : p.2 ≠ gammaThreeCurve p.1)
    (hζ : zetaThreeDiscriminant p.1 p.2 ≠ 0) :
    ∃! s : Q4Subset, inQ4Subset s p := by
  rcases mem_fourthQuadrant_iff.mp hp with ⟨hδL0, hδR0⟩
  have hex : ∃ s : Q4Subset, inQ4Subset s p := by
    rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · rcases lt_or_gt_of_ne h2 with hltγ2 | hgtγ2
      · exact ⟨.v, (inQ4Subset_v_iff p).mpr ⟨hδL0, hlt1, hltγ2⟩⟩
      · rcases lt_or_gt_of_ne h3 with hltγ3 | hgtγ3
        · exact ⟨.vi, (inQ4Subset_vi_iff p).mpr ⟨hδL0, hlt1, hgtγ2, hltγ3⟩⟩
        · rcases lt_or_gt_of_ne hζ with hζneg | hζpos
          · exact ⟨.vii, (inQ4Subset_vii_iff p).mpr ⟨hδL0, hlt1, hgtγ3, hδR0, hζneg⟩⟩
          · by_cases hR1 : p.2 ≤ -1
            · exact absurd
                (zetaThreeDiscriminant_neg_of_gammaThree_lt_le_neg_one hδL0 hgtγ3 hR1)
                (not_lt.mpr hζpos.le)
            · push Not at hR1
              exact ⟨.i, (inQ4Subset_i_iff p).mpr ⟨hδL0, hlt1, hR1, hδR0, hζpos⟩⟩
    · rcases lt_or_gt_of_ne h3 with hltγ3 | hgtγ3
      · exact ⟨.iv, (inQ4Subset_iv_iff p).mpr ⟨hgt1, hltγ3⟩⟩
      · rcases lt_or_gt_of_ne h2 with hltγ2 | hgtγ2
        · exact ⟨.iii, (inQ4Subset_iii_iff p).mpr ⟨hgt1, hgtγ3, hltγ2⟩⟩
        · exact ⟨.ii, (inQ4Subset_ii_iff p).mpr ⟨hgt1, hgtγ2, hδR0⟩⟩
  obtain ⟨s, hs⟩ := hex
  exact ⟨s, hs, fun s' hs' ↦ by_contra fun hne ↦ inQ4Subset_disjoint hne ⟨hs', hs⟩⟩

/-! ### Non-Emptiness in Subset `(i)` vs Emptiness in Subset `(vii)` -/

private lemma hasDerivAt_zetaThreeDiscriminant (s : ℝ) (t : ℝ) :
    HasDerivAt (fun δL : ℝ ↦ zetaThreeDiscriminant δL (-s))
      (2 * s * (10 * t ^ 3 * s ^ 5 - 4 * t ^ 3 * s ^ 4 - 6 * t ^ 3 * s ^ 3 +
        51 * t ^ 2 * s ^ 5 - 21 * t ^ 2 * s ^ 4 - 27 * t ^ 2 * s ^ 3 - 3 * t ^ 2 * s ^ 2 -
        29 * t * s ^ 5 - 38 * t * s ^ 4 + 110 * t * s ^ 3 + 2 * t * s ^ 2 - 29 * t * s -
        s ^ 5 + 20 * s ^ 4 + s ^ 3 - 37 * s ^ 2 + 48 * s + 17)) t := by
  let c4 : ℝ := 2 * s * (5 / 2 * s ^ 5 - s ^ 4 - 3 / 2 * s ^ 3)
  let c3 : ℝ := 2 * s * (17 * s ^ 5 - 7 * s ^ 4 - 9 * s ^ 3 - s ^ 2)
  let c2 : ℝ := 2 * s * (-29 / 2 * s ^ 5 - 19 * s ^ 4 + 55 * s ^ 3 + s ^ 2 - 29 / 2 * s)
  let c1 : ℝ := 2 * s * (-s ^ 5 + 20 * s ^ 4 + s ^ 3 - 37 * s ^ 2 + 48 * s + 17)
  let c0 : ℝ := -3 * s ^ 6 - 12 * s ^ 5 - 32 * s ^ 4 - 2 * s ^ 3 - 8 * s ^ 2 - 60 * s + 5
  have hpoly : (fun δL : ℝ ↦ zetaThreeDiscriminant δL (-s)) = fun δL ↦
      c4 * δL ^ 4 + c3 * δL ^ 3 + c2 * δL ^ 2 + c1 * δL + c0 := by
    ext δL
    rw [zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def]
    dsimp only [c4, c3, c2, c1, c0]
    ring
  rw [hpoly]
  have hd4 : HasDerivAt (fun x : ℝ ↦ c4 * x ^ 4) (c4 * (4 * t ^ 3)) t := by
    simpa using (hasDerivAt_pow 4 t).const_mul c4
  have hd3 : HasDerivAt (fun x : ℝ ↦ c3 * x ^ 3) (c3 * (3 * t ^ 2)) t := by
    simpa using (hasDerivAt_pow 3 t).const_mul c3
  have hd2 : HasDerivAt (fun x : ℝ ↦ c2 * x ^ 2) (c2 * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul c2
  have hd1 : HasDerivAt (fun x : ℝ ↦ c1 * x) (c1 * 1) t := (hasDerivAt_id t).const_mul c1
  have hd := (((hd4.add hd3).add hd2).add hd1).add_const c0
  refine hd.congr_deriv ?_
  dsimp only [c4, c3, c2, c1]
  ring

private lemma deriv_zetaThreeDiscriminant_pos_on_box {t s : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hs0 : 1 / 4 ≤ s) (hs1 : s < 1) :
    0 < 2 * s * (10 * t ^ 3 * s ^ 5 - 4 * t ^ 3 * s ^ 4 - 6 * t ^ 3 * s ^ 3 +
      51 * t ^ 2 * s ^ 5 - 21 * t ^ 2 * s ^ 4 - 27 * t ^ 2 * s ^ 3 - 3 * t ^ 2 * s ^ 2 -
      29 * t * s ^ 5 - 38 * t * s ^ 4 + 110 * t * s ^ 3 + 2 * t * s ^ 2 - 29 * t * s -
      s ^ 5 + 20 * s ^ 4 + s ^ 3 - 37 * s ^ 2 + 48 * s + 17) := by
  let A : ℝ := t / (1 - t)
  let B : ℝ := (s - 1 / 4) / (1 - s)
  have h1t : 0 < 1 - t := by linarith
  have h1s : 0 < 1 - s := by linarith
  have hA : 0 ≤ A := div_nonneg ht0 h1t.le
  have hB : 0 ≤ B := div_nonneg (by linarith) h1s.le
  have h1A : 0 < 1 + A := by linarith
  have h1B : 0 < 1 + B := by linarith
  have ht_eq : t = A / (1 + A) := by dsimp only [A]; field_simp [h1t.ne']; ring
  have hs_eq : s = (1 / 4 + B) / (1 + B) := by dsimp only [B]; field_simp [h1s.ne']; ring
  have hid : 1024 * (1 + A) ^ 3 * (1 + B) ^ 5 *
      (10 * t ^ 3 * s ^ 5 - 4 * t ^ 3 * s ^ 4 - 6 * t ^ 3 * s ^ 3 +
        51 * t ^ 2 * s ^ 5 - 21 * t ^ 2 * s ^ 4 - 27 * t ^ 2 * s ^ 3 - 3 * t ^ 2 * s ^ 2 -
        29 * t * s ^ 5 - 38 * t * s ^ 4 + 110 * t * s ^ 3 + 2 * t * s ^ 2 - 29 * t * s -
        s ^ 5 + 20 * s ^ 4 + s ^ 3 - 37 * s ^ 2 + 48 * s + 17) =
      (49152 * B ^ 5 + 205824 * B ^ 4 + 375552 * B ^ 3 + 352560 * B ^ 2 + 160860 * B + 27423) +
      (163840 * B ^ 5 + 693248 * B ^ 4 + 1158784 * B ^ 3 + 1006672 * B ^ 2 + 446072 * B + 76552) *
        A +
      (180224 * B ^ 5 + 704512 * B ^ 4 + 1105664 * B ^ 3 + 914624 * B ^ 2 + 400996 * B + 70178) *
        A ^ 2 +
      (65536 * B ^ 5 + 204800 * B ^ 4 + 306688 * B ^ 3 + 253312 * B ^ 2 + 114368 * B + 20947) *
        A ^ 3 := by
    rw [ht_eq, hs_eq]
    field_simp [h1A.ne', h1B.ne']
    ring
  have hpos_big : 0 < 1024 * (1 + A) ^ 3 * (1 + B) ^ 5 *
      (10 * t ^ 3 * s ^ 5 - 4 * t ^ 3 * s ^ 4 - 6 * t ^ 3 * s ^ 3 +
        51 * t ^ 2 * s ^ 5 - 21 * t ^ 2 * s ^ 4 - 27 * t ^ 2 * s ^ 3 - 3 * t ^ 2 * s ^ 2 -
        29 * t * s ^ 5 - 38 * t * s ^ 4 + 110 * t * s ^ 3 + 2 * t * s ^ 2 - 29 * t * s -
        s ^ 5 + 20 * s ^ 4 + s ^ 3 - 37 * s ^ 2 + 48 * s + 17) := by
    rw [hid]
    positivity
  have hden_pos : 0 < 1024 * (1 + A) ^ 3 * (1 + B) ^ 5 := by positivity
  have hH_pos : 0 < 10 * t ^ 3 * s ^ 5 - 4 * t ^ 3 * s ^ 4 - 6 * t ^ 3 * s ^ 3 +
      51 * t ^ 2 * s ^ 5 - 21 * t ^ 2 * s ^ 4 - 27 * t ^ 2 * s ^ 3 - 3 * t ^ 2 * s ^ 2 -
      29 * t * s ^ 5 - 38 * t * s ^ 4 + 110 * t * s ^ 3 + 2 * t * s ^ 2 - 29 * t * s -
      s ^ 5 + 20 * s ^ 4 + s ^ 3 - 37 * s ^ 2 + 48 * s + 17 :=
    pos_of_mul_pos_right hpos_big hden_pos.le
  exact mul_pos (by linarith) hH_pos

/-- Throughout subset `(i)` (`0 < ζ_3`), the upper `LRR`-cycle region `τ_R > -δ_R`,
`lrrLeftBoundary < τ_L < lrrRightBoundary` is nonempty (`NoninvertibleBCNF1.tex`,
lines 581–584 and 1076–1081). -/
theorem lrr_upper_region_nonempty_of_subset_i {δL δR : ℝ} (hi : inQ4Subset .i (δL, δR)) :
    ∃ τR τL : ℝ, -δR < τR ∧ lrrLeftBoundary τR δL δR < τL ∧ τL < lrrRightBoundary τR δL δR := by
  rcases (inQ4Subset_i_iff (δL, δR)).mp hi with ⟨hδL0, hδL1, hδR1, hδR0, hΔ⟩
  dsimp only at hδL0 hδL1 hδR1 hδR0 hΔ
  let s : ℝ := -δR
  have hs0 : 0 < s := by dsimp only [s]; linarith
  have hs1 : s < 1 := by dsimp only [s]; linarith
  let b : ℝ := δL * δR + δR + 1
  let c : ℝ := -δL * δR ^ 2 + δL * δR + δR ^ 2 - δR - 1
  let d : ℝ := -δL * δR ^ 3 - δL * δR ^ 2 + δL * δR - 2 * δR
  let p : ℝ := c - b ^ 2 / 3
  let q : ℝ := 2 * b ^ 3 / 27 - b * c / 3 + d
  have hdisc_id : 4 * p ^ 3 + 27 * q ^ 2 = -zetaThreeDiscriminant δL δR := by
    dsimp only [p, q, b, c, d]
    rw [zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def]
    ring
  have hp_neg : p < 0 := by
    by_contra hp_nn
    push Not at hp_nn
    have hnn : 0 ≤ 4 * p ^ 3 + 27 * q ^ 2 := by positivity
    linarith
  let k : ℝ := Real.sqrt (-p / 3)
  have hk0 : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hk2 : k ^ 2 = -p / 3 := Real.sq_sqrt (by linarith)
  have hp_eq : p = -3 * k ^ 2 := by linarith
  have hSk_prod : (k ^ 3 + p * k + q) * ((-k) ^ 3 + p * (-k) + q) =
      (4 * p ^ 3 + 27 * q ^ 2) / 27 := by
    rw [hp_eq]
    ring
  have hSk_neg : k ^ 3 + p * k + q < 0 := by
    have hdiff : ((-k) ^ 3 + p * (-k) + q) - (k ^ 3 + p * k + q) = 4 * k ^ 3 := by
      rw [hp_eq]
      ring
    have hprod_neg : (k ^ 3 + p * k + q) * ((-k) ^ 3 + p * (-k) + q) < 0 := by
      rw [hSk_prod]
      linarith
    have hdiff_pos : 0 < ((-k) ^ 3 + p * (-k) + q) - (k ^ 3 + p * k + q) := by
      rw [hdiff]; exact mul_pos (by norm_num) (pow_pos hk0 3)
    by_contra hnn
    push Not at hnn
    have hpos_b : 0 < (-k) ^ 3 + p * (-k) + q := by linarith
    exact not_lt_of_ge (mul_nonneg hnn hpos_b.le) hprod_neg
  let s0 : ℝ := -δR + b / 3
  have hs0_pos : 0 < s0 := by
    dsimp only [s0, b]
    have hid : 3 * (-δR + (δL * δR + δR + 1) / 3) = (2 - δL) * (-δR) + 1 := by ring
    have hprod : 0 < (2 - δL) * (-δR) := mul_pos (by linarith) (by linarith)
    linarith
  have hs0_lt_k : s0 < k := by
    by_contra hk_le
    push Not at hk_le
    have hsq : k ^ 2 ≤ s0 ^ 2 := pow_le_pow_left₀ hk0.le hk_le 2
    have hderiv_nn : 0 ≤ 2 * s ^ 2 + 3 * s - 1 - δL * (3 * s ^ 2 + s) := by
      have hid : 3 * (s0 ^ 2 - k ^ 2) = 2 * s ^ 2 + 3 * s - 1 - δL * (3 * s ^ 2 + s) := by
        dsimp only [s0, s, b]
        rw [hk2]
        dsimp only [p, b, c]
        ring
      rw [← hid]
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr hsq)
    have hs_den : 0 < 3 * s ^ 2 + s := by positivity
    have hquad_pos : 0 < 2 * s ^ 2 + 3 * s - 1 := by
      have hmul : 0 < δL * (3 * s ^ 2 + s) := mul_pos hδL0 hs_den
      linarith
    have hs_quarter : 1 / 4 ≤ s := by
      by_contra hlt
      push Not at hlt
      have hsq_s : s ^ 2 < (1 / 4 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hlt
      have hq_neg : 2 * s ^ 2 + 3 * s - 1 < 0 := by linarith
      linarith
    let dL_max : ℝ := (2 * s ^ 2 + 3 * s - 1) / (3 * s ^ 2 + s)
    have hdL_le : δL ≤ dL_max := (le_div_iff₀ hs_den).mpr (by linarith)
    have hdL_max_lt : dL_max < 1 := by
      dsimp only [dL_max]
      rw [div_lt_one hs_den]
      have hid : (1 - s) ^ 2 = (3 * s ^ 2 + s) - (2 * s ^ 2 + 3 * s - 1) := by ring
      have hsq1s : 0 < (1 - s) ^ 2 := sq_pos_of_pos (by linarith)
      linarith
    have hΔ_le : zetaThreeDiscriminant δL (-s) ≤ zetaThreeDiscriminant dL_max (-s) := by
      have hmono : MonotoneOn (fun x ↦ zetaThreeDiscriminant x (-s)) (Set.Ico 0 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
          (fun x _ ↦ (hasDerivAt_zetaThreeDiscriminant s x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hasDerivAt_zetaThreeDiscriminant s x).hasDerivWithinAt)
          (fun x hx ↦ by
            rw [interior_Ico] at hx
            exact (deriv_zetaThreeDiscriminant_pos_on_box hx.1.le hx.2 hs_quarter hs1).le)
      exact hmono ⟨hδL0.le, hδL1⟩ ⟨(lt_of_lt_of_le hδL0 hdL_le).le, hdL_max_lt⟩ hdL_le
    have hΔ_max_neg : zetaThreeDiscriminant dL_max (-s) < 0 := by
      have hfac : zetaThreeDiscriminant dL_max (-s) =
          -(s - 1) ^ 2 * (s + 1) ^ 2 *
            (499 * s ^ 6 + 546 * s ^ 5 + 117 * s ^ 4 + 92 * s ^ 3 + 477 * s ^ 2 + 258 * s + 59) /
            (3 * s + 1) ^ 4 := by
        dsimp only [dL_max]
        rw [zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def]
        field_simp [(by positivity : (3 * s ^ 2 + s) ≠ 0), (by positivity : (3 * s + 1) ≠ 0)]
        ring
      rw [hfac]
      have hnum : 0 < (s - 1) ^ 2 * (s + 1) ^ 2 *
          (499 * s ^ 6 + 546 * s ^ 5 + 117 * s ^ 4 + 92 * s ^ 3 + 477 * s ^ 2 + 258 * s + 59) := by
        have hs_m1 : 0 < (s - 1) ^ 2 := sq_pos_of_neg (by linarith)
        have hp6 : 0 < 499 * s ^ 6 + 546 * s ^ 5 + 117 * s ^ 4 + 92 * s ^ 3 + 477 * s ^ 2 +
            258 * s + 59 := by
          positivity
        positivity
      have hden4 : 0 < (3 * s + 1) ^ 4 := by positivity
      exact div_neg_of_neg_of_pos (by linarith) hden4
    have hδR_eq : δR = -s := by dsimp only [s]; ring
    rw [hδR_eq] at hΔ
    linarith
  let τR : ℝ := k - b / 3
  have hτR_gt : -δR < τR := by dsimp only [τR, s0] at hs0_lt_k ⊢; linarith
  have hP_neg : Polynomial.eval τR (zetaThreeCubicPoly δL δR) < 0 := by
    have hev : Polynomial.eval τR (zetaThreeCubicPoly δL δR) = k ^ 3 + p * k + q := by
      rw [zetaThreeCubicPoly_def, zetaThreeCubicCoeffs_def]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      dsimp only [τR, p, q, b, c, d]
      ring
    linarith
  have hden_pos : 0 < (τR + δR) * (τR ^ 2 - δR) :=
    mul_pos (by linarith) (by linarith [sq_nonneg τR])
  have hdiff_pos : lrrLeftBoundary τR δL δR < lrrRightBoundary τR δL δR := by
    have := lrr_boundary_diff_eq (δL := δL) hδR0 hτR_gt
    have hneg_pos : 0 < -Polynomial.eval τR (zetaThreeCubicPoly δL δR) /
        ((τR + δR) * (τR ^ 2 - δR)) :=
      div_pos (by linarith) hden_pos
    linarith
  exact ⟨τR, (lrrLeftBoundary τR δL δR + lrrRightBoundary τR δL δR) / 2,
    hτR_gt, by linarith, by linarith⟩

private lemma depressed_cubic_pos_of_gt {p q s0 s : ℝ} (hdisc : 0 < 4 * p ^ 3 + 27 * q ^ 2)
    (hs0 : 0 < s0) (hSs0 : 0 < s0 ^ 3 + p * s0 + q) (hgt : s0 < s) :
    0 < s ^ 3 + p * s + q := by
  have hs : 0 < s := lt_trans hs0 hgt
  by_cases hp : 0 ≤ p
  · have hdiff : (s ^ 3 + p * s + q) - (s0 ^ 3 + p * s0 + q) =
        (s - s0) * (s ^ 2 + s * s0 + s0 ^ 2 + p) := by ring
    have hfac : 0 < (s - s0) * (s ^ 2 + s * s0 + s0 ^ 2 + p) :=
      mul_pos (sub_pos.mpr hgt) (by positivity)
    linarith
  · push Not at hp
    let k : ℝ := Real.sqrt (-p / 3)
    have hk0 : 0 < k := Real.sqrt_pos.mpr (by linarith)
    have hk2 : k ^ 2 = -p / 3 := Real.sq_sqrt (by linarith)
    have hp_eq : p = -3 * k ^ 2 := by linarith
    clear_value k
    have hprod : (q - 2 * k ^ 3) * (q + 2 * k ^ 3) = (4 * p ^ 3 + 27 * q ^ 2) / 27 := by
      rw [hp_eq]; ring
    have hprod_pos : 0 < (q - 2 * k ^ 3) * (q + 2 * k ^ 3) := by rw [hprod]; linarith
    rcases lt_trichotomy (q - 2 * k ^ 3) 0 with hneg | hzero | hpos
    · have hmk_neg : q + 2 * k ^ 3 < 0 := neg_of_mul_pos_right hprod_pos hneg.le
      have hdiff_mk : (s0 ^ 3 + p * s0 + q) - (q + 2 * k ^ 3) = (s0 + k) ^ 2 * (s0 - 2 * k) := by
        rw [hp_eq]; ring
      have h1 : 0 < (s0 + k) ^ 2 * (s0 - 2 * k) := by linarith
      have h2 : 0 < (s0 + k) ^ 2 := sq_pos_of_pos (by linarith)
      have hs0_gt_2k : 2 * k < s0 := by
        have := pos_of_mul_pos_right h1 h2.le
        linarith
      have h4k2 : 4 * k ^ 2 < s0 ^ 2 := by
        have := pow_lt_pow_left₀ hs0_gt_2k (by positivity) (by norm_num : 2 ≠ 0)
        linarith [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
      have hquad : 0 < s ^ 2 + s * s0 + s0 ^ 2 + p := by rw [hp_eq]; nlinarith
      have hdiff_s : (s ^ 3 + p * s + q) - (s0 ^ 3 + p * s0 + q) =
          (s - s0) * (s ^ 2 + s * s0 + s0 ^ 2 + p) := by ring
      have hmul : 0 < (s - s0) * (s ^ 2 + s * s0 + s0 ^ 2 + p) :=
        mul_pos (sub_pos.mpr hgt) hquad
      linarith
    · rw [hzero, zero_mul] at hprod_pos
      exact absurd hprod_pos (lt_irrefl 0)
    · have hdiff_k : (s ^ 3 + p * s + q) - (q - 2 * k ^ 3) = (s - k) ^ 2 * (s + 2 * k) := by
        rw [hp_eq]; ring
      have hnn : 0 ≤ (s - k) ^ 2 * (s + 2 * k) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith

/-- Throughout subset `(vii)` (`0 < δ_L < 1, γ_3(δ_L) < δ_R < 0, ζ_3 < 0`), the upper `LRR`-cycle
region `τ_R > -δ_R`, `lrrLeftBoundary < τ_L < lrrRightBoundary` is empty
(`NoninvertibleBCNF1.tex`, lines 581–584 and 1076–1081). -/
theorem lrr_upper_region_empty_of_subset_vii {δL δR : ℝ} (hvii : inQ4Subset .vii (δL, δR))
    {τR : ℝ} (hτR : -δR < τR) :
    lrrRightBoundary τR δL δR ≤ lrrLeftBoundary τR δL δR := by
  rcases (inQ4Subset_vii_iff (δL, δR)).mp hvii with ⟨hδL0, hδL1, _, hδR0, hΔ⟩
  dsimp only at hδL0 hδL1 hδR0 hΔ
  let b : ℝ := δL * δR + δR + 1
  let c : ℝ := -δL * δR ^ 2 + δL * δR + δR ^ 2 - δR - 1
  let d : ℝ := -δL * δR ^ 3 - δL * δR ^ 2 + δL * δR - 2 * δR
  let p : ℝ := c - b ^ 2 / 3
  let q : ℝ := 2 * b ^ 3 / 27 - b * c / 3 + d
  have hdisc_id : 4 * p ^ 3 + 27 * q ^ 2 = -zetaThreeDiscriminant δL δR := by
    dsimp only [p, q, b, c, d]
    rw [zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def]
    ring
  have hdisc_pos : 0 < 4 * p ^ 3 + 27 * q ^ 2 := by linarith
  have hP_eq : ∀ s : ℝ, Polynomial.eval (s - b / 3) (zetaThreeCubicPoly δL δR) =
      s ^ 3 + p * s + q := by
    intro s
    rw [zetaThreeCubicPoly_def, zetaThreeCubicCoeffs_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    dsimp only [p, q, b, c, d]
    ring
  let s0 : ℝ := -δR + b / 3
  have hs0_pos : 0 < s0 := by
    dsimp only [s0, b]
    have hid : 3 * (-δR + (δL * δR + δR + 1) / 3) = (2 - δL) * (-δR) + 1 := by ring
    have hprod : 0 < (2 - δL) * (-δR) := mul_pos (by linarith) (by linarith)
    linarith
  have hSs0_pos : 0 < s0 ^ 3 + p * s0 + q := by
    have hid : s0 ^ 3 + p * s0 + q = -δR * (1 - δL) * (1 - δR) ^ 2 := by
      have hev := hP_eq s0
      have hs0_eq : s0 - b / 3 = -δR := by dsimp only [s0]; ring
      rw [hs0_eq, zetaThreeCubicPoly_def, zetaThreeCubicCoeffs_def] at hev
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hev
      rw [← hev]
      ring
    rw [hid]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))
  let s : ℝ := τR + b / 3
  have hs_gt : s0 < s := by dsimp only [s, s0]; linarith
  have hSs_pos : 0 < s ^ 3 + p * s + q :=
    depressed_cubic_pos_of_gt hdisc_pos hs0_pos hSs0_pos hs_gt
  have hP_pos : 0 < Polynomial.eval τR (zetaThreeCubicPoly δL δR) := by
    have hev := hP_eq s
    have heq : s - b / 3 = τR := by dsimp only [s]; ring
    rw [heq] at hev
    linarith
  have hden_pos : 0 < (τR + δR) * (τR ^ 2 - δR) :=
    mul_pos (by linarith) (by linarith [sq_nonneg τR])
  have hdiff_le := lrr_boundary_diff_eq (δL := δL) hδR0 hτR
  have hneg_neg : -Polynomial.eval τR (zetaThreeCubicPoly δL δR) /
      ((τR + δR) * (τR ^ 2 - δR)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hden_pos
  linarith

/-- Explicit coordinate construction of a strictly admissible (`x_0 < 0 < x_1, x_2`), Schur-stable
period-3 `LRR`-cycle for `0 < δ_L < 1`, `-1 < δ_R < 0`, `τ_R > -δ_R`, and `τ_L` strictly between
`\eqref{eq:tauL1}` and `\eqref{eq:tauL2}` (`μ < 0`). -/
theorem exists_admissibleSchurLRRCycle_of_upper_bounds {τL δL τR δR μ : ℝ}
    (hδL0 : 0 < δL) (hδL1 : δL < 1) (hδR1 : -1 < δR) (hδR0 : δR < 0)
    (hτR : -δR < τR) (hτL_lo : lrrLeftBoundary τR δL δR < τL)
    (hτL_hi : τL < lrrRightBoundary τR δL δR) (hμ : μ < 0) :
    ∃ z₀ z₁ z₂ : ℝ × ℝ,
      z₀.1 < 0 ∧ 0 < z₁.1 ∧ 0 < z₂.1 ∧
        bcnfMap τL δL τR δR μ z₀ = z₁ ∧
        bcnfMap τL δL τR δR μ z₁ = z₂ ∧
        bcnfMap τL δL τR δR μ z₂ = z₀ ∧
        IsSchurMatrix2 (leftPieceMatrix τL δL * rightPieceMatrix τR δR ^ 2) := by
  have hden1 : 0 < τR ^ 2 - δR := by nlinarith [sq_nonneg τR]
  have hden2 : 0 < τR + δR := by linarith
  rw [lrrLeftBoundary_def, div_lt_iff₀ hden1] at hτL_lo
  rw [lrrRightBoundary_def, lt_div_iff₀ hden2] at hτL_hi
  let d₀ : ℝ := τR ^ 2 + (1 + δR) * τR + (1 - δR + δR ^ 2)
  let d₁ : ℝ := τL * (1 + τR) + δL * (τR + δR) + (1 - δR)
  let d₂ : ℝ := τL * (τR + δR) + τR + 1 - δL * (1 - δR)
  let D : ℝ := 1 - (τL * (τR ^ 2 - δR) - τR * (δL + δR)) + δL * δR ^ 2
  have hd₀ : 0 < d₀ := by
    have : d₀ = (τR + (1 + δR) / 2) ^ 2 + (3 / 4 : ℝ) * (1 - δR) ^ 2 := by dsimp only [d₀]; ring
    nlinarith [sq_nonneg (τR + (1 + δR) / 2), sq_nonneg (1 - δR)]
  have hd₂ : d₂ < 0 := by dsimp only [d₂]; linarith
  have hd₁ : d₁ < 0 := by
    have hid : (τR + δR) * d₁ - (1 + τR) * d₂ = (δL - 1) * d₀ := by dsimp only [d₀, d₁, d₂]; ring
    have h1τR : 0 < 1 + τR := by linarith
    exact neg_of_mul_neg_right (by nlinarith) (le_of_lt hden2)
  have hD : 0 < D := by
    have hid : (τR + δR) * D - (τR + δL * δR) * d₀ = -(τR ^ 2 - δR) * d₂ := by
      dsimp only [D, d₀, d₂]; ring
    have hτδ : 0 < τR + δL * δR := by nlinarith
    exact pos_of_mul_pos_right (by nlinarith) (le_of_lt hden2)
  have hschur : IsSchurMatrix2 (leftPieceMatrix τL δL * rightPieceMatrix τR δR ^ 2) := by
    rw [isSchurMatrix2_iff_trace_det, det_leftPiece_mul_rightPiece_sq,
      trace_leftPiece_mul_rightPiece_sq, abs_lt, abs_lt]
    refine ⟨⟨by nlinarith [sq_nonneg δR], by nlinarith [sq_nonneg δR]⟩, ⟨by linarith, ?_⟩⟩
    dsimp only [D] at hD; linarith
  let x₀ : ℝ := μ * d₀ / D
  let x₁ : ℝ := μ * d₁ / D
  let x₂ : ℝ := μ * d₂ / D
  have hx₀ : x₀ < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hμ hd₀) hD
  have hx₁ : 0 < x₁ := div_pos (mul_pos_of_neg_of_neg hμ hd₁) hD
  have hx₂ : 0 < x₂ := div_pos (mul_pos_of_neg_of_neg hμ hd₂) hD
  refine ⟨(x₀, -δR * x₂), (x₁, -δL * x₀), (x₂, -δR * x₁), hx₀, hx₁, hx₂, ?_, ?_, ?_, hschur⟩
  · rw [bcnfMap_of_nonpos τL δL τR δR μ (le_of_lt hx₀), Prod.mk.injEq]
    refine ⟨?_, rfl⟩; dsimp only [x₀, x₁, x₂]; field_simp [ne_of_gt hD]
    have hm := congrArg (fun t ↦ μ * t)
      (by dsimp only [D, d₀, d₁, d₂]; ring : d₁ - τL * d₀ + δR * d₂ = D)
    linarith
  · rw [bcnfMap_of_pos τL δL τR δR μ hx₁, Prod.mk.injEq]
    refine ⟨?_, rfl⟩; dsimp only [x₀, x₁, x₂]; field_simp [ne_of_gt hD]
    have hm := congrArg (fun t ↦ μ * t)
      (by dsimp only [D, d₀, d₁, d₂]; ring : d₂ - τR * d₁ + δL * d₀ = D)
    linarith
  · rw [bcnfMap_of_pos τL δL τR δR μ hx₂, Prod.mk.injEq]
    refine ⟨?_, rfl⟩; dsimp only [x₀, x₁, x₂]; field_simp [ne_of_gt hD]
    have hm := congrArg (fun t ↦ μ * t)
      (by dsimp only [D, d₀, d₁, d₂]; ring : d₀ - τR * d₂ + δR * d₁ = D)
    linarith

/-- For every `(δ_L, δ_R)` in subset `(i)` (`inQ4Subset .i (δ_L, δ_R)`) and `μ < 0`, there exist
parameters `(τ_L, τ_R)` in the upper `LRR` region (`τ_R > -δ_R`) for which `bcnfMap` possesses a
strictly admissible (`x_0 < 0 < x_1, x_2`), Schur-stable period-3 `LRR`-cycle. -/
theorem exists_admissibleSchurLRRCycle_in_subset_i {δL δR μ : ℝ}
    (hi : inQ4Subset .i (δL, δR)) (hμ : μ < 0) :
    ∃ τL τR : ℝ, ∃ z₀ z₁ z₂ : ℝ × ℝ,
      z₀.1 < 0 ∧ 0 < z₁.1 ∧ 0 < z₂.1 ∧
        bcnfMap τL δL τR δR μ z₀ = z₁ ∧
        bcnfMap τL δL τR δR μ z₁ = z₂ ∧
        bcnfMap τL δL τR δR μ z₂ = z₀ ∧
        IsSchurMatrix2 (leftPieceMatrix τL δL * rightPieceMatrix τR δR ^ 2) := by
  obtain ⟨τR, τL, hτR, hτL_lo, hτL_hi⟩ := lrr_upper_region_nonempty_of_subset_i hi
  rcases (inQ4Subset_i_iff (δL, δR)).mp hi with ⟨hδL0, hδL1, hδR1, hδR0, _⟩
  exact ⟨τL, τR, exists_admissibleSchurLRRCycle_of_upper_bounds
    hδL0 hδL1 hδR1 hδR0 hτR hτL_lo hτL_hi hμ⟩

/-- Throughout subset `(vii)` (`inQ4Subset .vii (δ_L, δ_R)`) with `μ < 0`, no admissible
Schur-stable `LRR`-cycle can exist in the upper half-plane `τ_R > -δ_R` (`NoninvertibleBCNF1.tex`,
lines 581–584 and 1076–1081). -/
theorem no_admissibleSchurLRRCycle_upper_of_subset_vii {δL δR μ : ℝ}
    (hvii : inQ4Subset .vii (δL, δR)) (hμ : μ < 0) {τL τR : ℝ} (hτR : -δR < τR)
    (z₀ z₁ z₂ : ℝ × ℝ) (hz₀ : z₀.1 < 0) (hz₁ : 0 < z₁.1) (hz₂ : 0 < z₂.1)
    (h01 : bcnfMap τL δL τR δR μ z₀ = z₁) (h12 : bcnfMap τL δL τR δR μ z₁ = z₂)
    (h20 : bcnfMap τL δL τR δR μ z₂ = z₀) :
    ¬ IsSchurMatrix2 (leftPieceMatrix τL δL * rightPieceMatrix τR δR ^ 2) := by
  intro hschur
  have hδR0 : δR < 0 := (inQ4Subset_vii_iff (δL, δR)).mp hvii |>.2.2.2.1
  rw [bcnfMap_of_nonpos τL δL τR δR μ hz₀.le, Prod.mk.injEq] at h01
  rw [bcnfMap_of_pos τL δL τR δR μ hz₁, Prod.mk.injEq] at h12
  rw [bcnfMap_of_pos τL δL τR δR μ hz₂, Prod.mk.injEq] at h20
  have heq1 : z₁.1 - τL * z₀.1 + δR * z₂.1 = μ := by linarith [h01.1, h20.2]
  have heq2 : z₂.1 - τR * z₁.1 + δL * z₀.1 = μ := by linarith [h12.1, h01.2]
  have heq3 : z₀.1 - τR * z₂.1 + δR * z₁.1 = μ := by linarith [h20.1, h12.2]
  let D : ℝ := 1 - (τL * (τR ^ 2 - δR) - τR * (δL + δR)) + δL * δR ^ 2
  let d₂ : ℝ := τL * (τR + δR) + τR + 1 - δL * (1 - δR)
  have hdz : D * z₂.1 = μ * d₂ := by
    have hcomb := congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg (fun t ↦ (τR + δL * δR) * t) heq1)
        (congrArg (fun t ↦ (1 + τL * δR) * t) heq2))
      (congrArg (fun t ↦ (τL * τR - δL) * t) heq3)
    dsimp only [D, d₂]
    linarith [hcomb]
  rw [isSchurMatrix2_iff_trace_det, trace_leftPiece_mul_rightPiece_sq,
    det_leftPiece_mul_rightPiece_sq, abs_lt, abs_lt] at hschur
  have hD : 0 < D := by dsimp only [D]; linarith [hschur.2.2]
  have hd₂ : d₂ < 0 := by
    have : μ * d₂ > 0 := by rw [← hdz]; exact mul_pos hD hz₂
    exact neg_of_mul_pos_right this hμ.le
  have hden2 : 0 < τR + δR := by linarith
  have hτL_hi : τL < lrrRightBoundary τR δL δR := by
    rw [lrrRightBoundary_def, lt_div_iff₀ hden2]
    dsimp only [d₂] at hd₂; linarith
  have hden1 : 0 < τR ^ 2 - δR := by nlinarith [sq_nonneg τR]
  have hτL_lo : lrrLeftBoundary τR δL δR < τL := by
    rw [lrrLeftBoundary_def, div_lt_iff₀ hden1]
    linarith [hschur.2.1]
  exact not_lt_of_ge (lrr_upper_region_empty_of_subset_vii hvii hτR) (lt_trans hτL_lo hτL_hi)

/-- Above `γ_3` (`0 < δ_L`, `γ_3(δ_L) < δ_R < 0`, covering subsets `(i)`, `(ii)`, `(iii)`, and
`(vii)`), there exist parameters `(τ_L, τ_R)` in the lower region `τ_R < -δ_R` for which
`bcnfMap` possesses a strictly admissible (`x_0 < 0 < x_1, x_2`), Schur-stable period-3
`LRR`-cycle (`NoninvertibleBCNF1.tex`, lines 581–584). -/
theorem exists_admissibleSchurLRRCycle_lower_of_gt_gammaThree {δL δR μ : ℝ}
    (hδL0 : 0 < δL) (hγ3 : gammaThreeCurve δL < δR) (hδR0 : δR < 0) (hμ : μ < 0) :
    ∃ τL τR : ℝ, τR < -δR ∧
      ∃ z₀ z₁ z₂ : ℝ × ℝ,
        z₀.1 < 0 ∧ 0 < z₁.1 ∧ 0 < z₂.1 ∧
          bcnfMap τL δL τR δR μ z₀ = z₁ ∧
          bcnfMap τL δL τR δR μ z₁ = z₂ ∧
          bcnfMap τL δL τR δR μ z₂ = z₀ ∧
          IsSchurMatrix2 (leftPieceMatrix τL δL * rightPieceMatrix τR δR ^ 2) := by
  have hs0 : 0 < Real.sqrt δL := Real.sqrt_pos.mpr hδL0
  rw [gammaThreeCurve_def] at hγ3
  have hlt_inv : -δR < 1 / Real.sqrt δL := by
    linarith [show -1 / Real.sqrt δL = -(1 / Real.sqrt δL) by ring]
  have hsq_lt : δR ^ 2 < 1 / δL := by
    have h1 : (-δR) ^ 2 < (1 / Real.sqrt δL) ^ 2 := by nlinarith
    have h2 : (1 / Real.sqrt δL) ^ 2 = 1 / δL := by
      rw [div_pow, one_pow, Real.sq_sqrt hδL0.le]
    nlinarith
  have hdet_lt : δL * δR ^ 2 < 1 := by
    have := (lt_div_iff₀ hδL0).mp hsq_lt
    linarith
  let τR : ℝ := -(10 / δL + 10 * |δR| / δL + 10 * |δR| + 3 * δL + 10)
  have hτR_neg : τR < -4 := by
    dsimp only [τR]
    have h1 : 0 < 10 / δL := by positivity
    have h2 : 0 ≤ 10 * |δR| / δL := by positivity
    have h3 : 0 ≤ 10 * |δR| := by positivity
    have h4 : 0 < 3 * δL := by positivity
    linarith
  have hτR_lt : τR < -δR := by
    have h4 : |δR| = -δR := abs_of_neg hδR0
    dsimp only [τR]
    have h1 : 0 < 10 / δL := by positivity
    have h2 : 0 ≤ 10 * |δR| / δL := by positivity
    have h3 : 0 < 3 * δL := by positivity
    linarith
  have hden : 0 < τR ^ 2 - δR := by nlinarith [sq_nonneg τR]
  let τL : ℝ := τR * (δL + δR) / (τR ^ 2 - δR)
  have htr_zero : τL * (τR ^ 2 - δR) - τR * (δL + δR) = 0 := by
    dsimp only [τL]; field_simp [hden.ne']; ring
  let d₀ : ℝ := τR ^ 2 + (1 + δR) * τR + (1 - δR + δR ^ 2)
  let d₁ : ℝ := τL * (1 + τR) + δL * (τR + δR) + (1 - δR)
  let d₂ : ℝ := τL * (τR + δR) + τR + 1 - δL * (1 - δR)
  let D : ℝ := 1 - (τL * (τR ^ 2 - δR) - τR * (δL + δR)) + δL * δR ^ 2
  have hD_eq : D = 1 + δL * δR ^ 2 := by dsimp only [D]; linarith [htr_zero]
  have hD : 0 < D := by rw [hD_eq]; positivity
  have hd₀ : 0 < d₀ := by
    have : d₀ = (τR + (1 + δR) / 2) ^ 2 + (3 / 4 : ℝ) * (1 - δR) ^ 2 := by dsimp only [d₀]; ring
    nlinarith [sq_nonneg (τR + (1 + δR) / 2), sq_nonneg (1 - δR)]
  have hratio1_nn : 0 ≤ τR * (1 + τR) / (τR ^ 2 - δR) :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) hden.le
  have hratio1_le : τR * (1 + τR) / (τR ^ 2 - δR) ≤ 1 := by
    rw [div_le_one hden]; nlinarith [sq_nonneg τR]
  have hterm_d1 : τL * (1 + τR) ≤ δL + |δR| := by
    have hprod : τL * (1 + τR) = (δL + δR) * (τR * (1 + τR) / (τR ^ 2 - δR)) := by
      dsimp only [τL]; ring
    rw [hprod]
    calc (δL + δR) * (τR * (1 + τR) / (τR ^ 2 - δR))
        ≤ |δL + δR| * (τR * (1 + τR) / (τR ^ 2 - δR)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hratio1_nn
      _ ≤ |δL + δR| * 1 := mul_le_mul_of_nonneg_left hratio1_le (abs_nonneg _)
      _ ≤ δL + |δR| := by simpa [mul_one, abs_of_pos hδL0] using abs_add_le δL δR
  have hδLτR : δL * τR = -(10 + 10 * |δR| + 10 * δL * |δR| + 3 * δL ^ 2 + 10 * δL) := by
    dsimp only [τR]; field_simp [hδL0.ne']
  have hd₁ : d₁ < 0 := by
    have h1 : 1 - δR = 1 + |δR| := by rw [abs_of_neg hδR0]; ring
    have h2 : δL * δR < 0 := mul_neg_of_pos_of_neg hδL0 hδR0
    have h3 : 0 ≤ 10 * δL * |δR| := by positivity
    have h4 : 0 ≤ 3 * δL ^ 2 := by positivity
    dsimp only [d₁]
    linarith
  have hratio2_nn : 0 ≤ τR * (τR + δR) / (τR ^ 2 - δR) :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) hden.le
  have hratio2_le : τR * (τR + δR) / (τR ^ 2 - δR) ≤ 2 := by
    rw [div_le_iff₀ hden]
    have hτR_neg_abs : |δR| ≤ -τR := by
      dsimp only [τR]
      have h1 : 0 < 10 / δL := by positivity
      have h2 : 0 ≤ 10 * |δR| / δL := by positivity
      have h3 : 0 < 3 * δL := by positivity
      linarith [abs_nonneg δR]
    have hsum_nonneg : 0 ≤ -τR + δR := by
      have : |δR| = -δR := abs_of_neg hδR0
      linarith
    have hmul_nn : 0 ≤ (-τR) * (-τR + δR) := mul_nonneg (by linarith) hsum_nonneg
    have hid : 2 * (τR ^ 2 - δR) - τR * (τR + δR) = (-τR) * (-τR + δR) + 2 * (-δR) := by ring
    linarith
  have hterm_d2 : τL * (τR + δR) ≤ 2 * (δL + |δR|) := by
    have hprod : τL * (τR + δR) = (δL + δR) * (τR * (τR + δR) / (τR ^ 2 - δR)) := by
      dsimp only [τL]; ring
    rw [hprod]
    calc (δL + δR) * (τR * (τR + δR) / (τR ^ 2 - δR))
        ≤ |δL + δR| * (τR * (τR + δR) / (τR ^ 2 - δR)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hratio2_nn
      _ ≤ |δL + δR| * 2 := mul_le_mul_of_nonneg_left hratio2_le (abs_nonneg _)
      _ = 2 * |δL + δR| := by ring
      _ ≤ 2 * (δL + |δR|) := by
          have := abs_add_le δL δR
          rw [abs_of_pos hδL0] at this
          linarith
  have hd₂ : d₂ < 0 := by
    have hτR_ub : τR ≤ -10 - 10 * |δR| - 3 * δL := by
      dsimp only [τR]
      have h1 : 0 < 10 / δL := by positivity
      have h2 : 0 ≤ 10 * |δR| / δL := by positivity
      linarith
    have hδL_pos_mul : 0 < δL * (1 - δR) := mul_pos hδL0 (by linarith)
    dsimp only [d₂]
    linarith [abs_nonneg δR]
  have hschur : IsSchurMatrix2 (leftPieceMatrix τL δL * rightPieceMatrix τR δR ^ 2) := by
    rw [isSchurMatrix2_iff_trace_det, det_leftPiece_mul_rightPiece_sq,
      trace_leftPiece_mul_rightPiece_sq, htr_zero, abs_lt, abs_lt]
    have hnn : 0 ≤ δL * δR ^ 2 := by positivity
    exact ⟨⟨by linarith, hdet_lt⟩, ⟨by linarith, by linarith⟩⟩
  let x₀ : ℝ := μ * d₀ / D
  let x₁ : ℝ := μ * d₁ / D
  let x₂ : ℝ := μ * d₂ / D
  have hx₀ : x₀ < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hμ hd₀) hD
  have hx₁ : 0 < x₁ := div_pos (mul_pos_of_neg_of_neg hμ hd₁) hD
  have hx₂ : 0 < x₂ := div_pos (mul_pos_of_neg_of_neg hμ hd₂) hD
  refine ⟨τL, τR, hτR_lt, (x₀, -δR * x₂), (x₁, -δL * x₀), (x₂, -δR * x₁),
    hx₀, hx₁, hx₂, ?_, ?_, ?_, hschur⟩
  · rw [bcnfMap_of_nonpos τL δL τR δR μ (le_of_lt hx₀), Prod.mk.injEq]
    refine ⟨?_, rfl⟩; dsimp only [x₀, x₁, x₂]; field_simp [ne_of_gt hD]
    have hm := congrArg (fun t ↦ μ * t)
      (by dsimp only [D, d₀, d₁, d₂]; ring : d₁ - τL * d₀ + δR * d₂ = D)
    linarith
  · rw [bcnfMap_of_pos τL δL τR δR μ hx₁, Prod.mk.injEq]
    refine ⟨?_, rfl⟩; dsimp only [x₀, x₁, x₂]; field_simp [ne_of_gt hD]
    have hm := congrArg (fun t ↦ μ * t)
      (by dsimp only [D, d₀, d₁, d₂]; ring : d₂ - τR * d₁ + δL * d₀ = D)
    linarith
  · rw [bcnfMap_of_pos τL δL τR δR μ hx₂, Prod.mk.injEq]
    refine ⟨?_, rfl⟩; dsimp only [x₀, x₁, x₂]; field_simp [ne_of_gt hD]
    have hm := congrArg (fun t ↦ μ * t)
      (by dsimp only [D, d₀, d₁, d₂]; ring : d₀ - τR * d₂ + δR * d₁ = D)
    linarith

/-- For `μ < 0`, a subset `s` of `Q_4` admits a strictly admissible Schur-stable `LRR`-cycle
if and only if `s` is one of `(i)`, `(ii)`, `(iii)`, or `(vii)` (`\S 3.2`, lines 532–584). -/
theorem exists_admissibleSchurLRRCycle_inQ4Subset_iff {s : Q4Subset} {p : ℝ × ℝ}
    (hp : inQ4Subset s p) {μ : ℝ} (hμ : μ < 0) :
    (∃ τL τR : ℝ, ∃ z₀ z₁ z₂ : ℝ × ℝ,
      z₀.1 < 0 ∧ 0 < z₁.1 ∧ 0 < z₂.1 ∧
        bcnfMap τL p.1 τR p.2 μ z₀ = z₁ ∧
        bcnfMap τL p.1 τR p.2 μ z₁ = z₂ ∧
        bcnfMap τL p.1 τR p.2 μ z₂ = z₀ ∧
        IsSchurMatrix2 (leftPieceMatrix τL p.1 * rightPieceMatrix τR p.2 ^ 2)) ↔
      s = .i ∨ s = .ii ∨ s = .iii ∨ s = .vii := by
  have hq := inQ4Subset_subset_fourthQuadrant s hp
  have hδL := (mem_fourthQuadrant_iff.mp hq).1
  constructor
  · rintro ⟨τL, τR, _, _, _, _, _, _, _, _, _, hschur⟩
    cases s
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [inQ4Subset_iv_iff] at hp
      exact absurd hschur (not_isSchurMatrix2_lrr_below_gammaThree hδL hp.2)
    · rw [inQ4Subset_v_iff] at hp
      have hord := gammaTwoCurve_lt_gammaThreeCurve_lt_neg_one hp.1 hp.2.1
      exact absurd hschur
        (not_isSchurMatrix2_lrr_below_gammaThree hδL (by linarith [hp.2.2, hord.1]))
    · rw [inQ4Subset_vi_iff] at hp
      exact absurd hschur (not_isSchurMatrix2_lrr_below_gammaThree hδL hp.2.2.2)
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact exists_admissibleSchurLRRCycle_in_subset_i hp hμ
    · rw [inQ4Subset_ii_iff] at hp
      have hord := neg_one_lt_gammaThreeCurve_lt_gammaTwoCurve hp.1
      obtain ⟨τL, τR, _, res⟩ := exists_admissibleSchurLRRCycle_lower_of_gt_gammaThree
        hδL (by linarith [hp.2.1, hord.2.1]) hp.2.2 hμ
      exact ⟨τL, τR, res⟩
    · rw [inQ4Subset_iii_iff] at hp
      have hord := neg_one_lt_gammaThreeCurve_lt_gammaTwoCurve hp.1
      obtain ⟨τL, τR, _, res⟩ := exists_admissibleSchurLRRCycle_lower_of_gt_gammaThree
        hδL hp.2.1 (by linarith [hp.2.2, hord.2.2]) hμ
      exact ⟨τL, τR, res⟩
    · rw [inQ4Subset_vii_iff] at hp
      obtain ⟨τL, τR, _, res⟩ := exists_admissibleSchurLRRCycle_lower_of_gt_gammaThree
        hδL hp.2.2.1 hp.2.2.2.1 hμ
      exact ⟨τL, τR, res⟩

end Papers.arxiv_2210_14445
