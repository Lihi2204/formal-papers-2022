module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2201_05704.ConvexProgram
public import Papers.arxiv_2201_05704.MainCerts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Even Bound (`3 / 8`), Theorem 1 (`0.379005 ≤ μ`), and Table 3 Ellipses

This module proves the Section 4 even-overlap lower bound `(3 / 8 : ℝ) ≤ overlapSupNorm f` and
Theorem 1 (: `(0.379005 : ℝ) ≤ minOverlapConstant`) of Ethan Patrick White,
*"Erdős' minimum overlap problem"* (`arXiv:2201.05704v1`) unconditionally under standard Lean
axioms, together with Table 3 initial-point records and their containment in
the final region .

## Main declarations

* `Papers.arxiv_2201_05704.three_eighths_le_overlapSupNorm_of_even`: Section 4 even-overlap lower
  bound `0.375 ≤ ‖M‖_∞` (`minimum_overlap_7.tex:379`).
* `Papers.arxiv_2201_05704.overlapSupNorm_ge_of_dualCert`: continuous weak-duality soundness
  theorem for `DualCert`.
* `Papers.arxiv_2201_05704.not_mem_box_of_infeasCert`: pure-`f` infeasibility soundness theorem
  for `InfeasCert`.
* `Papers.arxiv_2201_05704.theorem_one_minOverlapConstant`: Theorem 1,
  `0.379005 ≤ minOverlapConstant`.
* `Papers.arxiv_2201_05704.moser_lower_bound_of_theorem_one`: Moser's prior bound
  `√(4 - √15) ≤ minOverlapConstant` as a corollary of Theorem 1.
* `Papers.arxiv_2201_05704.Table3Row`, `Papers.arxiv_2201_05704.table3Rows`,
  `Papers.arxiv_2201_05704.forall_table3Rows_mem_lastRegion`: Table 3
  parameter records and Figure 1 initial-point containment.

## Source correspondence

* Section 1 (`minimum_overlap_7.tex`, lines 86–94, ): Theorem 1 and comparison with
  Moser's `√(4 - √15)`.
* Section 4 (`minimum_overlap_7.tex`, line 379): `‖M‖_∞ ≥ 0.375` for even `M`.
* Section 5.1 (`minimum_overlap_7.tex`, lines 589–649, Table 3 , Fig. 1
  , ): reduction over parameter space and proof of Theorem 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_05704

open MeasureTheory

/-! ### Sinc interval enclosure and 1D quadratic box lower bound -/

private lemma sincCoeff_bounds {m : ℕ} (hm : 1 ≤ m) :
    (sincCoeffLoZ m : ℝ) / 10 ^ 7 ≤ 4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi) ∧
      4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi) ≤
        (sincCoeffHiZ m : ℝ) / 10 ^ 7 := by
  unfold sincCoeffLoZ sincCoeffHiZ
  have hm0 : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hm2 : m % 2 = 0
  · simp only [hm0, hm2, or_true, ↓reduceIte, Int.cast_zero, zero_div]
    have hsin : Real.sin ((m : ℝ) * Real.pi / 2) = 0 := by
      have hm_eq : m = 2 * (m / 2) := by omega
      rw [hm_eq, show ((2 * (m / 2) : ℕ) : ℝ) * Real.pi / 2 =
          ((m / 2 : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
    rw [hsin, mul_zero, zero_div]
    exact ⟨le_rfl, le_rfl⟩
  · simp only [hm0, hm2, or_self, ↓reduceIte]
    let r := (m - 1) / 2
    have hm_eq : m = 2 * (r + 1) - 1 := by dsimp [r]; omega
    have hsin : Real.sin ((m : ℝ) * Real.pi / 2) = (-1 : ℝ) ^ r := by
      rw [hm_eq, mul_comm ((2 * (r + 1) - 1 : ℕ) : ℝ) Real.pi,
        sin_pi_mul_two_mul_sub_one_div_two (by omega : 1 ≤ r + 1),
        show r + 1 + 1 = r + 2 by omega, pow_add, sq]; ring
    have hpi_gt : (314159265 : ℝ) / 10 ^ 8 < Real.pi := by
      have := Real.pi_gt_d20; linarith
    have hpi_lt : Real.pi < (314159266 : ℝ) / 10 ^ 8 := by
      have := Real.pi_lt_d20; linarith
    have hlo_den : 0 < m * 314159265 := by positivity
    have hhi_den : 0 < m * 314159266 := by positivity
    have h_abs_lo : ((4 * 10 ^ 15 / (m * 314159266) : ℕ) : ℝ) / 10 ^ 7 ≤
        4 / ((m : ℝ) * Real.pi) := by
      have hdiv : ((4 * 10 ^ 15 / (m * 314159266) : ℕ) : ℝ) * ((m : ℝ) * 314159266) ≤
          (4 : ℝ) * 10 ^ 15 := by
        exact_mod_cast Nat.div_mul_le_self (4 * 10 ^ 15) (m * 314159266)
      have h1 : ((4 * 10 ^ 15 / (m * 314159266) : ℕ) : ℝ) / 10 ^ 7 ≤
          4 / ((m : ℝ) * ((314159266 : ℝ) / 10 ^ 8)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          ((4 * 10 ^ 15 / (m * 314159266) : ℕ) : ℝ) * ((m : ℝ) * (314159266 / 10 ^ 8))
              = (((4 * 10 ^ 15 / (m * 314159266) : ℕ) : ℝ) * ((m : ℝ) * 314159266)) / 10 ^ 8 :=
                by ring
          _ ≤ (4 * 10 ^ 15 : ℝ) / 10 ^ 8 := div_le_div_of_nonneg_right hdiv (by positivity)
          _ = 4 * 10 ^ 7 := by norm_num
      have h2 : 4 / ((m : ℝ) * ((314159266 : ℝ) / 10 ^ 8)) ≤ 4 / ((m : ℝ) * Real.pi) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hmR Real.pi_pos)
          (mul_le_mul_of_nonneg_left hpi_lt.le hmR.le)
      exact h1.trans h2
    have h_abs_hi : 4 / ((m : ℝ) * Real.pi) ≤
        ((ceilDivNat (4 * 10 ^ 15) (m * 314159265) : ℕ) : ℝ) / 10 ^ 7 := by
      have hceil := real_le_ceilDivNat_mul (a := 4 * 10 ^ 15) hlo_den
      have h1 : 4 / ((m : ℝ) * Real.pi) ≤ 4 / ((m : ℝ) * ((314159265 : ℝ) / 10 ^ 8)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hpi_gt.le hmR.le)
      have h2 : 4 / ((m : ℝ) * ((314159265 : ℝ) / 10 ^ 8)) ≤
          ((ceilDivNat (4 * 10 ^ 15) (m * 314159265) : ℕ) : ℝ) / 10 ^ 7 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          4 * (10 : ℝ) ^ 7 = ((4 * 10 ^ 15 : ℕ) : ℝ) / 10 ^ 8 := by norm_num
          _ ≤ ((ceilDivNat (4 * 10 ^ 15) (m * 314159265) : ℕ) : ℝ) *
                ((m * 314159265 : ℕ) : ℝ) / 10 ^ 8 :=
              div_le_div_of_nonneg_right hceil (by positivity)
          _ = ((ceilDivNat (4 * 10 ^ 15) (m * 314159265) : ℕ) : ℝ) *
                ((m : ℝ) * ((314159265 : ℝ) / 10 ^ 8)) := by
              rw [Nat.cast_mul]; push_cast; ring
      exact h1.trans h2
    have h_split : (if r % 2 = 0 then
          ((4 * 10 ^ 15 / (m * 314159266) : ℕ) : ℝ)
        else -((ceilDivNat (4 * 10 ^ 15) (m * 314159265) : ℕ) : ℝ)) / 10 ^ 7 ≤
        4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi) ∧
      4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi) ≤
        (if r % 2 = 0 then
          ((ceilDivNat (4 * 10 ^ 15) (m * 314159265) : ℕ) : ℝ)
        else -((4 * 10 ^ 15 / (m * 314159266) : ℕ) : ℝ)) / 10 ^ 7 := by
      split_ifs with hr
      · have hpow : (-1 : ℝ) ^ r = 1 := by
          rw [show r = 2 * (r / 2) by omega, pow_mul, neg_one_sq, one_pow]
        rw [hsin, hpow, mul_one]; exact ⟨h_abs_lo, h_abs_hi⟩
      · have hpow : (-1 : ℝ) ^ r = -1 := by
          rw [show r = 2 * (r / 2) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow]; ring
        rw [hsin, hpow, mul_neg_one]
        exact ⟨by rw [neg_div, neg_div]; exact neg_le_neg h_abs_hi,
          by rw [neg_div, neg_div]; exact neg_le_neg h_abs_lo⟩
    simpa only [sincCoeffLoZ, sincCoeffHiZ, hm0, hm2, or_self, ↓reduceIte, r,
      apply_ite (Int.cast (R := ℝ)), Int.cast_neg, Int.cast_natCast] using h_split

private lemma minQuadLB11_le (A B loZ hiZ : ℤ) {x : ℝ}
    (hlo : (loZ : ℝ) / 1000 ≤ x) (hhi : x ≤ (hiZ : ℝ) / 1000) :
    (minQuadLB11 A B loZ hiZ : ℝ) / (2 * 10 ^ 11) ≤
      ((A : ℝ) * x ^ 2 + (B : ℝ) * x) / (2 * 10 ^ 5) := by
  let lo : ℝ := (loZ : ℝ) / 1000
  let hi : ℝ := (hiZ : ℝ) / 1000
  have he1 : ((A * loZ * loZ + 1000 * B * loZ : ℤ) : ℝ) / (2 * 10 ^ 11) =
      ((A : ℝ) * lo ^ 2 + (B : ℝ) * lo) / (2 * 10 ^ 5) := by
    dsimp [lo]; push_cast; ring
  have he2 : ((A * hiZ * hiZ + 1000 * B * hiZ : ℤ) : ℝ) / (2 * 10 ^ 11) =
      ((A : ℝ) * hi ^ 2 + (B : ℝ) * hi) / (2 * 10 ^ 5) := by
    dsimp [hi]; push_cast; ring
  have h10_5 : (0 : ℝ) < 2 * 10 ^ 5 := by positivity
  have h10_11 : (0 : ℝ) < 2 * 10 ^ 11 := by positivity
  unfold minQuadLB11
  split_ifs with hcond
  · rcases hcond with ⟨hA, _, _⟩
    have hAR : (0 : ℝ) < (A : ℝ) := Int.cast_pos.mpr hA
    have h4A : (4 * A : ℤ) ≠ 0 := by omega
    have hed := Int.mul_ediv_add_emod (-1000000 * B * B) (4 * A)
    have hmod := Int.emod_nonneg (-1000000 * B * B) h4A
    have hZ : 4 * A * ((-1000000 * B * B) / (4 * A)) ≤ -1000000 * B * B := by linarith
    have hR : (4 * (A : ℝ)) * ((((-1000000 * B * B) / (4 * A) : ℤ) : ℝ) / (2 * 10 ^ 11)) ≤
        -(B : ℝ) ^ 2 / (2 * 10 ^ 5) := by
      have hZR : (4 * (A : ℝ)) * ((((-1000000 * B * B) / (4 * A) : ℤ) : ℝ)) ≤
          -1000000 * (B : ℝ) * (B : ℝ) := by exact_mod_cast hZ
      calc
        (4 * (A : ℝ)) * ((((-1000000 * B * B) / (4 * A) : ℤ) : ℝ) / (2 * 10 ^ 11))
            = ((4 * (A : ℝ)) * (((-1000000 * B * B) / (4 * A) : ℤ) : ℝ)) /
                (2 * 10 ^ 11) := by ring
        _ ≤ (-1000000 * (B : ℝ) * (B : ℝ)) / (2 * 10 ^ 11) :=
            div_le_div_of_nonneg_right hZR h10_11.le
        _ = -(B : ℝ) ^ 2 / (2 * 10 ^ 5) := by ring
    have hmin_le : ((min (min (A * loZ * loZ + 1000 * B * loZ)
          (A * hiZ * hiZ + 1000 * B * hiZ)) ((-1000000 * B * B) / (4 * A)) : ℤ) : ℝ) /
          (2 * 10 ^ 11) ≤
        ((((-1000000 * B * B) / (4 * A) : ℤ) : ℝ)) / (2 * 10 ^ 11) := by
      exact_mod_cast div_le_div_of_nonneg_right
        (Int.cast_le (R := ℝ).mpr (min_le_right _ _)) h10_11.le
    have hsq : 0 ≤ (2 * (A : ℝ) * x + (B : ℝ)) ^ 2 := sq_nonneg _
    have hcomp : -(B : ℝ) ^ 2 ≤ 4 * (A : ℝ) * ((A : ℝ) * x ^ 2 + (B : ℝ) * x) := by linarith
    have hvx : ((((-1000000 * B * B) / (4 * A) : ℤ) : ℝ)) / (2 * 10 ^ 11) ≤
        ((A : ℝ) * x ^ 2 + (B : ℝ) * x) / (2 * 10 ^ 5) := by
      have h4A_pos : (0 : ℝ) < 4 * (A : ℝ) := by positivity
      have hdiv : 4 * (A : ℝ) * (((((-1000000 * B * B) / (4 * A) : ℤ) : ℝ)) / (2 * 10 ^ 11)) ≤
          4 * (A : ℝ) * (((A : ℝ) * x ^ 2 + (B : ℝ) * x) / (2 * 10 ^ 5)) := by
        calc
          _ ≤ -(B : ℝ) ^ 2 / (2 * 10 ^ 5) := hR
          _ ≤ (4 * (A : ℝ) * ((A : ℝ) * x ^ 2 + (B : ℝ) * x)) / (2 * 10 ^ 5) :=
              div_le_div_of_nonneg_right hcomp h10_5.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left hdiv h4A_pos
    exact hmin_le.trans hvx
  · have hmin1 : ((min (A * loZ * loZ + 1000 * B * loZ)
          (A * hiZ * hiZ + 1000 * B * hiZ) : ℤ) : ℝ) / (2 * 10 ^ 11) ≤
        ((A : ℝ) * lo ^ 2 + (B : ℝ) * lo) / (2 * 10 ^ 5) := by
      rw [← he1]
      exact div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr (min_le_left _ _)) h10_11.le
    have hmin2 : ((min (A * loZ * loZ + 1000 * B * loZ)
          (A * hiZ * hiZ + 1000 * B * hiZ) : ℤ) : ℝ) / (2 * 10 ^ 11) ≤
        ((A : ℝ) * hi ^ 2 + (B : ℝ) * hi) / (2 * 10 ^ 5) := by
      rw [← he2]
      exact div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr (min_le_right _ _)) h10_11.le
    by_cases hA : A ≤ 0
    · rcases eq_or_lt_of_le (hlo.trans hhi : lo ≤ hi) with h_eq | hlt
      · have hxeq : x = lo := le_antisymm (hhi.trans_eq h_eq.symm) hlo
        exact hmin1.trans (le_of_eq (by rw [hxeq]))
      · have hAR : (A : ℝ) ≤ 0 := Int.cast_nonpos.mpr hA
        have hx1 : 0 ≤ x - lo := by dsimp [lo]; linarith
        have hx2 : 0 ≤ hi - x := by dsimp [hi]; linarith
        have hx3 : 0 ≤ hi - lo := by linarith
        have hdiff : ((A : ℝ) * x ^ 2 + (B : ℝ) * x) * (hi - lo) -
            (((hi - x) * ((A : ℝ) * lo ^ 2 + (B : ℝ) * lo) +
              (x - lo) * ((A : ℝ) * hi ^ 2 + (B : ℝ) * hi))) =
            -(A : ℝ) * (x - lo) * (hi - x) * (hi - lo) := by ring
        have hrhs : 0 ≤ -(A : ℝ) * (x - lo) * (hi - x) * (hi - lo) := by
          have ha1 : 0 ≤ -(A : ℝ) := neg_nonneg.mpr hAR
          positivity
        have hconv : ((hi - x) * (((A : ℝ) * lo ^ 2 + (B : ℝ) * lo) / (2 * 10 ^ 5)) +
              (x - lo) * (((A : ℝ) * hi ^ 2 + (B : ℝ) * hi) / (2 * 10 ^ 5))) ≤
            (((A : ℝ) * x ^ 2 + (B : ℝ) * x) / (2 * 10 ^ 5)) * (hi - lo) := by
          have hlin_num : (hi - x) * ((A : ℝ) * lo ^ 2 + (B : ℝ) * lo) +
              (x - lo) * ((A : ℝ) * hi ^ 2 + (B : ℝ) * hi) ≤
              ((A : ℝ) * x ^ 2 + (B : ℝ) * x) * (hi - lo) := by linarith
          have hdiv := div_le_div_of_nonneg_right hlin_num h10_5.le
          linarith
        have hcomb : ((min (A * loZ * loZ + 1000 * B * loZ)
              (A * hiZ * hiZ + 1000 * B * hiZ) : ℤ) : ℝ) / (2 * 10 ^ 11) * (hi - lo) ≤
            (((A : ℝ) * x ^ 2 + (B : ℝ) * x) / (2 * 10 ^ 5)) * (hi - lo) := by
          have hl1 := mul_le_mul_of_nonneg_left hmin1 hx2
          have hl2 := mul_le_mul_of_nonneg_left hmin2 hx1
          set mVal : ℝ := ((min (A * loZ * loZ + 1000 * B * loZ)
            (A * hiZ * hiZ + 1000 * B * hiZ) : ℤ) : ℝ) / (2 * 10 ^ 11)
          have hsum : mVal * (hi - lo) = (hi - x) * mVal + (x - lo) * mVal := by ring
          linarith
        exact le_of_mul_le_mul_right hcomb (sub_pos.mpr hlt)
    · have hApos : 0 < A := by omega
      have hAR : (0 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hApos.le
      simp only [hApos, true_and, not_and, not_le] at hcond
      by_cases hleft : -1000 * B < 2 * A * loZ
      · have hslope : 0 < 2 * (A : ℝ) * lo + (B : ℝ) := by
          have : -1000 * (B : ℝ) < 2 * (A : ℝ) * (loZ : ℝ) := by exact_mod_cast hleft
          dsimp [lo]; linarith
        have hinc : (A : ℝ) * lo ^ 2 + (B : ℝ) * lo ≤ (A : ℝ) * x ^ 2 + (B : ℝ) * x := by
          have hd : ((A : ℝ) * x ^ 2 + (B : ℝ) * x) - ((A : ℝ) * lo ^ 2 + (B : ℝ) * lo) =
              (x - lo) * ((A : ℝ) * (x - lo) + (2 * (A : ℝ) * lo + (B : ℝ))) := by ring
          have hx0 : 0 ≤ x - lo := by dsimp [lo]; linarith
          have hfac : 0 ≤ (A : ℝ) * (x - lo) + (2 * (A : ℝ) * lo + (B : ℝ)) := by nlinarith
          have hmul : 0 ≤ (x - lo) * ((A : ℝ) * (x - lo) + (2 * (A : ℝ) * lo + (B : ℝ))) :=
            mul_nonneg hx0 hfac
          linarith
        exact hmin1.trans (div_le_div_of_nonneg_right hinc h10_5.le)
      · have hright := hcond (by omega)
        have hslope : 2 * (A : ℝ) * hi + (B : ℝ) < 0 := by
          have : 2 * (A : ℝ) * (hiZ : ℝ) < -1000 * (B : ℝ) := by exact_mod_cast hright
          dsimp [hi]; linarith
        have hdec : (A : ℝ) * hi ^ 2 + (B : ℝ) * hi ≤ (A : ℝ) * x ^ 2 + (B : ℝ) * x := by
          have hd : ((A : ℝ) * x ^ 2 + (B : ℝ) * x) - ((A : ℝ) * hi ^ 2 + (B : ℝ) * hi) =
              (hi - x) * ((A : ℝ) * (hi - x) - (2 * (A : ℝ) * hi + (B : ℝ))) := by ring
          have hx0 : 0 ≤ hi - x := by dsimp [hi]; linarith
          have hfac : 0 ≤ (A : ℝ) * (hi - x) - (2 * (A : ℝ) * hi + (B : ℝ)) := by nlinarith
          have hmul : 0 ≤ (hi - x) * ((A : ℝ) * (hi - x) - (2 * (A : ℝ) * hi + (B : ℝ))) :=
            mul_nonneg hx0 hfac
          linarith
        exact hmin2.trans (div_le_div_of_nonneg_right hdec h10_5.le)

/-! ### Section 4 even-overlap lower bound `3 / 8 ≤ ‖M‖_∞` -/

private noncomputable def sec4RealModesAux (m : ℕ) : List ℤ → List (ℕ × ℝ × ℝ)
  | [] => []
  | c :: cs => (m, -((c : ℝ) / 10 ^ 5), 0) :: sec4RealModesAux (m + 1) cs

private lemma sec4RealModesAux_enclosed (m : ℕ) (cs : List ℤ) :
    List.Forall₂ TrigModeEnclosed (sec4RealModesAux m cs) (sec4ModesAux m cs) := by
  induction cs generalizing m with
  | nil => simp [sec4RealModesAux]
  | cons c cs ih =>
    have hhead : TrigModeEnclosed (m, -((c : ℝ) / 10 ^ 5), 0)
        (m, -(c * 100), -(c * 100), 0, 0) := by
      refine (trigModeEnclosed_iff _ _).mpr ⟨rfl, ?_, ?_, by norm_num, by norm_num⟩ <;>
        · push_cast; norm_num; ring_nf; exact le_rfl
    exact List.Forall₂.cons hhead (ih (m + 1))

private lemma integral_zero_two_of_even_cont {g : ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ x, g (-x) = g x) :
    ∫ x in (0 : ℝ)..2, g x = (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, g x := by
  have hneg : ∫ x in (-2 : ℝ)..0, g x = ∫ x in (0 : ℝ)..2, g x := by
    simpa [heven] using (intervalIntegral.integral_comp_neg g (a := 0) (b := 2)).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-2) 0) (hg.intervalIntegrable (μ := volume) 0 2)
  linarith

private lemma continuous_sec4RealModesAux (m : ℕ) (cs : List ℤ) :
    Continuous fun x ↦ ((sec4RealModesAux m cs).map fun r ↦
      r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x) +
        r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x)).sum := by
  induction cs generalizing m with
  | nil => simp only [sec4RealModesAux, List.map_nil, List.sum_nil]; exact continuous_const
  | cons _ _ ih =>
    simp only [sec4RealModesAux, List.map_cons, List.sum_cons]
    exact Continuous.add (by fun_prop) (ih (m + 1))

private lemma integral_zero_two_sec4Modes_ge_zero {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (heven : ∀ x, overlapFunction f (-x) = overlapFunction f x) (m : ℕ) (hm : 1 ≤ m)
    (cs : List ℤ) (hcs : ∀ c ∈ cs, 0 ≤ c) :
    0 ≤ ∫ x in (0 : ℝ)..2, ((sec4RealModesAux m cs).map fun r ↦
        r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x) +
          r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x)).sum * overlapFunction f x := by
  have hM := continuous_overlapFunction hf
  induction cs generalizing m with
  | nil => simp [sec4RealModesAux]
  | cons c cs ih =>
    have hc0 : 0 ≤ c := hcs c (by simp)
    have hcs' : ∀ c' ∈ cs, 0 ≤ c' := fun c' hc' ↦ hcs c' (by simp [hc'])
    have hcR : 0 ≤ (c : ℝ) / 10 ^ 5 := by positivity [show (0 : ℝ) ≤ (c : ℝ) by exact_mod_cast hc0]
    simp only [sec4RealModesAux, List.map_cons, List.sum_cons, zero_mul, add_zero, add_mul]
    have ht1 : IntervalIntegrable (fun x ↦ (-((c : ℝ) / 10 ^ 5) *
        Real.cos ((m : ℝ) * Real.pi * x)) * overlapFunction f x) volume 0 2 :=
      (((continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).mul hM)).intervalIntegrable 0 2
    have ht2 : IntervalIntegrable (fun x ↦ ((sec4RealModesAux (m + 1) cs).map fun r ↦
        r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x) +
          r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x)).sum * overlapFunction f x) volume 0 2 :=
      ((continuous_sec4RealModesAux (m + 1) cs).mul hM).intervalIntegrable 0 2
    rw [intervalIntegral.integral_add ht1 ht2]
    have hneg_cos : ∫ x in (-2 : ℝ)..2, Real.cos ((m : ℝ) * Real.pi * x) * overlapFunction f x ≤
        0 := by
      simpa [mul_comm Real.pi (m : ℝ)] using integral_cos_pi_mul_overlapFunction_nonpos hf hm
    have hev_prod : ∫ x in (0 : ℝ)..2, Real.cos ((m : ℝ) * Real.pi * x) * overlapFunction f x =
        (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2,
          Real.cos ((m : ℝ) * Real.pi * x) * overlapFunction f x :=
      integral_zero_two_of_even_cont
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hM)
        (fun x ↦ by rw [mul_neg, Real.cos_neg, heven x])
    have hfirst : 0 ≤ ∫ x in (0 : ℝ)..2,
        (-((c : ℝ) / 10 ^ 5) * Real.cos ((m : ℝ) * Real.pi * x)) * overlapFunction f x := by
      rw [show (fun x ↦ (-((c : ℝ) / 10 ^ 5) * Real.cos ((m : ℝ) * Real.pi * x)) *
            overlapFunction f x) =
          fun x ↦ -((c : ℝ) / 10 ^ 5) * (Real.cos ((m : ℝ) * Real.pi * x) *
            overlapFunction f x) by ext x; ring,
        intervalIntegral.integral_const_mul, hev_prod]
      nlinarith
    exact add_nonneg hfirst (ih (m + 1) (by omega) hcs')

/-- Section 4 even-overlap lower bound (`minimum_overlap_7.tex:379`): for every admissible density
`f` whose overlap function `overlapFunction f` is even, `(3 / 8 : ℝ) ≤ overlapSupNorm f`. -/
theorem three_eighths_le_overlapSupNorm_of_even {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (heven : ∀ x, overlapFunction f (-x) = overlapFunction f x) :
    (3 / 8 : ℝ) ≤ overlapSupNorm f := by
  have hval := sec4EvenCert_valid
  rw [Sec4EvenCert.isValid_def] at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hval
  rcases hval with ⟨⟨⟨_, hmod⟩, hcs_nn⟩, hineq⟩
  set cert := sec4EvenCert
  let lam0 : ℝ := (cert.lam0Z : ℝ) / 10 ^ 5
  let lam2Y : ℝ := (cert.lam2YZ : ℝ) / 10 ^ 5
  let lam2 : ℝ := 4 * lam2Y
  let modes := sec4RealModesAux 1 cert.cs
  let P : ℝ → ℝ := fun x ↦ trigPolyEval lam0 0 lam2Y modes (2 * x)
  have hMcont := continuous_overlapFunction hf
  have hPcont : Continuous P := by
    simp only [P, trigPolyEval_apply]
    refine Continuous.add (by fun_prop) ?_
    have hcm : ∀ (m : ℕ) (cs : List ℤ), Continuous fun x ↦ ((sec4RealModesAux m cs).map fun r ↦
        r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * (2 * x) / 2) +
          r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * (2 * x) / 2)).sum := by
      intro m cs; induction cs generalizing m with
      | nil => simp only [sec4RealModesAux, List.map_nil, List.sum_nil]; exact continuous_const
      | cons _ _ ih =>
        simp only [sec4RealModesAux, List.map_cons, List.sum_cons]
        exact .add (by fun_prop) (ih (m + 1))
    exact hcm 1 cert.cs
  have hM02 : ∫ x in (0 : ℝ)..2, overlapFunction f x = 1 / 2 := by
    rw [integral_zero_two_of_even_cont hMcont heven, integral_overlapFunction_eq_one hf]; norm_num
  have hMx2 : ∫ x in (0 : ℝ)..2, x ^ 2 * overlapFunction f x = 1 / 3 := by
    rw [integral_zero_two_of_even_cont (g := fun x : ℝ ↦ x ^ 2 * overlapFunction f x)
        (by fun_prop) (fun x ↦ by rw [neg_sq, heven x]),
      integral_sq_mul_overlapFunction hf, meanOverlap_eq_zero_of_even heven]
    norm_num
  have hlow_int : lam0 / 2 + lam2 / 3 ≤ ∫ x in (0 : ℝ)..2, P x * overlapFunction f x := by
    have hPeval (x : ℝ) : P x * overlapFunction f x =
        lam0 * overlapFunction f x + lam2 * (x ^ 2 * overlapFunction f x) +
          ((modes.map fun r ↦ r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x) +
            r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x)).sum * overlapFunction f x) := by
      dsimp [P, lam2]; rw [trigPolyEval_apply]
      have harg : (modes.map fun r ↦ r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * (2 * x) / 2) +
          r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * (2 * x) / 2)).sum =
          (modes.map fun r ↦ r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x) +
            r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x)).sum := by
        congr 1; refine List.map_congr_left fun r _ ↦ ?_
        rw [show (r.1 : ℝ) * Real.pi * (2 * x) / 2 = (r.1 : ℝ) * Real.pi * x by ring]
      rw [harg]; ring
    have hi1 : IntervalIntegrable (fun x ↦ lam0 * overlapFunction f x) volume 0 2 :=
      (continuous_const.mul hMcont).intervalIntegrable 0 2
    have hi2 : IntervalIntegrable (fun x ↦ lam2 * (x ^ 2 * overlapFunction f x)) volume 0 2 :=
      (continuous_const.mul ((continuous_pow 2).mul hMcont)).intervalIntegrable 0 2
    have hi3 : IntervalIntegrable (fun x ↦ (modes.map fun r ↦
        r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x) +
          r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x)).sum * overlapFunction f x) volume 0 2 :=
      ((continuous_sec4RealModesAux 1 cert.cs).mul hMcont).intervalIntegrable 0 2
    rw [intervalIntegral.integral_congr fun x _ ↦ hPeval x,
      intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hM02, hMx2]
    have hcs_ge := integral_zero_two_sec4Modes_ge_zero hf heven 1 le_rfl cert.cs hcs_nn
    linarith
  have hup_int : ∫ x in (0 : ℝ)..2, P x * overlapFunction f x ≤
      overlapSupNorm f * ∫ x in (0 : ℝ)..2, max 0 (P x) := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2)
      ((hPcont.mul hMcont).intervalIntegrable (μ := volume) 0 2)
      (((continuous_const.max hPcont).const_mul (overlapSupNorm f)).intervalIntegrable
        (μ := volume) 0 2)
      fun x hx ↦ by
        have hM_nn := overlapFunction_nonneg hf x
        have hM_le := overlapFunction_le_overlapSupNorm hf ⟨by linarith [hx.1], hx.2⟩
        calc
          P x * overlapFunction f x ≤ max 0 (P x) * overlapFunction f x :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn
          _ ≤ max 0 (P x) * overlapSupNorm f :=
            mul_le_mul_of_nonneg_left hM_le (le_max_left _ _)
          _ = overlapSupNorm f * max 0 (P x) := mul_comm _ _
    rwa [intervalIntegral.integral_const_mul] at hmono
  have hcomp_eq : ∫ x in (0 : ℝ)..2, max 0 (P x) =
      (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..4, max 0 (trigPolyEval lam0 0 lam2Y modes y) := by
    have h2 := intervalIntegral.integral_comp_mul_left
      (fun y ↦ max 0 (trigPolyEval lam0 0 lam2Y modes y)) (a := (0 : ℝ)) (b := 2)
      (by norm_num : (2 : ℝ) ≠ 0)
    simp only [mul_zero, smul_eq_mul, show (2 : ℝ) * 2 = 4 by norm_num, one_div] at h2 ⊢
    exact h2
  have hgrid_ub : ∫ y in (0 : ℝ)..4, max 0 (trigPolyEval lam0 0 lam2Y modes y) ≤
      (secantPolyGridSumZ cert.dM 0 4 (2 ^ cert.dM) cert.lam0Z 0 cert.lam2YZ
        0 (512 / 2 ^ cert.dM) (sec4ModesAux 1 cert.cs) : ℝ) / 10 ^ 9 := by
    have hpow_pos : 0 < 2 ^ cert.dM := by positivity
    exact integral_max_zero_trigPoly_le (d := cert.dM) (x0N := 0) (dxN := 4) (dxD := 2 ^ cert.dM)
      (r0 := 0) (rStep := 512 / 2 ^ cert.dM) (by decide) hpow_pos (by norm_num)
      (by
        have : ((2 ^ cert.dM : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpow_pos.ne'
        push_cast; field_simp; ring)
      rfl (by simp) rfl ⟨0, by norm_num⟩
      (by
        have hstep : 4 * 128 = (2 ^ cert.dM) * (512 / 2 ^ cert.dM) := by
          have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod); omega
        have hcast :
            (4 : ℝ) * 128 = ((512 / 2 ^ cert.dM : ℕ) : ℝ) * ((2 ^ cert.dM : ℕ) : ℝ) := by
          exact_mod_cast hstep.trans (Nat.mul_comm _ _)
        rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hpow_pos.ne') (by norm_num)]
        exact hcast)
      (sec4RealModesAux_enclosed 1 cert.cs)
  have hnum : (3 / 8 : ℝ) * ((secantPolyGridSumZ cert.dM 0 4 (2 ^ cert.dM) cert.lam0Z 0 cert.lam2YZ
        0 (512 / 2 ^ cert.dM) (sec4ModesAux 1 cert.cs) : ℝ) / (2 * 10 ^ 9)) ≤
      lam0 / 2 + lam2 / 3 := by
    have hineqR : (9 : ℝ) * (secantPolyGridSumZ cert.dM 0 4 (2 ^ cert.dM) cert.lam0Z 0 cert.lam2YZ
        0 (512 / 2 ^ cert.dM) (sec4ModesAux 1 cert.cs) : ℝ) ≤
        (3 * (cert.lam0Z : ℝ) + 2 * (4 * (cert.lam2YZ : ℝ))) * 80000 := by
      exact_mod_cast hineq
    have hd : (lam0 / 2 + lam2 / 3 : ℝ) =
        (3 * (cert.lam0Z : ℝ) + 2 * (4 * (cert.lam2YZ : ℝ))) * 80000 / (48 * 10 ^ 9) := by
      dsimp [lam0, lam2, lam2Y]; ring
    rw [hd]
    calc
      (3 / 8 : ℝ) * (_ / (2 * 10 ^ 9)) = (9 * _) / (48 * 10 ^ 9) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hineqR (by positivity)
  have hP_int_le : ∫ x in (0 : ℝ)..2, P x * overlapFunction f x ≤
      overlapSupNorm f * ((secantPolyGridSumZ cert.dM 0 4 (2 ^ cert.dM) cert.lam0Z 0 cert.lam2YZ
        0 (512 / 2 ^ cert.dM) (sec4ModesAux 1 cert.cs) : ℝ) / (2 * 10 ^ 9)) := by
    refine hup_int.trans (mul_le_mul_of_nonneg_left ?_ (overlapSupNorm_nonneg hf))
    rw [hcomp_eq]
    exact (mul_le_mul_of_nonneg_left hgrid_ub (by norm_num)).trans_eq (by ring)
  set totY : ℝ := (secantPolyGridSumZ cert.dM 0 4 (2 ^ cert.dM) cert.lam0Z 0 cert.lam2YZ
    0 (512 / 2 ^ cert.dM) (sec4ModesAux 1 cert.cs) : ℝ)
  have hchain : (3 / 8 : ℝ) * (totY / (2 * 10 ^ 9)) ≤ overlapSupNorm f * (totY / (2 * 10 ^ 9)) :=
    hnum.trans (hlow_int.trans hP_int_le)
  have htotY_pos : 0 < totY := by
    have hlam0 : 0 < lam0 / 2 + lam2 / 3 := by
      have : lam0 / 2 + lam2 / 3 = 124638 / (2 * 10 ^ 5) + 4 * (-18608 : ℝ) / (3 * 10 ^ 5) := by
        dsimp [lam0, lam2, lam2Y, cert]; rw [sec4EvenCert_lam0Z, sec4EvenCert_lam2YZ]; norm_num
      linarith
    have hpos : 0 < ∫ x in (0 : ℝ)..2, max 0 (P x) := by
      by_contra! hnp
      have h0 : ∫ x in (0 : ℝ)..2, P x * overlapFunction f x ≤ 0 := by
        have hmu : overlapSupNorm f * ∫ x in (0 : ℝ)..2, max 0 (P x) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (overlapSupNorm_nonneg hf) hnp
        linarith
      linarith
    have hint_le : ∫ x in (0 : ℝ)..2, max 0 (P x) ≤ totY / (2 * 10 ^ 9) := by
      rw [hcomp_eq]; exact (mul_le_mul_of_nonneg_left hgrid_ub (by norm_num)).trans_eq (by ring)
    linarith
  exact le_of_mul_le_mul_right hchain (div_pos htotY_pos (by positivity))

/-! ### Continuous dual weak duality and box-certificate soundness -/

private noncomputable def dualPhiModesAux (m : ℕ) (muA2 : ℝ) : List ℤ → List ℤ → List (ℕ × ℝ × ℝ)
  | a :: as, b :: bs =>
      (m, -((a : ℝ) / 10 ^ 5 - if m = 2 then muA2 / 2 else 0), (b : ℝ) / 10 ^ 5) ::
        dualPhiModesAux (m + 1) muA2 as bs
  | _, _ => []

private noncomputable def dualPsiModesAux (m : ℕ) (etaP etaQ : ℝ) :
    List ℤ → List ℤ → List ℤ → List ℤ → List (ℕ × ℝ × ℝ)
  | a :: as, b :: bs, u :: us, v :: vs =>
      let S := 4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)
      let c1 := ((a : ℝ) / 10 ^ 5) * S - 4 * ((a : ℝ) / 10 ^ 5) * ((u : ℝ) / 10 ^ 5) +
        (if m = 2 then etaP else 0)
      let c2 := ((b : ℝ) / 10 ^ 5) * S - 4 * ((a : ℝ) / 10 ^ 5) * ((v : ℝ) / 10 ^ 5) +
        (if m = 2 then etaQ else 0)
      (m, c1, c2) :: dualPsiModesAux (m + 1) etaP etaQ as bs us vs
  | _, _, _, _ => []

private lemma dualPhiModesAux_enclosed (m : ℕ) (muA2Z : ℤ) (as bs : List ℤ) :
    List.Forall₂ TrigModeEnclosed (dualPhiModesAux m ((muA2Z : ℝ) / 10 ^ 5) as bs)
      (phiModesAux m muA2Z as bs) := by
  induction as generalizing m bs with
  | nil => cases bs <;> simp [dualPhiModesAux]
  | cons a as ih =>
    cases bs with
    | nil => simp [dualPhiModesAux]
    | cons b bs =>
      refine List.Forall₂.cons ((trigModeEnclosed_iff _ _).mpr ⟨rfl, ?_, ?_, ?_, ?_⟩)
        (ih (m + 1) bs)
      · split_ifs <;> · push_cast; ring_nf; exact le_rfl
      · split_ifs <;> · push_cast; ring_nf; exact le_rfl
      · push_cast; ring_nf; exact le_rfl
      · push_cast; ring_nf; exact le_rfl

private lemma int_ediv_mul_le_self (N : ℤ) :
    ((N / 100000 : ℤ) : ℝ) / 10 ^ 7 ≤ (N : ℝ) / 10 ^ 12 := by
  have hed := Int.mul_ediv_add_emod N 100000
  have hmod := Int.emod_nonneg N (by norm_num : (100000 : ℤ) ≠ 0)
  have hle : (100000 : ℤ) * (N / 100000) ≤ N := by linarith
  have hleR : 100000 * ((N / 100000 : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma self_le_ceilDivZ_mul (N : ℤ) :
    (N : ℝ) / 10 ^ 12 ≤ ((ceilDivZ N 100000 : ℤ) : ℝ) / 10 ^ 7 := by
  have hc := real_le_ceilDivZ_mul (a := N) (d := 100000) (by decide)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at hc; linarith

private lemma dualPsiModesAux_enclosed (m : ℕ) (hm : 1 ≤ m) (etaPZ etaQZ : ℤ)
    (as bs us vs : List ℤ) (ha : ∀ a ∈ as, 0 ≤ a) :
    List.Forall₂ TrigModeEnclosed
      (dualPsiModesAux m ((etaPZ : ℝ) / 10 ^ 5) ((etaQZ : ℝ) / 10 ^ 5) as bs us vs)
      (psiModesAux m etaPZ etaQZ as bs us vs) := by
  induction as generalizing m bs us vs with
  | nil => cases bs <;> simp [dualPsiModesAux]
  | cons a as ih =>
    cases bs with
    | nil => simp [dualPsiModesAux]
    | cons b bs =>
      cases us with
      | nil => simp [dualPsiModesAux]
      | cons u us =>
        cases vs with
        | nil => simp [dualPsiModesAux]
        | cons v vs =>
          have ha0 : 0 ≤ a := ha a (by simp)
          have ha0R : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
          obtain ⟨hSlo, hShi⟩ := sincCoeff_bounds hm
          let S := 4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)
          have haS_lo : ((a * sincCoeffLoZ m : ℤ) : ℝ) / 10 ^ 12 ≤ ((a : ℝ) / 10 ^ 5) * S := by
            have := mul_le_mul_of_nonneg_left hSlo
              (div_nonneg ha0R (by positivity : (0 : ℝ) ≤ 10 ^ 5))
            refine le_trans ?_ this
            push_cast; ring_nf; exact le_rfl
          have haS_hi : ((a : ℝ) / 10 ^ 5) * S ≤ ((a * sincCoeffHiZ m : ℤ) : ℝ) / 10 ^ 12 := by
            have := mul_le_mul_of_nonneg_left hShi
              (div_nonneg ha0R (by positivity : (0 : ℝ) ≤ 10 ^ 5))
            refine this.trans ?_
            push_cast; ring_nf; exact le_rfl
          have hbS_lo : ((if 0 ≤ b then b * sincCoeffLoZ m
                else b * sincCoeffHiZ m : ℤ) : ℝ) / 10 ^ 12 ≤ ((b : ℝ) / 10 ^ 5) * S := by
            split_ifs with hb0
            · have hbR : (0 : ℝ) ≤ (b : ℝ) / 10 ^ 5 :=
                div_nonneg (by exact_mod_cast hb0) (by positivity)
              exact (le_of_eq (by push_cast; ring)).trans (mul_le_mul_of_nonneg_left hSlo hbR)
            · have hbR : (b : ℝ) / 10 ^ 5 ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (by omega)) (by positivity)
              exact (le_of_eq (by push_cast; ring)).trans (mul_le_mul_of_nonpos_left hShi hbR)
          have hbS_hi : ((b : ℝ) / 10 ^ 5) * S ≤ ((if 0 ≤ b then b * sincCoeffHiZ m
                else b * sincCoeffLoZ m : ℤ) : ℝ) / 10 ^ 12 := by
            split_ifs with hb0
            · have hbR : (0 : ℝ) ≤ (b : ℝ) / 10 ^ 5 :=
                div_nonneg (by exact_mod_cast hb0) (by positivity)
              exact (mul_le_mul_of_nonneg_left hShi hbR).trans_eq (by push_cast; ring)
            · have hbR : (b : ℝ) / 10 ^ 5 ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (by omega)) (by positivity)
              exact (mul_le_mul_of_nonpos_left hSlo hbR).trans_eq (by push_cast; ring)
          have hu_eq : 4 * ((a : ℝ) / 10 ^ 5) * ((u : ℝ) / 10 ^ 5) =
              ((400 * a * u : ℤ) : ℝ) / 10 ^ 12 := by push_cast; ring
          have hv_eq : 4 * ((a : ℝ) / 10 ^ 5) * ((v : ℝ) / 10 ^ 5) =
              ((400 * a * v : ℤ) : ℝ) / 10 ^ 12 := by push_cast; ring
          have hep_eq : (if m = 2 then (etaPZ : ℝ) / 10 ^ 5 else 0) =
              ((if m = 2 then etaPZ * 100 else 0 : ℤ) : ℝ) / 10 ^ 7 := by
            split_ifs
            · push_cast; ring
            · simp
          have heq_eq : (if m = 2 then (etaQZ : ℝ) / 10 ^ 5 else 0) =
              ((if m = 2 then etaQZ * 100 else 0 : ℤ) : ℝ) / 10 ^ 7 := by
            split_ifs
            · push_cast; ring
            · simp
          refine List.Forall₂.cons ((trigModeEnclosed_iff _ _).mpr ⟨rfl, ?_, ?_, ?_, ?_⟩)
            (ih (m + 1) (by omega) bs us vs fun x hx ↦ ha x (by simp [hx]))
          · simp only [Int.cast_add, add_div]
            rw [← hep_eq]
            have h1 := int_ediv_mul_le_self (a * sincCoeffLoZ m - 400 * a * u)
            have h2 : ((a * sincCoeffLoZ m - 400 * a * u : ℤ) : ℝ) / 10 ^ 12 ≤
                ((a : ℝ) / 10 ^ 5) * S - 4 * ((a : ℝ) / 10 ^ 5) * ((u : ℝ) / 10 ^ 5) := by
              rw [Int.cast_sub, sub_div, hu_eq]; exact sub_le_sub_right haS_lo _
            dsimp [S] at h2 ⊢; linarith
          · simp only [Int.cast_add, add_div]
            rw [← hep_eq]
            have h1 := self_le_ceilDivZ_mul (a * sincCoeffHiZ m - 400 * a * u)
            have h2 : ((a : ℝ) / 10 ^ 5) * S - 4 * ((a : ℝ) / 10 ^ 5) * ((u : ℝ) / 10 ^ 5) ≤
                ((a * sincCoeffHiZ m - 400 * a * u : ℤ) : ℝ) / 10 ^ 12 := by
              rw [Int.cast_sub, sub_div, hu_eq]; exact sub_le_sub_right haS_hi _
            dsimp [S] at h2 ⊢; linarith
          · simp only [Int.cast_add, add_div]
            rw [← heq_eq]
            have h1 := int_ediv_mul_le_self
              ((if 0 ≤ b then b * sincCoeffLoZ m else b * sincCoeffHiZ m) - 400 * a * v)
            have h2 : (((if 0 ≤ b then b * sincCoeffLoZ m else b * sincCoeffHiZ m) -
                  400 * a * v : ℤ) : ℝ) / 10 ^ 12 ≤
                ((b : ℝ) / 10 ^ 5) * S - 4 * ((a : ℝ) / 10 ^ 5) * ((v : ℝ) / 10 ^ 5) := by
              rw [Int.cast_sub, sub_div, hv_eq]; exact sub_le_sub_right hbS_lo _
            dsimp [S] at h2 ⊢; linarith
          · simp only [Int.cast_add, add_div]
            rw [← heq_eq]
            have h1 := self_le_ceilDivZ_mul
              ((if 0 ≤ b then b * sincCoeffHiZ m else b * sincCoeffLoZ m) - 400 * a * v)
            have h2 : ((b : ℝ) / 10 ^ 5) * S - 4 * ((a : ℝ) / 10 ^ 5) * ((v : ℝ) / 10 ^ 5) ≤
                (((if 0 ≤ b then b * sincCoeffHiZ m else b * sincCoeffLoZ m) -
                  400 * a * v : ℤ) : ℝ) / 10 ^ 12 := by
              rw [Int.cast_sub, sub_div, hv_eq]; exact sub_le_sub_right hbS_hi _
            dsimp [S] at h2 ⊢; linarith

private lemma intervalIntegrable_f_mul_trig {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (m : ℕ) (c s : ℝ) :
    IntervalIntegrable (fun t ↦ (c * Real.cos ((m : ℝ) * Real.pi * t / 2) +
        s * Real.sin ((m : ℝ) * Real.pi * t / 2)) * f t) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  have hf1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hf.intervalIntegrable
  have hcont : Continuous fun t : ℝ ↦ c * Real.cos ((m : ℝ) * Real.pi * t / 2) +
      s * Real.sin ((m : ℝ) * Real.pi * t / 2) := by fun_prop
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  exact hf1.bdd_mul hcont.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hC t (Set.Ioc_subset_Icc_self ht))

private lemma continuous_trigListSum (ls : List (ℕ × ℝ × ℝ)) :
    Continuous fun x ↦ (ls.map fun r ↦ r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x / 2) +
      r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x / 2)).sum := by
  induction ls with
  | nil => simp only [List.map_nil, List.sum_nil]; exact continuous_const
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; exact .add (by fun_prop) ih

private lemma intervalIntegrable_f_mul_trigList {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (ls : List (ℕ × ℝ × ℝ)) :
    IntervalIntegrable (fun t ↦ (ls.map fun r ↦
        r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * t / 2) +
          r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * t / 2)).sum * f t) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  have hf1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hf.intervalIntegrable
  have hcont := continuous_trigListSum ls
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  exact hf1.bdd_mul hcont.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hC t (Set.Ioc_subset_Icc_self ht))

private lemma dual_mode_sum_identity {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (m : ℕ) (hm : 1 ≤ m) (muA2 etaP etaQ : ℝ) (as bs us vs : List ℤ)
    (ha : ∀ a ∈ as, 0 ≤ a) (hb : bs.length = as.length) (hu : us.length = as.length)
    (hv : vs.length = as.length) :
    -4 * ((sumQuadZ as us vs : ℝ) / 10 ^ 15) +
        (if m ≤ 2 ∧ 2 < m + as.length then
          -(muA2 / 2) * ((cosCoeff1 f 1) ^ 2 + (sinCoeff1 f 1) ^ 2) +
            etaP * cosCoeff1 f 1 + etaQ * sinCoeff1 f 1
        else 0) ≤
      (∫ x in (-2 : ℝ)..2, ((dualPhiModesAux m muA2 as bs).map fun r ↦
          r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x / 2) +
            r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x / 2)).sum * overlapFunction f x) +
      (∫ t in (-1 : ℝ)..1, ((dualPsiModesAux m etaP etaQ as bs us vs).map fun r ↦
          r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * t / 2) +
            r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * t / 2)).sum * f t) := by
  have hMcont := continuous_overlapFunction hf
  induction as generalizing m bs us vs with
  | nil =>
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hb)
    have hus : us = [] := List.eq_nil_of_length_eq_zero (by simpa using hu)
    have hvs : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hv)
    subst hbs hus hvs
    simp [dualPhiModesAux, dualPsiModesAux, sumQuadZ, show ¬ (m ≤ 2 ∧ 2 < m) by omega]
  | cons a as ih =>
    cases bs with
    | nil => simp at hb
    | cons b bs =>
      cases us with
      | nil => simp at hu
      | cons u us =>
        cases vs with
        | nil => simp at hv
        | cons v vs =>
          simp only [List.length_cons] at hb hu hv
          have ha0 : 0 ≤ a := ha a (by simp)
          have ha0R : 0 ≤ (a : ℝ) / 10 ^ 5 :=
            div_nonneg (by exact_mod_cast ha0) (by positivity)
          have ih' := ih (m + 1) (by omega) bs us vs (fun x hx ↦ ha x (by simp [hx]))
            (by omega) (by omega) (by omega)
          simp only [dualPhiModesAux, dualPsiModesAux, sumQuadZ, List.map_cons, List.sum_cons]
          have hM1 : IntervalIntegrable (fun x ↦
              (-((a : ℝ) / 10 ^ 5 - if m = 2 then muA2 / 2 else 0) *
                Real.cos ((m : ℝ) * Real.pi * x / 2) +
              ((b : ℝ) / 10 ^ 5) * Real.sin ((m : ℝ) * Real.pi * x / 2)) *
                overlapFunction f x) volume (-2) 2 :=
            ((by fun_prop : Continuous fun x ↦ _).mul hMcont).intervalIntegrable (-2) 2
          have hM2 : IntervalIntegrable (fun x ↦
              ((dualPhiModesAux (m + 1) muA2 as bs).map fun r ↦
                r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x / 2) +
                  r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x / 2)).sum *
                overlapFunction f x) volume (-2) 2 :=
            ((continuous_trigListSum _).mul hMcont).intervalIntegrable (-2) 2
          rw [intervalIntegral.integral_congr (a := -2) (b := 2) (fun _ _ ↦ add_mul _ _ _),
            intervalIntegral.integral_add hM1 hM2,
            intervalIntegral.integral_congr (a := -1) (b := 1) (fun _ _ ↦ add_mul _ _ _),
            intervalIntegral.integral_add (intervalIntegrable_f_mul_trig hf m _ _)
              (intervalIntegrable_f_mul_trigList hf _)]
          let α : ℝ := (a : ℝ) / 10 ^ 5
          let β : ℝ := (b : ℝ) / 10 ^ 5
          let uR : ℝ := (u : ℝ) / 10 ^ 5
          let vR : ℝ := (v : ℝ) / 10 ^ 5
          let S : ℝ := 4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)
          let am : ℝ := cosCoeff2 (zeroExtendIcc f) m
          let bm : ℝ := sinCoeff2 (zeroExtendIcc f) m
          have hcM : ∫ x in (-2 : ℝ)..2,
              Real.cos ((m : ℝ) * Real.pi * x / 2) * overlapFunction f x =
              2 * cosCoeff2 (overlapFunction f) m := by rw [cosCoeff2_apply]; ring
          have hsM : ∫ x in (-2 : ℝ)..2,
              Real.sin ((m : ℝ) * Real.pi * x / 2) * overlapFunction f x =
              2 * sinCoeff2 (overlapFunction f) m := by rw [sinCoeff2_apply]; ring
          have hcf : ∫ t in (-1 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t / 2) * f t = 2 * am := by
            dsimp [am]; rw [cosCoeff2_zeroExtendIcc]; ring
          have hsf : ∫ t in (-1 : ℝ)..1, Real.sin ((m : ℝ) * Real.pi * t / 2) * f t = 2 * bm := by
            dsimp [bm]; rw [sinCoeff2_zeroExtendIcc]; ring
          have hAm := cosCoeff2_overlapFunction hf hm
          have hBm := sinCoeff2_overlapFunction hf hm
          have hev_M : ∫ x in (-2 : ℝ)..2, ((-(α - if m = 2 then muA2 / 2 else 0) *
                Real.cos ((m : ℝ) * Real.pi * x / 2) +
              β * Real.sin ((m : ℝ) * Real.pi * x / 2)) * overlapFunction f x) =
              -(α - if m = 2 then muA2 / 2 else 0) * (2 * cosCoeff2 (overlapFunction f) m) +
                β * (2 * sinCoeff2 (overlapFunction f) m) := by
            have hcc : IntervalIntegrable
                (fun x ↦ Real.cos ((m : ℝ) * Real.pi * x / 2) * overlapFunction f x)
                volume (-2) 2 :=
              ((by fun_prop : Continuous fun x : ℝ ↦
                  Real.cos ((m : ℝ) * Real.pi * x / 2)).mul hMcont).intervalIntegrable (-2) 2
            have hss : IntervalIntegrable
                (fun x ↦ Real.sin ((m : ℝ) * Real.pi * x / 2) * overlapFunction f x)
                volume (-2) 2 :=
              ((by fun_prop : Continuous fun x : ℝ ↦
                  Real.sin ((m : ℝ) * Real.pi * x / 2)).mul hMcont).intervalIntegrable (-2) 2
            rw [intervalIntegral.integral_congr (g := fun x ↦
                -(α - if m = 2 then muA2 / 2 else 0) *
                  (Real.cos ((m : ℝ) * Real.pi * x / 2) * overlapFunction f x) +
                β * (Real.sin ((m : ℝ) * Real.pi * x / 2) * overlapFunction f x))
                  (fun x _ ↦ by ring),
              intervalIntegral.integral_add (hcc.const_mul _) (hss.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcM, hsM]
          have hev_f : ∫ t in (-1 : ℝ)..1,
              ((α * S - 4 * α * uR + (if m = 2 then etaP else 0)) *
                Real.cos ((m : ℝ) * Real.pi * t / 2) +
              (β * S - 4 * α * vR + (if m = 2 then etaQ else 0)) *
                Real.sin ((m : ℝ) * Real.pi * t / 2)) * f t =
              (α * S - 4 * α * uR + (if m = 2 then etaP else 0)) * (2 * am) +
                (β * S - 4 * α * vR + (if m = 2 then etaQ else 0)) * (2 * bm) := by
            have hcc : IntervalIntegrable (fun t ↦
                Real.cos ((m : ℝ) * Real.pi * t / 2) * f t) volume (-1) 1 := by
              simpa using intervalIntegrable_f_mul_trig hf m 1 0
            have hss : IntervalIntegrable (fun t ↦
                Real.sin ((m : ℝ) * Real.pi * t / 2) * f t) volume (-1) 1 := by
              simpa using intervalIntegrable_f_mul_trig hf m 0 1
            rw [intervalIntegral.integral_congr (g := fun t ↦
                (α * S - 4 * α * uR + (if m = 2 then etaP else 0)) *
                  (Real.cos ((m : ℝ) * Real.pi * t / 2) * f t) +
                (β * S - 4 * α * vR + (if m = 2 then etaQ else 0)) *
                  (Real.sin ((m : ℝ) * Real.pi * t / 2) * f t)) (fun t _ ↦ by ring),
              intervalIntegral.integral_add (hcc.const_mul _) (hss.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcf, hsf]
          change _ ≤ _ + _ + (_ + _)
          have hcore : -4 * (α * (uR ^ 2 + vR ^ 2)) ≤
              (-α * (2 * cosCoeff2 (overlapFunction f) m) +
                β * (2 * sinCoeff2 (overlapFunction f) m)) +
              ((α * S - 4 * α * uR) * (2 * am) + (β * S - 4 * α * vR) * (2 * bm)) := by
            have hBm' : sinCoeff2 (overlapFunction f) m = -S * bm := by
              dsimp [S, bm]; rw [hBm]; ring
            have hAm' : cosCoeff2 (overlapFunction f) m = S * am - 2 * (am ^ 2 + bm ^ 2) := by
              dsimp [S, am]; rw [hAm]
            rw [hAm', hBm']
            have hsq : 0 ≤ 4 * α * ((am - uR) ^ 2 + (bm - vR) ^ 2) := by positivity
            linarith
          have hm2 : (if m = 2 then muA2 / 2 else 0) * (2 * cosCoeff2 (overlapFunction f) m) +
              (if m = 2 then etaP else 0) * (2 * am) + (if m = 2 then etaQ else 0) * (2 * bm) =
              if m = 2 then -(muA2 / 2) * ((cosCoeff1 f 1) ^ 2 + (sinCoeff1 f 1) ^ 2) +
                etaP * cosCoeff1 f 1 + etaQ * sinCoeff1 f 1 else 0 := by
            split_ifs with hm_eq
            · subst hm_eq
              have hA2 := cosCoeff2_overlapFunction_two_mul hf (m := 1) le_rfl
              have ha2 : 2 * am = cosCoeff1 f 1 := by
                dsimp [am]; rw [cosCoeff2_zeroExtendIcc_two_mul f le_rfl]; ring
              have hb2 : 2 * bm = sinCoeff1 f 1 := by
                dsimp [bm]; rw [sinCoeff2_zeroExtendIcc_two_mul f 1]; ring
              rw [show (2 : ℕ) = 2 * 1 by rfl, hA2, ha2, hb2]; ring
            · ring
          have hq : -4 * ((a * (u * u + v * v) + sumQuadZ as us vs : ℤ) : ℝ) / 10 ^ 15 =
              -4 * (α * (uR ^ 2 + vR ^ 2)) + -4 * ((sumQuadZ as us vs : ℝ) / 10 ^ 15) := by
            dsimp [α, uR, vR]; push_cast; ring
          have hflag :
              (if m ≤ 2 ∧ 2 < m + (as.length + 1) then
                -(muA2 / 2) * ((cosCoeff1 f 1) ^ 2 + (sinCoeff1 f 1) ^ 2) +
                  etaP * cosCoeff1 f 1 + etaQ * sinCoeff1 f 1
              else 0) =
              (if m = 2 then -(muA2 / 2) * ((cosCoeff1 f 1) ^ 2 + (sinCoeff1 f 1) ^ 2) +
                etaP * cosCoeff1 f 1 + etaQ * sinCoeff1 f 1 else 0) +
              (if m + 1 ≤ 2 ∧ 2 < m + 1 + as.length then
                -(muA2 / 2) * ((cosCoeff1 f 1) ^ 2 + (sinCoeff1 f 1) ^ 2) +
                  etaP * cosCoeff1 f 1 + etaQ * sinCoeff1 f 1
              else 0) := by
            by_cases hm2' : m = 2
            · subst hm2'
              have h1 : 2 ≤ 2 ∧ 2 < 2 + (as.length + 1) := by omega
              have h2 : ¬(2 + 1 ≤ 2 ∧ 2 < 2 + 1 + as.length) := by omega
              rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_right h2, add_zero]
            · by_cases hm1' : m = 1
              · subst hm1'
                by_cases hlen : 0 < as.length
                · have h1 : 1 ≤ 2 ∧ 2 < 1 + (as.length + 1) := by omega
                  have h2 : 1 + 1 ≤ 2 ∧ 2 < 1 + 1 + as.length := by omega
                  rw [ite_eq_left h1, ite_eq_right hm2', ite_eq_left h2, zero_add]
                · have h1 : ¬(1 ≤ 2 ∧ 2 < 1 + (as.length + 1)) := by omega
                  have h2 : ¬(1 + 1 ≤ 2 ∧ 2 < 1 + 1 + as.length) := by omega
                  rw [ite_eq_right h1, ite_eq_right hm2', ite_eq_right h2, add_zero]
              · have h1 : ¬(m ≤ 2 ∧ 2 < m + (as.length + 1)) := by omega
                have h2 : ¬(m + 1 ≤ 2 ∧ 2 < m + 1 + as.length) := by omega
                rw [ite_eq_right h1, ite_eq_right hm2', ite_eq_right h2, add_zero]
          dsimp [α, β, uR, vR, S, am, bm] at hev_M hev_f hcore hm2 hq
          have hcomb : -4 * (α * (uR ^ 2 + vR ^ 2)) +
              (if m = 2 then -(muA2 / 2) * ((cosCoeff1 f 1) ^ 2 + (sinCoeff1 f 1) ^ 2) +
                etaP * cosCoeff1 f 1 + etaQ * sinCoeff1 f 1 else 0) ≤
              (∫ x in (-2 : ℝ)..2, ((-(α - if m = 2 then muA2 / 2 else 0) *
                Real.cos ((m : ℝ) * Real.pi * x / 2) +
                  β * Real.sin ((m : ℝ) * Real.pi * x / 2)) * overlapFunction f x)) +
              (∫ t in (-1 : ℝ)..1, ((α * S - 4 * α * uR + (if m = 2 then etaP else 0)) *
                  Real.cos ((m : ℝ) * Real.pi * t / 2) +
                (β * S - 4 * α * vR + (if m = 2 then etaQ else 0)) *
                  Real.sin ((m : ℝ) * Real.pi * t / 2)) * f t) := by
            dsimp only [α, β, uR, vR, S]
            rw [hev_M, hev_f]; linarith [hcore, hm2]
          dsimp only [α, β, uR, vR, S] at hcomb
          have hLHS_eq : -4 * (((a * (u * u + v * v) + sumQuadZ as us vs : ℤ) : ℝ) / 10 ^ 15) =
              -4 * ((a * (u * u + v * v) + sumQuadZ as us vs : ℤ) : ℝ) / 10 ^ 15 := by ring
          rw [show (a :: as).length = as.length + 1 from rfl, hLHS_eq, hq, hflag]
          linarith [ih', hcomb]

/-- Soundness of `DualCert`: whenever `c.isValid = true`, every admissible density `f` whose
parameters `(E(M), c_1, d_1)` lie in `c`'s box satisfies `0.379005 ≤ overlapSupNorm f`. -/
theorem overlapSupNorm_ge_of_dualCert (c : DualCert) (hc : c.isValid = true)
    {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (hh1 : (c.h1Z : ℝ) / 1000 ≤ meanOverlap (overlapFunction f))
    (hh2 : meanOverlap (overlapFunction f) ≤ (c.h2Z : ℝ) / 1000)
    (hp1 : (c.p1Z : ℝ) / 1000 ≤ cosCoeff1 f 1) (hp2 : cosCoeff1 f 1 ≤ (c.p2Z : ℝ) / 1000)
    (hq1 : (c.q1Z : ℝ) / 1000 ≤ sinCoeff1 f 1) (hq2 : sinCoeff1 f 1 ≤ (c.q2Z : ℝ) / 1000) :
    (0.379005 : ℝ) ≤ overlapSupNorm f := by
  rw [DualCert.isValid_def] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨_, _, _⟩, _, hmodM, _, hmodf⟩, hlen2, hlenb, hlenu, hlenv⟩, halpha⟩,
    htotM_pos, hineq⟩
  let lam0 : ℝ := (c.lam0Z : ℝ) / 10 ^ 5
  let lam1 : ℝ := (c.lam1Z : ℝ) / 10 ^ 5
  let lam2 : ℝ := ((c.muHlZ - c.muHuZ : ℤ) : ℝ) / 10 ^ 5
  let muA2 : ℝ := (c.muA2Z : ℝ) / 10 ^ 5
  let k0 : ℝ := (c.k0Z : ℝ) / 10 ^ 5
  let etaH : ℝ := (c.etaHZ : ℝ) / 10 ^ 5
  let etaP : ℝ := (c.etaPZ : ℝ) / 10 ^ 5
  let etaQ : ℝ := (c.etaQZ : ℝ) / 10 ^ 5
  let phiModes := dualPhiModesAux 1 muA2 c.alphas c.betas
  let psiModes := dualPsiModesAux 1 etaP etaQ c.alphas c.betas c.ums c.vms
  let Phi : ℝ → ℝ := trigPolyEval lam0 lam1 lam2 phiModes
  let Psi : ℝ → ℝ := trigPolyEval k0 etaH 0 psiModes
  have hMcont := continuous_overlapFunction hf
  have hPhiCont : Continuous Phi := by
    change Continuous fun x ↦ trigPolyEval lam0 lam1 lam2 phiModes x
    simp only [trigPolyEval_apply]
    exact .add (by fun_prop) (continuous_trigListSum phiModes)
  have hPsiCont : Continuous Psi := by
    change Continuous fun x ↦ trigPolyEval k0 etaH 0 psiModes x
    simp only [trigPolyEval_apply]
    exact .add (by fun_prop) (continuous_trigListSum psiModes)
  let h : ℝ := meanOverlap (overlapFunction f)
  let p : ℝ := cosCoeff1 f 1
  let q : ℝ := sinCoeff1 f 1
  have hPhi_up : ∫ x in (-2 : ℝ)..2, Phi x * overlapFunction f x ≤
      overlapSupNorm f * ((c.totM : ℝ) / 10 ^ 9) := by
    have h1 : ∫ x in (-2 : ℝ)..2, Phi x * overlapFunction f x ≤
        overlapSupNorm f * ∫ x in (-2 : ℝ)..2, max 0 (Phi x) := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (-2 : ℝ) ≤ 2)
        ((hPhiCont.mul hMcont).intervalIntegrable (μ := volume) (-2) 2)
        (((continuous_const.max hPhiCont).const_mul (overlapSupNorm f)).intervalIntegrable
          (μ := volume) (-2) 2)
        fun x hx ↦ by
          have hM0 := overlapFunction_nonneg hf x
          have hMmu := overlapFunction_le_overlapSupNorm hf hx
          calc
            Phi x * overlapFunction f x ≤ max 0 (Phi x) * overlapFunction f x :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hM0
            _ ≤ max 0 (Phi x) * overlapSupNorm f :=
              mul_le_mul_of_nonneg_left hMmu (le_max_left _ _)
            _ = overlapSupNorm f * max 0 (Phi x) := mul_comm _ _
      rwa [intervalIntegral.integral_const_mul] at hm
    have hpowM : 0 < 2 ^ c.dM := by positivity
    have h2 : ∫ x in (-2 : ℝ)..2, max 0 (Phi x) ≤ (c.totM : ℝ) / 10 ^ 9 := by
      dsimp [Phi]; rw [DualCert.totM_def]
      exact integral_max_zero_trigPoly_le (d := c.dM) (x0N := -2) (dxN := 4)
        (dxD := 2 ^ c.dM) (r0 := 256) (rStep := 512 / 2 ^ c.dM) (by decide) hpowM
        (by norm_num)
        (by
          have : ((2 ^ c.dM : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpowM.ne'
          push_cast; field_simp; ring)
        rfl rfl rfl ⟨-1, by norm_num⟩
        (by
          have hstep : 4 * 128 = (2 ^ c.dM) * (512 / 2 ^ c.dM) := by
            have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmodM); omega
          have hcast :
              (4 : ℝ) * 128 = ((512 / 2 ^ c.dM : ℕ) : ℝ) * ((2 ^ c.dM : ℕ) : ℝ) := by
            exact_mod_cast hstep.trans (Nat.mul_comm _ _)
          rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hpowM.ne') (by norm_num)]
          exact hcast)
        (dualPhiModesAux_enclosed 1 c.muA2Z c.alphas c.betas)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (overlapSupNorm_nonneg hf))
  have hPsi_up : ∫ t in (-1 : ℝ)..1, Psi t * f t ≤ (c.totf : ℝ) / 10 ^ 9 := by
    have hf1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hf.intervalIntegrable
    have hPsi_f : IntervalIntegrable (fun t ↦ Psi t * f t) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hPsiCont.continuousOn (s := Set.Icc (-1 : ℝ) 1))
      exact hf1.bdd_mul hPsiCont.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hC t (Set.Ioc_subset_Icc_self ht))
    have h1 : ∫ t in (-1 : ℝ)..1, Psi t * f t ≤ ∫ t in (-1 : ℝ)..1, max 0 (Psi t) :=
      intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hPsi_f
        ((continuous_const.max hPsiCont).intervalIntegrable (-1) 1) fun t ht ↦ by
          obtain ⟨hf0, hf1b⟩ := hf.mem_Icc ht
          calc
            Psi t * f t ≤ max 0 (Psi t) * f t := mul_le_mul_of_nonneg_right (le_max_right _ _) hf0
            _ ≤ max 0 (Psi t) * 1 := mul_le_mul_of_nonneg_left hf1b (le_max_left _ _)
            _ = max 0 (Psi t) := mul_one _
    have hpowf : 0 < 2 ^ c.df := by positivity
    have h2 : ∫ t in (-1 : ℝ)..1, max 0 (Psi t) ≤ (c.totf : ℝ) / 10 ^ 9 := by
      dsimp [Psi]; rw [DualCert.totf_def]
      exact integral_max_zero_trigPoly_le (d := c.df) (x0N := -1) (dxN := 2)
        (dxD := 2 ^ c.df) (r0 := 384) (rStep := 256 / 2 ^ c.df) (by decide) hpowf
        (by norm_num)
        (by
          have : ((2 ^ c.df : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpowf.ne'
          push_cast; field_simp; ring)
        rfl rfl (by simp) ⟨-1, by norm_num⟩
        (by
          have hstep : 2 * 128 = (2 ^ c.df) * (256 / 2 ^ c.df) := by
            have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmodf); omega
          have hcast :
              (2 : ℝ) * 128 = ((256 / 2 ^ c.df : ℕ) : ℝ) * ((2 ^ c.df : ℕ) : ℝ) := by
            exact_mod_cast hstep.trans (Nat.mul_comm _ _)
          rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hpowf.ne') (by norm_num)]
          exact hcast)
        (dualPsiModesAux_enclosed 1 le_rfl c.etaPZ c.etaQZ c.alphas c.betas c.ums c.vms halpha)
    exact h1.trans h2
  have hPhi_eq : ∫ x in (-2 : ℝ)..2, Phi x * overlapFunction f x =
      lam0 + lam1 * h + lam2 * (2 / 3 + h ^ 2 / 2) +
        ∫ x in (-2 : ℝ)..2, (phiModes.map fun r ↦
          r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x / 2) +
            r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x / 2)).sum * overlapFunction f x := by
    have hi0 : IntervalIntegrable (fun x ↦ lam0 * overlapFunction f x) volume (-2) 2 :=
      (continuous_const.mul hMcont).intervalIntegrable (-2) 2
    have hi1 : IntervalIntegrable (fun x ↦ lam1 * (x * overlapFunction f x)) volume (-2) 2 :=
      (continuous_const.mul (continuous_id.mul hMcont)).intervalIntegrable (-2) 2
    have hi2 : IntervalIntegrable (fun x ↦ lam2 * (x ^ 2 * overlapFunction f x)) volume (-2) 2 :=
      (continuous_const.mul ((continuous_pow 2).mul hMcont)).intervalIntegrable (-2) 2
    have him : IntervalIntegrable (fun x ↦ (phiModes.map fun r ↦
        r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x / 2) +
          r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x / 2)).sum * overlapFunction f x)
        volume (-2) 2 :=
      ((continuous_trigListSum phiModes).mul hMcont).intervalIntegrable (-2) 2
    rw [intervalIntegral.integral_congr (g := fun x ↦
        ((lam0 * overlapFunction f x + lam1 * (x * overlapFunction f x)) +
          lam2 * (x ^ 2 * overlapFunction f x)) +
        ((phiModes.map fun r ↦ r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * x / 2) +
          r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * x / 2)).sum * overlapFunction f x))
        fun x _ ↦ by dsimp [Phi]; rw [trigPolyEval_apply]; ring,
      intervalIntegral.integral_add ((hi0.add hi1).add hi2) him,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_overlapFunction_eq_one hf,
      ← meanOverlap_def, integral_sq_mul_overlapFunction hf]
    change lam0 * 1 + lam1 * h + lam2 * (2 / 3 + h ^ 2 / 2) + _ = _
    ring
  have hPsi_eq : ∫ t in (-1 : ℝ)..1, Psi t * f t =
      k0 - (etaH * h) / 2 +
        ∫ t in (-1 : ℝ)..1, (psiModes.map fun r ↦
          r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * t / 2) +
            r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * t / 2)).sum * f t := by
    have hf1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hf.intervalIntegrable
    have htf : IntervalIntegrable (fun t ↦ t * f t) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (continuousOn_id (s := Set.Icc (-1 : ℝ) 1))
      exact hf1.bdd_mul continuous_id.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hC t (Set.Ioc_subset_Icc_self ht))
    have hi0 := hf.intervalIntegrable.const_mul k0
    have hi1 := htf.const_mul etaH
    have him := intervalIntegrable_f_mul_trigList hf psiModes
    rw [intervalIntegral.integral_congr (g := fun t ↦
        (k0 * f t + etaH * (t * f t)) +
        ((psiModes.map fun r ↦ r.2.1 * Real.cos ((r.1 : ℝ) * Real.pi * t / 2) +
          r.2.2 * Real.sin ((r.1 : ℝ) * Real.pi * t / 2)).sum * f t))
        fun t _ ↦ by dsimp [Psi]; rw [trigPolyEval_apply]; ring,
      intervalIntegral.integral_add (hi0.add hi1) him,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hf.integral_eq_one, ← meanDensity_def]
    have hEh : meanDensity f = -h / 2 := by
      dsimp [h]; rw [meanOverlap_eq_neg_two_mul_meanDensity hf]; ring
    rw [hEh]; ring
  have hmodes := dual_mode_sum_identity hf 1 le_rfl muA2 etaP etaQ
    c.alphas c.betas c.ums c.vms halpha hlenb hlenu hlenv
  have hflag : 1 ≤ 2 ∧ 2 < 1 + c.alphas.length := ⟨by omega, by omega⟩
  simp only [hflag, and_self, ↓reduceIte] at hmodes
  have hquad_h := minQuadLB11_le (c.muHlZ - c.muHuZ) (2 * c.lam1Z - c.etaHZ) c.h1Z c.h2Z hh1 hh2
  have hquad_p := minQuadLB11_le (-c.muA2Z) (2 * c.etaPZ) c.p1Z c.p2Z hp1 hp2
  have hquad_q := minQuadLB11_le (-c.muA2Z) (2 * c.etaQZ) c.q1Z c.q2Z hq1 hq2
  have hMh_eq : (((c.muHlZ - c.muHuZ : ℤ) : ℝ) * h ^ 2 +
      ((2 * c.lam1Z - c.etaHZ : ℤ) : ℝ) * h) / (2 * 10 ^ 5) =
      lam2 * h ^ 2 / 2 + (lam1 - etaH / 2) * h := by
    dsimp [lam2, lam1, etaH]; push_cast; ring
  have hMp_eq : (((-c.muA2Z : ℤ) : ℝ) * p ^ 2 + ((2 * c.etaPZ : ℤ) : ℝ) * p) / (2 * 10 ^ 5) =
      -(muA2 / 2) * p ^ 2 + etaP * p := by
    dsimp [muA2, etaP]; push_cast; ring
  have hMq_eq : (((-c.muA2Z : ℤ) : ℝ) * q ^ 2 + ((2 * c.etaQZ : ℤ) : ℝ) * q) / (2 * 10 ^ 5) =
      -(muA2 / 2) * q ^ 2 + etaQ * q := by
    dsimp [muA2, etaQ]; push_cast; ring
  rw [hMh_eq] at hquad_h; rw [hMp_eq] at hquad_p; rw [hMq_eq] at hquad_q
  have hlow_real : (c.lhsScaled : ℝ) / (6 * 10 ^ 15) ≤
      overlapSupNorm f * ((c.totM : ℝ) / 10 ^ 9) := by
    have hsum_comb : (c.lhsScaled : ℝ) / (6 * 10 ^ 15) + (c.totf : ℝ) / 10 ^ 9 ≤
        lam0 + lam1 * h + lam2 * (2 / 3 + h ^ 2 / 2) + k0 - (etaH * h) / 2 +
        (-4 * ((sumQuadZ c.alphas c.ums c.vms : ℝ) / 10 ^ 15) +
          (-(muA2 / 2) * (p ^ 2 + q ^ 2) + etaP * p + etaQ * q)) := by
      have hlhs_eq : (c.lhsScaled : ℝ) / (6 * 10 ^ 15) + (c.totf : ℝ) / 10 ^ 9 =
          lam0 + 2 / 3 * lam2 + k0 - 4 * ((sumQuadZ c.alphas c.ums c.vms : ℝ) / 10 ^ 15) +
            ((minQuadLB11 (c.muHlZ - c.muHuZ) (2 * c.lam1Z - c.etaHZ) c.h1Z c.h2Z : ℝ) /
              (2 * 10 ^ 11) +
            (minQuadLB11 (-c.muA2Z) (2 * c.etaPZ) c.p1Z c.p2Z : ℝ) / (2 * 10 ^ 11) +
            (minQuadLB11 (-c.muA2Z) (2 * c.etaQZ) c.q1Z c.q2Z : ℝ) / (2 * 10 ^ 11)) := by
        dsimp [lam0, lam2, k0]; rw [DualCert.lhsScaled_def]
        push_cast; ring
      rw [hlhs_eq]; linarith
    have hphi_psi := add_le_add hPhi_up hPsi_up
    rw [hPhi_eq, hPsi_eq] at hphi_psi
    dsimp [p, q] at hsum_comb hquad_p hquad_q
    linarith
  have hineqR : (2274030 : ℝ) * (c.totM : ℝ) ≤ (c.lhsScaled : ℝ) := by exact_mod_cast hineq
  have hscaled_lb : (0.379005 : ℝ) * ((c.totM : ℝ) / 10 ^ 9) ≤
      (c.lhsScaled : ℝ) / (6 * 10 ^ 15) := by
    calc
      (0.379005 : ℝ) * ((c.totM : ℝ) / 10 ^ 9)
          = ((2274030 : ℝ) * (c.totM : ℝ)) / (6 * 10 ^ 15) := by norm_num; ring
      _ ≤ (c.lhsScaled : ℝ) / (6 * 10 ^ 15) := div_le_div_of_nonneg_right hineqR (by positivity)
  have htotM_posR : (0 : ℝ) < (c.totM : ℝ) := Nat.cast_pos.mpr htotM_pos
  have htotM_R : (0 : ℝ) < (c.totM : ℝ) / 10 ^ 9 := by positivity
  exact le_of_mul_le_mul_right (hscaled_lb.trans hlow_real) htotM_R

/-- Soundness of `InfeasCert`: whenever `c.isValid = true`, no admissible density `f` has
`(E(M), c_1, d_1)` inside `c`'s box. -/
theorem not_mem_box_of_infeasCert (c : InfeasCert) (hc : c.isValid = true)
    {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (hh1 : (c.h1Z : ℝ) / 1000 ≤ meanOverlap (overlapFunction f))
    (hh2 : meanOverlap (overlapFunction f) ≤ (c.h2Z : ℝ) / 1000)
    (hp1 : (c.p1Z : ℝ) / 1000 ≤ cosCoeff1 f 1) (hp2 : cosCoeff1 f 1 ≤ (c.p2Z : ℝ) / 1000)
    (hq1 : (c.q1Z : ℝ) / 1000 ≤ sinCoeff1 f 1) (hq2 : sinCoeff1 f 1 ≤ (c.q2Z : ℝ) / 1000) :
    False := by
  rw [InfeasCert.isValid_def] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨_, _, _, _, hmodf⟩, hgap⟩
  let k0 : ℝ := (c.k0Z : ℝ) / 10 ^ 5
  let eh : ℝ := (c.ehZ : ℝ) / 10 ^ 5
  let ep : ℝ := (c.epZ : ℝ) / 10 ^ 5
  let eq_ : ℝ := (c.eqZ : ℝ) / 10 ^ 5
  let Psi0 : ℝ → ℝ := trigPolyEval k0 eh 0 [(2, ep, eq_)]
  have hPsiCont : Continuous Psi0 := by
    change Continuous fun x ↦ trigPolyEval k0 eh 0 [(2, ep, eq_)] x
    simp only [trigPolyEval_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    fun_prop
  have hf1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hf.intervalIntegrable
  have htf : IntervalIntegrable (fun t ↦ t * f t) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_id (s := Set.Icc (-1 : ℝ) 1))
    exact hf1.bdd_mul continuous_id.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hC t (Set.Ioc_subset_Icc_self ht))
  have hPsi_f : IntervalIntegrable (fun t ↦ Psi0 t * f t) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hPsiCont.continuousOn (s := Set.Icc (-1 : ℝ) 1))
    exact hf1.bdd_mul hPsiCont.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact hC t (Set.Ioc_subset_Icc_self ht))
  have h_eval : ∫ t in (-1 : ℝ)..1, Psi0 t * f t =
      k0 - eh * meanOverlap (overlapFunction f) / 2 + ep * cosCoeff1 f 1 + eq_ * sinCoeff1 f 1 := by
    have hcos_int : IntervalIntegrable (fun t ↦ Real.cos (Real.pi * t) * f t) volume (-1) 1 := by
      rw [show (fun t ↦ Real.cos (Real.pi * t) * f t) = fun t ↦
          ((1 : ℝ) * Real.cos (((2 : ℕ) : ℝ) * Real.pi * t / 2) +
            (0 : ℝ) * Real.sin (((2 : ℕ) : ℝ) * Real.pi * t / 2)) * f t by
        ext t; rw [show ((2 : ℕ) : ℝ) * Real.pi * t / 2 = Real.pi * t by push_cast; ring]; ring]
      exact intervalIntegrable_f_mul_trig hf 2 1 0
    have hsin_int : IntervalIntegrable (fun t ↦ Real.sin (Real.pi * t) * f t) volume (-1) 1 := by
      rw [show (fun t ↦ Real.sin (Real.pi * t) * f t) = fun t ↦
          ((0 : ℝ) * Real.cos (((2 : ℕ) : ℝ) * Real.pi * t / 2) +
            (1 : ℝ) * Real.sin (((2 : ℕ) : ℝ) * Real.pi * t / 2)) * f t by
        ext t; rw [show ((2 : ℕ) : ℝ) * Real.pi * t / 2 = Real.pi * t by push_cast; ring]; ring]
      exact intervalIntegrable_f_mul_trig hf 2 0 1
    rw [intervalIntegral.integral_congr (g := fun t ↦
        (k0 * f t + eh * (t * f t)) +
          (ep * (Real.cos (Real.pi * t) * f t) + eq_ * (Real.sin (Real.pi * t) * f t)))
        fun t _ ↦ by
          dsimp [Psi0]; rw [trigPolyEval_apply]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [show ((2 : ℕ) : ℝ) * Real.pi * t / 2 = Real.pi * t by push_cast; ring]; ring,
      intervalIntegral.integral_add ((hf.intervalIntegrable.const_mul _).add (htf.const_mul _))
        ((hcos_int.const_mul _).add (hsin_int.const_mul _)),
      intervalIntegral.integral_add (hf.intervalIntegrable.const_mul _) (htf.const_mul _),
      intervalIntegral.integral_add (hcos_int.const_mul _) (hsin_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hf.integral_eq_one, ← meanDensity_def,
      show ∫ t in (-1 : ℝ)..1, Real.cos (Real.pi * t) * f t = cosCoeff1 f 1 by
        rw [cosCoeff1_of_pos f Nat.zero_lt_one]; simp,
      show ∫ t in (-1 : ℝ)..1, Real.sin (Real.pi * t) * f t = sinCoeff1 f 1 by
        rw [sinCoeff1_apply]; simp]
    have hEh : meanDensity f = -meanOverlap (overlapFunction f) / 2 := by
      rw [meanOverlap_eq_neg_two_mul_meanDensity hf]; ring
    rw [hEh]; ring
  have h_up : ∫ t in (-1 : ℝ)..1, Psi0 t * f t ≤ (c.totf : ℝ) / 10 ^ 9 := by
    have h1 : ∫ t in (-1 : ℝ)..1, Psi0 t * f t ≤ ∫ t in (-1 : ℝ)..1, max 0 (Psi0 t) :=
      intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hPsi_f
        ((continuous_const.max hPsiCont).intervalIntegrable (-1) 1) fun t ht ↦ by
          obtain ⟨hf0, hf1b⟩ := hf.mem_Icc ht
          calc
            Psi0 t * f t ≤ max 0 (Psi0 t) * f t := mul_le_mul_of_nonneg_right (le_max_right _ _) hf0
            _ ≤ max 0 (Psi0 t) * 1 := mul_le_mul_of_nonneg_left hf1b (le_max_left _ _)
            _ = max 0 (Psi0 t) := mul_one _
    have hpowf : 0 < 2 ^ c.df := by positivity
    have h2 : ∫ t in (-1 : ℝ)..1, max 0 (Psi0 t) ≤ (c.totf : ℝ) / 10 ^ 9 := by
      dsimp [Psi0]; rw [InfeasCert.totf_def]
      refine integral_max_zero_trigPoly_le (d := c.df) (x0N := -1) (dxN := 2)
        (dxD := 2 ^ c.df) (r0 := 384) (rStep := 256 / 2 ^ c.df) (by decide) hpowf
        (by norm_num)
        (by
          have : ((2 ^ c.df : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpowf.ne'
          push_cast; field_simp; ring)
        rfl rfl (by simp) ⟨-1, by norm_num⟩
        (by
          have hstep : 2 * 128 = (2 ^ c.df) * (256 / 2 ^ c.df) := by
            have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmodf); omega
          have hcast :
              (2 : ℝ) * 128 = ((256 / 2 ^ c.df : ℕ) : ℝ) * ((2 ^ c.df : ℕ) : ℝ) := by
            exact_mod_cast hstep.trans (Nat.mul_comm _ _)
          rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hpowf.ne') (by norm_num)]
          exact hcast)
        (List.Forall₂.cons ((trigModeEnclosed_iff _ _).mpr ⟨rfl, ?_, ?_, ?_, ?_⟩)
          List.Forall₂.nil)
      · dsimp [ep]; push_cast; ring_nf; exact le_rfl
      · dsimp [ep]; push_cast; ring_nf; exact le_rfl
      · dsimp [eq_]; push_cast; ring_nf; exact le_rfl
      · dsimp [eq_]; push_cast; ring_nf; exact le_rfl
    exact h1.trans h2
  have hlin {a b lo hi : ℤ} {x : ℝ} (hx1 : (lo : ℝ) / 1000 ≤ x) (hx2 : x ≤ (hi : ℝ) / 1000) :
      ((min (a * lo * b) (a * hi * b) : ℤ) : ℝ) / 10 ^ 9 ≤ ((a : ℝ) * b / 10 ^ 6) * x := by
    have hr1 : ((min (a * lo * b) (a * hi * b) : ℤ) : ℝ) ≤ (a * lo * b : ℤ) := by
      exact_mod_cast min_le_left _ _
    have hr2 : ((min (a * lo * b) (a * hi * b) : ℤ) : ℝ) ≤ (a * hi * b : ℤ) := by
      exact_mod_cast min_le_right _ _
    rcases le_or_gt 0 ((a : ℝ) * b) with hab | hab
    · have hmul :=
        mul_le_mul_of_nonneg_left hx1 (div_nonneg hab (by positivity : (0 : ℝ) ≤ 10 ^ 6))
      have heq : ((a : ℝ) * b / 10 ^ 6) * ((lo : ℝ) / 1000) = ((a * lo * b : ℤ) : ℝ) / 10 ^ 9 := by
        push_cast; ring
      nlinarith [div_le_div_of_nonneg_right hr1 (by positivity : (0 : ℝ) ≤ 10 ^ 9)]
    · have hmul := mul_le_mul_of_nonpos_left hx2
        (div_nonpos_of_nonpos_of_nonneg hab.le (by positivity : (0 : ℝ) ≤ 10 ^ 6))
      have heq : ((a : ℝ) * b / 10 ^ 6) * ((hi : ℝ) / 1000) = ((a * hi * b : ℤ) : ℝ) / 10 ^ 9 := by
        push_cast; ring
      nlinarith [div_le_div_of_nonneg_right hr2 (by positivity : (0 : ℝ) ≤ 10 ^ 9)]
  have hm_h : ((min (-c.ehZ * c.h1Z * 5) (-c.ehZ * c.h2Z * 5) : ℤ) : ℝ) / 10 ^ 9 ≤
      -eh * meanOverlap (overlapFunction f) / 2 := by
    have h1 := hlin (a := -c.ehZ) (b := 5) hh1 hh2
    dsimp [eh]; push_cast at h1 ⊢; linarith
  have hm_p : ((min (c.epZ * c.p1Z * 10) (c.epZ * c.p2Z * 10) : ℤ) : ℝ) / 10 ^ 9 ≤
      ep * cosCoeff1 f 1 := by
    have h1 := hlin (a := c.epZ) (b := 10) hp1 hp2
    dsimp [ep]; push_cast at h1 ⊢; linarith
  have hm_q : ((min (c.eqZ * c.q1Z * 10) (c.eqZ * c.q2Z * 10) : ℤ) : ℝ) / 10 ^ 9 ≤
      eq_ * sinCoeff1 f 1 := by
    have h1 := hlin (a := c.eqZ) (b := 10) hq1 hq2
    dsimp [eq_]; push_cast at h1 ⊢; linarith
  have hgapR : (c.totf : ℝ) < (c.k0Z * 10000 + min (-c.ehZ * c.h1Z * 5) (-c.ehZ * c.h2Z * 5) +
      min (c.epZ * c.p1Z * 10) (c.epZ * c.p2Z * 10) +
      min (c.eqZ * c.q1Z * 10) (c.eqZ * c.q2Z * 10) : ℤ) := by exact_mod_cast hgap
  have hk0_eq : ((c.k0Z * 10000 : ℤ) : ℝ) / 10 ^ 9 = k0 := by dsimp [k0]; push_cast; ring
  have htot_lt : (c.totf : ℝ) / 10 ^ 9 <
      k0 - eh * meanOverlap (overlapFunction f) / 2 +
        ep * cosCoeff1 f 1 + eq_ * sinCoeff1 f 1 := by
    have hdiv := div_lt_div_of_pos_right hgapR (by positivity : (0 : ℝ) < 10 ^ 9)
    rw [Int.cast_add, Int.cast_add, Int.cast_add, add_div, add_div, add_div, hk0_eq] at hdiv
    linarith
  linarith

/-! ### 15-box covering partition and Theorem 1 (: `0.379005 ≤ μ`) -/

private lemma mem_dualBox_of_eq {c : DualCert} {h p q : ℝ} {h1 h2 p1 p2 q1 q2 : ℤ}
    (hb : c.h1Z = h1 ∧ c.h2Z = h2 ∧ c.p1Z = p1 ∧ c.p2Z = p2 ∧ c.q1Z = q1 ∧ c.q2Z = q2)
    (hh : (h1 : ℝ) / 1000 ≤ h ∧ h ≤ (h2 : ℝ) / 1000)
    (hp : (p1 : ℝ) / 1000 ≤ p ∧ p ≤ (p2 : ℝ) / 1000)
    (hq : (q1 : ℝ) / 1000 ≤ q ∧ q ≤ (q2 : ℝ) / 1000) :
    h ∈ Set.Icc ((c.h1Z : ℝ) / 1000) ((c.h2Z : ℝ) / 1000) ∧
    p ∈ Set.Icc ((c.p1Z : ℝ) / 1000) ((c.p2Z : ℝ) / 1000) ∧
    q ∈ Set.Icc ((c.q1Z : ℝ) / 1000) ((c.q2Z : ℝ) / 1000) := by
  rcases hb with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hh, hp, hq⟩

/-- Exact 15-box covering lemma over `[0, 1] × [0, 0.64] × [-0.64, 0.64]`: every point
`(h, p, q)` either lies in `t1Infeas14`'s box or lies in one of the 14 dual boxes of
`t1DualCerts`. -/
theorem exists_mem_t1Cert_box {h p q : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) (16 / 25)) (hq : q ∈ Set.Icc (-16 / 25 : ℝ) (16 / 25)) :
    (h ∈ Set.Icc ((t1Infeas14.h1Z : ℝ) / 1000) ((t1Infeas14.h2Z : ℝ) / 1000) ∧
      p ∈ Set.Icc ((t1Infeas14.p1Z : ℝ) / 1000) ((t1Infeas14.p2Z : ℝ) / 1000) ∧
      q ∈ Set.Icc ((t1Infeas14.q1Z : ℝ) / 1000) ((t1Infeas14.q2Z : ℝ) / 1000)) ∨
    (∃ c ∈ t1DualCerts,
      h ∈ Set.Icc ((c.h1Z : ℝ) / 1000) ((c.h2Z : ℝ) / 1000) ∧
      p ∈ Set.Icc ((c.p1Z : ℝ) / 1000) ((c.p2Z : ℝ) / 1000) ∧
      q ∈ Set.Icc ((c.q1Z : ℝ) / 1000) ((c.q2Z : ℝ) / 1000)) := by
  rcases hh with ⟨hh0, hh1⟩; rcases hp with ⟨hp0, hp1⟩; rcases hq with ⟨hq0, hq1⟩
  by_cases h50 : (1 / 2 : ℝ) ≤ h
  · right
    by_cases hq_le0 : q ≤ 0
    · exact ⟨t1Dual09, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual09_box
        ⟨by norm_num; linarith, by norm_num; linarith⟩
        ⟨by norm_num; linarith, by norm_num; linarith⟩
        ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
    · exact ⟨t1Dual15, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual15_box
        ⟨by norm_num; linarith, by norm_num; linarith⟩
        ⟨by norm_num; linarith, by norm_num; linarith⟩
        ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
  · push Not at h50
    by_cases hp32 : p ≤ 8 / 25
    · right
      by_cases hqm32 : q ≤ -8 / 25
      · exact ⟨t1Dual01, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual01_box
          ⟨by norm_num; linarith, by norm_num; linarith⟩
          ⟨by norm_num; linarith, by norm_num; linarith⟩
          ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · by_cases hq_le0 : q ≤ 0
        · exact ⟨t1Dual02, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual02_box
            ⟨by norm_num; linarith, by norm_num; linarith⟩
            ⟨by norm_num; linarith, by norm_num; linarith⟩
            ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
        · exact ⟨t1Dual10, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual10_box
            ⟨by norm_num; linarith, by norm_num; linarith⟩
            ⟨by norm_num; linarith, by norm_num; linarith⟩
            ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
    · push Not at hp32
      by_cases hqp32 : (8 / 25 : ℝ) ≤ q
      · obtain ⟨rh1, rh2, rp1, rp2, rq1, rq2⟩ := t1Infeas14_box
        rw [rh1, rh2, rp1, rp2, rq1, rq2]
        exact Or.inl ⟨⟨by norm_num; linarith, by norm_num; linarith⟩,
          ⟨by norm_num; linarith, by norm_num; linarith⟩,
          ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
      · right
        by_cases hqm32 : q ≤ -8 / 25
        · exact ⟨t1Dual03, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual03_box
            ⟨by norm_num; linarith, by norm_num; linarith⟩
            ⟨by norm_num; linarith, by norm_num; linarith⟩
            ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
        · by_cases hq0 : (0 : ℝ) ≤ q
          · by_cases h25 : (1 / 4 : ℝ) ≤ h
            · exact ⟨t1Dual13, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual13_box
                ⟨by norm_num; linarith, by norm_num; linarith⟩
                ⟨by norm_num; linarith, by norm_num; linarith⟩
                ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
            · by_cases hp48 : p ≤ 12 / 25
              · exact ⟨t1Dual11, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual11_box
                  ⟨by norm_num; linarith, by norm_num; linarith⟩
                  ⟨by norm_num; linarith, by norm_num; linarith⟩
                  ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
              · exact ⟨t1Dual12, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual12_box
                  ⟨by norm_num; linarith, by norm_num; linarith⟩
                  ⟨by norm_num; linarith, by norm_num; linarith⟩
                  ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
          · by_cases h25 : (1 / 4 : ℝ) ≤ h
            · exact ⟨t1Dual08, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual08_box
                ⟨by norm_num; linarith, by norm_num; linarith⟩
                ⟨by norm_num; linarith, by norm_num; linarith⟩
                ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
            · by_cases hp48 : (12 / 25 : ℝ) ≤ p
              · exact ⟨t1Dual07, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual07_box
                  ⟨by norm_num; linarith, by norm_num; linarith⟩
                  ⟨by norm_num; linarith, by norm_num; linarith⟩
                  ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
              · by_cases hqm16 : q ≤ -4 / 25
                · exact ⟨t1Dual04, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual04_box
                    ⟨by norm_num; linarith, by norm_num; linarith⟩
                    ⟨by norm_num; linarith, by norm_num; linarith⟩
                    ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
                · by_cases h125 : h ≤ 1 / 8
                  · exact ⟨t1Dual05, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual05_box
                      ⟨by norm_num; linarith, by norm_num; linarith⟩
                      ⟨by norm_num; linarith, by norm_num; linarith⟩
                      ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
                  · exact ⟨t1Dual06, by simp [t1DualCerts_def], mem_dualBox_of_eq t1Dual06_box
                      ⟨by norm_num; linarith, by norm_num; linarith⟩
                      ⟨by norm_num; linarith, by norm_num; linarith⟩
                      ⟨by norm_num; linarith, by norm_num; linarith⟩⟩

/-- Theorem 1: `(0.379005 : ℝ) ≤ overlapSupNorm f` for every admissible density
`f` on `[-1, 1]`. -/
theorem theorem_one_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    (0.379005 : ℝ) ≤ overlapSupNorm f := by
  obtain ⟨f', hf', heq, hh, hp, hq⟩ := exists_admissible_normalized_overlapSupNorm hf
  rw [← heq]
  have hh_tight : meanOverlap (overlapFunction f') ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hh.1, (abs_le.mp (abs_meanOverlap_le_one hf')).2⟩
  have htwo_pi : (2 : ℝ) / Real.pi ≤ 16 / 25 := by
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    rw [div_le_iff₀ Real.pi_pos]; linarith
  have hp_tight : cosCoeff1 f' 1 ∈ Set.Icc (0 : ℝ) (16 / 25) :=
    ⟨hp.1, (abs_le.mp (abs_cosCoeff1_le_two_div_pi hf' le_rfl)).2.trans htwo_pi⟩
  have hq_tight : sinCoeff1 f' 1 ∈ Set.Icc (-16 / 25 : ℝ) (16 / 25) := by
    have hbd := abs_le.mp ((abs_sinCoeff1_le_two_div_pi hf' le_rfl).trans htwo_pi)
    exact ⟨by linarith [hbd.1], hbd.2⟩
  rcases exists_mem_t1Cert_box hh_tight hp_tight hq_tight with
      ⟨hhb, hpb, hqb⟩ | ⟨c, hc_mem, hhb, hpb, hqb⟩
  · exact (not_mem_box_of_infeasCert t1Infeas14 t1Infeas14_valid hf'
      hhb.1 hhb.2 hpb.1 hpb.2 hqb.1 hqb.2).elim
  · exact overlapSupNorm_ge_of_dualCert c (t1DualCerts_valid c hc_mem) hf'
      hhb.1 hhb.2 hpb.1 hpb.2 hqb.1 hqb.2

/-- Theorem 1 (, `minimum_overlap_7.tex:93-94`): the minimum overlap constant `μ` is
lower bounded by `0.379005`. -/
theorem theorem_one_minOverlapConstant : (0.379005 : ℝ) ≤ minOverlapConstant :=
  le_minOverlapConstant_iff.mpr fun _ hf ↦ theorem_one_overlapSupNorm hf

/-- Comparison with Moser's prior bound: `√(4 - √15) < 0.379005`. -/
theorem sqrt_four_sub_sqrt_fifteen_lt_theorem_one_bound :
    Real.sqrt (4 - Real.sqrt 15) < (0.379005 : ℝ) :=
  sqrt_four_sub_sqrt_fifteen_lt_nine_div_twenty_five.trans (by norm_num)

/-- Corollary recovering Moser's bound `√(4 - √15) ≤ minOverlapConstant` from Theorem 1. -/
theorem moser_lower_bound_of_theorem_one :
    Real.sqrt (4 - Real.sqrt 15) ≤ minOverlapConstant :=
  sqrt_four_sub_sqrt_fifteen_lt_theorem_one_bound.le.trans theorem_one_minOverlapConstant

/-! ### Section 5.1 Table 3 and Figure 1 records -/

/-- Entry of Table 3 (, `minimum_overlap_7.tex:609-634`) recording the initial
ellipse center `(h, p)` and reported initial dual objective `initObj` for `(N, T, R) = (25000, 7000,
10)` and `(q_1, q_2) = (-0.02, 0.02)`. -/
@[ext]
structure Table3Row where
  /-- Index `1, …, 7` in Table 3 / Figure 1. -/
  index : ℕ
  /-- Initial mean equality point `h = h_1 = h_2`. -/
  h : ℝ
  /-- Initial first cosine coefficient point `p = p_1 = p_2`. -/
  p : ℝ
  /-- Reported initial dual objective at `(h, h, p, p, -0.02, 0.02)`. -/
  initObj : ℝ

/-- Exact list of the seven initial parameter assignments in Table 3. -/
noncomputable def table3Rows : List Table3Row :=
  [ ⟨1, 15 / 1000, 381 / 1000, 37905 / 100000⟩,
    ⟨2, 15 / 1000, 385 / 1000, 37905 / 100000⟩,
    ⟨3, 2 / 100, 375 / 1000, 37905 / 100000⟩,
    ⟨4, 4 / 1000, 3875 / 10000, 37905 / 100000⟩,
    ⟨5, 0, 4 / 10, 3791 / 10000⟩,
    ⟨6, 0, 381 / 1000, 3791 / 10000⟩,
    ⟨7, 3 / 100, 375 / 1000, 3794 / 10000⟩ ]

/-- Every initial center `(h, p)` in `table3Rows` lies in the  rectangle
`[0, 0.06] × [0.35, 0.45]` and has initial objective strictly above `0.379005`. -/
theorem forall_table3Rows_mem_lastRegion :
    ∀ r ∈ table3Rows,
      r.h ∈ Set.Icc (0 : ℝ) (3 / 50) ∧ r.p ∈ Set.Icc (7 / 20 : ℝ) (9 / 20) ∧
        (0.379005 : ℝ) < r.initObj := by
  intro r hr
  simp only [table3Rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end Papers.arxiv_2201_05704
