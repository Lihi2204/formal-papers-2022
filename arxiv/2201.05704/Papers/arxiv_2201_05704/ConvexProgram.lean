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
public import Papers.arxiv_2201_05704.Fourier
public import Papers.arxiv_2201_05704.Intervals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Simplified LP Bound, Full Convex Program, and Table 2 Region Reduction

This module formalizes Section 4 and Section 5 of `arXiv:2201.05704v1` under standard Lean
axioms: feasibility and optimality of the simplified linear program for even overlap functions,
an unconditional `9 / 25` (`0.36`, beating Moser's `√(4 - √15)`) continuous dual lower bound for
even overlap functions, the full convex program (`FullConvexPoint`, `IsFullConvexFeasible`,
`fullConvexOpt`), the repaired feasibility proposition together with
compiling counterexamples to the literal printed constraints, the WLOG symmetry normalization onto
`[0, 2] × [0, 1] × [-1, 1]`, and the 18-box Table 2 covering reduction onto
the final region `[0, 0.06] × [0.35, 0.45] × [-0.02, 0.02]`.

## Main declarations

* `Papers.arxiv_2201_05704.isSimpleLPFeasible_of_even`,
  `Papers.arxiv_2201_05704.simpleLPOpt_le_overlapSupNorm_of_even`: Section 4 Proposition 8.
* `Papers.arxiv_2201_05704.nine_div_twenty_five_le_overlapSupNorm_of_even`,
  `Papers.arxiv_2201_05704.sqrt_four_sub_sqrt_fifteen_lt_nine_div_twenty_five`: unconditional
  `0.36` lower bound for even overlap functions, strictly exceeding `√(4 - √15)`.
* `Papers.arxiv_2201_05704.FullConvexPoint`, `Papers.arxiv_2201_05704.fullConvexAStar`,
  `Papers.arxiv_2201_05704.fullConvexA`, `Papers.arxiv_2201_05704.fullConvexB`,
  `Papers.arxiv_2201_05704.IsLiteralFullConvexFeasible`,
  `Papers.arxiv_2201_05704.IsFullConvexFeasible`, `Papers.arxiv_2201_05704.fullConvexOpt`:
  Section 5 full convex program carriers and repaired feasibility.
* `Papers.arxiv_2201_05704.admissibleToFullConvexPoint`,
  `Papers.arxiv_2201_05704.isFullConvexFeasible_of_admissible`,
  `Papers.arxiv_2201_05704.fullConvexOpt_le_overlapSupNorm`: repaired Proposition 9 and witness.
* `Papers.arxiv_2201_05704.isFullConvexFeasible_constHalfDensity`,
  `Papers.arxiv_2201_05704.not_literal_convexprop_of_T_lt_R`,
  `Papers.arxiv_2201_05704.not_literal_convexprop_witness_of_R_le_T`: non-vacuity and literal
  counterexamples.
* `Papers.arxiv_2201_05704.exists_admissible_normalized_overlapSupNorm`,
  `Papers.arxiv_2201_05704.Table2Box`, `Papers.arxiv_2201_05704.table2Boxes`,
  `Papers.arxiv_2201_05704.mem_table2Boxes_or_mem_lastRegion`: symmetry WLOG reduction and
  Table 2 box covering.

## Source correspondence

* Section 4 (`minimum_overlap_7.tex`, lines 346–358): simplified LP feasibility Proposition 8.
* Section 5 (`minimum_overlap_7.tex`, lines 401–470, , ):
  full convex program, repaired Proposition 9, and symmetry WLOG box.
* Section 5.1 (`minimum_overlap_7.tex`, lines 527–590, Table 2 ,
  ): 18-box covering reduction.

## Formalization Notes

* Section 5 (`minimum_overlap_7.tex`, lines 416–419, 434–451, ,
  `arXiv:2201.05704v1`): literal constraints `\eqref{fullsinep}`–`\eqref{fullsinem}` write
  `-(8 / (m π)) sin(m π / 2) b_m` instead of `-(4 / (m π)) sin(m π / 2) b_m` (compare
  `\eqref{Bm}`), literal `\eqref{fullep}`–`\eqref{fulldel}` write `m` instead of `2m - 1`, and
  Proposition 9 omits `1 ≤ R ≤ T` (required for `4 - (2m - 1)^2 / T^2 > 0` and `m/2 ≤ T`).
  Counterexamples `not_literal_convexprop_of_T_lt_R` and
  `not_literal_convexprop_witness_of_R_le_T` refute both regimes of the literal statement.
-/

public section

namespace Papers.arxiv_2201_05704

open MeasureTheory

/-! ### Section 4 simplified LP proposition and unconditional `9 / 25` even-overlap bound -/

/-- Any admissible density `f` with even `overlapFunction f` yields a feasible assignment
`⟨overlapSupNorm f, posIntervalAvg (overlapFunction f) N⟩` for the simplified LP when `0 < N`. -/
theorem isSimpleLPFeasible_of_even {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (heven : ∀ x, overlapFunction f (-x) = overlapFunction f x) {N R : ℕ} (hN : 0 < N) :
    IsSimpleLPFeasible N R ⟨overlapSupNorm f, posIntervalAvg (overlapFunction f) N⟩ := by
  rw [isSimpleLPFeasible_iff]
  refine ⟨fun j _ ↦ ⟨posIntervalAvg_overlapFunction_nonneg hf N j,
      posIntervalAvg_overlapFunction_le_overlapSupNorm hf N j⟩,
    sum_posIntervalAvg_eq_of_even hf heven hN, fun m hm ↦ ?_,
    sq_moment_posIntervalAvg_le_one_third_of_even hf heven hN⟩
  rw [Finset.mem_Icc] at hm
  have hcos := cosCoeff2_overlapFunction_even_lower_bound hf heven hN
    (isIntervalCosBounds_lipschitz N (2 * R)) (m := 2 * m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hnonpos := cosCoeff2_overlapFunction_two_mul_nonpos hf hm.1
  have hL : 0 < stepLen N := stepLen_pos hN
  exact nonpos_of_mul_nonpos_right (hcos.trans hnonpos) hL

/-- Section 4 Proposition: for any admissible density `f` with even `overlapFunction f` and any
`0 < N`, `simpleLPOpt N R ≤ overlapSupNorm f`. -/
theorem simpleLPOpt_le_overlapSupNorm_of_even {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (heven : ∀ x, overlapFunction f (-x) = overlapFunction f x) {N R : ℕ} (hN : 0 < N) :
    simpleLPOpt N R ≤ overlapSupNorm f :=
  simpleLPOpt_le_omega_of_isSimpleLPFeasible hN (isSimpleLPFeasible_of_even hf heven hN)

/-- Moser's bound `√(4 - √15) ≈ 0.35639` is strictly smaller than `9 / 25 = 0.36`. -/
theorem sqrt_four_sub_sqrt_fifteen_lt_nine_div_twenty_five :
    Real.sqrt (4 - Real.sqrt 15) < 9 / 25 := by
  have h15 : (2419 / 625 : ℝ) < Real.sqrt 15 :=
    Real.lt_sqrt_of_sq_lt (by norm_num : (2419 / 625 : ℝ) ^ 2 < 15)
  exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 9 / 25)).mpr (by linarith)

private noncomputable def evenDualWeight (x : ℝ) : ℝ :=
  10 / 3 - 2 * x ^ 2 - (9 / 10) * Real.cos (2 * Real.pi * x)

private lemma continuous_evenDualWeight : Continuous evenDualWeight := by
  unfold evenDualWeight; fun_prop

private lemma integral_zero_two_of_even {g : ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ x, g (-x) = g x) :
    ∫ x in (0 : ℝ)..2, g x = (1 / 2 : ℝ) * ∫ x in (-2 : ℝ)..2, g x := by
  have hneg : ∫ x in (-2 : ℝ)..0, g x = ∫ x in (0 : ℝ)..2, g x := by
    simpa [heven] using (intervalIntegral.integral_comp_neg g (a := 0) (b := 2)).symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable (-2) 0) (hg.intervalIntegrable 0 2)
  linarith

private lemma sin_ge_sub_cube_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a - a ^ 3 / 6 ≤ Real.sin b := by
  have hdiff : (b - b ^ 3 / 6) - (a - a ^ 3 / 6) =
      (b - a) * (1 - (b ^ 2 + a * b + a ^ 2) / 6) := by ring
  have hquad : 0 ≤ 1 - (b ^ 2 + a * b + a ^ 2) / 6 := by nlinarith
  exact (le_add_of_le_of_nonneg le_rfl (mul_nonneg (sub_nonneg.mpr hab) hquad) |>.trans_eq
    (by linarith [hdiff])).trans (Real.sin_ge_sub_cube (ha.trans hab))

private lemma evenDualWeight_nonneg_of_le_one {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ evenDualWeight x := by
  have hcos := Real.cos_le_one (2 * Real.pi * x)
  unfold evenDualWeight; nlinarith

private lemma evenDualWeight_nonneg_subinterval (k : ℕ) (hk : k < 12) {x : ℝ}
    (hx1 : 1 + (k : ℝ) / 30 ≤ x) (hx2 : x ≤ 1 + ((k : ℝ) + 1) / 30) :
    0 ≤ evenDualWeight x := by
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcos_shift : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (x - 1)) := by
    rw [show 2 * Real.pi * x = 2 * Real.pi * (x - 1) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have harg_lo : Real.pi * (k : ℝ) / 15 ≤ 2 * Real.pi * (x - 1) := by
    nlinarith [Real.pi_pos]
  have harg_hi : 2 * Real.pi * (x - 1) ≤ Real.pi := by
    have hk1 : (k : ℝ) + 1 ≤ 12 := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have hcos_mono : Real.cos (2 * Real.pi * x) ≤ Real.cos (Real.pi * (k : ℝ) / 15) := by
    rw [hcos_shift]
    exact Real.antitoneOn_cos ⟨by positivity, harg_lo.trans harg_hi⟩
      ⟨(by positivity : (0 : ℝ) ≤ Real.pi * (k : ℝ) / 15).trans harg_lo, harg_hi⟩ harg_lo
  have hxv : x ^ 2 ≤ (1 + ((k : ℝ) + 1) / 30) ^ 2 := by
    have hx_pos : 0 ≤ x := by linarith
    nlinarith
  have hphi_ge : 10 / 3 - 2 * (1 + ((k : ℝ) + 1) / 30) ^ 2 -
      (9 / 10) * Real.cos (Real.pi * (k : ℝ) / 15) ≤ evenDualWeight x := by
    unfold evenDualWeight; linarith
  have hpoly : 0 ≤ 10 / 3 - 2 * (1 + ((k : ℝ) + 1) / 30) ^ 2 -
      (9 / 10) * Real.cos (Real.pi * (k : ℝ) / 15) := by
    by_cases hk2 : k ≤ 2
    · have hk2' : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      have hcos1 := Real.cos_le_one (Real.pi * (k : ℝ) / 15)
      nlinarith
    · by_cases hk7 : k ≤ 7
      · have hk7' : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
        set t : ℝ := Real.pi * (k : ℝ) / 30
        set t₀ : ℝ := 3.1415 * (k : ℝ) / 30
        have ht₀_nonneg : 0 ≤ t₀ := by positivity
        have ht₀_le : t₀ ≤ t := by dsimp [t₀, t]; nlinarith
        have ht_le_one : t ≤ 1 := by dsimp [t]; nlinarith
        have hsin_lb : t₀ - t₀ ^ 3 / 6 ≤ Real.sin t :=
          sin_ge_sub_cube_mono ht₀_nonneg ht₀_le ht_le_one
        have hsin_nonneg : 0 ≤ t₀ - t₀ ^ 3 / 6 := by
          have : t₀ ≤ 1 := ht₀_le.trans ht_le_one
          nlinarith [sq_nonneg t₀]
        have hcos_eq : Real.cos (Real.pi * (k : ℝ) / 15) = 1 - 2 * (Real.sin t) ^ 2 := by
          rw [show Real.pi * (k : ℝ) / 15 = 2 * t by dsimp [t]; ring, Real.cos_two_mul,
            ← Real.cos_sq_add_sin_sq t]; ring
        have hsin_sq : (t₀ - t₀ ^ 3 / 6) ^ 2 ≤ (Real.sin t) ^ 2 := by nlinarith
        have hcos_ub : Real.cos (Real.pi * (k : ℝ) / 15) ≤ 1 - 2 * (t₀ - t₀ ^ 3 / 6) ^ 2 := by
          linarith
        have hnum : 0 ≤ 10 / 3 - 2 * (1 + ((k : ℝ) + 1) / 30) ^ 2 -
            (9 / 10) * (1 - 2 * (t₀ - t₀ ^ 3 / 6) ^ 2) := by
          dsimp [t₀]; interval_cases k <;> norm_num
        linarith
      · have hk8 : 8 ≤ k := by omega
        have hk8' : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
        set z : ℝ := Real.pi * (2 * (k : ℝ) - 15) / 30
        set z₀ : ℝ := 3.1415 * (2 * (k : ℝ) - 15) / 30
        have hz₀_nonneg : 0 ≤ z₀ := by dsimp [z₀]; nlinarith
        have hz₀_le : z₀ ≤ z := by dsimp [z₀, z]; nlinarith
        have hk11' : (k : ℝ) ≤ 11 := by exact_mod_cast (by omega : k ≤ 11)
        have hz_le_one : z ≤ 1 := by dsimp [z]; nlinarith
        have hsin_lb : z₀ - z₀ ^ 3 / 6 ≤ Real.sin z :=
          sin_ge_sub_cube_mono hz₀_nonneg hz₀_le hz_le_one
        have hcos_eq : Real.cos (Real.pi * (k : ℝ) / 15) = -Real.sin z := by
          rw [show Real.pi * (k : ℝ) / 15 = z + Real.pi / 2 by dsimp [z]; ring,
            Real.cos_add_pi_div_two]
        have hnum : 0 ≤ 10 / 3 - 2 * (1 + ((k : ℝ) + 1) / 30) ^ 2 +
            (9 / 10) * (z₀ - z₀ ^ 3 / 6) := by
          dsimp [z₀]; interval_cases k <;> norm_num
        linarith
  exact hpoly.trans hphi_ge

private lemma evenDualWeight_nonneg_of_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (7 / 5)) :
    0 ≤ evenDualWeight x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact evenDualWeight_nonneg_of_le_one hx.1 hx1
  · let k : ℕ := min 11 (Nat.floor (30 * (x - 1)))
    have hk : k < 12 := lt_of_le_of_lt (min_le_left _ _) (by decide)
    have hfl_ge : (Nat.floor (30 * (x - 1)) : ℝ) ≤ 30 * (x - 1) :=
      Nat.floor_le (by linarith)
    have hk_le : (k : ℝ) ≤ 30 * (x - 1) := by
      exact_mod_cast (Nat.cast_le (α := ℝ)).mpr (min_le_right 11 _) |>.trans hfl_ge
    have hk1_ge : 30 * (x - 1) ≤ (k : ℝ) + 1 := by
      rcases le_or_gt (Nat.floor (30 * (x - 1))) 11 with h11 | h11
      · have hk_eq : k = Nat.floor (30 * (x - 1)) := min_eq_right h11
        rw [hk_eq]
        exact (Nat.lt_floor_add_one (30 * (x - 1))).le
      · have hk_eq : k = 11 := min_eq_left (by omega)
        rw [hk_eq]; norm_num; linarith [hx.2]
    exact evenDualWeight_nonneg_subinterval k hk (by linarith) (by linarith)

private lemma sin_fourteen_pi_div_five_ge : (29 / 50 : ℝ) ≤ Real.sin (14 * Real.pi / 5) := by
  have heq : Real.sin (14 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
    rw [show 14 * Real.pi / 5 = (Real.pi - Real.pi / 5) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_sub]
  rw [heq]
  have hpi_gt : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hmono := sin_ge_sub_cube_mono (a := 3.1415 / 5) (b := Real.pi / 5)
    (by norm_num) (by linarith) (by linarith)
  linarith [show (29 / 50 : ℝ) ≤ 3.1415 / 5 - (3.1415 / 5) ^ 3 / 6 by norm_num]

private lemma integral_evenDualWeight_zero_seven_fifths_le :
    ∫ x in (0 : ℝ)..(7 / 5), evenDualWeight x ≤
      1064 / 375 - (9 / 10) * (29 / 50) / (2 * 3.1416) := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ 10 / 3 - 2 * x ^ 2) volume 0 (7 / 5) :=
    (continuous_const.sub (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x : ℝ ↦ (9 / 10) * Real.cos (2 * Real.pi * x))
      volume 0 (7 / 5) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hpoly : ∫ x in (0 : ℝ)..(7 / 5), (10 / 3 - 2 * x ^ 2 : ℝ) = 1064 / 375 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable _ _ |>.const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
      smul_eq_mul]
    norm_num
  have hcos : ∫ x in (0 : ℝ)..(7 / 5), Real.cos (2 * Real.pi * x) =
      Real.sin (14 * Real.pi / 5) / (2 * Real.pi) := by
    have h2pi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
    rw [intervalIntegral.integral_comp_mul_left Real.cos h2pi, integral_cos, smul_eq_mul]
    simp only [mul_zero, Real.sin_zero, sub_zero,
      show 2 * Real.pi * (7 / 5 : ℝ) = 14 * Real.pi / 5 by ring]
    ring
  have hsplit : ∫ x in (0 : ℝ)..(7 / 5), evenDualWeight x =
      (∫ x in (0 : ℝ)..(7 / 5), (10 / 3 - 2 * x ^ 2 : ℝ)) -
        (9 / 10 : ℝ) * ∫ x in (0 : ℝ)..(7 / 5), Real.cos (2 * Real.pi * x) := by
    unfold evenDualWeight
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
  rw [hsplit, hpoly, hcos]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsin_lb := sin_fourteen_pi_div_five_ge
  have hfrac : (29 / 50 : ℝ) / (2 * 3.1416) ≤ Real.sin (14 * Real.pi / 5) / (2 * Real.pi) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

/-- Unconditional lower bound `(9 / 25 : ℝ) ≤ overlapSupNorm f` (`0.36`) for every admissible
density `f` whose overlap function `M` is even. -/
theorem nine_div_twenty_five_le_overlapSupNorm_of_even {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    (heven : ∀ x, overlapFunction f (-x) = overlapFunction f x) :
    (9 / 25 : ℝ) ≤ overlapSupNorm f := by
  set M := overlapFunction f
  set Ω := overlapSupNorm f
  have hMcont : Continuous M := continuous_overlapFunction hf
  have hMint (a b : ℝ) : IntervalIntegrable M volume a b :=
    intervalIntegrable_overlapFunction hf a b
  have hM0 (x : ℝ) : 0 ≤ M x := overlapFunction_nonneg hf x
  have hMΩ (x : ℝ) : M x ≤ Ω := overlapFunction_le_overlapSupNorm_univ hf x
  have hΩ0 : 0 ≤ Ω := overlapSupNorm_nonneg hf
  have h1 : ∫ x in (0 : ℝ)..2, M x = 1 / 2 := by
    rw [integral_zero_two_of_even hMcont heven, integral_overlapFunction_eq_one hf]; norm_num
  have h2 : ∫ x in (0 : ℝ)..2, x ^ 2 * M x = 1 / 3 := by
    rw [integral_zero_two_of_even (g := fun x ↦ x ^ 2 * M x) ((continuous_pow 2).mul hMcont)
        (fun x ↦ by simp [heven x]),
      integral_sq_mul_overlapFunction hf, meanOverlap_eq_zero_of_even heven]
    norm_num
  have h3 : ∫ x in (0 : ℝ)..2, Real.cos (2 * Real.pi * x) * M x ≤ 0 := by
    rw [integral_zero_two_of_even (g := fun x ↦ Real.cos (2 * Real.pi * x) * M x)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hMcont)
      (fun x ↦ by simp [heven x])]
    have hnonpos := integral_cos_pi_mul_overlapFunction_nonpos hf (k := 2) (by decide)
    have hcongr : ∫ x in (-2 : ℝ)..2, Real.cos (Real.pi * (2 : ℕ) * x) * M x =
        ∫ x in (-2 : ℝ)..2, Real.cos (2 * Real.pi * x) * M x :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [show Real.pi * ((2 : ℕ) : ℝ) * x = 2 * Real.pi * x by push_cast; ring]
    rw [hcongr] at hnonpos; linarith
  have hI_lb : 1 ≤ ∫ x in (0 : ℝ)..2, evenDualWeight x * M x := by
    have ha : IntervalIntegrable (fun x ↦ (10 / 3 : ℝ) * M x) volume 0 2 :=
      (hMint 0 2).const_mul _
    have hb : IntervalIntegrable (fun x ↦ (2 * x ^ 2) * M x) volume 0 2 :=
      ((continuous_const.mul (continuous_pow 2)).mul hMcont).intervalIntegrable 0 2
    have hc : IntervalIntegrable (fun x ↦ ((9 / 10) * Real.cos (2 * Real.pi * x)) * M x)
        volume 0 2 :=
      ((continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).mul hMcont).intervalIntegrable 0 2
    have hdecomp : ∫ x in (0 : ℝ)..2, evenDualWeight x * M x =
        (10 / 3 : ℝ) * (∫ x in (0 : ℝ)..2, M x) - 2 * (∫ x in (0 : ℝ)..2, x ^ 2 * M x) -
          (9 / 10 : ℝ) * (∫ x in (0 : ℝ)..2, Real.cos (2 * Real.pi * x) * M x) := by
      have hsub1 : (fun x ↦ evenDualWeight x * M x) =
          fun x ↦ ((10 / 3 : ℝ) * M x - (2 * x ^ 2) * M x) -
            ((9 / 10 : ℝ) * Real.cos (2 * Real.pi * x)) * M x := by
        ext x; unfold evenDualWeight; ring
      rw [hsub1, intervalIntegral.integral_sub (ha.sub hb) hc, intervalIntegral.integral_sub ha hb,
        intervalIntegral.integral_const_mul,
        show (fun x ↦ (2 * x ^ 2) * M x) = fun x ↦ 2 * (x ^ 2 * M x) by ext x; ring,
        intervalIntegral.integral_const_mul,
        show (fun x ↦ ((9 / 10 : ℝ) * Real.cos (2 * Real.pi * x)) * M x) =
          fun x ↦ (9 / 10 : ℝ) * (Real.cos (2 * Real.pi * x) * M x) by ext x; ring,
        intervalIntegral.integral_const_mul]
    rw [hdecomp, h1, h2]; linarith
  have hphiM : Continuous fun x ↦ evenDualWeight x * M x := continuous_evenDualWeight.mul hMcont
  have hsplit1 : ∫ x in (0 : ℝ)..2, evenDualWeight x * M x =
      (∫ x in (0 : ℝ)..(7 / 5), evenDualWeight x * M x) +
        (∫ x in (7 / 5 : ℝ)..(73 / 50), evenDualWeight x * M x) +
        (∫ x in (73 / 50 : ℝ)..2, evenDualWeight x * M x) := by
    rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals
        (hphiM.intervalIntegrable _ _) (hphiM.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
        (hphiM.intervalIntegrable _ _) (hphiM.intervalIntegrable _ _)]
  have hpart1 : ∫ x in (0 : ℝ)..(7 / 5), evenDualWeight x * M x ≤
      Ω * ∫ x in (0 : ℝ)..(7 / 5), evenDualWeight x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hphiM.intervalIntegrable _ _)
      ((continuous_evenDualWeight.const_mul Ω).intervalIntegrable _ _) fun x hx ↦ ?_
    rw [mul_comm Ω]
    exact mul_le_mul_of_nonneg_left (hMΩ x) (evenDualWeight_nonneg_of_Icc hx)
  have hpart2 : ∫ x in (7 / 5 : ℝ)..(73 / 50), evenDualWeight x * M x ≤ Ω * (47 / 2500) := by
    have hle := intervalIntegral.integral_mono_on (a := 7 / 5) (b := 73 / 50) (by norm_num)
      (hphiM.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ Ω * (47 / 150)) volume _ _)
      fun x hx ↦ by
        have hphi_ub : evenDualWeight x ≤ 47 / 150 := by
          unfold evenDualWeight
          have hcos := Real.neg_one_le_cos (2 * Real.pi * x)
          nlinarith [hx.1]
        have h1 : evenDualWeight x * M x ≤ (47 / 150) * M x :=
          mul_le_mul_of_nonneg_right hphi_ub (hM0 x)
        have h2 : (47 / 150) * M x ≤ (47 / 150) * Ω :=
          mul_le_mul_of_nonneg_left (hMΩ x) (by norm_num)
        linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  have hpart3 : ∫ x in (73 / 50 : ℝ)..2, evenDualWeight x * M x ≤ 0 := by
    have hle := intervalIntegral.integral_mono_on (a := 73 / 50) (b := 2) (by norm_num)
      (hphiM.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume _ _)
      fun x hx ↦ by
        have hphi_neg : evenDualWeight x ≤ 0 := by
          unfold evenDualWeight
          have hcos := Real.neg_one_le_cos (2 * Real.pi * x)
          nlinarith [hx.1]
        exact mul_nonpos_of_nonpos_of_nonneg hphi_neg (hM0 x)
    simpa only [intervalIntegral.integral_zero] using hle
  have htot : 1 ≤ Ω * ((1064 / 375 - (9 / 10) * (29 / 50) / (2 * 3.1416)) + 47 / 2500) := by
    have hint_ub := mul_le_mul_of_nonneg_left integral_evenDualWeight_zero_seven_fifths_le hΩ0
    linarith
  have hcoef : (1064 / 375 - (9 / 10) * (29 / 50) / (2 * 3.1416)) + 47 / 2500 ≤ (25 / 9 : ℝ) := by
    norm_num
  have hfinal : 1 ≤ Ω * (25 / 9 : ℝ) := htot.trans (mul_le_mul_of_nonneg_left hcoef hΩ0)
  linarith

/-! ### Section 5 full convex program carriers, feasibility, and repaired Proposition 9 -/

/-- Variable assignment `(Ω, w, v, c, d, ε, δ)` for the Section 5 full convex program.
Here `w j, v j` are indexed by `1 ≤ j ≤ N`, `c k, d k` by `1 ≤ k ≤ T`, and `eps m, delta m`
correspond to `ε_{2m - 1}, δ_{2m - 1}` for `1 ≤ m ≤ R`. -/
@[ext]
structure FullConvexPoint (N T R : ℕ) where
  /-- Objective upper-bound scalar `Ω`. -/
  omega : ℝ
  /-- Positive subinterval average variables `w_j` (`1 ≤ j ≤ N`). -/
  w : ℕ → ℝ
  /-- Negative subinterval average variables `v_j` (`1 ≤ j ≤ N`). -/
  v : ℕ → ℝ
  /-- Truncated cosine Fourier variables `c_k` (`1 ≤ k ≤ T`). -/
  c : ℕ → ℝ
  /-- Truncated sine Fourier variables `d_k` (`1 ≤ k ≤ T`). -/
  d : ℕ → ℝ
  /-- Odd-frequency cosine truncation error variables `ε_{2m - 1}` (`1 ≤ m ≤ R`). -/
  eps : ℕ → ℝ
  /-- Odd-frequency sine truncation error variables `δ_{2m - 1}` (`1 ≤ m ≤ R`). -/
  delta : ℕ → ℝ

/-- Homogeneous part `a_m^*` of `fullConvexA`, omitting the constant `sin(π m / 2) / (m π)`
shift (so `(a_m^*, b_m)` depends linearly on `(c, d, ε, δ)`). -/
noncomputable def fullConvexAStar {N R : ℕ} (T : ℕ) (p : FullConvexPoint N T R) (m : ℕ) : ℝ :=
  if Even m then (1 / 2 : ℝ) * p.c (m / 2)
  else p.eps ((m + 1) / 2) +
    (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
      ∑ k ∈ Finset.Icc 1 T, ((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * p.c k

/-- Definitional unfolding of `fullConvexAStar T p`. -/
theorem fullConvexAStar_def {N R : ℕ} (T : ℕ) (p : FullConvexPoint N T R) :
    fullConvexAStar T p = fun m : ℕ ↦
      if Even m then (1 / 2 : ℝ) * p.c (m / 2)
      else p.eps ((m + 1) / 2) +
        (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
          ∑ k ∈ Finset.Icc 1 T, ((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * p.c k := by
  rfl

/-- Pointwise evaluation of `fullConvexAStar T p m`. -/
@[simp]
theorem fullConvexAStar_apply {N R : ℕ} (T : ℕ) (p : FullConvexPoint N T R) (m : ℕ) :
    fullConvexAStar T p m =
      if Even m then (1 / 2 : ℝ) * p.c (m / 2)
      else p.eps ((m + 1) / 2) +
        (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
          ∑ k ∈ Finset.Icc 1 T, ((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * p.c k := by
  rfl

/-- Full affine expression `a_m` in the Section 5 convex program (`1 ≤ m ≤ 2 R`). -/
noncomputable def fullConvexA {N R : ℕ} (T : ℕ) (p : FullConvexPoint N T R) (m : ℕ) : ℝ :=
  if Even m then (1 / 2 : ℝ) * p.c (m / 2)
  else p.eps ((m + 1) / 2) +
    (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
      (1 / (2 * (m : ℝ) ^ 2) +
        ∑ k ∈ Finset.Icc 1 T, ((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * p.c k)

/-- Definitional unfolding of `fullConvexA T p`. -/
theorem fullConvexA_def {N R : ℕ} (T : ℕ) (p : FullConvexPoint N T R) :
    fullConvexA T p = fun m : ℕ ↦
      if Even m then (1 / 2 : ℝ) * p.c (m / 2)
      else p.eps ((m + 1) / 2) +
        (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
          (1 / (2 * (m : ℝ) ^ 2) +
            ∑ k ∈ Finset.Icc 1 T, ((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * p.c k) := by
  rfl

/-- Pointwise evaluation of `fullConvexA T p m`. -/
@[simp]
theorem fullConvexA_apply {N R : ℕ} (T : ℕ) (p : FullConvexPoint N T R) (m : ℕ) :
    fullConvexA T p m =
      if Even m then (1 / 2 : ℝ) * p.c (m / 2)
      else p.eps ((m + 1) / 2) +
        (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
          (1 / (2 * (m : ℝ) ^ 2) +
            ∑ k ∈ Finset.Icc 1 T, ((-1 : ℝ) ^ k / ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * p.c k) := by
  rfl

/-- Full linear expression `b_m` in the Section 5 convex program (`1 ≤ m ≤ 2 R`). -/
noncomputable def fullConvexB {N R : ℕ} (T : ℕ) (p : FullConvexPoint N T R) (m : ℕ) : ℝ :=
  if Even m then (1 / 2 : ℝ) * p.d (m / 2)
  else p.delta ((m + 1) / 2) +
    (4 / Real.pi) *
      ∑ k ∈ Finset.Icc 1 T,
        (((k : ℝ) * (-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2)) /
          ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * p.d k

/-- Definitional unfolding of `fullConvexB T p`. -/
theorem fullConvexB_def {N R : ℕ} (T : ℕ) (p : FullConvexPoint N T R) :
    fullConvexB T p = fun m : ℕ ↦
      if Even m then (1 / 2 : ℝ) * p.d (m / 2)
      else p.delta ((m + 1) / 2) +
        (4 / Real.pi) *
          ∑ k ∈ Finset.Icc 1 T,
            (((k : ℝ) * (-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2)) /
              ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * p.d k := by
  rfl

/-- Pointwise evaluation of `fullConvexB T p m`. -/
@[simp]
theorem fullConvexB_apply {N R : ℕ} (T : ℕ) (p : FullConvexPoint N T R) (m : ℕ) :
    fullConvexB T p m =
      if Even m then (1 / 2 : ℝ) * p.d (m / 2)
      else p.delta ((m + 1) / 2) +
        (4 / Real.pi) *
          ∑ k ∈ Finset.Icc 1 T,
            (((k : ℝ) * (-1 : ℝ) ^ k * Real.sin (Real.pi * (m : ℝ) / 2)) /
              ((m : ℝ) ^ 2 - 4 * (k : ℝ) ^ 2)) * p.d k := by
  rfl

/-- Affine shift relation `a_m = a_m^* + sin(π m / 2) / (m π)` for all `1 ≤ m` (even and odd). -/
theorem fullConvexA_eq_fullConvexAStar_add {N T R : ℕ} (p : FullConvexPoint N T R)
    {m : ℕ} (hm : 1 ≤ m) :
    fullConvexA T p m =
      fullConvexAStar T p m + Real.sin (Real.pi * (m : ℝ) / 2) / ((m : ℝ) * Real.pi) := by
  rw [fullConvexA_apply, fullConvexAStar_apply]
  by_cases heven : Even m
  · simp only [heven, ↓reduceIte]
    obtain ⟨r, rfl⟩ := heven
    rw [show Real.pi * ((r + r : ℕ) : ℝ) / 2 = (r : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi, zero_div, add_zero]
  · simp only [heven, ↓reduceIte]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hterm : (2 * (m : ℝ) * Real.sin (Real.pi * (m : ℝ) / 2) / Real.pi) *
        (1 / (2 * (m : ℝ) ^ 2)) =
        Real.sin (Real.pi * (m : ℝ) / 2) / ((m : ℝ) * Real.pi) := by
      field_simp [hm0, hpi]
    rw [mul_add, hterm]; ring

/-- Literal Section 5 feasibility predicate (`\eqref{fullbound}`–`\eqref{fullA1}` verbatim from the
source text, retaining `-(8 / (m π))` in `\eqref{fullsinep}`–`\eqref{fullsinem}` and `m` in
`\eqref{fullep}`–`\eqref{fulldel}`). -/
def IsLiteralFullConvexFeasible (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (p : FullConvexPoint N T R) : Prop :=
  (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ p.w j ≤ p.omega ∧ 0 ≤ p.v j ∧ p.v j ≤ p.omega) ∧
    p.omega ≤ 1 ∧
    stepLen N * ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) = 1 ∧
    h₁ ≤ (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) ∧
    (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
      2 / 3 + h₂ ^ 2 / 2 ∧
    (∀ m ∈ Finset.Icc 1 (2 * R),
      (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j m * (p.w j + p.v j) ≤
        (4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) * fullConvexA T p m -
          2 * ((fullConvexA T p m) ^ 2 + (fullConvexB T p m) ^ 2)) ∧
    (∀ m ∈ Finset.Icc 1 (2 * R),
      (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
          (lipschitzSinLower N j m * p.w j - lipschitzSinUpper N j m * p.v j) ≤
        -(8 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) * fullConvexB T p m) ∧
    (∀ m ∈ Finset.Icc 1 (2 * R),
      -(8 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) * fullConvexB T p m ≤
        (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
          (lipschitzSinUpper N j m * p.w j - lipschitzSinLower N j m * p.v j)) ∧
    (∀ m ∈ Finset.Icc 1 R,
      |p.eps m| ≤ (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
        (2 * (m : ℝ) / (Real.pi * Real.sqrt (6 * (T : ℝ) ^ 3)))) ∧
    (∀ m ∈ Finset.Icc 1 R,
      |p.delta m| ≤ (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
        (4 / (Real.pi * Real.sqrt (2 * (T : ℝ))))) ∧
    (∀ k ∈ Finset.Icc 1 T, |p.c k| ≤ 2 / Real.pi ∧ |p.d k| ≤ 2 / Real.pi) ∧
    ∑ k ∈ Finset.Icc 1 T, ((p.c k) ^ 2 + (p.d k) ^ 2) ≤ 1 / 2 ∧
    (p₁ ≤ p.c 1 ∧ p.c 1 ≤ p₂ ∧ q₁ ≤ p.d 1 ∧ p.d 1 ≤ q₂) ∧
    -(1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2)) ≤
      (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosUpper N j 2 * (p.w j + p.v j)

/-- Definitional unfolding of `IsLiteralFullConvexFeasible`. -/
theorem isLiteralFullConvexFeasible_def (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (p : FullConvexPoint N T R) :
    IsLiteralFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p ↔
      (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ p.w j ≤ p.omega ∧ 0 ≤ p.v j ∧ p.v j ≤ p.omega) ∧
        p.omega ≤ 1 ∧
        stepLen N * ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) = 1 ∧
        h₁ ≤ (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N,
          ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) ∧
        (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
          2 / 3 + h₂ ^ 2 / 2 ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j m * (p.w j + p.v j) ≤
            (4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) * fullConvexA T p m -
              2 * ((fullConvexA T p m) ^ 2 + (fullConvexB T p m) ^ 2)) ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
              (lipschitzSinLower N j m * p.w j - lipschitzSinUpper N j m * p.v j) ≤
            -(8 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) *
              fullConvexB T p m) ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          -(8 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) * fullConvexB T p m ≤
            (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
              (lipschitzSinUpper N j m * p.w j - lipschitzSinLower N j m * p.v j)) ∧
        (∀ m ∈ Finset.Icc 1 R,
          |p.eps m| ≤ (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
            (2 * (m : ℝ) / (Real.pi * Real.sqrt (6 * (T : ℝ) ^ 3)))) ∧
        (∀ m ∈ Finset.Icc 1 R,
          |p.delta m| ≤ (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
            (4 / (Real.pi * Real.sqrt (2 * (T : ℝ))))) ∧
        (∀ k ∈ Finset.Icc 1 T, |p.c k| ≤ 2 / Real.pi ∧ |p.d k| ≤ 2 / Real.pi) ∧
        ∑ k ∈ Finset.Icc 1 T, ((p.c k) ^ 2 + (p.d k) ^ 2) ≤ 1 / 2 ∧
        (p₁ ≤ p.c 1 ∧ p.c 1 ≤ p₂ ∧ q₁ ≤ p.d 1 ∧ p.d 1 ≤ q₂) ∧
        -(1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2)) ≤
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosUpper N j 2 * (p.w j + p.v j) := by
  rfl

/-- Simp characterization of `IsLiteralFullConvexFeasible`. -/
@[simp, grind =]
theorem isLiteralFullConvexFeasible_iff (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (p : FullConvexPoint N T R) :
    IsLiteralFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p ↔
      (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ p.w j ≤ p.omega ∧ 0 ≤ p.v j ∧ p.v j ≤ p.omega) ∧
        p.omega ≤ 1 ∧
        stepLen N * ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) = 1 ∧
        h₁ ≤ (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N,
          ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) ∧
        (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
          2 / 3 + h₂ ^ 2 / 2 ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j m * (p.w j + p.v j) ≤
            (4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) * fullConvexA T p m -
              2 * ((fullConvexA T p m) ^ 2 + (fullConvexB T p m) ^ 2)) ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
              (lipschitzSinLower N j m * p.w j - lipschitzSinUpper N j m * p.v j) ≤
            -(8 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) *
              fullConvexB T p m) ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          -(8 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) * fullConvexB T p m ≤
            (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
              (lipschitzSinUpper N j m * p.w j - lipschitzSinLower N j m * p.v j)) ∧
        (∀ m ∈ Finset.Icc 1 R,
          |p.eps m| ≤ (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
            (2 * (m : ℝ) / (Real.pi * Real.sqrt (6 * (T : ℝ) ^ 3)))) ∧
        (∀ m ∈ Finset.Icc 1 R,
          |p.delta m| ≤ (1 / (4 - (m : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
            (4 / (Real.pi * Real.sqrt (2 * (T : ℝ))))) ∧
        (∀ k ∈ Finset.Icc 1 T, |p.c k| ≤ 2 / Real.pi ∧ |p.d k| ≤ 2 / Real.pi) ∧
        ∑ k ∈ Finset.Icc 1 T, ((p.c k) ^ 2 + (p.d k) ^ 2) ≤ 1 / 2 ∧
        (p₁ ≤ p.c 1 ∧ p.c 1 ≤ p₂ ∧ q₁ ≤ p.d 1 ∧ p.d 1 ≤ q₂) ∧
        -(1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2)) ≤
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosUpper N j 2 * (p.w j + p.v j) := by
  rfl

/-- Repaired Section 5 feasibility predicate using `-(4 / (m π)) sin(m π / 2) b_m` in the sine
Fourier constraints and odd frequency `2 m - 1` in the tail-error bounds. -/
def IsFullConvexFeasible (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (p : FullConvexPoint N T R) : Prop :=
  (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ p.w j ≤ p.omega ∧ 0 ≤ p.v j ∧ p.v j ≤ p.omega) ∧
    p.omega ≤ 1 ∧
    stepLen N * ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) = 1 ∧
    h₁ ≤ (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) ∧
    (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
      2 / 3 + h₂ ^ 2 / 2 ∧
    (∀ m ∈ Finset.Icc 1 (2 * R),
      (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j m * (p.w j + p.v j) ≤
        (4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) * fullConvexA T p m -
          2 * ((fullConvexA T p m) ^ 2 + (fullConvexB T p m) ^ 2)) ∧
    (∀ m ∈ Finset.Icc 1 (2 * R),
      (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
          (lipschitzSinLower N j m * p.w j - lipschitzSinUpper N j m * p.v j) ≤
        -(4 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) * fullConvexB T p m) ∧
    (∀ m ∈ Finset.Icc 1 (2 * R),
      -(4 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) * fullConvexB T p m ≤
        (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
          (lipschitzSinUpper N j m * p.w j - lipschitzSinLower N j m * p.v j)) ∧
    (∀ m ∈ Finset.Icc 1 R,
      |p.eps m| ≤ (1 / (4 - ((2 * m - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
        (2 * ((2 * m - 1 : ℕ) : ℝ) / (Real.pi * Real.sqrt (6 * (T : ℝ) ^ 3)))) ∧
    (∀ m ∈ Finset.Icc 1 R,
      |p.delta m| ≤ (1 / (4 - ((2 * m - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
        (4 / (Real.pi * Real.sqrt (2 * (T : ℝ))))) ∧
    (∀ k ∈ Finset.Icc 1 T, |p.c k| ≤ 2 / Real.pi ∧ |p.d k| ≤ 2 / Real.pi) ∧
    ∑ k ∈ Finset.Icc 1 T, ((p.c k) ^ 2 + (p.d k) ^ 2) ≤ 1 / 2 ∧
    (p₁ ≤ p.c 1 ∧ p.c 1 ≤ p₂ ∧ q₁ ≤ p.d 1 ∧ p.d 1 ≤ q₂) ∧
    -(1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2)) ≤
      (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosUpper N j 2 * (p.w j + p.v j)

/-- Definitional unfolding of `IsFullConvexFeasible`. -/
theorem isFullConvexFeasible_def (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (p : FullConvexPoint N T R) :
    IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p ↔
      (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ p.w j ≤ p.omega ∧ 0 ≤ p.v j ∧ p.v j ≤ p.omega) ∧
        p.omega ≤ 1 ∧
        stepLen N * ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) = 1 ∧
        h₁ ≤ (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N,
          ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) ∧
        (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
          2 / 3 + h₂ ^ 2 / 2 ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j m * (p.w j + p.v j) ≤
            (4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) * fullConvexA T p m -
              2 * ((fullConvexA T p m) ^ 2 + (fullConvexB T p m) ^ 2)) ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
              (lipschitzSinLower N j m * p.w j - lipschitzSinUpper N j m * p.v j) ≤
            -(4 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) *
              fullConvexB T p m) ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          -(4 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) * fullConvexB T p m ≤
            (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
              (lipschitzSinUpper N j m * p.w j - lipschitzSinLower N j m * p.v j)) ∧
        (∀ m ∈ Finset.Icc 1 R,
          |p.eps m| ≤ (1 / (4 - ((2 * m - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
            (2 * ((2 * m - 1 : ℕ) : ℝ) / (Real.pi * Real.sqrt (6 * (T : ℝ) ^ 3)))) ∧
        (∀ m ∈ Finset.Icc 1 R,
          |p.delta m| ≤ (1 / (4 - ((2 * m - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
            (4 / (Real.pi * Real.sqrt (2 * (T : ℝ))))) ∧
        (∀ k ∈ Finset.Icc 1 T, |p.c k| ≤ 2 / Real.pi ∧ |p.d k| ≤ 2 / Real.pi) ∧
        ∑ k ∈ Finset.Icc 1 T, ((p.c k) ^ 2 + (p.d k) ^ 2) ≤ 1 / 2 ∧
        (p₁ ≤ p.c 1 ∧ p.c 1 ≤ p₂ ∧ q₁ ≤ p.d 1 ∧ p.d 1 ≤ q₂) ∧
        -(1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2)) ≤
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosUpper N j 2 * (p.w j + p.v j) := by
  rfl

/-- Simp characterization of `IsFullConvexFeasible`. -/
@[simp, grind =]
theorem isFullConvexFeasible_iff (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ)
    (p : FullConvexPoint N T R) :
    IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p ↔
      (∀ j ∈ Finset.Icc 1 N, 0 ≤ p.w j ∧ p.w j ≤ p.omega ∧ 0 ≤ p.v j ∧ p.v j ≤ p.omega) ∧
        p.omega ≤ 1 ∧
        stepLen N * ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) = 1 ∧
        h₁ ≤ (stepLen N) ^ 2 * ∑ j ∈ Finset.Icc 1 N,
          ((j : ℝ) * p.w j - ((j : ℝ) - 1) * p.v j) ∧
        (stepLen N) ^ 3 * ∑ j ∈ Finset.Icc 1 N, ((j : ℝ) - 1) ^ 2 * (p.w j + p.v j) ≤
          2 / 3 + h₂ ^ 2 / 2 ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosLower N j m * (p.w j + p.v j) ≤
            (4 * Real.sin ((m : ℝ) * Real.pi / 2) / ((m : ℝ) * Real.pi)) * fullConvexA T p m -
              2 * ((fullConvexA T p m) ^ 2 + (fullConvexB T p m) ^ 2)) ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
              (lipschitzSinLower N j m * p.w j - lipschitzSinUpper N j m * p.v j) ≤
            -(4 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) *
              fullConvexB T p m) ∧
        (∀ m ∈ Finset.Icc 1 (2 * R),
          -(4 / ((m : ℝ) * Real.pi)) * Real.sin ((m : ℝ) * Real.pi / 2) * fullConvexB T p m ≤
            (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N,
              (lipschitzSinUpper N j m * p.w j - lipschitzSinLower N j m * p.v j)) ∧
        (∀ m ∈ Finset.Icc 1 R,
          |p.eps m| ≤ (1 / (4 - ((2 * m - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
            (2 * ((2 * m - 1 : ℕ) : ℝ) / (Real.pi * Real.sqrt (6 * (T : ℝ) ^ 3)))) ∧
        (∀ m ∈ Finset.Icc 1 R,
          |p.delta m| ≤ (1 / (4 - ((2 * m - 1 : ℕ) : ℝ) ^ 2 / (T : ℝ) ^ 2)) *
            (4 / (Real.pi * Real.sqrt (2 * (T : ℝ))))) ∧
        (∀ k ∈ Finset.Icc 1 T, |p.c k| ≤ 2 / Real.pi ∧ |p.d k| ≤ 2 / Real.pi) ∧
        ∑ k ∈ Finset.Icc 1 T, ((p.c k) ^ 2 + (p.d k) ^ 2) ≤ 1 / 2 ∧
        (p₁ ≤ p.c 1 ∧ p.c 1 ≤ p₂ ∧ q₁ ≤ p.d 1 ∧ p.d 1 ≤ q₂) ∧
        -(1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2)) ≤
          (stepLen N / 2) * ∑ j ∈ Finset.Icc 1 N, lipschitzCosUpper N j 2 * (p.w j + p.v j) := by
  rfl

/-- Optimal value `Ω*` of the repaired Section 5 full convex program. -/
noncomputable def fullConvexOpt (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) : ℝ :=
  sInf {ω : ℝ | ∃ p : FullConvexPoint N T R,
    IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p ∧ p.omega = ω}

/-- Definitional unfolding of `fullConvexOpt`. -/
theorem fullConvexOpt_def (N T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) :
    fullConvexOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ =
      sInf {ω : ℝ | ∃ p : FullConvexPoint N T R,
        IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p ∧ p.omega = ω} := by rfl

/-- Every feasible point `p` of the full convex program with `0 < N` satisfies `1 / 4 ≤ p.omega`. -/
theorem quarter_le_omega_of_isFullConvexFeasible {N T R : ℕ} (hN : 0 < N)
    {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ} {p : FullConvexPoint N T R}
    (hp : IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p) :
    (1 / 4 : ℝ) ≤ p.omega := by
  rw [isFullConvexFeasible_iff] at hp
  have hsum : ∑ j ∈ Finset.Icc 1 N, (p.w j + p.v j) ≤
      ∑ _ ∈ Finset.Icc 1 N, (2 * p.omega) :=
    Finset.sum_le_sum fun j hj ↦ by linarith [(hp.1 j hj).2.1, (hp.1 j hj).2.2.2]
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  have hmass := hp.2.2.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLpos : 0 < stepLen N := stepLen_pos hN
  have hmul : 1 ≤ stepLen N * ((N : ℝ) * (2 * p.omega)) :=
    hmass.symm.le.trans (mul_le_mul_of_nonneg_left hsum hLpos.le)
  rw [← mul_assoc, mul_comm (stepLen N) (N : ℝ), mul_stepLen_eq_two hN] at hmul; linarith

/-- For `0 < N`, the set of feasible objective values of the full convex program is bounded
below by `1 / 4`. -/
theorem bddBelow_fullConvexOpt_set {N : ℕ} (hN : 0 < N) (T R : ℕ) (h₁ h₂ p₁ p₂ q₁ q₂ : ℝ) :
    BddBelow {ω : ℝ | ∃ p : FullConvexPoint N T R,
      IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p ∧ p.omega = ω} :=
  ⟨1 / 4, by rintro _ ⟨p, hp, rfl⟩; exact quarter_le_omega_of_isFullConvexFeasible hN hp⟩

/-- For `0 < N`, `fullConvexOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ ≤ p.omega` for every feasible `p`. -/
theorem fullConvexOpt_le_omega_of_isFullConvexFeasible {N T R : ℕ} (hN : 0 < N)
    {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ} {p : FullConvexPoint N T R}
    (hp : IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p) :
    fullConvexOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ ≤ p.omega :=
  csInf_le (bddBelow_fullConvexOpt_set hN T R h₁ h₂ p₁ p₂ q₁ q₂) ⟨p, hp, rfl⟩

/-- For `0 < N` and a nonempty feasible set, `1 / 4 ≤ fullConvexOpt N T R h₁ h₂ p₁ p₂ q₁ q₂`. -/
theorem quarter_le_fullConvexOpt {N T R : ℕ} (hN : 0 < N) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hne : ∃ p : FullConvexPoint N T R, IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ p) :
    (1 / 4 : ℝ) ≤ fullConvexOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ := by
  obtain ⟨p₀, hp₀⟩ := hne
  rw [fullConvexOpt_def]
  refine le_csInf ⟨p₀.omega, p₀, hp₀, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact quarter_le_omega_of_isFullConvexFeasible hN hp

/-- Canonical Section 5 convex program point associated with an admissible density `f`. -/
noncomputable def admissibleToFullConvexPoint (f : ℝ → ℝ) (N T R : ℕ) :
    FullConvexPoint N T R where
  omega := overlapSupNorm f
  w := posIntervalAvg (overlapFunction f) N
  v := negIntervalAvg (overlapFunction f) N
  c := cosCoeff1 f
  d := sinCoeff1 f
  eps := fun m ↦ (2 * ((2 * m - 1 : ℕ) : ℝ) / Real.pi) *
    ∑' k : ℕ, ((-1 : ℝ) ^ (T + 1 + k) * Real.sin (Real.pi * ((2 * m - 1 : ℕ) : ℝ) / 2) /
      (((2 * m - 1 : ℕ) : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * cosCoeff1 f (T + 1 + k)
  delta := fun m ↦ (4 / Real.pi) *
    ∑' k : ℕ, (((T + 1 + k : ℕ) : ℝ) * (-1 : ℝ) ^ (T + 1 + k) *
      Real.sin (Real.pi * ((2 * m - 1 : ℕ) : ℝ) / 2) /
      (((2 * m - 1 : ℕ) : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) * sinCoeff1 f (T + 1 + k)

/-- Definitional unfolding of `admissibleToFullConvexPoint`. -/
theorem admissibleToFullConvexPoint_def (f : ℝ → ℝ) (N T R : ℕ) :
    admissibleToFullConvexPoint f N T R =
      { omega := overlapSupNorm f
        w := posIntervalAvg (overlapFunction f) N
        v := negIntervalAvg (overlapFunction f) N
        c := cosCoeff1 f
        d := sinCoeff1 f
        eps := fun m ↦ (2 * ((2 * m - 1 : ℕ) : ℝ) / Real.pi) *
          ∑' k : ℕ, ((-1 : ℝ) ^ (T + 1 + k) * Real.sin (Real.pi * ((2 * m - 1 : ℕ) : ℝ) / 2) /
            (((2 * m - 1 : ℕ) : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) *
              cosCoeff1 f (T + 1 + k)
        delta := fun m ↦ (4 / Real.pi) *
          ∑' k : ℕ, (((T + 1 + k : ℕ) : ℝ) * (-1 : ℝ) ^ (T + 1 + k) *
            Real.sin (Real.pi * ((2 * m - 1 : ℕ) : ℝ) / 2) /
            (((2 * m - 1 : ℕ) : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) *
              sinCoeff1 f (T + 1 + k) } := by
  rfl

@[simp] theorem admissibleToFullConvexPoint_omega (f : ℝ → ℝ) (N T R : ℕ) :
    (admissibleToFullConvexPoint f N T R).omega = overlapSupNorm f := by rfl

@[simp] theorem admissibleToFullConvexPoint_w (f : ℝ → ℝ) (N T R : ℕ) :
    (admissibleToFullConvexPoint f N T R).w = posIntervalAvg (overlapFunction f) N := by rfl

@[simp] theorem admissibleToFullConvexPoint_v (f : ℝ → ℝ) (N T R : ℕ) :
    (admissibleToFullConvexPoint f N T R).v = negIntervalAvg (overlapFunction f) N := by rfl

@[simp] theorem admissibleToFullConvexPoint_c (f : ℝ → ℝ) (N T R : ℕ) :
    (admissibleToFullConvexPoint f N T R).c = cosCoeff1 f := by rfl

@[simp] theorem admissibleToFullConvexPoint_d (f : ℝ → ℝ) (N T R : ℕ) :
    (admissibleToFullConvexPoint f N T R).d = sinCoeff1 f := by rfl

@[simp] theorem admissibleToFullConvexPoint_eps (f : ℝ → ℝ) (N T R m : ℕ) :
    (admissibleToFullConvexPoint f N T R).eps m = (2 * ((2 * m - 1 : ℕ) : ℝ) / Real.pi) *
      ∑' k : ℕ, ((-1 : ℝ) ^ (T + 1 + k) * Real.sin (Real.pi * ((2 * m - 1 : ℕ) : ℝ) / 2) /
        (((2 * m - 1 : ℕ) : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) *
          cosCoeff1 f (T + 1 + k) := by rfl

@[simp] theorem admissibleToFullConvexPoint_delta (f : ℝ → ℝ) (N T R m : ℕ) :
    (admissibleToFullConvexPoint f N T R).delta m = (4 / Real.pi) *
      ∑' k : ℕ, (((T + 1 + k : ℕ) : ℝ) * (-1 : ℝ) ^ (T + 1 + k) *
        Real.sin (Real.pi * ((2 * m - 1 : ℕ) : ℝ) / 2) /
        (((2 * m - 1 : ℕ) : ℝ) ^ 2 - 4 * ((T + 1 + k : ℕ) : ℝ) ^ 2)) *
          sinCoeff1 f (T + 1 + k) := by rfl

private lemma fullConvexA_admissible {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (N T R : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    fullConvexA T (admissibleToFullConvexPoint f N T R) m = cosCoeff2 (zeroExtendIcc f) m := by
  rw [fullConvexA_apply]
  by_cases hev : Even m
  · simp only [hev, ↓reduceIte]
    obtain ⟨r, rfl⟩ := hev
    rw [show (r + r) / 2 = r by omega, show r + r = 2 * r by omega]
    exact (cosCoeff2_zeroExtendIcc_two_mul f (by omega : 1 ≤ r)).symm
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    have hidx : 2 * ((m + 1) / 2) - 1 = m := by obtain ⟨r, rfl⟩ := hodd; omega
    simp only [hev, ↓reduceIte, admissibleToFullConvexPoint_eps,
      admissibleToFullConvexPoint_c, hidx]
    exact (cosCoeff2_zeroExtendIcc_odd_split hf hodd T).symm

private lemma fullConvexB_admissible {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) (N T R : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    fullConvexB T (admissibleToFullConvexPoint f N T R) m = sinCoeff2 (zeroExtendIcc f) m := by
  rw [fullConvexB_apply]
  by_cases hev : Even m
  · simp only [hev, ↓reduceIte]
    obtain ⟨r, rfl⟩ := hev
    rw [show (r + r) / 2 = r by omega, show r + r = 2 * r by omega]
    exact (sinCoeff2_zeroExtendIcc_two_mul f r).symm
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    have hidx : 2 * ((m + 1) / 2) - 1 = m := by obtain ⟨r, rfl⟩ := hodd; omega
    simp only [hev, ↓reduceIte, admissibleToFullConvexPoint_delta,
      admissibleToFullConvexPoint_d, hidx]
    exact (sinCoeff2_zeroExtendIcc_odd_split hf hodd T).symm

/-- Repaired Proposition 9: under `0 < N`, `1 ≤ R ≤ T`, and bounds
`0 ≤ h₁ ≤ E(M) ≤ h₂`, `0 ≤ p₁ ≤ c₁ ≤ p₂`, `q₁ ≤ d₁ ≤ q₂`, the canonical assignment
`admissibleToFullConvexPoint f N T R` is feasible for `IsFullConvexFeasible`. -/
theorem isFullConvexFeasible_of_admissible {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hh₁0 : 0 ≤ h₁) (hh₁ : h₁ ≤ meanOverlap (overlapFunction f))
    (hh₂ : meanOverlap (overlapFunction f) ≤ h₂) (hp₁0 : 0 ≤ p₁)
    (hp₁ : p₁ ≤ cosCoeff1 f 1) (hp₂ : cosCoeff1 f 1 ≤ p₂) (hq₁ : q₁ ≤ sinCoeff1 f 1)
    (hq₂ : sinCoeff1 f 1 ≤ q₂) :
    IsFullConvexFeasible N T R h₁ h₂ p₁ p₂ q₁ q₂ (admissibleToFullConvexPoint f N T R) := by
  rw [isFullConvexFeasible_iff]
  have hT1 : 1 ≤ T := hR.trans hRT
  refine ⟨fun j _ ↦ ⟨posIntervalAvg_overlapFunction_nonneg hf N j,
      posIntervalAvg_overlapFunction_le_overlapSupNorm hf N j,
      negIntervalAvg_overlapFunction_nonneg hf N j,
      negIntervalAvg_overlapFunction_le_overlapSupNorm hf N j⟩,
    overlapSupNorm_le_one hf, stepLen_mul_sum_pos_add_negIntervalAvg hf hN,
    (meanOverlap_interval_bounds hf hN hh₁ hh₂).1,
    (second_moment_interval_bounds_of_nonneg hf hN hh₁0 hh₁ hh₂).2, ?_, ?_, ?_, ?_, ?_,
    fun k hk ↦ ⟨abs_cosCoeff1_le_two_div_pi hf (Finset.mem_Icc.mp hk).1,
      abs_sinCoeff1_le_two_div_pi hf (Finset.mem_Icc.mp hk).1⟩,
    sum_cosCoeff1_sq_add_sinCoeff1_sq_le_half hf T, ⟨hp₁, hp₂, hq₁, hq₂⟩, ?_⟩
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hcos := (cosCoeff2_overlapFunction_interval_bounds hf hN
      (isIntervalCosBounds_lipschitz N (2 * R)) hm).1
    rwa [cosCoeff2_overlapFunction hf hm1, ← fullConvexA_admissible hf N T R hm1,
      ← fullConvexB_admissible hf N T R hm1] at hcos
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hsin := (sinCoeff2_overlapFunction_interval_bounds hf hN
      (isIntervalSinBounds_lipschitz N (2 * R)) hm).1
    rwa [sinCoeff2_overlapFunction hf hm1, ← fullConvexB_admissible hf N T R hm1] at hsin
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hsin := (sinCoeff2_overlapFunction_interval_bounds hf hN
      (isIntervalSinBounds_lipschitz N (2 * R)) hm).2
    rwa [sinCoeff2_overlapFunction hf hm1, ← fullConvexB_admissible hf N T R hm1] at hsin
  · intro m hm
    rw [Finset.mem_Icc] at hm
    simpa [admissibleToFullConvexPoint_eps] using abs_tsum_cosCoeff1_tail_le hf hT1
      (m := 2 * m - 1) (by omega) (by omega)
  · intro m hm
    rw [Finset.mem_Icc] at hm
    simpa [admissibleToFullConvexPoint_delta] using abs_tsum_sinCoeff1_tail_le hf hT1
      (m := 2 * m - 1) (by omega) (by omega)
  · have hcos2 := (cosCoeff2_overlapFunction_interval_bounds hf hN
      (isIntervalCosBounds_lipschitz N (2 * R)) (m := 2)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
    rw [cosCoeff2_overlapFunction_two_mul hf (m := 1) le_rfl] at hcos2
    have hc1sq : (cosCoeff1 f 1) ^ 2 ≤ p₂ ^ 2 := by nlinarith
    have hd1sq : (sinCoeff1 f 1) ^ 2 ≤ max (q₁ ^ 2) (q₂ ^ 2) := by
      rcases le_or_gt 0 (sinCoeff1 f 1) with hd | hd
      · exact (by nlinarith : (sinCoeff1 f 1) ^ 2 ≤ q₂ ^ 2).trans (le_max_right _ _)
      · exact (by nlinarith : (sinCoeff1 f 1) ^ 2 ≤ q₁ ^ 2).trans (le_max_left _ _)
    have hlow : -(1 / 2 : ℝ) * (p₂ ^ 2 + max (q₁ ^ 2) (q₂ ^ 2)) ≤
        -((1 / 2 : ℝ) * ((cosCoeff1 f 1) ^ 2 + (sinCoeff1 f 1) ^ 2)) := by linarith
    exact hlow.trans hcos2

/-- Repaired Proposition 9: under `0 < N`, `1 ≤ R ≤ T`, and
`0 ≤ h₁ ≤ E(M) ≤ h₂`, `0 ≤ p₁ ≤ c₁ ≤ p₂`, `q₁ ≤ d₁ ≤ q₂`, we have
`fullConvexOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ ≤ overlapSupNorm f`. -/
theorem fullConvexOpt_le_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f)
    {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R) (hRT : R ≤ T) {h₁ h₂ p₁ p₂ q₁ q₂ : ℝ}
    (hh₁0 : 0 ≤ h₁) (hh₁ : h₁ ≤ meanOverlap (overlapFunction f))
    (hh₂ : meanOverlap (overlapFunction f) ≤ h₂) (hp₁0 : 0 ≤ p₁)
    (hp₁ : p₁ ≤ cosCoeff1 f 1) (hp₂ : cosCoeff1 f 1 ≤ p₂) (hq₁ : q₁ ≤ sinCoeff1 f 1)
    (hq₂ : sinCoeff1 f 1 ≤ q₂) :
    fullConvexOpt N T R h₁ h₂ p₁ p₂ q₁ q₂ ≤ overlapSupNorm f :=
  fullConvexOpt_le_omega_of_isFullConvexFeasible hN
    (isFullConvexFeasible_of_admissible hf hN hR hRT hh₁0 hh₁ hh₂ hp₁0 hp₁ hp₂ hq₁ hq₂)

private lemma meanOverlap_constHalfDensity :
    meanOverlap (overlapFunction constHalfDensity) = 0 :=
  meanOverlap_eq_zero_of_even fun x ↦ by
    rw [overlapFunction_constHalfDensity, overlapFunction_constHalfDensity, abs_neg]

private lemma cosCoeff1_constHalfDensity_one : cosCoeff1 constHalfDensity 1 = 0 := by
  rw [cosCoeff1_of_pos _ (by decide)]
  have hcongr : ∫ x in (-1 : ℝ)..1, Real.cos ((1 : ℕ) * Real.pi * x) * constHalfDensity x =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, Real.cos (Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [constHalfDensity_def, Set.indicator_of_mem hx]
    simp only [Nat.cast_one, one_mul]; ring
  rw [hcongr, intervalIntegral.integral_comp_mul_left Real.cos Real.pi_ne_zero, integral_cos]
  simp [Real.sin_neg]

private lemma sinCoeff1_constHalfDensity_one : sinCoeff1 constHalfDensity 1 = 0 := by
  rw [sinCoeff1_apply]
  have hcongr : ∫ x in (-1 : ℝ)..1, Real.sin ((1 : ℕ) * Real.pi * x) * constHalfDensity x =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, Real.sin (Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [constHalfDensity_def, Set.indicator_of_mem hx]
    simp only [Nat.cast_one, one_mul]; ring
  rw [hcongr, intervalIntegral.integral_comp_mul_left Real.sin Real.pi_ne_zero, integral_sin]
  simp

/-- Non-vacuity check: `admissibleToFullConvexPoint constHalfDensity N T R` is feasible for the
repaired Section 5 convex program on `[0, 0] × [0, 0] × [0, 0]` for all `0 < N` and
`1 ≤ R ≤ T`. -/
theorem isFullConvexFeasible_constHalfDensity {N T R : ℕ} (hN : 0 < N) (hR : 1 ≤ R)
    (hRT : R ≤ T) :
    IsFullConvexFeasible N T R 0 0 0 0 0 0 (admissibleToFullConvexPoint constHalfDensity N T R) :=
  isFullConvexFeasible_of_admissible isAdmissibleDensity_constHalfDensity hN hR hRT le_rfl
    meanOverlap_constHalfDensity.symm.le meanOverlap_constHalfDensity.le le_rfl
    cosCoeff1_constHalfDensity_one.symm.le cosCoeff1_constHalfDensity_one.le
    sinCoeff1_constHalfDensity_one.symm.le sinCoeff1_constHalfDensity_one.le

/-- Counterexample to the literal Proposition  when `T < R`: for
`N = 2, T = 1, R = 3`, `constHalfDensity` satisfies all literal hypotheses `(i)`–`(iii)` on
`[0, 0] × [0, 0] × [0, 0]`, yet the literal feasible set is empty (`4 - 3^2 / 1^2 = -5 < 0`). -/
theorem not_literal_convexprop_of_T_lt_R :
    IsAdmissibleDensity constHalfDensity ∧ (0 : ℕ) < 2 ∧ (0 : ℕ) < 1 ∧ (0 : ℕ) < 3 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ meanOverlap (overlapFunction constHalfDensity) ∧
      meanOverlap (overlapFunction constHalfDensity) ≤ 0 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ cosCoeff1 constHalfDensity 1 ∧
      cosCoeff1 constHalfDensity 1 ≤ 0 ∧
      (0 : ℝ) ≤ sinCoeff1 constHalfDensity 1 ∧ sinCoeff1 constHalfDensity 1 ≤ 0 ∧
      ∀ p : FullConvexPoint 2 1 3, ¬ IsLiteralFullConvexFeasible 2 1 3 0 0 0 0 0 0 p := by
  refine ⟨isAdmissibleDensity_constHalfDensity, by decide, by decide, by decide, le_rfl,
    meanOverlap_constHalfDensity.symm.le, meanOverlap_constHalfDensity.le, le_rfl,
    cosCoeff1_constHalfDensity_one.symm.le, cosCoeff1_constHalfDensity_one.le,
    sinCoeff1_constHalfDensity_one.symm.le, sinCoeff1_constHalfDensity_one.le, fun p hp ↦ ?_⟩
  rw [isLiteralFullConvexFeasible_iff] at hp
  have hep := hp.2.2.2.2.2.2.2.2.1 3 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
  norm_num at hep
  have hsqrt : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hneg : (-1 / 5 : ℝ) * (6 / (Real.pi * Real.sqrt 6)) < 0 := by
    have hpos : 0 < 6 / (Real.pi * Real.sqrt 6) := div_pos (by norm_num) (mul_pos Real.pi_pos hsqrt)
    linarith
  linarith [abs_nonneg (p.eps 3)]

/-- Counterexample to the literal Proposition  even when `1 ≤ R ≤ T`: for
`N = 4, T = 1, R = 1`, `leftHalfIndicator` satisfies all hypotheses `(i)`–`(iii)`, yet
`admissibleToFullConvexPoint leftHalfIndicator 4 1 1` violates literal `\eqref{fullsinem}` at
`m = 1` because `-(8 / π) b_1 = 8 / π^2 > (1 / 2) * (1 + π / 8) ≥ LHS`. -/
theorem not_literal_convexprop_witness_of_R_le_T :
    IsAdmissibleDensity leftHalfIndicator ∧ (0 : ℕ) < 4 ∧ (1 : ℕ) ≤ 1 ∧ (1 : ℕ) ≤ 1 ∧
      (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ meanOverlap (overlapFunction leftHalfIndicator) ∧
      meanOverlap (overlapFunction leftHalfIndicator) ≤ 1 ∧
      (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ cosCoeff1 leftHalfIndicator 1 ∧
      cosCoeff1 leftHalfIndicator 1 ≤ 0 ∧
      (-2 / Real.pi : ℝ) ≤ sinCoeff1 leftHalfIndicator 1 ∧
      sinCoeff1 leftHalfIndicator 1 ≤ -2 / Real.pi ∧
      ¬ IsLiteralFullConvexFeasible 4 1 1 1 1 0 0 (-2 / Real.pi) (-2 / Real.pi)
          (admissibleToFullConvexPoint leftHalfIndicator 4 1 1) := by
  have hf := isAdmissibleDensity_leftHalfIndicator
  have hc1 : cosCoeff1 leftHalfIndicator 1 = 0 := cosCoeff1_leftHalfIndicator le_rfl
  have hd1 : sinCoeff1 leftHalfIndicator 1 = -2 / Real.pi := sinCoeff1_leftHalfIndicator_one
  refine ⟨hf, by decide, le_rfl, le_rfl, by norm_num, meanOverlap_leftHalfIndicator.symm.le,
    meanOverlap_leftHalfIndicator.le, le_rfl, hc1.symm.le, hc1.le, hd1.symm.le, hd1.le,
    fun hfeas ↦ ?_⟩
  rw [isLiteralFullConvexFeasible_iff] at hfeas
  set p := admissibleToFullConvexPoint leftHalfIndicator 4 1 1
  have hsinm := hfeas.2.2.2.2.2.2.2.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩)
  have hb1_eq : fullConvexB 1 p 1 = sinCoeff2 (zeroExtendIcc leftHalfIndicator) 1 :=
    fullConvexB_admissible hf 4 1 1 le_rfl
  have hb1_val : sinCoeff2 (zeroExtendIcc leftHalfIndicator) 1 = -1 / Real.pi := by
    rw [sinCoeff2_zeroExtendIcc]
    have hsplit : ∫ x in (-1 : ℝ)..1, Real.sin ((1 : ℕ) * Real.pi * x / 2) * leftHalfIndicator x =
        ∫ x in (-1 : ℝ)..0, Real.sin ((Real.pi / 2) * x) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        show (fun x : ℝ ↦ Real.sin ((1 : ℕ) * Real.pi * x / 2) * leftHalfIndicator x) =
          Set.indicator (Set.Icc (-1 : ℝ) 0) (fun x ↦ Real.sin ((Real.pi / 2) * x)) by
            ext x; rw [leftHalfIndicator_def]
            by_cases hx : x ∈ Set.Icc (-1 : ℝ) 0
            · simp only [Set.indicator_of_mem hx, mul_one, Nat.cast_one, one_mul,
                show Real.pi * x / 2 = Real.pi / 2 * x by ring]
            · simp only [Set.indicator_of_notMem hx, mul_zero],
        MeasureTheory.integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl (by norm_num))]
    rw [hsplit, intervalIntegral.integral_comp_mul_left Real.sin (by positivity [Real.pi_pos]),
      integral_sin, smul_eq_mul, mul_zero, mul_neg, mul_one, Real.cos_zero, Real.cos_neg,
      Real.cos_pi_div_two]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]; ring
  rw [hb1_eq, hb1_val] at hsinm
  have hrhs : -(8 / ((1 : ℕ) * Real.pi)) * Real.sin ((1 : ℕ) * Real.pi / 2) * (-1 / Real.pi) =
      8 / Real.pi ^ 2 := by
    simp only [Nat.cast_one, one_mul, Real.sin_pi_div_two, mul_one]; ring
  have hL4 : stepLen 4 = 1 / 2 := by rw [stepLen_apply]; norm_num
  have hterm (j : ℕ) :
      lipschitzSinUpper 4 j 1 * p.w j - lipschitzSinLower 4 j 1 * p.v j ≤
        (1 + Real.pi / 8) * (p.w j + p.v j) := by
    have hU : lipschitzSinUpper 4 j 1 ≤ 1 + Real.pi / 8 := by
      rw [lipschitzSinUpper_apply, hL4]
      have hsin := Real.sin_le_one (Real.pi * (1 : ℕ) * (1 / 2) * ((j : ℝ) - 1 / 2) / 2)
      push_cast; linarith
    have hL_neg : -lipschitzSinLower 4 j 1 ≤ 1 + Real.pi / 8 := by
      rw [lipschitzSinLower_apply, hL4]
      have hsin := Real.neg_one_le_sin (Real.pi * (1 : ℕ) * (1 / 2) * ((j : ℝ) - 1 / 2) / 2)
      push_cast; linarith
    have hw0 : 0 ≤ p.w j := posIntervalAvg_overlapFunction_nonneg hf 4 j
    have hv0 : 0 ≤ p.v j := negIntervalAvg_overlapFunction_nonneg hf 4 j
    nlinarith
  have hmass : stepLen 4 * ∑ j ∈ Finset.Icc 1 4, (p.w j + p.v j) = 1 :=
    stepLen_mul_sum_pos_add_negIntervalAvg hf (N := 4) (by decide)
  have hlhs_le : (stepLen 4 / 2) * ∑ j ∈ Finset.Icc 1 4,
        (lipschitzSinUpper 4 j 1 * p.w j - lipschitzSinLower 4 j 1 * p.v j) ≤
      (1 / 2 : ℝ) * (1 + Real.pi / 8) := by
    have hsum : ∑ j ∈ Finset.Icc 1 4,
          (lipschitzSinUpper 4 j 1 * p.w j - lipschitzSinLower 4 j 1 * p.v j) ≤
        (1 + Real.pi / 8) * ∑ j ∈ Finset.Icc 1 4, (p.w j + p.v j) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hterm j
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg (stepLen_nonneg 4) zero_le_two)
    have heq : (stepLen 4 / 2) * ((1 + Real.pi / 8) * ∑ j ∈ Finset.Icc 1 4, (p.w j + p.v j)) =
        (1 / 2 : ℝ) * (1 + Real.pi / 8) *
          (stepLen 4 * ∑ j ∈ Finset.Icc 1 4, (p.w j + p.v j)) := by ring
    rw [heq, hmass, mul_one] at hmul; exact hmul
  rw [hrhs] at hsinm
  have hineq : 8 / Real.pi ^ 2 ≤ (1 / 2 : ℝ) * (1 + Real.pi / 8) := hsinm.trans hlhs_le
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [div_le_iff₀ (by positivity)] at hineq
  nlinarith

/-! ### Section 5 WLOG symmetry reduction and Table 2 box covering -/

/-- WLOG symmetry reduction: for any admissible density `f`, applying reflection and/or
complementation yields an admissible density `f'` with `overlapSupNorm f' = overlapSupNorm f`,
`E(M') ∈ [0, 2]`, `c_1' ∈ [0, 1]`, and `d_1' ∈ [-1, 1]`. -/
theorem exists_admissible_normalized_overlapSupNorm {f : ℝ → ℝ} (hf : IsAdmissibleDensity f) :
    ∃ f' : ℝ → ℝ, IsAdmissibleDensity f' ∧ overlapSupNorm f' = overlapSupNorm f ∧
      meanOverlap (overlapFunction f') ∈ Set.Icc (0 : ℝ) 2 ∧
      cosCoeff1 f' 1 ∈ Set.Icc (0 : ℝ) 1 ∧ sinCoeff1 f' 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpi : (2 : ℝ) / Real.pi ≤ 1 := by
    have := Real.pi_gt_d2; rw [div_le_one (by linarith)]; linarith
  have hbounds {g : ℝ → ℝ} (hg : IsAdmissibleDensity g) (hE0 : 0 ≤ meanOverlap (overlapFunction g))
      (hc0 : 0 ≤ cosCoeff1 g 1) :
      meanOverlap (overlapFunction g) ∈ Set.Icc (0 : ℝ) 2 ∧
        cosCoeff1 g 1 ∈ Set.Icc (0 : ℝ) 1 ∧ sinCoeff1 g 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    have hE2 := (abs_le.mp (abs_meanOverlap_le_two hg)).2
    have hc1 := (abs_le.mp (abs_cosCoeff1_le_two_div_pi hg le_rfl)).2.trans hpi
    have hd := abs_le.mp ((abs_sinCoeff1_le_two_div_pi hg le_rfl).trans hpi)
    exact ⟨⟨hE0, hE2⟩, ⟨hc0, hc1⟩, ⟨hd.1, hd.2⟩⟩
  rcases le_or_gt 0 (meanOverlap (overlapFunction f)) with hE | hE <;>
    rcases le_or_gt 0 (cosCoeff1 f 1) with hc | hc
  · exact ⟨f, hf, rfl, hbounds hf hE hc⟩
  · refine ⟨reflectDensity (complementaryDensity f), hf.complementaryDensity.reflectDensity, ?_,
      hbounds hf.complementaryDensity.reflectDensity ?_ ?_⟩
    · rw [overlapSupNorm_reflectDensity hf.complementaryDensity,
        overlapSupNorm_complementaryDensity hf]
    · rwa [meanOverlap_reflectDensity, meanOverlap_complementaryDensity, neg_neg]
    · rw [cosCoeff1_reflectDensity, cosCoeff1_complementaryDensity hf le_rfl]; linarith
  · refine ⟨reflectDensity f, hf.reflectDensity, overlapSupNorm_reflectDensity hf,
      hbounds hf.reflectDensity ?_ ?_⟩
    · rw [meanOverlap_reflectDensity]; linarith
    · rw [cosCoeff1_reflectDensity]; exact hc
  · refine ⟨complementaryDensity f, hf.complementaryDensity,
      overlapSupNorm_complementaryDensity hf, hbounds hf.complementaryDensity ?_ ?_⟩
    · rw [meanOverlap_complementaryDensity]; linarith
    · rw [cosCoeff1_complementaryDensity hf le_rfl]; linarith

/-- Entry of Table 2 recording program parameters `(N, T, R)`, box bounds
`[h1, h2] × [p1, p2] × [q1, q2]`, and the reported dual lower bound `bound`. -/
@[ext]
structure Table2Box where
  /-- Number of positive/negative subintervals `N`. -/
  N : ℕ
  /-- Truncation parameter `T`. -/
  T : ℕ
  /-- Fourier mode count `R`. -/
  R : ℕ
  /-- Lower bound `h_1` on `E(M)`. -/
  h1 : ℝ
  /-- Upper bound `h_2` on `E(M)`. -/
  h2 : ℝ
  /-- Lower bound `p_1` on `c_1`. -/
  p1 : ℝ
  /-- Upper bound `p_2` on `c_1`. -/
  p2 : ℝ
  /-- Lower bound `q_1` on `d_1`. -/
  q1 : ℝ
  /-- Upper bound `q_2` on `d_1`. -/
  q2 : ℝ
  /-- Verified dual objective lower bound on this box. -/
  bound : ℝ

/-- Exact list of the 18 parameter boxes in Table 2 (`minimum_overlap_7.tex:535-572`). -/
noncomputable def table2Boxes : List Table2Box :=
  [ ⟨10000, 4000, 10, 3 / 4, 2, 0, 1, -1, 1, 38 / 100⟩,
    ⟨10000, 4000, 10, 2 / 5, 3 / 4, 0, 1, -1, 1, 38 / 100⟩,
    ⟨10000, 4000, 10, 1 / 5, 2 / 5, 0, 1, -1, 1, 38 / 100⟩,
    ⟨10000, 4000, 10, 1 / 10, 1 / 5, 0, 1, -1, 1, 38 / 100⟩,
    ⟨10000, 4000, 10, 2 / 25, 1 / 10, 0, 1, -1, 1, 38 / 100⟩,
    ⟨10000, 4000, 10, 0, 2 / 25, 0, 1, -1, -1 / 20, 38 / 100⟩,
    ⟨10000, 4000, 10, 0, 2 / 25, 0, 1, -1 / 20, -1 / 40, 38 / 100⟩,
    ⟨10000, 4000, 10, 0, 2 / 25, 0, 1, 1 / 20, 1, 38 / 100⟩,
    ⟨10000, 4000, 10, 0, 2 / 25, 0, 1, 1 / 40, 1 / 20, 38 / 100⟩,
    ⟨10000, 4000, 10, 0, 2 / 25, 0, 1 / 4, -1 / 40, 1 / 40, 38 / 100⟩,
    ⟨10000, 4000, 10, 0, 2 / 25, 1 / 4, 3 / 10, -1 / 40, 1 / 40, 38 / 100⟩,
    ⟨10000, 4000, 10, 0, 2 / 25, 3 / 10, 33 / 100, -1 / 40, 1 / 40, 38 / 100⟩,
    ⟨10000, 4000, 10, 0, 2 / 25, 1 / 2, 1, -1 / 40, 1 / 40, 38 / 100⟩,
    ⟨10000, 4000, 10, 0, 2 / 25, 9 / 20, 1 / 2, -1 / 40, 1 / 40, 38 / 100⟩,
    ⟨10000, 4000, 10, 3 / 50, 2 / 25, 33 / 100, 9 / 20, -1 / 40, 1 / 40, 38 / 100⟩,
    ⟨20000, 5000, 10, 0, 3 / 50, 33 / 100, 9 / 20, -1 / 40, -1 / 50, 38 / 100⟩,
    ⟨20000, 5000, 10, 0, 3 / 50, 33 / 100, 9 / 20, 1 / 50, 1 / 40, 38 / 100⟩,
    ⟨20000, 5000, 10, 0, 3 / 50, 33 / 100, 7 / 20, -1 / 50, 1 / 50, 1517 / 4000⟩ ]

/-- Definitional unfolding of `table2Boxes`. -/
theorem table2Boxes_def : table2Boxes =
    [ ⟨10000, 4000, 10, 3 / 4, 2, 0, 1, -1, 1, 38 / 100⟩,
      ⟨10000, 4000, 10, 2 / 5, 3 / 4, 0, 1, -1, 1, 38 / 100⟩,
      ⟨10000, 4000, 10, 1 / 5, 2 / 5, 0, 1, -1, 1, 38 / 100⟩,
      ⟨10000, 4000, 10, 1 / 10, 1 / 5, 0, 1, -1, 1, 38 / 100⟩,
      ⟨10000, 4000, 10, 2 / 25, 1 / 10, 0, 1, -1, 1, 38 / 100⟩,
      ⟨10000, 4000, 10, 0, 2 / 25, 0, 1, -1, -1 / 20, 38 / 100⟩,
      ⟨10000, 4000, 10, 0, 2 / 25, 0, 1, -1 / 20, -1 / 40, 38 / 100⟩,
      ⟨10000, 4000, 10, 0, 2 / 25, 0, 1, 1 / 20, 1, 38 / 100⟩,
      ⟨10000, 4000, 10, 0, 2 / 25, 0, 1, 1 / 40, 1 / 20, 38 / 100⟩,
      ⟨10000, 4000, 10, 0, 2 / 25, 0, 1 / 4, -1 / 40, 1 / 40, 38 / 100⟩,
      ⟨10000, 4000, 10, 0, 2 / 25, 1 / 4, 3 / 10, -1 / 40, 1 / 40, 38 / 100⟩,
      ⟨10000, 4000, 10, 0, 2 / 25, 3 / 10, 33 / 100, -1 / 40, 1 / 40, 38 / 100⟩,
      ⟨10000, 4000, 10, 0, 2 / 25, 1 / 2, 1, -1 / 40, 1 / 40, 38 / 100⟩,
      ⟨10000, 4000, 10, 0, 2 / 25, 9 / 20, 1 / 2, -1 / 40, 1 / 40, 38 / 100⟩,
      ⟨10000, 4000, 10, 3 / 50, 2 / 25, 33 / 100, 9 / 20, -1 / 40, 1 / 40, 38 / 100⟩,
      ⟨20000, 5000, 10, 0, 3 / 50, 33 / 100, 9 / 20, -1 / 40, -1 / 50, 38 / 100⟩,
      ⟨20000, 5000, 10, 0, 3 / 50, 33 / 100, 9 / 20, 1 / 50, 1 / 40, 38 / 100⟩,
      ⟨20000, 5000, 10, 0, 3 / 50, 33 / 100, 7 / 20, -1 / 50, 1 / 50, 1517 / 4000⟩ ] := by rfl

/-- Exact covering lemma for Table 2: every point `(h, p, q)` in
`[0, 2] × [0, 1] × [-1, 1]` either lies in one of the 18 boxes of `table2Boxes` or lies in
the final region `[0, 0.06] × [0.35, 0.45] × [-0.02, 0.02]`. -/
theorem mem_table2Boxes_or_mem_lastRegion {h p q : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 2)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    (∃ b ∈ table2Boxes, h ∈ Set.Icc b.h1 b.h2 ∧ p ∈ Set.Icc b.p1 b.p2 ∧
      q ∈ Set.Icc b.q1 b.q2) ∨
      (h ∈ Set.Icc (0 : ℝ) (3 / 50) ∧ p ∈ Set.Icc (7 / 20 : ℝ) (9 / 20) ∧
        q ∈ Set.Icc (-1 / 50 : ℝ) (1 / 50)) := by
  by_cases h08 : (2 / 25 : ℝ) ≤ h
  · left
    by_cases h75 : (3 / 4 : ℝ) ≤ h
    · exact ⟨⟨10000, 4000, 10, 3 / 4, 2, 0, 1, -1, 1, 38 / 100⟩,
        by simp [table2Boxes_def], ⟨h75, hh.2⟩, hp, hq⟩
    · by_cases h40 : (2 / 5 : ℝ) ≤ h
      · exact ⟨⟨10000, 4000, 10, 2 / 5, 3 / 4, 0, 1, -1, 1, 38 / 100⟩,
          by simp [table2Boxes_def], ⟨h40, by linarith⟩, hp, hq⟩
      · by_cases h20 : (1 / 5 : ℝ) ≤ h
        · exact ⟨⟨10000, 4000, 10, 1 / 5, 2 / 5, 0, 1, -1, 1, 38 / 100⟩,
            by simp [table2Boxes_def], ⟨h20, by linarith⟩, hp, hq⟩
        · by_cases h10 : (1 / 10 : ℝ) ≤ h
          · exact ⟨⟨10000, 4000, 10, 1 / 10, 1 / 5, 0, 1, -1, 1, 38 / 100⟩,
              by simp [table2Boxes_def], ⟨h10, by linarith⟩, hp, hq⟩
          · exact ⟨⟨10000, 4000, 10, 2 / 25, 1 / 10, 0, 1, -1, 1, 38 / 100⟩,
              by simp [table2Boxes_def], ⟨h08, by linarith⟩, hp, hq⟩
  · by_cases hq_m05 : q ≤ -1 / 20
    · exact Or.inl ⟨⟨10000, 4000, 10, 0, 2 / 25, 0, 1, -1, -1 / 20, 38 / 100⟩,
        by simp [table2Boxes_def], ⟨hh.1, by linarith⟩, hp, ⟨hq.1, hq_m05⟩⟩
    · by_cases hq_m025 : q ≤ -1 / 40
      · exact Or.inl ⟨⟨10000, 4000, 10, 0, 2 / 25, 0, 1, -1 / 20, -1 / 40, 38 / 100⟩,
          by simp [table2Boxes_def], ⟨hh.1, by linarith⟩, hp, ⟨by linarith, hq_m025⟩⟩
      · by_cases hq_p05 : (1 / 20 : ℝ) ≤ q
        · exact Or.inl ⟨⟨10000, 4000, 10, 0, 2 / 25, 0, 1, 1 / 20, 1, 38 / 100⟩,
            by simp [table2Boxes_def], ⟨hh.1, by linarith⟩, hp, ⟨hq_p05, hq.2⟩⟩
        · by_cases hq_p025 : (1 / 40 : ℝ) ≤ q
          · exact Or.inl ⟨⟨10000, 4000, 10, 0, 2 / 25, 0, 1, 1 / 40, 1 / 20, 38 / 100⟩,
              by simp [table2Boxes_def], ⟨hh.1, by linarith⟩, hp, ⟨hq_p025, by linarith⟩⟩
          · by_cases hp25 : p ≤ 1 / 4
            · exact Or.inl ⟨⟨10000, 4000, 10, 0, 2 / 25, 0, 1 / 4, -1 / 40, 1 / 40, 38 / 100⟩,
                by simp [table2Boxes_def], ⟨hh.1, by linarith⟩, ⟨hp.1, hp25⟩,
                ⟨by linarith, by linarith⟩⟩
            · by_cases hp30 : p ≤ 3 / 10
              · exact Or.inl
                  ⟨⟨10000, 4000, 10, 0, 2 / 25, 1 / 4, 3 / 10, -1 / 40, 1 / 40, 38 / 100⟩,
                  by simp [table2Boxes_def], ⟨hh.1, by linarith⟩, ⟨by linarith, hp30⟩,
                  ⟨by linarith, by linarith⟩⟩
              · by_cases hp33 : p ≤ 33 / 100
                · exact Or.inl
                    ⟨⟨10000, 4000, 10, 0, 2 / 25, 3 / 10, 33 / 100, -1 / 40, 1 / 40, 38 / 100⟩,
                    by simp [table2Boxes_def], ⟨hh.1, by linarith⟩, ⟨by linarith, hp33⟩,
                    ⟨by linarith, by linarith⟩⟩
                · by_cases hp50 : (1 / 2 : ℝ) ≤ p
                  · exact Or.inl
                      ⟨⟨10000, 4000, 10, 0, 2 / 25, 1 / 2, 1, -1 / 40, 1 / 40, 38 / 100⟩,
                      by simp [table2Boxes_def], ⟨hh.1, by linarith⟩, ⟨hp50, hp.2⟩,
                      ⟨by linarith, by linarith⟩⟩
                  · by_cases hp45 : (9 / 20 : ℝ) ≤ p
                    · exact Or.inl
                        ⟨⟨10000, 4000, 10, 0, 2 / 25, 9 / 20, 1 / 2, -1 / 40, 1 / 40, 38 / 100⟩,
                        by simp [table2Boxes_def], ⟨hh.1, by linarith⟩, ⟨hp45, by linarith⟩,
                        ⟨by linarith, by linarith⟩⟩
                    · by_cases h06 : (3 / 50 : ℝ) ≤ h
                      · exact Or.inl ⟨⟨10000, 4000, 10, 3 / 50, 2 / 25, 33 / 100, 9 / 20,
                            -1 / 40, 1 / 40, 38 / 100⟩,
                          by simp [table2Boxes_def], ⟨h06, by linarith⟩,
                          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
                      · by_cases hq_m02 : q ≤ -1 / 50
                        · exact Or.inl ⟨⟨20000, 5000, 10, 0, 3 / 50, 33 / 100, 9 / 20,
                              -1 / 40, -1 / 50, 38 / 100⟩,
                            by simp [table2Boxes_def], ⟨hh.1, by linarith⟩,
                            ⟨by linarith, by linarith⟩, ⟨by linarith, hq_m02⟩⟩
                        · by_cases hq_p02 : (1 / 50 : ℝ) ≤ q
                          · exact Or.inl ⟨⟨20000, 5000, 10, 0, 3 / 50, 33 / 100, 9 / 20,
                                1 / 50, 1 / 40, 38 / 100⟩,
                              by simp [table2Boxes_def], ⟨hh.1, by linarith⟩,
                              ⟨by linarith, by linarith⟩, ⟨hq_p02, by linarith⟩⟩
                          · by_cases hp35 : p ≤ 7 / 20
                            · exact Or.inl ⟨⟨20000, 5000, 10, 0, 3 / 50, 33 / 100, 7 / 20,
                                  -1 / 50, 1 / 50, 1517 / 4000⟩,
                                by simp [table2Boxes_def], ⟨hh.1, by linarith⟩,
                                ⟨by linarith, hp35⟩, ⟨by linarith, by linarith⟩⟩
                            · exact Or.inr ⟨⟨hh.1, by linarith⟩, ⟨by linarith, by linarith⟩,
                                ⟨by linarith, by linarith⟩⟩

/-- Parameter validity for every entry of `table2Boxes`: `0 < N`, `1 ≤ R ≤ T`, `0 ≤ h1`,
`0 ≤ p1`, and `0.379005 ≤ bound`. -/
theorem forall_table2Boxes_params :
    ∀ b ∈ table2Boxes,
      0 < b.N ∧ 1 ≤ b.R ∧ b.R ≤ b.T ∧ 0 ≤ b.h1 ∧ 0 ≤ b.p1 ∧ (0.379005 : ℝ) ≤ b.bound := by
  intro b hb
  rw [table2Boxes_def] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end Papers.arxiv_2201_05704
