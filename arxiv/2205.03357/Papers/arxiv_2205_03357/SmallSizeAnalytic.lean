module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro,
   "Resolution of Yan's conjecture on entropy of graphs", arXiv:2205.03357,
   https://arxiv.org/abs/2205.03357. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03357.ComputationalBounds

/-!
# Small-Size Analytic Inequalities (`m ≤ 10` for `c = 1` and `m ≤ 6` for `c ≥ 2`)

Exact logarithmic integer-power comparisons and integral inequalities for small edge counts
(`m ≤ 10` for `c = 1` and `m ≤ 6` for `c ≥ 2`), supporting Lemma `lem:c=1_basecases` and Lemma
`lem:cge2_basecases` in `namespace Papers.arxiv_2205_03357`.
-/

public section

namespace Papers.arxiv_2205_03357

section SmallSizeAnalytic

/-- Strict concavity of `deltaShiftedMulLog` yields `Δ_c(3) + Δ_c(1) < 2 * Δ_c(2)` for `1 ≤ c`. -/
theorem deltaShiftedMulLog_three_add_one_lt_two_mul_two {c : ℝ} (hc : 1 ≤ c) :
    deltaShiftedMulLog c 3 + deltaShiftedMulLog c 1 < 2 * deltaShiftedMulLog c 2 := by
  have hsc := strictConcaveOn_deltaShiftedMulLog c
  have h1 : (1 : ℝ) ∈ Set.Ici (1 - c) := by change 1 - c ≤ 1; linarith
  have h3 : (3 : ℝ) ∈ Set.Ici (1 - c) := by change 1 - c ≤ 3; linarith
  have h := hsc.2 h3 h1 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have harg : (1 / 2 : ℝ) * 3 + (1 / 2 : ℝ) * 1 = 2 := by norm_num
  rw [harg] at h
  linarith

/-- For `2 ≤ c` and `4 ≤ m`, `2 * deltaShiftedMulLog c 2 < deltaShiftedMulLog c m + Δ_c(1)`. -/
theorem two_mul_delta_two_lt_delta_add_one {c : ℝ} (hc : 2 ≤ c) {m : ℕ} (hm : 4 ≤ m) :
    2 * deltaShiftedMulLog c 2 < deltaShiftedMulLog c m + deltaShiftedMulLog c 1 := by
  have hm_real : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hmono : deltaShiftedMulLog c 4 ≤ deltaShiftedMulLog c m :=
    (strictMonoOn_deltaShiftedMulLog_nonneg (by linarith)).monotoneOn
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hm_real
  have h4 : 2 * deltaShiftedMulLog c 2 < deltaShiftedMulLog c 4 + deltaShiftedMulLog c 1 := by
    rw [← sub_pos]
    simp only [deltaShiftedMulLog_eq_one_add_integral_shift]
    have hI4 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 4)
      (by linarith) (by linarith)
    have hI1 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 1)
      (by linarith) (by linarith)
    have hI2 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 2)
      (by linarith) (by linarith)
    have hint :
        (1 + ∫ t in (c - 1)..c, Real.log (t + 4)) + (1 + ∫ t in (c - 1)..c, Real.log (t + 1)) -
            2 * (1 + ∫ t in (c - 1)..c, Real.log (t + 2)) =
          ∫ t in (c - 1)..c, (Real.log (t + 4) + Real.log (t + 1) - 2 * Real.log (t + 2)) := by
      rw [intervalIntegral.integral_sub (hI4.add hI1) (hI2.const_mul 2),
        intervalIntegral.integral_add hI4 hI1]
      simp only [intervalIntegral.integral_const_mul]
      ring
    rw [hint]
    refine integral_pos_of_log_ratio (p := fun t ↦ (t + 4) * (t + 1))
      (q := fun t ↦ (t + 2) ^ 2) (fun t ht ↦ ?_) (by fun_prop) (by fun_prop)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_
    · have ht1 : 1 ≤ t := by linarith [ht.1]
      rw [Real.log_mul (by linarith) (by linarith), Real.log_pow]
      push_cast; ring
    · have ht1 : 1 ≤ t := by linarith [ht.1]
      positivity
    · have ht1 : 1 ≤ t := by linarith [ht.1]
      nlinarith
    · refine ⟨c, ⟨by linarith, le_rfl⟩, ?_⟩
      nlinarith
  linarith

/-- For `2 ≤ c` and `5 ≤ m`, `Δ_c(3) + 3 * Δ_c(2) < Δ_c(m) + Δ_c(m - 1) + 2 * Δ_c(1)`. -/
theorem delta_three_add_three_two_lt_five {c : ℝ} (hc : 2 ≤ c) {m : ℕ} (hm : 5 ≤ m) :
    deltaShiftedMulLog c 3 + 3 * deltaShiftedMulLog c 2 <
      deltaShiftedMulLog c m + deltaShiftedMulLog c (m - 1) + 2 * deltaShiftedMulLog c 1 := by
  have hm_real : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_real : (4 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  have hmono1 : deltaShiftedMulLog c 5 ≤ deltaShiftedMulLog c m :=
    (strictMonoOn_deltaShiftedMulLog_nonneg (by linarith)).monotoneOn
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hm_real
  have hmono2 : deltaShiftedMulLog c 4 ≤ deltaShiftedMulLog c ((m : ℝ) - 1) :=
    (strictMonoOn_deltaShiftedMulLog_nonneg (by linarith)).monotoneOn
      (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hm1_real
  have h5 : deltaShiftedMulLog c 3 + 3 * deltaShiftedMulLog c 2 <
      deltaShiftedMulLog c 5 + deltaShiftedMulLog c 4 + 2 * deltaShiftedMulLog c 1 := by
    rw [← sub_pos]
    simp only [deltaShiftedMulLog_eq_one_add_integral_shift]
    have hI5 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 5)
      (by linarith) (by linarith)
    have hI4 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 4)
      (by linarith) (by linarith)
    have hI1 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 1)
      (by linarith) (by linarith)
    have hI3 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 3)
      (by linarith) (by linarith)
    have hI2 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 2)
      (by linarith) (by linarith)
    have hint :
        (1 + ∫ t in (c - 1)..c, Real.log (t + 5)) + (1 + ∫ t in (c - 1)..c, Real.log (t + 4)) +
            2 * (1 + ∫ t in (c - 1)..c, Real.log (t + 1)) -
            ((1 + ∫ t in (c - 1)..c, Real.log (t + 3)) +
              3 * (1 + ∫ t in (c - 1)..c, Real.log (t + 2))) =
          ∫ t in (c - 1)..c,
            (Real.log (t + 5) + Real.log (t + 4) + 2 * Real.log (t + 1) -
              Real.log (t + 3) - 3 * Real.log (t + 2)) := by
      rw [intervalIntegral.integral_sub
        (((hI5.add hI4).add (hI1.const_mul 2)).sub hI3) (hI2.const_mul 3),
        intervalIntegral.integral_sub ((hI5.add hI4).add (hI1.const_mul 2)) hI3,
        intervalIntegral.integral_add (hI5.add hI4) (hI1.const_mul 2),
        intervalIntegral.integral_add hI5 hI4]
      simp only [intervalIntegral.integral_const_mul]; ring
    rw [hint]
    refine integral_pos_of_log_ratio (p := fun t ↦ (t + 5) * (t + 4) * (t + 1) ^ 2)
      (q := fun t ↦ (t + 3) * (t + 2) ^ 3) (fun t ht ↦ ?_) (by fun_prop) (by fun_prop)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_
    · have ht1 : 1 ≤ t := by linarith [ht.1]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    · have ht1 : 1 ≤ t := by linarith [ht.1]
      positivity
    · have ht1 : 1 ≤ t := by linarith [ht.1]
      have hid : (t + 5) * (t + 4) * (t + 1) ^ 2 - (t + 3) * (t + 2) ^ 3 =
          2 * t ^ 3 + 9 * t ^ 2 + 5 * t - 4 := by ring
      nlinarith
    · refine ⟨c, ⟨by linarith, le_rfl⟩, ?_⟩
      have hid : (c + 5) * (c + 4) * (c + 1) ^ 2 - (c + 3) ^ 1 * (c + 2) ^ 3 =
          2 * c ^ 3 + 9 * c ^ 2 + 5 * c - 4 := by ring
      nlinarith
  linarith

private noncomputable def diffSix (c : ℝ) : ℝ :=
  deltaShiftedMulLog c 6 + deltaShiftedMulLog c 5 + deltaShiftedMulLog c 4 +
    3 * deltaShiftedMulLog c 1 - 3 * deltaShiftedMulLog c 3 - 3 * deltaShiftedMulLog c 2

private lemma continuous_diffSix : Continuous diffSix := by
  have heq : diffSix = fun c : ℝ ↦
      (shiftedMulLog c 6 - shiftedMulLog c 3) + 3 * (shiftedMulLog c 1 - shiftedMulLog c 0) -
        3 * (shiftedMulLog c 3 - shiftedMulLog c 1) := by
    ext c
    simp only [diffSix, deltaShiftedMulLog_def]
    norm_num; ring
  rw [heq]
  have h1 : ∀ k : ℝ, Continuous (fun c : ℝ ↦ shiftedMulLog c k) := by
    intro k
    have hk : (fun c : ℝ ↦ shiftedMulLog c k) = fun c ↦ shiftedMulLog k c := by
      ext c; simp only [shiftedMulLog_def, add_comm]
    rw [hk]
    exact continuous_shiftedMulLog k
  exact ((h1 6).sub (h1 3)).add (continuous_const.mul ((h1 1).sub (h1 0))) |>.sub
    (continuous_const.mul ((h1 3).sub (h1 1)))

private lemma diffSix_two_pos : 0 < diffSix 2 := by
  simp only [diffSix, deltaShiftedMulLog_def, shiftedMulLog_def]
  norm_num [log_eight_eq]
  have hlt := log_linear_lt (a5 := 20) (b2 := 18) (b3 := 18) (h := by norm_num)
  norm_num at hlt
  linarith

private lemma strictMonoOn_diffSix : StrictMonoOn diffSix (Set.Icc 2 3) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 2 3) continuous_diffSix.continuousOn fun c hc ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hc
  have hc_pos : 0 < c := by linarith
  have heq : diffSix = fun x : ℝ ↦
      shiftedMulLog 6 x - 4 * shiftedMulLog 3 x + 6 * shiftedMulLog 1 x -
        3 * shiftedMulLog 0 x := by
    ext x
    simp only [diffSix, deltaShiftedMulLog_def, shiftedMulLog_def]
    norm_num; ring_nf
  have hd : HasDerivAt diffSix
      ((Real.log (c + 6) + 1) - 4 * (Real.log (c + 3) + 1) +
        6 * (Real.log (c + 1) + 1) - 3 * (Real.log c + 1)) c := by
    rw [heq]
    have hd6 := hasDerivAt_shiftedMulLog (c := 6) (x := c) (by linarith)
    have hd3 := (hasDerivAt_shiftedMulLog (c := 3) (x := c) (by linarith)).const_mul 4
    have hd1 := (hasDerivAt_shiftedMulLog (c := 1) (x := c) (by linarith)).const_mul 6
    have hd0 := (hasDerivAt_shiftedMulLog (c := 0) (x := c) (by linarith)).const_mul 3
    simpa only [add_zero] using ((hd6.fun_sub hd3).fun_add hd1).fun_sub hd0
  rw [hd.deriv]
  have hpoly : (c + 3) ^ 4 * c ^ 3 < (c + 6) * (c + 1) ^ 6 := by
    have hid : (c + 6) * (c + 1) ^ 6 - (c + 3) ^ 4 * c ^ 3 =
        3 * c ^ 3 * (18 - c ^ 2) + 2 * c ^ 4 + 96 * c ^ 2 + 37 * c + 6 := by ring
    have hc2 : c ^ 2 ≤ 9 := by nlinarith
    have hc3_nonneg : 0 ≤ 3 * c ^ 3 * (18 - c ^ 2) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have hlog := Real.log_lt_log (by positivity) hpoly
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by linarith) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- For `2 ≤ c`, `3 * Δ_c(3) + 3 * Δ_c(2) < Δ_c(6) + Δ_c(5) + Δ_c(4) + 3 * Δ_c(1)`. -/
theorem three_delta_three_add_two_lt_six {c : ℝ} (hc : 2 ≤ c) :
    3 * deltaShiftedMulLog c 3 + 3 * deltaShiftedMulLog c 2 <
      deltaShiftedMulLog c 6 + deltaShiftedMulLog c 5 + deltaShiftedMulLog c 4 +
        3 * deltaShiftedMulLog c 1 := by
  by_cases hc3 : c ≤ 3
  · have hmono := strictMonoOn_diffSix.monotoneOn (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
      (Set.mem_Icc.mpr ⟨hc, hc3⟩) hc
    have hpos : 0 < diffSix c := lt_of_lt_of_le diffSix_two_pos hmono
    dsimp [diffSix] at hpos
    linarith
  · have hc3_ge : 3 ≤ c := by linarith
    rw [← sub_pos]
    simp only [deltaShiftedMulLog_eq_one_add_integral_shift]
    have hI6 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 6)
      (by linarith) (by linarith)
    have hI5 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 5)
      (by linarith) (by linarith)
    have hI4 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 4)
      (by linarith) (by linarith)
    have hI1 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 1)
      (by linarith) (by linarith)
    have hI3 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 3)
      (by linarith) (by linarith)
    have hI2 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 2)
      (by linarith) (by linarith)
    have hint :
        (1 + ∫ t in (c - 1)..c, Real.log (t + 6)) + (1 + ∫ t in (c - 1)..c, Real.log (t + 5)) +
            (1 + ∫ t in (c - 1)..c, Real.log (t + 4)) +
            3 * (1 + ∫ t in (c - 1)..c, Real.log (t + 1)) -
            (3 * (1 + ∫ t in (c - 1)..c, Real.log (t + 3)) +
              3 * (1 + ∫ t in (c - 1)..c, Real.log (t + 2))) =
          ∫ t in (c - 1)..c,
            (Real.log (t + 6) + Real.log (t + 5) + Real.log (t + 4) + 3 * Real.log (t + 1) -
              3 * Real.log (t + 3) - 3 * Real.log (t + 2)) := by
      rw [intervalIntegral.integral_sub
        ((((hI6.add hI5).add hI4).add (hI1.const_mul 3)).sub (hI3.const_mul 3))
        (hI2.const_mul 3),
        intervalIntegral.integral_sub
          (((hI6.add hI5).add hI4).add (hI1.const_mul 3)) (hI3.const_mul 3),
        intervalIntegral.integral_add ((hI6.add hI5).add hI4) (hI1.const_mul 3),
        intervalIntegral.integral_add (hI6.add hI5) hI4,
        intervalIntegral.integral_add hI6 hI5]
      simp only [intervalIntegral.integral_const_mul]; ring
    rw [hint]
    refine integral_pos_of_log_ratio (p := fun t ↦ (t + 6) * (t + 5) * (t + 4) * (t + 1) ^ 3)
      (q := fun t ↦ (t + 3) ^ 3 * (t + 2) ^ 3) (fun t ht ↦ ?_) (by fun_prop) (by fun_prop)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_
    · have ht2 : 2 ≤ t := by linarith [ht.1]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    · have ht2 : 2 ≤ t := by linarith [ht.1]
      positivity
    · have ht2 : 2 ≤ t := by linarith [ht.1]
      have hid : (t + 6) * (t + 5) * (t + 4) * (t + 1) ^ 3 - (t + 3) ^ 3 * (t + 2) ^ 3 =
          3 * t ^ 5 + 29 * t ^ 4 + t * (83 * t ^ 2 - 106) + 39 * t ^ 2 - 96 := by ring
      have ht2sq : 4 ≤ t ^ 2 := by nlinarith
      have ht4 : 16 ≤ t ^ 4 := by nlinarith
      have ht5 : 32 ≤ t ^ 5 := by nlinarith
      have ht_lin : 0 ≤ t * (83 * t ^ 2 - 106) := mul_nonneg (by linarith) (by linarith)
      linarith
    · refine ⟨c, ⟨by linarith, le_rfl⟩, ?_⟩
      have hid : (c + 6) * (c + 5) * (c + 4) * (c + 1) ^ 3 - (c + 3) ^ 3 * (c + 2) ^ 3 =
          3 * c ^ 5 + 29 * c ^ 4 + c * (83 * c ^ 2 - 106) + 39 * c ^ 2 - 96 := by ring
      have hc2sq : 9 ≤ c ^ 2 := by nlinarith
      have hc4 : 81 ≤ c ^ 4 := by nlinarith
      have hc5 : 243 ≤ c ^ 5 := by nlinarith
      have hc_lin : 0 ≤ c * (83 * c ^ 2 - 106) := mul_nonneg (by linarith) (by linarith)
      linarith

/-- For `c = 1` and `m = 3`, `K_{1,3}` has strictly smaller `h_1` than `K_3`. -/
theorem shiftedMulLog_k13_lt_k3 :
    shiftedMulLog 1 3 + 3 * shiftedMulLog 1 1 < 3 * shiftedMulLog 1 2 := by
  simp only [shiftedMulLog_def]
  norm_num [log_four_eq]
  have hlt := log_linear_lt (a2 := 14) (b3 := 9) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 3`, `P_4` has strictly smaller `h_1` than `K_{1,3}`. -/
theorem shiftedMulLog_p4_lt_k13 :
    2 * shiftedMulLog 1 2 + 2 * shiftedMulLog 1 1 <
      shiftedMulLog 1 3 + 3 * shiftedMulLog 1 1 := by
  have h := shiftedMulLog_add_one_add_sub_one_lt_nonneg (c := 1) (a := 2) (b := 2)
    zero_le_one (by norm_num) le_rfl
  norm_num at h
  linarith

/-- For `c = 1` and `m = 4`, the degree-`[3, 2, 2, 1]` branch is beaten by `K_{1,4}`. -/
theorem shiftedMulLog_m4_branch_lt :
    shiftedMulLog 1 3 + 2 * shiftedMulLog 1 2 + shiftedMulLog 1 1 <
      shiftedMulLog 1 4 + 4 * shiftedMulLog 1 1 := by
  simp only [shiftedMulLog_def]
  norm_num [log_four_eq]
  have hlt := log_linear_lt (a2 := 2) (a3 := 6) (b5 := 5) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 4`, `C_4` has strictly smaller `h_1` than `K_{1,4}`. -/
theorem shiftedMulLog_c4_lt_k14 :
    4 * shiftedMulLog 1 2 < shiftedMulLog 1 4 + 4 * shiftedMulLog 1 1 := by
  simp only [shiftedMulLog_def]
  norm_num
  have hlt := log_linear_lt (a3 := 12) (b2 := 8) (b5 := 5) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 5`, `C_5` has strictly smaller `h_1` than `K_{1,5}`. -/
theorem shiftedMulLog_c5_lt_k15 :
    5 * shiftedMulLog 1 2 < shiftedMulLog 1 5 + 5 * shiftedMulLog 1 1 := by
  simp only [shiftedMulLog_def]
  norm_num [log_six_eq]
  have hlt := log_linear_lt (a3 := 9) (b2 := 16) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 5`, `K_4^-` and `K_{1,5}` have equal `h_1` value. -/
theorem shiftedMulLog_k4minus_eq_k15 :
    2 * shiftedMulLog 1 3 + 2 * shiftedMulLog 1 2 = shiftedMulLog 1 5 + 5 * shiftedMulLog 1 1 := by
  simp only [shiftedMulLog_def]
  norm_num [log_four_eq, log_six_eq]
  ring

/-- For `c = 1` and `m = 6`, `K_{1,6}` has strictly smaller `h_1` than `K_4`. -/
theorem shiftedMulLog_k16_lt_k4 :
    shiftedMulLog 1 6 + 6 * shiftedMulLog 1 1 < 4 * shiftedMulLog 1 3 := by
  simp only [shiftedMulLog_def]
  norm_num [log_four_eq]
  have hlt := log_linear_lt (a7 := 7) (b2 := 20) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 6`, the `b = 2` reduction via `K_{1,4}` is beaten by `K_4`. -/
theorem shiftedMulLog_k14_add_lhs_6_2_lt_k4 :
    shiftedMulLog 1 4 + 4 * shiftedMulLog 1 1 + lhsBound 6 2 1 < 4 * shiftedMulLog 1 3 := by
  rw [lhsBound_def, deltaShiftedMulLog_def]
  simp only [shiftedMulLog_def]
  have hdiv1 : ((6 : ℝ) + 2 * (2 - 1) / 2) / 2 + 1 = 9 / 2 := by norm_num
  have hdiv2 : ((6 : ℝ) + 2 * (2 - 1) / 2) / 2 - 1 + 1 = 7 / 2 := by norm_num
  rw [hdiv1, hdiv2, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  norm_num [Real.log_one, log_four_eq, log_nine_eq]
  have hlt := log_linear_lt (a3 := 21) (a5 := 5) (b2 := 26) (b7 := 7) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 7`, `K_4` plus a pendant edge is beaten by `K_{1,7}`. -/
theorem shiftedMulLog_k4_pendant_lt_k17 :
    4 * shiftedMulLog 1 3 + shiftedMulLog 1 1 + deltaShiftedMulLog 1 4 <
      shiftedMulLog 1 7 + 7 * shiftedMulLog 1 1 := by
  rw [deltaShiftedMulLog_def]
  simp only [shiftedMulLog_def]
  norm_num [log_four_eq, log_eight_eq]
  have hlt := log_linear_lt (a5 := 5) (b2 := 12) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 7`, the `b = 2` reduction via `K_4^-` is beaten by `K_{1,7}`. -/
theorem shiftedMulLog_k4minus_add_lhs_7_2_lt_k17 :
    2 * shiftedMulLog 1 3 + 2 * shiftedMulLog 1 2 + lhsBound 7 2 1 <
      shiftedMulLog 1 7 + 7 * shiftedMulLog 1 1 := by
  rw [lhsBound_def, deltaShiftedMulLog_def]
  simp only [shiftedMulLog_def]
  norm_num [log_four_eq, log_eight_eq]
  have hlt := log_linear_lt (a3 := 9) (a5 := 10) (b2 := 38) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 7`, the `b = 3` reduction via `K_{1,4}` is beaten by `K_{1,7}`. -/
theorem shiftedMulLog_k14_add_lhs_7_3_lt_k17 :
    shiftedMulLog 1 4 + 4 * shiftedMulLog 1 1 + lhsBound 7 3 1 <
      shiftedMulLog 1 7 + 7 * shiftedMulLog 1 1 := by
  rw [lhsBound_def, deltaShiftedMulLog_def]
  simp only [shiftedMulLog_def]
  have hdiv1 : ((7 : ℝ) + 3 * (3 - 1) / 2) / 3 + 1 = 13 / 3 := by norm_num
  have hdiv2 : ((7 : ℝ) + 3 * (3 - 1) / 2) / 3 - 1 + 1 = 10 / 3 := by norm_num
  rw [hdiv1, hdiv2, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  norm_num [Real.log_one, log_four_eq, log_eight_eq, log_ten_eq]
  have hlt := log_linear_lt (a13 := 13) (b2 := 32) (b3 := 3) (b5 := 5) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 8`, the `b = 2` reduction via `K_4` is beaten by `K_{1,8}`. -/
theorem shiftedMulLog_k4_add_lhs_8_2_lt_k18 :
    4 * shiftedMulLog 1 3 + lhsBound 8 2 1 < shiftedMulLog 1 8 + 8 * shiftedMulLog 1 1 := by
  rw [lhsBound_def, deltaShiftedMulLog_def]
  simp only [shiftedMulLog_def]
  have hdiv1 : ((8 : ℝ) + 2 * (2 - 1) / 2) / 2 + 1 = 11 / 2 := by norm_num
  have hdiv2 : ((8 : ℝ) + 2 * (2 - 1) / 2) / 2 - 1 + 1 = 9 / 2 := by norm_num
  rw [hdiv1, hdiv2, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  norm_num [Real.log_one, log_four_eq, log_nine_eq]
  have hlt := log_linear_lt (a2 := 14) (a11 := 11) (b3 := 33) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 8`, the `b = 3` reduction via `K_4^-` is beaten by `K_{1,8}`. -/
theorem shiftedMulLog_k4minus_add_lhs_8_3_lt_k18 :
    2 * shiftedMulLog 1 3 + 2 * shiftedMulLog 1 2 + lhsBound 8 3 1 <
      shiftedMulLog 1 8 + 8 * shiftedMulLog 1 1 := by
  rw [lhsBound_def, deltaShiftedMulLog_def]
  simp only [shiftedMulLog_def]
  have hdiv1 : ((8 : ℝ) + 3 * (3 - 1) / 2) / 3 + 1 = 14 / 3 := by norm_num
  have hdiv2 : ((8 : ℝ) + 3 * (3 - 1) / 2) / 3 - 1 + 1 = 11 / 3 := by norm_num
  rw [hdiv1, hdiv2, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  norm_num [Real.log_one, log_four_eq, log_nine_eq, log_fourteen_eq]
  have hlt := log_linear_lt (a2 := 22) (a7 := 14) (b3 := 15) (b11 := 11) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 9`, the `b = 3` reduction via `K_4` is beaten by `K_{1,9}`. -/
theorem shiftedMulLog_k4_add_lhs_9_3_lt_k19 :
    4 * shiftedMulLog 1 3 + lhsBound 9 3 1 < shiftedMulLog 1 9 + 9 * shiftedMulLog 1 1 := by
  rw [lhsBound_def, deltaShiftedMulLog_def]
  simp only [shiftedMulLog_def]
  norm_num [log_four_eq, log_ten_eq]
  have hlt := log_linear_lt (a5 := 5) (b2 := 12) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `c = 1` and `m = 10`, the `b = 4` reduction via `K_4` is beaten by `K_{1,10}`. -/
theorem shiftedMulLog_k4_add_lhs_10_4_lt_k110 :
    4 * shiftedMulLog 1 3 + lhsBound 10 4 1 < shiftedMulLog 1 10 + 10 * shiftedMulLog 1 1 := by
  rw [lhsBound_def, deltaShiftedMulLog_def]
  simp only [shiftedMulLog_def]
  norm_num [log_four_eq]
  have hlt := log_linear_lt (a5 := 25) (b2 := 20) (b11 := 11) (h := by norm_num)
  norm_num at hlt
  linarith

end SmallSizeAnalytic

end Papers.arxiv_2205_03357
