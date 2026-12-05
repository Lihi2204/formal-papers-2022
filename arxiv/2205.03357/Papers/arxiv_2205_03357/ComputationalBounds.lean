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

public import Papers.arxiv_2205_03357.Potential

/-!
# Computational Bounds and Monotonicity Claims (Section 4 & Appendix B)

Analytic bounds comparing `lhsBound`, `rhsBound`, `llBound`, and `rlBound` (`Claim 9`, `Claim 10` /
Appendix B `Claim 12`, `Claim 11` small cases, and the unified `lhsBound_lt_rhsBound` inequality),
plus shared logarithmic reduction helpers (`log_four_eq`, `log_six_eq`, `log_eight_eq`,
`log_nine_eq`, `log_ten_eq`, `log_fourteen_eq`, `log_linear_lt`) in
`namespace Papers.arxiv_2205_03357`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2205_03357

section BoundsContinuityAndIdentities

/-- For fixed `b` and `c`, `m ↦ lhsBound m b c` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_lhsBound (b c : ℝ) : Continuous (fun m ↦ lhsBound m b c) := by
  have heq : (fun m : ℝ ↦ lhsBound m b c) = fun m ↦
      shiftedMulLog c b - shiftedMulLog c 0 +
        b * deltaShiftedMulLog c ((m + b * (b - 1) / 2) / b) :=
    funext (fun m ↦ lhsBound_def m b c)
  rw [heq]
  exact continuous_const.add (continuous_const.mul
    ((continuous_deltaShiftedMulLog c).comp ((continuous_id.add continuous_const).div_const b)))

/-- For fixed `b` and `c`, `m ↦ rhsBound m b c` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_rhsBound (b c : ℝ) : Continuous (fun m ↦ rhsBound m b c) := by
  have heq : (fun m : ℝ ↦ rhsBound m b c) = fun m ↦
      shiftedMulLog c m - shiftedMulLog c (m - b) +
        b * (shiftedMulLog c 1 - shiftedMulLog c 0) :=
    funext (fun m ↦ rhsBound_def m b c)
  rw [heq]
  exact ((continuous_shiftedMulLog c).sub
    ((continuous_shiftedMulLog c).comp (continuous_id.sub continuous_const))).add continuous_const

/-- For fixed `c`, `b ↦ llBound b c` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_llBound (c : ℝ) : Continuous (fun b ↦ llBound b c) := by
  have heq : (fun b : ℝ ↦ llBound b c) = fun b ↦
      (b + 1) * shiftedMulLog c b - shiftedMulLog c 0 - b * shiftedMulLog c (b - 1) :=
    funext (fun b ↦ llBound_def b c)
  rw [heq]
  exact (((continuous_id.add continuous_const).mul (continuous_shiftedMulLog c)).sub
    continuous_const).sub
    (continuous_id.mul ((continuous_shiftedMulLog c).comp (continuous_id.sub continuous_const)))

/-- For fixed `c`, `b ↦ rlBound b c` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_rlBound (c : ℝ) : Continuous (fun b ↦ rlBound b c) := by
  have heq : (fun b : ℝ ↦ rlBound b c) = fun b ↦
      shiftedMulLog c (b * (b + 1) / 2) - shiftedMulLog c (b * (b - 1) / 2) +
        b * (shiftedMulLog c 1 - shiftedMulLog c 0) :=
    funext (fun b ↦ rlBound_def b c)
  rw [heq]
  have h1 : Continuous (fun b : ℝ ↦ b * (b + 1) / 2) :=
    (continuous_id.mul (continuous_id.add continuous_const)).div_const 2
  have h2 : Continuous (fun b : ℝ ↦ b * (b - 1) / 2) :=
    (continuous_id.mul (continuous_id.sub continuous_const)).div_const 2
  exact ((continuous_shiftedMulLog c).comp h1 |>.sub ((continuous_shiftedMulLog c).comp h2)).add
    (continuous_id.mul continuous_const)

/-- At `m = b * (b + 1) / 2`, `lhsBound` reduces to `llBound`. -/
theorem lhsBound_choose_eq_llBound (b c : ℝ) :
    lhsBound (b * (b + 1) / 2) b c = llBound b c := by
  rw [lhsBound_def, llBound_def]
  by_cases hb : b = 0
  · subst hb
    ring
  · have harg : (b * (b + 1) / 2 + b * (b - 1) / 2) / b = b := by
      field_simp
      ring
    rw [harg, deltaShiftedMulLog_def]
    ring

/-- At `m = b * (b + 1) / 2`, `rhsBound` reduces to `rlBound`. -/
theorem rhsBound_choose_eq_rlBound (b c : ℝ) :
    rhsBound (b * (b + 1) / 2) b c = rlBound b c := by
  rw [rhsBound_def, rlBound_def]
  have harg : b * (b + 1) / 2 - b = b * (b - 1) / 2 := by ring
  rw [harg]

/-- Real cast identity for `Nat.choose b 2`. -/
theorem cast_choose_two (b : ℕ) :
    ((b.choose 2 : ℕ) : ℝ) = (b : ℝ) * ((b : ℝ) - 1) / 2 := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

end BoundsContinuityAndIdentities

section SharedAnalyticHelpers

/-- Interval integrability of `t ↦ Real.log (t + x)` on `[a, b]` when `a ≤ b` and `0 < a + x`. -/
theorem intervalIntegrable_log_add {a b x : ℝ} (hab : a ≤ b) (hx : 0 < a + x) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (t + x)) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
  refine Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦ ?_
  change t + x ≠ 0
  have := ht.1
  linarith

/-- Positivity of `∫ t in (c - 1)..c, f t` when `f t = log (p t) - log (q t)` with `0 < q ≤ p`
on `[c - 1, c]` and `q < p` at some point. -/
theorem integral_pos_of_log_ratio {c : ℝ} {f p q : ℝ → ℝ}
    (hf_eq : ∀ t ∈ Set.Icc (c - 1) c, f t = Real.log (p t) - Real.log (q t))
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hq_pos : ∀ t ∈ Set.Icc (c - 1) c, 0 < q t)
    (hpq_le : ∀ t ∈ Set.Icc (c - 1) c, q t ≤ p t)
    (hpq_lt : ∃ t ∈ Set.Icc (c - 1) c, q t < p t) :
    0 < ∫ t in (c - 1)..c, f t := by
  have hp_pos : ∀ t ∈ Set.Icc (c - 1) c, 0 < p t :=
    fun t ht ↦ lt_of_lt_of_le (hq_pos t ht) (hpq_le t ht)
  have hcont : ContinuousOn f (Set.Icc (c - 1) c) :=
    ((Real.continuousOn_log.comp hp_cont.continuousOn fun t ht ↦ (hp_pos t ht).ne').sub
      (Real.continuousOn_log.comp hq_cont.continuousOn fun t ht ↦ (hq_pos t ht).ne')).congr
      hf_eq
  refine intervalIntegral.integral_pos (by linarith) hcont (fun t ht ↦ ?_) ?_
  · rw [hf_eq t (Set.Ioc_subset_Icc_self ht), sub_nonneg]
    exact Real.log_le_log (hq_pos t (Set.Ioc_subset_Icc_self ht))
      (hpq_le t (Set.Ioc_subset_Icc_self ht))
  · rcases hpq_lt with ⟨t, ht, hlt⟩
    refine ⟨t, ht, ?_⟩
    rw [hf_eq t ht, sub_pos]
    exact Real.log_lt_log (hq_pos t ht) hlt

theorem log_four_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

theorem log_six_eq : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_eight_eq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num

theorem log_nine_eq : Real.log (9 : ℝ) = 2 * Real.log 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num

theorem log_ten_eq : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_fourteen_eq : Real.log (14 : ℝ) = Real.log 2 + Real.log 7 := by
  rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_linear_lt (a2 a3 a5 a7 a11 a13 b2 b3 b5 b7 b11 b13 : ℕ := 0)
    (h : 2 ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13 <
      2 ^ b2 * 3 ^ b3 * 5 ^ b5 * 7 ^ b7 * 11 ^ b11 * 13 ^ b13) :
    (a2 : ℝ) * Real.log 2 + (a3 : ℝ) * Real.log 3 + (a5 : ℝ) * Real.log 5 +
      (a7 : ℝ) * Real.log 7 + (a11 : ℝ) * Real.log 11 + (a13 : ℝ) * Real.log 13 <
    (b2 : ℝ) * Real.log 2 + (b3 : ℝ) * Real.log 3 + (b5 : ℝ) * Real.log 5 +
      (b7 : ℝ) * Real.log 7 + (b11 : ℝ) * Real.log 11 + (b13 : ℝ) * Real.log 13 := by
  have hreal : ((2 : ℝ) ^ a2 * 3 ^ a3 * 5 ^ a5 * 7 ^ a7 * 11 ^ a11 * 13 ^ a13) <
      ((2 : ℝ) ^ b2 * 3 ^ b3 * 5 ^ b5 * 7 ^ b7 * 11 ^ b11 * 13 ^ b13) := by
    exact_mod_cast h
  have hlog := Real.log_lt_log (by positivity) hreal
  repeat rw [Real.log_mul (by positivity) (by positivity)] at hlog
  simp only [Real.log_pow] at hlog
  exact hlog

end SharedAnalyticHelpers

section Claim8MonotonicityInM

/-- When `2 ≤ b` and `1 ≤ c`, `m ↦ rhsBound m b c - lhsBound m b c` is strictly increasing on
`Set.Ioi (b - c)` (`Claim 9`). -/
theorem strictMonoOn_rhsBound_sub_lhsBound {b c : ℝ} (hb : 2 ≤ b) (hc : 1 ≤ c) :
    StrictMonoOn (fun m ↦ rhsBound m b c - lhsBound m b c) (Set.Ioi (b - c)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (b - c))
    ((continuous_rhsBound b c).sub (continuous_lhsBound b c)).continuousOn fun m hm ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hm
  have hb_pos : 0 < b := by linarith
  have hm_c : 0 < m + c := by linarith
  have hmb_c : 0 < m - b + c := by linarith
  have hz_diff : 0 < b * (b - 1) / 2 + (b - 1) * c := by nlinarith
  have hz_gt : m + c < m + b * (b - 1) / 2 + b * c := by linarith
  have hzb_pos : 0 < m + b * (b - 1) / 2 + b * c - b := by linarith
  have hz_pos : 0 < m + b * (b - 1) / 2 + b * c := by linarith
  let u : ℝ → ℝ := fun x ↦ (x + b * (b - 1) / 2) / b
  have hu : HasDerivAt u (1 / b) m := by
    simpa only [one_div] using ((hasDerivAt_id' m).add_const (b * (b - 1) / 2)).div_const b
  have hu_c : u m + c = (m + b * (b - 1) / 2 + b * c) / b := by
    dsimp [u]; field_simp
  have hu_c1 : u m + c - 1 = (m + b * (b - 1) / 2 + b * c - b) / b := by
    dsimp [u]; field_simp
  have hd_r : HasDerivAt (fun x ↦ rhsBound x b c)
      (Real.log (m + c) - Real.log (m - b + c)) m := by
    have heq : (fun x ↦ rhsBound x b c) = fun x ↦
        shiftedMulLog c x - shiftedMulLog c (x - b) +
          b * (shiftedMulLog c 1 - shiftedMulLog c 0) :=
      funext (fun x ↦ rhsBound_def x b c)
    rw [heq]
    have hd1 := hasDerivAt_shiftedMulLog hm_c.ne'
    have hd2 := (hasDerivAt_shiftedMulLog (show (m - b) + c ≠ 0 by linarith)).comp m
      ((hasDerivAt_id' m).sub_const b)
    have hsub := (hd1.fun_sub hd2).add_const (b * (shiftedMulLog c 1 - shiftedMulLog c 0))
    have harg : (m - b) + c = m - b + c := by ring
    simpa only [Function.comp_def, mul_one, harg,
      show Real.log (m + c) + 1 - (Real.log (m - b + c) + 1) =
        Real.log (m + c) - Real.log (m - b + c) by ring] using hsub
  have hd_l : HasDerivAt (fun x ↦ lhsBound x b c)
      (Real.log (u m + c) - Real.log (u m + c - 1)) m := by
    have heq : (fun x ↦ lhsBound x b c) = fun x ↦
        shiftedMulLog c b - shiftedMulLog c 0 + b * deltaShiftedMulLog c (u x) :=
      funext (fun x ↦ lhsBound_def x b c)
    rw [heq]
    have hd_delta := hasDerivAt_deltaShiftedMulLog
      (by rw [hu_c]; exact (div_pos hz_pos hb_pos).ne')
      (by rw [hu_c1]; exact (div_pos hzb_pos hb_pos).ne')
    have hd_comp := (hd_delta.comp m hu).const_mul b
    have hconst := hd_comp.const_add (shiftedMulLog c b - shiftedMulLog c 0)
    have hcoef : b * ((Real.log (u m + c) - Real.log (u m + c - 1)) * (1 / b)) =
        Real.log (u m + c) - Real.log (u m + c - 1) := by field_simp
    simpa only [Function.comp_def, hcoef] using hconst
  rw [(hd_r.fun_sub hd_l).deriv, sub_pos]
  have hy_sub : 0 < (m + c) - b := by linarith
  have hquot : (m + b * (b - 1) / 2 + b * c) / (m + b * (b - 1) / 2 + b * c - b) <
      (m + c) / ((m + c) - b) := by
    rw [div_lt_div_iff₀ hzb_pos hy_sub]
    nlinarith
  have hlog_y : Real.log (m + c) - Real.log ((m + c) - b) =
      Real.log ((m + c) / ((m + c) - b)) := by
    rw [Real.log_div hm_c.ne' hy_sub.ne']
  have hlog_z : Real.log (u m + c) - Real.log (u m + c - 1) =
      Real.log ((m + b * (b - 1) / 2 + b * c) / (m + b * (b - 1) / 2 + b * c - b)) := by
    rw [hu_c1, hu_c, Real.log_div hz_pos.ne' hb_pos.ne', Real.log_div hzb_pos.ne' hb_pos.ne',
      Real.log_div hz_pos.ne' hzb_pos.ne']
    ring
  rw [show m - b + c = (m + c) - b by ring, hlog_y, hlog_z]
  exact Real.log_lt_log (div_pos hz_pos hzb_pos) hquot

/-- When `2 ≤ b` and `1 ≤ c`, `m ↦ rhsBound m b c - lhsBound m b c` is strictly increasing on
`Set.Ici (b * (b + 1) / 2)`. -/
theorem strictMonoOn_rhsBound_sub_lhsBound_Ici {b c : ℝ} (hb : 2 ≤ b) (hc : 1 ≤ c) :
    StrictMonoOn (fun m ↦ rhsBound m b c - lhsBound m b c) (Set.Ici (b * (b + 1) / 2)) := by
  refine (strictMonoOn_rhsBound_sub_lhsBound hb hc).mono (Set.Ici_subset_Ioi.2 ?_)
  nlinarith

end Claim8MonotonicityInM

section Claim9AndAppendixB

private noncomputable def derivJ1 (b c : ℝ) : ℝ :=
  (2 * b - 1) / 2 *
    (Real.log (b * (b + 1) / 2 + c) - Real.log (b * (b - 1) / 2 + c) -
      2 * Real.log (b + c) + 2 * Real.log (b + c - 1))

private noncomputable def derivJ2 (b c : ℝ) : ℝ :=
  c * (Real.log (c + 1) - Real.log c - Real.log (b + c) + Real.log (b + c - 1))

private noncomputable def derivJ3 (b c : ℝ) : ℝ :=
  Real.log (b * (b + 1) / 2 + c) + Real.log (c + 1) - 2 * Real.log (b + c)

private lemma hasDerivAt_rlBound_sub_llBound {b c : ℝ} (hb : 1 < b) (hc : 1 ≤ c) :
    HasDerivAt (fun x ↦ rlBound x c - llBound x c)
      (derivJ1 b c + derivJ2 b c + derivJ3 b c) b := by
  have hp1_pos : 0 < b * (b + 1) / 2 + c := by nlinarith
  have hp2_pos : 0 < b * (b - 1) / 2 + c := by nlinarith
  have hbc_pos : 0 < b + c := by linarith
  have hbc1_pos : 0 < b + c - 1 := by linarith
  have hg1 : HasDerivAt (fun x : ℝ ↦ x * (x + 1) / 2) ((2 * b + 1) / 2) b := by
    have h := ((hasDerivAt_id' b).fun_mul ((hasDerivAt_id' b).add_const 1)).div_const 2
    simpa only [show (1 * (b + 1) + b * 1) / 2 = (2 * b + 1) / 2 by ring] using h
  have hg2 : HasDerivAt (fun x : ℝ ↦ x * (x - 1) / 2) ((2 * b - 1) / 2) b := by
    have h := ((hasDerivAt_id' b).fun_mul ((hasDerivAt_id' b).sub_const 1)).div_const 2
    simpa only [show (1 * (b - 1) + b * 1) / 2 = (2 * b - 1) / 2 by ring] using h
  have hd_rl : HasDerivAt (fun x ↦ rlBound x c)
      ((Real.log (b * (b + 1) / 2 + c) + 1) * ((2 * b + 1) / 2) -
        (Real.log (b * (b - 1) / 2 + c) + 1) * ((2 * b - 1) / 2) +
        (shiftedMulLog c 1 - shiftedMulLog c 0)) b := by
    have heq : (fun x ↦ rlBound x c) = fun x ↦
        shiftedMulLog c (x * (x + 1) / 2) - shiftedMulLog c (x * (x - 1) / 2) +
          x * (shiftedMulLog c 1 - shiftedMulLog c 0) :=
      funext (fun x ↦ rlBound_def x c)
    rw [heq]
    have hd1 := (hasDerivAt_shiftedMulLog hp1_pos.ne').comp b hg1
    have hd2 := (hasDerivAt_shiftedMulLog hp2_pos.ne').comp b hg2
    have hd3 := (hasDerivAt_id' b).mul_const (shiftedMulLog c 1 - shiftedMulLog c 0)
    simpa only [Function.comp_def, one_mul] using (hd1.fun_sub hd2).fun_add hd3
  have hd_ll : HasDerivAt (fun x ↦ llBound x c)
      (shiftedMulLog c b + (b + 1) * (Real.log (b + c) + 1) -
        (shiftedMulLog c (b - 1) + b * (Real.log (b + c - 1) + 1))) b := by
    have heq : (fun x ↦ llBound x c) = fun x ↦
        (x + 1) * shiftedMulLog c x - shiftedMulLog c 0 - x * shiftedMulLog c (x - 1) :=
      funext (fun x ↦ llBound_def x c)
    rw [heq]
    have hd1 := ((hasDerivAt_id' b).add_const 1).fun_mul (hasDerivAt_shiftedMulLog hbc_pos.ne')
    have hd2 := (hasDerivAt_shiftedMulLog (show (b - 1) + c ≠ 0 by linarith)).comp b
      ((hasDerivAt_id' b).sub_const 1)
    have hd3 := (hasDerivAt_id' b).fun_mul hd2
    have harg : (b - 1) + c = b + c - 1 := by ring
    simpa only [Function.comp_def, one_mul, mul_one, harg] using
      (hd1.sub_const (shiftedMulLog c 0)).fun_sub hd3
  have hd_sub := hd_rl.fun_sub hd_ll
  convert hd_sub using 1
  rw [shiftedMulLog_def, shiftedMulLog_def, shiftedMulLog_def, shiftedMulLog_def]
  rw [show (1 : ℝ) + c = c + 1 by ring, show (0 : ℝ) + c = c by ring,
    show b - 1 + c = b + c - 1 by ring, derivJ1, derivJ2, derivJ3]
  ring

private lemma derivJ1_pos {b c : ℝ} (h : (c = 1 ∧ 4 ≤ b) ∨ (2 ≤ c ∧ 3 ≤ b)) :
    0 < derivJ1 b c := by
  have hb_pos : 0 < 2 * b - 1 := by rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith
  have ha1 : 0 < b * (b + 1) / 2 + c := by rcases h with ⟨hc, hb⟩ | ⟨hc, hb⟩ <;> nlinarith
  have ha2 : 0 < b * (b - 1) / 2 + c := by rcases h with ⟨hc, hb⟩ | ⟨hc, hb⟩ <;> nlinarith
  have hbc : 0 < b + c := by rcases h with ⟨hc, hb⟩ | ⟨hc, hb⟩ <;> linarith
  have hbc1 : 0 < b + c - 1 := by rcases h with ⟨hc, hb⟩ | ⟨hc, hb⟩ <;> linarith
  have hnum : (b * (b - 1) / 2 + c) * (b + c) ^ 2 <
      (b * (b + 1) / 2 + c) * (b + c - 1) ^ 2 := by
    have hid : 2 * ((b * (b + 1) / 2 + c) * (b + c - 1) ^ 2 -
        (b * (b - 1) / 2 + c) * (b + c) ^ 2) =
        2 * (b - 3) * b * c + 2 * (b - 2) * c ^ 2 + b + 2 * c - b ^ 2 := by ring
    rcases h with ⟨rfl, hb⟩ | ⟨hc, hb⟩
    · nlinarith
    · have hid2 : 2 * (b - 3) * b * c + 2 * (b - 2) * c ^ 2 + b + 2 * c - b ^ 2 =
          3 * (b - 3) * (b + 2) + 6 +
            (c - 2) * (2 * (b - 3) * b + 2 * (b - 2) * (c + 2) + 2) := by ring
      have hp1 : 0 ≤ (b - 3) * (b + 2) := mul_nonneg (by linarith) (by linarith)
      have hp2 : 0 ≤ (c - 2) * (2 * (b - 3) * b + 2 * (b - 2) * (c + 2) + 2) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
  have hlog := Real.log_lt_log (by positivity) hnum
  have hsplit1 : Real.log ((b * (b + 1) / 2 + c) * (b + c - 1) ^ 2) =
      Real.log (b * (b + 1) / 2 + c) + 2 * Real.log (b + c - 1) := by
    rw [Real.log_mul ha1.ne' (pow_ne_zero 2 hbc1.ne'), Real.log_pow]; ring
  have hsplit2 : Real.log ((b * (b - 1) / 2 + c) * (b + c) ^ 2) =
      Real.log (b * (b - 1) / 2 + c) + 2 * Real.log (b + c) := by
    rw [Real.log_mul ha2.ne' (pow_ne_zero 2 hbc.ne'), Real.log_pow]; ring
  rw [hsplit1, hsplit2] at hlog
  rw [derivJ1]
  exact mul_pos (div_pos hb_pos two_pos) (by linarith)

private lemma derivJ2_pos {b c : ℝ} (hb : 1 < b) (hc : 1 ≤ c) : 0 < derivJ2 b c := by
  have hc_pos : 0 < c := by linarith
  have hbc_pos : 0 < b + c := by linarith
  have hbc1_pos : 0 < b + c - 1 := by linarith
  have hnum : c * (b + c) < (c + 1) * (b + c - 1) := by nlinarith
  have hlog := Real.log_lt_log (by positivity) hnum
  rw [Real.log_mul hc_pos.ne' hbc_pos.ne', Real.log_mul (by linarith) hbc1_pos.ne'] at hlog
  rw [derivJ2]
  exact mul_pos hc_pos (by linarith)

private lemma derivJ3_nonneg {b c : ℝ} (hb : 3 ≤ b) (hc : 3 ≤ c) : 0 ≤ derivJ3 b c := by
  have ha1 : 0 < b * (b + 1) / 2 + c := by nlinarith
  have hbc : 0 < b + c := by linarith
  have hnum : (b + c) ^ 2 ≤ (b * (b + 1) / 2 + c) * (c + 1) := by
    have hid : 2 * ((b * (b + 1) / 2 + c) * (c + 1) - (b + c) ^ 2) =
        ((b - 3) * (c - 3) + 2 * (b - 3) + (c - 3)) * (b - 1) := by ring
    have hprod : 0 ≤ (b - 3) * (c - 3) := mul_nonneg (by linarith) (by linarith)
    have hmul : 0 ≤ ((b - 3) * (c - 3) + 2 * (b - 3) + (c - 3)) * (b - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hlog := Real.log_le_log (by positivity) hnum
  rw [Real.log_pow, Real.log_mul ha1.ne' (by linarith)] at hlog
  rw [derivJ3]
  push_cast at hlog
  linarith

private lemma derivJ2_add_derivJ3_one_pos {b : ℝ} (hb : 1 < b) :
    0 < derivJ2 b 1 + derivJ3 b 1 := by
  have ha1 : 0 < b * (b + 1) / 2 + 1 := by nlinarith
  have hb_pos : 0 < b := by linarith
  have hb1_pos : 0 < b + 1 := by linarith
  have hnum : (b + 1) ^ 3 < 4 * b * (b * (b + 1) / 2 + 1) := by
    have hid : 4 * b * (b * (b + 1) / 2 + 1) - (b + 1) ^ 3 = (b - 1) * (b ^ 2 + 1) := by ring
    nlinarith
  have hlog := Real.log_lt_log (by positivity) hnum
  rw [Real.log_pow, Real.log_mul (by positivity) ha1.ne', Real.log_mul (by positivity) hb_pos.ne',
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  rw [derivJ2, derivJ3]
  push_cast at hlog
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.log_one, show b + 1 - 1 = b by ring]
  linarith

private lemma derivJ2_add_derivJ3_two_three_pos {b c : ℝ} (hb : 3 ≤ b) (hc2 : 2 ≤ c)
    (hc3 : c ≤ 3) : 0 < derivJ2 b c + derivJ3 b c := by
  have hc_pos : 0 < c := by linarith
  have hc1_pos : 0 < c + 1 := by linarith
  have ha1 : 0 < b * (b + 1) / 2 + c := by nlinarith
  have hbc : 0 < b + c := by linarith
  have hbc1 : 0 < b + c - 1 := by linarith
  have hj2_ge : 2 * (Real.log (c + 1) - Real.log c - Real.log (b + c) + Real.log (b + c - 1)) ≤
      derivJ2 b c := by
    have hinner : 0 < Real.log (c + 1) - Real.log c - Real.log (b + c) + Real.log (b + c - 1) := by
      have hnum : c * (b + c) < (c + 1) * (b + c - 1) := by nlinarith
      have hlog := Real.log_lt_log (by positivity) hnum
      rw [Real.log_mul hc_pos.ne' hbc.ne', Real.log_mul hc1_pos.ne' hbc1.ne'] at hlog
      linarith
    rw [derivJ2]
    exact mul_le_mul_of_nonneg_right hc2 hinner.le
  have hc_ratio : Real.log 27 - Real.log 4 ≤ Real.log ((c + 1) ^ 3) - Real.log (c ^ 2) := by
    have hpoly : 27 * c ^ 2 ≤ 4 * (c + 1) ^ 3 := by
      have hid : 4 * (c + 1) ^ 3 - 27 * c ^ 2 = (c - 2) ^ 2 * (4 * c + 1) := by ring
      nlinarith
    have hlog := Real.log_le_log (by positivity) hpoly
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hc_pos.ne'),
      Real.log_mul (by norm_num) (pow_ne_zero 3 hc1_pos.ne')] at hlog
    linarith
  rw [Real.log_pow, Real.log_pow] at hc_ratio
  push_cast at hc_ratio
  have hbc_ratio : Real.log 4 - Real.log 5 ≤ Real.log (b + c - 1) - Real.log (b + c) := by
    have hlin : 4 * (b + c) ≤ 5 * (b + c - 1) := by linarith
    have hlog := Real.log_le_log (by positivity) hlin
    rw [Real.log_mul (by norm_num) hbc.ne', Real.log_mul (by norm_num) hbc1.ne'] at hlog
    linarith
  have hpoly_main : 25 * (b + c) ^ 2 < 108 * (b * (b + 1) / 2 + c) := by
    have hid : 108 * (b * (b + 1) / 2 + c) - 25 * (b + c) ^ 2 =
        29 * (b - 3) ^ 2 + 78 * (b - 3) + 72 + 50 * b * (3 - c) +
          (3 - c) * (25 * c - 33) := by ring
    nlinarith
  have hlog_main := Real.log_lt_log (by positivity) hpoly_main
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hbc.ne'), Real.log_pow,
    Real.log_mul (by norm_num) ha1.ne'] at hlog_main
  push_cast at hlog_main
  have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h108 : Real.log (108 : ℝ) = 2 * Real.log 2 + 3 * Real.log 3 := by
    rw [show (108 : ℝ) = 2 ^ 2 * 3 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  have h25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h27, log_four_eq] at hc_ratio
  rw [log_four_eq] at hbc_ratio
  rw [h108, h25] at hlog_main
  rw [derivJ3]
  linarith

/-- `b ↦ rlBound b 1 - llBound b 1` is strictly increasing on `Set.Ici (4 : ℝ)` (Appendix B). -/
theorem strictMonoOn_rlBound_sub_llBound_one :
    StrictMonoOn (fun b ↦ rlBound b 1 - llBound b 1) (Set.Ici (4 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 4)
    ((continuous_rlBound 1).sub (continuous_llBound 1)).continuousOn fun b hb ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hb
  rw [(hasDerivAt_rlBound_sub_llBound (by linarith) le_rfl).deriv]
  have h1 := derivJ1_pos (Or.inl ⟨rfl, hb.le⟩)
  have h23 := derivJ2_add_derivJ3_one_pos (b := b) (by linarith)
  linarith

/-- For `2 ≤ c`, `b ↦ rlBound b c - llBound b c` is strictly increasing on `Set.Ici (3 : ℝ)`
(Appendix B). -/
theorem strictMonoOn_rlBound_sub_llBound {c : ℝ} (hc : 2 ≤ c) :
    StrictMonoOn (fun b ↦ rlBound b c - llBound b c) (Set.Ici (3 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 3)
    ((continuous_rlBound c).sub (continuous_llBound c)).continuousOn fun b hb ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hb
  rw [(hasDerivAt_rlBound_sub_llBound (by linarith) (by linarith)).deriv]
  have h1 := derivJ1_pos (Or.inr ⟨hc, hb.le⟩)
  by_cases hc3 : c ≤ 3
  · have h23 := derivJ2_add_derivJ3_two_three_pos hb.le hc hc3
    linarith
  · have h2 := derivJ2_pos (b := b) (c := c) (by linarith) (by linarith)
    have h3 := derivJ3_nonneg (b := b) (c := c) hb.le (by linarith)
    linarith

/-- Base case `llBound 4 1 < rlBound 4 1`. -/
theorem llBound_four_one_lt_rlBound : llBound 4 1 < rlBound 4 1 := by
  rw [llBound_def, rlBound_def]
  simp only [shiftedMulLog_def]
  norm_num [Real.log_one, log_four_eq]
  have hlt := log_linear_lt (a5 := 25) (a7 := 7) (b2 := 40) (b11 := 11) (h := by norm_num)
  norm_num at hlt
  linarith

/-- Base case `llBound 3 c < rlBound 3 c` for all `2 ≤ c`. -/
theorem llBound_three_lt_rlBound {c : ℝ} (hc : 2 ≤ c) : llBound 3 c < rlBound 3 c := by
  rw [llBound_def, rlBound_def]
  have hdiff :
      shiftedMulLog c (3 * (3 + 1) / 2) - shiftedMulLog c (3 * (3 - 1) / 2) +
          3 * (shiftedMulLog c 1 - shiftedMulLog c 0) -
          ((3 + 1) * shiftedMulLog c 3 - shiftedMulLog c 0 - 3 * shiftedMulLog c (3 - 1)) =
        deltaShiftedMulLog c 6 + deltaShiftedMulLog c 5 + deltaShiftedMulLog c 4 +
          2 * deltaShiftedMulLog c 1 - 4 * deltaShiftedMulLog c 3 - deltaShiftedMulLog c 2 := by
    simp only [deltaShiftedMulLog_def]; norm_num; ring
  rw [← sub_pos, hdiff]
  simp only [deltaShiftedMulLog_eq_one_add_integral_shift]
  have hI6 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 6) (by linarith) (by linarith)
  have hI5 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 5) (by linarith) (by linarith)
  have hI4 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 4) (by linarith) (by linarith)
  have hI3 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 3) (by linarith) (by linarith)
  have hI2 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 2) (by linarith) (by linarith)
  have hI1 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 1) (by linarith) (by linarith)
  have hint :
      (1 + ∫ t in (c - 1)..c, Real.log (t + 6)) + (1 + ∫ t in (c - 1)..c, Real.log (t + 5)) +
          (1 + ∫ t in (c - 1)..c, Real.log (t + 4)) +
          2 * (1 + ∫ t in (c - 1)..c, Real.log (t + 1)) -
          4 * (1 + ∫ t in (c - 1)..c, Real.log (t + 3)) -
          (1 + ∫ t in (c - 1)..c, Real.log (t + 2)) =
        ∫ t in (c - 1)..c,
          (Real.log (t + 6) + Real.log (t + 5) + Real.log (t + 4) +
            2 * Real.log (t + 1) - 4 * Real.log (t + 3) - Real.log (t + 2)) := by
    rw [intervalIntegral.integral_sub
      ((((hI6.add hI5).add hI4).add (hI1.const_mul 2)).sub (hI3.const_mul 4)) hI2,
      intervalIntegral.integral_sub
        (((hI6.add hI5).add hI4).add (hI1.const_mul 2)) (hI3.const_mul 4),
      intervalIntegral.integral_add ((hI6.add hI5).add hI4) (hI1.const_mul 2),
      intervalIntegral.integral_add (hI6.add hI5) hI4,
      intervalIntegral.integral_add hI6 hI5]
    simp only [intervalIntegral.integral_const_mul]
    ring
  rw [hint]
  refine integral_pos_of_log_ratio (p := fun t ↦ (t + 6) * (t + 5) * (t + 4) * (t + 1) ^ 2)
    (q := fun t ↦ (t + 3) ^ 4 * (t + 2)) (fun t ht ↦ ?_) (by fun_prop) (by fun_prop)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_
  · have ht1 : 1 ≤ t := by linarith [ht.1]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  · have ht1 : 1 ≤ t := by linarith [ht.1]
    positivity
  · have ht1 : 1 ≤ t := by linarith [ht.1]
    have hid : (t + 6) * (t + 5) * (t + 4) * (t + 1) ^ 2 - (t + 3) ^ 4 * (t + 2) =
        3 * t ^ 4 + 27 * t ^ 3 + (67 * t ^ 2 - 42) + 17 * t := by ring
    nlinarith
  · refine ⟨c, ⟨by linarith, le_rfl⟩, ?_⟩
    have hid : (c + 6) * (c + 5) * (c + 4) * (c + 1) ^ 2 - (c + 3) ^ 4 * (c + 2) =
        3 * c ^ 4 + 27 * c ^ 3 + (67 * c ^ 2 - 42) + 17 * c := by ring
    nlinarith

/-- Concavity proof of `llBound b c < rlBound b c` for `b : ℕ` with `3 ≤ b` and `4 ≤ c`. -/
theorem llBound_lt_rlBound_of_four_le_c {b : ℕ} {c : ℝ} (hb : 3 ≤ b) (hc : 4 ≤ c) :
    llBound b c < rlBound b c := by
  have hb_real : (3 : ℝ) ≤ b := by exact_mod_cast hb
  let s : ℝ := (b : ℝ) * ((b : ℝ) - 1) / 2
  have hs : 0 < s := by dsimp [s]; nlinarith
  have hrl_sum : rlBound b c =
      (∑ i ∈ Finset.range b, deltaShiftedMulLog c (s + ((i : ℝ) + 1))) +
        (b : ℝ) * deltaShiftedMulLog c 1 := by
    rw [rlBound_def]
    have htel : ∑ i ∈ Finset.range b, deltaShiftedMulLog c (s + ((i : ℝ) + 1)) =
        shiftedMulLog c ((b : ℝ) * ((b : ℝ) + 1) / 2) - shiftedMulLog c s := by
      have hsub : ∀ i : ℕ, deltaShiftedMulLog c (s + ((i : ℝ) + 1)) =
          shiftedMulLog c (s + ((i + 1 : ℕ) : ℝ)) - shiftedMulLog c (s + (i : ℝ)) := by
        intro i; rw [deltaShiftedMulLog_def]; push_cast; ring_nf
      simp_rw [hsub]
      rw [Finset.sum_range_sub (fun i ↦ shiftedMulLog c (s + (i : ℝ))) b]
      have htop : s + (b : ℝ) = (b : ℝ) * ((b : ℝ) + 1) / 2 := by dsimp [s]; ring
      rw [htop, Nat.cast_zero, add_zero]
    rw [htel, deltaShiftedMulLog_def, show (1 : ℝ) - 1 = 0 by ring]
  have hll_sum : llBound b c =
      (b : ℝ) * deltaShiftedMulLog c b +
        ∑ i ∈ Finset.range b, deltaShiftedMulLog c ((i : ℝ) + 1) := by
    rw [llBound_def]
    have htel : ∑ i ∈ Finset.range b, deltaShiftedMulLog c ((i : ℝ) + 1) =
        shiftedMulLog c b - shiftedMulLog c 0 := by
      have hsub : ∀ i : ℕ, deltaShiftedMulLog c ((i : ℝ) + 1) =
          shiftedMulLog c ((i + 1 : ℕ) : ℝ) - shiftedMulLog c (i : ℝ) := by
        intro i; rw [deltaShiftedMulLog_def]; push_cast; ring_nf
      simp_rw [hsub]
      rw [Finset.sum_range_sub (fun i ↦ shiftedMulLog c (i : ℝ)) b, Nat.cast_zero]
    rw [htel, deltaShiftedMulLog_def]; ring
  have hanti := strictAntiOn_deltaShiftedMulLog_add_sub (c := c) hs
  have hsum_lt :
      (b : ℝ) * (deltaShiftedMulLog c (b + s) - deltaShiftedMulLog c b) <
        ∑ i ∈ Finset.range b,
          (deltaShiftedMulLog c ((i : ℝ) + 1 + s) - deltaShiftedMulLog c ((i : ℝ) + 1)) := by
    have hconst : (b : ℝ) * (deltaShiftedMulLog c (b + s) - deltaShiftedMulLog c b) =
        ∑ _i ∈ Finset.range b, (deltaShiftedMulLog c (b + s) - deltaShiftedMulLog c b) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_lt_sum ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      have hi1 : (i : ℝ) + 1 ≤ b := by exact_mod_cast hi
      have hmem1 : (i : ℝ) + 1 ∈ Set.Ici (1 - c) := by change 1 - c ≤ (i : ℝ) + 1; linarith
      have hmem2 : (b : ℝ) ∈ Set.Ici (1 - c) := by change 1 - c ≤ (b : ℝ); linarith
      rcases eq_or_lt_of_le hi1 with heq | hlt
      · rw [heq]
      · exact (hanti hmem1 hmem2 hlt).le
    · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      have hmem1 : ((0 : ℝ) + 1) ∈ Set.Ici (1 - c) := by change 1 - c ≤ (0 : ℝ) + 1; linarith
      have hmem2 : (b : ℝ) ∈ Set.Ici (1 - c) := by change 1 - c ≤ (b : ℝ); linarith
      simpa using hanti hmem1 hmem2 (by linarith)
  have hsum_eq :
      ∑ i ∈ Finset.range b,
          (deltaShiftedMulLog c (s + ((i : ℝ) + 1)) - deltaShiftedMulLog c ((i : ℝ) + 1)) =
        ∑ i ∈ Finset.range b,
          (deltaShiftedMulLog c ((i : ℝ) + 1 + s) - deltaShiftedMulLog c ((i : ℝ) + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [add_comm s]
  have hstep1 :
      (b : ℝ) * (deltaShiftedMulLog c ((b : ℝ) * ((b : ℝ) + 1) / 2) + deltaShiftedMulLog c 1 -
          2 * deltaShiftedMulLog c b) <
        rlBound b c - llBound b c := by
    rw [hrl_sum, hll_sum]
    have hdiff : (∑ i ∈ Finset.range b, deltaShiftedMulLog c (s + ((i : ℝ) + 1))) +
          (b : ℝ) * deltaShiftedMulLog c 1 -
          ((b : ℝ) * deltaShiftedMulLog c b +
            ∑ i ∈ Finset.range b, deltaShiftedMulLog c ((i : ℝ) + 1)) =
        (∑ i ∈ Finset.range b,
            (deltaShiftedMulLog c (s + ((i : ℝ) + 1)) - deltaShiftedMulLog c ((i : ℝ) + 1))) -
          (b : ℝ) * (deltaShiftedMulLog c b - deltaShiftedMulLog c 1) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdiff, hsum_eq]
    have hbs : b + s = (b : ℝ) * ((b : ℝ) + 1) / 2 := by dsimp [s]; ring
    rw [hbs] at hsum_lt
    linarith
  have hcomb_pos :
      0 < deltaShiftedMulLog c ((b : ℝ) * ((b : ℝ) + 1) / 2) + deltaShiftedMulLog c 1 -
        2 * deltaShiftedMulLog c b := by
    simp only [deltaShiftedMulLog_eq_one_add_integral_shift]
    have hIm := intervalIntegrable_log_add (a := c - 1) (b := c)
      (x := (b : ℝ) * ((b : ℝ) + 1) / 2) (by linarith) (by nlinarith)
    have hI1 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 1)
      (by linarith) (by linarith)
    have hIb := intervalIntegrable_log_add (a := c - 1) (b := c) (x := b)
      (by linarith) (by linarith)
    have hint :
        (1 + ∫ t in (c - 1)..c, Real.log (t + (b : ℝ) * ((b : ℝ) + 1) / 2)) +
            (1 + ∫ t in (c - 1)..c, Real.log (t + 1)) -
            2 * (1 + ∫ t in (c - 1)..c, Real.log (t + b)) =
          ∫ t in (c - 1)..c,
            (Real.log (t + (b : ℝ) * ((b : ℝ) + 1) / 2) + Real.log (t + 1) -
              2 * Real.log (t + b)) := by
      rw [intervalIntegral.integral_sub (hIm.add hI1) (hIb.const_mul 2),
        intervalIntegral.integral_add hIm hI1]
      simp only [intervalIntegral.integral_const_mul]; ring
    rw [hint]
    refine integral_pos_of_log_ratio (p := fun t ↦ (t + (b : ℝ) * ((b : ℝ) + 1) / 2) * (t + 1))
      (q := fun t ↦ (t + b) ^ 2) (fun t ht ↦ ?_) (by fun_prop) (by fun_prop)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_
    · have ht3 : 3 ≤ t := by linarith [ht.1]
      rw [Real.log_mul (by nlinarith) (by linarith), Real.log_pow]; push_cast; ring
    · have ht3 : 3 ≤ t := by linarith [ht.1]
      positivity
    · have ht3 : 3 ≤ t := by linarith [ht.1]
      have hid : 2 * ((t + (b : ℝ) * ((b : ℝ) + 1) / 2) * (t + 1) - (t + b) ^ 2) =
          (b - 1) * (t * (b - 2) - b) := by ring
      have htb : 0 ≤ t * (b - 2) - b := by
        have hmul_le : 3 * ((b : ℝ) - 2) ≤ t * ((b : ℝ) - 2) :=
          mul_le_mul_of_nonneg_right ht3 (by linarith)
        linarith
      have hprod : 0 ≤ ((b : ℝ) - 1) * (t * ((b : ℝ) - 2) - b) := mul_nonneg (by linarith) htb
      linarith
    · refine ⟨c, ⟨by linarith, le_rfl⟩, ?_⟩
      have hid : 2 * ((c + (b : ℝ) * ((b : ℝ) + 1) / 2) * (c + 1) - (c + b) ^ 2) =
          (b - 1) * (c * (b - 2) - b) := by ring
      have hcb : 0 < c * (b - 2) - b := by
        have hmul_le : 4 * ((b : ℝ) - 2) ≤ c * ((b : ℝ) - 2) :=
          mul_le_mul_of_nonneg_right hc (by linarith)
        linarith
      have hprod : 0 < ((b : ℝ) - 1) * (c * ((b : ℝ) - 2) - b) := mul_pos (by linarith) hcb
      linarith
  have hmul : 0 < (b : ℝ) * (deltaShiftedMulLog c ((b : ℝ) * ((b : ℝ) + 1) / 2) +
      deltaShiftedMulLog c 1 - 2 * deltaShiftedMulLog c b) := mul_pos (by linarith) hcomb_pos
  linarith

/-- For `(c = 1 ∧ 4 ≤ b)` or `(2 ≤ c ∧ 3 ≤ b)`, `llBound b c < rlBound b c` (`Claim 10` /
`Claim 12`). -/
theorem llBound_lt_rlBound {b c : ℝ} (h : (c = 1 ∧ 4 ≤ b) ∨ (2 ≤ c ∧ 3 ≤ b)) :
    llBound b c < rlBound b c := by
  rcases h with ⟨rfl, hb⟩ | ⟨hc, hb⟩
  · have h0 : 0 < rlBound 4 1 - llBound 4 1 := sub_pos.mpr llBound_four_one_lt_rlBound
    have hmono := strictMonoOn_rlBound_sub_llBound_one.monotoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb) hb
    linarith
  · have h0 : 0 < rlBound 3 c - llBound 3 c := sub_pos.mpr (llBound_three_lt_rlBound hc)
    have hmono := (strictMonoOn_rlBound_sub_llBound hc).monotoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb) hb
    linarith

end Claim9AndAppendixB

section Claim10AndUnifiedBound

/-- Base inequality `lhsBound 7 3 1 < rhsBound 7 3 1` (`Claim 11`). -/
theorem lhsBound_seven_three_one_lt : lhsBound 7 3 1 < rhsBound 7 3 1 := by
  rw [lhsBound_def, rhsBound_def, deltaShiftedMulLog_def]
  simp only [shiftedMulLog_def]
  have hdiv1 : ((7 : ℝ) + 3 * (3 - 1) / 2) / 3 + 1 = 13 / 3 := by norm_num
  have hdiv2 : ((7 : ℝ) + 3 * (3 - 1) / 2) / 3 - 1 + 1 = 10 / 3 := by norm_num
  rw [hdiv1, hdiv2, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  norm_num [Real.log_one, log_four_eq, log_eight_eq, log_ten_eq]
  have hlt := log_linear_lt (a13 := 13) (b2 := 32) (b3 := 3) (b5 := 5) (h := by norm_num)
  norm_num at hlt
  linarith

/-- Base inequality `lhsBound 7 2 1 < rhsBound 7 2 1` (`Claim 11`). -/
theorem lhsBound_seven_two_one_lt : lhsBound 7 2 1 < rhsBound 7 2 1 := by
  rw [lhsBound_def, rhsBound_def, deltaShiftedMulLog_def]
  simp only [shiftedMulLog_def]
  norm_num [Real.log_one, log_four_eq, log_six_eq, log_eight_eq]
  have hlt := log_linear_lt (a3 := 9) (a5 := 10) (b2 := 38) (h := by norm_num)
  norm_num at hlt
  linarith

/-- For `2 ≤ c`, `lhsBound 4 2 c < rhsBound 4 2 c` (`Claim 11`). -/
theorem lhsBound_four_two_lt {c : ℝ} (hc : 2 ≤ c) : lhsBound 4 2 c < rhsBound 4 2 c := by
  rw [lhsBound_def, rhsBound_def]
  have hdiff :
      shiftedMulLog c 4 - shiftedMulLog c (4 - 2) + 2 * (shiftedMulLog c 1 - shiftedMulLog c 0) -
          (shiftedMulLog c 2 - shiftedMulLog c 0 +
            2 * deltaShiftedMulLog c ((4 + 2 * (2 - 1) / 2) / 2)) =
        deltaShiftedMulLog c 4 + deltaShiftedMulLog c 3 + deltaShiftedMulLog c 1 -
          2 * deltaShiftedMulLog c (5 / 2) - deltaShiftedMulLog c 2 := by
    simp only [deltaShiftedMulLog_def]; norm_num; ring
  rw [← sub_pos, hdiff]
  simp only [deltaShiftedMulLog_eq_one_add_integral_shift]
  have hI4 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 4) (by linarith) (by linarith)
  have hI3 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 3) (by linarith) (by linarith)
  have hI1 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 1) (by linarith) (by linarith)
  have hI52 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 5 / 2)
    (by linarith) (by linarith)
  have hI2 := intervalIntegrable_log_add (a := c - 1) (b := c) (x := 2) (by linarith) (by linarith)
  have hint :
      (1 + ∫ t in (c - 1)..c, Real.log (t + 4)) + (1 + ∫ t in (c - 1)..c, Real.log (t + 3)) +
          (1 + ∫ t in (c - 1)..c, Real.log (t + 1)) -
          2 * (1 + ∫ t in (c - 1)..c, Real.log (t + 5 / 2)) -
          (1 + ∫ t in (c - 1)..c, Real.log (t + 2)) =
        ∫ t in (c - 1)..c,
          (Real.log (t + 4) + Real.log (t + 3) + Real.log (t + 1) -
            2 * Real.log (t + 5 / 2) - Real.log (t + 2)) := by
    rw [intervalIntegral.integral_sub
      (((hI4.add hI3).add hI1).sub (hI52.const_mul 2)) hI2,
      intervalIntegral.integral_sub ((hI4.add hI3).add hI1) (hI52.const_mul 2),
      intervalIntegral.integral_add (hI4.add hI3) hI1,
      intervalIntegral.integral_add hI4 hI3]
    simp only [intervalIntegral.integral_const_mul]; ring
  rw [hint]
  refine integral_pos_of_log_ratio (p := fun t ↦ (t + 4) * (t + 3) * (t + 1))
    (q := fun t ↦ (t + 5 / 2) ^ 2 * (t + 2)) (fun t ht ↦ ?_) (by fun_prop) (by fun_prop)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) ?_
  · have ht1 : 1 ≤ t := by linarith [ht.1]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  · have ht1 : 1 ≤ t := by linarith [ht.1]
    positivity
  · have ht1 : 1 ≤ t := by linarith [ht.1]
    have hid : (t + 4) * (t + 3) * (t + 1) - (t + 5 / 2) ^ 2 * (t + 2) =
        t ^ 2 + 11 / 4 * t - 1 / 2 := by ring
    nlinarith
  · refine ⟨c, ⟨by linarith, le_rfl⟩, ?_⟩
    have hid : (c + 4) * (c + 3) * (c + 1) - (c + 5 / 2) ^ 2 * (c + 2) =
        c ^ 2 + 11 / 4 * c - 1 / 2 := by ring
    nlinarith

/-- Whenever `2 ≤ b`, `(b + 1).choose 2 ≤ m`, and either `c = 1 ∧ 7 ≤ m` or `2 ≤ c ∧ 4 ≤ m`,
`lhsBound m b c < rhsBound m b c`. -/
theorem lhsBound_lt_rhsBound {b m : ℕ} {c : ℝ} (hb : 2 ≤ b) (hm : (b + 1).choose 2 ≤ m)
    (hc : (c = 1 ∧ 7 ≤ m) ∨ (2 ≤ c ∧ 4 ≤ m)) :
    lhsBound m b c < rhsBound m b c := by
  have hb_real : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hchoose : (b : ℝ) * ((b : ℝ) + 1) / 2 ≤ m := by
    have hm_real : (((b + 1).choose 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    rw [cast_choose_two (b + 1)] at hm_real
    push_cast at hm_real
    linarith
  rcases hc with ⟨rfl, hm7⟩ | ⟨hc2, hm4⟩
  · by_cases hb2 : b = 2
    · subst hb2
      have hm_real : (7 : ℝ) ≤ m := by exact_mod_cast hm7
      have h0 : 0 < rhsBound 7 2 1 - lhsBound 7 2 1 := sub_pos.mpr lhsBound_seven_two_one_lt
      have hmono := (strictMonoOn_rhsBound_sub_lhsBound (b := 2) (c := 1) le_rfl le_rfl).monotoneOn
        (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by linarith)) hm_real
      norm_num at h0 hmono ⊢
      linarith
    · by_cases hb3 : b = 3
      · subst hb3
        have hm_real : (7 : ℝ) ≤ m := by exact_mod_cast hm7
        have h0 : 0 < rhsBound 7 3 1 - lhsBound 7 3 1 := sub_pos.mpr lhsBound_seven_three_one_lt
        have hmono := (strictMonoOn_rhsBound_sub_lhsBound (b := 3) (c := 1)
          (by norm_num) le_rfl).monotoneOn
          (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by linarith)) hm_real
        norm_num at h0 hmono ⊢
        linarith
      · have hb4 : (4 : ℝ) ≤ b := by
          have : 4 ≤ b := by omega
          exact_mod_cast this
        have hll := llBound_lt_rlBound (b := (b : ℝ)) (c := 1) (Or.inl ⟨rfl, hb4⟩)
        rw [← lhsBound_choose_eq_llBound, ← rhsBound_choose_eq_rlBound] at hll
        have hmono := (strictMonoOn_rhsBound_sub_lhsBound_Ici hb_real le_rfl).monotoneOn
          (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hchoose) hchoose
        linarith
  · by_cases hb2 : b = 2
    · subst hb2
      have hm_real : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      have h0 : 0 < rhsBound 4 2 c - lhsBound 4 2 c := sub_pos.mpr (lhsBound_four_two_lt hc2)
      have hmono := (strictMonoOn_rhsBound_sub_lhsBound (b := 2) (c := c)
        le_rfl (by linarith)).monotoneOn
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hm_real
      norm_num at h0 hmono ⊢
      linarith
    · have hb3 : (3 : ℝ) ≤ b := by
        have : 3 ≤ b := by omega
        exact_mod_cast this
      have hll := llBound_lt_rlBound (b := (b : ℝ)) (c := c) (Or.inr ⟨hc2, hb3⟩)
      rw [← lhsBound_choose_eq_llBound, ← rhsBound_choose_eq_rlBound] at hll
      have hmono := (strictMonoOn_rhsBound_sub_lhsBound_Ici (c := c) hb_real
          (by linarith)).monotoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hchoose) hchoose
      linarith

end Claim10AndUnifiedBound

end Papers.arxiv_2205_03357
