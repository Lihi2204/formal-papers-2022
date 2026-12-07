module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v2), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Appendix A: On the Convergence of the Procedure (`gauss.tex` lines 368–465)

Formalizes Appendix A of Dmitri Martila and Stefan Groote, *Evaluation of the Gauss integral*,
`arXiv:2202.12394v2`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_12394

open Filter MeasureTheory ProbabilityTheory Polynomial Real Set
open scoped Real NNReal Topology

/-! ### Polar Integral Representation and Backstep Degeneration -/

private noncomputable def polarIntegrand (s φ : ℝ) : ℝ :=
  s * (cos φ ^ 2)⁻¹ * exp (-s ^ 2 / (2 * cos φ ^ 2))

private noncomputable def partNode (N m : ℕ) : ℝ :=
  π * (m : ℝ) / (4 * (N : ℝ))

private lemma pi_div_four_nonneg : (0 : ℝ) ≤ π / 4 := by
  positivity

private lemma cos_pos_Icc {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) (π / 4)) : 0 < cos φ :=
  cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2, pi_pos]⟩

private lemma cos_ne_zero_uIcc {φ : ℝ} (hφ : φ ∈ uIcc (0 : ℝ) (π / 4)) : cos φ ≠ 0 := by
  rw [uIcc_of_le pi_div_four_nonneg] at hφ
  exact (cos_pos_Icc hφ).ne'

private lemma int_exp_cos (t : ℝ) :
    IntervalIntegrable (fun φ ↦ exp (-t ^ 2 / (2 * cos φ ^ 2))) volume 0 (π / 4) :=
  ContinuousOn.intervalIntegrable
    (ContinuousOn.rexp
      (ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop))
        fun _ hφ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (cos_ne_zero_uIcc hφ))))

private lemma one_add_tan_sq {φ : ℝ} (hcos : cos φ ≠ 0) :
    1 + tan φ ^ 2 = (cos φ ^ 2)⁻¹ := by
  rw [tan_eq_sin_div_cos, div_pow]
  have hcs := cos_sq_add_sin_sq φ
  have hcos2 : cos φ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  field_simp [hcos2]
  linarith

private lemma contOn_polar (t : ℝ) :
    ContinuousOn (Function.uncurry polarIntegrand)
      (uIcc (0 : ℝ) t ×ˢ uIcc (0 : ℝ) (π / 4)) := by
  change ContinuousOn
    (fun p : ℝ × ℝ ↦ p.1 * (cos p.2 ^ 2)⁻¹ * exp (-p.1 ^ 2 / (2 * cos p.2 ^ 2)))
    (uIcc (0 : ℝ) t ×ˢ uIcc (0 : ℝ) (π / 4))
  refine ContinuousOn.mul (ContinuousOn.mul continuousOn_fst ?_) ?_
  · exact ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
      fun p hp ↦ pow_ne_zero 2 (cos_ne_zero_uIcc hp.2)
  · exact ContinuousOn.rexp
      (ContinuousOn.div (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop))
        fun p hp ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (cos_ne_zero_uIcc hp.2)))

private lemma int_polar_fst (t : ℝ) {φ : ℝ} (hφ : φ ∈ uIcc (0 : ℝ) (π / 4)) :
    (∫ s in (0 : ℝ)..t, polarIntegrand s φ) = 1 - exp (-t ^ 2 / (2 * cos φ ^ 2)) := by
  have hcos2 := pow_ne_zero 2 (cos_ne_zero_uIcc hφ)
  have hderiv :
      ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ -exp (-u ^ 2 / (2 * cos φ ^ 2)))
          (polarIntegrand s φ) s := fun s _ ↦ by
    have h1 :
        HasDerivAt (fun u : ℝ ↦ -u ^ 2 / (2 * cos φ ^ 2))
          (-(2 * s) / (2 * cos φ ^ 2)) s := by
      simpa using ((hasDerivAt_pow 2 s).neg).div_const (2 * cos φ ^ 2)
    exact (h1.exp.neg).congr_deriv (by rw [polarIntegrand]; field_simp [hcos2])
  have hint : IntervalIntegrable (fun s ↦ polarIntegrand s φ) volume 0 t := by
    dsimp [polarIntegrand]
    exact Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sub_eq_add_neg, add_comm]

private lemma int_polar_snd (s : ℝ) :
    (∫ φ in (0 : ℝ)..(π / 4), polarIntegrand s φ) =
      π * stdNormalDensity s * gaussProb s := by
  have hderiv :
      ∀ φ ∈ uIcc (0 : ℝ) (π / 4),
        HasDerivAt (fun ψ : ℝ ↦ π * stdNormalDensity s * gaussProb (s * tan ψ))
          (polarIntegrand s φ) φ := fun φ hφ ↦ by
    have hcos := cos_ne_zero_uIcc hφ
    have htan : HasDerivAt (fun ψ : ℝ ↦ s * tan ψ) (s * (cos φ ^ 2)⁻¹) φ := by
      simpa [inv_pow] using (hasDerivAt_tan hcos).const_mul s
    refine (((hasDerivAt_gaussProb (s * tan φ)).comp φ htan).const_mul
      (π * stdNormalDensity s)).congr_deriv ?_
    have hprod :
        stdNormalDensity s * stdNormalDensity (s * tan φ) =
          (2 * π)⁻¹ * exp (-s ^ 2 / (2 * cos φ ^ 2)) := by
      rw [← gaussDensity2D_eq_mul_stdNormalDensity (s, s * tan φ), gaussDensity2D_mk]
      congr 2
      rw [show s ^ 2 + (s * tan φ) ^ 2 = s ^ 2 * (1 + tan φ ^ 2) by ring,
        one_add_tan_sq hcos]
      ring
    rw [show π * stdNormalDensity s * (2 * stdNormalDensity (s * tan φ) * (s * (cos φ ^ 2)⁻¹)) =
        2 * π * (stdNormalDensity s * stdNormalDensity (s * tan φ)) * (s * (cos φ ^ 2)⁻¹) by
          ring,
      hprod, polarIntegrand]
    field_simp [pi_pos.ne']
  have hc : Continuous (fun φ : ℝ ↦ (s, φ)) := by fun_prop
  have hint := ContinuousOn.intervalIntegrable (μ := volume)
    ((contOn_polar s).comp hc.continuousOn fun _ hφ ↦ ⟨right_mem_uIcc, hφ⟩)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [tan_pi_div_four]

/-- Continuum-limit polar integral Eq. (34) (`gauss.tex` Appendix A, line 450). -/
theorem gaussProb_sq_eq_one_sub_four_div_pi_mul_integral (t : ℝ) :
    gaussProb t ^ 2 =
      1 - (4 / Real.pi) *
        ∫ φ in (0 : ℝ)..(Real.pi / 4), Real.exp (-t ^ 2 / (2 * Real.cos φ ^ 2)) := by
  have hint :=
    ((contOn_polar t).integrableOn_compact (μ := volume)
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hswap := intervalIntegral_intervalIntegral_swap hint
  have hLHS :
      (∫ s in (0 : ℝ)..t, ∫ φ in (0 : ℝ)..(π / 4), polarIntegrand s φ) =
        (π / 4) * gaussProb t ^ 2 := by
    simp_rw [int_polar_snd]
    have hderiv :
        ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun u : ℝ ↦ (π / 4) * gaussProb u ^ 2)
            (π * stdNormalDensity s * gaussProb s) s := fun s _ ↦
      (((hasDerivAt_gaussProb s).pow 2).const_mul (π / 4)).congr_deriv (by ring)
    have hint_s :
        IntervalIntegrable (fun s ↦ π * stdNormalDensity s * gaussProb s) volume 0 t :=
      Continuous.intervalIntegrable
        ((continuous_const.mul continuous_stdNormalDensity).mul continuous_gaussProb) 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_s]
    simp
  have hRHS :
      (∫ φ in (0 : ℝ)..(π / 4), ∫ s in (0 : ℝ)..t, polarIntegrand s φ) =
        (π / 4) - ∫ φ in (0 : ℝ)..(π / 4), exp (-t ^ 2 / (2 * cos φ ^ 2)) := by
    rw [intervalIntegral.integral_congr fun φ hφ ↦ int_polar_fst t hφ,
      intervalIntegral.integral_sub intervalIntegrable_const (int_exp_cos t),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hEq := hLHS.symm.trans (hswap.trans hRHS)
  have hpi : π ≠ 0 := pi_pos.ne'
  calc gaussProb t ^ 2
      = (4 / π) * ((π / 4) * gaussProb t ^ 2) := by field_simp [hpi]
    _ = 1 - (4 / π) * ∫ φ in (0 : ℝ)..(π / 4), exp (-t ^ 2 / (2 * cos φ ^ 2)) := by
        rw [hEq, mul_sub, show (4 / π) * (π / 4) = 1 by field_simp [hpi]]

private lemma sum_Icc_two_mul_pair (N : ℕ) (g : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 (2 * N), g ((m + 1) / 2)) = 2 * ∑ n ∈ Finset.Icc 1 N, g n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_Icc_succ_top (by omega),
      show (2 * N + 1 + 1) / 2 = N + 1 by omega,
      show (2 * N + 1 + 1 + 1) / 2 = N + 1 by omega]
    ring

/-- Backstep pairwise parameter degeneration from $2N$ to $N$ terms (`gauss.tex`
lines 379–385). -/
theorem gaussApproxSq_mul_two_of_pair_eq (N : ℕ) (k : ℕ → ℝ) (t : ℝ) :
    gaussApproxSq (2 * N) (fun m ↦ k ((m + 1) / 2)) t = gaussApproxSq N k t := by
  rw [gaussApproxSq_def, gaussApproxSq_def,
    sum_Icc_two_mul_pair N (fun n ↦ exp (-(k n) ^ 2 * t ^ 2 / 2)),
    Nat.cast_mul, Nat.cast_ofNat]
  congr 1
  rw [mul_inv, mul_comm ((2 : ℝ)⁻¹), mul_assoc, inv_mul_cancel_left₀ two_ne_zero]

/-- Backstep pairwise parameter degeneration for $P(k_1, \dots, k_{2N}, t)$ (`gauss.tex`
lines 379–385). -/
theorem gaussApprox_mul_two_of_pair_eq (N : ℕ) (k : ℕ → ℝ) (t : ℝ) :
    gaussApprox (2 * N) (fun m ↦ k ((m + 1) / 2)) t = gaussApprox N k t := by
  rw [gaussApprox_def, gaussApprox_def, gaussApproxSq_mul_two_of_pair_eq]

/-! ### Extremal Riemann-Sum Bracketing and Eq. (31) -/

private lemma sum_Icc_one_eq_sum_range (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma partNode_mem_Icc {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) :
    partNode N m ∈ Icc (0 : ℝ) (π / 4) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmle : (m : ℝ) ≤ N := Nat.cast_le.mpr hm
  exact ⟨by dsimp [partNode]; positivity,
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [pi_pos])⟩

private lemma one_le_partitionKMax {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) :
    1 ≤ partitionKMax N m := by
  rw [partitionKMax_def]
  exact (one_le_inv₀ (cos_pos_Icc (partNode_mem_Icc hN hm))).mpr (cos_le_one _)

private lemma one_le_partitionKMin {N n : ℕ} (hn : n ∈ Finset.Icc 1 N) :
    1 ≤ partitionKMin N n := by
  rw [Finset.mem_Icc] at hn
  rw [show n = (n - 1) + 1 by omega, partitionKMin_succ]
  exact one_le_partitionKMax (by omega) (by omega)

/-- Lower extremal bracketing $P_m^2(N, t) \le P^2(k_1, \dots, k_N, t)$ (`gauss.tex`
line 426). -/
theorem extremalLowerSq_le_gaussApproxSq {N : ℕ} {k : ℕ → ℝ}
    (hk : ∀ n ∈ Finset.Icc 1 N, partitionKMin N n ≤ k n) (t : ℝ) :
    extremalLowerSq N t ≤ gaussApproxSq N k t := by
  rw [extremalLowerSq_def, gaussApproxSq_def, gaussApproxSq_def]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun n hn ↦ ?_) (by positivity)) 1
  have hsq := pow_le_pow_left₀ (le_trans zero_le_one (one_le_partitionKMin hn)) (hk n hn) 2
  exact exp_le_exp.mpr (by nlinarith [sq_nonneg t])

/-- Upper extremal bracketing $P^2(k_1, \dots, k_N, t) \le P_M^2(N, t)$ (`gauss.tex`
line 426). -/
theorem gaussApproxSq_le_extremalUpperSq {N : ℕ} {k : ℕ → ℝ}
    (hk0 : ∀ n ∈ Finset.Icc 1 N, 0 ≤ k n)
    (hk : ∀ n ∈ Finset.Icc 1 N, k n ≤ partitionKMax N n) (t : ℝ) :
    gaussApproxSq N k t ≤ extremalUpperSq N t := by
  rw [extremalUpperSq_def, gaussApproxSq_def, gaussApproxSq_def]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun n hn ↦ ?_) (by positivity)) 1
  have hsq := pow_le_pow_left₀ (hk0 n hn) (hk n hn) 2
  exact exp_le_exp.mpr (by nlinarith [sq_nonneg t])

private lemma partNode_le_succ (N k : ℕ) : partNode N k ≤ partNode N (k + 1) := by
  dsimp [partNode]
  gcongr
  exact Nat.le_succ k

private lemma int_exp_sub {N k : ℕ} (hN : 0 < N) (hk : k < N) (t : ℝ) :
    IntervalIntegrable (fun φ ↦ exp (-t ^ 2 / (2 * cos φ ^ 2))) volume
      (partNode N k) (partNode N (k + 1)) := by
  refine (int_exp_cos t).mono_set ?_
  rw [uIcc_of_le (partNode_le_succ N k), uIcc_of_le pi_div_four_nonneg]
  exact Icc_subset_Icc (partNode_mem_Icc hN (Nat.le_of_lt hk)).1 (partNode_mem_Icc hN hk).2

private lemma subinterval_bounds {N k : ℕ} (hN : 0 < N) (hk : k < N) (t : ℝ) :
    (partNode N (k + 1) - partNode N k) *
        exp (-(partitionKMax N (k + 1)) ^ 2 * t ^ 2 / 2) ≤
      (∫ φ in (partNode N k)..(partNode N (k + 1)), exp (-t ^ 2 / (2 * cos φ ^ 2))) ∧
    (∫ φ in (partNode N k)..(partNode N (k + 1)), exp (-t ^ 2 / (2 * cos φ ^ 2))) ≤
      (partNode N (k + 1) - partNode N k) *
        exp (-(partitionKMin N (k + 1)) ^ 2 * t ^ 2 / 2) := by
  have hak_le := partNode_le_succ N k
  have ha0 := (partNode_mem_Icc hN (Nat.le_of_lt hk)).1
  have ha1 := (partNode_mem_Icc hN hk).2
  have hint := int_exp_sub hN hk t
  have hpt :
      ∀ φ ∈ Icc (partNode N k) (partNode N (k + 1)),
        exp (-(partitionKMax N (k + 1)) ^ 2 * t ^ 2 / 2) ≤ exp (-t ^ 2 / (2 * cos φ ^ 2)) ∧
          exp (-t ^ 2 / (2 * cos φ ^ 2)) ≤ exp (-(partitionKMin N (k + 1)) ^ 2 * t ^ 2 / 2) := by
    intro φ hφ
    rw [partitionKMin_succ, partitionKMax_def, partitionKMax_def, ← partNode, ← partNode]
    have hlo := cos_pos_Icc ⟨ha0, le_trans hak_le ha1⟩
    have hhi := cos_pos_Icc ⟨le_trans ha0 hak_le, ha1⟩
    have hphi := cos_pos_Icc ⟨le_trans ha0 hφ.1, le_trans hφ.2 ha1⟩
    have hc1 := cos_le_cos_of_nonneg_of_le_pi (le_trans ha0 hφ.1)
      (le_trans ha1 (by linarith [pi_pos])) hφ.2
    have hc2 := cos_le_cos_of_nonneg_of_le_pi ha0
      (le_trans hφ.2 (le_trans ha1 (by linarith [pi_pos]))) hφ.1
    have hi1 : (cos φ ^ 2)⁻¹ ≤ (cos (partNode N (k + 1)))⁻¹ ^ 2 := by
      rw [inv_pow]
      gcongr
    have hi2 : (cos (partNode N k))⁻¹ ^ 2 ≤ (cos φ ^ 2)⁻¹ := by
      rw [inv_pow]
      gcongr
    rw [show -t ^ 2 / (2 * cos φ ^ 2) = -(cos φ ^ 2)⁻¹ * t ^ 2 / 2 by ring]
    have ht2 := sq_nonneg t
    exact ⟨exp_le_exp.mpr (by nlinarith), exp_le_exp.mpr (by nlinarith)⟩
  constructor
  · simpa [intervalIntegral.integral_const] using
      intervalIntegral.integral_mono_on hak_le intervalIntegrable_const hint
        fun φ hφ ↦ (hpt φ hφ).1
  · simpa [intervalIntegral.integral_const] using
      intervalIntegral.integral_mono_on hak_le hint intervalIntegrable_const
        fun φ hφ ↦ (hpt φ hφ).2

private lemma sum_subintervals {N : ℕ} (hN : 0 < N) (t : ℝ) :
    (∑ k ∈ Finset.range N,
      ∫ φ in (partNode N k)..(partNode N (k + 1)), exp (-t ^ 2 / (2 * cos φ ^ 2))) =
      ∫ φ in (0 : ℝ)..(π / 4), exp (-t ^ 2 / (2 * cos φ ^ 2)) := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (fun k hk ↦ int_exp_sub hN hk t)
  have ha0 : partNode N 0 = 0 := by simp [partNode]
  have haN : partNode N N = π / 4 := by
    dsimp [partNode]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hNne]
  simpa [ha0, haN] using hsum

private lemma four_div_pi_step {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (4 / π) * (partNode N (k + 1) - partNode N k) = (N : ℝ)⁻¹ := by
  dsimp [partNode]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpi : π ≠ 0 := pi_pos.ne'
  push_cast
  field_simp [hNne, hpi]
  ring

/-- Lower Riemann-sum bound $P_m^2(N, t) \le P^2(t)$ (`gauss.tex` lines 425–428, 446–451). -/
theorem extremalLowerSq_le_gaussProb_sq {N : ℕ} (hN : 0 < N) (t : ℝ) :
    extremalLowerSq N t ≤ gaussProb t ^ 2 := by
  rw [extremalLowerSq_def, gaussApproxSq_def,
    gaussProb_sq_eq_one_sub_four_div_pi_mul_integral, ← sum_subintervals hN t,
    sum_Icc_one_eq_sum_range]
  refine sub_le_sub_left ?_ 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have h := (subinterval_bounds hN (Finset.mem_range.mp hk) t).2
  calc (4 / π) * ∫ φ in (partNode N k)..(partNode N (k + 1)), exp (-t ^ 2 / (2 * cos φ ^ 2))
      ≤ (4 / π) * ((partNode N (k + 1) - partNode N k) *
          exp (-(partitionKMin N (k + 1)) ^ 2 * t ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (N : ℝ)⁻¹ * exp (-(partitionKMin N (k + 1)) ^ 2 * t ^ 2 / 2) := by
        rw [← mul_assoc, four_div_pi_step hN k]

/-- Upper Riemann-sum bound $P^2(t) \le P_M^2(N, t)$ (`gauss.tex` lines 425–428, 446–451). -/
theorem gaussProb_sq_le_extremalUpperSq {N : ℕ} (hN : 0 < N) (t : ℝ) :
    gaussProb t ^ 2 ≤ extremalUpperSq N t := by
  rw [extremalUpperSq_def, gaussApproxSq_def,
    gaussProb_sq_eq_one_sub_four_div_pi_mul_integral, ← sum_subintervals hN t,
    sum_Icc_one_eq_sum_range]
  refine sub_le_sub_left ?_ 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have h := (subinterval_bounds hN (Finset.mem_range.mp hk) t).1
  calc (N : ℝ)⁻¹ * exp (-(partitionKMax N (k + 1)) ^ 2 * t ^ 2 / 2)
      = (4 / π) * ((partNode N (k + 1) - partNode N k) *
          exp (-(partitionKMax N (k + 1)) ^ 2 * t ^ 2 / 2)) := by
        rw [← mul_assoc, four_div_pi_step hN k]
    _ ≤ (4 / π) * ∫ φ in (partNode N k)..(partNode N (k + 1)), exp (-t ^ 2 / (2 * cos φ ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)

/-- Lower extremal bound $P_m(N, t) \le P(t)$ for $N \ge 1$ and $t \ge 0$. -/
theorem extremalLower_le_gaussProb {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    extremalLower N t ≤ gaussProb t := by
  rw [extremalLower_def, ← sqrt_sq (gaussProb_nonneg ht)]
  exact sqrt_le_sqrt (extremalLowerSq_le_gaussProb_sq hN t)

/-- Upper extremal bound $P(t) \le P_M(N, t)$ for $N \ge 1$ and $t \ge 0$. -/
theorem gaussProb_le_extremalUpper {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    gaussProb t ≤ extremalUpper N t := by
  rw [extremalUpper_def, ← sqrt_sq (gaussProb_nonneg ht)]
  exact sqrt_le_sqrt (gaussProb_sq_le_extremalUpperSq hN t)

/-- Error bound $|P(k_1, \dots, k_N, t) - P(t)| \le P_M(N, t) - P_m(N, t)$ (`gauss.tex`
l. 444). -/
theorem abs_gaussApprox_sub_gaussProb_le_extremalUpper_sub_extremalLower {N : ℕ} (hN : 0 < N)
    {k : ℕ → ℝ}
    (hk : ∀ n ∈ Finset.Icc 1 N, partitionKMin N n ≤ k n ∧ k n ≤ partitionKMax N n)
    {t : ℝ} (ht : 0 ≤ t) :
    |gaussApprox N k t - gaussProb t| ≤ extremalUpper N t - extremalLower N t := by
  have hk_lo : extremalLower N t ≤ gaussApprox N k t := by
    rw [extremalLower_def, gaussApprox_def]
    exact sqrt_le_sqrt (extremalLowerSq_le_gaussApproxSq (fun n hn ↦ (hk n hn).1) t)
  have hk_hi : gaussApprox N k t ≤ extremalUpper N t := by
    rw [gaussApprox_def, extremalUpper_def]
    refine sqrt_le_sqrt (gaussApproxSq_le_extremalUpperSq ?_ (fun n hn ↦ (hk n hn).2) t)
    exact fun n hn ↦ le_trans (le_trans zero_le_one (one_le_partitionKMin hn)) (hk n hn).1
  have h1 := extremalLower_le_gaussProb hN ht
  have h2 := gaussProb_le_extremalUpper hN ht
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- The upper-boundary deviation $\Delta_N(N, t) = P_M(N, t) - P(t)$ is nonnegative
($t \ge 0$). -/
theorem upperBoundaryDelta_nonneg {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ upperBoundaryDelta N t := by
  rw [upperBoundaryDelta_def, sub_nonneg]
  exact gaussProb_le_extremalUpper hN ht

/-- Deviation bound $\Delta_N(N, t) \le P_M(N, t) - P_m(N, t)$ (`gauss.tex` line 445). -/
theorem upperBoundaryDelta_le_extremalUpper_sub_extremalLower {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 ≤ t) :
    upperBoundaryDelta N t ≤ extremalUpper N t - extremalLower N t := by
  rw [upperBoundaryDelta_def]
  linarith [extremalLower_le_gaussProb hN ht]

private lemma sum_range_sub_succ (N : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, f k) - (∑ k ∈ Finset.range N, f (k + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

private lemma partitionKMax_self_sq {N : ℕ} (hN : 0 < N) : (partitionKMax N N) ^ 2 = 2 := by
  rw [partitionKMax_def]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show π * (N : ℝ) / (4 * (N : ℝ)) = π / 4 by field_simp [hNne],
    cos_pi_div_four, inv_pow, div_pow, sq_sqrt zero_le_two]
  norm_num

/-- Exact telescoping identity $P_M^2(N, t) - P_m^2(N, t) = H(t)/N$ (`gauss.tex` Eq. (31), lines
429–433). -/
theorem extremalUpperSq_sub_extremalLowerSq {N : ℕ} (hN : 0 < N) (t : ℝ) :
    extremalUpperSq N t - extremalLowerSq N t = extremalDiffH t / (N : ℝ) := by
  rw [extremalUpperSq_def, extremalLowerSq_def, gaussApproxSq_def, gaussApproxSq_def,
    extremalDiffH_def]
  let f : ℕ → ℝ := fun m ↦ exp (-(partitionKMax N m) ^ 2 * t ^ 2 / 2)
  have hmin :
      (∑ n ∈ Finset.Icc 1 N, exp (-(partitionKMin N n) ^ 2 * t ^ 2 / 2)) =
        ∑ k ∈ Finset.range N, f k := by
    rw [sum_Icc_one_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [f]
  have hmax := sum_Icc_one_eq_sum_range N f
  rw [hmin, hmax,
    show (1 - (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (k + 1)) -
        (1 - (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f k) =
      (N : ℝ)⁻¹ * ((∑ k ∈ Finset.range N, f k) - (∑ k ∈ Finset.range N, f (k + 1))) by ring,
    sum_range_sub_succ]
  have hf0 : f 0 = exp (-t ^ 2 / 2) := by
    dsimp [f]
    rw [partitionKMax_zero, one_pow, neg_one_mul]
  have hfN : f N = exp (-t ^ 2) := by
    dsimp [f]
    rw [partitionKMax_self_sq hN]
    congr 1
    ring
  rw [hf0, hfN, inv_mul_eq_div]

/-- Auxiliary bound $H(t)\sqrt{1 - e^{-t^2/2}} \le \sqrt{2^2 3^3/5^5}$ (`gauss.tex`
line 444). -/
theorem extremalDiffH_mul_lowerBoundPm_le (t : ℝ) :
    extremalDiffH t * lowerBoundPm t ≤ Real.sqrt (2 ^ 2 * 3 ^ 3 / 5 ^ 5) := by
  let x : ℝ := exp (-t ^ 2 / 2)
  have hx_pos : 0 < x := exp_pos _
  have hx_le : x ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx_le
  have hx2 : exp (-t ^ 2) = x ^ 2 := by
    dsimp [x]
    rw [← exp_nat_mul]
    congr 1
    ring
  have hH : extremalDiffH t = x * (1 - x) := by
    rw [extremalDiffH_def, hx2]
    ring
  have hPm_sq : lowerBoundPm t ^ 2 = 1 - x := by
    rw [lowerBoundPm_def]
    exact sq_sqrt h1mx
  have hH_nonneg : 0 ≤ extremalDiffH t := by
    rw [hH]
    positivity
  have hPm_nonneg : 0 ≤ lowerBoundPm t := by
    rw [lowerBoundPm_def]
    exact sqrt_nonneg _
  rw [← sqrt_sq (mul_nonneg hH_nonneg hPm_nonneg)]
  refine sqrt_le_sqrt ?_
  rw [mul_pow, hPm_sq, hH]
  have hpoly :
      0 ≤ (5 * x - 2) ^ 2 *
        (125 * x * (1 - x) ^ 2 + 10 * x + 27 * (1 - x) * (1 + x) + 2 * x ^ 2) / 3125 := by
    positivity
  linarith [show (2 ^ 2 * 3 ^ 3 / 5 ^ 5 : ℝ) - (x * (1 - x)) ^ 2 * (1 - x) =
    (5 * x - 2) ^ 2 *
      (125 * x * (1 - x) ^ 2 + 10 * x + 27 * (1 - x) * (1 + x) + 2 * x ^ 2) / 3125 by ring]

private lemma pm_sq_le_loSq {N : ℕ} (hN : 0 < N) (t : ℝ) :
    1 - exp (-t ^ 2 / 2) ≤ extremalLowerSq N t := by
  rw [extremalLowerSq_def, gaussApproxSq_def]
  have hsum :
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, exp (-(partitionKMin N n) ^ 2 * t ^ 2 / 2) ≤
        (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, exp (-t ^ 2 / 2) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ ?_) (by positivity)
    have h1 : 1 ≤ (partitionKMin N n) ^ 2 := by nlinarith [one_le_partitionKMin hn]
    exact exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  have hconst : (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, exp (-t ^ 2 / 2) = exp (-t ^ 2 / 2) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
  linarith

private lemma loSq_nonneg {N : ℕ} (hN : 0 < N) (t : ℝ) : 0 ≤ extremalLowerSq N t :=
  le_trans (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])))
    (pm_sq_le_loSq hN t)

private lemma hiSq_nonneg {N : ℕ} (hN : 0 < N) (t : ℝ) : 0 ≤ extremalUpperSq N t :=
  le_trans (loSq_nonneg hN t)
    (le_trans (extremalLowerSq_le_gaussProb_sq hN t) (gaussProb_sq_le_extremalUpperSq hN t))

private lemma pm_le_lo {N : ℕ} (hN : 0 < N) (t : ℝ) :
    lowerBoundPm t ≤ extremalLower N t := by
  rw [lowerBoundPm_def, extremalLower_def]
  exact sqrt_le_sqrt (pm_sq_le_loSq hN t)

private lemma lo_le_hi {N : ℕ} (hN : 0 < N) (t : ℝ) :
    extremalLower N t ≤ extremalUpper N t := by
  rw [extremalLower_def, extremalUpper_def]
  exact sqrt_le_sqrt
    (le_trans (extremalLowerSq_le_gaussProb_sq hN t) (gaussProb_sq_le_extremalUpperSq hN t))

private lemma hi_lt_one {N : ℕ} (hN : 0 < N) (t : ℝ) : extremalUpper N t < 1 := by
  rw [extremalUpper_def, ← sqrt_one]
  refine sqrt_lt_sqrt (hiSq_nonneg hN t) ?_
  rw [extremalUpperSq_def, gaussApproxSq_def]
  have hpos :
      0 < (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, exp (-(partitionKMax N n) ^ 2 * t ^ 2 / 2) :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hN))
      (Finset.sum_pos (fun _ _ ↦ exp_pos _) (Finset.nonempty_Icc.mpr hN))
  linarith

private lemma extremalDiffH_pos {t : ℝ} (ht : t ≠ 0) : 0 < extremalDiffH t := by
  rw [extremalDiffH_def, sub_pos, exp_lt_exp]
  linarith [sq_pos_of_ne_zero ht]

private lemma lowerBoundPm_pos {t : ℝ} (ht : t ≠ 0) : 0 < lowerBoundPm t := by
  rw [lowerBoundPm_def, sqrt_pos, sub_pos, exp_lt_one_iff]
  linarith [sq_pos_of_ne_zero ht]

private lemma mul_hi_add_lo {N : ℕ} (hN : 0 < N) (t : ℝ) :
    (extremalUpper N t - extremalLower N t) * (extremalUpper N t + extremalLower N t) =
      extremalDiffH t / (N : ℝ) := by
  calc (extremalUpper N t - extremalLower N t) * (extremalUpper N t + extremalLower N t)
      = extremalUpper N t ^ 2 - extremalLower N t ^ 2 := by ring
    _ = extremalUpperSq N t - extremalLowerSq N t := by
        rw [extremalUpper_def, extremalLower_def, sq_sqrt (hiSq_nonneg hN t),
          sq_sqrt (loSq_nonneg hN t)]
    _ = extremalDiffH t / (N : ℝ) := extremalUpperSq_sub_extremalLowerSq hN t

/-- Strict lower bound $\frac{H(t)}{2N} < P_M(N, t) - P_m(N, t)$ for $N \ge 1$ and $t \ne 0$. -/
theorem div_two_mul_extremalDiffH_lt_extremalUpper_sub_extremalLower {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : t ≠ 0) :
    extremalDiffH t / (2 * (N : ℝ)) < extremalUpper N t - extremalLower N t := by
  have hprod := mul_hi_add_lo hN t
  have hHN := div_pos (extremalDiffH_pos ht) (Nat.cast_pos.mpr hN)
  have hsum_pos : 0 < extremalUpper N t + extremalLower N t := by
    linarith [lowerBoundPm_pos ht, pm_le_lo hN t, lo_le_hi hN t]
  have hdiff_pos := pos_of_mul_pos_left (hprod.symm ▸ hHN) hsum_pos.le
  rw [div_lt_iff₀ (by positivity)]
  have h2 : extremalDiffH t / (N : ℝ) < (extremalUpper N t - extremalLower N t) * 2 :=
    hprod ▸ mul_lt_mul_of_pos_left (by linarith [hi_lt_one hN t, lo_le_hi hN t]) hdiff_pos
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hN)] at h2
  linarith

/-- Counterexample to the literal inequality in Appendix A (`gauss.tex` line 442, compiled
Eq. (33)). -/
theorem not_extremalUpper_sub_extremalLower_lt_mul_lowerBoundPm {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : t ≠ 0) :
    ¬ (extremalUpper N t - extremalLower N t <
      (1 / (2 * (N : ℝ))) * extremalDiffH t * lowerBoundPm t) := by
  rw [not_lt]
  have h1 := div_two_mul_extremalDiffH_lt_extremalUpper_sub_extremalLower hN ht
  have hPm_le : lowerBoundPm t ≤ 1 := by
    rw [lowerBoundPm_def, sqrt_le_one]
    linarith [exp_pos (-t ^ 2 / 2)]
  have hHN_pos : 0 < extremalDiffH t / (2 * (N : ℝ)) :=
    div_pos (extremalDiffH_pos ht) (by positivity)
  have hmul :
      (1 / (2 * (N : ℝ))) * extremalDiffH t * lowerBoundPm t ≤
        extremalDiffH t / (2 * (N : ℝ)) := by
    rw [one_div_mul_eq_div]
    exact mul_le_of_le_one_right hHN_pos.le hPm_le
  linarith

/-- Refutation of the `< 0.09 / N` bound in Appendix A (`gauss.tex` line 442, compiled Eq. (33))
for $P_M(N, t) - P_m(N, t)$ at $t = 1$ for every $N \ge 1$. -/
theorem not_extremalUpper_sub_extremalLower_lt_pointZeroNine_div {N : ℕ} (hN : 0 < N) :
    ¬ (extremalUpper N 1 - extremalLower N 1 < 0.09 / (N : ℝ)) := by
  rw [not_lt]
  have h1 := div_two_mul_extremalDiffH_lt_extremalUpper_sub_extremalLower hN one_ne_zero
  have hlo : (29 / 48 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have htaylor := Real.expNegTaylorPoly_even_le_exp_neg 2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hval : Real.expNegTaylorPoly (2 * 2) (1 / 2 : ℝ) = 29 / 48 := by
      simp [Real.expNegTaylorPoly_def, Finset.sum_range_succ]
      norm_num
    linarith
  have hhi : Real.exp (-(1 : ℝ)) ≤ 3 / 8 := by
    have htaylor := Real.exp_neg_le_expNegTaylorPoly_odd 2 (by norm_num : (0 : ℝ) ≤ 1)
    have hval : Real.expNegTaylorPoly (2 * 2 + 1) (1 : ℝ) = 3 / 8 := by
      simp [Real.expNegTaylorPoly_def, Finset.sum_range_succ]
      norm_num
    linarith
  have hH : (0.18 : ℝ) < extremalDiffH 1 := by
    rw [extremalDiffH_def,
      show (-(1 : ℝ) ^ 2 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      show (-(1 : ℝ) ^ 2 : ℝ) = -(1 : ℝ) by norm_num]
    linarith
  have hdiv : (0.09 : ℝ) / (N : ℝ) < extremalDiffH 1 / (2 * (N : ℝ)) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [show (0.09 : ℝ) / (N : ℝ) = (0.18 : ℝ) / (2 * (N : ℝ)) by ring]
    exact div_lt_div_of_pos_right hH (by positivity)
  exact le_of_lt (lt_trans hdiv h1)

/-- Refutation of the `< 0.09 / N` bound in Appendix A (`gauss.tex` lines 442–444, compiled
Eq. (33)) for the middle expression $\frac{1}{2N} H(t)\sqrt{1 - e^{-t^2/2}}$: at $e^{-t^2/2} = 2/5$,
the expression equals $\frac{1}{2N}\sqrt{2^2 3^3 / 5^5} > \frac{0.09}{N}$. -/
theorem not_mul_lowerBoundPm_lt_pointZeroNine_div {N : ℕ} (hN : 0 < N) :
    ∃ t : ℝ, ¬ ((1 / (2 * (N : ℝ))) * extremalDiffH t * lowerBoundPm t < 0.09 / (N : ℝ)) := by
  refine ⟨Real.sqrt (2 * Real.log (5 / 2)), ?_⟩
  set t := Real.sqrt (2 * Real.log (5 / 2))
  have hlog : 0 < Real.log (5 / 2 : ℝ) := Real.log_pos (by norm_num)
  have ht2 : t ^ 2 = 2 * Real.log (5 / 2) := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-t ^ 2 / 2) = 2 / 5 := by
    rw [ht2, show -(2 * Real.log (5 / 2)) / 2 = -Real.log (5 / 2) by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hexp2 : Real.exp (-t ^ 2) = 4 / 25 := by
    rw [show -t ^ 2 = (-t ^ 2 / 2) + (-t ^ 2 / 2) by ring, Real.exp_add, hexp]
    norm_num
  have hH : extremalDiffH t = 6 / 25 := by
    rw [extremalDiffH_def, hexp, hexp2]
    norm_num
  have hPm : (3 / 4 : ℝ) < lowerBoundPm t := by
    rw [lowerBoundPm_def, hexp, show (1 - 2 / 5 : ℝ) = 3 / 5 by norm_num,
      Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (0.18 : ℝ) < extremalDiffH t * lowerBoundPm t := by
    rw [hH]
    nlinarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [not_lt]
  have hlt :
      (0.09 : ℝ) / (N : ℝ) < (1 / (2 * (N : ℝ))) * extremalDiffH t * lowerBoundPm t := by
    rw [show (0.09 : ℝ) / (N : ℝ) = (1 / (2 * (N : ℝ))) * (0.18 : ℝ) by field_simp; norm_num,
      mul_assoc]
    exact mul_lt_mul_of_pos_left hprod (by positivity)
  exact hlt.le

/-- Corrected Eq. (33) first bound $P_M - P_m \le \frac{H(t)}{2N\sqrt{1 - e^{-t^2/2}}}$. -/
theorem extremalUpper_sub_extremalLower_le_div_lowerBoundPm {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : t ≠ 0) :
    extremalUpper N t - extremalLower N t ≤
      extremalDiffH t / (2 * (N : ℝ) * lowerBoundPm t) := by
  have hPm_pos := lowerBoundPm_pos ht
  have hdiff_nonneg := sub_nonneg.mpr (lo_le_hi hN t)
  have hprod := mul_hi_add_lo hN t
  rw [le_div_iff₀ (by positivity)]
  have hle :
      (extremalUpper N t - extremalLower N t) * (2 * lowerBoundPm t) ≤ extremalDiffH t / N :=
    hprod ▸ mul_le_mul_of_nonneg_left (by linarith [pm_le_lo hN t, lo_le_hi hN t]) hdiff_nonneg
  rw [le_div_iff₀ (Nat.cast_pos.mpr hN)] at hle
  linarith

/-- Exact identity $\frac{H(t)}{\sqrt{1 - e^{-t^2/2}}} = e^{-t^2/2}\sqrt{1 - e^{-t^2/2}}$. -/
theorem extremalDiffH_div_lowerBoundPm_eq (t : ℝ) :
    extremalDiffH t / lowerBoundPm t = Real.exp (-t ^ 2 / 2) * lowerBoundPm t := by
  by_cases ht : t = 0
  · subst ht
    simp [extremalDiffH_def]
  · have hx_lt : exp (-t ^ 2 / 2) < 1 := exp_lt_one_iff.mpr (by linarith [sq_pos_of_ne_zero ht])
    have hPm_pos := lowerBoundPm_pos ht
    have hPm_sq : lowerBoundPm t ^ 2 = 1 - exp (-t ^ 2 / 2) := by
      rw [lowerBoundPm_def]
      exact sq_sqrt (sub_nonneg.mpr hx_lt.le)
    have hx2 : exp (-t ^ 2) = exp (-t ^ 2 / 2) ^ 2 := by
      rw [← exp_nat_mul]
      congr 1
      ring
    have hH : extremalDiffH t = (exp (-t ^ 2 / 2) * lowerBoundPm t) * lowerBoundPm t := by
      rw [extremalDiffH_def, hx2,
        show exp (-t ^ 2 / 2) - exp (-t ^ 2 / 2) ^ 2 =
          exp (-t ^ 2 / 2) * (1 - exp (-t ^ 2 / 2)) by ring,
        ← hPm_sq]
      ring
    rw [hH, mul_div_cancel_right₀ _ hPm_pos.ne']

/-- Sharp corrected uniform $O(1/N)$ bound
$P_M(N, t) - P_m(N, t) \le \frac{1}{3\sqrt{3}\,N}$. -/
theorem extremalUpper_sub_extremalLower_le_div_three_sqrt_three {N : ℕ} (hN : 0 < N) (t : ℝ) :
    extremalUpper N t - extremalLower N t ≤ 1 / (3 * Real.sqrt 3 * (N : ℝ)) := by
  by_cases ht : t = 0
  · subst ht
    have hdiff := extremalUpperSq_sub_extremalLowerSq hN 0
    rw [show extremalDiffH 0 = 0 by simp [extremalDiffH_def], zero_div, sub_eq_zero] at hdiff
    rw [extremalUpper_def, extremalLower_def, hdiff, sub_self]
    positivity
  · have h1 := extremalUpper_sub_extremalLower_le_div_lowerBoundPm hN ht
    rw [show extremalDiffH t / (2 * (N : ℝ) * lowerBoundPm t) =
        (extremalDiffH t / lowerBoundPm t) / (2 * (N : ℝ)) by ring,
      extremalDiffH_div_lowerBoundPm_eq] at h1
    let x : ℝ := exp (-t ^ 2 / 2)
    have hx_pos : 0 < x := exp_pos _
    have hx_le : x ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have hPm_nonneg : 0 ≤ lowerBoundPm t := by
      rw [lowerBoundPm_def]
      exact sqrt_nonneg _
    have hPm_sq : lowerBoundPm t ^ 2 = 1 - x := by
      rw [lowerBoundPm_def]
      exact sq_sqrt (sub_nonneg.mpr hx_le)
    have hcubic : x * lowerBoundPm t ≤ 2 / (3 * sqrt 3) := by
      rw [← sqrt_sq (mul_nonneg hx_pos.le hPm_nonneg),
        ← sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / (3 * sqrt 3))]
      refine sqrt_le_sqrt ?_
      rw [mul_pow, hPm_sq, div_pow, mul_pow, sq_sqrt (by norm_num)]
      have hpoly : 0 ≤ (3 * x - 2) ^ 2 * (3 * x + 1) / 27 := by positivity
      linarith [show (2 : ℝ) ^ 2 / (3 ^ 2 * 3) - x ^ 2 * (1 - x) =
        (3 * x - 2) ^ 2 * (3 * x + 1) / 27 by ring]
    refine le_trans h1 ((div_le_div_of_nonneg_right hcubic (by positivity)).trans_eq (by ring))

/-- Sharpness of the corrected uniform constant $\frac{1}{3\sqrt{3}\,N}$ (`gauss.tex`
Appendix A): at $e^{-t^2/2} = 2/3$, the upper bound $\frac{H(t)}{2N\sqrt{1-e^{-t^2/2}}}$
attains $\frac{1}{3\sqrt{3}\,N}$. -/
theorem exists_extremalDiffH_div_lowerBoundPm_eq_sharp {N : ℕ} (hN : 0 < N) :
    ∃ t : ℝ, t ≠ 0 ∧
      extremalDiffH t / (2 * (N : ℝ) * lowerBoundPm t) = 1 / (3 * Real.sqrt 3 * (N : ℝ)) := by
  refine ⟨Real.sqrt (2 * Real.log (3 / 2)), ?_, ?_⟩
  · have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  · set t := Real.sqrt (2 * Real.log (3 / 2))
    have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have ht2 : t ^ 2 = 2 * Real.log (3 / 2) := Real.sq_sqrt (by positivity)
    have hexp : Real.exp (-t ^ 2 / 2) = 2 / 3 := by
      rw [ht2, show -(2 * Real.log (3 / 2)) / 2 = -Real.log (3 / 2) by ring,
        Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hPm : lowerBoundPm t = 1 / Real.sqrt 3 := by
      rw [lowerBoundPm_def, hexp, show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [show extremalDiffH t / (2 * (N : ℝ) * lowerBoundPm t) =
        (extremalDiffH t / lowerBoundPm t) / (2 * (N : ℝ)) by ring,
      extremalDiffH_div_lowerBoundPm_eq, hexp, hPm]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hNne, hsq3]

/-! ### Convergence as $N \to \infty$ -/

/-- As $N \to \infty$, $P_M^2(N, t)$ converges to $P^2(t)$. -/
theorem tendsto_extremalUpperSq_atTop (t : ℝ) :
    Filter.Tendsto (fun N ↦ extremalUpperSq N t) Filter.atTop (nhds (gaussProb t ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (extremalDiffH t))
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (gaussProb_sq_le_extremalUpperSq hN t)),
    ← extremalUpperSq_sub_extremalLowerSq hN t]
  linarith [extremalLowerSq_le_gaussProb_sq hN t]

/-- As $N \to \infty$, $P_m^2(N, t)$ converges to $P^2(t)$. -/
theorem tendsto_extremalLowerSq_atTop (t : ℝ) :
    Filter.Tendsto (fun N ↦ extremalLowerSq N t) Filter.atTop (nhds (gaussProb t ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (extremalDiffH t))
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (extremalLowerSq_le_gaussProb_sq hN t)),
    ← extremalUpperSq_sub_extremalLowerSq hN t]
  linarith [gaussProb_sq_le_extremalUpperSq hN t]

/-- As $N \to \infty$, $P_M(N, t)$ converges to $P(t)$ for $t \ge 0$. -/
theorem tendsto_extremalUpper_atTop {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun N ↦ extremalUpper N t) Filter.atTop (nhds (gaussProb t)) := by
  simp_rw [extremalUpper_def]
  have h := (continuous_sqrt.tendsto (gaussProb t ^ 2)).comp (tendsto_extremalUpperSq_atTop t)
  rwa [sqrt_sq (gaussProb_nonneg ht)] at h

/-- As $N \to \infty$, $P_m(N, t)$ converges to $P(t)$ for $t \ge 0$. -/
theorem tendsto_extremalLower_atTop {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun N ↦ extremalLower N t) Filter.atTop (nhds (gaussProb t)) := by
  simp_rw [extremalLower_def]
  have h := (continuous_sqrt.tendsto (gaussProb t ^ 2)).comp (tendsto_extremalLowerSq_atTop t)
  rwa [sqrt_sq (gaussProb_nonneg ht)] at h

/-- As $N \to \infty$, $\Delta_N(N, t) = P_M(N, t) - P(t)$ converges to $0$ for $t \ge 0$. -/
theorem tendsto_upperBoundaryDelta_atTop {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun N ↦ upperBoundaryDelta N t) Filter.atTop (nhds 0) := by
  simpa [upperBoundaryDelta_def] using (tendsto_extremalUpper_atTop ht).sub_const (gaussProb t)

/-- Uniform $O(1/N)$ upper bound on the upper-boundary deviation:
$0 \le \Delta_N(N, t) \le \frac{1}{3\sqrt{3}\,N}$ for all $N \ge 1$ and $t \ge 0$
(`gauss.tex` Appendix A, Tables 1–2 and corrected Eqs. (30) & (33)). -/
theorem upperBoundaryDelta_le_div_three_sqrt_three {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ upperBoundaryDelta N t ∧
      upperBoundaryDelta N t ≤ 1 / (3 * Real.sqrt 3 * (N : ℝ)) :=
  ⟨upperBoundaryDelta_nonneg hN ht,
    (upperBoundaryDelta_le_extremalUpper_sub_extremalLower hN ht).trans
      (extremalUpper_sub_extremalLower_le_div_three_sqrt_three hN t)⟩

/-- Binary convergence rate at $t_0 = 1.0668$ (`gauss.tex` Appendix A, Table 1):
$P_M(2^p, t_0) = P(\mathrm{binaryUpperK}(p), t_0)$ converges to $P(t_0)$ as $p \to \infty$, with
$0 \le \Delta_N(2^p, t_0) \le \frac{1}{3\sqrt{3}\cdot 2^p}$. -/
theorem tendsto_upperBoundaryDelta_binary_atTop :
    (∀ p : ℕ, 0 ≤ upperBoundaryDelta (2 ^ p) benchmarkT0 ∧
        upperBoundaryDelta (2 ^ p) benchmarkT0 ≤ 1 / (3 * Real.sqrt 3 * ((2 ^ p : ℕ) : ℝ))) ∧
      Filter.Tendsto (fun p ↦ upperBoundaryDelta (2 ^ p) benchmarkT0) Filter.atTop (nhds 0) := by
  have ht0 : 0 ≤ benchmarkT0 := by rw [benchmarkT0_def]; norm_num
  refine ⟨fun p ↦ upperBoundaryDelta_le_div_three_sqrt_three (by positivity) ht0, ?_⟩
  exact (tendsto_upperBoundaryDelta_atTop ht0).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- Ternary convergence rate at $t_0 = 1.0668$ (`gauss.tex` Appendix A, Table 2):
$0 \le \Delta_N(3^p, t_0) \le \frac{1}{3\sqrt{3}\cdot 3^p}$ and $\Delta_N(3^p, t_0) \to 0$ as
$p \to \infty$. -/
theorem tendsto_upperBoundaryDelta_ternary_atTop :
    (∀ p : ℕ, 0 ≤ upperBoundaryDelta (3 ^ p) benchmarkT0 ∧
        upperBoundaryDelta (3 ^ p) benchmarkT0 ≤ 1 / (3 * Real.sqrt 3 * ((3 ^ p : ℕ) : ℝ))) ∧
      Filter.Tendsto (fun p ↦ upperBoundaryDelta (3 ^ p) benchmarkT0) Filter.atTop (nhds 0) := by
  have ht0 : 0 ≤ benchmarkT0 := by rw [benchmarkT0_def]; norm_num
  refine ⟨fun p ↦ upperBoundaryDelta_le_div_three_sqrt_three (by positivity) ht0, ?_⟩
  exact (tendsto_upperBoundaryDelta_atTop ht0).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 3))

end Papers.arxiv_2202_12394
