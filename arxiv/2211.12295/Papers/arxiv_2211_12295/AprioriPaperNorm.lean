module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12295.AprioriEstimates

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2211_12295.Calculus

/-!
# Literal `paperNorm` Mixed Estimates, `L^p` Data Norms, and A Priori Disproofs

This module complements `AprioriEstimates` in three ways for Kitamura (`arXiv:2211.12295v2`,
Section 3):

1. Establishes the mixed linear-nonlinear estimates of **Lemma 3.2** directly in `paperNorm` for
   `1 < R`: `paperNorm_duhamelDtOp_mixed_le` and `paperNorm_duhamelDtOp_freeWave_mixed_le`.
2. Introduces the paper's `L^p(ℝ)` initial-data norm `paperDataLpNorm` (`main.tex:747`), proves
   a 1D Sobolev bound via `PaperLib.Analysis.IntervalJensen.Basic`, and establishes the
   corrected `M^{p-j}` mixed estimate `paperNorm_duhamelDtOp_freeWave_mixed_lp_le` (and
   `weightedNorm_duhamelDtOp_freeWave_mixed_lp_le`) for `U⁰ = freeWaveDt f g`.
3. Provides explicit Lean counterexamples to the two literal discrepancies in Section 3:
   * `lem_apriori1_R1_singularity_counterexample`: at `a = 0, R = 1`, `Real.log (0 + |0| + 1) = 0`
     and the literal `paperWeight` norm set of a smooth cone-supported function is unbounded above
     (`¬ BddAbove`).
   * `lem_apriori2_unlinked_counterexample` and `lem_apriori2_freeWave_scaling_counterexample`:
     at `(a, b, R) = (1, 0, 2)` (away from `a = 0, R = 1`), the literal linear-in-`M` RHS of
     Lemma 3.2 (`main.tex:728-731`, `747`) fails both for general strip-supported `U⁰` with
     `(f, g) = (0, 0)` and when specialized to `U⁰ = freeWaveDt f g` for both `j = 0` (`p = 2`)
     and `j = 1` (`p = 3`).

## Main declarations

* `Papers.arxiv_2211_12295.paperNorm_duhamelDtOp_mixed_le`
* `Papers.arxiv_2211_12295.paperNorm_duhamelDtOp_freeWave_mixed_le`
* `Papers.arxiv_2211_12295.paperDataLpNorm`,
  `Papers.arxiv_2211_12295.paperNorm_duhamelDtOp_freeWave_mixed_lp_le`,
  `Papers.arxiv_2211_12295.weightedNorm_duhamelDtOp_freeWave_mixed_lp_le`
* `Papers.arxiv_2211_12295.lem_apriori1_R1_singularity_counterexample`,
  `Papers.arxiv_2211_12295.lem_apriori2_unlinked_counterexample`,
  `Papers.arxiv_2211_12295.lem_apriori2_freeWave_scaling_counterexample`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral

/-! ### 1. `paperNorm` equivalence helpers and Lemma 3.2 in `paperNorm` (`1 < R`) -/

section PaperNormLemmas

/-- Nonnegativity of `paperNorm`. -/
theorem paperNorm_nonneg (R a T : ℝ) (U : ℝ → ℝ → ℝ) : 0 ≤ paperNorm R a T U := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, t, _, rfl⟩
  exact abs_nonneg _

/-- Supremum characterization for `paperNorm`: if `|paperWeight R a x t * U x t| ≤ M` on
`ℝ × [0, T]` with `0 ≤ M`, then `paperNorm R a T U ≤ M`. -/
theorem paperNorm_le {R a T M : ℝ} (hM : 0 ≤ M) {U : ℝ → ℝ → ℝ}
    (h : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |paperWeight R a x t * U x t| ≤ M) :
    paperNorm R a T U ≤ M := by
  refine Real.sSup_le ?_ hM
  rintro r ⟨x, t, ht, rfl⟩
  exact h x t ht

/-- Boundedness of the `paperWeight` pointwise norm set for a continuous cone-supported function
when `1 < R` and `0 ≤ T`. -/
theorem bddAbove_paperNorm_set_of_one_lt {R a T : ℝ} (hR : 1 < R) (hT : 0 ≤ T)
    {U : ℝ → ℝ → ℝ} (hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hU_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) :
    BddAbove { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |paperWeight R a x t * U x t| } := by
  obtain ⟨Mw, hMw⟩ := bddAbove_weightedNorm_set (a := a) hR.le hT hU_cont hU_supp
  let K : ℝ := 1 + Real.log 2 / Real.log R
  have hK : 0 < K := by
    have : 0 < Real.log R := Real.log_pos hR
    positivity
  refine ⟨K * max Mw 0, ?_⟩
  rintro r ⟨x, t, ht, rfl⟩
  have hw_nn : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR.le a x ht.1).le
  have hp_nn : 0 ≤ paperWeight R a x t := (paperWeight_pos_of_one_lt hR a x ht.1).le
  have hpeq := (paperWeight_equiv_charNormWeight_of_one_lt hR a x ht.1).2
  have hwm : |charNormWeight R a x t * U x t| ≤ max Mw 0 :=
    (hMw ⟨x, t, ht, rfl⟩).trans (le_max_left _ _)
  rw [abs_mul, abs_of_nonneg hp_nn]
  rw [abs_mul, abs_of_nonneg hw_nn] at hwm
  calc
    paperWeight R a x t * |U x t|
      ≤ (K * charNormWeight R a x t) * |U x t| :=
        mul_le_mul_of_nonneg_right hpeq (abs_nonneg _)
    _ = K * (charNormWeight R a x t * |U x t|) := by ring
    _ ≤ K * max Mw 0 := mul_le_mul_of_nonneg_left hwm hK.le

/-- Comparison `weightedNorm ≤ paperNorm` for `1 < R` on continuous cone-supported functions. -/
theorem weightedNorm_le_paperNorm_of_one_lt {R a T : ℝ} (hR : 1 < R) (hT : 0 ≤ T)
    {U : ℝ → ℝ → ℝ} (hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hU_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) :
    weightedNorm R a T U ≤ paperNorm R a T U := by
  have hbdd_p := bddAbove_paperNorm_set_of_one_lt (a := a) hR hT hU_cont hU_supp
  refine weightedNorm_le (paperNorm_nonneg R a T U) fun x t ht ↦ ?_
  have hw_nn : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR.le a x ht.1).le
  have hp_nn : 0 ≤ paperWeight R a x t := (paperWeight_pos_of_one_lt hR a x ht.1).le
  have hpeq := (paperWeight_equiv_charNormWeight_of_one_lt hR a x ht.1).1
  have hmem : |paperWeight R a x t * U x t| ≤ paperNorm R a T U :=
    le_csSup hbdd_p ⟨x, t, ht, rfl⟩
  rw [abs_mul, abs_of_nonneg hw_nn]
  rw [abs_mul, abs_of_nonneg hp_nn] at hmem
  exact (mul_le_mul_of_nonneg_right hpeq (abs_nonneg _)).trans hmem

/-- Comparison `paperNorm ≤ (1 + log 2 / log R) * weightedNorm` for `1 < R` on continuous
cone-supported functions. -/
theorem paperNorm_le_mul_weightedNorm_of_one_lt {R a T : ℝ} (hR : 1 < R) (hT : 0 ≤ T)
    {U : ℝ → ℝ → ℝ} (hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hU_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) :
    paperNorm R a T U ≤ (1 + Real.log 2 / Real.log R) * weightedNorm R a T U := by
  let K : ℝ := 1 + Real.log 2 / Real.log R
  have hK : 0 < K := by
    have : 0 < Real.log R := Real.log_pos hR
    positivity
  have hbdd_w := bddAbove_weightedNorm_set (a := a) hR.le hT hU_cont hU_supp
  refine paperNorm_le (mul_nonneg hK.le (weightedNorm_nonneg R a T U)) fun x t ht ↦ ?_
  have hw_nn : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR.le a x ht.1).le
  have hp_nn : 0 ≤ paperWeight R a x t := (paperWeight_pos_of_one_lt hR a x ht.1).le
  have hpeq := (paperWeight_equiv_charNormWeight_of_one_lt hR a x ht.1).2
  have hwm := abs_mul_charNormWeight_le_weightedNorm hbdd_w x ht
  rw [abs_mul, abs_of_nonneg hp_nn]
  rw [abs_mul, abs_of_nonneg hw_nn] at hwm
  calc
    paperWeight R a x t * |U x t|
      ≤ (K * charNormWeight R a x t) * |U x t| :=
        mul_le_mul_of_nonneg_right hpeq (abs_nonneg _)
    _ = K * (charNormWeight R a x t * |U x t|) := by ring
    _ ≤ K * weightedNorm R a T U := mul_le_mul_of_nonneg_left hwm hK.le

/-- **Lemma 3.2** on literal `paperNorm` for `1 < R`:
`‖L'_{a,b}(|U⁰|^{p-j} |U|^j)‖ ≤ C M₀^{p-j} (D_a(T) ‖U‖)^j` for `j ∈ {0, 1}`. -/
theorem paperNorm_duhamelDtOp_mixed_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T M0 : ℝ}, 0 ≤ T → 0 ≤ M0 →
        ∀ {U0 U : ℝ → ℝ → ℝ},
          ContinuousOn (Function.uncurry U0) (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ¬ (max 0 (t - R) ≤ |x| ∧ |x| ≤ t + R) → U0 x t = 0) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |U0 x t| ≤ M0) →
          ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) →
          (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) →
          ∀ j : ℕ, j ≤ 1 →
            paperNorm R a T
                (duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ))) ≤
              C * M0 ^ (p - (j : ℝ)) * (lifespanWeightD a R T * paperNorm R a T U) ^ j := by
  obtain ⟨Cw, hCw, hmixed⟩ := weightedNorm_duhamelDtOp_mixed_le (a := a) (b := b) hp hR.le
  let K : ℝ := 1 + Real.log 2 / Real.log R
  have hK : 0 < K := by
    have : 0 < Real.log R := Real.log_pos hR
    positivity
  refine ⟨K * Cw, mul_pos hK hCw,
    fun {T M0} hT hM0 {U0 U} hU0_cont hU0_supp hU0_le hU_cont hU_supp j hj ↦ ?_⟩
  have hpj_nn : 0 ≤ p - (j : ℝ) := by
    have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    linarith
  have hv_cont : ContinuousOn
      (Function.uncurry fun y s ↦ |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ))
      (Set.univ ×ˢ Set.Icc 0 T) :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr hpj_nn)).continuousOn.comp
      hU0_cont (fun _ _ ↦ Set.mem_univ _)).mul
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr (Nat.cast_nonneg j))).continuousOn.comp
        hU_cont (fun _ _ ↦ Set.mem_univ _))
  have hdu_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| →
      duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ)) x t = 0 := by
    intro x t ht hx
    refine duhamelDtOp_eq_zero_of_cone_support ht.1 hx fun y s hs hy ↦ ?_
    have hnot : ¬ (max 0 (s - R) ≤ |y| ∧ |y| ≤ s + R) := fun h ↦ by linarith [h.2]
    rw [hU0_supp y s ⟨hs.1, hs.2.trans ht.2⟩ hnot, abs_zero,
      Real.zero_rpow (by
        have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
        linarith),
      zero_mul]
  have hp_le := paperNorm_le_mul_weightedNorm_of_one_lt (a := a) hR hT
    (continuousOn_duhamelDtOp hT hv_cont) hdu_supp
  have hw_le_p := weightedNorm_le_paperNorm_of_one_lt (a := a) hR hT hU_cont hU_supp
  have hD_nn : 0 ≤ lifespanWeightD a R T := (lifespanWeightD_pos (a := a) hR.le hT).le
  have hpow_le : (lifespanWeightD a R T * weightedNorm R a T U) ^ j ≤
      (lifespanWeightD a R T * paperNorm R a T U) ^ j :=
    pow_le_pow_left₀ (mul_nonneg hD_nn (weightedNorm_nonneg R a T U))
      (mul_le_mul_of_nonneg_left hw_le_p hD_nn) j
  calc
    paperNorm R a T
        (duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ)))
      ≤ K * weightedNorm R a T
          (duhamelDtOp a b (fun y s ↦ |U0 y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ))) := hp_le
    _ ≤ K * (Cw * M0 ^ (p - (j : ℝ)) *
          (lifespanWeightD a R T * weightedNorm R a T U) ^ j) :=
        mul_le_mul_of_nonneg_left
          (hmixed hT hM0 hU0_cont hU0_supp hU0_le hU_cont hU_supp j hj) hK.le
    _ ≤ K * (Cw * M0 ^ (p - (j : ℝ)) *
          (lifespanWeightD a R T * paperNorm R a T U) ^ j) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hCw.le (Real.rpow_nonneg hM0 _))) hK.le
    _ = K * Cw * M0 ^ (p - (j : ℝ)) *
          (lifespanWeightD a R T * paperNorm R a T U) ^ j := by ring

/-- Specialization of **Lemma 3.2** on literal `paperNorm` (`1 < R`) to `U⁰ = freeWaveDt f g`. -/
theorem paperNorm_duhamelDtOp_freeWave_mixed_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T Mf Mg : ℝ}, 0 ≤ T → 0 ≤ Mf → 0 ≤ Mg →
        ∀ {f g : ℝ → ℝ},
          ContDiff ℝ 1 f → Continuous g →
          tsupport f ⊆ Set.Icc (-R) R → tsupport g ⊆ Set.Icc (-R) R →
          (∀ z : ℝ, |deriv f z| ≤ Mf) → (∀ z : ℝ, |g z| ≤ Mg) →
          ∀ {U : ℝ → ℝ → ℝ},
            ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) →
            (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) →
            ∀ j : ℕ, j ≤ 1 →
              paperNorm R a T
                  (duhamelDtOp a b
                    (fun y s ↦
                      |freeWaveDt f g y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ))) ≤
                C * (Mf + Mg) ^ (p - (j : ℝ)) *
                  (lifespanWeightD a R T * paperNorm R a T U) ^ j := by
  obtain ⟨C, hC, hmixed⟩ := paperNorm_duhamelDtOp_mixed_le (a := a) (b := b) hp hR
  refine ⟨C, hC, fun {T Mf Mg} hT hMf hMg {f g} hf hg hf_supp hg_supp
    hMf_le hMg_le {U} hU_cont hU_supp j hj ↦ ?_⟩
  have hfw_cont : Continuous (Function.uncurry (freeWaveDt f g)) := by
    have hf1 : Continuous (deriv f) := hf.continuous_deriv_one
    change Continuous fun q : ℝ × ℝ ↦
      2⁻¹ * (deriv f (q.1 + q.2) - deriv f (q.1 - q.2) + g (q.1 + q.2) + g (q.1 - q.2))
    exact continuous_const.mul
      ((((hf1.comp (continuous_fst.add continuous_snd)).sub
        (hf1.comp (continuous_fst.sub continuous_snd))).add
        (hg.comp (continuous_fst.add continuous_snd))).add
        (hg.comp (continuous_fst.sub continuous_snd)))
  have hU0_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      ¬ (max 0 (t - R) ≤ |x| ∧ |x| ≤ t + R) → freeWaveDt f g x t = 0 :=
    fun x t ht hx ↦ freeWaveDt_eq_zero_of_notMem_strip hf_supp hg_supp ht.1 hx
  have hU0_le : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |freeWaveDt f g x t| ≤ Mf + Mg := by
    intro x t _
    rw [freeWaveDt_def, abs_mul, abs_of_nonneg (by norm_num)]
    have h1 := abs_add_le (deriv f (x + t) - deriv f (x - t) + g (x + t)) (g (x - t))
    have h2 := abs_add_le (deriv f (x + t) - deriv f (x - t)) (g (x + t))
    have h3 := abs_sub (deriv f (x + t)) (deriv f (x - t))
    linarith [hMf_le (x + t), hMf_le (x - t), hMg_le (x + t), hMg_le (x - t)]
  exact hmixed hT (add_nonneg hMf hMg) hfw_cont.continuousOn hU0_supp hU0_le
    hU_cont hU_supp j hj

end PaperNormLemmas

/-! ### 2. The paper's `L^p(ℝ)` initial-data norm and corrected `M^{p-j}` mixed bounds -/

section LpDataNorm

/-- Initial-data `L^p(ℝ)` norm sum `M = ‖f'‖_{L^p} + ‖f''‖_{L^p} + ‖g‖_{L^p} + ‖g'‖_{L^p}` from
Section 3 (`main.tex:747`). -/
def paperDataLpNorm (p : ℝ) (f g : ℝ → ℝ) : ℝ :=
  (∫ x : ℝ, |deriv f x| ^ p) ^ p⁻¹ +
    (∫ x : ℝ, |deriv (deriv f) x| ^ p) ^ p⁻¹ +
    (∫ x : ℝ, |g x| ^ p) ^ p⁻¹ +
    (∫ x : ℝ, |deriv g x| ^ p) ^ p⁻¹

theorem paperDataLpNorm_def (p : ℝ) (f g : ℝ → ℝ) :
    paperDataLpNorm p f g =
      (∫ x : ℝ, |deriv f x| ^ p) ^ p⁻¹ +
        (∫ x : ℝ, |deriv (deriv f) x| ^ p) ^ p⁻¹ +
        (∫ x : ℝ, |g x| ^ p) ^ p⁻¹ +
        (∫ x : ℝ, |deriv g x| ^ p) ^ p⁻¹ :=
  rfl

/-- Nonnegativity of `paperDataLpNorm`. -/
theorem paperDataLpNorm_nonneg (p : ℝ) (f g : ℝ → ℝ) : 0 ≤ paperDataLpNorm p f g := by
  unfold paperDataLpNorm
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
    exact Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

@[simp]
theorem paperDataLpNorm_zero_zero {p : ℝ} (hp : 0 < p) : paperDataLpNorm p 0 0 = 0 := by
  simp [paperDataLpNorm, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- Positive scalar homogeneity of `paperDataLpNorm` when `f = 0`. -/
theorem paperDataLpNorm_zero_smul {p c : ℝ} (hp : 0 < p) (hc : 0 < c) (g : ℝ → ℝ) :
    paperDataLpNorm p 0 (c • g) = c * paperDataLpNorm p 0 g := by
  have hzero : ∀ x : ℝ, deriv (0 : ℝ → ℝ) x = 0 := fun _ ↦ by simp
  have hzero2 : ∀ x : ℝ, deriv (deriv (0 : ℝ → ℝ)) x = 0 := fun _ ↦ by simp
  have hscale : ∀ h : ℝ → ℝ, (∫ x : ℝ, |c * h x| ^ p) ^ p⁻¹ = c * (∫ x : ℝ, |h x| ^ p) ^ p⁻¹ := by
    intro h
    have hint_nn : 0 ≤ ∫ x : ℝ, |h x| ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have heq : (fun x : ℝ ↦ |c * h x| ^ p) = fun x : ℝ ↦ c ^ p * |h x| ^ p := by
      ext x
      rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
    rw [heq, MeasureTheory.integral_const_mul,
      Real.mul_rpow (Real.rpow_nonneg hc.le p) hint_nn,
      ← Real.rpow_mul hc.le, mul_inv_cancel₀ hp.ne', Real.rpow_one]
  have hg_smul : (fun x : ℝ ↦ |(c • g) x| ^ p) = fun x : ℝ ↦ |c * g x| ^ p := by
    ext x; simp [smul_eq_mul]
  have hdg_smul : (fun x : ℝ ↦ |deriv (c • g) x| ^ p) =
      fun x : ℝ ↦ |c * deriv g x| ^ p := by
    ext x
    rw [deriv_const_smul_field, smul_eq_mul]
  simp only [paperDataLpNorm, hzero, hzero2, abs_zero, Real.zero_rpow hp.ne',
    MeasureTheory.integral_zero, Real.zero_rpow (inv_ne_zero hp.ne'), zero_add]
  rw [hg_smul, hdg_smul, hscale g, hscale (deriv g), mul_add]

private lemma eq_zero_left_endpoint_of_tsupport_subset {R : ℝ} {h : ℝ → ℝ}
    (hh : Continuous h) (hh_supp : tsupport h ⊆ Set.Icc (-R) R) : h (-R) = 0 := by
  have hev : ∀ y ∈ Set.Iio (-R), (0 : ℝ) = h y := by
    intro y hy
    have hnot : y ∉ tsupport h := fun hmem ↦ by linarith [(hh_supp hmem).1, Set.mem_Iio.mp hy]
    exact (Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)).symm
  have htend1 : Tendsto h (𝓝[<] (-R)) (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall hev)
  have htend2 : Tendsto h (𝓝[<] (-R)) (𝓝 (h (-R))) :=
    hh.continuousAt.continuousWithinAt
  exact tendsto_nhds_unique htend2 htend1

/-- 1D `W^{1,p} ↪ L^∞` Sobolev bound for compactly supported `C¹` functions on `[-R, R]`. -/
theorem abs_le_rpow_mul_lpNorm_of_tsupport {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hh_supp : tsupport h ⊆ Set.Icc (-R) R) (z : ℝ) :
    |h z| ≤ (2 * R) ^ (1 - p⁻¹) * (∫ x : ℝ, |deriv h x| ^ p) ^ p⁻¹ := by
  have hp0 : 0 < p := by linarith
  have h2R : 0 < 2 * R := by linarith
  by_cases hz : z ∈ Set.Icc (-R) R
  · have hleft : h (-R) = 0 := eq_zero_left_endpoint_of_tsupport_subset hh.continuous hh_supp
    have hderiv_cont : Continuous (deriv h) := hh.continuous_deriv_one
    have hftc : ∫ y in (-R)..z, deriv h y = h z - h (-R) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (hh.differentiable one_ne_zero y).hasDerivAt)
        (hderiv_cont.intervalIntegrable (-R) z)
    rw [hleft, sub_zero] at hftc
    have habs_int : |h z| ≤ ∫ y in (-R)..R, |deriv h y| := by
      have h1 : |h z| ≤ ∫ y in (-R)..z, |deriv h y| := by
        rw [← hftc]
        exact intervalIntegral.abs_integral_le_integral_abs hz.1
      have h2 : ∫ y in (-R)..z, |deriv h y| ≤ ∫ y in (-R)..R, |deriv h y| :=
        intervalIntegral.integral_mono_interval le_rfl hz.1 hz.2
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hderiv_cont.abs.intervalIntegrable (-R) R)
      exact h1.trans h2
    let μ : Measure ℝ := volume.restrict (Set.Ioc (-R) R)
    have hμ_real : μ.real Set.univ = 2 * R := by
      simp only [μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
      have hsub : R - -R = 2 * R := by ring
      rw [hsub, ENNReal.toReal_ofReal h2R.le]
    have hμ_ne : μ ≠ 0 := by
      intro h0
      simp [h0] at hμ_real
      linarith
    have : NeZero μ := ⟨hμ_ne⟩
    have hδ_int : Integrable (fun y ↦ |deriv h y|) μ :=
      (hderiv_cont.abs.continuousOn.intervalIntegrable_of_Icc (by linarith)).1
    have hgδ_int : Integrable (fun y ↦ |deriv h y| ^ p) μ :=
      ((hderiv_cont.abs.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.intervalIntegrable_of_Icc
        (by linarith)).1
    have hjensen := PaperLib.ConvexOn.map_average_le_real (convexOn_rpow hp.le) (μ := μ)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hδ_int hgδ_int
    simp only [average_eq, hμ_real, smul_eq_mul] at hjensen
    have hint_nn : 0 ≤ ∫ y in (-R)..R, |deriv h y| :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
    have havg_eq : ((2 * R)⁻¹ * ∫ y in (-R)..R, |deriv h y|) ^ p =
        (2 * R) ^ (-p) * (∫ y in (-R)..R, |deriv h y|) ^ p := by
      rw [Real.mul_rpow (inv_nonneg.mpr h2R.le) hint_nn,
        Real.inv_rpow h2R.le, ← Real.rpow_neg h2R.le]
    have hIoc_eq : ∫ y, |deriv h y| ∂μ = ∫ y in (-R)..R, |deriv h y| :=
      (intervalIntegral.integral_of_le (by linarith)).symm
    have hIoc_eq_p : ∫ y, |deriv h y| ^ p ∂μ = ∫ y in (-R)..R, |deriv h y| ^ p :=
      (intervalIntegral.integral_of_le (by linarith)).symm
    rw [hIoc_eq, hIoc_eq_p, havg_eq] at hjensen
    have hp_ineq : |h z| ^ p ≤ (2 * R) ^ (p - 1) * ∫ y in (-R)..R, |deriv h y| ^ p := by
      have htri : |h z| ^ p ≤ (∫ y in (-R)..R, |deriv h y|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) habs_int hp0.le
      have hmul := mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg h2R.le p)
      have hpow_cancel : (2 * R) ^ p * (2 * R) ^ (-p) = 1 := by
        rw [← Real.rpow_add h2R, add_neg_cancel, Real.rpow_zero]
      have hpow_p1 : (2 * R) ^ p * (2 * R)⁻¹ = (2 * R) ^ (p - 1) := by
        rw [← Real.rpow_neg_one (2 * R), ← Real.rpow_add h2R]; ring_nf
      calc
        |h z| ^ p ≤ (∫ y in (-R)..R, |deriv h y|) ^ p := htri
        _ = (2 * R) ^ p * ((2 * R) ^ (-p) * (∫ y in (-R)..R, |deriv h y|) ^ p) := by
            rw [← mul_assoc, hpow_cancel, one_mul]
        _ ≤ (2 * R) ^ p * ((2 * R)⁻¹ * ∫ y in (-R)..R, |deriv h y| ^ p) := hmul
        _ = (2 * R) ^ (p - 1) * ∫ y in (-R)..R, |deriv h y| ^ p := by
            rw [← mul_assoc, hpow_p1]
    have hint_full : ∫ y in (-R)..R, |deriv h y| ^ p = ∫ y : ℝ, |deriv h y| ^ p := by
      have hcompl : ∀ y : ℝ, y ∉ Set.Icc (-R) R → |deriv h y| ^ p = 0 := by
        intro y hy
        have hnot : y ∉ tsupport (deriv h) := fun hm ↦ hy (hh_supp (tsupport_deriv_subset hm))
        have hd0 : deriv h y = 0 := Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
        rw [hd0, abs_zero, Real.zero_rpow hp0.ne']
      rw [intervalIntegral.integral_of_le (by linarith),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl
    rw [hint_full] at hp_ineq
    have hint_full_nn : 0 ≤ ∫ y : ℝ, |deriv h y| ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hp_ineq
      (inv_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg h2R.le _) hint_full_nn,
      ← Real.rpow_mul h2R.le] at hrpow
    have hexp : (p - 1) * p⁻¹ = 1 - p⁻¹ := by field_simp [hp0.ne']
    rwa [hexp] at hrpow
  · have hnot : z ∉ tsupport h := fun hm ↦ hz (hh_supp hm)
    have hz0 : h z = 0 := Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
    rw [hz0, abs_zero]
    have hint_full_nn : 0 ≤ ∫ x : ℝ, |deriv h x| ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
    exact mul_nonneg (Real.rpow_nonneg h2R.le _) (Real.rpow_nonneg hint_full_nn _)

/-- **Corrected Lemma 3.2** for `U⁰ = freeWaveDt f g` in literal `paperNorm` (`1 < R`) using the
paper's `L^p(ℝ)` norm `M = paperDataLpNorm p f g` raised to the homogeneous power `p - j`. -/
theorem paperNorm_duhamelDtOp_freeWave_mixed_lp_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ}, 0 ≤ T →
        ∀ {f g : ℝ → ℝ},
          ContDiff ℝ 2 f → ContDiff ℝ 1 g →
          tsupport f ⊆ Set.Icc (-R) R → tsupport g ⊆ Set.Icc (-R) R →
          ∀ {U : ℝ → ℝ → ℝ},
            ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) →
            (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) →
            ∀ j : ℕ, j ≤ 1 →
              paperNorm R a T
                  (duhamelDtOp a b
                    (fun y s ↦
                      |freeWaveDt f g y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ))) ≤
                C * (paperDataLpNorm p f g) ^ (p - (j : ℝ)) *
                  (lifespanWeightD a R T * paperNorm R a T U) ^ j := by
  obtain ⟨C₀, hC₀, hmixed⟩ := paperNorm_duhamelDtOp_freeWave_mixed_le (a := a) (b := b) hp hR
  have h2R : 0 < 2 * R := by linarith
  let Ks : ℝ := (2 * R) ^ (1 - p⁻¹)
  have hKs : 0 < Ks := Real.rpow_pos_of_pos h2R _
  refine ⟨C₀ * max 1 (Ks ^ p), mul_pos hC₀ (lt_max_iff.mpr (Or.inl zero_lt_one)),
    fun {T} hT {f g} hf hg hf_supp hg_supp {U} hU_cont hU_supp j hj ↦ ?_⟩
  let Mf : ℝ := Ks * (∫ x : ℝ, |deriv (deriv f) x| ^ p) ^ p⁻¹
  let Mg : ℝ := Ks * (∫ x : ℝ, |deriv g x| ^ p) ^ p⁻¹
  have hMf_nn : 0 ≤ Mf := mul_nonneg hKs.le
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
  have hMg_nn : 0 ≤ Mg := mul_nonneg hKs.le
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
  have hf_supp' : tsupport (deriv f) ⊆ Set.Icc (-R) R := tsupport_deriv_subset.trans hf_supp
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hMf_le : ∀ z : ℝ, |deriv f z| ≤ Mf :=
    fun z ↦ abs_le_rpow_mul_lpNorm_of_tsupport hp (by linarith) hf1 hf_supp' z
  have hMg_le : ∀ z : ℝ, |g z| ≤ Mg :=
    fun z ↦ abs_le_rpow_mul_lpNorm_of_tsupport hp (by linarith) hg hg_supp z
  have hsum_le : Mf + Mg ≤ Ks * paperDataLpNorm p f g := by
    have hnn1 : 0 ≤ (∫ x : ℝ, |deriv f x| ^ p) ^ p⁻¹ :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    have hnn2 : 0 ≤ (∫ x : ℝ, |g x| ^ p) ^ p⁻¹ :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    dsimp [Mf, Mg, paperDataLpNorm]
    nlinarith
  have hpj_nn : 0 ≤ p - (j : ℝ) := by
    have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    linarith
  have hpj_le : p - (j : ℝ) ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hKs_pow : Ks ^ (p - (j : ℝ)) ≤ max 1 (Ks ^ p) := by
    rcases le_or_gt Ks 1 with hK1 | hK1
    · exact (Real.rpow_le_one hKs.le hK1 hpj_nn).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hK1.le hpj_le).trans (le_max_right _ _)
  have hM_pow : (Mf + Mg) ^ (p - (j : ℝ)) ≤
      max 1 (Ks ^ p) * (paperDataLpNorm p f g) ^ (p - (j : ℝ)) := by
    calc
      (Mf + Mg) ^ (p - (j : ℝ))
        ≤ (Ks * paperDataLpNorm p f g) ^ (p - (j : ℝ)) :=
          Real.rpow_le_rpow (add_nonneg hMf_nn hMg_nn) hsum_le hpj_nn
      _ = Ks ^ (p - (j : ℝ)) * (paperDataLpNorm p f g) ^ (p - (j : ℝ)) :=
          Real.mul_rpow hKs.le (paperDataLpNorm_nonneg p f g)
      _ ≤ max 1 (Ks ^ p) * (paperDataLpNorm p f g) ^ (p - (j : ℝ)) :=
          mul_le_mul_of_nonneg_right hKs_pow
            (Real.rpow_nonneg (paperDataLpNorm_nonneg p f g) _)
  have hD_nn : 0 ≤ (lifespanWeightD a R T * paperNorm R a T U) ^ j :=
    pow_nonneg (mul_nonneg (lifespanWeightD_pos (a := a) hR.le hT).le
      (paperNorm_nonneg R a T U)) j
  calc
    paperNorm R a T
        (duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ)))
      ≤ C₀ * (Mf + Mg) ^ (p - (j : ℝ)) * (lifespanWeightD a R T * paperNorm R a T U) ^ j :=
        hmixed hT hMf_nn hMg_nn hf.of_succ hg.continuous hf_supp hg_supp hMf_le hMg_le
          hU_cont hU_supp j hj
    _ ≤ C₀ * (max 1 (Ks ^ p) * (paperDataLpNorm p f g) ^ (p - (j : ℝ))) *
          (lifespanWeightD a R T * paperNorm R a T U) ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_pow hC₀.le) hD_nn
    _ = C₀ * max 1 (Ks ^ p) * (paperDataLpNorm p f g) ^ (p - (j : ℝ)) *
          (lifespanWeightD a R T * paperNorm R a T U) ^ j := by ring

/-- **Corrected Lemma 3.2** for `U⁰ = freeWaveDt f g` in `weightedNorm` (`1 ≤ R`) using the
paper's `L^p(ℝ)` norm `M = paperDataLpNorm p f g` raised to the homogeneous power `p - j`. -/
theorem weightedNorm_duhamelDtOp_freeWave_mixed_lp_le {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ}, 0 ≤ T →
        ∀ {f g : ℝ → ℝ},
          ContDiff ℝ 2 f → ContDiff ℝ 1 g →
          tsupport f ⊆ Set.Icc (-R) R → tsupport g ⊆ Set.Icc (-R) R →
          ∀ {U : ℝ → ℝ → ℝ},
            ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) →
            (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) →
            ∀ j : ℕ, j ≤ 1 →
              weightedNorm R a T
                  (duhamelDtOp a b
                    (fun y s ↦
                      |freeWaveDt f g y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ))) ≤
                C * (paperDataLpNorm p f g) ^ (p - (j : ℝ)) *
                  (lifespanWeightD a R T * weightedNorm R a T U) ^ j := by
  obtain ⟨C₀, hC₀, hmixed⟩ := weightedNorm_duhamelDtOp_freeWave_mixed_le (a := a) (b := b) hp hR
  have h2R : 0 < 2 * R := by linarith
  let Ks : ℝ := (2 * R) ^ (1 - p⁻¹)
  have hKs : 0 < Ks := Real.rpow_pos_of_pos h2R _
  refine ⟨C₀ * max 1 (Ks ^ p), mul_pos hC₀ (lt_max_iff.mpr (Or.inl zero_lt_one)),
    fun {T} hT {f g} hf hg hf_supp hg_supp {U} hU_cont hU_supp j hj ↦ ?_⟩
  let Mf : ℝ := Ks * (∫ x : ℝ, |deriv (deriv f) x| ^ p) ^ p⁻¹
  let Mg : ℝ := Ks * (∫ x : ℝ, |deriv g x| ^ p) ^ p⁻¹
  have hMf_nn : 0 ≤ Mf := mul_nonneg hKs.le
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
  have hMg_nn : 0 ≤ Mg := mul_nonneg hKs.le
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _)
  have hf_supp' : tsupport (deriv f) ⊆ Set.Icc (-R) R := tsupport_deriv_subset.trans hf_supp
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hMf_le : ∀ z : ℝ, |deriv f z| ≤ Mf :=
    fun z ↦ abs_le_rpow_mul_lpNorm_of_tsupport hp (by linarith) hf1 hf_supp' z
  have hMg_le : ∀ z : ℝ, |g z| ≤ Mg :=
    fun z ↦ abs_le_rpow_mul_lpNorm_of_tsupport hp (by linarith) hg hg_supp z
  have hsum_le : Mf + Mg ≤ Ks * paperDataLpNorm p f g := by
    dsimp [Mf, Mg, paperDataLpNorm]
    have hnn1 : 0 ≤ (∫ x : ℝ, |deriv f x| ^ p) ^ p⁻¹ :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    have hnn2 : 0 ≤ (∫ x : ℝ, |g x| ^ p) ^ p⁻¹ :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    nlinarith
  have hpj_nn : 0 ≤ p - (j : ℝ) := by
    have : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    linarith
  have hpj_le : p - (j : ℝ) ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hKs_pow : Ks ^ (p - (j : ℝ)) ≤ max 1 (Ks ^ p) := by
    rcases le_or_gt Ks 1 with hK1 | hK1
    · exact (Real.rpow_le_one hKs.le hK1 hpj_nn).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_le hK1.le hpj_le).trans (le_max_right _ _)
  have hM_pow : (Mf + Mg) ^ (p - (j : ℝ)) ≤
      max 1 (Ks ^ p) * (paperDataLpNorm p f g) ^ (p - (j : ℝ)) := by
    calc
      (Mf + Mg) ^ (p - (j : ℝ))
        ≤ (Ks * paperDataLpNorm p f g) ^ (p - (j : ℝ)) :=
          Real.rpow_le_rpow (add_nonneg hMf_nn hMg_nn) hsum_le hpj_nn
      _ = Ks ^ (p - (j : ℝ)) * (paperDataLpNorm p f g) ^ (p - (j : ℝ)) :=
          Real.mul_rpow hKs.le (paperDataLpNorm_nonneg p f g)
      _ ≤ max 1 (Ks ^ p) * (paperDataLpNorm p f g) ^ (p - (j : ℝ)) :=
          mul_le_mul_of_nonneg_right hKs_pow
            (Real.rpow_nonneg (paperDataLpNorm_nonneg p f g) _)
  have hD_nn : 0 ≤ (lifespanWeightD a R T * weightedNorm R a T U) ^ j :=
    pow_nonneg (mul_nonneg (lifespanWeightD_pos (a := a) hR hT).le
      (weightedNorm_nonneg R a T U)) j
  calc
    weightedNorm R a T
        (duhamelDtOp a b (fun y s ↦ |freeWaveDt f g y s| ^ (p - (j : ℝ)) * |U y s| ^ (j : ℝ)))
      ≤ C₀ * (Mf + Mg) ^ (p - (j : ℝ)) * (lifespanWeightD a R T * weightedNorm R a T U) ^ j :=
        hmixed hT hMf_nn hMg_nn hf.of_succ hg.continuous hf_supp hg_supp hMf_le hMg_le
          hU_cont hU_supp j hj
    _ ≤ C₀ * (max 1 (Ks ^ p) * (paperDataLpNorm p f g) ^ (p - (j : ℝ))) *
          (lifespanWeightD a R T * weightedNorm R a T U) ^ j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_pow hC₀.le) hD_nn
    _ = C₀ * max 1 (Ks ^ p) * (paperDataLpNorm p f g) ^ (p - (j : ℝ)) *
          (lifespanWeightD a R T * weightedNorm R a T U) ^ j := by ring

end LpDataNorm

/-! ### 3. Counterexamples to literal Section 3 discrepancies (`lem:apriori1`, `lem:apriori2`) -/

section AprioriDiscrepancyCounterexamples

private def testBumpData : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def testBump : ℝ → ℝ := testBumpData

private lemma contDiff_testBump {n : ℕ} : ContDiff ℝ n testBump :=
  testBumpData.contDiff

private lemma tsupport_testBump_subset {R : ℝ} (hR : 1 ≤ R) :
    tsupport testBump ⊆ Set.Icc (-R) R := by
  change tsupport (testBumpData : ℝ → ℝ) ⊆ Set.Icc (-R) R
  rw [testBumpData.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  exact abs_le.mp (hx.trans hR)

private lemma testBump_eq_one_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : testBump x = 1 :=
  testBumpData.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, sub_zero])

private lemma testBump_nonneg (x : ℝ) : 0 ≤ testBump x :=
  testBumpData.nonneg' x

/-- Counterexample witnessing the `R = 1, a = 0` singularity in the literal weight (`main.tex:678`)
and norm of **Lemma 3.1** (`lem:apriori1`, `main.tex:700-721`): at `(a, R) = (0, 1)` (permitted by
standing `1 ≤ R`), `Real.log (0 + |0| + 1) = 0`, and there exists a smooth cone-supported
function `U` on `ℝ × [0, 1]` whose pointwise weighted set is unbounded above (`¬ BddAbove`). -/
theorem lem_apriori1_R1_singularity_counterexample :
    Real.log ((0 : ℝ) + |(0 : ℝ)| + 1) = 0 ∧
      ∃ U : ℝ → ℝ → ℝ,
        ContDiff ℝ 2 (fun x ↦ U x 0) ∧
        ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, t + 1 < |x| → U x t = 0) ∧
        ¬ BddAbove { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc (0 : ℝ) 1,
          r = |paperWeight 1 0 x t * U x t| } := by
  refine ⟨by norm_num, fun x _ ↦ testBump x, contDiff_testBump,
    (contDiff_testBump (n := 0)).continuous.comp continuous_fst |>.continuousOn, ?_, ?_⟩
  · intro x t ht hx
    have hnot : x ∉ tsupport testBump := fun h ↦ by
      have h1 := (tsupport_testBump_subset le_rfl) h
      linarith [abs_le.mpr h1, ht.1]
    exact Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
  · intro ⟨M, hM⟩
    let t : ℝ := 1 / (max M 0 + 2)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one (by positivity)]
      linarith [le_max_right M 0]
    have hmem : |paperWeight 1 0 0 t * testBump 0| ≤ M := hM ⟨0, t, ⟨ht_pos.le, ht_le⟩, rfl⟩
    have hw_eq : paperWeight 1 0 0 t = (Real.log (1 + t))⁻¹ := by
      have hnot' : ¬ ((1 : ℝ) < t) := not_lt.mpr ht_le
      rw [paperWeight_def]
      simp only [abs_zero, sub_zero, hnot', lt_irrefl, add_zero, ↓reduceIte]
      rw [add_comm t 1]
    have hb0 : testBump 0 = 1 := testBump_eq_one_of_abs_le_half (by norm_num)
    have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    have hlog_le : Real.log (1 + t) ≤ t := by
      simpa using Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + t)
    have hinv_ge : t⁻¹ ≤ (Real.log (1 + t))⁻¹ := inv_anti₀ hlog_pos hlog_le
    have hw_ge : max M 0 + 2 ≤ |paperWeight 1 0 0 t * testBump 0| := by
      rw [hw_eq, hb0, mul_one, abs_of_pos (inv_pos.mpr hlog_pos)]
      calc
        max M 0 + 2 = t⁻¹ := by dsimp [t]; rw [one_div, inv_inv]
        _ ≤ (Real.log (1 + t))⁻¹ := hinv_ge
    linarith [le_max_left M 0]

private lemma continuous_freeWaveDt_zero_testBump :
    Continuous (Function.uncurry (freeWaveDt 0 testBump)) := by
  have hd0 : ∀ z : ℝ, deriv (0 : ℝ → ℝ) z = 0 := fun _ ↦ by simp
  have heq : Function.uncurry (freeWaveDt 0 testBump) =
      fun q : ℝ × ℝ ↦ 2⁻¹ * (testBump (q.1 + q.2) + testBump (q.1 - q.2)) := by
    ext ⟨x, t⟩
    simp [Function.uncurry, freeWaveDt_def, hd0]
  rw [heq]
  have hb : Continuous testBump := (contDiff_testBump (n := 0)).continuous
  exact continuous_const.mul
    ((hb.comp (continuous_fst.add continuous_snd)).add
      (hb.comp (continuous_fst.sub continuous_snd)))

open scoped Pointwise in
private lemma paperNorm_const_mul {R a T c : ℝ} (hc : 0 ≤ c) (W : ℝ → ℝ → ℝ) :
    paperNorm R a T (fun x t ↦ c * W x t) = c * paperNorm R a T W := by
  have hset :
      { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |paperWeight R a x t * (c * W x t)| } =
        c • { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |paperWeight R a x t * W x t| } := by
    ext r
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨x, t, ht, rfl⟩
      refine ⟨|paperWeight R a x t * W x t|, ⟨x, t, ht, rfl⟩, ?_⟩
      rw [smul_eq_mul, show paperWeight R a x t * (c * W x t) =
        c * (paperWeight R a x t * W x t) by ring]
      conv_rhs => rw [abs_mul, abs_of_nonneg hc]
    · rintro ⟨r0, ⟨x, t, ht, rfl⟩, rfl⟩
      refine ⟨x, t, ht, ?_⟩
      rw [smul_eq_mul, show paperWeight R a x t * (c * W x t) =
        c * (paperWeight R a x t * W x t) by ring]
      conv_rhs => rw [abs_mul, abs_of_nonneg hc]
  rw [paperNorm_def, paperNorm_def, hset, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

private lemma duhamelDtOp_testBump_pos :
    0 < paperNorm 2 1 1 (duhamelDtOp 1 0 (fun y _ ↦ |testBump y| ^ (2 : ℝ))) := by
  let U0 : ℝ → ℝ → ℝ := fun y _ ↦ testBump y
  have hU0_cont : ContinuousOn (Function.uncurry U0) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((contDiff_testBump (n := 0)).continuous.comp continuous_fst).continuousOn
  have hsq_cont : ContinuousOn (Function.uncurry fun y _ ↦ |testBump y| ^ (2 : ℝ))
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).continuousOn.comp
      hU0_cont (fun _ _ ↦ Set.mem_univ _))
  have hdu_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, t + 2 < |x| →
      duhamelDtOp 1 0 (fun y _ ↦ |testBump y| ^ (2 : ℝ)) x t = 0 := by
    intro x t ht hx
    refine duhamelDtOp_eq_zero_of_cone_support ht.1 hx fun y s hs hy ↦ ?_
    have hnot : y ∉ tsupport testBump := fun hm ↦ by
      have h1 := (tsupport_testBump_subset (R := 2) (by norm_num)) hm
      linarith [abs_le.mpr h1, hs.1]
    have hy0 : testBump y = 0 :=
      Function.notMem_support.mp fun hsup ↦ hnot (subset_tsupport _ hsup)
    rw [hy0, abs_zero, Real.zero_rpow (by norm_num)]
  have hbdd := bddAbove_paperNorm_set_of_one_lt (a := 1) (R := 2) (T := 1) (by norm_num) zero_le_one
    (continuousOn_duhamelDtOp zero_le_one hsq_cont) hdu_supp
  have hmem : |paperWeight 2 1 0 1 * duhamelDtOp 1 0 (fun y _ ↦ |testBump y| ^ (2 : ℝ)) 0 1| ≤
      paperNorm 2 1 1 (duhamelDtOp 1 0 (fun y _ ↦ |testBump y| ^ (2 : ℝ))) :=
    le_csSup hbdd ⟨0, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hw1 : paperWeight 2 1 0 1 = 1 := by
    rw [paperWeight_def]
    simp
  have hfk_cont : Continuous fun s : ℝ ↦
      |testBump (0 + 1 - s)| ^ (2 : ℝ) * charKernel 1 0 (0 + 1 - s) s :=
    (((contDiff_testBump (n := 0)).continuous.comp
      ((continuous_const.add continuous_const).sub continuous_id)).abs.rpow_const
      (fun _ ↦ Or.inr (by norm_num))).mul
      ((contDiff_charKernel 1 0 (n := 0)).continuous.comp
        (((continuous_const.add continuous_const).sub continuous_id).prodMk continuous_id))
  have hint_p_pos : 0 < ∫ s in (0 : ℝ)..1,
      |testBump (0 + 1 - s)| ^ (2 : ℝ) * charKernel 1 0 (0 + 1 - s) s := by
    refine intervalIntegral.integral_pos zero_lt_one hfk_cont.continuousOn
      (fun s _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (charKernel_nonneg 1 0 _ s))
      ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    have hb0 : testBump (0 + 1 - 1) = 1 := by
      rw [show (0 : ℝ) + 1 - 1 = 0 by norm_num]
      exact testBump_eq_one_of_abs_le_half (x := 0) (by norm_num)
    rw [hb0, abs_one, Real.one_rpow, one_mul]
    exact charKernel_pos 1 0 _ 1
  have hint_m_nn : 0 ≤ ∫ s in (0 : ℝ)..1,
      |testBump (0 - 1 + s)| ^ (2 : ℝ) * charKernel 1 0 (0 - 1 + s) s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (charKernel_nonneg 1 0 _ s)
  have hdu_pos : 0 < duhamelDtOp 1 0 (fun y _ ↦ |testBump y| ^ (2 : ℝ)) 0 1 := by
    rw [duhamelDtOp_def]
    positivity
  have habs_pos : 0 <
      |paperWeight 2 1 0 1 * duhamelDtOp 1 0 (fun y _ ↦ |testBump y| ^ (2 : ℝ)) 0 1| := by
    rw [hw1, one_mul, abs_of_pos hdu_pos]
    exact hdu_pos
  exact habs_pos.trans_le hmem

/-- Counterexample 1 to the literal statement of **Lemma 3.2** (`lem:apriori2`,
`main.tex:722-743`): because `U⁰` is not linked to `(f, g)`, taking `(f, g) = (0, 0)` gives
`M = paperDataLpNorm 2 f g = 0` while `duhamelDtOp` applied to a nonzero smooth strip-supported
`U⁰` has strictly positive `paperNorm` (`= weightedNorm`) at `(p, a, b, R, T) = (2, 1, 0, 2, 1)`
(strictly away from `a = 0, R = 1`). -/
theorem lem_apriori2_unlinked_counterexample :
    ∃ f g : ℝ → ℝ, ContDiff ℝ 2 f ∧ ContDiff ℝ 1 g ∧
      tsupport f ⊆ Set.Icc (-2 : ℝ) 2 ∧ tsupport g ⊆ Set.Icc (-2 : ℝ) 2 ∧
      ∃ U0 U : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry U0) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ¬ (max 0 (t - 2) ≤ |x| ∧ |x| ≤ t + 2) → U0 x t = 0) ∧
        ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, t + 2 < |x| → U x t = 0) ∧
        ∀ C : ℝ,
          C * paperDataLpNorm 2 f g * (lifespanWeightD 1 2 1 * paperNorm 2 1 1 U) ^ (0 : ℕ) <
            paperNorm 2 1 1
              (duhamelDtOp 1 0
                (fun y s ↦ |U0 y s| ^ ((2 : ℝ) - (0 : ℕ)) * |U y s| ^ (0 : ℝ))) := by
  refine ⟨0, 0, contDiff_const, contDiff_const, by simp, by simp,
    fun y _ ↦ testBump y, 0,
    ((contDiff_testBump (n := 0)).continuous.comp continuous_fst).continuousOn,
    ?_, continuousOn_const, fun _ _ _ _ ↦ rfl, ?_⟩
  · intro x t ht hnot
    have hsupp : ∀ y ∈ tsupport testBump, max 0 (t - 2) ≤ |y| ∧ |y| ≤ t + 2 := by
      intro y hy
      have hy_abs : |y| ≤ 1 := abs_le.mpr ((tsupport_testBump_subset le_rfl) hy)
      have hmax0 : max 0 (t - 2) = 0 := max_eq_left (by linarith [ht.2])
      rw [hmax0]
      exact ⟨abs_nonneg y, by linarith [ht.1]⟩
    have hx_not : x ∉ tsupport testBump := fun hx ↦ hnot (hsupp x hx)
    exact Function.notMem_support.mp fun hs ↦ hx_not (subset_tsupport _ hs)
  · intro C
    have hM0 : paperDataLpNorm 2 (0 : ℝ → ℝ) 0 = 0 := paperDataLpNorm_zero_zero (by norm_num)
    simp only [Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one, hM0, mul_zero, pow_zero]
    exact duhamelDtOp_testBump_pos

private lemma duhamelDtOp_freeWave_testBump_j0_pos :
    0 < paperNorm 2 1 1
      (duhamelDtOp 1 0 (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ))) := by
  have hfw_cont := continuous_freeWaveDt_zero_testBump
  have hsq_cont : ContinuousOn (Function.uncurry fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ))
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).continuousOn.comp
      hfw_cont.continuousOn (fun _ _ ↦ Set.mem_univ _)
  have hdu_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, t + 2 < |x| →
      duhamelDtOp 1 0 (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ)) x t = 0 := by
    intro x t ht hx
    refine duhamelDtOp_eq_zero_of_cone_support ht.1 hx fun y s hs hy ↦ ?_
    have hnot : ¬ (max 0 (s - 2) ≤ |y| ∧ |y| ≤ s + 2) := fun h ↦ by linarith [h.2]
    rw [freeWaveDt_eq_zero_of_notMem_strip (R := 2) (by simp)
      (tsupport_testBump_subset (by norm_num)) hs.1 hnot, abs_zero, Real.zero_rpow (by norm_num)]
  have hbdd := bddAbove_paperNorm_set_of_one_lt (a := 1) (R := 2) (T := 1) (by norm_num) zero_le_one
    (continuousOn_duhamelDtOp zero_le_one hsq_cont) hdu_supp
  have hmem : |paperWeight 2 1 0 1 *
      duhamelDtOp 1 0 (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ)) 0 1| ≤
      paperNorm 2 1 1 (duhamelDtOp 1 0 (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ))) :=
    le_csSup hbdd ⟨0, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hw1 : paperWeight 2 1 0 1 = 1 := by
    rw [paperWeight_def]
    simp
  have hfk_cont : Continuous fun s : ℝ ↦
      |freeWaveDt 0 testBump (0 + 1 - s) s| ^ (2 : ℝ) * charKernel 1 0 (0 + 1 - s) s :=
    ((hfw_cont.comp (((continuous_const.add continuous_const).sub continuous_id).prodMk
      continuous_id)).abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).mul
      ((contDiff_charKernel 1 0 (n := 0)).continuous.comp
        (((continuous_const.add continuous_const).sub continuous_id).prodMk continuous_id))
  have hint_p_pos : 0 < ∫ s in (0 : ℝ)..1,
      |freeWaveDt 0 testBump (0 + 1 - s) s| ^ (2 : ℝ) * charKernel 1 0 (0 + 1 - s) s := by
    refine intervalIntegral.integral_pos zero_lt_one hfk_cont.continuousOn
      (fun s _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (charKernel_nonneg 1 0 _ s))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hfw_val : 0 < freeWaveDt 0 testBump (0 + 1 - (1 / 2)) (1 / 2) := by
      rw [freeWaveDt_def]
      have hd0 : ∀ z : ℝ, deriv (0 : ℝ → ℝ) z = 0 := fun _ ↦ by simp
      rw [hd0, hd0, sub_zero, zero_add]
      have hb0 : testBump ((0 + 1 - (1 / 2)) - (1 / 2)) = 1 := by
        rw [show (0 : ℝ) + 1 - (1 / 2) - (1 / 2) = 0 by norm_num]
        exact testBump_eq_one_of_abs_le_half (x := 0) (by norm_num)
      have hnn : 0 ≤ testBump ((0 + 1 - (1 / 2)) + (1 / 2)) := testBump_nonneg _
      rw [hb0]
      linarith
    exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hfw_val.ne') _) (charKernel_pos 1 0 _ _)
  have hint_m_nn : 0 ≤ ∫ s in (0 : ℝ)..1,
      |freeWaveDt 0 testBump (0 - 1 + s) s| ^ (2 : ℝ) * charKernel 1 0 (0 - 1 + s) s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (charKernel_nonneg 1 0 _ s)
  have hdu_pos : 0 <
      duhamelDtOp 1 0 (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ)) 0 1 := by
    rw [duhamelDtOp_def]
    positivity
  have habs_pos : 0 < |paperWeight 2 1 0 1 *
      duhamelDtOp 1 0 (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ)) 0 1| := by
    rw [hw1, one_mul, abs_of_pos hdu_pos]
    exact hdu_pos
  exact habs_pos.trans_le hmem

private lemma duhamelDtOp_freeWave_testBump_j1_pos :
    0 < paperNorm 2 1 1
      (duhamelDtOp 1 0 (fun y s ↦
        |freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ))) := by
  have hfw_cont := continuous_freeWaveDt_zero_testBump
  have hU_cont : Continuous (Function.uncurry fun y (_ : ℝ) ↦ testBump y) :=
    (contDiff_testBump (n := 0)).continuous.comp continuous_fst
  have hv_cont : ContinuousOn
      (Function.uncurry fun y s ↦
        |freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ))
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).continuousOn.comp
      hfw_cont.continuousOn (fun _ _ ↦ Set.mem_univ _)).mul
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).continuousOn.comp
        hU_cont.continuousOn (fun _ _ ↦ Set.mem_univ _))
  have hdu_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, t + 2 < |x| →
      duhamelDtOp 1 0
        (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ)) x t = 0 := by
    intro x t ht hx
    refine duhamelDtOp_eq_zero_of_cone_support ht.1 hx fun y s hs hy ↦ ?_
    have hnot : ¬ (max 0 (s - 2) ≤ |y| ∧ |y| ≤ s + 2) := fun h ↦ by linarith [h.2]
    rw [freeWaveDt_eq_zero_of_notMem_strip (R := 2) (by simp)
      (tsupport_testBump_subset (by norm_num)) hs.1 hnot, abs_zero, Real.zero_rpow (by norm_num),
      zero_mul]
  have hbdd := bddAbove_paperNorm_set_of_one_lt (a := 1) (R := 2) (T := 1) (by norm_num) zero_le_one
    (continuousOn_duhamelDtOp zero_le_one hv_cont) hdu_supp
  have hmem : |paperWeight 2 1 0 1 *
      duhamelDtOp 1 0
        (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ)) 0 1| ≤
      paperNorm 2 1 1
        (duhamelDtOp 1 0
          (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ))) :=
    le_csSup hbdd ⟨0, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hw1 : paperWeight 2 1 0 1 = 1 := by
    rw [paperWeight_def]
    simp
  have hfk_cont : Continuous fun s : ℝ ↦
      (|freeWaveDt 0 testBump (0 + 1 - s) s| ^ (2 : ℝ) * |testBump (0 + 1 - s)| ^ (1 : ℝ)) *
        charKernel 1 0 (0 + 1 - s) s :=
    ((((hfw_cont.comp (((continuous_const.add continuous_const).sub continuous_id).prodMk
      continuous_id)).abs.rpow_const (fun _ ↦ Or.inr (by norm_num))).mul
      ((((contDiff_testBump (n := 0)).continuous.comp
        ((continuous_const.add continuous_const).sub continuous_id)).abs.rpow_const
        (fun _ ↦ Or.inr (by norm_num))))).mul
      ((contDiff_charKernel 1 0 (n := 0)).continuous.comp
        (((continuous_const.add continuous_const).sub continuous_id).prodMk continuous_id)))
  have hint_p_pos : 0 < ∫ s in (0 : ℝ)..1,
      (|freeWaveDt 0 testBump (0 + 1 - s) s| ^ (2 : ℝ) * |testBump (0 + 1 - s)| ^ (1 : ℝ)) *
        charKernel 1 0 (0 + 1 - s) s := by
    refine intervalIntegral.integral_pos zero_lt_one hfk_cont.continuousOn
      (fun s _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)) (charKernel_nonneg 1 0 _ s))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hfw_val : 0 < freeWaveDt 0 testBump (0 + 1 - (1 / 2)) (1 / 2) := by
      rw [freeWaveDt_def]
      have hd0 : ∀ z : ℝ, deriv (0 : ℝ → ℝ) z = 0 := fun _ ↦ by simp
      rw [hd0, hd0, sub_zero, zero_add]
      have hb0 : testBump ((0 + 1 - (1 / 2)) - (1 / 2)) = 1 := by
        rw [show (0 : ℝ) + 1 - (1 / 2) - (1 / 2) = 0 by norm_num]
        exact testBump_eq_one_of_abs_le_half (x := 0) (by norm_num)
      have hnn : 0 ≤ testBump ((0 + 1 - (1 / 2)) + (1 / 2)) := testBump_nonneg _
      rw [hb0]
      linarith
    have hb_half : testBump (0 + 1 - (1 / 2)) = 1 := by
      rw [show (0 : ℝ) + 1 - (1 / 2) = 1 / 2 by norm_num]
      exact testBump_eq_one_of_abs_le_half (x := 1 / 2) (by norm_num)
    rw [hb_half, abs_one, Real.one_rpow, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hfw_val.ne') _) (charKernel_pos 1 0 _ _)
  have hint_m_nn : 0 ≤ ∫ s in (0 : ℝ)..1,
      (|freeWaveDt 0 testBump (0 - 1 + s) s| ^ (2 : ℝ) * |testBump (0 - 1 + s)| ^ (1 : ℝ)) *
        charKernel 1 0 (0 - 1 + s) s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _)) (charKernel_nonneg 1 0 _ s)
  have hdu_pos : 0 < duhamelDtOp 1 0
      (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ)) 0 1 := by
    rw [duhamelDtOp_def]
    positivity
  have habs_pos : 0 < |paperWeight 2 1 0 1 * duhamelDtOp 1 0
      (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ)) 0 1| := by
    rw [hw1, one_mul, abs_of_pos hdu_pos]
    exact hdu_pos
  exact habs_pos.trans_le hmem

/-- Counterexample 2 to the literal statement of **Lemma 3.2** (`lem:apriori2`,
`main.tex:722-743`): even when `U⁰` is specialized to `freeWaveDt f g` and `M` is the exact
`L^p(ℝ)` data norm `paperDataLpNorm p f g` (`main.tex:747`), the literal linear-in-`M` RHS
`C M (D_a(T) ‖U‖)^j` fails at `(a, b, R, T) = (1, 0, 2, 1)` for both `j = 0` (`p = 2`) and
`j = 1` (`p = 3`) under positive scaling `(0, c • testBump)` as `c → ∞`. -/
theorem lem_apriori2_freeWave_scaling_counterexample :
    (∀ C : ℝ, ∃ f g : ℝ → ℝ, ContDiff ℝ 2 f ∧ ContDiff ℝ 1 g ∧
      tsupport f ⊆ Set.Icc (-2 : ℝ) 2 ∧ tsupport g ⊆ Set.Icc (-2 : ℝ) 2 ∧
      ∃ U : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, t + 2 < |x| → U x t = 0) ∧
        C * paperDataLpNorm 2 f g * (lifespanWeightD 1 2 1 * paperNorm 2 1 1 U) ^ (0 : ℕ) <
          paperNorm 2 1 1
            (duhamelDtOp 1 0
              (fun y s ↦ |freeWaveDt f g y s| ^ ((2 : ℝ) - (0 : ℕ)) * |U y s| ^ (0 : ℝ)))) ∧
    (∀ C : ℝ, ∃ f g : ℝ → ℝ, ContDiff ℝ 2 f ∧ ContDiff ℝ 1 g ∧
      tsupport f ⊆ Set.Icc (-2 : ℝ) 2 ∧ tsupport g ⊆ Set.Icc (-2 : ℝ) 2 ∧
      ∃ U : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, t + 2 < |x| → U x t = 0) ∧
        C * paperDataLpNorm 3 f g * (lifespanWeightD 1 2 1 * paperNorm 2 1 1 U) ^ (1 : ℕ) <
          paperNorm 2 1 1
            (duhamelDtOp 1 0
              (fun y s ↦ |freeWaveDt f g y s| ^ ((3 : ℝ) - (1 : ℕ)) * |U y s| ^ (1 : ℝ)))) := by
  have tsupp_smul : ∀ {c : ℝ}, tsupport (c • testBump) ⊆ Set.Icc (-2 : ℝ) 2 := by
    intro c
    exact (tsupport_smul_subset_right (fun _ ↦ c) testBump).trans
      (tsupport_testBump_subset (by norm_num))
  have freeWave_scale : ∀ {c : ℝ} (hc : 0 < c) (y s : ℝ),
      freeWaveDt 0 (c • testBump) y s = c * freeWaveDt 0 testBump y s := by
    intro c _ y s
    have hd0 : ∀ z : ℝ, deriv (0 : ℝ → ℝ) z = 0 := fun _ ↦ by simp
    simp only [freeWaveDt_def, hd0, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro C
    let I0 : ℝ := paperNorm 2 1 1
      (duhamelDtOp 1 0 (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ)))
    have hI0 : 0 < I0 := duhamelDtOp_freeWave_testBump_j0_pos
    let M0 : ℝ := paperDataLpNorm 2 0 testBump
    have hM0 : 0 ≤ M0 := paperDataLpNorm_nonneg 2 0 testBump
    let c : ℝ := max 1 ((|C| * M0 + 1) / I0)
    have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨0, c • testBump, contDiff_const, (contDiff_testBump (n := 1)).const_smul c,
      by simp, tsupp_smul, 0, continuousOn_const, fun _ _ _ _ ↦ rfl, ?_⟩
    have heq_src : (fun y s ↦ |freeWaveDt 0 (c • testBump) y s| ^ ((2 : ℝ) - (0 : ℕ)) *
          |(0 : ℝ → ℝ → ℝ) y s| ^ (0 : ℝ)) =
        c ^ 2 • (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ)) := by
      ext y s
      change |freeWaveDt 0 (c • testBump) y s| ^ ((2 : ℝ) - (0 : ℕ)) * |(0 : ℝ)| ^ (0 : ℝ) =
        c ^ 2 * |freeWaveDt 0 testBump y s| ^ (2 : ℝ)
      rw [Nat.cast_zero, sub_zero, abs_zero, Real.rpow_zero, mul_one,
        freeWave_scale hc y s, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _),
        show c ^ (2 : ℝ) = c ^ 2 by norm_num]
    have heq_du : duhamelDtOp 1 0
        (fun y s ↦ |freeWaveDt 0 (c • testBump) y s| ^ ((2 : ℝ) - (0 : ℕ)) *
          |(0 : ℝ → ℝ → ℝ) y s| ^ (0 : ℝ)) =
        fun x t ↦ c ^ 2 *
          duhamelDtOp 1 0 (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ)) x t := by
      ext x t
      rw [heq_src, duhamelDtOp_smul]
    rw [heq_du, paperNorm_const_mul (sq_nonneg c), pow_zero, mul_one,
      paperDataLpNorm_zero_smul (by norm_num) hc]
    have hc_gt : (|C| * M0 + 1) / I0 ≤ c := le_max_right _ _
    have hcI0 : |C| * M0 + 1 ≤ c * I0 := (div_le_iff₀ hI0).mp hc_gt
    have hCM : C * (c * M0) ≤ c * (|C| * M0) := by
      have h1 : C * M0 ≤ |C| * M0 := mul_le_mul_of_nonneg_right (le_abs_self C) hM0
      nlinarith
    have hlt : c * (|C| * M0) < c * (c * I0) := mul_lt_mul_of_pos_left (by linarith) hc
    change C * (c * M0) < c ^ 2 * I0
    linarith [show c * (c * I0) = c ^ 2 * I0 by ring]
  · intro C
    let U : ℝ → ℝ → ℝ := fun y _ ↦ testBump y
    have hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((contDiff_testBump (n := 0)).continuous.comp continuous_fst).continuousOn
    have hU_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, t + 2 < |x| → U x t = 0 := by
      intro x t ht hx
      have hnot : x ∉ tsupport testBump := fun h ↦ by
        have h1 := (tsupport_testBump_subset (R := 2) (by norm_num)) h
        linarith [abs_le.mpr h1, ht.1]
      exact Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
    let J0 : ℝ := paperNorm 2 1 1 (duhamelDtOp 1 0
      (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ)))
    have hJ0 : 0 < J0 := duhamelDtOp_freeWave_testBump_j1_pos
    let M0 : ℝ := paperDataLpNorm 3 0 testBump
    let D0 : ℝ := lifespanWeightD 1 2 1 * paperNorm 2 1 1 U
    have hM0 : 0 ≤ M0 := paperDataLpNorm_nonneg 3 0 testBump
    have hD0 : 0 ≤ D0 :=
      mul_nonneg (lifespanWeightD_pos (a := 1) (by norm_num) zero_le_one).le
        (paperNorm_nonneg 2 1 1 U)
    let c : ℝ := max 1 ((|C| * M0 * D0 + 1) / J0)
    have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨0, c • testBump, contDiff_const, (contDiff_testBump (n := 1)).const_smul c,
      by simp, tsupp_smul, U, hU_cont, hU_supp, ?_⟩
    have heq_src : (fun y s ↦ |freeWaveDt 0 (c • testBump) y s| ^ ((3 : ℝ) - (1 : ℕ)) *
          |U y s| ^ (1 : ℝ)) =
        c ^ 2 • (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ)) := by
      ext y s
      change |freeWaveDt 0 (c • testBump) y s| ^ ((3 : ℝ) - (1 : ℕ)) * |testBump y| ^ (1 : ℝ) =
        c ^ 2 * (|freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ))
      rw [Nat.cast_one, show (3 : ℝ) - 1 = 2 by norm_num, freeWave_scale hc y s, abs_mul,
        abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _),
        show c ^ (2 : ℝ) = c ^ 2 by norm_num, mul_assoc]
    have heq_du : duhamelDtOp 1 0
        (fun y s ↦ |freeWaveDt 0 (c • testBump) y s| ^ ((3 : ℝ) - (1 : ℕ)) * |U y s| ^ (1 : ℝ)) =
        fun x t ↦ c ^ 2 * duhamelDtOp 1 0
          (fun y s ↦ |freeWaveDt 0 testBump y s| ^ (2 : ℝ) * |testBump y| ^ (1 : ℝ)) x t := by
      ext x t
      rw [heq_src, duhamelDtOp_smul]
    rw [heq_du, paperNorm_const_mul (sq_nonneg c), pow_one,
      paperDataLpNorm_zero_smul (by norm_num) hc]
    have hc_gt : (|C| * M0 * D0 + 1) / J0 ≤ c := le_max_right _ _
    have hcJ0 : |C| * M0 * D0 + 1 ≤ c * J0 := (div_le_iff₀ hJ0).mp hc_gt
    have hCMD : C * (c * M0) * D0 ≤ c * (|C| * M0 * D0) := by
      have h1 : C * M0 ≤ |C| * M0 := mul_le_mul_of_nonneg_right (le_abs_self C) hM0
      have h2 : C * M0 * D0 ≤ |C| * M0 * D0 := mul_le_mul_of_nonneg_right h1 hD0
      nlinarith
    have hlt : c * (|C| * M0 * D0) < c * (c * J0) := mul_lt_mul_of_pos_left (by linarith) hc
    change C * (c * M0) * D0 < c ^ 2 * J0
    linarith [show c * (c * J0) = c ^ 2 * J0 by ring]

end AprioriDiscrepancyCounterexamples

end Papers.arxiv_2211_12295

end
