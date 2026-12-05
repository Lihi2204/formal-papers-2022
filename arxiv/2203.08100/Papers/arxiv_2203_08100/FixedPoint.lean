module

public import Papers.arxiv_2203_08100.PicardLimit

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Integral Fixed Point and Linearized Spatial-Derivative System (`arXiv:2203.08100`, §3)

Passage to the limit along characteristic curves (`\eqref{nfs2}`, `\eqref{def-u-new}`,
`\eqref{int-xu}`) and Banach fixed-point existence for the linearized spatial-derivative
integral system `\eqref{V-eq}`–`\eqref{W-eq}` (`Proposition \ref{pr-non}`) in Yuusuke Sugiyama,
*Local solvability for a quasilinear wave equation with the far field degeneracy: 1D case*
(`arXiv:2203.08100`, `main.tex` lines 745–805).

## Main declarations

* `Papers.arxiv_2203_08100.picard_limit_integral_eqs`: uniform convergence of Picard
  characteristics on compact slabs and verification of the fixed-point integral equations
  `R = phiR T a F R₀ u R S`, `S = phiS T a F S₀ u R S`, `u = phiU u₀ R S`, and `\eqref{int-xu}`.
* `Papers.arxiv_2203_08100.linSource1`, `Papers.arxiv_2203_08100.linSource2`,
  `Papers.arxiv_2203_08100.psiV`, `Papers.arxiv_2203_08100.psiW`: linearized spatial-derivative
  source operators and characteristic integral operators from `\eqref{V-eq}`–`\eqref{W-eq}`.
* `Papers.arxiv_2203_08100.spaceDeriv_rhsNL_eq_linSource`: exact identity relating
  `spaceDeriv (rhsN1L ...)` and `spaceDeriv (rhsN2L ...)` to `linSource1` and `linSource2`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 745–782 (`Proposition \ref{pr-non}`, `\eqref{nfs2}`, `\eqref{def-u-new}`,
    `\eqref{int-xu}`): `picard_limit_integral_eqs`.
  * Lines 789–802 (`\eqref{V-eq}`, `\eqref{W-eq}`): `linSource1`, `linSource2`, `psiV`, `psiW`,
    `spaceDeriv_rhsNL_eq_linSource`, `exists_linear_grad_fixed_point`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### 1. Passage to the Limit Along Characteristics (`\eqref{nfs2}`–`\eqref{int-xu}`) -/

section CharacteristicLimit

/-- **Fixed-point integral equations along characteristics (`\eqref{nfs2}`–`\eqref{int-xu}`)**
(`main.tex` lines 771–782): for `T ∈ (0, T_f]`, the Picard characteristics `x_{±, n}` converge
uniformly on `[0, T] × [0, T] × [-K, K]` to `x_±(s; t, x)`, and the Picard limits `(u, R, S)`
satisfy `R = phiR T a F R₀ u R S`, `S = phiS T a F S₀ u R S`, `u = phiU u₀ R S`, and
`\eqref{int-xu}`. -/
theorem picard_limit_integral_eqs {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β) (haαβ : a * α ≤ β)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄) (hB₁ : 0 ≤ B₁) (hCF : 0 < CF)
    (hu₀_cd : ContDiff ℝ 1 u₀) (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hu₀_bnd : ∀ x : ℝ, 2 * A₀ * japaneseBracket x ^ (-α) ≤ u₀ x ∧ u₀ x ≤ A₁ / 2)
    (hRS₀_bnd : ∀ x : ℝ, japaneseBracket x ^ β * |R₀ x| + japaneseBracket x ^ β * |S₀ x| ≤ A₃ / 4)
    (hRS₀_deriv : ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |deriv R₀ x| +
        japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ A₄ / 8)
    (hu₀_grad : ∀ x : ℝ, japaneseBracket x ^ β * (u₀ x ^ a * |deriv u₀ x|) ≤ B₁)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1)) :
    let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
    ∃ T_f > 0, ∀ T ∈ Set.Ioc 0 T_f,
      let u := picardLimitU T a F u₀ R₀ S₀
      let R := picardLimitR T a F u₀ R₀ S₀
      let S := picardLimitS T a F u₀ R₀ S₀
      (∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        charPlus T a u s t x = x + ∫ τ in t..s, u (τ, charPlus T a u τ t x) ^ a ∧
        charMinus T a u s t x = x - ∫ τ in t..s, u (τ, charMinus T a u τ t x) ^ a) ∧
      (∀ K ≥ 0,
        TendstoUniformlyOn
          (fun n : ℕ ↦ fun p : ℝ × ℝ × ℝ ↦
            charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 p.1 p.2.1 p.2.2)
          (fun p : ℝ × ℝ × ℝ ↦ charPlus T a u p.1 p.2.1 p.2.2)
          atTop (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-K) K)) ∧
        TendstoUniformlyOn
          (fun n : ℕ ↦ fun p : ℝ × ℝ × ℝ ↦
            charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 p.1 p.2.1 p.2.2)
          (fun p : ℝ × ℝ × ℝ ↦ charMinus T a u p.1 p.2.1 p.2.2)
          atTop (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-K) K))) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        R (t, x) = phiR T a F R₀ u R S (t, x) ∧
        S (t, x) = phiS T a F S₀ u R S (t, x) ∧
        u (t, x) = phiU u₀ R S (t, x)) ∧
      InSetX T a α β A₀ A₁ A₂ A₃ u₀ u := by
  intro A₂
  let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  have hA₅_pos : 0 < A₅ := chosenA5_pos ha hA₀ hA₁ hA₃ hA₄ hCF
  obtain ⟨T₀, hT₀, h_inv⟩ := picardIter_in_set ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_f, hTf, h_lim⟩ := picardIter_cauchy_and_limit ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at h_inv h_lim
  refine ⟨min T₀ T_f, lt_min hT₀ hTf, fun T hT ↦ ?_⟩
  intro u R S
  have hT_pos : 0 < T := hT.1
  have hT_T₀ : T ∈ Set.Ioc 0 T₀ := ⟨hT_pos, hT.2.trans (min_le_left _ _)⟩
  have hT_Tf : T ∈ Set.Ioc 0 T_f := ⟨hT_pos, hT.2.trans (min_le_right _ _)⟩
  obtain ⟨hrate, hR_cont, hS_cont, _, hbnd_lim, hRS_lip, hu_phiU, hu_inX⟩ := h_lim T hT_Tf
  have hu_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u).mp hu_inX
  have hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hu_inX.grad_alpha hA₂_pos.le hαβ ht x
  let M₀ : ℝ := 2 * A₁ + 4 * A₃
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hA1a_nn : 0 ≤ A₁ ^ a := Real.rpow_nonneg hA₁.le a
  -- Step 1: `\eqref{int-xu}` for `u`
  have hint_xu : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      charPlus T a u s t x = x + ∫ τ in t..s, u (τ, charPlus T a u τ t x) ^ a ∧
      charMinus T a u s t x = x - ∫ τ in t..s, u (τ, charMinus T a u τ t x) ^ a := by
    intro s hs t ht x
    refine ⟨?_, ?_⟩
    · rw [charPlus_def, charCurve_eq_integral ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad
        hs ht x]
      simp only [charPlus_def, one_mul]
    · rw [charMinus_def, charCurve_eq_integral ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad
        hs ht x]
      simp only [charMinus_def, neg_one_mul, sub_eq_add_neg]
  -- Step 2: uniform convergence of `charCurve` on `[0, T] × [0, T] × [-K, K]`
  have hchar_pert : ∀ (sign : ℝ), |sign| ≤ 1 → ∀ K ≥ 0,
      ∃ C_c ≥ 0, ∀ (n : ℕ) {s t x : ℝ},
        s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → x ∈ Set.Icc (-K) K →
        |charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x -
            charCurve T a sign u s t x| ≤ C_c * (2 * (1 / 2 : ℝ) ^ n * M₀) := by
    intro sign hsign K hK
    let R_box : ℝ := K + A₁ ^ a * T
    let m_box : ℝ := A₀ * japaneseBracket R_box ^ (-α)
    let M_box : ℝ := max (m_box ^ (a - 1)) (A₁ ^ (a - 1))
    let C_c : ℝ := |sign| * a * M_box * T * Real.exp (|sign| * a * A₂ / A₀ * T)
    have hCc_nn : 0 ≤ C_c := by
      have hm_pos : 0 < m_box := mul_pos hA₀ (japaneseBracket_rpow_pos R_box (-α))
      have hM_nn : 0 ≤ M_box := le_trans (Real.rpow_nonneg hm_pos.le (a - 1)) (le_max_left _ _)
      positivity
    refine ⟨C_c, hCc_nn, fun n {s t x} hs ht hx ↦ ?_⟩
    have hn_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ n).1
    have hn_grad : ∀ τ ∈ Set.Icc 0 T, ∀ y : ℝ,
        (picardIter T a F u₀ R₀ S₀ n).1 (τ, y) ^ a *
          |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (τ, y)| ≤
        A₂ * japaneseBracket y ^ (-α) :=
      fun τ hτ y ↦ (h_inv T hT_T₀ n).1.grad_alpha hA₂_pos.le hαβ hτ y
    have hR_le : |x| + |sign| * A₁ ^ a * T ≤ R_box := by
      have hx_le : |x| ≤ K := abs_le.mpr hx
      have hs_le : |sign| * A₁ ^ a * T ≤ 1 * A₁ ^ a * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsign hA1a_nn) hT_pos.le
      dsimp only [R_box]; linarith
    have hpert := dist_charCurve_le_of_pert ha hα hA₀ hA₂_pos.le
      hn_prop.1 hn_prop.2.2.1 hn_grad hu_prop.1 hu_prop.2.2.1 hu_grad hs ht hR_le
      (fun τ hτ y _ ↦ by rw [abs_sub_comm]; exact (hrate n τ hτ y).1)
    have hst_le : |s - t| ≤ T :=
      abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    have hexp_le : Real.exp (|sign| * a * A₂ / A₀ * |s - t|) ≤
        Real.exp (|sign| * a * A₂ / A₀ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst_le (by positivity))
    have hm_pos : 0 < m_box := mul_pos hA₀ (japaneseBracket_rpow_pos R_box (-α))
    have hM_nn : 0 ≤ M_box := le_trans (Real.rpow_nonneg hm_pos.le (a - 1)) (le_max_left _ _)
    have hpre_nn : 0 ≤ |sign| * a * M_box * (2 * (1 / 2 : ℝ) ^ n * M₀) := by positivity
    refine hpert.trans ?_
    calc |sign| * a * M_box * (2 * (1 / 2 : ℝ) ^ n * M₀) * |s - t| *
            Real.exp (|sign| * a * A₂ / A₀ * |s - t|)
        ≤ |sign| * a * M_box * (2 * (1 / 2 : ℝ) ^ n * M₀) * T *
            Real.exp (|sign| * a * A₂ / A₀ * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hst_le hpre_nn) hexp_le
            (Real.exp_pos _).le (mul_nonneg hpre_nn hT_pos.le)
      _ = C_c * (2 * (1 / 2 : ℝ) ^ n * M₀) := by dsimp only [C_c]; ring
  have hchar_unif : ∀ K ≥ 0,
      TendstoUniformlyOn
        (fun n : ℕ ↦ fun p : ℝ × ℝ × ℝ ↦
          charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 p.1 p.2.1 p.2.2)
        (fun p : ℝ × ℝ × ℝ ↦ charPlus T a u p.1 p.2.1 p.2.2)
        atTop (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-K) K)) ∧
      TendstoUniformlyOn
        (fun n : ℕ ↦ fun p : ℝ × ℝ × ℝ ↦
          charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 p.1 p.2.1 p.2.2)
        (fun p : ℝ × ℝ × ℝ ↦ charMinus T a u p.1 p.2.1 p.2.2)
        atTop (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-K) K)) := by
    intro K hK
    obtain ⟨Cp, hCp_nn, hCp⟩ := hchar_pert 1 (by norm_num) K hK
    obtain ⟨Cm, hCm_nn, hCm⟩ := hchar_pert (-1) (by norm_num) K hK
    have mk_unif : ∀ (sign : ℝ) (C : ℝ), 0 ≤ C →
        (∀ (n : ℕ) {s t x : ℝ}, s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → x ∈ Set.Icc (-K) K →
          |charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x -
              charCurve T a sign u s t x| ≤ C * (2 * (1 / 2 : ℝ) ^ n * M₀)) →
        TendstoUniformlyOn
          (fun n : ℕ ↦ fun p : ℝ × ℝ × ℝ ↦
            charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 p.1 p.2.1 p.2.2)
          (fun p : ℝ × ℝ × ℝ ↦ charCurve T a sign u p.1 p.2.1 p.2.2)
          atTop (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-K) K)) := by
      intro sign C hC_nn hC_bd
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have ht0 : Tendsto (fun n : ℕ ↦ C * (2 * (1 / 2 : ℝ) ^ n * M₀)) atTop (𝓝 0) := by
        simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2).mul_const M₀).const_mul C
      obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ⟨s, t, x⟩ ⟨hs, ht, hx⟩ ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hmono : C * (2 * (1 / 2 : ℝ) ^ n * M₀) ≤ C * (2 * (1 / 2 : ℝ) ^ N * M₀) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) hM₀_nn) hC_nn
      exact (hC_bd n hs ht hx).trans_lt (hmono.trans_lt hN)
    refine ⟨?_, ?_⟩
    · simpa only [charPlus_def] using mk_unif 1 Cp hCp_nn hCp
    · simpa only [charMinus_def] using mk_unif (-1) Cm hCm_nn hCm
  -- Step 3: passage to the limit in `phiR` and `phiS`
  have hu_lip : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ∀ x₁ x₂ : ℝ,
      |u (t₁, x₁) - u (t₂, x₂)| ≤ (A₃ + A₂ / A₀ ^ a) * (|t₁ - t₂| + |x₁ - x₂|) := by
    intro t₁ t₂ ht₁ ht₂ x₁ x₂
    have ht1 : Tendsto (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).1 (t₁, x₁))
        atTop (𝓝 (u (t₁, x₁))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n * M₀) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2).mul_const M₀
      obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hmono : 2 * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) hM₀_nn
      exact (hrate n t₁ ht₁ x₁).1.trans_lt (hmono.trans_lt hN)
    have ht2 : Tendsto (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).1 (t₂, x₂))
        atTop (𝓝 (u (t₂, x₂))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n * M₀) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2).mul_const M₀
      obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hmono : 2 * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) hM₀_nn
      exact (hrate n t₂ ht₂ x₂).1.trans_lt (hmono.trans_lt hN)
    exact le_of_tendsto_of_tendsto' ((continuous_abs.tendsto _).comp (ht1.sub ht2))
      tendsto_const_nhds fun n ↦ (h_inv T hT_T₀ n).2.2.2.2 ht₁ ht₂ x₁ x₂
  have hphi_lim : ∀ (sign : ℝ) (g₀ : ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℝ),
      |sign| ≤ 1 → Continuous g₀ →
      ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2)
        (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) →
      ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        Tendsto (fun n : ℕ ↦
          g₀ (charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 0 t x) +
            ∫ s in (0 : ℝ)..t,
              H ((picardIter T a F u₀ R₀ S₀ n).1
                  (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                ((picardIter T a F u₀ R₀ S₀ n).2.1
                  (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                ((picardIter T a F u₀ R₀ S₀ n).2.2
                  (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)))
          atTop
          (𝓝 (g₀ (charCurve T a sign u 0 t x) +
            ∫ s in (0 : ℝ)..t,
              H (u (s, charCurve T a sign u s t x))
                (R (s, charCurve T a sign u s t x))
                (S (s, charCurve T a sign u s t x)))) := by
    intro sign g₀ H hsign hg₀_c hH_c t ht x
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
    have hx_mem : x ∈ Set.Icc (-|x|) |x| := ⟨neg_abs_le x, le_abs_self x⟩
    obtain ⟨Cc, hCc_nn, hCc⟩ := hchar_pert sign hsign |x| (abs_nonneg x)
    have ht0_char : Tendsto (fun n : ℕ ↦
        charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 0 t x)
        atTop (𝓝 (charCurve T a sign u 0 t x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht0 : Tendsto (fun n : ℕ ↦ Cc * (2 * (1 / 2 : ℝ) ^ n * M₀)) atTop (𝓝 0) := by
        simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2).mul_const M₀).const_mul Cc
      obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hmono : Cc * (2 * (1 / 2 : ℝ) ^ n * M₀) ≤ Cc * (2 * (1 / 2 : ℝ) ^ N * M₀) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) hM₀_nn) hCc_nn
      exact (hCc n h0_mem ht hx_mem).trans_lt (hmono.trans_lt hN)
    refine (hg₀_c.continuousAt.tendsto.comp ht0_char).add ?_
    let K_ex : ℝ := |x| + A₁ ^ a * T
    let m_ex : ℝ := A₀ * japaneseBracket K_ex ^ (-α)
    have hm_ex_pos : 0 < m_ex := mul_pos hA₀ (japaneseBracket_rpow_pos K_ex (-α))
    have hsub := Set.uIcc_subset_Icc h0_mem ht
    have hgamma_box : ∀ s ∈ Set.Icc 0 T, charCurve T a sign u s t x ∈ Set.Icc (-K_ex) K_ex := by
      intro s hs
      have hex := abs_charCurve_sub_le ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad
        hs ht x (sign := sign)
      have hst : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
      have h1 : |sign| * A₁ ^ a * |t - s| ≤ A₁ ^ a * T := by
        calc |sign| * A₁ ^ a * |t - s| ≤ 1 * A₁ ^ a * T :=
              mul_le_mul (mul_le_mul_of_nonneg_right hsign hA1a_nn) hst
                (abs_nonneg _) (mul_nonneg zero_le_one hA1a_nn)
          _ = A₁ ^ a * T := by rw [one_mul]
      have htri : |charCurve T a sign u s t x| ≤ |charCurve T a sign u s t x - x| + |x| := by
        simpa only [sub_add_cancel] using abs_add_le (charCurve T a sign u s t x - x) x
      exact abs_le.mp (by dsimp only [K_ex]; linarith)
    have hm_le_jb : ∀ y ∈ Set.Icc (-K_ex) K_ex, m_ex ≤ A₀ * japaneseBracket y ^ (-α) := by
      intro y hy
      have hy_abs : |y| ≤ K_ex := abs_le.mpr hy
      have hjb_le : japaneseBracket y ≤ japaneseBracket K_ex := by
        rw [japaneseBracket_eq_sqrt, japaneseBracket_eq_sqrt]
        exact Real.sqrt_le_sqrt (by
          have hsq : y ^ 2 ≤ K_ex ^ 2 := by
            rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
          linarith)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos y) hjb_le (neg_nonpos.mpr hα)) hA₀.le
    let Box : Set (ℝ × ℝ × ℝ) :=
      Set.Icc (m_ex / 2) (A₁ + 2) ×ˢ (Set.Icc (-A₃ - 2) (A₃ + 2) ×ˢ Set.Icc (-A₃ - 2) (A₃ + 2))
    have hBox_comp : IsCompact Box :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hBox_sub : Box ⊆ Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ) := by
      rintro ⟨θu, θR, θS⟩ ⟨hu_b, _⟩
      exact ⟨lt_of_lt_of_le (half_pos hm_ex_pos) hu_b.1, mem_univ _, mem_univ _⟩
    have hunif_H := hBox_comp.uniformContinuousOn_of_continuous (hH_c.mono hBox_sub)
    let L_u : ℝ := A₃ + A₂ / A₀ ^ a
    let L_RS : ℝ := 2 * (A₄ + A₅)
    have hLu_nn : 0 ≤ L_u := by positivity
    have hLRS_nn : 0 ≤ L_RS := by positivity
    have hunif_int : TendstoUniformlyOn
        (fun n : ℕ ↦ fun s : ℝ ↦
          H ((picardIter T a F u₀ R₀ S₀ n).1
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x))
            ((picardIter T a F u₀ R₀ S₀ n).2.1
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x))
            ((picardIter T a F u₀ R₀ S₀ n).2.2
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)))
        (fun s : ℝ ↦
          H (u (s, charCurve T a sign u s t x))
            (R (s, charCurve T a sign u s t x))
            (S (s, charCurve T a sign u s t x)))
        atTop (Set.uIcc 0 t) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif_H ε hε
      let C_tot : ℝ := max (1 + L_u * Cc) (1 + L_RS * Cc)
      have hCtot_pos : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      let η : ℝ := min (min (m_ex / 2) 1) (δ / 2)
      have hη_pos : 0 < η := lt_min (lt_min (half_pos hm_ex_pos) one_pos) (half_pos hδ_pos)
      have ht0 : Tendsto (fun n : ℕ ↦ C_tot * (2 * (1 / 2 : ℝ) ^ n * M₀)) atTop (𝓝 0) := by
        simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2).mul_const M₀).const_mul C_tot
      obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 η hη_pos).exists
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn s hs ↦ ?_⟩
      have hs_icc : s ∈ Set.Icc 0 T := hsub hs
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hmono : C_tot * (2 * (1 / 2 : ℝ) ^ n * M₀) ≤ C_tot * (2 * (1 / 2 : ℝ) ^ N * M₀) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) hM₀_nn)
          hCtot_pos.le
      have hsmall : C_tot * (2 * (1 / 2 : ℝ) ^ n * M₀) < η := hmono.trans_lt hN
      have hdc : |charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x -
          charCurve T a sign u s t x| ≤ Cc * (2 * (1 / 2 : ℝ) ^ n * M₀) :=
        hCc n hs_icc ht hx_mem
      have hdu : |(picardIter T a F u₀ R₀ S₀ n).1
            (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
          u (s, charCurve T a sign u s t x)| < η := by
        have h1 := (hrate n s hs_icc (charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)).1
        have h2 := hu_lip hs_icc hs_icc
          (charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)
          (charCurve T a sign u s t x)
        simp only [sub_self, abs_zero, zero_add] at h2
        have h3 : |(picardIter T a F u₀ R₀ S₀ n).1
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
            u (s, charCurve T a sign u s t x)| ≤ C_tot * (2 * (1 / 2 : ℝ) ^ n * M₀) := by
          calc _ ≤ (2 * (1 / 2 : ℝ) ^ n * M₀) + L_u * (Cc * (2 * (1 / 2 : ℝ) ^ n * M₀)) := by
                have h2' := h2.trans (mul_le_mul_of_nonneg_left hdc hLu_nn)
                have hrew : (picardIter T a F u₀ R₀ S₀ n).1
                    (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
                    u (s, charCurve T a sign u s t x) =
                    ((picardIter T a F u₀ R₀ S₀ n).1
                      (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
                      u (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)) +
                    (u (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
                      u (s, charCurve T a sign u s t x)) := by ring
                rw [hrew]
                refine (abs_add_le _ _).trans (add_le_add ?_ h2')
                rw [abs_sub_comm]
                exact h1
            _ = (1 + L_u * Cc) * (2 * (1 / 2 : ℝ) ^ n * M₀) := by ring
            _ ≤ C_tot * (2 * (1 / 2 : ℝ) ^ n * M₀) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        exact h3.trans_lt hsmall
      have hdR : |(picardIter T a F u₀ R₀ S₀ n).2.1
            (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
          R (s, charCurve T a sign u s t x)| < η := by
        have h1 := (hrate n s hs_icc
          (charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)).2.1
        have h2 := hRS_lip hs_icc hs_icc
          (charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)
          (charCurve T a sign u s t x)
        simp only [sub_self, abs_zero, zero_add] at h2
        have h2' : |R (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
            R (s, charCurve T a sign u s t x)| ≤ L_RS * (Cc * (2 * (1 / 2 : ℝ) ^ n * M₀)) := by
          have hnn := abs_nonneg (S (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
            S (s, charCurve T a sign u s t x))
          exact (by linarith :
            _ ≤ L_RS * |charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x -
              charCurve T a sign u s t x|).trans (mul_le_mul_of_nonneg_left hdc hLRS_nn)
        have hrew : (picardIter T a F u₀ R₀ S₀ n).2.1
            (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
            R (s, charCurve T a sign u s t x) =
            ((picardIter T a F u₀ R₀ S₀ n).2.1
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
              R (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)) +
            (R (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
              R (s, charCurve T a sign u s t x)) := by ring
        have h3 : |(picardIter T a F u₀ R₀ S₀ n).2.1
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
            R (s, charCurve T a sign u s t x)| ≤ C_tot * (2 * (1 / 2 : ℝ) ^ n * M₀) := by
          rw [hrew]
          calc _ ≤ (2 * (1 / 2 : ℝ) ^ n * M₀) + L_RS * (Cc * (2 * (1 / 2 : ℝ) ^ n * M₀)) := by
                have := abs_add_le
                  ((picardIter T a F u₀ R₀ S₀ n).2.1
                    (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
                    R (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                  (R (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
                    R (s, charCurve T a sign u s t x))
                rw [abs_sub_comm] at h1
                linarith
            _ = (1 + L_RS * Cc) * (2 * (1 / 2 : ℝ) ^ n * M₀) := by ring
            _ ≤ C_tot * (2 * (1 / 2 : ℝ) ^ n * M₀) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        exact h3.trans_lt hsmall
      have hdS : |(picardIter T a F u₀ R₀ S₀ n).2.2
            (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
          S (s, charCurve T a sign u s t x)| < η := by
        have h1 := (hrate n s hs_icc
          (charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)).2.2
        have h2 := hRS_lip hs_icc hs_icc
          (charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)
          (charCurve T a sign u s t x)
        simp only [sub_self, abs_zero, zero_add] at h2
        have h2' : |S (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
            S (s, charCurve T a sign u s t x)| ≤ L_RS * (Cc * (2 * (1 / 2 : ℝ) ^ n * M₀)) := by
          have hnn := abs_nonneg (R (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
            R (s, charCurve T a sign u s t x))
          exact (by linarith :
            _ ≤ L_RS * |charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x -
              charCurve T a sign u s t x|).trans (mul_le_mul_of_nonneg_left hdc hLRS_nn)
        have hrew : (picardIter T a F u₀ R₀ S₀ n).2.2
            (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
            S (s, charCurve T a sign u s t x) =
            ((picardIter T a F u₀ R₀ S₀ n).2.2
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
              S (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)) +
            (S (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
              S (s, charCurve T a sign u s t x)) := by ring
        have h3 : |(picardIter T a F u₀ R₀ S₀ n).2.2
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
            S (s, charCurve T a sign u s t x)| ≤ C_tot * (2 * (1 / 2 : ℝ) ^ n * M₀) := by
          rw [hrew]
          calc _ ≤ (2 * (1 / 2 : ℝ) ^ n * M₀) + L_RS * (Cc * (2 * (1 / 2 : ℝ) ^ n * M₀)) := by
                have := abs_add_le
                  ((picardIter T a F u₀ R₀ S₀ n).2.2
                    (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
                    S (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                  (S (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) -
                    S (s, charCurve T a sign u s t x))
                rw [abs_sub_comm] at h1
                linarith
            _ = (1 + L_RS * Cc) * (2 * (1 / 2 : ℝ) ^ n * M₀) := by ring
            _ ≤ C_tot * (2 * (1 / 2 : ℝ) ^ n * M₀) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        exact h3.trans_lt hsmall
      have hβ_nn : 0 ≤ β := hα.trans hαβ
      have hpt_lim_mem : (u (s, charCurve T a sign u s t x),
          (R (s, charCurve T a sign u s t x), S (s, charCurve T a sign u s t x))) ∈ Box := by
        have hgb := hgamma_box s hs_icc
        have hub := hu_prop.2.2.1 s hs_icc (charCurve T a sign u s t x)
        have hRb := ((hbnd_lim s hs_icc (charCurve T a sign u s t x)).1).trans
          (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one _ hβ_nn))
        have hSb := ((hbnd_lim s hs_icc (charCurve T a sign u s t x)).2).trans
          (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one _ hβ_nn))
        refine ⟨⟨?_, by linarith [hub.2]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · have hm1 := (hm_le_jb _ hgb).trans hub.1
          linarith [hm_ex_pos]
        · linarith [abs_le.mp hRb]
        · linarith [abs_le.mp hRb]
        · linarith [abs_le.mp hSb]
        · linarith [abs_le.mp hSb]
      have hpt_n_mem : ((picardIter T a F u₀ R₀ S₀ n).1
            (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x),
          ((picardIter T a F u₀ R₀ S₀ n).2.1
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x),
            (picardIter T a F u₀ R₀ S₀ n).2.2
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x))) ∈ Box := by
        have hη1 : η ≤ m_ex / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hη2 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
        have hdu_b := abs_le.mp hdu.le
        have hdR_b := abs_le.mp hdR.le
        have hdS_b := abs_le.mp hdS.le
        have hm_u : m_ex ≤ u (s, charCurve T a sign u s t x) :=
          (hm_le_jb _ (hgamma_box s hs_icc)).trans
            (hu_prop.2.2.1 s hs_icc (charCurve T a sign u s t x)).1
        have hu_hi : u (s, charCurve T a sign u s t x) ≤ A₁ :=
          (hu_prop.2.2.1 s hs_icc (charCurve T a sign u s t x)).2
        have hRb_n := abs_le.mp (((hbnd_lim s hs_icc (charCurve T a sign u s t x)).1).trans
          (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one _ hβ_nn)))
        have hSb_n := abs_le.mp (((hbnd_lim s hs_icc (charCurve T a sign u s t x)).2).trans
          (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one _ hβ_nn)))
        exact ⟨⟨by dsimp only; linarith [hm_u], by dsimp only; linarith [hu_hi]⟩,
          ⟨by dsimp only; linarith [hRb_n.1], by dsimp only; linarith [hRb_n.2]⟩,
          ⟨by dsimp only; linarith [hSb_n.1], by dsimp only; linarith [hSb_n.2]⟩⟩
      have hdist_box : dist
          ((picardIter T a F u₀ R₀ S₀ n).1
              (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x),
            ((picardIter T a F u₀ R₀ S₀ n).2.1
                (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x),
              (picardIter T a F u₀ R₀ S₀ n).2.2
                (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)))
          (u (s, charCurve T a sign u s t x),
            (R (s, charCurve T a sign u s t x), S (s, charCurve T a sign u s t x))) < δ := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        have hηδ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
        exact max_lt (hdu.trans hηδ) (max_lt (hdR.trans hηδ) (hdS.trans hηδ))
      rw [Real.dist_eq, abs_sub_comm]
      exact hδ _ hpt_n_mem _ hpt_lim_mem hdist_box
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif_int (ε / (T + 1)) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hi_n : IntervalIntegrable (fun s : ℝ ↦
        H ((picardIter T a F u₀ R₀ S₀ n).1
            (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x))
          ((picardIter T a F u₀ R₀ S₀ n).2.1
            (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x))
          ((picardIter T a F u₀ R₀ S₀ n).2.2
            (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x))) volume 0 t := by
      have hn_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ n).1
      have hn_grad : ∀ τ ∈ Set.Icc 0 T, ∀ y : ℝ,
          (picardIter T a F u₀ R₀ S₀ n).1 (τ, y) ^ a *
            |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (τ, y)| ≤
          A₂ * japaneseBracket y ^ (-α) :=
        fun τ hτ y ↦ (h_inv T hT_T₀ n).1.grad_alpha hA₂_pos.le hαβ hτ y
      have hch_c : ContinuousOn (fun s ↦
          charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x) (Set.Icc 0 T) :=
        (continuousOn_charCurve ha hA₀ hA₂_pos.le hn_prop.1 hn_prop.2.2.1 hn_grad
          (sign := sign)).comp
          (continuousOn_id.prodMk (continuousOn_const (c := (t, x))))
          fun s hs ↦ ⟨hs, ht, mem_univ _⟩
      have hpath_c : ContinuousOn (fun s ↦
          (s, charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s t x)) (Set.Icc 0 T) :=
        continuousOn_id.prodMk hch_c
      have hu_c := hn_prop.1.continuousOn.comp hpath_c fun s hs ↦ ⟨hs, mem_univ _⟩
      have hR_c := (((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp
          (h_inv T hT_T₀ n).2.1).1.continuousOn).comp hpath_c fun s hs ↦ ⟨hs, mem_univ _⟩
      have hS_c := (((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp
          (h_inv T hT_T₀ n).2.2.1).1.continuousOn).comp hpath_c fun s hs ↦ ⟨hs, mem_univ _⟩
      have hcomp := hH_c.comp (hu_c.prodMk (hR_c.prodMk hS_c)) fun s hs ↦
        ⟨lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos _ (-α)))
          (hn_prop.2.2.1 s hs _).1, mem_univ _, mem_univ _⟩
      exact (hcomp.mono hsub).intervalIntegrable
    have hi_lim : IntervalIntegrable (fun s : ℝ ↦
        H (u (s, charCurve T a sign u s t x))
          (R (s, charCurve T a sign u s t x))
          (S (s, charCurve T a sign u s t x))) volume 0 t := by
      have hch_c : ContinuousOn (fun s ↦ charCurve T a sign u s t x) (Set.Icc 0 T) :=
        (continuousOn_charCurve ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad
          (sign := sign)).comp
          (continuousOn_id.prodMk (continuousOn_const (c := (t, x))))
          fun s hs ↦ ⟨hs, ht, mem_univ _⟩
      have hpath_c : ContinuousOn (fun s ↦ (s, charCurve T a sign u s t x)) (Set.Icc 0 T) :=
        continuousOn_id.prodMk hch_c
      have hu_c := hu_prop.1.continuousOn.comp hpath_c fun s hs ↦ ⟨hs, mem_univ _⟩
      have hR_c := hR_cont.comp hpath_c fun s hs ↦ ⟨hs, mem_univ _⟩
      have hS_c := hS_cont.comp hpath_c fun s hs ↦ ⟨hs, mem_univ _⟩
      have hcomp := hH_c.comp (hu_c.prodMk (hR_c.prodMk hS_c)) fun s hs ↦
        ⟨lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos _ (-α)))
          (hu_prop.2.2.1 s hs _).1, mem_univ _, mem_univ _⟩
      exact (hcomp.mono hsub).intervalIntegrable
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_n hi_lim]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (T + 1))
      fun s hs ↦ by
        rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        exact (hN n hn s (Set.uIoc_subset_uIcc hs)).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
    have hT1 : 0 < T + 1 := by positivity
    calc |∫ s in (0 : ℝ)..t, _| ≤ (ε / (T + 1)) * t := hnorm
      _ < (ε / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_left (by linarith [ht.2]) (by positivity)
      _ = ε := div_mul_cancel₀ _ hT1.ne'
  have hH1_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
      nonlinN1 a q.1 q.2.1 q.2.2 + linTermL F a q.1 q.2.1 q.2.2)
      (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) := by
    have hu_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.1) (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
      continuousOn_fst
    have hR_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
      continuousOn_fst.comp continuousOn_snd fun _ _ ↦ mem_univ _
    have hS_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
      continuousOn_snd.comp continuousOn_snd fun _ _ ↦ mem_univ _
    have hN1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ nonlinN1 a q.1 q.2.1 q.2.2)
        (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
      ((((continuousOn_const (c := a)).div (continuousOn_const.mul hu_c)
        fun q hq ↦ mul_ne_zero two_ne_zero hq.1.ne').mul
        ((hR_c.pow 2).sub (hR_c.mul hS_c))).congr fun q _ ↦ nonlinN1_def _ _ _ _)
    have hL : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ linTermL F a q.1 q.2.1 q.2.2)
        (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
      ((((hF_cd.continuousOn.comp hu_c fun q hq ↦ hq.1).mul (hR_c.sub hS_c)).div
        (continuousOn_const.mul (hu_c.rpow_const fun q hq ↦ Or.inl hq.1.ne'))
        fun q hq ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hq.1 a).ne').congr
        fun q _ ↦ linTermL_def _ _ _ _ _)
    exact hN1.add hL
  have hH2_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
      nonlinN2 a q.1 q.2.1 q.2.2 + linTermL F a q.1 q.2.1 q.2.2)
      (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) := by
    have hu_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.1) (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
      continuousOn_fst
    have hR_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
      continuousOn_fst.comp continuousOn_snd fun _ _ ↦ mem_univ _
    have hS_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
      continuousOn_snd.comp continuousOn_snd fun _ _ ↦ mem_univ _
    have hN2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ nonlinN2 a q.1 q.2.1 q.2.2)
        (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
      ((((continuousOn_const (c := a)).div (continuousOn_const.mul hu_c)
        fun q hq ↦ mul_ne_zero two_ne_zero hq.1.ne').mul
        ((hS_c.pow 2).sub (hR_c.mul hS_c))).congr fun q _ ↦ nonlinN2_def _ _ _ _)
    have hL : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ linTermL F a q.1 q.2.1 q.2.2)
        (Set.Ioi 0 ×ˢ (Set.univ ×ˢ Set.univ)) :=
      ((((hF_cd.continuousOn.comp hu_c fun q hq ↦ hq.1).mul (hR_c.sub hS_c)).div
        (continuousOn_const.mul (hu_c.rpow_const fun q hq ↦ Or.inl hq.1.ne'))
        fun q hq ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hq.1 a).ne').congr
        fun q _ ↦ linTermL_def _ _ _ _ _)
    exact hN2.add hL
  refine ⟨hint_xu, hchar_unif, fun t ht x ↦ ⟨?_, ?_, hu_phiU t ht x⟩, hu_inX⟩
  · have htR_shift : Tendsto (fun n : ℕ ↦ (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (t, x))
        atTop (𝓝 (R (t, x))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (n + 1) * M₀) atTop (𝓝 0) := by
        simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)).const_mul 2).mul_const M₀
      obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hmono : 2 * (1 / 2 : ℝ) ^ (n + 1) * M₀ ≤ 2 * (1 / 2 : ℝ) ^ (N + 1) * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) hM₀_nn
      exact (hrate (n + 1) t ht x).2.1.trans_lt (hmono.trans_lt hN)
    have hlimR := hphi_lim (-1) R₀ (fun θu θR θS ↦ nonlinN1 a θu θR θS + linTermL F a θu θR θS)
      (by norm_num) (hR₀_cd.continuous) hH1_c t ht x
    have heqR : ∀ n : ℕ, (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (t, x) =
        R₀ (charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 0 t x) +
          ∫ s in (0 : ℝ)..t,
            (nonlinN1 a
                ((picardIter T a F u₀ R₀ S₀ n).1
                  (s, charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                ((picardIter T a F u₀ R₀ S₀ n).2.1
                  (s, charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                ((picardIter T a F u₀ R₀ S₀ n).2.2
                  (s, charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s t x)) +
              linTermL F a
                ((picardIter T a F u₀ R₀ S₀ n).1
                  (s, charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                ((picardIter T a F u₀ R₀ S₀ n).2.1
                  (s, charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                ((picardIter T a F u₀ R₀ S₀ n).2.2
                  (s, charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s t x))) := by
      intro n
      rw [picardIter_succ]; dsimp only
      rw [phiR_def, charMinus_def]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [charMinus_def, rhsN1L_def]
    rw [phiR_def, charMinus_def]
    have hres := tendsto_nhds_unique htR_shift (hlimR.congr fun n ↦ (heqR n).symm)
    refine hres.trans ?_
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [charMinus_def, rhsN1L_def]
  · have htS_shift : Tendsto (fun n : ℕ ↦ (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (t, x))
        atTop (𝓝 (S (t, x))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (n + 1) * M₀) atTop (𝓝 0) := by
        simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)).const_mul 2).mul_const M₀
      obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hmono : 2 * (1 / 2 : ℝ) ^ (n + 1) * M₀ ≤ 2 * (1 / 2 : ℝ) ^ (N + 1) * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) hM₀_nn
      exact (hrate (n + 1) t ht x).2.2.trans_lt (hmono.trans_lt hN)
    have hlimS := hphi_lim 1 S₀ (fun θu θR θS ↦ nonlinN2 a θu θR θS + linTermL F a θu θR θS)
      (by norm_num) (hS₀_cd.continuous) hH2_c t ht x
    have heqS : ∀ n : ℕ, (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (t, x) =
        S₀ (charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 0 t x) +
          ∫ s in (0 : ℝ)..t,
            (nonlinN2 a
                ((picardIter T a F u₀ R₀ S₀ n).1
                  (s, charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                ((picardIter T a F u₀ R₀ S₀ n).2.1
                  (s, charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                ((picardIter T a F u₀ R₀ S₀ n).2.2
                  (s, charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s t x)) +
              linTermL F a
                ((picardIter T a F u₀ R₀ S₀ n).1
                  (s, charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                ((picardIter T a F u₀ R₀ S₀ n).2.1
                  (s, charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s t x))
                ((picardIter T a F u₀ R₀ S₀ n).2.2
                  (s, charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s t x))) := by
      intro n
      rw [picardIter_succ]; dsimp only
      rw [phiS_def, charPlus_def]
      congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by rw [charPlus_def, rhsN2L_def]
    rw [phiS_def, charPlus_def]
    have hres := tendsto_nhds_unique htS_shift (hlimS.congr fun n ↦ (heqS n).symm)
    refine hres.trans ?_
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [charPlus_def, rhsN2L_def]

end CharacteristicLimit

/-! ### 2. Linearized Spatial-Derivative System (`\eqref{V-eq}`–`\eqref{W-eq}`) -/

section LinearizedGradientSystem

/-- Linearized spatial derivative of `rhsN1L a F v Rbar Sbar` with `(spaceDeriv Rbar,
spaceDeriv Sbar)` replaced by `(V, W)` (`\eqref{V-eq}`, `main.tex` lines 791–793). -/
noncomputable def linSource1 (a : ℝ) (F : ℝ → ℝ) (v Rbar Sbar V W : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  ((-a / (2 * v p ^ 2)) * (Rbar p ^ 2 - Rbar p * Sbar p) +
      ((deriv F (v p) * v p ^ a - a * F (v p) * v p ^ (a - 1)) / (2 * v p ^ (2 * a))) *
        (Rbar p - Sbar p)) * spaceDeriv v p +
    ((a / (2 * v p)) * (2 * Rbar p - Sbar p) + F (v p) / (2 * v p ^ a)) * V p +
    ((-a / (2 * v p)) * Rbar p - F (v p) / (2 * v p ^ a)) * W p

/-- Definitional unfolding of `linSource1`. -/
theorem linSource1_def (a : ℝ) (F : ℝ → ℝ) (v Rbar Sbar V W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    linSource1 a F v Rbar Sbar V W p =
      ((-a / (2 * v p ^ 2)) * (Rbar p ^ 2 - Rbar p * Sbar p) +
          ((deriv F (v p) * v p ^ a - a * F (v p) * v p ^ (a - 1)) / (2 * v p ^ (2 * a))) *
            (Rbar p - Sbar p)) * spaceDeriv v p +
        ((a / (2 * v p)) * (2 * Rbar p - Sbar p) + F (v p) / (2 * v p ^ a)) * V p +
        ((-a / (2 * v p)) * Rbar p - F (v p) / (2 * v p ^ a)) * W p := by
  rw [linSource1]

/-- Linearized spatial derivative of `rhsN2L a F v Rbar Sbar` with `(spaceDeriv Rbar,
spaceDeriv Sbar)` replaced by `(V, W)` (`\eqref{W-eq}`, `main.tex` lines 797–799). -/
noncomputable def linSource2 (a : ℝ) (F : ℝ → ℝ) (v Rbar Sbar V W : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  ((-a / (2 * v p ^ 2)) * (Sbar p ^ 2 - Rbar p * Sbar p) +
      ((deriv F (v p) * v p ^ a - a * F (v p) * v p ^ (a - 1)) / (2 * v p ^ (2 * a))) *
        (Rbar p - Sbar p)) * spaceDeriv v p +
    ((-a / (2 * v p)) * Sbar p + F (v p) / (2 * v p ^ a)) * V p +
    ((a / (2 * v p)) * (2 * Sbar p - Rbar p) - F (v p) / (2 * v p ^ a)) * W p

/-- Definitional unfolding of `linSource2`. -/
theorem linSource2_def (a : ℝ) (F : ℝ → ℝ) (v Rbar Sbar V W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    linSource2 a F v Rbar Sbar V W p =
      ((-a / (2 * v p ^ 2)) * (Sbar p ^ 2 - Rbar p * Sbar p) +
          ((deriv F (v p) * v p ^ a - a * F (v p) * v p ^ (a - 1)) / (2 * v p ^ (2 * a))) *
            (Rbar p - Sbar p)) * spaceDeriv v p +
        ((-a / (2 * v p)) * Sbar p + F (v p) / (2 * v p ^ a)) * V p +
        ((a / (2 * v p)) * (2 * Sbar p - Rbar p) - F (v p) / (2 * v p ^ a)) * W p := by
  rw [linSource2]

/-- Characteristic integral operator for `V = R_x` (`\eqref{V-eq}`). -/
noncomputable def psiV (T a : ℝ) (F R₀ : ℝ → ℝ) (u R S V W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv R₀ (charMinus T a u 0 p.1 p.2) * deriv (fun y ↦ charMinus T a u 0 p.1 y) p.2 +
    ∫ s in (0 : ℝ)..p.1,
      linSource1 a F u R S V W (s, charMinus T a u s p.1 p.2) *
        deriv (fun y ↦ charMinus T a u s p.1 y) p.2

/-- Definitional unfolding of `psiV`. -/
theorem psiV_def (T a : ℝ) (F R₀ : ℝ → ℝ) (u R S V W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    psiV T a F R₀ u R S V W p =
      deriv R₀ (charMinus T a u 0 p.1 p.2) * deriv (fun y ↦ charMinus T a u 0 p.1 y) p.2 +
        ∫ s in (0 : ℝ)..p.1,
          linSource1 a F u R S V W (s, charMinus T a u s p.1 p.2) *
            deriv (fun y ↦ charMinus T a u s p.1 y) p.2 := by
  rw [psiV]

/-- Characteristic integral operator for `W = S_x` (`\eqref{W-eq}`). -/
noncomputable def psiW (T a : ℝ) (F S₀ : ℝ → ℝ) (u R S V W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv S₀ (charPlus T a u 0 p.1 p.2) * deriv (fun y ↦ charPlus T a u 0 p.1 y) p.2 +
    ∫ s in (0 : ℝ)..p.1,
      linSource2 a F u R S V W (s, charPlus T a u s p.1 p.2) *
        deriv (fun y ↦ charPlus T a u s p.1 y) p.2

/-- Definitional unfolding of `psiW`. -/
theorem psiW_def (T a : ℝ) (F S₀ : ℝ → ℝ) (u R S V W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    psiW T a F S₀ u R S V W p =
      deriv S₀ (charPlus T a u 0 p.1 p.2) * deriv (fun y ↦ charPlus T a u 0 p.1 y) p.2 +
        ∫ s in (0 : ℝ)..p.1,
          linSource2 a F u R S V W (s, charPlus T a u s p.1 p.2) *
            deriv (fun y ↦ charPlus T a u s p.1 y) p.2 := by
  rw [psiW]

/-- Exact spatial derivative expansion of `rhsN1L` and `rhsN2L` in terms of `linSource1` and
`linSource2` when `Rbar, Sbar` are `C¹` on `[0, T] × ℝ`. -/
theorem spaceDeriv_rhsNL_eq_linSource {T a : ℝ} {F : ℝ → ℝ} {v Rbar Sbar : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hR_cd : ContDiffOn ℝ 1 Rbar (Set.Icc 0 T ×ˢ Set.univ))
    (hS_cd : ContDiffOn ℝ 1 Sbar (Set.Icc 0 T ×ˢ Set.univ))
    (hv_pos : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < v p)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (y : ℝ) :
    spaceDeriv (rhsN1L a F v Rbar Sbar) (s, y) =
      linSource1 a F v Rbar Sbar (spaceDeriv Rbar) (spaceDeriv Sbar) (s, y) ∧
    spaceDeriv (rhsN2L a F v Rbar Sbar) (s, y) =
      linSource2 a F v Rbar Sbar (spaceDeriv Rbar) (spaceDeriv Sbar) (s, y) := by
  have hp : (s, y) ∈ Set.Icc 0 T ×ˢ Set.univ := ⟨hs, mem_univ y⟩
  have hpos : 0 < v (s, y) := hv_pos (s, y) hp
  have hv_sd : DifferentiableAt ℝ (fun z ↦ v (s, z)) y :=
    (ContDiffOn.hasDerivAt_spaceDeriv hv_cd hs (x := y)).differentiableAt
  have hR_sd : DifferentiableAt ℝ (fun z ↦ Rbar (s, z)) y :=
    (ContDiffOn.hasDerivAt_spaceDeriv hR_cd hs (x := y)).differentiableAt
  have hS_sd : DifferentiableAt ℝ (fun z ↦ Sbar (s, z)) y :=
    (ContDiffOn.hasDerivAt_spaceDeriv hS_cd hs (x := y)).differentiableAt
  have hF_at : DifferentiableAt ℝ F (v (s, y)) :=
    (hF_cd.contDiffAt (isOpen_Ioi.mem_nhds hpos)).differentiableAt one_ne_zero
  have hFv_sd : DifferentiableAt ℝ (fun z ↦ F (v (s, z))) y := hF_at.comp y hv_sd
  have hva_sd : DifferentiableAt ℝ (fun z ↦ v (s, z) ^ a) y :=
    hv_sd.rpow_const (Or.inl hpos.ne')
  have hpow_ne : v (s, y) ^ a ≠ 0 := (Real.rpow_pos_of_pos hpos a).ne'
  have h2a : v (s, y) ^ (2 * a) = v (s, y) ^ a * v (s, y) ^ a := by
    rw [← Real.rpow_add hpos, two_mul]
  have hLx : spaceDeriv (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q)) (s, y) =
      ((deriv F (v (s, y)) * v (s, y) ^ a - a * F (v (s, y)) * v (s, y) ^ (a - 1)) /
        (2 * v (s, y) ^ (2 * a))) * spaceDeriv v (s, y) * (Rbar (s, y) - Sbar (s, y)) +
      (F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Rbar (s, y) - spaceDeriv Sbar (s, y)) := by
    have hcongr : EqOn (fun q ↦ linTermL F a (v q) (Rbar q) (Sbar q))
        (fun q ↦ F (v q) * (Rbar q - Sbar q) / (2 * v q ^ a)) (Set.Icc 0 T ×ˢ Set.univ) :=
      fun q _ ↦ linTermL_def F a (v q) (Rbar q) (Sbar q)
    rw [spaceDeriv_congrOn hcongr hp,
      spaceDeriv_div (hFv_sd.mul (hR_sd.sub hS_sd)) (hva_sd.const_mul 2)
        (mul_ne_zero two_ne_zero hpow_ne),
      spaceDeriv_mul hFv_sd (hR_sd.sub hS_sd), spaceDeriv_comp hF_at hv_sd,
      spaceDeriv_sub hR_sd hS_sd, spaceDeriv_const_mul, spaceDeriv_rpow_pos a hpos hv_sd, h2a]
    field_simp [hpos.ne', hpow_ne]; ring
  have hN1_sd : DifferentiableAt ℝ (fun z ↦ nonlinN1 a (v (s, z)) (Rbar (s, z)) (Sbar (s, z))) y :=
    (((differentiableAt_const a).div (hv_sd.const_mul 2) (mul_ne_zero two_ne_zero hpos.ne')).mul
      ((hR_sd.pow 2).sub (hR_sd.mul hS_sd))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ nonlinN1_def _ _ _ _)
  have hN2_sd : DifferentiableAt ℝ (fun z ↦ nonlinN2 a (v (s, z)) (Rbar (s, z)) (Sbar (s, z))) y :=
    (((differentiableAt_const a).div (hv_sd.const_mul 2) (mul_ne_zero two_ne_zero hpos.ne')).mul
      ((hS_sd.pow 2).sub (hR_sd.mul hS_sd))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ nonlinN2_def _ _ _ _)
  have hL_sd : DifferentiableAt ℝ (fun z ↦ linTermL F a (v (s, z)) (Rbar (s, z)) (Sbar (s, z))) y :=
    (((hFv_sd.mul (hR_sd.sub hS_sd)).div (hva_sd.const_mul 2)
      (mul_ne_zero two_ne_zero hpow_ne))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ linTermL_def _ _ _ _ _)
  have hN1x : spaceDeriv (fun q ↦ nonlinN1 a (v q) (Rbar q) (Sbar q)) (s, y) =
      (-a / (2 * v (s, y) ^ 2)) * (Rbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)) *
        spaceDeriv v (s, y) +
      (a / (2 * v (s, y))) * (2 * Rbar (s, y) - Sbar (s, y)) * spaceDeriv Rbar (s, y) +
      (-a / (2 * v (s, y))) * Rbar (s, y) * spaceDeriv Sbar (s, y) := by
    have hcongr : EqOn (fun q ↦ nonlinN1 a (v q) (Rbar q) (Sbar q))
        (fun q ↦ (a / (2 * v q)) * (Rbar q ^ 2 - Rbar q * Sbar q)) (Set.Icc 0 T ×ˢ Set.univ) :=
      fun q _ ↦ nonlinN1_def a (v q) (Rbar q) (Sbar q)
    have hR2 :
        spaceDeriv (fun q ↦ Rbar q ^ 2) (s, y) = 2 * Rbar (s, y) * spaceDeriv Rbar (s, y) := by
      have hp2 := (hasDerivAt_pow 2 (Rbar (s, y))).comp y hR_sd.hasDerivAt
      rw [spaceDeriv_def, spaceDeriv_def]
      simpa [Function.comp_def, mul_assoc] using hp2.deriv
    rw [spaceDeriv_congrOn hcongr hp,
      spaceDeriv_mul ((differentiableAt_const a).div (hv_sd.const_mul 2)
        (mul_ne_zero two_ne_zero hpos.ne')) ((hR_sd.pow 2).sub (hR_sd.mul hS_sd)),
      spaceDeriv_div (differentiableAt_const a) (hv_sd.const_mul 2)
        (mul_ne_zero two_ne_zero hpos.ne'),
      spaceDeriv_const, spaceDeriv_const_mul,
      spaceDeriv_sub (hR_sd.pow 2) (hR_sd.mul hS_sd), hR2, spaceDeriv_mul hR_sd hS_sd]
    field_simp [hpos.ne']; ring
  have hN2x : spaceDeriv (fun q ↦ nonlinN2 a (v q) (Rbar q) (Sbar q)) (s, y) =
      (-a / (2 * v (s, y) ^ 2)) * (Sbar (s, y) ^ 2 - Rbar (s, y) * Sbar (s, y)) *
        spaceDeriv v (s, y) +
      (-a / (2 * v (s, y))) * Sbar (s, y) * spaceDeriv Rbar (s, y) +
      (a / (2 * v (s, y))) * (2 * Sbar (s, y) - Rbar (s, y)) * spaceDeriv Sbar (s, y) := by
    have hcongr : EqOn (fun q ↦ nonlinN2 a (v q) (Rbar q) (Sbar q))
        (fun q ↦ (a / (2 * v q)) * (Sbar q ^ 2 - Rbar q * Sbar q)) (Set.Icc 0 T ×ˢ Set.univ) :=
      fun q _ ↦ nonlinN2_def a (v q) (Rbar q) (Sbar q)
    have hS2 :
        spaceDeriv (fun q ↦ Sbar q ^ 2) (s, y) = 2 * Sbar (s, y) * spaceDeriv Sbar (s, y) := by
      have hp2 := (hasDerivAt_pow 2 (Sbar (s, y))).comp y hS_sd.hasDerivAt
      rw [spaceDeriv_def, spaceDeriv_def]
      simpa [Function.comp_def, mul_assoc] using hp2.deriv
    rw [spaceDeriv_congrOn hcongr hp,
      spaceDeriv_mul ((differentiableAt_const a).div (hv_sd.const_mul 2)
        (mul_ne_zero two_ne_zero hpos.ne')) ((hS_sd.pow 2).sub (hR_sd.mul hS_sd)),
      spaceDeriv_div (differentiableAt_const a) (hv_sd.const_mul 2)
        (mul_ne_zero two_ne_zero hpos.ne'),
      spaceDeriv_const, spaceDeriv_const_mul,
      spaceDeriv_sub (hS_sd.pow 2) (hR_sd.mul hS_sd), hS2, spaceDeriv_mul hR_sd hS_sd]
    field_simp [hpos.ne']; ring
  refine ⟨?_, ?_⟩
  · rw [spaceDeriv_congrOn (fun q _ ↦ rhsN1L_def a F v Rbar Sbar q) hp,
      spaceDeriv_add hN1_sd hL_sd, hN1x, hLx, linSource1_def]
    ring
  · rw [spaceDeriv_congrOn (fun q _ ↦ rhsN2L_def a F v Rbar Sbar q) hp,
      spaceDeriv_add hN2_sd hL_sd, hN2x, hLx, linSource2_def]
    ring


end LinearizedGradientSystem

end Papers.arxiv_2203_08100
