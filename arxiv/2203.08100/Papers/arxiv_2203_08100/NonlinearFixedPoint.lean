module

public import Papers.arxiv_2203_08100.PicardGradConvergence

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Transport Fixed Point (`arXiv:2203.08100`, §3)

Formalization of `Proposition \ref{pr-non}` (`\eqref{nfs2}`–`\eqref{int-xu}`) in Yuusuke Sugiyama,
*Local solvability for a quasilinear wave equation with the far field degeneracy: 1D case*
(`arXiv:2203.08100`, `main.tex` lines 745–805).

## Main declarations

* `Papers.arxiv_2203_08100.picard_grad_tendsto_slab`: uniform convergence of Picard spatial
  derivatives `(spaceDeriv R_n, spaceDeriv S_n)` to the linearized gradient fixed point `(V, W)`
  on compact slabs `[0, T] × [-K, K]`, identifying `(spaceDeriv R, spaceDeriv S) = (V, W)`.
* `Papers.arxiv_2203_08100.pr_non`: `Proposition \ref{pr-non}` (`main.tex` lines 745–805) —
  existence of `(u, R, S) ∈ X_α × Y_{β, 1} × Y_{β, 2}` and characteristic curves `x_±(s; t, x)`
  solving `\eqref{nfs2}`–`\eqref{int-xu}` and the Riemann transport PDE system.
* `Papers.arxiv_2203_08100.pr_non_unique`: uniqueness of fixed points `(u, R, S)` in
  `X_α × Y_{β, 1} × Y_{β, 2}` (`Proposition \ref{pr-non}`, `main.tex` lines 803–805).

## Source correspondence

* `main.tex` (`arXiv:2203.08100`, lines 745–805):
  `Proposition \ref{pr-non}`, `\eqref{nfs2}`–`\eqref{int-xu}`, `\eqref{V-eq}`, `\eqref{W-eq}`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

section PicardDerivativeConvergence

private lemma psiVW_picard_step1 {T a α β A₀ A₁ A₃ A₄ B₁ CF K_top ε : ℝ}
    {u₀ R₀ S₀ F : ℝ → ℝ} {u R S V W : ℝ × ℝ → ℝ}
    (hT_pos : 0 < T) (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄) (hB₁ : 0 ≤ B₁)
    (hKtop_nn : 0 ≤ K_top) (hε : 0 < ε)
    (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hu₀_bnd : ∀ x : ℝ, 2 * A₀ * japaneseBracket x ^ (-α) ≤ u₀ x ∧ u₀ x ≤ A₁ / 2)
    (hRS₀_deriv : ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |deriv R₀ x| +
        japaneseBracket x ^ gammaExp a α * |deriv S₀ x| ≤ A₄ / 8)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hT_log : a * chosenA2 a A₀ A₃ B₁ / A₀ * T ≤ Real.log 2)
    (h_inv_T : ∀ n : ℕ,
      InSetX T a α β A₀ A₁ (chosenA2 a A₀ A₃ B₁) A₃ u₀ (picardIter T a F u₀ R₀ S₀ n).1 ∧
      InSetY T a α β A₃ A₄ (chosenA5 a A₀ A₁ A₃ A₄ CF) R₀ (picardIter T a F u₀ R₀ S₀ n).2.1 ∧
      InSetY T a α β A₃ A₄ (chosenA5 a A₀ A₁ A₃ A₄ CF) S₀ (picardIter T a F u₀ R₀ S₀ n).2.2 ∧
      (∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ∀ x₁ x₂ : ℝ,
        |(picardIter T a F u₀ R₀ S₀ n).2.1 (t₁, x₁) - (picardIter T a F u₀ R₀ S₀ n).2.1 (t₂, x₂)| +
        |(picardIter T a F u₀ R₀ S₀ n).2.2 (t₁, x₁) - (picardIter T a F u₀ R₀ S₀ n).2.2 (t₂, x₂)| ≤
          2 * (A₄ + chosenA5 a A₀ A₁ A₃ A₄ CF) * (|t₁ - t₂| + |x₁ - x₂|)) ∧
      (∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ∀ x₁ x₂ : ℝ,
        |(picardIter T a F u₀ R₀ S₀ n).1 (t₁, x₁) - (picardIter T a F u₀ R₀ S₀ n).1 (t₂, x₂)| ≤
          (A₃ + chosenA2 a A₀ A₃ B₁ / A₀ ^ a) * (|t₁ - t₂| + |x₁ - x₂|)))
    (hu_inX : InSetX T a α β A₀ A₁ (chosenA2 a A₀ A₃ B₁) A₃ u₀ u)
    (hR_c : ContinuousOn R (Set.Icc 0 T ×ˢ Set.univ))
    (hS_c : ContinuousOn S (Set.Icc 0 T ×ˢ Set.univ))
    (hbnd_lim : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |R (t, x)| ≤ A₃ * japaneseBracket x ^ (-β) ∧
      |S (t, x)| ≤ A₃ * japaneseBracket x ^ (-β))
    (hrate : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |u (t, x) - (picardIter T a F u₀ R₀ S₀ n).1 (t, x)| ≤
        2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃) ∧
      |R (t, x) - (picardIter T a F u₀ R₀ S₀ n).2.1 (t, x)| ≤
        2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃) ∧
      |S (t, x) - (picardIter T a F u₀ R₀ S₀ n).2.2 (t, x)| ≤
        2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃))
    (hV_c : ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ))
    (hW_c : ContinuousOn W (Set.Icc 0 T ×ˢ Set.univ))
    (hVW_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      japaneseBracket x ^ gammaExp a α * |V (t, x)| ≤ A₄ ∧
      japaneseBracket x ^ gammaExp a α * |W (t, x)| ≤ A₄)
    (h_ux_unif : TendstoUniformlyOn (fun n ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1)
      (spaceDeriv u) atTop (Set.Icc 0 T ×ˢ Set.Icc (-(K_top + A₁ ^ a * T)) (K_top + A₁ ^ a * T)))
    (hchar_unif :
      TendstoUniformlyOn
        (fun n (q : ℝ × ℝ × ℝ) ↦ charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 q.1 q.2.1 q.2.2)
        (fun q : ℝ × ℝ × ℝ ↦ charCurve T a 1 u q.1 q.2.1 q.2.2)
        atTop (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-K_top) K_top)) ∧
      TendstoUniformlyOn
        (fun n (q : ℝ × ℝ × ℝ) ↦ charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 q.1 q.2.1 q.2.2)
        (fun q : ℝ × ℝ × ℝ ↦ charCurve T a (-1) u q.1 q.2.1 q.2.2)
        atTop (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-K_top) K_top)))
    (hdx_p_u : TendstoUniformlyOn
      (fun n (q : ℝ × ℝ × ℝ) ↦
        deriv (fun y ↦ charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 q.1 q.2.1 y) q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ charCurve T a 1 u q.1 q.2.1 y) q.2.2)
      atTop (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-K_top) K_top)))
    (hdx_m_u : TendstoUniformlyOn
      (fun n (q : ℝ × ℝ × ℝ) ↦
        deriv (fun y ↦ charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 q.1 q.2.1 y) q.2.2)
      (fun q : ℝ × ℝ × ℝ ↦ deriv (fun y ↦ charCurve T a (-1) u q.1 q.2.1 y) q.2.2)
      atTop (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-K_top) K_top))) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p ∈ Set.Icc 0 T ×ˢ Set.Icc (-K_top) K_top,
      |psiV T a F R₀ (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W p -
        psiV T a F R₀ u R S V W p| < (3 / 8 : ℝ) * ε ∧
      |psiW T a F S₀ (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W p -
        psiW T a F S₀ u R S V W p| < (3 / 8 : ℝ) * ε := by
  let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
  let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  have hγ_nn : 0 ≤ gammaExp a α := gammaExp_nonneg hα
  have hu_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u).mp hu_inX
  have hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hu_inX.grad_alpha hA₂_pos.le hαβ ht x
  let K_ext : ℝ := K_top + A₁ ^ a * T
  have hKext_nn : 0 ≤ K_ext := by positivity
  let m_ext : ℝ := A₀ * japaneseBracket K_ext ^ (-α)
  have hm_ext_pos : 0 < m_ext := mul_pos hA₀ (japaneseBracket_rpow_pos K_ext (-α))
  have hm_ext_le : ∀ y ∈ Set.Icc (-K_ext) K_ext, m_ext ≤ A₀ * japaneseBracket y ^ (-α) := by
    intro y hy
    have hjb_le : japaneseBracket y ≤ japaneseBracket K_ext := by
      rw [japaneseBracket_eq_sqrt, japaneseBracket_eq_sqrt]
      exact Real.sqrt_le_sqrt (by nlinarith [hy.1, hy.2])
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos y) hjb_le (neg_nonpos.mpr hα)) hA₀.le
  let B_vx : ℝ := (A₂ / A₀ ^ a) * japaneseBracket K_ext ^ (a * α) + 1
  have hBvx_pos : 0 < B_vx := by
    have := japaneseBracket_rpow_nonneg K_ext (a * α)
    dsimp [B_vx]; positivity
  have hux_ext_box : ∀ (v : ℝ × ℝ → ℝ),
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α)) →
      ∀ {σ y : ℝ}, σ ∈ Set.Icc 0 T → y ∈ Set.Icc (-K_ext) K_ext →
        spaceDeriv v (σ, y) ∈ Set.Icc (-B_vx) B_vx := by
    intro v hv_bnd hv_grad σ y hσ hy
    have hv_lo : A₀ * japaneseBracket y ^ (-α) ≤ v (σ, y) := (hv_bnd σ hσ y).1
    have hpow_lo : A₀ ^ a * japaneseBracket y ^ (-a * α) ≤ v (σ, y) ^ a := by
      calc A₀ ^ a * japaneseBracket y ^ (-a * α)
          = (A₀ * japaneseBracket y ^ (-α)) ^ a := by
            rw [Real.mul_rpow hA₀.le (japaneseBracket_rpow_nonneg y (-α)),
              ← Real.rpow_mul (japaneseBracket_pos y).le]; ring_nf
        _ ≤ v (σ, y) ^ a := Real.rpow_le_rpow
            (mul_nonneg hA₀.le (japaneseBracket_rpow_nonneg y (-α))) hv_lo ha
    have hpow_pos : 0 < A₀ ^ a * japaneseBracket y ^ (-a * α) :=
      mul_pos (Real.rpow_pos_of_pos hA₀ a) (japaneseBracket_rpow_pos y (-a * α))
    have hmul : (A₀ ^ a * japaneseBracket y ^ (-a * α)) * |spaceDeriv v (σ, y)| ≤
        A₂ * japaneseBracket y ^ (-α) :=
      (mul_le_mul_of_nonneg_right hpow_lo (abs_nonneg _)).trans (hv_grad σ hσ y)
    have hdiv := (le_div_iff₀' hpow_pos).mpr hmul
    have hjb_le : japaneseBracket y ≤ japaneseBracket K_ext := by
      rw [japaneseBracket_eq_sqrt, japaneseBracket_eq_sqrt]
      exact Real.sqrt_le_sqrt (by nlinarith [hy.1, hy.2])
    have habs : |spaceDeriv v (σ, y)| ≤ B_vx := by
      calc |spaceDeriv v (σ, y)| ≤ (A₂ * japaneseBracket y ^ (-α)) /
              (A₀ ^ a * japaneseBracket y ^ (-a * α)) := hdiv
        _ = (A₂ / A₀ ^ a) * (japaneseBracket y ^ (-α) * japaneseBracket y ^ (a * α)) := by
            rw [show -a * α = -(a * α) by ring, Real.rpow_neg (japaneseBracket_pos y).le,
              Real.rpow_neg (japaneseBracket_pos y).le]
            field_simp
        _ ≤ (A₂ / A₀ ^ a) * (1 * japaneseBracket K_ext ^ (a * α)) := by
            gcongr
            · exact japaneseBracket_rpow_nonneg y (a * α)
            · exact japaneseBracket_rpow_neg_le_one y hα
            · exact (japaneseBracket_pos y).le
        _ ≤ B_vx := by dsimp [B_vx]; linarith
    exact abs_le.mp habs
  let Box6 : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc m_ext A₁ ×ˢ (Set.Icc (-B_vx) B_vx ×ˢ
      (Set.Icc (-A₃) A₃ ×ˢ (Set.Icc (-A₃) A₃ ×ˢ (Set.Icc (-A₄) A₄ ×ˢ Set.Icc (-A₄) A₄))))
  have hBox6_comp : IsCompact Box6 :=
    isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  obtain ⟨hls1_c, hls2_c⟩ := continuousOn_lsKernel (a := a) hF_cd
  have huc_ls1 : UniformContinuousOn (ls1Kernel a F) Box6 :=
    hBox6_comp.uniformContinuousOn_of_continuous
      (hls1_c.mono fun z hz ↦ ⟨lt_of_lt_of_le hm_ext_pos hz.1.1, mem_univ _⟩)
  have huc_ls2 : UniformContinuousOn (ls2Kernel a F) Box6 :=
    hBox6_comp.uniformContinuousOn_of_continuous
      (hls2_c.mono fun z hz ↦ ⟨lt_of_lt_of_le hm_ext_pos hz.1.1, mem_univ _⟩)
  have huc_u : UniformContinuousOn u (Set.Icc 0 T ×ˢ Set.Icc (-K_ext) K_ext) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hu_prop.1.continuousOn.mono (prod_mono_right (subset_univ _)))
  have huc_R : UniformContinuousOn R (Set.Icc 0 T ×ˢ Set.Icc (-K_ext) K_ext) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hR_c.mono (prod_mono_right (subset_univ _)))
  have huc_S : UniformContinuousOn S (Set.Icc 0 T ×ˢ Set.Icc (-K_ext) K_ext) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hS_c.mono (prod_mono_right (subset_univ _)))
  have huc_ux : UniformContinuousOn (spaceDeriv u) (Set.Icc 0 T ×ˢ Set.Icc (-K_ext) K_ext) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (((ContDiffOn.spaceDeriv_contDiffOn hu_prop.1 hT_pos (m := 0)).continuousOn).mono
        (prod_mono_right (subset_univ _)))
  have huc_V : UniformContinuousOn V (Set.Icc 0 T ×ˢ Set.Icc (-K_ext) K_ext) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hV_c.mono (prod_mono_right (subset_univ _)))
  have huc_W : UniformContinuousOn W (Set.Icc 0 T ×ˢ Set.Icc (-K_ext) K_ext) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hW_c.mono (prod_mono_right (subset_univ _)))
  have huc_dR₀ : UniformContinuousOn (deriv R₀) (Set.Icc (-K_ext) K_ext) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hR₀_cd.continuous_deriv le_rfl).continuousOn
  have huc_dS₀ : UniformContinuousOn (deriv S₀) (Set.Icc (-K_ext) K_ext) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hS₀_cd.continuous_deriv le_rfl).continuousOn
  have hj0 : japaneseBracket 0 ^ (-α) = 1 := by simp [japaneseBracket_def]
  have hm_le_A0 : m_ext ≤ A₀ := by
    simpa [hj0] using hm_ext_le 0 ⟨by linarith, by linarith⟩
  have hu0_0 := hu₀_bnd 0
  rw [hj0, mul_one] at hu0_0
  have hBox6_ne : Box6.Nonempty := ⟨(m_ext, 0, 0, 0, 0, 0),
    ⟨⟨le_rfl, by linarith [hm_le_A0, hu0_0.1, hu0_0.2]⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  obtain ⟨z_max1, _, hz_max1⟩ := hBox6_comp.exists_isMaxOn hBox6_ne
    (continuous_norm.comp_continuousOn
      (hls1_c.mono fun z hz ↦ ⟨lt_of_lt_of_le hm_ext_pos hz.1.1, mem_univ _⟩))
  obtain ⟨z_max2, _, hz_max2⟩ := hBox6_comp.exists_isMaxOn hBox6_ne
    (continuous_norm.comp_continuousOn
      (hls2_c.mono fun z hz ↦ ⟨lt_of_lt_of_le hm_ext_pos hz.1.1, mem_univ _⟩))
  let M_dR : ℝ := A₄ / 8 + 1
  let M_ls : ℝ := max ‖ls1Kernel a F z_max1‖ ‖ls2Kernel a F z_max2‖ + 1
  have hMdR_pos : 0 < M_dR := by positivity
  have hMls_pos : 0 < M_ls := by positivity
  have hls_box_le : ∀ z ∈ Box6, |ls1Kernel a F z| ≤ M_ls ∧ |ls2Kernel a F z| ≤ M_ls := by
    intro z hz
    have h1 : |ls1Kernel a F z| ≤ ‖ls1Kernel a F z_max1‖ := isMaxOn_iff.mp hz_max1 z hz
    have h2 : |ls2Kernel a F z| ≤ ‖ls2Kernel a F z_max2‖ := isMaxOn_iff.mp hz_max2 z hz
    exact ⟨h1.trans ((le_max_left _ _).trans (by dsimp [M_ls]; linarith)),
      h2.trans ((le_max_right _ _).trans (by dsimp [M_ls]; linarith))⟩
  have hdR₀_le : ∀ y : ℝ, |deriv R₀ y| ≤ M_dR := fun y ↦ by
    have h1 : japaneseBracket y ^ gammaExp a α * |deriv R₀ y| ≤ A₄ / 8 := by
      linarith [hRS₀_deriv y,
        mul_nonneg (japaneseBracket_rpow_nonneg y (gammaExp a α)) (abs_nonneg (deriv S₀ y))]
    have h2 : 1 * |deriv R₀ y| ≤ japaneseBracket y ^ gammaExp a α * |deriv R₀ y| :=
      mul_le_mul_of_nonneg_right
        (Real.one_le_rpow (one_le_japaneseBracket y) hγ_nn) (abs_nonneg _)
    dsimp [M_dR]; linarith
  have hdS₀_le : ∀ y : ℝ, |deriv S₀ y| ≤ M_dR := fun y ↦ by
    have h1 : japaneseBracket y ^ gammaExp a α * |deriv S₀ y| ≤ A₄ / 8 := by
      linarith [hRS₀_deriv y,
        mul_nonneg (japaneseBracket_rpow_nonneg y (gammaExp a α)) (abs_nonneg (deriv R₀ y))]
    have h2 : 1 * |deriv S₀ y| ≤ japaneseBracket y ^ gammaExp a α * |deriv S₀ y| :=
      mul_le_mul_of_nonneg_right
        (Real.one_le_rpow (one_le_japaneseBracket y) hγ_nn) (abs_nonneg _)
    dsimp [M_dR]; linarith
  let η : ℝ := min ((3 / 16 : ℝ) * ε / (M_dR + 2))
    (((3 / 16 : ℝ) * ε / (T + 1)) / (M_ls + 2))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ_6, hδ_6, huc_ls1_s⟩ := Metric.uniformContinuousOn_iff.mp huc_ls1 η hη_pos
  obtain ⟨δ_6b, hδ_6b, huc_ls2_s⟩ := Metric.uniformContinuousOn_iff.mp huc_ls2 η hη_pos
  let δ_k : ℝ := min δ_6 δ_6b
  have hδk_pos : 0 < δ_k := lt_min hδ_6 hδ_6b
  obtain ⟨δ_c1, hδ_c1, huc_ux_s⟩ := Metric.uniformContinuousOn_iff.mp huc_ux
    (δ_k / 2) (half_pos hδk_pos)
  obtain ⟨δ_c2, hδ_c2, huc_V_s⟩ := Metric.uniformContinuousOn_iff.mp huc_V δ_k hδk_pos
  obtain ⟨δ_c3, hδ_c3, huc_W_s⟩ := Metric.uniformContinuousOn_iff.mp huc_W δ_k hδk_pos
  obtain ⟨δ_c4, hδ_c4, huc_dR₀_s⟩ := Metric.uniformContinuousOn_iff.mp huc_dR₀ η hη_pos
  obtain ⟨δ_c5, hδ_c5, huc_dS₀_s⟩ := Metric.uniformContinuousOn_iff.mp huc_dS₀ η hη_pos
  obtain ⟨δ_u, hδ_u, huc_u_s⟩ := Metric.uniformContinuousOn_iff.mp huc_u
    (δ_k / 2) (half_pos hδk_pos)
  obtain ⟨δ_R, hδ_R, huc_R_s⟩ := Metric.uniformContinuousOn_iff.mp huc_R
    (δ_k / 2) (half_pos hδk_pos)
  obtain ⟨δ_S, hδ_S, huc_S_s⟩ := Metric.uniformContinuousOn_iff.mp huc_S
    (δ_k / 2) (half_pos hδk_pos)
  let δ_ch : ℝ := min (min δ_u (min δ_R δ_S))
    (min δ_c1 (min δ_c2 (min δ_c3 (min δ_c4 δ_c5))))
  have hδch_pos : 0 < δ_ch := by positivity
  have h_ux_unif' := h_ux_unif
  rw [Metric.tendstoUniformlyOn_iff] at h_ux_unif'
  obtain ⟨Na, hNa⟩ := Filter.eventually_atTop.mp (h_ux_unif' (δ_k / 2) (half_pos hδk_pos))
  obtain ⟨hch_p_u, hch_m_u⟩ := hchar_unif
  rw [Metric.tendstoUniformlyOn_iff] at hch_p_u hch_m_u
  obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.mp (hch_p_u δ_ch hδch_pos)
  obtain ⟨Nc, hNc⟩ := Filter.eventually_atTop.mp (hch_m_u δ_ch hδch_pos)
  have hdx_p_u' := hdx_p_u
  have hdx_m_u' := hdx_m_u
  rw [Metric.tendstoUniformlyOn_iff] at hdx_p_u' hdx_m_u'
  obtain ⟨Nd, hNd⟩ := Filter.eventually_atTop.mp (hdx_p_u' η hη_pos)
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp (hdx_m_u' η hη_pos)
  let M₀ : ℝ := 2 * A₁ + 4 * A₃
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hex_Nf : ∃ Nf : ℕ, 2 * (1 / 2 : ℝ) ^ Nf * M₀ < δ_k / 2 := by
    have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n * M₀) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 2).mul_const M₀
    exact ((tendsto_order.mp ht0).2 (δ_k / 2) (half_pos hδk_pos)).exists
  obtain ⟨Nf, hNf⟩ := hex_Nf
  let N₀ : ℕ := max Na (max Nb (max Nc (max Nd (max Ne Nf))))
  have hdchar_le_two : ∀ (v : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α)) →
      ∀ {sign s t : ℝ}, |sign| ≤ 1 → s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → ∀ x : ℝ,
        |deriv (fun y ↦ charCurve T a sign v s t y) x| ≤ 2 :=
    fun v hv_cd hv_bnd hv_grad sign s t hsign hs ht x ↦
      charCurve_deriv_space_le_two_weq hT_pos ha hA₀ hA₂_pos.le hv_cd hv_bnd hv_grad hT_log
        hsign hs ht x
  refine ⟨N₀, fun n hn p hp ↦ ?_⟩
  rcases hp with ⟨ht, hx⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hn_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv_T n).1
  have hRn_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp (h_inv_T n).2.1
  have hSn_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp (h_inv_T n).2.2.1
  have hn_grad : ∀ τ ∈ Set.Icc 0 T, ∀ y : ℝ,
      (picardIter T a F u₀ R₀ S₀ n).1 (τ, y) ^ a *
        |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (τ, y)| ≤
      A₂ * japaneseBracket y ^ (-α) :=
    fun τ hτ y ↦ (h_inv_T n).1.grad_alpha hA₂_pos.le hαβ hτ y
  have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ Nf :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hrate_n : 2 * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ Nf * M₀ := by gcongr
  have hchar_ext : ∀ (sign : ℝ), |sign| ≤ 1 → ∀ (v : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α)) →
      ∀ {s : ℝ}, s ∈ Set.Icc 0 T → charCurve T a sign v s p.1 p.2 ∈ Set.Icc (-K_ext) K_ext := by
    intro sign hsign v hv_cd hv_bnd hv_grad s hs
    have hex := abs_charCurve_sub_le ha hA₀ hA₂_pos.le hv_cd hv_bnd hv_grad hs ht p.2
      (sign := sign)
    have hts : |p.1 - s| ≤ T :=
      abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have hdiff : |charCurve T a sign v s p.1 p.2 - p.2| ≤ A₁ ^ a * T := by
      calc |charCurve T a sign v s p.1 p.2 - p.2| ≤ |sign| * A₁ ^ a * |p.1 - s| := hex
        _ ≤ 1 * A₁ ^ a * T := mul_le_mul
            (mul_le_mul_of_nonneg_right hsign (Real.rpow_nonneg hA₁.le a))
            hts (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hA₁.le a))
        _ = A₁ ^ a * T := by ring
    have hd_le := abs_le.mp hdiff
    exact ⟨by dsimp [K_ext]; linarith [hx.1, hd_le.1],
      by dsimp [K_ext]; linarith [hx.2, hd_le.2]⟩
  have hmem_box6 : ∀ {s y : ℝ}, s ∈ Set.Icc 0 T → y ∈ Set.Icc (-K_ext) K_ext →
      ((picardIter T a F u₀ R₀ S₀ n).1 (s, y),
        spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (s, y),
        (picardIter T a F u₀ R₀ S₀ n).2.1 (s, y),
        (picardIter T a F u₀ R₀ S₀ n).2.2 (s, y), V (s, y), W (s, y)) ∈ Box6 ∧
      (u (s, y), spaceDeriv u (s, y), R (s, y), S (s, y), V (s, y), W (s, y)) ∈ Box6 := by
    intro s y hs hy
    have bRn := abs_le.mp ((hRn_prop.2.2.1 s hs y).trans
      (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn)))
    have bSn := abs_le.mp ((hSn_prop.2.2.1 s hs y).trans
      (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn)))
    have bR := abs_le.mp ((hbnd_lim s hs y).1.trans
      (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn)))
    have bS := abs_le.mp ((hbnd_lim s hs y).2.trans
      (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn)))
    have bV : |V (s, y)| ≤ A₄ := by
      have h1 : 1 * |V (s, y)| ≤ japaneseBracket y ^ gammaExp a α * |V (s, y)| :=
        mul_le_mul_of_nonneg_right
          (Real.one_le_rpow (one_le_japaneseBracket y) hγ_nn) (abs_nonneg _)
      linarith [(hVW_bnd s hs y).1]
    have bW : |W (s, y)| ≤ A₄ := by
      have h1 : 1 * |W (s, y)| ≤ japaneseBracket y ^ gammaExp a α * |W (s, y)| :=
        mul_le_mul_of_nonneg_right
          (Real.one_le_rpow (one_le_japaneseBracket y) hγ_nn) (abs_nonneg _)
      linarith [(hVW_bnd s hs y).2]
    exact ⟨Set.mk_mem_prod
        ⟨(hm_ext_le y hy).trans (hn_prop.2.2.1 s hs y).1, (hn_prop.2.2.1 s hs y).2⟩
      (Set.mk_mem_prod (hux_ext_box _ hn_prop.2.2.1 hn_grad hs hy)
        (Set.mk_mem_prod bRn (Set.mk_mem_prod bSn
          (Set.mk_mem_prod (abs_le.mp bV) (abs_le.mp bW))))),
      Set.mk_mem_prod ⟨(hm_ext_le y hy).trans (hu_prop.2.2.1 s hs y).1, (hu_prop.2.2.1 s hs y).2⟩
        (Set.mk_mem_prod (hux_ext_box _ hu_prop.2.2.1 hu_grad hs hy)
          (Set.mk_mem_prod bR (Set.mk_mem_prod bS
            (Set.mk_mem_prod (abs_le.mp bV) (abs_le.mp bW)))))⟩
  have hclose_pair : ∀ (sign : ℝ), |sign| ≤ 1 →
      (∀ {s : ℝ}, s ∈ Set.Icc 0 T →
        |charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2 -
          charCurve T a sign u s p.1 p.2| < δ_ch) →
      ∀ {s : ℝ}, s ∈ Set.Icc 0 T →
        let yn := charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2
        let y := charCurve T a sign u s p.1 p.2
        |linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
            (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
            V W (s, yn) - linSource1 a F u R S V W (s, y)| < η ∧
        |linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
            (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
            V W (s, yn) - linSource2 a F u R S V W (s, y)| < η := by
    intro sign hsign hch_c s hs yn y
    have hyn_mem := hchar_ext sign hsign _ hn_prop.1 hn_prop.2.2.1 hn_grad hs
    have hy_mem := hchar_ext sign hsign _ hu_prop.1 hu_prop.2.2.1 hu_grad hs
    have hbox1 := (hmem_box6 hs hyn_mem).1
    have hbox2 := (hmem_box6 hs hy_mem).2
    have hch_s : dist (s, yn) (s, y) < δ_ch := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      exact hch_c hs
    have du : dist ((picardIter T a F u₀ R₀ S₀ n).1 (s, yn)) (u (s, y)) < δ_k := by
      have d1 : dist ((picardIter T a F u₀ R₀ S₀ n).1 (s, yn)) (u (s, yn)) < δ_k / 2 := by
        rw [Real.dist_eq, abs_sub_comm]
        exact (hrate n s hs yn).1.trans_lt (hrate_n.trans_lt hNf)
      have d2 : dist (u (s, yn)) (u (s, y)) < δ_k / 2 :=
        huc_u_s (s, yn) ⟨hs, hyn_mem⟩ (s, y) ⟨hs, hy_mem⟩
          (hch_s.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      exact (dist_triangle _ _ _).trans_lt (by linarith)
    have dux : dist (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (s, yn))
        (spaceDeriv u (s, y)) < δ_k := by
      have d1 : dist (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (s, yn))
          (spaceDeriv u (s, yn)) < δ_k / 2 := by
        rw [dist_comm]; exact hNa n (by omega) (s, yn) ⟨hs, hyn_mem⟩
      have d2 : dist (spaceDeriv u (s, yn)) (spaceDeriv u (s, y)) < δ_k / 2 :=
        huc_ux_s (s, yn) ⟨hs, hyn_mem⟩ (s, y) ⟨hs, hy_mem⟩
          (hch_s.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      exact (dist_triangle _ _ _).trans_lt (by linarith)
    have dR : dist ((picardIter T a F u₀ R₀ S₀ n).2.1 (s, yn)) (R (s, y)) < δ_k := by
      have d1 : dist ((picardIter T a F u₀ R₀ S₀ n).2.1 (s, yn)) (R (s, yn)) < δ_k / 2 := by
        rw [Real.dist_eq, abs_sub_comm]
        exact (hrate n s hs yn).2.1.trans_lt (hrate_n.trans_lt hNf)
      have d2 : dist (R (s, yn)) (R (s, y)) < δ_k / 2 :=
        huc_R_s (s, yn) ⟨hs, hyn_mem⟩ (s, y) ⟨hs, hy_mem⟩
          (hch_s.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      exact (dist_triangle _ _ _).trans_lt (by linarith)
    have dS : dist ((picardIter T a F u₀ R₀ S₀ n).2.2 (s, yn)) (S (s, y)) < δ_k := by
      have d1 : dist ((picardIter T a F u₀ R₀ S₀ n).2.2 (s, yn)) (S (s, yn)) < δ_k / 2 := by
        rw [Real.dist_eq, abs_sub_comm]
        exact (hrate n s hs yn).2.2.trans_lt (hrate_n.trans_lt hNf)
      have d2 : dist (S (s, yn)) (S (s, y)) < δ_k / 2 :=
        huc_S_s (s, yn) ⟨hs, hyn_mem⟩ (s, y) ⟨hs, hy_mem⟩
          (hch_s.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      exact (dist_triangle _ _ _).trans_lt (by linarith)
    have dV : dist (V (s, yn)) (V (s, y)) < δ_k :=
      huc_V_s (s, yn) ⟨hs, hyn_mem⟩ (s, y) ⟨hs, hy_mem⟩
        (hch_s.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have dW : dist (W (s, yn)) (W (s, y)) < δ_k :=
      huc_W_s (s, yn) ⟨hs, hyn_mem⟩ (s, y) ⟨hs, hy_mem⟩
        (hch_s.trans_le ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hd6 : dist ((picardIter T a F u₀ R₀ S₀ n).1 (s, yn),
        spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (s, yn),
        (picardIter T a F u₀ R₀ S₀ n).2.1 (s, yn),
        (picardIter T a F u₀ R₀ S₀ n).2.2 (s, yn), V (s, yn), W (s, yn))
        (u (s, y), spaceDeriv u (s, y), R (s, y), S (s, y), V (s, y), W (s, y)) < δ_k := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      exact max_lt du (max_lt dux (max_lt dR (max_lt dS (max_lt dV dW))))
    rw [linSource1_eq_ls1Kernel, linSource1_eq_ls1Kernel,
      linSource2_eq_ls2Kernel, linSource2_eq_ls2Kernel]
    exact ⟨by rw [← Real.dist_eq]; exact huc_ls1_s _ hbox1 _ hbox2 (hd6.trans_le (min_le_left _ _)),
      by rw [← Real.dist_eq]; exact huc_ls2_s _ hbox1 _ hbox2 (hd6.trans_le (min_le_right _ _))⟩
  have hch_p_c : ∀ {s : ℝ}, s ∈ Set.Icc 0 T →
      |charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2 -
        charCurve T a 1 u s p.1 p.2| < δ_ch := fun {s} hs ↦ by
    rw [← Real.dist_eq, dist_comm]
    exact hNb n (by omega) (s, p.1, p.2) ⟨hs, ht, hx⟩
  have hch_m_c : ∀ {s : ℝ}, s ∈ Set.Icc 0 T →
      |charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2 -
        charCurve T a (-1) u s p.1 p.2| < δ_ch := fun {s} hs ↦ by
    rw [← Real.dist_eq, dist_comm]
    exact hNc n (by omega) (s, p.1, p.2) ⟨hs, ht, hx⟩
  have hdx_p_c : ∀ {s : ℝ}, s ∈ Set.Icc 0 T →
      |deriv (fun y ↦ charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2 -
        deriv (fun y ↦ charCurve T a 1 u s p.1 y) p.2| < η := fun {s} hs ↦ by
    rw [← Real.dist_eq, dist_comm]
    exact hNd n (by omega) (s, p.1, p.2) ⟨hs, ht, hx⟩
  have hdx_m_c : ∀ {s : ℝ}, s ∈ Set.Icc 0 T →
      |deriv (fun y ↦ charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2 -
        deriv (fun y ↦ charCurve T a (-1) u s p.1 y) p.2| < η := fun {s} hs ↦ by
    rw [← Real.dist_eq, dist_comm]
    exact hNe n (by omega) (s, p.1, p.2) ⟨hs, ht, hx⟩
  have hprod_close : ∀ (a₁ b₁ a₂ b₂ Ma Mb : ℝ), 0 ≤ Ma → 0 ≤ Mb →
      |a₁| ≤ Ma → |b₂| ≤ Mb → |a₁ - a₂| < η → |b₁ - b₂| < η →
      |a₁ * b₁ - a₂ * b₂| ≤ (Ma + Mb) * η := by
    intro a₁ b₁ a₂ b₂ Ma Mb hMa hMb ha₁ hb₂ hda hdb
    have heq : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
    rw [heq]
    calc _ ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
      _ = |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by rw [abs_mul, abs_mul]
      _ ≤ Ma * η + η * Mb := add_le_add
          (mul_le_mul ha₁ hdb.le (abs_nonneg _) hMa)
          (mul_le_mul hda.le hb₂ (abs_nonneg _) hη_pos.le)
      _ = (Ma + Mb) * η := by ring
  have hsub := Set.uIcc_subset_Icc h0_mem ht
  obtain ⟨hL1_n, hL2_n⟩ := continuousOn_linSource hT_pos hA₀ hn_prop.1 hn_prop.2.2.1
    hRn_prop.1.continuousOn hSn_prop.1.continuousOn hV_c hW_c hF_cd
  obtain ⟨hL1_u, hL2_u⟩ := continuousOn_linSource hT_pos hA₀ hu_prop.1 hu_prop.2.2.1
    hR_c hS_c hV_c hW_c hF_cd
  refine ⟨?_, ?_⟩
  · have hb0 : |deriv R₀ (charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 0 p.1 p.2) *
        deriv (fun y ↦ charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 0 p.1 y) p.2 -
        deriv R₀ (charMinus T a u 0 p.1 p.2) *
        deriv (fun y ↦ charMinus T a u 0 p.1 y) p.2| ≤ (3 / 16 : ℝ) * ε := by
      simp_rw [charMinus_def]
      have h0_yn := hchar_ext (-1) (by norm_num) _ hn_prop.1 hn_prop.2.2.1 hn_grad h0_mem
      have h0_y := hchar_ext (-1) (by norm_num) _ hu_prop.1 hu_prop.2.2.1 hu_grad h0_mem
      have hd0 : dist (charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 0 p.1 p.2)
          (charCurve T a (-1) u 0 p.1 p.2) < δ_c4 :=
        (hch_m_c h0_mem).trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have hpr := hprod_close
        (deriv R₀ (charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 0 p.1 p.2))
        (deriv (fun y ↦ charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 0 p.1 y) p.2)
        (deriv R₀ (charCurve T a (-1) u 0 p.1 p.2))
        (deriv (fun y ↦ charCurve T a (-1) u 0 p.1 y) p.2)
        M_dR 2 hMdR_pos.le zero_le_two
        (hdR₀_le _)
        (hdchar_le_two _ hu_prop.1 hu_prop.2.2.1 hu_grad (by norm_num) h0_mem ht p.2)
        (huc_dR₀_s _ h0_yn _ h0_y hd0)
        (hdx_m_c h0_mem)
      have hη1 : η ≤ (3 / 16 : ℝ) * ε / (M_dR + 2) := min_le_left _ _
      have hmul1 : (M_dR + 2) * η ≤ (3 / 16 : ℝ) * ε := by
        have hdiv := (le_div_iff₀ (by positivity : 0 < M_dR + 2)).mp hη1
        linarith
      linarith
    have hi1 : IntervalIntegrable (fun s ↦
        linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
          (s, charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
          deriv (fun y ↦ charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2)
        volume 0 p.1 := by
      have hch := continuousOn_charCurve ha hA₀ hA₂_pos.le hn_prop.1 hn_prop.2.2.1 hn_grad
        (sign := -1)
      have hdch := continuousOn_deriv_charCurve_space hT_pos ha hA₀ hA₂_pos.le
        hn_prop.1 hn_prop.2.2.1 hn_grad (sign := -1)
      simp_rw [charMinus_def]
      exact (((hL1_n.comp (continuousOn_id.prodMk (hch.comp
        (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩)) fun s hs ↦ ⟨hs, mem_univ _⟩).mul
        (hdch.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun s hs ↦ ⟨hs, ht, mem_univ _⟩)).mono hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦
        linSource1 a F u R S V W (s, charMinus T a u s p.1 p.2) *
          deriv (fun y ↦ charMinus T a u s p.1 y) p.2)
        volume 0 p.1 := by
      have hch := continuousOn_charCurve ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad
        (sign := -1)
      have hdch := continuousOn_deriv_charCurve_space hT_pos ha hA₀ hA₂_pos.le
        hu_prop.1 hu_prop.2.2.1 hu_grad (sign := -1)
      simp_rw [charMinus_def]
      exact (((hL1_u.comp (continuousOn_id.prodMk (hch.comp
        (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩)) fun s hs ↦ ⟨hs, mem_univ _⟩).mul
        (hdch.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun s hs ↦ ⟨hs, ht, mem_univ _⟩)).mono hsub).intervalIntegrable
    have hpt_i : ∀ s ∈ Set.uIoc 0 p.1,
        ‖linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
            (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
            (s, charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
            deriv (fun y ↦ charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2 -
          linSource1 a F u R S V W (s, charMinus T a u s p.1 p.2) *
            deriv (fun y ↦ charMinus T a u s p.1 y) p.2‖ ≤
        (3 / 16 : ℝ) * ε / (T + 1) := fun s hs ↦ by
      have hs_mem := hsub (Set.uIoc_subset_uIcc hs)
      simp_rw [charMinus_def]
      rw [Real.norm_eq_abs]
      have hyn_mem := hchar_ext (-1) (by norm_num) _ hn_prop.1 hn_prop.2.2.1 hn_grad hs_mem
      have hbox1 := (hmem_box6 hs_mem hyn_mem).1
      have hls1_b : |linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
          (s, charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2)| ≤ M_ls := by
        rw [linSource1_eq_ls1Kernel]; exact (hls_box_le _ hbox1).1
      have hpr := hprod_close
        (linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
          (s, charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2))
        (deriv (fun y ↦ charCurve T a (-1) (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2)
        (linSource1 a F u R S V W (s, charCurve T a (-1) u s p.1 p.2))
        (deriv (fun y ↦ charCurve T a (-1) u s p.1 y) p.2)
        M_ls 2 hMls_pos.le zero_le_two hls1_b
        (hdchar_le_two _ hu_prop.1 hu_prop.2.2.1 hu_grad (by norm_num) hs_mem ht p.2)
        (hclose_pair (-1) (by norm_num) hch_m_c hs_mem).1
        (hdx_m_c hs_mem)
      have hη2 : η ≤ ((3 / 16 : ℝ) * ε / (T + 1)) / (M_ls + 2) := min_le_right _ _
      have hmul2 : (M_ls + 2) * η ≤ (3 / 16 : ℝ) * ε / (T + 1) := by
        have hdiv := (le_div_iff₀ (by positivity : 0 < M_ls + 2)).mp hη2
        linarith
      exact hpr.trans hmul2
    have hint_c : |(∫ s in (0 : ℝ)..p.1,
        linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
          (s, charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
          deriv (fun y ↦ charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2) -
        ∫ s in (0 : ℝ)..p.1,
          linSource1 a F u R S V W (s, charMinus T a u s p.1 p.2) *
            deriv (fun y ↦ charMinus T a u s p.1 y) p.2| < (3 / 16 : ℝ) * ε := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_i
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnrm
      calc |∫ s in (0 : ℝ)..p.1, _| ≤ ((3 / 16 : ℝ) * ε / (T + 1)) * p.1 := hnrm
        _ ≤ ((3 / 16 : ℝ) * ε / (T + 1)) * T :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ < ((3 / 16 : ℝ) * ε / (T + 1)) * (T + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = (3 / 16 : ℝ) * ε := by field_simp [show T + 1 ≠ 0 by linarith]
    rw [psiV_def, psiV_def, add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt (by linarith)
  · have hb0 : |deriv S₀ (charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 0 p.1 p.2) *
        deriv (fun y ↦ charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 0 p.1 y) p.2 -
        deriv S₀ (charPlus T a u 0 p.1 p.2) *
        deriv (fun y ↦ charPlus T a u 0 p.1 y) p.2| ≤ (3 / 16 : ℝ) * ε := by
      simp_rw [charPlus_def]
      have h0_yn := hchar_ext 1 (by norm_num) _ hn_prop.1 hn_prop.2.2.1 hn_grad h0_mem
      have h0_y := hchar_ext 1 (by norm_num) _ hu_prop.1 hu_prop.2.2.1 hu_grad h0_mem
      have hd0 : dist (charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 0 p.1 p.2)
          (charCurve T a 1 u 0 p.1 p.2) < δ_c5 :=
        (hch_p_c h0_mem).trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      have hpr := hprod_close
        (deriv S₀ (charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 0 p.1 p.2))
        (deriv (fun y ↦ charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 0 p.1 y) p.2)
        (deriv S₀ (charCurve T a 1 u 0 p.1 p.2))
        (deriv (fun y ↦ charCurve T a 1 u 0 p.1 y) p.2)
        M_dR 2 hMdR_pos.le zero_le_two
        (hdS₀_le _)
        (hdchar_le_two _ hu_prop.1 hu_prop.2.2.1 hu_grad (by norm_num) h0_mem ht p.2)
        (huc_dS₀_s _ h0_yn _ h0_y hd0)
        (hdx_p_c h0_mem)
      have hη1 : η ≤ (3 / 16 : ℝ) * ε / (M_dR + 2) := min_le_left _ _
      have hmul1 : (M_dR + 2) * η ≤ (3 / 16 : ℝ) * ε := by
        have hdiv := (le_div_iff₀ (by positivity : 0 < M_dR + 2)).mp hη1
        linarith
      linarith
    have hi1 : IntervalIntegrable (fun s ↦
        linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
          (s, charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
          deriv (fun y ↦ charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2)
        volume 0 p.1 := by
      have hch := continuousOn_charCurve ha hA₀ hA₂_pos.le hn_prop.1 hn_prop.2.2.1 hn_grad
        (sign := 1)
      have hdch := continuousOn_deriv_charCurve_space hT_pos ha hA₀ hA₂_pos.le
        hn_prop.1 hn_prop.2.2.1 hn_grad (sign := 1)
      simp_rw [charPlus_def]
      exact (((hL2_n.comp (continuousOn_id.prodMk (hch.comp
        (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩)) fun s hs ↦ ⟨hs, mem_univ _⟩).mul
        (hdch.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun s hs ↦ ⟨hs, ht, mem_univ _⟩)).mono hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦
        linSource2 a F u R S V W (s, charPlus T a u s p.1 p.2) *
          deriv (fun y ↦ charPlus T a u s p.1 y) p.2)
        volume 0 p.1 := by
      have hch := continuousOn_charCurve ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad
        (sign := 1)
      have hdch := continuousOn_deriv_charCurve_space hT_pos ha hA₀ hA₂_pos.le
        hu_prop.1 hu_prop.2.2.1 hu_grad (sign := 1)
      simp_rw [charPlus_def]
      exact (((hL2_u.comp (continuousOn_id.prodMk (hch.comp
        (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩)) fun s hs ↦ ⟨hs, mem_univ _⟩).mul
        (hdch.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun s hs ↦ ⟨hs, ht, mem_univ _⟩)).mono hsub).intervalIntegrable
    have hpt_i : ∀ s ∈ Set.uIoc 0 p.1,
        ‖linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
            (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
            (s, charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
            deriv (fun y ↦ charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2 -
          linSource2 a F u R S V W (s, charPlus T a u s p.1 p.2) *
            deriv (fun y ↦ charPlus T a u s p.1 y) p.2‖ ≤
        (3 / 16 : ℝ) * ε / (T + 1) := fun s hs ↦ by
      have hs_mem := hsub (Set.uIoc_subset_uIcc hs)
      simp_rw [charPlus_def]
      rw [Real.norm_eq_abs]
      have hyn_mem := hchar_ext 1 (by norm_num) _ hn_prop.1 hn_prop.2.2.1 hn_grad hs_mem
      have hbox1 := (hmem_box6 hs_mem hyn_mem).1
      have hls2_b : |linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
          (s, charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2)| ≤ M_ls := by
        rw [linSource2_eq_ls2Kernel]; exact (hls_box_le _ hbox1).2
      have hpr := hprod_close
        (linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
          (s, charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2))
        (deriv (fun y ↦ charCurve T a 1 (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2)
        (linSource2 a F u R S V W (s, charCurve T a 1 u s p.1 p.2))
        (deriv (fun y ↦ charCurve T a 1 u s p.1 y) p.2)
        M_ls 2 hMls_pos.le zero_le_two hls2_b
        (hdchar_le_two _ hu_prop.1 hu_prop.2.2.1 hu_grad (by norm_num) hs_mem ht p.2)
        (hclose_pair 1 (by norm_num) hch_p_c hs_mem).2
        (hdx_p_c hs_mem)
      have hη2 : η ≤ ((3 / 16 : ℝ) * ε / (T + 1)) / (M_ls + 2) := min_le_right _ _
      have hmul2 : (M_ls + 2) * η ≤ (3 / 16 : ℝ) * ε / (T + 1) := by
        have hdiv := (le_div_iff₀ (by positivity : 0 < M_ls + 2)).mp hη2
        linarith
      exact hpr.trans hmul2
    have hint_c : |(∫ s in (0 : ℝ)..p.1,
        linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
          (s, charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
          deriv (fun y ↦ charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2) -
        ∫ s in (0 : ℝ)..p.1,
          linSource2 a F u R S V W (s, charPlus T a u s p.1 p.2) *
            deriv (fun y ↦ charPlus T a u s p.1 y) p.2| < (3 / 16 : ℝ) * ε := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const hpt_i
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnrm
      calc |∫ s in (0 : ℝ)..p.1, _| ≤ ((3 / 16 : ℝ) * ε / (T + 1)) * p.1 := hnrm
        _ ≤ ((3 / 16 : ℝ) * ε / (T + 1)) * T :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ < ((3 / 16 : ℝ) * ε / (T + 1)) * (T + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = (3 / 16 : ℝ) * ε := by field_simp [show T + 1 ≠ 0 by linarith]
    rw [psiW_def, psiW_def, add_sub_add_comm]
    exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Compact-slab convergence of Picard spatial derivatives `(R_x, S_x)` to `(V, W)`**
(`Proposition \ref{pr-non}`, `main.tex` lines 789–802): for sufficiently small `T > 0`, the spatial
derivatives `(spaceDeriv R_n, spaceDeriv S_n)` converge uniformly on `[0, T] × [-K, K]` to the
linearized gradient fixed point `(V, W)`, proving `spaceDeriv R = V` and `spaceDeriv S = W`. -/
theorem picard_grad_tendsto_slab {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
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
    ∃ T_p > 0, ∀ T ∈ Set.Ioc 0 T_p,
      let R := picardLimitR T a F u₀ R₀ S₀
      let S := picardLimitS T a F u₀ R₀ S₀
      ∃ V W : ℝ × ℝ → ℝ,
        ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ) ∧
        ContinuousOn W (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          japaneseBracket x ^ gammaExp a α * |V (t, x)| ≤ A₄ ∧
          japaneseBracket x ^ gammaExp a α * |W (t, x)| ≤ A₄) ∧
        (∀ K ≥ 0,
          TendstoUniformlyOn (fun n ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1)
            V atTop (Set.Icc 0 T ×ˢ Set.Icc (-K) K) ∧
          TendstoUniformlyOn (fun n ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2)
            W atTop (Set.Icc 0 T ×ˢ Set.Icc (-K) K)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          HasDerivAt (fun y ↦ R (t, y)) (V (t, x)) x ∧
          HasDerivAt (fun y ↦ S (t, y)) (W (t, x)) x) := by
  let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
  let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  have hγ_nn : 0 ≤ gammaExp a α := gammaExp_nonneg hα
  obtain ⟨T₀, hT₀, h_inv⟩ := picardIter_in_set ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_f, hTf, h_lim⟩ := picard_limit_integral_eqs ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_c, hTc, h_cauchy⟩ := picardIter_cauchy_and_limit ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_u, hTu, h_ux⟩ := spaceDeriv_picardIter_tendstoUniformlyOn ha hα hαβ haαβ
    hA₀ hA₁ hA₃ hA₄ hB₁ hCF hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_d, hTd, h_dx⟩ := deriv_charCurve_picard_tendstoUniformlyOn ha hα hαβ haαβ
    hA₀ hA₁ hA₃ hA₄ hB₁ hCF hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_g, hTg, h_grad⟩ := exists_linear_grad_fixed_point ha hα hαβ haαβ
    hA₀ hA₁ hA₃ hA₄ hB₁ hCF hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at h_inv h_lim h_cauchy h_ux h_dx h_grad
  let C_con : ℝ := 2 * a * A₃ / A₀ + CF
  have hCcon_nn : 0 ≤ C_con := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let T_extra : ℝ := min (Real.log 2 / (a * A₂ / A₀ + 1)) ((1 / 8 : ℝ) / (4 * C_con + 1))
  let T_p : ℝ := min T₀ (min T_f (min T_c (min T_u (min T_d (min T_g T_extra)))))
  refine ⟨T_p, by positivity, fun T hT ↦ ?_⟩
  intro R S
  let u := picardLimitU T a F u₀ R₀ S₀
  have hT_pos : 0 < T := hT.1
  have hT_T₀ : T ∈ Set.Ioc 0 T₀ := ⟨hT_pos, hT.2.trans (min_le_left _ _)⟩
  have hT_Tf : T ∈ Set.Ioc 0 T_f :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hT_Tc : T ∈ Set.Ioc 0 T_c :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hT_Tu : T ∈ Set.Ioc 0 T_u :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))⟩
  have hT_Td : T ∈ Set.Ioc 0 T_d :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))⟩
  have hT_Tg : T ∈ Set.Ioc 0 T_g :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))))⟩
  have hT_ex : T ≤ T_extra :=
    hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))))
  have hT_log : a * A₂ / A₀ * T ≤ Real.log 2 := by
    have h1 : T ≤ Real.log 2 / (a * A₂ / A₀ + 1) := hT_ex.trans (min_le_left _ _)
    have hmul := (le_div_iff₀ (by positivity : 0 < a * A₂ / A₀ + 1)).mp h1
    nlinarith
  have hT_con : 4 * C_con * T ≤ 1 / 8 := by
    have h1 : T ≤ (1 / 8 : ℝ) / (4 * C_con + 1) := hT_ex.trans (min_le_right _ _)
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * C_con + 1)).mp h1
    nlinarith
  obtain ⟨_, hchar_unif, _, hu_inX⟩ := h_lim T hT_Tf
  obtain ⟨hrate, _, _, _, hbnd_lim, _, _, _⟩ := h_cauchy T hT_Tc
  obtain ⟨V, W, hV_c, hW_c, hVW_bnd, hVW_fix⟩ := h_grad T hT_Tg
  have hu_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u).mp hu_inX
  have hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hu_inX.grad_alpha hA₂_pos.le hαβ ht x
  have hconv_K : ∀ K ≥ 0,
      TendstoUniformlyOn (fun n ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1)
        V atTop (Set.Icc 0 T ×ˢ Set.Icc (-K) K) ∧
      TendstoUniformlyOn (fun n ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2)
        W atTop (Set.Icc 0 T ×ˢ Set.Icc (-K) K) := by
    intro K hK
    have mk_conv : ∀ ε > 0, ∃ N_end : ℕ, ∀ n ≥ N_end, ∀ p ∈ Set.Icc 0 T ×ˢ Set.Icc (-K) K,
        |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1 p - V p| < ε ∧
        |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2 p - W p| < ε := by
      intro ε hε
      have hex_M : ∃ M : ℕ, (1 / 4 : ℝ) ^ M * (2 * A₄) < ε / 2 := by
        have ht0 : Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) ^ m * (2 * A₄)) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
            (by norm_num) (by norm_num)).mul_const (2 * A₄)
        exact ((tendsto_order.mp ht0).2 (ε / 2) (half_pos hε)).exists
      obtain ⟨M, hM⟩ := hex_M
      let K_seq : ℕ → ℝ := fun k ↦ K + ((M - k : ℕ) : ℝ) * (A₁ ^ a * T)
      have hK_nn : ∀ k : ℕ, 0 ≤ K_seq k := fun _ ↦ by dsimp [K_seq]; positivity
      have hK_step : ∀ k < M, K_seq k = K_seq (k + 1) + A₁ ^ a * T := by
        intro k hk
        dsimp [K_seq]
        have hsub_nat : M - k = (M - (k + 1)) + 1 := by omega
        rw [hsub_nat, Nat.cast_add, Nat.cast_one]; ring
      have hK_M : K_seq M = K := by simp [K_seq]
      have hchar_step : ∀ (k : ℕ), k < M → ∀ (v : ℝ × ℝ → ℝ),
          ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ) →
          (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁) →
          (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
            v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α)) →
          ∀ {sign s t x : ℝ}, |sign| ≤ 1 →
            s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → x ∈ Set.Icc (-K_seq (k + 1)) (K_seq (k + 1)) →
            charCurve T a sign v s t x ∈ Set.Icc (-K_seq k) (K_seq k) := by
        intro k hk v hv_cd hv_bnd hv_grad sign s t x hsign hs ht hx
        have hex := abs_charCurve_sub_le ha hA₀ hA₂_pos.le hv_cd hv_bnd hv_grad
          hs ht x (sign := sign)
        have hts : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
        have hdiff : |charCurve T a sign v s t x - x| ≤ A₁ ^ a * T := by
          calc |charCurve T a sign v s t x - x| ≤ |sign| * A₁ ^ a * |t - s| := hex
            _ ≤ 1 * A₁ ^ a * T := mul_le_mul
                (mul_le_mul_of_nonneg_right hsign (Real.rpow_nonneg hA₁.le a))
                hts (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hA₁.le a))
            _ = A₁ ^ a * T := by ring
        have hd_le := abs_le.mp hdiff
        rw [hK_step k hk]
        exact ⟨by linarith [hx.1, hd_le.1], by linarith [hx.2, hd_le.2]⟩
      -- Step 1: uniform convergence of `psiV(u_n, R_n, S_n, V, W)` and `psiW(...)` on `K_seq 0`
      obtain ⟨N₀, hstep1⟩ := psiVW_picard_step1 hT_pos ha hα hαβ hA₀ hA₁ hA₃ hA₄ hB₁
        (hK_nn 0) hε hR₀_cd hS₀_cd hu₀_bnd hRS₀_deriv hF_cd hT_log (h_inv T hT_T₀)
        hu_inX (h_cauchy T hT_Tc).2.1 (h_cauchy T hT_Tc).2.2.1 hbnd_lim hrate
        hV_c hW_c hVW_bnd
        (h_ux T hT_Tu (K_seq 0 + A₁ ^ a * T) (by have := hK_nn 0; positivity))
        (by simpa only [charPlus_def, charMinus_def] using hchar_unif (K_seq 0) (hK_nn 0))
        (h_dx T hT_Td (sign := 1) (by norm_num) (K_seq 0) (hK_nn 0))
        (h_dx T hT_Td (sign := -1) (by norm_num) (K_seq 0) (hK_nn 0))
      -- Step 2: unweighted one-step `(V, W)` perturbation bound on `K_seq (k + 1)`
      have hstep2 : ∀ (k : ℕ), k < M → ∀ (n : ℕ) {E : ℝ}, 0 ≤ E →
          (∀ s ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (-K_seq k) (K_seq k),
            |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1 (s, y) - V (s, y)| ≤ E ∧
            |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2 (s, y) - W (s, y)| ≤ E) →
          ∀ p ∈ Set.Icc 0 T ×ˢ Set.Icc (-K_seq (k + 1)) (K_seq (k + 1)),
            |psiV T a F R₀ (picardIter T a F u₀ R₀ S₀ n).1
                (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
                (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1)
                (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2) p -
              psiV T a F R₀ (picardIter T a F u₀ R₀ S₀ n).1
                (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W p| ≤
              (1 / 4 : ℝ) * E ∧
            |psiW T a F S₀ (picardIter T a F u₀ R₀ S₀ n).1
                (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
                (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1)
                (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2) p -
              psiW T a F S₀ (picardIter T a F u₀ R₀ S₀ n).1
                (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W p| ≤
              (1 / 4 : ℝ) * E :=
        fun k hk n {E} hE hVW_close p hp ↦
          psiVW_picard_step2 hT_pos ha hα hαβ hA₀ hA₁ hA₃ hB₁ hCF
            (hK_step k hk) hT_log hT_con (h_inv T hT_T₀)
            hV_c hW_c hF_cd hF_bnd hE hVW_close p hp
      -- Step 3: induction on `k ≤ M`
      have hind : ∀ k : ℕ, k ≤ M → ∀ n ≥ N₀ + k, ∀ p ∈ Set.Icc 0 T ×ˢ Set.Icc (-K_seq k) (K_seq k),
          |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1 p - V p| ≤
            (1 / 4 : ℝ) ^ k * (2 * A₄) + (1 - (1 / 4 : ℝ) ^ k) * (ε / 2) ∧
          |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2 p - W p| ≤
            (1 / 4 : ℝ) ^ k * (2 * A₄) + (1 - (1 / 4 : ℝ) ^ k) * (ε / 2) := by
        intro k
        induction k with
        | zero =>
          intro _ n _ p hp
          rcases hp with ⟨ht, _⟩
          have hRn_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp (h_inv T hT_T₀ n).2.1
          have hSn_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp (h_inv T hT_T₀ n).2.2.1
          have hRx_le : |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1 p| ≤ A₄ :=
            (hRn_prop.2.2.2.1 p.1 ht p.2).trans
              (mul_le_of_le_one_right hA₄.le (japaneseBracket_rpow_neg_le_one p.2 hγ_nn))
          have hSx_le : |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2 p| ≤ A₄ :=
            (hSn_prop.2.2.2.1 p.1 ht p.2).trans
              (mul_le_of_le_one_right hA₄.le (japaneseBracket_rpow_neg_le_one p.2 hγ_nn))
          have hV_le : |V p| ≤ A₄ := by
            have h1 : 1 * |V p| ≤ japaneseBracket p.2 ^ gammaExp a α * |V p| :=
              mul_le_mul_of_nonneg_right
                (Real.one_le_rpow (one_le_japaneseBracket p.2) hγ_nn) (abs_nonneg _)
            linarith [(hVW_bnd p.1 ht p.2).1]
          have hW_le : |W p| ≤ A₄ := by
            have h1 : 1 * |W p| ≤ japaneseBracket p.2 ^ gammaExp a α * |W p| :=
              mul_le_mul_of_nonneg_right
                (Real.one_le_rpow (one_le_japaneseBracket p.2) hγ_nn) (abs_nonneg _)
            linarith [(hVW_bnd p.1 ht p.2).2]
          simp only [pow_zero, one_mul, sub_self, zero_mul, add_zero]
          exact ⟨(abs_sub _ _).trans (by linarith), (abs_sub _ _).trans (by linarith)⟩
        | succ k ih =>
          intro hk1 n hn p hp
          rcases hp with ⟨ht, hx⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
          rw [Nat.add_comm 1 m]
          have hm_ge : N₀ + k ≤ m := by omega
          have hm_ge0 : N₀ ≤ m := by omega
          have hih := ih (by omega) m hm_ge
          let E_k : ℝ := (1 / 4 : ℝ) ^ k * (2 * A₄) + (1 - (1 / 4 : ℝ) ^ k) * (ε / 2)
          have hEk_nn : 0 ≤ E_k := by
            have h0 : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
            have h1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            dsimp [E_k]; nlinarith
          have hs2 := hstep2 k (by omega) m hEk_nn (fun s hs y hy ↦ hih (s, y) ⟨hs, hy⟩) p ⟨ht, hx⟩
          have hK_le : K_seq (k + 1) ≤ K_seq 0 := by
            dsimp [K_seq]
            have hsub_le : ((M - (k + 1) : ℕ) : ℝ) ≤ (M : ℝ) :=
              Nat.cast_le.mpr (by omega)
            have hmul := mul_le_mul_of_nonneg_right hsub_le
              (mul_nonneg (Real.rpow_nonneg hA₁.le a) hT_pos.le)
            linarith
          have hp_top : p ∈ Set.Icc 0 T ×ˢ Set.Icc (-K_seq 0) (K_seq 0) :=
            ⟨ht, ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
          have hs1 := hstep1 m hm_ge0 p hp_top
          have hm_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ m).1
          have hRm_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp (h_inv T hT_T₀ m).2.1
          have hSm_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp (h_inv T hT_T₀ m).2.2.1
          have hm_pos : ∀ q ∈ Set.Icc 0 T ×ˢ Set.univ,
              0 < (picardIter T a F u₀ R₀ S₀ m).1 q := fun q hq ↦
            lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos q.2 (-α)))
              (hm_prop.2.2.1 q.1 hq.1 q.2).1
          have hlin_m := phi_solves_linear_transport hT_pos ha hA₀ hA₂_pos.le
            hm_prop.1 hm_prop.2.2.1
            (fun τ hτ z ↦ (h_inv T hT_T₀ m).1.grad_alpha hA₂_pos.le hαβ hτ z)
            hRm_prop.1 hSm_prop.1 hu₀_cd hR₀_cd hS₀_cd hF_cd
          have hsub_p := Set.uIcc_subset_Icc (⟨le_rfl, hT_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T) ht
          have hsp_rhs := fun {s : ℝ} (hs : s ∈ Set.Icc 0 T) (y : ℝ) ↦
            spaceDeriv_rhsNL_eq_linSource (a := a) hm_prop.1 hRm_prop.1 hSm_prop.1 hm_pos hF_cd hs y
          have halg : (1 / 4 : ℝ) * E_k + (3 / 8 : ℝ) * ε =
              (1 / 4 : ℝ) ^ (k + 1) * (2 * A₄) + (1 - (1 / 4 : ℝ) ^ (k + 1)) * (ε / 2) := by
            dsimp [E_k]; rw [pow_succ]; ring
          refine ⟨?_, ?_⟩
          · have hrewR : spaceDeriv (picardIter T a F u₀ R₀ S₀ (m + 1)).2.1 p =
                psiV T a F R₀ (picardIter T a F u₀ R₀ S₀ m).1
                  (picardIter T a F u₀ R₀ S₀ m).2.1 (picardIter T a F u₀ R₀ S₀ m).2.2
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.1)
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.2) p := by
              rw [picardIter_succ]; dsimp only
              rw [(hlin_m.2.2.2.2.2 p.1 ht p.2).1, psiV_def, add_right_inj]
              exact intervalIntegral.integral_congr fun s hs ↦ by
                rw [(hsp_rhs (hsub_p hs) _).1]
            rw [hrewR, (hVW_fix p.1 ht p.2).1]
            have htri : |psiV T a F R₀ (picardIter T a F u₀ R₀ S₀ m).1
                  (picardIter T a F u₀ R₀ S₀ m).2.1 (picardIter T a F u₀ R₀ S₀ m).2.2
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.1)
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.2) p -
                psiV T a F R₀ u R S V W p| ≤
                |psiV T a F R₀ (picardIter T a F u₀ R₀ S₀ m).1
                  (picardIter T a F u₀ R₀ S₀ m).2.1 (picardIter T a F u₀ R₀ S₀ m).2.2
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.1)
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.2) p -
                psiV T a F R₀ (picardIter T a F u₀ R₀ S₀ m).1
                  (picardIter T a F u₀ R₀ S₀ m).2.1 (picardIter T a F u₀ R₀ S₀ m).2.2 V W p| +
                |psiV T a F R₀ (picardIter T a F u₀ R₀ S₀ m).1
                  (picardIter T a F u₀ R₀ S₀ m).2.1 (picardIter T a F u₀ R₀ S₀ m).2.2 V W p -
                psiV T a F R₀ u R S V W p| := abs_sub_le _ _ _
            exact htri.trans ((add_le_add hs2.1 hs1.1.le).trans_eq halg)
          · have hrewS : spaceDeriv (picardIter T a F u₀ R₀ S₀ (m + 1)).2.2 p =
                psiW T a F S₀ (picardIter T a F u₀ R₀ S₀ m).1
                  (picardIter T a F u₀ R₀ S₀ m).2.1 (picardIter T a F u₀ R₀ S₀ m).2.2
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.1)
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.2) p := by
              rw [picardIter_succ]; dsimp only
              rw [(hlin_m.2.2.2.2.2 p.1 ht p.2).2.1, psiW_def, add_right_inj]
              exact intervalIntegral.integral_congr fun s hs ↦ by
                rw [(hsp_rhs (hsub_p hs) _).2]
            rw [hrewS, (hVW_fix p.1 ht p.2).2]
            have htri : |psiW T a F S₀ (picardIter T a F u₀ R₀ S₀ m).1
                  (picardIter T a F u₀ R₀ S₀ m).2.1 (picardIter T a F u₀ R₀ S₀ m).2.2
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.1)
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.2) p -
                psiW T a F S₀ u R S V W p| ≤
                |psiW T a F S₀ (picardIter T a F u₀ R₀ S₀ m).1
                  (picardIter T a F u₀ R₀ S₀ m).2.1 (picardIter T a F u₀ R₀ S₀ m).2.2
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.1)
                  (spaceDeriv (picardIter T a F u₀ R₀ S₀ m).2.2) p -
                psiW T a F S₀ (picardIter T a F u₀ R₀ S₀ m).1
                  (picardIter T a F u₀ R₀ S₀ m).2.1 (picardIter T a F u₀ R₀ S₀ m).2.2 V W p| +
                |psiW T a F S₀ (picardIter T a F u₀ R₀ S₀ m).1
                  (picardIter T a F u₀ R₀ S₀ m).2.1 (picardIter T a F u₀ R₀ S₀ m).2.2 V W p -
                psiW T a F S₀ u R S V W p| := abs_sub_le _ _ _
            exact htri.trans ((add_le_add hs2.2 hs1.2.le).trans_eq halg)
      refine ⟨N₀ + M, fun n hn p hp ↦ ?_⟩
      rw [← hK_M] at hp
      have hM_res := hind M le_rfl n hn p hp
      have hsub_le : (1 - (1 / 4 : ℝ) ^ M) * (ε / 2) ≤ ε / 2 := by
        have hnn : 0 ≤ (1 / 4 : ℝ) ^ M * (ε / 2) := by positivity
        linarith
      exact ⟨hM_res.1.trans_lt (by linarith), hM_res.2.trans_lt (by linarith)⟩
    refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    · obtain ⟨N_end, hN_end⟩ := mk_conv ε hε
      refine Filter.eventually_atTop.mpr ⟨N_end, fun n hn p hp ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]; exact (hN_end n hn p hp).1
    · obtain ⟨N_end, hN_end⟩ := mk_conv ε hε
      refine Filter.eventually_atTop.mpr ⟨N_end, fun n hn p hp ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]; exact (hN_end n hn p hp).2
  refine ⟨V, W, hV_c, hW_c, hVW_bnd, hconv_K, fun t ht x ↦ ?_⟩
  let K' : ℝ := |x| + 1
  have hK' : 0 ≤ K' := by positivity
  obtain ⟨hRu_K, hSu_K⟩ := hconv_K K' hK'
  have hx_mem : x ∈ Set.Ioo (-K') K' := by
    dsimp [K']; constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have hpt_RS : ∀ y ∈ Set.Ioo (-K') K',
      Tendsto (fun n : ℕ ↦ (picardIter T a F u₀ R₀ S₀ n).2.1 (t, y)) atTop (𝓝 (R (t, y))) ∧
      Tendsto (fun n : ℕ ↦ (picardIter T a F u₀ R₀ S₀ n).2.2 (t, y)) atTop (𝓝 (S (t, y))) := by
    intro y _
    have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 2).mul_const (2 * A₁ + 4 * A₃)
    refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hmono : 2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃) ≤
          2 * (1 / 2 : ℝ) ^ N * (2 * A₁ + 4 * A₃) := by gcongr
      exact (hrate n t ht y).2.1.trans_lt (hmono.trans_lt hN)
    · obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hmono : 2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃) ≤
          2 * (1 / 2 : ℝ) ^ N * (2 * A₁ + 4 * A₃) := by gcongr
      exact (hrate n t ht y).2.2.trans_lt (hmono.trans_lt hN)
  refine ⟨?_, ?_⟩
  · have ht_y : TendstoUniformlyOn
        (fun n : ℕ ↦ fun y : ℝ ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1 (t, y))
        (fun y : ℝ ↦ V (t, y)) atTop (Set.Ioo (-K') K') := by
      rw [Metric.tendstoUniformlyOn_iff] at hRu_K ⊢
      intro ε hε
      filter_upwards [hRu_K ε hε] with n hn y hy
      exact hn (t, y) ⟨ht, Ioo_subset_Icc_self hy⟩
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ht_y
      (Eventually.of_forall fun n y _ ↦ ?_) (fun y hy ↦ (hpt_RS y hy).1) hx_mem
    have hRn_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp (h_inv T hT_T₀ n).2.1
    exact ContDiffOn.hasDerivAt_spaceDeriv hRn_prop.1 ht (x := y)
  · have ht_y : TendstoUniformlyOn
        (fun n : ℕ ↦ fun y : ℝ ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2 (t, y))
        (fun y : ℝ ↦ W (t, y)) atTop (Set.Ioo (-K') K') := by
      rw [Metric.tendstoUniformlyOn_iff] at hSu_K ⊢
      intro ε hε
      filter_upwards [hSu_K ε hε] with n hn y hy
      exact hn (t, y) ⟨ht, Ioo_subset_Icc_self hy⟩
    refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ht_y
      (Eventually.of_forall fun n y _ ↦ ?_) (fun y hy ↦ (hpt_RS y hy).2) hx_mem
    have hSn_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp (h_inv T hT_T₀ n).2.2.1
    exact ContDiffOn.hasDerivAt_spaceDeriv hSn_prop.1 ht (x := y)

/-- **Proposition `\ref{pr-non}` (existence and PDE verification)** (`main.tex` lines 745–805):
for sufficiently small `T > 0`, the Picard limits `(u, R, S)` belong to
`X_α × Y_{β, 1} × Y_{β, 2}`, satisfy the characteristic integral equations
`\eqref{nfs2}`–`\eqref{int-xu}`, and solve the Riemann transport PDE system
`IsRiemannTransportSol T a F u R S`. -/
theorem pr_non {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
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
    let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
    ∃ T_n > 0, ∀ T ∈ Set.Ioc 0 T_n,
      let u := picardLimitU T a F u₀ R₀ S₀
      let R := picardLimitR T a F u₀ R₀ S₀
      let S := picardLimitS T a F u₀ R₀ S₀
      InSetX T a α β A₀ A₁ A₂ A₃ u₀ u ∧
      InSetY T a α β A₃ A₄ A₅ R₀ R ∧
      InSetY T a α β A₃ A₄ A₅ S₀ S ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        R (t, x) = phiR T a F R₀ u R S (t, x) ∧
        S (t, x) = phiS T a F S₀ u R S (t, x) ∧
        u (t, x) = phiU u₀ R S (t, x)) ∧
      (∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        charPlus T a u s t x = x + ∫ τ in t..s, u (τ, charPlus T a u τ t x) ^ a ∧
        charMinus T a u s t x = x - ∫ τ in t..s, u (τ, charMinus T a u τ t x) ^ a) ∧
      IsRiemannTransportSol T a F u R S := by
  intro A₂ A₅
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  obtain ⟨T_f, hTf, h_lim⟩ := picard_limit_integral_eqs ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_c, hTc, h_cauchy⟩ := picardIter_cauchy_and_limit ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_p, hTp, h_grad⟩ := picard_grad_tendsto_slab ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at h_lim h_cauchy h_grad
  refine ⟨min T_f (min T_c T_p), lt_min hTf (lt_min hTc hTp), fun T hT ↦ ?_⟩
  intro u R S
  have hT_pos : 0 < T := hT.1
  have hT_Tf : T ∈ Set.Ioc 0 T_f := ⟨hT_pos, hT.2.trans (min_le_left _ _)⟩
  have hT_Tc : T ∈ Set.Ioc 0 T_c :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hT_Tp : T ∈ Set.Ioc 0 T_p :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hchar, _, hfix, hu_inX⟩ := h_lim T hT_Tf
  obtain ⟨_, hR_c, hS_c, _, hbnd_lim, _, _, _⟩ := h_cauchy T hT_Tc
  obtain ⟨V, W, hV_c, hW_c, hVW_bnd, _, hRS_sd⟩ := h_grad T hT_Tp
  have hRx_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, spaceDeriv R (t, x) = V (t, x) := fun t ht x ↦ by
    rw [spaceDeriv_def]; exact (hRS_sd t ht x).1.deriv
  have hSx_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, spaceDeriv S (t, x) = W (t, x) := fun t ht x ↦ by
    rw [spaceDeriv_def]; exact (hRS_sd t ht x).2.deriv
  have hRx_c : ContinuousOn (spaceDeriv R) (Set.Icc 0 T ×ˢ Set.univ) :=
    hV_c.congr fun p hp ↦ hRx_eq p.1 hp.1 p.2
  have hSx_c : ContinuousOn (spaceDeriv S) (Set.Icc 0 T ×ˢ Set.univ) :=
    hW_c.congr fun p hp ↦ hSx_eq p.1 hp.1 p.2
  obtain ⟨hR_inY, hS_inY, h_pde⟩ := riemann_transport_from_fixed_point
    hT_pos ha hα hαβ hA₀ hA₁ hA₂_pos.le hA₃ hCF hu_inX hR_c hS_c
    (fun t ht x ↦ (hbnd_lim t ht x).1) (fun t ht x ↦ (hbnd_lim t ht x).2)
    (fun t ht x ↦ (hRx_eq t ht x).symm ▸ (hRS_sd t ht x).1)
    (fun t ht x ↦ (hSx_eq t ht x).symm ▸ (hRS_sd t ht x).2)
    hRx_c hSx_c
    (fun t ht x ↦ by rw [hRx_eq t ht x]; exact (hVW_bnd t ht x).1)
    (fun t ht x ↦ by rw [hSx_eq t ht x]; exact (hVW_bnd t ht x).2)
    hR₀_cd hS₀_cd hF_cd hF_bnd
    (fun t ht x ↦ ⟨(hfix t ht x).1, (hfix t ht x).2.1⟩) rfl
  exact ⟨hu_inX, hR_inY, hS_inY, hfix, hchar, h_pde⟩

/-- **Proposition `\ref{pr-non}` (uniqueness in `X_α × Y_{β, 1} × Y_{β, 2}`)**
(`main.tex` lines 803–805): for `T ∈ (0, T_c]`, any two fixed points `(u₁, R₁, S₁)` and
`(u₂, R₂, S₂)` in `X_α × Y_{β, 1} × Y_{β, 2}` coincide identically on `[0, T] × ℝ`. -/
theorem pr_non_unique {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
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
    let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
    ∃ T_c > 0, ∀ T ∈ Set.Ioc 0 T_c,
      ∀ {u₁ R₁ S₁ u₂ R₂ S₂ : ℝ × ℝ → ℝ},
        InSetX T a α β A₀ A₁ A₂ A₃ u₀ u₁ →
        InSetY T a α β A₃ A₄ A₅ R₀ R₁ →
        InSetY T a α β A₃ A₄ A₅ S₀ S₁ →
        InSetX T a α β A₀ A₁ A₂ A₃ u₀ u₂ →
        InSetY T a α β A₃ A₄ A₅ R₀ R₂ →
        InSetY T a α β A₃ A₄ A₅ S₀ S₂ →
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          R₁ (t, x) = phiR T a F R₀ u₁ R₁ S₁ (t, x) ∧
          S₁ (t, x) = phiS T a F S₀ u₁ R₁ S₁ (t, x) ∧
          u₁ (t, x) = phiU u₀ R₁ S₁ (t, x)) →
        (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          R₂ (t, x) = phiR T a F R₀ u₂ R₂ S₂ (t, x) ∧
          S₂ (t, x) = phiS T a F S₀ u₂ R₂ S₂ (t, x) ∧
          u₂ (t, x) = phiU u₀ R₂ S₂ (t, x)) →
        ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          u₁ (t, x) = u₂ (t, x) ∧ R₁ (t, x) = R₂ (t, x) ∧ S₁ (t, x) = S₂ (t, x) := by
  intro A₂ A₅
  obtain ⟨T_c, hTc, hpt⟩ := pr_con_pointwise ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at hpt
  refine ⟨T_c, hTc, fun T hT {u₁ R₁ S₁ u₂ R₂ S₂} hu₁ hR₁ hS₁ hu₂ hR₂ hS₂ hfix₁ hfix₂ ↦ ?_⟩
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  have hu₁_p := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u₁).mp hu₁
  have hu₂_p := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u₂).mp hu₂
  have hR₁_p := (inSetY_iff T a α β A₃ A₄ A₅ R₀ R₁).mp hR₁
  have hS₁_p := (inSetY_iff T a α β A₃ A₄ A₅ S₀ S₁).mp hS₁
  have hR₂_p := (inSetY_iff T a α β A₃ A₄ A₅ R₀ R₂).mp hR₂
  have hS₂_p := (inSetY_iff T a α β A₃ A₄ A₅ S₀ S₂).mp hS₂
  have hb_u : ∀ τ ∈ Set.Icc 0 T, ∀ y : ℝ, |u₁ (τ, y) - u₂ (τ, y)| ≤ 2 * A₁ := fun τ hτ y ↦ by
    have h1 : 0 ≤ u₁ (τ, y) :=
      (mul_nonneg hA₀.le (japaneseBracket_rpow_nonneg y (-α))).trans (hu₁_p.2.2.1 τ hτ y).1
    have h2 : 0 ≤ u₂ (τ, y) :=
      (mul_nonneg hA₀.le (japaneseBracket_rpow_nonneg y (-α))).trans (hu₂_p.2.2.1 τ hτ y).1
    exact abs_le.mpr ⟨by linarith [(hu₂_p.2.2.1 τ hτ y).2], by linarith [(hu₁_p.2.2.1 τ hτ y).2]⟩
  have hb_R : ∀ τ ∈ Set.Icc 0 T, ∀ y : ℝ, |R₁ (τ, y) - R₂ (τ, y)| ≤ 2 * A₃ := fun τ hτ y ↦ by
    have h1 := (hR₁_p.2.2.1 τ hτ y).trans
      (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn))
    have h2 := (hR₂_p.2.2.1 τ hτ y).trans
      (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn))
    exact (abs_sub _ _).trans (by linarith)
  have hb_S : ∀ τ ∈ Set.Icc 0 T, ∀ y : ℝ, |S₁ (τ, y) - S₂ (τ, y)| ≤ 2 * A₃ := fun τ hτ y ↦ by
    have h1 := (hS₁_p.2.2.1 τ hτ y).trans
      (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn))
    have h2 := (hS₂_p.2.2.1 τ hτ y).trans
      (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn))
    exact (abs_sub _ _).trans (by linarith)
  let M₀ : ℝ := 2 * A₁ + 4 * A₃
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hiter_bd : ∀ k : ℕ, ∀ τ ∈ Set.Icc 0 T, ∀ y : ℝ,
      |u₁ (τ, y) - u₂ (τ, y)| ≤ (1 / 2 : ℝ) ^ k * M₀ ∧
      |R₁ (τ, y) - R₂ (τ, y)| ≤ (1 / 2 : ℝ) ^ k * M₀ ∧
      |S₁ (τ, y) - S₂ (τ, y)| ≤ (1 / 2 : ℝ) ^ k * M₀ := by
    intro k
    induction k with
    | zero =>
      intro τ hτ y
      simp only [pow_zero, one_mul, M₀]
      exact ⟨(hb_u τ hτ y).trans (by linarith),
        (hb_R τ hτ y).trans (by linarith),
        (hb_S τ hτ y).trans (by linarith)⟩
    | succ k ih =>
      intro τ hτ y
      have hM_nn : 0 ≤ (1 / 2 : ℝ) ^ k * M₀ := by positivity
      obtain ⟨hRc_all, hSc_all, huc_all⟩ := hpt T hT hM_nn hM_nn hM_nn hu₁ hu₂ hR₁ hS₁ hR₂ hS₂
        (fun s hs z ↦ (ih s hs z).1)
        (fun s hs z ↦ (ih s hs z).2.1)
        (fun s hs z ↦ (ih s hs z).2.2)
      have hRc := hRc_all τ hτ y
      have hSc := hSc_all τ hτ y
      have huc := huc_all τ hτ y
      have hphiU1 : phiU u₀ (phiR T a F R₀ u₁ R₁ S₁) (phiS T a F S₀ u₁ R₁ S₁) (τ, y) =
          u₁ (τ, y) := by
        rw [(hfix₁ τ hτ y).2.2, phiU_def, phiU_def]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs_mem := (Set.uIcc_subset_Icc ⟨le_rfl, hT.1.le⟩ hτ) hs
        rw [← (hfix₁ s hs_mem y).1, ← (hfix₁ s hs_mem y).2.1]
      have hphiU2 : phiU u₀ (phiR T a F R₀ u₂ R₂ S₂) (phiS T a F S₀ u₂ R₂ S₂) (τ, y) =
          u₂ (τ, y) := by
        rw [(hfix₂ τ hτ y).2.2, phiU_def, phiU_def]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs_mem := (Set.uIcc_subset_Icc ⟨le_rfl, hT.1.le⟩ hτ) hs
        rw [← (hfix₂ s hs_mem y).1, ← (hfix₂ s hs_mem y).2.1]
      rw [← (hfix₁ τ hτ y).1, ← (hfix₂ τ hτ y).1] at hRc
      rw [← (hfix₁ τ hτ y).2.1, ← (hfix₂ τ hτ y).2.1] at hSc
      rw [hphiU1, hphiU2] at huc
      have halg : (1 / 6 : ℝ) * ((1 / 2 : ℝ) ^ k * M₀ + (1 / 2 : ℝ) ^ k * M₀ +
          (1 / 2 : ℝ) ^ k * M₀) = (1 / 2 : ℝ) ^ (k + 1) * M₀ := by
        rw [pow_succ]; ring
      rw [halg] at hRc hSc huc
      exact ⟨huc, hRc, hSc⟩
  have hzero_of_geom : ∀ d : ℝ, 0 ≤ d → (∀ k : ℕ, d ≤ (1 / 2 : ℝ) ^ k * M₀) → d = 0 := by
    intro d hd_nn hd_le
    refine le_antisymm ?_ hd_nn
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ht0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * M₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const M₀
    obtain ⟨K, hK⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
    linarith [hd_le K]
  intro t ht x
  refine ⟨?_, ?_, ?_⟩
  · exact sub_eq_zero.mp (abs_eq_zero.mp (hzero_of_geom (|u₁ (t, x) - u₂ (t, x)|) (abs_nonneg _)
      fun k ↦ (hiter_bd k t ht x).1))
  · exact sub_eq_zero.mp (abs_eq_zero.mp (hzero_of_geom (|R₁ (t, x) - R₂ (t, x)|) (abs_nonneg _)
      fun k ↦ (hiter_bd k t ht x).2.1))
  · exact sub_eq_zero.mp (abs_eq_zero.mp (hzero_of_geom (|S₁ (t, x) - S₂ (t, x)|) (abs_nonneg _)
      fun k ↦ (hiter_bd k t ht x).2.2))

end PicardDerivativeConvergence

end Papers.arxiv_2203_08100
