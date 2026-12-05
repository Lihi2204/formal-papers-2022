module

public import Papers.arxiv_2203_08100.WaveEquivalence

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compact-Slab Convergence of Picard Spatial Derivatives (`arXiv:2203.08100`, §3)

Uniform convergence of the Picard spatial derivatives `∂_x u_n` and characteristic spatial
Jacobians `∂_x x_{±, n}(s; t, x)` on compact slabs `[0, T] × [-K, K]` and
`[0, T] × [0, T] × [-K, K]`, supporting `Proposition \ref{pr-non}`
(`main.tex` lines 789–802).

## Main declarations

* `Papers.arxiv_2203_08100.spaceDeriv_picardIter_tendstoUniformlyOn`: uniform convergence of
  `spaceDeriv (picardIter ... n).1` to `spaceDeriv u` on `[0, T] × [-K, K]`.
* `Papers.arxiv_2203_08100.deriv_charCurve_picard_tendstoUniformlyOn`: uniform convergence of
  `∂_x x_{±, n}(s; t, x)` to `∂_x x_±(s; t, x)` on `[0, T] × [0, T] × [-K, K]`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`, lines 789–802).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

/-! ### Compact-Slab Convergence of Picard Spatial Derivatives and Characteristic Jacobians -/
section PicardDerivativeConvergence

private noncomputable def uGradBdKernel (a : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (z.2.1 - z.2.2) / (2 * z.1 ^ a)

private noncomputable def uGradIntKernel (a : ℝ) (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  a * (z.2.2.2.1 - z.2.2.2.2) * ((z.2.1 + z.2.2.1) / 2) / (2 * z.1 ^ (a + 1)) +
    (nonlinN2 a z.1 z.2.1 z.2.2.1 - nonlinN1 a z.1 z.2.1 z.2.2.1) / (2 * z.1 ^ a)

private lemma continuousOn_uGradBdKernel (a : ℝ) :
    ContinuousOn (uGradBdKernel a) (Set.Ioi 0 ×ˢ Set.univ) :=
  (((continuous_fst.comp continuous_snd).continuousOn).sub
    ((continuous_snd.comp continuous_snd).continuousOn)).div
    (continuousOn_const.mul (continuousOn_fst.rpow_const fun _ hz ↦ Or.inl hz.1.ne'))
    fun _ hz ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hz.1 a).ne'

private lemma continuousOn_uGradIntKernel (a : ℝ) :
    ContinuousOn (uGradIntKernel a) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hv : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    continuousOn_fst
  have hR1 : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hS1 : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hR2 : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
  have hS2 : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2.2) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
  have ht1 : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      a * (z.2.2.2.1 - z.2.2.2.2) * ((z.2.1 + z.2.2.1) / 2) / (2 * z.1 ^ (a + 1)))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (((continuousOn_const.mul (hR2.sub hS2)).mul ((hR1.add hS1).div_const 2)).div
      (continuousOn_const.mul (hv.rpow_const fun _ hz ↦ Or.inl hz.1.ne'))
      fun _ hz ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hz.1 (a + 1)).ne')
  have hN2 : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ nonlinN2 a z.1 z.2.1 z.2.2.1)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (((continuousOn_const (c := a)).div (continuousOn_const.mul hv)
      fun _ hz ↦ mul_ne_zero two_ne_zero hz.1.ne').mul
      ((hS1.pow 2).sub (hR1.mul hS1))).congr fun _ _ ↦ nonlinN2_def _ _ _ _
  have hN1 : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ nonlinN1 a z.1 z.2.1 z.2.2.1)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (((continuousOn_const (c := a)).div (continuousOn_const.mul hv)
      fun _ hz ↦ mul_ne_zero two_ne_zero hz.1.ne').mul
      ((hR1.pow 2).sub (hR1.mul hS1))).congr fun _ _ ↦ nonlinN1_def _ _ _ _
  have ht2 : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      (nonlinN2 a z.1 z.2.1 z.2.2.1 - nonlinN1 a z.1 z.2.1 z.2.2.1) / (2 * z.1 ^ a))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    ((hN2.sub hN1).div (continuousOn_const.mul (hv.rpow_const fun _ hz ↦ Or.inl hz.1.ne'))
      fun _ hz ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hz.1 a).ne')
  exact ht1.add ht2

private lemma spaceDeriv_phiU_eq_kernels {T a α A₀ A₁ A₂ : ℝ} {F u₀ R₀ S₀ : ℝ → ℝ}
    {v Rbar Sbar : ℝ × ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hv_cd : ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ))
    (hv0 : ∀ x, v (0, x) = u₀ x)
    (hv_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁)
    (hv_grad : ∀ t ∈ Set.Icc 0 T, ∀ x,
      v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α))
    (hRbar_cd : ContDiffOn ℝ 1 Rbar (Set.Icc 0 T ×ˢ Set.univ))
    (hSbar_cd : ContDiffOn ℝ 1 Sbar (Set.Icc 0 T ×ˢ Set.univ))
    (hu₀_cd : ContDiff ℝ 1 u₀) (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hvt : ∀ s ∈ Set.Icc 0 T, ∀ x, timeDeriv T v (s, x) = (Rbar (s, x) + Sbar (s, x)) / 2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    let R := phiR T a F R₀ v Rbar Sbar
    let S := phiS T a F S₀ v Rbar Sbar
    spaceDeriv (phiU u₀ R S) (t, x) =
      deriv u₀ x + uGradBdKernel a (v (t, x), R (t, x), S (t, x)) -
        (R₀ x - S₀ x) / (2 * u₀ x ^ a) +
        ∫ s in (0 : ℝ)..t,
          uGradIntKernel a (v (s, x), Rbar (s, x), Sbar (s, x), R (s, x), S (s, x)) := by
  intro R S
  have hlin := phi_solves_linear_transport hT ha hA₀ hA₂ hv_cd hv_bnd hv_grad
    hRbar_cd hSbar_cd hu₀_cd hR₀_cd hS₀_cd hF_cd
  dsimp only at hlin
  rcases hlin with ⟨hR_cd, hS_cd, _, hinit, hpde, hsp_deriv⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hv_pos : ∀ s ∈ Set.Icc 0 T, ∀ y, 0 < v (s, y) := fun s hs y ↦
    lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos y (-α))) (hv_bnd s hs y).1
  have hRx1 := (ContDiffOn.spaceDeriv_contDiffOn hR_cd hT (m := 0)).continuousOn
  have hSx1 := (ContDiffOn.spaceDeriv_contDiffOn hS_cd hT (m := 0)).continuousOn
  have hRt1 := (ContDiffOn.timeDeriv_contDiffOn hR_cd hT (m := 0)).continuousOn
  have hSt1 := (ContDiffOn.timeDeriv_contDiffOn hS_cd hT (m := 0)).continuousOn
  have hsub := Set.uIcc_subset_Icc h0_mem ht
  have hpt : ∀ s ∈ Set.uIcc 0 t,
      (spaceDeriv R (s, x) + spaceDeriv S (s, x)) / 2 =
        (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a) +
          (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a) := by
    intro s hs
    have hs_mem := hsub hs
    have hpos := hv_pos s hs_mem x
    have hpow_ne : v (s, x) ^ a ≠ 0 := (Real.rpow_pos_of_pos hpos a).ne'
    obtain ⟨hReq, hSeq⟩ := hpde s hs_mem x
    have hRx : spaceDeriv R (s, x) =
        (timeDeriv T R (s, x) - rhsN1L a F v Rbar Sbar (s, x)) / v (s, x) ^ a := by
      rw [eq_div_iff hpow_ne]; linarith
    have hSx : spaceDeriv S (s, x) =
        (-timeDeriv T S (s, x) + rhsN2L a F v Rbar Sbar (s, x)) / v (s, x) ^ a := by
      rw [eq_div_iff hpow_ne]; linarith
    rw [hRx, hSx, rhsN1L_def, rhsN2L_def]; ring
  have hv_sl : ContinuousOn (fun s ↦ v (s, x)) (Set.Icc 0 T) :=
    hv_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hRbar_sl : ContinuousOn (fun s ↦ Rbar (s, x)) (Set.Icc 0 T) :=
    hRbar_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, mem_univ _⟩
  have hSbar_sl : ContinuousOn (fun s ↦ Sbar (s, x)) (Set.Icc 0 T) :=
    hSbar_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨hs, mem_univ _⟩
  have hR_sl : ContinuousOn (fun s ↦ R (s, x)) (Set.Icc 0 T) :=
    hR_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hS_sl : ContinuousOn (fun s ↦ S (s, x)) (Set.Icc 0 T) :=
    hS_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hhi1 : IntervalIntegrable
      (fun s ↦ (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a))
      volume 0 t := by
    have hc : ContinuousOn
        (fun s ↦ (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a))
        (Set.Icc 0 T) :=
      (((hRt1.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩).sub
        (hSt1.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, mem_univ _⟩)).div
        (continuousOn_const.mul (hv_sl.rpow_const fun s hs ↦ Or.inl (hv_pos s hs x).ne'))
        fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos s hs x) a).ne')
    exact (hc.mono hsub).intervalIntegrable
  have hhi2 : IntervalIntegrable
      (fun s ↦ (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
        nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a))
      volume 0 t := by
    have hN2 : ContinuousOn
        (fun s ↦ nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) (Set.Icc 0 T) :=
      (((continuousOn_const (c := a)).div (continuousOn_const.mul hv_sl)
        fun s hs ↦ mul_ne_zero two_ne_zero (hv_pos s hs x).ne').mul
        ((hSbar_sl.pow 2).sub (hRbar_sl.mul hSbar_sl))).congr fun _ _ ↦ nonlinN2_def _ _ _ _
    have hN1 : ContinuousOn
        (fun s ↦ nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) (Set.Icc 0 T) :=
      (((continuousOn_const (c := a)).div (continuousOn_const.mul hv_sl)
        fun s hs ↦ mul_ne_zero two_ne_zero (hv_pos s hs x).ne').mul
        ((hRbar_sl.pow 2).sub (hRbar_sl.mul hSbar_sl))).congr fun _ _ ↦ nonlinN1_def _ _ _ _
    have hc : ContinuousOn
        (fun s ↦ (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
          nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a))
        (Set.Icc 0 T) :=
      ((hN2.sub hN1).div
        (continuousOn_const.mul (hv_sl.rpow_const fun s hs ↦ Or.inl (hv_pos s hs x).ne'))
        fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos s hs x) a).ne')
    exact (hc.mono hsub).intervalIntegrable
  have hhi3 : IntervalIntegrable
      (fun s ↦ a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1)))
      volume 0 t := by
    have hvt_sl : ContinuousOn (fun s ↦ timeDeriv T v (s, x)) (Set.Icc 0 T) :=
      ((ContDiffOn.timeDeriv_contDiffOn hv_cd hT (m := 0)).continuousOn).comp
        (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
    have hc : ContinuousOn
        (fun s ↦ a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1)))
        (Set.Icc 0 T) :=
      (((continuousOn_const.mul (hR_sl.sub hS_sl)).mul hvt_sl).div
        (continuousOn_const.mul (hv_sl.rpow_const fun s hs ↦ Or.inl (hv_pos s hs x).ne'))
        fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos s hs x) (a + 1)).ne')
    exact (hc.mono hsub).intervalIntegrable
  have hibp := integral_riemann_diff_div_rpow (a := a) hT hv_cd hR_cd hS_cd hv_pos ht x
  rw [(hsp_deriv t ht x).2.2, intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_add hhi1 hhi2, hibp,
    (hinit x).1, (hinit x).2.1, hv0 x]
  have hcombine :
      (∫ s in (0 : ℝ)..t,
        a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))) +
      (∫ s in (0 : ℝ)..t,
        (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
          nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)) =
      ∫ s in (0 : ℝ)..t,
        uGradIntKernel a (v (s, x), Rbar (s, x), Sbar (s, x), R (s, x), S (s, x)) := by
    rw [← intervalIntegral.integral_add hhi3 hhi2]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    dsimp only [uGradIntKernel]
    rw [hvt s (hsub hs) x]
  dsimp only [R, S] at hcombine ⊢
  rw [add_assoc ((phiR T a F R₀ v Rbar Sbar (t, x) -
    phiS T a F S₀ v Rbar Sbar (t, x)) / (2 * v (t, x) ^ a) -
    (R₀ x - S₀ x) / (2 * u₀ x ^ a)), hcombine, uGradBdKernel]
  ring

/-- Uniform convergence of `spaceDeriv (picardIter ... n).1` to `spaceDeriv u` on compact slabs
`[0, T] × [-K, K]`. -/
theorem spaceDeriv_picardIter_tendstoUniformlyOn {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ}
    {u₀ R₀ S₀ F : ℝ → ℝ}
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
    ∃ T_u > 0, ∀ T ∈ Set.Ioc 0 T_u, ∀ K ≥ 0,
      TendstoUniformlyOn
        (fun n : ℕ ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1)
        (spaceDeriv (picardLimitU T a F u₀ R₀ S₀))
        atTop (Set.Icc 0 T ×ˢ Set.Icc (-K) K) := by
  let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
  let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  obtain ⟨T₀, hT₀, h_inv⟩ := picardIter_in_set ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_f, hTf, h_lim⟩ := picard_limit_integral_eqs ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_c, hTc, h_cauchy⟩ := picardIter_cauchy_and_limit ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at h_inv h_lim h_cauchy
  refine ⟨min T₀ (min T_f T_c), lt_min hT₀ (lt_min hTf hTc), fun T hT K hK ↦ ?_⟩
  let u := picardLimitU T a F u₀ R₀ S₀
  let R := picardLimitR T a F u₀ R₀ S₀
  let S := picardLimitS T a F u₀ R₀ S₀
  have hT_pos : 0 < T := hT.1
  have hT_T₀ : T ∈ Set.Ioc 0 T₀ := ⟨hT_pos, hT.2.trans (min_le_left _ _)⟩
  have hT_Tf : T ∈ Set.Ioc 0 T_f :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hT_Tc : T ∈ Set.Ioc 0 T_c :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨_, _, hfix, hu_inX⟩ := h_lim T hT_Tf
  obtain ⟨hrate, hR_c, hS_c, _, hbnd_lim, _, hu_phiU, _⟩ := h_cauchy T hT_Tc
  have hu_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u).mp hu_inX
  let G_lim : ℝ × ℝ → ℝ := fun q ↦
    deriv u₀ q.2 + uGradBdKernel a (u (q.1, q.2), R (q.1, q.2), S (q.1, q.2)) -
      (R₀ q.2 - S₀ q.2) / (2 * u₀ q.2 ^ a) +
      ∫ s in (0 : ℝ)..q.1,
        uGradIntKernel a (u (s, q.2), R (s, q.2), S (s, q.2), R (s, q.2), S (s, q.2))
  have htend_G : ∀ K' ≥ 0,
      TendstoUniformlyOn
        (fun n : ℕ ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1)
        G_lim atTop (Set.Icc 0 T ×ˢ Set.Icc (-K') K') := by
    intro K' hK'
    let m₀ : ℝ := A₀ * japaneseBracket K' ^ (-α)
    have hm₀_pos : 0 < m₀ := mul_pos hA₀ (japaneseBracket_rpow_pos K' (-α))
    have hm₀_le : ∀ x ∈ Set.Icc (-K') K', m₀ ≤ A₀ * japaneseBracket x ^ (-α) := by
      intro x hx
      have hjb_le : japaneseBracket x ≤ japaneseBracket K' := by
        rw [japaneseBracket_eq_sqrt, japaneseBracket_eq_sqrt]
        exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos x) hjb_le (neg_nonpos.mpr hα)) hA₀.le
    let Box3 : Set (ℝ × ℝ × ℝ) := Set.Icc m₀ A₁ ×ˢ (Set.Icc (-A₃) A₃ ×ˢ Set.Icc (-A₃) A₃)
    let Box5 : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
      Set.Icc m₀ A₁ ×ˢ (Set.Icc (-A₃) A₃ ×ˢ (Set.Icc (-A₃) A₃ ×ˢ
        (Set.Icc (-A₃) A₃ ×ˢ Set.Icc (-A₃) A₃)))
    have huc3 : UniformContinuousOn (uGradBdKernel a) Box3 :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
        ((continuousOn_uGradBdKernel a).mono fun z hz ↦ ⟨lt_of_lt_of_le hm₀_pos hz.1.1, mem_univ _⟩)
    have huc5 : UniformContinuousOn (uGradIntKernel a) Box5 :=
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
        (isCompact_Icc.prod isCompact_Icc)))).uniformContinuousOn_of_continuous
        ((continuousOn_uGradIntKernel a).mono
          fun z hz ↦ ⟨lt_of_lt_of_le hm₀_pos hz.1.1, mem_univ _⟩)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ₃, hδ₃, huc3_spec⟩ := Metric.uniformContinuousOn_iff.mp huc3 (ε / 2) (half_pos hε)
    obtain ⟨δ₅, hδ₅, huc5_spec⟩ := Metric.uniformContinuousOn_iff.mp huc5
      (ε / (2 * (T + 1))) (by positivity)
    let M₀ : ℝ := 2 * A₁ + 4 * A₃
    have hM₀_nn : 0 ≤ M₀ := by positivity
    have hex_N : ∃ N : ℕ, 2 * (1 / 2 : ℝ) ^ (N + 1) * M₀ < min δ₃ δ₅ := by
      have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (n + 1) * M₀) atTop (𝓝 0) := by
        simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul 2).mul_const M₀
      exact ((tendsto_order.mp ht0).2 (min δ₃ δ₅) (lt_min hδ₃ hδ₅)).exists
    obtain ⟨N, hN⟩ := hex_N
    refine Filter.eventually_atTop.mpr ⟨N + 2, fun m hm p hp ↦ ?_⟩
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hm
    have hidx : N + 2 + n' = (n' + N) + 2 := by omega
    rw [hidx]
    have hn : N ≤ n' + N := Nat.le_add_left N n'
    generalize n' + N = n at hn ⊢
    rcases hp with ⟨ht, hx⟩
    have h_it_n := h_inv T hT_T₀ n
    have h_it_1 := h_inv T hT_T₀ (n + 1)
    have h_it_2 := h_inv T hT_T₀ (n + 2)
    have hu1_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp h_it_1.1
    have hR1_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp h_it_1.2.1
    have hS1_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp h_it_1.2.2.1
    have hR2_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp h_it_2.2.1
    have hS2_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp h_it_2.2.2.1
    have hvt_n1 : ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ,
        timeDeriv T (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) =
          ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y) +
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) / 2 := by
      intro s hs y
      have hn_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp h_it_n.1
      have hRn_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp h_it_n.2.1
      have hSn_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp h_it_n.2.2.1
      have hlin_n := phi_solves_linear_transport hT_pos ha hA₀ hA₂_pos.le hn_prop.1 hn_prop.2.2.1
        (fun τ hτ z ↦ h_it_n.1.grad_alpha hA₂_pos.le hαβ hτ z)
        hRn_prop.1 hSn_prop.1 hu₀_cd hR₀_cd hS₀_cd hF_cd
      rw [picardIter_succ]
      exact (hlin_n.2.2.2.2.1 s hs y).2.2
    have hsp_n2 := spaceDeriv_phiU_eq_kernels hT_pos ha hA₀ hA₂_pos.le
      hu1_prop.1 hu1_prop.2.1 hu1_prop.2.2.1
      (fun τ hτ z ↦ h_it_1.1.grad_alpha hA₂_pos.le hαβ hτ z)
      hR1_prop.1 hS1_prop.1 hu₀_cd hR₀_cd hS₀_cd hF_cd hvt_n1 ht p.2
    have hrew_n2 : (picardIter T a F u₀ R₀ S₀ (n + 2)).1 =
        phiU u₀ (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 := by
      rw [picardIter_succ]
    have hstep_rate : 2 * (1 / 2 : ℝ) ^ (n + 1) * M₀ < min δ₃ δ₅ := by
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow zero_le_two) hM₀_nn).trans_lt hN
    have hhalf_rate : 2 * (1 / 2 : ℝ) ^ (n + 2) * M₀ ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) * M₀ := by
      have hpow : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow zero_le_two) hM₀_nn
    have hmem_box5 : ∀ s ∈ Set.Icc 0 T,
        ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, p.2)) ∈ Box5 ∧
        (u (s, p.2), R (s, p.2), S (s, p.2), R (s, p.2), S (s, p.2)) ∈ Box5 := by
      intro s hs
      have bR1 := abs_le.mp ((hR1_prop.2.2.1 s hs p.2).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one p.2 hβ_nn)))
      have bS1 := abs_le.mp ((hS1_prop.2.2.1 s hs p.2).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one p.2 hβ_nn)))
      have bR2 := abs_le.mp ((hR2_prop.2.2.1 s hs p.2).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one p.2 hβ_nn)))
      have bS2 := abs_le.mp ((hS2_prop.2.2.1 s hs p.2).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one p.2 hβ_nn)))
      have bR := abs_le.mp ((hbnd_lim s hs p.2).1.trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one p.2 hβ_nn)))
      have bS := abs_le.mp ((hbnd_lim s hs p.2).2.trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one p.2 hβ_nn)))
      exact ⟨⟨⟨(hm₀_le p.2 hx).trans (hu1_prop.2.2.1 s hs p.2).1, (hu1_prop.2.2.1 s hs p.2).2⟩,
        bR1, bS1, bR2, bS2⟩,
        ⟨⟨(hm₀_le p.2 hx).trans (hu_prop.2.2.1 s hs p.2).1, (hu_prop.2.2.1 s hs p.2).2⟩,
        bR, bS, bR, bS⟩⟩
    have hbd_close : |uGradBdKernel a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (p.1, p.2),
        (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (p.1, p.2),
        (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (p.1, p.2)) -
        uGradBdKernel a (u (p.1, p.2), R (p.1, p.2), S (p.1, p.2))| < ε / 2 := by
      have hm := hmem_box5 p.1 ht
      have hr1 := hrate (n + 1) p.1 ht p.2
      have hr2 := hrate (n + 2) p.1 ht p.2
      have hdist : dist ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (p.1, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (p.1, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (p.1, p.2))
          (u (p.1, p.2), R (p.1, p.2), S (p.1, p.2)) < δ₃ := by
        simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
        refine ⟨?_, ?_, ?_⟩
        · rw [abs_sub_comm]; exact hr1.1.trans_lt (hstep_rate.trans_le (min_le_left _ _))
        · rw [abs_sub_comm]
          exact (hr2.2.1.trans hhalf_rate).trans_lt (hstep_rate.trans_le (min_le_left _ _))
        · rw [abs_sub_comm]
          exact (hr2.2.2.trans hhalf_rate).trans_lt (hstep_rate.trans_le (min_le_left _ _))
      have hm3_1 : ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (p.1, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (p.1, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (p.1, p.2)) ∈ Box3 :=
        ⟨hm.1.1, hm.1.2.2.2⟩
      have hm3_2 : (u (p.1, p.2), R (p.1, p.2), S (p.1, p.2)) ∈ Box3 :=
        ⟨hm.2.1, hm.2.2.2.2⟩
      simpa [Real.dist_eq] using huc3_spec _ hm3_1 _ hm3_2 hdist
    have hint_pt : ∀ s ∈ Set.Icc 0 T,
        |uGradIntKernel a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, p.2)) -
          uGradIntKernel a (u (s, p.2), R (s, p.2), S (s, p.2), R (s, p.2), S (s, p.2))| ≤
        ε / (2 * (T + 1)) := fun s hs ↦ by
      have hm := hmem_box5 s hs
      have hr1 := hrate (n + 1) s hs p.2
      have hr2 := hrate (n + 2) s hs p.2
      have hdist : dist ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, p.2))
          (u (s, p.2), R (s, p.2), S (s, p.2), R (s, p.2), S (s, p.2)) < δ₅ := by
        simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [abs_sub_comm]; exact hr1.1.trans_lt (hstep_rate.trans_le (min_le_right _ _))
        · rw [abs_sub_comm]; exact hr1.2.1.trans_lt (hstep_rate.trans_le (min_le_right _ _))
        · rw [abs_sub_comm]; exact hr1.2.2.trans_lt (hstep_rate.trans_le (min_le_right _ _))
        · rw [abs_sub_comm]
          exact (hr2.2.1.trans hhalf_rate).trans_lt (hstep_rate.trans_le (min_le_right _ _))
        · rw [abs_sub_comm]
          exact (hr2.2.2.trans hhalf_rate).trans_lt (hstep_rate.trans_le (min_le_right _ _))
      simpa [Real.dist_eq] using (huc5_spec _ hm.1 _ hm.2 hdist).le
    have hsub := Set.uIcc_subset_Icc ⟨le_rfl, hT_pos.le⟩ ht
    have hi_n2 : IntervalIntegrable (fun s ↦
        uGradIntKernel a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, p.2))) volume 0 p.1 := by
      have hc : ContinuousOn (fun s ↦
          ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, p.2),
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, p.2),
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, p.2),
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, p.2),
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, p.2))) (Set.Icc 0 T) :=
        (hu1_prop.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, mem_univ _⟩).prodMk
          ((hR1_prop.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, mem_univ _⟩).prodMk
            ((hS1_prop.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
              fun s hs ↦ ⟨hs, mem_univ _⟩).prodMk
              ((hR2_prop.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
                fun s hs ↦ ⟨hs, mem_univ _⟩).prodMk
                (hS2_prop.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
                  fun s hs ↦ ⟨hs, mem_univ _⟩))))
      exact ((continuousOn_uGradIntKernel a).comp hc
        fun s hs ↦ ⟨lt_of_lt_of_le hm₀_pos (hmem_box5 s hs).1.1.1, mem_univ _⟩).mono hsub
        |>.intervalIntegrable
    have hi_lim : IntervalIntegrable (fun s ↦
        uGradIntKernel a (u (s, p.2), R (s, p.2), S (s, p.2), R (s, p.2), S (s, p.2)))
        volume 0 p.1 := by
      have hc : ContinuousOn
          (fun s ↦ (u (s, p.2), R (s, p.2), S (s, p.2), R (s, p.2), S (s, p.2))) (Set.Icc 0 T) :=
        (hu_prop.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs ↦ ⟨hs, mem_univ _⟩).prodMk
          ((hR_c.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, mem_univ _⟩).prodMk
            ((hS_c.comp (continuousOn_id.prodMk continuousOn_const)
              fun s hs ↦ ⟨hs, mem_univ _⟩).prodMk
              ((hR_c.comp (continuousOn_id.prodMk continuousOn_const)
                fun s hs ↦ ⟨hs, mem_univ _⟩).prodMk
                (hS_c.comp (continuousOn_id.prodMk continuousOn_const)
                  fun s hs ↦ ⟨hs, mem_univ _⟩))))
      exact ((continuousOn_uGradIntKernel a).comp hc
        fun s hs ↦ ⟨lt_of_lt_of_le hm₀_pos (hmem_box5 s hs).2.1.1, mem_univ _⟩).mono hsub
        |>.intervalIntegrable
    have hint_close : |(∫ s in (0 : ℝ)..p.1,
        uGradIntKernel a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, p.2),
          (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, p.2))) -
        ∫ s in (0 : ℝ)..p.1,
          uGradIntKernel a (u (s, p.2), R (s, p.2), S (s, p.2), R (s, p.2), S (s, p.2))| <
        ε / 2 := by
      rw [← intervalIntegral.integral_sub hi_n2 hi_lim]
      have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (T + 1)))
        fun s hs ↦ by
          rw [Real.norm_eq_abs]; exact hint_pt s (hsub (Set.uIoc_subset_uIcc hs))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnrm
      calc |∫ s in (0 : ℝ)..p.1, _| ≤ ε / (2 * (T + 1)) * p.1 := hnrm
        _ ≤ ε / (2 * (T + 1)) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ < ε / (2 * (T + 1)) * (T + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [show T + 1 ≠ 0 by linarith]
    have hR2_eq : (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 =
        phiR T a F R₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 := by
      rw [picardIter_succ]
    have hS2_eq : (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 =
        phiS T a F S₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1
          (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 := by
      rw [picardIter_succ]
    dsimp only at hsp_n2
    rw [← hR2_eq, ← hS2_eq] at hsp_n2
    rw [Real.dist_eq, abs_sub_comm, hrew_n2, hsp_n2]
    have hdiff_eq :
        (deriv u₀ p.2 + uGradBdKernel a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (p.1, p.2),
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (p.1, p.2),
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (p.1, p.2)) -
          (R₀ p.2 - S₀ p.2) / (2 * u₀ p.2 ^ a) +
          ∫ s in (0 : ℝ)..p.1,
            uGradIntKernel a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, p.2),
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, p.2),
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, p.2),
              (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, p.2),
              (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, p.2))) -
        G_lim (p.1, p.2) =
        (uGradBdKernel a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (p.1, p.2),
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (p.1, p.2),
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (p.1, p.2)) -
          uGradBdKernel a (u (p.1, p.2), R (p.1, p.2), S (p.1, p.2))) +
        ((∫ s in (0 : ℝ)..p.1,
            uGradIntKernel a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, p.2),
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, p.2),
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, p.2),
              (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, p.2),
              (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, p.2))) -
          ∫ s in (0 : ℝ)..p.1,
            uGradIntKernel a (u (s, p.2), R (s, p.2), S (s, p.2), R (s, p.2), S (s, p.2))) := by
      dsimp [G_lim]; ring
    change |(_ - G_lim (p.1, p.2))| < ε
    rw [hdiff_eq]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hG_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, G_lim (t, x) = spaceDeriv u (t, x) := by
    intro t ht x
    let K' : ℝ := |x| + 1
    have hK' : 0 ≤ K' := by positivity
    have ht_unif_y : TendstoUniformlyOn
        (fun n : ℕ ↦ fun y : ℝ ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (t, y))
        (fun y : ℝ ↦ G_lim (t, y)) atTop (Set.Ioo (-K') K') := by
      have hK'_unif := htend_G K' hK'
      rw [Metric.tendstoUniformlyOn_iff] at hK'_unif ⊢
      intro ε hε
      filter_upwards [hK'_unif ε hε] with n hn y hy
      exact hn (t, y) ⟨ht, Ioo_subset_Icc_self hy⟩
    have hd_n : ∀ n : ℕ, ∀ y ∈ Set.Ioo (-K') K',
        HasDerivAt (fun z : ℝ ↦ (picardIter T a F u₀ R₀ S₀ n).1 (t, z))
          (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (t, y)) y := by
      intro n y _
      have h_it := h_inv T hT_T₀ n
      have hn_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp h_it.1
      exact ContDiffOn.hasDerivAt_spaceDeriv hn_prop.1 ht (x := y)
    have hpt_u : ∀ y ∈ Set.Ioo (-K') K',
        Tendsto (fun n : ℕ ↦ (picardIter T a F u₀ R₀ S₀ n).1 (t, y)) atTop (𝓝 (u (t, y))) := by
      intro y _
      rw [Metric.tendsto_atTop]
      intro ε hε
      have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2).mul_const (2 * A₁ + 4 * A₃)
      obtain ⟨N, hN⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hmono : 2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃) ≤
          2 * (1 / 2 : ℝ) ^ N * (2 * A₁ + 4 * A₃) := by gcongr
      exact (hrate n t ht y).1.trans_lt (hmono.trans_lt hN)
    have hx_mem : x ∈ Set.Ioo (-K') K' := by
      dsimp [K']; constructor <;> linarith [neg_abs_le x, le_abs_self x]
    have hd_u := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ht_unif_y
      (Eventually.of_forall hd_n) hpt_u hx_mem
    rw [spaceDeriv_def]
    exact hd_u.deriv.symm
  refine (htend_G K hK).congr_right fun p hp ↦ hG_eq p.1 hp.1 p.2

/-- Uniform convergence of spatial Jacobians `∂_x x_{±, n}(s; t, x)` to `∂_x x_±(s; t, x)` on
compact boxes `[0, T] × [0, T] × [-K, K]`. -/
theorem deriv_charCurve_picard_tendstoUniformlyOn {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ}
    {u₀ R₀ S₀ F : ℝ → ℝ}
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
    ∃ T_d > 0, ∀ T ∈ Set.Ioc 0 T_d, ∀ {sign : ℝ}, |sign| ≤ 1 → ∀ K ≥ 0,
      TendstoUniformlyOn
        (fun n : ℕ ↦ fun q : ℝ × ℝ × ℝ ↦
          deriv (fun y ↦ charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 q.1 q.2.1 y) q.2.2)
        (fun q : ℝ × ℝ × ℝ ↦
          deriv (fun y ↦ charCurve T a sign (picardLimitU T a F u₀ R₀ S₀) q.1 q.2.1 y) q.2.2)
        atTop (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.Icc (-K) K)) := by
  let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  obtain ⟨T₀, hT₀, h_inv⟩ := picardIter_in_set ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_f, hTf, h_lim⟩ := picard_limit_integral_eqs ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_c, hTc, h_cauchy⟩ := picardIter_cauchy_and_limit ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_u, hTu, h_ux⟩ := spaceDeriv_picardIter_tendstoUniformlyOn ha hα hαβ haαβ
    hA₀ hA₁ hA₃ hA₄ hB₁ hCF hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at h_inv h_lim h_cauchy h_ux
  refine ⟨min T₀ (min T_f (min T_c T_u)), lt_min hT₀ (lt_min hTf (lt_min hTc hTu)),
    fun T hT {sign} hsign K hK ↦ ?_⟩
  let u := picardLimitU T a F u₀ R₀ S₀
  have hT_pos : 0 < T := hT.1
  have hT_T₀ : T ∈ Set.Ioc 0 T₀ := ⟨hT_pos, hT.2.trans (min_le_left _ _)⟩
  have hT_Tf : T ∈ Set.Ioc 0 T_f :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hT_Tc : T ∈ Set.Ioc 0 T_c :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hT_Tu : T ∈ Set.Ioc 0 T_u :=
    ⟨hT_pos, hT.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨_, _, _, hu_inX⟩ := h_lim T hT_Tf
  obtain ⟨hrate, _, _, _, _, _, _, _⟩ := h_cauchy T hT_Tc
  have hu_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u).mp hu_inX
  have hu_grad : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-α) :=
    fun t ht x ↦ hu_inX.grad_alpha hA₂_pos.le hαβ ht x
  let K' : ℝ := K + A₁ ^ a * T
  have hK'_nn : 0 ≤ K' := by positivity
  have hchar_box : ∀ (v : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α)) →
      ∀ {σ t x : ℝ}, σ ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → x ∈ Set.Icc (-K) K →
        charCurve T a sign v σ t x ∈ Set.Icc (-K') K' := by
    intro v hv_cd hv_bnd hv_grad σ t x hσ ht hx
    have hex := abs_charCurve_sub_le ha hA₀ hA₂_pos.le hv_cd hv_bnd hv_grad hσ ht x (sign := sign)
    have hts : |t - σ| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hσ.2], by linarith [ht.2, hσ.1]⟩
    have hdiff : |charCurve T a sign v σ t x - x| ≤ A₁ ^ a * T := by
      calc |charCurve T a sign v σ t x - x| ≤ |sign| * A₁ ^ a * |t - σ| := hex
        _ ≤ 1 * A₁ ^ a * T := mul_le_mul
            (mul_le_mul_of_nonneg_right hsign (Real.rpow_nonneg hA₁.le a))
            hts (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hA₁.le a))
        _ = A₁ ^ a * T := by ring
    have hd_le := abs_le.mp hdiff
    exact ⟨by dsimp [K']; linarith [hx.1], by dsimp [K']; linarith [hx.2]⟩
  let m' : ℝ := A₀ * japaneseBracket K' ^ (-α)
  have hm'_pos : 0 < m' := mul_pos hA₀ (japaneseBracket_rpow_pos K' (-α))
  have hm'_le : ∀ y ∈ Set.Icc (-K') K', m' ≤ A₀ * japaneseBracket y ^ (-α) := by
    intro y hy
    have hjb_le : japaneseBracket y ≤ japaneseBracket K' := by
      rw [japaneseBracket_eq_sqrt, japaneseBracket_eq_sqrt]
      exact Real.sqrt_le_sqrt (by nlinarith [hy.1, hy.2])
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos y) hjb_le (neg_nonpos.mpr hα)) hA₀.le
  let B_g : ℝ := (A₂ / A₀ ^ a) * japaneseBracket K' ^ (a * α) + 1
  have hBg_pos : 0 < B_g := add_pos_of_nonneg_of_pos
    (mul_nonneg (div_nonneg hA₂_pos.le (Real.rpow_nonneg hA₀.le a))
      (japaneseBracket_rpow_nonneg K' (a * α)))
    zero_lt_one
  have hux_box : ∀ (v : ℝ × ℝ → ℝ),
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α)) →
      ∀ {σ y : ℝ}, σ ∈ Set.Icc 0 T → y ∈ Set.Icc (-K') K' →
        spaceDeriv v (σ, y) ∈ Set.Icc (-B_g) B_g := by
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
    have hjb_le : japaneseBracket y ≤ japaneseBracket K' := by
      rw [japaneseBracket_eq_sqrt, japaneseBracket_eq_sqrt]
      exact Real.sqrt_le_sqrt (by nlinarith [hy.1, hy.2])
    have habs : |spaceDeriv v (σ, y)| ≤ B_g := by
      calc |spaceDeriv v (σ, y)| ≤ (A₂ * japaneseBracket y ^ (-α)) /
              (A₀ ^ a * japaneseBracket y ^ (-a * α)) := hdiv
        _ = (A₂ / A₀ ^ a) * (japaneseBracket y ^ (-α) * japaneseBracket y ^ (a * α)) := by
            rw [show -a * α = -(a * α) by ring, Real.rpow_neg (japaneseBracket_pos y).le,
              Real.rpow_neg (japaneseBracket_pos y).le]
            field_simp
        _ ≤ (A₂ / A₀ ^ a) * (1 * japaneseBracket K' ^ (a * α)) := by
            gcongr
            · exact japaneseBracket_rpow_nonneg y (a * α)
            · exact japaneseBracket_rpow_neg_le_one y hα
            · exact (japaneseBracket_pos y).le
        _ ≤ B_g := by dsimp [B_g]; linarith
    exact abs_le.mp habs
  let M_int : ℝ := (a * A₂ / A₀) * T + 1
  have hMint_pos : 0 < M_int := by positivity
  have huc_exp : UniformContinuousOn Real.exp (Set.Icc (-M_int) M_int) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
  let BoxG : Set (ℝ × ℝ) := Set.Icc m' A₁ ×ˢ Set.Icc (-B_g) B_g
  have huc_G : UniformContinuousOn (fun z : ℝ × ℝ ↦ sign * a * z.1 ^ (a - 1) * z.2) BoxG :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (((continuousOn_const (c := sign * a)).mul ((continuous_fst.continuousOn).rpow_const
        (p := a - 1) fun z hz ↦
          Or.inl (lt_of_lt_of_le hm'_pos (Set.mem_Icc.mp (Set.mem_prod.mp hz).1).1).ne')).mul
        continuous_snd.continuousOn)
  have huc_ux : UniformContinuousOn (spaceDeriv u) (Set.Icc 0 T ×ˢ Set.Icc (-K') K') :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (((ContDiffOn.spaceDeriv_contDiffOn hu_prop.1 hT_pos (m := 0)).continuousOn).mono
        (prod_mono_right (subset_univ _)))
  let R_box : ℝ := K + 1 * A₁ ^ a * T
  have hR_nn : 0 ≤ R_box := by positivity
  let m_box : ℝ := A₀ * japaneseBracket R_box ^ (-α)
  let M_box : ℝ := max (m_box ^ (a - 1)) (A₁ ^ (a - 1))
  let C_c : ℝ := |sign| * a * M_box * T * Real.exp (|sign| * a * A₂ / A₀ * T)
  have hm_box_pos : 0 < m_box := mul_pos hA₀ (japaneseBracket_rpow_pos R_box (-α))
  have hM_nn : 0 ≤ M_box := le_trans (Real.rpow_nonneg hm_box_pos.le (a - 1)) (le_max_left _ _)
  have hCc_nn : 0 ≤ C_c := by positivity
  let M₀ : ℝ := 2 * A₁ + 4 * A₃
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hchar_pert : ∀ (n : ℕ) {σ t x : ℝ},
      σ ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → x ∈ Set.Icc (-K) K →
      |charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 σ t x -
          charCurve T a sign u σ t x| ≤ C_c * (2 * (1 / 2 : ℝ) ^ n * M₀) := by
    intro n σ t x hσ ht hx
    have hn_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ n).1
    have hn_grad : ∀ τ ∈ Set.Icc 0 T, ∀ y : ℝ,
        (picardIter T a F u₀ R₀ S₀ n).1 (τ, y) ^ a *
          |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (τ, y)| ≤
        A₂ * japaneseBracket y ^ (-α) :=
      fun τ hτ y ↦ (h_inv T hT_T₀ n).1.grad_alpha hA₂_pos.le hαβ hτ y
    have hR_le : |x| + |sign| * A₁ ^ a * T ≤ R_box := by
      have hx_le : |x| ≤ K := abs_le.mpr hx
      have hs_le : |sign| * A₁ ^ a * T ≤ 1 * A₁ ^ a * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsign (Real.rpow_nonneg hA₁.le a))
          hT_pos.le
      dsimp only [R_box]; linarith
    have hpert := dist_charCurve_le_of_pert ha hα hA₀ hA₂_pos.le
      hn_prop.1 hn_prop.2.2.1 hn_grad hu_prop.1 hu_prop.2.2.1 hu_grad hσ ht hR_le
      (fun τ hτ y _ ↦ by rw [abs_sub_comm]; exact (hrate n τ hτ y).1)
    have hst_le : |σ - t| ≤ T :=
      abs_le.mpr ⟨by linarith [hσ.1, ht.2], by linarith [hσ.2, ht.1]⟩
    have hexp_le : Real.exp (|sign| * a * A₂ / A₀ * |σ - t|) ≤
        Real.exp (|sign| * a * A₂ / A₀ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst_le (by positivity))
    have hpre_nn : 0 ≤ |sign| * a * M_box * (2 * (1 / 2 : ℝ) ^ n * M₀) := by positivity
    refine hpert.trans ?_
    calc |sign| * a * M_box * (2 * (1 / 2 : ℝ) ^ n * M₀) * |σ - t| *
            Real.exp (|sign| * a * A₂ / A₀ * |σ - t|)
        ≤ |sign| * a * M_box * (2 * (1 / 2 : ℝ) ^ n * M₀) * T *
            Real.exp (|sign| * a * A₂ / A₀ * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hst_le hpre_nn) hexp_le
            (Real.exp_pos _).le (mul_nonneg hpre_nn hT_pos.le)
      _ = C_c * (2 * (1 / 2 : ℝ) ^ n * M₀) := by dsimp only [C_c]; ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ_e, hδ_e, huc_e_spec⟩ := Metric.uniformContinuousOn_iff.mp huc_exp ε hε
  obtain ⟨δ_G, hδ_G, huc_G_spec⟩ := Metric.uniformContinuousOn_iff.mp huc_G
    (δ_e / (2 * (T + 1))) (by positivity)
  obtain ⟨δ_ux, hδ_ux, huc_ux_spec⟩ := Metric.uniformContinuousOn_iff.mp huc_ux
    (δ_G / 2) (half_pos hδ_G)
  have h_ux_unif := h_ux T hT_Tu K' hK'_nn
  rw [Metric.tendstoUniformlyOn_iff] at h_ux_unif
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (h_ux_unif (δ_G / 2) (half_pos hδ_G))
  let L_u : ℝ := A₃ + A₂ / A₀ ^ a
  have hLu_nn : 0 ≤ L_u := by positivity
  have hu_lip_x : ∀ σ ∈ Set.Icc 0 T, ∀ y₁ y₂ : ℝ, |u (σ, y₁) - u (σ, y₂)| ≤ L_u * |y₁ - y₂| := by
    intro σ hσ y₁ y₂
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ht0 : Tendsto (fun m : ℕ ↦ 4 * (1 / 2 : ℝ) ^ m * M₀) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 4).mul_const M₀
    obtain ⟨m, hm⟩ := ((tendsto_order.mp ht0).2 ε hε).exists
    have h1 : |u (σ, y₁) - (picardIter T a F u₀ R₀ S₀ m).1 (σ, y₁)| ≤
        2 * (1 / 2 : ℝ) ^ m * M₀ := by
      dsimp only [u]; exact (hrate m σ hσ y₁).1
    have h2 : |(picardIter T a F u₀ R₀ S₀ m).1 (σ, y₁) -
        (picardIter T a F u₀ R₀ S₀ m).1 (σ, y₂)| ≤ L_u * |y₁ - y₂| := by
      simpa [L_u, A₂] using (h_inv T hT_T₀ m).2.2.2.2 hσ hσ y₁ y₂
    have h3 : |(picardIter T a F u₀ R₀ S₀ m).1 (σ, y₂) - u (σ, y₂)| ≤
        2 * (1 / 2 : ℝ) ^ m * M₀ := by
      rw [abs_sub_comm]; dsimp only [u]; exact (hrate m σ hσ y₂).1
    calc |u (σ, y₁) - u (σ, y₂)|
        = |(u (σ, y₁) - (picardIter T a F u₀ R₀ S₀ m).1 (σ, y₁)) +
            ((picardIter T a F u₀ R₀ S₀ m).1 (σ, y₁) -
              (picardIter T a F u₀ R₀ S₀ m).1 (σ, y₂)) +
            ((picardIter T a F u₀ R₀ S₀ m).1 (σ, y₂) - u (σ, y₂))| := by ring_nf
      _ ≤ |u (σ, y₁) - (picardIter T a F u₀ R₀ S₀ m).1 (σ, y₁)| +
            |(picardIter T a F u₀ R₀ S₀ m).1 (σ, y₁) -
              (picardIter T a F u₀ R₀ S₀ m).1 (σ, y₂)| +
            |(picardIter T a F u₀ R₀ S₀ m).1 (σ, y₂) - u (σ, y₂)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 2 * (1 / 2 : ℝ) ^ m * M₀ + L_u * |y₁ - y₂| + 2 * (1 / 2 : ℝ) ^ m * M₀ :=
          add_le_add (add_le_add h1 h2) h3
      _ = L_u * |y₁ - y₂| + 4 * (1 / 2 : ℝ) ^ m * M₀ := by ring
      _ ≤ L_u * |y₁ - y₂| + ε := by linarith
  have hex_N₂ : ∃ N₂ : ℕ,
      (1 + L_u * C_c) * (2 * (1 / 2 : ℝ) ^ N₂ * M₀) < δ_G ∧
      C_c * (2 * (1 / 2 : ℝ) ^ N₂ * M₀) < δ_ux := by
    have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n * M₀) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 2).mul_const M₀
    have ht1 : Tendsto (fun n : ℕ ↦ (1 + L_u * C_c) * (2 * (1 / 2 : ℝ) ^ n * M₀)) atTop (𝓝 0) := by
      simpa using ht0.const_mul (1 + L_u * C_c)
    have ht2 : Tendsto (fun n : ℕ ↦ C_c * (2 * (1 / 2 : ℝ) ^ n * M₀)) atTop (𝓝 0) := by
      simpa using ht0.const_mul C_c
    obtain ⟨Na, hNa⟩ := ((tendsto_order.mp ht1).2 δ_G hδ_G).exists
    obtain ⟨Nb, hNb⟩ := ((tendsto_order.mp ht2).2 δ_ux hδ_ux).exists
    refine ⟨max Na Nb, ?_, ?_⟩
    · have hpow : (1 / 2 : ℝ) ^ max Na Nb ≤ (1 / 2 : ℝ) ^ Na :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
      have hm1 : 2 * (1 / 2 : ℝ) ^ max Na Nb * M₀ ≤ 2 * (1 / 2 : ℝ) ^ Na * M₀ := by gcongr
      exact (mul_le_mul_of_nonneg_left hm1 (by positivity)).trans_lt hNa
    · have hpow : (1 / 2 : ℝ) ^ max Na Nb ≤ (1 / 2 : ℝ) ^ Nb :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
      have hm1 : 2 * (1 / 2 : ℝ) ^ max Na Nb * M₀ ≤ 2 * (1 / 2 : ℝ) ^ Nb * M₀ := by gcongr
      exact (mul_le_mul_of_nonneg_left hm1 hCc_nn).trans_lt hNb
  obtain ⟨N₂, hN₂_1, hN₂_2⟩ := hex_N₂
  refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn q hq ↦ ?_⟩
  rcases hq with ⟨hs, ht, hx⟩
  have hn_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ n).1
  have hn_grad : ∀ τ ∈ Set.Icc 0 T, ∀ y : ℝ,
      (picardIter T a F u₀ R₀ S₀ n).1 (τ, y) ^ a *
        |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (τ, y)| ≤
      A₂ * japaneseBracket y ^ (-α) :=
    fun τ hτ y ↦ (h_inv T hT_T₀ n).1.grad_alpha hA₂_pos.le hαβ hτ y
  have hsub := Set.uIcc_subset_Icc ht hs
  have hint_bnd : ∀ (v : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α)) →
      (∫ σ in q.2.1..q.1,
        charVariationalCoeff a sign v σ (charCurve T a sign v σ q.2.1 q.2.2)) ∈
        Set.Icc (-M_int) M_int := by
    intro v hv_cd hv_bnd hv_grad
    have hch_c := continuousOn_charCurve ha hA₀ hA₂_pos.le hv_cd hv_bnd hv_grad (sign := sign)
    have hv_pos : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < v p := fun p hp ↦
      lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos p.2 (-α))) (hv_bnd p.1 hp.1 p.2).1
    have hcoeff_c : ContinuousOn (fun p : ℝ × ℝ ↦ charVariationalCoeff a sign v p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      (((continuousOn_const (c := sign * a)).mul
        (hv_cd.continuousOn.rpow_const (p := a - 1)
          fun p hp ↦ Or.inl (hv_pos p hp).ne')).mul
        ((ContDiffOn.spaceDeriv_contDiffOn hv_cd hT_pos (m := 0)).continuousOn)).congr
        fun p _ ↦ by simp [charVariationalCoeff_def]
    have hint_c : ContinuousOn
        (fun σ ↦ charVariationalCoeff a sign v σ (charCurve T a sign v σ q.2.1 q.2.2))
        (Set.Icc 0 T) :=
      hcoeff_c.comp (continuousOn_id.prodMk
        (hch_c.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun σ hσ ↦ ⟨hσ, ht, mem_univ _⟩)) fun σ hσ ↦ ⟨hσ, mem_univ _⟩
    have hpt : ∀ σ ∈ Set.uIoc q.2.1 q.1,
        ‖charVariationalCoeff a sign v σ (charCurve T a sign v σ q.2.1 q.2.2)‖ ≤
          a * A₂ / A₀ := fun σ hσ ↦ by
      have hσ_mem := hsub (Set.uIoc_subset_uIcc hσ)
      set y := charCurve T a sign v σ q.2.1 q.2.2
      have hpos : 0 < v (σ, y) := hv_pos (σ, y) ⟨hσ_mem, mem_univ y⟩
      have hpow_ne : v (σ, y) ^ a ≠ 0 := (Real.rpow_pos_of_pos hpos a).ne'
      have hv_lo : A₀ * japaneseBracket y ^ (-α) ≤ v (σ, y) := (hv_bnd σ hσ_mem y).1
      have h1_inv : 1 / v (σ, y) ≤ (1 / A₀) * japaneseBracket y ^ α := by
        rw [div_le_iff₀ hpos]
        have hc : japaneseBracket y ^ (-α) * japaneseBracket y ^ α = 1 := by
          rw [← Real.rpow_add (japaneseBracket_pos y), neg_add_cancel, Real.rpow_zero]
        calc 1 = ((1 / A₀) * japaneseBracket y ^ α) * (A₀ * japaneseBracket y ^ (-α)) := by
              have ha1 : (1 / A₀) * A₀ = 1 := one_div_mul_cancel hA₀.ne'
              calc (1 : ℝ) = ((1 / A₀) * A₀) *
                    (japaneseBracket y ^ (-α) * japaneseBracket y ^ α) := by
                    rw [ha1, hc, mul_one]
                _ = ((1 / A₀) * japaneseBracket y ^ α) * (A₀ * japaneseBracket y ^ (-α)) := by ring
          _ ≤ ((1 / A₀) * japaneseBracket y ^ α) * v (σ, y) :=
              mul_le_mul_of_nonneg_left hv_lo
                (mul_nonneg (one_div_nonneg.mpr hA₀.le) (japaneseBracket_rpow_nonneg y α))
      have hsub1 : v (σ, y) ^ (a - 1) = v (σ, y) ^ a / v (σ, y) := by
        rw [Real.rpow_sub hpos, Real.rpow_one]
      have hc_ab : japaneseBracket y ^ (-α) * japaneseBracket y ^ α = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos y), neg_add_cancel, Real.rpow_zero]
      rw [Real.norm_eq_abs, charVariationalCoeff_def, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg ha, abs_of_pos (Real.rpow_pos_of_pos hpos (a - 1)), hsub1]
      calc |sign| * a * (v (σ, y) ^ a / v (σ, y)) * |spaceDeriv v (σ, y)|
          = (|sign| * a * (1 / v (σ, y))) * (v (σ, y) ^ a * |spaceDeriv v (σ, y)|) := by ring
        _ ≤ (1 * a * ((1 / A₀) * japaneseBracket y ^ α)) * (A₂ * japaneseBracket y ^ (-α)) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_right hsign ha) h1_inv
                (one_div_nonneg.mpr hpos.le) (mul_nonneg zero_le_one ha))
              (hv_grad σ hσ_mem y)
              (mul_nonneg (Real.rpow_nonneg hpos.le a) (abs_nonneg _))
              (mul_nonneg (mul_nonneg zero_le_one ha)
                (mul_nonneg (one_div_nonneg.mpr hA₀.le) (japaneseBracket_rpow_nonneg y α)))
        _ = (a * A₂ / A₀) * (japaneseBracket y ^ (-α) * japaneseBracket y ^ α) := by ring
        _ = a * A₂ / A₀ := by rw [hc_ab, mul_one]
    have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs] at hnrm
    have hst_le : |q.1 - q.2.1| ≤ T :=
      abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    have habs : |∫ σ in q.2.1..q.1,
        charVariationalCoeff a sign v σ (charCurve T a sign v σ q.2.1 q.2.2)| ≤ M_int := by
      calc _ ≤ (a * A₂ / A₀) * |q.1 - q.2.1| := hnrm
        _ ≤ (a * A₂ / A₀) * T := mul_le_mul_of_nonneg_left hst_le (by positivity)
        _ ≤ M_int := by dsimp [M_int]; linarith
    exact abs_le.mp habs
  have hpt_G : ∀ σ ∈ Set.Icc 0 T,
      |charVariationalCoeff a sign (picardIter T a F u₀ R₀ S₀ n).1 σ
          (charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 σ q.2.1 q.2.2) -
        charVariationalCoeff a sign u σ (charCurve T a sign u σ q.2.1 q.2.2)| ≤
      δ_e / (2 * (T + 1)) := by
    intro σ hσ
    set yn := charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 σ q.2.1 q.2.2
    set y := charCurve T a sign u σ q.2.1 q.2.2
    have hyn_mem := hchar_box _ hn_prop.1 hn_prop.2.2.1 hn_grad hσ ht hx
    have hy_mem := hchar_box _ hu_prop.1 hu_prop.2.2.1 hu_grad hσ ht hx
    have hmem1 : ((picardIter T a F u₀ R₀ S₀ n).1 (σ, yn),
        spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (σ, yn)) ∈ BoxG :=
      ⟨⟨(hm'_le yn hyn_mem).trans (hn_prop.2.2.1 σ hσ yn).1, (hn_prop.2.2.1 σ hσ yn).2⟩,
        hux_box _ hn_prop.2.2.1 hn_grad hσ hyn_mem⟩
    have hmem2 : (u (σ, y), spaceDeriv u (σ, y)) ∈ BoxG :=
      ⟨⟨(hm'_le y hy_mem).trans (hu_prop.2.2.1 σ hσ y).1, (hu_prop.2.2.1 σ hσ y).2⟩,
        hux_box _ hu_prop.2.2.1 hu_grad hσ hy_mem⟩
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₂ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hn)
    have hrate_n : 2 * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N₂ * M₀ := by gcongr
    have hdist_u : dist ((picardIter T a F u₀ R₀ S₀ n).1 (σ, yn)) (u (σ, y)) < δ_G := by
      have du1 : |(picardIter T a F u₀ R₀ S₀ n).1 (σ, yn) - u (σ, yn)| ≤
          2 * (1 / 2 : ℝ) ^ n * M₀ := by
        rw [abs_sub_comm]; dsimp only [u]; exact (hrate n σ hσ yn).1
      have du2 : |u (σ, yn) - u (σ, y)| ≤ L_u * (C_c * (2 * (1 / 2 : ℝ) ^ n * M₀)) :=
        (hu_lip_x σ hσ yn y).trans
          (mul_le_mul_of_nonneg_left (hchar_pert n hσ ht hx) hLu_nn)
      rw [Real.dist_eq]
      calc |(picardIter T a F u₀ R₀ S₀ n).1 (σ, yn) - u (σ, y)|
          = |((picardIter T a F u₀ R₀ S₀ n).1 (σ, yn) - u (σ, yn)) +
              (u (σ, yn) - u (σ, y))| := by ring_nf
        _ ≤ |(picardIter T a F u₀ R₀ S₀ n).1 (σ, yn) - u (σ, yn)| +
              |u (σ, yn) - u (σ, y)| := abs_add_le _ _
        _ ≤ 2 * (1 / 2 : ℝ) ^ n * M₀ + L_u * (C_c * (2 * (1 / 2 : ℝ) ^ n * M₀)) :=
              add_le_add du1 du2
        _ = (1 + L_u * C_c) * (2 * (1 / 2 : ℝ) ^ n * M₀) := by ring
        _ ≤ (1 + L_u * C_c) * (2 * (1 / 2 : ℝ) ^ N₂ * M₀) :=
              mul_le_mul_of_nonneg_left hrate_n (by positivity)
        _ < δ_G := hN₂_1
    have hdist_ux : dist (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (σ, yn))
        (spaceDeriv u (σ, y)) < δ_G := by
      have d1 : dist (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (σ, yn))
          (spaceDeriv u (σ, yn)) < δ_G / 2 := by
        rw [dist_comm]; dsimp only [u]
        exact hN₁ n (le_trans (le_max_left _ _) hn) (σ, yn) ⟨hσ, hyn_mem⟩
      have d2 : dist (spaceDeriv u (σ, yn)) (spaceDeriv u (σ, y)) < δ_G / 2 := by
        apply huc_ux_spec (σ, yn) ⟨hσ, hyn_mem⟩ (σ, y) ⟨hσ, hy_mem⟩
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact (hchar_pert n hσ ht hx).trans_lt
          ((mul_le_mul_of_nonneg_left hrate_n hCc_nn).trans_lt hN₂_2)
      exact (dist_triangle _ _ _).trans_lt (by linarith)
    have hdist_pair : dist ((picardIter T a F u₀ R₀ S₀ n).1 (σ, yn),
        spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (σ, yn))
        (u (σ, y), spaceDeriv u (σ, y)) < δ_G := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdist_u, hdist_ux⟩
    have hres := (huc_G_spec _ hmem1 _ hmem2 hdist_pair).le
    rw [charVariationalCoeff_def, charVariationalCoeff_def]
    exact (Real.dist_eq _ _).symm.trans_le hres
  have hi_n : IntervalIntegrable
      (fun σ ↦ charVariationalCoeff a sign (picardIter T a F u₀ R₀ S₀ n).1 σ
        (charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 σ q.2.1 q.2.2))
      volume q.2.1 q.1 := by
    have hch_c := continuousOn_charCurve ha hA₀ hA₂_pos.le hn_prop.1 hn_prop.2.2.1 hn_grad
      (sign := sign)
    have hv_pos : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < (picardIter T a F u₀ R₀ S₀ n).1 p :=
      fun p hp ↦ lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos p.2 (-α)))
        (hn_prop.2.2.1 p.1 hp.1 p.2).1
    have hcoeff_c : ContinuousOn
        (fun p : ℝ × ℝ ↦ charVariationalCoeff a sign (picardIter T a F u₀ R₀ S₀ n).1 p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      (((continuousOn_const (c := sign * a)).mul
        ((hn_prop.1.continuousOn).rpow_const (p := a - 1)
          fun p hp ↦ Or.inl (hv_pos p hp).ne')).mul
        ((ContDiffOn.spaceDeriv_contDiffOn hn_prop.1 hT_pos (m := 0)).continuousOn)).congr
        fun p _ ↦ by simp [charVariationalCoeff_def]
    exact (hcoeff_c.comp (continuousOn_id.prodMk
      (hch_c.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun σ hσ ↦ ⟨hσ, ht, mem_univ _⟩)) fun σ hσ ↦ ⟨hσ, mem_univ _⟩).mono hsub
      |>.intervalIntegrable
  have hi_u : IntervalIntegrable
      (fun σ ↦ charVariationalCoeff a sign u σ (charCurve T a sign u σ q.2.1 q.2.2))
      volume q.2.1 q.1 := by
    have hch_c := continuousOn_charCurve ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1 hu_grad
      (sign := sign)
    have hv_pos : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p := fun p hp ↦
      lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos p.2 (-α)))
        (hu_prop.2.2.1 p.1 hp.1 p.2).1
    have hcoeff_c : ContinuousOn (fun p : ℝ × ℝ ↦ charVariationalCoeff a sign u p.1 p.2)
        (Set.Icc 0 T ×ˢ Set.univ) :=
      (((continuousOn_const (c := sign * a)).mul
        (hu_prop.1.continuousOn.rpow_const (p := a - 1)
          fun p hp ↦ Or.inl (hv_pos p hp).ne')).mul
        ((ContDiffOn.spaceDeriv_contDiffOn hu_prop.1 hT_pos (m := 0)).continuousOn)).congr
        fun p _ ↦ by simp [charVariationalCoeff_def]
    exact (hcoeff_c.comp (continuousOn_id.prodMk
      (hch_c.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun σ hσ ↦ ⟨hσ, ht, mem_univ _⟩)) fun σ hσ ↦ ⟨hσ, mem_univ _⟩).mono hsub
      |>.intervalIntegrable
  have hint_close : dist
      (∫ σ in q.2.1..q.1, charVariationalCoeff a sign (picardIter T a F u₀ R₀ S₀ n).1 σ
        (charCurve T a sign (picardIter T a F u₀ R₀ S₀ n).1 σ q.2.1 q.2.2))
      (∫ σ in q.2.1..q.1, charVariationalCoeff a sign u σ (charCurve T a sign u σ q.2.1 q.2.2)) <
      δ_e := by
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_n hi_u]
    have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ_e / (2 * (T + 1)))
      fun σ hσ ↦ by
        rw [Real.norm_eq_abs]; exact hpt_G σ (hsub (Set.uIoc_subset_uIcc hσ))
    rw [Real.norm_eq_abs] at hnrm
    have hst_le : |q.1 - q.2.1| ≤ T :=
      abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    calc |∫ σ in q.2.1..q.1, _| ≤ δ_e / (2 * (T + 1)) * |q.1 - q.2.1| := hnrm
      _ ≤ δ_e / (2 * (T + 1)) * T := mul_le_mul_of_nonneg_left hst_le (by positivity)
      _ < δ_e / (2 * (T + 1)) * (T + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = δ_e / 2 := by field_simp [show T + 1 ≠ 0 by linarith]
      _ < δ_e := half_lt_self hδ_e
  rw [deriv_charCurve_space_eq_exp hT_pos ha hA₀ hA₂_pos.le hu_prop.1 hu_prop.2.2.1
      hu_grad hs ht q.2.2,
    deriv_charCurve_space_eq_exp hT_pos ha hA₀ hA₂_pos.le hn_prop.1 hn_prop.2.2.1
      hn_grad hs ht q.2.2]
  exact huc_e_spec _ (hint_bnd u hu_prop.1 hu_prop.2.2.1 hu_grad)
    _ (hint_bnd _ hn_prop.1 hn_prop.2.2.1 hn_grad) (dist_comm (α := ℝ) _ _ ▸ hint_close)

/-- Algebraic kernel for the first linearized spatial-derivative source `linSource1`
in `\eqref{V-eq}`. -/
noncomputable def ls1Kernel (a : ℝ) (F : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (-a / (2 * z.1 ^ 2)) * (z.2.2.1 ^ 2 - z.2.2.1 * z.2.2.2.1) * z.2.1 +
    ((deriv F z.1 * z.1 ^ a - a * F z.1 * z.1 ^ (a - 1)) / (2 * z.1 ^ (2 * a))) *
      z.2.1 * (z.2.2.1 - z.2.2.2.1) +
    ((a / (2 * z.1)) * (2 * z.2.2.1 - z.2.2.2.1) + F z.1 / (2 * z.1 ^ a)) * z.2.2.2.2.1 +
    ((-a / (2 * z.1)) * z.2.2.1 - F z.1 / (2 * z.1 ^ a)) * z.2.2.2.2.2

/-- Algebraic kernel for the second linearized spatial-derivative source `linSource2`
in `\eqref{W-eq}`. -/
noncomputable def ls2Kernel (a : ℝ) (F : ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (-a / (2 * z.1 ^ 2)) * (z.2.2.2.1 ^ 2 - z.2.2.1 * z.2.2.2.1) * z.2.1 +
    ((deriv F z.1 * z.1 ^ a - a * F z.1 * z.1 ^ (a - 1)) / (2 * z.1 ^ (2 * a))) *
      z.2.1 * (z.2.2.1 - z.2.2.2.1) +
    ((-a / (2 * z.1)) * z.2.2.2.1 + F z.1 / (2 * z.1 ^ a)) * z.2.2.2.2.1 +
    ((a / (2 * z.1)) * (2 * z.2.2.2.1 - z.2.2.1) - F z.1 / (2 * z.1 ^ a)) * z.2.2.2.2.2

lemma linSource1_eq_ls1Kernel (a : ℝ) (F : ℝ → ℝ) (u R S V W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    linSource1 a F u R S V W p =
      ls1Kernel a F (u p, spaceDeriv u p, R p, S p, V p, W p) := by
  rw [linSource1_def, ls1Kernel]; ring

lemma linSource2_eq_ls2Kernel (a : ℝ) (F : ℝ → ℝ) (u R S V W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    linSource2 a F u R S V W p =
      ls2Kernel a F (u p, spaceDeriv u p, R p, S p, V p, W p) := by
  rw [linSource2_def, ls2Kernel]; ring

lemma continuousOn_lsKernel {a : ℝ} {F : ℝ → ℝ} (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0)) :
    ContinuousOn (ls1Kernel a F) (Set.Ioi 0 ×ˢ Set.univ) ∧
      ContinuousOn (ls2Kernel a F) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hv : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    continuousOn_fst
  have hvx : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hR : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hS : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
  have hV : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2.2.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousOn
  have hW : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2.2.2) (Set.Ioi 0 ×ˢ Set.univ) :=
    (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousOn
  have hF_c : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ F z.1) (Set.Ioi 0 ×ˢ Set.univ) :=
    hF_cd.continuousOn.comp hv fun _ hz ↦ hz.1
  have hdF_c : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ deriv F z.1)
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (hF_cd.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp hv fun _ hz ↦ hz.1
  have hva : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.1 ^ a) (Set.Ioi 0 ×ˢ Set.univ) :=
    hv.rpow_const fun _ hz ↦ Or.inl hz.1.ne'
  have h2_c : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      ((deriv F z.1 * z.1 ^ a - a * F z.1 * z.1 ^ (a - 1)) / (2 * z.1 ^ (2 * a))) *
        z.2.1 * (z.2.2.1 - z.2.2.2.1)) (Set.Ioi 0 ×ˢ Set.univ) :=
    ((((hdF_c.mul hva).sub ((continuousOn_const.mul hF_c).mul
        (hv.rpow_const fun _ hz ↦ Or.inl hz.1.ne'))).div
      (continuousOn_const.mul (hv.rpow_const fun _ hz ↦ Or.inl hz.1.ne'))
      fun _ hz ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hz.1 (2 * a)).ne').mul hvx).mul
      (hR.sub hS)
  have hL_coeff : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ F z.1 / (2 * z.1 ^ a))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    hF_c.div (continuousOn_const.mul hva)
      fun _ hz ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos hz.1 a).ne'
  refine ⟨?_, ?_⟩
  · have h1 := (((continuousOn_const (c := -a)).div (continuousOn_const.mul (hv.pow 2))
        fun _ hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hz.1.ne')).mul
        ((hR.pow 2).sub (hR.mul hS))).mul hvx
    have h3 := ((((continuousOn_const (c := a)).div (continuousOn_const.mul hv)
        fun _ hz ↦ mul_ne_zero two_ne_zero hz.1.ne').mul
        (((continuousOn_const (c := (2 : ℝ))).mul hR).sub hS)).add hL_coeff).mul hV
    have h4 := ((((continuousOn_const (c := -a)).div (continuousOn_const.mul hv)
        fun _ hz ↦ mul_ne_zero two_ne_zero hz.1.ne').mul hR).sub hL_coeff).mul hW
    exact (((h1.add h2_c).add h3).add h4).congr fun _ _ ↦ rfl
  · have h1 := (((continuousOn_const (c := -a)).div (continuousOn_const.mul (hv.pow 2))
        fun _ hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hz.1.ne')).mul
        ((hS.pow 2).sub (hR.mul hS))).mul hvx
    have h3 := ((((continuousOn_const (c := -a)).div (continuousOn_const.mul hv)
        fun _ hz ↦ mul_ne_zero two_ne_zero hz.1.ne').mul hS).add hL_coeff).mul hV
    have h4 := ((((continuousOn_const (c := a)).div (continuousOn_const.mul hv)
        fun _ hz ↦ mul_ne_zero two_ne_zero hz.1.ne').mul
        (((continuousOn_const (c := (2 : ℝ))).mul hS).sub hR)).sub hL_coeff).mul hW
    exact (((h1.add h2_c).add h3).add h4).congr fun _ _ ↦ rfl

/-- One-step `(1 / 4)`-contraction of the linearized gradient operators `(psiV, psiW)` along
Picard iterates on nested spatial slabs `[-K_lo, K_lo] ⊆ [-K_hi, K_hi]`. -/
theorem psiVW_picard_step2 {T a α β A₀ A₁ A₃ A₄ B₁ CF K_lo K_hi : ℝ}
    {u₀ R₀ S₀ F : ℝ → ℝ} {V W : ℝ × ℝ → ℝ}
    (hT_pos : 0 < T) (ha : 0 ≤ a) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hA₃ : 0 < A₃) (hB₁ : 0 ≤ B₁) (hCF : 0 < CF)
    (hK_hi : K_hi = K_lo + A₁ ^ a * T)
    (hT_log : a * chosenA2 a A₀ A₃ B₁ / A₀ * T ≤ Real.log 2)
    (hT_con : 4 * (2 * a * A₃ / A₀ + CF) * T ≤ 1 / 8)
    (h_inv : ∀ n : ℕ,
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
    (hV_c : ContinuousOn V (Set.Icc 0 T ×ˢ Set.univ))
    (hW_c : ContinuousOn W (Set.Icc 0 T ×ˢ Set.univ))
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    (hF_bnd : ∀ θ ∈ Set.Ioc 0 A₁, |F θ| ≤ CF * θ ^ a ∧ |deriv F θ| ≤ CF * θ ^ (a - 1))
    {n : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (hVW_close : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (-K_hi) K_hi,
      |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1 (s, y) - V (s, y)| ≤ E ∧
      |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2 (s, y) - W (s, y)| ≤ E)
    (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.Icc (-K_lo) K_lo) :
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
      (1 / 4 : ℝ) * E := by
  let A₂ : ℝ := chosenA2 a A₀ A₃ B₁
  let A₅ : ℝ := chosenA5 a A₀ A₁ A₃ A₄ CF
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  let C_con : ℝ := 2 * a * A₃ / A₀ + CF
  have hCcon_nn : 0 ≤ C_con := by positivity
  have hchar_step : ∀ (v : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 1 v (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, A₀ * japaneseBracket x ^ (-α) ≤ v (t, x) ∧ v (t, x) ≤ A₁) →
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        v (t, x) ^ a * |spaceDeriv v (t, x)| ≤ A₂ * japaneseBracket x ^ (-α)) →
      ∀ {sign s t x : ℝ}, |sign| ≤ 1 →
        s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → x ∈ Set.Icc (-K_lo) K_lo →
        charCurve T a sign v s t x ∈ Set.Icc (-K_hi) K_hi := by
    intro v hv_cd hv_bnd hv_grad sign s t x hsign hs ht hx
    have hex := abs_charCurve_sub_le ha hA₀ hA₂_pos.le hv_cd hv_bnd hv_grad hs ht x (sign := sign)
    have hts : |t - s| ≤ T := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have hdiff : |charCurve T a sign v s t x - x| ≤ A₁ ^ a * T := by
      calc |charCurve T a sign v s t x - x| ≤ |sign| * A₁ ^ a * |t - s| := hex
        _ ≤ 1 * A₁ ^ a * T := mul_le_mul
            (mul_le_mul_of_nonneg_right hsign (Real.rpow_nonneg hA₁.le a))
            hts (abs_nonneg _) (mul_nonneg zero_le_one (Real.rpow_nonneg hA₁.le a))
        _ = A₁ ^ a * T := by ring
    have hd_le := abs_le.mp hdiff
    rw [hK_hi]
    exact ⟨by linarith [hx.1, hd_le.1], by linarith [hx.2, hd_le.2]⟩
  rcases hp with ⟨ht, hx⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hsub := Set.uIcc_subset_Icc h0_mem ht
  have hn_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv n).1
  have hRn_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp (h_inv n).2.1
  have hSn_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp (h_inv n).2.2.1
  have hn_grad : ∀ τ ∈ Set.Icc 0 T, ∀ y : ℝ,
      (picardIter T a F u₀ R₀ S₀ n).1 (τ, y) ^ a *
        |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (τ, y)| ≤
      A₂ * japaneseBracket y ^ (-α) :=
    fun τ hτ y ↦ (h_inv n).1.grad_alpha hA₂_pos.le hαβ hτ y
  have hRx_c := (ContDiffOn.spaceDeriv_contDiffOn hRn_prop.1 hT_pos (m := 0)).continuousOn
  have hSx_c := (ContDiffOn.spaceDeriv_contDiffOn hSn_prop.1 hT_pos (m := 0)).continuousOn
  obtain ⟨hL1_n, hL2_n⟩ := continuousOn_linSource hT_pos hA₀ hn_prop.1 hn_prop.2.2.1
    hRn_prop.1.continuousOn hSn_prop.1.continuousOn hRx_c hSx_c hF_cd
  obtain ⟨hL1_v, hL2_v⟩ := continuousOn_linSource hT_pos hA₀ hn_prop.1 hn_prop.2.2.1
    hRn_prop.1.continuousOn hSn_prop.1.continuousOn hV_c hW_c hF_cd
  have hls_unw : ∀ {s y : ℝ}, s ∈ Set.Icc 0 T → y ∈ Set.Icc (-K_hi) K_hi →
      |linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
          (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1)
          (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2) (s, y) -
        linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
          V W (s, y)| ≤ 2 * C_con * E ∧
      |linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
          (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1)
          (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2) (s, y) -
        linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
          V W (s, y)| ≤ 2 * C_con * E := by
    intro s y hs hy
    set v := (picardIter T a F u₀ R₀ S₀ n).1
    set Rb := (picardIter T a F u₀ R₀ S₀ n).2.1
    set Sb := (picardIter T a F u₀ R₀ S₀ n).2.2
    have hjb_a_nn : 0 ≤ japaneseBracket y ^ α := (japaneseBracket_rpow_pos y α).le
    have hv_lo : A₀ * japaneseBracket y ^ (-α) ≤ v (s, y) := (hn_prop.2.2.1 s hs y).1
    have hv_hi : v (s, y) ≤ A₁ := (hn_prop.2.2.1 s hs y).2
    have hv_pos : 0 < v (s, y) :=
      lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos y (-α))) hv_lo
    have hF_pt := hF_bnd (v (s, y)) ⟨hv_pos, hv_hi⟩
    have hpow_ne : v (s, y) ^ a ≠ 0 := (Real.rpow_pos_of_pos hv_pos a).ne'
    have h1_inv : 1 / v (s, y) ≤ (1 / A₀) * japaneseBracket y ^ α := by
      rw [div_le_iff₀ hv_pos]
      have hc : japaneseBracket y ^ (-α) * japaneseBracket y ^ α = 1 := by
        rw [← Real.rpow_add (japaneseBracket_pos y), neg_add_cancel, Real.rpow_zero]
      calc 1 = ((1 / A₀) * japaneseBracket y ^ α) * (A₀ * japaneseBracket y ^ (-α)) := by
            have ha1 : (1 / A₀) * A₀ = 1 := one_div_mul_cancel hA₀.ne'
            calc (1 : ℝ) = ((1 / A₀) * A₀) *
                (japaneseBracket y ^ (-α) * japaneseBracket y ^ α) := by
                  rw [ha1, hc, mul_one]
              _ = ((1 / A₀) * japaneseBracket y ^ α) * (A₀ * japaneseBracket y ^ (-α)) := by ring
        _ ≤ ((1 / A₀) * japaneseBracket y ^ α) * v (s, y) :=
            mul_le_mul_of_nonneg_left hv_lo (by positivity)
    have hjb_ab : japaneseBracket y ^ α * japaneseBracket y ^ (-β) ≤ 1 := by
      rw [← Real.rpow_add (japaneseBracket_pos y)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket y) (by linarith)
    have hL_b : |F (v (s, y)) / (2 * v (s, y) ^ a)| ≤ CF / 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * v (s, y) ^ a)]
      calc |F (v (s, y))| / (2 * v (s, y) ^ a)
          ≤ (CF * v (s, y) ^ a) / (2 * v (s, y) ^ a) := by gcongr; exact hF_pt.1
        _ = CF / 2 := by field_simp [hpow_ne]
    have hRv : |(a / (2 * v (s, y))) * Rb (s, y)| ≤ a * A₃ / (2 * A₀) := by
      rw [abs_mul, abs_div, abs_of_nonneg ha, abs_of_pos (by positivity : 0 < 2 * v (s, y))]
      calc (a / (2 * v (s, y))) * |Rb (s, y)|
          = (a / 2) * (1 / v (s, y)) * |Rb (s, y)| := by ring
        _ ≤ (a / 2) * ((1 / A₀) * japaneseBracket y ^ α) * (A₃ * japaneseBracket y ^ (-β)) := by
            gcongr; exact hRn_prop.2.2.1 s hs y
        _ = (a * A₃ / (2 * A₀)) * (japaneseBracket y ^ α * japaneseBracket y ^ (-β)) := by ring
        _ ≤ (a * A₃ / (2 * A₀)) * 1 := mul_le_mul_of_nonneg_left hjb_ab (by positivity)
        _ = a * A₃ / (2 * A₀) := mul_one _
    have hSv : |(a / (2 * v (s, y))) * Sb (s, y)| ≤ a * A₃ / (2 * A₀) := by
      rw [abs_mul, abs_div, abs_of_nonneg ha, abs_of_pos (by positivity : 0 < 2 * v (s, y))]
      calc (a / (2 * v (s, y))) * |Sb (s, y)|
          = (a / 2) * (1 / v (s, y)) * |Sb (s, y)| := by ring
        _ ≤ (a / 2) * ((1 / A₀) * japaneseBracket y ^ α) * (A₃ * japaneseBracket y ^ (-β)) := by
            gcongr; exact hSn_prop.2.2.1 s hs y
        _ = (a * A₃ / (2 * A₀)) * (japaneseBracket y ^ α * japaneseBracket y ^ (-β)) := by ring
        _ ≤ (a * A₃ / (2 * A₀)) * 1 := mul_le_mul_of_nonneg_left hjb_ab (by positivity)
        _ = a * A₃ / (2 * A₀) := mul_one _
    set X : ℝ := a * A₃ / (2 * A₀)
    have hX_nn : 0 ≤ X := by dsimp [X]; positivity
    have hCc_eq : C_con = 4 * X + CF := by dsimp [C_con, X]; ring
    have hc1R : |(a / (2 * v (s, y))) * (2 * Rb (s, y) - Sb (s, y)) +
        F (v (s, y)) / (2 * v (s, y) ^ a)| ≤ C_con := by
      have h1 : |(a / (2 * v (s, y))) * (2 * Rb (s, y) - Sb (s, y))| ≤ 3 * X := by
        have heq : (a / (2 * v (s, y))) * (2 * Rb (s, y) - Sb (s, y)) =
            2 * ((a / (2 * v (s, y))) * Rb (s, y)) - (a / (2 * v (s, y))) * Sb (s, y) := by ring
        rw [heq]
        calc _ ≤ |2 * ((a / (2 * v (s, y))) * Rb (s, y))| +
                |(a / (2 * v (s, y))) * Sb (s, y)| := abs_sub _ _
          _ = 2 * |(a / (2 * v (s, y))) * Rb (s, y)| +
                |(a / (2 * v (s, y))) * Sb (s, y)| := by rw [abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * X + X := by linarith [hRv, hSv]
          _ = 3 * X := by ring
      exact (abs_add_le _ _).trans (by rw [hCc_eq]; linarith [h1, hL_b])
    have hc1S : |(-a / (2 * v (s, y))) * Rb (s, y) -
        F (v (s, y)) / (2 * v (s, y) ^ a)| ≤ C_con := by
      have hneg : |(-a / (2 * v (s, y))) * Rb (s, y)| =
          |(a / (2 * v (s, y))) * Rb (s, y)| := by rw [neg_div, neg_mul, abs_neg]
      exact (abs_sub _ _).trans (by rw [hCc_eq]; linarith [hneg, hRv, hL_b, hX_nn])
    have hc2R : |(-a / (2 * v (s, y))) * Sb (s, y) +
        F (v (s, y)) / (2 * v (s, y) ^ a)| ≤ C_con := by
      have hneg : |(-a / (2 * v (s, y))) * Sb (s, y)| =
          |(a / (2 * v (s, y))) * Sb (s, y)| := by rw [neg_div, neg_mul, abs_neg]
      exact (abs_add_le _ _).trans (by rw [hCc_eq]; linarith [hneg, hSv, hL_b, hX_nn])
    have hc2S : |(a / (2 * v (s, y))) * (2 * Sb (s, y) - Rb (s, y)) -
        F (v (s, y)) / (2 * v (s, y) ^ a)| ≤ C_con := by
      have h1 : |(a / (2 * v (s, y))) * (2 * Sb (s, y) - Rb (s, y))| ≤ 3 * X := by
        have heq : (a / (2 * v (s, y))) * (2 * Sb (s, y) - Rb (s, y)) =
            2 * ((a / (2 * v (s, y))) * Sb (s, y)) - (a / (2 * v (s, y))) * Rb (s, y) := by ring
        rw [heq]
        calc _ ≤ |2 * ((a / (2 * v (s, y))) * Sb (s, y))| +
                |(a / (2 * v (s, y))) * Rb (s, y)| := abs_sub _ _
          _ = 2 * |(a / (2 * v (s, y))) * Sb (s, y)| +
                |(a / (2 * v (s, y))) * Rb (s, y)| := by rw [abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * X + X := by linarith [hSv, hRv]
          _ = 3 * X := by ring
      exact (abs_sub _ _).trans (by rw [hCc_eq]; linarith [h1, hL_b])
    refine ⟨?_, ?_⟩
    · have hrew : linSource1 a F v Rb Sb (spaceDeriv Rb) (spaceDeriv Sb) (s, y) -
          linSource1 a F v Rb Sb V W (s, y) =
          ((a / (2 * v (s, y))) * (2 * Rb (s, y) - Sb (s, y)) +
            F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Rb (s, y) - V (s, y)) +
          ((-a / (2 * v (s, y))) * Rb (s, y) -
            F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Sb (s, y) - W (s, y)) := by
        rw [linSource1_def, linSource1_def]; ring
      rw [hrew]
      calc _ ≤ |((a / (2 * v (s, y))) * (2 * Rb (s, y) - Sb (s, y)) +
              F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Rb (s, y) - V (s, y))| +
            |((-a / (2 * v (s, y))) * Rb (s, y) -
              F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Sb (s, y) - W (s, y))| :=
            abs_add_le _ _
        _ = |((a / (2 * v (s, y))) * (2 * Rb (s, y) - Sb (s, y)) +
              F (v (s, y)) / (2 * v (s, y) ^ a))| * |spaceDeriv Rb (s, y) - V (s, y)| +
            |((-a / (2 * v (s, y))) * Rb (s, y) -
              F (v (s, y)) / (2 * v (s, y) ^ a))| * |spaceDeriv Sb (s, y) - W (s, y)| := by
            rw [abs_mul, abs_mul]
        _ ≤ C_con * E + C_con * E := add_le_add
            (mul_le_mul hc1R (hVW_close s hs y hy).1 (abs_nonneg _) hCcon_nn)
            (mul_le_mul hc1S (hVW_close s hs y hy).2 (abs_nonneg _) hCcon_nn)
        _ = 2 * C_con * E := by ring
    · have hrew : linSource2 a F v Rb Sb (spaceDeriv Rb) (spaceDeriv Sb) (s, y) -
          linSource2 a F v Rb Sb V W (s, y) =
          ((-a / (2 * v (s, y))) * Sb (s, y) +
            F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Rb (s, y) - V (s, y)) +
          ((a / (2 * v (s, y))) * (2 * Sb (s, y) - Rb (s, y)) -
            F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Sb (s, y) - W (s, y)) := by
        rw [linSource2_def, linSource2_def]; ring
      rw [hrew]
      calc _ ≤ |((-a / (2 * v (s, y))) * Sb (s, y) +
              F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Rb (s, y) - V (s, y))| +
            |((a / (2 * v (s, y))) * (2 * Sb (s, y) - Rb (s, y)) -
              F (v (s, y)) / (2 * v (s, y) ^ a)) * (spaceDeriv Sb (s, y) - W (s, y))| :=
            abs_add_le _ _
        _ = |((-a / (2 * v (s, y))) * Sb (s, y) +
              F (v (s, y)) / (2 * v (s, y) ^ a))| * |spaceDeriv Rb (s, y) - V (s, y)| +
            |((a / (2 * v (s, y))) * (2 * Sb (s, y) - Rb (s, y)) -
              F (v (s, y)) / (2 * v (s, y) ^ a))| * |spaceDeriv Sb (s, y) - W (s, y)| := by
            rw [abs_mul, abs_mul]
        _ ≤ C_con * E + C_con * E := add_le_add
            (mul_le_mul hc2R (hVW_close s hs y hy).1 (abs_nonneg _) hCcon_nn)
            (mul_le_mul hc2S (hVW_close s hs y hy).2 (abs_nonneg _) hCcon_nn)
        _ = 2 * C_con * E := by ring
  refine ⟨?_, ?_⟩
  · have hch := continuousOn_charCurve ha hA₀ hA₂_pos.le hn_prop.1 hn_prop.2.2.1 hn_grad
      (sign := -1)
    have hdch := continuousOn_deriv_charCurve_space hT_pos ha hA₀ hA₂_pos.le
      hn_prop.1 hn_prop.2.2.1 hn_grad (sign := -1)
    have hi1 : IntervalIntegrable (fun s ↦
        linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
          (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1)
          (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2)
          (s, charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
          deriv (fun y ↦ charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2)
        volume 0 p.1 := by
      simp_rw [charMinus_def]
      exact (((hL1_n.comp (continuousOn_id.prodMk (hch.comp
        (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩)) fun s hs ↦ ⟨hs, mem_univ _⟩).mul
        (hdch.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun s hs ↦ ⟨hs, ht, mem_univ _⟩)).mono hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦
        linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
          (s, charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
          deriv (fun y ↦ charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2)
        volume 0 p.1 := by
      simp_rw [charMinus_def]
      exact (((hL1_v.comp (continuousOn_id.prodMk (hch.comp
        (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩)) fun s hs ↦ ⟨hs, mem_univ _⟩).mul
        (hdch.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun s hs ↦ ⟨hs, ht, mem_univ _⟩)).mono hsub).intervalIntegrable
    rw [psiV_def, psiV_def, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
    have hpt : ∀ s ∈ Set.uIoc 0 p.1,
        ‖linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
            (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
            (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1)
            (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2)
            (s, charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
            deriv (fun y ↦ charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2 -
          linSource1 a F (picardIter T a F u₀ R₀ S₀ n).1
            (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
            (s, charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
            deriv (fun y ↦ charMinus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2‖ ≤
        4 * C_con * E := fun s hs ↦ by
      have hs_mem := hsub (Set.uIoc_subset_uIcc hs)
      simp_rw [charMinus_def]
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      have hy_mem := hchar_step _ hn_prop.1 hn_prop.2.2.1 hn_grad (sign := -1)
        (by norm_num) hs_mem ht hx
      have h1 := (hls_unw hs_mem hy_mem).1
      have h2 := charCurve_deriv_space_le_two_weq hT_pos ha hA₀ hA₂_pos.le
        hn_prop.1 hn_prop.2.2.1 hn_grad hT_log (sign := -1) (by norm_num) hs_mem ht p.2
      calc _ ≤ (2 * C_con * E) * 2 :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 4 * C_con * E := by ring
    have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnrm
    calc |∫ s in (0 : ℝ)..p.1, _| ≤ (4 * C_con * E) * p.1 := hnrm
      _ ≤ (4 * C_con * E) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = (4 * C_con * T) * E := by ring
      _ ≤ (1 / 8 : ℝ) * E := mul_le_mul_of_nonneg_right hT_con hE
      _ ≤ (1 / 4 : ℝ) * E := by linarith
  · have hch := continuousOn_charCurve ha hA₀ hA₂_pos.le hn_prop.1 hn_prop.2.2.1 hn_grad
      (sign := 1)
    have hdch := continuousOn_deriv_charCurve_space hT_pos ha hA₀ hA₂_pos.le
      hn_prop.1 hn_prop.2.2.1 hn_grad (sign := 1)
    have hi1 : IntervalIntegrable (fun s ↦
        linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
          (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1)
          (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2)
          (s, charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
          deriv (fun y ↦ charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2)
        volume 0 p.1 := by
      simp_rw [charPlus_def]
      exact (((hL2_n.comp (continuousOn_id.prodMk (hch.comp
        (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩)) fun s hs ↦ ⟨hs, mem_univ _⟩).mul
        (hdch.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun s hs ↦ ⟨hs, ht, mem_univ _⟩)).mono hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦
        linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
          (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
          (s, charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
          deriv (fun y ↦ charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2)
        volume 0 p.1 := by
      simp_rw [charPlus_def]
      exact (((hL2_v.comp (continuousOn_id.prodMk (hch.comp
        (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, ht, mem_univ _⟩)) fun s hs ↦ ⟨hs, mem_univ _⟩).mul
        (hdch.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
          fun s hs ↦ ⟨hs, ht, mem_univ _⟩)).mono hsub).intervalIntegrable
    rw [psiW_def, psiW_def, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi2]
    have hpt : ∀ s ∈ Set.uIoc 0 p.1,
        ‖linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
            (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2
            (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.1)
            (spaceDeriv (picardIter T a F u₀ R₀ S₀ n).2.2)
            (s, charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
            deriv (fun y ↦ charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2 -
          linSource2 a F (picardIter T a F u₀ R₀ S₀ n).1
            (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 V W
            (s, charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 p.2) *
            deriv (fun y ↦ charPlus T a (picardIter T a F u₀ R₀ S₀ n).1 s p.1 y) p.2‖ ≤
        4 * C_con * E := fun s hs ↦ by
      have hs_mem := hsub (Set.uIoc_subset_uIcc hs)
      simp_rw [charPlus_def]
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      have hy_mem := hchar_step _ hn_prop.1 hn_prop.2.2.1 hn_grad (sign := 1)
        (by norm_num) hs_mem ht hx
      have h1 := (hls_unw hs_mem hy_mem).2
      have h2 := charCurve_deriv_space_le_two_weq hT_pos ha hA₀ hA₂_pos.le
        hn_prop.1 hn_prop.2.2.1 hn_grad hT_log (sign := 1) (by norm_num) hs_mem ht p.2
      calc _ ≤ (2 * C_con * E) * 2 :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 4 * C_con * E := by ring
    have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnrm
    calc |∫ s in (0 : ℝ)..p.1, _| ≤ (4 * C_con * E) * p.1 := hnrm
      _ ≤ (4 * C_con * E) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = (4 * C_con * T) * E := by ring
      _ ≤ (1 / 8 : ℝ) * E := mul_le_mul_of_nonneg_right hT_con hE
      _ ≤ (1 / 4 : ℝ) * E := by linarith

end PicardDerivativeConvergence

end Papers.arxiv_2203_08100
