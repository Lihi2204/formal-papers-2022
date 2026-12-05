module

public import Papers.arxiv_2203_08100.PicardIteration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Uniform Limit of Picard Iterates and `X_α` Regularity (`arXiv:2203.08100`, Section 3)

Uniform convergence of the Picard iteration sequence `(u_n, R_n, S_n)` on `[0, T] × ℝ`,
preservation of pointwise and uniform Lipschitz bounds, the fixed-point identity
`u = phiU u₀ R S`, and `C¹` regularity `u ∈ X_α` (`Proposition \ref{pr-non}`, first half)
for Yuusuke Sugiyama, *Local solvability for a quasilinear wave equation with the far field
degeneracy: 1D case* (`arXiv:2203.08100`, `main.tex` lines 771–788).

## Main declarations

* `Papers.arxiv_2203_08100.picardLimitU`, `Papers.arxiv_2203_08100.picardLimitR`,
  `Papers.arxiv_2203_08100.picardLimitS`: uniform `L^∞([0, T] × ℝ)` limits of the Picard
  iterates `(u_n, R_n, S_n)`.
* `Papers.arxiv_2203_08100.picardIter_cauchy_and_limit`: geometric decay
  `2 * (1 / 2) ^ n * (2 * A₁ + 4 * A₃)`, continuity, pointwise bounds, uniform Lipschitz
  bounds, `u = phiU u₀ R S`, and `u ∈ X_α`.

## Source correspondence

* `main.tex` (`arXiv:2203.08100`):
  * Lines 771–788 (`Proposition \ref{pr-non}`): `picardLimitU`, `picardLimitR`, `picardLimitS`,
    `picardIter_cauchy_and_limit`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2203_08100

section PicardLimit

/-- Pointwise limit `u(t, x) = lim_{n → ∞} u_n(t, x)` of the first Picard component. -/
noncomputable def picardLimitU (T a : ℝ) (F u₀ R₀ S₀ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  limUnder atTop (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).1 p)

/-- Pointwise limit `R(t, x) = lim_{n → ∞} R_n(t, x)` of the second Picard component. -/
noncomputable def picardLimitR (T a : ℝ) (F u₀ R₀ S₀ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  limUnder atTop (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).2.1 p)

/-- Pointwise limit `S(t, x) = lim_{n → ∞} S_n(t, x)` of the third Picard component. -/
noncomputable def picardLimitS (T a : ℝ) (F u₀ R₀ S₀ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  limUnder atTop (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).2.2 p)

private lemma rpow_sub_le_of_mem_Icc {m M p θ₁ θ₂ : ℝ} (hm : 0 < m) (hθ₁ : θ₁ ∈ Set.Icc m M)
    (hθ₂ : θ₂ ∈ Set.Icc m M) :
    |θ₁ ^ p - θ₂ ^ p| ≤ |p| * max (m ^ (p - 1)) (M ^ (p - 1)) * |θ₁ - θ₂| := by
  let C : ℝ := |p| * max (m ^ (p - 1)) (M ^ (p - 1))
  have hd : ∀ θ ∈ Set.Icc m M,
      HasDerivWithinAt (fun z : ℝ ↦ z ^ p) (p * θ ^ (p - 1)) (Set.Icc m M) θ := fun θ hθ ↦
    (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm hθ.1).ne')).hasDerivWithinAt
  have hbd : ∀ θ ∈ Set.Icc m M, ‖p * θ ^ (p - 1)‖ ≤ C := fun θ hθ ↦ by
    have hθ_pos : 0 < θ := lt_of_lt_of_le hm hθ.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hθ_pos (p - 1))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg p)
    rcases le_or_gt 1 p with hp1 | hp1
    · exact (Real.rpow_le_rpow hθ_pos.le hθ.2 (sub_nonneg.mpr hp1)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hm hθ.1 (sub_nonpos.mpr hp1.le)).trans (le_max_left _ _)
  simpa only [Real.norm_eq_abs, C] using
    (convex_Icc m M).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd hθ₂ hθ₁

private lemma spaceDeriv_picardIter_succ_eq {T a α β A₀ A₁ A₂ : ℝ} {F u₀ R₀ S₀ : ℝ → ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hαβ : α ≤ β) (hA₀ : 0 < A₀) (hA₂ : 0 ≤ A₂)
    (hu₀_cd : ContDiff ℝ 1 u₀) (hR₀_cd : ContDiff ℝ 1 R₀) (hS₀_cd : ContDiff ℝ 1 S₀)
    (hF_cd : ContDiffOn ℝ 1 F (Set.Ioi 0))
    {A₃ A₄ A₅ : ℝ} (n : ℕ)
    (h_it : InSetX T a α β A₀ A₁ A₂ A₃ u₀ (picardIter T a F u₀ R₀ S₀ n).1 ∧
      InSetY T a α β A₃ A₄ A₅ R₀ (picardIter T a F u₀ R₀ S₀ n).2.1 ∧
      InSetY T a α β A₃ A₄ A₅ S₀ (picardIter T a F u₀ R₀ S₀ n).2.2)
    (h_succ : InSetX T a α β A₀ A₁ A₂ A₃ u₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1 ∧
      InSetY T a α β A₃ A₄ A₅ R₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 ∧
      InSetY T a α β A₃ A₄ A₅ S₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    spaceDeriv (picardIter T a F u₀ R₀ S₀ (n + 2)).1 (t, x) =
      deriv u₀ x +
        (((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (t, x) -
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (t, x)) /
          (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, x) ^ a) -
          (R₀ x - S₀ x) / (2 * u₀ x ^ a)) +
        (∫ s in (0 : ℝ)..t,
          a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, x) -
              (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, x)) *
            (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x) +
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x)) / 2) /
            (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, x) ^ (a + 1))) +
        ∫ s in (0 : ℝ)..t,
          (nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, x))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x)) -
            nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, x))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x))) /
            (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, x) ^ a) := by
  let v := (picardIter T a F u₀ R₀ S₀ (n + 1)).1
  let Rbar := (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1
  let Sbar := (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2
  let R := phiR T a F R₀ v Rbar Sbar
  let S := phiS T a F S₀ v Rbar Sbar
  have hv_grad : ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ,
      v (s, y) ^ a * |spaceDeriv v (s, y)| ≤ A₂ * japaneseBracket y ^ (-α) :=
    fun s hs y ↦ h_succ.1.grad_alpha hA₂ hαβ hs y
  have hv_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ v).mp h_succ.1
  have hRbar_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ Rbar).mp h_succ.2.1
  have hSbar_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ Sbar).mp h_succ.2.2
  have hlin := phi_solves_linear_transport hT ha hA₀ hA₂ hv_prop.1 hv_prop.2.2.1 hv_grad
    hRbar_prop.1 hSbar_prop.1 hu₀_cd hR₀_cd hS₀_cd hF_cd
  dsimp only at hlin
  rcases hlin with ⟨hR_cd, hS_cd, _, hinit, hpde, hsp_deriv⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hv_pos_all : ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ, 0 < v (s, y) := fun s hs y ↦
    lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos y (-α))) (hv_prop.2.2.1 s hs y).1
  have hprev_grad : ∀ s ∈ Set.Icc 0 T, ∀ y : ℝ,
      (picardIter T a F u₀ R₀ S₀ n).1 (s, y) ^ a *
        |spaceDeriv (picardIter T a F u₀ R₀ S₀ n).1 (s, y)| ≤ A₂ * japaneseBracket y ^ (-α) :=
    fun s hs y ↦ h_it.1.grad_alpha hA₂ hαβ hs y
  have hprev_prop := (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ (picardIter T a F u₀ R₀ S₀ n).1).mp h_it.1
  have hprevR_prop := (inSetY_iff T a α β A₃ A₄ A₅ R₀ (picardIter T a F u₀ R₀ S₀ n).2.1).mp h_it.2.1
  have hprevS_prop := (inSetY_iff T a α β A₃ A₄ A₅ S₀ (picardIter T a F u₀ R₀ S₀ n).2.2).mp h_it.2.2
  have hlin_prev := phi_solves_linear_transport hT ha hA₀ hA₂ hprev_prop.1 hprev_prop.2.2.1
    hprev_grad hprevR_prop.1 hprevS_prop.1 hu₀_cd hR₀_cd hS₀_cd hF_cd
  dsimp only at hlin_prev
  have hvt_eq : ∀ s ∈ Set.Icc 0 T, timeDeriv T v (s, x) = (Rbar (s, x) + Sbar (s, x)) / 2 := by
    intro s hs
    have hRbar_eq : Rbar = phiR T a F R₀ (picardIter T a F u₀ R₀ S₀ n).1
        (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 := by
      dsimp [Rbar]; rw [picardIter_succ]
    have hSbar_eq : Sbar = phiS T a F S₀ (picardIter T a F u₀ R₀ S₀ n).1
        (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 := by
      dsimp [Sbar]; rw [picardIter_succ]
    have heq : v = phiU u₀ Rbar Sbar := by
      dsimp [v, Rbar, Sbar]; rw [picardIter_succ]
    rw [heq, hRbar_eq, hSbar_eq]; exact (hlin_prev.2.2.2.2.1 s hs x).2.2
  have hsplit : (∫ s in (0 : ℝ)..t, (spaceDeriv R (s, x) + spaceDeriv S (s, x)) / 2) =
      (∫ s in (0 : ℝ)..t, (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a)) +
      (∫ s in (0 : ℝ)..t,
        (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
          nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)) := by
    have hpt_eq : ∀ s ∈ Set.Icc 0 T,
        (spaceDeriv R (s, x) + spaceDeriv S (s, x)) / 2 =
        (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a) +
        (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
          nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a) := by
      intro s hs
      obtain ⟨hR_eq, hS_eq, _⟩ := hpde s hs x
      rw [rhsN1L_def a F v Rbar Sbar (s, x)] at hR_eq
      rw [rhsN2L_def a F v Rbar Sbar (s, x)] at hS_eq
      have hvp : v (s, x) ^ a ≠ 0 := (Real.rpow_pos_of_pos (hv_pos_all s hs x) a).ne'
      have halg : v (s, x) ^ a * (spaceDeriv R (s, x) + spaceDeriv S (s, x)) =
          (timeDeriv T R (s, x) - timeDeriv T S (s, x)) +
          (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) := by linarith
      field_simp; linarith
    have hi1 : IntervalIntegrable
        (fun s ↦ (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a))
        volume 0 t := by
      have hRt_c := (ContDiffOn.timeDeriv_contDiffOn hR_cd hT (m := 0)).continuousOn
      have hSt_c := (ContDiffOn.timeDeriv_contDiffOn hS_cd hT (m := 0)).continuousOn
      have hc : ContinuousOn
          (fun s ↦ (timeDeriv T R (s, x) - timeDeriv T S (s, x)) / (2 * v (s, x) ^ a))
          (Set.Icc 0 T) :=
        (((hRt_c.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, mem_univ _⟩).sub
          (hSt_c.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, mem_univ _⟩)).div
          (continuousOn_const.mul ((hv_prop.1.continuousOn.comp
            (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩).rpow_const
            fun s hs ↦ Or.inl (hv_pos_all s hs x).ne'))
          fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos_all s hs x) a).ne')
      exact (hc.mono (Set.uIcc_subset_Icc h0_mem ht)).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun s ↦ (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
          nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a)) volume 0 t := by
      have hv_c := hv_prop.1.continuousOn.comp
        (continuousOn_id.prodMk (continuousOn_const (c := x))) fun s hs ↦ ⟨hs, mem_univ _⟩
      have hR_c := hRbar_prop.1.continuousOn.comp
        (continuousOn_id.prodMk (continuousOn_const (c := x))) fun s hs ↦ ⟨hs, mem_univ _⟩
      have hS_c := hSbar_prop.1.continuousOn.comp
        (continuousOn_id.prodMk (continuousOn_const (c := x))) fun s hs ↦ ⟨hs, mem_univ _⟩
      have hc : ContinuousOn
          (fun s ↦ (nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)) -
            nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x))) / (2 * v (s, x) ^ a))
          (Set.Icc 0 T) := by
        have hN2_c : ContinuousOn (fun s ↦ nonlinN2 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)))
            (Set.Icc 0 T) :=
          ((((continuousOn_const (c := a)).div (continuousOn_const.mul hv_c)
            fun s hs ↦ mul_ne_zero two_ne_zero (hv_pos_all s hs x).ne').mul
            ((hS_c.pow 2).sub (hR_c.mul hS_c))).congr fun s _ ↦ nonlinN2_def _ _ _ _)
        have hN1_c : ContinuousOn (fun s ↦ nonlinN1 a (v (s, x)) (Rbar (s, x)) (Sbar (s, x)))
            (Set.Icc 0 T) :=
          ((((continuousOn_const (c := a)).div (continuousOn_const.mul hv_c)
            fun s hs ↦ mul_ne_zero two_ne_zero (hv_pos_all s hs x).ne').mul
            ((hR_c.pow 2).sub (hR_c.mul hS_c))).congr fun s _ ↦ nonlinN1_def _ _ _ _)
        exact ((hN2_c.sub hN1_c).div (continuousOn_const.mul (hv_c.rpow_const
          fun s hs ↦ Or.inl (hv_pos_all s hs x).ne'))
          fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hv_pos_all s hs x) a).ne')
      exact (hc.mono (Set.uIcc_subset_Icc h0_mem ht)).intervalIntegrable
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun s hs ↦ hpt_eq s (Set.uIcc_subset_Icc h0_mem ht hs)
  have hibp := integral_riemann_diff_div_rpow (a := a) hT hv_prop.1 hR_cd hS_cd hv_pos_all ht x
  rw [hv_prop.2.1 x, (hinit x).1, (hinit x).2.1] at hibp
  have hibp' : (∫ s in (0 : ℝ)..t,
      a * (R (s, x) - S (s, x)) * timeDeriv T v (s, x) / (2 * v (s, x) ^ (a + 1))) =
      ∫ s in (0 : ℝ)..t,
        a * (R (s, x) - S (s, x)) * ((Rbar (s, x) + Sbar (s, x)) / 2) / (2 * v (s, x) ^ (a + 1)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [hvt_eq s (Set.uIcc_subset_Icc h0_mem ht hs)]
  have hsucc2 : (picardIter T a F u₀ R₀ S₀ (n + 2)).1 = phiU u₀ R S ∧
      (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 = R ∧
      (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 = S := by
    rw [picardIter_succ]; exact ⟨rfl, rfl, rfl⟩
  rw [hsucc2.1, hsucc2.2.1, hsucc2.2.2, (hsp_deriv t ht x).2.2, hsplit, hibp, hibp']
  ring

private lemma picard_grad_algebraic_bound {a m₀ A₁ A₃ : ℝ} (ha : 0 ≤ a) (hm₀_pos : 0 < m₀)
    (hA₃ : 0 < A₃) :
    ∃ K_alg ≥ 0, ∀ (u₁ u₂ R₁ S₁ R₂ S₂ R₁' S₁' R₂' S₂' : ℝ),
      u₁ ∈ Set.Icc m₀ A₁ → u₂ ∈ Set.Icc m₀ A₁ →
      |R₁| ≤ A₃ → |S₁| ≤ A₃ → |R₂| ≤ A₃ → |S₂| ≤ A₃ →
      |R₁'| ≤ A₃ → |S₁'| ≤ A₃ → |R₂'| ≤ A₃ → |S₂'| ≤ A₃ →
      ∀ δ : ℝ, 0 ≤ δ →
      |u₁ - u₂| ≤ δ → |R₁ - R₂| ≤ δ → |S₁ - S₂| ≤ δ → |R₁' - R₂'| ≤ δ → |S₁' - S₂'| ≤ δ →
      |(R₁' - S₁') / (2 * u₁ ^ a) - (R₂' - S₂') / (2 * u₂ ^ a)| +
        |a * (R₁' - S₁') * ((R₁ + S₁) / 2) / (2 * u₁ ^ (a + 1)) -
          a * (R₂' - S₂') * ((R₂ + S₂) / 2) / (2 * u₂ ^ (a + 1))| +
        |(nonlinN2 a u₁ R₁ S₁ - nonlinN1 a u₁ R₁ S₁) / (2 * u₁ ^ a) -
          (nonlinN2 a u₂ R₂ S₂ - nonlinN1 a u₂ R₂ S₂) / (2 * u₂ ^ a)| ≤ K_alg * δ := by
  let C_a : ℝ := |a| * max (m₀ ^ (a - 1)) (A₁ ^ (a - 1))
  let C_a1 : ℝ := |a + 1| * max (m₀ ^ (a + 1 - 1)) (A₁ ^ (a + 1 - 1))
  have hm₀a_pos : 0 < m₀ ^ a := Real.rpow_pos_of_pos hm₀_pos a
  have hm₀a1_pos : 0 < m₀ ^ (a + 1) := Real.rpow_pos_of_pos hm₀_pos (a + 1)
  refine ⟨((1 + 2 * A₃ / (2 * m₀ ^ a)) / (2 * m₀ ^ a)) * (2 * max 1 C_a) +
      ((1 + 2 * a * A₃ ^ 2 / (2 * m₀ ^ (a + 1))) / (2 * m₀ ^ (a + 1))) *
        max (4 * a * A₃) (2 * C_a1) +
      ((1 + 2 * a * A₃ ^ 2 / (4 * m₀ ^ (a + 1))) / (4 * m₀ ^ (a + 1))) *
        max (4 * a * A₃) (4 * C_a1), by positivity, ?_⟩
  intro u₁ u₂ R₁ S₁ R₂ S₂ R₁' S₁' R₂' S₂' hu₁ hu₂ hR₁ hS₁ hR₂ hS₂ hR₁' hS₁' hR₂' hS₂'
    δ hδ d_u d_R d_S d_R' d_S'
  have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hm₀_pos hu₁.1
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hm₀_pos hu₂.1
  have hu₁a_low : m₀ ^ a ≤ u₁ ^ a := Real.rpow_le_rpow hm₀_pos.le hu₁.1 ha
  have hu₂a_low : m₀ ^ a ≤ u₂ ^ a := Real.rpow_le_rpow hm₀_pos.le hu₂.1 ha
  have hu₁a1_low : m₀ ^ (a + 1) ≤ u₁ ^ (a + 1) :=
    Real.rpow_le_rpow hm₀_pos.le hu₁.1 (by linarith)
  have hu₂a1_low : m₀ ^ (a + 1) ≤ u₂ ^ (a + 1) :=
    Real.rpow_le_rpow hm₀_pos.le hu₂.1 (by linarith)
  have hCa_nn : 0 ≤ C_a := by
    change 0 ≤ |a| * max (m₀ ^ (a - 1)) (A₁ ^ (a - 1)); positivity
  have hCa1_nn : 0 ≤ C_a1 := by
    change 0 ≤ |a + 1| * max (m₀ ^ (a + 1 - 1)) (A₁ ^ (a + 1 - 1)); positivity
  have hpa : |u₁ ^ a - u₂ ^ a| ≤ C_a * δ :=
    (rpow_sub_le_of_mem_Icc hm₀_pos hu₁ hu₂).trans (mul_le_mul_of_nonneg_left d_u hCa_nn)
  have hpa1 : |u₁ ^ (a + 1) - u₂ ^ (a + 1)| ≤ C_a1 * δ :=
    (rpow_sub_le_of_mem_Icc hm₀_pos hu₁ hu₂).trans (mul_le_mul_of_nonneg_left d_u hCa1_nn)
  have hquot (N₁ N₂ D₁ D₂ B_N m_D D_diff : ℝ) (hD₁ : m_D ≤ D₁) (hD₂ : m_D ≤ D₂)
      (hmD : 0 < m_D) (hN₂ : |N₂| ≤ B_N) (hBN : 0 ≤ B_N)
      (hN_diff : |N₁ - N₂| ≤ D_diff) (hD_diff : |D₁ - D₂| ≤ D_diff) (hDd : 0 ≤ D_diff) :
      |N₁ / D₁ - N₂ / D₂| ≤ ((1 + B_N / m_D) / m_D) * D_diff := by
    have hD₁_pos : 0 < D₁ := lt_of_lt_of_le hmD hD₁
    have hD₂_pos : 0 < D₂ := lt_of_lt_of_le hmD hD₂
    have hrew : N₁ / D₁ - N₂ / D₂ =
        ((N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)) / (D₁ * D₂) := by
      field_simp [hD₁_pos.ne', hD₂_pos.ne']; ring
    rw [hrew, abs_div, abs_of_pos (mul_pos hD₁_pos hD₂_pos)]
    have hnum : |(N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)| ≤
        D_diff * D₂ + B_N * D_diff := by
      calc |(N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)|
          ≤ |(N₁ - N₂) * D₂| + |N₂ * (D₂ - D₁)| := abs_add_le _ _
        _ = |N₁ - N₂| * D₂ + |N₂| * |D₁ - D₂| := by
            rw [abs_mul, abs_mul, abs_of_pos hD₂_pos, abs_sub_comm D₂ D₁]
        _ ≤ D_diff * D₂ + B_N * D_diff := add_le_add
            (mul_le_mul_of_nonneg_right hN_diff hD₂_pos.le)
            (mul_le_mul hN₂ hD_diff (abs_nonneg _) hBN)
    have hdiv1 : (D_diff * D₂ + B_N * D_diff) / (D₁ * D₂) =
        D_diff / D₁ + (B_N / D₂) * (D_diff / D₁) := by
      field_simp [hD₁_pos.ne', hD₂_pos.ne']
    have h1 : D_diff / D₁ ≤ D_diff / m_D := div_le_div_of_nonneg_left hDd hmD hD₁
    have h2 : B_N / D₂ ≤ B_N / m_D := div_le_div_of_nonneg_left hBN hmD hD₂
    calc |(N₁ - N₂) * D₂ + N₂ * (D₂ - D₁)| / (D₁ * D₂)
        ≤ (D_diff * D₂ + B_N * D_diff) / (D₁ * D₂) :=
          div_le_div_of_nonneg_right hnum (mul_pos hD₁_pos hD₂_pos).le
      _ = D_diff / D₁ + (B_N / D₂) * (D_diff / D₁) := hdiv1
      _ ≤ D_diff / m_D + (B_N / m_D) * (D_diff / m_D) := by gcongr
      _ = ((1 + B_N / m_D) / m_D) * D_diff := by field_simp [hmD.ne']
  have hA := hquot (R₁' - S₁') (R₂' - S₂') (2 * u₁ ^ a) (2 * u₂ ^ a)
    (2 * A₃) (2 * m₀ ^ a) (2 * max 1 C_a * δ)
    (by linarith) (by linarith) (by positivity)
    ((abs_sub _ _).trans (by linarith)) (by positivity)
    (by
      have h1 : |(R₁' - S₁') - (R₂' - S₂')| ≤ 2 * δ := by
        have : (R₁' - S₁') - (R₂' - S₂') = (R₁' - R₂') - (S₁' - S₂') := by ring
        rw [this]; exact (abs_sub _ _).trans (by linarith)
      have h2 : 2 ≤ 2 * max 1 C_a := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) C_a) zero_le_two
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hδ))
    (by
      rw [← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have h1 : 2 * |u₁ ^ a - u₂ ^ a| ≤ 2 * (C_a * δ) := mul_le_mul_of_nonneg_left hpa zero_le_two
      have h2 : 2 * C_a ≤ 2 * max 1 C_a :=
        mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) C_a) zero_le_two
      calc 2 * |u₁ ^ a - u₂ ^ a| ≤ 2 * (C_a * δ) := h1
        _ = (2 * C_a) * δ := by ring
        _ ≤ 2 * max 1 C_a * δ := mul_le_mul_of_nonneg_right h2 hδ)
    (by positivity)
  have hN_B2 : |a * (R₂' - S₂') * ((R₂ + S₂) / 2)| ≤ 2 * a * A₃ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h1 : |R₂' - S₂'| ≤ 2 * A₃ := (abs_sub _ _).trans (by linarith)
    have h2 : |R₂ + S₂| ≤ 2 * A₃ := (abs_add_le _ _).trans (by linarith)
    calc a * |R₂' - S₂'| * (|R₂ + S₂| / 2)
        ≤ a * (2 * A₃) * ((2 * A₃) / 2) := by gcongr
      _ = 2 * a * A₃ ^ 2 := by ring
  have hN_Bdiff : |a * (R₁' - S₁') * ((R₁ + S₁) / 2) -
      a * (R₂' - S₂') * ((R₂ + S₂) / 2)| ≤ 4 * a * A₃ * δ := by
    have hrew : a * (R₁' - S₁') * ((R₁ + S₁) / 2) - a * (R₂' - S₂') * ((R₂ + S₂) / 2) =
        (a / 2) * (((R₁' - S₁') - (R₂' - S₂')) * (R₁ + S₁) +
          (R₂' - S₂') * ((R₁ + S₁) - (R₂ + S₂))) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (div_nonneg ha zero_le_two)]
    have hd1 : |(R₁' - S₁') - (R₂' - S₂')| ≤ 2 * δ := by
      have : (R₁' - S₁') - (R₂' - S₂') = (R₁' - R₂') - (S₁' - S₂') := by ring
      rw [this]; exact (abs_sub _ _).trans (by linarith)
    have hd2 : |(R₁ + S₁) - (R₂ + S₂)| ≤ 2 * δ := by
      have : (R₁ + S₁) - (R₂ + S₂) = (R₁ - R₂) + (S₁ - S₂) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    have hb1 : |R₁ + S₁| ≤ 2 * A₃ := (abs_add_le _ _).trans (by linarith)
    have hb2 : |R₂' - S₂'| ≤ 2 * A₃ := (abs_sub _ _).trans (by linarith)
    have htri : |((R₁' - S₁') - (R₂' - S₂')) * (R₁ + S₁) +
        (R₂' - S₂') * ((R₁ + S₁) - (R₂ + S₂))| ≤ 8 * A₃ * δ := by
      calc |((R₁' - S₁') - (R₂' - S₂')) * (R₁ + S₁) +
            (R₂' - S₂') * ((R₁ + S₁) - (R₂ + S₂))|
          ≤ |((R₁' - S₁') - (R₂' - S₂')) * (R₁ + S₁)| +
              |(R₂' - S₂') * ((R₁ + S₁) - (R₂ + S₂))| := abs_add_le _ _
        _ = |(R₁' - S₁') - (R₂' - S₂')| * |R₁ + S₁| +
              |R₂' - S₂'| * |(R₁ + S₁) - (R₂ + S₂)| := by rw [abs_mul, abs_mul]
        _ ≤ (2 * δ) * (2 * A₃) + (2 * A₃) * (2 * δ) := add_le_add
              (mul_le_mul hd1 hb1 (abs_nonneg _) (by positivity))
              (mul_le_mul hb2 hd2 (abs_nonneg _) (by positivity))
        _ = 8 * A₃ * δ := by ring
    calc a / 2 * |((R₁' - S₁') - (R₂' - S₂')) * (R₁ + S₁) +
          (R₂' - S₂') * ((R₁ + S₁) - (R₂ + S₂))|
        ≤ a / 2 * (8 * A₃ * δ) := mul_le_mul_of_nonneg_left htri (div_nonneg ha zero_le_two)
      _ = 4 * a * A₃ * δ := by ring
  have hB := hquot (a * (R₁' - S₁') * ((R₁ + S₁) / 2)) (a * (R₂' - S₂') * ((R₂ + S₂) / 2))
    (2 * u₁ ^ (a + 1)) (2 * u₂ ^ (a + 1))
    (2 * a * A₃ ^ 2) (2 * m₀ ^ (a + 1)) (max (4 * a * A₃) (2 * C_a1) * δ)
    (by linarith) (by linarith) (by positivity)
    hN_B2 (by positivity)
    (hN_Bdiff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ))
    (by
      rw [← mul_sub, abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul_of_nonneg_left hpa1 zero_le_two).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ))
    (by positivity)
  have hC_rew1 : (nonlinN2 a u₁ R₁ S₁ - nonlinN1 a u₁ R₁ S₁) / (2 * u₁ ^ a) =
      (a * (S₁ ^ 2 - R₁ ^ 2)) / (4 * u₁ ^ (a + 1)) := by
    rw [nonlinN2_def, nonlinN1_def, Real.rpow_add hu₁_pos, Real.rpow_one]
    field_simp [hu₁_pos.ne', (Real.rpow_pos_of_pos hu₁_pos a).ne']; ring
  have hC_rew2 : (nonlinN2 a u₂ R₂ S₂ - nonlinN1 a u₂ R₂ S₂) / (2 * u₂ ^ a) =
      (a * (S₂ ^ 2 - R₂ ^ 2)) / (4 * u₂ ^ (a + 1)) := by
    rw [nonlinN2_def, nonlinN1_def, Real.rpow_add hu₂_pos, Real.rpow_one]
    field_simp [hu₂_pos.ne', (Real.rpow_pos_of_pos hu₂_pos a).ne']; ring
  have hN_C2 : |a * (S₂ ^ 2 - R₂ ^ 2)| ≤ 2 * a * A₃ ^ 2 := by
    rw [abs_mul, abs_of_nonneg ha]
    have hsq : |S₂ ^ 2 - R₂ ^ 2| ≤ 2 * A₃ ^ 2 := by
      calc |S₂ ^ 2 - R₂ ^ 2| ≤ |S₂ ^ 2| + |R₂ ^ 2| := abs_sub (S₂ ^ 2) (R₂ ^ 2)
        _ = |S₂| ^ 2 + |R₂| ^ 2 := by rw [abs_pow, abs_pow]
        _ ≤ A₃ ^ 2 + A₃ ^ 2 := add_le_add
            (pow_le_pow_left₀ (abs_nonneg _) hS₂ 2) (pow_le_pow_left₀ (abs_nonneg _) hR₂ 2)
        _ = 2 * A₃ ^ 2 := by ring
    calc a * |S₂ ^ 2 - R₂ ^ 2| ≤ a * (2 * A₃ ^ 2) := mul_le_mul_of_nonneg_left hsq ha
      _ = 2 * a * A₃ ^ 2 := by ring
  have hN_Cdiff : |a * (S₁ ^ 2 - R₁ ^ 2) - a * (S₂ ^ 2 - R₂ ^ 2)| ≤ 4 * a * A₃ * δ := by
    have hrew : a * (S₁ ^ 2 - R₁ ^ 2) - a * (S₂ ^ 2 - R₂ ^ 2) =
        a * ((S₁ - S₂) * (S₁ + S₂) - (R₁ - R₂) * (R₁ + R₂)) := by ring
    rw [hrew, abs_mul, abs_of_nonneg ha]
    have h1 : |(S₁ - S₂) * (S₁ + S₂)| ≤ δ * (2 * A₃) := by
      rw [abs_mul]; exact mul_le_mul d_S ((abs_add_le _ _).trans (by linarith))
        (abs_nonneg _) hδ
    have h2 : |(R₁ - R₂) * (R₁ + R₂)| ≤ δ * (2 * A₃) := by
      rw [abs_mul]; exact mul_le_mul d_R ((abs_add_le _ _).trans (by linarith))
        (abs_nonneg _) hδ
    have htri : |(S₁ - S₂) * (S₁ + S₂) - (R₁ - R₂) * (R₁ + R₂)| ≤ 4 * A₃ * δ := by
      calc |(S₁ - S₂) * (S₁ + S₂) - (R₁ - R₂) * (R₁ + R₂)|
          ≤ |(S₁ - S₂) * (S₁ + S₂)| + |(R₁ - R₂) * (R₁ + R₂)| := abs_sub _ _
        _ ≤ δ * (2 * A₃) + δ * (2 * A₃) := add_le_add h1 h2
        _ = 4 * A₃ * δ := by ring
    calc a * |(S₁ - S₂) * (S₁ + S₂) - (R₁ - R₂) * (R₁ + R₂)|
        ≤ a * (4 * A₃ * δ) := mul_le_mul_of_nonneg_left htri ha
      _ = 4 * a * A₃ * δ := by ring
  have hC := hquot (a * (S₁ ^ 2 - R₁ ^ 2)) (a * (S₂ ^ 2 - R₂ ^ 2))
    (4 * u₁ ^ (a + 1)) (4 * u₂ ^ (a + 1))
    (2 * a * A₃ ^ 2) (4 * m₀ ^ (a + 1)) (max (4 * a * A₃) (4 * C_a1) * δ)
    (by linarith) (by linarith) (by positivity)
    hN_C2 (by positivity)
    (hN_Cdiff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ))
    (by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact (mul_le_mul_of_nonneg_left hpa1 (by norm_num)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hδ))
    (by positivity)
  rw [hC_rew1, hC_rew2]
  linarith

/-- **Uniform convergence of Picard iterates and `X_α` regularity of the limit `u`**
(`main.tex` lines 771–788): for sufficiently small `T > 0`, the Picard iterates `(u_n, R_n, S_n)`
converge uniformly on `[0, T] × ℝ` at rate `2 * (1 / 2) ^ n * (2 * A₁ + 4 * A₃)` to continuous
limits `(u, R, S)` satisfying the initial conditions, pointwise bounds, uniform Lipschitz
bounds, `u = phiU u₀ R S`, and `u ∈ X_α`. -/
theorem picardIter_cauchy_and_limit {a α β A₀ A₁ A₃ A₄ B₁ CF : ℝ} {u₀ R₀ S₀ F : ℝ → ℝ}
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
    ∃ T_f > 0, ∀ T ∈ Set.Ioc 0 T_f,
      let u := picardLimitU T a F u₀ R₀ S₀
      let R := picardLimitR T a F u₀ R₀ S₀
      let S := picardLimitS T a F u₀ R₀ S₀
      (∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |u (t, x) - (picardIter T a F u₀ R₀ S₀ n).1 (t, x)| ≤
          2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃) ∧
        |R (t, x) - (picardIter T a F u₀ R₀ S₀ n).2.1 (t, x)| ≤
          2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃) ∧
        |S (t, x) - (picardIter T a F u₀ R₀ S₀ n).2.2 (t, x)| ≤
          2 * (1 / 2 : ℝ) ^ n * (2 * A₁ + 4 * A₃)) ∧
      ContinuousOn R (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContinuousOn S (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ x : ℝ, R (0, x) = R₀ x ∧ S (0, x) = S₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        |R (t, x)| ≤ A₃ * japaneseBracket x ^ (-β) ∧
        |S (t, x)| ≤ A₃ * japaneseBracket x ^ (-β)) ∧
      (∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ∀ x₁ x₂ : ℝ,
        |R (t₁, x₁) - R (t₂, x₂)| + |S (t₁, x₁) - S (t₂, x₂)| ≤
          2 * (A₄ + A₅) * (|t₁ - t₂| + |x₁ - x₂|)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, u (t, x) = phiU u₀ R S (t, x)) ∧
      InSetX T a α β A₀ A₁ A₂ A₃ u₀ u := by
  intro A₂ A₅
  have hA₂_pos : 0 < A₂ := chosenA2_pos ha hA₀ hA₃ hB₁
  have hβ_nn : 0 ≤ β := hα.trans hαβ
  obtain ⟨T₀, hT₀, h_inv⟩ := picardIter_in_set ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  obtain ⟨T_c, hTc, h_con⟩ := pr_con_pointwise ha hα hαβ haαβ hA₀ hA₁ hA₃ hA₄ hB₁ hCF
    hu₀_cd hR₀_cd hS₀_cd hu₀_bnd hRS₀_bnd hRS₀_deriv hu₀_grad hF_cd hF_bnd
  dsimp only at h_inv h_con
  refine ⟨min T₀ T_c, lt_min hT₀ hTc, fun T hT ↦ ?_⟩
  intro u R S
  have hT_pos : 0 < T := hT.1
  have hT_T₀ : T ∈ Set.Ioc 0 T₀ := ⟨hT_pos, hT.2.trans (min_le_left _ _)⟩
  have hT_Tc : T ∈ Set.Ioc 0 T_c := ⟨hT_pos, hT.2.trans (min_le_right _ _)⟩
  let M₀ : ℝ := 2 * A₁ + 4 * A₃
  have hM₀_nn : 0 ≤ M₀ := by positivity
  -- Step 1: consecutive differences decay by `1 / 2`
  have hstep : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |(picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, x) -
          (picardIter T a F u₀ R₀ S₀ n).1 (t, x)| ≤ (1 / 2 : ℝ) ^ n * M₀ ∧
      |(picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (t, x) -
          (picardIter T a F u₀ R₀ S₀ n).2.1 (t, x)| ≤ (1 / 2 : ℝ) ^ n * M₀ ∧
      |(picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (t, x) -
          (picardIter T a F u₀ R₀ S₀ n).2.2 (t, x)| ≤ (1 / 2 : ℝ) ^ n * M₀ := by
    intro n
    induction n with
    | zero =>
      intro t ht x
      simp only [pow_zero, one_mul]
      have h0 := h_inv T hT_T₀ 0
      have h1 := h_inv T hT_T₀ 1
      have hu0_b := ((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp h0.1).2.2.1 t ht x
      have hu1_b := ((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp h1.1).2.2.1 t ht x
      have hu0_nn : 0 ≤ (picardIter T a F u₀ R₀ S₀ 0).1 (t, x) :=
        (mul_nonneg hA₀.le (japaneseBracket_rpow_nonneg x (-α))).trans hu0_b.1
      have hu1_nn : 0 ≤ (picardIter T a F u₀ R₀ S₀ 1).1 (t, x) :=
        (mul_nonneg hA₀.le (japaneseBracket_rpow_nonneg x (-α))).trans hu1_b.1
      have hR0_b := (((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp h0.2.1).2.2.1 t ht x).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one x hβ_nn))
      have hR1_b := (((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp h1.2.1).2.2.1 t ht x).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one x hβ_nn))
      have hS0_b := (((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp h0.2.2.1).2.2.1 t ht x).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one x hβ_nn))
      have hS1_b := (((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp h1.2.2.1).2.2.1 t ht x).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one x hβ_nn))
      refine ⟨?_, ?_, ?_⟩
      · exact (abs_sub _ _).trans
          (by dsimp [M₀]; linarith [abs_of_nonneg hu1_nn, abs_of_nonneg hu0_nn])
      · exact (abs_sub _ _).trans (by dsimp [M₀]; linarith)
      · exact (abs_sub _ _).trans (by dsimp [M₀]; linarith)
    | succ n ih =>
      intro t ht x
      have hn := h_inv T hT_T₀ n
      have hns := h_inv T hT_T₀ (n + 1)
      have hMn_nn : 0 ≤ (1 / 2 : ℝ) ^ n * M₀ := by positivity
      obtain ⟨hRc, hSc, huc⟩ := h_con T hT_Tc hMn_nn hMn_nn hMn_nn
        hns.1 hn.1 hns.2.1 hns.2.2.1 hn.2.1 hn.2.2.1
        (fun s hs y ↦ (ih s hs y).1) (fun s hs y ↦ (ih s hs y).2.1) (fun s hs y ↦ (ih s hs y).2.2)
      have heq : (1 / 6 : ℝ) * ((1 / 2 : ℝ) ^ n * M₀ + (1 / 2 : ℝ) ^ n * M₀ +
          (1 / 2 : ℝ) ^ n * M₀) = (1 / 2 : ℝ) ^ (n + 1) * M₀ := by
        rw [pow_succ]; ring
      rw [heq] at hRc hSc huc
      have hR2_eq : (picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 =
          phiR T a F R₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 := by
        rw [picardIter_succ]
      have hS2_eq : (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 =
          phiS T a F S₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 := by
        rw [picardIter_succ]
      have hu2_eq : (picardIter T a F u₀ R₀ S₀ (n + 2)).1 =
          phiU u₀ (phiR T a F R₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2)
            (phiS T a F S₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2) := by
        rw [picardIter_succ]
      have hR1_eq : (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 =
          phiR T a F R₀ (picardIter T a F u₀ R₀ S₀ n).1
            (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 := by
        rw [picardIter_succ]
      have hS1_eq : (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 =
          phiS T a F S₀ (picardIter T a F u₀ R₀ S₀ n).1
            (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 := by
        rw [picardIter_succ]
      have hu1_eq : (picardIter T a F u₀ R₀ S₀ (n + 1)).1 =
          phiU u₀ (phiR T a F R₀ (picardIter T a F u₀ R₀ S₀ n).1
              (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2)
            (phiS T a F S₀ (picardIter T a F u₀ R₀ S₀ n).1
              (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2) := by
        rw [picardIter_succ]
      refine ⟨?_, ?_, ?_⟩
      · calc |(picardIter T a F u₀ R₀ S₀ (n + 2)).1 (t, x) -
              (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, x)|
            = |phiU u₀ (phiR T a F R₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1
                  (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2)
                (phiS T a F S₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1
                  (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2)
                (t, x) -
              phiU u₀ (phiR T a F R₀ (picardIter T a F u₀ R₀ S₀ n).1
                  (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2)
                (phiS T a F S₀ (picardIter T a F u₀ R₀ S₀ n).1
                  (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2)
                (t, x)| := by rw [congrFun hu2_eq (t, x), congrFun hu1_eq (t, x)]
          _ ≤ (1 / 2 : ℝ) ^ (n + 1) * M₀ := huc t ht x
      · calc |(picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (t, x) -
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (t, x)|
            = |phiR T a F R₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1
                (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2
                (t, x) -
              phiR T a F R₀ (picardIter T a F u₀ R₀ S₀ n).1
                (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 (t, x)| := by
              rw [congrFun hR2_eq (t, x), congrFun hR1_eq (t, x)]
          _ ≤ (1 / 2 : ℝ) ^ (n + 1) * M₀ := hRc t ht x
      · calc |(picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (t, x) -
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (t, x)|
            = |phiS T a F S₀ (picardIter T a F u₀ R₀ S₀ (n + 1)).1
                (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2
                (t, x) -
              phiS T a F S₀ (picardIter T a F u₀ R₀ S₀ n).1
                (picardIter T a F u₀ R₀ S₀ n).2.1 (picardIter T a F u₀ R₀ S₀ n).2.2 (t, x)| := by
              rw [congrFun hS2_eq (t, x), congrFun hS1_eq (t, x)]
          _ ≤ (1 / 2 : ℝ) ^ (n + 1) * M₀ := hSc t ht x
  -- Step 2: telescoping geometric tail bound
  have htail : ∀ (n k : ℕ) {t : ℝ}, t ∈ Set.Icc 0 T → ∀ x : ℝ,
      |(picardIter T a F u₀ R₀ S₀ (n + k)).1 (t, x) -
          (picardIter T a F u₀ R₀ S₀ n).1 (t, x)| ≤
        (2 - 2 * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n * M₀ ∧
      |(picardIter T a F u₀ R₀ S₀ (n + k)).2.1 (t, x) -
          (picardIter T a F u₀ R₀ S₀ n).2.1 (t, x)| ≤
        (2 - 2 * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n * M₀ ∧
      |(picardIter T a F u₀ R₀ S₀ (n + k)).2.2 (t, x) -
          (picardIter T a F u₀ R₀ S₀ n).2.2 (t, x)| ≤
        (2 - 2 * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n * M₀ := by
    intro n k
    induction k with
    | zero => intro t _ x; simp
    | succ k ihk =>
      intro t ht x
      obtain ⟨hu_ih, hR_ih, hS_ih⟩ := ihk ht x
      obtain ⟨hu_st, hR_st, hS_st⟩ := hstep (n + k) t ht x
      have halg : (1 / 2 : ℝ) ^ (n + k) * M₀ +
          (2 - 2 * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n * M₀ =
          (2 - 2 * (1 / 2 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) ^ n * M₀ := by
        rw [pow_add, pow_succ]; ring
      have htri (a₁ a₂ a₃ : ℝ) : |a₁ - a₃| ≤ |a₁ - a₂| + |a₂ - a₃| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (a₁ - a₂) (a₂ - a₃)
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.add_succ]
        exact (htri _ _ _).trans (by linarith)
      · rw [Nat.add_succ]
        exact (htri _ _ _).trans (by linarith)
      · rw [Nat.add_succ]
        exact (htri _ _ _).trans (by linarith)
  have htail2 : ∀ (n m : ℕ), n ≤ m → ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ x : ℝ,
      |(picardIter T a F u₀ R₀ S₀ m).1 (t, x) -
          (picardIter T a F u₀ R₀ S₀ n).1 (t, x)| ≤ 2 * (1 / 2 : ℝ) ^ n * M₀ ∧
      |(picardIter T a F u₀ R₀ S₀ m).2.1 (t, x) -
          (picardIter T a F u₀ R₀ S₀ n).2.1 (t, x)| ≤ 2 * (1 / 2 : ℝ) ^ n * M₀ ∧
      |(picardIter T a F u₀ R₀ S₀ m).2.2 (t, x) -
          (picardIter T a F u₀ R₀ S₀ n).2.2 (t, x)| ≤ 2 * (1 / 2 : ℝ) ^ n * M₀ := by
    intro n m hnm t ht x
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    obtain ⟨h1, h2, h3⟩ := htail n k ht x
    have hle : (2 - 2 * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ n * M₀ := by
      have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ n * M₀ := by positivity
      linarith
    exact ⟨h1.trans hle, h2.trans hle, h3.trans hle⟩
  -- Step 3: pointwise Cauchy convergence and rate to `(u, R, S)`
  have hcauchy_pt : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ x : ℝ,
      CauchySeq (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).1 (t, x)) ∧
      CauchySeq (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).2.1 (t, x)) ∧
      CauchySeq (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).2.2 (t, x)) := by
    intro t ht x
    have hex : ∀ ε > 0, ∃ N : ℕ, 2 * (1 / 2 : ℝ) ^ N * M₀ < ε := by
      intro ε hε
      have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n * M₀) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2).mul_const M₀
      exact ((tendsto_order.mp ht0).2 ε hε).exists
    refine ⟨Metric.cauchySeq_iff.mpr ?_, Metric.cauchySeq_iff.mpr ?_, Metric.cauchySeq_iff.mpr ?_⟩
    · intro ε hε
      obtain ⟨N, hN⟩ := hex ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      rcases le_total n m with hnm | hmn
      · have h1 : 2 * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) zero_le_two) hM₀_nn
        exact ((htail2 n m hnm ht x).1).trans_lt (h1.trans_lt hN)
      · rw [abs_sub_comm]
        have h1 : 2 * (1 / 2 : ℝ) ^ m * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) zero_le_two) hM₀_nn
        exact ((htail2 m n hmn ht x).1).trans_lt (h1.trans_lt hN)
    · intro ε hε
      obtain ⟨N, hN⟩ := hex ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      rcases le_total n m with hnm | hmn
      · have h1 : 2 * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) zero_le_two) hM₀_nn
        exact ((htail2 n m hnm ht x).2.1).trans_lt (h1.trans_lt hN)
      · rw [abs_sub_comm]
        have h1 : 2 * (1 / 2 : ℝ) ^ m * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) zero_le_two) hM₀_nn
        exact ((htail2 m n hmn ht x).2.1).trans_lt (h1.trans_lt hN)
    · intro ε hε
      obtain ⟨N, hN⟩ := hex ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      rcases le_total n m with hnm | hmn
      · have h1 : 2 * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) zero_le_two) hM₀_nn
        exact ((htail2 n m hnm ht x).2.2).trans_lt (h1.trans_lt hN)
      · rw [abs_sub_comm]
        have h1 : 2 * (1 / 2 : ℝ) ^ m * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) zero_le_two) hM₀_nn
        exact ((htail2 m n hmn ht x).2.2).trans_lt (h1.trans_lt hN)
  have htend_pt : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ x : ℝ,
      Tendsto (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).1 (t, x)) atTop (𝓝 (u (t, x))) ∧
      Tendsto (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).2.1 (t, x)) atTop (𝓝 (R (t, x))) ∧
      Tendsto (fun n ↦ (picardIter T a F u₀ R₀ S₀ n).2.2 (t, x)) atTop (𝓝 (S (t, x))) :=
    fun ht x ↦ ⟨(hcauchy_pt ht x).1.tendsto_limUnder, (hcauchy_pt ht x).2.1.tendsto_limUnder,
      (hcauchy_pt ht x).2.2.tendsto_limUnder⟩
  have hrate : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |u (t, x) - (picardIter T a F u₀ R₀ S₀ n).1 (t, x)| ≤ 2 * (1 / 2 : ℝ) ^ n * M₀ ∧
      |R (t, x) - (picardIter T a F u₀ R₀ S₀ n).2.1 (t, x)| ≤ 2 * (1 / 2 : ℝ) ^ n * M₀ ∧
      |S (t, x) - (picardIter T a F u₀ R₀ S₀ n).2.2 (t, x)| ≤ 2 * (1 / 2 : ℝ) ^ n * M₀ := by
    intro n t ht x
    obtain ⟨htu, htR, htS⟩ := htend_pt ht x
    refine ⟨?_, ?_, ?_⟩
    · refine le_of_tendsto_of_tendsto
        ((continuous_abs.tendsto _).comp (htu.sub tendsto_const_nhds)) tendsto_const_nhds
        (Filter.eventually_atTop.mpr ⟨n, fun m hnm ↦ ?_⟩)
      simp only [Function.comp_apply]
      exact (htail2 n m hnm ht x).1
    · refine le_of_tendsto_of_tendsto
        ((continuous_abs.tendsto _).comp (htR.sub tendsto_const_nhds)) tendsto_const_nhds
        (Filter.eventually_atTop.mpr ⟨n, fun m hnm ↦ ?_⟩)
      simp only [Function.comp_apply]
      exact (htail2 n m hnm ht x).2.1
    · refine le_of_tendsto_of_tendsto
        ((continuous_abs.tendsto _).comp (htS.sub tendsto_const_nhds)) tendsto_const_nhds
        (Filter.eventually_atTop.mpr ⟨n, fun m hnm ↦ ?_⟩)
      simp only [Function.comp_apply]
      exact (htail2 n m hnm ht x).2.2
  -- Step 4: uniform convergence gives joint continuity, bounds, Lipschitz, and `u = phiU u₀ R S`
  have hunif : TendstoUniformlyOn (fun n p ↦ (picardIter T a F u₀ R₀ S₀ n).1 p) u atTop
        (Set.Icc 0 T ×ˢ Set.univ) ∧
      TendstoUniformlyOn (fun n p ↦ (picardIter T a F u₀ R₀ S₀ n).2.1 p) R atTop
        (Set.Icc 0 T ×ˢ Set.univ) ∧
      TendstoUniformlyOn (fun n p ↦ (picardIter T a F u₀ R₀ S₀ n).2.2 p) S atTop
        (Set.Icc 0 T ×ˢ Set.univ) := by
    have hex : ∀ ε > 0, ∃ N : ℕ, 2 * (1 / 2 : ℝ) ^ N * M₀ < ε := by
      intro ε hε
      have ht0 : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n * M₀) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_mul 2).mul_const M₀
      exact ((tendsto_order.mp ht0).2 ε hε).exists
    refine ⟨Metric.tendstoUniformlyOn_iff.mpr ?_, Metric.tendstoUniformlyOn_iff.mpr ?_,
      Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    · intro ε hε
      obtain ⟨N, hN⟩ := hex ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 : 2 * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) zero_le_two) hM₀_nn
      exact ((hrate n t ht x).1).trans_lt (h1.trans_lt hN)
    · intro ε hε
      obtain ⟨N, hN⟩ := hex ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 : 2 * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) zero_le_two) hM₀_nn
      exact ((hrate n t ht x).2.1).trans_lt (h1.trans_lt hN)
    · intro ε hε
      obtain ⟨N, hN⟩ := hex ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ⟨t, x⟩ ⟨ht, _⟩ ↦ ?_⟩
      rw [Real.dist_eq]
      have h1 : 2 * (1 / 2 : ℝ) ^ n * M₀ ≤ 2 * (1 / 2 : ℝ) ^ N * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) zero_le_two) hM₀_nn
      exact ((hrate n t ht x).2.2).trans_lt (h1.trans_lt hN)
  have hu_cont : ContinuousOn u (Set.Icc 0 T ×ˢ Set.univ) :=
    hunif.1.continuousOn (Frequently.of_forall fun n ↦
      ((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ n).1).1.continuousOn)
  have hR_cont : ContinuousOn R (Set.Icc 0 T ×ˢ Set.univ) :=
    hunif.2.1.continuousOn (Frequently.of_forall fun n ↦
      ((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp (h_inv T hT_T₀ n).2.1).1.continuousOn)
  have hS_cont : ContinuousOn S (Set.Icc 0 T ×ˢ Set.univ) :=
    hunif.2.2.continuousOn (Frequently.of_forall fun n ↦
      ((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp (h_inv T hT_T₀ n).2.2.1).1.continuousOn)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT_pos.le⟩
  have hinit_lim : ∀ x : ℝ, u (0, x) = u₀ x ∧ R (0, x) = R₀ x ∧ S (0, x) = S₀ x := fun x ↦ by
    obtain ⟨htu, htR, htS⟩ := htend_pt h0_mem x
    exact ⟨tendsto_nhds_unique htu (tendsto_const_nhds.congr fun n ↦
        ((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ n).1).2.1 x |>.symm),
      tendsto_nhds_unique htR (tendsto_const_nhds.congr fun n ↦
        ((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp (h_inv T hT_T₀ n).2.1).2.1 x |>.symm),
      tendsto_nhds_unique htS (tendsto_const_nhds.congr fun n ↦
        ((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp (h_inv T hT_T₀ n).2.2.1).2.1 x |>.symm)⟩
  have hbnd_lim : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      (A₀ * japaneseBracket x ^ (-α) ≤ u (t, x) ∧ u (t, x) ≤ A₁) ∧
      |R (t, x)| ≤ A₃ * japaneseBracket x ^ (-β) ∧
      |S (t, x)| ≤ A₃ * japaneseBracket x ^ (-β) := fun t ht x ↦ by
    obtain ⟨htu, htR, htS⟩ := htend_pt ht x
    refine ⟨⟨le_of_tendsto_of_tendsto' tendsto_const_nhds htu fun n ↦
        (((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ n).1).2.2.1 t ht x).1,
      le_of_tendsto_of_tendsto' htu tendsto_const_nhds fun n ↦
        (((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ n).1).2.2.1 t ht x).2⟩,
      le_of_tendsto_of_tendsto' ((continuous_abs.tendsto _).comp htR) tendsto_const_nhds fun n ↦
        ((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp (h_inv T hT_T₀ n).2.1).2.2.1 t ht x,
      le_of_tendsto_of_tendsto' ((continuous_abs.tendsto _).comp htS) tendsto_const_nhds fun n ↦
        ((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp (h_inv T hT_T₀ n).2.2.1).2.2.1 t ht x⟩
  have hRS_lip_lim : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc 0 T → t₂ ∈ Set.Icc 0 T → ∀ x₁ x₂ : ℝ,
      |R (t₁, x₁) - R (t₂, x₂)| + |S (t₁, x₁) - S (t₂, x₂)| ≤
        2 * (A₄ + A₅) * (|t₁ - t₂| + |x₁ - x₂|) := fun {t₁ t₂} ht₁ ht₂ x₁ x₂ ↦ by
    obtain ⟨_, htR₁, htS₁⟩ := htend_pt ht₁ x₁
    obtain ⟨_, htR₂, htS₂⟩ := htend_pt ht₂ x₂
    exact le_of_tendsto_of_tendsto'
      (((continuous_abs.tendsto _).comp (htR₁.sub htR₂)).add
        ((continuous_abs.tendsto _).comp (htS₁.sub htS₂)))
      tendsto_const_nhds fun n ↦ (h_inv T hT_T₀ n).2.2.2.1 ht₁ ht₂ x₁ x₂
  have hu_eq_phiU : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, u (t, x) = phiU u₀ R S (t, x) := by
    intro t ht x
    obtain ⟨htu, _, _⟩ := htend_pt ht x
    have hint_tend : Tendsto (fun n : ℕ ↦
        u₀ x + ∫ s in (0 : ℝ)..t,
          ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x) +
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x)) / 2)
        atTop (𝓝 (phiU u₀ R S (t, x))) := by
      rw [phiU_def]
      refine tendsto_const_nhds.add ?_
      have hsub := Set.uIcc_subset_Icc h0_mem ht
      have hunif_s : TendstoUniformlyOn
          (fun n : ℕ ↦ fun s : ℝ ↦
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x) +
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x)) / 2)
          (fun s : ℝ ↦ (R (s, x) + S (s, x)) / 2) atTop (Set.uIcc 0 t) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hunif.2.1 ε hε)
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp hunif.2.2 ε hε)
        refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn s hs ↦ ?_⟩
        have h1 := hN₁ (n + 1) (by omega) (s, x) ⟨hsub hs, mem_univ _⟩
        have h2 := hN₂ (n + 1) (by omega) (s, x) ⟨hsub hs, mem_univ _⟩
        rw [Real.dist_eq] at h1 h2 ⊢
        have halg : (R (s, x) + S (s, x)) / 2 -
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x) +
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x)) / 2 =
            ((R (s, x) - (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x)) +
              (S (s, x) - (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x))) / 2 := by ring
        rw [halg, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have htri := abs_add_le
          (R (s, x) - (picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x))
          (S (s, x) - (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x))
        linarith
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif_s (ε / (T + 1)) (by positivity))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hi_n : IntervalIntegrable (fun s ↦
          ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x) +
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x)) / 2) volume 0 t := by
        have hRc := (((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp
            (h_inv T hT_T₀ (n + 1)).2.1).1.continuousOn).comp
          (continuousOn_id.prodMk (continuousOn_const (c := x))) fun s hs ↦ ⟨hs, mem_univ _⟩
        have hSc := (((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp
            (h_inv T hT_T₀ (n + 1)).2.2.1).1.continuousOn).comp
          (continuousOn_id.prodMk (continuousOn_const (c := x))) fun s hs ↦ ⟨hs, mem_univ _⟩
        exact (((hRc.add hSc).div_const 2).mono hsub).intervalIntegrable
      have hi_lim : IntervalIntegrable (fun s ↦ (R (s, x) + S (s, x)) / 2) volume 0 t := by
        have hRc := hR_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := x)))
          fun s hs ↦ ⟨hs, mem_univ _⟩
        have hSc := hS_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := x)))
          fun s hs ↦ ⟨hs, mem_univ _⟩
        exact (((hRc.add hSc).div_const 2).mono hsub).intervalIntegrable
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_n hi_lim]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (T + 1))
        fun s hs ↦ by
          rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
          exact (hN n hn s (Set.uIoc_subset_uIcc hs)).le
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
      have hT1 : 0 < T + 1 := by positivity
      calc |∫ s in (0 : ℝ)..t,
            (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x) +
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x)) / 2 -
              (R (s, x) + S (s, x)) / 2)|
          ≤ (ε / (T + 1)) * t := hnorm
        _ < (ε / (T + 1)) * (T + 1) := mul_lt_mul_of_pos_left (by linarith [ht.2]) (by positivity)
        _ = ε := div_mul_cancel₀ _ hT1.ne'
    have htu_shift : Tendsto (fun n : ℕ ↦ (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, x))
        atTop (𝓝 (u (t, x))) := htu.comp (tendsto_add_atTop_nat 1)
    have hint_eq : ∀ n : ℕ, (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, x) =
        u₀ x + ∫ s in (0 : ℝ)..t,
          ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, x) +
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, x)) / 2 := fun n ↦ by
      rw [picardIter_succ]; dsimp only; rw [phiU_def]
    exact tendsto_nhds_unique htu_shift (hint_tend.congr fun n ↦ (hint_eq n).symm)
  -- Step 5: `C¹` regularity of `u` via uniform convergence of `spaceDeriv u_{n+2}` on open balls
  let G : ℝ × ℝ → ℝ := fun p ↦
    deriv u₀ p.2 +
      ((R p - S p) / (2 * u p ^ a) - (R₀ p.2 - S₀ p.2) / (2 * u₀ p.2 ^ a)) +
      (∫ s in (0 : ℝ)..p.1,
        a * (R (s, p.2) - S (s, p.2)) * ((R (s, p.2) + S (s, p.2)) / 2) /
          (2 * u (s, p.2) ^ (a + 1))) +
      ∫ s in (0 : ℝ)..p.1,
        (nonlinN2 a (u (s, p.2)) (R (s, p.2)) (S (s, p.2)) -
          nonlinN1 a (u (s, p.2)) (R (s, p.2)) (S (s, p.2))) / (2 * u (s, p.2) ^ a)
  have hunif_G : ∀ t ∈ Set.Icc 0 T, ∀ x₀ : ℝ, TendstoUniformlyOn
      (fun n : ℕ ↦ fun y : ℝ ↦ spaceDeriv (picardIter T a F u₀ R₀ S₀ (n + 2)).1 (t, y))
      (fun y : ℝ ↦ G (t, y)) atTop (Set.Ioo (x₀ - 1) (x₀ + 1)) := by
    intro t ht x₀
    let I_open : Set ℝ := Set.Ioo (x₀ - 1) (x₀ + 1)
    let K_box : ℝ := |x₀| + 1
    let m₀ : ℝ := A₀ * japaneseBracket K_box ^ (-α)
    have hm₀_pos : 0 < m₀ := mul_pos hA₀ (japaneseBracket_rpow_pos K_box (-α))
    have hm₀_le_jb : ∀ y ∈ I_open, m₀ ≤ A₀ * japaneseBracket y ^ (-α) := fun y hy ↦ by
      have hy_abs : |y| ≤ K_box := abs_le.mpr ⟨by linarith [hy.1, neg_abs_le x₀],
        by linarith [hy.2, le_abs_self x₀]⟩
      have hjb_le : japaneseBracket y ≤ japaneseBracket K_box := by
        rw [japaneseBracket_eq_sqrt, japaneseBracket_eq_sqrt]
        exact Real.sqrt_le_sqrt (by
          have hsq : y ^ 2 ≤ K_box ^ 2 := by
            rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
          linarith)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (japaneseBracket_pos y) hjb_le (neg_nonpos.mpr hα)) hA₀.le
    obtain ⟨K_alg, hK_nn, hK⟩ := picard_grad_algebraic_bound (A₁ := A₁) ha hm₀_pos hA₃
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hex : ∃ N : ℕ, (1 + 2 * T) * K_alg * (2 * (1 / 2 : ℝ) ^ (N + 1) * M₀) < ε := by
      have ht0 : Tendsto (fun n : ℕ ↦ (1 + 2 * T) * K_alg * (2 * (1 / 2 : ℝ) ^ (n + 1) * M₀))
          atTop (𝓝 0) := by
        simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)).const_mul 2).mul_const M₀).const_mul ((1 + 2 * T) * K_alg)
      exact ((tendsto_order.mp ht0).2 ε hε).exists
    obtain ⟨N, hN⟩ := hex
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn y hy ↦ ?_⟩
    rw [Real.dist_eq, spaceDeriv_picardIter_succ_eq hT_pos ha hαβ hA₀ hA₂_pos.le
      hu₀_cd hR₀_cd hS₀_cd hF_cd n
      ⟨(h_inv T hT_T₀ n).1, (h_inv T hT_T₀ n).2.1, (h_inv T hT_T₀ n).2.2.1⟩
      ⟨(h_inv T hT_T₀ (n + 1)).1, (h_inv T hT_T₀ (n + 1)).2.1, (h_inv T hT_T₀ (n + 1)).2.2.1⟩
      ht y]
    let δ_n : ℝ := 2 * (1 / 2 : ℝ) ^ (n + 1) * M₀
    have hδn_nn : 0 ≤ δ_n := by positivity
    have h_pt_all : ∀ s ∈ Set.Icc 0 T,
        |((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, y) -
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, y)) /
          (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ a) -
          (R (s, y) - S (s, y)) / (2 * u (s, y) ^ a)| +
        |a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, y) -
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, y)) *
          (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y) +
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) / 2) /
          (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ (a + 1)) -
          a * (R (s, y) - S (s, y)) * ((R (s, y) + S (s, y)) / 2) /
            (2 * u (s, y) ^ (a + 1))| +
        |(nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) -
          nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) /
          (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ a) -
          (nonlinN2 a (u (s, y)) (R (s, y)) (S (s, y)) -
            nonlinN1 a (u (s, y)) (R (s, y)) (S (s, y))) /
            (2 * u (s, y) ^ a)| ≤ K_alg * δ_n := by
      intro s hs
      have hu1_b := ((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp
        (h_inv T hT_T₀ (n + 1)).1).2.2.1 s hs y
      have hu_b := (hbnd_lim s hs y).1
      have hR1_b := (((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp
        (h_inv T hT_T₀ (n + 1)).2.1).2.2.1 s hs y).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn))
      have hS1_b := (((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp
        (h_inv T hT_T₀ (n + 1)).2.2.1).2.2.1 s hs y).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn))
      have hR2_b := (((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp
        (h_inv T hT_T₀ (n + 2)).2.1).2.2.1 s hs y).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn))
      have hS2_b := (((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp
        (h_inv T hT_T₀ (n + 2)).2.2.1).2.2.1 s hs y).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn))
      have hR_b := ((hbnd_lim s hs y).2.1).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn))
      have hS_b := ((hbnd_lim s hs y).2.2).trans
        (mul_le_of_le_one_right hA₃.le (japaneseBracket_rpow_neg_le_one y hβ_nn))
      have hr1 := hrate (n + 1) s hs y
      have hr2 := hrate (n + 2) s hs y
      have hhalf : 2 * (1 / 2 : ℝ) ^ (n + 2) * M₀ ≤ δ_n := by
        dsimp [δ_n]; rw [pow_succ]; nlinarith
      exact hK _ _ _ _ _ _ _ _ _ _
        ⟨(hm₀_le_jb y hy).trans hu1_b.1, hu1_b.2⟩ ⟨(hm₀_le_jb y hy).trans hu_b.1, hu_b.2⟩
        hR1_b hS1_b hR_b hS_b hR2_b hS2_b hR_b hS_b δ_n hδn_nn
        (by rw [abs_sub_comm]; exact hr1.1)
        (by rw [abs_sub_comm]; exact hr1.2.1)
        (by rw [abs_sub_comm]; exact hr1.2.2)
        (by rw [abs_sub_comm]; exact hr2.2.1.trans hhalf)
        (by rw [abs_sub_comm]; exact hr2.2.2.trans hhalf)
    have hsub := Set.uIcc_subset_Icc h0_mem ht
    have h_int1_diff : |(∫ s in (0 : ℝ)..t,
        a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, y) -
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, y)) *
          (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y) +
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) / 2) /
          (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ (a + 1))) -
        ∫ s in (0 : ℝ)..t,
          a * (R (s, y) - S (s, y)) * ((R (s, y) + S (s, y)) / 2) /
            (2 * u (s, y) ^ (a + 1))| ≤ K_alg * δ_n * T := by
      have hi_n : IntervalIntegrable (fun s ↦
          a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, y) -
              (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, y)) *
            (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y) +
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) / 2) /
            (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ (a + 1))) volume 0 t := by
        have hc : ContinuousOn (fun s ↦
            a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, y) -
                (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, y)) *
              (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y) +
                (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) / 2) /
              (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ (a + 1))) (Set.Icc 0 T) := by
          have hR2c := (((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp
              (h_inv T hT_T₀ (n + 2)).2.1).1.continuousOn).comp
            (continuousOn_id.prodMk (continuousOn_const (c := y))) fun s hs ↦ ⟨hs, mem_univ _⟩
          have hS2c := (((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp
              (h_inv T hT_T₀ (n + 2)).2.2.1).1.continuousOn).comp
            (continuousOn_id.prodMk (continuousOn_const (c := y))) fun s hs ↦ ⟨hs, mem_univ _⟩
          have hR1c := (((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp
              (h_inv T hT_T₀ (n + 1)).2.1).1.continuousOn).comp
            (continuousOn_id.prodMk (continuousOn_const (c := y))) fun s hs ↦ ⟨hs, mem_univ _⟩
          have hS1c := (((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp
              (h_inv T hT_T₀ (n + 1)).2.2.1).1.continuousOn).comp
            (continuousOn_id.prodMk (continuousOn_const (c := y))) fun s hs ↦ ⟨hs, mem_univ _⟩
          have hu1c := (((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp
              (h_inv T hT_T₀ (n + 1)).1).1.continuousOn).comp
            (continuousOn_id.prodMk (continuousOn_const (c := y))) fun s hs ↦ ⟨hs, mem_univ _⟩
          exact (((continuousOn_const.mul (hR2c.sub hS2c)).mul ((hR1c.add hS1c).div_const 2)).div
            (continuousOn_const.mul (hu1c.rpow_const fun s hs ↦
              Or.inl (lt_of_lt_of_le hm₀_pos ((hm₀_le_jb y hy).trans
                (((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp
                  (h_inv T hT_T₀ (n + 1)).1).2.2.1 s hs y).1)).ne'))
            fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (lt_of_lt_of_le hm₀_pos
              ((hm₀_le_jb y hy).trans (((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp
                (h_inv T hT_T₀ (n + 1)).1).2.2.1 s hs y).1)) (a + 1)).ne')
        exact (hc.mono hsub).intervalIntegrable
      have hi_lim : IntervalIntegrable (fun s ↦
          a * (R (s, y) - S (s, y)) * ((R (s, y) + S (s, y)) / 2) /
            (2 * u (s, y) ^ (a + 1))) volume 0 t := by
        have hRc := hR_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := y)))
          fun s hs ↦ ⟨hs, mem_univ _⟩
        have hSc := hS_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := y)))
          fun s hs ↦ ⟨hs, mem_univ _⟩
        have huc := hu_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := y)))
          fun s hs ↦ ⟨hs, mem_univ _⟩
        have hc : ContinuousOn (fun s ↦
            a * (R (s, y) - S (s, y)) * ((R (s, y) + S (s, y)) / 2) /
              (2 * u (s, y) ^ (a + 1))) (Set.Icc 0 T) :=
          (((continuousOn_const.mul (hRc.sub hSc)).mul ((hRc.add hSc).div_const 2)).div
            (continuousOn_const.mul (huc.rpow_const fun s hs ↦
              Or.inl (lt_of_lt_of_le hm₀_pos ((hm₀_le_jb y hy).trans
                (hbnd_lim s hs y).1.1)).ne'))
            fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (lt_of_lt_of_le hm₀_pos
              ((hm₀_le_jb y hy).trans (hbnd_lim s hs y).1.1)) (a + 1)).ne')
        exact (hc.mono hsub).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi_n hi_lim]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := K_alg * δ_n)
        fun s hs ↦ by
          rw [Real.norm_eq_abs]
          have h1 := h_pt_all s (hsub (Set.uIoc_subset_uIcc hs))
          exact ((le_add_of_nonneg_of_le (abs_nonneg _) le_rfl).trans
            (le_add_of_le_of_nonneg le_rfl (abs_nonneg _))).trans h1
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have h_int2_diff : |(∫ s in (0 : ℝ)..t,
        (nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) -
          nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) /
          (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ a)) -
        ∫ s in (0 : ℝ)..t,
          (nonlinN2 a (u (s, y)) (R (s, y)) (S (s, y)) -
            nonlinN1 a (u (s, y)) (R (s, y)) (S (s, y))) /
            (2 * u (s, y) ^ a)| ≤ K_alg * δ_n * T := by
      have hi_n : IntervalIntegrable (fun s ↦
          (nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) -
            nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) /
            (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ a)) volume 0 t := by
        have hR1c := (((inSetY_iff T a α β A₃ A₄ A₅ R₀ _).mp
            (h_inv T hT_T₀ (n + 1)).2.1).1.continuousOn).comp
          (continuousOn_id.prodMk (continuousOn_const (c := y))) fun s hs ↦ ⟨hs, mem_univ _⟩
        have hS1c := (((inSetY_iff T a α β A₃ A₄ A₅ S₀ _).mp
            (h_inv T hT_T₀ (n + 1)).2.2.1).1.continuousOn).comp
          (continuousOn_id.prodMk (continuousOn_const (c := y))) fun s hs ↦ ⟨hs, mem_univ _⟩
        have hu1c := (((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp
            (h_inv T hT_T₀ (n + 1)).1).1.continuousOn).comp
          (continuousOn_id.prodMk (continuousOn_const (c := y))) fun s hs ↦ ⟨hs, mem_univ _⟩
        have hu1p : ∀ s ∈ Set.Icc 0 T,
            0 < (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) := fun s hs ↦
          lt_of_lt_of_le hm₀_pos ((hm₀_le_jb y hy).trans
            (((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp
              (h_inv T hT_T₀ (n + 1)).1).2.2.1 s hs y).1)
        have hN2c : ContinuousOn (fun s ↦
            nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) (Set.Icc 0 T) :=
          ((((continuousOn_const (c := a)).div (continuousOn_const.mul hu1c)
            fun s hs ↦ mul_ne_zero two_ne_zero (hu1p s hs).ne').mul
            ((hS1c.pow 2).sub (hR1c.mul hS1c))).congr fun s _ ↦ nonlinN2_def _ _ _ _)
        have hN1c : ContinuousOn (fun s ↦
            nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) (Set.Icc 0 T) :=
          ((((continuousOn_const (c := a)).div (continuousOn_const.mul hu1c)
            fun s hs ↦ mul_ne_zero two_ne_zero (hu1p s hs).ne').mul
            ((hR1c.pow 2).sub (hR1c.mul hS1c))).congr fun s _ ↦ nonlinN1_def _ _ _ _)
        have hc : ContinuousOn (fun s ↦
            (nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) -
              nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) /
              (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ a)) (Set.Icc 0 T) :=
          ((hN2c.sub hN1c).div (continuousOn_const.mul (hu1c.rpow_const
            fun s hs ↦ Or.inl (hu1p s hs).ne'))
            fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hu1p s hs) a).ne')
        exact (hc.mono hsub).intervalIntegrable
      have hi_lim : IntervalIntegrable (fun s ↦
          (nonlinN2 a (u (s, y)) (R (s, y)) (S (s, y)) -
            nonlinN1 a (u (s, y)) (R (s, y)) (S (s, y))) /
            (2 * u (s, y) ^ a)) volume 0 t := by
        have hRc := hR_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := y)))
          fun s hs ↦ ⟨hs, mem_univ _⟩
        have hSc := hS_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := y)))
          fun s hs ↦ ⟨hs, mem_univ _⟩
        have huc := hu_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := y)))
          fun s hs ↦ ⟨hs, mem_univ _⟩
        have hup : ∀ s ∈ Set.Icc 0 T, 0 < u (s, y) := fun s hs ↦
          lt_of_lt_of_le hm₀_pos ((hm₀_le_jb y hy).trans (hbnd_lim s hs y).1.1)
        have hN2c : ContinuousOn (fun s ↦
            nonlinN2 a (u (s, y)) (R (s, y)) (S (s, y))) (Set.Icc 0 T) :=
          ((((continuousOn_const (c := a)).div (continuousOn_const.mul huc)
            fun s hs ↦ mul_ne_zero two_ne_zero (hup s hs).ne').mul
            ((hSc.pow 2).sub (hRc.mul hSc))).congr fun s _ ↦ nonlinN2_def _ _ _ _)
        have hN1c : ContinuousOn (fun s ↦
            nonlinN1 a (u (s, y)) (R (s, y)) (S (s, y))) (Set.Icc 0 T) :=
          ((((continuousOn_const (c := a)).div (continuousOn_const.mul huc)
            fun s hs ↦ mul_ne_zero two_ne_zero (hup s hs).ne').mul
            ((hRc.pow 2).sub (hRc.mul hSc))).congr fun s _ ↦ nonlinN1_def _ _ _ _)
        have hc : ContinuousOn (fun s ↦
            (nonlinN2 a (u (s, y)) (R (s, y)) (S (s, y)) -
              nonlinN1 a (u (s, y)) (R (s, y)) (S (s, y))) /
              (2 * u (s, y) ^ a)) (Set.Icc 0 T) :=
          ((hN2c.sub hN1c).div (continuousOn_const.mul (huc.rpow_const
            fun s hs ↦ Or.inl (hup s hs).ne'))
            fun s hs ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hup s hs) a).ne')
        exact (hc.mono hsub).intervalIntegrable
      rw [← intervalIntegral.integral_sub hi_n hi_lim]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := K_alg * δ_n)
        fun s hs ↦ by
          rw [Real.norm_eq_abs]
          have h1 := h_pt_all s (hsub (Set.uIoc_subset_uIcc hs))
          exact (le_add_of_nonneg_of_le
            (add_nonneg (abs_nonneg _) (abs_nonneg _)) le_rfl).trans h1
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hnorm
      exact hnorm.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have h_t := h_pt_all t ht
    have h_b0 : |((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (t, y) -
        (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (t, y)) /
        (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, y) ^ a) -
        (R (t, y) - S (t, y)) / (2 * u (t, y) ^ a)| ≤ K_alg * δ_n := by
      linarith [abs_nonneg (a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (t, y) -
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (t, y)) *
          (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (t, y) +
            (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (t, y)) / 2) /
          (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, y) ^ (a + 1)) -
          a * (R (t, y) - S (t, y)) * ((R (t, y) + S (t, y)) / 2) /
            (2 * u (t, y) ^ (a + 1))),
        abs_nonneg ((nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (t, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (t, y)) -
          nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (t, y))
            ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (t, y))) /
          (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, y) ^ a) -
          (nonlinN2 a (u (t, y)) (R (t, y)) (S (t, y)) -
            nonlinN1 a (u (t, y)) (R (t, y)) (S (t, y))) / (2 * u (t, y) ^ a))]
    have hδn_mono : δ_n ≤ 2 * (1 / 2 : ℝ) ^ (N + 1) * M₀ := by
      dsimp [δ_n]
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      gcongr
    have hsum_le : |G (t, y) - (deriv u₀ y +
        (((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (t, y) -
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (t, y)) /
          (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, y) ^ a) -
          (R₀ y - S₀ y) / (2 * u₀ y ^ a)) +
        (∫ s in (0 : ℝ)..t,
          a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, y) -
              (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, y)) *
            (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y) +
              (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) / 2) /
            (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ (a + 1))) +
        ∫ s in (0 : ℝ)..t,
          (nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) -
            nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
              ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) /
            (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ a))| ≤
        K_alg * δ_n + K_alg * δ_n * T + K_alg * δ_n * T := by
      dsimp [G]
      have htri1 := abs_add_le
        ((R (t, y) - S (t, y)) / (2 * u (t, y) ^ a) -
          ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (t, y) -
            (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (t, y)) /
          (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, y) ^ a))
        (((∫ s in (0 : ℝ)..t,
            a * (R (s, y) - S (s, y)) * ((R (s, y) + S (s, y)) / 2) /
              (2 * u (s, y) ^ (a + 1))) -
          ∫ s in (0 : ℝ)..t,
            a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, y) -
                (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, y)) *
              (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y) +
                (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) / 2) /
              (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ (a + 1))) +
        ((∫ s in (0 : ℝ)..t,
            (nonlinN2 a (u (s, y)) (R (s, y)) (S (s, y)) -
              nonlinN1 a (u (s, y)) (R (s, y)) (S (s, y))) /
              (2 * u (s, y) ^ a)) -
          ∫ s in (0 : ℝ)..t,
            (nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) -
              nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) /
              (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ a)))
      have htri2 := abs_add_le
        ((∫ s in (0 : ℝ)..t,
            a * (R (s, y) - S (s, y)) * ((R (s, y) + S (s, y)) / 2) /
              (2 * u (s, y) ^ (a + 1))) -
          ∫ s in (0 : ℝ)..t,
            a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, y) -
                (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, y)) *
              (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y) +
                (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) / 2) /
              (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ (a + 1)))
        ((∫ s in (0 : ℝ)..t,
            (nonlinN2 a (u (s, y)) (R (s, y)) (S (s, y)) -
              nonlinN1 a (u (s, y)) (R (s, y)) (S (s, y))) /
              (2 * u (s, y) ^ a)) -
          ∫ s in (0 : ℝ)..t,
            (nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) -
              nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
                ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) /
              (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ a))
      rw [abs_sub_comm] at h_b0 h_int1_diff h_int2_diff
      have halg_eq : deriv u₀ y + ((R (t, y) - S (t, y)) / (2 * u (t, y) ^ a) -
          (R₀ y - S₀ y) / (2 * u₀ y ^ a)) +
          (∫ s in (0 : ℝ)..t,
            a * (R (s, y) - S (s, y)) * ((R (s, y) + S (s, y)) / 2) /
              (2 * u (s, y) ^ (a + 1))) +
          (∫ s in (0 : ℝ)..t,
            (nonlinN2 a (u (s, y)) (R (s, y)) (S (s, y)) -
              nonlinN1 a (u (s, y)) (R (s, y)) (S (s, y))) /
              (2 * u (s, y) ^ a)) -
          (deriv u₀ y +
            (((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (t, y) -
                (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (t, y)) /
              (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, y) ^ a) -
              (R₀ y - S₀ y) / (2 * u₀ y ^ a)) +
            (∫ s in (0 : ℝ)..t,
              a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, y) -
                  (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, y)) *
                (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y) +
                  (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) / 2) /
                (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ (a + 1))) +
            ∫ s in (0 : ℝ)..t,
              (nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
                  ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
                  ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) -
                nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
                  ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
                  ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) /
                (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ a)) =
          ((R (t, y) - S (t, y)) / (2 * u (t, y) ^ a) -
            ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (t, y) -
              (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (t, y)) /
            (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (t, y) ^ a)) +
          (((∫ s in (0 : ℝ)..t,
              a * (R (s, y) - S (s, y)) * ((R (s, y) + S (s, y)) / 2) /
                (2 * u (s, y) ^ (a + 1))) -
            ∫ s in (0 : ℝ)..t,
              a * ((picardIter T a F u₀ R₀ S₀ (n + 2)).2.1 (s, y) -
                  (picardIter T a F u₀ R₀ S₀ (n + 2)).2.2 (s, y)) *
                (((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y) +
                  (picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) / 2) /
                (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ (a + 1))) +
          ((∫ s in (0 : ℝ)..t,
              (nonlinN2 a (u (s, y)) (R (s, y)) (S (s, y)) -
                nonlinN1 a (u (s, y)) (R (s, y)) (S (s, y))) /
                (2 * u (s, y) ^ a)) -
            ∫ s in (0 : ℝ)..t,
              (nonlinN2 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
                  ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
                  ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y)) -
                nonlinN1 a ((picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y))
                  ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.1 (s, y))
                  ((picardIter T a F u₀ R₀ S₀ (n + 1)).2.2 (s, y))) /
                (2 * (picardIter T a F u₀ R₀ S₀ (n + 1)).1 (s, y) ^ a))) := by ring
      rw [halg_eq]; linarith
    refine hsum_le.trans_lt ?_
    calc K_alg * δ_n + K_alg * δ_n * T + K_alg * δ_n * T
        = (1 + 2 * T) * K_alg * δ_n := by ring
      _ ≤ (1 + 2 * T) * K_alg * (2 * (1 / 2 : ℝ) ^ (N + 1) * M₀) :=
          mul_le_mul_of_nonneg_left hδn_mono (mul_nonneg (by positivity) hK_nn)
      _ < ε := hN
  have hu_sp_deriv : ∀ t ∈ Set.Icc 0 T, ∀ x₀ : ℝ,
      HasDerivAt (fun y ↦ u (t, y)) (G (t, x₀)) x₀ := fun t ht x₀ ↦
    hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo (hunif_G t ht x₀)
      (Filter.Eventually.of_forall fun n y _ ↦
        ContDiffOn.hasDerivAt_spaceDeriv
          ((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ (n + 2)).1).1 ht)
      (fun y _ ↦ (htend_pt ht y).1.comp (tendsto_add_atTop_nat 2))
      ⟨sub_one_lt x₀, lt_add_one x₀⟩
  have hu_sp_eq : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, spaceDeriv u (t, x) = G (t, x) := fun t ht x ↦ by
    rw [spaceDeriv_def]; exact (hu_sp_deriv t ht x).deriv
  have hu_pos_all : ∀ p ∈ Set.Icc 0 T ×ˢ Set.univ, 0 < u p := fun p hp ↦
    lt_of_lt_of_le (mul_pos hA₀ (japaneseBracket_rpow_pos p.2 (-α))) (hbnd_lim p.1 hp.1 p.2).1.1
  have hu0_pos_all : ∀ x : ℝ, 0 < u₀ x := fun x ↦
    lt_of_lt_of_le (mul_pos (by positivity) (japaneseBracket_rpow_pos x (-α))) (hu₀_bnd x).1
  have hG_cont : ContinuousOn G (Set.Icc 0 T ×ˢ Set.univ) := by
    have hdu₀ : ContinuousOn (fun p : ℝ × ℝ ↦ deriv u₀ p.2) (Set.Icc 0 T ×ˢ Set.univ) :=
      ((hu₀_cd.continuous_deriv le_rfl).comp continuous_snd).continuousOn
    have hu_pow_a : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * u p ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
      continuousOn_const.mul (hu_cont.rpow_const fun p hp ↦ Or.inl (hu_pos_all p hp).ne')
    have hu0_pow_a : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * u₀ p.2 ^ a) (Set.Icc 0 T ×ˢ Set.univ) :=
      continuousOn_const.mul (((hu₀_cd.continuous.comp continuous_snd).continuousOn).rpow_const
        fun p _ ↦ Or.inl (hu0_pos_all p.2).ne')
    have hbd_term : ContinuousOn (fun p : ℝ × ℝ ↦
        (R p - S p) / (2 * u p ^ a) - (R₀ p.2 - S₀ p.2) / (2 * u₀ p.2 ^ a))
        (Set.Icc 0 T ×ˢ Set.univ) :=
      ((hR_cont.sub hS_cont).div hu_pow_a fun p hp ↦
        mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hu_pos_all p hp) a).ne').sub
        ((((hR₀_cd.continuous.comp continuous_snd).sub
          (hS₀_cd.continuous.comp continuous_snd)).continuousOn).div hu0_pow_a
          fun p _ ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hu0_pos_all p.2) a).ne')
    have hi1_c := continuousOn_intervalIntegral_param hT_pos (f := fun p ↦
        a * (R p - S p) * ((R p + S p) / 2) / (2 * u p ^ (a + 1))) <|
      (((continuousOn_const.mul (hR_cont.sub hS_cont)).mul ((hR_cont.add hS_cont).div_const 2)).div
        (continuousOn_const.mul (hu_cont.rpow_const fun p hp ↦ Or.inl (hu_pos_all p hp).ne'))
        fun p hp ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hu_pos_all p hp) (a + 1)).ne')
    have hN2_c : ContinuousOn (fun p ↦ nonlinN2 a (u p) (R p) (S p)) (Set.Icc 0 T ×ˢ Set.univ) :=
      ((((continuousOn_const (c := a)).div (continuousOn_const.mul hu_cont)
        fun p hp ↦ mul_ne_zero two_ne_zero (hu_pos_all p hp).ne').mul
        ((hS_cont.pow 2).sub (hR_cont.mul hS_cont))).congr fun p _ ↦ nonlinN2_def _ _ _ _)
    have hN1_c : ContinuousOn (fun p ↦ nonlinN1 a (u p) (R p) (S p)) (Set.Icc 0 T ×ˢ Set.univ) :=
      ((((continuousOn_const (c := a)).div (continuousOn_const.mul hu_cont)
        fun p hp ↦ mul_ne_zero two_ne_zero (hu_pos_all p hp).ne').mul
        ((hR_cont.pow 2).sub (hR_cont.mul hS_cont))).congr fun p _ ↦ nonlinN1_def _ _ _ _)
    have hi2_c := continuousOn_intervalIntegral_param hT_pos (f := fun p ↦
        (nonlinN2 a (u p) (R p) (S p) - nonlinN1 a (u p) (R p) (S p)) / (2 * u p ^ a)) <|
      ((hN2_c.sub hN1_c).div hu_pow_a
        fun p hp ↦ mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos (hu_pos_all p hp) a).ne')
    exact ((hdu₀.add hbd_term).add hi1_c).add hi2_c
  have hu_td_ioo : ∀ t ∈ Set.Ioo 0 T, ∀ x : ℝ,
      HasDerivAt (fun s ↦ u (s, x)) ((R (t, x) + S (t, x)) / 2) t := by
    intro t ht x
    let g_proj : ℝ → ℝ := fun s ↦
      (R (projIcc 0 T hT_pos.le s, x) + S (projIcc 0 T hT_pos.le s, x)) / 2
    have hg_cont : Continuous g_proj :=
      (((hR_cont.add hS_cont).div_const 2).comp_continuous
        ((continuous_subtype_val.comp (continuous_projIcc (h := hT_pos.le))).prodMk
          continuous_const) fun s ↦ ⟨(projIcc 0 T hT_pos.le s).2, mem_univ x⟩)
    have hprim := (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (u₀ x)
    dsimp only [g_proj] at hprim
    rw [projIcc_of_mem hT_pos.le (Ioo_subset_Icc_self ht)] at hprim
    refine hprim.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ ?_)
    dsimp only
    rw [hu_eq_phiU s hs x, phiU_def]
    congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      dsimp only [g_proj]
      rw [projIcc_of_mem hT_pos.le (Set.uIcc_subset_Icc h0_mem hs hτ)]
  have hu_cd : ContDiffOn ℝ 1 u (Set.Icc 0 T ×ˢ Set.univ) :=
    contDiffOn_one_of_partials_interior hT_pos hu_cont
      (ft := fun p ↦ (R p + S p) / 2) (fx := G)
      ((hR_cont.add hS_cont).div_const 2) hG_cont hu_td_ioo hu_sp_deriv
  have hu_td_all : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      timeDeriv T u (t, x) = (R (t, x) + S (t, x)) / 2 := fun t ht x ↦ by
    have hd := TauCeti.hasDerivWithinAt_Icc_of_continuousOn
      (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs ↦ ⟨hs, mem_univ x⟩)
      (((hR_cont.add hS_cont).div_const 2).comp
        (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩)
      (fun s hs ↦ hu_td_ioo s hs x) ht
    rw [timeDeriv_def]
    exact hd.derivWithin ((uniqueDiffOn_Icc hT_pos) t ht)
  have hu_grad_lim : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      u (t, x) ^ a * |spaceDeriv u (t, x)| ≤ A₂ * japaneseBracket x ^ (-β) := by
    intro t ht x
    rw [hu_sp_eq t ht x]
    have htu2 : Tendsto (fun n : ℕ ↦ (picardIter T a F u₀ R₀ S₀ (n + 2)).1 (t, x))
        atTop (𝓝 (u (t, x))) := (htend_pt ht x).1.comp (tendsto_add_atTop_nat 2)
    have hG_t : Tendsto (fun n : ℕ ↦
        spaceDeriv (picardIter T a F u₀ R₀ S₀ (n + 2)).1 (t, x)) atTop (𝓝 (G (t, x))) :=
      (hunif_G t ht x).tendsto_at ⟨sub_one_lt x, lt_add_one x⟩
    have hu_pos : 0 < u (t, x) := hu_pos_all (t, x) ⟨ht, mem_univ x⟩
    have hpow_t : Tendsto (fun n : ℕ ↦ (picardIter T a F u₀ R₀ S₀ (n + 2)).1 (t, x) ^ a)
        atTop (𝓝 (u (t, x) ^ a)) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl hu_pos.ne')).tendsto.comp htu2
    have hlim_G : Tendsto (fun n : ℕ ↦
        (picardIter T a F u₀ R₀ S₀ (n + 2)).1 (t, x) ^ a *
          |spaceDeriv (picardIter T a F u₀ R₀ S₀ (n + 2)).1 (t, x)|) atTop
        (𝓝 (u (t, x) ^ a * |G (t, x)|)) :=
      hpow_t.mul ((continuous_abs.tendsto _).comp hG_t)
    exact le_of_tendsto_of_tendsto' hlim_G tendsto_const_nhds fun n ↦
      ((inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ _).mp (h_inv T hT_T₀ (n + 2)).1).2.2.2.1 t ht x
  have hu_td_bnd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |timeDeriv T u (t, x)| ≤ A₃ * japaneseBracket x ^ (-β) := fun t ht x ↦ by
    rw [hu_td_all t ht x, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have h1 := (hbnd_lim t ht x).2.1
    have h2 := (hbnd_lim t ht x).2.2
    linarith [abs_add_le (R (t, x)) (S (t, x))]
  exact ⟨hrate, hR_cont, hS_cont, fun x ↦ ⟨(hinit_lim x).2.1, (hinit_lim x).2.2⟩,
    fun t ht x ↦ ⟨(hbnd_lim t ht x).2.1, (hbnd_lim t ht x).2.2⟩,
    hRS_lip_lim, hu_eq_phiU,
    (inSetX_iff T a α β A₀ A₁ A₂ A₃ u₀ u).mpr
      ⟨hu_cd, fun x ↦ (hinit_lim x).1, fun t ht x ↦ (hbnd_lim t ht x).1,
        hu_grad_lim, hu_td_bnd⟩⟩

end PicardLimit

end Papers.arxiv_2203_08100
