module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.IterativeDefs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Iterative Linearization Duhamel Representation and Contraction Bounds (`arXiv:2206.11323v2`)

This module proves the modal Fourier ODE, Duhamel integral representation, uniqueness of iterative
steps and sequences, fixed-point compatibility of `IsWeakSolution`, and `UpsilonSpace xbar`
contraction bounds for `\eqref{iterative}` in Section 4 (`elsarticle-template.tex:L794--881`) of
`arXiv:2206.11323v2`.

## Main results

* `iterativeStep_fourier_ode`: modal second-order ODE on `[0, 1]` for `IsIterativeStep`.
* `iterativeStep_fourier_duhamel`: Duhamel integral representation for `uNext` and `uNextX`.
* `iterativeStep_unique`, `iterativeSequence_unique`: uniqueness of iterative steps and sequences.
* `IsWeakSolution.toIsIterativeStep`, `weakSolution_fourier_duhamel`: weak solutions are fixed
  points of the iterative step and satisfy the same Duhamel identity.
* `norm_restrictUpsilon_h01ValCont_sub_le`, `norm_restrictUpsilon_h01GradCont_sub_le`,
  `norm_restrictUpsilon_ux_sub_le`, `norm_restrictUpsilon_operatorPCont_sub_le`: `UpsilonSpace`
  contraction and `P_ε`-continuity bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma proj01_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : proj01 x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

private lemma proj01_val_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (proj01 x).1 = x :=
  congrArg Subtype.val (proj01_of_mem hx)

/-! ### Modal Fourier ODE and Duhamel Representation -/

/-- Second-order Dirichlet sine Fourier ODE satisfied on `[0, 1]` by any iterative step
`IsIterativeStep k γ u0ε prev uNext uNextX uNextXX`. -/
theorem iterativeStep_fourier_ode {k γ : ℝ} {u0ε : H1Unit}
    {prev uNext : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {uNextX : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uNextXX : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (hstep : IsIterativeStep k γ u0ε prev uNext uNextX uNextXX) (j : ℕ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ ⟪h01ValL (uNext (proj01 t)), dirichletSineL2 j⟫)
        ⟪uNextX (proj01 x), dirichletSineL2 j⟫ (Set.Icc 0 1) x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ ⟪uNextX (proj01 t), dirichletSineL2 j⟫)
        (iterBeta k γ j * ⟪h01ValL (prev (proj01 x)), dirichletSineL2 j⟫ -
          dirichletEigenvalue j * ⟪h01ValL (uNext (proj01 x)), dirichletSineL2 j⟫)
        (Set.Icc 0 1) x) := by
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · simpa only [inner_zero_right, zero_add] using
      (hstep.hasDeriv_u x hx).inner ℝ
        (hasDerivWithinAt_const x (Set.Icc 0 1) (dirichletSineL2 j))
  · let ψ : H01Unit := dirichletSineH01 j
    let b : ℝ → ℝ := fun t ↦ ⟪uNextX (proj01 t), dirichletSineL2 j⟫
    let c : ℝ → ℝ := fun t ↦
      iterBeta k γ j * ⟪h01ValL (prev (proj01 t)), dirichletSineL2 j⟫ -
        dirichletEigenvalue j * ⟪h01ValL (uNext (proj01 t)), dirichletSineL2 j⟫
    have halg : ∀ t : ℝ,
        ⟪h01GradL (uNext (proj01 t)), h01GradL ψ⟫ +
          ⟪operatorP k γ (h01ValL (prev (proj01 t))), h01ValL ψ⟫ -
          k ^ 2 * ⟪h01ValL (prev (proj01 t)), h01ValL ψ⟫ = -c t := by
      intro t
      have hgrad : ⟪h01GradL (uNext (proj01 t)), h01GradL ψ⟫ =
          dirichletEigenvalue j * ⟪h01ValL (uNext (proj01 t)), dirichletSineL2 j⟫ := by
        rw [show ψ = dirichletSineH01 j from rfl, h01GradL_dirichletSineH01, inner_smul_right,
          inner_h01Grad_dirichletCosineL2, ← mul_assoc,
          Real.mul_self_sqrt (dirichletEigenvalue_pos j).le]
      have hP : ⟪operatorP k γ (h01ValL (prev (proj01 t))), h01ValL ψ⟫ =
          (if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
            -2 * eigenFreq k j
          else 0) * ⟪h01ValL (prev (proj01 t)), dirichletSineL2 j⟫ := by
        rw [show ψ = dirichletSineH01 j from rfl, h01ValL_dirichletSineH01,
          inner_operatorP_dirichletSineL2]
        split_ifs <;> ring
      have hβ : iterBeta k γ j =
          weakSolution_ode_coeff_freq k γ j + dirichletEigenvalue j := by
        linarith [iterBeta_sub_dirichletEigenvalue k γ j]
      rw [hgrad, hP, show ψ = dirichletSineH01 j from rfl, h01ValL_dirichletSineH01]
      dsimp only [c]
      rw [hβ, weakSolution_ode_coeff_freq_def, eigenFreq_def]
      split_ifs <;> ring
    have hae_rhs : (fun t ↦ (uNextXX : ℝ → H1UnitDual) t (h01InclL ψ)) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] c := by
      filter_upwards [hstep.weak_eq ψ] with t ht
      have h := halg t
      linarith
    have hb_eq : (fun t ↦ ContinuousLinearMap.apply ℝ ℝ (h01InclL ψ)
        (l2ToH1Dual (uNextX (proj01 t)))) = b := by
      ext t
      rw [ContinuousLinearMap.apply_apply, l2ToH1Dual_apply, h1ValL_apply, h01InclL_apply,
        ← h01ValL_apply, show ψ = dirichletSineH01 j from rfl, h01ValL_dirichletSineH01]
    have hw : TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen b c 1 := by
      have hw0 := hstep.hasWeakDeriv_ux.clm_comp (ContinuousLinearMap.apply ℝ ℝ (h01InclL ψ))
      rw [hb_eq] at hw0
      exact hw0.congr_ae_deriv hae_rhs
    have hc_cont : Continuous c :=
      (continuous_const.mul
        (((h01ValL.continuous.comp prev.continuous).comp continuous_projIcc).inner
          continuous_const)).sub
        (continuous_const.mul
          (((h01ValL.continuous.comp uNext.continuous).comp continuous_projIcc).inner
            continuous_const))
    have hb_cont : Continuous b :=
      (uNextX.continuous.comp continuous_projIcc).inner continuous_const
    have hc_int : IntegrableOn c (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
      hc_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, b t = b 0 + ∫ s in (0 : ℝ)..t, c s := by
      intro t ht
      have hs := hw.integral_eq_sub hc_int hb_cont.continuousOn EventuallyEq.rfl
        (left_mem_Icc.mpr zero_le_one) ht
      linarith
    intro x hx
    have hder := ((hasDerivAt_const x (b 0)).add
      (intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable 0 x)
        hc_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hc_cont.continuousAt)).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    rw [zero_add] at hder
    exact hder.congr (fun t ht ↦ hint_eq t ht) (hint_eq x hx)

private lemma duhamel_harmonic_oscillator {y z f : ℝ → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hy : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (z s) (Set.Icc 0 1) s)
    (hz : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt z (f s - ω ^ 2 * y s) (Set.Icc 0 1) s)
    (hf : Continuous f) (hz0 : z 0 = 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    y x = y 0 * Real.cos (ω * x) +
        ∫ s in (0 : ℝ)..x, (Real.sin (ω * (x - s)) / ω) * f s ∧
      z x = -ω * y 0 * Real.sin (ω * x) +
        ∫ s in (0 : ℝ)..x, Real.cos (ω * (x - s)) * f s := by
  have hsub : Set.Icc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right hx.2
  have harg : ∀ s : ℝ, HasDerivAt (fun τ ↦ ω * (x - τ)) (-ω) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).const_sub x).const_mul ω
  have hcos : ∀ s : ℝ,
      HasDerivWithinAt (fun τ ↦ Real.cos (ω * (x - τ))) (ω * Real.sin (ω * (x - s)))
        (Set.Icc 0 1) s := fun s ↦
    ((harg s).cos.congr_deriv (by ring)).hasDerivWithinAt
  have hsin : ∀ s : ℝ,
      HasDerivWithinAt (fun τ ↦ Real.sin (ω * (x - τ))) (-ω * Real.cos (ω * (x - s)))
        (Set.Icc 0 1) s := fun s ↦
    ((harg s).sin.congr_deriv (by ring)).hasDerivWithinAt
  have hsin_div : ∀ s : ℝ,
      HasDerivWithinAt (fun τ ↦ Real.sin (ω * (x - τ)) / ω) (-Real.cos (ω * (x - s)))
        (Set.Icc 0 1) s := fun s ↦
    ((hsin s).div_const ω).congr_deriv (by field_simp [hω.ne'])
  have hG1_icc : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun τ ↦ Real.cos (ω * (x - τ)) * y τ + (Real.sin (ω * (x - τ)) / ω) * z τ)
        ((Real.sin (ω * (x - s)) / ω) * f s) (Set.Icc 0 1) s := fun s hs ↦
    (((hcos s).mul (hy s hs)).add ((hsin_div s).mul (hz s hs))).congr_deriv
      (by field_simp [hω.ne']; ring)
  have hG2_icc : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun τ ↦ -ω * Real.sin (ω * (x - τ)) * y τ + Real.cos (ω * (x - τ)) * z τ)
        (Real.cos (ω * (x - s)) * f s) (Set.Icc 0 1) s := fun s hs ↦
    ((((hsin s).const_mul (-ω)).mul (hy s hs)).add ((hcos s).mul (hz s hs))).congr_deriv
      (by ring)
  have hG1_cont : ContinuousOn
      (fun τ ↦ Real.cos (ω * (x - τ)) * y τ + (Real.sin (ω * (x - τ)) / ω) * z τ)
      (Set.Icc 0 x) := fun s hs ↦ ((hG1_icc s (hsub hs)).mono hsub).continuousWithinAt
  have hG2_cont : ContinuousOn
      (fun τ ↦ -ω * Real.sin (ω * (x - τ)) * y τ + Real.cos (ω * (x - τ)) * z τ)
      (Set.Icc 0 x) := fun s hs ↦ ((hG2_icc s (hsub hs)).mono hsub).continuousWithinAt
  have hG1_der : ∀ s ∈ Set.Ioo (0 : ℝ) x,
      HasDerivAt
        (fun τ ↦ Real.cos (ω * (x - τ)) * y τ + (Real.sin (ω * (x - τ)) / ω) * z τ)
        ((Real.sin (ω * (x - s)) / ω) * f s) s := fun s hs ↦
    (hG1_icc s ⟨hs.1.le, hs.2.le.trans hx.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le hx.2))
  have hG2_der : ∀ s ∈ Set.Ioo (0 : ℝ) x,
      HasDerivAt
        (fun τ ↦ -ω * Real.sin (ω * (x - τ)) * y τ + Real.cos (ω * (x - τ)) * z τ)
        (Real.cos (ω * (x - s)) * f s) s := fun s hs ↦
    (hG2_icc s ⟨hs.1.le, hs.2.le.trans hx.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le hx.2))
  have hcont_sin : Continuous fun s ↦ Real.sin (ω * (x - s)) / ω :=
    (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id))).div_const
      ω
  have hcont_cos : Continuous fun s ↦ Real.cos (ω * (x - s)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hint1 : IntervalIntegrable (fun s ↦ (Real.sin (ω * (x - s)) / ω) * f s)
      MeasureTheory.volume 0 x := (hcont_sin.mul hf).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable (fun s ↦ Real.cos (ω * (x - s)) * f s)
      MeasureTheory.volume 0 x := (hcont_cos.mul hf).intervalIntegrable 0 x
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hG1_cont hG1_der hint1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hG2_cont hG2_der hint2
  simp only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero, zero_div, one_mul, zero_mul,
    add_zero, sub_zero, hz0] at hftc1 hftc2
  exact ⟨by linarith, by linarith⟩

/-- Exact Duhamel integral representation on `[0, 1]` for the Dirichlet sine Fourier modes of
`uNext` and `uNextX` in an iterative step `IsIterativeStep k γ u0ε prev uNext uNextX uNextXX`. -/
theorem iterativeStep_fourier_duhamel {k γ : ℝ} {u0ε : H1Unit}
    {prev uNext : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {uNextX : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uNextXX : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (hstep : IsIterativeStep k γ u0ε prev uNext uNextX uNextXX) (j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ⟪h01ValL (uNext (proj01 x)), dirichletSineL2 j⟫ =
        ⟪h1ValL u0ε, dirichletSineL2 j⟫ * Real.cos (Real.sqrt (dirichletEigenvalue j) * x) +
          ∫ s in (0 : ℝ)..x,
            (Real.sin (Real.sqrt (dirichletEigenvalue j) * (x - s)) /
                Real.sqrt (dirichletEigenvalue j)) *
              (iterBeta k γ j * ⟪h01ValL (prev (proj01 s)), dirichletSineL2 j⟫) ∧
      ⟪uNextX (proj01 x), dirichletSineL2 j⟫ =
        -Real.sqrt (dirichletEigenvalue j) * ⟪h1ValL u0ε, dirichletSineL2 j⟫ *
            Real.sin (Real.sqrt (dirichletEigenvalue j) * x) +
          ∫ s in (0 : ℝ)..x,
            Real.cos (Real.sqrt (dirichletEigenvalue j) * (x - s)) *
              (iterBeta k γ j * ⟪h01ValL (prev (proj01 s)), dirichletSineL2 j⟫) := by
  rcases iterativeStep_fourier_ode hstep j with ⟨hy, hz⟩
  have hω : 0 < Real.sqrt (dirichletEigenvalue j) :=
    Real.sqrt_pos.mpr (dirichletEigenvalue_pos j)
  have hω2 : Real.sqrt (dirichletEigenvalue j) ^ 2 = dirichletEigenvalue j :=
    Real.sq_sqrt (dirichletEigenvalue_pos j).le
  have hz' : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ ⟪uNextX (proj01 t), dirichletSineL2 j⟫)
        (iterBeta k γ j * ⟪h01ValL (prev (proj01 s)), dirichletSineL2 j⟫ -
          Real.sqrt (dirichletEigenvalue j) ^ 2 *
            ⟪h01ValL (uNext (proj01 s)), dirichletSineL2 j⟫)
        (Set.Icc 0 1) s := fun s hs ↦ by
    rw [hω2]; exact hz s hs
  have hf : Continuous fun s ↦
      iterBeta k γ j * ⟪h01ValL (prev (proj01 s)), dirichletSineL2 j⟫ :=
    continuous_const.mul
      (((h01ValL.continuous.comp prev.continuous).comp continuous_projIcc).inner continuous_const)
  have hy0 : ⟪h01ValL (uNext (proj01 0)), dirichletSineL2 j⟫ =
      ⟪h1ValL u0ε, dirichletSineL2 j⟫ := by
    rw [proj01_of_mem (left_mem_Icc.mpr zero_le_one), h01ValL_apply, ← h01InclL_apply,
      hstep.init_val, h1ValL_apply]
  have hz0 : ⟪uNextX (proj01 0), dirichletSineL2 j⟫ = 0 := by
    rw [proj01_of_mem (left_mem_Icc.mpr zero_le_one), hstep.init_deriv, inner_zero_left]
  simpa only [hy0] using duhamel_harmonic_oscillator hω hy hz' hf hz0 hx

/-! ### Uniqueness of Iterative Steps and Sequences -/

private lemma eq_of_inner_dirichletSineL2_eq {f g : UnitIntervalL2}
    (h : ∀ j : ℕ, ⟪f, dirichletSineL2 j⟫ = ⟪g, dirichletSineL2 j⟫) : f = g :=
  dirichletSineBasis.repr.injective <| lp.ext <| funext fun j ↦ by
    rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply,
      real_inner_comm f (dirichletSineL2 j), real_inner_comm g (dirichletSineL2 j), h j]

/-- Uniqueness of the solution `(uNext, uNextX, uNextXX)` to a single iterative step
`IsIterativeStep k γ u0ε prev` for fixed `(k, γ, u0ε, prev)`. -/
theorem iterativeStep_unique {k γ : ℝ} {u0ε : H1Unit}
    {prev u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uxx₁ uxx₂ : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsIterativeStep k γ u0ε prev u₁ ux₁ uxx₁)
    (h2 : IsIterativeStep k γ u0ε prev u₂ ux₂ uxx₂) :
    u₁ = u₂ ∧ ux₁ = ux₂ ∧ uxx₁ = uxx₂ := by
  have hu : u₁ = u₂ := ContinuousMap.ext fun x ↦ h01ValL_injective <|
    eq_of_inner_dirichletSineL2_eq fun j ↦ by
      have h1d := (iterativeStep_fourier_duhamel h1 j x.2).1
      have h2d := (iterativeStep_fourier_duhamel h2 j x.2).1
      rw [proj01_of_mem x.2] at h1d h2d
      exact h1d.trans h2d.symm
  have hux : ux₁ = ux₂ := ContinuousMap.ext fun x ↦
    eq_of_inner_dirichletSineL2_eq fun j ↦ by
      have h1d := (iterativeStep_fourier_duhamel h1 j x.2).2
      have h2d := (iterativeStep_fourier_duhamel h2 j x.2).2
      rw [proj01_of_mem x.2] at h1d h2d
      exact h1d.trans h2d.symm
  have huxx : uxx₁ = uxx₂ := by
    have hw1 := h1.hasWeakDeriv_ux
    rw [hux] at hw1
    exact Lp.ext (hw1.ae_eq h2.hasWeakDeriv_ux)
  exact ⟨hu, hux, huxx⟩

/-- Uniqueness of the iterative sequence `(seqU q, seqUx q, seqUxx (q + 1))` for fixed
`(k, γ, u0ε)`. -/
theorem iterativeSequence_unique {k γ : ℝ} {u0ε : H01Unit}
    {seqU₁ seqU₂ : ℕ → C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {seqUx₁ seqUx₂ : ℕ → C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {seqUxx₁ seqUxx₂ : ℕ → Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsIterativeSequence k γ u0ε seqU₁ seqUx₁ seqUxx₁)
    (h2 : IsIterativeSequence k γ u0ε seqU₂ seqUx₂ seqUxx₂) :
    (∀ q : ℕ, seqU₁ q = seqU₂ q ∧ seqUx₁ q = seqUx₂ q) ∧
      (∀ q : ℕ, seqUxx₁ (q + 1) = seqUxx₂ (q + 1)) := by
  have hmain : ∀ q : ℕ, seqU₁ q = seqU₂ q ∧ seqUx₁ q = seqUx₂ q := by
    intro q
    induction q with
    | zero =>
      exact ⟨ContinuousMap.ext fun x ↦ (h1.init_zero x).trans (h2.init_zero x).symm,
        ContinuousMap.ext fun x ↦ (h1.init_zero_x x).trans (h2.init_zero_x x).symm⟩
    | succ n ih =>
      have hs1 := h1.step n
      rw [ih.1] at hs1
      have hu := iterativeStep_unique hs1 (h2.step n)
      exact ⟨hu.1, hu.2.1⟩
  refine ⟨hmain, fun q ↦ ?_⟩
  have hs1 := h1.step q
  rw [(hmain q).1] at hs1
  exact (iterativeStep_unique hs1 (h2.step q)).2.2

/-! ### Weak Solutions as Iterative Fixed Points -/

/-- Any weak solution `IsWeakSolution k γ u0ε uε uεx uεxx` is a fixed point of the iterative step
`IsIterativeStep k γ u0ε uε uε uεx uεxx`. -/
theorem IsWeakSolution.toIsIterativeStep {k γ : ℝ} {u0ε : H1Unit}
    {uε : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h : IsWeakSolution k γ u0ε uε uεx uεxx) :
    IsIterativeStep k γ u0ε uε uε uεx uεxx :=
  ⟨h.hasDeriv_u, h.hasWeakDeriv_ux, h.weak_eq, h.init_val, h.init_deriv⟩

/-- Duhamel integral representation on `[0, 1]` for any weak solution `IsWeakSolution`. -/
theorem weakSolution_fourier_duhamel {k γ : ℝ} {u0ε : H1Unit}
    {uε : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (hsol : IsWeakSolution k γ u0ε uε uεx uεxx) (j : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ⟪h01ValL (uε (proj01 x)), dirichletSineL2 j⟫ =
        ⟪h1ValL u0ε, dirichletSineL2 j⟫ * Real.cos (Real.sqrt (dirichletEigenvalue j) * x) +
          ∫ s in (0 : ℝ)..x,
            (Real.sin (Real.sqrt (dirichletEigenvalue j) * (x - s)) /
                Real.sqrt (dirichletEigenvalue j)) *
              (iterBeta k γ j * ⟪h01ValL (uε (proj01 s)), dirichletSineL2 j⟫) ∧
      ⟪uεx (proj01 x), dirichletSineL2 j⟫ =
        -Real.sqrt (dirichletEigenvalue j) * ⟪h1ValL u0ε, dirichletSineL2 j⟫ *
            Real.sin (Real.sqrt (dirichletEigenvalue j) * x) +
          ∫ s in (0 : ℝ)..x,
            Real.cos (Real.sqrt (dirichletEigenvalue j) * (x - s)) *
              (iterBeta k γ j * ⟪h01ValL (uε (proj01 s)), dirichletSineL2 j⟫) :=
  iterativeStep_fourier_duhamel hsol.toIsIterativeStep j hx

/-! ### Contraction Estimates on `UpsilonSpace xbar` -/

private lemma hasSum_norm_sq_dirichletSineL2 (f : UnitIntervalL2) :
    HasSum (fun j : ℕ ↦ ⟪f, dirichletSineL2 j⟫ ^ 2) (‖f‖ ^ 2) := by
  have h := dirichletSineBasis.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun j ↦ ?_
  rw [dirichletSineBasis_apply, real_inner_comm (dirichletSineL2 j) f, sq]

private lemma sq_integral_abs_le {a : ℝ → ℝ} (ha : Continuous a) {x : ℝ} (hx : 0 ≤ x) :
    (∫ s in (0 : ℝ)..x, |a s|) ^ 2 ≤ x * ∫ s in (0 : ℝ)..x, (a s) ^ 2 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · set I := ∫ s in (0 : ℝ)..x, |a s|
    set t := I / x
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..x, (|a s| - t) ^ 2 :=
      intervalIntegral.integral_nonneg hx fun s _ ↦ sq_nonneg _
    have h1 : IntervalIntegrable (fun s ↦ (a s) ^ 2) MeasureTheory.volume 0 x :=
      (ha.pow 2).intervalIntegrable 0 x
    have h2 : IntervalIntegrable (fun s ↦ (2 * t) * |a s|) MeasureTheory.volume 0 x :=
      (continuous_const.mul ha.abs).intervalIntegrable 0 x
    have h3 : IntervalIntegrable (fun _ : ℝ ↦ t ^ 2) MeasureTheory.volume 0 x :=
      continuous_const.intervalIntegrable 0 x
    have hexp : (fun s ↦ (|a s| - t) ^ 2) = fun s ↦ (a s) ^ 2 - (2 * t) * |a s| + t ^ 2 := by
      ext s; ring_nf; rw [sq_abs]; ring
    rw [hexp, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at hnn
    have hcalc : x * (∫ s in (0 : ℝ)..x, (a s) ^ 2) - I ^ 2 =
        x * ((∫ s in (0 : ℝ)..x, (a s) ^ 2) - 2 * t * I + x * t ^ 2) := by
      dsimp only [t]
      field_simp [hxpos.ne']
      ring
    nlinarith

private lemma continuous_sum_range {g : ℕ → ℝ → ℝ} (hg : ∀ j, Continuous (g j)) (n : ℕ) :
    Continuous fun s ↦ ∑ j ∈ Finset.range n, g j s := by
  induction n with
  | zero => simpa only [Finset.sum_range_zero] using continuous_const
  | succ m ih =>
    exact (ih.add (hg m)).congr fun s ↦ by rw [Pi.add_apply, Finset.sum_range_succ]

private lemma sum_range_intervalIntegral {g : ℕ → ℝ → ℝ} (hg : ∀ j, Continuous (g j))
    (x : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∫ s in (0 : ℝ)..x, g j s =
      ∫ s in (0 : ℝ)..x, ∑ j ∈ Finset.range n, g j s := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hsum_cont := continuous_sum_range hg m
    rw [← intervalIntegral.integral_add (hsum_cont.intervalIntegrable 0 x)
      ((hg m).intervalIntegrable 0 x)]
    congr 1; ext s; rw [Finset.sum_range_succ]

private lemma norm_le_of_duhamel_modal_bound {w c : ℕ → ℝ} {a : ℕ → ℝ → ℝ}
    {T K M x xbar : ℝ} (hw : ∀ j, 0 ≤ w j) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hx0 : 0 ≤ x) (hxx : x ≤ xbar) (ha : ∀ j, Continuous (a j))
    (hsum : HasSum (fun j : ℕ ↦ w j * (c j) ^ 2) (T ^ 2))
    (hmode : ∀ j, |c j| ≤ K * ∫ s in (0 : ℝ)..x, |a j s|)
    (hbessel : ∀ s ∈ Set.Icc (0 : ℝ) x, ∀ F : Finset ℕ,
      ∑ j ∈ F, w j * (a j s) ^ 2 ≤ M ^ 2) :
    T ≤ K * xbar * M := by
  have hxbar0 : 0 ≤ xbar := hx0.trans hxx
  have hsq : T ^ 2 ≤ (K * xbar * M) ^ 2 := by
    refine le_of_tendsto hsum.tendsto_sum_nat ?_
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hstep1 : ∑ j ∈ Finset.range n, w j * (c j) ^ 2 ≤
        K ^ 2 * x * ∑ j ∈ Finset.range n, ∫ s in (0 : ℝ)..x, w j * (a j s) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hc2 : (c j) ^ 2 ≤ K ^ 2 * (x * ∫ s in (0 : ℝ)..x, (a j s) ^ 2) := by
        calc
          (c j) ^ 2 = |c j| ^ 2 := (sq_abs _).symm
          _ ≤ (K * ∫ s in (0 : ℝ)..x, |a j s|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hmode j) 2
          _ = K ^ 2 * (∫ s in (0 : ℝ)..x, |a j s|) ^ 2 := by ring
          _ ≤ K ^ 2 * (x * ∫ s in (0 : ℝ)..x, (a j s) ^ 2) :=
            mul_le_mul_of_nonneg_left (sq_integral_abs_le (ha j) hx0) (sq_nonneg K)
      rw [intervalIntegral.integral_const_mul]
      have := mul_le_mul_of_nonneg_left hc2 (hw j)
      linarith
    have hgw : ∀ j, Continuous fun s ↦ w j * (a j s) ^ 2 := fun j ↦
      continuous_const.mul ((ha j).pow 2)
    have hstep2 : ∑ j ∈ Finset.range n, ∫ s in (0 : ℝ)..x, w j * (a j s) ^ 2 =
        ∫ s in (0 : ℝ)..x, ∑ j ∈ Finset.range n, w j * (a j s) ^ 2 :=
      sum_range_intervalIntegral hgw x n
    have hstep3 : ∫ s in (0 : ℝ)..x, ∑ j ∈ Finset.range n, w j * (a j s) ^ 2 ≤ x * M ^ 2 := by
      calc
        ∫ s in (0 : ℝ)..x, ∑ j ∈ Finset.range n, w j * (a j s) ^ 2
            ≤ ∫ _ in (0 : ℝ)..x, M ^ 2 :=
              intervalIntegral.integral_mono_on hx0
                ((continuous_sum_range hgw n).intervalIntegrable 0 x)
                (continuous_const.intervalIntegrable 0 x)
                fun s hs ↦ hbessel s hs (Finset.range n)
        _ = x * M ^ 2 := by simp
    calc
      ∑ j ∈ Finset.range n, w j * (c j) ^ 2
          ≤ K ^ 2 * x * (x * M ^ 2) := by
            rw [hstep2] at hstep1
            exact hstep1.trans (mul_le_mul_of_nonneg_left hstep3 (by positivity))
      _ = K ^ 2 * x ^ 2 * M ^ 2 := by ring
      _ ≤ K ^ 2 * xbar ^ 2 * M ^ 2 := by
            have hx2 : x ^ 2 ≤ xbar ^ 2 := pow_le_pow_left₀ hx0 hxx 2
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hx2 (sq_nonneg K)) (sq_nonneg M)
      _ = (K * xbar * M) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private lemma abs_sin_div_le_of_pos {ω t : ℝ} (hω : 0 < ω) (ht : 0 ≤ t) :
    |Real.sin (ω * t) / ω| ≤ t := by
  rw [abs_div, abs_of_pos hω]
  have h1 : |Real.sin (ω * t)| ≤ |ω * t| := Real.abs_sin_le_abs
  rw [abs_of_nonneg (mul_nonneg hω.le ht)] at h1
  exact (div_le_iff₀ hω).mpr (by linarith)

private lemma integral_kernel_sub_eq {K p₁ p₂ : ℝ → ℝ} (hK : Continuous K)
    (hp₁ : Continuous p₁) (hp₂ : Continuous p₂) (c x : ℝ) :
    (∫ s in (0 : ℝ)..x, K s * (c * p₁ s)) - (∫ s in (0 : ℝ)..x, K s * (c * p₂ s)) =
      ∫ s in (0 : ℝ)..x, (K s * c) * (p₁ s - p₂ s) := by
  have hi1 : IntervalIntegrable (fun s ↦ K s * (c * p₁ s)) MeasureTheory.volume 0 x :=
    (hK.mul (continuous_const.mul hp₁)).intervalIntegrable 0 x
  have hi2 : IntervalIntegrable (fun s ↦ K s * (c * p₂ s)) MeasureTheory.volume 0 x :=
    (hK.mul (continuous_const.mul hp₂)).intervalIntegrable 0 x
  rw [← intervalIntegral.integral_sub hi1 hi2]
  congr 1; ext s; ring

private lemma abs_integral_kernel_mul_le {K a : ℝ → ℝ} (hK : Continuous K) (ha : Continuous a)
    {C x : ℝ} (hx : 0 ≤ x) (hKC : ∀ s ∈ Set.Icc (0 : ℝ) x, |K s| ≤ C) :
    |∫ s in (0 : ℝ)..x, K s * a s| ≤ C * ∫ s in (0 : ℝ)..x, |a s| := by
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
  refine intervalIntegral.integral_mono_on hx
    ((hK.mul ha).abs.intervalIntegrable 0 x)
    ((continuous_const.mul ha.abs).intervalIntegrable 0 x) fun s hs ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hKC s hs) (abs_nonneg _)

private lemma modal_diff_u_bound {k γ : ℝ} {u0ε : H1Unit}
    {prev₁ prev₂ u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uxx₁ uxx₂ : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsIterativeStep k γ u0ε prev₁ u₁ ux₁ uxx₁)
    (h2 : IsIterativeStep k γ u0ε prev₂ u₂ ux₂ uxx₂)
    {xbar : ℝ} (hxbar1 : xbar ≤ 1) (x : Set.Icc (0 : ℝ) xbar) (j : ℕ) :
    |⟪h01ValL ((u₁ - u₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩), dirichletSineL2 j⟫| ≤
      ((k ^ 2 + 2 * (Real.log γ) ^ 2) * xbar) *
        ∫ s in (0 : ℝ)..x.1,
          |⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫| := by
  set B : ℝ := k ^ 2 + 2 * (Real.log γ) ^ 2
  set ω : ℝ := Real.sqrt (dirichletEigenvalue j)
  have hω : 0 < ω := Real.sqrt_pos.mpr (dirichletEigenvalue_pos j)
  have hx1 : x.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨x.2.1, x.2.2.trans hxbar1⟩
  have h1u := (iterativeStep_fourier_duhamel h1 j hx1).1
  have h2u := (iterativeStep_fourier_duhamel h2 j hx1).1
  rw [proj01_of_mem hx1] at h1u h2u
  have hcont_sin : Continuous fun s ↦ Real.sin (ω * (x.1 - s)) / ω :=
    (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id))).div_const
      ω
  have hp1 : Continuous fun s ↦ ⟪h01ValL (prev₁ (proj01 s)), dirichletSineL2 j⟫ :=
    ((h01ValL.continuous.comp prev₁.continuous).comp continuous_projIcc).inner continuous_const
  have hp2 : Continuous fun s ↦ ⟪h01ValL (prev₂ (proj01 s)), dirichletSineL2 j⟫ :=
    ((h01ValL.continuous.comp prev₂.continuous).comp continuous_projIcc).inner continuous_const
  have ha : Continuous fun s ↦ ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫ :=
    ((h01ValL.continuous.comp (prev₁ - prev₂).continuous).comp continuous_projIcc).inner
      continuous_const
  have hdiff : ⟪h01ValL ((u₁ - u₂) ⟨x.1, hx1⟩), dirichletSineL2 j⟫ =
      ∫ s in (0 : ℝ)..x.1,
        (Real.sin (ω * (x.1 - s)) / ω * iterBeta k γ j) *
          ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫ := by
    rw [ContinuousMap.sub_apply, map_sub, inner_sub_left, h1u, h2u, add_sub_add_left_eq_sub,
      integral_kernel_sub_eq hcont_sin hp1 hp2]
    congr 1; ext s
    rw [ContinuousMap.sub_apply, map_sub, inner_sub_left]
  rw [hdiff]
  refine abs_integral_kernel_mul_le (hcont_sin.mul_const (iterBeta k γ j)) ha x.2.1 fun s hs ↦ ?_
  rw [abs_mul, abs_of_nonneg (iterBeta_nonneg k γ j)]
  have hsin_le : |Real.sin (ω * (x.1 - s)) / ω| ≤ xbar :=
    (abs_sin_div_le_of_pos hω (sub_nonneg.mpr hs.2)).trans (by linarith [hs.1, x.2.2])
  calc
    |Real.sin (ω * (x.1 - s)) / ω| * iterBeta k γ j
        ≤ xbar * B := mul_le_mul hsin_le (iterBeta_le k γ j) (iterBeta_nonneg k γ j)
          (x.2.1.trans x.2.2)
    _ = B * xbar := mul_comm _ _

private lemma modal_diff_ux_bound {k γ : ℝ} {u0ε : H1Unit}
    {prev₁ prev₂ u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uxx₁ uxx₂ : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsIterativeStep k γ u0ε prev₁ u₁ ux₁ uxx₁)
    (h2 : IsIterativeStep k γ u0ε prev₂ u₂ ux₂ uxx₂)
    {xbar : ℝ} (hxbar1 : xbar ≤ 1) (x : Set.Icc (0 : ℝ) xbar) (j : ℕ) :
    |⟪(ux₁ - ux₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩, dirichletSineL2 j⟫| ≤
      (k ^ 2 + 2 * (Real.log γ) ^ 2) *
        ∫ s in (0 : ℝ)..x.1,
          |⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫| := by
  set B : ℝ := k ^ 2 + 2 * (Real.log γ) ^ 2
  set ω : ℝ := Real.sqrt (dirichletEigenvalue j)
  have hx1 : x.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨x.2.1, x.2.2.trans hxbar1⟩
  have h1x := (iterativeStep_fourier_duhamel h1 j hx1).2
  have h2x := (iterativeStep_fourier_duhamel h2 j hx1).2
  rw [proj01_of_mem hx1] at h1x h2x
  have hcont_cos : Continuous fun s ↦ Real.cos (ω * (x.1 - s)) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hp1 : Continuous fun s ↦ ⟪h01ValL (prev₁ (proj01 s)), dirichletSineL2 j⟫ :=
    ((h01ValL.continuous.comp prev₁.continuous).comp continuous_projIcc).inner continuous_const
  have hp2 : Continuous fun s ↦ ⟪h01ValL (prev₂ (proj01 s)), dirichletSineL2 j⟫ :=
    ((h01ValL.continuous.comp prev₂.continuous).comp continuous_projIcc).inner continuous_const
  have ha : Continuous fun s ↦ ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫ :=
    ((h01ValL.continuous.comp (prev₁ - prev₂).continuous).comp continuous_projIcc).inner
      continuous_const
  have hdiff : ⟪(ux₁ - ux₂) ⟨x.1, hx1⟩, dirichletSineL2 j⟫ =
      ∫ s in (0 : ℝ)..x.1,
        (Real.cos (ω * (x.1 - s)) * iterBeta k γ j) *
          ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫ := by
    rw [ContinuousMap.sub_apply, inner_sub_left, h1x, h2x, add_sub_add_left_eq_sub,
      integral_kernel_sub_eq hcont_cos hp1 hp2]
    congr 1; ext s
    rw [ContinuousMap.sub_apply, map_sub, inner_sub_left]
  rw [hdiff]
  refine abs_integral_kernel_mul_le (hcont_cos.mul_const (iterBeta k γ j)) ha x.2.1 fun s _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (iterBeta_nonneg k γ j)]
  calc
    |Real.cos (ω * (x.1 - s))| * iterBeta k γ j
        ≤ 1 * B := mul_le_mul (Real.abs_cos_le_one _) (iterBeta_le k γ j)
          (iterBeta_nonneg k γ j) zero_le_one
    _ = B := one_mul B

/-- Contraction bound for `u` in `UpsilonSpace xbar` between two iterative steps with the same
initial datum `u0ε`. -/
theorem norm_restrictUpsilon_h01ValCont_sub_le {k γ : ℝ} {u0ε : H1Unit}
    {prev₁ prev₂ u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uxx₁ uxx₂ : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsIterativeStep k γ u0ε prev₁ u₁ ux₁ uxx₁)
    (h2 : IsIterativeStep k γ u0ε prev₂ u₂ ux₂ uxx₂)
    {xbar : ℝ} (hxbar0 : 0 ≤ xbar) (hxbar1 : xbar ≤ 1) :
    ‖restrictUpsilon hxbar1 (h01ValCont u₁ - h01ValCont u₂)‖ ≤
      (k ^ 2 + 2 * (Real.log γ) ^ 2) * xbar ^ 2 *
        ‖restrictUpsilon hxbar1 (h01ValCont prev₁ - h01ValCont prev₂)‖ := by
  set B : ℝ := k ^ 2 + 2 * (Real.log γ) ^ 2
  have hB : 0 ≤ B := by positivity
  rw [norm_restrictUpsilon_le_iff hxbar1 _ (by positivity)]
  intro x
  have hres := norm_le_of_duhamel_modal_bound
    (w := fun _ : ℕ ↦ (1 : ℝ))
    (c := fun j ↦ ⟪h01ValL ((u₁ - u₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩), dirichletSineL2 j⟫)
    (a := fun j s ↦ ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫)
    (T := ‖h01ValL ((u₁ - u₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩)‖)
    (K := B * xbar)
    (M := ‖restrictUpsilon hxbar1 (h01ValCont prev₁ - h01ValCont prev₂)‖)
    (x := x.1) (xbar := xbar)
    (fun _ ↦ zero_le_one) (mul_nonneg hB hxbar0) (norm_nonneg _)
    x.2.1 x.2.2
    (fun j ↦ ((h01ValL.continuous.comp (prev₁ - prev₂).continuous).comp continuous_projIcc).inner
      continuous_const)
    (by simpa only [one_mul] using
      hasSum_norm_sq_dirichletSineL2 (h01ValL ((u₁ - u₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩)))
    (fun j ↦ modal_diff_u_bound h1 h2 hxbar1 x j)
    (fun s hs F ↦ by
      have hsxbar : s ∈ Set.Icc (0 : ℝ) xbar := ⟨hs.1, hs.2.trans x.2.2⟩
      have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hsxbar.2.trans hxbar1⟩
      calc
        ∑ j ∈ F, (1 : ℝ) * ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫ ^ 2
            = ∑ j ∈ F, ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫ ^ 2 := by
              simp only [one_mul]
        _ ≤ ‖h01ValL ((prev₁ - prev₂) (proj01 s))‖ ^ 2 :=
              sum_le_hasSum F (fun j _ ↦ sq_nonneg _) (hasSum_norm_sq_dirichletSineL2 _)
        _ ≤ ‖restrictUpsilon hxbar1 (h01ValCont prev₁ - h01ValCont prev₂)‖ ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              rw [proj01_of_mem hs1, ContinuousMap.sub_apply, map_sub]
              simpa only [ContinuousMap.sub_apply, h01ValCont_apply] using
                norm_eval_le_norm_restrictUpsilon hxbar1
                  (h01ValCont prev₁ - h01ValCont prev₂) ⟨s, hsxbar⟩)
  simpa only [ContinuousMap.sub_apply, h01ValCont_apply, map_sub, mul_assoc, sq] using hres

/-- Contraction bound for `u_y` in `UpsilonSpace xbar` between two iterative steps with the same
initial datum `u0ε`. -/
theorem norm_restrictUpsilon_h01GradCont_sub_le {k γ : ℝ} {u0ε : H1Unit}
    {prev₁ prev₂ u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uxx₁ uxx₂ : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsIterativeStep k γ u0ε prev₁ u₁ ux₁ uxx₁)
    (h2 : IsIterativeStep k γ u0ε prev₂ u₂ ux₂ uxx₂)
    {xbar : ℝ} (hxbar0 : 0 ≤ xbar) (hxbar1 : xbar ≤ 1) :
    ‖restrictUpsilon hxbar1 (h01GradCont u₁ - h01GradCont u₂)‖ ≤
      (k ^ 2 + 2 * (Real.log γ) ^ 2) * xbar ^ 2 *
        ‖restrictUpsilon hxbar1 (h01GradCont prev₁ - h01GradCont prev₂)‖ := by
  set B : ℝ := k ^ 2 + 2 * (Real.log γ) ^ 2
  have hB : 0 ≤ B := by positivity
  rw [norm_restrictUpsilon_le_iff hxbar1 _ (by positivity)]
  intro x
  have hres := norm_le_of_duhamel_modal_bound
    (w := dirichletEigenvalue)
    (c := fun j ↦ ⟪h01ValL ((u₁ - u₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩), dirichletSineL2 j⟫)
    (a := fun j s ↦ ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫)
    (T := ‖h01GradL ((u₁ - u₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩)‖)
    (K := B * xbar)
    (M := ‖restrictUpsilon hxbar1 (h01GradCont prev₁ - h01GradCont prev₂)‖)
    (x := x.1) (xbar := xbar)
    (fun j ↦ (dirichletEigenvalue_pos j).le) (mul_nonneg hB hxbar0) (norm_nonneg _)
    x.2.1 x.2.2
    (fun j ↦ ((h01ValL.continuous.comp (prev₁ - prev₂).continuous).comp continuous_projIcc).inner
      continuous_const)
    (hasSum_norm_h01Grad_sq ((u₁ - u₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩))
    (fun j ↦ modal_diff_u_bound h1 h2 hxbar1 x j)
    (fun s hs F ↦ by
      have hsxbar : s ∈ Set.Icc (0 : ℝ) xbar := ⟨hs.1, hs.2.trans x.2.2⟩
      have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hsxbar.2.trans hxbar1⟩
      calc
        ∑ j ∈ F, dirichletEigenvalue j *
            ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫ ^ 2
            ≤ ‖h01GradL ((prev₁ - prev₂) (proj01 s))‖ ^ 2 :=
              sum_le_hasSum F
                (fun j _ ↦ mul_nonneg (dirichletEigenvalue_pos j).le (sq_nonneg _))
                (hasSum_norm_h01Grad_sq _)
        _ ≤ ‖restrictUpsilon hxbar1 (h01GradCont prev₁ - h01GradCont prev₂)‖ ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              rw [proj01_of_mem hs1, ContinuousMap.sub_apply, map_sub]
              simpa only [ContinuousMap.sub_apply, h01GradCont_apply] using
                norm_eval_le_norm_restrictUpsilon hxbar1
                  (h01GradCont prev₁ - h01GradCont prev₂) ⟨s, hsxbar⟩)
  simpa only [ContinuousMap.sub_apply, h01GradCont_apply, map_sub, mul_assoc, sq] using hres

/-- Contraction bound for `u_x` in `UpsilonSpace xbar` between two iterative steps with the same
initial datum `u0ε`. -/
theorem norm_restrictUpsilon_ux_sub_le {k γ : ℝ} {u0ε : H1Unit}
    {prev₁ prev₂ u₁ u₂ : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {ux₁ ux₂ : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uxx₁ uxx₂ : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (h1 : IsIterativeStep k γ u0ε prev₁ u₁ ux₁ uxx₁)
    (h2 : IsIterativeStep k γ u0ε prev₂ u₂ ux₂ uxx₂)
    {xbar : ℝ} (hxbar0 : 0 ≤ xbar) (hxbar1 : xbar ≤ 1) :
    ‖restrictUpsilon hxbar1 (ux₁ - ux₂)‖ ≤
      (k ^ 2 + 2 * (Real.log γ) ^ 2) * xbar *
        ‖restrictUpsilon hxbar1 (h01ValCont prev₁ - h01ValCont prev₂)‖ := by
  set B : ℝ := k ^ 2 + 2 * (Real.log γ) ^ 2
  have hB : 0 ≤ B := by positivity
  rw [norm_restrictUpsilon_le_iff hxbar1 _ (by positivity)]
  intro x
  exact norm_le_of_duhamel_modal_bound
    (w := fun _ : ℕ ↦ (1 : ℝ))
    (c := fun j ↦ ⟪(ux₁ - ux₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩, dirichletSineL2 j⟫)
    (a := fun j s ↦ ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫)
    (T := ‖(ux₁ - ux₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩‖)
    (K := B)
    (M := ‖restrictUpsilon hxbar1 (h01ValCont prev₁ - h01ValCont prev₂)‖)
    (x := x.1) (xbar := xbar)
    (fun _ ↦ zero_le_one) hB (norm_nonneg _)
    x.2.1 x.2.2
    (fun j ↦ ((h01ValL.continuous.comp (prev₁ - prev₂).continuous).comp continuous_projIcc).inner
      continuous_const)
    (by simpa only [one_mul] using
      hasSum_norm_sq_dirichletSineL2 ((ux₁ - ux₂) ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩))
    (fun j ↦ modal_diff_ux_bound h1 h2 hxbar1 x j)
    (fun s hs F ↦ by
      have hsxbar : s ∈ Set.Icc (0 : ℝ) xbar := ⟨hs.1, hs.2.trans x.2.2⟩
      have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hsxbar.2.trans hxbar1⟩
      calc
        ∑ j ∈ F, (1 : ℝ) * ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫ ^ 2
            = ∑ j ∈ F, ⟪h01ValL ((prev₁ - prev₂) (proj01 s)), dirichletSineL2 j⟫ ^ 2 := by
              simp only [one_mul]
        _ ≤ ‖h01ValL ((prev₁ - prev₂) (proj01 s))‖ ^ 2 :=
              sum_le_hasSum F (fun j _ ↦ sq_nonneg _) (hasSum_norm_sq_dirichletSineL2 _)
        _ ≤ ‖restrictUpsilon hxbar1 (h01ValCont prev₁ - h01ValCont prev₂)‖ ^ 2 := by
              refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
              rw [proj01_of_mem hs1, ContinuousMap.sub_apply, map_sub]
              simpa only [ContinuousMap.sub_apply, h01ValCont_apply] using
                norm_eval_le_norm_restrictUpsilon hxbar1
                  (h01ValCont prev₁ - h01ValCont prev₂) ⟨s, hsxbar⟩)

/-- `UpsilonSpace` continuity bound for `operatorPCont` deduced from `\eqref{estP}`. -/
theorem norm_restrictUpsilon_operatorPCont_sub_le {k γ : ℝ} (hγ : 1 ≤ γ)
    {xbar : ℝ} (hxbar1 : xbar ≤ 1)
    (u v : C(Set.Icc (0 : ℝ) 1, H01Unit)) :
    ‖restrictUpsilon hxbar1 (operatorPCont k γ u) - restrictUpsilon hxbar1 (operatorPCont k γ v)‖ ≤
      2 * Real.log γ *
        ‖restrictUpsilon hxbar1 (h01GradCont u) - restrictUpsilon hxbar1 (h01GradCont v)‖ := by
  have hlog : 0 ≤ Real.log γ := Real.log_nonneg hγ
  rw [← restrictUpsilon_sub, norm_restrictUpsilon_le_iff hxbar1 _ (by positivity)]
  intro x
  rw [ContinuousMap.sub_apply, operatorPCont_apply, operatorPCont_apply, ← map_sub, ← map_sub]
  calc
    ‖operatorP k γ (h01ValL (u ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩ -
        v ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩))‖
        ≤ 2 * Real.log γ *
            ‖h01GradL (u ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩ -
              v ⟨x.1, x.2.1, x.2.2.trans hxbar1⟩)‖ :=
          norm_operatorP_le_two_log_mul_grad hγ _
    _ ≤ 2 * Real.log γ *
          ‖restrictUpsilon hxbar1 (h01GradCont u) - restrictUpsilon hxbar1 (h01GradCont v)‖ := by
          rw [map_sub, ← restrictUpsilon_sub]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [ContinuousMap.sub_apply, h01GradCont_apply] using
            norm_eval_le_norm_restrictUpsilon hxbar1 (h01GradCont u - h01GradCont v) x


end Papers.arxiv_2206_11323
