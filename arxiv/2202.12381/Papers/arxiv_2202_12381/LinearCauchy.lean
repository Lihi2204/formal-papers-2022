module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Dikhaminjia, Jemal Rogava, Mikheil
   Tsiklauri, "Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic
   Equation", arXiv:2202.12381, https://arxiv.org/abs/2202.12381, DOI:
   https://doi.org/10.1515/gmj-2022-2176. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.PositiveSqrt
public import Papers.arxiv_2202_12381.Defs

import PaperLib.Analysis.Semigroups.Duhamel
import PaperLib.Analysis.UnboundedOperator.DampedResolvent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

/-!
# Linear Hyperbolic Cauchy Problem Well-Posedness (Remark 2.1)

This module formalizes Remark 2.1 of
*Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic Equation*
(`arXiv:2202.12381v1`) by N. Dikhaminjia, J. Rogava, and M. Tsiklauri:
uniqueness, classical existence, and `D(A^{1/2})` velocity regularity for the linear
abstract hyperbolic Cauchy problem `u'' + A u = f` on `[0, T]` with `u(0) = φ₀ ∈ D(A)` and
`u'(0) = φ₁ ∈ D(A^{1/2})`, under either `C¹` forcing or `D(A^{1/2})`-continuous forcing.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_12381

open scoped InnerProductSpace

/-! ### 1. Uniqueness of Classical Solutions -/

/-- Uniqueness for the linear abstract hyperbolic Cauchy problem `u'' + A u = f` on `[0, T]`
via the inverse-operator energy `‖w(t)‖² + ⟪w'(t), A⁻¹ w'(t)⟫`. -/
theorem linearCauchy_unique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} (hT : 0 < T)
    {u₁ u₂ : ℝ → H}
    (hu₁ : IsClassicalHyperbolicSolution A 0 f φ₀ φ₁ T u₁)
    (hu₂ : IsClassicalHyperbolicSolution A 0 f φ₀ φ₁ T u₂) :
    Set.EqOn u₁ u₂ (Set.Icc 0 T) := by
  let w : ℝ → H := fun t ↦ u₁ t - u₂ t
  let w' : ℝ → H := fun t ↦ solDeriv T u₁ t - solDeriv T u₂ t
  let w'' : ℝ → H := fun t ↦ solSecondDeriv T u₁ t - solSecondDeriv T u₂ t
  let B : H →L[ℝ] H := LinearPMap.posDefInv A
  let E : ℝ → ℝ := fun t ↦ ⟪w t, w t⟫_ℝ + ⟪w' t, B (w' t)⟫_ℝ
  have hB_sa : IsSelfAdjoint B := LinearPMap.isSelfAdjoint_posDefInv hA hA_lb hα
  have hB_sym : B.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB_sa
  have hB_nn : 0 ≤ B := LinearPMap.posDefInv_nonneg hA hA_lb hα
  have hw0 : w 0 = 0 := by
    simp [w, hu₁.apply_zero, hu₂.apply_zero]
  have hw'0 : w' 0 = 0 := by
    simp [w', hu₁.solDeriv_zero hT, hu₂.solDeriv_zero hT]
  have hE0 : E 0 = 0 := by
    simp [E, hw0, hw'0]
  have hw_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w (w' t) (Set.Icc 0 T) t := fun t ht ↦
    (hu₁.hasDerivWithinAt_solDeriv hT ht).sub (hu₂.hasDerivWithinAt_solDeriv hT ht)
  have hw'_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w' (w'' t) (Set.Icc 0 T) t := fun t ht ↦
    (hu₁.hasDerivWithinAt_solSecondDeriv hT ht).sub
      (hu₂.hasDerivWithinAt_solSecondDeriv hT ht)
  have hw_mem : ∀ t ∈ Set.Icc 0 T, w t ∈ A.domain := fun t ht ↦
    A.domain.sub_mem (hu₁.mem_domain ht) (hu₂.mem_domain ht)
  have hw_eq : ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 T), w'' t = -A ⟨w t, hw_mem t ht⟩ :=
    fun t ht ↦ by
      have h1 := hu₁.pde_eq hT ht
      have h2 := hu₂.pde_eq hT ht
      simp only [Pi.zero_apply, add_zero] at h1 h2
      have hsub : w'' t + (solApplyA A u₁ t - solApplyA A u₂ t) = 0 := by
        dsimp only [w'']
        rw [← sub_eq_zero.mpr (h1.trans h2.symm)]
        abel
      have hA_sub : solApplyA A u₁ t - solApplyA A u₂ t = A ⟨w t, hw_mem t ht⟩ := by
        rw [solApplyA_def, solApplyA_def, ← opApplyOrZero_sub (hu₁.mem_domain ht)
          (hu₂.mem_domain ht)]
        exact opApplyOrZero_of_mem (hw_mem t ht)
      rw [hA_sub] at hsub
      exact eq_neg_of_add_eq_zero_left hsub
  have hE_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt E 0 (Set.Icc 0 T) t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (fun s ↦ ⟪w s, w s⟫_ℝ) (⟪w t, w' t⟫_ℝ + ⟪w' t, w t⟫_ℝ)
        (Set.Icc 0 T) t :=
      HasDerivWithinAt.inner ℝ (hw_deriv t ht) (hw_deriv t ht)
    have hBw' : HasDerivWithinAt (fun s ↦ B (w' s)) (B (w'' t)) (Set.Icc 0 T) t :=
      B.hasFDerivAt.comp_hasDerivWithinAt t (hw'_deriv t ht)
    have h2 : HasDerivWithinAt (fun s ↦ ⟪w' s, B (w' s)⟫_ℝ)
        (⟪w' t, B (w'' t)⟫_ℝ + ⟪w'' t, B (w' t)⟫_ℝ) (Set.Icc 0 T) t :=
      HasDerivWithinAt.inner ℝ (hw'_deriv t ht) hBw'
    have hsum_val :
        (⟪w t, w' t⟫_ℝ + ⟪w' t, w t⟫_ℝ) + (⟪w' t, B (w'' t)⟫_ℝ + ⟪w'' t, B (w' t)⟫_ℝ) = 0 := by
      have hBw'' : B (w'' t) = -w t := by
        rw [hw_eq t ht, B.map_neg]
        change -LinearPMap.posDefInv A (A ⟨w t, hw_mem t ht⟩) = -w t
        rw [LinearPMap.posDefInv_apply_self hA hA_lb hα ⟨w t, hw_mem t ht⟩]
      have hterm1 : ⟪w' t, B (w'' t)⟫_ℝ = -⟪w' t, w t⟫_ℝ := by
        rw [hBw'', inner_neg_right]
      have hterm2 : ⟪w'' t, B (w' t)⟫_ℝ = -⟪w t, w' t⟫_ℝ := by
        calc ⟪w'' t, B (w' t)⟫_ℝ
            = ⟪B (w'' t), w' t⟫_ℝ := (hB_sym (w'' t) (w' t)).symm
          _ = ⟪-w t, w' t⟫_ℝ := by rw [hBw'']
          _ = -⟪w t, w' t⟫_ℝ := inner_neg_left (w t) (w' t)
      rw [hterm1, hterm2]
      ring
    have hE_add : HasDerivWithinAt E
        ((⟪w t, w' t⟫_ℝ + ⟪w' t, w t⟫_ℝ) + (⟪w' t, B (w'' t)⟫_ℝ + ⟪w'' t, B (w' t)⟫_ℝ))
        (Set.Icc 0 T) t :=
      (h1.add h2).congr (fun _ _ ↦ rfl) rfl
    rwa [hsum_val] at hE_add
  have hE_const : ∀ t ∈ Set.Icc 0 T, E t = E 0 := fun t ht ↦
    (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hE_deriv s hs).differentiableWithinAt)
      (fun s hs ↦ by
        have hf := (hE_deriv s hs).hasFDerivWithinAt
        simpa using hf.fderivWithin ((uniqueDiffOn_Icc hT) s hs))
      ht (Set.left_mem_Icc.mpr hT.le)
  intro t ht
  have hpos : 0 ≤ ⟪w' t, B (w' t)⟫_ℝ := by
    have hp := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB_nn |>
      ContinuousLinearMap.isPositive_def.mp).2 (w' t)
    rw [ContinuousLinearMap.reApplyInnerSelf_apply] at hp
    simpa [real_inner_comm] using hp
  have hnorm_le : ⟪w t, w t⟫_ℝ ≤ 0 := by
    have hEt : E t = 0 := (hE_const t ht).trans hE0
    dsimp only [E] at hEt
    linarith
  have hw_sq : ‖w t‖ ^ 2 ≤ 0 := by
    simpa [real_inner_self_eq_norm_sq] using hnorm_le
  have hw_zero : w t = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (w t)]
  exact sub_eq_zero.mp hw_zero

/-! ### 2. First-Order Semigroup Reduction Helpers -/

section SemigroupReduction

private lemma linearPMap_apply_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T₁ T₂ : E →ₗ.[ℝ] E} (h : T₁ = T₂) {x : E} (hx₁ : x ∈ T₁.domain) (hx₂ : x ∈ T₂.domain) :
    T₁ ⟨x, hx₁⟩ = T₂ ⟨x, hx₂⟩ := by
  subst h
  rfl

private noncomputable def phaseGenerator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) :
    WithLp 2 (H × H) →ₗ.[ℝ] WithLp 2 (H × H) where
  domain :=
    { carrier := { U : WithLp 2 (H × H) |
        U.fst ∈ (LinearPMap.posDefSqrt A).domain ∧
        U.snd ∈ (LinearPMap.posDefSqrt A).domain }
      zero_mem' := ⟨(LinearPMap.posDefSqrt A).domain.zero_mem,
        (LinearPMap.posDefSqrt A).domain.zero_mem⟩
      add_mem' := fun hx hy ↦
        ⟨(LinearPMap.posDefSqrt A).domain.add_mem hx.1 hy.1,
         (LinearPMap.posDefSqrt A).domain.add_mem hx.2 hy.2⟩
      smul_mem' := fun c _ hx ↦
        ⟨(LinearPMap.posDefSqrt A).domain.smul_mem c hx.1,
         (LinearPMap.posDefSqrt A).domain.smul_mem c hx.2⟩ }
  toFun :=
    { toFun := fun U ↦ WithLp.toLp 2
        (LinearPMap.posDefSqrt A ⟨U.1.snd, U.2.2⟩,
         -LinearPMap.posDefSqrt A ⟨U.1.fst, U.2.1⟩)
      map_add' := fun U V ↦ by
        have h1 : LinearPMap.posDefSqrt A ⟨(U.1 + V.1).snd, (U + V).2.2⟩ =
            LinearPMap.posDefSqrt A ⟨U.1.snd, U.2.2⟩ +
            LinearPMap.posDefSqrt A ⟨V.1.snd, V.2.2⟩ :=
          (LinearPMap.posDefSqrt A).map_add ⟨U.1.snd, U.2.2⟩ ⟨V.1.snd, V.2.2⟩
        have h2 : LinearPMap.posDefSqrt A ⟨(U.1 + V.1).fst, (U + V).2.1⟩ =
            LinearPMap.posDefSqrt A ⟨U.1.fst, U.2.1⟩ +
            LinearPMap.posDefSqrt A ⟨V.1.fst, V.2.1⟩ :=
          (LinearPMap.posDefSqrt A).map_add ⟨U.1.fst, U.2.1⟩ ⟨V.1.fst, V.2.1⟩
        apply (WithLp.equiv 2 (H × H)).injective
        ext
        · exact h1
        · change -LinearPMap.posDefSqrt A ⟨(U.1 + V.1).fst, (U + V).2.1⟩ =
            -LinearPMap.posDefSqrt A ⟨U.1.fst, U.2.1⟩ +
            -LinearPMap.posDefSqrt A ⟨V.1.fst, V.2.1⟩
          rw [h2, neg_add]
      map_smul' := fun c U ↦ by
        have h1 : LinearPMap.posDefSqrt A ⟨(c • U.1).snd, (c • U).2.2⟩ =
            c • LinearPMap.posDefSqrt A ⟨U.1.snd, U.2.2⟩ :=
          (LinearPMap.posDefSqrt A).map_smul c ⟨U.1.snd, U.2.2⟩
        have h2 : LinearPMap.posDefSqrt A ⟨(c • U.1).fst, (c • U).2.1⟩ =
            c • LinearPMap.posDefSqrt A ⟨U.1.fst, U.2.1⟩ :=
          (LinearPMap.posDefSqrt A).map_smul c ⟨U.1.fst, U.2.1⟩
        apply (WithLp.equiv 2 (H × H)).injective
        ext
        · exact h1
        · change -LinearPMap.posDefSqrt A ⟨(c • U.1).fst, (c • U).2.1⟩ =
            c • (-LinearPMap.posDefSqrt A ⟨U.1.fst, U.2.1⟩)
          rw [h2, smul_neg] }

private lemma mem_phaseGenerator_domain_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) (U : WithLp 2 (H × H)) :
    U ∈ (phaseGenerator A).domain ↔
      U.fst ∈ (LinearPMap.posDefSqrt A).domain ∧
      U.snd ∈ (LinearPMap.posDefSqrt A).domain :=
  Iff.rfl

private lemma phaseGenerator_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) (U : (phaseGenerator A).domain) :
    phaseGenerator A U = WithLp.toLp 2
      (LinearPMap.posDefSqrt A ⟨U.1.snd, U.2.2⟩,
       -LinearPMap.posDefSqrt A ⟨U.1.fst, U.2.1⟩) :=
  rfl

private lemma dense_phaseGenerator_domain
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    Dense ((phaseGenerator A).domain : Set (WithLp 2 (H × H))) := by
  have hd_sqrt : Dense ((LinearPMap.posDefSqrt A).domain : Set H) :=
    (LinearPMap.isSelfAdjoint_posDefSqrt hA hA_lb hα).dense_domain
  have hd_prod : Dense
      (((LinearPMap.posDefSqrt A).domain : Set H) ×ˢ
       ((LinearPMap.posDefSqrt A).domain : Set H)) :=
    hd_sqrt.prod hd_sqrt
  have hpre : (WithLp.homeomorphProd 2 H H) ⁻¹'
      (((LinearPMap.posDefSqrt A).domain : Set H) ×ˢ
       ((LinearPMap.posDefSqrt A).domain : Set H)) =
      ((phaseGenerator A).domain : Set (WithLp 2 (H × H))) := by
    ext U
    rfl
  rw [← hpre]
  exact hd_prod.preimage (WithLp.homeomorphProd 2 H H).isOpenMap

private lemma isDissipative_phaseGenerator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) :
    TauCeti.Semigroups.IsDissipative (phaseGenerator A) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro U
  rw [phaseGenerator_apply, WithLp.prod_inner_apply]
  have hsym := LinearPMap.isFormalAdjoint_posDefSqrt A
    ⟨U.1.snd, U.2.2⟩ ⟨U.1.fst, U.2.1⟩
  have heq : ⟪LinearPMap.posDefSqrt A ⟨U.1.snd, U.2.2⟩, U.1.fst⟫_ℝ =
      ⟪LinearPMap.posDefSqrt A ⟨U.1.fst, U.2.1⟩, U.1.snd⟫_ℝ := by
    simpa [real_inner_comm] using hsym
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_neg_left, heq]
  linarith

private lemma isMDissipative_phaseGenerator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α) :
    TauCeti.Semigroups.IsMDissipative (phaseGenerator A) := by
  refine (isDissipative_phaseGenerator A).isMDissipative one_pos ?_
  intro Y
  set a : H := Y.fst
  set b : H := Y.snd
  set Ra : H := LinearPMap.dampedInv A 1 a
  set Rb : H := LinearPMap.dampedInv A 1 b
  have hRa_A : Ra ∈ A.domain := LinearPMap.dampedInv_mem_domain hA hA_lb hα.le one_pos a
  have hRb_A : Rb ∈ A.domain := LinearPMap.dampedInv_mem_domain hA hA_lb hα.le one_pos b
  have hRa_s : Ra ∈ (LinearPMap.posDefSqrt A).domain :=
    LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα hRa_A
  have hRb_s : Rb ∈ (LinearPMap.posDefSqrt A).domain :=
    LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα hRb_A
  have hSRa_s : LinearPMap.posDefSqrt A ⟨Ra, hRa_s⟩ ∈ (LinearPMap.posDefSqrt A).domain :=
    LinearPMap.posDefSqrt_mem_posDefSqrt_domain_of_mem_domain hA hA_lb hα ⟨Ra, hRa_A⟩
  have hSRb_s : LinearPMap.posDefSqrt A ⟨Rb, hRb_s⟩ ∈ (LinearPMap.posDefSqrt A).domain :=
    LinearPMap.posDefSqrt_mem_posDefSqrt_domain_of_mem_domain hA hA_lb hα ⟨Rb, hRb_A⟩
  let w : H := Ra + LinearPMap.posDefSqrt A ⟨Rb, hRb_s⟩
  let v : H := Rb - LinearPMap.posDefSqrt A ⟨Ra, hRa_s⟩
  have hw_s : w ∈ (LinearPMap.posDefSqrt A).domain :=
    (LinearPMap.posDefSqrt A).domain.add_mem hRa_s hSRb_s
  have hv_s : v ∈ (LinearPMap.posDefSqrt A).domain :=
    (LinearPMap.posDefSqrt A).domain.sub_mem hRb_s hSRa_s
  let U : WithLp 2 (H × H) := WithLp.toLp 2 (w, v)
  have hU_mem : U ∈ (phaseGenerator A).domain :=
    (mem_phaseGenerator_domain_iff A U).mpr ⟨hw_s, hv_s⟩
  refine ⟨⟨U, hU_mem⟩, ?_⟩
  have hSw : LinearPMap.posDefSqrt A ⟨w, hw_s⟩ =
      LinearPMap.posDefSqrt A ⟨Ra, hRa_s⟩ + A ⟨Rb, hRb_A⟩ := by
    have hadd := (LinearPMap.posDefSqrt A).map_add
      ⟨Ra, hRa_s⟩ ⟨LinearPMap.posDefSqrt A ⟨Rb, hRb_s⟩, hSRb_s⟩
    have hsq := LinearPMap.posDefSqrt_posDefSqrt_of_mem_domain hA hA_lb hα ⟨Rb, hRb_A⟩
    exact hadd.trans (congrArg (LinearPMap.posDefSqrt A ⟨Ra, hRa_s⟩ + ·) hsq)
  have hSv : LinearPMap.posDefSqrt A ⟨v, hv_s⟩ =
      LinearPMap.posDefSqrt A ⟨Rb, hRb_s⟩ - A ⟨Ra, hRa_A⟩ := by
    have hsub := (LinearPMap.posDefSqrt A).map_sub
      ⟨Rb, hRb_s⟩ ⟨LinearPMap.posDefSqrt A ⟨Ra, hRa_s⟩, hSRa_s⟩
    have hsq := LinearPMap.posDefSqrt_posDefSqrt_of_mem_domain hA hA_lb hα ⟨Ra, hRa_A⟩
    exact hsub.trans (congrArg (LinearPMap.posDefSqrt A ⟨Rb, hRb_s⟩ - ·) hsq)
  have hres_a : Ra + A ⟨Ra, hRa_A⟩ = a := by
    simpa [Ra] using LinearPMap.apply_dampedInv_add hA hA_lb hα.le one_pos a
  have hres_b : Rb + A ⟨Rb, hRb_A⟩ = b := by
    simpa [Rb] using LinearPMap.apply_dampedInv_add hA hA_lb hα.le one_pos b
  have hG_fst : (phaseGenerator A ⟨U, hU_mem⟩).fst = LinearPMap.posDefSqrt A ⟨v, hv_s⟩ := by
    rw [phaseGenerator_apply, WithLp.toLp_fst]
    rfl
  have hG_snd : (phaseGenerator A ⟨U, hU_mem⟩).snd = -LinearPMap.posDefSqrt A ⟨w, hw_s⟩ := by
    rw [phaseGenerator_apply, WithLp.toLp_snd]
    rfl
  have hU_fst : U.fst = w := WithLp.toLp_fst (p := 2) (w, v)
  have hU_snd : U.snd = v := WithLp.toLp_snd (p := 2) (w, v)
  apply (WithLp.equiv 2 (H × H)).injective
  refine Prod.ext ?_ ?_
  · change (WithLp.ofLp ((1 : ℝ) • U - phaseGenerator A ⟨U, hU_mem⟩)).1 = (WithLp.ofLp Y).1
    rw [WithLp.ofLp_fst, WithLp.ofLp_fst, one_smul, WithLp.sub_fst, hG_fst, hU_fst, hSv]
    calc Ra + LinearPMap.posDefSqrt A ⟨Rb, hRb_s⟩ -
          (LinearPMap.posDefSqrt A ⟨Rb, hRb_s⟩ - A ⟨Ra, hRa_A⟩)
        = Ra + A ⟨Ra, hRa_A⟩ := by abel
      _ = a := hres_a
  · change (WithLp.ofLp ((1 : ℝ) • U - phaseGenerator A ⟨U, hU_mem⟩)).2 = (WithLp.ofLp Y).2
    rw [WithLp.ofLp_snd, WithLp.ofLp_snd, one_smul, WithLp.sub_snd, hG_snd, hU_snd,
      sub_neg_eq_add, hSw]
    calc Rb - LinearPMap.posDefSqrt A ⟨Ra, hRa_s⟩ +
          (LinearPMap.posDefSqrt A ⟨Ra, hRa_s⟩ + A ⟨Rb, hRb_A⟩)
        = Rb + A ⟨Rb, hRb_A⟩ := by abel
      _ = b := hres_b

private noncomputable def phaseInv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    ((-(LinearPMap.posDefInvSqrt A ∘L WithLp.sndL 2 ℝ H H)).prod
      (LinearPMap.posDefInvSqrt A ∘L WithLp.fstL 2 ℝ H H))

private lemma phaseInv_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) (x : WithLp 2 (H × H)) :
    phaseInv A x = WithLp.toLp 2
      (-LinearPMap.posDefInvSqrt A x.snd, LinearPMap.posDefInvSqrt A x.fst) :=
  rfl

private lemma phaseInv_mem_domain
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) (x : WithLp 2 (H × H)) :
    phaseInv A x ∈ (phaseGenerator A).domain := by
  rw [mem_phaseGenerator_domain_iff, phaseInv_apply]
  refine ⟨?_, ?_⟩
  · change -LinearPMap.posDefInvSqrt A x.snd ∈ (LinearPMap.posDefSqrt A).domain
    rw [← (LinearPMap.posDefInvSqrt A).map_neg]
    exact LinearPMap.posDefInvSqrt_mem_posDefSqrt_domain A (-x.snd)
  · exact LinearPMap.posDefInvSqrt_mem_posDefSqrt_domain A x.fst

private lemma phaseGenerator_phaseInv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    (x : WithLp 2 (H × H)) :
    phaseGenerator A ⟨phaseInv A x, phaseInv_mem_domain A x⟩ = x := by
  rw [phaseGenerator_apply]
  have h1 : LinearPMap.posDefSqrt A
      ⟨(phaseInv A x).snd, (phaseInv_mem_domain A x).2⟩ = x.fst := by
    have heq : (⟨(phaseInv A x).snd, (phaseInv_mem_domain A x).2⟩ :
        (LinearPMap.posDefSqrt A).domain) =
        ⟨LinearPMap.posDefInvSqrt A x.fst,
          LinearPMap.posDefInvSqrt_mem_posDefSqrt_domain A x.fst⟩ :=
      Subtype.ext rfl
    rw [heq]
    exact LinearPMap.posDefSqrt_posDefInvSqrt hA hA_lb hα x.fst
  have h2 : -LinearPMap.posDefSqrt A
      ⟨(phaseInv A x).fst, (phaseInv_mem_domain A x).1⟩ = x.snd := by
    have hmem_neg : LinearPMap.posDefInvSqrt A (-x.snd) ∈
        (LinearPMap.posDefSqrt A).domain :=
      LinearPMap.posDefInvSqrt_mem_posDefSqrt_domain A (-x.snd)
    have heq : (⟨(phaseInv A x).fst, (phaseInv_mem_domain A x).1⟩ :
        (LinearPMap.posDefSqrt A).domain) =
        ⟨LinearPMap.posDefInvSqrt A (-x.snd), hmem_neg⟩ := by
      refine Subtype.ext ?_
      change -LinearPMap.posDefInvSqrt A x.snd = LinearPMap.posDefInvSqrt A (-x.snd)
      exact ((LinearPMap.posDefInvSqrt A).map_neg _).symm
    rw [heq, LinearPMap.posDefSqrt_posDefInvSqrt hA hA_lb hα (-x.snd), neg_neg]
  apply (WithLp.equiv 2 (H × H)).injective
  ext
  · exact h1
  · exact h2

private lemma lift_phase_solution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    {T : ℝ} (hT : 0 < T) {φ₀ φ₁ : H} (hφ₀ : φ₀ ∈ A.domain)
    {f f_ext : ℝ → H}
    (hf_eq : Set.EqOn f_ext f (Set.Icc 0 T))
    (hf_cont : ContinuousOn f_ext (Set.Icc 0 T))
    {U : ℝ → WithLp 2 (H × H)}
    (hU : TauCeti.Semigroups.IsInhomogeneousClassicalSolution (phaseGenerator A)
      (fun s ↦ WithLp.toLp 2 (0, f_ext s))
      (WithLp.toLp 2 (LinearPMap.posDefSqrt A ⟨φ₀,
        LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα hφ₀⟩, φ₁)) U) :
    IsClassicalHyperbolicSolution A 0 f φ₀ φ₁ T
      (fun t ↦ LinearPMap.posDefInvSqrt A (U t).fst) ∧
    (∀ t ∈ Set.Icc 0 T,
      solDeriv T (fun s ↦ LinearPMap.posDefInvSqrt A (U s).fst) t ∈
        (LinearPMap.posDefSqrt A).domain) ∧
    ContinuousOn
      (fun t ↦ sqrtApplyOrZero A (solDeriv T (fun s ↦ LinearPMap.posDefInvSqrt A (U s).fst) t))
      (Set.Icc 0 T) := by
  let u : ℝ → H := fun t ↦ LinearPMap.posDefInvSqrt A (U t).fst
  have hU_cont : ContinuousOn U (Set.Ici 0) := hU.continuousOn
  rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hU
  rcases hU with ⟨hU0, U', hU'_cont, hU_pt⟩
  let w : ℝ → H := fun t ↦ (U t).fst
  let v : ℝ → H := fun t ↦ (U t).snd
  let u'' : ℝ → H := fun t ↦ (U' t).snd
  let Au : ℝ → H := fun t ↦ f_ext t - u'' t
  have hu0 : u 0 = φ₀ := by
    dsimp only [u]
    have hw0 : (U 0).fst =
        LinearPMap.posDefSqrt A ⟨φ₀, LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα hφ₀⟩ := by
      rw [hU0]
      rfl
    rw [hw0]
    exact LinearPMap.posDefInvSqrt_posDefSqrt A
      ⟨φ₀, LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα hφ₀⟩
  have hv0 : v 0 = φ₁ := by
    dsimp only [v]
    rw [hU0]
    rfl
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    (WithLp.sndL 2 ℝ H H).continuous.comp_continuousOn (hU_cont.mono Set.Icc_subset_Ici_self)
  have hu''_cont : ContinuousOn u'' (Set.Icc 0 T) :=
    (WithLp.sndL 2 ℝ H H).continuous.comp_continuousOn (hU'_cont.mono Set.Icc_subset_Ici_self)
  have hAu_cont : ContinuousOn Au (Set.Icc 0 T) := hf_cont.sub hu''_cont
  have hpt_Icc : ∀ t ∈ Set.Icc 0 T,
      ∃ hut : u t ∈ A.domain,
        HasDerivWithinAt u (v t) (Set.Icc 0 T) t ∧
        HasDerivWithinAt v (u'' t) (Set.Icc 0 T) t ∧
        A ⟨u t, hut⟩ = Au t ∧
        u'' t + Au t + (0 : H → H) (u t) = f t := fun t ht ↦ by
    obtain ⟨hUt, hUd, hUeq⟩ := hU_pt t ht.1
    have hUt_pair := (mem_phaseGenerator_domain_iff A (U t)).mp hUt
    have hU'_fst : (U' t).fst = LinearPMap.posDefSqrt A ⟨v t, hUt_pair.2⟩ := by
      rw [hUeq, phaseGenerator_apply]
      change (WithLp.toLp 2
        (LinearPMap.posDefSqrt A ⟨(U t).snd, hUt.2⟩,
         -LinearPMap.posDefSqrt A ⟨(U t).fst, hUt.1⟩) +
        WithLp.toLp 2 (0, f_ext t)).fst = _
      simp [v]
    have hU'_snd : u'' t = -LinearPMap.posDefSqrt A ⟨w t, hUt_pair.1⟩ + f_ext t := by
      dsimp only [u'']
      rw [hUeq, phaseGenerator_apply]
      change (WithLp.toLp 2
        (LinearPMap.posDefSqrt A ⟨(U t).snd, hUt.2⟩,
         -LinearPMap.posDefSqrt A ⟨(U t).fst, hUt.1⟩) +
        WithLp.toLp 2 (0, f_ext t)).snd = _
      simp [w]
    have hw_deriv :
        HasDerivWithinAt w (LinearPMap.posDefSqrt A ⟨v t, hUt_pair.2⟩) (Set.Ici 0) t := by
      rw [← hU'_fst]
      exact (WithLp.fstL 2 ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t hUd
    have hu_deriv : HasDerivWithinAt u (v t) (Set.Ici 0) t := by
      have hcomp := (LinearPMap.posDefInvSqrt A).hasFDerivAt.comp_hasDerivWithinAt t hw_deriv
      dsimp only [Function.comp_def, w] at hcomp
      rwa [LinearPMap.posDefInvSqrt_posDefSqrt A ⟨v t, hUt_pair.2⟩] at hcomp
    have hv_deriv : HasDerivWithinAt v (u'' t) (Set.Ici 0) t :=
      (WithLp.sndL 2 ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t hUd
    have hu_sqrt : u t ∈ (LinearPMap.posDefSqrt A).domain :=
      LinearPMap.posDefInvSqrt_mem_posDefSqrt_domain A (w t)
    have hSu_eq : LinearPMap.posDefSqrt A ⟨u t, hu_sqrt⟩ = w t :=
      LinearPMap.posDefSqrt_posDefInvSqrt hA hA_lb hα (w t)
    have hut : u t ∈ A.domain := by
      rw [LinearPMap.mem_domain_iff_posDefSqrt_mem_domain hA hA_lb hα]
      exact ⟨hu_sqrt, hSu_eq ▸ hUt_pair.1⟩
    have hAu_eq : A ⟨u t, hut⟩ = Au t := by
      have hss := LinearPMap.posDefSqrt_posDefSqrt_of_mem_domain hA hA_lb hα ⟨u t, hut⟩
      have hsub1 : LinearPMap.posDefSqrt A
          ⟨u t, LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα hut⟩ = w t := by
        calc LinearPMap.posDefSqrt A
              ⟨u t, LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα hut⟩
            = LinearPMap.posDefSqrt A ⟨u t, hu_sqrt⟩ := congrArg (LinearPMap.posDefSqrt A) rfl
          _ = w t := hSu_eq
      have hsub2 : LinearPMap.posDefSqrt A
          ⟨LinearPMap.posDefSqrt A
              ⟨u t, LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα hut⟩,
            LinearPMap.posDefSqrt_mem_posDefSqrt_domain_of_mem_domain hA hA_lb hα ⟨u t, hut⟩⟩ =
          LinearPMap.posDefSqrt A ⟨w t, hUt_pair.1⟩ :=
        congrArg (LinearPMap.posDefSqrt A) (Subtype.ext hsub1)
      calc A ⟨u t, hut⟩
          = LinearPMap.posDefSqrt A ⟨w t, hUt_pair.1⟩ := hss.symm.trans hsub2
        _ = f_ext t - u'' t := by rw [hU'_snd]; abel
        _ = Au t := rfl
    refine ⟨hut, hu_deriv.mono Set.Icc_subset_Ici_self, hv_deriv.mono Set.Icc_subset_Ici_self,
      hAu_eq, ?_⟩
    dsimp only [Au]
    simp only [Pi.zero_apply, add_zero]
    rw [hf_eq ht]
    abel
  have hsol : IsClassicalHyperbolicSolution A 0 f φ₀ φ₁ T u := by
    rw [isClassicalHyperbolicSolution_iff]
    exact ⟨v, u'', Au, hv_cont, hu''_cont, hAu_cont, continuousOn_const, hu0, hv0, hpt_Icc⟩
  have hsolDeriv_eq : ∀ t ∈ Set.Icc 0 T, solDeriv T u t = v t := fun t ht ↦ by
    obtain ⟨_, hd, _, _, _⟩ := hpt_Icc t ht
    rw [solDeriv_def]
    exact hd.derivWithin ((uniqueDiffOn_Icc hT) t ht)
  have hv_mem : ∀ t ∈ Set.Icc 0 T, solDeriv T u t ∈ (LinearPMap.posDefSqrt A).domain :=
    fun t ht ↦ by
      rw [hsolDeriv_eq t ht]
      exact ((mem_phaseGenerator_domain_iff A (U t)).mp (hU_pt t ht.1).choose).2
  have hsqrt_cont : ContinuousOn (fun t ↦ sqrtApplyOrZero A (solDeriv T u t)) (Set.Icc 0 T) := by
    have hfst_cont : ContinuousOn (fun t ↦ (U' t).fst) (Set.Icc 0 T) :=
      (WithLp.fstL 2 ℝ H H).continuous.comp_continuousOn (hU'_cont.mono Set.Icc_subset_Ici_self)
    refine hfst_cont.congr fun t ht ↦ ?_
    obtain ⟨hUt, _, hUeq⟩ := hU_pt t ht.1
    have hUt_snd : v t ∈ (LinearPMap.posDefSqrt A).domain :=
      ((mem_phaseGenerator_domain_iff A (U t)).mp hUt).2
    have hU'_fst : (U' t).fst = LinearPMap.posDefSqrt A ⟨v t, hUt_snd⟩ := by
      rw [hUeq, phaseGenerator_apply]
      change (WithLp.toLp 2
        (LinearPMap.posDefSqrt A ⟨(U t).snd, hUt.2⟩,
         -LinearPMap.posDefSqrt A ⟨(U t).fst, hUt.1⟩) +
        WithLp.toLp 2 (0, f_ext t)).fst = _
      simp [v]
    rw [hsolDeriv_eq t ht, sqrtApplyOrZero_of_mem hUt_snd]
    exact hU'_fst.symm
  exact ⟨hsol, hv_mem, hsqrt_cont⟩

private lemma continuous_clampIcc {T : ℝ} : Continuous (fun t : ℝ ↦ min T (max 0 t)) :=
  continuous_const.min (continuous_const.max continuous_id)

private lemma clampIcc_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : min T (max 0 t) ∈ Set.Icc 0 T :=
  ⟨le_min hT (le_max_left 0 t), min_le_left T _⟩

private lemma clampIcc_eq_self {T t : ℝ} (ht : t ∈ Set.Icc 0 T) : min T (max 0 t) = t := by
  rw [max_eq_right ht.1, min_eq_right ht.2]

end SemigroupReduction

/-! ### 3. Existence and Combined Remark 2.1 -/

/-- Existence and `D(A^{1/2})` velocity regularity for the linear abstract hyperbolic Cauchy
problem `u'' + A u = f` on `[0, T]` under either `C¹` forcing or `D(A^{1/2})`-continuous forcing.
-/
theorem linearCauchy_exists
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    {T : ℝ} (hT : 0 < T) {φ₀ φ₁ : H}
    (hφ₀ : φ₀ ∈ A.domain) (hφ₁ : φ₁ ∈ (LinearPMap.posDefSqrt A).domain)
    {f : ℝ → H}
    (hf : (∃ f' : ℝ → H, ContinuousOn f' (Set.Icc 0 T) ∧
            ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (f' t) (Set.Icc 0 T) t) ∨
          ((∀ t ∈ Set.Icc 0 T, f t ∈ (LinearPMap.posDefSqrt A).domain) ∧
            ContinuousOn (fun t ↦ sqrtApplyOrZero A (f t)) (Set.Icc 0 T))) :
    ∃ u : ℝ → H,
      IsClassicalHyperbolicSolution A 0 f φ₀ φ₁ T u ∧
      (∀ t ∈ Set.Icc 0 T, solDeriv T u t ∈ (LinearPMap.posDefSqrt A).domain) ∧
      ContinuousOn (fun t ↦ sqrtApplyOrZero A (solDeriv T u t)) (Set.Icc 0 T) := by
  obtain ⟨S, hS_gen⟩ :=
    (isMDissipative_phaseGenerator hA hA_lb hα).exists_contractionSemigroup_generator_eq
      (dense_phaseGenerator_domain hA hA_lb hα)
  let S₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (WithLp 2 (H × H)) :=
    S.toStronglyContinuousSemigroup
  change S₀.generator = phaseGenerator A at hS_gen
  let U₀ : WithLp 2 (H × H) := WithLp.toLp 2
    (LinearPMap.posDefSqrt A ⟨φ₀, LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα hφ₀⟩, φ₁)
  have hU₀_G : U₀ ∈ (phaseGenerator A).domain := by
    rw [mem_phaseGenerator_domain_iff]
    exact ⟨LinearPMap.posDefSqrt_mem_posDefSqrt_domain_of_mem_domain hA hA_lb hα ⟨φ₀, hφ₀⟩, hφ₁⟩
  have hU₀_S : U₀ ∈ S₀.domain := by
    rw [← S₀.generator_domain, hS_gen]
    exact hU₀_G
  rcases hf with ⟨f', hf'_cont, hf_deriv⟩ | ⟨hf_dom, hf_sqrt_cont⟩
  · let f'_ext : ℝ → H := fun t ↦ f' (min T (max 0 t))
    have hf'_ext_cont : Continuous f'_ext :=
      hf'_cont.comp_continuous continuous_clampIcc (clampIcc_mem hT.le)
    let f_ext : ℝ → H := fun t ↦ f 0 + ∫ s in (0 : ℝ)..t, f'_ext s
    have hf_cont_Icc : ContinuousOn f (Set.Icc 0 T) := fun t ht ↦
      (hf_deriv t ht).continuousWithinAt
    have hf_eq : Set.EqOn f_ext f (Set.Icc 0 T) := fun t ht ↦ by
      dsimp only [f_ext]
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp
      · have hint_eq : ∫ s in (0 : ℝ)..t, f'_ext s = f t - f 0 := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
            (hf_cont_Icc.mono (Set.Icc_subset_Icc_right ht.2)) (fun s hs ↦ ?_)
            (hf'_ext_cont.intervalIntegrable 0 t)
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          have hs_mem : Set.Icc 0 T ∈ nhds s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
          have hd := (hf_deriv s hsT).hasDerivAt hs_mem
          simpa [f'_ext, clampIcc_eq_self hsT] using hd
        rw [hint_eq]
        abel
    have hf_ext_deriv : ∀ t : ℝ, HasDerivAt f_ext (f'_ext t) t := fun t ↦
      (hf'_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (f 0)
    have hf_ext_cont : Continuous f_ext :=
      continuous_iff_continuousAt.mpr fun t ↦ (hf_ext_deriv t).continuousAt
    let F' : ℝ → WithLp 2 (H × H) := fun s ↦ phaseInv A (WithLp.toLp 2 (0, f'_ext s))
    let V₀ : WithLp 2 (H × H) := U₀ + phaseInv A (WithLp.toLp 2 (0, f 0))
    have hV₀_S : V₀ ∈ S₀.domain := by
      refine S₀.domain.add_mem hU₀_S ?_
      rw [← S₀.generator_domain, hS_gen]
      exact phaseInv_mem_domain A _
    have hF'_cont : ContinuousOn F' (Set.Ici 0) :=
      ((phaseInv A).continuous.comp
        ((WithLp.prod_continuous_toLp (p := 2) (α := H) (β := H)).comp
          (continuous_const.prodMk hf'_ext_cont))).continuousOn
    have hAF' : ∃ g : ℝ → WithLp 2 (H × H), ContinuousOn g (Set.Ici 0) ∧
        ∀ s : ℝ, 0 ≤ s → ∃ hs : F' s ∈ S₀.domain,
          S₀.generator ⟨F' s, by rw [S₀.generator_domain]; exact hs⟩ = g s := by
      refine ⟨fun s ↦ WithLp.toLp 2 (0, f'_ext s), ?_, fun s _ ↦ ?_⟩
      · exact ((WithLp.prod_continuous_toLp (p := 2) (α := H) (β := H)).comp
          (continuous_const.prodMk hf'_ext_cont)).continuousOn
      · have hs_G : F' s ∈ (phaseGenerator A).domain := phaseInv_mem_domain A _
        have hs_S : F' s ∈ S₀.domain := by
          rw [← S₀.generator_domain, hS_gen]
          exact hs_G
        refine ⟨hs_S, ?_⟩
        calc S₀.generator ⟨F' s, by rw [S₀.generator_domain]; exact hs_S⟩
            = phaseGenerator A ⟨F' s, hs_G⟩ := linearPMap_apply_congr hS_gen _ hs_G
          _ = WithLp.toLp 2 (0, f'_ext s) := phaseGenerator_phaseInv hA hA_lb hα _
    have hV_S := S₀.isInhomogeneousClassicalSolution_duhamel hV₀_S hF'_cont hAF'
    let V : ℝ → WithLp 2 (H × H) := S₀.duhamel F' V₀
    rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hV_S
    rcases hV_S with ⟨hV0, V', hV'_cont, hV_pt⟩
    let R_op : H →L[ℝ] WithLp 2 (H × H) :=
      (phaseInv A).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ H H))
    have hR_op : ∀ x : H, R_op x = phaseInv A (WithLp.toLp 2 (0, x)) := fun _ ↦ rfl
    let U : ℝ → WithLp 2 (H × H) := fun t ↦ V t - R_op (f_ext t)
    let U' : ℝ → WithLp 2 (H × H) := fun t ↦ V' t - F' t
    have hU_sol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution (phaseGenerator A)
        (fun s ↦ WithLp.toLp 2 (0, f_ext s)) U₀ U := by
      rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff]
      refine ⟨?_, U', hV'_cont.sub hF'_cont, fun t ht ↦ ?_⟩
      · dsimp only [U, V, V₀]
        rw [hV0, hR_op]
        have hf0 : f_ext 0 = f 0 := by simp [f_ext]
        rw [hf0, add_sub_cancel_right]
      · obtain ⟨hVt_S, hVd, hVeq⟩ := hV_pt t ht
        have hVt_G : V t ∈ (phaseGenerator A).domain := by
          dsimp only [V]
          rw [← hS_gen]
          exact hVt_S
        have hRt_G : R_op (f_ext t) ∈ (phaseGenerator A).domain := by
          rw [hR_op]
          exact phaseInv_mem_domain A _
        have hUt_G : U t ∈ (phaseGenerator A).domain :=
          (phaseGenerator A).domain.sub_mem hVt_G hRt_G
        have hRd : HasDerivWithinAt (fun s ↦ R_op (f_ext s)) (F' t) (Set.Ici 0) t :=
          R_op.hasFDerivAt.comp_hasDerivWithinAt t
            ((hf_ext_deriv t).hasDerivWithinAt (s := Set.Ici 0))
        refine ⟨hUt_G, hVd.sub hRd, ?_⟩
        have hVeq_G : V' t = phaseGenerator A ⟨V t, hVt_G⟩ + F' t := by
          rw [hVeq]
          exact congrArg (· + F' t) (linearPMap_apply_congr hS_gen _ hVt_G)
        have hGU : phaseGenerator A ⟨U t, hUt_G⟩ =
            phaseGenerator A ⟨V t, hVt_G⟩ - WithLp.toLp 2 (0, f_ext t) := by
          have hsub := (phaseGenerator A).map_sub ⟨V t, hVt_G⟩ ⟨R_op (f_ext t), hRt_G⟩
          have hinv : phaseGenerator A ⟨R_op (f_ext t), hRt_G⟩ = WithLp.toLp 2 (0, f_ext t) := by
            have heq : (⟨R_op (f_ext t), hRt_G⟩ : (phaseGenerator A).domain) =
                ⟨phaseInv A (WithLp.toLp 2 (0, f_ext t)), phaseInv_mem_domain A _⟩ :=
              Subtype.ext (hR_op (f_ext t))
            rw [heq]
            exact phaseGenerator_phaseInv hA hA_lb hα _
          exact hsub.trans (congrArg (phaseGenerator A ⟨V t, hVt_G⟩ - ·) hinv)
        dsimp only [U']
        rw [hVeq_G, hGU]
        abel
    exact ⟨_, lift_phase_solution hA hA_lb hα hT hφ₀ hf_eq
      (hf_ext_cont.continuousOn) hU_sol⟩
  · let g_ext : ℝ → H := fun t ↦ sqrtApplyOrZero A (f (min T (max 0 t)))
    have hg_ext_cont : Continuous g_ext :=
      hf_sqrt_cont.comp_continuous continuous_clampIcc (clampIcc_mem hT.le)
    let f_ext : ℝ → H := fun t ↦ LinearPMap.posDefInvSqrt A (g_ext t)
    have hf_ext_cont : Continuous f_ext :=
      (LinearPMap.posDefInvSqrt A).continuous.comp hg_ext_cont
    have hf_eq : Set.EqOn f_ext f (Set.Icc 0 T) := fun t ht ↦ by
      dsimp only [f_ext, g_ext]
      rw [clampIcc_eq_self ht, sqrtApplyOrZero_of_mem (hf_dom t ht)]
      exact LinearPMap.posDefInvSqrt_posDefSqrt A ⟨f t, hf_dom t ht⟩
    let F : ℝ → WithLp 2 (H × H) := fun s ↦ WithLp.toLp 2 (0, f_ext s)
    have hF_cont : ContinuousOn F (Set.Ici 0) :=
      ((WithLp.prod_continuous_toLp (p := 2) (α := H) (β := H)).comp
        (continuous_const.prodMk hf_ext_cont)).continuousOn
    have hAF : ∃ g : ℝ → WithLp 2 (H × H), ContinuousOn g (Set.Ici 0) ∧
        ∀ s : ℝ, 0 ≤ s → ∃ hs : F s ∈ S₀.domain,
          S₀.generator ⟨F s, by rw [S₀.generator_domain]; exact hs⟩ = g s := by
      refine ⟨fun s ↦ WithLp.toLp 2 (g_ext s, 0), ?_, fun s _ ↦ ?_⟩
      · exact ((WithLp.prod_continuous_toLp (p := 2) (α := H) (β := H)).comp
          (hg_ext_cont.prodMk continuous_const)).continuousOn
      · have hs_G : F s ∈ (phaseGenerator A).domain := by
          rw [mem_phaseGenerator_domain_iff]
          exact ⟨(LinearPMap.posDefSqrt A).domain.zero_mem,
            LinearPMap.posDefInvSqrt_mem_posDefSqrt_domain A (g_ext s)⟩
        have hs_S : F s ∈ S₀.domain := by
          rw [← S₀.generator_domain, hS_gen]
          exact hs_G
        refine ⟨hs_S, ?_⟩
        calc S₀.generator ⟨F s, by rw [S₀.generator_domain]; exact hs_S⟩
            = phaseGenerator A ⟨F s, hs_G⟩ := linearPMap_apply_congr hS_gen _ hs_G
          _ = WithLp.toLp 2 (g_ext s, 0) := by
              rw [phaseGenerator_apply]
              have h1 : LinearPMap.posDefSqrt A
                  ⟨(F s).snd, hs_G.2⟩ = g_ext s := by
                have heq : (⟨(F s).snd, hs_G.2⟩ : (LinearPMap.posDefSqrt A).domain) =
                    ⟨LinearPMap.posDefInvSqrt A (g_ext s),
                      LinearPMap.posDefInvSqrt_mem_posDefSqrt_domain A (g_ext s)⟩ :=
                  Subtype.ext rfl
                rw [heq]
                exact LinearPMap.posDefSqrt_posDefInvSqrt hA hA_lb hα (g_ext s)
              have h2 : -LinearPMap.posDefSqrt A ⟨(F s).fst, hs_G.1⟩ = 0 := by
                have heq : (⟨(F s).fst, hs_G.1⟩ : (LinearPMap.posDefSqrt A).domain) = 0 :=
                  Subtype.ext rfl
                rw [heq, (LinearPMap.posDefSqrt A).map_zero, neg_zero]
              apply (WithLp.equiv 2 (H × H)).injective
              ext
              · exact h1
              · exact h2
    have hU_S := S₀.isInhomogeneousClassicalSolution_duhamel hU₀_S hF_cont hAF
    have hU_G : TauCeti.Semigroups.IsInhomogeneousClassicalSolution (phaseGenerator A)
        F U₀ (S₀.duhamel F U₀) := by
      rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hU_S ⊢
      rcases hU_S with ⟨h0, U', hU'_cont, hpt⟩
      refine ⟨h0, U', hU'_cont, fun t ht ↦ ?_⟩
      obtain ⟨hS_dom, hUd, hUeq⟩ := hpt t ht
      have hG_dom : S₀.duhamel F U₀ t ∈ (phaseGenerator A).domain := by
        rw [← hS_gen]
        exact hS_dom
      refine ⟨hG_dom, hUd, ?_⟩
      rw [hUeq]
      exact congrArg (· + F t) (linearPMap_apply_congr hS_gen _ hG_dom)
    exact ⟨_, lift_phase_solution hA hA_lb hα hT hφ₀ hf_eq
      (hf_ext_cont.continuousOn) hU_G⟩

/-- Combined well-posedness result of Remark 2.1 (`arXiv:2202.12381v1`): existence of a classical
solution `u` on `[0, T]` with `u'(t) ∈ D(A^{1/2})` and `A^{1/2} u'(t)` continuous on `[0, T]`,
together with uniqueness on `[0, T]`. -/
theorem remark_two_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    {T : ℝ} (hT : 0 < T) {φ₀ φ₁ : H}
    (hφ₀ : φ₀ ∈ A.domain) (hφ₁ : φ₁ ∈ (LinearPMap.posDefSqrt A).domain)
    {f : ℝ → H}
    (hf : (∃ f' : ℝ → H, ContinuousOn f' (Set.Icc 0 T) ∧
            ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (f' t) (Set.Icc 0 T) t) ∨
          ((∀ t ∈ Set.Icc 0 T, f t ∈ (LinearPMap.posDefSqrt A).domain) ∧
            ContinuousOn (fun t ↦ sqrtApplyOrZero A (f t)) (Set.Icc 0 T))) :
    ∃ u : ℝ → H,
      IsClassicalHyperbolicSolution A 0 f φ₀ φ₁ T u ∧
      (∀ t ∈ Set.Icc 0 T, solDeriv T u t ∈ (LinearPMap.posDefSqrt A).domain) ∧
      ContinuousOn (fun t ↦ sqrtApplyOrZero A (solDeriv T u t)) (Set.Icc 0 T) ∧
      ∀ v : ℝ → H, IsClassicalHyperbolicSolution A 0 f φ₀ φ₁ T v →
        Set.EqOn v u (Set.Icc 0 T) := by
  obtain ⟨u, hu_sol, hu_dom, hu_cont⟩ :=
    linearCauchy_exists hA hA_lb hα hT hφ₀ hφ₁ hf
  exact ⟨u, hu_sol, hu_dom, hu_cont,
    fun v hv_sol ↦ linearCauchy_unique hA hA_lb hα hT hv_sol hu_sol⟩

end Papers.arxiv_2202_12381
