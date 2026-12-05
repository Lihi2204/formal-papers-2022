/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "Spectral
   actions for q-particles and their asymptotics", arXiv:2210.06395,
   https://arxiv.org/abs/2210.06395, DOI: https://doi.org/10.1088/1751-8121/ac93ce. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.BorelCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2210_06395.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.MatrixElement

/-!
# Grand Partition Function and `[CF]` Propositions 3 & 4 for `arXiv:2210.06395`

Section 2 of Ciolli and Fidaleo (*"Spectral actions for $q$-particles and their asymptotics"*,
`arXiv:2210.06395`):

* Unbounded Borel eigenbasis bridge connecting `TauCeti.ProjValMeasure.borelCalculus` and
  `diagUnboundedOp`.
* Grand partition function `Z_q(β, z)` (`\eqref{occq3}`), trace-class characterization of
  `\ln(I - z q e^{-\beta H})`, level-derivative theorem (`[CF, Prop. 3]`), and pointwise +
  uniform `q → 0` convergence (`[CF, Prop. 4]`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set Topology
open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2210_06395

/-! ### 1. Unbounded Borel Functional Calculus on an Eigenbasis -/

section EigenbasisBorel

variable {κ ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

omit [CompleteSpace ℋ] in
private lemma clm_eq_of_hilbertBasis (b : HilbertBasis κ ℂ ℋ) {T₁ T₂ : ℋ →L[ℂ] ℋ}
    (h : ∀ k : κ, T₁ (b k) = T₂ (b k)) : T₁ = T₂ := by
  ext x
  have hx := b.hasSum_repr x
  have h1 := T₁.hasSum hx
  have h2 := T₂.hasSum hx
  have heq : (fun k : κ ↦ T₁ (b.repr x k • b k)) = fun k : κ ↦ T₂ (b.repr x k • b k) := by
    ext k
    rw [map_smul, map_smul, h k]
  rw [heq] at h1
  exact h1.unique h2

private lemma diag_eigenbasisPVM (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ) (k : κ) :
    (TauCeti.ProjValMeasure.eigenbasisPVM b lam).diag (b k) = Measure.dirac (lam k) := by
  classical
  rw [TauCeti.ProjValMeasure.eigenbasisPVM_diag]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.sum_apply _ hs]
  have hsingle : ∀ i : κ, i ≠ k →
      ((‖⟪b i, b k⟫_ℂ‖ₑ ^ 2) • Measure.dirac (lam i)) s = 0 := fun i hik ↦ by
    simp [b.orthonormal.2 hik]
  rw [tsum_eq_single k hsingle, smul_apply, smul_eq_mul, inner_self_eq_norm_sq_to_K,
    b.orthonormal.1 k]
  simp

theorem realSpectralPVM_borelCalculus_eigenbasis (A : ℋ →ₗ.[ℂ] ℋ) (hA : IsSelfAdjoint A)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (φ : ℝ → ℂ) (hφ : Measurable φ) (k : κ) :
    ∃ hk : b k ∈ ((A.realSpectralPVM hA).borelCalculus φ hφ).domain,
      ((A.realSpectralPVM hA).borelCalculus φ hφ) ⟨b k, hk⟩ = φ (lam k) • b k := by
  rw [LinearPMap.realSpectralPVM_eq_eigenbasisPVM hA b hb]
  set P := TauCeti.ProjValMeasure.eigenbasisPVM b lam
  have hdiag : P.diag (b k) = Measure.dirac (lam k) := diag_eigenbasisPVM b lam k
  have hk : b k ∈ (P.borelCalculus φ hφ).domain := by
    rw [TauCeti.ProjValMeasure.mem_borelCalculus_domain_iff, hdiag]
    exact integrable_dirac (f := fun t ↦ ‖φ t‖ ^ 2) (a := lam k) eNorm_lt_top
  refine ⟨hk, ?_⟩
  set v : ℋ := P.borelCalculus φ hφ ⟨b k, hk⟩
  have hnorm : ‖v‖ ^ 2 = ‖φ (lam k)‖ ^ 2 := by
    rw [TauCeti.ProjValMeasure.norm_sq_borelCalculus_apply P hφ ⟨b k, hk⟩, hdiag,
      integral_dirac' (fun t ↦ ‖φ t‖ ^ 2) (lam k) (hφ.norm.pow_const 2).stronglyMeasurable]
  have hinner : ⟪b k, v⟫_ℂ = φ (lam k) := by
    rw [TauCeti.ProjValMeasure.inner_borelCalculus_eq_integral P hφ (b k) ⟨b k, hk⟩,
      TauCeti.ProjValMeasure.integral_polarizedComplexMeasure_self P φ (b k), hdiag,
      integral_dirac' φ (lam k) hφ.stronglyMeasurable]
  have hdiff : ‖v - φ (lam k) • b k‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, RCLike.re_to_complex, hnorm, norm_smul, b.orthonormal.1 k, mul_one,
      inner_smul_right, ← inner_conj_symm v (b k), hinner, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

theorem eq_diagUnboundedOp_of_hilbertBasis (A : ℋ →ₗ.[ℂ] ℋ) (hA : IsSelfAdjoint A)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    A = diagUnboundedOp b lam := by
  have h1 := LinearPMap.realSpectralPVM_borelCalculus_ofReal_eq_self hA
  have h2 := LinearPMap.realSpectralPVM_eq_eigenbasisPVM hA b hb
  have hD := isSelfAdjoint_diagUnboundedOp b lam
  have h3 := LinearPMap.realSpectralPVM_borelCalculus_ofReal_eq_self hD
  have h4 := LinearPMap.realSpectralPVM_eq_eigenbasisPVM hD b
    (fun k ↦ ⟨diagUnboundedOp_basis_mem_domain b lam k, diagUnboundedOp_apply_basis b lam k⟩)
  rw [← h1, h2, ← h4, h3]

theorem borelCalculus_real_eq_diagUnboundedOp (A : ℋ →ₗ.[ℂ] ℋ) (hA : IsSelfAdjoint A)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (ψ : ℝ → ℝ) (hψ : Measurable ψ) :
    (A.realSpectralPVM hA).borelCalculus (fun s : ℝ ↦ (ψ s : ℂ))
      (Complex.continuous_ofReal.measurable.comp hψ) =
      diagUnboundedOp b (fun k ↦ ψ (lam k)) := by
  refine eq_diagUnboundedOp_of_hilbertBasis _
    (TauCeti.ProjValMeasure.isSelfAdjoint_borelCalculus_of_im_eq_zero _ _ fun _ ↦ rfl) b
    (fun k ↦ ?_)
  simpa using realSpectralPVM_borelCalculus_eigenbasis A hA b hb (fun s : ℝ ↦ (ψ s : ℂ))
    (Complex.continuous_ofReal.measurable.comp hψ) k

theorem isNonnegative_borelCalculus_real_of_nonneg (A : ℋ →ₗ.[ℂ] ℋ) (hA : IsSelfAdjoint A)
    (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hψ_nn : ∀ s : ℝ, 0 ≤ ψ s) :
    ((A.realSpectralPVM hA).borelCalculus (fun s : ℝ ↦ (ψ s : ℂ))
      (Complex.continuous_ofReal.measurable.comp hψ)).IsNonnegative := by
  intro x
  have hsq : Integrable (fun t : ℝ ↦ ψ t ^ 2) ((A.realSpectralPVM hA).diag (x : ℋ)) := by
    have hmem := (TauCeti.ProjValMeasure.mem_borelCalculus_domain_iff _ _ _).mp x.2
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hmem
  have hint : Integrable ψ ((A.realSpectralPVM hA).diag (x : ℋ)) := by
    have : IsFiniteMeasure ((A.realSpectralPVM hA).diag (x : ℋ)) :=
      (A.realSpectralPVM hA).diag_finite (x : ℋ)
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hsq)
      hψ.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hψ_nn t), Pi.add_apply]
    nlinarith [sq_nonneg (ψ t - 1 / 2)]
  rw [zero_mul, RCLike.re_to_complex,
    TauCeti.ProjValMeasure.inner_borelCalculus_eq_integral _ _ (x : ℋ) x,
    TauCeti.ProjValMeasure.integral_polarizedComplexMeasure_self]
  have hcoe :
      (∫ t : ℝ, (ψ t : ℂ) ∂(A.realSpectralPVM hA).diag (x : ℋ)) =
        ((∫ t : ℝ, ψ t ∂(A.realSpectralPVM hA).diag (x : ℋ) : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint
  rw [hcoe, Complex.ofReal_re]
  exact integral_nonneg hψ_nn

omit [CompleteSpace ℋ] in
theorem tendsto_abs_cofinite_of_hasCompactResolvent {A : ℋ →ₗ.[ℂ] ℋ}
    (hc : A.HasCompactResolvent) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    Tendsto (fun k : κ ↦ |lam k|) cofinite atTop := by
  rw [Filter.tendsto_atTop]
  intro C
  rw [Filter.eventually_cofinite]
  have hnorth := hc.northcott_norm_of_orthonormal b.orthonormal hb
  refine (hnorth.finite_le C).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le, Complex.norm_real, Real.norm_eq_abs] at hk ⊢
  exact hk.le

omit [CompleteSpace ℋ] in
private lemma finite_fiber {A : ℋ →ₗ.[ℂ] ℋ} (hc : A.HasCompactResolvent)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : ℂ) • b k) (ε : ℝ) :
    {k : κ | lam k = ε}.Finite := by
  have hnorth := hc.northcott_norm_of_orthonormal b.orthonormal hb
  refine (hnorth.finite_le |ε|).subset fun k hk ↦ ?_
  change ‖(lam k : ℂ)‖ ≤ |ε|
  rw [hk, Complex.norm_real, Real.norm_eq_abs]

end EigenbasisBorel

/-! ### 2. Grand Partition Function `\eqref{occq3}` and Propositions 3 & 4 (`[CF]`) -/

section GrandPartitionFunction

variable {κ ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

theorem bounded_indicator_Ici_of_ge (φ : ℝ → ℝ) (E₀ : ℝ)
    (hφ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |φ t| ≤ M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |(Set.Ici E₀).indicator φ t| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hφ
  refine ⟨M, hM0, fun t ↦ ?_⟩
  by_cases ht : E₀ ≤ t
  · rw [Set.indicator_of_mem ht]; exact hM t ht
  · rw [Set.indicator_of_notMem ht, abs_zero]; exact hM0

private lemma lowerBoundedExpNeg_bdd {β : ℝ} (hβ : 0 ≤ β) (E₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |Real.exp (-β * t)| ≤ M :=
  ⟨Real.exp (-β * E₀), (Real.exp_pos _).le, fun t ht ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith)⟩

private lemma measurable_exp_neg_mul (β : ℝ) :
    Measurable (fun t : ℝ ↦ Real.exp (-β * t)) :=
  Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)

/-- Functional calculus operator $e^{-\beta H}$ cut off below spectral lower bound $E_0$. -/
def lowerBoundedExpNegOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) {β : ℝ} (hβ : 0 ≤ β)
    (E₀ : ℝ) : ℋ →L[ℂ] ℋ :=
  realBorelOp H hH ((Set.Ici E₀).indicator fun t ↦ Real.exp (-β * t))
    ((measurable_exp_neg_mul β).indicator measurableSet_Ici)
    (bounded_indicator_Ici_of_ge _ E₀ (lowerBoundedExpNeg_bdd hβ E₀))

theorem lowerBoundedExpNegOp_eigenbasis (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {β : ℝ} (hβ : 0 ≤ β) {E₀ : ℝ} (hE : ∀ k, E₀ ≤ lam k) (k : κ) :
    lowerBoundedExpNegOp H hH hβ E₀ (b k) = (Real.exp (-β * lam k) : ℂ) • b k := by
  rw [lowerBoundedExpNegOp, realBorelOp_eigenbasis H hH b hb, Set.indicator_of_mem (hE k)]

theorem abs_log_one_sub_mul_exp_le {q β E₀ z : ℝ} (hβ : 0 ≤ β)
    (hz : IsAdmissibleActivity q β E₀ z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ≥ E₀,
      |Real.log (1 - z * q * Real.exp (-β * ε))| ≤ C * Real.exp (-β * ε) := by
  rcases le_or_gt q 0 with hq | hq
  · refine ⟨z * (-q), mul_nonneg hz.pos.le (neg_nonneg.mpr hq), fun ε _ ↦ ?_⟩
    set v : ℝ := -(z * q * Real.exp (-β * ε))
    have hv0 : 0 ≤ v :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hz.pos.le hq) (Real.exp_pos _).le)
    have hsub : 1 - z * q * Real.exp (-β * ε) = 1 + v := by simp only [v]; ring
    rw [hsub, abs_of_nonneg (Real.log_nonneg (by linarith))]
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + v)
    refine hlog.trans_eq ?_
    simp only [v]
    ring
  · set u₀ : ℝ := z * q * Real.exp (-β * E₀)
    have hden0 : 0 < 1 - u₀ := hz.one_sub_mul_exp_pos hβ le_rfl
    refine ⟨z * q / (1 - u₀), div_nonneg (mul_nonneg hz.pos.le hq.le) hden0.le, fun ε hε ↦ ?_⟩
    set u : ℝ := z * q * Real.exp (-β * ε)
    have hu_pos : 0 < u := mul_pos (mul_pos hz.pos hq) (Real.exp_pos _)
    have hu_le : u ≤ u₀ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (mul_pos hz.pos hq).le
    have h1u : 0 < 1 - u := by linarith
    have hneg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u.le (by linarith)
    rw [abs_of_nonpos hneg, ← Real.log_inv]
    have hlog : Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    have hid : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
    have hdiv : u / (1 - u) ≤ u / (1 - u₀) :=
      div_le_div_of_nonneg_left hu_pos.le hden0 (by linarith)
    exact (hlog.trans_eq hid).trans (hdiv.trans_eq (by simp only [u]; ring))

private lemma logOneSubExp_bdd {q β E₀ z : ℝ} (hβ : 0 ≤ β)
    (hz : IsAdmissibleActivity q β E₀ z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ E₀, |Real.log (1 - z * q * Real.exp (-β * t))| ≤ M := by
  obtain ⟨C, hC0, hC⟩ := abs_log_one_sub_mul_exp_le hβ hz
  refine ⟨C * Real.exp (-β * E₀), mul_nonneg hC0 (Real.exp_pos _).le, fun t ht ↦ ?_⟩
  exact (hC t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC0)

private lemma measurable_log_one_sub_exp (q β z : ℝ) :
    Measurable (fun t : ℝ ↦ Real.log (1 - z * q * Real.exp (-β * t))) :=
  Real.measurable_log.comp
    (measurable_const.sub (measurable_const.mul (measurable_exp_neg_mul β)))

/-- Functional calculus operator $\ln(I - z q e^{-\beta H})$ on `Set.Ici E₀`. -/
def logOneSubExpOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β E₀ z : ℝ)
    (hβ : 0 ≤ β) (hz : IsAdmissibleActivity q β E₀ z) : ℋ →L[ℂ] ℋ :=
  realBorelOp H hH
    ((Set.Ici E₀).indicator fun t ↦ Real.log (1 - z * q * Real.exp (-β * t)))
    ((measurable_log_one_sub_exp q β z).indicator measurableSet_Ici)
    (bounded_indicator_Ici_of_ge _ E₀ (logOneSubExp_bdd hβ hz))

theorem logOneSubExpOp_eigenbasis (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (q β E₀ z : ℝ) (hβ : 0 ≤ β) (hz : IsAdmissibleActivity q β E₀ z)
    (hE : ∀ k, E₀ ≤ lam k) (k : κ) :
    logOneSubExpOp H hH q β E₀ z hβ hz (b k) =
      (Real.log (1 - z * q * Real.exp (-β * lam k)) : ℂ) • b k := by
  rw [logOneSubExpOp, realBorelOp_eigenbasis H hH b hb, Set.indicator_of_mem (hE k)]

/-- Grand partition function $Z_q(\beta, z)$ (`\eqref{occq3}`) relative to spectral lower
bound $E_0$. -/
def grandPartitionFunction (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β E₀ z : ℝ)
    (hβ : 0 ≤ β) (hz : IsAdmissibleActivity q β E₀ z) : ℝ :=
  if q = 0 then
    Real.exp (z * (lowerBoundedExpNegOp H hH hβ E₀).operatorTrace.re)
  else
    Real.exp (-(1 / q) * (logOneSubExpOp H hH q β E₀ z hβ hz).operatorTrace.re)

theorem grandPartitionFunction_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β E₀ z : ℝ)
    (hβ : 0 ≤ β) (hz : IsAdmissibleActivity q β E₀ z) :
    grandPartitionFunction H hH q β E₀ z hβ hz =
      if q = 0 then
        Real.exp (z * (lowerBoundedExpNegOp H hH hβ E₀).operatorTrace.re)
      else
        Real.exp (-(1 / q) * (logOneSubExpOp H hH q β E₀ z hβ hz).operatorTrace.re) := (rfl)

theorem grandPartitionFunction_pos (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (q β E₀ z : ℝ)
    (hβ : 0 ≤ β) (hz : IsAdmissibleActivity q β E₀ z) :
    0 < grandPartitionFunction H hH q β E₀ z hβ hz := by
  rw [grandPartitionFunction_def]
  split_ifs <;> exact Real.exp_pos _

theorem lowerBoundedExpNegOp_eq_expNegOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ]
    {β : ℝ} (hβ : 0 ≤ β) {E₀ : ℝ} (hE₀ : E₀ ≤ minEigenvalue H hH hc hnn) :
    lowerBoundedExpNegOp H hH hβ E₀ = expNegOp H hH hβ := by
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  refine clm_eq_of_hilbertBasis b fun k ↦ ?_
  rw [lowerBoundedExpNegOp_eigenbasis H hH b hb hβ (fun j ↦ hE₀.trans
      (minEigenvalue_le_of_hilbertBasis hH hc hnn b hb j)) k,
    expNegOp_eigenbasis H hH hnn b hb hβ k]

theorem grandPartitionFunction_zero_eq_exp_mul_partitionFunction (H : ℋ →ₗ.[ℂ] ℋ)
    (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ]
    {β E₀ z : ℝ} (hβ : 0 ≤ β) (hz : IsAdmissibleActivity 0 β E₀ z)
    (hE₀ : E₀ ≤ minEigenvalue H hH hc hnn) :
    grandPartitionFunction H hH 0 β E₀ z hβ hz =
      Real.exp (z * partitionFunction H hH hβ) := by
  rw [grandPartitionFunction_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    lowerBoundedExpNegOp_eq_expNegOp H hH hc hnn hβ hE₀, partitionFunction_def]

theorem grandPartitionFunction_congr_energy (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ]
    (q β E₀ E₁ z : ℝ) (hβ : 0 ≤ β) (hz₀ : IsAdmissibleActivity q β E₀ z)
    (hz₁ : IsAdmissibleActivity q β E₁ z) (hE₀ : E₀ ≤ minEigenvalue H hH hc hnn)
    (hE₁ : E₁ ≤ minEigenvalue H hH hc hnn) :
    grandPartitionFunction H hH q β E₀ z hβ hz₀ =
      grandPartitionFunction H hH q β E₁ z hβ hz₁ := by
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hlam₀ : ∀ k, E₀ ≤ lam k := fun k ↦
    hE₀.trans (minEigenvalue_le_of_hilbertBasis hH hc hnn b hb k)
  have hlam₁ : ∀ k, E₁ ≤ lam k := fun k ↦
    hE₁.trans (minEigenvalue_le_of_hilbertBasis hH hc hnn b hb k)
  rw [grandPartitionFunction_def, grandPartitionFunction_def]
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte]
    have heq : lowerBoundedExpNegOp H hH hβ E₀ = lowerBoundedExpNegOp H hH hβ E₁ :=
      clm_eq_of_hilbertBasis b fun k ↦ by
        rw [lowerBoundedExpNegOp_eigenbasis H hH b hb hβ hlam₀ k,
          lowerBoundedExpNegOp_eigenbasis H hH b hb hβ hlam₁ k]
    rw [heq]
  · simp only [hq, ↓reduceIte]
    have heq : logOneSubExpOp H hH q β E₀ z hβ hz₀ = logOneSubExpOp H hH q β E₁ z hβ hz₁ :=
      clm_eq_of_hilbertBasis b fun k ↦ by
        rw [logOneSubExpOp_eigenbasis H hH b hb q β E₀ z hβ hz₀ hlam₀ k,
          logOneSubExpOp_eigenbasis H hH b hb q β E₁ z hβ hz₁ hlam₁ k]
    rw [heq]

theorem isTraceClass_logOneSubExpOp_of_hilbertBasis (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (q β E₀ z : ℝ) (hβ : 0 ≤ β) (hz : IsAdmissibleActivity q β E₀ z)
    (hE : ∀ k, E₀ ≤ lam k) (hs : Summable fun k : κ ↦ Real.exp (-β * lam k)) :
    IsTraceClass (logOneSubExpOp H hH q β E₀ z hβ hz) := by
  obtain ⟨C, _, hC⟩ := abs_log_one_sub_mul_exp_le hβ hz
  refine isTraceClass_of_hilbertBasis_diagonal b ?_
    (fun k ↦ logOneSubExpOp_eigenbasis H hH b hb q β E₀ z hβ hz hE k)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hs.mul_left C)
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hC (lam k) (hE k)

theorem isTraceClass_logOneSubExpOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative) [Nontrivial ℋ]
    (q β z : ℝ) (hβ : 0 ≤ β) (hexp : IsExpTraceClassAt H hH hβ)
    (hz : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z) :
    IsTraceClass (logOneSubExpOp H hH q β (minEigenvalue H hH hc hnn) z hβ hz) := by
  rw [isExpTraceClassAt_def] at hexp
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hs_c := summable_of_hilbertBasis_diagonal_isTraceClass hexp b
    (fun k ↦ expNegOp_eigenbasis H hH hnn b hb hβ k)
  have hs : Summable fun k : κ ↦ Real.exp (-β * lam k) :=
    hs_c.congr fun k ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact isTraceClass_logOneSubExpOp_of_hilbertBasis H hH b hb q β
    (minEigenvalue H hH hc hnn) z hβ hz
    (fun k ↦ minEigenvalue_le_of_hilbertBasis hH hc hnn b hb k) hs

theorem grandPartitionFunction_eq_exp_tsum_of_hilbertBasis (H : ℋ →ₗ.[ℂ] ℋ)
    (hH : IsSelfAdjoint H) (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hb : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (q β E₀ z : ℝ) (hβ : 0 ≤ β) (hz : IsAdmissibleActivity q β E₀ z)
    (hE : ∀ k, E₀ ≤ lam k) (hs : Summable fun k : κ ↦ Real.exp (-β * lam k)) :
    grandPartitionFunction H hH q β E₀ z hβ hz =
      if q = 0 then
        Real.exp (z * ∑' k : κ, Real.exp (-β * lam k))
      else
        Real.exp (-(1 / q) * ∑' k : κ, Real.log (1 - z * q * Real.exp (-β * lam k))) := by
  rw [grandPartitionFunction_def]
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte]
    have htr := operatorTrace_of_hilbertBasis_diagonal b
      (hs.congr fun k ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
      (fun k ↦ lowerBoundedExpNegOp_eigenbasis H hH b hb hβ hE k)
    rw [htr, ← Complex.ofReal_tsum, Complex.ofReal_re]
  · simp only [hq, ↓reduceIte]
    obtain ⟨C, _, hC⟩ := abs_log_one_sub_mul_exp_le hβ hz
    have hsum_log : Summable fun k : κ ↦ ‖(Real.log (1 - z * q * Real.exp (-β * lam k)) : ℂ)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hC (lam k) (hE k))
        (hs.mul_left C)
    have htr := operatorTrace_of_hilbertBasis_diagonal b hsum_log
      (fun k ↦ logOneSubExpOp_eigenbasis H hH b hb q β E₀ z hβ hz hE k)
    rw [htr, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Level-perturbed operator obtained by shifting a single energy eigenvalue `ε₀` to `t` while
preserving all other spectral eigenspaces. -/
def levelPerturbedOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε₀ t : ℝ) : ℋ →ₗ.[ℂ] ℋ :=
  (H.realSpectralPVM hH).borelCalculus
    (fun s : ℝ ↦ ((s + ({ε₀} : Set ℝ).indicator (fun _ ↦ t - ε₀) s : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp
      (measurable_id.add (measurable_const.indicator (measurableSet_singleton ε₀))))

private lemma levelShiftFn_eq_ite (ε₀ t s : ℝ) :
    s + ({ε₀} : Set ℝ).indicator (fun _ ↦ t - ε₀) s = if s = ε₀ then t else s := by
  by_cases hs : s = ε₀
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), Set.indicator_of_mem (by simp [hs]), hs]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), Set.indicator_of_notMem (by simp [hs]),
      add_zero]

theorem isSelfAdjoint_levelPerturbedOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε₀ t : ℝ) :
    IsSelfAdjoint (levelPerturbedOp H hH ε₀ t) :=
  TauCeti.ProjValMeasure.isSelfAdjoint_borelCalculus_of_im_eq_zero _ _ fun _ ↦ rfl

theorem levelPerturbedOp_self (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε₀ : ℝ) :
    levelPerturbedOp H hH ε₀ ε₀ = H := by
  rw [levelPerturbedOp]
  convert LinearPMap.realSpectralPVM_borelCalculus_ofReal_eq_self hH using 1
  congr 1; funext s; simp [sub_self]

theorem hasCompactResolvent_levelPerturbedOp (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H)
    (hc : H.HasCompactResolvent) (ε₀ t : ℝ) :
    (levelPerturbedOp H hH ε₀ t).HasCompactResolvent := by
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hdiag : levelPerturbedOp H hH ε₀ t =
      diagUnboundedOp b (fun k ↦ if lam k = ε₀ then t else lam k) := by
    refine eq_diagUnboundedOp_of_hilbertBasis _ (isSelfAdjoint_levelPerturbedOp H hH ε₀ t) b
      fun k ↦ ?_
    obtain ⟨hk, hbk⟩ := realSpectralPVM_borelCalculus_eigenbasis H hH b hb _ _ k
    change ∃ hk' : b k ∈ (levelPerturbedOp H hH ε₀ t).domain,
      levelPerturbedOp H hH ε₀ t ⟨b k, hk'⟩ = ((if lam k = ε₀ then t else lam k : ℝ) : ℂ) • b k
    refine ⟨hk, ?_⟩
    change ((H.realSpectralPVM hH).borelCalculus _ _ ⟨b k, hk⟩) = _
    rw [hbk, levelShiftFn_eq_ite]
  rw [hdiag]
  refine hasCompactResolvent_diagUnboundedOp b ?_
  have hlam := tendsto_abs_cofinite_of_hasCompactResolvent hc b hb
  rw [Filter.tendsto_atTop]
  intro C
  filter_upwards [(Filter.tendsto_atTop.mp hlam) (C + |ε₀| + |t|)] with k hk
  by_cases hkeq : lam k = ε₀
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkeq h)]; rw [hkeq] at hk
    linarith [abs_nonneg t, abs_nonneg ε₀]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkeq)]
    linarith [abs_nonneg t, abs_nonneg ε₀]

private lemma exists_energy_margin {q β E ε₀ z : ℝ} (hE : E ≤ ε₀)
    (hz : IsAdmissibleActivity q β E z) :
    ∃ E₀ < ε₀, E₀ ≤ E ∧ IsAdmissibleActivity q β E₀ z := by
  rcases le_or_gt q 0 with hq | hq
  · exact ⟨E - 1, by linarith, by linarith,
      (isAdmissibleActivity_def q β (E - 1) z).mpr ⟨hz.pos, fun h ↦ absurd h hq.not_gt⟩⟩
  · have hlt : z * q < Real.exp (β * E) := hz.mul_lt_exp hq
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (β * x)) E :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont
      (Real.exp (β * E) - z * q) (sub_pos.mpr hlt)
    refine ⟨E - δ / 2, by linarith, by linarith,
      (isAdmissibleActivity_def q β (E - δ / 2) z).mpr ⟨hz.pos, fun _ ↦ ?_⟩⟩
    have hdist : dist (E - δ / 2) E < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith
    have hbd := hδ_lt hdist
    rw [Real.dist_eq, abs_lt] at hbd
    exact (lt_div_iff₀ hq).mpr (by linarith)

private lemma tsum_update_finset_eq {κ : Type*} (s₀ : Finset κ) (a : ℝ) {g₀ : κ → ℝ}
    (hg₀ : Summable g₀) (g : κ → ℝ) (hs_in : ∀ k ∈ s₀, g k = a)
    (hs_out : ∀ k ∉ s₀, g k = g₀ k) :
    (∑' k : κ, g k) = (s₀.card : ℝ) * a + ((∑' k : κ, g₀ k) - ∑ k ∈ s₀, g₀ k) := by
  have hdiff : Summable (fun k : κ ↦ g k - g₀ k) :=
    summable_of_ne_finset_zero (s := s₀) fun k hk ↦ by rw [hs_out k hk, sub_self]
  have hts : (∑' k : κ, (g k - g₀ k)) = (s₀.card : ℝ) * a - ∑ k ∈ s₀, g₀ k := by
    rw [tsum_eq_sum (s := s₀) fun k hk ↦ by rw [hs_out k hk, sub_self],
      Finset.sum_sub_distrib, Finset.sum_congr rfl fun k hk ↦ hs_in k hk,
      Finset.sum_const, nsmul_eq_mul]
  have hadd := hdiff.tsum_add hg₀
  have hfun : (fun k : κ ↦ (g k - g₀ k) + g₀ k) = g := funext fun k ↦ sub_add_cancel _ _
  rw [hfun] at hadd
  linarith

/-- Proposition 3 of `[CF]` (`\cite{CF}`, Prop. 3): for each fixed spectral level `ε₀ ∈ σ(H)`
with degeneracy `g(ε₀)`, `-(1/β) ∂(ln Z_q)/∂ε |_{ε = ε₀} = n_q(ε₀)`. -/
theorem hasDerivAt_neg_div_log_grandPartitionFunction
    (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative)
    [Nontrivial ℋ] (hexp : IsExpTraceClass H hH) {q β ε₀ z : ℝ} (hβ : 0 < β)
    (hε₀ : (ε₀ : ℂ) ∈ H.spectrum)
    (hz : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z) :
    ∃ E₀ < ε₀, E₀ ≤ minEigenvalue H hH hc hnn ∧ ∃ hz₀ : IsAdmissibleActivity q β E₀ z,
      HasDerivAt
        (fun t : ℝ ↦ -(1 / β) * Real.log
          (grandPartitionFunction (levelPerturbedOp H hH ε₀ t)
            (isSelfAdjoint_levelPerturbedOp H hH ε₀ t) q β E₀ z hβ.le hz₀))
        (totalOccupation (eigenMultiplicity H hH) q β z ε₀) ε₀ := by
  obtain ⟨E₀, hE₀_lt, hE₀_min, hz₀⟩ :=
    exists_energy_margin (minEigenvalue_le hH hc hnn hε₀) hz
  refine ⟨E₀, hE₀_lt, hE₀_min, hz₀, ?_⟩
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hfin := finite_fiber hc b hb ε₀
  let s₀ : Finset κ := hfin.toFinset
  have hcard_eq : (s₀.card : ℝ) = (eigenMultiplicity H hH ε₀ : ℝ) := by
    rw [eigenMultiplicity_eq_ncard_of_hilbertBasis hH hc b hb ε₀,
      Set.ncard_eq_toFinset_card {k : κ | lam k = ε₀} hfin]
  have hs_exp : Summable fun k : κ ↦ Real.exp (-β * lam k) := by
    rw [isExpTraceClass_def] at hexp
    have hexp_at := hexp β hβ
    rw [isExpTraceClassAt_def] at hexp_at
    have hs_c := summable_of_hilbertBasis_diagonal_isTraceClass hexp_at b
      (fun k ↦ expNegOp_eigenbasis H hH hnn b hb hβ.le k)
    exact hs_c.congr fun k ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hb_t (t : ℝ) (k : κ) : ∃ hk : b k ∈ (levelPerturbedOp H hH ε₀ t).domain,
      levelPerturbedOp H hH ε₀ t ⟨b k, hk⟩ =
        ((if lam k = ε₀ then t else lam k : ℝ) : ℂ) • b k := by
    obtain ⟨hk, hbk⟩ := realSpectralPVM_borelCalculus_eigenbasis H hH b hb _ _ k
    change ∃ hk' : b k ∈ (levelPerturbedOp H hH ε₀ t).domain,
      levelPerturbedOp H hH ε₀ t ⟨b k, hk'⟩ = _
    refine ⟨hk, ?_⟩
    change ((H.realSpectralPVM hH).borelCalculus _ _ ⟨b k, hk⟩) = _
    rw [hbk, levelShiftFn_eq_ite]
  have hs_exp_t (t : ℝ) : Summable fun k : κ ↦
      Real.exp (-β * (if lam k = ε₀ then t else lam k)) := by
    have hdiff : Summable fun k : κ ↦
        Real.exp (-β * (if lam k = ε₀ then t else lam k)) - Real.exp (-β * lam k) :=
      summable_of_ne_finset_zero (s := s₀) fun k hk ↦ by
        have hne : lam k ≠ ε₀ := fun h ↦ hk (hfin.mem_toFinset.mpr h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_self]
    simpa using hdiff.add hs_exp
  have hlam_ge (t : ℝ) (ht : E₀ < t) (k : κ) : E₀ ≤ if lam k = ε₀ then t else lam k := by
    by_cases hkeq : lam k = ε₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkeq h)]; exact ht.le
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkeq)]
      exact hE₀_min.trans (minEigenvalue_le_of_hilbertBasis hH hc hnn b hb k)
  by_cases hq : q = 0
  · subst hq
    set C₀ : ℝ := (∑' k : κ, Real.exp (-β * lam k)) - ∑ k ∈ s₀, Real.exp (-β * lam k)
    have h_ev : (fun t : ℝ ↦ -(1 / β) * Real.log
        (grandPartitionFunction (levelPerturbedOp H hH ε₀ t)
          (isSelfAdjoint_levelPerturbedOp H hH ε₀ t) 0 β E₀ z hβ.le hz₀)) =ᶠ[𝓝 ε₀]
        fun t : ℝ ↦ -(1 / β) * (z * ((s₀.card : ℝ) * Real.exp (-β * t) + C₀)) := by
      filter_upwards [Ioi_mem_nhds hE₀_lt] with t ht
      rw [grandPartitionFunction_eq_exp_tsum_of_hilbertBasis _ _ b (hb_t t) 0 β E₀ z hβ.le hz₀
        (hlam_ge t ht) (hs_exp_t t), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Real.log_exp]
      congr 2
      exact tsum_update_finset_eq s₀ (Real.exp (-β * t)) hs_exp _
        (fun k hk ↦ by
          have hkeq : lam k = ε₀ := hfin.mem_toFinset.mp hk
          simp only [hkeq, ↓reduceIte])
        (fun k hk ↦ by
          have hne : lam k ≠ ε₀ := fun h ↦ hk (hfin.mem_toFinset.mpr h)
          simp only [hne, ↓reduceIte])
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (-β * Real.exp (-β * ε₀)) ε₀ := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -β * t) (-β) ε₀ := by
        simpa using (hasDerivAt_id ε₀).const_mul (-β)
      simpa [mul_comm] using hd1.exp
    have hd : HasDerivAt
        (fun t : ℝ ↦ -(1 / β) * (z * ((s₀.card : ℝ) * Real.exp (-β * t) + C₀)))
        (-(1 / β) * (z * ((s₀.card : ℝ) * (-β * Real.exp (-β * ε₀))))) ε₀ :=
      (((hd_exp.const_mul (s₀.card : ℝ)).add_const C₀).const_mul z).const_mul (-(1 / β))
    refine (hd.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [totalOccupation_def, planckDist_zero_left, hcard_eq]
    field_simp [hβ.ne']
  · set Cq : ℝ := (∑' k : κ, Real.log (1 - z * q * Real.exp (-β * lam k))) -
      ∑ k ∈ s₀, Real.log (1 - z * q * Real.exp (-β * lam k))
    obtain ⟨C, _, hC⟩ := abs_log_one_sub_mul_exp_le hβ.le hz₀
    have hs_log : Summable fun k : κ ↦ Real.log (1 - z * q * Real.exp (-β * lam k)) :=
      Summable.of_norm_bounded (hs_exp.mul_left C) fun k ↦ by
        rw [Real.norm_eq_abs]
        exact hC (lam k) (hE₀_min.trans (minEigenvalue_le_of_hilbertBasis hH hc hnn b hb k))
    have h_ev : (fun t : ℝ ↦ -(1 / β) * Real.log
        (grandPartitionFunction (levelPerturbedOp H hH ε₀ t)
          (isSelfAdjoint_levelPerturbedOp H hH ε₀ t) q β E₀ z hβ.le hz₀)) =ᶠ[𝓝 ε₀]
        fun t : ℝ ↦ -(1 / β) * (-(1 / q) *
          ((s₀.card : ℝ) * Real.log (1 - z * q * Real.exp (-β * t)) + Cq)) := by
      filter_upwards [Ioi_mem_nhds hE₀_lt] with t ht
      rw [grandPartitionFunction_eq_exp_tsum_of_hilbertBasis _ _ b (hb_t t) q β E₀ z hβ.le hz₀
        (hlam_ge t ht) (hs_exp_t t), ite_eq_right_iff.mpr (fun h ↦ absurd h hq), Real.log_exp]
      congr 2
      exact tsum_update_finset_eq s₀ (Real.log (1 - z * q * Real.exp (-β * t))) hs_log _
        (fun k hk ↦ by
          have hkeq : lam k = ε₀ := hfin.mem_toFinset.mp hk
          simp only [hkeq, ↓reduceIte])
        (fun k hk ↦ by
          have hne : lam k ≠ ε₀ := fun h ↦ hk (hfin.mem_toFinset.mpr h)
          simp only [hne, ↓reduceIte])
    have h1u : 0 < 1 - z * q * Real.exp (-β * ε₀) := hz₀.one_sub_mul_exp_pos hβ.le hE₀_lt.le
    have hd_in : HasDerivAt (fun t : ℝ ↦ 1 - z * q * Real.exp (-β * t))
        (z * q * β * Real.exp (-β * ε₀)) ε₀ := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ -β * t) (-β) ε₀ := by
        simpa using (hasDerivAt_id ε₀).const_mul (-β)
      have hd2 := ((hd1.exp).const_mul (z * q)).const_sub 1
      refine hd2.congr_deriv ?_
      ring
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 - z * q * Real.exp (-β * t)))
        (z * q * β * Real.exp (-β * ε₀) / (1 - z * q * Real.exp (-β * ε₀))) ε₀ :=
      hd_in.log h1u.ne'
    have hd := (((hd_log.const_mul (s₀.card : ℝ)).add_const Cq).const_mul (-(1 / q))).const_mul
      (-(1 / β))
    refine (hd.congr_of_eventuallyEq h_ev).congr_deriv ?_
    rw [totalOccupation_def, planckDist_eq_mul_div hz₀.pos.ne', hcard_eq]
    field_simp [hβ.ne', hq, h1u.ne']

private lemma abs_neg_inv_mul_log_sub_le {q β z₀ z lam : ℝ} (hq : q ≠ 0) (hz_pos : 0 < z)
    (hz_le : z ≤ z₀) (hlam : 0 ≤ lam) (hsmall : z₀ * |q| ≤ 1 / 2)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hβ_ge : β₀ ≤ β) :
    |-(1 / q) * Real.log (1 - z * q * Real.exp (-β * lam)) - z * Real.exp (-β * lam)| ≤
      2 * z₀ ^ 2 * |q| * Real.exp (-β₀ * lam) := by
  set x : ℝ := z * q * Real.exp (-β * lam)
  have hβ_nn : 0 ≤ β := hβ₀.trans hβ_ge
  have hz₀_nn : 0 ≤ z₀ := hz_pos.le.trans hz_le
  have hexp_le1 : Real.exp (-β * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hx_abs : |x| ≤ z₀ * |q| := by
    rw [show x = z * q * Real.exp (-β * lam) from rfl, abs_mul, abs_mul,
      abs_of_pos hz_pos, abs_of_pos (Real.exp_pos _)]
    calc z * |q| * Real.exp (-β * lam) ≤ z₀ * |q| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hz_le (abs_nonneg q)) hexp_le1
            (Real.exp_pos _).le (mul_nonneg hz₀_nn (abs_nonneg q))
      _ = z₀ * |q| := mul_one _
  have hx_lt1 : |x| < 1 := lt_of_le_of_lt (hx_abs.trans hsmall) (by norm_num)
  have hlog_err := Real.abs_log_sub_add_sum_range_le hx_lt1 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hlog_err
  have hden : 1 / 2 ≤ 1 - |x| := by linarith [hx_abs.trans hsmall]
  have hquad : |x + Real.log (1 - x)| ≤ 2 * |x| ^ 2 := by
    refine hlog_err.trans ?_
    calc |x| ^ (1 + 1) / (1 - |x|) = |x| ^ 2 / (1 - |x|) := by ring
      _ ≤ |x| ^ 2 / (1 / 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
      _ = 2 * |x| ^ 2 := by ring
  have hid : -(1 / q) * Real.log (1 - x) - z * Real.exp (-β * lam) =
      -((x + Real.log (1 - x)) / q) := by
    simp only [x]
    field_simp [hq]
    ring
  rw [hid, abs_neg, abs_div]
  have hexp2 : Real.exp (-β * lam) ^ 2 ≤ Real.exp (-β₀ * lam) := by
    have hle : Real.exp (-β * lam) ≤ Real.exp (-β₀ * lam) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ_ge) hlam)
    calc Real.exp (-β * lam) ^ 2 = Real.exp (-β * lam) * Real.exp (-β * lam) := sq _
      _ ≤ 1 * Real.exp (-β₀ * lam) := mul_le_mul hexp_le1 hle (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-β₀ * lam) := one_mul _
  have hx2 : |x| ^ 2 / |q| ≤ z₀ ^ 2 * |q| * Real.exp (-β₀ * lam) := by
    rw [show x = z * q * Real.exp (-β * lam) from rfl, abs_mul, abs_mul,
      abs_of_pos hz_pos, abs_of_pos (Real.exp_pos _), mul_pow, mul_pow]
    have hq_pos : 0 < |q| := abs_pos.mpr hq
    have hdiv_eq : z ^ 2 * |q| ^ 2 * Real.exp (-β * lam) ^ 2 / |q| =
        z ^ 2 * (|q| * Real.exp (-β * lam) ^ 2) := by
      field_simp [hq_pos.ne']
    rw [hdiv_eq]
    calc z ^ 2 * (|q| * Real.exp (-β * lam) ^ 2)
        ≤ z₀ ^ 2 * (|q| * Real.exp (-β₀ * lam)) := by gcongr
      _ = z₀ ^ 2 * |q| * Real.exp (-β₀ * lam) := by ring
  calc |x + Real.log (1 - x)| / |q|
      ≤ (2 * |x| ^ 2) / |q| := div_le_div_of_nonneg_right hquad (abs_nonneg q)
    _ = 2 * (|x| ^ 2 / |q|) := by ring
    _ ≤ 2 * (z₀ ^ 2 * |q| * Real.exp (-β₀ * lam)) := by gcongr
    _ = 2 * z₀ ^ 2 * |q| * Real.exp (-β₀ * lam) := by ring

private lemma tsum_grandPartition_exponent_err {κ : Type*} {lam : κ → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hs₀ : Summable fun k : κ ↦ Real.exp (-β₀ * lam k))
    {q β z₀ z : ℝ} (hq : q ≠ 0) (hz_pos : 0 < z) (hz_le : z ≤ z₀) (hsmall : z₀ * |q| ≤ 1 / 2)
    (hβ_ge : β₀ ≤ β) :
    Summable (fun k : κ ↦ Real.log (1 - z * q * Real.exp (-β * lam k))) ∧
    Summable (fun k : κ ↦ Real.exp (-β * lam k)) ∧
    |-(1 / q) * (∑' k : κ, Real.log (1 - z * q * Real.exp (-β * lam k))) -
        z * ∑' k : κ, Real.exp (-β * lam k)| ≤
      (2 * z₀ ^ 2 * ∑' k : κ, Real.exp (-β₀ * lam k)) * |q| := by
  have hs_exp : Summable fun k : κ ↦ Real.exp (-β * lam k) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
      (fun k ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hβ_ge) (hlam k))) hs₀
  have herr_bd : ∀ k : κ,
      ‖-(1 / q) * Real.log (1 - z * q * Real.exp (-β * lam k)) - z * Real.exp (-β * lam k)‖ ≤
        2 * z₀ ^ 2 * |q| * Real.exp (-β₀ * lam k) := fun k ↦ by
    rw [Real.norm_eq_abs]
    exact abs_neg_inv_mul_log_sub_le hq hz_pos hz_le (hlam k) hsmall hβ₀ hβ_ge
  have hs_err : Summable fun k : κ ↦
      -(1 / q) * Real.log (1 - z * q * Real.exp (-β * lam k)) - z * Real.exp (-β * lam k) :=
    Summable.of_norm_bounded (hs₀.mul_left (2 * z₀ ^ 2 * |q|)) herr_bd
  have hs_invlog :
      Summable fun k : κ ↦ -(1 / q) * Real.log (1 - z * q * Real.exp (-β * lam k)) := by
    simpa using hs_err.add (hs_exp.mul_left z)
  have hs_log : Summable fun k : κ ↦ Real.log (1 - z * q * Real.exp (-β * lam k)) := by
    have heq : (fun k : κ ↦ Real.log (1 - z * q * Real.exp (-β * lam k))) =
        fun k : κ ↦ (-q) * (-(1 / q) * Real.log (1 - z * q * Real.exp (-β * lam k))) :=
      funext fun k ↦ by field_simp [hq]
    exact heq ▸ hs_invlog.mul_left (-q)
  refine ⟨hs_log, hs_exp, ?_⟩
  have hts : -(1 / q) * (∑' k : κ, Real.log (1 - z * q * Real.exp (-β * lam k))) -
      z * ∑' k : κ, Real.exp (-β * lam k) =
      ∑' k : κ,
        (-(1 / q) * Real.log (1 - z * q * Real.exp (-β * lam k)) - z * Real.exp (-β * lam k)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs_invlog.tsum_sub (hs_exp.mul_left z)]
  rw [hts, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs_err.norm).trans ?_
  calc ∑' k : κ, ‖-(1 / q) * Real.log (1 - z * q * Real.exp (-β * lam k)) -
        z * Real.exp (-β * lam k)‖
      ≤ ∑' k : κ, (2 * z₀ ^ 2 * |q| * Real.exp (-β₀ * lam k)) :=
        hs_err.norm.tsum_le_tsum herr_bd (hs₀.mul_left _)
    _ = (2 * z₀ ^ 2 * ∑' k : κ, Real.exp (-β₀ * lam k)) * |q| := by
        rw [tsum_mul_left]; ring

private lemma abs_exp_sub_exp_le {a b A : ℝ} (ha : a ≤ A) (hb : b ≤ A) :
    |Real.exp a - Real.exp b| ≤ Real.exp A * |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hab
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    have hcA : Real.exp c ≤ Real.exp A := Real.exp_le_exp.mpr (hc.2.le.trans hb)
    have hdiff : Real.exp b - Real.exp a = Real.exp c * (b - a) := by
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      rw [hslope, div_mul_cancel₀ _ hne]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab.le)), hdiff,
      abs_sub_comm, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right hcA (sub_pos.mpr hab).le
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hba
      Real.continuous_exp.continuousOn fun x _ ↦ Real.hasDerivAt_exp x
    have hcA : Real.exp c ≤ Real.exp A := Real.exp_le_exp.mpr (hc.2.le.trans ha)
    have hdiff : Real.exp a - Real.exp b = Real.exp c * (a - b) := by
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
      rw [hslope, div_mul_cancel₀ _ hne]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba.le)), hdiff,
      abs_of_pos (sub_pos.mpr hba)]
    exact mul_le_mul_of_nonneg_right hcA (sub_pos.mpr hba).le

/-- Uniform `q → 0` convergence of `Z_q(β, z)` to `Z_0(β, z)` on every `[β₀, ∞) × (0, z₀]`
(`β₀ > 0`, `z₀ > 0`), formalizing `[CF, Prop. 4]`. -/
theorem tendstoUniformlyOn_grandPartitionFunction_zero
    (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative)
    [Nontrivial ℋ] (hexp : IsExpTraceClass H hH) {β₀ z₀ : ℝ} (hβ₀ : 0 < β₀) (hz₀ : 0 < z₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ, |q| < δ → ∀ (β : ℝ) (hβ : β₀ ≤ β), ∀ z ∈ Set.Ioc 0 z₀,
      ∃ (hzq : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z)
        (hz0 : IsAdmissibleActivity 0 β (minEigenvalue H hH hc hnn) z),
        |grandPartitionFunction H hH q β (minEigenvalue H hH hc hnn) z (hβ₀.le.trans hβ) hzq -
          grandPartitionFunction H hH 0 β (minEigenvalue H hH hc hnn) z
            (hβ₀.le.trans hβ) hz0| < ε := by
  obtain ⟨κ, b, lam, hb⟩ := hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦
    (minEigenvalue_nonneg hH hc hnn).trans (minEigenvalue_le_of_hilbertBasis hH hc hnn b hb k)
  have hs₀ : Summable fun k : κ ↦ Real.exp (-β₀ * lam k) := by
    rw [isExpTraceClass_def] at hexp
    have hexp_at := hexp β₀ hβ₀
    rw [isExpTraceClassAt_def] at hexp_at
    exact (summable_of_hilbertBasis_diagonal_isTraceClass hexp_at b
      (fun k ↦ expNegOp_eigenbasis H hH hnn b hb hβ₀.le k)).congr fun k ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  set P₀ : ℝ := ∑' k : κ, Real.exp (-β₀ * lam k)
  have hP₀ : 0 ≤ P₀ := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  set C_err : ℝ := 2 * z₀ ^ 2 * P₀
  set A : ℝ := z₀ * P₀ + 1
  set K : ℝ := Real.exp A * C_err + 1
  intro ε hε
  refine ⟨min (1 / (2 * z₀)) (min (1 / (C_err + 1)) (ε / K)), by positivity,
    fun q hq_lt β hβ z hz_mem ↦ ?_⟩
  have hq_half : |q| < 1 / (2 * z₀) := hq_lt.trans_le (min_le_left _ _)
  have hsmall : z₀ * |q| ≤ 1 / 2 := by
    have : |q| ≤ 1 / (2 * z₀) := hq_half.le
    calc z₀ * |q| ≤ z₀ * (1 / (2 * z₀)) := by gcongr
      _ = 1 / 2 := by field_simp [hz₀.ne']
  have hq_cerr : |q| < 1 / (C_err + 1) :=
    hq_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hq_eps : |q| < ε / K :=
    hq_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hE_nn : 0 ≤ minEigenvalue H hH hc hnn := minEigenvalue_nonneg hH hc hnn
  have hβ_pos : 0 < β := hβ₀.trans_le hβ
  have hzq : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z := by
    rw [isAdmissibleActivity_def]
    refine ⟨hz_mem.1, fun hqp ↦ ?_⟩
    have hzq_half : z * q ≤ 1 / 2 := by
      calc z * q ≤ z₀ * |q| := mul_le_mul hz_mem.2 (le_abs_self q) hqp.le hz₀.le
        _ ≤ 1 / 2 := hsmall
    have h1_exp : (1 : ℝ) ≤ Real.exp (β * minEigenvalue H hH hc hnn) :=
      Real.one_le_exp (mul_nonneg hβ_pos.le hE_nn)
    exact (lt_div_iff₀ hqp).mpr (by linarith)
  have hz0 : IsAdmissibleActivity 0 β (minEigenvalue H hH hc hnn) z :=
    (isAdmissibleActivity_def 0 β (minEigenvalue H hH hc hnn) z).mpr
      ⟨hz_mem.1, fun h ↦ absurd h (lt_irrefl 0)⟩
  refine ⟨hzq, hz0, ?_⟩
  by_cases hq0 : q = 0
  · subst hq0
    simpa [sub_self, abs_zero] using hε
  · have hE_le : ∀ k, minEigenvalue H hH hc hnn ≤ lam k :=
      fun k ↦ minEigenvalue_le_of_hilbertBasis hH hc hnn b hb k
    obtain ⟨_, hs_exp, herr⟩ := tsum_grandPartition_exponent_err hlam_nn hβ₀.le hs₀ hq0
      hz_mem.1 hz_mem.2 hsmall hβ
    rw [grandPartitionFunction_eq_exp_tsum_of_hilbertBasis H hH b hb q β _ z hβ_pos.le hzq
        hE_le hs_exp, ite_eq_right_iff.mpr (fun h ↦ absurd h hq0),
      grandPartitionFunction_eq_exp_tsum_of_hilbertBasis H hH b hb 0 β _ z hβ_pos.le hz0
        hE_le hs_exp, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    set a : ℝ := -(1 / q) * ∑' k : κ, Real.log (1 - z * q * Real.exp (-β * lam k))
    set b₀ : ℝ := z * ∑' k : κ, Real.exp (-β * lam k)
    have hb₀_le : b₀ ≤ z₀ * P₀ := by
      have hts_le : ∑' k : κ, Real.exp (-β * lam k) ≤ P₀ :=
        hs_exp.tsum_le_tsum (fun k ↦ Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (hlam_nn k))) hs₀
      exact mul_le_mul hz_mem.2 hts_le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) hz₀.le
    have herr1 : |a - b₀| ≤ 1 := by
      refine herr.trans ?_
      have hmul : C_err * |q| ≤ C_err * (1 / (C_err + 1)) :=
        mul_le_mul_of_nonneg_left hq_cerr.le (by positivity)
      refine hmul.trans ?_
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    have ha_le : a ≤ A := by linarith [(abs_le.mp herr1).2]
    have hb₀_leA : b₀ ≤ A := by linarith
    have hexp_diff := (abs_exp_sub_exp_le ha_le hb₀_leA).trans
      (mul_le_mul_of_nonneg_left herr (Real.exp_pos _).le)
    refine hexp_diff.trans_lt ?_
    have hK_pos : 0 < K := by positivity
    calc Real.exp A * (C_err * |q|) = (Real.exp A * C_err) * |q| := by ring
      _ ≤ K * |q| := by gcongr; linarith
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hq_eps hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- Pointwise `q → 0` convergence of `Z_q(β, z)` to `Z_0(β, z)` (`[CF, Prop. 4]`). -/
theorem tendsto_grandPartitionFunction_zero
    (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (hc : H.HasCompactResolvent) (hnn : H.IsNonnegative)
    [Nontrivial ℋ] (hexp : IsExpTraceClass H hH) {β z : ℝ} (hβ : 0 < β) (hz : 0 < z) :
    Tendsto (fun q : ℝ ↦
      by classical exact
        if hq : IsAdmissibleActivity q β (minEigenvalue H hH hc hnn) z then
          grandPartitionFunction H hH q β (minEigenvalue H hH hc hnn) z hβ.le hq
        else 0)
      (𝓝 0) (𝓝 (grandPartitionFunction H hH 0 β (minEigenvalue H hH hc hnn) z hβ.le
        ((isAdmissibleActivity_def 0 β (minEigenvalue H hH hc hnn) z).mpr
          ⟨hz, fun h ↦ absurd h (lt_irrefl 0)⟩))) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := tendstoUniformlyOn_grandPartitionFunction_zero H hH hc hnn hexp
    hβ hz ε hε
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with q hq
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hq
  obtain ⟨hzq, _, hlt⟩ := hδ_prop q hq β le_rfl z ⟨hz, le_rfl⟩
  split_ifs
  rw [Real.dist_eq]
  exact hlt

end GrandPartitionFunction

end Papers.arxiv_2210_06395
