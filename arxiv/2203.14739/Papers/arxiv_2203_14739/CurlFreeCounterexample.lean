module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Larkin, "Global Regular Solutions for
   the Multi-dimensional Kuramoto-Sivashinsky Equation posed on Smooth Domains",
   arXiv:2203.14739v1, https://arxiv.org/abs/2203.14739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14739.Uniqueness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Failure of `(3.2)` Along Kuramoto–Sivashinsky Flows from Curl-Free Initial Data

This module proves that the auxiliary curl-free constraint `(3.2)` (`(u_i)_{x_j} = (u_j)_{x_i}`)
of system `(3.1)`–`(3.4)` in N. A. Larkin (`arXiv:2203.14739v1`) does **not** persist under the
Navier initial-boundary value problem `(3.1)`, `(3.3)`, `(3.4)` even when the initial datum is a
smooth compactly supported gradient field `u₀ = ∇φ₀` (`φ₀ ∈ C_c^∞(Ω)`) satisfying every
hypothesis of Theorem 3.1, including `(3.3)` and the small-data condition
`(3.10)`:

1. **Curl-free gradient seed from spectral mean projection** (`exists_curlFree_gradient_base`):
   on `Ω = B(0, 1/2) ⊂ (-1/2, 1/2)ⁿ` (`2 ≤ n ≤ 7`), expand `1 ∈ L²(Ω)` in a Dirichlet
   eigenbasis `D`, let `k₀` be the lowest mode with `α_{k₀} = ⟨1, e_{k₀}⟩ ≠ 0` and `m_next > k₀`
   the first mode with strictly larger eigenvalue `λ_{m_next} > λ_{k₀}`. On the finite spectral
   combination `ψ₀ = ∑_{k < m_next} α_k e_k ∈ H¹₀(Ω)`, integration by parts yields `∂_{i₀} ψ₀ ≠ 0`
   (`i₀ = 0`), producing `φ_base ∈ 𝓓(Ω, ℝ)` with `c_ψ = ⟨ψ₀, ∂_{i₀} φ_base⟩ ≠ 0` while keeping
   `w₀ = ∇φ_base ∈ (C_c^∞(Ω))ⁿ` identically curl-free.
2. **Exact modal Duhamel formula** (`intervalIntegrable_ksNonlinearity_modal`):
   integrating the strong `L²(Ω)` PDE `(3.1)` against `D.basis k` under the Navier boundary
   conditions `(3.3)` gives `c_k(t) = exp(-μ_k t) c_k(0) - ∫₀^t exp(-μ_k(t - s)) ⟨e_k, N(u s)⟩ ds`
   with `μ_k = λ_k² - λ_k > 0`.
3. **Positive-time violation of `(3.2)`**
   (`exists_curlFree_initialData_breaks_curlFree_of_energy_bound`):
   for `u₀ = ε ∇φ_base` (`φ₀ = ε φ_base`), `∫_Ω (u₀)_{i₀} = 0` initially, yet for `t ∈ (t₀, t₀ + 1)`
   with `t₀ > 0` large (so high modes `k ≥ m_next` decay faster by `exp(-δ_gap t)`) and `ε > 0`
   small (so the `O(ε²)` nonlinearity bound `(3.12)` is dominated by the `O(ε)` lowest-mode drift),
   `∫_Ω u_{i₀}(t) ≠ 0` contradicts `integral_value_eq_zero_of_isCurlFree_w1p0` a.e. on
   `(t₀, t₀ + 1)`.

## Main declarations

* `Papers.arxiv_2203_14739.exists_curlFree_initialData_breaks_curlFree_of_energy_bound`

## Source correspondence

* Companion to Theorem 3.1 and `(3.1)`–`(3.4)` in
  `main.tex` (`arXiv:2203.14739v1`; see `README.md`,
  `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_14739

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Interval Real Topology

section Helpers

private lemma isFiniteMeasure_Ioo_cf (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma lowerOrder_lowerOrderIter_eq_firstOrder_cf {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (f : TauCeti.Wkp volume Ω 2 4) :
    TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) f) =
      TauCeti.Wkp.firstOrder 3 f := by
  apply TauCeti.W1p.ext_value
  rw [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_lowerOrderIter,
    TauCeti.Wkp.value_firstOrder]

private lemma inner_weakPartialL_testFunction_eq_neg_cf {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (d : Fin n)
    (v : TauCeti.W1p volume Ω 2) (φ : 𝓓(Ω, ℝ)) :
    ⟪weakPartialL Ω d v, TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ =
      -⟪TauCeti.W1p.value v,
        TauCeti.testFunctionLp (mu := volume) 2
          (LineDeriv.lineDerivOp (EuclideanSpace.single d (1 : ℝ)) φ : 𝓓(Ω, ℝ))⟫_ℝ := by
  let e_d : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single d 1
  let dφ : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp e_d φ
  have hibp := (TauCeti.hasWeakFDerivOn_iff.mp (TauCeti.W1p.hasWeakFDerivOn v)
    e_d).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hsupp_l : Function.support (fun x ↦ dφ x • TauCeti.W1p.value v x) ⊆ (Ω : Set _) :=
    fun _ hx ↦ dφ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_smul hx))
  have hsupp_r : Function.support
      (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • TauCeti.W1p.gradient v x d) ⊆ (Ω : Set _) :=
    fun _ hx ↦ φ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_smul hx))
  have hl : ⟪TauCeti.W1p.value v, TauCeti.testFunctionLp (mu := volume) 2 dφ⟫_ℝ =
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e_d • TauCeti.W1p.value v x := by
    have heq_f : (fun x ↦ dφ x • TauCeti.W1p.value v x) =
        fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e_d • TauCeti.W1p.value v x :=
      funext fun x ↦ congrArg (· • TauCeti.W1p.value v x) (TestFunction.lineDerivOp_apply φ e_d x)
    rw [L2.inner_def, ← heq_f, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ by_contra fun hne ↦ hx (hsupp_l hne))]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 dφ] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  have hr : ⟪weakPartialL Ω d v, TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ =
      ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • (TauCeti.W1p.gradient v x d : ℝ) := by
    rw [L2.inner_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ by_contra fun hne ↦ hx (hsupp_r hne))]
    refine integral_congr_ae ?_
    filter_upwards [weakPartialL_apply_ae d v,
      TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  have hrew : (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • TauCeti.W1p.gradient v x d) =
      fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x •
        ((innerSL ℝ (TauCeti.W1p.gradient v x)) e_d) := by
    ext x; congr 1
    change TauCeti.W1p.gradient v x d = ⟪TauCeti.W1p.gradient v x, e_d⟫_ℝ
    dsimp only [e_d]; rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [hl]
  change _ = _
  rw [hr, hrew, hibp, neg_neg]

private lemma smallBall_domain_props_cf {n : ℕ} (hn : 2 ≤ n)
    {l₀ l₁ : Fin n → ℝ} (hl₀ : l₀ = fun _ ↦ -1 / 2) (hl₁ : l₁ = fun _ ↦ 1 / 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩) :
    (∀ i, l₀ i < l₁ i) ∧ Ω ≤ TauCeti.PDE.openBox l₀ l₁ ∧
    TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
    (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
    (1 : ℝ) < PDE.boxSteklovConst l₀ l₁ ∧
    (0 : ℝ) < 1 - 1 / PDE.boxSteklovConst l₀ l₁ := by
  subst hl₀; subst hl₁; subst hΩ
  have hl : ∀ _i : Fin n, (-1 / 2 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  have hsub : (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin n))) ≤
      TauCeti.PDE.openBox (fun _ ↦ -1 / 2) (fun _ ↦ 1 / 2) := fun x hx ↦ by
    change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) at hx
    rw [Metric.mem_ball, dist_zero_right] at hx; rw [TauCeti.PDE.mem_openBox_iff]; intro i
    have hle : |x i| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i
    rcases abs_lt.mp (hle.trans_lt hx) with ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  let a : ℝ := PDE.boxSteklovConst (fun _ : Fin n ↦ (-1 / 2 : ℝ)) (fun _ ↦ 1 / 2)
  have ha_eq : a = (n : ℝ) * π ^ 2 := by
    dsimp only [a]; rw [PDE.boxSteklovConst_def]
    simp only [show ((1 : ℝ) / 2 - -1 / 2) = 1 by norm_num, div_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ha_gt1 : 1 < a := by
    rw [ha_eq]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.two_le_pi]
  exact ⟨hl, hsub, TauCeti.PDE.isSmoothBoundedDomain_ball 0 (by norm_num),
    ⟨0, Metric.mem_ball_self (by norm_num)⟩, ha_gt1,
    sub_pos.mpr ((div_lt_one (lt_trans zero_lt_one ha_gt1)).mpr ha_gt1)⟩

end Helpers

section SpectralSeed

private lemma ae_const_one_ne_zero_cf {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hone_ae : (oneLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun _ ↦ (1 : ℝ)) :
    oneLp ≠ 0 := fun h0 ↦ by
  have hae0 : (oneLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
    rw [h0]; exact Lp.coeFn_zero ℝ 2 _
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  have hball_null : volume.restrict (Ω : Set _) (Metric.ball x₀ r) = 0 := by
    refine measure_mono_null (fun x _ ↦ ?_) (ae_iff.mp (hone_ae.symm.trans hae0))
    simp
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_eq_left.mpr hr_sub] at hball_null
  exact (Metric.measure_ball_pos volume x₀ hr_pos).ne' hball_null

private lemma exists_spectral_threshold_cf {n : ℕ} {hn : 2 ≤ n}
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (ha_gt1 : 1 < PDE.boxSteklovConst l₀ l₁)
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
    (oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hone_ne : oneLp ≠ 0) :
    ∃ k₀ m_next : ℕ,
      k₀ < m_next ∧
      ⟪oneLp, D.basis k₀⟫_ℝ ≠ 0 ∧
      (∀ k < k₀, ⟪oneLp, D.basis k⟫_ℝ = 0) ∧
      (∀ k, k₀ ≤ k → k < m_next →
        (D.eigval k) ^ 2 - D.eigval k = (D.eigval k₀) ^ 2 - D.eigval k₀) ∧
      0 < (D.eigval k₀) ^ 2 - D.eigval k₀ ∧
      (D.eigval k₀) ^ 2 - D.eigval k₀ < (D.eigval m_next) ^ 2 - D.eigval m_next ∧
      (∀ k, m_next ≤ k →
        (D.eigval m_next) ^ 2 - D.eigval m_next ≤ (D.eigval k) ^ 2 - D.eigval k) := by
  classical
  have hex_α : ∃ k : ℕ, ⟪oneLp, D.basis k⟫_ℝ ≠ 0 := by
    by_contra! hz
    have hrepr0 : D.basis.repr oneLp = 0 := by
      ext k
      rw [D.basis.repr_apply_apply, real_inner_comm, lp.coeFn_zero, Pi.zero_apply]
      exact hz k
    exact hone_ne (D.basis.repr.injective (hrepr0.trans (map_zero D.basis.repr).symm))
  let k₀ : ℕ := Nat.find hex_α
  have hk₀_ne : ⟪oneLp, D.basis k₀⟫_ℝ ≠ 0 := Nat.find_spec hex_α
  have hk₀_min : ∀ k < k₀, ⟪oneLp, D.basis k⟫_ℝ = 0 :=
    fun k hk ↦ by_contra fun hne ↦ Nat.find_min hex_α hk hne
  have hex_m : ∃ m : ℕ, D.eigval k₀ < D.eigval m :=
    (Filter.tendsto_atTop.mp D.eigval_tendsto (D.eigval k₀ + 1)).exists.imp fun m hm ↦ by
      linarith
  let m_next : ℕ := Nat.find hex_m
  have hm_spec : D.eigval k₀ < D.eigval m_next := Nat.find_spec hex_m
  have hk₀_lt_m : k₀ < m_next := by
    by_contra! hle
    exact hm_spec.not_ge (D.eigval_mono hle)
  have heig_gt1 : ∀ k : ℕ, 1 < D.eigval k := fun k ↦
    ha_gt1.trans_le (D.boxSteklovConst_le_eigval hl hsub k)
  have hμ_pos : 0 < (D.eigval k₀) ^ 2 - D.eigval k₀ := by
    have h1 := heig_gt1 k₀
    nlinarith
  have hμ_eq : ∀ k, k₀ ≤ k → k < m_next →
      (D.eigval k) ^ 2 - D.eigval k = (D.eigval k₀) ^ 2 - D.eigval k₀ := fun k hk1 hk2 ↦ by
    have hle : D.eigval k ≤ D.eigval k₀ := by
      by_contra! hgt
      exact Nat.find_min hex_m hk2 hgt
    rw [le_antisymm hle (D.eigval_mono hk1)]
  have hμ_lt : (D.eigval k₀) ^ 2 - D.eigval k₀ < (D.eigval m_next) ^ 2 - D.eigval m_next := by
    have h1 := heig_gt1 k₀
    have h2 := heig_gt1 m_next
    nlinarith
  have hμ_mono : ∀ k, m_next ≤ k →
      (D.eigval m_next) ^ 2 - D.eigval m_next ≤ (D.eigval k) ^ 2 - D.eigval k := fun k hk ↦ by
    have hm1 := heig_gt1 m_next
    have hle := D.eigval_mono hk
    nlinarith
  exact ⟨k₀, m_next, hk₀_lt_m, hk₀_ne, hk₀_min, hμ_eq, hμ_pos, hμ_lt, hμ_mono⟩

private lemma exists_testFun_inner_ne_zero_cf {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (hv : v ≠ 0) :
    ∃ φ : 𝓓(Ω, ℝ), ⟪v, TauCeti.testFunctionLp (mu := volume) 2 φ⟫_ℝ ≠ 0 := by
  have hex_w : ∃ z : TauCeti.W1p volume Ω 2,
      z ∈ TauCeti.w1p0Submodule volume Ω 2 ∧ ⟪v, TauCeti.W1p.value z⟫_ℝ ≠ 0 := by
    by_contra! hzero
    have hclosed : IsClosed
        {y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) | ⟪v, y⟫_ℝ = 0} :=
      isClosed_eq (innerSL ℝ v).continuous continuous_const
    have hsub_cl :
        closure (Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))) ⊆
          {y | ⟪v, y⟫_ℝ = 0} := by
      refine closure_minimal ?_ hclosed
      rintro _ ⟨w, rfl⟩
      rw [Set.mem_ofPred_eq, TauCeti.W1p0.valueL_apply]
      exact hzero w.1 w.2
    rw [(TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).closure_eq] at hsub_cl
    exact hv (inner_self_eq_zero.mp (hsub_cl (Set.mem_univ _)))
  obtain ⟨z, hz_mem, hz_ne⟩ := hex_w
  by_contra! hzero
  have hclosed : IsClosed {w : TauCeti.W1p volume Ω 2 |
      ⟪v, TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2) w⟫_ℝ = 0} :=
    isClosed_eq ((innerSL ℝ v).comp
      (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2))).continuous continuous_const
  have hsub_w : (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2)) ⊆
      {w | ⟪v, TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2) w⟫_ℝ = 0} := by
    refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed fun φ ↦ ?_
    rw [Set.mem_ofPred_eq, TauCeti.W1p.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ]
    exact hzero φ
  exact hz_ne (by simpa only [Set.mem_ofPred_eq, TauCeti.W1p.valueL_apply] using hsub_w hz_mem)

private lemma weakPartialL_finite_spectral_ne_zero_cf {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (i₀ : Fin n) (oneW : TauCeti.W1p volume Ω 2)
    (oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hone_ae : (oneLp : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (1 : ℝ))
    (hone_w : TauCeti.W1p.value oneW = oneLp)
    (hone_part : (weakPartialL Ω i₀ oneW : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (0 : ℝ))
    (ψ₀ : TauCeti.Wkp volume Ω 2 2)
    (hψ₁_bc : TauCeti.Wkp.lowerOrder 1 ψ₀ ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hpos : 0 < ⟪oneLp, TauCeti.Wkp.value 2 ψ₀⟫_ℝ) :
    weakPartialL Ω i₀ (TauCeti.Wkp.lowerOrder 1 ψ₀) ≠ 0 := by
  let ψ₁ : TauCeti.W1p volume Ω 2 := TauCeti.Wkp.lowerOrder 1 ψ₀
  obtain ⟨xW, hx_val, hx_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Ω) (p := 2) hΩ.isBounded (EuclideanSpace.proj (𝕜 := ℝ) i₀)
  obtain ⟨R, hR⟩ := hΩ.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R' : ℝ := max R 0
  let G : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ max (-R') (min R' (EuclideanSpace.proj (𝕜 := ℝ) i₀ x))
  have hG_cont : Continuous G :=
    continuous_const.max (continuous_const.min (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous)
  have hG_bdd : ∀ x, |G x| ≤ R' := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by dsimp only [R']; linarith [le_max_right R 0])
      (min_le_left _ _)⟩
  have hG_ae : (TauCeti.W1p.value xW : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] G := by
    filter_upwards [hx_val, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hmx
    have hcb := hR hmx
    rw [Metric.mem_closedBall, dist_zero_right] at hcb
    have hcoord : |x i₀| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i₀
    rcases abs_le.mp (hcoord.trans (hcb.trans (le_max_left R 0))) with ⟨hle1, hle2⟩
    have hproj : EuclideanSpace.proj (𝕜 := ℝ) i₀ x = x i₀ := rfl
    rw [hx]
    dsimp only [G]
    rw [hproj, min_eq_right hle2, max_eq_right hle1]
  have hx_part : (weakPartialL Ω i₀ xW : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [weakPartialL_apply_ae i₀ xW, hx_grad] with x hx1 hx2
    rw [hx1]
    have hx2k : TauCeti.W1p.gradient xW x i₀ =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (EuclideanSpace.proj (𝕜 := ℝ) i₀)) i₀ :=
      congrArg (fun y : EuclideanSpace ℝ (Fin n) ↦ y i₀) hx2
    rw [hx2k]
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (EuclideanSpace.proj (𝕜 := ℝ) i₀)
    have hdual : y i₀ = (EuclideanSpace.proj (𝕜 := ℝ) i₀) e₀ := by
      have h1 : ⟪y, e₀⟫_ℝ = y i₀ := by
        dsimp only [e₀]; rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      have h2 : ⟪y, e₀⟫_ℝ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y) e₀ :=
        (InnerProductSpace.toDual_apply_apply (x := y) (y := e₀)).symm
      rw [← h1, h2]; simp [y]
    rw [hdual]
    change (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin n)) i₀ = 1
    simp
  have hone_w_ae : (TauCeti.W1p.value oneW : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (1 : ℝ) := by
    rw [hone_w]; exact hone_ae
  have hibp := integral_mul_partial_w1p0_eq_neg oneW xW continuous_const hG_cont
    (M_F := 1) (M_G := R') (fun _ ↦ by norm_num) hG_bdd hone_w_ae hG_ae i₀ ψ₁ hψ₁_bc
  have hrhs_eq : -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 * weakPartialL Ω i₀ xW x + G x * weakPartialL Ω i₀ oneW x) *
          TauCeti.W1p.value ψ₁ x =
      -⟪oneLp, TauCeti.Wkp.value 2 ψ₀⟫_ℝ := by
    congr 1
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hx_part, hone_part, hone_ae] with x h1 h0 hone
    have hval1 : TauCeti.W1p.value ψ₁ x = TauCeti.Wkp.value 2 ψ₀ x := by
      dsimp only [ψ₁]; rw [TauCeti.Wkp.value_lowerOrder_one]
    rw [h1, h0, mul_one, mul_zero, add_zero, one_mul, hval1]
    change _ = ⟪oneLp x, TauCeti.Wkp.value 2 ψ₀ x⟫_ℝ
    rw [hone, RCLike.inner_apply, conj_trivial, mul_one]
  intro hzero
  have hlhs0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (1 * G x) * weakPartialL Ω i₀ ψ₁ x = 0 := by
    have haez : (weakPartialL Ω i₀ ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      rw [hzero]; exact Lp.coeFn_zero ℝ 2 _
    have hz : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (1 * G x) * weakPartialL Ω i₀ ψ₁ x =
        ∫ _x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (0 : ℝ) :=
      integral_congr_ae (haez.mono fun x hx ↦ by simp [hx])
    rwa [integral_zero] at hz
  linarith [hibp, hrhs_eq, hlhs0, hpos]

private lemma weakPartialL_firstOrder_ofTestFunction_ae_cf {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (b : Fin n) (ψ : 𝓓(Ω, ℝ)) :
    (weakPartialL Ω b (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.ofTestFunctionₗ 2 ψ)) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x
        (EuclideanSpace.single b (1 : ℝ)) := by
  have hfo : TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.ofTestFunctionₗ 2 ψ) =
      TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ := by
    apply TauCeti.W1p.ext_value
    rw [TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_ofTestFunctionₗ,
      TauCeti.W1p.value_ofTestFunctionₗ]
  rw [hfo]
  have hgrad_ψ : (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ) :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ
  filter_upwards [weakPartialL_apply_ae b (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ),
    hgrad_ψ] with x hx1 hx2
  have hx1' : weakPartialL Ω b (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ) x =
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ) x b := hx1
  have hx2' : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 ψ) x b =
      (∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x) b :=
    congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v b) hx2
  have hinn : ⟪∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x, EuclideanSpace.single b (1 : ℝ)⟫_ℝ =
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single b (1 : ℝ)) :=
    inner_gradient_left
  rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hinn
  have hld := (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    (v := EuclideanSpace.single b (1 : ℝ))
  exact hx1'.trans (hx2'.trans (hinn.trans hld.symm))

private lemma testFun_gradient_wkp2_props_cf {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ_base : 𝓓(Ω, ℝ)) :
    let w₀ : Fin n → TauCeti.Wkp volume Ω 2 2 :=
      fun j ↦ TauCeti.Wkp.ofTestFunctionₗ 2
        (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ_base)
    (∀ j : Fin n, TauCeti.Wkp.firstOrder 1 (w₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
    IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (w₀ j)) := by
  dsimp only
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hfo : TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω)
        (p := 2) 2 (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ_base)) =
        TauCeti.W1p.ofTestFunctionₗ volume Ω 2
          (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ_base) := by
      apply TauCeti.W1p.ext_value
      rw [TauCeti.Wkp.value_firstOrder, TauCeti.Wkp.value_ofTestFunctionₗ,
        TauCeti.W1p.value_ofTestFunctionₗ]
    rw [hfo]
    exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule _
  · rw [isCurlFree_iff]
    intro i j
    refine Lp.ext ?_
    filter_upwards
      [weakPartialL_firstOrder_ofTestFunction_ae_cf j
        (LineDeriv.lineDerivOp (EuclideanSpace.single i (1 : ℝ)) φ_base),
       weakPartialL_firstOrder_ofTestFunction_ae_cf i
        (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ_base)]
      with x hx1 hx2
    rw [hx1, hx2]
    exact TestFunction.lineDeriv_lineDerivOp_comm φ_base _ _ x

private lemma spectral_sum_mem_w1p0_cf {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne) (α : ℕ → ℝ) (m_next : ℕ) :
    TauCeti.Wkp.lowerOrder 1 (∑ k ∈ Finset.range m_next, α k • D.eigfunWkp 2 k) ∈
      TauCeti.w1p0Submodule volume Ω 2 := by
  have h1 : TauCeti.Wkp.lowerOrder 1 (∑ k ∈ Finset.range m_next, α k • D.eigfunWkp 2 k) =
      ∑ k ∈ Finset.range m_next,
        (α k • TauCeti.Wkp.firstOrder 1 (D.eigfunWkp 2 k) : TauCeti.W1p volume Ω 2) := by
    rw [← TauCeti.Wkp.lowerOrderL_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1).map_smul,
      TauCeti.Wkp.lowerOrderL_apply]
    congr 1
    apply TauCeti.W1p.ext_value
    rw [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_firstOrder]
  rw [h1]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ (α k) (D.firstOrder_eigfunWkp_mem_w1p0 1 k)

private lemma spectral_sum_value_cf {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne) (α : ℕ → ℝ) (m_next : ℕ) :
    TauCeti.Wkp.value 2 (∑ k ∈ Finset.range m_next, α k • D.eigfunWkp 2 k) =
      ∑ k ∈ Finset.range m_next, α k • D.basis k := by
  rw [← TauCeti.Wkp.valueL_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(TauCeti.Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).map_smul,
    TauCeti.Wkp.valueL_apply, D.value_eigfunWkp]

private lemma exists_curlFree_gradient_base {n : ℕ} (hn : 2 ≤ n)
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (ha_gt1 : 1 < PDE.boxSteklovConst l₀ l₁)
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne) :
    ∃ (k₀ m_next : ℕ)
      (oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (φ_base : 𝓓(Ω, ℝ)) (w₀ : Fin n → TauCeti.Wkp volume Ω 2 2),
      let i₀ : Fin n := ⟨0, by omega⟩
      (oneLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] (fun _ ↦ (1 : ℝ)) ∧
      k₀ < m_next ∧
      (∀ k < k₀, ⟪oneLp, D.basis k⟫_ℝ = 0) ∧
      (∀ k, k₀ ≤ k → k < m_next →
        (D.eigval k) ^ 2 - D.eigval k = (D.eigval k₀) ^ 2 - D.eigval k₀) ∧
      0 < (D.eigval k₀) ^ 2 - D.eigval k₀ ∧
      (D.eigval k₀) ^ 2 - D.eigval k₀ < (D.eigval m_next) ^ 2 - D.eigval m_next ∧
      (∀ k, m_next ≤ k →
        (D.eigval m_next) ^ 2 - D.eigval m_next ≤ (D.eigval k) ^ 2 - D.eigval k) ∧
      (∀ j : Fin n,
        w₀ j = TauCeti.Wkp.ofTestFunctionₗ 2
          (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ_base)) ∧
      (∀ j : Fin n, TauCeti.Wkp.firstOrder 1 (w₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (w₀ j)) ∧
      (∑ k ∈ Finset.range m_next,
        ⟪oneLp, D.basis k⟫_ℝ * ⟪D.basis k, TauCeti.Wkp.value 2 (w₀ i₀)⟫_ℝ) ≠ 0 ∧
      w₀ ≠ 0 := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have _ : IsFiniteMeasure μΩ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  let oneW : TauCeti.W1p volume Ω 2 := TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := 2) 1
  let oneLp : Lp ℝ 2 μΩ := TauCeti.W1p.value oneW
  have hone_ae : (oneLp : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (1 : ℝ) := by
    change (TauCeti.W1p.value oneW : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μΩ] _
    rw [TauCeti.W1p.value_const]
    exact Lp.coeFn_const (2 : ℝ≥0∞) μΩ (1 : ℝ)
  have hone_ne := ae_const_one_ne_zero_cf hΩ_ne oneLp hone_ae
  obtain ⟨k₀, m_next, hk₀_lt_m, hk₀_ne, hk₀_min, hμ_eq, hμ_pos, hμ_lt, hμ_mono⟩ :=
    exists_spectral_threshold_cf hl hsub ha_gt1 D oneLp hone_ne
  let i₀ : Fin n := ⟨0, by omega⟩
  let α : ℕ → ℝ := fun k ↦ ⟪oneLp, D.basis k⟫_ℝ
  let ψ₀ : TauCeti.Wkp volume Ω 2 2 := ∑ k ∈ Finset.range m_next, α k • D.eigfunWkp 2 k
  let ψ₁ : TauCeti.W1p volume Ω 2 := TauCeti.Wkp.lowerOrder 1 ψ₀
  have hψ₁_bc : ψ₁ ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    spectral_sum_mem_w1p0_cf D α m_next
  have hψ₀_val : TauCeti.Wkp.value 2 ψ₀ = ∑ k ∈ Finset.range m_next, α k • D.basis k :=
    spectral_sum_value_cf D α m_next
  have hone_ψ₀_pos : 0 < ⟪oneLp, TauCeti.Wkp.value 2 ψ₀⟫_ℝ := by
    rw [hψ₀_val, inner_sum]
    have hrew : ∑ k ∈ Finset.range m_next, ⟪oneLp, α k • D.basis k⟫_ℝ =
        ∑ k ∈ Finset.range m_next, α k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_right]
      change α k * α k = α k ^ 2
      ring
    rw [hrew]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hk₀_ne)
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (α k)) (Finset.mem_range.mpr hk₀_lt_m))
  have hone_part : (weakPartialL Ω i₀ oneW : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [weakPartialL_apply_ae i₀ oneW,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 μΩ] with x hx hz
    rw [hx, TauCeti.W1p.gradient_const, hz]; simp
  have hpart_ne := weakPartialL_finite_spectral_ne_zero_cf hΩ i₀ oneW oneLp hone_ae rfl
    hone_part ψ₀ hψ₁_bc hone_ψ₀_pos
  obtain ⟨φ_base, hφ_ne⟩ := exists_testFun_inner_ne_zero_cf (weakPartialL Ω i₀ ψ₁) hpart_ne
  let w₀ : Fin n → TauCeti.Wkp volume Ω 2 2 :=
    fun j ↦ TauCeti.Wkp.ofTestFunctionₗ 2
      (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ_base)
  obtain ⟨hw₀_bc, hw₀_cf⟩ := testFun_gradient_wkp2_props_cf φ_base
  have hc_ne : (∑ k ∈ Finset.range m_next,
      ⟪oneLp, D.basis k⟫_ℝ * ⟪D.basis k, TauCeti.Wkp.value 2 (w₀ i₀)⟫_ℝ) ≠ 0 := by
    have hsum_eq : ∑ k ∈ Finset.range m_next,
          α k * ⟪D.basis k, TauCeti.Wkp.value 2 (w₀ i₀)⟫_ℝ =
        ⟪TauCeti.Wkp.value 2 ψ₀, TauCeti.Wkp.value 2 (w₀ i₀)⟫_ℝ := by
      rw [hψ₀_val, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left]
    change (∑ k ∈ Finset.range m_next, α k * ⟪D.basis k, TauCeti.Wkp.value 2 (w₀ i₀)⟫_ℝ) ≠ 0
    rw [hsum_eq]
    have hibp_ψ := inner_weakPartialL_testFunction_eq_neg_cf i₀ ψ₁ φ_base
    rw [hibp_ψ, neg_ne_zero] at hφ_ne
    have hvalψ : TauCeti.W1p.value ψ₁ = TauCeti.Wkp.value 2 ψ₀ := by
      dsimp only [ψ₁]; rw [TauCeti.Wkp.value_lowerOrder_one]
    have hvalw : TauCeti.Wkp.value 2 (w₀ i₀) = TauCeti.testFunctionLp (mu := volume) 2
        (LineDeriv.lineDerivOp (EuclideanSpace.single i₀ (1 : ℝ)) φ_base) := by
      dsimp only [w₀]; rw [TauCeti.Wkp.value_ofTestFunctionₗ]
    rw [← hvalψ, hvalw]
    exact hφ_ne
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hc_ne (by
    have hzero : TauCeti.Wkp.value 2 (w₀ i₀) = 0 := by
      rw [h0, Pi.zero_apply, ← TauCeti.Wkp.valueL_apply, map_zero]
    simp [hzero])
  exact ⟨k₀, m_next, oneLp, φ_base, w₀, hone_ae, hk₀_lt_m, hk₀_min, hμ_eq, hμ_pos, hμ_lt,
    hμ_mono, fun _ ↦ rfl, hw₀_bc, hw₀_cf, hc_ne, hw₀_ne⟩

end SpectralSeed

section ModalDuhamel

private lemma ks_modal_inner_laplacian {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne) (k : ℕ)
    (u_s : TauCeti.Wkp volume Ω 2 4)
    (hu_bc : TauCeti.Wkp.firstOrder 3 u_s ∈ TauCeti.w1p0Submodule volume Ω 2) :
    ⟪D.basis k, TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 u_s)⟫_ℝ =
      -(D.eigval k) * ⟪D.basis k, TauCeti.Wkp.value 4 u_s⟫_ℝ := by
  let f₂ : TauCeti.Wkp volume Ω 2 2 := TauCeti.Wkp.lowerOrderIter (by omega : 2 ≤ 4) u_s
  have hf₂_eq := lowerOrder_lowerOrderIter_eq_firstOrder_cf u_s
  have h1 := PDE.inner_weakLaplacianL_value_eq_neg_inner_gradient f₂ (D.eigfunW1 k)
  rw [← PDE.value_weakLaplacianWkpL 2 u_s, D.basis_val k] at h1
  have h2 := D.eigfun_weak_inner k ⟨TauCeti.Wkp.lowerOrder 1 f₂, hf₂_eq ▸ hu_bc⟩
  rw [TauCeti.Wkp.value_lowerOrder_one, TauCeti.Wkp.value_lowerOrderIter] at h2
  have h1' : ⟪TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 u_s), D.basis k⟫_ℝ =
      -⟪TauCeti.W1p.gradient (↑(⟨TauCeti.Wkp.lowerOrder 1 f₂, hf₂_eq ▸ hu_bc⟩ :
          TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (D.eigfunW1 k : TauCeti.W1p volume Ω 2)⟫_ℝ := h1
  have hcomm1 : ⟪D.basis k, TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 u_s)⟫_ℝ =
      ⟪TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 u_s), D.basis k⟫_ℝ :=
    real_inner_comm _ _
  have hcomm2 : ⟪TauCeti.W1p.gradient (↑(⟨TauCeti.Wkp.lowerOrder 1 f₂, hf₂_eq ▸ hu_bc⟩ :
          TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (D.eigfunW1 k : TauCeti.W1p volume Ω 2)⟫_ℝ =
      ⟪TauCeti.W1p.gradient (D.eigfunW1 k : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (↑(⟨TauCeti.Wkp.lowerOrder 1 f₂, hf₂_eq ▸ hu_bc⟩ :
          TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)⟫_ℝ :=
    real_inner_comm _ _
  linarith [hcomm1, h1', hcomm2, h2]

private lemma ks_modal_inner_bilaplacian {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne) (k : ℕ)
    (u_s : TauCeti.Wkp volume Ω 2 4)
    (hu_bc1 : TauCeti.Wkp.firstOrder 3 u_s ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hu_bc2 : TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 u_s) ∈
      TauCeti.w1p0Submodule volume Ω 2) :
    ⟪D.basis k, TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 u_s)⟫_ℝ =
      (D.eigval k) ^ 2 * ⟪D.basis k, TauCeti.Wkp.value 4 u_s⟫_ℝ := by
  let Δu : TauCeti.Wkp volume Ω 2 2 := PDE.weakLaplacianWkpL 2 u_s
  have h1 := PDE.inner_weakLaplacianL_value_eq_neg_inner_gradient Δu (D.eigfunW1 k)
  rw [D.basis_val k] at h1
  have h2 := D.eigfun_weak_inner k ⟨TauCeti.Wkp.lowerOrder 1 Δu, hu_bc2⟩
  rw [TauCeti.Wkp.value_lowerOrder_one] at h2
  have hlap := ks_modal_inner_laplacian D k u_s hu_bc1
  have h1' : ⟪TauCeti.Wkp.weakLaplacianL Δu, D.basis k⟫_ℝ =
      -⟪TauCeti.W1p.gradient (↑(⟨TauCeti.Wkp.lowerOrder 1 Δu, hu_bc2⟩ :
          TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (D.eigfunW1 k : TauCeti.W1p volume Ω 2)⟫_ℝ := h1
  have hcomm1 : ⟪D.basis k, TauCeti.Wkp.weakLaplacianL Δu⟫_ℝ =
      ⟪TauCeti.Wkp.weakLaplacianL Δu, D.basis k⟫_ℝ :=
    real_inner_comm _ _
  have hcomm2 : ⟪TauCeti.W1p.gradient (↑(⟨TauCeti.Wkp.lowerOrder 1 Δu, hu_bc2⟩ :
          TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (D.eigfunW1 k : TauCeti.W1p volume Ω 2)⟫_ℝ =
      ⟪TauCeti.W1p.gradient (D.eigfunW1 k : TauCeti.W1p volume Ω 2),
        TauCeti.W1p.gradient (↑(⟨TauCeti.Wkp.lowerOrder 1 Δu, hu_bc2⟩ :
          TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)⟫_ℝ :=
    real_inner_comm _ _
  have heq : ⟪D.basis k, TauCeti.Wkp.weakLaplacianL Δu⟫_ℝ =
      -D.eigval k * ⟪D.basis k, TauCeti.Wkp.value 2 Δu⟫_ℝ := by
    linarith [hcomm1, h1', hcomm2, h2]
  change ⟪D.basis k, TauCeti.Wkp.weakLaplacianL Δu⟫_ℝ = _
  rw [heq, hlap]
  ring

private lemma intervalIntegrable_ksNonlinearity_modal {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2} {u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hsol : IsRegularKSSolution hn hn7 hΩ u₀ u u_t)
    (j : Fin n) (k : ℕ) {T₁ : ℝ} (hT₁ : 0 < T₁) :
    IntervalIntegrable
      (fun s ↦ ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ) volume 0 T₁ ∧
    ∀ t ∈ Icc 0 T₁,
      ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j⟫_ℝ =
        Real.exp (-((D.eigval k) ^ 2 - D.eigval k) * t) *
            ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ j)⟫_ℝ -
          ∫ s in (0 : ℝ)..t, Real.exp (-((D.eigval k) ^ 2 - D.eigval k) * (t - s)) *
            ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T₁)) := isFiniteMeasure_Ioo_cf 0 T₁
  let H := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  let μ_k : ℝ := (D.eigval k) ^ 2 - D.eigval k
  let P : ℝ → H := fun t ↦ TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j
  let c_k : ℝ → ℝ := fun t ↦ ⟪D.basis k, P t⟫_ℝ
  let g_k : ℝ → ℝ := fun s ↦ ⟪D.basis k, u_t s j⟫_ℝ
  have hut_int : IntervalIntegrable (fun s ↦ u_t s j) volume 0 T₁ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁.le).mpr
      ((hsol.memLp_two_dt_Ioo j T₁).integrable one_le_two)
  have hg_int : IntervalIntegrable g_k volume 0 T₁ := by
    have hg_ioo : IntegrableOn g_k (Ioo 0 T₁) := by
      have hi := (innerSL ℝ (D.basis k)).integrable_comp
        ((hsol.memLp_two_dt_Ioo j T₁).integrable one_le_two)
      refine hi.congr (Eventually.of_forall fun s ↦ ?_)
      change (innerSL ℝ (D.basis k)) (u_t s j) = g_k s
      rw [innerSL_apply_apply]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁.le).mpr hg_ioo
  have hc0 : c_k 0 = ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ j)⟫_ℝ := by
    dsimp only [c_k, P]
    rw [intervalIntegral.integral_same, add_zero]
  have hc_eq : ∀ t ∈ Icc 0 T₁, c_k t = c_k 0 + ∫ s in (0 : ℝ)..t, g_k s := fun t ht ↦ by
    have hut_t : IntervalIntegrable (fun s ↦ u_t s j) volume 0 t :=
      hut_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT₁.le ▸ ht))
    have hcomm : ⟪D.basis k, ∫ s in (0 : ℝ)..t, u_t s j⟫_ℝ = ∫ s in (0 : ℝ)..t, g_k s := by
      have hid : (fun s ↦ (innerSL ℝ (D.basis k)) (u_t s j)) = g_k := funext fun s ↦ by
        rw [innerSL_apply_apply]
      rw [← hid, (innerSL ℝ (D.basis k)).intervalIntegral_comp_comm hut_t, innerSL_apply_apply]
    calc c_k t
        = ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ j) + ∫ s in (0 : ℝ)..t, u_t s j⟫_ℝ := rfl
      _ = ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ j)⟫_ℝ +
            ⟪D.basis k, ∫ s in (0 : ℝ)..t, u_t s j⟫_ℝ := inner_add_right _ _ _
      _ = c_k 0 + ∫ s in (0 : ℝ)..t, g_k s := by rw [hc0, hcomm]
  have hc_cont : ContinuousOn c_k (Icc 0 T₁) := by
    have hprim : ContinuousOn (fun t ↦ c_k 0 + ∫ s in (0 : ℝ)..t, g_k s) (Icc 0 T₁) :=
      continuousOn_const.add (by
        simpa only [uIcc_of_le hT₁.le] using
          intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc)
    exact hprim.congr fun t ht ↦ hc_eq t ht
  have hc_ac : AbsolutelyContinuousOnInterval c_k 0 T₁ := by
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ c_k 0 + ∫ s in (0 : ℝ)..t, g_k s) 0 T₁ :=
      (contDiffOn_const.absolutelyContinuousOnInterval).add
        (hg_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    have hsub : Set.EqOn (fun t ↦ c_k 0 + ∫ s in (0 : ℝ)..t, g_k s) c_k (uIcc 0 T₁) := by
      intro t ht
      rw [uIcc_of_le hT₁.le] at ht
      exact (hc_eq t ht).symm
    exact hac.congr hsub
  have hae_pde := (ae_restrict_iff' measurableSet_Ioi).mp
    ((hsol.dirichlet_u j).and ((hsol.dirichlet_laplacian j).and
      ((hsol.bochner_ftc j).and (hsol.pde_ae j))))
  let r_k : ℝ → ℝ := fun s ↦ -(g_k s + μ_k * c_k s)
  have hr_int : IntervalIntegrable r_k volume 0 T₁ :=
    (hg_int.add ((hc_cont.intervalIntegrable_of_Icc hT₁.le).const_mul μ_k)).neg
  have hr_ae : ∀ᵐ s, s ∈ Ioo 0 T₁ →
      ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ = r_k s := by
    filter_upwards [hae_pde] with s hs hs_mem
    rcases hs hs_mem.1 with ⟨hbc1, hbc2, hftc, hpde⟩
    have h0 : ⟪D.basis k, u_t s j +
        TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j)) +
        TauCeti.Wkp.value 2 (PDE.weakLaplacianWkpL 2 (u s j)) +
        ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ = 0 := by
      rw [hpde, inner_zero_right]
    rw [inner_add_right, inner_add_right, inner_add_right,
      ks_modal_inner_bilaplacian D k (u s j) hbc1 hbc2,
      ks_modal_inner_laplacian D k (u s j) hbc1, hftc] at h0
    dsimp only [r_k, g_k, μ_k, c_k, P]
    linarith
  have hnl_int : IntervalIntegrable
      (fun s ↦ ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ) volume 0 T₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁.le]
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁.le).mp hr_int).congr_fun_ae ?_
    exact (ae_restrict_iff' measurableSet_Ioo).mpr
      (hr_ae.mono fun s hs hs_mem ↦ (hs hs_mem).symm)
  refine ⟨hnl_int, fun t ht ↦ ?_⟩
  have hsub_t : uIcc 0 t ⊆ uIcc 0 T₁ := uIcc_subset_uIcc_left (uIcc_of_le hT₁.le ▸ ht)
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (μ_k * s)) 0 t :=
    (Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  have hφ_ac : AbsolutelyContinuousOnInterval (fun s ↦ Real.exp (μ_k * s) * c_k s) 0 t :=
    hexp_ac.mul (hc_ac.mono hsub_t)
  have hd_φ : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (fun r ↦ Real.exp (μ_k * r) * c_k r)
        (Real.exp (μ_k * s) * (g_k s + μ_k * c_k s)) s := by
    filter_upwards [hg_int.ae_hasDerivAt_integral, Measure.ae_ne volume t,
      Measure.ae_ne volume 0] with s hs_int hst hs0 hs_mem
    rw [uIoc_of_le ht.1] at hs_mem
    have hs_oo : s ∈ Ioo 0 T₁ :=
      ⟨lt_of_le_of_ne hs_mem.1.le hs0.symm, (lt_of_le_of_ne hs_mem.2 hst).trans_le ht.2⟩
    have hs_uIcc : s ∈ uIcc 0 T₁ := uIcc_of_le hT₁.le ▸ Ioo_subset_Icc_self hs_oo
    have hd_int := hs_int hs_uIcc 0 left_mem_uIcc
    have hd_c : HasDerivAt c_k (g_k s) s := by
      have hev : (fun r ↦ c_k 0 + ∫ τ in (0 : ℝ)..r, g_k τ) =ᶠ[𝓝 s] c_k := by
        filter_upwards [Ioo_mem_nhds hs_oo.1 hs_oo.2] with r hr
        exact (hc_eq r (Ioo_subset_Icc_self hr)).symm
      have hadd := ((hasDerivAt_const s (c_k 0)).add hd_int).congr_deriv (zero_add _)
      exact hadd.congr_of_eventuallyEq hev.symm
    have hd_exp : HasDerivAt (fun r ↦ Real.exp (μ_k * r)) (μ_k * Real.exp (μ_k * s)) s := by
      have hmul : HasDerivAt (fun r : ℝ ↦ μ_k * r) μ_k s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul μ_k
      simpa only [mul_comm (Real.exp _)] using hmul.exp
    exact (hd_exp.mul hd_c).congr_deriv (by ring)
  have hftc_φ := hφ_ac.integral_eq_sub_of_ae_hasDerivAt hd_φ
  have hint_eq : ∫ s in (0 : ℝ)..t, Real.exp (μ_k * s) * (g_k s + μ_k * c_k s) =
      -∫ s in (0 : ℝ)..t, Real.exp (μ_k * s) *
        ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hr_ae, Measure.ae_ne volume t, Measure.ae_ne volume 0]
      with s hs hst hs0 hs_mem
    rw [uIoc_of_le ht.1] at hs_mem
    have hs_oo : s ∈ Ioo 0 T₁ :=
      ⟨lt_of_le_of_ne hs_mem.1.le hs0.symm, (lt_of_le_of_ne hs_mem.2 hst).trans_le ht.2⟩
    have h1 := hs hs_oo
    dsimp only [r_k] at h1
    rw [h1]
    ring
  rw [hint_eq, mul_zero, Real.exp_zero, one_mul] at hftc_φ
  have hmul := congrArg (fun z ↦ Real.exp (-μ_k * t) * z) hftc_φ
  have hrew_int : Real.exp (-μ_k * t) *
      (-∫ s in (0 : ℝ)..t, Real.exp (μ_k * s) *
        ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ) =
      -∫ s in (0 : ℝ)..t, Real.exp (-μ_k * (t - s)) *
        ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ := by
    rw [mul_neg, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hrew_int, mul_sub, ← mul_assoc, ← Real.exp_add] at hmul
  have hexp0 : -μ_k * t + μ_k * t = 0 := by ring
  rw [hexp0, Real.exp_zero, one_mul] at hmul
  have hres : c_k t = Real.exp (-μ_k * t) * c_k 0 -
      ∫ s in (0 : ℝ)..t, Real.exp (-μ_k * (t - s)) *
        ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) j⟫_ℝ := by linarith
  rw [hc0] at hres
  exact hres

end ModalDuhamel

section CounterexampleProof

private lemma sum_inner_sq_le_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ℕ ℝ E) (M : ℕ) (x : E) :
    ∑ k ∈ Finset.range M, ⟪x, b k⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hhas : HasSum (fun k ↦ ⟪x, b k⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
    have h := b.hasSum_inner_mul_inner x x
    rw [real_inner_self_eq_norm_sq] at h
    exact h.congr_fun fun k ↦ by rw [real_inner_comm (b k) x, sq]
  exact sum_le_hasSum (Finset.range M) (fun k _ ↦ sq_nonneg _) hhas

private lemma cauchy_schwarz_finset_abs_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |∑ k ∈ s, a k * b k| ≤ Real.sqrt (∑ k ∈ s, a k ^ 2) * Real.sqrt (∑ k ∈ s, b k ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hsq : |∑ k ∈ s, a k * b k| ^ 2 ≤
      (Real.sqrt (∑ k ∈ s, a k ^ 2) * Real.sqrt (∑ k ∈ s, b k ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hcs
  have hrhs_nn : 0 ≤ Real.sqrt (∑ k ∈ s, a k ^ 2) * Real.sqrt (∑ k ∈ s, b k ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (∑ k ∈ s, a k * b k)]

private lemma exp_tail_decay_choice {δ_gap M_tail abs_c : ℝ} (hδ : 0 < δ_gap)
    (hc : 0 < abs_c) (hm : 0 ≤ M_tail) :
    Real.exp (-δ_gap * max 1 ((4 * (M_tail + 1) / abs_c) / δ_gap)) * M_tail ≤ abs_c / 4 := by
  let M' : ℝ := M_tail + 1
  have hM' : 0 < M' := by linarith
  let t₀ : ℝ := max 1 ((4 * M' / abs_c) / δ_gap)
  have hge : 4 * M' / abs_c ≤ δ_gap * t₀ := by
    have h1 := le_max_right (1 : ℝ) ((4 * M' / abs_c) / δ_gap)
    have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at h2
  have hdt_pos : 0 < δ_gap * t₀ := lt_of_lt_of_le (by positivity) hge
  have hexp_inv : Real.exp (-δ_gap * t₀) ≤ (δ_gap * t₀)⁻¹ := by
    have hadd := Real.add_one_le_exp (δ_gap * t₀)
    have hle : δ_gap * t₀ ≤ Real.exp (δ_gap * t₀) := by linarith
    rw [show -δ_gap * t₀ = -(δ_gap * t₀) by ring, Real.exp_neg]
    exact inv_anti₀ hdt_pos hle
  have hinv_le : (δ_gap * t₀)⁻¹ ≤ abs_c / (4 * M') := by
    have hdiv : (4 * M' / abs_c)⁻¹ = abs_c / (4 * M') := inv_div _ _
    exact hdiv ▸ inv_anti₀ (by positivity) hge
  have hprod_le : M_tail ≤ M' := by dsimp only [M']; linarith
  calc Real.exp (-δ_gap * t₀) * M_tail
      ≤ (abs_c / (4 * M')) * M' :=
        mul_le_mul (hexp_inv.trans hinv_le) hprod_le hm (by positivity)
    _ = abs_c / 4 := by field_simp [hM'.ne']

private lemma ksNonlinearityLp_norm_le_bilaplacian_sq_sum {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (ha_ge1 : 1 ≤ PDE.boxSteklovConst l₀ l₁)
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {C_s : ℝ} (hCs : C_s = navierSupConst hn hn7 hΩ)
    (u_s : Fin n → TauCeti.Wkp volume Ω 2 4)
    (hbc1 : ∀ i, TauCeti.Wkp.firstOrder 3 (u_s i) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hbc2 : ∀ i, TauCeti.Wkp.lowerOrder 1 (PDE.weakLaplacianWkpL 2 (u_s i)) ∈
      TauCeti.w1p0Submodule volume Ω 2)
    (i₀ : Fin n) :
    ‖ksNonlinearityLp hn hn7 hΩ u_s i₀‖ ≤
      C_s * ∑ i : Fin n, ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ ^ 2 := by
  have hCs_nn : 0 ≤ C_s := hCs ▸ navierSupConst_nonneg hn hn7 hΩ
  have h1 := norm_ksNonlinearityLp_le hn hn7 hΩ u_s hbc1 hbc2 i₀
  rw [← hCs] at h1
  have hstek := (steklov_navier_vector_sum (by omega : 0 < n) hl hsub u_s hbc1 hbc2).2.2.2.2.2
  have hgrad_le : ∑ i : Fin n, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ^ 2 ≤
      ∑ i : Fin n, ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ ^ 2 := by
    have ha3 : 1 ≤ PDE.boxSteklovConst l₀ l₁ ^ 3 := one_le_pow₀ ha_ge1
    calc ∑ i : Fin n, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ^ 2
        = 1 * ∑ i : Fin n,
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ^ 2 := (one_mul _).symm
      _ ≤ PDE.boxSteklovConst l₀ l₁ ^ 3 * ∑ i : Fin n,
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ha3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ ∑ i : Fin n,
            ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ ^ 2 := hstek
  have ham : ∑ i : Fin n, C_s * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ *
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ≤
      C_s * ∑ i : Fin n, (‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ ^ 2 +
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ^ 2) / 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hineq : ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ *
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ≤
        (‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ ^ 2 +
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ -
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖)]
    calc C_s * ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ *
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖
        = C_s * (‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ *
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖) := mul_assoc _ _ _
      _ ≤ C_s * ((‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ ^ 2 +
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hineq hCs_nn
  have hsplit : ∑ i : Fin n,
        (‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ ^ 2 +
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ^ 2) / 2 =
      (∑ i : Fin n, ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u_s i))‖ ^ 2 +
        ∑ i : Fin n, ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 3 (u_s i))‖ ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
  refine h1.trans (ham.trans ?_)
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (by linarith) hCs_nn

private lemma modal_linear_tail_bound {n : ℕ} {hn : 2 ≤ n}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
    (oneLp y₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {μ : ℕ → ℝ} {k₀ m_next M : ℕ} {t t₀ ε c_ψ : ℝ}
    (hε : 0 < ε) (ht_nn : 0 ≤ t) (ht₀ : t₀ ≤ t)
    (hδ_nn : 0 ≤ μ m_next - μ k₀)
    (hμ_mono : ∀ k, m_next ≤ k → μ m_next ≤ μ k)
    (ht₀_dec : Real.exp (-(μ m_next - μ k₀) * t₀) * (‖oneLp‖ * ‖y₀‖) ≤ |c_ψ| / 4) :
    |∑ k ∈ Finset.Ico m_next M,
        ⟪oneLp, D.basis k⟫_ℝ * (Real.exp (-μ k * t) * (ε * ⟪D.basis k, y₀⟫_ℝ))| ≤
      (ε * Real.exp (-μ k₀ * t)) * (|c_ψ| / 4) := by
  let α : ℕ → ℝ := fun k ↦ ⟪oneLp, D.basis k⟫_ℝ
  let δ_gap : ℝ := μ m_next - μ k₀
  have hrew : ∑ k ∈ Finset.Ico m_next M,
        α k * (Real.exp (-μ k * t) * (ε * ⟪D.basis k, y₀⟫_ℝ)) =
      ε * ∑ k ∈ Finset.Ico m_next M, (α k * Real.exp (-μ k * t)) * ⟪D.basis k, y₀⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, abs_mul, abs_of_pos hε]
  have hcs := cauchy_schwarz_finset_abs_le (Finset.Ico m_next M)
    (fun k ↦ α k * Real.exp (-μ k * t)) (fun k ↦ ⟪D.basis k, y₀⟫_ℝ)
  have hIco_sub : Finset.Ico m_next M ⊆ Finset.range M :=
    fun _ hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have ha_bd : ∑ k ∈ Finset.Ico m_next M, (α k * Real.exp (-μ k * t)) ^ 2 ≤
      Real.exp (-μ m_next * t) ^ 2 * ‖oneLp‖ ^ 2 := by
    have hterm : ∀ k ∈ Finset.Ico m_next M, (α k * Real.exp (-μ k * t)) ^ 2 ≤
        Real.exp (-μ m_next * t) ^ 2 * α k ^ 2 := fun k hk ↦ by
      have hμ_le := hμ_mono k (Finset.mem_Ico.mp hk).1
      have hexp_le : Real.exp (-μ k * t) ≤ Real.exp (-μ m_next * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hsq : Real.exp (-μ k * t) ^ 2 ≤ Real.exp (-μ m_next * t) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2
      calc (α k * Real.exp (-μ k * t)) ^ 2 = Real.exp (-μ k * t) ^ 2 * α k ^ 2 := by ring
        _ ≤ Real.exp (-μ m_next * t) ^ 2 * α k ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hbes : ∑ k ∈ Finset.Ico m_next M, α k ^ 2 ≤ ‖oneLp‖ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub
        fun _ _ _ ↦ sq_nonneg _).trans (sum_inner_sq_le_norm_sq D.basis M oneLp)
    exact (Finset.sum_le_sum hterm).trans
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hbes (sq_nonneg _)))
  have hb_bd : ∑ k ∈ Finset.Ico m_next M, ⟪D.basis k, y₀⟫_ℝ ^ 2 ≤ ‖y₀‖ ^ 2 := by
    have hrew2 : ∀ k, ⟪D.basis k, y₀⟫_ℝ ^ 2 = ⟪y₀, D.basis k⟫_ℝ ^ 2 :=
      fun k ↦ by rw [real_inner_comm]
    simp_rw [hrew2]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hIco_sub
      fun _ _ _ ↦ sq_nonneg _).trans (sum_inner_sq_le_norm_sq D.basis M _)
  have ha_sqrt : Real.sqrt (∑ k ∈ Finset.Ico m_next M, (α k * Real.exp (-μ k * t)) ^ 2) ≤
      Real.exp (-μ m_next * t) * ‖oneLp‖ := by
    refine (Real.sqrt_le_sqrt ha_bd).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le,
      Real.sqrt_sq (norm_nonneg _)]
  have hb_sqrt : Real.sqrt (∑ k ∈ Finset.Ico m_next M, ⟪D.basis k, y₀⟫_ℝ ^ 2) ≤ ‖y₀‖ :=
    (Real.sqrt_le_sqrt hb_bd).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hsplit_exp : Real.exp (-μ m_next * t) = Real.exp (-μ k₀ * t) * Real.exp (-δ_gap * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [δ_gap]; ring
  have hgap_exp : Real.exp (-δ_gap * t) ≤ Real.exp (-δ_gap * t₀) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hstep1 : ε * |∑ k ∈ Finset.Ico m_next M, (α k * Real.exp (-μ k * t)) * ⟪D.basis k, y₀⟫_ℝ| ≤
      ε * (Real.exp (-μ m_next * t) * (‖oneLp‖ * ‖y₀‖)) := by
    refine mul_le_mul_of_nonneg_left (hcs.trans ?_) hε.le
    exact (mul_le_mul ha_sqrt hb_sqrt (Real.sqrt_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).trans_eq (mul_assoc _ _ _)
  refine hstep1.trans ?_
  rw [hsplit_exp, mul_assoc (Real.exp (-μ k₀ * t)), ← mul_assoc ε]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hgap_exp
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ht₀_dec) (by positivity)

private lemma modal_nonlin_tail_bound {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (ha_ge1 : 1 ≤ PDE.boxSteklovConst l₀ l₁)
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
    {C_s : ℝ} (hCs : C_s = navierSupConst hn hn7 hΩ)
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2} {u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4}
    {u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hsol : IsRegularKSSolution hn hn7 hΩ u₀ u u_t)
    (oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {μ : ℕ → ℝ} (hμ_nn : ∀ k, 0 ≤ μ k) {T₁ t : ℝ} (ht_nn : 0 ≤ t) (ht_le : t ≤ T₁)
    (i₀ : Fin n) (M : ℕ)
    (hnl_int : ∀ k : ℕ, IntervalIntegrable
      (fun s ↦ ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ) volume 0 T₁) :
    |∑ k ∈ Finset.range M, ⟪oneLp, D.basis k⟫_ℝ * ∫ s in (0 : ℝ)..t,
        Real.exp (-μ k * (t - s)) *
          ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ| ≤
      (‖oneLp‖ * C_s) * ∫ s in (0 : ℝ)..T₁, ∑ i : Fin n,
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s i))‖ ^ 2 := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T₁)) := isFiniteMeasure_Ioo_cf 0 T₁
  have hT₁_nn : 0 ≤ T₁ := ht_nn.trans ht_le
  have hCs_nn : 0 ≤ C_s := hCs ▸ navierSupConst_nonneg hn hn7 hΩ
  have hsub_t : uIcc 0 t ⊆ uIcc 0 T₁ := by
    rw [uIcc_of_le ht_nn, uIcc_of_le hT₁_nn]
    exact Icc_subset_Icc_right ht_le
  let B_op : TauCeti.Wkp volume Ω 2 4 →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    TauCeti.Wkp.weakLaplacianL.comp (PDE.weakLaplacianWkpL 2)
  let B_env : ℝ → ℝ := fun s ↦ C_s * ∑ i : Fin n, ‖B_op (u s i)‖ ^ 2
  have hB_int : IntervalIntegrable B_env volume 0 T₁ := by
    have h_each : ∀ i : Fin n, IntervalIntegrable (fun s ↦ ‖B_op (u s i)‖ ^ 2) volume 0 T₁ :=
      fun i ↦ by
        have hmem := B_op.comp_memLp' (hsol.memLp_two_h4_Ioo i T₁)
        have hint := (hmem.integrable_inner hmem).congr
          (Eventually.of_forall fun s ↦ real_inner_self_eq_norm_sq (B_op (u s i)))
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT₁_nn).mpr hint
    have hsum_eq : (fun s ↦ ∑ i : Fin n, ‖B_op (u s i)‖ ^ 2) =
        ∑ i ∈ Finset.univ, fun s ↦ ‖B_op (u s i)‖ ^ 2 := by
      ext s; simp
    exact (hsum_eq ▸ IntervalIntegrable.sum Finset.univ fun i _ ↦ h_each i).const_mul C_s
  have hae_bc := (ae_restrict_iff' measurableSet_Ioi).mp
    ((ae_all_iff.mpr hsol.dirichlet_u).and (ae_all_iff.mpr hsol.dirichlet_laplacian))
  have hnl_bd_ae : ∀ᵐ s, s ∈ Ioo 0 T₁ →
      ‖ksNonlinearityLp hn hn7 hΩ (u s) i₀‖ ≤ B_env s := by
    filter_upwards [hae_bc] with s hs hs_mem
    rcases hs hs_mem.1 with ⟨hbc1, hbc2⟩
    exact ksNonlinearityLp_norm_le_bilaplacian_sq_sum hn hn7 hl hsub ha_ge1 hΩ hCs
      (u s) hbc1 hbc2 i₀
  have hint_term : ∀ k : ℕ, IntervalIntegrable (fun s ↦
      ⟪oneLp, D.basis k⟫_ℝ * (Real.exp (-μ k * (t - s)) *
        ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ)) volume 0 t := fun k ↦
    (((hnl_int k).mono_set hsub_t).continuousOn_mul
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn)).const_mul _
  have hpull : ∑ k ∈ Finset.range M, ⟪oneLp, D.basis k⟫_ℝ * ∫ s in (0 : ℝ)..t,
        Real.exp (-μ k * (t - s)) * ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range M, ⟪oneLp, D.basis k⟫_ℝ *
        (Real.exp (-μ k * (t - s)) * ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ) := by
    have hcongr : ∀ k : ℕ, ⟪oneLp, D.basis k⟫_ℝ * ∫ s in (0 : ℝ)..t,
          Real.exp (-μ k * (t - s)) * ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ =
        ∫ s in (0 : ℝ)..t, ⟪oneLp, D.basis k⟫_ℝ * (Real.exp (-μ k * (t - s)) *
          ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ) :=
      fun k ↦ (intervalIntegral.integral_const_mul _ _).symm
    simp_rw [hcongr]
    exact (intervalIntegral.integral_finsetSum fun k _ ↦ hint_term k).symm
  rw [hpull]
  let f_M : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range M, ⟪oneLp, D.basis k⟫_ℝ *
    (Real.exp (-μ k * (t - s)) * ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ)
  have hf_M_int : IntervalIntegrable f_M volume 0 t := by
    have hsum_eq : f_M = ∑ k ∈ Finset.range M, fun s ↦ ⟪oneLp, D.basis k⟫_ℝ *
        (Real.exp (-μ k * (t - s)) * ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ) := by
      ext s; simp [f_M]
    exact hsum_eq ▸ IntervalIntegrable.sum (Finset.range M) fun k _ ↦ hint_term k
  have habs_int : |∫ s in (0 : ℝ)..t, f_M s| ≤ ∫ s in (0 : ℝ)..t, |f_M s| := by
    have h := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (a := 0) (b := t) (f := f_M) ht_nn
    simp_rw [Real.norm_eq_abs] at h
    exact h
  have hae_le : ∀ᵐ s ∂volume.restrict (Ioc 0 t), |f_M s| ≤ ‖oneLp‖ * B_env s := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hnl_bd_ae, Measure.ae_ne volume t] with s hs_bd hst hs_mem
    have hs_oo : s ∈ Ioo 0 T₁ := ⟨hs_mem.1, (lt_of_le_of_ne hs_mem.2 hst).trans_le ht_le⟩
    have hrew_f : f_M s = ∑ k ∈ Finset.range M,
        (⟪oneLp, D.basis k⟫_ℝ * Real.exp (-μ k * (t - s))) *
          ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew_f]
    have hcs := cauchy_schwarz_finset_abs_le (Finset.range M)
      (fun k ↦ ⟪oneLp, D.basis k⟫_ℝ * Real.exp (-μ k * (t - s)))
      (fun k ↦ ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ)
    have ha_bd : ∑ k ∈ Finset.range M,
          (⟪oneLp, D.basis k⟫_ℝ * Real.exp (-μ k * (t - s))) ^ 2 ≤ ‖oneLp‖ ^ 2 := by
      have hterm : ∀ k ∈ Finset.range M,
          (⟪oneLp, D.basis k⟫_ℝ * Real.exp (-μ k * (t - s))) ^ 2 ≤
            ⟪oneLp, D.basis k⟫_ℝ ^ 2 := fun k _ ↦ by
        have hexp_le1 : Real.exp (-μ k * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hμ_nn k, hs_mem.2])
        have hexp_sq : Real.exp (-μ k * (t - s)) ^ 2 ≤ 1 :=
          pow_le_one₀ (Real.exp_pos _).le hexp_le1
        calc (⟪oneLp, D.basis k⟫_ℝ * Real.exp (-μ k * (t - s))) ^ 2
            = ⟪oneLp, D.basis k⟫_ℝ ^ 2 * Real.exp (-μ k * (t - s)) ^ 2 := by ring
          _ ≤ ⟪oneLp, D.basis k⟫_ℝ ^ 2 * 1 := mul_le_mul_of_nonneg_left hexp_sq (sq_nonneg _)
          _ = ⟪oneLp, D.basis k⟫_ℝ ^ 2 := mul_one _
      exact (Finset.sum_le_sum hterm).trans (sum_inner_sq_le_norm_sq D.basis M oneLp)
    have hb_bd : ∑ k ∈ Finset.range M,
          ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ ^ 2 ≤
        ‖ksNonlinearityLp hn hn7 hΩ (u s) i₀‖ ^ 2 := by
      have hrew2 : ∀ k, ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ ^ 2 =
          ⟪ksNonlinearityLp hn hn7 hΩ (u s) i₀, D.basis k⟫_ℝ ^ 2 :=
        fun k ↦ by rw [real_inner_comm]
      simp_rw [hrew2]
      exact sum_inner_sq_le_norm_sq D.basis M _
    have ha_sq := (Real.sqrt_le_sqrt ha_bd).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hb_sq := (Real.sqrt_le_sqrt hb_bd).trans_eq (Real.sqrt_sq (norm_nonneg _))
    exact hcs.trans ((mul_le_mul ha_sq hb_sq (Real.sqrt_nonneg _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hs_bd hs_oo) (norm_nonneg _)))
  have hint_mono1 : ∫ s in (0 : ℝ)..t, |f_M s| ≤ ∫ s in (0 : ℝ)..t, ‖oneLp‖ * B_env s := by
    rw [intervalIntegral.integral_of_le ht_nn, intervalIntegral.integral_of_le ht_nn]
    exact MeasureTheory.integral_mono_ae hf_M_int.abs.1
      ((hB_int.mono_set hsub_t).const_mul _).1 hae_le
  have hB_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 T₁)] fun s ↦ ‖oneLp‖ * B_env s :=
    Eventually.of_forall fun _ ↦
      mul_nonneg (norm_nonneg _) (mul_nonneg hCs_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hint_mono2 : ∫ s in (0 : ℝ)..t, ‖oneLp‖ * B_env s ≤
      ∫ s in (0 : ℝ)..T₁, ‖oneLp‖ * B_env s :=
    intervalIntegral.integral_mono_interval le_rfl ht_nn ht_le hB_nn (hB_int.const_mul _)
  have hrewB : ∫ s in (0 : ℝ)..T₁, ‖oneLp‖ * B_env s =
      (‖oneLp‖ * C_s) * ∫ s in (0 : ℝ)..T₁,
        ∑ i : Fin n, ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s i))‖ ^ 2 := by
    have hfun : (fun s ↦ ‖oneLp‖ * B_env s) =
        fun s ↦ (‖oneLp‖ * C_s) * ∑ i : Fin n, ‖B_op (u s i)‖ ^ 2 := by
      ext s; dsimp only [B_env]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    rfl
  exact (habs_int.trans (hint_mono1.trans hint_mono2)).trans_eq hrewB

private lemma isCurlFree_smul_wkp2_cf {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} (hε : 0 < ε) {w₀ : Fin n → TauCeti.Wkp volume Ω 2 2}
    (hw₀_ne : w₀ ≠ 0)
    (hw₀_bc : ∀ j : Fin n, TauCeti.Wkp.firstOrder 1 (w₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2)
    (hw₀_cf : IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (w₀ j)))
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2} (hu₀_eq : u₀ = fun j ↦ ε • w₀ j) :
    u₀ ≠ 0 ∧
    (∀ j : Fin n, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
    IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ∧
    ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 =
      ε ^ 2 * ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (w₀ j)‖ ^ 2 := by
  subst hu₀_eq
  let hfoL := TauCeti.Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1
  refine ⟨fun h0 ↦ hw₀_ne (funext fun j ↦ (smul_eq_zero.mp (congrFun h0 j)).resolve_left hε.ne'),
    fun j ↦ ?_, ?_, ?_⟩
  · rw [← TauCeti.Wkp.firstOrderL_apply, hfoL.map_smul, TauCeti.Wkp.firstOrderL_apply]
    exact Submodule.smul_mem _ ε (hw₀_bc j)
  · rw [isCurlFree_iff]
    intro i j
    have hsm : ∀ p q : Fin n,
        weakPartialL Ω q (TauCeti.Wkp.firstOrder 1 (ε • w₀ p)) =
          ε • weakPartialL Ω q (TauCeti.Wkp.firstOrder 1 (w₀ p)) := fun p q ↦ by
      rw [← TauCeti.Wkp.firstOrderL_apply, ← TauCeti.Wkp.firstOrderL_apply]
      exact ((weakPartialL Ω q).comp hfoL).map_smul ε (w₀ p)
    rw [hsm i j, hsm j i, (isCurlFree_iff.mp hw₀_cf) i j]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, norm_smul, Real.norm_of_nonneg hε.le, mul_pow]

private lemma ks_curlFree_primitive_nonzero_on_window_cf {n : ℕ} {hn : 2 ≤ n} {hn7 : n ≤ 7}
    {l₀ l₁ : Fin n → ℝ} (hl : ∀ i, l₀ i < l₁ i)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hsub : Ω ≤ TauCeti.PDE.openBox l₀ l₁)
    (ha_gt1 : 1 < PDE.boxSteklovConst l₀ l₁)
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty}
    (D : PDE.DirichletEigenbasis hn Ω hΩ hΩ_ne)
    (oneLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hone_ae : (oneLp : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun _ ↦ (1 : ℝ))
    {k₀ m_next : ℕ}
    (hk₀_min : ∀ k < k₀, ⟪oneLp, D.basis k⟫_ℝ = 0)
    (hμ_eq : ∀ k, k₀ ≤ k → k < m_next →
      (D.eigval k) ^ 2 - D.eigval k = (D.eigval k₀) ^ 2 - D.eigval k₀)
    (hμ_pos : 0 < (D.eigval k₀) ^ 2 - D.eigval k₀)
    (hμ_lt : (D.eigval k₀) ^ 2 - D.eigval k₀ < (D.eigval m_next) ^ 2 - D.eigval m_next)
    (hμ_mono : ∀ k, m_next ≤ k →
      (D.eigval m_next) ^ 2 - D.eigval m_next ≤ (D.eigval k) ^ 2 - D.eigval k)
    (i₀ : Fin n) (w₀ : Fin n → TauCeti.Wkp volume Ω 2 2)
    {θ C_s E_w₀ c_ψ K_nl L_low t₀ ε : ℝ}
    (hθ_eq : θ = 1 - 1 / PDE.boxSteklovConst l₀ l₁)
    (hCs_eq : C_s = navierSupConst hn hn7 hΩ)
    (hEw₀_eq : E_w₀ = ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (w₀ j)‖ ^ 2)
    (hcψ_eq : c_ψ = ∑ k ∈ Finset.range m_next,
      ⟪oneLp, D.basis k⟫_ℝ * ⟪D.basis k, TauCeti.Wkp.value 2 (w₀ i₀)⟫_ℝ)
    (hcψ_ne : c_ψ ≠ 0)
    (hKnl_eq : K_nl = ‖oneLp‖ * C_s * (2 / θ) * E_w₀)
    (hL_eq : L_low = |c_ψ| * Real.exp (-((D.eigval k₀) ^ 2 - D.eigval k₀) * (t₀ + 1)))
    (ht₀_pos : 0 < t₀) (hε_pos : 0 < ε)
    (ht₀_decay : Real.exp (-(((D.eigval m_next) ^ 2 - D.eigval m_next) -
        ((D.eigval k₀) ^ 2 - D.eigval k₀)) * t₀) *
      (‖oneLp‖ * ‖TauCeti.Wkp.value 2 (w₀ i₀)‖) ≤ |c_ψ| / 4)
    (hε_nl : ε * K_nl ≤ L_low / 4)
    {u₀ : Fin n → TauCeti.Wkp volume Ω 2 2} (hu₀_eq : u₀ = fun j ↦ ε • w₀ j)
    (u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
    (u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hsol : IsRegularKSSolution hn hn7 hΩ u₀ u u_t)
    (henergy_bd : ∫ s in (0 : ℝ)..(t₀ + 1), ∑ j : Fin n,
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j))‖ ^ 2 ≤
      (2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
        ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) :
    ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + 1)),
      ¬ IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 3 (u t j)) := by
  let μ : ℕ → ℝ := fun k ↦ (D.eigval k) ^ 2 - D.eigval k
  let α : ℕ → ℝ := fun k ↦ ⟪oneLp, D.basis k⟫_ℝ
  let T₁ : ℝ := t₀ + 1
  have hT₁ : 0 < T₁ := by linarith
  have hcψ_pos : 0 < |c_ψ| := abs_pos.mpr hcψ_ne
  have hCs_nn : 0 ≤ C_s := hCs_eq ▸ navierSupConst_nonneg hn hn7 hΩ
  have hμ_nn : ∀ k : ℕ, 0 ≤ μ k := fun k ↦ by
    have h1 := ha_gt1.trans_le (D.boxSteklovConst_le_eigval hl hsub k)
    dsimp only [μ]; nlinarith
  have hEu₀_eq : ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 = ε ^ 2 * E_w₀ := by
    rw [hu₀_eq, hEw₀_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, norm_smul, Real.norm_of_nonneg hε_pos.le, mul_pow]
  have henergy_aux : ∫ s in (0 : ℝ)..T₁, ∑ j : Fin n,
        ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j))‖ ^ 2 ≤
      (2 / θ) * (ε ^ 2 * E_w₀) := by
    rw [hθ_eq, ← hEu₀_eq]
    exact henergy_bd
  let P : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun t ↦ TauCeti.Wkp.value 2 (u₀ i₀) + ∫ s in (0 : ℝ)..t, u_t s i₀
  have hduhamel := fun k : ℕ ↦ intervalIntegrable_ksNonlinearity_modal D hsol i₀ k hT₁
  have hP_nonzero : ∀ t ∈ Ioo t₀ (t₀ + 1), ⟪oneLp, P t⟫_ℝ ≠ 0 := by
    intro t ht
    have ht_cc : t ∈ Icc 0 T₁ := ⟨ht₀_pos.le.trans ht.1.le, ht.2.le⟩
    have hc0_eq : ∀ k : ℕ, ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ i₀)⟫_ℝ =
        ε * ⟪D.basis k, TauCeti.Wkp.value 2 (w₀ i₀)⟫_ℝ := fun k ↦ by
      rw [hu₀_eq]
      dsimp only
      rw [← TauCeti.Wkp.valueL_apply, map_smul, TauCeti.Wkp.valueL_apply, real_inner_smul_right]
    have htail_M : ∀ M : ℕ, m_next ≤ M →
        |∑ k ∈ Finset.Ico m_next M,
            α k * (Real.exp (-μ k * t) * ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ i₀)⟫_ℝ)| ≤
          (ε * Real.exp (-μ k₀ * t)) * (|c_ψ| / 4) := fun M _ ↦ by
      have hsub_eq : ∑ k ∈ Finset.Ico m_next M,
            α k * (Real.exp (-μ k * t) * ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ i₀)⟫_ℝ) =
          ∑ k ∈ Finset.Ico m_next M, ⟪oneLp, D.basis k⟫_ℝ *
            (Real.exp (-μ k * t) * (ε * ⟪D.basis k, TauCeti.Wkp.value 2 (w₀ i₀)⟫_ℝ)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hc0_eq k]
      rw [hsub_eq]
      exact modal_linear_tail_bound D oneLp (TauCeti.Wkp.value 2 (w₀ i₀))
        hε_pos ht_cc.1 ht.1.le (sub_nonneg.mpr hμ_lt.le) hμ_mono ht₀_decay
    have hnl_M : ∀ M : ℕ,
        |∑ k ∈ Finset.range M, α k * ∫ s in (0 : ℝ)..t,
          Real.exp (-μ k * (t - s)) * ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ| ≤
          (ε * Real.exp (-μ k₀ * t)) * (|c_ψ| / 4) := fun M ↦ by
      have hnl_bd := modal_nonlin_tail_bound hn hn7 hl hsub ha_gt1.le D hCs_eq hsol oneLp hμ_nn
        ht_cc.1 ht.2.le i₀ M (fun k ↦ (hduhamel k).1)
      have hbd1 := mul_le_mul_of_nonneg_left henergy_aux (mul_nonneg (norm_nonneg oneLp) hCs_nn)
      have hrew_nl : (‖oneLp‖ * C_s) * ((2 / θ) * (ε ^ 2 * E_w₀)) = ε ^ 2 * K_nl := by
        rw [hKnl_eq]; ring
      have hlow_exp : L_low ≤ |c_ψ| * Real.exp (-μ k₀ * t) := by
        rw [hL_eq]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [ht.2, hμ_pos])) hcψ_pos.le
      calc |∑ k ∈ Finset.range M, α k * ∫ s in (0 : ℝ)..t,
              Real.exp (-μ k * (t - s)) * ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ|
          ≤ (‖oneLp‖ * C_s) * ∫ s in (0 : ℝ)..T₁, ∑ i : Fin n,
              ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s i))‖ ^ 2 := hnl_bd
        _ ≤ ε ^ 2 * K_nl := hbd1.trans_eq hrew_nl
        _ = ε * (ε * K_nl) := by ring
        _ ≤ ε * (L_low / 4) := mul_le_mul_of_nonneg_left hε_nl hε_pos.le
        _ ≤ ε * (|c_ψ| * Real.exp (-μ k₀ * t) / 4) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlow_exp (by norm_num)) hε_pos.le
        _ = (ε * Real.exp (-μ k₀ * t)) * (|c_ψ| / 4) := by ring
    have hlow_M : ∀ M : ℕ, m_next ≤ M →
        (ε * Real.exp (-μ k₀ * t)) * (|c_ψ| / 2) ≤
          |∑ k ∈ Finset.range M, α k * ⟪D.basis k, P t⟫_ℝ| := fun M hM ↦ by
      have hduh : ∑ k ∈ Finset.range M, α k * ⟪D.basis k, P t⟫_ℝ =
          (∑ k ∈ Finset.range M, α k * (Real.exp (-μ k * t) *
            ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ i₀)⟫_ℝ)) -
          (∑ k ∈ Finset.range M, α k * ∫ s in (0 : ℝ)..t,
            Real.exp (-μ k * (t - s)) * ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := (hduhamel k).2 t ht_cc
        change α k * ⟪D.basis k, P t⟫_ℝ = _
        dsimp only [P]
        rw [hk, mul_sub]
      have hsplit_lin : ∑ k ∈ Finset.range M, α k * (Real.exp (-μ k * t) *
            ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ i₀)⟫_ℝ) =
          (ε * Real.exp (-μ k₀ * t)) * c_ψ +
            ∑ k ∈ Finset.Ico m_next M, α k * (Real.exp (-μ k * t) *
              ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ i₀)⟫_ℝ) := by
        rw [← Finset.sum_range_add_sum_Ico _ hM]
        congr 1
        rw [hcψ_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hc0_eq k]
        by_cases hk0 : k < k₀
        · have hzero : ⟪oneLp, D.basis k⟫_ℝ = 0 := hk₀_min k hk0
          change ⟪oneLp, D.basis k⟫_ℝ * _ = _
          simp [hzero]
        · dsimp only [μ, α]
          rw [hμ_eq k (not_lt.mp hk0) (Finset.mem_range.mp hk)]
          ring
      rw [hduh, hsplit_lin]
      have htri1 := abs_sub_abs_le_abs_sub
        ((ε * Real.exp (-μ k₀ * t)) * c_ψ +
          ∑ k ∈ Finset.Ico m_next M, α k * (Real.exp (-μ k * t) *
            ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ i₀)⟫_ℝ))
        (∑ k ∈ Finset.range M, α k * ∫ s in (0 : ℝ)..t,
          Real.exp (-μ k * (t - s)) * ⟪D.basis k, ksNonlinearityLp hn hn7 hΩ (u s) i₀⟫_ℝ)
      have htri2 := abs_sub_abs_le_abs_add
        ((ε * Real.exp (-μ k₀ * t)) * c_ψ)
        (∑ k ∈ Finset.Ico m_next M, α k * (Real.exp (-μ k * t) *
          ⟪D.basis k, TauCeti.Wkp.value 2 (u₀ i₀)⟫_ℝ))
      have habs_main : |(ε * Real.exp (-μ k₀ * t)) * c_ψ| =
          (ε * Real.exp (-μ k₀ * t)) * |c_ψ| := by
        rw [abs_mul, abs_of_pos (mul_pos hε_pos (Real.exp_pos _))]
      linarith [htri1, htri2, habs_main, htail_M M hM, hnl_M M]
    have hhas : HasSum (fun k ↦ α k * ⟪D.basis k, P t⟫_ℝ) ⟪oneLp, P t⟫_ℝ :=
      D.basis.hasSum_inner_mul_inner oneLp (P t)
    have htend : Tendsto (fun M : ℕ ↦ |∑ k ∈ Finset.range M, α k * ⟪D.basis k, P t⟫_ℝ|)
        atTop (𝓝 |⟪oneLp, P t⟫_ℝ|) :=
      continuous_abs.continuousAt.tendsto.comp hhas.tendsto_sum_nat
    have hle_lim : (ε * Real.exp (-μ k₀ * t)) * (|c_ψ| / 2) ≤ |⟪oneLp, P t⟫_ℝ| :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (eventually_atTop.mpr ⟨m_next, hlow_M⟩)
    have hpos_lim : 0 < |⟪oneLp, P t⟫_ℝ| :=
      lt_of_lt_of_le (mul_pos (mul_pos hε_pos (Real.exp_pos _)) (by linarith)) hle_lim
    exact abs_pos.mp hpos_lim
  have hIoo_sub : Ioo t₀ (t₀ + 1) ⊆ Ioi 0 := fun _ ht ↦ ht₀_pos.trans ht.1
  have hftc_sub := ae_restrict_of_ae_restrict_of_subset hIoo_sub (hsol.bochner_ftc i₀)
  have hall_dir : ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + 1)),
      ∀ j : Fin n, TauCeti.Wkp.firstOrder 3 (u t j) ∈ TauCeti.w1p0Submodule volume Ω 2 :=
    ae_all_iff.mpr fun j ↦ ae_restrict_of_ae_restrict_of_subset hIoo_sub (hsol.dirichlet_u j)
  filter_upwards [hftc_sub, hall_dir, ae_restrict_mem measurableSet_Ioo]
    with t hftc hdir_all ht_mem hcf
  have hint_zero := integral_value_eq_zero_of_isCurlFree_w1p0 hn hΩ.isBounded hdir_all hcf i₀
  have hinner_eq : ⟪oneLp, P t⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        TauCeti.W1p.value (TauCeti.Wkp.firstOrder 3 (u t i₀)) x := by
    dsimp only [P]
    rw [← hftc, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hone_ae] with x hx
    rw [TauCeti.Wkp.value_firstOrder, hx, RCLike.inner_apply, conj_trivial, mul_one]
  exact hP_nonzero t ht_mem (hinner_eq.trans hint_zero)

private lemma small_param_bounds_cf {a θ C_s E_w₀ L_low norm_one K_small K_nl ε : ℝ}
    (ha : 0 < a) (hθ : 0 < θ) (hCs : 0 ≤ C_s) (hEw₀ : 0 ≤ E_w₀)
    (hL : 0 < L_low) (hn1 : 0 ≤ norm_one)
    (hKs_eq : K_small = (2 * C_s ^ 2 * (7 : ℝ) ^ 3 / (a * θ)) * E_w₀)
    (hKnl_eq : K_nl = norm_one * C_s * (2 / θ) * E_w₀)
    (hε_eq : ε = min (Real.sqrt (θ / (2 * (K_small + 1)))) (L_low / (4 * (K_nl + 1)))) :
    0 < ε ∧
    (0 : ℝ) < θ - (2 * C_s ^ 2 * (7 : ℝ) ^ 3 / (a * θ)) * (ε ^ 2 * E_w₀) ∧
    ε * K_nl ≤ L_low / 4 := by
  have hKs_nn : 0 ≤ K_small := by rw [hKs_eq]; positivity
  have hKnl_nn : 0 ≤ K_nl := by rw [hKnl_eq]; positivity
  have hKs1 : (0 : ℝ) < K_small + 1 := add_pos_of_nonneg_of_pos hKs_nn zero_lt_one
  have hKnl1 : (0 : ℝ) < K_nl + 1 := add_pos_of_nonneg_of_pos hKnl_nn zero_lt_one
  have hε_pos : 0 < ε := by
    rw [hε_eq]; exact lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hε_sq : ε ^ 2 ≤ θ / (2 * (K_small + 1)) := by
    have h1 : ε ≤ Real.sqrt (θ / (2 * (K_small + 1))) := hε_eq ▸ min_le_left _ _
    have h2 := pow_le_pow_left₀ hε_pos.le h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hprod : (2 * C_s ^ 2 * (7 : ℝ) ^ 3 / (a * θ)) * (ε ^ 2 * E_w₀) ≤ θ / 2 := by
    calc (2 * C_s ^ 2 * (7 : ℝ) ^ 3 / (a * θ)) * (ε ^ 2 * E_w₀)
        = ε ^ 2 * K_small := by rw [hKs_eq]; ring
      _ ≤ (θ / (2 * (K_small + 1))) * K_small := mul_le_mul_of_nonneg_right hε_sq hKs_nn
      _ ≤ (θ / (2 * (K_small + 1))) * (K_small + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = θ / 2 := by field_simp [hKs1.ne']
  have hε_nl : ε * K_nl ≤ L_low / 4 := by
    have h1 : ε ≤ L_low / (4 * (K_nl + 1)) := hε_eq ▸ min_le_right _ _
    calc ε * K_nl ≤ (L_low / (4 * (K_nl + 1))) * K_nl := mul_le_mul_of_nonneg_right h1 hKnl_nn
      _ ≤ (L_low / (4 * (K_nl + 1))) * (K_nl + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = L_low / 4 := by field_simp [hKnl1.ne']
  exact ⟨hε_pos, by linarith, hε_nl⟩

private lemma hsmall_trans_cf {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {l₀ l₁ : Fin n → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {a θ C_s E_u0 : ℝ}
    (ha : PDE.boxSteklovConst l₀ l₁ = a) (hθ : 1 - 1 / a = θ)
    (hCs : navierSupConst hn hn7 hΩ = C_s)
    (hsmall : (0 : ℝ) < θ - (2 * C_s ^ 2 * (7 : ℝ) ^ 3 / (a * θ)) * E_u0) :
    (0 : ℝ) < (1 - 1 / PDE.boxSteklovConst l₀ l₁) -
      (2 * navierSupConst hn hn7 hΩ ^ 2 * (7 : ℝ) ^ 3 /
        (PDE.boxSteklovConst l₀ l₁ * (1 - 1 / PDE.boxSteklovConst l₀ l₁))) * E_u0 := by
  subst ha; subst hθ; subst hCs; exact hsmall

private lemma exists_curlFree_initialData_of_eq {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {l₀ l₁ : Fin n → ℝ} (hl₀ : l₀ = fun _ ↦ -1 / 2) (hl₁ : l₁ = fun _ ↦ 1 / 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_eq : Ω = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩) :
    ∃ (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (φ₀ : 𝓓(Ω, ℝ)) (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2) (t₀ : ℝ),
      (∀ i, l₀ i < l₁ i) ∧ Ω ≤ TauCeti.PDE.openBox l₀ l₁ ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      (0 : ℝ) < 1 - 1 / PDE.boxSteklovConst l₀ l₁ ∧
      (∀ j : Fin n,
        u₀ j = TauCeti.Wkp.ofTestFunctionₗ 2
          (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ₀)) ∧
      u₀ ≠ 0 ∧
      (∀ j : Fin n, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ∧
      (0 : ℝ) < (1 - 1 / PDE.boxSteklovConst l₀ l₁) -
        (2 * navierSupConst hn hn7 hΩ ^ 2 * (7 : ℝ) ^ 3 /
          (PDE.boxSteklovConst l₀ l₁ * (1 - 1 / PDE.boxSteklovConst l₀ l₁))) *
          ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 ∧
      0 < t₀ ∧
      ∀ (u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
        (u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
        IsRegularKSSolution hn hn7 hΩ u₀ u u_t →
        (∫ s in (0 : ℝ)..(t₀ + 1), ∑ j : Fin n,
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j))‖ ^ 2 ≤
          (2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
            ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) →
        ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + 1)),
          ¬ IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 3 (u t j)) := by
  obtain ⟨hl, hsub, hΩ, hΩ_ne, ha_gt1, hθ⟩ := smallBall_domain_props_cf hn hl₀ hl₁ hΩ_eq
  obtain ⟨D⟩ := PDE.exists_dirichletEigenbasis hn hΩ hΩ_ne
  obtain ⟨k₀, m_next, oneLp, φ_base, w₀, hone_ae, _, hk₀_min, hμ_eq, hμ_pos, hμ_lt,
    hμ_mono, hw₀_def, hw₀_bc, hw₀_cf, hc_ne, hw₀_ne⟩ :=
    exists_curlFree_gradient_base hn hl hsub ha_gt1 D
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨c_ψ, a, θ, C_s, E_w₀, hc_eq, ha, hθ_eq, hCs, hEw₀⟩ :
      ∃ c_ψ a θ C_s E_w₀ : ℝ,
        c_ψ = ∑ k ∈ Finset.range m_next,
          ⟪oneLp, D.basis k⟫_ℝ * ⟪D.basis k, TauCeti.Wkp.value 2 (w₀ i₀)⟫_ℝ ∧
        a = PDE.boxSteklovConst l₀ l₁ ∧ θ = 1 - 1 / a ∧ C_s = navierSupConst hn hn7 hΩ ∧
        E_w₀ = ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (w₀ j)‖ ^ 2 :=
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  have hcψ_pos : 0 < |c_ψ| := abs_pos.mpr (hc_eq ▸ hc_ne)
  have ha_pos : 0 < a := by rw [ha]; linarith
  have hθ_pos : 0 < θ := by rw [hθ_eq, ha]; exact hθ
  have hCs_nn : 0 ≤ C_s := hCs ▸ navierSupConst_nonneg hn hn7 hΩ
  have hEw₀_nn : 0 ≤ E_w₀ := hEw₀ ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let δ_gap : ℝ := ((D.eigval m_next) ^ 2 - D.eigval m_next) -
    ((D.eigval k₀) ^ 2 - D.eigval k₀)
  have hδ_pos : 0 < δ_gap := sub_pos.mpr hμ_lt
  let M_tail : ℝ := ‖oneLp‖ * ‖TauCeti.Wkp.value 2 (w₀ i₀)‖
  obtain ⟨t₀, L_low, K_small, K_nl, ε, ht₀_eq, hL_low, hKs, hKnl, hε_eq⟩ :
      ∃ t₀ L_low K_small K_nl ε : ℝ,
        t₀ = max 1 ((4 * (M_tail + 1) / |c_ψ|) / δ_gap) ∧
        L_low = |c_ψ| * Real.exp (-((D.eigval k₀) ^ 2 - D.eigval k₀) * (t₀ + 1)) ∧
        K_small = (2 * C_s ^ 2 * (7 : ℝ) ^ 3 / (a * θ)) * E_w₀ ∧
        K_nl = ‖oneLp‖ * C_s * (2 / θ) * E_w₀ ∧
        ε = min (Real.sqrt (θ / (2 * (K_small + 1)))) (L_low / (4 * (K_nl + 1))) :=
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  have ht₀_pos : 0 < t₀ := by rw [ht₀_eq]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht₀_decay : Real.exp (-δ_gap * t₀) * M_tail ≤ |c_ψ| / 4 := by
    rw [ht₀_eq]
    exact exp_tail_decay_choice hδ_pos hcψ_pos (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hL_low_pos : 0 < L_low := by rw [hL_low]; positivity
  obtain ⟨hε_pos, hε_small, hε_nl⟩ := small_param_bounds_cf ha_pos hθ_pos hCs_nn hEw₀_nn
    hL_low_pos (norm_nonneg oneLp) hKs hKnl hε_eq
  obtain ⟨φ₀, u₀, hφ₀_eq, hu₀_eq⟩ :
      ∃ (φ₀ : 𝓓(Ω, ℝ)) (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2),
        φ₀ = ε • φ_base ∧ u₀ = fun j ↦ ε • w₀ j := ⟨_, _, rfl, rfl⟩
  have hu₀_grad : ∀ j : Fin n, u₀ j = TauCeti.Wkp.ofTestFunctionₗ 2
      (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ₀) := fun j ↦ by
    rw [hu₀_eq, hφ₀_eq]
    dsimp only
    rw [hw₀_def j, TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ),
      TestFunction.lineDerivOp_eq_lineDerivCLM (𝕜 := ℝ), map_smul, map_smul]
  obtain ⟨hu₀_ne, hu₀_bc, hu₀_cf, hEu₀_eq⟩ :=
    isCurlFree_smul_wkp2_cf hε_pos hw₀_ne hw₀_bc hw₀_cf hu₀_eq
  have hsmall_aux : (0 : ℝ) < θ - (2 * C_s ^ 2 * (7 : ℝ) ^ 3 / (a * θ)) *
      ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 := by
    rw [hEu₀_eq, ← hEw₀]
    exact hε_small
  have hsmall := hsmall_trans_cf hn hn7 ha.symm hθ_eq.symm hCs.symm hsmall_aux
  refine ⟨hΩ, φ₀, u₀, t₀, hl, hsub, hΩ_ne, hθ, hu₀_grad, hu₀_ne, hu₀_bc, hu₀_cf, hsmall,
    ht₀_pos, fun u u_t hsol henergy_bd ↦ ?_⟩
  exact ks_curlFree_primitive_nonzero_on_window_cf hl hsub ha_gt1 D oneLp hone_ae
    hk₀_min hμ_eq hμ_pos hμ_lt hμ_mono i₀ w₀ (hθ_eq.trans (by rw [ha])) hCs hEw₀
    hc_eq (abs_pos.mp hcψ_pos) hKnl hL_low ht₀_pos hε_pos ht₀_decay hε_nl hu₀_eq u u_t hsol
    henergy_bd

/-- **Failure of `(3.2)` from curl-free gradient initial data**:
for every dimension `2 ≤ n ≤ 7`, on `Ω = B(0, 1/2) ⊂ (-1/2, 1/2)ⁿ`, there exist a compactly
supported smooth potential `φ₀ ∈ 𝓓(Ω, ℝ)` and nonzero curl-free initial datum
`u₀ = ∇φ₀ ∈ (W^{2,2}(Ω) ∩ H¹₀(Ω))ⁿ` satisfying the small-data hypothesis `(3.10)` with canonical
Navier constant `navierSupConst` and a positive time `t₀ > 0` such that **every** global regular
solution `(u, u_t)` of `(3.1)`, `(3.3)`, `(3.4)` starting from `u₀` that satisfies the integrated
energy bound `(3.12)` at `t₀ + 1` violates the curl-free condition `(3.2)` almost everywhere on
the positive-measure interval `(t₀, t₀ + 1)`. -/
theorem exists_curlFree_initialData_breaks_curlFree_of_energy_bound {n : ℕ} (hn : 2 ≤ n)
    (hn7 : n ≤ 7) :
    ∃ (l₀ l₁ : Fin n → ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin n)))
      (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (φ₀ : 𝓓(Ω, ℝ)) (u₀ : Fin n → TauCeti.Wkp volume Ω 2 2) (t₀ : ℝ),
      l₀ = (fun _ ↦ -1 / 2) ∧ l₁ = (fun _ ↦ 1 / 2) ∧
      Ω = ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), Metric.isOpen_ball⟩ ∧
      (∀ i, l₀ i < l₁ i) ∧ Ω ≤ TauCeti.PDE.openBox l₀ l₁ ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      (0 : ℝ) < 1 - 1 / PDE.boxSteklovConst l₀ l₁ ∧
      (∀ j : Fin n,
        u₀ j = TauCeti.Wkp.ofTestFunctionₗ 2
          (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φ₀)) ∧
      u₀ ≠ 0 ∧
      (∀ j : Fin n, TauCeti.Wkp.firstOrder 1 (u₀ j) ∈ TauCeti.w1p0Submodule volume Ω 2) ∧
      IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 1 (u₀ j)) ∧
      (0 : ℝ) < (1 - 1 / PDE.boxSteklovConst l₀ l₁) -
        (2 * navierSupConst hn hn7 hΩ ^ 2 * (7 : ℝ) ^ 3 /
          (PDE.boxSteklovConst l₀ l₁ * (1 - 1 / PDE.boxSteklovConst l₀ l₁))) *
          ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2 ∧
      0 < t₀ ∧
      ∀ (u : ℝ → Fin n → TauCeti.Wkp volume Ω 2 4)
        (u_t : ℝ → Fin n → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))),
        IsRegularKSSolution hn hn7 hΩ u₀ u u_t →
        (∫ s in (0 : ℝ)..(t₀ + 1), ∑ j : Fin n,
          ‖TauCeti.Wkp.weakLaplacianL (PDE.weakLaplacianWkpL 2 (u s j))‖ ^ 2 ≤
          (2 / (1 - 1 / PDE.boxSteklovConst l₀ l₁)) *
            ∑ j : Fin n, ‖TauCeti.Wkp.weakLaplacianL (u₀ j)‖ ^ 2) →
        ∀ᵐ t ∂volume.restrict (Ioo t₀ (t₀ + 1)),
          ¬ IsCurlFree Ω (fun j ↦ TauCeti.Wkp.firstOrder 3 (u t j)) := by
  obtain ⟨hΩ, φ₀, u₀, t₀, hl, hsub, hΩ_ne, hθ, hu₀_grad, hu₀_ne, hu₀_bc, hu₀_cf, hsmall,
    ht₀_pos, hbreaks⟩ := exists_curlFree_initialData_of_eq hn hn7 rfl rfl rfl
  exact ⟨_, _, _, hΩ, φ₀, u₀, t₀, rfl, rfl, rfl, hl, hsub, hΩ_ne, hθ, hu₀_grad, hu₀_ne, hu₀_bc,
    hu₀_cf, hsmall, ht₀_pos, hbreaks⟩

end CounterexampleProof

end Papers.arxiv_2203_14739

end
