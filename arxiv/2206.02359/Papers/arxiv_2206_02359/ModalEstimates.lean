module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Li, Hao Cheng, Xiaoxiao Geng, "An
   inverse random source problem for the Helium production-diffusion equation driven by a
   fractional Brownian motion", arXiv:2206.02359, https://arxiv.org/abs/2206.02359. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02359.SphericalBasis
public import Papers.arxiv_2206_02359.FbmIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Modal Attenuation Kernel and Unified Fractional Brownian Covariance Estimates

This module formalizes the time-dependent modal attenuation kernel
`φₙ(τ) = exp (-λₙ ∫_τ^t a(s) ds)` (Equations (2.7)–(2.8)) and establishes the three main
fractional Brownian integral bounds across the entire Hurst parameter range `H ∈ (0, 1)`:

1. **Initial-increment covariance representation** (`inner_wienerIntegralFbm_eq_initial_increment`):
   for every `H > 0`, `t : ℝ≥0`, and `C¹` kernels `ψ, φ` on `[0, t]`,
   `⟪I_t(ψ), I_t(φ)⟫_{L²(P)} = ψ(0) φ(0) t ^ (2H) + ψ(0) ∫₀ᵗ φ'(u) R_H(t, t - u) du +
   φ(0) ∫₀ᵗ ψ'(r) R_H(t - r, t) dr + ∫₀ᵗ ∫₀ᵗ ψ'(r) φ'(u) R_H(t - r, t - u) du dr`.
2. **Direct-problem uniform variance bound** (`variance_wienerIntegralFbm_modeKernel_le`,
   Section 3, Equations (3.5)–(3.11)):
   `Var[I_t(φₙ); P] ≤ t ^ (2H)` for all `n : ℕ`, `t ∈ [0, T]`, and `H ∈ (0, 1)`.
3. **Inverse-problem spectral decay** (`variance_wienerIntegralFbm_modeKernel_decay`,
   Theorem 4.2, Equation (4.7)):
   `Var[I_T(φₙ); P] ≤ C₁ / λₙ + C₂ / λₙ ^ (2H)` and `≤ C / λₙ ^ min(2H, 1)` for all `H ∈ (0, 1)`.
4. **Inverse-problem covariance positivity** (`covariance_wienerIntegralFbm_modeKernel_pos`,
   Theorem 4.1, Equation (4.5)):
   `Cov[I_T(φₘ), I_T(φₙ); P] ≥ exp (-(λₘ + λₙ) a₁ T) * T ^ (2H) > 0` for all `H ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2206_02359.IsDiffusionCoeff`: uniform ellipticity `0 < a₀ ≤ a(t) ≤ a₁` and
  continuity on `[0, T]`.
* `Papers.arxiv_2206_02359.modeKernel`, `Papers.arxiv_2206_02359.modeKernelDeriv`:
  `φₙ(τ) = exp (-λₙ ∫_τ^t a(s) ds)` and its `τ`-derivative `λₙ a(τ) φₙ(τ)`.
* `Papers.arxiv_2206_02359.variance_wienerIntegralFbm_modeKernel_le`: direct-problem uniform
  variance estimate `≤ t ^ (2H)`.
* `Papers.arxiv_2206_02359.variance_wienerIntegralFbm_modeKernel_decay`: inverse-problem spectral
  decay `≤ C₁ / λₙ + C₂ / λₙ ^ (2H)` and `≤ C / λₙ ^ min(2H, 1)`.
* `Papers.arxiv_2206_02359.covariance_wienerIntegralFbm_modeKernel_pos`: strict positivity lower
  bound `E_{mn} ≥ exp (-(λₘ + λₙ) a₁ T) * T ^ (2H) > 0`.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Real InnerProductSpace Topology

namespace Papers.arxiv_2206_02359

section DiffusionAndKernel

/-- Uniform ellipticity and continuity assumption on the time-dependent diffusion coefficient
`a : ℝ → ℝ` on `[0, T]`: `0 < a₀ ≤ a(t) ≤ a₁` (Equation (1.2)). -/
@[expose] public def IsDiffusionCoeff (a : ℝ → ℝ) (a₀ a₁ T : ℝ) : Prop :=
  0 < a₀ ∧ a₀ ≤ a₁ ∧ ContinuousOn a (Icc 0 T) ∧ ∀ s ∈ Icc 0 T, a₀ ≤ a s ∧ a s ≤ a₁

/-- Time-dependent modal attenuation kernel `φₙ(τ) = exp (-λₙ ∫_τ^t a(s) ds)`
(Equations (2.7)–(2.8)). -/
@[expose] public noncomputable def modeKernel (a : ℝ → ℝ) (R₀ t : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  Real.exp (-eigenvalue R₀ n * ∫ s in τ..t, a s)

/-- Derivative `φₙ'(τ) = λₙ a(τ) φₙ(τ)` of the modal attenuation kernel with respect to `τ`. -/
@[expose] public noncomputable def modeKernelDeriv (a : ℝ → ℝ) (R₀ t : ℝ) (n : ℕ) (τ : ℝ) : ℝ :=
  eigenvalue R₀ n * a τ * modeKernel a R₀ t n τ

public theorem modeKernel_pos (a : ℝ → ℝ) (R₀ t : ℝ) (n : ℕ) (τ : ℝ) :
    0 < modeKernel a R₀ t n τ :=
  Real.exp_pos _

public theorem modeKernel_self (a : ℝ → ℝ) (R₀ t : ℝ) (n : ℕ) :
    modeKernel a R₀ t n t = 1 := by
  simp [modeKernel]

public theorem modeKernelDeriv_nonneg {a : ℝ → ℝ} {a₀ a₁ T R₀ t τ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (n : ℕ) :
    0 ≤ modeKernelDeriv a R₀ t n τ := by
  unfold modeKernelDeriv
  exact mul_nonneg
    (mul_nonneg (eigenvalue_pos hR₀ n).le (le_trans ha.1.le (ha.2.2.2 τ ⟨hτ0, hτT⟩).1))
    (modeKernel_pos a R₀ t n τ).le

public theorem modeKernel_le_exp_lower {a : ℝ → ℝ} {a₀ a₁ T R₀ t τ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T)
    (n : ℕ) :
    modeKernel a R₀ t n τ ≤ Real.exp (-eigenvalue R₀ n * a₀ * (t - τ)) := by
  unfold modeKernel
  rw [Real.exp_le_exp]
  have hint_a : IntervalIntegrable a volume τ t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτt]
    exact (ha.2.2.1.mono (Icc_subset_Icc hτ0 htT)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono : a₀ * (t - τ) ≤ ∫ s in τ..t, a s := by
    have hconst : (∫ _ in τ..t, a₀) = a₀ * (t - τ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hτt intervalIntegrable_const hint_a
      fun s hs ↦ (ha.2.2.2 s ⟨hτ0.trans hs.1, hs.2.trans htT⟩).1
  have hlam := (eigenvalue_pos hR₀ n).le
  nlinarith

public theorem modeKernel_ge_exp_upper {a : ℝ → ℝ} {a₀ a₁ T R₀ t τ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T)
    (n : ℕ) :
    Real.exp (-eigenvalue R₀ n * a₁ * (t - τ)) ≤ modeKernel a R₀ t n τ := by
  unfold modeKernel
  rw [Real.exp_le_exp]
  have hint_a : IntervalIntegrable a volume τ t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτt]
    exact (ha.2.2.1.mono (Icc_subset_Icc hτ0 htT)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono : ∫ s in τ..t, a s ≤ a₁ * (t - τ) := by
    have hconst : (∫ _ in τ..t, a₁) = a₁ * (t - τ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hτt hint_a intervalIntegrable_const
      fun s hs ↦ (ha.2.2.2 s ⟨hτ0.trans hs.1, hs.2.trans htT⟩).2
  have hlam := (eigenvalue_pos hR₀ n).le
  nlinarith

public theorem modeKernel_le_one {a : ℝ → ℝ} {a₀ a₁ T R₀ t τ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T)
    (n : ℕ) :
    modeKernel a R₀ t n τ ≤ 1 := by
  refine (modeKernel_le_exp_lower ha hR₀ hτ0 hτt htT n).trans (Real.exp_le_one_iff.mpr ?_)
  have hprod : 0 ≤ eigenvalue R₀ n * a₀ * (t - τ) :=
    mul_nonneg (mul_nonneg (eigenvalue_pos hR₀ n).le ha.1.le) (sub_nonneg.mpr hτt)
  linarith

/-- Continuity of `modeKernel a R₀ t n` on `[0, t]` when `0 ≤ t ≤ T`. -/
public theorem continuousOn_modeKernel {a : ℝ → ℝ} {a₀ a₁ T R₀ t : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (ht0 : 0 ≤ t) (htT : t ≤ T) (n : ℕ) :
    ContinuousOn (modeKernel a R₀ t n) (Icc 0 t) := by
  have hint_a : IntervalIntegrable a volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact (ha.2.2.1.mono (Icc_subset_Icc le_rfl htT)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hprim : ContinuousOn (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, a r) (Icc 0 t) :=
    (intervalIntegral.continuousOn_primitive_interval' hint_a Set.left_mem_uIcc).mono
      (by rw [uIcc_of_le ht0])
  have heq : EqOn (modeKernel a R₀ t n)
      (fun s ↦ Real.exp (-eigenvalue R₀ n * ((∫ r in (0 : ℝ)..t, a r) - ∫ r in (0 : ℝ)..s, a r)))
      (Icc 0 t) := by
    intro s hs
    unfold modeKernel
    congr 2
    have h1 := hint_a.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hs.1 hs.2))
    have h2 := hint_a.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hs.1 hs.2) Set.right_mem_uIcc)
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  exact (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (continuousOn_const.sub hprim))).congr heq

/-- Interval integrability of `modeKernelDeriv a R₀ t n` on `[0, t]`. -/
public theorem intervalIntegrable_modeKernelDeriv {a : ℝ → ℝ} {a₀ a₁ T R₀ t : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (ht0 : 0 ≤ t) (htT : t ≤ T) (n : ℕ) :
    IntervalIntegrable (modeKernelDeriv a R₀ t n) volume 0 t := by
  have hcont : ContinuousOn (modeKernelDeriv a R₀ t n) (Icc 0 t) :=
    (continuousOn_const.mul (ha.2.2.1.mono (Icc_subset_Icc le_rfl htT))).mul
      (continuousOn_modeKernel ha ht0 htT n)
  exact (uIcc_of_le ht0 ▸ hcont).intervalIntegrable

/-- Fundamental theorem of calculus for `modeKernel a R₀ t n` on `[0, t]`. -/
public theorem modeKernel_ftc {a : ℝ → ℝ} {a₀ a₁ T R₀ t : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (ht0 : 0 ≤ t) (htT : t ≤ T) (n : ℕ)
    {u : ℝ} (hu : u ∈ Icc 0 t) :
    modeKernel a R₀ t n u - modeKernel a R₀ t n 0 =
      ∫ s in (0 : ℝ)..u, modeKernelDeriv a R₀ t n s := by
  have hT0 : 0 ≤ T := ht0.trans htT
  have hmap : ∀ s : ℝ, max 0 (min T s) ∈ Icc 0 T := fun s ↦
    ⟨le_max_left _ _, max_le hT0 (min_le_left _ _)⟩
  let aExt : ℝ → ℝ := fun s ↦ a (max 0 (min T s))
  have haExt_cont : Continuous aExt :=
    ha.2.2.1.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmap
  have haExt_eq : ∀ s ∈ Icc 0 T, aExt s = a s := fun s hs ↦ by
    simp [aExt, min_eq_right hs.2, max_eq_right hs.1]
  have hint_a : IntervalIntegrable a volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
    exact (ha.2.2.1.mono (Icc_subset_Icc le_rfl htT)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let F : ℝ → ℝ := fun s ↦
    Real.exp (-eigenvalue R₀ n * ((∫ r in (0 : ℝ)..t, aExt r) - ∫ r in (0 : ℝ)..s, aExt r))
  have hFeq : ∀ s ∈ Icc 0 t, F s = modeKernel a R₀ t n s := by
    intro s hs
    dsimp only [F, modeKernel]
    have ht_eq : (∫ r in (0 : ℝ)..t, aExt r) = ∫ r in (0 : ℝ)..t, a r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le ht0] at hr
        exact haExt_eq r ⟨hr.1, hr.2.trans htT⟩
    have hs_eq : (∫ r in (0 : ℝ)..s, aExt r) = ∫ r in (0 : ℝ)..s, a r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hs.1] at hr
        exact haExt_eq r ⟨hr.1, (hr.2.trans hs.2).trans htT⟩
    rw [ht_eq, hs_eq]
    congr 2
    have h1 := hint_a.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hs.1 hs.2))
    have h2 := hint_a.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hs.1 hs.2) Set.right_mem_uIcc)
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hderiv : ∀ s ∈ uIcc 0 u, HasDerivAt F (modeKernelDeriv a R₀ t n s) s := by
    intro s hs
    rw [uIcc_of_le hu.1] at hs
    have hs_mem : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hu.2⟩
    have hprim : HasDerivAt (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, aExt r) (aExt s) s :=
      intervalIntegral.integral_hasDerivAt_right (haExt_cont.intervalIntegrable 0 s)
        (haExt_cont.stronglyMeasurableAtFilter _ _) haExt_cont.continuousAt
    have hsub : HasDerivAt (fun x : ℝ ↦ (∫ r in (0 : ℝ)..t, aExt r) - ∫ r in (0 : ℝ)..x, aExt r)
        (-aExt s) s :=
      hprim.const_sub _
    have hmul : HasDerivAt
        (fun x : ℝ ↦ -eigenvalue R₀ n * ((∫ r in (0 : ℝ)..t, aExt r) - ∫ r in (0 : ℝ)..x, aExt r))
        (-eigenvalue R₀ n * -aExt s) s :=
      hsub.const_mul _
    have hexp : HasDerivAt F (F s * (-eigenvalue R₀ n * -aExt s)) s :=
      hmul.exp
    have hval : F s * (-eigenvalue R₀ n * -aExt s) = modeKernelDeriv a R₀ t n s := by
      rw [hFeq s hs_mem, haExt_eq s ⟨hs_mem.1, hs_mem.2.trans htT⟩]
      unfold modeKernelDeriv; ring
    rwa [hval] at hexp
  have hint_deriv : IntervalIntegrable (modeKernelDeriv a R₀ t n) volume 0 u :=
    (intervalIntegrable_modeKernelDeriv ha ht0 htT n).mono_set
      (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hu.1 hu.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv,
    hFeq u hu, hFeq 0 ⟨le_rfl, ht0⟩]

end DiffusionAndKernel

/-! ### All-`H` initial-increment covariance identity -/

section InitialIncrementCovariance

private lemma fbmCov_nonneg {H : ℝ} (hH : 0 < H) (x y : ℝ≥0) : 0 ≤ fbmCov H x y := by
  simp only [fbmCov_apply]
  have h2H : 0 ≤ 2 * H := by positivity
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    have := Real.rpow_le_rpow (sub_nonneg.mpr hxy) (by linarith [x.coe_nonneg]) h2H
    linarith [Real.rpow_nonneg x.coe_nonneg (2 * H)]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
    have := Real.rpow_le_rpow (sub_nonneg.mpr hyx) (by linarith [y.coe_nonneg]) h2H
    linarith [Real.rpow_nonneg y.coe_nonneg (2 * H)]

private lemma fbmCov_le_half_sum {H : ℝ} (_hH : 0 < H) (x y : ℝ≥0) :
    fbmCov H x y ≤ (1 / 2 : ℝ) * ((x : ℝ) ^ (2 * H) + (y : ℝ) ^ (2 * H)) := by
  simp only [fbmCov_apply]
  linarith [Real.rpow_nonneg (abs_nonneg ((y : ℝ) - (x : ℝ))) (2 * H)]

private lemma fbmCov_le_rpow_max {H : ℝ} (hH : 0 < H) {x y T : ℝ≥0} (hx : x ≤ T) (hy : y ≤ T) :
    fbmCov H x y ≤ (T : ℝ) ^ (2 * H) := by
  have h2H : 0 ≤ 2 * H := by positivity
  have h1 : (x : ℝ) ^ (2 * H) ≤ (T : ℝ) ^ (2 * H) := Real.rpow_le_rpow x.coe_nonneg hx h2H
  have h2 : (y : ℝ) ^ (2 * H) ≤ (T : ℝ) ^ (2 * H) := Real.rpow_le_rpow y.coe_nonneg hy h2H
  have h3 := fbmCov_le_half_sum hH x y
  linarith

private lemma fbmCov_sub_right {H : ℝ} (hH : 0 < H) (t : ℝ≥0)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (t : ℝ)) :
    fbmCov H t t - fbmCov H t u.toNNReal = fbmCov H t ((t : ℝ) - u).toNNReal := by
  have h0 : (0 : ℝ) ^ (2 * H) = 0 := Real.zero_rpow (by positivity)
  have habs : |u - (t : ℝ)| = (t : ℝ) - u := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  simp [fbmCov_apply, h0, Real.coe_toNNReal _ hu.1,
    Real.coe_toNNReal _ (sub_nonneg.mpr hu.2), habs, abs_of_nonneg hu.1]
  ring

private lemma fbmCov_sub_left {H : ℝ} (hH : 0 < H) (t : ℝ≥0)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (t : ℝ)) :
    fbmCov H t t - fbmCov H r.toNNReal t = fbmCov H ((t : ℝ) - r).toNNReal t := by
  rw [fbmCov_symm H r.toNNReal t, fbmCov_symm H ((t : ℝ) - r).toNNReal t]
  exact fbmCov_sub_right hH t hr

private lemma fbmCov_increment_inner {H : ℝ} (hH : 0 < H) (t : ℝ≥0)
    {r u : ℝ} (hr : r ∈ Icc (0 : ℝ) (t : ℝ)) (hu : u ∈ Icc (0 : ℝ) (t : ℝ)) :
    fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r.toNNReal t +
      fbmCov H r.toNNReal u.toNNReal =
      fbmCov H ((t : ℝ) - r).toNNReal ((t : ℝ) - u).toNNReal := by
  have h0 : (0 : ℝ) ^ (2 * H) = 0 := Real.zero_rpow (by positivity)
  have habs_u : |u - (t : ℝ)| = (t : ℝ) - u := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  have habs_r : |(t : ℝ) - r| = (t : ℝ) - r := abs_of_nonneg (sub_nonneg.mpr hr.2)
  have habs_ur : |u - r| = |((t : ℝ) - u) - ((t : ℝ) - r)| := by
    rw [← abs_neg]; congr 1; ring
  simp only [fbmCov_apply, sub_self, abs_zero, Real.coe_toNNReal _ hr.1,
    Real.coe_toNNReal _ hu.1, Real.coe_toNNReal _ (sub_nonneg.mpr hr.2),
    Real.coe_toNNReal _ (sub_nonneg.mpr hu.2), habs_u, habs_r, habs_ur]
  rw [h0]
  ring

private lemma continuous_fbmCov_nnreal {H : ℝ} (hH : 0 < H) :
    Continuous fun p : ℝ × ℝ ↦ fbmCov H p.1.toNNReal p.2.toNNReal := by
  simp_rw [fbmCov_apply]
  have h1 : Continuous fun p : ℝ × ℝ ↦ (p.1.toNNReal : ℝ) :=
    NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_fst)
  have h2 : Continuous fun p : ℝ × ℝ ↦ (p.2.toNNReal : ℝ) :=
    NNReal.continuous_coe.comp (continuous_real_toNNReal.comp continuous_snd)
  refine continuous_const.mul (((h1.rpow_const (p := 2 * H) fun _ ↦ Or.inr (by positivity)).add
    (h2.rpow_const (p := 2 * H) fun _ ↦ Or.inr (by positivity))).sub
    ((h2.sub h1).abs.rpow_const (p := 2 * H) fun _ ↦ Or.inr (by positivity)))

/-- **All-`H` initial-increment covariance identity**: for any `H > 0`, `t : ℝ≥0`, and `C¹`
kernels `ψ, φ` on `[0, t]`,
`⟪wienerIntegralFbm hX hH t ψ ψ', wienerIntegralFbm hX hH t φ φ'⟫_{L²(P)} =
  ψ(0) φ(0) t ^ (2H) + ψ(0) ∫₀ᵗ φ'(u) R_H(t, t - u) du +
  φ(0) ∫₀ᵗ ψ'(r) R_H(t - r, t) dr + ∫₀ᵗ ∫₀ᵗ ψ'(r) φ'(u) R_H(t - r, t - u) du dr`. -/
public theorem inner_wienerIntegralFbm_eq_initial_increment
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {H : ℝ} (hX : IsFractionalBrownianMotion H X P) (hH : 0 < H) (t : ℝ≥0)
    {ψ ψ' φ φ' : ℝ → ℝ}
    (hψ_ftc : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), ψ u - ψ 0 = ∫ s in (0 : ℝ)..u, ψ' s)
    (hψ_int : IntervalIntegrable ψ' volume 0 (t : ℝ))
    (hφ_ftc : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), φ u - φ 0 = ∫ s in (0 : ℝ)..u, φ' s)
    (hφ_int : IntervalIntegrable φ' volume 0 (t : ℝ)) :
    ⟪wienerIntegralFbm hX hH t ψ ψ', wienerIntegralFbm hX hH t φ φ'⟫_ℝ =
      ψ 0 * φ 0 * (t : ℝ) ^ (2 * H) +
        ψ 0 * (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t ((t : ℝ) - u).toNNReal) +
        φ 0 * (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H ((t : ℝ) - r).toNNReal t) +
        ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          ψ' r * φ' u * fbmCov H ((t : ℝ) - r).toNNReal ((t : ℝ) - u).toNNReal := by
  rw [inner_wienerIntegralFbm_eq_double_integral hX hH t hψ_int hφ_int]
  have hψt : ψ (t : ℝ) = ψ 0 + ∫ r in (0 : ℝ)..(t : ℝ), ψ' r := by
    linarith [hψ_ftc (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩]
  have hφt : φ (t : ℝ) = φ 0 + ∫ u in (0 : ℝ)..(t : ℝ), φ' u := by
    linarith [hφ_ftc (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩]
  have hc_prod : Continuous fun p : ℝ × ℝ ↦ fbmCov H p.1.toNNReal p.2.toNNReal :=
    continuous_fbmCov_nnreal hH
  have hc_right : Continuous fun u : ℝ ↦ fbmCov H t u.toNNReal := by
    have h := hc_prod.comp (continuous_const (y := (t : ℝ)).prodMk continuous_id)
    simpa only [Function.comp_def, id_eq, Real.toNNReal_coe] using h
  have hc_left : Continuous fun r : ℝ ↦ fbmCov H r.toNNReal t := by
    have h := hc_prod.comp (continuous_id.prodMk (continuous_const (y := (t : ℝ))))
    simpa only [Function.comp_def, id_eq, Real.toNNReal_coe] using h
  have hint_φ_right :
      IntervalIntegrable (fun u ↦ φ' u * fbmCov H t u.toNNReal) volume 0 (t : ℝ) :=
    hφ_int.mul_continuousOn hc_right.continuousOn
  have hint_ψ_left :
      IntervalIntegrable (fun r ↦ ψ' r * fbmCov H r.toNNReal t) volume 0 (t : ℝ) :=
    hψ_int.mul_continuousOn hc_left.continuousOn
  have hprod_expand :
      (∫ r in (0 : ℝ)..(t : ℝ), ψ' r) * (∫ u in (0 : ℝ)..(t : ℝ), φ' u) * fbmCov H t t =
        ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H t t := by
    rw [mul_assoc, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hrhs : (∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H t t) =
        (ψ' r * fbmCov H t t) * ∫ u in (0 : ℝ)..(t : ℝ), φ' u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hrhs]; ring
  have hcross1 :
      (∫ r in (0 : ℝ)..(t : ℝ), ψ' r) * (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t u.toNNReal) =
        ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          ψ' r * φ' u * fbmCov H t u.toNNReal := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  have hcross2 :
      (∫ u in (0 : ℝ)..(t : ℝ), φ' u) * (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H r.toNNReal t) =
        ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          ψ' r * φ' u * fbmCov H r.toNNReal t := by
    let μt : Measure ℝ := volume.restrict (Ioc 0 (t : ℝ))
    have : SigmaFinite μt := inferInstance
    have hψ'_on : IntegrableOn ψ' (Ioc 0 (t : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp hψ_int
    have hφ'_on : IntegrableOn φ' (Ioc 0 (t : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp hφ_int
    have hprod_int : Integrable (Function.uncurry fun r u : ℝ ↦ ψ' r * φ' u) (μt.prod μt) :=
      hψ'_on.mul_prod hφ'_on
    have hbdd_left : ∀ᵐ p ∂(μt.prod μt),
        ‖ψ' p.1 * φ' p.2 * fbmCov H p.1.toNNReal t‖ ≤ (t : ℝ) ^ (2 * H) * ‖ψ' p.1 * φ' p.2‖ := by
      rw [Measure.prod_restrict]
      refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p hp ↦ ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (fbmCov_nonneg hH _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (fbmCov_le_rpow_max hH (Real.toNNReal_le_iff_le_coe.mpr hp.1.2) le_rfl) (abs_nonneg _)
    have hint_dbl : Integrable
        (Function.uncurry fun r u : ℝ ↦ ψ' r * φ' u * fbmCov H r.toNNReal t) (μt.prod μt) := by
      refine (hprod_int.norm.const_mul ((t : ℝ) ^ (2 * H))).mono' ?_ hbdd_left
      exact (hprod_int.aestronglyMeasurable.mul
        ((hc_left.comp continuous_fst).aestronglyMeasurable))
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    conv_rhs => rw [intervalIntegral.integral_of_le t.coe_nonneg]
    have hlhs : (∫ u in Ioc (0 : ℝ) (t : ℝ), φ' u) *
        (∫ r in Ioc (0 : ℝ) (t : ℝ), ψ' r * fbmCov H r.toNNReal t) =
        ∫ u, ∫ r, ψ' r * φ' u * fbmCov H r.toNNReal t ∂μt ∂μt := by
      dsimp only [μt]
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by ring
    have hrhs : (∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
        ψ' r * φ' u * fbmCov H r.toNNReal t) =
        ∫ r, ∫ u, ψ' r * φ' u * fbmCov H r.toNNReal t ∂μt ∂μt := by
      dsimp only [μt]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      rw [intervalIntegral.integral_of_le t.coe_nonneg]
    rw [hlhs, (MeasureTheory.integral_integral_swap hint_dbl).symm, ← hrhs]
  have hinner_int (r : ℝ) :
      IntervalIntegrable (fun u ↦ ψ' r * φ' u *
        (fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r.toNNReal t +
          fbmCov H r.toNNReal u.toNNReal)) volume 0 (t : ℝ) := by
    have hc_u : Continuous fun u : ℝ ↦
        fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r.toNNReal t +
          fbmCov H r.toNNReal u.toNNReal :=
      ((continuous_const.sub hc_right).sub continuous_const).add
        (hc_prod.comp (continuous_const (y := r).prodMk continuous_id))
    simpa only [mul_assoc] using (hφ_int.const_mul (ψ' r)).mul_continuousOn hc_u.continuousOn
  have houter_int :
      IntervalIntegrable (fun r ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u *
        (fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r.toNNReal t +
          fbmCov H r.toNNReal u.toNNReal)) volume 0 (t : ℝ) := by
    have hrew : (fun r ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u *
        (fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r.toNNReal t +
          fbmCov H r.toNNReal u.toNNReal)) =
        fun r ↦ ψ' r * ∫ u in (0 : ℝ)..(t : ℝ), φ' u *
          (fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r.toNNReal t +
            fbmCov H r.toNNReal u.toNNReal) := by
      ext r
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hrew]
    refine hψ_int.mul_continuousOn ?_
    have hc_prod2 : Continuous fun p : ℝ × ℝ ↦
        fbmCov H t t - fbmCov H t p.2.toNNReal - fbmCov H p.1.toNNReal t +
          fbmCov H p.1.toNNReal p.2.toNNReal :=
      ((continuous_const.sub (hc_right.comp continuous_snd)).sub
        (hc_left.comp continuous_fst)).add hc_prod
    have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦
        fbmCov H t t - fbmCov H t p.2.toNNReal - fbmCov H p.1.toNNReal t +
          fbmCov H p.1.toNNReal p.2.toNNReal)
        (Icc 0 (t : ℝ) ×ˢ Icc 0 (t : ℝ)) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc_prod2.continuousOn
    rw [Metric.continuousOn_iff]
    intro r₀ hr₀ ε hε
    let Mφ : ℝ := (∫ u in (0 : ℝ)..(t : ℝ), |φ' u|) + 1
    have hMφ_pos : 0 < Mφ := by
      have : 0 ≤ ∫ u in (0 : ℝ)..(t : ℝ), |φ' u| :=
        intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc
      (ε / Mφ) (by positivity)
    refine ⟨δ, hδ_pos, fun r hr hdist ↦ ?_⟩
    rw [uIcc_of_le t.coe_nonneg] at hr hr₀
    rw [Real.dist_eq] at hdist ⊢
    have hint1 : IntervalIntegrable (fun u ↦ φ' u *
        (fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r.toNNReal t +
          fbmCov H r.toNNReal u.toNNReal)) volume 0 (t : ℝ) :=
      hφ_int.mul_continuousOn
        (hc_prod2.comp (continuous_const (y := r).prodMk continuous_id)).continuousOn
    have hint2 : IntervalIntegrable (fun u ↦ φ' u *
        (fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r₀.toNNReal t +
          fbmCov H r₀.toNNReal u.toNNReal)) volume 0 (t : ℝ) :=
      hφ_int.mul_continuousOn
        (hc_prod2.comp (continuous_const (y := r₀).prodMk continuous_id)).continuousOn
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine (intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg).trans_lt ?_
    have hmono : (∫ u in (0 : ℝ)..(t : ℝ),
        |φ' u * (fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r.toNNReal t +
            fbmCov H r.toNNReal u.toNNReal) -
          φ' u * (fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r₀.toNNReal t +
            fbmCov H r₀.toNNReal u.toNNReal)|) ≤
        ∫ u in (0 : ℝ)..(t : ℝ), |φ' u| * (ε / Mφ) := by
      refine intervalIntegral.integral_mono_on t.coe_nonneg (hint1.sub hint2).abs
        (hφ_int.abs.mul_const _) fun u hu ↦ ?_
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hdist_p : dist (r, u) (r₀, u) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        exact max_lt hdist hδ_pos
      have hres := hδ (r, u) ⟨hr, hu⟩ (r₀, u) ⟨hr₀, hu⟩ hdist_p
      rw [Real.dist_eq] at hres
      exact hres.le
    refine hmono.trans_lt ?_
    rw [intervalIntegral.integral_mul_const]
    have h1 : (∫ u in (0 : ℝ)..(t : ℝ), |φ' u|) < Mφ := by dsimp only [Mφ]; linarith
    calc (∫ u in (0 : ℝ)..(t : ℝ), |φ' u|) * (ε / Mφ)
      _ < Mφ * (ε / Mφ) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε := mul_div_cancel₀ _ hMφ_pos.ne'
  have hcomb :
      (∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H t t) -
        (∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H t u.toNNReal) -
        (∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H r.toNNReal t) +
        (∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          ψ' r * φ' u * fbmCov H r.toNNReal u.toNNReal) =
        ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          ψ' r * φ' u * fbmCov H ((t : ℝ) - r).toNNReal ((t : ℝ) - u).toNNReal := by
    have h1 : IntervalIntegrable
        (fun r ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H t t) volume 0 (t : ℝ) := by
      have : (fun r ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H t t) =
          fun r ↦ ψ' r * ((∫ u in (0 : ℝ)..(t : ℝ), φ' u) * fbmCov H t t) := by
        ext r; rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [this]; exact hψ_int.mul_const _
    have h2 : IntervalIntegrable
        (fun r ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H t u.toNNReal)
        volume 0 (t : ℝ) := by
      have : (fun r ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H t u.toNNReal) =
          fun r ↦ ψ' r * (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t u.toNNReal) := by
        ext r; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [this]; exact hψ_int.mul_const _
    have h3 : IntervalIntegrable
        (fun r ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H r.toNNReal t)
        volume 0 (t : ℝ) := by
      have : (fun r ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H r.toNNReal t) =
          fun r ↦ (ψ' r * fbmCov H r.toNNReal t) * (∫ u in (0 : ℝ)..(t : ℝ), φ' u) := by
        ext r
        have hrew_u : (∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H r.toNNReal t) =
            ∫ u in (0 : ℝ)..(t : ℝ), (ψ' r * fbmCov H r.toNNReal t) * φ' u :=
          intervalIntegral.integral_congr fun u _ ↦ by ring
        rw [hrew_u, intervalIntegral.integral_const_mul]
      rw [this]; exact hint_ψ_left.mul_const _
    have h4 : IntervalIntegrable
        (fun r ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H r.toNNReal u.toNNReal)
        volume 0 (t : ℝ) := by
      have hrew4 :
          (fun r ↦ ∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H r.toNNReal u.toNNReal) =
          fun r ↦ (∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u *
              (fbmCov H t t - fbmCov H t u.toNNReal - fbmCov H r.toNNReal t +
                fbmCov H r.toNNReal u.toNNReal)) -
            (∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H t t) +
            (∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H t u.toNNReal) +
            (∫ u in (0 : ℝ)..(t : ℝ), ψ' r * φ' u * fbmCov H r.toNNReal t) := by
        ext r
        have i1 : IntervalIntegrable (fun u ↦ ψ' r * φ' u * fbmCov H t t) volume 0 (t : ℝ) := by
          simpa only [mul_assoc] using (hφ_int.const_mul (ψ' r)).mul_const _
        have i2 : IntervalIntegrable
            (fun u ↦ ψ' r * φ' u * fbmCov H t u.toNNReal) volume 0 (t : ℝ) := by
          simpa only [mul_assoc] using hint_φ_right.const_mul (ψ' r)
        have i3 : IntervalIntegrable
            (fun u ↦ ψ' r * φ' u * fbmCov H r.toNNReal t) volume 0 (t : ℝ) := by
          simpa only [mul_assoc] using (hφ_int.const_mul (ψ' r)).mul_const _
        have i4 : IntervalIntegrable
            (fun u ↦ ψ' r * φ' u * fbmCov H r.toNNReal u.toNNReal) volume 0 (t : ℝ) := by
          simpa only [mul_assoc, Function.comp_def, id_eq] using
            (hφ_int.const_mul (ψ' r)).mul_continuousOn
              (hc_prod.comp (continuous_const (y := r).prodMk continuous_id)).continuousOn
        rw [← intervalIntegral.integral_sub (hinner_int r) i1,
          ← intervalIntegral.integral_add ((hinner_int r).sub i1) i2,
          ← intervalIntegral.integral_add (((hinner_int r).sub i1).add i2) i3]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hrew4]; exact ((houter_int.sub h1).add h2).add h3
    rw [← intervalIntegral.integral_sub h1 h2,
      ← intervalIntegral.integral_sub (h1.sub h2) h3,
      ← intervalIntegral.integral_add ((h1.sub h2).sub h3) h4]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    have i1 : IntervalIntegrable (fun u ↦ ψ' r * φ' u * fbmCov H t t) volume 0 (t : ℝ) := by
      simpa only [mul_assoc] using (hφ_int.const_mul (ψ' r)).mul_const _
    have i2 : IntervalIntegrable
        (fun u ↦ ψ' r * φ' u * fbmCov H t u.toNNReal) volume 0 (t : ℝ) := by
      simpa only [mul_assoc] using hint_φ_right.const_mul (ψ' r)
    have i3 : IntervalIntegrable
        (fun u ↦ ψ' r * φ' u * fbmCov H r.toNNReal t) volume 0 (t : ℝ) := by
      simpa only [mul_assoc] using (hφ_int.const_mul (ψ' r)).mul_const _
    have i4 : IntervalIntegrable
        (fun u ↦ ψ' r * φ' u * fbmCov H r.toNNReal u.toNNReal) volume 0 (t : ℝ) := by
      simpa only [mul_assoc, Function.comp_def, id_eq] using
        (hφ_int.const_mul (ψ' r)).mul_continuousOn
          (hc_prod.comp (continuous_const (y := r).prodMk continuous_id)).continuousOn
    rw [← intervalIntegral.integral_sub i1 i2,
      ← intervalIntegral.integral_sub (i1.sub i2) i3,
      ← intervalIntegral.integral_add ((i1.sub i2).sub i3) i4]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    have hinc := fbmCov_increment_inner hH t hr hu
    linear_combination ψ' r * φ' u * hinc
  have hterm_φ :
      ψ 0 * (∫ u in (0 : ℝ)..(t : ℝ), φ' u) * fbmCov H t t -
        ψ 0 * (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t u.toNNReal) =
        ψ 0 * ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t ((t : ℝ) - u).toNNReal := by
    rw [mul_assoc, ← mul_sub, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (hφ_int.mul_const _) hint_φ_right]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    linear_combination φ' u * fbmCov_sub_right hH t hu
  have hterm_ψ :
      φ 0 * (∫ r in (0 : ℝ)..(t : ℝ), ψ' r) * fbmCov H t t -
        φ 0 * (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H r.toNNReal t) =
        φ 0 * ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H ((t : ℝ) - r).toNNReal t := by
    rw [mul_assoc, ← mul_sub, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (hψ_int.mul_const _) hint_ψ_left]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hr
    linear_combination ψ' r * fbmCov_sub_left hH t hr
  rw [hψt, hφt]
  have hlin :
      (((ψ 0 + ∫ r in (0 : ℝ)..(t : ℝ), ψ' r) * (φ 0 + ∫ u in (0 : ℝ)..(t : ℝ), φ' u) *
          fbmCov H t t -
        (ψ 0 + ∫ r in (0 : ℝ)..(t : ℝ), ψ' r) *
          ∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t u.toNNReal) -
        (φ 0 + ∫ u in (0 : ℝ)..(t : ℝ), φ' u) *
          ∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H r.toNNReal t) +
        ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          ψ' r * φ' u * fbmCov H r.toNNReal u.toNNReal =
      ψ 0 * φ 0 * fbmCov H t t +
        ψ 0 * (∫ u in (0 : ℝ)..(t : ℝ), φ' u * fbmCov H t ((t : ℝ) - u).toNNReal) +
        φ 0 * (∫ r in (0 : ℝ)..(t : ℝ), ψ' r * fbmCov H ((t : ℝ) - r).toNNReal t) +
        ∫ r in (0 : ℝ)..(t : ℝ), ∫ u in (0 : ℝ)..(t : ℝ),
          ψ' r * φ' u * fbmCov H ((t : ℝ) - r).toNNReal ((t : ℝ) - u).toNNReal := by
    linear_combination hprod_expand - hcross1 - hcross2 + hcomb + hterm_φ + hterm_ψ
  rw [hlin, fbmCov_self hH.ne' t]

end InitialIncrementCovariance

/-! ### Three unified `H ∈ (0, 1)` modal kernel theorems -/

section ModalBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Inverse-problem covariance positivity (Theorem 4.1, Equation (4.5))**:
across all `H ∈ (0, 1)`, the cross-covariance `E_{mn} = Cov[I_T(φₘ), I_T(φₙ); P]` satisfies
`E_{mn} ≥ exp (-(λₘ + λₙ) a₁ T) * T ^ (2H) > 0`. -/
public theorem covariance_wienerIntegralFbm_modeKernel_pos
    {H : ℝ} (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    {a : ℝ → ℝ} {a₀ a₁ T R₀ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hT : 0 < T) (hR₀ : 0 < R₀) (m n : ℕ) :
    Real.exp (-(eigenvalue R₀ m + eigenvalue R₀ n) * a₁ * T) * T ^ (2 * H) ≤
      cov[wienerIntegralFbm hX hH0 ⟨T, hT.le⟩ (modeKernel a R₀ T m) (modeKernelDeriv a R₀ T m),
        wienerIntegralFbm hX hH0 ⟨T, hT.le⟩ (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] ∧
    0 < cov[wienerIntegralFbm hX hH0 ⟨T, hT.le⟩ (modeKernel a R₀ T m) (modeKernelDeriv a R₀ T m),
      wienerIntegralFbm hX hH0 ⟨T, hT.le⟩ (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] := by
  let tT : ℝ≥0 := ⟨T, hT.le⟩
  rw [covariance_wienerIntegralFbm_eq_inner hX hH0 tT
    (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl m)
    (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n),
    inner_wienerIntegralFbm_eq_initial_increment hX hH0 tT
      (fun u hu ↦ modeKernel_ftc ha hT.le le_rfl m hu)
      (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl m)
      (fun u hu ↦ modeKernel_ftc ha hT.le le_rfl n hu)
      (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n)]
  have hφm0 : 0 ≤ modeKernel a R₀ T m 0 := (modeKernel_pos a R₀ T m 0).le
  have hφn0 : 0 ≤ modeKernel a R₀ T n 0 := (modeKernel_pos a R₀ T n 0).le
  have ht2 : 0 ≤ ∫ u in (0 : ℝ)..T,
      modeKernelDeriv a R₀ T n u * fbmCov H tT (T - u).toNNReal :=
    intervalIntegral.integral_nonneg hT.le fun u hu ↦
      mul_nonneg (modeKernelDeriv_nonneg ha hR₀ hu.1 hu.2 n) (fbmCov_nonneg hH0 _ _)
  have ht3 : 0 ≤ ∫ r in (0 : ℝ)..T,
      modeKernelDeriv a R₀ T m r * fbmCov H (T - r).toNNReal tT :=
    intervalIntegral.integral_nonneg hT.le fun r hr ↦
      mul_nonneg (modeKernelDeriv_nonneg ha hR₀ hr.1 hr.2 m) (fbmCov_nonneg hH0 _ _)
  have ht4 : 0 ≤ ∫ r in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T,
      modeKernelDeriv a R₀ T m r * modeKernelDeriv a R₀ T n u *
        fbmCov H (T - r).toNNReal (T - u).toNNReal :=
    intervalIntegral.integral_nonneg hT.le fun r hr ↦
      intervalIntegral.integral_nonneg hT.le fun u hu ↦
        mul_nonneg (mul_nonneg (modeKernelDeriv_nonneg ha hR₀ hr.1 hr.2 m)
          (modeKernelDeriv_nonneg ha hR₀ hu.1 hu.2 n)) (fbmCov_nonneg hH0 _ _)
  have hgm := modeKernel_ge_exp_upper ha hR₀ le_rfl hT.le le_rfl m
  have hgn := modeKernel_ge_exp_upper ha hR₀ le_rfl hT.le le_rfl n
  rw [sub_zero] at hgm hgn
  have hprod_ge : Real.exp (-(eigenvalue R₀ m + eigenvalue R₀ n) * a₁ * T) ≤
      modeKernel a R₀ T m 0 * modeKernel a R₀ T n 0 := by
    rw [show -(eigenvalue R₀ m + eigenvalue R₀ n) * a₁ * T =
      -eigenvalue R₀ m * a₁ * T + -eigenvalue R₀ n * a₁ * T by ring, Real.exp_add]
    exact mul_le_mul hgm hgn (Real.exp_nonneg _) hφm0
  have hT_pow : 0 < T ^ (2 * H) := Real.rpow_pos_of_pos hT _
  have hlower : Real.exp (-(eigenvalue R₀ m + eigenvalue R₀ n) * a₁ * T) * T ^ (2 * H) ≤
      modeKernel a R₀ T m 0 * modeKernel a R₀ T n 0 * T ^ (2 * H) +
        modeKernel a R₀ T m 0 * (∫ u in (0 : ℝ)..T,
          modeKernelDeriv a R₀ T n u * fbmCov H tT (T - u).toNNReal) +
        modeKernel a R₀ T n 0 * (∫ r in (0 : ℝ)..T,
          modeKernelDeriv a R₀ T m r * fbmCov H (T - r).toNNReal tT) +
        ∫ r in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T,
          modeKernelDeriv a R₀ T m r * modeKernelDeriv a R₀ T n u *
            fbmCov H (T - r).toNNReal (T - u).toNNReal := by
    have h1 := mul_le_mul_of_nonneg_right hprod_ge hT_pow.le
    nlinarith
  refine ⟨hlower, lt_of_lt_of_le (mul_pos (Real.exp_pos _) hT_pow) hlower⟩

/-- **Direct-problem uniform variance bound (Section 3, Equations (3.5)–(3.11))**:
for every `H ∈ (0, 1)`, `t ∈ [0, T]`, and `n : ℕ`,
`Var[I_t(φₙ); P] ≤ t ^ (2H)`. -/
public theorem variance_wienerIntegralFbm_modeKernel_le
    {H : ℝ} (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H)
    {a : ℝ → ℝ} {a₀ a₁ T R₀ t : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hR₀ : 0 < R₀) (ht0 : 0 ≤ t) (htT : t ≤ T) (n : ℕ) :
    Var[wienerIntegralFbm hX hH0 ⟨t, ht0⟩ (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n); P] ≤
      t ^ (2 * H) := by
  let tt : ℝ≥0 := ⟨t, ht0⟩
  rw [← covariance_self
      (Lp.stronglyMeasurable (wienerIntegralFbm hX hH0 tt
        (modeKernel a R₀ t n) (modeKernelDeriv a R₀ t n))).aemeasurable,
    covariance_wienerIntegralFbm_eq_inner hX hH0 tt
      (intervalIntegrable_modeKernelDeriv ha ht0 htT n)
      (intervalIntegrable_modeKernelDeriv ha ht0 htT n),
    inner_wienerIntegralFbm_eq_initial_increment hX hH0 tt
      (fun u hu ↦ modeKernel_ftc ha ht0 htT n hu)
      (intervalIntegrable_modeKernelDeriv ha ht0 htT n)
      (fun u hu ↦ modeKernel_ftc ha ht0 htT n hu)
      (intervalIntegrable_modeKernelDeriv ha ht0 htT n)]
  have hφ0_nonneg : 0 ≤ modeKernel a R₀ t n 0 := (modeKernel_pos a R₀ t n 0).le
  have hφ0_le : modeKernel a R₀ t n 0 ≤ 1 := modeKernel_le_one ha hR₀ le_rfl ht0 htT n
  have hint_deriv :
      (∫ u in (0 : ℝ)..t, modeKernelDeriv a R₀ t n u) = 1 - modeKernel a R₀ t n 0 := by
    have h := modeKernel_ftc (R₀ := R₀) ha ht0 htT n ⟨ht0, le_rfl⟩
    rw [modeKernel_self] at h
    exact h.symm
  have ht2_le : (∫ u in (0 : ℝ)..t,
      modeKernelDeriv a R₀ t n u * fbmCov H tt (t - u).toNNReal) ≤
      (1 - modeKernel a R₀ t n 0) * t ^ (2 * H) := by
    rw [← hint_deriv, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on ht0
      ((intervalIntegrable_modeKernelDeriv ha ht0 htT n).mul_continuousOn (by
        have h : Continuous fun u : ℝ ↦ fbmCov H tt (t - u).toNNReal := by
          have h1 := (continuous_fbmCov_nnreal hH0).comp
            (continuous_const (y := t).prodMk
              (continuous_const (y := t).sub continuous_id))
          have heq : t.toNNReal = tt := Real.toNNReal_of_nonneg ht0
          simpa only [Function.comp_def, Pi.sub_apply, id_eq, heq] using h1
        exact h.continuousOn))
      ((intervalIntegrable_modeKernelDeriv ha ht0 htT n).mul_const _) fun u hu ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (modeKernelDeriv_nonneg ha hR₀ hu.1 (hu.2.trans htT) n)
    refine fbmCov_le_rpow_max hH0 le_rfl ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]
    change t - u ≤ t; linarith [hu.1]
  have ht3_le : (∫ r in (0 : ℝ)..t,
      modeKernelDeriv a R₀ t n r * fbmCov H (t - r).toNNReal tt) ≤
      (1 - modeKernel a R₀ t n 0) * t ^ (2 * H) := by
    simp_rw [fbmCov_symm H _ tt]; exact ht2_le
  have ht4_le : (∫ r in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t,
      modeKernelDeriv a R₀ t n r * modeKernelDeriv a R₀ t n u *
        fbmCov H (t - r).toNNReal (t - u).toNNReal) ≤
      (1 - modeKernel a R₀ t n 0) ^ 2 * t ^ (2 * H) := by
    have hinner_le : ∀ r ∈ Icc (0 : ℝ) t,
        (∫ u in (0 : ℝ)..t, modeKernelDeriv a R₀ t n r * modeKernelDeriv a R₀ t n u *
          fbmCov H (t - r).toNNReal (t - u).toNNReal) ≤
          modeKernelDeriv a R₀ t n r * ((1 - modeKernel a R₀ t n 0) * t ^ (2 * H)) := by
      intro r hr
      have hr_nonneg := modeKernelDeriv_nonneg (t := t) ha hR₀ hr.1 (hr.2.trans htT) n
      have hrew : (∫ u in (0 : ℝ)..t, modeKernelDeriv a R₀ t n r * modeKernelDeriv a R₀ t n u *
          fbmCov H (t - r).toNNReal (t - u).toNNReal) =
          modeKernelDeriv a R₀ t n r * ∫ u in (0 : ℝ)..t,
            modeKernelDeriv a R₀ t n u * fbmCov H (t - r).toNNReal (t - u).toNNReal := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ hr_nonneg
      rw [← hint_deriv, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on ht0
        ((intervalIntegrable_modeKernelDeriv ha ht0 htT n).mul_continuousOn (by
          have h : Continuous fun u : ℝ ↦ fbmCov H (t - r).toNNReal (t - u).toNNReal :=
            (continuous_fbmCov_nnreal hH0).comp
              ((continuous_const (y := t - r)).prodMk
                (continuous_const (y := t).sub continuous_id))
          exact h.continuousOn))
        ((intervalIntegrable_modeKernelDeriv ha ht0 htT n).mul_const _) fun u hu ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (modeKernelDeriv_nonneg ha hR₀ hu.1 (hu.2.trans htT) n)
      refine fbmCov_le_rpow_max (T := tt) hH0 ?_ ?_
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hr.2)]
        change t - r ≤ t; linarith [hr.1]
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]
        change t - u ≤ t; linarith [hu.1]
    have houter_int : IntervalIntegrable
        (fun r ↦ ∫ u in (0 : ℝ)..t, modeKernelDeriv a R₀ t n r * modeKernelDeriv a R₀ t n u *
          fbmCov H (t - r).toNNReal (t - u).toNNReal) volume 0 t := by
      have hrew :
          (fun r ↦ ∫ u in (0 : ℝ)..t, modeKernelDeriv a R₀ t n r * modeKernelDeriv a R₀ t n u *
            fbmCov H (t - r).toNNReal (t - u).toNNReal) =
          fun r ↦ modeKernelDeriv a R₀ t n r * ∫ u in (0 : ℝ)..t,
            modeKernelDeriv a R₀ t n u * fbmCov H (t - r).toNNReal (t - u).toNNReal := by
        ext r; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hrew]
      refine (intervalIntegrable_modeKernelDeriv ha ht0 htT n).mul_continuousOn ?_
      have hc2 : Continuous fun p : ℝ × ℝ ↦ fbmCov H (t - p.1).toNNReal (t - p.2).toNNReal :=
        (continuous_fbmCov_nnreal hH0).comp
          ((continuous_const (y := t).sub continuous_fst).prodMk
            (continuous_const (y := t).sub continuous_snd))
      have huc :
          UniformContinuousOn (fun p : ℝ × ℝ ↦ fbmCov H (t - p.1).toNNReal (t - p.2).toNNReal)
            (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc2.continuousOn
      rw [Metric.continuousOn_iff]
      intro r₀ hr₀ ε hε
      let Mφ : ℝ := (∫ u in (0 : ℝ)..t, |modeKernelDeriv a R₀ t n u|) + 1
      have hMφ_pos : 0 < Mφ := by
        have : 0 ≤ ∫ u in (0 : ℝ)..t, |modeKernelDeriv a R₀ t n u| :=
          intervalIntegral.integral_nonneg ht0 fun _ _ ↦ abs_nonneg _
        linarith
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / Mφ) (by positivity)
      refine ⟨δ, hδ_pos, fun r hr hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have i1 : IntervalIntegrable
          (fun u ↦ modeKernelDeriv a R₀ t n u * fbmCov H (t - r).toNNReal (t - u).toNNReal)
          volume 0 t :=
        (intervalIntegrable_modeKernelDeriv ha ht0 htT n).mul_continuousOn
          (hc2.comp (continuous_const.prodMk continuous_id)).continuousOn
      have i2 : IntervalIntegrable
          (fun u ↦ modeKernelDeriv a R₀ t n u * fbmCov H (t - r₀).toNNReal (t - u).toNNReal)
          volume 0 t :=
        (intervalIntegrable_modeKernelDeriv ha ht0 htT n).mul_continuousOn
          (hc2.comp (continuous_const.prodMk continuous_id)).continuousOn
      rw [← intervalIntegral.integral_sub i1 i2]
      refine (intervalIntegral.abs_integral_le_integral_abs ht0).trans_lt ?_
      have hm : (∫ u in (0 : ℝ)..t,
          |modeKernelDeriv a R₀ t n u * fbmCov H (t - r).toNNReal (t - u).toNNReal -
            modeKernelDeriv a R₀ t n u * fbmCov H (t - r₀).toNNReal (t - u).toNNReal|) ≤
          ∫ u in (0 : ℝ)..t, |modeKernelDeriv a R₀ t n u| * (ε / Mφ) := by
        refine intervalIntegral.integral_mono_on ht0 (i1.sub i2).abs
          ((intervalIntegrable_modeKernelDeriv ha ht0 htT n).abs.mul_const _) fun u hu ↦ ?_
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hdp : dist (r, u) (r₀, u) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          exact max_lt hdist hδ_pos
        have hres := hδ (r, u) ⟨uIcc_of_le ht0 ▸ hr, hu⟩ (r₀, u) ⟨uIcc_of_le ht0 ▸ hr₀, hu⟩ hdp
        rw [Real.dist_eq] at hres
        exact hres.le
      refine hm.trans_lt ?_
      rw [intervalIntegral.integral_mul_const]
      have h1 : (∫ u in (0 : ℝ)..t, |modeKernelDeriv a R₀ t n u|) < Mφ := by
        dsimp only [Mφ]; linarith
      calc (∫ u in (0 : ℝ)..t, |modeKernelDeriv a R₀ t n u|) * (ε / Mφ)
        _ < Mφ * (ε / Mφ) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = ε := mul_div_cancel₀ _ hMφ_pos.ne'
    refine (intervalIntegral.integral_mono_on ht0 houter_int
      ((intervalIntegrable_modeKernelDeriv ha ht0 htT n).mul_const _) hinner_le).trans_eq ?_
    rw [intervalIntegral.integral_mul_const, hint_deriv]
    ring
  have hsum :
      modeKernel a R₀ t n 0 * modeKernel a R₀ t n 0 * t ^ (2 * H) +
        modeKernel a R₀ t n 0 * ((1 - modeKernel a R₀ t n 0) * t ^ (2 * H)) +
        modeKernel a R₀ t n 0 * ((1 - modeKernel a R₀ t n 0) * t ^ (2 * H)) +
        (1 - modeKernel a R₀ t n 0) ^ 2 * t ^ (2 * H) = t ^ (2 * H) := by ring
  change modeKernel a R₀ t n 0 * modeKernel a R₀ t n 0 * t ^ (2 * H) +
      modeKernel a R₀ t n 0 *
        (∫ u in (0 : ℝ)..t, modeKernelDeriv a R₀ t n u * fbmCov H tt (t - u).toNNReal) +
      modeKernel a R₀ t n 0 *
        (∫ r in (0 : ℝ)..t, modeKernelDeriv a R₀ t n r * fbmCov H (t - r).toNNReal tt) +
      (∫ r in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t,
        modeKernelDeriv a R₀ t n r * modeKernelDeriv a R₀ t n u *
          fbmCov H (t - r).toNNReal (t - u).toNNReal) ≤ t ^ (2 * H)
  nlinarith

private lemma mul_integral_exp_mul_rpow_le {c T α : ℝ}
    (hc : 0 < c) (hT : 0 ≤ T) (hα0 : 0 < α) (hα2 : α < 2) :
    c * ∫ s in (0 : ℝ)..T, Real.exp (-c * s) * s ^ α ≤
      (1 / (α + 1) + 6 / (2 - α)) * c ^ (-α) := by
  have hint_all : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-c * s) * s ^ α) volume 0 T := by
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (-c * s) * s ^ α) (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
      exact (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).continuousOn
    exact hcont.intervalIntegrable
  let b : ℝ := min T (1 / c)
  have hb0 : 0 ≤ b := le_min hT (by positivity)
  have hbT : b ≤ T := min_le_left T (1 / c)
  have hb1c : b ≤ 1 / c := min_le_right T (1 / c)
  have hsplit : (∫ s in (0 : ℝ)..T, Real.exp (-c * s) * s ^ α) =
      (∫ s in (0 : ℝ)..b, Real.exp (-c * s) * s ^ α) +
        ∫ s in b..T, Real.exp (-c * s) * s ^ α :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hb0 hbT)))
      (hint_all.mono_set (uIcc_subset_uIcc (Set.mem_uIcc_of_le hb0 hbT) Set.right_mem_uIcc))).symm
  have hleft : c * ∫ s in (0 : ℝ)..b, Real.exp (-c * s) * s ^ α ≤
      (1 / (α + 1)) * c ^ (-α) := by
    have hmono : (∫ s in (0 : ℝ)..b, Real.exp (-c * s) * s ^ α) ≤ ∫ s in (0 : ℝ)..b, s ^ α := by
      refine intervalIntegral.integral_mono_on hb0
        (hint_all.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hb0 hbT)))
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun s hs ↦ ?_
      have hexp1 : Real.exp (-c * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      exact mul_le_of_le_one_left (Real.rpow_nonneg hs.1 _) hexp1
    have hval : (∫ s in (0 : ℝ)..b, s ^ α) = b ^ (α + 1) / (α + 1) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
    have hpow_le : b ^ (α + 1) ≤ (1 / c) ^ (α + 1) :=
      Real.rpow_le_rpow hb0 hb1c (by linarith)
    have hpow_eq : c * ((1 / c) ^ (α + 1) / (α + 1)) = (1 / (α + 1)) * c ^ (-α) := by
      rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
      have h1 : c * c ^ (-(α + 1)) = c ^ (-α) := by
        conv_lhs => arg 1; rw [← Real.rpow_one c]
        rw [← Real.rpow_add hc]
        congr 1; ring
      calc c * (c ^ (-(α + 1)) / (α + 1))
        _ = (1 / (α + 1)) * (c * c ^ (-(α + 1))) := by ring
        _ = (1 / (α + 1)) * c ^ (-α) := by rw [h1]
    have hα1 : 0 < α + 1 := by linarith
    have hdiv_le : b ^ (α + 1) / (α + 1) ≤ (1 / c) ^ (α + 1) / (α + 1) :=
      div_le_div_of_nonneg_right hpow_le hα1.le
    calc c * ∫ s in (0 : ℝ)..b, Real.exp (-c * s) * s ^ α
      _ ≤ c * (b ^ (α + 1) / (α + 1)) := by nlinarith [hmono, hval]
      _ ≤ c * ((1 / c) ^ (α + 1) / (α + 1)) := by nlinarith [hdiv_le]
      _ = (1 / (α + 1)) * c ^ (-α) := hpow_eq
  have hright : c * ∫ s in b..T, Real.exp (-c * s) * s ^ α ≤
      (6 / (2 - α)) * c ^ (-α) := by
    rcases le_total T (1 / c) with hT1c | h1cT
    · have hb_eq : b = T := min_eq_left hT1c
      rw [hb_eq, intervalIntegral.integral_same, mul_zero]
      have : 0 < 2 - α := by linarith
      positivity
    · have hb_eq : b = 1 / c := min_eq_right h1cT
      rw [hb_eq]
      have h1c_pos : 0 < 1 / c := by positivity
      have hp_int :
          IntervalIntegrable (fun s : ℝ ↦ (6 / c ^ 3) * s ^ (α - 3)) volume (1 / c) T := by
        have hcont :
            ContinuousOn (fun s : ℝ ↦ (6 / c ^ 3) * s ^ (α - 3)) (uIcc (1 / c) T) := by
          rw [uIcc_of_le h1cT]
          refine continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦ Or.inl ?_)
          simp only [id_eq]
          linarith [hs.1, h1c_pos]
        exact hcont.intervalIntegrable
      have hmono : (∫ s in (1 / c)..T, Real.exp (-c * s) * s ^ α) ≤
          ∫ s in (1 / c)..T, (6 / c ^ 3) * s ^ (α - 3) := by
        refine intervalIntegral.integral_mono_on h1cT
          (hb_eq ▸ hint_all.mono_set
            (uIcc_subset_uIcc (Set.mem_uIcc_of_le hb0 hbT) Set.right_mem_uIcc))
          hp_int fun s hs ↦ ?_
        have hs_pos : 0 < s := lt_of_lt_of_le h1c_pos hs.1
        have hcs_nonneg : 0 ≤ c * s := by positivity
        have hsum := Real.sum_le_exp_of_nonneg hcs_nonneg 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one] at hsum
        have hcub : (c * s) ^ 3 / 6 ≤ Real.exp (c * s) := by
          have : 0 ≤ (c * s) ^ 2 := sq_nonneg _
          linarith
        have hexp_mul : Real.exp (-c * s) * Real.exp (c * s) = 1 := by
          rw [← Real.exp_add]; simp
        have hexp_le : Real.exp (-c * s) ≤ 6 / (c ^ 3 * s ^ 3) := by
          have h1 := mul_le_mul_of_nonneg_left hcub (Real.exp_nonneg (-c * s))
          rw [hexp_mul] at h1
          rw [le_div_iff₀ (by positivity)]
          linarith [show (c * s) ^ 3 = c ^ 3 * s ^ 3 by ring]
        have hrpow_eq : s ^ α / s ^ 3 = s ^ (α - 3) := by
          have hsub : α - 3 = α + (-3 : ℝ) := by ring
          rw [hsub, Real.rpow_add hs_pos, Real.rpow_neg hs_pos.le, ← div_eq_mul_inv]
          norm_cast
        calc Real.exp (-c * s) * s ^ α
          _ ≤ (6 / (c ^ 3 * s ^ 3)) * s ^ α :=
              mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hs_pos.le _)
          _ = (6 / c ^ 3) * (s ^ α / s ^ 3) := by ring
          _ = (6 / c ^ 3) * s ^ (α - 3) := by rw [hrpow_eq]
      have hval : (∫ s in (1 / c)..T, (6 / c ^ 3) * s ^ (α - 3)) =
          (6 / c ^ 3) * ((T ^ (α - 2) - (1 / c) ^ (α - 2)) / (α - 2)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow
            (Or.inr ⟨by linarith, fun h0 ↦ by rw [uIcc_of_le h1cT] at h0; linarith [h0.1]⟩)]
        have hpow : α - 3 + 1 = α - 2 := by ring
        rw [hpow]
      have h2α : 0 < 2 - α := by linarith
      have hbound_val : (T ^ (α - 2) - (1 / c) ^ (α - 2)) / (α - 2) ≤
          (1 / c) ^ (α - 2) / (2 - α) := by
        have hT_nonneg : 0 ≤ T ^ (α - 2) := Real.rpow_nonneg hT _
        have hrew : (T ^ (α - 2) - (1 / c) ^ (α - 2)) / (α - 2) =
            ((1 / c) ^ (α - 2) - T ^ (α - 2)) / (2 - α) := by
          rw [div_eq_div_iff (by linarith) (by linarith)]
          ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) h2α.le
      have halg : c * ((6 / c ^ 3) * ((1 / c) ^ (α - 2) / (2 - α))) =
          (6 / (2 - α)) * c ^ (-α) := by
        rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
        have hneg : -(α - 2) = 2 - α := by ring
        rw [hneg]
        have hc3 : c * (6 / c ^ 3) = 6 * c ^ (-2 : ℝ) := by
          have h1 : c ^ (-2 : ℝ) = (c ^ 2)⁻¹ := by
            rw [Real.rpow_neg hc.le]; norm_cast
          rw [h1]
          field_simp [hc.ne']
        have hmerge : c ^ (-2 : ℝ) * c ^ (2 - α) = c ^ (-α) := by
          rw [← Real.rpow_add hc]; congr 1; ring
        calc c * ((6 / c ^ 3) * (c ^ (2 - α) / (2 - α)))
          _ = (c * (6 / c ^ 3)) * c ^ (2 - α) / (2 - α) := by ring
          _ = (6 * c ^ (-2 : ℝ)) * c ^ (2 - α) / (2 - α) := by rw [hc3]
          _ = (6 / (2 - α)) * (c ^ (-2 : ℝ) * c ^ (2 - α)) := by ring
          _ = (6 / (2 - α)) * c ^ (-α) := by rw [hmerge]
      calc c * ∫ s in (1 / c)..T, Real.exp (-c * s) * s ^ α
        _ ≤ c * ∫ s in (1 / c)..T, (6 / c ^ 3) * s ^ (α - 3) :=
            mul_le_mul_of_nonneg_left hmono hc.le
        _ = c * ((6 / c ^ 3) * ((T ^ (α - 2) - (1 / c) ^ (α - 2)) / (α - 2))) := by rw [hval]
        _ ≤ c * ((6 / c ^ 3) * ((1 / c) ^ (α - 2) / (2 - α))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound_val (by positivity)) hc.le
        _ = (6 / (2 - α)) * c ^ (-α) := halg
  rw [hsplit, mul_add]
  linarith

/-- **Inverse-problem spectral decay (Theorem 4.2, Equation (4.7))**:
for every `H ∈ (0, 1)` and uniformly elliptic `a` on `[0, T]`, there exist constants
`C₁, C₂, C ≥ 0` independent of `n` such that for all `n : ℕ`,
`Var[I_T(φₙ); P] ≤ C₁ / λₙ + C₂ / λₙ ^ (2H) ≤ C / λₙ ^ min(2H, 1)`. -/
public theorem variance_wienerIntegralFbm_modeKernel_decay
    {H : ℝ} (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH1 : H < 1)
    {a : ℝ → ℝ} {a₀ a₁ T R₀ : ℝ}
    (ha : IsDiffusionCoeff a a₀ a₁ T) (hT : 0 < T) (hR₀ : 0 < R₀) :
    ∃ C₁ C₂ C : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C ∧
      ∀ n : ℕ,
        Var[wienerIntegralFbm hX hH0 ⟨T, hT.le⟩
            (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] ≤
          C₁ / eigenvalue R₀ n + C₂ / (eigenvalue R₀ n) ^ (2 * H) ∧
        Var[wienerIntegralFbm hX hH0 ⟨T, hT.le⟩
            (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] ≤
          C / (eigenvalue R₀ n) ^ min (2 * H) 1 := by
  have ha₀ : 0 < a₀ := ha.1
  have ha₁ : 0 < a₁ := lt_of_lt_of_le ha₀ ha.2.1
  let C₁ : ℝ := 3 * T ^ (2 * H) / (a₀ * T)
  let C₂ : ℝ := (a₁ / a₀) * (1 / (2 * H + 1) + 6 / (2 - 2 * H)) / a₀ ^ (2 * H)
  let lam₀ : ℝ := eigenvalue R₀ 0
  have hlam₀ : 0 < lam₀ := eigenvalue_pos hR₀ 0
  let C : ℝ := C₁ * max 1 (lam₀ ^ (2 * H - 1)) + C₂ * max 1 (lam₀ ^ (1 - 2 * H))
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have h2H2 : 0 < 2 - 2 * H := by linarith
  have hC₂ : 0 ≤ C₂ :=
    div_nonneg
      (mul_nonneg (div_nonneg ha₁.le ha₀.le)
        (add_nonneg (by positivity) (div_nonneg (by norm_num) h2H2.le)))
      (Real.rpow_nonneg ha₀.le _)
  have hC : 0 ≤ C :=
    add_nonneg (mul_nonneg hC₁ (le_trans zero_le_one (le_max_left _ _)))
      (mul_nonneg hC₂ (le_trans zero_le_one (le_max_left _ _)))
  refine ⟨C₁, C₂, C, hC₁, hC₂, hC, fun n ↦ ?_⟩
  let lamₙ : ℝ := eigenvalue R₀ n
  have hlamₙ : 0 < lamₙ := eigenvalue_pos hR₀ n
  have hlam₀_le : lam₀ ≤ lamₙ := (strictMono_eigenvalue hR₀).monotone (Nat.zero_le n)
  let tT : ℝ≥0 := ⟨T, hT.le⟩
  have hvar_eq :
      Var[wienerIntegralFbm hX hH0 tT (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] =
        modeKernel a R₀ T n 0 * modeKernel a R₀ T n 0 * T ^ (2 * H) +
          modeKernel a R₀ T n 0 * (∫ u in (0 : ℝ)..T,
            modeKernelDeriv a R₀ T n u * fbmCov H tT (T - u).toNNReal) +
          modeKernel a R₀ T n 0 * (∫ r in (0 : ℝ)..T,
            modeKernelDeriv a R₀ T n r * fbmCov H (T - r).toNNReal tT) +
          ∫ r in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T,
            modeKernelDeriv a R₀ T n r * modeKernelDeriv a R₀ T n u *
              fbmCov H (T - r).toNNReal (T - u).toNNReal := by
    rw [← covariance_self
        (Lp.stronglyMeasurable (wienerIntegralFbm hX hH0 tT
          (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n))).aemeasurable,
      covariance_wienerIntegralFbm_eq_inner hX hH0 tT
        (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n)
        (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n),
      inner_wienerIntegralFbm_eq_initial_increment hX hH0 tT
        (fun u hu ↦ modeKernel_ftc ha hT.le le_rfl n hu)
        (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n)
        (fun u hu ↦ modeKernel_ftc ha hT.le le_rfl n hu)
        (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n)]
    rfl
  have hφ0_nonneg : 0 ≤ modeKernel a R₀ T n 0 := (modeKernel_pos a R₀ T n 0).le
  have hφ0_le1 : modeKernel a R₀ T n 0 ≤ 1 := modeKernel_le_one ha hR₀ le_rfl hT.le le_rfl n
  have hφ0_exp : modeKernel a R₀ T n 0 ≤ 1 / (lamₙ * a₀ * T) := by
    have h1 := modeKernel_le_exp_lower ha hR₀ le_rfl hT.le le_rfl n
    rw [sub_zero] at h1
    have h2 : Real.exp (-lamₙ * a₀ * T) ≤ 1 / (lamₙ * a₀ * T) := by
      rw [show -lamₙ * a₀ * T = -(lamₙ * a₀ * T) by ring, Real.exp_neg, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      linarith [Real.add_one_le_exp (lamₙ * a₀ * T)]
    exact h1.trans h2
  have hint_deriv : (∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u) =
      1 - modeKernel a R₀ T n 0 := by
    have h := modeKernel_ftc (R₀ := R₀) ha hT.le le_rfl n ⟨hT.le, le_rfl⟩
    rw [modeKernel_self] at h
    exact h.symm
  have hterm1 : modeKernel a R₀ T n 0 * modeKernel a R₀ T n 0 * T ^ (2 * H) ≤
      (T ^ (2 * H) / (a₀ * T)) / lamₙ := by
    have h1 : modeKernel a R₀ T n 0 * modeKernel a R₀ T n 0 ≤ 1 * (1 / (lamₙ * a₀ * T)) :=
      mul_le_mul hφ0_le1 hφ0_exp hφ0_nonneg zero_le_one
    have h2 : 1 * (1 / (lamₙ * a₀ * T)) * T ^ (2 * H) = (T ^ (2 * H) / (a₀ * T)) / lamₙ := by
      field_simp [hlamₙ.ne', ha₀.ne', hT.ne']
    nlinarith [show (0 : ℝ) < T ^ (2 * H) by positivity]
  have hterm2 : modeKernel a R₀ T n 0 * (∫ u in (0 : ℝ)..T,
      modeKernelDeriv a R₀ T n u * fbmCov H tT (T - u).toNNReal) ≤
      (T ^ (2 * H) / (a₀ * T)) / lamₙ := by
    have hint_le : (∫ u in (0 : ℝ)..T,
        modeKernelDeriv a R₀ T n u * fbmCov H tT (T - u).toNNReal) ≤ T ^ (2 * H) := by
      have h1 : (∫ u in (0 : ℝ)..T,
          modeKernelDeriv a R₀ T n u * fbmCov H tT (T - u).toNNReal) ≤
          ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * T ^ (2 * H) := by
        refine intervalIntegral.integral_mono_on hT.le
          ((intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_continuousOn (by
            have h : Continuous fun u : ℝ ↦ fbmCov H tT (T - u).toNNReal := by
              have h1 := (continuous_fbmCov_nnreal hH0).comp
                (continuous_const (y := T).prodMk
                  (continuous_const (y := T).sub continuous_id))
              have heq : T.toNNReal = tT := Real.toNNReal_of_nonneg hT.le
              simpa only [Function.comp_def, Pi.sub_apply, id_eq, heq] using h1
            exact h.continuousOn))
          ((intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_const _) fun u hu ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (modeKernelDeriv_nonneg ha hR₀ hu.1 hu.2 n)
        refine fbmCov_le_rpow_max (T := tT) hH0 le_rfl ?_
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]
        change T - u ≤ T; linarith [hu.1]
      rw [intervalIntegral.integral_mul_const, hint_deriv] at h1
      nlinarith [show (0 : ℝ) < T ^ (2 * H) by positivity]
    have h2 : 1 / (lamₙ * a₀ * T) * T ^ (2 * H) = (T ^ (2 * H) / (a₀ * T)) / lamₙ := by
      field_simp [hlamₙ.ne', ha₀.ne', hT.ne']
    nlinarith [show (0 : ℝ) < T ^ (2 * H) by positivity]
  have hterm3 : modeKernel a R₀ T n 0 * (∫ r in (0 : ℝ)..T,
      modeKernelDeriv a R₀ T n r * fbmCov H (T - r).toNNReal tT) ≤
      (T ^ (2 * H) / (a₀ * T)) / lamₙ := by
    simp_rw [fbmCov_symm H _ tT]
    exact hterm2
  have hterm4 : (∫ r in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T,
      modeKernelDeriv a R₀ T n r * modeKernelDeriv a R₀ T n u *
        fbmCov H (T - r).toNNReal (T - u).toNNReal) ≤ C₂ / lamₙ ^ (2 * H) := by
    have hint_u : IntervalIntegrable
        (fun u ↦ modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H)) volume 0 T := by
      refine (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_continuousOn ?_
      have hcont : ContinuousOn (fun u : ℝ ↦ (T - u) ^ (2 * H)) (uIcc 0 T) := by
        rw [uIcc_of_le hT.le]
        exact ((continuous_const.sub continuous_id).rpow_const
          fun _ ↦ Or.inr (by positivity)).continuousOn
      exact hcont
    have hinner_le : ∀ r ∈ Icc (0 : ℝ) T,
        (∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n r * modeKernelDeriv a R₀ T n u *
          fbmCov H (T - r).toNNReal (T - u).toNNReal) ≤
          modeKernelDeriv a R₀ T n r *
            ((1 / 2) * (T - r) ^ (2 * H) + (1 / 2) *
              ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H)) := by
      intro r hr
      have hr_nonneg := modeKernelDeriv_nonneg (t := T) ha hR₀ hr.1 hr.2 n
      have hrew : (∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n r * modeKernelDeriv a R₀ T n u *
          fbmCov H (T - r).toNNReal (T - u).toNNReal) =
          modeKernelDeriv a R₀ T n r * ∫ u in (0 : ℝ)..T,
            modeKernelDeriv a R₀ T n u * fbmCov H (T - r).toNNReal (T - u).toNNReal := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ hr_nonneg
      have hdom_u : IntervalIntegrable
          (fun u ↦ modeKernelDeriv a R₀ T n u *
            ((1 / 2) * ((T - r) ^ (2 * H) + (T - u) ^ (2 * H))))
          volume 0 T := by
        have hrew_d :
            (fun u ↦ modeKernelDeriv a R₀ T n u *
              ((1 / 2) * ((T - r) ^ (2 * H) + (T - u) ^ (2 * H)))) =
            fun u ↦ modeKernelDeriv a R₀ T n u * ((1 / 2) * (T - r) ^ (2 * H)) +
              (1 / 2) * (modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H)) := by
          ext u; ring
        rw [hrew_d]
        exact ((intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_const _).add
          (hint_u.const_mul _)
      have hmono_u : (∫ u in (0 : ℝ)..T,
          modeKernelDeriv a R₀ T n u * fbmCov H (T - r).toNNReal (T - u).toNNReal) ≤
          ∫ u in (0 : ℝ)..T,
            modeKernelDeriv a R₀ T n u * ((1 / 2) * ((T - r) ^ (2 * H) + (T - u) ^ (2 * H))) := by
        refine intervalIntegral.integral_mono_on hT.le
          ((intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_continuousOn (by
            have h := (continuous_fbmCov_nnreal hH0).comp
              ((continuous_const (y := T - r)).prodMk
                (continuous_const (y := T).sub continuous_id))
            exact h.continuousOn))
          hdom_u fun u hu ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (modeKernelDeriv_nonneg ha hR₀ hu.1 hu.2 n)
        have hhs := fbmCov_le_half_sum hH0 (T - r).toNNReal (T - u).toNNReal
        rwa [Real.coe_toNNReal _ (sub_nonneg.mpr hr.2),
          Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)] at hhs
      refine hmono_u.trans ?_
      have hsplit_u : (∫ u in (0 : ℝ)..T,
          modeKernelDeriv a R₀ T n u * ((1 / 2) * ((T - r) ^ (2 * H) + (T - u) ^ (2 * H)))) =
          (∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * ((1 / 2) * (T - r) ^ (2 * H))) +
            ∫ u in (0 : ℝ)..T, (1 / 2) * (modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H)) := by
        rw [← intervalIntegral.integral_add
          ((intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_const _)
          (hint_u.const_mul _)]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hsplit_u, intervalIntegral.integral_mul_const, hint_deriv,
        intervalIntegral.integral_const_mul]
      have h1m : 1 - modeKernel a R₀ T n 0 ≤ 1 := by linarith
      have hrp : 0 ≤ (1 / 2) * (T - r) ^ (2 * H) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _)
      nlinarith
    have houter_int : IntervalIntegrable
        (fun r ↦ ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n r * modeKernelDeriv a R₀ T n u *
          fbmCov H (T - r).toNNReal (T - u).toNNReal) volume 0 T := by
      have hrew :
          (fun r ↦ ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n r * modeKernelDeriv a R₀ T n u *
            fbmCov H (T - r).toNNReal (T - u).toNNReal) =
          fun r ↦ modeKernelDeriv a R₀ T n r * ∫ u in (0 : ℝ)..T,
            modeKernelDeriv a R₀ T n u * fbmCov H (T - r).toNNReal (T - u).toNNReal := by
        ext r; rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ by ring
      rw [hrew]
      refine (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_continuousOn ?_
      have hc2 : Continuous fun p : ℝ × ℝ ↦ fbmCov H (T - p.1).toNNReal (T - p.2).toNNReal :=
        (continuous_fbmCov_nnreal hH0).comp
          ((continuous_const (y := T).sub continuous_fst).prodMk
            (continuous_const (y := T).sub continuous_snd))
      have huc :
          UniformContinuousOn (fun p : ℝ × ℝ ↦ fbmCov H (T - p.1).toNNReal (T - p.2).toNNReal)
            (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc2.continuousOn
      rw [Metric.continuousOn_iff]
      intro r₀ hr₀ ε hε
      let Mφ : ℝ := (∫ u in (0 : ℝ)..T, |modeKernelDeriv a R₀ T n u|) + 1
      have hMφ_pos : 0 < Mφ := by
        have : 0 ≤ ∫ u in (0 : ℝ)..T, |modeKernelDeriv a R₀ T n u| :=
          intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _
        linarith
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / Mφ) (by positivity)
      refine ⟨δ, hδ_pos, fun r hr hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have i1 : IntervalIntegrable
          (fun u ↦ modeKernelDeriv a R₀ T n u * fbmCov H (T - r).toNNReal (T - u).toNNReal)
          volume 0 T :=
        (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_continuousOn
          (hc2.comp (continuous_const (y := r).prodMk continuous_id)).continuousOn
      have i2 : IntervalIntegrable
          (fun u ↦ modeKernelDeriv a R₀ T n u * fbmCov H (T - r₀).toNNReal (T - u).toNNReal)
          volume 0 T :=
        (intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_continuousOn
          (hc2.comp (continuous_const (y := r₀).prodMk continuous_id)).continuousOn
      rw [← intervalIntegral.integral_sub i1 i2]
      refine (intervalIntegral.abs_integral_le_integral_abs hT.le).trans_lt ?_
      have hm : (∫ u in (0 : ℝ)..T,
          |modeKernelDeriv a R₀ T n u * fbmCov H (T - r).toNNReal (T - u).toNNReal -
            modeKernelDeriv a R₀ T n u * fbmCov H (T - r₀).toNNReal (T - u).toNNReal|) ≤
          ∫ u in (0 : ℝ)..T, |modeKernelDeriv a R₀ T n u| * (ε / Mφ) := by
        refine intervalIntegral.integral_mono_on hT.le (i1.sub i2).abs
          ((intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).abs.mul_const _) fun u hu ↦ ?_
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hdp : dist (r, u) (r₀, u) < δ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          exact max_lt hdist hδ_pos
        have hres :=
          hδ (r, u) ⟨uIcc_of_le hT.le ▸ hr, hu⟩ (r₀, u) ⟨uIcc_of_le hT.le ▸ hr₀, hu⟩ hdp
        rw [Real.dist_eq] at hres
        exact hres.le
      refine hm.trans_lt ?_
      rw [intervalIntegral.integral_mul_const]
      have h1 : (∫ u in (0 : ℝ)..T, |modeKernelDeriv a R₀ T n u|) < Mφ := by
        dsimp only [Mφ]; linarith
      calc (∫ u in (0 : ℝ)..T, |modeKernelDeriv a R₀ T n u|) * (ε / Mφ)
        _ < Mφ * (ε / Mφ) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = ε := mul_div_cancel₀ _ hMφ_pos.ne'
    have hdom_r : IntervalIntegrable
        (fun r ↦ modeKernelDeriv a R₀ T n r * ((1 / 2) * (T - r) ^ (2 * H) +
          (1 / 2) * ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H)))
        volume 0 T := by
      have hrew_r :
          (fun r ↦ modeKernelDeriv a R₀ T n r * ((1 / 2) * (T - r) ^ (2 * H) +
            (1 / 2) * ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H))) =
          fun r ↦ (1 / 2) * (modeKernelDeriv a R₀ T n r * (T - r) ^ (2 * H)) +
            modeKernelDeriv a R₀ T n r *
              ((1 / 2) * ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H)) := by
        ext r; ring
      rw [hrew_r]
      exact (hint_u.const_mul _).add
        ((intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_const _)
    have houter_le : (∫ r in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T,
        modeKernelDeriv a R₀ T n r * modeKernelDeriv a R₀ T n u *
          fbmCov H (T - r).toNNReal (T - u).toNNReal) ≤
        ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H) := by
      refine (intervalIntegral.integral_mono_on hT.le houter_int hdom_r hinner_le).trans ?_
      have hsplit_r :
          (∫ r in (0 : ℝ)..T, modeKernelDeriv a R₀ T n r * ((1 / 2) * (T - r) ^ (2 * H) +
            (1 / 2) * ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H))) =
          (1 / 2) * (∫ r in (0 : ℝ)..T, modeKernelDeriv a R₀ T n r * (T - r) ^ (2 * H)) +
            (∫ r in (0 : ℝ)..T, modeKernelDeriv a R₀ T n r) *
              ((1 / 2) * ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const,
          ← intervalIntegral.integral_add (hint_u.const_mul _)
            ((intervalIntegrable_modeKernelDeriv ha hT.le le_rfl n).mul_const _)]
        refine intervalIntegral.integral_congr fun r _ ↦ by ring
      rw [hsplit_r, hint_deriv]
      have hnonneg_u :
          0 ≤ ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H) :=
        intervalIntegral.integral_nonneg hT.le fun u hu ↦
          mul_nonneg (modeKernelDeriv_nonneg ha hR₀ hu.1 hu.2 n)
            (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
      nlinarith
    have hsub_s : (∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H)) =
        ∫ s in (0 : ℝ)..T, modeKernelDeriv a R₀ T n (T - s) * s ^ (2 * H) := by
      have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
        (fun s ↦ modeKernelDeriv a R₀ T n (T - s) * s ^ (2 * H)) T
      simpa only [sub_self, sub_zero, sub_sub_cancel] using h
    have hpt_s : (∫ s in (0 : ℝ)..T, modeKernelDeriv a R₀ T n (T - s) * s ^ (2 * H)) ≤
        (a₁ / a₀) *
          ((lamₙ * a₀) * ∫ s in (0 : ℝ)..T, Real.exp (-(lamₙ * a₀) * s) * s ^ (2 * H)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT.le
        (by
          have h : IntervalIntegrable
              (fun s ↦ modeKernelDeriv a R₀ T n (T - s) * s ^ (2 * H)) volume T 0 := by
            simpa only [sub_self, sub_zero, sub_sub_cancel] using hint_u.comp_sub_left T
          exact h.symm)
        (by
          have hcont : ContinuousOn
              (fun s : ℝ ↦
                (a₁ / a₀) * ((lamₙ * a₀) * (Real.exp (-(lamₙ * a₀) * s) * s ^ (2 * H))))
              (uIcc 0 T) := by
            rw [uIcc_of_le hT.le]
            exact continuousOn_const.mul (continuousOn_const.mul
              ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
                (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn))
          exact hcont.intervalIntegrable) fun s hs ↦ ?_
      have hTs : T - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
      have hφ_le := modeKernel_le_exp_lower ha hR₀ hTs.1 hTs.2 le_rfl n
      have hsub_Ts : T - (T - s) = s := sub_sub_cancel T s
      rw [hsub_Ts] at hφ_le
      unfold modeKernelDeriv
      have ha_le : a (T - s) ≤ a₁ := (ha.2.2.2 (T - s) hTs).2
      have hpow_nonneg : 0 ≤ s ^ (2 * H) := Real.rpow_nonneg hs.1 _
      have hexp_eq : Real.exp (-lamₙ * a₀ * s) = Real.exp (-(lamₙ * a₀) * s) := by ring_nf
      rw [hexp_eq] at hφ_le
      have h1 : lamₙ * a (T - s) * modeKernel a R₀ T n (T - s) ≤
          (a₁ / a₀) * ((lamₙ * a₀) * Real.exp (-(lamₙ * a₀) * s)) := by
        have hcoef : (a₁ / a₀) * (lamₙ * a₀) = lamₙ * a₁ := by field_simp [ha₀.ne']
        rw [← mul_assoc, hcoef]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ha_le hlamₙ.le) hφ_le
          (modeKernel_pos _ _ _ _ _).le (by positivity)
      calc lamₙ * a (T - s) * modeKernel a R₀ T n (T - s) * s ^ (2 * H)
        _ ≤ ((a₁ / a₀) * ((lamₙ * a₀) * Real.exp (-(lamₙ * a₀) * s))) * s ^ (2 * H) :=
            mul_le_mul_of_nonneg_right h1 hpow_nonneg
        _ = (a₁ / a₀) * ((lamₙ * a₀) * (Real.exp (-(lamₙ * a₀) * s) * s ^ (2 * H))) := by
            ring
    have hgamma := mul_integral_exp_mul_rpow_le (by positivity : 0 < lamₙ * a₀) hT.le
      (by positivity : 0 < 2 * H) (by linarith)
    have hpow_split : (lamₙ * a₀) ^ (-(2 * H)) = (1 / a₀ ^ (2 * H)) / lamₙ ^ (2 * H) := by
      rw [Real.mul_rpow hlamₙ.le ha₀.le, Real.rpow_neg hlamₙ.le, Real.rpow_neg ha₀.le]
      ring
    have hC₂_eq : (a₁ / a₀) * ((1 / (2 * H + 1) + 6 / (2 - 2 * H)) * (lamₙ * a₀) ^ (-(2 * H))) =
        C₂ / lamₙ ^ (2 * H) := by
      rw [hpow_split]; dsimp only [C₂]; ring
    calc (∫ r in (0 : ℝ)..T, ∫ u in (0 : ℝ)..T,
          modeKernelDeriv a R₀ T n r * modeKernelDeriv a R₀ T n u *
            fbmCov H (T - r).toNNReal (T - u).toNNReal)
      _ ≤ ∫ u in (0 : ℝ)..T, modeKernelDeriv a R₀ T n u * (T - u) ^ (2 * H) := houter_le
      _ = ∫ s in (0 : ℝ)..T, modeKernelDeriv a R₀ T n (T - s) * s ^ (2 * H) := hsub_s
      _ ≤ (a₁ / a₀) *
            ((lamₙ * a₀) * ∫ s in (0 : ℝ)..T, Real.exp (-(lamₙ * a₀) * s) * s ^ (2 * H)) :=
          hpt_s
      _ ≤ (a₁ / a₀) * ((1 / (2 * H + 1) + 6 / (2 - 2 * H)) * (lamₙ * a₀) ^ (-(2 * H))) :=
          mul_le_mul_of_nonneg_left hgamma (by positivity)
      _ = C₂ / lamₙ ^ (2 * H) := hC₂_eq
  have hbound1 :
      Var[wienerIntegralFbm hX hH0 tT (modeKernel a R₀ T n) (modeKernelDeriv a R₀ T n); P] ≤
        C₁ / lamₙ + C₂ / lamₙ ^ (2 * H) := by
    rw [hvar_eq]
    have hC₁_sum : (T ^ (2 * H) / (a₀ * T)) / lamₙ + (T ^ (2 * H) / (a₀ * T)) / lamₙ +
        (T ^ (2 * H) / (a₀ * T)) / lamₙ = C₁ / lamₙ := by dsimp only [C₁]; ring
    linarith
  refine ⟨hbound1, hbound1.trans ?_⟩
  rcases le_total (2 * H) 1 with hH_le | hH_ge
  · rw [min_eq_left hH_le]
    have hratio : 1 ≤ lamₙ / lam₀ := (one_le_div hlam₀).mpr hlam₀_le
    have hrpow_le : (lamₙ / lam₀) ^ (2 * H) ≤ (lamₙ / lam₀) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hratio hH_le
    rw [Real.rpow_one, Real.div_rpow hlamₙ.le hlam₀.le,
      div_le_div_iff₀ (by positivity) hlam₀] at hrpow_le
    have hinv1 : 1 / lamₙ ≤ lam₀ ^ (2 * H - 1) / lamₙ ^ (2 * H) := by
      rw [div_le_div_iff₀ hlamₙ (by positivity), one_mul]
      have hsub : 2 * H - 1 = 2 * H + (-1 : ℝ) := by ring
      rw [hsub, Real.rpow_add hlam₀, Real.rpow_neg hlam₀.le, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right hrpow_le (inv_nonneg.mpr hlam₀.le)
      calc lamₙ ^ (2 * H)
        _ = (lamₙ ^ (2 * H) * lam₀) * lam₀⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hlam₀.ne', mul_one]
        _ ≤ (lamₙ * lam₀ ^ (2 * H)) * lam₀⁻¹ := hmul
        _ = lam₀ ^ (2 * H) * lam₀⁻¹ * lamₙ := by ring
    have h1 : C₁ / lamₙ ≤ (C₁ * max 1 (lam₀ ^ (2 * H - 1))) / lamₙ ^ (2 * H) := by
      calc C₁ / lamₙ = C₁ * (1 / lamₙ) := by ring
        _ ≤ C₁ * (lam₀ ^ (2 * H - 1) / lamₙ ^ (2 * H)) :=
            mul_le_mul_of_nonneg_left hinv1 (by positivity)
        _ ≤ C₁ * (max 1 (lam₀ ^ (2 * H - 1)) / lamₙ ^ (2 * H)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
        _ = (C₁ * max 1 (lam₀ ^ (2 * H - 1))) / lamₙ ^ (2 * H) := by ring
    have h2 : C₂ / lamₙ ^ (2 * H) ≤ (C₂ * max 1 (lam₀ ^ (1 - 2 * H))) / lamₙ ^ (2 * H) := by
      have : C₂ ≤ C₂ * max 1 (lam₀ ^ (1 - 2 * H)) :=
        le_mul_of_one_le_right (by positivity) (le_max_left _ _)
      exact div_le_div_of_nonneg_right this (by positivity)
    calc C₁ / lamₙ + C₂ / lamₙ ^ (2 * H)
      _ ≤ (C₁ * max 1 (lam₀ ^ (2 * H - 1))) / lamₙ ^ (2 * H) +
            (C₂ * max 1 (lam₀ ^ (1 - 2 * H))) / lamₙ ^ (2 * H) := add_le_add h1 h2
      _ = C / lamₙ ^ (2 * H) := by dsimp only [C]; ring
  · rw [min_eq_right hH_ge, Real.rpow_one]
    have hratio : 1 ≤ lamₙ / lam₀ := (one_le_div hlam₀).mpr hlam₀_le
    have hrpow_le : (lamₙ / lam₀) ^ (1 : ℝ) ≤ (lamₙ / lam₀) ^ (2 * H) :=
      Real.rpow_le_rpow_of_exponent_le hratio hH_ge
    rw [Real.rpow_one, Real.div_rpow hlamₙ.le hlam₀.le,
      div_le_div_iff₀ hlam₀ (by positivity)] at hrpow_le
    have hinv2 : 1 / lamₙ ^ (2 * H) ≤ lam₀ ^ (1 - 2 * H) / lamₙ := by
      rw [div_le_div_iff₀ (by positivity) hlamₙ, one_mul]
      have hsub : 1 - 2 * H = 1 + -(2 * H) := by ring
      rw [hsub, Real.rpow_add hlam₀, Real.rpow_one, Real.rpow_neg hlam₀.le]
      have hpos : 0 < lam₀ ^ (2 * H) := Real.rpow_pos_of_pos hlam₀ _
      have hmul := mul_le_mul_of_nonneg_right hrpow_le (inv_nonneg.mpr hpos.le)
      calc lamₙ
        _ = (lamₙ * lam₀ ^ (2 * H)) * (lam₀ ^ (2 * H))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
        _ ≤ (lamₙ ^ (2 * H) * lam₀) * (lam₀ ^ (2 * H))⁻¹ := hmul
        _ = lam₀ * (lam₀ ^ (2 * H))⁻¹ * lamₙ ^ (2 * H) := by ring
    have h1 : C₁ / lamₙ ≤ (C₁ * max 1 (lam₀ ^ (2 * H - 1))) / lamₙ := by
      have : C₁ ≤ C₁ * max 1 (lam₀ ^ (2 * H - 1)) :=
        le_mul_of_one_le_right (by positivity) (le_max_left _ _)
      exact div_le_div_of_nonneg_right this hlamₙ.le
    have h2 : C₂ / lamₙ ^ (2 * H) ≤ (C₂ * max 1 (lam₀ ^ (1 - 2 * H))) / lamₙ := by
      calc C₂ / lamₙ ^ (2 * H) = C₂ * (1 / lamₙ ^ (2 * H)) := by ring
        _ ≤ C₂ * (lam₀ ^ (1 - 2 * H) / lamₙ) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ ≤ C₂ * (max 1 (lam₀ ^ (1 - 2 * H)) / lamₙ) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (le_max_right _ _) hlamₙ.le) (by positivity)
        _ = (C₂ * max 1 (lam₀ ^ (1 - 2 * H))) / lamₙ := by ring
    calc C₁ / lamₙ + C₂ / lamₙ ^ (2 * H)
      _ ≤ (C₁ * max 1 (lam₀ ^ (2 * H - 1))) / lamₙ +
            (C₂ * max 1 (lam₀ ^ (1 - 2 * H))) / lamₙ := add_le_add h1 h2
      _ = C / lamₙ := by dsimp only [C]; ring

end ModalBounds

end Papers.arxiv_2206_02359
