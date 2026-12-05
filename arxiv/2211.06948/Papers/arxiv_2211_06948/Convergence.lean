module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of the
   continuous version of the Moudafi's viscosity approximation method", arXiv:2211.06948,
   https://arxiv.org/abs/2211.06948. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2211_06948.ConvergenceBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Strong Convergence of Trajectories of `(CDS)` (Theorem 3.1, Steps 4–5)

This module builds on `Papers.arxiv_2211_06948.ConvergenceBounds` (Steps 2–3 and the residual
bound ) to formalize Steps 4 and 5 and the full statement of Theorem 3.1 from Ramzi May, *On the
convergence of the continuous version of the Moudafi's
viscosity approximation method* (`arXiv:2211.06948`, staged source `main.tex` dated September 27,
2023), proved under standard Lean axioms:

1. **Step 4** (`tendsto_cdsTrajectory_sub_apply_zero`,
   `limsup_inner_viscosityVPSol_cdsTrajectory_le_zero`): strong asymptotic regularity
   `x(t) - T(x(t)) → 0` and weak cluster-point inequality
   `limsup_{t → ∞} ⟪f(q*) - q*, x(t) - q*⟫ ≤ 0` via weak sequential compactness and Browder
   demiclosedness.
2. **Step 5 & full Theorem 3.1** (`tendsto_cdsTrajectory_viscosityVPSol`,
   `exists_and_eqOn_and_tendsto_isCDSTrajectory`): strong convergence `x(t) → q*` in `H` as
   `t → ∞`, together with global existence and uniqueness of the trajectory of `(CDS)`.

## Main declarations

- `Papers.arxiv_2211_06948.tendsto_cdsTrajectory_sub_apply_zero`,
  `Papers.arxiv_2211_06948.limsup_inner_viscosityVPSol_cdsTrajectory_le_zero`.
- `Papers.arxiv_2211_06948.tendsto_cdsTrajectory_viscosityVPSol`,
  `Papers.arxiv_2211_06948.exists_and_eqOn_and_tendsto_isCDSTrajectory`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.06948`, September 27, 2023):

- ,  (Section 3, Theorem 3.1, Step 4):
  `tendsto_cdsTrajectory_sub_apply_zero`, `limsup_inner_viscosityVPSol_cdsTrajectory_le_zero`.
-  (Section 3, Theorem 3.1, Step 5 & full statement):
  `tendsto_cdsTrajectory_viscosityVPSol`, `exists_and_eqOn_and_tendsto_isCDSTrajectory`.
-/

public section

namespace Papers.arxiv_2211_06948

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Steps 4 and 5: Asymptotic regularity, weak cluster points, and strong convergence -/

section Steps4And5Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma cdsTrajectory_sub_vp_deriv_ineq {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} (hθ_mem : ∀ t ∈ Ici (0 : ℝ), θ t ∈ Icc (0 : ℝ) 1)
    {x₀ : H} {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x)
    {q : H} (hq : IsViscosityVPSol C f T q) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    2 * ⟪derivWithin x (Ici 0) t, x t - q⟫ ≤
      -2 * (1 - α) * θ t * ‖x t - q‖ ^ 2 + 2 * θ t * ⟪f q - q, x t - q⟫ := by
  have hxt_mem : x t ∈ C := hx.mem_set ht
  have hqt_mem : q ∈ C := hq.mem_set
  have hTq : T q = q := hq.fixedPt
  have hθ₀ : 0 ≤ θ t := (hθ_mem t ht).1
  have hθ₁ : θ t ≤ 1 := (hθ_mem t ht).2
  let g := viscRhs C f T θ
  have hg_xt : g t (x t) = θ t • f (x t) + (1 - θ t) • T (x t) :=
    viscRhs_eq_of_mem f T θ t hxt_mem
  have hg_q : g t q - q = θ t • (f q - q) := by
    dsimp only [g]
    rw [viscRhs_eq_of_mem f T θ t hqt_mem, hTq]
    calc θ t • f q + (1 - θ t) • q - q
        = θ t • f q + (q - θ t • q) - q := by rw [sub_smul, one_smul]
      _ = θ t • f q - θ t • q := by abel
      _ = θ t • (f q - q) := (smul_sub (θ t) (f q) q).symm
  have hdx : derivWithin x (Ici 0) t = -(x t - q) + (g t q - q) + (g t (x t) - g t q) := by
    have h1 : derivWithin x (Ici 0) t + x t = g t (x t) := by
      rw [hg_xt]
      exact hx.derivWithin_add_eq ht
    calc derivWithin x (Ici 0) t = (derivWithin x (Ici 0) t + x t) - x t := by abel
      _ = g t (x t) - x t := by rw [h1]
      _ = -(x t - q) + (g t q - q) + (g t (x t) - g t q) := by abel
  have hinner_split : 2 * ⟪derivWithin x (Ici 0) t, x t - q⟫ =
      -2 * ‖x t - q‖ ^ 2 + 2 * θ t * ⟪f q - q, x t - q⟫ +
        2 * ⟪g t (x t) - g t q, x t - q⟫ := by
    rw [hdx, inner_add_left, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq,
      hg_q, inner_smul_left, RCLike.conj_to_real]
    ring
  have hlip_g : ⟪g t (x t) - g t q, x t - q⟫ ≤ (1 - (1 - α) * θ t) * ‖x t - q‖ ^ 2 := by
    calc ⟪g t (x t) - g t q, x t - q⟫
        ≤ ‖g t (x t) - g t q‖ * ‖x t - q‖ := real_inner_le_norm _ _
      _ ≤ ((1 - (1 - α) * θ t) * ‖x t - q‖) * ‖x t - q‖ :=
        mul_le_mul_of_nonneg_right
          (norm_viscRhs_sub_le hC_ne hC_closed hC_conv hα₀ hf_lip hT_lip hθ₀ hθ₁ (x t) q)
          (norm_nonneg _)
      _ = (1 - (1 - α) * θ t) * ‖x t - q‖ ^ 2 := by ring
  rw [hinner_split]
  linarith

/-- **Step 4**: under `(C'_1)`, `(C'_2)`, and `(C'_5)`, `x(t) - T(x(t)) → 0`
strongly in `H` as `t → ∞`. -/
theorem tendsto_cdsTrajectory_sub_apply_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty)
    {θ : ℝ → ℝ}
    (hθ_ac : ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ 0 T₀)
    (hθ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < θ t)
    (hθ_le_one : ∀ t ∈ Ici (0 : ℝ), θ t ≤ 1)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_int : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop)
    (hθ_cond5 : IntegrableOn (deriv θ) (Ici 0) volume ∨
      Tendsto (fun t ↦ deriv θ t / θ t) atTop (𝓝 0))
    {x₀ : H} {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x) :
    Tendsto (fun t ↦ x t - T (x t)) atTop (𝓝 0) := by
  have hθ_cont : ContinuousOn θ (Ici 0) := continuousOn_Ici_of_forall_ac hθ_ac
  obtain ⟨M, _, hM⟩ := exists_bound_cdsTrajectory_and_images hC_ne hC_closed hC_conv hα₀ hα₁
    hf_lip hT_lip hFix_ne hθ_cont (fun t ht ↦ ⟨(hθ_pos t ht).le, hθ_le_one t ht⟩) hx
  have hdx_tend := tendsto_derivWithin_cdsTrajectory_zero hC_ne hC_closed hC_conv hα₀ hα₁
    hf_lip hT_lip hFix_ne hθ_ac hθ_pos hθ_le_one hθ_int hθ_cond5 hx
  have hnorm_tend : Tendsto (fun t ↦ ‖x t - T (x t)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hθ_zero.const_mul M).add hdx_tend.norm)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact norm_cdsTrajectory_sub_apply_le hx hM ht (hθ_pos t ht).le
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend

/-- **Step 4** of Theorem 3.1: every weak cluster point of `x(t)` lies in
`fixedPointsOn C T`, hence `limsup_{t → ∞} ⟪f(q*) - q*, x(t) - q*⟫ ≤ 0`. -/
theorem limsup_inner_viscosityVPSol_cdsTrajectory_le_zero {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty)
    {θ : ℝ → ℝ}
    (hθ_ac : ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ 0 T₀)
    (hθ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < θ t)
    (hθ_le_one : ∀ t ∈ Ici (0 : ℝ), θ t ≤ 1)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_int : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop)
    (hθ_cond5 : IntegrableOn (deriv θ) (Ici 0) volume ∨
      Tendsto (fun t ↦ deriv θ t / θ t) atTop (𝓝 0))
    {x₀ : H} {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x) :
    Filter.limsup (fun t ↦ ⟪f (viscosityVPSol C f T) - viscosityVPSol C f T,
      x t - viscosityVPSol C f T⟫) atTop ≤ 0 := by
  have hθ_cont : ContinuousOn θ (Ici 0) := continuousOn_Ici_of_forall_ac hθ_ac
  let q := viscosityVPSol C f T
  have hq : IsViscosityVPSol C f T q :=
    isViscosityVPSol_viscosityVPSol hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip hFix_ne
  let R := max ‖x₀ - q‖ (‖f q - q‖ / (1 - α))
  have hbound_x : ∀ t ∈ Ici (0 : ℝ), ‖x t - q‖ ≤ R := fun t ht ↦
    norm_cdsTrajectory_sub_viscosityVPSol_le hC_ne hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip
      hFix_ne hθ_cont (fun s hs ↦ ⟨(hθ_pos s hs).le, hθ_le_one s hs⟩) hx ht
  let φ : ℝ → ℝ := fun t ↦ ⟪f q - q, x t - q⟫
  have hφ_bound : ∀ t ≥ (0 : ℝ), |φ t| ≤ ‖f q - q‖ * R := fun t ht ↦ by
    dsimp only [φ]
    calc |⟪f q - q, x t - q⟫| ≤ ‖f q - q‖ * ‖x t - q‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f q - q‖ * R := mul_le_mul_of_nonneg_left (hbound_x t ht) (norm_nonneg _)
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop φ :=
    ⟨‖f q - q‖ * R, eventually_map.mpr (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (le_abs_self _).trans (hφ_bound t ht))⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop φ :=
    IsBoundedUnder.isCoboundedUnder_le ⟨-(‖f q - q‖ * R), eventually_map.mpr (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      change -(‖f q - q‖ * R) ≤ φ t
      linarith [(neg_le_abs _).trans (hφ_bound t ht)])⟩
  obtain ⟨t, hφ_seq, ht_tend⟩ := exists_seq_tendsto_limsup hcobdd hbdd_above
  have hev_nonneg : ∀ᶠ n in atTop, 0 ≤ t n := ht_tend.eventually_mem (Ici_mem_atTop (0 : ℝ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_nonneg
  let t' : ℕ → ℝ := fun n ↦ t (n + N₀)
  have ht'_nonneg : ∀ n : ℕ, 0 ≤ t' n := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have ht'_tend : Tendsto t' atTop atTop := ht_tend.comp (tendsto_add_atTop_nat N₀)
  have hφ_seq' : Tendsto (fun n ↦ φ (t' n)) atTop (𝓝 (Filter.limsup φ atTop)) :=
    hφ_seq.comp (tendsto_add_atTop_nat N₀)
  have hseq_compact : IsSeqCompact (toWeakSpace ℝ H '' closedBall q R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall
        TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace q R)
  have hmem_ball : ∀ n : ℕ, toWeakSpace ℝ H (x (t' n)) ∈ toWeakSpace ℝ H '' closedBall q R :=
    fun n ↦ ⟨x (t' n), mem_closedBall_iff_norm.mpr (hbound_x (t' n) (ht'_nonneg n)), rfl⟩
  obtain ⟨w_inf, ⟨x_inf, hx_inf_ball, rfl⟩, ψ, hψ_mono, hw_tend⟩ := hseq_compact hmem_ball
  have hx_sub_T_tend : Tendsto (fun k ↦ x (t' (ψ k)) - T (x (t' (ψ k)))) atTop (𝓝 0) :=
    (tendsto_cdsTrajectory_sub_apply_zero hC_ne hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip
      hFix_ne hθ_ac hθ_pos hθ_le_one hθ_zero hθ_int hθ_cond5 hx).comp
      (ht'_tend.comp hψ_mono.tendsto_atTop)
  have hx_inf_fix : x_inf ∈ fixedPointsOn C T :=
    mem_fixedPointsOn_of_tendsto_toWeakSpace hC_closed hC_conv hT_lip
      (fun k ↦ hx.mem_set (ht'_nonneg (ψ k))) hw_tend hx_sub_T_tend
  have hvp_ineq : ⟪f q - q, x_inf - q⟫ ≤ 0 := hq.inner_le_zero hx_inf_fix
  have hφ_sub_lim : Tendsto (fun k ↦ φ (t' (ψ k))) atTop (𝓝 ⟪f q - q, x_inf - q⟫) := by
    have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_tend)
      (InnerProductSpace.toDual ℝ H (f q - q))
    have heq_fn : (fun k ↦ (InnerProductSpace.toDual ℝ H (f q - q)) (x (t' (ψ k)))) =
        fun k ↦ φ (t' (ψ k)) + ⟪f q - q, q⟫ := by
      ext k
      simp only [InnerProductSpace.toDual_apply_apply, φ]
      rw [inner_sub_right]
      ring
    rw [heq_fn, InnerProductSpace.toDual_apply_apply] at heval
    have hshift : Tendsto (fun k ↦ (φ (t' (ψ k)) + ⟪f q - q, q⟫) - ⟪f q - q, q⟫) atTop
        (𝓝 (⟪f q - q, x_inf⟫ - ⟪f q - q, q⟫)) :=
      heval.sub_const _
    simpa [φ, inner_sub_right] using hshift
  have hlim_eq : Filter.limsup φ atTop = ⟪f q - q, x_inf - q⟫ :=
    tendsto_nhds_unique (hφ_seq'.comp hψ_mono.tendsto_atTop) hφ_sub_lim
  dsimp only [φ] at hlim_eq
  rw [hlim_eq]
  exact hvp_ineq

/-- **Step 5 of Theorem 3.1**: if `x` is a trajectory of `(CDS)` and `θ`
satisfies `(C'_1)` (`θ(t) → 0`), `(C'_2)` (`∫_0^∞ θ(s) ds = ∞`), and `(C'_5)`
(`∫_0^∞ |θ'(s)| ds < ∞` or `θ'(t) / θ(t) → 0`), then `x(t)` converges strongly in `H` as
`t → ∞` to `q* = viscosityVPSol C f T`, the unique solution of `(VP)`. -/
theorem tendsto_cdsTrajectory_viscosityVPSol {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty)
    {θ : ℝ → ℝ}
    (hθ_ac : ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ 0 T₀)
    (hθ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < θ t)
    (hθ_le_one : ∀ t ∈ Ici (0 : ℝ), θ t ≤ 1)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_int : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop)
    (hθ_cond5 : IntegrableOn (deriv θ) (Ici 0) volume ∨
      Tendsto (fun t ↦ deriv θ t / θ t) atTop (𝓝 0))
    {x₀ : H} {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x) :
    Tendsto x atTop (𝓝 (viscosityVPSol C f T)) := by
  have hθ_cont : ContinuousOn θ (Ici 0) := continuousOn_Ici_of_forall_ac hθ_ac
  let q := viscosityVPSol C f T
  have hq : IsViscosityVPSol C f T q :=
    isViscosityVPSol_viscosityVPSol hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip hFix_ne
  let γ : ℝ := 1 - α
  have hγ : 0 < γ := sub_pos.mpr hα₁
  let Θ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, θ τ
  let u : ℝ → ℝ := fun t ↦ ‖x t - q‖ ^ 2
  let w : ℝ → ℝ := fun t ↦ max (⟪f q - q, x t - q⟫) 0
  have hΘ_cont : ContinuousOn Θ (Ici 0) := continuousOn_integral_zero_Ici hθ_cont
  have hu_cont : ContinuousOn u (Ici 0) :=
    (hx.continuousOn.sub continuousOn_const).norm.pow 2
  have hdx_cont : ContinuousOn (derivWithin x (Ici 0)) (Ici 0) :=
    hx.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hw_cont : ContinuousOn w (Ici 0) :=
    ContinuousOn.sup
      (ContinuousOn.inner continuousOn_const (hx.continuousOn.sub continuousOn_const))
      continuousOn_const
  have hu_bound : ∀ t ∈ Ici (0 : ℝ),
      u t ≤ Real.exp (-(2 * γ * Θ t)) * u 0 +
        2 * (Real.exp (-(2 * γ * Θ t)) *
          ∫ s in (0 : ℝ)..t, Real.exp (2 * γ * Θ s) * (θ s * w s)) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [Θ]
    · let F : ℝ → ℝ := fun s ↦ Real.exp (2 * γ * Θ s) * u s
      let F' : ℝ → ℝ := fun s ↦ Real.exp (2 * γ * Θ s) *
        (2 * γ * θ s * u s + 2 * ⟪derivWithin x (Ici 0) s, x s - q⟫)
      have hF_cont : ContinuousOn F (Icc 0 t) :=
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (hΘ_cont.mono Icc_subset_Ici_self))).mul
          (hu_cont.mono Icc_subset_Ici_self)
      have hF'_cont : ContinuousOn F' (Icc 0 t) :=
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (hΘ_cont.mono Icc_subset_Ici_self))).mul
          (((continuousOn_const.mul (hθ_cont.mono Icc_subset_Ici_self)).mul
            (hu_cont.mono Icc_subset_Ici_self)).add
            (continuousOn_const.mul
              ((hdx_cont.mono Icc_subset_Ici_self).inner
                ((hx.continuousOn.sub continuousOn_const).mono Icc_subset_Ici_self))))
      have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt F (F' s) s := fun s hs ↦ by
        have hii : IntervalIntegrable θ volume 0 s :=
          (hθ_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1.le
        have hΘ_d : HasDerivAt Θ (θ s) s :=
          (intervalIntegral.integral_hasStrictDerivAt_right hii
            ((hθ_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs.1)
            ((hθ_cont.mono Ioi_subset_Ici_self s hs.1).continuousAt
              (isOpen_Ioi.mem_nhds hs.1))).hasDerivAt
        have hu_d : HasDerivAt u (2 * ⟪derivWithin x (Ici 0) s, x s - q⟫) s := by
          simpa [real_inner_comm] using ((hx.hasDerivAt hs.1).sub_const q).norm_sq
        refine (((Real.hasDerivAt_exp (2 * γ * Θ s)).comp s (hΘ_d.const_mul (2 * γ))).mul hu_d
          ).congr_deriv ?_
        simp only [Function.comp_apply, F']
        ring
      have hF'_le : ∀ s ∈ Icc 0 t,
          F' s ≤ 2 * (Real.exp (2 * γ * Θ s) * (θ s * w s)) := fun s hs ↦ by
        have hstep := cdsTrajectory_sub_vp_deriv_ineq hC_ne hC_closed hC_conv hα₀ hf_lip hT_lip
          (fun r hr ↦ ⟨(hθ_pos r hr).le, hθ_le_one r hr⟩) hx hq hs.1
        have hle_w : ⟪f q - q, x s - q⟫ ≤ w s := le_max_left _ _
        have hθs_nn : 0 ≤ θ s := (hθ_pos s hs.1).le
        have h_inner_le : 2 * γ * θ s * u s + 2 * ⟪derivWithin x (Ici 0) s, x s - q⟫ ≤
            2 * (θ s * w s) := by
          dsimp only [u, γ]
          nlinarith
        calc F' s
            ≤ Real.exp (2 * γ * Θ s) * (2 * (θ s * w s)) :=
              mul_le_mul_of_nonneg_left h_inner_le (Real.exp_nonneg _)
          _ = 2 * (Real.exp (2 * γ * Θ s) * (θ s * w s)) := by ring
      have hrhs_ii : IntervalIntegrable (fun s ↦ 2 * (Real.exp (2 * γ * Θ s) * (θ s * w s)))
          volume 0 t := by
        have hcont : ContinuousOn (fun s ↦ 2 * (Real.exp (2 * γ * Θ s) * (θ s * w s))) (Icc 0 t) :=
          continuousOn_const.mul
            ((Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul (hΘ_cont.mono Icc_subset_Ici_self))).mul
              ((hθ_cont.mono Icc_subset_Ici_self).mul (hw_cont.mono Icc_subset_Ici_self)))
        exact hcont.intervalIntegrable_of_Icc ht_pos.le
      have hftc_F : F t - F 0 ≤ ∫ s in (0 : ℝ)..t, 2 * (Real.exp (2 * γ * Θ s) * (θ s * w s)) := by
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hF_cont hF_deriv
          (hF'_cont.intervalIntegrable_of_Icc ht_pos.le)]
        exact intervalIntegral.integral_mono_on ht_pos.le
          (hF'_cont.intervalIntegrable_of_Icc ht_pos.le) hrhs_ii hF'_le
      have hF0 : F 0 = u 0 := by simp [F, Θ]
      rw [hF0, intervalIntegral.integral_const_mul] at hftc_F
      have hcancel : Real.exp (-(2 * γ * Θ t)) * F t = u t := by
        dsimp only [F]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      calc u t = Real.exp (-(2 * γ * Θ t)) * F t := hcancel.symm
        _ ≤ Real.exp (-(2 * γ * Θ t)) *
              (u 0 + 2 * ∫ s in (0 : ℝ)..t, Real.exp (2 * γ * Θ s) * (θ s * w s)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        _ = Real.exp (-(2 * γ * Θ t)) * u 0 +
              2 * (Real.exp (-(2 * γ * Θ t)) *
                ∫ s in (0 : ℝ)..t, Real.exp (2 * γ * Θ s) * (θ s * w s)) := by ring
  have hlimsup := limsup_inner_viscosityVPSol_cdsTrajectory_le_zero hC_ne hC_closed hC_conv
    hα₀ hα₁ hf_lip hT_lip hFix_ne hθ_ac hθ_pos hθ_le_one hθ_zero hθ_int hθ_cond5 hx
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_ev_lt : ∀ᶠ t in atTop, ⟪f q - q, x t - q⟫ < ε := by
      have hlt : Filter.limsup (fun t ↦ ⟪f q - q, x t - q⟫) atTop < ε :=
        lt_of_le_of_lt hlimsup hε
      let R := max ‖x₀ - q‖ (‖f q - q‖ / (1 - α))
      have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ⟪f q - q, x t - q⟫) :=
        ⟨‖f q - q‖ * R, eventually_map.mpr (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          dsimp only [q, R]
          exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            (norm_cdsTrajectory_sub_viscosityVPSol_le hC_ne hC_closed hC_conv hα₀ hα₁ hf_lip hT_lip
              hFix_ne hθ_cont (fun s hs ↦ ⟨(hθ_pos s hs).le, hθ_le_one s hs⟩) hx ht)
            (norm_nonneg _)))⟩
      exact eventually_lt_of_limsup_lt hlt hbdd
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h_ev_lt
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have hw_nn : 0 ≤ w t := le_max_right _ _
    have hw_lt : w t < ε := max_lt (hT₀ t ht) hε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hw_nn]
    exact hw_lt
  have hgw_loc : LocallyIntegrableOn (fun s ↦ θ s * w s) (Ici 0) volume :=
    (hθ_cont.mul hw_cont).locallyIntegrableOn measurableSet_Ici
  have hgw_ratio : Tendsto (fun t ↦ (θ t * w t) / θ t) atTop (𝓝 0) := by
    refine hw_tend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [mul_div_cancel_left₀ _ (hθ_pos t ht).ne']
  have hdamp_tend := tendsto_exp_neg_mul_integral_zero (show 0 < 2 * γ by positivity)
    hθ_cont hθ_pos hθ_int hgw_loc (fun s hs ↦ mul_nonneg (hθ_pos s hs).le (le_max_right _ _))
    (Or.inr hgw_ratio)
  have hexp0_tend : Tendsto (fun t ↦ Real.exp (-(2 * γ * Θ t)) * u 0) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop (show 0 < 2 * γ by positivity) hθ_int)).mul_const _
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hexp0_tend.add (hdamp_tend.const_mul 2))
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hu_bound t ht
  have hnorm_tend : Tendsto (fun t ↦ ‖x t - q‖) atTop (𝓝 0) := by
    have hsqrt_tend : Tendsto (fun t ↦ Real.sqrt (u t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hu_tend
    exact hsqrt_tend.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend)

/-- **Full strong convergence theorem (Theorem 3.1, )**: `(CDS)` admits a unique
global `C^1` trajectory `x` in `C`, and under `(C'_1)`, `(C'_2)`, and `(C'_5)`, `x(t)` converges
strongly in `H` as `t → ∞` to `q* = viscosityVPSol C f T`, the unique solution of `(VP)`. -/
theorem exists_and_eqOn_and_tendsto_isCDSTrajectory {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (hf_maps : MapsTo f C C) (hT_maps : MapsTo T C C)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    (hFix_ne : (fixedPointsOn C T).Nonempty)
    {θ : ℝ → ℝ}
    (hθ_ac : ∀ T₀ ≥ (0 : ℝ), AbsolutelyContinuousOnInterval θ 0 T₀)
    (hθ_pos : ∀ t ∈ Ici (0 : ℝ), 0 < θ t)
    (hθ_le_one : ∀ t ∈ Ici (0 : ℝ), θ t ≤ 1)
    (hθ_zero : Tendsto θ atTop (𝓝 0))
    (hθ_int : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, θ s) atTop atTop)
    (hθ_cond5 : IntegrableOn (deriv θ) (Ici 0) volume ∨
      Tendsto (fun t ↦ deriv θ t / θ t) atTop (𝓝 0))
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    (∃ x : ℝ → H, IsCDSTrajectory C f T θ x₀ x ∧
      Tendsto x atTop (𝓝 (viscosityVPSol C f T))) ∧
      ∀ x₁ x₂ : ℝ → H,
        IsCDSTrajectory C f T θ x₀ x₁ →
        IsCDSTrajectory C f T θ x₀ x₂ →
        EqOn x₁ x₂ (Ici 0) := by
  have hθ_cont : ContinuousOn θ (Ici 0) := continuousOn_Ici_of_forall_ac hθ_ac
  obtain ⟨⟨x, hx⟩, huniq⟩ := exists_and_eqOn_isCDSTrajectory hC_ne hC_closed hC_conv hα₀ hα₁.le
    hf_maps hT_maps hf_lip hT_lip hθ_cont (fun t ht ↦ ⟨(hθ_pos t ht).le, hθ_le_one t ht⟩) hx₀
  exact ⟨⟨x, hx, tendsto_cdsTrajectory_viscosityVPSol hC_ne hC_closed hC_conv hα₀ hα₁
    hf_lip hT_lip hFix_ne hθ_ac hθ_pos hθ_le_one hθ_zero hθ_int hθ_cond5 hx⟩, huniq⟩

end Steps4And5Convergence

end Papers.arxiv_2211_06948
