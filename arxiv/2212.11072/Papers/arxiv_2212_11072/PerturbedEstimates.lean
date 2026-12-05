module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.BootstrapEstimates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Shifted-Exponential Duhamel and Perturbed Exterior Estimates (`arXiv:2212.11072v2`)

Shifted-exponential Duhamel identities (`\eqref{riv}`–`\eqref{siv}`), repaired Lemma 2.2, and
repaired Lemma 2.4 for all $\mu_0 \ge 0$ for
`arXiv:2212.11072v2` under standard Lean axioms (`main.tex:585–590,669–675,936–993`).
Repairs: second Duhamel integrand carries $e^{\mu_0\tau/2}$ and $\bar{a}(\tau)$; $A_\pm$ scales as
$e^{\mu_0\tau/2}$; Lemma 2.4 holds for all $\mu_0 \ge 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Perturbed Damping Mass & Shifted-Exponential Duhamel Identities -/

section PerturbedDampingAndDuhamel

private lemma isSeparatedDampingBound_sub_mu0 {μ₀ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ}
    {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) :
    IsSeparatedDampingBound (fun t x ↦ a t x - μ₀) a₁ a₂ Ca := by
  obtain ⟨ha_c1, M₀, hM₀_nn, hM₀⟩ := isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace
  have hdt {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
      derivWithin (fun τ ↦ a τ x - μ₀) (Ici 0) t = derivWithin (fun τ ↦ a τ x) (Ici 0) t := by
    have hs : HasDerivWithinAt (fun τ ↦ a τ x) _ (Ici 0) t :=
      (ha_c1.differentiableOn one_ne_zero (t, x) ⟨ht,
        mem_univ _⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
        (f := fun τ : ℝ ↦ (τ, x)) (t := Ici 0 ×ˢ univ) t
        ((hasDerivWithinAt_id t (Ici 0)).prodMk (hasDerivWithinAt_const t (Ici 0) x))
        fun _ hτ ↦ ⟨hτ, mem_univ _⟩
    rw [(hs.sub_const μ₀).derivWithin (uniqueDiffOn_Ici 0 t ht),
      hs.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hdx (t x : ℝ) : deriv (fun y ↦ a t y - μ₀) x = deriv (fun y ↦ a t y) x := deriv_sub_const _
  rw [isSeparatedDampingBound_iff, isBoundedC1HalfSpace_iff]
  refine ⟨⟨(ha_c1.sub contDiffOn_const).congr fun _ _ ↦ rfl, M₀ + μ₀,
      add_nonneg hM₀_nn ha.mu0_nonneg, fun t ht x ↦ ⟨(abs_sub _ _).trans (by
          rw [abs_of_nonneg ha.mu0_nonneg]; exact add_le_add (hM₀ t ht x).1 le_rfl),
        hdt ht x ▸ (hM₀ t ht x).2.1.trans (le_add_of_nonneg_right ha.mu0_nonneg),
        hdx t x ▸ (hM₀ t ht x).2.2.trans (le_add_of_nonneg_right ha.mu0_nonneg)⟩⟩,
    ha.boundedC1HalfLine, ha.boundedC1Real, fun _ ht ↦ ha.a₁_nonneg ht, ha.a₂_nonneg,
    fun t ht x ↦ by rw [hdt ht x, hdx t x]; exact ha.pointwise_bound ht x,
    ⟨ha.integrableOn_a₁, ha.integrable_a₂, ha.integral_add_eq⟩, ha.mul_deriv_nonpos⟩

/-- Pointwise $L^\infty$ bound $|a(t, x) - \mu_0| \le C_a$ for $(t, x) \in [0, \infty) \times
\mathbb{R}$ under `IsPerturbedDampingBound μ₀ a a₁ a₂ Ca`. -/
theorem abs_damping_sub_mu0_le_of_isPerturbedDampingBound {μ₀ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |a t x - μ₀| ≤ Ca :=
  abs_damping_le_of_isSeparatedDampingBound (isSeparatedDampingBound_sub_mu0 ha) ht x

/-- Pointwise $L^\infty$ bound $|a(t, x)| \le \mu_0 + C_a$ for $(t, x) \in [0, \infty) \times
\mathbb{R}$ under `IsPerturbedDampingBound μ₀ a a₁ a₂ Ca`. -/
theorem abs_damping_le_of_isPerturbedDampingBound {μ₀ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |a t x| ≤ μ₀ + Ca := by
  have htri := abs_sub_le (a t x) μ₀ 0; simp only [sub_zero, abs_of_nonneg ha.mu0_nonneg] at htri
  linarith [abs_damping_sub_mu0_le_of_isPerturbedDampingBound ha ht x]

private lemma hasDerivWithinAt_slab_time {F : ℝ → ℝ → ℝ} {t₀ t₁ : ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (DiagonalHyperbolic.spaceTimeSlab t₀ t₁))
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (x : ℝ) :
    HasDerivWithinAt (fun τ ↦ F τ x)
      (fderivWithin ℝ (Function.uncurry F) (DiagonalHyperbolic.spaceTimeSlab t₀ t₁)
        (t, x) (1, 0)) (Icc t₀ t₁) t :=
  ((hF.differentiableOn one_ne_zero (t, x)
    (DiagonalHyperbolic.mem_spaceTimeSlab.mpr ht)).hasFDerivWithinAt).comp_hasDerivWithinAt
    (f := fun τ : ℝ ↦ (τ, x)) (t := DiagonalHyperbolic.spaceTimeSlab t₀ t₁) t
    ((hasDerivWithinAt_id t (Icc t₀ t₁)).prodMk (hasDerivWithinAt_const t (Icc t₀ t₁) x))
    fun _ hτ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ

private lemma hasDerivWithinAt_slab_along_curve {F : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (DiagonalHyperbolic.spaceTimeSlab 0 T))
    {Φ : ℝ → ℝ} {t c : ℝ} (ht : t ∈ Icc 0 T) (hΦ : HasDerivWithinAt Φ c (Icc 0 T) t) :
    HasDerivWithinAt (fun τ ↦ F τ (Φ τ))
      (derivWithin (fun τ ↦ F τ (Φ t)) (Icc 0 T) t + c * deriv (fun y ↦ F t y) (Φ t))
      (Icc 0 T) t := by
  have hdf := (hF.differentiableOn one_ne_zero (t, Φ t)
    (DiagonalHyperbolic.mem_spaceTimeSlab.mpr ht)).hasFDerivWithinAt
  have h1 := hasDerivWithinAt_slab_time hF ht (Φ t)
  have h2 : HasDerivWithinAt (fun y ↦ F t y) _ univ (Φ t) := hdf.comp_hasDerivWithinAt
    (f := fun y : ℝ ↦ (t, y)) (t := DiagonalHyperbolic.spaceTimeSlab 0 T) (Φ t)
    ((hasDerivWithinAt_const (Φ t) univ t).prodMk (hasDerivWithinAt_id (Φ t) univ))
    fun _ _ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr ht
  refine (hdf.comp_hasDerivWithinAt (f := fun τ : ℝ ↦ (τ, Φ τ))
    (t := DiagonalHyperbolic.spaceTimeSlab 0 T) t ((hasDerivWithinAt_id t (Icc 0 T)).prodMk hΦ)
    fun _ hτ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ).congr_deriv ?_
  rw [show ((1 : ℝ), c) = (1, 0) + c • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul,
    ← h1.derivWithin (uniqueDiffOn_Icc hT t ht), ← (hasDerivWithinAt_univ.mp h2).deriv]

private lemma shifted_exp_transport_duhamel {f g : ℝ → ℝ → ℝ} {Φ b : ℝ → ℝ} {T t μ₀ : ℝ}
    (ht : t ∈ Icc 0 T)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (DiagonalHyperbolic.spaceTimeSlab 0 T))
    (hg : ContinuousOn (Function.uncurry g) (DiagonalHyperbolic.spaceTimeSlab 0 T))
    (hΦ_cont : ContinuousOn Φ (Icc 0 T)) (hb_cont : ContinuousOn b (Icc 0 T))
    {c : ℝ → ℝ} (hΦ_deriv : ∀ σ ∈ Ioo 0 T, HasDerivAt Φ (c σ) σ)
    (hpde : ∀ σ ∈ Ioo 0 T,
      deriv (fun τ ↦ f τ (Φ σ)) σ + c σ * deriv (fun y ↦ f σ y) (Φ σ) =
        -(b σ / 2) * (f σ (Φ σ) + g σ (Φ σ))) :
    Real.exp (μ₀ * t / 2) * f t (Φ t) = f 0 (Φ 0) -
      (∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) * (μ₀ * g τ (Φ τ) / 2)) -
      ∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) * ((b τ - μ₀) / 2) * (f τ (Φ τ) + g τ (Φ τ)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hT_pos := ht_pos.trans_le ht.2; have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hpath : MapsTo (fun σ : ℝ ↦ (σ, Φ σ)) (Icc 0 T) (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    fun _ hσ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hσ
  have hf_on := hf.continuousOn.comp (continuousOn_id.prodMk hΦ_cont) hpath
  have hg_on := hg.comp (continuousOn_id.prodMk hΦ_cont) hpath
  let E : ℝ → ℝ := fun τ ↦ Real.exp (μ₀ * τ / 2)
  have hE_c : Continuous E :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)
  let t₁ : ℝ → ℝ := fun τ ↦ E τ * (μ₀ * g τ (Φ τ) / 2)
  let t₂ : ℝ → ℝ := fun τ ↦ E τ * ((b τ - μ₀) / 2) * (f τ (Φ τ) + g τ (Φ τ))
  have h1_ii : IntervalIntegrable t₁ volume 0 t :=
    ((hE_c.continuousOn.mul ((continuousOn_const.mul (hg_on.mono hsub)).div_const 2)).mono
      (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have h2_ii : IntervalIntegrable t₂ volume 0 t :=
    (((hE_c.continuousOn.mul (((hb_cont.mono hsub).sub continuousOn_const).div_const 2)).mul
      ((hf_on.mono hsub).add (hg_on.mono hsub))).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hftc := integral_eq_sub_of_hasDerivAt_of_le (f := fun τ ↦ E τ * f τ (Φ τ))
    (f' := -(t₁ + t₂)) ht.1 (hE_c.continuousOn.mul (hf_on.mono hsub)) (fun σ hσ ↦ by
      have hσT : σ ∈ Ioo 0 T := ⟨hσ.1, hσ.2.trans_le ht.2⟩
      have hσ_icc := Ioo_subset_Icc_self hσT; have hnhds := Icc_mem_nhds hσT.1 hσT.2
      have hE_d : HasDerivAt E (E σ * (μ₀ / 2)) σ := ((Real.hasDerivAt_exp _).comp σ
        (((hasDerivAt_id σ).const_mul μ₀).div_const 2)).congr_deriv
        (by dsimp only [E]; simp only [id_eq]; ring)
      have hf_d := (hasDerivWithinAt_slab_along_curve hT_pos hf hσ_icc
        (hΦ_deriv σ hσT).hasDerivWithinAt).hasDerivAt hnhds
      have hft_eq := ((hasDerivWithinAt_slab_time hf hσ_icc (Φ σ)).hasDerivAt hnhds).deriv.symm ▸
        (hasDerivWithinAt_slab_time hf hσ_icc (Φ σ)).derivWithin (uniqueDiffOn_Icc hT_pos σ hσ_icc)
      rw [hft_eq, hpde σ hσT] at hf_d
      exact (hE_d.mul hf_d).congr_deriv (by simp only [Pi.neg_apply, Pi.add_apply, t₁, t₂]; ring))
    (h1_ii.add h2_ii).neg
  simp only [Pi.neg_apply, Pi.add_apply] at hftc
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add h1_ii h2_ii] at hftc
  have h0 : E 0 * f 0 (Φ 0) = f 0 (Φ 0) := by simp [E]
  dsimp only [E, t₁, t₂] at hftc h0; linarith

/-- Joint $C^1$ regularity of the Riemann invariants $r(u, v)$ and $s(u, v)$ on
$[0, T] \times \mathbb{R}$ for any classical non-vacuum Euler solution. -/
theorem contDiffOn_riemannRS_slab {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hcl : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) :
    ContDiffOn ℝ 1 (Function.uncurry fun τ y ↦ riemannR γ (u τ y) (v τ y))
        (DiagonalHyperbolic.spaceTimeSlab 0 T) ∧
      ContDiffOn ℝ 1 (Function.uncurry fun τ y ↦ riemannS γ (u τ y) (v τ y))
        (DiagonalHyperbolic.spaceTimeSlab 0 T) := by
  have hdiag := isClassicalDiagSolOn_riemannField hγ hcl
  let π (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  exact ⟨((π 0).contDiff.comp_contDiffOn hdiag.contDiffOn).congr fun p _ ↦
      (riemannField_zero γ u v p.1 p.2).symm,
    ((π 1).contDiff.comp_contDiffOn hdiag.contDiffOn).congr fun p _ ↦
      (riemannField_one γ u v p.1 p.2).symm⟩

private lemma exp_mul_riemann_char_eq {a : ℝ → ℝ → ℝ} {T : ℝ}
    (ha : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (μ₀ x : ℝ) {f g : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {c : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (DiagonalHyperbolic.spaceTimeSlab 0 T))
    (hg : ContinuousOn (Function.uncurry g) (DiagonalHyperbolic.spaceTimeSlab 0 T))
    (hΦ_c : ContinuousOn Φ (Icc 0 T)) (hΦ_self : Φ t = x)
    (hΦ_d : ∀ σ ∈ Ioo 0 T, HasDerivAt Φ (c σ) σ)
    (hpde : ∀ σ ∈ Ioo 0 T, deriv (fun τ ↦ f τ (Φ σ)) σ + c σ * deriv (fun y ↦ f σ y) (Φ σ) =
      -(a σ (Φ σ) / 2) * (f σ (Φ σ) + g σ (Φ σ))) :
    Real.exp (μ₀ * t / 2) * f t x = f 0 (Φ 0) -
      (∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) * (μ₀ * g τ (Φ τ) / 2)) -
      ∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) * ((a τ (Φ τ) - μ₀) / 2) *
        (f τ (Φ τ) + g τ (Φ τ)) := by
  have hb_c : ContinuousOn (fun σ ↦ a σ (Φ σ)) (Icc 0 T) :=
    (ha.comp (continuousOn_id.prodMk hΦ_c) fun _ hσ ↦ ⟨hσ.1, mem_univ _⟩).congr fun _ _ ↦ rfl
  simpa only [hΦ_self] using
    shifted_exp_transport_duhamel (μ₀ := μ₀) ht hf hg hΦ_c hb_c hΦ_d hpde

/-- Shifted-exponential Duhamel identity for the backward Riemann invariant $r$ along
$x_-(\cdot; t, x)$ (`\eqref{riv}`, `v2` `main.tex:585-587`), valid for all $\mu_0 \in \mathbb{R}$,
$\gamma > 1$, and continuous $a$ on $[0, \infty) \times \mathbb{R}$. -/
theorem exp_mul_riemannR_eq {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (μ₀ x : ℝ) :
    Real.exp (μ₀ * t / 2) * riemannR γ (u t x) (v t x) =
      riemannR γ (u₀ (charCurveMinus γ u t x 0)) (v₀ (charCurveMinus γ u t x 0)) -
        (∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) *
          (μ₀ * riemannS γ (u τ (charCurveMinus γ u t x τ))
            (v τ (charCurveMinus γ u t x τ)) / 2)) -
        ∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) *
          ((a τ (charCurveMinus γ u t x τ) - μ₀) / 2) *
          (riemannR γ (u τ (charCurveMinus γ u t x τ)) (v τ (charCurveMinus γ u t x τ)) +
            riemannS γ (u τ (charCurveMinus γ u t x τ)) (v τ (charCurveMinus γ u t x τ))) := by
  have hcl := hsol.isClassicalEulerDampedSolOn; have hdiag :=
    isClassicalDiagSolOn_riemannField hγ hcl
  obtain ⟨hr_c1, hs_c1⟩ := contDiffOn_riemannRS_slab hγ hcl
  simpa only [hcl.init_u, hcl.init_v] using exp_mul_riemann_char_eq ha ht μ₀ x hr_c1
    hs_c1.continuousOn (continuousOn_charCurveMinus hsol ht x) (charCurveMinus_self γ u ht.1 x)
    (fun σ hσ ↦ (hasDerivWithinAt_charCurveMinus hsol ht (Ioo_subset_Icc_self hσ) x).hasDerivAt
      (Icc_mem_nhds hσ.1 hσ.2)) fun σ hσ ↦ by
    simpa only [riemannField_zero, riemannField_one, eulerDiagSpeed_zero, eulerDiagSource_apply,
      specificVolumeOfRiemann_riemann hγ (hcl.u_pos (Ioo_subset_Icc_self hσ) _) _] using
      hdiag.pde_interior hσ (charCurveMinus γ u t x σ) 0

/-- Shifted-exponential Duhamel identity for the forward Riemann invariant $s$ along
$x_+(\cdot; t, x)$ (`\eqref{siv}`, `v2` `main.tex:588-590`), valid for all $\mu_0 \in \mathbb{R}$,
$\gamma > 1$, and continuous $a$ on $[0, \infty) \times \mathbb{R}$. -/
theorem exp_mul_riemannS_eq {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Icc 0 T) (μ₀ x : ℝ) :
    Real.exp (μ₀ * t / 2) * riemannS γ (u t x) (v t x) =
      riemannS γ (u₀ (charCurvePlus γ u t x 0)) (v₀ (charCurvePlus γ u t x 0)) -
        (∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) *
          (μ₀ * riemannR γ (u τ (charCurvePlus γ u t x τ))
            (v τ (charCurvePlus γ u t x τ)) / 2)) -
        ∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) *
          ((a τ (charCurvePlus γ u t x τ) - μ₀) / 2) *
          (riemannR γ (u τ (charCurvePlus γ u t x τ)) (v τ (charCurvePlus γ u t x τ)) +
            riemannS γ (u τ (charCurvePlus γ u t x τ)) (v τ (charCurvePlus γ u t x τ))) := by
  have hcl := hsol.isClassicalEulerDampedSolOn; have hdiag :=
    isClassicalDiagSolOn_riemannField hγ hcl
  obtain ⟨hr_c1, hs_c1⟩ := contDiffOn_riemannRS_slab hγ hcl
  simpa only [hcl.init_u, hcl.init_v, add_comm (riemannS _ _ _) (riemannR _ _ _)] using
    exp_mul_riemann_char_eq ha ht μ₀ x hs_c1 hr_c1.continuousOn
      (continuousOn_charCurvePlus hsol ht x) (charCurvePlus_self γ u ht.1 x)
      (fun σ hσ ↦ (hasDerivWithinAt_charCurvePlus hsol ht (Ioo_subset_Icc_self hσ) x).hasDerivAt
        (Icc_mem_nhds hσ.1 hσ.2)) fun σ hσ ↦ by
      rw [add_comm (riemannS _ _ _)]
      simpa only [riemannField_zero, riemannField_one, eulerDiagSpeed_one, eulerDiagSource_apply,
        specificVolumeOfRiemann_riemann hγ (hcl.u_pos (Ioo_subset_Icc_self hσ) _) _] using
        hdiag.pde_interior hσ (charCurvePlus γ u t x σ) 1

end PerturbedDampingAndDuhamel

/-! ### 2. Repaired Lemma 2.2 for Perturbed Damping -/

section PerturbedDampingFactorBounds

private lemma exp_half_integral_perturbed_signed_bounds {γ μ₀ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) {u₀ v₀ : ℝ → ℝ}
    {T τ : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) {Φ : ℝ → ℝ} (sgn : ℝ) (hΦ_c : ContinuousOn Φ (Icc 0 τ))
    (hsgn : (sgn = 1 ∧ Φ 0 ≤ Φ τ) ∨ (sgn = -1 ∧ Φ τ ≤ Φ 0))
    (hΦ_d : ∀ σ ∈ Ioo 0 τ, HasDerivAt Φ (sgn * lagrangianSoundSpeed γ (u σ (Φ σ))) σ)
    (hc : ∀ σ ∈ Icc 0 τ, lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ (Φ σ))) :
    (dampingFactorBound γ Ca)⁻¹ * Real.exp (μ₀ * τ / 2) ≤
        Real.exp (∫ σ in (0 : ℝ)..τ, a σ (Φ σ) / 2) ∧
      Real.exp (∫ σ in (0 : ℝ)..τ, a σ (Φ σ) / 2) ≤
        dampingFactorBound γ Ca * Real.exp (μ₀ * τ / 2) := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτT
  have ha₂_c : Continuous a₂ := ha.boundedC1Real.contDiff.continuous
  let A₂ : ℝ → ℝ := fun y ↦ ∫ ξ in (0 : ℝ)..y, a₂ ξ
  have hA₂_d (y : ℝ) : HasDerivAt A₂ (a₂ y) y := (ha₂_c.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hf_c : ContinuousOn (fun σ ↦ a₂ (Φ σ)) (Icc 0 τ) := ha₂_c.comp_continuousOn hΦ_c
  have hg_c : ContinuousOn (fun σ ↦ a₂ (Φ σ) * lagrangianSoundSpeed γ (u σ (Φ σ))) (Icc 0 τ) :=
    hf_c.mul ((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp
      ((DiagonalHyperbolic.spaceTimeSlab_def 0 T ▸ hcl.contDiffOn_u.continuousOn).comp
        (continuousOn_id.prodMk hΦ_c) fun _ hσ ↦ ⟨hsub hσ, mem_univ _⟩)
      fun σ hσ ↦ hcl.u_pos (hsub hσ) (Φ σ))
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hτ0
    (((continuous_iff_continuousAt.mpr fun y ↦ (hA₂_d y).continuousAt).comp_continuousOn
      hΦ_c).const_mul sgn)
    (fun σ hσ ↦ (((hA₂_d (Φ σ)).comp σ (hΦ_d σ hσ)).const_mul sgn).congr_deriv
      (by rcases hsgn with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> ring))
    (hg_c.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable
  have hspace_le : sgn * A₂ (Φ τ) - sgn * A₂ (Φ 0) ≤ Ca := by
    have hdiff : A₂ (Φ τ) - A₂ (Φ 0) = ∫ ξ in (Φ 0)..(Φ τ), a₂ ξ := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (ha₂_c.intervalIntegrable (μ := volume) 0 (Φ 0))
        (ha₂_c.intervalIntegrable (μ := volume) (Φ 0) (Φ τ))
      dsimp [A₂] at this ⊢; linarith
    rcases hsgn with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
    · rw [one_mul, one_mul, hdiff]; exact ha.intervalIntegral_space_le hle
    · rw [show -1 * A₂ (Φ τ) - -1 * A₂ (Φ 0) = -(A₂ (Φ τ) - A₂ (Φ 0)) by ring, hdiff,
        ← intervalIntegral.integral_symm]; exact ha.intervalIntegral_space_le hle
  have hmono : lagrangianSoundSpeed γ 1 / 4 * (∫ σ in (0 : ℝ)..τ, a₂ (Φ σ)) ≤
      ∫ σ in (0 : ℝ)..τ, a₂ (Φ σ) * lagrangianSoundSpeed γ (u σ (Φ σ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hτ0 ((hf_c.const_mul _).mono
      (by rw [uIcc_of_le hτ0])).intervalIntegrable
      (hg_c.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable
      fun σ hσ ↦ by nlinarith [hc σ hσ, ha.a₂_nonneg (Φ σ)]
  have hc1 := lagrangianSoundSpeed_pos (γ := γ) one_pos
  have hspace : (∫ σ in (0 : ℝ)..τ, a₂ (Φ σ)) ≤ 4 / lagrangianSoundSpeed γ 1 * Ca :=
    ((le_div_iff₀' (by positivity : 0 < lagrangianSoundSpeed γ 1 / 4)).mpr
      (hmono.trans (hftc.le.trans hspace_le))).trans_eq (by field_simp [hc1.ne'])
  have ha₁_c : ContinuousOn a₁ (Icc 0 τ) :=
    (isBoundedC1HalfLine_iff.mp ha.boundedC1HalfLine).1.continuousOn.mono Icc_subset_Ici_self
  have hb_c : ContinuousOn (fun σ ↦ (a σ (Φ σ) - μ₀) / 2) (Icc 0 τ) :=
    (((isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn.comp
      (continuousOn_id.prodMk hΦ_c) fun _ hσ ↦ ⟨hσ.1, mem_univ _⟩).sub
      (continuousOn_const (c := μ₀))).div_const 2
  have habs_int : |∫ σ in (0 : ℝ)..τ, (a σ (Φ σ) - μ₀) / 2| ≤
      (1 + 4 / lagrangianSoundSpeed γ 1) * Ca / 2 := calc
    _ ≤ ∫ σ in (0 : ℝ)..τ, |(a σ (Φ σ) - μ₀) / 2| :=
      intervalIntegral.abs_integral_le_integral_abs hτ0
    _ ≤ ∫ σ in (0 : ℝ)..τ, (a₁ σ + a₂ (Φ σ)) / 2 := intervalIntegral.integral_mono_on hτ0
        (hb_c.abs.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable
        (((ha₁_c.add hf_c).div_const 2).mono (by rw [uIcc_of_le hτ0])).intervalIntegrable
        fun σ hσ ↦ by
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
          linarith [ha.pointwise_bound hσ.1 (Φ σ), abs_nonneg (deriv (fun y ↦ a σ y) (Φ σ)),
            abs_nonneg (derivWithin (fun r ↦ a r (Φ σ)) (Ici 0) σ)]
    _ = ((∫ σ in (0 : ℝ)..τ, a₁ σ) + ∫ σ in (0 : ℝ)..τ, a₂ (Φ σ)) / 2 := by
        simp_rw [div_eq_mul_inv]; rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_add (ha₁_c.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable
            (hf_c.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable]
    _ ≤ (1 + 4 / lagrangianSoundSpeed γ 1) * Ca / 2 := by linarith [ha.intervalIntegral_time_le hτ0]
  have hsplit : (∫ σ in (0 : ℝ)..τ, a σ (Φ σ) / 2) =
      μ₀ * τ / 2 + ∫ σ in (0 : ℝ)..τ, (a σ (Φ σ) - μ₀) / 2 := by
    rw [intervalIntegral.integral_congr (fun σ _ ↦ show a σ (Φ σ) / 2 =
          μ₀ / 2 + (a σ (Φ σ) - μ₀) / 2 by ring), intervalIntegral.integral_add
        intervalIntegrable_const (hb_c.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring_nf
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs_int
  rw [hsplit, Real.exp_add, dampingFactorBound_def, ← Real.exp_neg]
  have hE := (Real.exp_pos (μ₀ * τ / 2)).le
  exact ⟨(mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlo) hE),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhi) hE).trans_eq (mul_comm _ _)⟩

/-- Regional uniform bounds on `dampingFactorPlus` over `exteriorDomainPlus` for
`IsPerturbedDampingBound`. -/
theorem dampingFactorPlus_bounds_on_exteriorDomainPlus_of_isPerturbedDampingBound {γ μ₀ : ℝ}
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ}
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x : ℝ}
    (hx : x ∈ exteriorDomainPlus γ u x₀ t) :
    (dampingFactorBound γ Ca)⁻¹ * Real.exp (μ₀ * τ / 2) ≤ dampingFactorPlus γ a u τ t x ∧
      dampingFactorPlus γ a u τ t x ≤ dampingFactorBound γ Ca * Real.exp (μ₀ * τ / 2) := by
  have ht : t ∈ Icc 0 T := ⟨hτ0.trans hτt, htT⟩; have hτT : τ ≤ T := hτt.trans htT
  rw [dampingFactorPlus_def]
  refine exp_half_integral_perturbed_signed_bounds ha hsol hτ0 hτT 1
    ((continuousOn_charCurvePlus hsol ht x).mono (Icc_subset_Icc_right hτT))
    (Or.inl ⟨rfl, (charCurvePlus_comp hsol ht ⟨hτ0, hτT⟩ ⟨le_rfl, hτ0.trans hτT⟩ x).symm ▸
      charCurvePlus_le_self_of_le hsol le_rfl hτ0 hτT _⟩) ?_
    fun σ hσ ↦ hc_lo σ ⟨hσ.1, (hσ.2.trans hτt).trans htT⟩ _
      (charCurvePlus_mem_exteriorDomainPlus_of_mem hsol hσ.1 (hσ.2.trans hτt) htT hx)
  intro σ hσ; rw [one_mul]
  exact (hasDerivWithinAt_charCurvePlus hsol ht
    (Ioo_subset_Icc_self ⟨hσ.1, hσ.2.trans_le hτT⟩) x).hasDerivAt
    (Icc_mem_nhds hσ.1 (hσ.2.trans_le hτT))

/-- Regional uniform bounds on `dampingFactorMinus` over `exteriorDomainMinus` for
`IsPerturbedDampingBound`. -/
theorem dampingFactorMinus_bounds_on_exteriorDomainMinus_of_isPerturbedDampingBound {γ μ₀ : ℝ}
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ}
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x : ℝ}
    (hx : x ∈ exteriorDomainMinus γ u x₀ t) :
    (dampingFactorBound γ Ca)⁻¹ * Real.exp (μ₀ * τ / 2) ≤ dampingFactorMinus γ a u τ t x ∧
      dampingFactorMinus γ a u τ t x ≤ dampingFactorBound γ Ca * Real.exp (μ₀ * τ / 2) := by
  have ht : t ∈ Icc 0 T := ⟨hτ0.trans hτt, htT⟩; have hτT : τ ≤ T := hτt.trans htT
  rw [dampingFactorMinus_def]
  refine exp_half_integral_perturbed_signed_bounds ha hsol hτ0 hτT (-1)
    ((continuousOn_charCurveMinus hsol ht x).mono (Icc_subset_Icc_right hτT))
    (Or.inr ⟨rfl, (charCurveMinus_comp hsol ht ⟨hτ0, hτT⟩ ⟨le_rfl, hτ0.trans hτT⟩ x).symm ▸
      self_le_charCurveMinus_of_le hsol le_rfl hτ0 hτT _⟩) ?_
    fun σ hσ ↦ hc_lo σ ⟨hσ.1, (hσ.2.trans hτt).trans htT⟩ _
      (charCurveMinus_mem_exteriorDomainMinus_of_mem hsol hσ.1 (hσ.2.trans hτt) htT hx)
  intro σ hσ; rw [neg_one_mul]
  exact (hasDerivWithinAt_charCurveMinus hsol ht
    (Ioo_subset_Icc_self ⟨hσ.1, hσ.2.trans_le hτT⟩) x).hasDerivAt
    (Icc_mem_nhds hσ.1 (hσ.2.trans_le hτT))

/-- Repaired Lemma 2.2 for `dampingFactorPlus` under `IsPerturbedDampingBound`:
$C_A^{-1} e^{\mu_0 \tau / 2} \le A_+(\tau, t, x) \le C_A e^{\mu_0 \tau / 2}$. -/
theorem dampingFactorPlus_bounds_of_isPerturbedDampingBound {γ μ₀ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1)
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) (x : ℝ) :
    (dampingFactorBound γ Ca)⁻¹ * Real.exp (μ₀ * τ / 2) ≤ dampingFactorPlus γ a u τ t x ∧
      dampingFactorPlus γ a u τ t x ≤ dampingFactorBound γ Ca * Real.exp (μ₀ * τ / 2) :=
  let hsep := isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds hγ hsol hbo1
  have ht : t ∈ Icc 0 T := ⟨hτ0.trans hτt, htT⟩
  dampingFactorPlus_bounds_on_exteriorDomainPlus_of_isPerturbedDampingBound ha hsep
    (fun σ hσ y _ ↦ (hbo1 σ hσ y).1) hτ0 hτt htT (by
      rw [mem_exteriorDomainPlus_iff, charCurvePlus_comp hsep ht ⟨le_rfl, hsol.nonneg⟩ ht x,
        charCurvePlus_self γ u ht.1 x])

/-- Repaired Lemma 2.2 for `dampingFactorMinus` under `IsPerturbedDampingBound`:
$C_A^{-1} e^{\mu_0 \tau / 2} \le A_-(\tau, t, x) \le C_A e^{\mu_0 \tau / 2}$. -/
theorem dampingFactorMinus_bounds_of_isPerturbedDampingBound {γ μ₀ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1)
    {τ t : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) (x : ℝ) :
    (dampingFactorBound γ Ca)⁻¹ * Real.exp (μ₀ * τ / 2) ≤ dampingFactorMinus γ a u τ t x ∧
      dampingFactorMinus γ a u τ t x ≤ dampingFactorBound γ Ca * Real.exp (μ₀ * τ / 2) :=
  let hsep := isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds hγ hsol hbo1
  have ht : t ∈ Icc 0 T := ⟨hτ0.trans hτt, htT⟩
  dampingFactorMinus_bounds_on_exteriorDomainMinus_of_isPerturbedDampingBound ha hsep
    (fun σ hσ y _ ↦ (hbo1 σ hσ y).1) hτ0 hτt htT (by
      rw [mem_exteriorDomainMinus_iff, charCurveMinus_comp hsep ht ⟨le_rfl, hsol.nonneg⟩ ht x,
        charCurveMinus_self γ u ht.1 x])

end PerturbedDampingFactorBounds

/-! ### 3. Repaired Lemma 2.4 for All $\mu_0 \ge 0$ -/

section PerturbedRiemannEstimates

private lemma exp_dampingMass_le_half_riemannBoundConst (γ : ℝ) {Ca : ℝ} (hCa : 0 ≤ Ca) :
    Real.exp ((1 + 4 / lagrangianSoundSpeed γ 1) * Ca) ≤ riemannBoundConst γ Ca / 2 := by
  let M : ℝ := (1 + 4 / lagrangianSoundSpeed γ 1) * Ca
  have hc1 := lagrangianSoundSpeed_pos (γ := γ) one_pos
  have hCA_sq : 1 ≤ (dampingFactorBound γ Ca) ^ 2 := by
    have := one_le_dampingFactorBound γ hCa; nlinarith
  rw [show riemannBoundConst γ Ca / 2 =
      Real.exp (M / 2 + (dampingFactorBound γ Ca) ^ 2 / 2 * M) by
    rw [riemannBoundConst_def, dampingFactorBound_def, Real.exp_add]; dsimp only [M]; ring]
  exact Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ M by positivity])

/-- Uniform $L^\infty$ and global Lipschitz bounds for the Riemann-invariant components
$r, s$ on $[0, T] \times \mathbb{R}$ under `IsSeparatedVacuumEulerSolOn`. -/
theorem riemannField_bdd_and_lip_slab {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (i : Fin 2) :
    ∃ M ≥ 0, (∀ t ∈ Icc 0 T, ∀ x : ℝ, |riemannField γ u v t x i| ≤ M) ∧
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : ℝ,
        |riemannField γ u v t x i - riemannField γ u v s y i| ≤ M * (|t - s| + |x - y|) := by
  have hce := isCompactlyEnclosedDiagSolOn_riemannField hγ hsol
  have hw := hce.isClassicalDiagSolOn; obtain ⟨M, hM0, hM⟩ := hce.isBoundedC1Slab.exists_bound
  refine ⟨M, hM0, fun t ht x ↦ (hM t ht x i).1, fun t ht s hs x y ↦ ?_⟩
  have hsp : |riemannField γ u v s x i - riemannField γ u v s y i| ≤ M * |x - y| := by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hw.hasDerivAt_space hs z i).hasDerivWithinAt)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using (hM s hs z i).2.2) (mem_univ y) (mem_univ x)
  have htm : |riemannField γ u v t x i - riemannField γ u v s x i| ≤ M * |t - s| := by
    rcases eq_or_lt_of_le hsol.isClassicalEulerDampedSolOn.nonneg with rfl | hT_pos
    · rw [le_antisymm ht.2 ht.1, le_antisymm hs.2 hs.1]; simp
    · simpa only [Real.norm_eq_abs] using
        (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ hτ ↦ hw.hasDerivWithinAt_time hT_pos hτ x i)
          (fun τ hτ ↦ by simpa only [Real.norm_eq_abs] using (hM τ hτ x i).2.1) hs ht
  exact (abs_sub_le _ (riemannField γ u v s x i) _).trans ((add_le_add htm hsp).trans_eq (by ring))

private lemma bddAbove_riemannField_image_slab {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {t : ℝ} (ht : t ∈ Icc 0 T)
    (i : Fin 2) (S : Set ℝ) : BddAbove ((fun x ↦ |riemannField γ u v t x i|) '' S) :=
  let ⟨_, _, hM, _⟩ := riemannField_bdd_and_lip_slab hγ hsol i
  bddAbove_abs_image_of_forall_le fun x _ ↦ hM t ht x

private lemma continuousOn_setSupNorm_Ici {g : ℝ → ℝ → ℝ} {α : ℝ → ℝ} {T M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ t ∈ Icc 0 T, ∀ x : ℝ, |g t x| ≤ M)
    (hlip : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x y : ℝ, |g t x - g s y| ≤ M * (|t - s| + |x - y|))
    (hα : ContinuousOn α (Icc 0 T)) :
    ContinuousOn (fun t ↦ setSupNorm (Ici (α t)) (g t)) (Icc 0 T) := by
  have hsub_le {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
      setSupNorm (Ici (α t)) (g t) - setSupNorm (Ici (α s)) (g s) ≤
        M * (|t - s| + |α t - α s|) := by
    refine sub_le_iff_le_add'.mpr (setSupNorm_le_of_forall_le nonempty_Ici fun x hx ↦ ?_)
    have hy_le := abs_le_setSupNorm (bddAbove_abs_image_of_forall_le fun z _ ↦ hbdd s hs z)
      (mem_Ici.mpr (by linarith [mem_Ici.mp hx] : α s ≤ α s + (x - α t)))
    have hdiff := hlip t ht s hs x (α s + (x - α t))
    rw [show x - (α s + (x - α t)) = α t - α s by ring] at hdiff
    have htri := abs_sub_le (g t x) (g s (α s + (x - α t))) 0; simp only [sub_zero] at htri
    linarith
  rw [Metric.continuousOn_iff]; intro s hs ε hε
  have hδ₁ : 0 < ε / (2 * (M + 1)) := div_pos hε (by positivity)
  obtain ⟨δ₂, hδ₂, hα_δ⟩ := Metric.continuousOn_iff.mp hα s hs _ hδ₁
  refine ⟨min (ε / (2 * (M + 1))) δ₂, lt_min hδ₁ hδ₂, fun t ht hd ↦ ?_⟩
  have hts : |t - s| < ε / (2 * (M + 1)) :=
    (Real.dist_eq t s).symm ▸ hd.trans_le (min_le_left _ _)
  have hαts : |α t - α s| < ε / (2 * (M + 1)) :=
    (Real.dist_eq (α t) (α s)).symm ▸ hα_δ t ht (hd.trans_le (min_le_right _ _))
  have hbd := abs_sub_le_iff.mpr ⟨hsub_le ht hs, by
    simpa only [abs_sub_comm s t, abs_sub_comm (α s) (α t)] using hsub_le hs ht⟩
  rw [Real.dist_eq]
  calc _ ≤ M * (2 * (ε / (2 * (M + 1)))) := hbd.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    _ < (M + 1) * (2 * (ε / (2 * (M + 1)))) :=
      mul_lt_mul_of_pos_right (lt_add_one M) (by positivity)
    _ = ε := by rw [← mul_assoc, mul_comm (M + 1) 2, mul_div_cancel₀ _ (by positivity)]

private lemma continuousOn_setSupNorm_exterior_riemannField {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) (i : Fin 2) :
    ContinuousOn (fun t ↦ setSupNorm (exteriorDomainPlus γ u x₀ t)
        (fun x ↦ riemannField γ u v t x i)) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ setSupNorm (exteriorDomainMinus γ u x₀ t)
        (fun x ↦ riemannField γ u v t x i)) (Icc 0 T) := by
  obtain ⟨M, hM0, hbdd, hlip⟩ := riemannField_bdd_and_lip_slab hγ hsol i
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have hp (t : ℝ) : exteriorDomainPlus γ u x₀ t = Ici (charCurvePlus γ u 0 x₀ t) := by
    ext x; simp [mem_exteriorDomainPlus_iff]
  have hm (t : ℝ) : exteriorDomainMinus γ u x₀ t = Iic (charCurveMinus γ u 0 x₀ t) := by
    ext x; simp [mem_exteriorDomainMinus_iff]
  simp_rw [hp, hm]
  have hneg_c := continuousOn_setSupNorm_Ici (g := fun t x ↦ riemannField γ u v t (-x) i) hM0
    (fun t ht x ↦ hbdd t ht (-x)) (fun t ht s hs x y ↦ by
      simpa only [show -x - -y = -(x - y) by ring, abs_neg] using hlip t ht s hs (-x) (-y))
    (continuousOn_charCurveMinus hsol h0T x₀).neg
  refine ⟨continuousOn_setSupNorm_Ici hM0 hbdd hlip (continuousOn_charCurvePlus hsol h0T x₀),
    hneg_c.congr fun t _ ↦ ?_⟩
  simp only [setSupNorm_def]; congr 1; ext z; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, mem_Ici.mpr (neg_le_neg (mem_Iic.mp hx)), by simp⟩
  · rintro ⟨x, hx, rfl⟩; rw [mem_Ici, Pi.neg_apply] at hx
    exact ⟨-x, mem_Iic.mpr (by linarith), rfl⟩

private lemma integral_soundSpeed_along_curve_ge {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T τ : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) {Φ : ℝ → ℝ} (hΦ_c : ContinuousOn Φ (Icc 0 τ))
    (hc : ∀ σ ∈ Icc 0 τ, lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ (Φ σ))) :
    lagrangianSoundSpeed γ 1 * τ / 4 ≤ ∫ σ in (0 : ℝ)..τ, lagrangianSoundSpeed γ (u σ (Φ σ)) := by
  have hcl := hsol.isClassicalEulerDampedSolOn; have hsub : Icc 0 τ ⊆ Icc 0 T :=
    Icc_subset_Icc_right hτT
  have hc_c := (contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp
    ((DiagonalHyperbolic.spaceTimeSlab_def 0 T ▸ hcl.contDiffOn_u.continuousOn).comp
      (continuousOn_id.prodMk hΦ_c) fun _ hσ ↦ ⟨hsub hσ, mem_univ _⟩)
    fun σ hσ ↦ hcl.u_pos (hsub hσ) (Φ σ)
  calc lagrangianSoundSpeed γ 1 * τ / 4
    _ = ∫ _ in (0 : ℝ)..τ, lagrangianSoundSpeed γ 1 / 4 := by simp; ring
    _ ≤ _ := intervalIntegral.integral_mono_on hτ0 intervalIntegrable_const
        (hc_c.mono (by rw [uIcc_of_le hτ0])).intervalIntegrable hc

private lemma charCurvePlus_ge_quarter_soundSpeed {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t τ x : ℝ} (ht : t ∈ Icc 0 T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    (hx : x ∈ exteriorDomainPlus γ u x₀ t) :
    lagrangianSoundSpeed γ 1 * τ / 4 ≤ charCurvePlus γ u t x τ := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have hτ : τ ∈ Icc 0 T := ⟨hτ0, hτt.trans ht.2⟩
  rw [← charCurvePlus_comp hsol ht h0T hτ x, charCurvePlus_eq_integral hsol h0T hτ _]
  linarith [show x₀ ≤ charCurvePlus γ u t x 0 by simpa [exteriorDomainPlus_zero, mem_Ici] using
      charCurvePlus_mem_exteriorDomainPlus_of_mem hsol le_rfl ht.1 ht.2 hx,
    integral_soundSpeed_along_curve_ge hsol hτ0 hτ.2
      ((continuousOn_charCurvePlus hsol h0T _).mono (Icc_subset_Icc_right hτ.2)) fun σ hσ ↦
        (charCurvePlus_comp hsol ht h0T ⟨hσ.1, (hσ.2.trans hτt).trans ht.2⟩ x).symm ▸
          hc_lo σ ⟨hσ.1, (hσ.2.trans hτt).trans ht.2⟩ _
            (charCurvePlus_mem_exteriorDomainPlus_of_mem hsol hσ.1 (hσ.2.trans hτt) ht.2 hx)]

private lemma charCurveMinus_le_neg_quarter_soundSpeed {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t τ x : ℝ} (ht : t ∈ Icc 0 T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    (hx : x ∈ exteriorDomainMinus γ u x₀ t) :
    charCurveMinus γ u t x τ ≤ -lagrangianSoundSpeed γ 1 * τ / 4 := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  have hτ : τ ∈ Icc 0 T := ⟨hτ0, hτt.trans ht.2⟩
  rw [← charCurveMinus_comp hsol ht h0T hτ x, charCurveMinus_eq_integral hsol h0T hτ _,
    intervalIntegral.integral_neg]
  linarith [show charCurveMinus γ u t x 0 ≤ x₀ by simpa [exteriorDomainMinus_zero, mem_Iic] using
      charCurveMinus_mem_exteriorDomainMinus_of_mem hsol le_rfl ht.1 ht.2 hx,
    integral_soundSpeed_along_curve_ge hsol hτ0 hτ.2
      ((continuousOn_charCurveMinus hsol h0T _).mono (Icc_subset_Icc_right hτ.2)) fun σ hσ ↦
        (charCurveMinus_comp hsol ht h0T ⟨hσ.1, (hσ.2.trans hτt).trans ht.2⟩ x).symm ▸
          hc_lo σ ⟨hσ.1, (hσ.2.trans hτt).trans ht.2⟩ _
            (charCurveMinus_mem_exteriorDomainMinus_of_mem hsol hσ.1 (hσ.2.trans hτt) ht.2 hx)]

private lemma integrableOn_and_integral_damping_ray_perturbed {μ₀ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca R : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) (hR : R ≠ 0) :
    IntegrableOn (fun τ ↦ a₁ τ + a₂ (R * τ)) (Ici 0) ∧
      (∫ τ in Ici (0 : ℝ), (a₁ τ + a₂ (R * τ))) ≤ (1 + |R|⁻¹) * Ca := by
  have ha₂_sc := (MeasureTheory.integrable_comp_mul_left_iff a₂ hR).mpr ha.integrable_a₂
  refine ⟨ha.integrableOn_a₁.add ha₂_sc.integrableOn, ?_⟩
  rw [integral_add ha.integrableOn_a₁ ha₂_sc.integrableOn]
  have ha₂_int_nn : 0 ≤ ∫ x : ℝ, a₂ x := MeasureTheory.integral_nonneg ha.a₂_nonneg
  have ha₁_int_nn : 0 ≤ ∫ τ in Ici (0 : ℝ), a₁ τ :=
    setIntegral_nonneg measurableSet_Ici fun _ ht ↦ ha.a₁_nonneg (mem_Ici.mp ht)
  have h2 : (∫ τ in Ici (0 : ℝ), a₂ (R * τ)) ≤ |R|⁻¹ * Ca :=
    (setIntegral_mono_set ha₂_sc.integrableOn (Eventually.of_forall fun τ ↦ ha.a₂_nonneg (R * τ))
      (Eventually.of_forall (subset_univ _))).trans_eq setIntegral_univ |>.trans
      (by rw [Measure.integral_comp_mul_left a₂ R, abs_inv, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (by linarith [ha.integral_add_eq]) (by positivity))
  linarith [ha.integral_add_eq]

private lemma riemannPhi_supNorm_duhamel_step {a : ℝ → ℝ → ℝ} {D : ℝ → Set ℝ} {b : ℝ → ℝ}
    {T s μ₀ : ℝ} (hs : s ∈ Icc 0 T) (hμ₀ : 0 ≤ μ₀) (hDs : (D s).Nonempty)
    (ha_c : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ)) (hb_nn : ∀ τ ≥ 0, 0 ≤ b τ)
    (hb_c : ContinuousOn b (Ici 0)) {f₁ f₂ : ℝ → ℝ → ℝ} {F₁ F₂ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ}
    (hf₁ : ContinuousOn (Function.uncurry f₁) (Icc 0 T ×ˢ univ))
    (hf₂ : ContinuousOn (Function.uncurry f₂) (Icc 0 T ×ˢ univ))
    (hΨc : ∀ x, ContinuousOn (Ψ x) (Icc 0 T))
    (hF₁c : ContinuousOn F₁ (Icc 0 T)) (hF₂c : ContinuousOn F₂ (Icc 0 T))
    (hGii : IntervalIntegrable (fun τ ↦ (μ₀ / 2) * Real.exp (μ₀ / 2 * τ) * F₂ τ) volume 0 s)
    (hm : ∀ {τ x}, τ ∈ Icc 0 s → x ∈ D s → Ψ x τ ∈ D τ)
    (hb₁ : ∀ {τ}, τ ∈ Icc 0 T → ∀ y ∈ D τ, |f₁ τ y| ≤ F₁ τ)
    (hb₂ : ∀ {τ}, τ ∈ Icc 0 T → ∀ y ∈ D τ, |f₂ τ y| ≤ F₂ τ)
    (hab : ∀ {τ x}, τ ∈ Icc 0 s → x ∈ D s → |a τ (Ψ x τ) - μ₀| ≤ b τ)
    (hduh : ∀ x, Real.exp (μ₀ * s / 2) * f₁ s x = f₁ 0 (Ψ x 0) -
      (∫ τ in (0 : ℝ)..s, Real.exp (μ₀ * τ / 2) * (μ₀ * f₂ τ (Ψ x τ) / 2)) -
      ∫ τ in (0 : ℝ)..s, Real.exp (μ₀ * τ / 2) * ((a τ (Ψ x τ) - μ₀) / 2) *
        (f₁ τ (Ψ x τ) + f₂ τ (Ψ x τ))) :
    Real.exp (μ₀ / 2 * s) * setSupNorm (D s) (fun x ↦ f₁ s x) ≤ F₁ 0 +
      (∫ τ in (0 : ℝ)..s, (μ₀ / 2) * Real.exp (μ₀ / 2 * τ) * F₂ τ) +
      ∫ τ in (0 : ℝ)..s, (b τ / 2) * Real.exp (μ₀ / 2 * τ) * (F₁ τ + F₂ τ) := by
  have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
  have hE : Continuous (fun τ ↦ Real.exp (μ₀ * τ / 2)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)
  have hE2 : Continuous (fun τ ↦ Real.exp (μ₀ / 2 * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hI2 : IntervalIntegrable (fun τ ↦ (b τ / 2) * Real.exp (μ₀ / 2 * τ) * (F₁ τ + F₂ τ))
      volume 0 s := (((((hb_c.mono Icc_subset_Ici_self).div_const 2).mul hE2.continuousOn).mul
    (hF₁c.add hF₂c)).mono (uIcc_of_le hs.1 ▸ hsub)).intervalIntegrable
  rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _)]
  refine setSupNorm_le_of_forall_le hDs fun x hx ↦ ?_
  rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
  have hc {S : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) S)
      (hmap : ∀ τ ∈ Icc 0 T, (τ, Ψ x τ) ∈ S) : ContinuousOn (fun τ ↦ f τ (Ψ x τ)) (Icc 0 s) :=
    (hf.comp ((continuousOn_id' (Icc 0 T)).prodMk (hΨc x)) hmap).mono hsub
  have hf₁c := hc hf₁ fun _ hτ ↦ ⟨hτ, mem_univ _⟩
  have hf₂c := hc hf₂ fun _ hτ ↦ ⟨hτ, mem_univ _⟩
  have ha_xc := hc ha_c fun _ hτ ↦ ⟨hτ.1, mem_univ _⟩
  have h1 : |∫ τ in (0 : ℝ)..s, Real.exp (μ₀ * τ / 2) * (μ₀ * f₂ τ (Ψ x τ) / 2)| ≤
      ∫ τ in (0 : ℝ)..s, (μ₀ / 2) * Real.exp (μ₀ / 2 * τ) * F₂ τ :=
    (intervalIntegral.abs_integral_le_integral_abs hs.1).trans (intervalIntegral.integral_mono_on
      hs.1 (((hE.continuousOn.mul ((continuousOn_const.mul hf₂c).div_const 2)).abs).mono
        (by rw [uIcc_of_le hs.1])).intervalIntegrable hGii fun τ hτ ↦ by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_mul, abs_of_nonneg hμ₀,
            show |(2 : ℝ)| = 2 by norm_num, show μ₀ * τ / 2 = μ₀ / 2 * τ by ring,
            show Real.exp (μ₀ / 2 * τ) * (μ₀ * |f₂ τ (Ψ x τ)| / 2) =
              (μ₀ / 2) * Real.exp (μ₀ / 2 * τ) * |f₂ τ (Ψ x τ)| by ring]
          exact mul_le_mul_of_nonneg_left (hb₂ (hsub hτ) _ (hm hτ hx)) (by positivity))
  have h2 : |∫ τ in (0 : ℝ)..s, Real.exp (μ₀ * τ / 2) * ((a τ (Ψ x τ) - μ₀) / 2) *
        (f₁ τ (Ψ x τ) + f₂ τ (Ψ x τ))| ≤
      ∫ τ in (0 : ℝ)..s, (b τ / 2) * Real.exp (μ₀ / 2 * τ) * (F₁ τ + F₂ τ) :=
    (intervalIntegral.abs_integral_le_integral_abs hs.1).trans (intervalIntegral.integral_mono_on
      hs.1 ((((hE.continuousOn.mul ((ha_xc.sub (continuousOn_const (c := μ₀))).div_const 2)).mul
        (hf₁c.add hf₂c)).abs).mono (by rw [uIcc_of_le hs.1])).intervalIntegrable hI2 fun τ hτ ↦ by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
            show |(2 : ℝ)| = 2 by norm_num, show μ₀ * τ / 2 = μ₀ / 2 * τ by ring,
            mul_comm (Real.exp _) _]
          exact mul_le_mul (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (hab hτ hx) two_pos.le) (Real.exp_pos _).le)
            ((abs_add_le _ _).trans (add_le_add (hb₁ (hsub hτ) _ (hm hτ hx))
              (hb₂ (hsub hτ) _ (hm hτ hx)))) (abs_nonneg _) (by have := hb_nn τ hτ.1; positivity))
  rw [show Real.exp (μ₀ / 2 * s) * |f₁ s x| = |Real.exp (μ₀ * s / 2) * f₁ s x| by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), show μ₀ * s / 2 = μ₀ / 2 * s by ring], hduh x]
  exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    (add_le_add (add_le_add (hb₁ ⟨le_rfl, hs.1.trans hs.2⟩ _ (hm ⟨le_rfl, hs.1⟩ hx)) h1) h2)

private lemma riemannPhi_domain_le_half_of_isPerturbedDampingBound {γ μ₀ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {D : ℝ →
      Set ℝ} (hD_ne : ∀ s, (D s).Nonempty)
    (hr_sup_c : ContinuousOn (fun s ↦ setSupNorm (D s) (fun x ↦ riemannR γ (u s x) (v s x)))
      (Icc 0 T))
    (hs_sup_c : ContinuousOn (fun s ↦ setSupNorm (D s) (fun x ↦ riemannS γ (u s x) (v s x)))
      (Icc 0 T))
    {R : ℝ} (hR : R ≠ 0) (hR_inv : |R|⁻¹ = 4 / lagrangianSoundSpeed γ 1)
    (hmem_m : ∀ {s τ x}, s ∈ Icc 0 T → τ ∈ Icc 0 s → x ∈ D s → charCurveMinus γ u s x τ ∈ D τ)
    (hmem_p : ∀ {s τ x}, s ∈ Icc 0 T → τ ∈ Icc 0 s → x ∈ D s → charCurvePlus γ u s x τ ∈ D τ)
    (ha_m : ∀ {s τ x}, s ∈ Icc 0 T → τ ∈ Icc 0 s → x ∈ D s →
      |a τ (charCurveMinus γ u s x τ) - μ₀| ≤ a₁ τ + a₂ (R * τ))
    (ha_p : ∀ {s τ x}, s ∈ Icc 0 T → τ ∈ Icc 0 s → x ∈ D s →
      |a τ (charCurvePlus γ u s x τ) - μ₀| ≤ a₁ τ + a₂ (R * τ))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    setSupNorm (D t) (fun x ↦ riemannR γ (u t x) (v t x)) +
        setSupNorm (D t) (fun x ↦ riemannS γ (u t x) (v t x)) ≤
      riemannBoundConst γ Ca / 2 *
        (setSupNorm (D 0) (fun x ↦ riemannR γ (u 0 x) (v 0 x)) +
          setSupNorm (D 0) (fun x ↦ riemannS γ (u 0 x) (v 0 x))) := by
  have hcl := hsol.isClassicalEulerDampedSolOn; let b : ℝ → ℝ := fun τ ↦ a₁ τ + a₂ (R * τ)
  have hb_c : ContinuousOn b (Ici 0) :=
    (isBoundedC1HalfLine_iff.mp ha.boundedC1HalfLine).1.continuousOn.add
      (ha.boundedC1Real.contDiff.continuous.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨hb_int, hb_mass⟩ := integrableOn_and_integral_damping_ray_perturbed ha hR
  rw [hR_inv] at hb_mass
  have hb_nn : ∀ τ ≥ 0, 0 ≤ b τ := fun τ hτ ↦ add_nonneg (ha.a₁_nonneg hτ) (ha.a₂_nonneg _)
  have ha_c := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn
  obtain ⟨hr_c1, hs_c1⟩ := contDiffOn_riemannRS_slab hγ hcl
  have hr_slab : ContinuousOn (Function.uncurry fun τ y ↦ riemannR γ (u τ y) (v τ y))
      (Icc 0 T ×ˢ univ) := DiagonalHyperbolic.spaceTimeSlab_def 0 T ▸ hr_c1.continuousOn
  have hs_slab : ContinuousOn (Function.uncurry fun τ y ↦ riemannS γ (u τ y) (v τ y))
      (Icc 0 T ×ˢ univ) := DiagonalHyperbolic.spaceTimeSlab_def 0 T ▸ hs_c1.continuousOn
  let R_sup := fun s ↦ setSupNorm (D s) (fun x ↦ riemannR γ (u s x) (v s x))
  let S_sup := fun s ↦ setSupNorm (D s) (fun x ↦ riemannS γ (u s x) (v s x))
  let Φ_D : ℝ → ℝ := fun s ↦ R_sup s + S_sup s
  let E : ℝ → ℝ := fun τ ↦ Real.exp (μ₀ / 2 * τ)
  have hE_c : Continuous E := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hΦ_c : ContinuousOn Φ_D (Icc 0 T) := hr_sup_c.add hs_sup_c
  have hstep : ∀ s ∈ Icc 0 T, Real.exp (μ₀ / 2 * s) * Φ_D s ≤
      Φ_D 0 + ∫ τ in (0 : ℝ)..s, (μ₀ / 2 + b τ) * Real.exp (μ₀ / 2 * τ) * Φ_D τ := fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have hii {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T)) {F : ℝ →
      ℝ} (hF : ContinuousOn F (Icc 0 T)) :
        IntervalIntegrable (fun τ ↦ w τ * E τ * F τ) volume 0 s :=
      (((hw.mul hE_c.continuousOn).mul hF).mono (uIcc_of_le hs.1 ▸ hsub)).intervalIntegrable
    have hS_int := hii (continuousOn_const (c := μ₀ / 2)) hs_sup_c
    have hR_int := hii (continuousOn_const (c := μ₀ / 2)) hr_sup_c
    have hΦ_int := hii ((hb_c.mono Icc_subset_Ici_self).div_const 2) hΦ_c
    have hb_bdd (i : Fin 2) {τ : ℝ} (hτ : τ ∈ Icc 0 T) (S : Set ℝ) :=
      bddAbove_riemannField_image_slab hγ hsol hτ i S
    have hR_le := riemannPhi_supNorm_duhamel_step hs ha.mu0_nonneg (hD_ne s) ha_c hb_nn hb_c
      hr_slab hs_slab (continuousOn_charCurveMinus hsol hs) hr_sup_c hs_sup_c hS_int
      (fun hτ hx ↦ hmem_m hs hτ hx)
      (fun hτ _ hy ↦ abs_le_setSupNorm (by simpa only [riemannField_zero] using hb_bdd 0 hτ _) hy)
      (fun hτ _ hy ↦ abs_le_setSupNorm (by simpa only [riemannField_one] using hb_bdd 1 hτ _) hy)
      (fun hτ hx ↦ ha_m hs hτ hx) fun x ↦ by
        have h := exp_mul_riemannR_eq hγ hsol ha_c hs μ₀ x; rwa [← hcl.init_u, ← hcl.init_v] at h
    have hS_le : E s * S_sup s ≤ S_sup 0 + (∫ τ in (0 : ℝ)..s, (μ₀ / 2) * E τ * R_sup τ) +
        ∫ τ in (0 : ℝ)..s, (b τ / 2) * E τ * Φ_D τ :=
      (riemannPhi_supNorm_duhamel_step hs ha.mu0_nonneg (hD_ne s) ha_c hb_nn hb_c
        hs_slab hr_slab (continuousOn_charCurvePlus hsol hs) hs_sup_c hr_sup_c hR_int
        (fun hτ hx ↦ hmem_p hs hτ hx)
        (fun hτ _ hy ↦ abs_le_setSupNorm (by simpa only [riemannField_one] using hb_bdd 1 hτ _) hy)
        (fun hτ _ hy ↦ abs_le_setSupNorm (by simpa only [riemannField_zero] using hb_bdd 0 hτ _) hy)
        (fun hτ hx ↦ ha_p hs hτ hx) fun x ↦ by
          have h := exp_mul_riemannS_eq hγ hsol ha_c hs μ₀ x; rw [← hcl.init_u, ← hcl.init_v] at h
          simpa only [add_comm (riemannR _ _ _) (riemannS _ _ _)] using h).trans_eq
        (by rw [intervalIntegral.integral_congr fun τ _ ↦ show (b τ / 2) * E τ *
              (S_sup τ + R_sup τ) = (b τ / 2) * E τ * Φ_D τ by dsimp only [Φ_D]; ring])
    have hsum_int : ((∫ τ in (0 : ℝ)..s, (μ₀ / 2) * E τ * S_sup τ) +
          ∫ τ in (0 : ℝ)..s, (b τ / 2) * E τ * Φ_D τ) +
        ((∫ τ in (0 : ℝ)..s, (μ₀ / 2) * E τ * R_sup τ) +
          ∫ τ in (0 : ℝ)..s, (b τ / 2) * E τ * Φ_D τ) =
        ∫ τ in (0 : ℝ)..s, (μ₀ / 2 + b τ) * E τ * Φ_D τ := by
      rw [add_add_add_comm, ← intervalIntegral.integral_add hS_int hR_int,
        ← intervalIntegral.integral_add hΦ_int hΦ_int,
        ← intervalIntegral.integral_add (hS_int.add hR_int) (hΦ_int.add hΦ_int)]
      exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [Φ_D]; ring
    rw [show E s * Φ_D s = E s * R_sup s + E s * S_sup s from mul_add _ _ _]
    dsimp only [Φ_D] at hR_le hS_le hsum_int ⊢; linarith
  have hgr := gronwall_exp_of_nonneg_integrable_bound (f := Φ_D)
    (div_nonneg ha.mu0_nonneg two_pos.le) hΦ_c
    (fun _ _ ↦ add_nonneg (setSupNorm_nonneg _ _) (setSupNorm_nonneg _ _)) hb_int hb_nn hstep t ht
  have hΦ0_nn : 0 ≤ Φ_D 0 := add_nonneg (setSupNorm_nonneg _ _) (setSupNorm_nonneg _ _)
  exact (hgr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb_mass) hΦ0_nn)).trans
    (mul_le_mul_of_nonneg_right (exp_dampingMass_le_half_riemannBoundConst γ ha.ca_nonneg) hΦ0_nn)

/-- Regional right-exterior half-constant bound
$\Phi_{+, x_0}(t) \le \frac{1}{2} C_\Phi(\gamma, C_a) \Phi_{+, x_0}(0)$ under
`IsPerturbedDampingBound` ($\mu_0 \ge 0$, $\gamma > 1$, $x_0 \ge 0$). -/
theorem riemannPhiPlus_le_half_on_exteriorDomainPlus_of_isPerturbedDampingBound {γ μ₀ : ℝ}
    (hγ : 1 < γ) {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiPlus γ u v x₀ t ≤ (riemannBoundConst γ Ca / 2) * riemannPhiPlus γ u v x₀ 0 := by
  let R : ℝ := lagrangianSoundSpeed γ 1 / 4; have hc1 := lagrangianSoundSpeed_pos (γ := γ) one_pos
  have hR : 0 < R := div_pos hc1 (by norm_num)
  have ha_ray {y τ : ℝ} (hτ : 0 ≤ τ) (hy : R * τ ≤ y) : |a τ y - μ₀| ≤ a₁ τ + a₂ (R * τ) := by
    have := (antitoneOn_Ici_of_isPerturbedDampingBound ha) (mul_nonneg hR.le hτ)
      ((mul_nonneg hR.le hτ).trans hy) hy
    linarith [ha.pointwise_bound hτ y, abs_nonneg (deriv (fun z ↦ a τ z) y),
      abs_nonneg (derivWithin (fun r ↦ a r y) (Ici 0) τ)]
  have hEq : ∀ τ : ℝ, lagrangianSoundSpeed γ 1 * τ / 4 = R * τ := fun τ ↦ by dsimp [R]; ring
  rw [riemannPhiPlus_def, riemannPhiPlus_def]
  exact riemannPhi_domain_le_half_of_isPerturbedDampingBound hγ ha hsol
    (exteriorDomainPlus_nonempty γ u x₀)
    (by simpa only [riemannField_zero] using
      (continuousOn_setSupNorm_exterior_riemannField hγ hsol x₀ 0).1)
    (by simpa only [riemannField_one] using
      (continuousOn_setSupNorm_exterior_riemannField hγ hsol x₀ 1).1)
    hR.ne' (by rw [abs_of_pos hR]; dsimp only [R]; field_simp [hc1.ne'])
    (fun hs hτ hx ↦ charCurveMinus_mem_exteriorDomainPlus_of_mem hsol hτ.1 hτ.2 hs.2 hx)
    (fun hs hτ hx ↦ charCurvePlus_mem_exteriorDomainPlus_of_mem hsol hτ.1 hτ.2 hs.2 hx)
    (fun hs hτ hx ↦ ha_ray hτ.1 ((hEq _ ▸
      charCurvePlus_ge_quarter_soundSpeed hsol hx₀ hc_lo hs hτ.1 hτ.2 hx).trans
      (charCurvePlus_le_charCurveMinus_of_le hsol hτ.1 hτ.2 hs.2 _)))
    (fun hs hτ hx ↦ ha_ray hτ.1
      (hEq _ ▸ charCurvePlus_ge_quarter_soundSpeed hsol hx₀ hc_lo hs hτ.1 hτ.2 hx)) ht

/-- Regional left-exterior half-constant bound
$\Phi_{-, x_0}(t) \le \frac{1}{2} C_\Phi(\gamma, C_a) \Phi_{-, x_0}(0)$ under
`IsPerturbedDampingBound` ($\mu_0 \ge 0$, $\gamma > 1$, $x_0 \le 0$). -/
theorem riemannPhiMinus_le_half_on_exteriorDomainMinus_of_isPerturbedDampingBound {γ μ₀ : ℝ}
    (hγ : 1 < γ) {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : x₀ ≤ 0)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiMinus γ u v x₀ t ≤ (riemannBoundConst γ Ca / 2) * riemannPhiMinus γ u v x₀ 0 := by
  let R : ℝ := -(lagrangianSoundSpeed γ 1 / 4)
  have hc1 := lagrangianSoundSpeed_pos (γ := γ) one_pos
  have hR : R < 0 := neg_neg_of_pos (div_pos hc1 (by norm_num))
  have ha_ray {y τ : ℝ} (hτ : 0 ≤ τ) (hy : y ≤ R * τ) : |a τ y - μ₀| ≤ a₁ τ + a₂ (R * τ) := by
    have := (monotoneOn_Iic_of_isPerturbedDampingBound ha)
      (hy.trans (mul_nonpos_of_nonpos_of_nonneg hR.le hτ))
      (mul_nonpos_of_nonpos_of_nonneg hR.le hτ) hy
    linarith [ha.pointwise_bound hτ y, abs_nonneg (deriv (fun z ↦ a τ z) y),
      abs_nonneg (derivWithin (fun r ↦ a r y) (Ici 0) τ)]
  have hEq : ∀ τ : ℝ, -lagrangianSoundSpeed γ 1 * τ / 4 = R * τ := fun τ ↦ by dsimp [R]; ring
  rw [riemannPhiMinus_def, riemannPhiMinus_def]
  exact riemannPhi_domain_le_half_of_isPerturbedDampingBound hγ ha hsol
    (exteriorDomainMinus_nonempty γ u x₀)
    (by simpa only [riemannField_zero] using
      (continuousOn_setSupNorm_exterior_riemannField hγ hsol x₀ 0).2)
    (by simpa only [riemannField_one] using
      (continuousOn_setSupNorm_exterior_riemannField hγ hsol x₀ 1).2)
    hR.ne (by rw [abs_of_neg hR]; dsimp only [R]; rw [neg_neg]; field_simp [hc1.ne'])
    (fun hs hτ hx ↦ charCurveMinus_mem_exteriorDomainMinus_of_mem hsol hτ.1 hτ.2 hs.2 hx)
    (fun hs hτ hx ↦ charCurvePlus_mem_exteriorDomainMinus_of_mem hsol hτ.1 hτ.2 hs.2 hx)
    (fun hs hτ hx ↦ ha_ray hτ.1
      (hEq _ ▸ charCurveMinus_le_neg_quarter_soundSpeed hsol hx₀ hc_lo hs hτ.1 hτ.2 hx))
    (fun hs hτ hx ↦ ha_ray hτ.1 ((charCurvePlus_le_charCurveMinus_of_le hsol hτ.1 hτ.2 hs.2 _).trans
      (hEq _ ▸ charCurveMinus_le_neg_quarter_soundSpeed hsol hx₀ hc_lo hs hτ.1 hτ.2 hx))) ht

private lemma riemannPhi_subset_zero_le {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {S : Set ℝ} (hS : S.Nonempty) :
    setSupNorm S (fun x ↦ riemannR γ (u 0 x) (v 0 x)) +
        setSupNorm S (fun x ↦ riemannS γ (u 0 x) (v 0 x)) ≤ riemannPhi γ u v 0 := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  rw [riemannPhi_def, exteriorDomain_zero]
  exact add_le_add (setSupNorm_mono_set hS (subset_univ _)
      (by simpa only [riemannField_zero] using bddAbove_riemannField_image_slab hγ hsol h0T 0 univ))
    (setSupNorm_mono_set hS (subset_univ _)
      (by simpa only [riemannField_one] using bddAbove_riemannField_image_slab hγ hsol h0T 1 univ))

/-- Initial monotonicity $\Phi_{+, x_0}(0) \le \Phi(0)$ for every $x_0 \in \mathbb{R}$. -/
theorem riemannPhiPlus_zero_le_riemannPhi {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) :
    riemannPhiPlus γ u v x₀ 0 ≤ riemannPhi γ u v 0 :=
  riemannPhiPlus_def _ _ _ _ _ ▸
    riemannPhi_subset_zero_le hγ hsol (exteriorDomainPlus_nonempty γ u x₀ 0)

/-- Initial monotonicity $\Phi_{-, x_0}(0) \le \Phi(0)$ for every $x_0 \in \mathbb{R}$. -/
theorem riemannPhiMinus_zero_le_riemannPhi {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (x₀ : ℝ) :
    riemannPhiMinus γ u v x₀ 0 ≤ riemannPhi γ u v 0 :=
  riemannPhiMinus_def _ _ _ _ _ ▸
    riemannPhi_subset_zero_le hγ hsol (exteriorDomainMinus_nonempty γ u x₀ 0)

/-- Regional right-exterior Riemann-invariant estimate for `IsPerturbedDampingBound` ($\mu_0 \ge 0$,
$\gamma > 1$, $x_0 \ge 0$): $\Phi_{+, x_0}(t) \le C_\Phi(\gamma, C_a) \Phi_{+, x_0}(0)$. -/
theorem riemannPhiPlus_le_on_exteriorDomainPlus_of_isPerturbedDampingBound {γ μ₀ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainPlus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiPlus γ u v x₀ t ≤ riemannBoundConst γ Ca * riemannPhiPlus γ u v x₀ 0 := by
  nlinarith [riemannPhiPlus_le_half_on_exteriorDomainPlus_of_isPerturbedDampingBound hγ ha hsol hx₀
    hc_lo ht, (riemannBoundConst_pos γ Ca).le, riemannPhiPlus_nonneg γ u v x₀ 0]

/-- Regional left-exterior Riemann-invariant estimate for `IsPerturbedDampingBound` ($\mu_0 \ge 0$,
$\gamma > 1$, $x_0 \le 0$): $\Phi_{-, x_0}(t) \le C_\Phi(\gamma, C_a) \Phi_{-, x_0}(0)$. -/
theorem riemannPhiMinus_le_on_exteriorDomainMinus_of_isPerturbedDampingBound {γ μ₀ : ℝ}
    (hγ : 1 < γ) {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ}
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ} (hx₀ : x₀ ≤ 0)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomainMinus γ u x₀ σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiMinus γ u v x₀ t ≤ riemannBoundConst γ Ca * riemannPhiMinus γ u v x₀ 0 := by
  nlinarith [riemannPhiMinus_le_half_on_exteriorDomainMinus_of_isPerturbedDampingBound hγ ha hsol
    hx₀ hc_lo ht, (riemannBoundConst_pos γ Ca).le, riemannPhiMinus_nonneg γ u v x₀ 0]

/-- Regional two-sided exterior Riemann-invariant estimate (repaired Lemma 2.4 `\label{esP}`) for
all $\mu_0 \ge 0$: $\Phi(t) \le C_\Phi(\gamma, C_a) \Phi(0)$ on $[0, T]$. -/
theorem riemannPhi_le_on_exteriorDomain_of_isPerturbedDampingBound {γ μ₀ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hc_lo : ∀ σ ∈ Icc 0 T, ∀ y ∈ exteriorDomain γ u σ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhi γ u v t ≤ riemannBoundConst γ Ca * riemannPhi γ u v 0 := by
  have hplus := riemannPhiPlus_le_half_on_exteriorDomainPlus_of_isPerturbedDampingBound hγ ha hsol
    le_rfl (fun σ hσ y hy ↦ hc_lo σ hσ y
      (mem_exteriorDomain_iff.mpr (Or.inl (mem_exteriorDomainPlus_iff.mp hy)))) ht
  have hminus := riemannPhiMinus_le_half_on_exteriorDomainMinus_of_isPerturbedDampingBound hγ ha
    hsol le_rfl (fun σ hσ y hy ↦ hc_lo σ hσ y
      (mem_exteriorDomain_iff.mpr (Or.inr (mem_exteriorDomainMinus_iff.mp hy)))) ht
  have hb (i : Fin 2) (S : Set ℝ) := bddAbove_riemannField_image_slab hγ hsol ht i S
  have hmax_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : max p q ≤ p + q :=
    max_le (le_add_of_nonneg_right hq) (le_add_of_nonneg_left hp)
  have hΦt_le : riemannPhi γ u v t ≤ riemannPhiPlus γ u v 0 t + riemannPhiMinus γ u v 0 t := by
    rw [riemannPhi_def, exteriorDomain_eq_union,
      setSupNorm_union_eq_max (exteriorDomainPlus_nonempty γ u 0 t)
        (exteriorDomainMinus_nonempty γ u 0 t) (by simpa only [riemannField_zero] using hb 0 _)
        (by simpa only [riemannField_zero] using hb 0 _),
      setSupNorm_union_eq_max (exteriorDomainPlus_nonempty γ u 0 t)
        (exteriorDomainMinus_nonempty γ u 0 t) (by simpa only [riemannField_one] using hb 1 _)
        (by simpa only [riemannField_one] using hb 1 _), riemannPhiPlus_def, riemannPhiMinus_def]
    linarith [hmax_le
        (setSupNorm_nonneg (exteriorDomainPlus γ u 0 t) (fun x ↦ riemannR γ (u t x) (v t x)))
        (setSupNorm_nonneg (exteriorDomainMinus γ u 0 t) (fun x ↦ riemannR γ (u t x) (v t x))),
      hmax_le
        (setSupNorm_nonneg (exteriorDomainPlus γ u 0 t) (fun x ↦ riemannS γ (u t x) (v t x)))
        (setSupNorm_nonneg (exteriorDomainMinus γ u 0 t) (fun x ↦ riemannS γ (u t x) (v t x)))]
  nlinarith [(riemannBoundConst_pos γ Ca).le, riemannPhiPlus_zero_le_riemannPhi hγ hsol 0,
    riemannPhiMinus_zero_le_riemannPhi hγ hsol 0]

/-- Uniform right-exterior Riemann-invariant estimate for `IsPerturbedDampingBound` ($\mu_0 \ge 0$)
under $c(1)/4 \le c(u) \le 4 c(1)$ on $[0, T] \times \mathbb{R}$. -/
theorem riemannPhiPlus_le_of_isPerturbedDampingBound {γ μ₀ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiPlus γ u v x₀ t ≤ riemannBoundConst γ Ca * riemannPhiPlus γ u v x₀ 0 :=
  riemannPhiPlus_le_on_exteriorDomainPlus_of_isPerturbedDampingBound hγ ha
    (isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds hγ hsol hbo1) hx₀
    (fun σ hσ y _ ↦ (hbo1 σ hσ y).1) ht

/-- Uniform left-exterior Riemann-invariant estimate for `IsPerturbedDampingBound` ($\mu_0 \ge 0$)
under $c(1)/4 \le c(u) \le 4 c(1)$ on $[0, T] \times \mathbb{R}$. -/
theorem riemannPhiMinus_le_of_isPerturbedDampingBound {γ μ₀ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1)
    {x₀ : ℝ} (hx₀ : x₀ ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhiMinus γ u v x₀ t ≤ riemannBoundConst γ Ca * riemannPhiMinus γ u v x₀ 0 :=
  riemannPhiMinus_le_on_exteriorDomainMinus_of_isPerturbedDampingBound hγ ha
    (isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds hγ hsol hbo1) hx₀
    (fun σ hσ y _ ↦ (hbo1 σ hσ y).1) ht

/-- Repaired Lemma 2.4 for all $\mu_0 \ge 0$ under $c(1)/4 \le c(u) \le 4 c(1)$:
$\Phi(t) \le C_\Phi(\gamma, C_a) \Phi(0)$ for all $t \in [0, T]$. -/
theorem riemannPhi_le_of_isPerturbedDampingBound {γ μ₀ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v)
    (hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    riemannPhi γ u v t ≤ riemannBoundConst γ Ca * riemannPhi γ u v 0 :=
  riemannPhi_le_on_exteriorDomain_of_isPerturbedDampingBound hγ ha
    (isSeparatedVacuumEulerSolOn_of_soundSpeed_bounds hγ hsol hbo1)
    (fun σ hσ y _ ↦ (hbo1 σ hσ y).1) ht

end PerturbedRiemannEstimates

end Papers.arxiv_2212_11072

