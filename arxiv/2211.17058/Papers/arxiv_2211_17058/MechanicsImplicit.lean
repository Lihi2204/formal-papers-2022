module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17058.MechanicsVariation
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import PaperLib.Analysis.Variational.SmoothCutoffTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The Implicit Herglotz Variational Principle in Mechanics

Complete formalization of Section 2.1 of *The Herglotz variational
principle for dissipative field theories* (`arXiv:2211.17058`) on smooth boundaryless
configuration manifolds `Q`, proved under standard Lean axioms:

1. **Chart-local variation formula, Euler–Lagrange covariance, and integration by parts**:
   chart-local variation expansion `hasDerivAt_lagrangian_variation_in_chart`, chart covariance
   `herglotzEulerLagrangeChart_eq_comp` and `herglotzEulerLagrangeChart_eq_zero_iff` of the
   Herglotz Euler–Lagrange covector along smooth trajectories, chart-invariant Legendre boundary
   pairing `legendrePairing`, and subinterval integration by parts
   `intervalIntegral_herglotz_variation_subinterval` (`main.tex:333-365`).
2. **Implicit Herglotz variational principle**: subinterval
   chart-partition telescoping on `[0, 1]` and chart-localized smooth bump variations proving
   `isHerglotzSolution_iff_isCriticalContactAction` and `herglotz_principle_implicit` without
   finite-dimensionality hypotheses (`main.tex:312-374`).
3. **Compiled-source erratum counterexample and circle non-vacuity witness**: finite-time Riccati
   blow-up `riccati_blowup_counterexample` on `AddCircle (2 * Real.pi)` when uniform action
   Lipschitz control is omitted (`main.tex:292-298`), and a concrete non-constant damped
   trajectory `exists_addCircle_herglotz_witness` on `AddCircle (2 * Real.pi)` jointly satisfying
   all hypotheses of `herglotz_principle_implicit`.

## Main declarations

* `Papers.arxiv_2211_17058.herglotzEulerLagrangeChart`,
  `Papers.arxiv_2211_17058.legendrePairing`,
  `Papers.arxiv_2211_17058.hasDerivAt_lagrangian_variation_in_chart`,
  `Papers.arxiv_2211_17058.herglotzEulerLagrangeChart_eq_comp`,
  `Papers.arxiv_2211_17058.herglotzEulerLagrangeChart_eq_zero_iff`,
  `Papers.arxiv_2211_17058.intervalIntegral_herglotz_variation_subinterval`.
* `Papers.arxiv_2211_17058.isHerglotzSolution_iff_isCriticalContactAction`,
  `Papers.arxiv_2211_17058.herglotz_principle_implicit`.
* `Papers.arxiv_2211_17058.riccati_blowup_counterexample`,
  `Papers.arxiv_2211_17058.exists_addCircle_herglotz_witness`.

## Source correspondence

* Section 2.1 (`\label{sect:MecImp}`, `main.tex:312-374`):
  `herglotzEulerLagrangeChart`, `legendrePairing`, `hasDerivAt_lagrangian_variation_in_chart`,
  `herglotzEulerLagrangeChart_eq_comp`, `intervalIntegral_herglotz_variation_subinterval`,
  `isHerglotzSolution_iff_isCriticalContactAction`, `herglotz_principle_implicit`,
  `exists_addCircle_herglotz_witness`.
* Section 2.1 (`\eqref{contact_var_ode}`, `main.tex:292-298`): `riccati_blowup_counterexample`.
-/

public section

namespace Papers.arxiv_2211_17058

open Bundle ContinuousLinearMap Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Chart-Local Variation Formula, Euler–Lagrange Covariance, and Integration by Parts -/

section ChartCovarianceAndIBP

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]

/-- The Herglotz Euler–Lagrange covector `(d/dt)(∂L / ∂q̇) - ∂L / ∂q - (∂L / ∂z)(∂L / ∂q̇)`
evaluated in the preferred chart at `q₀ : Q`. -/
noncomputable def herglotzEulerLagrangeChart (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q)
    (ζ : ℝ → ℝ) (q₀ : Q) (t : ℝ) : EQ →L[ℝ] ℝ :=
  deriv (fun s ↦ partialV IQ L q₀ (qChart IQ c q₀ s) (vChart IQ c q₀ s) (ζ s)) t -
    partialQ IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t) -
    partialZ IQ L (tangentLift IQ c t) (ζ t) •
      partialV IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t)

theorem herglotzEulerLagrangeChart_def (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (q₀ : Q) :
    herglotzEulerLagrangeChart IQ L c ζ q₀ = fun t ↦
      deriv (fun s ↦ partialV IQ L q₀ (qChart IQ c q₀ s) (vChart IQ c q₀ s) (ζ s)) t -
        partialQ IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t) -
        partialZ IQ L (tangentLift IQ c t) (ζ t) •
          partialV IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t) := by rfl

@[simp, grind =]
theorem herglotzEulerLagrangeChart_apply (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (q₀ : Q) (t : ℝ) :
    herglotzEulerLagrangeChart IQ L c ζ q₀ t =
      deriv (fun s ↦ partialV IQ L q₀ (qChart IQ c q₀ s) (vChart IQ c q₀ s) (ζ s)) t -
        partialQ IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t) -
        partialZ IQ L (tangentLift IQ c t) (ζ t) •
          partialV IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t) := by rfl

/-- Characterization of `IsHerglotzSolution` as vanishing of `herglotzEulerLagrangeChart` in the
centered chart at `c t` for every `t ∈ [0, 1]`. -/
theorem isHerglotzSolution_iff_herglotzEulerLagrangeChart_self
    (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) :
    IsHerglotzSolution IQ L c ζ ↔
      ∀ t ∈ Icc (0 : ℝ) 1, herglotzEulerLagrangeChart IQ L c ζ (c t) t = 0 := by
  rw [isHerglotzSolution_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [herglotzEulerLagrangeChart_apply, sub_eq_zero]

/-- Chart-independent fiberwise Legendre boundary pairing `(∂L / ∂q̇)(c τ, ċ τ, ζ τ)(δc(τ))`. -/
noncomputable def legendrePairing (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (C : ℝ → ℝ → Q) (τ : ℝ) : ℝ :=
  partialV IQ L (c τ) (extChartAt IQ (c τ) (c τ)) (mfderiv 𝓘(ℝ, ℝ) IQ c τ (1 : ℝ)) (ζ τ)
    (mfderiv 𝓘(ℝ, ℝ) IQ (fun s ↦ C s τ) 0 (1 : ℝ))

theorem legendrePairing_def (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (C : ℝ → ℝ → Q) :
    legendrePairing IQ L c ζ C = fun τ ↦
      partialV IQ L (c τ) (extChartAt IQ (c τ) (c τ)) (mfderiv 𝓘(ℝ, ℝ) IQ c τ (1 : ℝ)) (ζ τ)
        (mfderiv 𝓘(ℝ, ℝ) IQ (fun s ↦ C s τ) 0 (1 : ℝ)) := by rfl

@[simp, grind =]
theorem legendrePairing_apply (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (C : ℝ → ℝ → Q) (τ : ℝ) :
    legendrePairing IQ L c ζ C τ =
      partialV IQ L (c τ) (extChartAt IQ (c τ) (c τ)) (mfderiv 𝓘(ℝ, ℝ) IQ c τ (1 : ℝ)) (ζ τ)
        (mfderiv 𝓘(ℝ, ℝ) IQ (fun s ↦ C s τ) 0 (1 : ℝ)) := by rfl

omit [IsManifold IQ ∞ Q] in
private lemma mk_tangent_eq {x₁ x₂ : Q} {v₁ : TangentSpace IQ x₁} {v₂ : TangentSpace IQ x₂}
    (hx : x₁ = x₂) (hv : (v₁ : EQ) = (v₂ : EQ)) :
    TotalSpace.mk' EQ x₁ v₁ = TotalSpace.mk' EQ x₂ v₂ := by
  subst hx; exact TotalSpace.ext rfl (heq_of_eq hv)

omit [IsManifold IQ ∞ Q] in
private lemma tangentLift_eq_of_eventuallyEq {γ₁ γ₂ : ℝ → Q} {τ : ℝ}
    (h : γ₁ =ᶠ[𝓝 τ] γ₂) : tangentLift IQ γ₁ τ = tangentLift IQ γ₂ τ := by
  have hx : γ₁ τ = γ₂ τ := h.self_of_nhds
  have hm := congr_arg (fun A ↦ A (1 : ℝ)) (h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := IQ))
  rw [tangentLift_def, tangentLift_def]
  exact mk_tangent_eq IQ hx (congr_arg (fun v : TangentSpace IQ (γ₁ τ) ↦ (v : EQ)) hm)

/-- Vanishing of `legendrePairing` at any time `τ` where `s ↦ C s τ` is constant. -/
theorem legendrePairing_eq_zero_of_const (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    {C : ℝ → ℝ → Q} {τ : ℝ} (hconst : ∀ s : ℝ, C s τ = c τ) :
    legendrePairing IQ L c ζ C τ = 0 := by
  have hfun : (fun s : ℝ ↦ C s τ) = fun _ ↦ c τ := funext hconst
  have hmfd : (mfderiv 𝓘(ℝ, ℝ) IQ (fun s ↦ C s τ) 0 (1 : ℝ) : EQ) = 0 := by
    rw [hfun, mfderiv_const]; rfl
  rw [legendrePairing_apply, hmfd]
  exact map_zero _

/-- Evaluating `partialV` in any chart `q₀` containing `c τ` on the coordinate variation
`deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0` recovers the chart-independent `legendrePairing`. -/
theorem partialV_deriv_extChartAt_eq_legendrePairing (L : TangentBundle IQ Q × ℝ → ℝ)
    {c : ℝ → Q} {ζ : ℝ → ℝ} {C : ℝ → ℝ → Q} {q₀ : Q} {τ : ℝ}
    (hC_diff : MDifferentiableAt 𝓘(ℝ, ℝ) IQ (fun s ↦ C s τ) 0)
    (hC0 : C 0 τ = c τ) (hτ : c τ ∈ (chartAt HQ q₀).source) :
    partialV IQ L q₀ (qChart IQ c q₀ τ) (vChart IQ c q₀ τ) (ζ τ)
      (deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0) =
      legendrePairing IQ L c ζ C τ := by
  have hv := vChart_eq_deriv_qChart IQ hC_diff (hC0.symm ▸ hτ)
  rw [qChart_def] at hv
  let w : EQ := mfderiv 𝓘(ℝ, ℝ) IQ (fun s ↦ C s τ) 0 (1 : ℝ)
  have hmk : TotalSpace.mk' EQ (C 0 τ) (mfderiv 𝓘(ℝ, ℝ) IQ (fun s ↦ C s τ) 0 (1 : ℝ)) =
      TotalSpace.mk' EQ (c τ) (w : TangentSpace IQ (c τ)) :=
    mk_tangent_eq IQ hC0 rfl
  have hv' : deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0 =
      (trivializationAt EQ (TangentSpace IQ) q₀
        (TotalSpace.mk' EQ (c τ) (w : TangentSpace IQ (c τ)))).2 := by
    rw [← hv, vChart_apply, tangentLift_def, hmk]
  rw [hv', qChart_apply, vChart_apply, tangentLift_def, legendrePairing_apply]
  exact partialV_in_chart IQ hτ (mfderiv 𝓘(ℝ, ℝ) IQ c τ (1 : ℝ)) (ζ τ) w

section WithBoundaryless
variable [IQ.Boundaryless]

omit [IQ.Boundaryless] in
private lemma hasDerivAt_qChart_and_vChart_variation {C : ℝ → ℝ → Q} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hC : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C) U)
    {q₀ : Q} (hsrc : ∀ p ∈ U, C p.1 p.2 ∈ (chartAt HQ q₀).source) :
    ContDiffOn ℝ ∞ (fun t ↦ deriv (fun s ↦ extChartAt IQ q₀ (C s t)) 0)
        {t | ((0 : ℝ), t) ∈ U} ∧
      ∀ τ : ℝ, ((0 : ℝ), τ) ∈ U →
        HasDerivAt (fun s ↦ qChart IQ (C s) q₀ τ)
          (deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0) 0 ∧
        HasDerivAt (fun s ↦ vChart IQ (C s) q₀ τ)
          (deriv (fun t ↦ deriv (fun s ↦ extChartAt IQ q₀ (C s t)) 0) τ) 0 := by
  set Φ : ℝ × ℝ → EQ := fun p ↦ extChartAt IQ q₀ (C p.1 p.2)
  have hΦ : ContDiffOn ℝ ∞ Φ U := by
    have hid : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ ↦ p) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.prodMk
        (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff
    exact contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_extChartAt (I := IQ) (x := q₀)).comp
        (hC.comp (hid.contMDiffOn (s := U)) fun _ hp ↦ hp) hsrc
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  have hfdΦ : ContDiffOn ℝ ∞ (fderiv ℝ Φ) U := hΦ.fderiv_of_isOpen hU (by simp)
  have hslice_open : IsOpen {t : ℝ | ((0 : ℝ), t) ∈ U} :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hδq_eq : ∀ p ∈ U, deriv (fun s ↦ Φ (s, p.2)) p.1 = fderiv ℝ Φ p e₁ := fun p hp ↦ by
    have hd := ((hΦ p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp) |>.hasFDerivAt
    have hp1 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) e₁ p.1 :=
      (show HasDerivAt (fun s : ℝ ↦ s) 1 p.1 from hasDerivAt_id p.1).prodMk
        (hasDerivAt_const p.1 p.2)
    exact (show HasDerivAt (Φ ∘ fun s : ℝ ↦ (s, p.2)) _ p.1 from hd.comp_hasDerivAt p.1 hp1).deriv
  have hv_eq : ∀ p ∈ U, vChart IQ (C p.1) q₀ p.2 = fderiv ℝ Φ p e₂ := fun p hp ↦ by
    have hCp : MDifferentiableAt 𝓘(ℝ, ℝ) IQ (C p.1) p.2 := by
      have hid : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun t : ℝ ↦ (p.1, t)) :=
        contMDiff_const.prodMk contMDiff_id
      exact (((hC p hp).contMDiffAt (hU.mem_nhds hp)).comp p.2
        (hid.contMDiffAt (x := p.2))).mdifferentiableAt (by simp)
    rw [vChart_eq_deriv_qChart IQ hCp (hsrc p hp), qChart_def]
    have hd := ((hΦ p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp) |>.hasFDerivAt
    have hp2 : HasDerivAt (fun t : ℝ ↦ (p.1, t)) e₂ p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (show HasDerivAt (fun t : ℝ ↦ t) 1 p.2 from hasDerivAt_id _)
    exact (show HasDerivAt (Φ ∘ fun t : ℝ ↦ (p.1, t)) _ p.2 from hd.comp_hasDerivAt p.2 hp2).deriv
  refine ⟨((ContinuousLinearMap.apply ℝ EQ e₁).contDiff.comp_contDiffOn hfdΦ |>.comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ ht ↦ ht).congr
      (fun t ht ↦ hδq_eq ((0 : ℝ), t) ht), fun τ hτ ↦ ?_⟩
  have hΦ_at : ContDiffAt ℝ ∞ Φ (0, τ) := (hΦ (0, τ) hτ).contDiffAt (hU.mem_nhds hτ)
  have hfd_at : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (0, τ) := (hfdΦ (0, τ) hτ).contDiffAt (hU.mem_nhds hτ)
  have hsymm : fderiv ℝ (fderiv ℝ Φ) (0, τ) e₁ e₂ = fderiv ℝ (fderiv ℝ Φ) (0, τ) e₂ e₁ :=
    (hΦ_at.isSymmSndFDerivAt (by simp)).eq e₁ e₂
  have hp1 : HasDerivAt (fun s : ℝ ↦ (s, τ)) e₁ 0 :=
    (show HasDerivAt (fun s : ℝ ↦ s) 1 0 from hasDerivAt_id 0).prodMk (hasDerivAt_const 0 τ)
  constructor
  · have hd : HasDerivAt (fun s ↦ Φ (s, τ)) (fderiv ℝ Φ (0, τ) e₁) 0 :=
      show HasDerivAt (Φ ∘ fun s : ℝ ↦ (s, τ)) _ 0 from
        (hΦ_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp1
    simpa only [qChart_def] using hd.congr_deriv (hδq_eq (0, τ) hτ).symm
  · have h1 : HasDerivAt ((fderiv ℝ Φ) ∘ fun s : ℝ ↦ (s, τ)) (fderiv ℝ (fderiv ℝ Φ) (0, τ) e₁) 0 :=
      (hfd_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp1
    have hd_s : HasDerivAt (fun s ↦ fderiv ℝ Φ (s, τ) e₂)
        (fderiv ℝ (fderiv ℝ Φ) (0, τ) e₁ e₂) 0 :=
      show HasDerivAt ((ContinuousLinearMap.apply ℝ EQ e₂) ∘ (fderiv ℝ Φ) ∘ fun s : ℝ ↦ (s, τ)) _ 0
        from (ContinuousLinearMap.apply ℝ EQ e₂).hasFDerivAt.comp_hasDerivAt 0 h1
    have hp2 : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), t)) e₂ τ :=
      (hasDerivAt_const τ (0 : ℝ)).prodMk (show HasDerivAt (fun t : ℝ ↦ t) 1 τ from hasDerivAt_id τ)
    have h2 : HasDerivAt ((fderiv ℝ Φ) ∘ fun t : ℝ ↦ ((0 : ℝ), t))
        (fderiv ℝ (fderiv ℝ Φ) (0, τ) e₂) τ :=
      (hfd_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ hp2
    have hd_t : HasDerivAt (fun t ↦ fderiv ℝ Φ (0, t) e₁)
        (fderiv ℝ (fderiv ℝ Φ) (0, τ) e₂ e₁) τ :=
      show HasDerivAt ((ContinuousLinearMap.apply ℝ EQ e₁) ∘ (fderiv ℝ Φ) ∘ fun t ↦ ((0 : ℝ), t))
        _ τ from (ContinuousLinearMap.apply ℝ EQ e₁).hasFDerivAt.comp_hasDerivAt τ h2
    have hnhds_s : ∀ᶠ s in 𝓝 (0 : ℝ), vChart IQ (C s) q₀ τ = fderiv ℝ Φ (s, τ) e₂ := by
      filter_upwards [(hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hτ] with s hs
      exact hv_eq (s, τ) hs
    have hnhds_t : ∀ᶠ t in 𝓝 τ, deriv (fun s ↦ Φ (s, t)) 0 = fderiv ℝ Φ (0, t) e₁ := by
      filter_upwards [hslice_open.mem_nhds hτ] with t ht using hδq_eq (0, t) ht
    exact (hd_s.congr_of_eventuallyEq hnhds_s).congr_deriv
      (hsymm.trans (hd_t.congr_of_eventuallyEq hnhds_t).deriv.symm)

/-- **Chart-local variation formula for `L`.** For a smooth variation `C` on an open neighborhood
`U` of `(0, τ)` mapped into `(chartAt HQ q₀).source` with `C 0 = c` near `τ`, the parametric
derivative `(d/ds)|_{s=0} L(tangentLift (C s) τ, z)` splits as `(∂L/∂q)(δq τ) + (∂L/∂q̇)(δq' τ)`. -/
theorem hasDerivAt_lagrangian_variation_in_chart {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} {C : ℝ → ℝ → Q} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hC : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C) U)
    (hC0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ U → C 0 t = c t)
    {q₀ : Q} (hsrc : ∀ p ∈ U, C p.1 p.2 ∈ (chartAt HQ q₀).source)
    {τ : ℝ} (hτ : ((0 : ℝ), τ) ∈ U) (z : ℝ) :
    HasDerivAt (fun s ↦ L (tangentLift IQ (C s) τ, z))
      (partialQ IQ L q₀ (qChart IQ c q₀ τ) (vChart IQ c q₀ τ) z
          (deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0) +
        partialV IQ L q₀ (qChart IQ c q₀ τ) (vChart IQ c q₀ τ) z
          (deriv (fun t ↦ deriv (fun s ↦ extChartAt IQ q₀ (C s t)) 0) τ)) 0 := by
  obtain ⟨_, hqv⟩ := hasDerivAt_qChart_and_vChart_variation IQ hU hC hsrc
  obtain ⟨hdq, hdv⟩ := hqv τ hτ
  have hC0_ev : C 0 =ᶠ[𝓝 τ] c := by
    filter_upwards [(hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hτ]
      with t ht using hC0 t ht
  have htl_eq : tangentLift IQ (C 0) τ = tangentLift IQ c τ :=
    tangentLift_eq_of_eventuallyEq IQ hC0_ev
  set q₀_val : EQ := qChart IQ c q₀ τ
  set v₀_val : EQ := vChart IQ c q₀ τ
  have hq0_eq : qChart IQ (C 0) q₀ τ = q₀_val := by rw [qChart_apply, hC0 τ hτ, ← qChart_apply]
  have hv0_eq : vChart IQ (C 0) q₀ τ = v₀_val := by rw [vChart_apply, htl_eq, ← vChart_apply]
  have hq_tgt : q₀_val ∈ (extChartAt IQ q₀).target := by
    dsimp [q₀_val]; rw [qChart_apply]
    exact (extChartAt IQ q₀).map_source (by rw [extChartAt_source, ← hC0 τ hτ]; exact hsrc _ hτ)
  let F : EQ × EQ → ℝ := fun pv ↦ chartL IQ L q₀ pv.1 pv.2 z
  have hF_smooth : ContDiffOn ℝ ∞ F ((extChartAt IQ q₀).target ×ˢ univ) :=
    (contDiffOn_chartL IQ hL q₀).comp (contDiffOn_id.prodMk contDiffOn_const)
      fun _ hpv ↦ ⟨hpv, mem_univ z⟩
  have hFd : HasFDerivAt F (fderiv ℝ F (q₀_val, v₀_val)) (q₀_val, v₀_val) :=
    ((hF_smooth (q₀_val, v₀_val) ⟨hq_tgt, mem_univ _⟩).contDiffAt
      (((isOpen_extChartAt_target q₀).prod isOpen_univ).mem_nhds
        ⟨hq_tgt, mem_univ _⟩)).differentiableAt (by simp) |>.hasFDerivAt
  set dq : EQ := deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0
  set dv : EQ := deriv (fun t ↦ deriv (fun s ↦ extChartAt IQ q₀ (C s t)) 0) τ
  have hFd_at : HasFDerivAt F (fderiv ℝ F (q₀_val, v₀_val))
      (qChart IQ (C 0) q₀ τ, vChart IQ (C 0) q₀ τ) := by rwa [hq0_eq, hv0_eq]
  have hcomp : HasDerivAt (F ∘ fun s ↦ (qChart IQ (C s) q₀ τ, vChart IQ (C s) q₀ τ))
      (fderiv ℝ F (q₀_val, v₀_val) (dq, dv)) 0 :=
    hFd_at.comp_hasDerivAt 0 (hdq.prodMk hdv)
  have hf1 : (fderiv ℝ F (q₀_val, v₀_val)).comp (ContinuousLinearMap.inl ℝ EQ EQ) =
      partialQ IQ L q₀ q₀_val v₀_val z := by
    rw [partialQ_apply]
    exact ((hFd.comp q₀_val (hasFDerivAt_prodMk_left (𝕜 := ℝ) q₀_val v₀_val)).fderiv).symm
  have hf2 : (fderiv ℝ F (q₀_val, v₀_val)).comp (ContinuousLinearMap.inr ℝ EQ EQ) =
      partialV IQ L q₀ q₀_val v₀_val z := by
    rw [partialV_apply]
    exact ((hFd.comp v₀_val (hasFDerivAt_prodMk_right (𝕜 := ℝ) q₀_val v₀_val)).fderiv).symm
  have hval : fderiv ℝ F (q₀_val, v₀_val) (dq, dv) =
      partialQ IQ L q₀ q₀_val v₀_val z dq + partialV IQ L q₀ q₀_val v₀_val z dv := by
    have hsplit : (dq, dv) = ContinuousLinearMap.inl ℝ EQ EQ dq +
        ContinuousLinearMap.inr ℝ EQ EQ dv := by ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hf1, hf2]
  have hev_L : (fun s ↦ L (tangentLift IQ (C s) τ, z)) =ᶠ[𝓝 (0 : ℝ)]
      (F ∘ fun s ↦ (qChart IQ (C s) q₀ τ, vChart IQ (C s) q₀ τ)) := by
    filter_upwards [(hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hτ] with s hs
    simp only [Function.comp_apply, F, chartL_apply, chartLift_qChart_vChart IQ (C s) (hsrc _ hs)]
  exact (hcomp.congr_of_eventuallyEq hev_L).congr_deriv hval

/-- **Chart covariance of the Herglotz Euler–Lagrange covector.** Whenever `c t` lies in
`(chartAt HQ q₀).source`, the centered Euler–Lagrange covector at `c t` equals the chart-`q₀`
Euler–Lagrange covector composed with `tangentCoordChange IQ (c t) q₀ (c t)`. -/
theorem herglotzEulerLagrangeChart_eq_comp {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} {t : ℝ}
    (hζ : DifferentiableAt ℝ ζ t) {q₀ : Q} (ht : c t ∈ (chartAt HQ q₀).source) :
    herglotzEulerLagrangeChart IQ L c ζ (c t) t =
      (herglotzEulerLagrangeChart IQ L c ζ q₀ t).comp (tangentCoordChange IQ (c t) q₀ (c t)) := by
  ext w; rw [ContinuousLinearMap.comp_apply]
  set x₀ : Q := c t
  let Cw : ℝ → ℝ → Q := fun s τ ↦ (extChartAt IQ x₀).symm (qChart IQ c x₀ τ + s • w)
  let V_t : Set ℝ := c ⁻¹' ((chartAt HQ x₀).source ∩ (chartAt HQ q₀).source)
  have hVt_open : IsOpen V_t :=
    ((chartAt HQ x₀).open_source.inter (chartAt HQ q₀).open_source).preimage hc.continuous
  have ht_Vt : t ∈ V_t := ⟨mem_chart_source HQ x₀, ht⟩
  let T_good : Set EQ :=
    (extChartAt IQ x₀).target ∩ (extChartAt IQ x₀).symm ⁻¹' (chartAt HQ q₀).source
  have hT_open : IsOpen T_good :=
    (contMDiffOn_extChartAt_symm (I := IQ) (n := ∞) x₀).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) (chartAt HQ q₀).open_source
  have harg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ qChart IQ c x₀ p.2 + p.1 • w) (univ ×ˢ V_t) :=
    (((contDiffOn_qChart IQ hc x₀).mono fun _ (h : _ ∈ V_t) ↦ h.1).comp contDiffOn_snd
      mapsTo_snd_prod).add (contDiff_fst.smul contDiff_const).contDiffOn
  let U : Set (ℝ × ℝ) :=
    (univ ×ˢ V_t) ∩ (fun p : ℝ × ℝ ↦ qChart IQ c x₀ p.2 + p.1 • w) ⁻¹' T_good
  have hU_open : IsOpen U :=
    harg.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hVt_open) hT_open
  have hCw_U : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry Cw) U := by
    have hid : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ ↦ p) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    exact (contMDiffOn_extChartAt_symm x₀).comp
      ((contMDiffOn_iff_contDiffOn.mpr harg).comp (hid.contMDiffOn (s := U)) fun _ hp ↦ hp.1)
      fun _ hp ↦ hp.2.1
  have hCw0_U : ∀ τ : ℝ, ((0 : ℝ), τ) ∈ U → Cw 0 τ = c τ := fun τ hτ ↦ by
    have hsrc_x₀ : c τ ∈ (extChartAt IQ x₀).source := by rw [extChartAt_source]; exact hτ.1.2.1
    dsimp only [Cw]; rw [qChart_apply, zero_smul, add_zero, (extChartAt IQ x₀).left_inv hsrc_x₀]
  have h0t_U : ((0 : ℝ), t) ∈ U := by
    refine ⟨⟨mem_univ _, ht_Vt⟩, ?_, ?_⟩
    · simp only [qChart_apply, zero_smul, add_zero, x₀]; exact mem_extChartAt_target (c t)
    · simp only [mem_preimage, qChart_apply, zero_smul, add_zero,
        (extChartAt IQ x₀).left_inv (mem_extChartAt_source x₀), x₀]
      exact ht
  have hsrc_x₀ : ∀ p ∈ U, Cw p.1 p.2 ∈ (chartAt HQ x₀).source := fun p hp ↦ by
    rw [← extChartAt_source (I := IQ)]; exact (extChartAt IQ x₀).map_target hp.2.1
  have hsrc_q₀ : ∀ p ∈ U, Cw p.1 p.2 ∈ (chartAt HQ q₀).source := fun _ hp ↦ hp.2.2
  have hdL_eq := (hasDerivAt_lagrangian_variation_in_chart IQ hL hU_open hCw_U hCw0_U hsrc_x₀
    h0t_U (ζ t)).unique
    (hasDerivAt_lagrangian_variation_in_chart IQ hL hU_open hCw_U hCw0_U hsrc_q₀ h0t_U (ζ t))
  have hslice_U : IsOpen {τ : ℝ | ((0 : ℝ), τ) ∈ U} :=
    hU_open.preimage (continuous_const.prodMk continuous_id)
  have hδq_x₀_ev : (fun τ ↦ deriv (fun s ↦ extChartAt IQ x₀ (Cw s τ)) 0) =ᶠ[𝓝 t] fun _ ↦ w := by
    filter_upwards [hslice_U.mem_nhds h0t_U] with τ hτ
    have hev_s : (fun s ↦ extChartAt IQ x₀ (Cw s τ)) =ᶠ[𝓝 (0 : ℝ)]
        fun s ↦ qChart IQ c x₀ τ + s • w := by
      filter_upwards [(hU_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hτ]
        with s hs using (extChartAt IQ x₀).right_inv hs.2.1
    have hd_lin : HasDerivAt (fun s : ℝ ↦ qChart IQ c x₀ τ + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (qChart IQ c x₀ τ)
    exact (hd_lin.congr_of_eventuallyEq hev_s).deriv
  have hδq_x₀_at : deriv (fun s ↦ extChartAt IQ x₀ (Cw s t)) 0 = w := hδq_x₀_ev.self_of_nhds
  have hdδq_x₀_at : deriv (fun τ ↦ deriv (fun s ↦ extChartAt IQ x₀ (Cw s τ)) 0) t = 0 := by
    rw [hδq_x₀_ev.deriv_eq, deriv_const]
  set δq₀ : ℝ → EQ := fun τ ↦ deriv (fun s ↦ extChartAt IQ q₀ (Cw s τ)) 0
  have hδq₀_at : δq₀ t = tangentCoordChange IQ x₀ q₀ x₀ w := by
    have hm : ContMDiffOn 𝓘(ℝ, EQ) 𝓘(ℝ, EQ) ∞ (extChartAt IQ q₀ ∘ (extChartAt IQ x₀).symm) T_good :=
      (contMDiffOn_extChartAt (I := IQ) (x := q₀)).comp
        ((contMDiffOn_extChartAt_symm x₀).mono inter_subset_left) fun _ hu ↦ hu.2
    have hmem_T : extChartAt IQ x₀ x₀ ∈ T_good := by
      have h := h0t_U.2; simpa [qChart_apply, zero_smul, add_zero, x₀] using h
    have hdf := (((contMDiffOn_iff_contDiffOn.mp hm) _ hmem_T).contDiffAt
      (hT_open.mem_nhds hmem_T)).differentiableAt (by simp) |>.hasFDerivAt
    have h_tcc : HasFDerivAt (extChartAt IQ q₀ ∘ (extChartAt IQ x₀).symm)
        (tangentCoordChange IQ x₀ q₀ x₀) (qChart IQ c x₀ t + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero, qChart_apply, show c t = x₀ from rfl, tangentCoordChange_def,
        IQ.range_eq_univ, fderivWithin_univ]
      exact hdf
    have hlin : HasDerivAt (fun s : ℝ ↦ qChart IQ c x₀ t + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (qChart IQ c x₀ t)
    exact (show HasDerivAt ((extChartAt IQ q₀ ∘ (extChartAt IQ x₀).symm) ∘
        fun s : ℝ ↦ qChart IQ c x₀ t + s • w) _ 0 from
      h_tcc.comp_hasDerivAt 0 hlin).deriv
  set pv_x₀ : ℝ → EQ →L[ℝ] ℝ := fun s ↦ partialV IQ L x₀ (qChart IQ c x₀ s) (vChart IQ c x₀ s) (ζ s)
  set pv_q₀ : ℝ → EQ →L[ℝ] ℝ := fun s ↦ partialV IQ L q₀ (qChart IQ c q₀ s) (vChart IQ c q₀ s) (ζ s)
  have hpv_diff : ∀ q₁ : Q, c t ∈ (chartAt HQ q₁).source →
      DifferentiableAt ℝ (fun s ↦ partialV IQ L q₁ (qChart IQ c q₁ s) (vChart IQ c q₁ s) (ζ s)) t :=
    fun q₁ hq₁ ↦ by
      have hdom_open : IsOpen (c ⁻¹' (chartAt HQ q₁).source) :=
        (chartAt HQ q₁).open_source.preimage hc.continuous
      have hq_diff := ((contDiffOn_qChart IQ hc q₁ t hq₁).contDiffAt
        (hdom_open.mem_nhds hq₁)).differentiableAt (by simp)
      have hv_diff := ((contDiffOn_vChart IQ hc q₁ t hq₁).contDiffAt
        (hdom_open.mem_nhds hq₁)).differentiableAt (by simp)
      have hpt_mem : ((qChart IQ c q₁ t, vChart IQ c q₁ t), ζ t) ∈
          (((extChartAt IQ q₁).target ×ˢ (univ : Set EQ)) ×ˢ (univ : Set ℝ)) :=
        ⟨⟨by rw [qChart_apply]; exact (extChartAt IQ q₁).map_source (by rwa [extChartAt_source]),
          mem_univ _⟩, mem_univ _⟩
      exact (((contDiffOn_partialV IQ hL q₁ _ hpt_mem).contDiffAt
        ((((isOpen_extChartAt_target q₁).prod isOpen_univ).prod isOpen_univ).mem_nhds
          hpt_mem)).differentiableAt (by simp)).comp t ((hq_diff.prodMk hv_diff).prodMk hζ)
  have hδq₀_diff : DifferentiableAt ℝ δq₀ t :=
    (((hasDerivAt_qChart_and_vChart_variation IQ hU_open hCw_U hsrc_q₀).1 t h0t_U).contDiffAt
      (hslice_U.mem_nhds h0t_U)).differentiableAt (by simp)
  have hpair_ev : (fun τ ↦ pv_x₀ τ w) =ᶠ[𝓝 t] fun τ ↦ pv_q₀ τ (δq₀ τ) := by
    filter_upwards [hslice_U.mem_nhds h0t_U, hδq_x₀_ev] with τ hτ hw_τ
    have hid : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun s : ℝ ↦ (s, τ)) :=
      contMDiff_id.prodMk contMDiff_const
    have hdiff_Cw : MDifferentiableAt 𝓘(ℝ, ℝ) IQ (fun s ↦ Cw s τ) 0 :=
      (((hCw_U (0, τ) hτ).contMDiffAt (hU_open.mem_nhds hτ)).comp 0
        (hid.contMDiffAt (x := 0))).mdifferentiableAt (by simp)
    have h1 := partialV_deriv_extChartAt_eq_legendrePairing IQ L (ζ := ζ) hdiff_Cw
      (hCw0_U τ hτ) hτ.1.2.1
    have h2 := partialV_deriv_extChartAt_eq_legendrePairing IQ L (ζ := ζ) hdiff_Cw
      (hCw0_U τ hτ) hτ.1.2.2
    rw [hw_τ] at h1; exact h1.trans h2.symm
  have hd_lhs : HasDerivAt (fun τ ↦ pv_x₀ τ w) ((deriv pv_x₀ t) w) t := by
    simpa only [map_zero, add_zero] using
      (hpv_diff x₀ (mem_chart_source HQ x₀)).hasDerivAt.clm_apply (hasDerivAt_const t w)
  have hd_pair_eq : (deriv pv_x₀ t) w = (deriv pv_q₀ t) (δq₀ t) + pv_q₀ t (deriv δq₀ t) :=
    (hd_lhs.congr_of_eventuallyEq hpair_ev.symm).unique
      ((hpv_diff q₀ ht).hasDerivAt.clm_apply hδq₀_diff.hasDerivAt)
  have hpv_at_eq : pv_x₀ t w = pv_q₀ t (δq₀ t) := hpair_ev.self_of_nhds
  rw [hδq_x₀_at, hdδq_x₀_at, map_zero, add_zero] at hdL_eq
  simp only [herglotzEulerLagrangeChart_apply, sub_apply, smul_apply, smul_eq_mul, x₀]
  change (deriv pv_x₀ t) w - partialQ IQ L x₀ (qChart IQ c x₀ t) (vChart IQ c x₀ t) (ζ t) w -
      partialZ IQ L (tangentLift IQ c t) (ζ t) * (pv_x₀ t w) =
    (deriv pv_q₀ t) (tangentCoordChange IQ x₀ q₀ x₀ w) -
      partialQ IQ L q₀ (qChart IQ c q₀ t) (vChart IQ c q₀ t) (ζ t)
        (tangentCoordChange IQ x₀ q₀ x₀ w) -
      partialZ IQ L (tangentLift IQ c t) (ζ t) * pv_q₀ t (tangentCoordChange IQ x₀ q₀ x₀ w)
  rw [← hδq₀_at]
  linear_combination hd_pair_eq - hdL_eq - partialZ IQ L (tangentLift IQ c t) (ζ t) * hpv_at_eq

/-- Inside `(chartAt HQ q₀).source`, the Herglotz Euler–Lagrange covector vanishes in chart `q₀`
if and only if it vanishes in the centered chart at `c t`. -/
theorem herglotzEulerLagrangeChart_eq_zero_iff {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} {t : ℝ}
    (hζ : DifferentiableAt ℝ ζ t) {q₀ : Q} (ht : c t ∈ (chartAt HQ q₀).source) :
    herglotzEulerLagrangeChart IQ L c ζ q₀ t = 0 ↔
      herglotzEulerLagrangeChart IQ L c ζ (c t) t = 0 := by
  rw [herglotzEulerLagrangeChart_eq_comp IQ hL hc hζ ht]
  refine ⟨fun h ↦ by rw [h, ContinuousLinearMap.zero_comp], fun h ↦ ?_⟩
  ext u
  have hsrc : c t ∈ (extChartAt IQ q₀).source := by rwa [extChartAt_source]
  have hinv : tangentCoordChange IQ (c t) q₀ (c t)
      (tangentCoordChange IQ q₀ (c t) (c t) u) = u := by
    rw [tangentCoordChange_comp ⟨⟨hsrc, mem_extChartAt_source (c t)⟩, hsrc⟩,
      tangentCoordChange_self hsrc]
  have hu := congr_arg (fun A : EQ →L[ℝ] ℝ ↦ A (tangentCoordChange IQ q₀ (c t) (c t) u)) h
  simpa only [ContinuousLinearMap.comp_apply, hinv, zero_apply] using hu

/-- Smoothness of `t ↦ herglotzEulerLagrangeChart IQ L c ζ q₀ t` on
`(c ⁻¹' (chartAt HQ q₀).source) ∩ Ioo (-1) 2`. -/
theorem contDiffOn_herglotzEulerLagrangeChart {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ}
    (hζ : ContDiffOn ℝ ∞ ζ (Ioo (-1) 2)) (q₀ : Q) :
    ContDiffOn ℝ ∞ (herglotzEulerLagrangeChart IQ L c ζ q₀)
      ((c ⁻¹' (chartAt HQ q₀).source) ∩ Ioo (-1) 2) := by
  set V : Set ℝ := (c ⁻¹' (chartAt HQ q₀).source) ∩ Ioo (-1) 2
  have hV_open : IsOpen V :=
    ((chartAt HQ q₀).open_source.preimage hc.continuous).inter isOpen_Ioo
  have htriple : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((qChart IQ c q₀ s, vChart IQ c q₀ s), ζ s)) V :=
    (((contDiffOn_qChart IQ hc q₀).mono inter_subset_left).prodMk
      ((contDiffOn_vChart IQ hc q₀).mono inter_subset_left)).prodMk (hζ.mono inter_subset_right)
  have hmaps : MapsTo (fun s : ℝ ↦ ((qChart IQ c q₀ s, vChart IQ c q₀ s), ζ s)) V
      (((extChartAt IQ q₀).target ×ˢ univ) ×ˢ univ) := fun s hs ↦ by
    refine ⟨⟨?_, mem_univ _⟩, mem_univ _⟩
    dsimp; rw [qChart_apply]
    exact (extChartAt IQ q₀).map_source (by rw [extChartAt_source]; exact hs.1)
  have hpv := (contDiffOn_partialV IQ hL q₀).comp htriple hmaps
  have hpq := (contDiffOn_partialQ IQ hL q₀).comp htriple hmaps
  have hpz : ContDiffOn ℝ ∞ (fun s ↦ partialZ IQ L (tangentLift IQ c s) (ζ s)) V :=
    (contDiff_partialZ_along_curve IQ hL hc).contDiffOn.comp
      (contDiffOn_id.prodMk (hζ.mono inter_subset_right)) fun _ _ ↦ mem_univ _
  exact ((hpv.deriv_of_isOpen hV_open (by simp)).sub hpq).sub (hpz.smul hpv)

/-- **Subinterval integration by parts for the Herglotz variation.** On any `[a, b] ⊆ (-1, 2)`
whose image under `c` lies inside `(chartAt HQ q₀).source`, the `σ`-weighted variation integral
equals the chart-independent Legendre boundary difference minus the `σ`-weighted Euler–Lagrange
pairing. -/
theorem intervalIntegral_herglotz_variation_subinterval {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ}
    (hζ : ContDiffOn ℝ ∞ ζ (Ioo (-1) 2)) {C : ℝ → ℝ → Q}
    (hC_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C))
    (hC0 : ∀ t : ℝ, C 0 t = c t)
    {a b : ℝ} (hab : a ≤ b) (hab_Ioo : Icc a b ⊆ Ioo (-1 : ℝ) 2)
    {q₀ : Q} (hchart : ∀ τ ∈ Icc a b, c τ ∈ (chartAt HQ q₀).source) :
    ∫ τ in a..b,
        herglotzIntegratingFactor IQ L c ζ τ *
          deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 =
      (herglotzIntegratingFactor IQ L c ζ b * legendrePairing IQ L c ζ C b -
        herglotzIntegratingFactor IQ L c ζ a * legendrePairing IQ L c ζ C a) -
      ∫ τ in a..b,
        herglotzIntegratingFactor IQ L c ζ τ *
          herglotzEulerLagrangeChart IQ L c ζ q₀ τ
            (deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0) := by
  set σ : ℝ → ℝ := herglotzIntegratingFactor IQ L c ζ
  set δq : ℝ → EQ := fun τ ↦ deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0
  set pv : ℝ → EQ →L[ℝ] ℝ :=
    fun s ↦ partialV IQ L q₀ (qChart IQ c q₀ s) (vChart IQ c q₀ s) (ζ s)
  set pz : ℝ → ℝ := fun s ↦ partialZ IQ L (tangentLift IQ c s) (ζ s)
  let U : Set (ℝ × ℝ) := (uncurry C) ⁻¹' (chartAt HQ q₀).source
  have hU_open : IsOpen U := (chartAt HQ q₀).open_source.preimage hC_smooth.continuous
  have hmem_U : ∀ τ ∈ Icc a b, ((0 : ℝ), τ) ∈ U := fun τ hτ ↦ by
    change C 0 τ ∈ (chartAt HQ q₀).source; rw [hC0 τ]; exact hchart τ hτ
  obtain ⟨hδq_smooth, _⟩ := hasDerivAt_qChart_and_vChart_variation IQ hU_open
    hC_smooth.contMDiffOn fun _ hp ↦ hp
  have hslice_open : IsOpen {t : ℝ | ((0 : ℝ), t) ∈ U} :=
    hU_open.preimage (continuous_const.prodMk continuous_id)
  set V : Set ℝ := (c ⁻¹' (chartAt HQ q₀).source) ∩ Ioo (-1) 2
  have hV_open : IsOpen V :=
    ((chartAt HQ q₀).open_source.preimage hc.continuous).inter isOpen_Ioo
  have hsub_V : Icc a b ⊆ V := fun τ hτ ↦ ⟨hchart τ hτ, hab_Ioo hτ⟩
  have hpv_smooth : ContDiffOn ℝ ∞ pv V :=
    (contDiffOn_partialV IQ hL q₀).comp
      ((((contDiffOn_qChart IQ hc q₀).mono inter_subset_left).prodMk
        ((contDiffOn_vChart IQ hc q₀).mono inter_subset_left)).prodMk (hζ.mono inter_subset_right))
      fun s hs ↦ by
        refine ⟨⟨?_, mem_univ _⟩, mem_univ _⟩
        dsimp; rw [qChart_apply]
        exact (extChartAt IQ q₀).map_source (by rw [extChartAt_source]; exact hs.1)
  have hEL_cont : ContinuousOn (herglotzEulerLagrangeChart IQ L c ζ q₀) (Icc a b) :=
    (contDiffOn_herglotzEulerLagrangeChart IQ hL hc hζ q₀).continuousOn.mono hsub_V
  have hσ_cont : ContinuousOn σ (Icc a b) :=
    (continuousOn_herglotzIntegratingFactor IQ hL hc hζ.continuousOn).mono hab_Ioo
  have hd_prod : ∀ τ ∈ Icc a b,
      HasDerivAt (fun s ↦ (σ s • pv s) (δq s))
        ((σ τ • deriv pv τ + (- pz τ * σ τ) • pv τ) (δq τ) + (σ τ • pv τ) (deriv δq τ)) τ :=
    fun τ hτ ↦ by
      have hdσ := hasDerivAt_herglotzIntegratingFactor IQ hL hc hζ.continuousOn (hab_Ioo hτ)
      have hdpv := (((hpv_smooth τ (hsub_V hτ)).contDiffAt
        (hV_open.mem_nhds (hsub_V hτ))).differentiableAt (by simp)).hasDerivAt
      have hdδq := (((hδq_smooth τ (hmem_U τ hτ)).contDiffAt
        (hslice_open.mem_nhds (hmem_U τ hτ))).differentiableAt (by simp)).hasDerivAt
      exact (hdσ.smul hdpv).clm_apply hdδq
  set gL : ℝ → ℝ := fun τ ↦ σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0
  set gEL : ℝ → ℝ := fun τ ↦ σ τ * herglotzEulerLagrangeChart IQ L c ζ q₀ τ (δq τ)
  set gB : ℝ → ℝ := fun τ ↦
    (σ τ • deriv pv τ + (- pz τ * σ τ) • pv τ) (δq τ) + (σ τ • pv τ) (deriv δq τ)
  have hpt_eq : ∀ τ ∈ Icc a b, gL τ = gB τ - gEL τ := fun τ hτ ↦ by
    have hdL := (hasDerivAt_lagrangian_variation_in_chart IQ hL hU_open hC_smooth.contMDiffOn
      (fun t _ ↦ hC0 t) (fun _ hp ↦ hp) (hmem_U τ hτ) (ζ τ)).deriv
    dsimp only [gL, gEL, gB]
    rw [hdL, herglotzEulerLagrangeChart_apply]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, pv, pz]
    ring
  have hgL_cont : ContinuousOn gL (Icc a b) :=
    hσ_cont.mul ((contDiff_deriv_lagrangian_along_variation IQ hL hC_smooth).continuous
      |>.comp_continuousOn (continuousOn_id.prodMk (hζ.continuousOn.mono hab_Ioo)))
  have hgEL_cont : ContinuousOn gEL (Icc a b) :=
    hσ_cont.mul (hEL_cont.clm_apply (hδq_smooth.continuousOn.mono hmem_U))
  have hgB_cont : ContinuousOn gB (Icc a b) :=
    (hgL_cont.add hgEL_cont).congr fun τ hτ ↦ by
      change gB τ = gL τ + gEL τ; linarith [hpt_eq τ hτ]
  have hint_eq : ∫ τ in a..b, gL τ = (∫ τ in a..b, gB τ) - ∫ τ in a..b, gEL τ := by
    rw [← intervalIntegral.integral_sub (hgB_cont.intervalIntegrable_of_Icc hab)
      (hgEL_cont.intervalIntegrable_of_Icc hab)]
    exact intervalIntegral.integral_congr fun τ hτ ↦ hpt_eq τ (by rwa [uIcc_of_le hab] at hτ)
  have hftc : ∫ τ in a..b, gB τ = (σ b • pv b) (δq b) - (σ a • pv a) (δq a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hd_prod τ (by rwa [uIcc_of_le hab] at hτ))
      (hgB_cont.intervalIntegrable_of_Icc hab)
  have hC_diff_at : ∀ τ : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) IQ (fun s ↦ C s τ) 0 := fun τ ↦
    ((hC_smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := τ)))).contMDiffAt
      (x := 0)).mdifferentiableAt (by simp)
  rw [hint_eq, hftc, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    partialV_deriv_extChartAt_eq_legendrePairing IQ L (hC_diff_at b) (hC0 b)
      (hchart b ⟨hab, le_rfl⟩),
    partialV_deriv_extChartAt_eq_legendrePairing IQ L (hC_diff_at a) (hC0 a)
      (hchart a ⟨le_rfl, hab⟩)]

end WithBoundaryless

end ChartCovarianceAndIBP

/-! ### 2. The Implicit Herglotz Variational Principle -/

section ImplicitHerglotzTheorem

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q] [IQ.Boundaryless]

private lemma exists_chart_localized_variation {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c)
    {a b : ℝ} {q₀ : Q} (hchart : ∀ τ ∈ Icc a b, c τ ∈ (chartAt HQ q₀).source)
    (v : EQ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (htsupp : tsupport φ ⊆ Ioo a b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    ∃ C : ℝ → ℝ → Q,
      IsFixedEndpointVariation IQ c C ∧
      (∀ τ ∉ tsupport φ, ∀ s : ℝ, C s τ = c τ) ∧
      (∀ τ ∈ Icc a b, deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0 = φ τ • v) := by
  classical
  have hK_comp : IsCompact (qChart IQ c q₀ '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn ((contDiffOn_qChart IQ hc q₀).continuousOn.mono hchart)
  have hK_sub : qChart IQ c q₀ '' Icc a b ⊆ (extChartAt IQ q₀).target := by
    rintro _ ⟨τ, hτ, rfl⟩
    rw [qChart_apply]
    exact (extChartAt IQ q₀).map_source (by rw [extChartAt_source]; exact hchart τ hτ)
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    hK_comp.exists_thickening_subset_open (isOpen_extChartAt_target q₀) hK_sub
  obtain ⟨M₀, hM₀⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  set Mφ : ℝ := max M₀ 0 + 1
  have hMφ_pos : 0 < Mφ := by positivity
  have hφ_le : ∀ τ : ℝ, |φ τ| ≤ Mφ := fun τ ↦ by
    have h1 : ‖φ τ‖ ≤ M₀ := hM₀ τ
    rw [Real.norm_eq_abs] at h1; linarith [le_max_left M₀ 0]
  set Rs : ℝ := δ / (2 * (‖v‖ + 1) * Mφ)
  have hRs_pos : 0 < Rs := by positivity
  let κ : ℝ → ℝ := fun s ↦ s * TauCeti.smoothEndpointCutoff Rs 1 s
  have hκ_smooth : ContDiff ℝ ∞ κ :=
    contDiff_id.mul (TauCeti.contDiff_smoothEndpointCutoff Rs 1 (n := (⊤ : ℕ∞)))
  have hκ0 : κ 0 = 0 := by simp [κ]
  have hκ_deriv0 : HasDerivAt κ 1 0 := by
    have hcut_diff : DifferentiableAt ℝ (TauCeti.smoothEndpointCutoff Rs 1) 0 :=
      (TauCeti.contDiff_smoothEndpointCutoff Rs 1 (n := 1)).differentiable one_ne_zero 0
    have hd : HasDerivAt κ
        (1 * TauCeti.smoothEndpointCutoff Rs 1 0 + 0 * deriv (TauCeti.smoothEndpointCutoff Rs 1) 0)
        0 := (hasDerivAt_id (0 : ℝ)).mul hcut_diff.hasDerivAt
    exact hd.congr_deriv (by simp [TauCeti.smoothEndpointCutoff_zero])
  have hκ_bound : ∀ s : ℝ, |κ s| ≤ Rs := fun s ↦ by
    by_cases hs : |s| < Rs
    · calc |κ s| = |s| * |TauCeti.smoothEndpointCutoff Rs 1 s| := abs_mul _ _
        _ ≤ Rs * 1 := mul_le_mul hs.le
          (by rw [abs_of_nonneg (TauCeti.smoothEndpointCutoff_nonneg Rs 1 s)]
              exact TauCeti.smoothEndpointCutoff_le_one Rs 1 s)
          (abs_nonneg _) hRs_pos.le
        _ = Rs := mul_one Rs
    · push Not at hs
      have hcut0 : TauCeti.smoothEndpointCutoff Rs 1 s = 0 :=
        TauCeti.smoothEndpointCutoff_eq_zero_of_le_abs (ε := Rs) (γ := 1)
          (by simpa using hRs_pos) (by simpa using hs)
      dsimp only [κ]
      rw [hcut0, mul_zero, abs_zero]
      exact hRs_pos.le
  have hin_tgt : ∀ s : ℝ, ∀ τ ∈ Icc a b,
      qChart IQ c q₀ τ + (κ s * φ τ) • v ∈ (extChartAt IQ q₀).target := fun s τ hτ ↦ by
    apply hthick; rw [mem_thickening_iff]
    refine ⟨qChart IQ c q₀ τ, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul]
    calc |κ s| * |φ τ| * ‖v‖
        ≤ Rs * Mφ * (‖v‖ + 1) :=
          mul_le_mul (mul_le_mul (hκ_bound s) (hφ_le τ) (abs_nonneg _) hRs_pos.le)
            (by linarith) (norm_nonneg v) (by positivity)
      _ = δ / 2 := by dsimp [Rs]; field_simp
      _ < δ := by linarith
  let C : ℝ → ℝ → Q := fun s τ ↦
    if τ ∈ Ioo a b then (extChartAt IQ q₀).symm (qChart IQ c q₀ τ + (κ s * φ τ) • v) else c τ
  have hC_out : ∀ τ ∉ tsupport φ, ∀ s : ℝ, C s τ = c τ := fun τ hτ s ↦ by
    dsimp only [C]
    split_ifs with hIoo
    · have hφ0 : φ τ = 0 := image_eq_zero_of_notMem_tsupport hτ
      have hsrc : c τ ∈ (extChartAt IQ q₀).source := by
        rw [extChartAt_source]; exact hchart τ (Ioo_subset_Icc_self hIoo)
      rw [hφ0, mul_zero, zero_smul, add_zero, qChart_apply, (extChartAt IQ q₀).left_inv hsrc]
    · rfl
  have hC_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C) := by
    intro p
    by_cases hp_in : p.2 ∈ Ioo a b
    · have hp_mem : p ∈ (univ : Set ℝ) ×ˢ Ioo a b := ⟨mem_univ _, hp_in⟩
      have hid : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ × ℝ ↦ q) :=
        contMDiff_fst.prodMk_space contMDiff_snd
      have harg : ContDiffOn ℝ ∞
          (fun q : ℝ × ℝ ↦ qChart IQ c q₀ q.2 + (κ q.1 * φ q.2) • v) (univ ×ˢ Ioo a b) :=
        (((contDiffOn_qChart IQ hc q₀).mono fun _ ht ↦ hchart _ (Ioo_subset_Icc_self ht)).comp
          contDiffOn_snd mapsTo_snd_prod).add
          (((hκ_smooth.comp contDiff_fst).mul (hφ.comp contDiff_snd)).smul
            contDiff_const).contDiffOn
      have hsymm_on : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞
          (fun q : ℝ × ℝ ↦ (extChartAt IQ q₀).symm (qChart IQ c q₀ q.2 + (κ q.1 * φ q.2) • v))
          (univ ×ˢ Ioo a b) :=
        (contMDiffOn_extChartAt_symm q₀).comp
          ((contMDiffOn_iff_contDiffOn.mpr harg).comp (hid.contMDiffOn (s := univ ×ˢ Ioo a b))
            fun _ hq ↦ hq)
          fun q hq ↦ hin_tgt q.1 q.2 (Ioo_subset_Icc_self hq.2)
      have hC_on : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C) (univ ×ˢ Ioo a b) :=
        hsymm_on.congr fun q hq ↦ by
          dsimp only [uncurry, C]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hq.2 h
      exact (hC_on p hp_mem).contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp_mem)
    · have hp_not : p.2 ∉ tsupport φ := fun hm ↦ hp_in (htsupp hm)
      have hp_mem : p ∈ (univ : Set ℝ) ×ˢ (tsupport φ)ᶜ := ⟨mem_univ _, hp_not⟩
      have hC_on : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C)
          ((univ : Set ℝ) ×ˢ (tsupport φ)ᶜ) :=
        (hc.comp contMDiff_snd).contMDiffOn.congr fun q hq ↦ hC_out q.2 hq.2 q.1
      exact (hC_on p hp_mem).contMDiffAt
        ((isOpen_univ.prod (isClosed_tsupport φ).isOpen_compl).mem_nhds hp_mem)
  have hC0 : ∀ t : ℝ, C 0 t = c t := fun t ↦ by
    dsimp only [C]
    split_ifs with ht
    · have hsrc : c t ∈ (extChartAt IQ q₀).source := by
        rw [extChartAt_source]; exact hchart t (Ioo_subset_Icc_self ht)
      rw [hκ0, zero_mul, zero_smul, add_zero, qChart_apply, (extChartAt IQ q₀).left_inv hsrc]
    · rfl
  refine ⟨C, (isFixedEndpointVariation_iff IQ c C).mpr ⟨hC_smooth, hC0,
      fun s ↦ hC_out 0 (fun hm ↦ by linarith [(htsupp hm).1]) s,
      fun s ↦ hC_out 1 (fun hm ↦ by linarith [(htsupp hm).2]) s⟩,
    hC_out, fun τ hτ ↦ ?_⟩
  by_cases hIoo : τ ∈ Ioo a b
  · have hfn : (fun s ↦ extChartAt IQ q₀ (C s τ)) =
        fun s ↦ qChart IQ c q₀ τ + (κ s * φ τ) • v := by
      ext s
      dsimp only [C]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hIoo h,
        (extChartAt IQ q₀).right_inv (hin_tgt s τ hτ)]
    rw [hfn]
    have hd : HasDerivAt (fun s : ℝ ↦ qChart IQ c q₀ τ + (κ s * φ τ) • v) ((1 * φ τ) • v) 0 := by
      simpa using ((hκ_deriv0.mul_const (φ τ)).smul_const v).const_add (qChart IQ c q₀ τ)
    simpa [one_mul] using hd.deriv
  · have hnot : τ ∉ tsupport φ := fun hm ↦ hIoo (htsupp hm)
    have hfn : (fun s ↦ extChartAt IQ q₀ (C s τ)) = fun _ ↦ extChartAt IQ q₀ (c τ) := by
      ext s; rw [hC_out τ hnot s]
    rw [hfn, deriv_const, image_eq_zero_of_notMem_tsupport hnot, zero_smul]

/-- **Equivalence of the Herglotz equations and stationarity of the contact action functional**
along any smooth curve `c : ℝ → Q`. -/
theorem isHerglotzSolution_iff_isCriticalContactAction {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) (z₀ : ℝ) :
    IsHerglotzSolution IQ L c (herglotzActionODE IQ L z₀ c) ↔
      IsCriticalContactAction IQ L z₀ c := by
  set ζ : ℝ → ℝ := herglotzActionODE IQ L z₀ c
  set σ : ℝ → ℝ := herglotzIntegratingFactor IQ L c ζ
  have hζ_smooth : ContDiffOn ℝ ∞ ζ (Ioo (-1) 2) :=
    contDiffOn_herglotzActionODE IQ hL hLip hc z₀
  have hsub_01_Ioo : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  constructor
  · intro hSol
    rw [isCriticalContactAction_iff]
    intro C hC
    obtain ⟨hC_smooth, hC0, hC_left, hC_right⟩ := (isFixedEndpointVariation_iff IQ c C).mp hC
    rw [deriv_contactActionFunctional_eq IQ hL hLip hc z₀ hC]
    have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ x : Icc (0 : ℝ) 1, c ⁻¹' (chartAt HQ (c x.1)).source :=
      fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, mem_chart_source HQ (c t)⟩
    obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (fun x : Icc (0 : ℝ) 1 ↦ (chartAt HQ (c x.1)).open_source.preimage hc.continuous) hcover
    obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt hδ_pos
    set m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / m
    have hpts_0 : pts 0 = 0 := by simp [pts]
    have hpts_m : pts m = 1 := div_self hm_pos.ne'
    have hgL_cont : ContinuousOn
        (fun τ ↦ σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0) (Icc 0 1) :=
      ((continuousOn_herglotzIntegratingFactor IQ hL hc hζ_smooth.continuousOn).mono
        hsub_01_Ioo).mul ((contDiff_deriv_lagrangian_along_variation IQ hL hC_smooth).continuous
          |>.comp_continuousOn (continuousOn_id.prodMk (hζ_smooth.continuousOn.mono hsub_01_Ioo)))
    have hpts_le : ∀ k : ℕ, pts k ≤ pts (k + 1) := fun k ↦
      div_le_div_of_nonneg_right (by norm_cast; omega) hm_pos.le
    have hpts_sub : ∀ k < m, Icc (pts k) (pts (k + 1)) ⊆ Icc (0 : ℝ) 1 := fun k hk _ hτ ↦
      ⟨(div_nonneg (Nat.cast_nonneg k) hm_pos.le).trans hτ.1,
        hτ.2.trans ((div_le_one hm_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))⟩
    have hsub_int : ∀ k < m,
        ∫ τ in pts k..pts (k + 1), σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 =
          σ (pts (k + 1)) * legendrePairing IQ L c ζ C (pts (k + 1)) -
            σ (pts k) * legendrePairing IQ L c ζ C (pts k) := fun k hk ↦ by
      obtain ⟨x₀, hx₀⟩ := hleb (pts k) (hpts_sub k hk ⟨le_rfl, hpts_le k⟩)
      have hchart_k : ∀ τ ∈ Icc (pts k) (pts (k + 1)), c τ ∈ (chartAt HQ (c x₀.1)).source :=
        fun τ hτ ↦ hx₀ <| by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
          have hstep : pts (k + 1) - pts k = 1 / (m : ℝ) := by dsimp [pts]; push_cast; ring
          exact (by linarith [hτ.2] : τ - pts k ≤ 1 / (m : ℝ)).trans_lt (by simpa [m] using hn_lt)
      have hibp := intervalIntegral_herglotz_variation_subinterval IQ hL hc hζ_smooth
        hC_smooth hC0 (hpts_le k) ((hpts_sub k hk).trans hsub_01_Ioo) hchart_k
      have hint0 : ∫ τ in pts k..pts (k + 1),
          σ τ * herglotzEulerLagrangeChart IQ L c ζ (c x₀.1) τ
            (deriv (fun s ↦ extChartAt IQ (c x₀.1) (C s τ)) 0) = 0 := by
        have hcongr : EqOn
            (fun τ ↦ σ τ * herglotzEulerLagrangeChart IQ L c ζ (c x₀.1) τ
              (deriv (fun s ↦ extChartAt IQ (c x₀.1) (C s τ)) 0))
            (fun _ ↦ (0 : ℝ)) (uIcc (pts k) (pts (k + 1))) := fun τ hτ ↦ by
          rw [uIcc_of_le (hpts_le k)] at hτ
          have hτ01 := hpts_sub k hk hτ
          have hζ_diff : DifferentiableAt ℝ ζ τ :=
            ((hζ_smooth τ (hsub_01_Ioo hτ01)).contDiffAt
              (isOpen_Ioo.mem_nhds (hsub_01_Ioo hτ01))).differentiableAt (by simp)
          have hEL0 : herglotzEulerLagrangeChart IQ L c ζ (c x₀.1) τ = 0 :=
            (herglotzEulerLagrangeChart_eq_zero_iff IQ hL hc hζ_diff (hchart_k τ hτ)).mpr
              ((isHerglotzSolution_iff_herglotzEulerLagrangeChart_self IQ L c ζ).mp hSol τ hτ01)
          change σ τ * (herglotzEulerLagrangeChart IQ L c ζ (c x₀.1) τ) _ = 0
          rw [hEL0, zero_apply, mul_zero]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hibp, hint0, sub_zero]
    have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := pts) (n := m)
      (f := fun τ ↦ σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0)
      (fun k hk ↦ (hgL_cont.mono (hpts_sub k hk)).intervalIntegrable_of_Icc (hpts_le k))
    rw [hpts_0, hpts_m] at hsum_adj
    change (σ 1)⁻¹ * ∫ τ in (0 : ℝ)..1, σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 = 0
    rw [← hsum_adj, Finset.sum_congr rfl fun k hk ↦ hsub_int k (Finset.mem_range.mp hk),
      Finset.sum_range_sub (fun k ↦ σ (pts k) * legendrePairing IQ L c ζ C (pts k)) m,
      hpts_m, hpts_0, legendrePairing_eq_zero_of_const IQ L c ζ hC_right,
      legendrePairing_eq_zero_of_const IQ L c ζ hC_left, mul_zero, mul_zero, sub_self, mul_zero]
  · intro hCrit
    rw [isHerglotzSolution_iff_herglotzEulerLagrangeChart_self]
    intro t₀ ht₀; ext v; rw [zero_apply]
    set q₀ : Q := c t₀
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp
      ((chartAt HQ q₀).open_source.preimage hc.continuous) t₀ (mem_chart_source HQ q₀)
    set a : ℝ := max 0 (t₀ - r / 2)
    set b : ℝ := min 1 (t₀ + r / 2)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [ht₀.1]))
      (lt_min (by linarith [ht₀.2]) (by linarith))
    have hchart_ab : ∀ τ ∈ Icc a b, c τ ∈ (chartAt HQ q₀).source := fun τ hτ ↦ by
      apply hr_ball; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1, le_max_right 0 (t₀ - r / 2)],
        by linarith [hτ.2, min_le_right 1 (t₀ + r / 2)]⟩
    have hab_01 : Icc a b ⊆ Icc (0 : ℝ) 1 := fun _ hτ ↦ ⟨ha0.trans hτ.1, hτ.2.trans hb1⟩
    have hg_cont : ContinuousOn
        (fun τ ↦ σ τ * herglotzEulerLagrangeChart IQ L c ζ q₀ τ v) (Icc a b) :=
      ((continuousOn_herglotzIntegratingFactor IQ hL hc hζ_smooth.continuousOn).mono
        (hab_01.trans hsub_01_Ioo)).mul
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn <|
          (contDiffOn_herglotzEulerLagrangeChart IQ hL hc hζ_smooth q₀).continuousOn.mono
            fun τ hτ ↦ ⟨hchart_ab τ hτ, hsub_01_Ioo (hab_01 hτ)⟩)
    have hzero_on := TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero
      hab hg_cont fun φ hφ hsupp htsupp ↦ by
        obtain ⟨C, hC_var, hC_out, hδq_ab⟩ := exists_chart_localized_variation IQ hc
          hchart_ab v hφ hsupp htsupp ha0 hb1
        obtain ⟨hC_smooth, hC0, _, _⟩ := (isFixedEndpointVariation_iff IQ c C).mp hC_var
        have hcrit_eq := (isCriticalContactAction_iff IQ L z₀ c).mp hCrit C hC_var
        rw [deriv_contactActionFunctional_eq IQ hL hLip hc z₀ hC_var] at hcrit_eq
        have hint_01_zero : ∫ τ in (0 : ℝ)..1,
            σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 = 0 :=
          (mul_eq_zero.mp hcrit_eq).resolve_left
            (inv_ne_zero (herglotzIntegratingFactor_pos IQ L c ζ 1).ne')
        have hderiv_out : ∀ τ ∉ tsupport φ,
            deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 = 0 := fun τ hτ ↦ by
          have hfn_const : (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) =
              fun _ ↦ L (tangentLift IQ c τ, ζ τ) := by
            ext s
            have hev : C s =ᶠ[𝓝 τ] c := by
              filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hτ]
                with t ht using hC_out t ht s
            rw [tangentLift_eq_of_eventuallyEq IQ hev]
          rw [hfn_const, deriv_const]
        have hgL_cont : ContinuousOn
            (fun τ ↦ σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0) (Icc 0 1) :=
          ((continuousOn_herglotzIntegratingFactor IQ hL hc hζ_smooth.continuousOn).mono
            hsub_01_Ioo).mul ((contDiff_deriv_lagrangian_along_variation IQ hL hC_smooth).continuous
              |>.comp_continuousOn
              (continuousOn_id.prodMk (hζ_smooth.continuousOn.mono hsub_01_Ioo)))
        have hint_0a : ∫ τ in (0 : ℝ)..a,
            σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ by
            rw [uIcc_of_le ha0] at hτ
            simp [hderiv_out τ fun hm ↦ by linarith [(htsupp hm).1, hτ.2]],
            intervalIntegral.integral_zero]
        have hint_b1 : ∫ τ in b..(1 : ℝ),
            σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ by
            rw [uIcc_of_le hb1] at hτ
            simp [hderiv_out τ fun hm ↦ by linarith [(htsupp hm).2, hτ.1]],
            intervalIntegral.integral_zero]
        have h0b_sub : Icc (0 : ℝ) b ⊆ Icc 0 1 := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hb1⟩
        have hb1_sub : Icc b (1 : ℝ) ⊆ Icc 0 1 := fun _ hτ ↦ ⟨(ha0.trans hab.le).trans hτ.1, hτ.2⟩
        have h0a_sub : Icc (0 : ℝ) a ⊆ Icc 0 1 :=
          fun _ hτ ↦ ⟨hτ.1, hτ.2.trans (hab.le.trans hb1)⟩
        have hadj1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hgL_cont.mono h0a_sub).intervalIntegrable_of_Icc ha0)
          ((hgL_cont.mono hab_01).intervalIntegrable_of_Icc hab.le)
        have hadj2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hgL_cont.mono h0b_sub).intervalIntegrable_of_Icc (ha0.trans hab.le))
          ((hgL_cont.mono hb1_sub).intervalIntegrable_of_Icc hb1)
        have hint_ab_zero : ∫ τ in a..b,
            σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 = 0 := by
          linarith [hint_01_zero, hadj1, hadj2, hint_0a, hint_b1]
        have hibp := intervalIntegral_herglotz_variation_subinterval IQ hL hc hζ_smooth
          hC_smooth hC0 hab.le (hab_01.trans hsub_01_Ioo) hchart_ab
        have hleg_a : legendrePairing IQ L c ζ C a = 0 :=
          legendrePairing_eq_zero_of_const IQ L c ζ
            (hC_out a fun hm ↦ lt_irrefl a (htsupp hm).1)
        have hleg_b : legendrePairing IQ L c ζ C b = 0 :=
          legendrePairing_eq_zero_of_const IQ L c ζ
            (hC_out b fun hm ↦ lt_irrefl b (htsupp hm).2)
        have hibp_zero : ∫ τ in a..b, σ τ * herglotzEulerLagrangeChart IQ L c ζ q₀ τ
            (deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0) = 0 := by
          change ∫ τ in a..b, σ τ * deriv (fun s ↦ L (tangentLift IQ (C s) τ, ζ τ)) 0 = _ at hibp
          rw [hint_ab_zero, hleg_a, hleg_b, mul_zero, mul_zero, sub_self, zero_sub] at hibp
          linarith
        refine (intervalIntegral.integral_congr ?_).trans hibp_zero
        intro τ hτ
        rw [uIcc_of_le hab.le] at hτ
        change (σ τ * herglotzEulerLagrangeChart IQ L c ζ q₀ τ v) * φ τ =
          σ τ * herglotzEulerLagrangeChart IQ L c ζ q₀ τ
            (deriv (fun s ↦ extChartAt IQ q₀ (C s τ)) 0)
        rw [hδq_ab τ hτ, map_smul, smul_eq_mul]; ring
    exact (mul_eq_zero.mp (hzero_on t₀ ⟨max_le ht₀.1 (by linarith),
      le_min ht₀.2 (by linarith)⟩)).resolve_left
      (herglotzIntegratingFactor_pos IQ L c ζ t₀).ne'

/-- **The Herglotz variational principle, implicit version.** On a smooth boundaryless manifold
`Q`, a fixed-endpoint curve `c ∈ Ω(q₀, q₁)` solves the Herglotz equations with action
`𝒵_{z₀}(c)` if and only if `c` is a critical point of `contactActionFunctional`. -/
theorem herglotz_principle_implicit {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {q₀ q₁ : Q} (c : FixedEndpointCurve IQ q₀ q₁) (z₀ : ℝ) :
    IsHerglotzSolution IQ L c.1 (herglotzActionODE IQ L z₀ c.1) ↔
      IsCriticalContactAction IQ L z₀ c.1 :=
  isHerglotzSolution_iff_isCriticalContactAction IQ hL hLip c.1.contMDiff z₀

end ImplicitHerglotzTheorem

/-! ### 3. Riccati Blow-Up Counterexample and Non-Vacuity Witness on the Circle -/

section CircleCounterexampleAndWitness

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- **Finite-time Riccati blow-up counterexample without action Lipschitz control.** On the
compact, connected, second-countable smooth manifold `Q = AddCircle (2 * Real.pi)`, the smooth
Lagrangian `L(p, z) := z ^ 2` and constant smooth curve `c(t) := 0` with `z₀ := 2` admit no
continuous solution `ζ : ℝ → ℝ` on `[0, 1]` to the Herglotz Cauchy problem `ζ'(t) = L(c, ċ, ζ)`,
`ζ(0) = 2`. -/
theorem riccati_blowup_counterexample :
    ∃ (L : TangentBundle 𝓘(ℝ, ℝ) (AddCircle (2 * Real.pi)) × ℝ → ℝ)
      (c : FixedEndpointCurve 𝓘(ℝ, ℝ) (0 : AddCircle (2 * Real.pi)) 0),
      CompactSpace (AddCircle (2 * Real.pi)) ∧
      ConnectedSpace (AddCircle (2 * Real.pi)) ∧
      ContMDiff (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L ∧
      ¬ ∃ ζ : ℝ → ℝ, ContinuousOn ζ (Icc 0 1) ∧ ζ 0 = 2 ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt ζ (L (tangentLift 𝓘(ℝ, ℝ) c.1 t, ζ t)) (Icc 0 1) t := by
  let L : TangentBundle 𝓘(ℝ, ℝ) (AddCircle (2 * Real.pi)) × ℝ → ℝ := fun p ↦ p.2 ^ 2
  let c : FixedEndpointCurve 𝓘(ℝ, ℝ) (0 : AddCircle (2 * Real.pi)) 0 :=
    ⟨⟨fun _ ↦ 0, contMDiff_const⟩, ⟨rfl, rfl⟩⟩
  have hL_smooth : ContMDiff (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L :=
    (contMDiff_iff_contDiff.mpr (contDiff_id.pow 2)).comp contMDiff_snd
  refine ⟨L, c, inferInstance, inferInstance, hL_smooth, ?_⟩
  rintro ⟨ζ, hζ_cont, hζ0, hζ_deriv⟩
  have hge2 : ∀ t ∈ Icc (0 : ℝ) 1, 2 ≤ ζ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hζ0.ge
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope ζ (fun s ↦ (ζ s) ^ 2) ht_pos
        (hζ_cont.mono fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩)
        (fun s hs ↦ (hζ_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
      have hnonneg : 0 ≤ (ζ t - ζ 0) / (t - 0) := hξ ▸ sq_nonneg (ζ ξ)
      have hsub_nonneg : 0 ≤ ζ t - ζ 0 :=
        ((div_nonneg_iff.mp hnonneg).resolve_right fun h ↦ by linarith [h.2]).1
      linarith [hζ0]
  have hζ_ne : ∀ t ∈ Icc (0 : ℝ) 1, ζ t ≠ 0 := fun t ht ↦ by linarith [hge2 t ht]
  let f : ℝ → ℝ := fun s ↦ (ζ s)⁻¹ + s
  have hf_cont : ContinuousOn f (Icc 0 1) := (hζ_cont.inv₀ hζ_ne).add continuousOn_id
  have hf_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 s := fun s hs ↦ by
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    have hdζ : HasDerivAt ζ ((ζ s) ^ 2) s :=
      (hζ_deriv s hs_Icc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hsq_ne : (ζ s) ^ 2 ≠ 0 := pow_ne_zero 2 (hζ_ne s hs_Icc)
    have h1 : HasDerivAt (fun x ↦ (ζ x)⁻¹) (-1) s :=
      (hdζ.inv (hζ_ne s hs_Icc)).congr_deriv (by rw [neg_div, div_self hsq_ne])
    exact (h1.add (hasDerivAt_id s)).congr_deriv (by ring)
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) zero_lt_one hf_cont hf_deriv
  have hf10 : f 1 = f 0 := by
    have h0 : (f 1 - f 0) / (1 - 0) = 0 := hξ.symm
    linarith
  have hinv_neg : (ζ 1)⁻¹ = -1 / 2 := by
    have h1 : (ζ 1)⁻¹ + 1 = (2 : ℝ)⁻¹ + 0 := by simpa [f, hζ0] using hf10
    linarith
  have hinv_pos : 0 < (ζ 1)⁻¹ := inv_pos.mpr (by linarith [hge2 1 ⟨zero_le_one, le_rfl⟩])
  linarith

private def circleTangentVal {p : ℝ} [Fact (0 < p)]
    (v : TangentBundle 𝓘(ℝ, ℝ) (AddCircle p)) : ℝ := v.snd

private lemma addCircle_tangentCoordChange_eq_id {p : ℝ} [Fact (0 < p)] {x y : AddCircle p}
    (hx : x ∈ (chartAt ℝ y).source) :
    tangentCoordChange 𝓘(ℝ, ℝ) x y x = ContinuousLinearMap.id ℝ ℝ := by
  let cx := chartAt ℝ x
  let cy := chartAt ℝ y
  obtain ⟨k, hk⟩ := AddCircle.exists_eventuallyEq_add_zsmul
    (fun z hz ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ x) hz)
    (fun z hz ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ y) hz)
    (mem_chart_source ℝ x) hx
  set u₀ : ℝ := cx x
  have hu₀ : u₀ ∈ cx.target := cx.map_source (mem_chart_source ℝ x)
  have htend : Tendsto cx.symm (𝓝 u₀) (𝓝 x) :=
    (cx.left_inv (mem_chart_source ℝ x)) ▸
      cx.continuousOn_symm.continuousAt (cx.open_target.mem_nhds hu₀)
  have hev_u : (cy ∘ cx.symm) =ᶠ[𝓝 u₀] fun u : ℝ ↦ u + k • p := by
    filter_upwards [htend.eventually hk, cx.open_target.mem_nhds hu₀] with u hu hut
    dsimp only [Function.comp_apply, cy, cx]
    rw [hu, cx.right_inv hut]
  rw [tangentCoordChange_def, (𝓘(ℝ, ℝ)).range_eq_univ, fderivWithin_univ]
  exact (((hasFDerivAt_id u₀).add_const (k • p)).congr_of_eventuallyEq hev_u).fderiv

private lemma addCircle_contMDiff_snd {p : ℝ} [Fact (0 < p)] :
    ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞ (circleTangentVal (p := p)) := by
  intro v₀
  let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) v₀.proj
  have he_mem : v₀ ∈ e.source :=
    e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' v₀.proj)
  have he_snd : ContMDiffOn 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞ (fun v ↦ (e v).2) e.source :=
    contMDiff_snd.comp_contMDiffOn e.contMDiffOn
  have heq : EqOn (circleTangentVal (p := p)) (fun v ↦ (e v).2) e.source := fun v hv ↦ by
    have hbase : v.proj ∈ (chartAt ℝ v₀.proj).source := by
      rw [e.mem_source] at hv; simpa [e, TangentBundle.trivializationAt_baseSet] using hv
    have h1 : (e v).2 = tangentCoordChange 𝓘(ℝ, ℝ) v.proj v₀.proj v.proj v.snd := by
      simp [e, TangentBundle.trivializationAt_apply]
    dsimp only [circleTangentVal]
    exact (h1.trans (by rw [addCircle_tangentCoordChange_eq_id hbase]; rfl)).symm
  exact ((he_snd.congr heq) v₀ he_mem).contMDiffAt (e.open_source.mem_nhds he_mem)

private lemma addCircle_symmL_eq_self {p : ℝ} [Fact (0 < p)] {x₀ y : AddCircle p}
    (hy : y ∈ (chartAt ℝ x₀).source) (u : ℝ) :
    circleTangentVal (TotalSpace.mk' ℝ y
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x₀).symmL ℝ y u)) = u := by
  let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x₀
  have hbase : y ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hy
  let uy : TangentSpace 𝓘(ℝ, ℝ) y := u
  have he_uy : e.continuousLinearMapAt ℝ y uy = u := by
    rw [e.continuousLinearMapAt_apply_of_mem (R := ℝ) hbase]
    have h1 : (e (TotalSpace.mk' ℝ y uy)).2 = tangentCoordChange 𝓘(ℝ, ℝ) y x₀ y uy := by
      simp [e, TangentBundle.trivializationAt_apply]
    exact h1.trans (by rw [addCircle_tangentCoordChange_eq_id hy]; rfl)
  have hsymm : e.symmL ℝ y u = uy := by rw [← he_uy, e.symmL_continuousLinearMapAt hbase]
  rw [hsymm]; rfl

/-- **Non-vacuity witness on `AddCircle (2 * Real.pi)`.** Exhibits a smooth damped Lagrangian
`L(v, z) = (1/2) v_snd² - z` and a non-constant smooth trajectory `c(t) = ↑(1 - exp(-t))` on
`AddCircle (2 * Real.pi)` jointly satisfying `ContMDiff`, `LocallyUniformlyLipschitzInAction`,
`c 0 ≠ c 1`, non-vanishing action coupling `partialZ ≠ 0`, `IsHerglotzSolution`, and
`IsCriticalContactAction`. -/
theorem exists_addCircle_herglotz_witness :
    ∃ (q₀ q₁ : AddCircle (2 * Real.pi))
      (L : TangentBundle 𝓘(ℝ, ℝ) (AddCircle (2 * Real.pi)) × ℝ → ℝ)
      (c : FixedEndpointCurve 𝓘(ℝ, ℝ) q₀ q₁) (z₀ : ℝ),
      q₀ ≠ q₁ ∧
      ContMDiff (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L ∧
      LocallyUniformlyLipschitzInAction 𝓘(ℝ, ℝ) L ∧
      (∀ p z, partialZ 𝓘(ℝ, ℝ) L p z = -1) ∧
      IsHerglotzSolution 𝓘(ℝ, ℝ) L c.1 (herglotzActionODE 𝓘(ℝ, ℝ) L z₀ c.1) ∧
      IsCriticalContactAction 𝓘(ℝ, ℝ) L z₀ c.1 := by
  let f : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hf_smooth : ContDiff ℝ ∞ f := contDiff_const.sub contDiff_neg.exp
  let c_fun : ℝ → AddCircle (2 * Real.pi) := fun t ↦ (f t : AddCircle (2 * Real.pi))
  have hc_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c_fun :=
    (AddCircle.contMDiff_coe (2 * Real.pi) ∞).comp (contMDiff_iff_contDiff.mpr hf_smooth)
  let q₀ : AddCircle (2 * Real.pi) := c_fun 0
  let q₁ : AddCircle (2 * Real.pi) := c_fun 1
  let c : FixedEndpointCurve 𝓘(ℝ, ℝ) q₀ q₁ := ⟨⟨c_fun, hc_smooth⟩, ⟨rfl, rfl⟩⟩
  let L : TangentBundle 𝓘(ℝ, ℝ) (AddCircle (2 * Real.pi)) × ℝ → ℝ :=
    fun pz ↦ (1 / 2 : ℝ) * (circleTangentVal pz.1) ^ 2 - pz.2
  have hq_ne : q₀ ≠ q₁ := by
    have hq₀_eq : q₀ = 0 := by simp [q₀, c_fun, f]
    rw [hq₀_eq]; intro h_eq
    have hf1_pos : 0 < f 1 := by
      dsimp [f]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
    have hf1_lt : f 1 < 2 * Real.pi := by
      dsimp [f]; linarith [Real.exp_pos (-1), Real.two_le_pi]
    have hzero := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (p := 2 * Real.pi) ⟨hf1_pos.le, hf1_lt⟩).mp h_eq.symm
    linarith
  have hL_smooth : ContMDiff (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L :=
    ((contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_id.pow 2))).comp
      (addCircle_contMDiff_snd.comp contMDiff_fst)).sub contMDiff_snd
  have hLip : LocallyUniformlyLipschitzInAction 𝓘(ℝ, ℝ) L := by
    rw [locallyUniformlyLipschitzInAction_iff]
    refine fun _ _ ↦ ⟨1, fun p _ z₁ z₂ ↦ ?_⟩
    dsimp [L]; rw [one_mul]
    have hsub : (1 / 2 : ℝ) * circleTangentVal p ^ 2 - z₁ -
        ((1 / 2 : ℝ) * circleTangentVal p ^ 2 - z₂) = -(z₁ - z₂) := by ring
    rw [hsub, abs_neg]
  have hpZ : ∀ p z, partialZ 𝓘(ℝ, ℝ) L p z = -1 := fun p z ↦ by
    rw [partialZ_apply]
    have hd : HasDerivAt (fun z' : ℝ ↦ (1 / 2 : ℝ) * circleTangentVal p ^ 2 - z') (0 - 1) z :=
      (hasDerivAt_const z ((1 / 2 : ℝ) * circleTangentVal p ^ 2)).sub (hasDerivAt_id z)
    exact (hd.congr_deriv (by ring)).deriv
  have hchartL_eq : ∀ (x₀ : AddCircle (2 * Real.pi)) (q : ℝ),
      q ∈ (extChartAt 𝓘(ℝ, ℝ) x₀).target → ∀ (u z : ℝ),
        chartL 𝓘(ℝ, ℝ) L x₀ q u z = (1 / 2 : ℝ) * u ^ 2 - z := fun x₀ q hq u z ↦ by
    have hy : (extChartAt 𝓘(ℝ, ℝ) x₀).symm q ∈ (chartAt ℝ x₀).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, ℝ))]; exact (extChartAt 𝓘(ℝ, ℝ) x₀).map_target hq
    rw [chartL_apply, chartLift_def]; dsimp only [L]
    rw [addCircle_symmL_eq_self hy u]
  have hvel : ∀ s : ℝ, circleTangentVal (tangentLift 𝓘(ℝ, ℝ) c_fun s) = Real.exp (-s) := fun s ↦ by
    have hdf : HasDerivAt f (Real.exp (-s)) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_id s).neg).exp)).congr_deriv
        (by dsimp; ring)
    have hhmfd := AddCircle.hasMFDerivAt_add_coe_comp (p := 2 * Real.pi) hdf 0
    have hfun : (fun t ↦ (0 : AddCircle (2 * Real.pi)) + (f t : AddCircle (2 * Real.pi))) =
        c_fun := by ext t; simp [c_fun]
    rw [hfun] at hhmfd
    rw [tangentLift_def]
    change (mfderiv 𝓘(ℝ) 𝓘(ℝ) c_fun s (1 : ℝ) : ℝ) = Real.exp (-s)
    rw [hhmfd.mfderiv]
    exact one_mul (Real.exp (-s))
  have hSol : IsHerglotzSolution 𝓘(ℝ, ℝ) L c.1 (herglotzActionODE 𝓘(ℝ, ℝ) L 0 c.1) := by
    rw [isHerglotzSolution_iff]
    intro t _
    set ζ := herglotzActionODE 𝓘(ℝ, ℝ) L 0 c.1
    set x₀ : AddCircle (2 * Real.pi) := c.1 t
    have hpQ0 : partialQ 𝓘(ℝ, ℝ) L x₀ (qChart 𝓘(ℝ, ℝ) c.1 x₀ t) (vChart 𝓘(ℝ, ℝ) c.1 x₀ t) (ζ t) =
        0 := by
      rw [partialQ_apply]
      have hq_tgt : qChart 𝓘(ℝ, ℝ) c.1 x₀ t ∈ (extChartAt 𝓘(ℝ, ℝ) x₀).target := by
        rw [qChart_apply]; exact mem_extChartAt_target x₀
      have hev : (fun q' ↦ chartL 𝓘(ℝ, ℝ) L x₀ q' (vChart 𝓘(ℝ, ℝ) c.1 x₀ t) (ζ t)) =ᶠ[
          𝓝 (qChart 𝓘(ℝ, ℝ) c.1 x₀ t)]
          fun _ ↦ (1 / 2 : ℝ) * (vChart 𝓘(ℝ, ℝ) c.1 x₀ t) ^ 2 - ζ t := by
        filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hq_tgt] with q' hq'
        exact hchartL_eq x₀ q' hq' _ _
      exact ((hasFDerivAt_const _ _).congr_of_eventuallyEq hev).fderiv
    have hpV_at : ∀ s : ℝ, c.1 s ∈ (chartAt ℝ x₀).source →
        partialV 𝓘(ℝ, ℝ) L x₀ (qChart 𝓘(ℝ, ℝ) c.1 x₀ s) (vChart 𝓘(ℝ, ℝ) c.1 x₀ s) (ζ s) =
          Real.exp (-s) • ContinuousLinearMap.id ℝ ℝ := fun s hs ↦ by
      have hq_tgt : qChart 𝓘(ℝ, ℝ) c.1 x₀ s ∈ (extChartAt 𝓘(ℝ, ℝ) x₀).target := by
        rw [qChart_apply]; exact (extChartAt 𝓘(ℝ, ℝ) x₀).map_source (by rwa [extChartAt_source])
      have hv_eq : vChart 𝓘(ℝ, ℝ) c.1 x₀ s = Real.exp (-s) := by
        rw [vChart_apply]
        have h1 : (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x₀ (tangentLift 𝓘(ℝ, ℝ) c.1 s)).2 =
            tangentCoordChange 𝓘(ℝ, ℝ) (c.1 s) x₀ (c.1 s) (tangentLift 𝓘(ℝ, ℝ) c.1 s).snd := by
          simp [TangentBundle.trivializationAt_apply]
        rw [h1, addCircle_tangentCoordChange_eq_id hs]; exact hvel s
      rw [partialV_apply, hv_eq]
      have hfn : (fun v' : ℝ ↦ chartL 𝓘(ℝ, ℝ) L x₀ (qChart 𝓘(ℝ, ℝ) c.1 x₀ s) v' (ζ s)) =
          fun v' : ℝ ↦ (1 / 2 : ℝ) * v' ^ 2 - ζ s := by
        ext v'; exact hchartL_eq x₀ _ hq_tgt v' (ζ s)
      rw [hfn]
      have hd : HasDerivAt (fun v' : ℝ ↦ (1 / 2 : ℝ) * v' ^ 2 - ζ s) (Real.exp (-s))
          (Real.exp (-s)) :=
        (((hasDerivAt_pow 2 (Real.exp (-s))).const_mul (1 / 2 : ℝ)).sub_const (ζ s)).congr_deriv
          (by ring)
      ext; rw [hd.hasFDerivAt.fderiv]
      simp [mul_comm]
    have hev_pV : (fun s ↦ partialV 𝓘(ℝ, ℝ) L x₀ (qChart 𝓘(ℝ, ℝ) c.1 x₀ s)
        (vChart 𝓘(ℝ, ℝ) c.1 x₀ s) (ζ s)) =ᶠ[𝓝 t]
        fun s ↦ Real.exp (-s) • ContinuousLinearMap.id ℝ ℝ := by
      filter_upwards [((chartAt ℝ x₀).open_source.preimage hc_smooth.continuous).mem_nhds
        (mem_chart_source ℝ x₀)] with s hs using hpV_at s hs
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • ContinuousLinearMap.id ℝ ℝ)
        ((-Real.exp (-t)) • ContinuousLinearMap.id ℝ ℝ) t :=
      (by simpa using ((hasDerivAt_id t).neg).exp :
        HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t).smul_const
        (ContinuousLinearMap.id ℝ ℝ)
    rw [(hd_exp.congr_of_eventuallyEq hev_pV).deriv, hpQ0, sub_zero, hpZ,
      hpV_at t (mem_chart_source ℝ x₀), smul_smul, neg_one_mul]
  exact ⟨q₀, q₁, L, c, 0, hq_ne, hL_smooth, hLip, hpZ, hSol,
    (herglotz_principle_implicit 𝓘(ℝ, ℝ) hL_smooth hLip c 0).mp hSol⟩

end CircleCounterexampleAndWitness

end Papers.arxiv_2211_17058
