module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Carlier, Florent Renac, "Invariant
   domain preserving high-order spectral discontinuous approximations of hyperbolic systems",
   arXiv:2203.05452, https://arxiv.org/abs/2203.05452. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyFlux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Module

/-!
# Entropy Pairs, Convex Invariant Domains, and Approximate Riemann Solvers

Formalization of Sections 1, 2, and 3.2 (Rusanov flux and approximate Riemann solver) of
Valentin Carlier and Florent Renac, *Invariant domain preserving high-order spectral discontinuous
approximations of hyperbolic systems* (`arXiv:2203.05452`).

## Main declarations

- **Section 1**: `IsEntropyFluxPairOn`, `IsClassicalConservationSolutionOn`,
  `classical_entropy_balance_at`, `IsClassicalConservationSolutionOn.entropy_eq_zero`,
  `IsClassicalConservationSolutionOn.entropy_nonpos`, `SatisfiesDistributionalEntropyIneq`,
  `satisfiesDistributionalEntropyIneq_of_pointwise_nonpos`,
  `IsClassicalConservationSolutionOn.satisfiesDistributionalEntropyIneq`.
- **Section 2.1**: `maxWaveSpeedBounds`, `riemannFanAvg`,
  `slab_integral_eq_riemannFanAvg_of_fan_integral`, `slab_integral_eq_riemannFanAvg`,
  `IsInvariantDomain`, `IsInvariantDomain.inter`, `IsInvariantDomain.mono_waveSpeed`.
- **Section 2.2**: `IsConsistentTwoPointFlux`, `IsConservativeTwoPointFlux`, `IsIDPTwoPointFlux`,
  `SatisfiesLeftInterfaceIDP`, `SatisfiesRightInterfaceIDP`, `SatisfiesInterfaceIDP`,
  `two_flux_interface_update_mem`, `SatisfiesInterfaceIDP.isIDPTwoPointFlux`,
  `IsApproxRiemannSolver`, `IsApproxRiemannSolver.integral_fan_eq`, `arsFlux`, `arsFlux_eq_right`,
  `arsFlux_of_waveSpeed_eq_zero`, `IsIDPARS`, `IsIDPARS.full_fan_avg_mem`,
  `isIDPARS_iff_interface_mem`, `arsFlux_two_solver_mem`, `IsIDPARS.isIDPTwoPointFlux_arsFlux`.
- **Section 3.2**: `rusanovDirFlux`, `isConsistentTwoPointFlux_rusanovDirFlux`,
  `isConservativeTwoPointFlux_rusanovDirFlux`, `norm_rusanovDirFlux_sub_le`,
  `IsInvariantDomain.rusanov_left_interface_mem`, `IsInvariantDomain.rusanov_right_interface_mem`,
  `IsInvariantDomain.satisfiesInterfaceIDP_rusanovDirFlux`,
  `IsInvariantDomain.isIDPTwoPointFlux_rusanovDirFlux`, `mixed_flux_rusanov_update_mem`,
  `IsIDPARS.arsFlux_sub_rusanovDirFlux_update_mem`, `rusanovARS`,
  `isApproxRiemannSolver_rusanovARS`, `arsFlux_rusanovARS`, `IsInvariantDomain.isIDPARS_rusanovARS`.
- **Witnesses**: `isEntropyFluxPairOn_linearTransport_half_norm_sq`,
  `not_isEntropyFluxPairOn_neg_half_norm_sq`, `isClassicalConservationSolutionOn_const`,
  `not_isClassicalConservationSolutionOn_time_drift`, `isInvariantDomain_linearTransport`,
  `isInvariantDomain_linearTransport_Icc`, `isInvariantDomain_burgers_Icc`,
  `isInvariantDomain_burgers_Icc_zero`, `isIDPTwoPointFlux_burgers_rusanov`,
  `isConsistent_and_conservative_central_advection`, `not_isIDPTwoPointFlux_central_advection`,
  `not_isInvariantDomain_advection_zero_speed`, `exists_approxRiemannSolver_not_isIDPARS`.

## Source correspondence

- `main.tex`: Sections 1 (`\label{eqn:HCL}`,
  `\label{eqn:entropflux}`, `\label{eqn:entropicsol}`), 2.1 (`\label{eqn:RP}`,
  `\label{eqn:maxwavespeed}`, `\label{eqn:Riemavg}`), 2.2 (`\label{eq:conserv_consist_flux}`,
  `\label{def:invdom2ptflx}`, `\label{eqn:consistRiemsolver}`, `\label{eqn:approxRiemFlux-a}`,
  `\label{eqn:approxRiemFlux-b}`, `\label{def:IDP_ARS}`, `\label{lem:interfIRP}`,
  `\label{lem:stabriemannflux}`), and 3.2 (`\label{eq:Rusanov_flux}`, `\label{eq:def_alpha_k}`).

## Formalization notes

- Benign notation slips in `main.tex`: Eqs. (2.3) (`\label{eqn:Riemavg}`)
  and (2.5) (`\label{eqn:consistRiemsolver}`) write $\Delta t$ on the RHS for $\tau = \Delta t / h$
  (cf. line 224), and line 324 writes $h_{\mathcal{W}^b}(\mathbf{u}, \mathbf{u}_R, \mathbf{n})$ for
  $h_{\mathcal{W}^b}(\mathbf{u}_L, \mathbf{u}, \mathbf{n})$.
-/

@[expose] public section

open Set MeasureTheory NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2203_05452

namespace NumericalAnalysis

/-! ### Section 1: Classical & Weak Conservation Laws and Entropy Pairs -/

section DistributionalEntropyDef
variable {E : Type*} {d : ℕ}

/-- Distributional entropy inequality $\partial_t \eta(u) + \nabla \cdot q(u) \le 0$ on
$D \times (0, \infty)$ against nonnegative $C^1$ compactly supported space-time test functions. -/
def SatisfiesDistributionalEntropyIneq (D : Set (EuclideanSpace ℝ (Fin d)))
    (η : E → ℝ) (q : Fin d → E → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → E) : Prop :=
  LocallyIntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ η (u p.1 p.2))
      (D ×ˢ Ioi (0 : ℝ)) volume ∧
    (∀ i : Fin d, LocallyIntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ q i (u p.1 p.2))
      (D ×ˢ Ioi (0 : ℝ)) volume) ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioi (0 : ℝ) → (∀ p, 0 ≤ φ p) →
      -(∫ p in D ×ˢ Ioi (0 : ℝ),
        (η (u p.1 p.2) * deriv (fun s ↦ φ (p.1, s)) p.2 + ∑ i : Fin d,
          q i (u p.1 p.2) * fderiv ℝ (fun y ↦ φ (y, p.2)) p.1 (EuclideanSpace.single i 1))) ≤ 0

@[simp, grind =]
theorem satisfiesDistributionalEntropyIneq_iff (D : Set (EuclideanSpace ℝ (Fin d)))
    (η : E → ℝ) (q : Fin d → E → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → E) :
    SatisfiesDistributionalEntropyIneq D η q u ↔
      LocallyIntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ η (u p.1 p.2))
          (D ×ˢ Ioi (0 : ℝ)) volume ∧
        (∀ i : Fin d, LocallyIntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ q i (u p.1 p.2))
          (D ×ˢ Ioi (0 : ℝ)) volume) ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ D ×ˢ Ioi (0 : ℝ) → (∀ p, 0 ≤ φ p) →
          -(∫ p in D ×ˢ Ioi (0 : ℝ), (η (u p.1 p.2) * deriv (fun s ↦ φ (p.1, s)) p.2 +
            ∑ i : Fin d, q i (u p.1 p.2) *
              fderiv ℝ (fun y ↦ φ (y, p.2)) p.1 (EuclideanSpace.single i 1))) ≤ 0 := Iff.rfl
end DistributionalEntropyDef

section SpaceTimeIBPHelpers
private lemma deriv_snd_eq_fderiv {d : ℕ} {G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hG : DifferentiableAt ℝ G p) :
    deriv (fun s ↦ G (p.1, s)) p.2 = fderiv ℝ G p (0, 1) :=
  (hG.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

private lemma fderiv_fst_single_eq_fderiv {d : ℕ} {G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hG : DifferentiableAt ℝ G p) (i : Fin d) :
    fderiv ℝ (fun y ↦ G (y, p.2)) p.1 (EuclideanSpace.single i 1) =
      fderiv ℝ G p (EuclideanSpace.single i 1, 0) := by
  have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) p.1 :=
    (hasFDerivAt_id p.1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  change fderiv ℝ (G ∘ fun y ↦ (y, p.2)) p.1 (EuclideanSpace.single i 1) = _
  rw [(hG.hasFDerivAt.comp p.1 (hid.prodMk (hasFDerivAt_const p.2 p.1))).fderiv]; rfl
private lemma continuous_mul_of_tsupport_subset {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {g ψ : X → ℝ} (hg : ContinuousOn g U) (hψ : Continuous ψ)
    (hts : tsupport ψ ⊆ U) : Continuous (fun x ↦ g x * ψ x) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ U
  · exact (hg.continuousAt (hU.mem_nhds hx)).mul hψ.continuousAt
  · refine (continuous_const : Continuous fun _ : X ↦ (0 : ℝ)).continuousAt.congr ?_
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds fun hm ↦ hx (hts hm)] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
private lemma integral_ibp_dir {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hU : IsOpen U) {G φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G U) (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (hts : tsupport φ ⊆ U) (v : EuclideanSpace ℝ (Fin d) × ℝ) :
    IntegrableOn (fun p ↦ G p * fderiv ℝ φ p v) U volume ∧
      IntegrableOn (fun p ↦ fderiv ℝ G p v * φ p) U volume ∧
      (∫ p in U, G p * fderiv ℝ φ p v) = -(∫ p in U, fderiv ℝ G p v * φ p) := by
  have : (volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hprod_cd : ContDiff ℝ 1 (fun p ↦ G p * φ p) := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ U
    · exact (hG.contDiffAt (hU.mem_nhds hx)).mul hφ.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm ↦ hx (hts hm)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  have hzero : ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, fderiv ℝ (fun z ↦ G z * φ z) p v = 0 :=
    MeasureTheory.integral_fderiv_eq_zero_of_hasCompactSupport hprod_cd hsupp.mul_left v
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
    have hp_ts : p ∉ tsupport (fun z ↦ G z * φ z) :=
      fun hm ↦ hp (hts (tsupport_mul_subset_right hm))
    simp [MeasureTheory.fderiv_eq_zero_of_notMem_tsupport hp_ts]] at hzero
  have hpt : ∀ p ∈ U, fderiv ℝ (fun z ↦ G z * φ z) p v =
      fderiv ℝ G p v * φ p + G p * fderiv ℝ φ p v := fun p hp ↦ by
    have hdG := (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
    have hmul : HasFDerivAt (fun z ↦ G z * φ z) (G p • fderiv ℝ φ p + φ p • fderiv ℝ G p) p :=
      (hdG.hasFDerivAt.mul (hφ.differentiable one_ne_zero p).hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hmul.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hc_on : ContinuousOn (fun p ↦ fderiv ℝ G p v) U :=
    ((hG.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).clm_apply
      (continuousOn_const (c := v))).congr fun p hp ↦ by
      dsimp only; rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hp)
        ((hG.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero)]
  have hint_dG : IntegrableOn (fun p ↦ fderiv ℝ G p v * φ p) U volume :=
    ((continuous_mul_of_tsupport_subset hU hc_on hφ.continuous hts).integrable_of_hasCompactSupport
      hsupp.mul_left).integrableOn
  have hdφ_ts : tsupport (fun p ↦ fderiv ℝ φ p v) ⊆ tsupport φ :=
    closure_minimal (fun p hp ↦ Classical.byContradiction fun hnp ↦
      hp (by simp [MeasureTheory.fderiv_eq_zero_of_notMem_tsupport hnp])) (isClosed_tsupport φ)
  have hint_dφ : IntegrableOn (fun p ↦ G p * fderiv ℝ φ p v) U volume :=
    ((continuous_mul_of_tsupport_subset hU hG.continuousOn
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hdφ_ts.trans hts)).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
        ((subset_tsupport _).trans hdφ_ts)).mul_left)).integrableOn
  rw [setIntegral_congr_fun hU.measurableSet hpt, integral_add hint_dG hint_dφ] at hzero
  exact ⟨hint_dφ, hint_dG, by linarith⟩
end SpaceTimeIBPHelpers

section DistributionalEntropySoundness
variable {E : Type*} {d : ℕ}

/-- Pointwise-to-distributional entropy soundness on an open domain $D \subseteq \mathbb{R}^d$
for $C^1$ composed entropy fields with $\partial_t \eta(u) + \nabla \cdot q(u) \le 0$. -/
theorem satisfiesDistributionalEntropyIneq_of_pointwise_nonpos
    {D : Set (EuclideanSpace ℝ (Fin d))} {η : E → ℝ} {q : Fin d → E → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → E} (hD : IsOpen D)
    (hη_cd : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ η (u p.1 p.2))
      (D ×ˢ Ioi (0 : ℝ)))
    (hq_cd : ∀ i : Fin d, ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ q i (u p.1 p.2))
      (D ×ˢ Ioi (0 : ℝ)))
    (hineq : ∀ x ∈ D, ∀ t : ℝ, 0 < t →
      deriv (fun s ↦ η (u x s)) t +
        ∑ i : Fin d, fderiv ℝ (fun y ↦ q i (u y t)) x (EuclideanSpace.single i 1) ≤ 0) :
    SatisfiesDistributionalEntropyIneq D η q u := by
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) := D ×ˢ Ioi (0 : ℝ)
  have hU : IsOpen U := hD.prod isOpen_Ioi
  let H : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ η (u p.1 p.2)
  let Q : Fin d → EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun i p ↦ q i (u p.1 p.2)
  refine ⟨hη_cd.continuousOn.locallyIntegrableOn hU.measurableSet,
    fun i ↦ (hq_cd i).continuousOn.locallyIntegrableOn hU.measurableSet,
    fun φ hφ hsupp hts hnn ↦ ?_⟩
  obtain ⟨hint_t, hint_dt, hibp_t⟩ := integral_ibp_dir hU hη_cd hφ hsupp hts (0, 1)
  have hibp_x := fun i : Fin d ↦
    integral_ibp_dir hU (hq_cd i) hφ hsupp hts (EuclideanSpace.single i 1, 0)
  rw [setIntegral_congr_fun hU.measurableSet (g := fun p ↦ H p * fderiv ℝ φ p (0, 1) +
        ∑ i : Fin d, Q i p * fderiv ℝ φ p (EuclideanSpace.single i 1, 0)) (fun p _ ↦ by
      have hdφ := hφ.differentiable one_ne_zero p
      simp_rw [deriv_snd_eq_fderiv hdφ, fderiv_fst_single_eq_fderiv hdφ]; rfl),
    integral_add hint_t (integrable_finsetSum _ fun i _ ↦ (hibp_x i).1),
    integral_finsetSum _ fun i _ ↦ (hibp_x i).1, hibp_t]
  simp_rw [fun i ↦ (hibp_x i).2.2, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ ↦ (hibp_x i).2.1, ← neg_add,
    ← integral_add hint_dt (integrable_finsetSum _ fun i _ ↦ (hibp_x i).2.1), neg_neg]
  refine setIntegral_nonpos hU.measurableSet fun p hp ↦ ?_
  have hdH : DifferentiableAt ℝ H p :=
    (hη_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hdQ : ∀ i : Fin d, DifferentiableAt ℝ (Q i) p := fun i ↦
    ((hq_cd i).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  rw [show fderiv ℝ H p (0, 1) * φ p +
        ∑ i : Fin d, fderiv ℝ (Q i) p (EuclideanSpace.single i 1, 0) * φ p =
      (deriv (fun s ↦ H (p.1, s)) p.2 +
        ∑ i : Fin d, fderiv ℝ (fun y ↦ Q i (y, p.2)) p.1 (EuclideanSpace.single i 1)) * φ p by
    simp_rw [← deriv_snd_eq_fderiv hdH, ← fun i ↦ fderiv_fst_single_eq_fderiv (hdQ i) i,
      ← Finset.sum_mul, ← add_mul]]
  exact mul_nonpos_of_nonpos_of_nonneg (hineq p.1 hp.1 p.2 hp.2) (hnn p)
end DistributionalEntropySoundness
section EntropyPairsAndConservation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- Multi-dimensional strictly convex entropy--entropy flux pair $(\eta, q)$ on $\Omega \subseteq E$
for physical flux family $f : \mathrm{Fin}\,d \to E \to E$: $\eta$ is strictly convex and Fréchet
differentiable on $\Omega$, each $f_i$ is Fréchet differentiable on $\Omega$, and
$Dq_i(u) = D\eta(u) \circ Df_i(u)$ at every $u \in \Omega$. -/
def IsEntropyFluxPairOn (Ω : Set E) (f : Fin d → E → E) (η : E → ℝ) (q : Fin d → E → ℝ) : Prop :=
  StrictConvexOn ℝ Ω η ∧ (∀ u ∈ Ω, DifferentiableAt ℝ η u) ∧
    (∀ (i : Fin d) (u : E), u ∈ Ω → DifferentiableAt ℝ (f i) u) ∧
    ∀ (i : Fin d) (u : E), u ∈ Ω → HasFDerivAt (q i) ((fderiv ℝ η u).comp (fderiv ℝ (f i) u)) u

@[simp, grind =]
theorem isEntropyFluxPairOn_iff (Ω : Set E) (f : Fin d → E → E) (η : E → ℝ) (q : Fin d → E → ℝ) :
    IsEntropyFluxPairOn Ω f η q ↔
      StrictConvexOn ℝ Ω η ∧ (∀ u ∈ Ω, DifferentiableAt ℝ η u) ∧
        (∀ (i : Fin d) (u : E), u ∈ Ω → DifferentiableAt ℝ (f i) u) ∧
        ∀ (i : Fin d) (u : E), u ∈ Ω →
          HasFDerivAt (q i) ((fderiv ℝ η u).comp (fderiv ℝ (f i) u)) u := Iff.rfl

namespace IsEntropyFluxPairOn
variable {Ω : Set E} {f : Fin d → E → E} {η : E → ℝ} {q : Fin d → E → ℝ} {u : E}
/-- Strict convexity of `η` on `Ω` from `IsEntropyFluxPairOn`. -/
theorem strictConvexOn (h : IsEntropyFluxPairOn Ω f η q) : StrictConvexOn ℝ Ω η := h.1
/-- Convexity of the domain `Ω` from `IsEntropyFluxPairOn`. -/
theorem convex_domain (h : IsEntropyFluxPairOn Ω f η q) : Convex ℝ Ω := h.1.1
/-- Convexity of `η` on `Ω` from `IsEntropyFluxPairOn`. -/
theorem convexOn (h : IsEntropyFluxPairOn Ω f η q) : ConvexOn ℝ Ω η := h.1.convexOn
/-- Fréchet differentiability of `η` at `u ∈ Ω`. -/
theorem differentiableAt_entropy (h : IsEntropyFluxPairOn Ω f η q) (hu : u ∈ Ω) :
    DifferentiableAt ℝ η u := h.2.1 u hu
/-- Fréchet differentiability of `f i` at `u ∈ Ω`. -/
theorem differentiableAt_flux (h : IsEntropyFluxPairOn Ω f η q) (i : Fin d) (hu : u ∈ Ω) :
    DifferentiableAt ℝ (f i) u := h.2.2.1 i u hu
/-- Chain-rule Fréchet derivative certificate for `q i` at `u ∈ Ω`. -/
theorem hasFDerivAt_entropyFlux (h : IsEntropyFluxPairOn Ω f η q) (i : Fin d) (hu : u ∈ Ω) :
    HasFDerivAt (q i) ((fderiv ℝ η u).comp (fderiv ℝ (f i) u)) u := h.2.2.2 i u hu
/-- Fréchet differentiability of `q i` at `u ∈ Ω`. -/
theorem differentiableAt_entropyFlux (h : IsEntropyFluxPairOn Ω f η q) (i : Fin d) (hu : u ∈ Ω) :
    DifferentiableAt ℝ (q i) u := (h.hasFDerivAt_entropyFlux i hu).differentiableAt
/-- Fréchet derivative formula `fderiv ℝ (q i) u = (fderiv ℝ η u).comp (fderiv ℝ (f i) u)`. -/
theorem fderiv_entropyFlux_eq (h : IsEntropyFluxPairOn Ω f η q) (i : Fin d) (hu : u ∈ Ω) :
    fderiv ℝ (q i) u = (fderiv ℝ η u).comp (fderiv ℝ (f i) u) :=
  (h.hasFDerivAt_entropyFlux i hu).fderiv
/-- Coordinatewise bridge from `IsEntropyFluxPairOn` to `MeasureTheory.IsSystemEntropyPairOn`. -/
theorem isSystemEntropyPairOn_coord (h : IsEntropyFluxPairOn Ω f η q) (i : Fin d) :
    MeasureTheory.IsSystemEntropyPairOn Ω (f i) η (q i) := by
  rw [MeasureTheory.isSystemEntropyPairOn_iff]
  refine fun w hw ↦ ⟨h.differentiableAt_flux i hw, h.differentiableAt_entropy hw,
    h.differentiableAt_entropyFlux i hw, fun v ↦ ?_⟩
  rw [h.fderiv_entropyFlux_eq i hw]; rfl
/-- Directional bridge to `MeasureTheory.IsSystemEntropyPairOn` along `n`. -/
theorem isSystemEntropyPairOn_normalFlux (h : IsEntropyFluxPairOn Ω f η q)
    (n : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.IsSystemEntropyPairOn Ω (normalFlux f n) η (normalEntropyFlux q n) :=
  NumericalAnalysis.DiscontinuousGalerkin.isSystemEntropyPairOn_normalFlux n
    (fun _ hw ↦ h.differentiableAt_entropy hw) h.isSystemEntropyPairOn_coord
/-- Directional Fréchet derivative of `normalEntropyFlux q n` at $u \in \Omega$. -/
theorem hasFDerivAt_normalEntropyFlux (h : IsEntropyFluxPairOn Ω f η q)
    (n : EuclideanSpace ℝ (Fin d)) (hu : u ∈ Ω) : HasFDerivAt (normalEntropyFlux q n)
      ((fderiv ℝ η u).comp (fderiv ℝ (normalFlux f n) u)) u := by
  convert NumericalAnalysis.DiscontinuousGalerkin.hasFDerivAt_normalEntropyFlux n
    (fun i ↦ h.hasFDerivAt_entropyFlux i hu) using 1
  ext v; rw [fderiv_normalFlux n fun i ↦ h.differentiableAt_flux i hu]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    map_sum, map_smul]
end IsEntropyFluxPairOn

/-- Smooth classical solution of $\partial_t u + \nabla \cdot f(u) = 0$ on $D \times (0,\infty)$. -/
def IsClassicalConservationSolutionOn (D : Set (EuclideanSpace ℝ (Fin d))) (Ω : Set E)
    (f : Fin d → E → E) (u₀ : EuclideanSpace ℝ (Fin d) → E)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → E) : Prop :=
  (∀ x ∈ D, u x 0 = u₀ x) ∧ ∀ x ∈ D, ∀ t : ℝ, 0 < t →
    u x t ∈ Ω ∧ DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      deriv (fun s ↦ u x s) t +
        ∑ i : Fin d, fderiv ℝ (fun y ↦ f i (u y t)) x (EuclideanSpace.single i 1) = 0

@[simp, grind =]
theorem isClassicalConservationSolutionOn_iff (D : Set (EuclideanSpace ℝ (Fin d))) (Ω : Set E)
    (f : Fin d → E → E) (u₀ : EuclideanSpace ℝ (Fin d) → E)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → E) :
    IsClassicalConservationSolutionOn D Ω f u₀ u ↔
      (∀ x ∈ D, u x 0 = u₀ x) ∧ ∀ x ∈ D, ∀ t : ℝ, 0 < t →
        u x t ∈ Ω ∧ DifferentiableAt ℝ (fun s ↦ u x s) t ∧ DifferentiableAt ℝ (fun y ↦ u y t) x ∧
          deriv (fun s ↦ u x s) t + ∑ i : Fin d,
            fderiv ℝ (fun y ↦ f i (u y t)) x (EuclideanSpace.single i 1) = 0 := Iff.rfl

/-- Pointwise classical chain-rule entropy identity $\partial_t \eta(u) + \nabla \cdot q(u) = 0$. -/
theorem classical_entropy_balance_at {Ω : Set E} {f : Fin d → E → E} {η : E → ℝ}
    {q : Fin d → E → ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ → E}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hpair : IsEntropyFluxPairOn Ω f η q)
    (hu_mem : u x t ∈ Ω) (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hpde : deriv (fun s ↦ u x s) t +
      ∑ i : Fin d, fderiv ℝ (fun y ↦ f i (u y t)) x (EuclideanSpace.single i 1) = 0) :
    DifferentiableAt ℝ (fun s ↦ η (u x s)) t ∧
      (∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ q i (u y t)) x) ∧
      deriv (fun s ↦ η (u x s)) t +
        ∑ i : Fin d, fderiv ℝ (fun y ↦ q i (u y t)) x (EuclideanSpace.single i 1) = 0 := by
  have hη_t := (hpair.differentiableAt_entropy hu_mem).hasFDerivAt.comp_hasDerivAt t hu_t.hasDerivAt
  have hq_x := fun i ↦ (hpair.hasFDerivAt_entropyFlux i hu_mem).comp x hu_x.hasFDerivAt
  have hf_x := fun i ↦ (hpair.differentiableAt_flux i hu_mem).hasFDerivAt.comp x hu_x.hasFDerivAt
  refine ⟨hη_t.differentiableAt, fun i ↦ (hq_x i).differentiableAt, ?_⟩
  change deriv (η ∘ u x) t + _ = 0; rw [hη_t.deriv]
  have hcoord : ∀ i : Fin d, fderiv ℝ (fun y ↦ q i (u y t)) x (EuclideanSpace.single i 1) =
      fderiv ℝ η (u x t) (fderiv ℝ (fun y ↦ f i (u y t)) x (EuclideanSpace.single i 1)) :=
    fun i ↦ by
      change fderiv ℝ (q i ∘ fun y ↦ u y t) x _ =
        fderiv ℝ η (u x t) (fderiv ℝ (f i ∘ fun y ↦ u y t) x _)
      rw [(hq_x i).fderiv, (hf_x i).fderiv]; rfl
  simp_rw [hcoord, ← map_sum, ← map_add, hpde, map_zero]

namespace IsClassicalConservationSolutionOn
variable {D : Set (EuclideanSpace ℝ (Fin d))} {Ω : Set E} {f : Fin d → E → E}
  {u₀ : EuclideanSpace ℝ (Fin d) → E} {u : EuclideanSpace ℝ (Fin d) → ℝ → E}
  {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
/-- Initial-condition identity `u x 0 = u₀ x` for `x ∈ D`. -/
theorem init_eq (h : IsClassicalConservationSolutionOn D Ω f u₀ u) (hx : x ∈ D) : u x 0 = u₀ x :=
  h.1 x hx
/-- Domain membership `u x t ∈ Ω` for `x ∈ D` and `0 < t`. -/
theorem mem_domain (h : IsClassicalConservationSolutionOn D Ω f u₀ u) (hx : x ∈ D) (ht : 0 < t) :
    u x t ∈ Ω := (h.2 x hx t ht).1
/-- Temporal differentiability of `u x` at `t > 0` for `x ∈ D`. -/
theorem differentiableAt_time (h : IsClassicalConservationSolutionOn D Ω f u₀ u) (hx : x ∈ D)
    (ht : 0 < t) : DifferentiableAt ℝ (fun s ↦ u x s) t := (h.2 x hx t ht).2.1
/-- Spatial Fréchet differentiability of `fun y ↦ u y t` at `x ∈ D` for `t > 0`. -/
theorem differentiableAt_space (h : IsClassicalConservationSolutionOn D Ω f u₀ u) (hx : x ∈ D)
    (ht : 0 < t) : DifferentiableAt ℝ (fun y ↦ u y t) x := (h.2 x hx t ht).2.2.1
/-- Pointwise conservation PDE residual `∂_t u + ∇ · f(u) = 0` at `(x, t)` for `x ∈ D`, `0 < t`. -/
theorem pde_eq (h : IsClassicalConservationSolutionOn D Ω f u₀ u) (hx : x ∈ D) (ht : 0 < t) :
    deriv (fun s ↦ u x s) t +
      ∑ i : Fin d, fderiv ℝ (fun y ↦ f i (u y t)) x (EuclideanSpace.single i 1) = 0 :=
  (h.2 x hx t ht).2.2.2
/-- Classical smooth solutions satisfy $\partial_t (\eta(u)) + \nabla \cdot q(u) = 0$. -/
theorem entropy_eq_zero (h : IsClassicalConservationSolutionOn D Ω f u₀ u)
    {η : E → ℝ} {q : Fin d → E → ℝ} (hpair : IsEntropyFluxPairOn Ω f η q)
    (hx : x ∈ D) (ht : 0 < t) : deriv (fun s ↦ η (u x s)) t +
      ∑ i : Fin d, fderiv ℝ (fun y ↦ q i (u y t)) x (EuclideanSpace.single i 1) = 0 :=
  (classical_entropy_balance_at hpair (h.mem_domain hx ht) (h.differentiableAt_time hx ht)
    (h.differentiableAt_space hx ht) (h.pde_eq hx ht)).2.2
/-- Classical smooth solutions satisfy $\partial_t (\eta(u)) + \nabla \cdot q(u) \le 0$. -/
theorem entropy_nonpos (h : IsClassicalConservationSolutionOn D Ω f u₀ u)
    {η : E → ℝ} {q : Fin d → E → ℝ} (hpair : IsEntropyFluxPairOn Ω f η q)
    (hx : x ∈ D) (ht : 0 < t) : deriv (fun s ↦ η (u x s)) t +
      ∑ i : Fin d, fderiv ℝ (fun y ↦ q i (u y t)) x (EuclideanSpace.single i 1) ≤ 0 :=
  (h.entropy_eq_zero hpair hx ht).le
end IsClassicalConservationSolutionOn

/-- Every $C^1$ classical conservation solution on an open domain $D \subseteq \mathbb{R}^d$
with $C^1$ entropy--entropy flux pair $(\eta, q)$ on $\Omega$ satisfies
`SatisfiesDistributionalEntropyIneq D η q u`. -/
theorem IsClassicalConservationSolutionOn.satisfiesDistributionalEntropyIneq
    {D : Set (EuclideanSpace ℝ (Fin d))} {Ω : Set E} {f : Fin d → E → E}
    {u₀ : EuclideanSpace ℝ (Fin d) → E} {u : EuclideanSpace ℝ (Fin d) → ℝ → E}
    {η : E → ℝ} {q : Fin d → E → ℝ}
    (hsol : IsClassicalConservationSolutionOn D Ω f u₀ u) (hpair : IsEntropyFluxPairOn Ω f η q)
    (hD : IsOpen D)
    (hu_cd : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2)
      (D ×ˢ Ioi (0 : ℝ)))
    (hη_cd : ContDiffOn ℝ 1 η Ω) (hq_cd : ∀ i : Fin d, ContDiffOn ℝ 1 (q i) Ω) :
    SatisfiesDistributionalEntropyIneq D η q u :=
  have hmaps : MapsTo (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ u p.1 p.2)
      (D ×ˢ Ioi (0 : ℝ)) Ω := fun _ hp ↦ hsol.mem_domain hp.1 hp.2
  satisfiesDistributionalEntropyIneq_of_pointwise_nonpos hD
    (ContDiffOn.comp hη_cd hu_cd hmaps) (fun i ↦ ContDiffOn.comp (hq_cd i) hu_cd hmaps)
    (fun _ hx _ ht ↦ hsol.entropy_nonpos hpair hx ht)

end EntropyPairsAndConservation

/-! ### Section 2.1: Riemann Fan Average and Convex Invariant Domains -/

section MaxWaveSpeed

/-- Maximum absolute wave speed $\max(|\sigma_L|, |\sigma_R|)$ of a Riemann fan bounded by
leftmost and rightmost wave speeds $\sigma_L$ and $\sigma_R$. -/
def maxWaveSpeedBounds (σL σR : ℝ) : ℝ := max |σL| |σR|

theorem maxWaveSpeedBounds_def (σL σR : ℝ) : maxWaveSpeedBounds σL σR = max |σL| |σR| := rfl
@[simp, grind =] theorem maxWaveSpeedBounds_zero : maxWaveSpeedBounds 0 0 = 0 := by
  simp [maxWaveSpeedBounds_def]
/-- Nonnegativity `0 ≤ maxWaveSpeedBounds σL σR`. -/
theorem maxWaveSpeedBounds_nonneg (σL σR : ℝ) : 0 ≤ maxWaveSpeedBounds σL σR :=
  (abs_nonneg σL).trans (le_max_left _ _)
/-- Symmetry `maxWaveSpeedBounds σL σR = maxWaveSpeedBounds σR σL`. -/
theorem maxWaveSpeedBounds_comm (σL σR : ℝ) :
    maxWaveSpeedBounds σL σR = maxWaveSpeedBounds σR σL := max_comm |σL| |σR|
/-- Left bound `|σL| ≤ maxWaveSpeedBounds σL σR`. -/
theorem abs_left_le_maxWaveSpeedBounds (σL σR : ℝ) : |σL| ≤ maxWaveSpeedBounds σL σR :=
  le_max_left _ _
/-- Right bound `|σR| ≤ maxWaveSpeedBounds σL σR`. -/
theorem abs_right_le_maxWaveSpeedBounds (σL σR : ℝ) : |σR| ≤ maxWaveSpeedBounds σL σR :=
  le_max_right _ _
/-- Lower bound `-maxWaveSpeedBounds σL σR ≤ σL`. -/
theorem neg_maxWaveSpeedBounds_le_left (σL σR : ℝ) : -maxWaveSpeedBounds σL σR ≤ σL :=
  neg_le.mp ((neg_le_abs σL).trans (le_max_left _ _))
/-- Upper bound `σR ≤ maxWaveSpeedBounds σL σR`. -/
theorem right_le_maxWaveSpeedBounds (σL σR : ℝ) : σR ≤ maxWaveSpeedBounds σL σR :=
  (le_abs_self σR).trans (le_max_right _ _)
end MaxWaveSpeed

section RiemannFanAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}

/-- Average over the Riemann fan $\bar{u}(u_L, u_R, n, \tau) =
\frac{1}{2}(u_L + u_R) - \tau (f(u_R) \cdot n - f(u_L) \cdot n)$ at $\tau = \Delta t / h$. -/
noncomputable def riemannFanAvg (f : Fin d → E → E) (uL uR : E)
    (n : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : E :=
  (2 : ℝ)⁻¹ • (uL + uR) - τ • (normalFlux f n uR - normalFlux f n uL)

theorem riemannFanAvg_def (f : Fin d → E → E) (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    riemannFanAvg f uL uR n τ =
      (2 : ℝ)⁻¹ • (uL + uR) - τ • (normalFlux f n uR - normalFlux f n uL) := rfl
@[simp, grind =]
theorem riemannFanAvg_self (f : Fin d → E → E) (u : E) (n : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    riemannFanAvg f u u n τ = u := by rw [riemannFanAvg_def]; module
@[simp, grind =]
theorem riemannFanAvg_zero (f : Fin d → E → E) (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) :
    riemannFanAvg f uL uR n 0 = (2 : ℝ)⁻¹ • (uL + uR) := by
  rw [riemannFanAvg_def, zero_smul, sub_zero]
/-- Reflection symmetry of `riemannFanAvg` under $(u_L, u_R, n) \mapsto (u_R, u_L, -n)$. -/
theorem riemannFanAvg_neg_normal (f : Fin d → E → E) (uL uR : E)
    (n : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    riemannFanAvg f uR uL (-n) τ = riemannFanAvg f uL uR n τ := by
  rw [riemannFanAvg_def, riemannFanAvg_def, normalFlux_neg, normalFlux_neg]; module
/-- Convex invariant domain predicate (Guermond--Popov): $B \subseteq E$ is convex and closed
under `riemannFanAvg f uL uR n τ` for all $u_L, u_R \in B$, $\lVert n \rVert = 1$, and
$0 \le \tau$ with $\tau\,\mathrm{waveSpeed}(u_L, u_R, n) \le 1/2$. -/
def IsInvariantDomain (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (B : Set E) : Prop :=
  Convex ℝ B ∧ ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
    ∀ τ : ℝ, 0 ≤ τ → τ * waveSpeed uL uR n ≤ 1 / 2 → riemannFanAvg f uL uR n τ ∈ B
@[simp, grind =]
theorem isInvariantDomain_iff (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (B : Set E) :
    IsInvariantDomain f waveSpeed B ↔
      Convex ℝ B ∧ ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        ∀ τ : ℝ, 0 ≤ τ → τ * waveSpeed uL uR n ≤ 1 / 2 → riemannFanAvg f uL uR n τ ∈ B := Iff.rfl
namespace IsInvariantDomain
variable {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
/-- Convexity of the invariant domain `B`. -/
theorem convex (hB : IsInvariantDomain f waveSpeed B) : Convex ℝ B := hB.1
/-- Closure of `B` under `riemannFanAvg` for `0 ≤ τ` and `τ * waveSpeed uL uR n ≤ 1 / 2`. -/
theorem riemannFanAvg_mem (hB : IsInvariantDomain f waveSpeed B) {uL uR : E}
    (huL : uL ∈ B) (huR : uR ∈ B) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (hcfl : τ * waveSpeed uL uR n ≤ 1 / 2) :
    riemannFanAvg f uL uR n τ ∈ B := hB.2 uL huL uR huR n hn τ hτ hcfl
/-- Ratio-parameterized form `τ = Δt / h` of `IsInvariantDomain.riemannFanAvg_mem`. -/
theorem riemannFanAvg_div_mem (hB : IsInvariantDomain f waveSpeed B) {uL uR : E}
    (huL : uL ∈ B) (huR : uR ∈ B) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {Δt h : ℝ} (hΔt : 0 < Δt) (hh : 0 < h) (hcfl : (Δt / h) * waveSpeed uL uR n ≤ 1 / 2) :
    riemannFanAvg f uL uR n (Δt / h) ∈ B :=
  hB.riemannFanAvg_mem huL huR hn (div_nonneg hΔt.le hh.le) hcfl
/-- Intersection of two invariant domains for $(f, \mathrm{waveSpeed})$ is an invariant domain. -/
theorem inter {B₁ B₂ : Set E} (h₁ : IsInvariantDomain f waveSpeed B₁)
    (h₂ : IsInvariantDomain f waveSpeed B₂) : IsInvariantDomain f waveSpeed (B₁ ∩ B₂) :=
  ⟨h₁.convex.inter h₂.convex, fun _ huL _ huR _ hn _ hτ hcfl ↦
    ⟨h₁.riemannFanAvg_mem huL.1 huR.1 hn hτ hcfl, h₂.riemannFanAvg_mem huL.2 huR.2 hn hτ hcfl⟩⟩
/-- Increasing the wave-speed upper bound on $B$ preserves `IsInvariantDomain`. -/
theorem mono_waveSpeed {waveSpeed' : E → E → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsInvariantDomain f waveSpeed B)
    (hle : ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
      waveSpeed uL uR n ≤ waveSpeed' uL uR n) : IsInvariantDomain f waveSpeed' B :=
  ⟨hB.convex, fun _ huL _ huR _ hn _ hτ hcfl ↦ hB.riemannFanAvg_mem huL huR hn hτ
    ((mul_le_mul_of_nonneg_left (hle _ huL _ huR _ hn) hτ).trans hcfl)⟩
end IsInvariantDomain
end RiemannFanAlgebraic

section SlabIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {d : ℕ}

/-- Exact space-time slab cell-average identity for any self-similar profile $W : \mathbb{R} \to E$
that equals $u_L$ on $(-\infty, -M)$, equals $u_R$ on $(M, \infty)$, and satisfies
$\int_{-M}^M W(\xi)\,d\xi = M(u_L + u_R) - (f(u_R) - f(u_L))\cdot n$. -/
theorem slab_integral_eq_riemannFanAvg_of_fan_integral {f : Fin d → E → E}
    {W : ℝ → E} {uL uR : E} {n : EuclideanSpace ℝ (Fin d)} {M Δt h : ℝ}
    (hint : ∀ a b : ℝ, IntervalIntegrable W volume a b)
    (hL : ∀ ξ : ℝ, ξ < -M → W ξ = uL) (hR : ∀ ξ : ℝ, M < ξ → W ξ = uR)
    (hfan : ∫ ξ in (-M)..M, W ξ = M • (uL + uR) - (normalFlux f n uR - normalFlux f n uL))
    (hΔt : 0 < Δt) (hh : 0 < h) (hcfl : (Δt / h) * M ≤ 1 / 2) :
    h⁻¹ • (∫ x in (-h / 2)..(h / 2), W (x / Δt)) = riemannFanAvg f uL uR n (Δt / h) := by
  let A : ℝ := h / (2 * Δt)
  have hMA : M ≤ A := by
    have hmul := mul_le_mul_of_nonneg_right hcfl hh.le
    rw [show (Δt / h) * M * h = M * Δt by field_simp [hh.ne'],
      show (1 / 2 : ℝ) * h = h / 2 by ring] at hmul
    exact (le_div_iff₀ (mul_pos two_pos hΔt)).mpr (by linarith)
  have hleft : ∫ ξ in (-A)..(-M), W ξ = (A - M) • uL := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ uL) (neg_le_neg hMA)
      (fun ξ hξ ↦ hL ξ hξ.2), intervalIntegral.integral_const, show -M - -A = A - M by ring]
  have hright : ∫ ξ in M..A, W ξ = (A - M) • uR := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ uR) hMA
      (fun ξ hξ ↦ hR ξ hξ.1), intervalIntegral.integral_const]
  have hsplit : ∫ ξ in (-A)..A, W ξ =
      A • (uL + uR) - (normalFlux f n uR - normalFlux f n uL) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-A) (-M)) (hint (-M) A),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-M) M) (hint M A),
      hleft, hfan, hright]; module
  have hdiv := intervalIntegral.integral_comp_div (f := W) (a := -h / 2) (b := h / 2) hΔt.ne'
  rw [hdiv, show (-h / 2) / Δt = -A by dsimp only [A]; field_simp [hΔt.ne'],
    show (h / 2) / Δt = A by dsimp only [A]; field_simp [hΔt.ne'],
    hsplit, riemannFanAvg_def, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
  have hcoeff1 : h⁻¹ * Δt * A = 2⁻¹ := by dsimp only [A]; field_simp [hh.ne', hΔt.ne']
  rw [hcoeff1, show h⁻¹ * Δt = Δt / h by ring]
/-- Exact space-time slab cell-average identity for a Riemann solution profile
$W : \mathbb{R} \to E$ bounded by wave speeds $(\sigma_L, \sigma_R)$ satisfying local
conservation integrals. -/
theorem slab_integral_eq_riemannFanAvg {f : Fin d → E → E}
    {W : ℝ → E} {uL uR : E} {n : EuclideanSpace ℝ (Fin d)} {σL σR Δt h : ℝ}
    (hint : ∀ a b : ℝ, IntervalIntegrable W volume a b)
    (hL : ∀ ξ : ℝ, ξ < σL → W ξ = uL) (hR : ∀ ξ : ℝ, σR < ξ → W ξ = uR)
    (hcons : ∀ a b : ℝ, a ≤ σL → σR ≤ b →
      ∫ ξ in a..b, W ξ = (b • uR - a • uL) - (normalFlux f n uR - normalFlux f n uL))
    (hΔt : 0 < Δt) (hh : 0 < h) (hcfl : (Δt / h) * maxWaveSpeedBounds σL σR ≤ 1 / 2) :
    h⁻¹ • (∫ x in (-h / 2)..(h / 2), W (x / Δt)) = riemannFanAvg f uL uR n (Δt / h) := by
  refine slab_integral_eq_riemannFanAvg_of_fan_integral hint
    (fun ξ hξ ↦ hL ξ (hξ.trans_le (neg_maxWaveSpeedBounds_le_left σL σR)))
    (fun ξ hξ ↦ hR ξ ((right_le_maxWaveSpeedBounds σL σR).trans_lt hξ)) ?_ hΔt hh hcfl
  rw [hcons _ _ (neg_maxWaveSpeedBounds_le_left σL σR) (right_le_maxWaveSpeedBounds σL σR)]; module
end SlabIntegral
/-! ### Section 2.2: Two-Point Numerical Fluxes and Approximate Riemann Solvers -/
section ConservativeTwoPointFlux
variable {E : Type*} [AddCommGroup E] {d : ℕ}
/-- Conservativity $h(u_L, u_R, n) = -h(u_R, u_L, -n)$ of a two-point flux on $\Omega$. -/
def IsConservativeTwoPointFlux (Ω : Set E) (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ uL ∈ Ω, ∀ uR ∈ Ω, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 → hFlux uL uR n = -hFlux uR uL (-n)
@[simp, grind =]
theorem isConservativeTwoPointFlux_iff (Ω : Set E) (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) :
    IsConservativeTwoPointFlux Ω hFlux ↔
      ∀ uL ∈ Ω, ∀ uR ∈ Ω, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        hFlux uL uR n = -hFlux uR uL (-n) := Iff.rfl
/-- Antisymmetric cancellation `hFlux uL uR n + hFlux uR uL (-n) = 0` on `Ω` for `‖n‖ = 1`. -/
theorem IsConservativeTwoPointFlux.add_neg_normal_eq_zero {Ω : Set E}
    {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E} (hcons : IsConservativeTwoPointFlux Ω hFlux)
    {uL uR : E} (huL : uL ∈ Ω) (huR : uR ∈ Ω) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    hFlux uL uR n + hFlux uR uL (-n) = 0 := by rw [hcons uL huL uR huR n hn, neg_add_cancel]
end ConservativeTwoPointFlux
section TwoPointFluxAlgebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
/-- Consistency $h(u, u, n) = f(u) \cdot n$ of a two-point numerical flux on $\Omega$. -/
def IsConsistentTwoPointFlux (Ω : Set E) (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ u ∈ Ω, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 → hFlux u u n = normalFlux f n u
@[simp, grind =]
theorem isConsistentTwoPointFlux_iff (Ω : Set E) (f : Fin d → E → E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) :
    IsConsistentTwoPointFlux Ω f hFlux ↔ ∀ u ∈ Ω, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
      hFlux u u n = normalFlux f n u := Iff.rfl
/-- Invariant-domain-preserving (IDP) three-point scheme property on $B$ under half-CFL. -/
def IsIDPTwoPointFlux (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set E) (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ uL ∈ B, ∀ u ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
    ∀ τ : ℝ, 0 ≤ τ → τ * max (waveSpeed uL u n) (waveSpeed u uR n) ≤ 1 / 2 →
      u - τ • (hFlux u uR n - hFlux uL u n) ∈ B
@[simp, grind =]
theorem isIDPTwoPointFlux_iff (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set E) (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) :
    IsIDPTwoPointFlux waveSpeed B hFlux ↔
      ∀ uL ∈ B, ∀ u ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        ∀ τ : ℝ, 0 ≤ τ → τ * max (waveSpeed uL u n) (waveSpeed u uR n) ≤ 1 / 2 →
          u - τ • (hFlux u uR n - hFlux uL u n) ∈ B := Iff.rfl
/-- Ratio-parameterized form `τ = Δt / h` of `IsIDPTwoPointFlux` for `0 < Δt` and `0 < h`. -/
theorem IsIDPTwoPointFlux.update_div_mem {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set E} {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    (hidp : IsIDPTwoPointFlux waveSpeed B hFlux) {uL u uR : E} (huL : uL ∈ B) (hu : u ∈ B)
    (huR : uR ∈ B) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {Δt h : ℝ} (hΔt : 0 < Δt)
    (hh : 0 < h) (hcfl : (Δt / h) * max (waveSpeed uL u n) (waveSpeed u uR n) ≤ 1 / 2) :
    u - (Δt / h) • (hFlux u uR n - hFlux uL u n) ∈ B :=
  hidp uL huL u hu uR huR n hn (Δt / h) (div_nonneg hΔt.le hh.le) hcfl
/-- Left one-sided interface invariant-domain preservation (Bouchut) for a two-point flux $h$. -/
def SatisfiesLeftInterfaceIDP (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (B : Set E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
    ∀ τ : ℝ, 0 ≤ τ → τ * waveSpeed uL uR n ≤ 1 → uL - τ • (hFlux uL uR n - normalFlux f n uL) ∈ B

@[simp, grind =]
theorem satisfiesLeftInterfaceIDP_iff (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (B : Set E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) :
    SatisfiesLeftInterfaceIDP f waveSpeed B hFlux ↔
      ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        ∀ τ : ℝ, 0 ≤ τ → τ * waveSpeed uL uR n ≤ 1 →
          uL - τ • (hFlux uL uR n - normalFlux f n uL) ∈ B := Iff.rfl

/-- Right one-sided interface invariant-domain preservation (Bouchut) for a two-point flux $h$. -/
def SatisfiesRightInterfaceIDP (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (B : Set E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
    ∀ τ : ℝ, 0 ≤ τ → τ * waveSpeed uL uR n ≤ 1 → uR - τ • (normalFlux f n uR - hFlux uL uR n) ∈ B

@[simp, grind =]
theorem satisfiesRightInterfaceIDP_iff (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (B : Set E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) :
    SatisfiesRightInterfaceIDP f waveSpeed B hFlux ↔
      ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        ∀ τ : ℝ, 0 ≤ τ → τ * waveSpeed uL uR n ≤ 1 →
          uR - τ • (normalFlux f n uR - hFlux uL uR n) ∈ B := Iff.rfl

/-- Two-sided interface invariant-domain preservation for a two-point numerical flux $h$. -/
def SatisfiesInterfaceIDP (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (B : Set E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) : Prop :=
  SatisfiesLeftInterfaceIDP f waveSpeed B hFlux ∧ SatisfiesRightInterfaceIDP f waveSpeed B hFlux

@[simp, grind =]
theorem satisfiesInterfaceIDP_iff (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ) (B : Set E)
    (hFlux : E → E → EuclideanSpace ℝ (Fin d) → E) :
    SatisfiesInterfaceIDP f waveSpeed B hFlux ↔
      SatisfiesLeftInterfaceIDP f waveSpeed B hFlux ∧
        SatisfiesRightInterfaceIDP f waveSpeed B hFlux := Iff.rfl

/-- General algebraic two-flux stability theorem: if $B$ is convex, $h_a$ satisfies
`SatisfiesLeftInterfaceIDP`, and $h_b$ satisfies `SatisfiesRightInterfaceIDP`, then
$u - \tau (h_a(u, u_R, n) - h_b(u_L, u, n)) \in B$ under the half-CFL condition. -/
theorem two_flux_interface_update_mem {f : Fin d → E → E}
    {waveSpeeda waveSpeedb : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    {hFluxa hFluxb : E → E → EuclideanSpace ℝ (Fin d) → E} (hB : Convex ℝ B)
    (ha : SatisfiesLeftInterfaceIDP f waveSpeeda B hFluxa)
    (hb : SatisfiesRightInterfaceIDP f waveSpeedb B hFluxb)
    {uL u uR : E} (huL : uL ∈ B) (hu : u ∈ B) (huR : uR ∈ B)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hcfl : τ * max (waveSpeedb uL u n) (waveSpeeda u uR n) ≤ 1 / 2) :
    u - τ • (hFluxa u uR n - hFluxb uL u n) ∈ B := by
  have hcfl_a : (2 * τ) * waveSpeeda u uR n ≤ 1 := by
    have hle := (mul_le_mul_of_nonneg_left (le_max_right _ _) hτ).trans hcfl; linarith
  have hcfl_b : (2 * τ) * waveSpeedb uL u n ≤ 1 := by
    have hle := (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ).trans hcfl; linarith
  have hmem_a := ha u hu uR huR n hn (2 * τ) (mul_nonneg two_pos.le hτ) hcfl_a
  have hmem_b := hb uL huL u hu n hn (2 * τ) (mul_nonneg two_pos.le hτ) hcfl_b
  rw [show u - τ • (hFluxa u uR n - hFluxb uL u n) =
      (1 / 2 : ℝ) • (u - (2 * τ) • (hFluxa u uR n - normalFlux f n u)) +
        (1 / 2 : ℝ) • (u - (2 * τ) • (normalFlux f n u - hFluxb uL u n)) by module]
  exact hB hmem_a hmem_b (by norm_num) (by norm_num) (by norm_num)

/-- Every two-point flux satisfying `SatisfiesInterfaceIDP` on a convex set $B$ is an
invariant-domain-preserving two-point flux (`IsIDPTwoPointFlux`). -/
theorem SatisfiesInterfaceIDP.isIDPTwoPointFlux {f : Fin d → E → E}
    {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    (hB : Convex ℝ B) (hidp : SatisfiesInterfaceIDP f waveSpeed B hFlux) :
    IsIDPTwoPointFlux waveSpeed B hFlux :=
  fun _ huL _ hu _ huR _ hn _ hτ hcfl ↦
    two_flux_interface_update_mem hB hidp.1 hidp.2 huL hu huR hn hτ hcfl
end TwoPointFluxAlgebraic

section ApproxRiemannSolver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- Approximate Riemann Solver (ARS) $W(\xi; u_L, u_R, n)$ on $\Omega \subseteq E$ with maximum
wave-speed bound `waveSpeed`. -/
def IsApproxRiemannSolver (Ω : Set E) (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ uL ∈ Ω, ∀ uR ∈ Ω, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 → 0 ≤ waveSpeed uL uR n ∧
    (∀ a b : ℝ, IntervalIntegrable (fun ξ ↦ W ξ uL uR n) volume a b) ∧
    (∀ ξ : ℝ, ξ < -waveSpeed uL uR n → W ξ uL uR n = uL) ∧
    (∀ ξ : ℝ, waveSpeed uL uR n < ξ → W ξ uL uR n = uR) ∧
    ∀ Δt : ℝ, 0 < Δt → ∀ h : ℝ, 0 < h → (Δt / h) * waveSpeed uL uR n ≤ 1 / 2 →
      h⁻¹ • (∫ x in (-h / 2)..(h / 2), W (x / Δt) uL uR n) = riemannFanAvg f uL uR n (Δt / h)
@[simp, grind =]
theorem isApproxRiemannSolver_iff (Ω : Set E) (f : Fin d → E → E)
    (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E) : IsApproxRiemannSolver Ω f waveSpeed W ↔
      ∀ uL ∈ Ω, ∀ uR ∈ Ω, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 → 0 ≤ waveSpeed uL uR n ∧
        (∀ a b : ℝ, IntervalIntegrable (fun ξ ↦ W ξ uL uR n) volume a b) ∧
        (∀ ξ : ℝ, ξ < -waveSpeed uL uR n → W ξ uL uR n = uL) ∧
        (∀ ξ : ℝ, waveSpeed uL uR n < ξ → W ξ uL uR n = uR) ∧
        ∀ Δt : ℝ, 0 < Δt → ∀ h : ℝ, 0 < h → (Δt / h) * waveSpeed uL uR n ≤ 1 / 2 →
          h⁻¹ • (∫ x in (-h / 2)..(h / 2), W (x / Δt) uL uR n) =
            riemannFanAvg f uL uR n (Δt / h) := Iff.rfl
namespace IsApproxRiemannSolver
variable {Ω : Set E} {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ}
  {W : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E} {uL uR : E} {n : EuclideanSpace ℝ (Fin d)}
/-- Nonnegativity `0 ≤ waveSpeed uL uR n` for states in `Ω` and unit direction `n`. -/
theorem waveSpeed_nonneg (hW : IsApproxRiemannSolver Ω f waveSpeed W)
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) (hn : ‖n‖ = 1) : 0 ≤ waveSpeed uL uR n :=
  (hW uL huL uR huR n hn).1
/-- Interval integrability of `ξ ↦ W ξ uL uR n` on `[a, b]`. -/
theorem intervalIntegrable (hW : IsApproxRiemannSolver Ω f waveSpeed W)
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) (hn : ‖n‖ = 1) (a b : ℝ) :
    IntervalIntegrable (fun ξ ↦ W ξ uL uR n) volume a b := (hW uL huL uR huR n hn).2.1 a b
/-- Constant left state `W ξ uL uR n = uL` for `ξ < -waveSpeed uL uR n`. -/
theorem eq_left_of_lt (hW : IsApproxRiemannSolver Ω f waveSpeed W)
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) (hn : ‖n‖ = 1) {ξ : ℝ} (hξ : ξ < -waveSpeed uL uR n) :
    W ξ uL uR n = uL := (hW uL huL uR huR n hn).2.2.1 ξ hξ
/-- Constant right state `W ξ uL uR n = uR` for `waveSpeed uL uR n < ξ`. -/
theorem eq_right_of_gt (hW : IsApproxRiemannSolver Ω f waveSpeed W)
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) (hn : ‖n‖ = 1) {ξ : ℝ} (hξ : waveSpeed uL uR n < ξ) :
    W ξ uL uR n = uR := (hW uL huL uR huR n hn).2.2.2.1 ξ hξ
/-- Exact space-time slab average consistency of `W` with `riemannFanAvg`. -/
theorem slab_avg_eq (hW : IsApproxRiemannSolver Ω f waveSpeed W)
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) (hn : ‖n‖ = 1) {Δt h : ℝ} (hΔt : 0 < Δt) (hh : 0 < h)
    (hcfl : (Δt / h) * waveSpeed uL uR n ≤ 1 / 2) :
    h⁻¹ • (∫ x in (-h / 2)..(h / 2), W (x / Δt) uL uR n) = riemannFanAvg f uL uR n (Δt / h) :=
  (hW uL huL uR huR n hn).2.2.2.2 Δt hΔt h hh hcfl

/-- When `waveSpeed uL uR n = 0`, integral consistency on a Banach space $E$ forces
`normalFlux f n uR = normalFlux f n uL`. -/
theorem normalFlux_eq_of_waveSpeed_eq_zero [CompleteSpace E]
    (hW : IsApproxRiemannSolver Ω f waveSpeed W) (huL : uL ∈ Ω) (huR : uR ∈ Ω) (hn : ‖n‖ = 1)
    (hzero : waveSpeed uL uR n = 0) : normalFlux f n uR = normalFlux f n uL := by
  have h1 := hW.slab_avg_eq huL huR hn zero_lt_one zero_lt_one (by rw [hzero]; norm_num)
  simp only [inv_one, one_smul, div_one, riemannFanAvg_def] at h1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hW.intervalIntegrable huL huR hn (-1 / 2) 0) (hW.intervalIntegrable huL huR hn 0 (1 / 2))
  have hL_int : ∫ x in (-1 / 2 : ℝ)..0, W x uL uR n = (2 : ℝ)⁻¹ • uL := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ uL) (by norm_num)
      (fun ξ hξ ↦ hW.eq_left_of_lt huL huR hn (by linarith [hξ.2])),
      intervalIntegral.integral_const, show (0 : ℝ) - (-1 / 2) = 2⁻¹ by norm_num]
  have hR_int : ∫ x in (0 : ℝ)..(1 / 2), W x uL uR n = (2 : ℝ)⁻¹ • uR := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ uR) (by norm_num)
      (fun ξ hξ ↦ hW.eq_right_of_gt huL huR hn (by linarith [hξ.1])),
      intervalIntegral.integral_const, show (1 / 2 : ℝ) - 0 = 2⁻¹ by norm_num]
  rw [hL_int, hR_int, show (-1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring, h1] at hsplit
  refine sub_eq_zero.mp ?_
  rw [← sub_eq_zero] at hsplit
  rw [← one_smul ℝ (normalFlux f n uR - normalFlux f n uL), ← hsplit]; module

/-- Exact self-similar fan integral identity deduced from `IsApproxRiemannSolver`: on a Banach
space $E$, $\int_{-\lambda}^\lambda W(\xi; u_L, u_R, n)\,d\xi =
\lambda (u_L + u_R) - (f(u_R) \cdot n - f(u_L) \cdot n)$. -/
theorem integral_fan_eq [CompleteSpace E] (hW : IsApproxRiemannSolver Ω f waveSpeed W)
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) (hn : ‖n‖ = 1) :
    ∫ ξ in (-waveSpeed uL uR n)..(waveSpeed uL uR n), W ξ uL uR n =
      waveSpeed uL uR n • (uL + uR) - (normalFlux f n uR - normalFlux f n uL) := by
  rcases eq_or_lt_of_le (hW.waveSpeed_nonneg huL huR hn) with h0 | hpos
  · have hzero : waveSpeed uL uR n = 0 := h0.symm
    rw [hzero, neg_zero, intervalIntegral.integral_same, zero_smul,
      hW.normalFlux_eq_of_waveSpeed_eq_zero huL huR hn hzero, sub_self, sub_self]
  · let lam : ℝ := waveSpeed uL uR n
    have hpos' : 0 < lam := hpos
    have hcfl : (1 / (2 * lam)) * waveSpeed uL uR n ≤ 1 / 2 := by
      change (1 / (2 * lam)) * lam ≤ 1 / 2; field_simp [hpos'.ne']; exact le_rfl
    have h1 := hW.slab_avg_eq huL huR hn zero_lt_one (mul_pos two_pos hpos') hcfl
    simp only [div_one, show -(2 * lam) / 2 = -lam by ring,
      show (2 * lam) / 2 = lam by ring, show (1 : ℝ) / (2 * lam) = (2 * lam)⁻¹ by ring] at h1
    have hsmul : (2 * lam) • ((2 * lam)⁻¹ • ∫ x in (-lam)..lam, W x uL uR n) =
        (2 * lam) • riemannFanAvg f uL uR n (2 * lam)⁻¹ := congrArg ((2 * lam) • ·) h1
    rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hpos'.ne'), one_smul,
      riemannFanAvg_def, smul_sub, smul_smul, smul_smul,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero hpos'.ne'),
      show (2 * lam) * (2 : ℝ)⁻¹ = lam by ring, one_smul] at hsmul
    exact hsmul

end IsApproxRiemannSolver

/-- Two-point numerical flux induced by an approximate Riemann solver $W$. -/
noncomputable def arsFlux (f : Fin d → E → E) (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E)
    (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) : E :=
  normalFlux f n uL - ∫ ξ in (-waveSpeed uL uR n)..0, (W ξ uL uR n - uL)
theorem arsFlux_def (f : Fin d → E → E) (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E) (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) :
    arsFlux f waveSpeed W uL uR n =
      normalFlux f n uL - ∫ ξ in (-waveSpeed uL uR n)..0, (W ξ uL uR n - uL) := rfl
section ArsFluxProperties
variable {Ω B : Set E} {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ}
  {W : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E}
/-- Equivalence of the left and right ARS flux formulas on a Banach space $E$. -/
theorem arsFlux_eq_right [CompleteSpace E] (hW : IsApproxRiemannSolver Ω f waveSpeed W)
    {uL uR : E} (huL : uL ∈ Ω) (huR : uR ∈ Ω) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    arsFlux f waveSpeed W uL uR n =
      normalFlux f n uR + ∫ ξ in 0..(waveSpeed uL uR n), (W ξ uL uR n - uR) := by
  let lam : ℝ := waveSpeed uL uR n
  have hfan := hW.integral_fan_eq huL huR hn
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hW.intervalIntegrable huL huR hn (-lam) 0) (hW.intervalIntegrable huL huR hn 0 lam)] at hfan
  rw [arsFlux_def]
  change normalFlux f n uL - ∫ ξ in (-lam)..0, (W ξ uL uR n - uL) =
    normalFlux f n uR + ∫ ξ in 0..lam, (W ξ uL uR n - uR)
  rw [intervalIntegral.integral_sub (hW.intervalIntegrable huL huR hn (-lam) 0)
      intervalIntegrable_const, intervalIntegral.integral_sub
      (hW.intervalIntegrable huL huR hn 0 lam) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, zero_sub, neg_neg, sub_zero,
    ← sub_eq_zero, show (normalFlux f n uL - ((∫ ξ in (-lam)..0, W ξ uL uR n) - lam • uL)) -
      (normalFlux f n uR + ((∫ ξ in 0..lam, W ξ uL uR n) - lam • uR)) =
      -((∫ ξ in (-lam)..0, W ξ uL uR n) + (∫ ξ in 0..lam, W ξ uL uR n) -
        (lam • (uL + uR) - (normalFlux f n uR - normalFlux f n uL))) by module,
    sub_eq_zero.mpr hfan, neg_zero]
/-- At `waveSpeed uL uR n = 0`, `arsFlux` equals both left and right normal fluxes. -/
theorem arsFlux_of_waveSpeed_eq_zero [CompleteSpace E] (hW : IsApproxRiemannSolver Ω f waveSpeed W)
    {uL uR : E} (huL : uL ∈ Ω) (huR : uR ∈ Ω) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (hzero : waveSpeed uL uR n = 0) : arsFlux f waveSpeed W uL uR n = normalFlux f n uL ∧
      arsFlux f waveSpeed W uL uR n = normalFlux f n uR := by
  have hL : arsFlux f waveSpeed W uL uR n = normalFlux f n uL := by
    rw [arsFlux_def, hzero, neg_zero, intervalIntegral.integral_same, sub_zero]
  exact ⟨hL, hL.trans (hW.normalFlux_eq_of_waveSpeed_eq_zero huL huR hn hzero).symm⟩
/-- Consistency of `arsFlux` whenever $W(\xi; u, u, n) = u$ along diagonal Riemann data. -/
theorem isConsistentTwoPointFlux_arsFlux
    (hdiag : ∀ u ∈ Ω, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 → ∀ ξ : ℝ, W ξ u u n = u) :
    IsConsistentTwoPointFlux Ω f (arsFlux f waveSpeed W) := fun u hu n hn ↦ by
  rw [arsFlux_def]; simp [hdiag u hu n hn]
/-- Invariant-domain-preserving Approximate Riemann Solver (ARS) on $B$. -/
def IsIDPARS (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set E) (W : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 → 0 < waveSpeed uL uR n →
    (waveSpeed uL uR n)⁻¹ • (∫ ξ in (-waveSpeed uL uR n)..0, W ξ uL uR n) ∈ B ∧
      (waveSpeed uL uR n)⁻¹ • (∫ ξ in 0..(waveSpeed uL uR n), W ξ uL uR n) ∈ B
@[simp, grind =]
theorem isIDPARS_iff (waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set E) (W : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E) : IsIDPARS waveSpeed B W ↔
      ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 → 0 < waveSpeed uL uR n →
        (waveSpeed uL uR n)⁻¹ • (∫ ξ in (-waveSpeed uL uR n)..0, W ξ uL uR n) ∈ B ∧
          (waveSpeed uL uR n)⁻¹ • (∫ ξ in 0..(waveSpeed uL uR n), W ξ uL uR n) ∈ B := Iff.rfl
/-- Full-fan average consequence of `IsIDPARS` on a convex set $B$. -/
theorem IsIDPARS.full_fan_avg_mem (hB : Convex ℝ B) (hW : IsApproxRiemannSolver B f waveSpeed W)
    (hidp : IsIDPARS waveSpeed B W) {uL uR : E} (huL : uL ∈ B) (huR : uR ∈ B)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hpos : 0 < waveSpeed uL uR n) :
    (2 * waveSpeed uL uR n)⁻¹ •
      (∫ ξ in (-waveSpeed uL uR n)..(waveSpeed uL uR n), W ξ uL uR n) ∈ B := by
  obtain ⟨hL, hR⟩ := hidp uL huL uR huR n hn hpos
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hW.intervalIntegrable huL huR hn (-waveSpeed uL uR n) 0)
      (hW.intervalIntegrable huL huR hn 0 (waveSpeed uL uR n)),
    show (2 * waveSpeed uL uR n)⁻¹ •
        ((∫ ξ in (-waveSpeed uL uR n)..0, W ξ uL uR n) +
          (∫ ξ in 0..(waveSpeed uL uR n), W ξ uL uR n)) =
      (1 / 2 : ℝ) • ((waveSpeed uL uR n)⁻¹ • ∫ ξ in (-waveSpeed uL uR n)..0, W ξ uL uR n) +
        (1 / 2 : ℝ) • ((waveSpeed uL uR n)⁻¹ • ∫ ξ in 0..(waveSpeed uL uR n), W ξ uL uR n) by
      rw [smul_add, smul_smul, smul_smul, mul_inv_rev, mul_comm (waveSpeed uL uR n)⁻¹]; norm_num]
  exact hB hL hR (by norm_num) (by norm_num) (by norm_num)
private lemma arsFlux_left_interface_eq [CompleteSpace E]
    (hW : IsApproxRiemannSolver Ω f waveSpeed W) {uL uR : E} (huL : uL ∈ Ω) (huR : uR ∈ Ω)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hpos : 0 < waveSpeed uL uR n) (τ : ℝ) :
    uL - τ • (arsFlux f waveSpeed W uL uR n - normalFlux f n uL) =
      (1 - τ * waveSpeed uL uR n) • uL + (τ * waveSpeed uL uR n) •
        ((waveSpeed uL uR n)⁻¹ • ∫ ξ in (-waveSpeed uL uR n)..0, W ξ uL uR n) := by
  let lam : ℝ := waveSpeed uL uR n; have hpos' : 0 < lam := hpos
  have hsub : arsFlux f waveSpeed W uL uR n - normalFlux f n uL =
      lam • uL - ∫ ξ in (-lam)..0, W ξ uL uR n := by
    rw [arsFlux_def]
    change (normalFlux f n uL - ∫ ξ in (-lam)..0, (W ξ uL uR n - uL)) - normalFlux f n uL =
      lam • uL - ∫ ξ in (-lam)..0, W ξ uL uR n
    rw [intervalIntegral.integral_sub (hW.intervalIntegrable huL huR hn (-lam) 0)
      intervalIntegrable_const, intervalIntegral.integral_const, zero_sub, neg_neg]; module
  change uL - τ • (arsFlux f waveSpeed W uL uR n - normalFlux f n uL) =
    (1 - τ * lam) • uL + (τ * lam) • (lam⁻¹ • ∫ ξ in (-lam)..0, W ξ uL uR n)
  rw [hsub, smul_smul, mul_assoc, mul_inv_cancel₀ hpos'.ne', mul_one]; module
private lemma arsFlux_right_interface_eq [CompleteSpace E]
    (hW : IsApproxRiemannSolver Ω f waveSpeed W) {uL uR : E} (huL : uL ∈ Ω) (huR : uR ∈ Ω)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hpos : 0 < waveSpeed uL uR n) (τ : ℝ) :
    uR - τ • (normalFlux f n uR - arsFlux f waveSpeed W uL uR n) =
      (1 - τ * waveSpeed uL uR n) • uR + (τ * waveSpeed uL uR n) •
        ((waveSpeed uL uR n)⁻¹ • ∫ ξ in 0..(waveSpeed uL uR n), W ξ uL uR n) := by
  let lam : ℝ := waveSpeed uL uR n; have hpos' : 0 < lam := hpos
  have hsub : normalFlux f n uR - arsFlux f waveSpeed W uL uR n =
      lam • uR - ∫ ξ in 0..lam, W ξ uL uR n := by
    rw [arsFlux_eq_right hW huL huR hn]
    change normalFlux f n uR - (normalFlux f n uR + ∫ ξ in 0..lam, (W ξ uL uR n - uR)) =
      lam • uR - ∫ ξ in 0..lam, W ξ uL uR n
    rw [intervalIntegral.integral_sub (hW.intervalIntegrable huL huR hn 0 lam)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]; module
  change uR - τ • (normalFlux f n uR - arsFlux f waveSpeed W uL uR n) =
    (1 - τ * lam) • uR + (τ * lam) • (lam⁻¹ • ∫ ξ in 0..lam, W ξ uL uR n)
  rw [hsub, smul_smul, mul_assoc, mul_inv_cancel₀ hpos'.ne', mul_one]; module
/-- Every IDP ARS on a convex set $B$ in a Banach space $E$ induces a two-point numerical flux
satisfying `SatisfiesInterfaceIDP`. -/
theorem IsIDPARS.satisfiesInterfaceIDP [CompleteSpace E] (hB : Convex ℝ B)
    (hW : IsApproxRiemannSolver B f waveSpeed W) (hidp : IsIDPARS waveSpeed B W) :
    SatisfiesInterfaceIDP f waveSpeed B (arsFlux f waveSpeed W) := by
  refine ⟨fun uL huL uR huR n hn τ hτ hcfl ↦ ?_, fun uL huL uR huR n hn τ hτ hcfl ↦ ?_⟩
  · rcases eq_or_lt_of_le (hW.waveSpeed_nonneg huL huR hn) with h0 | hpos
    · rw [(arsFlux_of_waveSpeed_eq_zero hW huL huR hn h0.symm).1, sub_self, smul_zero, sub_zero]
      exact huL
    · rw [arsFlux_left_interface_eq hW huL huR hn hpos τ]
      exact hB huL (hidp uL huL uR huR n hn hpos).1 (sub_nonneg.mpr hcfl) (mul_nonneg hτ hpos.le)
        (sub_add_cancel 1 _)
  · rcases eq_or_lt_of_le (hW.waveSpeed_nonneg huL huR hn) with h0 | hpos
    · rw [(arsFlux_of_waveSpeed_eq_zero hW huL huR hn h0.symm).2, sub_self, smul_zero, sub_zero]
      exact huR
    · rw [arsFlux_right_interface_eq hW huL huR hn hpos τ]
      exact hB huR (hidp uL huL uR huR n hn hpos).2 (sub_nonneg.mpr hcfl) (mul_nonneg hτ hpos.le)
        (sub_add_cancel 1 _)
/-- **Interface Invariant Domain Preservation** (Bouchut): on a convex set $B$ in a Banach space
$E$, an approximate Riemann solver $W$ satisfies `IsIDPARS` iff both left and right interface
updates remain in $B$ whenever $(\Delta t / h)\,\mathrm{waveSpeed} \le 1$. -/
theorem isIDPARS_iff_interface_mem [CompleteSpace E] (hB : Convex ℝ B)
    (hW : IsApproxRiemannSolver B f waveSpeed W) : IsIDPARS waveSpeed B W ↔
      ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
        ∀ Δt : ℝ, 0 < Δt → ∀ h : ℝ, 0 < h → (Δt / h) * waveSpeed uL uR n ≤ 1 →
          uL - (Δt / h) • (arsFlux f waveSpeed W uL uR n - normalFlux f n uL) ∈ B ∧
            uR - (Δt / h) • (normalFlux f n uR - arsFlux f waveSpeed W uL uR n) ∈ B := by
  constructor
  · intro hidp uL huL uR huR n hn Δt hΔt h hh hcfl
    have hsi := hidp.satisfiesInterfaceIDP hB hW
    exact ⟨hsi.1 uL huL uR huR n hn (Δt / h) (div_nonneg hΔt.le hh.le) hcfl,
      hsi.2 uL huL uR huR n hn (Δt / h) (div_nonneg hΔt.le hh.le) hcfl⟩
  · intro hintf uL huL uR huR n hn hpos
    obtain ⟨hL, hR⟩ := hintf uL huL uR huR n hn 1 zero_lt_one (waveSpeed uL uR n) hpos
      (one_div_mul_cancel hpos.ne').le
    rw [arsFlux_left_interface_eq hW huL huR hn hpos, one_div_mul_cancel hpos.ne', sub_self,
      zero_smul, zero_add, one_smul] at hL
    rw [arsFlux_right_interface_eq hW huL huR hn hpos, one_div_mul_cancel hpos.ne', sub_self,
      zero_smul, zero_add, one_smul] at hR
    exact ⟨hL, hR⟩
/-- **Two-ARS Three-Point Stability**: on a convex set $B$ in a Banach space $E$, if $W^a$ and $W^b$
are two IDP approximate Riemann solvers, then
$u - \tau (h_{W^a}(u, u_R, n) - h_{W^b}(u_L, u, n)) \in B$ under the half-CFL condition. -/
theorem arsFlux_two_solver_mem [CompleteSpace E]
    {waveSpeeda waveSpeedb : E → E → EuclideanSpace ℝ (Fin d) → ℝ}
    {Wa Wb : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E} (hB : Convex ℝ B)
    (hWa : IsApproxRiemannSolver B f waveSpeeda Wa) (hidpa : IsIDPARS waveSpeeda B Wa)
    (hWb : IsApproxRiemannSolver B f waveSpeedb Wb) (hidpb : IsIDPARS waveSpeedb B Wb)
    {uL u uR : E} (huL : uL ∈ B) (hu : u ∈ B) (huR : uR ∈ B)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (hcfl : τ * max (waveSpeeda u uR n) (waveSpeedb uL u n) ≤ 1 / 2) :
    u - τ • (arsFlux f waveSpeeda Wa u uR n - arsFlux f waveSpeedb Wb uL u n) ∈ B := by
  rw [max_comm] at hcfl
  exact two_flux_interface_update_mem hB (hidpa.satisfiesInterfaceIDP hB hWa).1
    (hidpb.satisfiesInterfaceIDP hB hWb).2 huL hu huR hn hτ hcfl
/-- Diagonal two-solver stability consequence: the numerical flux induced by any IDP approximate
Riemann solver on a convex set $B$ is an IDP two-point flux. -/
theorem IsIDPARS.isIDPTwoPointFlux_arsFlux [CompleteSpace E] (hB : Convex ℝ B)
    (hW : IsApproxRiemannSolver B f waveSpeed W) (hidp : IsIDPARS waveSpeed B W) :
    IsIDPTwoPointFlux waveSpeed B (arsFlux f waveSpeed W) :=
  (hidp.satisfiesInterfaceIDP hB hW).isIDPTwoPointFlux hB
end ArsFluxProperties
end ApproxRiemannSolver
/-! ### Section 3.2: Rusanov Flux, Rusanov ARS, and Mixed Interface Stability -/
section RusanovAlgebraic
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
/-- Multi-dimensional Rusanov directional numerical flux. -/
noncomputable def rusanovDirFlux (f : Fin d → E → E) (lam : ℝ)
    (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) : E :=
  (2 : ℝ)⁻¹ • (normalFlux f n uL + normalFlux f n uR) - (lam / 2) • (uR - uL)
theorem rusanovDirFlux_def (f : Fin d → E → E) (lam : ℝ) (uL uR : E)
    (n : EuclideanSpace ℝ (Fin d)) : rusanovDirFlux f lam uL uR n =
      (2 : ℝ)⁻¹ • (normalFlux f n uL + normalFlux f n uR) - (lam / 2) • (uR - uL) := rfl
@[simp, grind =]
theorem rusanovDirFlux_self (f : Fin d → E → E) (lam : ℝ) (u : E) (n : EuclideanSpace ℝ (Fin d)) :
    rusanovDirFlux f lam u u n = normalFlux f n u := by rw [rusanovDirFlux_def]; module
/-- Consistency of `rusanovDirFlux f lam` on any set `Ω`. -/
theorem isConsistentTwoPointFlux_rusanovDirFlux (Ω : Set E) (f : Fin d → E → E) (lam : ℝ) :
    IsConsistentTwoPointFlux Ω f (rusanovDirFlux f lam) :=
  fun u _ n _ ↦ rusanovDirFlux_self f lam u n
/-- Antisymmetry `rusanovDirFlux f lam uL uR n = -rusanovDirFlux f lam uR uL (-n)`. -/
theorem rusanovDirFlux_neg_normal (f : Fin d → E → E) (lam : ℝ) (uL uR : E)
    (n : EuclideanSpace ℝ (Fin d)) :
    rusanovDirFlux f lam uL uR n = -rusanovDirFlux f lam uR uL (-n) := by
  rw [rusanovDirFlux_def, rusanovDirFlux_def, normalFlux_neg, normalFlux_neg]; module
/-- Conservativity of `rusanovDirFlux f lam` on any set `Ω`. -/
theorem isConservativeTwoPointFlux_rusanovDirFlux (Ω : Set E) (f : Fin d → E → E) (lam : ℝ) :
    IsConservativeTwoPointFlux Ω (rusanovDirFlux f lam) :=
  fun uL _ uR _ n _ ↦ rusanovDirFlux_neg_normal f lam uL uR n
/-- `rusanovDirFlux` equals `_root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` applied to
`normalFlux f n`. -/
theorem rusanovDirFlux_eq_laxFriedrichsFlux (f : Fin d → E → E) (lam : ℝ) (uL uR : E)
    (n : EuclideanSpace ℝ (Fin d)) :
    rusanovDirFlux f lam uL uR n =
      _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux (normalFlux f n) lam uL uR := by
  rw [rusanovDirFlux_def, _root_.NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]; module
/-- Algebraic left-interface convex decomposition of `rusanovDirFlux` for $\lambda \ne 0$. -/
theorem rusanovDirFlux_left_interface_eq (f : Fin d → E → E) {lam : ℝ} (hlam : lam ≠ 0)
    (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    uL - τ • (rusanovDirFlux f lam uL uR n - normalFlux f n uL) =
      (1 - τ * lam) • uL + (τ * lam) • riemannFanAvg f uL uR n (2 * lam)⁻¹ := by
  have hc : (τ * lam) * (2 * lam)⁻¹ = τ * (2 : ℝ)⁻¹ := by field_simp [hlam]
  simp only [rusanovDirFlux_def, riemannFanAvg_def, smul_sub, smul_add, smul_smul, hc]; module
/-- Algebraic right-interface convex decomposition of `rusanovDirFlux` for $\lambda \ne 0$. -/
theorem rusanovDirFlux_right_interface_eq (f : Fin d → E → E) {lam : ℝ} (hlam : lam ≠ 0)
    (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    uR - τ • (normalFlux f n uR - rusanovDirFlux f lam uL uR n) =
      (1 - τ * lam) • uR + (τ * lam) • riemannFanAvg f uL uR n (2 * lam)⁻¹ := by
  have hc : (τ * lam) * (2 * lam)⁻¹ = τ * (2 : ℝ)⁻¹ := by field_simp [hlam]
  simp only [rusanovDirFlux_def, riemannFanAvg_def, smul_sub, smul_add, smul_smul, hc]; module
section RusanovIDPAlgebraic
variable {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
/-- Direct algebraic left-interface IDP property of `rusanovDirFlux` over any real module $E$. -/
theorem IsInvariantDomain.rusanov_left_interface_mem (hB : IsInvariantDomain f waveSpeed B)
    {uL uR : E} (huL : uL ∈ B) (huR : uR ∈ B) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {lam τ : ℝ} (hlam : 0 < lam) (hge : waveSpeed uL uR n ≤ lam) (hτ : 0 ≤ τ) (hcfl : τ * lam ≤ 1) :
    uL - τ • (rusanovDirFlux f lam uL uR n - normalFlux f n uL) ∈ B := by
  rw [rusanovDirFlux_left_interface_eq f hlam.ne' uL uR n τ]
  exact hB.convex huL (hB.riemannFanAvg_mem huL huR hn (by positivity)
      ((mul_le_mul_of_nonneg_left hge (by positivity)).trans_eq (by field_simp [hlam.ne'])))
    (sub_nonneg.mpr hcfl) (mul_nonneg hτ hlam.le) (sub_add_cancel 1 (τ * lam))
/-- Direct algebraic right-interface IDP property of `rusanovDirFlux` over any real module $E$. -/
theorem IsInvariantDomain.rusanov_right_interface_mem (hB : IsInvariantDomain f waveSpeed B)
    {uL uR : E} (huL : uL ∈ B) (huR : uR ∈ B) {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {lam τ : ℝ} (hlam : 0 < lam) (hge : waveSpeed uL uR n ≤ lam) (hτ : 0 ≤ τ) (hcfl : τ * lam ≤ 1) :
    uR - τ • (normalFlux f n uR - rusanovDirFlux f lam uL uR n) ∈ B := by
  rw [rusanovDirFlux_right_interface_eq f hlam.ne' uL uR n τ]
  exact hB.convex huR (hB.riemannFanAvg_mem huL huR hn (by positivity)
      ((mul_le_mul_of_nonneg_left hge (by positivity)).trans_eq (by field_simp [hlam.ne'])))
    (sub_nonneg.mpr hcfl) (mul_nonneg hτ hlam.le) (sub_add_cancel 1 (τ * lam))
/-- Whenever $B$ is an invariant domain and $\lambda > 0$ bounds `waveSpeed` on $B$,
`rusanovDirFlux f lam` satisfies two-sided `SatisfiesInterfaceIDP` at wave speed $\lambda$. -/
theorem IsInvariantDomain.satisfiesInterfaceIDP_rusanovDirFlux {lam : ℝ}
    (hB : IsInvariantDomain f waveSpeed B) (hlam : 0 < lam)
    (hge : ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 → waveSpeed uL uR n ≤ lam) :
    SatisfiesInterfaceIDP f (fun _ _ _ ↦ lam) B (rusanovDirFlux f lam) :=
  ⟨fun _ huL _ huR _ hn _ hτ hcfl ↦
      hB.rusanov_left_interface_mem huL huR hn hlam (hge _ huL _ huR _ hn) hτ hcfl,
    fun _ huL _ huR _ hn _ hτ hcfl ↦
      hB.rusanov_right_interface_mem huL huR hn hlam (hge _ huL _ huR _ hn) hτ hcfl⟩
/-- Whenever $B$ is an invariant domain and $\lambda > 0$ bounds `waveSpeed` on $B$,
`rusanovDirFlux f lam` is an invariant-domain-preserving two-point flux (`IsIDPTwoPointFlux`). -/
theorem IsInvariantDomain.isIDPTwoPointFlux_rusanovDirFlux {lam : ℝ}
    (hB : IsInvariantDomain f waveSpeed B) (hlam : 0 < lam)
    (hge : ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 → waveSpeed uL uR n ≤ lam) :
    IsIDPTwoPointFlux (fun _ _ _ ↦ lam) B (rusanovDirFlux f lam) :=
  (hB.satisfiesInterfaceIDP_rusanovDirFlux hlam hge).isIDPTwoPointFlux hB.convex
/-- **Algebraic Mixed Flux / Rusanov Update Lemma**: over any real module $E$, if
`IsInvariantDomain f waveSpeed B`, `hFlux` satisfies `SatisfiesLeftInterfaceIDP` on $B$, and
$\tau \max(\lambda^*, \mathrm{waveSpeed}(u^-, u^+, n)) \le 1/2$, then
$u^- - \tau (h(u^-, u^+, n) - h_{\lambda^*}(u^*, u^-, n)) \in B$. -/
theorem mixed_flux_rusanov_update_mem {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    (hB : IsInvariantDomain f waveSpeed B)
    (hFlux_idp : SatisfiesLeftInterfaceIDP f waveSpeed B hFlux)
    {uStar uMinus uPlus : E} (huStar : uStar ∈ B) (huMinus : uMinus ∈ B) (huPlus : uPlus ∈ B)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {lamStar τ : ℝ} (hlam_pos : 0 < lamStar)
    (hlam_ge : waveSpeed uStar uMinus n ≤ lamStar) (hτ : 0 ≤ τ)
    (hcfl : τ * max lamStar (waveSpeed uMinus uPlus n) ≤ 1 / 2) :
    uMinus - τ • (hFlux uMinus uPlus n - rusanovDirFlux f lamStar uStar uMinus n) ∈ B := by
  have hcfl_h : (2 * τ) * waveSpeed uMinus uPlus n ≤ 1 := by
    have hle := (mul_le_mul_of_nonneg_left (le_max_right _ _) hτ).trans hcfl; linarith
  have hcfl_r : (2 * τ) * lamStar ≤ 1 := by
    have hle := (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ).trans hcfl; linarith
  have hmem_h := hFlux_idp uMinus huMinus uPlus huPlus n hn (2 * τ)
    (mul_nonneg two_pos.le hτ) hcfl_h
  have hmem_r := hB.rusanov_right_interface_mem huStar huMinus hn hlam_pos hlam_ge
    (mul_nonneg two_pos.le hτ) hcfl_r
  rw [show uMinus - τ • (hFlux uMinus uPlus n - rusanovDirFlux f lamStar uStar uMinus n) =
      (1 / 2 : ℝ) • (uMinus - (2 * τ) • (hFlux uMinus uPlus n - normalFlux f n uMinus)) +
        (1 / 2 : ℝ) • (uMinus - (2 * τ) •
          (normalFlux f n uMinus - rusanovDirFlux f lamStar uStar uMinus n)) by module]
  exact hB.convex hmem_h hmem_r (by norm_num) (by norm_num) (by norm_num)
/-- Two-sided `SatisfiesInterfaceIDP` specialization of `mixed_flux_rusanov_update_mem`. -/
theorem SatisfiesInterfaceIDP.mixed_rusanov_update_mem
    {hFlux : E → E → EuclideanSpace ℝ (Fin d) → E}
    (hidp : SatisfiesInterfaceIDP f waveSpeed B hFlux) (hB : IsInvariantDomain f waveSpeed B)
    {uStar uMinus uPlus : E} (huStar : uStar ∈ B) (huMinus : uMinus ∈ B) (huPlus : uPlus ∈ B)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {lamStar τ : ℝ} (hlam_pos : 0 < lamStar)
    (hlam_ge : waveSpeed uStar uMinus n ≤ lamStar) (hτ : 0 ≤ τ)
    (hcfl : τ * max lamStar (waveSpeed uMinus uPlus n) ≤ 1 / 2) :
    uMinus - τ • (hFlux uMinus uPlus n - rusanovDirFlux f lamStar uStar uMinus n) ∈ B :=
  mixed_flux_rusanov_update_mem hB hidp.1 huStar huMinus huPlus hn hlam_pos hlam_ge hτ hcfl
end RusanovIDPAlgebraic
end RusanovAlgebraic

section BoundedIntegrableHelper
private lemma intervalIntegrable_of_stronglyMeasurable_bounded {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {M : ℝ} (hsm : StronglyMeasurable g) (hbd : ∀ ξ : ℝ, ‖g ξ‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable g volume a b :=
  intervalIntegrable_iff.mpr ((integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono'
    hsm.aestronglyMeasurable (Filter.Eventually.of_forall hbd))
end BoundedIntegrableHelper

section RusanovAnalysisAndARS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- Pointwise Lipschitz bound for `rusanovDirFlux` from directional Lipschitz bounds on
`normalFlux f n`. -/
theorem norm_rusanovDirFlux_sub_le {f : Fin d → E → E} {lam L : ℝ}
    {uL₁ uR₁ uL₂ uR₂ : E} {n : EuclideanSpace ℝ (Fin d)}
    (hfL : ‖normalFlux f n uL₁ - normalFlux f n uL₂‖ ≤ L * ‖uL₁ - uL₂‖)
    (hfR : ‖normalFlux f n uR₁ - normalFlux f n uR₂‖ ≤ L * ‖uR₁ - uR₂‖) :
    ‖rusanovDirFlux f lam uL₁ uR₁ n - rusanovDirFlux f lam uL₂ uR₂ n‖ ≤
      ((L + |lam|) / 2) * (‖uL₁ - uL₂‖ + ‖uR₁ - uR₂‖) := by
  have hsplit : rusanovDirFlux f lam uL₁ uR₁ n - rusanovDirFlux f lam uL₂ uR₂ n =
      (2 : ℝ)⁻¹ • ((normalFlux f n uL₁ - normalFlux f n uL₂) +
        (normalFlux f n uR₁ - normalFlux f n uR₂)) +
      (-(lam / 2)) • ((uR₁ - uR₂) - (uL₁ - uL₂)) := by
    rw [rusanovDirFlux_def, rusanovDirFlux_def]; module
  rw [hsplit]
  have htri1 := norm_add_le
    ((2 : ℝ)⁻¹ • ((normalFlux f n uL₁ - normalFlux f n uL₂) +
      (normalFlux f n uR₁ - normalFlux f n uR₂)))
    ((-(lam / 2)) • ((uR₁ - uR₂) - (uL₁ - uL₂)))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri1
  exact (htri1.trans (add_le_add
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hfL hfR)) (by norm_num))
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (div_nonneg (abs_nonneg lam) (by norm_num))))
    ).trans_eq (by ring)

/-- Mixed ARS / Rusanov face update stability on a Banach space $E$: specialization of
`mixed_flux_rusanov_update_mem` to `arsFlux` induced by any `IsIDPARS`. -/
theorem IsIDPARS.arsFlux_sub_rusanovDirFlux_update_mem [CompleteSpace E]
    {f : Fin d → E → E} {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E}
    {W : ℝ → E → E → EuclideanSpace ℝ (Fin d) → E} (hB : IsInvariantDomain f waveSpeed B)
    (hW : IsApproxRiemannSolver B f waveSpeed W) (hidp : IsIDPARS waveSpeed B W)
    {uStar uMinus uPlus : E} (huStar : uStar ∈ B) (huMinus : uMinus ∈ B) (huPlus : uPlus ∈ B)
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {lamStar τ : ℝ} (hlam_pos : 0 < lamStar)
    (hlam_ge : waveSpeed uStar uMinus n ≤ lamStar) (hτ : 0 ≤ τ)
    (hcfl : τ * max lamStar (waveSpeed uMinus uPlus n) ≤ 1 / 2) :
    uMinus - τ • (arsFlux f waveSpeed W uMinus uPlus n -
      rusanovDirFlux f lamStar uStar uMinus n) ∈ B :=
  (hidp.satisfiesInterfaceIDP hB.convex hW).mixed_rusanov_update_mem hB
    huStar huMinus huPlus hn hlam_pos hlam_ge hτ hcfl

/-- Piecewise-constant Rusanov (symmetric HLL) approximate Riemann solver. -/
noncomputable def rusanovARS (f : Fin d → E → E) (lam ξ : ℝ) (uL uR : E)
    (n : EuclideanSpace ℝ (Fin d)) : E :=
  if ξ < -lam then uL else if ξ ≤ lam then riemannFanAvg f uL uR n (2 * lam)⁻¹ else uR

theorem rusanovARS_def (f : Fin d → E → E) (lam ξ : ℝ) (uL uR : E)
    (n : EuclideanSpace ℝ (Fin d)) : rusanovARS f lam ξ uL uR n =
      if ξ < -lam then uL else if ξ ≤ lam then riemannFanAvg f uL uR n (2 * lam)⁻¹ else uR := rfl
/-- Left exterior branch `rusanovARS f lam ξ uL uR n = uL` when `ξ < -lam`. -/
theorem rusanovARS_of_lt_neg (f : Fin d → E → E) {lam ξ : ℝ} (hξ : ξ < -lam)
    (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) : rusanovARS f lam ξ uL uR n = uL := by
  simp [rusanovARS_def, hξ]
/-- Middle Riemann-fan branch of `rusanovARS` when `-lam ≤ ξ ≤ lam`. -/
theorem rusanovARS_of_mem_Icc (f : Fin d → E → E) {lam ξ : ℝ} (hlo : -lam ≤ ξ) (hhi : ξ ≤ lam)
    (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) :
    rusanovARS f lam ξ uL uR n = riemannFanAvg f uL uR n (2 * lam)⁻¹ := by
  simp [rusanovARS_def, not_lt.mpr hlo, hhi]
/-- Right exterior branch `rusanovARS f lam ξ uL uR n = uR` when `0 ≤ lam < ξ`. -/
theorem rusanovARS_of_gt (f : Fin d → E → E) {lam ξ : ℝ} (hlam : 0 ≤ lam) (hξ : lam < ξ)
    (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) : rusanovARS f lam ξ uL uR n = uR := by
  simp [rusanovARS_def, not_lt.mpr (by linarith : -lam ≤ ξ), not_le.mpr hξ]

/-- Interval integrability of `rusanovARS` on every compact interval in $\mathbb{R}$. -/
theorem intervalIntegrable_rusanovARS (f : Fin d → E → E) (lam : ℝ) (uL uR : E)
    (n : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    IntervalIntegrable (fun ξ ↦ rusanovARS f lam ξ uL uR n) volume a b := by
  let cMid : E := riemannFanAvg f uL uR n (2 * lam)⁻¹
  refine intervalIntegrable_of_stronglyMeasurable_bounded (M := max ‖uL‖ (max ‖cMid‖ ‖uR‖))
    (stronglyMeasurable_const.ite measurableSet_Iio
      (stronglyMeasurable_const.ite measurableSet_Iic stronglyMeasurable_const))
    (fun ξ ↦ ?_) a b
  split_ifs
  · exact le_max_left ‖uL‖ (max ‖cMid‖ ‖uR‖)
  · exact (le_max_left ‖cMid‖ ‖uR‖).trans (le_max_right ‖uL‖ _)
  · exact (le_max_right ‖cMid‖ ‖uR‖).trans (le_max_right ‖uL‖ _)

/-- For $\lambda > 0$, `rusanovARS f lam` is a consistent `IsApproxRiemannSolver` on $\Omega$. -/
theorem isApproxRiemannSolver_rusanovARS [CompleteSpace E] (Ω : Set E) (f : Fin d → E → E)
    {lam : ℝ} (hlam : 0 < lam) :
    IsApproxRiemannSolver Ω f (fun _ _ _ ↦ lam) (rusanovARS f lam) := fun uL _ uR _ n _ ↦ by
  refine ⟨hlam.le, intervalIntegrable_rusanovARS f lam uL uR n,
    fun ξ hξ ↦ rusanovARS_of_lt_neg f hξ uL uR n,
    fun ξ hξ ↦ rusanovARS_of_gt f hlam.le hξ uL uR n, fun Δt hΔt h hh hcfl ↦ ?_⟩
  refine slab_integral_eq_riemannFanAvg_of_fan_integral
    (intervalIntegrable_rusanovARS f lam uL uR n) (fun ξ hξ ↦ rusanovARS_of_lt_neg f hξ uL uR n)
    (fun ξ hξ ↦ rusanovARS_of_gt f hlam.le hξ uL uR n) ?_ hΔt hh hcfl
  rw [intervalIntegral.integral_congr_Ioo_of_le
      (g := fun _ ↦ riemannFanAvg f uL uR n (2 * lam)⁻¹) (by linarith)
      (fun ξ hξ ↦ rusanovARS_of_mem_Icc f hξ.1.le hξ.2.le uL uR n),
    intervalIntegral.integral_const, show lam - -lam = 2 * lam by ring,
    riemannFanAvg_def, smul_sub, smul_smul, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero hlam.ne'),
    show (2 * lam) * (2 : ℝ)⁻¹ = lam by ring, one_smul]

/-- For $\lambda > 0$ on a Banach space $E$, `arsFlux` induced by `rusanovARS f lam` coincides
identically with `rusanovDirFlux f lam`. -/
theorem arsFlux_rusanovARS [CompleteSpace E] (f : Fin d → E → E) {lam : ℝ} (hlam : 0 < lam)
    (uL uR : E) (n : EuclideanSpace ℝ (Fin d)) :
    arsFlux f (fun _ _ _ ↦ lam) (rusanovARS f lam) uL uR n = rusanovDirFlux f lam uL uR n := by
  rw [arsFlux_def, intervalIntegral.integral_congr_Ioo_of_le
      (g := fun _ ↦ riemannFanAvg f uL uR n (2 * lam)⁻¹ - uL) (by linarith)
      (fun ξ hξ ↦ by rw [rusanovARS_of_mem_Icc f hξ.1.le (hξ.2.le.trans hlam.le) uL uR n]),
    intervalIntegral.integral_const, zero_sub, neg_neg, riemannFanAvg_def, rusanovDirFlux_def,
    smul_sub, smul_sub, smul_smul, smul_smul,
    show lam * (2 * lam)⁻¹ = (2 : ℝ)⁻¹ by field_simp [hlam.ne'],
    show lam * (2 : ℝ)⁻¹ = lam / 2 by ring]; module

/-- When `IsInvariantDomain f waveSpeed B` and $\lambda > 0$ bounds `waveSpeed` on $B$,
`rusanovARS f lam` satisfies `IsIDPARS` on $B$. -/
theorem IsInvariantDomain.isIDPARS_rusanovARS [CompleteSpace E] {f : Fin d → E → E}
    {waveSpeed : E → E → EuclideanSpace ℝ (Fin d) → ℝ} {B : Set E} {lam : ℝ}
    (hB : IsInvariantDomain f waveSpeed B) (hlam : 0 < lam)
    (hge : ∀ uL ∈ B, ∀ uR ∈ B, ∀ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 →
      waveSpeed uL uR n ≤ lam) :
    IsIDPARS (fun _ _ _ ↦ lam) B (rusanovARS f lam) := fun uL huL uR huR n hn _ ↦ by
  have hfan : riemannFanAvg f uL uR n (2 * lam)⁻¹ ∈ B :=
    hB.riemannFanAvg_mem huL huR hn (by positivity) ((mul_le_mul_of_nonneg_left
      (hge uL huL uR huR n hn) (by positivity)).trans_eq (by field_simp [hlam.ne']))
  have hL : lam⁻¹ • (∫ ξ in (-lam)..0, rusanovARS f lam ξ uL uR n) =
      riemannFanAvg f uL uR n (2 * lam)⁻¹ := by
    rw [intervalIntegral.integral_congr_Ioo_of_le
        (g := fun _ ↦ riemannFanAvg f uL uR n (2 * lam)⁻¹) (by linarith)
        (fun ξ hξ ↦ rusanovARS_of_mem_Icc f hξ.1.le (hξ.2.le.trans hlam.le) uL uR n),
      intervalIntegral.integral_const, zero_sub, neg_neg, smul_smul, inv_mul_cancel₀ hlam.ne',
      one_smul]
  have hR : lam⁻¹ • (∫ ξ in 0..lam, rusanovARS f lam ξ uL uR n) =
      riemannFanAvg f uL uR n (2 * lam)⁻¹ := by
    rw [intervalIntegral.integral_congr_Ioo_of_le
        (g := fun _ ↦ riemannFanAvg f uL uR n (2 * lam)⁻¹) hlam.le
        (fun ξ hξ ↦ rusanovARS_of_mem_Icc f (by linarith [hξ.1]) hξ.2.le uL uR n),
      intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  exact ⟨hL ▸ hfan, hR ▸ hfan⟩
end RusanovAnalysisAndARS

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness for `IsEntropyFluxPairOn`: on any real inner product space $E$ and velocity
vector $v \in \mathbb{R}^d$, $f_i(u) = v_i u$ admits the strictly convex quadratic entropy pair
$(\eta(u) = \frac{1}{2}\lVert u \rVert^2, q_i(u) = \frac{1}{2} v_i \lVert u \rVert^2)$ on `univ`. -/
theorem isEntropyFluxPairOn_linearTransport_half_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) :
    IsEntropyFluxPairOn (univ : Set E) (fun i (u : E) ↦ v i • u)
      (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
      (fun i (u : E) ↦ v i * ((1 / 2 : ℝ) * ‖u‖ ^ 2)) := by
  have hunif := isUniformlyConvexEntropyOn_half_norm_sq (E := E)
  refine ⟨hunif.strongConvexOn.strictConvexOn zero_lt_one, fun u hu ↦ hunif.differentiableAt hu,
    fun i _ _ ↦ differentiableAt_id.const_smul (v i), fun i u _ ↦ ?_⟩
  have hpair := isSystemEntropyPairOn_smul_half_norm_sq (E := E) (v i)
  convert (hpair.differentiableAt_entropyFlux (mem_univ u)).hasFDerivAt using 1
  ext w; exact (hpair.fderiv_entropyFlux_eq (mem_univ u) w).symm

/-- Negative witness for `IsEntropyFluxPairOn`: on any nontrivial real inner product space $E$,
$u \mapsto -\frac{1}{2}\lVert u \rVert^2$ is never part of an `IsEntropyFluxPairOn` on `univ`. -/
theorem not_isEntropyFluxPairOn_neg_half_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] {d : ℕ}
    (f : Fin d → E → E) (q : Fin d → E → ℝ) :
    ¬ IsEntropyFluxPairOn (univ : Set E) f (fun u : E ↦ -((1 / 2 : ℝ) * ‖u‖ ^ 2)) q := by
  intro h
  obtain ⟨z, hz⟩ := exists_ne (0 : E)
  have hmid := h.strictConvexOn.2 (mem_univ (0 : E)) (mem_univ z) hz.symm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_zero, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, neg_zero, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul] at hmid
  have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  nlinarith

/-- Positive witness for `IsClassicalConservationSolutionOn` and
`SatisfiesDistributionalEntropyIneq`: any constant state $c \in E$ is a classical and
distributional entropy solution for $d$-dimensional linear transport on any open domain $D$. -/
theorem isClassicalConservationSolutionOn_const
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (v : EuclideanSpace ℝ (Fin d)) (c : E) :
    IsClassicalConservationSolutionOn D (univ : Set E) (fun i (u : E) ↦ v i • u)
        (fun _ ↦ c) (fun _ _ ↦ c) ∧
      SatisfiesDistributionalEntropyIneq D (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
        (fun i (u : E) ↦ v i * ((1 / 2 : ℝ) * ‖u‖ ^ 2)) (fun _ _ ↦ c) := by
  have hsol : IsClassicalConservationSolutionOn D (univ : Set E) (fun i (u : E) ↦ v i • u)
      (fun _ ↦ c) (fun _ _ ↦ c) :=
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨mem_univ c, differentiableAt_const c, differentiableAt_const c,
      by simp⟩⟩
  refine ⟨hsol, satisfiesDistributionalEntropyIneq_of_pointwise_nonpos hD contDiffOn_const
    (fun _ ↦ contDiffOn_const) fun _ _ _ _ ↦ by simp⟩

/-- Negative witness for `IsClassicalConservationSolutionOn`: on any nontrivial normed space $E$,
linear temporal drift $u(x, t) = t \cdot z$ ($z \ne 0$) fails the zero-flux conservation law. -/
theorem not_isClassicalConservationSolutionOn_time_drift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {z : E} (hz : z ≠ 0) :
    ¬ IsClassicalConservationSolutionOn (univ : Set (EuclideanSpace ℝ (Fin d))) (univ : Set E)
        (fun _ _ ↦ (0 : E)) (fun _ ↦ 0) (fun _ t ↦ t • z) := by
  intro hsol
  have hpde := hsol.pde_eq (mem_univ 0) zero_lt_one
  have hd : deriv (fun s : ℝ ↦ s • z) 1 = z := by
    let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) z
    have hL : (fun s : ℝ ↦ s • z) = ⇑L := by ext s; simp [L]
    rw [hL]; exact (L.hasFDerivAt (x := 1)).hasDerivAt.deriv.trans (by simp [L])
  rw [hd] at hpde; simp [hz] at hpde

/-- Positive witness for `IsInvariantDomain` in arbitrary dimension $d$: every convex subset
$B \subseteq E$ is an invariant domain for $d$-dimensional linear transport $f_i(u) = v_i u$ with
wave-speed bound $\lVert v \rVert$. -/
theorem isInvariantDomain_linearTransport {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) {B : Set E} (hB : Convex ℝ B) :
    IsInvariantDomain (fun i (u : E) ↦ v i • u) (fun _ _ _ ↦ ‖v‖) B := by
  refine ⟨hB, fun uL huL uR huR n hn τ hτ hcfl ↦ ?_⟩
  let s : ℝ := ∑ i : Fin d, n i * v i
  have hs_abs : |s| ≤ ‖v‖ := by
    have htri : |s| ≤ ∑ i : Fin d, |n i| * |v i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_mul (n i) (v i))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d ↦ |n i|) (fun i ↦ |v i|)
    have hn_sq : ∑ i : Fin d, |n i| ^ 2 = 1 := by
      rw [show (∑ i : Fin d, |n i| ^ 2) = ‖n‖ ^ 2 by
        rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ sq_abs (n i), hn]
      norm_num
    have hv_sq : ∑ i : Fin d, |v i| ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ sq_abs (v i)
    rw [hn_sq, hv_sq, one_mul] at hcs
    have hsum_nn : 0 ≤ ∑ i : Fin d, |n i| * |v i| :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    exact htri.trans (by nlinarith [norm_nonneg v])
  have hflux : ∀ u : E, normalFlux (fun i (w : E) ↦ v i • w) n u = s • u := fun u ↦ by
    simp only [normalFlux_def, smul_smul, ← Finset.sum_smul, s]
  have habs_ts : |τ * s| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hτ]; exact (mul_le_mul_of_nonneg_left hs_abs hτ).trans hcfl
  rw [show riemannFanAvg (fun i (w : E) ↦ v i • w) uL uR n τ =
      (2⁻¹ + τ * s) • uL + (2⁻¹ - τ * s) • uR by
    rw [riemannFanAvg_def, hflux uR, hflux uL]; module]
  exact hB huL huR (by linarith [(abs_le.mp habs_ts).1]) (by linarith [(abs_le.mp habs_ts).2])
    (by ring)

/-- Scalar interval specialization: $[a, b] \subseteq \mathbb{R}$ is an invariant domain for
$d$-dimensional scalar linear transport $f_i(u) = v_i u$. -/
theorem isInvariantDomain_linearTransport_Icc {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    IsInvariantDomain (fun i (u : ℝ) ↦ v i * u) (fun _ _ _ ↦ ‖v‖) (Icc a b) :=
  isInvariantDomain_linearTransport v (convex_Icc a b)

/-- Positive nonlinear witness: $[a, b] \subseteq \mathbb{R}$ is an invariant domain for 1D Burgers
$f(u) = u^2 / 2$ with wave speed $\mathrm{maxWaveSpeedBounds}(u_L, u_R)$. -/
theorem isInvariantDomain_burgers_Icc (a b : ℝ) :
    IsInvariantDomain (fun _ : Fin 1 ↦ fun u : ℝ ↦ u ^ 2 / 2)
      (fun uL uR _ ↦ maxWaveSpeedBounds uL uR) (Icc a b) := by
  refine ⟨convex_Icc a b, fun uL huL uR huR n hn τ hτ hcfl ↦ ?_⟩
  let s : ℝ := n 0 * ((uL + uR) / 2)
  have hn0 : |n 0| = 1 := by
    have hsq : |n 0| ^ 2 = 1 := by
      rw [sq_abs, ← Fin.sum_univ_one fun i : Fin 1 ↦ (n i) ^ 2,
        ← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
    nlinarith [abs_nonneg (n 0)]
  have hs_le : |s| ≤ maxWaveSpeedBounds uL uR := by
    dsimp only [s]; rw [abs_mul, hn0, one_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_left_le_maxWaveSpeedBounds uL uR, abs_right_le_maxWaveSpeedBounds uL uR,
      abs_add_le uL uR]
  have habs_ts : |τ * s| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hτ]; exact (mul_le_mul_of_nonneg_left hs_le hτ).trans hcfl
  rw [show riemannFanAvg (fun _ : Fin 1 ↦ fun u : ℝ ↦ u ^ 2 / 2) uL uR n τ =
      (2⁻¹ + τ * s) • uL + (2⁻¹ - τ * s) • uR by
    rw [riemannFanAvg_def, normalFlux_def, normalFlux_def, Fin.sum_univ_one, Fin.sum_univ_one]
    dsimp only [s, smul_eq_mul]; ring]
  exact (convex_Icc a b) huL huR (by linarith [(abs_le.mp habs_ts).1])
    (by linarith [(abs_le.mp habs_ts).2]) (by ring)

/-- Specialization of `isInvariantDomain_burgers_Icc` to $[0, M]$. -/
theorem isInvariantDomain_burgers_Icc_zero (M : ℝ) :
    IsInvariantDomain (fun _ : Fin 1 ↦ fun u : ℝ ↦ u ^ 2 / 2)
      (fun uL uR _ ↦ maxWaveSpeedBounds uL uR) (Icc 0 M) := isInvariantDomain_burgers_Icc 0 M

/-- Positive nonlinear witness for `IsIDPTwoPointFlux`: for $M > 0$, the Rusanov flux with speed
$M$ is invariant-domain preserving on $[0, M]$ for the 1D inviscid Burgers equation. -/
theorem isIDPTwoPointFlux_burgers_rusanov {M : ℝ} (hM : 0 < M) :
    IsIDPTwoPointFlux (fun _ _ _ ↦ M) (Icc 0 M)
      (rusanovDirFlux (fun _ : Fin 1 ↦ fun u : ℝ ↦ u ^ 2 / 2) M) := by
  refine (isInvariantDomain_burgers_Icc_zero M).isIDPTwoPointFlux_rusanovDirFlux hM
    fun uL huL uR huR _ _ ↦ ?_
  rw [maxWaveSpeedBounds_def]
  exact max_le (by rw [abs_of_nonneg huL.1]; exact huL.2) (by rw [abs_of_nonneg huR.1]; exact huR.2)

/-- Central flux for 1D linear advection is both consistent and conservative on $[0, 1]$. -/
theorem isConsistent_and_conservative_central_advection :
    IsConsistentTwoPointFlux (Icc (0 : ℝ) 1) (fun _ : Fin 1 ↦ fun u : ℝ ↦ u)
      (rusanovDirFlux (fun _ : Fin 1 ↦ fun u : ℝ ↦ u) 0) ∧
    IsConservativeTwoPointFlux (Icc (0 : ℝ) 1)
      (rusanovDirFlux (fun _ : Fin 1 ↦ fun u : ℝ ↦ u) 0) :=
  ⟨isConsistentTwoPointFlux_rusanovDirFlux _ _ 0, isConservativeTwoPointFlux_rusanovDirFlux _ _ 0⟩

/-- Negative witness for `IsIDPTwoPointFlux`: the consistent, conservative central numerical flux
fails `IsIDPTwoPointFlux` on $[0, 1]$ for 1D linear advection at wave speed $1$. -/
theorem not_isIDPTwoPointFlux_central_advection :
    ¬ IsIDPTwoPointFlux (fun _ _ _ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1)
      (rusanovDirFlux (fun _ : Fin 1 ↦ fun u : ℝ ↦ u) 0) := by
  intro hidp
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hn : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have hmem := hidp 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
    e0 hn (1 / 2) (by norm_num) (by norm_num)
  rw [rusanovDirFlux_self, rusanovDirFlux_def, normalFlux_single, normalFlux_single] at hmem
  norm_num at hmem

/-- Negative witness for `IsInvariantDomain`: wave speed $0$ fails on $[0, 1]$ for 1D advection. -/
theorem not_isInvariantDomain_advection_zero_speed :
    ¬ IsInvariantDomain (fun _ : Fin 1 ↦ fun u : ℝ ↦ u) (fun _ _ _ ↦ (0 : ℝ)) (Icc (0 : ℝ) 1) := by
  intro hinv
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hn : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have hmem := hinv.riemannFanAvg_mem (uL := 0) (uR := 1) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ hn (τ := 2) (by norm_num) (by norm_num)
  rw [riemannFanAvg_def, normalFlux_single, normalFlux_single] at hmem; norm_num at hmem

/-- Separation witness between `IsApproxRiemannSolver` and `IsIDPARS`: there exists a genuine
`IsApproxRiemannSolver` on $[0, 1]$ whose left half-fan average overshoots $[0, 1]$. -/
theorem exists_approxRiemannSolver_not_isIDPARS :
    ∃ W : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      IsApproxRiemannSolver (Icc (0 : ℝ) 1) (fun _ : Fin 1 ↦ fun _ : ℝ ↦ 0)
        (fun _ _ _ ↦ (1 : ℝ)) W ∧
      ¬ IsIDPARS (fun _ _ _ ↦ (1 : ℝ)) (Icc (0 : ℝ) 1) W := by
  let W : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ uL uR _ ↦
    if ξ < -1 then uL else if ξ < 0 then -1 else if ξ ≤ 1 then uL + uR + 1 else uR
  refine ⟨W, fun uL _ uR _ n _ ↦ ?_, fun hidp ↦ ?_⟩
  · have hint : ∀ a b : ℝ, IntervalIntegrable (fun ξ ↦ W ξ uL uR n) volume a b :=
      intervalIntegrable_of_stronglyMeasurable_bounded
        (stronglyMeasurable_const.ite measurableSet_Iio
          (stronglyMeasurable_const.ite measurableSet_Iio
            (stronglyMeasurable_const.ite measurableSet_Iic stronglyMeasurable_const)))
        (fun ξ ↦ by
          dsimp only [W]; rw [Real.norm_eq_abs]; split_ifs
          · exact le_max_left |uL| (max 1 (max |uL + uR + 1| |uR|))
          · rw [abs_neg, abs_one]; exact (le_max_left _ _).trans (le_max_right |uL| _)
          · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right |uL| _)
          · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right |uL| _))
    refine ⟨zero_le_one, hint, fun ξ hξ ↦ by simp [W, hξ],
      fun ξ hξ ↦ by simp [W, not_lt.mpr (by linarith : (-1 : ℝ) ≤ ξ),
        not_lt.mpr (by linarith : (0 : ℝ) ≤ ξ), not_le.mpr hξ],
      fun Δt hΔt h hh hcfl ↦ ?_⟩
    refine slab_integral_eq_riemannFanAvg_of_fan_integral hint
      (fun ξ hξ ↦ by simp [W, hξ])
      (fun ξ hξ ↦ by simp [W, not_lt.mpr (by linarith : (-1 : ℝ) ≤ ξ),
        not_lt.mpr (by linarith : (0 : ℝ) ≤ ξ), not_le.mpr hξ]) ?_ hΔt hh hcfl
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1) 0) (hint 0 1),
      intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (-1 : ℝ)) (by norm_num)
        (fun ξ hξ ↦ by simp [W, not_lt.mpr hξ.1.le, hξ.2]),
      intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ uL + uR + 1) zero_le_one
        (fun ξ hξ ↦ by simp [W, not_lt.mpr (by linarith [hξ.1] : (-1 : ℝ) ≤ ξ),
          not_lt.mpr hξ.1.le, hξ.2.le]),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      normalFlux_def, normalFlux_def]
    simp only [sub_self, smul_eq_mul]; ring
  · let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hn : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
    have hL := (hidp 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ e0 hn zero_lt_one).1
    rw [inv_one, one_smul,
      intervalIntegral.integral_congr_Ioo_of_le (g := fun _ ↦ (-1 : ℝ)) (by norm_num)
        (fun ξ hξ ↦ by simp [W, not_lt.mpr hξ.1.le, hξ.2]),
      intervalIntegral.integral_const] at hL
    norm_num at hL

end Witnesses

end NumericalAnalysis

end Papers.arxiv_2203_05452
