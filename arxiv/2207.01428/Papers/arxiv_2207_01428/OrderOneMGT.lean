module

/- Source paper attribution (adapted work):
Filippo Dell'Oro and Vittorino Pata, "A hierarchy of heat conduction laws",
arXiv:2207.01428 (2022-07-04), https://arxiv.org/abs/2207.01428.
Copyright © 2022 Filippo Dell'Oro and Vittorino Pata.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2207_01428.Relaxations

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Heat Law of Order 1 and the Moore–Gibson–Thompson Equation

Formalizes Section 3 of Dell'Oro and Pata, *A hierarchy of heat conduction laws*
(`arXiv:2207.01428v1`, `main.tex`, lines 420–540), together with
non-degenerate Fourier-mode witnesses across the constitutive laws of order 0 and order 1.

## Main declarations

* **Section 3 — Heat law of order 0 with memory and viscoelasticity**:
  `Papers.arxiv_2207_01428.HeatConduction.HeatLawOrderZeroMemOn`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderZeroMemOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.erratum_orderZeroMem_counterexample`,
  `Papers.arxiv_2207_01428.HeatConduction.OrderZeroMemEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.orderZeroMemEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.orderZeroMemEqOn_of_heatLawOrderZeroMemOn`,
  `Papers.arxiv_2207_01428.HeatConduction.diffMemoryKernel`,
  `Papers.arxiv_2207_01428.HeatConduction.diffMemoryKernel_def`,
  `Papers.arxiv_2207_01428.HeatConduction.diffMemoryKernel_apply`,
  `Papers.arxiv_2207_01428.HeatConduction.integral_Ioi_diffMemoryKernel_laplacian_sub`,
  `Papers.arxiv_2207_01428.HeatConduction.orderZeroMemEqOn_omega_zero_iff_diffKernel`.
* **Section 3 — Heat law of order 1 and Moore–Gibson–Thompson (MGT) equation**:
  `Papers.arxiv_2207_01428.HeatConduction.HeatLawOrderOneOn`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOneOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.MGTGeneralEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtGeneralEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOneOn_of_expMemoryKernel`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtGeneralEqOn_of_heatLawOrderOneOn`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOneOn_eps_zero_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOneOn_eps_zero_kappa1_zero_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.MGTCanonicalEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtCanonicalEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtStabilityNumber`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtStabilityNumber_def`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtStabilityNumber_apply`,
  `Papers.arxiv_2207_01428.HeatConduction.mgtCanonicalEqOn_iff_mgtGeneralEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.mgt_subcritical_iff_kappa_pos`.
* **Joint non-degenerate Fourier-mode witnesses**:
  `Papers.arxiv_2207_01428.HeatConduction.witness_fourierLawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_heatEqFourierOn`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_exponentialRelaxedFourierLawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_weaklyStronglyDampedWaveEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_greenNaghdiTypeIIILawOn`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_stronglyDampedWaveEqGNOn`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_heatLawOrderOneOn`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_mgtGeneralEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_mgtCanonicalEqOn`.

## Source correspondence

* Section 3 (`\eqref{0mem}`, `\eqref{0memE}`, Remark 3.1, `\eqref{order1}`, `\eqref{MGT}`,
  Remark 3.2, Subsection "On the MGT equation" `\eqref{MGTr}`): `HeatLawOrderZeroMemOn`,
  `erratum_orderZeroMem_counterexample`, `OrderZeroMemEqOn`,
  `orderZeroMemEqOn_of_heatLawOrderZeroMemOn`, `diffMemoryKernel`,
  `integral_Ioi_diffMemoryKernel_laplacian_sub`, `orderZeroMemEqOn_omega_zero_iff_diffKernel`,
  `HeatLawOrderOneOn`, `MGTGeneralEqOn`, `heatLawOrderOneOn_of_expMemoryKernel`,
  `mgtGeneralEqOn_of_heatLawOrderOneOn`, `heatLawOrderOneOn_eps_zero_iff`,
  `MGTCanonicalEqOn`, `mgtStabilityNumber`, `mgtCanonicalEqOn_iff_mgtGeneralEqOn`,
  `mgt_subcritical_iff_kappa_pos`.

## Formalization Notes

* `main.tex:428-430` (`\eqref{0mem}` in `arXiv:2207.01428v1`): the
  printed display contains a typographical trailing `= 0.`, reading
  `q = -ω κ ∇u - (1 - ω) κ ∫_0^∞ g(s) ∇u(t - s) ds - κ_1 ∇u_1 = 0.`. Setting `q = 0` contradicts
  energy balance `\eqref{BASE}` for non-stationary solutions under standing assumptions (proved in
  `erratum_orderZeroMem_counterexample`); `HeatLawOrderZeroMemOn` omits the stray `= 0.` in
  accordance with `\eqref{0memE}` and `\eqref{order1}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01428

namespace HeatConduction

open Filter MeasureTheory Set
open scoped Gradient InnerProductSpace Topology

/-! ### Section 3: Heat law of order 1 and the Moore–Gibson–Thompson equation -/

section OrderOneAndMGT

/-- The heat law of order 0 with memory (`\eqref{0mem}`):
`\q = -\omega \kappa \nabla u - (1 - \omega) \kappa \int_0^\infty g(s) \nabla u(t - s)\,ds
- \kappa_1 \nabla u_1` on `Ω ×ˢ I`. -/
def HeatLawOrderZeroMemOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ω κ κ₁ : ℝ) (g : ℝ → ℝ)
    (u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    q x t =
      -(ω * κ) • gradient (fun y ↦ u y t) x -
        ((1 - ω) * κ) • (∫ s in Set.Ioi 0, g s • gradient (fun y ↦ u y (t - s)) x) -
        κ₁ • gradient (fun y ↦ u₁ y t) x

/-- Pointwise characterization of `HeatLawOrderZeroMemOn`. -/
@[simp, grind =]
theorem heatLawOrderZeroMemOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ω κ κ₁ : ℝ} {g : ℝ → ℝ}
    {u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    HeatLawOrderZeroMemOn Ω I ω κ κ₁ g u u₁ q ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        q x t =
          -(ω * κ) • gradient (fun y ↦ u y t) x -
            ((1 - ω) * κ) • (∫ s in Set.Ioi 0, g s • gradient (fun y ↦ u y (t - s)) x) -
            κ₁ • gradient (fun y ↦ u₁ y t) x :=
  Iff.rfl

/-- The viscoelasticity / strongly damped wave equation with memory (`\eqref{0memE}`):
`\partial_{tt} u_1 - \omega \kappa \Delta \partial_t u_1
- (1 - \omega) \kappa \int_0^\infty g(s) \Delta \partial_t u_1(t - s)\,ds - \kappa_1 \Delta u_1 = 0`
on `Ω ×ˢ I`. -/
def OrderZeroMemEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ω κ κ₁ : ℝ) (g : ℝ → ℝ)
    (u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    iteratedDeriv 2 (u₁ x) t -
      ω * κ * Laplacian.laplacian (fun y ↦ deriv (u₁ y) t) x -
      (1 - ω) * κ *
        (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ deriv (u₁ y) (t - s)) x) -
      κ₁ * Laplacian.laplacian (fun y ↦ u₁ y t) x = 0

/-- Pointwise characterization of `OrderZeroMemEqOn`. -/
@[simp, grind =]
theorem orderZeroMemEqOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ω κ κ₁ : ℝ} {g : ℝ → ℝ}
    {u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    OrderZeroMemEqOn Ω I ω κ κ₁ g u₁ ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 2 (u₁ x) t -
          ω * κ * Laplacian.laplacian (fun y ↦ deriv (u₁ y) t) x -
          (1 - ω) * κ *
            (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ deriv (u₁ y) (t - s)) x) -
          κ₁ * Laplacian.laplacian (fun y ↦ u₁ y t) x = 0 :=
  Iff.rfl

/-- Combining energy balance `\eqref{BASE}`, `\partial_t u_1 = u`, and `\eqref{0mem}` yields
the integro-differential equation `\eqref{0memE}`. -/
theorem orderZeroMemEqOn_of_heatLawOrderZeroMemOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {ω κ κ₁ : ℝ} {g : ℝ → ℝ}
    {u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ u y t) Ω)
    (hu₁ : ∀ t ∈ I, ContDiffOn ℝ 2 (fun y ↦ u₁ y t) Ω)
    (hu : ∀ t ∈ I, ∀ s ∈ Set.Ioi (0 : ℝ), ContDiffOn ℝ 2 (fun z ↦ u z (t - s)) Ω)
    (hchain : ∀ x ∈ Ω, ∀ r : ℝ, deriv (u₁ x) r = u x r)
    (hmeas : ∀ x ∈ Ω, ∀ t ∈ I, ∀ᶠ y in 𝓝 x, AEStronglyMeasurable
      (fun s ↦ g s • gradient (fun z ↦ u z (t - s)) y) (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x ∈ Ω, ∀ t ∈ I, IntegrableOn
      (fun s ↦ g s • gradient (fun z ↦ u z (t - s)) x) (Set.Ioi 0))
    (hmeas' : ∀ x ∈ Ω, ∀ t ∈ I, AEStronglyMeasurable
      (fun s ↦ g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) x)
      (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ t ∈ I, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Ioi 0)), ∀ y ∈ Ω,
        ‖g s • fderiv ℝ (gradient (fun z ↦ u z (t - s))) y‖ ≤ bound s)
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : HeatLawOrderZeroMemOn Ω I ω κ κ₁ g u u₁ q) :
    OrderZeroMemEqOn Ω I ω κ κ₁ g u₁ := by
  intro x hx t ht
  obtain ⟨bound, hbound_int, hbound_le⟩ := hbound t ht
  have hgerm : (fun y ↦ q y t) =ᶠ[𝓝 x] fun y ↦
      -(ω * κ) • gradient (fun z ↦ u z t) y -
        ((1 - ω) * κ) • (∫ s in Set.Ioi 0, g s • gradient (fun z ↦ u z (t - s)) y) -
        κ₁ • gradient (fun z ↦ u₁ z t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hlaw y hy t ht
  have hd0 : DifferentiableAt ℝ (fun y ↦ -(ω * κ) • gradient (fun z ↦ u z t) y) x :=
    (differentiableAt_gradient_space_slice hΩ (hu0 t ht) hx).const_smul (-(ω * κ))
  have hdm : DifferentiableAt ℝ
      (fun y ↦ ((1 - ω) * κ) • (∫ s in Set.Ioi 0, g s • gradient (fun z ↦ u z (t - s)) y)) x :=
    (differentiableAt_integral_Ioi_gradient hΩ hx (hu t ht) (hmeas x hx t ht)
      (hint x hx t ht) (hmeas' x hx t ht) hbound_int hbound_le).const_smul ((1 - ω) * κ)
  have hd1 : DifferentiableAt ℝ (fun y ↦ κ₁ • gradient (fun z ↦ u₁ z t) y) x :=
    (differentiableAt_gradient_space_slice hΩ (hu₁ t ht) hx).const_smul κ₁
  have hdm_neg : DifferentiableAt ℝ
      (fun y ↦ -(((1 - ω) * κ) • (∫ s in Set.Ioi 0, g s • gradient (fun z ↦ u z (t - s)) y))) x :=
    hdm.neg
  have hd1_neg : DifferentiableAt ℝ (fun y ↦ -(κ₁ • gradient (fun z ↦ u₁ z t) y)) x :=
    hd1.neg
  have hd0m_neg : DifferentiableAt ℝ
      (fun y ↦ -(ω * κ) • gradient (fun z ↦ u z t) y +
        -(((1 - ω) * κ) • (∫ s in Set.Ioi 0, g s • gradient (fun z ↦ u z (t - s)) y))) x :=
    hd0.add hdm_neg
  have hdiv : spatialDiv (fun y ↦ q y t) x =
      -(ω * κ) * Laplacian.laplacian (fun y ↦ u y t) x -
        (1 - ω) * κ * (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ u y (t - s)) x) -
        κ₁ * Laplacian.laplacian (fun y ↦ u₁ y t) x := by
    have hgerm' : (fun y ↦ q y t) =ᶠ[𝓝 x] fun y ↦
        (-(ω * κ) • gradient (fun z ↦ u z t) y +
          -(((1 - ω) * κ) • (∫ s in Set.Ioi 0, g s • gradient (fun z ↦ u z (t - s)) y))) +
          -(κ₁ • gradient (fun z ↦ u₁ z t) y) := by
      filter_upwards [hgerm] with y hy
      rw [hy]
      simp only [sub_eq_add_neg]
    rw [spatialDiv_congr_nhds hgerm',
      spatialDiv_fun_add hd0m_neg hd1_neg,
      spatialDiv_fun_add hd0 hdm_neg,
      spatialDiv_fun_neg, spatialDiv_fun_neg,
      spatialDiv_fun_const_smul, spatialDiv_fun_const_smul, spatialDiv_fun_const_smul,
      spatialDiv_gradient, spatialDiv_gradient,
      spatialDiv_integral_Ioi_gradient hΩ hx (hu t ht) (hmeas x hx t ht)
        (hint x hx t ht) (hmeas' x hx t ht) hbound_int hbound_le]
    ring
  have ht_germ : deriv (u₁ x) =ᶠ[𝓝 t] u x := by
    filter_upwards [hI.mem_nhds ht] with s _
    exact hchain x hx s
  have hutt : deriv (u x) t = iteratedDeriv 2 (u₁ x) t := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, ht_germ.deriv_eq]
  have hlap_r (r : ℝ) : Laplacian.laplacian (fun y ↦ deriv (u₁ y) r) x =
      Laplacian.laplacian (fun y ↦ u y r) x := by
    have hrg : (fun y ↦ deriv (u₁ y) r) =ᶠ[𝓝 x] fun y ↦ u y r := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hchain y hy r
    simp only [TauCeti.laplacian_eq_traceL, (Filter.EventuallyEq.fderiv hrg).fderiv_eq]
  have hint_eq :
      (∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ deriv (u₁ y) (t - s)) x) =
        ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ u y (t - s)) x :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [hlap_r (t - s)]
  have h0 := (energyBalanceOn_iff.mp hbal) x hx t ht
  rw [hdiv, hutt, ← hlap_r t] at h0
  simp_rw [← hint_eq] at h0
  simp only [sub_eq_add_neg] at h0 ⊢
  linarith

/-- The differentiated memory kernel `\mu(s) = -\kappa g'(s)` introduced in Remark 3.1. -/
@[expose]
def diffMemoryKernel (κ : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  -κ * deriv g s

/-- Function-level unfolding of `diffMemoryKernel`. -/
theorem diffMemoryKernel_def (κ : ℝ) (g : ℝ → ℝ) :
    diffMemoryKernel κ g = fun s ↦ -κ * deriv g s :=
  rfl

/-- Pointwise evaluation formula for `diffMemoryKernel`. -/
@[simp]
theorem diffMemoryKernel_apply (κ : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    diffMemoryKernel κ g s = -κ * deriv g s :=
  rfl

/-- Integration-by-parts identity for the differentiated memory kernel
`diffMemoryKernel κ g s = -κ * deriv g s` on `(0, ∞)` (Remark 3.1). -/
theorem integral_Ioi_diffMemoryKernel_laplacian_sub {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {κ : ℝ} {g : ℝ → ℝ}
    (hg : IsUnnormalizedMemoryKernel g)
    (hg_cont : ContinuousWithinAt g (Set.Ici 0) 0)
    (hg_diff : DifferentiableOn ℝ g (Set.Ioi 0))
    {u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 3 (Function.uncurry u₁) (Ω ×ˢ Set.univ))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) (t : ℝ)
    (hbdd : ∃ C : ℝ, ∀ s ∈ Set.Ici (0 : ℝ),
      |Laplacian.laplacian (fun y ↦ u₁ y (t - s)) x| ≤ C)
    (hint_deriv : IntegrableOn
      (fun s ↦ deriv g s *
        (Laplacian.laplacian (fun y ↦ u₁ y t) x -
          Laplacian.laplacian (fun y ↦ u₁ y (t - s)) x))
      (Set.Ioi 0))
    (hint_mem : IntegrableOn
      (fun s ↦ g s * Laplacian.laplacian (fun y ↦ deriv (u₁ y) (t - s)) x)
      (Set.Ioi 0)) :
    (∫ s in Set.Ioi 0, diffMemoryKernel κ g s *
        (Laplacian.laplacian (fun y ↦ u₁ y t) x -
          Laplacian.laplacian (fun y ↦ u₁ y (t - s)) x)) =
      κ * ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ deriv (u₁ y) (t - s)) x := by
  let E := EuclideanSpace ℝ (Fin N)
  let L : ℝ → ℝ := fun r ↦ Laplacian.laplacian (fun y ↦ u₁ y r) x
  let L' : ℝ → ℝ := fun r ↦ Laplacian.laplacian (fun y ↦ deriv (u₁ y) r) x
  let F : ℝ → ℝ := fun s ↦ g s * (L t - L (t - s))
  let F' : ℝ → ℝ := fun s ↦ deriv g s * (L t - L (t - s)) + g s * L' (t - s)
  have hL_cd : ContDiffOn ℝ 1 L Set.univ := by
    let trL := TauCeti.traceL (E := E) (F := ℝ)
    let pre1 : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.inl ℝ E ℝ).precomp ℝ
    have h1 : ContDiffOn ℝ 2
        (Function.uncurry fun y r ↦ fderiv ℝ (fun z ↦ u₁ z r) y) (Ω ×ˢ Set.univ) := by
      refine (pre1.contDiff.comp_contDiffOn
        (hu₁.fderiv_of_isOpen (hΩ.prod isOpen_univ) (by norm_cast))).congr fun p hp ↦ ?_
      rcases p with ⟨y, r⟩
      have hdiff : DifferentiableAt ℝ (Function.uncurry u₁) (y, r) :=
        ((hu₁.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds hp)).of_le
          (by norm_cast)).differentiableAt one_ne_zero
      ext v
      have h0 := (hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y r)).fderiv
      simp only [pre1, Function.comp_def, ContinuousLinearMap.precomp_apply]
      exact congrArg (fun T ↦ T v) h0
    let pre2 : ((E × ℝ) →L[ℝ] (E →L[ℝ] ℝ)) →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) :=
      (ContinuousLinearMap.inl ℝ E ℝ).precomp (E →L[ℝ] ℝ)
    have h2 : ContDiffOn ℝ 1
        (Function.uncurry fun y r ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u₁ w r) z) y)
        (Ω ×ˢ Set.univ) := by
      refine (pre2.contDiff.comp_contDiffOn
        (h1.fderiv_of_isOpen (hΩ.prod isOpen_univ) (by norm_cast))).congr fun p hp ↦ ?_
      rcases p with ⟨y, r⟩
      have hdiff : DifferentiableAt ℝ
          (Function.uncurry fun z s ↦ fderiv ℝ (fun w ↦ u₁ w s) z) (y, r) :=
        ((h1.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds hp)).of_le
          (by norm_cast)).differentiableAt one_ne_zero
      ext v w
      have h0 := (hdiff.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y r)).fderiv
      simp only [pre2, Function.comp_def, ContinuousLinearMap.precomp_apply]
      exact congrArg (fun T ↦ T v w) h0
    have hcomp : trL ∘ (fun r ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u₁ z r) y) x) = L := by
      ext r
      exact (TauCeti.laplacian_eq_traceL (fun y ↦ u₁ y r) x).symm
    rw [← hcomp]
    exact trL.contDiff.comp_contDiffOn (contDiffOn_time_slice h2 hx)
  have hL_deriv (r : ℝ) : HasDerivAt L (L' r) r := by
    have hdiff : DifferentiableAt ℝ L r :=
      ((hL_cd.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ r))).of_le le_rfl).differentiableAt
        one_ne_zero
    have hcomm : L' r = deriv L r := by
      simpa only [L, L', iteratedDeriv_one] using
        laplacian_iteratedDeriv_time_comm hΩ isOpen_univ (k := 1) hu₁ hx (Set.mem_univ r)
    rw [hcomm]
    exact hdiff.hasDerivAt
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun r ↦
      (hL_cd.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ r))).continuousAt
    exact hg_cont.mul (continuousAt_const.sub (hL_cont.continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
  have hF_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' s) s := by
    intro s hs
    have hgs : HasDerivAt g (deriv g s) s :=
      (hg_diff.differentiableAt (isOpen_Ioi.mem_nhds hs)).hasDerivAt
    have hts : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have hcomp : HasDerivAt (fun r : ℝ ↦ L (t - r)) (L' (t - s) * (-1)) s :=
      (hL_deriv (t - s)).comp s hts
    have hLs : HasDerivAt (fun r : ℝ ↦ L t - L (t - r)) (L' (t - s)) s :=
      ((hasDerivAt_const s (L t)).sub hcomp).congr_deriv (by ring)
    exact hgs.mul hLs
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hbdd
    have hbound_top : Tendsto (fun s ↦ g s * (|L t| + C)) atTop (𝓝 0) := by
      simpa using hg.tendsto_atTop_nhds_zero.mul_const (|L t| + C)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_top
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg hs)]
    refine mul_le_mul_of_nonneg_left ?_ (hg.nonneg hs)
    calc
      |L t - L (t - s)| ≤ |L t| + |L (t - s)| := abs_sub _ _
      _ ≤ |L t| + C := add_le_add_right (hC s hs) _
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv
    (hint_deriv.add hint_mem) hF_tendsto
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, integral_add hint_deriv hint_mem] at hFTC
  have hint_neg :
      (∫ s in Set.Ioi 0, deriv g s * (L t - L (t - s))) =
        -(∫ s in Set.Ioi 0, g s * L' (t - s)) :=
    eq_neg_of_add_eq_zero_left hFTC
  calc
    (∫ s in Set.Ioi 0, diffMemoryKernel κ g s * (L t - L (t - s)))
        = ∫ s in Set.Ioi 0, (-κ) * (deriv g s * (L t - L (t - s))) :=
            setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
              simp only [diffMemoryKernel_apply]
              ring
    _ = (-κ) * ∫ s in Set.Ioi 0, deriv g s * (L t - L (t - s)) :=
          integral_const_mul (-κ) _
    _ = (-κ) * (-(∫ s in Set.Ioi 0, g s * L' (t - s))) := by rw [hint_neg]
    _ = κ * ∫ s in Set.Ioi 0, g s * L' (t - s) := by ring

/-- At `\omega = 0`, `\eqref{0memE}` is equivalent to its differentiated-kernel form
`\partial_{tt} u_1 - \kappa_1 \Delta u_1`
`- \int_0^\infty \mu(s) [\Delta u_1(t) - \Delta u_1(t - s)]\,ds = 0` (Remark 3.1). -/
theorem orderZeroMemEqOn_omega_zero_iff_diffKernel {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) {κ κ₁ : ℝ} {g : ℝ → ℝ}
    (hg : IsUnnormalizedMemoryKernel g)
    (hg_cont : ContinuousWithinAt g (Set.Ici 0) 0)
    (hg_diff : DifferentiableOn ℝ g (Set.Ioi 0))
    {u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 3 (Function.uncurry u₁) (Ω ×ˢ Set.univ))
    (hbdd : ∀ x ∈ Ω, ∀ t ∈ I, ∃ C : ℝ, ∀ s ∈ Set.Ici (0 : ℝ),
      |Laplacian.laplacian (fun y ↦ u₁ y (t - s)) x| ≤ C)
    (hint_deriv : ∀ x ∈ Ω, ∀ t ∈ I, IntegrableOn
      (fun s ↦ deriv g s *
        (Laplacian.laplacian (fun y ↦ u₁ y t) x -
          Laplacian.laplacian (fun y ↦ u₁ y (t - s)) x))
      (Set.Ioi 0))
    (hint_mem : ∀ x ∈ Ω, ∀ t ∈ I, IntegrableOn
      (fun s ↦ g s * Laplacian.laplacian (fun y ↦ deriv (u₁ y) (t - s)) x)
      (Set.Ioi 0)) :
    OrderZeroMemEqOn Ω I 0 κ κ₁ g u₁ ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 2 (u₁ x) t - κ₁ * Laplacian.laplacian (fun y ↦ u₁ y t) x -
          (∫ s in Set.Ioi 0, diffMemoryKernel κ g s *
            (Laplacian.laplacian (fun y ↦ u₁ y t) x -
              Laplacian.laplacian (fun y ↦ u₁ y (t - s)) x)) = 0 := by
  constructor
  · intro h x hx t ht
    have h0 := h x hx t ht
    have h0' : iteratedDeriv 2 (u₁ x) t - κ₁ * Laplacian.laplacian (fun y ↦ u₁ y t) x -
        κ * ∫ s in Set.Ioi 0, g s * Laplacian.laplacian (fun y ↦ deriv (u₁ y) (t - s)) x = 0 := by
      norm_num at h0
      ring_nf at h0 ⊢
      linarith
    rw [integral_Ioi_diffMemoryKernel_laplacian_sub hΩ hg hg_cont hg_diff hu₁ hx t
      (hbdd x hx t ht) (hint_deriv x hx t ht) (hint_mem x hx t ht)]
    exact h0'
  · intro h x hx t ht
    have h0 := h x hx t ht
    rw [integral_Ioi_diffMemoryKernel_laplacian_sub hΩ hg hg_cont hg_diff hu₁ hx t
      (hbdd x hx t ht) (hint_deriv x hx t ht) (hint_mem x hx t ht)] at h0
    norm_num
    ring_nf at h0 ⊢
    linarith

/-- The heat conduction law of order 1 (`\eqref{order1}`):
`\q + \varepsilon \q_t = -\kappa_1 \nabla u_1
- (\kappa + \varepsilon \kappa_1) \nabla \partial_t u_1
- \varepsilon \omega \kappa \nabla \partial_t^2 u_1` on `Ω ×ˢ I`. -/
def HeatLawOrderOneOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ω ε κ κ₁ : ℝ)
    (u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    q x t + ε • deriv (q x) t =
      -κ₁ • gradient (fun y ↦ u₁ y t) x -
        (κ + ε * κ₁) • gradient (fun y ↦ deriv (u₁ y) t) x -
        (ε * ω * κ) • gradient (fun y ↦ iteratedDeriv 2 (u₁ y) t) x

/-- Pointwise characterization of `HeatLawOrderOneOn`. -/
@[simp, grind =]
theorem heatLawOrderOneOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ω ε κ κ₁ : ℝ}
    {u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    HeatLawOrderOneOn Ω I ω ε κ κ₁ u₁ q ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        q x t + ε • deriv (q x) t =
          -κ₁ • gradient (fun y ↦ u₁ y t) x -
            (κ + ε * κ₁) • gradient (fun y ↦ deriv (u₁ y) t) x -
            (ε * ω * κ) • gradient (fun y ↦ iteratedDeriv 2 (u₁ y) t) x :=
  Iff.rfl

/-- The third-order generalized Moore–Gibson–Thompson evolution equation (`\eqref{MGT}`):
`\varepsilon \partial_{ttt} u_1 + \partial_{tt} u_1
- \varepsilon \omega \kappa \Delta \partial_t^2 u_1
- (\kappa + \varepsilon \kappa_1) \Delta \partial_t u_1 - \kappa_1 \Delta u_1 = 0` on `Ω ×ˢ I`. -/
def MGTGeneralEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ω ε κ κ₁ : ℝ)
    (u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    ε * iteratedDeriv 3 (u₁ x) t + iteratedDeriv 2 (u₁ x) t -
      ε * ω * κ * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (u₁ y) t) x -
      (κ + ε * κ₁) * Laplacian.laplacian (fun y ↦ deriv (u₁ y) t) x -
      κ₁ * Laplacian.laplacian (fun y ↦ u₁ y t) x = 0

/-- Pointwise characterization of `MGTGeneralEqOn`. -/
@[simp, grind =]
theorem mgtGeneralEqOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ω ε κ κ₁ : ℝ}
    {u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    MGTGeneralEqOn Ω I ω ε κ κ₁ u₁ ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        ε * iteratedDeriv 3 (u₁ x) t + iteratedDeriv 2 (u₁ x) t -
          ε * ω * κ * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (u₁ y) t) x -
          (κ + ε * κ₁) * Laplacian.laplacian (fun y ↦ deriv (u₁ y) t) x -
          κ₁ * Laplacian.laplacian (fun y ↦ u₁ y t) x = 0 :=
  Iff.rfl

/-- Taking `\eqref{0mem} + \varepsilon \partial_t \eqref{0mem}` for `g = expMemoryKernel ε`
(`ε > 0`) and `\partial_t u_1 = u` yields the heat law of order 1 `\eqref{order1}`. -/
theorem heatLawOrderOneOn_of_expMemoryKernel {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {ω ε κ κ₁ : ℝ} (hε : 0 < ε)
    {u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I))
    (hu₁ : ContDiffOn ℝ 2 (Function.uncurry u₁) (Ω ×ˢ I))
    (hchain : ∀ x ∈ Ω, ∀ t ∈ I, deriv (u₁ x) t = u x t)
    (hint : ∀ x ∈ Ω, ∀ t ∈ I, IntegrableOn
      (fun s ↦ expMemoryKernel ε s • gradient (fun y ↦ u y (t - s)) x) (Set.Ioi 0))
    (hlaw : HeatLawOrderZeroMemOn Ω I ω κ κ₁ (expMemoryKernel ε) u u₁ q) :
    HeatLawOrderOneOn Ω I ω ε κ κ₁ u₁ q := by
  intro x hx t ht
  obtain ⟨hd0, hid0⟩ := expMemory_step_identity (ω := ω) (κ := κ) hΩ hI hε hu hint hx ht
  have hd1 : HasDerivAt (fun r ↦ κ₁ • gradient (fun y ↦ u₁ y r) x)
      (κ₁ • gradient (fun y ↦ deriv (u₁ y) t) x) t :=
    (hasDerivAt_gradient_time hΩ hI hu₁ hx ht).const_smul κ₁
  have hev : q x =ᶠ[𝓝 t] fun r ↦
      -(ω * κ) • gradient (fun z ↦ u z r) x -
        ((1 - ω) * κ) •
          (∫ s in Set.Ioi 0, expMemoryKernel ε s • gradient (fun z ↦ u z (r - s)) x) -
        κ₁ • gradient (fun y ↦ u₁ y r) x := by
    filter_upwards [hI.mem_nhds ht] with r hr
    exact hlaw x hx r hr
  have hfun_eq :
      (fun r ↦
        -(ω * κ) • gradient (fun z ↦ u z r) x -
          ((1 - ω) * κ) •
            (∫ s in Set.Ioi 0, expMemoryKernel ε s • gradient (fun z ↦ u z (r - s)) x) -
          κ₁ • gradient (fun y ↦ u₁ y r) x) =
      ((fun y r ↦ -(ω * κ) • gradient (fun z ↦ u z r) y -
          ((1 - ω) * κ) •
            (∫ s in Set.Ioi 0, expMemoryKernel ε s • gradient (fun z ↦ u z (r - s)) y)) x -
        fun r ↦ κ₁ • gradient (fun y ↦ u₁ y r) x) := by
    funext r
    rw [Pi.sub_apply]
  have hG1 : gradient (fun y ↦ u y t) x = gradient (fun y ↦ deriv (u₁ y) t) x := by
    have hgerm : (fun y ↦ u y t) =ᶠ[𝓝 x] fun y ↦ deriv (u₁ y) t := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact (hchain y hy t ht).symm
    simp only [gradient, hgerm.fderiv_eq]
  have hG2 : gradient (fun y ↦ deriv (u y) t) x =
      gradient (fun y ↦ iteratedDeriv 2 (u₁ y) t) x := by
    have hgerm : (fun y ↦ deriv (u y) t) =ᶠ[𝓝 x] fun y ↦ iteratedDeriv 2 (u₁ y) t := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have ht_germ : deriv (u₁ y) =ᶠ[𝓝 t] u y := by
        filter_upwards [hI.mem_nhds ht] with s hs
        exact hchain y hy s hs
      rw [iteratedDeriv_succ', iteratedDeriv_one, ht_germ.deriv_eq]
    simp only [gradient, hgerm.fderiv_eq]
  rw [hd0.deriv] at hid0
  dsimp only at hid0
  calc
    q x t + ε • deriv (q x) t
      = ((-(ω * κ) • gradient (fun z ↦ u z t) x -
            ((1 - ω) * κ) •
              (∫ s in Set.Ioi 0, expMemoryKernel ε s • gradient (fun z ↦ u z (t - s)) x)) +
          ε • (-(ω * κ) • gradient (fun y ↦ deriv (u y) t) x -
            ((1 - ω) * κ) •
              (ε⁻¹ • gradient (fun y ↦ u y t) x -
                ε⁻¹ • (∫ s in Set.Ioi 0, expMemoryKernel ε s •
                  gradient (fun y ↦ u y (t - s)) x)))) -
        κ₁ • gradient (fun y ↦ u₁ y t) x -
        ε • (κ₁ • gradient (fun y ↦ deriv (u₁ y) t) x) := by
          rw [hlaw x hx t ht, hev.deriv_eq, hfun_eq, (hd0.sub hd1).deriv, smul_sub]
          simp only [sub_eq_add_neg]
          ac_rfl
    _ = -κ₁ • gradient (fun y ↦ u₁ y t) x -
          (κ + ε * κ₁) • gradient (fun y ↦ deriv (u₁ y) t) x -
          (ε * ω * κ) • gradient (fun y ↦ iteratedDeriv 2 (u₁ y) t) x := by
          rw [hid0, hG1, hG2]
          simp only [add_smul, neg_smul, smul_smul]
          module

/-- Forming `\eqref{BASE} + \varepsilon \partial_t \eqref{BASE}` under the heat law of order 1
`\eqref{order1}` and `\partial_t u_1 = u` yields the third-order equation `\eqref{MGT}`. -/
theorem mgtGeneralEqOn_of_heatLawOrderOneOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {ω ε κ κ₁ : ℝ}
    {u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I))
    (hu₁ : ContDiffOn ℝ 4 (Function.uncurry u₁) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ 2 (Function.uncurry q) (Ω ×ˢ I))
    (hchain : ∀ x ∈ Ω, ∀ t ∈ I, deriv (u₁ x) t = u x t)
    (hbal : EnergyBalanceOn Ω I u q)
    (hlaw : HeatLawOrderOneOn Ω I ω ε κ κ₁ u₁ q) :
    MGTGeneralEqOn Ω I ω ε κ κ₁ u₁ := by
  intro x hx t ht
  have hcomb := energyBalance_linear_comb hΩ hI ε hu hq hbal hx ht
  have hgerm : (fun y ↦ q y t + ε • deriv (q y) t) =ᶠ[𝓝 x]
      fun y ↦
        (-κ₁ • gradient (fun z ↦ u₁ z t) y -
          (κ + ε * κ₁) • gradient (fun z ↦ deriv (u₁ z) t) y) -
          (ε * ω * κ) • gradient (fun z ↦ iteratedDeriv 2 (u₁ z) t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hlaw y hy t ht
  have hu₁_0_c2 : ContDiffOn ℝ 2 (fun y ↦ u₁ y t) Ω :=
    (contDiffOn_space_slice hu₁ ht).of_le (by norm_cast)
  have hu₁_1_c2 : ContDiffOn ℝ 2 (fun y ↦ deriv (u₁ y) t) Ω := by
    simpa only [iteratedDeriv_one] using
      contDiffOn_space_iteratedDeriv hΩ hI (m := (4 : WithTop ℕ∞))
        (n := (2 : WithTop ℕ∞)) (k := 1) (by norm_cast) hu₁ ht
  have hu₁_2_c2 : ContDiffOn ℝ 2 (fun y ↦ iteratedDeriv 2 (u₁ y) t) Ω :=
    contDiffOn_space_iteratedDeriv hΩ hI (m := (4 : WithTop ℕ∞))
      (n := (2 : WithTop ℕ∞)) (k := 2) (by norm_cast) hu₁ ht
  have hd0 : DifferentiableAt ℝ (fun y ↦ -κ₁ • gradient (fun z ↦ u₁ z t) y) x :=
    (differentiableAt_gradient_space_slice hΩ hu₁_0_c2 hx).const_smul (-κ₁)
  have hd1 : DifferentiableAt ℝ
      (fun y ↦ (κ + ε * κ₁) • gradient (fun z ↦ deriv (u₁ z) t) y) x :=
    (differentiableAt_gradient_space_slice hΩ hu₁_1_c2 hx).const_smul (κ + ε * κ₁)
  have hd01 : DifferentiableAt ℝ
      (fun y ↦ -κ₁ • gradient (fun z ↦ u₁ z t) y -
        (κ + ε * κ₁) • gradient (fun z ↦ deriv (u₁ z) t) y) x := hd0.sub hd1
  have hd2 : DifferentiableAt ℝ
      (fun y ↦ (ε * ω * κ) • gradient (fun z ↦ iteratedDeriv 2 (u₁ z) t) y) x :=
    (differentiableAt_gradient_space_slice hΩ hu₁_2_c2 hx).const_smul (ε * ω * κ)
  have hdiv : spatialDiv (fun y ↦ q y t + ε • deriv (q y) t) x =
      -κ₁ * Laplacian.laplacian (fun z ↦ u₁ z t) x -
        (κ + ε * κ₁) * Laplacian.laplacian (fun z ↦ deriv (u₁ z) t) x -
        ε * ω * κ * Laplacian.laplacian (fun z ↦ iteratedDeriv 2 (u₁ z) t) x := by
    rw [spatialDiv_congr_nhds hgerm, spatialDiv_fun_sub hd01 hd2,
      spatialDiv_fun_sub hd0 hd1, spatialDiv_fun_const_smul, spatialDiv_fun_const_smul,
      spatialDiv_fun_const_smul, spatialDiv_gradient, spatialDiv_gradient, spatialDiv_gradient]
  have ht_germ : deriv (u₁ x) =ᶠ[𝓝 t] u x := by
    filter_upwards [hI.mem_nhds ht] with s hs
    exact hchain x hx s hs
  have hut : deriv (u x) t = iteratedDeriv 2 (u₁ x) t := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, ht_germ.deriv_eq]
  have hutt : iteratedDeriv 2 (u x) t = iteratedDeriv 3 (u₁ x) t := by
    have h2 : deriv (u x) =ᶠ[𝓝 t] iteratedDeriv 2 (u₁ x) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      have hs_germ : deriv (u₁ x) =ᶠ[𝓝 s] u x := by
        filter_upwards [hI.mem_nhds hs] with r hr
        exact hchain x hx r hr
      rw [iteratedDeriv_succ', iteratedDeriv_one, hs_germ.deriv_eq]
    rw [iteratedDeriv_succ', iteratedDeriv_one, h2.deriv_eq,
      ← iteratedDeriv_succ (f := u₁ x) (n := 2)]
  rw [hdiv, hut, hutt] at hcomb
  linarith

/-- At `\varepsilon = 0` with `\partial_t u_1 = u`, `\eqref{order1}` reduces to the Green–Naghdi
type III law `\eqref{GN}` (Remark 3.2). -/
theorem heatLawOrderOneOn_eps_zero_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) {ω κ κ₁ : ℝ}
    {u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hchain : ∀ x ∈ Ω, ∀ t ∈ I, deriv (u₁ x) t = u x t) :
    HeatLawOrderOneOn Ω I ω 0 κ κ₁ u₁ q ↔ GreenNaghdiTypeIIILawOn Ω I κ κ₁ u u₁ q := by
  have hgrad (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ Ω) (t : ℝ) (ht : t ∈ I) :
      gradient (fun y ↦ deriv (u₁ y) t) x = gradient (fun y ↦ u y t) x := by
    have hgerm : (fun y ↦ deriv (u₁ y) t) =ᶠ[𝓝 x] fun y ↦ u y t := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hchain y hy t ht
    simp only [gradient, hgerm.fderiv_eq]
  rw [greenNaghdiTypeIIILawOn_iff]
  constructor
  · intro h x hx t ht
    have h0 := h x hx t ht
    simp only [zero_smul, add_zero, zero_mul, sub_zero] at h0
    rw [hgrad x hx t ht] at h0
    rw [h0]
    simp only [neg_smul]
    abel
  · intro h x hx t ht
    have h0 := h x hx t ht
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    rw [hgrad x hx t ht, h0]
    simp only [neg_smul]
    abel

/-- At `\varepsilon = 0` and `\kappa_1 = 0` with `\partial_t u_1 = u`, `\eqref{order1}` reduces to
the classical Fourier law `\eqref{Fourier}` (Remark 3.2). -/
theorem heatLawOrderOneOn_eps_zero_kappa1_zero_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) {ω κ : ℝ}
    {u u₁ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hchain : ∀ x ∈ Ω, ∀ t ∈ I, deriv (u₁ x) t = u x t) :
    HeatLawOrderOneOn Ω I ω 0 κ 0 u₁ q ↔ FourierLawOn Ω I κ u q := by
  rw [heatLawOrderOneOn_eps_zero_iff hΩ hchain, greenNaghdiTypeIIILawOn_zero_kappa1_iff]

/-! #### Subsection: On the MGT equation -/

/-- The canonical Moore–Gibson–Thompson (MGT) equation
`\partial_{ttt} v + a \partial_{tt} v - b \Delta \partial_t v - c \Delta v = 0` (`\eqref{MGTr}`)
on `Ω ×ˢ I`. -/
def MGTCanonicalEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (a b c : ℝ)
    (v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
      b * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
      c * Laplacian.laplacian (fun y ↦ v y t) x = 0

/-- Pointwise characterization of `MGTCanonicalEqOn`. -/
@[simp, grind =]
theorem mgtCanonicalEqOn_iff {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b c : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    MGTCanonicalEqOn Ω I a b c v ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
          b * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
          c * Laplacian.laplacian (fun y ↦ v y t) x = 0 :=
  Iff.rfl

/-- The Moore–Gibson–Thompson stability number `\varkappa = b - c / a`. -/
@[expose] def mgtStabilityNumber (b c a : ℝ) : ℝ :=
  b - c / a

/-- Function-level unfolding of `mgtStabilityNumber`. -/
theorem mgtStabilityNumber_def (b c a : ℝ) :
    mgtStabilityNumber b c a = b - c / a :=
  rfl

/-- Pointwise evaluation formula for `mgtStabilityNumber`. -/
@[simp]
theorem mgtStabilityNumber_apply (b c a : ℝ) :
    mgtStabilityNumber b c a = b - c / a :=
  rfl

/-- For `a ≠ 0`, `\eqref{MGTr}` with coefficients `(a, b, c)` is equivalent to `\eqref{MGT}` with
`\omega = 0`, `\varepsilon = 1 / a`, `\kappa_1 = c / a`, and `\kappa = \varkappa / a`. -/
theorem mgtCanonicalEqOn_iff_mgtGeneralEqOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {a b c : ℝ} (ha : a ≠ 0)
    {v : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    MGTCanonicalEqOn Ω I a b c v ↔
      MGTGeneralEqOn Ω I 0 (1 / a) (mgtStabilityNumber b c a / a) (c / a) v := by
  have hcoeff : mgtStabilityNumber b c a / a + 1 / a * (c / a) = b / a := by
    simp only [mgtStabilityNumber_apply]
    field_simp
    ring
  constructor
  · intro h x hx t ht
    have h0 := h x hx t ht
    simp only [mul_zero, zero_mul, sub_zero, hcoeff]
    have hdiv := congrArg (fun z : ℝ ↦ z / a) h0
    simp only [zero_div] at hdiv
    calc
      1 / a * iteratedDeriv 3 (v x) t + iteratedDeriv 2 (v x) t -
          b / a * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
          c / a * Laplacian.laplacian (fun y ↦ v y t) x
          = (iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
              b * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
              c * Laplacian.laplacian (fun y ↦ v y t) x) / a := by field_simp
      _ = 0 := hdiv
  · intro h x hx t ht
    have h0 := h x hx t ht
    simp only [mul_zero, zero_mul, sub_zero, hcoeff] at h0
    have hmul := congrArg (fun z : ℝ ↦ a * z) h0
    simp only [mul_zero] at hmul
    calc
      iteratedDeriv 3 (v x) t + a * iteratedDeriv 2 (v x) t -
          b * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
          c * Laplacian.laplacian (fun y ↦ v y t) x
          = a * (1 / a * iteratedDeriv 3 (v x) t + iteratedDeriv 2 (v x) t -
              b / a * Laplacian.laplacian (fun y ↦ deriv (v y) t) x -
              c / a * Laplacian.laplacian (fun y ↦ v y t) x) := by field_simp
      _ = 0 := hmul

/-- For `a > 0`, positivity of `\kappa = \varkappa / a` is equivalent to the MGT subcriticality
condition `\varkappa = b - c / a > 0`. -/
theorem mgt_subcritical_iff_kappa_pos {a b c : ℝ} (ha : 0 < a) :
    0 < mgtStabilityNumber b c a / a ↔ 0 < mgtStabilityNumber b c a :=
  div_pos_iff_of_pos_right ha

end OrderOneAndMGT

/-! ### Non-degenerate joint Fourier-mode witnesses -/

section JointWitnesses

private lemma witness_deriv_heatFlux {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    deriv (witnessHeatFlux hN x) t = -witnessHeatFlux hN x t := by
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ := EuclideanSpace.single i₀ (1 : ℝ)
  have hgrad (s : ℝ) :
      witnessHeatFlux hN x s = (Real.exp (-s) * Real.sin (x i₀)) • e₀ := by
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y i₀) (innerSL ℝ e₀) x := by
      have hL : HasFDerivAt (innerSL ℝ e₀) (innerSL ℝ e₀) x := (innerSL ℝ e₀).hasFDerivAt
      refine hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [e₀, EuclideanSpace.inner_single_left]
    have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-s) * Real.cos (y i₀))
        ((Real.exp (-s) * (-Real.sin (x i₀))) • innerSL ℝ e₀) x := by
      have h0 := ((Real.hasDerivAt_cos (x i₀)).comp_hasFDerivAt x hcoord).const_mul
        (Real.exp (-s))
      exact h0.congr_fderiv (by rw [smul_smul])
    have hdual : (Real.exp (-s) * (-Real.sin (x i₀))) • innerSL ℝ e₀ =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
          ((Real.exp (-s) * (-Real.sin (x i₀))) • e₀) := by
      ext v
      simp [e₀, EuclideanSpace.inner_single_left]
    rw [hdual] at hcos
    have hg : gradient (fun y ↦ witnessThermalChain hN 0 y s) x =
        (Real.exp (-s) * (-Real.sin (x i₀))) • e₀ := by
      have hfun : (fun y ↦ witnessThermalChain hN 0 y s) =
          fun y ↦ Real.exp (-s) * Real.cos (y i₀) := by
        ext y
        simp [witnessThermalChain_apply, i₀]
      rw [hfun]
      simpa using hcos.hasGradientAt.gradient
    rw [witnessHeatFlux_apply, hg, ← neg_smul, mul_neg, neg_neg]
  have hd : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s) * Real.sin (x i₀)) • e₀)
      ((-Real.exp (-t) * Real.sin (x i₀)) • e₀) t := by
    have h1 := (((hasDerivAt_neg t).exp.mul_const (Real.sin (x i₀))).smul_const e₀)
    exact h1.congr_deriv (by ring_nf)
  have hfun : witnessHeatFlux hN x = fun s ↦ (Real.exp (-s) * Real.sin (x i₀)) • e₀ :=
    funext hgrad
  rw [hgrad t, hfun, hd.deriv]
  dsimp only
  rw [← neg_smul, neg_mul]

private lemma witness_gradient_chain {N : ℕ} (hN : 0 < N) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    gradient (fun y ↦ witnessThermalChain hN k y t) x =
      (-(-1 : ℝ) ^ k) • witnessHeatFlux hN x t := by
  have hfun : (fun y ↦ witnessThermalChain hN k y t) =
      fun y ↦ (-1 : ℝ) ^ k * witnessThermalChain hN 0 y t := by
    ext y
    simp only [witnessThermalChain_apply]
    ring
  rw [hfun, gradient_const_smul_real, witnessHeatFlux_apply]
  simp [neg_smul]

private lemma witness_deriv_chain {N : ℕ} (hN : 0 < N) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    deriv (witnessThermalChain hN k x) t = -witnessThermalChain hN k x t := by
  rw [witnessThermalChain_apply]
  have hfun : witnessThermalChain hN k x =
      fun s ↦ (-1 : ℝ) ^ k * Real.exp (-s) * Real.cos (x ⟨0, hN⟩) := by
    ext s
    rw [witnessThermalChain_apply]
  rw [hfun]
  have h1 := (((hasDerivAt_neg t).exp.const_mul ((-1 : ℝ) ^ k)).mul_const
    (Real.cos (x ⟨0, hN⟩)))
  rw [h1.deriv]
  dsimp only
  ring

private lemma witness_iteratedDeriv_chain {N : ℕ} (hN : 0 < N) (m k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    iteratedDeriv m (witnessThermalChain hN k x) t =
      (-1 : ℝ) ^ m * witnessThermalChain hN k x t := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    have hfun : deriv (witnessThermalChain hN k x) = -witnessThermalChain hN k x :=
      funext fun s ↦ witness_deriv_chain hN k x s
    rw [iteratedDeriv_succ', hfun, iteratedDeriv_neg, ih k, pow_succ]
    ring

/-- The Fourier-mode witness satisfies `FourierLawOn` with conductivity `κ = 1`. -/
theorem witness_fourierLawOn {N : ℕ} (hN : 0 < N) :
    FourierLawOn Set.univ Set.univ 1
      (witnessThermalChain hN 0) (witnessHeatFlux hN) := by
  rw [fourierLawOn_iff]
  intro x _ t _
  simp [witnessHeatFlux_apply]

/-- The Fourier-mode witness satisfies `HeatEqFourierOn` with conductivity `κ = 1`. -/
theorem witness_heatEqFourierOn {N : ℕ} (hN : 0 < N) :
    HeatEqFourierOn Set.univ Set.univ 1 (witnessThermalChain hN 0) :=
  heatEqFourierOn_of_fourierLawOn isOpen_univ
    (energyBalanceOn_witnessThermalChain hN) (witness_fourierLawOn hN)

/-- The Fourier-mode witness satisfies `ExponentialRelaxedFourierLawOn` with non-degenerate
parameters `ω = 1 / 2`, `ε = 1 / 2`, `κ = 2 / 3`. -/
theorem witness_exponentialRelaxedFourierLawOn {N : ℕ} (hN : 0 < N) :
    ExponentialRelaxedFourierLawOn Set.univ Set.univ (1 / 2) (1 / 2) (2 / 3)
      (witnessThermalChain hN 0) (witnessHeatFlux hN) := by
  rw [exponentialRelaxedFourierLawOn_iff]
  intro x _ t _
  have hderiv_u : (fun y ↦ deriv (witnessThermalChain hN 0 y) t) =
      fun y ↦ -witnessThermalChain hN 0 y t :=
    funext fun y ↦ witness_deriv_chain hN 0 y t
  rw [witness_deriv_heatFlux hN x t, hderiv_u, gradient_fun_neg,
    witness_gradient_chain hN 0 x t]
  simp only [pow_zero, neg_smul, smul_neg, sub_neg_eq_add]
  module

/-- The Fourier-mode witness satisfies `WeaklyStronglyDampedWaveEqOn` with non-degenerate
parameters `ω = 1 / 2`, `ε = 1 / 2`, `κ = 2 / 3`. -/
theorem witness_weaklyStronglyDampedWaveEqOn {N : ℕ} (hN : 0 < N) :
    WeaklyStronglyDampedWaveEqOn Set.univ Set.univ (1 / 2) (1 / 2) (2 / 3)
      (witnessThermalChain hN 0) :=
  weaklyStronglyDampedWaveEqOn_of_exponentialRelaxedFourierLawOn
    isOpen_univ isOpen_univ
    ((contDiff_witnessThermalChain hN 0).contDiffOn.of_le (by simp))
    ((contDiff_witnessHeatFlux hN).contDiffOn.of_le (by simp))
    (energyBalanceOn_witnessThermalChain hN)
    (witness_exponentialRelaxedFourierLawOn hN)

/-- The Fourier-mode witness satisfies `GreenNaghdiTypeIIILawOn` with strictly positive
conductivities `κ = 2` and `κ₁ = 1`. -/
theorem witness_greenNaghdiTypeIIILawOn {N : ℕ} (hN : 0 < N) :
    GreenNaghdiTypeIIILawOn Set.univ Set.univ 2 1
      (witnessThermalChain hN 0) (witnessThermalChain hN 1) (witnessHeatFlux hN) := by
  rw [greenNaghdiTypeIIILawOn_iff]
  intro x _ t _
  rw [witness_gradient_chain hN 0 x t, witness_gradient_chain hN 1 x t]
  simp only [pow_zero, pow_one, neg_neg, neg_smul, one_smul]
  module

/-- The Fourier-mode witness satisfies `StronglyDampedWaveEqGNOn` with strictly positive
conductivities `κ = 2` and `κ₁ = 1`. -/
theorem witness_stronglyDampedWaveEqGNOn {N : ℕ} (hN : 0 < N) :
    StronglyDampedWaveEqGNOn Set.univ Set.univ 2 1 (witnessThermalChain hN 1) :=
  stronglyDampedWaveEqGNOn_of_greenNaghdiTypeIIILawOn
    isOpen_univ isOpen_univ
    (fun t _ ↦ contDiffOn_space_slice
      ((contDiff_witnessThermalChain hN 0).contDiffOn.of_le (by simp)) (Set.mem_univ t))
    (fun t _ ↦ contDiffOn_space_slice
      ((contDiff_witnessThermalChain hN 1).contDiffOn.of_le (by simp)) (Set.mem_univ t))
    (fun x _ t _ ↦ (isThermalChainOn_iff.mp (isThermalChainOn_witnessThermalChain hN))
      0 x (Set.mem_univ x) t (Set.mem_univ t))
    (energyBalanceOn_witnessThermalChain hN)
    (witness_greenNaghdiTypeIIILawOn hN)

/-- The Fourier-mode witness satisfies `HeatLawOrderOneOn` with strictly positive parameters
`ω = 1 / 2`, `ε = 1 / 2`, `κ = 1`, `κ₁ = 1 / 2`. -/
theorem witness_heatLawOrderOneOn {N : ℕ} (hN : 0 < N) :
    HeatLawOrderOneOn Set.univ Set.univ (1 / 2) (1 / 2) 1 (1 / 2)
      (witnessThermalChain hN 1) (witnessHeatFlux hN) := by
  intro x _ t _
  have hd1 : (fun y ↦ deriv (witnessThermalChain hN 1 y) t) =
      fun y ↦ -witnessThermalChain hN 1 y t :=
    funext fun y ↦ witness_deriv_chain hN 1 y t
  have hd2 : (fun y ↦ iteratedDeriv 2 (witnessThermalChain hN 1 y) t) =
      fun y ↦ witnessThermalChain hN 1 y t := by
    ext y
    rw [witness_iteratedDeriv_chain hN 2 1 y t]
    norm_num
  rw [witness_deriv_heatFlux hN x t, hd1, hd2, gradient_fun_neg,
    witness_gradient_chain hN 1 x t]
  simp only [pow_one, neg_neg, one_smul, neg_smul, smul_neg, sub_neg_eq_add]
  module

/-- The Fourier-mode witness satisfies `MGTGeneralEqOn` with strictly positive parameters
`ω = 1 / 2`, `ε = 1 / 2`, `κ = 1`, `κ₁ = 1 / 2`. -/
theorem witness_mgtGeneralEqOn {N : ℕ} (hN : 0 < N) :
    MGTGeneralEqOn Set.univ Set.univ (1 / 2) (1 / 2) 1 (1 / 2)
      (witnessThermalChain hN 1) :=
  mgtGeneralEqOn_of_heatLawOrderOneOn
    isOpen_univ isOpen_univ
    ((contDiff_witnessThermalChain hN 0).contDiffOn.of_le (by simp))
    ((contDiff_witnessThermalChain hN 1).contDiffOn.of_le (by simp))
    ((contDiff_witnessHeatFlux hN).contDiffOn.of_le (by simp))
    (fun x _ t _ ↦ (isThermalChainOn_iff.mp (isThermalChainOn_witnessThermalChain hN))
      0 x (Set.mem_univ x) t (Set.mem_univ t))
    (energyBalanceOn_witnessThermalChain hN)
    (witness_heatLawOrderOneOn hN)

/-- The Fourier-mode witness satisfies the canonical subcritical MGT equation `MGTCanonicalEqOn`
with `a = 2`, `b = 3`, `c = 2` (stability number `mgtStabilityNumber 3 2 2 = 2 > 0`). -/
theorem witness_mgtCanonicalEqOn {N : ℕ} (hN : 0 < N) :
    MGTCanonicalEqOn Set.univ Set.univ 2 3 2 (witnessThermalChain hN 1) := by
  intro x _ t _
  have hd1 : (fun y ↦ deriv (witnessThermalChain hN 1 y) t) =
      fun y ↦ -witnessThermalChain hN 1 y t :=
    funext fun y ↦ witness_deriv_chain hN 1 y t
  rw [witness_iteratedDeriv_chain hN 3 1 x t, witness_iteratedDeriv_chain hN 2 1 x t,
    hd1, laplacian_fun_neg, laplacian_witnessThermalChain_eq hN 1 x t]
  ring

private lemma witness_gradient_zero_time_shift {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) (t s : ℝ) :
    gradient (fun y ↦ witnessThermalChain hN 0 y (t - s)) x =
      Real.exp s • gradient (fun y ↦ witnessThermalChain hN 0 y t) x := by
  have hfun : (fun y ↦ witnessThermalChain hN 0 y (t - s)) =
      fun y ↦ Real.exp s * witnessThermalChain hN 0 y t := by
    ext y
    simp only [witnessThermalChain_apply, pow_zero, one_mul]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun, gradient_const_smul_real]

private lemma witness_integral_exp_half_gradient {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    (∫ s in Set.Ioi 0,
        expMemoryKernel (1 / 2) s • gradient (fun y ↦ witnessThermalChain hN 0 y (t - s)) x) =
      (2 : ℝ) • gradient (fun y ↦ witnessThermalChain hN 0 y t) x := by
  have hfun :
      (fun s ↦ expMemoryKernel (1 / 2) s •
          gradient (fun y ↦ witnessThermalChain hN 0 y (t - s)) x) =
        fun s ↦ Real.exp ((-1 : ℝ) * s) •
          ((2 : ℝ) • gradient (fun y ↦ witnessThermalChain hN 0 y t) x) := by
    funext s
    rw [expMemoryKernel_apply, witness_gradient_zero_time_shift hN x t s, smul_smul, smul_smul]
    refine congrArg (fun c : ℝ ↦ c • gradient (fun y ↦ witnessThermalChain hN 0 y t) x) ?_
    calc
      (1 / 2 : ℝ)⁻¹ * Real.exp (-s / (1 / 2)) * Real.exp s
          = 2 * (Real.exp (-2 * s) * Real.exp s) := by ring_nf
      _ = 2 * Real.exp (-2 * s + s) := by rw [Real.exp_add]
      _ = Real.exp ((-1 : ℝ) * s) * 2 := by
          rw [mul_comm]
          congr 2
          ring
  rw [hfun, integral_smul_const, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]
  norm_num

/-- **Counterexample for the `\eqref{0mem}` source erratum (`main.tex:428-430`)**:
with `ω = 1 / 2 ∈ [0, 1)`, `κ = 1 > 0`, `κ₁ = 1 / 2 > 0`, `g = expMemoryKernel (1 / 2)`, and the
global smooth thermal chain
`(witnessThermalChain hN 0, witnessThermalChain hN 1, witnessHeatFlux hN)`
satisfying `\eqref{BASE}`, `\partial_t u_1 = u`, and `HeatLawOrderZeroMemOn`, the flux at
`x₀ = EuclideanSpace.single ⟨0, hN⟩ (π / 2)` and `t = 0` is nonzero, falsifying the literal
trailing `= 0.` printed in `main.tex:430`. -/
theorem erratum_orderZeroMem_counterexample {N : ℕ} (hN : 0 < N) :
    let g := expMemoryKernel (1 / 2)
    let x₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (⟨0, hN⟩ : Fin N) (Real.pi / 2)
    (0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
    (0 < (1 : ℝ)) ∧
    (0 < (1 / 2 : ℝ)) ∧
    IsMemoryKernel g ∧
    IsThermalChainOn Set.univ Set.univ (witnessThermalChain hN) ∧
    EnergyBalanceOn Set.univ Set.univ (witnessThermalChain hN 0) (witnessHeatFlux hN) ∧
    HeatLawOrderZeroMemOn Set.univ Set.univ (1 / 2) 1 (1 / 2) g
      (witnessThermalChain hN 0) (witnessThermalChain hN 1) (witnessHeatFlux hN) ∧
    witnessHeatFlux hN x₀ 0 ≠ 0 ∧
    ¬ (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin N))), ∀ t ∈ (Set.univ : Set ℝ),
        -((1 / 2 : ℝ) * 1) • gradient (fun y ↦ witnessThermalChain hN 0 y t) x -
          ((1 - (1 / 2 : ℝ)) * 1) •
            (∫ s in Set.Ioi 0, g s • gradient (fun y ↦ witnessThermalChain hN 0 y (t - s)) x) -
          (1 / 2 : ℝ) • gradient (fun y ↦ witnessThermalChain hN 1 y t) x = 0) := by
  intro g x₀
  have hlaw : HeatLawOrderZeroMemOn Set.univ Set.univ (1 / 2) 1 (1 / 2) g
      (witnessThermalChain hN 0) (witnessThermalChain hN 1) (witnessHeatFlux hN) := by
    rw [heatLawOrderZeroMemOn_iff]
    intro x _ t _
    rw [witness_integral_exp_half_gradient hN x t, witness_gradient_chain hN 0 x t,
      witness_gradient_chain hN 1 x t]
    simp only [pow_zero, pow_one, neg_neg, neg_smul, one_smul, smul_smul]
    module
  have hflux : witnessHeatFlux hN x₀ 0 ≠ 0 := by
    intro hzero
    let i₀ : Fin N := ⟨0, hN⟩
    let e₀ := EuclideanSpace.single i₀ (1 : ℝ)
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y i₀) (innerSL ℝ e₀) x₀ := by
      have hL : HasFDerivAt (innerSL ℝ e₀) (innerSL ℝ e₀) x₀ := (innerSL ℝ e₀).hasFDerivAt
      refine hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [e₀, EuclideanSpace.inner_single_left]
    have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ witnessThermalChain hN 0 y 0)
        ((-Real.sin (x₀ i₀)) • innerSL ℝ e₀) x₀ := by
      have hfun : (fun y ↦ witnessThermalChain hN 0 y 0) = fun y ↦ Real.cos (y i₀) := by
        ext y
        simp [witnessThermalChain_apply, i₀]
      rw [hfun]
      have h0 := (Real.hasDerivAt_cos (x₀ i₀)).comp_hasFDerivAt x₀ hcoord
      exact h0.congr_fderiv rfl
    have hdual : (-Real.sin (x₀ i₀)) • innerSL ℝ e₀ =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) ((-Real.sin (x₀ i₀)) • e₀) := by
      ext v
      simp [e₀, EuclideanSpace.inner_single_left]
    rw [hdual] at hcos
    have hq : witnessHeatFlux hN x₀ 0 = Real.sin (x₀ i₀) • e₀ := by
      have hg : gradient (fun y ↦ witnessThermalChain hN 0 y 0) x₀ =
          (-Real.sin (x₀ i₀)) • e₀ := by
        simpa using hcos.hasGradientAt.gradient
      rw [witnessHeatFlux_apply, hg, neg_smul, neg_neg]
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i₀) (hq.symm.trans hzero)
    have hx₀ : x₀ i₀ = Real.pi / 2 := by
      simp [x₀, i₀]
    simp only [PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply, ite_true, mul_one,
      PiLp.zero_apply, hx₀, Real.sin_pi_div_two] at hval
    exact one_ne_zero hval
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    isMemoryKernel_expMemoryKernel (by norm_num),
    isThermalChainOn_witnessThermalChain hN,
    energyBalanceOn_witnessThermalChain hN, hlaw, hflux, fun hlit ↦ hflux ?_⟩
  have h0 := hlit x₀ (Set.mem_univ x₀) 0 (Set.mem_univ 0)
  have h1 := (heatLawOrderZeroMemOn_iff.mp hlaw) x₀ (Set.mem_univ x₀) 0 (Set.mem_univ 0)
  rw [h0] at h1
  exact h1

end JointWitnesses

end HeatConduction

end Papers.arxiv_2207_01428

end
