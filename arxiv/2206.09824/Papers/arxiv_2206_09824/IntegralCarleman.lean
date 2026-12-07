module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09824.PointwiseCarlemanDefs
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen

import Papers.arxiv_2206_09824.PointwiseCarleman
import Papers.arxiv_2206_09824.SmoothDomainBridge
import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.Calculus.Gradient

/-!
# Integral Carleman Estimates and Boundary Observation Counterexamples

Establishes the fixed-$\beta$ pointwise Carleman estimate and the global integral Carleman
estimates with boundary Cauchy terms on smooth bounded domains $\Omega \subset \mathbb{R}^d$ in
all spatial dimensions $d \ge 1$, together with counterexamples when $\mathbf{x}_0 \in
\partial\Omega$ and the $A = \mathrm{Id}$ Laplacian bridge.

## Main declarations

* `corollary_3_1_fixed_beta_carleman`: fixed-$\beta$ pointwise Carleman estimate absorbing bounded
  radial powers $r(\mathbf{x})^{\beta+2}$, $r(\mathbf{x})^{-2\beta-2}$, and $\beta$ into
  $\lambda$-independent positive constants.
* `corollary_3_2_integral_carleman`: global integral Carleman estimate with boundary Cauchy terms
  for $C^2(\overline{\Omega})$ functions on smooth bounded domains ($d \ge 1$).
* `corollary_3_2_zero_cauchy_carleman`: homogeneous integral Carleman estimate when $u$ and
  $\nabla u$ vanish on $\partial \Omega$.
* `carlemanWeight_unbounded_of_mem_frontier`, `not_integrableOn_carlemanWeight_of_mem_frontier`,
  `not_theorem_3_1_at_frontier`: counterexamples showing why Sections 3–4 require
  $\mathbf{x}_0 \notin \overline{\Omega}$ rather than $\mathbf{x}_0 \in \mathbb{R}^d \setminus
  \Omega$.
* `identityEllipticMatrixField`, `identityEllipticMatrixField_elliptic`,
  `ellipticDivOp_identity_eq_laplacian`: uniform ellipticity and Laplacian reduction for
  $A = \mathrm{Id}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`):
* Section 3: Corollary 3.1 (`main.tex` lines 949–959) and Corollary 3.2
  (`main.tex` lines 962–985).

## Formalization Notes

* In `main.tex` lines 471, 1390, and 1411 (`arXiv:2206.09824v1`), Sections 3–4 assume
  $\mathbf{x}_0 \in \mathbb{R}^d \setminus \Omega$ while Remark 4.2 claims
  $e^{2\lambda r^{-\beta}}$ is bounded above and below by positive constants. When
  $\mathbf{x}_0 \in \partial\Omega \subset \mathbb{R}^d \setminus \Omega$,
  `carlemanWeight_unbounded_of_mem_frontier`, `not_integrableOn_carlemanWeight_of_mem_frontier`,
  and `not_theorem_3_1_at_frontier` show that $e^{2\lambda r^{-\beta}}$ is unbounded and
  non-integrable on $\Omega$ and Theorem 3.1 fails; hence $\mathbf{x}_0 \notin \overline{\Omega}$
  is required.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section Helpers

private lemma ic_integrable_volume_of_continuousOn_closure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (closure Ω)) :
    IntegrableOn g Ω volume :=
  (hg.integrableOn_compact hΩ.isBounded.isCompact_closure).mono_set subset_closure

end Helpers

/-! ### Fixed-$\beta$ Pointwise Carleman Estimate -/

section FixedBetaPointwise

variable {d : ℕ}

/-- Fixed-$\beta$ pointwise Carleman estimate: for fixed $\beta \ge \max\{\beta_0, 1\}$,
absorbing the bounded powers $r(\mathbf{x})^{\beta+2}$, $r(\mathbf{x})^{-2\beta-2}$, and $\beta$
into positive constants independent of $\lambda$ yields the pointwise Carleman inequality for all
$\lambda \ge \lambda_0$. -/
theorem corollary_3_1_fixed_beta_carleman
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {Λ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : EllipticMatrixField Ω Λ A) :
    ∃ β₀ > 0, ∀ {β : ℝ}, max β₀ 1 ≤ β →
      ∃ lam₀ > 0, ∃ C_div > 0, ∃ C_vol > 0, ∃ C_flux > 0,
      ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) →
      ∃ U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ 1 U ∧
        (∀ x ∈ closure Ω,
          carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 ≥
            C_div * TauCeti.PDE.divVec U x +
            C_vol * (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2 +
              lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)) ∧
        (∀ x ∈ closure Ω,
          ‖U x‖ ≤ C_flux * carlemanWeight lam β x₀ x *
            (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)) := by
  obtain ⟨β₀, hβ₀, C₁, hC₁, C₂, hC₂, hThm31⟩ :=
    theorem_3_1_pointwise_carleman hΩ_open hΩ_bdd hΩ_ne hx₀ hA
  refine ⟨β₀, hβ₀, fun {β} hβ ↦ ?_⟩
  have hβ_ge0 : β₀ ≤ β := (le_max_left _ _).trans hβ
  have hβ_ge1 : 1 ≤ β := (le_max_right _ _).trans hβ
  have hβ_pos : 0 < β := by linarith
  have hrmin_pos : 0 < domainRMin Ω x₀ := domainRMin_pos hΩ_bdd hΩ_ne hx₀
  let rmin := domainRMin Ω x₀
  let R := domainRMax Ω x₀
  have hR_pos : 0 < R := hrmin_pos.trans_le (domainRMin_le_domainRMax hΩ_bdd hΩ_ne x₀)
  have hR_pow_pos : 0 < R ^ (β + 2) := Real.rpow_pos_of_pos hR_pos (β + 2)
  have hR_neg_pos : 0 < R ^ (-2 * β - 2) := Real.rpow_pos_of_pos hR_pos (-2 * β - 2)
  have hrmin_neg_pos : 0 < rmin ^ (-2 * β - 2) := Real.rpow_pos_of_pos hrmin_pos (-2 * β - 2)
  let lam₀ : ℝ := max (2 * R ^ β) 1
  let C_div : ℝ := C₁ / R ^ (β + 2)
  let C_vol : ℝ := C₁ * min (R ^ (-2 * β - 2)) 1 / R ^ (β + 2)
  let C_flux : ℝ := C₂ * max (β ^ 3 * rmin ^ (-2 * β - 2)) β
  refine ⟨lam₀, by positivity, C_div, by positivity, C_vol, by positivity, C_flux,
    by positivity, fun {lam} hlam {u} hu ↦ ?_⟩
  have hlam_ge_R : 2 * R ^ β ≤ lam := (le_max_left _ _).trans hlam
  have hlam_ge1 : 1 ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨U, hU_cd, hpt, hfl⟩ := hThm31 hβ_ge0 hlam_ge_R hu
  refine ⟨U, hU_cd, ?_, ?_⟩
  · intro x hx
    have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
    have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
    have hr_le_R : carlemanRadius x₀ x ≤ R := le_domainRMax hΩ_bdd x₀ hx
    have hr_pow_le : (carlemanRadius x₀ x) ^ (β + 2) ≤ R ^ (β + 2) :=
      Real.rpow_le_rpow hr_pos.le hr_le_R (by linarith)
    have hr_neg_ge : R ^ (-2 * β - 2) ≤ (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
      have hexp : -2 * β - 2 = -(2 * β + 2) := by ring
      rw [hexp, Real.rpow_neg hR_pos.le, Real.rpow_neg hr_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr_pos (2 * β + 2))
        (Real.rpow_le_rpow hr_pos.le hr_le_R (by linarith))
    have hβ4_ge1 : 1 ≤ β ^ 4 := one_le_pow₀ hβ_ge1
    have hW_pos : 0 < carlemanWeight lam β x₀ x := carlemanWeight_pos lam β x₀ x
    have hlhs_le :
        (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
            |ellipticDivOp A u x| ^ 2 ≤
          R ^ (β + 2) * (carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2) := by
      calc (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
              |ellipticDivOp A u x| ^ 2
          = (carlemanRadius x₀ x) ^ (β + 2) *
              (carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2) := by ring
        _ ≤ R ^ (β + 2) * (carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2) :=
            mul_le_mul_of_nonneg_right hr_pow_le (by positivity)
    have hmin1 : min (R ^ (-2 * β - 2)) 1 ≤ (carlemanRadius x₀ x) ^ (-2 * β - 2) :=
      (min_le_left _ _).trans hr_neg_ge
    have hmin2 : min (R ^ (-2 * β - 2)) 1 ≤ 1 := min_le_right _ _
    have hterm_u :
        min (R ^ (-2 * β - 2)) 1 * (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2) ≤
          lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
            (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      have h1 : min (R ^ (-2 * β - 2)) 1 * 1 ≤
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * β ^ 4 :=
        mul_le_mul hmin1 hβ4_ge1 zero_le_one (Real.rpow_pos_of_pos hr_pos _).le
      calc min (R ^ (-2 * β - 2)) 1 * (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2)
          = (min (R ^ (-2 * β - 2)) 1 * 1) *
              (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2) := by ring
        _ ≤ ((carlemanRadius x₀ x) ^ (-2 * β - 2) * β ^ 4) *
              (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by ring
    have hterm_g :
        min (R ^ (-2 * β - 2)) 1 * (lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) ≤
          lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by
      have h1 : min (R ^ (-2 * β - 2)) 1 ≤ β := hmin2.trans hβ_ge1
      calc min (R ^ (-2 * β - 2)) 1 * (lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)
          ≤ β * (lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by ring
    have hrhs_ge :
        C₁ * (TauCeti.PDE.divVec U x +
          min (R ^ (-2 * β - 2)) 1 *
            (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2 +
              lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)) ≤
        R ^ (β + 2) * (carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2) := by
      have hsub :
          TauCeti.PDE.divVec U x +
            min (R ^ (-2 * β - 2)) 1 *
              (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2 +
                lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) ≤
          TauCeti.PDE.divVec U x +
            lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by
        linarith
      exact (mul_le_mul_of_nonneg_left hsub hC₁.le).trans ((hpt x hx).trans hlhs_le)
    rw [ge_iff_le]
    dsimp only [C_div, C_vol]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hR_pow_pos]
    calc C₁ * TauCeti.PDE.divVec U x +
          C₁ * min (R ^ (-2 * β - 2)) 1 *
            (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2 +
              lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)
        = C₁ * (TauCeti.PDE.divVec U x +
            min (R ^ (-2 * β - 2)) 1 *
              (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2 +
                lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)) := by ring
      _ ≤ R ^ (β + 2) * (carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2) := hrhs_ge
      _ = (carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2) * R ^ (β + 2) := by ring
  · intro x hx
    have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
    have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
    have hrmin_le : rmin ≤ carlemanRadius x₀ x := domainRMin_le x₀ hx
    have hr_neg_le : (carlemanRadius x₀ x) ^ (-2 * β - 2) ≤ rmin ^ (-2 * β - 2) := by
      have hexp : -2 * β - 2 = -(2 * β + 2) := by ring
      rw [hexp, Real.rpow_neg hr_pos.le, Real.rpow_neg hrmin_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hrmin_pos (2 * β + 2))
        (Real.rpow_le_rpow hrmin_pos.le hrmin_le (by linarith))
    have hW_pos : 0 < carlemanWeight lam β x₀ x := carlemanWeight_pos lam β x₀ x
    set M_f := max (β ^ 3 * rmin ^ (-2 * β - 2)) β
    have hMf1 : β ^ 3 * rmin ^ (-2 * β - 2) ≤ M_f := le_max_left _ _
    have hMf2 : β ≤ M_f := le_max_right _ _
    have h1 :
        lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 ≤
          M_f * (lam ^ 3 * |u x| ^ 2) := by
      have hc : β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) ≤ M_f :=
        (mul_le_mul_of_nonneg_left hr_neg_le (by positivity)).trans hMf1
      calc lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2
          = (β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2)) * (lam ^ 3 * |u x| ^ 2) := by ring
        _ ≤ M_f * (lam ^ 3 * |u x| ^ 2) := mul_le_mul_of_nonneg_right hc (by positivity)
    have h2 : lam * β * ‖gradient u x‖ ^ 2 ≤ M_f * (lam * ‖gradient u x‖ ^ 2) := by
      calc lam * β * ‖gradient u x‖ ^ 2
          = β * (lam * ‖gradient u x‖ ^ 2) := by ring
        _ ≤ M_f * (lam * ‖gradient u x‖ ^ 2) := mul_le_mul_of_nonneg_right hMf2 (by positivity)
    calc ‖U x‖
        ≤ C₂ * carlemanWeight lam β x₀ x *
            (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              lam * β * ‖gradient u x‖ ^ 2) := hfl x hx
      _ ≤ C₂ * carlemanWeight lam β x₀ x *
            (M_f * (lam ^ 3 * |u x| ^ 2) + M_f * (lam * ‖gradient u x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = C_flux * carlemanWeight lam β x₀ x *
            (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2) := by
          dsimp only [C_flux]; ring

end FixedBetaPointwise

/-! ### Corollary 3.2: Integral Carleman Estimates on Smooth Bounded Domains -/

section IntegralEstimate

variable {d : ℕ}

/-- Global integral Carleman estimate with boundary Cauchy terms on a smooth bounded domain
$\Omega \subset \mathbb{R}^d$ ($d \ge 1$), obtained by integrating the fixed-$\beta$ pointwise
Carleman estimate over $\Omega$ and applying the divergence boundary-norm estimate on
$\partial\Omega$. -/
theorem corollary_3_2_integral_carleman (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {Λ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : EllipticMatrixField Ω Λ A) :
    ∃ β₀ > 0, ∀ {β : ℝ}, max β₀ 1 ≤ β →
      ∃ lam₀ > 0, ∃ C_vol > 0, ∃ C_bdry > 0,
      ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) →
      ∫ x in Ω, carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 ≥
        C_vol * (∫ x in Ω, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)) -
        C_bdry * (∫ x, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)
          ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
  obtain ⟨A_ext, hA_ext_cd, hA_ext_nhds⟩ :=
    exists_global_contDiff_of_contDiffAt_closure hΩ.isBounded (ellipticMatrixField_iff.mp hA).2.1
  obtain ⟨β₀, hβ₀, hCor31⟩ :=
    corollary_3_1_fixed_beta_carleman hΩ.isOpen hΩ.isBounded hΩ_ne hx₀ hA
  refine ⟨β₀, hβ₀, fun {β} hβ ↦ ?_⟩
  obtain ⟨lam₀, hlam₀, C_div, hC_div, C_vol, hC_vol, C_flux, hC_flux, hpt_all⟩ := hCor31 hβ
  refine ⟨lam₀, hlam₀, C_vol, hC_vol, C_div * C_flux, by positivity,
    fun {lam} hlam {u} hu ↦ ?_⟩
  obtain ⟨U, hU_cd, hpt, hfl⟩ := hpt_all hlam hu
  obtain ⟨u_ext, hu_ext_cd, hu_ext_nhds⟩ :=
    exists_global_contDiff_of_contDiffAt_closure hΩ.isBounded hu
  -- Continuity on compact `closure Ω` for volume and surface integrability.
  have hW_cont : ContinuousOn (carlemanWeight lam β x₀) (closure Ω) := fun x hx ↦
    have hxne : x ≠ x₀ := fun h0 ↦ hx₀ (h0 ▸ hx)
    (contDiffAt_carlemanWeight lam β hxne).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (closure Ω) :=
    hu_ext_cd.continuous.continuousOn.congr fun x hx ↦ (hu_ext_nhds x hx).symm.eq_of_nhds
  have hgu_ext_cont : Continuous (gradient u_ext) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hu_ext_cd.continuous_fderiv (by decide))
  have hgu_cont : ContinuousOn (gradient u) (closure Ω) :=
    hgu_ext_cont.continuousOn.congr fun x hx ↦
      (gradient_eq_of_eventuallyEq (hu_ext_nhds x hx)).symm
  have hL_ext_cont : Continuous (ellipticDivOp A_ext u_ext) := by
    have hAgu_cd : ContDiff ℝ 1 (fun y ↦ A_ext y (gradient u_ext y)) :=
      (hA_ext_cd.of_le (by decide)).clm_apply (hu_ext_cd.gradient_right (by norm_num))
    have heq : ellipticDivOp A_ext u_ext =
        TauCeti.PDE.divVec (fun y ↦ A_ext y (gradient u_ext y)) :=
      funext (ellipticDivOp_apply A_ext u_ext)
    rw [heq]
    exact TauCeti.PDE.continuous_divVec hAgu_cd
  have hL_eq_closure : ∀ x ∈ closure Ω, ellipticDivOp A u x = ellipticDivOp A_ext u_ext x := by
    intro x hx
    rw [ellipticDivOp_apply, ellipticDivOp_apply]
    refine divVec_congr_nhds ?_
    have hu_nhds_grad : ∀ᶠ y in 𝓝 x, gradient u y = gradient u_ext y := by
      obtain ⟨s, hs_eq, hs_open, hx_s⟩ := _root_.eventually_nhds_iff.mp (hu_ext_nhds x hx)
      filter_upwards [hs_open.mem_nhds hx_s] with y hy
      exact (gradient_eq_of_eventuallyEq
        (Filter.eventually_of_mem (hs_open.mem_nhds hy) hs_eq)).symm
    exact (Filter.Eventually.and (hA_ext_nhds x hx) hu_nhds_grad).mono fun y ⟨hAy, hgy⟩ ↦ by
      dsimp only
      rw [← hAy, hgy]
  have hL_cont : ContinuousOn (ellipticDivOp A u) (closure Ω) :=
    hL_ext_cont.continuousOn.congr hL_eq_closure
  have hE_cont : ContinuousOn
      (fun x ↦ carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2))
      (closure Ω) :=
    hW_cont.mul ((continuousOn_const.mul (hu_cont.abs.pow 2)).add
      (continuousOn_const.mul (hgu_cont.norm.pow 2)))
  have hLHS_cont : ContinuousOn
      (fun x ↦ carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2) (closure Ω) :=
    hW_cont.mul (hL_cont.abs.pow 2)
  have hdivU_cont : ContinuousOn (TauCeti.PDE.divVec U) (closure Ω) :=
    (TauCeti.PDE.continuous_divVec hU_cd).continuousOn
  have hLHS_int : IntegrableOn
      (fun x ↦ carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2) Ω volume :=
    ic_integrable_volume_of_continuousOn_closure hΩ hLHS_cont
  have hE_vol_int : IntegrableOn
      (fun x ↦ carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2))
      Ω volume :=
    ic_integrable_volume_of_continuousOn_closure hΩ hE_cont
  have hdivU_int : IntegrableOn (TauCeti.PDE.divVec U) Ω volume :=
    ic_integrable_volume_of_continuousOn_closure hΩ hdivU_cont
  have hE_surf_int : Integrable
      (fun x ↦ carlemanWeight lam β x₀ x * (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2))
      (TauCeti.PDE.surfaceMeasure Ω) :=
    integrable_surface_of_continuousOn_closure_of_one_le hd hΩ hE_cont
  -- Volume integration of the pointwise Carleman inequality.
  have hvol_ineq :
      C_div * (∫ x in Ω, TauCeti.PDE.divVec U x) +
        C_vol * (∫ x in Ω, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)) ≤
      ∫ x in Ω, carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 := by
    have h1 :
        (∫ x in Ω, (C_div * TauCeti.PDE.divVec U x +
          C_vol * (carlemanWeight lam β x₀ x *
            (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)))) ≤
        ∫ x in Ω, carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 := by
      refine integral_mono_ae ((hdivU_int.const_mul C_div).add (hE_vol_int.const_mul C_vol))
        hLHS_int ?_
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hxΩ
      calc C_div * TauCeti.PDE.divVec U x +
            C_vol * (carlemanWeight lam β x₀ x *
              (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2))
          = C_div * TauCeti.PDE.divVec U x +
              C_vol * (lam ^ 3 * carlemanWeight lam β x₀ x * |u x| ^ 2 +
                lam * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) := by ring
        _ ≤ carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 := hpt x (subset_closure hxΩ)
    rw [integral_add (hdivU_int.const_mul C_div) (hE_vol_int.const_mul C_vol),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  -- Boundary flux norm estimate and Gauss–Green divergence lower bound on `divVec U`.
  have hU_norm_int : Integrable (fun x ↦ ‖U x‖) (TauCeti.PDE.surfaceMeasure Ω) :=
    integrable_surface_of_continuousOn_closure_of_one_le hd hΩ hU_cd.continuous.norm.continuousOn
  have hsurf_bound :
      (∫ x, ‖U x‖ ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤
      C_flux * (∫ x, carlemanWeight lam β x₀ x *
        (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hU_norm_int (hE_surf_int.const_mul C_flux) ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
    exact (hfl x (frontier_subset_closure hxF)).trans_eq (mul_assoc _ _ _)
  have hgg_lower := neg_integral_norm_surfaceMeasure_le_integral_divVec hd hΩ hU_cd
  have hdiv_lower :
      -C_flux * (∫ x, carlemanWeight lam β x₀ x *
        (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤
      ∫ x in Ω, TauCeti.PDE.divVec U x := by
    linarith
  have hdiv_scaled := mul_le_mul_of_nonneg_left hdiv_lower hC_div.le
  rw [ge_iff_le]
  linarith

/-- Homogeneous global integral Carleman estimate on a smooth bounded domain
$\Omega \subset \mathbb{R}^d$ ($d \ge 1$) when $u$ and $\nabla u$ vanish on $\partial\Omega$. -/
theorem corollary_3_2_zero_cauchy_carleman (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {Λ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : EllipticMatrixField Ω Λ A) :
    ∃ β₀ > 0, ∀ {β : ℝ}, max β₀ 1 ≤ β →
      ∃ lam₀ > 0, ∃ C_vol > 0,
      ∀ {lam : ℝ}, lam₀ ≤ lam →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) →
      (∀ x ∈ frontier Ω, u x = 0 ∧ gradient u x = 0) →
      ∫ x in Ω, carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 ≥
        C_vol * (∫ x in Ω, carlemanWeight lam β x₀ x *
          (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)) := by
  obtain ⟨β₀, hβ₀, hCor32⟩ := corollary_3_2_integral_carleman hd hΩ hΩ_ne hx₀ hA
  refine ⟨β₀, hβ₀, fun {β} hβ ↦ ?_⟩
  obtain ⟨lam₀, hlam₀, C_vol, hC_vol, C_bdry, _, hint⟩ := hCor32 hβ
  refine ⟨lam₀, hlam₀, C_vol, hC_vol, fun {lam} hlam {u} hu hbc ↦ ?_⟩
  have hbdry_zero :
      (∫ x, carlemanWeight lam β x₀ x *
        (lam ^ 3 * |u x| ^ 2 + lam * ‖gradient u x‖ ^ 2)
        ∂(TauCeti.PDE.surfaceMeasure Ω)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hxF
    obtain ⟨hu0, hgu0⟩ := hbc x hxF
    simp [hu0, hgu0]
  have h := hint hlam hu
  rw [hbdry_zero, mul_zero, sub_zero] at h
  exact h

end IntegralEstimate

/-! ### Counterexamples for Boundary Observation Points ($\mathbf{x}_0 \in \partial\Omega$) -/

section FrontierCounterexamples

private def ic_fin1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := EuclideanSpace.single 0 t
  invFun x := x 0
  map_add' a b := by ext i; rw [Subsingleton.elim i 0]; simp
  map_smul' c a := by ext i; rw [Subsingleton.elim i 0]; simp
  left_inv t := by simp
  right_inv x := by ext i; rw [Subsingleton.elim i 0]; simp
  norm_map' t := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp

private lemma ic_fin1Equiv_mem_ball_iff (t : ℝ) :
    ic_fin1Equiv t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔ |t| < 1 := by
  rw [Metric.mem_ball, dist_zero_right, ic_fin1Equiv.norm_map, Real.norm_eq_abs]

private lemma ic_carlemanRadius_fin1 (t : ℝ) :
    carlemanRadius (EuclideanSpace.single 0 (1 : ℝ)) (ic_fin1Equiv t) = |t - 1| := by
  have hsub : ic_fin1Equiv t - EuclideanSpace.single 0 (1 : ℝ) = ic_fin1Equiv (t - 1) := by
    rw [map_sub]; rfl
  rw [carlemanRadius_def, hsub, ic_fin1Equiv.norm_map, Real.norm_eq_abs]

/-- Counterexample showing that if $\mathbf{x}_0 \in \partial\Omega \subset \mathbb{R}^d \setminus
\Omega$, the Carleman weight $e^{2\lambda \|\mathbf{x} - \mathbf{x}_0\|^{-\beta}}$ is unbounded
above on $\Omega$ for every $\lambda > 0$ and $\beta > 0$ (refuting Remark 4.2 at `main.tex:1390`
under the literal $\mathbf{x}_0 \in \mathbb{R}^d \setminus \Omega$ assumption). -/
theorem carlemanWeight_unbounded_of_mem_frontier :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ Ω.Nonempty ∧
      x₀ ∉ Ω ∧ x₀ ∈ frontier Ω ∧
      ∀ {lam β : ℝ}, 0 < lam → 0 < β →
        ∀ M : ℝ, ∃ x ∈ Ω, M < carlemanWeight lam β x₀ x := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hΩ_sm : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
    TauCeti.PDE.isSmoothBoundedDomain_ball 0 one_pos
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self one_pos⟩
  have hx₀_not : x₀ ∉ Ω := by
    intro hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hn : ‖x₀‖ = 1 := by simp [x₀, PiLp.norm_single]
    linarith
  have hx₀_fr : x₀ ∈ frontier Ω := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right]
    simp [x₀, PiLp.norm_single]
  refine ⟨hΩ_sm, hΩ_ne, hx₀_not, hx₀_fr, fun {lam β} hlam hβ M ↦ ?_⟩
  let C : ℝ := max M 1 + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith [le_max_right M 1]
  have hM_lt_C : M < C := by dsimp [C]; linarith [le_max_left M 1]
  let A : ℝ := (2 * lam / C) ^ (1 / β)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (div_pos (by positivity) hC_pos) _
  let t : ℝ := min (1 / 2 : ℝ) (A / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_lt_A : t < A := (min_le_right _ _).trans_lt (half_lt_self hA_pos)
  refine ⟨ic_fin1Equiv (1 - t), ?_, ?_⟩
  · rw [ic_fin1Equiv_mem_ball_iff, abs_of_pos (by linarith)]
    linarith
  · have hrad : carlemanRadius x₀ (ic_fin1Equiv (1 - t)) = t := by
      rw [ic_carlemanRadius_fin1]
      have : (1 - t) - 1 = -t := by ring
      rw [this, abs_neg, abs_of_pos ht_pos]
    have ht_pow_lt : t ^ β < 2 * lam / C := by
      have h1 : t ^ β < A ^ β := Real.rpow_lt_rpow ht_pos.le ht_lt_A hβ
      have hA_eq : A ^ β = 2 * lam / C := by
        dsimp only [A]
        rw [← Real.rpow_mul (div_pos (by positivity) hC_pos).le, one_div_mul_cancel hβ.ne',
          Real.rpow_one]
      rwa [hA_eq] at h1
    have ht_pow_pos : 0 < t ^ β := Real.rpow_pos_of_pos ht_pos β
    have hC_lt_exp_arg : C < 2 * lam * t ^ (-β) := by
      rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, lt_div_iff₀ ht_pow_pos]
      have := mul_lt_mul_of_pos_left ht_pow_lt hC_pos
      rwa [mul_div_cancel₀ _ hC_pos.ne'] at this
    rw [carlemanWeight_def, hrad]
    have hexp := Real.add_one_le_exp (2 * lam * t ^ (-β))
    linarith

/-- Counterexample showing that if $\mathbf{x}_0 \in \partial\Omega \subset \mathbb{R}^d \setminus
\Omega$, the Carleman weight $e^{2\lambda \|\mathbf{x} - \mathbf{x}_0\|^{-\beta}}$ fails to be
integrable on $\Omega$ for every $\lambda > 0$ and $\beta > 0$ (so the Corollary 3.2 volume weight
and functional $J_{\lambda, \eta}(1)$ diverge). -/
theorem not_integrableOn_carlemanWeight_of_mem_frontier :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ Ω.Nonempty ∧
      x₀ ∉ Ω ∧ x₀ ∈ frontier Ω ∧
      ∀ {lam β : ℝ}, 0 < lam → 0 < β →
        ¬ IntegrableOn (carlemanWeight lam β x₀) Ω volume := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hΩ_sm : TauCeti.PDE.IsSmoothBoundedDomain Ω :=
    TauCeti.PDE.isSmoothBoundedDomain_ball 0 one_pos
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self one_pos⟩
  have hx₀_not : x₀ ∉ Ω := by
    intro hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hn : ‖x₀‖ = 1 := by simp [x₀, PiLp.norm_single]
    linarith
  have hx₀_fr : x₀ ∈ frontier Ω := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right]
    simp [x₀, PiLp.norm_single]
  refine ⟨hΩ_sm, hΩ_ne, hx₀_not, hx₀_fr, fun {lam β} hlam hβ hint ↦ ?_⟩
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (1 / β)
  have hn_beta : 1 ≤ (n : ℝ) * β := by
    have : 1 / β < (n : ℝ) := hn_gt
    exact ((div_lt_iff₀ hβ).mp this).le
  let c : ℝ := (2 * lam) ^ n / (n.factorial : ℝ)
  have hc_pos : 0 < c := by positivity
  have h_pt_lower : ∀ s ∈ Ioo (0 : ℝ) 1,
      c * (1 - s)⁻¹ ≤ carlemanWeight lam β x₀ (ic_fin1Equiv s) := by
    intro s hs
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
    have h1s_le1 : 1 - s ≤ 1 := by linarith [hs.1]
    have hrad : carlemanRadius x₀ (ic_fin1Equiv s) = 1 - s := by
      rw [ic_carlemanRadius_fin1, abs_of_neg (by linarith [hs.2]), neg_sub]
    have hpow_le : (1 - s) ^ (-1 : ℝ) ≤ (1 - s) ^ (-((n : ℝ) * β)) :=
      Real.rpow_le_rpow_of_exponent_ge h1s_pos h1s_le1 (by linarith)
    have hrpow_mul : ((1 - s) ^ (-β)) ^ n = (1 - s) ^ (-((n : ℝ) * β)) := by
      rw [← Real.rpow_natCast ((1 - s) ^ (-β)) n, ← Real.rpow_mul h1s_pos.le]
      congr 1; ring
    have hexp_ge := Real.pow_div_factorial_le_exp
      (2 * lam * (1 - s) ^ (-β)) (by positivity) n
    rw [carlemanWeight_def, hrad]
    calc c * (1 - s)⁻¹ = c * (1 - s) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ ≤ c * (1 - s) ^ (-((n : ℝ) * β)) := mul_le_mul_of_nonneg_left hpow_le hc_pos.le
      _ = (2 * lam * (1 - s) ^ (-β)) ^ n / (n.factorial : ℝ) := by
          dsimp only [c]; rw [← hrpow_mul, mul_pow]; ring
      _ ≤ Real.exp (2 * lam * (1 - s) ^ (-β)) := hexp_ge
  let J : ℝ := ∫ x in Ω, carlemanWeight lam β x₀ x
  have hJ_nn : 0 ≤ J := integral_nonneg fun x ↦ (carlemanWeight_pos lam β x₀ x).le
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * J / c)
  let I : ℕ → Set ℝ := fun k ↦ Ioo (1 - (1 / 2 : ℝ) ^ (k + 1)) (1 - (1 / 2 : ℝ) ^ (k + 2))
  have hI_lt : ∀ k : ℕ, 1 - (1 / 2 : ℝ) ^ (k + 1) < 1 - (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    have h1 : (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by ring
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith
  have hI_sub_Ioo : ∀ k : ℕ, I k ⊆ Ioo (0 : ℝ) 1 := fun k s hs ↦ by
    have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have h2_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI_disj : (Finset.range N : Set ℕ).Pairwise (Function.onFun Disjoint I) := by
    intro k₁ _ k₂ _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Set.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
      have hpow : (1 / 2 : ℝ) ^ (k₂ + 1) ≤ (1 / 2 : ℝ) ^ (k₁ + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [hs1.2, hs2.1]
    · refine Set.disjoint_left.mpr fun s hs1 hs2 ↦ ?_
      have hpow : (1 / 2 : ℝ) ^ (k₁ + 1) ≤ (1 / 2 : ℝ) ^ (k₂ + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith [hs1.1, hs2.2]
  let U_N : Set ℝ := ⋃ k ∈ Finset.range N, I k
  have hU_sub : ic_fin1Equiv '' U_N ⊆ Ω := by
    rintro x ⟨s, hs, rfl⟩
    obtain ⟨k, _, hsk⟩ := mem_iUnion₂.mp hs
    have hs01 := hI_sub_Ioo k hsk
    rw [ic_fin1Equiv_mem_ball_iff, abs_of_pos hs01.1]
    exact hs01.2
  have hg_img_int : IntegrableOn (carlemanWeight lam β x₀) (ic_fin1Equiv '' U_N) volume :=
    hint.mono_set hU_sub
  have hg_U_int_each : ∀ k ∈ Finset.range N,
      IntegrableOn (fun s ↦ carlemanWeight lam β x₀ (ic_fin1Equiv s)) (I k) volume := by
    intro k _
    refine (ContinuousOn.integrableOn_compact isCompact_Icc (f := fun s ↦
      carlemanWeight lam β x₀ (ic_fin1Equiv s)) ?_).mono_set Ioo_subset_Icc_self
    intro s hs
    have hs1 : s ≠ 1 := by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
      linarith [hs.2]
    have hxne : ic_fin1Equiv s ≠ x₀ := by
      intro heq
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
      have h1 : s = 1 := by simpa [ic_fin1Equiv, x₀] using h0
      exact hs1 h1
    exact ((contDiffAt_carlemanWeight lam β hxne).continuousAt.comp
      ic_fin1Equiv.continuous.continuousAt).continuousWithinAt
  have hg_U_int :
      IntegrableOn (fun s ↦ carlemanWeight lam β x₀ (ic_fin1Equiv s)) U_N volume :=
    integrableOn_finset_iUnion.mpr hg_U_int_each
  have hpre_U : ic_fin1Equiv ⁻¹' (ic_fin1Equiv '' U_N) = U_N :=
    Set.preimage_image_eq U_N ic_fin1Equiv.injective
  have h_sum_eq : (∑ k ∈ Finset.range N, (c / 2)) ≤ J := by
    have h_each : ∀ k ∈ Finset.range N,
        c / 2 ≤ ∫ s in I k, carlemanWeight lam β x₀ (ic_fin1Equiv s) := by
      intro k hk
      have h_int_const :
          ∫ _s in I k, (c * (2 : ℝ) ^ (k + 1)) = c / 2 := by
        dsimp only [I]
        rw [setIntegral_const, Real.volume_real_Ioo_of_le (hI_lt k).le, smul_eq_mul]
        have hdiff : (1 - (1 / 2 : ℝ) ^ (k + 2)) - (1 - (1 / 2 : ℝ) ^ (k + 1)) =
            (1 / 2 : ℝ) ^ (k + 2) := by ring
        rw [hdiff]
        calc (1 / 2 : ℝ) ^ (k + 2) * (c * 2 ^ (k + 1))
            = c * ((1 / 2 : ℝ) * (((1 / 2 : ℝ) * 2) ^ (k + 1))) := by
              rw [mul_pow]; ring
          _ = c / 2 := by ring
      have h_mono :
          ∫ _s in I k, (c * (2 : ℝ) ^ (k + 1)) ≤
            ∫ s in I k, carlemanWeight lam β x₀ (ic_fin1Equiv s) := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (hg_U_int_each k hk) measurableSet_Ioo fun s hs ↦ ?_
        have h1s_pos : 0 < 1 - s := sub_pos.mpr (hI_sub_Ioo k hs).2
        have h1s_lt : 1 - s < (1 / 2 : ℝ) ^ (k + 1) := by linarith [hs.1]
        have hinv_gt : (2 : ℝ) ^ (k + 1) ≤ (1 - s)⁻¹ := by
          have hpow_eq : (2 : ℝ) ^ (k + 1) = ((1 / 2 : ℝ) ^ (k + 1))⁻¹ := by
            rw [one_div, inv_pow, inv_inv]
          rw [hpow_eq]
          exact inv_anti₀ h1s_pos h1s_lt.le
        exact (mul_le_mul_of_nonneg_left hinv_gt hc_pos.le).trans
          (h_pt_lower s (hI_sub_Ioo k hs))
      linarith
    have h_union :
        ∫ s in U_N, carlemanWeight lam β x₀ (ic_fin1Equiv s) =
          ∑ k ∈ Finset.range N, ∫ s in I k, carlemanWeight lam β x₀ (ic_fin1Equiv s) :=
      integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioo)
        hI_disj hg_U_int_each
    have h_img_eq :
        ∫ x in ic_fin1Equiv '' U_N, carlemanWeight lam β x₀ x =
          ∫ s in U_N, carlemanWeight lam β x₀ (ic_fin1Equiv s) := by
      have hpre := (ic_fin1Equiv.measurePreserving.setIntegral_preimage_emb
        ic_fin1Equiv.toHomeomorph.isClosedEmbedding.measurableEmbedding
        (carlemanWeight lam β x₀) (ic_fin1Equiv '' U_N)).symm
      rwa [hpre_U] at hpre
    have h_le_J : ∫ x in ic_fin1Equiv '' U_N, carlemanWeight lam β x₀ x ≤ J :=
      setIntegral_mono_set hint (Eventually.of_forall fun x ↦ (carlemanWeight_pos _ _ _ _).le)
        (Eventually.of_forall fun x hx ↦ hU_sub hx)
    calc ∑ k ∈ Finset.range N, (c / 2)
        ≤ ∑ k ∈ Finset.range N, ∫ s in I k, carlemanWeight lam β x₀ (ic_fin1Equiv s) :=
          Finset.sum_le_sum h_each
      _ = ∫ x in ic_fin1Equiv '' U_N, carlemanWeight lam β x₀ x := by rw [← h_union, h_img_eq]
      _ ≤ J := h_le_J
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_sum_eq
  have : (N : ℝ) ≤ 2 * J / c := by
    rw [le_div_iff₀ hc_pos]
    linarith
  linarith

/-- Counterexample showing that Theorem 3.1 itself fails on
$\Omega = B(0, 1) \subset \mathbb{R}^1$ when $\mathbf{x}_0 = 1 \in \partial\Omega \subset
\mathbb{R}^1 \setminus \Omega$, even for $A = \mathrm{Id}$ and $u \equiv 1$. -/
theorem not_theorem_3_1_at_frontier :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    TauCeti.PDE.IsSmoothBoundedDomain Ω ∧ Ω.Nonempty ∧
      x₀ ∉ Ω ∧ x₀ ∈ frontier Ω ∧
      ¬ (∃ β₀ > 0, ∃ C₁ > 0, ∀ {β : ℝ}, β₀ ≤ β →
        ∀ {lam : ℝ}, 2 * (domainRMax Ω x₀) ^ β ≤ lam →
        ∀ {u : EuclideanSpace ℝ (Fin 1) → ℝ}, (∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) →
        ∃ U : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
          ContDiff ℝ 1 U ∧
          (∀ x ∈ closure Ω,
            (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
              |ellipticDivOp (fun _ ↦ ContinuousLinearMap.id ℝ _) u x| ^ 2 ≥
            C₁ * (TauCeti.PDE.divVec U x +
              lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
                (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2))) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  obtain ⟨hΩ_sm, hΩ_ne, hx₀_not, hx₀_fr, hunb⟩ := carlemanWeight_unbounded_of_mem_frontier
  refine ⟨hΩ_sm, hΩ_ne, hx₀_not, hx₀_fr, ?_⟩
  rintro ⟨β₀, hβ₀, C₁, hC₁, hThm⟩
  let β : ℝ := max β₀ 1
  have hβ_ge0 : β₀ ≤ β := le_max_left _ _
  have hβ_pos : 0 < β := by positivity
  let lam : ℝ := max (2 * (domainRMax Ω x₀) ^ β) 1
  have hlam_ge : 2 * (domainRMax Ω x₀) ^ β ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := by positivity
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  obtain ⟨U, hU_cd, hpt⟩ := hThm hβ_ge0 hlam_ge (fun _ _ ↦ contDiff_const.contDiffAt)
  obtain ⟨M_U, hM_U⟩ := hΩ_sm.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (TauCeti.PDE.continuous_divVec hU_cd).continuousOn
  have hM_U_nn : 0 ≤ M_U := (norm_nonneg _).trans (hM_U 0 (subset_closure (Metric.mem_ball_self
    one_pos)))
  let c₀ : ℝ := lam ^ 3 * β ^ 4 * (2 : ℝ) ^ (-2 * β - 2)
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨x, hxΩ, hx_gt⟩ := hunb hlam_pos hβ_pos (M_U / c₀ + 1)
  have hxcl : x ∈ closure Ω := subset_closure hxΩ
  have hpt_x := hpt x hxcl
  have hgu0 : gradient u x = 0 := by simp [u]
  have hdiv0 : ellipticDivOp (fun _ ↦ ContinuousLinearMap.id ℝ _) u x = 0 := by
    rw [ellipticDivOp_apply]
    have heq : (fun y ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) (gradient u y)) =
        gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) := by
      ext y i; simp [u]
    rw [heq, TauCeti.PDE.divVec_gradient_eq_laplacian contDiff_const.contDiffAt,
      InnerProductSpace.laplacian_const]
    rfl
  have hrad_pos : 0 < carlemanRadius x₀ x := by
    refine carlemanRadius_pos ?_
    rintro rfl
    exact hx₀_not hxΩ
  have hrad_le2 : carlemanRadius x₀ x ≤ 2 := by
    have hx_lt1 : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hxΩ
    have hx₀_eq1 : ‖x₀‖ = 1 := by simp [x₀, PiLp.norm_single]
    calc carlemanRadius x₀ x = ‖x - x₀‖ := rfl
      _ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
      _ ≤ 2 := by linarith
  have hr_neg_ge : (2 : ℝ) ^ (-2 * β - 2) ≤ (carlemanRadius x₀ x) ^ (-2 * β - 2) :=
    Real.rpow_le_rpow_of_nonpos hrad_pos hrad_le2 (by linarith)
  have hdivU_le : -M_U ≤ TauCeti.PDE.divVec U x := by
    have h1 := neg_abs_le (TauCeti.PDE.divVec U x)
    have h2 := Real.norm_eq_abs (TauCeti.PDE.divVec U x) ▸ hM_U x hxcl
    linarith
  have hW_pos : 0 < carlemanWeight lam β x₀ x := carlemanWeight_pos lam β x₀ x
  rw [hdiv0, hgu0] at hpt_x
  simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    abs_one, one_pow, mul_one, norm_zero, ge_iff_le] at hpt_x
  have h_core : TauCeti.PDE.divVec U x +
      lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x * (carlemanRadius x₀ x) ^ (-2 * β - 2) ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith) hC₁
  have hc₀_le : c₀ * carlemanWeight lam β x₀ x ≤ M_U := by
    have hmul : c₀ * carlemanWeight lam β x₀ x ≤
        lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
      dsimp only [c₀]
      calc lam ^ 3 * β ^ 4 * (2 : ℝ) ^ (-2 * β - 2) * carlemanWeight lam β x₀ x
          = (lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x) * (2 : ℝ) ^ (-2 * β - 2) := by ring
        _ ≤ (lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x) *
            (carlemanRadius x₀ x) ^ (-2 * β - 2) :=
            mul_le_mul_of_nonneg_left hr_neg_ge (by positivity)
    linarith
  have hx_le : carlemanWeight lam β x₀ x ≤ M_U / c₀ :=
    (le_div_iff₀ hc₀_pos).mpr (by linarith)
  linarith

end FrontierCounterexamples

/-! ### Identity Matrix Field ($A = \mathrm{Id}$) -/

section IdentityMatrixField

variable {d : ℕ}

/-- Constant identity matrix field $A(\mathbf{x}) = \mathrm{Id}_{\mathbb{R}^d}$. -/
def identityEllipticMatrixField (d : ℕ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))

/-- `identityEllipticMatrixField d` is uniformly elliptic with ellipticity constant $\Lambda = 1$.
-/
theorem identityEllipticMatrixField_elliptic (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    EllipticMatrixField Ω 1 (identityEllipticMatrixField d) := by
  rw [ellipticMatrixField_iff]
  refine ⟨zero_lt_one, fun _ _ ↦ contDiff_const.contDiffAt,
    fun _ _ ξ η ↦ by simp [identityEllipticMatrixField], fun _ _ ξ ↦ ?_⟩
  simp [identityEllipticMatrixField]

/-- For $A = \mathrm{Id}$, `ellipticDivOp` agrees with the classical Laplacian $\Delta u$. -/
theorem ellipticDivOp_identity_eq_laplacian
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) :
    ellipticDivOp (identityEllipticMatrixField d) u x = Laplacian.laplacian u x := by
  rw [ellipticDivOp_apply]
  dsimp [identityEllipticMatrixField]
  exact TauCeti.PDE.divVec_gradient_eq_laplacian hu

end IdentityMatrixField

end Papers.arxiv_2206_09824
