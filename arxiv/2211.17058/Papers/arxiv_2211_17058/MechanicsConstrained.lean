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

public import Papers.arxiv_2211_17058.MechanicsFirstVariation

import PaperLib.Analysis.Variational.SmoothCutoffTrace
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Vakonomic and Lagrange-Multiplier Herglotz Mechanics

Formalization of Section 2.2 of *The Herglotz variational principle for dissipative field
theories* (`arXiv:2211.17058`, lines 377–473) on smooth configuration manifolds `Q`, building on
the bijection `implicitToVakonomicEquiv`, Banach Lagrange multiplier Theorem 2.3, and first-
variation formulas in `MechanicsFirstVariation.lean`, proved under standard Lean axioms:

1. Augmented Lagrangian `augmentedMechanicsL` and augmented action functional
   `augmentedActionFunctional` (`main.tex:446-451`).
2. Multiplier Euler–Lagrange and natural boundary characterization
   `isMultiplierStationaryMech_iff_eulerLagrange`, explicit positive multiplier
   `herglotzMultiplier`, and existence equivalence `herglotz_iff_exists_multiplier_mech`
   (`main.tex:453-472`).
3. Theorem 2.2 (`\label{thm:Herglotz_principle_constrained}`, `main.tex:409-473`):
   `herglotz_principle_vakonomic` and canonical-flow form `herglotz_principle_vakonomic_ode`.

## Main declarations

* `Papers.arxiv_2211_17058.augmentedMechanicsL`,
  `Papers.arxiv_2211_17058.augmentedActionFunctional`,
  `Papers.arxiv_2211_17058.IsMultiplierStationaryMech`,
  `Papers.arxiv_2211_17058.herglotzMultiplier`,
  `Papers.arxiv_2211_17058.isMultiplierStationaryMech_iff_eulerLagrange`,
  `Papers.arxiv_2211_17058.herglotz_iff_exists_multiplier_mech`,
  `Papers.arxiv_2211_17058.herglotz_principle_vakonomic`,
  `Papers.arxiv_2211_17058.herglotz_principle_vakonomic_ode`.

## Source correspondence

* Section 2.2 (`\label{subs:mechanicsLagMult}`, Theorem 2.2
  `\label{thm:Herglotz_principle_constrained}`, `main.tex:409-473`).
-/

public section

namespace Papers.arxiv_2211_17058

open Bundle ContinuousLinearMap Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

private lemma Icc_zero_one_subset_neg_one_two : Icc (0 : ℝ) 1 ⊆ Icc (-1) 2 :=
  fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma contMDiff_prod_id :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ ↦ p) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.prodMk
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff

private lemma contDiff_L_comp_unc {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
    [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
    [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
    {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {C : ℝ → ℝ → Q} (hC : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) IQ ∞ (uncurry C))
    {Z : ℝ → ℝ → ℝ} (hZ : ContDiff ℝ ∞ (uncurry Z)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ L (tangentLift IQ (C p.1) p.2, Z p.1 p.2)) :=
  contMDiff_iff_contDiff.mp
    (hL.comp (((contMDiff_tangentLift_unc IQ hC).comp contMDiff_prod_id).prodMk hZ.contMDiff))

/-! ### 4. Augmented Lagrangian, Multiplier ODE, and Theorem 2.2 (`main.tex:409-473`) -/

section MultiplierHerglotz

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  [TopologicalSpace Q] [ChartedSpace HQ Q]

/-- Augmented Herglotz Lagrangian `L_λ(v, z, ż, t) := ż - λ(t) ϕ_L(v, z, ż)` (`main.tex:450`). -/
def augmentedMechanicsL (L : TangentBundle IQ Q × ℝ → ℝ) (lam : ℝ → ℝ)
    (v : TangentBundle IQ Q) (z zdot t : ℝ) : ℝ := zdot - lam t * constraintPhiL IQ L v z zdot

theorem augmentedMechanicsL_def (L : TangentBundle IQ Q × ℝ → ℝ) (lam : ℝ → ℝ) :
    augmentedMechanicsL IQ L lam =
      fun v z zdot t ↦ zdot - lam t * constraintPhiL IQ L v z zdot := by rfl

@[simp, grind =]
theorem augmentedMechanicsL_apply (L : TangentBundle IQ Q × ℝ → ℝ) (lam : ℝ → ℝ)
    (v : TangentBundle IQ Q) (z zdot t : ℝ) :
    augmentedMechanicsL IQ L lam v z zdot t = zdot - lam t * (zdot - L (v, z)) := by
  simp [augmentedMechanicsL]

/-- Augmented action functional `𝒜̃_λ(c, ζ)` (`main.tex:446`). -/
noncomputable def augmentedActionFunctional (L : TangentBundle IQ Q × ℝ → ℝ) (lam : ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, augmentedMechanicsL IQ L lam (tangentLift IQ c t) (ζ t) (deriv ζ t) t

theorem augmentedActionFunctional_def (L : TangentBundle IQ Q × ℝ → ℝ) (lam : ℝ → ℝ) :
    augmentedActionFunctional IQ L lam = fun c ζ ↦ ∫ t in (0 : ℝ)..1,
      (deriv ζ t - lam t * constraintPhiL IQ L (tangentLift IQ c t) (ζ t) (deriv ζ t)) := by rfl

@[simp, grind =]
theorem augmentedActionFunctional_apply (L : TangentBundle IQ Q × ℝ → ℝ) (lam : ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) :
    augmentedActionFunctional IQ L lam c ζ =
      ∫ t in (0 : ℝ)..1, (deriv ζ t - lam t * (deriv ζ t - L (tangentLift IQ c t, ζ t))) := by
  simp [augmentedActionFunctional]

/-- Unconstrained stationarity of `augmentedActionFunctional IQ L lam` at `(c, ζ)`. -/
def IsMultiplierStationaryMech (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ lam : ℝ → ℝ) :
    Prop :=
  ∀ (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ), IsExtendedVariation IQ c ζ C Z →
    deriv (fun s ↦ augmentedActionFunctional IQ L lam (C s) (Z s)) 0 = 0

theorem isMultiplierStationaryMech_def (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ lam : ℝ → ℝ) :
    IsMultiplierStationaryMech IQ L c ζ lam =
      (∀ (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ), IsExtendedVariation IQ c ζ C Z →
        deriv (fun s ↦ augmentedActionFunctional IQ L lam (C s) (Z s)) 0 = 0) := by rfl

@[simp, grind =]
theorem isMultiplierStationaryMech_iff (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ lam : ℝ → ℝ) :
    IsMultiplierStationaryMech IQ L c ζ lam ↔
      ∀ (C : ℝ → ℝ → Q) (Z : ℝ → ℝ → ℝ), IsExtendedVariation IQ c ζ C Z →
        deriv (fun s ↦ augmentedActionFunctional IQ L lam (C s) (Z s)) 0 = 0 := by rfl

/-- Explicit positive Herglotz multiplier `λ(t) := exp(∫_t^1 (∂L / ∂z)(c τ, ċ τ, ζ τ) dτ)`. -/
noncomputable def herglotzMultiplier (L : TangentBundle IQ Q × ℝ → ℝ)
    (c : ℝ → Q) (ζ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ τ in t..(1 : ℝ), partialZ IQ L (tangentLift IQ c τ) (ζ τ))

theorem herglotzMultiplier_def (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) :
    herglotzMultiplier IQ L c ζ =
      fun t ↦ Real.exp (∫ τ in t..(1 : ℝ), partialZ IQ L (tangentLift IQ c τ) (ζ τ)) := by rfl

@[simp, grind =]
theorem herglotzMultiplier_apply (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (t : ℝ) :
    herglotzMultiplier IQ L c ζ t =
      Real.exp (∫ τ in t..(1 : ℝ), partialZ IQ L (tangentLift IQ c τ) (ζ τ)) := by rfl

@[grind =]
theorem herglotzMultiplier_one (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ) :
    herglotzMultiplier IQ L c ζ 1 = 1 := by simp

theorem herglotzMultiplier_pos (L : TangentBundle IQ Q × ℝ → ℝ) (c : ℝ → Q) (ζ : ℝ → ℝ)
    (t : ℝ) : 0 < herglotzMultiplier IQ L c ζ t := Real.exp_pos _

section WithManifoldMultiplier
variable [IsManifold IQ ∞ Q]

private lemma hasDerivAt_integral_to_one {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun t ↦ ∫ τ in t..(1 : ℝ), g τ) ∧
      ∀ t : ℝ, HasDerivAt (fun r ↦ ∫ τ in r..(1 : ℝ), g τ) (-g t) t := by
  let J : ℝ → ℝ := fun t ↦ ∫ τ in t..(1 : ℝ), g τ
  have hJ_eq : J = fun t ↦ (∫ τ in (0 : ℝ)..1, g τ) - ∫ τ in (0 : ℝ)..t, g τ := funext fun t ↦ by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hg.continuous.intervalIntegrable (μ := volume) 0 t)
      (hg.continuous.intervalIntegrable (μ := volume) t 1)]
  have hJ_deriv (t : ℝ) : HasDerivAt J (-g t) t := by
    have hr := intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable (μ := volume) 0 t)
      (hg.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuous.continuousAt
    rw [hJ_eq]; exact ((hasDerivAt_const t _).sub hr).congr_deriv (zero_sub (g t))
  refine ⟨contDiff_infty.mpr fun n ↦ ?_, hJ_deriv⟩
  cases n with
  | zero =>
    exact contDiff_zero.mpr (Differentiable.continuous fun t ↦ (hJ_deriv t).differentiableAt)
  | succ n =>
    exact contDiff_iff_contDiffAt.mpr fun t ↦ contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (-g x),
        ⟨univ, Filter.univ_mem, fun x _ ↦ (hJ_deriv x).hasFDerivAt⟩,
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
          (ContinuousLinearMap.id ℝ ℝ)).contDiff.contDiffAt.comp t
            (hg.neg.of_le (by simp)).contDiffAt⟩

private lemma contDiff_and_hasDerivAt_herglotzMultiplier {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (herglotzMultiplier IQ L c ζ) ∧
      ∀ t : ℝ, HasDerivAt (herglotzMultiplier IQ L c ζ)
        (-herglotzMultiplier IQ L c ζ t * partialZ IQ L (tangentLift IQ c t) (ζ t)) t := by
  obtain ⟨hJ_cd, hJ_deriv⟩ := hasDerivAt_integral_to_one (contDiff_partialZ_along IQ hL hc hζ)
  exact ⟨Real.contDiff_exp.comp hJ_cd, fun t ↦
    ((hJ_deriv t).exp).congr_deriv (by rw [herglotzMultiplier_apply]; ring)⟩

section BoundarylessMultiplier
variable [IQ.Boundaryless]

private lemma hasDerivAt_augmentedActionFunctional {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam)
    {C : ℝ → ℝ → Q} {Z : ℝ → ℝ → ℝ} (hCZ : IsExtendedVariation IQ c ζ C Z) :
    HasDerivAt (fun s ↦ augmentedActionFunctional IQ L lam (C s) (Z s))
      ((1 - lam 1) * deriv (fun s ↦ Z s 1) 0 +
        (∫ t in (0 : ℝ)..1,
          (deriv lam t + lam t * partialZ IQ L (tangentLift IQ c t) (ζ t)) *
            deriv (fun s ↦ Z s t) 0) +
        ∫ t in (0 : ℝ)..1,
          -(deriv lam t * variationMomentumPairing IQ L c ζ C t +
            lam t * (chartEulerLagrangeLHS IQ L c ζ (c t) t)
              ((trivializationAt EQ (TangentSpace IQ) (c t)
                (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2))) 0 := by
  rcases (isExtendedVariation_iff IQ c ζ C Z).mp hCZ with ⟨hC_fix, hZ, _, hZs0⟩
  rcases (isFixedEndpointVariation_iff IQ c C).mp hC_fix with ⟨hC, _, _, _⟩
  let G : ℝ × ℝ → ℝ := fun p ↦ L (tangentLift IQ (C p.1) p.2, Z p.1 p.2)
  have hG_cd : ContDiff ℝ ∞ G := contDiff_L_comp_unc IQ hL hC hZ
  let H₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (uncurry Z) p (0, 1)
  have hH₁_cd : ContDiff ℝ ∞ H₁ := (hZ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hH₁_eq (s t : ℝ) : H₁ (s, t) = deriv (Z s) t :=
    ((hZ.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
      (((hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)).hasDerivAt.congr_deriv
        (by ext <;> simp))).deriv.symm
  let w₁ : ℝ → ℝ := fun t ↦ 1 - lam t
  have hw₁_cont : Continuous w₁ := (continuous_const (y := (1 : ℝ))).sub hlam.continuous
  rw [show (fun s ↦ augmentedActionFunctional IQ L lam (C s) (Z s)) =
      fun s ↦ (∫ t in (0 : ℝ)..1, w₁ t * H₁ (s, t)) + ∫ t in (0 : ℝ)..1, lam t * G (s, t) from
    funext fun s ↦ by
      rw [augmentedActionFunctional_apply, ← intervalIntegral.integral_add (a := 0) (b := 1)
        (μ := volume) (f := fun t ↦ w₁ t * H₁ (s, t)) (g := fun t ↦ lam t * G (s, t))
        ((hw₁_cont.mul (hH₁_cd.continuous.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)
        ((hlam.continuous.mul (hG_cd.continuous.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [G, w₁]; rw [hH₁_eq s t]; ring]
  have hd1_raw := hasDerivAt_weighted_unit_integral hw₁_cont.continuousOn (hH₁_cd.of_le (by simp))
  let δz : ℝ → ℝ := fun t ↦ deriv (fun s ↦ Z s t) 0
  have hδz_cd : ContDiff ℝ ∞ δz := contDiff_iff_contDiffAt.mpr fun t ↦
    TauCeti.contDiffAt_deriv_slice_left (n := ∞) (by simpa using hZ.contDiffAt)
  have hδz0 : δz 0 = 0 := by
    dsimp only [δz]; rw [show (fun s ↦ Z s 0) = fun _ ↦ ζ 0 from funext hZs0, deriv_const]
  have hcomm (t : ℝ) : deriv (fun s ↦ H₁ (s, t)) 0 = deriv δz t := by
    rw [show (fun s ↦ H₁ (s, t)) = fun s ↦ deriv (fun r ↦ uncurry Z (s, r)) t
      from funext fun s ↦ hH₁_eq s t]
    exact deriv_deriv_comm (hZ.contDiffAt (x := (0, t)).of_le (by simp))
  have hibp : (∫ t in (0 : ℝ)..1, w₁ t * deriv (fun s ↦ H₁ (s, t)) 0) =
      (1 - lam 1) * δz 1 + ∫ t in (0 : ℝ)..1, deriv lam t * δz t := by
    rw [intervalIntegral.integral_congr fun t _ ↦ by rw [hcomm t],
      intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
        (u := w₁) (u' := fun t ↦ -deriv lam t) (v := δz) (v' := deriv δz)
        (fun t _ ↦ ((hasDerivAt_const t (1 : ℝ)).sub
          ((hlam.differentiable one_ne_zero t).hasDerivAt)).congr_deriv (zero_sub _))
        (fun t _ ↦ (hδz_cd.differentiable (by simp) t).hasDerivAt)
        ((hlam.continuous_deriv le_rfl).neg.intervalIntegrable 0 1)
        ((hδz_cd.continuous_deriv (by simp)).intervalIntegrable 0 1)]
    have hneg : (∫ t in (0 : ℝ)..1, -deriv lam t * δz t) = -∫ t in (0 : ℝ)..1, deriv lam t * δz t :=
      by simp_rw [neg_mul, intervalIntegral.integral_neg]
    dsimp only [w₁]; rw [hδz0, hneg]; ring
  refine ((hd1_raw.congr_deriv hibp).add
    (first_variation_weighted_lagrangian IQ hL hc hζ hlam hCZ)).congr_deriv ?_
  have hsum : (∫ t in (0 : ℝ)..1, deriv lam t * δz t) +
      (∫ t in (0 : ℝ)..1, lam t * partialZ IQ L (tangentLift IQ c t) (ζ t) * δz t) =
      ∫ t in (0 : ℝ)..1,
        (deriv lam t + lam t * partialZ IQ L (tangentLift IQ c t) (ζ t)) * δz t := by
    rw [← intervalIntegral.integral_add (a := 0) (b := 1) (μ := volume)
      (f := fun t ↦ deriv lam t * δz t)
      (g := fun t ↦ lam t * partialZ IQ L (tangentLift IQ c t) (ζ t) * δz t)
      (((hlam.continuous_deriv le_rfl).mul hδz_cd.continuous).intervalIntegrable 0 1)
      (((hlam.continuous.mul (contDiff_partialZ_along IQ hL hc hζ).continuous).mul
        hδz_cd.continuous).intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  simp only [chartEulerLagrangeLHS_apply]
  dsimp only [δz] at hsum ⊢; linarith [hsum]

/-- **Multiplier Euler–Lagrange and natural boundary characterization (`main.tex:453-472`).** -/
theorem isMultiplierStationaryMech_iff_eulerLagrange
    {L : TangentBundle IQ Q × ℝ → ℝ} (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ 1 lam) :
    IsMultiplierStationaryMech IQ L c ζ lam ↔
      lam 1 = 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1,
        deriv lam t = -lam t * partialZ IQ L (tangentLift IQ c t) (ζ t)) ∧
        IsHerglotzSolution IQ L c ζ := by
  let g_z : ℝ → ℝ := fun t ↦ deriv lam t + lam t * partialZ IQ L (tangentLift IQ c t) (ζ t)
  have hg_z_cont : Continuous g_z := (hlam.continuous_deriv le_rfl).add
    (hlam.continuous.mul (contDiff_partialZ_along IQ hL hc hζ).continuous)
  constructor
  · intro hstat
    have hpure (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hη0 : η 0 = 0) :
        (1 - lam 1) * η 1 + ∫ t in (0 : ℝ)..1, g_z t * η t = 0 := by
      let C₀ : ℝ → ℝ → Q := fun _ t ↦ c t; let Z_η : ℝ → ℝ → ℝ := fun s t ↦ ζ t + s * η t
      have hCZ : IsExtendedVariation IQ c ζ C₀ Z_η := (isExtendedVariation_iff IQ c ζ C₀ Z_η).mpr
        ⟨(isFixedEndpointVariation_iff IQ c C₀).mpr
          ⟨hc.comp contMDiff_snd, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          (hζ.comp contDiff_snd).add (contDiff_fst.mul (hη.comp contDiff_snd)),
          fun t _ ↦ by simp [Z_η], fun s ↦ by simp [Z_η, hη0]⟩
      have hδz (t : ℝ) : deriv (fun s ↦ Z_η s t) 0 = η t :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const (η t)).const_add (ζ t)).congr_deriv (by ring)).deriv
      have hd := (hasDerivAt_augmentedActionFunctional IQ hL hc hζ hlam hCZ).deriv
      rw [(isMultiplierStationaryMech_iff IQ L c ζ lam).mp hstat C₀ Z_η hCZ] at hd
      have hq0 : (∫ t in (0 : ℝ)..1, -(deriv lam t * variationMomentumPairing IQ L c ζ C₀ t +
          lam t * (chartEulerLagrangeLHS IQ L c ζ (c t) t) ((trivializationAt EQ (TangentSpace IQ)
            (c t) (TotalSpace.mk' EQ (C₀ 0 t) (variationField IQ C₀ t))).2))) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_,
          intervalIntegral.integral_zero]
        rw [variationMomentumPairing_eq_zero_of_const IQ L c ζ C₀ fun _ ↦ rfl,
          triv_variationField_eq_zero_of_const IQ fun _ ↦ rfl, map_zero]; ring
      simp only [hδz, hq0, add_zero] at hd; exact hd.symm
    have hlam1_sub : 1 - lam 1 = 0 :=
      TauCeti.right_boundary_eq_zero_of_smooth_weak_boundary_identity (g := fun t ↦ g_z t * t)
        (B_a := 0) zero_lt_one (hg_z_cont.mul continuous_id).continuousOn fun τ hτ _ ↦ by
          have hp := hpure (fun t ↦ t * τ t) (contDiff_id.mul hτ) (by simp)
          have hcongr : (∫ t in (0 : ℝ)..1, g_z t * (t * τ t)) =
              ∫ t in (0 : ℝ)..1, (g_z t * t) * τ t :=
            intervalIntegral.integral_congr fun t _ ↦ by ring
          simp only [one_mul] at hp; linarith [hp, hcongr]
    have hlam1 : lam 1 = 1 := by linarith
    have hg_z0 : ∀ t ∈ Icc (0 : ℝ) 1, g_z t = 0 :=
      TauCeti.eq_zero_on_Icc_of_intervalIntegral_mul_smooth_tsupport_eq_zero zero_lt_one
        hg_z_cont.continuousOn fun φ hφ _ htsupp ↦ by
          have hφ0 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (0 : ℝ) (htsupp hm).1
          have hφ1 := image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (1 : ℝ) (htsupp hm).2
          simpa [hφ1] using hpure φ hφ hφ0
    have hode : ∀ t ∈ Icc (0 : ℝ) 1,
        deriv lam t = -lam t * partialZ IQ L (tangentLift IQ c t) (ζ t) :=
      fun t ht ↦ by linarith [hg_z0 t ht]
    have hlam_ne : ∀ t ∈ Icc (0 : ℝ) 1, lam t ≠ 0 := by
      obtain ⟨_, hJ_deriv⟩ := hasDerivAt_integral_to_one (contDiff_partialZ_along IQ hL hc hζ)
      let invμ : ℝ → ℝ :=
        fun r ↦ Real.exp (-(∫ τ in r..(1 : ℝ), partialZ IQ L (tangentLift IQ c τ) (ζ τ)))
      have hinvμ_deriv (r : ℝ) :
          HasDerivAt invμ (invμ r * partialZ IQ L (tangentLift IQ c r) (ζ r)) r :=
        (((hJ_deriv r).neg).exp).congr_deriv (by dsimp [invμ]; ring)
      intro t ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ lam s * invμ s) (f' := fun _ ↦ (0 : ℝ))
        (fun r hr ↦ by
          rw [uIcc_of_le ht.2] at hr
          exact (((hlam.differentiable one_ne_zero r).hasDerivAt).mul
            (hinvμ_deriv r)).congr_deriv (by rw [hode r ⟨le_trans ht.1 hr.1, hr.2⟩]; ring))
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero, hlam1, show invμ 1 = 1 by simp [invμ], mul_one] at hftc
      intro h0; rw [h0, zero_mul, sub_zero] at hftc; exact one_ne_zero hftc.symm
    refine ⟨hlam1, hode, isHerglotzSolution_of_weighted_variation_eq_zero IQ hL hc hζ
      hlam.continuous.continuousOn hlam_ne fun C hC_fix ↦ ?_⟩
    let Z₀ : ℝ → ℝ → ℝ := fun _ r ↦ ζ r
    have hCZ : IsExtendedVariation IQ c ζ C Z₀ :=
      (isExtendedVariation_iff IQ c ζ C Z₀).mpr
        ⟨hC_fix, hζ.comp contDiff_snd, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    have hd := (hasDerivAt_augmentedActionFunctional IQ hL hc hζ hlam hCZ).deriv
    rw [(isMultiplierStationaryMech_iff IQ L c ζ lam).mp hstat C Z₀ hCZ] at hd
    simp only [show ∀ r, deriv (fun s ↦ Z₀ s r) 0 = 0 from fun r ↦ deriv_const 0 (ζ r),
      mul_zero, intervalIntegral.integral_zero, add_zero, zero_add,
      intervalIntegral.integral_neg] at hd
    have hzero : (∫ t in (0 : ℝ)..1, (deriv lam t * variationMomentumPairing IQ L c ζ C t +
        lam t * (chartEulerLagrangeLHS IQ L c ζ (c t) t)
          ((trivializationAt EQ (TangentSpace IQ) (c t)
            (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2))) = 0 := by linarith
    refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans hzero
    rw [uIcc_of_le zero_le_one] at ht; rw [hode t ht, variationMomentumPairing_apply]
    simp only [chartEulerLagrangeLHS_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  · rintro ⟨hlam1, hode, hHerg⟩
    rw [isMultiplierStationaryMech_iff]; intro C Z hCZ
    rw [(hasDerivAt_augmentedActionFunctional IQ hL hc hζ hlam hCZ).deriv, hlam1, sub_self,
      zero_mul, zero_add]
    have hz_int : (∫ t in (0 : ℝ)..1,
        (deriv lam t + lam t * partialZ IQ L (tangentLift IQ c t) (ζ t)) *
          deriv (fun s ↦ Z s t) 0) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le zero_le_one] at ht; rw [hode t ht]; ring
    have hq_int : (∫ t in (0 : ℝ)..1, -(deriv lam t * variationMomentumPairing IQ L c ζ C t +
        lam t * (chartEulerLagrangeLHS IQ L c ζ (c t) t)
          ((trivializationAt EQ (TangentSpace IQ) (c t)
            (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2))) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
        intervalIntegral.integral_zero]
      rw [uIcc_of_le zero_le_one] at ht; rw [hode t ht, variationMomentumPairing_apply]
      rw [chartEulerLagrangeLHS_apply, (isHerglotzSolution_iff IQ L c ζ).mp hHerg t ht,
        smul_apply, smul_eq_mul]; ring
    rw [hz_int, hq_int, add_zero]

/-- **Existence of a smooth terminal-normalized Lagrange multiplier (`main.tex:442-472`).** -/
theorem herglotz_iff_exists_multiplier_mech
    {L : TangentBundle IQ Q × ℝ → ℝ} (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    IsHerglotzSolution IQ L c ζ ↔
      ∃ lam : ℝ → ℝ, ContDiff ℝ ∞ lam ∧ lam 1 = 1 ∧ IsMultiplierStationaryMech IQ L c ζ lam := by
  constructor
  · intro hHerg
    obtain ⟨hμ_cd, hμ_deriv⟩ := contDiff_and_hasDerivAt_herglotzMultiplier IQ hL hc hζ
    exact ⟨herglotzMultiplier IQ L c ζ, hμ_cd, herglotzMultiplier_one IQ L c ζ,
      (isMultiplierStationaryMech_iff_eulerLagrange IQ hL hc hζ (hμ_cd.of_le (by simp))).mpr
        ⟨herglotzMultiplier_one IQ L c ζ, fun t _ ↦ (hμ_deriv t).deriv, hHerg⟩⟩
  · rintro ⟨lam, hlam_cd, _, hstat⟩
    exact ((isMultiplierStationaryMech_iff_eulerLagrange IQ hL hc hζ
      (hlam_cd.of_le (by simp))).mp hstat).2.2

private lemma hasDerivAt_zero_of_abs_le_sq {g : ℝ → ℝ} (hg0 : g 0 = 0) {M : ℝ}
    (hb : ∀ s ∈ Icc (-1 : ℝ) 1, |g s| ≤ M * s ^ 2) : HasDerivAt g 0 0 := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero_norm' ?_ ((continuous_abs.const_mul M).tendsto' 0 0 (by simp))
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with s hs
  simp only [sub_zero, hg0, smul_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
  by_cases hs0 : s = 0
  · simp [hs0]
  · have hpos : 0 < |s| := abs_pos.mpr hs0
    calc |s|⁻¹ * |g s| ≤ |s|⁻¹ * (M * s ^ 2) := mul_le_mul_of_nonneg_left (hb s hs) (by positivity)
      _ = M * |s| := by rw [← sq_abs]; field_simp [hpos.ne']

omit [IQ.Boundaryless] in
private lemma hasDerivAt_contactActionFunctional_multiplier
    {L : TangentBundle IQ Q × ℝ → ℝ} (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {q₀ q₁ : Q} {z₀ : ℝ} (w : ConstrainedHerglotzPaths IQ L q₀ q₁ z₀)
    {ζ : ℝ → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ) (hζ : ∀ t : Icc (0 : ℝ) 1, w.1.action t = ζ t)
    {C : ℝ → ℝ → Q} (hC_fix : IsFixedEndpointVariation IQ w.1.curve.1 C) :
    HasDerivAt (fun s ↦ contactActionFunctional IQ L z₀ (C s))
      (∫ t in (0 : ℝ)..1, herglotzMultiplier IQ L w.1.curve.1 ζ t *
        deriv (fun s ↦ L (tangentLift IQ (C s) t, ζ t)) 0) 0 := by
  let c := w.1.curve.1; have hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c := w.1.curve.1.contMDiff
  rcases (isFixedEndpointVariation_iff IQ c C).mp hC_fix with ⟨hC, hC0, _, _⟩
  have hC0_fn : C 0 = c := funext hC0
  have hCs (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ (C s) := hC.comp (contMDiff_const.prodMk contMDiff_id)
  let Z₀ : ℝ → ℝ → ℝ := fun s t ↦ herglotzActionODE IQ L z₀ (C s) t
  let Δ : ℝ → ℝ → ℝ := fun s t ↦ Z₀ s t - ζ t; let lam := herglotzMultiplier IQ L c ζ
  obtain ⟨hlam_cd, hlam_deriv⟩ := contDiff_and_hasDerivAt_herglotzMultiplier IQ hL hc hζ_sm
  have hζ_ode : ∀ t ∈ Icc (0 : ℝ) 1, ζ t = herglotzActionODE IQ L z₀ c t := fun t ht ↦
    (hζ ⟨t, ht⟩).symm.trans (constrainedHerglotzPaths_action_eq_herglotzActionODE IQ hL.continuous
      hLip w ⟨t, ht⟩)
  have hζ0 : ζ 0 = z₀ :=
    (hζ_ode 0 (left_mem_Icc.mpr zero_le_one)).trans (herglotzActionODE_zero IQ L z₀ c)
  have hζ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ζ (L (tangentLift IQ c t, ζ t)) t := by
    have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, deriv ζ t = L (tangentLift IQ c t, ζ t) := fun t ht ↦ by
      have hd := (hasDerivAt_herglotzActionODE IQ hL.continuous hLip hc z₀
        (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq
          (eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hζ_ode)
      rw [← hζ_ode t (Ioo_subset_Icc_self ht)] at hd; exact hd.deriv
    have hcl := (isClosed_eq (hζ_sm.continuous_deriv (by simp)) (hL.continuous.comp
      ((contMDiff_tangentLift IQ hc).continuous.prodMk hζ_sm.continuous))).closure_subset_iff.mpr
        hIoo
    rw [closure_Ioo zero_ne_one] at hcl
    exact fun t ht ↦ ((hζ_sm.differentiable (by simp) t).hasDerivAt).congr_deriv (hcl ht)
  let Φ : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ L (tangentLift IQ (C p.1) p.2.1, ζ p.2.1 + p.2.2)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.mp (hL.comp
    (((contMDiff_tangentLift_unc IQ hC).comp
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff.contMDiff.prodMk
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff.contMDiff)).prodMk
      ((hζ_sm.comp (contDiff_fst.comp contDiff_snd)).add
        (contDiff_snd.comp contDiff_snd)).contMDiff))
  let I₁ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1, lam t * L (tangentLift IQ (C s) t, ζ t)
  let R : ℝ → ℝ → ℝ := fun s t ↦ L (tangentLift IQ (C s) t, Z₀ s t) -
    L (tangentLift IQ (C s) t, ζ t) - partialZ IQ L (tangentLift IQ c t) (ζ t) * Δ s t
  let J_R : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1, lam t * R s t
  have hduhamel (s : ℝ) : contactActionFunctional IQ L z₀ (C s) =
      (contactActionFunctional IQ L z₀ c - I₁ 0) + I₁ s + J_R s := by
    have hZ_cont : ContinuousOn (Z₀ s) (Icc 0 1) :=
      (continuousOn_herglotzActionODE IQ hL.continuous hLip (hCs s) z₀).mono
        Icc_zero_one_subset_neg_one_two
    have hLCs_cont : Continuous (fun t ↦ L (tangentLift IQ (C s) t, ζ t)) :=
      hL.continuous.comp ((contMDiff_tangentLift IQ (hCs s)).continuous.prodMk hζ_sm.continuous)
    have hLc_cont : Continuous (fun t ↦ L (tangentLift IQ c t, ζ t)) :=
      hL.continuous.comp ((contMDiff_tangentLift IQ hc).continuous.prodMk hζ_sm.continuous)
    have hi_diff : IntervalIntegrable
        (fun t ↦ lam t * (L (tangentLift IQ (C s) t, ζ t) - L (tangentLift IQ c t, ζ t)))
        volume 0 1 := (hlam_cd.continuous.mul (hLCs_cont.sub hLc_cont)).intervalIntegrable 0 1
    have hpZ_cont : ContinuousOn (fun t ↦ partialZ IQ L (tangentLift IQ c t) (ζ t)) (Icc 0 1) :=
      (contDiff_partialZ_along IQ hL hc hζ_sm).continuous.continuousOn
    have hi_R : IntervalIntegrable (fun t ↦ lam t * R s t) volume 0 1 :=
      (hlam_cd.continuous.continuousOn.mul (((hL.continuous.comp_continuousOn
        ((contMDiff_tangentLift IQ (hCs s)).continuous.continuousOn.prodMk hZ_cont)).sub
          hLCs_cont.continuousOn).sub (hpZ_cont.mul
            (hZ_cont.sub hζ_sm.continuous.continuousOn)))).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ lam r * Δ s r)
      (f' := fun t ↦ lam t * (L (tangentLift IQ (C s) t, ζ t) - L (tangentLift IQ c t, ζ t)) +
        lam t * R s t)
      (fun t ht ↦ by rw [uIcc_of_le zero_le_one] at ht; exact ((hlam_deriv t).mul
        ((hasDerivAt_herglotzActionODE IQ hL.continuous hLip (hCs s) z₀ ht).sub
          (hζ_deriv t ht))).congr_deriv (by dsimp only [lam, R, Δ, Z₀, Pi.sub_apply]; ring))
      (hi_diff.add hi_R)
    have hI_diff : (∫ t in (0 : ℝ)..1,
        lam t * (L (tangentLift IQ (C s) t, ζ t) - L (tangentLift IQ c t, ζ t))) = I₁ s - I₁ 0 := by
      have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := 1) (μ := volume)
        (f := fun t ↦ lam t * L (tangentLift IQ (C s) t, ζ t))
        (g := fun t ↦ lam t * L (tangentLift IQ c t, ζ t))
        ((hlam_cd.continuous.mul hLCs_cont).intervalIntegrable 0 1)
        ((hlam_cd.continuous.mul hLc_cont).intervalIntegrable 0 1)
      dsimp only [I₁]; rw [hC0_fn, ← hsub]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hact_c : contactActionFunctional IQ L z₀ c = ζ 1 - z₀ := by
      rw [contactActionFunctional_apply, herglotzActionODE_zero,
        ← hζ_ode 1 (right_mem_Icc.mpr zero_le_one)]
    have hact_s : contactActionFunctional IQ L z₀ (C s) = Z₀ s 1 - z₀ := by
      rw [contactActionFunctional_apply, herglotzActionODE_zero]
    rw [intervalIntegral.integral_add hi_diff hi_R, hI_diff,
      show lam 1 = 1 from herglotzMultiplier_one IQ L c ζ, one_mul,
      show Δ s 0 = 0 by simp [Δ, Z₀, herglotzActionODE_zero, hζ0], mul_zero, sub_zero] at hftc
    dsimp only [J_R, Δ] at hftc ⊢; linarith [hftc, hact_c, hact_s]
  let Φ_s : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ fderiv ℝ Φ p (1, (0, 0))
  let Φ_u : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ fderiv ℝ Φ p (0, (0, 1))
  have hΦ_s_cd : ContDiff ℝ ∞ Φ_s :=
    (hΦ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hΦ_u_cd : ContDiff ℝ ∞ Φ_u :=
    (hΦ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hΦ_u_0 (t : ℝ) : Φ_u (0, (t, 0)) = partialZ IQ L (tangentLift IQ c t) (ζ t) := by
    have hemb : HasDerivAt (fun z : ℝ ↦ ((0 : ℝ), (t, z - ζ t))) (0, (0, 1)) (ζ t) :=
      (((hasFDerivAt_const (0 : ℝ) (ζ t)).prodMk ((hasFDerivAt_const t (ζ t)).prodMk
        ((hasFDerivAt_id (ζ t)).sub_const (ζ t)))).hasDerivAt).congr_deriv (by ext <;> simp)
    have hdiff0 : HasFDerivAt Φ (fderiv ℝ Φ (0, (t, 0))) (0, (t, ζ t - ζ t)) := by
      rw [sub_self]; exact (hΦ_cd.differentiable (by simp) (0, (t, 0))).hasFDerivAt
    rw [partialZ_apply, ((hdiff0.comp_hasDerivAt (ζ t) hemb).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by
        dsimp only [Function.comp_def, Φ]; rw [hC0_fn, add_sub_cancel])).deriv]
  obtain ⟨M₁_raw, hM₁_raw⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    ((hΦ_s_cd.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk
      (continuous_const (y := (0 : ℝ))))) |>.continuousOn.norm (s := Icc (-1 : ℝ) 1 ×ˢ Icc 0 1)))
  let M₁ : ℝ := max 0 M₁_raw; have hM₁_nn : 0 ≤ M₁ := le_max_left _ _
  have hL_s_lip {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      |L (tangentLift IQ (C s) t, ζ t) - L (tangentLift IQ c t, ζ t)| ≤ M₁ * |s| := by
    have hd_r (r : ℝ) : HasDerivAt (fun x ↦ Φ (x, (t, 0))) (Φ_s (r, (t, 0))) r :=
      (hΦ_cd.differentiable (by simp) (r, (t, 0))).hasFDerivAt.comp_hasDerivAt (l := Φ) r
        ((((hasFDerivAt_id r).prodMk (hasFDerivAt_const (t, (0 : ℝ)) r)).hasDerivAt).congr_deriv
          (by ext <;> simp))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x ↦ Φ (x, (t, 0))) (f' := fun x ↦ Φ_s (x, (t, 0))) (s := uIcc 0 s) (C := M₁)
      (fun r _ ↦ (hd_r r).hasDerivWithinAt)
      (fun r hr ↦ le_trans (hM₁_raw ⟨(r, t), ⟨uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hs hr,
        ht⟩, rfl⟩) (le_max_right 0 M₁_raw)) (convex_uIcc 0 s) left_mem_uIcc right_mem_uIcc
    dsimp only [Φ] at hmvt
    rwa [add_zero, hC0_fn, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  obtain ⟨K_raw, hK_raw⟩ := ((locallyUniformlyLipschitzInAction_iff IQ L).mp hLip)
    ((fun q : ℝ × ℝ ↦ tangentLift IQ (C q.1) q.2) '' (Icc (-1 : ℝ) 1 ×ˢ Icc 0 1))
    ((isCompact_Icc.prod isCompact_Icc).image
      ((contMDiff_tangentLift_unc IQ hC).comp contMDiff_prod_id).continuous)
  let K : ℝ := max 0 K_raw; have hK_nn : 0 ≤ K := le_max_left _ _
  let C₁ : ℝ := M₁ * Real.exp K; have hC₁_nn : 0 ≤ C₁ := by positivity
  have hΔ_bound {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      |Δ s t| ≤ C₁ * |s| := by
    have hZ_cont : ContinuousOn (Z₀ s) (Icc 0 1) :=
      (continuousOn_herglotzActionODE IQ hL.continuous hLip (hCs s) z₀).mono
        Icc_zero_one_subset_neg_one_two
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := 0) (b := 1) (t₀ := 0)
      (f := Δ s) (f' := fun r ↦ L (tangentLift IQ (C s) r, Z₀ s r) - L (tangentLift IQ c r, ζ r))
      (δ := 0) (K := K) (ε := M₁ * |s|) (left_mem_Icc.mpr zero_le_one)
      (hZ_cont.sub hζ_sm.continuous.continuousOn)
      (fun r hr ↦ (hasDerivAt_herglotzActionODE IQ hL.continuous hLip (hCs s) z₀
        (Ioo_subset_Icc_self hr)).sub (hζ_deriv r (Ioo_subset_Icc_self hr)))
      (by simp [Δ, Z₀, herglotzActionODE_zero, hζ0])
      (fun r hr ↦ by
        have hr_cc := Ioo_subset_Icc_self hr
        have h1 := le_trans (hK_raw _ ⟨(s, r), ⟨hs, hr_cc⟩, rfl⟩ (Z₀ s r) (ζ r))
          (mul_le_mul_of_nonneg_right (le_max_right 0 K_raw) (abs_nonneg _))
        have h2 := hL_s_lip hs hr_cc; simp only [Real.norm_eq_abs, Δ] at h1 ⊢
        linarith [abs_sub_le (L (tangentLift IQ (C s) r, Z₀ s r))
          (L (tangentLift IQ (C s) r, ζ r)) (L (tangentLift IQ c r, ζ r))]) t ht
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hgr
    have hgb := TauCeti.gronwallBound_zero_le_mul_exp hK_nn
      (mul_nonneg hM₁_nn (abs_nonneg s)) (x := t)
    have hexp_le : Real.exp (K * t) ≤ Real.exp K := Real.exp_le_exp.mpr (by nlinarith [ht.2, hK_nn])
    exact le_trans hgr (le_trans hgb (calc
      (M₁ * |s|) * t * Real.exp (K * t) ≤ (M₁ * |s|) * 1 * Real.exp K := by gcongr; exact ht.2
      _ = C₁ * |s| := by dsimp only [C₁]; ring))
  let B_box : Set (ℝ × (ℝ × ℝ)) := Icc (-1) 1 ×ˢ (Icc 0 1 ×ˢ Icc (-C₁) C₁)
  obtain ⟨M₂_raw, hM₂_raw⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).bddAbove_image
    ((hΦ_u_cd.continuous_fderiv (by simp)).continuousOn.norm (s := B_box))
  let M₂ : ℝ := max 0 M₂_raw; have hM₂_nn : 0 ≤ M₂ := le_max_left _ _
  have hR_bound {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      |R s t| ≤ M₂ * (1 + C₁) * C₁ * s ^ 2 := by
    let ψ : ℝ → ℝ := fun u ↦ Φ (s, (t, u)) - Φ (s, (t, 0)) - Φ_u (0, (t, 0)) * u
    have hψ_deriv (u : ℝ) : HasDerivAt ψ (Φ_u (s, (t, u)) - Φ_u (0, (t, 0))) u := by
      have hemb : HasDerivAt (fun r : ℝ ↦ (s, (t, r))) (0, (0, 1)) u :=
        (((hasFDerivAt_const s u).prodMk ((hasFDerivAt_const t u).prodMk
          (hasFDerivAt_id u))).hasDerivAt).congr_deriv (by ext <;> simp)
      exact ((hΦ_cd.differentiable (by simp) (s, (t, u))).hasFDerivAt.comp_hasDerivAt (l := Φ)
        u hemb |>.sub_const (Φ (s, (t, 0)))).sub
          (((hasDerivAt_id u).const_mul (Φ_u (0, (t, 0)))).congr_deriv (mul_one _))
    have hΔ_s := hΔ_bound hs ht; have hs_le1 : |s| ≤ 1 := abs_le.mpr hs
    have hψ'_le (u : ℝ) (hu : u ∈ uIcc 0 (Δ s t)) :
        ‖Φ_u (s, (t, u)) - Φ_u (0, (t, 0))‖ ≤ M₂ * (1 + C₁) * |s| := by
      have hu_le : |u| ≤ |Δ s t| := by
        rcases mem_uIcc.mp hu with ⟨_, _⟩ | ⟨_, _⟩ <;>
          exact abs_le.mpr ⟨by linarith [neg_abs_le (Δ s t), abs_nonneg (Δ s t)],
            by linarith [le_abs_self (Δ s t), abs_nonneg (Δ s t)]⟩
      have hu_C₁ : |u| ≤ C₁ := by nlinarith
      have hmvt_u := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Φ_u) (C := M₂)
        (s := B_box) (x := ((0 : ℝ), (t, (0 : ℝ)))) (y := (s, (t, u)))
        (fun x _ ↦ hΦ_u_cd.differentiable (by simp) x)
        (fun x hx ↦ le_trans (hM₂_raw ⟨x, hx, rfl⟩) (le_max_right 0 M₂_raw))
        ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
        ⟨⟨by norm_num, by norm_num⟩, ht, ⟨by linarith, hC₁_nn⟩⟩ ⟨hs, ht, abs_le.mp hu_C₁⟩
      have hnorm_le : ‖(s, (t, u)) - ((0 : ℝ), (t, (0 : ℝ)))‖ ≤ (1 + C₁) * |s| := by
        simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero, norm_zero,
          Real.norm_eq_abs, max_le_iff]
        exact ⟨by nlinarith [abs_nonneg s], by positivity, by nlinarith [abs_nonneg s]⟩
      exact le_trans hmvt_u (by nlinarith)
    have hmvt_ψ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := fun u ↦ Φ_u (s, (t, u)) - Φ_u (0, (t, 0))) (s := uIcc 0 (Δ s t))
      (fun u _ ↦ (hψ_deriv u).hasDerivWithinAt) hψ'_le
      (convex_uIcc 0 (Δ s t)) left_mem_uIcc right_mem_uIcc
    have hψΔ : ψ (Δ s t) = R s t := by
      dsimp only [ψ, Φ, R, Δ]; rw [hΦ_u_0 t, add_sub_cancel, add_zero]
    rw [show ψ 0 = 0 by simp [ψ], hψΔ, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      sub_zero] at hmvt_ψ
    calc |R s t| ≤ (M₂ * (1 + C₁) * |s|) * |Δ s t| := hmvt_ψ
      _ ≤ (M₂ * (1 + C₁) * |s|) * (C₁ * |s|) := mul_le_mul_of_nonneg_left hΔ_s (by positivity)
      _ = M₂ * (1 + C₁) * C₁ * s ^ 2 := by rw [← sq_abs]; ring
  obtain ⟨M_lam_raw, hM_lam_raw⟩ :=
    isCompact_Icc.bddAbove_image (hlam_cd.continuous.continuousOn.norm (s := Icc 0 1))
  let M_lam : ℝ := max 0 M_lam_raw
  have hJR_0 : J_R 0 = 0 := by
    dsimp only [J_R]; rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le zero_le_one] at ht
    have hΔ00 : Δ 0 t = 0 := by simp [Δ, Z₀, hC0_fn, hζ_ode t ht]
    simp [R, hΔ00, show Z₀ 0 t = ζ t by linarith]
  have hJR_deriv : HasDerivAt J_R 0 0 :=
    hasDerivAt_zero_of_abs_le_sq hJR_0 (M := M_lam * (M₂ * (1 + C₁) * C₁)) fun s hs ↦ by
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t ↦ lam t * R s t) (C := M_lam * (M₂ * (1 + C₁) * C₁ * s ^ 2)) fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht; have ht_cc := Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (le_trans (hM_lam_raw ⟨t, ht_cc, rfl⟩) (le_max_right 0 M_lam_raw))
            (hR_bound hs ht_cc) (abs_nonneg _) (le_max_left 0 M_lam_raw)
      simpa [J_R, Real.norm_eq_abs, mul_assoc] using hint
  have hI₁_deriv : HasDerivAt I₁
      (∫ t in (0 : ℝ)..1, lam t * deriv (fun s ↦ L (tangentLift IQ (C s) t, ζ t)) 0) 0 :=
    hasDerivAt_weighted_unit_integral hlam_cd.continuous.continuousOn
      ((contDiff_L_comp_unc IQ hL hC (Z := fun _ r ↦ ζ r) (hζ_sm.comp contDiff_snd)).of_le
        (by simp))
  rw [funext hduhamel]
  exact (((hI₁_deriv.const_add (contactActionFunctional IQ L z₀ c - I₁ 0)).add
    hJR_deriv).congr_deriv (add_zero _))

/-- **Theorem 2.2 (`\label{thm:Herglotz_principle_constrained}`, `main.tex:409-417`): Vakonomic
Herglotz Variational Principle.** -/
theorem herglotz_principle_vakonomic
    {L : TangentBundle IQ Q × ℝ → ℝ} (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {q₀ q₁ : Q} {z₀ : ℝ} (w : ConstrainedHerglotzPaths IQ L q₀ q₁ z₀)
    {ζ : ℝ → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ) (hζ : ∀ t : Icc (0 : ℝ) 1, w.1.action t = ζ t) :
    IsHerglotzSolution IQ L w.1.curve.1 ζ ↔ IsCriticalVakonomicAction IQ L w.1.curve.1 ζ := by
  rw [isCriticalVakonomicAction_iff_isCriticalContactAction IQ hL.continuous hLip w hζ,
    isCriticalContactAction_iff]
  let c := w.1.curve.1; have hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c := w.1.curve.1.contMDiff
  let lam := herglotzMultiplier IQ L c ζ
  obtain ⟨hlam_cd, hlam_deriv⟩ := contDiff_and_hasDerivAt_herglotzMultiplier IQ hL hc hζ_sm
  let Z_const : ℝ → ℝ → ℝ := fun _ r ↦ ζ r
  have hvar_eq (C : ℝ → ℝ → Q) (hC_fix : IsFixedEndpointVariation IQ c C) :
      deriv (fun s ↦ contactActionFunctional IQ L z₀ (C s)) 0 =
        -∫ t in (0 : ℝ)..1, lam t * ((chartHerglotzOp IQ L c ζ (c t) t)
          ((trivializationAt EQ (TangentSpace IQ) (c t)
            (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2)) := by
    have hCZ : IsExtendedVariation IQ c ζ C Z_const :=
      (isExtendedVariation_iff IQ c ζ C Z_const).mpr
        ⟨hC_fix, hζ_sm.comp contDiff_snd, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    have hd_w := (first_variation_weighted_lagrangian IQ hL hc hζ_sm
      (hlam_cd.of_le (by simp)) hCZ).deriv
    have hd_param := (hasDerivAt_weighted_unit_integral (w := lam) hlam_cd.continuous.continuousOn
      ((contDiff_L_comp_unc IQ hL ((isFixedEndpointVariation_iff IQ c C).mp hC_fix).1
        (Z := Z_const) (hζ_sm.comp contDiff_snd)).of_le (by simp))).deriv
    rw [(hasDerivAt_contactActionFunctional_multiplier IQ hL hLip w hζ_sm hζ hC_fix).deriv,
      ← hd_param, hd_w,
      show (∫ t in (0 : ℝ)..1,
        lam t * partialZ IQ L (tangentLift IQ c t) (ζ t) * deriv (fun s ↦ Z_const s t) 0) = 0
        by simp [Z_const],
      add_zero, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [(hlam_deriv t).deriv, variationMomentumPairing_apply]
    simp only [chartHerglotzOp_apply, chartEulerLagrangeLHS_apply, sub_apply, smul_apply,
      smul_eq_mul]; ring
  constructor
  · intro hHerg C hC_fix
    rw [hvar_eq C hC_fix, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero, neg_zero]
    rw [uIcc_of_le zero_le_one] at ht
    rw [chartHerglotzOp_apply, chartEulerLagrangeLHS_apply]
    rw [(isHerglotzSolution_iff IQ L c ζ).mp hHerg t ht, sub_self, zero_apply, mul_zero]
  · intro hcrit
    exact isHerglotzSolution_of_weighted_variation_eq_zero IQ hL hc hζ_sm
      hlam_cd.continuous.continuousOn (fun t _ ↦ (herglotzMultiplier_pos IQ L c ζ t).ne')
      fun C hC_fix ↦ by
        have hv := hvar_eq C hC_fix
        simp only [chartHerglotzOp_apply, chartEulerLagrangeLHS_apply] at hv
        linarith [hcrit C hC_fix, hv]

/-- Canonical-flow corollary of Theorem 2.2 stated directly on
`herglotzActionODE IQ L z₀ w.1.curve.1` without an auxiliary extension binder. -/
theorem herglotz_principle_vakonomic_ode
    {L : TangentBundle IQ Q × ℝ → ℝ} (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {q₀ q₁ : Q} {z₀ : ℝ} (w : ConstrainedHerglotzPaths IQ L q₀ q₁ z₀) :
    IsHerglotzSolution IQ L w.1.curve.1 (herglotzActionODE IQ L z₀ w.1.curve.1) ↔
      IsCriticalVakonomicAction IQ L w.1.curve.1 (herglotzActionODE IQ L z₀ w.1.curve.1) := by
  obtain ⟨ζ, hζ_sm, heq_q, hζ_act, _⟩ := exists_smooth_action_extension IQ hL hLip w
  let c := w.1.curve.1; let ζ₀ := herglotzActionODE IQ L z₀ c
  have hHerg_eq : IsHerglotzSolution IQ L c ζ₀ ↔ IsHerglotzSolution IQ L c ζ := by
    simp only [isHerglotzSolution_iff]; refine forall₂_congr fun t ht ↦ ?_
    have hnhds : ζ =ᶠ[𝓝 t] ζ₀ :=
      eventually_of_mem (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])) heq_q
    have hd_eq :
        deriv (fun s ↦ partialV IQ L (c t) (qChart IQ c (c t) s) (vChart IQ c (c t) s) (ζ₀ s)) t =
          deriv (fun s ↦ partialV IQ L (c t) (qChart IQ c (c t) s) (vChart IQ c (c t) s) (ζ s)) t :=
      Filter.EventuallyEq.deriv_eq (hnhds.symm.mono fun r hr ↦ by dsimp only; rw [hr])
    have hzt : ζ t = ζ₀ t := heq_q ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hd_eq, ← hzt]
  have hvak_eq : IsCriticalVakonomicAction IQ L c ζ₀ ↔ IsCriticalVakonomicAction IQ L c ζ := by
    rw [isCriticalVakonomicAction_iff_isCriticalContactAction IQ hL.continuous hLip w
      (fun t ↦ constrainedHerglotzPaths_action_eq_herglotzActionODE IQ hL.continuous hLip w t),
      isCriticalVakonomicAction_iff_isCriticalContactAction IQ hL.continuous hLip w hζ_act]
  rw [hHerg_eq, hvak_eq]; exact herglotz_principle_vakonomic IQ hL hLip w hζ_sm hζ_act

end BoundarylessMultiplier
end WithManifoldMultiplier
end MultiplierHerglotz
end Papers.arxiv_2211_17058
