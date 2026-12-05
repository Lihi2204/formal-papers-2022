/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Rigollet, Austin J. Stromme, "On
   the sample complexity of entropic optimal transport", arXiv:2206.13472 (v1),
   https://arxiv.org/abs/2206.13472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Duality

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Entropic optimal transport duality and bounded dual potentials

Specializes TauCeti's entropic optimal transport duality to `‖x - y‖ ^ 2` on
`EuclideanSpace ℝ (Fin d)` with inverse temperature `η > 0` (Sections 2 and 5.1 / Appendix B.1 of
Rigollet and Stromme, *On the sample complexity of entropic optimal transport*, arXiv:2206.13472).

## Main declarations

* `quadCost`, `quadCostTrunc`, `tempOfEta`, `entropicCost`, `entropicDualObj`, `gibbsDensity`,
  `existsUnique_optimalCoupling_quadCost`, `isGreatest_entropicDualObj`,
  `isGreatest_entropicDualObj_memLp_top`, `exists_ae_eq_add_const_of_entropicDualObj_eq`,
  `isOptimal_iff_isCoupling_gibbsDensity`, `isOptimal_iff_isCoupling_gibbsDensity_memLp_top`
* `popOptimalCoupling`, `popDualPotentialG`, `popDualPotentialF`, `popDensity`, `popBarycentricMap`,
  `abs_popDualPotentialG_le_one`, `neg_one_le_popDualPotentialF`, `popDualPotentialF_le_one`,
  `exp_neg_five_eta_le_popDensity`, `popDensity_le_exp_five_eta`, `norm_popBarycentricMap_le`,
  `integral_inner_popBarycentricMap`, `popBarycentricMap_isMin_L2`

## Source correspondence

`thm:entropic_ot_main` (Thm 1), `eqn:pi_star_defn`, `eqn:pop_dual_objective`, `eqn:pop_scaling`,
`prop:bded_dual`, `eqn:unif_bd` (Prop 2, population half), Eq. (19).
-/

public section

noncomputable section

open MeasureTheory InformationTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2206_13472

variable {d : ℕ}

/-! ### Quadratic cost, temperature, and Gibbs density -/

/-- The quadratic transport cost `(x, y) ↦ ‖x - y‖ ^ 2` on `EuclideanSpace ℝ (Fin d)`. -/
def quadCost (d : ℕ) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)

theorem continuous_quadCost (d : ℕ) : Continuous (quadCost d) :=
  ENNReal.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).norm.pow 2)

@[fun_prop] theorem measurable_quadCost (d : ℕ) : Measurable (quadCost d) :=
  (continuous_quadCost d).measurable

@[simp] theorem quadCost_ne_top (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : quadCost d z ≠ ∞ :=
  ENNReal.ofReal_ne_top

@[simp] theorem quadCost_toReal (d : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (quadCost d z).toReal = ‖z.1 - z.2‖ ^ 2 := ENNReal.toReal_ofReal (sq_nonneg _)

/-- The quadratic cost truncated at `(2 * R) ^ 2`. -/
def quadCostTrunc (d : ℕ) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  min (quadCost d z) (ENNReal.ofReal ((2 * R) ^ 2))

@[fun_prop] theorem measurable_quadCostTrunc (d : ℕ) (R : ℝ) :
    Measurable (quadCostTrunc d R) := (measurable_quadCost d).min measurable_const

theorem quadCostTrunc_le (d : ℕ) (R : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    quadCostTrunc d R z ≤ (((2 * R) ^ 2).toNNReal : ℝ≥0∞) := (min_le_right _ _).trans_eq rfl

/-- The regularization temperature `ε = η⁻¹` as a nonnegative real number. -/
def tempOfEta (η : ℝ) : ℝ≥0 := η⁻¹.toNNReal

@[simp] theorem coe_tempOfEta {η : ℝ} (hη : 0 < η) : (tempOfEta η : ℝ) = η⁻¹ :=
  Real.coe_toNNReal _ (inv_nonneg.2 hη.le)

theorem tempOfEta_ne_zero {η : ℝ} (hη : 0 < η) : tempOfEta η ≠ 0 :=
  (Real.toNNReal_pos.2 (inv_pos.2 hη)).ne'

/-- The entropic optimal transport cost `S(μ, ν)` at inverse temperature `η`. -/
def entropicCost (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (TauCeti.entropicTransportCost (quadCost d) (tempOfEta η) μ ν).toReal

theorem entropicCost_nonneg (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ entropicCost η μ ν := ENNReal.toReal_nonneg

/-- The dual objective `Φ(f, g)` for quadratic cost at inverse temperature `η`. -/
def entropicDualObj (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  TauCeti.entropicDualValue (quadCost d) (tempOfEta η) μ ν f g

theorem entropicDualObj_congr_ae {η : ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {f f' g g' : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[ν] g') :
    entropicDualObj η μ ν f g = entropicDualObj η μ ν f' g' :=
  TauCeti.entropicDualValue_congr_ae hf hg

theorem entropicDualObj_add_const_sub_const {η : ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f μ) (hg : Integrable g ν)
    (hmass : μ univ = ν univ) (c : ℝ) :
    entropicDualObj η μ ν (fun x ↦ f x + c) (fun y ↦ g y - c) = entropicDualObj η μ ν f g :=
  TauCeti.entropicDualValue_add_const_sub_const hf hg hmass c

/-- The Gibbs density `exp (-η * (‖x - y‖ ^ 2 - f x - g y))`. -/
def gibbsDensity (η : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-η * (‖x - y‖ ^ 2 - f x - g y))

theorem gibbsDensity_pos (η : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < gibbsDensity η f g x y := Real.exp_pos _

theorem gibbsDensity_nonneg (η : ℝ) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ gibbsDensity η f g x y :=
  (gibbsDensity_pos η f g x y).le

@[fun_prop] theorem measurable_gibbsDensity {η : ℝ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gibbsDensity η f g z.1 z.2) := by simp only [gibbsDensity]; fun_prop

/-- For `0 < η`, `gibbsDensity` coincides with `TauCeti.entropicGibbsFactor`. -/
theorem gibbsDensity_eq_entropicGibbsFactor {η : ℝ} (hη : 0 < η)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    gibbsDensity η f g x y =
      TauCeti.entropicGibbsFactor (quadCost d) (tempOfEta η) f g (x, y) := by
  rw [gibbsDensity, TauCeti.entropicGibbsFactor_of_ne_top (quadCost_ne_top d (x, y)),
    quadCost_toReal, coe_tempOfEta hη]
  congr 1; rw [div_inv_eq_mul]; ring

private theorem withDensity_gibbsDensity_eq {η : ℝ} (hη : 0 < η)
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ((P.prod Q).withDensity fun z ↦ ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) =
      (P.prod Q).withDensity fun z ↦ ENNReal.ofReal
        (TauCeti.entropicGibbsFactor (quadCost d) (tempOfEta η) f g z) :=
  congrArg ((P.prod Q).withDensity ·) (funext fun _ ↦
    congrArg ENNReal.ofReal (gibbsDensity_eq_entropicGibbsFactor hη _ _ _ _))

/-! ### Truncated-cost bridge for bounded-support measures -/

section TruncatedBridge
variable {P Q : Measure (EuclideanSpace ℝ (Fin d))}

/-- On any coupling of bounded-support measures, `quadCost` agrees a.e. with `quadCostTrunc`. -/
theorem ae_quadCost_eq_quadCostTrunc_of_isCoupling {R : ℝ}
    (hP : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQ : ∀ᵐ y ∂Q, ‖y‖ ≤ R)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : TauCeti.IsCoupling π P Q) : ∀ᵐ z ∂π, quadCost d z = quadCostTrunc d R z := by
  filter_upwards [hπ.measurePreserving_fst.quasiMeasurePreserving.ae hP,
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae hQ] with z hz1 hz2
  rw [quadCostTrunc, min_eq_left]
  exact ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le z.1 z.2).trans (by linarith)) 2)

theorem ae_quadCost_eq_quadCostTrunc_prod [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : ℝ} (hP : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQ : ∀ᵐ y ∂Q, ‖y‖ ≤ R) :
    ∀ᵐ z ∂P.prod Q, quadCost d z = quadCostTrunc d R z :=
  ae_quadCost_eq_quadCostTrunc_of_isCoupling hP hQ (TauCeti.isCoupling_prod P Q)

theorem lintegral_quadCost_eq_quadCostTrunc {R : ℝ} (hP : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (hQ : ∀ᵐ y ∂Q, ‖y‖ ≤ R) {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : TauCeti.IsCoupling π P Q) : ∫⁻ z, quadCost d z ∂π = ∫⁻ z, quadCostTrunc d R z ∂π :=
  lintegral_congr_ae (ae_quadCost_eq_quadCostTrunc_of_isCoupling hP hQ hπ)

theorem entropicTransportCost_quadCost_eq_trunc {R : ℝ} (hP : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (hQ : ∀ᵐ y ∂Q, ‖y‖ ≤ R) (ε : ℝ≥0) : TauCeti.entropicTransportCost (quadCost d) ε P Q =
      TauCeti.entropicTransportCost (quadCostTrunc d R) ε P Q := by
  simp only [TauCeti.entropicTransportCost_def]
  exact iInf_congr fun _ ↦ iInf_congr fun hπ ↦ by rw [lintegral_quadCost_eq_quadCostTrunc hP hQ hπ]

theorem entropicTransportCost_quadCost_ne_top [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : ℝ} (hP : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQ : ∀ᵐ y ∂Q, ‖y‖ ≤ R) (ε : ℝ≥0) :
    TauCeti.entropicTransportCost (quadCost d) ε P Q ≠ ∞ :=
  (entropicTransportCost_quadCost_eq_trunc hP hQ ε).symm ▸
    TauCeti.entropicTransportCost_ne_top_of_ae_le (ae_of_all _ (quadCostTrunc_le d R)) ε

theorem entropicGibbsFactor_quadCost_ae_eq_trunc [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : ℝ} (hP : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQ : ∀ᵐ y ∂Q, ‖y‖ ≤ R) (ε : ℝ≥0)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : TauCeti.entropicGibbsFactor (quadCost d) ε f g
      =ᵐ[P.prod Q] TauCeti.entropicGibbsFactor (quadCostTrunc d R) ε f g :=
  (ae_quadCost_eq_quadCostTrunc_prod hP hQ).mono fun z hz ↦ by
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadCost_ne_top d z),
      TauCeti.entropicGibbsFactor_of_ne_top (hz ▸ quadCost_ne_top d z), hz]

theorem entropicDualValue_quadCost_eq_trunc [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : ℝ} (hP : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQ : ∀ᵐ y ∂Q, ‖y‖ ≤ R) (ε : ℝ≥0)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : TauCeti.entropicDualValue (quadCost d) ε P Q f g =
      TauCeti.entropicDualValue (quadCostTrunc d R) ε P Q f g := by
  simp only [TauCeti.entropicDualValue_def]; congr 2
  exact integral_congr_ae
    ((entropicGibbsFactor_quadCost_ae_eq_trunc hP hQ ε f g).mono fun _ hz ↦ congrArg (· - 1) hz)

theorem isOptimalCoupling_quadCost_iff_trunc {R : ℝ} (hP : ∀ᵐ x ∂P, ‖x‖ ≤ R)
    (hQ : ∀ᵐ y ∂Q, ‖y‖ ≤ R) (ε : ℝ≥0)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : TauCeti.IsCoupling π P Q) : (∫⁻ z, quadCost d z ∂π + ε * klDiv π (P.prod Q) =
      TauCeti.entropicTransportCost (quadCost d) ε P Q) ↔ (∫⁻ z, quadCostTrunc d R z ∂π +
        ε * klDiv π (P.prod Q) = TauCeti.entropicTransportCost (quadCostTrunc d R) ε P Q) := by
  rw [lintegral_quadCost_eq_quadCostTrunc hP hQ hπ, entropicTransportCost_quadCost_eq_trunc hP hQ]

end TruncatedBridge

/-! ### Theorem 1: Strong duality for entropic optimal transport -/

section StrongDuality
variable {P Q : Measure (EuclideanSpace ℝ (Fin d))}

/-- Existence and uniqueness of the primal optimal coupling (`thm:entropic_ot_main`). -/
theorem existsUnique_optimalCoupling_quadCost [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hsupp : ∃ R : ℝ, 0 ≤ R ∧ (∀ᵐ x ∂P, ‖x‖ ≤ R) ∧ (∀ᵐ y ∂Q, ‖y‖ ≤ R))
    {η : ℝ} (hη : 0 < η) :
    ∃! π, TauCeti.IsCoupling π P Q ∧
      ∫⁻ z, quadCost d z ∂π + (tempOfEta η : ℝ≥0∞) * klDiv π (P.prod Q) =
        TauCeti.entropicTransportCost (quadCost d) (tempOfEta η) P Q := by
  obtain ⟨R, _, hP, hQ⟩ := hsupp
  obtain ⟨π, hπ, hopt, -⟩ :=
    TauCeti.exists_isCoupling_lintegral_add_mul_klDiv_eq_entropicTransportCost (μ := P) (ν := Q)
      (measurable_quadCostTrunc d R) (quadCostTrunc_le d R) (tempOfEta_ne_zero hη)
  have hπopt := (isOptimalCoupling_quadCost_iff_trunc hP hQ (tempOfEta η) hπ).2 hopt
  refine ⟨π, ⟨hπ, hπopt⟩, fun σ ⟨hσ, hσopt⟩ ↦ ?_⟩
  have := isProbabilityMeasure_tilted (TauCeti.MeasureTheory.integrable_exp_neg_of_ae_nonneg
    (((measurable_quadCost d).ennreal_toReal.div_const _).aemeasurable)
    (ae_of_all _ fun _ ↦ by positivity) :
    Integrable (fun z ↦ Real.exp (-((quadCost d z).toReal / tempOfEta η))) (P.prod Q))
  have iff_S {γ} (hγ : TauCeti.IsCoupling γ P Q) :=
    (TauCeti.lintegral_add_mul_klDiv_eq_entropicTransportCost_iff hγ
      (measurable_quadCost d).aemeasurable (ae_of_all _ (quadCost_ne_top d))
      (tempOfEta_ne_zero hη)).1
  refine hσ.eq_of_klDiv_eq_schroedingerValue hπ (iff_S hσ hσopt) (iff_S hπ hπopt) fun hinf ↦
    entropicTransportCost_quadCost_ne_top hP hQ (tempOfEta η) ?_
  rw [TauCeti.entropicTransportCost_eq_mul_schroedingerValue_add
    (measurable_quadCost d).aemeasurable (ae_of_all _ (quadCost_ne_top d))
    (tempOfEta_ne_zero hη), hinf, ENNReal.mul_top (ENNReal.coe_ne_zero.2 (tempOfEta_ne_zero hη)),
    top_add]

private theorem ae_gibbsDensity_eq_trunc [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {R : ℝ} (hP : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQ : ∀ᵐ y ∂Q, ‖y‖ ≤ R) {η : ℝ} (hη : 0 < η)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) : (fun z ↦ gibbsDensity η u v z.1 z.2) =ᵐ[P.prod Q]
      TauCeti.entropicGibbsFactor (quadCostTrunc d R) (tempOfEta η) u v :=
  (entropicGibbsFactor_quadCost_ae_eq_trunc hP hQ (tempOfEta η) u v).mono fun _ hz ↦ by
    dsimp only; rw [gibbsDensity_eq_entropicGibbsFactor hη, hz]

/-- Strong duality (`thm:entropic_ot_main`, dual attainment): `entropicCost η P Q` is the
maximum of `entropicDualObj` over integrable potentials with integrable Gibbs density. -/
theorem isGreatest_entropicDualObj [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hsupp : ∃ R : ℝ, 0 ≤ R ∧ (∀ᵐ x ∂P, ‖x‖ ≤ R) ∧ (∀ᵐ y ∂Q, ‖y‖ ≤ R)) {η : ℝ} (hη : 0 < η) :
    IsGreatest {r : ℝ | ∃ (f g : EuclideanSpace ℝ (Fin d) → ℝ), Integrable f P ∧
        Integrable g Q ∧ Integrable (fun z ↦ gibbsDensity η f g z.1 z.2) (P.prod Q) ∧
        entropicDualObj η P Q f g = r} (entropicCost η P Q) := by
  obtain ⟨R, _, hP, hQ⟩ := hsupp
  obtain ⟨⟨f, g, hf, hg, hexp, hval⟩, hmax⟩ := TauCeti.isGreatest_entropicDualValue_integrable
    (μ := P) (ν := Q) (measurable_quadCostTrunc d R) (quadCostTrunc_le d R)
    (tempOfEta_ne_zero hη)
  refine ⟨⟨f, g, hf, hg, (integrable_congr (ae_gibbsDensity_eq_trunc hP hQ hη f g)).2 hexp,
    by rw [entropicDualObj, entropicDualValue_quadCost_eq_trunc hP hQ, hval, entropicCost,
      entropicTransportCost_quadCost_eq_trunc hP hQ]⟩, fun r ⟨u, v, hu, hv, hexpuv, hr⟩ ↦ ?_⟩
  subst hr
  have hle := hmax ⟨u, v, hu, hv, (integrable_congr (ae_gibbsDensity_eq_trunc hP hQ hη u v)).1
    hexpuv, rfl⟩
  rw [← entropicDualValue_quadCost_eq_trunc hP hQ] at hle
  rwa [entropicDualObj, entropicCost, entropicTransportCost_quadCost_eq_trunc hP hQ]

/-- Strong duality (`thm:entropic_ot_main`, $L^\infty(P) \times L^\infty(Q)$ attainment):
`entropicCost η P Q` is the maximum of `entropicDualObj` over bounded (`MemLp · ⊤`)
potentials, attained by measurable uniformly bounded potentials `(f₀, g₀)`. -/
theorem isGreatest_entropicDualObj_memLp_top [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hsupp : ∃ R : ℝ, 0 ≤ R ∧ (∀ᵐ x ∂P, ‖x‖ ≤ R) ∧ (∀ᵐ y ∂Q, ‖y‖ ≤ R)) {η : ℝ} (hη : 0 < η) :
    IsGreatest {r : ℝ | ∃ (f g : EuclideanSpace ℝ (Fin d) → ℝ), MemLp f ⊤ P ∧
        MemLp g ⊤ Q ∧ entropicDualObj η P Q f g = r} (entropicCost η P Q) := by
  obtain ⟨R, _, hP, hQ⟩ := hsupp
  obtain ⟨f, g, C, hf, hg, hfC, hgC, hval⟩ :=
    TauCeti.exists_entropicDualValue_eq_toReal_entropicTransportCost (μ := P) (ν := Q)
      (measurable_quadCostTrunc d R) (quadCostTrunc_le d R) (tempOfEta_ne_zero hη)
  have hf_mem : MemLp f ⊤ P := memLp_top_of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)
  have hg_mem : MemLp g ⊤ Q := memLp_top_of_bound hg.aestronglyMeasurable C (ae_of_all _ hgC)
  refine ⟨⟨f, g, hf_mem, hg_mem, ?_⟩, fun r ⟨u, v, hu, hv, hr⟩ ↦ ?_⟩
  · rw [entropicDualObj, entropicDualValue_quadCost_eq_trunc hP hQ, hval, entropicCost,
      entropicTransportCost_quadCost_eq_trunc hP hQ]
  · subst hr
    have hu_int : Integrable u P := hu.integrable le_top
    have hv_int : Integrable v Q := hv.integrable le_top
    have hu_ess : eLpNormEssSup u P < ⊤ := by
      simpa only [eLpNorm_exponent_top hu.aestronglyMeasurable] using hu.eLpNorm_lt_top
    have hv_ess : eLpNormEssSup v Q < ⊤ := by
      simpa only [eLpNorm_exponent_top hv.aestronglyMeasurable] using hv.eLpNorm_lt_top
    let Cu : ℝ := (eLpNormEssSup u P).toReal
    let Cv : ℝ := (eLpNormEssSup v Q).toReal
    have hCu : ∀ᵐ x ∂P, ‖u x‖ ≤ Cu := (ae_le_eLpNormEssSup (f := u) (μ := P)).mono fun x hx ↦ by
      simpa [Cu, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_le_toReal eNorm_ne_top hu_ess.ne] using
        ENNReal.toReal_mono hu_ess.ne hx
    have hCv : ∀ᵐ y ∂Q, ‖v y‖ ≤ Cv := (ae_le_eLpNormEssSup (f := v) (μ := Q)).mono fun y hy ↦ by
      simpa [Cv, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_le_toReal eNorm_ne_top hv_ess.ne] using
        ENNReal.toReal_mono hv_ess.ne hy
    have hexp_uv : Integrable (fun z ↦ gibbsDensity η u v z.1 z.2) (P.prod Q) := by
      have hm : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          gibbsDensity η u v z.1 z.2) (P.prod Q) := by
        refine Real.continuous_exp.measurable.comp_aemeasurable ?_
        refine (((((continuous_fst.sub continuous_snd).norm.pow 2).measurable.aemeasurable.sub
          (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst)).sub
          (hv.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)).const_mul (-η))
      refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (η * (Cu + Cv))) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hCu,
        Measure.quasiMeasurePreserving_snd.ae hCv] with z hzu hzv
      rw [Real.norm_of_nonneg (gibbsDensity_nonneg _ _ _ _ _), gibbsDensity, Real.exp_le_exp]
      have hxu : u z.1 ≤ Cu := (abs_le.1 (by simpa [Real.norm_eq_abs] using hzu)).2
      have hyv : v z.2 ≤ Cv := (abs_le.1 (by simpa [Real.norm_eq_abs] using hzv)).2
      nlinarith [sq_nonneg ‖z.1 - z.2‖]
    exact (isGreatest_entropicDualObj ⟨R, by assumption, hP, hQ⟩ hη).2
      ⟨u, v, hu_int, hv_int, hexp_uv, rfl⟩

/-- Uniqueness of optimal dual potentials up to `(f + c, g - c)` (`thm:entropic_ot_main`). -/
theorem exists_ae_eq_add_const_of_entropicDualObj_eq [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hsupp : ∃ R : ℝ, 0 ≤ R ∧ (∀ᵐ x ∂P, ‖x‖ ≤ R) ∧ (∀ᵐ y ∂Q, ‖y‖ ≤ R))
    {η : ℝ} (hη : 0 < η) {f f' g g' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f P) (hg : Integrable g Q)
    (hexp : Integrable (fun z ↦ gibbsDensity η f g z.1 z.2) (P.prod Q))
    (h : entropicDualObj η P Q f g = entropicCost η P Q)
    (hf' : Integrable f' P) (hg' : Integrable g' Q)
    (hexp' : Integrable (fun z ↦ gibbsDensity η f' g' z.1 z.2) (P.prod Q))
    (h' : entropicDualObj η P Q f' g' = entropicCost η P Q) :
    ∃ c : ℝ, f =ᵐ[P] (fun x ↦ f' x + c) ∧ g =ᵐ[Q] (fun y ↦ g' y - c) := by
  obtain ⟨R, _, hP, hQ⟩ := hsupp
  obtain ⟨π, ⟨hπ, hπopt⟩, -⟩ := existsUnique_optimalCoupling_quadCost ⟨R, by assumption, hP, hQ⟩ hη
  rw [entropicDualObj, entropicCost, ← hπopt] at h h'
  exact hπ.exists_ae_eq_add_const_of_entropicDualValue_eq (IsProbabilityMeasure.ne_zero P)
    (measurable_quadCost d).aemeasurable (ae_of_all _ (quadCost_ne_top d))
    (tempOfEta_ne_zero hη) (hπopt ▸ entropicTransportCost_quadCost_ne_top hP hQ _) hf hg
    (hexp.congr (ae_of_all _ fun z ↦ gibbsDensity_eq_entropicGibbsFactor hη f g z.1 z.2)) h hf'
    hg' (hexp'.congr (ae_of_all _ fun z ↦ gibbsDensity_eq_entropicGibbsFactor hη f' g' z.1 z.2)) h'

private theorem gibbsDensity_isOptimal_of_isCoupling [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {R : ℝ} (hP : ∀ᵐ x ∂P, ‖x‖ ≤ R) (hQ : ∀ᵐ y ∂Q, ‖y‖ ≤ R)
    {η : ℝ} (hη : 0 < η) {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f P)
    (hg : Integrable g Q) (hexp : Integrable (fun z ↦ gibbsDensity η f g z.1 z.2) (P.prod Q))
    (hπ : TauCeti.IsCoupling ((P.prod Q).withDensity fun z ↦
      ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) P Q) :
    (∫⁻ z, quadCost d z ∂((P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) +
      (tempOfEta η : ℝ≥0∞) * klDiv ((P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) (P.prod Q) =
      TauCeti.entropicTransportCost (quadCost d) (tempOfEta η) P Q) ∧
      entropicDualObj η P Q f g = entropicCost η P Q := by
  have hopt := hπ.lintegral_add_mul_klDiv_eq_entropicTransportCost_of_eq_withDensity
    (measurable_quadCost d).aemeasurable (ae_of_all _ (quadCost_ne_top d)) (tempOfEta_ne_zero hη)
    (by congr 1; funext z; rw [gibbsDensity, quadCost_toReal, coe_tempOfEta hη]
        congr 2; rw [div_inv_eq_mul]; ring) hf hg
  have hcs := hπ.entropicDualValue_eq_toReal_lintegral_add_mul_klDiv_iff
    (measurable_quadCost d).aemeasurable (tempOfEta_ne_zero hη) hf hg
    (hexp.congr (ae_of_all _ fun z ↦ gibbsDensity_eq_entropicGibbsFactor hη f g z.1 z.2))
    (hopt ▸ entropicTransportCost_quadCost_ne_top hP hQ _)
  rw [hopt] at hcs; exact ⟨hopt, hcs.2 (withDensity_gibbsDensity_eq hη P Q f g)⟩

/-- Complementary slackness (`thm:entropic_ot_main`): `(f, g)` attains `entropicCost η P Q` iff
the weighted product measure with density `gibbsDensity η f g` is a coupling of `P` and `Q`. -/
theorem isOptimal_iff_isCoupling_gibbsDensity [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hsupp : ∃ R : ℝ, 0 ≤ R ∧ (∀ᵐ x ∂P, ‖x‖ ≤ R) ∧ (∀ᵐ y ∂Q, ‖y‖ ≤ R))
    {η : ℝ} (hη : 0 < η) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f P) (hg : Integrable g Q)
    (hexp : Integrable (fun z ↦ gibbsDensity η f g z.1 z.2) (P.prod Q)) :
    entropicDualObj η P Q f g = entropicCost η P Q ↔
      TauCeti.IsCoupling ((P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) P Q := by
  obtain ⟨R, _, hP, hQ⟩ := hsupp
  refine ⟨fun hopt ↦ ?_, fun hσ ↦ (gibbsDensity_isOptimal_of_isCoupling hP hQ hη hf hg hexp hσ).2⟩
  obtain ⟨π, ⟨hπ, hπopt⟩, -⟩ := existsUnique_optimalCoupling_quadCost ⟨R, by assumption, hP, hQ⟩ hη
  have hcs := hπ.entropicDualValue_eq_toReal_lintegral_add_mul_klDiv_iff
    (measurable_quadCost d).aemeasurable (tempOfEta_ne_zero hη) hf hg
    (hexp.congr (ae_of_all _ fun z ↦ gibbsDensity_eq_entropicGibbsFactor hη f g z.1 z.2))
    (hπopt ▸ entropicTransportCost_quadCost_ne_top hP hQ _)
  rw [hπopt, ← withDensity_gibbsDensity_eq hη] at hcs; exact (hcs.1 hopt) ▸ hπ

/-- Complementary slackness (`thm:entropic_ot_main`, $L^\infty(P) \times L^\infty(Q)$ version):
for `(f, g) ∈ L^∞(P) × L^∞(Q)`, `(f, g)` attains `entropicCost η P Q` iff the weighted product
measure with density `gibbsDensity η f g` is a coupling of `P` and `Q`. -/
theorem isOptimal_iff_isCoupling_gibbsDensity_memLp_top [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hsupp : ∃ R : ℝ, 0 ≤ R ∧ (∀ᵐ x ∂P, ‖x‖ ≤ R) ∧ (∀ᵐ y ∂Q, ‖y‖ ≤ R))
    {η : ℝ} (hη : 0 < η) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f ⊤ P) (hg : MemLp g ⊤ Q) :
    entropicDualObj η P Q f g = entropicCost η P Q ↔
      TauCeti.IsCoupling ((P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) P Q := by
  have hf_ess : eLpNormEssSup f P < ⊤ := by
    simpa only [eLpNorm_exponent_top hf.aestronglyMeasurable] using hf.eLpNorm_lt_top
  have hg_ess : eLpNormEssSup g Q < ⊤ := by
    simpa only [eLpNorm_exponent_top hg.aestronglyMeasurable] using hg.eLpNorm_lt_top
  let Cf : ℝ := (eLpNormEssSup f P).toReal
  let Cg : ℝ := (eLpNormEssSup g Q).toReal
  have hCf : ∀ᵐ x ∂P, ‖f x‖ ≤ Cf := (ae_le_eLpNormEssSup (f := f) (μ := P)).mono fun x hx ↦ by
    simpa [Cf, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_le_toReal eNorm_ne_top hf_ess.ne] using
      ENNReal.toReal_mono hf_ess.ne hx
  have hCg : ∀ᵐ y ∂Q, ‖g y‖ ≤ Cg := (ae_le_eLpNormEssSup (f := g) (μ := Q)).mono fun y hy ↦ by
    simpa [Cg, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_le_toReal eNorm_ne_top hg_ess.ne] using
      ENNReal.toReal_mono hg_ess.ne hy
  have hexp : Integrable (fun z ↦ gibbsDensity η f g z.1 z.2) (P.prod Q) := by
    have hm : AEMeasurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        gibbsDensity η f g z.1 z.2) (P.prod Q) := by
      refine Real.continuous_exp.measurable.comp_aemeasurable ?_
      refine (((((continuous_fst.sub continuous_snd).norm.pow 2).measurable.aemeasurable.sub
        (hf.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).sub
        (hg.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).const_mul (-η))
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (η * (Cf + Cg))) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hCf,
      Measure.quasiMeasurePreserving_snd.ae hCg] with z hzf hzg
    rw [Real.norm_of_nonneg (gibbsDensity_nonneg _ _ _ _ _), gibbsDensity, Real.exp_le_exp]
    have hxf : f z.1 ≤ Cf := (abs_le.1 (by simpa [Real.norm_eq_abs] using hzf)).2
    have hyg : g z.2 ≤ Cg := (abs_le.1 (by simpa [Real.norm_eq_abs] using hzg)).2
    nlinarith [sq_nonneg ‖z.1 - z.2‖]
  exact isOptimal_iff_isCoupling_gibbsDensity hsupp hη (hf.integrable le_top)
    (hg.integrable le_top) hexp

/-- When the Gibbs density defines a coupling `π` of `P` and `Q`, `π` is the primal minimizer
for `quadCost d` and `(f, g)` attains `entropicCost`. -/
theorem isOptimalCoupling_withDensity_of_isCoupling_gibbsDensity [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hsupp : ∃ R : ℝ, 0 ≤ R ∧ (∀ᵐ x ∂P, ‖x‖ ≤ R) ∧ (∀ᵐ y ∂Q, ‖y‖ ≤ R))
    {η : ℝ} (hη : 0 < η) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f P) (hg : Integrable g Q)
    (hπ : TauCeti.IsCoupling ((P.prod Q).withDensity fun z ↦
      ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) P Q) :
    (∫⁻ z, quadCost d z ∂((P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) +
      (tempOfEta η : ℝ≥0∞) * klDiv ((P.prod Q).withDensity fun z ↦
        ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) (P.prod Q) =
      TauCeti.entropicTransportCost (quadCost d) (tempOfEta η) P Q) ∧
      entropicDualObj η P Q f g = entropicCost η P Q := by
  obtain ⟨R, _, hP, hQ⟩ := hsupp
  have h1 : ∫⁻ z, ENNReal.ofReal (gibbsDensity η f g z.1 z.2) ∂P.prod Q = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hπ.measure_univ_left,
      measure_univ]
  have hm := (Real.continuous_exp.measurable.comp_aemeasurable (((((continuous_fst.sub
    continuous_snd).norm.pow 2).measurable.aemeasurable.sub
    (hf.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst)).sub (hg.aestronglyMeasurable.aemeasurable
      |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).const_mul (-η)))
    |>.aestronglyMeasurable
  exact gibbsDensity_isOptimal_of_isCoupling hP hQ hη hf hg ⟨hm, by
    rw [HasFiniteIntegral]
    simpa only [Real.eNorm_eq_ofReal (gibbsDensity_nonneg _ _ _ _ _), h1] using ENNReal.one_lt_top⟩
    hπ

end StrongDuality

/-! ### Canonical population objects and Proposition 2 -/

section Population
variable {μ ν : Measure (EuclideanSpace ℝ (Fin d))}

private theorem integrable_exp_quad {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsFiniteMeasure m] {η C : ℝ} (hη : 0 ≤ η) (a b : α → EuclideanSpace ℝ (Fin d))
    (u v : α → ℝ) (ha : Measurable a) (hb : Measurable b) (hu : Measurable u)
    (hv : Measurable v) (hC : ∀ z, u z + v z ≤ C) :
    Integrable (fun z ↦ Real.exp (-η * (‖a z - b z‖ ^ 2 - u z - v z))) m :=
  Integrable.of_bound (μ := m) (by fun_prop : Measurable fun z ↦
    Real.exp (-η * (‖a z - b z‖ ^ 2 - u z - v z))).aestronglyMeasurable (Real.exp (η * C))
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      nlinarith [hC z, sq_nonneg ‖a z - b z‖])

private theorem integrable_exp_mul_of_abs_le (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure m] {η C : ℝ} (hη : 0 ≤ η) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) (hfC : ∀ x, |f x| ≤ C) : Integrable (fun x ↦ Real.exp (η * f x)) m :=
  Integrable.of_bound (μ := m) (by fun_prop : Measurable fun x ↦
    Real.exp (η * f x)).aestronglyMeasurable (Real.exp (η * C)) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (abs_le.1 (hfC x)).2 hη)

private theorem exists_popOptimalCoupling_aux (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      0 < η → IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        TauCeti.IsCoupling π μ ν ∧
          ∫⁻ z, quadCost d z ∂π + (tempOfEta η : ℝ≥0∞) * klDiv π (μ.prod ν) =
            TauCeti.entropicTransportCost (quadCost d) (tempOfEta η) μ ν := by
  by_cases h : 0 < η ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) ∧ (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
  · rcases h with ⟨hη, _, _, hμ, hν⟩
    obtain ⟨π, hopt, -⟩ := existsUnique_optimalCoupling_quadCost ⟨1 / 2, by norm_num, hμ, hν⟩ hη
    exact ⟨π, fun _ _ _ _ _ ↦ hopt⟩
  · exact ⟨μ.prod ν, fun a b c e f ↦ False.elim (h ⟨a, b, c, e, f⟩)⟩

/-- The canonical population optimal coupling `π_⋆` (`eqn:pi_star_defn`). -/
def popOptimalCoupling (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Classical.choose (exists_popOptimalCoupling_aux η μ ν)

/-- `popOptimalCoupling η μ ν` is a coupling of `μ` and `ν`. -/
theorem popOptimalCoupling_isCoupling [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    TauCeti.IsCoupling (popOptimalCoupling η μ ν) μ ν :=
  (Classical.choose_spec (exists_popOptimalCoupling_aux η μ ν) hη ‹_› ‹_› hμ hν).1

/-- `popOptimalCoupling η μ ν` attains the population entropic optimal transport cost. -/
theorem popOptimalCoupling_isOptimal [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    ∫⁻ z, quadCost d z ∂popOptimalCoupling η μ ν +
        (tempOfEta η : ℝ≥0∞) * klDiv (popOptimalCoupling η μ ν) (μ.prod ν) =
      TauCeti.entropicTransportCost (quadCost d) (tempOfEta η) μ ν :=
  (Classical.choose_spec (exists_popOptimalCoupling_aux η μ ν) hη ‹_› ‹_› hμ hν).2

private theorem ae_lintegral_gibbsDensity_eq_one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (hg : Measurable g) {C : ℝ} (hfC : ∀ x, |f x| ≤ C) (hgC : ∀ y, |g y| ≤ C)
    (hπ : TauCeti.IsCoupling ((μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) μ ν) :
    (∀ᵐ x ∂μ, ∫ y, gibbsDensity η f g x y ∂ν = 1) ∧
      (∀ᵐ y ∂ν, ∫ x, gibbsDensity η f g x y ∂μ = 1) := by
  have hd : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (gibbsDensity η f g z.1 z.2) := (measurable_gibbsDensity hf hg).ennreal_ofReal
  have hreal {γ : Measure (EuclideanSpace ℝ (Fin d))} {k : EuclideanSpace ℝ (Fin d) → ℝ}
      (hi : Integrable k γ) (hk0 : ∀ x, 0 ≤ k x) (h1 : ∫⁻ x, ENNReal.ofReal (k x) ∂γ = 1) :
      ∫ x, k x ∂γ = 1 := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hk0) zero_le_one).1 (by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hk0), h1, ENNReal.ofReal_one])
  refine ⟨(ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hd.lintegral_prod_right' measurable_const
    fun s hs _ ↦ calc ∫⁻ x in s, ∫⁻ y, ENNReal.ofReal (gibbsDensity η f g x y) ∂ν ∂μ
      _ = ∫⁻ z in s ×ˢ univ, ENNReal.ofReal (gibbsDensity η f g z.1 z.2) ∂μ.prod ν := by
            rw [setLIntegral_prod _ hd.aemeasurable, Measure.restrict_univ]
      _ = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂μ := by
            rw [← withDensity_apply _ (hs.prod MeasurableSet.univ), hπ.measure_prod_univ hs,
              setLIntegral_one]).mono fun x hx ↦ hreal (integrable_exp_quad ν hη.le _ id _ g
    measurable_const measurable_id measurable_const hg fun y ↦ add_le_add (abs_le.1 (hfC x)).2
      (abs_le.1 (hgC y)).2) (fun _ ↦ gibbsDensity_nonneg _ _ _ _ _) hx,
    (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hd.lintegral_prod_left' measurable_const
    fun t ht _ ↦ calc ∫⁻ y in t, ∫⁻ x, ENNReal.ofReal (gibbsDensity η f g x y) ∂μ ∂ν
      _ = ∫⁻ z in univ ×ˢ t, ENNReal.ofReal (gibbsDensity η f g z.1 z.2) ∂μ.prod ν := by
            rw [← Measure.prod_restrict, Measure.restrict_univ,
              lintegral_prod_symm _ hd.aemeasurable]
      _ = ∫⁻ _ in t, (1 : ℝ≥0∞) ∂ν := by
            rw [← withDensity_apply _ (MeasurableSet.univ.prod ht), hπ.measure_univ_prod ht,
              setLIntegral_one]).mono fun y hy ↦ hreal (integrable_exp_quad μ hη.le id _ f _
    measurable_id measurable_const hf measurable_const fun x ↦ add_le_add (abs_le.1 (hfC x)).2
      (abs_le.1 (hgC y)).2) (fun _ ↦ gibbsDensity_nonneg _ _ _ _ _) hy⟩

private theorem one_le_integral_exp_of_nonneg [IsProbabilityMeasure μ] {η C : ℝ} (hη : 0 ≤ η)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hfC : ∀ x, |f x| ≤ C)
    (hnonneg : 0 ≤ ∫ x, f x ∂μ) : 1 ≤ ∫ x, Real.exp (η * f x) ∂μ := by
  have hjen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ mem_univ _) ((Integrable.of_bound (μ := μ) hf.aestronglyMeasurable C
      (ae_of_all _ hfC)).const_mul η) (integrable_exp_mul_of_abs_le μ hη hf hfC)
  rw [integral_const_mul] at hjen
  exact (Real.one_le_exp_iff.2 (mul_nonneg hη hnonneg)).trans hjen

private theorem ae_potential_le_one [IsProbabilityMeasure ν] {η C : ℝ} (hη : 0 < η)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ x y, K x y = Real.exp (-η * (‖x - y‖ ^ 2 - u x - v y)))
    (hu : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hv : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    (hrow : ∀ᵐ x ∂μ, ∫ y, K x y ∂ν = 1) (hvC : ∀ y, |v y| ≤ C) (hvm : Measurable v)
    (hJ : 1 ≤ ∫ y, Real.exp (η * v y) ∂ν) (hKint : ∀ x, Integrable (fun y ↦ K x y) ν) :
    ∀ᵐ x ∂μ, u x ≤ 1 := by
  filter_upwards [hu, hrow] with x _ hxrow
  have hmono := integral_mono_ae ((integrable_exp_mul_of_abs_le ν hη.le hvm hvC).const_mul
    (Real.exp (-η + η * u x))) (hKint x) (hv.mono fun y _ ↦ by
      dsimp only
      have hsq : ‖x - y‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith))
      rw [← Real.exp_add, hK x y, Real.exp_le_exp]; nlinarith)
  rw [integral_const_mul, hxrow] at hmono
  have := mul_le_mul_of_nonneg_left hJ (Real.exp_pos (-η + η * u x)).le
  have hprod : -η + η * u x ≤ 0 := Real.exp_le_one_iff.1 (by linarith)
  nlinarith

private theorem ae_neg_one_le_potential [IsProbabilityMeasure ν] {η : ℝ} (hη : 0 < η)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ x y, K x y = Real.exp (-η * (‖x - y‖ ^ 2 - u x - v y)))
    (hv_le : ∀ᵐ y ∂ν, v y ≤ 1) (hrow : ∀ᵐ x ∂μ, ∫ y, K x y ∂ν = 1)
    (hKint : ∀ x, Integrable (fun y ↦ K x y) ν) : ∀ᵐ x ∂μ, -1 ≤ u x := by
  filter_upwards [hrow] with x hxrow
  have hmono := integral_mono_ae (hKint x) (integrable_const _) (hv_le.mono fun y hvy ↦ by
    rw [hK x y, Real.exp_le_exp]; nlinarith [sq_nonneg ‖x - y‖] :
      ∀ᵐ y ∂ν, K x y ≤ Real.exp (η * (1 + u x)))
  rw [hxrow, integral_const, probReal_univ, smul_eq_mul, one_mul, Real.one_le_exp_iff] at hmono
  nlinarith

private theorem exists_popDualPotentialG_aux (η : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Measurable g ∧ (∀ y, |g y| ≤ 1) ∧
      (0 < η → IsProbabilityMeasure μ → IsProbabilityMeasure ν →
        (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) → (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) →
        (∫ y, g y ∂ν = 0) ∧ ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ entropicDualObj η μ ν f g = entropicCost η μ ν ∧
          popOptimalCoupling η μ ν = (μ.prod ν).withDensity fun z ↦
            ENNReal.ofReal (gibbsDensity η f g z.1 z.2)) := by
  by_cases h : 0 < η ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) ∧ (∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
  swap
  · exact ⟨0, measurable_const, fun _ ↦ by simp, fun a b c e f ↦ False.elim (h ⟨a, b, c, e, f⟩)⟩
  rcases h with ⟨hη, _, _, hμ, hν⟩
  obtain ⟨f₀, g₀, C₀, hf₀m, hg₀m, hf₀C, hg₀C, hval₀⟩ :=
    TauCeti.exists_entropicDualValue_eq_toReal_entropicTransportCost (μ := μ) (ν := ν)
      (measurable_quadCostTrunc d (1 / 2)) (quadCostTrunc_le d (1 / 2)) (tempOfEta_ne_zero hη)
  have hf₀i := Integrable.of_bound (μ := μ) hf₀m.aestronglyMeasurable C₀ (ae_of_all _ hf₀C)
  have hg₀i := Integrable.of_bound (μ := ν) hg₀m.aestronglyMeasurable C₀ (ae_of_all _ hg₀C)
  let c₀ := ∫ y, g₀ y ∂ν
  let f₁ (x : EuclideanSpace ℝ (Fin d)) := f₀ x + c₀
  let g₁ (y : EuclideanSpace ℝ (Fin d)) := g₀ y - c₀
  have hf₁m : Measurable f₁ := hf₀m.add_const _; have hg₁m : Measurable g₁ := hg₀m.sub_const _
  have hf₁i := hf₀i.add (integrable_const c₀); have hg₁i := hg₀i.sub (integrable_const c₀)
  have hf₁C (x) : |f₁ x| ≤ C₀ + |c₀| := (abs_add_le _ _).trans (add_le_add (hf₀C x) le_rfl)
  have hg₁C (y) : |g₁ y| ≤ C₀ + |c₀| := (abs_sub _ _).trans (add_le_add (hg₀C y) le_rfl)
  have hg₁_int : ∫ y, g₁ y ∂ν = 0 := by simp [g₁, c₀, integral_sub hg₀i (integrable_const _)]
  have hexp₁ := integrable_exp_quad (μ.prod ν) hη.le Prod.fst Prod.snd (fun z ↦ f₁ z.1)
    (fun z ↦ g₁ z.2) measurable_fst measurable_snd (hf₁m.comp measurable_fst)
    (hg₁m.comp measurable_snd) fun z ↦ add_le_add (abs_le.1 (hf₁C z.1)).2 (abs_le.1 (hg₁C z.2)).2
  have hval₁ : entropicDualObj η μ ν f₁ g₁ = entropicCost η μ ν := by
    rw [entropicDualObj_add_const_sub_const hf₀i hg₀i (by simp), entropicDualObj,
      entropicDualValue_quadCost_eq_trunc hμ hν, hval₀, entropicCost,
      entropicTransportCost_quadCost_eq_trunc hμ hν]
  have hπ₁ := (isOptimal_iff_isCoupling_gibbsDensity ⟨1 / 2, by norm_num, hμ, hν⟩ hη
    hf₁i hg₁i hexp₁).1 hval₁
  have hpop_eq : popOptimalCoupling η μ ν =
      (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (gibbsDensity η f₁ g₁ z.1 z.2) := by
    obtain ⟨_, -, huniq⟩ := existsUnique_optimalCoupling_quadCost ⟨1 / 2, by norm_num, hμ, hν⟩ hη
    exact (huniq _ ⟨popOptimalCoupling_isCoupling hη hμ hν,
      popOptimalCoupling_isOptimal hη hμ hν⟩).trans (huniq _ ⟨hπ₁,
      (gibbsDensity_isOptimal_of_isCoupling hμ hν hη hf₁i hg₁i hexp₁ hπ₁).1⟩).symm
  obtain ⟨hrow, hcol⟩ := ae_lintegral_gibbsDensity_eq_one hη hf₁m hg₁m hf₁C hg₁C hπ₁
  have hKswap (y x) : gibbsDensity η f₁ g₁ x y = Real.exp (-η * (‖y - x‖ ^ 2 - g₁ y - f₁ x)) := by
    rw [gibbsDensity, norm_sub_rev]; congr 2; ring
  have hKy (x) : Integrable (fun y ↦ gibbsDensity η f₁ g₁ x y) ν :=
    integrable_exp_quad ν hη.le (fun _ ↦ x) id (fun _ ↦ f₁ x) g₁ measurable_const measurable_id
      measurable_const hg₁m fun y ↦ add_le_add (abs_le.1 (hf₁C x)).2 (abs_le.1 (hg₁C y)).2
  have hKx (y) : Integrable (fun x ↦ gibbsDensity η f₁ g₁ x y) μ :=
    integrable_exp_quad μ hη.le id (fun _ ↦ y) f₁ (fun _ ↦ g₁ y) measurable_id measurable_const
      hf₁m measurable_const fun x ↦ add_le_add (abs_le.1 (hf₁C x)).2 (abs_le.1 (hg₁C y)).2
  have hf₁_le := ae_potential_le_one hη (fun _ _ ↦ rfl) hμ hν hrow hg₁C hg₁m
    (one_le_integral_exp_of_nonneg hη.le hg₁m hg₁C hg₁_int.ge) hKy
  have hneg_le_g₁ := ae_neg_one_le_potential hη hKswap hf₁_le hcol hKx
  have hμf₁_nonneg : 0 ≤ ∫ x, f₁ x ∂μ := by
    have hdual := hπ₁.entropicDualValue_eq_of_eq_withDensity
      (withDensity_gibbsDensity_eq hη μ ν f₁ g₁)
      (hexp₁.congr (ae_of_all _ fun z ↦ gibbsDensity_eq_entropicGibbsFactor hη f₁ g₁ z.1 z.2))
    rw [← entropicDualObj, hval₁, TauCeti.kantorovichDualValue_def, hg₁_int, add_zero] at hdual
    exact hdual ▸ entropicCost_nonneg η μ ν
  have hg₁_le := ae_potential_le_one hη hKswap hν hμ hcol hf₁C hf₁m
    (one_le_integral_exp_of_nonneg hη.le hf₁m hf₁C hμf₁_nonneg) hKx
  have hneg_le_f₁ := ae_neg_one_le_potential hη (fun _ _ ↦ rfl) hg₁_le hrow hKy
  let clamp (t : ℝ) := max (-1 : ℝ) (min 1 t)
  have hcl_m {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Measurable u) : Measurable (clamp ∘ u) :=
    measurable_const.max (measurable_const.min hu)
  have hcl_bd (t : ℝ) : |clamp t| ≤ 1 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf_ae : clamp ∘ f₁ =ᵐ[μ] f₁ := (hneg_le_f₁.and hf₁_le).mono fun x ⟨h1, h2⟩ ↦ by
    dsimp [clamp]; rw [min_eq_right h2, max_eq_right h1]
  have hg_ae : clamp ∘ g₁ =ᵐ[ν] g₁ := (hneg_le_g₁.and hg₁_le).mono fun y ⟨h1, h2⟩ ↦ by
    dsimp [clamp]; rw [min_eq_right h2, max_eq_right h1]
  refine ⟨clamp ∘ g₁, hcl_m hg₁m, fun y ↦ hcl_bd _, fun _ _ _ _ _ ↦
    ⟨(integral_congr_ae hg_ae).trans hg₁_int, clamp ∘ f₁, hcl_m hf₁m, fun x ↦ hcl_bd _,
      by rw [entropicDualObj_congr_ae hf_ae hg_ae, hval₁], hpop_eq ▸ withDensity_congr_ae
        ((Measure.quasiMeasurePreserving_fst.ae hf_ae).and
          (Measure.quasiMeasurePreserving_snd.ae hg_ae) |>.mono fun z ⟨h1, h2⟩ ↦ by
            simp only [gibbsDensity, h1, h2])⟩⟩

/-- The canonical population dual potential `g_⋆`, normalized so `∫ g_⋆ dν = 0` and clamped
on any `ν`-null exceptional set so `|g_⋆ y| ≤ 1` everywhere. -/
def popDualPotentialG (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → ℝ := Classical.choose (exists_popDualPotentialG_aux η μ ν)

@[fun_prop] theorem measurable_popDualPotentialG (η : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : Measurable (popDualPotentialG η μ ν) :=
  (Classical.choose_spec (exists_popDualPotentialG_aux η μ ν)).1

/-- Uniform bound `|g_⋆ y| ≤ 1` everywhere for `popDualPotentialG` (`prop:bded_dual`). -/
theorem abs_popDualPotentialG_le_one (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (y : EuclideanSpace ℝ (Fin d)) : |popDualPotentialG η μ ν y| ≤ 1 :=
  (Classical.choose_spec (exists_popDualPotentialG_aux η μ ν)).2.1 y

theorem integral_popDualPotentialG_eq_zero [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    ∫ y, popDualPotentialG η μ ν y ∂ν = 0 :=
  (Classical.choose_spec (exists_popDualPotentialG_aux η μ ν)).2.2 hη ‹_› ‹_› hμ hν |>.1

/-- The canonical population dual potential `f_⋆` induced by `popDualPotentialG`. -/
def popDualPotentialF (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(1 / η) * Real.log (∫ y, Real.exp (-η * ‖x - y‖ ^ 2 + η * popDualPotentialG η μ ν y) ∂ν)

@[fun_prop] theorem measurable_popDualPotentialF (η : ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ν] :
    Measurable (popDualPotentialF η μ ν) :=
  (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    Real.exp (-η * ‖z.1 - z.2‖ ^ 2 + η * popDualPotentialG η μ ν z.2)
    ).stronglyMeasurable.integral_prod_right'.measurable.log.const_mul _

/-- The canonical population optimal Gibbs density `p_⋆(x, y)` (`eqn:pop_scaling`). -/
def popDensity (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d))) (x y : EuclideanSpace ℝ (Fin d)) :
    ℝ := gibbsDensity η (popDualPotentialF η μ ν) (popDualPotentialG η μ ν) x y

@[fun_prop] theorem measurable_popDensity (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite ν] : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      popDensity η μ ν z.1 z.2) :=
  measurable_gibbsDensity (measurable_popDualPotentialF η μ ν) (measurable_popDualPotentialG η μ ν)

theorem popDensity_pos (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < popDensity η μ ν x y := gibbsDensity_pos _ _ _ _ _

theorem popDensity_nonneg (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ popDensity η μ ν x y := gibbsDensity_nonneg _ _ _ _ _

/-- The canonical population barycentric map `b_⋆(x) = ∫ y p_⋆(x, y) dν(y)`. -/
def popBarycentricMap (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := ∫ y, popDensity η μ ν x y • y ∂ν

@[fun_prop] theorem measurable_popBarycentricMap (η : ℝ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite ν] : Measurable (popBarycentricMap η μ ν) :=
  (((measurable_popDensity η μ ν).smul measurable_snd).stronglyMeasurable
    ).integral_prod_right'.measurable

private theorem integrable_exp_popKernel {η : ℝ} (hη : 0 < η)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ Real.exp (-η * ‖x - y‖ ^ 2 + η * popDualPotentialG η μ ν y)) ν :=
  (integrable_exp_quad ν hη.le (fun _ ↦ x) id (fun _ ↦ 0) (popDualPotentialG η μ ν)
    measurable_const measurable_id measurable_const (measurable_popDualPotentialG η μ ν) (C := 1)
    fun y ↦ by simpa using (abs_le.1 (abs_popDualPotentialG_le_one η μ ν y)).2).congr
    (ae_of_all _ fun y ↦ by dsimp; congr 1; ring)

/-- Uniform lower bound `-1 ≤ popDualPotentialF η μ ν x` for every `x` (`prop:bded_dual`). -/
theorem neg_one_le_popDualPotentialF {η : ℝ} (hη : 0 < η)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) : -1 ≤ popDualPotentialF η μ ν x := by
  have hint := integrable_exp_popKernel hη μ ν x
  have hle : ∫ y, Real.exp (-η * ‖x - y‖ ^ 2 + η * popDualPotentialG η μ ν y) ∂ν ≤ Real.exp η :=
    (integral_mono hint (integrable_const _) fun y ↦ Real.exp_le_exp.2 (by
      nlinarith [(abs_le.1 (abs_popDualPotentialG_le_one η μ ν y)).2, sq_nonneg ‖x - y‖])).trans
      (by simp)
  rw [popDualPotentialF]
  simpa [hη.ne'] using mul_le_mul_of_nonpos_left ((Real.log_le_log (integral_exp_pos hint)
    hle).trans_eq (Real.log_exp η)) (neg_nonpos.2 (by positivity : 0 ≤ 1 / η))

/-- Exact row normalization `∫ y, popDensity η μ ν x y ∂ν = 1` for every `x`. -/
theorem popDensity_row_integral_eq_one {η : ℝ} (hη : 0 < η)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) : ∫ y, popDensity η μ ν x y ∂ν = 1 := by
  have hpos := integral_exp_pos (integrable_exp_popKernel hη μ ν x)
  have hsplit : (fun y ↦ popDensity η μ ν x y) = fun y ↦ Real.exp (η * popDualPotentialF η μ ν x) *
      Real.exp (-η * ‖x - y‖ ^ 2 + η * popDualPotentialG η μ ν y) :=
    funext fun y ↦ by rw [popDensity, gibbsDensity, ← Real.exp_add]; congr 1; ring
  have hexp : Real.exp (η * popDualPotentialF η μ ν x) = (∫ y,
      Real.exp (-η * ‖x - y‖ ^ 2 + η * popDualPotentialG η μ ν y) ∂ν)⁻¹ := by
    rw [popDualPotentialF, ← mul_assoc, mul_neg, mul_one_div_cancel hη.ne', neg_one_mul,
      Real.exp_neg, Real.exp_log hpos]
  rw [hsplit, integral_const_mul, hexp, inv_mul_cancel₀ hpos.ne']

/-- Upper bound `popDualPotentialF η μ ν x ≤ 1` when `‖x‖ ≤ 1 / 2` (`prop:bded_dual`). -/
theorem popDualPotentialF_le_one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1 / 2) : popDualPotentialF η μ ν x ≤ 1 := by
  have hJ := one_le_integral_exp_of_nonneg hη.le (measurable_popDualPotentialG η μ ν)
    (abs_popDualPotentialG_le_one η μ ν) (integral_popDualPotentialG_eq_zero hη hμ hν).ge
  have hlo : Real.exp (-η) ≤
      ∫ y, Real.exp (-η * ‖x - y‖ ^ 2 + η * popDualPotentialG η μ ν y) ∂ν := by
    refine ((mul_le_mul_of_nonneg_left hJ (Real.exp_pos (-η)).le).trans' (by linarith)).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae ((integrable_exp_mul_of_abs_le ν hη.le
      (measurable_popDualPotentialG η μ ν) (abs_popDualPotentialG_le_one η μ ν)).const_mul
      (Real.exp (-η))) (integrable_exp_popKernel hη μ ν x) (hν.mono fun y _ ↦ by
        have : ‖x - y‖ ^ 2 ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith))
        dsimp only; rw [← Real.exp_add, Real.exp_le_exp]; nlinarith)
  rw [popDualPotentialF]
  simpa [hη.ne'] using mul_le_mul_of_nonpos_left ((Real.log_exp (-η)).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) hlo)) (neg_nonpos.2 (by positivity : 0 ≤ 1 / η))

theorem ae_abs_popDualPotentialF_le_one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    ∀ᵐ x ∂μ, |popDualPotentialF η μ ν x| ≤ 1 :=
  hμ.mono fun _ hx ↦ abs_le.2 ⟨neg_one_le_popDualPotentialF hη μ ν _,
    popDualPotentialF_le_one hη hμ hν hx⟩

private theorem popDualPotentialF_ae_eq_witness [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
      popDualPotentialF η μ ν =ᵐ[μ] f ∧
      entropicDualObj η μ ν f (popDualPotentialG η μ ν) = entropicCost η μ ν ∧
      popOptimalCoupling η μ ν = (μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (gibbsDensity η f (popDualPotentialG η μ ν) z.1 z.2) := by
  let g := popDualPotentialG η μ ν
  obtain ⟨-, f, hfm, hfbd, hval, hpop⟩ :=
    (Classical.choose_spec (exists_popDualPotentialG_aux η μ ν)).2.2 hη ‹_› ‹_› hμ hν
  have hπ := popOptimalCoupling_isCoupling hη hμ hν; rw [hpop] at hπ
  obtain ⟨hrow, -⟩ := ae_lintegral_gibbsDensity_eq_one hη hfm
    (measurable_popDualPotentialG η μ ν) hfbd (abs_popDualPotentialG_le_one η μ ν) hπ
  refine ⟨f, hfm, hfbd, hrow.mono fun x hxrow ↦ ?_, hval, hpop⟩
  have hsplit (u : EuclideanSpace ℝ (Fin d) → ℝ) : (fun y ↦ gibbsDensity η u g x y) =
      fun y ↦ Real.exp (η * u x) * Real.exp (-η * ‖x - y‖ ^ 2 + η * g y) := by
    funext y; rw [gibbsDensity, ← Real.exp_add]; congr 1; ring
  have hxrow2 := popDensity_row_integral_eq_one hη μ ν x; dsimp only [popDensity] at hxrow2
  rw [hsplit f, integral_const_mul] at hxrow; rw [hsplit _, integral_const_mul] at hxrow2
  exact mul_left_cancel₀ hη.ne' (Real.exp_injective (mul_right_cancel₀
    (integral_exp_pos (integrable_exp_popKernel hη μ ν x)).ne' (hxrow2.trans hxrow.symm)))

theorem popOptimalCoupling_eq_withDensity [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    popOptimalCoupling η μ ν =
      (μ.prod ν).withDensity fun z ↦ ENNReal.ofReal (popDensity η μ ν z.1 z.2) := by
  obtain ⟨f, -, -, hfae, -, hpop⟩ := popDualPotentialF_ae_eq_witness hη hμ hν
  exact hpop.trans (withDensity_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hfae).mono
    fun _ hz ↦ by simp only [popDensity, gibbsDensity, hz]))

theorem popDensity_col_integral_eq_one [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    ∀ᵐ y ∂ν, ∫ x, popDensity η μ ν x y ∂μ = 1 := by
  obtain ⟨f, hfm, hfbd, hfae, -, hpop⟩ := popDualPotentialF_ae_eq_witness hη hμ hν
  have hπ := popOptimalCoupling_isCoupling hη hμ hν; rw [hpop] at hπ
  obtain ⟨-, hcol⟩ := ae_lintegral_gibbsDensity_eq_one hη hfm
    (measurable_popDualPotentialG η μ ν) hfbd (abs_popDualPotentialG_le_one η μ ν) hπ
  exact hcol.mono fun _ hy ↦ (integral_congr_ae (hfae.mono fun _ hx ↦ by
    simp only [popDensity, gibbsDensity, hx])).trans hy

theorem entropicCost_eq_integral_popDualPotentialF [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2)
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) : entropicCost η μ ν = ∫ x, popDualPotentialF η μ ν x ∂μ := by
  let g := popDualPotentialG η μ ν
  obtain ⟨f, hfm, hfbd, hfae, hval, hpop⟩ := popDualPotentialF_ae_eq_witness hη hμ hν
  have hπ := popOptimalCoupling_isCoupling hη hμ hν; rw [hpop] at hπ
  have hexp := (integrable_exp_quad (μ.prod ν) hη.le Prod.fst Prod.snd (fun z ↦ f z.1)
    (fun z ↦ g z.2) measurable_fst measurable_snd (hfm.comp measurable_fst)
    ((measurable_popDualPotentialG η μ ν).comp measurable_snd) fun z ↦ add_le_add
      (abs_le.1 (hfbd z.1)).2 (abs_le.1 (abs_popDualPotentialG_le_one η μ ν z.2)).2).congr
    (ae_of_all _ fun z ↦ gibbsDensity_eq_entropicGibbsFactor hη f g z.1 z.2)
  have hdual := hπ.entropicDualValue_eq_of_eq_withDensity (withDensity_gibbsDensity_eq hη μ ν f g)
    hexp
  rw [← hval, entropicDualObj, hdual, TauCeti.kantorovichDualValue_def,
    integral_popDualPotentialG_eq_zero hη hμ hν, add_zero]
  exact integral_congr_ae hfae.symm

/-- Lower bound `exp (-5 * η) ≤ popDensity η μ ν x y` (`prop:bded_dual`, `eqn:unif_bd`). -/
theorem exp_neg_five_eta_le_popDensity {η : ℝ} (hη : 0 < η)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) :
    Real.exp (-5 * η) ≤ popDensity η μ ν x y := by
  rw [popDensity, gibbsDensity, Real.exp_le_exp]
  have hsq : ‖x - y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((norm_sub_le x y).trans (by linarith))
  nlinarith [neg_one_le_popDualPotentialF hη μ ν x,
    (abs_le.1 (abs_popDualPotentialG_le_one η μ ν y)).1]

/-- Upper bound `popDensity η μ ν x y ≤ exp (5 * η)` (`prop:bded_dual`, `eqn:unif_bd`). -/
theorem popDensity_le_exp_five_eta [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1 / 2) :
    popDensity η μ ν x y ≤ Real.exp (5 * η) := by
  rw [popDensity, gibbsDensity, Real.exp_le_exp]
  nlinarith [popDualPotentialF_le_one hη hμ hν hx,
    (abs_le.1 (abs_popDualPotentialG_le_one η μ ν y)).2, sq_nonneg ‖x - y‖]

theorem ae_exp_neg_five_eta_le_popDensity [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    ∀ᵐ z ∂μ.prod ν, Real.exp (-5 * η) ≤ popDensity η μ ν z.1 z.2 :=
  ((Measure.quasiMeasurePreserving_fst.ae hμ).and (Measure.quasiMeasurePreserving_snd.ae hν)).mono
    fun _ ⟨hx, hy⟩ ↦ exp_neg_five_eta_le_popDensity hη μ ν hx hy

theorem ae_popDensity_le_exp_five_eta [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) :
    ∀ᵐ z ∂μ.prod ν, popDensity η μ ν z.1 z.2 ≤ Real.exp (5 * η) :=
  (Measure.quasiMeasurePreserving_fst.ae hμ).mono fun _ hx ↦ popDensity_le_exp_five_eta hη hμ hν hx

/-! ### Barycentric projection norm bound, orthogonality, and L² minimality -/

private theorem integrable_popDensity {η : ℝ} (hη : 0 < η)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun y ↦ popDensity η μ ν x y) ν :=
  integrable_exp_quad ν hη.le (fun _ ↦ x) id (fun _ ↦ popDualPotentialF η μ ν x)
    (popDualPotentialG η μ ν) measurable_const measurable_id measurable_const
    (measurable_popDualPotentialG η μ ν) (C := popDualPotentialF η μ ν x + 1) fun y ↦
      add_le_add le_rfl (abs_le.1 (abs_popDualPotentialG_le_one η μ ν y)).2

private theorem integrable_popDensity_smul {η : ℝ} (hη : 0 < η)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ popDensity η μ ν x y • y) ν :=
  ((integrable_popDensity hη μ ν x).const_mul (1 / 2)).mono' (((measurable_popDensity η μ ν).comp
    measurable_prodMk_left).smul measurable_id).aestronglyMeasurable (hν.mono fun y hy ↦ by
      rw [norm_smul, Real.norm_of_nonneg (popDensity_nonneg _ _ _ _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right hy (popDensity_nonneg _ _ _ _ _))

/-- Norm bound `‖b_⋆(x)‖ ≤ 1 / 2` for every `x`. -/
theorem norm_popBarycentricMap_le {η : ℝ} (hη : 0 < η)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2) (x : EuclideanSpace ℝ (Fin d)) :
    ‖popBarycentricMap η μ ν x‖ ≤ 1 / 2 := by
  have h2 := integral_mono_ae (integrable_popDensity_smul hη μ ν hν x).norm
    ((integrable_popDensity hη μ ν x).const_mul (1 / 2)) (hν.mono fun y hy ↦ by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (popDensity_nonneg _ _ _ _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right hy (popDensity_nonneg _ _ _ _ _))
  rw [integral_const_mul, popDensity_row_integral_eq_one hη μ ν x, mul_one] at h2
  exact (norm_integral_le_integral_norm _).trans h2

/-- Orthogonality of the barycentric regression residual under `π_⋆`:
`E_μ[⟪φ(X), b_⋆(X)⟫] = E_{π_⋆}[⟪φ(X), Y⟫]` for every `φ ∈ L¹(μ)`. -/
theorem integral_inner_popBarycentricMap [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : Integrable φ μ) :
    ∫ x, ⟪φ x, popBarycentricMap η μ ν x⟫ ∂μ = ∫ z, ⟪φ z.1, z.2⟫ ∂popOptimalCoupling η μ ν := by
  have hint_prod : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      popDensity η μ ν z.1 z.2 * ⟪φ z.1, z.2⟫) (μ.prod ν) := by
    refine (((TauCeti.isCoupling_prod μ ν).integrable_comp_fst hφ.norm).const_mul
      (Real.exp (5 * η) / 2)).mono' (((measurable_popDensity η μ ν).aestronglyMeasurable).mul
        ((hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν))).inner
          measurable_snd.aestronglyMeasurable)) ?_
    filter_upwards [ae_popDensity_le_exp_five_eta hη hμ hν,
      Measure.quasiMeasurePreserving_snd.ae hν] with z hp hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (popDensity_nonneg _ _ _ _ _)]
    exact (mul_le_mul hp ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy
      (norm_nonneg _))) (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
  rw [popOptimalCoupling_eq_withDensity hη hμ hν, integral_withDensity_eq_integral_toReal_smul
    (measurable_popDensity η μ ν).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (popDensity_nonneg _ _ _ _ _), smul_eq_mul]
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hc := (innerSL ℝ (φ x)).integral_comp_comm (integrable_popDensity_smul hη μ ν hν x)
  exact hc.symm.trans (integral_congr_ae (ae_of_all _ fun y ↦ by simp))

private theorem integrable_inner_fst_of_norm_le
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hπ : TauCeti.IsCoupling π μ ν) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : Integrable u μ)
    {v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hvm : AEStronglyMeasurable v π) (hv : ∀ᵐ z ∂π, ‖v z‖ ≤ 1 / 2) :
    Integrable (fun z ↦ ⟪u z.1, v z⟫) π :=
  ((hπ.integrable_comp_fst hu.norm).const_mul (1 / 2)).mono'
    ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      hπ.measurePreserving_fst.quasiMeasurePreserving).inner hvm) (hv.mono fun z hz ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (mul_comm _ _)))

/-- Pythagorean identity for `L²`-regression against `popBarycentricMap`:
`E_{π_⋆}[‖h(X) - Y‖²] = E_μ[‖h(X) - b_⋆(X)‖²] + E_{π_⋆}[‖b_⋆(X) - Y‖²]` for `h ∈ L²(μ)`. -/
theorem integral_sub_sq_eq_add_popBarycentricMap [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 μ) :
    ∫ z, ‖h z.1 - z.2‖ ^ 2 ∂popOptimalCoupling η μ ν =
      ∫ x, ‖h x - popBarycentricMap η μ ν x‖ ^ 2 ∂μ +
        ∫ z, ‖popBarycentricMap η μ ν z.1 - z.2‖ ^ 2 ∂popOptimalCoupling η μ ν := by
  let b := popBarycentricMap η μ ν; let π := popOptimalCoupling η μ ν
  have hbm := measurable_popBarycentricMap η μ ν
  have hπ := popOptimalCoupling_isCoupling hη hμ hν; have := hπ.isFiniteMeasure
  have hdiff_lp : MemLp (fun x ↦ h x - b x) 2 μ := hh.sub (MemLp.of_bound
    hbm.aestronglyMeasurable (1 / 2) (ae_of_all _ (norm_popBarycentricMap_le hη μ ν hν)))
  have hdiff_sq := (memLp_two_iff_integrable_sq_norm hdiff_lp.aestronglyMeasurable).1 hdiff_lp
  have hdiff_int := hdiff_lp.integrable one_le_two; have h1_int := hπ.integrable_comp_fst hdiff_sq
  have h2_int : Integrable (fun z ↦ ‖b z.1 - z.2‖ ^ 2) π :=
    (integrable_const (1 : ℝ)).mono' (((hbm.comp measurable_fst).sub
      measurable_snd).norm.pow_const 2).aestronglyMeasurable ((hπ.measurePreserving_snd
      |>.quasiMeasurePreserving.ae hν).mono fun z hy ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [norm_popBarycentricMap_le hη μ ν hν z.1])))
  have hcb : Integrable (fun z ↦ ⟪h z.1 - b z.1, b z.1⟫) π :=
    integrable_inner_fst_of_norm_le hπ hdiff_int (hbm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z ↦ norm_popBarycentricMap_le hη μ ν hν z.1)
  have hcy : Integrable (fun z ↦ ⟪h z.1 - b z.1, z.2⟫) π :=
    integrable_inner_fst_of_norm_le hπ hdiff_int measurable_snd.aestronglyMeasurable
      (hπ.measurePreserving_snd.quasiMeasurePreserving.ae hν)
  have hc_int : Integrable (fun z ↦ 2 * ⟪h z.1 - b z.1, b z.1 - z.2⟫) π :=
    ((hcb.sub hcy).const_mul 2).congr (ae_of_all _ fun z ↦ by simp [inner_sub_right])
  have hc0 : ∫ z, 2 * ⟪h z.1 - b z.1, b z.1 - z.2⟫ ∂π = 0 := by
    simp_rw [inner_sub_right]
    rw [integral_const_mul, integral_sub hcb hcy,
      hπ.integral_comp_fst (hdiff_int.aestronglyMeasurable.inner (𝕜 := ℝ) hbm.aestronglyMeasurable),
      integral_inner_popBarycentricMap hη hμ hν hdiff_int, sub_self, mul_zero]
  have h12 : Integrable (fun z ↦ ‖h z.1 - b z.1‖ ^ 2 + 2 * ⟪h z.1 - b z.1, b z.1 - z.2⟫) π :=
    h1_int.add hc_int
  have hsq : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖h z.1 - z.2‖ ^ 2) =
      fun z ↦ (‖h z.1 - b z.1‖ ^ 2 + 2 * ⟪h z.1 - b z.1, b z.1 - z.2⟫) + ‖b z.1 - z.2‖ ^ 2 := by
    funext z; rw [show h z.1 - z.2 = (h z.1 - b z.1) + (b z.1 - z.2) from by abel, norm_add_sq_real]
  rw [hsq, integral_add h12 h2_int, integral_add h1_int hc_int, hc0, add_zero,
    hπ.integral_comp_fst hdiff_sq.aestronglyMeasurable]

/-- **Equation (19)**: `popBarycentricMap` minimizes `E_{π_⋆}[‖h(X) - Y‖²]` over `h ∈ L²(μ)`. -/
theorem popBarycentricMap_isMin_L2 [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : ℝ} (hη : 0 < η) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 / 2) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1 / 2)
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 μ) :
    ∫ z, ‖popBarycentricMap η μ ν z.1 - z.2‖ ^ 2 ∂popOptimalCoupling η μ ν ≤
      ∫ z, ‖h z.1 - z.2‖ ^ 2 ∂popOptimalCoupling η μ ν := by
  rw [integral_sub_sq_eq_add_popBarycentricMap hη hμ hν hh]
  exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)

end Population

end Papers.arxiv_2206_13472
