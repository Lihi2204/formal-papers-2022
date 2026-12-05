module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Killian Wood and Emiliano Dall'Anese, "Online Saddle Point Tracking with Decision-Dependent Data",
arXiv:2212.02693, https://arxiv.org/abs/2212.02693. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_02693.Basic
public import Papers.arxiv_2212_02693.Equilibrium
public import Papers.arxiv_2212_02693.StochasticTracking
public import Papers.arxiv_2212_02693.Tracking

import PaperLib.Optimization.Minimax.DanskinEnvelope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Online Electric Vehicle Charging Market Instantiation

Formalization of the competitive electric vehicle charging market model
(`\eqref{application:charging_market}`)
and its concrete $3$-region time-varying instantiation from *Online Saddle Point Tracking with
Decision-Dependent Data* (`arXiv:2212.02693`), Sections 1 and 4
(`preprint.tex`; no separate version metadata file is present in
`arXiv:2212.02693`):

* **Competitive EV charging market model (`Papers.arxiv_2212_02693.chargingMarketObj`,
  `Papers.arxiv_2212_02693.chargingMarketShiftMap`,
  `Papers.arxiv_2212_02693.chargingMarketDist`)**: the $n$-region objective
  $\|\Gamma^1 x\|^2 - \|\Gamma^2 y\|^2 - \langle a + c, x \rangle + \langle b + c, y \rangle$
  and location-scale demand distribution $(a, b) = (a_0 + A_1 x + B_1 y, b_0 + A_2 x + B_2 y)$ on
  `EuclideanSpace ℝ (Fin n)`.
* **Structural verification for unit utility rates**: exact saddle gradient, $2$-strong
  convexity–concavity (`Papers.arxiv_2212_02693.isStronglyConvexConcave_chargingMarketObj_unit`),
  $2$-joint smoothness
  (`Papers.arxiv_2212_02693.isJointlySmoothSaddleGrad_chargingMarketObj_unit`), and general
  $W_1$-sensitivity and finite-moment bounds for location-scale maps
  (`Papers.arxiv_2212_02693.isEpsilonSensitive_chargingMarketDist`,
  `Papers.arxiv_2212_02693.hasFiniteMoment_chargingMarketDist`).
* **Joint intended-domain non-vacuity (`n = 3`, Section 4)**: concrete $3$-station EV charging
  market (`Papers.arxiv_2212_02693.evObj`, `Papers.arxiv_2212_02693.evDist`,
  `Papers.arxiv_2212_02693.evGradOracle`) with $50$/$150$ kW elasticities ($c(p) = 0.3$), unit
  charging utilities ($\Gamma^1 = \Gamma^2 = I$), and symmetric sub-Weibull demand disturbances,
  jointly satisfying every hypothesis of Theorem 2.1, Theorem 2.2, Proposition 3.1, Theorem 3.2,
  and Theorem 3.3(1)–(2).

## Main declarations

* `Papers.arxiv_2212_02693.chargingMarketObj`, `Papers.arxiv_2212_02693.chargingMarketShiftMap`,
  `Papers.arxiv_2212_02693.chargingMarketDist`: $n$-region EV charging market model.
* `Papers.arxiv_2212_02693.isStronglyConvexConcave_chargingMarketObj_unit`,
  `Papers.arxiv_2212_02693.isJointlySmoothSaddleGrad_chargingMarketObj_unit`,
  `Papers.arxiv_2212_02693.isEpsilonSensitive_chargingMarketDist`,
  `Papers.arxiv_2212_02693.hasFiniteMoment_chargingMarketDist`: structural assumptions on
  canonical `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2212_02693.evConstraint`, `Papers.arxiv_2212_02693.evElasticity`,
  `Papers.arxiv_2212_02693.evObj`, `Papers.arxiv_2212_02693.evDist`,
  `Papers.arxiv_2212_02693.evGradOracle`: Section 4 $3$-region EV charging market.
* `Papers.arxiv_2212_02693.evMarket_nonempty_compact_equilibriumPoints`,
  `Papers.arxiv_2212_02693.evMarket_existsUnique_equilibriumSeq`,
  `Papers.arxiv_2212_02693.evMarket_boundedDrift`,
  `Papers.arxiv_2212_02693.evMarket_primalDual_tracking`,
  `Papers.arxiv_2212_02693.evMarket_stochastic_tracking`: non-vacuity certificates linking the EV
  charging market to Theorems 2.1, 2.2, 3.2, and 3.3.

## Source correspondence

* Section 1 (`\eqref{application:charging_market}`, lines 120–125):
  `Papers.arxiv_2212_02693.chargingMarketObj`, `Papers.arxiv_2212_02693.chargingMarketShiftMap`,
  `Papers.arxiv_2212_02693.chargingMarketDist`.
* Section 4 (lines 686–690): `Papers.arxiv_2212_02693.evPortPower`,
  `Papers.arxiv_2212_02693.evPortCoeff`, `Papers.arxiv_2212_02693.evElasticity`,
  `Papers.arxiv_2212_02693.evObj`, `Papers.arxiv_2212_02693.evDist`,
  `Papers.arxiv_2212_02693.evGradOracle`, and the joint non-vacuity theorems.

## Formalization Notes

None (note that Section 4 remarks in prose that $G_t$ is $1$-strongly monotone and $1$-Lipschitz;
with objective $\|\Gamma^1 x\|^2 - \|\Gamma^2 y\|^2 - \langle a + c_t, x\rangle +
\langle b + c_t, y\rangle$ and $\Gamma^1 = \Gamma^2 = I$, the squared norm yields $\gamma = 2$
and $L = 2$ with factor $2$).
-/

@[expose] public section

namespace Papers.arxiv_2212_02693

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Topology

section GeneralChargingMarket

/-- Competitive electric vehicle charging market saddle objective
(`\eqref{application:charging_market}`):
$\|\Gamma^1 x\|^2 - \|\Gamma^2 y\|^2 - \langle a + c, x \rangle + \langle b + c, y \rangle$,
with demand realization $w = (a, b) \in \mathrm{WithLp}\ 2\ (\mathbb{R}^n \times \mathbb{R}^n)$. -/
noncomputable def chargingMarketObj {n : ℕ} (Γ₁ Γ₂ : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (x y : EuclideanSpace ℝ (Fin n))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  ‖Matrix.toEuclideanLin Γ₁ x‖ ^ 2 - ‖Matrix.toEuclideanLin Γ₂ y‖ ^ 2 -
    ⟪w.fst + c, x⟫_ℝ + ⟪w.snd + c, y⟫_ℝ

/-- Definitional unfolding of `Papers.arxiv_2212_02693.chargingMarketObj`. -/
theorem chargingMarketObj_def {n : ℕ} (Γ₁ Γ₂ : Matrix (Fin n) (Fin n) ℝ)
    (c x y : EuclideanSpace ℝ (Fin n))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    chargingMarketObj Γ₁ Γ₂ c x y w =
      ‖Matrix.toEuclideanLin Γ₁ x‖ ^ 2 - ‖Matrix.toEuclideanLin Γ₂ y‖ ^ 2 -
        ⟪w.fst + c, x⟫_ℝ + ⟪w.snd + c, y⟫_ℝ :=
  rfl

/-- Decision-dependent mean demand shift
$(A_1 x + B_1 y, A_2 x + B_2 y) \in \mathrm{WithLp}\ 2\ (\mathbb{R}^n \times \mathbb{R}^n)$
for the EV charging market location-scale distributional map. -/
noncomputable def chargingMarketShiftMap {n : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  WithLp.toLp 2
    (Matrix.toEuclideanLin A₁ z.fst + Matrix.toEuclideanLin B₁ z.snd,
      Matrix.toEuclideanLin A₂ z.fst + Matrix.toEuclideanLin B₂ z.snd)

/-- Location-scale distributional map
$D(z) = \mathrm{Law}(w_0 + \mathrm{shift}(z))$ for base noise $w_0 \sim \mu_0$. -/
noncomputable def chargingMarketDist {n : ℕ}
    (μ₀ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    Measure (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  μ₀.map (fun w₀ ↦ w₀ + chargingMarketShiftMap A₁ B₁ A₂ B₂ z)

/-- The location-scale distribution `chargingMarketDist` is a probability measure whenever `μ₀` is.
-/
theorem isProbabilityMeasure_chargingMarketDist {n : ℕ}
    (μ₀ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    [IsProbabilityMeasure μ₀] (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    IsProbabilityMeasure (chargingMarketDist μ₀ A₁ B₁ A₂ B₂ z) := by
  dsimp only [chargingMarketDist]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_id.add continuous_const).measurable.aemeasurable).mpr inferInstance

/-- If the linear shift map is `ε`-Lipschitz (`ε ≥ 0`), then `chargingMarketDist` satisfies
`Performative.IsEpsilonSensitive` with constant `ε`. -/
theorem isEpsilonSensitive_chargingMarketDist {n : ℕ}
    (μ₀ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    [IsProbabilityMeasure μ₀] (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hshift : ∀ z₁ z₂,
      ‖chargingMarketShiftMap A₁ B₁ A₂ B₂ z₁ - chargingMarketShiftMap A₁ B₁ A₂ B₂ z₂‖ ≤
        ε * ‖z₁ - z₂‖) :
    Performative.IsEpsilonSensitive (chargingMarketDist μ₀ A₁ B₁ A₂ B₂) ε := by
  refine ⟨hε, fun z₁ z₂ ↦ ?_⟩
  let s₁ := chargingMarketShiftMap A₁ B₁ A₂ B₂ z₁
  let s₂ := chargingMarketShiftMap A₁ B₁ A₂ B₂ z₂
  let φ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    fun w₀ ↦ (w₀ + s₁, w₀ + s₂)
  have hφ : Measurable φ :=
    (continuous_id.add continuous_const).measurable.prodMk
      (continuous_id.add continuous_const).measurable
  let π := μ₀.map φ
  have hcoup : TauCeti.IsCoupling π (chargingMarketDist μ₀ A₁ B₁ A₂ B₂ z₁)
      (chargingMarketDist μ₀ A₁ B₁ A₂ B₂ z₂) := by
    constructor
    · rw [Measure.fst, Measure.map_map measurable_fst hφ]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hφ]
      rfl
  refine (TauCeti.wassersteinEDist_le hcoup 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable,
    lintegral_map (measurable_edist.eNorm) hφ]
  have hle : ∀ w₀, ‖edist (φ w₀).1 (φ w₀).2‖ₑ ≤ ENNReal.ofReal (ε * dist z₁ z₂) := by
    intro w₀
    simp only [φ, eNorm_eq_self, edist_dist, dist_eq_norm, add_sub_add_left_eq_sub]
    exact ENNReal.ofReal_le_ofReal (hshift z₁ z₂)
  calc ∫⁻ w₀, ‖edist (φ w₀).1 (φ w₀).2‖ₑ ∂μ₀
      ≤ ∫⁻ _, ENNReal.ofReal (ε * dist z₁ z₂) ∂μ₀ := lintegral_mono hle
    _ = ENNReal.ofReal (ε * dist z₁ z₂) := by simp

/-- If `μ₀` has finite first moment, then `chargingMarketDist μ₀ ... z` has finite first moment for
every `z`. -/
theorem hasFiniteMoment_chargingMarketDist {n : ℕ}
    (μ₀ : Measure (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    [IsProbabilityMeasure μ₀] (hμ₀ : TauCeti.HasFiniteMoment 1 μ₀)
    (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    TauCeti.HasFiniteMoment 1 (chargingMarketDist μ₀ A₁ B₁ A₂ B₂ z) := by
  have := isProbabilityMeasure_chargingMarketDist μ₀ A₁ B₁ A₂ B₂ z
  rw [TauCeti.hasFiniteMoment_def] at hμ₀ ⊢
  obtain ⟨w₀, hw₀⟩ := hμ₀
  let s := chargingMarketShiftMap A₁ B₁ A₂ B₂ z
  refine ⟨w₀ + s, ?_⟩
  rw [chargingMarketDist]
  have hmeas : Measurable (fun w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      w + s) :=
    (continuous_id.add continuous_const).measurable
  have h_eq : (fun y ↦ edist (w₀ + s) y) ∘ (fun w ↦ w + s) = fun w ↦ edist w₀ w := by
    ext w
    simp only [Function.comp_apply, edist_dist, dist_eq_norm, add_sub_add_right_eq_sub]
  have hmem : MemLp ((fun y ↦ edist (w₀ + s) y) ∘ (fun w ↦ w + s)) 1 μ₀ := by
    rw [h_eq]
    exact hw₀
  exact (memLp_map_measure_iff (measurable_const.edist measurable_id).aestronglyMeasurable
    hmeas.aemeasurable).mpr hmem

/-- Exact saddle gradient of `chargingMarketObj 1 1 c`:
$g(z, w) = 2z - w - (c, c)$. -/
theorem saddleGrad_chargingMarketObj_unit {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (z w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    saddleGrad (chargingMarketObj (1 : Matrix (Fin n) (Fin n) ℝ) 1 c) z w =
      2 • z - w - WithLp.toLp 2 (c, c) := by
  have hgx : gradient (fun x : EuclideanSpace ℝ (Fin n) ↦
      chargingMarketObj (1 : Matrix (Fin n) (Fin n) ℝ) 1 c x z.snd w) z.fst =
      2 • z.fst - (w.fst + c) := by
    have hnorm : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        (innerSL ℝ (2 • z.fst)) z.fst := by
      refine (hasStrictFDerivAt_norm_sq z.fst).hasFDerivAt.congr_fderiv ?_
      ext v
      simp [two_smul]
    have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪w.fst + c, x⟫_ℝ)
        (innerSL ℝ (w.fst + c)) z.fst :=
      (innerSL ℝ (w.fst + c)).hasFDerivAt
    have htot : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦
        chargingMarketObj (1 : Matrix (Fin n) (Fin n) ℝ) 1 c x z.snd w)
        (innerSL ℝ (2 • z.fst - (w.fst + c))) z.fst := by
      have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦
          chargingMarketObj (1 : Matrix (Fin n) (Fin n) ℝ) 1 c x z.snd w) =
          fun x ↦ (‖x‖ ^ 2 - ‖z.snd‖ ^ 2 - ⟪w.fst + c, x⟫_ℝ) + ⟪w.snd + c, z.snd⟫_ℝ := by
        ext x
        simp [chargingMarketObj, Matrix.toEuclideanLin]
      rw [hfn]
      refine (((hnorm.sub_const (‖z.snd‖ ^ 2)).sub hlin).add_const
        ⟪w.snd + c, z.snd⟫_ℝ).congr_fderiv ?_
      ext v
      simp
    exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr htot).gradient
  have hgy : gradient (fun y : EuclideanSpace ℝ (Fin n) ↦
      chargingMarketObj (1 : Matrix (Fin n) (Fin n) ℝ) 1 c z.fst y w) z.snd =
      -(2 • z.snd - (w.snd + c)) := by
    have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
        (innerSL ℝ (2 • z.snd)) z.snd := by
      refine (hasStrictFDerivAt_norm_sq z.snd).hasFDerivAt.congr_fderiv ?_
      ext v
      simp [two_smul]
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪w.snd + c, y⟫_ℝ)
        (innerSL ℝ (w.snd + c)) z.snd :=
      (innerSL ℝ (w.snd + c)).hasFDerivAt
    have htot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        chargingMarketObj (1 : Matrix (Fin n) (Fin n) ℝ) 1 c z.fst y w)
        (innerSL ℝ (-(2 • z.snd - (w.snd + c)))) z.snd := by
      have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦
          chargingMarketObj (1 : Matrix (Fin n) (Fin n) ℝ) 1 c z.fst y w) =
          fun y ↦ ((‖z.fst‖ ^ 2 - ‖y‖ ^ 2) - ⟪w.fst + c, z.fst⟫_ℝ) + ⟪w.snd + c, y⟫_ℝ := by
        ext y
        simp [chargingMarketObj, Matrix.toEuclideanLin]
      rw [hfn]
      refine (((hnorm.const_sub (‖z.fst‖ ^ 2)).sub_const
          ⟪w.fst + c, z.fst⟫_ℝ).add hlin).congr_fderiv ?_
      ext v
      simp only [add_apply, neg_apply, innerSL_apply_apply, inner_neg_left, inner_sub_left]
      ring
    exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr htot).gradient
  rw [saddleGrad_def]
  apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).injective
  ext i <;> simp [hgx, hgy, two_smul, sub_eq_add_neg, add_assoc] <;> ring

/-- `chargingMarketObj 1 1 c` satisfies Assumption 1 with `γ = 2`. -/
theorem isStronglyConvexConcave_chargingMarketObj_unit {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) :
    IsStronglyConvexConcave 2 (chargingMarketObj (1 : Matrix (Fin n) (Fin n) ℝ) 1 c) := by
  refine ⟨fun w ↦ ?_, fun y w ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ hab ↦ ?_⟩,
    fun x w ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩⟩
  · have hfn : (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        chargingMarketObj (1 : Matrix (Fin n) (Fin n) ℝ) 1 c z.fst z.snd w) =
        fun z ↦ ‖WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) z‖ ^ 2 -
          ‖WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) z‖ ^ 2 -
          ⟪w.fst + c,
            WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) z⟫_ℝ +
          ⟪w.snd + c,
            WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) z⟫_ℝ := by
      ext z
      simp [chargingMarketObj, Matrix.toEuclideanLin]
    rw [hfn]
    have hc1 : ContDiff ℝ 1
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :=
      ContinuousLinearMap.contDiff _
    have hc2 : ContDiff ℝ 1
        (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :=
      ContinuousLinearMap.contDiff _
    have hsq1 : ContDiff ℝ 1 (fun z : WithLp 2
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ‖WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) z‖ ^ 2) :=
      hc1.norm_sq ℝ
    have hsq2 : ContDiff ℝ 1 (fun z : WithLp 2
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ‖WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) z‖ ^ 2) :=
      hc2.norm_sq ℝ
    have hl1 : ContDiff ℝ 1 (fun z : WithLp 2
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ⟪w.fst + c, WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) z⟫_ℝ) :=
      contDiff_const.inner ℝ hc1
    have hl2 : ContDiff ℝ 1 (fun z : WithLp 2
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        ⟪w.snd + c, WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) z⟫_ℝ) :=
      contDiff_const.inner ℝ hc2
    exact ((hsq1.sub hsq2).sub hl1).add hl2
  · simp only [chargingMarketObj, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_coe,
      id_eq, smul_eq_mul]
    rw [show b = 1 - a by linarith]
    have hsq : ‖a • x₁ + (1 - a) • x₂‖ ^ 2 =
        a * ‖x₁‖ ^ 2 + (1 - a) * ‖x₂‖ ^ 2 - a * (1 - a) * ‖x₁ - x₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right]
      ring
    have hlin : ⟪w.fst + c, a • x₁ + (1 - a) • x₂⟫_ℝ =
        a * ⟪w.fst + c, x₁⟫_ℝ + (1 - a) * ⟪w.fst + c, x₂⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hsq, hlin]
    apply le_of_eq
    ring
  · simp only [chargingMarketObj, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_coe,
      id_eq, smul_eq_mul]
    rw [show b = 1 - a by linarith]
    have hsq : ‖a • y₁ + (1 - a) • y₂‖ ^ 2 =
        a * ‖y₁‖ ^ 2 + (1 - a) * ‖y₂‖ ^ 2 - a * (1 - a) * ‖y₁ - y₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right]
      ring
    have hlin : ⟪w.snd + c, a • y₁ + (1 - a) • y₂⟫_ℝ =
        a * ⟪w.snd + c, y₁⟫_ℝ + (1 - a) * ⟪w.snd + c, y₂⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hsq, hlin]
    apply le_of_eq
    ring

/-- `chargingMarketObj 1 1 c` satisfies Assumption 2 with `L = 2`. -/
theorem isJointlySmoothSaddleGrad_chargingMarketObj_unit {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n)) :
    IsJointlySmoothSaddleGrad 2 (chargingMarketObj (1 : Matrix (Fin n) (Fin n) ℝ) 1 c) := by
  refine ⟨by norm_num, fun z z' w ↦ ?_, fun z w w' ↦ ?_⟩
  · rw [saddleGrad_chargingMarketObj_unit, saddleGrad_chargingMarketObj_unit]
    have hsub : (2 • z - w - WithLp.toLp 2 (c, c)) - (2 • z' - w - WithLp.toLp 2 (c, c)) =
        (2 : ℝ) • (z - z') := by
      rw [two_nsmul, two_nsmul, two_smul]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · rw [saddleGrad_chargingMarketObj_unit, saddleGrad_chargingMarketObj_unit]
    have hsub : (2 • z - w - WithLp.toLp 2 (c, c)) - (2 • z - w' - WithLp.toLp 2 (c, c)) =
        w' - w := by
      abel
    rw [hsub, ← dist_eq_norm, dist_comm]
    linarith [dist_nonneg (x := w) (y := w')]

end GeneralChargingMarket

/-! ### Section 4 concrete $n = 3$ EV charging market instantiation and joint non-vacuity -/

section Section4Witness

/-- $3$-station port power profile ($50$, $150$, $150$ kW) from Section 4 (`c(p) = 0.3`). -/
def evPortPower : Fin 3 → ℝ := ![50, 150, 150]

/-- Port-power scaling coefficient $c(p)$ from Section 4: $c(p) = 0.3$ for
$p \in \{50, 150\}$ and $c(p) = 0.5$ for $p = 350$. -/
noncomputable def evPortCoeff (p : ℝ) : ℝ :=
  if p = 350 then 1 / 2 else 3 / 10

/-- Time-varying station price-elasticity vector
`h_t(p_i) = (-c(p_i) / 720) * |t % 1440 - 720| + c(p_i)`. -/
noncomputable def evElasticity (t : ℕ) : Fin 3 → ℝ :=
  fun i ↦ evPortCoeff (evPortPower i) * (1 - |((t % 1440 : ℕ) : ℝ) - 720| / 720)

private lemma evElasticity_bounds (t : ℕ) (i : Fin 3) :
    0 ≤ evElasticity t i ∧ evElasticity t i ≤ 3 / 10 := by
  have hmod : ((t % 1440 : ℕ) : ℝ) < 1440 := by exact_mod_cast Nat.mod_lt t (by decide)
  have hmod0 : 0 ≤ ((t % 1440 : ℕ) : ℝ) := Nat.cast_nonneg _
  have habs : |((t % 1440 : ℕ) : ℝ) - 720| ≤ 720 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiv : |((t % 1440 : ℕ) : ℝ) - 720| / 720 ≤ 1 := (div_le_one (by norm_num)).mpr habs
  have hdiv0 : 0 ≤ |((t % 1440 : ℕ) : ℝ) - 720| / 720 := by positivity
  have hc : evPortCoeff (evPortPower i) = 3 / 10 := by
    fin_cases i <;> norm_num [evPortCoeff, evPortPower]
  dsimp only [evElasticity]
  rw [hc]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Time-varying compact convex feasible price-variation ball `closedBall 0 1` in `ℝ³`. -/
noncomputable def evConstraint (_ : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall 0 1

/-- Nonemptiness of the Section 4 feasible price-variation set `evConstraint t`. -/
theorem evConstraint_nonempty (t : ℕ) : (evConstraint t).Nonempty :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- Compactness of the Section 4 feasible price-variation set `evConstraint t`. -/
theorem evConstraint_compact (t : ℕ) : IsCompact (evConstraint t) :=
  isCompact_closedBall 0 1

/-- Convexity of the Section 4 feasible price-variation set `evConstraint t`. -/
theorem evConstraint_convex (t : ℕ) : Convex ℝ (evConstraint t) :=
  convex_closedBall 0 1

/-- Base zero-mean demand disturbance atom `(e₀, 0)` on `WithLp 2 (ℝ³ × ℝ³)`. -/
noncomputable def evNoiseAtom :
    WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 (EuclideanSpace.single 0 1, 0)

/-- Symmetric zero-mean demand disturbance measure `(1/2) • δ_{w₀} + (1/2) • δ_{-w₀}`. -/
noncomputable def evNoiseMeasure :
    Measure (WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac evNoiseAtom +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (-evNoiseAtom)

private lemma isProbabilityMeasure_evNoiseMeasure : IsProbabilityMeasure evNoiseMeasure := by
  refine ⟨?_⟩
  simp only [evNoiseMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  norm_num [ENNReal.inv_two_add_inv_two]

/-- Stage objective at time `t` for the Section 4 EV charging market. -/
noncomputable def evObj (_ : ℕ) (x y : EuclideanSpace ℝ (Fin 3))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) : ℝ :=
  chargingMarketObj 1 1 0 x y w

/-- Decision-dependent demand distribution at time `t` for the Section 4 EV charging market. -/
noncomputable def evDist (t : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    Measure (WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :=
  chargingMarketDist evNoiseMeasure (-Matrix.diagonal (evElasticity t))
    (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
    (Matrix.diagonal (evElasticity t)) z

/-- Sample space measure on `Bool` implementing the symmetric demand sample `w_1 ~ D_t(z)`. -/
noncomputable def evSampleMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- `evSampleMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_evSampleMeasure : IsProbabilityMeasure evSampleMeasure := by
  refine ⟨?_⟩
  simp only [evSampleMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  norm_num [ENNReal.inv_two_add_inv_two]

/-- Single-sample stochastic gradient oracle `H_t(ω, z) = g_t(z, w_1(ω))` from
`\eqref{eqn:gradient_estimator}`. -/
noncomputable def evGradOracle (t : ℕ) (ω : Bool)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  saddleGrad (evObj t) z ((if ω then evNoiseAtom else -evNoiseAtom) +
    chargingMarketShiftMap (-Matrix.diagonal (evElasticity t)) (-Matrix.diagonal (evElasticity t))
      (Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t)) z)

private lemma evDist_isEpsilonSensitive (t : ℕ) :
    Performative.IsEpsilonSensitive (evDist t) (3 / 5) := by
  have := isProbabilityMeasure_evNoiseMeasure
  refine isEpsilonSensitive_chargingMarketDist evNoiseMeasure _ _ _ _ (by norm_num)
    fun z₁ z₂ ↦ ?_
  have hsub :
      chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
          (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
          (Matrix.diagonal (evElasticity t)) z₁ -
        chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
          (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
          (Matrix.diagonal (evElasticity t)) z₂ =
      chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
        (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
        (Matrix.diagonal (evElasticity t)) (z₁ - z₂) := by
    apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).injective
    ext i <;> simp [chargingMarketShiftMap, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec_diagonal, sub_eq_add_neg] <;> ring
  rw [hsub]
  set d := z₁ - z₂
  have hsq : ‖chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
        (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
        (Matrix.diagonal (evElasticity t)) d‖ ^ 2 ≤ (3 / 5 : ℝ) ^ 2 * ‖d‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [chargingMarketShiftMap, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.diagonal_neg, Matrix.mulVec_diagonal, WithLp.toLp_fst,
      WithLp.toLp_snd, PiLp.add_apply, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hb := evElasticity_bounds t i
    have hhi2 : evElasticity t i ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by nlinarith
    have hsum2 : (d.fst i + d.snd i) ^ 2 ≤ 2 * (d.fst i ^ 2 + d.snd i ^ 2) := by
      nlinarith [sq_nonneg (d.fst i - d.snd i)]
    nlinarith [sq_nonneg (evElasticity t i)]
  nlinarith [norm_nonneg (chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
      (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
      (Matrix.diagonal (evElasticity t)) d), norm_nonneg d]

private lemma evDist_hasFiniteMoment (t : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    TauCeti.HasFiniteMoment 1 (evDist t z) := by
  have := isProbabilityMeasure_evNoiseMeasure
  have hμ₀ : TauCeti.HasFiniteMoment 1 evNoiseMeasure := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero
      ENNReal.one_ne_top (0 : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, evNoiseMeasure, lintegral_add_measure,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, edist_dist, dist_zero_left, norm_neg]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩
  exact hasFiniteMoment_chargingMarketDist evNoiseMeasure hμ₀ _ _ _ _ z

private lemma evObj_integrable (t : ℕ)
    (z' : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (x y : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun w ↦ evObj t x y w) (evDist t z') := by
  have := isProbabilityMeasure_evNoiseMeasure
  have hmeas : Measurable (fun w₀ ↦ w₀ +
      chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
        (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
        (Matrix.diagonal (evElasticity t)) z') :=
    (continuous_id.add continuous_const).measurable
  have hcont : Continuous (fun w ↦ evObj t x y w) := by
    dsimp only [evObj, chargingMarketObj]
    exact (continuous_const.sub
      (((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).continuous.add continuous_const).inner
          continuous_const)).add
      (((WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).continuous.add continuous_const).inner
          continuous_const)
  rw [evDist, chargingMarketDist, integrable_map_measure hcont.aestronglyMeasurable
    hmeas.aemeasurable]
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac eNorm_lt_top).smul_measure (c := 1 / 2) (by norm_num)
  · exact (integrable_dirac eNorm_lt_top).smul_measure (c := 1 / 2) (by norm_num)

/-- **Joint non-vacuity certificate (Theorem 2.1)** on the Section 4 EV charging market:
for every `t : ℕ`, the equilibrium set is nonempty and compact. -/
theorem evMarket_nonempty_compact_equilibriumPoints (t : ℕ) :
    {zBar : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) |
      IsEquilibriumPoint (evConstraint t) (evConstraint t) (evObj t) (evDist t) zBar}.Nonempty ∧
      IsCompact {zBar : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) |
        IsEquilibriumPoint (evConstraint t) (evConstraint t) (evObj t) (evDist t) zBar} := by
  have := isProbabilityMeasure_evNoiseMeasure
  refine nonempty_and_isCompact_equilibriumPoints
    (evConstraint_nonempty t) (evConstraint_compact t) (evConstraint_convex t)
    (evConstraint_nonempty t) (evConstraint_compact t) (evConstraint_convex t)
    (fun y _ w ↦ (isStronglyConvexConcave_chargingMarketObj_unit 0).2.1 y w
      |>.convexOn (fun _ ↦ by positivity) |>.subset (subset_univ _) (evConstraint_convex t))
    (fun x _ w ↦ (isStronglyConvexConcave_chargingMarketObj_unit 0).2.2 x w
      |>.concaveOn (fun _ ↦ by positivity) |>.subset (subset_univ _) (evConstraint_convex t))
    (fun w ↦ ((isStronglyConvexConcave_chargingMarketObj_unit 0).1 w).continuous.continuousOn)
    (fun z ↦ isProbabilityMeasure_chargingMarketDist evNoiseMeasure _ _ _ _ z)
    (evDist_hasFiniteMoment t)
    (w1ContinuousOn_of_isEpsilonSensitive (evDist_isEpsilonSensitive t))
    2 zero_le_two fun x hx y hy w₁ w₂ ↦ ?_
  have hx_norm : ‖x‖ ≤ 1 := by simpa [evConstraint, Metric.mem_closedBall, dist_zero_right] using hx
  have hy_norm : ‖y‖ ≤ 1 := by simpa [evConstraint, Metric.mem_closedBall, dist_zero_right] using hy
  dsimp only [evObj, chargingMarketObj]
  have hdiff :
      (‖Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) x‖ ^ 2 -
          ‖Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) y‖ ^ 2 -
          ⟪w₁.fst + 0, x⟫_ℝ + ⟪w₁.snd + 0, y⟫_ℝ) -
        (‖Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) x‖ ^ 2 -
          ‖Matrix.toEuclideanLin (1 : Matrix (Fin 3) (Fin 3) ℝ) y‖ ^ 2 -
          ⟪w₂.fst + 0, x⟫_ℝ + ⟪w₂.snd + 0, y⟫_ℝ) =
      -⟪w₁.fst - w₂.fst, x⟫_ℝ + ⟪w₁.snd - w₂.snd, y⟫_ℝ := by
    simp only [add_zero, inner_sub_left]
    ring
  rw [hdiff]
  calc |-⟪w₁.fst - w₂.fst, x⟫_ℝ + ⟪w₁.snd - w₂.snd, y⟫_ℝ|
      ≤ |-⟪w₁.fst - w₂.fst, x⟫_ℝ| + |⟪w₁.snd - w₂.snd, y⟫_ℝ| := abs_add_le _ _
    _ = |⟪w₁.fst - w₂.fst, x⟫_ℝ| + |⟪w₁.snd - w₂.snd, y⟫_ℝ| := by rw [abs_neg]
    _ ≤ ‖w₁.fst - w₂.fst‖ * ‖x‖ + ‖w₁.snd - w₂.snd‖ * ‖y‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖w₁ - w₂‖ * 1 + ‖w₁ - w₂‖ * 1 :=
        add_le_add
          (mul_le_mul (WithLp.norm_fst_le _ (w₁ - w₂)) hx_norm (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (WithLp.norm_snd_le _ (w₁ - w₂)) hy_norm (norm_nonneg _) (norm_nonneg _))
    _ = 2 * dist w₁ w₂ := by rw [dist_eq_norm]; ring

/-- **Joint non-vacuity certificate (Theorem 2.2)**: unique equilibrium sequence
`evEquilibriumSeq : ℕ → WithLp 2 (ℝ³ × ℝ³)` for the Section 4 EV charging market. -/
theorem evMarket_existsUnique_equilibriumSeq :
    ∃ zBar : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      IsEquilibriumSeq evConstraint evConstraint (evObj) (evDist) zBar := by
  have := isProbabilityMeasure_evNoiseMeasure
  have huniq : ∀ t : ℕ, ∃! zBar,
      IsEquilibriumPoint (evConstraint t) (evConstraint t) (evObj t) (evDist t) zBar := fun t ↦
    existsUnique_isEquilibriumPoint
      (evConstraint_nonempty t) (evConstraint_compact t) (evConstraint_convex t)
      (evConstraint_nonempty t) (evConstraint_compact t) (evConstraint_convex t)
      (isStronglyConvexConcave_chargingMarketObj_unit 0)
      (isJointlySmoothSaddleGrad_chargingMarketObj_unit 0)
      (evDist_isEpsilonSensitive t)
      (fun z ↦ isProbabilityMeasure_chargingMarketDist evNoiseMeasure _ _ _ _ z)
      (evDist_hasFiniteMoment t) (evObj_integrable t) (by norm_num)
  exact ⟨fun t ↦ (huniq t).choose, fun t ↦ (huniq t).choose_spec.1⟩

/-- The Section 4 EV equilibrium sequence
(`Papers.arxiv_2212_02693.evMarket_existsUnique_equilibriumSeq`). -/
noncomputable def evEquilibriumSeq :
    ℕ → WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  evMarket_existsUnique_equilibriumSeq.choose

/-- `evEquilibriumSeq` is an equilibrium sequence (Theorem 2.2). -/
theorem evEquilibriumSeq_spec :
    IsEquilibriumSeq evConstraint evConstraint evObj evDist evEquilibriumSeq :=
  evMarket_existsUnique_equilibriumSeq.choose_spec

/-- The Section 4 EV equilibrium sequence satisfies **Assumption 5** with uniform drift bound
`Δ = 4`. -/
theorem evMarket_boundedDrift : BoundedDrift evEquilibriumSeq 4 := by
  refine ⟨by norm_num, fun t ↦ ?_⟩
  have hz₁ : evEquilibriumSeq t ∈ saddleProdSet (evConstraint t) (evConstraint t) :=
    (evEquilibriumSeq_spec t).mem_saddleProdSet
  have hz₂ : evEquilibriumSeq (t + 1) ∈
      saddleProdSet (evConstraint (t + 1)) (evConstraint (t + 1)) :=
    (evEquilibriumSeq_spec (t + 1)).mem_saddleProdSet
  have hnorm_le : ∀ z ∈ saddleProdSet (evConstraint t) (evConstraint t), ‖z‖ ≤ 2 := by
    intro z hz
    have h1 : ‖z.fst‖ ≤ 1 := by
      simpa [evConstraint, Metric.mem_closedBall, dist_zero_right] using hz.1
    have h2 : ‖z.snd‖ ≤ 1 := by
      simpa [evConstraint, Metric.mem_closedBall, dist_zero_right] using hz.2
    have hsq : ‖z‖ ^ 2 ≤ 4 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg z.fst, norm_nonneg z.snd]
    nlinarith [norm_nonneg z]
  have h1 := hnorm_le (evEquilibriumSeq t) hz₁
  have h2 : ‖evEquilibriumSeq (t + 1)‖ ≤ 2 := by
    have h1' : ‖(evEquilibriumSeq (t + 1)).fst‖ ≤ 1 := by
      simpa [evConstraint, Metric.mem_closedBall, dist_zero_right] using hz₂.1
    have h2' : ‖(evEquilibriumSeq (t + 1)).snd‖ ≤ 1 := by
      simpa [evConstraint, Metric.mem_closedBall, dist_zero_right] using hz₂.2
    have hsq : ‖evEquilibriumSeq (t + 1)‖ ^ 2 ≤ 4 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      nlinarith [norm_nonneg (evEquilibriumSeq (t + 1)).fst,
        norm_nonneg (evEquilibriumSeq (t + 1)).snd]
    nlinarith [norm_nonneg (evEquilibriumSeq (t + 1))]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **Joint non-vacuity certificate (Proposition 3.1 & Theorem 3.2)** on the Section 4 EV charging
market with step size `η = 1 / 20`, `γ = 2`, `L = 2`, `ε = 3 / 5`, `Δ = 4`:
finite-time and asymptotic conceptual primal-dual tracking hold simultaneously. -/
theorem evMarket_primalDual_tracking (z₀ :
    WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    let α := Real.sqrt (1 - (1 / 20 : ℝ) * (2 - (3 / 5) * 2))
    let zSeq := primalDualSeq evConstraint evConstraint evObj evDist (1 / 20)
      evConstraint_nonempty evConstraint_compact evConstraint_convex
      evConstraint_nonempty evConstraint_compact evConstraint_convex z₀
    (∀ t : ℕ, ‖zSeq t - evEquilibriumSeq t‖ ≤ α ^ t * ‖z₀ - evEquilibriumSeq 0‖ +
        (1 - α)⁻¹ * 4) ∧
      Filter.limsup (fun t : ℕ ↦ ‖zSeq t - evEquilibriumSeq t‖) Filter.atTop ≤ (1 - α)⁻¹ * 4 := by
  have := isProbabilityMeasure_evNoiseMeasure
  have hη : (1 / 20 : ℝ) < min (1 / (2 - (3 / 5) * 2))
      ((2 - (3 / 5) * 2) / ((1 + (3 / 5 : ℝ)) ^ 2 * 2 ^ 2)) := by
    norm_num
  refine ⟨norm_primalDualSeq_sub_le evConstraint_nonempty evConstraint_compact evConstraint_convex
      evConstraint_nonempty evConstraint_compact evConstraint_convex
      (fun _ ↦ isStronglyConvexConcave_chargingMarketObj_unit 0)
      (fun _ ↦ isJointlySmoothSaddleGrad_chargingMarketObj_unit 0)
      evDist_isEpsilonSensitive
      (fun _ z ↦ isProbabilityMeasure_chargingMarketDist evNoiseMeasure _ _ _ _ z)
      evDist_hasFiniteMoment evObj_integrable evEquilibriumSeq_spec evMarket_boundedDrift
      (by norm_num) (by norm_num) hη z₀,
    limsup_norm_primalDualSeq_sub_le evConstraint_nonempty evConstraint_compact evConstraint_convex
      evConstraint_nonempty evConstraint_compact evConstraint_convex
      (fun _ ↦ isStronglyConvexConcave_chargingMarketObj_unit 0)
      (fun _ ↦ isJointlySmoothSaddleGrad_chargingMarketObj_unit 0)
      evDist_isEpsilonSensitive
      (fun _ z ↦ isProbabilityMeasure_chargingMarketDist evNoiseMeasure _ _ _ _ z)
      evDist_hasFiniteMoment evObj_integrable evEquilibriumSeq_spec evMarket_boundedDrift
      (by norm_num) (by norm_num) hη z₀⟩

private lemma saddleGrad_evObj (t : ℕ)
    (z w : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    saddleGrad (evObj t) z w = 2 • z - w := by
  rw [show evObj t = chargingMarketObj (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 from rfl]
  simpa only [show WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 3)), (0 : EuclideanSpace ℝ (Fin 3))) =
    0 from rfl, sub_zero] using
    saddleGrad_chargingMarketObj_unit (0 : EuclideanSpace ℝ (Fin 3)) z w

private lemma continuous_evGradOracle (k : ℕ) (ω : Bool) :
    Continuous (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
      evGradOracle k ω z) := by
  have heq : (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ↦
        evGradOracle k ω z) =
      fun z ↦ 2 • z - ((if ω then evNoiseAtom else -evNoiseAtom) +
        chargingMarketShiftMap (-Matrix.diagonal (evElasticity k))
          (-Matrix.diagonal (evElasticity k)) (Matrix.diagonal (evElasticity k))
          (Matrix.diagonal (evElasticity k)) z) := by
    ext z
    exact saddleGrad_evObj k z _
  rw [heq]
  have hshift : Continuous (chargingMarketShiftMap (-Matrix.diagonal (evElasticity k))
      (-Matrix.diagonal (evElasticity k)) (Matrix.diagonal (evElasticity k))
      (Matrix.diagonal (evElasticity k))) := by
    let L : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
      { toFun := chargingMarketShiftMap (-Matrix.diagonal (evElasticity k))
          (-Matrix.diagonal (evElasticity k)) (Matrix.diagonal (evElasticity k))
          (Matrix.diagonal (evElasticity k))
        map_add' := fun z₁ z₂ ↦ by
          apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).injective
          ext i <;> simp [chargingMarketShiftMap, map_add] <;> ring
        map_smul' := fun r z ↦ by
          apply (WithLp.equiv 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))).injective
          ext i <;> simp [chargingMarketShiftMap, map_smul] }
    exact LinearMap.continuous_of_finiteDimensional L
  exact (continuous_const_smul (2 : ℕ)).sub
    ((continuous_const : Continuous fun _ ↦
      if ω then evNoiseAtom else -evNoiseAtom).add hshift)

private lemma gradMap_evObj_eq (t : ℕ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    gradMap (evObj t) (evDist t) z =
      2 • z - chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
        (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
        (Matrix.diagonal (evElasticity t)) z := by
  have := isProbabilityMeasure_evNoiseMeasure
  rw [gradMap_def, decoupledGrad_def]
  simp_rw [saddleGrad_evObj]
  have hmeas_shift : AEMeasurable (fun w₀ ↦ w₀ +
      chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
        (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
        (Matrix.diagonal (evElasticity t)) z) evNoiseMeasure :=
    (continuous_id.add continuous_const).measurable.aemeasurable
  have hcont_fn : Continuous (fun w : WithLp 2 (EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3)) ↦ 2 • z - w) :=
    continuous_const.sub continuous_id
  rw [evDist, chargingMarketDist, integral_map hmeas_shift hcont_fn.aestronglyMeasurable]
  have hint1 : Integrable (fun w₀ : WithLp 2 (EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3)) ↦
      2 • z - (w₀ + chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
        (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
        (Matrix.diagonal (evElasticity t)) z))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac evNoiseAtom) :=
    (integrable_dirac eNorm_lt_top).smul_measure (c := 1 / 2) (by norm_num)
  have hint2 : Integrable (fun w₀ : WithLp 2 (EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3)) ↦
      2 • z - (w₀ + chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
        (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
        (Matrix.diagonal (evElasticity t)) z))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (-evNoiseAtom)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (c := 1 / 2) (by norm_num)
  rw [evNoiseMeasure, integral_add_measure hint1 hint2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [← smul_add, show (2 • z - (evNoiseAtom + _)) + (2 • z - (-evNoiseAtom + _)) =
      (2 : ℝ) • (2 • z - chargingMarketShiftMap (-Matrix.diagonal (evElasticity t))
        (-Matrix.diagonal (evElasticity t)) (Matrix.diagonal (evElasticity t))
        (Matrix.diagonal (evElasticity t)) z) by rw [two_smul ℝ]; abel, smul_smul]
  norm_num

private lemma evGradOracle_sub_gradMap_norm (t : ℕ) (ω : Bool)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    ‖evGradOracle t ω z - gradMap (evObj t) (evDist t) z‖ = 1 := by
  have hdiff : evGradOracle t ω z - gradMap (evObj t) (evDist t) z =
      -(if ω then evNoiseAtom else -evNoiseAtom) := by
    rw [evGradOracle, saddleGrad_evObj, gradMap_evObj_eq]
    abel
  rw [hdiff, norm_neg]
  cases ω <;> simp [evNoiseAtom, WithLp.norm_toLp_fst, EuclideanSpace.single, PiLp.norm_single]

/-- **Joint non-vacuity certificate (Theorem 3.3(1) & Theorem 3.3(2))** on the Section 4 EV
charging market: with `η = 1 / 20`, symmetric noise `evSampleMeasure` (`θ = 1`, `ν = 1`),
both the expectation bound and the literal high-probability bound hold at every step `t`. -/
theorem evMarket_stochastic_tracking
    (z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    have := isProbabilityMeasure_evSampleMeasure
    let zSeq := stochasticPrimalDualSeq evConstraint evConstraint evGradOracle (1 / 20)
      evConstraint_nonempty evConstraint_compact evConstraint_convex
      evConstraint_nonempty evConstraint_compact evConstraint_convex z₀
    let α := Real.sqrt (1 - (1 / 20 : ℝ) * (2 - (3 / 5) * 2))
    (∀ t : ℕ, Integrable (fun ω ↦ ‖zSeq t ω - evEquilibriumSeq t‖) evSampleMeasure ∧
      ∫ ω, ‖zSeq t ω - evEquilibriumSeq t‖ ∂evSampleMeasure ≤
        α ^ t * ‖z₀ - evEquilibriumSeq 0‖ + (1 - α)⁻¹ * 4 + (1 - α)⁻¹ * ((1 / 20) * 1)) ∧
    (∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ t : ℕ,
      1 - δ ≤ evSampleMeasure.real {ω : Bool |
        ‖zSeq t ω - evEquilibriumSeq t‖ ≤
          α ^ t * ‖z₀ - evEquilibriumSeq 0‖ + 4 / (1 - α) +
            (2 * Real.exp 1 / 1) ^ (1 : ℝ) * (Real.log (2 / δ)) ^ (1 : ℝ) *
              ((1 / 20) * 1 / (1 - α))}) := by
  have := isProbabilityMeasure_evSampleMeasure
  have := isProbabilityMeasure_evNoiseMeasure
  have hη : (1 / 20 : ℝ) < min (1 / (2 - (3 / 5) * 2))
      ((2 - (3 / 5) * 2) / ((1 + (3 / 5 : ℝ)) ^ 2 * 2 ^ 2)) := by
    norm_num
  let zSeq := stochasticPrimalDualSeq evConstraint evConstraint evGradOracle (1 / 20)
    evConstraint_nonempty evConstraint_compact evConstraint_convex
    evConstraint_nonempty evConstraint_compact evConstraint_convex z₀
  have hz_meas : ∀ t : ℕ, AEStronglyMeasurable (fun ω ↦ zSeq t ω) evSampleMeasure := by
    intro t
    refine (measurable_stochasticPrimalDualSeq evConstraint_nonempty evConstraint_compact
      evConstraint_convex evConstraint_nonempty evConstraint_compact evConstraint_convex
      (fun k ↦ measurable_from_prod_countable_right fun ω ↦
        (continuous_evGradOracle k ω).measurable) z₀ t).aestronglyMeasurable
  have hsubW : IsSubWeibullGradError evGradOracle evObj evDist zSeq evSampleMeasure 1 1
      (fun _ ↦ 1) := by
    refine ⟨one_pos, one_pos, fun t ↦ ?_, fun _ ↦ le_rfl⟩
    have hfn : (fun ω : Bool ↦ ‖evGradOracle t ω (zSeq t ω) -
        gradMap (evObj t) (evDist t) (zSeq t ω)‖) = fun _ ↦ (1 : ℝ) := by
      ext ω
      exact evGradOracle_sub_gradMap_norm t ω (zSeq t ω)
    rw [hfn]
    refine ⟨aemeasurable_const, one_pos, one_pos, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    have hpow : (1 : ℝ) ≤ (1 * p ^ (1 : ℝ)) ^ p := by
      rw [one_mul, Real.rpow_one]
      exact Real.one_le_rpow hp hp0.le
    rw [lintegral_const, measure_univ, mul_one]
    simpa only [abs_one, Real.one_rpow] using ENNReal.ofReal_le_ofReal hpow
  have hle_theta : (1 : ℝ) ≤ 2 * Real.exp 1 * Real.log 2 := by
    have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hlog2 : 1 / 2 < Real.log 2 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
      linarith [h (by norm_num)]
    nlinarith
  refine ⟨fun t ↦ integral_norm_stochasticPrimalDualSeq_sub_le
      evConstraint_nonempty evConstraint_compact evConstraint_convex
      evConstraint_nonempty evConstraint_compact evConstraint_convex
      (fun _ ↦ isStronglyConvexConcave_chargingMarketObj_unit 0)
      (fun _ ↦ isJointlySmoothSaddleGrad_chargingMarketObj_unit 0)
      evDist_isEpsilonSensitive
      (fun _ z ↦ isProbabilityMeasure_chargingMarketDist evNoiseMeasure _ _ _ _ z)
      evDist_hasFiniteMoment evObj_integrable evEquilibriumSeq_spec evMarket_boundedDrift
      (by norm_num) (by norm_num) hη z₀ hz_meas hsubW t,
    fun δ hδ0 hδ1 t ↦ measureReal_norm_stochasticPrimalDualSeq_sub_le_of_le
      evConstraint_nonempty evConstraint_compact evConstraint_convex
      evConstraint_nonempty evConstraint_compact evConstraint_convex
      (fun _ ↦ isStronglyConvexConcave_chargingMarketObj_unit 0)
      (fun _ ↦ isJointlySmoothSaddleGrad_chargingMarketObj_unit 0)
      evDist_isEpsilonSensitive
      (fun _ z ↦ isProbabilityMeasure_chargingMarketDist evNoiseMeasure _ _ _ _ z)
      evDist_hasFiniteMoment evObj_integrable evEquilibriumSeq_spec evMarket_boundedDrift
      (by norm_num) (by norm_num) hη z₀ hsubW hle_theta hδ0 hδ1 t⟩

end Section4Witness

end Papers.arxiv_2212_02693
